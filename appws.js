'use strict';


const isAlwaysdata = true;



const net = require('net');
const tls = require('tls');
const dgram = require('dgram');
const dns = require('dns');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const os = require('os');

// ==========================================
// Single config file (created automatically on first run)
// Holds the client UUID, the WS path and the self-signed certificate
// pair, so there is nothing to configure by hand.
// ==========================================
const CONFIG_FILE = process.env.CONFIG_FILE || path.join(__dirname, 'vless-config.json');

let config = {};
let configExisted = false;
try {
  if (fs.existsSync(CONFIG_FILE)) {
    configExisted = true;
    config = JSON.parse(fs.readFileSync(CONFIG_FILE, 'utf8')) || {};
  }
} catch (e) {
  config = {};
}

let configDirty = false;

// ==========================================
// Environment & Configuration
// ==========================================
const UUID = process.env.UUID || config.uuid || crypto.randomUUID();
const TARGET_UUID_BYTES = Buffer.from(UUID.replace(/-/g, ''), 'hex');

const WSPATH = process.env.WSPATH || config.wspath || crypto.randomBytes(18).toString('hex');
const PORT = parseInt(process.env.SERVER_PORT || process.env.PORT || '3000', 10);
const HOST = process.env.SERVER_HOST || process.env.HOST || '0.0.0.0';

if (config.uuid !== UUID) { config.uuid = UUID; configDirty = true; }
if (config.wspath !== WSPATH) { config.wspath = WSPATH; configDirty = true; }

// ==========================================
// HOSTING MODE
// true  -> alwaysdata shared hosting. The public address is the account
//          name followed by .alwaysdata.net (the system user is exactly
//          that account name) and the proxy answers on 443.
// false -> normal machine (VPS / local). The address is whatever
//          SERVER_ADDR / HOST says and the public port is PORT itself.
// No detection is done; this flag is the only thing that decides.
// ==========================================


if (isAlwaysdata && !process.env.SERVER_ADDR) {
  let account = '';
  try { account = os.userInfo().username || ''; } catch (e) { /* ignore */ }
  if (!account) account = process.env.USER || process.env.LOGNAME || '';
  if (!account && process.env.HOME) account = path.basename(process.env.HOME);
  if (account) process.env.SERVER_ADDR = `${account}.alwaysdata.net`;
}

// Port that goes into the client link. Behind alwaysdata's proxy the
// outside world reaches the site on 443 while PORT is only the internal
// one, so they differ. LINK_PORT overrides both.
const LINK_PORT = parseInt(process.env.LINK_PORT || (isAlwaysdata ? '443' : String(PORT)), 10);

const DNS_TTL = 300;
const DNS_SWEEP = 60;

const BLOCKED_DOMAINS = [];

// ==========================================
// SELF-SIGNED CERTIFICATE
// Generated on first run with Node's built-in crypto only (no openssl).
// The pair is stored inside vless-config.json and reused afterwards.
// If the filesystem is read-only, it is kept in memory for the lifetime
// of the process.
// ==========================================
function derLength(n) {
  if (n < 0x80) return Buffer.from([n]);
  const bytes = [];
  while (n > 0) {
    bytes.unshift(n & 0xff);
    n = Math.floor(n / 256);
  }
  return Buffer.from([0x80 | bytes.length].concat(bytes));
}

function der(tag, content) {
  return Buffer.concat([Buffer.from([tag]), derLength(content.length), content]);
}

function derInt(value) {
  let buf;
  if (Buffer.isBuffer(value)) {
    buf = value;
  } else {
    const bytes = [];
    let v = value;
    if (v === 0) bytes.push(0);
    while (v > 0) {
      bytes.unshift(v & 0xff);
      v = Math.floor(v / 256);
    }
    buf = Buffer.from(bytes);
  }
  if (buf[0] & 0x80) buf = Buffer.concat([Buffer.from([0]), buf]);
  return der(0x02, buf);
}

function derOid(oid) {
  const parts = oid.split('.').map(Number);
  const out = [parts[0] * 40 + parts[1]];
  for (let i = 2; i < parts.length; i++) {
    let v = parts[i];
    if (v < 128) {
      out.push(v);
    } else {
      const stack = [];
      while (v > 0) {
        stack.unshift(v & 0x7f);
        v = Math.floor(v / 128);
      }
      for (let j = 0; j < stack.length - 1; j++) stack[j] |= 0x80;
      for (const b of stack) out.push(b);
    }
  }
  return der(0x06, Buffer.from(out));
}

function derTime(date) {
  const pad = (n) => String(n).padStart(2, '0');
  const rest = pad(date.getUTCMonth() + 1) + pad(date.getUTCDate()) +
               pad(date.getUTCHours()) + pad(date.getUTCMinutes()) +
               pad(date.getUTCSeconds()) + 'Z';
  const y = date.getUTCFullYear();
  if (y >= 1950 && y < 2050) {
    return der(0x17, Buffer.from(pad(y % 100) + rest, 'ascii'));
  }
  return der(0x18, Buffer.from(String(y) + rest, 'ascii'));
}

function derName(cn) {
  const atv = der(0x30, Buffer.concat([derOid('2.5.4.3'), der(0x0c, Buffer.from(cn, 'utf8'))]));
  return der(0x30, der(0x31, atv));
}

function toPem(label, derBuf) {
  const b64 = derBuf.toString('base64');
  const lines = [];
  for (let i = 0; i < b64.length; i += 64) lines.push(b64.slice(i, i + 64));
  return `-----BEGIN ${label}-----\n${lines.join('\n')}\n-----END ${label}-----\n`;
}

function generateSelfSignedCertificate() {
  const { publicKey, privateKey } = crypto.generateKeyPairSync('rsa', { modulusLength: 2048 });

  const spki = publicKey.export({ type: 'spki', format: 'der' });
  const sigAlg = der(0x30, Buffer.concat([derOid('1.2.840.113549.1.1.11'), Buffer.from([0x05, 0x00])]));

  const serial = crypto.randomBytes(16);
  serial[0] &= 0x7f;
  if (serial[0] === 0) serial[0] = 1;

  const name = derName('localhost');

  const now = Date.now();
  const validity = der(0x30, Buffer.concat([
    derTime(new Date(now - 86400000)),
    derTime(new Date(now + 3650 * 86400000))
  ]));

  const basicConstraints = der(0x30, Buffer.concat([
    derOid('2.5.29.19'),
    Buffer.from([0x01, 0x01, 0xff]),
    der(0x04, der(0x30, Buffer.from([0x01, 0x01, 0xff])))
  ]));

  const subjectAltName = der(0x30, Buffer.concat([
    derOid('2.5.29.17'),
    der(0x04, der(0x30, der(0x82, Buffer.from('localhost', 'ascii'))))
  ]));

  const extensions = der(0xa3, der(0x30, Buffer.concat([basicConstraints, subjectAltName])));

  const tbs = der(0x30, Buffer.concat([
    der(0xa0, derInt(2)),
    derInt(serial),
    sigAlg,
    name,
    validity,
    name,
    spki,
    extensions
  ]));

  const signature = crypto.sign('sha256', tbs, privateKey);

  const certDer = der(0x30, Buffer.concat([
    tbs,
    sigAlg,
    der(0x03, Buffer.concat([Buffer.from([0x00]), signature]))
  ]));

  const keyExp = privateKey.export({ type: 'pkcs8', format: 'pem' });

  return {
    cert: toPem('CERTIFICATE', certDer),
    key: typeof keyExp === 'string' ? keyExp : keyExp.toString('utf8')
  };
}

function loadOrCreateCredentials() {
  if (config.cert && config.key) {
    return { cert: config.cert, key: config.key };
  }

  const creds = generateSelfSignedCertificate();
  config.cert = creds.cert;
  config.key = creds.key;
  configDirty = true;
  return creds;
}

const tlsCreds = loadOrCreateCredentials();

// SHA-256 of our own certificate, used to pin it on the client side.
function certSha256Hex(pem) {
  const b64 = String(pem).replace(/-----[^-]+-----/g, '').replace(/\s+/g, '');
  return crypto.createHash('sha256').update(Buffer.from(b64, 'base64')).digest('hex');
}

const CERT_SHA256 = certSha256Hex(tlsCreds.cert);

// Persist uuid / wspath / certificate in one file. The private key lives
// here too, so the file is written owner-read-write only.
(function saveConfig() {
  if (!configDirty) return;
  try {
    fs.writeFileSync(CONFIG_FILE, JSON.stringify(config, null, 2) + '\n', { mode: 0o600 });
    if (!configExisted) console.log('created for first run: ' + CONFIG_FILE);
  } catch (e) { /* read-only filesystem: keep everything in memory */ }
})();

// ==========================================
// LOCAL BUFFER (Chunked Buffer Queue)
// ==========================================
function newDataBuffer() {
  return { parts: [], size: 0 };
}

function dbAppend(db, buf) {
  if (!buf || buf.length === 0) return;
  db.parts.push(buf);
  db.size += buf.length;
}

function dbToBuffer(db) {
  if (db.size === 0) return Buffer.alloc(0);
  if (db.parts.length === 1) return db.parts[0];
  const out = Buffer.allocUnsafe(db.size);
  let off = 0;
  for (let i = 0; i < db.parts.length; i++) {
    const p = db.parts[i];
    p.copy(out, off);
    off += p.length;
  }
  db.parts = [out];
  return out;
}

function dbConsume(db, n) {
  if (n <= 0) return;
  if (n >= db.size) {
    db.parts = [];
    db.size = 0;
    return;
  }
  let skip = n;
  while (db.parts.length > 0 && skip >= db.parts[0].length) {
    skip -= db.parts[0].length;
    db.parts.shift();
  }
  if (skip > 0 && db.parts.length > 0) {
    db.parts[0] = db.parts[0].subarray(skip);
    skip = 0;
  }
  db.size = db.size - n;
  if (db.size < 0) db.size = 0;
}

function dbClear(db) {
  db.parts = [];
  db.size = 0;
}

// ==========================================
// FAKE INDEX HTML
// ==========================================
const FAKE_INDEX_HTML = `<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Welcome</title>
    <style>
        * { margin: 0; padding: 0; box-sizing: border-box; }
        body {
            font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Oxygen, Ubuntu, Cantarell, sans-serif;
            background: #f5f7fa;
            color: #2c3e50;
            line-height: 1.6;
        }
        .container {
            max-width: 1200px;
            margin: 0 auto;
            padding: 40px 20px;
        }
        header {
            text-align: center;
            padding: 60px 0;
            background: linear-gradient(135deg, #667eea 0%, #764ba2 100%);
            color: white;
            margin-bottom: 40px;
            border-radius: 12px;
        }
        header h1 { font-size: 2.5em; margin-bottom: 10px; }
        header p { font-size: 1.2em; opacity: 0.9; }
        .features {
            display: grid;
            grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
            gap: 30px;
            margin-bottom: 40px;
        }
        .feature-card {
            background: white;
            padding: 30px;
            border-radius: 10px;
            box-shadow: 0 2px 10px rgba(0,0,0,0.08);
            transition: transform 0.2s;
        }
        .feature-card:hover { transform: translateY(-5px); }
        .feature-card h3 { color: #667eea; margin-bottom: 10px; }
        .cta {
            text-align: center;
            padding: 40px;
            background: white;
            border-radius: 12px;
            box-shadow: 0 2px 10px rgba(0,0,0,0.08);
        }
        .btn {
            display: inline-block;
            padding: 12px 30px;
            background: #667eea;
            color: white;
            text-decoration: none;
            border-radius: 6px;
            margin: 10px;
            transition: background 0.2s;
        }
        .btn:hover { background: #5a67d8; }
        footer { text-align: center; padding: 40px 0; color: #7f8c8d; }
    </style>
</head>
<body>
    <div class="container">
        <header>
            <h1>Welcome to Our Service</h1>
            <p>Reliable, fast, and secure solutions for your needs</p>
        </header>
        <div class="features">
            <div class="feature-card">
                <h3>High Performance</h3>
                <p>Built with cutting-edge technology to ensure the best experience with minimal latency and maximum throughput.</p>
            </div>
            <div class="feature-card">
                <h3>Secure & Private</h3>
                <p>Your data security is our top priority. We use industry-standard encryption to protect all communications.</p>
            </div>
            <div class="feature-card">
                <h3>Global Network</h3>
                <p>Access our services from anywhere in the world with our distributed network infrastructure.</p>
            </div>
        </div>
        <div class="cta">
            <h2>Get Started Today</h2>
            <p>Join thousands of satisfied users who trust our platform.</p>
            <a href="#" class="btn">Learn More</a>
            <a href="#" class="btn">Contact Us</a>
        </div>
        <footer>
            <p> Contact 2026 Our Service. All rights reserved.</p>
        </footer>
    </div>
</body>
</html>`;

function isBlockedDomain(host) {
  if (!host) return false;
  const hl = host.toLowerCase();
  for (const blocked of BLOCKED_DOMAINS) {
    if (hl === blocked || hl.endsWith('.' + blocked)) return true;
  }
  return false;
}

// ==========================================
// DNS CACHE & QUEUE LOGIC
// ==========================================
const dnsCache = new Map();
const dnsPending = new Map();

setInterval(() => {
  const now = Math.floor(Date.now() / 1000);
  for (const [host, entry] of dnsCache) {
    if (now >= entry.expires) dnsCache.delete(host);
  }
}, DNS_SWEEP * 1000);

function resolveAndSend(sock, payload, port, host, callback) {
  if (!host || host === '') return callback && callback('Empty Host');

  function safeSend(h) {
    if (!sock) return;
    sock.send(payload, port, h, callback);
  }

  if (/^\d+\.\d+\.\d+\.\d+$/.test(host) || host.includes(':')) {
    return safeSend(host);
  }

  const now = Math.floor(Date.now() / 1000);
  const entry = dnsCache.get(host);
  if (entry && now < entry.expires) {
    return safeSend(entry.address);
  }

  if (dnsPending.has(host)) {
    dnsPending.get(host).push({ payload, port, callback });
    return;
  }

  dnsPending.set(host, [{ payload, port, callback }]);

  dns.resolve4(host, (err, addresses) => {
    const queue = dnsPending.get(host);
    dnsPending.delete(host);

    if (!err && addresses && addresses[0]) {
      const addr = addresses[0];
      dnsCache.set(host, { address: addr, expires: now + DNS_TTL });
      if (queue) {
        for (const item of queue) {
          try {
            sock.send(item.payload, item.port, addr, item.callback);
          } catch (e) { /* ignore */ }
        }
      }
    } else {
      if (queue) {
        for (const item of queue) {
          if (item.callback) item.callback(err || 'Resolution Failed');
        }
      }
    }
  });
}

// ==========================================
// WEBSOCKET CODEC
// ==========================================
function createWsCodec() {
  function decodeWsFrame(buffer) {
    const blen = buffer.length;
    if (blen < 2) return null;

    const b1 = buffer[0];
    const b2 = buffer[1];
    const fin = (b1 >>> 7) === 1;
    const opcode = b1 & 0x0f;
    const masked = (b2 >>> 7) === 1;
    let payloadLen = b2 & 0x7f;

    let headerLen = 2;
    if (payloadLen === 126) {
      if (blen < 4) return null;
      payloadLen = (buffer[2] << 8) | buffer[3];
      headerLen = 4;
    } else if (payloadLen === 127) {
      if (blen < 10) return null;
      payloadLen = (buffer[6] * 16777216) + (buffer[7] << 16) + (buffer[8] << 8) + buffer[9];
      headerLen = 10;
    }

    let decMask;
    if (masked) {
      if (blen < headerLen + 4) return null;
      decMask = buffer.subarray(headerLen, headerLen + 4);
      headerLen += 4;
    }

    if (blen < headerLen + payloadLen) return null;

    let payload;
    if (masked && payloadLen > 0) {
      payload = Buffer.allocUnsafe(payloadLen);
      for (let i = 0; i < payloadLen; i++) {
        payload[i] = buffer[headerLen + i] ^ decMask[i & 3];
      }
    } else {
      payload = buffer.subarray(headerLen, headerLen + payloadLen);
    }

    return { fin, opcode, payload, consumed: headerLen + payloadLen };
  }

  function encodeWsFrame(opcode, payload) {
    const plen = payload.length;
    let wsHeaderLen = 2;

    if (plen > 65535) wsHeaderLen = 10;
    else if (plen > 125) wsHeaderLen = 4;

    const outBuf = Buffer.allocUnsafe(wsHeaderLen + plen);

    outBuf[0] = 0x80 | (opcode & 0x0f);
    if (plen <= 125) {
      outBuf[1] = plen;
    } else if (plen <= 65535) {
      outBuf[1] = 126;
      outBuf[2] = plen >>> 8;
      outBuf[3] = plen & 0xff;
    } else {
      outBuf[1] = 127;
      outBuf[2] = 0; outBuf[3] = 0; outBuf[4] = 0; outBuf[5] = 0;
      outBuf[6] = (plen >>> 24) & 0xff;
      outBuf[7] = (plen >>> 16) & 0xff;
      outBuf[8] = (plen >>> 8) & 0xff;
      outBuf[9] = plen & 0xff;
    }

    if (plen > 0) {
      payload.copy(outBuf, wsHeaderLen);
    }

    return outBuf;
  }

  function sendMuxFrame(opcode, meta, hasData, payload) {
    const metaLen = meta.length;
    const dataLen = hasData ? payload.length : 0;
    const payloadLen = 2 + metaLen + (hasData ? (2 + dataLen) : 0);

    let wsHeaderLen = 2;
    if (payloadLen > 65535) wsHeaderLen = 10;
    else if (payloadLen > 125) wsHeaderLen = 4;

    const outBuf = Buffer.allocUnsafe(wsHeaderLen + payloadLen);

    outBuf[0] = 0x80 | (opcode & 0x0f);
    if (payloadLen <= 125) {
      outBuf[1] = payloadLen;
    } else if (payloadLen <= 65535) {
      outBuf[1] = 126;
      outBuf[2] = payloadLen >>> 8;
      outBuf[3] = payloadLen & 0xff;
    } else {
      outBuf[1] = 127;
      outBuf[2] = 0; outBuf[3] = 0; outBuf[4] = 0; outBuf[5] = 0;
      outBuf[6] = (payloadLen >>> 24) & 0xff;
      outBuf[7] = (payloadLen >>> 16) & 0xff;
      outBuf[8] = (payloadLen >>> 8) & 0xff;
      outBuf[9] = payloadLen & 0xff;
    }

    let offset = wsHeaderLen;
    outBuf[offset++] = (metaLen >>> 8) & 0xff;
    outBuf[offset++] = metaLen & 0xff;

    if (metaLen > 0) {
      meta.copy(outBuf, offset);
      offset += metaLen;
    }

    if (hasData) {
      outBuf[offset++] = (dataLen >>> 8) & 0xff;
      outBuf[offset++] = dataLen & 0xff;
      if (dataLen > 0) {
        payload.copy(outBuf, offset);
      }
    }

    return outBuf;
  }

  return {
    decode: decodeWsFrame,
    encode: encodeWsFrame,
    sendMux: sendMuxFrame
  };
}

// ==========================================
// SHA1 + BASE64 (Handshake only, use Node crypto)
// ==========================================
function getAcceptKey(key) {
  const combined = key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
  return crypto.createHash('sha1').update(combined).digest('base64');
}

// ==========================================
// HTTP RESPONSE HELPERS
// ==========================================
function sendHttpResponse(client, status, contentType, body) {
  const statusTextMap = {
    200: 'OK',
    404: 'Not Found',
    301: 'Moved Permanently',
    302: 'Found',
    400: 'Bad Request'
  };
  const statusText = statusTextMap[status] || 'OK';

  const headers = `HTTP/1.1 ${status} ${statusText}\r\n` +
                  `Content-Type: ${contentType}\r\n` +
                  `Content-Length: ${body.length}\r\n` +
                  `Connection: close\r\n` +
                  `Cache-Control: no-cache, no-store, must-revalidate\r\n` +
                  `\r\n`;

  try {
    client.write(headers + body);
  } catch (e) { /* ignore */ }
}

// ==========================================
// SERVER HANDLER
// ==========================================
function handleConnection(client) {
  let state = 'HTTP';

  // Per-connection buffers
  const bufferDb = newDataBuffer();
  const wsStreamDb = newDataBuffer();
  const udpDb = newDataBuffer();
  const muxDb = newDataBuffer();
  const tcpDb = newDataBuffer();

  let target = null;
  let udpSocket = null;

  let targetHost = '';
  let targetPort = 0;
  let dead = false;
  let vlsStarted = false;
  let isMux = false;

  let tcpConnected = false;

  const muxTcpStreams = new Map();
  const muxUdpSockets = new Map();
  const muxUdpTargets = new Map();

  const wsCodec = createWsCodec();

  function destroyMuxId(id) {
    const st = muxTcpStreams.get(id);
    if (st) {
      if (st.handle) {
        st.handle.removeAllListeners('data');
        st.handle.removeAllListeners('drain');
        st.handle.removeAllListeners('error');
        st.handle.removeAllListeners('close');
      }
      if (st.buffer) dbClear(st.buffer);
      try { st.handle.destroy(); } catch (e) {}
      muxTcpStreams.delete(id);
    }
    const udp = muxUdpSockets.get(id);
    if (udp) {
      udp.removeAllListeners('message');
      udp.removeAllListeners('error');
      try { udp.close(); } catch (e) {}
      muxUdpSockets.delete(id);
    }
    muxUdpTargets.delete(id);
  }

  function destroy() {
    if (dead) return;
    dead = true;

    // Remove all listeners on main sockets to break closure cycles
    if (client) {
      client.removeAllListeners('data');
      client.removeAllListeners('drain');
      client.removeAllListeners('error');
      client.removeAllListeners('close');
    }
    if (target) {
      target.removeAllListeners('data');
      target.removeAllListeners('drain');
      target.removeAllListeners('error');
      target.removeAllListeners('close');
    }
    if (udpSocket) {
      udpSocket.removeAllListeners('message');
      udpSocket.removeAllListeners('error');
    }

    try { client.destroy(); } catch (e) {}
    if (target) { try { target.destroy(); } catch (e) {} target = null; }
    if (udpSocket) { try { udpSocket.close(); } catch (e) {} udpSocket = null; }

    for (const [k] of muxTcpStreams) destroyMuxId(k);
    for (const [k] of muxUdpSockets) destroyMuxId(k);
  }

  client.on('error', () => destroy());
  client.on('close', () => destroy());
  client.on('drain', () => {
    if (dead) return;
    if (target) target.resume();
    for (const [, st] of muxTcpStreams) {
      if (st.handle) st.handle.resume();
    }
  });

  function sendWs(opcode, payload) {
    if (dead) return true;
    return client.write(wsCodec.encode(opcode, payload));
  }

  function sendMuxMeta(meta, hasData, payload) {
    if (dead || client.destroyed) return true;
    return client.write(wsCodec.sendMux(2, meta, hasData, payload));
  }

  function tryParseVls(payload) {
    if (payload.length < 18) return null;
    if (payload[0] !== 0) return [false, 'Bad Version'];
    for (let i = 0; i < 16; i++) {
      if (payload[1 + i] !== TARGET_UUID_BYTES[i]) return [false, 'UUID Mismatch'];
    }

    const optLen = payload[17];
    let pos = 18 + optLen;
    if (payload.length < pos) return null;

    const cmd = payload[pos];
    pos += 1;

    if (cmd === 3) {
      return [true, cmd, '0.0.0.0', 0, pos];
    }

    if (payload.length < pos + 3) return null;
    const parsedPort = (payload[pos] << 8) | payload[pos + 1];
    pos += 2;

    const atyp = payload[pos];
    pos += 1;
    let parsedHost = '';

    if (atyp === 0x01) {
      if (payload.length < pos + 4) return null;
      parsedHost = `${payload[pos]}.${payload[pos+1]}.${payload[pos+2]}.${payload[pos+3]}`;
      pos += 4;
    } else if (atyp === 0x02) {
      if (payload.length < pos) return null;
      const hlen = payload[pos];
      pos += 1;
      if (payload.length < pos + hlen) return null;
      parsedHost = payload.toString('utf8', pos, pos + hlen);
      pos += hlen;
    } else if (atyp === 0x03) {
      if (payload.length < pos + 16) return null;
      const parts = [];
      for (let j = 0; j < 8; j++) {
        parts.push(((payload[pos + j*2] << 8) | payload[pos + j*2 + 1]).toString(16));
      }
      parsedHost = parts.join(':');
      pos += 16;
    } else if (atyp === 0x00) {
      parsedHost = '0.0.0.0';
    } else {
      return [false, `Unknown ATYP: ${atyp}`];
    }

    if (isBlockedDomain(parsedHost)) return [false, 'Blocked Domain'];
    if (cmd !== 1 && cmd !== 2) return [false, `Unknown Command: ${cmd}`];

    return [true, cmd, parsedHost, parsedPort, pos];
  }

  function processWsUdp(data) {
    if (data) dbAppend(udpDb, data);
    while (true) {
      const buf = dbToBuffer(udpDb);
      if (buf.length < 2) break;
      const len = (buf[0] << 8) | buf[1];
      if (buf.length >= 2 + len) {
        const packet = buf.subarray(2, 2 + len);
        dbConsume(udpDb, 2 + len);
        resolveAndSend(udpSocket, packet, targetPort, targetHost);
      } else break;
    }
  }

  function mbyte(meta, idx) {
    return (idx < meta.length) ? meta[idx] : 0;
  }

  function processMuxBuffer() {
    while (true) {
      const buf = dbToBuffer(muxDb);
      if (buf.length < 4) break;

      const metaLen = (buf[0] << 8) | buf[1];

      if (metaLen < 4 || metaLen > 65535) {
        dbConsume(muxDb, 1);
        break;
      }

      if (buf.length < 2 + metaLen) break;

      const meta = buf.subarray(2, 2 + metaLen);

      if (meta.length < 4) {
        dbConsume(muxDb, 3);
        break;
      }

      const b1 = meta[0];
      const b2 = meta[1];
      const b3 = meta[2];
      const b4 = meta[3];
      const id = (b1 << 8) | b2;
      const mCmd = b3;
      const hasData = (b4 & 1) === 1;
      let dataLen = 0;

      if (hasData) {
        if (buf.length < 2 + metaLen + 2) break;
        dataLen = (buf[2 + metaLen] << 8) | buf[3 + metaLen];
        if (buf.length < 2 + metaLen + 2 + dataLen) break;
      }

      let data = Buffer.alloc(0);
      if (hasData) {
        data = buf.subarray(4 + metaLen, 4 + metaLen + dataLen);
      }

      const frameLen = 2 + metaLen + (hasData ? (2 + dataLen) : 0);
      dbConsume(muxDb, frameLen);

      if (mCmd === 1) { // New Sub-connection
        const network = mbyte(meta, 4);
        const port = (mbyte(meta, 5) << 8) | mbyte(meta, 6);
        const atyp = mbyte(meta, 7);
        let host = '';

        if (metaLen < 8) {
          break;
        }

        if (atyp === 1) {
          if (metaLen < 12) break;
          host = `${mbyte(meta, 8)}.${mbyte(meta, 9)}.${mbyte(meta, 10)}.${mbyte(meta, 11)}`;
        } else if (atyp === 2) {
          const hlen = mbyte(meta, 8);
          if (hlen > 0 && metaLen >= 8 + 1 + hlen) {
            host = meta.toString('utf8', 9, 9 + hlen);
          } else {
            break;
          }
        } else if (atyp === 3) {
          if (metaLen < 24) break;
          const p = [];
          for (let j = 0; j < 8; j++) {
            p.push(((mbyte(meta, 8 + j*2) << 8) | mbyte(meta, 9 + j*2)).toString(16));
          }
          host = p.join(':');
        } else {
          break;
        }

        if (network === 1) { // TCP Mux
          const stream = { handle: null, connected: false, buffer: newDataBuffer() };
          muxTcpStreams.set(id, stream);

          stream.handle = net.createConnection({ host, port }, () => {
            stream.connected = true;
            const stbuf = dbToBuffer(stream.buffer);
            if (stbuf.length > 0) {
              try { stream.handle.write(stbuf); } catch (e) {}
              dbClear(stream.buffer);
            }
          });
          stream.handle.on('data', (reply) => {
            if (dead) return;
            const metaBuf = Buffer.from([
              (id >>> 8) & 0xff, id & 0xff,
              2, 1 // status keep, has data
            ]);
            if (!sendMuxMeta(metaBuf, true, reply)) {
              stream.handle.pause();
            }
          });
          stream.handle.on('close', () => {
            if (dead) return;
            const metaBuf = Buffer.from([
              (id >>> 8) & 0xff, id & 0xff,
              3, 0 // end, no data
            ]);
            sendMuxMeta(metaBuf, false, Buffer.alloc(0));
            destroyMuxId(id);
          });
          stream.handle.on('error', () => {
            destroyMuxId(id);
          });

        } else if (network === 2) { // UDP Mux / XUDP Initialization
          const u = dgram.createSocket('udp4');
          u.bind(0, '0.0.0.0');
          muxUdpSockets.set(id, u);
          muxUdpTargets.set(id, { host, port });

          u.on('message', (reply, rinfo) => {
            if (dead) return;
            const cleanIp = (rinfo.address || rinfo.ip || '0.0.0.0').replace(/^::ffff:/, '');
            const m = cleanIp.match(/^(\d+)\.(\d+)\.(\d+)\.(\d+)$/);
            let mMeta;
            if (m) {
              mMeta = Buffer.from([
                (id >>> 8) & 0xff, id & 0xff,
                2, 1, 2, // status keep, has data, UDP
                (rinfo.port >>> 8) & 0xff, rinfo.port & 0xff,
                1,
                parseInt(m[1], 10), parseInt(m[2], 10), parseInt(m[3], 10), parseInt(m[4], 10)
              ]);
            } else {
              mMeta = Buffer.from([
                (id >>> 8) & 0xff, id & 0xff,
                2, 1 // status keep, has data
              ]);
            }
            sendMuxMeta(mMeta, true, reply);
          });
          u.on('error', () => {
            destroyMuxId(id);
          });

          if (hasData && data.length > 0) {
            resolveAndSend(u, data, port, host);
          }
        }

      } else if (mCmd === 2) { // Keep Sub-connection (Data Transfer)
        if (metaLen > 4) {
          const network = mbyte(meta, 4);

          if (network === 2) {
            if (metaLen < 8) break;

            const port = (mbyte(meta, 5) << 8) | mbyte(meta, 6);
            const atyp = mbyte(meta, 7);
            let host = '';

            if (atyp === 1) {
              if (metaLen < 12) break;
              host = `${mbyte(meta, 8)}.${mbyte(meta, 9)}.${mbyte(meta, 10)}.${mbyte(meta, 11)}`;
            } else if (atyp === 2) {
              const hlen = mbyte(meta, 8);
              if (hlen > 0 && metaLen >= 8 + 1 + hlen) {
                host = meta.toString('utf8', 9, 9 + hlen);
              } else {
                break;
              }
            } else if (atyp === 3) {
              if (metaLen < 24) break;
              const p = [];
              for (let j = 0; j < 8; j++) {
                p.push(((mbyte(meta, 8 + j*2) << 8) | mbyte(meta, 9 + j*2)).toString(16));
              }
              host = p.join(':');
            } else {
              break;
            }

            muxUdpTargets.set(id, { host, port });

            if (!muxUdpSockets.has(id)) {
              const u = dgram.createSocket('udp4');
              u.bind(0, '0.0.0.0');
              muxUdpSockets.set(id, u);
              u.on('message', (reply, rinfo) => {
                if (dead) return;
                const cleanIp = (rinfo.address || rinfo.ip || '0.0.0.0').replace(/^::ffff:/, '');
                const m = cleanIp.match(/^(\d+)\.(\d+)\.(\d+)\.(\d+)$/);
                let mMeta;
                if (m) {
                  mMeta = Buffer.from([
                    (id >>> 8) & 0xff, id & 0xff,
                    2, 1, 2,
                    (rinfo.port >>> 8) & 0xff, rinfo.port & 0xff,
                    1,
                    parseInt(m[1], 10), parseInt(m[2], 10), parseInt(m[3], 10), parseInt(m[4], 10)
                  ]);
                } else {
                  mMeta = Buffer.from([
                    (id >>> 8) & 0xff, id & 0xff,
                    2, 1
                  ]);
                }
                sendMuxMeta(mMeta, true, reply);
              });
              u.on('error', () => {
                destroyMuxId(id);
              });
            }
          }
        }

        if (muxTcpStreams.has(id) && hasData && data.length > 0) {
          const st = muxTcpStreams.get(id);
          if (st.connected) {
            st.handle.write(data);
          } else {
            dbAppend(st.buffer, data);
          }
        } else if (muxUdpSockets.has(id) && muxUdpTargets.has(id) && hasData && data.length > 0) {
          const tgt = muxUdpTargets.get(id);
          resolveAndSend(muxUdpSockets.get(id), data, tgt.port, tgt.host);
        }

      } else if (mCmd === 3) { // End Sub-connection
        destroyMuxId(id);
      }
    }
  }

  client.on('data', (chunk) => {
    dbAppend(bufferDb, chunk);

    if (state === 'HTTP') {
      const buf = dbToBuffer(bufferDb);
      const eoh = buf.indexOf(Buffer.from('\r\n\r\n'));
      if (eoh === -1) return;

      const headerStr = buf.subarray(0, eoh + 4).toString('utf8');
      dbConsume(bufferDb, eoh + 4);

      const lines = headerStr.split('\r\n');
      const reqLine = lines[0];
      if (!reqLine) return destroy();

      const reqParts = reqLine.split(' ');
      const method = reqParts[0];
      const reqPath = reqParts[1];

      const headers = {};
      for (let i = 1; i < lines.length; i++) {
        const line = lines[i];
        const colon = line.indexOf(':');
        if (colon > 0) {
          const key = line.slice(0, colon).trim().toLowerCase();
          const value = line.slice(colon + 1).trim();
          headers[key] = value;
        }
      }

      if (method === 'GET' && headers['upgrade'] && headers['upgrade'].toLowerCase() === 'websocket') {
        if (!reqPath || !reqPath.includes(WSPATH)) {
          sendHttpResponse(client, 200, 'text/html; charset=utf-8', FAKE_INDEX_HTML);
          return destroy();
        }
        const key = headers['sec-websocket-key'];
        if (!key) {
          sendHttpResponse(client, 400, 'text/html; charset=utf-8', FAKE_INDEX_HTML);
          return destroy();
        }

        const accept = getAcceptKey(key);
        const responseHeaders = `HTTP/1.1 101 Switching Protocols\r\n` +
                                `Upgrade: websocket\r\n` +
                                `Connection: Upgrade\r\n` +
                                `Sec-WebSocket-Accept: ${accept}\r\n\r\n`;
        client.write(responseHeaders);
        state = 'WS';
      } else {
        sendHttpResponse(client, 200, 'text/html; charset=utf-8', FAKE_INDEX_HTML);
        return destroy();
      }
    }

    if (state === 'WS') {
      while (true) {
        const buf = dbToBuffer(bufferDb);
        if (buf.length === 0) break;
        const msg = wsCodec.decode(buf);
        if (!msg) break;
        dbConsume(bufferDb, msg.consumed);

        if (msg.opcode === 8) { // close
          return destroy();
        } else if (msg.opcode === 9) { // ping
          sendWs(10, msg.payload);
        } else if (msg.opcode === 1 || msg.opcode === 2 || msg.opcode === 0) { // text, binary, continuation
          let finalPayload = null;
          if (msg.opcode !== 0) {
            if (msg.fin) {
              finalPayload = msg.payload;
            } else {
              dbAppend(wsStreamDb, msg.payload);
            }
          } else {
            dbAppend(wsStreamDb, msg.payload);
            if (msg.fin) {
              finalPayload = dbToBuffer(wsStreamDb);
              dbClear(wsStreamDb);
            }
          }

          if (finalPayload) {
            if (!vlsStarted) {
              dbAppend(wsStreamDb, finalPayload);
              const parseBuf = dbToBuffer(wsStreamDb);
              const result = tryParseVls(parseBuf);

              if (result === null) {
                finalPayload = null;
              } else if (result[0] === false) {
                dbClear(wsStreamDb);
                sendHttpResponse(client, 200, 'text/html; charset=utf-8', FAKE_INDEX_HTML);
                return destroy();
              } else {
                vlsStarted = true;
                targetHost = result[2];
                targetPort = result[3];
                const headerEnd = result[4];

                sendWs(2, Buffer.from([0x00, 0x00]));

                const initialData = parseBuf.subarray(headerEnd);
                dbClear(wsStreamDb);

                if (result[1] === 1) {
                  if (initialData.length > 0) dbAppend(tcpDb, initialData);
                  target = net.createConnection({ host: targetHost, port: targetPort }, () => {
                    tcpConnected = true;
                    const tbuf = dbToBuffer(tcpDb);
                    if (tbuf.length > 0) {
                      if (!target.write(tbuf)) client.pause();
                      dbClear(tcpDb);
                    }
                  });
                  target.on('data', (d) => {
                    if (!sendWs(2, d)) target.pause();
                  });
                  target.on('drain', () => client.resume());
                  target.on('close', () => destroy());
                  target.on('error', () => destroy());

                } else if (result[1] === 2) {
                  udpSocket = dgram.createSocket('udp4');
                  udpSocket.bind(0, '0.0.0.0');
                  udpSocket.on('message', (reply) => {
                    const len = reply.length;
                    const prefix = Buffer.from([Math.floor(len / 256) % 256, len % 256]);
                    sendWs(2, Buffer.concat([prefix, reply]));
                  });
                  udpSocket.on('error', () => destroy());
                  if (initialData.length > 0) processWsUdp(initialData);

                } else if (result[1] === 3) {
                  isMux = true;
                  if (initialData.length > 0) {
                    dbAppend(muxDb, initialData);
                    processMuxBuffer();
                  }
                }
              }
            } else {
              if (isMux) {
                dbAppend(muxDb, finalPayload);
                processMuxBuffer();
              } else {
                if (target) {
                  if (tcpConnected) {
                    if (!target.write(finalPayload)) client.pause();
                  } else {
                    dbAppend(tcpDb, finalPayload);
                  }
                }
                if (udpSocket) processWsUdp(finalPayload);
              }
            }
          }
        }
      }
    }
  });
}

// ==========================================
// TLS DETECTION & DISPATCH
// A TLS ClientHello record starts with content-type 0x16 (Handshake).
// Peek at the first byte of each connection to decide whether to wrap it
// in a TLSSocket (WSS) or hand it to the plaintext handler (WS) directly,
// allowing both to be served on the same listening port.
// ==========================================
const server = net.createServer((socket) => {
  socket.on('error', () => { try { socket.destroy(); } catch (e) {} });

  socket.once('data', (chunk) => {
    socket.pause();
    socket.unshift(chunk);

    const looksLikeTls = chunk.length > 0 && chunk[0] === 0x16;

    if (looksLikeTls) {
      try {
        const tlsSocket = new tls.TLSSocket(socket, {
          isServer: true,
          cert: tlsCreds.cert,
          key: tlsCreds.key
        });
        tlsSocket.on('error', () => { try { socket.destroy(); } catch (e) {} });
        tlsSocket.on('secure', () => handleConnection(tlsSocket));
      } catch (e) {
        try { socket.destroy(); } catch (err) {}
      }
    } else {
      handleConnection(socket);
      socket.resume();
    }
  });
});

server.on('error', () => {});

// ==========================================
// CLIENT LINK (v2rayN compatible)
// Builds the vless:// URI from the generated values. The server itself
// learns nothing from the client; this is only what the client needs.
// ==========================================
function buildVlessUri() {
  const addr = process.env.SERVER_ADDR ||
    (HOST !== '0.0.0.0' && HOST !== '::' ? HOST : '0.0.0.0');
  const hostPart = addr.includes(':') ? `[${addr}]` : addr;

  const params = new URLSearchParams({
    encryption: 'none',
    security: 'tls',
    type: 'ws',
    host: addr,
    path: '/' + WSPATH,
    sni: addr,
    'vcn': addr
  });

  // Xray-core removed allowInsecure in v26.2.6 and rejects it outright
  // after 2026-08-01, so the certificate is pinned by its SHA-256 instead.
  // In alwaysdata mode the proxy serves a real certificate, so nothing is
  // pinned and the client validates it normally.
  if (!isAlwaysdata) params.set('pcs', CERT_SHA256);

  return `vless://${UUID}@${hostPart}:${LINK_PORT}?${params.toString()}#vless-server-ws`;
}

server.listen(PORT, HOST, () => {
  const uri = buildVlessUri();
  console.log(`Server listening on ${HOST}:${PORT}`);
  console.log(`VLESS URI : ${uri}`);
});

// ==========================================
// EXPORTS
// ==========================================
module.exports = server;
module.exports.server = server;
module.exports.isBlockedDomain = isBlockedDomain;
module.exports.resolveAndSend = resolveAndSend;
module.exports.createWsCodec = createWsCodec;
module.exports.getAcceptKey = getAcceptKey;
module.exports.sendHttpResponse = sendHttpResponse;
module.exports.generateSelfSignedCertificate = generateSelfSignedCertificate;
module.exports.buildVlessUri = buildVlessUri;