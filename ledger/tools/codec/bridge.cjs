// Offline synthetic bridge statement cross-check. No signature or account secrets.
const fs = require('node:fs')
const path = require('node:path')
const {createHash} = require('node:crypto')
const assert = require('node:assert/strict')
const {encode,decode} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')
const dir = process.argv[2] || path.resolve(__dirname, '../../evidence')
const expected = fs.readFileSync(path.join(dir, 'bridge-bytes.txt'), 'utf8').trim().split(/\r?\n/)
const account = n => encodeAccountID(Buffer.from(BigInt(n).toString(16).padStart(40,'0'),'hex'))
const results = []
for (const WasLockingChainSend of [0,1]) {
  const shared = {
    XChainBridge: {
      LockingChainDoor: account(12345),
      LockingChainIssue: {currency:'XRP'},
      IssuingChainDoor: account((1n<<160n)-1n),
      IssuingChainIssue: {currency:'XRP'}
    },
    OtherChainSource: account((1n<<159n)+1n),
    AttestationRewardAccount: account(0x11223344),
    WasLockingChainSend
  }
  const Destination = account(70001)
  for (const [fields,length] of [
    [{XChainClaimID:'0000000000000001', Amount:'1000000'},153],
    [{Destination, Amount:'1', XChainClaimID:'0000000089ABCDEF'},175],
    [{Destination, SignatureReward:'125', Amount:'987654321',
      XChainAccountCreateCount:'0123456789ABCDEF'},185]
  ]) {
    const msg = {...shared,...fields}
    const hex = encode(msg)
    assert.deepEqual(decode(hex),msg)
    assert.equal(hex.length,2*length)
    const digest = createHash('sha512').update(Buffer.from(hex,'hex')).digest('hex').slice(0,64)
    results.push(hex,digest.toUpperCase())
  }
}
assert.deepEqual(results,expected)
console.log('PASS 12 bridge buffers, 6 native witness messages and 6 SHA-512Half digests')
