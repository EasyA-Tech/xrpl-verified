// Synthetic values only. Rebuild all row and keylet bytes independently.
const fs = require('node:fs')
const path = require('node:path')
const {createHash} = require('node:crypto')
const assert = require('node:assert/strict')
const {encode,decode} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')
const dir = process.argv[2] || path.resolve(__dirname,'../../evidence')
const expected = fs.readFileSync(path.join(dir,'cred-bytes.txt'),'utf8').trim().split(/\r?\n/)
const subject = Buffer.from(Array.from({length:20},(_,i)=>i+1))
const issuer = Buffer.alloc(20,0x42)
const Subject = encodeAccountID(subject)
const Issuer = encodeAccountID(issuer)
const Sponsor = encodeAccountID(Buffer.alloc(20,0x35))
const CredentialType = '43FF00'
const issued = {
  LedgerEntryType:'Credential', Flags:0, Issuer, Subject, CredentialType,
  IssuerNode:'0000000000000007', SubjectNode:'FFFFFFFFFFFFFFFF',
  PreviousTxnLgrSeq:90210, PreviousTxnID:'0123456789ABCDEF'.padStart(64,'0'),
  URI:'616263', Expiration:1700000000
}
const accepted = {
  ...issued, Flags:0x10000, Sponsor, PreviousTxnLgrSeq:90211,
  PreviousTxnID:'123456'.padStart(64,'0')
}
const own = {
  LedgerEntryType:'Credential', Flags:0x10000, Issuer, Subject:Issuer, CredentialType:'01',
  IssuerNode:'0000000000000000', PreviousTxnLgrSeq:90212,
  PreviousTxnID:'123457'.padStart(64,'0')
}
const first = {Credential:{Issuer:Subject,CredentialType:'01'}}
const second = {Credential:{Issuer,CredentialType}}
const domain = {
  LedgerEntryType:'PermissionedDomain', Flags:0, Owner:Subject, Sequence:759,
  OwnerNode:'0000000000000009', PreviousTxnLgrSeq:90213,
  PreviousTxnID:'123458'.padStart(64,'0'), AcceptedCredentials:[first,second]
}
const revised = {
  ...domain, Sponsor, PreviousTxnLgrSeq:90214, PreviousTxnID:'123459'.padStart(64,'0'),
  AcceptedCredentials:[second]
}
const results = []
for (const row of [issued,accepted,own,domain,revised]) {
  const bytes = encode(row)
  assert.deepEqual(decode(bytes),row)
  results.push(bytes)
}
const pair = Buffer.concat([issuer,Buffer.from(CredentialType,'hex')])
const seq = Buffer.alloc(4)
seq.writeUInt32BE(domain.Sequence)
const inputs = [
  Buffer.concat([Buffer.from([0,0x44]),subject,pair]),
  Buffer.concat([Buffer.from([0,0x6d]),subject,seq]),
  pair
]
for (const b of inputs) results.push(b.toString('hex').toUpperCase())
for (const b of inputs) {
  results.push(createHash('sha512').update(b).digest('hex').slice(0,64).toUpperCase())
}
assert.deepEqual(results,expected)
console.log('PASS 11 credential and domain buffers, 5 rows, 3 preimages and 3 SHA-512Half digests')
