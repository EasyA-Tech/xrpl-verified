// Only synthetic identifiers and decoded field values are used.
const fs = require('node:fs')
const path = require('node:path')
const {createHash} = require('node:crypto')
const assert = require('node:assert/strict')
const {encode,decode} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')
const dir = process.argv[2] || path.resolve(__dirname,'../../evidence')
const expected = fs.readFileSync(path.join(dir,'delegate-bytes.txt'),'utf8').trim().split(/\r?\n/)
function account(n) {
  const b = Buffer.alloc(20)
  b.writeUInt32BE(n,16)
  return b
}
const a = account(42)
const b = account(21)
const owner = Buffer.from(Array.from({length:20},(_,i)=>i+1))
const target = Buffer.alloc(20,0x42)
const sponsor = Buffer.alloc(20,0x35)
const pairs = [[a,b],[b,a],[owner,target]]
const max = 'FFFFFFFFFFFFFFFF'
const zero = '0000000000000000'
function row(pair,ledger,id,permissions,extra) {
  return {
    LedgerEntryType:'Delegate',Flags:0,
    PreviousTxnLgrSeq:ledger,PreviousTxnID:id.padStart(64,'0'),
    OwnerNode:zero,Account:encodeAccountID(pair[0]),Authorize:encodeAccountID(pair[1]),
    Permissions:permissions.map(PermissionValue=>({Permission:{PermissionValue}})),
    ...extra
  }
}
const rows = [
  row(pairs[0],90210,'123',['OracleSet','CredentialAccept','PaymentMint'],{DestinationNode:zero}),
  row(pairs[0],90211,'124',['CredentialAccept','PaymentBurn'],{DestinationNode:zero}),
  row(pairs[1],90212,'125',['Payment'],{OwnerNode:max}),
  row(pairs[2],90213,'126',['TrustlineAuthorize','TrustlineFreeze','TrustlineUnfreeze',
    'AccountDomainSet','AccountEmailHashSet','AccountMessageKeySet','AccountTransferRateSet',
    'AccountTickSizeSet','PaymentMint','PaymentBurn'],{
    OwnerNode:'0000000000000007',DestinationNode:max,Sponsor:encodeAccountID(sponsor)
  })
]
const results = rows.map(r => {
  const b = encode(r)
  assert.deepEqual(decode(b),r)
  return b
})
assert.deepEqual(results.map(b=>b.length / 2),[135,127,110,214])
const inputs = pairs.map(([x,y])=>Buffer.concat([Buffer.from([0,0x45]),x,y]))
for (const b of inputs) results.push(b.toString('hex').toUpperCase())
for (const b of inputs) {
  results.push(createHash('sha512').update(b).digest('hex').slice(0,64).toUpperCase())
}
assert.deepEqual(results,expected)
console.log('PASS 10 Delegate buffers, 4 rows, 3 preimages and 3 SHA-512Half digests')
const earlier = fs.readFileSync(path.join(dir,'scenario-keys.txt'),'utf8').trim().split(/\r?\n/)
assert.deepEqual(pairs[0],[account(42),account(21)])
assert.equal(new Set([...earlier,results[7]]).size,3)
console.log('PASS distinct credential, domain and Delegate addresses in DelegateDemo.order')
