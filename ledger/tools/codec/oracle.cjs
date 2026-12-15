// Synthetic values only. This checks the binary codec, not the signatures.
const fs = require('node:fs')
const path = require('node:path')
const {createHash} = require('node:crypto')
const assert = require('node:assert/strict')
const {encode,decode,encodeForSigning} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')
const dir = process.argv[2] || path.resolve(__dirname,'../../evidence')
const expected = fs.readFileSync(path.join(dir,'oracle-bytes.txt'),'utf8').trim().split(/\r?\n/)
const account = Buffer.from(Array.from({length:20},(_,i)=>i+1))
const Owner = encodeAccountID(account)
const oracle = {
  LedgerEntryType:'Oracle', Flags:0, Owner, OwnerNode:'0000000000000007',
  Provider:'616263', AssetClass:'4658'
}
const tx = {
  Account:Owner, OracleDocumentID:759, Fee:'12',
  SigningPubKey:'ED'+'02'.repeat(32), TxnSignature:'03'.repeat(64)
}
function pair(BaseAsset,QuoteAsset,price,scale) {
  const PriceData = {BaseAsset,QuoteAsset}
  if (price !== undefined) PriceData.AssetPrice = price.toString(16).padStart(16,'0').toUpperCase()
  if (scale !== undefined) PriceData.Scale = scale
  return {PriceData}
}
const previous = {
  ...oracle, PreviousTxnLgrSeq:90210, LastUpdateTime:1700000000,
  PreviousTxnID:'0123456789ABCDEF'.padStart(64,'0'), URI:'78797A',
  PriceDataSeries:[pair('USD','EUR',150,2),pair('XRP','USD',42,1),pair('EUR','XRP',9)]
}
const edits = [
  pair('USD','EUR'),pair('XRP','USD',(1n<<64n)-1n,20),pair('XRP','EUR',0)
]
const updated = {
  ...oracle, PreviousTxnLgrSeq:90211, LastUpdateTime:1700000010,
  PreviousTxnID:'123456'.padStart(64,'0'), URI:'737263', OracleDocumentID:759,
  PriceDataSeries:[edits[2],edits[1],pair('EUR','XRP')]
}
const set = {
  ...tx, TransactionType:'OracleSet', Sequence:1234, LastUpdateTime:1700000010,
  URI:'737263', AssetClass:'4658', Provider:'616263', PriceDataSeries:edits
}
const del = {...tx, TransactionType:'OracleDelete', Sequence:1235}
const results = []
for (const msg of [previous,updated,set,del]) {
  const bytes = encode(msg)
  assert.deepEqual(decode(bytes),msg)
  results.push(bytes)
  if (msg.TransactionType) results.push(encodeForSigning(msg))
}
const index = Buffer.alloc(26)
index.writeUInt16BE(0x52,0)
account.copy(index,2)
index.writeUInt32BE(tx.OracleDocumentID,22)
results.push(index.toString('hex').toUpperCase())
for (const i of [3,5,6]) {
  const hash = createHash('sha512').update(Buffer.from(results[i],'hex')).digest('hex')
  results.push(hash.slice(0,64).toUpperCase())
}
assert.deepEqual(results,expected)
console.log('PASS 10 oracle buffers, 2 rows, 2 transactions, 2 signing inputs, 1 keylet input and 3 SHA-512Half digests')
