import LocalPayment

/-! Executable regression checks for the already decoded local rules.
    All non-tag scalar values are opaque identifiers. This creates no
    signed transactions and makes no assertion of semantic admissibility. -/
namespace XRPL.DecodedFixture

open Template Registry Nested

def scalar (k : Nat) : Node := .scalar ⟨k,false,k⟩
def tagValue (kind : Nat) : Node := .scalar ⟨65538,kind == 0,kind⟩

/-- Minimal Payment in code order, with a decoded transaction type of zero. -/
def payment : List Node :=
  [tagValue 0,scalar 131076,scalar 393217,scalar 393224,scalar 458755,
    scalar 524289,scalar 524291]

def objectNode (k : Nat) (cs : List Node) : Node := .object ⟨k,false,k⟩ cs
def arrayNode (k : Nat) (cs : List Node) : Node := .array ⟨k,false,k⟩ cs

/-- Populate every required container. RawTransaction and ProposedTransaction
    have no registered inner schema in this model. Use the Payment shape for
    each body, without inferring any independent authorization or validity. -/
def sample (kind code : Nat) : Node :=
  match code with
  | 65538 => tagValue kind
  | 983064 => arrayNode code [objectNode 917536 [scalar 1703937,scalar 1703938]]
  | 983068 => arrayNode code [objectNode 917537 [scalar 458783,scalar 524292]]
  | 983069 => arrayNode code [objectNode 917519 [scalar 131124]]
  | 983070 => arrayNode code [objectNode 917538 payment]
  | 917543 => objectNode code payment
  | _ => scalar code

def sortNodes (xs : List Node) : List Node :=
  xs.mergeSort (fun a b => decide ((top a).code ≤ (top b).code))

def required (f : Format) : List Node :=
  sortNodes ((f.fields.filter (·.style == .required)).map (fun s => sample f.kind s.code))

def noMpt (_ : Field) := false

def demand (name : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError ("Decoded check failed for " ++ name))

def formats : IO Unit := do
  let mut fields := 0
  let mut arrays := 0
  let mut objects := 0
  for f in transactions do
    let cs := required f
    let some slots := Decoded.check true f.kind cs noMpt
      | throw (IO.userError s!"Required input rejected for kind {f.kind}")
    let full := cs.map top
    demand "full selection" (SignedFields.getSortedFields true slots == full)
    demand "signing selection" (SignedFields.getSortedFields false slots ==
      full.filter (fun x => !(SigningMask.excluded.contains x.code)))
    for x in cs do
      fields := fields + 1
      match x with
      | .scalar _ => pure ()
      | .array _ ys =>
        demand "nonempty array" (!ys.isEmpty)
        arrays := arrays + 1
      | .object _ ys =>
        demand "nonempty object" (!ys.isEmpty)
        objects := objects + 1
      let key := (top x).code
      let missing := cs.filter (fun n => (top n).code != key)
      demand s!"missing {f.kind}/{key}" (Decoded.check true f.kind missing noMpt).isNone
      demand s!"duplicate {f.kind}/{key}" (Decoded.check false f.kind (cs ++ [x]) noMpt).isNone
  demand "coverage" (transactions.length == 86 && fields == 591 && arrays == 4 && objects == 1)
  IO.println s!"formats {transactions.length} required {fields} arrays {arrays} objects {objects}"
  IO.println s!"missing {fields} duplicates {fields}"

def signer (signature : Bool) : Node :=
  objectNode 917520 ([scalar 458755] ++ (if signature then [scalar 458756] else []) ++
    [scalar 524289])

/-- SignerEntry has a valid body of its own but is the wrong type for Signers. -/
def otherElement : Node := objectNode 917515 [scalar 65539,scalar 524289]

def multi (entry : Node) : List Node :=
  let base := payment.map (fun x =>
    if (top x).code = 458755 then Node.scalar ⟨458755,true,0⟩ else x)
  base ++ [arrayNode 983043 [entry]]

def codes (allFields : Bool) (out : List Slot) :=
  (SignedFields.getSortedFields allFields out).map Field.code

def paymentChecks : IO Unit := do
  let expected := [65538,131076,393217,393224,458755,524289,524291]
  let some bare := Decoded.check true 0 payment noMpt
    | throw (IO.userError "Minimal Payment rejected")
  demand "Payment selection" (codes true bare == expected && codes false bare == expected)
  demand "strict order" (Decoded.check true 0 payment.reverse noMpt).isNone
  demand "relaxed order" (Decoded.check false 0 payment.reverse noMpt == some bare)
  demand "wrong type value" (Decoded.check true 0 (tagValue 1 :: payment.tail) noMpt).isNone
  demand "MPT Fee" (Decoded.check true 0 payment (fun x => x.code == 393224)).isNone
  demand "MPT Amount" (Decoded.check true 0 payment (fun x => x.code == 393217) == some bare)
  let single := sortNodes (scalar 458756 :: payment)
  let some signed := Decoded.check true 0 single noMpt
    | throw (IO.userError "Payment with TxnSignature rejected")
  demand "TxnSignature omission" (codes true signed ==
    [65538,131076,393217,393224,458755,458756,524289,524291] && codes false signed == expected)
  let some withSigners := Decoded.check true 0 (multi (signer true)) noMpt
    | throw (IO.userError "Payment with Signers rejected")
  demand "Signers omission" (codes true withSigners == expected ++ [983043] &&
    codes false withSigners == expected)
  demand "missing inner TxnSignature" (Decoded.check true 0 (multi (signer false)) noMpt).isNone
  demand "valid SignerEntry" (visit otherElement)
  demand "wrong Signers element" (Decoded.check true 0 (multi otherElement) noMpt).isNone
  IO.println "payment order tag mpt mask signers OK"

/-- The outer Memos array is at depth 1. A chain of n Memo objects
    puts the final leaf at n+2. Memo has no inner template. -/
def chain (leaf : Node) : Nat → Node
  | 0 => leaf
  | n+1 => objectNode 917514 [chain leaf n]

def memoCheck (entries : List Node) : Bool :=
  (Decoded.check true 0 (payment ++ [arrayNode 983049 entries]) noMpt).isSome

def memoChecks : IO Unit := do
  let data := scalar 458765
  let memo := objectNode 917514 [data]
  demand "repeated array elements" (memoCheck [memo,memo])
  let dup := objectNode 917514 [data,.scalar ⟨458765,false,2⟩]
  demand "duplicate code inside Memo" (!memoCheck [dup])
  demand "wrong Memos representation"
    (Decoded.check true 0 (payment ++ [scalar 983049]) noMpt).isNone
  -- The empty terminal Memo isolates the object limit from its children's.
  let objectLeaf := Node.object ⟨917514,true,0⟩ []
  for leaf in [data,objectLeaf] do
    demand "depth 10" (memoCheck [chain leaf 8])
    demand "depth 11" (!memoCheck [chain leaf 9])
  IO.println "memo depth 10 11 duplicates OK"

def d : LocalChecks.Data := ⟨noMpt, fun _ => some [], fun _ => [[1]]⟩

def localTests : IO Unit := do
  let mut accepted := 0
  for f in transactions do
    let xs := required f
    let ok := LocalChecks.localChecks d f.kind xs
    demand "pseudo exclusion" (ok == (f.kind < 100))
    if ok then accepted := accepted + 1
  demand "eligible samples" (accepted == 83)
  for n in [31,32,918744,918745] do
    demand "measured size" ((LocalChecks.read d n payment).isSome == decide (32 ≤ n ∧ n ≤ 918744))
  let badDest := payment.map (fun x =>
    if (top x).code = 524291 then Node.scalar ⟨524291,true,0⟩ else x)
  demand "default destination" (!LocalChecks.localChecks d 0 badDest)
  let paths := payment ++ [scalar 1179649]
  demand "paths" (LocalChecks.localChecks d 0 paths &&
    !LocalChecks.localChecks {d with paths := fun _ => [[1,0]]} 0 paths)
  let memo := fun code => payment ++ [arrayNode 983049 [objectNode 917514 [scalar code]]]
  for size in [1019,1020] do
    let ctx := {d with payload := fun _ => some (List.replicate size 255)}
    demand "memo size" (LocalChecks.localChecks ctx 0 (memo 458765) == (size == 1019))
  demand "memo symbols" (!LocalChecks.localChecks
    {d with payload := fun _ => some [32]} 0 (memo 458764))
  let batch := fun (count sigs : Nat) content =>
    [tagValue 71,scalar 131076,scalar 393224,scalar 458755,scalar 524289,
     arrayNode 983070 (List.replicate count (objectNode 917538 content)),
     arrayNode 983071 (List.replicate sigs (objectNode 917539 [scalar 524289]))]
  demand "batch maximum" (LocalChecks.localChecks d 71 (batch 8 24 payment))
  demand "empty batch shape" (LocalChecks.localChecks d 71 (batch 0 0 []))
  demand "excess batch" (!LocalChecks.localChecks d 71 (batch 9 0 payment))
  demand "excess signers" (!LocalChecks.localChecks d 71 (batch 1 25 payment))
  demand "nested batch" (!LocalChecks.localChecks d 71 (batch 1 0 (batch 1 0 payment)))
  demand "invalid inner" (!LocalChecks.localChecks d 71 (batch 1 0 badDest))
  demand "missing inner type" (!LocalChecks.localChecks d 71 (batch 1 0 payment.tail))
  IO.println "local 83 pseudo 3 length account paths memos batch OK"

#eval show IO Unit from do
  formats
  paymentChecks
  memoChecks
  localTests

end XRPL.DecodedFixture
