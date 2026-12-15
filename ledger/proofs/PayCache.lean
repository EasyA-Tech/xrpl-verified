import PayClose

/-! Materialize both SHA-512Half account keys once for an interpreted payment run.
    Each slot comes with its byte equality. No distinctness premise is needed. -/
namespace XRPL.PayCache
open SHAMap
open SHAHalf (accountKey firstHalf)
open StoredPayment (Crypto)

structure Pair where
  a : Nat
  b : Nat
  left : Blob
  right : Blob
  left_ok : left = List.ofFn (accountKey a)
  right_ok : right = List.ofFn (accountKey b)

def pair (a b : Nat) : Pair :=
  ⟨a,b,List.ofFn (accountKey a),List.ofFn (accountKey b),rfl,rfl⟩

def index (c : Pair) (x : Nat) : Key :=
  if x == c.a then firstHalf c.left
  else if x == c.b then firstHalf c.right
  else accountKey x

def crypto (c : Pair) (e : Crypto) : Crypto := {e with index := index c}

theorem index_eq (c : Pair) : index c = accountKey := by
  funext x
  simp only [index,beq_iff_eq,c.left_ok,c.right_ok,DigestBridge.restore]
  split
  · subst x; rfl
  split
  · subst x; rfl
  rfl

theorem real (c : Pair) (e : Crypto) : (crypto c e).index = accountKey := index_eq c

theorem same (c : Pair) (e : Crypto) (h : e.index = accountKey) : crypto c e = e := by
  rw [crypto,index_eq,← h]

theorem build_iff (c : Pair) (e : Crypto) {r : Activation.Rules} {f : StoredPolicy.Fees}
    {par : Finality.Header} {clock : Seal.Timing} {t : Tree} {bs : List Nat}
    {ms : List Record.Mark} {b : Seal.Block} (canon : Mutation.canonical t)
    (rootOk : par.state = root SHAHalf.hash t) :
    PayExecute.build r (crypto c e) f par clock t bs = some (ms,b) ↔
      ∃ p x y, StoredPayment.Accepted (crypto c e) f par t bs p x y ∧
        PaySchedule.Closed r (crypto c e) f par clock t bs p x y [] ms b :=
  PayClose.build_iff (real c e) canon rootOk

end XRPL.PayCache
