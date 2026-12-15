import PayClose
import PayEffects
import PayFootprint

/-! The bytes at the only transaction index are computed from the actual
    callbacks. The payment tree between application and system edits also
    projects pointwise to the executed journal. -/
namespace XRPL.PayResult
open SHAMap
open StoredPayment (Accepted Crypto)
open PaySchedule (input Closed)
open PayDispatch (blocked stage code)
open PayExecute (id receipt)
open PayInput (Case Ready load baseAt)
open PayFootprint (entries body)
open RootCodec (Row)
open PaymentPacket (Packet)
open SHAHalf (hash)

def changes (c : Case) := entries c (stage c) (id c)
def mark (c : Case) : Record.Mark := ⟨receipt c,(code c).toNat,Footprint.nodes (changes c)⟩

variable {c : Case} {e : Crypto} {f : StoredPolicy.Fees} {par : Finality.Header}
  {t u : Tree} {bs : List Nat} {p : Packet} {x y : Row} {clock : Seal.Timing}
  {rules : Activation.Rules} {ms : List Record.Mark} {b : Seal.Block}
  {edits : List Mutation.Edit}

theorem label (c : Case) : Record.labels [mark c] (receipt c) = body c (id c) 0 := by
  simp only [Record.labels,Indexed.metadata,List.map_cons,List.map_nil,mark,
    Indexed.position,Record.result,Record.nodes,Record.find,if_pos rfl]
  rfl

theorem exact_changes (ok : Accepted e f par t bs p x y) (rules : Activation.Rules) :
    let z := input rules e par t p x y
    changes z = PayEffects.expected e p x y (par.seq.val+1) (blocked z) := by
  let z := input rules e par t p x y
  have h : Ready z := PayInput.accepted _ _ ok
  change changes z = PayEffects.expected _ _ _ _ _ (blocked z)
  rw [changes,PayFootprint.exact_entries h,PayFootprint.expected,stage,PayEffects.expected]
  cases blocked z <;> rfl

theorem effects (ok : Accepted e f par t bs p x y)
    (cl : Closed rules e f par clock t bs p x y edits ms b) :
    let z := input rules e par t p x y
    ms = [mark z] ∧ ∃ v, PayEffects.Result e par t p x y (blocked z) v (changes z) ∧
      Mutation.commit v edits = some b.state.tree := by
  let z := input rules e par t p x y
  have codes := PaySchedule.codes cl
  obtain ⟨_,closed⟩ := cl
  obtain ⟨g,v,exe,done,_⟩ := RootMachine.check_block closed
  rw [closed.sequence] at exe
  change RootMachine.execute e.index hash _ g t [receipt z] = some (ms,v) at exe
  obtain ⟨w,cs,hit,res⟩ := PayEffects.total closed.start.storedOk ok (blocked z)
  change RootMachine.effect e.index hash _ t (receipt z) = some (w,cs) at hit
  simp only [RootMachine.execute,hit,Option.bind_eq_bind,Option.some_bind] at exe
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj exe)
  have rc : (code z).toNat = g (receipt z) := codes _ List.mem_cons_self
  have eq : cs = changes z := res.changes.trans (exact_changes ok rules).symm
  subst cs
  exact ⟨by rw [←rc]; rfl,_,res,done⟩

theorem frame {k : Key} (eq : lookup k 0 u = lookup k 0 t) (other : StateTable.Base) :
    baseAt other u k = baseAt other t k := by
  simp only [baseAt,StoredPayment.row,RootView.read,eq]

theorem balances (ok : Accepted e f par t bs p x y)
    (res : PayEffects.Result e par t p x y (blocked (input rules e par t p x y))
      u (changes (input rules e par t p x y))) (other : StateTable.Base) :
    PayCertificate.final (load other rules e par t p x y) = baseAt other u := by
  let z := load other rules e par t p x y
  have h : Ready z := PayInput.accepted other rules ok
  change PayEffects.Result e par t p x y (blocked z) u _ at res
  change PayCertificate.final z = baseAt other u
  have src := PayInput.reading other res.source
  have dst := PayInput.reading other res.dest
  funext k
  by_cases left : k = z.src
  · subst k
    cases q : blocked z
    · rw [(PayCertificate.success h q).1]
      rw [q] at src
      exact src.symm
    · rw [(PayCertificate.retry h q).1]
      rw [q] at src
      exact src.symm
  by_cases right : k = z.dst
  · subst k
    cases q : blocked z
    · rw [(PayCertificate.success h q).2.1]
      rw [q] at dst
      exact dst.symm
    · rw [(PayCertificate.retry h q).2.1]
      rw [q] at dst
      exact dst.symm
  have unchanged : z.base k = baseAt other u k :=
    (frame (res.frame k left (fun _ => right)) other).symm
  cases q : blocked z
  · exact ((PayCertificate.success h q).2.2 k left right).trans unchanged
  · exact ((PayCertificate.retry h q).2.2 k left).trans unchanged

theorem plain (ok : Accepted e f par t bs p x y)
    (cl : Closed rules e f par clock t bs p x y [] ms b) (other : StateTable.Base) :
    PayCertificate.final (load other rules e par t p x y) = baseAt other b.state.tree := by
  obtain ⟨_,v,res,done⟩ := effects ok cl
  change some v = some b.state.tree at done
  obtain rfl := Option.some.inj done
  exact balances ok res other

end XRPL.PayResult
