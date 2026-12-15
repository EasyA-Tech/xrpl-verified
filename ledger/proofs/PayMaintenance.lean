import PayResult
import HistoryPayment

/-! LedgerHashes entries are distinguishable from every AccountRoot in
    the supported codec. Carry the accounting projection past maintenance. -/
namespace XRPL.PayMaintenance
open SHAMap
open PayInput (baseAt load)
open PayResult (effects balances)
open StoredPayment (Accepted Crypto)
open PaySchedule (Closed)
open RootCodec (Row)
open PaymentPacket (Packet)
open SHAHalf (hash)

variable {t v w : Tree} {k : Key} {par : Finality.Header} {old hist : Option SkipEntry.Row}

theorem disjoint (a : SkipEntry.Row) : RootCodec.decode (SkipEntry.encode a) = none := by
  cases h : RootCodec.decode (SkipEntry.encode a) with
  | none => rfl
  | some r =>
    have eq := congrArg (fun xs => xs[2]?) (RootCodec.decode_iff.mp h).2
    change (some 104 : Option (Fin 256)) = some 97 at eq
    contradiction

theorem hidden (other : StateTable.Base)
    (eq : lookup k 0 v = old.map SkipEntry.encode) : baseAt other v k = other k := by
  cases old <;> simp [baseAt,StoredPayment.row,RootView.read,eq,disjoint]

theorem known {ed : Mutation.Edit} (m : ed ∈ SkipClose.plan hash par old hist)
    (present : SkipClose.present t hash par.seq.val old hist = true) :
    (∃ a : Option SkipEntry.Row, lookup ed.key 0 t = a.map SkipEntry.encode) ∧
    (∃ a, ed.value = some (SkipEntry.encode a)) := by
  obtain ⟨rr,hh⟩ := (SkipClose.present_iff ..).mp present
  by_cases due : par.seq.val % 256 = 0
  · simp [SkipClose.plan,SkipEntry.edits,due] at m
    rcases m with rfl|rfl <;> rw [SkipEntry.write_key,SkipEntry.write_value]
    · exact ⟨⟨_,(hh due).1⟩,_,rfl⟩
    · exact ⟨⟨_,rr⟩,_,rfl⟩
  simp [SkipClose.plan,SkipEntry.edits,due] at m
  subst ed
  rw [SkipEntry.write_key,SkipEntry.write_value]
  exact ⟨⟨_,rr⟩,_,rfl⟩

theorem preserved (stored : Mutation.canonical v)
    (present : SkipClose.present t hash par.seq.val old hist = true)
    (before : ∀ ed ∈ SkipClose.plan hash par old hist, lookup ed.key 0 v = lookup ed.key 0 t)
    (done : Mutation.commit v (SkipClose.plan hash par old hist) = some w)
    (other : StateTable.Base) : baseAt other v = baseAt other w := by
  funext j
  by_cases hit : ∃ ed ∈ SkipClose.plan hash par old hist, ed.key = j
  · obtain ⟨ed,mem,rfl⟩ := hit
    obtain ⟨⟨a,pre⟩,⟨b,post⟩⟩ := known mem present
    have prior := (before ed mem).trans pre
    have next := (Mutation.committed_value stored.1
      (SkipClose.ready_plan present).1 done mem).trans post
    exact (hidden other prior).trans (hidden (old := some b) other next).symm
  exact PayResult.frame (Mutation.untouched stored.1 done
    (fun ed mem eq => hit ⟨ed,mem,eq⟩)).symm other

variable {e : Crypto} {f : StoredPolicy.Fees} {bs : List Nat} {p : Packet} {x y : Row}
  {clock : Seal.Timing} {rules : Activation.Rules} {ms : List Record.Mark} {b : Seal.Block}

theorem history (ok : Accepted e f par t bs p x y)
    (present : SkipClose.present t hash par.seq.val old hist = true)
    (cl : Closed rules e f par clock t bs p x y (SkipClose.plan hash par old hist) ms b)
    (other : StateTable.Base) :
    PayCertificate.final (load other rules e par t p x y) = baseAt other b.state.tree := by
  obtain ⟨_,v,res,done⟩ := effects ok cl
  obtain ⟨_,closed⟩ := cl
  refine (balances ok res other).trans (preserved res.canonical present ?_ done other)
  intro ed mem
  exact res.frame _ (closed.maintenance ed mem p.src) (fun _ => closed.maintenance ed mem p.dst)

end XRPL.PayMaintenance
