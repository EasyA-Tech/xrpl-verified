import DelegateFlow
import OracleOrigin

/-! A retained price has an actual last OracleSet event whose permission
    check passed in the mixed history. No later retained event touches that slot. -/
namespace XRPL.DelegateOrigin
open OracleCounters (total)
open DelegateFlow OracleLedger OracleOrigin OracleHistory

def Quiet (k : Slot) (s : World) : List Event → Prop
  | [] => True
  | e::es => (k = slot e → ¬Kept s e) ∧ Quiet k (step s e) es

def Produced (k : Slot) (s : World) (es : List Event) (e : Event) :=
  ∃ a b, es = a ++ e::b ∧ k = slot e ∧
    Kept (finish s a) e ∧ Quiet k (step (finish s a) e) b

variable {k : Slot} {s : World} {es : List Event} {src target : Source}
  {xs : Batch} {row : OracleCheck.Row}

theorem latest_event {start : Option Source} (last : latest k s start es = some target) :
    (Quiet k s es ∧ start = some target) ∨
    ∃ e, Produced k s es e ∧ recordAt e = some target := by
  induction es generalizing start s with
  | nil => exact .inl ⟨trivial,last⟩
  | cons e es ih =>
    rw [latest] at last
    rcases ih last with ⟨calm,same⟩ | ⟨v,⟨a,b,eq,loc,kept,q⟩,g⟩
    · by_cases hit : k = slot e ∧ Kept s e
      · rw [revise,if_pos hit] at same
        exact .inr ⟨e,⟨[],es,rfl,hit.1,hit.2,calm⟩,same⟩
      rw [revise,if_neg hit] at same
      exact .inl ⟨⟨fun loc ok => hit ⟨loc,ok⟩,calm⟩,same⟩
    · exact .inr ⟨v,⟨e::a,b,by simp [eq],loc,kept,q⟩,g⟩

theorem submission (ok : Coherent s) (blank : s.rows k = none)
    (live : (finish s (reports xs)).rows k = some row) :
    ∃ x ctx, Prior xs (.oracle ⟨.set x,ctx⟩) ∧
      Produced k s (reports xs) ⟨.set x,ctx⟩ ∧ From k row x ctx.close := by
  obtain ⟨x,c,latestAt,orig⟩ := from_empty ok blank live
  rcases latest_event latestAt with ⟨_,abs⟩ | ⟨⟨op,ctx⟩,src,eq⟩
  · contradiction
  cases op with
  | delete => contradiction
  | set y =>
    have both : y = x ∧ ctx.close = c := by simpa [recordAt] using eq
    obtain ⟨rfl,rfl⟩ := both
    refine ⟨y,ctx,admitted_oracle.mp ?_,src,orig⟩
    rcases src with ⟨a,b,h,_⟩
    rw [h]
    simp

theorem totals {p : OracleCounters.Scope} (ok : Coherent s) (room : OracleCounters.Room p s)
    (all : ∀ e, Prior xs (.oracle e) → OracleCounters.Covered p e) (a : Nat) :
    net a s (reports xs) = total (finish s (reports xs)) a (p.ids a) - total s a (p.ids a) :=
  ledger_total ok room (fun e mem => all e (admitted_oracle.mp mem)) a


end XRPL.DelegateOrigin
