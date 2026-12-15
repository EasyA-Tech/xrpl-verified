import LegacyMptBridge

/-! For the earlier profiles, a quote and a possibly repeated cost
calculation inside accountSend are distinct operations. -/
namespace XRPL.LegacyMptOld
open LegacyMpt LegacyMptQuote LegacyMptNumber LegacyMptNumberLaw
open LegacyMptSend LegacyMptResult LegacyMptBridge
open MptEndpoint (ceiling)

variable {g : Gates} {c : Config} {x : Request} {f : Facts} {n : Nat} {s : Sheet}

theorem selected (oldGate : g.cleanup = false) :
    quote g x (provide c x f) = .deliver n ↔
    (∃ k, multiply c x.want (rate x f) = some k ∧
      ((k ≤ x.budget ∧ n = x.want) ∨
       (x.budget < k ∧ x.allowPartial = true ∧ divide c x.budget (rate x f) = some n))) ∧
       enough x n = true := by
  have a := old_iff (f := provide c x f) (x := x) (n := n)
  have z : quote g x (provide c x f) = .deliver n ↔
      old x (provide c x f) = .deliver n ∧ enough x n = true := by
    clear a
    cases h : old x (provide c x f) <;> simp [LegacyMpt.quote,oldGate,h]
    split <;> simp_all
    all_goals intro eq; subst n; assumption
  exact z.trans (and_congr_left' a)

theorem representable (oldGate : g.cleanup = false)
    (w : x.want ≤ ceiling) (b : x.budget ≤ ceiling)
    (h : (run g x (provide c x f)).attempted = some n) : n ≤ ceiling := by
  obtain ⟨⟨k,_,v⟩,_⟩ := (selected oldGate).mp (attempted_iff.mp h).2
  rcases v with ⟨_,rfl⟩|⟨_,_,z⟩
  · exact w
  · exact checked_divide b z

theorem pre_send_throw (oldGate : g.cleanup = false) :
    (run g x (provide c x f)).threw = true ↔ gate x f = 0 ∧
      (multiply c x.want (rate x f) = none ∨
       (x.allowPartial = true ∧
        (∃ k, multiply c x.want (rate x f) = some k ∧ x.budget < k) ∧
        divide c x.budget (rate x f) = none)) := by
  rw [throws_iff]
  simp only [oldGate,provide,true_and,gate]

theorem send_throw (oldGate : g.cleanup = false) :
    charge g x s (provide c x f) (fun a => multiply c a f.rate) n = none ↔
      n ≠ 0 ∧ x.source ≠ x.destination ∧ s.maximum.isSome ∧ holders x = true ∧
        multiply c n f.rate = none := by
  cases h : s.maximum <;> simp only [charge,send,h,fare,oldGate,Bool.false_eq_true,if_false]
  · split <;> simp
  repeat' split
  all_goals simp_all [holders] <;> omega

theorem full_defined (oldGate : g.cleanup = false) (s : Sheet)
    (h : (run g x (provide c x f)).attempted = some x.want) :
    (charge g x s (provide c x f) (fun a => multiply c a f.rate) x.want).isSome = true := by
  rw [Option.isSome_iff_ne_none]
  intro u
  obtain ⟨_,_,_,holder,err⟩ := (send_throw oldGate).mp u
  obtain ⟨⟨k,eq,_⟩,_⟩ := (selected oldGate).mp (attempted_iff.mp h).2
  rw [rate,if_pos holder,err] at eq
  contradiction

theorem no_partial (oldGate : g.cleanup = false) (off : x.allowPartial = false)
    (c : Config) (s : Sheet) (f : Facts) :
    (complete g c x s f).result = run g x
      (observe g x s (provide c x f) (fun n => multiply c n f.rate)) := by
  apply observed
  intro n h
  obtain ⟨⟨k,_,q⟩,_⟩ := (selected oldGate).mp (attempted_iff.mp h).2
  have e : n = x.want := by rcases q with q|q; exact q.2; simp [off] at q
  subst n
  exact full_defined oldGate s h

theorem charge_exception (oldGate : g.cleanup = false)
    (p : (run g x (provide c x f)).attempted = some n)
    (h : (complete g c x s f).result.threw = true) :
    x.allowPartial = true ∧ n ≠ x.want ∧ holders x = true ∧
      multiply c n f.rate = none ∧ (complete g c x s f).state = s := by
  unfold complete execute at h
  rw [p] at h
  cases q : charge g x s (provide c x f) (fun a => multiply c a f.rate) n with
  | some e =>
    simp [q,finish] at h
    split at h <;> contradiction
  | none =>
    have w : n ≠ x.want := by
      intro e
      subst n
      have d := full_defined oldGate s p
      rw [q] at d; contradiction
    obtain ⟨_,_,_,v,b⟩ := (send_throw oldGate).mp q
    obtain ⟨⟨k,_,g⟩,_⟩ := (selected oldGate).mp (attempted_iff.mp p).2
    exact ⟨(g.resolve_left (fun u => w u.2)).2.1,w,v,b,by simp [complete,execute,p,q]⟩

end XRPL.LegacyMptOld
