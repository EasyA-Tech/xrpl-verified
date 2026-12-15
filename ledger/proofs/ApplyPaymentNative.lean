import ApplyPaymentPrefix

/-! Exact XRP branch. Prefix account edits precede these effects, including
    when an error code will later select fee-only processing. -/
namespace XRPL.ApplyPaymentNative
open ApplyPayment

variable {x : Packet} {f : Facts} {p : Prefix} {s d a b : Account} {code : Int}

def Funded (x : Packet) (f : Facts) := drops x + minimum x f ≤ f.preFee
def Permission (x : Packet) (f : Facts) (d : Account) :=
  (drops x ≤ f.base ∧ d.balance ≤ f.base) ∨ f.preauth = 0
def CanPay (x : Packet) (f : Facts) (d : Account) :=
  Funded x f ∧ d.pseudo = false ∧ Permission x f d

def send (x : Packet) (s : Account) := {s with balance := s.balance - drops x}
def receive (x : Packet) (d : Account) :=
  {d with balance := d.balance + drops x,spent := false}

theorem funded : Funded x f ↔
    drops x + f.reserve ≤ f.preFee ∧
    (x.payer = x.account → drops x + x.fee ≤ f.preFee) := by
  unfold Funded minimum
  by_cases pay : x.payer = x.account <;> simp [pay] <;> omega

theorem exempt : guard x f d = false ↔ drops x ≤ f.base ∧ d.balance ≤ f.base := by
  simp [ApplyPayment.guard]

theorem grant : Permission x f d ↔ (guard x f d = true → f.preauth = 0) := by
  rw [Permission,← exempt]
  cases guard x f d <;> simp

theorem amounts : CanPay x f d ↔
    drops x + f.reserve ≤ f.preFee ∧
    (x.payer = x.account → drops x + x.fee ≤ f.preFee) ∧ d.pseudo = false ∧
    (f.base < drops x ∨ f.base < d.balance → f.preauth = 0) := by
  simp [CanPay,funded,grant,ApplyPayment.guard,and_assoc]

theorem low (h : ¬ Funded x f) :
    transfer x f s d = ⟨104,some s,some d,false⟩ := by
  simp [transfer,Int.not_le.mp h]

theorem barred (h : Funded x f) (bad : d.pseudo = true) :
    transfer x f s d = ⟨139,some s,some d,false⟩ := by
  simp [transfer,Int.not_lt.mpr h,bad]

theorem rejected (h : Funded x f) (dst : d.pseudo = false) (bad : ¬ Permission x f d) :
    transfer x f s d = ⟨f.preauth,some s,some d,true⟩ := by
  rw [grant] at bad
  have ⟨hit,err⟩ := not_imp.mp bad
  simp [transfer,Int.not_lt.mpr h,dst,hit,err]

theorem paid (pass : CanPay x f d) :
    transfer x f s d = ⟨0,some (send x s),some (receive x d),guard x f d⟩ := by
  obtain ⟨money,dst,auth⟩ := pass
  rw [grant] at auth
  cases h : guard x f d <;> simp_all [transfer,send,receive,Int.not_lt.mpr money]

theorem success : (transfer x f s d).code = 0 ↔ CanPay x f d := by
  by_cases h : Funded x f
  · cases v : d.pseudo
    · by_cases a : Permission x f d
      · exact ⟨fun _ => ⟨h,v,a⟩, fun m => by rw [paid m]⟩
      have err := (not_imp.mp (mt grant.mpr a)).2
      simp [rejected h v a,CanPay,err,a]
    simp [barred h v,CanPay,v]
  simp [low h,CanPay,h]

theorem errors (ne : code ≠ 0) :
    (transfer x f s d).code = code ↔
    (¬ Funded x f ∧ code = 104) ∨
    (Funded x f ∧ d.pseudo = true ∧ code = 139) ∨
    (Funded x f ∧ d.pseudo = false ∧ guard x f d = true ∧ f.preauth = code) := by
  by_cases h : Funded x f
  · cases v : d.pseudo
    · by_cases a : Permission x f d
      · have ok : CanPay x f d := ⟨h,v,a⟩
        simp [paid ok,h,v,Ne.symm ne]
        intro hit
        rw [grant.mp a hit]
        exact Ne.symm ne
      simp [rejected h v a,h,v,(not_imp.mp (mt grant.mpr a)).1]
    simp [barred h v,h,v]
    exact eq_comm
  simp [low h,h]
  exact eq_comm

theorem checks : (transfer x f s d).checked = true ↔
    Funded x f ∧ d.pseudo = false ∧ guard x f d = true := by
  by_cases h : Funded x f
  · cases v : d.pseudo
    · by_cases a : Permission x f d
      · have pass : CanPay x f d := ⟨h,v,a⟩
        simp [paid pass,h,v]
      simp [rejected h v a,h,v,(not_imp.mp (mt grant.mpr a)).1]
    simp [barred h v,h,v]
  simp [low h,h]

theorem direct_iff : (direct x f p).code = 0 ↔
    ∃ s d, p.src = some s ∧ p.dst = some d ∧ CanPay x f d := by
  cases h : p.src <;> cases k : p.dst <;> simp [direct,h,k,success]

theorem untouched (bad : (direct x f p).code ≠ 0) :
    (direct x f p).src = p.src ∧ (direct x f p).dst = p.dst := by
  cases a : p.src with
  | none => simp [direct,a]
  | some s =>
    cases b : p.dst with
    | none => simp [direct,a,b]
    | some d =>
      simp [direct,a,b,success,CanPay] at *
      by_cases h : Funded x f
      · cases v : d.pseudo
        · rw [rejected h v (bad h v)]
          exact ⟨rfl,rfl⟩
        rw [barred h v]
        exact ⟨rfl,rfl⟩
      rw [low h]
      exact ⟨rfl,rfl⟩

theorem changes (pass : (direct x f p).code = 0)
    (src : p.src = some s) (dst : p.dst = some d) :
    direct x f p = ⟨0,some (send x s),some (receive x d),guard x f d⟩ := by
  simp only [direct,src,dst] at pass ⊢
  exact paid (success.mp pass)

theorem conserved (ok : (direct x f p).code = 0)
    (src : p.src = some s) (dst : p.dst = some d)
    (left : (direct x f p).src = some a) (right : (direct x f p).dst = some b) :
    a.balance + b.balance = s.balance + d.balance ∧ b.spent = false ∧
    a.sequence = s.sequence ∧ b.sequence = d.sequence ∧
    a.sponsoring = s.sponsoring ∧ b.sponsor = d.sponsor := by
  rw [changes ok src dst] at left right
  cases left
  cases right
  simp [send,receive]
  omega

def Charged (x : Packet) (f : Facts) (s : Account) :=
  s.balance = f.preFee - (if x.payer = x.account then x.fee else 0)

theorem balance (paid' : CanPay x f d) (charged : Charged x f s) (nonneg : 0 ≤ f.reserve) :
    0 ≤ (send x s).balance ∧
    f.reserve - (if x.payer = x.account then x.fee else 0) ≤ (send x s).balance := by
  obtain ⟨money,cost,_⟩ := amounts.mp paid'
  unfold send Charged at *
  dsimp only
  split at charged <;> simp_all <;> omega

theorem other_payer (h : x.payer ≠ x.account) (charged : Charged x f s) :
    Funded x f ↔ f.reserve ≤ (send x s).balance := by
  simp [funded,h,send]
  simp [Charged,h] at charged
  omega

end XRPL.ApplyPaymentNative
