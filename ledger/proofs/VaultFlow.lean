import VaultTrade

/-! Exact balance and payment consequences at native-asset precision. -/
namespace XRPL.VaultFlow
open VaultMath VaultData VaultJournal VaultDelta VaultTotals VaultTrade
open FreezeLines (ID)

variable {c : Context} {s : Scan} {a b : Vault} {p : Movement} {d : Delta}
  {id : ID} {z : Bool}

def feeFor (c : Context) (id : ID) := if c.paidBy = some id then c.fee else 0

theorem correction (ok : party c s .xrp id = some d) (fix : fix34 c = true)
    (add : ∀ u v, c.env.math.add .ambient u v = u + v) :
    ∃ e, s.changes (assetKey c .xrp id) = some e ∧ d.value ≠ 0 ∧
      d.value = e.value + feeFor c id ∧ d.scale = e.scale := by
  obtain ⟨e,hit,ne,rfl⟩ := (received fix).mp ok
  refine ⟨e,hit,ne,?_⟩
  by_cases w : c.paidBy = some id <;> simp [adjusted,plus,feeFor,w,add]

theorem source (ok : deposits c s b p = true) (asset : b.asset = .xrp)
    (h : Exact c.env.math b.asset) :
    ∃ x, party c s .xrp c.sender = some x ∧ x.value < 0 ∧ x.value + p.rounded = 0 := by
  have nonissuer : issuer b.asset = none := by rw [asset]; rfl
  have eq := (Bool.or_eq_true _ _).mp ok
  have test := eq.resolve_left (by simp [nonissuer])
  cases hit : party c s b.asset c.sender with
  | none => simp [hit] at test
  | some x =>
    simp only [hit,Option.any_some] at test
    simp only [simple h,Bool.and_eq_true,decide_eq_true_eq,(VaultMath.exact (.inr h.integral)).1] at test
    rw [asset] at hit
    exact ⟨x,hit,test.1,by have e := test.2; omega⟩

theorem received_exact (ok : destination c b p d = true) (asset : b.asset = .xrp)
    (h : Exact c.env.math b.asset) :
    0 < d.value ∧ d.value + p.rounded = 0 := by
  have no : adjustedFee c b = false := by simp [adjustedFee,asset,native]
  have strict : tolerate c b = false := by simp [tolerate,h.integral]
  simp only [destination,reduced,negligible,no,strict,Bool.false_and,Bool.true_and,
    Bool.not_false,Bool.false_or,Bool.false_eq_true,if_false,simple h,Bool.and_eq_true,
    decide_eq_true_eq,(VaultMath.exact (.inr h.integral)).1] at ok
  omega

theorem recipient_paid (ok : receive c s b p false = true) (asset : b.asset = .xrp)
    (h : Exact c.env.math b.asset) :
    ∃ x, party c s .xrp (recipient c) = some x ∧ 0 < x.value ∧ x.value + p.rounded = 0 := by
  have nonissuer : issuer b.asset = none := by rw [asset]; rfl
  have pass := (Bool.and_eq_true _ _).mp ((Bool.or_eq_true _ _).mp ok |>.resolve_left
    (by simp [nonissuer])) |>.2
  cases e : party c s b.asset (recipient c) with
  | none => simp [e] at pass
  | some x =>
    simp [e] at pass
    rw [asset] at e
    exact ⟨x,e,received_exact pass asset h⟩

structure Reconciled (c : Context) (s : Scan) (a b : Vault) (id : ID) (d : Delta) : Prop where
  recorded : pseudo c s b = some d
  available : b.available = a.available + d.value
  total : b.fixed = false → b.total = a.total + d.value
  account : ∃ e, s.changes (assetKey c .xrp id) = some e ∧ e.value + feeFor c id + d.value = 0

theorem deposit_xrp (ok : Deposit c s a b) (asset : b.asset = .xrp)
    (h : Exact c.env.math b.asset) (fix : fix34 c = true) :
    Paired c s b c.sender true ∧
    ∃ d, Reconciled c s a b c.sender d ∧ 0 < d.value ∧ d.value ≤ c.env.amount := by
  obtain ⟨_,d,seen,le,pos,sender,_,mint,valid⟩ := ok
  obtain ⟨x,hit,_,amount⟩ := source sender asset h
  obtain ⟨e,raw,_,value,_⟩ := correction hit fix h.add
  obtain ⟨av,t⟩ := (reconciled h).mp valid
  rw [(signed h a d).1] at le amount
  rw [simple h] at le
  rw [(signed h a d).2] at pos
  exact ⟨mint,d,⟨seen,av,t,e,raw,by omega⟩,pos,le⟩

theorem withdraw_xrp (ok : Withdraw c s a b) (asset : b.asset = .xrp)
    (h : Exact c.env.math b.asset) (fix : fix34 c = true) (seen : pseudo c s b = some d) :
    Paired c s b c.sender false ∧ Reconciled c s a b (recipient c) d ∧ d.value < 0 ∧
      (recipient c ≠ c.sender → party c s .xrp c.sender = none) := by
  obtain ⟨_,burn,go⟩ := ok
  simp only [seen] at go
  obtain ⟨neg,credit,valid⟩ := go
  have one := one_party credit (by simp [asset,issuer])
  obtain ⟨x,hit,_,amount⟩ := recipient_paid credit asset h
  obtain ⟨e,raw,_,value,_⟩ := correction hit fix h.add
  obtain ⟨av,t⟩ := (reconciled h).mp valid
  rw [(signed h a d).1] at amount
  rw [(signed h a d).2] at neg
  rw [asset] at one
  exact ⟨burn,⟨seen,av,t,e,raw,by omega⟩,neg,one⟩

theorem writeoff (ok : Withdraw c s a b) (asset : b.asset = .xrp)
    (h : Exact c.env.math b.asset) (miss : pseudo c s b = none) :
    fix34 c = true ∧ a.total = a.loss ∧ b.available = a.available ∧
    party c s .xrp (recipient c) = none := by
  have go := ok.2.2
  simp only [miss] at go
  obtain ⟨fix,eq,r,adds⟩ := go
  have av := ((reconciled h).mp adds).1
  refine ⟨fix,eq,by simpa using av,?_⟩
  have nonissuer : issuer b.asset = none := by rw [asset]; rfl
  have pass := (Bool.and_eq_true _ _).mp ((Bool.or_eq_true _ _).mp r |>.resolve_left
    (by simp [nonissuer])) |>.2
  cases e : party c s b.asset (recipient c) with
  | none => rwa [asset] at e
  | some x =>
    simp only [e] at pass
    obtain ⟨pos,total⟩ := received_exact pass asset h
    rw [(signed h a {}).1] at total
    change x.value + 0 = 0 at total
    omega

theorem claw_xrp {q q' : Shares} (ok : Claw c s a b q) (asset : b.asset = .xrp)
    (h : Exact c.env.math b.asset) (sound : VaultBalance.Sound c b q') :
    a.owner = c.sender ∧ a.total = 0 ∧ a.available = 0 ∧ 0 < q.total ∧
      pseudo c s b = none ∧ Paired c s b c.env.holder false := by
  obtain ⟨perm,delta,burn⟩ := ok
  obtain ⟨pos,av,total,owner⟩ := perm.resolve_left (by simp [asset,issuer])
  refine ⟨owner,total,av,pos,?_,burn⟩
  cases e : pseudo c s b with
  | none => rfl
  | some x =>
    simp only [e] at delta
    have neg := delta.1
    rw [(signed h a x).2] at neg
    have next := ((reconciled h).mp delta.2).1
    have low := sound.available
    omega

end XRPL.VaultFlow
