import PoolOfferCertified

namespace XRPL.PoolPaymentCheck
open PoolSwap PoolSwapFee PoolFlow PoolCounter PoolOffer PoolOfferProduct
open PoolDecimalUp (Modern)
open PoolSwapExact (weight)
open FlowEngine (Fill)

def Priced (c : Context) (u : Use) : Prop :=
  ∃ o a b x fixed up ceil,
    PoolFlow.get u.pool c u.facts u.balances u.book = some (some o) ∧
    c.multi = false ∧ Modern u.facts.config.scale ∧
    u.pool.ki ≠ .iou ∧ u.pool.ko ≠ .iou ∧
    u.balances = amounts a b ∧ 0 < a ∧ 0 < b ∧ 0 < x ∧ u.pool.fee ≤ 1000 ∧
    (a+x)*b < 10^digits u.facts.config.scale ∧
    x*weight u.pool.fee < 10^digits u.facts.config.scale ∧
    limitIn u.facts.config.scale fixed o o.amounts (integral x) up ceil = some u.amount ∧
    consume o u.amount = some (true,true)

def Checked (c : Context) (u : Use) : Prop :=
  ∃ o a b x y,
    PoolFlow.get u.pool c u.facts u.balances u.book = some (some o) ∧
    PoolOffer.invariant u.facts.config o u.amount = some true ∧
    u.balances = amounts a b ∧ u.amount = amounts x y ∧ y < b ∧
    PoolOffer.changed u.facts.config o u.amount = some (amounts (a+x) (b-y)) ∧
    IouAmount.lt (PoolOffer.product u.facts.config (amounts (a+x) (b-y)))
      (PoolOffer.product u.facts.config u.balances) = false ∧
    a*b ≤ (a+x)*(b-y) ∧ (0 < u.pool.fee → a*b < (a+x)*(b-y))

theorem checked {c : Context} {u : Use} (h : Priced c u) : legal c u ∧ Checked c u := by
  obtain ⟨o,a,b,x,_,_,_,get,single,m,ki,ko,eq,p,q,i,fee,size,lim,hit,used⟩ := h
  obtain ⟨k,j,_,rate,multi,balances⟩ := (PoolShape.source get).1
  obtain ⟨pass,y,v,low,new,ord,g,z⟩ := PoolOfferCertified.reprice m (multi.trans single)
    (by rw [k]; exact ki) (by rw [j]; exact ko) p q i (by rw [rate]; exact fee) size
    (by rw [rate]; exact lim) (balances.trans eq) hit used
  rw [balances] at ord
  rw [rate] at z
  exact ⟨⟨o,get,used⟩,o,a,b,x,y,get,pass,eq,v,low,new,ord,g,z⟩

def All (f : Context → Use → Prop) (w : Evidence) (c : Context) : List Fill → Prop
  | [] => True
  | a::as => All f w c as ∧ ∀ u ∈ w a, f (beginAt (replay w c as) a) u

theorem saved {w : Evidence} {c : Context} {fs : List Fill} (h : All Priced w c fs) :
    Valid w c fs ∧ All Checked w c fs := by
  induction fs with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons a as ih =>
    obtain ⟨prior,head⟩ := h
    obtain ⟨legal,ok⟩ := ih prior
    exact ⟨⟨legal,fun u m => (checked (head u m)).1⟩,ok,fun u m => (checked (head u m)).2⟩

theorem payment (w : Evidence) (cfg : FlowRound.Config) (m : FlowEngine.Observe)
    (ops : FlowCleanup.Query) (base account : Nat) (slots : List Nat) :
    let fs := (FlowEngine.execute cfg m ops base slots).state.saved
    let c : Context := ⟨account,decide (1 < slots.length),false,0⟩
    All Priced w c fs → count w fs ≤ 30 ∧ All Checked w c fs := by
  intro fs c h
  obtain ⟨v,all⟩ := saved h
  exact ⟨PoolCounter.payment w cfg m ops base account slots v,all⟩

end XRPL.PoolPaymentCheck
