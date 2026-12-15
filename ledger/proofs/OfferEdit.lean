import OfferBuild

/-! The projected output of crossing or cleanup can reduce or remove old
    offers. Price selection and the matching transfers are separate obligations. -/
namespace XRPL.OfferEdit
open OfferState
open OfferCancel (Key Ref)
open OfferCreate (Amount)

def units (a : Amount) := a.mantissa * 10^(a.exponent + 96).toNat

def Smaller (a b : Amount) :=
  a.asset = b.asset ∧ -96 ≤ b.exponent ∧ -96 ≤ a.exponent ∧
  a.positive = true ∧ units a ≤ units b

def Residual (a b : Order) :=
  a.row = b.row ∧ a.quality = b.quality ∧ a.expiration = b.expiration ∧
  a.passive = b.passive ∧ a.sell = b.sell ∧
  a.pays.asset = b.pays.asset ∧ a.gets.asset = b.gets.asset ∧
  units a.pays ≤ units b.pays ∧ units a.gets ≤ units b.gets

def Shrinks (t s : State) :=
  (∀ k a, t.orders k = some a → ∃ b, s.orders k = some b ∧ Residual a b) ∧
  ∀ p, (t.pages p).Sublist (s.pages p)

inductive Edit where
  | remove (k : Key)
  | reduce (k : Key) (pays gets : Amount)

def drop (s : State) (k : Key) :=
  match s.orders k with
  | none => s
  | some o => erase s k o

def lower (s : State) (k : Key) (a : Order) : State :=
  {s with orders := fun j => if j = k then some a else s.orders j}

def step (s : State) : Edit → State
  | .remove k => drop s k
  | .reduce k p g => match s.orders k with
    | none => s
    | some o => lower s k {o with pays := p,gets := g}

def OK (D : Scope) (s : State) : Edit → Prop
  | .remove k => D.keys k
  | .reduce k p g => D.keys k ∧ ∃ o, s.orders k = some o ∧ Smaller p o.pays ∧ Smaller g o.gets

def Ready (D : Scope) (s : State) : List Edit → Prop
  | [] => True
  | e::es => OK D s e ∧ Ready D (step s e) es

def run (s : State) (es : List Edit) := es.foldl step s

variable {D : Scope} {s t v : State} {k : Key} {e : Edit} {es : List Edit} {a b c : Order}

theorem identical (a : Order) : Residual a a :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem transitive (x : Residual a b) (y : Residual b c) : Residual a c := by
  rcases x with ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9⟩
  rcases y with ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9⟩
  exact ⟨x1.trans y1,x2.trans y2,x3.trans y3,x4.trans y4,x5.trans y5,x6.trans y6,
    x7.trans y7,Nat.le_trans x8 y8,Nat.le_trans x9 y9⟩

theorem refl (s : State) : Shrinks s s :=
  ⟨fun _ a h => ⟨a,h,identical a⟩,fun _ => List.Sublist.refl _⟩

theorem trans (x : Shrinks v t) (y : Shrinks t s) : Shrinks v s := by
  refine ⟨?_,fun p => (x.2 p).trans (y.2 p)⟩
  intro k o found
  obtain ⟨b,g,r⟩ := x.1 k o found
  obtain ⟨c,h,u⟩ := y.1 k b g
  exact ⟨c,h,transitive r u⟩

theorem missing (h : Shrinks t s) (abs : s.orders k = none) : t.orders k = none := by
  cases g : t.orders k with
  | none => rfl
  | some o =>
    obtain ⟨_,hit,_⟩ := h.1 k o g
    rw [abs] at hit
    contradiction

theorem dropped (s : State) (k : Key) : Shrinks (drop s k) s := by
  unfold drop
  split
  · exact refl s
  refine ⟨?_,fun _ => OfferPages.subsequence ..⟩
  intro j o h
  by_cases eq : j = k
  · simp [erase,eq] at h
  exact ⟨o,by simpa [erase,eq] using h,identical o⟩

theorem cleared (s : State) (k : Key) : (drop s k).orders k = none := by
  unfold drop
  split <;> simp_all [erase]

theorem drop_ok (good : Sound D s) (mem : D.keys k) : Sound D (drop s k) := by
  unfold drop
  split
  · exact good
  · next hit => exact erased good mem hit

theorem reduced {p g : Amount} (good : Sound D s) (mem : D.keys k) (hit : s.orders k = some a)
    (pays : Smaller p a.pays) (gets : Smaller g a.gets) :
    Sound D (lower s k {a with pays := p,gets := g}) ∧
    Shrinks (lower s k {a with pays := p,gets := g}) s := by
  constructor
  · refine ⟨good.1,fun j hj => ?_⟩
    by_cases same : j = k
    · subst j
      obtain ⟨key,idx,hy,nd,_⟩ := (good.2 k mem).1 a hit
      refine ⟨?_,fun q => ?_⟩
      · intro o found
        simp [lower] at found
        subst o
        exact ⟨key,idx,hy,nd,pays.2.2.2.1,gets.2.2.2.1⟩
      simp [lower,contents good mem hit]
    simpa only [Linked,lower,if_neg same] using good.2 j hj
  · refine ⟨?_,fun _ => List.Sublist.refl _⟩
    intro j o h
    by_cases same : j = k
    · subst j
      simp [lower] at h
      subst o
      exact ⟨a,hit,rfl,rfl,rfl,rfl,rfl,pays.1,gets.1,pays.2.2.2.2,gets.2.2.2.2⟩
    exact ⟨o,by simpa [lower,same] using h,identical _⟩

theorem one (good : Sound D s) (ok : OK D s e) : Sound D (step s e) ∧ Shrinks (step s e) s := by
  cases e with
  | remove k => exact ⟨drop_ok good ok,dropped _ _⟩
  | reduce k p g =>
    obtain ⟨mem,o,h,pay,get⟩ := ok
    simp only [step,h]
    exact reduced good mem h pay get

theorem history (good : Sound D s) (ok : Ready D s es) :
    Sound D (run s es) ∧ Shrinks (run s es) s := by
  induction es generalizing s with
  | nil => exact ⟨good,refl _⟩
  | cons e es ih =>
    obtain ⟨next,less⟩ := one good ok.1
    obtain ⟨out,sub⟩ := ih next ok.2
    exact ⟨out,trans sub less⟩


end XRPL.OfferEdit
