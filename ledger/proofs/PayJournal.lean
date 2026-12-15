import PayRows
import SponsorArithmetic
import MPTArithmetic

/-! AccountRoot-only journals. The local lemmas allow any length, including
    zero. The final specialization reads the ordinary Payment projections. -/
namespace XRPL.PayJournal
open SHAMap (Key)
open InvariantCleanup (Event source target)
open InvariantView (Context Attempt)
open JournalChecks (rows Extra)
open PayRows (Roots Ordinary)

abbrev Row (α : Type) := Key × Event × α

def Account (e : Event) := source e = some 97 ∧ target e = 97

def Only {α : Type} (rs : List (Row α)) := ∀ y ∈ rs, Account y.2.1

variable {x : Context} {t : Attempt} {z : Roots} {r : Activation.Rules} {rc : Int}

/-- Each attached observation carries the exact old and new balances,
    owner count and field projection for its own key. -/
theorem attached {α : Type} (h : Ordinary x t z) (f : Key → α)
    (v : Row α) (mem : v ∈ rows x t f) :
    v.2.1.edit = PayRows.change (z.old v.1) (z.new v.1) ∧
    v.2.1.facts = PayRows.lookup (z.new v.1) ∧
    v.2.2 = f v.1 ∧ RootCodec.Valid (z.new v.1) := by
  obtain ⟨kc,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨h.edits kc hit,h.facts _,rfl,h.bounded kc hit⟩

theorem only {α : Type} (h : Ordinary x t z) (f : Key → α) : Only (rows x t f) := by
  intro v mem
  have edit := (attached h f v mem).1
  rw [Account,source,target,edit]
  exact ⟨rfl,rfl⟩

section NFT
open NFTCounts

theorem pages {xs : List NFTPage.Row} (a : Only xs) :
    NFTPage.check r xs = true := by
  apply NFTPage.no_pages
  intro y mem
  rw [(a y mem).2]
  decide

/-- Equal NFT fields per row imply equality before word truncation. -/
theorem raw_counts {xs : List NFTPage.Row} (a : Only xs)
    (same : ∀ y ∈ xs, y.2.2.oldCounts = y.2.2.newCounts) (j : Metric) :
    raw .prior j xs = raw .terminal j xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨old,new⟩ := a y (by simp)
    have tail := ih (fun v m => a v (List.mem_cons_of_mem _ m))
      (fun v m => same v (List.mem_cons_of_mem _ m))
    simp [raw,cell,tail,old,new,same y (by simp)]

theorem counts {xs : List NFTPage.Row} (a : Only xs)
    (same : ∀ y ∈ xs, y.2.2.oldCounts = y.2.2.newCounts) : check 0 rc xs = true := by
  apply (unchanged_iff (Or.inr (by decide))).mpr
  intro j
  rw [total,total,raw_counts a same j]

end NFT

section Market
open InvariantDomain

theorem domains {xs : List InvariantDomain.Row} (a : Only xs) :
    InvariantDomain.check r 0 rc xs = true := by
  have none : affected xs = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y mem
    simp [track,(a y mem).2,domainType]
  rw [InvariantDomain.check_iff,none]
  by_cases ok : rc = 0 <;> simp [Current,Legacy,ok,setType,deleteType]

/-- A successful Payment carrying a DomainID would need an existence
    lookup even if every visited entry is an account. -/
theorem market_iff {xs : List InvariantDomain.Row} (a : Only xs) (env : Env) :
    InvariantDEX.check r 0 rc env xs = true ↔
      (rc = 0 → ∀ k, env.txDomain = some k → env.existsAt domainType k = true) := by
  rw [InvariantDEX.check_iff]
  constructor
  · exact fun h ok k hit => ((h ok (Or.inl rfl)).2 k hit).1
  intro h ok _
  refine ⟨fun bad => by contradiction,?_⟩
  intro k hit
  refine ⟨h ok k hit,?_,?_⟩
  · intro y mem d found
    simp [InvariantDEX.tracked,InvariantDEX.seen,InvariantDEX.directory,InvariantDEX.offer,
      InvariantDEX.dirType,InvariantDEX.offerType,(a y mem).2] at found
  · intro y mem
    simp [InvariantDEX.forbidden,InvariantDEX.regular,InvariantDEX.offer,
      InvariantDEX.offerType,(a y mem).2]

theorem books {xs : List InvariantDomain.Row} (a : Only xs) (env : Env) :
    InvariantBook.check r env xs = true := by
  refine InvariantBook.check_iff.mpr ?_
  intro _ y mem hit
  have eq := (InvariantBook.selected_iff.mp hit).2.1
  rw [(a y mem).2] at eq
  contradiction

end Market

section PublicToken
open InvariantMPTBalance
variable {xs : List InvariantMPTBalance.Row}

theorem empty_items (a : Only xs) : items xs = [] := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have skip : observe v = [] := by
      simp [observe,part,(a v (by simp)).1,(a v (by simp)).2]
    rw [items,List.flatMap_cons,skip,List.nil_append]
    exact ih fun w h => a w (List.mem_cons_of_mem _ h)

theorem balance_good (a : Only xs) : Good rc xs := by
  simp [Good,empty_items a,Balanced,net,InvariantMPTBalance.read,total]

theorem balances (a : Only xs) (tx : Nat) : check r tx rc xs = true :=
  check_iff.mpr (fun _ => balance_good a)

theorem finite_balances (a : Only xs) (tx : Nat) :
    MPTArithmetic.Defined (items xs) ∧ MPTArithmetic.finite r tx rc xs = some true := by
  have ok : MPTArithmetic.Defined (items xs) := by
    apply MPTArithmetic.sufficient
    intro id t
    rw [empty_items a]
    simp [total]
  exact ⟨ok,(MPTArithmetic.equivalent ok).trans (congrArg some (balances a tx))⟩

end PublicToken

section Transfer
open MPTIndex

theorem no_holders {xs : List MPTIndex.Row} (a : Only xs) (j : Issue) :
    accounts xs j = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro id hit
  obtain ⟨v,mem,obs⟩ := present.mp hit
  simp [old,new,before,after,(a v mem).1,(a v mem).2] at obs

theorem transfers {c : MPTHolders.Context} (a : Only c.rows) :
    MPTTransfer.check c = true := by
  refine MPTTransfer.check_iff.mpr ?_
  intro _ _
  constructor
  · intro _ _ k
    apply absent_deleted.mpr
    intro v mem hit
    simp [removed,before,(a v mem).1] at hit
  · intro j hit
    obtain ⟨id,mem⟩ := included.mp hit
    simp [no_holders a] at mem

end Transfer

section Proposal
open InvariantProposal
variable {xs : List InvariantSponsor.Row}

theorem no_proposal (a : Only xs) (f : SHAMap.Hash) : scan f xs = {} := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have empty : visit f {} v = {} := by
      simp [visit,ticketDeleted,created,modified,erased,bad,live,proposal,keep,bump,
        (a v (by simp)).2]
    rw [scan,List.foldl_cons,empty]
    exact ih fun w mem => a w (List.mem_cons_of_mem _ mem)

theorem proposals (a : Only xs) (env : Env) : check r 0 rc env xs = true := by
  simp [check,no_proposal a,effects,linked]

end Proposal

section Sponsor
open InvariantSponsor
variable {xs : List InvariantSponsor.Row}

/-- Sponsorship may be present. The sponsor's presence and the counts
    are stable, and the final account covers its sponsored owners. -/
def Kept (xs : List InvariantSponsor.Row) : Prop :=
  ∀ v ∈ xs, Account v.2.1 ∧ v.2.2.previous = InvariantSponsor.counts v ∧
    v.2.2.oldSponsor = v.2.1.facts.sponsor ∧
    (InvariantSponsor.counts v).sponsored.toNat ≤ v.2.1.facts.owners

theorem sponsor_before_after (h : Kept xs) (v : InvariantSponsor.Row) (mem : v ∈ xs)
    (m : Metric) : before v m = after v m := by
  obtain ⟨⟨old,new⟩,same,eq,_⟩ := h v mem
  cases m <;> simp [before,after,snapshot,old,new,same,eq,weight]

theorem no_movement (h : Kept xs) (m : Metric) : movement xs m = 0 := by
  induction xs with
  | nil => exact movement_nil m
  | cons v vs ih =>
    have eq := sponsor_before_after h v (by simp) m
    rw [movement_cons,ih (fun w mem => h w (List.mem_cons_of_mem _ mem)),delta,eq,
      Int.sub_self,Int.add_zero]

theorem sponsorship (h : Kept xs) : owners xs = true ∧ accounts xs = true := by
  rw [owners_iff,accounts_iff,OwnerOK,AccountOK]
  simp only [no_movement h,eq_self,true_and,and_true]
  exact fun v mem _ => (h v mem).2.2.2

theorem safe_sponsor (h : Kept xs) (m : Metric) : SponsorArithmetic.Safe m 0 xs := by
  intro first rest eq
  have same : Kept first := by
    intro v mem
    exact h v (by rw [eq]; exact List.mem_append_left rest mem)
  rw [no_movement same]
  decide

/-- Even the checked machine-word interpreter accepts, with no length
    premise. In particular, its counter never increments. -/
theorem finite_sponsor (h : Kept xs) :
    SponsorArithmetic.finite xs = some (true,true) := by
  have signed (m : Metric) : SponsorArithmetic.checked m 0 xs = some 0 := by
    apply (SponsorArithmetic.checked_iff (by decide)).mpr
    exact ⟨safe_sponsor h m,by rw [no_movement h,Int.add_zero]⟩
  have room : xs.foldl SponsorArithmetic.increment 0 = 0 := by
    rw [SponsorArithmetic.count]
    have skip : xs.filter below = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v mem
      have good := (below_iff v).mpr (fun _ => (h v mem).2.2.2)
      simp [good]
    rw [skip]
    rfl
  simp only [SponsorArithmetic.finite,signed,room]
  rfl

end Sponsor

section Applied

theorem protection (h : Ordinary x t z) :
    FieldPolicy.check x.rules (rows x t (PayRows.fields z)) = true := by
  apply FieldPolicy.check_iff.mpr
  intro _ v mem _
  have tag := (only h _ v mem).2
  have link := (attached h _ v mem).2.2.1
  rw [FieldPolicy.tag,tag,FieldPolicy.old,FieldPolicy.new,link]
  exact PayRows.stable x.rules _ _

theorem amounts (h : Ordinary x t z) :
    AmountWalk.check x.rules (rows x t fun k => (PayRows.fields z k).new) = true := by
  apply AmountWalk.check_iff.mpr
  intro _ v mem _
  obtain ⟨_,_,obs,ok⟩ := attached h _ v mem
  rw [obs]
  exact PayRows.valid ok

theorem loans (h : Ordinary x t z) (o : Extra) :
    InvariantLoan.check x.rules x.tx rc (JournalChecks.loans x t o) = true := by
  apply InvariantLoan.no_loan
  intro y mem
  obtain ⟨a,b⟩ := only h (fun k => (o.fields k,o.debt k)) y mem
  rw [a,b]
  decide

theorem kept (h : Ordinary x t z) : Kept (rows x t (fun _ => {})) := by
  intro v mem
  have typ := only h _ v mem
  obtain ⟨_,fact,obs,_⟩ := attached h _ v mem
  refine ⟨typ,?_⟩
  simp [obs,InvariantSponsor.counts,fact,PayRows.lookup]

theorem nft (h : Ordinary x t z) :
    NFTCounts.check x.tx rc (rows x t (fun _ => {})) = true := by
  rw [h.tx]
  apply counts (only h _)
  intro v mem
  rw [(attached h _ v mem).2.2.1]

/-- Sufficient conditions on ancillary observations. This leaves all
    unconsulted fields and read functions arbitrary. -/
theorem ordinary (h : Ordinary x t z) (o : Extra)
    (fixed : o.fields = PayRows.fields z) (nftEmpty : o.nft = fun _ => {})
    (noDomain : o.market.txDomain = none) (sponsorEmpty : o.sponsor = fun _ => {}) :
    JournalChecks.Checks x o t rc := by
  have d := only h o.dex
  have hold : Only (JournalChecks.holders x t o rc).rows :=
    only h (TokenProjection.transfer ∘ o.tokens)
  have clean : Kept (rows x t o.sponsor) := by rw [sponsorEmpty]; exact kept h
  refine ⟨pages (only h _),?_,?_,?_,?_,books d _,?_,loans h o,
    balances (only h (TokenProjection.balance ∘ o.tokens)) _,?_,transfers hold,?_,
    (sponsorship clean).1,(sponsorship clean).2⟩
  · rw [nftEmpty]
    exact nft h
  · exact InvariantClaw.bypass (by rw [h.tx]; decide)
  · rw [h.tx]
    exact domains d
  · rw [h.tx,market_iff d]
    simp [noDomain]
  · rw [fixed]
    exact protection h
  · rw [JournalChecks.trees,fixed]
    exact amounts h
  · rw [h.tx]
    exact proposals (only h _) _

theorem checks (h : Ordinary x t z) (height : Nat) (p : ResetSafety.Input)
    (s : GuardRoute.Stage) (rc : Int) :
    JournalChecks.Checks x (ProtocolInputs.data (PayRows.data z height) p s).prev t rc :=
  ordinary h _ rfl rfl rfl rfl

end Applied

end XRPL.PayJournal
