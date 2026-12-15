import BookStepMarket
import BookStepTrace
import StreamTip

/-! Projection from a completed OfferStream.step call. Exceptions remain
    outside the normal forEachOffer trace. -/
namespace XRPL.BookStepStream
open BookStep
open Stream (Entry Tip Book)
open Activation (Rules)

structure Facts where
  units : OfferCreate.Amount → Nat
  auth : Int
  cancelAuth : Int
  checks : StepPolicy.Checks
  available : Nat
  callback : Option Bool

def offer (f : Facts) (t : Tip) (e : Entry) : Offer :=
  ⟨some t.index,e.owner,t.quality,⟨f.units e.pays,f.units e.gets⟩,
   Stream.unlimited e,f.units (Stream.funds e false),Stream.unchanged e,
   f.auth,f.cancelAuth,f.checks,f.available,f.callback⟩

def next (f : Facts) (z : Stream.Result) : Next :=
  ⟨z.raw,z.permanent,z.counter,z.tip.bind (fun t => t.entry.map (offer f t))⟩

def completed (f : Facts) (z : Stream.Result) : Option Next :=
  if z.status = 0 ∨ z.status = 1 then some (next f z) else none

def call (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) (f : Facts) :=
  next f (Stream.run r b n limit xs)

variable {r : Rules} {b : Book} {n limit i : Nat} {xs : List Tip} {f : Facts}
  {o : Offer} {c : Context} {m : Math} {pool : Option Offer} {t : Tip} {e : Entry}

theorem rejected :
    completed f (Stream.run r b n limit xs) = none ↔
    Stream.valid b = true ∧ ∃ t k, StreamSelection.First r b n limit xs t (.fail k) := by
  constructor
  · intro h
    simp [completed] at h
    rcases StreamSelection.classified r b n limit xs with zero|⟨ok,t,d,first,halt,last⟩
    · exact (h.1 ((Prod.mk.inj zero).1)).elim
    cases d with
    | skip => contradiction
    | accept => exact (h.2 ((Prod.mk.inj last).1)).elim
    | fail k => exact ⟨ok,t,k,first⟩
  · rintro ⟨ok,t,k,first⟩
    have code : (Stream.run r b n limit xs).status = k :=
      (Prod.mk.inj (StreamSelection.terminal ok first trivial)).1
    obtain ⟨_,_,_,_,_,hit⟩ := first
    rcases StreamFilter.failed hit with rfl|rfl <;> simp [completed,code]

theorem mapped : (call r b n limit xs f).tip = some o ↔
    ∃ t e, (Stream.run r b n limit xs).tip = some t ∧
      t.entry = some e ∧ offer f t e = o := by
  simp [call,next,Option.bind_eq_some,and_assoc]

theorem first (hit : (call r b n limit xs f).tip = some o) :
    Stream.valid b = true ∧ ∃ pre t rest e, xs = pre ++ t::rest ∧
      n+pre.length < limit ∧ (∀ u ∈ pre, StreamSelection.Skipped r b u) ∧
      t.entry = some e ∧ StreamFilter.Eligible r b t.quality e ∧
      offer f t e = o ∧ (call r b n limit xs f).counter = n+pre.length+1 ∧
      (Stream.run r b n limit xs).funds = some (Stream.funds e false) ∧
      (Stream.run r b n limit xs).status = 1 := by
  obtain ⟨t,e,pick,row,eq⟩ := mapped.mp hit
  obtain ⟨ok,pre,rest,a,all,room,skip,take⟩ := StreamSelection.selected.mp pick
  obtain ⟨result,count⟩ := StreamSelection.first_outcome ok all room skip take trivial
  obtain ⟨u,h,el,rfl⟩ := StreamFilter.judged.mp take
  obtain rfl := Option.some.inj (h.symm.trans row)
  exact ⟨ok,pre,t,rest,u,all,room,skip,row,el,eq,count,
    (Prod.mk.inj (Prod.mk.inj result).2).2,(Prod.mk.inj result).1⟩

theorem first_iff : (call r b n limit xs f).tip = some o ↔
    Stream.valid b = true ∧ ∃ pre t rest e, xs = pre ++ t::rest ∧
      n+pre.length < limit ∧ (∀ u ∈ pre, StreamSelection.Skipped r b u) ∧
      t.entry = some e ∧ StreamFilter.Eligible r b t.quality e ∧ offer f t e = o := by
  constructor
  · intro h
    obtain ⟨ok,pre,t,rest,e,all,room,skip,row,el,eq,_⟩ := first h
    exact ⟨ok,pre,t,rest,e,all,room,skip,row,el,eq⟩
  · rintro ⟨ok,pre,t,rest,e,all,room,skip,row,el,eq⟩
    exact mapped.mpr ⟨t,e,StreamSelection.selected.mpr
      ⟨ok,pre,rest,Stream.funds e false,all,room,skip,StreamFilter.judged.mpr ⟨e,row,el,rfl⟩⟩,
      row,eq⟩

theorem forced : i ∈ (call r b n limit xs f).permanent ↔
    ∃ t ∈ StreamBudget.skipped r b n limit xs, t.index = i ∧
      ∃ why, Stream.judge r b t = .skip why true := StreamCleanup.forced

theorem older (hit : (call r b n limit xs f).tip = some o)
    (order : StreamTip.Ordered xs)
    (dirty : stale r c (call r b n limit xs f) o = true) :
    ranked r c = true ∧
    (∃ q, (call r b n limit xs f).raw = some q ∧ q < o.quality) ∧
    ∃ t ∈ StreamBudget.skipped r b n limit xs, ∃ why, Stream.judge r b t = .skip why true := by
  obtain ⟨t,e,pick,_,rfl⟩ := mapped.mp hit
  obtain ⟨multi,nonempty,q,raw,ne⟩ := BookStepMarket.stale_iff.mp dirty
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨u,pre,_,why,drop⟩ := forced.mp h
  exact ⟨multi,⟨q,raw,Nat.lt_of_le_of_ne (StreamTip.raw_le order pick raw) ne⟩,u,pre,why,drop⟩

theorem retried (tail : List Next) (hit : (call r b n limit xs f).tip = some o)
    (order : StreamTip.Ordered xs)
    (dirty : stale r c (call r b n limit xs f) o = true) :
    let z := run r c m (call r b n limit xs f :: tail) pool
    (∃ i, i ∈ z.permanent ∧ i ∈ (Stream.run r b n limit xs).consumed) ∧
    z = finish (amm r c m (take {} (call r b n limit xs f))
      (call r b n limit xs f).raw pool).state := by
  obtain ⟨_,_,u,pre,why,drop⟩ := older hit order dirty
  have mem : u.index ∈ (call r b n limit xs f).permanent :=
    forced.mpr ⟨u,pre,rfl,why,drop⟩
  exact ⟨⟨_,BookStepMarket.retained tail mem,StreamCleanup.included mem⟩,
    BookStepMarket.stale_run tail hit dirty⟩

end XRPL.BookStepStream
