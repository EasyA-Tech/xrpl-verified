import ChannelLedger

/-! A single channel key through arbitrary finite funding/claim histories.
    The initial creation is separate. No second creation at this key. -/
namespace XRPL.ChannelHistory
open ChannelRules ChannelAuthorization ChannelLedger
open CredentialPolicy (Id)
open SignedClose (Primitives)
open SHAMap (Blob Digest Hash)

def preimage (o : Offer) : Blob :=
  [0,120] ++ Finality.be 20 o.src ++ Finality.be 20 o.dst ++ Finality.be 4 o.seq.val

theorem preimage_length (o : Offer) : (preimage o).length = 46 := by simp [preimage]

theorem unique {a b : Offer} (ha : a.src < 2^160) (hb : b.src < 2^160)
    (da : a.dst < 2^160) (db : b.dst < 2^160) (eq : preimage a = preimage b) :
    a.src = b.src ∧ a.dst = b.dst ∧ a.seq = b.seq := by
  simp only [preimage,List.append_assoc,List.append_cancel_left_eq] at eq
  obtain ⟨src,rest⟩ := List.append_inj eq (by simp)
  obtain ⟨dst,seq⟩ := List.append_inj rest (by simp)
  exact ⟨Finality.be_unique ha hb src,Finality.be_unique da db dst,
    Fin.ext (Finality.be_unique a.seq.isLt b.seq.isLt seq)⟩

theorem decode (xs : Blob) :
    Finality.number xs < 256^xs.length ∧
    NativeWire.putBE xs.length (Finality.number xs) = xs.map Fin.val := by
  suffices h : ∀ ys : Blob, Finality.number ys.reverse < 256^ys.reverse.length ∧
      NativeWire.putBE ys.reverse.length (Finality.number ys.reverse) = ys.reverse.map Fin.val by
    simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => simp [Finality.number,NativeWire.putBE]
  | cons x ys ih =>
    rw [List.reverse_cons]
    generalize h : ys.reverse = xs at *
    have step : Finality.number (xs ++ [x]) = Finality.number xs * 256 + x.val := by
      simp [Finality.number]
    rw [step,List.length_append,List.length_singleton,Nat.pow_succ,NativeWire.putBE,
      show (Finality.number xs * 256 + x.val) / 256 = Finality.number xs by omega,
      show (Finality.number xs * 256 + x.val) % 256 = x.val by omega,ih.2]
    exact ⟨by omega,by simp⟩

def channelID (h : Hash) (o : Offer) : Id :=
  ⟨Finality.number (List.ofFn (h (preimage o))),by
    have lt := (decode (List.ofFn (h (preimage o)))).1
    rw [List.length_ofFn] at lt
    exact lt⟩

theorem payload (h : Hash) (o : Offer) (a : Amount) :
    message (channelID h o) a = [67,76,77,0] ++
      ((List.ofFn (h (preimage o))).map Fin.val ++ NativeWire.putBE 8 a.val) := by
  have eq := (decode (List.ofFn (h (preimage o)))).2
  rw [List.length_ofFn] at eq
  simp only [message,channelID,eq]

theorem collision {h : Hash} {a b : Offer} {x y : Amount}
    (same : message (channelID h a) x = message (channelID h b) y)
    (ha : a.src < 2^160) (hb : b.src < 2^160) (da : a.dst < 2^160) (db : b.dst < 2^160) :
    x = y ∧ ((a.src = b.src ∧ a.dst = b.dst ∧ a.seq = b.seq) ∨
      (preimage a ≠ preimage b ∧ h (preimage a) = h (preimage b))) := by
  obtain ⟨eq,amount⟩ := injective.mp same
  refine ⟨amount,?_⟩
  by_cases e : preimage a = preimage b
  · exact Or.inl (unique ha hb da db e)
  have numeric := congrArg Fin.val eq
  exact Or.inr ⟨e,SHAMap.ofFn_unique (Finality.number_aux _ _ (by simp) 0 0 numeric).2⟩

inductive Op where
  | add (v : View) (f : Fund)
  | claim (v : View) (c : Claim)

def step (q : Primitives) (id : Id) (s : Book) : Op → Int × Book
  | .add v f => topUp v s {f with id := id}
  | .claim v c => collect q v s {c with id := id}

def run (q : Primitives) (id : Id) (s : Book) (xs : List Op) :=
  xs.foldl (fun t x => (step q id t x).2) s

def tracks (s t : Book) := ∀ l, t.object = some l → ∃ a, s.object = some a ∧
  l.offer = a.offer ∧ l.issued = a.issued ∧ a.funds ≤ l.funds ∧ a.paid ≤ l.paid ∧
  t.dest - s.dest = (l.paid : Int) - a.paid ∧ s.owner - t.owner = (l.funds : Int) - a.funds

variable {q : Primitives} {id : Id} {s t u : Book} {v : View} {f : Fund} {c : Claim}
  {l : Line} {xs : List Op}

theorem identity (s : Book) : tracks s s := by
  intro l eq
  exact ⟨l,eq,rfl,rfl,Nat.le_refl _,Nat.le_refl _,by omega,by omega⟩

theorem follows (a : tracks s t) (b : tracks t u) : tracks s u := by
  intro l hit
  obtain ⟨m,here,h₁,h₂,_,_,_,_⟩ := b l hit
  obtain ⟨k,there,g₁,g₂,_,_,_,_⟩ := a m here
  exact ⟨k,there,h₁.trans g₁,h₂.trans g₂,by omega,by omega,by omega,by omega⟩

theorem add_track (v : View) (s : Book) (f : Fund) : tracks s (topUp v s f).2 := by
  by_cases ok : fundCode v s.owner s.object f = 0
  · intro l hit
    simp only [topUp,applyWhen,ok,if_true] at hit
    cases atKey : s.object with
    | none => simp [atKey] at hit
    | some a =>
      cases ex : ended v.r a v.now with
      | true => simp [atKey,ex,refund] at hit
      | false =>
        simp [atKey,ex,fund] at hit
        subst l
        rw [atKey] at ok
        refine ⟨a,rfl,rfl,rfl,by simp,Nat.le_refl _,?_,?_⟩ <;>
          simp [topUp,applyWhen,ok,atKey,ex,fund] <;> omega
  · simpa [topUp,applyWhen,ok] using identity s

theorem claim_track (q : Primitives) (v : View) (c : Claim) (h : sound s) :
    tracks s (collect q v s c).2 := by
  by_cases ok : claimCode q v s.object c = 0
  · intro l hit
    simp only [collect,applyWhen,ok,if_true] at hit
    cases atKey : s.object with
    | none => simp [atKey] at hit
    | some a =>
      rw [atKey] at ok
      cases ex : ended v.r a v.now with
      | true => simp [atKey,ex,refund] at hit
      | false =>
        cases close : immediate a c with
        | true => simp [atKey,ex,pay,close,refund] at hit
        | false =>
          simp [atKey,ex,pay,close] at hit
          subst l
          have lo := (increases ex ok (h.2.2 _ atKey).1).1
          refine ⟨a,rfl,rfl,rfl,Nat.le_refl _,lo,?_,?_⟩ <;>
            simp [collect,applyWhen,atKey,ok,ex,pay,close,paid] <;> omega
  · simpa [collect,applyWhen,ok] using identity s

theorem one (q : Primitives) (id : Id) (h : sound s) (x : Op) :
    preserves s (step q id s x).2 ∧ tracks s (step q id s x).2 := by
  cases x with
  | add v f => exact ⟨fund_sound _ _ h,add_track _ _ _⟩
  | claim v c => exact ⟨claim_sound _ _ _ h,claim_track _ _ _ h⟩

theorem transit (a : preserves s t) (b : preserves t u) : preserves s u :=
  ⟨b.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,Int.le_trans a.2.2.2 b.2.2.2⟩

theorem history (q : Primitives) (id : Id) (h : sound s) (xs : List Op) :
    preserves s (run q id s xs) ∧ tracks s (run q id s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨unchanged h,identity s⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := one q id h x
    obtain ⟨d,e⟩ := ih a.1
    exact ⟨transit a d,follows b e⟩

theorem closed (q : Primitives) (id : Id) (noneLeft : s.object = none) (x : Op) :
    (step q id s x).1 ≠ 0 ∧ (step q id s x).2 = s := by
  cases x with
  | add v f => simp [step,topUp,applyWhen,noneLeft,absent_fund]
  | claim v c => simp [step,collect,applyWhen,noneLeft,absent_claim]

theorem terminal (q : Primitives) (id : Id) (noneLeft : s.object = none) (xs : List Op) :
    run q id s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change run q id (step q id s x).2 xs = s
    rw [(closed q id noneLeft x).2,ih]

theorem whole (h : sound s) (empty : s.object = none) {o : Offer}
    (ok : createCode v o = 0) (cash : (o.amount.val : Int) ≤ s.owner)
    (q : Primitives) (xs : List Op) :
    let t := run q (channelID SHAHalf.hash o) (create v s o).2 xs
    preserves s t ∧
    (∀ l, t.object = some l → l.offer = o ∧ t.dest - s.dest = l.paid ∧
      s.owner - t.owner = l.funds ∧ t.count = s.count + 1) ∧
    (t.object = none → t.count = s.count ∧ s.owner - t.owner = t.dest - s.dest) := by
  simp only [create,applyWhen,ok,if_true]
  have a := init h empty ok cash
  obtain ⟨b,track⟩ := history q (channelID SHAHalf.hash o) a.1 xs
  have p := transit a b
  have counts := p.2.2.1
  refine ⟨p,?_,?_⟩
  · intro l here
    obtain ⟨old,hit,offer,_,_,_,dest,owner⟩ := track _ here
    simp [start] at hit
    subst old
    simp [start,issue] at offer dest owner
    simp [countBase,empty,here] at counts
    simp [start,issue] at counts ⊢
    exact ⟨offer,dest,by omega,by omega⟩
  · intro here
    have tot := p.2.1
    simp [total,countBase,empty,here] at counts tot
    constructor <;> omega


/-- If a later destination claim is accepted, its signed limit must exceed
    the original cumulative payout even after intervening steps. -/
theorem past_payment (h : sound s) (hit : s.object = some l)
    {afterLine : Line} (found : (run q id s xs).object = some afterLine)
    (live : ended v.r afterLine v.now = false)
    (ok : claimCode q v (some afterLine) c = 0) {b : Amount} (req : c.balance = some b)
    (who : c.actor = l.offer.dst) (bytes : ∀ z, c.signature = some z → FlightKey.Bytes z)
    (address : c.id = id) :
    l.paid < b.val ∧ b.val ≤ (allowance c b).val ∧
      (∃ sig, c.signature = some sig ∧ authorized q l.offer.key sig id (allowance c b)) ∧
      (collect q v (run q id s xs) c).2.dest - s.dest = (b.val : Int) - l.paid := by
  obtain ⟨a,eq,persist,_,_,paidLE,delta,_⟩ := (history q id h xs).2 _ found
  rw [hit] at eq
  cases eq
  obtain ⟨sig,hs,_,_,amt,verified,low,_⟩ :=
    signed_payment live ok req (by rw [persist]; exact who) bytes
  rw [persist,address] at verified
  refine ⟨Nat.lt_of_le_of_lt paidLE low,amt,⟨sig,hs,verified⟩,?_⟩
  rw [(exact_delta found live ok).1]
  simp [requested,req]
  omega

theorem payout_journal (h : sound s) (hit : s.object = some l)
    (cap : total s ≤ Accounting.cap) (live : ended v.r l v.now = false)
    (ok : claimCode q v (some l) c = 0) {b : Amount} (req : c.balance = some b) :
    Accounting.accepts (Accounting.claimChannel s.dest l.funds l.paid b.val) 0 0 = true := by
  obtain ⟨_,upper,lower,_⟩ := (pay_iff req).mp ((change_iff live).mp ok).2.2.1
  simp [total,hit,held] at cap
  have pos := h.1
  exact (Accounting.channel_claim (dst := s.dest) (funds := l.funds)
    (paid := l.paid) (requested := b.val) (by omega) (by omega) h.2.1 (by omega)).1

theorem refund_journal (h : sound s) (hit : s.object = some l) (cap : total s ≤ Accounting.cap) :
    Accounting.accepts (Accounting.closeChannel s.owner l.funds l.paid) 0 0 = true := by
  have paidLE := (h.2.2 l hit).1
  have d := h.2.1
  simp [total,hit,held] at cap
  exact (Accounting.channel_close (funds := l.funds) (paid := l.paid)
    (by omega) h.1 (by omega)).1

end XRPL.ChannelHistory
