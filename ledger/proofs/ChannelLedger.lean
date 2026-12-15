import ChannelRules
import Accounting

/-! One channel key, two distinct accounts. Each operation projects only the
    channel-specific changes following ordinary fee and sequence handling. -/
namespace XRPL.ChannelLedger
open ChannelRules ChannelAuthorization
open CredentialPolicy (Id Time)
open SignedClose (Primitives)

structure Book where
  owner : Int
  dest : Int
  count : Nat
  object : Option Line
  deriving Repr

def held (l : Line) := (l.funds : Int) - l.paid
def total (s : Book) := s.owner + s.dest + ((s.object.map held).getD 0)
def countBase (s : Book) := (s.count : Int) - (if s.object.isSome then 1 else 0)
def sound (s : Book) :=
  0 ≤ s.owner ∧ 0 ≤ s.dest ∧ ∀ l, s.object = some l →
    l.paid ≤ l.funds ∧ l.offer.src ≠ l.offer.dst ∧ 0 < s.count

def issue (r : Rules) (o : Offer) : Line :=
  ⟨o,if r.sequence then some o.seq else none,o.amount.val,0,none,true⟩

def start (v : View) (s : Book) (o : Offer) : Book :=
  ⟨s.owner - o.amount.val,s.dest,s.count + 1,some (issue v.r o)⟩

def fund (s : Book) (l : Line) (f : Fund) : Book :=
  {s with
    owner := s.owner - f.amount.val
    object := some {l with funds := l.funds + f.amount.val, expiry := f.expiry.or l.expiry}}

def refund (s : Book) (l : Line) : Book :=
  ⟨s.owner + held l,s.dest,s.count - 1,none⟩

def schedule (v : View) (l : Line) (c : Claim) : Option Time :=
  if c.renew then none else if c.close then
    some (ChannelTime.deadline v.r.clean32 v.now l.offer.delay l.expiry)
  else l.expiry

def paid (v : View) (l : Line) (c : Claim) : Line :=
  {l with paid := requested l c,expiry := schedule v l c}

def pay (v : View) (s : Book) (l : Line) (c : Claim) : Book :=
  let t := {s with dest := s.dest + requested l c - l.paid, object := some (paid v l c)}
  if immediate l c then refund t (paid v l c) else t

def applyWhen (code : Int) (before after : Book) : Int × Book :=
  (code,if code = 0 then after else before)

def create (v : View) (s : Book) (o : Offer) :=
  applyWhen (createCode v o) s (start v s o)

def topUp (v : View) (s : Book) (f : Fund) :=
  applyWhen (fundCode v s.owner s.object f) s (match s.object with
    | none => s
    | some l => if ended v.r l v.now then refund s l else fund s l f)

def collect (q : Primitives) (v : View) (s : Book) (c : Claim) :=
  applyWhen (claimCode q v s.object c) s (match s.object with
    | none => s
    | some l => if ended v.r l v.now then refund s l else pay v s l c)

def preserves (s t : Book) :=
  sound t ∧ total t = total s ∧ countBase t = countBase s ∧ s.dest ≤ t.dest

variable {s t : Book} {v : View} {q : Primitives} {l : Line} {f : Fund} {o : Offer} {c : Claim}

theorem unchanged (h : sound s) : preserves s s := ⟨h,rfl,rfl,Int.le_refl _⟩

theorem reject {code : Int} (failed : code ≠ 0) : (applyWhen code s t).2 = s := by
  simp [applyWhen,failed]

theorem init (h : sound s) (empty : s.object = none) (ok : createCode v o = 0)
    (cash : (o.amount.val : Int) ≤ s.owner) : preserves s (start v s o) := by
  have distinct := (create_iff.mp ok).2.1
  simp [preserves,sound,total,countBase,start,issue,held,empty,distinct,h.2.1]
  omega

theorem pre_fee_gap (ok : createCode v o = 0) (fee : Int) (eq : s.owner = v.preFee - fee) :
    (v.reserve : Int) - fee ≤ (start v s o).owner := by
  have enough := (create_iff.mp ok).2.2.2.2.1
  simp [start]
  omega

theorem init_reserve (h : sound s) (empty : s.object = none) (ok : createCode v o = 0)
    (fee : Int) (eq : s.owner = v.preFee - fee) (covered : fee ≤ (v.reserve : Int)) :
    preserves s (start v s o) := by
  have gap := pre_fee_gap ok fee eq
  simp [start] at gap
  exact init h empty ok (by omega)

theorem closing (h : sound s) (atKey : s.object = some l) : preserves s (refund s l) := by
  obtain ⟨backed,_,positive⟩ := h.2.2 _ atKey
  simp [preserves,sound,refund,held,h.2.1,total,countBase,atKey]
  have := h.1
  omega

theorem funded_ok (h : sound s) (atKey : s.object = some l)
    (live : ended v.r l v.now = false) (ok : fundCode v s.owner (some l) f = 0) :
    preserves s (fund s l f) ∧ (v.reserve : Int) ≤ (fund s l f).owner := by
  obtain ⟨backed,distinct,positive⟩ := h.2.2 _ atKey
  have enough := ((funded live).mp ok).2.2.2.2.2.2.1
  simp [preserves,sound,fund,held,h.2.1,total,countBase,atKey,distinct,positive]
  omega

theorem paid_ok (h : sound s) (atKey : s.object = some l)
    (live : ended v.r l v.now = false) (ok : claimCode q v (some l) c = 0) :
    preserves s (pay v s l c) := by
  obtain ⟨backed,distinct,positive⟩ := h.2.2 _ atKey
  obtain ⟨low,high,_⟩ := increases live ok backed
  have := h.1
  have dest := h.2.1
  cases imm : immediate l c <;>
    simp [preserves,sound,pay,imm,refund,paid,held,total,countBase,atKey,distinct,positive,high] <;> omega

theorem create_sound (h : sound s) (empty : s.object = none)
    (cash : createCode v o = 0 → (o.amount.val : Int) ≤ s.owner) :
    preserves s (create v s o).2 := by
  by_cases ok : createCode v o = 0
  · simpa [create,applyWhen,ok] using init h empty ok (cash ok)
  · simpa [create,applyWhen,ok] using unchanged h

theorem fund_sound (v : View) (f : Fund) (h : sound s) :
    preserves s (topUp v s f).2 := by
  by_cases ok : fundCode v s.owner s.object f = 0
  · simp [topUp,applyWhen,ok]
    cases hit : s.object with
    | none => exact unchanged h
    | some l =>
      rw [hit] at ok
      cases past : ended v.r l v.now
      · simpa [past] using (funded_ok h hit past ok).1
      · simpa [past] using closing h hit
  · simpa [topUp,applyWhen,ok] using unchanged h

theorem claim_sound (q : Primitives) (v : View) (c : Claim) (h : sound s) :
    preserves s (collect q v s c).2 := by
  by_cases ok : claimCode q v s.object c = 0
  · simp [collect,applyWhen,ok]
    cases hit : s.object with
    | none => exact unchanged h
    | some l =>
      rw [hit] at ok
      cases past : ended v.r l v.now
      · simpa [past] using paid_ok h hit past ok
      · simpa [past] using closing h hit
  · simpa [collect,applyWhen,ok] using unchanged h

theorem expiry (atKey : s.object = some l) (past : ended v.r l v.now = true)
    (dirs : closeCode v l = 0) :
    (fundFlight v.r f = 0 → topUp v s f = (0,refund s l)) ∧
    (claimGuard q v (some l) c = 0 → collect q v s c = (0,refund s l)) := by
  constructor
  · intro fl
    have eq := (expired_fund (balance := s.owner) past).mpr ⟨fl,dirs⟩
    simp [topUp,applyWhen,atKey,past,eq]
  · intro fl
    have eq := (expired_claim past).mpr ⟨fl,dirs⟩
    simp [collect,applyWhen,atKey,past,eq]

theorem exact_delta (atKey : s.object = some l) (live : ended v.r l v.now = false)
    (ok : claimCode q v (some l) c = 0) :
    (collect q v s c).2.dest = s.dest + requested l c - l.paid ∧
    ((collect q v s c).2.object = none ↔ immediate l c = true) ∧
    (collect q v s c).2.owner =
      s.owner + (if immediate l c then (l.funds : Int) - requested l c else 0) := by
  cases imm : immediate l c <;>
    simp [collect,applyWhen,atKey,live,ok,pay,imm,refund,paid,held]

end XRPL.ChannelLedger
