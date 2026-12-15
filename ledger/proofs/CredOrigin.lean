import CredCleanup

/-! The last one or two material credential writes identify who issued and
    who accepted the row. Histories use newest first in the per-key log. -/
namespace XRPL.CredOrigin
open CredActions CredCleanup

structure Write where
  packet : Packet
  close : Nat
  deriving DecidableEq, Repr

def issue (r : Row) (close : Nat) : Write :=
  ⟨⟨r.issuer,r.kind,.create r.subject r.uri r.expiry⟩,close⟩

def consent (r : Row) (close : Nat) : Write :=
  ⟨⟨r.subject,r.kind,.accept r.issuer⟩,close⟩

def History (r : Row) (log : List Write) :=
  ∃ start older, expired start r.expiry = false ∧
    (if r.accepted && r.subject != r.issuer then
      ∃ later, expired later r.expiry = false ∧
        log = consent r later :: issue r start :: older
    else log = issue r start :: older)

def Backed (old : Option Row) (log : List Write) :=
  ∀ r, old = some r → History r log

def Fits (old : Option Row) :=
  ∀ r, old = some r → ∀ t, r.expiry = some t → t < 2^32

def Bounded (x : Packet) : Prop :=
  ∀ s u t, x.action = .create s u (some t) → t < 2^32

def logStep (old : Option Row) (x : Packet) (f : Facts) (out : Result) (log : List Write) :=
  if out.row = old then log else ⟨x,f.close⟩ :: log

variable {old : Option Row} {r : Row} {x : Packet} {f again : Facts}
    {log : List Write} {route : Route} {out : Result}

theorem first (op : x.action = .create r.subject r.uri r.expiry)
    (who : x.account = r.issuer) (typ : x.kind = r.kind)
    (initial : r.accepted = (r.subject == r.issuer))
    (live : expired f.close r.expiry = false) (log : List Write) :
    History r (⟨x,f.close⟩::log) := by
  have same : x = (issue r f.close).packet := by cases x; simp_all [issue]
  refine ⟨f.close,log,live,?_⟩
  by_cases g : r.subject = r.issuer <;> simp [initial,g,same,issue]

theorem second (op : x.action = .accept r.issuer) (who : x.account = r.subject)
    (typ : x.kind = r.kind) (was : r.accepted = false)
    (ne : r.subject ≠ r.issuer) (live : expired f.close r.expiry = false)
    (prior : History r log) : History (changed r f) (⟨x,f.close⟩::log) := by
  obtain ⟨t,older,good,prior⟩ := prior
  simp only [was, Bool.false_and, Bool.false_eq_true, if_false] at prior
  have same : x = (consent r f.close).packet := by cases x; simp_all [consent]
  refine ⟨t,older,good,?_⟩
  rw [if_pos (by simp [changed, ne])]
  exact ⟨f.close,live,by rw [same,prior]; rfl⟩

def Holds (old : Option Row) (log : List Write) :=
  Fits old ∧ Backed old log

theorem unchanged (h : Holds old log) (eq : out.row = old) :
    Holds out.row (logStep old x f out log) := by simpa [eq,logStep]

theorem empty (no : old = none) (log : List Write) : Holds old log := by
  simp [Holds,no,Backed,Fits]

theorem success (ok : AtKey (key x) old) (bound : Bounded x)
    (base : Holds old log) (pass : (execute x old f).code = 0) :
    Holds (execute x old f).row (logStep old x f (execute x old f) log) := by
  cases op : x.action with
  | create s u t =>
    obtain ⟨page,_,vacant,eq⟩ := CredCases.created op pass
    have live := ((CredCases.create_success op).mp pass).2.2.2.2.2.2.1
    rw [eq]
    constructor
    · intro v ev n en
      cases ev
      change t = some n at en
      exact bound s u n (by rw [op,en])
    · intro v ev
      cases ev
      simp only [logStep,vacant,reduceCtorEq,if_false]
      exact first op rfl rfl rfl live log
  | accept i =>
    obtain ⟨prior,prev,unaccepted,live,eq⟩ := CredCases.accepted op pass
    obtain ⟨k,w⟩ := ok prior prev
    have keys : prior.subject = x.account ∧ prior.issuer = i ∧ prior.kind = x.kind := by
      simpa [Row.key,key,op] using k
    have ne : prior.subject ≠ prior.issuer := by
      intro g
      have := w.2.2.2.1 g
      rw [unaccepted] at this
      contradiction
    have different : some (changed prior f) ≠ old := by
      rw [prev]
      intro same
      have : true = prior.accepted := congrArg Row.accepted (Option.some.inj same)
      simp_all
    rw [eq]
    constructor
    · intro v ev
      cases ev
      exact base.1 prior prev
    · intro v ev
      cases ev
      rw [logStep, if_neg different]
      exact second (by rw [op,keys.2.1]) keys.1.symm keys.2.2.symm unaccepted ne live
        (base.2 prior prev)
  | delete s i =>
    obtain ⟨_,_,eq⟩ := CredCases.deleted op pass
    rw [eq]
    exact empty rfl _

theorem retained_history (ok : AtKey (key x) old) (bound : Bounded x)
    (base : Holds old log) (done : post old (execute x old f) again route = .posted out) :
    Holds out.row (logStep old x f out log) := by
  rcases post_cases done with orig|reset|⟨_,_,erased⟩
  · rw [orig]
    by_cases pass : (execute x old f).code = 0
    · exact success ok bound base pass
    have g : (execute x old f).row = old ∨ (execute x old f).row = none := by
      have gen : ∀ prev r, Effect (key x) prev r → r.code ≠ 0 → r.row = prev ∨ r.row = none := by
        intro prev r h bad
        cases h with
        | failed => exact .inl rfl
        | created | transferred => exact (bad rfl).elim
        | removed => exact .inr rfl
      exact gen old _ (effect ok) pass
    rcases g with h|h
    · exact unchanged base h
    · exact empty h _
  · exact unchanged base (congrArg Result.row reset)
  · rw [erased]
    exact empty rfl _

end XRPL.CredOrigin
