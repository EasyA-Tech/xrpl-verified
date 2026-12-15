import CredCases
import InvariantFallback

/-! Credential retention under outer transaction reset and metadata routing.
    The credential row survives a plain reset. A failed replay of deleteSLE
    can leave partial directory edits, represented by an unknown effect. -/
namespace XRPL.CredCleanup
open CredActions
open InvariantFallback (Config Reset Entry Candidate)
open InvariantDispatch (Correct)

structure Route where
  fee : Int
  changes : Nat
  failHard : Bool
  retry : Bool
  reset : Reset
  config : Config

inductive Final where
  | discarded
  | uncertain
  | posted (out : Result)
  deriving DecidableEq, Repr

def entry (out : Result) (route : Route) : Entry :=
  InvariantFallback.enter out.code route.fee route.changes route.failHard route.retry route.reset

def collected (old : Option Row) (out : Result) (route : Route) : Bool :=
  decide (route.changes ≤ 5200) && !route.failHard && out.code == 148 &&
    old.isSome && out.row.isNone

/-- A second call targets the same credential in the restored ledger.
    Reapplication failures are logged without replacing the TER. -/
def replay (r : Row) (again : Facts) : Final :=
  if eraseCode r again = 0 then .posted ⟨148,none,some (unitOwner r),none⟩
  else .uncertain

def retained (old : Option Row) (out : Result) (again : Facts) (route : Route) : Final :=
  if out.code = 0 ∧ route.changes ≤ 5200 then .posted out
  else if collected old out route ∧ (entry out route).code = 148 then
    match old with
    | none => .posted (stop 148 none)
    | some r => replay r again
  else .posted (stop (entry out route).code old)

def post (old : Option Row) (out : Result) (again : Facts) (route : Route) : Final :=
  match InvariantFallback.run (entry out route) route.config with
  | .applied c =>
    if c.scope = some .full then retained old out again route
    else .posted (stop c.code old)
  | _ => .discarded

variable {x : Packet} {old : Option Row} {f again : Facts} {r : Row}
  {out final : Result} {route : Route} {k : Key} {i : Nat}

theorem collect_iff : collected old out route = true ↔
    route.changes ≤ 5200 ∧ route.failHard = false ∧ out.code = 148 ∧ old ≠ none ∧
      out.row = none := by
  simp [collected,Option.isSome_iff_ne_none,and_assoc]

theorem expired_entry (code : out.code = 148) (size : route.changes ≤ 5200)
    (soft : route.failHard = false) :
    entry out route = InvariantFallback.persist 148 route.reset := by
  simp [entry,InvariantFallback.enter,code,soft,Nat.not_lt.mpr size,InvariantFallback.special]

theorem expired_code (code : out.code = 148) (size : route.changes ≤ 5200)
    (soft : route.failHard = false) :
    (entry out route).code = 148 ↔ route.reset.result = 0 ∨ route.reset.result = 148 := by
  rw [expired_entry code size soft]
  by_cases ok : route.reset.result = 0 <;> simp [InvariantFallback.persist,ok]

theorem hard (code : 100 ≤ out.code) (flag : route.failHard = true) :
    post old out again route = .discarded := by
  have no : (entry out route).canApply = false := by
    rw [entry,flag]
    exact InvariantFallback.no_claim_hard _ _ (.inl code)
  simp [post,InvariantFallback.run,no]

theorem dry (flag : route.config.dry = true) :
    post old out again route = .discarded := by
  cases h : InvariantFallback.run (entry out route) route.config with
  | applied c => exact (InvariantFallback.dry_excludes flag h).elim
  | _ => simp [post,h]

def Ordinary (route : Route) : Prop :=
  route.changes ≤ 5200 ∧ route.failHard = false ∧ route.reset.result = 0 ∧
    0 ≤ route.reset.fee ∧ route.config.firstLarge = false ∧ route.config.dry = false ∧
    Correct .full route.config.tests

theorem expiry_replay (normal : Ordinary route) (code : out.code = 148)
    (deleted : out.row = none) :
    post (some r) out again route = replay r again := by
  obtain ⟨size,soft,ok,fee,fit,live,good⟩ := normal
  have en : entry out route = ⟨148,route.reset.fee,true⟩ := by
    rw [expired_entry code size soft]
    simp [InvariantFallback.persist,ok]
  have posted := InvariantFallback.keep_original (e := entry out route) (f := route.config)
    (by rw [en]) (by rw [en]; exact .inr (by decide : (100 : Int) ≤ 148)) (by simp [en])
    (by rw [en]; exact fee) fit live good
  have collect : collected (some r) out route = true :=
    collect_iff.mpr ⟨size,soft,code,by simp,deleted⟩
  rw [post,posted]
  simp [retained,code,collect,en]

theorem expiry_post (normal : Ordinary route) (op : x.action = .accept i)
    (pass : flight x = 0) (ready : CredCases.Ready f) (pending : r.accepted = false)
    (late : expired f.close r.expiry = true) (clean : eraseCode r f = 0)
    (repeatOK : eraseCode r again = 0) :
    post (some r) (execute x (some r) f) again route =
      .posted ⟨148,none,some (r.issuer,r.sponsor),none⟩ := by
  rw [CredCases.expired_retained op pass ready pending late clean]
  rw [expiry_replay normal rfl rfl]
  simp [replay,repeatOK,unitOwner,owner,pending]

theorem replay_failed (bad : eraseCode r again ≠ 0) : replay r again = .uncertain := by
  simp [replay,bad]

theorem oversize (many : 5200 < route.changes) :
    retained old out again route = .posted (stop (entry out route).code old) := by
  simp [retained,collected,Nat.not_le.mpr many]

theorem reset_changed (err : out.code = 148) (changed : (entry out route).code ≠ 148) :
    retained old out again route = .posted (stop (entry out route).code old) := by
  simp [retained,err,changed]

theorem success (h : out.code = 0) (sz : route.changes ≤ 5200) (fee : 0 ≤ route.fee)
    (fit : route.config.firstLarge = false) (live : route.config.dry = false)
    (good : Correct .full route.config.tests) : post old out again route = .posted out := by
  have en : entry out route = ⟨0,route.fee,true⟩ := by
    simp [entry,InvariantFallback.enter,h,Nat.not_lt.mpr sz,InvariantFallback.special]
  have posted := InvariantFallback.keep_original (e := entry out route) (f := route.config)
    (by rw [en]) (by rw [en]; exact .inl rfl) (by simp [en]) (by rw [en]; exact fee) fit live good
  rw [post,posted]
  simp [retained,h,sz]

def Alternative (old : Option Row) (out final : Result) : Prop :=
  final = out ∨ final = stop final.code old ∨
    ∃ prior, old = some prior ∧ final = ⟨148,none,some (unitOwner prior),none⟩

theorem retained_cases (done : retained old out again route = .posted final) :
    Alternative old out final := by
  unfold retained at done
  split at done
  · exact .inl (Final.posted.inj done).symm
  split at done
  · cases old with
    | none =>
      cases done
      exact .inr (.inl rfl)
    | some row =>
      simp only [replay] at done
      split at done
      · cases done
        exact .inr (.inr ⟨_,rfl,rfl⟩)
      · contradiction
  · cases done
    exact .inr (.inl rfl)

theorem post_cases (done : post old out again route = .posted final) :
    Alternative old out final := by
  unfold post at done
  split at done
  · split at done
    · exact retained_cases done
    · cases done
      exact .inr (.inl rfl)
  · contradiction

theorem post_preserves (ok : AtKey (key x) old)
    (done : post old (execute x old f) again route = .posted final) :
    AtKey (key x) final.row := by
  rcases post_cases done with orig|reset|⟨_,_,removed⟩
  · rw [orig]
    exact preserves ok
  · rw [reset]
    exact ok
  · rw [removed]
    exact at_none

theorem post_projection (ok : AtKey (key x) old)
    (done : post old (execute x old f) again route = .posted final) (p : UnitOwner → Bool) :
    amount p (units final.row) = amount p (units old) + move p final := by
  rcases post_cases done with orig|reset|⟨_,prior,removed⟩
  · rw [orig]
    exact projection ok _
  · rw [reset]
    simp [move,stop]
  · rw [prior,removed]
    exact balance (Effect.removed (k := key x) _ _ (.inr rfl)) p


end XRPL.CredCleanup
