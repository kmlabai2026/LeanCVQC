import Theorems.Lem_QSampVerif_NativeSourceBelowCutoffTape
import Theorems.Lem_QSampVerif_NativeSourceSparseWindowOrder
import Theorems.Lem_QSampVerif_NativeSourceProtectedLog

set_option autoImplicit false
set_option maxRecDepth 10700
set_option maxHeartbeats 2800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The physical mode on a canonical term below or at the cutoff. An
unmarked slot remains ideal until the cutoff is reached. -/
noncomputable def nativeSourceCanonicalMode {K : ℕ} (d : ℕ) (A : Finset (Fin K))
    (family : ↥A → SourceDefectFamily) (i : Fin K) : Bool ⊕ SourceDefectFamily :=
  if A.card = d then nativeStoppedMarkedMode A family i
  else if h : i ∈ A then .inr (family ⟨i,h⟩) else .inl true

theorem nativeSourceCanonicalMode_substitution {K d : ℕ} (A : Finset (Fin K)) (hA : A.card ≤ d)
    (family : ↥A → SourceDefectFamily) (i : Fin K) :
    (sourceStoppedCanonicalTape A family).substitution d i.val =
      match nativeSourceCanonicalMode d A family i with
      | .inl b => if b then .ideal else .real
      | .inr f => .paired f := by
  by_cases h : A.card = d
  · simp only [nativeSourceCanonicalMode,if_pos h]
    exact nativeStoppedMarkedMode_eq_static A h family (sourceStoppedCanonicalTape A family)
      (sourceStoppedCanonicalTape_mark A family) (sourceStoppedCanonicalTape_family A family) i
  · have hLess : A.card < d := lt_of_le_of_ne hA h
    rw [nativeSourceBelowCutoffTape_substitution A hLess family i]
    simp only [nativeSourceCanonicalMode,if_neg h]
    by_cases hi : i ∈ A <;> simp [hi]

/-- On a retained position the original substitute reads the same
canonical mode as the window model at its actual retained rank. -/
theorem NativeSourceHistoryInputs.sparseWindowCanonicalPolicy {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (A : Finset (Fin modes.length)) (hA : A.card ≤ d) (family : ↥A → SourceDefectFamily)
    (hTape : x.tape = sourceStoppedCanonicalTape A family) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length rounds
    ∀ (hFull : windows.before.length = modes.length) (j : Fin windows.tagged.length) (hTag : (windows.tagged.get j).2 = true),
    let k := Fin.cast hFull ⟨nativeSourceAttemptRank windows j.val,nativeSourceAttemptRank_lt_of_kept windows j hTag⟩
    rspIndexedMarkedPolicy C₀ d modes coins x.tape j.val =
      match nativeSourceCanonicalMode d A family k with
      | .inl b => if b then .ideal else .real
      | .inr f => .paired f := by
  intro coins windows hFull j hTag k
  have hLen : windows.tagged.length = rounds := by simp [windows,rspSourceKeepWindows_tagged]
  have hj : j.val < rounds := hLen ▸ j.isLt
  have hKeep := congrArg Prod.snd (x.sparseWindowTag S C₀ d κ L modes j)
  have hKept : x.retain S C₀ κ L d modes j.val = true := hKeep.symm.trans hTag
  have hChoice : rspIndexedChoice C₀ modes.length d coins j.val = true := (Bool.and_eq_true_iff.mp hKept).1
  have hRank : nativeSourceAttemptRank windows j.val = rspIndexedMarkedKept C₀ modes.length d coins j.val :=
    (x.sparseRank_eq_windowRank S C₀ d κ L modes j.val hj.le).symm.trans (x.retain_count S C₀ κ L d modes j.val)
  rw [rspIndexedMarkedPolicy,if_pos hChoice,← hRank,hTape]
  exact nativeSourceCanonicalMode_substitution A hA family k

/-- The retained-window position reads its original logical attempt. -/
def nativeSourceWindowKeptClock (windows : RSPKeepWindows) (k : ℕ) : ℕ :=
  ((windows.before[k]?).getD ([],0)).2

theorem nativeSourceWindowKeptClock_at (pick : ℕ → Bool) (K N : ℕ)
    (j : Fin (rspSourceKeepWindows pick K N).tagged.length)
    (hTag : ((rspSourceKeepWindows pick K N).tagged.get j).2 = true) :
    let windows := rspSourceKeepWindows pick K N
    nativeSourceWindowKeptClock windows (nativeSourceAttemptRank windows j.val) = j.val := by
  intro windows
  have hk := nativeSourceAttemptRank_lt_of_kept windows j hTag
  rw [nativeSourceWindowKeptClock,List.getElem?_eq_getElem hk,Option.getD_some]
  exact nativeSourceAttemptRank_windowIndex pick K N j hTag

/-- The retained axes use the exact original preparation request at
this rank. This choice is independent of the prior public outcomes. -/
def nativeSourceWindowKeptAxes (windows : RSPKeepWindows) (request : ℕ → RSPAttemptRequest)
    (k : ℕ) (_ : List NativeSourcePublicRecord) : SourceAxisRequest :=
  sourceRequestAxes (request (nativeSourceWindowKeptClock windows k))

/-- The retained extraction anchor is the original anchor at its clock. -/
def nativeSourceWindowKeptAnchor {N : ℕ} (windows : RSPKeepWindows) (anchor : Fin N → Fin 9) (k : ℕ) : Fin 9 :=
  if h : nativeSourceWindowKeptClock windows k < N then anchor ⟨nativeSourceWindowKeptClock windows k,h⟩ else 0

theorem nativeSourceWindowKeptAnchor_at (pick : ℕ → Bool) (K N : ℕ) (anchor : Fin N → Fin 9)
    (j : Fin (rspSourceKeepWindows pick K N).tagged.length)
    (hTag : ((rspSourceKeepWindows pick K N).tagged.get j).2 = true) (hj : j.val < N) :
    let windows := rspSourceKeepWindows pick K N
    nativeSourceWindowKeptAnchor windows anchor (nativeSourceAttemptRank windows j.val) = anchor ⟨j.val,hj⟩ := by
  intro windows
  have h := nativeSourceWindowKeptClock_at pick K N j hTag
  change nativeSourceWindowKeptClock windows (nativeSourceAttemptRank windows j.val) = j.val at h
  have hFit : nativeSourceWindowKeptClock windows (nativeSourceAttemptRank windows j.val) < N := h.symm ▸ hj
  rw [nativeSourceWindowKeptAnchor,dif_pos hFit]
  exact congrArg anchor (Fin.ext h)

/-- A complete raw history can pass the original shortage test only
when all the retained original windows were reached. -/
theorem nativeSourceGroupedLog_pass_full {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (records : List NativeSourcePublicRecord) (hLength : records.length = N) :
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length N
    let request := rspIndexedRequest C₀ d modes coins
    rspAttemptChecks C₀ d modes.length (nativeSourceGroupedLog modes.length request records) = true →
      windows.before.length = modes.length := by
  intro pick windows request hPass
  have hChoice : sourceRequestPrepares request = pick := by
    funext i
    unfold request sourceRequestPrepares rspIndexedRequest rspAttemptRequestAtCount pick
    cases h : rspChoosePreparation C₀ modes.length d (coins i).keep <;> simp [rspIndexedChoice,h]
  have hWindows : windows.before.length = (rspKeptIndices pick modes.length N).length := by
    have h := congrArg List.length (rspSourceKeepWindows_spec pick modes.length N).1
    simpa only [windows,List.length_map] using h
  have hLog : (nativeSourceGroupedLog modes.length request records).retained.length = windows.before.length := by
    rw [nativeSourceGroupedLog_eq_protected,hLength,hWindows]
    simp only [nativeSourceProtectedLog,List.length_reverse,List.length_map,hChoice]
  have hEnough : modes.length ≤ (nativeSourceGroupedLog modes.length request records).retained.length := by
    simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hPass
    exact hPass.1
  have hLimit : windows.before.length ≤ modes.length := by
    rw [hWindows,rspKeptIndices_count]
    exact min_le_left _ _
  exact le_antisymm hLimit (hLog ▸ hEnough)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
