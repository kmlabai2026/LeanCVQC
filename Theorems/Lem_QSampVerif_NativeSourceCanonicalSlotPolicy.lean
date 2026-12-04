import Theorems.Lem_QSampVerif_NativeSourceBelowCutoffTape
import Theorems.Lem_QSampVerif_NativeSourceSparseWindowOrder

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

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
