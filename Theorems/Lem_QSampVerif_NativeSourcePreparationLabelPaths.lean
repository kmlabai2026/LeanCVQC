import Theorems.Lem_QSampVerif_NativeSourceLabelEnsemble

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeCompleteSourceCall nativeSourcePublicRecord nativeSourcePreparationKetStep

/-- The genuine source preparation family carries the exact original
first report for either choice, including the ideal twirl indices. -/
noncomputable def nativeSourcePreparationBranches {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (c : NativeSourceChoice) (ψ : QState m) :
    NativeSourceReservedBranches m (Qubits 9 × NativePreparationRecord S κ L first) where
  record := nativeSourcePublicRecord S κ L first c
  state r := (nativeCompleteSourceCall S κ L first next c).op r *ᵥ ψ

private theorem nativeSourcePreparationBranches_first {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let K := nativeSourcePreparationKetStep k S κ L first next (fun _ => c)
    let T := nativeSourcePreparationBranches S κ L first next c ψ
    K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history := by
  intro K T
  simp only [K,nativeSourcePreparationKetStep,Finsupp.linearCombination_single,one_smul,T,
    NativeSourceReservedBranches.paths,nativeSourcePreparationBranches]

/-- The original preparation and reserved response give one complete
labelled density through the same two genuinely executed replies. -/
theorem nativeSourcePreparation_labelPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let K := nativeSourcePreparationKetStep k S κ L first next (fun _ => c)
    let T := nativeSourcePreparationBranches S κ L first next c ψ
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next c.anchor (K (Finsupp.single (history,ψ) 1))) =
      T.density Finset.univ next c.anchor (nativeSourceLabels history) := by
  intro K T
  have hFirst : K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history :=
    nativeSourcePreparationBranches_first k S κ L first next c history ψ
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next c.anchor x)) hFirst).trans
    (T.read_paths k Finset.univ next c.anchor history)

end QSampVerif.HNTest.NativeLabel
