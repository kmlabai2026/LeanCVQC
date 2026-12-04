import Theorems.Lem_QSampVerif_NativeSourceLabelEnsemble

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseBranchKet nativeSourcePhaseKetStep retainedRecordedKet nativeMarkedSecondLinear

/-- Both original reconstructed modes keep the raw first reply
alongside the exact newly reconstructed private label and live ket. -/
noncomputable def nativeSourceReconstructedBranches {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest) (question : Question 9)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth m))
    (ψ : QState m) : NativeSourceReservedBranches m (SourceRecord S κ L first × Qubits 9) where
  record r :=
    let p := nativeSourceOriginalPacket S κ L first question r.1
    (p.1,p.2,r.2)
  state r := nativeSourceReconstructedBeforeKet S κ L first next anchor axes decode pair z tail r.1 r.2 ψ

theorem nativeSourceReconstructedBranches_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z
    let word := reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes
    let T := nativeSourceReconstructedBranches S κ L first next anchor axes (preparationQuestion 9 axes) decode pair z word ψ
    K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history := by
  intro choose K word T
  unfold NativeSourceReservedBranches.paths
  rw [Fintype.sum_prod_type]
  simpa only [T,nativeSourceReconstructedBranches,nativeSourceReconstructedBeforeKet] using
    nativeSourceReconstructedPhaseKet_single k S κ L first next choose pair z history ψ

/-- The physical reconstructed preparation and its original reserved
response produce the complete density on the reconstructed labels. -/
theorem nativeSourceReconstructedPhase_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z
    let word := reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes
    let T := nativeSourceReconstructedBranches S κ L first next anchor axes (preparationQuestion 9 axes) decode pair z word ψ
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      T.density Finset.univ next anchor (nativeSourceLabels history) := by
  intro choose K word T
  have hFirst : K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history :=
    nativeSourceReconstructedBranches_paths k S κ L first next anchor axes reference decode pair z history ψ
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor x)) hFirst).trans
    (T.read_paths k Finset.univ next anchor history)

/-- Both the original paths and the fixed-cipher representation
retain the same original reconstructed label sectors. -/
theorem nativeSourceReconstructedBranches_density_eq {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (question : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth (nativeSourceWidth n k))) (labels : List (Qubits 9))
    (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceReconstructedBranches S κ L first next anchor axes question decode pair z tail ψ
    T.density Finset.univ next anchor labels =
      nativeSourceReconstructedPhaseLabelDensity k S κ L first next anchor axes decode pair z tail labels ψ := by
  intro T
  ext label x y
  simp only [NativeSourceReservedBranches.density,nativeSourceReconstructedPhaseLabelDensity,Finsupp.finsetSum_apply,
    Matrix.sum_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [T,nativeSourceReconstructedBranches,nativeSourceReconstructedPhaseOutput]

end QSampVerif.HNTest.NativeLabel
