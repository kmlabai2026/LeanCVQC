import Theorems.Lem_QSampVerif_NativeSourceReconstructedPhasePaths

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseKetStep nativeSourcePhaseBranchKet nativeMarkedSecondLinear retainedRecordedKet

/-- A raw branch family can be averaged before applying the reserved
response because its surviving label density is linear in that
weighted family. -/
private theorem nativeSourceReservedBranches_weighted {n : ℕ} (k : ℕ) {A R : Type*} [Fintype A]
    (T : A → NativeSourceReservedBranches (nativeSourceWidth n k) R) (rows : Finset R)
    (next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (history : List NativeSourcePublicRecord)
    (weight : A → ℝ) :
    nativeSourceLabelKetDensity n (k+1)
      (nativeSourceSecondKetStep k next anchor (∑ a, weight a • (T a).paths k rows history)) =
      ∑ a, weight a • (T a).density rows next anchor (nativeSourceLabels history) := by
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun x => weight a • x) ((T a).read_paths k rows next anchor history)

/-- The actual forced-axis phase uses independent prefix-twirl and
axis advice before its original encrypted raw response. -/
theorem nativeSourceForcedBranches_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z
    let T (a : Qubits i.val × SourceAxisRequest) :=
      nativeSourceReconstructedBranches S κ L first next anchor (forcedSourceAxes i a.2) (forcedSourceQuestion i a.2)
        decode pair z (defectRecordedTail (nativeSourceWidth n k) axes i side a.1) ψ
    K (Finsupp.single (history,ψ) 1) =
      ∑ a : Qubits i.val × SourceAxisRequest,
        nativeSourceRetainedExtraWeight (.inr (((some i,side),pair),z)) • (T a).paths k Finset.univ history := by
  intro choose K T
  let w : ℝ := (1/2)^i.val
  let v : ℝ := (Fintype.card SourceAxisRequest : ℝ)⁻¹
  have hPhase := nativeSourceForcedPhaseKet_single k S κ L first next choose i side pair z history ψ
  have hPaths (a : Qubits i.val × SourceAxisRequest) :
      (T a).paths k Finset.univ history =
        ∑ r : SourceRecord S κ L first, ∑ b : Qubits 9,
          let p := nativeSourceOriginalPacket S κ L first (forcedSourceQuestion i a.2) r
          let φ := nativeSourcePhaseBranchKet S κ L first next anchor (forcedSourceAxes i a.2) decode pair z r ψ ∘
            retainedLayoutBasis (nativeSourceWidth n k)
          let χ := retainedRecordedKet b (runLayered (defectRecordedTail (nativeSourceWidth n k) axes i side a.1) φ) ∘
            retainedLayoutBasis (nativeSourceWidth n k)
          Finsupp.single (history++[(p.1,p.2,b)],χ) 1 := by
    unfold NativeSourceReservedBranches.paths
    rw [Fintype.sum_prod_type]
    rfl
  rw [Fintype.sum_prod_type,nativeSourceRetainedExtraWeight_forced]
  calc
    _ = w • ∑ a : Qubits i.val, v • ∑ W : SourceAxisRequest, (T (a,W)).paths k Finset.univ history := by
      simp only [hPaths]
      exact hPhase
    _ = _ := by simp only [Finset.smul_sum,← mul_smul,w,v]

/-- The actual forced-axis preparation and original reserved response
give the average of their independently chosen labelled densities. -/
theorem nativeSourceForcedPhase_labelPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z
    let T (a : Qubits i.val × SourceAxisRequest) :=
      nativeSourceReconstructedBranches S κ L first next anchor (forcedSourceAxes i a.2) (forcedSourceQuestion i a.2)
        decode pair z (defectRecordedTail (nativeSourceWidth n k) axes i side a.1) ψ
    let w := nativeSourceRetainedExtraWeight (.inr (((some i,side),pair),z))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a : Qubits i.val × SourceAxisRequest, w • (T a).density Finset.univ next anchor (nativeSourceLabels history) := by
  intro choose K T w
  have hFirst := nativeSourceForcedBranches_paths k S κ L first next anchor axes reference decode i side pair z history ψ
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor x)) hFirst).trans
    (nativeSourceReservedBranches_weighted k T Finset.univ next anchor history (fun _ => w))

end QSampVerif.HNTest.NativeLabel
