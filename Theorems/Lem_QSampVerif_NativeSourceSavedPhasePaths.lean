import Theorems.Lem_QSampVerif_NativeSourceSavedPhaseAverage
import Theorems.Lem_QSampVerif_NativeSourceLabelEnsemble

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical
attribute [local irreducible] nativeSourcePhaseBranchKet nativeMarkedSecondLinear nativeSourcePhaseKetStep

/-- The first saved-phase operation writes the decoded label to the
original protected reply record. -/
theorem nativeSourceSavedPhase_first {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes)
    let record (r : SourceRecord S κ L first) : NativeSourcePublicRecord :=
      ((packet r).1,(packet r).2,preparationBits (oldSourceLabel S κ L first axes decode r))
    let ket (r : SourceRecord S κ L first) : QState (regularTagWidth (nativeSourceWidth n k)) := nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘
      retainedLayoutBasis (nativeSourceWidth n k)
    nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z (Finsupp.single (history,ψ) 1) =
      ∑ r, Finsupp.single (history++[record r],ket r) 1 :=
  nativeSourceSavedPhaseKet_single k S κ L first next (fun _ => ⟨false,anchor,axes,reference,decode⟩) pair z history ψ

/-- The first physical saved-phase reply exposes its private decoded
label together with the live ket used by the reserved response. -/
noncomputable def nativeSourceSavedPhaseBranches {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (ψ : QState m) :
    NativeSourceReservedBranches m (SourceRecord S κ L first) where
  record r :=
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) r
    (packet.1,packet.2,preparationBits (oldSourceLabel S κ L first axes decode r))
  state r := nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis m

/-- Resolve both original replies of the saved phase and keep the exact
density in the verifier's decoded label sectors. -/
theorem nativeSourceSavedPhase_paths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceSavedPhaseBranches S κ L first next anchor axes decode pair z ψ
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      T.density Finset.univ next anchor (nativeSourceLabels history) := by
  intro T choose K
  have hFirst : K (Finsupp.single (history,ψ) 1) = T.paths k Finset.univ history :=
    nativeSourceSavedPhase_first k S κ L first next anchor axes reference decode pair z history ψ
  exact (congrArg (fun x => nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor x)) hFirst).trans
    (T.read_paths k Finset.univ next anchor history)

/-- The saved original paths and the fixed-cipher comparison use the
same matrix in each protected verifier label sector. -/
theorem nativeSourceSavedPhaseBranches_density_eq {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceSavedPhaseBranches S κ L first next anchor axes decode pair z ψ
    T.density Finset.univ next anchor labels =
      nativeSourceSavedPhaseLabelDensity k S κ L first next anchor axes decode pair z labels ψ := by
  intro T
  ext label x y
  simp only [NativeSourceReservedBranches.density,nativeSourceSavedPhaseLabelDensity,Finsupp.finsetSum_apply,
    Matrix.sum_apply,nativeSourceLabelDyad]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [T,nativeSourceSavedPhaseBranches,nativeSourceSavedPhaseOutput]

end QSampVerif.HNTest.NativeLabel
