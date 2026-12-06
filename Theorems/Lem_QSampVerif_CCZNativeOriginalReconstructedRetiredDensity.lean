import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedActiveDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalCleanLowerAverage

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Outside (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev PairBasis := RegisterBasis v 3 × P.Ext node member

/-- Apply a decoder reference operator on the external wires only. -/
noncomputable def originalDecoderWithExternalReference {v : ℕ} {R B : Type*} [Fintype R]
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (Ω : Matrix R R ℂ) :
    Matrix B (OriginalDecoderPadReference v R) ℂ :=
  G * ((1 : Matrix (Outside v) (Outside v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω))

private noncomputable def originalDecoderReconstructedResidualOn {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (I : Fintype (OriginalDecoderPadReference v R))
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : InactiveReports v) :
    Matrix B (RegisterBasis v 3 × R) ℂ :=
  let p := originalDecoderReconstructedOutsidePauli bad syn
  let A := originalDecoderActiveBasis v R
  letI := I
  let Q : Matrix B (OriginalDecoderPadReference v R) ℂ := G * originalDecoderRetainedPauli p
  discardedResourceResidual (Q.submatrix id A.symm) i

/-- The original ciphertext outer operator after absorbing the reconstructed
Pauli and fixing one retired inactive basis report. -/
noncomputable def originalDecoderReconstructedResidual {v : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : InactiveReports v) :
    Matrix B (RegisterBasis v 3 × R) ℂ :=
  originalDecoderReconstructedResidualOn inferInstance bad syn G i

/-- The physical residual is unchanged by the enumeration transported
from the original native decoder chart. -/
theorem originalDecoderReconstructedResidual_enumeration {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (I : Fintype (OriginalDecoderPadReference v R))
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : InactiveReports v) :
    let p := originalDecoderReconstructedOutsidePauli bad syn
    let A := originalDecoderActiveBasis v R
    originalDecoderReconstructedResidual bad syn G i =
      (letI := I
       let Q : Matrix B (OriginalDecoderPadReference v R) ℂ := G * originalDecoderRetainedPauli p
       discardedResourceResidual (Q.submatrix id A.symm) i) :=
  congrArg (fun I => originalDecoderReconstructedResidualOn I bad syn G i) (Subsingleton.elim _ _)

private theorem reconstructedResidual_withExternal {v : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v))) (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : InactiveReports v) :
    originalDecoderReconstructedResidual bad syn (originalDecoderWithExternalReference G Ω) i =
      originalDecoderReconstructedResidual bad syn G i * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω) := by
  let p := originalDecoderReconstructedOutsidePauli bad syn
  have hVT := originalDecoderRetainedPauli_commuteExternal p Ω
  dsimp only at hVT
  unfold originalDecoderReconstructedResidual originalDecoderReconstructedResidualOn originalDecoderWithExternalReference
  dsimp only
  rw [Matrix.mul_assoc,← hVT,← Matrix.mul_assoc]
  exact originalDecoderActiveResidual_rightReference Ω (G * originalDecoderRetainedPauli p) i

/-- The original Bell density weighted by its physical word dimension
and averaged over the retired inactive pad key. -/
noncomputable def originalDecoderInactiveWeighted {v n : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) : Matrix B B ℂ :=
  let Q (r : InactiveKeys v) := originalDecoderRetainedPad π
    ((originalDecoderFinalActivePadTape π decoded).symm (r,k)) (1 : Matrix R R ℂ)
  (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ r : InactiveKeys v,
    (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded
      (originalDecoderAbsolutePauliTape d) φ (G*Q r)

/-- Specialization of the original weighted Bell density to a
reconstructed physical fault. -/
noncomputable def originalDecoderReconstructedInactiveWeighted {v n : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix B (OriginalDecoderPadReference v R) ℂ) : Matrix B B ℂ :=
  originalDecoderInactiveWeighted π cap F decoded d k (originalDecoderReconstructedRows π bad syn η) G

/-- Each original guarded Bell row contributes its weighted active
density after averaging the original inactive pad key. -/
theorem originalDecoderInactiveWeighted_expand {v n : ℕ} {R : Type} {B : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let A := originalDecoderActiveBasis v R
    let T := originalDecoderReceiverFrame (R := R) decoded
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let ρ (y : Y) := amplitudeDensity (Tᴴ *ᵥ originalDecoderLiteralClearRow π cap F decoded
      (originalDecoderAbsolutePauliTape d) φ y)
    let σ (y : Y) := P * traceExtracted ((ρ y).submatrix A.symm A.symm) * Pᴴ
    let H (i : InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) i
    originalDecoderInactiveWeighted π cap F decoded d k φ G =
      (Fintype.card (Fin 11 → Word v) : ℂ) • ∑ y : Y, ∑ i : InactiveReports v, H i * σ y * (H i)ᴴ := by
  intro m path w test Y A T P ρ σ H
  unfold originalDecoderInactiveWeighted
  dsimp only
  rw [← Finset.smul_sum,smul_comm]
  exact congrArg ((Fintype.card (Fin 11 → Word v) : ℂ) • ·)
    (originalDecoderLiteralClearDensity_inactiveAverage π cap F decoded (originalDecoderAbsolutePauliTape d) k φ G)

private theorem originalDecoderReconstructedInactiveWeighted_factor {v n : ℕ} {R : Type} {B : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix B (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let σ := amplitudeDensity (originalDecoderLiveMagicColumn π k η)
    originalDecoderReconstructedInactiveWeighted π cap F decoded d bad syn k η G =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) • ∑ i : InactiveReports v,
          originalDecoderReconstructedResidual bad syn G i * σ * (originalDecoderReconstructedResidual bad syn G i)ᴴ
      else 0 := by
  exact originalDecoderReconstructedRows_lowWeight_retire π cap F decoded d bad syn k η G hWidth hLow

/-- At an effective-low original decoder history, averaging both old
packet banks leaves the original ideal parent and its exact external
reference. The fixed reconstructed ciphertext Pauli acts before
both retired ciphertext report projections. -/
theorem originalDecoderReconstructedRows_retiredLow {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : P.Ext node member → ℂ) (G : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))) :
    let L := P.originalDecoderActiveLowerBasis node member
    let B := P.originalDecoderLowerBasis node member
    let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
    let H (i : InactiveReports v) := originalDecoderReconstructedResidual bad syn G i
    let H' (i : InactiveReports v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ l : Lower v,
      originalDecoderReconstructedInactiveWeighted π cap F decoded d bad syn k η (originalDecoderWithExternalReference G (U l)) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          ∑ i : InactiveReports v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
            amplitudeDensity (H' i l *ᵥ originalDecoderLiveMagicColumn π k (fun r => η (B.symm (x,r))))
      else 0 := by
  intro L B U H H' raw pads e f o
  let W (l : Lower v) : Matrix (P.PairBasis node member) (P.PairBasis node member) ℂ :=
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ U l
  let K (l : Lower v) (i : InactiveReports v) := originalDecoderReconstructedResidual bad syn (originalDecoderWithExternalReference G (U l)) i
  have hK (l : Lower v) (i : InactiveReports v) : K l i = H i * W l :=
    reconstructedResidual_withExternal bad syn (U l) G i
  let σ := amplitudeDensity (originalDecoderLiveMagicColumn π k η)
  let g : ℂ := originalDecoderCleanWeight π o decoded raw
  have hRows (l : Lower v) :
      originalDecoderReconstructedInactiveWeighted π cap F decoded d bad syn k η (originalDecoderWithExternalReference G (U l)) =
        if bellPairHistoryPasses v 11 π e f then g • ∑ i : InactiveReports v, K l i * σ * (K l i)ᴴ else 0 :=
    originalDecoderReconstructedInactiveWeighted_factor (R := P.Ext node member)
      π cap F decoded d bad syn k η (originalDecoderWithExternalReference G (U l)) hWidth hLow
  by_cases h : bellPairHistoryPasses v 11 π e f
  · simp only [hRows,if_pos h,hK]
    let c := (Fintype.card (Lower v) : ℂ)⁻¹
    rw [← Finset.smul_sum,smul_comm c g]
    apply congrArg (g • ·)
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact P.originalDecoderLiveMagicColumn_lowerAverage node member π k η (H i)
  · simp only [hRows,if_neg h,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
