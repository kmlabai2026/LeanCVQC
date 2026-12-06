import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedRetiredDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCompleteRetire

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

private theorem sum_lower_cell {B L Y I : Type*} [Fintype L] [Fintype Y] [Fintype I]
    (c d : ℂ) (f : L → Y → I → Matrix B B ℂ) :
    c • ∑ l, d • ∑ y, ∑ i, f l y i = d • ∑ y, ∑ i, c • ∑ l, f l y i := by
  rw [← Finset.smul_sum,smul_comm c d,Finset.sum_comm,Finset.smul_sum]
  apply congrArg (d • ·)
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm,Finset.smul_sum]

/-- The exact original retired decoder contribution for one Fourier tape
is the same as averaging its original inactive and lower pad keys.
The physical dimension of all eleven Bell reads is explicit. -/
theorem originalNodeRetiredDecoderCell_weightedAverage {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → P.Ret node member → ℂ) (G : Matrix (Qubits n) (P.Ret node member) ℂ) :
    let A := originalDecoderActiveBasis v (P.Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
    let H (i : InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) i
    let H' (i : InactiveReports v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let a (y : Y) := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ y
    let σ (y : Y) := P.originalDecoderNativeActiveRow node member π decoded k (a y)
    let τ (y : Y) := traceExtracted ((σ y).submatrix L.symm L.symm)
    (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ l : Lower v,
      originalDecoderInactiveWeighted π cap F decoded d k φ (originalDecoderWithExternalReference G (U l)) =
      (Fintype.card (Fin 11 → Word v) : ℂ) • ∑ y : Y,
        ∑ i : InactiveReports v, ∑ l : SyndromeRetiredBank v, H' i l * τ y * (H' i l)ᴴ := by
  intro A L U H H' m path w test Y a σ τ
  let c := (Fintype.card (Lower v) : ℂ)⁻¹
  let b := (Fintype.card (Fin 11 → Word v) : ℂ)
  let W (l : Lower v) := (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ U l
  let M (l : Lower v) (i : InactiveReports v) :=
    discardedResourceResidual ((originalDecoderWithExternalReference G (U l)).submatrix id A.symm) i
  let X (l : Lower v) := originalDecoderInactiveWeighted π cap F decoded d k φ
    (originalDecoderWithExternalReference G (U l))
  have hM (l : Lower v) (i : InactiveReports v) : M l i = H i * W l :=
    originalDecoderActiveResidual_rightReference (U l) G i
  have hX (l : Lower v) : X l = b • ∑ y : Y, ∑ i : InactiveReports v, M l i * σ y * (M l i)ᴴ := by
    refine (originalDecoderInactiveWeighted_expand (R := P.Ext node member) π cap F decoded d k φ
      (originalDecoderWithExternalReference G (U l))).trans ?_
    apply congrArg (b • ·)
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro i _
    unfold σ M originalDecoderNativeActiveRow
    apply decoderActiveDensity_conjInstances
  change c • (∑ l, X l) = _
  calc
    _ = c • ∑ l, b • ∑ y : Y, ∑ i : InactiveReports v, (H i*W l) * σ y * (H i*W l)ᴴ := by
      simp only [hX,hM]
    _ = b • ∑ y : Y, ∑ i : InactiveReports v, c • ∑ l, (H i*W l) * σ y * (H i*W l)ᴴ :=
      sum_lower_cell c b _
    _ = _ := by
      apply congrArg (b • ·)
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro i _
      exact P.originalDecoderExternalLowerPad_average node member π (H i) (σ y)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
