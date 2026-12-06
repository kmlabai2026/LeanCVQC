import Theorems.Lem_QSampVerif_CCZNativeOriginalTailWeightedCell
import Theorems.Lem_QSampVerif_CCZNativeOriginalCleanParentFiber
import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedUseRecord

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The physical original decoder cell of a locally low one-bad history
retains the exact clean padded parent, with all passive coordinates
carried unchanged. The actual raw use report remains fixed in the
outer ciphertext operator, including after absorbing the decoder Pauli. -/
theorem originalNodeRetiredDecoderCell_clean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Fin 14 → UseBankReports v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (c : (Fin 14 → RegisterBasis v 6) → ℂ) (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hG : G * ((1 : Matrix (Old v) (Old v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ
      P.originalNodeDecoderFixedUseRecord node member split tr records)) = G)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))) :
    let A := originalDecoderActiveBasis v (P.Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let H (i : Inactive v) := discardedResourceResidual (G.submatrix id A.symm) i
    let H' (i : Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
    let D (i : Inactive v) := originalDecoderReconstructedResidual bad syn G i
    let D' (i : Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((D i).submatrix id L.symm) l
    let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr records (D' i l)
    let ξ (r : P.Ext node member) := c (P.originalUseDecoderLowerBank node member r) *
      η (P.originalNodeDecoderPassiveSpectators node member split tr r)
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let a (y : Y) := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d)
      (originalDecoderReconstructedRows π bad syn ξ) y
    let σ (y : Y) := P.originalDecoderNativeActiveRow node member π decoded k (a y)
    let τ (y : Y) := traceExtracted ((σ y).submatrix L.symm L.symm)
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (Fin 11 → Word v) : ℂ) • ∑ y : Y, ∑ i : Inactive v,
      ∑ l : SyndromeRetiredBank v, H' i l * τ y * (H' i l)ᴴ =
    if bellPairHistoryPasses v 11 π e f then
      (↑(originalDecoderCleanWeight π old decoded raw) : ℂ) •
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
          amplitudeDensity (c (fun i j => x (i,j)) • (K i l *ᵥ originalDecoderLiveMagicColumn π k η))
    else 0 := by
  intro A L H H' D D' K ξ m path w test Y a σ τ raw pads e f old
  let φ := originalDecoderReconstructedRows π bad syn ξ
  have hWeighted := P.originalNodeRetiredDecoderCell_weightedAverage node member π cap F decoded d k φ G
  dsimp only at hWeighted
  have hClean := P.originalDecoderReconstructedRows_retiredLow node member π cap F decoded d bad syn k ξ G hWidth hLow
  dsimp only [originalDecoderReconstructedInactiveWeighted] at hClean
  refine hWeighted.symm.trans (hClean.trans ?_)
  by_cases hTest : bellPairHistoryPasses v 11 π e f
  · rw [if_pos hTest,if_pos hTest]
    apply congrArg ((↑(originalDecoderCleanWeight π old decoded raw) : ℂ) • ·)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg amplitudeDensity
    let T := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let M : Matrix (Qubits n) (P.Ret node member) ℂ := G*T
    let H₀ := discardedResourceResidual (M.submatrix id A.symm) i
    let D₀ := discardedResourceResidual (H₀.submatrix id L.symm) l
    let V := (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr records
    have hD₀ : D₀ * V = D₀ :=
      P.originalNodeReconstructedRetiredOuter_fixedUseRecord node member split tr records bad syn G hG i l
    have hD : D i = H₀ := originalDecoderReconstructedResidual_enumeration
      (P.originalDecoderRetainedBasis_fintype node member) bad syn G i
    let lower (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Ext node member) ℂ) :=
      discardedResourceResidual (H.submatrix id L.symm) l
    have hD' : D' i l = D₀ := by
      change lower (D i) = lower H₀
      exact congrArg lower hD
    have hFrame : (D' i l) * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
        P.originalNodeRetiredFixedUseRecord node member split tr records) = D' i l :=
      (congrArg (fun H : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ => H*V) hD').trans
        (hD₀.trans hD'.symm)
    have hu := P.originalNodeRetiredParentOperator_cleanColumn node member split tr records (D' i l)
      hFrame π k x c η
    dsimp only at hu
    exact hu
  · rw [if_neg hTest,if_neg hTest]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
