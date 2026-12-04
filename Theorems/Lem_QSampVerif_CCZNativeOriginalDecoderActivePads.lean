import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderFinalKeys
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderMagicRows
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedAverage
import Theorems.Lem_QSampVerif_ProtocolTargetRetiredPadBank

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection CCZGlobalPreparationLayout Distillation
open scoped Classical Matrix Kronecker

private noncomputable def originalDecoderWorkingSlots : OriginalDecoderRetainedPacket ≃ Fin 42 :=
  (Equiv.sumComm _ _).trans (selectedBankSplit originalDecoderDataSlots)

/-- The exact original terminal slots of the first magic triple. A
data slot consumed by a Bell read is replaced by its original receiver. -/
noncomputable def originalDecoderActiveSlot : Fin 3 ↪ OriginalDecoderRetainedPacket :=
  firstCandidateAddress.trans originalDecoderWorkingSlots.symm.toEmbedding

abbrev OriginalDecoderInactiveSlot :=
  {j : OriginalDecoderRetainedPacket // j ∉ Set.range originalDecoderActiveSlot}

private noncomputable def originalDecoderRetainedSlots :
    OriginalDecoderInactiveSlot ⊕ Fin 3 ≃ OriginalDecoderRetainedPacket :=
  (Equiv.sumComm _ _).trans
    (((Equiv.ofInjective originalDecoderActiveSlot originalDecoderActiveSlot.injective).sumCongr
      (Equiv.refl _)).trans (Equiv.sumCompl (Set.range originalDecoderActiveSlot)))

private theorem originalDecoderRetainedSlots_active (j : Fin 3) :
    originalDecoderRetainedSlots (.inr j) = originalDecoderActiveSlot j := rfl

private noncomputable def originalDecoderSplitSlots (A : Type*) :
    (OriginalDecoderRetainedPacket → A) ≃ (OriginalDecoderInactiveSlot → A) × (Fin 3 → A) :=
  (Equiv.arrowCongr originalDecoderRetainedSlots.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- The exact independent retired pad variables and the original live
pad on the first selected magic triple. -/
noncomputable def originalDecoderActivePadTape (v : ℕ) :
    OriginalDecoderOutsidePads v ≃ (OriginalDecoderInactiveSlot → Pad (Positions v)) × RegisterKeys v 3 :=
  (originalDecoderRetainedKeyEquiv v).trans (originalDecoderSplitSlots (Pad (Positions v)))

/-- Rechart the actual retained decoder bank with the three first
magic packets kept as the live subsystem. -/
noncomputable def originalDecoderActiveBasis (v : ℕ) (Ref : Type*) :
    OriginalDecoderPadReference v Ref ≃ (OriginalDecoderInactiveSlot → Report v) × (RegisterBasis v 3 × Ref) :=
  (originalDecoderRetainedReportEquiv v Ref).trans
    (((originalDecoderSplitSlots (Report v)).prodCongr (Equiv.refl Ref)).trans (Equiv.prodAssoc _ _ _))

private noncomputable def originalDecoderFinalSlotKeyEquiv {v : ℕ}
    (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel) :
    (OriginalDecoderRetainedPacket → Pad (Positions v)) ≃ (OriginalDecoderRetainedPacket → Pad (Positions v)) :=
  Equiv.piCongrRight fun j => match j with
    | .inl _ => Equiv.refl _
    | .inr i => absorbLogicalFrameEquiv π (b i).1 (b i).2

/-- Reindex the original retained keys into their final decoded book,
using an independent frame translation at each original receiver. -/
noncomputable def originalDecoderFinalActivePadTape {v : ℕ}
    (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel) :
    OriginalDecoderOutsidePads v ≃ (OriginalDecoderInactiveSlot → Pad (Positions v)) × RegisterKeys v 3 :=
  (originalDecoderRetainedKeyEquiv v).trans
    ((originalDecoderFinalSlotKeyEquiv π b).trans (originalDecoderSplitSlots _))

theorem originalDecoderFinalActivePadTape_key {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    (originalDecoderFinalActivePadTape π b o).2 = originalDecoderFinalKeys π o b ∘ firstCandidateAddress := by
  let e := originalDecoderWorkingSlots
  let k := originalDecoderFinalSlotKeyEquiv π b (originalDecoderRetainedKeyEquiv v o)
  have h (j : Fin 42) : k (e.symm j) = originalDecoderFinalKeys π o b j := by
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl t =>
      exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
    | inr t =>
      change absorbLogicalFrame π (o.2 t) (b t).1 (b t).2 =
        originalDecoderFinalKeys π o b (decoderHData t)
      exact (selectedRegister_symm_used originalDecoderDataSlots
        (fun j => absorbLogicalFrame π (o.2 j) (b j).1 (b j).2) o.1 t).symm
  exact funext (fun j => h (firstCandidateAddress j))

theorem originalDecoderActiveBasis_report {v : ℕ} {Ref : Type*} (x : OriginalDecoderPadReference v Ref) :
    (originalDecoderActiveBasis v Ref x).2.1 = originalDecoderWorkingOutput x ∘ firstCandidateAddress := by
  let e := originalDecoderWorkingSlots
  let k := (originalDecoderRetainedReportEquiv v Ref x).1
  have h (j : Fin 42) : k (e.symm j) = originalDecoderWorkingOutput x j := by
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl t => exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
    | inr t => exact (selectedRegister_symm_used originalDecoderDataSlots _ _ t).symm
  exact funext (fun j => h (firstCandidateAddress j))

/-- The original physical retained keys act separately on the carried
inactive bank and the live magic triple, with its external operator
preserved exactly. -/
theorem originalDecoderRetainedPad_activeBasis {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ) :
    let E := originalDecoderActiveBasis v Ref
    let q := originalDecoderActivePadTape v o
    (originalDecoderRetainedPad π o T).submatrix E.symm E.symm =
      packetBankPadMatrix π q.1 ⊗ₖ (packetBankPadMatrix π q.2 ⊗ₖ T) := by
  intro E q
  let F := originalDecoderRetainedReportEquiv v Ref
  let k := originalDecoderRetainedKeyEquiv v o
  let L := originalDecoderRetainedSlots
  rw [originalDecoderRetainedPad_packetBank]
  rw [Matrix.submatrix_submatrix]
  have hK : k ∘ L = Sum.elim q.1 q.2 := by
    funext t
    cases t <;> rfl
  have hBank := packetBankPadMatrix_relabel L π k
  rw [hK] at hBank
  have hSum := packetBankPadMatrix_sum π q.1 q.2
  dsimp only at hSum
  ext x y
  have h : F ∘ E.symm = fun x =>
      (((Equiv.sumArrowEquivProdArrow OriginalDecoderInactiveSlot (Fin 3) (Report v)).symm (x.1,x.2.1)) ∘ L.symm,x.2.2) := by
    funext z
    change F (F.symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]
  let s := (Equiv.sumArrowEquivProdArrow OriginalDecoderInactiveSlot (Fin 3) (Report v)).symm
  have he := congrArg (fun M => M (s (x.1,x.2.1)) (s (y.1,y.2.1))) hBank
  have hs := congrArg (fun M => M (x.1,x.2.1) (y.1,y.2.1)) hSum
  change packetBankPadMatrix π k (s (x.1,x.2.1) ∘ L.symm) (s (y.1,y.2.1) ∘ L.symm) =
    packetBankPadMatrix π (Sum.elim q.1 q.2) (s (x.1,x.2.1)) (s (y.1,y.2.1)) at he
  change packetBankPadMatrix π k (s (x.1,x.2.1) ∘ L.symm) (s (y.1,y.2.1) ∘ L.symm) * T x.2.2 y.2.2 =
    packetBankPadMatrix π q.1 x.1 y.1 * (packetBankPadMatrix π q.2 x.2.1 y.2.1 * T x.2.2 y.2.2)
  rw [he]
  rw [show packetBankPadMatrix π (Sum.elim q.1 q.2) (s (x.1,x.2.1)) (s (y.1,y.2.1)) =
    packetBankPadMatrix π q.1 x.1 y.1 * packetBankPadMatrix π q.2 x.2.1 y.2.1 from hs,mul_assoc]

/-- Delete only the independent original inactive keys. The active
triple keeps exactly its original fixed pad, and the entire joint
active/external marginal is preserved through the discarded-bank twirl. -/
theorem originalDecoderInactivePads_average {v : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v 3)
    (ρ : Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ) :
    let E := originalDecoderActiveBasis v Ref
    let M := OriginalDecoderInactiveSlot → Pad (Positions v)
    let B := OriginalDecoderInactiveSlot → Report v
    let U (r : M) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,p)) (1 : Matrix Ref Ref ℂ)
    let S := (1 : Matrix B B ℂ) ⊗ₖ (packetBankPadMatrix π p ⊗ₖ (1 : Matrix Ref Ref ℂ))
    let trace := traceExtracted (ρ.submatrix E.symm E.symm)
    (Fintype.card M : ℂ)⁻¹ • (∑ r : M, U r * ρ * (U r)ᴴ) =
      (S * liveReference B trace * Sᴴ).submatrix E E := by
  intro E M B U S trace
  let A := RegisterBasis v 3 × Ref
  let R := (packetBankPadMatrix π p ⊗ₖ (1 : Matrix Ref Ref ℂ))
  let D (r : M) : Matrix (B × A) (B × A) ℂ := packetBankPadMatrix π r ⊗ₖ R
  let P (r : M) : Matrix (B × A) (B × A) ℂ := packetBankPadMatrix π r ⊗ₖ (1 : Matrix A A ℂ)
  let ρ' := ρ.submatrix E.symm E.symm
  have hU (r : M) : U r = (D r).submatrix E E := by
    have h := originalDecoderRetainedPad_activeBasis π ((originalDecoderActivePadTape v).symm (r,p)) (1 : Matrix Ref Ref ℂ)
    dsimp only at h
    rw [Equiv.apply_symm_apply] at h
    ext a b
    have he := congrArg (fun M => M (E a) (E b)) h
    change U r (E.symm (E a)) (E.symm (E b)) = (D r) (E a) (E b) at he
    simpa only [Equiv.symm_apply_apply,Matrix.submatrix_apply] using he
  simp only [hU]
  have hReindex := padConjugationAverage_reindex E (Equiv.refl M) D ρ
  dsimp only at hReindex
  refine hReindex.trans ?_
  apply congrArg (fun F : Matrix (B × A) (B × A) ℂ => F.submatrix E E)
  have hPoint (r : M) : D r = S * P r := by
    change _ = ((1 : Matrix B B ℂ) ⊗ₖ R) * (packetBankPadMatrix π r ⊗ₖ (1 : Matrix A A ℂ))
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  simp only [hPoint,Matrix.conjTranspose_mul]
  have hAverage : (Fintype.card M : ℂ)⁻¹ • ∑ r : M, P r * ρ' * (P r)ᴴ = liveReference B trace :=
    packetBankPadMatrix_indexed_average π ρ'
  conv_rhs => rw [← hAverage]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rfl

end QSampVerif.TriorthogonalCCZ
