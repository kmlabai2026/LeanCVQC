import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedRefinementBudget
import Theorems.Lem_QSampVerif_CCZNativeOriginalCleanLowerAverage
import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedRetiredDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalFixedUseRetirement

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v

/-- Averaging the original carried lower pads separates the complete
squared clear coefficient from the true lower ciphertext reference.
The remaining coherent state is carried on the actual outside wires. -/
theorem originalDecoderExternalLowerAmplitude_average
    (π : Equiv.Perm (Positions v)) (f : SyndromeRetiredBank v → ℂ) (η : P.Rest node member → ℂ) :
    let E := P.originalDecoderLowerBasis node member
    let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.Ext node member) := f (E a).1 * η (E a).2
    (Fintype.card (Lower v) : ℂ)⁻¹ •
      ∑ l : Lower v, U l * amplitudeDensity ξ * (U l)ᴴ =
      ((nativePlainMass f : ℝ) : ℂ) • (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix E E := by
  intro E U ξ
  let ρ := amplitudeDensity ξ
  have h := packetBankPadMatrix_indexed_average_on π E (originalUseRetiredKeyEquiv v) ρ
  dsimp only at h
  have hρ : ρ.submatrix E.symm E.symm = amplitudeDensity (fun a : SyndromeRetiredBank v × P.Rest node member =>
      f a.1 * η a.2) := by
    ext x y
    simp only [ρ,ξ,amplitudeDensity,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,Equiv.apply_symm_apply]
  rw [hρ,traceExtracted_tensorAmplitude] at h
  refine h.trans ?_
  ext x y
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem retainedLiveReference_external {A B R : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (ρ : Matrix R R ℂ) :
    (liveReference B ρ).submatrix (e.prodCongr (Equiv.refl R)) (e.prodCongr (Equiv.refl R)) =
      liveReference A ρ := by
  ext x y
  simp only [liveReference,Fintype.card_congr e,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Matrix.smul_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_eq_iff_eq]

private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Fresh (v : ℕ) := RegisterBasis v 11

private theorem retainedReport_liveReference {v : ℕ} {R : Type*}
    (ρ : Matrix R R ℂ) :
    let E := originalDecoderRetainedReportEquiv v R
    (liveReference (Bank v) ρ).submatrix E E = liveReference (Old v) (liveReference (Fresh v) ρ) := by
  intro E
  let e : Old v × Fresh v ≃ Bank v := (Equiv.sumArrowEquivProdArrow _ _ _).symm
  let A := (Equiv.prodAssoc (Old v) (Fresh v) R).symm
  have h := retainedLiveReference_external e ρ
  change (liveReference (Bank v) ρ).submatrix (A.trans (e.prodCongr (Equiv.refl R)))
    (A.trans (e.prodCongr (Equiv.refl R))) = _
  rw [← show ((liveReference (Bank v) ρ).submatrix (e.prodCongr (Equiv.refl R))
    (e.prodCongr (Equiv.refl R))).submatrix A A =
    (liveReference (Bank v) ρ).submatrix (A.trans (e.prodCongr (Equiv.refl R)))
      (A.trans (e.prodCongr (Equiv.refl R))) from rfl,h]
  ext x y
  simp only [liveReference,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,A,Equiv.prodAssoc_symm_apply,Prod.mk.injEq,smul_eq_mul]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2.1 = y.2.1 <;>
    simp only [h₁,h₂,true_and,false_and,if_true,if_false,mul_one,mul_zero,zero_mul]
  ring

private theorem decoderLiveReference_conjugateExternal {A R : Type*} [Fintype A] [DecidableEq A]
    [Fintype R] [DecidableEq R] (U ρ : Matrix R R ℂ) :
    let V := (1 : Matrix A A ℂ) ⊗ₖ U
    V * liveReference A ρ * Vᴴ = liveReference A (U*ρ*Uᴴ) := by
  intro V
  unfold V liveReference
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem decoderNestedRef_refMass {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B] (U ρ : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    refMass (liveReference (Old v) (liveReference (Fresh v) ρ)) (originalDecoderWithExternalReference G U) =
      refMass (liveReference (Old v) (liveReference (Fresh v) (U*ρ*Uᴴ))) G := by
  let V := (1 : Matrix (Fresh v) (Fresh v) ℂ) ⊗ₖ U
  let W := (1 : Matrix (Old v) (Old v) ℂ) ⊗ₖ V
  have hW : W * liveReference (Old v) (liveReference (Fresh v) ρ) * Wᴴ =
      liveReference (Old v) (liveReference (Fresh v) (U*ρ*Uᴴ)) :=
    (decoderLiveReference_conjugateExternal V (liveReference (Fresh v) ρ)).trans
      (congrArg (liveReference (Old v)) (decoderLiveReference_conjugateExternal U ρ))
  change refMass _ (G*W) = _
  unfold refMass
  rw [← hW,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem decoderNestedRef_sum {v : ℕ} {R B I : Type*}
    [DecidableEq R] [Fintype R] [Fintype B] [Fintype I] (r : ℝ)
    (ρ : I → Matrix R R ℂ) (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    r * (∑ i, refMass (liveReference (Old v) (liveReference (Fresh v) (ρ i))) G) =
      refMass (liveReference (Old v) (liveReference (Fresh v) ((r : ℂ) • ∑ i, ρ i))) G := by
  rw [← refMass_sum,← refMass_realScale]
  apply congrArg (fun X => refMass X G)
  ext x y
  simp only [liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Reference mass on the decoder's paired physical packet coordinates. -/
noncomputable def originalDecoderReferenceMass {v : ℕ} {R B : Type*}
    [Fintype R] [Fintype B]
    (ρ : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) : ℝ :=
  refMass ρ G

/-- The uniform original lower key and the uniform retained Bell keys
charge the same original joint reference as the full adaptive tail.
The squared continuous clear lower factors enter only as one scalar. -/
theorem originalDecoderLowerRetained_referenceMass {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (f : SyndromeRetiredBank v → ℂ) (η : P.Rest node member → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v (P.Ext node member)) ℂ) :
    let E := originalDecoderRetainedReportEquiv v (P.Ext node member)
    let L := P.originalDecoderLowerBasis node member
    let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.Ext node member) := f (L a).1 * η (L a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    (Fintype.card (Lower v) : ℝ)⁻¹ *
      ∑ l : Lower v, originalDecoderReferenceMass ((liveReference (Bank v) (amplitudeDensity ξ)).submatrix E E)
        (originalDecoderWithExternalReference G (U l)) =
      nativePlainMass f * originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω)) G := by
  intro E L U ξ Ω
  let c := (Fintype.card (Lower v) : ℝ)⁻¹
  let ρ := amplitudeDensity ξ
  have hRef : (liveReference (Bank v) ρ).submatrix E E = liveReference (Old v) (liveReference (Fresh v) ρ) :=
    retainedReport_liveReference ρ
  have hLower : (c : ℂ) • (∑ l : Lower v, U l * ρ * (U l)ᴴ) = ((nativePlainMass f : ℝ) : ℂ) • Ω := by
    simpa only [c,Complex.ofReal_inv,Complex.ofReal_natCast] using
      P.originalDecoderExternalLowerAmplitude_average node member π f η
  change c * (∑ l : Lower v, originalDecoderReferenceMass ((liveReference (Bank v) ρ).submatrix E E)
    (originalDecoderWithExternalReference G (U l))) = _
  rw [hRef]
  have hPoint (l : Lower v) : originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) ρ))
      (originalDecoderWithExternalReference G (U l)) =
      originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) (U l * ρ * (U l)ᴴ))) G :=
    decoderNestedRef_refMass (R := P.Ext node member) (U l) ρ G
  rw [show (∑ l : Lower v, originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) ρ))
      (originalDecoderWithExternalReference G (U l))) =
      ∑ l : Lower v, originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) (U l * ρ * (U l)ᴴ))) G
    from Finset.sum_congr rfl (fun l _ => hPoint l)]
  unfold originalDecoderReferenceMass
  rw [decoderNestedRef_sum]
  rw [hLower]
  simp only [← refMass_realScale,liveReference,Matrix.kronecker_smul]

private abbrev UseTape (v : ℕ) := ∀ k : Fin (14*10),
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The accepted original decoder trace for a prescribed retained key. -/
noncomputable def originalDecoderRetainedTrace {v n : ℕ} {R : Type} {B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (o : OriginalDecoderOutsidePads v) : ℝ :=
  let W := G * originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
  (originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape d)
    φ W).trace.re

private theorem originalDecoderLowerRetained_sum_le {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (f : SyndromeRetiredBank v → ℂ) (η : P.Rest node member → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v (P.Ext node member)) ℂ)
    (r : Lower v → OriginalDecoderOutsidePads v → ℝ) (test : Prop) [Decidable test]
    (hPoint : ∀ l : Lower v,
      let E := originalDecoderRetainedReportEquiv v (P.Ext node member)
      let L := P.originalDecoderLowerBasis node member
      let U := P.originalDecoderExternalLowerPad node member π l
      let ξ (a : P.Ext node member) := f (L a).1 * η (L a).2
      let C := (liveReference (Bank v) (amplitudeDensity ξ)).submatrix E E
      (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ * (∑ o, r l o) ≤
        if test then originalDecoderReferenceMass C (originalDecoderWithExternalReference G U) else 0) :
    let L := P.originalDecoderLowerBasis node member
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    (Fintype.card (Lower v) : ℝ)⁻¹ *
      ∑ l : Lower v, (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
        ∑ o : OriginalDecoderOutsidePads v, r l o ≤
      if test then nativePlainMass f * originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω)) G
      else 0 := by
  intro L Ω
  let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
  let ξ (a : P.Ext node member) := f (L a).1 * η (L a).2
  let E := originalDecoderRetainedReportEquiv v (P.Ext node member)
  let C := (liveReference (Bank v) (amplitudeDensity ξ)).submatrix E E
  let c := (Fintype.card (Lower v) : ℝ)⁻¹
  let a := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  change c * (∑ l : Lower v, a * ∑ o, r l o) ≤ if test then _ else 0
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  by_cases h : test
  · rw [if_pos h]
    have hSum : (∑ l : Lower v, a * ∑ o, r l o) ≤
        ∑ l : Lower v, originalDecoderReferenceMass C (originalDecoderWithExternalReference G (U l)) :=
      Finset.sum_le_sum fun l _ => by simpa only [if_pos h] using hPoint l
    have he := P.originalDecoderLowerRetained_referenceMass node member π f η G
    exact (mul_le_mul_of_nonneg_left hSum hc).trans_eq he
  · rw [if_neg h,← mul_zero c]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [← Finset.sum_const_zero]
    exact Finset.sum_le_sum fun l _ => by simpa only [if_neg h] using hPoint l

/-- Both independent original key averages at a reconstructed Bell cut
give a trap-filtered charge to the precisely normalized surviving
ciphertext reference, including every arbitrary coherent outside wire. -/
theorem originalDecoderLowerRetained_uniformBound {n : ℕ} {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (q : UseTape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (f : SyndromeRetiredBank v → ℂ)
    (η : P.Rest node member → ℂ) (G : Matrix B (OriginalDecoderPadReference v (P.Ext node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let L := P.originalDecoderLowerBasis node member
    let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.Ext node member) := f (L a).1 * η (L a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    let r (l : Lower v) (o : OriginalDecoderOutsidePads v) :=
      originalDecoderRetainedTrace π cap F decoded d (originalDecoderReconstructedRows π bad syn ξ)
        (originalDecoderWithExternalReference G (U l)) o
    (Fintype.card (Lower v) : ℝ)⁻¹ *
      ∑ l : Lower v, (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
        ∑ o : OriginalDecoderOutsidePads v, r l o ≤
      if (oneBadReadSupport v split bad q syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))
          (.inr j)).map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
      then nativePlainMass f * originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω)) G
      else 0 := by
  intro L U ξ Ω r
  apply P.originalDecoderLowerRetained_sum_le node member π f η G r
  intro l
  exact originalDecoderReconstructed_uniformBound (R := P.Ext node member) π cap F decoded d split bad q syn ξ
    (originalDecoderWithExternalReference G (U l)) hWidth j

/-- The original lower and retained Bell key averages charge one joint
ciphertext reference across every compatible decoded Bell label. -/
theorem originalDecoderLowerRetained_allLabels_uniformBound {n : ℕ} {B : Type*} [Fintype B]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (d : OriginalDecoderPauliTape v)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (q : UseTape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (f : SyndromeRetiredBank v → ℂ)
    (η : P.Rest node member → ℂ) (G : Matrix B (OriginalDecoderPadReference v (P.Ext node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let L := P.originalDecoderLowerBasis node member
    let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
    let ξ (a : P.Ext node member) := f (L a).1 * η (L a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η)).submatrix L L
    let r (l : Lower v) (o : OriginalDecoderOutsidePads v) :=
      ∑ decoded : Fin 11 → BellLabel, originalDecoderRetainedTrace π cap F decoded d (originalDecoderReconstructedRows π bad syn ξ)
        (originalDecoderWithExternalReference G (U l)) o
    (Fintype.card (Lower v) : ℝ)⁻¹ *
      ∑ l : Lower v, (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
        ∑ o : OriginalDecoderOutsidePads v, r l o ≤
      if (oneBadReadSupport v split bad q syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))
          (.inr j)).map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
      then nativePlainMass f * originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω)) G
      else 0 := by
  intro L U ξ Ω r
  apply P.originalDecoderLowerRetained_sum_le node member π f η G r
  intro l
  exact originalDecoderReconstructed_allLabels_uniformBound (R := P.Ext node member) π cap F d split bad q syn ξ
    (originalDecoderWithExternalReference G (U l)) hWidth j

private theorem liveReference_placedExternal_conjugate {A R S : Type*}
    [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (L : S ≃ A × R) (X ρ : Matrix R R ℂ) :
    let V := ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix L L
    V * (liveReference A ρ).submatrix L L * Vᴴ = (liveReference A (X*ρ*Xᴴ)).submatrix L L := by
  intro V
  rw [Matrix.conjTranspose_submatrix]
  calc
    _ = (((1 : Matrix A A ℂ) ⊗ₖ X) * liveReference A ρ * ((1 : Matrix A A ℂ) ⊗ₖ X)ᴴ).submatrix L L := by
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    _ = _ := congrArg (fun M : Matrix (A × R) (A × R) ℂ => M.submatrix L L)
      (decoderLiveReference_conjugateExternal X ρ)

/-- The coherent remainder may be projected onto the one completed
original native use reply already fixed in the outer ciphertext map.
This inserts exactly the raw basis register in the node reference. -/
theorem originalDecoderLowerRetained_fixedReference {B : Type*} [Fintype B]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v)
    (η : P.OriginalNodePassiveSpectators node member → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v (P.Ext node member)) ℂ)
    (hG : originalDecoderWithExternalReference G
      (P.originalNodeDecoderFixedUseRecord node member split tr raw) = G) :
    let L := P.originalDecoderLowerBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let ξ : P.Rest node member → ℂ := fun a => η (D a).2
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = raw ∧ b = raw then 1 else 0)
    let Ω₀ := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    let Ω₁ := (liveReference (SyndromeRetiredBank v) ((δ ⊗ₖ amplitudeDensity η).submatrix D D)).submatrix L L
    originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω₀)) G =
      originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω₁)) G := by
  intro L D ξ δ Ω₀ Ω₁
  let V := P.originalNodeDecoderFixedUseRecord node member split tr raw
  let U := P.originalNodeRetiredFixedUseRecord node member split tr raw
  have hRet : U * amplitudeDensity ξ * Uᴴ = (δ ⊗ₖ amplitudeDensity η).submatrix D D := by
    have hKet (a : P.Rest node member) : (U *ᵥ ξ) a = if (D a).1 = raw then ξ a else 0 := by
      change (Matrix.diagonal (fun z : P.Rest node member => if (D z).1 = raw then (1 : ℂ) else 0) *ᵥ ξ) a = _
      rw [Matrix.mulVec_diagonal]
      split <;> simp
    rw [← syndromeDecoderDensity_mulVec]
    ext a b
    simp only [amplitudeDensity,Matrix.vecMulVec_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Pi.star_apply,
      δ,Matrix.of_apply,hKet,ξ]
    by_cases ha : (D a).1 = raw <;> by_cases hb : (D b).1 = raw <;>
      simp [ha,hb]
  have hV : V * Ω₀ * Vᴴ = Ω₁ := by
    have he := P.originalNodeDecoderFixedUseRecord_lower node member split tr raw
    dsimp only at he
    rw [show V = ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ U).submatrix L L from he]
    exact (liveReference_placedExternal_conjugate L U (amplitudeDensity ξ)).trans
      (congrArg (fun M => (liveReference (SyndromeRetiredBank v) M).submatrix L L) hRet)
  have h := decoderNestedRef_refMass (R := P.Ext node member) V Ω₀ G
  change originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω₀))
      (originalDecoderWithExternalReference G V) =
    originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) (V * Ω₀ * Vᴴ))) G at h
  rw [show originalDecoderWithExternalReference G V = G from hG,hV] at h
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
