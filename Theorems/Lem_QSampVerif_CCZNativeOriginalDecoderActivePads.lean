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

/-- The terminal output chart in the original forty-two decoded
data coordinates and the same unchanged external reference. -/
noncomputable def originalDecoderWorkingOutputEquiv (v : ℕ) (Ref : Type*) :
    OriginalDecoderPadReference v Ref ≃ RegisterBasis v 42 × Ref :=
  (originalDecoderRetainedReportEquiv v Ref).trans
    ((Equiv.arrowCongr originalDecoderWorkingSlots (Equiv.refl (Report v))).prodCongr (Equiv.refl Ref))

theorem originalDecoderWorkingOutputEquiv_apply {v : ℕ} {Ref : Type*} (x : OriginalDecoderPadReference v Ref) :
    originalDecoderWorkingOutputEquiv v Ref x = (originalDecoderWorkingOutput x,x.2.2) := by
  refine Prod.ext ?_ ?_
  · funext j
    obtain ⟨j,rfl⟩ := originalDecoderWorkingSlots.surjective j
    change (originalDecoderRetainedReportEquiv v Ref x).1
      (originalDecoderWorkingSlots.symm (originalDecoderWorkingSlots j)) = _
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl t => exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
    | inr t => exact (selectedRegister_symm_used originalDecoderDataSlots _ _ t).symm
  · rfl

/-- Transfer the decoded logical byproducts to their original
receiver pads before splitting the final active triple. -/
noncomputable def originalDecoderFinalOutsidePads {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) : OriginalDecoderOutsidePads v :=
  (o.1,fun j => absorbLogicalFrame π (o.2 j) (b j).1 (b j).2)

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

/-- The original retained-row chart keeps an external operator in
the reference while separating the three live magic packets. -/
theorem originalDecoderActiveBasis_externalReference {R : Type*} [DecidableEq R]
    (v : ℕ) (Ω : Matrix R R ℂ) :
    let E := originalDecoderActiveBasis v R
    let U : Matrix (OriginalDecoderPadReference v R) _ ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    U.submatrix E.symm E.symm =
      (1 : Matrix (OriginalDecoderInactiveSlot → Report v) _ ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω) := by
  intro E U
  let B := (Equiv.sumArrowEquivProdArrow OriginalDecoderOutsideData (Fin 11) (Report v)).symm.trans
    (originalDecoderSplitSlots (Report v))
  have hE (x : (OriginalDecoderInactiveSlot → Report v) × RegisterBasis v 3 × R) :
      E.symm x = ((B.symm (x.1,x.2.1)).1,(B.symm (x.1,x.2.1)).2,x.2.2) := rfl
  ext x y
  simp only [U,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hE,Matrix.one_apply]
  let a := B.symm (x.1,x.2.1)
  let b := B.symm (y.1,y.2.1)
  have h : (a.1 = b.1 ∧ a.2 = b.2) ↔ x.1 = y.1 ∧ x.2.1 = y.2.1 :=
    Prod.ext_iff.symm.trans (B.symm.injective.eq_iff.trans Prod.ext_iff)
  change (if a.1 = b.1 then 1 else 0) * ((if a.2 = b.2 then 1 else 0) * Ω x.2.2 y.2.2) =
    (if x.1 = y.1 then 1 else 0) * ((if x.2.1 = y.2.1 then 1 else 0) * Ω x.2.2 y.2.2)
  by_cases hxy : x.1 = y.1 ∧ x.2.1 = y.2.1
  · obtain ⟨h₁,h₂⟩ := h.mpr hxy
    simp only [hxy.1,hxy.2,h₁,h₂,if_true,one_mul]
  · have hab := fun z : a.1 = b.1 ∧ a.2 = b.2 => hxy (h.mp z)
    have h₁ : (if a.1 = b.1 then 1 else 0) * ((if a.2 = b.2 then 1 else 0) * Ω x.2.2 y.2.2) = 0 := by
      by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;> simp_all
    have h₂ : (if x.1 = y.1 then 1 else 0) * ((if x.2.1 = y.2.1 then 1 else 0) * Ω x.2.2 y.2.2) = 0 := by
      by_cases hx : x.1 = y.1 <;> by_cases hy : x.2.1 = y.2.1 <;> simp_all
    exact h₁.trans h₂.symm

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

theorem originalDecoderActivePadTape_final {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    originalDecoderActivePadTape v (originalDecoderFinalOutsidePads π o b) =
      originalDecoderFinalActivePadTape π b o := by
  have h : originalDecoderRetainedKeyEquiv v (originalDecoderFinalOutsidePads π o b) =
      originalDecoderFinalSlotKeyEquiv π b (originalDecoderRetainedKeyEquiv v o) := by
    funext j
    cases j <;> rfl
  simpa only [originalDecoderActivePadTape,originalDecoderFinalActivePadTape,Equiv.trans_apply] using
    congrArg (originalDecoderSplitSlots (Pad (Positions v))) h

theorem originalDecoderFinalOutsidePads_keys {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    originalDecoderRetainedKeyEquiv v (originalDecoderFinalOutsidePads π o b) ∘ originalDecoderWorkingSlots.symm =
      originalDecoderFinalKeys π o b := by
  funext j
  obtain ⟨j,rfl⟩ := originalDecoderWorkingSlots.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  cases j with
  | inl t => exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
  | inr t =>
    change absorbLogicalFrame π (o.2 t) (b t).1 (b t).2 =
      originalDecoderFinalKeys π o b (decoderHData t)
    exact (selectedRegister_symm_used originalDecoderDataSlots
      (fun j => absorbLogicalFrame π (o.2 j) (b j).1 (b j).2) o.1 t).symm

private theorem decoderPacketPad_reindex {A B : Type*} [Fintype A] [Fintype B] {v : ℕ}
    (e : A ≃ B) (π : Equiv.Perm (Positions v)) (k : A → Pad (Positions v)) :
    (packetBankPadMatrix π k).submatrix (· ∘ e) (· ∘ e) = packetBankPadMatrix π (k ∘ e.symm) := by
  ext a b
  let target (j : B) := rawZIndex π (k (e.symm j)) (a j)
  let phase (j : B) := PauliBinary.sign ((k (e.symm j)).z ⬝ᵥ (a j+(k (e.symm j)).x))
  have hp : (b ∘ e = fun j => rawZIndex π (k j) ((a ∘ e) j)) ↔ b = target := by
    constructor
    · intro h
      funext j
      have hj := congrFun h (e.symm j)
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,target] using hj
    · intro h
      funext j
      have hj := congrFun h (e j)
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,target] using hj
  simp only [Matrix.submatrix_apply,packetBankPadMatrix,Matrix.of_apply,hp]
  apply congrArg (fun c => if b = target then c else 0)
  have h := e.prod_comp phase
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,phase] using h

/-- After the original Bell frames are absorbed, the updated retained
pad is the original full decoded data pad in the forty-two working
coordinates. The arbitrary external operator stays fixed. -/
theorem originalDecoderFinalOutsidePads_matrix {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel)
    (T : Matrix Ref Ref ℂ) :
    let E := originalDecoderWorkingOutputEquiv v Ref
    let k := originalDecoderFinalKeys π o b
    originalDecoderRetainedPad π (originalDecoderFinalOutsidePads π o b) T =
      (packetBankPadMatrix π k ⊗ₖ T).submatrix E E := by
  intro E k
  let o' := originalDecoderFinalOutsidePads π o b
  let A := originalDecoderRetainedReportEquiv v Ref
  let S := originalDecoderWorkingSlots
  let W := originalDecoderRetainedKeyEquiv v o'
  have hW : W ∘ S.symm = k := originalDecoderFinalOutsidePads_keys π o b
  rw [originalDecoderRetainedPad_packetBank,← hW,← decoderPacketPad_reindex S π W]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  have h (x : OriginalDecoderPadReference v Ref) : (E x).1 ∘ S = (A x).1 := by
    funext j
    change (A x).1 (S.symm (S j)) = (A x).1 j
    rw [Equiv.symm_apply_apply]
  rw [h x,h y]
  rfl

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

/-- The retired physical decoder slots are exactly the other
thirty-nine coordinates in the decoded working register. -/
noncomputable def originalDecoderInactiveWorkingEquiv :
    OriginalDecoderInactiveSlot ≃ OutsideSelection firstCandidateAddress :=
  originalDecoderWorkingSlots.subtypeEquiv (fun j => not_congr (by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(originalDecoderWorkingSlots.apply_symm_apply (firstCandidateAddress i)).symm.trans
        (congrArg originalDecoderWorkingSlots hi)⟩
    · rintro ⟨i,hi⟩
      refine ⟨i,?_⟩
      change originalDecoderWorkingSlots.symm (firstCandidateAddress i) = j
      rw [hi,Equiv.symm_apply_apply]))

theorem originalDecoderActiveBasis_inactive {v : ℕ} {Ref : Type*} (x : OriginalDecoderPadReference v Ref) :
    (originalDecoderActiveBasis v Ref x).1 ∘ originalDecoderInactiveWorkingEquiv.symm =
      (selectedRegister firstCandidateAddress (Report v) (originalDecoderWorkingOutput x)).2 := by
  funext j
  obtain ⟨j,rfl⟩ := originalDecoderInactiveWorkingEquiv.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  change (originalDecoderRetainedReportEquiv v Ref x).1 j.val =
    originalDecoderWorkingOutput x (originalDecoderWorkingSlots j.val)
  have h := congrArg Prod.fst (originalDecoderWorkingOutputEquiv_apply x)
  have hj := congrFun h (originalDecoderWorkingSlots j.val)
  change (originalDecoderRetainedReportEquiv v Ref x).1
    (originalDecoderWorkingSlots.symm (originalDecoderWorkingSlots j.val)) = _ at hj
  rwa [Equiv.symm_apply_apply] at hj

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
