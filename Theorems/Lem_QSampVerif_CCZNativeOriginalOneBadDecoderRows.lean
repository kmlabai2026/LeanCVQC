import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadClearSyndrome
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPackedFactor
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPhysicalInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeInput

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

attribute [local irreducible] originalDecoderPackedInput originalDecoderEncodedLogicalInput
  encodeBellPairs encodeRegister encryptedHadamardResource

private theorem undoPhysicalPad {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) :
    unpermutePhysicalPad π.symm (unpermutePhysicalPad π p) = p := by
  cases p
  simp only [unpermutePhysicalPad,Equiv.symm_symm,Function.comp_def,Equiv.symm_apply_apply]

private theorem reconstructedInput_clear {v : ℕ} (π : Equiv.Perm (Positions v))
    (bad : Fin 14) (q : Syn v) :
    syndromeCoordinatePad bad (reconstructedTriple bad (unpermuteSyndromeFlips π q)) =
      fun j => unpermutePhysicalPad π.symm (decoderReconstructedPadTable bad q j) := by
  funext j
  have h := reconstructedDecoderInput_pad_eq bad π q j
  dsimp only at h
  exact (undoPhysicalPad π _).symm.trans (congrArg (unpermutePhysicalPad π.symm) h)

private theorem decoderPhysicalPadTable_reindex {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) :
    decoderPhysicalPadTable (fun j => unpermutePhysicalPad π.symm (k j)) =
      fun j => unpermutePhysicalPad π.symm (decoderPhysicalPadTable k j) := by
  funext j
  rfl

private theorem decoderAddressedKeys_zero {v : ℕ} (gs : List (Fin 2 ↪ Fin 42)) :
    runAddressedCnotKeys (v := v) id gs (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : registerCNOTKeys (v := v) g (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
      unfold registerCNOTKeys
      apply (selectedRegister g (Pad (Positions v))).injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext ?_ rfl
      funext j
      fin_cases j <;> simp [cnotPadUpdate]
    change runAddressedCnotKeys id gs (registerCNOTKeys g (fun _ => ⟨0,0⟩)) = _
    rw [h,ih]

private theorem originalDecoderClear_zero {v : ℕ} {R : Type*} (η : R → ℂ) :
    runThreeBlockCnot outerDecoderGates (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)) =
      encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (decodedPhaseInput η) := by
  let k : RegisterKeys v 42 := fun _ => ⟨0,0⟩
  let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
  have h := originalDecoderCnotAfterSyndrome_clean (Equiv.refl _) k η
  have hZero : applyRegisterPads (Equiv.refl _) k D = D := by
    funext a r
    rw [registerPads_explicit]
    simp only [k,rawZIndex,Equiv.coe_refl,Function.comp_id, add_zero, zero_dotProduct,
      PauliBinary.sign_zero,Finset.prod_const_one,one_mul]
  have hk : runThreeBlockCnotKeys outerDecoderGates k = k := by
    rw [runThreeBlockCnotKeys_eq_word]
    exact decoderAddressedKeys_zero (threeBlockCNOTWord outerDecoderGates)
  rw [hZero,hk] at h
  exact h

private theorem originalDecoderClearPackedPad_identity {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    let ξ (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) :=
      φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
    let U := originalDecoderRetainedPad (Equiv.refl _) (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩) (1 : Matrix R R ℂ)
    originalDecoderPadMatrix (Equiv.refl _) (fun _ => (⟨0,0⟩,⟨0,0⟩)) U 0 *ᵥ ξ = ξ := by
  intro ξ U
  funext x
  let w (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  have hX : (w ∘ Subtype.val,x.2) = x := by
    apply Prod.ext _ rfl
    funext j
    exact congrArg x.1 (Subtype.ext rfl)
  have h := originalDecoderPadMatrix_input (Equiv.refl (Positions v)) (fun _ => (⟨0,0⟩,⟨0,0⟩)) U φ w x.2
  dsimp only at h
  have hBell : encryptBellPackets v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ = φ := by
    funext b r
    simp only [encryptBellPackets,zero_dotProduct,add_zero,PauliBinary.sign_zero,Finset.prod_const_one,one_mul,
      rawZIndex,Equiv.coe_refl,Function.comp_id,Prod.eta]
  have hRet : (U *ᵥ φ w) x.2 = φ w x.2 := by
    unfold U
    rw [originalDecoderRetainedPad_apply,Matrix.one_mulVec]
    change ((∏ j : OriginalDecoderOutsideData, sign ((0 : Report v) ⬝ᵥ (x.2.1 j + 0))) *
      (∏ j : Fin 11, sign ((0 : Report v) ⬝ᵥ (x.2.2.1 j + 0)))) * φ w
        ((fun j => rawZIndex (Equiv.refl _) ⟨0,0⟩ (x.2.1 j)),
         (fun j => rawZIndex (Equiv.refl _) ⟨0,0⟩ (x.2.2.1 j)),x.2.2.2) = φ w x.2
    simp only [zero_dotProduct,add_zero,PauliBinary.sign_zero,Finset.prod_const_one,one_mul,rawZIndex,
      Equiv.coe_refl,Function.comp_id,Prod.eta]
  rw [hBell,hX,hRet] at h
  exact h

private theorem originalDecoderPackedInput_clearFault {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : RegisterKeys v 42) (χ : Qubits 42 → R → ℂ) :
    let C := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) χ
    let H (b : Fin 11 → BellRecord v) := ∏ j,
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) χ)
    let fault (b : Fin 11 → BellRecord v) := originalDecoderRetainedPauli (Ref := R) (fun i => p i.val) *ᵥ
      bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ b
    originalDecoderPackedInput (fun a b r => applyRegisterPads (Equiv.refl _) p C a r * H b) =
      fun x => fault (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 := by
  intro C H φ fault
  let z : Pad (Positions v) := ⟨0,0⟩
  have hs := originalDecoderPackedPhysicalFault_encoded (Equiv.refl (Positions v)) (fun _ => z) p
    (fun _ => (z,z)) χ
  dsimp only at hs
  have hC : applyRegisterPads (Equiv.refl _) (fun _ => z) C = C := by
    funext a r
    rw [registerPads_explicit]
    simp only [z,rawZIndex,Equiv.coe_refl,Function.comp_id,add_zero,zero_dotProduct,
      PauliBinary.sign_zero,Finset.prod_const_one,one_mul]
  have hP (j : Fin 42) : unpermutePhysicalPad (Equiv.refl (Positions v)).symm (p j) = p j := by
    rcases p j with ⟨x,y⟩
    simp only [unpermutePhysicalPad,Equiv.symm_symm,Equiv.coe_refl,Function.comp_id]
  dsimp only [C] at hC
  rw [hC] at hs
  simp only [z,dotProduct_zero,zero_dotProduct,add_zero,PauliBinary.sign_zero,Finset.prod_const_one,one_smul,hP] at hs
  exact hs.trans (originalDecoderClearPackedPad_identity fault)

/-- The unpadded reconstructed row is exactly the clear input used by
the original Bell decoder. Both sides keep the original physical
control positions, all fresh H endpoints and the coherent reference. -/
theorem originalDecoderClearPacked_reconstructed {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (q : Syn v) (η : R → ℂ) :
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
    let A := syndromeLivePauli bad (reconstructedTriple bad (unpermuteSyndromeFlips π q)) D
    originalDecoderClearPacked A = fun x =>
      originalDecoderReconstructedRows π bad q η (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 := by
  intro D A
  let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad q)
  let p (j : Fin 42) := unpermutePhysicalPad π.symm (Q j)
  let χ := decodedPhaseInput η
  let C := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) χ
  let H (b : Fin 11 → BellRecord v) := ∏ j,
    encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
  let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) χ)
  have hC : runThreeBlockCnot outerDecoderGates A = applyRegisterPads (Equiv.refl _) p C := by
    unfold A
    rw [syndromeLivePauli_applyRegisterPads,runThreeBlockCnot_decoder_physicalPauli,reconstructedInput_clear,
      decoderPhysicalPadTable_reindex,originalDecoderClear_zero η]
  let pack (F : RegisterBasis v 42 → R → ℂ) := originalDecoderPackedInput (fun a b r => F a r * H b)
  let fault (b : Fin 11 → BellRecord v) := originalDecoderRetainedPauli (Ref := R) (fun i => p i.val) *ᵥ
    bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ b
  let lift (f : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
      (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := f (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hPack : originalDecoderClearPacked A = pack (applyRegisterPads (Equiv.refl _) p C) :=
    congrArg pack hC
  have hFault : pack (applyRegisterPads (Equiv.refl _) p C) = lift fault :=
    originalDecoderPackedInput_clearFault p χ
  let e := originalDecoderReconstructedOutsidePauli bad q
  have hKeep : (fun i : OriginalDecoderOutsideData => p i.val) =
        fun i => (⟨(e i).x ∘ π,(e i).z ∘ π⟩ : Pad (Positions v)) := by
    funext i
    change unpermutePhysicalPad π.symm (e i) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm]
  have hMeas : (fun j => p (decoderHData j)) = clearDecoderDataFault π (decoderMeasuredControlPads bad q) := by
    funext j
    change unpermutePhysicalPad π.symm (decoderMeasuredControlPads bad q j) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm,clearDecoderDataFault]
  have hRow : fault = originalDecoderReconstructedRows π bad q η := by
    have h := originalDecoderReconstructedRows_formula π bad q η
    dsimp only at h
    unfold fault
    rw [hKeep,hMeas]
    exact h.symm
  exact hPack.trans (hFault.trans (congrArg lift hRow))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member

/-- In the actual original one-bad history the accepted syndrome
amplitude is absorbed on the retained reference, leaving precisely the
original reconstructed Bell rows. -/
theorem originalDecoderClearRows_oneBad
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (y : Word v) (q : Syn v)
    (hy : y ∈ nativeOriginalSyndromeAccept v π)
    (M : P.Ext node member → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (η : P.Ext node member → ℂ) :
    let f := unpermuteSyndromeFlips π q
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
    let ξ (a : RegisterBasis v 42) (r : P.Ext node member) := syndromeLiveOperator bad (M r) D a r
    let c (r : P.Ext node member) := originalClearSyndromePauliScalar π y q * oneBadCoefficient v bad (M r) f
    P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
      (y+(nativeOriginalSyndromeMaskEquiv v q).1) ξ) =
      originalDecoderReconstructedRows π bad q (fun r => c r * η r) := by
  intro f D ξ c
  let η' (r : P.Ext node member) := c r * η r
  let R := reconstructedTriple bad f
  have h := P.originalSyndromeArbitraryClearRow_oneBad node member π bad y q hy M (originalDecoderSyndromeLogicalPhase η)
  dsimp only at h
  have hD : sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η') = fun a r => c r * D a r := by
    have hψ : originalDecoderSyndromeLogicalPhase η' = fun a r => c r * originalDecoderSyndromeLogicalPhase η a r := by
      funext a r
      unfold originalDecoderSyndromeLogicalPhase η'
      ac_rfl
    rw [hψ]
    funext a r
    exact sourceClearSyndromeData_mulRef v c id (originalDecoderSyndromeLogicalPhase η) a r
  have hRow : (fun a r => originalClearSyndromePauliScalar π y q *
      (oneBadCoefficient v bad (M r) f * syndromeLivePauli bad R D a r)) =
      syndromeLivePauli bad R (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η')) := by
    rw [hD]
    funext a r
    unfold syndromeLivePauli c
    dsimp only
    ac_rfl
  rw [h,hRow]
  funext b r
  exact congrFun (originalDecoderClearPacked_reconstructed π bad q η') (b ∘ Subtype.val,r)

end CCZGlobalPreparationLayout
end QSampVerif.TriorthogonalCCZ
