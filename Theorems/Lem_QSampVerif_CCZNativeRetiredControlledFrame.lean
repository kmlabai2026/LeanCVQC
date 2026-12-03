import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_CCZNativeControlledPauliHistory
import Theorems.Lem_QSampVerif_CCZNativeControlledPlacement
import Theorems.Lem_QSampVerif_CCZNativePlacedControlledSlices
import Theorems.Lem_QSampVerif_CCZNativeReadoutWeights

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation PauliBinary
open scoped Matrix Classical Kronecker

/-- The scalar of the logical controlled gate before evaluating either
retained output track. -/
noncomputable def controlledBellRawGain {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) : ℂ :=
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  (∏ z, bellScale v (p z) (q z) (raw z)) *
    (plusTrapScale (Fin 2) ^ 8 * gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j) *
    outputKeyPhase tr π k α.2

/-- A controlled read leaves an entire encoded zero lower bank. Its basis
amplitude factors separately from the Bell record coefficient. -/
theorem controlledCNOTRawScalar_splitLower {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) (down : Fin 2 → Report v) :
    controlledCNOTRawScalar split tr π p q k c raw b down =
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let α := gadgetOutputFrames cnotFrameUpdate c i j
      controlledBellRawGain split tr π p q k c raw b *
        encodedCNOTLowerTrack v tr π (updateOutputKeys tr π k α) down := rfl

/-- After factoring out the entire normalized lower output state, the raw
Bell weights have the same exact value for every surviving low-weight table. -/
theorem nativeControlledBellRawGain_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (e f : Fin 8 → Pad (Positions v)) (b : Fin 8 → BellLabel)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (hGood : bellPairHistoryPasses v 8 π e f) :
    (∑ w ∈ strictBellWords v 8 π b,
      let raw := (packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f)
      let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
      ‖controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd b‖ ^ 2) = ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2 := by
  let P := Equiv.refl (Positions v)
  let zero {A : Type} : A → Pad (Positions v) := fun _ => ⟨0,0⟩
  let g := controlledBellRawGain split tr P zero zero zero c
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  let k := updateOutputKeys tr P zero α
  let L := encodedCNOTLowerTrack v tr P k
  have hL : (∑ down, ‖L down‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm (L _) (star _)]
    exact encodedCNOTLowerTrack_weight v tr P k
  have hSum (raw : Fin 8 → BellRecord v) :
      ‖g raw b‖ ^ 2 = ∑ down, ‖controlledCNOTRawScalar split tr P zero zero zero c raw b down‖ ^ 2 := by
    simp only [controlledCNOTRawScalar_splitLower, norm_mul, mul_pow]
    change ‖g raw b‖ ^ 2 = ∑ down, ‖g raw b‖ ^ 2 * ‖L down‖ ^ 2
    rw [← Finset.mul_sum, hL, mul_one]
  refine Eq.trans ?_ (nativeControlledRead_shifted_weight v π split tr c e f b he hf hGood)
  apply Finset.sum_congr rfl
  intro w _
  exact hSum _

/-- The exact physical output key acts on the clear lower bank by the same
packet-pad matrix used in the chronological decoded replay. -/
theorem encodedCNOTLowerTrack_padMatrix (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 4 → Pad (Positions v)) :
    packetBankPadMatrix π (trackKeys tr p true) *ᵥ
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) =
      encodedCNOTLowerTrack v tr π p := by
  let φ (x : Qubits 2) (_ : Unit) := cnotLowerTrack ((bitsEquiv 2).symm x)
  have hφ (w : Fin 2 → ZMod 2) (u : Unit) : φ (bitsEquiv 2 w) u = cnotLowerTrack w := by
    simp only [φ, Equiv.symm_apply_apply]
  have hEnc (ρ : Equiv.Perm (Positions v)) (k : Fin 4 → Pad (Positions v)) :
      encodedCNOTLowerTrack v tr ρ k = fun a => encodeRegister v 2 ρ (trackKeys tr k true) φ a () := by
    funext a
    unfold encodedCNOTLowerTrack
    exact (by simpa only [hφ] using (encodeSingleTrack_eq_register ρ (trackKeys tr k true) φ a ()))
  rw [hEnc (Equiv.refl _) (fun _ => ⟨0,0⟩), hEnc π p]
  funext a
  rw [packetBankPadMatrix_mulVec]
  exact applyRegisterPads_encodeRegister π (trackKeys tr p true) φ a ()

/-- Undo the lower-frame Pauli in the actual physical basis without
measuring, removing, or normalizing any lower-track component. -/
theorem encodedCNOTLowerTrack_removePad (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 4 → Pad (Positions v)) :
    (packetBankPadMatrix π (trackKeys tr p true))ᴴ *ᵥ encodedCNOTLowerTrack v tr π p =
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) := by
  rw [← encodedCNOTLowerTrack_padMatrix v tr π p, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (packetBankPadMatrix_mul_conjTranspose π (trackKeys tr p true)), Matrix.one_mulVec]

/-- Applying two independently tracked physical bank matrices to a tensor
state is the tensor of their actions, with arbitrary coherence inside each
bank, including the original private system in the working factor. -/
theorem packetTensor_mulVec_separate {A B : Type*} [Fintype A] [Fintype B]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (φ : A → ℂ) (ψ : B → ℂ) (a : A) (b : B) :
    ((P ⊗ₖ Q) *ᵥ (fun x => φ x.1 * ψ x.2)) (a,b) = (P *ᵥ φ) a * (Q *ᵥ ψ) b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem zeroPadBank {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨0,0⟩) = 1 := by
  ext a b
  simp only [packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

private def retiredOutputEquiv (v n m : ℕ) (R Ref : Type*) :
    (RegisterBasis v n × (R × (RegisterBasis v (m+2) × Ref))) ≃
      RegisterBasis v 2 × (RegisterBasis v n × (R × (RegisterBasis v m × Ref))) where
  toFun x := (((splitRetiredPackets v m).symm x.2.2.1).2,
    x.1,x.2.1,((splitRetiredPackets v m).symm x.2.2.1).1,x.2.2.2)
  invFun x := (x.2.1,x.2.2.1,splitRetiredPackets v m (x.2.2.2.1,x.1),x.2.2.2.2)
  left_inv x := by simp
  right_inv x := by simp

set_option backward.isDefEq.respectTransparency false in
/-- Apply the clear-cut working and lower output frames jointly after the
literal lower-track append. Earlier retired packets and the auxiliary
state stay arbitrary and in their existing coherent positions. -/
theorem retiredControlled_applyFrames {R Ref : Type*} [Fintype R] [Fintype Ref]
    [DecidableEq R] [DecidableEq Ref]
    (v n m : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (work : RegisterKeys v n) (new : Fin 4 → Pad (Positions v))
    (φ : Qubits n → (R × (RegisterBasis v m × Ref)) → ℂ)
    (x : RegisterBasis v n × (R × (RegisterBasis v (m+2) × Ref))) :
    let ψ (y : RegisterBasis v n × (R × (RegisterBasis v (m+2) × Ref))) :=
      let xy := (splitRetiredPackets v m).symm y.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ y.1 (y.2.1,xy.1,y.2.2.2)
    let F := packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ
        (packetBankPadMatrix (Equiv.refl _) (Fin.append (fun _ : Fin m => ⟨0,0⟩) (trackKeys tr new true)) ⊗ₖ
          (1 : Matrix Ref Ref ℂ)))
    let xy := (splitRetiredPackets v m).symm x.2.2.1
    (F *ᵥ ψ) x = encodedCNOTLowerTrack v tr (Equiv.refl _) new xy.2 *
      encodeRegister v n (Equiv.refl _) work φ x.1 (x.2.1,xy.1,x.2.2.2) := by
  dsimp only
  let I := R × (RegisterBasis v m × Ref)
  let newP := packetBankPadMatrix (Equiv.refl _) (trackKeys tr new true)
  let workP := packetBankPadMatrix (Equiv.refl _) work
  let oldP := packetBankPadMatrix (Equiv.refl _) (fun _ : Fin m => (⟨0,0⟩ : Pad (Positions v)))
  let E := retiredOutputEquiv v n m R Ref
  let L := encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
  let C (z : RegisterBasis v n × I) := encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ z.1 z.2
  let prod (z : RegisterBasis v 2 × (RegisterBasis v n × I)) := L z.1 * C z.2
  have hF := (retirePadPackets (Equiv.refl _) (fun _ : Fin m => ⟨0,0⟩) (trackKeys tr new true)
    workP (1 : Matrix R R ℂ) (1 : Matrix Ref Ref ℂ))
  change (newP ⊗ₖ (workP ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ (oldP ⊗ₖ (1 : Matrix Ref Ref ℂ))))).submatrix E E = _ at hF
  have hOld : oldP = 1 := zeroPadBank v
  rw [hOld, Matrix.one_kronecker_one, Matrix.one_kronecker_one] at hF
  change (_ *ᵥ (prod ∘ E)) x = _
  rw [← hF, Matrix.submatrix_mulVec_equiv]
  have hComp : (prod ∘ E) ∘ E.symm = prod := by funext y; simp
  rw [hComp]
  change ((newP ⊗ₖ (workP ⊗ₖ (1 : Matrix I I ℂ))) *ᵥ prod) (E x) = _
  change ((newP ⊗ₖ (workP ⊗ₖ (1 : Matrix I I ℂ))) *ᵥ (fun z => L z.1 * C z.2)) ((E x).1,(E x).2) = _
  rw [packetTensor_mulVec_separate, encodedCNOTLowerTrack_padMatrix]
  congr 1
  exact packetBankPadMatrix_tensor_encodeRegister v n (Equiv.refl _) work φ _ _

end QSampVerif.CCZInjection
