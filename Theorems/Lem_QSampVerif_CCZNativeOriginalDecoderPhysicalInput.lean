import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCleanDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderEncodedInput
import Theorems.Lem_QSampVerif_TriorthogonalSyndromePacketPads

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation CCZGlobalPreparationLayout PauliBinary
open scoped Classical Matrix

private abbrev PadTable (v : ℕ) := Fin 11 → Pad (Positions v) × Pad (Positions v)

private theorem encryptedHadamardResource_clear_pad (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) :
    encryptedHadamardResource v π p q a b =
      sign (p.z ⬝ᵥ (a+p.x)+q.z ⬝ᵥ (b+q.x)) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (rawZIndex π p a) (rawZIndex π q b) := by
  simp only [encryptedHadamardResource,encryptPair,zero_dotProduct,add_zero,rawZIndex,
    Equiv.coe_refl,Function.comp_id,sign_zero,one_mul]

private theorem encryptBellPackets_hadamardProduct {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (p : DecoderPairKeys v) (C : R → ℂ)
    (a : Fin 11 → BellRecord v) (r : R) :
    encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2)
        (fun a' r' => C r' * ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (a' j).1 (a' j).2) a r =
      C r * ∏ j, encryptedHadamardResource v π (p j).1 (p j).2 (a j).1 (a j).2 := by
  simp only [encryptBellPackets,encryptedHadamardResource_clear_pad v π,Finset.prod_mul_distrib]
  exact (show ∀ a b c : ℂ, a*(b*c)=b*(a*c) by intros; ring) _ _ _

/-- Pad all eleven original fresh H pairs while carrying an arbitrary
joint independent amplitude in the unmoved reference. -/
theorem originalDecoderEncryptHadamardPairs {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (p : DecoderPairKeys v) (C : R → ℂ)
    (a : Fin 11 → BellRecord v) (r : R) :
    encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2)
        (fun a' r' => C r' * ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (a' j).1 (a' j).2) a r =
      C r * ∏ j, encryptedHadamardResource v π (p j).1 (p j).2 (a j).1 (a j).2 :=
  encryptBellPackets_hadamardProduct π p C a r

theorem originalDecoderPadMatrix_input {v : ℕ} {A : Type*} [Fintype A]
    (π : Equiv.Perm (Positions v)) (p : PadTable v) (T : Matrix A A ℂ)
    (φ : (Fin 11 → BellRecord v) → A → ℂ) (w : Fin 11 → BellRecord v) (r : A) :
    let ξ (x : OriginalDecoderBasis v A 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
    (originalDecoderPadMatrix π p T 0 *ᵥ ξ) (w ∘ Subtype.val,r) =
      (T *ᵥ encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2) φ w) r := by
  intro ξ
  rw [originalDecoderPadMatrix_apply]
  let E : OriginalDecoderRemaining 0 ≃ Fin 11 :=
    ⟨Subtype.val,fun j => ⟨j,Nat.zero_le _⟩,fun _ => rfl,fun _ => rfl⟩
  let k (j : Fin 11) := pairPhase (p j) (w j)
  let pull (j : Fin 11) := pairPullback π (p j) (w j)
  change (∏ j, k (E j)) * (T *ᵥ φ pull) r = (T *ᵥ encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2) φ w) r
  rw [Equiv.prod_comp]
  unfold encryptBellPackets
  change (∏ j, k j) * (T *ᵥ φ pull) r = (T *ᵥ ((∏ j, k j) • φ pull)) r
  rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

/-- The physical input of the exact decoder Bell density is obtained
by retaining the original outside pads and spending only the eleven
independent data and first-endpoint pads. -/
theorem originalDecoderCleanPhysicalInput_pad {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (p : PadTable v) (η : Ref → ℂ) :
    let P := originalDecoderRetainedPad π o (1 : Matrix Ref Ref ℂ)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    originalDecoderCleanPhysicalInput π o p η = fun w =>
      P *ᵥ encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2) φ w := by
  intro P ψ φ
  let k := originalDecoderRestoreDataKeys o p
  let h := originalDecoderRestoreFreshKeys o p
  let θ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : Ref) :=
    encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (decodedPhaseInput η) a r *
      ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
  let θ' (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : Ref) :=
    encodeRegister v 42 π k (decodedPhaseInput η) a r *
      ∏ j, encryptedHadamardResource v π (h j).1 (h j).2 (b j).1 (b j).2
  have hθ : originalDecoderPackedInput θ = fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 :=
    originalDecoderPackedInput_encoded (v := v) (decodedPhaseInput η)
  have hPad := originalDecoderPackedInput_applyPads π k h (1 : Matrix Ref Ref ℂ) θ
  dsimp only at hPad
  have hk (j : Fin 11) : k (decoderHData j) = (p j).1 := originalDecoderRestoreDataKeys_selected o p j
  have ho (j : OriginalDecoderOutsideData) : k j.val = o.1 j := originalDecoderRestoreDataKeys_retained o p j
  have hMeasured : (fun j => (k (decoderHData j),(h j).1)) = p :=
    funext fun j => Prod.ext (hk j) rfl
  have hOutside : ((fun j => k j.val),(fun j => (h j).2)) = o := Prod.ext (funext ho) rfl
  rw [hMeasured,hOutside,hθ] at hPad
  have hPrep : (fun (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : Ref) =>
      applyRegisterPads π k (fun d => encryptBellPackets v 11 π (fun j => (h j).1) (fun j => (h j).2)
        (fun l => (1 : Matrix Ref Ref ℂ) *ᵥ θ d l) b) a r) = θ' := by
    funext a b r
    simp only [Matrix.one_mulVec,θ]
    rw [registerPads_explicit,encryptBellPackets_hadamardProduct π h,
      ← mul_assoc,← registerPads_explicit,applyRegisterPads_encodeRegister]
  rw [hPrep] at hPad
  funext w r
  let x : OriginalDecoderBasis v (OriginalDecoderPadReference v Ref) 0 := (w ∘ Subtype.val,r)
  have hHere := congrFun hPad x
  change originalDecoderCleanPhysicalInput π o p η w r =
    (originalDecoderPadMatrix π p P 0 *ᵥ (fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) x at hHere
  exact hHere.trans (originalDecoderPadMatrix_input π p P φ w r)

end QSampVerif.TriorthogonalCCZ
