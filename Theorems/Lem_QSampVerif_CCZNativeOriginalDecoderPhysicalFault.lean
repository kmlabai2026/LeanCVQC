import Theorems.Lem_QSampVerif_CCZNativeOriginalUseDecoderReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOneBadOutcome

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix


private theorem physicalPad_to_clear {v n : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (k q : RegisterKeys v n) (D : RegisterBasis v n → Ref → ℂ) :
    let p := fun j => unpermutePhysicalPad π.symm (q j)
    let s := ∏ j, PauliBinary.sign ((q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x)
    applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) =
      s • applyRegisterPads π k (applyRegisterPads (Equiv.refl _) p D) := by
  intro p s
  have hKey : (fun j => unpermutePhysicalPad π (p j)) = q := by
    funext j
    have hX : ((unpermutePhysicalPad π (p j)).x) = (q j).x := by
      funext u
      simp [p,unpermutePhysicalPad]
    have hZ : ((unpermutePhysicalPad π (p j)).z) = (q j).z := by
      funext u
      simp [p,unpermutePhysicalPad]
    exact congrArg₂ Pad.mk hX hZ
  have h := applyRegisterPads_commute_pauli π k p D
  dsimp only at h
  have hAt (j : Fin n) : unpermutePhysicalPad π (p j) = q j := congrFun hKey j
  simp only [hAt] at h
  have hs : s*s=1 := by
    unfold s
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    generalize (q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x = x
    have hx : x = 0 ∨ x = 1 := by decide +revert
    rcases hx with rfl | rfl <;> simp
  calc
    _ = (s*s) • applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) := by rw [hs,one_smul]
    _ = _ := by rw [← smul_smul,← h]

/-- Move the exact fixed physical Pauli through the independently padded
original inverse-decoder result, with its unchanged eleven H pairs. -/
theorem originalDecoderPackedPhysicalFault {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k q : RegisterKeys v 42) (keys : DecoderPairKeys v)
    (D : RegisterBasis v 42 → R → ℂ) :
    let actual (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2
    let p j := unpermutePhysicalPad π.symm (q j)
    let s := ∏ j, PauliBinary.sign ((q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x)
    let used j := (k (CCZGlobalPreparationLayout.decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let plain (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) p D a r *
        ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
    originalDecoderPackedInput actual =
      s • (originalDecoderPadMatrix π used T 0 *ᵥ originalDecoderPackedInput plain) := by
  intro actual p s used o T plain
  let X := applyRegisterPads (Equiv.refl _) p D
  let χ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
    applyRegisterPads π k (fun d => encryptBellPackets v 11 π (fun j => (keys j).1) (fun j => (keys j).2)
      (fun l => (1 : Matrix R R ℂ) *ᵥ plain d l) b) a r
  have hχ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :
      χ a b r = applyRegisterPads π k X a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2 := by
    unfold χ
    simp only [Matrix.one_mulVec]
    have hH (d : RegisterBasis v 42) : encryptBellPackets v 11 π (fun j => (keys j).1) (fun j => (keys j).2)
        (fun l t => X d t * ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (l j).1 (l j).2) b =
        fun t => X d t * ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2 :=
      funext fun t => originalDecoderEncryptHadamardPairs π keys (X d) b t
    let H := ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2
    have he : (fun d => encryptBellPackets v 11 π (fun j => (keys j).1) (fun j => (keys j).2) (fun l => plain d l) b) =
        (fun d t => X d t * H) := funext hH
    rw [he,registerPads_explicit,registerPads_explicit,mul_assoc]
  have hPhys : applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) =
      s • applyRegisterPads π k X := physicalPad_to_clear π k q D
  have hAct : actual = s • χ := by
    funext a b r
    change applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r *
        (∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2) = s * χ a b r
    rw [hPhys,hχ]
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hPacked : originalDecoderPackedInput (s • χ) = s • originalDecoderPackedInput χ := by
    unfold originalDecoderPackedInput
    rfl
  have hTwo := originalDecoderPackedInput_applyPads π k keys (1 : Matrix R R ℂ) plain
  dsimp only at hTwo
  rw [hAct,hPacked]
  exact congrArg (s • ·) hTwo

end QSampVerif.TriorthogonalCCZ
