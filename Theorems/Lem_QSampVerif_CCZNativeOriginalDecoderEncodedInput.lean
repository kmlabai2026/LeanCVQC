import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedPads
import Theorems.Lem_QSampVerif_AuthenticatedBellPacketFactor

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev K₀ (v : ℕ) : Pad (Positions v) := ⟨0,0⟩

/-- Logical left input of each original Bell pair, and the untouched
fresh resource receiver contracted into the outside physical reference.
The 42 original data packets may have any jointly encoded amplitudes. -/
noncomputable def originalDecoderEncodedLogicalInput {v : ℕ} {Ref : Type*}
    (ψ : Qubits 42 → Ref → ℂ) (a : Fin 11 → BellLabel) (r : OriginalDecoderPadReference v Ref) : ℂ :=
  focusSelectedRegister originalDecoderDataSlots (Equiv.refl _) (fun _ => K₀ v) ψ
      (fun j => (a j).1) (r.1,r.2.2) *
    ∏ j, ∑ b : Bool, cipherBasis v (Equiv.refl _) (K₀ v) b (r.2.1 j) * hadamardPair (a j).2 b

private theorem clearDecoderResource_expand (v : ℕ) (a b : Report v) :
    encryptedHadamardResource v (Equiv.refl _) (K₀ v) (K₀ v) a b =
      ∑ l : Bool, cipherBasis v (Equiv.refl _) (K₀ v) l a *
        (∑ r : Bool, cipherBasis v (Equiv.refl _) (K₀ v) r b * hadamardPair l r) := by
  change encodedPair v (Equiv.refl _) (K₀ v) (K₀ v)
    (fun (l : BellLabel) (_ : Unit) => hadamardPair l.1 l.2) a b () = _
  rw [encodedPair_as_kernel,Fintype.sum_prod_type]
  simp only [encodedPairKernel_eq_tensor,Finset.mul_sum,mul_assoc]

private theorem decoderPairProduct_sum {n : ℕ} (A B H : Fin n → Bool → ℂ) (D : (Fin n → Bool) → ℂ) :
    (∑ l : Fin n → Bool, (∏ j, A j (l j)) * D l) * (∏ j, ∑ b : Bool, B j b * H j b) =
      ∑ l : Fin n → BellLabel, (∏ j, A j (l j).1 * B j (l j).2) *
        (D (fun j => (l j).1) * ∏ j, H j (l j).2) := by
  let pair := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  rw [Fintype.prod_sum,Finset.sum_mul,← pair.sum_comp _,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hPair (j : Fin n) : pair (l,t) j = (l j,t j) := rfl
  simp only [Finset.prod_mul_distrib,hPair]
  exact (show ∀ a b c d : ℂ, (a*b)*(c*d) = (a*c)*(b*d) by intros; ring) _ _ _ _

/-- After the original inverse CNOTs have decoded the data packet
register, regroup it with the eleven original fresh H pairs. The
measured chart is an authenticated Bell bank with an arbitrary joint
retained reference, as required by the native low and high tests. -/
theorem originalDecoderPackedInput_encoded {v : ℕ} {Ref : Type*}
    (ψ : Qubits 42 → Ref → ℂ) :
    let φ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : Ref) :=
      encodeRegister v 42 (Equiv.refl _) (fun _ => K₀ v) ψ a r *
        ∏ j, encryptedHadamardResource v (Equiv.refl _) (K₀ v) (K₀ v) (b j).1 (b j).2
    let χ := originalDecoderEncodedLogicalInput (v := v) ψ
    originalDecoderPackedInput φ = fun x =>
      encodeBellPairs v 11 (Equiv.refl _) (fun _ => K₀ v) (fun _ => K₀ v) χ
        (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 := by
  intro φ χ
  funext x
  let b (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  let r := x.2
  let E := selectedRegister originalDecoderDataSlots (Report v)
  let a := E.symm (fun j => (b j).1,r.1)
  let D := focusSelectedRegister originalDecoderDataSlots (Equiv.refl _) (fun _ => K₀ v) ψ
  let H (j : Fin 11) (i : Bool) :=
    ∑ k : Bool, cipherBasis v (Equiv.refl _) (K₀ v) k (r.2.1 j) * hadamardPair i k
  have hA : a ∘ originalDecoderDataSlots = fun j => (b j).1 := by
    funext j
    exact selectedRegister_symm_used originalDecoderDataSlots _ _ j
  have hR : (fun i : OriginalDecoderOutsideData => a i.val) = r.1 := by
    funext j
    exact selectedRegister_symm_unused originalDecoderDataSlots _ _ j
  change encodeRegister v 42 (Equiv.refl _) (fun _ => K₀ v) ψ a r.2.2 *
    (∏ j, encryptedHadamardResource v (Equiv.refl _) (K₀ v) (K₀ v) (b j).2 (r.2.1 j)) = _
  rw [encodeRegister_select originalDecoderDataSlots,hA,hR]
  simp only [clearDecoderResource_expand]
  change encodeRegister v 11 (Equiv.refl _) (fun _ => K₀ v) D (fun j => (b j).1) (r.1,r.2.2) *
      (∏ j, ∑ i : Bool, cipherBasis v (Equiv.refl _) (K₀ v) i (b j).2 * H j i) =
    encodeBellPairs v 11 (Equiv.refl _) (fun _ => K₀ v) (fun _ => K₀ v) χ b r
  unfold encodeBellPairs encodeRegister
  simp only [encodedPairKernel_eq_tensor]
  exact decoderPairProduct_sum (fun j i => cipherBasis v (Equiv.refl _) (K₀ v) i (b j).1)
    (fun j i => cipherBasis v (Equiv.refl _) (K₀ v) i (b j).2) H (fun l => D l (r.1,r.2.2))

end QSampVerif.TriorthogonalCCZ
