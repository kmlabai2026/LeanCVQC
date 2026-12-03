import Theorems.Lem_QSampVerif_CCZNativeLayerBareEncoding
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private theorem unique_kernel_sum {I : Type*} [Fintype I] (f : I → ℂ)
    (h : ∀ a b, f a ≠ 0 → f b ≠ 0 → a = b) :
    ‖∑ a, f a‖ ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  by_cases hSome : ∃ a, f a ≠ 0
  · obtain ⟨a,ha⟩ := hSome
    have hz (b : I) (hb : b ≠ a) : f b = 0 := by
      by_contra hn
      exact hb (h b a hn ha)
    rw [Finset.sum_eq_single a (fun b _ hb => hz b hb) (by simp),
      Finset.sum_eq_single a (fun b _ hb => by rw [hz b hb, norm_zero, zero_pow (by decide : 2 ≠ 0)]) (by simp)]
  · push Not at hSome
    simp [hSome]

private abbrev B (s : Fin 11) := Qubits (nativeUseWorkingCount s)

private theorem initial_column_mass (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (hs : s = 0) (a : B s) :
    (∑ x : NativeUseBareRegister v s Unit, ‖nativeUseBareClearKernel v tr s a x‖ ^ 2) = 1 := by
  subst s
  let φ (z : Qubits 6) (_ : Unit) : ℂ := if z = a then 1 else 0
  let E : RegisterBasis v 6 ≃ NativeUseBareRegister v 0 Unit :=
    { toFun := fun x => (x,Fin.elim0,())
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨x,z,⟨⟩⟩
        have hZ : (Fin.elim0 : Fin 0 → Report v) = z := funext fun i => i.elim0
        rw [← hZ] }
  rw [← Equiv.sum_comp E]
  change (∑ x : RegisterBasis v 6, ‖1 * encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x ()‖ ^ 2) = 1
  simp only [one_mul, encodeRegister_total_weight]
  have h (z : Qubits 6) : ‖φ z ()‖ ^ 2 = if z = a then 1 else 0 := by
    by_cases h : z = a <;> simp [φ,h]
  simp [h]

private theorem column_nonzero_implies_decode (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (a : B s) (x : NativeUseBareRegister v s Unit)
    (hn : nativeUseBareClearKernel v tr s a x ≠ 0) :
    decodeRegisterZ v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩) x.1 = some a := by
  by_contra hd
  apply hn
  unfold nativeUseBareClearKernel
  rw [encodeRegister_decodeZ_factor]
  cases he : decodeRegisterZ v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩) x.1 with
  | none => simp
  | some j =>
    have hja : j ≠ a := by intro r; exact hd (he.trans (congrArg some r))
    simp [hja]

/-- The original canonical initializer, with magic already supplied in
its logical argument, preserves norm after all unopened banks are stripped. -/
theorem nativeUseLayerBareEncode_initial_mass {Ref : Type*} [Fintype Ref]
    (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) (φ : NativeUseLayerLogical 0 → Ref → ℂ) :
    nativePlainMass (nativeUseLayerBareEncode v tr 0 φ) = ∑ a, ∑ r, ‖φ a r‖ ^ 2 := by
  let X i := NativeUseBareRegister v (nativeUseLayerStage 0 i) Unit
  let K (i : Fin 14) (a : B (nativeUseLayerStage 0 i)) (x : X i) :=
    nativeUseBareClearKernel v tr (nativeUseLayerStage 0 i) a x
  let G (x : ∀ i, X i) (r : Ref) (a : NativeUseLayerLogical 0) : ℂ := (∏ i, K i (a i) (x i)) * φ a r
  have hUnique (x : ∀ i, X i) (r : Ref) :
      ∀ a b, G x r a ≠ 0 → G x r b ≠ 0 → a = b := by
    intro a b ha hb
    funext i
    have hA : K i (a i) (x i) ≠ 0 := by
      intro h
      apply ha
      unfold G
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul]
    have hB : K i (b i) (x i) ≠ 0 := by
      intro h
      apply hb
      unfold G
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul]
    exact Option.some.inj ((column_nonzero_implies_decode v tr _ _ _ hA).symm.trans
      (column_nonzero_implies_decode v tr _ _ _ hB))
  have hColumn (a : NativeUseLayerLogical 0) :
      (∑ x : ∀ i, X i, ∏ i, ‖K i (a i) (x i)‖ ^ 2) = 1 := by
    let score (i : Fin 14) (x : X i) := ‖K i (a i) x‖ ^ 2
    have hh := (Fintype.prod_sum score).symm
    have hi (i : Fin 14) : (∑ x : X i, ‖K i (a i) x‖ ^ 2) = 1 :=
      initial_column_mass v tr _ (nativeUseLayerStage_initial i) (a i)
    exact hh.trans (by simp only [score,hi,Finset.prod_const_one])
  change (∑ p : (∀ i, X i) × Ref, ‖∑ a, G p.1 p.2 a‖ ^ 2) = _
  simp only [unique_kernel_sum _ (hUnique _ _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [G,norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.sum_mul,hColumn,one_mul]

end QSampVerif.CCZInjection
