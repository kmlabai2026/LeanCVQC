import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitrarySyndrome
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadReference

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private def bringSyndromePauliClear {v : ℕ} (π : Equiv.Perm (Positions v)) (q : Syn v) : Syn v :=
  (fun j c => ⟨(q.1 j c).x ∘ π,(q.1 j c).z ∘ π⟩,
   fun j c => ⟨(q.2 j c).x ∘ π,(q.2 j c).z ∘ π⟩)

private def bringSyndromeRawClear {v : ℕ} (π : Equiv.Perm (Positions v))
    (r : SyndromeRegisters (Report v)) : SyndromeRegisters (Report v) :=
  (fun j c => r.1 j c ∘ π,fun j c => r.2 j c ∘ π)

private noncomputable def bringSyndromeWordClear {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Word v) : Word v :=
  (nativeOriginalSyndromeWord v).symm (bringSyndromeRawClear π (nativeOriginalSyndromeWord v r))

private theorem clearSyndromeWord_add {v : ℕ} (π : Equiv.Perm (Positions v)) (y : Word v) (q : Syn v) :
    nativeOriginalSyndromeWord v (bringSyndromeWordClear π y+(nativeOriginalSyndromeMaskEquiv v (bringSyndromePauliClear π q)).1) =
      bringSyndromeRawClear π (nativeOriginalSyndromeWord v (y+(nativeOriginalSyndromeMaskEquiv v q).1)) := by
  rw [nativeOriginalSyndromeWord_add,nativeOriginalSyndromeWord_add]
  simp only [bringSyndromeWordClear,nativeOriginalSyndromeMaskEquiv,Equiv.coe_fn_mk,Equiv.apply_symm_apply,
    bringSyndromePauliClear,bringSyndromeRawClear]
  rfl

private theorem clearSyndromeWord_accept {v : ℕ} (π : Equiv.Perm (Positions v)) (y : Word v)
    (hy : y ∈ nativeOriginalSyndromeAccept v π) :
    zeroSyndromeAccepted v (Equiv.refl _) (zeroSyndromePads v)
      (nativeOriginalSyndromeWord v (bringSyndromeWordClear π y)) := by
  unfold nativeOriginalSyndromeAccept at hy
  have H : zeroSyndromeAccepted v π (zeroSyndromePads v) (nativeOriginalSyndromeWord v y) :=
    (Finset.mem_filter.mp hy).2
  simp only [bringSyndromeWordClear,Equiv.apply_symm_apply]
  unfold zeroSyndromeAccepted at H ⊢
  simpa only [decodeRawZ,decodeRawX,rawZIndex,rawXIndex,zeroSyndromePads,add_zero,
    Equiv.coe_refl,Function.comp_id,bringSyndromeRawClear] using H

private theorem syndromeRegisterZeroPad {v n : ℕ} {R : Type*} (φ : RegisterBasis v n → R → ℂ) :
    applyRegisterPads (Equiv.refl _) (fun _ => ⟨0,0⟩) φ = φ := by
  funext a r
  rw [registerPads_explicit]
  simp only [rawZIndex,Equiv.coe_refl,Function.comp_id,add_zero,zero_dotProduct,PauliBinary.sign_zero,
    Finset.prod_const_one,one_mul]

private theorem originalSyndromeClearRow_refCongr
    (π : Equiv.Perm (Positions v)) (s : Word v) (a : RegisterBasis v 42) (r : P.Ext node member)
    (D D' : RegisterBasis v 42 → P.Ext node member → ℂ) (h : ∀ x, D x r = D' x r) :
    P.originalSyndromeArbitraryClearRow node member π s D a r =
      P.originalSyndromeArbitraryClearRow node member π s D' a r := by
  unfold originalSyndromeArbitraryClearRow physicalSyndromeRead
  rw [runSyndromeCipher_eq_word,runSyndromeCipher_eq_word]
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (_ * ·)
  apply syndromeCnotWord_refCongr
  intro x
  unfold syndromeReadProduct
  dsimp only
  rw [h]

/-- The scalar of the physically shifted clear syndrome contraction,
with its exact original X/Z response phases. -/
noncomputable def originalClearSyndromePauliScalar {v : ℕ}
    (π : Equiv.Perm (Positions v)) (y : Word v) (q : Syn v) : ℂ :=
  let Q := bringSyndromePauliClear π q
  let z := bringSyndromeWordClear π y
  let mask := nativeOriginalSyndromeMaskEquiv v Q
  (sign (syndromeXPadPhase Q) * sign (mask.2 ⬝ᵥ (z+mask.1))) *
    referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) Q (nativeOriginalSyndromeWord v z)

private theorem originalSyndromeSign_norm (b : ZMod 2) : ‖sign b‖ = 1 := by
  have hb : b = 0 ∨ b = 1 := by decide +revert
  rcases hb with rfl | rfl <;> simp

private theorem originalSyndromeReference_norm {v : ℕ}
    (q : Syn v) (r : SyndromeRegisters (Report v)) :
    ‖referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) q r‖ =
      ‖referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) (zeroSyndromePads v) r‖ := by
  simp only [referenceSyndromeAmplitude,norm_mul,norm_prod,originalSyndromeSign_norm,one_mul]

private def originalSyndromeRawPerm {v : ℕ} (π : Equiv.Perm (Positions v)) :
    Equiv.Perm (SyndromeRegisters (Report v)) where
  toFun := bringSyndromeRawClear π
  invFun := bringSyndromeRawClear π.symm
  left_inv r := by apply Prod.ext <;> funext j c u <;> simp [bringSyndromeRawClear]
  right_inv r := by apply Prod.ext <;> funext j c u <;> simp [bringSyndromeRawClear]

/-- The original clear syndrome coefficient, including its measured
Pauli phase and exact trap permutation, has total squared norm one.
The strictly accepted original syndrome reports are a subfamily. -/
theorem originalClearSyndromePauliScalar_weight {v : ℕ}
    (π : Equiv.Perm (Positions v)) (q : Syn v) :
    (∑ s : Word v, ‖originalClearSyndromePauliScalar π s q‖ ^ 2) = 1 := by
  let E := (nativeOriginalSyndromeWord v).trans (originalSyndromeRawPerm π)
  let f (r : SyndromeRegisters (Report v)) :=
    ‖referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) (zeroSyndromePads v) r‖ ^ 2
  have h (s : Word v) : ‖originalClearSyndromePauliScalar π s q‖ ^ 2 = f (E s) := by
    simp only [originalClearSyndromePauliScalar,norm_mul,originalSyndromeSign_norm,one_mul,
      originalSyndromeReference_norm,bringSyndromeWordClear,Equiv.apply_symm_apply,f,E,Equiv.trans_apply]
    rfl
  exact (Finset.sum_congr rfl (fun s _ => h s)).trans
    ((E.sum_comp f).trans (honestSyndrome_weight v (Equiv.refl _) (zeroSyndromePads v)))

theorem originalClearSyndromePauliScalar_accepted_weight_le {v : ℕ}
    (π : Equiv.Perm (Positions v)) (q : Syn v) :
    (∑ s ∈ nativeOriginalSyndromeAccept v π, ‖originalClearSyndromePauliScalar π s q‖ ^ 2) ≤ 1 := by
  rw [← originalClearSyndromePauliScalar_weight π q]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem syndromeTwoSigns_sq (a b : ZMod 2) : (sign a * sign b) * (sign a * sign b) = 1 := by
  rw [← PauliBinary.sign_add,← PauliBinary.sign_add,show (a+b)+(a+b)=0 from (by decide : ∀ z : ZMod 2, z+z=0) (a+b)]
  exact PauliBinary.sign_zero

/-- In the original arbitrary clear expansion a syndrome row with
one unsupported coordinate is exactly its reconstructed Pauli row.
The coefficients may depend arbitrarily on the retained reference.
The equality holds before any of the subsequent decoder masks are summed. -/
theorem originalSyndromeArbitraryClearRow_oneBad
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (y : Word v) (q : Syn v)
    (hy : y ∈ nativeOriginalSyndromeAccept v π)
    (M : P.Ext node member → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (η : Blocks Logical → P.Ext node member → ℂ) :
    let D := sourceClearSyndromeData v η
    let ξ (a : RegisterBasis v 42) (r : P.Ext node member) := syndromeLiveOperator bad (M r) D a r
    let f := unpermuteSyndromeFlips π q
    let R := reconstructedTriple bad f
    let c := originalClearSyndromePauliScalar π y q
    P.originalSyndromeArbitraryClearRow node member π (y+(nativeOriginalSyndromeMaskEquiv v q).1) ξ =
      fun a r => c * (oneBadCoefficient v bad (M r) f * syndromeLivePauli bad R D a r) := by
  intro D ξ f R c
  funext a r
  let D' := syndromeLiveOperator bad (M r) D
  rw [P.originalSyndromeClearRow_refCongr node member π _ a r ξ D' (fun _ => rfl)]
  let Q := bringSyndromePauliClear π q
  let z := bringSyndromeWordClear π y
  let mask := nativeOriginalSyndromeMaskEquiv v Q
  let raw := nativeOriginalSyndromeWord v z
  let τ := runSyndromeCipher (syndromeReadProduct D' (clearSyndromeAncillas v))
  let A := physicalSyndromeRead (syndromeMeasuredFault Q τ) raw a r
  let phase := sign (syndromeXPadPhase Q) * sign (mask.2 ⬝ᵥ (z+mask.1))
  let ref := referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) Q raw
  let coef := oneBadCoefficient v bad (M r) f
  let out := syndromeLivePauli bad R D a r
  let k : RegisterKeys v 42 := fun _ => ⟨0,0⟩
  let zero := zeroSyndromePads v
  have hInter : interleaveSyndromeKeys k zero = (fun _ => ⟨0,0⟩) := by
    let E := syndromeRegisterBasis (Pad (Positions v))
    apply E.injective
    change E (E.symm (k,zero.2,zero.1)) = _
    rw [E.apply_symm_apply]
    rfl
  have hS : runSyndromeKeys (interleaveSyndromeKeys k zero) = (fun _ => ⟨0,0⟩) := by
    rw [hInter,runSyndromeKeys_zero]
  have hGood : zeroSyndromeAccepted v (Equiv.refl _) (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k zero))) raw := by
    rw [hS]
    exact clearSyndromeWord_accept π y hy
  have hF := literalSyndromeOperator_reconstructed (Equiv.refl _) bad (M r) k zero Q η raw hGood a r
  dsimp only at hF
  unfold literalSyndromeOperator at hF
  rw [hS,appendSyndromeCipher_applyRegisterPads,hInter,syndromeRegisterZeroPad,
    show syndromeDataKeys (fun _ : Fin 78 => (⟨0,0⟩ : Pad (Positions v))) = k from rfl,
    show syndromeReportKeys (fun _ : Fin 78 => (⟨0,0⟩ : Pad (Positions v))) = zero from rfl,
    show k = fun _ => ⟨0,0⟩ from rfl,syndromeRegisterZeroPad] at hF
  have hf : unpermuteSyndromeFlips (Equiv.refl _) Q = f := rfl
  rw [hf] at hF
  change A = coef * (ref * out) at hF
  have hA := nativeOriginalSyndromeFault_transport Q τ z a r
  dsimp only at hA
  rw [clearSyndromeWord_add] at hA
  have hTransport : A = phase * P.originalSyndromeArbitraryClearRow node member π
      (y+(nativeOriginalSyndromeMaskEquiv v q).1) D' a r := by
    simpa only [A,raw,phase,mask,τ,originalSyndromeArbitraryClearRow,bringSyndromeRawClear,← mul_assoc] using hA
  calc
    _ = phase * A := by
      let out' := P.originalSyndromeArbitraryClearRow node member π
        (y+(nativeOriginalSyndromeMaskEquiv v q).1) D' a r
      have hp : phase * phase = 1 := syndromeTwoSigns_sq _ _
      exact (one_mul out').symm.trans ((congrArg (· * out') hp.symm).trans
        ((mul_assoc phase phase out').trans (congrArg (phase * ·) hTransport.symm)))
    _ = c * (coef * out) := by
      rw [hF]
      change phase * (coef * (ref * out)) = (phase * ref) * (coef * out)
      ac_rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
