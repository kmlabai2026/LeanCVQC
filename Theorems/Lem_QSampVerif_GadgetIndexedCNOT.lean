import Theorems.Lem_QSampVerif_GadgetIndexedEncoding
import Theorems.Lem_QSampVerif_AuthenticatedRegisterCNOT

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Classical Matrix

private def zeroTrapPad {ι : Type*} : Pad ι := ⟨0,0⟩

/-- Strip the exact product of the endpoint pads off the indexed encoding,
retaining the original authenticated computational-coordinate pulls. -/
theorem indexedCipherColumn_removePads {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (pads : I → Pad (Positions v)) (ψ : (I → Bool) → ℂ) (a : I → Report v) :
    indexedCipherColumn π pads ψ a =
      (∏ i, sign ((pads i).z ⬝ᵥ (a i + (pads i).x))) *
        indexedCipherColumn (Equiv.refl _) (fun _ => zeroTrapPad) ψ (fun i => rawZIndex π (pads i) (a i)) := by
  unfold indexedCipherColumn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h (i : I) : cipherBasis v π (pads i) (b i) (a i) =
      sign ((pads i).z ⬝ᵥ (a i + (pads i).x)) *
        cipherBasis v (Equiv.refl _) zeroTrapPad (b i) (rawZIndex π (pads i) (a i)) := by
    rw [cipherBasis_frame_flat,cipherBasis_frame_flat]
    simp [rawZIndex,zeroTrapPad,zero_dotProduct]
  simp only [h,Finset.prod_mul_distrib,mul_assoc]

private def twoWireEmbedding {n : ℕ} (control target : Fin n) (h : control ≠ target) : Fin 2 ↪ Fin n where
  toFun := ![control,target]
  inj' i j he := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl

private theorem registerCNOTKeys_zero {v n : ℕ} (select : Fin 2 ↪ Fin n) :
    registerCNOTKeys (v := v) select (fun _ => zeroTrapPad) = fun _ => zeroTrapPad := by
  apply (selectedRegister select (Pad (Positions v))).injective
  unfold registerCNOTKeys
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    rw [selectedRegister_apply_used]
    fin_cases j <;> simp [cnotPadUpdate,zeroTrapPad]
  · rfl

/-- Aligned physical CNOT on any two indexed zero-padded ciphertexts, in a
joint register of arbitrary shape, is the exact logical CNOT pullback. -/
theorem indexedCipherColumn_zero_cnot {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (control target : I) (hNe : control ≠ target) (ψ : (I → Bool) → ℂ) (a : I → Report v) :
    indexedCipherColumn (v := v) (Equiv.refl _) (fun _ => zeroTrapPad) ψ
      (Function.update a target (a target + a control)) =
    indexedCipherColumn (Equiv.refl _) (fun _ => zeroTrapPad)
      (fun b => ψ (Function.update b target (b control ^^ b target))) a := by
  let e := Fintype.equivFin I
  let s := twoWireEmbedding (e control) (e target) (e.injective.ne hNe)
  let k : RegisterKeys v (Fintype.card I) := fun _ => zeroTrapPad
  let φ : Qubits (Fintype.card I) → Unit → ℂ := fun b _ => ψ (b ∘ e)
  let a' := a ∘ e.symm
  rw [← indexedCipherColumn_reindex e.symm, ← indexedCipherColumn_reindex e.symm]
  change encodeRegister v _ _ k φ ((Function.update a target (a target + a control)) ∘ e.symm) () =
    encodeRegister v _ _ k (fun b (_ : Unit) => ψ (Function.update (b ∘ e) target
      ((b ∘ e) control ^^ (b ∘ e) target))) a' ()
  rw [Function.update_comp_equiv]
  have hDec := physicalCNOTAt_factor s (Equiv.refl (Positions v)) k φ a' ()
  rw [registerCNOTKeys_zero] at hDec
  have hf : logicalCNOTAt s φ =
      fun b (_ : Unit) => ψ (Function.update (b ∘ e) target ((b ∘ e) control ^^ (b ∘ e) target)) := by
    funext b r
    unfold logicalCNOTAt φ
    rw [Function.update_comp_equiv]
    change ψ (Function.update (b ∘ e) (e.symm (e target)) (b (e control) ^^ b (e target))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [hf] at hDec
  unfold physicalCNOTAt at hDec
  have ha (i : I) : a' (e i) = a i := congrArg a (e.symm_apply_apply i)
  change encodeRegister v _ _ k φ (Function.update a' (s 1) (a' (e target) + a' (e control))) () = _ at hDec
  rw [ha target,ha control] at hDec
  change encodeRegister v _ _ k φ (Function.update a' (s 1) (a target + a control)) () = _
  exact hDec

end QSampVerif.TrapCode

namespace QSampVerif.Distillation

open QAlgorithms TrapCode PauliBinary
open scoped Classical Matrix

private abbrev Block (v : ℕ) := 3 * 7 ^ v

def lowerInputSecond {m : ℕ} (j : Fin m) : GadgetMemberEndpoint m := ((true,true,j),1)

/-- The logical CNOT decoration of one routed member at precisely the lower
input layer's two second-endpoint addresses. -/
noncomputable def decoratedRoutedMember {m : ℕ} (routeBit : Bool) (control target : Fin m)
    (b : GadgetMemberEndpoint m → Bool) : ℂ :=
  bareRoutedMember m routeBit false (Function.update b (lowerInputSecond target)
    (b (lowerInputSecond control) ^^ b (lowerInputSecond target)))

private theorem memberTerminalCnot_native {v m : ℕ} (control target : Fin m) (π : Equiv.Perm (Positions v))
    (a : GadgetMemberEndpoint m → Report v) :
    memberTerminalCnot control target (nativeGadgetMemberBasis π a) =
      nativeGadgetMemberBasis π (Function.update a (lowerInputSecond target)
        (a (lowerInputSecond target) + a (lowerInputSecond control))) := by
  funext p
  rcases p with ⟨⟨⟨input,lower,i⟩,side⟩,j⟩
  let ep : GadgetMemberEndpoint m := ((input,lower,i),side)
  have h : (input && lower && decide (side = 1) && decide (i = target)) = true ↔ ep = lowerInputSecond target := by
    simp [ep,lowerInputSecond,Bool.and_eq_true,and_assoc,and_left_comm,and_comm]
  by_cases he : ep = lowerInputSecond target
  · have hc := h.mpr he
    have hctrl : (((input,lower,control),side) : GadgetMemberEndpoint m) = lowerInputSecond control := by
      simpa [ep,lowerInputSecond] using congrArg (fun (e : GadgetMemberEndpoint m) => ((e.1.1,e.1.2.1,control),e.2)) he
    change _ = flatTrapReport ((Function.update a (lowerInputSecond target)
      (a (lowerInputSecond target) + a (lowerInputSecond control))) ep ∘ π) j
    simp only [memberTerminalCnot,if_pos hc]
    change flatTrapReport (a ep ∘ π) j + flatTrapReport (a (((input,lower,control),side)) ∘ π) j = _
    rw [he,hctrl,Function.update_self]
    rfl
  · change _ = flatTrapReport ((Function.update a (lowerInputSecond target)
      (a (lowerInputSecond target) + a (lowerInputSecond control))) ep ∘ π) j
    rw [Function.update_of_ne he]
    simp only [memberTerminalCnot,if_neg (fun hh => he (h.mp hh))]
    rfl

private theorem nativeGadgetMemberBasis_dot {v m : ℕ} (π : Equiv.Perm (Positions v))
    (z x : GadgetMemberEndpoint m → Report v) :
    nativeGadgetMemberBasis π z ⬝ᵥ nativeGadgetMemberBasis π x = ∑ e, z e ⬝ᵥ x e := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  exact Equiv.sum_comp ((finProdFinEquiv : Positions v ≃ Fin (Block v)).symm.trans π)
    (fun i => z e i * x e i)

private theorem sign_sum_slots {I : Type*} [Fintype I] (f : I → ZMod 2) : sign (∑ i, f i) = ∏ i, sign (f i) := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx,Finset.prod_insert hx,sign_add,ih]

/-- The actual ordered member following its terminal physical CNOT is
exactly the ordered, originally padded trap encoding of the corresponding
logical routed member and lower-input CNOT. -/
theorem indexedCipherColumn_decoratedRoutedMember {v m : ℕ} (routeBit : Bool)
    (control target : Fin m) (h : control ≠ target)
    (π : Equiv.Perm (Positions v)) (pads : GadgetMemberEndpoint m → Pad (Positions v))
    (a : GadgetMemberEndpoint m → Report v) :
    indexedCipherColumn π pads (decoratedRoutedMember routeBit control target) a =
      wordGadgetMemberPad (nativeGadgetMemberBasis π (fun e => (pads e).x))
        (nativeGadgetMemberBasis π (fun e => (pads e).z))
        (gadgetMemberPhysicalAmplitudes routeBit false ∘ memberTerminalCnot control target)
        (nativeGadgetMemberBasis π a) := by
  let b := fun e => rawZIndex π (pads e) (a e)
  have hNe : lowerInputSecond control ≠ lowerInputSecond target := by
    intro he
    exact h (congrArg (fun (e : GadgetMemberEndpoint m) => e.1.2.2) he)
  have hCnot := indexedCipherColumn_zero_cnot (v := v) (lowerInputSecond control) (lowerInputSecond target)
    hNe (bareRoutedMember m routeBit false) b
  unfold decoratedRoutedMember
  rw [indexedCipherColumn_removePads, ← hCnot, indexedCipherColumn_bareRoutedMember]
  let idπ := Equiv.refl (Positions v)
  have hPads : nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (pads e).x) =
      nativeGadgetMemberBasis idπ b := by funext x; rcases x with ⟨e,j⟩; rfl
  have hDot : nativeGadgetMemberBasis π (fun e => (pads e).z) ⬝ᵥ
      (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (pads e).x)) =
      ∑ e, (pads e).z ⬝ᵥ (a e + (pads e).x) := by
    have he : nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (pads e).x) =
        nativeGadgetMemberBasis π (fun e => a e + (pads e).x) := by funext x; rcases x with ⟨e,j⟩; rfl
    rw [he,nativeGadgetMemberBasis_dot]
  have hZero : nativeGadgetMemberBasis idπ (fun _ : GadgetMemberEndpoint m => (0 : Report v)) = 0 := by
    funext x
    rcases x with ⟨e,j⟩
    rfl
  simp only [wordGadgetMemberPad,Function.comp_apply,zeroTrapPad]
  rw [hDot,sign_sum_slots,hPads]
  change _ * (sign ((nativeGadgetMemberBasis idπ (fun _ : GadgetMemberEndpoint m => (0 : Report v))) ⬝ᵥ _) * _) = _
  dsimp only [idπ] at hZero ⊢
  simp only [hZero,zero_dotProduct,sign_zero,one_mul,add_zero,memberTerminalCnot_native]

end QSampVerif.Distillation
