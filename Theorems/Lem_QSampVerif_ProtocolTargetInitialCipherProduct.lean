import Theorems.Lem_QSampVerif_ProtocolTargetNativeClearHistory
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInvariant
import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalPadInput

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

theorem targetTensorPad_mulVec_product {A B : Type*} [Fintype A] [Fintype B]
    (L : Matrix A A ℂ) (R : Matrix B B ℂ) (u : A → ℂ) (v : B → ℂ) (a : A) (b : B) :
    ((L ⊗ₖ R) *ᵥ (fun x : A × B => u x.1 * v x.2)) (a,b) = (L *ᵥ u) a * (R *ᵥ v) b := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ac_rfl

/-- Preparing the independently keyed original unopened resources is
the pointwise product of their physical ciphertext columns in the
chronological whole-gate basis. -/
theorem targetGateFuturePad_clear_succ {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (order : ℕ → Fin 3 → Bool) (i h : ℕ)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i (h+1))
    (x : targetGateFutureBasis v lam C i (h+1)) :
    (targetGateFuturePad π split tracks b i (h+1) p *ᵥ targetClearGateFuture v lam C order i (h+1)) x =
      (targetGateFreshPad π split tracks b i p.1 *ᵥ targetClearGateFresh v lam C order i) x.1 *
      (targetGateFuturePad π split tracks b (i+1) h p.2 *ᵥ targetClearGateFuture v lam C order (i+1) h) x.2 := by
  exact targetTensorPad_mulVec_product _ _ _ _ x.1 x.2

/-- Before the first literal target read, the chronological pad acts on
the original initialized live packets, on the actual unopened key
tape, and on the same carried reference factor. -/
theorem targetChronologicalInitialPad_clearProduct {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (T : Matrix R R ℂ) (order : ℕ → Fin 3 → Bool) (ξ : R → ℂ) :
    let n := Last lam C
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let χ : B 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore ξ) ∘ E
    ∀ x : B 0,
      (targetChronologicalPad hOut π split tracks b T p 0 *ᵥ χ) x =
        (∏ q : Fin (Width lam C), cipherBasis v π (padComponents _ (p.1 q)) false ((E x).1 q)) *
        ((targetGateFuturePad π split tracks b 0 n p.2 *ᵥ targetClearGateFuture v lam C order 0 n) (E x).2.1 *
          (T *ᵥ ξ) (E x).2.2) := by
  intro n B E χ x
  have hB : targetChronologicalPad hOut π split tracks b T p 0 =
      (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 ()).submatrix E E :=
    targetChronologicalPad_gateAt hOut π split tracks b T p 0 (Nat.zero_le n) 0 rfl
  have hClear : χ ∘ E.symm = targetClearGateState v lam C order 0 ξ := by
    funext y
    change targetClearLoadedGate order 0 (targetClearInitialCore ξ) (E (E.symm y)) = _
    rw [E.apply_symm_apply]
    exact congrFun (targetClearInitialCore_loaded (v := v) (lam := lam) (C := C) (R := R) order ξ) y
  let live (a : RegisterBasis v (Width lam C)) :=
    encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun y (_ : Unit) => targetLogicalStateAt lam C 0 y) a ()
  let keys := padComponents (Positions v) ∘ p.1
  let fresh := targetGateFuturePad π split tracks b 0 n p.2
  let resource := targetClearGateFuture v lam C order 0 n
  have hLive (a : RegisterBasis v (Width lam C)) :
      (packetBankPadMatrix π keys *ᵥ live) a = ∏ q : Fin (Width lam C), cipherBasis v π (keys q) false (a q) := by
    rw [packetBankPadMatrix_mulVec]
    change applyRegisterPads π keys (fun x (_ : Unit) => live x) a () = _
    have hState : (fun x (_ : Unit) => live x) =
        fun x (_ : Unit) => encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (fun y (_ : Unit) => targetLogicalStateAt lam C 0 y) x () := rfl
    rw [hState,applyRegisterPads_encodeRegister]
    simp only [targetLogicalStateAt_zero]
    exact targetInitialEncoded_product π keys a
  have hTransport := congrFun (Matrix.submatrix_mulVec_equiv
    (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 ()) χ E E) x
  rw [hB]
  refine hTransport.trans ?_
  change (targetGateBoundaryPad π split tracks b 0 T p.1 p.2 () *ᵥ (χ ∘ E.symm)) (E x) = _
  rw [hClear]
  change ((packetBankPadMatrix π keys ⊗ₖ (fresh ⊗ₖ T)) *ᵥ
    (fun a : TargetGateBoundaryBasis v lam C R 0 => live a.1 * (resource a.2.1 * ξ a.2.2))) (E x) = _
  have hProduct := targetTensorPad_mulVec_product (packetBankPadMatrix π keys) (fresh ⊗ₖ T) live
    (fun a => resource a.1 * ξ a.2) (E x).1 (E x).2
  change _ = (packetBankPadMatrix π keys *ᵥ live) (E x).1 *
    (((fresh ⊗ₖ T) *ᵥ (fun a => resource a.1 * ξ a.2)) (E x).2) at hProduct
  refine hProduct.trans ?_
  exact congrArg₂ (· * ·) (hLive (E x).1)
    (targetTensorPad_mulVec_product fresh T resource ξ (E x).2.1 (E x).2.2)

/-- The original pair of H packet pads encrypts precisely the prepared
Hadamard resource column in its two chronological endpoint slots. -/
theorem targetHadamardFreshPad_originalColumn {v : ℕ} (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (x : BellRecord v) :
    (packetPairPadMatrix v π p q *ᵥ
      (fun a : BellRecord v => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2)) x =
      encryptedHadamardResource v π p q x.1 x.2 := by
  unfold packetPairPadMatrix
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [encryptedHadamardResource,encryptPair,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,add_zero,
    Equiv.coe_refl,Function.comp_id,one_mul]
  rfl

/-- The original verified Section 10 magic triple is the first
factor of the independently keyed fresh CCZ state. -/
theorem targetCCZGateFreshPad_clear_product {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : TargetCCZPhysicalFreshPads v) (order : Fin 3 → Bool) (x : TargetCCZGateFreshBasis v) :
    (targetCCZGateFreshPad π p *ᵥ targetClearCCZFresh order) x =
      authenticatedMagicColumn π (padComponents _ ∘ p.1) x.1 *
      (packetBankPadMatrix π (padComponents _ ∘ p.2) *ᵥ targetClearCCZAux order) x.2 := by
  have h := targetTensorPad_mulVec_product (packetBankPadMatrix π (padComponents _ ∘ p.1))
    (packetBankPadMatrix π (padComponents _ ∘ p.2))
    (authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)) (targetClearCCZAux order) x.1 x.2
  change _ = _ at h
  refine h.trans ?_
  apply congrArg (· * (packetBankPadMatrix π (padComponents _ ∘ p.2) *ᵥ targetClearCCZAux order) x.2)
  rw [packetBankPadMatrix_mulVec]
  change applyRegisterPads π (padComponents _ ∘ p.1)
      (fun a (_ : Unit) => encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
        (fun y (_ : Unit) => (CCZInjection.magicState (y 0,y 1,y 2) : ℂ)) a ()) x.1 () = _
  rw [applyRegisterPads_encodeRegister]
  rfl

private theorem targetClearGateFresh_eq_of_cczOrders (v lam : ℕ) (C : TargetCircuit)
    (left right : ℕ → Fin 3 → Bool)
    (h : ∀ i : TargetCCZIndex lam C, left i.val.val = right i.val.val) (i : ℕ) :
    targetClearGateFresh v lam C left i = targetClearGateFresh v lam C right i := by
  change @Eq (targetGateFreshBasisAt v (compiledTargetWord lam C)[i]? → ℂ)
    (targetClearGateFreshAt v (left i) (compiledTargetWord lam C)[i]?)
    (targetClearGateFreshAt v (right i) (compiledTargetWord lam C)[i]?)
  generalize hGate : (compiledTargetWord lam C)[i]? = g
  cases g with
  | none => rfl
  | some g =>
    cases g with
    | h q => rfl
    | ccz a b c =>
      obtain ⟨hi,hAt⟩ := List.getElem?_eq_some_iff.mp hGate
      let k : Fin (Last lam C) := ⟨i,hi⟩
      have hGate' : (compiledTargetWord lam C)[k] = .ccz a b c := hAt
      have hTag : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[k] = false := by
        simp [hGate',PhysicalEmitter.gateTag]
      have hOrder : left i = right i := h ⟨k,hTag⟩
      rw [hOrder]

private theorem targetClearGateFuture_eq_of_cczOrders (v lam : ℕ) (C : TargetCircuit)
    (left right : ℕ → Fin 3 → Bool)
    (h : ∀ i : TargetCCZIndex lam C, left i.val.val = right i.val.val) (i n : ℕ) :
    targetClearGateFuture v lam C left i n = targetClearGateFuture v lam C right i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [targetClearGateFuture,targetClearGateFresh_eq_of_cczOrders v lam C left right h i,ih (i+1)]

/-- The loaded target ket at the first original read, before applying
the common ciphertext operator. -/
noncomputable def TargetPhysicalPadInput.initialCipherColumn {v lam : ℕ} {C : TargetCircuit}
    {R : Type} [Fintype R] (input : TargetPhysicalPadInput v lam C)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (T : Matrix R R ℂ) (ξ : R → ℂ) :
    targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ :=
  let e := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
  let order (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
  targetChronologicalPad hOut π split tracks b T (input.tape π split tracks b) 0 *ᵥ
    (targetClearLoadedGate order 0 (targetClearInitialCore ξ) ∘ e)

/-- The exact padded initial target column depends on the physically
indexed keys and the original CCZ order. Later strict readouts produce
the same column for every refinement of those original inputs. -/
theorem TargetPhysicalPadInput.initialColumn_eq_of_cczOrders {v lam : ℕ} {C : TargetCircuit}
    {R : Type} [Fintype R] (input : TargetPhysicalPadInput v lam C)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : TargetPadRefinement lam C)
    (hOrders : ∀ i : TargetCCZIndex lam C, left.order i.val = right.order i.val)
    (T : Matrix R R ℂ) (ξ : R → ℂ) :
    input.initialCipherColumn hOut π split tracks left T ξ =
      input.initialCipherColumn hOut π split tracks right T ξ := by
  let E := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
  let orders (b : TargetPadRefinement lam C) (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
  have hOrders' (i : TargetCCZIndex lam C) : orders left i.val.val = orders right i.val.val := by
    simp only [orders,dif_pos i.val.isLt]
    exact hOrders i
  have hClear : targetClearLoadedGate (v := v) (lam := lam) (C := C) (orders left) 0 (targetClearInitialCore ξ) =
      targetClearLoadedGate (v := v) (lam := lam) (C := C) (orders right) 0 (targetClearInitialCore ξ) := by
    rw [targetClearInitialCore_loaded,targetClearInitialCore_loaded]
    funext x
    simp only [targetClearGateState,targetClearGateFuture_eq_of_cczOrders v lam C (orders left) (orders right) hOrders']
  have hPad := targetChronologicalPad_initial_refinementEquiv hOut π split tracks left right T (input.tape π split tracks left)
  rw [input.tape_refinement π π split tracks left right] at hPad
  exact congrArg₂ (fun M f => M *ᵥ (f ∘ E)) hPad hClear

end QSampVerif
