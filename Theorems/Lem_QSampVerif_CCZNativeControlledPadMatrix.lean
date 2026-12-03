import Theorems.Lem_QSampVerif_CCZNativeLoadedPadMatrices

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

private theorem kronecker_assoc_mulVec {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (S : Matrix C C ℂ)
    (φ : (A × B) × C → ℂ) (a : A) (b : B) (c : C) :
    (((P ⊗ₖ Q) ⊗ₖ S) *ᵥ φ) ((a,b),c) =
      ((P ⊗ₖ (Q ⊗ₖ S)) *ᵥ (fun z => φ ((z.1,z.2.1),z.2.2))) (a,b,c) := by
  let E := Equiv.prodAssoc A B C
  let K := (P ⊗ₖ Q) ⊗ₖ S
  have h : K.submatrix E.symm E.symm = P ⊗ₖ (Q ⊗ₖ S) := Matrix.kronecker_assoc' P Q S
  rw [← h]
  exact (congrFun (Matrix.submatrix_mulVec_equiv K (fun z => φ (E.symm z)) E.symm E.symm)
    ((a,b,c) : A × B × C)).symm

private theorem complementBankPadMatrix_tensor_mulVec {I Ref : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ref] (j : Fin 2 ↪ I)
    (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : {i : I // i ∉ Set.range j} → Pad (Positions v)) (F : Matrix Ref Ref ℂ)
    (φ : ({i : I // i ∉ Set.range j} → Report v) × Ref → ℂ)
    (a : {i : I // i ∉ Set.range j} → Report v) (r : Ref) :
    ((packetBankPadMatrix π p ⊗ₖ F) *ᵥ φ) (a,r) =
      applyPacketPads π p (fun x t => (F *ᵥ (fun y => φ (x,y))) t) a r := by
  change (∑ z : ({i : I // i ∉ Set.range j} → Report v) × Ref,
    (packetBankPadMatrix π p ⊗ₖ F) (a,r) z * φ z) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, packetBankPadMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => rawZIndex π (p i) (a i))]
  · simp only [if_true, mul_assoc, ← Finset.mul_sum]
    rfl
  · intro x _ h
    simp only [h, if_false, zero_mul, Finset.sum_const_zero]
  · simp

private abbrev ControlledOther {n : ℕ} (select : Fin 2 ↪ Fin n) :=
  {i : Fin n // i ∉ Set.range select}

/-- Route exactly the sixteen native measured packets, keeping the four
loaded output pads and all unselected working and reference packets. -/
theorem nativeControlledPadMatrix_route {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v))
    (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ)
    (hk : packetData p q ∘ controlledInputSites split tr = keys ∘ select)
    (φ : LoadedControlledBasis v (n := n) split tr Ref → ℂ)
    (w : Fin 8 → BellRecord v) (s : LoadedControlledSurvivors v select Ref) :
    let slot := controlledInputSites split tr
    let resource := fun j : BellResourceSite slot => packetData p q j.1
    let P := loadedControlledPreparation v select split tr Ref
    let Q₀ := (packetBankPadMatrix π resource ⊗ₖ packetBankPadMatrix π output) ⊗ₖ
      (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π output ⊗ₖ
      (packetBankPadMatrix π (fun i : ControlledOther select => keys i.1) ⊗ₖ T)
    (P *ᵥ (Q₀ *ᵥ φ)) (w,s) = encryptBellPackets v 8 π p q
      (fun x => Q₁ *ᵥ (fun y => (P *ᵥ φ) (x,y))) w s := by
  dsimp only
  let resource := fun j : BellResourceSite (controlledInputSites split tr) => packetData p q j.1
  let P := loadedControlledPreparation v select split tr Ref
  let R := packetBankPadMatrix π resource
  let B := packetBankPadMatrix π output
  let S := packetBankPadMatrix π keys ⊗ₖ T
  let S' := packetBankPadMatrix π (fun i : ControlledOther select => keys i.1) ⊗ₖ T
  let ψ : LoadedControlledBasis v (n := n) split tr Ref → ℂ :=
    fun x => (T *ᵥ fun r => φ (x.1,x.2.1,r)) x.2.2
  have h0 : (((R ⊗ₖ B) ⊗ₖ S) *ᵥ φ) =
      fun x : LoadedControlledBasis v (n := n) split tr Ref =>
        applyPacketPads π resource (fun u (_ : Unit) =>
          applyPacketPads π output (fun y (_ : Unit) =>
            applyRegisterPads π keys (fun z r => ψ ((u,y),z,r)) x.2.1 x.2.2) x.1.2 ()) x.1.1 () := by
    funext ⟨⟨a,b⟩,c,r⟩
    rw [kronecker_assoc_mulVec]
    let f : (BellResourceSite (controlledInputSites split tr) → Report v) × (RegisterBasis v 4 × (RegisterBasis v n × Ref)) → ℂ :=
      fun z => φ ((z.1,z.2.1),z.2.2)
    have hr := complementBankPadMatrix_tensor_mulVec (controlledInputSites split tr) v π resource (B ⊗ₖ S) f a (b,c,r)
    change ((R ⊗ₖ (B ⊗ₖ S)) *ᵥ f) (a,b,c,r) = _
    dsimp only [R]
    rw [hr]
    dsimp only [B,S,f]
    simp only [applyPacketPads]
    rw [registerPads_tensor_mulVec]
    simp only [applyRegisterPads, applyPacketPads]
    rw [registerPads_tensor_mulVec]
    rfl
  have h1 (x : Fin 8 → BellRecord v) (t : LoadedControlledSurvivors v select Ref) :
      ((B ⊗ₖ S') *ᵥ (fun y => (P *ᵥ φ) (x,y))) t =
        let packet := packetData (fun j => (x j).1) (fun j => (x j).2)
        applyPacketPads π output (fun y (_ : Unit) =>
          applyPacketPads π (fun j : ControlledOther select => keys j.1)
            (fun u r => ψ ((fun j => packet j.1,y),
              (selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,u),r))
            t.2.1 t.2.2) t.1 () := by
    obtain ⟨a,b,r⟩ := t
    simp_rw [P, loadedControlledPreparation_apply]
    dsimp only [B]
    rw [registerPads_tensor_mulVec]
    let packet := packetData (fun j => (x j).1) (fun j => (x j).2)
    let ψ₀ := fun (y : RegisterBasis v 4) (z : (ControlledOther select → Report v) × Ref) =>
      φ ((fun j => packet j.1,y),
        (selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,z.1), z.2)
    have hBank (y : RegisterBasis v 4) (u : ControlledOther select → Report v) (t : Ref) :=
      complementBankPadMatrix_tensor_mulVec select v π (fun j => keys j.1) T (ψ₀ y) u t
    change applyRegisterPads π output (fun y t => (S' *ᵥ ψ₀ y) t) a (b,r) = _
    dsimp only [S']
    simp_rw [hBank]
    rfl
  change (P *ᵥ (((R ⊗ₖ B) ⊗ₖ S) *ᵥ φ)) (w,s) = _
  rw [h0]
  have ht := loadedControlledPreparation_pad_routing v select split tr π p q output keys hk ψ w s
  dsimp only at ht
  refine ht.trans ?_
  congr 1
  funext x a
  exact (h1 x a).symm

/-- The concrete controlled read transports the exact two-bank ciphertext
pads to the actual Bell read word and all four surviving output endpoints. -/
theorem nativeLoadedControlled_clearPadMatrix_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v))
    (keys : RegisterKeys v n) (T : Matrix Ref Ref ℂ)
    (hk : packetData p q ∘ controlledInputSites split tr = keys ∘ select) :
    let slot := controlledInputSites split tr
    let resource := fun j : BellResourceSite slot => packetData p q j.1
    let P := loadedControlledPreparation v select split tr Ref
    let Q₀ := (packetBankPadMatrix π resource ⊗ₖ packetBankPadMatrix π output) ⊗ₖ
      (packetBankPadMatrix π keys ⊗ₖ T)
    let Q₁ := packetBankPadMatrix π output ⊗ₖ
      (packetBankPadMatrix π (fun i : ControlledOther select => keys i.1) ⊗ₖ T)
    let phase := ∑ j, let k := (cnotPadUpdate (p j) (q j)).1; k.x ⬝ᵥ k.z
    preparePhysicalBellRead v 8 (Equiv.refl _) P * Q₀ =
      PauliBinary.sign phase •
        ((wordPadMatrix (physicalBellWordPad v 8 p q) ⊗ₖ Q₁) * preparePhysicalBellRead v 8 π P) := by
  dsimp only
  apply nativeBell_clearPadMatrix_transport
  exact nativeControlledPadMatrix_route v select split tr π p q output keys T hk

end QSampVerif.CCZInjection
