import Theorems.Lem_QSampVerif_DistillationHonestTree
import Theorems.Lem_QSampVerif_DistillationTerminalCNOT
import Theorems.Lem_QSampVerif_DistillationCiphertextTree

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Block (v : ℕ) := 3 * 7 ^ v
private abbrev Key (n : ℕ) := Word n × Word n

/-- A parallel layer of disjoint CNOTs, with its source-target pairing and
its set of target wires. -/
structure CNOTLayer (n : ℕ) where
  pairing : Equiv.Perm (Fin n)
  pairing_twice : ∀ i, pairing (pairing i) = i
  target : Fin n → Bool
  separation : ∀ i, target i = true → target (pairing i) = false

/-- The binary pullback of the layer on the computational basis. -/
def CNOTLayer.pullback {n : ℕ} (L : CNOTLayer n) (x : Word n) : Word n :=
  fun i => x i + if L.target i then x (L.pairing i) else 0

private theorem binary_add_cancel (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ a : ZMod 2, a + a = 0) a

private theorem CNOTLayer.pullback_involutive {n : ℕ} (L : CNOTLayer n) (x : Word n) :
    L.pullback (L.pullback x) = x := by
  funext j
  by_cases h : L.target j = true
  · have hz := L.separation j h
    simp [CNOTLayer.pullback, h, hz, add_assoc, binary_add_cancel]
  · simp [CNOTLayer.pullback, h]

private theorem CNOTLayer.pullback_add {n : ℕ} (L : CNOTLayer n) (a b : Word n) :
    L.pullback (a + b) = L.pullback a + L.pullback b := by
  funext j
  by_cases h : L.target j = true
  · simp [CNOTLayer.pullback, h]
    abel
  · simp [CNOTLayer.pullback, h]

private def CNOTLayer.transpose {n : ℕ} (L : CNOTLayer n) : CNOTLayer n :=
  ⟨L.pairing, L.pairing_twice, fun i => L.target (L.pairing i), fun i hi => by
    rw [L.pairing_twice]
    simpa only [L.pairing_twice] using L.separation (L.pairing i) hi⟩

private theorem CNOTLayer.dot_transport {n : ℕ} (L : CNOTLayer n) (x z : Word n) :
    z ⬝ᵥ L.pullback x = L.transpose.pullback z ⬝ᵥ x := by
  unfold dotProduct CNOTLayer.pullback
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  have he := Equiv.sum_comp L.pairing (fun i =>
    (if L.target (L.pairing i) then z (L.pairing i) else 0) * x i)
  simp only [L.pairing_twice, mul_ite, ite_mul, zero_mul, mul_zero] at he ⊢
  simpa only [CNOTLayer.transpose, mul_comm] using he

/-- The original two mask arrays undergo a bijection with the usual reversed
CNOT controls on their phase masks. -/
def CNOTLayer.padUpdate {n : ℕ} (L : CNOTLayer n) : Equiv.Perm (Key n) where
  toFun k := (L.pullback k.1, L.transpose.pullback k.2)
  invFun k := (L.pullback k.1, L.transpose.pullback k.2)
  left_inv _ := Prod.ext (L.pullback_involutive _) (L.transpose.pullback_involutive _)
  right_inv _ := Prod.ext (L.pullback_involutive _) (L.transpose.pullback_involutive _)

private def CNOTLayer.basis {n : ℕ} (L : CNOTLayer n) : Equiv.Perm (Word n) :=
  ⟨L.pullback,L.pullback,L.pullback_involutive,L.pullback_involutive⟩

/-- The public layer itself, acting on every live word and leaving all memory
coordinates unchanged. -/
def CNOTLayer.matrix {n : ℕ} (L : CNOTLayer n) (S : Type*) [DecidableEq S] :
    Matrix (Word n × S) (Word n × S) ℂ :=
  Equiv.Perm.permMatrix ℂ (L.basis.prodCongr (Equiv.refl S))

theorem CNOTLayer.matrix_isometry {n : ℕ} (L : CNOTLayer n) (S : Type*) [Fintype S] [DecidableEq S] :
    (L.matrix S)ᴴ * L.matrix S = 1 := by
  unfold CNOTLayer.matrix
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- The physical layer applies the update to the retained pad on an arbitrary
entangled state, including an arbitrary auxiliary system. -/
theorem CNOTLayer.matrix_rootPad {n : ℕ} (L : CNOTLayer n) {S : Type*} [Fintype S] [DecidableEq S]
    (p : Key n) (ψ : Word n × S → ℂ) :
    L.matrix S *ᵥ rootPad p ψ = rootPad (L.padUpdate p) (L.matrix S *ᵥ ψ) := by
  unfold CNOTLayer.matrix
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  funext x
  have hArgs : L.pullback x.1 + p.1 = L.pullback (x.1 + L.pullback p.1) := by
    rw [L.pullback_add, L.pullback_involutive]
  change PauliBinary.sign (p.2 ⬝ᵥ (L.pullback x.1 + p.1)) * ψ (L.pullback x.1 + p.1,x.2) =
    PauliBinary.sign (L.transpose.pullback p.2 ⬝ᵥ (x.1 + L.pullback p.1)) *
      ψ (L.pullback (x.1 + L.pullback p.1),x.2)
  rw [hArgs, L.dot_transport]

theorem CNOTLayer.wordPad {n : ℕ} (L : CNOTLayer n) (p : Key n) (ψ : Word n → ℂ) :
    (wordPadMatrix p *ᵥ ψ) ∘ L.pullback = wordPadMatrix (L.padUpdate p) *ᵥ (ψ ∘ L.pullback) := by
  funext x
  simp only [Function.comp_apply, wordPadMatrix_apply]
  have hArgs : L.pullback x + p.1 = L.pullback (x + L.pullback p.1) := by
    rw [L.pullback_add, L.pullback_involutive]
  change PauliBinary.sign (p.2 ⬝ᵥ (L.pullback x + p.1)) * ψ (L.pullback x + p.1) =
    PauliBinary.sign (L.transpose.pullback p.2 ⬝ᵥ (x + L.pullback p.1)) *
      ψ (L.pullback (x + L.pullback p.1))
  rw [hArgs, L.dot_transport]

theorem CNOTLayer.weight_pullback {n : ℕ} (L : CNOTLayer n) (ψ : Word n → ℂ) :
    vectorWeight (ψ ∘ L.pullback) = vectorWeight ψ :=
  Equiv.sum_comp L.basis (fun x => ‖ψ x‖ ^ 2)

/-- A public terminal CNOT layer preserves a ciphertext-level component, with
the exact updated key and a conjugated, still contractive residual. -/
theorem CNOTLayer.after_outer {n : ℕ} (L : CNOTLayer n) {S : Type*} [Fintype S] [DecidableEq S]
    (p : Key n) (ψ : Word n × S → ℂ) (A : Matrix (Word n × S) (Word n × S) ℂ)
    (hA : IsKrausContraction A) :
    let U := L.matrix S
    let Aout := U * A * Uᴴ
    U *ᵥ (A *ᵥ rootPad p ψ) =
      Aout *ᵥ rootPad (L.padUpdate p) (U *ᵥ ψ) ∧ IsKrausContraction Aout := by
  dsimp only
  let U := L.matrix S
  let Aout := U * A * Uᴴ
  have hU := L.matrix_isometry S
  refine ⟨?_, IsKrausContraction.mul _ _ (IsKrausContraction.mul _ _ hU.le hA) ?_⟩
  · rw [← L.matrix_rootPad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (U * A) *ᵥ rootPad p ψ = (Aout * U) *ᵥ rootPad p ψ
    have he : Aout * U = U * A := by
      dsimp only [Aout]
      rw [Matrix.mul_assoc (U * A), hU, Matrix.mul_one]
    rw [he]
  · unfold IsKrausContraction
    rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm.mp hU]

private def gadgetEndpointIndexSwap {m : ℕ} (a b : Fin m) : Equiv.Perm (GadgetEndpoint m) :=
  (((Equiv.refl Bool).prodCongr ((Equiv.refl Bool).prodCongr ((Equiv.refl Bool).prodCongr (Equiv.swap a b))))).prodCongr
    (Equiv.refl (Fin 2))

private theorem gadgetEndpointIndexSwap_twice {m : ℕ} (a b : Fin m) (x : GadgetEndpoint m) :
    gadgetEndpointIndexSwap a b (gadgetEndpointIndexSwap a b x) = x := by
  rcases x with ⟨⟨member, input, lower, i⟩, side⟩
  simp [gadgetEndpointIndexSwap]

private def lowerTarget {m : ℕ} (tgt : Fin m) (x : GadgetEndpoint m) : Bool :=
  x.1.2.1 && x.1.2.2.1 && decide (x.2 = 1) && decide (x.1.2.2.2 = tgt)

/-- Section 8's final CNOT on each member's lower input track, at its public
second endpoints. Only the selected target positions are modified. -/
def gadgetTerminalLowerCNOT {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) : CNOTLayer w where
  pairing := (layout.symm.trans ((gadgetEndpointIndexSwap ctrl tgt).prodCongr (Equiv.refl _))).trans layout
  pairing_twice j := by
    obtain ⟨⟨e,k⟩,rfl⟩ := layout.surjective j
    simp [gadgetEndpointIndexSwap_twice]
  target := fun j => lowerTarget tgt (layout.symm j).1
  separation j hj := by
    obtain ⟨⟨⟨⟨member,input,lower,i⟩,side⟩,k⟩,rfl⟩ := layout.surjective j
    simp only [Equiv.symm_apply_apply] at hj
    have hi : i = tgt := by
      simp [lowerTarget] at hj
      tauto
    subst i
    simp [lowerTarget, gadgetEndpointIndexSwap, h]

/-- The literal update of every lower input-layer target block is the aligned
bitwise CNOT from its companion control block, in either gadget member. -/
theorem gadgetTerminalLowerCNOT_target {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) (x : Word w) (member : Bool) (j : Fin (Block v)) :
    (gadgetTerminalLowerCNOT layout ctrl tgt h).pullback x (layout (((member,true,true,tgt),1),j)) =
      x (layout (((member,true,true,tgt),1),j)) + x (layout (((member,true,true,ctrl),1),j)) := by
  simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, lowerTarget, gadgetEndpointIndexSwap]

/-- The terminal decoration acts separately on each member at its original
physical endpoint addresses. -/
theorem gadgetTerminalLowerCNOT_at {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) (x : Word w) (member input lower : Bool) (i : Fin m)
    (side : Fin 2) (j : Fin (Block v)) :
    (gadgetTerminalLowerCNOT layout ctrl tgt h).pullback x (layout (((member,input,lower,i),side),j)) =
      if input && lower && decide (side = 1) && decide (i = tgt) then
        x (layout (((member,input,lower,i),side),j)) + x (layout (((member,input,lower,ctrl),side),j))
      else x (layout (((member,input,lower,i),side),j)) := by
  by_cases hi : i = tgt
  · subst i
    cases input <;> cases lower <;> fin_cases side <;>
      simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, lowerTarget, gadgetEndpointIndexSwap]
  · simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, lowerTarget, hi]

/-- The map is performed through the same secret within-endpoint permutation
simultaneously on the control and target, so the public layer is unchanged. -/
theorem gadgetTerminalLowerCNOT_permuteEndpoints {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (π : Equiv.Perm (Fin (Block v)))
    (ctrl tgt : Fin m) (h : ctrl ≠ tgt) (x : Word w) :
    (gadgetTerminalLowerCNOT (gadgetPermuteEndpoints layout π) ctrl tgt h).pullback x =
      (gadgetTerminalLowerCNOT layout ctrl tgt h).pullback x := by
  funext j
  obtain ⟨⟨e,k⟩,rfl⟩ := layout.surjective j
  simp [CNOTLayer.pullback, gadgetTerminalLowerCNOT, gadgetPermuteEndpoints]

/-- An honest controlled-CNOT tree accepts with probability one and returns
the bare teleportation network with the required lower-track gate applied. -/
theorem honestGadgetTree_terminalCNOT {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret : Bool)
    (ctrl tgt : Fin m) (hDistinct : ctrl ≠ tgt) (h : ℕ) :
    let C := (gadgetTerminalLowerCNOT layout ctrl tgt hDistinct).pullback
    let target := gadgetWholePairPhysicalAmplitudes layout secret false ∘ C
    let out := fun r => rawGadgetTreeRoot layout secret false (honestTree w h) r ∘ C
    (∑ r : TreeReports w h, vectorWeight (out r)) = 1 ∧
      ∀ x y, (∑ r : TreeReports w h, out r x * star (out r y)) = target x * star (target y) := by
  dsimp only
  let L := gadgetTerminalLowerCNOT layout ctrl tgt hDistinct
  let out := rawGadgetTreeRoot layout secret false (honestTree w h)
  obtain ⟨hMass,hDyad⟩ := honestGadgetTree_physical layout secret false h
  refine ⟨?_, fun x y => hDyad (L.pullback x) (L.pullback y)⟩
  change (∑ r, vectorWeight (out r ∘ L.pullback)) = 1
  simp only [L.weight_pullback]
  exact hMass

end QSampVerif.Distillation
