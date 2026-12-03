import Theorems.Lem_QSampVerif_CCZRegisterPadTransport

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Classical

/-- Compose a Pauli in the clear trap layout with the existing physical pad,
conjugating the added masks into the packet's actual coordinates. -/
def absorbPacketFrame {v : ℕ} (π : Equiv.Perm (Positions v)) (p f : Pad (Positions v)) :
    Pad (Positions v) :=
  ⟨p.x + f.x ∘ π.symm, p.z + f.z ∘ π.symm⟩

private noncomputable def localPhase {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

private theorem absorbPacketFrame_index {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p f : Pad (Positions v)) (a : Report v) :
    rawZIndex (Equiv.refl _) f (rawZIndex π p a) = rawZIndex π (absorbPacketFrame π p f) a := by
  funext i
  simp [rawZIndex, absorbPacketFrame, Pi.add_apply, Function.comp_apply, add_assoc]

private theorem absorbPacketFrame_phase {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p f : Pad (Positions v)) (a : Report v) :
    localPhase p a * localPhase f (rawZIndex π p a) =
      PauliBinary.sign (p.z ⬝ᵥ (f.x ∘ π.symm)) * localPhase (absorbPacketFrame π p f) a := by
  let x := f.x ∘ π.symm
  let z := f.z ∘ π.symm
  let a₀ := a + p.x
  have hIndex : (a₀ + x) ∘ π = a₀ ∘ π + f.x := by
    funext i
    simp [x, Pi.add_apply, Function.comp_apply]
  have hDot : f.z ⬝ᵥ ((a₀ + x) ∘ π) = z ⬝ᵥ (a₀ + x) := by
    unfold dotProduct
    rw [← Equiv.sum_comp π (fun i => z i * (a₀ + x) i)]
    simp [z]
  have hZero (k : ZMod 2) : k+k=0 := (by decide : ∀ k : ZMod 2, k+k=0) k
  have hexp : p.z ⬝ᵥ a₀ + z ⬝ᵥ (a₀+x) = p.z ⬝ᵥ x + (p.z+z) ⬝ᵥ (a₀+x) := by
    calc
      _ = p.z ⬝ᵥ a₀ + (p.z ⬝ᵥ x + p.z ⬝ᵥ x) + z ⬝ᵥ (a₀+x) := by
        rw [hZero (p.z ⬝ᵥ x), add_zero]
      _ = _ := by
        rw [add_dotProduct, dotProduct_add p.z a₀ x]
        abel
  change PauliBinary.sign (p.z ⬝ᵥ a₀) * PauliBinary.sign (f.z ⬝ᵥ (a₀ ∘ π + f.x)) =
    PauliBinary.sign (p.z ⬝ᵥ x) * PauliBinary.sign ((p.z+z) ⬝ᵥ (a+(p.x+x)))
  rw [← hIndex, hDot, ← add_assoc, ← PauliBinary.sign_add, ← PauliBinary.sign_add]
  exact congrArg PauliBinary.sign hexp

private theorem sign_sum {I : Type*} [Fintype I] (x : I → ZMod 2) :
    PauliBinary.sign (∑ i, x i) = ∏ i, PauliBinary.sign (x i) := by
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro q s h ih
    rw [Finset.sum_insert h, Finset.prod_insert h, PauliBinary.sign_add, ih]

/-- Affine key update on every packet, for an arbitrary joint ciphertext
state. Any Pauli phase is global even in the presence of entanglement. -/
theorem applyPacketPads_absorbFrame {I Ref : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (key f : I → Pad (Positions v))
    (ψ : (I → Report v) → Ref → ℂ) (a : I → Report v) (r : Ref) :
    applyPacketPads π key (applyPacketPads (Equiv.refl _) f ψ) a r =
      PauliBinary.sign (∑ i, (key i).z ⬝ᵥ ((f i).x ∘ π.symm)) *
        applyPacketPads π (fun i => absorbPacketFrame π (key i) (f i)) ψ a r := by
  rw [sign_sum]
  change (∏ i, localPhase (key i) (a i)) *
      ((∏ i, localPhase (f i) (rawZIndex π (key i) (a i))) *
        ψ (fun i => rawZIndex (Equiv.refl _) (f i) (rawZIndex π (key i) (a i))) r) =
    (∏ i, PauliBinary.sign ((key i).z ⬝ᵥ ((f i).x ∘ π.symm))) *
      ((∏ i, localPhase (absorbPacketFrame π (key i) (f i)) (a i)) *
        ψ (fun i => rawZIndex π (absorbPacketFrame π (key i) (f i)) (a i)) r)
  simp only [absorbPacketFrame_index]
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [absorbPacketFrame_phase]

/-- The exact decoded output frame in H and controlled CNOT therefore moves
under the updated physical pad, including on faulty under-pad amplitudes. -/
theorem applyPacketPads_absorbLogicalFrame {I Ref : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (key : I → Pad (Positions v)) (f : I → Bool × Bool)
    (ψ : (I → Report v) → Ref → ℂ) (a : I → Report v) (r : Ref) :
    applyPacketPads π key (applyPacketPads (Equiv.refl _)
      (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩) ψ) a r =
      PauliBinary.sign (∑ i, (key i).z ⬝ᵥ logicalPhysicalMask π (f i).1) *
        applyPacketPads π (fun i => absorbLogicalFrame π (key i) (f i).1 (f i).2) ψ a r :=
  applyPacketPads_absorbFrame π key (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩) ψ a r

end QSampVerif.TrapCode
