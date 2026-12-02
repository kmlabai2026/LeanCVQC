import Theorems.Lem_QSampVerif_TrapCodeHomomorphism

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- A logical Pauli in the convention X^x Z^z, acting on a state with arbitrary reference. -/
noncomputable def logicalFrame {Ref : Type*} (x z : Bool) (ψ : Bool → Ref → ℂ)
    (a : Bool) (r : Ref) : ℂ :=
  (if z && xor a x then -1 else 1) * ψ (xor a x) r

/-- Apply a Pauli mask to every data coordinate and none of the traps. -/
def dataMask {ι : Type*} (b : Bool) : Block ι :=
  fun j => if j.1 = 0 ∧ b = true then 1 else 0

/-- Move the logical-frame mask into its corresponding physical ciphertext coordinates. -/
def logicalPhysicalMask {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (b : Bool) : Block ι :=
  dataMask b ∘ π.symm

/-- Update only the physical data positions of the trap-code key. -/
def absorbLogicalFrame {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (p : Pad (Fin 3 × ι)) (x z : Bool) : Pad (Fin 3 × ι) :=
  ⟨p.x + logicalPhysicalMask π x, p.z + logicalPhysicalMask π z⟩

private theorem encodeWithTraps_coset {Ref : Type*} (v : ℕ)
    (ψ : Bool → Ref → ℂ) (a : Block (Fin (7 ^ v))) (r : Ref) :
    encodeWithTraps v ψ a r =
      if zeroTraps a ∧ dataPart a ∈ binDual (Steane.checks v) then
        plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          ψ (CSS.logicalParity (dataPart a)) r else 0 := by
  unfold encodeWithTraps
  by_cases ht : zeroTraps a
  · by_cases hc : dataPart a ∈ binDual (Steane.checks v)
    · simp only [ht, hc, true_and, if_true, CSS.logicalState_amplitude, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, mul_assoc]
    · simp [ht, hc, CSS.logicalState_amplitude]
  · simp [ht]

private theorem zeroTraps_add_dataMask {ι : Type*} (a : Block ι) (x : Bool) :
    zeroTraps (a + dataMask x) ↔ zeroTraps a := by
  simp [zeroTraps, dataMask]

private theorem dataPart_add_dataMask {ι : Type*} (a : Block ι) (x : Bool) :
    dataPart (a + dataMask x) = dataPart a + (fun _ => if x then 1 else 0) := by
  funext i
  simp [dataPart, dataMask]

private theorem dataMask_dual (v : ℕ) (a : Block (Fin (7 ^ v))) (x : Bool) :
    dataPart (a + dataMask x) ∈ binDual (Steane.checks v) ↔
      dataPart a ∈ binDual (Steane.checks v) := by
  rw [dataPart_add_dataMask]
  cases x
  · simp only [Bool.false_eq_true, if_false, ← Pi.zero_def, add_zero]
  · exact (binDual (Steane.checks v)).add_mem_iff_left (Steane.allOnes_is_logical v).1

private theorem logicalParity_add_uniform (v : ℕ)
    (a : BinaryWord (Fin (7 ^ v))) (x : Bool) :
    CSS.logicalParity (a + fun _ => if x then 1 else 0) = xor (CSS.logicalParity a) x := by
  cases x
  · simp only [Bool.false_eq_true, if_false, ← Pi.zero_def, add_zero, Bool.xor_false]
  · have h (s : ZMod 2) : decide (s + 1 = 1) = xor (decide (s = 1)) true := by decide +revert
    change decide ((∑ i : Fin (7 ^ v), (a + (fun _ => 1 : BinaryWord (Fin (7 ^ v)))) i) = 1) =
      xor (decide ((∑ i, a i) = 1)) true
    simpa [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_pow,
      show (7 : ZMod 2) = 1 by decide] using h (∑ i, a i)

private theorem dataMask_dot {ι : Type*} [Fintype ι] (z : Bool) (a : Block ι) :
    dataMask z ⬝ᵥ a = if z then ∑ i, dataPart a i else 0 := by
  cases z <;>
    simp [dataMask, dataPart, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]

private theorem dataMask_phase {ι : Type*} [Fintype ι] (z : Bool) (a : Block ι)
    :
    sign (dataMask z ⬝ᵥ a) =
      if z && decide ((∑ i, dataPart a i) = 1) then -1 else 1 := by
  rw [dataMask_dot]
  have hs (s : ZMod 2) : sign s = if s = 1 then -1 else 1 := by
    have hb : s = 0 ∨ s = 1 := by decide +revert
    rcases hb with rfl | rfl <;> simp
  cases z <;> simp [hs]

private theorem encodeWithTraps_frame {Ref : Type*} (v : ℕ) (x z : Bool)
    (ψ : Bool → Ref → ℂ) (a : Block (Fin (7 ^ v))) (r : Ref) :
    encodeWithTraps v (logicalFrame x z ψ) a r =
      encrypt (Equiv.refl (Fin 3 × Fin (7 ^ v))) ⟨dataMask x, dataMask z⟩
        (encodeWithTraps v ψ) a r := by
  unfold encrypt
  change encodeWithTraps v (logicalFrame x z ψ) a r =
    sign (dataMask z ⬝ᵥ (a + dataMask x)) * encodeWithTraps v ψ (a + dataMask x) r
  rw [encodeWithTraps_coset, encodeWithTraps_coset, zeroTraps_add_dataMask, dataMask_dual]
  by_cases ht : zeroTraps a ∧ dataPart a ∈ binDual (Steane.checks v)
  · simp only [if_pos ht]
    have hpar :
        CSS.logicalParity (dataPart (a + dataMask x)) = xor (CSS.logicalParity (dataPart a)) x := by
      rw [dataPart_add_dataMask, logicalParity_add_uniform]
    have hphase : sign (dataMask z ⬝ᵥ (a + dataMask x)) =
        if z && CSS.logicalParity (dataPart (a + dataMask x)) then -1 else 1 :=
      dataMask_phase z (a + dataMask x)
    rw [hphase, hpar]
    unfold logicalFrame
    ring
  · simp [ht]

private theorem physicalMask_unpermute {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (x : Bool) : logicalPhysicalMask π x ∘ π = dataMask x := by
  funext i
  simp [logicalPhysicalMask]

private theorem dotProduct_logicalPhysicalMask {ι : Type*} [Fintype ι]
    (π : Equiv.Perm (Fin 3 × ι)) (z : Bool) (a : Block ι) :
    logicalPhysicalMask π z ⬝ᵥ a = dataMask z ⬝ᵥ (a ∘ π) := by
  unfold dotProduct
  rw [← Equiv.sum_comp π]
  simp [logicalPhysicalMask]

/-- The verifier can absorb a logical Pauli into its key. Its only amplitude effect outside
the specified encrypted output is a global phase from the physical Pauli product. -/
theorem encrypt_encodeWithTraps_frame {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (x z : Bool) (ψ : Bool → Ref → ℂ) (a : Block (Fin (7 ^ v))) (r : Ref) :
    encrypt π p (encodeWithTraps v (logicalFrame x z ψ)) a r =
      sign (p.z ⬝ᵥ logicalPhysicalMask π x) *
        encrypt π (absorbLogicalFrame π p x z) (encodeWithTraps v ψ) a r := by
  have he : encodeWithTraps v (logicalFrame x z ψ) =
      encrypt (Equiv.refl _) ⟨dataMask x, dataMask z⟩ (encodeWithTraps v ψ) := by
    funext b t
    exact encodeWithTraps_frame v x z ψ b t
  rw [he]
  unfold encrypt
  let dx := logicalPhysicalMask π x
  let dz := logicalPhysicalMask π z
  let w := a + p.x
  change sign (p.z ⬝ᵥ w) *
      (sign (dataMask z ⬝ᵥ (w ∘ π + dataMask x)) *
        encodeWithTraps v ψ (w ∘ π + dataMask x) r) =
    sign (p.z ⬝ᵥ dx) *
      (sign ((p.z + dz) ⬝ᵥ (a + (p.x + dx))) *
        encodeWithTraps v ψ ((a + (p.x + dx)) ∘ π) r)
  have hw : a + (p.x + dx) = w + dx := (add_assoc a p.x dx).symm
  have hp : (w + dx) ∘ π = w ∘ π + dataMask x := by
    funext i
    simp [dx, logicalPhysicalMask]
  have hdouble (u : ZMod 2) : u + u = 0 := by decide +revert
  have hexp : (p.z ⬝ᵥ w) + dz ⬝ᵥ (w + dx) =
      (p.z ⬝ᵥ dx) + (p.z + dz) ⬝ᵥ (w + dx) := by
    rw [add_dotProduct, dotProduct_add p.z w dx, ← add_assoc (p.z ⬝ᵥ dx),
      add_left_comm (p.z ⬝ᵥ dx) (p.z ⬝ᵥ w), hdouble, add_zero]
  rw [hw, hp, ← mul_assoc, ← mul_assoc, ← sign_add, ← sign_add, ← hp,
    ← dotProduct_logicalPhysicalMask]
  exact congrArg (fun t => sign t * encodeWithTraps v ψ ((w + dx) ∘ π) r) hexp

end QSampVerif.TrapCode
