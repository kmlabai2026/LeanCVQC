import Theorems.Lem_QSampVerif_HonestAuthenticatedHadamard
import Theorems.Lem_QSampVerif_RealCompilerRounding

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

abbrev RegisterKeys (v n : ℕ) := Fin n → Pad (Positions v)
abbrev RegisterBasis (v n : ℕ) := Fin n → Report v

/-- One basis column of the physical authenticated encoding. -/
noncomputable def cipherBasis (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (b : Bool) (a : Report v) : ℂ :=
  encrypt π k (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) a ()

/-- Simultaneously trap-encode and pad every logical qubit, with arbitrary
entanglement among data, work, spare registers and reference. -/
noncomputable def encodeRegister {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  ∑ b : Qubits n, (∏ j, cipherBasis v π (k j) (b j) (a j)) * ψ b r

theorem cipherBasis_sum (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (a : Report v) (φ : Bool → ℂ) :
    (∑ b, cipherBasis v π k b a * φ b) = encrypt π k (encodeWithTraps v (fun b (_ : Unit) => φ b)) a () := by
  unfold cipherBasis
  simp only [mul_comm _ (φ _)]
  rw [encryptedTrap_sum]
  congr 1
  funext b r
  simp [mul_ite]

abbrev Off {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

def splitAt {n : ℕ} (i : Fin n) (A : Type*) : (Fin n → A) ≃ A × (Off i → A) :=
  Equiv.funSplitAt i A

theorem splitAt_symm_same {n : ℕ} (i : Fin n) {A : Type*} (a : A) (off : Off i → A) :
    (splitAt i A).symm (a,off) i = a := by
  simp [splitAt, Equiv.funSplitAt, Equiv.piSplitAt]

theorem splitAt_symm_off {n : ℕ} (i : Fin n) {A : Type*} (a : A)
    (off : Off i → A) (j : Off i) :
    (splitAt i A).symm (a,off) j.1 = off j := by
  simp [splitAt, Equiv.funSplitAt, Equiv.piSplitAt, j.2]

theorem splitAt_update {n : ℕ} (i : Fin n) {A : Type*} (a : Fin n → A) (b : A) :
    Function.update a i b = (splitAt i A).symm (b,fun j => a j.1) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self, splitAt_symm_same]
  · exact (Function.update_of_ne h b a).trans (splitAt_symm_off i b (fun s : Off i => a s.1) ⟨j,h⟩).symm

private theorem prod_splitAt {n : ℕ} (i : Fin n) (f : Fin n → ℂ) :
    (∏ j, f j) = f i * ∏ j : Off i, f j.1 := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  congr 1
  exact Finset.prod_subtype _ (by simp) f

/-- Contract every untouched encoded block with its own physical label while
leaving the selected logical qubit untouched. The other physical ciphertext
blocks remain in the reference of the selected gate. -/
noncomputable def focusEncodedRegister {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ)
    (b : Bool) (ar : (Off i → Report v) × Ref) : ℂ :=
  ∑ s : Off i → Bool, (∏ j, cipherBasis v π (k j.1) (s j) (ar.1 j)) *
    ψ ((splitAt i Bool).symm (b,s)) ar.2

theorem encodeRegister_focus {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ a r =
      encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ))
        (a i) ((fun j : Off i => a j.1), r) := by
  classical
  unfold encodeRegister
  rw [← Equiv.sum_comp (splitAt i Bool).symm, Fintype.sum_prod_type]
  let ar := ((fun j : Off i => a j.1), r)
  rw [← show encrypt π (k i) (encodeWithTraps v (fun b (_ : Unit) =>
      focusEncodedRegister v n π k i ψ b ar)) (a i) () =
      encrypt π (k i) (encodeWithTraps v (focusEncodedRegister v n π k i ψ)) (a i) ar from rfl]
  rw [← cipherBasis_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [focusEncodedRegister, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [prod_splitAt i]
  simp only [splitAt_symm_same, splitAt_symm_off, ar, mul_assoc]

/-- The target action of an H instruction at one logical address. -/
noncomputable def logicalHadamardAt {Ref : Type*} {n : ℕ} (i : Fin n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits n) (r : Ref) : ℂ :=
  ∑ b, hadamard (x i) b * ψ (Function.update x i b) r

/-- Keep the spectator encoding while applying H on the focused logical wire. -/
theorem focusEncodedRegister_hadamard {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (ψ : Qubits n → Ref → ℂ) :
    focusEncodedRegister v n π k i (logicalHadamardAt i ψ) =
      logicalHadamard (focusEncodedRegister v n π k i ψ) := by
  classical
  funext o ar
  unfold focusEncodedRegister logicalHadamardAt logicalHadamard
  simp only [splitAt_symm_same, splitAt_update, splitAt_symm_off, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem focusEncodedRegister_update {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (new : Pad (Positions v)) (ψ : Qubits n → Ref → ℂ) :
    focusEncodedRegister v n π (Function.update k i new) i ψ =
      focusEncodedRegister v n π k i ψ := by
  funext b ar
  unfold focusEncodedRegister
  have h (j : Off i) : Function.update k i new j.1 = k j.1 := Function.update_of_ne j.2 new k
  simp only [h]

/-- Literal H consumption at one address of the authenticated register. The
selected block is replaced by the second endpoint of the fresh magic pair. -/
noncomputable def physicalHadamardAt {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) (raw : Report v × Report v)
    (input : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  fourier (fun x z => input (Function.update a i x) r *
    encryptedHadamardResource v π first second (z + x) (a i)) raw.1 raw.2

/-- Invoke the physical H instruction on the checked tensor trap encoding.
The exact output updates only the instruction's address, retaining the
original outcome and every other authenticated block. -/
theorem physicalHadamardAt_factor {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (first second : Pad (Positions v))
    (raw : Report v × Report v) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    physicalHadamardAt v n π i first second raw (encodeRegister v n π k ψ) a r =
      match decodeBell v π (k i) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (k i) first second raw b *
          encodeRegister v n π (Function.update k i (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt i ψ) a r := by
  classical
  let ar := ((fun j : Off i => a j.1),r)
  let φ := focusEncodedRegister v n π k i ψ
  have hInput (x : Report v) : encodeRegister v n π k ψ (Function.update a i x) r =
      encrypt π (k i) (encodeWithTraps v φ) x ar := by
    rw [encodeRegister_focus v n π k i, Function.update_self]
    have hOff : (fun j : Off i => (Function.update a i x) j.1) = (fun j : Off i => a j.1) := by
      funext j
      exact Function.update_of_ne j.2 x a
    rw [hOff]
  unfold physicalHadamardAt
  simp only [hInput]
  have hp : authenticatedHadamardBranch v π (k i) first second φ raw (a i) ar =
      fourier (fun x z => encrypt π (k i) (encodeWithTraps v φ) x ar *
        encryptedHadamardResource v π first second (z+x) (a i)) raw.1 raw.2 :=
    authenticatedHadamardBranch_physical v π (k i) first second φ raw (a i) ar
  rw [← hp, authenticatedHadamardBranch_factor]
  cases hb : decodeBell v π (k i) first raw with
  | none => rfl
  | some b =>
    let u := absorbLogicalFrame π second b.1 b.2
    have hOut : encodeRegister v n π (Function.update k i u) (logicalHadamardAt i ψ) a r =
        encrypt π u (encodeWithTraps v (logicalHadamard φ)) (a i) ar := by
      rw [encodeRegister_focus v n π (Function.update k i u) i, Function.update_self,
        focusEncodedRegister_update, focusEncodedRegister_hadamard]
    exact congrArg (authenticatedHadamardCoeff v π (k i) first second raw b * ·) hOut.symm

/-- On real logical amplitudes, the complex gate has the exact H instruction
action used by the target compiler. -/
theorem logicalHadamardAt_real {n : ℕ} (i : Fin n) (ψ : Qubits n → ℝ) (x : Qubits n) :
    logicalHadamardAt i (fun y (_ : Unit) => (ψ y : ℂ)) x () =
      (RealInstr.apply (.h i) ψ x : ℂ) := by
  cases hx : x i <;> simp [logicalHadamardAt, RealInstr.apply, hadamard, hx] <;> ring

end QSampVerif.TrapCode
