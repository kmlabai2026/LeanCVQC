import Theorems.Lem_QSampVerif_AuthenticatedRegisterReadFrame

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms

private def beforeLast (n : ℕ) : Off (Fin.last n) ≃ Fin n where
  toFun i := i.1.castLT (Fin.lt_last_iff_ne_last.2 i.2)
  invFun j := ⟨j.castSucc,by
    intro h
    have := congrArg Fin.val h
    exact (Nat.ne_of_lt j.isLt) this⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem splitLast_symm {A : Type*} (n : ℕ) (b : A) (x : Fin n → A) :
    (splitAt (Fin.last n) A).symm (b,x ∘ beforeLast n) = Fin.snoc x b := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [splitAt_symm_same, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    exact splitAt_symm_off (Fin.last n) b (x ∘ beforeLast n) ((beforeLast n).symm i)

private theorem focusLast_z {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v (n+1)) (ψ : Qubits (n+1) → Ref → ℂ) (a : RegisterBasis v n)
    (b : Bool) (r : Ref) :
    focusEncodedRegister v (n+1) π key (Fin.last n) ψ b (a ∘ beforeLast n,r) =
      encodeRegister v n π (fun j => key j.castSucc) (fun x t => ψ (Fin.snoc x b) t) a r := by
  classical
  unfold focusEncodedRegister encodeRegister
  let e := Equiv.arrowCongr (beforeLast n) (Equiv.refl Bool)
  rw [← Equiv.sum_comp e.symm]
  apply Finset.sum_congr rfl
  intro x _
  have h : e.symm x = x ∘ beforeLast n := rfl
  simp only [h, splitLast_symm]
  congr 1
  rw [← Equiv.prod_comp (beforeLast n).symm]
  rfl

/-- The logical measurement of the last live block, leaving the unchanged
prefix and arbitrary reference in the same order. -/
noncomputable def logicalReadLast {Ref : Type*} {n : ℕ} (basis : MeasurementBasis) (b : Bool)
    (ψ : Qubits (n+1) → Ref → ℂ) (x : Qubits n) (r : Ref) : ℂ :=
  match basis with
  | .z => ψ (Fin.snoc x b) r
  | .x => ∑ d, hadamard b d * ψ (Fin.snoc x d) r

private theorem focusLast_x {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v (n+1)) (ψ : Qubits (n+1) → Ref → ℂ) (a : RegisterBasis v n)
    (b : Bool) (r : Ref) :
    logicalHadamard (focusEncodedRegister v (n+1) π key (Fin.last n) ψ) b (a ∘ beforeLast n,r) =
      encodeRegister v n π (fun j => key j.castSucc) (logicalReadLast .x b ψ) a r := by
  unfold logicalHadamard
  simp only [focusLast_z, encodeRegister, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold logicalReadLast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Physical X/Z readout on the trailing ciphertext block. The actual CCZ
use consumes trailing input wires in order 5, 4, then 3. -/
noncomputable def physicalReadLast {Ref : Type*} {v n : ℕ} (basis : MeasurementBasis) (raw : Report v)
    (input : RegisterBasis v (n+1) → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  readAuthenticatedBlock (Fin.last n) basis raw input (a ∘ beforeLast n) r

/-- The literal trailing-packet read is the same X/Z amplitude used by the
physical arbitrary-ciphertext cut, with all preceding packets in the reference. -/
theorem physicalReadLast_eq_basisAmplitude {Ref : Type*} {v n : ℕ}
    (basis : MeasurementBasis) (raw : Report v) (ψ : RegisterBasis v (n+1) → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    physicalReadLast basis raw ψ a r =
      basis.amplitude (fun x (s : RegisterBasis v n × Ref) => ψ (Fin.snoc s.1 x) s.2) raw (a,r) := by
  cases basis <;> simp only [physicalReadLast, readAuthenticatedBlock, splitLast_symm, MeasurementBasis.amplitude]
  rfl

/-- Isolate the actual final authenticated packet without changing any
spectator coordinate or its key. -/
theorem encodeRegister_last_as_packet {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (key : RegisterKeys v (n+1)) (ψ : Qubits (n+1) → Ref → ℂ)
    (a : RegisterBasis v n) (x : Report v) (r : Ref) :
    encodeRegister v (n+1) π key ψ (Fin.snoc a x) r =
      encrypt π (key (Fin.last n)) (encodeWithTraps v (fun b (s : RegisterBasis v n × Ref) =>
        encodeRegister v n π (fun j => key j.castSucc) (fun z t => ψ (Fin.snoc z b) t) s.1 s.2)) x (a,r) := by
  rw [encodeRegister_focus v (n+1) π key (Fin.last n), Fin.snoc_last]
  have h (j : Off (Fin.last n)) :
      Fin.snoc (α := fun _ : Fin (n+1) => Report v) a x j.1 = a (beforeLast n j) := by
    have hj : j.1 = (beforeLast n j).castSucc := rfl
    rw [hj, Fin.snoc_castSucc]
  have hh : (fun j : Off (Fin.last n) => Fin.snoc (α := fun _ : Fin (n+1) => Report v) a x j.1) =
      a ∘ beforeLast n := funext h
  rw [hh]
  unfold encrypt encodeWithTraps
  simp only [focusLast_z]

theorem physicalReadLast_z {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v (n+1)) (ψ : Qubits (n+1) → Ref → ℂ)
    (raw : Report v) (a : RegisterBasis v n) (r : Ref) :
    physicalReadLast .z raw (encodeRegister v (n+1) π key ψ) a r =
      match decodeRawZ (strictDecZ (Steane.checks v)) π (key (Fin.last n)) raw with
      | none => 0
      | some b => zBranchScale v (key (Fin.last n)) raw *
          encodeRegister v n π (fun j => key j.castSucc) (logicalReadLast .z b ψ) a r := by
  unfold physicalReadLast
  rw [readAuthenticatedBlock_z]
  simp only [focusLast_z]
  rfl

theorem physicalReadLast_x {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v (n+1)) (ψ : Qubits (n+1) → Ref → ℂ)
    (raw : Report v) (a : RegisterBasis v n) (r : Ref) :
    physicalReadLast .x raw (encodeRegister v (n+1) π key ψ) a r =
      match decodeRawX (strictDecX (Steane.checks v)) π (key (Fin.last n)) raw with
      | none => 0
      | some b => xBranchScale v (key (Fin.last n)) raw *
          encodeRegister v n π (fun j => key j.castSucc) (logicalReadLast .x b ψ) a r := by
  unfold physicalReadLast
  rw [readAuthenticatedBlock_x]
  simp only [focusLast_x]
  rfl

end QSampVerif.TrapCode
