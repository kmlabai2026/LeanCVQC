import Theorems.Lem_QSampVerif_NativePauliDepolarization
import Theorems.Lem_QSampVerif_IdealSource

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix Kronecker

theorem retainedFlagWire_outsideData (n : ℕ) :
    retainedFlagWire n ∉ Set.range (retainedDataEmbedding n) := by
  rintro ⟨j, hj⟩
  have h := congrArg Fin.val hj
  change j.val + 1 + 1 = 0 at h
  omega

/-- The circuit retains every wire outside the nine data wires and the orientation flag
as part of the memory. -/
abbrev RetainedMemoryWire (n : ℕ) :=
  {i : Fin (regularTagWidth n) // i ∉ Set.range (retainedDataEmbedding n) ∧ i ≠ retainedFlagWire n}

abbrev RetainedMemory (n : ℕ) := RetainedMemoryWire n → Bool

private noncomputable def assembleRetained {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) : Qubits (regularTagWidth n) := by
  classical
  exact fun i => if hf : i = retainedFlagWire n then p.2.1
    else if hd : i ∈ Set.range (retainedDataEmbedding n) then p.1 (Classical.choose hd)
    else p.2.2 ⟨i, hd, hf⟩

@[simp] private theorem assembleRetained_data {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (j : Fin 9) :
    assembleRetained p (retainedDataEmbedding n j) = p.1 j := by
  classical
  have hd : retainedDataEmbedding n j ∈ Set.range (retainedDataEmbedding n) := ⟨j, rfl⟩
  have hf : retainedDataEmbedding n j ≠ retainedFlagWire n :=
    fun h => retainedFlagWire_outsideData n ⟨j, h⟩
  simp [assembleRetained, hf, hd]

@[simp] private theorem assembleRetained_flag {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) :
    assembleRetained p (retainedFlagWire n) = p.2.1 := by
  simp [assembleRetained]

@[simp] private theorem assembleRetained_memory {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (i : RetainedMemoryWire n) :
    assembleRetained p i.val = p.2.2 i := by
  rcases i with ⟨i, hd, hf⟩
  simp [assembleRetained, hd, hf]

/-- Resolves the physical basis of the retained chart into its three selected registers,
preserving every body, auxiliary and unused tag wire as a memory coordinate. -/
noncomputable def retainedLayoutBasis (n : ℕ) :
    Qubits (regularTagWidth n) ≃ Qubits 9 × (Bool × RetainedMemory n) where
  toFun x := (x ∘ retainedDataEmbedding n, x (retainedFlagWire n), fun i => x i.val)
  invFun := assembleRetained
  left_inv x := by
    funext i
    by_cases hf : i = retainedFlagWire n
    · subst i
      simp
    by_cases hd : i ∈ Set.range (retainedDataEmbedding n)
    · obtain ⟨j, rfl⟩ := hd
      simp
    · exact assembleRetained_memory _ ⟨i, hd, hf⟩
  right_inv p := by
    rcases p with ⟨q, b, m⟩
    refine Prod.ext (funext fun j => assembleRetained_data _ j) (Prod.ext ?_ ?_)
    · exact assembleRetained_flag _
    · exact funext fun i => assembleRetained_memory _ i

@[simp] theorem retainedLayoutBasis_symm_data {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (j : Fin 9) :
    (retainedLayoutBasis n).symm p (retainedDataEmbedding n j) = p.1 j :=
  assembleRetained_data p j

@[simp] theorem retainedLayoutBasis_symm_flag {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) :
    (retainedLayoutBasis n).symm p (retainedFlagWire n) = p.2.1 :=
  assembleRetained_flag p

@[simp] theorem retainedLayoutBasis_symm_memory {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (i : RetainedMemoryWire n) :
    (retainedLayoutBasis n).symm p i.val = p.2.2 i :=
  assembleRetained_memory p i

@[simp] theorem retainedLayoutBasis_replaceData {n : ℕ}
    (p : Qubits 9 × (Bool × RetainedMemory n)) (r : Qubits 9) :
    Steane.replaceBits (retainedDataEmbedding n) ((retainedLayoutBasis n).symm p) r =
      (retainedLayoutBasis n).symm (r, p.2) := by
  funext i
  by_cases hd : i ∈ Set.range (retainedDataEmbedding n)
  · obtain ⟨j, rfl⟩ := hd
    rw [Steane.replaceBits_inside, retainedLayoutBasis_symm_data]
  · rw [Steane.replaceBits_outside _ _ _ _ hd]
    by_cases hf : i = retainedFlagWire n
    · subst i
      simp
    · exact (retainedLayoutBasis_symm_memory p ⟨i, hd, hf⟩).trans
        (retainedLayoutBasis_symm_memory (r, p.2) ⟨i, hd, hf⟩).symm

/-- The same retained matrix, indexed by its data, flag and memory components. -/
noncomputable def retainedLayoutMatrix {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    Matrix (Qubits 9 × (Bool × RetainedMemory n)) (Qubits 9 × (Bool × RetainedMemory n)) ℂ :=
  ρ.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm

private theorem dephaseDepolarizedSource_apply {Q M : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]
    (ρ : Matrix (Q × (Bool × M)) (Q × (Bool × M)) ℂ) (x y : Q) (b c : Bool) (m l : M) :
    dephaseDepolarizedSource ρ (x, b, m) (y, c, l) =
      if b = c then
        if x = y then (1 / (Fintype.card Q : ℂ)) * ∑ r : Q, ρ (r, b, m) (r, c, l) else 0
      else 0 := by
  have hI (e : Bool) :
      ((1 : Matrix Q Q ℂ) ⊗ₖ flagProjector M e) =
        Matrix.diagonal (fun p : Q × (Bool × M) => if p.2.1 = e then 1 else 0) := by
    ext ⟨a, d, u⟩ ⟨a', d', u'⟩
    by_cases h : a = a' <;> by_cases h' : d = d' <;> by_cases h'' : u = u' <;>
      simp [flagProjector, h, h', h'']
  unfold dephaseDepolarizedSource
  simp only [hI]
  cases b <;> cases c <;> by_cases h : x = y <;>
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, traceExtracted, h, mul_assoc]

/-- The physically implemented source twirl and flag dephasing agree exactly with
the ideal memory map after indexing the literal retained wires by their roles. -/
theorem nativeDephaseTwirl_eq_ideal {n : ℕ}
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    retainedLayoutMatrix
        (fairNativeWord (NativePauliTag.bitPhaseWord (retainedFlagWire n))
          (sourceTwirlPrefix (nativeTwirlGenerator n) 18 ρ)) =
      dephaseDepolarizedSource (retainedLayoutMatrix ρ) := by
  classical
  ext ⟨x, b, m⟩ ⟨y, c, l⟩
  rw [dephaseDepolarizedSource_apply]
  unfold retainedLayoutMatrix
  rw [Matrix.submatrix_apply, nativeFullTwirl_uniformData_dephasedFlag]
  simp only [retainedLayoutBasis_symm_flag, uniformOnWires, Matrix.of_apply,
    retainedLayoutBasis_replaceData, Matrix.submatrix_apply]
  have hx (q : Qubits 9) (f : Bool) (u : RetainedMemory n) :
      (retainedLayoutBasis n).symm (q, f, u) ∘ retainedDataEmbedding n = q :=
    funext fun i => retainedLayoutBasis_symm_data _ i
  rw [hx x b m, hx y c l]
  norm_num [Qubits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

end QSampVerif.HNTest
