import Theorems.Lem_QSampVerif_NativePacketPauliHistory
import Theorems.Lem_QSampVerif_NativePacketPauliHighWeight

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open scoped Matrix Kronecker Classical ComplexOrder

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Label (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k

/-- Insert the maximally mixed measured word in the chart of the
original physical read, then transport the entire reference through its
actual loaded preparation. -/
noncomputable def nativePreparedPacketReference {width : ℕ} {B C : Type*} [Fintype C]
    (W : Matrix (NativeMeasuredWord width × C) B ℂ)
    (Ω : Matrix C C ℂ) : Matrix B B ℂ :=
  let M := NativeMeasuredWord width
  Wᴴ * ((((Fintype.card M : ℂ)⁻¹) • (1 : Matrix M M ℂ)) ⊗ₖ Ω) * W

/-- One exact measured-Pauli coefficient of the literal native reply
after a possibly non-permutation original physical preparation. -/
noncomputable def nativePreparedPacketPauliBranch {n width : ℕ} {A B C : Type*}
    [Fintype B] [Fintype A] [Fintype C]
    (step : RoundStep n) (select : Qubits step.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n)
    (W : Matrix (NativeMeasuredWord width × C) B ℂ)
    (K : Matrix (Qubits n) B ℂ) (raw : Qubits step.outW.length)
    (q : NativeMeasuredWord width × NativeMeasuredWord width) : Matrix (Qubits n) C ℂ :=
  nativePacketPauliCarriedRawBranch step select msg physical ((K * Wᴴ).submatrix physical id) raw q

/-- The exact Pauli and full raw reply refinements preserve the original
reference budget through the physical preparation matrix itself. -/
theorem nativePreparedPacketPauliBranch_reference {n width : ℕ} {A B C : Type*}
    [Fintype B] [Fintype A] [Fintype C]
    (step : RoundStep n) (select : Qubits step.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n)
    (W : Matrix (NativeMeasuredWord width × C) B ℂ)
    (K : Matrix (Qubits n) B ℂ) (Ω : Matrix C C ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : NativeMeasuredWord width × NativeMeasuredWord width,
      refMass Ω (nativePreparedPacketPauliBranch step select msg physical W K raw q)) =
      refMass (nativePreparedPacketReference W Ω) K := by
  unfold nativePreparedPacketPauliBranch
  rw [nativePacketPauliCarriedRawBranch_reference,nativePacket_refMass_reindex_rows]
  simp only [refMass,nativePreparedPacketReference,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- Carry the actual native coefficients in chronological order, using
the physical preparations from the same fixed public history. -/
noncomputable def nativePreparedPacketHistoryOperator {n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word m k)
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → Word m k × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (Word m k × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) :
    (k : ℕ) → NativePacketPauliHistory m step k → Matrix (Qubits n) (C k) ℂ
  | 0,_ => K
  | k+1,(old,raw,q) =>
    let tr := nativePacketPauliTranscript m step next initial k old
    nativePreparedPacketPauliBranch (step k) (select k tr) (next tr) (physical k tr) (W k tr)
      (nativePreparedPacketHistoryOperator m step select next initial physical W K k old) raw q

/-- The adaptive chronological coefficient sum preserves the original
reference budget even when each prescribed full read is a physical
Clifford operation. All original reports remain in the history. -/
theorem nativePreparedPacketHistory_reference {n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word m k)
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → Word m k × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (Word m k × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) (rounds : ℕ) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (Ω rounds)
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds history)) =
        refMass (Ω 0) K := by
  induction rounds with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) K) = _
    simp
  | succ k ih =>
    rw [← ih]
    change (∑ history : NativePacketPauliHistory m step k ×
         (Qubits (step k).outW.length × Label m k),
        refMass (Ω (k+1)) (nativePreparedPacketHistoryOperator m step select next initial physical W K (k+1) history)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript m step next initial k prev
    let prior := nativePreparedPacketHistoryOperator m step select next initial physical W K k prev
    rw [hReference k tr]
    exact nativePreparedPacketPauliBranch_reference (step k) (select k tr) (next tr)
      (physical k tr) (W k tr) prior (Ω (k+1))

/-- A first high physical Pauli incurs exactly one hidden trap estimate
in the original prepared native history. The trajectory weight is
charged to the reference transported by the actual read matrices. -/
theorem nativePreparedPacketHistory_firstHigh_le {v n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word m k)
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → Word m k × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (Word m k × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) (rounds : ℕ)
    (hPos : (Ω rounds).PosSemidef)
    (firstHigh : NativePacketPauliHistory m step rounds → Option (NativePacketHighRead v))
    (accepted : NativePacketPauliHistory m step rounds → Equiv.Perm (Positions v) → ℝ)
    (hBudget : ∀ q π, accepted q π ≤ refMass (Ω rounds)
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q))
    (hTrapZero : ∀ q π r, firstHigh q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) :
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory m step rounds,
        if (firstHigh q).isSome then accepted q π else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  let mass (q : NativePacketPauliHistory m step rounds) := refMass (Ω rounds)
    (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q)
  have hNonneg (q : NativePacketPauliHistory m step rounds) : 0 ≤ mass q :=
    (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q)).trace_nonneg).1
  have h := nativePacketFirstHigh_mass_le firstHigh accepted mass hNonneg hBudget hTrapZero
  change _ ≤ (2 / 3 : ℝ) ^ (3^v) * ∑ q : NativePacketPauliHistory m step rounds,
    refMass (Ω rounds) (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds q) at h
  rwa [nativePreparedPacketHistory_reference m step select next initial physical W K Ω hReference rounds] at h

end QSampVerif.NativeFixedTranscript
