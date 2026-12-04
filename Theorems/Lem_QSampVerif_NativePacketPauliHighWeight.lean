import Theorems.Lem_QSampVerif_NativePacketPauliHistory
import Theorems.Lem_QSampVerif_NativeTerminalPauliDiagonal

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation
open scoped Matrix ComplexOrder Classical

/-- A high-weight read is selected from the actual chronological Pauli labels,
with its physical support specified before the secret trap permutation. -/
structure NativePacketHighRead (v : ℕ) where
  basis : MeasurementBasis
  support : Finset (Positions v)
  high : 3^v ≤ support.card

/-- Sum the accepted first-high trajectories over the full native reports
and Pauli coefficients of an arbitrary prover. A checked trap zero kills
its complete positive accepting weight. The ciphertext reference budget
is charged once per outer path with no conditioning on the secret traps. -/
theorem nativePacketPauliHistory_highWeight_le {v n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (width k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (width k) × A k ≃ Qubits n)
    (plain : ∀ k, NativeMeasuredWord (width k) × C (k+1) ≃ C k)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hΩ : ∀ k, Ω k = nativePacketInitialReference (plain k) (Ω (k+1))) (rounds : ℕ)
    (hPos : (Ω rounds).PosSemidef)
    (firstHigh : NativePacketPauliHistory width step rounds → Option (NativePacketHighRead v))
    (accepted : NativePacketPauliHistory width step rounds → Equiv.Perm (Positions v) → ℝ)
    (hBudget : ∀ q π, accepted q π ≤ refMass (Ω rounds)
      (nativePacketPauliHistoryOperator width step select next initial physical plain K rounds q))
    (hTrapZero : ∀ q π r, firstHigh q = some r →
      ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) :
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory width step rounds,
        if (firstHigh q).isSome then accepted q π else 0) ≤
      (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  let V := Positions v
  let Path := NativePacketPauliHistory width step rounds
  let G (q : Path) := nativePacketPauliHistoryOperator width step select next initial physical plain K rounds q
  let μ (q : Path) := refMass (Ω rounds) (G q)
  have hNonneg (q : Path) : 0 ≤ μ q :=
    (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same (G q)).trace_nonneg).1
  let δ : ℝ := (2 / 3 : ℝ) ^ (3^v)
  have hEach (q : Path) : (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm V, if (firstHigh q).isSome then accepted q π else 0) ≤ δ * μ q := by
    cases hr : firstHigh q with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by positivity) (hNonneg q)
    | some r =>
      have hN : Fintype.card V = 3*7^v := by simp [V,Positions,Fintype.card_prod]
      have hFree : (r.basis.unchecked : Finset V).card = 2*7^v := by
        simpa only [Fintype.card_fin] using unchecked_card (ι := Fin (7^v)) r.basis
      have hDom (π : Equiv.Perm V) : accepted q π.symm ≤
          if r.support.map π.toEmbedding ⊆ r.basis.unchecked then μ q else 0 := by
        by_cases hp : r.support.map π.toEmbedding ⊆ r.basis.unchecked
        · rw [if_pos hp]
          exact hBudget q π.symm
        · rw [if_neg hp,hTrapZero q π.symm r hr (by simpa only [Equiv.symm_symm] using hp)]
      have h := highWeightMeasurement_mass_le (V := V) (7^v) (3^v) hN r.support r.basis.unchecked
        r.high hFree (μ q) (hNonneg q) (fun π : Equiv.Perm V => accepted q π.symm) hDom
      rw [show (∑ π : Equiv.Perm V, accepted q π.symm) = ∑ π : Equiv.Perm V, accepted q π from
        Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) (accepted q)] at h
      simpa only [hr,Option.isSome_some,if_true,mul_comm] using h
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ q : NativePacketPauliHistory width step rounds, δ * μ q :=
      Finset.sum_le_sum (fun (q : NativePacketPauliHistory width step rounds) _ => hEach q)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact nativePacketPauliHistory_reference width step select next initial physical plain K Ω hΩ rounds

end QSampVerif.NativeFixedTranscript
