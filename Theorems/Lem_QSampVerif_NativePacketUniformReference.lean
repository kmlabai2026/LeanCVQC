import Theorems.Lem_QSampVerif_NativePacketDirectResponse

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker ComplexOrder

/-- The normalized reference on the original jointly padded coordinates.
An unchanged external preparation can instead be incorporated in the
incoming ciphertext operator. -/
noncomputable def nativePacketUniformReference (A : Type*) [Fintype A] [DecidableEq A] : Matrix A A ℂ :=
  (Fintype.card A : ℂ)⁻¹ • 1

theorem nativePacketUniformReference_posSemidef (A : Type*) [Fintype A] [DecidableEq A] :
    (nativePacketUniformReference A).PosSemidef := by
  let d := (Fintype.card A : ℝ)⁻¹
  have hd : (0 : ℂ) ≤ (d : ℂ) := RCLike.nonneg_iff.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg _),rfl⟩
  change ((Fintype.card A : ℂ)⁻¹ • (1 : Matrix A A ℂ)).PosSemidef
  rw [show (Fintype.card A : ℂ)⁻¹ = (d : ℂ) by simp [d]]
  exact Matrix.PosSemidef.one.smul hd

/-- A real physical read preparation transports the uniform reference
through the measured word and the actual surviving wire chart. -/
theorem nativePreparedPacketReference_uniform {width : ℕ} {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (W : Matrix (NativeMeasuredWord width × B) A ℂ) (hW : Wᴴ * W = 1)
    (hCard : Fintype.card A = Fintype.card (NativeMeasuredWord width × B)) :
    nativePreparedPacketReference W (nativePacketUniformReference B) = nativePacketUniformReference A := by
  unfold nativePreparedPacketReference nativePacketUniformReference
  dsimp only
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hW,hCard,Fintype.card_prod,Nat.cast_mul]
  simp only [← one_div,div_mul_div_comm,one_mul]

/-- The whole adaptive coefficient sum has exactly the incoming full pad
reference, by the unitary preparations and the public coordinate counts.
Neither quantity depends on the strict clear refinement. -/
theorem nativePreparedPacketHistory_uniform_reference {n : ℕ} {A B : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (m k) × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (rounds : ℕ)
    (hW : ∀ k tr, (W k tr)ᴴ * W k tr = 1)
    (hCard : ∀ k, Fintype.card (B k) = Fintype.card (NativeMeasuredWord (m k) × B (k+1))) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (nativePacketUniformReference (B rounds))
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds history)) =
        refMass (nativePacketUniformReference (B 0)) K :=
  nativePreparedPacketHistory_reference m step select next initial physical W K (fun k => nativePacketUniformReference (B k))
    (fun k tr => (nativePreparedPacketReference_uniform (W k tr) (hW k tr) (hCard k)).symm) rounds

theorem nativePreparedPacketDirectHistory_uniform_reference {n : ℕ} {B : ℕ → Type*}
    [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (rounds : ℕ)
    (hW : ∀ k tr, (W k tr)ᴴ * W k tr = 1)
    (hCard : ∀ k, Fintype.card (B k) = Fintype.card (NativeMeasuredWord (m k) × B (k+1))) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (nativePacketUniformReference (B rounds))
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K rounds history)) =
        refMass (nativePacketUniformReference (B 0)) K :=
  nativePreparedPacketDirectHistory_reference m step select next initial W K (fun k => nativePacketUniformReference (B k))
    (fun k tr => (nativePreparedPacketReference_uniform (W k tr) (hW k tr) (hCard k)).symm) rounds

end QSampVerif.NativeFixedTranscript
