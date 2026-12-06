import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZNodeReadout

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The actual native accepted suffix acts linearly on its incoming
matrix while keeping the fixed original output labels. -/
noncomputable def nativeAcceptedOutputLinear {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ := nativeAcceptedOutput P next output start rounds history ρ
  map_add' ρ σ := by
    funext z
    change ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * (ρ+σ)).trace =
      ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * ρ).trace +
        ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * σ).trace
    rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c ρ := by
    funext z
    change ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * (c • ρ)).trace =
      c • ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * ρ).trace
    rw [Matrix.mul_smul,Matrix.trace_smul]

/-- The original guarded node-sized raw fold is linear before any
accepted output symbol is evaluated. This sends every exact positive
node decomposition through the same original later boundary tests. -/
noncomputable def nativeGuardedBlockOutputLinear {O : Type*}
    (P : Prover) (next : Transcript → Str) (admit : Transcript → Bool) (width : ℕ)
    (terminal : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (count start : ℕ) (history : Transcript) : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ := nativeGuardedBlockOutput P next admit width (fun tr => terminal tr) count start history ρ
  map_add' ρ σ := by
    funext z
    induction count generalizing start history ρ σ with
    | zero => exact congrFun (map_add (terminal history) ρ σ) z
    | succ count ih =>
      simp only [nativeGuardedBlockOutput,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split
      · rw [Matrix.mul_add,Matrix.add_mul]
        exact ih _ _ _ _
      · exact (zero_add _).symm
  map_smul' c ρ := by
    funext z
    induction count generalizing start history ρ with
    | zero => exact congrFun (map_smul (terminal history) c ρ) z
    | succ count ih =>
      simp only [nativeGuardedBlockOutput,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split
      · rw [Matrix.mul_smul,Matrix.smul_mul]
        exact ih _ _ _
      · exact (smul_zero _).symm

end QSampVerif.NativeFixedTranscript
