import Theorems.Lem_QSampVerif_ProtocolTargetReadPadTape
import Theorems.Lem_QSampVerif_NativePacketPauliTwirl

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Matrix Classical

private abbrev TerminalWord (v : ℕ) := NativeMeasuredWord (3*7^v)

/-- At an original terminal output packet, averaging both original
private masks yields the exact Pauli diagonal of the arbitrary native
prover response. The strict clipped decoder uses the original raw word. -/
theorem targetTerminalNativeOriginalPad_rawTwirl {ambient : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (v cap : ℕ) (π : Equiv.Perm (Positions v)) (b : Bool)
    (step : RoundStep ambient) (msg : Str) (raw : Qubits step.outW.length)
    (chart : TerminalWord v × A ≃ Qubits ambient)
    (K : Matrix (TerminalWord v × A) (TerminalWord v × C) ℂ)
    (ρ : Matrix (TerminalWord v × C) (TerminalWord v × C) ℂ) :
    let fit := 3*7^v ≤ ((List.ofFn raw).take cap).length
    let e := (useReportWord v).prodCongr (useReportWord v)
    let select := targetTerminalNativeSelector v cap (reports := step.outW.length)
    let accept := strictUseMeasurementWords MeasurementBasis.z v π b
    let outer := answerOperator step msg raw * K.submatrix chart.symm id
    (Fintype.card (Report v × Report v) : ℂ)⁻¹ •
      (∑ p : Report v × Report v,
        if (if fit then MeasurementBasis.z.decode v π (padComponents _ p)
            (nativeRawPacket (reports := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0) else none) = some b then
          let B : Matrix (Qubits ambient) (TerminalWord v × C) ℂ := outer * nativePacketInputPad (e p)
          B * ρ * Bᴴ
        else 0) =
    if fit then
      ∑ q : TerminalWord v × TerminalWord v, ∑ r ∈ accept,
        let F := measuredPauliCoeff (nativePacketRawRound step select msg chart raw * K)
        let B := retainedDecodedPauliBranch F r q
        B * ρ * Bᴴ
    else 0 := by
  intro fit e select accept outer
  by_cases hFit : fit
  · rw [if_pos hFit]
    let f (p : TerminalWord v × TerminalWord v) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
      if select raw+p.1 ∈ accept then
        let B : Matrix (Qubits ambient) (TerminalWord v × C) ℂ := outer * nativePacketInputPad p
        B * ρ * Bᴴ else 0
    have hSum : (∑ p : Report v × Report v,
        if (if fit then MeasurementBasis.z.decode v π (padComponents _ p)
            (nativeRawPacket (reports := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0) else none) = some b then
          let B : Matrix (Qubits ambient) (TerminalWord v × C) ℂ := outer * nativePacketInputPad (e p)
          B * ρ * Bᴴ else 0) = ∑ p, f (e p) := by
      apply Finset.sum_congr rfl
      intro p _
      exact if_congr (targetTerminalNativeSelector_accept v cap raw π p b hFit).symm rfl rfl
    rw [hSum,Equiv.sum_comp e f,Fintype.card_congr e]
    exact nativePacketRawRound_originalPad_twirl step select msg chart K raw accept ρ
  · simp only [if_neg hFit,reduceCtorEq,if_false,Finset.sum_const_zero,smul_zero]

end QSampVerif
