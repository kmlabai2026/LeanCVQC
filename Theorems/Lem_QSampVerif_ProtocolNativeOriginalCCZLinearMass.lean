import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZLinearReadout
import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
set_option cleanup.letToHave false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

noncomputable section

private abbrev Read (P : Prover) (O : Type*) := Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)

/-- The entries of a positive native reader are real and nonnegative,
and its accepted mass is bounded by the incoming trace. -/
def NativeAcceptedOutputLinear.Positive {P : Prover} {O : Type*} [Fintype O] (read : Read P O) : Prop :=
  ∀ ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ, ρ.PosSemidef →
    (∀ o, 0 ≤ (read ρ o).re ∧ read ρ o = ((read ρ o).re : ℂ)) ∧
    (∑ o, (read ρ o).re) ≤ ρ.trace.re

/-- Every actual decoded accepted suffix is a positive reader with
at most the mass of the entering state. -/
theorem nativeAcceptedOutputLinear_positive {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (past : Transcript) :
    NativeAcceptedOutputLinear.Positive (nativeAcceptedOutputLinear P next output start rounds past) := by
  intro ρ hρ
  exact ⟨fun o => ⟨nativeAcceptedOutput_nonneg P next output start rounds past ρ hρ o,
    nativeAcceptedOutput_positive_real P next output start rounds past ρ hρ o⟩,
    nativeAcceptedOutput_total_le P next output start rounds past ρ hρ⟩

/-- If an original raw path admits a replaying boundary family, each
of its chosen readers retains its native trace bound. With no admitted
path, the unused reader can be chosen to be zero. -/
theorem nativeAcceptedOutputLinear_choosePositive {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (admitted : Prop) (read : I → Read P O)
    (hActual : admitted → ∀ p, ∃ (next : Transcript → Str) (output : Transcript → Option O)
      (start rounds : ℕ) (past : Transcript), read p = nativeAcceptedOutputLinear P next output start rounds past) :
    ∃ chosen : I → Read P O, (admitted → chosen = read) ∧
      ∀ p, NativeAcceptedOutputLinear.Positive (chosen p) := by
  by_cases h : admitted
  · refine ⟨read,fun _ => rfl,?_⟩
    intro p
    obtain ⟨next,output,start,rounds,past,hRead⟩ := hActual h p
    rw [hRead]
    exact nativeAcceptedOutputLinear_positive P next output start rounds past
  · refine ⟨fun _ => 0,fun ha => (h ha).elim,?_⟩
    intro p ρ hρ
    refine ⟨fun _ => by simp,?_⟩
    simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).1

/-- Preserve the actual guarded branch equations when strengthening a
selected suffix observer to a positive trace-contractive reader. -/
theorem nativeAcceptedOutputLinear_selectedPositive {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (admitted : Prop) (valid : (I → Read P O) → Prop)
    (hZero : ¬admitted → valid (fun _ => 0))
    (hRead : ∃ read : I → Read P O, valid read ∧
      (admitted → ∀ p, ∃ (next : Transcript → Str) (output : Transcript → Option O)
        (start rounds : ℕ) (past : Transcript), read p = nativeAcceptedOutputLinear P next output start rounds past)) :
    ∃ read : I → Read P O, valid read ∧ ∀ p, NativeAcceptedOutputLinear.Positive (read p) := by
  obtain ⟨read,hValid,hActual⟩ := hRead
  by_cases h : admitted
  · obtain ⟨chosen,hEq,hPos⟩ := nativeAcceptedOutputLinear_choosePositive P admitted read hActual
    rw [hEq h] at hPos
    exact ⟨read,hValid,hPos⟩
  · refine ⟨fun _ => 0,hZero h,?_⟩
    intro p ρ hρ
    refine ⟨fun _ => by simp,?_⟩
    simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).1

end

end QSampVerif.NativeFixedTranscript
