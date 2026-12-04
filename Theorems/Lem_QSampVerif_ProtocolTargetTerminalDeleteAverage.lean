import Theorems.Lem_QSampVerif_ProtocolTargetTerminalDeletion

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ Distillation CCZInjection RealCompilerLayout
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev TerminalEnd (lam : ℕ) (C : TargetCircuit) :=
  physicalReadPathEnd (targetReadGateStart lam C (compiledTargetWord lam C).length) C.outW.length

private abbrev CompilerWork (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :=
  RegisterBasis v (targetGoodWorkWidth lam C hOut)

private abbrev DeleteWork (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (R : Type*) :=
  TargetTerminalDeleteBasis v lam C (CompilerWork v lam C hOut × R) (TerminalEnd lam C)

/-- Average the original live work pads on the actual remaining
terminal chart. An arbitrary fixed ciphertext operator, including the
complete original adaptive replies, gives the same scalar multiple of
the compiled sample law for every decoded output. -/
theorem targetTerminalDeleteWorkAverage {v lam : ℕ} {C : TargetCircuit} {R B : Type*}
    [Fintype R] [DecidableEq R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (source : R → ℂ)
    (F : Matrix B (DeleteWork v lam C hOut R) ℂ) (output : Qubits C.outW.length) :
    let W := CompilerWork v lam C hOut
    let T := DeleteWork v lam C hOut R
    let P := Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v
    let e : T ≃ W × R := targetTerminalDeleteResidual v lam C (W × R)
    let pad (p : P) := packetBankPadMatrix π (fun i => padComponents _ (p i)) ⊗ₖ (1 : Matrix R R ℂ)
    let ψ := targetGoodTerminalAmplitude v lam C hOut source output
    let G := F.submatrix id e.symm
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
      amplitudeDensity (F *ᵥ ((pad p).submatrix e e *ᵥ (ψ ∘ e)))) =
    (compiledTargetLaw lam C (some (List.ofFn output)) : ℂ) •
      physicalConjugation G (liveReference W (amplitudeDensity source)) := by
  intro W T P e pad ψ G
  have hPad (p : P) : (pad p).submatrix e e *ᵥ (ψ ∘ e) = ((pad p) *ᵥ ψ) ∘ e := by
    rw [Matrix.submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  have hOuter (p : P) : F *ᵥ (((pad p) *ᵥ ψ) ∘ e) = G *ᵥ ((pad p) *ᵥ ψ) :=
    (Matrix.submatrix_mulVec_equiv F ((pad p) *ᵥ ψ) id e.symm).symm
  have hRows (p : P) :
      amplitudeDensity (F *ᵥ ((pad p).submatrix e e *ᵥ (ψ ∘ e))) =
        physicalConjugation G (pad p * amplitudeDensity ψ * (pad p)ᴴ) := by
    rw [hPad,hOuter,amplitudeDensity,← physicalConjugation_dyad G,← physicalConjugation_dyad (pad p)]
    rfl
  simp only [hRows,← map_sum,← map_smul]
  have hWork := targetGoodTerminal_work_average v lam C hOut π source output
  exact congrArg (physicalConjugation G) hWork

end

end QSampVerif
