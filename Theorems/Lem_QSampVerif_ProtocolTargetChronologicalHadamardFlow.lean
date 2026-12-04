import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalHadamardRows
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The original chronological H clear row yields either the next
compiled logical state with its same carried amplitude, or zero. The
separate trap statement also applies at the first high-weight read. -/
theorem targetChronologicalHadamard_compiledRow {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (choice : Fin (Last lam C) → Fin 3 → Bool)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ξ : TargetGateOutside v lam C R i → ℂ) (q : HWord v × HWord v) (y : HWord v)
    (hY : y ∈ strictBellWords v 1 π (fun _ => b.hadamard i)) :
    let k := targetReadGateStart lam C i.val
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let e₁ : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) := Equiv.cast (by
      change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) = _
      rw [← targetChronologicalHadamardSucc i wire hGate]
      exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt)
    let input := e₀.trans (targetGateHadamardInput R i wire hGate)
    let result := e₁.trans (targetGateHadamardOutput R i wire hGate).symm
    let width : 1*(3*7^v+3*7^v) = targetReadPadWidth v lam C k :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm
    let zero : Pad (Positions v) := ⟨0,0⟩
    let ψ (c : Qubits (Width lam C)) r := targetLogicalStateAt lam C i c * ξ r
    let φ (c : Qubits (Width lam C)) r := targetLogicalStateAt lam C (i.val+1) c * ξ r
    let localIn (s : LoadedHadamardBasis v (Width lam C) (TargetGateOutside v lam C R i)) :=
      encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => zero) ψ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2
    let U := targetChronologicalPrepare R hOut split tracks choice (some (π,b)) k
    let row := fun z => (U *ᵥ (localIn ∘ input)) (Equiv.cast (congrArg NativeMeasuredWord width) (y+q.1),z)
    let ideal := fun z => encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => zero) φ
      (result z).1 (result z).2
    (nativeUseGroupLowWeight v (.hadamard 0) q → ∃ scalar : ℂ, row = scalar • ideal) ∧
      (¬nativeUseGroupAvoidsTrap v π (.hadamard 0) q → row = 0) := by
  intro k B e₀ e₁ input result width zero ψ φ localIn U row ideal
  have hRow := targetChronologicalHadamard_clearRow R hOut π split tracks b choice i wire hGate ψ (y+q.1)
  change row = (fun z => targetHadamardDecodedPlainInput v (Width lam C) π wire (b.hadamard i) ψ (y+q.1,result z)) at hRow
  constructor
  · intro hLow
    have h := targetHadamardDecodedPlainInput_lowWeight v (Width lam C) π wire (b.hadamard i) ψ q y hY hLow
    have hLogical : logicalHadamardAt wire ψ = φ := by
      funext a r
      simp only [φ,targetLogicalStateAt_succ lam C i a,hGate,logicalInstruction,ψ,logicalHadamardAt,
        Finset.sum_mul,mul_assoc]
    rw [hLogical] at h
    have hOuter := hRow.trans (congrArg (fun χ => χ ∘ result) h)
    split at hOuter
    · exact ⟨_,hOuter⟩
    · exact ⟨0,hOuter.trans (by rw [zero_smul]; rfl)⟩
  · intro hTrap
    have h := targetHadamardDecodedPlainInput_trapZero v (Width lam C) π wire (b.hadamard i) ψ q y hY hTrap
    exact hRow.trans (congrArg (fun χ => χ ∘ result) h)

end QSampVerif
