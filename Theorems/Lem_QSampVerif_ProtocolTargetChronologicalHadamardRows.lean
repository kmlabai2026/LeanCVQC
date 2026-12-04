import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalMatrices
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardClearStep

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- A moved read matrix exposes the same clear row in the corresponding
physical word coordinate and the next carried chart. -/
theorem targetWindowMatrixMove_row {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype I'] (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (M : Matrix (NativeMeasuredWord b × J) I ℂ) (w : NativeMeasuredWord b) (ψ : I' → ℂ) :
    (fun j => (targetWindowMatrixMove width source result M *ᵥ ψ)
        (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,j)) =
      fun j => (M *ᵥ (ψ ∘ source.symm)) (w,result j) := by
  cases width
  unfold targetWindowMatrixMove
  rw [Matrix.submatrix_mulVec_equiv]
  rfl

/-- The clear row at the literal chronological Hadamard is exactly the
strict decoded native Bell row, with the unopened future and the
previously retired packet factors still in the reference. -/
theorem targetChronologicalHadamard_clearRow {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (choice : Fin (Last lam C) → Fin 3 → Bool)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : Qubits (Width lam C) → TargetGateOutside v lam C R i → ℂ) (w : HWord v) :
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
    let localIn (s : LoadedHadamardBasis v (Width lam C) (TargetGateOutside v lam C R i)) :=
      encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => zero) ψ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2
    let U := targetChronologicalPrepare R hOut split tracks choice (some (π,b)) k
    (fun z => (U *ᵥ (localIn ∘ input)) (Equiv.cast (congrArg NativeMeasuredWord width) w,z)) =
      (fun z => targetHadamardDecodedPlainInput v (Width lam C) π wire (b.hadamard i) ψ (w,result z)) := by
  intro k B e₀ e₁ input result width zero localIn U
  let r := TargetChronologicalRead.hadamard i wire hGate
  rw [show U = r.prepare R hOut split tracks choice (some (π,b)) from
    targetChronologicalPrepare_on R hOut split tracks choice (some (π,b)) r]
  let Ref := TargetGateOutside v lam C R i
  let H := loadedHadamardPreparation v (Width lam C) wire Ref
  let frame := Function.update (fun _ : Fin (Width lam C) => (false,false)) wire (b.hadamard i)
  let F := packetBankPadMatrix (Equiv.refl (Positions v))
    (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
  let M := ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H
  change (fun z => (targetWindowMatrixMove width.symm input result M *ᵥ (localIn ∘ input))
      (Equiv.cast (congrArg NativeMeasuredWord width) w,z)) = _
  rw [targetWindowMatrixMove_row]
  have hInput : (localIn ∘ input) ∘ input.symm = localIn := by
    funext x
    change localIn (input (input.symm x)) = localIn x
    rw [input.apply_symm_apply]
  rw [hInput]
  funext z
  unfold targetHadamardDecodedPlainInput targetHadamardPauliPlainInput
  rw [Matrix.mulVec_mulVec]

end QSampVerif
