import Theorems.Lem_QSampVerif_ProtocolTargetClearGateState
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalHadamardFlow

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The original H read takes the canonical carried clear boundary to
the next such boundary, with the original remaining resources and
retired reference retained. A checked trap hit annihilates the row. -/
theorem targetClearGateState_hadamardStep {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (choice : Fin (Last lam C) → Fin 3 → Bool)
    (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ξ : targetGatePastBasis v lam C R i.val → ℂ) (q : HWord v × HWord v) (y : HWord v)
    (hY : y ∈ strictBellWords v 1 π (fun _ => b.hadamard i)) :
    let k := targetReadGateStart lam C i.val
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let e₁ : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) := Equiv.cast (by
      change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) = _
      rw [← targetChronologicalHadamardSucc i wire hGate]
      exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt)
    let width : 1*(3*7^v+3*7^v) = targetReadPadWidth v lam C k :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm
    let U := targetChronologicalPrepare R hOut split tracks choice (some (π,b)) k
    let row (z : B (k+1)) := (U *ᵥ (targetClearGateState v lam C orders i ξ ∘ e₀))
      (Equiv.cast (congrArg NativeMeasuredWord width) (y+q.1),z)
    let ideal := targetClearGateState v lam C orders (i.val+1) (fun r => ξ r.2) ∘ e₁
    (nativeUseGroupLowWeight v (.hadamard 0) q → ∃ scalar : ℂ, row = scalar • ideal) ∧
      (¬nativeUseGroupAvoidsTrap v π (.hadamard 0) q → row = 0) := by
  intro k B e₀ e₁ width U row ideal
  let eIn := e₀.trans (targetGateHadamardInput R i wire hGate)
  let eOut := e₁.trans (targetGateHadamardOutput R i wire hGate).symm
  let Ref := TargetGateOutside v lam C R i
  let zero : Pad (Positions v) := ⟨0,0⟩
  let plain := Equiv.refl (Positions v)
  let χ (r : Ref) := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) r.1 * ξ r.2
  let ψ (l : Qubits (Width lam C)) (r : Ref) := targetLogicalStateAt lam C i.val l * χ r
  let φ (l : Qubits (Width lam C)) (r : Ref) := targetLogicalStateAt lam C (i.val+1) l * χ r
  let loaded (s : LoadedHadamardBasis v (Width lam C) Ref) :=
    encodeRegister v (Width lam C) plain (fun _ => zero) ψ s.2.1 s.2.2 *
      encryptedHadamardResource v plain zero zero s.1.1 s.1.2
  have hIn : targetClearGateState v lam C orders i ξ ∘ e₀ = loaded ∘ eIn := by
    funext u
    let x := e₀ u
    let z := targetGateBoundaryOpen R i x
    let fresh := cast (targetGateFresh_hadamard v i wire hGate) z.2.1
    have hi := targetClearGateState_open orders i ξ x
    change targetClearGateState v lam C orders i ξ x =
      encodeRegister v (Width lam C) plain (fun _ => zero) ψ z.1 z.2.2 * targetClearGateFresh v lam C orders i z.2.1 at hi
    rw [targetClearGateFresh_hadamard orders i wire hGate] at hi
    change targetClearGateState v lam C orders i ξ x = loaded (fresh,z.1,z.2.2)
    exact hi
  have hOutRow : (fun z : B (k+1) => encodeRegister v (Width lam C) plain (fun _ => zero) φ (eOut z).1 (eOut z).2) = ideal := by
    funext t
    let z := e₁ t
    let s : Ref := (z.2.1,z.2.2.2)
    change encodeRegister v (Width lam C) plain (fun _ => zero) φ z.1 s =
      targetClearGateState v lam C orders (i.val+1) (fun r => ξ r.2) z
    let logical (l : Qubits (Width lam C)) (_ : Unit) := targetLogicalStateAt lam C (i.val+1) l
    have hRef := encodeRegister_mulRef v (Width lam C) plain (fun _ => zero) logical (fun _ : Ref => ()) χ z.1 s
    have hSwap : φ = fun l r => χ r * logical l () := funext fun l => funext fun r => mul_comm _ _
    rw [hSwap,hRef]
    exact mul_comm _ _
  have h := targetChronologicalHadamard_compiledRow R hOut π split tracks b choice i wire hGate χ q y hY
  have hRow : row = fun z => (U *ᵥ (loaded ∘ eIn)) (Equiv.cast (congrArg NativeMeasuredWord width) (y+q.1),z) := by
    unfold row
    rw [hIn]
  rw [hRow,← hOutRow]
  exact h

end QSampVerif
