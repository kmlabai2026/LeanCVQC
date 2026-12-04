import Theorems.Lem_QSampVerif_ProtocolTargetClearHadamardCharts

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The original H read sends the arbitrary carried live state to the
next gate and keeps the original unopened bank as a tensor factor. -/
theorem targetClearLoadedGate_hadamardRow {v lam : ℕ} {C : TargetCircuit} (R : Type)
    [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (selected : Fin (Last lam C) → Fin 3 → Bool) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ψ : TargetGateLivePast v lam C R i → ℂ) (w : HWord v) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let k := targetReadGateStart lam C i.val
    let beginChart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let endChart : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast ((congrArg B (targetChronologicalHadamardSucc i wire hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b)) k
    let carried := targetClearLoadedHadamardGateBranch π i wire hGate (b.hadamard i) w ψ
    (fun z => (U *ᵥ (targetClearLoadedGate orders i ψ ∘ beginChart))
      (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) =
      targetClearLoadedGate orders (i.val+1) carried ∘ endChart := by
  intro B k beginChart endChart width U carried
  let input := beginChart.trans (targetGateHadamardInput R i wire hGate)
  let output := endChart.trans (targetGateHadamardOutput R i wire hGate).symm
  let Ref := TargetGateOutside v lam C R i
  let future := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1))
  let ψFull (x : RegisterBasis v (Width lam C) × Ref) := future x.2.1 * ψ (x.1,x.2.2)
  let φ (s : LoadedHadamardBasis v (Width lam C) Ref) :=
    ψFull s.2 * encryptedHadamardResource v (Equiv.refl (Positions v)) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2
  have hInput : targetClearLoadedGate orders i ψ ∘ beginChart = φ ∘ input :=
    funext fun x => targetClearLoadedHadamard_open R orders i wire hGate ψ (beginChart x)
  rw [hInput]
  have hRow := targetChronologicalHadamard_arbitraryRow R hOut π split tracks b selected i wire hGate ψFull w
  refine hRow.trans ?_
  funext x
  exact targetClearLoadedHadamard_close R π orders i wire hGate (b.hadamard i) w ψ (endChart x)

end QSampVerif
