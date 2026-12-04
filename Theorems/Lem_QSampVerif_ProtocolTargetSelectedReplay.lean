import Theorems.Lem_QSampVerif_ProtocolTargetSelectedLiveChart
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadState
import Theorems.Lem_QSampVerif_ProtocolTargetTypedReplay

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- One original live replay boundary fixes both its physical packet
coordinates and its keys from the same absolute private pad tape. -/
def TargetSelectedReplayBoundary {v depth ambient lam : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C} {i : ℕ}
    (pads : TargetGatePadState π split tracks b i) (table : Option Str) : Prop :=
  ∃ chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C),
    table = some (tup (chart.rows global (padComponents _ ∘ pads.live))) ∧
      ∀ q w, global (chart.place (q,w)) = input.liveAt selected i (q,w)

/-- Original compiled replay with an exact authenticated row at every
boundary, obtained by advancing just the literal gate callbacks. -/
theorem targetSelectedReplay_onStrictTape {v depth ambient lam : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (p : OriginalTargetPadTape π split tracks b) (ctx seed : Str)
    (advance : Bool → Str → Str → Option Str)
    (hSeed : TargetSelectedReplayBoundary input selected global (targetGatePadStateAt π split tracks b p 0 (Nat.zero_le _)) (some seed))
    (hStep : ∀ (i : Fin (Last lam C)) (table : Str),
      let pad := targetGatePadStateAt π split tracks b p i.val i.isLt.le
      TargetSelectedReplayBoundary input selected global pad (some table) →
      TargetSelectedReplayBoundary input selected global (pad.advance i)
        (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table)) :
    ∀ k (hk : k ≤ Last lam C),
      TargetSelectedReplayBoundary input selected global (targetGatePadStateAt π split tracks b p k hk)
        (((targetLiveCompiledInstructions lam C (Last lam C) ctx).take k).foldl (targetLiveAdvance advance) (some seed)) := by
  intro k
  induction k with
  | zero => intro _; exact hSeed
  | succ k ih =>
    intro hk
    let i : Fin (Last lam C) := ⟨k,hk⟩
    let live := targetLiveCompiledInstructions lam C (Last lam C) ctx
    let replay n := (live.take n).foldl (targetLiveAdvance advance) (some seed)
    let pad := targetGatePadStateAt π split tracks b p k i.isLt.le
    obtain ⟨chart,hTable,hPlace⟩ := ih i.isLt.le
    let table := tup (chart.rows global (padComponents _ ∘ pad.live))
    have hBefore : replay i.val = some table := hTable
    obtain ⟨next,hNext,hPhysical⟩ := hStep i table ⟨chart,rfl,hPlace⟩
    let after := tup (next.rows global (padComponents _ ∘ (pad.advance i).live))
    have hAdvance : advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table = some after := hNext
    have hReplay : replay (i.val+1) = some after :=
      targetLiveCompiledTrajectory_step_accepts lam C ctx seed (Last lam C) i i.isLt table after hBefore hAdvance
    exact ⟨next,hReplay,hPhysical⟩

end QSampVerif
