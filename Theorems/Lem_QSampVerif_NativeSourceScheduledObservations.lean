import Theorems.Lem_QSampVerif_NativeSourceScheduledCounterAverage
import Theorems.Lem_QSampVerif_NativeSourceScheduledFairReplay
import Theorems.Lem_QSampVerif_NativeSourceScheduledBranchMarginals
import Theorems.Lem_QSampVerif_NativeSourceHistoryBranchAverage

set_option autoImplicit false
set_option maxRecDepth 13700
set_option maxHeartbeats 4000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt HonestSourceEval
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The physical scheduled source provides all three observations from
the same logical fair histories. The current type is evaluated on the
preceding state, and the current outcome tag on the following state. -/
theorem scheduledRecorded_observations {S : QFHEScheme} {original rounds cap time w : ℕ} {f : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) (diagnosis continuation policy : ℕ)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let seedWire := ((originalCoins original rounds K bits).trans (initialInBase original rounds K bits diagnosis continuation policy)).trans
      (coreWire base reserved)
    let decode := sourceFirstDecoder code
    let tape := fun x : Qubits area => (tapeLayout original rounds K bits).read (x ∘ place)
    let work := formatInBase original rounds K bits diagnosis continuation policy
    ∀ (format : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (prepass : Layered area),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (format i).circuit (anchor i)
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seedWire tape
    ∀ (ready : Qubits w → Qubits (width original rounds K bits)) (fair : Fin w ↪ Fin extra)
      (log : ∀ t, t ≤ rounds → Qubits w → NativeArenaHistory (ScheduledHistoryReport P) t → Qubits area) (a : ℂ),
    let seed := fun s => nativeSourceHistoryInputs (original := original) (ready s)
    (∀ t ht s p, log t ht s p ∘ place = ready s) →
    (∀ t ht s p, log t ht s p ∘ (fair.trans (arenaTail P.n rounds extra)) = s) →
    (∀ t ht s p, nativeArenaHistoryRead read (log t ht s p) t = p) →
    (∀ t ht s p (j : Fin rounds), j.val < t → log t ht s p (attemptPlacement P.n rounds extra j (outcome P.n .expectedBad)) =
      markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes j (ready s)) 2) →
    (∀ t ht, X.state t = ∑ s : Qubits w, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
      Steane.spectatorAmplitude (nativeArenaPrefixChart P.n rounds extra t ht).live (log t ht s p)
        (a • nativeArenaHistoryKet ((seed s).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t p)) →
    ∀ (i : Fin rounds) (c : SourceCounters i.val K d),
      (∀ E, (X.counterEffect i.val c (arenaCore P.n rounds extra) E).re = ‖a‖^2 * ∑ s : Qubits w,
        (seed s).counterValue S reference right P C₀ d κ L modes decode code clip anchor c E) ∧
      (∀ tag, X.tagMass i.val c tag = ‖a‖^2 * ∑ s : Qubits w,
        (seed s).tagWeight S reference right P C₀ d κ L modes decode code clip anchor c tag) ∧
      (∀ b, (if b then X.tagMass i.val c .keep + X.tagMass i.val c .keepFailure else X.tagMass i.val c .testLoss + X.tagMass i.val c .testWin) =
        ‖a‖^2 * ∑ s : Qubits w, (seed s).branchWeight S reference right P C₀ d κ L modes decode code clip anchor c b) ∧
      X.mass i.val c = ‖a‖^2 * ∑ s : Qubits w, (seed s).massWeight S reference right P C₀ d κ L modes decode code clip anchor c := by
  intro K base reserved extra area place read baseWire seedWire decode tape work format anchor prepass A X ready fair log a seed
    hSeed hFair hPath hExpected hState i c
  let φ (t : ℕ) (s : Qubits w) := nativeArenaHistoryKet ((seed s).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t
  have hEffect := scheduledCounter_effectAverage (S := S) (time := time) P M hWidth diagnosis continuation policy right decode bits C₀ d κ L clip modes
    (fun j => (format j).circuit) anchor prepass i.val i.isLt.le ready fair (log i.val i.isLt.le) (φ i.val) a
      (hSeed i.val i.isLt.le) (hFair i.val i.isLt.le) (hPath i.val i.isLt.le) (hExpected i.val i.isLt.le) (hState i.val i.isLt.le)
  have hTags := scheduledCounter_tagAverage (S := S) (time := time) P M hWidth diagnosis continuation policy right decode bits C₀ d κ L clip modes
    (fun j => (format j).circuit) anchor prepass i ready fair (log (i.val+1) i.isLt) (φ (i.val+1)) a
      (hSeed _ i.isLt) (hFair _ i.isLt) (hPath _ i.isLt) (hExpected _ i.isLt) (hState _ i.isLt)
  refine ⟨fun E => hEffect.1 c E,fun tag => hTags c tag,fun b => ?_,?_⟩
  · let select (s : Qubits (width original rounds K bits)) := rspIndexedChoice C₀ K d
      ((nativeSourceHistoryInputs (original := original) s).coins S κ L) i.val = b
    have hOff (j : Fin (width original rounds K bits)) := initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy i j
    have hBranch := scheduledMarked_branchMass (S := S) (time := time) P base M hWidth i work
      (initialInBase original rounds K bits diagnosis continuation policy) hOff (originalCoins original rounds K bits)
      decode C₀ d κ L bits clip modes ((tapeLayout original rounds K bits).read) c b format anchor prepass
    have hSelected := hEffect.2 c select
    refine hBranch.trans (Eq.trans ?_ (hSelected.trans ?_))
    · apply Finset.sum_congr rfl
      intro y _
      split
      · rename_i hy
        have h : X.counts i.val y = c ∧ select (y ∘ place) := hy
        exact (@if_pos _ _ h ℝ _ _).symm
      · rename_i hy
        have h : ¬(X.counts i.val y = c ∧ select (y ∘ place)) := hy
        exact (@if_neg _ _ h ℝ _ _).symm
    apply congrArg (‖a‖^2 * ·)
    apply Finset.sum_congr rfl
    intro s _
    unfold NativeSourceHistoryInputs.branchWeight
    apply Finset.sum_congr rfl
    intro p _
    exact @ite_cond_congr ℝ _ _ _ _ _ _ rfl
  · have h := hEffect.2 c (fun _ => True)
    unfold NativeMarkedCounterTrajectory.mass
    refine Eq.trans ?_ (h.trans ?_)
    · apply Finset.sum_congr rfl
      intro y _
      split
      · rename_i hy
        have h : X.counts i.val y = c ∧ True := ⟨hy,trivial⟩
        exact (@if_pos _ _ h ℝ _ _).symm
      · rename_i hy
        have h : ¬(X.counts i.val y = c ∧ True) := fun h => hy h.1
        exact (@if_neg _ _ h ℝ _ _).symm
    apply congrArg (‖a‖^2 * ·)
    apply Finset.sum_congr rfl
    intro s _
    unfold NativeSourceHistoryInputs.massWeight
    apply Finset.sum_congr rfl
    intro p _
    exact @ite_cond_congr ℝ _ _ _ _ _ _ (propext ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
