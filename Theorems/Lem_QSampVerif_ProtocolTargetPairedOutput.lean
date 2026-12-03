import Theorems.Lem_QSampVerif_ProtocolTargetPairedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetFromRetained

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode

/-- The literal terminal decoder consumes only its original clipped
measurements and the final live packet keys. -/
noncomputable def targetTerminalDecodeFromTranscript {v : ℕ} (lam : ℕ) (C : TargetCircuit)
    (start cap : ℕ) (π : Equiv.Perm (Positions v)) (keys : Fin (targetTerminalWires lam C).length → Pad (Positions v))
    (tr : List (Str × Str)) : Option Str :=
  targetTerminalOutput (List.ofFn fun i : Fin (targetTerminalWires lam C).length =>
    let raw := (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take cap
    if 3*7^v ≤ raw.length then MeasurementBasis.z.decode v π (keys i)
      (nativeRawPacket (reports := 1) (fun j => raw.getD j.val false) 0) else none)

/-- The exact final output specification at a fixed accepted CCZ view.
The initializer and gate replay have already been executed. -/
def TargetFinalOutputOnLiveTable {v ambient : ℕ} (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (start : ℕ) (tape : Str) (tr : List (Str × Str)) (π : Equiv.Perm (Positions v)) (current : Option Str) : Prop :=
  let x := commonInput lam C
  let view := V.view x tape tr
  (current = none → V.output view = none) ∧
  ∀ (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin ambient)
    (keys : Fin (targetTerminalWires lam C).length → Pad (Positions v))
    (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length),
    current = some (tup live) →
    (∀ i : Fin (targetTerminalWires lam C).length,
      live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (keys i)) →
    V.output view = targetTerminalDecodeFromTranscript lam C start (V.msgBound x) π keys tr

/-- Identical successful live tables describe identical terminal
packet placements and keys on both sides. If the live replay rejected,
both literal output callbacks reject. -/
theorem targetFinalOutput_eq_of_paired_live {v depth ambient : ℕ}
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (start completed : ℕ)
    (leftTape rightTape : Str) (left right : List (Str × Str))
    (π : Equiv.Perm (Positions v)) (currentL currentR : Option Str)
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hL : TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start leftTape left π currentL)
    (hR : TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start rightTape right π currentR)
    (hCurrent : currentL = currentR)
    (hTyped : ∀ state ∈ currentL,
      ∃ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C completed) (protocolPreparationJobs lam C))
        (pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), state = tup (chart.rows B.place pads))
    (hRaw : ∀ j, protocolTargetTerminalStart start lam C ≤ j →
      (left.getD j ([],[])).2.take (V.msgBound (commonInput lam C)) =
      (right.getD j ([],[])).2.take (V.msgBound (commonInput lam C))) :
    V.output (V.view (commonInput lam C) leftTape left) = V.output (V.view (commonInput lam C) rightTape right) := by
  subst currentR
  cases hLive : currentL with
  | none => exact (hL.1 hLive).trans (hR.1 hLive).symm
  | some state =>
    obtain ⟨chart,pads,hChart⟩ := hTyped state (by rw [hLive]; simp)
    let live := chart.rows B.place pads
    let wires := targetTerminalWires lam C
    let place (i : Fin wires.length) (j : Fin (3*7^v)) := B.place (chart.place (wires[i],j))
    let keys (i : Fin wires.length) := pads wires[i]
    have hAt (i : Fin wires.length) : wires[i].val < live.length := by
      simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using wires[i].isLt
    have hPacket (i : Fin wires.length) : live[wires[i].val]'(hAt i) = targetLivePacket (place i) (keys i) :=
      targetLiveRecords_at _ _ _
    have hState : currentL = some (tup live) := hLive.trans (congrArg some hChart)
    rw [hL.2 live place keys hAt hState hPacket,hR.2 live place keys hAt hState hPacket]
    simp only [targetTerminalDecodeFromTranscript,hRaw _ (Nat.le_add_right ..)]

end QSampVerif
