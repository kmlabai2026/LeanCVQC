import Theorems.Lem_QSampVerif_MBQCCompiledNativeOutput
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace MBQCRecordedCopy

variable {rows cols n : ℕ}

def edgeRecord (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (edge : BrickworkEdge) : RoundRecord n :=
  let s := if h : edge.inGrid rows cols then some (L.edgeStep edge h) else none
  match edge with
  | .vertical .. => (s,([],[]))
  | .horizontal r c => (s,(List.ofFn (phaseBits (B.horizontalMessage r c)),[B.report r c]))

private theorem blank_load (ψ : QState n) : loadX [] (padEnc []) ψ = ψ := by
  funext x
  change ψ (fun i => xor (x i) false) = ψ x
  simp

private theorem edgeRecord_run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (edge : BrickworkEdge) (ψ : QState n) :
    replayRecord ψ (edgeRecord L B edge) = TrapCopy.edgeResponse L B ψ edge := by
  by_cases h : edge.inGrid rows cols
  · cases edge with
    | vertical r c =>
      simp only [edgeRecord, TrapCopy.edgeResponse, dif_pos h, replayRecord, rawResponse]
      let s := L.edgeStep (.vertical r c) h
      change (fun x => if s.outW.map x = [] then runLayered s.circ (loadX s.inW (padEnc []) ψ) x else 0) =
        runLayered s.circ ψ
      have hin : s.inW = [] := rfl
      have hout : s.outW = [] := rfl
      simp only [hin,hout,List.map_nil,if_true,blank_load]
    | horizontal r c =>
      let s := L.edgeStep (.horizontal r c) h
      let a : Qubits s.outW.length := fun _ => B.report r c
      have hWord : reply (some s) a = [B.report r c] := rfl
      have hz := rawResponse_reply (some s) (List.ofFn (phaseBits (B.horizontalMessage r c))) a ψ
      rw [hWord] at hz
      simp only [edgeRecord, TrapCopy.edgeResponse, dif_pos h,replayRecord]
      exact hz
  · cases edge <;> simp only [edgeRecord, TrapCopy.edgeResponse, dif_neg h, replayRecord, rawResponse]

def edgeRecords (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) : List (RoundRecord n) :=
  (brickworkEdges rows cols).map (edgeRecord L B)

theorem edgeRecords_steps (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) :
    (edgeRecords L B).map Prod.fst = L.schedule.map some := by
  rw [edgeRecords, MBQCQuantumGrid.schedule,List.map_map,List.map_map]
  rw [← List.attach_map_val (f := Prod.fst ∘ edgeRecord L B)]
  apply List.map_congr_left
  intro e _
  have hf := brickworkEdges_inGrid rows cols e.property
  rcases e with ⟨e,he⟩
  cases e <;> simp only [Function.comp_apply,edgeRecord,dif_pos hf]

theorem edgeRecords_run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ψ : QState n) :
    (edgeRecords L B).foldl replayRecord ψ = (brickworkEdges rows cols).foldl (TrapCopy.edgeResponse L B) ψ := by
  rw [edgeRecords,List.foldl_map]
  congr 1
  funext φ e
  exact edgeRecord_run L B e φ

def terminalRecords (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (last : Fin cols) :
    List (RoundRecord n) :=
  (List.finRange rows).map fun r =>
    (some (L.downgradePorts r last).step, (MBQCNativeTerminal.packet (fun r : Fin rows => B.outputKey cols r.val) r,[]))

theorem terminalRecords_steps (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (h : 0 < cols) :
    (terminalRecords L B ⟨cols-1,by omega⟩).map Prod.fst = L.downgradeSchedule.map some := by
  rw [MBQCQuantumGrid.downgradeSchedule, dif_pos h, List.ofFn_eq_map, terminalRecords, List.map_map, List.map_map]
  rfl

theorem terminalRecords_run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (last : Fin cols)
    (ψ : QState n) :
    (terminalRecords L B last).foldl replayRecord ψ =
      (List.finRange rows).foldl (MBQCNativeTerminal.response L last (fun r => B.outputKey cols r.val)) ψ := by
  rw [terminalRecords,List.foldl_map]
  congr 1

/-- A rejecting trap trace has zero physical state when the adaptive
records are the actual copy records with the verifier's replay. This
applies in any larger disjoint placement by the remap-fiber theorem. -/
theorem adaptiveTrap_reject {P : Prover} {rows cols : ℕ} (L : MBQCQuantumGrid rows cols P.n)
    (next : Transcript → Str) (i k : ℕ) (a : Path P i k) (tr : Transcript)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (color : Bool) (hChoice : B.choice = .trap color)
    (ket : Fin P.n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = TrapCopy.Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ))
    (hRecorded : adaptiveRecords P next i k a tr = edgeRecords L B) (hReject : B.accepts cols = false) :
    (adaptivePath P next i k a tr (TrapCopy.wireProduct ket)).2 = 0 := by
  have h := congrArg Prod.snd (adaptivePath_eq_replay P next i k a tr (TrapCopy.wireProduct ket))
  dsimp only at h
  rw [h,hRecorded,edgeRecords_run]
  exact TrapCopy.brickwork_reject_zero L B hRows color hChoice ket hInitial hFresh hReject

end MBQCRecordedCopy

end

end QSampVerif
