import Theorems.Lem_QSampVerif_RSPMBQCTrapCompleteness
import Theorems.Lem_QSampVerif_MBQCRealCopyResult
import Theorems.Lem_QSampVerif_MBQCCopyOutputMarginal

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCSharedRecords MBQCPadWord
open MBQCRecordedCopy MBQCCopyOutputMarginal
open scoped Matrix Classical

noncomputable section

theorem dimensions_at (plans : List MBQCCopyPlan) (i : Fin (dimensions plans).length) :
    (dimensions plans)[i] = (planAt plans i).dimensions := by
  change (plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt = _
  rw [List.getElem_map]

/-- The compact honest trajectory outputs the ordered joint Pauli-keyed
resource state on the selected real copy banks. The original branch
Born mass includes every unselected copy and its recorded reports. -/
theorem compact_selected_output_dependent {K total : ℕ} {width : Fin K → ℕ} (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (select : Fin K ↪ Fin (dimensions plans).length) (gates : ∀ j, List (Option (Instr (width j))))
    (hPlan : ∀ j, planAt plans (select j) = fixedGateSlotCopyPlan (gates j) none)
    (order : Fin total ≃ (j : Fin K) × Fin (dimensions plans)[select j].1)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let actual := adaptiveRecords P next 0 k a sourceTrace
    let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
    let hD (j : Fin K) : copies[select j] = (fixedGateSlotCopyPlan (gates j) none).dimensions :=
      (dimensions_at plans (select j)).trans (congrArg MBQCCopyPlan.dimensions (hPlan j))
    let localOut (j : Fin K) := terminalAddress copies[select j] (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
    let out := outputWires bank hSep select localOut order
    let result := outputProduct order (fun j => fixedTarget copies[select j] (by rw [hD]; rfl) (B (select j)) (gates j))
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    let final := (adaptivePath P next 0 k a sourceTrace initial).2
    actual = placedRecords bank (jobs copies B) →
    referenceMarginal out (Matrix.vecMulVec final (star final)) =
      (bornWeight final : ℂ) • Matrix.vecMulVec result (star result) := by
  intro copies m P bank hSep actual B hD localOut out result initial final hRecords
  let full := sourceTrace ++ actual.map Prod.snd
  let ket := inputKet (n := P.n) plans keys
  let localKet (j : Fin copies.length) := ket ∘ bank j
  let spectator := unusedProduct bank ket
  let v (j : Fin copies.length) := TrapCopy.wireProduct (localKet j)
  let evolved := localRecords v (jobs copies B)
  let target (j : Fin K) := fixedTarget copies[select j] (by rw [hD]; rfl) (B (select j)) (gates j)
  have hSplit : initial = copyProduct bank v spectator := preparation_split bank hSep ket
  have hPassive (j : Fin copies.length) (u w : Qubits P.n)
      (h : ∀ q, q ∉ Set.range (bank j) → u q = w q) : spectator u = spectator w :=
    unusedProduct_independent bank ket j u w h
  have hFinal : final = copyProduct bank evolved spectator := by
    change (adaptivePath P next 0 k a sourceTrace initial).2 = _
    rw [hSplit]
    exact adaptivePath_copyProducts P next 0 k a sourceTrace bank hSep v spectator hPassive (jobs copies B) hRecords
  have hEach (j : Fin K) : bornWeight (target j) = 1 ∧ ∃ discard : QState copies[select j].coreWidth,
      (∀ u, evolved (select j) u = target j (u ∘ localOut j) * discard u) ∧
      (∀ u w : Qubits copies[select j].coreWidth, (∀ q, q ∉ Set.range (localOut j) → u q = w q) → discard u = discard w) := by
    let i := select j
    let d := copies[i]
    let hCols : 0 < d.2 := by rw [show d = _ from hD j]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan]
    let L : MBQCQuantumGrid d.1 d.2 d.coreWidth := MBQCQuantumGrid.affine d.1 d.2
    obtain ⟨hData,hWork⟩ := local_inputKet plans sourceTrace.length m le_rfl (show m+m*7 ≤ P.n from le_rfl) keys mask V x full i
    have hReal (r : Fin d.1) (c : Fin d.2) : localKet i (L.data (r,c)) = MBQCRealTrajectory.freshKet (B i) r c := by
      have he := hData r c
      change localKet i (L.data (r,c)) = padXT ((B i).initial r.val c.val).1 ((B i).initial r.val c.val).2 *ᵥ
        (RSPCopyShape.inputMode (planAt plans i).shape.trapColor r.val c.val).plain at he
      rw [hPlan j] at he
      exact he
    have hRows : (B i).rows = d.1 := copy_rows plans sourceTrace.length i
    have hChoice : (B i).choice = (fixedGateSlotCopyPlan (gates j) none).choice :=
      (replay_choice plans sourceTrace.length keys mask V x full i).trans (congrArg MBQCCopyPlan.choice (hPlan j))
    have hLocal : evolved i = (terminalRecords L (B i) ⟨d.2-1,by omega⟩).foldl replayRecord
        ((edgeRecords L (B i)).foldl replayRecord (v i)) := by
      rw [show evolved i = _ from localRecord_eq copies B v i]
      have hTerm : localTerminal copies B i = terminalRecords L (B i) ⟨d.2-1,by omega⟩ := dif_pos hCols
      rw [hTerm]
      rfl
    obtain ⟨hNorm,discard,hFactor,hOff⟩ := affine_fixed_output d (B i) hRows (gates j) (hD j) hChoice (localKet i) hReal hWork
    exact ⟨hNorm,discard,fun u => (congrFun hLocal u).trans (hFactor u),hOff⟩
  choose discard hFactor hDiscard using fun j => (hEach j).2
  rw [hFinal]
  exact copyProduct_outputMarginal bank hSep select localOut order evolved spectator hPassive target
    (fun j => (hEach j).1) discard hFactor hDiscard

abbrev compact_selected_output {n K total : ℕ} (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (select : Fin K ↪ Fin (dimensions plans).length) (gates : Fin K → List (Option (Instr n)))
    (hPlan : ∀ j, planAt plans (select j) = fixedGateSlotCopyPlan (gates j) none)
    (order : Fin total ≃ (j : Fin K) × Fin (dimensions plans)[select j].1)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :=
  compact_selected_output_dependent (width := fun _ => n) plans keys mask V x next sourceTrace select gates hPlan order k a

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
