import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetChartTransport
import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootedStep

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- Transport the current logical addresses to the chart rooted at one
accepted CCZ preparation job, retaining each physical address and mask. -/
theorem targetRootedLiveChart {ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    let logical := ambientWidth C.n (targetTicketBits lam C)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C),
      R.roster = B.roster →
      let k := targetCCZRootOrdinal lam C i.val
      let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
        (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operand hGate)).choose
      let root := R.rootAt ⟨k,hk⟩
      let P := root.layout
      let actual := cczGlobalJobs depth root.before root.after
      let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
        actual P.tapes P.keys P.tapes_length P.dataFits P.keysFit
      ∀ (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) jobs)
        (keys : Fin logical → Pad (Positions v)),
        ∃ rooted : LivePreparedRoster v depth logical root.before.length actual,
          rooted.rows global keys = chart.rows B.place keys ∧
          rooted.place.trans global = chart.place.trans B.place := by
  intro μ v depth jobs logical B R hJobs hRoster k hk root P actual global chart keys
  have hIndex : (cczRootJobIndices R.jobs)[k] = targetInstructionRosterBase lam C i.val := by
    have h : (cczRootJobIndices R.jobs)[k]? = some (targetInstructionRosterBase lam C i.val) := by
      rw [hJobs]
      exact targetCCZRootOrdinal_at lam C i operand hGate
    rwa [List.getElem?_eq_getElem hk,Option.some.injEq] at h
  have hOriginal : jobs = actual := hJobs.symm.trans root.jobsEq
  have hBefore : targetInstructionRosterBase lam C i.val = root.before.length := hIndex.symm.trans root.prefixLength.symm
  have hBank : B.roster = P.roster := hRoster.symm.trans root.rosterEq.symm
  have hPlaces : ∀ a, B.place a = global (transportPreparedRosterAddress hOriginal a) :=
    preparationRosterWire_transport v depth ambient hOriginal B.bits B.base B.sourceRounds P.bits P.base P.sourceRounds
      B.perm P.π B.tapes B.keys P.tapes P.keys B.tapesLength P.tapes_length B.dataFits P.dataFits B.keysFit P.keysFit hBank
  refine ⟨chart.transport hOriginal hBefore,chart.transport_rows hOriginal hBefore B.place global hPlaces keys,?_⟩
  apply Function.Embedding.ext
  intro p
  exact (hPlaces (chart.place p)).symm

/-- Return an updated CCZ survivor chart to the common original roster,
retaining the exact physical packet addresses and their encoded records. -/
theorem targetRootedChart_toLayout {ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    let logical := ambientWidth C.n (targetTicketBits lam C)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C),
      R.roster = B.roster →
      let k := targetCCZRootOrdinal lam C i.val
      let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
        (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operand hGate)).choose
      let root := R.rootAt ⟨k,hk⟩
      let P := root.layout
      let actual := cczGlobalJobs depth root.before root.after
      let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
        actual P.tapes P.keys P.tapes_length P.dataFits P.keysFit
      ∀ (cut : ℕ) (rooted : LivePreparedRoster v depth logical cut actual),
        ∃ chart : LivePreparedRoster v depth logical cut jobs,
          chart.place.trans B.place = rooted.place.trans global ∧
          ∀ keys : Fin logical → Pad (Positions v), chart.rows B.place keys = rooted.rows global keys := by
  intro μ v depth jobs logical B R hJobs hRoster k hk root P actual global cut rooted
  have hOriginal : actual = jobs := root.jobsEq.symm.trans hJobs
  have hBank : P.roster = B.roster := root.rosterEq.trans hRoster
  have hPlaces : ∀ a, global a = B.place (transportPreparedRosterAddress hOriginal a) :=
    preparationRosterWire_transport v depth ambient hOriginal P.bits P.base P.sourceRounds B.bits B.base B.sourceRounds
      P.π B.perm P.tapes P.keys B.tapes B.keys P.tapes_length B.tapesLength P.dataFits B.dataFits P.keysFit B.keysFit hBank
  refine ⟨rooted.transport hOriginal rfl,?_,fun keys => rooted.transport_rows hOriginal rfl global B.place hPlaces keys⟩
  apply Function.Embedding.ext
  intro p
  exact (hPlaces (rooted.place p)).symm

end QSampVerif
