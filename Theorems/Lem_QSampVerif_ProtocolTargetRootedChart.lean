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
          rooted.rows global keys = chart.rows B.place keys := by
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
  exact ⟨chart.transport hOriginal hBefore,chart.transport_rows hOriginal hBefore B.place global hPlaces keys⟩

end QSampVerif
