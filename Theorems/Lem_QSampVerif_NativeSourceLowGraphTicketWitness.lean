import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketCell
import Theorems.Lem_QSampVerif_NativeSourceRawLogRealized

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12600

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement MarkedSourcePrepass MBQCPadWord
open scoped Classical

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

private theorem rspSourceSectionCoins_graphReticket {S : QFHEScheme} {κ L bits N m : ℕ}
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (site : Fin m ↪ ℕ) (hFit : ∀ j, site j < N) (tickets : Fin m → Ticket) :
    let fresh := originalGraphReticketCoins site tickets (rspSourceSectionCoins setup cipher)
    rspSourceSectionCoins (fun i : Fin N => ((setup i).1,(fresh i.val).equatorial)) cipher = fresh := by
  intro fresh
  funext i
  by_cases hi : i < N
  · let j : Fin N := ⟨i,hi⟩
    change rspSourceSectionCoins (fun i : Fin N => ((setup i).1,(fresh i.val).equatorial)) cipher j.val = fresh j.val
    rw [rspSourceSectionCoins_fin]
    unfold fresh originalGraphReticketCoins
    rw [rspSourceSectionCoins_fin]
    rfl
  · have hAway : i ∉ Set.range site := by
      rintro ⟨j,rfl⟩
      exact hi (hFit j)
    unfold fresh originalGraphReticketCoins rspSourceSectionCoins
    simp only [dif_neg hi,Function.extend_apply' _ _ _ hAway]

/-- Open the literal source log of one admissible reticketed raw cell.
The original test openings determine its actual source witness, and the
chosen computation tickets and mask fix its full graph seed. -/
theorem graphTickets_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side]
    (P : Prover) (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap) (plans : List MBQCCopyPlan) (after : Str)
    (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel) :
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S p.security p.depth windows family)
      (hSlots : m ≤ windows.before.length) (_hFull : windows.before.length = p.side*p.side),
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    ∀ (tickets : Fin m → Ticket) (unused : Fin windows.before.length → Bool) (mask : Fin m → Bool),
    let request := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
    let answer (i : Fin windows.before.length) := if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
    let path' := path.withFreshLabels request (path.computationReplies answer)
    let log := (path'.log K).withCheckedTags p.side marks tags
    let prior := (path.log K).withCheckedTags p.side marks tags
    let later := List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++List.ofFn mask++after
    let seed := ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask)
    K = p.side*p.side → path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode →
    (∀ j : Fin m, let i := j.castLE hSlots; (family i).isSome = true →
      nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0 = (tickets j).1.2) →
    ∃ w, ProtocolSourceLogRealized S p cap later log w ∧
      w.1.drop (bits+(4*m+m)) = after ∧ originalRSPGraphSeed plans log w.1 bits = seed ∧
      K ≤ log.retained.length ∧ rspAttemptChecks p.calibration p.defect K log = rspAttemptChecks p.calibration p.defect K prior ∧
      rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side prior ∧
      ∀ reply, rspTagReplyAccepted p.side log reply = rspTagReplyAccepted p.side prior reply := by
  intro K N bits m setup cipher coins pick windows family path hSlots hFull hFit site mode tickets unused mask
    request answer path' log prior later seed hMode hRequest hDecode hCompatible
  obtain ⟨hGuards,hSeed⟩ := path.graphTickets_cell P p.calibration p.defect p.modes hMode
    coins plans marks tags hSlots hFull tickets unused hRequest
  have hWindow := rspSourceKeepWindows_spec pick K N
  have hSite (j : Fin m) : site j < N := by
    have hMem : site j ∈ rspKeptIndices pick K N := List.getElem_mem (j.isLt.trans_le hFit)
    exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hMem)).1
  let fresh := originalGraphReticketCoins site tickets coins
  let setup' (i : Fin N) : RSPAttemptSetupCoins p.bits := ((setup i).1,(fresh i.val).equatorial)
  have hCoins : rspSourceSectionCoins setup' cipher = fresh := rspSourceSectionCoins_graphReticket setup cipher site hSite tickets
  have hPathRequest : path'.request = rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup' cipher) := by
    rw [hCoins]
    rfl
  have hPrepare : sourceRequestPrepares path'.request = pick :=
    nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes fresh
  have hBefore : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares path'.request) K N := by
    rw [hPrepare]
    exact hWindow.1
  have hPrep (i : Fin windows.before.length) : sourceRequestPrepares path'.request (windows.before.get i).2 = true := by
    have hMem : (windows.before.get i).2 ∈ rspKeptIndices (sourceRequestPrepares path'.request) K N := by
      rw [← hBefore]
      exact List.mem_map_of_mem (f := Prod.snd) (List.get_mem windows.before i)
    exact (List.mem_filter.mp (List.mem_of_mem_take hMem)).2
  obtain ⟨rows,hClock,hRows,hValid,_⟩ := path'.openedRows hPrep
  have hRowsValid (row : NativeSourceOpenedRow S p.security p.depth) (hr : row ∈ rows) :
      row.valid (sourceFirstDecoder p.evalCode) (rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup' cipher)) := by
    rw [← hPathRequest,← hDecode]
    exact hValid row hr
  obtain ⟨w,hReal⟩ := nativeSourceRawLog_checkedTags_realized p cap A hCode hPackets hCap hNine later path'.trailing.1 rows
    marks tags setup' cipher (hClock.trans hWindow.2) hRows hRowsValid
  have hReal' : ProtocolSourceLogRealized S p cap later log w := by
    unfold log NativeSourceLowFixedPath.log
    rw [hPathRequest]
    exact hReal
  have hKeep : K ≤ log.retained.length := by
    have hn := path'.retained_length K N hWindow.2 hBefore
    change K ≤ ((path'.log K).withCheckedTags p.side marks tags).retained.length
    simp only [RSPAttemptLog.withCheckedTags,List.length_reverse,List.length_mapIdx,List.length_reverse]
    rw [hn,hFull,hMode]
  have hAfter : w.1.drop (bits+(4*m+m)) = after := by
    rw [← List.drop_drop,hReal'.2.1]
    let graph := List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++List.ofFn mask
    have hGraph : graph.length = 4*m+m := by simp only [graph,List.length_append,List.length_ofFn]
    change (graph++after).drop (4*m+m) = after
    rw [← hGraph,List.drop_append_length]
  have hKey : originalRSPGraphSeed plans log w.1 bits = seed := by
    by_cases hm : m = 0
    · apply Prod.ext <;> funext j <;> exact False.elim (Nat.not_lt_zero j.val (j.isLt.trans_eq hm))
    · let pre := w.1.take bits
      have hWidth : bits ≤ w.1.length := by
        have hWidth : (w.1.drop bits).length = later.length := congrArg List.length hReal'.2.1
        have hLater : later.length = 4*m+m+after.length := by simp only [later,List.length_append,List.length_ofFn]
        rw [List.length_drop,hLater] at hWidth
        omega
      have hPre : pre.length = bits := by simp only [pre,List.length_take,Nat.min_eq_left hWidth]
      have hFullTape : pre++later = w.1 := by rw [← hReal'.2.1]; exact List.take_append_drop bits w.1
      have hTape : pre++List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++List.ofFn mask++after = w.1 := by
        simpa only [later,List.append_assoc] using hFullTape
      have h := hSeed mask pre after hCompatible
      rw [hPre,hTape] at h
      have hLog : (path'.log (p.side*p.side)).withCheckedTags p.side marks tags = log := by
        exact congrArg (fun k => (path'.log k).withCheckedTags p.side marks tags) hMode.symm
      change originalRSPGraphSeed plans ((path'.log (p.side*p.side)).withCheckedTags p.side marks tags) w.1 bits = seed at h
      exact (congrArg (fun log => originalRSPGraphSeed plans log w.1 bits) hLog.symm).trans h
  exact ⟨w,hReal',hAfter,hKey,hKeep,(by simpa only [← hMode] using hGuards)⟩

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
