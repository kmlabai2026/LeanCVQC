import Theorems.Lem_QSampVerif_NativeSourceRawTestOpenings
import Theorems.Lem_QSampVerif_NativeSourceProtectedRelabelRealized

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Classical

/-- The original raw source chronology supplies the verifier data used to
replay its grouped log. Test openings recover the original encryption
coins and both raw responses at their physical clocks. -/
theorem nativeSourceRawLog_protectedData {S : QFHEScheme} (p : RSPPublicSetup)
    (cap : ℕ) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap) (history : List NativeSourcePublicRecord)
    (rows : List (NativeSourceOpenedRow S p.security p.depth)) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    ∃ (secrets : Fin N → RSPAttemptCipherCoins S p.security p.depth) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9),
      let coins := rspSourceSectionCoins setup secrets
      let actual := rspIndexedRequest p.calibration p.defect p.modes coins
      actual = request ∧
      nativeSourceGroupedLog p.modes.length request history = nativeSourceProtectedLog p.modes.length N actual label ∧
      ∀ i < N, sourceRequestPrepares actual i = false →
        label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins
          (fun j => ((raw j).1.take cap,(raw j).2.take cap)) i := by
  intro N setup cipher request hClock hRows hValid
  let blank : NativeSourceOpenedRow S p.security p.depth := ⟨0,([],[],fun _ => false),none⟩
  let entry (i : ℕ) := rows.getD i blank
  let witness (i : ℕ) : NativeSourceRawOpening S p.security p.depth := (entry i).opening.getD (default,([],[]))
  let raw (i : ℕ) := (witness i).2
  let secrets (i : Fin N) := (witness i.val).1
  let coins := rspSourceSectionCoins setup secrets
  let label (i : ℕ) := (history.getD i ([],[],fun _ => false)).2.2
  have hLen : rows.length = N := by
    have h := congrArg List.length hClock
    simpa only [List.length_range,List.length_map] using h
  have hHistory : history.length = N := by
    rw [← hRows,List.length_map,hLen]
  have hRequest : rspIndexedRequest p.calibration p.defect p.modes coins = request :=
    rspIndexedRequest_sections p.calibration p.defect p.modes setup secrets cipher
  have hAt (i : ℕ) (hi : i < N) : (entry i).clock = i ∧ (entry i).record = history.getD i ([],[],fun _ => false) ∧ entry i ∈ rows := by
    have hiRows : i < rows.length := hLen.symm ▸ hi
    let j : Fin rows.length := ⟨i,hiRows⟩
    have hIndex : entry i = rows.get j := List.getD_eq_getElem rows blank j.isLt
    rw [hIndex]
    refine ⟨?_,?_,List.get_mem rows j⟩
    · have e := congrArg (fun ts : List ℕ => ts[i]?) hClock
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hiRows,List.getElem?_eq_getElem
        (by simpa only [List.length_range] using hi : i < (List.range N).length),List.getElem_range,
        Option.map_some,Option.some.injEq,List.get_eq_getElem] using e
    · have e := congrArg (fun ts : List NativeSourcePublicRecord => ts[i]?) hRows
      rw [List.getD_eq_getElem _ _ (hHistory.symm ▸ hi)]
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hiRows,List.getElem?_eq_getElem (hHistory.symm ▸ hi),
        Option.map_some,Option.some.injEq,List.get_eq_getElem] using e
  have hWin (i : ℕ) (hi : i < N) (hTest : sourceRequestPrepares (rspIndexedRequest p.calibration p.defect p.modes coins) i = false) :
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins
        (fun j => ((raw j).1.take cap,(raw j).2.take cap)) i := by
    rw [hCode,nativeSourceIndexedWin_clip hPackets hCap hNine]
    rw [hRequest] at hTest
    obtain ⟨hc,hr,hMember⟩ := hAt i hi
    have hv := hValid (entry i) hMember
    unfold NativeSourceOpenedRow.valid at hv
    rw [hc] at hv
    cases hReq : request i with
    | prepare axes => simp only [sourceRequestPrepares,hReq,Bool.true_eq_false] at hTest
    | test trial =>
      rw [hReq,hCode] at hv
      obtain ⟨o,ho,hw⟩ := hv
      have hWitness : witness i = o := by simp only [witness,ho,Option.getD_some]
      have hCoins : coins i = rspAttemptCoinsFromSections (setup ⟨i,hi⟩) o.1 := by
        change rspSourceSectionCoins setup secrets (⟨i,hi⟩ : Fin N).val = _
        rw [rspSourceSectionCoins_fin]
        change rspAttemptCoinsFromSections (setup ⟨i,hi⟩) (witness i).1 = _
        rw [hWitness]
      unfold rspIndexedWin
      rw [hRequest,hReq,hCoins]
      change label i 0 = trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code)
        (.test trial) (rspAttemptCoinsFromSections (setup ⟨i,hi⟩) o.1) (witness i).2.1) (witness i).2.2
      rw [hWitness]
      change (history.getD i ([],[],fun _ => false)).2.2 0 = _
      rw [← hr]
      exact hw
  have hLog : nativeSourceGroupedLog p.modes.length request history =
      nativeSourceProtectedLog p.modes.length N (rspIndexedRequest p.calibration p.defect p.modes coins) label := by
    rw [nativeSourceGroupedLog_eq_protected,hHistory,hRequest]
  exact ⟨secrets,raw,label,hRequest,hLog,hWin⟩

/-- Realize every checked-label variant of a complete original raw
source history using its opened test data. -/
theorem nativeSourceRawLog_checkedTags_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side]
    (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap) (later : Str) (history : List NativeSourcePublicRecord)
    (rows : List (NativeSourceOpenedRow S p.security p.depth)) (marks : Finset (RSPTagVertex p.side))
    (tagged : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    ∃ w, ProtocolSourceLogRealized S p cap later
      ((nativeSourceGroupedLog p.modes.length request history).withCheckedTags p.side marks tagged) w := by
  intro N setup cipher request hClock hRows hValid
  obtain ⟨secrets,raw,label,_,hLog,hWin⟩ :=
    nativeSourceRawLog_protectedData p cap hCode hPackets hCap hNine history rows setup cipher hClock hRows hValid
  change nativeSourceGroupedLog p.modes.length request history = _ at hLog
  rw [hLog]
  exact nativeSourceProtectedCheckedTags_realized p cap A hCode (rspSourceSectionCoins setup secrets) raw label later marks tagged hWin

end QSampVerif.HNTest.NativeLabel
