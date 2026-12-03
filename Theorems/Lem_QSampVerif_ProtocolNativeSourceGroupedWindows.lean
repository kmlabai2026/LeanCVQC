import Theorems.Lem_QSampVerif_ProtocolSourceAttemptGrouping
import Theorems.Lem_QSampVerif_ProtocolWeightedSourceTapePaths
import Theorems.Lem_QSampVerif_NativeSourceOriginalPathObservable

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel TriorthogonalCCZ
open scoped Classical Matrix
attribute [local irreducible] protocolScale

private theorem splitNativeSourceTape_word {a b c : ℕ} (h : c = a+b)
    (first : Qubits a) (second : Qubits b) :
    List.ofFn ((qubitsAppendEquiv a b).symm (first,second) ∘ Fin.cast h) = List.ofFn first ++ List.ofFn second := by
  rw [List.ofFn_congr h]
  exact List.ofFn_fin_append first second

/-- The all-real stopped window simulation, observed through the
grouped source record at its terminal boundary. -/
noncomputable def nativeGroupedSourceWindowValue {S : QFHEScheme} {κ L bits N : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (base : Fin N → RSPAttemptSetupCoins bits) (dummy : Fin N → RSPAttemptCipherCoins S κ L)
    (anchor : ℕ → Fin 9) (reference : Question 9) (ψ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ :=
  let coins := rspSourceSectionCoins base dummy
  let choose := rspIndexedChoice C₀ modes.length d coins
  let windows := rspSourceKeepWindows choose modes.length N
  let req := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
  let axes := fun k h => sourceRequestAxes (req (windows.before[k]?.getD ([],0)).2 h)
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let pick := nativeWindowChoice reference decode anchor axes
  let finish := nativeSourceHistoryObservable P.n windows.before.length effect
  finish (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode req
    (fun i => nativeSourcePublicTransform S κ L first next pick i.val))

theorem nativeGroupedSourceWindowValue_eq_attemptPath {S : QFHEScheme} {κ L bits N : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (base : Fin N → RSPAttemptSetupCoins bits) (dummy : Fin N → RSPAttemptCipherCoins S κ L)
    (anchor : ℕ → Fin 9) (reference : Question 9) (ψ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeGroupedSourceWindowValue P decode C₀ d modes base dummy anchor reference ψ effect =
      ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L, ∑ path : AttemptPath P 0 N,
        let out := (sourceInitialAttemptArrayEquiv P N).symm path
        let record (i : Fin N) := nativeSourceIndexedRecord decode C₀ d modes (rspSourceSectionCoins base cipher)
          (nativeSourceRawArray P out) i.val
        let φ := weightedAttemptPathState P (rspSourceSectionMessages C₀ d modes base cipher)
          (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ
        (effect ((List.finRange N).map record) * Matrix.vecMulVec φ (star φ)).trace.re :=
  nativeSourceOriginalWindows_attemptPath_observable P decode C₀ d N modes base dummy anchor reference ψ effect

/-- The source contribution to the literal protocol test is the stopped
all-real window observable with the grouped accepted continuation. -/
theorem acceptedExpectation_protocolNativeSource_groupedWindows {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound) (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (width W : ℕ) (anchor : ℕ → Fin 9) (reference : Question 9)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hNext : ∀ tape (tr : Transcript), tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    (hWidth : ∀ (seed : Qubits (V.coinLen (commonInput lam C))) (tr : Transcript),
      let x := commonInput lam C
      tr.length = V.rounds x → ∀ s : Str, V.output (V.view x (List.ofFn seed) tr) = some s → s.length = width) :
    let x := commonInput lam C
    let N := protocolPreparationPublicAttempts lam C
    let μ := protocolScale lam C.encode.length
    let κ := μ^b
    let L := protocolSourceDepth
    let bits := protocolCoinPrecision μ
    let sourceWidth := N*rspAttemptCoinWidth S κ L bits
    ∀ _hTape : V.coinLen x = sourceWidth+W,
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let p (extra : Qubits W) :=
      protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length (List.replicate sourceWidth false++List.ofFn extra))
    acceptedExpectation D (fun s => outDist V P lam C (some s)) =
      (((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹) *
        ∑ extra : Qubits W, ∑ base : Fin N → RSPAttemptSetupCoins bits,
          let modes := (p extra).modes
          let C₀ := (p extra).calibration
          let d := (p extra).defect
          let decode := sourceFirstDecoder sourceCircuit.code
          let coins := rspSourceSectionCoins base (fun _ => (default : RSPAttemptCipherCoins S κ L))
          let effect (records : List NativeSourcePublicRecord) :=
            protocolGroupedSourceEffect S (p extra) V x P
              (fun word : Str => nativeOutputWord width (some word))
              (fun o => D.accept (some (nativeOutputBits width o))) (List.ofFn extra)
              (nativeSourceGroupedLog modes.length (rspIndexedRequest C₀ d modes coins) records)
          nativeGroupedSourceWindowValue P decode C₀ d modes base (fun _ => (default : RSPAttemptCipherCoins S κ L))
            anchor reference (zeroState P.n) effect := by
  intro x N μ κ L bits sourceWidth hTape setupWidth p
  refine (acceptedExpectation_protocolNativeSource_reindex hFront hCap D P lam C width W hRounds hNext hWidth hTape).trans ?_
  apply congrArg (fun sum : ℝ => ((((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹)) * sum)
  apply Finset.sum_congr rfl
  intro extra _
  let later := List.ofFn extra
  let baseTape := List.replicate sourceWidth false ++ later
  let boundary := (offset x).length
  let plans := protocolRosterPlansFromTape lam C boundary baseTape
  let pub := family lam C
  let q := p extra
  let C₀ := q.calibration
  let d := q.defect
  let modes := q.modes
  let decode := sourceFirstDecoder sourceCircuit.code
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C boundary baseTape
  have hN : N = rspAttemptCount C₀ modes.length d :=
    (protocolPreparationPublicSetup_sameSizes pub b lam C (suffix x).length plans hGeo).2
  have hP : q = protocolPreparationFrontSetup pub b lam C (suffix x).length plans := rfl
  have hQκ : q.security = κ := rfl
  have hQL : q.depth = L := rfl
  have hQBits : q.bits = bits := rfl
  have hBoundary : sourceWidth ≤ boundary := by
    have hb := hFront.sourceCoins_le_preparationOffset lam C baseTape
    change rspAttemptCount C₀ modes.length d*rspAttemptCoinWidth S q.security q.depth q.bits ≤ boundary at hb
    rw [← hN,hQκ,hQL,hQBits] at hb
    exact hb
  obtain ⟨hCircuit,hFit,_,_,_,_,_,_,hMsgCap,_⟩ := hFront lam C baseTape
  have hCode : q.evalCode = sourceCircuit.code := congrArg (fun c : COCircuit => c.code) hCircuit
  have hPackets : SourcePacketsFit S κ L pub.packetSize pub.data pub.gates pub.reports := hFit
  have hVCap : V.msgBound x = rspHonestMessageCap q.side (rspAttemptCount C₀ modes.length d) pub.packetSize pub.reports+(suffix x).length := by
    rw [hCap]
    exact hMsgCap.trans (protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo)
  have hReports : pub.reports ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  have hNine : 9 ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  apply Finset.sum_congr rfl
  intro base _
  let dummy : Fin N → RSPAttemptCipherCoins S κ L := fun _ => default
  let baseCoins := rspSourceSectionCoins base dummy
  let effect (records : List NativeSourcePublicRecord) :=
    protocolGroupedSourceEffect S q V x P (fun word : Str => nativeOutputWord width (some word))
      (fun o => D.accept (some (nativeOutputBits width o))) later
      (nativeSourceGroupedLog modes.length (rspIndexedRequest C₀ d modes baseCoins) records)
  rw [nativeGroupedSourceWindowValue_eq_attemptPath]
  apply Finset.sum_congr rfl
  intro cipher _
  apply Finset.sum_congr rfl
  intro path _
  let source := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (base,cipher))
  let tape := source++later
  let splitMessages := rspSourceSectionMessages C₀ d modes base cipher
  let msg := protocolNativeSourceMessage S b suffix offset family lam C tape
  let coins := rspSourceSectionCoins base cipher
  let req := rspIndexedRequest C₀ d modes coins
  let out := (sourceInitialAttemptArrayEquiv P N).symm path
  let raw := nativeSourceRawArray P out
  let records := (List.finRange N).map fun i => nativeSourceIndexedRecord decode C₀ d modes coins raw i.val
  let tr := attemptPathTranscript P msg 0 N path
  have hSource : source.length = sourceWidth := List.length_ofFn
  let blank : Str := List.replicate sourceWidth false
  have hBase : blank.length = sourceWidth := List.length_replicate
  have hDrop : tape.drop sourceWidth = later := by change (source++later).drop sourceWidth = later; rw [← hSource,List.drop_left]
  have hBaseDrop : baseTape.drop sourceWidth = later := by
    change (blank++later).drop sourceWidth = later
    rw [← hBase,List.drop_left]
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceWidth boundary tape baseTape hBoundary (hDrop.trans hBaseDrop.symm)
  have hPlansQ : q = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape) := by
    change q = protocolPreparationFrontSetup pub b lam C (suffix x).length (protocolRosterPlansFromTape lam C boundary tape)
    rw [hPlans]
  have hTapeSplit : List.ofFn ((qubitsAppendEquiv sourceWidth W).symm
      ((rspCoinTapeSections S κ L bits N).symm (base,cipher),extra) ∘ Fin.cast hTape) = tape :=
    splitNativeSourceTape_word hTape _ _
  have hM (j : ℕ) (hj : j < 2*N) : msg j = splitMessages j := by
    have hm : msg j = rspIndexedMessage S q.security q.depth q.bits C₀ d modes tape j := by
      let row := protocolPreparationFrontSetup pub b lam C (suffix x).length (protocolRosterPlansFromTape lam C boundary tape)
      have hRow : row = q := hPlansQ.symm
      change rspIndexedMessage S row.security row.depth row.bits row.calibration row.defect row.modes tape j = _
      rw [hRow]
    rw [hm,hQκ,hQL,hQBits]
    exact rspSourceSectionMessages_parse C₀ d modes base cipher later j hj
  have hTr : tr.length = 2*N := by
    change (attemptPathTranscript P msg 0 N path).length = 2*N
    rw [← (pathAttemptEquiv P 0 N).apply_symm_apply path,attemptPathTranscript_eq,pathTranscript_length]
  have hLog := nativeSourceGroupedLog_eq_literal P C₀ d modes base cipher out later msg hPackets hReports hNine
  have hReplay : nativeSourceGroupedLog modes.length req records =
      protocolSourceLogOf S q (V.msgBound x) tape tr := by
    change nativeSourceGroupedLog modes.length req records =
      rspVerifierPrefixLog S q.security q.depth q.bits C₀ d modes (sourceFirstDecoder q.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    rw [hQκ,hQL,hQBits,hCode]
    change _ = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
      ((attemptPathTranscript P msg 0 N path).map fun row => row.2.take (V.msgBound x))
    change nativeSourceGroupedLog modes.length req records = rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
      ((attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)).map fun row => row.2.take (V.msgBound x)) at hLog
    have hPath : sourceInitialAttemptArrayEquiv P N out = path := (sourceInitialAttemptArrayEquiv P N).apply_symm_apply path
    rw [hPath] at hLog
    exact hLog
  have hEffect : effect records =
      nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x tape hist)).take (V.msgBound x))
        (fun hist => nativeOutputWord width (V.output (V.view x tape hist))) (2*N) (V.rounds x-2*N) tr
        (fun o => D.accept (some (nativeOutputBits width o))) := by
    have hReq : rspIndexedRequest C₀ d modes baseCoins = req :=
      rspIndexedRequest_sections C₀ d modes base dummy cipher
    simp only [effect,hReq]
    have hReal : ProtocolSourceLogRealized S q (V.msgBound x) later (nativeSourceGroupedLog modes.length req records) (tape,tr) := by
      change tr.length = 2*rspAttemptCount C₀ modes.length d ∧
        tape.drop (rspAttemptCount C₀ modes.length d*rspAttemptCoinWidth S q.security q.depth q.bits) = later ∧ _
      rw [← hN,hQκ,hQL,hQBits]
      exact ⟨hTr,hDrop,hReplay.symm⟩
    have he := hSuffix.groupedEffect_eq_literal P (fun word : Str => nativeOutputWord width (some word))
      (fun o => D.accept (some (nativeOutputBits width o))) lam C q later _ tape tr hPlansQ hReal
    have hDecodeOut (value : Option Str) : (value.bind fun word => nativeOutputWord width (some word)) = nativeOutputWord width value := by
      cases value <;> rfl
    change protocolGroupedSourceEffect S q V x P (fun word : Str => nativeOutputWord width (some word))
        (fun o => D.accept (some (nativeOutputBits width o))) later (nativeSourceGroupedLog modes.length req records) =
      nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x tape hist)).take (V.msgBound x))
        (fun hist => (V.output (V.view x tape hist)).bind fun word => nativeOutputWord width (some word))
        (2*rspAttemptCount C₀ modes.length d) (V.rounds x-2*rspAttemptCount C₀ modes.length d) tr
        (fun o => D.accept (some (nativeOutputBits width o))) at he
    have hDecode :
        (fun hist : Transcript => (V.output (V.view x tape hist)).bind fun word => nativeOutputWord width (some word)) =
        (fun hist : Transcript => nativeOutputWord width (V.output (V.view x tape hist))) :=
      funext (fun hist => hDecodeOut (V.output (V.view x tape hist)))
    rw [← hN,hDecode] at he
    exact he
  have hState := weightedAttemptPathState_congr P msg splitMessages (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path
    (zeroState P.n) (fun j _ hj => hM j (by simpa only [Nat.mul_zero,Nat.zero_add] using hj))
  let oldTape := List.ofFn ((qubitsAppendEquiv sourceWidth W).symm
    ((rspCoinTapeSections S κ L bits N).symm (base,cipher),extra) ∘ Fin.cast hTape)
  let φ := weightedAttemptPathState P splitMessages (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path (zeroState P.n)
  let observe (seed : Str) :=
    let messages := protocolNativeSourceMessage S b suffix offset family lam C seed
    let ψ := weightedAttemptPathState P messages (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path (zeroState P.n)
    let history := attemptPathTranscript P messages 0 N path
    (nativeAcceptedWeightedEffect P (fun hist => (V.next (V.view x seed hist)).take (V.msgBound x))
      (fun hist => nativeOutputWord width (V.output (V.view x seed hist))) (2*N) (V.rounds x-2*N) history
      (fun o => D.accept (some (nativeOutputBits width o))) * Matrix.vecMulVec ψ (star ψ)).trace.re
  change observe oldTape = (effect records * Matrix.vecMulVec φ (star φ)).trace.re
  rw [show oldTape = tape from hTapeSplit,hEffect]
  unfold observe
  change (_ * Matrix.vecMulVec (weightedAttemptPathState P msg _ 0 N path (zeroState P.n))
    (star (weightedAttemptPathState P msg _ 0 N path (zeroState P.n)))).trace.re = _
  rw [hState]

end QSampVerif.HNTest.NativeMeasurement
