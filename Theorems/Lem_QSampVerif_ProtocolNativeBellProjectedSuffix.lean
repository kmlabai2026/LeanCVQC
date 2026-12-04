import Theorems.Lem_QSampVerif_ProtocolNativeSourceSuffix
import Theorems.Lem_QSampVerif_RSPRealizedReplacementLabels
import Theorems.Lem_QSampVerif_ProtocolSourceAcceptGuard

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

/-- With the same original Bell reply and verdict, changing only the
checked source tag labels preserves the full accepted continuation. -/
theorem ProtocolNativeSourceProjectedCallbacks.weightedEffect_afterBell_eq
    {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hProjected : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) (bell : Str × Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length leftTape)
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let first := 2*N+1
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let raw (tr : Transcript) := tr.map fun row => row.2.take (V.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    left.length = 2*N → right.length = 2*N → first ≤ V.rounds x →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ side : NeZero p.side,
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw (left++[bell])) =
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw (right++[bell]))) →
    nativeAcceptedWeightedEffect P (next leftTape) (out leftTape) first (V.rounds x-first) (left++[bell]) weight =
      nativeAcceptedWeightedEffect P (next rightTape) (out rightTape) first (V.rounds x-first) (right++[bell]) weight := by
  intro x p N first sourceBits raw log next out hLeft hRight hClock hTape hLabels hBell
  let allowed (tail : Transcript) := tail.head? = some bell
  have hAppend (tail extra : Transcript) (ht : allowed tail) : allowed (tail++extra) := by
    cases tail with
    | nil => cases ht
    | cons row rest => exact ht
  have hTake (tail : Transcript) (k : ℕ) (ht : allowed tail) (hk : 0 < k) : allowed (tail.take k) := by
    cases tail with
    | nil => cases ht
    | cons row rest =>
      cases k with
      | zero => simp at hk
      | succ k => exact ht
  have hFirst (past tail : Transcript) (hp : past.length = 2*N) (ht : allowed tail) :
      (past++tail).take first = past++[bell] := by
    cases tail with
    | nil => cases ht
    | cons row rest =>
      have hRow : row = bell := Option.some.inj ht
      subst row
      rw [List.take_append,List.take_of_length_le (hp.symm ▸ Nat.le_succ (2*N)),hp]
      change past ++ (bell::rest).take (2*N+1-2*N) = _
      rw [show 2*N+1-2*N = 1 by omega]
      rfl
  have h := hProjected lam C leftTape rightTape left right allowed hAppend hTake hLeft hRight hTape
    (fun he => by change none = some bell at he; cases he) hLabels
  have hEq := h (fun tail side ht _ => by rw [hFirst left tail hLeft ht,hFirst right tail hRight ht]; exact hBell side)
  let after := V.rounds x-first
  have hClockEq : V.rounds x-2*N = after+1 := by unfold after first at *; omega
  have hReadOut (tr : Transcript) (ha : (out leftTape tr).isSome = true) :
      (V.output (V.view x leftTape tr)).isSome = true := by
    cases he : V.output (V.view x leftTape tr) with
    | none => simp [out,he] at ha
    | some _ => rfl
  apply nativeAcceptedWeightedEffect_congr_accepting_suffix
  · intro tail hLen hCan
    obtain ⟨extra,hExtra,hAccepted⟩ := hCan
    have hSize : (bell::tail).length < V.rounds x-2*N := by
      rw [hClockEq,List.length_cons]
      exact Nat.succ_lt_succ hLen
    have hMore : ((bell::tail)++extra).length = V.rounds x-2*N := by
      rw [hClockEq,List.cons_append,List.length_cons,hExtra]
    have hAcc : (V.output (V.view x leftTape (left++(bell::tail)++extra))).isSome = true := by
      exact hReadOut _ (by simpa only [List.append_assoc,List.singleton_append] using hAccepted)
    have he := hEq.2 (bell::tail) rfl hSize ⟨extra,hMore,hAcc⟩
    simpa only [next,List.append_assoc,List.singleton_append] using congrArg (List.take (V.msgBound x)) he
  · intro tail hLen
    have he := hEq.1 (bell::tail) rfl (by rw [List.length_cons,hLen,hClockEq])
    simpa only [out,List.append_assoc,List.singleton_append] using congrArg (fun z : Option Str => z.bind decode) he

/-- Compare the genuine accepted continuation of two realized source
logs at the same physical Bell reply. The two score-and-Bell
predicates may be evaluated directly on their grouped private logs. -/
theorem ProtocolNativeSourceProjectedCallbacks.weightedEffect_realizedBell_eq
    {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hProjected : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (wL wR : Str × Transcript) (later : Str)
    (logL logR : RSPAttemptLog) (bell : Str × Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length wL.1)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let first := 2*N+1
    let report := bell.2.take (V.msgBound x)
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    ProtocolSourceLogRealized S p (V.msgBound x) later logL wL →
    ProtocolSourceLogRealized S p (V.msgBound x) later logR wR →
    first ≤ V.rounds x →
    logL.computationLabels = logR.computationLabels →
    (∀ side : NeZero p.side,
      (rspAttemptChecks p.calibration p.defect K logL && @rspTagReplyAccepted p.side side logL report) =
      (rspAttemptChecks p.calibration p.defect K logR && @rspTagReplyAccepted p.side side logR report)) →
    nativeAcceptedWeightedEffect P (next wL.1) (out wL.1) first (V.rounds x-first) (wL.2++[bell]) weight =
      nativeAcceptedWeightedEffect P (next wR.1) (out wR.1) first (V.rounds x-first) (wR.2++[bell]) weight := by
  intro x p K N first report next out hL hR hClock hLabels hPass
  have hTape := hL.2.1.trans hR.2.1.symm
  refine hProjected.weightedEffect_afterBell_eq P decode weight lam C wL.1 wR.1 wL.2 wR.2 bell
    hL.1 hR.1 hClock hTape ?_ ?_
  · exact (congrArg RSPAttemptLog.computationLabels hL.2.2).trans (hLabels.trans
      (congrArg RSPAttemptLog.computationLabels hR.2.2).symm)
  · intro side
    let test (tape : Str) (past : Transcript) :=
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) tape ((past++[bell]).map fun row => row.2.take (V.msgBound x))
    have hOne (tape : Str) (tr : Transcript) (log : RSPAttemptLog)
        (h : ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,tr)) :
        test tape tr = (rspAttemptChecks p.calibration p.defect K log && @rspTagReplyAccepted p.side side log report) := by
      unfold test
      simp only [List.map_append,List.map_singleton]
      have hLen : (tr.map fun row => row.2.take (V.msgBound x)).length = 2*N := by simpa only [List.length_map] using h.1
      have he := @rspVerifierAccepted_append_completedBell S p.security p.depth p.bits p.calibration p.defect p.side side
        p.modes (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x)) report hLen
      change _ = (rspAttemptChecks p.calibration p.defect K (protocolSourceLogOf S p (V.msgBound x) tape tr) &&
        @rspTagReplyAccepted p.side side (protocolSourceLogOf S p (V.msgBound x) tape tr) report) at he
      exact he.trans (congrArg (fun q => rspAttemptChecks p.calibration p.defect K q &&
        @rspTagReplyAccepted p.side side q report) h.2.2)
    exact (hOne wL.1 wL.2 logL hL).trans ((hPass side).trans (hOne wR.1 wR.2 logR hR).symm)

/-- A failed original Bell parity test has zero accepted suffix effect
for every later test and every original raw realization of the source log. -/
theorem protocolWeightedEffect_afterBell_zero_of_tagReject
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (w : Str × Transcript) (later : Str)
    (log : RSPAttemptLog) (bell : Str × Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length w.1)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let first := 2*N+1
    let report := bell.2.take (V.msgBound x)
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    ProtocolSourceLogRealized S p (V.msgBound x) later log w →
    first ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    (∀ side : NeZero p.side, @rspTagReplyAccepted p.side side log report = false) →
    nativeAcceptedWeightedEffect P (next w.1) (out w.1) first (V.rounds x-first) (w.2++[bell]) weight = 0 := by
  intro x p K N first report next out hReal hClock hFrontLen hTag
  have hLen : (w.2++[bell]).length = first := by rw [List.length_append,List.length_singleton,hReal.1]
  apply nativeAcceptedWeightedEffect_zero_of_suffix
  intro tail hTail
  let tr := w.2++[bell]++tail
  have hTr : tr.length = V.rounds x := by
    change (w.2++[bell]++tail).length = _
    rw [List.length_append,hLen,hTail]
    omega
  change (V.output (V.view x w.1 tr)).bind decode = none
  cases he : V.output (V.view x w.1 tr) with
  | none => rfl
  | some word =>
    have hPos := (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length w.1)).2.2.2.1
    let side : NeZero p.side := ⟨hPos.ne'⟩
    have hLenFull : front.rounds (commonInput lam C) ≤ tr.length := hFrontLen.trans_eq hTr.symm
    have hOutput : (V.output (V.view (commonInput lam C) w.1 tr)).isSome = true := by
      change (V.output (V.view x w.1 tr)).isSome = true
      rw [he]
      rfl
    have hGuard := protocolFinalAccept_implies_sourceGuard hFront hPrior hCap lam C w.1 tr hLenFull hOutput side
    let raw (past : Transcript) := past.map fun row => row.2.take (V.msgBound x)
    have hTake : tr.take first = w.2++[bell] := by
      change ((w.2++[bell])++tail).take first = _
      rw [← hLen,List.take_append_length]
    change @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
      (sourceFirstDecoder p.evalCode) w.1 (raw (tr.take first)) = true at hGuard
    rw [hTake] at hGuard
    simp only [raw,List.map_append,List.map_singleton] at hGuard
    have hRawLen : (raw w.2).length = 2*N := by simpa only [raw,List.length_map] using hReal.1
    have hEq := @rspVerifierAccepted_append_completedBell S p.security p.depth p.bits p.calibration p.defect p.side side
      p.modes (sourceFirstDecoder p.evalCode) w.1 (raw w.2) report hRawLen
    change _ = (rspAttemptChecks p.calibration p.defect K (protocolSourceLogOf S p (V.msgBound x) w.1 w.2) &&
      @rspTagReplyAccepted p.side side (protocolSourceLogOf S p (V.msgBound x) w.1 w.2) report) at hEq
    rw [hReal.2.2,hTag side,Bool.and_false] at hEq
    exact Bool.noConfusion (hEq.symm.trans hGuard)

end QSampVerif.HNTest.NativeMeasurement
