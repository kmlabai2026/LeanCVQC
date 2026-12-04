import Theorems.Lem_QSampVerif_ProtocolNativeBellProjectedSuffix
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- For one fixed physical Bell reply, all passing selections of the
checked tags use the same original continuation. The common effect is
positive and contractive, and the rejected selections contribute zero. -/
theorem protocolNativeBellCommonEffect
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1)
    (lam : ℕ) (C : TargetCircuit) (base : Str) (bell : Str × Str)
    {I : Type*} (log : I → RSPAttemptLog) (w : I → Str × Transcript) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let first := 2*N+1
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let report := bell.2.take (V.msgBound x)
    ∀ (side : NeZero p.side),
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) later (log i) (w i)) →
    (∀ i, rspAttemptChecks p.calibration p.defect K (log i) = true) →
    (∀ i j, (log i).computationLabels = (log j).computationLabels) →
    first ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    let E (i : I) := nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x (w i).1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x (w i).1 tr)).bind decode)
      first (V.rounds x-first) ((w i).2++[bell]) weight
    ∃ M : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect M ∧
      ∀ i, E i = if @rspTagReplyAccepted p.side side (log i) report then M else 0 := by
  intro x p K N first later report side hReal hScore hLabels hClock hRounds E
  let accept (i : I) := @rspTagReplyAccepted p.side side (log i) report
  let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let pOf (seed : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length seed)
  have hSource : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hSetup (i : I) : pOf (w i).1 = p := by
    have he := protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length (w i).1 base hSource (hReal i).2.1
    unfold pOf p
    rw [he]
  let solve (p' : RSPPublicSetup) (w' : Str × Transcript) (log' : RSPAttemptLog) :=
    let first' := 2*rspAttemptCount p'.calibration p'.modes.length p'.defect+1
    let later' := base.drop (rspAttemptCount p'.calibration p'.modes.length p'.defect*rspAttemptCoinWidth S p'.security p'.depth p'.bits)
    ProtocolSourceLogRealized S p' (V.msgBound x) later' log' w' →
    first' ≤ V.rounds x →
    (∀ s' : NeZero p'.side, @rspTagReplyAccepted p'.side s' log' report = false) →
    nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x w'.1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x w'.1 tr)).bind decode)
      first' (V.rounds x-first') (w'.2++[bell]) weight = 0
  have hZero (i : I) (hi : accept i = false) : E i = 0 := by
    have hg : solve (pOf (w i).1) (w i) (log i) := by
      intro h hClock' hTag'
      exact protocolWeightedEffect_afterBell_zero_of_tagReject hFront hPrior hCap P decode weight lam C (w i) _ (log i)
        bell h hClock' hRounds hTag'
    rw [hSetup i] at hg
    exact hg (hReal i) hClock (fun s' => (congrArg (fun s₀ : NeZero p.side =>
      @rspTagReplyAccepted p.side s₀ (log i) report) (Subsingleton.elim s' side)).trans hi)
  let compare (p' : RSPPublicSetup) (i j : I) :=
    let first' := 2*rspAttemptCount p'.calibration p'.modes.length p'.defect+1
    ProtocolSourceLogRealized S p' (V.msgBound x) later (log i) (w i) →
    ProtocolSourceLogRealized S p' (V.msgBound x) later (log j) (w j) →
    first' ≤ V.rounds x →
    (∀ s' : NeZero p'.side,
      (rspAttemptChecks p'.calibration p'.defect p'.modes.length (log i) && @rspTagReplyAccepted p'.side s' (log i) report) =
      (rspAttemptChecks p'.calibration p'.defect p'.modes.length (log j) && @rspTagReplyAccepted p'.side s' (log j) report)) →
    nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x (w i).1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x (w i).1 tr)).bind decode)
      first' (V.rounds x-first') ((w i).2++[bell]) weight =
    nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x (w j).1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x (w j).1 tr)).bind decode)
      first' (V.rounds x-first') ((w j).2++[bell]) weight
  have hSame (i j : I) (hi : accept i = true) (hj : accept j = true) : E i = E j := by
    have h : compare (pOf (w i).1) i j := by
      intro hLi hRj hClock' hPass
      exact hProj.weightedEffect_realizedBell_eq P decode weight lam C (w i) (w j) later (log i) (log j)
        bell hLi hRj hClock' (hLabels i j) hPass
    rw [hSetup i] at h
    apply h (hReal i) (hReal j) hClock
    intro s'
    have hi' : @rspTagReplyAccepted p.side s' (log i) report = true := hi
    have hj' : @rspTagReplyAccepted p.side s' (log j) report = true := hj
    rw [hScore i,hScore j,hi',hj']
  by_cases hPassed : ∃ i, accept i = true
  · obtain ⟨i,hi⟩ := hPassed
    refine ⟨E i,nativeAcceptedWeightedEffect_isEffect P _ _ first (V.rounds x-first) ((w i).2++[bell]) weight hWeight,?_⟩
    intro j
    change E j = if accept j then E i else 0
    cases hJ : accept j
    · exact hZero j hJ
    · exact hSame j i hJ hi
  · refine ⟨0,?_,?_⟩
    · let _ : DecidableEq (Qubits P.n) := Classical.decEq _
      exact ⟨Matrix.PosSemidef.zero,by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
    · intro i
      have hi : accept i = false := Bool.eq_false_of_not_eq_true (fun h => hPassed ⟨i,h⟩)
      change E i = if accept i then 0 else 0
      rw [hi]
      exact hZero i hi

end QSampVerif.HNTest.NativeMeasurement
