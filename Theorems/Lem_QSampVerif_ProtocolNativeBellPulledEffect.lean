import Theorems.Lem_QSampVerif_ProtocolNativeBellCommonEffect
import Theorems.Lem_QSampVerif_NativeAcceptedWeightedEffectStep
import Theorems.Lem_QSampVerif_ProtocolFixedBellRequest
import Theorems.Lem_QSampVerif_NativeSourceTerminalLogRealization
import Theorems.Lem_QSampVerif_RSPCheckedTagLog

set_option autoImplicit false
set_option maxRecDepth 12900
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Split the actual grouped terminal effect into the literal Bell
response effects. The native Bell question and quantum pullbacks are
common to every private relabeling with the same retained locations and
computation labels. Each private tag assignment selects its accepted
raw replies. The unfiltered total pullback is a positive contraction. -/
theorem protocolNativeBellPulledEffect
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1)
    (lam : ℕ) (C : TargetCircuit) (base fullBell : Str)
    {I : Type*} (log : I → RSPAttemptLog) (w : I → Str × Transcript) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let stop := 2*N
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let s := P.steps[stop]?
    ∀ (side : NeZero p.side),
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) later (log i) (w i)) →
    (∀ i, rspAttemptChecks p.calibration p.defect K (log i) = true) →
    (∀ i j, (log i).computationLabels = (log j).computationLabels) →
    (∀ i, rspVerifierTagMessage p.side (log i) = fullBell) →
    stop+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∃ B : Outcome s → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect (∑ a, B a) ∧
      (∀ a, (B a).PosSemidef) ∧
      ∀ i, protocolGroupedSourceEffect S p V x P decode weight later (log i) =
        ∑ a, if @rspTagReplyAccepted p.side side (log i) ((reply s a).take (V.msgBound x)) then B a else 0 := by
  intro x p K N stop later s side hReal hScore hLabels hBell hClock hRounds
  let msg := fullBell.take (V.msgBound x)
  let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let pOf (seed : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length seed)
  have hSource : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hSetup (i : I) : pOf (w i).1 = p := by
    have he := protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length (w i).1 base hSource (hReal i).2.1
    unfold pOf p
    rw [he]
  let msgProof (p' : RSPPublicSetup) (i : I) :=
    let t := (w i).1
    let tr := (w i).2
    let N' := rspAttemptCount p'.calibration p'.modes.length p'.defect
    let seen := rspVerifierPrefixLog S p'.security p'.depth p'.bits p'.calibration p'.defect p'.modes
      (sourceFirstDecoder p'.evalCode) t (tr.map (fun row => row.2.take (V.msgBound x)))
    tr.length = 2*N' → rspAttemptChecks p'.calibration p'.defect p'.modes.length seen = true →
    (V.next (V.view x t tr)).take (V.msgBound x) =
      (rspFixedBellRequest p'.calibration p'.modes.length p'.defect p'.side N'
        (fun j => rspAttemptCoinsAt S p'.security p'.depth p'.bits j t)).take (V.msgBound x)
  have hMessage (i : I) : (V.next (V.view x (w i).1 (w i).2)).take (V.msgBound x) = msg := by
    have hf : msgProof (pOf (w i).1) i := protocolOriginalBell_eq_fixed hFront hCap hNext lam C (w i).1 (w i).2
    rw [hSetup i] at hf
    have hs := (congrArg (rspAttemptChecks p.calibration p.defect K) (hReal i).2.2).trans (hScore i)
    refine (hf (hReal i).1 hs).trans ?_
    exact congrArg (List.take (V.msgBound x)) ((ProtocolSourceLogRealized.fixedBellMessage (hReal i)).symm.trans (hBell i))
  let E (i : I) (a : Outcome s) := nativeAcceptedWeightedEffect P
    (fun tr => (V.next (V.view x (w i).1 tr)).take (V.msgBound x))
    (fun tr => (V.output (V.view x (w i).1 tr)).bind decode)
    (stop+1) (V.rounds x-(stop+1)) ((w i).2++[(msg,reply s a)]) weight
  let valid (i : I) (a : Outcome s) := @rspTagReplyAccepted p.side side (log i) ((reply s a).take (V.msgBound x))
  have hEach (a : Outcome s) : ∃ M : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect M ∧ ∀ i, E i a = if valid i a then M else 0 :=
    protocolNativeBellCommonEffect hFront hProj hPrior hCap P decode weight hWeight lam C base
      (msg,reply s a) log w side hReal hScore hLabels hClock hRounds
  let M a := Classical.choose (hEach a)
  have hM (a : Outcome s) : IndependentEnsembleHybrid.IsEffect (M a) := (Classical.choose_spec (hEach a)).1
  let B (a : Outcome s) := (responseKraus s msg a)ᴴ * M a * responseKraus s msg a
  refine ⟨B,responseKraus_weightedContinuation_isEffect s msg M hM,fun a => (hM a).1.conjTranspose_mul_mul_same _,?_⟩
  intro i
  have hLength : V.rounds x-stop = (V.rounds x-(stop+1))+1 := by omega
  rw [hSuffix.groupedEffect_eq_literal P decode weight lam C p later (log i) (w i).1 (w i).2 (hSetup i).symm (hReal i)]
  change nativeAcceptedWeightedEffect P _ _ stop (V.rounds x-stop) (w i).2 weight = _
  rw [hLength,nativeAcceptedWeightedEffect_succ_response,hMessage i]
  apply Finset.sum_congr rfl
  intro a _
  have h : E i a = if valid i a then M a else 0 := (Classical.choose_spec (hEach a)).2 i
  change (responseKraus s msg a)ᴴ * E i a * responseKraus s msg a = if valid i a then B a else 0
  rw [h]
  cases valid i a <;> simp only [Bool.false_eq_true,if_false,if_true,Matrix.mul_zero,Matrix.zero_mul,B]

/-- The complete native Bell pullback for the checked pristine axes
and reported bits of one source history. -/
theorem protocolNativeBellPulledEffect_checkedTags
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str)
    (log : RSPAttemptLog) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let stop := 2*N
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let s := P.steps[stop]?
    ∀ [_side : NeZero p.side] (marks : Finset (RSPTagVertex p.side)),
    let A := Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel
    let tagged (a : A) := log.withCheckedTags p.side marks a
    (∀ a, ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later (tagged a) w) →
    rspAttemptChecks p.calibration p.defect K log = true →
    stop+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∃ B : Outcome s → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect (∑ a, B a) ∧
      (∀ a, (B a).PosSemidef) ∧
      ∀ r, protocolGroupedSourceEffect S p V x P decode weight later (tagged r) =
        ∑ a, if rspTagReplyAccepted p.side (tagged r) ((reply s a).take (V.msgBound x)) then B a else 0 := by
  intro x p K N stop later s side marks A tagged hReal hScore hClock hRounds
  choose w hw using hReal
  have hs (a : A) : rspAttemptChecks p.calibration p.defect K (tagged a) = true :=
    (log.withCheckedTags_score p.side marks a p.calibration p.defect K).trans hScore
  have hl (a b : A) : (tagged a).computationLabels = (tagged b).computationLabels :=
    (log.withCheckedTags_computation p.side marks a).trans (log.withCheckedTags_computation p.side marks b).symm
  have hb (a : A) : rspVerifierTagMessage p.side (tagged a) = rspVerifierTagMessage p.side log :=
    log.withCheckedTags_question p.side marks a
  exact protocolNativeBellPulledEffect hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base
    (rspVerifierTagMessage p.side log) tagged w side hw hs hl hb hClock hRounds

end QSampVerif.HNTest.NativeMeasurement
