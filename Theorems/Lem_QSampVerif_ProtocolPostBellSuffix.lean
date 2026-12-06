import Theorems.Lem_QSampVerif_ProtocolPreparedLabelSuffix
import Theorems.Lem_QSampVerif_ProtocolPostBellFront

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
attribute [local irreducible] protocolScale

/-- Replace a completed, accepted source prefix by another accepted source
prefix with the same chronological retained labels and later private coins.
All accepted output and all commands leading to it are preserved from the
round after the original Bell report. -/
def ProtocolPostBellSuffixCallbacksUsing {A : Type} (labels : RSPAttemptLog → A) (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript),
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let raw (tr : Transcript) := tr.map fun row => row.2.take (V.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    let after := V.rounds x-start
    left.length = start → right.length = start →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    labels (log leftTape left) = labels (log rightTape right) →
    (∀ (_ : NeZero p.side),
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw left) = true ∧
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw right) = true) →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++replayTail omitOutgoing tail))) ∧
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++replayTail omitOutgoing tail)))

/-- Post-Bell pairing on equal complete retained private labels. -/
abbrev ProtocolPostBellSuffixCallbacksWith (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ProtocolPostBellSuffixCallbacksUsing RSPAttemptLog.retainedLabels S b V suffix offset family omitOutgoing

/-- Post-Bell pairing on equal computation labels and independent tag labels. -/
abbrev ProtocolPostBellComputationSuffixCallbacksWith (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) (omitOutgoing : Bool) : Prop :=
  ProtocolPostBellSuffixCallbacksUsing RSPAttemptLog.computationLabels S b V suffix offset family omitOutgoing

/-- The usual pairing carries every later transcript record. -/
def ProtocolPostBellSuffixCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ProtocolPostBellSuffixCallbacksWith S b V suffix offset family false

theorem protocolPostBellSuffixCallbacksUsing_of_pair
    {A : Type} (labels : RSPAttemptLog → A)
    (hProject : ∀ left right, labels left = labels right → left.computationLabels = right.computationLabels)
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    {omitOutgoing : Bool}
    (hPrepared : ProtocolPreparedSuffixCallbacksUsing labels S b front V suffix offset family omitOutgoing)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellSuffixCallbacksUsing labels S b V suffix offset family omitOutgoing := by
  intro lam C leftTape rightTape left right x plans p N sourceBits start raw log after
    hLeft hRight hTape hLog hAccept
  have hComp := hProject (log leftTape left) (log rightTape right) hLog
  let pre := front.rounds x
  let cut := pre+1
  let middle := beforeCCZ.rounds x
  let target := prior.rounds x
  let finish := V.rounds x
  have hStart : start ≤ pre := by
    have he := (hFront lam C leftTape).2.2.2.2.2.2.1
    change pre = start+mbqcPlanEdgeRounds plans+_ at he
    omega
  have hMiddle : middle = cut+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
  have hTarget : target = cut+protocolThroughCCZRounds lam C := (hClocks lam C).1
  have hFinish : finish = cut+protocolThroughTargetRounds lam C := (hClocks lam C).2
  have hCut : cut ≤ finish := by omega
  have hPreTarget : pre ≤ target := by omega
  have hPreMiddle : pre < middle := by omega
  have hMidTarget : middle ≤ target := by rw [hMiddle,hTarget,protocolThroughCCZRounds]; omega
  have hBoundary : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C leftTape
  have hLater : leftTape.drop (offset x).length = rightTape.drop (offset x).length := by
    have he := congrArg (List.drop ((offset x).length-sourceBits)) hTape
    simpa only [List.drop_drop,show sourceBits+((offset x).length-sourceBits) = (offset x).length by omega] using he
  obtain ⟨_,_,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C (offset x).length (offset x).length
    leftTape rightTape le_rfl hLater
  have hReplay (tail : Transcript) :=
    hFront.paired_postBell_replay_computationLabels lam C leftTape rightTape left right tail omitOutgoing hLeft hRight hBoundary hTape
      (by simpa only [← hFrontMsg] using hComp) (by simpa only [← hFrontMsg] using hAccept)
  have hTake (base tail : Transcript) (hBase : base.length = start) (j : ℕ) (hj : start ≤ j) :
      (base++tail).take j = base++tail.take (j-start) := by
    rw [List.take_append,List.take_of_length_le (hBase.symm ▸ hj),hBase]
  have hHead (base tail : Transcript) (hBase : base.length = start) :
      (base++tail).take start = base := by rw [← hBase,List.take_append_length]
  have hLen (tail : Transcript) : (left++tail).length = start+tail.length := by simp only [List.length_append,hLeft]
  have hLenR (tail : Transcript) : (right++replayTail omitOutgoing tail).length = (left++tail).length := by
    simp only [List.length_append,hLeft,hRight,replayTail_length]
  have hRaw (W : ClassicalVerifier) (tail : Transcript) (j : ℕ) (hj : start ≤ j) :
      ((left++tail).getD j ([],[])).2.take (W.msgBound x) = ((right++replayTail omitOutgoing tail).getD j ([],[])).2.take (W.msgBound x) := by
    rw [show ((left++tail).getD j ([],[])).2 = (tail.getD (j-start) ([],[])).2 by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hLeft.symm ▸ hj),hLeft],
      show ((right++replayTail omitOutgoing tail).getD j ([],[])).2 =
        ((replayTail omitOutgoing tail).getD (j-start) ([],[])).2 by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hRight.symm ▸ hj),hRight],replayTail_snd_getD]
  let leftPass (tail : Transcript) := (front.output (front.view x leftTape ((left++tail).take pre))).isSome
  let rightPass (tail : Transcript) := (front.output (front.view x rightTape ((right++replayTail omitOutgoing tail).take pre))).isSome
  have hPassEq (tail : Transcript) (h : pre ≤ (left++tail).length) : leftPass tail = rightPass tail :=
    congrArg Option.isSome ((hReplay tail).2 h).1
  have hReject (tape : Str) (tr : Transcript)
      (hh : (front.output (front.view x tape (tr.take pre))).isSome = false) : V.output (V.view x tape tr) = none := by
    cases hOutput : V.output (V.view x tape tr) with
    | none => rfl
    | some w =>
      have hLive := hAcceptPrior lam C tape tr (by rw [hOutput]; rfl)
      have hNone : front.output (front.view x tape (tr.take pre)) = none := by
        cases hs : front.output (front.view x tape (tr.take pre)) <;> simp_all only [Option.isSome_some,Bool.true_eq_false]
      have hStop := hRun.1 lam C tape (tr.take target)
      change front.output (front.view x tape ((tr.take target).take pre)) = none →
        prior.output (prior.view x tape (tr.take target)) = none at hStop
      rw [List.take_take,Nat.min_eq_left hPreTarget] at hStop
      change (prior.output (prior.view x tape (tr.take target))).isSome = true at hLive
      rw [hStop hNone] at hLive
      cases hLive
  let rest (tail : Transcript) := tail.drop (cut-start)
  let leftCut (tail : Transcript) := left++tail.take (cut-start)
  let rightCut (tail : Transcript) := right++replayTail omitOutgoing (tail.take (cut-start))
  have hLeftJoin (tail : Transcript) : leftCut tail++rest tail = left++tail := by
    dsimp only [leftCut,rest]
    rw [List.append_assoc,List.take_append_drop]
  have hRightJoin (tail : Transcript) : rightCut tail++replayTail omitOutgoing (rest tail) = right++replayTail omitOutgoing tail := by
    dsimp only [rightCut,rest]
    rw [List.append_assoc,← replayTail_append,List.take_append_drop]
  have hLate (tail : Transcript) (hl : cut ≤ (left++tail).length) (hp : leftPass tail = true) :
      (∀ t : Transcript, t.length = finish-cut →
        V.output (V.view x leftTape (leftCut tail++t)) = V.output (V.view x rightTape (rightCut tail++replayTail omitOutgoing t))) ∧
      (∀ t : Transcript, t.length < finish-cut →
        (∃ extra : Transcript, (t++extra).length = finish-cut ∧ (V.output (V.view x leftTape (leftCut tail++t++extra))).isSome = true) →
        V.next (V.view x leftTape (leftCut tail++t)) = V.next (V.view x rightTape (rightCut tail++replayTail omitOutgoing t))) := by
    have hTail : cut-start ≤ tail.length := by rw [hLen] at hl; omega
    have hLC : (leftCut tail).length = cut := by
      simp only [leftCut,hLen,List.length_take,Nat.min_eq_left hTail]
      omega
    have hRC : (rightCut tail).length = cut := (hLenR _).trans hLC
    have hCutTake (base extra : Transcript) (hb : base.length = start) :
        (base++extra.take (cut-start)).take pre = (base++extra).take pre := by
      rw [hTake base _ hb pre hStart,hTake base _ hb pre hStart,List.take_take,Nat.min_eq_left (by omega)]
    have hLCpass : (front.output (front.view x leftTape ((leftCut tail).take pre))).isSome = true := by
      dsimp only [leftCut]
      rw [hCutTake left tail hLeft]
      exact hp
    have hRCpass : (front.output (front.view x rightTape ((rightCut tail).take pre))).isSome = true := by
      dsimp only [rightCut]
      rw [← replayTail_take,hCutTake right (replayTail omitOutgoing tail) hRight]
      exact (hPassEq tail (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hl))).symm.trans hp
    exact hPrepared lam C leftTape rightTape (leftCut tail) (rightCut tail) hLC hRC hLCpass hRCpass hTape
      (by
        change labels (log leftTape ((left++tail.take (cut-start)).take start)) =
          labels (log rightTape ((right++replayTail omitOutgoing (tail.take (cut-start))).take start))
        rw [hHead left _ hLeft,hHead right _ hRight]
        exact hLog) (hRaw V _)
  constructor
  · intro tail ht
    have hFull : (left++tail).length = finish := by rw [hLen,ht]; change start+(finish-start)=finish; omega
    have hl : cut ≤ (left++tail).length := hCut.trans_eq hFull.symm
    cases hp : leftPass tail
    · have hr := (hPassEq tail ((Nat.le_succ pre).trans hl)).symm.trans hp
      exact (hReject leftTape (left++tail) hp).trans (hReject rightTape (right++replayTail omitOutgoing tail) hr).symm
    · have hs : (rest tail).length = finish-cut := by
        dsimp only [rest]
        rw [List.length_drop,ht]
        change (finish-start)-(cut-start)=finish-cut
        omega
      have he := (hLate tail hl hp).1 (rest tail) hs
      rwa [hLeftJoin,hRightJoin] at he
  · intro tail ht ⟨extra,hTotal,hPass⟩
    let full := tail++extra
    have hFull : (left++full).length = finish := by
      rw [hLen,show full.length = after from hTotal]
      change start+(finish-start)=finish
      omega
    have hSome : leftPass full = true := by
      cases hx : leftPass full
      · have hStop := hReject leftTape (left++full) hx
        change V.output (V.view x leftTape (left++(tail++extra))) = none at hStop
        rw [← List.append_assoc] at hStop
        rw [hStop] at hPass
        cases hPass
      · rfl
    by_cases hBefore : (left++tail).length < pre
    · have hKeep := ((hReplay full).2 ((Nat.le_succ pre).trans (hCut.trans_eq hFull.symm))).2 hSome
      rw [hNextFront lam C leftTape _ hBefore,hNextFront lam C rightTape _ ((hLenR _).trans_lt hBefore)]
      exact (hReplay tail).1 hKeep hBefore
    have hLength : pre ≤ (left++tail).length := Nat.le_of_not_gt hBefore
    have hPrepTake (base : Transcript) (hBase : base.length = start) :
        (base++full).take pre = (base++tail).take pre := by
      dsimp only [full]
      rw [← List.append_assoc,List.take_append]
      have hl : (base++tail).length = (left++tail).length := by simp only [List.length_append,hBase,hLeft]
      rw [Nat.sub_eq_zero_of_le (hLength.trans_eq hl.symm),List.take_zero,List.append_nil]
    have hp : leftPass tail = true := by
      unfold leftPass at hSome ⊢
      rwa [hPrepTake left hLeft] at hSome
    have hr : rightPass tail = true := (hPassEq tail hLength).symm.trans hp
    by_cases hh : (left++tail).length = pre
    · have hLeftMid : (left++tail).length < middle := hh.trans_lt hPreMiddle
      rw [hNextPrior lam C leftTape _ (hLeftMid.trans_le hMidTarget),
        hNextPrior lam C rightTape _ ((hLenR _).trans_lt (hLeftMid.trans_le hMidTarget)),
        hRun.2.2.2.2.1 x leftTape _ hLeftMid,hRun.2.2.2.2.1 x rightTape _ ((hLenR _).trans_lt hLeftMid)]
      let W := beforeCCZ
      have hW : W.msgBound = front.msgBound := hRun.2.2.2.2.2.symm.trans (hMsg.symm.trans hFrontMsg)
      apply (hFour lam C leftTape rightTape (left++tail) (right++replayTail omitOutgoing tail) hLength (hLenR _).symm ⟨hReveal,hOrder⟩
        (hp.trans hr.symm) ?_ (fun j hj => hRaw W _ j (by change pre+1 ≤ j at hj; omega))).1
      intro _
      obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
      let base := (physicalBase x).length
      let ambient := (Pprep lam C).n
      obtain ⟨_,hBank⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hW lam C leftTape (left++tail) base ambient
        hGeo hBase (hFit leftTape) hLength hp
      have hBankEq := protocolCCZBank_eq_of_computationLabels hFront hAuth hW lam C leftTape rightTape
        (left++tail) (right++replayTail omitOutgoing tail) base ambient hGeo hBase (hFit leftTape) hLength (hLength.trans_eq (hLenR _).symm)
        hp hr hBoundary hTape (by
          change (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
            (sourceFirstDecoder p.evalCode) leftTape (((left++tail).take start).map fun row => row.2.take (W.msgBound x))).computationLabels =
            (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
            (sourceFirstDecoder p.evalCode) rightTape (((right++replayTail omitOutgoing tail).take start).map fun row => row.2.take (W.msgBound x))).computationLabels
          rw [hHead left tail hLeft,hHead right (replayTail omitOutgoing tail) hRight,hW,← hFrontMsg]
          exact hComp) (fun j hj => congrArg (fun w : Str => w.getD 0 false) (hRaw W _ j hj))
      refine ⟨_,_,?_,hBank,hBankEq.symm.trans hBank⟩
      simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
    have hl : cut ≤ (left++tail).length := by omega
    have hTail : cut-start ≤ tail.length := by rw [hLen] at hl; omega
    have hRemaining : (rest tail).length < finish-cut := by
      dsimp only [rest]
      rw [List.length_drop]
      change tail.length < finish-start at ht
      omega
    have hRemainingFull : (rest tail++extra).length = finish-cut := by
      dsimp only [rest]
      rw [List.length_append,List.length_drop]
      have hh : tail.length+extra.length = finish-start := by simpa only [List.length_append] using hTotal
      omega
    have he := (hLate tail hl hp).2 (rest tail) hRemaining ⟨extra,hRemainingFull,by rwa [hLeftJoin]⟩
    rwa [hLeftJoin,hRightJoin] at he

theorem protocolPostBellSuffixCallbacksWith_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    {omitOutgoing : Bool}
    (hPrepared : ProtocolPreparedLabelSuffixCallbacksWith S b front V suffix offset family omitOutgoing)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing :=
  protocolPostBellSuffixCallbacksUsing_of_pair RSPAttemptLog.retainedLabels rspComputationLabels_eq_of_retainedLabels
    hFront hAuth hLayout hRun hFour hPrepared hMsg hFrontMsg hClocks hNextPrior hNextFront hAcceptPrior

theorem protocolPostBellComputationSuffixCallbacksWith_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    {omitOutgoing : Bool}
    (hPrepared : ProtocolPreparedComputationSuffixCallbacksWith S b front V suffix offset family omitOutgoing)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellComputationSuffixCallbacksWith S b V suffix offset family omitOutgoing :=
  protocolPostBellSuffixCallbacksUsing_of_pair RSPAttemptLog.computationLabels (fun _ _ h => h)
    hFront hAuth hLayout hRun hFour hPrepared hMsg hFrontMsg hClocks hNextPrior hNextFront hAcceptPrior

theorem protocolPostBellSuffixCallbacks_of_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hPrepared : ProtocolPreparedLabelSuffixCallbacks S b front V suffix offset family)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolPostBellSuffixCallbacks S b V suffix offset family :=
  protocolPostBellSuffixCallbacksWith_of_pair hFront hAuth hLayout hRun hFour hPrepared hMsg hFrontMsg
    hClocks hNextPrior hNextFront hAcceptPrior

end QSampVerif.HNTest.NativeMeasurement
