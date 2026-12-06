import Theorems.Lem_QSampVerif_ProtocolPreparedLabelSuffix
import Theorems.Lem_QSampVerif_ProtocolSelectedTerminalEquality

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- Two accepted original preparation paths with the same decoded
later tape and selected terminal pad rows have the same literal
continuation at the disclosure, Four, CCZ and target clocks. -/
theorem protocolSelectedTerminal_suffix_callbacks
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let prep := front.rounds x
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let after := V.rounds x-prep
    left.length = prep → right.length = prep →
    (front.output (front.view x leftTape left)).isSome = true →
    (front.output (front.view x rightTape right)).isSome = true →
    leftTape.drop boundary = rightTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) := by
  intro x prep boundary plans p copies jobs reveals v after hLeft hRight hPassL hPassR hTape hPads
  let cut := prep+1
  let middle := beforeCCZ.rounds x
  let target := prior.rounds x
  let finish := V.rounds x
  have hBefore : middle = cut+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
  have hTargetClock : target = cut+protocolThroughCCZRounds lam C := (hClocks lam C).1
  have hEndClock : finish = cut+protocolThroughTargetRounds lam C := (hClocks lam C).2
  have hMiddle : cut ≤ middle := by omega
  have hMidPrior : middle ≤ target := by rw [hBefore,hTargetClock,protocolThroughCCZRounds]; omega
  have hFinish : cut ≤ finish := by omega
  obtain ⟨_,_,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary
    leftTape rightTape le_rfl hTape
  have hEqualLen (tail : Transcript) : (left++tail).length = (right++tail).length := by
    simp only [List.length_append,hLeft,hRight]
  have hAtLen (tail : Transcript) : (left++tail).length = prep+tail.length := by simp [hLeft]
  have hRaw (W : ClassicalVerifier) (tail : Transcript) (j : ℕ) (hj : prep ≤ j) :
      ((left++tail).getD j ([],[])).2.take (W.msgBound x) = ((right++tail).getD j ([],[])).2.take (W.msgBound x) := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hLeft.symm ▸ hj),
      List.getElem?_append_right (hRight.symm ▸ hj),hLeft,hRight]
  have hTrims (tail : Transcript) (j : ℕ) (hj : prep ≤ j) :
      (left++tail).take j = left++tail.take (j-prep) ∧ (right++tail).take j = right++tail.take (j-prep) := by
    constructor
    · rw [List.take_append,List.take_of_length_le (hLeft.symm ▸ hj),hLeft]
    · rw [List.take_append,List.take_of_length_le (hRight.symm ▸ hj),hRight]
  have hTakeL (tail : Transcript) : (left++tail).take prep = left := by rw [← hLeft,List.take_append_length]
  have hTakeR (tail : Transcript) : (right++tail).take prep = right := by rw [← hRight,List.take_append_length]
  have hPrepL (tail : Transcript) : (front.output (front.view x leftTape ((left++tail).take prep))).isSome = true := by
    rw [hTakeL]
    exact hPassL
  have hPrepR (tail : Transcript) : (front.output (front.view x rightTape ((right++tail).take prep))).isSome = true := by
    rw [hTakeR]
    exact hPassR
  obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
  let base := (physicalBase x).length
  let ambient := (Pprep lam C).n
  obtain ⟨perm,roster,hRoster,hBankL,hBankR⟩ :=
    protocolCCZBank_of_selectedTerminalKeys hFront hAuth hFrontMsg lam C leftTape rightTape left right base ambient
      hGeo hBase (hFit leftTape) hLeft.ge hRight.ge
      (by rwa [List.take_of_length_le hLeft.le]) (by rwa [List.take_of_length_le hRight.le]) hTape hPads
  have hBank (W : ClassicalVerifier) (hEq : W.msgBound = V.msgBound) (tail : Transcript) :
      ∃ perm roster, roster.length = (protocolPreparationJobs lam C).length ∧
        bank (W.view x leftTape (left++tail)) = tup [perm,tup roster] ∧
        bank (W.view x rightTape (right++tail)) = tup [perm,tup roster] := by
    have hLen : prep ≤ (left++tail).length := by rw [hAtLen]; omega
    have hLenR : prep ≤ (right++tail).length := hEqualLen tail ▸ hLen
    have hGrowL := protocolCCZBank_takeFront hFront hAuth hFrontMsg lam C leftTape (left++tail) base ambient
      hGeo hBase (hFit leftTape) hLen (hPrepL tail)
    have hGrowR := protocolCCZBank_takeFront hFront hAuth hFrontMsg lam C rightTape (right++tail) base ambient
      hGeo hBase (hFit rightTape) hLenR (hPrepR tail)
    rw [hTakeL] at hGrowL
    rw [hTakeR] at hGrowR
    refine ⟨perm,roster,hRoster,?_,?_⟩
    · simpa only [ClassicalVerifier.view,hEq] using hGrowL.symm.trans hBankL
    · simpa only [ClassicalVerifier.view,hEq] using hGrowR.symm.trans hBankR
  have hBeforeCap : beforeCCZ.msgBound = V.msgBound := hRun.2.2.2.2.2.symm.trans hMsg.symm
  have hFourAt (tail : Transcript) :
      beforeCCZ.next (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.next (beforeCCZ.view x rightTape (right++tail)) ∧
      beforeCCZ.output (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.output (beforeCCZ.view x rightTape (right++tail)) := by
    have hLen : prep ≤ (left++tail).length := by rw [hAtLen]; omega
    exact hFour lam C leftTape rightTape (left++tail) (right++tail) hLen (hEqualLen tail) ⟨hReveal,hOrder⟩
      ((hPrepL tail).trans (hPrepR tail).symm) (fun _ => hBank beforeCCZ hBeforeCap tail)
      (fun j hj => hRaw beforeCCZ tail j (Nat.le_of_succ_le hj))
  have hCCZAt (tail : Transcript) (hLen : middle ≤ (left++tail).length) :
      ((left++tail).length < target → prior.next (prior.view x leftTape (left++tail)) =
        prior.next (prior.view x rightTape (right++tail))) ∧
      prior.output (prior.view x leftTape (left++tail)) = prior.output (prior.view x rightTape (right++tail)) ∧
      retained (prior.view x leftTape (left++tail)) = retained (prior.view x rightTape (right++tail)) := by
    have hPair := hTrims tail middle ((Nat.le_succ prep).trans hMiddle)
    have hAccepted := (hFourAt (tail.take (middle-prep))).2
    rw [← hPair.1,← hPair.2] at hAccepted
    obtain ⟨hNext,hOut,hRetained⟩ := hCCZ lam C leftTape rightTape (left++tail) (right++tail) hLen (hEqualLen tail)
      hOrder ((hPrepL tail).trans (hPrepR tail).symm) hAccepted
      (fun _ => by obtain ⟨perm,roster,_,hL,hR⟩ := hBank prior hMsg.symm tail; exact hL.trans hR.symm)
      (fun j hj => hRaw prior tail j ((Nat.le_succ prep).trans (hMiddle.trans hj)))
    exact ⟨hNext,hOut,hRetained (hPrepL tail)⟩
  have hTargetAt (tail : Transcript) (hLen : target ≤ (left++tail).length) :
      (finish ≤ (left++tail).length → V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
      ((prior.output (prior.view x leftTape ((left++tail).take target))).isSome = true →
        (left++tail).length < finish → V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) := by
    have hPair := hTrims tail target ((Nat.le_succ prep).trans (hMiddle.trans hMidPrior))
    have hAccepted := (hCCZAt (tail.take (target-prep)) (by
      rw [← hPair.1,List.length_take,Nat.min_eq_left hLen]
      exact hMidPrior)).2.1
    rw [← hPair.1,← hPair.2] at hAccepted
    apply hTarget lam C leftTape rightTape (left++tail) (right++tail) hLen (hEqualLen tail)
      (congrArg Option.isSome hAccepted) hOrder
    · intro _
      obtain ⟨perm,roster,_,hL,hR⟩ := hBank V rfl tail
      have hRetained := (hCCZAt tail (hMidPrior.trans hLen)).2.2
      exact ⟨hL.trans hR.symm,by simpa only [ClassicalVerifier.view, hMsg] using hRetained⟩
    · intro j hj
      exact hRaw V tail j ((Nat.le_succ prep).trans (hMiddle.trans hj))
  constructor
  · intro tail ht
    have hL : (left++tail).length = finish := by rw [hAtLen,ht]; change prep+(finish-prep) = finish; omega
    exact (hTargetAt tail (by rw [hL,hTargetClock,hEndClock,protocolThroughTargetRounds]; omega)).1 hL.ge
  · intro tail ht hExtra
    have hFin : (left++tail).length < finish := by rw [hAtLen]; change tail.length < finish-prep at ht; omega
    by_cases hBeforeCCZ : (left++tail).length < middle
    · have hBefore := hBeforeCCZ.trans_le hMidPrior
      rw [hNextPrior lam C leftTape _ hBefore,hNextPrior lam C rightTape _ (by rwa [← hEqualLen tail]),
        hRun.2.2.2.2.1 x leftTape _ hBeforeCCZ,
        hRun.2.2.2.2.1 x rightTape _ (by rwa [← hEqualLen tail])]
      exact (hFourAt tail).1
    by_cases hPrior : (left++tail).length < target
    · rw [hNextPrior lam C leftTape _ hPrior,hNextPrior lam C rightTape _ (by rwa [← hEqualLen tail])]
      exact (hCCZAt tail (Nat.le_of_not_gt hBeforeCCZ)).1 hPrior
    · have hLen := Nat.le_of_not_gt hPrior
      obtain ⟨extra,_,hPass⟩ := hExtra
      have hp := hAcceptPrior lam C leftTape (left++tail++extra) hPass
      have hTake : ((left++tail)++extra).take target = (left++tail).take target := by
        rw [List.take_append,show target-(left++tail).length = 0 by omega,List.take_zero,List.append_nil]
      change (prior.output (prior.view x leftTape (((left++tail)++extra).take target))).isSome = true at hp
      rw [hTake] at hp
      exact (hTargetAt tail hLen).2 hp hFin

end QSampVerif.HNTest.NativeMeasurement
