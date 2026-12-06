import Theorems.Lem_QSampVerif_ProtocolSourceGroupedFront
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixQuotient
import Theorems.Lem_QSampVerif_NativeAcceptingSuffixCongruence

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode NativeFixedTranscript
attribute [local irreducible] protocolScale

/-- Commands and accepted output after the original source clock factor
through the grouped attempt log and later private tape. -/
def ProtocolNativeSourceSuffixCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript),
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    let after := V.rounds x-2*N
    left.length = 2*N → right.length = 2*N →
    leftTape.drop sourceBits = rightTape.drop sourceBits → log leftTape left = log rightTape right →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail)))

/-- The exact private data used by the physical continuation beyond the source. -/
structure ProtocolDecodedPreparationCoinsEq (lam : ℕ) (C : TargetCircuit) (boundary sourceBits : ℕ)
    (left right : Str) : Prop where
  graph : ProtocolGraphCoinsEq lam C boundary sourceBits left right
  permutation : protocolPrivatePermutation lam C boundary left = protocolPrivatePermutation lam C boundary right
  revealRows : protocolPreparationRevealRows lam C boundary left = protocolPreparationRevealRows lam C boundary right
  reveal : protocolPreparationReveal lam C boundary left = protocolPreparationReveal lam C boundary right
  orders : protocolDistillationOrderTable lam C boundary left = protocolDistillationOrderTable lam C boundary right

theorem ProtocolDecodedPreparationCoinsEq.of_drop (lam : ℕ) (C : TargetCircuit) (boundary sourceBits : ℕ)
    (left right : Str) (hBoundary : sourceBits ≤ boundary) (hTape : left.drop sourceBits = right.drop sourceBits) :
    ProtocolDecodedPreparationCoinsEq lam C boundary sourceBits left right := by
  obtain ⟨hPerm,hRows,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C sourceBits boundary left right hBoundary hTape
  exact ⟨ProtocolGraphCoinsEq.of_drop lam C boundary sourceBits left right hBoundary hTape,hPerm,hRows,hReveal,hOrder⟩

/-- Source prefixes may vary the checked tag labels while retaining
the same computation labels. Within a common Bell verdict the original
later verifier has the same commands and accepted output. -/
def ProtocolNativeSourceProjectedCallbacksWith (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (same : ℕ → TargetCircuit → ℕ → Str → Str → Prop) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript),
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    let after := V.rounds x-2*N
    let raw (tr : Transcript) := tr.map fun row => row.2.take (V.msgBound x)
    ∀ allowed : Transcript → Prop,
    (∀ tail extra, allowed tail → allowed (tail++extra)) →
    (∀ tail cut, allowed tail → 0 < cut → allowed (tail.take cut)) →
    left.length = 2*N → right.length = 2*N →
    same lam C sourceBits leftTape rightTape →
    (allowed [] → log leftTape left = log rightTape right) →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ (tail : Transcript) (side : NeZero p.side), allowed tail → tail ≠ [] →
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw ((left++tail).take (2*N+1))) =
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw ((right++tail).take (2*N+1)))) →
    (∀ tail : Transcript, allowed tail → tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
    (∀ tail : Transcript, allowed tail → tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail)))

/-- The original source comparison keeps every later private tape bit. -/
abbrev ProtocolNativeSourceProjectedCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ProtocolNativeSourceProjectedCallbacksWith S b V suffix offset family (fun _ _ start l r => l.drop start = r.drop start)

/-- The physical continuation can also be compared by its decoded plan,
graph pads, mask, reveal and order data. -/
abbrev ProtocolNativeSourceDecodedCallbacks (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ProtocolNativeSourceProjectedCallbacksWith S b V suffix offset family
    (fun lam C start l r => ProtocolDecodedPreparationCoinsEq lam C (offset (commonInput lam C)).length start l r)

/-- The original adaptive continuation preserves the computation-label
projection on tails whose Bell verdict agrees. -/
theorem protocolNativeSource_decoded_callbacks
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
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family := by
  intro lam C leftTape rightTape left right x boundary plans p N sourceBits log after raw allowed hAppend hTake hLeft hRight hPrivate hEmpty hLabels hAccept
  let pre := front.rounds x
  let middle := beforeCCZ.rounds x
  let target := prior.rounds x
  let finish := V.rounds x
  have hLeftBefore : 2*N+1 ≤ pre := by
    have hc : pre = 2*N+1+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum :=
      (hFront lam C leftTape).2.2.2.2.2.2.1
    omega
  have hBefore : middle = pre+1+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
  have hTargetClock : target = pre+1+protocolThroughCCZRounds lam C := (hClocks lam C).1
  have hFinishClock : finish = pre+1+protocolThroughTargetRounds lam C := (hClocks lam C).2
  have hMiddle : pre ≤ middle := by omega
  have hCCZClock : middle ≤ target := by rw [hBefore,hTargetClock,protocolThroughCCZRounds]; omega
  have hEnd : target ≤ finish := by rw [hTargetClock,hFinishClock,protocolThroughTargetRounds]; omega
  obtain ⟨hCoins,hPerm,hRows,hReveal,hOrder⟩ := hPrivate
  have hMidMsg := hMsg.trans hRun.2.2.2.2.2
  have hPrepLeft (tail : Transcript) : (left++tail).length = 2*N+tail.length := by simp only [List.length_append,hLeft]
  have hPrepRight (tail : Transcript) : (right++tail).length = (left++tail).length := by simp only [List.length_append,hLeft,hRight]
  have hRaw (W : ClassicalVerifier) (tail : Transcript) (j : ℕ) (hj : 2*N ≤ j) :
      ((left++tail).getD j ([],[])).2.take (W.msgBound x) = ((right++tail).getD j ([],[])).2.take (W.msgBound x) := by
    have hL : left.length ≤ j := hLeft.symm ▸ hj
    have hR : right.length ≤ j := hRight.symm ▸ hj
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hL,List.getElem?_append_right hR,hLeft,hRight]
  let readLog (cap : ℕ) (tape : Str) (tr : Transcript) :=
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
      (tr.map fun row => row.2.take cap)
  have hLabelsAt (W : ClassicalVerifier) (hCap : W.msgBound = front.msgBound) :
      (readLog (W.msgBound x) leftTape left).computationLabels =
        (readLog (W.msgBound x) rightTape right).computationLabels := by
    rw [hCap,← hFrontMsg]
    exact hLabels
  have hFrontReplay (tail : Transcript) (hAllowed : allowed tail) :=
    hFront.paired_computation_replay_checks_of_graphCoins lam C leftTape rightTape left right tail hLeft hRight hCoins
      (fun he => by rw [← hFrontMsg]; exact hEmpty (he ▸ hAllowed)) (hLabelsAt front rfl)
      (fun side hTail => by simp only [← hFrontMsg]; exact hAccept tail side hAllowed hTail)
  let frontPass (tape : Str) (tr : Transcript) := (front.output (front.view x tape (tr.take pre))).isSome
  have hEditedLog (W : ClassicalVerifier) (hCap : W.msgBound = front.msgBound) (tail : Transcript) :
      (readLog (W.msgBound x) leftTape ((left++tail).take (2*N+1))).computationLabels =
        (readLog (W.msgBound x) rightTape ((right++tail).take (2*N+1))).computationLabels := by
    have hLogL : readLog (W.msgBound x) leftTape ((left++tail).take (2*N+1)) = readLog (W.msgBound x) leftTape left :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (W.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) leftTape left tail hLeft
    have hLogR : readLog (W.msgBound x) rightTape ((right++tail).take (2*N+1)) = readLog (W.msgBound x) rightTape right :=
      rspVerifierPrefixLog_appended_tail S p.security p.depth p.bits p.calibration p.defect (W.msgBound x) N
        p.modes (sourceFirstDecoder p.evalCode) rightTape right tail hRight
    rw [hLogL,hLogR]
    exact hLabelsAt W hCap
  have hBasePre : 2*N ≤ pre := (Nat.le_succ _).trans hLeftBefore
  have hBaseMiddle : 2*N ≤ middle := hBasePre.trans hMiddle
  have hBank (W : ClassicalVerifier) (hCap : W.msgBound = front.msgBound) (tail : Transcript) (hAllowed : allowed tail)
      (hLen : pre ≤ (left++tail).length) (hPass : frontPass leftTape (left++tail) = true) :
      ∃ perm roster, roster.length = (protocolPreparationJobs lam C).length ∧
        bank (W.view x leftTape (left++tail)) = tup [perm,tup roster] ∧
        bank (W.view x rightTape (right++tail)) = tup [perm,tup roster] := by
    have hReplay := (hFrontReplay tail hAllowed).2 hLen
    have hPassR : frontPass rightTape (right++tail) = true := (congrArg Option.isSome hReplay.1).symm.trans hPass
    have hLenR : pre ≤ (right++tail).length := hLen.trans_eq (hPrepRight tail).symm
    obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    obtain ⟨_,hLeftBank⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C leftTape (left++tail) base ambient
      hGeo hBase (hFit leftTape) hLen hPass
    have hBankEq := protocolCCZBank_eq_of_graphCoins hFront hAuth hCap lam C leftTape rightTape (left++tail) (right++tail) base ambient
      hGeo hBase (hFit leftTape) hLen hLenR hPass hPassR hCoins hPerm hRows (hEditedLog W hCap tail)
      (fun j hj => by
        change 2*N+1 ≤ j at hj
        exact congrArg (fun s : Str => s.getD 0 false) (hRaw W tail j ((Nat.le_succ _).trans hj)))
    refine ⟨_,_,?_,hLeftBank,hBankEq.symm.trans hLeftBank⟩
    simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
  have hFourAt (tail : Transcript) (hAllowed : allowed tail) (hLen : pre ≤ (left++tail).length) :
      beforeCCZ.next (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.next (beforeCCZ.view x rightTape (right++tail)) ∧
      beforeCCZ.output (beforeCCZ.view x leftTape (left++tail)) = beforeCCZ.output (beforeCCZ.view x rightTape (right++tail)) := by
    have hCap : beforeCCZ.msgBound = front.msgBound := hMidMsg.symm.trans hFrontMsg
    exact hFour lam C leftTape rightTape (left++tail) (right++tail) hLen (hPrepRight tail).symm ⟨hReveal,hOrder⟩
      (congrArg Option.isSome ((hFrontReplay tail hAllowed).2 hLen).1) (hBank beforeCCZ hCap tail hAllowed hLen)
      (fun j hj => by
        change pre+1 ≤ j at hj
        exact hRaw beforeCCZ tail j (hBasePre.trans ((Nat.le_succ _).trans hj)))
  have hClip (tail : Transcript) (cut : ℕ) (hc : 2*N ≤ cut) :
      (left++tail).take cut = left++tail.take (cut-2*N) ∧
      (right++tail).take cut = right++tail.take (cut-2*N) := by
    constructor
    · rw [List.take_append,List.take_of_length_le (hLeft.symm ▸ hc),hLeft]
    · rw [List.take_append,List.take_of_length_le (hRight.symm ▸ hc),hRight]
  have hCCZAt (tail : Transcript) (hAllowed : allowed tail) (hLen : middle ≤ (left++tail).length) :
      (List.length (left++tail) < target → prior.next (prior.view x leftTape (left++tail)) = prior.next (prior.view x rightTape (right++tail))) ∧
      prior.output (prior.view x leftTape (left++tail)) = prior.output (prior.view x rightTape (right++tail)) ∧
      (frontPass leftTape (left++tail) = true → retained (prior.view x leftTape (left++tail)) = retained (prior.view x rightTape (right++tail))) := by
    have hClipAt := hClip tail middle (by omega)
    have hPast : pre ≤ (left++tail.take (middle-2*N)).length := by
      rw [← hClipAt.1,List.length_take,Nat.min_eq_left hLen]
      exact hMiddle
    have hFourPass := (hFourAt (tail.take (middle-2*N)) (hTake tail _ hAllowed (by omega)) hPast).2
    rw [← hClipAt.1,← hClipAt.2] at hFourPass
    have hCap : prior.msgBound = front.msgBound := hMsg.symm.trans hFrontMsg
    exact hCCZ lam C leftTape rightTape (left++tail) (right++tail) hLen (hPrepRight tail).symm hOrder
      (congrArg Option.isSome ((hFrontReplay tail hAllowed).2 (hMiddle.trans hLen)).1) hFourPass
      (fun hp => by
        obtain ⟨perm,rows,_,hl,hr⟩ := hBank prior hCap tail hAllowed (hMiddle.trans hLen) hp
        exact hl.trans hr.symm)
      (fun j hj => by
        change middle ≤ j at hj
        exact hRaw prior tail j (hBaseMiddle.trans hj))
  let priorPassL (tail : Transcript) := (prior.output (prior.view x leftTape ((left++tail).take target))).isSome
  let priorPassR (tail : Transcript) := (prior.output (prior.view x rightTape ((right++tail).take target))).isSome
  have hTargetAt (tail : Transcript) (hAllowed : allowed tail) (hLen : target ≤ (left++tail).length) :
      (finish ≤ (left++tail).length → V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) ∧
      (priorPassL tail = true → (left++tail).length < finish → V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) := by
    have hClipAt := hClip tail target (by omega)
    have hPast : middle ≤ (left++tail.take (target-2*N)).length := by
      rw [← hClipAt.1,List.length_take,Nat.min_eq_left hLen]
      exact hCCZClock
    have hPriorOut := (hCCZAt (tail.take (target-2*N)) (hTake tail _ hAllowed (by omega)) hPast).2.1
    rw [← hClipAt.1,← hClipAt.2] at hPriorOut
    apply hTarget lam C leftTape rightTape (left++tail) (right++tail) hLen (hPrepRight tail).symm
      (congrArg Option.isSome hPriorOut) hOrder
    · intro hPass
      have hFrontAt : frontPass leftTape (left++tail) = true := by
        cases hg : front.output (front.view x leftTape ((left++tail).take pre)) with
        | some r => unfold frontPass; rw [hg]; rfl
        | none =>
          have hReject := hRun.1 lam C leftTape ((left++tail).take target)
          change front.output (front.view x leftTape (((left++tail).take target).take pre)) = none →
            prior.output (prior.view x leftTape ((left++tail).take target)) = none at hReject
          rw [List.take_take,Nat.min_eq_left (hMiddle.trans hCCZClock)] at hReject
          have he := hReject hg
          change (prior.output (prior.view x leftTape ((left++tail).take target))).isSome = true at hPass
          rw [he] at hPass
          cases hPass
      obtain ⟨perm,rows,_,hl,hr⟩ := hBank V hFrontMsg tail hAllowed ((hMiddle.trans hCCZClock).trans hLen) hFrontAt
      have hSaved := (hCCZAt tail hAllowed (hCCZClock.trans hLen)).2.2 hFrontAt
      have hView (tape : Str) (tr : Transcript) : V.view x tape tr = prior.view x tape tr := by
        unfold ClassicalVerifier.view
        rw [hMsg]
      exact ⟨hl.trans hr.symm,by rw [hView,hView]; exact hSaved⟩
    · intro j hj
      change middle ≤ j at hj
      exact hRaw V tail j (hBaseMiddle.trans hj)
  constructor
  · intro tail hAllowed hTail
    have hFull : (left++tail).length = finish := by
      rw [hPrepLeft,hTail]
      change 2*N+(finish-2*N) = finish
      omega
    exact (hTargetAt tail hAllowed (hEnd.trans_eq hFull.symm)).1 hFull.ge
  · intro tail hAllowed hTail hCan
    obtain ⟨extra,hTotal,hPass⟩ := hCan
    let fullTail := tail++extra
    have hFull : (left++fullTail).length = finish := by
      rw [hPrepLeft,show fullTail.length = after from hTotal]
      change 2*N+(finish-2*N) = finish
      omega
    have hLen : (left++tail).length < finish := by
      rw [hPrepLeft]
      change tail.length < finish-2*N at hTail
      omega
    have hPassFull : priorPassL fullTail = true :=
      hAcceptPrior lam C leftTape (left++fullTail) (by simpa only [fullTail,List.append_assoc] using hPass)
    have hPrepFull : frontPass leftTape (left++fullTail) = true := by
      cases h : front.output (front.view x leftTape ((left++fullTail).take pre)) with
      | some r => unfold frontPass; rw [h]; rfl
      | none =>
        have hReject := hRun.1 lam C leftTape ((left++fullTail).take target)
        change front.output (front.view x leftTape (((left++fullTail).take target).take pre)) = none →
          prior.output (prior.view x leftTape ((left++fullTail).take target)) = none at hReject
        rw [List.take_take,Nat.min_eq_left (hMiddle.trans hCCZClock)] at hReject
        have he := hReject h
        change (prior.output (prior.view x leftTape ((left++fullTail).take target))).isSome = true at hPassFull
        rw [he] at hPassFull
        cases hPassFull
    by_cases hp : (left++tail).length < pre
    · have hKeep := ((hFrontReplay fullTail (hAppend tail extra hAllowed)).2 ((hMiddle.trans (hCCZClock.trans hEnd)).trans_eq hFull.symm)).2 hPrepFull
      have hKeep' : p.modes.length ≤ (readLog (front.msgBound x) leftTape left).retained.length := by
        simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hKeep
        exact hKeep.1
      rw [hNextFront lam C leftTape (left++tail) hp,hNextFront lam C rightTape (right++tail) ((hPrepRight tail).trans_lt hp)]
      exact (hFrontReplay tail hAllowed).1 hKeep' hp
    · by_cases hm : (left++tail).length < middle
      · rw [hNextPrior lam C leftTape (left++tail) (hm.trans_le hCCZClock),
          hNextPrior lam C rightTape (right++tail) ((hPrepRight tail).trans_lt (hm.trans_le hCCZClock)),
          hRun.2.2.2.2.1 x leftTape (left++tail) hm,
          hRun.2.2.2.2.1 x rightTape (right++tail) ((hPrepRight tail).trans_lt hm)]
        exact (hFourAt tail hAllowed (Nat.le_of_not_gt hp)).1
      · by_cases ht : (left++tail).length < target
        · rw [hNextPrior lam C leftTape (left++tail) ht,
            hNextPrior lam C rightTape (right++tail) ((hPrepRight tail).trans_lt ht)]
          exact (hCCZAt tail hAllowed (Nat.le_of_not_gt hm)).1 ht
        · have ht' : target ≤ (left++tail).length := Nat.le_of_not_gt ht
          have hSame : (left++fullTail).take target = (left++tail).take target := by
            change (left++(tail++extra)).take target = (left++tail).take target
            rw [← List.append_assoc,List.take_append,Nat.sub_eq_zero_of_le ht',List.take_zero,List.append_nil]
          have hAccepted : priorPassL tail = true := by
            unfold priorPassL at hPassFull ⊢
            rwa [hSame] at hPassFull
          exact (hTargetAt tail hAllowed ht').2 hAccepted hLen

/-- The original adaptive continuation preserves the computation-label
projection on tails whose Bell verdict agrees. -/
theorem protocolNativeSource_projected_callbacks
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
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family := by
  intro lam C leftTape rightTape left right x boundary plans p N sourceBits log after raw allowed hAppend hTake hLeft hRight hTape
  have hBoundary : sourceBits ≤ boundary := hFront.sourceCoins_le_preparationOffset lam C leftTape
  exact protocolNativeSource_decoded_callbacks hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hFrontMsg hClocks
    hNextPrior hNextFront hAcceptPrior lam C leftTape rightTape left right allowed hAppend hTake hLeft hRight
    (ProtocolDecodedPreparationCoinsEq.of_drop lam C boundary sourceBits leftTape rightTape hBoundary hTape)

/-- Exact original continuation after the source clock. Its accepted
observables depend on the source attempt log and the later private tape.
The early transcripts may contain different original ciphertexts. -/
theorem protocolNativeSource_suffix_callbacks_paired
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
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family := by
  intro lam C leftTape rightTape left right x boundary plans p N sourceBits log after hLeft hRight hTape hLog
  have h := protocolNativeSource_projected_callbacks hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hFrontMsg hClocks hNextPrior hNextFront hAcceptPrior lam C leftTape rightTape left right
    (fun _ => True) (fun _ _ _ => True.intro) (fun _ _ _ _ => True.intro)
    hLeft hRight hTape (fun _ => hLog) (congrArg RSPAttemptLog.computationLabels hLog)
  have he := h (fun tail side _ hTail =>
    @rspVerifierAccepted_eq_of_pairedPrefix S p.security p.depth p.bits p.calibration p.defect p.side (V.msgBound x)
      side p.modes (sourceFirstDecoder p.evalCode) leftTape rightTape left right tail hLeft hRight hTail hLog)
  exact ⟨fun tail => he.1 tail True.intro, fun tail => he.2 tail True.intro⟩

/-- For any literal prover and signed terminal test, two completed
source histories with the same verifier log induce the same exact
accepted continuation effect. -/
theorem ProtocolNativeSourceSuffixCallbacks.weightedEffect_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let log (tape : Str) (tr : Transcript) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape
        (tr.map fun row => row.2.take (V.msgBound x))
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    left.length = 2*N → right.length = 2*N →
    leftTape.drop sourceBits = rightTape.drop sourceBits → log leftTape left = log rightTape right →
    nativeAcceptedWeightedEffect P (next leftTape) (out leftTape) (2*N) (V.rounds x-2*N) left weight =
      nativeAcceptedWeightedEffect P (next rightTape) (out rightTape) (2*N) (V.rounds x-2*N) right weight := by
  intro x plans p N sourceBits log next out hLeft hRight hTape hLog
  obtain ⟨hOutput,hNext⟩ := h lam C leftTape rightTape left right hLeft hRight hTape hLog
  apply nativeAcceptedWeightedEffect_congr_accepting_suffix
  · intro tail hLen hCan
    obtain ⟨extra,hExtra,hPass⟩ := hCan
    have hRawPass : (V.output (V.view x leftTape (left++tail++extra))).isSome = true := by
      unfold out at hPass
      cases he : V.output (V.view x leftTape (left++tail++extra)) with
      | none =>
        rw [he,Option.bind_none,Option.isSome_none] at hPass
        exact hPass
      | some _ => rfl
    exact congrArg (List.take (V.msgBound x)) (hNext tail hLen ⟨extra,hExtra,hRawPass⟩)
  · intro tail hLen
    exact congrArg (fun word : Option Str => word.bind decode) (hOutput tail hLen)

end QSampVerif.HNTest.NativeMeasurement
