import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterLiteralAverage
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourSharedSuffixPair
import Theorems.Lem_QSampVerif_ProtocolOriginalFourPriorGuard

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : FourJobs jobs, Fin (4^d) → Key (FourRosterReplay.originalRosterWidth jobs v j)

/-- The original job secret is read from the shared run tapes and
is independent of the authenticated recorded leaf words. -/
theorem FourRosterReplay.originalJobSecret_eq_of_recordedKeys
    {v depth bits base ambient rounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes left right : List Str}
    (L : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes left)
    (R : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes right) :
    L.originalJobSecret = R.originalJobSecret := by
  funext j
  rfl

/-- The same per-job CSS reports apply to all recorded keys for a
fixed set of original run tapes and a fixed trap permutation. -/
theorem FourRosterReplay.originalRosterCSS_of_recordedKeys
    {v depth bits base ambient rounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes left right : List Str}
    (L : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes left)
    (R : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes right)
    (css : ∀ j : FourJobs jobs, AddSubgroup (Word (FourRosterReplay.originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : FourJobs jobs) (y : Fin 3 → Word (FourRosterReplay.originalRosterWidth jobs v j)),
      let u := FourRosterReplay.originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css j) y) :
    ∀ (j : FourJobs jobs) (y : Fin 3 → Word (FourRosterReplay.originalRosterWidth jobs v j)),
      let u := FourRosterReplay.originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css j) y := by
  intro j y u
  rw [L.originalJobSecret_eq_of_recordedKeys R]
  exact hCSS j y

/-- The original leaf-pad average at the authenticated Four frontier
and its literal target readout. -/
noncomputable def ProtocolNativeOriginalFourLeafAverageSpec
    (S : QFHEScheme) (b : ℕ) (front beforeCCZ prior V : ClassicalVerifier)
    (Pprep : ℕ → TargetCircuit → Prover) {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let width := FourRosterReplay.originalRosterWidth jobs v
    let Leaf := Leaves jobs v depth
    let cut := front.rounds x
    let start := cut+1
    let decode (s : Str) := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    let disclosure := (protocolPreparationReveal lam C boundary reference).take (V.msgBound x)
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (tape : Leaf → Str) (history : Leaf → Transcript),
      let recorded (p : Leaf) := protocolCCZRecordedKeys S V lam C boundary (tape p) (history p) setup
      ∀ (roster : ∀ p : Leaf, FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes (recorded p))
        (css : ∀ j : FourJobs jobs, AddSubgroup (Word (width j))) (s : FourJobs jobs → ℂ),
      (∀ p, (tape p).drop boundary = reference.drop boundary) →
      (∀ p, (history p).length = cut) →
      (∀ p, (front.output (front.view x (tape p) (history p))).isSome = true) →
      (∀ p, (roster p).originalRosterLeafPads = p) →
      (∀ p p' (j : Fin jobs.length), jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies depth),
        (roster p).originalLeafPads j i.val = (roster p').originalLeafPads j i.val) →
      (∀ j, s j ≠ 0) →
      (∀ (p : Leaf) (j : FourJobs jobs) (y : Fin 3 → Word (width j)),
        let u := FourRosterReplay.originalRosterJobIndex jobs j
        preparationDistillationDecodedChecks jobs[u] ((roster p).originalJobSecret u)
          (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css j) y) →
      FourRosterReplay.OriginalRosterTargetLeafAverageResult (S := Ref) (v := v) (d := depth) (jobs := jobs)
        P front beforeCCZ prior V lam C tape history disclosure decode css s ((roster (fun _ _ => 0)).originalRosterPublicNext start)

private theorem protocolNativeOriginalFour_leafAverage_of_actors
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    {reveal fourContext bounds send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front fourContext bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks fourContext bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute beforeCCZ send terminalSend)
    (hFourContext : ProtocolFourRosterContextSpec beforeCCZ offset bank fourContext)
    (hFit : ProtocolSharedEvalFits beforeCCZ Pprep)
    (hBounds : ∀ lam C, let x := commonInput lam C
      beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C ∧
      (Pprep lam C).steps.length = front.rounds x ∧
      bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hReveal : ∀ lam C tape, let x := commonInput lam C
      reveal (tup [x,tape]) = protocolPreparationReveal lam C (offset x).length tape)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (reference : Str)
    (hNextPrior : ∀ tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptFront : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref)
      suffix offset physicalBase family lam C P reference := by
  unfold ProtocolNativeOriginalFourLeafAverageSpec
  intro x μ v depth bits boundary base ambient jobs gates reports setup sourceRounds π tapes width Leaf cut start
    decode disclosure hPrior hTarget tape history recorded roster css s hSuffix hLength hPass hKeys hLeaves hScale hCSS
  let pattern (j : FourJobs jobs) := jobs[FourRosterReplay.originalRosterJobIndex jobs j].distillationOrientation v
  let N := Cuts jobs depth
  let endFour := start+N
  let D := Path P cut 1
  let Raw := Path P start N
  let book := fourOriginalRosterKeyEquiv depth width pattern
  let history₀ := history (fun _ _ => 0)
  let next (p : Leaf) (tr : Transcript) := (V.next (V.view x (tape p) tr)).take (V.msgBound x)
  let pub := (roster (fun _ _ => 0)).originalRosterPublicNext start
  let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
  let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
  let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
  have hReadout (tapeL tapeR : Str) (disclosedL disclosedR l r : Transcript) :
      ProtocolNativeRetainedFourReadoutSpec S b front beforeCCZ prior V Pprep suffix offset physicalBase
        fourContext bounds family lam C P tapeL tapeR disclosedL disclosedR l r :=
    protocolNativeRetainedFourReadout hFront hAuth hLayout hCCZ hCap hFrontCap hContext hSeed hRuntime
      hCB hState hRoute hTerminal hTerminalRoute lam C hOut P tapeL tapeR disclosedL disclosedR l r hNextPrior hAcceptPrior
  let referenceRoster := roster (fun _ _ => 0)
  have hCCZCap : prior.msgBound = beforeCCZ.msgBound := hCCZ.2.2.2.2.2
  have hCapV : V.msgBound = beforeCCZ.msgBound := hCap.trans hCCZCap
  have hCapFront : beforeCCZ.msgBound = front.msgBound := hCCZCap.symm.trans hFrontCap
  have hDecoration : beforeCCZ.rounds x = start+protocolFourAndGadgetRounds lam C := hCCZ.2.2.2.1 lam C
  have hBefore : beforeCCZ.rounds x ≤ prior.rounds x := by
    rw [hDecoration,hPrior,protocolThroughCCZRounds,← Nat.add_assoc]
    exact Nat.le_add_right _ _
  have hCutPrior : cut < prior.rounds x := by rw [hPrior]; omega
  have hClock : FourRosterReplay.rounds jobs depth = protocolFourDistillationRounds lam C := FourRosterReplay.original_rounds lam C
  have hCount : N = protocolFourDistillationRounds lam C :=
    (FourRosterReplay.originalRosterCount jobs depth).symm.trans hClock
  have hEnd : endFour ≤ V.rounds x := by
    have hMid : endFour ≤ beforeCCZ.rounds x := by
      dsimp only [endFour]
      rw [hCount,hDecoration,protocolFourAndGadgetRounds]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    have hPriorEnd : prior.rounds x ≤ V.rounds x := by rw [hTarget]; exact Nat.le_add_right _ _
    exact hMid.trans (hBefore.trans hPriorEnd)
  have hBeforeNext (p : Leaf) (tr : Transcript) (hClock : tr.length < beforeCCZ.rounds x) :
      V.next (V.view x (tape p) tr) = beforeCCZ.next (beforeCCZ.view x (tape p) tr) :=
    (hNextPrior (tape p) tr (hClock.trans_le hBefore)).trans (hCCZ.2.2.2.2.1 x (tape p) tr hClock)
  have hDisclose (p : Leaf) : next p (history p) = disclosure := by
    have hShort : (history p).length < beforeCCZ.rounds x := by rw [hLength,hDecoration]; omega
    have hRevealWord := (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary (tape p) reference
      le_rfl (hSuffix p)).2.2.1
    unfold next disclosure
    rw [hBeforeNext p _ hShort,(hState.disclose lam C (tape p) (history p) (hLength p) (hPass p)).1,
      hReveal lam C (tape p),hRevealWord]
  have hOriginalContext (p : Leaf) (tr : Transcript) (ht : tr.take cut = history p) :
      fourContext (beforeCCZ.view x (tape p) tr) =
        FourRosterReplay.contextWord v depth bits base sourceRounds π jobs tapes (recorded p) :=
    ((FourRosterReplay.of_accepted_front_at_sharedSuffix hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C (tape p) reference (history p) (hSuffix p) (hLength p) (hPass p)).2 tr ht).2
  have hDecorationPass (p : Leaf) (tr : Transcript) (ha : (V.output (V.view x (tape p) tr)).isSome = true) :
      (beforeCCZ.output (beforeCCZ.view x (tape p) (tr.take (beforeCCZ.rounds x)))).isSome = true :=
    protocolAcceptedPrior_passesDecoration hCCZ hState lam C (tape p) tr hPrior
      (hAcceptFront (tape p) tr ha) (hAcceptPrior (tape p) tr ha)
  have hSelection (p : Leaf) (r : Fin (FourRosterReplay.rounds jobs depth)) :
      ((roster p).leaves r).selected = (referenceRoster.leaves r).selected :=
    ((roster p).originalRosterPublicGeometry_eq referenceRoster rfl rfl).2.1 r
  have hBook (p : Leaf) : (roster p).originalRosterKeyTape = book p :=
    congrArg (fourOriginalRosterKeyEquiv depth width pattern) (hKeys p)
  have hPub (u w : Transcript) (he : u.length = w.length) : pub u = pub w := by
    simp only [pub,FourRosterReplay.originalRosterPublicNext,he]
  have hPair : FourRosterReplay.OriginalRosterTargetPassingReadout (v := v) (d := depth) (jobs := jobs)
      P front beforeCCZ V lam C tape history disclosure decode css pub := by
    unfold FourRosterReplay.OriginalRosterTargetPassingReadout
    dsimp only
    intro a b p p' hPassing hPassing' hRoot
    have hpLen (l : Leaf) : (actualPast a l).length = start := by
      simp only [actualPast,adaptiveResourceHistory_length,hLength,start]
    have hRep : (past a).length = start := by
      simp only [past,adaptiveResourceHistory_length,history₀,hLength,start]
    have hPref (l : Leaf) : history l <+: actualPast a l := List.prefix_append _ _
    change protocolNativeRetainedFourOutput V lam C P endFour (tape p) (after a b p) =
      protocolNativeRetainedFourOutput V lam C P endFour (tape p') (after a b p')
    apply protocolNativeOriginalFour_sharedSuffix_pair hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C P reference (tape p) (tape p') (history p) (history p') (actualPast a p) (actualPast a p') (past a)
      (hBounds lam C).2.2 (hReadout (tape p) (tape p') (actualPast a p) (actualPast a p'))
      (hSuffix p) (hSuffix p') (hLength p)
      (hLength p') (hPass p) (hPass p') (hPref p) (hPref p') (hpLen p) (hpLen p') hRep hPrior hTarget
      (roster p) (roster p') pub b css hPub (hLeaves p p')
    · rw [hBook p,hBook p']
      exact hRoot
    · exact hCSS p
    · exact hCSS p'
    · simpa only [hBook] using hPassing
    · simpa only [hBook] using hPassing'
  exact FourRosterReplay.originalRosterTargetOutput_leafAverage_clean (Vfy := V) (prior := prior)
    P recorded roster referenceRoster hKeys hCB hState hRoute lam C tape history disclosure decode css s
    hScale hCSS hSelection hClock hLength hPass hDisclose hCutPrior.le hEnd hTarget hDecoration (congrFun hCapV.symm x)
    hBeforeNext hOriginalContext (hBounds lam C).2.2 (hFit lam C).2.1
    (fun p => hAcceptFront (tape p)) hDecorationPass (fun p => hAcceptPrior (tape p)) hPair

/-- Average the original selected Four leaf pads in the literal target
output. The verifier callbacks identify the authenticated roster,
the public disclosure, and the continuation at each surviving key. -/
theorem protocolNativeOriginalFour_leafAverage_clean
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hOriginalFour : ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (reference : Str)
    (hNextPrior : ∀ tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptFront : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref)
      suffix offset physicalBase family lam C P reference := by
  obtain ⟨reveal,fourContext,bounds,send,check,fourSend,fourCheck,terminalSend,terminalCommand,
    hCB,hState,hRoute,hTerminal,hTerminalRoute,hFourContext,hFit,hBounds,hReveal⟩ := hOriginalFour
  exact protocolNativeOriginalFour_leafAverage_of_actors hFront hAuth hLayout hCCZ hCap hFrontCap hCB hState hRoute
    hTerminal hTerminalRoute hFourContext hFit hBounds hReveal hContext hSeed hRuntime
    lam C hOut P reference hNextPrior hAcceptFront hAcceptPrior

end QSampVerif.HNTest.NativeMeasurement
