import Theorems.Lem_QSampVerif_ProtocolCCZControllerFromFour
import Theorems.Lem_QSampVerif_ProtocolFourRosterCommands
import Theorems.Lem_QSampVerif_ProtocolLiteralFourDecorationPath
import Theorems.Lem_QSampVerif_ProtocolRetainedCCZTargetEffect

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TriorthogonalCCZ TrapCode
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys


/-- The literal final verifier output from an arbitrary original cut,
decoded in the compiled target wire order. -/
noncomputable def protocolNativeRetainedFourOutput (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (P : Prover) (clock : ℕ) (tape : Str) (tr : Transcript) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :=
  let x := commonInput lam C
  let width := (compiledTargetCircuit lam C).outW.length
  let next (q : Transcript) := (V.next (V.view x tape q)).take (V.msgBound x)
  let out (q : Transcript) := (V.output (V.view x tape q)).bind (fun s => nativeOutputWord width (some s))
  nativeAcceptedOutput P next out clock (V.rounds x-clock) tr

/-- The literal paired post-Four verdict and readout law in the
original verifier's physical keys and absolute clocks. -/
def ProtocolNativeRetainedFourReadoutSpec (S : QFHEScheme) (b : ℕ)
    (front beforeCCZ prior V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (suffix offset physicalBase fourContext bounds : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (leftTape rightTape : Str)
    (disclosedL disclosedR left right : Transcript) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let jobs := protocolPreparationJobs lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let endFour := cut+1+four
    let _endDecoration := beforeCCZ.rounds x
    let finish := prior.rounds x
    let count := (targetReadRounds lam C).length
    let p (tape : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary tape)
    let sourceRounds (tape : Str) := 2*rspAttemptCount (p tape).calibration (p tape).modes.length (p tape).defect+1
    let perm (tape : Str) := protocolPrivatePermutation lam C boundary tape
    let tapes (tape : Str) := protocolPreparationRunTapes lam C boundary tape
    let keys (tape : Str) (tr : Transcript) := protocolCCZRecordedKeys S V lam C boundary tape tr (p tape)
    ∀ (L : FourRosterReplay v depth bits base ambient (sourceRounds leftTape) gates reports
        (perm leftTape) jobs (tapes leftTape) (keys leftTape disclosedL))
      (R : FourRosterReplay v depth bits base ambient (sourceRounds rightTape) gates reports
        (perm rightTape) jobs (tapes rightTape) (keys rightTape disclosedR)),
      (L.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq R.targetAcceptedLayout →
      protocolDistillationOrderTable lam C boundary leftTape = protocolDistillationOrderTable lam C boundary rightTape →
      finish = cut+1+protocolThroughCCZRounds lam C → V.rounds x = finish+count →
      bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
      disclosedL.length = cut+1 → disclosedR.length = cut+1 →
      disclosedL <+: left → disclosedR <+: right →
      left.length = endFour → right.length = endFour →
      (front.output (front.view x leftTape (disclosedL.take cut))).isSome = true →
      (front.output (front.view x rightTape (disclosedR.take cut))).isSome = true →
      (∀ tr, left <+: tr → fourContext (beforeCCZ.view x leftTape tr) = FourRosterReplay.contextWord
        v depth bits base (sourceRounds leftTape) (perm leftTape) jobs (tapes leftTape) (keys leftTape disclosedL)) →
      (∀ tr, right <+: tr → fourContext (beforeCCZ.view x rightTape tr) = FourRosterReplay.contextWord
        v depth bits base (sourceRounds rightTape) (perm rightTape) jobs (tapes rightTape) (keys rightTape disclosedR)) →
      (∀ i : Fin (FourRosterReplay.rounds jobs depth),
        L.literalVerdicts (front := front) (V := beforeCCZ) x left i.val = true) →
      (∀ i : Fin (FourRosterReplay.rounds jobs depth),
        R.literalVerdicts (front := front) (V := beforeCCZ) x right i.val = true) →
      protocolNativeRetainedFourOutput V lam C P endFour leftTape left =
        protocolNativeRetainedFourOutput V lam C P endFour rightTape right

/-- The original readout after a passing Four window is a function of
the retained Four roots, the original CCZ leaves and the shared physical
placement. The two already completed histories may differ. Each later
decoration and CCZ command and the final target guard uses its original
verifier view. -/
theorem protocolNativeRetainedFourReadout
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {fourContext bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (hCB : ProtocolFourTypedCallbacks front fourContext bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks fourContext bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute beforeCCZ send terminalSend)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (disclosedL disclosedR left right : Transcript)
    (hNextPrior : ∀ tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolNativeRetainedFourReadoutSpec S b front beforeCCZ prior V Pprep suffix offset physicalBase
      fourContext bounds family lam C P leftTape rightTape disclosedL disclosedR left right := by
  unfold ProtocolNativeRetainedFourReadoutSpec
  intro x μ v depth bits boundary base ambient gates reports jobs cut four endFour endDecoration finish count
    p sourceRounds perm tapes keys L R hBank hOrder hFinish hOutputClock hBounds hGates hDisclosureL hDisclosureR
    hPrefixL hPrefixR hLenL hLenR hFrontL hFrontR hFourCtxL hFourCtxR hGoodL hGoodR
  let width := (compiledTargetCircuit lam C).outW.length
  let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind (fun s => nativeOutputWord width (some s))
  change nativeAcceptedOutput P (next leftTape) (out leftTape) endFour (V.rounds x-endFour) left =
    nativeAcceptedOutput P (next rightTape) (out rightTape) endFour (V.rounds x-endFour) right
  let decorate := protocolGadgetTerminalRounds lam C
  let ccz := protocolCCZDistillationRounds lam C
  have hOffset : offset x = unary boundary := by
    have he := (hFront lam C leftTape).2.2.2.2.1
    change offset x = unary _ at he
    have hn := congrArg List.length he
    rw [unary,List.length_replicate] at hn
    exact he.trans (congrArg unary hn.symm)
  have hFour : FourRosterReplay.rounds jobs depth = four := FourRosterReplay.original_rounds lam C
  have hDecoration : endDecoration = endFour+decorate := by
    have he := hCCZ.2.2.2.1 lam C
    change endDecoration = cut+1+(four+decorate) at he
    exact he.trans (Nat.add_assoc _ _ _).symm
  have hCCZClock : finish = endDecoration+ccz := by
    change finish = cut+1+((four+decorate)+ccz) at hFinish
    change endDecoration = (cut+1+four)+decorate at hDecoration
    rw [hFinish,hDecoration]
    omega
  have hClock : V.rounds x-endFour = decorate+(ccz+count) := by
    rw [hOutputClock,hCCZClock,hDecoration]
    omega
  have hTakeL : left.take cut = disclosedL.take cut := by
    obtain ⟨tail,rfl⟩ := hPrefixL
    exact List.take_append_of_le_length (by rw [hDisclosureL]; omega)
  have hTakeR : right.take cut = disclosedR.take cut := by
    obtain ⟨tail,rfl⟩ := hPrefixR
    exact List.take_append_of_le_length (by rw [hDisclosureR]; omega)
  obtain ⟨hAcceptL,hDecorateL⟩ := L.literalDecorationPath hCB hState hRoute hTerminal hTerminalRoute lam C leftTape left
    hLenL hFour (hTakeL.symm ▸ hFrontL) hFourCtxL hBounds hGates hGoodL
  obtain ⟨hAcceptR,hDecorateR⟩ := R.literalDecorationPath hCB hState hRoute hTerminal hTerminalRoute lam C rightTape right
    hLenR hFour (hTakeR.symm ▸ hFrontR) hFourCtxR hBounds hGates hGoodR
  have hPlace : L.originalWirePlacement = R.originalWirePlacement := hBank.place
  have hNext (tail : Transcript) (ht : tail.length < decorate) :
      next leftTape (left++tail) = next rightTape (right++tail) := by
    have hl : (left++tail).length < endDecoration := by rw [List.length_append,hLenL,hDecoration]; omega
    have hr : (right++tail).length < endDecoration := by rw [List.length_append,hLenR,hDecoration]; omega
    have hf : endDecoration ≤ finish := by rw [hCCZClock]; omega
    unfold next
    rw [hNextPrior leftTape _ (hl.trans_le hf),hNextPrior rightTape _ (hr.trans_le hf),
      hCCZ.2.2.2.2.1 x leftTape _ hl,hCCZ.2.2.2.2.1 x rightTape _ hr,
      hDecorateL tail ht,hDecorateR tail ht,L.gadgetTerminalProgram_eq_of_survivorWires R hPlace]
  have hDecode (o : Option Str) : o.bind (fun s => nativeOutputWord width (some s)) = nativeOutputWord width o := by
    cases o <;> rfl
  rw [hClock]
  apply LinearMap.ext
  intro ρ
  funext z
  apply nativeAcceptedOutput_eq_of_sharedPrefix P (next leftTape) (next rightTape) (out leftTape) (out rightTape)
    endFour decorate (ccz+count) left right z hNext _ ρ
  intro tail ht σ
  have hl : (left++tail).length = endDecoration := by rw [List.length_append,hLenL,ht,hDecoration]
  have hr : (right++tail).length = endDecoration := by rw [List.length_append,hLenR,ht,hDecoration]
  obtain ⟨A,hJobsA,hHorizonA,hOrdersA,hPermA,hRosterA,hReplayA⟩ := protocolOriginalCCZController_fromFour hFront hAuth hLayout
    hCCZ hCap hFrontCap lam C leftTape leftTape disclosedL (left++tail) hCCZClock (hNextPrior leftTape)
    hDisclosureL hFrontL (hPrefixL.trans (List.prefix_append _ _)) hl (hAcceptL tail ht) rfl L
  obtain ⟨B,hJobsB,hHorizonB,hOrdersB,hPermB,hRosterB,hReplayB⟩ := protocolOriginalCCZController_fromFour hFront hAuth hLayout
    hCCZ hCap hFrontCap lam C rightTape rightTape disclosedR (right++tail) hCCZClock (hNextPrior rightTape)
    hDisclosureR hFrontR (hPrefixR.trans (List.prefix_append _ _)) hr (hAcceptR tail ht) rfl R
  have hOrders : A.orders = B.orders := hOrdersA.trans (hOrder.trans hOrdersB.symm)
  have hg : finish = endDecoration+A.horizon := by rw [hHorizonA]; exact hCCZClock
  have hEq := protocolNativeCCZTargetEffect_eq_of_retainedFourBank V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut P leftTape rightTape (left++tail) (right++tail) hAcceptPrior L.targetAcceptedLayout
    R.targetAcceptedLayout A B hJobsA hJobsB hBank hPermA hPermB hRosterA hRosterB hOrdersA hOrdersB hOrders
    hOffset hl hr hg hReplayA hReplayB
  rw [hHorizonA] at hEq
  rw [← hDecoration]
  have hd (tape : Str) : out tape = fun tr => nativeOutputWord width (V.output (V.view x tape tr)) :=
    funext fun tr => hDecode (V.output (V.view x tape tr))
  rw [hd leftTape,hd rightTape]
  exact congrFun (congrArg (fun F => F σ) hEq) z

end QSampVerif.HNTest.NativeMeasurement
