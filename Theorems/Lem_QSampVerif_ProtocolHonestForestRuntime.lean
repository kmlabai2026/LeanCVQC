import Theorems.Lem_QSampVerif_ProtocolHonestForestSpec
import Theorems.Lem_QSampVerif_ProtocolOriginalFourTargetSplice
import Theorems.Lem_QSampVerif_ProtocolSharedHorizonInitial
import Theorems.Lem_QSampVerif_ProtocolFourRosterCommands
import Theorems.Lem_QSampVerif_ProtocolOriginalFourSuffix
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedFront

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram FourRosterReplay TriorthogonalCCZ Distillation RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolScale
attribute [local irreducible] Fintype.equivFin

noncomputable section

/-- The continuation of any original strict Four report array through
the original shared CCZ and target horizons. Earlier physical scratch is
carried with its actual measured bits. -/
def ProtocolOriginalCCZHonestTail {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (_hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (physicalBase : Str → Str) (Pprep : ℕ → TargetCircuit → Prover)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (lam : ℕ) (C : TargetCircuit) : Prop :=
  ∀ referenceTape : Str,
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let base := (physicalBase x).length
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let short := protocolFourAndGadgetRounds lam C
    let long := protocolThroughTargetRounds lam C
    let bounds := sharedEvalBounds M P.n gates reports
    let Q := appendSharedPipeline M.toTM2ComputableAux P bounds rfl long
    let work := long*(bounds.width M.toTM2ComputableAux-P.n)
    let shortWork := short*(bounds.width M.toTM2ComputableAux-P.n)
    ∀ (tape : Str) (past : Transcript), tape.drop w = referenceTape.drop w →
      past.length = front.rounds x+1 → (front.output (front.view x tape (past.take (front.rounds x)))).isSome = true →
      ∀ (R : FourRosterReplay v depth bits base P.n start gates reports
        (protocolPrivatePermutation lam C boundary tape) jobs (protocolPreparationRunTapes lam C boundary tape)
        (protocolCCZRecordedKeys S V lam C boundary tape past p))
        (hg : 2*(3*7^v) ≤ gates)
        (ref : ({i : Fin P.n // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ)
        (raw : R.StrictReportArray) (tr : Transcript) (carried : Qubits Q.n),
        let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
        let out := (List.ofFn fun j => R.physical j (raw.val j) (raw.property j)).foldl FourPhysicalRecord.project ψ
        let decorated := (List.ofFn fun j => R.gadgetSharedRecord j hg).foldl sharedEvalCoreStep out
        let initial := appendZeroState decorated work ∘ xorBits carried
        tr.length = front.rounds x+1+short →
        beforeCCZ.output (beforeCCZ.view x tape tr) = some [] →
        past <+: tr → (∀ i : Fin (rounds jobs depth),
          (tr[past.length+i.val]?).map Prod.snd = some (List.ofFn (R.physical i (raw.val i) (raw.property i)).shared.reply)) →
        (∀ j : Fin Q.n, j.val < P.n ∨ P.n+shortWork ≤ j.val → carried j = false) →
        ∀ sample : Option Str,
          runFrom (adaptiveParty (fun q => (V.next (V.view x tape q)).take (V.msgBound x))
            (fun q => V.output (V.view x tape q))) Q sample (P.steps.length+short)
            (protocolCCZDistillationRounds lam C+(targetReadRounds lam C).length) tr initial =
              bornWeight decorated * compiledTargetLaw lam C sample

private theorem protocolCCZRecordedKeys_cap (S : QFHEScheme) (A B : ClassicalVerifier) (h : A.msgBound = B.msgBound)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (tape : Str) (tr : Transcript) (p : RSPPublicSetup) :
    protocolCCZRecordedKeys S A lam C boundary tape tr p = protocolCCZRecordedKeys S B lam C boundary tape tr p := by
  unfold protocolCCZRecordedKeys mbqcTerminalKeyAt MBQCCopyLayout.replay
  simp only [h]

private theorem enlargedWorkspaceMask_zero {n p q width : ℕ} (size : n+p+q = width)
    (mask : Qubits (n+p)) (hCore : ∀ j : Fin (n+p), j.val < n → mask j = false) :
    let enlarged : Qubits width := size ▸ Fin.addCases mask (fun _ : Fin q => false)
    ∀ j : Fin width, j.val < n ∨ n+p ≤ j.val → enlarged j = false := by
  subst width
  intro enlarged j hj
  change Fin.addCases mask (fun _ : Fin q => false) j = false
  induction j using Fin.addCases with
  | left t =>
    rw [Fin.addCases_left]
    exact hCore t (hj.resolve_right (Nat.not_le_of_lt t.isLt))
  | right t => exact Fin.addCases_right t

/-- The original Four and decoration rounds preserve the entire
authenticated input mass. The late CCZ and target law on their strict
physical paths therefore gives the honest law at disclosure. -/
theorem protocolNativeHonestForestLaw_of_afterFour
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hFour : ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank)
    (hCap : V.msgBound = front.msgBound) (hCapBefore : V.msgBound = beforeCCZ.msgBound)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (lam : ℕ) (C : TargetCircuit)
    (hNext : ∀ tape tr, let x := commonInput lam C
      tr.length < beforeCCZ.rounds x → V.next (V.view x tape tr) = beforeCCZ.next (beforeCCZ.view x tape tr))
    (hTail : ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep M lam C) :
    ProtocolNativeHonestForestLaw (V := V) hFront physicalBase Pprep M lam C := by
  obtain ⟨reveal,context,bounds,send,check,fourSend,fourCheck,terminalSend,terminalCommand,
    hCB,hState,hRoute,hTCB,hTRoute,hContext,hCapFits,hSizes,_⟩ := hFour
  intro referenceTape x boundary plans p N later prep long evalBounds Q
  unfold ProtocolHonestForestOutputLaw
  intro x' μ v depth bits jobs N' w start tape past hTape hPast hPass
  change past.length = front.rounds x+1 at hPast
  change (front.output (front.view x tape (past.take (front.rounds x)))).isSome = true at hPass
  let base := (physicalBase x).length
  let gates := protocolFourGateSlots lam C
  let reports := protocolFourReportSlots lam C
  let short := protocolFourAndGadgetRounds lam C
  let P := prep.appendDisclosure
  let width := evalBounds.width M.toTM2ComputableAux-P.n
  let wordsBefore := protocolCCZRecordedKeys S beforeCCZ lam C boundary tape past p
  let words := protocolCCZRecordedKeys S V lam C boundary tape past p
  let π := protocolPrivatePermutation lam C boundary tape
  let runs := protocolPreparationRunTapes lam C boundary tape
  have hWords : wordsBefore = words := protocolCCZRecordedKeys_cap S beforeCCZ V hCapBefore.symm lam C boundary tape past p
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w boundary tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  have hFit : base+mbqcPlanVertices plans ≤ prep.n := (hLayout lam C).2.2 referenceTape
  have hFitTape : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary tape) ≤ prep.n := by
    rw [hPlans]
    exact hFit
  obtain ⟨hBefore, hPrep, hBounds⟩ := hSizes lam C
  have hClock : P.steps.length = front.rounds x+1 := by rw [Prover.appendDisclosure_rounds,hPrep]
  have hBeforeCap := hCapBefore.symm.trans hCap
  obtain ⟨⟨R'⟩,hCtx⟩ := of_accepted_front hFront hAuth hBeforeCap hContext lam C tape past base prep.n
    (hLayout lam C).1 (hLayout lam C).2.1 hFitTape
    (show front.rounds x ≤ past.length from hPast ▸ Nat.le_succ _) hPass
  let TypedReplay (ps : List MBQCCopyPlan) (target : ClassicalVerifier) :=
    let u := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length ps
    FourRosterReplay v depth bits base prep.n (2*rspAttemptCount u.calibration u.modes.length u.defect+1)
      gates reports π jobs runs (protocolCCZRecordedKeys S target lam C boundary tape past u)
  have hOriginal : TypedReplay (protocolRosterPlansFromTape lam C boundary tape) beforeCCZ := R'
  have hRef : TypedReplay plans beforeCCZ := hPlans ▸ hOriginal
  let R : FourRosterReplay v depth bits base prep.n start gates reports π jobs runs words := hWords ▸ hRef
  refine ⟨R,?_⟩
  intro ref ψ sample
  have hHorizon : short ≤ long := by unfold short long protocolThroughTargetRounds protocolThroughCCZRounds; omega
  have hg : 2*(3*7^v) ≤ gates := Nat.mul_le_mul_right _ (by decide : 2 ≤ 195)
  have hCtx' (q : Transcript) (hq : front.rounds x ≤ q.length) (he : q.take (front.rounds x) = past.take (front.rounds x)) :
      context (beforeCCZ.view x tape q) = contextWord v depth bits base start π jobs runs words := by
    let contextFor (ps : List MBQCCopyPlan) :=
      let u := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length ps
      contextWord v depth bits base (2*rspAttemptCount u.calibration u.modes.length u.defect+1) π jobs runs
        (protocolCCZRecordedKeys S beforeCCZ lam C boundary tape past u)
    have h := hCtx q hq he
    change context (beforeCCZ.view x tape q) = contextFor (protocolRosterPlansFromTape lam C boundary tape) at h
    rw [hPlans] at h
    exact h.trans (congrArg (contextWord v depth bits base start π jobs runs) hWords)
  have hNext' (tail : Transcript) (ht : tail.length < short) :
      (beforeCCZ.next (beforeCCZ.view x tape (past++tail))).take (beforeCCZ.msgBound x) =
      (V.next (V.view x tape (past++tail))).take (V.msgBound x) := by
    have hLen : (past++tail).length < beforeCCZ.rounds x := by
      rw [List.length_append,hPast,hBefore]
      exact Nat.add_lt_add_left ht _
    rw [hNext tape (past++tail) hLen,hCapBefore]
  have hRun := runFrom_originalFour_thenCompiledTarget M (final := V) hCB hState hRoute hTCB hTRoute hCapFits
    lam C tape past R rfl (original_rounds lam C) hBounds hg hDecode ref hHorizon hClock (hPast.trans hClock.symm)
    hPass hCtx' hNext'
  let shortQ := appendSharedPipeline M.toTM2ComputableAux P evalBounds rfl short
  let size : shortQ.n+(long-short)*width = Q.n := by
    change P.n+short*width+(long-short)*width = P.n+long*width
    rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel hHorizon]
  let remaining := protocolCCZDistillationRounds lam C+(targetReadRounds lam C).length
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let answer (tr : Transcript) := V.output (V.view x tape tr)
  have hStrict (raw : R.StrictReportArray) (tr : Transcript) (ξ : QState shortQ.n)
      (hTime : tr.length = front.rounds x+1+short) (hPassFour : beforeCCZ.output (beforeCCZ.view x tape tr) = some [])
      (hPrefix : past <+: tr) (hWords : ∀ i : Fin (rounds jobs depth),
        (tr[past.length+i.val]?).map Prod.snd = some (List.ofFn (R.physical i (raw.val i) (raw.property i)).shared.reply))
      (hStateFour : let out := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
        let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
        ∃ mask : Qubits shortQ.n, (∀ j, j.val < P.n → mask j = false) ∧
          ξ = appendZeroState decorated (short*width) ∘ xorBits mask)
      (sample : Option Str) :
      runFrom (adaptiveParty next answer) Q sample (P.steps.length+0+short) remaining tr
        (size ▸ appendZeroState ξ ((long-short)*width)) = bornWeight ξ * compiledTargetLaw lam C sample := by
    let out := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
    obtain ⟨mask,hCore,hξ⟩ := hStateFour
    let enlarged : Qubits Q.n := size ▸ Fin.addCases mask (fun _ : Fin ((long-short)*width) => false)
    have hZero : ∀ j : Fin Q.n, j.val < P.n ∨ P.n+short*width ≤ j.val → enlarged j = false :=
      enlargedWorkspaceMask_zero size mask hCore
    have hAppend : (size ▸ appendZeroState ξ ((long-short)*width) : QState Q.n) =
        appendZeroState decorated (long*width) ∘ xorBits enlarged := by
      rw [hξ]
      exact appendZeroState_horizon_xor decorated short long width hHorizon size mask
    have hNorm : bornWeight ξ = bornWeight decorated := by
      rw [hξ]
      exact (Equiv.sum_comp (xorMask_involutive mask).toPerm (fun z => ‖appendZeroState decorated (short*width) z‖^2)).trans
        (appendZeroState_bornWeight decorated (short*width))
    rw [Nat.add_zero,hAppend,hNorm]
    exact hTail referenceTape tape past hTape hPast hPass R hg ref raw tr enlarged hTime hPassFour hPrefix hWords hZero sample
  have hResult := hRun hStrict sample
  have hStart : (P.steps.length+0) = front.rounds x+1 := by rw [Nat.add_zero,hClock]
  have hRest : short+remaining = long := (Nat.add_assoc ..).symm
  have hInitial : (size ▸ appendZeroState (appendZeroState ψ (short*width)) ((long-short)*width) : QState Q.n) =
      appendZeroState ψ (long*width) := appendZeroState_horizon ψ short long width hHorizon size
  change runFrom (adaptiveParty next answer) Q sample (P.steps.length+0) (short+remaining) past
      (size ▸ appendZeroState (appendZeroState ψ (short*width)) ((long-short)*width)) =
    bornWeight ψ * compiledTargetLaw lam C sample at hResult
  rw [hStart,hRest,hInitial] at hResult
  exact hResult.trans (congrArg (· * compiledTargetLaw lam C sample) (appendZeroState_bornWeight ψ (long*width)).symm)

end

end QSampVerif.HNTest.NativeMeasurement
