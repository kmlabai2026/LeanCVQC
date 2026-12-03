import Theorems.Lem_QSampVerif_ProtocolFourRosterAdaptiveMass
import Theorems.Lem_QSampVerif_NativeSharedContinuationMass
import Theorems.Lem_QSampVerif_ProtocolPreparedTargetReportFamily

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 5300000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation
open QSampVerif.NativeEvalProgram
open scoped Classical

noncomputable section

/-- The actual native Four and decoration reports already carry the
whole input mass. An exact continuation on those original strict
reports therefore gives the complete protocol law from the prepared
joint forest before the first Four round. -/
theorem runFrom_originalFour_thenCompiledTarget {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V final : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTCB : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTRoute : ProtocolFourTerminalRoute V send terminalSend) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hJobs : jobs = protocolPreparationJobs lam C)
    (hRounds : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hg : 2*(3*7^v) ≤ protocolFourGateSlots lam C)
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (ref : ({i : Fin (Pprep lam C).n // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let short := protocolFourAndGadgetRounds lam C
    let long := protocolThroughTargetRounds lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let bounds := sharedEvalBounds M P.n gates reports
    let first := appendSharedPipeline M.toTM2ComputableAux P bounds rfl short
    let later := appendSharedPipeline M.toTM2ComputableAux P bounds rfl long
    let shortWork := short*(bounds.width M.toTM2ComputableAux-P.n)
    let extraWork := (long-short)*(bounds.width M.toTM2ComputableAux-P.n)
    let atRound := P.steps.length+0
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    let ψ₀ : QState first.n := appendZeroState ψ shortWork
    let before (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let next (tr : Transcript) := (final.next (final.view x tape tr)).take (final.msgBound x)
    let answer (tr : Transcript) := final.output (final.view x tape tr)
    let remaining := protocolCCZDistillationRounds lam C+(targetReadRounds lam C).length
    ∀ (hHorizon : short ≤ long),
    let width : later.n = first.n+extraWork := by
      change P.n+long*(bounds.width M.toTM2ComputableAux-P.n) =
        P.n+short*(bounds.width M.toTM2ComputableAux-P.n)+(long-short)*(bounds.width M.toTM2ComputableAux-P.n)
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel hHorizon]
    let lift (u : QState first.n) : QState later.n := width.symm ▸ appendZeroState u extraWork
    P.steps.length = start → past.length = P.steps.length →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    (∀ tail : Transcript, tail.length < short → before (past++tail) = next (past++tail)) →
    (∀ (raw : R.StrictReportArray) (tr : Transcript) (ξ : QState first.n),
      let out := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
      let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
      tr.length = start+short → V.output (V.view x tape tr) = some [] →
      past <+: tr → (∀ i : Fin (rounds jobs depth),
        (tr[past.length+i.val]?).map Prod.snd = some (List.ofFn (R.physical i (raw.val i) (raw.property i)).shared.reply)) →
      (∃ mask : Qubits first.n, (∀ j, j.val < P.n → mask j = false) ∧
        ξ = appendZeroState decorated shortWork ∘ xorBits mask) →
      ∀ sample : Option Str, runFrom (adaptiveParty next answer) later sample
        (atRound+short) remaining tr (lift ξ) = bornWeight ξ * compiledTargetLaw lam C sample) →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) later sample
      atRound (short+remaining) past (lift ψ₀) = bornWeight ψ * compiledTargetLaw lam C sample := by
  intro x cut start short long gates reports P bounds first later shortWork extraWork atRound ψ ψ₀ before next answer remaining
    hHorizon width lift hClock hPast hFront hContext hNext hContinue
  let N := rounds jobs depth
  let G := (gadgetTerminalJobIndices jobs).length
  have hTotal : N+G = short := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
  have hFourFit : 0+N ≤ short := by omega
  let wFour := sharedEvalReplyWords M P gates reports short 0 N hFourFit
  let wTail := sharedEvalReplyWords M P gates reports short N G hTotal.le
  let rows (raw : R.StrictReportArray) (i : Fin N) := R.physical i (raw.val i) (raw.property i)
  let padded (raw : R.StrictReportArray) (i : Fin N) : Qubits reports := (rows raw i).shared.reply
  let pathFour (raw : R.StrictReportArray) := wFour.symm (padded raw)
  let pathTail := wTail.symm (fun _ _ => false)
  let path (raw : R.StrictReportArray) := appendPath first atRound N G (pathFour raw) pathTail
  have hInj : Function.Injective path := by
    intro a b h
    have hb : padded a = padded b := wFour.symm.injective (appendPath_head h)
    apply Subtype.ext
    funext i
    exact fourSharedReport_injective (R.slots _).2 (congrFun hb i)
  let pathEmbedding : R.StrictReportArray ↪ Path first atRound (N+G) := ⟨path,hInj⟩
  let mass (raw : R.StrictReportArray) := bornWeight ((List.ofFn (rows raw)).foldl FourPhysicalRecord.project ψ)
  have hMass : (∑ raw, mass raw) = bornWeight ψ := R.chronological_strict_mass ref
  let actual (sample : Option Str) := runFrom (adaptiveParty next answer) later sample
    atRound (short+remaining) past (lift ψ₀)
  let ideal (sample : Option Str) := bornWeight ψ * compiledTargetLaw lam C sample
  have hLower (sample : Option Str) : ideal sample ≤ actual sample := by
    have hBound := runFrom_sharedPipeline_of_pathFamily M.toTM2ComputableAux P bounds rfl hHorizon
      atRound (N+G) remaining (by change P.steps.length+0+(N+G) ≤ P.steps.length+short; omega)
      before next answer sample past ψ₀ (fun tail ht => hNext tail (hTotal ▸ ht)) pathEmbedding
      (fun raw => mass raw * compiledTargetLaw lam C sample) (by
        intro raw leaf
        obtain ⟨hTime,hVerdict,hWeight,hPhysical,hPrefix,hWords⟩ := R.original_fourAndDecoration_path M hCB hState hRoute hTCB hTRoute hFit
          lam C tape past hJobs hRounds hBounds hg hDecode ψ raw hClock hPast hFront hContext
        change leaf.1.length = start+short at hTime
        change V.output (V.view x tape leaf.1) = some [] at hVerdict
        change bornWeight leaf.2 = mass raw at hWeight
        obtain ⟨mask,hCore,hPhysical⟩ := hPhysical
        have hL := hContinue raw leaf.1 leaf.2 hTime hVerdict hPrefix hWords ⟨mask,hCore,hPhysical⟩ sample
        rw [hWeight] at hL
        change mass raw * compiledTargetLaw lam C sample ≤ runFrom (adaptiveParty next answer) later sample
          (atRound+(N+G)) remaining leaf.1 (lift leaf.2)
        rw [hTotal,hL])
    change (∑ raw, mass raw * compiledTargetLaw lam C sample) ≤ runFrom (adaptiveParty next answer) later sample
      atRound (N+G+remaining) past (lift ψ₀) at hBound
    rw [← Finset.sum_mul,hMass,hTotal] at hBound
    exact hBound
  have hInput : bornWeight (lift ψ₀) = bornWeight ψ := by
    have hCast {a b : ℕ} (h : a = b) (f : QState a) : bornWeight (h ▸ f) = bornWeight f := by subst b; rfl
    change bornWeight (width.symm ▸ appendZeroState ψ₀ extraWork) = _
    rw [hCast]
    exact (appendZeroState_bornWeight ψ₀ extraWork).trans (appendZeroState_bornWeight ψ shortWork)
  have hCompiled : HasSum (compiledTargetLaw lam C) 1 := by
    simpa only [compiledTargetLaw_none,add_zero] using
      hasSum_option_real (compiledTargetLaw lam C) (compiledTargetLaw_hasSum_some lam C)
  have hIdeal : HasSum ideal (bornWeight ψ) := by simpa only [ideal,mul_one] using hCompiled.mul_left (bornWeight ψ)
  have hActual : HasSum actual (bornWeight ψ) := hInput ▸ runFrom_hasSum ..
  intro sample
  refine le_antisymm (le_of_not_gt ?_) (hLower sample)
  intro hStrict
  have ht := Summable.tsum_lt_tsum hLower (show ideal sample < actual sample from hStrict)
    hIdeal.summable hActual.summable
  rw [hIdeal.tsum_eq,hActual.tsum_eq] at ht
  exact (lt_irrefl _ ht)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
