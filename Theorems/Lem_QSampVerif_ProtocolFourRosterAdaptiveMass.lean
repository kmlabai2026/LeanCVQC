import Theorems.Lem_QSampVerif_ProtocolFourRosterStrictMass
import Theorems.Lem_QSampVerif_ProtocolFourTerminalAdaptive
import Theorems.Lem_QSampVerif_NativeAdaptivePathJoin

set_option autoImplicit false
set_option maxRecDepth 9300
set_option maxHeartbeats 7700000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeProgramEncoding
open Distillation NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical

/-- The exact literal accepted adaptive path for a strict original
report array, including both the authenticated physical output state
and the spent interpreter workspaces. -/
theorem original_fourAndDecoration_path {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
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
    (ψ : QState (Pprep lam C).n) (raw : R.StrictReportArray) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let total := protocolFourAndGadgetRounds lam C
    let N := rounds jobs depth
    let G := (gadgetTerminalJobIndices jobs).length
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let hTotal : N+G = total := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
    let hFourFit : 0+N ≤ total := by omega
    let wFour := sharedEvalReplyWords M P gates reports total 0 N hFourFit
    let wTail := sharedEvalReplyWords M P gates reports total N G hTotal.le
    let rows := fun i : Fin N => R.physical i (raw.val i) (raw.property i)
    let padded := fun i : Fin N => (rows i).shared.reply
    let pathFour := wFour.symm padded
    let pathTail := wTail.symm (fun _ _ => false)
    let path := appendPath full (P.steps.length+0) N G pathFour pathTail
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let initial : QState full.n := appendZeroState ψ work
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let decide (tr : Transcript) := V.output (V.view x tape tr)
    let leaf := adaptivePath full next (P.steps.length+0) (N+G) path past initial
    let out := (List.ofFn rows).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
    P.steps.length = start → past.length = P.steps.length →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    leaf.1.length = start+total ∧ decide leaf.1 = some [] ∧ bornWeight leaf.2 = bornWeight out ∧
      (∃ mask : Qubits full.n, (∀ j, j.val < P.n → mask j = false) ∧
        leaf.2 = appendZeroState decorated work ∘ xorBits mask) ∧
      past <+: leaf.1 ∧ ∀ i : Fin N, (leaf.1[past.length+i.val]?).map Prod.snd = some (List.ofFn (padded i)) := by
  intro x cut start total N G gates reports P full hTotal hFourFit wFour wTail rows padded pathFour pathTail path work initial
    next decide leaf out decorated hClock hPastLen hFront hContext
  let first := adaptivePath full next (P.steps.length+0) N pathFour past initial
  let hist := past ++ (adaptiveRecords full next (P.steps.length+0) N pathFour past).map Prod.snd
  obtain ⟨hHist,_,⟨carried,hCore,hCarried⟩,hContinue⟩ := R.original_adaptivePath M hCB hState hRoute hFit lam C tape past ψ
    hRounds hBounds raw.val raw.property hDecode hClock hPastLen hFront hContext
  change first.1 = hist at hHist
  have hFirstLen : hist.length = start+N := by
    have hLen := (sharedEvalReplyWords_terminal M P gates reports total next 0 N hFourFit past padded).1
    change hist.length = past.length+N at hLen
    exact hLen.trans (congrArg (·+N) (hPastLen.trans hClock))
  have hPrefix : hist.take start = past := by rw [← hClock,← hPastLen]; exact List.take_append_length
  have hCut : hist.take cut = past.take cut := by
    exact ((List.take_take).trans (congrArg (fun n => hist.take n) (Nat.min_eq_left (Nat.le_succ cut)))).symm.trans
      (congrArg (List.take cut) hPrefix)
  let carriedState : QState full.n := appendZeroState out work ∘ xorBits carried
  change first.2 = carriedState at hCarried
  have hTailContext (q : Transcript) (hq : cut ≤ q.length) (he : q.take cut = hist.take cut) :
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys :=
    hContext q hq (he.trans hCut)
  have hClean (i : Fin G) : (sharedEvalPlacement M P gates reports total ⟨N+i.val,by have := i.isLt; omega⟩).WorkspaceZero
      M.toTM2ComputableAux carriedState := by
    let j : Fin total := ⟨N+i.val,by have := i.isLt; omega⟩
    have hBefore : N ≤ j.val := Nat.le_add_right ..
    have h := sharedEvalWorkspace_after_four M P gates reports total N next past ψ j hBefore pathFour
    change (sharedEvalPlacement M P gates reports total j).WorkspaceZero M.toTM2ComputableAux first.2 at h
    exact hCarried ▸ h
  have hTail := R.original_terminalAdaptivePath M hTCB hTRoute hFit lam C tape hist out hJobs hRounds hBounds hg hDecode
    hFirstLen hTailContext hContinue carried hCore hClean
  let second := adaptivePath full next (P.steps.length+N) G pathTail hist carriedState
  have hJoined : leaf = second :=
    (adaptivePath_appendPath full next (P.steps.length+0) N G pathFour pathTail past initial).trans
      (congrArg₂ (adaptivePath full next (P.steps.length+N) G pathTail) hHist hCarried)
  have hAccept : decide second.1 = some [] := hTail.2.2.1
  have hm : bornWeight second.2 = bornWeight out := hTail.2.2.2.2.1
  have hLength : second.1.length = start+total := hTail.2.1
  obtain ⟨mask,hMask,hDecorated⟩ := hTail.2.2.2.2.2
  refine ⟨congrArg (fun a : Transcript × QState full.n => a.1.length) hJoined |>.trans hLength,
    (congrArg (fun a : Transcript × QState full.n => decide a.1) hJoined).trans hAccept,
    (congrArg (fun a : Transcript × QState full.n => bornWeight a.2) hJoined).trans hm,
    ⟨mask,hMask,(congrArg (fun a : Transcript × QState full.n => a.2) hJoined).trans hDecorated⟩,?_⟩
  have hLog : second.1 = hist ++ (adaptiveRecords full next (P.steps.length+N) G pathTail hist).map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay full next (P.steps.length+N) G pathTail hist carriedState)
  have hWords : hist.length = past.length+N ∧ ∀ i : Fin N,
      (hist[past.length+i.val]?).map Prod.snd = some (List.ofFn (padded i)) :=
    sharedEvalReplyWords_terminal M P gates reports total next 0 N hFourFit past padded
  rw [congrArg Prod.fst hJoined,hLog]
  refine ⟨(List.prefix_append _ _ : past <+: hist).trans (List.prefix_append _ _),?_⟩
  intro i
  rw [List.getElem?_append_left (by rw [hWords.1]; exact Nat.add_lt_add_left i.isLt _)]
  exact hWords.2 i

/-- The verifier accepts the complete original Four and decoration
suffix with at least the entire incoming honest authenticated mass. The
probability is for the literal adaptive prover on the original tape. -/
theorem original_fourAndDecoration_mass {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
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
    let total := protocolFourAndGadgetRounds lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let decide (tr : Transcript) := V.output (V.view x tape tr)
    P.steps.length = start → past.length = P.steps.length →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    bornWeight ψ ≤ runFrom (adaptiveParty next decide) full (some []) (P.steps.length+0) total past (appendZeroState ψ work) := by
  intro x cut start total gates reports P full ψ work next decide hClock hPastLen hFront hContext
  let N := rounds jobs depth
  let G := (gadgetTerminalJobIndices jobs).length
  have hTotal : N+G = total := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
  have hFourFit : 0+N ≤ total := by omega
  let wFour := sharedEvalReplyWords M P gates reports total 0 N hFourFit
  let wTail := sharedEvalReplyWords M P gates reports total N G hTotal.le
  let rows (raw : R.StrictReportArray) (i : Fin N) := R.physical i (raw.val i) (raw.property i)
  let padded (raw : R.StrictReportArray) (i : Fin N) : Qubits reports := (rows raw i).shared.reply
  let pathFour (raw : R.StrictReportArray) := wFour.symm (padded raw)
  let pathTail := wTail.symm (fun _ _ => false)
  let path (raw : R.StrictReportArray) := appendPath full (P.steps.length+0) N G (pathFour raw) pathTail
  have hInj : Function.Injective path := by
    intro a b h
    have hb : padded a = padded b := wFour.symm.injective (appendPath_head h)
    apply Subtype.ext
    funext i
    exact fourSharedReport_injective (R.slots _).2 (congrFun hb i)
  let initial : QState full.n := appendZeroState ψ work
  let mass (a : Path full (P.steps.length+0) (N+G)) :=
    let leaf := adaptivePath full next (P.steps.length+0) (N+G) a past initial
    if decide leaf.1 = some [] then bornWeight leaf.2 else 0
  have hPathMass (raw : R.StrictReportArray) :
      mass (path raw) = bornWeight ((List.ofFn (rows raw)).foldl FourPhysicalRecord.project ψ) := by
    obtain ⟨_,hAccept,hWeight,_⟩ := R.original_fourAndDecoration_path M hCB hState hRoute hTCB hTRoute hFit
      lam C tape past hJobs hRounds hBounds hg hDecode ψ raw hClock hPastLen hFront hContext
    let leaf := adaptivePath full next (P.steps.length+0) (N+G) (path raw) past initial
    change decide leaf.1 = some [] at hAccept
    change (if decide leaf.1 = some [] then bornWeight leaf.2 else 0) = _
    rw [if_pos hAccept]
    exact hWeight
  have hSum : (∑ a : Path full (P.steps.length+0) (N+G), mass a) ≤
      runFrom (adaptiveParty next decide) full (some []) (P.steps.length+0) total past initial := by
    have hr := runFrom_eq_adaptivePaths full next decide (some []) (P.steps.length+0) (N+G) past initial
    exact hr.symm.le.trans_eq (congrArg (fun n => runFrom (adaptiveParty next decide) full (some []) (P.steps.length+0) n past initial) hTotal)
  calc
    bornWeight ψ = ∑ raw : R.StrictReportArray, bornWeight ((List.ofFn (rows raw)).foldl FourPhysicalRecord.project ψ) :=
      (R.chronological_strict_mass ref).symm
    _ = ∑ raw : R.StrictReportArray, mass (path raw) := Finset.sum_congr rfl (fun raw _ => (hPathMass raw).symm)
    _ = ∑ a ∈ Finset.univ.image path, mass a := (Finset.sum_image (fun a _ b _ h => hInj h)).symm
    _ ≤ ∑ a : Path full (P.steps.length+0) (N+G), mass a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro a _ _
      dsimp only [mass]
      exact ite_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl
    _ ≤ _ := hSum

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
