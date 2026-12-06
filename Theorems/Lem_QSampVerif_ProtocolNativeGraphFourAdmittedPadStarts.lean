import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourForestPadBoundary
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourSelectedPrefix
import Theorems.Lem_QSampVerif_ProtocolLiteralFourDecorationPath
import Theorems.Lem_QSampVerif_ProtocolOriginalFourSharedSuffix
import Theorems.Lem_QSampVerif_ProtocolOriginalFourCommonPath

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13700
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : FourJobs (Jobs lam C), Fin (4^D lam C) → Key (originalRosterWidth (Jobs lam C) (V lam C) j)
private abbrev CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2
private abbrev Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (Jobs lam C).length, Fin ((Jobs lam C)[j].realCopies (D lam C)) →
    (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ
private abbrev Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (Jobs lam C)).length → Fin (14^D lam C) → Bool
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- One admitted original CCZ start retains the exact physical layout,
fresh key word, and protected callbacks of its passing Four prefix. -/
structure ProtocolNativeGraphFourAdmittedBoundary
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy prior : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (W : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
    (bank retained : Str → Str) (tape reference : Str) (boundary : ℕ) (original : Transcript)
    (layout : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (π : Equiv.Perm (Fin (3*7^V lam C))) (order : List Bool)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (c : CCZ lam C) (root : TargetOriginalFourRootPads (V lam C) lam C) : Prop where
  tape_eq : W.tape = tape
  private_suffix : W.tape.drop boundary = reference.drop boundary
  prior_eq : W.prior = original
  layout_eq : W.layout = layout
  orders_eq : W.run.orders = order
  permutation_eq : flatTrapPermutation W.run.π = π
  target_orders_eq : W.layout.originalTargetCCZOrder = fun i =>
    targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) order
  initial_eq : W.seed = NativeCCZKeyState.initial ambient W.run.nodes
  horizon_eq : W.run.horizon = protocolCCZDistillationRounds lam C
  pads_eq : W.run.originalCCZForestStartPads W.layout W.jobs slots =
    targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs (c,root))
  read : ∀ t : Transcript, W.prior <+: t →
    let view := Vfy.view x W.tape t
    let current := W.run.stateAt split tracks start (Vfy.msgBound x) t
    bank view = tup [wireList (List.ofFn (flatTrapPermutation W.run.π)),tup W.run.roster] ∧
    retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
    prior.output (prior.view x W.tape t) = current.map (fun _ => [])

/-- All physical pad choices at a passing original graph/Four row
have an actual starting witness for the original CCZ forest. -/
def ProtocolNativeGraphFourAdmittedPadStarts
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (bank retained : Str → Str)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) : Prop :=
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := V lam C
  let d := D lam C
  let jobs := Jobs lam C
  let cut := front.rounds x
  let start := cut+1
  let N := Cuts jobs d
  let deco := start+protocolFourDistillationRounds lam C
  let last := beforeCCZ.rounds x
  let count := protocolGadgetTerminalRounds lam C
  let boundary := (offset x).length
  let plans := protocolRosterPlansFromTape lam C boundary reference
  let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
  let bits := protocolCoinPrecision μ
  let base := (physicalBase x).length
  let π := protocolPrivatePermutation lam C boundary reference
  let tapes := protocolPreparationRunTapes lam C boundary reference
  let gates := protocolFourGateSlots lam C
  let reports := protocolFourReportSlots lam C
  let E := originalRosterSelectedGraphPadSplit v d jobs
  let width := originalRosterWidth jobs v
  let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
  let book := fourOriginalRosterKeyEquiv d width pattern
  prior.rounds x = last+protocolCCZDistillationRounds lam C →
  (∀ tape (q : Transcript), q.length < prior.rounds x → Vfy.next (Vfy.view x tape q) = prior.next (prior.view x tape q)) →
  ∀ (w : CCZ lam C → Leaves lam C → Str × Transcript) (pub : CCZ lam C → Transcript → Str),
    ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub →
  ∀ (css : ∀ i : FourJobs jobs, AddSubgroup (Word (width i)))
    (hCSS : ∀ (i : FourJobs jobs) (y : Fin 3 → Word (width i)),
      let j := originalRosterJobIndex jobs i
      preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y)
    (columns : Cols lam C) (fault : Fault lam C)
    (hClean : ∀ i l, fault i l = false →
      let j := originalCCZRosterJobIndex jobs i
      ∃ s : ℂ, columns j (originalCCZRosterLeafIndex d i l) = s •
        jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π)
    (disclosure : Str) (a : Path P cut 1) (r : Path P start N),
  ∀ (c : CCZ lam C)
    (measured : ∀ j : FourJobs jobs, Fin (fourTreeNodeOrder d).length → Key (3*width j)),
    let referencePast := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2
    (originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) referencePast r css).passes 0 N
      (fourOriginalRosterMeasuredEquiv width measured) →
    ∀ (root : TargetOriginalFourRootPads v lam C),
      let l := book.symm (root,measured)
      let tape := (w c l).1
      let graph := (w c l).2
      let next (q : Transcript) := (Vfy.next (Vfy.view x tape q)).take (Vfy.msgBound x)
      let disclosed := adaptiveResourceHistory P next cut 1 a graph
      let full := adaptiveResourceHistory P (pub c) start N r disclosed
      ∃ F : FourRosterReplay v d bits base (Pprep lam C).n sourceRounds gates reports π jobs tapes
          (protocolCCZRecordedKeys S Vfy lam C boundary tape graph setup),
        F.originalRosterSelectedGraphPadTable = E.symm (l,c) ∧ F.originalRosterKeyTape = (root,measured) ∧
        ∀ q : Path P deco count,
          let original := adaptiveResourceHistory P next deco count q full
          (beforeCCZ.output (beforeCCZ.view x tape original)).isSome = true ∧
          ∃ W : OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x last gates reports 0 split tracks,
            ProtocolNativeGraphFourAdmittedBoundary (prior := prior) W bank retained tape reference boundary original
              F.targetAcceptedLayout π (FourRosterReplay.secrets tapes) F.slots c root

/-- Choose the authenticated selected-pad representative for each
retained root and reconstruct the original admitted CCZ prefix. -/
theorem protocolNativeGraphFour_admittedPadStarts
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context targetSeed : Str → Str}
    {reveal ctx bounds send check fourSend fourCheck : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : Vfy.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hCB : ProtocolFourTypedCallbacks front ctx bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (hCtx : ProtocolFourRosterContextSpec beforeCCZ offset bank ctx)
    (hSeed : TargetInitialFromViewSpec context targetSeed)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    ProtocolNativeGraphFourAdmittedPadStarts (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) bank retained split tracks lam C P reference := by
  unfold ProtocolNativeGraphFourAdmittedPadStarts
  intro x μ v d jobs cut start N deco last count boundary plans p sourceRounds bits base π tapes gates reports E width pattern book
    hPrior hNext w pub hSelected css hCSS columns fault hClean disclosure a r c measured referencePast hPass
    root l tape graph next disclosed full
  unfold ProtocolNativeGraphFourSelectedPrefixes at hSelected
  have hOrigin := hSelected c l
  have hSuffix := hOrigin.1
  have hGraph : graph.length = cut := hOrigin.2.1
  have hFrontPass := hOrigin.2.2.1
  let F := hOrigin.2.2.2.choose
  have hTable := hOrigin.2.2.2.choose_spec.1
  have hPub := hOrigin.2.2.2.choose_spec.2
  have hPair : E (E.symm (l,c)) = (l,c) := E.apply_symm_apply _
  have hLeaves := F.originalRosterSelectedGraphPadSplit_recorded
  change (E F.originalRosterSelectedGraphPadTable).1 = F.originalRosterLeafPads at hLeaves
  rw [hTable,hPair] at hLeaves
  have hKeys : F.originalRosterKeyTape = (root,measured) := by
    change book F.originalRosterLeafPads = (root,measured)
    rw [← hLeaves]
    exact book.apply_symm_apply _
  have hLocalPass : (originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) referencePast r css).passes 0 N
      (fourOriginalRosterMeasuredEquiv width F.originalRosterKeyTape.2) := by
    rw [hKeys]
    exact hPass
  have hRefGraph : (w c (fun _ _ => 0)).2.length = cut := (hSelected c (fun _ _ => 0)).2.1
  have hRefLen : referencePast.length = start :=
    (adaptiveResourceHistory_length P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2).trans (congrArg (·+1) hRefGraph)
  have hDisclosure : disclosed.length = start :=
    (adaptiveResourceHistory_length P next cut 1 a graph).trans (congrArg (·+1) hGraph)
  have hPrefix : graph <+: disclosed := List.prefix_append _ _
  have hSize : N = protocolFourDistillationRounds lam C :=
    (FourRosterReplay.originalRosterCount jobs d).symm.trans (FourRosterReplay.original_rounds lam C)
  have hClock : full.length = deco :=
    (adaptiveResourceHistory_length P (pub c) start N r disclosed).trans (congrArg₂ Nat.add hDisclosure hSize)
  have hStop : deco+count = last :=
    (Nat.add_assoc start (protocolFourDistillationRounds lam C) count).trans (hCCZ.2.2.2.1 lam C).symm
  have hBeforeCap := hCCZ.2.2.2.2.2
  have hCtxOriginal := (FourRosterReplay.of_accepted_front_at_sharedSuffix hFront hAuth hLayout
    (hCap.trans hBeforeCap) (hBeforeCap.symm.trans hFrontCap) hCtx lam C tape reference graph hSuffix hGraph hFrontPass).2
  have hFullPref : graph <+: full := hPrefix.trans (List.prefix_append _ _)
  have hAtGraph (tr : Transcript) (h : graph <+: tr) : tr.take cut = graph := by
    rw [← hGraph]
    exact (List.prefix_iff_eq_take.mp h).symm
  have hFullGraph : (front.output (front.view x tape (full.take cut))).isSome = true :=
    hAtGraph full hFullPref ▸ hFrontPass
  have hFullContext (tr : Transcript) (h : full <+: tr) :
      ctx (beforeCCZ.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes
        (protocolCCZRecordedKeys S Vfy lam C boundary tape graph p) :=
    (hCtxOriginal tr (hAtGraph tr (hFullPref.trans h))).2
  have hPubLen (u w : Transcript) (he : u.length = w.length) : pub c u = pub c w := by
    rw [← hPub]
    simp only [originalRosterPublicNext,he]
  have hLocalCSS (i : FourJobs jobs) (y : Fin 3 → Word (width i)) :
      let j := originalRosterJobIndex jobs i
      preparationDistillationDecodedChecks jobs[j] (F.originalJobSecret j) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css i) y := by
    intro j
    have hRows : (secrets tapes).length = jobs.length :=
      (List.length_map (fun w : Str => w.getD 0 false)).trans F.rows.symm
    have hSecret : (secrets tapes).getD j.val false = F.originalJobSecret j :=
      List.getD_eq_getElem _ _ (lt_of_lt_of_eq j.isLt hRows.symm)
    rw [← hSecret]
    exact hCSS i y
  have hVerdicts := originalRosterLiteralVerdicts_of_sharedPath (front := front) (V := beforeCCZ)
    F P (pub c) x referencePast disclosed r css hPubLen (hRefLen.trans hDisclosure.symm) hDisclosure hLocalCSS hLocalPass
  have hAccept := F.literalAcceptDecoration hCB hState hRoute lam C tape full hClock
    (FourRosterReplay.original_rounds lam C) hFullGraph hFullContext hVerdicts
  refine ⟨F,hTable,hKeys,?_⟩
  intro q original
  let tail : Transcript := (adaptiveRecords P next deco count q full).map Prod.snd
  have hTail : tail.length = count :=
    (List.length_map Prod.snd).trans (adaptiveRecords_length P next deco count q full)
  have hFull : original = full++tail := rfl
  have hOutput : beforeCCZ.output (beforeCCZ.view x tape original) = some [] :=
    (congrArg (fun tr => beforeCCZ.output (beforeCCZ.view x tape tr)) hFull).trans (hAccept tail hTail)
  have hPassOriginal : (beforeCCZ.output (beforeCCZ.view x tape original)).isSome = true :=
    congrArg Option.isSome hOutput
  have hLength : original.length = last :=
    (adaptiveResourceHistory_length P next deco count q full).trans ((congrArg (·+count) hClock).trans hStop)
  have hPast : disclosed <+: original :=
    (List.prefix_append disclosed _).trans (List.prefix_append full _)
  have hColumns (i : Fin (cczRootJobIndices jobs).length) (l : Fin (14^d)) (h : fault i l = false) :
      let j := originalCCZRosterJobIndex jobs i
      ∃ s : ℂ, columns j (originalCCZRosterLeafIndex d i l) = s • jobs[j].plainResourceColumn v (F.originalJobSecret j) π := by
    intro j
    have hRows : (secrets tapes).length = jobs.length :=
      (List.length_map (fun w : Str => w.getD 0 false)).trans F.rows.symm
    have hSecret : (secrets tapes).getD j.val false = F.originalJobSecret j :=
      List.getD_eq_getElem _ _ (lt_of_lt_of_eq j.isLt hRows.symm)
    rw [← hSecret]
    exact hClean i l h
  have hCCZPad : (E F.originalRosterSelectedGraphPadTable).2 = c :=
    (congrArg (fun p => (E p).2) hTable).trans (congrArg Prod.snd hPair)
  have hEntered := protocolNativeGraphFourForestEntry hFront hAuth hLayout hCCZ hCap hFrontCap hSeed lam C tape reference
    graph disclosed original hSuffix hGraph hFrontPass hPrefix hDisclosure hPast hLength hPassOriginal
    hPrior (hNext tape) F columns fault hColumns
  let entry := hEntered.toPadBoundary lam C tape original F.targetAcceptedLayout columns fault F.slots hLength c root
    hCCZPad (congrArg Prod.fst hKeys)
  let W := entry.choose
  let detail := entry.choose_spec.choose_spec.choose_spec
  have hWait := detail.1
  have hTape := detail.2.1
  have hRecord := detail.2.2.1
  have hHorizon := detail.2.2.2.1
  have hOrders := detail.2.2.2.2.1
  have hPerm := detail.2.2.2.2.2.1
  have hSeed' := detail.2.2.2.2.2.2.1
  have hPad := detail.2.2.2.2.2.2.2.2.2.1
  have hRead := detail.2.2.2.2.2.2.2.2.2.2.1
  have hTargetOrder := congrArg (fun B : TargetAcceptedLayout v d (Pprep lam C).n lam C => B.originalTargetCCZOrder) hWait
  have hSuffixW := (congrArg (List.drop boundary) hTape).trans hSuffix
  refine ⟨hPassOriginal,W,hTape,hSuffixW,hRecord,hWait,hOrders,hPerm.symm,hTargetOrder,hSeed',hHorizon,hPad,?_⟩
  intro tr hTr
  exact hTape.symm ▸ hRead tr (hRecord ▸ hTr)

end

end QSampVerif.HNTest.NativeMeasurement
