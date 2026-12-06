import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourCCZHandoff
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourKeptOutput
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourCCZInputCut
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadProjection
import Theorems.Lem_QSampVerif_ProtocolFourRosterCommands

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open FourOriginalClearFrontier FourRosterReplay TrapCode RealCompilerLayout TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation
  protocolPreparationRunTapes protocolPreparationFrontSetup protocolCCZRecordedKeys protocolNativeRetainedFourOutput

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZ (v d : ℕ) (jobs : List PreparationTreeKind) := OriginalRosterCCZRows v d jobs → ZMod 2 × ZMod 2
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : FourJobs jobs, Fin (4^d) → Key (originalRosterWidth jobs v j)
private abbrev Cols (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

/-- The passing representative of the exact graph/Four scalar
determines the original prepared CCZ input and literal collection of
post-decoration verifier effects. -/
def ProtocolNativeGraphFourPassingCCZSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let jobs := protocolPreparationJobs lam C
    let boundary := (offset x).length
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let cut := front.rounds x
    let start := cut+1
    let N := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let book := fourOriginalRosterKeyEquiv d width pattern
    let E := originalRosterSelectedGraphPadSplit v d jobs
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    let literal := start+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let stop := beforeCCZ.rounds x
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take cut))).isSome = true) →
    (∀ tape τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    ∀ (observe : ((Rows v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)))
      (w : CCZ v d jobs → Leaves jobs v d → Str × Transcript) (pub : CCZ v d jobs → Transcript → Str)
      (disclosure : Str),
    ProtocolNativeOriginalGraphFourLiteralHistories S b front prior V Pprep suffix offset physicalBase family
      lam C P reference observe w pub →
    ∀ (css : ∀ j : FourJobs jobs, AddSubgroup (Word (width j))) (s : FourJobs jobs → ℂ),
    (∀ i : FourJobs jobs, let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) = cssAmplitudes (css i) (s i)) →
    ∀ (columns : Cols v d jobs) (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ) (c : CCZ v d jobs)
      (a : Path P cut 1) (r : Path P start N) (root : ∀ i : FourJobs jobs, Key (width i))
      (G : Matrix (Qubits P.n) (FourOriginalRosterWords d width N ×
        ((OriginalRosterCCZRows v d jobs → Bool) × Ref)) ℂ),
    let tape (l : Leaves jobs v d) := (w c l).1
    let hist (l : Leaves jobs v d) := (w c l).2
    let publicPast := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (hist (fun _ _ => 0))
    let path := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) publicPast r css
    let pass := ∃ measured, path.passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
    let next (l : Leaves jobs v d) (tr : Transcript) := (V.next (V.view x (tape l) tr)).take (V.msgBound x)
    let disclosed (l : Leaves jobs v d) := adaptiveResourceHistory P (next l) cut 1 a (hist l)
    let full (l : Leaves jobs v d) := adaptiveResourceHistory P (pub c) start N r (disclosed l)
    let kept := originalGraphFourKeptOutput P front beforeCCZ V lam C tape hist disclosure decode css (pub c) a r root
    let ket := (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η)
    (¬ pass → kept = 0) ∧
    ∀ h : pass,
      let l := book.symm (root,h.choose)
      let pad := E.symm (l,c)
      ∃ R : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes
          (protocolCCZRecordedKeys S V lam C boundary (tape l) (hist l) setup),
        let G' := R.originalRosterAfterFourCCZOuter (aux *ᵥ η) G
        let cols := originalRosterGraphPaddedColumns pad columns
        let record (q : Path P literal count) := adaptiveResourceHistory P (next l) literal count q (full l)
        let outer (q : Path P literal count) :=
          (adaptivePathKraus P (next l) literal count q (full l) * G').submatrix id R.originalRosterAfterFourCCZDecoration
        let prepared := R.originalRosterAfterFourCCZDecoratedCipher cols
        R.originalRosterSelectedGraphPadTable = pad ∧ R.originalRosterKeyTape = (root,h.choose) ∧
        R.originalRosterPublicNext start = pub c ∧ (tape l).drop boundary = reference.drop boundary ∧
        (hist l).length = cut ∧ (front.output (front.view x (tape l) (hist l))).isSome = true ∧
        (disclosed l).length = start ∧ (full l).length = literal ∧
        (∀ q : Path P literal count, disclosed l <+: record q ∧ (record q).length = stop) ∧
        kept (amplitudeDensity (G *ᵥ ket)) = ∑ q : Path P literal count,
          if (beforeCCZ.output (beforeCCZ.view x (tape l) (record q))).isSome then
            protocolNativeRetainedFourOutput V lam C P stop (tape l) (record q) (amplitudeDensity (outer q *ᵥ prepared))
          else 0

/-- Starting with the exact graph/Four output, reconstruct the original
Four-passing branch and use its actual decoration replies to enter
the original Section 10 program. -/
theorem protocolNativeGraphFourPassingCCZ
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    ProtocolNativeGraphFourPassingCCZSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) (Ref := Ref) lam C P reference := by
  unfold ProtocolNativeGraphFourPassingCCZSpec
  intro x μ v d bits jobs boundary setup sourceRounds π tapes cut start N width pattern book E decode literal count stop
    hPrior hTarget hFrontPass hPriorPass observe w pub disclosure hLiteral css s hFrame columns η aux c a r root G
    tape hist publicPast path pass next disclosed full kept ket
  have hKept := originalGraphFourKeptOutput_literal (v := v) (d := d) (jobs := jobs) P front beforeCCZ V lam C
    tape hist disclosure css (pub c) a r root
  change (∀ h : pass, let l := book.symm (root,h.choose)
    book l = (root,h.choose) ∧ path.passes 0 N (fourOriginalRosterMeasuredEquiv width (book l).2) ∧
    kept = protocolNativeRetainedFourOutput V lam C P (start+N) (tape l) (full l)) ∧ (¬ pass → kept = 0) at hKept
  refine ⟨hKept.2,?_⟩
  intro h l pad
  obtain ⟨hBook,_,hOutput⟩ := hKept.1 h
  obtain ⟨hSame,hPrefix,hFront,_,R,hTable,hPub⟩ := hLiteral c l
  have hPadPair : E pad = (l,c) := E.apply_symm_apply _
  have hPads := R.originalRosterSelectedGraphPadSplit_recorded
  change (E R.originalRosterSelectedGraphPadTable).1 = R.originalRosterLeafPads at hPads
  rw [hTable,hPadPair] at hPads
  have hRoot : R.originalRosterKeyTape = (root,h.choose) := by
    change book R.originalRosterLeafPads = _
    rw [← hPads]
    exact hBook
  have hClock : start+N = literal :=
    congrArg (start+·) ((originalRosterCount jobs d).symm.trans (FourRosterReplay.original_rounds lam C))
  have hDisclosure : (disclosed l).length = start :=
    (adaptiveResourceHistory_length P (next l) cut 1 a (hist l)).trans (congrArg (·+1) hPrefix)
  have hHistory : (full l).length = literal := by
    change (adaptiveResourceHistory P (pub c) start N r (adaptiveResourceHistory P (next l) cut 1 a (hist l))).length = _
    rw [adaptiveResourceHistory_length,adaptiveResourceHistory_length,hPrefix]
    exact hClock
  have hCSS (i : FourJobs jobs) :
      let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v (R.originalJobSecret j) π) = cssAmplitudes (css i) (s i) := by
    intro j
    have hRows : (secrets tapes).length = jobs.length :=
      (List.length_map (fun w : Str => w.getD 0 false)).trans R.rows.symm
    have hj : j.val < (secrets tapes).length := lt_of_lt_of_eq j.isLt hRows.symm
    have hSecret : (secrets tapes).getD j.val false = R.originalJobSecret j :=
      List.getD_eq_getElem _ _ hj
    let f (b : Bool) := mixedSingleWalsh (publicFrameSplit (pattern i)) (jobs[j].plainResourceColumn v b π)
    exact (congrArg f hSecret.symm).trans (hFrame i)
  let G' := R.originalRosterAfterFourCCZOuter (aux *ᵥ η) G
  let cols := originalRosterGraphPaddedColumns pad columns
  let inputAt (k : CCZ v d jobs) :=
    G *ᵥ (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli k aux *ᵥ originalRosterCCZGraphComplement columns η)
  have hInputAt : inputAt (E pad).2 = G' *ᵥ R.originalRosterAfterFourCCZCipher cols :=
    R.originalGraphFour_paddedCCZInput css s root (congrArg Prod.fst hRoot) pad columns η aux G hCSS
  have hCCZPad : (E pad).2 = c := congrArg Prod.snd hPadPair
  have hInput : G *ᵥ ket = G' *ᵥ R.originalRosterAfterFourCCZCipher cols :=
    (congrArg inputAt hCCZPad.symm).trans hInputAt
  have hStart :
      kept (amplitudeDensity (G *ᵥ ket)) =
        protocolNativeRetainedFourOutput V lam C P literal (tape l) (full l)
          (amplitudeDensity (G' *ᵥ R.originalRosterAfterFourCCZCipher cols)) := by
    let f (k : ℕ) := protocolNativeRetainedFourOutput V lam C P k (tape l) (full l)
    have hCut : kept = f literal := hOutput.trans (congrArg f hClock)
    calc
      _ = f literal (amplitudeDensity (G *ᵥ ket)) :=
        congrArg (fun g => g (amplitudeDensity (G *ᵥ ket))) hCut
      _ = _ := congrArg (fun z => f literal (amplitudeDensity z)) hInput
  have hStop : literal+count = stop := by
    change front.rounds x+1+protocolFourDistillationRounds lam C+protocolGadgetTerminalRounds lam C = beforeCCZ.rounds x
    rw [hCCZ.2.2.2.1 lam C,protocolFourAndGadgetRounds,Nat.add_assoc (front.rounds x+1)]
  have hRecords (q : Path P literal count) :
      disclosed l <+: adaptiveResourceHistory P (next l) literal count q (full l) ∧
      (adaptiveResourceHistory P (next l) literal count q (full l)).length = stop := by
    have hFull : disclosed l <+: full l := List.prefix_append _ _
    have hLater : full l <+: adaptiveResourceHistory P (next l) literal count q (full l) := List.prefix_append _ _
    exact ⟨hFull.trans hLater,(adaptiveResourceHistory_length P (next l) literal count q (full l)).trans
      ((congrArg (·+count) hHistory).trans hStop)⟩
  refine ⟨R,hTable,hRoot,hPub,hSame,hPrefix,hFront,hDisclosure,hHistory,hRecords,hStart.trans ?_⟩
  exact (protocolNativeRetainedFourOutput_toOriginalCCZ hCCZ hFour lam C P (tape l) (full l) R G' cols
    hPrior hTarget hHistory (hFrontPass (tape l)) (hPriorPass (tape l))).1

end
end QSampVerif.HNTest.NativeMeasurement
