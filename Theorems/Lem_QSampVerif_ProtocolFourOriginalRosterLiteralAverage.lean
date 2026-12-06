import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterCleanDisclosure
import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterTargetOutput
import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptReadoutFiber

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding CCZInjection
open FourOriginalClearFrontier _root_.QSampVerif.NativeEvalProgram
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : FourJobs jobs, Fin (4^d) → Key (originalRosterWidth jobs v j)

/-- The literal paired readout agrees on passing public Four paths
with the same retained keys. -/
noncomputable def OriginalRosterTargetPassingReadout {O : Type*}
    [Fintype O] [DecidableEq O]
    {v d : ℕ} {jobs : List PreparationTreeKind}
    (P : Prover) (front beforeCCZ Vfy : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (tape : Leaves jobs v d → Str) (history : Leaves jobs v d → Transcript)
    (disclosure : Str) (decode : Str → Option O)
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (pub : Transcript → Str) : Prop :=
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let endFour := start+N
    let Leaf := Leaves jobs v d
    let D := Path P cut 1
    let Raw := Path P start N
    let book := fourOriginalRosterKeyEquiv d width pattern
    let history₀ := history (fun _ _ => 0)
    let next (p : Leaf) (tr : Transcript) := (Vfy.next (Vfy.view x (tape p) tr)).take (Vfy.msgBound x)
    let output (p : Leaf) (tr : Transcript) := (Vfy.output (Vfy.view x (tape p) tr)).bind decode
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
    let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
    let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
    let readout (a : D) (b : Raw) (p : Leaf) := nativeAcceptedOutput P (next p) (output p) endFour
      (Vfy.rounds x-endFour) (after a b p)
    let path (a : D) (b : Raw) := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (past a) b V
    let pad (p : Leaf) := fourOriginalRosterMeasuredEquiv width (book p).2
    ∀ a b p p', (path a b).passes 0 N (pad p) → (path a b).passes 0 N (pad p') →
      (book p).1 = (book p').1 → readout a b p = readout a b p'

/-- The original guarded leaf-pad average after the public Four path,
with the literal retained output and its common reference-mass bound. -/
noncomputable def OriginalRosterTargetLeafAverageResult {S O : Type*}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    {v d : ℕ} {jobs : List PreparationTreeKind}
    (P : Prover) (front beforeCCZ prior Vfy : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (tape : Leaves jobs v d → Str) (history : Leaves jobs v d → Transcript)
    (disclosure : Str) (decode : Str → Option O)
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))) (s : FourJobs jobs → ℂ)
    (pub : Transcript → Str) : Prop :=
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let endFour := start+N
    let m k := 3*fourOriginalRosterWidth d width k
    let Leaf := Leaves jobs v d
    let Roots := ∀ j, Key (width j)
    let D := Path P cut 1
    let Raw := Path P start N
    let Q := ∀ i : Fin N, Key (m i.val)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let history₀ := history (fun _ _ => 0)
    let next (p : Leaf) (tr : Transcript) := (Vfy.next (Vfy.view x (tape p) tr)).take (Vfy.msgBound x)
    let output (p : Leaf) (tr : Transcript) := (Vfy.output (Vfy.view x (tape p) tr)).bind decode
    let A₁ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a history₀
    let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
    let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
    let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
    let readout (a : D) (b : Raw) (p : Leaf) := nativeAcceptedOutput P (next p) (output p) endFour
      (Vfy.rounds x-endFour) (after a b p)
    let path (a : D) (b : Raw) := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (past a) b V
    let keptReadout (a : D) (b : Raw) (root : Roots) :=
      let pass := ∃ measured, (path a b).passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
      @dite _ pass (Classical.propDecidable pass) (fun h => readout a b (book.symm (root,h.choose))) (fun _ => 0)
    ∀ (G : Matrix (Qubits P.n) (FourOriginalRosterWords d width 0 × S) ℂ)
      (F : FourOriginalRosterClear d width pattern V s 0) (aux : S → ℂ)
      (fault : FourJobs jobs → Fin (4^d) → Bool),
      (∀ j, (F j).SupportBound (fault j)) →
      (∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d) →
      (∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) →
      let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
      let outer (a : D) (b : Raw) (q : Q) :=
        (fourOriginalRosterFramedHistory (path a b).step (path a b).msg (path a b).raw (path a b).select
          (A₁ a * G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
      let weight (a : D) (b : Raw) (q : Q) := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (path a b) F q
      (∀ a b q, 0 ≤ weight a b q ∧ weight a b q ≤ F.weight) ∧
        ((Fintype.card Leaf : ℂ)⁻¹ • (∑ p : Leaf,
          protocolNativeTargetCutOutput front prior Vfy P lam C (tape p) cut (history p) decode
            (amplitudeDensity (G *ᵥ F.padded (fun j l => p j l.val) aux))) =
          ∑ a : D, ∑ b : Raw, (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q, (weight a b q : ℂ) •
            keptReadout a b root (amplitudeDensity (outer a b q *ᵥ clearRoot root)))) ∧
        (∑ a : D, ∑ b : Raw, ∑ q : Q, weight a b q *
          ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer a b q *ᵥ clearRoot root))) ≤
          F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G

/-- The actual linear target continuation of a positive original
Four input can average all independent selected leaf pads before later
stages. On accepted paired prefixes it needs only the equality of the
two literal later effects at equal kept keys. -/
theorem originalRosterTargetOutput_leafAverage_clean {S O : Type*}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π π₀ : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes₀ keys₀ : List Str}
    {front beforeCCZ prior Vfy : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    (P : Prover) (keys : Leaves jobs v d → List Str)
    (roster : ∀ p, FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes (keys p))
    (reference : FourRosterReplay v d bits base ambient sourceRounds gates reports π₀ jobs tapes₀ keys₀)
    (hKeys : ∀ p, (roster p).originalRosterLeafPads = p)
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Leaves jobs v d → Str) (history : Leaves jobs v d → Transcript)
    (disclosure : Str) (decode : Str → Option O)
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j))) (s : FourJobs jobs → ℂ)
    (hScale : ∀ j, s j ≠ 0)
    (hCSS : ∀ (p : Leaves jobs v d) (j : FourJobs jobs) (y : Fin 3 → Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] ((roster p).originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (hSelection : ∀ p (r : Fin (rounds jobs d)), ((roster p).leaves r).selected = (reference.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let endFour := start+N
    let endDecoration := beforeCCZ.rounds x
    let Leaf := Leaves jobs v d
    let next (p : Leaf) (tr : Transcript) := (Vfy.next (Vfy.view x (tape p) tr)).take (Vfy.msgBound x)
    let pub := reference.originalRosterPublicNext start
    (∀ p, (history p).length = cut) →
    (∀ p, (front.output (front.view x (tape p) (history p))).isSome = true) →
    (∀ p, next p (history p) = disclosure) →
    cut ≤ prior.rounds x → endFour ≤ Vfy.rounds x →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    endDecoration = start+protocolFourAndGadgetRounds lam C →
    beforeCCZ.msgBound x = Vfy.msgBound x →
    (∀ p tr, tr.length < endDecoration →
      Vfy.next (Vfy.view x (tape p) tr) = beforeCCZ.next (beforeCCZ.view x (tape p) tr)) →
    (∀ p tr, tr.take cut = history p →
      context (beforeCCZ.view x (tape p) tr) = contextWord v d bits base sourceRounds π jobs tapes (keys p)) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ beforeCCZ.msgBound x →
    (∀ p τ, (Vfy.output (Vfy.view x (tape p) τ)).isSome = true →
      (front.output (front.view x (tape p) (τ.take cut))).isSome = true) →
    (∀ p τ, (Vfy.output (Vfy.view x (tape p) τ)).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x (tape p) (τ.take endDecoration))).isSome = true) →
    (∀ p τ, (Vfy.output (Vfy.view x (tape p) τ)).isSome = true →
      (prior.output (prior.view x (tape p) (τ.take (prior.rounds x)))).isSome = true) →
    OriginalRosterTargetPassingReadout (v := v) (d := d) (jobs := jobs) P front beforeCCZ Vfy lam C
      tape history disclosure decode V pub →
    OriginalRosterTargetLeafAverageResult (S := S) (v := v) (d := d) (jobs := jobs) P front beforeCCZ prior Vfy lam C
      tape history disclosure decode V s pub := by
  intro x cut start N endFour endDecoration Leaf next pub hLength hFront hReveal hPrior hFour hTarget hDecoration hCap hNext hContext hBounds hSize
    hFrontPass hDecorationPass hPriorPass hPair
  unfold OriginalRosterTargetLeafAverageResult
  dsimp only
  intro G F aux fault hSupport hLow hUnit
  let width := originalRosterWidth jobs v
  let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
  let D := Path P cut 1
  let Raw := Path P start N
  let book := fourOriginalRosterKeyEquiv d width pattern
  let history₀ := history (fun _ _ => 0)
  let output (p : Leaf) (tr : Transcript) := (Vfy.output (Vfy.view x (tape p) tr)).bind decode
  let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
  let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
  let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
  let readout (a : D) (b : Raw) (p : Leaf) := nativeAcceptedOutput P (next p) (output p) endFour
    (Vfy.rounds x-endFour) (after a b p)
  let m k := 3*fourOriginalRosterWidth d width k
  let A₁ (a : D) := adaptivePathKraus P (fun _ => disclosure) cut 1 a history₀
  have hLen (a : D) (p : Leaf) : (actualPast a p).length = (past a).length := by
    simp only [actualPast,past,adaptiveResourceHistory_length,hLength,history₀]
  have hPub (u w : Transcript) (h : u.length = w.length) : pub u = pub w := by
    simp only [pub,originalRosterPublicNext,h]
  obtain ⟨hWeight,hFormula,hMass⟩ := originalRosterDisclosurePaths_leafAverage_cleanOutput
    pattern V s hScale P pub cut (beforeCCZ.msgBound x) history₀ disclosure hPub
    G F aux fault hSupport hLow hUnit actualPast readout hLen hPair
  refine ⟨hWeight,?_,hMass⟩
  refine (congrArg ((Fintype.card Leaf : ℂ)⁻¹ • ·) (Finset.sum_congr rfl (fun p _ => ?_))).trans (hFormula.trans ?_)
  · let ψ := G *ᵥ F.padded (fun j l => p j l.val) aux
    have hPoint := (roster p).originalRosterTargetOutput_eq_public reference hCB hState hRoute lam C (tape p)
      (history p) P decode ψ V (hCSS p) (hSelection p) hClock
        (hLength p) (hFront p) hPrior hFour hTarget hDecoration hCap (hNext p) (hContext p) hBounds hSize
        (hFrontPass p) (hDecorationPass p) (hPriorPass p)
    rw [hPoint]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hKraus : adaptivePathKraus P (next p) cut 1 a (history p) = A₁ a := by
      have hd := (adaptiveDisclosure_eq_of_message P (next p) (fun _ => disclosure) cut (history p) a (hReveal p)).2
      have he : adaptivePathKraus P (fun _ => disclosure) cut 1 a (history p) = A₁ a := by
        obtain ⟨raw,tail⟩ := a
        rfl
      exact hd.trans he
    have hTape : (roster p).originalRosterKeyTape = book p :=
      congrArg (fourOriginalRosterKeyEquiv d width pattern) (hKeys p)
    let packet := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (actualPast a p) b V
    change readout a b p (nativePacketPhysicalSuffix m packet.step packet.msg packet.raw packet.select packet.accept 0 N
      (fourOriginalRosterMeasuredEquiv width (roster p).originalRosterKeyTape.2)
      (amplitudeDensity (adaptivePathKraus P (next p) cut 1 a (history p) *ᵥ ψ))) = _
    rw [hTape,hKraus]
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    apply congrArg ((Fintype.card (∀ j, Key (width j)) : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl (fun root _ => Finset.sum_congr rfl (fun q _ => ?_))
    let packet (b : Raw) := originalRosterReadPath P pub start (beforeCCZ.msgBound x) (past a) b V
    let K := (fourOriginalRosterFramedHistory (packet b).step (packet b).msg (packet b).raw (packet b).select
      (A₁ a * G) F (fourOriginalRosterPauliRow q) N (fun _ => 0)).1
    let clear := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let w := originalRosterAcceptedPathWeight (beforeCCZ.msgBound x) (packet b) F q
    have hKept := originalRosterKeptReadout_measuredFiber book
      (fun b m => (packet b).passes 0 N (fourOriginalRosterMeasuredEquiv width m))
      (readout a) (hPair a) b root
    exact congrArg (fun read => (w : ℂ) • read (amplitudeDensity (K *ᵥ clear))) hKept

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
