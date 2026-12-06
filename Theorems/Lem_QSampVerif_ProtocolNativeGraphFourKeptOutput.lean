import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterLiteralAverage
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPadFamily
import Theorems.Lem_QSampVerif_ProtocolNativeRetainedFourReadout

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10600

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open FourOriginalClearFrontier RealCompilerLayout
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : FourJobs jobs, Fin (4^d) → Key (originalRosterWidth jobs v j)

/-- The actual later verifier effect at a surviving Four root key.
It starts on the original tape and complete passing Four transcript,
choosing one measured key that passes the fixed public raw path. -/
def originalGraphFourKeptOutput {O : Type*} [Fintype O] [DecidableEq O]
    {v d : ℕ} {jobs : List PreparationTreeKind}
    (P : Prover) (front beforeCCZ V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (tape : Leaves jobs v d → Str) (history : Leaves jobs v d → Transcript)
    (disclosure : Str) (decode : Str → Option O)
    (css : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (pub : Transcript → Str) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    Path P cut 1 → Path P start (Cuts jobs d) →
      (∀ j : FourJobs jobs, Key (originalRosterWidth jobs v j)) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) :=
  let x := commonInput lam C
  let cut := front.rounds x
  let start := cut+1
  let N := Cuts jobs d
  let width := originalRosterWidth jobs v
  let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
  let book := fourOriginalRosterKeyEquiv d width pattern
  let next (l : Leaves jobs v d) (tr : Transcript) := (V.next (V.view x (tape l) tr)).take (V.msgBound x)
  let answer (l : Leaves jobs v d) (tr : Transcript) := (V.output (V.view x (tape l) tr)).bind decode
  let actual (a : Path P cut 1) (l : Leaves jobs v d) := adaptiveResourceHistory P (next l) cut 1 a (history l)
  let read (a : Path P cut 1) (r : Path P start N) (l : Leaves jobs v d) :=
    nativeAcceptedOutput P (next l) (answer l) (start+N) (V.rounds x-(start+N))
      (adaptiveResourceHistory P pub start N r (actual a l))
  fun a r root =>
    let past := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (history (fun _ _ => 0))
    let path := originalRosterReadPath P pub start (beforeCCZ.msgBound x) past r css
    let pass := ∃ measured, path.passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
    @dite _ pass (Classical.propDecidable pass) (fun h => read a r (book.symm (root,h.choose))) (fun _ => 0)

/-- The retained-key effect either vanishes on an impossible public
Four path or replays the actual post-Four continuation at the
chosen passing measured key. -/
theorem originalGraphFourKeptOutput_literal
    {v d : ℕ} {jobs : List PreparationTreeKind}
    (P : Prover) (front beforeCCZ V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (tape : Leaves jobs v d → Str) (history : Leaves jobs v d → Transcript)
    (disclosure : Str)
    (css : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (pub : Transcript → Str) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let width := originalRosterWidth jobs v
    let pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let book := fourOriginalRosterKeyEquiv d width pattern
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    ∀ (a : Path P cut 1) (r : Path P start N) (root : ∀ j : FourJobs jobs, Key (width j)),
      let past := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (history (fun _ _ => 0))
      let path := originalRosterReadPath P pub start (beforeCCZ.msgBound x) past r css
      let pass := ∃ measured, path.passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
      let kept := originalGraphFourKeptOutput P front beforeCCZ V lam C tape history disclosure decode css pub a r root
      let full (l : Leaves jobs v d) :=
        let next (tr : Transcript) := (V.next (V.view x (tape l) tr)).take (V.msgBound x)
        adaptiveResourceHistory P pub start N r (adaptiveResourceHistory P next cut 1 a (history l))
      (∀ h : pass,
        let l := book.symm (root,h.choose)
        book l = (root,h.choose) ∧
        path.passes 0 N (fourOriginalRosterMeasuredEquiv width (book l).2) ∧
        kept = protocolNativeRetainedFourOutput V lam C P (start+N) (tape l) (full l)) ∧
      (¬ pass → kept = 0) := by
  intro x cut start N width pattern book decode a r root past path pass kept full
  have hKept : kept =
      @dite _ pass (Classical.propDecidable pass) (fun h =>
        let l := book.symm (root,h.choose)
        protocolNativeRetainedFourOutput V lam C P (start+N) (tape l) (full l)) (fun _ => 0) := rfl
  refine ⟨?_,fun h => hKept.trans (dif_neg h)⟩
  intro h l
  have hl : book l = (root,h.choose) := book.apply_symm_apply _
  refine ⟨hl,?_,hKept.trans (dif_pos h)⟩
  rw [hl]
  exact h.choose_spec

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

noncomputable section

private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Key (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)
private abbrev Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : FourJobs jobs, Fin (4^d) → Key (FourRosterReplay.originalRosterWidth jobs v j)

/-- Each selected graph pad fiber supplies the actual passing front
history and public Four program used by its retained-key effect. -/
def ProtocolNativeOriginalGraphFourLiteralHistories
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    let CCZ := {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz} → ZMod 2 × ZMod 2
    ((Rows v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
      (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)) →
    (CCZ → Leaves jobs v d → Str × Transcript) → (CCZ → Transcript → Str) → Prop :=
  fun observe w pub =>
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let jobs := protocolPreparationJobs lam C
    let boundary := (offset x).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let cut := front.rounds x
    let E := FourRosterReplay.originalRosterSelectedGraphPadSplit v d jobs
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    ∀ c l,
      let tape := (w c l).1
      let history := (w c l).2
      tape.drop boundary = reference.drop boundary ∧ history.length = cut ∧
      (front.output (front.view x tape history)).isSome = true ∧
      observe (E.symm (l,c)) = protocolNativeTargetCutOutput front prior V P lam C tape cut history decode ∧
      ∃ R : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes
        (protocolCCZRecordedKeys S V lam C boundary tape history p),
        R.originalRosterSelectedGraphPadTable = E.symm (l,c) ∧
        R.originalRosterPublicNext (cut+1) = pub c

end

end QSampVerif.HNTest.NativeMeasurement
