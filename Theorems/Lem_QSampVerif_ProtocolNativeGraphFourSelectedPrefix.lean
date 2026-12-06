import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourKeptOutput

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 11800
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open FourRosterReplay Distillation TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys protocolNativeTargetCutOutput

private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Key (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)
private abbrev Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : FourJobs jobs, Fin (4^d) → Key (FourRosterReplay.originalRosterWidth jobs v j)

/-- Every authenticated selected pad word gives the literal passing
front transcript and the original Four roster with that pad word. -/
def ProtocolNativeGraphFourSelectedPrefixes
    (S : QFHEScheme) (b : ℕ) (front V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (reference : Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    let CCZ := {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz} → ZMod 2 × ZMod 2
    (CCZ → Leaves jobs v d → Str × Transcript) → (CCZ → Transcript → Str) → Prop :=
  fun w pub =>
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
    ∀ c l,
      let tape := (w c l).1
      let history := (w c l).2
      tape.drop boundary = reference.drop boundary ∧ history.length = cut ∧
      (front.output (front.view x tape history)).isSome = true ∧
      ∃ R : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes
        (protocolCCZRecordedKeys S V lam C boundary tape history p),
        R.originalRosterSelectedGraphPadTable = E.symm (l,c) ∧
        R.originalRosterPublicNext (cut+1) = pub c

/-- Project the authenticated transcript and Four roster from its
full selected graph observer witness. -/
theorem protocolNativeGraphFourSelectedPrefixes
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    let CCZ := {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz} → ZMod 2 × ZMod 2
    ∀ (observe : (Rows v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
          (Qubits (compiledTargetCircuit lam C).outW.length → ℂ))
      (w : CCZ → Leaves jobs v d → Str × Transcript) (pub : CCZ → Transcript → Str),
    ProtocolNativeOriginalGraphFourLiteralHistories S b front prior V Pprep suffix offset physicalBase family
      lam C P reference observe w pub →
    ProtocolNativeGraphFourSelectedPrefixes S b front V Pprep suffix offset physicalBase family lam C reference w pub := by
  intro μ v d jobs CCZ observe w pub h
  unfold ProtocolNativeGraphFourSelectedPrefixes
  intro x m a k bits jobs' boundary p sourceRounds π tapes cut E c l tape history
  have hi := h c l
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.2⟩

end

end QSampVerif.HNTest.NativeMeasurement
