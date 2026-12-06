import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourUniform
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowLeaves

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation
open TrapCode TriorthogonalCCZ FourRosterReplay RealCompilerLayout
open scoped Classical Matrix

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Letter := ZMod 2 × ZMod 2
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) := {a : Rows v d jobs // ¬ jobs[a.1.1] ≠ .ccz}
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ
private abbrev Pauli (plans : List MBQCCopyPlan) :=
  ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j)

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPrivatePermutation protocolPreparationRunTapes

/-- Apply the actual original Four pad average to a low graph product.
The witnessed exceptional leaves are counted by the same graph Pauli
record that appears in the ranked trap estimate. -/
theorem protocolNativeOriginalGraph_fourUniform_onLow
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {base ambient sourceRounds gates reports bits K : ℕ} {keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := Jobs lam C
    let π := protocolPrivatePermutation lam C (offset x).length reference
    let tapes := protocolPreparationRunTapes lam C (offset x).length reference
    let plans := preparationRosterPlans v d bits π jobs tapes
    let Ref' := (CCZRows v d jobs → Bool) × Ref
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref')
      suffix offset physicalBase family lam C P reference →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (observe : (Rows v d jobs → Letter) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference observe →
    ∀ (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
      (marks : Finset (Fin K)) (pauli : Pauli plans) (hMarks : marks.card ≤ 2*(8*μ)),
    (∀ j, R.originalRosterGraphHighEvent j marks pauli (μ^3) = false) →
    ∀ (columns : Columns v d jobs) (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ)
      (G : Matrix (Qubits P.n) ((Rows v d jobs → Bool) × Ref) ℂ),
    (∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks pauli →
      ∃ c : ℂ, columns a.1 a.2 = c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) →
    OriginalGraphFourUniformResult (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) lam C P reference observe columns (R.originalRosterGraphFourFault marks pauli) η aux G := by
  intro x μ v d jobs π tapes plans Ref' hFour hPrior hTarget observe hRep R marks pauli hMarks hLow columns η aux G hClean
  let fault := R.originalRosterGraphFourFault marks pauli
  have hPlain := R.originalRosterGraphFourFault_clean marks pauli columns hClean
  have hCount (i : Fin (fourPreparationJobIndices jobs).length) :
      ((Finset.univ : Finset (Fin (4^d))).filter (fun l => fault i l = true)).card < 2^d :=
    R.originalRosterGraphFourFault_below_of_low (rfl : d = Nat.clog 2 (μ^3+2*(8*μ)+1)) marks hMarks pauli i
      (hLow (originalRosterJobIndex jobs i))
  have hUniform := protocolNativeOriginalGraph_fourUniform (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
    (prior := prior) (V := V) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
    (family := family) (Ref := Ref) lam C P reference
  exact hUniform hFour hPrior hTarget observe hRep columns fault hPlain hCount η aux G

end

end QSampVerif.HNTest.NativeMeasurement
