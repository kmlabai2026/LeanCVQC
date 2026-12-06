import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZPreparedForest
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourDecorationCut
import Theorems.Lem_QSampVerif_NativeMBQCReferenceInterleave

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript
open FourRosterReplay
open scoped Classical Matrix ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

private theorem amplitudeDensity_after_matrix {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (x : A → ℂ) :
    amplitudeDensity (K *ᵥ x) = K * amplitudeDensity x * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit,Matrix.vecMulVec_eq Unit,← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol,Matrix.replicateCol_mulVec,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A clean Four branch reaches the original CCZ clock with the actual
prepared Four auxiliaries and its unopened CCZ inputs on their original
physical wires. Each literal decoration reply changes only its preceding
outer operator, and the sum of the admitted reference masses is bounded
by the same incoming joint live reference. -/
theorem protocolNativeRetainedFourOutput_toOriginalCCZ
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (columns : Columns v d (protocolPreparationJobs lam C)) :
    let x := commonInput lam C
    let start := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let stop := beforeCCZ.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let admit (tr : Transcript) := (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome
    let L := R.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d (protocolPreparationJobs lam C)) * Lᴴ
    let state := R.originalRosterAfterFourCCZCipher columns
    let prepared := R.originalRosterAfterFourCCZDecoratedCipher columns
    let record (a : Path P start count) := adaptiveResourceHistory P next start count a past
    let outer (a : Path P start count) :=
      (adaptivePathKraus P next start count a past * G).submatrix id R.originalRosterAfterFourCCZDecoration
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    past.length = start →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (protocolNativeRetainedFourOutput V lam C P start tape past (amplitudeDensity (G *ᵥ state)) =
      ∑ a : Path P start count,
        if admit (record a) then
          protocolNativeRetainedFourOutput V lam C P stop tape (record a) (amplitudeDensity (outer a *ᵥ prepared))
        else 0) ∧
    (∑ a : Path P start count, if admit (record a) then refMass Ω (outer a) else 0) ≤ refMass Ω G := by
  intro x start count stop next admit L Ω state prepared record outer hPrior hTarget hPast hFrontPass hPriorPass
  let A (a : Path P start count) := adaptivePathKraus P next start count a past
  have hCut := (protocolNativeRetainedFourOutput_decorationCut hCCZ hFour lam C P tape past
    hPrior hTarget hPast hFrontPass hPriorPass).1 (amplitudeDensity (G *ᵥ state))
  refine ⟨hCut.trans ?_,?_⟩
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hRow : A a * amplitudeDensity (G *ᵥ state) * (A a)ᴴ = amplitudeDensity (outer a *ᵥ prepared) := by
      rw [← amplitudeDensity_after_matrix,Matrix.mulVec_mulVec]
      exact congrArg amplitudeDensity (R.originalRosterAfterFourCCZDecoratedOuter_mulVec columns (A a * G)).symm
    change (if admit (record a) then
      protocolNativeRetainedFourOutput V lam C P stop tape (record a) (A a * amplitudeDensity (G *ᵥ state) * (A a)ᴴ)
      else 0) = _
    rw [hRow]
  · have hUniform := nativePacketUniformReference_posSemidef (OriginalRosterAfterFourCCZWords v d (protocolPreparationJobs lam C))
    have hPSD : Ω.PosSemidef := hUniform.mul_mul_conjTranspose_same L
    calc
      _ ≤ ∑ a : Path P start count, refMass Ω (A a * G) := by
        refine Finset.sum_le_sum fun a _ => ?_
        split
        · exact (R.originalRosterAfterFourCCZDecoration_refMass (A a * G)).le
        · exact (RCLike.nonneg_iff.mp ((hPSD.mul_mul_conjTranspose_same (A a * G)).trace_nonneg)).1
      _ = _ := refMass_complete_outer Ω G A (adaptivePathKraus_gram P next start count past)

end QSampVerif.HNTest.NativeMeasurement
