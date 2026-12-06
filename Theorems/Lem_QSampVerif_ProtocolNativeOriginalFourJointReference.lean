import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourCCZInputCut

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript
open FourRosterReplay
open scoped Classical Matrix ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Cols (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

/-- Inscribe the literal Four decoration on the same joint ciphertext
operator, transporting the concurrent outside reference by its exact
physical wire permutation on each admitted original reply. -/
theorem protocolNativeRetainedFourOutput_toOriginalCCZ_jointReference
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (columns : Cols v d (protocolPreparationJobs lam C))
    (Ω : Matrix (Qubits ambient) (Qubits ambient) ℂ) (hΩ : Ω.PosSemidef) :
    let x := commonInput lam C
    let start := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let stop := beforeCCZ.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let admit (tr : Transcript) := (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome
    let E := R.originalRosterAfterFourCCZDecoration
    let prepared := R.originalRosterAfterFourCCZDecoratedCipher columns
    let record (a : Path P start count) := adaptiveResourceHistory P next start count a past
    let outer (a : Path P start count) := (adaptivePathKraus P next start count a past * G).submatrix id E
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    past.length = start →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (protocolNativeRetainedFourOutput V lam C P start tape past
      (amplitudeDensity (G *ᵥ R.originalRosterAfterFourCCZCipher columns)) =
      ∑ a : Path P start count, if admit (record a) then
        protocolNativeRetainedFourOutput V lam C P stop tape (record a) (amplitudeDensity (outer a *ᵥ prepared))
      else 0) ∧
    (∑ a : Path P start count, if admit (record a) then refMass (Ω.submatrix E E) (outer a) else 0) ≤ refMass Ω G := by
  intro x start count stop next admit E prepared record outer hPrior hTarget hPast hFrontPass hPriorPass
  let A (a : Path P start count) := adaptivePathKraus P next start count a past
  have hInitial := (protocolNativeRetainedFourOutput_toOriginalCCZ hCCZ hFour lam C P tape past
    R G columns hPrior hTarget hPast hFrontPass hPriorPass).1
  refine ⟨hInitial,?_⟩
  have hReindex (a : Path P start count) :
      refMass (Ω.submatrix E E) (outer a) = refMass Ω (A a * G) := by
    exact (refMass_reindex_columns (A a * G) (Ω.submatrix E E) E).trans
      (congrArg (fun X => refMass X (A a * G)) (by
        ext i j
        simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]))
  calc
    _ ≤ ∑ a : Path P start count, refMass Ω (A a * G) := by
      refine Finset.sum_le_sum fun a _ => ?_
      split
      · exact (hReindex a).le
      · exact (RCLike.nonneg_iff.mp ((hΩ.mul_mul_conjTranspose_same (A a * G)).trace_nonneg)).1
    _ = _ := refMass_complete_outer Ω G A (adaptivePathKraus_gram P next start count past)

end QSampVerif.HNTest.NativeMeasurement
