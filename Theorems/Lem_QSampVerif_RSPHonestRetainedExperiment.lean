import Theorems.Lem_QSampVerif_RSPTagPreparationTest
import Theorems.Lem_QSampVerif_RSPHonestTagSlices

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open BoundedStackExecution Turing HonestSourceEval
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def sourceReferenceSplit {n : ℕ} (ref : Fin 11 ↪ Fin n) :
    Qubits n ≃ Qubits 9 × (Qubits 2 × (Outside ref → Bool)) :=
  (wireSubsetBasisEquiv ref).trans ((sourceAuxSplit.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The nine useful source coordinates in the full eleven-wire reference. -/
def nineReference {n : ℕ} (ref : Fin 11 ↪ Fin n) : Fin 9 ↪ Fin n :=
  (Fin.castLEEmb (by decide : 9 ≤ 11)).trans ref

private theorem sourceReferenceSplit_first {n : ℕ} (ref : Fin 11 ↪ Fin n) (x : Qubits n) :
    (sourceReferenceSplit ref x).1 = x ∘ nineReference ref := rfl

private theorem sourceReferenceSplit_keep {n : ℕ} (ref : Fin 11 ↪ Fin n) (x : Qubits n) (u : Qubits 9) :
    (sourceReferenceSplit ref (Steane.replaceBits (nineReference ref) x u)).2 = (sourceReferenceSplit ref x).2 := by
  let e := nineReference ref
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · change Steane.replaceBits e x u (ref (Fin.natAdd 9 i)) = x (ref (Fin.natAdd 9 i))
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val (ref.injective hj)
    have hBound := j.isLt
    change j.val = 9 + i.val at h
    omega
  · change Steane.replaceBits e x u j.val = x j.val
    apply Steane.replaceBits_outside
    rintro ⟨i, h⟩
    exact j.2 ⟨Fin.castLE (by decide) i, h⟩

/-- Reindex the discarded physical coordinates into the two auxiliary source
qubits and the remaining register. The live nine-bit basis assignment stays fixed. -/
def sourceReferenceSpectators {n : ℕ} (ref : Fin 11 ↪ Fin n) :
    (Outside (nineReference ref) → Bool) ≃ Qubits 2 × (Outside ref → Bool) :=
  wireSubsetSpectatorEquiv (nineReference ref) (sourceReferenceSplit ref) (sourceReferenceSplit_first ref)

theorem sourceReferenceSpectators_slice {n : ℕ} (ref : Fin 11 ↪ Fin n) (u : Qubits 9)
    (s : Outside (nineReference ref) → Bool) :
    let p := sourceReferenceSpectators ref s
    (wireSubsetBasisEquiv (nineReference ref)).symm (u, s) =
      (wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, p.1), p.2) :=
  wireSubsetSpectatorEquiv_slice (nineReference ref) (sourceReferenceSplit ref)
    (sourceReferenceSplit_first ref) (sourceReferenceSplit_keep ref) u s

variable {r : ℕ} [NeZero r]

/-- Fully expanded retained experiment: the branch records contain the
actual key and encryption tapes, first replies and discarded basis slices. -/
def rspRetainedPreparationExperimentWith {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) : ℝ :=
  let response (i : Fin (r * r)) (b : PreparationBranchAtLength S κ L first ref (Question.frameWidth 9)) :=
    let x := prepCode (axes i)
    let key := S.gen κ L (List.ofFn b.1)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b.2.1)]
    (decodeFirstReply S key.1 sourceCircuit.code packet (List.ofFn b.2.2.1),
      project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n))))
  let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  weight ^ (r * r) * ∑ b : Fin (r * r) → PreparationBranchAtLength S κ L first ref (Question.frameWidth 9),
    let log := rspTagLabelLog r axes (fun i => (response i (b i)).1)
    let ψ (u : Qubits (r * r * 9)) := ∏ v : RSPTagVertex r,
      let i := rspTagVertexOrder r v
      let s := (b i).2.2.2
      (response i (b i)).2 ((wireSubsetBasisEquiv ref).symm
        (sourceAuxSplit.symm (fun j => u (rspTagReferenceOrder r (v, j)), s.1), s.2))
    (quad (effect log) ψ).re

theorem rspRetainedPreparationExperimentWith_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) :
    rspRetainedPreparationExperimentWith S κ L first ref axes effect =
      (Ensemble.sequence (r * r) (fun i => framedPreparationEnsemble S κ L first ref (axes i))).evaluate
        (rspRetainedTest effect axes) := by
  rw [rspRetainedTest_evaluate]
  unfold rspRetainedPreparationExperimentWith
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let weight := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  let amp : ℂ := (Real.sqrt weight : ℂ)
  have hData (i : Fin (r * r)) := @sourcePreparationEnsemble_reindex_data n (Question.frameWidth 9)
    S κ L first ref (prepCode (axes i)) (prepCode_length (axes i)) (b i)
  have hLabel (i : Fin (r * r)) := congrArg Prod.fst (hData i)
  have hVec (i : Fin (r * r)) := congrArg Prod.snd (hData i)
  dsimp only at hLabel hVec
  simp only [framedPreparationEnsemble, hLabel, hVec, sourcePreparationBranchData_amp, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const]
  have hCard : Fintype.card (RSPTagVertex r) = r * r := by
    rw [Fintype.card_congr (rspTagVertexOrder r), Fintype.card_fin]
  rw [Finset.card_univ, hCard]
  have hSingleAmp : star amp * amp = (weight : ℂ) := by
    change star (Real.sqrt weight : ℂ) * (Real.sqrt weight : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold weight; positivity)]
  have hAmp : (star (amp ^ (r * r)) * amp ^ (r * r)) = (weight ^ (r * r) : ℝ) := by
    rw [star_pow, ← mul_pow, hSingleAmp, Complex.ofReal_pow]
  rw [show (Real.sqrt (((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹) : ℂ) =
      amp from rfl]
  rw [show (fun u : Qubits (r * r * 9) => amp ^ (r * r) * _) = amp ^ (r * r) • (fun u => _) from rfl]
  rw [quad_smul, hAmp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

def rspRetainedPreparationExperiment {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis) : ℝ :=
  rspRetainedPreparationExperimentWith S κ L first ref axes (rspRetainedTagEffect r)

theorem rspRetainedPreparationExperiment_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (axes : Fin (r * r) → Fin 9 → Axis) :
    rspRetainedPreparationExperiment S κ L first ref axes =
      (Ensemble.sequence (r * r) (fun i => framedPreparationEnsemble S κ L first ref (axes i))).evaluate
        (rspTagPreparationTest axes) :=
  rspRetainedPreparationExperimentWith_eq S κ L first ref axes (rspRetainedTagEffect r)

/-- QFHE correctness controls any bounded continuation on the retained
labels and reference banks, with one loss per selected attempt. -/
theorem rspRetainedPreparationExperimentWith_lower {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (axes : Fin (r * r) → Fin 9 → Axis)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let ideal := (Ensemble.sequence (r * r) (fun i => idealPreparationEnsemble (axes i))).evaluate
      (rspRetainedTest effect axes)
    ideal - (r * r : ℕ) * ε ≤ rspRetainedPreparationExperimentWith S κ L
      (attachedFirst A d questionCap) (attachedReference A d questionCap) axes effect := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  let first := attachedFirst A d questionCap
  change _ ≤ rspRetainedPreparationExperimentWith S κ L first ref axes effect
  rw [rspRetainedPreparationExperimentWith_eq S κ L first ref axes effect]
  exact sourcePreparationSequence_correct M κ L packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize (r * r) axes (rspRetainedTest effect axes) (rspRetainedTest_bounded effect hEffect axes)

/-- With fresh independent cryptographic coins at the kept vertices, the
actual preparation branch experiment passes the checked Bell predicate. -/
theorem rspRetainedPreparationExperiment_lower {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (axes : Fin (r * r) → Fin 9 → Axis) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    1 - (r * r : ℕ) * ε ≤ rspRetainedPreparationExperiment S κ L
      (attachedFirst A d questionCap) (attachedReference A d questionCap) axes := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  let first := attachedFirst A d questionCap
  change _ ≤ rspRetainedPreparationExperiment S κ L first ref axes
  rw [rspRetainedPreparationExperiment_eq S κ L first ref axes]
  exact rspTagPreparationTest_real M κ L packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize axes

end

end QSampVerif.HNTest.NativeMeasurement
