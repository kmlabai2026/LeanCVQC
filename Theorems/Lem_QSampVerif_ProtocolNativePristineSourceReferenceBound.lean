import Theorems.Lem_QSampVerif_ProtocolNativePristineMixedReferenceMass
import Theorems.Lem_QSampVerif_NativeSourceCanonicalLowPayoffBounds
import Theorems.Lem_QSampVerif_NativeSourceOriginalTagRounding

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 14100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

/-- The positive reference used by the original marked graph arms
has unit budget on each actual source setup. The endpoint depends
only on the physical source score and requires no terminal test. -/
theorem protocolNativePristineMixedReferenceMass_range
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let d := p.defect
    let N := rspAttemptCount p.calibration K d
    let cap := V.msgBound x
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (hK : K = p.side*p.side) (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits)
      (reference : Question 9) (anchor : Fin N → Fin 9) (baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth)
      (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d →
    (∀ (θ : Fin N → RSPAttemptSetupCoins p.bits) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth),
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ (sourceStoppedCanonicalTape T f)
        (fun _ => a)).message S reference p.calibration d p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ cap) →
    (∀ test : Qubits (p.bits+120), (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ cap) →
    ∀ right, nativeSourceCanonicalPristineMixedReferenceMass P p N hK setupCoins (fun i => (baseline i).1)
      reference anchor T f right ∈ Set.Icc 0 1 := by
  intro x K d N cap inst advice packetSize data gates reports hPackets hReport hNine hStop hRounds hK setupCoins
    reference anchor baseline T f hT hFit hTrial right
  let _ : NeZero p.side := inst
  let decode : Str → Option Unit := fun _ => none
  let weight : Unit → ℝ := fun _ => 0
  let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
  let effect := protocolGroupedSourceEffect S p V x P decode weight later
  let cipher (i : Fin N) := (baseline i).1
  have hZero (log : RSPAttemptLog) : effect log = 0 := by
    unfold effect protocolGroupedSourceEffect
    dsimp only
    split
    · simp only [nativeAcceptedWeightedEffect,weight,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
    · rfl
  have hEffect (log : RSPAttemptLog) : (effect log).PosSemidef ∧ (1-effect log).PosSemidef := by
    rw [hZero,sub_zero]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.one⟩
  have hTerm := protocolNativePristineLowMarkedTerm hFront hProj hSuffix hPrior hCap hNext P decode weight
    (fun _ => ⟨le_rfl,zero_le_one⟩) lam C base p hP advice packetSize data gates reports hPackets hReport hNine
    hStop hRounds hK setupCoins cipher reference anchor 0 T f hT
  let A := Fin N → Fin 8 → Axis
  let law (a : A) := ∏ i, sourceDiagnosticExactLaw (a i)
  let value (a : A) := nativeSourceCanonicalLowPayoffs S reference P p.calibration d p.security p.depth p.modes p.evalCode anchor
      (nativeSourceSetupFromTagAxes p.bits N setupCoins a) cipher T f effect
  have hEndpoint : (∑ a : A, law a * (value a).2 right) =
      nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f right :=
    hTerm.2.2.2 right
  rw [nativeSourceCanonicalPristineMixedReferenceMass_eq,← hEndpoint]
  refine ⟨hTerm.2.1 right,?_⟩
  calc
    _ ≤ ∑ a : A, law a := by
      refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_right ?_ ?_
      · unfold law
        exact Finset.prod_nonneg fun i _ => by unfold sourceDiagnosticExactLaw; positivity
      · exact ((nativeSourceCanonicalLowPayoffs_range S reference P p.calibration d p.security p.depth p.modes p.evalCode cap
          anchor (nativeSourceSetupFromTagAxes p.bits N setupCoins a) baseline T f hT effect hEffect
          (fun h _ => hZero h) (hFit (nativeSourceSetupFromTagAxes p.bits N setupCoins a)) hTrial).2.1 right).2
    _ = 1 := (nativeSourceTagProduct_probabilities N p.bits).1

end QSampVerif.HNTest.NativeMeasurement
