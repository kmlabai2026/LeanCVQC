import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedProfileRead
import Theorems.Lem_QSampVerif_ProtocolNativePristineCenteredAmplitude

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 14800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RealCompilerLayout
open NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

attribute [local irreducible] protocolNativePristineRankedMarkedSector protocolPreparationPublicSetup
  protocolPreparationGeometry protocolCoinPrecision protocolScale protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- One original profile contribution to the ranked marked sector,
with its own actual source configuration and the unchanged full roster
denominator at every admitted original raw source cell. -/
def protocolNativePristineRankedProfileReadout (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (i : Fin T.card → Bool) :
    Qubits width → ℂ :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let suffixCap := (suffix x).length
    let source := family lam C
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T
    let plans (i : Fin T.card → Bool) := protocolRosterPlansFromTape lam C boundary (tape i)
    let p (i : Fin T.card → Bool) := protocolPreparationFrontSetup source b lam C suffixCap (plans i)
    let valid (i : Fin T.card → Bool) := protocolPreparationFrontSetup_valid source b lam C suffixCap (plans i)
    let fit (i : Fin T.card → Bool) :=
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plans i)
        (protocolRosterPlansFromTape_geometry lam C boundary (tape i))).1
    let hK (i : Fin T.card → Bool) : K lam C = (p i).side*(p i).side := congrArg (fun n : ℕ => n*n) (fit i)
    let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := fun i => ⟨(valid i).2.2.2.1.ne'⟩
    let hSize (i : Fin T.card → Bool) : M lam C ≤ (p i).side*(p i).side := hK i ▸ protocolPreparationPublic_fits lam C
    let N (i : Fin T.card → Bool) := rspAttemptCount (p i).calibration (K lam C) (p i).defect
    let read (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    nativeSourcePristineGraphRawFold P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i)
      (fun _ => default) reference (cutoff lam C : ℝ) T f (read i)

/-- The original marked-sector mean equals the sum of the named
original profile contributions. -/
theorem protocolNativePristineRankedMarkedSector_profileReadout
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) :
    (Fintype.card (Roster lam C) : ℂ)⁻¹ •
      (∑ u : Roster lam C, protocolNativePristineRankedMarkedSector S b front prior V suffix offset family
        lam C P reference width u T f majority q word neg) =
    ∑ i : Fin T.card → Bool, protocolNativePristineRankedProfileReadout S b front prior V suffix offset family
      lam C P reference width T f majority q word neg i :=
  protocolNativePristineRankedMarkedSector_profileReads hFront lam C P reference width T f majority q word neg

/-- The physical estimate for the two original sign sectors after
combining the marked profiles, before summing the original source
defect families, majority choices and Pauli words. -/
def ProtocolNativePristineRankedLocalProfileEstimate (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  ∃ weight : Bool → ℝ, (∑ s : Bool, weight s) ≤ (68 : ℝ)^T.card ∧
    ∀ neg, acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (∑ i : Fin T.card → Bool, protocolNativePristineRankedProfileReadout S b front prior V suffix offset family
        lam C P reference width T f majority q word neg i)) ≤ error * weight neg

/-- Each physical local profile estimate supplies the weights for the
same original ranked marked sectors and their exact signed amplitude. -/
theorem protocolNativePristineRankAmplitude_centered_of_localProfileEstimates
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (target : Qubits width → ℝ) (J M' distance : ℕ) (h : ℝ) :
    let x := commonInput lam C
    let d := 8*protocolScale lam C.encode.length
    let error := 4*(16 : ℝ)^d*nativeFactorizableError J M' distance h
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (∀ (T : Finset (Fin (K lam C))), T.card < d → ∀ f majority q word,
      ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family
        lam C P reference width T f majority q word target error) →
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Z o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(cutoff lam C+1)*∑ j ∈ Finset.range d, ((K lam C).choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M' distance h := by
  intro x d error hTime hClock hPrior hLocal Z
  let weight (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
      (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) : Bool → ℝ :=
    if hT : T.card < d then (hLocal T hT f majority q word).choose else 0
  have hWeight (T : Finset (Fin (K lam C))) (hT : T.card < d) (f : ↥T → SourceDefectFamily)
      (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) :
      (∑ sign : Bool, weight T f majority q word sign) ≤ (100 : ℝ)^T.card := by
    simp only [weight,dif_pos hT]
    exact ((hLocal T hT f majority q word).choose_spec.1).trans
      (pow_le_pow_left₀ (by norm_num : 0 ≤ (68 : ℝ)) (by norm_num : (68 : ℝ) ≤ 100) _)
  have hSector (T : Finset (Fin (K lam C))) (hT : T.card < d) (f : ↥T → SourceDefectFamily)
      (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) :
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) ((Fintype.card (Roster lam C) : ℂ)⁻¹ •
        ∑ u : Roster lam C, protocolNativePristineRankedMarkedSector S b front prior V suffix offset family
          lam C P reference width u T f majority q word neg)) ≤ error * weight T f majority q word neg := by
    rw [protocolNativePristineRankedMarkedSector_profileReadout hFront lam C P reference width T f majority q word neg]
    simp only [weight,dif_pos hT]
    exact (hLocal T hT f majority q word).choose_spec.2 neg
  exact protocolNativePristineRankAmplitude_centered_of_rankedMarkedSectors hFront hSuffix hCap hAcceptFront hNext
    lam C P reference width target J M' distance h hTime hClock hPrior weight hWeight hSector

/-- The original compiled target readout is centered once the local
graph and forest estimates hold on its literal marked profile readers. -/
theorem protocolNativePristineCenteredAt_of_localProfileEstimates
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let d := 8*μ
    let compiled := compiledTargetCircuit lam C
    let err := 4*(16 : ℝ)^d*nativeFactorizableError (protocolPreparationJobs lam C).length
      (protocolNativeCheckedBitCap lam C) (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (∀ (T : Finset (Fin (K lam C))), T.card < d → ∀ f majority q word,
      ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family
        lam C P reference compiled.outW.length T f majority q word compiled.outputDist err) →
    ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference := by
  intro x μ d compiled err hTime hClock hPrior hLocal
  have hAmplitude := protocolNativePristineRankAmplitude_centered_of_localProfileEstimates hFront hSuffix hCap
    hAcceptFront hNext lam C P reference compiled.outW.length compiled.outputDist (protocolPreparationJobs lam C).length
    (protocolNativeCheckedBitCap lam C) (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) hTime hClock hPrior hLocal
  exact protocolNativePristineCenteredAt_of_rankAmplitude_re hFront hSuffix hDecoded lam C P reference hTime hClock
    (hAcceptFront lam C) hPrior hAmplitude

end

end QSampVerif.HNTest.NativeMeasurement
