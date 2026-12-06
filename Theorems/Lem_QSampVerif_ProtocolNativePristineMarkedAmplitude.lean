import Theorems.Lem_QSampVerif_ProtocolNativePristineCenteredAmplitude

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 17000
set_option maxRecDepth 11100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

private abbrev SourceFamily (K : ℕ) := Σ marks : Finset (Fin K), ↥marks → SourceDefectFamily

private def castSourceFamily {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    SourceFamily K' :=
  h ▸ (⟨T,f⟩ : SourceFamily K)

private theorem sum_sourceFamily_cast {K K' : ℕ} (h : K = K') (j : ℕ)
    (value : SourceFamily K' → ℂ) :
    (∑ T ∈ (Finset.univ : Finset (Fin K')).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) * value ⟨T,f⟩) =
    ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
      (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) * value (castSourceFamily h T f) := by
  subst K'
  rfl

private noncomputable def sourceFamilyReadout {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → ℂ) (M : SourceFamily p.modes.length) : ℂ :=
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let w := (Fintype.card B : ℝ)⁻¹
  w • ∑ setup : B,
    nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor (256*(p.defect : ℝ))
      M.1 M.2 (fun _ _ _ _ _ _ _ _ _ => read)

private theorem sourceFamilyReadout_reindex {S : QFHEScheme} {K d : ℕ}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → ℂ)
    (hPublic : K = p.modes.length) (hDefect : p.defect = d) :
    protocolNativePristineLowAmplitude P p N hK reference anchor cipher read =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          sourceFamilyReadout P p N hK reference anchor cipher read (castSourceFamily hPublic T f) := by
  subst d
  unfold protocolNativePristineLowAmplitude
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Complex.real_smul]
  simpa only [sourceFamilyReadout,Complex.real_smul] using
    sum_sourceFamily_cast hPublic j (sourceFamilyReadout P p N hK reference anchor cipher read)

/-- One marked component of the original signed source tail, indexed by
the common public grid so its support can be fixed while averaging all
private preparation tapes. -/
noncomputable def protocolNativePristineTailMarkedAmplitude (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) : ℂ :=
  let x := commonInput lam C
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length base
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  letI : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let decode (s : Str) := nativeOutputWord width (some s)
  sourceFamilyReadout (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
    (fun log ρ => if ha : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := ha.choose
      ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o
      else 0) (castSourceFamily hK T f)

/-- The signed original tail uses exactly the public support sizes and
the original defect coefficients on every private preparation tape. -/
theorem protocolNativePristineTailAmplitude_marked
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    protocolNativePristineTailAmplitude S b front prior V suffix offset family lam C P reference width later weight =
      ∑ j ∈ Finset.range (8*μ), ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width later weight T f := by
  intro μ pu K
  let x := commonInput lam C
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length base
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let hK : K = p.modes.length := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let decode (s : Str) := nativeOutputWord width (some s)
  let read (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
    if ha : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := ha.choose
      ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o
    else 0
  have hD : p.defect = 8*μ := rfl
  unfold protocolNativePristineTailAmplitude protocolNativePristineTailMarkedAmplitude
  exact sourceFamilyReadout_reindex P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default) read hK hD


/-- The original ranked preparation coins are independent of the public
marked-family index, so each marked component can average all literal
keys, masks, exact choices and permutations within its own summand. -/
theorem protocolNativePristineRankAmplitude_marked
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (o : Qubits width) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision μ
    let slots := protocolPreparationCoinSlots lam C
    let Coins := Qubits (4*vertices) × Qubits vertices × PreparationExactCoins slots × PreparationPermutations slots
    let α := ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
      (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹
    let tape (u : Coins) := List.ofFn u.1++List.ofFn u.2.1++List.ofFn (encodePreparationCoins slots bits u.2.2.1 u.2.2.2)
    let weight (i : Qubits width) : ℝ := if i = o then 1 else 0
    protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width o =
      ∑ j ∈ Finset.range (8*μ), ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          ((α : ℂ) * ∑ u : Coins,
            protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width
              (tape u) weight T f) := by
  intro μ pu K vertices bits slots Coins α tape weight
  let tail (u : Coins) := protocolNativePristineTailAmplitude S b front prior V suffix offset family lam C P reference width
    (tape u) weight
  let part (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (u : Coins) :=
    protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width (tape u) weight T f
  let coeff (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : ℂ := (∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ)
  have hSum : protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width o =
      (α : ℂ) * ∑ u : Coins, tail u := by
    unfold protocolNativePristineRankAmplitude
    simp only [Coins,Fintype.sum_prod_type,Complex.real_smul]
    rfl
  rw [hSum]
  have hTail (u : Coins) : tail u = ∑ j ∈ Finset.range (8*μ),
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily, coeff T f * part T f u :=
    protocolNativePristineTailAmplitude_marked S b front prior V suffix offset family lam C P reference width (tape u) weight
  simp only [hTail]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Coins)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Coins)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Coins)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  change (α : ℂ) * (∑ u : Coins, coeff T f * part T f u) = coeff T f * ((α : ℂ) * ∑ u : Coins, part T f u)
  rw [← Finset.mul_sum,mul_left_comm]

end QSampVerif.HNTest.NativeMeasurement
