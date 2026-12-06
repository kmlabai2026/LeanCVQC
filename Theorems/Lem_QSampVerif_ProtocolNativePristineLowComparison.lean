import Theorems.Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm
import Theorems.Lem_QSampVerif_NativeSourceCanonicalLowPayoffBounds
import Theorems.Lem_QSampVerif_NativeSourceExactLowEndpointMoment

set_option autoImplicit false
set_option maxRecDepth 13800
set_option maxHeartbeats 5800000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The exact accepted small-minority part on one original non-source
tape. Each canonical marked family has its signed source coefficient. -/
noncomputable def protocolNativePristineLowValue {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ :=
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let t := 256*(p.defect : ℝ)
  let w := (Fintype.card B : ℝ)⁻¹
  ∑ j ∈ Finset.range p.defect, ∑ T ∈ (Finset.univ : Finset (Fin p.modes.length)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) *
      (w*∑ b : B, (nativeSourceCanonicalPristineLowParts P p N hK b cipher reference anchor t T f effect).2)

/-- Keep each signed source trace complex across the full marked expansion. -/
noncomputable def protocolNativePristineLowAmplitude {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → ℂ) : ℂ :=
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let t := 256*(p.defect : ℝ)
  let w := (Fintype.card B : ℝ)⁻¹
  ∑ j ∈ Finset.range p.defect, ∑ T ∈ (Finset.univ : Finset (Fin p.modes.length)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) •
      (w • ∑ b : B, nativeSourceCanonicalPristineLowReadout P p N hK b cipher reference anchor t T f
        (fun _ _ _ _ _ _ _ _ _ => read))

theorem protocolNativePristineLowValue_re {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    protocolNativePristineLowValue P p N hK reference anchor cipher effect =
      (protocolNativePristineLowAmplitude P p N hK reference anchor cipher (fun log ρ => (effect log * ρ).trace)).re := by
  simp only [protocolNativePristineLowValue, protocolNativePristineLowAmplitude, Complex.re_sum, Complex.smul_re, smul_eq_mul,
    nativeSourceCanonicalPristineLowParts_re]

/-- The signed canonical consistent-orientation output is common to
all weighted tests of the original verifier's accepted words. -/
theorem protocolNativePristineLowValue_weighted {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    {O : Type*} [Fintype O] [DecidableEq O] (V : ClassicalVerifier) (x later : Str)
    (decode : Str → Option O) (weight : O → ℝ) :
    let E (w : O → ℝ) := protocolGroupedSourceEffect S p V x P decode w later
    let read (w : O → ℝ) := protocolNativePristineLowValue P p N hK reference anchor cipher (E w)
    read weight = ∑ o : O, weight o * read (fun i => if i = o then 1 else 0) := by
  intro E read
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let K := p.modes.length
  let d := p.defect
  let t := 256*(d : ℝ)
  let w := (Fintype.card B : ℝ)⁻¹
  let coeff (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := ∏ i : ↥T, sourceDefectCoefficient (f i)
  let indicator (o i : O) : ℝ := if i = o then 1 else 0
  let eval : (O → ℝ) →ₗ[ℝ] ℝ := ∑ o : O, weight o • LinearMap.proj o
  have he (g : O → ℝ) : eval g = ∑ o : O, weight o * g o := by
    simp only [eval,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  let term (b : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (w : O → ℝ) :=
    (nativeSourceCanonicalPristineLowParts P p N hK b cipher reference anchor t T f (E w)).2
  have hTerm (b : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
      term b T f weight = eval (fun o => term b T f (indicator o)) := by
    rw [he]
    exact protocolNativeCanonicalPristineLowParts_weighted P p N hK b cipher reference anchor t T f V x later decode weight
  change read weight = ∑ o : O, weight o * read (indicator o)
  rw [← he]
  have hRead : (fun o => read (indicator o)) = ∑ j ∈ Finset.range d,
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        coeff T f • (w • ∑ b : B, fun o => term b T f (indicator o)) := by
    funext o
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hRead]
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
    coeff T f * (w*∑ b : B, term b T f weight)) = _
  simp only [hTerm]

/-- The original rounded low-source average is close to its physical
consistent-orientation output. The discarded Bell term uses the
calibrated original moment after the exact axis replacement. -/
theorem protocolNativePristineLowComparison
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
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let d := p.defect
    let N := rspAttemptCount p.calibration K d
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (hK : K = p.side*p.side), 0 < d → d ≤ K →
    ∀ (reference : Question 9) (anchor : Fin N → Fin 9) (baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth),
    let Setup := Fin N → RSPAttemptSetupCoins p.bits
    (∀ (θ : Setup) (tape : RSPMarkedTape K) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth),
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ tape (fun _ => a)).message S reference
        p.calibration d p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ cap) →
    (∀ test : Qubits (p.bits+120), (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ cap) →
    ∀ (error roundingPos roundingSigned : ℝ), 0 ≤ error → 0 ≤ roundingPos →
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let pay (c : SourceCounters N K d) := if rspMarkedAccepted p.calibration K d c.keeps.val c.tests.val c.wins.val c.aborted
      then Real.exp (s*c.failures.val) else 0
    (∀ right : Bool, sourceHistoryExactDiagnosticAverage (original := N*rspAttemptCoinWidth S p.security p.depth p.bits) d
      (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration d p.security p.depth
        p.modes p.evalCode cap anchor pay) ≤ Real.exp ((101/100 : ℝ)*d)+error) →
    (2*Real.exp (s*d))*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ roundingPos →
    2*(1+63*(K : ℝ))^d*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ roundingSigned →
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let cipher (i : Fin N) := (baseline i).1
    let value (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
      nativeSourceCanonicalLowPayoffs S reference P p.calibration d p.security p.depth p.modes p.evalCode anchor
        θ cipher T f effect
    let rounded := (Fintype.card Setup : ℝ)⁻¹ * (∑ θ : Setup,
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) * (value θ T f).1)
    |rounded-protocolNativePristineLowValue P p N hK reference anchor cipher effect| ≤
      Real.exp (-(315/100 : ℝ)*d)+error+roundingPos+roundingSigned ∧
      |rounded| ≤ (1+63*(K : ℝ))^d ∧
      ∀ (b : Fin N → NativeSourceSetupWithoutTags p.bits) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily),
        T.card < d → ∀ right,
          nativeSourceCanonicalPristineReferenceMass P p N hK b cipher reference anchor T f right ∈ Set.Icc 0 1 := by
  intro x K d N cap later sideInstance advice packetSize data gates reports hPackets hReports hNine hStop hRounds
    hK hd hdK reference anchor baseline Setup hFit hTrial error roundingPos roundingSigned hError hRoundPos
    s pay hMoment hRoundBound hSignedBound effect cipher value rounded
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let A := Fin N → Fin 8 → Axis
  let e := nativeSourceSetupTagArraySplit p.bits N
  let axes (θ : Setup) (i : Fin N) := sampleRSPTagAxes p.bits ((e θ).2 i)
  let exactValue (b : B) (a : A) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    value (nativeSourceSetupFromTagAxes p.bits N b a) T f
  have hRepresentative (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
      value θ T f = exactValue (e θ).1 (axes θ) T f := by
    have h := nativeSourceOriginalTagSetup_representative_request θ cipher cipher p.calibration d p.modes
    exact nativeSourceCanonicalLowPayoffs_congr S reference P p.calibration d p.security p.depth p.modes p.evalCode anchor
      θ _ cipher cipher T f effect h.1 h.2
  have hEffect (log : RSPAttemptLog) : (effect log).PosSemidef ∧ (1-effect log).PosSemidef := by
    have h := protocolGroupedSourceEffect_isEffect S p V x P decode weight hWeight later log
    unfold IndependentEnsembleHybrid.IsEffect at h
    let one₀ : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
      (@Matrix.one (Qubits P.n) ℂ (fun a b => Classical.propDecidable (a = b)) _ _).one
    have hd : (fun a b : Qubits P.n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Qubits P.n)) := by
      funext a b
      exact Subsingleton.elim _ _
    have hOne : one₀ = 1 :=
      congrArg (fun dec : DecidableEq (Qubits P.n) => (@Matrix.one (Qubits P.n) ℂ dec _ _).one) hd
    have hPositive : (one₀-effect log).PosSemidef := h.2
    rw [hOne] at hPositive
    exact ⟨h.1,hPositive⟩
  have hReject (log : RSPAttemptLog) : rspAttemptChecks p.calibration d K log = false → effect log = 0 := by
    apply protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later log
      hRounds (hPrior lam C)
    intro w hw
    have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length := by
      subst p
      exact hFront.sourceCoins_le_preparationOffset lam C base
    have he := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      (offset x).length base w.1 hb hw.2.1.symm
    exact hP.trans (congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) he)
  have hRanges (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (hT : T.card < d) :=
    nativeSourceCanonicalLowPayoffs_range S reference P p.calibration d p.security p.depth p.modes p.evalCode cap anchor
      θ baseline T f hT effect hEffect hReject (hFit θ (sourceStoppedCanonicalTape T f)) hTrial
  let signed (b : B) (a : A) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := (exactValue b a T f).1
  let endpoint (right : Bool) (b : B) (a : A) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := (exactValue b a T f).2 right
  let measure := nativeSourceExactTagSetupLinear p.bits N
  let m (right : Bool) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    if T.card < d then measure (fun b a => endpoint right b a T f) else 0
  let w := (Fintype.card B : ℝ)⁻¹
  let t := 256*(d : ℝ)
  let parts (b : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    nativeSourceCanonicalPristineLowParts P p N hK b cipher reference anchor t T f effect
  let high (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := w*∑ b : B, (parts b T f).1
  let low (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := w*∑ b : B, (parts b T f).2
  let loss (T : Finset (Fin K)) := (24/25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t-8*T.card)
  have hMarkedTerm (setupCoins : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (ht : T.card < d) :=
    protocolNativePristineLowMarkedTerm hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight
      lam C base p hP advice packetSize data gates reports hPackets hReports hNine hStop hRounds hK
      setupCoins cipher reference anchor t T f ht
  have hReference (setupCoins : B) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (ht : T.card < d) (right : Bool) :
      nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f right ∈ Set.Icc 0 1 := by
    have h := hMarkedTerm setupCoins T f ht
    rw [← h.2.2.2 right]
    refine ⟨h.2.1 right,?_⟩
    let law (a : A) := ∏ i, sourceDiagnosticExactLaw (a i)
    change (∑ a : A, law a * endpoint right setupCoins a T f) ≤ 1
    calc
      _ ≤ ∑ a : A, law a :=
        Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => by
          unfold sourceDiagnosticExactLaw
          positivity) ((hRanges (nativeSourceSetupFromTagAxes p.bits N setupCoins a) T f ht).2.1 right).2
      _ = 1 := (nativeSourceTagProduct_probabilities N p.bits).1
  have hPart (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (ht : T.card < d) :
      measure (fun b a => signed b a T f) = high T f+low T f ∧
      0 ≤ m false T f ∧ 0 ≤ m true T f ∧ |high T f| ≤ loss T * Real.sqrt (m false T f) * Real.sqrt (m true T f) := by
    let hb (b : B) := hMarkedTerm b T f ht
    simp only [m,if_pos ht]
    exact nativeSourceLowSetupPartition p.bits N (fun b a => signed b a T f)
      (fun b a => endpoint false b a T f) (fun b a => endpoint true b a T f) (fun b => (parts b T f).1)
      (fun b => (parts b T f).2) (loss T) (by unfold loss; positivity) (fun b => (hb b).1)
      (fun b => (hb b).2.1 false) (fun b => (hb b).2.1 true) (fun b => (hb b).2.2.1)
  have hm (right : Bool) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : 0 ≤ m right T f := by
    by_cases ht : T.card < d
    · cases right
      · exact (hPart T f ht).2.1
      · exact (hPart T f ht).2.2.1
    · simp only [m,ht,if_false,le_refl]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hdKReal : (d : ℝ) ≤ K := by exact_mod_cast hdK
  let r := (d : ℝ)/(2*K)
  have hr : r ∈ Set.Icc 0 1 := by
    refine ⟨by unfold r; positivity,?_⟩
    exact (div_le_one (by positivity : (0 : ℝ) < 2*K)).2 (by linarith only [hdKReal,hK0])
  have hs : 0 ≤ s := by
    unfold s
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (le_div_iff₀ (div_pos hd0 hK0)).2
    have h := (div_le_one hK0).2 hdKReal
    linarith only [h]
  let tilt (right : Bool) (j : ℕ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥T, sourceDefectCoefficient (f i)| *
      Real.exp (s*nativeMarkedFamilyFailures T f right)
  have hMomentExact (right : Bool) :
      (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        tilt right j T f * m right T f) ≤ Real.exp ((101/100 : ℝ)*d)+(error+roundingPos) := by
    have h := nativeSourceExactLowEndpointMoment_le S reference right P p.calibration d p.security p.depth p.modes
      p.evalCode cap anchor hdK s hs hr (Real.exp ((101/100 : ℝ)*d)+error) roundingPos (endpoint right)
      (fun b a T f ht => (hRanges (nativeSourceSetupFromTagAxes p.bits N b a) T f ht).2.1 right)
      (fun θ T f ht => by
        change (exactValue (e θ).1 (axes θ) T f).2 right ≤ _
        rw [← hRepresentative θ T f]
        exact (hRanges θ T f ht).2.2 right)
      (hMoment right) hRoundBound
    rw [← add_assoc]
    refine le_of_eq_of_le ?_ h
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro T hT
    have ht : T.card < d := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
    exact Finset.sum_congr rfl fun f _ => by simp only [m,if_pos ht]; rfl
  have hMinority := nativeSourceMinority_averagedTerms_le K d hd hdK (error+roundingPos) (add_nonneg hError hRoundPos)
    m high hm hMomentExact (fun T f ht => (hPart T f ht).2.2.2)
  let coeff (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := ∏ i : ↥T, sourceDefectCoefficient (f i)
  let F (b : B) (a : A) := ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, coeff T f * signed b a T f
  let observed (θ : Setup) :=
    ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, coeff T f * (value θ T f).1
  have hObserved (θ : Setup) : |observed θ| ≤ (1+63*(K : ℝ))^d := by
    refine le_trans ?_ (nativeSourceLowCoefficientSum_le K d)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    have ht := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hRanges θ T f ht).1
  have hRoundedBound : |rounded| ≤ (1+63*(K : ℝ))^d := by
    let w := (Fintype.card Setup : ℝ)⁻¹
    have hw : 0 ≤ w := by unfold w; positivity
    change |w * ∑ θ : Setup, observed θ| ≤ _
    rw [abs_mul,abs_of_nonneg hw]
    calc
      _ ≤ w * ∑ _ : Setup, (1+63*(K : ℝ))^d :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun θ _ => hObserved θ)) hw
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
        have hCard : (0 : ℝ) < Fintype.card Setup := by exact_mod_cast Fintype.card_pos (α := Setup)
        rw [inv_mul_cancel₀ hCard.ne',one_mul]
  have hRounded : rounded = (Fintype.card Setup : ℝ)⁻¹ * ∑ θ : Setup, F (e θ).1 (axes θ) := by
    apply congrArg (fun z : ℝ => (Fintype.card Setup : ℝ)⁻¹*z)
    apply Finset.sum_congr rfl
    intro θ _
    simp only [F,signed,← hRepresentative θ,coeff]
  have hApprox := (nativeSourceLowSignedTagRounding p.bits N K d signed
    (fun b a T f ht => (hRanges (nativeSourceSetupFromTagAxes p.bits N b a) T f ht).1)).trans hSignedBound
  have hApprox' : |rounded-measure F| ≤ roundingSigned := by
    rw [hRounded,show measure F = _ from nativeSourceExactTagSetupLinear_apply p.bits N F]
    exact hApprox
  have hF : F = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, coeff T f • (fun b a => signed b a T f) := by
    funext b a
    simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let H := ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, coeff T f * high T f
  let Y := protocolNativePristineLowValue P p N hK reference anchor cipher effect
  have hSplit : measure F = H+Y := by
    rw [hF]
    simp only [map_sum,map_smul,smul_eq_mul]
    have hY : Y = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, coeff T f * low T f := rfl
    rw [hY]
    unfold H
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro T hT
    have ht : T.card < d := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
    apply Finset.sum_congr rfl
    intro f _
    rw [(hPart T f ht).1,mul_add]
  refine ⟨?_,hRoundedBound,hReference⟩
  change |rounded-Y| ≤ _
  rw [show rounded-Y = (rounded-measure F)+H by rw [hSplit]; ring]
  have hSize : |H| ≤ Real.exp (-(315/100 : ℝ)*d)+(error+roundingPos) := hMinority
  exact (abs_add_le _ _).trans ((add_le_add hApprox' hSize).trans_eq (by ring))

end QSampVerif.HNTest.NativeMeasurement
