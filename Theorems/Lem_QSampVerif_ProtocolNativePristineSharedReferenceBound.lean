import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawReference

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 15400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- On a certified full keep schedule, this is exactly the original
mixed reference of the specified complete setup sample. -/
theorem nativeSourcePristineMixedReferenceOnSchedule_eq_setup {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (hModes : p.modes.length = K)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool) (pick : ℕ → Bool)
    (hPick : rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins (fun _ _ => Z)) cipher) = pick)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) :
    let request (tag : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins tag) cipher)
    let hRequest (tag : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request tag) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalTagSetup_controls setupCoins tag (fun _ _ => Z) cipher p.calibration p.defect p.modes).1.trans hPick)
    let marked := nativeSourceCastFamily hModes.symm T f
    nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK pick request hRequest reference anchor T f right hFull =
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setupCoins cipher reference anchor marked.1 marked.2 right := by
  intro request hRequest marked
  cases hModes
  subst pick
  unfold nativeSourceCanonicalPristineMixedReferenceMass withNativeSourceCanonicalPristineChart
  dsimp only
  rw [dif_pos hFull]
  rfl

private theorem inverseCard_smul_sum_le_one {A : Type*} [Fintype A] [Nonempty A] (v : A → ℝ)
    (h : ∀ i, v i ≤ 1) : (Fintype.card A : ℝ)⁻¹ * ∑ i, v i ≤ 1 := by
  have hCard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _ : A, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = 1 := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hCard]

/-- The physical positive source reference at the common ranked
raw chart. The mode book is the actual source setup being bounded. -/
noncomputable def nativeSourcePristineGraphReferenceReader {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool) :
    NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
  fun bg hFull outside =>
    let pick := nativeSourcePristineGraphPick p N K cipher bg
    let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setup (active : Fin m → Qubits 2) := fun i : Fin N => (bg i,axes active i)
    let coins (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (setup a) tags) cipher
    let request (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (coins a tags)
    let hPick (a : Fin m → Qubits 2) :
        rspIndexedChoice p.calibration p.modes.length p.defect (coins a (fun _ _ => Z)) = pick :=
      (nativeSourceOriginalComputationSetup_controls bg (axes a) (fun _ _ => false) (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1.trans (congrArg (fun k =>
          rspIndexedChoice p.calibration k p.defect
            (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)) hModes)
    let hRequest (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a tags) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (coins a tags)).trans
        ((nativeSourceOriginalTagSetup_controls (setup a) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1.trans (hPick a))
    nativeSourcePristineRawReferenceCell (S := S) P p N K hK pick request hRequest reference anchor T f right hFull

/-- The ranked raw reference of either source arm has unit budget as
soon as the original mixed positive source reference is normalized on
each setup. This uses the exact original source proof and the raw fold
with the same geometry, score, and minority cutoff as the output. -/
theorem nativeSourcePristineGraphReferenceFold_le_one {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool)
    (hNormalized : ∀ setup,
      let marked := nativeSourceCastFamily hModes.symm T f
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setup cipher reference anchor marked.1 marked.2 right ≤ 1) :
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right
    (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
      (fun bg full outside raw outTags unchecked tail s tags => (ref bg full outside raw outTags unchecked tail s tags : ℂ))).re ≤ 1 := by
  intro ref
  unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  have hComplexRe (c : ℝ) (z : ℂ) : (((c : ℂ) • z).re) = c*z.re := by simp [smul_eq_mul,Complex.mul_re]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,hComplexRe,Complex.re_sum]
  apply inverseCard_smul_sum_le_one
  intro bg
  let pick := nativeSourcePristineGraphPick p N K cipher bg
  by_cases hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side
  · rw [dif_pos hFull,Complex.smul_re,Complex.re_sum]
    apply inverseCard_smul_sum_le_one
    intro outside
    let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
    let axisWord (a : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (a,outside)
    let setup (a : Fin m → Qubits 2) := fun i : Fin N => (bg i,axisWord a i)
    let coins (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (setup a) tags) cipher
    let request (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (coins a tags)
    have hPick (a : Fin m → Qubits 2) : rspIndexedChoice p.calibration p.modes.length p.defect (coins a (fun _ _ => Z)) = pick :=
      (nativeSourceOriginalComputationSetup_controls bg (axisWord a) (fun _ _ => false) (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1.trans (congrArg (fun k =>
          rspIndexedChoice p.calibration k p.defect
            (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)) hModes)
    have hRequest (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a tags) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (coins a tags)).trans
        ((nativeSourceOriginalTagSetup_controls (setup a) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1.trans (hPick a))
    have hRef : (nativeSourcePristineRawCellFold P p N K hK pick reference T f hFull t
        (fun raw outTags unchecked tail s tags => (ref bg hFull outside raw outTags unchecked tail s tags : ℂ))).re =
        nativeSourcePristineRawCellFold (S := S) P p N K hK pick reference T f hFull t
          (nativeSourcePristineRawReferenceCell (S := S) P p N K hK pick request hRequest reference anchor T f right hFull) := by
      simp only [nativeSourcePristineRawCellFold,Complex.smul_re,Complex.re_sum,Complex.ofReal_re,smul_eq_mul]
      rfl
    refine hRef.le.trans ((nativeSourcePristineRawCellFold_reference_le (S := S) P p N K hK pick request hRequest
      reference anchor T f right hFull t).trans ?_)
    apply inverseCard_smul_sum_le_one
    intro a
    exact (nativeSourcePristineMixedReferenceOnSchedule_eq_setup P p N K hK hModes (setup a) cipher reference anchor T f right
      pick (hPick a) hFull).le.trans (hNormalized (setup a))
  · rw [dif_neg hFull,Complex.zero_re]
    exact zero_le_one

/-- The ranked raw source budget follows from the original source
verifier's normalized positive reference under the same source
callbacks, actual cipher advice and original score. -/
theorem protocolNativePristineGraphReferenceFold_le_one_of_original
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
    ∀ (hK : K = p.side*p.side) (m : ℕ) (hSize : m ≤ p.side*p.side) (t : ℝ)
      (reference : Question 9) (anchor : Fin N → Fin 9) (baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth)
      (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d →
    (∀ (θ : Fin N → RSPAttemptSetupCoins p.bits) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth),
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ (sourceStoppedCanonicalTape T f)
        (fun _ => a)).message S reference p.calibration d p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ cap) →
    (∀ test : Qubits (p.bits+120), (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ cap) →
    ∀ right,
    let cipher (i : Fin N) := (baseline i).1
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize rfl cipher reference anchor T f right
    (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
      (fun bg full outside raw outTags unchecked tail s tags => (ref bg full outside raw outTags unchecked tail s tags : ℂ))).re ≤ 1 := by
  intro x K d N cap inst advice packetSize data gates reports hPackets hReport hNine hStop hRounds
    hK m hSize t reference anchor baseline T f hT hFit hTrial right cipher ref
  let _ : NeZero p.side := inst
  apply nativeSourcePristineGraphReferenceFold_le_one P p N K m hK hSize rfl cipher reference anchor t T f right
  intro setupCoins
  have h := protocolNativePristineMixedReferenceMass_range hFront hProj hSuffix hPrior hCap hNext P lam C base p hP
    advice packetSize data gates reports hPackets hReport hNine hStop hRounds hK setupCoins
    reference anchor baseline T f hT hFit hTrial right
  exact h.2

end QSampVerif.HNTest.NativeMeasurement
