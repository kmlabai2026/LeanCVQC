import Theorems.Lem_QSampVerif_NativeSourceMarkedPairPaths

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private abbrev PairedRecord (n k : ℕ) :=
  List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) × QState (nativeSourceWidth n k))

private noncomputable def pairedDensityRecord {n k : ℕ} (p : PairedRecord n k) : NativeSourcePublicState n k :=
  Finsupp.single p.1 (Matrix.vecMulVec p.2.1 (star p.2.2))

private theorem pairedDensity_step {n k l : ℕ} (f : PairedRecord n k → NativeSourcePairedHistory n l)
    (g : NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n l)
    (h : ∀ p, nativeSourcePairedDensity n l (f p) = g (pairedDensityRecord p))
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n l (Finsupp.linearCombination ℝ f x) = g (nativeSourcePairedDensity n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    have hInput : nativeSourcePairedDensity n k (Finsupp.single p c) = c • pairedDensityRecord p := by
      simp only [nativeSourcePairedDensity,Finsupp.linearCombination_single,pairedDensityRecord]
    simp only [Finsupp.linearCombination_single,map_smul,hInput,h p]

private noncomputable def unretainedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n k :=
  Finsupp.linearCombination ℝ fun p => ∑ r : NativeUnretainedAttemptRecord S κ L first next,
    let A := request p.1
    let op := (nativeUnretainedAttempt S κ L first next A).op r
    Finsupp.single (p.1++[nativeUnretainedPublicRecord S κ L first next decode A r],(op *ᵥ p.2.1,op *ᵥ p.2.2)) 1

private theorem unretainedPairStep_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n k (unretainedPairStep k S κ L first next decode request x) =
      nativeUnretainedPublicTransform k S κ L first next decode request (nativeSourcePairedDensity n k x) := by
  unfold unretainedPairStep
  apply pairedDensity_step
  intro p
  rw [pairedDensityRecord,nativeUnretainedPublicTransform_single]
  simp only [map_sum,nativeSourcePairedDensity,Finsupp.linearCombination_single,one_smul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

private noncomputable def preparationPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r : Qubits 9 × NativePreparationRecord S κ L first,
    let op := (nativeCompleteSourceCall S κ L first next (choose p.1)).op r
    Finsupp.single (p.1++[nativeSourcePublicRecord S κ L first (choose p.1) r],(op *ᵥ p.2.1,op *ᵥ p.2.2)) 1

private theorem preparationPairStep_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n (k+1) (preparationPairStep k S κ L (first k) (next k) (choose k) x) =
      nativeSourcePublicTransform S κ L first next choose k (nativeSourcePairedDensity n k x) := by
  unfold preparationPairStep
  apply pairedDensity_step
  intro p
  rw [pairedDensityRecord,nativeSourcePublicTransform_single]
  simp only [map_sum,nativeSourcePairedDensity,Finsupp.linearCombination_single,one_smul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

private noncomputable def secondPairStep {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) : NativeSourcePairedHistory n (k+1) →ₗ[ℝ] NativeSourcePairedHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r : Qubits next.outW.length,
    let op := (nativeMarkedSecondLinear next anchor [] r).toMatrix'
    Finsupp.single (recordRetainedSecond p.1 (List.ofFn r),(op *ᵥ p.2.1,op *ᵥ p.2.2)) 1

private theorem secondPairStep_density {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (x : NativeSourcePairedHistory n (k+1)) :
    nativeSourcePairedDensity n (k+1) (secondPairStep k next anchor x) =
      nativeRetainedSecondTransform k next anchor (nativeSourcePairedDensity n (k+1) x) := by
  unfold secondPairStep
  apply pairedDensity_step
  intro p
  rw [pairedDensityRecord,nativeRetainedSecondTransform,Finsupp.lsum_single]
  simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,map_sum,nativeSourcePairedDensity,
    Finsupp.linearCombination_single,one_smul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

private noncomputable def markedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k))
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r ∈ nativeSourceQuestionSupport S κ L first (choose p.1).reference,
    nativeSourceMarkedPairPacketPaths k S κ L first next (choose p.1) f p.1 r p.2.1 p.2.2

private theorem markedPairStep_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily)
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n (k+1) (markedPairStep k S κ L (first k) (next k) (choose k) f x) =
      nativeSourceFamilyTransform S κ L first next choose k f (nativeSourcePairedDensity n k x) := by
  unfold markedPairStep
  apply pairedDensity_step
  intro p
  rw [pairedDensityRecord,nativeSourceFamilyTransform_single,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [nativeSourceFilteredFamilyMap_apply] using
    nativeSourceMarkedPairPacketPaths_density k S κ L (first k) (next k) (choose k p.1) f p.1 r p.2.1 p.2.2

private theorem unretainedPairWindow_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : ℕ → RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (window : List ℕ)
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedDensity n k (nativeAttemptWindow (fun i =>
      unretainedPairStep k S κ L (first i) (next i) decode (request i)) window x) =
      nativeAttemptWindow (fun i =>
        nativeUnretainedPublicTransform k S κ L (first i) (next i) decode (request i)) window
        (nativeSourcePairedDensity n k x) := by
  simp only [nativeAttemptWindow_apply]
  induction window generalizing x with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons,ih,unretainedPairStep_density]

/-- The complete original chronology of a signed source branch, with
its shared test and raw-answer histories and two native amplitudes. -/
noncomputable def nativeSourceMarkedPairWindows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) :
    NativeSourcePairedHistory P.n windows.before.length :=
  let n := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let second := nativeOriginalRetainedStep P windows true
  let unretained k j := unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let kept (i : Fin n) := match mode i with
    | .inl b => preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f
  let initial : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  nativeAttemptWindow (unretained n) windows.after
    (dependentChronologicalApply (NativeSourcePairedHistory P.n) initial n fun i =>
      ((secondPairStep i.val (second i.val) (anchor i.val)).comp (kept i)).comp
        (nativeAttemptWindow (unretained i.val) (windows.before.get i).1))

/-- The paired paths realize the original stopped expansion on any
fixed real, ideal, and marked choices, with the same interleaved tests. -/
theorem nativeSourceMarkedPairWindows_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) :
    let first := nativeOriginalRetainedStep P windows false
    let second := nativeOriginalRetainedStep P windows true
    nativeSourcePairedDensity P.n windows.before.length
      (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode) =
      nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star φ)) windows anchor decode request
        (fun i => match mode i with
          | .inl b => nativeSourcePublicTransform S κ L first second (fun j h => {choose j h with ideal := b}) i.val
          | .inr f => nativeSourceFamilyTransform S κ L first second choose i.val f) := by
  intro first second
  let n := windows.before.length
  let K (i : Fin n) := match mode i with
    | .inl b => preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f
  let R (i : Fin n) := match mode i with
    | .inl b => nativeSourcePublicTransform S κ L first second (fun j h => {choose j h with ideal := b}) i.val
    | .inr f => nativeSourceFamilyTransform S κ L first second choose i.val f
  let UK k j := unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let UR k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let initial : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  let KP (i : Fin n) := ((secondPairStep i.val (second i.val) (anchor i.val)).comp (K i)).comp
    (nativeAttemptWindow (UK i.val) (windows.before.get i).1)
  let RP (i : Fin n) := ((nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)).comp (R i)).comp
    (nativeAttemptWindow (UR i.val) (windows.before.get i).1)
  have hInit : nativeSourcePairedDensity P.n 0 initial = Finsupp.single [] (Matrix.vecMulVec ψ (star φ)) := by
    simp only [nativeSourcePairedDensity,initial,Finsupp.linearCombination_single,one_smul]
  change nativeSourcePairedDensity P.n n
    (nativeAttemptWindow (UK n) windows.after (dependentChronologicalApply (NativeSourcePairedHistory P.n) initial n KP)) = _
  rw [unretainedPairWindow_density,nativeSourceOriginalWindows_apply]
  change nativeAttemptWindow (UR n) windows.after
      (nativeSourcePairedDensity P.n n (dependentChronologicalApply (NativeSourcePairedHistory P.n) initial n KP)) =
    nativeAttemptWindow (UR n) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n) (Finsupp.single [] (Matrix.vecMulVec ψ (star φ))) n RP)
  apply congrArg (nativeAttemptWindow (UR n) windows.after)
  rw [← hInit]
  apply dependentChronologicalApply_map (nativeSourcePairedDensity P.n)
  intro i x
  simp only [KP,RP,LinearMap.comp_apply]
  let prior := nativeAttemptWindow (UK i.val) (windows.before.get i).1 x
  rw [secondPairStep_density (n := P.n) i.val (second i.val) (anchor i.val) (K i prior)]
  have hPrior : nativeSourcePairedDensity P.n i.val prior =
      nativeAttemptWindow (UR i.val) (windows.before.get i).1 (nativeSourcePairedDensity P.n i.val x) :=
    unretainedPairWindow_density i.val S κ L _ _ decode request _ x
  rw [← hPrior]
  congr 1
  cases hm : mode i with
  | inl b =>
    simp only [K,R,hm]
    exact preparationPairStep_density i.val S κ L first second (fun j h => {choose j h with ideal := b}) prior
  | inr f =>
    simp only [K,R,hm]
    exact markedPairStep_density i.val S κ L first second choose f prior

private theorem pairedStep_nonneg {n k l : ℕ} (f : PairedRecord n k → NativeSourcePairedHistory n l)
    (h : ∀ p r, 0 ≤ f p r) (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) :
    ∀ p, 0 ≤ Finsupp.linearCombination ℝ f x p := by
  intro p
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hx r) (h r p)

private theorem pairedSingle_nonneg {n k : ℕ} (q p : PairedRecord n k) :
    0 ≤ Finsupp.single q (1 : ℝ) p := by
  rw [Finsupp.single_apply]
  split <;> norm_num

theorem nativeSourceMarkedPairWindows_nonneg (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) :
    ∀ p, 0 ≤ nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode p := by
  unfold nativeSourceMarkedPairWindows
  dsimp only
  let m := windows.before.length
  let before k j := unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  have hWindow (k : ℕ) (w : List ℕ) (x : NativeSourcePairedHistory P.n k) (hx : ∀ p, 0 ≤ x p) :
      ∀ p, 0 ≤ nativeAttemptWindow (before k) w x p := by
    simp only [nativeAttemptWindow_apply]
    induction w generalizing x with
    | nil => exact hx
    | cons j w ih =>
      simp only [List.foldl_cons]
      apply ih
      unfold before unretainedPairStep
      apply pairedStep_nonneg _ _ _ hx
      intro p r
      simp only [Finset.sum_apply']
      exact Finset.sum_nonneg fun _ _ => pairedSingle_nonneg _ _
  apply hWindow
  have hChron (n : ℕ) (K : ∀ i : Fin n, NativeSourcePairedHistory P.n i.val →ₗ[ℝ]
      NativeSourcePairedHistory P.n (i.val+1))
      (hK : ∀ i x, (∀ p, 0 ≤ x p) → ∀ p, 0 ≤ K i x p) :
      ∀ p, 0 ≤ dependentChronologicalApply (NativeSourcePairedHistory P.n) (Finsupp.single ([],(ψ,φ)) 1) n K p := by
    induction n with
    | zero => exact pairedSingle_nonneg _
    | succ n ih =>
      rw [dependentChronologicalApply_succ]
      exact hK (Fin.last n) _ (ih (fun i => K i.castSucc) (fun i => hK i.castSucc))
  apply hChron
  intro i x hx
  simp only [LinearMap.comp_apply]
  unfold secondPairStep
  apply pairedStep_nonneg
  · intro p r
    simp only [Finset.sum_apply']
    exact Finset.sum_nonneg fun _ _ => pairedSingle_nonneg _ _
  · have hPrior := hWindow i.val (windows.before.get i).1 x hx
    cases mode i with
    | inl b =>
      unfold preparationPairStep
      apply pairedStep_nonneg _ _ _ hPrior
      intro p r
      simp only [Finset.sum_apply']
      exact Finset.sum_nonneg fun _ _ => pairedSingle_nonneg _ _
    | inr f =>
      unfold markedPairStep
      apply pairedStep_nonneg _ _ _ hPrior
      intro p r
      simp only [Finset.sum_apply']
      exact Finset.sum_nonneg fun record _ => nativeSourceMarkedPairPacketPaths_nonneg i.val S κ L
        _ _ (choose i.val p.1) f p.1 record p.2.1 p.2.2 r

end QSampVerif.HNTest.NativeLabel
