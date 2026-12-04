import Theorems.Lem_QSampVerif_NativeSourceMarkedPairPaths
import Theorems.Lem_QSampVerif_SourceDependentTaggedWindows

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

private abbrev SideRecord (n k : ℕ) := List NativeSourcePublicRecord × QState (nativeSourceWidth n k)

private def pairedSideRecord {n k : ℕ} (right : Bool) (p : PairedRecord n k) : SideRecord n k :=
  (p.1,if right then p.2.2 else p.2.1)

private def repeatSideRecord {n k : ℕ} (p : SideRecord n k) : PairedRecord n k := (p.1,(p.2,p.2))

private noncomputable def positiveSideStep {n k l : ℕ} (right : Bool)
    (T : NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n l) :
    NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n l :=
  Finsupp.linearCombination ℝ fun p =>
    nativeSourcePairedSide n l right (T (Finsupp.single (repeatSideRecord p) 1))

private theorem positiveSideStep_project {n k l : ℕ} (right : Bool)
    (T : NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n l)
    (h : ∀ p : PairedRecord n k,
      nativeSourcePairedSide n l right (T (Finsupp.single p 1)) =
        nativeSourcePairedSide n l right (T (Finsupp.single (repeatSideRecord (pairedSideRecord right p)) 1)))
    (x : NativeSourcePairedHistory n k) :
    nativeSourcePairedSide n l right (T x) =
      positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  have he : (nativeSourcePairedSide n l right).comp T =
      (positiveSideStep right T).comp (nativeSourcePairedSide n k right) := by
    apply Finsupp.lhom_ext
    rintro ⟨history,u,v⟩ weight
    rw [LinearMap.comp_apply,LinearMap.comp_apply,nativeSourcePairedSide_single]
    rw [positiveSideStep,Finsupp.linearCombination_single]
    change nativeSourcePairedSide n l right (T (Finsupp.single (history,(u,v)) weight)) =
      weight • nativeSourcePairedSide n l right
        (T (Finsupp.single (repeatSideRecord (pairedSideRecord right (history,(u,v)))) 1))
    rw [← Finsupp.smul_single_one, T.map_smul, (nativeSourcePairedSide n l right).map_smul, h]
  exact LinearMap.congr_fun he x

private theorem projectedCommonBranch {n k l : ℕ} (right : Bool)
    (history : List NativeSourcePublicRecord)
    (B : QState (nativeSourceWidth n k) → QState (nativeSourceWidth n l))
    (u v : QState (nativeSourceWidth n k)) :
    let q := if right then v else u
    nativeSourcePairedSide n l right (Finsupp.single (history,(B u,B v)) 1) =
      nativeSourcePairedSide n l right (Finsupp.single (history,(B q,B q)) 1) := by
  intro q
  simp only [nativeSourcePairedSide_single (n := n) (k := l)]
  cases right <;> simp only [Bool.false_eq_true,if_false,if_true,q]

private theorem projectedUnretainedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (right : Bool)
    (x : NativeSourcePairedHistory n k) :
    let T := unretainedPairStep k S κ L first next decode request
    nativeSourcePairedSide n k right (T x) = positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  intro T
  apply positiveSideStep_project
  intro p
  simp only [T,unretainedPairStep,Finsupp.linearCombination_single,one_smul,map_sum,repeatSideRecord,pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  exact projectedCommonBranch (n := n) (k := k) (l := k) right _
    (fun u => (nativeUnretainedAttempt S κ L first next (request p.1)).op r *ᵥ u) p.2.1 p.2.2

private theorem projectedPreparationPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (x : NativeSourcePairedHistory n k) :
    let T := preparationPairStep k S κ L first next choose
    nativeSourcePairedSide n (k+1) right (T x) = positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  intro T
  apply positiveSideStep_project
  intro p
  simp only [T,preparationPairStep,Finsupp.linearCombination_single,one_smul,map_sum,repeatSideRecord,pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  exact projectedCommonBranch (n := n) (k := k) (l := k+1) right _
    (fun u => (nativeCompleteSourceCall S κ L first next (choose p.1)).op r *ᵥ u) p.2.1 p.2.2

private theorem projectedSecondPairStep {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (right : Bool) (x : NativeSourcePairedHistory n (k+1)) :
    let T := secondPairStep k next anchor
    nativeSourcePairedSide n (k+1) right (T x) = positiveSideStep right T (nativeSourcePairedSide n (k+1) right x) := by
  intro T
  apply positiveSideStep_project
  intro p
  simp only [T,secondPairStep,Finsupp.linearCombination_single,one_smul,map_sum,repeatSideRecord,pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  exact projectedCommonBranch (n := n) (k := k+1) (l := k+1) right _
    (fun u => (nativeMarkedSecondLinear next anchor [] r).toMatrix' *ᵥ u) p.2.1 p.2.2

private theorem projectedMarkedPairStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (x : NativeSourcePairedHistory n k) :
    let T := markedPairStep k S κ L first next choose f
    nativeSourcePairedSide n (k+1) right (T x) = positiveSideStep right T (nativeSourcePairedSide n k right x) := by
  intro T
  apply positiveSideStep_project
  intro p
  simp only [T,markedPairStep,Finsupp.linearCombination_single,one_smul,map_sum,repeatSideRecord,pairedSideRecord]
  apply Finset.sum_congr rfl
  intro r _
  let u := if right then p.2.2 else p.2.1
  have hInput : (if right then p.2.2 else p.2.1) = (if right then u else u) := by
    simp only [ite_self,u]
  exact nativeSourceMarkedPairPacketPaths_side_congr k S κ L first next (choose p.1) f p.1 r
    p.2.1 p.2.2 u u right hInput

/-- The complete positive marked side through the original test,
preparation, and raw reply chronology. Each step consumes only the
positive side already carried from the preceding attempt. -/
noncomputable def nativeSourceMarkedSideWindows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily)
    (right : Bool) : NativeSourceKetHistory P.n windows.before.length :=
  let n := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let second := nativeOriginalRetainedStep P windows true
  let U k j := positiveSideStep right (unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j))
  let K (i : Fin n) := match mode i with
    | .inl b => positiveSideStep right (preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b}))
    | .inr f => positiveSideStep right (markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f)
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  nativeAttemptWindow (U n) windows.after
    (dependentChronologicalApply (NativeSourceKetHistory P.n) initial n fun i =>
      ((positiveSideStep right (secondPairStep i.val (second i.val) (anchor i.val))).comp (K i)).comp
        (nativeAttemptWindow (U i.val) (windows.before.get i).1))

theorem nativeSourceMarkedPairWindows_ensemble (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) :
    nativeSourcePairedSide P.n windows.before.length right
      (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode) =
      nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose (if right then φ else ψ) mode right := by
  let n := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let second := nativeOriginalRetainedStep P windows true
  let U k j := unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let V k j := positiveSideStep right (U k j)
  let K (i : Fin n) := match mode i with
    | .inl b => preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f
  let M (i : Fin n) := match mode i with
    | .inl b => positiveSideStep right (preparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun h => {choose i.val h with ideal := b}))
    | .inr f => positiveSideStep right (markedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f)
  let G (i : Fin n) := ((secondPairStep i.val (second i.val) (anchor i.val)).comp (K i)).comp
    (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  let H (i : Fin n) := ((positiveSideStep right (secondPairStep i.val (second i.val) (anchor i.val))).comp (M i)).comp
    (nativeAttemptWindow (V i.val) (windows.before.get i).1)
  have hWindow (k : ℕ) (window : List ℕ) (x : NativeSourcePairedHistory P.n k) :
      nativeSourcePairedSide P.n k right (nativeAttemptWindow (U k) window x) =
        nativeAttemptWindow (V k) window (nativeSourcePairedSide P.n k right x) := by
    simp only [nativeAttemptWindow_apply]
    induction window generalizing x with
    | nil => rfl
    | cons j tail ih =>
      simp only [List.foldl_cons,ih]
      have h : nativeSourcePairedSide P.n k right ((U k j) x) =
          (V k j) (nativeSourcePairedSide P.n k right x) :=
        projectedUnretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
          (nativeOriginalSourceStep P k j true) decode (request j) right x
      rw [h]
  let start : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  let stop : NativeSourceKetHistory P.n 0 := Finsupp.single ([],if right then φ else ψ) 1
  change nativeSourcePairedSide P.n n right
    (nativeAttemptWindow (U n) windows.after (dependentChronologicalApply (NativeSourcePairedHistory P.n) start n G)) =
    nativeAttemptWindow (V n) windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) stop n H)
  rw [hWindow]
  apply congrArg (nativeAttemptWindow (V n) windows.after)
  rw [← show nativeSourcePairedSide P.n 0 right start = stop from
    nativeSourcePairedSide_single (n := P.n) (k := 0) right [] ψ φ 1]
  apply dependentChronologicalApply_map (fun k => nativeSourcePairedSide P.n k right)
  intro i x
  simp only [G,H,LinearMap.comp_apply]
  let previous := nativeAttemptWindow (U i.val) (windows.before.get i).1 x
  rw [projectedSecondPairStep i.val (second i.val) (anchor i.val) right (K i previous),← hWindow]
  apply congrArg (positiveSideStep right (secondPairStep i.val (second i.val) (anchor i.val)))
  cases hm : mode i with
  | inl b =>
    simp only [K,M,hm]
    exact projectedPreparationPairStep i.val S κ L (first i.val) (second i.val)
      (fun history => {choose i.val history with ideal := b}) right previous
  | inr f =>
    simp only [K,M,hm]
    exact projectedMarkedPairStep i.val S κ L (first i.val) (second i.val) (choose i.val) f right previous

/-- A test or surplus original attempt acts at the current native chart
and retains the literal original private request and both raw replies. -/
noncomputable def nativeSourceMarkedSideOrdinary (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (right : Bool)
    (k i : ℕ) : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n k :=
  positiveSideStep right (unretainedPairStep k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i))

/-- A retained attempt uses its original first and second prover
clocks, with the one ideal, real or marked operation selected at its
current retained position. -/
noncomputable def nativeSourceMarkedSideRetained (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (right : Bool)
    (k i : ℕ) (mode : Bool ⊕ SourceDefectFamily) : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) :=
  let first := nativeOriginalSourceStep P k i false
  let second := nativeOriginalSourceStep P k i true
  let kept := match mode with
    | .inl b => preparationPairStep k S κ L first second (fun h => {choose k h with ideal := b})
    | .inr f => markedPairStep k S κ L first second (choose k) f
  (positiveSideStep right (secondPairStep k second (anchor k))).comp (positiveSideStep right kept)

/-- A definite positive side sees the unchanged original unretained
response on its live workspace and full classical record. -/
theorem nativeSourceMarkedSideOrdinary_eq_ket (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (right : Bool)
    (k i : ℕ) :
    nativeSourceMarkedSideOrdinary P S κ L decode request right k i =
      nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true) decode (request i) := by
  apply Finsupp.lhom_ext
  rintro ⟨history,ψ⟩ weight
  simp only [nativeSourceMarkedSideOrdinary,positiveSideStep,unretainedPairStep,nativeUnretainedKetStep,
    repeatSideRecord,Finsupp.linearCombination_single,map_sum,one_smul,
    nativeSourcePairedSide_single (n := P.n) (k := k),ite_self,nativeUnretainedAttempt_mulVec]

/-- The exact positive selected side's second response, on the full
original retained physical space. -/
noncomputable def nativeSourceMarkedSideSecond {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (right : Bool) : NativeSourceKetHistory n (k+1) →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  positiveSideStep right (secondPairStep k next anchor)

theorem nativeSourceMarkedSideSecond_density {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (right : Bool) (x : NativeSourceKetHistory n (k+1)) :
    nativeSourceKetDensity n (k+1) (nativeSourceMarkedSideSecond k next anchor right x) =
      nativeRetainedSecondTransform k next anchor (nativeSourceKetDensity n (k+1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p weight =>
    obtain ⟨history,ψ⟩ := p
    simp only [nativeSourceMarkedSideSecond,positiveSideStep,secondPairStep,repeatSideRecord,Finsupp.linearCombination_single,
      nativeSourceKetDensity,map_sum,map_smul,one_smul,nativeSourcePairedSide_single (n := n) (k := k+1),ite_self]
    apply congrArg (weight • ·)
    rw [nativeRetainedSecondTransform,Finsupp.lsum_single]
    simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec]

/-- At an unmarked retained call either physical alternative is
followed by the same original reserved second response. -/
theorem nativeSourceMarkedSideRetained_unmarked_eq_ket (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right b : Bool) (k i : ℕ) :
    let first := nativeOriginalSourceStep P k i false
    let second := nativeOriginalSourceStep P k i true
    nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inl b) =
      (nativeSourceMarkedSideSecond k second (anchor k) right).comp
        (nativeSourcePreparationKetStep k S κ L first second (fun h => {choose k h with ideal := b})) := by
  intro first second
  change (positiveSideStep right (secondPairStep k second (anchor k))).comp
    (positiveSideStep right (preparationPairStep k S κ L first second (fun h => {choose k h with ideal := b}))) = _
  apply congrArg (fun T => (nativeSourceMarkedSideSecond k second (anchor k) right).comp T)
  apply Finsupp.lhom_ext
  rintro ⟨history,ψ⟩ weight
  simp only [positiveSideStep,preparationPairStep,nativeSourcePreparationKetStep,repeatSideRecord,
    Finsupp.linearCombination_single,map_sum,one_smul,
    nativeSourcePairedSide_single (n := P.n) (k := k+1),ite_self]

private theorem positiveSideMarked_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let c := choose history
    positiveSideStep right (markedPairStep k S κ L first next choose f) (Finsupp.single (history,ψ) 1) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
        nativeSourcePairedSide n (k+1) right (nativeSourceMarkedPairPacketPaths k S κ L first next c f history r ψ ψ) := by
  intro c
  simp only [positiveSideStep,markedPairStep,Finsupp.linearCombination_single,repeatSideRecord,map_sum,one_smul,c]

/-- The positive side of the original marked first response retains
each complete native raw packet before the reserved second read. -/
noncomputable def nativeSourceMarkedSideFirst {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  positiveSideStep right (markedPairStep k S κ L first next choose f)

theorem nativeSourceMarkedSideFirst_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let c := choose history
    nativeSourceMarkedSideFirst k S κ L first next choose f right (Finsupp.single (history,ψ) 1) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
        nativeSourcePairedSide n (k+1) right (nativeSourceMarkedPairPacketPaths k S κ L first next c f history r ψ ψ) :=
  positiveSideMarked_single k S κ L first next choose f right history ψ

theorem nativeSourceMarkedSideRetained_eq_marked (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k i : ℕ) (f : SourceDefectFamily) :
    let first := nativeOriginalSourceStep P k i false
    let second := nativeOriginalSourceStep P k i true
    nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inr f) =
      (nativeSourceMarkedSideSecond k second (anchor k) right).comp
        (nativeSourceMarkedSideFirst k S κ L first second (choose k) f right) := rfl

/-- A marked positive side retains the exact public packet and every
compatible native refinement before the original reserved readout. -/
theorem nativeSourceMarkedSideRetained_marked_single (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k i : ℕ) (f : SourceDefectFamily) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n k)) :
    nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inr f) (Finsupp.single (history,ψ) 1) =
      nativeSourceMarkedSideSecond k (nativeOriginalSourceStep P k i true) (anchor k) right
        (∑ r ∈ nativeSourceQuestionSupport S κ L (nativeOriginalSourceStep P k i false) (choose k history).reference,
          nativeSourcePairedSide P.n (k+1) right (nativeSourceMarkedPairPacketPaths k S κ L
            (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true) (choose k history) f history r ψ ψ)) := by
  simp only [nativeSourceMarkedSideRetained,LinearMap.comp_apply,nativeSourceMarkedSideSecond,
    positiveSideMarked_single (n := P.n)]

/-- Replay one side according to the actual chronological attempt list.
Skipped source attempts and the original retained reply clocks survive
the passage from windows to a single forward schedule. -/
theorem nativeSourceMarkedSideWindows_tagged (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) :
    let K := windows.before.length
    let U := nativeSourceMarkedSideOrdinary P S κ L decode request right
    let R (k i : ℕ) := nativeSourceMarkedSideRetained P S κ L anchor choose right k i
      (if h : k < K then mode ⟨k,h⟩ else .inl false)
    let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
    windows.tagged.foldl (dependentSourceTaggedStep U R) ⟨0,initial⟩ =
      (⟨K,nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right⟩ :
        Σ k, NativeSourceKetHistory P.n k) := by
  intro K U R initial
  rw [dependentSourceKeepWindows_eq_tagged]
  have hAt (j : Fin K) :
      let first := nativeOriginalRetainedStep P windows false j.val
      let second := nativeOriginalRetainedStep P windows true j.val
      let kept := match mode j with
        | .inl b => positiveSideStep right (preparationPairStep j.val S κ L first second
          (fun h => {choose j.val h with ideal := b}))
        | .inr f => positiveSideStep right (markedPairStep j.val S κ L first second (choose j.val) f)
      R j.val (windows.before.get j).2 =
        (positiveSideStep right (secondPairStep j.val second (anchor j.val))).comp kept := by
    intro first second kept
    have hIndex : (windows.before[j.val]?).getD ([],0) = windows.before.get j := by
      rw [List.getElem?_eq_getElem j.isLt,Option.getD_some]
      rfl
    simp only [R,nativeSourceMarkedSideRetained,dif_pos j.isLt,kept,first,second,nativeOriginalRetainedStep,hIndex]
    cases mode j <;> rfl
  simp only [hAt]
  rfl

private def pairedLength {n k : ℕ} (m : ℕ) (x : NativeSourcePairedHistory n k) : Prop :=
  ∀ p : PairedRecord n k, p.1.length ≠ m → x p = 0

private theorem pairedLength_single {n k : ℕ} (p : PairedRecord n k) (v : ℝ) :
    pairedLength p.1.length (Finsupp.single p v : NativeSourcePairedHistory n k) := by
  intro q hq
  rw [Finsupp.single_eq_of_ne]
  exact fun he => hq (congrArg (fun t => t.1.length) he)

private theorem pairedLength_step {n k l : ℕ} (f : PairedRecord n k → NativeSourcePairedHistory n l)
    (inc : ℕ) (h : ∀ p, pairedLength (p.1.length+inc) (f p)) {m : ℕ}
    {x : NativeSourcePairedHistory n k} (hx : pairedLength m x) :
    pairedLength (m+inc) (Finsupp.linearCombination ℝ f x) := by
  intro q hq
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases he : p.1.length = m
  · rw [h p q (he.symm ▸ hq),mul_zero]
  · rw [hx p he,zero_mul]

private theorem pairedLength_unretained {n k m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest)
    (x : NativeSourcePairedHistory n k) (hx : pairedLength m x) :
    pairedLength (m+1) (unretainedPairStep k S κ L first next decode request x) := by
  unfold unretainedPairStep
  refine pairedLength_step _ 1 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact pairedLength_single _ 1 q (by simpa only [List.length_append,List.length_singleton] using hq)

private theorem pairedLength_preparation {n k m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (x : NativeSourcePairedHistory n k) (hx : pairedLength m x) :
    pairedLength (m+1) (preparationPairStep k S κ L first next choose x) := by
  unfold preparationPairStep
  refine pairedLength_step _ 1 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact pairedLength_single _ 1 q (by simpa only [List.length_append,List.length_singleton] using hq)

private theorem pairedLength_marked {n k m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (x : NativeSourcePairedHistory n k) (hx : pairedLength m x) :
    pairedLength (m+1) (markedPairStep k S κ L first next choose f x) := by
  unfold markedPairStep
  refine pairedLength_step _ 1 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact nativeSourceMarkedPairPacketPaths_off_record k S κ L first next (choose p.1) f p.1 r p.2.1 p.2.2 q
    (fun he => hq (by simpa only [List.length_append,List.length_singleton] using congrArg List.length he))

private theorem recordRetainedSecond_length (h : List NativeSourcePublicRecord) (raw : Str) :
    (recordRetainedSecond h raw).length = h.length := by
  unfold recordRetainedSecond
  cases he : h.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp he]
  | some r =>
    have hp : 0 < h.length := by
      apply List.length_pos_iff.mpr
      intro hz
      rw [hz] at he
      cases he
    simp only [List.length_append,List.length_dropLast,List.length_singleton]
    omega

private theorem pairedLength_second {n k m : ℕ} (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (x : NativeSourcePairedHistory n (k+1)) (hx : pairedLength m x) :
    pairedLength m (secondPairStep k next anchor x) := by
  unfold secondPairStep
  refine pairedLength_step _ 0 (fun p q hq => ?_) hx
  rw [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro r _
  exact pairedLength_single _ 1 q (by simpa only [recordRetainedSecond_length,Nat.add_zero] using hq)

private theorem pairedLength_attemptWindow {n k : ℕ} (U : ℕ → NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePairedHistory n k)
    (hU : ∀ i m x, pairedLength m x → pairedLength (m+1) (U i x)) (w : List ℕ)
    (m : ℕ) (x : NativeSourcePairedHistory n k) (hx : pairedLength m x) :
    pairedLength (m+w.length) (nativeAttemptWindow U w x) := by
  rw [nativeAttemptWindow_apply]
  induction w generalizing m x with
  | nil => exact hx
  | cons i tail ih =>
    rw [List.foldl_cons,List.length_cons,show m+(tail.length+1) = (m+1)+tail.length by omega]
    exact ih (m+1) (U i x) (hU i m x hx)

private theorem pairedLength_chronological {n : ℕ} (windows : RSPKeepWindows)
    (X : NativeSourcePairedHistory n 0) (hX : pairedLength 0 X)
    (step : ∀ i : Fin windows.before.length, NativeSourcePairedHistory n i.val →ₗ[ℝ] NativeSourcePairedHistory n (i.val+1))
    (hStep : ∀ (i : Fin windows.before.length) (m : ℕ) (x : NativeSourcePairedHistory n i.val), pairedLength m x →
      pairedLength ((m+(windows.before.get i).1.length)+1) (step i x)) :
    let N := windows.before.length
    let clock (k : ℕ) := ((windows.before.take k).flatMap (fun w => w.1++[w.2])).length
    pairedLength (clock N) (dependentChronologicalApply (NativeSourcePairedHistory n) X N step) := by
  intro N clock
  let pathPrefix (k : ℕ) (hk : k ≤ N) := dependentChronologicalApply (NativeSourcePairedHistory n) X k
    (fun i => step (Fin.castLE hk i))
  have hPrefix (k : ℕ) (hk : k ≤ N) : pairedLength (clock k) (pathPrefix k hk) := by
    induction k with
    | zero => exact hX
    | succ k ih =>
      let i : Fin N := ⟨k,hk⟩
      have hClock : clock (k+1) = (clock k + (windows.before.get i).1.length)+1 := by
        unfold clock
        rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.length_append,List.length_append,List.length_singleton,Nat.add_assoc]
        rfl
      have he : pathPrefix (k+1) hk = step i (pathPrefix k (Nat.le_of_succ_le hk)) :=
        dependentChronologicalApply_succ (NativeSourcePairedHistory n) X k (fun j => step (Fin.castLE hk j))
      rw [he,hClock]
      exact hStep i (clock k) (pathPrefix k (Nat.le_of_succ_le hk)) (ih (Nat.le_of_succ_le hk))
  have he : pathPrefix N le_rfl = dependentChronologicalApply (NativeSourcePairedHistory n) X N step := by
    apply congrArg (dependentChronologicalApply (NativeSourcePairedHistory n) X N)
    funext i
    rfl
  exact he ▸ hPrefix N le_rfl

/-- Every surviving original paired record includes one report for
each attempt, including those after the last retained preparation. -/
theorem nativeSourceMarkedPairWindows_off_length (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily)
    (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth P.n windows.before.length) ×
      QState (nativeSourceWidth P.n windows.before.length)))
    (hp : p.1.length ≠ windows.flatten.length) :
    nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode p = 0 := by
  let N := windows.before.length
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let U k j := unretainedPairStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let R (i : Fin N) := match mode i with
    | .inl b => preparationPairStep i.val S κ L (first i.val) (next i.val)
      (fun h => {choose i.val h with ideal := b})
    | .inr f => markedPairStep i.val S κ L (first i.val) (next i.val) (choose i.val) f
  let X : NativeSourcePairedHistory P.n 0 := Finsupp.single ([],(ψ,φ)) 1
  let step (i : Fin N) := ((secondPairStep i.val (next i.val) (anchor i.val)).comp (R i)).comp
    (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  have hU (k i m : ℕ) (x : NativeSourcePairedHistory P.n k) (hx : pairedLength m x) :
      pairedLength (m+1) (U k i x) :=
    pairedLength_unretained S κ L (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)
      decode (request i) x hx
  have hR (i : Fin N) (m : ℕ) (x : NativeSourcePairedHistory P.n i.val) (hx : pairedLength m x) :
      pairedLength (m+1) (R i x) := by
    unfold R
    split
    · exact pairedLength_preparation S κ L _ _ _ x hx
    · exact pairedLength_marked S κ L _ _ _ _ x hx
  have hStep (i : Fin N) (m : ℕ) (x : NativeSourcePairedHistory P.n i.val) (hx : pairedLength m x) :
      pairedLength ((m+(windows.before.get i).1.length)+1) (step i x) := by
    let skipped := nativeAttemptWindow (U i.val) (windows.before.get i).1 x
    have hSkipped : pairedLength (m+(windows.before.get i).1.length) skipped :=
      pairedLength_attemptWindow (U i.val) (hU i.val) (windows.before.get i).1 m x hx
    have hKeep : pairedLength (m+(windows.before.get i).1.length+1) (R i skipped) := hR i _ _ hSkipped
    exact pairedLength_second (next i.val) (anchor i.val) (R i skipped) hKeep
  let clock (k : ℕ) := ((windows.before.take k).flatMap (fun w => w.1++[w.2])).length
  have hX : pairedLength 0 X := pairedLength_single (n := P.n) (k := 0) ([],(ψ,φ)) 1
  let Y := dependentChronologicalApply (NativeSourcePairedHistory P.n) X N step
  have hY : pairedLength (clock N) Y := pairedLength_chronological windows X hX step hStep
  have hClock : windows.flatten.length = clock N + windows.after.length := by
    simp only [clock,N,List.take_length,RSPKeepWindows.flatten,List.length_append]
  have hs := pairedLength_attemptWindow (U N) (hU N) windows.after (clock N) Y hY
  rw [← hClock] at hs
  exact hs p hp

end QSampVerif.HNTest.NativeLabel
