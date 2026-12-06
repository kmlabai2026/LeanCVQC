import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRecordedNorm
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierStart

set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 13100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Word {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width
private abbrev V (plans : List MBQCCopyPlan) (i : I plans) (r : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take r)

private theorem recordedFactorAdvance_bit_congr {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (b b' : ℕ → Bool) (i : I plans)
    (hBit : mbqcOriginalGraphRecordOwner plans k = some i → b k = b' k)
    (u : MBQCOriginalCopyFactor plans k i)
    (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner plans)
      (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k i) :
    mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b k i u d =
      mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b' k i u d := by
  let j := mbqcOriginalEdgeCopy plans hk
  unfold mbqcOriginalRecordedFactorAdvance
  simp only [dif_pos hk]
  by_cases hi : i = j
  · subst i
    have h := hBit (mbqcOriginalGraphRecordOwner_of_lt plans hk)
    simp only [h]
  · rw [dif_neg (show i ≠ mbqcOriginalEdgeCopy plans hk from hi),dif_neg (show i ≠ mbqcOriginalEdgeCopy plans hk from hi)]

/-- A clean copy has identical recorded factors in two Fourier arms
whenever its original input agrees and it uses the same supported
Fourier choices at its addressed steps. Every other copy's choices
can differ freely; the full accepted private row basis stays common. -/
theorem mbqcOriginalRosterRecordedCopy_agrees {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (b b' : ℕ → Bool) (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (i : I plans)
    (hBit : ∀ j, k ≤ j → j < k+h → mbqcOriginalGraphRecordOwner plans j = some i → b j = b' j)
    (u : MBQCOriginalCopyFactor plans k i) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b
    let next' := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b'
    ∀ d : MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h,
      mbqcOriginalAddressedRecordRun owner m next i k h d u =
        mbqcOriginalAddressedRecordRun owner m next' i k h d u := by
  induction h generalizing k with
  | zero =>
    intro m owner next next' d
    simp only [mbqcOriginalAddressedRecordRun]
    rfl
  | succ h ih =>
    intro m owner next next' d
    obtain ⟨d,ds⟩ := d
    have ht (j : ℕ) (hj : k+1 ≤ j) (hJ : j < k+1+h) :
        owner j = some i → b j = b' j := hBit j (by omega) (by omega)
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    have hNext : next k i u d = next' k i u d :=
      recordedFactorAdvance_bit_congr plans hk cap mode step raw angle pauli b b' i (hBit k le_rfl (by omega)) u d
    change mbqcOriginalAddressedRecordRun owner m next i (k+1) h ds (next k i u d) =
      mbqcOriginalAddressedRecordRun owner m next' i (k+1) h ds (next' k i u d)
    rw [hNext]
    exact ih (k+1) (by omega) ht (next' k i u d) ds

private theorem activeFactor_charge_zero {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (q : Word (mbqcOriginalRosterCutAt plans S hk cap mode s) × Word (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : Word (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool)
    (v : MBQCOriginalCopyFactor plans k (mbqcOriginalEdgeCopy plans hk)) (hv : v.charge = 0) :
    (mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode s raw a q d b v).charge = 0 ∧
      (b = true → (mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode s raw a q d b v).clear = 0) := by
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let before := Equiv.cast (congrArg (V plans i) (mbqcOriginalCopyProgress_current plans hk).1)
  let after := Equiv.cast (congrArg (V plans i) (mbqcOriginalCopyProgress_current plans hk).2)
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let u : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns Unit r :=
    ⟨0,fun p => v.clear (p.1 ∘ before),v.charge ∘ before.symm⟩
  have hInput : u.charge = fun _ => (0,0) := by
    change v.charge ∘ before.symm = _
    rw [hv]
    rfl
  let w := mbqcOriginalCopyCoherentAdvance u cap s raw (mode i) angles q d b
  have hCharge : w.charge = fun _ => (0,0) :=
    mbqcOriginalCopyCoherentAdvance_charge_zero u hInput cap s raw (mode i) angles q d b
  have hClear := mbqcOriginalCopyCoherentAdvance_clear_uncharged
    (mbqcOriginalEdgeCopy_at plans hk) u hInput cap s raw (mode i) angles q d b
  constructor
  · change w.charge ∘ after = _
    rw [hCharge]
    rfl
  · intro hb
    change (fun p => w.clear (p ∘ after.symm,())) = _
    change w.clear = _ at hClear
    rw [hClear,if_pos hb]
    rfl

/-- Original source charge remains confined to its physical copy. On a
clean copy the odd Fourier part of its addressed update has zero clear
amplitude. -/
theorem mbqcOriginalRecordedFactorAdvance_clean {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (i : I plans) (u : MBQCOriginalCopyFactor plans k i) (hu : u.charge = 0)
    (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner plans)
      (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k i) :
    let out := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b k i u d
    out.charge = 0 ∧ (mbqcOriginalGraphRecordOwner plans k = some i → b k = true → out.clear = 0) := by
  intro out
  let j := mbqcOriginalEdgeCopy plans hk
  by_cases hi : i = j
  · subst i
    let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
    let D := mbqcOriginalRosterCuts plans S cap mode step k
    let h := mbqcOriginalRosterCuts_eq_cutAt (S := S) plans hk cap mode step
    let E : Word D ≃ Word C := Equiv.cast (congrArg Word h)
    let Dword := MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner plans)
      (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k j
    let hOwner := mbqcOriginalGraphRecordOwner_of_lt plans hk
    let row : Word C := E ((Equiv.cast (show Dword = Word D from if_pos hOwner)) d)
    let a : C.Angle := (congrArg MBQCOriginalRosterCut.Angle h).mp (angle k)
    let q : Word C × Word C := (E (pauli k).1,E (pauli k).2)
    let original :=  mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode (step k) (raw k) a q row (b k) u
    have hOut : out = original := by
      unfold out mbqcOriginalRecordedFactorAdvance
      simp only [dif_pos hk]
      rw [dif_pos (show j = mbqcOriginalEdgeCopy plans hk from rfl)]
    have hExact : original.charge = 0 ∧ (b k = true → original.clear = 0) :=
      activeFactor_charge_zero plans hk cap mode (step k) (raw k) a q row (b k) u hu
    rw [hOut]
    exact ⟨hExact.1,fun _ => hExact.2⟩
  · have hNot : ¬ mbqcOriginalGraphRecordOwner plans k = some i := by
      rw [mbqcOriginalGraphRecordOwner_of_lt plans hk]
      exact fun he => hi (Option.some.inj he.symm)
    have hOut : out = mbqcOriginalRosterIdleFactor plans hk i hi u := by
      unfold out mbqcOriginalRecordedFactorAdvance
      simp only [dif_pos hk]
      rw [dif_neg (show i ≠ mbqcOriginalEdgeCopy plans hk from hi)]
    rw [hOut]
    refine ⟨?_,fun h => (hNot h).elim⟩
    change u.charge ∘ _ = 0
    rw [hu]
    rfl

private theorem cleanRecord_clear_zero_of_mass {A : Type*} [Fintype A] (φ : A → ℂ) (h : bornWeight φ ≤ 0) :
    φ = 0 := by
  funext i
  have hi : ‖φ i‖ ^ 2 ≤ 0 := (Finset.single_le_sum
    (f := fun j : A => ‖φ j‖ ^ 2) (fun j _ => sq_nonneg ‖φ j‖) (Finset.mem_univ i)).trans h
  have hZ : ‖φ i‖ = 0 := by nlinarith [norm_nonneg (φ i)]
  exact norm_eq_zero.mp hZ

private theorem recordedFactorAdvance_zero {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (i : I plans) (u : MBQCOriginalCopyFactor plans k i) (hu : u.clear = 0) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b
    ∀ d : MBQCOriginalAddressedWord owner m k i, mbqcOriginalAddressedWordPass owner m (fun j => (D j).accept) k i d →
      (next k i u d).clear = 0 := by
  intro D m owner next d hPass
  let term (e : MBQCOriginalAddressedWord owner m k i) :=
    if mbqcOriginalAddressedWordPass owner m (fun j => (D j).accept) k i e then
      bornWeight (next k i u e).clear else 0
  have hNonneg (e : MBQCOriginalAddressedWord owner m k i) : 0 ≤ term e := by
    unfold term
    split
    · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · exact le_rfl
  have hPoint : bornWeight (next k i u d).clear ≤ ∑ e, term e := by
    have ht := Finset.single_le_sum (fun e _ => hNonneg e) (Finset.mem_univ d)
    simpa only [term,if_pos hPass] using ht
  have hAll : (∑ e, term e) ≤ bornWeight u.clear :=
    mbqcOriginalRecordedFactorAdvance_mass_le plans hk cap mode step raw angle pauli b i u
  have hZero : bornWeight u.clear = 0 := by rw [hu]; simp [bornWeight]
  exact cleanRecord_clear_zero_of_mass _ (hPoint.trans (hAll.trans_eq hZero))

/-- A clean original copy never acquires another copy's charges. On
every admitted record its clear factor is zero if an odd Fourier
choice occurred in an addressed cut of that copy. -/
theorem mbqcOriginalRosterRecordedCopy_clean {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (i : I plans) (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u : MBQCOriginalCopyFactor plans k i) (hu : u.charge = 0) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b
    ∀ d : MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h,
    mbqcOriginalAddressedRecordPass owner m (fun j => (D j).accept) i k h d →
    let out := mbqcOriginalAddressedRecordRun owner m next i k h d u
    out.charge = 0 ∧
      ((u.clear = 0 ∨ ∃ j, k ≤ j ∧ j < k+h ∧ owner j = some i ∧ b j = true) → out.clear = 0) := by
  induction h generalizing k with
  | zero =>
    intro D m owner next d hPass out
    exact ⟨hu,fun h => h.elim id (fun ⟨j,h₀,h₁,_⟩ => (by omega : False).elim)⟩
  | succ h ih =>
    intro D m owner next d hPass out
    obtain ⟨d,ds⟩ := d
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    let v := next k i u d
    have hV := mbqcOriginalRecordedFactorAdvance_clean plans hk cap mode step raw angle pauli b i u hu d
    have hCharge : v.charge = 0 := hV.1
    have hOdd : owner k = some i → b k = true → v.clear = 0 := hV.2
    have hAccepted : mbqcOriginalAddressedWordPass owner m (fun j => (D j).accept) k i d := hPass.1
    have hTail : mbqcOriginalAddressedRecordPass owner m (fun j => (D j).accept) i (k+1) h ds := hPass.2
    have hOut := ih (k+1) (by omega) v hCharge ds hTail
    refine ⟨hOut.1,?_⟩
    rintro (hZero | ⟨j,hLower,hUpper,hOwner,hBit⟩)
    · exact hOut.2 (Or.inl (recordedFactorAdvance_zero plans hk cap mode step raw angle pauli b i u hZero d hAccepted))
    · by_cases hAt : j = k
      · subst j
        exact hOut.2 (Or.inl (hOdd hOwner hBit))
      · exact hOut.2 (Or.inr ⟨j,by omega,by omega,hOwner,hBit⟩)

end

end QSampVerif
