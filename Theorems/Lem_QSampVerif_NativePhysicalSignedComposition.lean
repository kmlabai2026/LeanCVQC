import Theorems.Lem_QSampVerif_NativeFactorizableAcceptance
import Theorems.Lem_QSampVerif_SourcePhysicalCoefficientBudget
import Theorems.Lem_QSampVerif_FiniteNativeSignedOutput

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Classical

private theorem centered_sum_le {O I : Type*} [Fintype O]
    (target : O → ℂ) (indices : Finset I) (rows : I → O → ℂ) :
    acceptedL1 (centerAccepted target (∑ i ∈ indices, rows i)) ≤
      ∑ i ∈ indices, acceptedL1 (centerAccepted target (rows i)) := by
  simp only [map_sum, acceptedL1, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _

/-- The two source families on a signed cross term can have different
rectangular operators and Fourier labels. Sum over their common raw records
while retaining both individual reference budgets. -/
theorem nativePhysicalCenteredCrossSum_le {O I J R : Type*}
    [Fintype O] [Fintype I] [Fintype J] [Fintype R]
    (target : O → ℂ) (output : I → J → R → O → ℂ)
    (left : I → R → ℝ) (right : J → R → ℝ)
    (hLeft : ∀ i r, 0 ≤ left i r) (hRight : ∀ j r, 0 ≤ right j r)
    (error : ℝ) (hError : 0 ≤ error)
    (hCross : ∀ i j r, acceptedL1 (centerAccepted target (output i j r)) ≤
      error * Real.sqrt (left i r * right j r)) :
    acceptedL1 (centerAccepted target (∑ i, ∑ j, ∑ r, output i j r)) ≤
      error * (∑ i, Real.sqrt (∑ r, left i r)) * (∑ j, Real.sqrt (∑ r, right j r)) := by
  calc
    _ ≤ ∑ i, ∑ j, ∑ r, acceptedL1 (centerAccepted target (output i j r)) := by
      refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (centered_sum_le target _ _).trans (Finset.sum_le_sum fun j _ => centered_sum_le target _ _)
    _ ≤ ∑ i, ∑ j, error * (Real.sqrt (∑ r, left i r) * Real.sqrt (∑ r, right j r)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (Finset.sum_le_sum fun r _ => hCross i j r).trans ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hError
      simpa only [Real.sqrt_mul (hLeft i _)] using
        Real.sum_sqrt_mul_sqrt_le Finset.univ (hLeft i) (hRight j)
    _ = _ := by
      rw [Finset.mul_sum (s := (Finset.univ : Finset I)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- Refining by a common raw sign keeps the product of the two Fourier
reference budgets, even when their label types differ. -/
theorem nativePhysicalCrossSignBudget {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (left : S → I → ℝ) (right : S → J → ℝ)
    (hLeft : ∀ s i, 0 ≤ left s i) (hRight : ∀ s j, 0 ≤ right s j) :
    (∑ s, (∑ i, Real.sqrt (left s i)) * (∑ j, Real.sqrt (right s j))) ≤
      (∑ i, Real.sqrt (∑ s, left s i)) * (∑ j, Real.sqrt (∑ s, right s j)) := by
  calc
    _ = ∑ i, ∑ j, ∑ s, Real.sqrt (left s i) * Real.sqrt (right s j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset J))]
      calc
        _ = ∑ j, ∑ i, ∑ s, Real.sqrt (left s i) * Real.sqrt (right s j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ i, ∑ j, Real.sqrt (∑ s, left s i) * Real.sqrt (∑ s, right s j) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Real.sum_sqrt_mul_sqrt_le Finset.univ (fun s => hLeft s i) (fun s => hRight s j)
    _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]

abbrev SourcePhysicalFourierIndex (j : ℕ) :=
  Σ a : Finset (Fin j), (Fin a.card → Bool) × SourcePhysicalTypeLabels a

/-- The two normalized Fourier families share only the raw sign
refinement. The complete type and character choices cost at most
`50^j` in the signed cross term. -/
theorem nativePhysicalFourierCrossSignBudget (j : ℕ)
    (left right : Bool → SourcePhysicalFourierIndex j → ℝ)
    (hLeft : ∀ s i, 0 ≤ left s i) (hRight : ∀ s i, 0 ≤ right s i)
    (hLeftMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, left s ⟨a,v,χ⟩) ≤ 1)
    (hRightMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, right s ⟨a,v,χ⟩) ≤ 1) :
    (∑ s, (∑ i, Real.sqrt (left s i)) * (∑ i, Real.sqrt (right s i))) ≤ (50 : ℝ)^j := by
  let length (mass : Bool → SourcePhysicalFourierIndex j → ℝ) := ∑ i, Real.sqrt (∑ s, mass s i)
  have hSquare (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (hNonneg : ∀ s i, 0 ≤ mass s i)
      (hMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
        (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, mass s ⟨a,v,χ⟩) ≤ 1) :
      length mass ^ 2 ≤ (50 : ℝ)^j := by
    unfold length
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    let ref (a : Finset (Fin j)) (v : Fin a.card → Bool) (χ : SourcePhysicalTypeLabels a) :=
      ∑ s, mass s ⟨a,v,χ⟩
    have hRef (a) (v) (χ) : 0 ≤ ref a v χ := Finset.sum_nonneg fun s _ => hNonneg s ⟨a,v,χ⟩
    have hBudget := sourcePhysicalTypeCoefficientBudget ref hRef hMass
    simpa only [Fintype.sum_prod_type, ref] using hBudget
  refine (nativePhysicalCrossSignBudget left right hLeft hRight).trans ?_
  change length left * length right ≤ _
  nlinarith [hSquare left hLeft hLeftMass, hSquare right hRight hRightMass,
    sq_nonneg (length left-length right)]

/-- Fixing the first reply at each marked site costs at most `2^j` in
the reference budget. The two Fourier arms share this same factor. -/
theorem nativePhysicalFourierCrossSignBudget_fixedReplies (j : ℕ)
    (left right : Bool → SourcePhysicalFourierIndex j → ℝ)
    (hLeft : ∀ s i, 0 ≤ left s i) (hRight : ∀ s i, 0 ≤ right s i)
    (hLeftMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, left s ⟨a,v,χ⟩) ≤ (2 : ℝ)^j)
    (hRightMass : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, right s ⟨a,v,χ⟩) ≤ (2 : ℝ)^j) :
    (∑ s, (∑ i, Real.sqrt (left s i)) * (∑ i, Real.sqrt (right s i))) ≤ (100 : ℝ)^j := by
  let n := (2 : ℝ)^j
  have hn : 0 < n := by unfold n; positivity
  let normalize (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (s : Bool) (i : SourcePhysicalFourierIndex j) := mass s i / n
  have hMass (mass : Bool → SourcePhysicalFourierIndex j → ℝ)
      (bound : ∀ (a : Finset (Fin j)) (v : Fin a.card → Bool),
        (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, mass s ⟨a,v,χ⟩) ≤ n)
      (a : Finset (Fin j)) (v : Fin a.card → Bool) :
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, normalize mass s ⟨a,v,χ⟩) ≤ 1 := by
    simp only [normalize,← Finset.sum_div]
    exact (div_le_one₀ hn).mpr (bound a v)
  have hBudget := nativePhysicalFourierCrossSignBudget j (normalize left) (normalize right)
    (fun s i => div_nonneg (hLeft s i) hn.le) (fun s i => div_nonneg (hRight s i) hn.le)
    (hMass left hLeftMass) (hMass right hRightMass)
  have hSqrt (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (s : Bool) (i : SourcePhysicalFourierIndex j) :
      Real.sqrt (mass s i) = Real.sqrt n * Real.sqrt (normalize mass s i) := by
    rw [← Real.sqrt_mul hn.le]
    apply congrArg Real.sqrt
    unfold normalize
    field_simp [hn.ne']
  have hSum (mass : Bool → SourcePhysicalFourierIndex j → ℝ) (s : Bool) :
      (∑ i, Real.sqrt (mass s i)) = Real.sqrt n * ∑ i, Real.sqrt (normalize mass s i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hSqrt mass s i
  calc
    _ = n * ∑ s, (∑ i, Real.sqrt (normalize left s i)) * (∑ i, Real.sqrt (normalize right s i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hSum left s, hSum right s]
      calc
        _ = (Real.sqrt n)^2 * ((∑ i, Real.sqrt (normalize left s i)) * ∑ i, Real.sqrt (normalize right s i)) := by ring
        _ = _ := by rw [Real.sq_sqrt hn.le]
    _ ≤ n * (50 : ℝ)^j := mul_le_mul_of_nonneg_left hBudget hn.le
    _ = _ := by unfold n; rw [← mul_pow]; norm_num

private theorem centered_smul {O : Type*} [Fintype O] (target output : O → ℂ) (c : ℂ) :
    acceptedL1 (centerAccepted target (c • output)) = ‖c‖ * acceptedL1 (centerAccepted target output) := by
  simp only [map_smul, acceptedL1, Pi.smul_apply, norm_smul, Finset.mul_sum]

/-- The conjugated source sector has the same centered error for the
real compiled output law. -/
theorem nativePhysicalCentered_conjugation {O : Type*} [Fintype O] (target : O → ℝ) (Y : O → ℂ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => star (Y o))) =
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  have hSum : (∑ o, star (Y o)) = star (∑ o, Y o) :=
    (map_sum (starRingEnd ℂ) Y Finset.univ).symm
  unfold acceptedL1 centerAccepted
  simp only [LinearMap.coe_mk,AddHom.coe_mk,hSum]
  apply Finset.sum_congr rfl
  intro o _
  have hReal : star (target o : ℂ) = (target o : ℂ) := Complex.conj_ofReal _
  calc
    _ = ‖star (Y o-(target o : ℂ)*(∑ i, Y i))‖ := by rw [star_sub,star_mul,hReal]
    _ = _ := by rw [norm_star,mul_comm (target o : ℂ)]

/-- The padded minority weight can be applied inside a raw-record sum
in either orientation sector without increasing its centered error. -/
theorem nativePhysicalCentered_phase_le {O : Type*} [Fintype O] (target : O → ℝ) (Y : O → ℂ)
    (b : Bool) (p : ℂ) (hp : ‖p‖ ≤ 1) :
    let Z := if b then fun o => star (Y o) else Y
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (p • Z)) ≤
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  intro Z
  have hZ : acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Z) =
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
    cases b
    · rfl
    · exact nativePhysicalCentered_conjugation target Y
  rw [centered_smul, hZ]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) hp

/-- Sum the centered physical contributions of the canonical marked
families, including the original truth choices, nine-bit answer words,
majority choice and padded Pauli tape. The phase can depend on the
raw orientation sign group. -/
theorem nativePhysicalCanonicalCentered_le {O : Type*} [Fintype O]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℂ)
    (output : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → O → ℂ)
    (phase : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℂ)
    (weight : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℝ)
    (hPhase : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign, ‖phase j T f b q truth answers sign‖ ≤ 1)
    (hWeight : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers, (∑ sign : Bool, weight j T f b q truth answers sign) ≤ (100 : ℝ)^j)
    (hOutput : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j → ∀ f b q truth answers sign,
      acceptedL1 (centerAccepted target (output j T f b q truth answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight j T f b q truth answers sign) :
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    let Y := ∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
            ∑ sign : Bool, phase j T f b q truth answers sign • output j T f b q truth answers sign
    acceptedL1 (centerAccepted target Y) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro scale Y
  let error := 4*(16 : ℝ)^d*nativeFactorizableError J M distance h
  have hError : 0 ≤ error := by
    exact mul_nonneg (by positivity) (nativeFactorizableError_nonneg J M distance h)
  have hScale : 0 ≤ scale := by unfold scale; positivity
  let total := ∑ j ∈ Finset.range d, scale *
    ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
      ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
        |∏ i : ↥T, sourceDefectCoefficient (f i)| * ∑ sign : Bool, weight j T f b q truth answers sign
  have hTerm (j : ℕ) (hj : j < d) (T : Finset (Fin K)) (hT : T.card = j)
      (f : ↥T → SourceDefectFamily) (b : Bool)
      (q : Fin t → Fin 4) (truth : Fin j → Bool) (answers : Fin j → Qubits 9) (sign : Bool) :
      acceptedL1 (centerAccepted target (phase j T f b q truth answers sign • output j T f b q truth answers sign)) ≤
        error * weight j T f b q truth answers sign := by
    rw [centered_smul]
    refine (mul_le_mul_of_nonneg_right (hPhase j hj T hT f b q truth answers sign) ?_).trans ?_
    · unfold acceptedL1
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · simpa only [one_mul] using hOutput j hj T hT f b q truth answers sign
  have hCombined : acceptedL1 (centerAccepted target Y) ≤ total * error := by
    simp only [total, Finset.sum_mul, mul_assoc, Finset.sum_mul]
    refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [centered_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hScale]
    apply mul_le_mul_of_nonneg_left _ hScale
    refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun truth _ => ?_)
    refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun answers _ => ?_)
    refine (centered_sum_le target _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [centered_smul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (centered_sum_le target _ _).trans (Finset.sum_le_sum fun sign _ =>
      (hTerm j (Finset.mem_range.mp hj) T (Finset.mem_powersetCard.mp hT).2 f b q truth answers sign).trans_eq (mul_comm _ _))
  have hTotal : total ≤ (2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j) :=
    sourcePhysicalCanonicalFamilyCoefficientBudget K d t weight hWeight
  refine hCombined.trans ((mul_le_mul_of_nonneg_right hTotal hError).trans_eq ?_)
  unfold error
  ring

/-- The real signed output retains all pairs of Fourier arms on each
common raw record. Each arm is bounded using its own reference mass
for each equatorial choice and fixed marked reply word. -/
theorem nativePhysicalCanonicalFourierCentered_le {O : Type*} [Fintype O]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℝ)
    {R : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → Type*}
    [∀ j T f b q truth answers s, Fintype (R j T f b q truth answers s)]
    (phase : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℂ)
    (output : (j : ℕ) → (T : Finset (Fin K)) → (f : ↥T → SourceDefectFamily) → (b : Bool) →
      (q : Fin t → Fin 4) → (truth : Fin j → Bool) → (answers : Fin j → Qubits 9) → (sign : Bool) →
        SourcePhysicalFourierIndex j → SourcePhysicalFourierIndex j → R j T f b q truth answers sign → O → ℂ)
    (left right : (j : ℕ) → (T : Finset (Fin K)) → (f : ↥T → SourceDefectFamily) → (b : Bool) →
      (q : Fin t → Fin 4) → (truth : Fin j → Bool) → (answers : Fin j → Qubits 9) → (sign : Bool) →
        SourcePhysicalFourierIndex j → R j T f b q truth answers sign → ℝ)
    (hPhase : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign, ‖phase j T f b q truth answers sign‖ ≤ 1)
    (hLeft : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign i r, 0 ≤ left j T f b q truth answers sign i r)
    (hRight : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers sign i r, 0 ≤ right j T f b q truth answers sign i r)
    (hLeftMass : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, ∑ r, left j T f b q truth answers s ⟨a,v,χ⟩ r) ≤ (2 : ℝ)^j)
    (hRightMass : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers (a : Finset (Fin j)) (v : Fin a.card → Bool),
      (∑ χ : SourcePhysicalTypeLabels a, ∑ s : Bool, ∑ r, right j T f b q truth answers s ⟨a,v,χ⟩ r) ≤ (2 : ℝ)^j)
    (hOutput : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j → ∀ f b q truth answers s i k r,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (output j T f b q truth answers s i k r)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*
          Real.sqrt (left j T f b q truth answers s i r * right j T f b q truth answers s k r)) :
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    let Y := ∑ j ∈ Finset.range d, (scale : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) •
            ∑ s : Bool, phase j T f b q truth answers s • ∑ i, ∑ k, ∑ r, output j T f b q truth answers s i k r
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Y o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro scale Y
  let weight j T f b q truth answers s :=
    (∑ i, Real.sqrt (∑ r, left j T f b q truth answers s i r)) *
    (∑ k, Real.sqrt (∑ r, right j T f b q truth answers s k r))
  refine (acceptedL1_centerAccepted_ofReal_re_le target Y).trans ?_
  apply nativePhysicalCanonicalCentered_le K d t J M distance h (fun o => (target o : ℂ))
    (fun j T f b q truth answers s => ∑ i, ∑ k, ∑ r, output j T f b q truth answers s i k r) phase weight hPhase
  · intro j hj T hT f b q truth answers
    exact nativePhysicalFourierCrossSignBudget_fixedReplies j
      (fun s i => ∑ r, left j T f b q truth answers s i r)
      (fun s i => ∑ r, right j T f b q truth answers s i r)
      (fun s i => Finset.sum_nonneg fun r _ => hLeft j hj T hT f b q truth answers s i r)
      (fun s i => Finset.sum_nonneg fun r _ => hRight j hj T hT f b q truth answers s i r)
      (hLeftMass j hj T hT f b q truth answers) (hRightMass j hj T hT f b q truth answers)
  · intro j hj T hT f b q truth answers s
    have hError : 0 ≤ 4*(16 : ℝ)^d*nativeFactorizableError J M distance h :=
      mul_nonneg (by positivity) (nativeFactorizableError_nonneg J M distance h)
    simpa only [weight,mul_assoc] using nativePhysicalCenteredCrossSum_le (fun o => (target o : ℂ))
      (output j T f b q truth answers s) (left j T f b q truth answers s) (right j T f b q truth answers s)
      (hLeft j hj T hT f b q truth answers s) (hRight j hj T hT f b q truth answers s) _ hError
      (hOutput j hj T hT f b q truth answers s)

end QSampVerif
