import Theorems.Lem_QSampVerif_NativePhysicalSignedComposition

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms
open scoped Classical

noncomputable section

private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Profile (j : ℕ) := Fin j → Bool

/-- Count the marked equatorial inputs that enter the original graph. -/
def nativePhysicalProfileEquatorialCount {j : ℕ} (active : Finset (Fin j)) (p : Profile j) :=
  (active.filter fun a => p a = true).card

/-- Count the marked computational inputs that enter the original graph. -/
def nativePhysicalProfileComputationalCount {j : ℕ} (active : Finset (Fin j)) (p : Profile j) :=
  (active.filter fun a => p a = false).card

/-- The complete marked mode profile sum only charges the inputs
that actually enter the graph. A mode choice at an unused coordinate
has weight one, for either possible mode. -/
theorem nativePhysicalMarkedModeProfile_sum {j : ℕ} (active : Finset (Fin j)) (x y : ℝ) :
    (∑ p : Profile j, x^(nativePhysicalProfileEquatorialCount active p) * y^(nativePhysicalProfileComputationalCount active p)) =
      (x+y)^active.card * (2 : ℝ)^(j-active.card) := by
  let f (a : Fin j) (b : Bool) : ℝ := if a ∈ active then if b then x else y else 1
  have hOuter : (Finset.univ : Finset (Fin j)).filter (fun a => a ∈ active) = active := by
    ext a
    simp
  have hOutside : ((Finset.univ : Finset (Fin j)).filter fun a => a ∉ active).card = j-active.card := by
    rw [show (Finset.univ.filter fun a : Fin j => a ∉ active) = Finset.univ \ active by ext a; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  calc
    _ = ∑ p : Profile j, ∏ a, f a (p a) := by
      apply Finset.sum_congr rfl
      intro p _
      have hBool : (active.filter fun a => ¬ p a = true) = active.filter fun a => p a = false := by
        ext a
        simp only [Finset.mem_filter,Bool.not_eq_true]
      symm
      simp only [f,Finset.prod_ite,hOuter,Finset.prod_const,one_pow,mul_one,hBool,nativePhysicalProfileEquatorialCount,nativePhysicalProfileComputationalCount]
    _ = ∏ a : Fin j, ∑ b : Bool, f a b := (Fintype.prod_sum f).symm
    _ = _ := by
      have hAt (a : Fin j) : (∑ b : Bool, f a b) = if a ∈ active then x+y else 2 := by
        by_cases ha : a ∈ active <;> simp [f,ha]
      simp only [hAt,Finset.prod_ite,Finset.prod_const,hOuter,hOutside]

private theorem markedFrame_count_sqrt {F R : Type*} [Fintype F] [Fintype R]
    {e z eMax zMax j : ℕ} (he : e ≤ eMax) (hz : z ≤ zMax) (hFrame : Fintype.card F ≤ 2^e)
    (mass : Bool → F × Labels e z → R → ℝ) (hMass : ∀ s u r, 0 ≤ mass s u r)
    (hPerFrame : ∀ b : F, (∑ ν, ∑ s : Bool, ∑ r : R, mass s (b,ν) r) ≤ (2 : ℝ)^j) :
    (∑ u : F × Labels e z, Real.sqrt (∑ s : Bool, ∑ r : R, mass s u r)) ≤
      Real.sqrt ((2 : ℝ)^j * ((32 : ℝ)^eMax * (2 : ℝ)^zMax)) := by
  let N := (Fintype.card (F × Labels e z) : ℝ)
  let I := (16 : ℝ)^eMax * (2 : ℝ)^zMax
  let B := (2 : ℝ)^eMax * (2 : ℝ)^j
  let ref (u : F × Labels e z) := ∑ s : Bool, ∑ r : R, mass s u r
  have hNonneg (u : F × Labels e z) : 0 ≤ ref u :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => hMass s u r
  have hCardF : (Fintype.card F : ℝ) ≤ (2 : ℝ)^eMax := by
    exact_mod_cast hFrame.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he)
  have hCardL : (Fintype.card (Labels e z) : ℝ) ≤ (8 : ℝ)^eMax * (2 : ℝ)^zMax := by
    rw [sourcePhaseCharacter_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) he) (pow_le_pow_right₀ (by norm_num) hz)
      (by positivity) (by positivity)
  have hCard : N ≤ I := by
    unfold N I
    rw [Fintype.card_prod,Nat.cast_mul]
    refine (mul_le_mul hCardF hCardL (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_assoc,← mul_pow]
    norm_num
  have hTotal : (∑ u, ref u) ≤ B := by
    unfold B ref
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : F, (2 : ℝ)^j := Finset.sum_le_sum fun b _ => hPerFrame b
      _ = (Fintype.card F : ℝ) * (2 : ℝ)^j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCardF (by positivity)
  have hCS := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : F × Labels e z => zero_le_one) hNonneg
  simp only [Real.sqrt_one,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hCS
  refine hCS.trans ?_
  rw [← Real.sqrt_mul (show 0 ≤ (Fintype.card (F × Labels e z) : ℝ) by positivity)]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul hCard hTotal (Finset.sum_nonneg fun u _ => hNonneg u) (by unfold I; positivity)).trans_eq ?_
  unfold I B
  rw [show (16 : ℝ)^eMax * 2^zMax * (2^eMax * 2^j) = 2^j * ((16^eMax * 2^eMax) * 2^zMax) by ring,
    ← mul_pow]
  norm_num

private theorem profile_pair_weight {F G R : Type*} [Fintype F] [Fintype G] [Fintype R]
    {e z e' z' eMax zMax j : ℕ}
    (he : e ≤ eMax) (hz : z ≤ zMax) (he' : e' ≤ eMax) (hz' : z' ≤ zMax)
    (hF : Fintype.card F ≤ 2^e) (hG : Fintype.card G ≤ 2^e')
    (left : Bool → F × Labels e z → R → ℝ) (right : Bool → G × Labels e' z' → R → ℝ)
    (hL : ∀ s a r, 0 ≤ left s a r) (hR : ∀ s b r, 0 ≤ right s b r)
    (hLMass : ∀ f : F, (∑ ν, ∑ s : Bool, ∑ r : R, left s (f,ν) r) ≤ (2 : ℝ)^j)
    (hRMass : ∀ g : G, (∑ ω, ∑ s : Bool, ∑ r : R, right s (g,ω) r) ≤ (2 : ℝ)^j) :
    (∑ s : Bool, (∑ a, Real.sqrt (∑ r, left s a r)) * ∑ b, Real.sqrt (∑ r, right s b r)) ≤
      (2 : ℝ)^j * ((32 : ℝ)^eMax * (2 : ℝ)^zMax) := by
  let B := (2 : ℝ)^j * ((32 : ℝ)^eMax * (2 : ℝ)^zMax)
  refine (nativePhysicalCrossSignBudget (fun (s : Bool) a => ∑ r, left s a r)
    (fun s b => ∑ r, right s b r) (fun s a => Finset.sum_nonneg fun r _ => hL s a r)
    (fun s b => Finset.sum_nonneg fun r _ => hR s b r)).trans ?_
  have hLeft := markedFrame_count_sqrt he hz hF left hL (j := j) hLMass
  have hRight := markedFrame_count_sqrt he' hz' hG right hR (j := j) hRMass
  calc
    _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul hLeft hRight (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by rw [← sq,Real.sq_sqrt (by unfold B; positivity)]

/-- Sum the normalized original source frame/Fourier arms by their
common marked mode profile. The budget includes the independent
(2^j) reference cost of fixing every marked first reply and every
admitted charged graph frame; unused mode positions have weight one. -/
theorem nativePhysicalCenteredMarkedFrameProfiles {O : Type*} [Fintype O] {j : ℕ}
    (active : Finset (Fin j)) (e z e' z' : Profile j → ℕ)
    (F G Raw : Profile j → Type*) [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] [∀ i, Fintype (Raw i)]
    (he : ∀ i, e i ≤ nativePhysicalProfileEquatorialCount active i) (hz : ∀ i, z i ≤ nativePhysicalProfileComputationalCount active i)
    (he' : ∀ i, e' i ≤ nativePhysicalProfileEquatorialCount active i) (hz' : ∀ i, z' i ≤ nativePhysicalProfileComputationalCount active i)
    (hFrameLeft : ∀ i, Fintype.card (F i) ≤ 2^(e i)) (hFrameRight : ∀ i, Fintype.card (G i) ≤ 2^(e' i))
    (target : O → ℂ)
    (output : Bool → (i : Profile j) → F i × Labels (e i) (z i) → G i × Labels (e' i) (z' i) → Raw i → O → ℂ)
    (left : Bool → (i : Profile j) → F i × Labels (e i) (z i) → Raw i → ℝ)
    (right : Bool → (i : Profile j) → G i × Labels (e' i) (z' i) → Raw i → ℝ)
    (hLeft : ∀ s i a r, 0 ≤ left s i a r) (hRight : ∀ s i b r, 0 ≤ right s i b r)
    (hLeftMass : ∀ i (f : F i), (∑ ν, ∑ s : Bool, ∑ r, left s i (f,ν) r) ≤ (2 : ℝ)^j)
    (hRightMass : ∀ i (g : G i), (∑ ω, ∑ s : Bool, ∑ r, right s i (g,ω) r) ≤ (2 : ℝ)^j)
    (error : ℝ) (hError : 0 ≤ error)
    (hCross : ∀ s i a b r, acceptedL1 (centerAccepted target (output s i a b r)) ≤
      error * Real.sqrt (left s i a r * right s i b r)) :
    let weight (s : Bool) :=
      ∑ i : Profile j, (∑ a, Real.sqrt (∑ r, left s i a r)) * ∑ b, Real.sqrt (∑ r, right s i b r)
    (∑ s : Bool, weight s) ≤ (68 : ℝ)^j ∧
      ∀ s : Bool, acceptedL1 (centerAccepted target (∑ i : Profile j, ∑ a, ∑ b, ∑ r, output s i a b r)) ≤
        error * weight s := by
  intro weight
  constructor
  · unfold weight
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : Profile j, (2 : ℝ)^j * ((32 : ℝ)^(nativePhysicalProfileEquatorialCount active i) * (2 : ℝ)^(nativePhysicalProfileComputationalCount active i)) :=
        Finset.sum_le_sum fun i _ => profile_pair_weight (he i) (hz i) (he' i) (hz' i)
          (hFrameLeft i) (hFrameRight i) (fun s => left s i) (fun s => right s i)
          (fun s => hLeft s i) (fun s => hRight s i) (hLeftMass i) (hRightMass i)
      _ = (2 : ℝ)^j * ((34 : ℝ)^active.card * (2 : ℝ)^(j-active.card)) := by
        rw [← Finset.mul_sum,nativePhysicalMarkedModeProfile_sum]
        norm_num
      _ ≤ (2 : ℝ)^j * (34 : ℝ)^j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hPow : (2 : ℝ)^(j-active.card) ≤ (34 : ℝ)^(j-active.card) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        refine (mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq ?_
        have hCard : active.card ≤ j := (Finset.card_le_univ _).trans_eq (Fintype.card_fin j)
        rw [← pow_add,Nat.add_sub_of_le hCard]
      _ = _ := by rw [← mul_pow]; norm_num
  · intro s
    let rows (i : Profile j) : O → ℂ := ∑ a, ∑ b, ∑ r, output s i a b r
    calc
      _ ≤ ∑ i : Profile j, acceptedL1 (centerAccepted target (rows i)) := by
        change acceptedL1 (centerAccepted target (∑ i : Profile j, rows i)) ≤ _
        simp only [map_sum,acceptedL1,Finset.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ i : Profile j, error * (∑ a, Real.sqrt (∑ r, left s i a r)) *
          (∑ b, Real.sqrt (∑ r, right s i b r)) :=
        Finset.sum_le_sum fun i _ => nativePhysicalCenteredCrossSum_le target (output s i)
          (left s i) (right s i) (hLeft s i) (hRight s i) error hError (hCross s i)
      _ = _ := by
        unfold weight
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

end

end QSampVerif
