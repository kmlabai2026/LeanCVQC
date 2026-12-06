import Theorems.Lem_QSampVerif_NativeFourOriginalRosterBudget
import Theorems.Lem_QSampVerif_NativeFourOriginalClearMass

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9700

namespace QSampVerif.Distillation

open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev Cut (d n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((Order d).take k)

/-- The clear factors at an original Four roster cut. Every job
occupies its actual live word chart, including jobs of other widths. -/
abbrev FourOriginalRosterClear {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (Word (width j))) (s : Fin jobs → ℂ) (k : ℕ) :=
  ∀ j, Cut d (width j) (pattern j) (V j) (s j) (fourOriginalRosterProgress d k j)

namespace FourOriginalRosterClear

variable {jobs d : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ} {k : ℕ}

/-- The joint clear norm weight leaves the ciphertext reference in a
separate register throughout the original roster. -/
noncomputable def weight (F : FourOriginalRosterClear d width pattern V s k) : ℝ :=
  ∏ j : Fin jobs, (F j).weight

theorem weight_nonneg (F : FourOriginalRosterClear d width pattern V s k) : 0 ≤ F.weight :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => vectorWeight_nonneg _

/-- Place the current plaintext factors under their current physical
keys, beside the unchanged reference. -/
noncomputable def padded (F : FourOriginalRosterClear d width pattern V s k)
    (key : ∀ j, FourOriginalTreeKeys d (width j) (fourOriginalRosterProgress d k j))
    {S : Type*} (aux : S → ℂ) : FourOriginalRosterWords d width k × S → ℂ :=
  fun x => (∏ j : Fin jobs, (F j).padded (key j) (fun _ : Unit => 1) (x.1 j,())) * aux x.2

/-- A literal global round advances exactly its original job. The
other clear factors keep their addresses and all previous reports. -/
noncomputable def advance (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(Order d).length) (q : Key (3*width (fourOriginalRosterJob hk)))
    (y : Word (3*width (fourOriginalRosterJob hk))) : FourOriginalRosterClear d width pattern V s (k+1) :=
  let j := fourOriginalRosterJob hk
  let r := k%(Order d).length
  let e := Cut d (width j) (pattern j) (V j) (s j)
  let Z := cast (congrArg e (fourOriginalRosterProgress_current hk)) (F j)
  let active := cast (congrArg e (fourOriginalRosterProgress_next hk).symm)
    (fourOriginalClearAdvance (pattern j) (V j) (s j) r Z q y)
  fun i => if h : i = j then h.symm ▸ active else
    cast (congrArg (Cut d (width i) (pattern i) (V i) (s i)) (fourOriginalRosterProgress_away hk i h).symm) (F i)

private theorem weight_cast {n : ℕ} {p : Fin n → Bool} {W : AddSubgroup (Word n)} {c : ℂ}
    {a b : ℕ} (h : a = b) (F : Cut d n p W c a) :
    (cast (congrArg (Cut d n p W c) h) F).weight = F.weight := by
  subst b
  rfl

theorem advance_weight_active (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(Order d).length) (q : Key (3*width (fourOriginalRosterJob hk)))
    (y : Word (3*width (fourOriginalRosterJob hk))) :
    let j := fourOriginalRosterJob hk
    let e := Cut d (width j) (pattern j) (V j) (s j)
    let Z := cast (congrArg e (fourOriginalRosterProgress_current hk)) (F j)
    ((F.advance hk q y) j).weight =
      (fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(Order d).length) Z q y).weight := by
  simp only [advance,dif_pos rfl]
  exact weight_cast (d := d) (fourOriginalRosterProgress_next hk).symm _

theorem advance_weight_away (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(Order d).length) (q : Key (3*width (fourOriginalRosterJob hk)))
    (y : Word (3*width (fourOriginalRosterJob hk))) (i : Fin jobs) (hi : i ≠ fourOriginalRosterJob hk) :
    ((F.advance hk q y) i).weight = (F i).weight := by
  simp only [advance,dif_neg hi]
  exact weight_cast (d := d) (fourOriginalRosterProgress_away hk i hi).symm (F i)

/-- The accepted clear refinements of the actual mixed-width roster
spend at most the incoming joint plaintext weight. -/
theorem advance_weight_sum_le (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(Order d).length) (hs : s (fourOriginalRosterJob hk) ≠ 0)
    (q : Key (3*width (fourOriginalRosterJob hk))) :
    (∑ y : Word (3*width (fourOriginalRosterJob hk)), (F.advance hk q y).weight) ≤ F.weight := by
  let j := fourOriginalRosterJob hk
  let e := Cut d (width j) (pattern j) (V j) (s j)
  let Z := cast (congrArg e (fourOriginalRosterProgress_current hk)) (F j)
  let rest := ∏ i : {i : Fin jobs // i ≠ j}, (F i.val).weight
  have hRest : 0 ≤ rest := Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun _ _ => vectorWeight_nonneg _
  have hStep (y : Word (3*width j)) : (F.advance hk q y).weight =
      (fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(Order d).length) Z q y).weight * rest := by
    unfold weight
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j,F.advance_weight_active hk q y]
    congr 1
    exact Finset.prod_congr rfl fun i _ => F.advance_weight_away hk q y i.val i.property
  rw [show F.weight = (F j).weight * rest from Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [hStep,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((fourOriginalClearAdvance_weight_sum_le hs (fourOriginalRosterNodeRange hk) Z q).trans_eq
      (weight_cast (fourOriginalRosterProgress_current hk) (F j))) hRest

private theorem support_cast {n : ℕ} {p : Fin n → Bool} {W : AddSubgroup (Word n)} {c : ℂ}
    {a b : ℕ} (h : a = b) (F : Cut d n p W c a) (fault : Fin (4^d) → Bool) :
    (cast (congrArg (Cut d n p W c) h) F).SupportBound fault ↔ F.SupportBound fault := by
  subst b
  rfl

/-- Transport both support words through the same chronological chart. -/
theorem bad_cast_eq {n : ℕ} {p : Fin n → Bool} {W W' : AddSubgroup (Word n)} {c c' : ℂ}
    {a b : ℕ} (h : a = b) (F : Cut d n p W c a) (F' : Cut d n p W' c' a) (hBad : F.bad = F'.bad) :
    (cast (congrArg (Cut d n p W c) h) F).bad = (cast (congrArg (Cut d n p W' c') h) F').bad := by
  subst b
  exact hBad

/-- The surviving fault marks do not depend on any clear refinement
or Pauli label of a native Four roster step. -/
theorem advance_bad_eq {V' : ∀ j, AddSubgroup (Word (width j))} {s' : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (hk : k < jobs*(Order d).length) (q q' : Key (3*width (fourOriginalRosterJob hk)))
    (y y' : Word (3*width (fourOriginalRosterJob hk))) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    ∀ i, (F.advance hk q y i).bad = (F'.advance hk q' y' i).bad := by
  intro i
  by_cases hi : i = fourOriginalRosterJob hk
  · subst i
    simp only [advance,dif_pos rfl]
    apply bad_cast_eq (d := d) (fourOriginalRosterProgress_next hk).symm
    apply fourOriginalClearAdvance_bad_eq
    exact bad_cast_eq (d := d) (fourOriginalRosterProgress_current hk) _ _ (hBad _)
  · simp only [advance,dif_neg hi]
    exact bad_cast_eq (d := d) (fourOriginalRosterProgress_away hk i hi).symm _ _ (hBad i)

/-- The original leaf-fault bound is preserved on every job at every
physical round of the mixed-width roster. -/
theorem advance_support (F : FourOriginalRosterClear d width pattern V s k)
    (hk : k < jobs*(Order d).length) (q : Key (3*width (fourOriginalRosterJob hk)))
    (y : Word (3*width (fourOriginalRosterJob hk))) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) : ∀ j, ((F.advance hk q y) j).SupportBound (fault j) := by
  intro j
  by_cases hj : j = fourOriginalRosterJob hk
  · subst j
    simp only [advance,dif_pos rfl]
    exact (support_cast (d := d) (fourOriginalRosterProgress_next hk).symm _ _).2
      (fourOriginalClearAdvance_support (fourOriginalRosterNodeRange hk) _ q y _
        ((support_cast (d := d) (fourOriginalRosterProgress_current hk) (F _) _).2 (hF _)))
  · simp only [advance,dif_neg hj]
    exact (support_cast (d := d) (fourOriginalRosterProgress_away hk j hj).symm (F j) _).2 (hF j)

end FourOriginalRosterClear

end QSampVerif.Distillation
