import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts
import Theorems.Lem_QSampVerif_MBQCCopyRoundIndex

set_option autoImplicit false

namespace QSampVerif

open scoped Classical

private def sourceCopySizes (plans : List MBQCCopyPlan) : List ℕ :=
  (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices

/-- Locate a retained source vertex in the same consecutive copy blocks
used by the compiled verifier. An unused slot returns the roster length. -/
def mbqcSourceCopyOwner (plans : List MBQCCopyPlan) (slot : ℕ) : ℕ :=
  (mbqcCopyAtRound (sourceCopySizes plans) slot).1

private theorem copyAtRound_index {sizes : List ℕ} (i : ℕ) (hi : i < sizes.length) (s : ℕ) (h : s < sizes[i]) :
    mbqcCopyAtRound sizes ((sizes.take i).sum+s) = (i,s) := by
  induction sizes generalizing i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero =>
      change s < n at h
      simp only [List.take_zero,List.sum_nil,zero_add]
      rw [mbqcCopyAtRound,if_pos h]
    | succ i =>
      have hi' : i < ns.length := by simpa using hi
      have hiS : s < ns[i] := by simpa using h
      change mbqcCopyAtRound (n::ns) (n+(ns.take i).sum+s) = (i+1,s)
      have hN : ¬ n+(ns.take i).sum+s < n := by omega
      rw [mbqcCopyAtRound,if_neg hN,show n+(ns.take i).sum+s-n = (ns.take i).sum+s by omega,ih i hi' hiS]

/-- Every vertex used by a compiled copy maps back to that exact copy.
This is the same offset and column-major ordering used for initial pads
and for the chronological retained preparation bank. -/
theorem mbqcSourceCopyOwner_copy (plans : List MBQCCopyPlan) (i : Fin plans.length) (row col : ℕ)
    (hr : row < plans[i].shape.rows) (hc : col < plans[i].shape.columns) :
    mbqcSourceCopyOwner plans (mbqcPlanVertices (plans.take i.val)+col*plans[i].shape.rows+row) = i.val := by
  let sizes := sourceCopySizes plans
  have hi : i.val < sizes.length := by simp [sizes,sourceCopySizes,i.isLt]
  have hSize : sizes[i.val] = plans[i].shape.columns * plans[i].shape.rows := by
    simp only [sizes,sourceCopySizes,List.getElem_map,MBQCDimensions.vertices,MBQCCopyPlan.dimensions]
    rfl
  have hLocal : col*plans[i].shape.rows+row < sizes[i.val] := by
    rw [hSize]
    calc
      _ < (col+1)*plans[i].shape.rows := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ plans[i].shape.columns*plans[i].shape.rows := Nat.mul_le_mul_right _ (by omega)
  have hOffset : mbqcPlanVertices (plans.take i.val) = (sizes.take i.val).sum := by
    simp only [mbqcPlanVertices,sizes,sourceCopySizes,List.map_take]
  unfold mbqcSourceCopyOwner
  rw [hOffset,add_assoc,copyAtRound_index i.val hi _ hLocal]

/-- Source defects affect just the copies containing one of their used
vertices. Padding vertices after the copy roster add no faulty copy. -/
def mbqcTouchedCopies {K : ℕ} (plans : List MBQCCopyPlan) (defects : Finset (Fin K)) : Finset (Fin plans.length) :=
  Finset.univ.filter fun i => ∃ v ∈ defects, mbqcSourceCopyOwner plans v.val = i.val

theorem mbqcTouchedCopies_card_le {K : ℕ} (plans : List MBQCCopyPlan) (defects : Finset (Fin K)) :
    (mbqcTouchedCopies plans defects).card ≤ defects.card := by
  have hImage : (mbqcTouchedCopies plans defects).image Fin.val ⊆
      defects.image (fun v => mbqcSourceCopyOwner plans v.val) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,hv,hvJ⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨v,hv,hvJ⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card hImage).trans Finset.card_image_le

/-- An unaffected copy's actual local vertex coordinates never select a
marked source defect. -/
theorem mbqcTouchedCopies_unaffected {K : ℕ} (plans : List MBQCCopyPlan) (defects : Finset (Fin K))
    (i : Fin plans.length) (hSafe : i ∉ mbqcTouchedCopies plans defects) (row col : ℕ)
    (hr : row < plans[i].shape.rows) (hc : col < plans[i].shape.columns) (v : Fin K)
    (hV : v.val = mbqcPlanVertices (plans.take i.val)+col*plans[i].shape.rows+row) : v ∉ defects := by
  intro hv
  apply hSafe
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨v,hv,by rw [hV,mbqcSourceCopyOwner_copy plans i row col hr hc]⟩⟩

/-- The actual vertices of a raw copy inject into its ordered retained
source slots. Unused tail slots lie outside this layout. -/
def mbqcCopySourceSlot {K : ℕ} (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K)
    (i : Fin plans.length) (row : Fin plans[i].shape.rows) (col : Fin plans[i].shape.columns) : Fin K :=
  ⟨MBQCCopyLayout.vertexIndex plans[i].shape.rows row.val col.val (mbqcPlanVertices (plans.take i.val)), by
    apply (MBQCCopyLayout.vertexIndex_lt row.isLt col.isLt).trans_le
    apply le_trans _ hFit
    let sizes := sourceCopySizes plans
    have hi : i.val < sizes.length := by simp [sizes,sourceCopySizes,i.isLt]
    have hTake : mbqcPlanVertices (plans.take i.val) = (sizes.take i.val).sum := by
      simp only [mbqcPlanVertices,sizes,sourceCopySizes,List.map_take]
    have hSize : sizes[i.val] = plans[i].shape.columns*plans[i].shape.rows := by
      simp only [sizes,sourceCopySizes,List.getElem_map,MBQCDimensions.vertices,MBQCCopyPlan.dimensions]
      rfl
    change _ ≤ sizes.sum
    rw [hTake,← hSize,← List.sum_singleton (x := sizes[i.val]),← List.sum_append,← List.take_succ_eq_append_getElem hi]
    have hWhole : sizes.sum = (sizes.take (i.val+1)).sum + (sizes.drop (i.val+1)).sum := by
      rw [← List.sum_append,List.take_append_drop]
    omega⟩

/-- The complete local input of an unaffected copy agrees with its
original input, by the compiled source slot order. -/
theorem mbqcCopySourceSlot_agrees {K : ℕ} {T : Type*} (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K)
    (defects : Finset (Fin K)) (ideal actual : Fin K → T) (hAgree : ∀ v ∉ defects, actual v = ideal v)
    (i : Fin plans.length) (hSafe : i ∉ mbqcTouchedCopies plans defects) :
    (fun row col => actual (mbqcCopySourceSlot plans hFit i row col)) =
      fun row col => ideal (mbqcCopySourceSlot plans hFit i row col) := by
  funext row col
  apply hAgree
  exact mbqcTouchedCopies_unaffected plans defects i hSafe row.val col.val row.isLt col.isLt _ rfl

end QSampVerif
