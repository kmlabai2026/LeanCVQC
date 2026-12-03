import Theorems.Lem_QSampVerif_HNNativeBasisMeasurement
import Theorems.Lem_QSampVerif_HNNativeSeedEffects

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- Rotations on distinct wires multiply their local coefficients and preserve
the unaddressed basis bits. This computes the full product-basis amplitude. -/
theorem rotations_single {n r : ℕ} (e : Fin r ↪ Fin n) (U : Fin r → Matrix Bool Bool ℂ)
    (w : List (Fin r)) (hw : w.Nodup) (y x : Qubits n) :
    w.foldl (fun φ i => apply1 (U i) (e i) φ) (Pi.single y 1) x =
      if ∀ j, (¬∃ i ∈ w, e i = j) → x j = y j then
        ∏ i ∈ w.toFinset, U i (x (e i)) (y (e i))
      else 0 := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    change (Pi.single y 1 : QState n) x = _
    have hx : (∀ j, (¬∃ i ∈ ([] : List (Fin r)), e i = j) → x j = y j) ↔ x = y := by
      simp [funext_iff]
    rw [if_congr hx rfl rfl]
    by_cases he : x = y
    · subst x
      simp
    · simp [Pi.single, Function.update_of_ne he, he]
  | append_singleton w i ih =>
    have hParts := List.nodup_append.mp hw
    have hi : i ∉ w := fun h => hParts.2.2 i h i List.mem_cons_self rfl
    let u := Function.update x (e i) (y (e i))
    let old := w.foldl (fun φ a => apply1 (U a) (e a) φ) (Pi.single y (1 : ℂ))
    let p (x : Qubits n) := ∀ j, (¬∃ a ∈ w, e a = j) → x j = y j
    let q := ∀ j, (¬∃ a ∈ w ++ [i], e a = j) → x j = y j
    have hOff : ¬∃ a ∈ w, e a = e i := by
      rintro ⟨a, ha, he⟩
      exact hi (e.injective he ▸ ha)
    have hGood : p u ↔ q := by
      constructor
      · intro hu j hj
        have hne : j ≠ e i := fun he => hj ⟨i, by simp, he.symm⟩
        have hRest : ¬∃ a ∈ w, e a = j := fun ⟨a, ha, he⟩ => hj ⟨a, List.mem_append_left _ ha, he⟩
        exact (Function.update_of_ne hne (y (e i)) x).symm.trans (hu j hRest)
      · intro hx j hj
        by_cases he : j = e i
        · subst j
          exact Function.update_self ..
        · change Function.update x (e i) (y (e i)) j = y j
          rw [Function.update_of_ne he]
          refine hx j ?_
          rintro ⟨a, ha, hEq⟩
          rcases List.mem_append.mp ha with ha | ha
          · exact hj ⟨a, ha, hEq⟩
          · obtain rfl := List.mem_singleton.mp ha
            exact he hEq.symm
    have hAlt (z : Bool) (hz : z ≠ y (e i)) : ¬p (Function.update x (e i) z) := by
      intro h
      exact hz ((Function.update_self ..).symm.trans (h (e i) hOff))
    have hProd :
        (∏ j ∈ w.toFinset, U j (u (e j)) (y (e j))) =
          ∏ j ∈ w.toFinset, U j (x (e j)) (y (e j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have h : e j ≠ e i := fun he => hi ((e.injective he) ▸ List.mem_toFinset.mp hj)
      rw [show u (e j) = x (e j) from Function.update_of_ne h _ _]
    have hSet : (w ++ [i]).toFinset = insert i w.toFinset := by
      ext j
      simp
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change apply1 (U i) (e i) old x = _
    unfold apply1
    rw [Finset.sum_eq_single (y (e i))]
    · have hOld := ih hParts.1 u
      change old u = if p u then _ else _ at hOld
      rw [hOld, hSet, Finset.prod_insert (by simpa using hi)]
      by_cases hx : q
      · rw [if_pos (hGood.mpr hx), hProd, if_pos hx]
      · rw [if_neg (fun hp => hx (hGood.mp hp)), mul_zero, if_neg hx]
    · intro z _ hz
      have hOld := ih hParts.1 (Function.update x (e i) z)
      change old (Function.update x (e i) z) = if p (Function.update x (e i) z) then _ else _ at hOld
      rw [hOld, if_neg (hAlt z hz), mul_zero]
    · simp

/-- The actual native mixed-basis rotation is the tensor product of its
nine measured rows, conditioned on the spectator bits agreeing. -/
theorem rotatedBasis_single {m : ℕ} (L : BasisLayout m) (b : Basis 9) (y x : Qubits m) :
    rotatedBasis L b (Pi.single y 1) x =
      if ∀ j, (¬∃ i, L.data i = j) → x j = y j then
        ∏ i : Fin 9, bobLocalMeasurement (axes b i) (x (L.data i)) (y (L.data i))
      else 0 := by
  rw [rotatedBasis, rotations_single L.data (fun i => bobLocalMeasurement (axes b i)) _
    (List.nodup_finRange _) y x]
  have hPred : (∀ j, (¬∃ i ∈ List.finRange 9, L.data i = j) → x j = y j) ↔
      ∀ j, (¬∃ i, L.data i = j) → x j = y j := by
    simp only [List.mem_finRange, true_and]
  have hSet : (List.finRange 9).toFinset = Finset.univ := by ext i; simp
  exact if_congr hPred (by rw [hSet]) rfl

/-- The coefficient of the clean-input native measurement circuit, including
the exact equality of copied reports and measured data labels. -/
theorem basisCircuit_seed_entry {k n : ℕ} (hk : k ≤ n) (L : BasisLayout n) (b : Basis 9)
    (hClean : ∀ j, k ≤ (L.report j).val) (x : Qubits n) (i : Qubits k) :
    nativeSeedMatrix hk (basisCircuit L b) x i =
      if x ∘ L.report = x ∘ L.data ∧
          (∀ j, (¬∃ d, L.data d = j) →
            Steane.replaceBits L.report x (fun _ => false) j = auxiliaryBasis hk i j) then
        ∏ d : Fin 9, bobLocalMeasurement (axes b d) (x (L.data d)) (auxiliaryBasis hk i (L.data d))
      else 0 := by
  rw [nativeSeedMatrix_apply]
  have hZero (z : Qubits n) (j : Fin 9) (hj : z (L.report j) = true) :
      auxiliarySeed hk (Pi.single i 1) z = 0 := by
    apply if_neg
    intro h
    have hBit := h (L.report j) (hClean j)
    rw [hj] at hBit
    exact Bool.noConfusion hBit
  rw [basisCircuit_run L b _ hZero, auxiliarySeed_single, rotatedBasis_single]
  have hData (d : Fin 9) : Steane.replaceBits L.report x (fun _ => false) (L.data d) = x (L.data d) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => L.disjoint d j hj.symm)
  simp only [hData]
  by_cases hs : x ∘ L.report = x ∘ L.data
  · rw [if_pos hs]
    exact if_congr (and_iff_right hs).symm rfl rfl
  · rw [if_neg hs, if_neg (fun h => hs h.1)]

end

end QSampVerif.HNTest.NativeMeasurement
