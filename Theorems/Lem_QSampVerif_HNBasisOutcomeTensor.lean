import Theorems.Lem_QSampVerif_HNNativeBasisKernel
import Theorems.Lem_QSampVerif_HNIdealSourceTest

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

theorem basisBodyFit : 11 ≤ secondBodyWidth := by decide

private abbrev bodyFit := basisBodyFit

private def bodyPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb bodyFit
private def bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

abbrev fixedBasisLayout : BasisLayout secondBodyWidth := secondLayout.basisLayout

private abbrev basisLayout := fixedBasisLayout

private theorem prefix_report_ne (j : Fin 11) (i : Fin 9) : bodyPrefix j ≠ basisLayout.report i := by
  intro h
  have hv := congrArg Fin.val h
  change j.val = 12 + i.val at hv
  have hj := j.isLt
  omega

private theorem bodyPrefix_data (i : Fin 9) :
    bodyPrefix (bankPrefix i) = basisLayout.data i := rfl

private theorem auxiliaryBasis_prefix (a : Qubits 11) (j : Fin 11) :
    auxiliaryBasis bodyFit a (bodyPrefix j) = a j :=
  Steane.replaceBits_inside bodyPrefix (fun _ => false) a j

private theorem auxiliaryBasis_high (a : Qubits 11) (j : Fin secondBodyWidth) (hj : 11 ≤ j.val) :
    auxiliaryBasis bodyFit a j = false := by
  apply Steane.replaceBits_outside
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  change i.val = j.val at hv
  have h := i.isLt
  omega

/-- The first eleven measured/output coordinates and the copied report
uniquely determine a surviving basis outcome. -/
def basisOutcome : Qubits 11 ↪ Qubits secondBodyWidth where
  toFun a := Steane.replaceBits basisLayout.report (auxiliaryBasis bodyFit a) (a ∘ bankPrefix)
  inj' a b hab := by
    funext i
    have he := congrFun hab (bodyPrefix i)
    change Steane.replaceBits basisLayout.report (auxiliaryBasis bodyFit a) (a ∘ bankPrefix) (bodyPrefix i) =
      Steane.replaceBits basisLayout.report (auxiliaryBasis bodyFit b) (b ∘ bankPrefix) (bodyPrefix i) at he
    have hOff : ¬∃ j, basisLayout.report j = bodyPrefix i := fun ⟨j, hj⟩ => prefix_report_ne i j hj.symm
    rw [Steane.replaceBits_outside _ _ _ _ hOff, Steane.replaceBits_outside _ _ _ _ hOff,
      auxiliaryBasis_prefix, auxiliaryBasis_prefix] at he
    exact he

theorem basisOutcome_prefix (a : Qubits 11) (j : Fin 11) : basisOutcome a (bodyPrefix j) = a j := by
  change Steane.replaceBits basisLayout.report (auxiliaryBasis bodyFit a) (a ∘ bankPrefix) (bodyPrefix j) = a j
  rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => prefix_report_ne j i hi.symm), auxiliaryBasis_prefix]

private theorem basisOutcome_slot (a : Qubits 11) (j : Fin 9) :
    basisOutcome a (basisLayout.report j) = a (bankPrefix j) :=
  Steane.replaceBits_inside basisLayout.report (auxiliaryBasis bodyFit a) (a ∘ bankPrefix) j

theorem basisOutcome_report (a : Qubits 11) : bodyReport (basisOutcome a) = List.ofFn (a ∘ bankPrefix) :=
  congrArg List.ofFn (funext (basisOutcome_slot a))

private theorem basisOutcome_reset (a : Qubits 11) :
    Steane.replaceBits basisLayout.report (basisOutcome a) (fun _ => false) = auxiliaryBasis bodyFit a := by
  funext j
  by_cases hj : ∃ d, basisLayout.report d = j
  · obtain ⟨d, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    exact (auxiliaryBasis_high a _ (by change 11 ≤ 12 + d.val; omega)).symm
  · rw [Steane.replaceBits_outside _ _ _ _ hj]
    exact Steane.replaceBits_outside _ _ _ _ hj

private theorem spectator_eq (a i : Qubits 11) :
    (∀ j, (¬∃ d, basisLayout.data d = j) → auxiliaryBasis bodyFit a j = auxiliaryBasis bodyFit i j) ↔
      ∀ j : Fin 2, a (Fin.natAdd 9 j) = i (Fin.natAdd 9 j) := by
  constructor
  · intro h j
    have hOff : ¬∃ d, basisLayout.data d = bodyPrefix (Fin.natAdd 9 j) := by
      rintro ⟨d, hd⟩
      have hv := congrArg Fin.val hd
      change d.val = 9 + j.val at hv
      have hd := d.isLt
      omega
    simpa only [auxiliaryBasis_prefix] using h _ hOff
  · intro h j hj
    by_cases hLow : j.val < 11
    · let s : Fin 11 := ⟨j.val, hLow⟩
      have hJ : bodyPrefix s = j := Fin.ext rfl
      have hS : 9 ≤ s.val := by
        by_contra hn
        have hD : s.val < 9 := by omega
        exact hj ⟨⟨s.val, hD⟩, (bodyPrefix_data _).symm.trans (Fin.ext rfl)⟩
      let tail : Fin 2 := ⟨s.val - 9, by omega⟩
      have hTail : Fin.natAdd 9 tail = s := Fin.ext (by
        change 9 + (s.val - 9) = s.val
        omega)
      rw [← hJ, auxiliaryBasis_prefix, auxiliaryBasis_prefix, ← hTail]
      exact h tail
    · have hHigh : 11 ≤ j.val := by omega
      rw [auxiliaryBasis_high a j hHigh, auxiliaryBasis_high i j hHigh]

/-- The two EPR auxiliaries are measured in no basis branch. Their local
operator is the identity, with the nine active rows in order. -/
def basisLocal (b : Basis 9) (j : Fin 11) : Matrix Bool Bool ℂ :=
  if h : j.val < 9 then bobLocalMeasurement (axes b ⟨j.val, h⟩) else 1

theorem basisLocal_bank (b : Basis 9) (j : Fin 9) :
    basisLocal b (bankPrefix j) = bobLocalMeasurement (axes b j) :=
  dif_pos j.isLt

theorem basisLocal_tail (b : Basis 9) (j : Fin 2) : basisLocal b (Fin.natAdd 9 j) = 1 :=
  dif_neg (by change ¬9 + j.val < 9; omega)

private theorem product_identity_two (a i : Qubits 11) (p : ℂ) :
    p * (∏ j : Fin 2, (1 : Matrix Bool Bool ℂ) (a (Fin.natAdd 9 j)) (i (Fin.natAdd 9 j))) =
      if ∀ j : Fin 2, a (Fin.natAdd 9 j) = i (Fin.natAdd 9 j) then p else 0 := by
  by_cases h : ∀ j : Fin 2, a (Fin.natAdd 9 j) = i (Fin.natAdd 9 j)
  · rw [if_pos h]
    simp [Matrix.one_apply, h]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : (∏ j : Fin 2, (1 : Matrix Bool Bool ℂ) (a (Fin.natAdd 9 j)) (i (Fin.natAdd 9 j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    rw [hz, mul_zero]

/-- Exact nine-site native measurement amplitudes as a product on eleven
active coordinates with the original two spectator bits. -/
theorem basisSeed_tensor (b : Basis 9) (a i : Qubits 11) :
    nativeSeedMatrix bodyFit (basisCircuit basisLayout b) (basisOutcome a) i =
      ∏ j : Fin 11, basisLocal b j (a j) (i j) := by
  rw [basisCircuit_seed_entry bodyFit basisLayout b (by intro j; change 11 ≤ 12 + j.val; omega)]
  have hCopy : basisOutcome a ∘ basisLayout.report = basisOutcome a ∘ basisLayout.data := by
    funext j
    rw [Function.comp_apply, Function.comp_apply, basisOutcome_slot, ← bodyPrefix_data, basisOutcome_prefix]
  rw [basisOutcome_reset]
  have hRight : (∏ j : Fin 11, basisLocal b j (a j) (i j)) =
      (∏ j : Fin 9, bobLocalMeasurement (axes b j) (a (bankPrefix j)) (i (bankPrefix j))) *
        ∏ j : Fin 2, (1 : Matrix Bool Bool ℂ) (a (Fin.natAdd 9 j)) (i (Fin.natAdd 9 j)) := by
    rw [Fin.prod_univ_add (a := 9) (b := 2) (fun j : Fin 11 => basisLocal b j (a j) (i j))]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j _ => congrFun (congrFun (basisLocal_bank b j) _) _)
      (Finset.prod_congr rfl fun j _ => congrFun (congrFun (basisLocal_tail b j) _) _)
  rw [hRight, product_identity_two]
  apply if_congr ((and_iff_right hCopy).trans (spectator_eq _ _)) _ rfl
  apply Finset.prod_congr rfl
  intro j _
  rw [← bodyPrefix_data, basisOutcome_prefix, auxiliaryBasis_prefix]

/-- Outputs outside the copied-report basis have zero amplitude in the
actual measurement circuit. -/
theorem basisSeed_outside (b : Basis 9) (x : Qubits secondBodyWidth) (i : Qubits 11)
    (hx : x ∉ Set.range basisOutcome) :
    nativeSeedMatrix bodyFit (basisCircuit basisLayout b) x i = 0 := by
  rw [basisCircuit_seed_entry bodyFit basisLayout b (by intro j; change 11 ≤ 12 + j.val; omega)]
  apply if_neg
  rintro ⟨hCopy, hSpec⟩
  let a := x ∘ bodyPrefix
  apply hx
  refine ⟨a, ?_⟩
  funext j
  by_cases hReport : ∃ d, basisLayout.report d = j
  · obtain ⟨d, rfl⟩ := hReport
    rw [basisOutcome_slot]
    exact (congrFun hCopy d).symm
  · change Steane.replaceBits basisLayout.report (auxiliaryBasis bodyFit a) (a ∘ bankPrefix) j = x j
    rw [Steane.replaceBits_outside _ _ _ _ hReport]
    by_cases hj : j.val < 11
    · let s : Fin 11 := ⟨j.val, hj⟩
      have hs : bodyPrefix s = j := Fin.ext rfl
      rw [← hs, auxiliaryBasis_prefix]
      rfl
    · have hHigh : 11 ≤ j.val := by omega
      rw [auxiliaryBasis_high a j hHigh]
      have hOff : ¬∃ d, basisLayout.data d = j := by
        rintro ⟨d, hd⟩
        have hv := congrArg Fin.val hd
        change d.val = j.val at hv
        have hD := d.isLt
        omega
      have h := hSpec j hOff
      rwa [Steane.replaceBits_outside _ _ _ _ hReport, auxiliaryBasis_high i j hHigh, eq_comm] at h

end

end QSampVerif.HNTest.NativeMeasurement
