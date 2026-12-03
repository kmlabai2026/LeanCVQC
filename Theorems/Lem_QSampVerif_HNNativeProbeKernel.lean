import Theorems.Lem_QSampVerif_HNNativeWordMeasurement
import Theorems.Lem_QSampVerif_HNNativeEPROverlap

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private theorem auxiliarySeed_work_zero {k m : ℕ} (h : k ≤ m) (φ : QState k)
    (j : Fin m) (hj : k ≤ j.val) (x : Qubits m) (hx : x j = true) : auxiliarySeed h φ x = 0 := by
  apply if_neg
  intro he
  exact Bool.noConfusion ((he j hj).symm.trans hx)

/-- The native probe's outcome branch is the exact linear combination of
the unchanged input and the placed observable word. -/
theorem wordMeasurement_seed_entry {k n m : ℕ} (h : k ≤ m) (L : ControlledWordLayout n m)
    (hControl : k ≤ L.control.val) (hScratch : k ≤ L.scratch.val) (w : List (Instr n))
    (x : Qubits m) (i : Qubits k) :
    nativeSeedMatrix h (wordMeasurement L w) x i =
      if x L.scratch then 0 else
        let y := Function.update x L.control false
        (nativeSeedMatrix h [] y i + answerSign (x L.control) *
          nativeSeedMatrix h [w.map (Steane.embedInstr L.data)] y i) / 2 := by
  let ψ := auxiliarySeed h (Pi.single i (1 : ℂ))
  let y := Function.update x L.control false
  have hInitial : nativeSeedMatrix h [] y i = ψ y := nativeSeedMatrix_apply h [] y i
  rw [nativeSeedMatrix_apply]
  cases hs : x L.scratch
  · have hProbe := wordMeasurement_run L w ψ (fun z => auxiliarySeed_work_zero h _ _ hControl z) x hs
    dsimp only at hProbe
    rw [hProbe]
    simp only [Bool.false_eq_true, if_false]
    rw [hInitial, nativeSeedMatrix_apply]
    have h := embedRun_update L.data w L.control L.controlOffData ψ x false
    rw [← h]
    rfl
  · simp only [if_true]
    exact wordMeasurement_clean L w ψ (fun z => auxiliarySeed_work_zero h _ _ hScratch z) x hs

/-- The probe rule holds after the opposite half of the EPR input has
undergone any native measurement. This permits checking answers using
the right eigenvector equation for the observable. -/
theorem wordMeasurement_eprOutput {k n m l : ℕ} (h : k ≤ m) (L : ControlledWordLayout n m)
    (hControl : k ≤ L.control.val) (hScratch : k ≤ L.scratch.val) (w : List (Instr n))
    (c : ℂ) (V : Matrix (Qubits l) (Qubits k) ℂ) (x : Qubits m) (b : Qubits l) :
    eprOutput c (nativeSeedMatrix h (wordMeasurement L w)) V b x =
      if x L.scratch then 0 else
        let y := Function.update x L.control false
        (eprOutput c (nativeSeedMatrix h []) V b y +
          answerSign (x L.control) * eprOutput c (nativeSeedMatrix h [w.map (Steane.embedInstr L.data)]) V b y) / 2 := by
  let y := Function.update x L.control false
  let U := nativeSeedMatrix h []
  let W := nativeSeedMatrix h [w.map (Steane.embedInstr L.data)]
  have hSign : star (answerSign (x L.control)) = answerSign (x L.control) := by
    cases x L.control <;> simp [answerSign]
  rw [eprOutput_apply]
  simp_rw [wordMeasurement_seed_entry h L hControl hScratch w]
  cases hs : x L.scratch
  · simp only [Bool.false_eq_true, if_false, eprOutput_apply, star_div₀, star_add, star_mul, hSign, star_ofNat]
    change c * (∑ i, V b i * ((star (U y i) + star (W y i) * answerSign (x L.control)) / 2)) =
      ((c * ∑ i, V b i * star (U y i)) + answerSign (x L.control) * (c * ∑ i, V b i * star (W y i))) / 2
    have hTerm (i : Qubits k) :
        V b i * ((star (U y i) + star (W y i) * answerSign (x L.control)) / 2) =
          (V b i * star (U y i) + answerSign (x L.control) * (V b i * star (W y i))) / 2 := by ring
    simp_rw [hTerm]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp

end

end QSampVerif.HNTest.NativeMeasurement
