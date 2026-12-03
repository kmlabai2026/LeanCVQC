import Theorems.Lem_QSampVerif_HNNativeSmallSemantics
import Theorems.Lem_QSampVerif_HNNativeSeedEffects

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private abbrev hFit : 11 ≤ observableWidth := by decide

private def cleanScratch (ψ : QState observableWidth) : Prop :=
  ∀ x, x conjugationScratch = true → ψ x = 0

private theorem clean_append (a b : List (Instr observableWidth))
    (ha : ∀ ψ, cleanScratch ψ → cleanScratch (runLayer a ψ))
    (hb : ∀ ψ, cleanScratch ψ → cleanScratch (runLayer b ψ)) (ψ : QState observableWidth)
    (h : cleanScratch ψ) : cleanScratch (runLayer (a ++ b) ψ) := by
  change cleanScratch (List.foldl (fun f g => g.apply f) ψ (a ++ b))
  rw [List.foldl_append]
  exact hb _ (ha _ h)

private theorem oneWire_clean (U : Matrix Bool Bool ℂ) (i : Fin observableWidth) (hi : conjugationScratch ≠ i)
    (ψ : QState observableWidth) (h : cleanScratch ψ) : cleanScratch (apply1 U i ψ) := by
  intro x hx
  unfold apply1
  apply Finset.sum_eq_zero
  intro s _
  rw [h, mul_zero]
  exact (Function.update_of_ne hi s x).trans hx

private theorem parity_clean (p : ParityLabel 9) (ψ : QState observableWidth) (h : cleanScratch ψ) :
    cleanScratch (parityAction p ψ) := by
  intro x hx
  change runLayered (Steane.embedCircuit sourceData [parityWord p]) ψ x = 0
  rw [Steane.runEmbedded_apply]
  have hz (y : Qubits 9) : ψ (Steane.replaceBits sourceData x y) = 0 := by
    apply h
    have hOff : ¬∃ i, sourceData i = conjugationScratch := fun ⟨i, he⟩ =>
      conjugationControl.scratchOffData i he.symm
    rw [Steane.replaceBits_outside _ _ _ _ hOff]
    exact hx
  simp_rw [hz]
  rw [Steane.runLayered_zero]

private theorem controlled_parity_clean (p : ParityLabel 9) (ψ : QState observableWidth) (h : cleanScratch ψ) :
    cleanScratch (runLayer ((conjugationControl.circuit (parityWord p)).flatten) ψ) := by
  rw [← runLayered_eq_runLayer_flatten]
  exact conjugationControl.clean (parityWord p) ψ h

private theorem xFlag_clean (ψ : QState observableWidth) (h : cleanScratch ψ) :
    cleanScratch ((Instr.x conjugationWire).apply ψ) :=
  oneWire_clean xMat conjugationWire (by decide) ψ h

private theorem squareX_clean (ψ : QState observableWidth) (h : cleanScratch ψ) :
    cleanScratch (runLayer [.x squareWire] ψ) :=
  oneWire_clean xMat squareWire (by decide) ψ h

private theorem twoPhase_clean (i : Fin observableWidth) (hi : conjugationScratch ≠ i)
    (ψ : QState observableWidth) (h : cleanScratch ψ) : cleanScratch (runLayer [.s i, .s i] ψ) :=
  oneWire_clean sMat i hi _ (oneWire_clean sMat i hi _ h)

private theorem smallWord_clean (q : Small 9) (ψ : QState observableWidth) (h : cleanScratch ψ) :
    cleanScratch (runLayer (smallWord q) ψ) := by
  cases q with
  | parity p => exact parity_clean p ψ h
  | productX p =>
    intro x hx
    rw [smallProductX_run]
    exact parity_clean p _ (xFlag_clean ψ h) x hx
  | auxiliaryX => exact xFlag_clean ψ h
  | auxiliaryZ => exact twoPhase_clean conjugationWire (by decide) ψ h
  | conjugate a b =>
    change cleanScratch (runLayer ([.x conjugationWire] ++ (conjugationControl.circuit (parityWord a)).flatten ++
      [.x conjugationWire] ++ (conjugationControl.circuit (parityWord b)).flatten) ψ)
    simp only [runLayer, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact controlled_parity_clean b _ (xFlag_clean _ (controlled_parity_clean a _ (xFlag_clean ψ h)))

private theorem squareWord_clean (a b : Small 9) (i j : Fin 3) (ψ : QState observableWidth) (h : cleanScratch ψ) :
    cleanScratch (runLayer (squareWord a b i j) ψ) := by
  have hZ : ∀ φ, cleanScratch φ → cleanScratch (runLayer [.s squareWire, .s squareWire] φ) :=
    twoPhase_clean squareWire (by decide)
  have hXA : ∀ φ, cleanScratch φ → cleanScratch (runLayer ([.x squareWire] ++ smallWord a) φ) :=
    clean_append _ _ squareX_clean (smallWord_clean a)
  have hXB : ∀ φ, cleanScratch φ → cleanScratch (runLayer ([.x squareWire] ++ smallWord b) φ) :=
    clean_append _ _ squareX_clean (smallWord_clean b)
  have hAZ : ∀ φ, cleanScratch φ → cleanScratch (runLayer (smallWord a ++ [.s squareWire, .s squareWire]) φ) :=
    clean_append _ _ (smallWord_clean a) hZ
  fin_cases i <;> fin_cases j
  · exact squareX_clean ψ h
  · exact smallWord_clean a ψ h
  · exact hXA ψ h
  · exact smallWord_clean b ψ h
  · exact hZ ψ h
  · exact clean_append _ _ (smallWord_clean b) hZ ψ h
  · exact hXB ψ h
  · exact hAZ ψ h
  · exact clean_append _ _ hXB hAZ ψ h

theorem observableWord_clean (q : Observable 9) (ψ : QState observableWidth)
    (h : ∀ x, x conjugationScratch = true → ψ x = 0) :
    ∀ x, x conjugationScratch = true → runLayer (observableWord q) ψ x = 0 := by
  cases q
  · exact smallWord_clean _ ψ h
  · exact squareWord_clean _ _ _ _ ψ h

private theorem scratch_clear (x : Qubits observableWidth) :
    (∀ j : Fin observableWidth, 11 ≤ j.val → x j = false) ↔ x conjugationScratch = false := by
  constructor
  · intro h
    exact h conjugationScratch (by decide)
  · intro h j hj
    have hJ : j = conjugationScratch := Fin.ext (by
      have hl := j.isLt
      change j.val < 12 at hl
      change j.val = 11
      omega)
    rw [hJ, h]

private theorem seeded_scratch (ψ : QState 11) : cleanScratch (auxiliarySeed hFit ψ) := by
  intro x hx
  apply if_neg
  intro h
  exact Bool.noConfusion (((scratch_clear x).mp h).symm.trans hx)

/-- The physical observable is compressed to the eleven Bell halves after
its one internal scratch bit has returned to zero. -/
def observableMatrix (q : Observable 9) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (nativeSeedMatrix hFit [observableWord q]).submatrix (auxiliaryBasis hFit) id

/-- This is the exact live action of every native small and Magic Square word
with its internal scratch initialized to zero. -/
theorem observableMatrix_run (q : Observable 9) (ψ : QState 11) :
    runLayer (observableWord q) (auxiliarySeed hFit ψ) =
      auxiliarySeed hFit (observableMatrix q *ᵥ ψ) := by
  funext x
  cases hs : x conjugationScratch
  · have hClean := (scratch_clear x).mpr hs
    have he := auxiliaryBasis_of_clean hFit x hClean
    have hR : auxiliarySeed hFit (observableMatrix q *ᵥ ψ) x =
        (observableMatrix q *ᵥ ψ) (x ∘ Fin.castLEEmb hFit) := if_pos hClean
    change runLayered [observableWord q] (auxiliarySeed hFit ψ) x = _
    rw [hR, ← nativeSeedMatrix_mulVec hFit [observableWord q]]
    simp only [Matrix.mulVec, dotProduct, observableMatrix, Matrix.submatrix_apply, id_eq, he]
  · have hR : auxiliarySeed hFit (observableMatrix q *ᵥ ψ) x = 0 := by
      apply if_neg
      intro h
      exact Bool.noConfusion (((scratch_clear x).mp h).symm.trans hs)
    rw [hR]
    exact observableWord_clean q _ (seeded_scratch ψ) x hs

theorem observableMatrix_unitary (q : Observable 9) :
    (observableMatrix q)ᴴ * observableMatrix q = 1 := by
  let e := auxiliaryBasis hFit
  let U := nativeSeedMatrix hFit [observableWord q]
  have hZero (x : Qubits observableWidth) (h : x ∉ Set.range e) (i : Qubits 11) : U x i = 0 := by
    have hx : x conjugationScratch = true := by
      apply Bool.eq_true_of_not_eq_false
      intro he
      exact h ⟨x ∘ Fin.castLEEmb hFit, auxiliaryBasis_of_clean hFit x ((scratch_clear x).mpr he)⟩
    rw [show U x i = _ from nativeSeedMatrix_apply hFit [observableWord q] x i]
    exact observableWord_clean q _ (seeded_scratch _) x hx
  ext i j
  change ((U.submatrix e id)ᴴ * U.submatrix e id) i j = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  let image := Finset.univ.map e
  let F (x : Qubits observableWidth) := star (U x i) * U x j
  have hSum : (∑ x ∈ image, F x) = ∑ x, F x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hR : x ∉ Set.range e := by
      rintro ⟨r, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    simp only [F, hZero x hR i, star_zero, zero_mul]
  change (∑ x : Qubits 11, F (e x)) = _
  have hMap : (∑ x ∈ image, F x) = ∑ x, F (e x) := Finset.sum_map ..
  rw [← hMap, hSum]
  change (Uᴴ * U) i j = _
  rw [nativeSeedMatrix_isometry]

theorem observableMatrix_eq_of_run (q : Observable 9) (M : Matrix (Qubits 11) (Qubits 11) ℂ)
    (h : ∀ ψ : QState 11, runLayer (observableWord q) (auxiliarySeed hFit ψ) =
      auxiliarySeed hFit (M *ᵥ ψ)) : observableMatrix q = M := by
  ext x i
  let e := auxiliaryBasis hFit
  let ψ : QState 11 := Pi.single i 1
  have he := congrFun ((observableMatrix_run q ψ).symm.trans (h ψ)) (e x)
  have hClean := auxiliaryBasis_clean hFit x
  have hIn : e x ∘ Fin.castLEEmb hFit = x :=
    funext (Steane.replaceBits_inside (Fin.castLEEmb hFit) (fun _ => false) x)
  have hA : auxiliarySeed hFit (observableMatrix q *ᵥ ψ) (e x) =
      (observableMatrix q *ᵥ ψ) (e x ∘ Fin.castLEEmb hFit) := if_pos hClean
  have hB : auxiliarySeed hFit (M *ᵥ ψ) (e x) =
      (M *ᵥ ψ) (e x ∘ Fin.castLEEmb hFit) := if_pos hClean
  rw [hA, hB, hIn] at he
  change (observableMatrix q *ᵥ Pi.single i 1) x = (M *ᵥ Pi.single i 1) x at he
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he

end

end QSampVerif.HNTest.NativeMeasurement
