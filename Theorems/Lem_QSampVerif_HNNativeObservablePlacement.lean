import Theorems.Lem_QSampVerif_HNNativeObservableMatrices

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev activeFit : 11 ≤ observableWidth := by decide
private abbrev dataPrefix : Fin 11 ↪ Fin observableWidth := Fin.castLEEmb activeFit

private theorem above_active (u : Fin observableWidth) (h : 11 ≤ u.val) : u = conjugationScratch := by
  apply Fin.ext
  change u.val = 11
  have hu := u.isLt
  change u.val < 12 at hu
  omega

private theorem off_scratch : ¬∃ j, dataPrefix j = conjugationScratch := by
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  change j.val = 11 at he
  have hl := j.isLt
  omega

private theorem replace_seeded_word {n : ℕ} (e : Fin observableWidth ↪ Fin n)
    (x : Qubits n) (hx : x (e conjugationScratch) = false) (a : Qubits 11) :
    Steane.replaceBits e x (auxiliaryBasis activeFit a) = Steane.replaceBits (dataPrefix.trans e) x a := by
  funext j
  by_cases hj : ∃ t, e t = j
  · obtain ⟨t, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases ht : t.val < 11
    · let i : Fin 11 := ⟨t.val, ht⟩
      have hi : dataPrefix i = t := Fin.ext rfl
      change auxiliaryBasis activeFit a t = Steane.replaceBits (dataPrefix.trans e) x a (e t)
      rw [← hi]
      exact (Steane.replaceBits_inside dataPrefix (fun _ => false) a i).trans
        (Steane.replaceBits_inside (dataPrefix.trans e) x a i).symm
    · have hh : t = conjugationScratch := above_active t (by omega)
      subst t
      have hOff : ¬∃ i, (dataPrefix.trans e) i = e conjugationScratch :=
        fun ⟨i, hi⟩ => off_scratch ⟨i, e.injective hi⟩
      rw [auxiliaryBasis_clean _ _ _ (by decide : 11 ≤ conjugationScratch.val),
        Steane.replaceBits_outside _ _ _ _ hOff, hx]
  · have hOff : ¬∃ i, (dataPrefix.trans e) i = j := fun ⟨i, hi⟩ => hj ⟨dataPrefix i, hi⟩
    rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hOff]

/-- A placed native observable consumes no neighboring report or protocol
wire. On every fixed spectator sector it acts by its compressed matrix
and returns the internal scratch bit to zero. -/
theorem placedObservable_run {n : ℕ} (e : Fin observableWidth ↪ Fin n) (q : Observable 9)
    (ψ : QState n) (hClean : ∀ x, x (e conjugationScratch) = true → ψ x = 0) (x : Qubits n) :
    let d := dataPrefix.trans e
    runLayer ((observableWord q).map (Steane.embedInstr e)) ψ x =
      if x (e conjugationScratch) then 0 else
        (observableMatrix q *ᵥ (fun a => ψ (Steane.replaceBits d x a))) (x ∘ d) := by
  let d := dataPrefix.trans e
  let φ := fun a : Qubits 11 => ψ (Steane.replaceBits e x (auxiliaryBasis activeFit a))
  have hSeed : (fun y => ψ (Steane.replaceBits e x y)) = auxiliarySeed activeFit φ := by
    funext y
    by_cases hy : y conjugationScratch = true
    · have hY : ψ (Steane.replaceBits e x y) = 0 := by
        apply hClean
        rw [Steane.replaceBits_inside, hy]
      have hOut : auxiliarySeed activeFit φ y = 0 := by
        apply if_neg
        intro hz
        exact Bool.noConfusion ((hz conjugationScratch (by decide)).symm.trans hy)
      rw [hY, hOut]
    · have hReady (j : Fin observableWidth) (hj : 11 ≤ j.val) : y j = false := by
        rw [above_active j hj]
        exact Bool.eq_false_of_not_eq_true hy
      have hOut : auxiliarySeed activeFit φ y = φ (y ∘ dataPrefix) := if_pos hReady
      rw [hOut]
      unfold φ
      rw [auxiliaryBasis_of_clean activeFit y hReady]
  change runLayered (Steane.embedCircuit e [observableWord q]) ψ x = _
  rw [Steane.runEmbedded_apply, hSeed]
  change runLayer (observableWord q) (auxiliarySeed activeFit φ) (x ∘ e) = _
  rw [observableMatrix_run]
  cases hX : x (e conjugationScratch)
  · have hReady (j : Fin observableWidth) (hj : 11 ≤ j.val) : (x ∘ e) j = false := by
      rw [above_active j hj]
      exact hX
    have hOut : auxiliarySeed activeFit (observableMatrix q *ᵥ φ) (x ∘ e) =
        (observableMatrix q *ᵥ φ) ((x ∘ e) ∘ dataPrefix) := if_pos hReady
    rw [hOut]
    have hφ : φ = fun a => ψ (Steane.replaceBits d x a) := by
      funext a
      exact congrArg ψ (replace_seeded_word e x hX a)
    rw [hφ]
    rfl
  · simp only [if_true]
    apply if_neg
    intro h
    exact Bool.noConfusion ((h conjugationScratch (by decide)).symm.trans hX)

end

end QSampVerif.HNTest.NativeMeasurement
