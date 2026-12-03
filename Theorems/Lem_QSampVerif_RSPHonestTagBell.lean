import Theorems.Lem_QSampVerif_HNBellLocalCompleteness
import Theorems.Lem_QSampVerif_RSPTagSchedule

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- A unit vector representing the exact one-qubit state of a source label. -/
def sourceTagAmplitude (lab : Axis × Bool) : Bool → ℂ :=
  star (bobLocalMeasurement lab.1 lab.2)

theorem sourceTagAmplitude_density (lab : Axis × Bool) :
    Matrix.vecMulVec (sourceTagAmplitude lab) (star (sourceTagAmplitude lab)) = sourceTagState lab := by
  obtain ⟨w, b⟩ := lab
  rw [sourceTagAmplitude, star_star]
  exact bobLocalMeasurement_dyad w b

/-- The exact native Bell amplitude. The outcomes are ordered XX, then ZZ. -/
def tagBellAmplitude (left right : Axis × Bool) (rawX rawZ : Bool) : ℂ :=
  ∑ u : Bool, hMat rawX u * sourceTagAmplitude left u * sourceTagAmplitude right (xor rawZ u)

private theorem tagBellAmplitude_eq (left right : Axis × Bool) (rawX rawZ : Bool) :
    tagBellAmplitude left right rawX rawZ =
      star (bellPairOverlap rawX rawZ left.1 right.1 left.2 right.2) := by
  have hH (x y : Bool) : star (hMat x y) = hMat x y := by
    cases x <;> cases y <;> simp [hMat]
  rw [tagBellAmplitude, bellPairOverlap, star_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [star_mul, star_mul, hH]
  simp only [sourceTagAmplitude, Pi.star_apply]
  ring

/-- The local Bell instrument gives zero weight to every rejected pair of
reports on the corresponding independently prepared source tags. -/
theorem tagBellAmplitude_rejected_zero (left right : Axis × Bool) (rawX rawZ : Bool)
    (h : rspTagEdgeAccepted left right rawX rawZ = false) :
    tagBellAmplitude left right rawX rawZ = 0 := by
  obtain ⟨w, a⟩ := left
  obtain ⟨v, b⟩ := right
  have hEq : w = v := by
    by_contra hne
    have ht := rspTagEdgeAccepted_mixed (w, a) (v, b) rawX rawZ hne
    rw [ht] at h
    contradiction
  subst v
  rw [tagBellAmplitude_eq]
  have hReject : ¬ ((w = X → xor a b = rawX) ∧ (w = Y → xor a b = !(xor rawX rawZ)) ∧
      (w = Z → xor a b = rawZ)) := by
    intro hp
    have he := (rspTagEdgeAccepted_equal w a b rawX rawZ).mpr hp
    rw [he] at h
    contradiction
  have hZero : bellPairOverlap rawX rawZ w w a b = 0 := by
    fin_cases w
    · apply bellPairOverlap_X_zero
      intro hb
      apply hReject
      exact ⟨fun _ => hb, fun h => (by decide : X ≠ Y) h |>.elim, fun h => (by decide : X ≠ Z) h |>.elim⟩
    · apply bellPairOverlap_Y_zero
      intro hb
      apply hReject
      exact ⟨fun h => (by decide : Y ≠ X) h |>.elim, fun _ => hb, fun h => (by decide : Y ≠ Z) h |>.elim⟩
    · apply bellPairOverlap_Z_zero
      intro hb
      apply hReject
      exact ⟨fun h => (by decide : Z ≠ X) h |>.elim, fun h => (by decide : Z ≠ Y) h |>.elim, fun _ => hb⟩
    · exact (hReject ⟨fun h => (by decide : F ≠ X) h |>.elim, fun h => (by decide : F ≠ Y) h |>.elim,
          fun h => (by decide : F ≠ Z) h |>.elim⟩).elim
    · exact (hReject ⟨fun h => (by decide : G ≠ X) h |>.elim, fun h => (by decide : G ≠ Y) h |>.elim,
          fun h => (by decide : G ≠ Z) h |>.elim⟩).elim
  rw [hZero, star_zero]

/-- The two selected bits of the input are the source tag product, with any
unmeasured remainder carried as an unchanged factor. -/
theorem tagBellWord_on_factors {n : ℕ} (a b : Fin n) (hab : a ≠ b) (left right : Axis × Bool)
    (rest : QState n)
    (hRest : ∀ x u v, rest (Function.update (Function.update x a u) b v) = rest x)
    (x : Qubits n) :
    runLayer (pairBellWord a b hab)
      (fun y => sourceTagAmplitude left (y a) * sourceTagAmplitude right (y b) * rest y) x =
        tagBellAmplitude left right (x a) (x b) * rest x := by
  rw [pairBellWord_run]
  unfold pairBellAmplitude tagBellAmplitude
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  rw [Function.update_of_ne hab, Function.update_self, Function.update_self, hRest]
  ring

end

end QSampVerif.HNTest.NativeMeasurement
