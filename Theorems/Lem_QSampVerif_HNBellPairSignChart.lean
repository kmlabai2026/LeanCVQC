import Theorems.Lem_QSampVerif_HNBellPairSignTensor
import Theorems.Lem_QSampVerif_HNNativeBellMeasurement

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms NativeMeasurement
open scoped Matrix Kronecker

private abbrev PairData := (Fin 4 → Bool × Bool) × Bool

/-- The sole spectator on the native nine-qubit brick-wall pairing. -/
def bellUnpairedWire (shifted : Bool) : Fin 9 := if shifted then 0 else 8

private def bellPairDataReassemble (shifted : Bool) (p : PairData) : Qubits 9 :=
  if shifted then
    ![p.2, (p.1 0).1, (p.1 0).2, (p.1 1).1, (p.1 1).2, (p.1 2).1, (p.1 2).2, (p.1 3).1, (p.1 3).2]
  else
    ![(p.1 0).1, (p.1 0).2, (p.1 1).1, (p.1 1).2, (p.1 2).1, (p.1 2).2, (p.1 3).1, (p.1 3).2, p.2]

/-- Regroup the actual staggered wires into four Bell pairs and their
unpaired spectator. No relabeling of the sign bits is implicit. -/
def bellPairDataChart (shifted : Bool) : Qubits 9 ≃ PairData where
  toFun x := (fun i => (x (pairWire shifted i).1, x (pairWire shifted i).2), x (bellUnpairedWire shifted))
  invFun := bellPairDataReassemble shifted
  left_inv x := by
    funext i
    cases shifted <;> fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      cases shifted <;> fin_cases i <;> rfl
    · cases shifted <;> rfl

/-- On the shifted pairing the odd/even physical labels reverse the order
of G and F in each local pair; on the other pairing they do not. -/
theorem bellPair_axis_orientation (shifted : Bool) (i : Fin 4) :
    ((pairWire shifted i).1.val % 2 = 1) = (shifted = true) ∧
      ((pairWire shifted i).2.val % 2 = 1) = (shifted = false) := by
  cases shifted <;> fin_cases i <;> decide

private noncomputable def bellChartLift (shifted : Bool)
    (M : Matrix (Fin 4 → Bool × Bool) (Fin 4 → Bool × Bool) ℂ) :
    Matrix (Qubits 9) (Qubits 9) ℂ :=
  (M ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix (bellPairDataChart shifted) (bellPairDataChart shifted)

private theorem bellChartLift_mul (shifted : Bool)
    (M N : Matrix (Fin 4 → Bool × Bool) (Fin 4 → Bool × Bool) ℂ) :
    bellChartLift shifted M * bellChartLift shifted N = bellChartLift shifted (M * N) := by
  unfold bellChartLift
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one]

private theorem bellChartLift_zero (shifted : Bool) :
    bellChartLift shifted 0 = 0 := by
  ext p q
  simp [bellChartLift]

noncomputable def brickworkBellProjector (shifted : Bool) (u v : Fin 4 → Bool) :
    Matrix (Qubits 9) (Qubits 9) ℂ :=
  bellChartLift shifted (bellFamilyProjector u v)

noncomputable def brickworkBellPureAccept (branch shifted : Bool) (u v : Fin 4 → Bool) (k : Qubits 9) :
    Matrix (Qubits 9) (Qubits 9) ℂ :=
  bellChartLift shifted (pureBellFamilyAccept branch u v (bellPairDataChart shifted k).1)

noncomputable def brickworkBellMixedAccept (branch shifted : Bool) (u v : Fin 4 → Bool) (k : Qubits 9) :
    Matrix (Qubits 9) (Qubits 9) ℂ :=
  bellChartLift shifted (mixedBellFamilyAccept branch (fun _ => shifted) u v (bellPairDataChart shifted k).1)

theorem brickworkBellPure_sign_identity (branch shifted : Bool) (u v : Fin 4 → Bool) (k : Qubits 9) :
    brickworkBellPureAccept branch shifted u v k * brickworkBellProjector shifted u v =
      if ∀ i, v i = true → k (pairWire shifted i).1 = k (pairWire shifted i).2 then
        brickworkBellProjector shifted u v else 0 := by
  classical
  unfold brickworkBellPureAccept brickworkBellProjector
  rw [bellChartLift_mul, pureBellFamily_sign_identity]
  have hPred : (∀ i, v i = true →
      (((bellPairDataChart shifted) k).1 i).1 = (((bellPairDataChart shifted) k).1 i).2) ↔
        (∀ i, v i = true → k (pairWire shifted i).1 = k (pairWire shifted i).2) := Iff.rfl
  by_cases h : ∀ i, v i = true → k (pairWire shifted i).1 = k (pairWire shifted i).2
  · rw [if_pos (hPred.mpr h), if_pos h]
  · rw [if_neg (hPred.not.mpr h), if_neg h, bellChartLift_zero]

theorem brickworkBellMixed_sign_identity (branch shifted : Bool) (u v : Fin 4 → Bool) (k : Qubits 9) :
    brickworkBellMixedAccept branch shifted u v k * brickworkBellProjector shifted u v =
      if ∀ i, v i = false → k (pairWire shifted i).1 = k (pairWire shifted i).2 then
        brickworkBellProjector shifted u v else 0 := by
  classical
  unfold brickworkBellMixedAccept brickworkBellProjector
  rw [bellChartLift_mul, mixedBellFamily_sign_identity]
  have hPred : (∀ i, v i = false →
      (((bellPairDataChart shifted) k).1 i).1 = (((bellPairDataChart shifted) k).1 i).2) ↔
        (∀ i, v i = false → k (pairWire shifted i).1 = k (pairWire shifted i).2) := Iff.rfl
  by_cases h : ∀ i, v i = false → k (pairWire shifted i).1 = k (pairWire shifted i).2
  · rw [if_pos (hPred.mpr h), if_pos h]
  · rw [if_neg (hPred.not.mpr h), if_neg h, bellChartLift_zero]

/-- Agreement on both staggered pairings forces one sign on the entire
nine-coordinate row, including the spectator of each individual pairing. -/
theorem brickworkSigns_constant_iff (k : Qubits 9) :
    (∀ shifted (i : Fin 4), k (pairWire shifted i).1 = k (pairWire shifted i).2) ↔
      k = fun _ => k 0 := by
  constructor
  · intro h
    have hEdge (j : Fin 8) : k ⟨j.val, by omega⟩ = k ⟨j.val + 1, by omega⟩ := by
      fin_cases j
      · exact h false 0
      · exact h true 0
      · exact h false 1
      · exact h true 1
      · exact h false 2
      · exact h true 2
      · exact h false 3
      · exact h true 3
    have hReach (a : ℕ) : ∀ ha : a < 9, k ⟨a, ha⟩ = k 0 := by
      induction a with
      | zero => intro ha; rfl
      | succ a ih =>
        intro ha
        exact (hEdge ⟨a, by omega⟩).symm.trans (ih (by omega))
    funext i
    exact hReach i.val i.isLt
  · intro h shifted i
    have hFirst := congrFun h (pairWire shifted i).1
    have hSecond := congrFun h (pairWire shifted i).2
    exact hFirst.trans hSecond.symm

end QSampVerif.HNTest
