import Theorems.Lem_QSampVerif_NativeControlReflection
import Theorems.Lem_QSampVerif_NativeForgottenReport

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def shiftedReportWires {n : ℕ} (out : List (Fin n)) : List (Fin (n + 1)) :=
  out.map Fin.succ

private def shiftedReportEquiv {n : ℕ} (out : List (Fin n)) :
    Qubits out.length ≃ Qubits (shiftedReportWires out).length :=
  Equiv.arrowCongr (finCongr (by simp [shiftedReportWires])) (Equiv.refl Bool)

private theorem shiftedReportWires_length {n : ℕ} (out : List (Fin n)) :
    (shiftedReportWires out).length = out.length := List.length_map _

private theorem shiftedReportWires_get {n : ℕ} (out : List (Fin n)) (j : Fin (shiftedReportWires out).length) :
    (shiftedReportWires out).get j = (out.get (Fin.cast (shiftedReportWires_length out) j)).succ := by
  change (out.map Fin.succ).get ⟨j.val, j.isLt⟩ = _
  simp [List.get_eq_getElem, Fin.cast]

private theorem shiftedReportEquiv_apply {n : ℕ} (out : List (Fin n)) (a : Qubits out.length)
    (j : Fin (shiftedReportWires out).length) :
    shiftedReportEquiv out a j = a (Fin.cast (shiftedReportWires_length out) j) := rfl

private def zeroControlInput {n : ℕ} (ψ : QState n) : QState (n + 1) :=
  fun x => if x 0 then 0 else ψ (Fin.tail x)

private theorem project_shiftedReport {n : ℕ} (out : List (Fin n)) (a : Qubits out.length) (ψ : QState n) :
    project (shiftedReportWires out) (shiftedReportEquiv out a) (zeroControlInput ψ) =
      zeroControlInput (project out a ψ) := by
  funext x
  have hMap : (∀ j : Fin (shiftedReportWires out).length,
      x ((shiftedReportWires out).get j) = shiftedReportEquiv out a j) ↔
      ∀ j : Fin out.length, Fin.tail x (out.get j) = a j := by
    simp only [shiftedReportWires_get, shiftedReportEquiv_apply, Fin.tail]
    constructor
    · intro h j
      have h' := h (Fin.cast (shiftedReportWires_length out).symm j)
      simpa using h'
    · intro h j
      exact h (Fin.cast (shiftedReportWires_length out) j)
  unfold project zeroControlInput
  simp only [hMap]
  split <;> simp_all

private def controlSplit (n : ℕ) : Qubits (n + 1) ≃ Bool × Qubits n where
  toFun y := (y 0, Fin.tail y)
  invFun p := controlCons p.1 p.2
  left_inv := fun y => Fin.cons_self_tail y
  right_inv := by rintro ⟨b, y⟩; rfl

private theorem controlZero_event {n : ℕ} (ψ : QState (n + 1)) :
    (∑ y : Qubits (n + 1), if !y 0 then ‖ψ y‖ ^ 2 else 0) =
      bornWeight (fun x => ψ (controlCons false x)) := by
  have h := Fintype.sum_equiv (controlSplit n)
    (fun y => if !y 0 then ‖ψ y‖ ^ 2 else 0)
    (fun p => if !p.1 then ‖ψ (controlCons p.1 p.2)‖ ^ 2 else 0)
    (by intro y; simp [controlSplit, controlCons, Fin.cons_self_tail])
  rw [h, Fintype.sum_prod_type]
  simp [bornWeight]

/-- A single native circuit evaluates the anticommutator effect after
forgetting an earlier report. Its final event reads only the added control
wire and leaves the copied report as an internal reference. -/
def forgottenCHSHCircuit {n : ℕ} (firstWires : List (Fin n))
    (second : RoundStep n) (msgF msgG : Str) (wire : Fin n) :
    Layered (n + 1 + (shiftedReportWires firstWires).length) :=
  NativeForgottenReport.runWithForgottenReport (shiftedReportWires firstWires)
    (second.nativeCHSHInterference msgF msgG wire)

theorem forgottenCHSHCircuit_value {n : ℕ} (firstWires : List (Fin n))
    (second : RoundStep n) (msgF msgG : Str) (wire : Fin n)
    (hHead : second.outW.head? = some wire) (ψ : QState n) :
    let out := shiftedReportWires firstWires
    let W := forgottenCHSHCircuit firstWires second msgF msgG wire
    let F := second.responseSign msgF (fun r => r.getD 0 false)
    let G := second.responseSign msgG (fun r => r.getD 0 false)
    let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
    (∑ x : Qubits (n + 1 + out.length), if !(x (NativeForgottenReport.dataWire (n + 1) out.length 0)) then
      ‖runLayered W (NativeForgottenReport.freshReport out (zeroControlInput ψ)) x‖ ^ 2 else 0) =
      ∑ a : Qubits firstWires.length, let φ := project firstWires a ψ
        chshExpect E (Matrix.vecMulVec φ (star φ)) := by
  dsimp only
  unfold forgottenCHSHCircuit
  let M := second.nativeCHSHInterference msgF msgG wire
  let branch (a : Qubits (shiftedReportWires firstWires).length) : ℝ :=
    ∑ y : Qubits (n + 1), if !y 0 then
      ‖runLayered M (project (shiftedReportWires firstWires) a (zeroControlInput ψ)) y‖ ^ 2 else 0
  calc
    _ = ∑ a, branch a := NativeForgottenReport.runWithForgottenReport_event (shiftedReportWires firstWires)
      M (zeroControlInput ψ) (fun y => !y 0)
    _ = ∑ a : Qubits firstWires.length, branch (shiftedReportEquiv firstWires a) :=
      (Equiv.sum_comp (shiftedReportEquiv firstWires) branch).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      unfold branch
      rw [project_shiftedReport, controlZero_event]
      exact second.nativeCHSHInterference_weight msgF msgG wire hHead (project firstWires a ψ)

end QSampVerif
