import Theorems.Lem_QSampVerif_NativeSharedCorePlacement

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement Steane
open scoped Classical

noncomputable section

/-- An amplitude depending only on the untouched wires factors out of a
native branch, including its padded report projection. -/
theorem SharedEvalRecord.Placed.step_factor {n m gates localGates reports : ℕ} {e : Fin n ↪ Fin m}
    {small : SharedEvalRecord n localGates reports} {large : SharedEvalRecord m gates reports}
    (hPlace : small.Placed e large) (ψ factor : QState m)
    (hOutside : ∀ x y : Qubits m, (∀ j ∉ Set.range e, x j = y j) → factor x = factor y) :
    sharedEvalCoreStep (fun x => factor x * ψ x) large =
      fun x => factor x * sharedEvalCoreStep ψ large x := by
  funext x
  have hc := hPlace.1
  let p := Fin.castLEEmb large.dataFits
  let c := embedCircuit (Fin.castLEEmb small.dataFits) small.circuit.circ
  change embedCircuit p large.circuit.circ = embedCircuit e c at hc
  have hFiber : (fun y : Qubits n => factor (replaceBits e x y) * ψ (replaceBits e x y)) =
      factor x • (fun y => ψ (replaceBits e x y)) := by
    funext y
    rw [hOutside (replaceBits e x y) x (fun j hj => replaceBits_outside e x y j hj)]
    rfl
  change (if desiredReport large.circuit.outW (x ∘ p) = large.reply then
    runLayered (embedCircuit p large.circuit.circ) (fun y => factor y * ψ y) x else 0) =
    factor x * (if desiredReport large.circuit.outW (x ∘ p) = large.reply then
      runLayered (embedCircuit p large.circuit.circ) ψ x else 0)
  rw [hc]
  by_cases h : desiredReport large.circuit.outW (x ∘ p) = large.reply
  · simp only [if_pos h,runEmbedded_apply e c,hFiber,runLayered_smul]
    rfl
  · simp only [if_neg h,mul_zero]

/-- Future resource amplitudes remain outside the active wires of every
command in a chronological native block, so the whole block preserves
their pointwise factor. -/
theorem sharedEvalCoreFold_factor {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ factor : QState m)
    (hOutside : ∀ x y : Qubits m, (∀ j ∉ Set.range e, x j = y j) → factor x = factor y) :
    large.foldl sharedEvalCoreStep (fun x => factor x * ψ x) =
      fun x => factor x * (large.foldl sharedEvalCoreStep ψ) x := by
  induction hPlaced generalizing ψ with
  | nil => rfl
  | cons h _ ih =>
    rw [List.foldl_cons,List.foldl_cons,h.step_factor _ _ hOutside]
    exact ih _

/-- A native record whose active wires avoid a region preserves
independence of the incoming amplitude from that region. -/
theorem SharedEvalRecord.Placed.step_ignores {n m gates localGates reports : ℕ} {e : Fin n ↪ Fin m}
    {small : SharedEvalRecord n localGates reports} {large : SharedEvalRecord m gates reports}
    (hPlace : small.Placed e large) (ψ : QState m) (later : Set (Fin m))
    (hDisjoint : ∀ j : Fin n, e j ∉ later)
    (hInput : ∀ x y : Qubits m, (∀ j ∉ later, x j = y j) → ψ x = ψ y) :
    ∀ x y : Qubits m, (∀ j ∉ later, x j = y j) → sharedEvalCoreStep ψ large x = sharedEvalCoreStep ψ large y := by
  intro x y hAgree
  let chart := wireSubsetBasisEquiv e
  have hData : (chart x).1 = (chart y).1 := funext fun j => hAgree (e j) (hDisjoint j)
  have hSlice : (fun z : Qubits n => ψ (chart.symm (z,(chart x).2))) =
      (fun z : Qubits n => ψ (chart.symm (z,(chart y).2))) := by
    funext z
    apply hInput
    intro j hj
    by_cases hOn : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hOn
      exact (congrFun (congrArg Prod.fst (chart.apply_symm_apply (z,(chart x).2))) i).trans
        ((congrFun (congrArg Prod.fst (chart.apply_symm_apply (z,(chart y).2))) i).symm)
    · let j' : {i : Fin m // i ∉ Set.range e} := ⟨j,hOn⟩
      have hx := congrFun (congrArg Prod.snd (chart.apply_symm_apply (z,(chart x).2))) j'
      have hy := congrFun (congrArg Prod.snd (chart.apply_symm_apply (z,(chart y).2))) j'
      exact hx.trans ((hAgree j hj).trans hy.symm)
  have hX := congrFun (hPlace.step_fiber ψ (chart x).2) (chart x).1
  have hY := congrFun (hPlace.step_fiber ψ (chart y).2) (chart y).1
  change sharedEvalCoreStep ψ large (chart.symm (chart x)) =
    sharedEvalCoreStep (fun z => ψ (chart.symm (z,(chart x).2))) small (chart x).1 at hX
  change sharedEvalCoreStep ψ large (chart.symm (chart y)) =
    sharedEvalCoreStep (fun z => ψ (chart.symm (z,(chart y).2))) small (chart y).1 at hY
  rw [Equiv.symm_apply_apply,hSlice,hData] at hX
  rw [Equiv.symm_apply_apply] at hY
  exact hX.trans hY.symm

end

end QSampVerif.NativeEvalProgram
