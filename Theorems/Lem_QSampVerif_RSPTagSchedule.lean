import Definitions.Def_QSampVerif_mggGraph
import Theorems.Lem_QSampVerif_RSPAttemptReplay

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

abbrev RSPTagVertex (r : ℕ) := ZMod r × ZMod r
abbrev RSPTagEdge (r : ℕ) := RSPTagVertex r × Fin 4

/-- The four forward Margulis–Gabber–Galil maps. Their inverses determine
the incoming edges and are used to identify the individual qubit ports. -/
def rspTagForward (r : ℕ) (direction : Fin 4) : Equiv.Perm (RSPTagVertex r) where
  toFun v := ![(v.1 + 2 * v.2, v.2), (v.1 + (2 * v.2 + 1), v.2),
    (v.1, v.2 + 2 * v.1), (v.1, v.2 + (2 * v.1 + 1))] direction
  invFun v := ![(v.1 - 2 * v.2, v.2), (v.1 - (2 * v.2 + 1), v.2),
    (v.1, v.2 - 2 * v.1), (v.1, v.2 - (2 * v.1 + 1))] direction
  left_inv := by
    rintro ⟨x, y⟩
    fin_cases direction <;> simp
  right_inv := by
    rintro ⟨x, y⟩
    fin_cases direction <;> simp

/-- Position each outgoing and incoming incidence at a distinct private
tag qubit. This also gives two distinct ports for self-loops. -/
def rspTagPort (r : ℕ) : (RSPTagEdge r × Bool) ≃ (RSPTagVertex r × Fin 8) :=
  let encode : (Fin 4 ⊕ Fin 4) ≃ Fin 8 := finSumFinEquiv
  { toFun := fun e =>
      if e.2 then (rspTagForward r e.1.2 e.1.1, encode (.inr e.1.2))
      else (e.1.1, encode (.inl e.1.2))
    invFun := fun p =>
      match encode.symm p.2 with
      | .inl i => ((p.1, i), false)
      | .inr i => (((rspTagForward r i).symm p.1, i), true)
    left_inv := by
      rintro ⟨⟨v, i⟩, b⟩
      cases b <;> simp [encode]
    right_inv := by
      rintro ⟨v, j⟩
      obtain ⟨i, rfl⟩ := encode.surjective j
      cases i <;> simp [encode] }

theorem rspTagPort_left (r : ℕ) (e : RSPTagEdge r) : (rspTagPort r (e, false)).1 = e.1 := rfl

theorem rspTagPort_right (r : ℕ) (e : RSPTagEdge r) :
    (rspTagPort r (e, true)).1 = rspTagForward r e.2 e.1 := rfl

theorem rspTagEdge_distinct_ports (r : ℕ) (e : RSPTagEdge r) :
    rspTagPort r (e, false) ≠ rspTagPort r (e, true) := by
  intro h
  exact Bool.noConfusion (congrArg Prod.snd ((rspTagPort r).injective h))

/-- These incidences enumerate the same multigraph as Definition 3.14,
including multiplicities when modular arithmetic creates parallel edges. -/
theorem rspTagSchedule_eq_mggGraph (r : ℕ) [NeZero r] :
    (mggGraph r).edges = (Finset.univ : Finset (RSPTagVertex r)).val.bind fun v =>
      ((List.finRange 4).map fun i => s(v, rspTagForward r i v)) := by
  unfold mggGraph
  congr 1

/-- The verifier checks only equal X, Y, or Z tag bases. The Y eigenvalue
bit is the complement of the XOR of the two actual Bell report bits. -/
def rspTagEdgeAccepted (left right : Axis × Bool) (rawX rawZ : Bool) : Bool :=
  if left.1 = right.1 then
    if left.1 = X then xor left.2 right.2 == rawX
    else if left.1 = Y then xor left.2 right.2 == !(xor rawX rawZ)
    else if left.1 = Z then xor left.2 right.2 == rawZ
    else true
  else true

theorem rspTagEdgeAccepted_equal (w : Axis) (a b rawX rawZ : Bool) :
    rspTagEdgeAccepted (w, a) (w, b) rawX rawZ = true ↔
      (w = X → xor a b = rawX) ∧
      (w = Y → xor a b = !(xor rawX rawZ)) ∧
      (w = Z → xor a b = rawZ) := by
  fin_cases w <;> simp [rspTagEdgeAccepted, X, Y, Z, Fin.ext_iff]

theorem rspTagEdgeAccepted_mixed (left right : Axis × Bool) (rawX rawZ : Bool) (h : left.1 ≠ right.1) :
    rspTagEdgeAccepted left right rawX rawZ = true := if_neg h

/-- Lookup follows chronological keep order and uses one distinct qubit
per incidence, offset by the computation qubit at coordinate zero. -/
def rspTagPrivateLabel (r : ℕ) (log : RSPAttemptLog) (p : RSPTagVertex r × Fin 8) : Axis × Bool :=
  let index := p.1.1.val * r + p.1.2.val
  match log.retained.reverse[index]? with
  | none => (Z, false)
  | some kept => (kept.axes p.2.succ, kept.label p.2.succ)

def rspTagEdgeReportIndex (r : ℕ) (e : RSPTagEdge r) : ℕ :=
  2 * (4 * (e.1.1.val * r + e.1.2.val) + e.2.val)

def rspTagReplyAccepted (r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str) : Bool :=
  decide (8 * r ^ 2 ≤ raw.length) &&
    (List.finRange r).all fun x =>
      (List.finRange r).all fun y =>
        (List.finRange 4).all fun i =>
          let e : RSPTagEdge r := ((x.val, y.val), i)
          let j := rspTagEdgeReportIndex r e
          rspTagEdgeAccepted (rspTagPrivateLabel r log (rspTagPort r (e, false)))
            (rspTagPrivateLabel r log (rspTagPort r (e, true))) (raw.getD j false) (raw.getD (j + 1) false)

end QSampVerif.HNTest
