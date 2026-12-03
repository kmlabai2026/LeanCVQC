import Theorems.Lem_QSampVerif_RealCopyBrickworkHorizontal

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The two kinds of public action that take place during a brickwork sweep. -/
inductive RealCopyBrickworkAction (rows : ℕ) where
  | horizontal (angle : Fin rows → ZMod 8)
  | vertical (shifted : Bool)

/-- A physical horizontal step includes the raw encrypted report. A vertical
step applies the public matching and has no report. -/
inductive RealCopyBrickworkStep (rows : ℕ) where
  | horizontal (angle : Fin rows → ZMod 8) (record : RealCopyColumnRecord rows)
  | vertical (shifted : Bool)

namespace RealCopyBrickworkStep

def action {rows : ℕ} : RealCopyBrickworkStep rows → RealCopyBrickworkAction rows
  | .horizontal angle _ => .horizontal angle
  | .vertical shifted => .vertical shifted

def numMeasuredColumns {rows : ℕ} : RealCopyBrickworkStep rows → ℕ
  | .horizontal .. => 1
  | .vertical _ => 0

end RealCopyBrickworkStep

private def onRows {w rows : ℕ} (h : w = rows) : Qubits rows ≃ Qubits w :=
  Equiv.arrowCongr (finCongr h.symm) (Equiv.refl Bool)

noncomputable def realCopyVerticalOn {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) :
    Matrix (Qubits rows) (Qubits rows) ℂ :=
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (by cases shifted <;> simp [leading] <;> omega)
  let e := onRows width
  (realCopyVerticalMatching leading (brickworkPairs rows leading) (brickworkTrailing rows leading)).submatrix e e

private def transferVerticalKey {leading pairs trailing rows : ℕ}
    (h : leading + (pairs * 2 + trailing) = rows) (key : Fin rows → RealCopyWireKey) :
    Fin rows → RealCopyWireKey := fun i =>
  realCopyVerticalMatchingKey leading pairs trailing (key ∘ Fin.cast h) (Fin.cast h.symm i)

def realCopyVerticalOnKey {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (key : Fin rows → RealCopyWireKey) :
    Fin rows → RealCopyWireKey :=
  let leading := shifted.toNat
  let width := brickworkRowLayout_width rows leading (by cases shifted <;> simp [leading] <;> omega)
  transferVerticalKey width key

/-- The shifted matching changes only paired keys, using their original
ordered row addresses before the arithmetic width is transported. -/
theorem realCopyVerticalOnKey_apply {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (key : Fin rows → RealCopyWireKey) (r : Fin rows) :
    let leading := shifted.toNat
    let width := brickworkRowLayout_width rows leading (by cases shifted <;> simp [leading] <;> omega)
    let a := brickworkRowAddresses leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
    realCopyVerticalOnKey hr shifted key r =
      match a.symm (Fin.cast width.symm r) with
      | .inl (i,b) =>
        let left := key (Fin.cast width (a (.inl (i,false))))
        let right := key (Fin.cast width (a (.inl (i,true))))
        let k := updateCZ left.1 left.2 right.1 right.2
        if b then (k.2.2.1,k.2.2.2) else (k.1,k.2.1)
      | .inr _ => key r := by
  simp only [realCopyVerticalOnKey, transferVerticalKey, realCopyVerticalMatchingKey, Function.comp_apply]
  split
  · rename_i j side he
    rw [he]
    rfl
  · rename_i p he
    rw [he]
    simp

private theorem transferVertical_transport {leading pairs trailing rows : ℕ}
    (h : leading + (pairs * 2 + trailing) = rows) (key : Fin rows → RealCopyWireKey) :
    let e := onRows h
    let V := (realCopyVerticalMatching leading pairs trailing).submatrix e e
    ∃ c : ℂ, ‖c‖ = 1 ∧ V * realCopyRowPad key =
      c • (realCopyRowPad (transferVerticalKey h key) * V) := by
  subst rows
  let w := leading + (pairs * 2 + trailing)
  have hId (A : Matrix (Qubits w) (Qubits w) ℂ) :
      A.submatrix (onRows (rfl : w = w)) (onRows (rfl : w = w)) = A := by
    ext x y
    rfl
  have hKey : transferVerticalKey rfl key = realCopyVerticalMatchingKey leading pairs trailing key := by
    funext i
    rfl
  dsimp only
  rw [hId, hKey]
  exact realCopyVerticalMatching_transport leading pairs trailing key

/-- Every literal step uses its incoming physical pad and produces the stated
outgoing pad. The only reduction in squared norm is for a specified raw report. -/
def RealCopyBrickworkStep.stepKey {rows : ℕ} (hr : 2 ≤ rows) (s : RealCopyBrickworkStep rows)
    (key : Fin rows → RealCopyWireKey) : Fin rows → RealCopyWireKey :=
  match s with
  | .horizontal _ record => record.outgoingKey key
  | .vertical shifted => realCopyVerticalOnKey hr shifted key

noncomputable def RealCopyBrickworkStep.physical {rows : ℕ} (hr : 2 ≤ rows) (s : RealCopyBrickworkStep rows)
    (key : Fin rows → RealCopyWireKey) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  match s with
  | .horizontal angle record => realCopyColumnCiphertext (record.site angle key)
  | .vertical shifted => realCopyVerticalOn hr shifted

noncomputable def RealCopyBrickworkAction.logical {rows : ℕ} (hr : 2 ≤ rows) :
    RealCopyBrickworkAction rows → Matrix (Qubits rows) (Qubits rows) ℂ
  | .horizontal angle => realCopyLogicalHorizontal angle
  | .vertical shifted => realCopyVerticalOn hr shifted

theorem RealCopyBrickworkStep.transport {rows : ℕ} (hr : 2 ≤ rows) (s : RealCopyBrickworkStep rows)
    (key : Fin rows → RealCopyWireKey) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ s.numMeasuredColumns ∧
      s.physical hr key * realCopyRowPad key =
        c • (realCopyRowPad (s.stepKey hr key) * s.action.logical hr) := by
  cases s with
  | horizontal angle record =>
    simpa only [physical, stepKey, action, RealCopyBrickworkAction.logical, numMeasuredColumns, pow_one] using
      realCopyBrickworkHorizontal_transport record angle key
  | vertical shifted =>
    obtain ⟨c, hc, he⟩ := transferVertical_transport
      (brickworkRowLayout_width rows shifted.toNat (by cases shifted <;> simp <;> omega)) key
    exact ⟨c, by simp [hc, numMeasuredColumns], he⟩

/-- A fixed raw branch. Future physical instructions use the retained key
computed from the complete prefix of reports. -/
noncomputable def runRealCopyBrickwork {rows : ℕ} (hr : 2 ≤ rows)
    (key : Fin rows → RealCopyWireKey) :
    List (RealCopyBrickworkStep rows) → (Fin rows → RealCopyWireKey) × Matrix (Qubits rows) (Qubits rows) ℂ
  | [] => (key, 1)
  | s :: ss =>
    let tail := runRealCopyBrickwork hr (s.stepKey hr key) ss
    (tail.1, tail.2 * s.physical hr key)

noncomputable def realCopyBrickworkLogicalProduct {rows : ℕ} (hr : 2 ≤ rows)
    (ss : List (RealCopyBrickworkAction rows)) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  (ss.reverse.map (RealCopyBrickworkAction.logical hr)).prod

/-- The raw branch transport for an entire scheduled brickwork program. This
includes the factor for every raw measurement and the exact final retained key. -/
theorem runRealCopyBrickwork_transport {rows : ℕ} (hr : 2 ≤ rows)
    (key : Fin rows → RealCopyWireKey) (ss : List (RealCopyBrickworkStep rows)) :
    let result := runRealCopyBrickwork hr key ss
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ (ss.map RealCopyBrickworkStep.numMeasuredColumns).sum ∧
      result.2 * realCopyRowPad key =
        c • (realCopyRowPad result.1 *
          realCopyBrickworkLogicalProduct hr (ss.map RealCopyBrickworkStep.action)) := by
  induction ss generalizing key with
  | nil => exact ⟨1, by simp, by simp [runRealCopyBrickwork, realCopyBrickworkLogicalProduct]⟩
  | cons s ss ih =>
    obtain ⟨b, hb, hB⟩ := ih (s.stepKey hr key)
    obtain ⟨a, ha, hA⟩ := s.transport hr key
    refine ⟨a * b, ?_, ?_⟩
    · rw [norm_mul, mul_pow, ha, hb, ← pow_add]
      rfl
    · simp only [runRealCopyBrickwork, realCopyBrickworkLogicalProduct, List.map_cons, List.reverse_cons,
        List.map_append, List.map_nil, List.prod_append, List.prod_singleton]
      rw [Matrix.mul_assoc, hA, Matrix.mul_smul, ← Matrix.mul_assoc, hB, Matrix.smul_mul,
        smul_smul, Matrix.mul_assoc]
      rfl

end QSampVerif
