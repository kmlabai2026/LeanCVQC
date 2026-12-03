import Theorems.Lem_QSampVerif_MBQCCopyModes
import Theorems.Lem_QSampVerif_RealCopyBrickworkSchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

def RealCopyBrickworkAction.angleColumn {rows : ℕ} : RealCopyBrickworkAction rows → Option (Fin rows → ZMod 8)
  | .horizontal a => some a
  | .vertical _ => none

def brickworkAngleColumns {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) : List (Fin rows → ZMod 8) :=
  (realCopyBrickworkActions h strips).filterMap RealCopyBrickworkAction.angleColumn

@[simp] theorem brickworkAngleColumns_length {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) :
    (brickworkAngleColumns h strips).length = 8*strips.length := by
  induction strips with
  | nil => rfl
  | cons s ss ih =>
    change (List.filterMap RealCopyBrickworkAction.angleColumn
      ((realCopyStripActions h false s.even ++ realCopyStripActions h true s.odd) ++ realCopyBrickworkActions h ss)).length = _
    simp only [List.filterMap_append,List.length_append,List.length_cons,realCopyStripActions,
      List.filterMap_cons,RealCopyBrickworkAction.angleColumn,List.filterMap_nil,List.length_nil,brickworkAngleColumns] at ih ⊢
    omega

private theorem angleBank_length {rows : ℕ} (columns : List (Fin rows → ZMod 8)) :
    (columns.flatMap List.ofFn).length = columns.length*rows := by
  induction columns with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem angleBank_at {rows : ℕ} (columns : List (Fin rows → ZMod 8))
    (c : ℕ) (hc : c < columns.length) (r : Fin rows) :
    (columns.flatMap List.ofFn)[c*rows+r.val]? = some (columns[c] r) := by
  induction columns generalizing c with
  | nil => simp at hc
  | cons h tail ih =>
    cases c with
    | zero =>
      have hr : r.val < (List.ofFn h).length := by simp
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem?_append_left hr,List.getElem?_eq_getElem hr,List.getElem_ofFn]
      rfl
    | succ c =>
      have ht : c < tail.length := by simpa using hc
      have hOff : (List.ofFn h).length ≤ (c+1)*rows+r.val := by rw [List.length_ofFn,Nat.succ_mul]; omega
      simp only [List.flatMap_cons]
      rw [List.getElem?_append_right hOff,List.length_ofFn,show (c+1)*rows+r.val-rows = c*rows+r.val by rw [Nat.succ_mul]; omega]
      exact ih c ht

/-- Serialize the compiled brickwork angles in the same column-major
order as the source preparation and masked key table. The terminal
column reserves a zero entry on each row and sends its own pad command. -/
def brickworkMBQCAngles {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) : List (ZMod 8) :=
  (brickworkAngleColumns h strips).flatMap List.ofFn ++ List.replicate rows 0

theorem brickworkMBQCAngles_length {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) :
    (brickworkMBQCAngles h strips).length = rows*(8*strips.length+1) := by
  simp only [brickworkMBQCAngles,List.length_append,angleBank_length,brickworkAngleColumns_length,List.length_replicate]
  rw [Nat.mul_succ,Nat.mul_comm rows (8*strips.length)]

theorem brickworkMBQCAngles_at {rows : ℕ} (h : 2 ≤ rows) (strips : List (BrickworkStripPair rows))
    (c : ℕ) (hc : c < (brickworkAngleColumns h strips).length) (r : Fin rows) :
    (brickworkMBQCAngles h strips).getD (c*rows+r.val) 0 = (brickworkAngleColumns h strips)[c] r := by
  have hAt := angleBank_at (brickworkAngleColumns h strips) c hc r
  obtain ⟨hI,_⟩ := List.getElem?_eq_some_iff.mp hAt
  have hSome : (brickworkMBQCAngles h strips)[c*rows+r.val]? = some ((brickworkAngleColumns h strips)[c] r) := by
    rw [brickworkMBQCAngles,List.getElem?_append_left hI,hAt]
  rw [List.getD_eq_getElem?_getD,hSome]
  rfl

def compiledMBQCCopyPlan {n : ℕ} (c : Layered n) (slots : ℕ) (color : Option Bool) : MBQCCopyPlan :=
  let ss := brickworkFixedStrips c slots
  ⟨⟨n+2,8*ss.length+1,color⟩,brickworkMBQCAngles (by omega) ss⟩

theorem compiledMBQCCopyPlan_valid {n : ℕ} (c : Layered n) (slots : ℕ) (color : Option Bool) :
    (compiledMBQCCopyPlan c slots color).Valid := by
  intro _
  exact brickworkMBQCAngles_length _ _

theorem compiledMBQCCopyPlan_publicGeometry {n : ℕ} (c : Layered n) (slots : ℕ) (color : Option Bool)
    (h : (brickworkCompiledStrips c).length ≤ slots) :
    (compiledMBQCCopyPlan c slots color).shape.rows = n+2 ∧ (compiledMBQCCopyPlan c slots color).shape.columns = 8*slots+1 := by
  exact ⟨rfl,by simp only [compiledMBQCCopyPlan,brickworkFixedStrips_length c slots h]⟩

end QSampVerif
