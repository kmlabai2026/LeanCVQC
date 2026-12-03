import Theorems.Lem_QSampVerif_DistillationTreePads
import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_TupleSharedHeader

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

/-- The four X keys and four Z keys at one physical coordinate. The
public direction bit selects the forward or reversed CNOT bank. -/
def distillationPadColumn (rotate : Bool) (x z : Fin 4 → ZMod 2) : Str :=
  rotate :: (wordStr x ++ wordStr z)

private def digit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem digit_eq (a : ZMod 2) : digit (decide (a = 1)) = a := by decide +revert

private theorem distillationPadColumn_readout (b : Bool) (x z : Fin 4 → ZMod 2) :
    let w := distillationPadColumn b x z
    w.getD 0 false = b ∧
    (fun i : Fin 4 => digit (w.getD (1+i.val) false)) = x ∧
    (fun i : Fin 4 => digit (w.getD (5+i.val) false)) = z := by
  intro w
  refine ⟨rfl,?_,?_⟩
  · funext i
    rw [show w = b :: (wordStr x ++ wordStr z) from rfl,Nat.add_comm 1 i.val,List.getD_cons_succ]
    have h : i.val < (wordStr x).length := by simp [wordStr]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left h,List.getElem?_eq_getElem h]
    simp only [wordStr,List.getElem_ofFn,Option.getD_some]
    exact digit_eq (x i)
  · funext i
    rw [show w = b :: (wordStr x ++ wordStr z) from rfl,show 5+i.val = (4+i.val)+1 by omega,List.getD_cons_succ]
    have h : (wordStr x).length ≤ 4+i.val := by simp [wordStr]
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right h,show (wordStr x).length = 4 by simp [wordStr],
      Nat.add_sub_cancel_left]
    have hi : i.val < (wordStr z).length := by simp [wordStr]
    rw [List.getElem?_eq_getElem hi]
    simp only [wordStr,List.getElem_ofFn,Option.getD_some]
    exact digit_eq (z i)

/-- Apply the exact physical Clifford update to one aligned key column. -/
theorem distillationPadColumnUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (b : Bool) (x z : Fin 4 → ZMod 2),
      f (distillationPadColumn b x z) =
        wordStr (if b then propagateZLabels x else propagateXLabels x) ++
        wordStr (if b then propagateXLabels z else propagateZLabels z) := by
  let answer (w : Str) :=
    let b := w.getD 0 false
    let x (i : Fin 4) := digit (w.getD (1+i.val) false)
    let z (i : Fin 4) := digit (w.getD (5+i.val) false)
    wordStr (if b then propagateZLabels x else propagateXLabels x) ++
    wordStr (if b then propagateXLabels z else propagateZLabels z)
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 9 answer
  refine ⟨f,hf,?_⟩
  intro b x z
  let w := distillationPadColumn b x z
  have hLen : w.length ≤ 9 := by simp [w,distillationPadColumn,wordStr]
  obtain ⟨hb,hx,hz⟩ := distillationPadColumn_readout b x z
  change f w = _
  rw [h _ hLen]
  dsimp only [answer]
  rw [hb,hx,hz]

/-- The framed column table of all four physical key pairs. -/
def distillationPadColumnBank {n : ℕ} (pattern : Fin n → Bool) (x z : Fin 4 → Fin n → ZMod 2) : Str :=
  tup (List.ofFn fun j => distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j))

/-- Update all ciphertext columns in place, with the first output key
remaining live and the other three assigned to the measured copies. -/
theorem distillationPadBankUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (pattern : Fin n → Bool) (x z : Fin 4 → Fin n → ZMod 2),
      let p := mixedDistillationPadUpdate pattern (x,z)
      f (distillationPadColumnBank pattern x z) =
        tup (List.ofFn fun j => (wordStr (fun i => p.1 i j) ++ wordStr (fun i => p.2 i j))) := by
  obtain ⟨row,hRow,hr⟩ := distillationPadColumnUpdate_polytime
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hRow)
  refine ⟨f,hf,?_⟩
  intro n pattern x z p
  rw [distillationPadColumnBank,h]
  have hAt (j : Fin n) : row (distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j)) =
      wordStr (fun i => p.1 i j) ++ wordStr (fun i => p.2 i j) := by
    rw [hr]
    have hx : (if pattern j then propagateZLabels (fun i => x i j) else propagateXLabels (fun i => x i j)) =
        fun i => p.1 i j := by
      funext i
      rw [show p.1 i j = _ from mixedDistillationPadUpdate_shift pattern (x,z) i j]
      cases pattern j <;> fin_cases i <;> rfl
    have hz : (if pattern j then propagateXLabels (fun i => z i j) else propagateZLabels (fun i => z i j)) =
        fun i => p.2 i j := by
      funext i
      rw [show p.2 i j = _ from mixedDistillationPadUpdate_phase pattern (x,z) i j]
      cases pattern j <;> fin_cases i <;> rfl
    rw [hx,hz]
  have hBank : (List.ofFn (fun j => distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j))).map row =
      List.ofFn (fun j => wordStr (fun i => p.1 i j) ++ wordStr (fun i => p.2 i j)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hAt)
  change (List.ofFn (fun j => distillationPadColumn (pattern j) (fun i => x i j) (fun i => z i j))).flatMap
    (fun w => selfDelim (row w)) = _
  rw [← List.flatMap_map, hBank]
  rfl

end QSampVerif.Distillation
