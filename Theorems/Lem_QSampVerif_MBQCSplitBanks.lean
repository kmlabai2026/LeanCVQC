import Theorems.Lem_QSampVerif_MBQCHonestCopySchedule
import Theorems.Lem_QSampVerif_NativeDynamicWireList
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity UnaryTupleArithmetic NativeRoundSerializer

private def splitIndex (area data work i : ℕ) : ℕ := if i < area then data+i else work+(i-area)

/-- Place a compact copy inside separate shared data and scratch banks.
The data addresses are the original contiguous retained computation order. -/
def mbqcSplitPlacement {n : ℕ} (area data work : ℕ)
    (hData : data+area ≤ work) (hWork : work+area*7 ≤ n) : Fin (area+area*7) ↪ Fin n where
  toFun i := ⟨splitIndex area data work i.val,by
    have hi := i.isLt
    unfold splitIndex
    split <;> omega⟩
  inj' := by
    intro i j he
    have hEq := congrArg Fin.val he
    change splitIndex area data work i.val = splitIndex area data work j.val at hEq
    apply Fin.ext
    by_cases hi : i.val < area <;> by_cases hj : j.val < area <;> simp only [splitIndex,hi,hj,if_true,if_false] at hEq <;> omega

theorem mbqcSplitPlacement_data {n : ℕ} (rows cols data work : ℕ)
    (hData : data+cols*rows ≤ work) (hWork : work+(cols*rows)*7 ≤ n) (r : Fin rows) (c : Fin cols) :
    (mbqcSplitPlacement (cols*rows) data work hData hWork ((MBQCQuantumGrid.affine rows cols).data (r,c))).val =
      data + (r.val + rows*c.val) := by
  change splitIndex (cols*rows) data work ((MBQCQuantumGrid.affine rows cols).data (r,c)).val = _
  have hV := (MBQCQuantumGrid.vertexEquiv rows cols (r,c)).isLt
  change r.val + rows*c.val < cols*rows at hV
  rw [MBQCQuantumGrid.affine_data,splitIndex,if_pos hV]

theorem mbqcSplitPlacement_work {n : ℕ} (rows cols data work : ℕ)
    (hData : data+cols*rows ≤ work) (hWork : work+(cols*rows)*7 ≤ n) (r : Fin rows) (c : Fin cols) (j : Fin 7) :
    (mbqcSplitPlacement (cols*rows) data work hData hWork ((MBQCQuantumGrid.affine rows cols).work ((r,c),j))).val =
      work + (j.val + 7*(r.val+rows*c.val)) := by
  change splitIndex (cols*rows) data work ((MBQCQuantumGrid.affine rows cols).work ((r,c),j)).val = _
  rw [MBQCQuantumGrid.affine_work,splitIndex,if_neg (by omega),Nat.add_sub_cancel_left]

private def SplitSpec := { p : ℕ × ℕ × ℕ × ℕ // p.2.1+p.1 ≤ p.2.2.1 ∧ p.2.2.1+p.1*7 ≤ p.2.2.2 }

/-- Emit the exact wire map used to connect a native MBQC round to the
public output block of the source prover. -/
theorem mbqcSplitPlacement_word_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (area data work n : ℕ) (hData : data+area ≤ work) (hWork : work+area*7 ≤ n),
      f (input (![area,data,work] : Fin 3 → ℕ)) =
        wireList (List.ofFn (mbqcSplitPlacement area data work hData hWork)) := by
  let args (d : SplitSpec) : Fin 3 → ℕ := ![d.val.1,d.val.2.1,d.val.2.2.1]
  let e (d : SplitSpec) := mbqcSplitPlacement d.val.1 d.val.2.1 d.val.2.2.1 d.property.1 d.property.2
  let width (a : Fin 3 → ℕ) := a 0 + a 0*7
  let value (a : Fin 4 → ℕ) := splitIndex (a 0) (a 1) (a 2) (a 3)
  have hWidth : HasProgram width := add (argument 0) (mul (argument 0) (constant 7))
  have hVal : HasProgram value := ifLt (argument 3) (argument 0) (add (argument 1) (argument 3))
    (add (argument 2) (sub (argument 3) (argument 0)))
  have hAt (d : SplitSpec) (i : Fin (width (args d))) : value (Fin.snoc (args d) i.val) = (e d i).val := by
    rfl
  obtain ⟨f,hf,hs⟩ := NativeDynamicWireList.wireList_polytime args hWidth e value hVal hAt
  exact ⟨f,hf,fun area data work n hData hWork => hs ⟨(area,data,work,n),hData,hWork⟩⟩

end QSampVerif
