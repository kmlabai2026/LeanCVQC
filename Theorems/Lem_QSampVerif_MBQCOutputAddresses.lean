import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts
import Theorems.Lem_QSampVerif_NativeDynamicWireList

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

/-- Physical data positions for a terminal copy in row order. The base
is the chronological destination bank of the routed Bell interpreter. -/
def mbqcOutputWire {n : ℕ} (base : ℕ) (p : MBQCVerifierCopy) (hColumns : 0 < p.layout.columns)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) : Fin p.layout.rows ↪ Fin n where
  toFun r := ⟨base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val,by
    have hR := r.isLt
    have hLast : (p.layout.columns-1)*p.layout.rows+p.layout.rows = p.layout.columns*p.layout.rows := by
      rw [← Nat.succ_mul,show (p.layout.columns-1).succ = p.layout.columns by omega]
    omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    apply Fin.ext
    dsimp at hv
    omega

theorem mbqcOutputWire_isDataVertex {n : ℕ} (base : ℕ) (p : MBQCVerifierCopy) (hColumns : 0 < p.layout.columns)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) (r : Fin p.layout.rows) :
    (mbqcOutputWire base p hColumns hFit r).val =
      base+MBQCCopyLayout.vertexIndex p.layout.rows r.val (p.layout.columns-1) p.layout.firstVertex := by
  change base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val =
    base+(p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+r.val)
  omega

private theorem sumPrefix_succ_le {xs : List ℕ} {i j : ℕ} (hi : i < xs.length) (hij : i < j) :
    (xs.take i).sum + xs[i] ≤ (xs.take j).sum := by
  have hTake : (xs.take j).take (i+1) = xs.take (i+1) := by
    rw [List.take_take,Nat.min_eq_left (by omega : i+1 ≤ j)]
  have hSum : (xs.take (i+1)).sum = (xs.take i).sum + xs[i] := by
    rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton]
  rw [← hSum,← hTake]
  conv_rhs => rw [← List.take_append_drop (i+1) (xs.take j)]
  rw [List.sum_append]
  omega

/-- Distinct copies have disjoint terminal rows, even when their public
geometries differ and the selected real outputs skip trap copies. -/
theorem mbqcOutputWire_ofIncreasingCopies {n : ℕ} (base start : ℕ) (plans : List MBQCCopyPlan)
    (i j : Fin (mbqcVerifierCopies 0 0 start plans).length) (hij : i.val < j.val)
    (hiCols : 0 < (mbqcVerifierCopies 0 0 start plans)[i].layout.columns)
    (hjCols : 0 < (mbqcVerifierCopies 0 0 start plans)[j].layout.columns)
    (hI : base+(mbqcVerifierCopies 0 0 start plans)[i].layout.firstVertex+
      (mbqcVerifierCopies 0 0 start plans)[i].layout.columns*(mbqcVerifierCopies 0 0 start plans)[i].layout.rows ≤ n)
    (hJ : base+(mbqcVerifierCopies 0 0 start plans)[j].layout.firstVertex+
      (mbqcVerifierCopies 0 0 start plans)[j].layout.columns*(mbqcVerifierCopies 0 0 start plans)[j].layout.rows ≤ n)
    (r : Fin (mbqcVerifierCopies 0 0 start plans)[i].layout.rows) (s : Fin (mbqcVerifierCopies 0 0 start plans)[j].layout.rows) :
    (mbqcOutputWire base (mbqcVerifierCopies 0 0 start plans)[i] hiCols hI r).val <
      (mbqcOutputWire base (mbqcVerifierCopies 0 0 start plans)[j] hjCols hJ s).val := by
  let P := (mbqcVerifierCopies 0 0 start plans)[i]
  let Q := (mbqcVerifierCopies 0 0 start plans)[j]
  have hi : i.val < plans.length := by simpa only [mbqcVerifierCopies_length] using i.isLt
  let counts := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices
  have hFit : i.val < counts.length := by simpa only [counts,List.length_map] using hi
  have hLower : mbqcPlanVertices (plans.take i.val) + plans[i.val].dimensions.vertices ≤
      mbqcPlanVertices (plans.take j.val) := by
    simpa only [counts,mbqcPlanVertices,List.map_take,List.getElem_map] using sumPrefix_succ_le hFit hij
  have hSep : P.layout.firstVertex+P.layout.columns*P.layout.rows ≤ Q.layout.firstVertex := by
    dsimp only [P,Q]
    rw [mbqcVerifierCopies_at_zero start plans i,mbqcVerifierCopies_at_zero start plans j]
    exact hLower
  have hLast : (P.layout.columns-1)*P.layout.rows+P.layout.rows = P.layout.columns*P.layout.rows := by
    have hColumns : 0 < P.layout.columns := hiCols
    rw [← Nat.succ_mul,show (P.layout.columns-1).succ = P.layout.columns by omega]
  change base+P.layout.firstVertex+(P.layout.columns-1)*P.layout.rows+r.val <
    base+Q.layout.firstVertex+(Q.layout.columns-1)*Q.layout.rows+s.val
  have hR : r.val < P.layout.rows := r.isLt
  omega

/-- Serialize exactly the terminal data wires of one copy. This uses
the final column of the placed schedule and omits its scratch registers. -/
theorem mbqcOutputWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n base : ℕ) (p : MBQCVerifierCopy) (hColumns : 0 < p.layout.columns)
      (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n),
      f (input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ)) =
        wireList (List.ofFn (mbqcOutputWire base p hColumns hFit)) := by
  let Data := {p : ℕ × ℕ × MBQCVerifierCopy // 0 < p.2.2.layout.columns ∧
    p.2.1+p.2.2.layout.firstVertex+p.2.2.layout.columns*p.2.2.layout.rows ≤ p.1}
  let args (d : Data) : Fin 4 → ℕ := ![d.val.2.1,d.val.2.2.layout.firstVertex,d.val.2.2.layout.rows,d.val.2.2.layout.columns]
  let e (d : Data) := mbqcOutputWire d.val.2.1 d.val.2.2 d.property.1 d.property.2
  let width (a : Fin 4 → ℕ) := a 2
  let row (a : Fin 5 → ℕ) := a 0+a 1+(a 3-1)*a 2+a 4
  have hWidth : HasProgram width := argument 2
  have hRow : HasProgram row := add (add (add (argument 0) (argument 1))
    (mul (sub (argument 3) (constant 1)) (argument 2))) (argument 4)
  have hAt (d : Data) (i : Fin (width (args d))) : row (Fin.snoc (args d) i.val) = (e d i).val := by rfl
  obtain ⟨f,hf,hs⟩ := NativeDynamicWireList.wireList_polytime args hWidth e row hRow hAt
  exact ⟨f,hf,fun n base p hColumns hFit => hs ⟨(n,base,p),hColumns,hFit⟩⟩

end QSampVerif
