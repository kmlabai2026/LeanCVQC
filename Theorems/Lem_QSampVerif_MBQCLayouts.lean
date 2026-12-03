import Theorems.Lem_QSampVerif_MBQCCopyInput
import Theorems.Lem_QSampVerif_MBQCNativeScheduleEncoding
import Theorems.Lem_QSampVerif_RSPMBQCCopyModes

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

abbrev MBQCDimensions := ℕ × ℕ

namespace MBQCDimensions

def code (d : MBQCDimensions) : Str := input (![d.1,d.2] : Fin 2 → ℕ)

def vertices (d : MBQCDimensions) : ℕ := d.2*d.1

def edgeRounds (d : MBQCDimensions) : ℕ := (brickworkEdges d.1 d.2).length

def terminalRounds (d : MBQCDimensions) : ℕ := if 0 < d.2 then d.1 else 0

def coreWidth (d : MBQCDimensions) : ℕ := MBQCQuantumGrid.width d.1 d.2

end MBQCDimensions

/-- Place each copy in the next vertex block, mask block, and consecutive
public rounds, after the original source and tag phase. -/
def mbqcCopyLayouts (firstVertex firstMask firstRound : ℕ) : List MBQCDimensions → List MBQCCopyLayout
  | [] => []
  | d :: ds => ⟨d.1,d.2,firstVertex,firstMask,firstRound⟩ ::
      mbqcCopyLayouts (firstVertex+d.vertices) (firstMask+d.vertices) (firstRound+d.edgeRounds) ds

theorem mbqcCopyLayouts_length (v m r : ℕ) (ds : List MBQCDimensions) :
    (mbqcCopyLayouts v m r ds).length = ds.length := by
  induction ds generalizing v m r with
  | nil => rfl
  | cons d ds ih => simp [mbqcCopyLayouts,ih]

/-- Exact amount of each preceding public block at the selected copy's
entry in the ordered list. -/
theorem mbqcCopyLayouts_at (v m r : ℕ) (ds : List MBQCDimensions) (i : ℕ) (hi : i < ds.length) :
    (mbqcCopyLayouts v m r ds)[i]'(by simpa only [mbqcCopyLayouts_length] using hi) =
      ⟨ds[i].1,ds[i].2,v + ((ds.take i).map MBQCDimensions.vertices).sum,
        m + ((ds.take i).map MBQCDimensions.vertices).sum,
        r + ((ds.take i).map MBQCDimensions.edgeRounds).sum⟩ := by
  induction ds generalizing v m r i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [mbqcCopyLayouts]
    | succ i =>
      have hi' : i < ds.length := Nat.lt_of_succ_lt_succ hi
      simp only [mbqcCopyLayouts,List.getElem_cons_succ,List.take_succ_cons,List.map_cons,List.sum_cons]
      rw [ih _ _ _ _ hi']
      simp only [Nat.add_assoc]

theorem mbqcSourceModes_width (copies : List HNTest.RSPCopyShape) :
    (HNTest.rspCopyModes copies).length =
      ((copies.map fun p => (p.rows,p.columns)).map MBQCDimensions.vertices).sum := by
  rw [HNTest.rspCopyModes_length,List.map_map]
  simp only [MBQCDimensions.vertices,Function.comp_def,Nat.mul_comm]

private theorem sumCopySizes_polytime {f : (Fin 2 → ℕ) → ℕ} (hF : HasProgram f)
    (size : MBQCDimensions → ℕ) (hSize : ∀ d, f ![d.1,d.2] = size d) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ ds : List MBQCDimensions,
      g (tup (ds.map MBQCDimensions.code)) = unary ((ds.map size).sum) := by
  obtain ⟨body,hBody,h⟩ := hF
  obtain ⟨g,hg,hs⟩ := StackMachineComposition.TupleMap.map_polytime hBody
  refine ⟨g,hg,fun ds => ?_⟩
  rw [hs,List.flatMap_map]
  have hRow (d : MBQCDimensions) : body d.code = unary (size d) := (h ![d.1,d.2]).trans (congrArg unary (hSize d))
  simp only [hRow]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,ih]
    exact (List.replicate_add _ _ true).symm

/-- Public graph geometry gives exact polynomial-time total resource
counts for the different phases of the complete preparation sweep. -/
theorem mbqcCopyTotals_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ds : List MBQCDimensions, f (tup (ds.map MBQCDimensions.code)) =
      tup [unary ((ds.map MBQCDimensions.vertices).sum),unary ((ds.map MBQCDimensions.edgeRounds).sum),
        unary ((ds.map MBQCDimensions.terminalRounds).sum),unary ((ds.map MBQCDimensions.coreWidth).sum)] := by
  obtain ⟨vertices,hVertices,hv⟩ := sumCopySizes_polytime (mul (argument 1) (argument 0)) MBQCDimensions.vertices (fun _ => rfl)
  obtain ⟨edges,hEdges,he⟩ := sumCopySizes_polytime brickworkEdgeCount_program MBQCDimensions.edgeRounds (fun _ => rfl)
  obtain ⟨term,hTerm,ht⟩ := sumCopySizes_polytime (ifLt (constant 0) (argument 1) (argument 0) (constant 0))
    MBQCDimensions.terminalRounds (fun _ => rfl)
  obtain ⟨width,hWidth,hw⟩ := sumCopySizes_polytime affineMBQCWidth_program MBQCDimensions.coreWidth (fun _ => rfl)
  refine ⟨fun w => tup [vertices w,edges w,term w,width w],tuple_polytime [vertices,edges,term,width] ?_,?_⟩
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hVertices
    · exact hEdges
    · exact hTerm
    · exact hWidth
  · intro ds
    dsimp only
    rw [hv,he,ht,hw]

end QSampVerif
