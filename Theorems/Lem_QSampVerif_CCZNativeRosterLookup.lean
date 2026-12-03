import Theorems.Lem_QSampVerif_CCZNativeTreePreparation
import Theorems.Lem_QSampVerif_MBQCOutputRecords
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The first accepted leaf of the selected four-ary job is the physical
root address used by the subsequent CCZ node. This extracts one packet's
address slice and reads no field from the private key record. -/
theorem cczRosterPacketLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (roster wireWords : List Str) (keys : Str) (tail : List Str)
      (base job row width : ℕ) (hJob : base+job < roster.length),
      roster[base+job] = tup (tup [tup wireWords,keys] :: tail) →
      row*width+width ≤ wireWords.length →
      f (tup [unary base,unary job,unary row,unary width,tup roster]) =
        tup ((wireWords.drop (row*width)).take width) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨offset,hOffset,ho⟩ := mul (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  obtain ⟨wireField,hWireField,hw⟩ := tupField_polytime (0 : Fin 2)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let job (w : Str) := lookup (tup [field 0 w ++ field 1 w,field 4 w])
  have hJob : PolyTimeComputable job := hLookup.comp (((hField 0).append (hField 1)).tup2 (hField 4))
  let first (w : Str) := lookup (tup [zero w,job w])
  have hFirst : PolyTimeComputable first := hLookup.comp (hZero.tup2 hJob)
  let start (w : Str) := offset (tup [field 2 w,field 3 w])
  have hStart : PolyTimeComputable start := hOffset.comp ((hField 2).tup2 (hField 3))
  let req (w : Str) := tup [tup [wireField (first w),start w],field 3 w]
  have hReq : PolyTimeComputable req := ((hWireField.comp hFirst).tup2 hStart).tup2 (hField 3)
  refine ⟨slice ∘ req,hSlice.comp hReq,?_⟩
  intro roster wires keys tail base j row width hj hRoot hFit
  let args : Fin 5 → Str := ![unary base,unary j,unary row,unary width,tup roster]
  let w := tup (List.ofFn args)
  have hAt (j : Fin 5) : field j w = args j := hF j args
  have hJobAt : job w = tup (tup [tup wires,keys] :: tail) := by
    change lookup (tup [field 0 w ++ field 1 w,field 4 w]) = _
    rw [show field 0 w = unary base from hAt 0,show field 1 w = unary j from hAt 1,
      show field 4 w = tup roster from hAt 4]
    have ha : unary base ++ unary j = unary (base+j) := (List.replicate_add base j true).symm
    rw [ha,hl _ _ hj,hRoot]
  have hFirstAt : first w = tup [tup wires,keys] := by
    change lookup (tup [zero w,job w]) = _
    have hz : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    rw [hz,hJobAt,hl _ _ (by simp)]
    rfl
  have hWire : wireField (first w) = tup wires := by
    rw [hFirstAt]
    exact hw ![tup wires,keys]
  have hStartAt : start w = unary (row*width) := by
    change offset (tup [field 2 w,field 3 w]) = _
    rw [show field 2 w = unary row from hAt 2,show field 3 w = unary width from hAt 3]
    exact ho ![row,width]
  change slice (tup [tup [wireField (first w),start w],field 3 w]) = _
  rw [hWire,hStartAt,show field 3 w = unary width from hAt 3]
  exact hs wires (row*width) width hFit

/-- Zero-based position of a node's first auxiliary job within a
full accepted preparation roster. `first` is the start of this tree's
auxiliary bank, after its separate evaluation resources. -/
def cczNodeRosterBase (first nodeIndex : ℕ) : ℕ := first+cczDistillationNodeJobs.length*nodeIndex

theorem cczNodeRosterBase_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ first j, f (tup [unary first,unary j]) = unary (cczNodeRosterBase first j) := by
  obtain ⟨f,hf,h⟩ := add (argument (0 : Fin 2)) (mul (constant cczDistillationNodeJobs.length) (argument 1))
  exact ⟨f,hf,fun first j => h ![first,j]⟩

end QSampVerif.TriorthogonalCCZ
