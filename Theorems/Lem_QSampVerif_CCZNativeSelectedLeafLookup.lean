import Theorems.Lem_QSampVerif_CCZNativeRosterRetained

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1850000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Extract a packet from any selected leaf of the original nested
preparation roster. The original CCZ leaves are selected by their
public tree positions, while four-ary jobs use their first records. -/
theorem cczRosterLeafPacketLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (roster leaves wireWords : List Str) (keys : Str)
      (job leaf row width : ℕ) (hJob : job < roster.length) (hLeaf : leaf < leaves.length),
      roster[job] = tup leaves → leaves[leaf] = tup [tup wireWords,keys] →
      row*width+width ≤ wireWords.length →
      f (tup [unary job,unary leaf,unary row,unary width,tup roster]) =
        tup ((wireWords.drop (row*width)).take width) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨packet,hPacket,hp⟩ := cczRosterPacketLookup_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let jobWord (w : Str) := lookup (tup [field 0 w,field 4 w])
  have hJobWord : PolyTimeComputable jobWord := hLookup.comp ((hField 0).tup2 (hField 4))
  let leafWord (w : Str) := lookup (tup [field 1 w,jobWord w])
  have hLeafWord : PolyTimeComputable leafWord := hLookup.comp ((hField 1).tup2 hJobWord)
  let smallRoster (w : Str) := selfDelim (selfDelim (leafWord w))
  have hRoster : PolyTimeComputable smallRoster := StringTransducers.selfDelim_polytime.comp
    (StringTransducers.selfDelim_polytime.comp hLeafWord)
  let args (w : Str) := tup [zero w,zero w,field 2 w,field 3 w,smallRoster w]
  have hArgs : PolyTimeComputable args := by
    apply UnaryTupleArithmetic.tuple_polytime [zero,zero,field 2,field 3,smallRoster]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hZero | exact hField _ | exact hRoster
  refine ⟨packet ∘ args,hPacket.comp hArgs,?_⟩
  intro roster leaves wires keys j l row width hj hl' hJ hL hFit
  let fields : Fin 5 → Str := ![unary j,unary l,unary row,unary width,tup roster]
  let w := tup (List.ofFn fields)
  have hAt (a : Fin 5) : field a w = fields a := hF a fields
  have hJ' : jobWord w = tup leaves := by
    change lookup (tup [field 0 w,field 4 w]) = _
    rw [show field 0 w = unary j from hAt 0,show field 4 w = tup roster from hAt 4,hl _ _ hj,hJ]
  have hL' : leafWord w = tup [tup wires,keys] := by
    change lookup (tup [field 1 w,jobWord w]) = _
    rw [show field 1 w = unary l from hAt 1,hJ',hl _ _ hl',hL]
  have hSmall : smallRoster w = tup [tup [tup [tup wires,keys]]] := by
    simp only [smallRoster,hL',tup,List.flatMap_singleton]
  have hZ : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
  change packet (tup [zero w,zero w,field 2 w,field 3 w,smallRoster w]) = _
  rw [hZ,hSmall,show field 2 w = unary row from hAt 2,show field 3 w = unary width from hAt 3]
  exact hp [tup [tup [tup wires,keys]]] wires keys [] 0 0 row width (by simp) rfl hFit

private theorem packetList_slice {width ambient : ℕ} (L : Fin 3 × Fin width → Fin ambient) (r : Fin 3) :
    let words := List.ofFn fun j : Fin (3*width) => unary (L (finProdFinEquiv.symm j)).val
    (words.drop (r.val*width)).take width = List.ofFn fun j : Fin width => unary (L (r,j)).val := by
  dsimp only
  have hBound : r.val*width+width ≤ 3*width := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right width r.isLt
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop]
    simp only [List.getElem_ofFn]
    apply congrArg (fun p => unary (L p).val)
    apply (finProdFinEquiv : Fin 3 × Fin width ≃ Fin (3*width)).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change r.val*width+i = i+width*r.val
    ac_rfl

/-- Read the actual three original packets of the selected CCZ leaf.
The chosen index is within the existing accepted leaf bank. -/
theorem cczRosterMagicLeafRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {width ambient : ℕ} (roster leaves : List Str) (keys : Str)
      (L : Fin 3 × Fin width → Fin ambient) (job leaf : ℕ)
      (hJob : job < roster.length) (hLeaf : leaf < leaves.length),
      roster[job] = tup leaves →
      leaves[leaf] = tup [wireList (List.ofFn (L ∘ (finProdFinEquiv : Fin 3 × Fin width ≃ Fin (3*width)).symm)),keys] →
      f (tup [unary job,unary leaf,unary width,tup roster]) =
        tup (List.ofFn fun r : Fin 3 => wireList (List.ofFn fun j => L (r,j))) := by
  obtain ⟨lookup,hLookup,hl⟩ := cczRosterLeafPacketLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let row (r : Fin 3) (_ : Str) := unary r.val
  have hRow (r : Fin 3) : PolyTimeComputable (row r) := by
    let constant := StringTransducers.rewriteBits (unary r.val) [] (fun _ => [])
    have he : constant = row r := by funext w; simp [constant,row,StringTransducers.rewriteBits]
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  let arg (r : Fin 3) (w : Str) := tup [field 0 w,field 1 w,row r w,field 2 w,field 3 w]
  have hArg (r : Fin 3) : PolyTimeComputable (arg r) := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0,field 1,row r,field 2,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hRow _
  let pack (w : Str) := tup (List.ofFn fun r => lookup (arg r w))
  have hPack : PolyTimeComputable pack := by
    have he : pack = fun w => tup ((List.ofFn fun r : Fin 3 => lookup ∘ arg r).map fun f => f w) := by
      funext w
      simp only [pack,List.map_ofFn,Function.comp_def]
    rw [he]
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hLookup.comp (hArg r)
  refine ⟨pack,hPack,?_⟩
  intro width ambient roster leaves keys L job leaf hJob hLeaf hJ hL
  let fields : Fin 4 → Str := ![unary job,unary leaf,unary width,tup roster]
  let w := tup (List.ofFn fields)
  let words := List.ofFn fun j : Fin (3*width) => unary (L ((finProdFinEquiv : Fin 3 × Fin width ≃ Fin (3*width)).symm j)).val
  have hL' : leaves[leaf] = tup [tup words,keys] := by
    simpa only [wireList,words,List.map_ofFn,Function.comp_def] using hL
  change pack w = _
  unfold pack
  apply congrArg tup
  apply congrArg List.ofFn
  funext r
  have hAt (j : Fin 4) : field j w = fields j := hF j fields
  have hBound : r.val*width+width ≤ words.length := by
    simp only [words,List.length_ofFn,← Nat.succ_mul]
    exact Nat.mul_le_mul_right width r.isLt
  change lookup (tup [field 0 w,field 1 w,unary r.val,field 2 w,field 3 w]) = _
  rw [hAt,hAt,hAt,hAt]
  change lookup (tup [unary job,unary leaf,unary r.val,unary width,tup roster]) = _
  rw [hl roster leaves words keys job leaf r.val width hJob hLeaf hJ hL' hBound]
  have hs := packetList_slice L r
  dsimp only at hs
  change (words.drop (r.val*width)).take width = _ at hs
  rw [hs]
  simp only [wireList,List.map_ofFn,Function.comp_def]

end QSampVerif.TriorthogonalCCZ
