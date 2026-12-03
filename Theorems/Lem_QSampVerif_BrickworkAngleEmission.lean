import Theorems.Lem_QSampVerif_MBQCPrivateCopyPlans
import Theorems.Lem_QSampVerif_RealCopyBrickworkSchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest MBQCPadWord

/-- A public row sweep with one programmed neighboring tile. All other
rows carry the zero angle of the idle tile. -/
def paintedBrickworkColumn (rows upper : ℕ) (top bottom : ZMod 8) : List (ZMod 8) :=
  List.ofFn fun row : Fin rows => if row.val = upper then top else if row.val = upper+1 then bottom else 0

/-- The literal ordered angle action at one placed tile is a paint of its
two physical neighboring rows. -/
theorem orderedBrickworkAngles_placed (leading pairs trailing : ℕ) (j : Fin pairs)
    (tile : BrickworkTileInstruction) (col : Fin 4) :
    List.ofFn (orderedBrickworkAngles leading pairs trailing (brickworkPlacedInstruction j tile) col) =
      paintedBrickworkColumn (leading+(pairs*2+trailing)) (leading+2*j.val)
        (tile.angles.1 col) (tile.angles.2 col) := by
  unfold paintedBrickworkColumn
  congr 1
  funext r
  let addr := brickworkRowAddresses leading pairs trailing
  obtain ⟨q,rfl⟩ := addr.surjective r
  have hAt (b : Bool) : (addr (.inl (j,b))).val = leading+2*j.val+b.toNat :=
    brickworkRowAddresses_pair leading pairs trailing j b
  have hMiss (q : (Fin pairs × Bool) ⊕ (Fin leading ⊕ Fin trailing))
      (hne : ∀ b, q ≠ .inl (j,b)) :
      (addr q).val ≠ leading+2*j.val ∧ (addr q).val ≠ leading+2*j.val+1 := by
    constructor
    · intro h
      apply hne false
      apply addr.injective
      exact Fin.ext (h.trans (hAt false).symm)
    · intro h
      apply hne true
      apply addr.injective
      exact Fin.ext (h.trans (hAt true).symm)
  change (match addr.symm (addr q) with
    | .inl (a,b) => if b then (brickworkPlacedInstruction j tile a).angles.2 col
      else (brickworkPlacedInstruction j tile a).angles.1 col
    | .inr _ => 0) = _
  rw [addr.symm_apply_apply]
  rcases q with ⟨a,b⟩ | u
  · by_cases ha : a = j
    · subst a
      cases b <;> simp [brickworkPlacedInstruction,hAt,addr]
    · have h := hMiss (.inl (a,b)) (by
        intro side he
        exact ha (congrArg Prod.fst (Sum.inl.inj he)))
      cases b <;> simp [brickworkPlacedInstruction,ha,h.1,h.2] <;> fin_cases col <;> rfl
  · have h := hMiss (.inr u) (by intro b he; cases he)
    simp [h.1,h.2]

def brickworkAngleCode (a : ZMod 8) : Str := List.ofFn (phaseBits a)

private theorem delta_hasProgram : HasProgram
    (fun a : Fin 2 → ℕ => if a 1 = a 0 then 0 else if a 1 = a 0+1 then 1 else 2) := by
  let lo := argument (0 : Fin 2)
  let i := argument (1 : Fin 2)
  have hOne : HasProgram (fun a : Fin 2 → ℕ => a 0+1) := add lo (constant 1)
  have hTwo : HasProgram (fun a : Fin 2 → ℕ => a 0+2) := add lo (constant 2)
  let f (a : Fin 2 → ℕ) := if a 1 < a 0 then 2 else if a 1 < a 0+1 then 0 else if a 1 < a 0+2 then 1 else 2
  have hf : HasProgram f :=
    ifLt i lo (constant 2) (ifLt i hOne (constant 0) (ifLt i hTwo (constant 1) (constant 2)))
  convert hf using 1
  funext a
  unfold f
  split_ifs <;> omega

/-- Serialize a whole column of the actual masked-angle table from unary
row coordinates and its two fixed-width angle codes. -/
theorem paintedBrickworkColumn_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ rows upper (top bottom : ZMod 8),
      f (tup [tup [unary upper,brickworkAngleCode top,brickworkAngleCode bottom],unary rows]) =
        mbqcAnglesWord (paintedBrickworkColumn rows upper top bottom) := by
  obtain ⟨index,hIndex,hi⟩ := delta_hasProgram
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  choose info hInfo hI using (fun i : Fin 3 => tupField_polytime i)
  let part (i : Fin 3) := info i ∘ field 0
  have hPart (i : Fin 3) : PolyTimeComputable (part i) := (hInfo i).comp (hField 0)
  let delta (w : Str) := index (tup [part 0 w,field 1 w])
  have hDelta : PolyTimeComputable delta := hIndex.comp ((hPart 0).tup2 (hField 1))
  let idle := StringTransducers.rewriteBits (brickworkAngleCode 0) [] (fun _ => [])
  have hIdle : PolyTimeComputable idle := StringTransducers.rewriteBits_polytime ..
  let table (w : Str) := tup [part 1 w,part 2 w,idle w]
  have hTable : PolyTimeComputable table := by
    apply tuple_polytime [part 1,part 2,idle]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hPart _
    · exact hPart _
    · exact hIdle
  let emit (w : Str) := selfDelim (lookup (tup [delta w,table w]))
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hLookup.comp (hDelta.tup2 hTable))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  refine ⟨f,hf,?_⟩
  intro rows upper top bottom
  let header := tup [unary upper,brickworkAngleCode top,brickworkAngleCode bottom]
  have hOne (i : Fin rows) :
      emit (tup [header,unary i.val]) =
        selfDelim (brickworkAngleCode (if i.val = upper then top else if i.val = upper+1 then bottom else 0)) := by
    let w := tup [header,unary i.val]
    have hP (j : Fin 3) : part j w = (![unary upper,brickworkAngleCode top,brickworkAngleCode bottom] : Fin 3 → Str) j := by
      change info j (field 0 w) = _
      rw [show field 0 w = header from hF 0 ![header,unary i.val]]
      exact hI j ![unary upper,brickworkAngleCode top,brickworkAngleCode bottom]
    have hD : delta w = unary (if i.val = upper then 0 else if i.val = upper+1 then 1 else 2) := by
      change index (tup [part 0 w,field 1 w]) = _
      rw [show part 0 w = unary upper from hP 0,show field 1 w = unary i.val from hF 1 ![header,unary i.val]]
      exact hi ![upper,i.val]
    have hT : table w = tup [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] := by
      change tup [part 1 w,part 2 w,idle w] = _
      rw [show part 1 w = brickworkAngleCode top from hP 1,show part 2 w = brickworkAngleCode bottom from hP 2,
        show idle w = brickworkAngleCode 0 by simp [idle,StringTransducers.rewriteBits]]
    change selfDelim (lookup (tup [delta w,table w])) = _
    rw [hD,hT]
    split_ifs
    · rw [hl [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] 0 (by simp)]
      rfl
    · rw [hl [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] 1 (by simp)]
      rfl
    · rw [hl [brickworkAngleCode top,brickworkAngleCode bottom,brickworkAngleCode 0] 2 (by simp)]
      rfl
  change f (tup [header,unary rows]) = _
  rw [hs]
  have hRange : List.range rows = (List.finRange rows).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  rw [hRange,List.flatMap_map,List.flatMap_congr (fun i _ => hOne i)]
  simp only [mbqcAnglesWord,paintedBrickworkColumn,tup,List.ofFn_eq_map,List.flatMap_map,brickworkAngleCode]

end QSampVerif
