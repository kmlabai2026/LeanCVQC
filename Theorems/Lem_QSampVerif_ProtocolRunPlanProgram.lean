import Theorems.Lem_QSampVerif_ProtocolRunTapeProgram
import Theorems.Lem_QSampVerif_ProtocolPrivatePermutationProgram

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def runPlanHeader (v ell bits : ℕ) : Str :=
  tup [unary (7^v),unary bits,unary (4^ell),unary (14^ell)]

private theorem runDimensionWord_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v ell bits,
      f (runPlanHeader v ell bits) = MBQCDimensions.code (k.dimensions v) := by
  obtain ⟨geometry,hGeo,hg⟩ := oneRunGeometry_polytime
  obtain ⟨first,hFirst,hf⟩ := TupleFieldEmitter.extractField_polytime 0
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let constant := StringTransducers.rewriteBits k.code [] (fun _ => [])
  have hConstant : PolyTimeComputable constant := StringTransducers.rewriteBits_polytime ..
  let parameters (w : Str) := tup [tup [field 0 w,field 2 w,field 3 w],constant w]
  have hShort : PolyTimeComputable (fun w => tup [field 0 w,field 2 w,field 3 w]) := by
    apply tuple_polytime [field 0,field 2,field 3]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  refine ⟨first ∘ geometry ∘ parameters,hFirst.comp (hGeo.comp (hShort.tup2 hConstant)),?_⟩
  intro v ell bits
  let a : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  let w := runPlanHeader v ell bits
  have hGet (i : Fin 4) : field i w = a i := hF i a
  have hArgs : parameters w = tup [tup [unary (7^v),unary (4^ell),unary (14^ell)],k.code] := by
    change tup [tup [field 0 w,field 2 w,field 3 w],constant w] = _
    rw [hGet 0,hGet 2,hGet 3,show constant w = k.code by simp [constant,StringTransducers.rewriteBits]]
    rfl
  change first (geometry (parameters w)) = _
  rw [hArgs,hg,List.map_replicate]
  have hCopies : 0 < k.copies ell := Nat.mul_pos (by decide) (Nat.pow_pos (by cases k <;> decide))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hCopies.ne'
  rw [hn,List.replicate_succ]
  simpa only [tup,List.flatMap_cons,List.flatMap_nil,List.nil_append] using
    hf [] rfl (MBQCDimensions.code (k.dimensions v)) (tup (List.replicate n (MBQCDimensions.code (k.dimensions v))))

private theorem runLeafCount_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v ell bits,
      f (runPlanHeader v ell bits) = unary (k.realCopies ell) := by
  let i : Fin 4 := if k = .ccz then 3 else 2
  obtain ⟨field,hField,hf⟩ := tupField_polytime i
  refine ⟨field,hField,?_⟩
  intro v ell bits
  exact (hf ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]).trans (by cases k <;> rfl)

private theorem doubleUnary_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n, f (unary n) = unary (2*n) := by
  let double (w : Str) := id w ++ id w
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨double,hId.append hId,?_⟩
  intro n
  change unary n ++ unary n = unary (2*n)
  rw [Nat.two_mul]
  exact (List.replicate_add n n true).symm

/-- Build one private plan table from its order, priorities, and colors.
Every run of the roster uses the same provided permutation tape. -/
theorem preparationRunPlansFromWord_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ ell bits (raw : Str)
      (πTape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) πTape)
      let tape := preparationRunTapeFromWord k ell bits raw
      f (tup [runPlanHeader v ell bits,List.ofFn πTape,raw]) =
        tup ((preparationRunPlans v π tape).map MBQCCopyPlan.encode) := by
  obtain ⟨geom,hGeom,hg⟩ := runDimensionWord_polytime k
  obtain ⟨leaf,hLeaf,hl⟩ := runLeafCount_polytime k
  obtain ⟨double,hDouble,hd⟩ := doubleUnary_polytime
  obtain ⟨slices,hSlices,hs⟩ := preparationRunTapeFields_polytime
  obtain ⟨angles,hAngles,ha⟩ := k.preparationAngleWord_polytime
  obtain ⟨plans,hPlans,hp⟩ := mbqcPrivateCopyPlansFromTape_polytime
  choose inputField hInput hIF using (fun i : Fin 3 => tupField_polytime i)
  choose head hHead hH using (fun i : Fin 4 => tupField_polytime i)
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  let header := inputField 0
  let headField (i : Fin 4) := head i ∘ header
  have hHeadField (i : Fin 4) : PolyTimeComputable (headField i) := (hHead i).comp (hInput 0)
  let leaves := leaf ∘ header
  have hLeaves : PolyTimeComputable leaves := hLeaf.comp (hInput 0)
  let count := double ∘ leaves
  have hCount : PolyTimeComputable count := hDouble.comp hLeaves
  let rows := pair 0 ∘ geom ∘ header
  let cols := pair 1 ∘ geom ∘ header
  have hRows : PolyTimeComputable rows := (hPair 0).comp (hGeom.comp (hInput 0))
  have hCols : PolyTimeComputable cols := (hPair 1).comp (hGeom.comp (hInput 0))
  let precision := headField 1
  let priorityWidth (w : Str) := double (count w) ++ precision w
  have hPriorityWidth : PolyTimeComputable priorityWidth := (hDouble.comp hCount).append (hHeadField 1)
  let expand := StringTransducers.rewriteBits [] [] (fun _ => unary 6)
  have hExpand : PolyTimeComputable expand := StringTransducers.rewriteBits_polytime ..
  let permWidth (w : Str) := expand (headField 0 w) ++ precision w
  have hPermWidth : PolyTimeComputable permWidth := (hExpand.comp (hHeadField 0)).append (hHeadField 1)
  let slicesInput (w : Str) := tup [count w,precision w,inputField 2 w]
  have hSlicesInput : PolyTimeComputable slicesInput := by
    apply tuple_polytime [count,precision,inputField 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCount
    · exact hHeadField 1
    · exact hInput 2
  let secret (i : Fin 3) := inputField i ∘ slices ∘ slicesInput
  have hSecret (i : Fin 3) : PolyTimeComputable (secret i) := (hInput i).comp (hSlices.comp hSlicesInput)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let permSeed (w : Str) := tup [inputField 1 w,empty w,permWidth w]
  have hPermSeed : PolyTimeComputable permSeed := by
    apply tuple_polytime [inputField 1,empty,permWidth]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hInput 1
    · exact hEmpty
    · exact hPermWidth
  let anglesWord (w : Str) := angles (tup [headField 0 w,secret 0 w,permSeed w])
  have hAnglesWord : PolyTimeComputable anglesWord := by
    apply hAngles.comp
    apply tuple_polytime [headField 0,secret 0,permSeed]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hHeadField 0
    · exact hSecret 0
    · exact hPermSeed
  refine ⟨fun w => plans (tup [count w,leaves w,priorityWidth w,rows w,cols w,anglesWord w,secret 1 w,secret 2 w]),
    ?_,?_⟩
  · apply hPlans.comp
    apply tuple_polytime [count,leaves,priorityWidth,rows,cols,anglesWord,secret 1,secret 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hCount
    · exact hLeaves
    · exact hPriorityWidth
    · exact hRows
    · exact hCols
    · exact hAnglesWord
    · exact hSecret 1
    · exact hSecret 2
  · intro v hv ell bits raw πTape π tape
    let n := k.copies ell
    let hdw := runPlanHeader v ell bits
    let w := tup [hdw,List.ofFn πTape,raw]
    let a : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
    have hInputEq (i : Fin 3) : inputField i w = (![hdw,List.ofFn πTape,raw] : Fin 3 → Str) i :=
      hIF i ![hdw,List.ofFn πTape,raw]
    have hHeadEq (i : Fin 4) : headField i w = a i := by
      change head i (inputField 0 w) = _
      rw [show inputField 0 w = hdw from hInputEq 0]
      exact hH i a
    have hLeavesEq : leaves w = unary (k.realCopies ell) := by
      change leaf (inputField 0 w) = _
      rw [show inputField 0 w = hdw from hInputEq 0,hl]
    have hCountEq : count w = unary n := by
      change double (leaves w) = _
      rw [hLeavesEq,hd]
      rfl
    have hPriorityEq : priorityWidth w = unary (2*n+bits) := by
      change double (count w) ++ headField 1 w = _
      rw [hCountEq,hd,show headField 1 w = unary bits from hHeadEq 1]
      exact (List.replicate_add _ _ true).symm
    have hSecretEq (i : Fin 3) : secret i w = (![[tape.order],List.ofFn tape.priorities,List.ofFn tape.colors] : Fin 3 → Str) i := by
      change inputField i (slices (tup [count w,headField 1 w,inputField 2 w])) = _
      rw [hCountEq,show headField 1 w = unary bits from hHeadEq 1,show inputField 2 w = raw from hInputEq 2,hs k ell bits raw]
      exact hIF i ![[tape.order],List.ofFn tape.priorities,List.ofFn tape.colors]
    have hDim : geom (inputField 0 w) = MBQCDimensions.code (k.dimensions v) := by
      rw [show inputField 0 w = hdw from hInputEq 0,hg]
    have hRowEq : rows w = unary (k.dimensions v).1 := by
      change pair 0 (geom (inputField 0 w)) = _
      rw [hDim]
      exact hP 0 ![unary (k.dimensions v).1,unary (k.dimensions v).2]
    have hColEq : cols w = unary (k.dimensions v).2 := by
      change pair 1 (geom (inputField 0 w)) = _
      rw [hDim]
      exact hP 1 ![unary (k.dimensions v).1,unary (k.dimensions v).2]
    have hExpandEq (b : ℕ) : expand (unary b) = unary (6*b) := by
      rw [show 6*b = b*6 from Nat.mul_comm ..,show unary (b*6) = (List.replicate b (unary 6)).flatten
        from (List.flatten_replicate_replicate).symm]
      simp [expand,StringTransducers.rewriteBits,unary,List.flatMap_def]
    have hPermWidthEq : permWidth w = unary (2*(3*7^v)+bits) := by
      change expand (headField 0 w) ++ headField 1 w = _
      rw [show headField 0 w = unary (7^v) from hHeadEq 0,show headField 1 w = unary bits from hHeadEq 1,
        hExpandEq,show 6*7^v = 2*(3*7^v) by ring]
      exact (List.replicate_add _ _ true).symm
    let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
    have hAnglesEq : anglesWord w = mbqcAnglesWord real.angles := by
      change angles (tup [headField 0 w,secret 0 w,tup [inputField 1 w,empty w,permWidth w]]) = _
      rw [show headField 0 w = unary (7^v) from hHeadEq 0,show secret 0 w = [tape.order] from hSecretEq 0,
        show inputField 1 w = List.ofFn πTape from hInputEq 1,show empty w = unary 0 by simp [empty,StringTransducers.rewriteBits,unary],
        hPermWidthEq,ha v hv]
    have hGeo : (real.shape.rows,real.shape.columns) = k.dimensions v := (k.preparationCopyGeometry v π tape.order none).1
    have hR : (k.dimensions v).1 = real.shape.rows := congrArg Prod.fst hGeo.symm
    have hC : (k.dimensions v).2 = real.shape.columns := congrArg Prod.snd hGeo.symm
    change plans (tup [count w,leaves w,priorityWidth w,rows w,cols w,anglesWord w,secret 1 w,secret 2 w]) = _
    rw [hCountEq,hLeavesEq,hPriorityEq,hRowEq,hColEq,hAnglesEq,
      show secret 1 w = List.ofFn tape.priorities from hSecretEq 1,
      show secret 2 w = List.ofFn tape.colors from hSecretEq 2,hR,hC]
    exact hp n (k.realCopies ell) (2*n+bits) real.shape.rows real.shape.columns
      (by change k.realCopies ell ≤ 2*k.realCopies ell; omega)
      real.angles tape.priorities tape.colors

end QSampVerif
