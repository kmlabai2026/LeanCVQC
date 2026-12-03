import Theorems.Lem_QSampVerif_FixedAdjacentMaskProgram
import Theorems.Lem_QSampVerif_NativeDynamicWireList

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def neighboringPositionsPass (n first : ℕ) : List ℕ :=
  (List.range (n-(first+1))).map (first+·)

/-- Each public insertion pass begins at its original row and sweeps
toward the last row, starting with the last pass in the rank table. -/
theorem fixedAdjacentPositions_passes (n : ℕ) :
    fixedAdjacentPositions n = (List.range n).reverse.flatMap (neighboringPositionsPass n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fixedAdjacentPositions,ih,List.range_succ_eq_map,List.reverse_cons,← List.map_reverse]
    simp only [List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.map_flatMap]
    have hAt (i : ℕ) : (neighboringPositionsPass n i).map (·+1) = neighboringPositionsPass (n+1) i.succ := by
      unfold neighboringPositionsPass
      rw [List.map_map,show n+1-(i.succ+1) = n-(i+1) by omega]
      congr 1
      funext j
      change (i+j)+1 = i.succ+j
      omega
    have hZero : neighboringPositionsPass (n+1) 0 = List.range n := by
      simp [neighboringPositionsPass]
    change ((List.range n).reverse.flatMap fun i => (neighboringPositionsPass n i).map (·+1)) ++ List.range n =
      ((List.range n).reverse.flatMap fun i => neighboringPositionsPass (n+1) i.succ) ++ neighboringPositionsPass (n+1) 0
    rw [hZero,List.flatMap_congr (fun i _ => hAt i)]

private theorem neighboringPositionsPass_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n first, f (tup [unary n,unary first]) = tup ((neighboringPositionsPass n first).map unary) := by
  obtain ⟨length,hLength,hl⟩ := sub (argument (0 : Fin 2)) (add (argument 1) (constant 1))
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let start := field 1 ∘ field 0
  have hStart : PolyTimeComputable start := (hField 1).comp (hField 0)
  let emit (w : Str) := selfDelim (start w ++ field 1 w)
  have hEmit : PolyTimeComputable emit :=
    StringTransducers.selfDelim_polytime.comp (hStart.append (hField 1))
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hId : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,length w]),hLoop.comp (hId.tup2 hLength),?_⟩
  intro n first
  let w := tup [unary n,unary first]
  have hEq : ident w = w := by simp [ident,StringTransducers.rewriteBits]
  have hLen : length w = unary (n-(first+1)) := hl ![n,first]
  have hOne (j : ℕ) : emit (tup [w,unary j]) = selfDelim (unary (first+j)) := by
    change selfDelim (field 1 (field 0 (tup [w,unary j])) ++ field 1 (tup [w,unary j])) = _
    rw [show field 0 (tup [w,unary j]) = w from hF 0 ![w,unary j],
      show field 1 (tup [w,unary j]) = unary j from hF 1 ![w,unary j],
      show field 1 w = unary first from hF 1 ![unary n,unary first]]
    exact congrArg selfDelim (List.replicate_add first j true).symm
  change loop (tup [ident w,length w]) = _
  rw [hEq,hLen,h,List.flatMap_congr (fun j _ => hOne j)]
  simp only [neighboringPositionsPass,tup,List.flatMap_map,List.map_map,Function.comp_def]

/-- Generate the fixed neighboring transposition addresses directly from
the unary wire count. The list contains no private rank data. -/
theorem fixedAdjacentPositions_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n,
      f (unary n) = tup ((fixedAdjacentPositions n).map unary) := by
  obtain ⟨pass,hPass,hp⟩ := neighboringPositionsPass_polytime
  obtain ⟨back,hBack,hb⟩ := sub (sub (argument (0 : Fin 2)) (constant 1)) (argument 1)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let visit (w : Str) := pass (tup [field 0 w,back w])
  have hVisit : PolyTimeComputable visit := hPass.comp ((hField 0).tup2 hBack)
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hVisit
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,ident w]),hLoop.comp (hIdent.tup2 hIdent),?_⟩
  intro n
  have hId : ident (unary n) = unary n := by simp [ident,StringTransducers.rewriteBits]
  have hAt (i : ℕ) : visit (tup [unary n,unary i]) = tup ((neighboringPositionsPass n (n-1-i)).map unary) := by
    change pass (tup [field 0 (tup [unary n,unary i]),back (tup [unary n,unary i])]) = _
    rw [show field 0 (tup [unary n,unary i]) = unary n from hF 0 ![unary n,unary i],
      show back (tup [unary n,unary i]) = unary (n-1-i) from hb ![n,i],hp]
  change loop (tup [ident (unary n),ident (unary n)]) = _
  rw [hId,hl,List.flatMap_congr (fun i _ => hAt i),fixedAdjacentPositions_passes]
  have hReverse : (List.range n).map (fun i => n-1-i) = (List.range n).reverse := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_reverse,List.length_range]
  rw [← hReverse]
  simp only [List.flatMap_map,tup,List.map_flatMap,List.flatMap_assoc]

end QSampVerif
