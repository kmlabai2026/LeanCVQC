import Theorems.Lem_QSampVerif_VerifierPrefixView
import Theorems.Lem_QSampVerif_StringTransducers

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Locate a round in a sequence of public copy lengths. Zero-round
copies are skipped. The index past all copies is their number. -/
def mbqcCopyAtRound : List ℕ → ℕ → ℕ × ℕ
  | [],round => (0,round)
  | size :: rest,round =>
    if round < size then (0,round)
    else let p := mbqcCopyAtRound rest (round-size); (p.1+1,p.2)

private theorem mbqcCopyAtRound_first (sizes : List ℕ) (r : ℕ) :
    (mbqcCopyAtRound sizes r).1 =
      ((List.range sizes.length).filter (fun j => decide ((sizes.take (j+1)).sum ≤ r))).length := by
  induction sizes generalizing r with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : r < n
    · rw [mbqcCopyAtRound,if_pos h]
      have hEmpty : ((List.range (n::ns).length).filter (fun j => decide (((n::ns).take (j+1)).sum ≤ r))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j _ hVote
        have hLe := of_decide_eq_true hVote
        change n+(ns.take j).sum ≤ r at hLe
        omega
      rw [hEmpty]
      rfl
    · rw [mbqcCopyAtRound,if_neg h]
      rw [List.length_cons,List.range_succ_eq_map]
      have hZero : decide (((n::ns).take (0+1)).sum ≤ r) = true := decide_eq_true (Nat.le_of_not_gt h)
      simp only [List.filter_cons,hZero,if_true,List.length_cons,List.filter_map,List.length_map]
      rw [ih]
      apply congrArg (fun l : List ℕ => l.length+1)
      apply List.filter_congr
      intro j _
      change decide ((ns.take (j+1)).sum ≤ r-n) = decide (n+(ns.take (j+1)).sum ≤ r)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega

theorem mbqcCopyAtRound_offset (sizes : List ℕ) (r : ℕ) :
    (mbqcCopyAtRound sizes r).2 = r-(sizes.take (mbqcCopyAtRound sizes r).1).sum := by
  induction sizes generalizing r with
  | nil => simp [mbqcCopyAtRound]
  | cons n ns ih =>
    by_cases h : r < n
    · simp [mbqcCopyAtRound,h]
    · simp only [mbqcCopyAtRound,if_neg h,List.take_succ_cons,List.sum_cons,ih]
      omega

theorem mbqcCopyAtRound_prefix_le (sizes : List ℕ) (r : ℕ) :
    (sizes.take (mbqcCopyAtRound sizes r).1).sum ≤ r := by
  induction sizes generalizing r with
  | nil => simp [mbqcCopyAtRound]
  | cons n ns ih =>
    by_cases h : r < n
    · simp [mbqcCopyAtRound,h]
    · simp only [mbqcCopyAtRound,if_neg h,List.take_succ_cons,List.sum_cons]
      have hb := ih (r-n)
      omega

theorem mbqcCopyAtRound_within {sizes : List ℕ} {r : ℕ} (h : r < sizes.sum) :
    ∃ i : Fin sizes.length, (mbqcCopyAtRound sizes r).1 = i.val ∧ (mbqcCopyAtRound sizes r).2 < sizes[i] := by
  induction sizes generalizing r with
  | nil => simp at h
  | cons n ns ih =>
    by_cases hn : r < n
    · exact ⟨0,by simp [mbqcCopyAtRound,hn],by simp [mbqcCopyAtRound,hn]⟩
    · have hr : r-n < ns.sum := by simp only [List.sum_cons] at h; omega
      obtain ⟨i,hi,hl⟩ := ih hr
      refine ⟨i.succ,?_⟩
      simp only [mbqcCopyAtRound,if_neg hn,Fin.val_succ,hi]
      exact ⟨trivial,hl⟩

private theorem countCopyFields_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ xs : List Str, f (tup xs) = unary xs.length := by
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨f,hf,?_⟩
  intro xs
  rw [h]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [one,StringTransducers.rewriteBits,ih,unary,List.replicate_succ]

private theorem completedCopies_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (sizes : List ℕ) (r : ℕ), f (tup [tup (sizes.map unary),unary r]) = unary (mbqcCopyAtRound sizes r).1 := by
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨count,hCount,hc⟩ := countCopyFields_polytime
  obtain ⟨test,hTest,hs⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 0) (constant 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let sizes := field 0 ∘ field 0
  let elapsed := field 1 ∘ field 0
  let succ := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hSucc : PolyTimeComputable succ := StringTransducers.rewriteBits_polytime ..
  let subtotal (w : Str) := StringTransducers.unpackTuple (take (tup [sizes w,succ (field 1 w)]))
  have hSubtotal : PolyTimeComputable subtotal := StringTransducers.unpackTuple_polytime.comp
    (hTake.comp (((hField 0).comp (hField 0)).tup2 (hSucc.comp (hField 1))))
  let finished (w : Str) := test (tup [elapsed w,subtotal w])
  have hDone : PolyTimeComputable finished := hTest.comp (((hField 1).comp (hField 0)).tup2 hSubtotal)
  obtain ⟨emit,hEmit,he⟩ := NativeTemplateStream.indexedRows_polytime hDone
  have hId : PolyTimeComputable (id : Str → Str) := by
    have heq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact heq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [w,count (field 0 w)]),hEmit.comp (hId.tup2 (hCount.comp (hField 0))),?_⟩
  intro ns r
  let words := ns.map unary
  let header := tup [tup words,unary r]
  have hSum (ns : List ℕ) : StringTransducers.unpackTuple (tup (ns.map unary)) = unary ns.sum := by
    rw [StringTransducers.unpackTuple_tup]
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.map_cons,List.flatten_cons,List.sum_cons,ih]
      exact (List.replicate_add n ns.sum true).symm
  have hRow (i : ℕ) (hi : i < ns.length) : finished (tup [header,unary i]) =
      if (ns.take (i+1)).sum ≤ r then [true] else [] := by
    let w := tup [header,unary i]
    have hHd : field 0 w = header := hF 0 ![header,unary i]
    have hI : field 1 w = unary i := hF 1 ![header,unary i]
    have hR : elapsed w = unary r := by
      change field 1 (field 0 w) = _
      rw [hHd]
      exact hF 1 ![tup words,unary r]
    have hSizes : sizes w = tup words := by
      change field 0 (field 0 w) = _
      rw [hHd]
      exact hF 0 ![tup words,unary r]
    have hNext : succ (field 1 w) = unary (i+1) := by rw [hI]; simp [succ,StringTransducers.rewriteBits,unary,List.replicate_succ]
    have hSub : subtotal w = unary (ns.take (i+1)).sum := by
      dsimp only [subtotal]
      rw [hSizes,hNext,ht _ _ (by simpa only [words,List.length_map] using Nat.succ_le_of_lt hi)]
      change StringTransducers.unpackTuple (tup ((ns.map unary).take (i+1))) = _
      rw [← List.map_take,hSum]
    change test (tup [elapsed w,subtotal w]) = _
    rw [hR,hSub,show test (tup [unary r,unary (ns.take (i+1)).sum]) =
      unary (if r < (ns.take (i+1)).sum then 0 else 1) from hs ![r,(ns.take (i+1)).sum]]
    by_cases h : (ns.take (i+1)).sum ≤ r <;> simp [h,unary,show r < (ns.take (i+1)).sum ↔ ¬ (ns.take (i+1)).sum ≤ r by omega]
  change emit (tup [header,count (field 0 header)]) = _
  rw [show field 0 header = tup words from hF 0 ![tup words,unary r],hc,show words.length = ns.length by simp [words],he,
    mbqcCopyAtRound_first]
  rw [List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  induction List.range ns.length with
  | nil => rfl
  | cons i is ih => by_cases h : (ns.take (i+1)).sum ≤ r <;> simp [unary,List.replicate_succ,h,ih]

/-- Read the active copy and its local offset from the absolute round. -/
theorem mbqcCopyAtRound_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (sizes : List ℕ) (r : ℕ), f (tup [tup (sizes.map unary),unary r]) =
      tup [unary (mbqcCopyAtRound sizes r).1,unary (mbqcCopyAtRound sizes r).2] := by
  obtain ⟨completed,hCompleted,hc⟩ := completedCopies_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let sum (w : Str) := StringTransducers.unpackTuple (take (tup [field 0 w,completed w]))
  have hSum : PolyTimeComputable sum := StringTransducers.unpackTuple_polytime.comp
    (hTake.comp ((hField 0).tup2 hCompleted))
  let localRound (w : Str) := subtract (tup [field 1 w,sum w])
  have hLocal : PolyTimeComputable localRound := hSubtract.comp ((hField 1).tup2 hSum)
  refine ⟨fun w => tup [completed w,localRound w],hCompleted.tup2 hLocal,?_⟩
  intro sizes r
  let w := tup [tup (sizes.map unary),unary r]
  let i := (mbqcCopyAtRound sizes r).1
  have h₀ : field 0 w = tup (sizes.map unary) := hF 0 ![tup (sizes.map unary),unary r]
  have h₁ : field 1 w = unary r := hF 1 ![tup (sizes.map unary),unary r]
  have hI : completed w = unary i := hc sizes r
  have hi : i ≤ (sizes.map unary).length := by
    rw [List.length_map,show i = _ from mbqcCopyAtRound_first sizes r]
    simpa only [List.length_range] using (List.length_filter_le (fun j => decide ((sizes.take (j+1)).sum ≤ r))
      (List.range sizes.length))
  have hUnary (xs : List ℕ) : StringTransducers.unpackTuple (tup (xs.map unary)) = unary xs.sum := by
    rw [StringTransducers.unpackTuple_tup]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.flatten_cons,List.sum_cons,ih]
      exact (List.replicate_add x xs.sum true).symm
  have hSumEq : sum w = unary (sizes.take i).sum := by
    dsimp only [sum]
    rw [h₀,hI,ht _ _ hi,← List.map_take,hUnary]
  have hLocalEq : localRound w = unary (mbqcCopyAtRound sizes r).2 := by
    dsimp only [localRound]
    rw [h₁,hSumEq,mbqcCopyAtRound_offset]
    exact hs ![r,(sizes.take i).sum]
  change tup [completed w,localRound w] = _
  rw [hI,hLocalEq]

end QSampVerif
