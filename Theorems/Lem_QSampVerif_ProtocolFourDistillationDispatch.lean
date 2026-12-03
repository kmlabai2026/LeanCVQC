import Theorems.Lem_QSampVerif_ProtocolFourDistillationHorizon
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation

/-- The four-ary stage processes the applicable jobs in their original
roster order. Each selected job keeps its global preparation index. -/
def fourPreparationJobIndices (jobs : List PreparationTreeKind) : List ℕ :=
  (List.range jobs.length).filter (fun j => decide (jobs.getD j .ccz ≠ .ccz))

private theorem fourPreparationJobIndices_map (jobs : List PreparationTreeKind) :
    (fourPreparationJobIndices jobs).map (fun j => jobs.getD j .ccz) =
      jobs.filter (fun k => decide (k ≠ .ccz)) := by
  have hBase : (List.range jobs.length).map (fun j => jobs.getD j .ccz) = jobs := by
    apply List.ext_getElem
    · simp
    · intro j hj hJ
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hJ]
  conv_rhs => rw [← hBase]
  simp only [fourPreparationJobIndices,List.filter_map,Function.comp_def]

theorem fourPreparationJobIndices_length (jobs : List PreparationTreeKind) :
    (fourPreparationJobIndices jobs).length = (jobs.filter (fun k => decide (k ≠ .ccz))).length := by
  have h := congrArg List.length (fourPreparationJobIndices_map jobs)
  rwa [List.length_map] at h

theorem fourPreparationJobIndices_valid (jobs : List PreparationTreeKind) (j : ℕ)
    (h : j ∈ fourPreparationJobIndices jobs) :
    j < jobs.length ∧ jobs.getD j .ccz ≠ .ccz := by
  obtain ⟨hAt,hKind⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp hAt,of_decide_eq_true hKind⟩

/-- Select original unary roster indices satisfying any fixed predicate on
the five public preparation kinds. -/
theorem preparationJobIndices_polytime (keep : PreparationTreeKind → Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ jobs : List PreparationTreeKind,
      f (preparationJobsCode jobs) =
        tup (((List.range jobs.length).filter fun j => keep (jobs.getD j .ccz)).map unary) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨length,hLength,hc⟩ := NativeProgramEncoding.count_rows_polytime
  let only (w : Str) := unary ((if w = PreparationTreeKind.zero.code then keep .zero
    else if w = PreparationTreeKind.plus.code then keep .plus
    else if w = PreparationTreeKind.hadamard.code then keep .hadamard
    else if w = PreparationTreeKind.cnotPair.code then keep .cnotPair
    else keep .ccz).toNat)
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 3 only
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let code (w : Str) := lookup (tup [pair 1 w,pair 0 w])
  have hCode : PolyTimeComputable code := hLookup.comp ((hPair 1).tup2 (hPair 0))
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let choices (w : Str) := tup [empty w,selfDelim (pair 1 w)]
  have hChoices : PolyTimeComputable choices := hEmpty.tup2 (StringTransducers.selfDelim_polytime.comp (hPair 1))
  let emit (w : Str) := lookup (tup [flag (code w),choices w])
  have hEmit : PolyTimeComputable emit := hLookup.comp ((hFlag.comp hCode).tup2 hChoices)
  obtain ⟨loop,hLoop,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let same := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hSame : PolyTimeComputable same := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [same w,length w]),hLoop.comp (hSame.tup2 hLength),?_⟩
  intro jobs
  let codes := jobs.map PreparationTreeKind.code
  let hdr := tup codes
  have hSame' : same hdr = hdr := by simp [same,StringTransducers.rewriteBits]
  have hLen : length hdr = unary jobs.length := (hc codes).trans (congrArg unary (List.length_map ..))
  have hDigit (k : PreparationTreeKind) : flag k.code = unary (keep k).toNat := by
    rw [hf _ (by cases k <;> decide)]
    cases k <;> rfl
  have hAt (j : ℕ) (hj : j < jobs.length) :
      emit (tup [hdr,unary j]) = if keep (jobs.getD j .ccz) then selfDelim (unary j) else [] := by
    let w := tup [hdr,unary j]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary j]
    have h1 : pair 1 w = unary j := hP 1 ![hdr,unary j]
    have he : code w = (jobs.getD j .ccz).code := by
      change lookup (tup [pair 1 w,pair 0 w]) = _
      rw [h0,h1,show hdr = tup codes from rfl,hl _ _ (by simpa only [codes,List.length_map] using hj)]
      simp only [codes,List.getElem_map,List.getD_eq_getElem _ _ hj]
    have hChoices' : choices w = tup [[],selfDelim (unary j)] := by
      change tup [empty w,selfDelim (pair 1 w)] = _
      have hz : empty w = [] := by
        have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
        simp only [empty,StringTransducers.rewriteBits,h,List.append_nil]
      rw [h1,hz]
    change lookup (tup [flag (code w),choices w]) = _
    rw [he,hDigit,hChoices']
    cases h : keep (jobs.getD j .ccz)
    · exact hl _ 0 (by simp)
    · exact hl _ 1 (by simp)
  change loop (tup [same hdr,length hdr]) = _
  rw [hSame',hLen,hs,List.flatMap_congr (fun j hj => hAt j (List.mem_range.mp hj))]
  have hFilter (ls : List ℕ) :
      ls.flatMap (fun j => if keep (jobs.getD j .ccz) then selfDelim (unary j) else []) =
        (ls.filter (fun j => keep (jobs.getD j .ccz))).flatMap (selfDelim ∘ unary) := by
    induction ls with
    | nil => rfl
    | cons j ls ih =>
      rw [List.flatMap_cons,ih,List.filter_cons]
      cases keep (jobs.getD j .ccz) <;> simp [Function.comp_def]
  rw [hFilter]
  simp only [tup,List.flatMap_map,Function.comp_def]

/-- List the selected four-ary jobs as original unary roster indices. -/
theorem fourPreparationJobIndices_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs : List PreparationTreeKind, f (preparationJobsCode jobs) =
      tup ((fourPreparationJobIndices jobs).map unary) :=
  preparationJobIndices_polytime (fun k => decide (k ≠ .ccz))

/-- The global round number selects a preparation job and its local
bottom-up node number. The reply history does not affect either index. -/
def fourDistillationRoundAddress (jobs : List PreparationTreeKind) (depth round : ℕ) : ℕ × ℕ :=
  let t := distillationRounds depth
  ((fourPreparationJobIndices jobs).getD (round/t) 0,round%t)

theorem fourDistillationRoundAddress_valid (jobs : List PreparationTreeKind) (depth round : ℕ)
    (h : round < ((fourPreparationJobIndices jobs).length)*distillationRounds depth) :
    let addr := fourDistillationRoundAddress jobs depth round
    addr.1 < jobs.length ∧ jobs.getD addr.1 .ccz ≠ .ccz ∧ addr.2 < (fourTreeNodeOrder depth).length := by
  intro addr
  let t := distillationRounds depth
  have ht : 0 < t := by
    by_contra he
    have hZero : t = 0 := by omega
    rw [show distillationRounds depth = t from rfl,hZero,Nat.mul_zero] at h
    exact Nat.not_lt_zero _ h
  have hi : round/t < (fourPreparationJobIndices jobs).length := (Nat.div_lt_iff_lt_mul ht).mpr h
  have ha : addr.1 ∈ fourPreparationJobIndices jobs := by
    change (fourPreparationJobIndices jobs).getD (round/t) 0 ∈ _
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hv := fourPreparationJobIndices_valid jobs _ ha
  exact ⟨hv.1,hv.2,by change round%t < _; rw [fourTreeNodeOrder_length]; exact Nat.mod_lt _ ht⟩

/-- Uniformly select the current original roster index and its internal
node, using only the public horizon and the verifier's round counter. -/
theorem fourDistillationRoundAddress_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ jobs depth round,
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      let addr := fourDistillationRoundAddress jobs depth round
      f (tup [preparationJobsCode jobs,unary (4^depth),unary round]) = tup [unary addr.1,unary addr.2] := by
  obtain ⟨jobs,hJobs,hj⟩ := fourPreparationJobIndices_polytime
  obtain ⟨rounds,hRounds,hr⟩ := distillationRounds_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let division := UnaryVariableDivision.div (argument (0 : Fin 2)) (argument 1)
  have hRest := sub (argument (0 : Fin 2)) (mul (argument 1) division)
  obtain ⟨quotient,hQuotient,hq⟩ := division
  obtain ⟨remainder,hRemainder,hm⟩ := hRest
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 2 w,rounds (field 1 w)]
  have hArgs : PolyTimeComputable args := (hField 2).tup2 (hRounds.comp (hField 1))
  let select (w : Str) := lookup (tup [quotient (args w),jobs (field 0 w)])
  have hSelect : PolyTimeComputable select := hLookup.comp ((hQuotient.comp hArgs).tup2 (hJobs.comp (hField 0)))
  refine ⟨fun w => tup [select w,remainder (args w)],hSelect.tup2 (hRemainder.comp hArgs),?_⟩
  intro js depth round hRange addr
  let code := preparationJobsCode js
  let w := tup [code,unary (4^depth),unary round]
  let t := distillationRounds depth
  have ht : 0 < t := by
    by_contra he
    have hZero : t = 0 := by omega
    rw [show distillationRounds depth = t from rfl,hZero,Nat.mul_zero] at hRange
    exact Nat.not_lt_zero _ hRange
  have h0 : field 0 w = code := hF 0 ![code,unary (4^depth),unary round]
  have h1 : field 1 w = unary (4^depth) := hF 1 ![code,unary (4^depth),unary round]
  have h2 : field 2 w = unary round := hF 2 ![code,unary (4^depth),unary round]
  have hArg : args w = input (![round,t] : Fin 2 → ℕ) := by
    change tup [field 2 w,rounds (field 1 w)] = _
    rw [h2,h1,hr]
    rfl
  have hQ : quotient (args w) = unary (round/t) := by
    rw [hArg]
    exact hq ![round,t]
  have hM : remainder (args w) = unary (round%t) := by
    rw [hArg,hm]
    apply congrArg unary
    change round-t*(round/t) = round%t
    have h := Nat.mod_add_div round t
    omega
  let is := fourPreparationJobIndices js
  have hBound : round/t < is.length := (Nat.div_lt_iff_lt_mul ht).mpr hRange
  have hJob : select w = unary addr.1 := by
    change lookup (tup [quotient (args w),jobs (field 0 w)]) = _
    rw [hQ,h0,show code = preparationJobsCode js from rfl,hj,
      hl _ _ (by simpa only [List.length_map] using hBound),List.getElem_map]
    change unary is[round/t] = unary (is.getD (round/t) 0)
    rw [List.getD_eq_getElem _ _ hBound]
  change tup [select w,remainder (args w)] = _
  rw [hJob,hM]
  rfl

end QSampVerif
