import Theorems.Lem_QSampVerif_NativeSourceRawTestOpenings

set_option autoImplicit false
set_option maxRecDepth 9600
set_option maxHeartbeats 3600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Matching original raw openings and test commands preserve the
literal test vote and therefore all original grouped score counters. -/
theorem nativeSourceOpenedRows_sameCounts {S : QFHEScheme} {κ L : ℕ} (K N : ℕ)
    (decode : RSPFirstDecoder) (request₁ request₂ : ℕ → RSPAttemptRequest)
    (left right : List (NativeSourceOpenedRow S κ L))
    (hClock₁ : left.map NativeSourceOpenedRow.clock = List.range N)
    (hClock₂ : right.map NativeSourceOpenedRow.clock = List.range N)
    (hOpen : left.map NativeSourceOpenedRow.opening = right.map NativeSourceOpenedRow.opening)
    (hValid₁ : ∀ row ∈ left, row.valid decode request₁) (hValid₂ : ∀ row ∈ right, row.valid decode request₂)
    (hPrepares : sourceRequestPrepares request₁ = sourceRequestPrepares request₂)
    (hTest : ∀ i, sourceRequestPrepares request₁ i = false → request₁ i = request₂ i) :
    let G₁ := nativeSourceGroupedLog K request₁ (left.map NativeSourceOpenedRow.record)
    let G₂ := nativeSourceGroupedLog K request₂ (right.map NativeSourceOpenedRow.record)
    (G₁.attempts,G₁.tests,G₁.wins) = (G₂.attempts,G₂.tests,G₂.wins) := by
  intro G₁ G₂
  have hL : left.length = N := by
    simpa only [List.length_map,List.length_range] using congrArg List.length hClock₁
  have hR : right.length = N := by
    simpa only [List.length_map,List.length_range] using congrArg List.length hClock₂
  let label (rows : List (NativeSourceOpenedRow S κ L)) (i : ℕ) :=
    ((rows.map NativeSourceOpenedRow.record).getD i ([],[],fun _ => false)).2.2
  have hEach (i : ℕ) (hi : i < N) (hNo : sourceRequestPrepares request₁ i = false) : label left i 0 = label right i 0 := by
    have hIL : i < left.length := hL.symm ▸ hi
    have hIR : i < right.length := hR.symm ▸ hi
    let l := left[i]
    let r := right[i]
    have hLC : l.clock = i := by
      have h := congrArg (fun row : List ℕ => row[i]?) hClock₁
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hIL,List.getElem?_eq_getElem
        (by simpa only [List.length_range] using hi : i < (List.range N).length),List.getElem_range,
        Option.map_some,Option.some.injEq,l] using h
    have hRC : r.clock = i := by
      have h := congrArg (fun row : List ℕ => row[i]?) hClock₂
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hIR,List.getElem?_eq_getElem
        (by simpa only [List.length_range] using hi : i < (List.range N).length),List.getElem_range,
        Option.map_some,Option.some.injEq,r] using h
    have hO : l.opening = r.opening := by
      have h := congrArg (fun row : List (Option (NativeSourceRawOpening S κ L)) => row[i]?) hOpen
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hIL,List.getElem?_eq_getElem hIR,
        Option.map_some,Option.some.injEq,l,r] using h
    have hVL : l.valid decode request₁ := hValid₁ l (List.getElem_mem hIL)
    have hVR : r.valid decode request₂ := hValid₂ r (List.getElem_mem hIR)
    unfold NativeSourceOpenedRow.valid at hVL hVR
    rw [hLC] at hVL
    rw [hRC,← hTest i hNo] at hVR
    cases hReq : request₁ i with
    | prepare axes => simp only [sourceRequestPrepares,hReq,Bool.true_eq_false] at hNo
    | test trial =>
      rw [hReq] at hVL hVR
      obtain ⟨openL,hOL,hLV⟩ := hVL
      obtain ⟨openR,hOR,hRV⟩ := hVR
      have h : openL = openR := Option.some.inj (hOL.symm.trans (hO.trans hOR))
      rw [h] at hLV
      have hl : i < (left.map NativeSourceOpenedRow.record).length := by simpa only [List.length_map] using hIL
      have hr : i < (right.map NativeSourceOpenedRow.record).length := by simpa only [List.length_map] using hIR
      unfold label
      rw [List.getD_eq_getElem _ _ hl,List.getD_eq_getElem _ _ hr,List.getElem_map,List.getElem_map]
      exact hLV.trans hRV.symm
  let tests := protectedTestIndices request₁ N
  have hTests : tests = protectedTestIndices request₂ N := by
    unfold tests protectedTestIndices
    rw [hPrepares]
  have hVotes : tests.map (fun i => label left i 0) = (protectedTestIndices request₂ N).map (fun i => label right i 0) := by
    rw [← hTests]
    apply List.map_congr_left
    intro i hi
    obtain ⟨hIndex,hNo⟩ := List.mem_filter.mp hi
    apply hEach i (List.mem_range.mp hIndex)
    cases h : sourceRequestPrepares request₁ i
    · rfl
    · rw [h] at hNo
      contradiction
  unfold G₁ G₂
  rw [nativeSourceGroupedLog_eq_protected,nativeSourceGroupedLog_eq_protected,List.length_map,List.length_map,hL,hR]
  change (N,tests.length,(tests.map (fun i => label left i 0)).count true) =
    (N,(protectedTestIndices request₂ N).length,((protectedTestIndices request₂ N).map (fun i => label right i 0)).count true)
  rw [hVotes,hTests]

end QSampVerif.HNTest.NativeLabel
