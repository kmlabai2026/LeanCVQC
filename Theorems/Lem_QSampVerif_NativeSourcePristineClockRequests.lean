import Theorems.Lem_QSampVerif_NativeSourcePristineTagAssignment
import Theorems.Lem_QSampVerif_NativeSourceOriginalTagRequests

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

theorem nativeSourceIndexedRequest_prepares {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) :
    sourceRequestPrepares (rspIndexedRequest C₀ d modes coins) = rspIndexedChoice C₀ modes.length d coins := by
  funext i
  unfold sourceRequestPrepares rspIndexedRequest rspAttemptRequestAtCount rspIndexedChoice
  cases rspChoosePreparation C₀ modes.length d (coins i).keep <;> simp only [if_true,if_false,Bool.false_eq_true]

/-- The original attempt embedding reads the chronological retained
rank of the graph vertex, including all unretained clock intervals. -/
theorem nativeSourcePristineAttemptEmbedding_clock {r N : ℕ} [NeZero r] (marks : Finset (RSPTagVertex r))
    (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (v : NativeSourcePristineSite r marks) :
    (nativeSourcePristineAttemptEmbedding marks pick N hFull v).val =
      ((rspSourceKeepWindows pick (r*r) N).before.get (Fin.cast hFull.symm (rspTagVertexOrder r v.val))).2 := rfl

private theorem nativeSourceRetainedAttemptEmbedding_pristineRange {r N : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (i : Fin (rspSourceKeepWindows pick (r*r) N).before.length)
    (hMark : (rspTagVertexOrder r).symm (Fin.cast hFull i) ∈ marks) :
    nativeSourceRetainedAttemptEmbedding pick (r*r) N i ∉ Set.range (nativeSourcePristineAttemptEmbedding marks pick N hFull) := by
  rintro ⟨v,hv⟩
  have h : Fin.cast hFull.symm (rspTagVertexOrder r v.val) = i :=
    (nativeSourceRetainedAttemptEmbedding pick (r*r) N).injective hv
  have hRank : rspTagVertexOrder r v.val = Fin.cast hFull i := by
    have e := congrArg (Fin.cast hFull) h
    simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using e
  apply v.property
  simpa only [← hRank,Equiv.symm_apply_apply] using hMark

theorem nativeSourcePristineAttemptEmbedding_unretained {r N : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    ∀ j ∈ (windows.before.flatMap Prod.fst) ++ windows.after,
      ∃ i : Fin N, i.val = j ∧ i ∉ Set.range e := by
  intro windows e j hj
  have hClock : windows.flatten = List.range N := (rspSourceKeepWindows_spec pick (r*r) N).2
  have hFlat : j ∈ windows.flatten := by
    rcases List.mem_append.mp hj with hb | ha
    · obtain ⟨w,hw,hj'⟩ := List.mem_flatMap.mp hb
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨w,hw,List.mem_append_left _ hj'⟩)
    · exact List.mem_append_right _ ha
  rw [hClock] at hFlat
  let i : Fin N := ⟨j,List.mem_range.mp hFlat⟩
  refine ⟨i,rfl,?_⟩
  rintro ⟨v,hv⟩
  have hv' : (e v).val = j := congrArg Fin.val hv
  have hx := nativeSourcePristineAttemptEmbedding_clock marks pick hFull v
  rw [hv'] at hx
  have ht : j ∈ windows.before.map Prod.snd := by
    rw [hx]
    exact List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩
  exact (rspKeepWindows_unretained_disjoint windows N hClock) hj ht

/-- The source choice and its literal test request are unchanged
under the private tag-ticket substitution at every original clock. -/
theorem nativeSourceOriginalTagSetup_requestControls {S : QFHEScheme} {κ L bits N : ℕ}
    (base : Fin N → NativeSourceSetupWithoutTags bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (left right : Fin N → Fin 8 → Axis) :
    let coins (axes : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N base axes) cipher
    let request (axes : Fin N → Fin 8 → Axis) := rspIndexedRequest C₀ d modes (coins axes)
    rspIndexedChoice C₀ modes.length d (coins left) = rspIndexedChoice C₀ modes.length d (coins right) ∧
    sourceRequestPrepares (request left) = sourceRequestPrepares (request right) ∧
    ∀ i, sourceRequestPrepares (request left) i = false → request left i = request right i := by
  intro coins request
  obtain ⟨hKeep,hReq⟩ := nativeSourceOriginalTagSetup_controls base left right cipher C₀ d modes
  have hLocal (i : ℕ) : sourceRequestPrepares (request left) i = sourceRequestPrepares (request right) i ∧
      (sourceRequestPrepares (request left) i = false → request left i = request right i) := by
    have h := hReq i
    change (match request left i, request right i with
      | .test t,.test u => t = u
      | .prepare A,.prepare B => A 0 = B 0
      | _,_ => False) at h
    cases hl : request left i <;> cases hr : request right i <;> rw [hl,hr] at h
    · exact ⟨by simp only [sourceRequestPrepares,hl,hr],fun _ => congrArg RSPAttemptRequest.test h⟩
    · contradiction
    · contradiction
    · refine ⟨by simp only [sourceRequestPrepares,hl,hr],?_⟩
      simp only [sourceRequestPrepares,hl,Bool.true_eq_false, false_implies]
  exact ⟨hKeep,funext fun i => (hLocal i).1,fun i => (hLocal i).2⟩

/-- At an original physical clock outside the pristine bank the
reconstructed independent tag array leaves the entire native request
unchanged. In particular every marked and unretained call is fixed. -/
theorem nativeSourcePristineClockRequest_same {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (fixed : Fin N → NativeSourceSetupWithoutTags bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) :
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let tag := nativeSourceExactTagTicketSplit e
    let slots := NativeSourcePristineSite r marks → Fin 8 → Axis
    ∀ (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis) (left right : slots),
    let request (a : slots) := rspIndexedRequest C₀ d modes
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N fixed (tag.symm (a,outside))) cipher)
    (∀ i : Fin N, i ∉ Set.range e → request left i.val = request right i.val) ∧
    (∀ i : Fin (rspSourceKeepWindows pick (r*r) N).before.length,
      (rspTagVertexOrder r).symm (Fin.cast hFull i) ∈ marks →
      request left ((rspSourceKeepWindows pick (r*r) N).before.get i).2 =
        request right ((rspSourceKeepWindows pick (r*r) N).before.get i).2) := by
  intro e tag slots outside left right request
  have hRest (i : Fin N) (hi : i ∉ Set.range e) : tag.symm (left,outside) i = tag.symm (right,outside) i :=
    (nativeSourceExactTagTicketSplit_fill_other marks e left outside ⟨i,hi⟩).trans
      (nativeSourceExactTagTicketSplit_fill_other marks e right outside ⟨i,hi⟩).symm
  have hSame (i : Fin N) (hi : i ∉ Set.range e) : request left i.val = request right i.val :=
    nativeSourceOriginalTagSetup_request_eq fixed _ _ cipher C₀ d modes i (hRest i hi)
  refine ⟨hSame,fun i hi => ?_⟩
  let clock := nativeSourceRetainedAttemptEmbedding pick (r*r) N i
  exact hSame clock (nativeSourceRetainedAttemptEmbedding_pristineRange marks pick hFull i hi)

/-- The original request at a pristine retained slot uses exactly
the independent tag coordinates put at that slot, and its original
computation axis from the unchanged independent setup. -/
theorem nativeSourcePristineClockRequest_prepare {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (fixed : Fin N → NativeSourceSetupWithoutTags bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (hK : modes.length = r*r) :
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let tag := nativeSourceExactTagTicketSplit e
    let slots := NativeSourcePristineSite r marks → Fin 8 → Axis
    ∀ (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis) (axes : slots),
    let coins := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N fixed (tag.symm (axes,outside))) cipher
    let request := rspIndexedRequest C₀ d modes coins
    rspIndexedChoice C₀ modes.length d coins = pick →
    ∀ v : NativeSourcePristineSite r marks,
      let clock := e v
      let mode := modes.getD (rspKeptIndices pick (r*r) clock.val).length .computational
      request clock.val = .prepare (rspPreparationAxes mode (bitsEquivFin 2 (fixed clock).2) (axes v)) := by
  intro e tag slots outside axes coins request hPick v clock mode
  have hKept : clock.val ∈ rspKeptIndices pick (r*r) N := by
    let i := Fin.cast hFull.symm (rspTagVertexOrder r v.val)
    have hMap : (rspSourceKeepWindows pick (r*r) N).before.map Prod.snd = rspKeptIndices pick (r*r) N :=
      (rspSourceKeepWindows_spec pick (r*r) N).1
    rw [← hMap,nativeSourcePristineAttemptEmbedding_clock marks pick hFull]
    exact List.mem_map.mpr ⟨(rspSourceKeepWindows pick (r*r) N).before.get i,List.get_mem _ _,rfl⟩
  have hChoose : pick clock.val = true := (List.mem_filter.mp (List.mem_of_mem_take hKept)).2
  have hp : rspIndexedChoice C₀ modes.length d coins clock.val = true := (congrFun hPick _).trans hChoose
  have hr := nativeSourceOriginalTagSetup_prepare fixed (tag.symm (axes,outside)) cipher C₀ d modes clock hp
  have hTags : tag.symm (axes,outside) clock = axes v := nativeSourceExactTagTicketSplit_fill_selected marks e axes outside v
  change request clock.val = .prepare (rspPreparationAxes
    (modes.getD (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length clock.val).length .computational)
    (bitsEquivFin 2 (fixed clock).2) (tag.symm (axes,outside) clock)) at hr
  rw [hTags,hPick] at hr
  have hMode : modes.getD (rspKeptIndices pick modes.length clock.val).length .computational = mode := by
    unfold mode
    rw [hK]
  rw [hMode] at hr
  exact hr

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
