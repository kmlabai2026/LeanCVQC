import Theorems.Lem_QSampVerif_NativeSourcePristineTagAssignment
import Theorems.Lem_QSampVerif_NativeSourceOriginalTagRequests

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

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
