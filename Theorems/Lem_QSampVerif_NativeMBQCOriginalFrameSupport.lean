import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChargeAddress
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierStart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterMaskTape
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefixGeometry

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 13900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i

private abbrev offset (p : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes p) k).2

private def initialVertex (p : List MBQCCopyPlan) (i : Fin p.length)
    (z : Fin p[i].shape.rows × Fin p[i].shape.columns) : MBQCOriginalRosterVertex p 0 i :=
  ⟨z,by simp [mbqcOriginalCopyProgress]⟩

private theorem initialVertex_eta (p : List MBQCCopyPlan) (i : Fin p.length) (z : MBQCOriginalRosterVertex p 0 i) :
    initialVertex p i z.val = z := Subtype.ext rfl

/-- The original physical clock of a marked source vertex when it is
measured. The final column is never measured in the graph stage. -/
def mbqcOriginalInputMeasuredClock (p : List MBQCCopyPlan) (v : Inputs p) : ℕ :=
  ((mbqcOriginalEdgeSizes p).take v.1.val).sum +
    brickworkHorizontalRound p[v.1].shape.rows v.2.val.1.val v.2.val.2.val

private def isMeasuredInput (p : List MBQCCopyPlan) (v : Inputs p) : Prop :=
  v.2.val.2.val+1 < p[v.1].shape.columns

/-- Only initially equatorial marked vertices consumed in the graph
can contribute an odd coherent Fourier part. -/
def mbqcOriginalMarkedFrameClocks {p : List MBQCCopyPlan} {e : ℕ} (E : Fin e ↪ Inputs p) : Finset ℕ :=
  (Finset.univ.filter (fun a => isMeasuredInput p (E a))).image
    (mbqcOriginalInputMeasuredClock p ∘ E)

/-- A supported odd frame is owned by the original copy of its
marked measured input. -/
theorem mbqcOriginalMarkedFrameClock_copy {p : List MBQCCopyPlan} {e j : ℕ} (E : Fin e ↪ Inputs p)
    (hj : j ∈ mbqcOriginalMarkedFrameClocks E) :
    ∃ (h : j < mbqcPlanEdgeRounds p) (a : Fin e), mbqcOriginalEdgeCopy p h = (E a).1 := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
  let i := (E a).1
  let r := (E a).2.val.1
  let c := (E a).2.val.2
  have hCol : c.val+1 < p[i].shape.columns := (Finset.mem_filter.mp ha).2
  obtain ⟨hClock,hCopy,_⟩ := mbqcOriginalRosterHorizontal_address_at p i r.val c.val r.isLt hCol
  exact ⟨hClock,a,hCopy⟩

theorem mbqcOriginalMarkedFrameClocks_card_le {p : List MBQCCopyPlan} {e : ℕ} (E : Fin e ↪ Inputs p) :
    (mbqcOriginalMarkedFrameClocks E).card ≤ e := by
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

/-- There are at most two actual frame choices for each marked
equatorial source vertex, including the case where some are unmeasured. -/
theorem mbqcOriginalMarkedFrameChoices_card_le {p : List MBQCCopyPlan} {e : ℕ} (E : Fin e ↪ Inputs p) :
    Fintype.card (MBQCOriginalFourierChoice (J := Fin (mbqcPlanEdgeRounds p))
      (fun j => decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))) ≤ 2^e := by
  rw [mbqcOriginalFourierChoice_card]
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
  refine Nat.le_trans ?_ (mbqcOriginalMarkedFrameClocks_card_le E)
  let F := (Finset.univ : Finset (Fin (mbqcPlanEdgeRounds p))).filter
    (fun j => decide (j.val ∈ mbqcOriginalMarkedFrameClocks E) = true)
  let I : Fin (mbqcPlanEdgeRounds p) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hSub : F.map I ⊆ mbqcOriginalMarkedFrameClocks E := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
    exact of_decide_eq_true (Finset.mem_filter.mp hj).2
  exact (Finset.card_map I).symm.trans_le (Finset.card_le_card hSub)

private theorem originalInputClockGeometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (a : Inputs p) :
    let G := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    mbqcOriginalInputMeasuredClock q (G a) = mbqcOriginalInputMeasuredClock p a ∧
      (isMeasuredInput q (G a) ↔ isMeasuredInput p a) := by
  rcases a with ⟨i,v⟩
  intro G
  let j := mbqcOriginalRosterGeometryCopies h i
  let w := mbqcOriginalRosterGeometryVertex h 0 i v
  have hSizes : mbqcOriginalEdgeSizes p = mbqcOriginalEdgeSizes q :=
    congrArg (List.map MBQCDimensions.edgeRounds) h
  have hDimensions := mbqcOriginalRosterGeometry_copy_dimensions h i
  have hRows : p[i].shape.rows = q[j].shape.rows := congrArg Prod.fst hDimensions
  have hCols : p[i].shape.columns = q[j].shape.columns := congrArg Prod.snd hDimensions
  have hCoords := mbqcOriginalRosterGeometryVertex_coordinates h 0 i v
  change w.val.1.val = _ ∧ w.val.2.val = _ at hCoords
  constructor
  · change ((mbqcOriginalEdgeSizes q).take j.val).sum +
        brickworkHorizontalRound q[j].shape.rows w.val.1.val w.val.2.val =
      ((mbqcOriginalEdgeSizes p).take i.val).sum +
        brickworkHorizontalRound p[i].shape.rows v.val.1.val v.val.2.val
    rw [hCoords.1,hCoords.2,← hRows,← hSizes]
    rfl
  · change (w.val.2.val+1 < q[j].shape.columns) ↔ (v.val.2.val+1 < p[i].shape.columns)
    exact Iff.of_eq (congrArg₂ (fun a b : ℕ => a+1 < b) hCoords.2 hCols.symm)

/-- A fixed marked mode profile has the same supported Fourier clocks
in every original ranked roster with that physical geometry. -/
theorem mbqcOriginalMarkedFrameClocks_geometry {p q : List MBQCCopyPlan} {e e' : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (I : Fin e ≃ Fin e') (E : Fin e ↪ Inputs p) (F : Fin e' ↪ Inputs q)
    (hMark : ∀ i, F (I i) = (Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h)
      (mbqcOriginalRosterGeometryVertex h 0)) (E i)) :
    mbqcOriginalMarkedFrameClocks F = mbqcOriginalMarkedFrameClocks E := by
  have hGeometry (i : Fin e) :
      mbqcOriginalInputMeasuredClock q (F (I i)) = mbqcOriginalInputMeasuredClock p (E i) ∧
        (isMeasuredInput q (F (I i)) ↔ isMeasuredInput p (E i)) := by
    rw [hMark]
    exact originalInputClockGeometry h (E i)
  ext j
  simp only [mbqcOriginalMarkedFrameClocks,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨k,hMeasured,hClock⟩
    let i := I.symm k
    have hIndex : I i = k := I.apply_symm_apply k
    have h := hGeometry i
    rw [hIndex] at h
    exact ⟨i,h.2.mp hMeasured,h.1.symm.trans hClock⟩
  · rintro ⟨i,hMeasured,hClock⟩
    exact ⟨I i,(hGeometry i).2.mpr hMeasured,(hGeometry i).1.trans hClock⟩

/-- Use the same physical frame tape in each original roster of the
shared marked mode profile. -/
def mbqcOriginalMarkedFrames_geometry {p q : List MBQCCopyPlan} {e e' : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (E : Fin e ↪ Inputs p) (F : Fin e' ↪ Inputs q)
    (hClock : mbqcOriginalMarkedFrameClocks F = mbqcOriginalMarkedFrameClocks E) :
    MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks E)) ≃
      MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds q) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks F)) := by
  let hCount : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q :=
    congrArg (fun d : List MBQCDimensions => (d.map MBQCDimensions.edgeRounds).sum) h
  let T := finCongr hCount
  have hForward (j : Fin (mbqcPlanEdgeRounds p)) : (T j).val = j.val := rfl
  have hBackward (j : Fin (mbqcPlanEdgeRounds q)) : (T.symm j).val = j.val := rfl
  let frame := Equiv.arrowCongr T (Equiv.refl Bool)
  refine frame.subtypeEquiv ?_
  intro b
  constructor
  · intro hb j hj
    have ht : b (T.symm j) = true := hj
    have ha := hb (T.symm j) ht
    simpa only [hClock,hBackward] using ha
  · intro hb j hj
    have hVal : frame b (T j) = b j := by
      change b (T.symm (T j)) = b j
      rw [T.symm_apply_apply]
    have ha := hb (T j) (hVal.trans hj)
    simpa only [hClock,hForward] using ha

private theorem originalInputMeasuredClock_eq {p : List MBQCCopyPlan} {k r c : ℕ}
    (hk : k < mbqcPlanEdgeRounds p)
    (h : (brickworkEdges p[mbqcOriginalEdgeCopy p hk].shape.rows
      p[mbqcOriginalEdgeCopy p hk].shape.columns)[offset p k]? = some (.horizontal r c)) :
    let i := mbqcOriginalEdgeCopy p hk
    let left := mbqcOriginalHorizontalLeft h
    mbqcOriginalInputMeasuredClock p ⟨i,initialVertex p i left.val⟩ = k := by
  intro i left
  obtain ⟨hr,_,_,hc⟩ := brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,h⟩)
  have hLoc := brickworkHorizontalRound_of_index hr hc h
  change offset p k = brickworkHorizontalRound p[i].shape.rows r c at hLoc
  have hPrefix : ((mbqcOriginalEdgeSizes p).take i.val).sum ≤ k :=
    mbqcCopyAtRound_prefix_le (mbqcOriginalEdgeSizes p) k
  have hOffset : offset p k = k-((mbqcOriginalEdgeSizes p).take i.val).sum :=
    mbqcCopyAtRound_offset (mbqcOriginalEdgeSizes p) k
  change ((mbqcOriginalEdgeSizes p).take i.val).sum + brickworkHorizontalRound p[i].shape.rows r c = k
  rw [← hLoc,hOffset]
  omega

private def rosterInitialFrequency {p : List MBQCCopyPlan}
    (f : MBQCOriginalRosterCharacters p 0) : MBQCOriginalRosterEquatorProfile p :=
  fun i z => (f i (initialVertex p i z)).1

private theorem rosterInitialFrequency_matches {p : List MBQCCopyPlan} (f : MBQCOriginalRosterCharacters p 0) :
    MBQCOriginalRosterEquatorMatches f (rosterInitialFrequency f) := by
  intro i z
  simp only [rosterInitialFrequency,initialVertex_eta]

private theorem initialFrequency_away {p : List MBQCCopyPlan} {e z : ℕ}
    (E : Fin e ↪ Inputs p) (C : Fin z ↪ Inputs p) (ν : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (i : Fin p.length) (v : Fin p[i].shape.rows × Fin p[i].shape.columns)
    (h : ⟨i,initialVertex p i v⟩ ∉ Set.range E) :
    rosterInitialFrequency (mbqcOriginalRosterSourceCharge E C ν) i v = 0 :=
  mbqcOriginalRosterSourceCharge_equator_zero E C ν ⟨i,initialVertex p i v⟩ h

private theorem rosterCut_clear_zero {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds p) (cap : ℕ) (mode : Fin p.length → ℕ → ℕ → MBQCHorizontalMode)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt p S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n p S k) (hu : u.clear = 0)
    (q : W (mbqcOriginalRosterCutAt p S hk cap mode s).width × W (mbqcOriginalRosterCutAt p S hk cap mode s).width)
    (d : W (mbqcOriginalRosterCutAt p S hk cap mode s).width) (b : Bool) :
    (mbqcOriginalRosterCutAt_coherentAdvance p hk cap mode s raw a u q d b).clear = 0 := by
  let i := mbqcOriginalEdgeCopy p hk
  let R := MBQCOriginalRosterRest p S k i
  let _ : Fintype R := Fintype.ofFinite _
  let A := mbqcOriginalCopyAngles p[i].shape.rows p[i].shape.columns (offset p k) 1 (a,())
  let move := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) A q d b
  have hFocus : (u.focus hk).clear = 0 := by
    change u.clear ∘ (mbqcOriginalRosterEdgeBefore p S hk).symm = 0
    rw [hu]
    rfl
  have h := mbqcOriginalCopyCoherentAdvance_clear_zero (S := R) (u.focus hk) hFocus cap s raw (mode i) A q d b
  change move.clear ∘ mbqcOriginalRosterEdgeAfter p S hk = 0
  rw [h]
  rfl

private theorem rosterCut_clear_odd_off {n k e z : ℕ} {p : List MBQCCopyPlan} {S : Type*}
    [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds p) (cap : ℕ) (mode : Fin p.length → ℕ → ℕ → MBQCHorizontalMode)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt p S hk cap mode s).Angle)
    (E : Fin e ↪ Inputs p) (C : Fin z ↪ Inputs p) (ν : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (u : MBQCOriginalRosterCoherentSide n p S k)
    (hu : MBQCOriginalRosterEquatorMatches u.charge (rosterInitialFrequency (mbqcOriginalRosterSourceCharge E C ν)))
    (hOff : k ∉ mbqcOriginalMarkedFrameClocks E)
    (q : W (mbqcOriginalRosterCutAt p S hk cap mode s).width × W (mbqcOriginalRosterCutAt p S hk cap mode s).width)
    (d : W (mbqcOriginalRosterCutAt p S hk cap mode s).width) :
    (mbqcOriginalRosterCutAt_coherentAdvance p hk cap mode s raw a u q d true).clear = 0 := by
  let i := mbqcOriginalEdgeCopy p hk
  let j := offset p k
  let R := MBQCOriginalRosterRest p S k i
  let _ : Fintype R := Fintype.ofFinite _
  let A := mbqcOriginalCopyAngles p[i].shape.rows p[i].shape.columns j 1 (a,())
  let move := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) A q d true
  let freq := rosterInitialFrequency (mbqcOriginalRosterSourceCharge E C ν)
  have hBefore : ∀ x, ((u.focus hk).charge x).1 = freq i x.val :=
    ((mbqcOriginalRosterFocusCharacters_freq_iff (plans := p) (k := k) (ref := k) (offset := j)
      i (mbqcOriginalCopyProgress_current p hk).1 (fun _ => rfl) u.charge freq).mp hu).1
  have hTime : j < (brickworkEdges p[i].shape.rows p[i].shape.columns).length := mbqcOriginalEdgeCopy_at p hk
  let edges := brickworkEdges p[i].shape.rows p[i].shape.columns
  have hCopy : move.clear = 0 := by
    have he := List.getElem?_eq_getElem hTime
    cases hEdge : edges[j] with
    | horizontal row col =>
      have h : edges[j]? = some (.horizontal row col) := he.trans (congrArg some hEdge)
      let v := mbqcOriginalHorizontalLeft h
      have hZero : freq i v.val = 0 := by
        apply initialFrequency_away E C ν
        rintro ⟨a,ha⟩
        apply hOff
        refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,?_⟩,?_⟩
        · have hh : isMeasuredInput p ⟨i,initialVertex p i v.val⟩ :=
            (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,h⟩)).2.2.2
          exact Eq.mpr (congrArg (isMeasuredInput p) ha) hh
        · exact (congrArg (mbqcOriginalInputMeasuredClock p) ha).trans (originalInputMeasuredClock_eq hk h)
      exact mbqcOriginalCopyCoherentAdvance_horizontal_zeroOdd (S := R) h (u.focus hk) (freq i)
        hBefore hZero cap s raw (mode i) A q d
    | vertical row col =>
      have h : edges[j]? = some (.vertical row col) := he.trans (congrArg some hEdge)
      have hv := mbqcOriginalCopyCoherentAdvance_vertical h (u.focus hk) cap s raw (mode i) A q d true
      change move = _ at hv
      rw [hv]
      rfl
  change move.clear ∘ mbqcOriginalRosterEdgeAfter p S hk = 0
  rw [hCopy]
  rfl

private theorem rosterAdvance_frameSupport {n k e z : ℕ} {p : List MBQCCopyPlan} {S : Type*}
    [Fintype S] [DecidableEq S] (hk : k < mbqcPlanEdgeRounds p)
    (cap : ℕ) (mode : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts p S cap mode step j).Angle)
    (E : Fin e ↪ Inputs p) (C : Fin z ↪ Inputs p) (ν : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (u : MBQCOriginalRosterCoherentSide n p S k)
    (q : W (mbqcOriginalRosterCuts p S cap mode step k).width × W (mbqcOriginalRosterCuts p S cap mode step k).width)
    (d : W (mbqcOriginalRosterCuts p S cap mode step k).width) (b : Bool) :
    let freq := rosterInitialFrequency (mbqcOriginalRosterSourceCharge E C ν)
    let out := mbqcOriginalRosterCoherentAdvance p cap mode step raw angle k u q d b
    (u.clear = 0 → out.clear = 0) ∧
    (MBQCOriginalRosterEquatorMatches u.charge freq →
      MBQCOriginalRosterEquatorMatches out.charge freq ∧
        (b = true → k ∉ mbqcOriginalMarkedFrameClocks E → out.clear = 0)) := by
  intro freq out
  let A := mbqcOriginalRosterCutAt p S hk cap mode (step k)
  let B := mbqcOriginalRosterCuts p S cap mode step k
  let L : A.CoherentLaw (raw k) := ⟨mbqcOriginalRosterCutAt_coherentAdvance p hk cap mode (step k) (raw k),
    nativeMBQCOriginalRosterCutAt_coherentAverage p hk cap mode (step k) (raw k)⟩
  have helper (D : MBQCOriginalRosterCut p S k (step k)) (hD : D = A) (a : D.Angle)
      (q : W D.width × W D.width) (d : W D.width) :
      let v := (hD.symm ▸ L : D.CoherentLaw (raw k)).nextSide a u q d b
      (u.clear = 0 → v.clear = 0) ∧
      (MBQCOriginalRosterEquatorMatches u.charge freq →
        MBQCOriginalRosterEquatorMatches v.charge freq ∧
          (b = true → k ∉ mbqcOriginalMarkedFrameClocks E → v.clear = 0)) := by
    subst D
    intro v
    refine ⟨fun hu => rosterCut_clear_zero hk cap mode (step k) (raw k) a u hu q d b,fun hu => ⟨?_,?_⟩⟩
    · exact mbqcOriginalRosterCutAt_coherent_frequency p hk cap mode (step k) (raw k) a u freq hu q d b
    · rintro rfl hOff
      exact rosterCut_clear_odd_off hk cap mode (step k) (raw k) a E C ν u hu hOff q d
  have he : B = A := by unfold B A mbqcOriginalRosterCuts; rw [dif_pos hk]
  rw [show out = (mbqcOriginalRosterCuts_coherentLaw p hk cap mode step (raw k)).nextSide (angle k) u q d b by
    unfold out mbqcOriginalRosterCoherentAdvance; rw [dif_pos hk]]
  exact helper B he (angle k) q d

private theorem zeroMarkedOddPath {n e z : ℕ} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts p S cap mode step j).Angle)
    (E : Fin e ↪ Inputs p) (C : Fin z ↪ Inputs p) (ν : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (frame : ℕ → Bool) (k count : ℕ) (hTime : k+count ≤ mbqcPlanEdgeRounds p) :
    let D := mbqcOriginalRosterCuts p S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (q : FutureUseMasks m k count) (d : NativeFramedOutcomes m accept k count)
      (u : MBQCOriginalRosterCoherentSide n p S k),
    let freq := rosterInitialFrequency (mbqcOriginalRosterSourceCharge E C ν)
    let final := nativeOriginalCoherentSidePath m accept (mbqcOriginalRosterCoherentAdvance p cap mode step raw angle)
      k count q d (MBQCOriginalCopyChoices.ofFunction frame k count) u
    u.clear = 0 ∨ (MBQCOriginalRosterEquatorMatches u.charge freq ∧
      ∃ j, k ≤ j ∧ j < k+count ∧ frame j = true ∧ j ∉ mbqcOriginalMarkedFrameClocks E) →
    final.clear = 0 := by
  induction count generalizing k with
  | zero =>
    intro D m accept q d u freq final h
    rcases h with hu | ⟨_,j,hj,hEnd,_,_⟩
    · exact hu
    · omega
  | succ count ih =>
    intro D m accept q d u freq final h
    obtain ⟨q,tail⟩ := q
    obtain ⟨d,rows⟩ := d
    let move := mbqcOriginalRosterCoherentAdvance p cap mode step raw angle k u q d.val (frame k)
    have hStep := rosterAdvance_frameSupport (p := p) (S := S) (by omega : k < mbqcPlanEdgeRounds p)
      cap mode step raw angle E C ν u q d.val (frame k)
    have hNext : move.clear = 0 ∨ (MBQCOriginalRosterEquatorMatches move.charge freq ∧
        ∃ j, k+1 ≤ j ∧ j < (k+1)+count ∧ frame j = true ∧ j ∉ mbqcOriginalMarkedFrameClocks E) := by
      rcases h with hu | ⟨hFreq,j,hFrom,hEnd,hBit,hAway⟩
      · exact Or.inl (hStep.1 hu)
      · obtain ⟨hKeep,hZero⟩ := hStep.2 hFreq
        by_cases hj : j = k
        · subst j
          exact Or.inl (hZero hBit hAway)
        · exact Or.inr ⟨hKeep,j,by omega,by omega,hBit,hAway⟩
    exact ih (k+1) (by omega) tail rows move hNext

/-- Read a finite frame word on its original physical clocks and use
the even frame beyond the graph cut. -/
theorem mbqcOriginalFrame_ofArray {h : ℕ} (b : Fin h → Bool) :
    MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 h b =
      MBQCOriginalCopyChoices.ofFunction (fun j => if hj : j < h then b ⟨j,hj⟩ else false) 0 h := by
  rw [← MBQCOriginalCopyChoices.ofArray_ofFunction]
  congr 1
  funext j
  simp only [Nat.zero_add,dif_pos j.isLt]

/-- A whole-time read of an admitted frame has odd bits only on
the actual marked equatorial clocks. -/
theorem mbqcOriginalMarkedFrame_ofFunction_support {p : List MBQCCopyPlan} {e : ℕ} (E : Fin e ↪ Inputs p)
    (b : MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks E)))
    (j : ℕ) (hJ : j < mbqcPlanEdgeRounds p)
    (hOdd : (if hj : j < mbqcPlanEdgeRounds p then b.val ⟨j,hj⟩ else false) = true) :
    j ∈ mbqcOriginalMarkedFrameClocks E := by
  have h : b.val ⟨j,hJ⟩ = true := by simpa only [dif_pos hJ] using hOdd
  exact of_decide_eq_true (b.property ⟨j,hJ⟩ h)

/-- Every physically unsupported chronological Fourier tape vanishes
at the final original graph cut, even with arbitrary masks and
admitted private decoded responses. -/
theorem mbqcOriginalSourceFourierFrame_clear_zero {n e z : ℕ} {p : List MBQCCopyPlan}
    {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts p S cap mode step j).Angle)
    (E : Fin e ↪ Inputs p) (C : Fin z ↪ Inputs p) (ν : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (K : ((Fin e → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (ψ : MBQCOriginalRosterBasis p S 0 → ℂ) :
    let h := mbqcPlanEdgeRounds p
    let D := mbqcOriginalRosterCuts p S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (q : FutureUseMasks m 0 h) (d : NativeFramedOutcomes m accept 0 h) (b : Fin h → Bool),
    (∃ j, b j = true ∧ j.val ∉ mbqcOriginalMarkedFrameClocks E) →
    let tape := MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 h b
    let u := mbqcOriginalRosterSourceFourierSide E C K ψ ν
    (nativeOriginalCoherentSidePath m accept (mbqcOriginalRosterCoherentAdvance p cap mode step raw angle)
      0 h q d tape u).clear = 0 := by
  intro h D m accept q d b hBad tape u
  obtain ⟨j,hBit,hAway⟩ := hBad
  let f (k : ℕ) := if hk : k < h then b ⟨k,hk⟩ else false
  change (nativeOriginalCoherentSidePath m accept (mbqcOriginalRosterCoherentAdvance p cap mode step raw angle)
    0 h q d (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 h b) u).clear = 0
  rw [mbqcOriginalFrame_ofArray]
  have hInit : MBQCOriginalRosterEquatorMatches u.charge (rosterInitialFrequency (mbqcOriginalRosterSourceCharge E C ν)) :=
    rosterInitialFrequency_matches _
  exact zeroMarkedOddPath cap mode step raw angle E C ν f 0 h
    (by simp only [Nat.zero_add,h,le_refl]) q d u (Or.inr ⟨hInit,j.val,Nat.zero_le _,Nat.zero_add _ ▸ j.isLt,
      by simp only [f,dif_pos j.isLt,hBit],hAway⟩)

/-- Restrict the original complete chronological tape sum to the
actual marked equatorial sites, with one term for each supported tape. -/
theorem mbqcOriginalMarkedFrameChoices_sum {p : List MBQCCopyPlan} {e : ℕ} (E : Fin e ↪ Inputs p)
    {Y : Type*} [AddCommMonoid Y] :
    let h := mbqcPlanEdgeRounds p
    let array := MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 h
    let active (j : Fin h) := decide (j.val ∈ mbqcOriginalMarkedFrameClocks E)
    ∀ (val : MBQCOriginalCopyChoices (fun _ => Bool) 0 h → Y),
    (∀ b : Fin h → Bool, (∃ j, b j = true ∧ j.val ∉ mbqcOriginalMarkedFrameClocks E) → val (array b) = 0) →
    (∑ b, val b) = ∑ b : MBQCOriginalFourierChoice active, val (array b.val) := by
  intro h array active val hZero
  let ok (b : Fin h → Bool) := ∀ j, b j = true → active j = true
  let _ : DecidablePred ok := Classical.decPred _
  have hFilter : (∑ b : Fin h → Bool, val (array b)) =
      ∑ b ∈ Finset.univ.filter ok, val (array b) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b _ hb
    have hBad : ¬ ok b := fun ho => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩)
    apply hZero
    unfold ok at hBad
    push Not at hBad
    obtain ⟨j,hj,hn⟩ := hBad
    exact ⟨j,hj,fun hm => hn (decide_eq_true hm)⟩
  refine (array.sum_comp val).symm.trans (hFilter.trans ?_)
  rw [← Finset.sum_subtype_eq_sum_filter (p := ok)]
  apply Finset.sum_congr
  · ext b
    simp
    exact @Finset.mem_univ (MBQCOriginalFourierChoice active) _ b
  · intro b _
    rfl

end

end QSampVerif
