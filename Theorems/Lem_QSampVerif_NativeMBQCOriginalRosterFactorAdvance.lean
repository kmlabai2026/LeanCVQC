import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChargeAddress

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev A (plans : List MBQCCopyPlan) (i : Fin plans.length) (r : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take r)

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The two local fields of an original copy factor. All jointly
entangled ciphertext data remain outside these copy entries. -/
structure MBQCOriginalCopyFactor (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) where
  clear : MBQCOriginalRosterCopyWords plans k i → ℂ
  charge : MBQCOriginalRosterVertex plans k i → MBQCOriginalKeyCharacter

private theorem copyCoherentAdvance_charge_only {n rows cols k : ℕ} {S T : Type*}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (hk : k < (brickworkEdges rows cols).length)
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (v : MBQCOriginalCopyCoherentSide n rows cols T k)
    (hf : u.charge = v.charge) (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angle : ∀ r, mbqcOriginalCopyPublicAngle rows cols r)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ×
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (b : Bool) :
    (mbqcOriginalCopyCoherentAdvance u cap s raw mode angle q d b).charge =
      (mbqcOriginalCopyCoherentAdvance v cap s raw mode angle q d b).charge := by
  have h := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case horizontal r c =>
    rw [mbqcOriginalCopyCoherentAdvance_horizontal (h.trans (congrArg some he)),
      mbqcOriginalCopyCoherentAdvance_horizontal (h.trans (congrArg some he))]
    simp only [MBQCOriginalCopyCoherentSide.horizontal,hf]
  case vertical r c =>
    rw [mbqcOriginalCopyCoherentAdvance_vertical (h.trans (congrArg some he)),
      mbqcOriginalCopyCoherentAdvance_vertical (h.trans (congrArg some he))]
    simp only [MBQCOriginalCopyCoherentSide.vertical,hf]

/-- Advance the active original copy's clear vector and source charges
in its exact local chart, with no dependence on any other copy. -/
def mbqcOriginalRosterActiveFactor {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (q : W (mbqcOriginalRosterCutAt plans S hk cap mode s) × W (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : W (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    let i := mbqcOriginalEdgeCopy plans hk
    MBQCOriginalCopyFactor plans k i → MBQCOriginalCopyFactor plans (k+1) i := by
  intro i v
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let before := Equiv.cast (congrArg (A plans i) (mbqcOriginalCopyProgress_current plans hk).1)
  let after := Equiv.cast (congrArg (A plans i) (mbqcOriginalCopyProgress_current plans hk).2)
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let u : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns Unit r :=
    ⟨0,fun p => v.clear (p.1 ∘ before),v.charge ∘ before.symm⟩
  let w := mbqcOriginalCopyCoherentAdvance u cap s raw (mode i) angles q d b
  exact ⟨fun p => w.clear (p ∘ after.symm,()),w.charge ∘ after⟩

/-- At an idle original copy the same factor and source charge are
carried onto its unchanged original live vertices. -/
def mbqcOriginalRosterIdleFactor {k : ℕ} (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans)
    (i : Fin plans.length) (hi : i ≠ mbqcOriginalEdgeCopy plans hk) :
    MBQCOriginalCopyFactor plans k i → MBQCOriginalCopyFactor plans (k+1) i :=
  fun u =>
    let E := Equiv.cast (congrArg (A plans i) (mbqcOriginalCopyProgress_away plans hk i hi))
    ⟨fun p => u.clear (p ∘ E.symm),u.charge ∘ E⟩

/-- The global charged copy recurrence is exactly its addressed
recorded update on the entire roster of independent clear factors. -/
theorem mbqcOriginalRosterCutAt_coherentFactors {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (v : ∀ j, MBQCOriginalCopyFactor plans k j) (η : S → ℂ)
    (q : W (mbqcOriginalRosterCutAt plans S hk cap mode s) × W (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : W (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    let i := mbqcOriginalEdgeCopy plans hk
    let split := Equiv.piSplitAt i (MBQCOriginalCopyFactor plans (k+1))
    let next := split.symm (mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode s raw a q d b (v i),
      fun j => mbqcOriginalRosterIdleFactor plans hk j.val j.property (v j.val))
    let u : MBQCOriginalRosterCoherentSide n plans S k :=
      ⟨G,mbqcOriginalRosterClearProduct (fun j => (v j).clear) η,fun j => (v j).charge⟩
    let out := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b
    out.clear = mbqcOriginalRosterClearProduct (fun j => (next j).clear) η ∧ out.charge = fun j => (next j).charge := by
  intro i split next u out
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let before := (mbqcOriginalCopyProgress_current plans hk).1
  let after := (mbqcOriginalCopyProgress_current plans hk).2
  let E := Equiv.cast (congrArg (A plans i) before)
  let F := Equiv.cast (congrArg (A plans i) after)
  let away (j : {j : Fin plans.length // j ≠ i}) :=
    Equiv.cast (congrArg (A plans j.val) (mbqcOriginalCopyProgress_away plans hk j.val j.property))
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let f := fun j => (v j).charge
  let inC := mbqcOriginalRosterEdgeCharactersBefore plans hk
  let outC := mbqcOriginalRosterEdgeCharactersAfter plans hk
  let ch := (inC f).1
  have hCh : ch = (v i).charge ∘ E.symm :=
    (mbqcOriginalRosterFocusCharacters_apply (plans := plans) (k := k) (ref := k)
      (offset := r) i before (fun _ => rfl) f).1
  let state : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns Unit r :=
    ⟨0,fun p => (v i).clear (p.1 ∘ E),ch⟩
  let move := mbqcOriginalCopyCoherentAdvance state cap s raw (mode i) angles q d b
  let active := mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode s raw a q d b (v i)
  have hActive : active = ⟨fun p => move.clear (p ∘ F.symm,()),move.charge ∘ F⟩ := by
    change (show MBQCOriginalCopyFactor plans (k+1) i from
      ⟨(fun p => (mbqcOriginalCopyCoherentAdvance ⟨0,state.clear,(v i).charge ∘ E.symm⟩
        cap s raw (mode i) angles q d b).clear (p ∘ F.symm,())),
        (mbqcOriginalCopyCoherentAdvance ⟨0,state.clear,(v i).charge ∘ E.symm⟩
          cap s raw (mode i) angles q d b).charge ∘ F⟩) = _
    rw [← hCh]
  let idle (j : {j : Fin plans.length // j ≠ i}) := mbqcOriginalRosterIdleFactor plans hk j.val j.property (v j.val)
  have hFields : split next = (active,idle) := Equiv.apply_symm_apply split _
  have hs : next i = active := congrArg Prod.fst hFields
  have ht (j : {j : Fin plans.length // j ≠ i}) : next j.val = idle j := congrFun (congrArg Prod.snd hFields) j
  have hWord {B C : Type} (h : B = C) (p : C → Bool) :
      (Equiv.cast (congrArg (fun Z : Type => Z → Bool) h)).symm p = p ∘ Equiv.cast h := by
    subst C
    rfl
  have hWord₂ {B C : Type} (h : B = C) (p : B → Bool) :
      (Equiv.cast (congrArg (fun Z : Type => Z → Bool) h)) p = p ∘ (Equiv.cast h).symm := by
    subst C
    rfl
  obtain ⟨w,hProduct,hAt,hAway⟩ := mbqcOriginalRosterCutAt_coherent_clear_product (S := S)
    plans hk cap mode s raw a G (fun j => (v j).clear) η f q d b
  have hFactor : w = fun j => (next j).clear := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [hs,hActive]
      change w i = fun p => move.clear (p ∘ F.symm,())
      let start := Equiv.cast (congrArg (fun r => A plans i r → Bool) before)
      let finish := Equiv.cast (congrArg (fun r => A plans i r → Bool) after)
      let ψ (p : MBQCOriginalCopyBasis plans[i].shape.rows plans[i].shape.columns Unit r) :=
        (v i).clear (start.symm p.1)
      let state₀ : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns Unit r := ⟨0,ψ,ch⟩
      have hStep : w i = fun p =>
          (mbqcOriginalCopyCoherentAdvance state₀ cap s raw (mode i) angles q d b).clear (finish p,()) := hAt
      have hInput : ψ = state.clear := by
        funext p
        exact congrArg (v i).clear (hWord (congrArg (A plans i) before) p.1)
      have hState : state₀ = state := by
        change (⟨0,ψ,ch⟩ : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns Unit r) = ⟨0,state.clear,ch⟩
        rw [hInput]
      rw [hStep,hState]
      funext p
      exact congrArg (fun z => move.clear (z,())) (hWord₂ (congrArg (A plans i) after) p)
    · let j₀ : {j : Fin plans.length // j ≠ i} := ⟨j,hj⟩
      have hv := hAway j₀
      rw [ht j₀,hv]
      funext p
      change (v j).clear ((Equiv.cast (congrArg (fun Z : Type => Z → Bool)
        (congrArg (A plans j) (mbqcOriginalCopyProgress_away plans hk j hj)))) p) = (v j).clear (p ∘ (away j₀).symm)
      rw [hWord₂]
  refine ⟨hProduct.trans (congrArg (fun a => mbqcOriginalRosterClearProduct a η) hFactor),?_⟩
  let full := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) angles q d b
  have hFull : full.charge = move.charge :=
    copyCoherentAdvance_charge_only (mbqcOriginalEdgeCopy_at plans hk) (u.focus hk) state rfl
      cap s raw (mode i) angles q d b
  have hFrame : outC out.charge = (full.charge,(inC f).2) := Equiv.apply_symm_apply outC _
  rw [hFull] at hFrame
  obtain ⟨hA,hI⟩ := mbqcOriginalRosterFocusCharacters_apply (plans := plans) (k := k+1) (ref := k)
    (offset := r+1) i after (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property) out.charge
  change (outC out.charge).1 = out.charge i ∘ F.symm at hA
  change ∀ j, (outC out.charge).2 j = out.charge j.val ∘ (away j).symm at hI
  rw [hFrame] at hA hI
  funext j
  by_cases hj : j = i
  · subst j
    rw [hs,hActive]
    funext p
    have hP := congrFun hA (F p)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hP.symm
  · let j₀ : {j : Fin plans.length // j ≠ i} := ⟨j,hj⟩
    rw [ht j₀]
    funext p
    have hIn : (inC f).2 j₀ = (v j).charge :=
      (mbqcOriginalRosterFocusCharacters_apply (plans := plans) (k := k) (ref := k)
        (offset := r) i before (fun _ => rfl) f).2 j₀
    have hP := congrFun (hI j₀) (away j₀ p)
    change (inC f).2 j₀ (away j₀ p) = out.charge j ((away j₀).symm (away j₀ p)) at hP
    rw [hIn,Equiv.symm_apply_apply] at hP
    exact hP.symm

end

end QSampVerif
