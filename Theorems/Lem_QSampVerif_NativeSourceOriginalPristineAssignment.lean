import Theorems.Lem_QSampVerif_NativeSourcePristineClockRequests
import Theorems.Lem_QSampVerif_NativeSourceLowPristineCoordinates

set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

def nativeSourcePristineRetainedOrder {r N : ℕ} [NeZero r] (pick : ℕ → Bool)
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r) :
    RSPTagVertex r ≃ Fin (rspSourceKeepWindows pick (r*r) N).before.length :=
  (rspTagVertexOrder r).trans {
    toFun := Fin.cast hLen.symm
    invFun := Fin.cast hLen
    left_inv _ := Fin.ext rfl
    right_inv _ := Fin.ext rfl }

/-- Replaying the inverse sampling chart at the actual original source
clock changes exactly the checked pristine labels. All raw source work
and all test inputs stay at their original positions. -/
theorem nativeSourceOriginalPristineAssignment
    {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode) (hK : modes.length = r*r)
    (fixed : Fin N → NativeSourceSetupWithoutTags bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (pick : ℕ → Bool) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (marks : Finset (RSPTagVertex r)) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let tag := nativeSourceExactTagTicketSplit e
    ∀ (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMark : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (p : NativeSourceLowFixedPath P S κ L windows family) (base : NativeSourcePristineChoice r marks)
      (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let inv := nativeSourcePristineLabelEquiv r marks
    let z := inv.symm ((a,(inv base).1.2),(inv base).2)
    let coins (s : NativeSourcePristineChoice r marks) := rspSourceSectionCoins
      (nativeSourceSetupFromTagAxes bits N fixed (tag.symm ((fun v => (s v).1),outside))) cipher
    let request (s : NativeSourcePristineChoice r marks) := rspIndexedRequest C₀ d modes (coins s)
    let fresh := (nativeSourceLowFreshLabelsPristineOfOrder marks order family hMark).symm (fun v => (z v).2)
    let q := p.withFreshLabels (request z) fresh
    rspIndexedChoice C₀ modes.length d (coins base) = pick → p.request = request base →
    (∀ v : NativeSourcePristineSite r marks, nativeSourceLowActiveKeptLabel (family (order v.val)) (p.raw (order v.val)).2 = (base v).2) →
    ∀ {I : Fin (r*r) → Type*} (X : NativeSourceOrientationHistory S κ L P.n r I), X.log = p.log (r*r) →
    q.log (r*r) = X.log.withCheckedTags r marks a ∧
    (∀ i : Fin windows.before.length, ∀ j ∈ (windows.before.get i).1, p.request j = request z j) ∧
    (∀ j ∈ windows.after, p.request j = request z j) ∧
    (∀ i : Fin windows.before.length, (family i).isSome = true →
      p.request (windows.before.get i).2 = request z (windows.before.get i).2) ∧
    ∀ v : NativeSourcePristineSite r marks, ∀ k : Fin 9,
      (sourceRequestAxes (request z (windows.before.get (order v.val)).2) k,
        nativeSourceLowActiveKeptLabel (family (order v.val)) (q.raw (order v.val)).2 k) = X.labels marks a v.val k := by
  intro windows order e tag outside family hMark p base a inv z coins request fresh q hPick hP hBaseBits I X hLog
  let qAxes (s : NativeSourcePristineChoice r marks) := tag.symm ((fun v => (s v).1),outside)
  have hKeep := nativeSourceOriginalTagSetup_requestControls fixed cipher C₀ d modes (qAxes z) (qAxes base)
  have hNew : rspIndexedChoice C₀ modes.length d (coins z) = pick := hKeep.1.trans hPick
  have hPrepares : sourceRequestPrepares (request z) = sourceRequestPrepares p.request := by
    rw [hP]
    exact hKeep.2.1
  have hTest (i : ℕ) (hi : sourceRequestPrepares (request z) i = false) : request z i = p.request i := by
    rw [hP]
    exact hKeep.2.2 i hi
  have hClock : windows.flatten = List.range N := (rspSourceKeepWindows_spec pick (r*r) N).2
  have hKept : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
    rw [hP,nativeSourceIndexedRequest_prepares,hPick]
    exact (rspSourceKeepWindows_spec pick (r*r) N).1
  have hSame := nativeSourcePristineClockRequest_same marks pick hLen fixed cipher C₀ d modes outside
    (fun v => (base v).1) (fun v => (z v).1)
  have hUnretained (j : ℕ) (hj : j ∈ (windows.before.flatMap Prod.fst) ++ windows.after) : p.request j = request z j := by
    obtain ⟨i,hi,hNo⟩ := nativeSourcePristineAttemptEmbedding_unretained marks pick hLen j hj
    rw [hP,← hi]
    exact hSame.1 i hNo
  have hBefore (i : Fin windows.before.length) (j : ℕ) (hj : j ∈ (windows.before.get i).1) : p.request j = request z j :=
    hUnretained j (List.mem_append_left _ (List.mem_flatMap.mpr ⟨windows.before.get i,List.get_mem _ _,hj⟩))
  have hAfter (j : ℕ) (hj : j ∈ windows.after) : p.request j = request z j :=
    hUnretained j (List.mem_append_right _ hj)
  have hMarksAt (i : Fin windows.before.length) (hi : (family i).isSome = true) :
      p.request (windows.before.get i).2 = request z (windows.before.get i).2 := by
    rw [hP]
    exact hSame.2 i ((hMark i).mp hi)
  let axis (v : NativeSourcePristineSite r marks) :=
    let clock := e v
    let mode := modes.getD (rspKeptIndices pick (r*r) clock.val).length .computational
    mode.axis (bitsEquivFin 2 (fixed clock).2)
  have hAxis (s : NativeSourcePristineChoice r marks) (hp : rspIndexedChoice C₀ modes.length d (coins s) = pick)
      (v : NativeSourcePristineSite r marks) :
      sourceRequestAxes (request s (windows.before.get (order v.val)).2) = Fin.cons (axis v) (s v).1 := by
    have h := nativeSourcePristineClockRequest_prepare marks pick hLen fixed cipher C₀ d modes hK outside (fun v => (s v).1) hp v
    have hl : (e v).val = (windows.before.get (order v.val)).2 := nativeSourcePristineAttemptEmbedding_clock marks pick hLen v
    rw [← hl]
    change sourceRequestAxes (request s (e v).val) = _
    change request s (e v).val = _ at h
    rw [h]
    rfl
  have hPFull : (p.log (r*r)).retained.length = r*r := (p.retained_length (r*r) N hClock hKept).trans hLen
  have hRow (v : NativeSourcePristineSite r marks) :
      keptAtTagVertex r X.log X.kept v.val = ⟨(windows.before.get (order v.val)).2,Fin.cons (axis v) (base v).1,(base v).2⟩ := by
    rw [keptAtTagVertex_eq_of_log X.log (p.log (r*r)) hLog X.kept hPFull.ge]
    have h := p.retainedRow hLen hClock hKept hPFull.ge v.val
    change keptAtTagVertex r (p.log (r*r)) hPFull.ge v.val =
      ⟨(windows.before.get (order v.val)).2, sourceRequestAxes (p.request (windows.before.get (order v.val)).2),
        nativeSourceLowActiveKeptLabel (family (order v.val)) (p.raw (order v.val)).2⟩ at h
    rw [hP,hAxis base hPick v,hBaseBits v] at h
    exact h
  have hBase (v : NativeSourcePristineSite r marks) :
      let row := keptAtTagVertex r X.log X.kept v.val
      (∀ j : Fin 8, row.axes j.succ = (base v).1 j) ∧ row.label = (base v).2 := by
    dsimp only
    rw [hRow v]
    exact ⟨fun _ => rfl,rfl⟩
  have hExactAxes (v : NativeSourcePristineSite r marks) :
      sourceRequestAxes (request z (windows.before.get (order v.val)).2) =
        (Fin.cons ((keptAtTagVertex r X.log X.kept v.val).axes 0) (z v).1 : Fin 9 → Axis) := by
    rw [hAxis z hNew v,hRow v]
    rfl
  have hLabels := p.withFreshLabels_pristineCoordinates X marks order hMark base a hBase (request z) hExactAxes
  have hPristine (v : RSPTagVertex r) (hv : v ∉ marks) (j : Fin 9) :
      (sourceRequestAxes (request z (windows.before.get (order v)).2) j,
        nativeSourceLowActiveKeptLabel (family (order v)) (q.raw (order v)).2 j) = X.labels marks a v j :=
    hLabels ⟨v,hv⟩ j
  have hRelabel := p.withFreshLabels_log_checkedTags hLen hClock hKept (request z) fresh hPrepares hTest X hLog marks a hMark
    (fun i hi => congrArg sourceRequestAxes (hMarksAt i hi).symm) hPristine
  exact ⟨hRelabel,hBefore,hAfter,hMarksAt,hLabels⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
