import Theorems.Lem_QSampVerif_NativeSourcePristineLowGroups
import Theorems.Lem_QSampVerif_NativeSourceLowPathOperatorResampling

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

private abbrev Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

/-- The first pristine answers of one original source cell may be varied
independently before the Bell round. The actual requests, raw background
and both rectangular source arms are common to all of those answers. -/
theorem nativeSourcePristineLowCell_sameComputationOperators {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (left right : NativeSourcePristineSite r marks → Bool),
    let chart := nativeSourcePristineLabelEquiv r marks
    let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order family hMarked
    let split := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
    let tickets := nativeSourceExactTagTicketSplit e
    let privateChoice (comp : NativeSourcePristineSite r marks → Bool) := chart.symm ((checked,unchecked),comp)
    let fresh (comp : NativeSourcePristineSite r marks → Bool) := pristine.symm (fun v => (privateChoice comp v).2)
    let path (comp : NativeSourcePristineSite r marks → Bool) : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨request (tickets.symm ((fun v => (privateChoice comp v).1),outside)),
        decode,anchor,reference,split.symm (raw,fresh comp),tail⟩
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (first i.val)
    let ops (comp : NativeSourcePristineSite r marks → Bool) (copied : Fin (r*r) → Bool) (side : Bool) :=
      nativeSourceOrientationPathOperator (fun i => ((path comp).retained (Fin.cast hLen.symm i) side).ideal)
        D I (fun i => ((path comp).retained (Fin.cast hLen.symm i) side).marked) copied
        (cast (congrArg (Density P.n) hLen) (path comp).trailing.2)
    (path left).request = (path right).request ∧ (∀ copied side, ops left copied side = ops right copied side) ∧
    ∀ (_hPrepares : sourceRequestPrepares (path left).request = pick)
      (hLeft : r*r ≤ ((path left).log (r*r)).retained.length)
      (hRight : r*r ≤ ((path right).log (r*r)).retained.length),
    let L := (path left).log (r*r)
    let R := (path right).log (r*r)
    (∀ v : NativeSourcePristineSite r marks,
      let l := keptAtTagVertex r L hLeft v.val
      let r := keptAtTagVertex r R hRight v.val
      l.axes = r.axes ∧ l.label 0 = left v ∧ r.label 0 = right v) ∧
    (∀ p : RSPTagVertex r × Fin 8, p.1 ∉ marks →
      rspTagPrivateLabel r (L.withCheckedTags r marks checked) p =
        rspTagPrivateLabel r (R.withCheckedTags r marks checked) p) := by
  intro windows first next e order family hMarked raw tail outside unchecked checked left right chart pristine split tickets
    privateChoice fresh path D I ops
  have hAxes := (nativeSourcePristineLabelEquiv_comp_resample r marks checked unchecked left right).1
  have hReq : (path left).request = (path right).request :=
    congrArg (fun x => request (tickets.symm (x,outside))) (funext hAxes)
  have hReplay (w : NativeSourcePristineSite r marks → Bool) : (path left).withFreshLabels (path w).request (fresh w) = path w := by
    let form (records : ∀ i : Fin windows.before.length, NativeSourceLowActiveWindowRaw P S κ L i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)) : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨(path w).request,decode,anchor,reference,records,tail⟩
    have hRaw := congrArg Prod.fst (split.apply_symm_apply (raw,fresh left))
    exact congrArg (fun x => form (split.symm (x,fresh w))) hRaw
  have hD (i : Fin (r*r)) : i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true := by
    have hOrder : order.symm (Fin.cast hLen.symm i) = (rspTagVertexOrder r).symm i := rfl
    rw [hMarked,hOrder]
    constructor
    · rintro hi
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hi
      simpa only [← he,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hv
    · intro hi
      exact Finset.mem_map.mpr ⟨_,hi,(rspTagVertexOrder r).apply_symm_apply i⟩
  refine ⟨hReq,?_,?_⟩
  · intro copied side
    have hEq := (path left).withFreshLabels_orientationPathOperator hLen (path right).request (fresh right) D hD
      (fun _ j _ => congrFun hReq j) (fun i _ => congrFun hReq (windows.before.get i).2)
      (fun j _ => congrFun hReq j) copied side
    rw [hReplay right] at hEq
    exact hEq.symm
  · intro hPrepares hLeft hRight leftLog rightLog
    let idx (v : RSPTagVertex r) := Fin.cast hLen.symm (rspTagVertexOrder r v)
    let clock (v : RSPTagVertex r) := (windows.before.get (idx v)).2
    have hOrder (v : RSPTagVertex r) : order v = idx v := rfl
    have hNo (v : NativeSourcePristineSite r marks) : family (order v.val) = none := by
      cases hf : family (order v.val) with
      | none => rfl
      | some f =>
        have hTrue : (family (order v.val)).isSome = true := by rw [hf]; rfl
        exact False.elim (v.property (by simpa only [Equiv.symm_apply_apply] using (hMarked _).mp hTrue))
    have hRawWord (w : NativeSourcePristineSite r marks → Bool) (v : NativeSourcePristineSite r marks) :
        nativeSourceLowActiveKeptLabel (family (order v.val)) ((path w).raw (order v.val)).2 = (privateChoice w v).2 := by
      have h := (path left).withFreshLabels_raw_label (path w).request (fresh w) (order v.val) (hNo v)
      rw [hReplay w] at h
      exact h.trans (nativeSourceLowFreshLabelsPristineOfOrder_fill marks order family hMarked
        (fun u => (privateChoice w u).2) v (hNo v))
    have hRow (w : NativeSourcePristineSite r marks → Bool) (hW : sourceRequestPrepares (path w).request = pick)
        (hw : r*r ≤ ((path w).log (r*r)).retained.length) (v : NativeSourcePristineSite r marks) :
        keptAtTagVertex r ((path w).log (r*r)) hw v.val =
          ⟨clock v.val,sourceRequestAxes ((path w).request (clock v.val)),(privateChoice w v).2⟩ := by
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (path w).request) (r*r) N := by
        rw [hW]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      have h := (path w).retainedRow hLen (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule hw v.val
      have hWord := hRawWord w v
      rw [hOrder] at hWord
      exact h.trans (congrArg (RSPRetainedPreparation.mk (clock v.val) (sourceRequestAxes ((path w).request (clock v.val)))) hWord)
    have hL (v : NativeSourcePristineSite r marks) := hRow left hPrepares hLeft v
    have hR (v : NativeSourcePristineSite r marks) := hRow right ((congrArg sourceRequestPrepares hReq).symm.trans hPrepares) hRight v
    have hExact := nativeSourcePristineLabelEquiv_comp_resample r marks checked unchecked left right
    refine ⟨fun v => ?_,?_⟩
    · rw [hL v,hR v]
      exact ⟨congrArg (fun req => sourceRequestAxes (req (clock v.val))) hReq,hExact.2.2.1 v,hExact.2.2.2 v⟩
    · rintro ⟨v,j⟩ hv
      have hTag : rspTagPrivateLabel r leftLog (v,j) = rspTagPrivateLabel r rightLog (v,j) := by
        rw [rspTagPrivateLabel_kept r leftLog hLeft,rspTagPrivateLabel_kept r rightLog hRight,hL ⟨v,hv⟩,hR ⟨v,hv⟩]
        exact Prod.ext (congrFun (congrArg (fun req => sourceRequestAxes (req (clock v))) hReq) j.succ)
          (hExact.2.1 ⟨v,hv⟩ j)
      rw [RSPAttemptLog.withCheckedTags_tag r marks leftLog checked hLeft,
        RSPAttemptLog.withCheckedTags_tag r marks rightLog checked hRight,hTag]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
