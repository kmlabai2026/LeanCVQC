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
    (path left).request = (path right).request ∧ ∀ copied side, ops left copied side = ops right copied side := by
  intro windows first next e order family hMarked raw tail outside unchecked checked left right chart pristine split tickets
    privateChoice fresh path D I ops
  have hAxes := (nativeSourcePristineLabelEquiv_comp_resample r marks checked unchecked left right).1
  have hReq : (path left).request = (path right).request :=
    congrArg (fun x => request (tickets.symm (x,outside))) (funext hAxes)
  refine ⟨hReq,fun copied side => ?_⟩
  have hReplay : (path left).withFreshLabels (path right).request (fresh right) = path right := by
    let form (w : ∀ i : Fin windows.before.length, NativeSourceLowActiveWindowRaw P S κ L i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)) : NativeSourceLowFixedPath P S κ L windows family :=
      ⟨(path right).request,decode,anchor,reference,w,tail⟩
    have hRaw := congrArg Prod.fst (split.apply_symm_apply (raw,fresh left))
    exact congrArg (fun x => form (split.symm (x,fresh right))) hRaw
  have hD (i : Fin (r*r)) : i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true := by
    have hOrder : order.symm (Fin.cast hLen.symm i) = (rspTagVertexOrder r).symm i := rfl
    rw [hMarked,hOrder]
    constructor
    · rintro hi
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hi
      simpa only [← he,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hv
    · intro hi
      exact Finset.mem_map.mpr ⟨_,hi,(rspTagVertexOrder r).apply_symm_apply i⟩
  have hEq := (path left).withFreshLabels_orientationPathOperator hLen (path right).request (fresh right) D hD
    (fun _ j _ => congrFun hReq j) (fun i _ => congrFun hReq (windows.before.get i).2)
    (fun j _ => congrFun hReq j) copied side
  rw [hReplay] at hEq
  exact hEq.symm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
