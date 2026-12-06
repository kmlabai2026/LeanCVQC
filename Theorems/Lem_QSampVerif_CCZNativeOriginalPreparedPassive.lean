import Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedNodeInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeInputPads
import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedDecoderSpectators
import Theorems.Lem_QSampVerif_CCZNativeLayerReference

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := L.OriginalNodeLoadedReference node member
private abbrev Passive := L.OriginalNodePassiveSpectators node member

/-- The originally unopened alternate members, with the outside wire
coordinates carried along for an arbitrary continuation. -/
def originalNodePreparedInactiveColumn (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (r : L.Passive node member) : ℂ :=
  ∏ i : Fin 14, originalNodeInactive node member π K order i (r.1 i)

private theorem cipherBasis_false_syndrome (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (j : Fin 3) (c : Fin 9) (r : Report v) :
    cipherBasis v π (K (CCZNodeAuxPacket.checkZ j c)) false r =
      (originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)).1 j c r () := by
  let F (k : Bool → Unit → ℂ) := encrypt π (K (CCZNodeAuxPacket.checkZ j c)) (encodeWithTraps v k) r ()
  have h : (fun b (_ : Unit) => if b = false then (1 : ℂ) else 0) =
      (fun b (_ : Unit) => if b then (0 : ℂ) else 1) := by
    funext b u
    cases b <;> rfl
  exact congrArg F h

/-- Split the original loaded auxiliary product into the syndrome
input, the decoder H input and the untouched original alternatives.
This uses the same ancestor packet keys as both original pad averages. -/
theorem originalNodePreparedPassiveColumn_split (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (r : L.Load node member) :
    L.originalNodePreparedPassiveColumn node member π K order r =
      L.originalLoadedAncillaryAmplitude node member
        (originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)) r *
        (L.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K)
          (L.originalNodeLoadedSpectators node member r) *
          L.originalNodePreparedInactiveColumn node member π K order (r.1,r.2.2)) := by
  unfold originalNodePreparedPassiveColumn originalLoadedAncillaryAmplitude
    originalNodeLoadedDecoderAuxiliary originalNodePreparedInactiveColumn originalNodeLoadedSpectators
  simp only [cipherBasis_false_syndrome]
  unfold originalSyndromePaddedAux originalNodeCheckKeys originalNodeDecoderKeys clearSyndromeAncillas
  ac_rfl

/-- The initial clear use input for all fourteen original CCZ
children, with every unopened alternative at its actual packet key
and the entire outside register left in the continuation. -/
def originalNodePreparedClearInput (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (ξ : NativeUseLayerBareRegister v 0 (L.Passive node member) → ℂ)
    (x : NativeUseLayerBareRegister v 0 (L.Passive node member)) : ℂ :=
  L.originalNodePreparedInactiveColumn node member π K order x.2 * ξ x

/-- The initial input of the original arbitrary-use average, with
the decoder and syndrome factors in their individual pad fibers. -/
theorem originalNodePreparedClearInput_load (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (ξ : NativeUseLayerBareRegister v 0 (L.Passive node member) → ℂ)
    (a : NativeUseLayerBareRegister v 0 (L.Load node member)) :
    let p (r : L.Load node member) : L.Passive node member := (r.1,r.2.2)
    let t := nativeUseLayerBareMapRef v 0 (L.originalNodeLoadedSpectators node member) a
    L.originalNodePreparedPassiveColumn node member π K order a.2 * ξ (nativeUseLayerBareMapRef v 0 p a) =
      L.originalLoadedAncillaryAmplitude node member
        (originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)) a.2 *
        (L.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K) t.2 *
          L.originalNodePreparedClearInput node member π K order ξ (nativeUseLayerBareMapRef v 0 p a)) := by
  intro p t
  rw [L.originalNodePreparedPassiveColumn_split]
  unfold originalNodePreparedClearInput t nativeUseLayerBareMapRef p
  ac_rfl

/-- Rechart the original unopened members through the syndrome
reference into their actual surviving decoder carrier. -/
theorem originalNodePreparedInactiveColumn_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (r : AmbientPacketReference (L.syndromePlace node member)) :
    let E := L.originalNodeUseTerminalBasis node member split tr
    let y := L.syndromeFiberBase node member r
    let D := L.originalDecoderFullInputBasis node member (0,r)
    let t := ((E y).1).2
    L.originalNodePreparedInactiveColumn node member π K order (t.1,t.2.2) =
      L.originalNodePreparedInactiveColumn node member π K order
        (L.originalNodeDecoderPassiveSpectators node member split tr D.2.2.2) :=
  congrArg (L.originalNodePreparedInactiveColumn node member π K order)
    (L.originalNodeDecoderPassiveSpectators_syndrome node member split tr r)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
