import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderJointInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryNodeDensity

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev ChildKeys (v : ℕ) := Fin 14 → RegisterKeys v 3
private abbrev CheckKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private noncomputable def originalNodePreparedJoint
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (η : Children v → P.Passive node member → ℂ) (u : Children v) (r : P.Load node member) : ℂ :=
  let t := P.originalNodeLoadedSpectators node member r
  let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
  P.originalLoadedAncillaryAmplitude node member A r *
    (P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K) t * η u (t.1,t.2.2))

theorem originalNodePreparedJoint_apply
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (η : Children v → P.Passive node member → ℂ) (u : Children v) (r : P.Load node member) :
    P.originalNodePreparedJoint node member π K η u r =
      let t := P.originalNodeLoadedSpectators node member r
      let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
      P.originalLoadedAncillaryAmplitude node member A r *
        (P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K) t * η u (r.1,r.2.2)) := rfl

/-- The original first-round supplied encoder and resource columns,
with any coherent input on all child triples and the passive reference. -/
noncomputable def originalNodeArbitraryCipherColumn
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : ChildKeys v) (b : Fin 14 → UseDecodedRecord)
    (η : Children v → P.Passive node member → ℂ) : QState ambient :=
  P.originalNodeJointCipherColumn node member split tr π K child b (P.originalNodePreparedJoint node member π K η)

/-- The clear computation and child words at the start of the original
140-use chronology, including every original passive reference wire. -/
noncomputable def originalNodeClearWorkingInput
    (η : Children v → P.Passive node member → ℂ) :
    NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ :=
  originalNodeBareWorkingColumn v η

private theorem originalNodeBareWorkingColumn_mulRef {R S : Type*} (v : ℕ)
    (A H : R → ℂ) (m : R → S) (η : Children v → S → ℂ) :
    originalNodeBareWorkingColumn v (fun u r => A r * (H r * η u (m r))) =
      fun a => A a.2 * (H a.2 * originalNodeBareWorkingColumn v η (nativeUseLayerBareMapRef v 0 m a)) := by
  funext a
  unfold originalNodeBareWorkingColumn nativeUseLayerBareMapRef
  dsimp only
  exact (mul_left_comm _ _ _).trans (congrArg (A a.2 * ·) (mul_left_comm _ _ _))

private theorem originalNodePreparedJoint_bare
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (η : Children v → P.Passive node member → ℂ) :
    let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
    let g := P.originalNodeLoadedSpectators node member
    let passive (t : P.Spectator node member) : P.Passive node member := (t.1,t.2.2)
    let h := P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K)
    let ξ := P.originalNodeClearWorkingInput node member η
    P.originalNodeJointLoadedBare node member (P.originalNodePreparedJoint node member π K η) =
      fun a =>
        let t := nativeUseLayerBareMapRef v 0 g a
        P.originalLoadedAncillaryAmplitude node member A a.2 *
          (h t.2 * ξ (nativeUseLayerBareMapRef v 0 passive t)) := by
  intro A g passive h ξ
  rw [P.originalNodeJointLoadedBare_eq_workingColumn]
  exact originalNodeBareWorkingColumn_mulRef v (P.originalLoadedAncillaryAmplitude node member A)
    (h ∘ g) (passive ∘ g) η

/-- The actual arbitrary encoder answer starts the consumed-key
calculation on the same clear child tensor and passive reference. -/
theorem originalNodeArbitraryCipherColumn_encoder {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : ChildKeys v) (b : Fin 14 → UseDecodedRecord)
    (η : Children v → P.Passive node member → ℂ)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let p := originalNodeUsePads node member tr K child
    let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
    let g := P.originalNodeLoadedSpectators node member
    let passive (t : P.Spectator node member) : P.Passive node member := (t.1,t.2.2)
    let h := P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K)
    let ξ := P.originalNodeClearWorkingInput node member η
    let bare (a : NativeUseLayerBareRegister v 0 (P.Load node member)) :=
      let t := nativeUseLayerBareMapRef v 0 g a
      P.originalLoadedAncillaryAmplitude node member A a.2 *
        (h t.2 * ξ (nativeUseLayerBareMapRef v 0 passive t))
    let padded := nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseLayerFutureTensor v split tr b 0 bare
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ
        (G *ᵥ P.originalNodeArbitraryCipherColumn node member split tr π K child b η) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ padded := by
  intro p A g passive h ξ bare padded
  let χ := P.originalNodePreparedJoint node member π K η
  let run (φ : NativeUseLayerBareRegister v 0 (P.Load node member) → ℂ) :=
    P.originalNodeEncoderOuter node member split tr F G *ᵥ
      (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ nativeUseLayerFutureTensor v split tr b 0 φ)
  calc
    _ = run (P.originalNodeJointLoadedBare node member χ) :=
      P.originalNodeEncoderOuter_namedJointLoaded node member split tr π K child b F G χ
    _ = run bare := congrArg run (P.originalNodePreparedJoint_bare node member π K η)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
