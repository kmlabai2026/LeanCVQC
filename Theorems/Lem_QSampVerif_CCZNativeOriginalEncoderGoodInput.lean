import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderSpectators
import Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderResponse

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := P.OriginalNodeLoadedReference node member

private theorem encodeRegister_spectator_mul {v n : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (φ : Qubits n → ℂ) (η : R → ℂ)
    (x : RegisterBasis v n) (r : R) :
    encodeRegister v n π k (fun a t => φ a * η t) x r =
      encodeRegister v n π k (fun a (_ : Unit) => φ a) x () * η r := by
  unfold encodeRegister
  simp only [Finset.sum_mul,mul_assoc]

/-- The original arbitrary native encoder reply acts on the physical
good child product and the fresh placed resources. Its exact next
state is the loaded native 140-use input, with the original joint
unnormalized reference amplitude preserved. -/
theorem originalNodeEncoderOuter_goodLoaded {n : ℕ}
    [Fintype (P.Ref node member)] [DecidableEq (P.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ) (η : P.Ref node member → ℂ) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let p := originalNodeUsePads node member tr K child
    let E := P.originalNodeLoadedInputBasis node member split tr
    let L := nativeUseLayerInitialEquiv v split tr (P.Ref node member)
    let kids (x : Qubits ambient) (i : Fin 14) :=
      authenticatedMagicColumn π (child i) (fun j => P.decoderPacketReport x (node.childPacket member i j))
    let fresh (x : Qubits ambient) (i : Fin 14) :=
      nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 ((L (E x)).1 i).2
    let resources (x : Qubits ambient) := (∏ i, kids x i) * (∏ i, fresh x i) * η (L (E x)).2
    let initial : QState ambient := fun x => encodeRegister v 42 π (originalNodeOuterKeys K)
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis place x).1 () * resources x
    let ψ (d : NativeUseLayerData) (r : P.Ref node member) := outerEncodedPlus (transversalQuestions.symm d) * η r
    let padded := nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic ψ)
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ padded := by
  intro place p E L kids fresh resources initial ψ padded
  let B := ambientPacketBasis place
  have hIndependent (x : Qubits ambient) : resources (B.symm (0,(B x).2)) = resources x := by
    let y := B.symm (0,(B x).2)
    have hOutside (w : Fin ambient) (hw : w ∉ Set.range place) : y w = x w := by
      let s : AmbientPacketReference place := (B x).2
      have hPair : B y = (0,s) := B.apply_symm_apply (0,s)
      have hs := congrArg Prod.snd hPair
      exact (ambientPacketBasis_unused place y ⟨w,hw⟩).symm.trans
        ((congrFun hs ⟨w,hw⟩).trans (ambientPacketBasis_unused place x ⟨w,hw⟩))
    have hK (i : Fin 14) : kids y i = kids x i := congrArg (authenticatedMagicColumn π (child i))
      (funext (P.originalNodeEncoder_child_fixed node member y x hOutside i))
    have hS := P.originalNodeLoadedInputBasis_encoderSpectators node member split tr y x hOutside
    have hT (i : Fin 14) : fresh y i = fresh x i :=
      congrArg (nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10) (hS.1 i)
    have hR : (L (E y)).2 = (L (E x)).2 := hS.2
    change (∏ i, kids y i) * (∏ i, fresh y i) * η (L (E y)).2 = _
    simp only [hK,hT,hR,resources,y]
  let encoded : QState ambient := fun x => encodeRegister v 42 π
    (runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K))
    (fun a (_ : Unit) => outerEncodedPlus a) (B x).1 () * resources x
  have hLoaded (x : Qubits ambient) : padded (E x) = encoded x := by
    let φ (a : Qubits 42) (r : P.Ref node member) := outerEncodedPlus a * η r
    have hChart : padded (E x) = (∏ i, kids x i) * (∏ i, fresh x i) *
        encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K))
          φ (B x).1 (L (E x)).2 := P.originalNodeLoadedGoodInput_factor node member split tr π K child b φ x
    rw [hChart,encodeRegister_spectator_mul]
    unfold encoded resources
    ac_rfl
  have hEq : encoded ∘ E.symm = padded := by
    funext a
    have hx := (hLoaded (E.symm a)).symm
    rw [E.apply_symm_apply] at hx
    exact hx
  have hResponse : answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ (encoded ∘ E.symm) :=
    P.originalNodeEncoderOuter_loaded node member split tr F G π (originalNodeOuterKeys K) resources hIndependent
  exact hResponse.trans (congrArg (P.originalNodeEncoderOuter node member split tr F G *ᵥ ·) hEq)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
