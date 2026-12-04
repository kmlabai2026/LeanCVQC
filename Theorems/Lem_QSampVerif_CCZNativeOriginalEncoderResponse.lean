import Theorems.Lem_QSampVerif_CCZNativePlacedNodeOutput
import Theorems.Lem_QSampVerif_CCZNativeOriginalLoadedInitialPad
import Theorems.Lem_QSampVerif_NativePacketCompletePaths

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := P.OriginalNodeLoadedReference node member

private noncomputable def originalNodeEncoderStep : RoundStep ambient :=
  ⟨[],(nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)).circ,[]⟩

/-- The literal original round-zero public encoder, prior to any
child use or controlled resource choice. -/
noncomputable def originalNodeEncoderMatrix : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  (P.originalNodeEncoderStep node).responseMatrix []

theorem originalNodeEncoderMatrix_apply (ψ : QState ambient) :
    P.originalNodeEncoderMatrix node *ᵥ ψ =
      runLayered (nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)).circ ψ := by
  unfold originalNodeEncoderMatrix
  rw [RoundStep.responseMatrix_mulVec]
  change runLayered (nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)).circ
    (loadX [] (padEnc []) ψ) = _
  have hLoad : loadX [] (padEnc []) ψ = ψ := by
    unfold loadX
    have h (i : Fin ambient) : xmask [] (padEnc []) i = false := rfl
    simp only [h,Bool.xor_false]
  rw [hLoad]

theorem originalNodeEncoderMatrix_isometry :
    (P.originalNodeEncoderMatrix node)ᴴ * P.originalNodeEncoderMatrix node = 1 :=
  (P.originalNodeEncoderStep node).responseMatrix_unitary []

/-- The complete literal ciphertext reply at the original encoder,
with its output columns indexed by the next original physical chart. -/
noncomputable def originalNodeEncoderOuter {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Ref node member)) ℂ :=
  (answerOperator (F.step 0) (F.msg 0) (F.raw 0) * G * (P.originalNodeEncoderMatrix node)ᴴ).submatrix id
    (P.originalNodeLoadedInputBasis node member split tr).symm

private theorem encoderResponse_mulVec {In Mid Out : Type*}
    [Fintype In] [Fintype Mid] [Fintype Out] [DecidableEq In]
    (W : Matrix In In ℂ) (K : Matrix Out Out ℂ) (G : Matrix Out In ℂ) (E : In ≃ Mid) (ψ : In → ℂ)
    (hW : Wᴴ * W = 1) :
    K *ᵥ (G *ᵥ ψ) = ((K * G * Wᴴ).submatrix id E.symm) *ᵥ ((W *ᵥ ψ) ∘ E.symm) := by
  let L := K * G * Wᴴ
  let ξ := W *ᵥ ψ
  have hv : (ξ ∘ E.symm) ∘ E = ξ := funext fun x => congrArg ξ (E.symm_apply_apply x)
  have h := Matrix.submatrix_mulVec_equiv L (ξ ∘ E.symm) (Equiv.refl Out) E.symm
  change (L.submatrix (Equiv.refl Out) E.symm) *ᵥ (ξ ∘ E.symm) = (L *ᵥ ((ξ ∘ E.symm) ∘ E)) ∘ id at h
  rw [hv,Function.comp_id] at h
  change K *ᵥ (G *ᵥ ψ) = (L.submatrix (Equiv.refl Out) E.symm) *ᵥ ((W *ᵥ ψ) ∘ E.symm)
  change K *ᵥ (G *ᵥ ψ) = (L.submatrix (Equiv.refl Out) E.symm) *ᵥ (ξ ∘ E.symm)
  rw [h]
  have hL : L * W = K * G := by
    unfold L
    rw [Matrix.mul_assoc (K*G),hW,Matrix.mul_one]
  unfold ξ
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hL]

/-- The collapsed original round-zero action can be attached to any
incoming joint ciphertext operator and the exact next carrier. -/
theorem originalNodeEncoderOuter_mulVec {n : ℕ} [Fintype (P.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ) (ψ : QState ambient) :
    let W := P.originalNodeEncoderMatrix node
    let K := answerOperator (F.step 0) (F.msg 0) (F.raw 0)
    let E := P.originalNodeLoadedInputBasis node member split tr
    K *ᵥ (G *ᵥ ψ) = P.originalNodeEncoderOuter node member split tr F G *ᵥ ((W *ᵥ ψ) ∘ E.symm) := by
  intro W K E
  exact encoderResponse_mulVec W K G E ψ (P.originalNodeEncoderMatrix_isometry node)

/-- The original round-zero reply acts on the physically loaded
encoded plus state, carrying any disjoint unopened resource or
external amplitude through the public encoder. -/
theorem originalNodeEncoderOuter_loaded {n : ℕ} [Fintype (P.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42) (resources : QState ambient)
    (hIndependent : ∀ x, let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
      resources ((ambientPacketBasis place).symm (0,(ambientPacketBasis place x).2)) = resources x) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let initial : QState ambient := fun x => encodeRegister v 42 π keys
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis place x).1 () * resources x
    let encoded : QState ambient := fun x => encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys)
      (fun a (_ : Unit) => outerEncodedPlus a) (ambientPacketBasis place x).1 () * resources x
    let E := P.originalNodeLoadedInputBasis node member split tr
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ (encoded ∘ E.symm) := by
  intro place initial encoded E
  have h : P.originalNodeEncoderMatrix node *ᵥ initial = encoded :=
    (P.originalNodeEncoderMatrix_apply node initial).trans (P.outerEncoder_originalResourceProduct node π keys resources hIndependent)
  exact (P.originalNodeEncoderOuter_mulVec node member split tr F G initial).trans
    (congrArg (fun z => P.originalNodeEncoderOuter node member split tr F G *ᵥ (z ∘ E.symm)) h)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
