import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralLayer
import Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeJoint
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOuter
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

attribute [local irreducible] NativePacketReadPath.fixedDirectPauliOperator nativeUseLayerPrepareAt
  originalDecoderDirectOuter nativeOriginalSyndromePrepare CCZGlobalPreparationLayout.originalDecoderFullSyndromePrepare

def originalNodeFieldSuffix {n : ℕ} (F : NativePacketPathFields n) (k : ℕ) :
    NativePacketPathFields n :=
  ⟨fun j => F.step (k+j),fun j => F.msg (k+j),fun j => F.raw (k+j)⟩

private abbrev Use (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Joint := P.OriginalUseSyndromeJointRef node member
private abbrev Output := P.OriginalDecoderRetainedBasis node member

/-- The complete original ciphertext tail after the fourteen native
use invocations, on the actual physical syndrome input register. -/
noncomputable def originalNodeCiphertextTail {n : ℕ}
    (cap : ℕ) (F : NativePacketPathFields n) (s : Syn v) (d : OriginalDecoderPauliTape v)
    (A : Matrix (Qubits n) (Qubits ambient) ℂ) : Matrix (Qubits n) (P.Output node member) ℂ :=
  let K := A * (nativeOriginalSyndromePrepare (P.syndromePlace node member))ᴴ
  let G₂ := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap)
    (F.msg 141) K (F.raw 141) s
  let G₃ := answerOperator (F.step 142) (F.msg 142) (F.raw 142) * G₂ *
    (P.originalDecoderFullSyndromePrepare node member)ᴴ
  originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) (Equiv.refl _) (fun _ => (false,false)) d G₃

/-- The exact common ciphertext operator for the complete original
node. The input is already expressed in the outer encoder's physical
output chart. All 154 literal replies are available in the same path;
the remaining 153 after that encoder are consumed here. -/
noncomputable def originalNodeCiphertextOperator {n : ℕ}
    [Fintype (P.Joint node member)] [DecidableEq (P.Joint node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (q : Use v) (s : Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Joint node member)) ℂ) :
    Matrix (Qubits n) (P.Output node member) ℂ :=
  let L := (originalNodeFieldSuffix F 1).readPath (fun k => nativeCCZOriginalLayerSelector v cap k) (fun _ => ∅)
  let C (k : ℕ) := NativeUseLayerRegister v split tr k (P.Joint node member)
  let W := nativeUseLayerPrepareAt (Ref := P.Joint node member) v split tr
  let G₁ := L.fixedDirectPauliOperator (C := C) W 0 (14*10) q G
  let E := P.originalUseSyndromeJointBoundary node member split tr
  P.originalNodeCiphertextTail node member cap F s d (G₁.submatrix id E.symm)

/-- The same fixed ciphertext operator transports every accepted
decoded refinement of the same complete native record through the
original four concatenated physical stages. -/
theorem originalNodeCiphertextOperator_of_guards {n : ℕ}
    [Fintype (P.Joint node member)] [DecidableEq (P.Joint node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (cap : ℕ) (F : NativePacketPathFields n) (q : Use v) (s : Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Joint node member)) ℂ) :
    let L := nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) π split tr b
    let C (k : ℕ) := NativeUseLayerRegister v split tr k (P.Joint node member)
    let W := nativeUseLayerPrepareAt (Ref := P.Joint node member) v split tr
    let G₁ := L.fixedDirectPauliOperator (C := C) W 0 (14*10) q G
    let E := P.originalUseSyndromeJointBoundary node member split tr
    let K := G₁.submatrix id E.symm * (nativeOriginalSyndromePrepare (P.syndromePlace node member))ᴴ
    let G₂ := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap)
      (F.msg 141) K (F.raw 141) s
    let G₃ := answerOperator (F.step 142) (F.msg 142) (F.raw 142) * G₂ *
      (P.originalDecoderFullSyndromePrepare node member)ᴴ
    originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π bell d G₃ =
      P.originalNodeCiphertextOperator node member split tr cap F q s d G := by
  intro L C W G₁ E K G₂ G₃
  let F₁ := originalNodeFieldSuffix F 1
  let read := fun k => @nativeCCZOriginalLayerSelector v cap k (F₁.step k).outW.length
  let P₁ := F₁.readPath read (fun _ => ∅)
  have hUse : G₁ = P₁.fixedDirectPauliOperator (C := C) W 0 (14*10) q G := by
    change (nativeCCZOriginalLayerReadPath cap F₁ π split tr b).fixedDirectPauliOperator (C := C) W 0 (14*10) q G = _
    unfold nativeCCZOriginalLayerReadPath
    exact fixedDirectReadPath_guard_irrel (C := C) (m := nativeUseLayerGroupWidth v) F₁ read _ _ W 0 (14*10) q G
  calc
    _ = originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) (Equiv.refl _) (fun _ => (false,false)) d G₃ :=
      originalDecoderDirectOuter_independent _ _ _ _ _ _ _ _
    _ = _ := by
      let tail (J : Matrix (Qubits n) (C (physicalReadPathEnd 0 (14*10))) ℂ) :=
        P.originalNodeCiphertextTail node member cap F s d (J.submatrix id E.symm)
      change tail G₁ = tail (P₁.fixedDirectPauliOperator (C := C) W 0 (14*10) q G)
      exact congrArg tail hUse

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
