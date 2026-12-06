import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReference

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePrepare originalDecoderFullSyndromePrepare
  originalDecoderJointReference nativePreparedPacketDirectHistoryOperator refMass extendMeasuredReference

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := L.OriginalDecoderRetainedBasis node member
private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (L.syndromePlace node member)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)

set_option linter.style.haveILetI false in
/-- The original post-use node, with the actual adaptive messages and
all full syndrome, inverse-CNOT and Bell replies, conserves the joint
ciphertext reference across all three local stages in chronology. -/
theorem originalNodeAdaptiveTail_reference {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (L.Ref node member) (L.Ref node member) ℂ) :
    let s := step 141
    let i := step 142
    let bell (j : ℕ) := step (143+j)
    let m : ℕ → ℕ := fun _ => BellWidth v
    letI := nativePacketPauliHistoryFintype m bell 11
    let S : Matrix (Syn v × L.Input node member) (Qubits ambient) ℂ := nativeOriginalSyndromePrepare (L.syndromePlace node member)
    let W : Matrix (OriginalDecoderBasis v (L.Ref node member) 0) (L.Input node member) ℂ :=
      L.originalDecoderFullSyndromePrepare node member
    let J : Matrix (L.Input node member) (OriginalDecoderBasis v (L.Ref node member) 0) ℂ :=
      W.conjTranspose * originalDecoderJointReference Ω 0
    let Γ : Matrix (L.Input node member) (L.Input node member) ℂ := J * W
    let H : Matrix (Qubits ambient) (Syn v × L.Input node member) ℂ :=
      S.conjTranspose * extendMeasuredReference (36*(3*7^v)) Γ
    let T : Matrix (Qubits ambient) (Qubits ambient) ℂ := H * S
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (bell j).outW.length => originalDecoderBellSelector v cap raw
    let prep (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v (L.Ref node member) (Equiv.refl _) j
    let syn (raw : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn raw)]
    let inv (raw : Qubits s.outW.length) (r : Qubits i.outW.length) := syn raw ++ [(next (syn raw),List.ofFn r)]
    let K (raw : Qubits s.outW.length) (q : Syn v × Syn v) :=
      nativePacketResponsePauli s (nativeOriginalSyndromeSelector v cap) (next initial) (G*Sᴴ) raw q
    let A (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length) :=
      answerOperator i (next (syn raw)) r * K raw q * Wᴴ
    (∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, ∑ r : Qubits i.outW.length,
      ∑ hist : NativePacketPauliHistory m bell 11,
        refMass (originalDecoderJointReference Ω 11)
          (nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist)) =
      refMass T G := by
  intro s i bell m S W J Γ H T select prep syn inv K A
  letI := nativePacketPauliHistoryFintype m bell 11
  have hBell (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length) :
      (∑ hist : NativePacketPauliHistory m bell 11,
        refMass (originalDecoderJointReference Ω 11)
          (nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist)) =
        refMass (originalDecoderJointReference Ω 0) (A raw q r) := by
    have h := originalDecoderDirectHistory_joint_reference (Ref := L.Ref node member) Ω cap bell next (inv raw r) (A raw q r)
    dsimp only at h
    exact h
  have hInv (raw : Qubits s.outW.length) (q : Syn v × Syn v) :
      (∑ r : Qubits i.outW.length, refMass (originalDecoderJointReference Ω 0) (A raw q r)) = refMass Γ (K raw q) :=
    originalInverseDecoderResponse_reference L node member i (next (syn raw)) (K raw q) (originalDecoderJointReference Ω 0)
  have hSyn : (∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, refMass Γ (K raw q)) = refMass T G :=
    originalSyndromeResponse_reference (L.syndromePlace node member) cap s (next initial) G Γ
  calc
    _ = ∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, ∑ r : Qubits i.outW.length,
        refMass (originalDecoderJointReference Ω 0) (A raw q r) :=
      Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => hBell raw q r
    _ = ∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, refMass Γ (K raw q) :=
      Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => hInv raw q
    _ = _ := hSyn

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
