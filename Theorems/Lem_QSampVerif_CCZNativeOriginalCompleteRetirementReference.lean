import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveRetirementReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalActiveLowerAverage

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := L.OriginalDecoderRetainedBasis node member
private abbrev Ext := L.OriginalDecoderExternalReference node member
private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (L.syndromePlace node member)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

attribute [local irreducible] nativeOriginalSyndromePrepare originalDecoderFullSyndromePrepare
  originalDecoderJointReference nativePreparedPacketDirectHistoryOperator refMass extendMeasuredReference

private abbrev Rest := L.OriginalDecoderNoLowerReference node member

/-- Retiring the original lower labels consumes exactly the normalized
reference induced by the original lower-wire basis change. -/
theorem originalDecoderLowerResidual_reference {B : Type*} [Fintype B]
    (Ω : Matrix (RegisterBasis v 3 × L.Rest node member) _ ℂ)
    (G : Matrix B (RegisterBasis v 3 × L.Ext node member) ℂ) :
    let E := L.originalDecoderActiveLowerBasis node member
    (∑ l : SyndromeRetiredBank v, refMass Ω (discardedResourceResidual (G.submatrix id E.symm) l)) =
      refMass ((liveReference (SyndromeRetiredBank v) Ω).submatrix E E) G := by
  intro E
  let A := G.submatrix id E.symm
  let T := liveReference (SyndromeRetiredBank v) Ω
  have h := discardedResourceResidual_reconstruct A Ω
  simp only [Complex.ofReal_natCast] at h
  have hTrace : (∑ l : SyndromeRetiredBank v, refMass Ω (discardedResourceResidual A l)) =
      refMass T A := by
    simpa only [refMass,T,liveReference,← Complex.re_sum,← Matrix.trace_sum]
      using congrArg (fun X => (Matrix.trace X).re) h
  exact hTrace.trans (refMass_reindex_columns G T E.symm)

set_option linter.style.haveILetI false in
/-- The literal original thirteen-round tail pulls back the same
reference after retiring both actual ciphertext packet bands. -/
theorem originalNodeAdaptiveTailRetired_reference {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (RegisterBasis v 3 × L.Rest node member) (RegisterBasis v 3 × L.Rest node member) ℂ) :
    let V := L.originalDecoderActiveLowerBasis node member
    let Ω' := (liveReference (SyndromeRetiredBank v) Ω).submatrix V V
    let s := step 141
    let i := step 142
    let bell (j : ℕ) := step (143+j)
    let m : ℕ → ℕ := fun _ => BellWidth v
    letI := nativePacketPauliHistoryFintype m bell 11
    let S : Matrix (Syn v × L.Input node member) (Qubits ambient) ℂ := nativeOriginalSyndromePrepare (L.syndromePlace node member)
    let W : Matrix (OriginalDecoderBasis v (L.Ref node member) 0) (L.Input node member) ℂ :=
      L.originalDecoderFullSyndromePrepare node member
    let E := originalDecoderFinalBasis v (L.Ref node member)
    let D := originalDecoderActiveBasis v (L.Ext node member)
    let Λ := (liveReference (Inactive v) Ω').submatrix D D
    let J : Matrix (L.Input node member) (OriginalDecoderBasis v (L.Ref node member) 0) ℂ :=
      W.conjTranspose * originalDecoderJointReference Λ 0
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
    let endOp (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length)
        (hist : NativePacketPauliHistory m bell 11) :=
      nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist
    (∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, ∑ r : Qubits i.outW.length,
      ∑ hist : NativePacketPauliHistory m bell 11, ∑ a : Inactive v, ∑ l : SyndromeRetiredBank v,
        let A := discardedResourceResidual (((endOp raw q r hist).submatrix id E.symm).submatrix id D.symm) a
        refMass Ω (discardedResourceResidual (A.submatrix id V.symm) l)) =
      refMass T G := by
  intro V Ω' s i bell m S W E D Λ J Γ H T select prep syn inv K A endOp
  letI := nativePacketPauliHistoryFintype m bell 11
  let B (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length)
      (hist : NativePacketPauliHistory m bell 11) (a : Inactive v) :=
    discardedResourceResidual (((endOp raw q r hist).submatrix id E.symm).submatrix id D.symm) a
  have hLocal (raw : Qubits s.outW.length) (q : Syn v × Syn v) (r : Qubits i.outW.length)
      (hist : NativePacketPauliHistory m bell 11) (a : Inactive v) :
      (∑ l : SyndromeRetiredBank v, refMass Ω (discardedResourceResidual ((B raw q r hist a).submatrix id V.symm) l)) =
        refMass Ω' (B raw q r hist a) := L.originalDecoderLowerResidual_reference node member Ω (B raw q r hist a)
  calc
    _ = ∑ raw : Qubits s.outW.length, ∑ q : Syn v × Syn v, ∑ r : Qubits i.outW.length,
        ∑ hist : NativePacketPauliHistory m bell 11, ∑ a : Inactive v, refMass Ω' (B raw q r hist a) :=
      Finset.sum_congr rfl (fun raw _ => Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ =>
        Finset.sum_congr rfl (fun hist _ => Finset.sum_congr rfl (fun a _ => hLocal raw q r hist a)))))
    _ = _ := L.originalNodeAdaptiveTailInactive_reference node member cap step next initial G Ω'

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
