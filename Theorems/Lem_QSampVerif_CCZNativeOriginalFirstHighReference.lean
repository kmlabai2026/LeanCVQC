import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveNodeReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadDecoderHigh

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Fresh (v : ℕ) := RegisterBasis v 11
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

private theorem decoderRightReference_eq {v : ℕ} {R B : Type*} [Fintype R]
    (I : Fintype (OriginalDecoderPadReference v R))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (V : Matrix R R ℂ)
    (h : letI := I; G *((1 : Matrix (Old v) _ ℂ) ⊗ₖ ((1 : Matrix (Fresh v) _ ℂ) ⊗ₖ V)) = G) :
    originalDecoderWithExternalReference G V = G := by
  let body (J : Fintype (OriginalDecoderPadReference v R)) : Prop :=
    letI := J
    G *((1 : Matrix (Old v) _ ℂ) ⊗ₖ ((1 : Matrix (Fresh v) _ ℂ) ⊗ₖ V)) = G
  let J : Fintype (OriginalDecoderPadReference v R) := instFintypeProd (Old v) (Fresh v × R)
  have hEnum : I = J := Subsingleton.elim _ _
  change body J
  exact Eq.mp (congrArg body hEnum) h

private theorem decoderInactiveResidual_reference {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B]
    (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (Q : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderActiveBasis v R
    (∑ i : Inactive v, refMass Ω (discardedResourceResidual (Q.submatrix id E.symm) i)) =
      originalDecoderReferenceMass ((liveReference (Inactive v) Ω).submatrix E E) Q := by
  intro E
  let A := Q.submatrix id E.symm
  let T := liveReference (Inactive v) Ω
  have h := discardedResourceResidual_reconstruct A Ω
  simp only [Complex.ofReal_natCast] at h
  have hTrace : (∑ i : Inactive v, refMass Ω (discardedResourceResidual A i)) = refMass T A := by
    simpa only [refMass,T,liveReference,← Complex.re_sum,← Matrix.trace_sum] using
      congrArg (fun M => M.trace.re) h
  exact hTrace.trans (refMass_reindex_columns Q T E.symm)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Load := P.OriginalNodeLoadedReference node member

/-- At one fixed original 154-round ciphertext history the first-high
Bell reference is exactly the sum of the adaptive budget's two actual
retired ciphertext bands, with the complete use reply fixed. -/
theorem originalNodeFirstHighBell_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v) (η : P.Passive node member → ℂ) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr raw G
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B*K)*Wᴴ)
    let L := P.originalDecoderLowerBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let ξ : P.Rest node member → ℂ := fun a => η (D a).2
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = raw ∧ b = raw then 1 else 0)
    let Ω := ((δ ⊗ₖ amplitudeDensity η).submatrix D D)
    let Ω₀ := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    let A := originalDecoderActiveBasis v (P.Ext node member)
    let V := P.originalDecoderActiveLowerBasis node member
    let H (i : Inactive v) := discardedResourceResidual (Q.submatrix id A.symm) i
    originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω₀)) Q =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        refMass (liveReference (RegisterBasis v 3) Ω) (discardedResourceResidual ((H i).submatrix id V.symm) l) := by
  intro S G' W B K Q L D ξ δ Ω Ω₀ A V H
  let M := liveReference (RegisterBasis v 3) Ω
  let Ω₁ := (liveReference (SyndromeRetiredBank v) Ω).submatrix L L
  let N := (liveReference (SyndromeRetiredBank v) M).submatrix V V
  have hQ := P.originalNodeCiphertextTail_fixedUseRecord node member split tr raw G π cap F decoded s d
  dsimp only at hQ
  have hProj : originalDecoderWithExternalReference Q
      (P.originalNodeDecoderFixedUseRecord node member split tr raw) = Q :=
    decoderRightReference_eq (P.originalDecoderRetainedBasis_fintype node member) Q _ hQ
  have hReference : originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω₀)) Q =
      originalDecoderReferenceMass (liveReference (Old v) (liveReference (Fresh v) Ω₁)) Q :=
    P.originalDecoderLowerRetained_fixedReference node member split tr raw η Q hProj
  have hLower (i : Inactive v) :
      (∑ l : SyndromeRetiredBank v, refMass M (discardedResourceResidual ((H i).submatrix id V.symm) l)) = refMass N (H i) :=
    P.originalDecoderLowerResidual_reference node member M (H i)
  have hN : N = liveReference (RegisterBasis v 3) Ω₁ :=
    P.originalDecoderActiveLowerBasis_uniformReference node member Ω
  have hRetained : (liveReference (Inactive v) N).submatrix A A =
      liveReference (Old v) (liveReference (Fresh v) Ω₁) := by
    rw [hN]
    exact originalDecoderActiveBasis_uniformReference v Ω₁
  rw [hReference]
  calc
    _ = ∑ i : Inactive v, refMass N (H i) :=
      ((decoderInactiveResidual_reference N Q).trans
        (congrArg (fun X => originalDecoderReferenceMass X Q) hRetained)).symm
    _ = _ := Finset.sum_congr rfl fun i _ => (hLower i).symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
