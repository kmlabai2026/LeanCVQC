import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualCleanInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCompleteDensity

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape
  originalDecoderLiteralReadPath originalDecoderPadMatrix CCZGlobalPreparationLayout.originalDecoderFullSyndromePrepare

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := P.OriginalDecoderRetainedBasis node member
private abbrev External := P.OriginalDecoderExternalReference node member
private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)

private theorem originalDecoderSplitInputPads_roundtrip {v : ℕ}
    (p : DecoderPairKeys v) (o : OriginalDecoderOutsidePads v) :
    let E := originalDecoderSplitInputPads v
    let key := E.symm (p,o)
    E (key.1,key.2) = (p,o) := by
  intro E key
  exact E.apply_symm_apply (p,o)

/-- The clean post-syndrome full native decoder, including the literal
original inverse-CNOT answer and eleven Bell answers, is the exact
coherent accepted history sum. Only the actual consumed keys are
averaged, and the common input and output references remain in place. -/
theorem originalDecoderFullSyndromeCleanDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (η : P.External node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.Input node member) ℂ) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (q : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm q,o)
    let ξ (q : OriginalDecoderPauliTape v) (a : P.Input node member) :=
      let U := P.originalDecoderSyndromeFreshInput node member π (key q).2 η
      applyRegisterPads π (key q).1 (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase U)) a.1 a.2
    let W := P.originalDecoderFullSyndromePrepare node member
    let K := answerOperator step msg raw
    let G' := K*G*Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.External node member) (P.External node member) ℂ)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ q : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 q
        (amplitudeDensity (K *ᵥ (G *ᵥ ξ q)))) =
      ∑ q : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape q) φ
          (originalDecoderDirectOuter cap F π decoded q G' * T) := by
  intro m path key ξ W K G' T ψ φ
  let E := originalDecoderPadTape v
  let pad (q : OriginalDecoderPauliTape v) := originalDecoderPadMatrix π (E.symm q) T 0
  let χ (x : OriginalDecoderBasis v (P.Ref node member) 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hPrep (q : OriginalDecoderPauliTape v) : W *ᵥ ξ q = pad q *ᵥ χ := by
    have h := P.originalDecoderFullSyndromePrepare_cleanInput node member π (key q).1 (key q).2 η
    dsimp only at h
    have hkey := originalDecoderSplitInputPads_roundtrip (E.symm q) o
    change originalDecoderSplitInputPads v ((key q).1,(key q).2) = (E.symm q,o) at hkey
    rw [hkey] at h
    exact h
  have hBranch (q : OriginalDecoderPauliTape v) : K *ᵥ (G *ᵥ ξ q) = G' *ᵥ (pad q *ᵥ χ) := by
    have h := P.originalDecoderFullSyndromeResponse_factor node member step msg raw G (ξ q)
    dsimp only at h
    rw [h]
    change G' *ᵥ (W *ᵥ ξ q) = _
    rw [hPrep]
  simp only [hBranch]
  exact originalDecoderLiteralLayer_completeDensity π cap F decoded T G' φ

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
