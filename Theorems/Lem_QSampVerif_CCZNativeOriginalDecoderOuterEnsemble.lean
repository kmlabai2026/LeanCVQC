import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActivePads
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderTerminalPlacement
import Theorems.Lem_QSampVerif_NativeMBQCDiscardedResource

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

private theorem liveReference_conjugate {A R : Type*}
    [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (W : Matrix R R ℂ) (ρ : Matrix R R ℂ) :
    (1 ⊗ₖ W : Matrix (A × R) (A × R) ℂ) * liveReference A ρ * (1 ⊗ₖ W)ᴴ =
      liveReference A (W * ρ * Wᴴ) := by
  unfold liveReference
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem outerConjugation_reindex {A R O : Type*} [Fintype A] [Fintype R]
    (E : A ≃ R) (G : Matrix O A ℂ) (Y : Matrix R R ℂ) :
    G * Y.submatrix E E * Gᴴ = (G.submatrix id E.symm) * Y * (G.submatrix id E.symm)ᴴ := by
  let K := G.submatrix id E.symm
  let e := Equiv.refl O
  have hK : G = K.submatrix e E := by
    ext i j
    change G i j = G i (E.symm (E j))
    rw [Equiv.symm_apply_apply]
  have hAdj : Gᴴ = Kᴴ.submatrix E e :=
    (congrArg Matrix.conjTranspose hK).trans (Matrix.conjTranspose_submatrix _ _ _)
  calc
    _ = K.submatrix e E * Y.submatrix E E * Kᴴ.submatrix E e :=
      congrArg₂ (fun S T => S * Y.submatrix E E * T) hK hAdj
    _ = _ := by
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      exact Matrix.submatrix_id_id _

/-- Removing only the original inactive keys in the original terminal
decoder gives a physical outer ensemble indexed by the discarded
ciphertext words and preserves the joint live and external marginal. -/
theorem originalDecoderInactivePads_outerEnsemble {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3)
    (ρ : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderActiveBasis v R
    let M := OriginalDecoderInactiveSlot → Pad (Positions v)
    let U (r : M) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,k)) (1 : Matrix R R ℂ)
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let σ := P * traceExtracted (ρ.submatrix E.symm E.symm) * Pᴴ
    let H (a : Inactive v) := discardedResourceResidual (G.submatrix id E.symm) a
    (Fintype.card M : ℂ)⁻¹ • (∑ r : M, G * (U r * ρ * (U r)ᴴ) * Gᴴ) =
      ∑ a : Inactive v, H a * σ * (H a)ᴴ := by
  intro E M U P σ H
  let K := G.submatrix id E.symm
  let B := Inactive v
  let X r := U r * ρ * (U r)ᴴ
  have hAvg : (Fintype.card M : ℂ)⁻¹ • (∑ r : M, X r) = (liveReference B σ).submatrix E E := by
    refine (originalDecoderInactivePads_average π k ρ).trans ?_
    exact congrArg (fun T => T.submatrix E E)
      (liveReference_conjugate (A := B) P (traceExtracted (ρ.submatrix E.symm E.symm)))
  change (Fintype.card M : ℂ)⁻¹ • (∑ r : M, G * X r * Gᴴ) = _
  calc
    _ = G * ((Fintype.card M : ℂ)⁻¹ • (∑ r : M, X r)) * Gᴴ := by
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    _ = K * liveReference B σ * Kᴴ := by rw [hAvg,outerConjugation_reindex]
    _ = _ := by
      have h := discardedResourceResidual_reconstruct K σ
      simp only [Complex.ofReal_natCast] at h
      exact h.symm

/-- Moving the discarded decoder slots to the ciphertext index spends
exactly the original inactive-uniform and live-joint reference mass. -/
theorem originalDecoderInactiveOuter_reference {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ) :
    let E := originalDecoderActiveBasis v R
    let B := Inactive v
    let H (a : B) := discardedResourceResidual (G.submatrix id E.symm) a
    (∑ a : B, refMass Ω (H a)) = refMass ((liveReference B Ω).submatrix E E) G := by
  intro E B H
  have hOut : (∑ a : B, H a * Ω * (H a)ᴴ) = G * (liveReference B Ω).submatrix E E * Gᴴ := by
    rw [outerConjugation_reindex]
    have h := discardedResourceResidual_reconstruct (G.submatrix id E.symm) Ω
    simp only [Complex.ofReal_natCast] at h
    exact h
  simpa only [refMass,← Complex.re_sum,← Matrix.trace_sum] using congrArg (fun X => X.trace.re) hOut

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The live side of the retired-key ensemble is exactly the public
physical magic triple used by the next original node. -/
theorem originalDecoderActiveBasis_retainedPhysical (z : Qubits ambient) :
    let S := L.syndromePlace node member
    let a (i : Fin 42) := L.decoderPacketReport z (node.decoderWorkingPackets member 0 i)
    let x := L.originalDecoderFullInputBasis node member (a,(ambientPacketBasis S z).2)
    (originalDecoderActiveBasis v _ x.2).2.1 =
      fun j => L.decoderPacketReport z (node.retainedPacket member j) := by
  intro S a x
  exact (originalDecoderActiveBasis_report x.2).trans
    (funext (L.originalDecoderWorkingOutput_retained node member z))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
