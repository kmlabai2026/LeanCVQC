import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderFrameRetire
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderClearBudget

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The exact final original Bell row for a retained arbitrary clear
amplitude and that row's chronological original Pauli history. -/
noncomputable def originalDecoderLiteralClearRow {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → Word v × Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    FutureUseOutcomes m w test 0 11 → OriginalDecoderPadReference v R → ℂ := by
  intro m path w test y
  exact measureRawPairs v 11 φ
    (fun j => originalDecoderClearBell π (nativePacketAbsoluteOutcomes w test 11 y j+(q j).1))

/-- The original guarded eleven-Bell density is the sum over its
actual distinct accepted clear row amplitudes. -/
theorem originalDecoderLiteralClearDensity_rows {v ambient : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    originalDecoderLiteralClearDensity π cap F decoded q φ G =
      ∑ y : FutureUseOutcomes m w test 0 11, amplitudeDensity (G *ᵥ originalDecoderLiteralClearRow π cap F decoded q φ y) := by
  intro m path w test
  unfold originalDecoderLiteralClearDensity
  apply Finset.sum_congr rfl
  intro y _
  let ξ (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) :=
    φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  refine congrArg (fun t => amplitudeDensity (G *ᵥ t)) ?_
  funext r
  exact originalDecoderLoadedSuffixPlain_eq_measureRawPairs π w test q y ξ
    ((originalDecoderFinalBasis v (OriginalDecoderPadReference v R)).symm r)

attribute [local irreducible] originalDecoderActiveBasis originalDecoderRetainedPad originalDecoderFinalActivePadTape
  originalDecoderLiteralClearDensity originalDecoderReceiverFrame originalDecoderLiteralClearRow

/-- After any original fixed Bell history and arbitrary coherent input,
average exactly the original retired key fiber at fixed live keys. The
external ciphertext index is the retired native report, while the
internal clear index retains each distinct accepted read row. -/
theorem originalDecoderLiteralClearDensity_inactiveAverage {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let U (r : InactiveKeys v) := originalDecoderRetainedPad π ((originalDecoderFinalActivePadTape π decoded).symm (r,k))
      (1 : Matrix R R ℂ)
    let A := originalDecoderActiveBasis v R
    let T := originalDecoderReceiverFrame (R := R) decoded
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let ρ (y : FutureUseOutcomes m w test 0 11) :=
      amplitudeDensity (Tᴴ *ᵥ originalDecoderLiteralClearRow π cap F decoded q φ y)
    let σ (y : FutureUseOutcomes m w test 0 11) := P * traceExtracted ((ρ y).submatrix A.symm A.symm) * Pᴴ
    let H (a : InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) a
    (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ r : InactiveKeys v,
      originalDecoderLiteralClearDensity π cap F decoded q φ (G*U r) =
        ∑ y : FutureUseOutcomes m w test 0 11, ∑ a : InactiveReports v, H a * σ y * (H a)ᴴ := by
  intro m path w test U A T P ρ σ H
  let Y := FutureUseOutcomes m w test 0 11
  let X (r : InactiveKeys v) (y : Y) :=
    amplitudeDensity ((G*U r) *ᵥ originalDecoderLiteralClearRow π cap F decoded q φ y)
  have hRows (r : InactiveKeys v) : originalDecoderLiteralClearDensity π cap F decoded q φ (G*U r) =
      ∑ y : Y, X r y := originalDecoderLiteralClearDensity_rows π cap F decoded q φ (G*U r)
  simp only [hRows]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact originalDecoderArbitraryColumn_inactiveAverage π decoded k
    (originalDecoderLiteralClearRow π cap F decoded q φ y) G

/-- The exact coherent amplitude on the original live magic triple
for one clear retired basis component and one accepted decoder row. -/
noncomputable def originalDecoderRetiredClearColumn {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (decoded : Fin 11 → BellLabel) (ψ : OriginalDecoderPadReference v R → ℂ)
    (r : InactiveReports v) (x : RegisterBasis v 3 × R) : ℂ :=
  ((originalDecoderReceiverFrame (R := R) decoded)ᴴ *ᵥ ψ) ((originalDecoderActiveBasis v R).symm (r,x))

/-- The inner retirement index is the clear retired word. Summing it
keeps all ket-bra coordinates of the original live triple and reference. -/
theorem originalDecoderRetiredClearColumn_marginal {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : OriginalDecoderPadReference v R → ℂ) :
    let A := originalDecoderActiveBasis v R
    let T := originalDecoderReceiverFrame (R := R) decoded
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let ρ := amplitudeDensity (Tᴴ *ᵥ ψ)
    P * traceExtracted (ρ.submatrix A.symm A.symm) * Pᴴ =
      ∑ r : InactiveReports v, amplitudeDensity (P *ᵥ originalDecoderRetiredClearColumn decoded ψ r) := by
  intro A T P ρ
  have hTrace : traceExtracted (ρ.submatrix A.symm A.symm) =
      ∑ r : InactiveReports v, amplitudeDensity (originalDecoderRetiredClearColumn decoded ψ r) := by
    ext x y
    simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
      amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,ρ,originalDecoderRetiredClearColumn]
    rfl
  rw [hTrace,Matrix.mul_sum,Matrix.sum_mul]
  simp only [syndromeDecoderDensity_mulVec]

end QSampVerif.TriorthogonalCCZ
