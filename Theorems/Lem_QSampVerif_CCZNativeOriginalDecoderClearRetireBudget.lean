import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryRetire

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The original clear receiver frame preserves the full norm, including
coherence with every unmeasured reference register. -/
theorem originalDecoderReceiverFrame_mul_adjoint {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (b : Fin 11 → BellLabel) :
    let T := originalDecoderReceiverFrame (v := v) (R := R) b
    T * Tᴴ = 1 := by
  intro T
  let A := originalDecoderRetainedReportEquiv v R
  let key : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩)
  let U := packetBankPadMatrix (Equiv.refl _) (originalDecoderRetainedKeyEquiv v key)
  have hT : T = (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A :=
    originalDecoderRetainedPad_packetBank (Equiv.refl _) key 1
  have hU : U * Uᴴ = 1 := packetBankPadMatrix_mul_conjTranspose _ _
  rw [hT,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hU,Matrix.mul_one,Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

private theorem decoderAmplitudeDensity_trace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = ∑ x, ‖ψ x‖ ^ 2 := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The inverse Bell frame and retirement add no clear weight. This
identity holds for the whole carried joint amplitude. -/
theorem originalDecoderRetiredClearColumn_norm {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (decoded : Fin 11 → BellLabel) (ψ : OriginalDecoderPadReference v R → ℂ) :
    (∑ r : InactiveReports v, ∑ x, ‖originalDecoderRetiredClearColumn decoded ψ r x‖ ^ 2) =
      ∑ z, ‖ψ z‖ ^ 2 := by
  let T := originalDecoderReceiverFrame (v := v) (R := R) decoded
  let E := originalDecoderActiveBasis v R
  let f (z : OriginalDecoderPadReference v R) := ‖(Tᴴ *ᵥ ψ) z‖ ^ 2
  change (∑ r : InactiveReports v, ∑ x : RegisterBasis v 3 × R, f (E.symm (r,x))) = _
  have hReindex : (∑ r : InactiveReports v, ∑ x : RegisterBasis v 3 × R, f (E.symm (r,x))) = ∑ z, f z :=
    (Fintype.sum_prod_type (fun x => f (E.symm x))).symm.trans (E.symm.sum_comp f)
  rw [hReindex]
  change (∑ z, ‖(Tᴴ *ᵥ ψ) z‖ ^ 2) = _
  rw [← decoderAmplitudeDensity_trace,← decoderAmplitudeDensity_trace ψ,syndromeDecoderDensity_mulVec,
    Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm (Tᴴ * amplitudeDensity ψ) T,
    ← Matrix.mul_assoc,originalDecoderReceiverFrame_mul_adjoint,Matrix.one_mul]

/-- At each fixed original decoder Pauli history the accepted clear
rows and all retired clear labels together spend at most the incoming
coherent plaintext weight. -/
theorem originalDecoderLiteralClearRetired_norm_le {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let row (y : Y) := originalDecoderLiteralClearRow π cap F decoded q φ y
    (∑ y : Y, ∑ r : InactiveReports v, ∑ x, ‖originalDecoderRetiredClearColumn decoded (row y) r x‖ ^ 2) ≤
      ∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R, ‖φ x.1 x.2‖ ^ 2 := by
  intro m path w test Y row
  simp only [originalDecoderRetiredClearColumn_norm]
  let ξ (x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R) := φ x.1 x.2
  let W := originalDecoderLiteralClearDensity π cap F decoded q φ (1 : Matrix (OriginalDecoderPadReference v R) _ ℂ)
  have hBound := originalDecoderLiteralClearDensity_le_marginal π cap F decoded q φ
  change W ≤ traceExtracted (amplitudeDensity ξ) at hBound
  have hTrace : W.trace.re ≤ (amplitudeDensity ξ).trace.re := by
    have hPos := (Matrix.le_iff.mp hBound).trace_nonneg
    rw [Matrix.trace_sub,traceExtracted_trace] at hPos
    exact sub_nonneg.mp (by simpa only [Complex.sub_re] using (Complex.nonneg_iff.mp hPos).1)
  have hw : W = ∑ y : Y, amplitudeDensity (row y) := by
    have h := originalDecoderLiteralClearDensity_rows π cap F decoded q φ (1 : Matrix (OriginalDecoderPadReference v R) _ ℂ)
    simpa only [Matrix.one_mulVec] using h
  rw [hw,Matrix.trace_sum,Complex.re_sum] at hTrace
  simpa only [decoderAmplitudeDensity_trace] using hTrace

/-- The actual accepted decoder rows and clear retirements yield a
joint Kraus family on the original parent triple and the other bad
registers. The latter keep their existing coherent operators. -/
theorem originalDecoderLiteralClearRetired_jointKraus {v ambient : ℕ} {R J S V : Type*}
    [Fintype R] [DecidableEq R] [Fintype J] [Fintype S] [Fintype V] [DecidableEq S]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → Word v × Word v)
    (φ : J → (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (parent : RegisterBasis v 3 × R → ℂ) (hParent : ∑ x, ‖parent x‖ ^ 2 = 1)
    (C : J → Matrix V S ℂ)
    (hInput : (∑ j, (∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R, ‖φ j x.1 x.2‖ ^ 2) •
      ((C j)ᴴ * C j)) ≤ 1) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let row (j : J) (y : Y) := originalDecoderLiteralClearRow π cap F decoded q (φ j) y
    let branch (j : J) (u : Y × InactiveReports v) := originalDecoderRetiredClearColumn decoded (row j u.1) u.2
    let M (j : J) (u : Y × InactiveReports v) := retainRankOne parent (branch j u)
    (∀ j u, M j u *ᵥ parent = branch j u) ∧
      (∑ j, ∑ u : Y × InactiveReports v, (((M j u)ᴴ * M j u) ⊗ₖ ((C j)ᴴ * C j))) ≤ 1 := by
  intro m path w test Y row branch M
  refine ⟨fun j u => retainRankOne_apply parent (branch j u) hParent,?_⟩
  apply retainRankOne_joint_budget parent hParent
  refine (Finset.sum_le_sum fun j _ => ?_).trans hInput
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  apply (Matrix.PosSemidef.smul (Matrix.posSemidef_conjTranspose_mul_self (C j)))
  apply sub_nonneg.mpr
  let g (u : Y × InactiveReports v) := ∑ x, ‖branch j u x‖ ^ 2
  have hReindex := Fintype.sum_prod_type g
  change (∑ u : Y × InactiveReports v, g u) ≤ _
  rw [hReindex]
  exact originalDecoderLiteralClearRetired_norm_le π cap F decoded q (φ j)

end QSampVerif.TriorthogonalCCZ
