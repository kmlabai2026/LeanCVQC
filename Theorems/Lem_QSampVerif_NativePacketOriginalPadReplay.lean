import Theorems.Lem_QSampVerif_NativePacketAcceptedActual
import Theorems.Lem_QSampVerif_CCZLoadedPadTape

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Matrix Kronecker Classical

private abbrev Wd (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Pk (m : ℕ → ℕ) (k : ℕ) := Wd m k × Wd m k

private theorem nativePacketInputPad_tensor {m : ℕ} {R : Type*} [Fintype R]
    (p : NativeMeasuredWord m × NativeMeasuredWord m) (S : Matrix R R ℂ) :
    nativePacketInputPad p * ((1 : Matrix (NativeMeasuredWord m) (NativeMeasuredWord m) ℂ) ⊗ₖ S) =
      wordPadMatrix p ⊗ₖ S := by
  have h : nativePacketInputPad p = wordPadMatrix p ⊗ₖ (1 : Matrix R R ℂ) := by
    ext x y
    rcases x with ⟨x,r⟩
    rcases y with ⟨y,s⟩
    simp only [nativePacketInputPad,Matrix.of_apply,Matrix.kroneckerMap_apply,wordPadMatrix_entry,Matrix.one_apply]
    by_cases hy : y = x+p.1 <;> by_cases hs : r = s <;> simp [Prod.ext_iff,hy,hs,eq_comm]
  rw [h,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

/-- The actual arbitrary-prover raw suffix, averaged over the original
reindexed pad tape, is a sum of chronological Pauli diagonals. The input
pad need only be identified through its genuine local physical transports
and its actual surviving keys at the last cut. -/
theorem NativePacketReadPath.physicalSuffix_originalPads {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Wd m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
        (amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)))) =
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ := by
  let Q := backwardLoadedPads m C W U terminal
  have hId (p : FutureUseMasks m k h) :
      amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)) = amplitudeDensity (G *ᵥ (Q k h p *ᵥ ψ)) := by
    obtain ⟨phase,he⟩ := backwardLoadedPads_identify m W U (P p) terminal k h p hW (hLocal p)
    rw [he,Matrix.smul_mulVec,Matrix.mulVec_smul,amplitudeDensity_sign]
  simp only [hId]
  refine nativePacketPhysicalSuffix_eq_twirled m R.step R.msg R.raw R.select physical R.accept U
    (fun j => (W j)ᴴ) Q (fun _ _ _ _ => 0) ?_ k h G ψ
  intro i j p rest φ
  simp only [PauliBinary.sign_zero,one_smul]
  change (((W i)ᴴ * (wordPadMatrix p ⊗ₖ Q (i+1) j rest)) * U i) *ᵥ φ =
    (W i)ᴴ *ᵥ (nativePacketInputPad p *ᵥ
      (((1 : Matrix (Wd m i) (Wd m i) ℂ) ⊗ₖ Q (i+1) j rest) *ᵥ (U i *ᵥ φ)))
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc (nativePacketInputPad p),nativePacketInputPad_tensor,Matrix.mul_assoc]

private theorem nativePacket_originalTrace {n : ℕ} (ξ : QState n) :
    (amplitudeDensity ξ).trace.re = bornWeight ξ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The actual Born weight on the complete native raw transcript is the
trace of the exact Pauli expansion. The original arbitrary prover replies
are replayed with their full widths and the original messages. -/
theorem NativePacketReadPath.bornReplay_originalPads {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Wd m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℝ)⁻¹ *
      (∑ p : FutureUseMasks m k h, if R.passes k h p then
        bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
    (nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ).trace.re := by
  have hh := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re)
    (R.physicalSuffix_originalPads physical W U terminal k h P hW hLocal G ψ)
  have hTerm (p : FutureUseMasks m k h) :
      (nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
        (amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)))).trace.re =
      if R.passes k h p then bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0 := by
    change (nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
      (Matrix.vecMulVec (G *ᵥ (P p k *ᵥ ψ)) (star (G *ᵥ (P p k *ᵥ ψ))))).trace.re = _
    rw [R.physicalSuffix_eq_replay]
    split
    · exact nativePacket_originalTrace _
    · simp only [Matrix.trace_zero,Complex.zero_re]
  simpa only [Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,hTerm] using hh

end QSampVerif.NativeFixedTranscript
