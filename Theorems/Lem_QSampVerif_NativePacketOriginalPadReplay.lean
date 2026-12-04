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

theorem nativePacketInputPad_tensor {m : ℕ} {R : Type*} [Fintype R]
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
theorem NativePacketReadPath.physicalSuffix_directOriginalPads {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
        (amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)))) =
    nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ := by
  let Q := backwardLoadedPads m C W U terminal
  have hId (p : FutureUseMasks m k h) :
      amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)) = amplitudeDensity (G *ᵥ (Q k h p *ᵥ ψ)) := by
    obtain ⟨phase,he⟩ := backwardLoadedPads_identify m W U (P p) terminal k h p hW (hLocal p)
    rw [he,Matrix.smul_mulVec,Matrix.mulVec_smul,amplitudeDensity_sign]
  simp only [hId]
  refine nativePacketPhysicalSuffix_eq_directTwirled m R.step R.msg R.raw R.select R.accept U
    (fun j => (W j)ᴴ) Q (fun _ _ _ _ => 0) ?_ k h G ψ
  intro i j p rest φ
  simp only [PauliBinary.sign_zero,one_smul]
  change (((W i)ᴴ * (wordPadMatrix p ⊗ₖ Q (i+1) j rest)) * U i) *ᵥ φ =
    (W i)ᴴ *ᵥ (nativePacketInputPad p *ᵥ
      (((1 : Matrix (Wd m i) (Wd m i) ℂ) ⊗ₖ Q (i+1) j rest) *ᵥ (U i *ᵥ φ)))
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc (nativePacketInputPad p),nativePacketInputPad_tensor,Matrix.mul_assoc]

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
  simpa only [nativePacketTwirledSuffix_eq_direct] using R.physicalSuffix_directOriginalPads W U terminal k h P hW hLocal G ψ

private theorem nativePacket_originalTrace {n : ℕ} (ξ : QState n) :
    (amplitudeDensity ξ).trace.re = bornWeight ξ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The actual Born weight on the complete native raw transcript is the
trace of the exact Pauli expansion. The original arbitrary prover replies
are replayed with their full widths and the original messages. -/
theorem NativePacketReadPath.bornReplay_directOriginalPads {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℝ)⁻¹ *
      (∑ p : FutureUseMasks m k h, if R.passes k h p then
        bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
    (nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ).trace.re := by
  have hh := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re)
    (R.physicalSuffix_directOriginalPads W U terminal k h P hW hLocal G ψ)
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
  simpa only [nativePacketTwirledSuffix_eq_direct] using R.bornReplay_directOriginalPads W U terminal k h P hW hLocal G ψ

/-- The uniform original key average can be taken before any coordinate
change. An exact tape equivalence and original physical transports suffice
to evaluate it on the complete native raw path. -/
theorem NativePacketReadPath.bornReplay_directEquivOriginalPads {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {O S : Type*} [Fintype O] [Fintype S] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (Wd m k × C (k+1)) (C k) ℂ)
    (k h : ℕ) (E : O ≃ FutureUseMasks m k h × S)
    (P : O → ∀ j, Matrix (C j) (C j) ℂ) (terminal : S → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : O, loadedPadTransportAlong m C W U (P p) (terminal (E p).2) k h (E p).1)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card O : ℝ)⁻¹ * (∑ p : O, if R.passes k h (E p).1 then
      bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
        (nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
          (terminal s) k h G ψ).trace.re := by
  let f (q : FutureUseMasks m k h × S) : ℝ := if R.passes k h q.1 then
    bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P (E.symm q) k *ᵥ ψ))) else 0
  have hTerm (s : S) : (Fintype.card (FutureUseMasks m k h) : ℝ)⁻¹ * ∑ q, f (q,s) =
      (nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
        (terminal s) k h G ψ).trace.re := by
    exact R.bornReplay_directOriginalPads W U (terminal s) k h (fun q => P (E.symm (q,s))) hW
      (fun q => by simpa only [Equiv.apply_symm_apply] using hLocal (E.symm (q,s))) G ψ
  have hReindex : (∑ p : O, if R.passes k h (E p).1 then
      bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
      ∑ q : FutureUseMasks m k h × S, f q := by
    simpa only [f,Equiv.symm_apply_apply] using (E.sum_comp f)
  rw [hReindex,Fintype.card_congr E,Fintype.sum_prod_type,Finset.sum_comm,Fintype.card_prod,Nat.cast_mul,
    mul_inv_rev,mul_assoc,Finset.mul_sum]
  exact congrArg ((Fintype.card S : ℝ)⁻¹ * ·) (Finset.sum_congr rfl (fun s _ => hTerm s))

theorem NativePacketReadPath.bornReplay_equivOriginalPads {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {O S : Type*} [Fintype O] [Fintype S] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, Wd m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (Wd m k × C (k+1)) (C k) ℂ)
    (k h : ℕ) (E : O ≃ FutureUseMasks m k h × S)
    (P : O → ∀ j, Matrix (C j) (C j) ℂ) (terminal : S → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : O, loadedPadTransportAlong m C W U (P p) (terminal (E p).2) k h (E p).1)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card O : ℝ)⁻¹ * (∑ p : O, if R.passes k h (E p).1 then
      bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
        (nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun j => (W j)ᴴ)
          (terminal s) k h G ψ).trace.re := by
  simpa only [nativePacketTwirledSuffix_eq_direct] using R.bornReplay_directEquivOriginalPads W U k h E P terminal hW hLocal G ψ

end QSampVerif.NativeFixedTranscript
