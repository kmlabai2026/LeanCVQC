import Theorems.Lem_QSampVerif_NativeMBQCMeasuredPauli

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The output of the carried operator after selecting the original raw
word. All prover data coordinates are kept in the conditional matrix. -/
def nativeMBQCPauliRawBranch {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (W × C) ℂ) (q : W × W) (a : Qubits s.outW.length) : Matrix (Qubits n) C ℂ :=
  let M := nativeMBQCMeasuredRound s cap msg physical * (K.submatrix physical id)
  (measuredPauliCoeff M q).submatrix (fun x => (x,a)) id

private theorem refMass_sum_rawRows {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (Ω : Matrix A A ℂ) (K : Matrix (B × R) A ℂ) :
    ∑ r, refMass Ω (K.submatrix (fun x : B => (x,r)) id) = refMass Ω K := by
  have h (r : R) : (K.submatrix (fun x : B => (x,r)) id) * Ω * (K.submatrix (fun x : B => (x,r)) id)ᴴ =
      (K * Ω * Kᴴ).submatrix (fun x : B => (x,r)) (fun x : B => (x,r)) := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  simp only [refMass,h,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

private def extendMeasuredReference {C : Type*} (Ω : Matrix C C ℂ) : Matrix (W × C) (W × C) ℂ :=
  (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω

theorem refMass_reindex_columns {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (K : Matrix B A ℂ) (Ω : Matrix C C ℂ) (e : C ≃ A) :
    refMass Ω (K.submatrix id e) = refMass (Ω.submatrix e.symm e.symm) K := by
  unfold refMass
  rw [Matrix.conjTranspose_submatrix]
  have h : K.submatrix id e * Ω = (K * Ω.submatrix e.symm e.symm).submatrix id e := by
    rw [← Matrix.submatrix_mul_equiv K _ id e e]
    congr 1
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [h,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

private theorem refMass_reindex_rows {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (K : Matrix B A ℂ) (Ω : Matrix A A ℂ) (e : C ≃ B) : refMass Ω (K.submatrix e id) = refMass Ω K := by
  unfold refMass
  have h : K.submatrix e id * Ω * (K.submatrix e id)ᴴ = (K * Ω * Kᴴ).submatrix e e := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  rw [h]
  congr 1
  exact e.sum_comp (fun p => (K * Ω * Kᴴ) p p)

/-- The actual raw refinement of a measured-Pauli step and its new Pauli
label form an exactly normalized family on the previous reference.
The physical prover chart and plaintext chart are allowed to differ. -/
theorem nativeMBQCPauliRawBranch_reference {n : ℕ} {A C D : Type*} [Fintype A] [Fintype C] [Fintype D]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n) (plain : W × C ≃ D)
    (K : Matrix (Qubits n) D ℂ) (Ω : Matrix C C ℂ) :
    (∑ q : W × W, ∑ a : Qubits s.outW.length, refMass Ω
        (nativeMBQCPauliRawBranch s cap msg physical (K.submatrix id plain) q a)) =
      refMass ((extendMeasuredReference Ω).submatrix plain.symm plain.symm) K := by
  let K₁ := K.submatrix id plain
  simp only [nativeMBQCPauliRawBranch,refMass_sum_rawRows]
  rw [nativeMBQCMeasuredRound_precomposed_reference]
  change refMass (extendMeasuredReference Ω) (K₁.submatrix physical id) = _
  rw [refMass_reindex_rows,refMass_reindex_columns]

/-- Each round refines previous records by the common measured Pauli and
its actual raw report. The adaptive public instructions see only the
latter, together with the preceding native transcript. -/
abbrev NativeMBQCPauliHistory {n : ℕ} (step : ℕ → RoundStep n) : ℕ → Type
  | 0 => Unit
  | k+1 => NativeMBQCPauliHistory step k × ((W × W) × Qubits (step k).outW.length)

noncomputable instance nativeMBQCPauliHistoryFintype {n : ℕ} (step : ℕ → RoundStep n) :
    (k : ℕ) → Fintype (NativeMBQCPauliHistory step k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd (NativeMBQCPauliHistory step k) ((W × W) × Qubits (step k).outW.length)
      (nativeMBQCPauliHistoryFintype step k) inferInstance

def nativeMBQCPauliTranscript {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (history : Transcript) :
    (k : ℕ) → NativeMBQCPauliHistory step k → Transcript
  | 0, _ => history
  | k+1, (h,_,a) =>
    let prior := nativeMBQCPauliTranscript step next history k h
    prior ++ [(next prior,List.ofFn a)]

/-- The carried ciphertext operator for each complete measured Pauli
history, with the actual raw-prefix-dependent response at every step.
The plaintext coordinate type drops one consumed qubit per round. -/
def nativeMBQCPauliHistoryOperator {n : ℕ} {A : Type*} [Fintype A] {limit : ℕ}
    (step : ℕ → RoundStep n) (cap : ℕ) (next : Transcript → Str) (history : Transcript)
    (physical : (k : ℕ) → W × A ≃ Qubits n)
    (D : ℕ → Type*) [∀ i,Fintype (D i)] (plain : ∀ k, k < limit → W × D (k+1) ≃ D k)
    (initial : Matrix (Qubits n) (D 0) ℂ) :
    (k : ℕ) → k ≤ limit → NativeMBQCPauliHistory step k → Matrix (Qubits n) (D k) ℂ
  | 0, _, _ => initial
  | k+1, hk, (h,q,a) =>
    let K := nativeMBQCPauliHistoryOperator step cap next history physical D plain initial k (by omega) h
    nativeMBQCPauliRawBranch (step k) cap (next (nativeMBQCPauliTranscript step next history k h)) (physical k)
      (K.submatrix id (plain k (by omega))) q a

/-- Along an arbitrarily adaptive native measured-round schedule, summing
all original raw records and all common Pauli refinements preserves the
initial ciphertext reference mass of the reindexed source operator. -/
theorem nativeMBQCPauliHistory_reference {n : ℕ} {A : Type*} [Fintype A] {limit : ℕ}
    (step : ℕ → RoundStep n) (cap : ℕ) (next : Transcript → Str) (history : Transcript)
    (physical : (k : ℕ) → W × A ≃ Qubits n)
    (D : ℕ → Type*) [∀ i,Fintype (D i)] (plain : ∀ k, k < limit → W × D (k+1) ≃ D k)
    (initial : Matrix (Qubits n) (D 0) ℂ) (Ω : (k : ℕ) → Matrix (D k) (D k) ℂ)
    (hΩ : ∀ k hk, Ω k = (extendMeasuredReference (Ω (k+1))).submatrix (plain k hk).symm (plain k hk).symm)
    (k : ℕ) (hk : k ≤ limit) :
    ∑ h : NativeMBQCPauliHistory step k, refMass (Ω k)
      (nativeMBQCPauliHistoryOperator step cap next history physical D plain initial k hk h) = refMass (Ω 0) initial := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) initial) = refMass (Ω 0) initial
    exact Fintype.sum_unique _
  | succ k ih =>
    have hlt : k < limit := by omega
    have hk' : k ≤ limit := hlt.le
    rw [← ih hk']
    change (∑ p : NativeMBQCPauliHistory step k × ((W × W) × Qubits (step k).outW.length), _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type]
    let K := nativeMBQCPauliHistoryOperator step cap next history physical D plain initial k hk' h
    let msg := next (nativeMBQCPauliTranscript step next history k h)
    change (∑ q : W × W, ∑ a : Qubits (step k).outW.length,
      refMass (Ω (k+1)) (nativeMBQCPauliRawBranch (step k) cap msg (physical k) (K.submatrix id (plain k hlt)) q a)) = refMass (Ω k) K
    rw [nativeMBQCPauliRawBranch_reference,hΩ k hlt]

private abbrev PlainBits (remaining : ℕ) := Fin remaining → ZMod 2

private def measuredBitsEquiv (remaining : ℕ) : W × PlainBits remaining ≃ PlainBits (remaining+1) where
  toFun p := Fin.cons (p.1 0) p.2
  invFun p := (fun _ => p 0, Fin.tail p)
  left_inv := by
    rintro ⟨w,t⟩
    apply Prod.ext
    · funext i; fin_cases i; simp
    · change Fin.tail (Fin.cons (α := fun _ : Fin (remaining+1) => ZMod 2) (w 0) t) = t
      exact Fin.tail_cons _ _
  right_inv := fun p => Fin.cons_self_tail p

/-- The measured plaintext coordinates are consumed in their public
chronological order, while the remaining inputs stay in the same bank. -/
def nativeMeasuredPlainChart {R : Type*} (limit k : ℕ) (hk : k < limit) :
    W × (PlainBits (limit-(k+1)) × R) ≃ (PlainBits (limit-k) × R) :=
  let e : PlainBits (limit-(k+1)+1) ≃ PlainBits (limit-k) :=
    Equiv.cast (congrArg PlainBits (by omega : limit-(k+1)+1 = limit-k))
  (Equiv.prodAssoc W (PlainBits (limit-(k+1))) R).symm.trans
    (((measuredBitsEquiv _).trans e).prodCongr (Equiv.refl R))

/-- The literal reference is the maximally mixed remaining plaintext
register tensored with exactly the same auxiliary density. -/
def nativeMeasuredUniformReference {A R : Type*} [Fintype A] (ρ : Matrix R R ℂ) : Matrix (A × R) (A × R) ℂ :=
  (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) ⊗ₖ ρ

private theorem extendMeasuredUniformReference {A B R : Type*} [Fintype A] [Fintype B]
    (e : W × A ≃ B) (ρ : Matrix R R ℂ) :
    let E := (Equiv.prodAssoc W A R).symm.trans (e.prodCongr (Equiv.refl R))
    extendMeasuredReference (nativeMeasuredUniformReference (A := A) ρ) =
      (nativeMeasuredUniformReference (A := B) ρ).submatrix E E := by
  intro E
  ext ⟨w,a,r⟩ ⟨u,b,s⟩
  have hCard : (Fintype.card B : ℂ)⁻¹ = (Fintype.card W : ℂ)⁻¹ * (Fintype.card A : ℂ)⁻¹ := by
    rw [Fintype.card_congr e.symm,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,mul_comm]
  have hEq : e (w,a) = e (u,b) ↔ w = u ∧ a = b := by simp [e.injective.eq_iff,Prod.mk.injEq]
  change _ = (nativeMeasuredUniformReference (A := B) ρ) (e (w,a),r) (e (u,b),s)
  simp only [extendMeasuredReference,nativeMeasuredUniformReference,Matrix.kronecker_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,hEq,hCard]
  by_cases hw : w = u <;> by_cases ha : a = b <;>
    simp only [hw,ha,if_true,if_false,and_true,and_false,mul_zero,zero_mul,mul_one,mul_assoc]

/-- Restoring the measured coordinate to the uniform reference agrees
with the full reference under any matching chart. -/
theorem nativeMeasuredUniformReference_split {A B R : Type*} [Fintype A] [Fintype B]
    (e : W × A ≃ B) (ρ : Matrix R R ℂ) :
    let E := (Equiv.prodAssoc W A R).symm.trans (e.prodCongr (Equiv.refl R))
    (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ nativeMeasuredUniformReference (A := A) ρ =
      (nativeMeasuredUniformReference (A := B) ρ).submatrix E E :=
  extendMeasuredUniformReference e ρ

private theorem nativeMeasuredUniformReference_step {R : Type*} (limit k : ℕ) (hk : k < limit)
    (ρ : Matrix R R ℂ) :
    nativeMeasuredUniformReference (A := PlainBits (limit-k)) ρ =
      (extendMeasuredReference (nativeMeasuredUniformReference (A := PlainBits (limit-(k+1))) ρ)).submatrix
        (nativeMeasuredPlainChart limit k hk).symm (nativeMeasuredPlainChart limit k hk).symm := by
  let e := (measuredBitsEquiv (limit-(k+1))).trans (Equiv.cast (congrArg PlainBits (by omega : limit-(k+1)+1 = limit-k)))
  let E := nativeMeasuredPlainChart (R := R) limit k hk
  have h := extendMeasuredUniformReference e ρ
  dsimp only at h
  change extendMeasuredReference _ = (nativeMeasuredUniformReference (A := PlainBits (limit-k)) ρ).submatrix E E at h
  rw [h,Matrix.submatrix_submatrix]
  ext x y
  simp only [Matrix.submatrix_apply,Function.comp_apply,E,Equiv.apply_symm_apply]

/-- The adaptive measured rounds preserve the exact uniform reference
mass, with the same auxiliary density and the original raw prefix. -/
theorem nativeMBQCPauliHistory_uniformReference {n : ℕ} {A R : Type*} [Fintype A] [Fintype R]
    (step : ℕ → RoundStep n) (cap : ℕ) (next : Transcript → Str) (history : Transcript)
    (physical : (k : ℕ) → W × A ≃ Qubits n) (limit : ℕ)
    (initial : Matrix (Qubits n) (PlainBits limit × R) ℂ) (aux : Matrix R R ℂ) (k : ℕ) (hk : k ≤ limit) :
    let D := fun i => PlainBits (limit-i) × R
    let Ω (i : ℕ) := nativeMeasuredUniformReference (A := PlainBits (limit-i)) aux
    ∑ h : NativeMBQCPauliHistory step k, refMass (Ω k)
      (nativeMBQCPauliHistoryOperator step cap next history physical D (nativeMeasuredPlainChart limit) initial k hk h) =
      refMass (nativeMeasuredUniformReference aux) initial := by
  intro D Ω
  exact nativeMBQCPauliHistory_reference step cap next history physical D (nativeMeasuredPlainChart limit) initial Ω
    (fun i hi => nativeMeasuredUniformReference_step limit i hi aux) k hk

end

end QSampVerif.NativeFixedTranscript
