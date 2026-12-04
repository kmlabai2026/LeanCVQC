import Theorems.Lem_QSampVerif_NativeMBQCCarriedRound
import Theorems.Lem_QSampVerif_NativeMBQCInterleavedReplay

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation PauliBinary
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

private def bitAsBool : ZMod 2 ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := (b.toNat : ZMod 2)
  left_inv := by decide
  right_inv := by decide

/-- Interpret the one measured binary Pauli coordinate as the verifier's bit. -/
def nativeMBQCMeasuredBit : W ≃ Bool := (Equiv.funUnique (Fin 1) (ZMod 2)).trans bitAsBool

/-- The measured binary report coordinate and its teleportation successor
are the same two physical wires used in the native Boolean chart. -/
def nativeMBQCMeasuredPair : W × Bool ≃ Bool × Bool :=
  nativeMBQCMeasuredBit.prodCongr (Equiv.refl Bool)

def nativeMBQCMeasuredChart (R : Type*) : W × (Bool × R) ≃ (Bool × Bool) × R :=
  (Equiv.prodAssoc W Bool R).symm.trans (nativeMBQCMeasuredPair.prodCongr (Equiv.refl R))

private theorem word_eq_at_zero (x y : W) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h
    rw [h]
  · intro h
    funext j
    simpa only [Fin.eq_zero j] using h

private theorem horizontalMeasuredPad_entry (r x : ZMod 2) (p q : W) :
    measurementPauliPad r x (bitAsBool (p 0)) (bitAsBool (q 0)) =
      binaryPad (fun _ => r) (fun _ => x) p q := by
  simp only [binaryPad,Matrix.of_apply,word_eq_at_zero,Pi.add_apply,dotProduct,Fin.sum_univ_one]
  have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases cases₂ r with rfl | rfl <;> rcases cases₂ x with rfl | rfl <;>
    rcases cases₂ (p 0) with hp | hp <;> rcases cases₂ (q 0) with hq | hq <;>
    simp [hp,hq,bitAsBool,measurementPauliPad,Matrix.mul_apply,pauliX,pauliZ,ZMod.val_one,show (1:ZMod 2)+1=0 by decide]

/-- Relabel the actual one-qubit measured pad in the binary chart. -/
theorem nativeMBQCMeasuredPad (p : W × W) :
    (measurementPauliPad (p.1 0) (p.2 0)).submatrix nativeMBQCMeasuredBit nativeMBQCMeasuredBit =
      binaryPad p.1 p.2 := by
  have hWord (w : W) : (fun _ => w 0) = w := by
    funext j
    rw [Fin.eq_zero j]
  ext i j
  change measurementPauliPad (p.1 0) (p.2 0) (bitAsBool (i 0)) (bitAsBool (j 0)) = _
  rw [horizontalMeasuredPad_entry,hWord p.1,hWord p.2]

private theorem horizontalMeasuredPad_chart {R : Type*} (r x : ZMod 2) (P : Matrix Bool Bool ℂ)
    (rest : Matrix R R ℂ) :
    ((measurementPauliPad r x ⊗ₖ P) ⊗ₖ rest).submatrix (nativeMBQCMeasuredChart R) (nativeMBQCMeasuredChart R) =
      binaryPad (fun _ : Fin 1 => r) (fun _ => x) ⊗ₖ (P ⊗ₖ rest) := by
  ext ⟨b,c,j⟩ ⟨d,e,k⟩
  change (measurementPauliPad r x (bitAsBool (b 0)) (bitAsBool (d 0)) * P c e) * rest j k =
      binaryPad (fun _ : Fin 1 => r) (fun _ => x) b d * (P c e * rest j k)
  rw [horizontalMeasuredPad_entry,mul_assoc]

theorem selectOriginalRaw_pad {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (d : W) (p : W × W) (P : Matrix A A ℂ) :
    (M * (binaryPad p.1 p.2 ⊗ₖ P)).submatrix (fun y => (d+p.1,y)) id =
      retainedPaddedBranch M d p * ((1 : Matrix W W ℂ) ⊗ₖ P) := by
  have hPad : binaryPad p.1 p.2 ⊗ₖ P =
      (binaryPad p.1 p.2 ⊗ₖ (1 : Matrix A A ℂ)) * ((1 : Matrix W W ℂ) ⊗ₖ P) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [hPad,← Matrix.mul_assoc,Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]
  congr 1
  ext y ⟨b,a⟩
  change (∑ q : W × A, M (d+p.1,y) q * (binaryPad p.1 p.2 ⊗ₖ (1 : Matrix A A ℂ)) q (b,a)) =
    M (d+p.1,y) (b+p.1,a) * sign (p.2 ⬝ᵥ b)
  simp only [Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,binaryPad,Matrix.of_apply]
  simp_rw [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hEq (q : W) : b = q + p.1 ↔ q = b + p.1 := by
    simp only [word_eq_at_zero,Pi.add_apply]
    exact (by decide : ∀ b q x : ZMod 2, b = q+x ↔ q = b+x) (b 0) (q 0) (p.1 0)
  simp only [hEq,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem nativeMBQCCarriedRound_comp {n : ℕ} {A C D : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) C ℂ) (V : Matrix C (W × D) ℂ) (a : Qubits s.outW.length) :
    nativeMBQCCarriedRound s cap msg physical (K * V) a =
      (nativeMBQCMeasuredRound s cap msg physical * (K.submatrix physical id)).submatrix
        (fun p : W × Qubits n => (p.1,p.2,a)) id * V := by
  rw [nativeMBQCCarriedRound,Matrix.submatrix_mul K V physical id id Function.bijective_id,Matrix.submatrix_id_id,
    ← Matrix.mul_assoc,Matrix.submatrix_mul _ V _ id id Function.bijective_id,Matrix.submatrix_id_id]

/-- The original X/T-padded row identity holds for a rectangular raw
response on an arbitrary prover basis. Only the output report coordinate
is split from that basis. -/
theorem nativeMBQCOriginalXT_branch {B R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let δ := mbqcHorizontalInstruction mode left right mask
    let key := mbqcCZKeys left right
    let p : W × W := (fun _ => (mask.toNat : ZMod 2),fun _ => key.1.1)
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let P := padXT key.2.1 key.2.2 ⊗ₖ rest
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (M : Matrix (W × B) (W × (Bool × R)) ℂ) (d : W),
      let N := M * V
      (M * old).submatrix (fun y => (d+p.1,y)) id =
        c • (retainedPaddedBranch N d p * ((1 : Matrix W W ℂ) ⊗ₖ P) * U) := by
  intro chart δ key p old V U P
  obtain ⟨c,hc,hEq⟩ := nativeMBQCHorizontal_replay mode left right mask rest
  refine ⟨c,hc,?_⟩
  have hOld : old = c • (V * (binaryPad p.1 p.2 ⊗ₖ P) * U) := by
    have h := congrArg (fun X => X.submatrix chart chart) hEq
    rw [Matrix.submatrix_smul] at h
    simp only [Pi.smul_apply, ← Matrix.submatrix_mul_equiv _ _ chart chart chart] at h
    change old = c • (V * (((measurementPauliPad (mask.toNat : ZMod 2) key.1.1 ⊗ₖ
      padXT key.2.1 key.2.2) ⊗ₖ rest).submatrix chart chart) * U) at h
    rwa [horizontalMeasuredPad_chart] at h
  intro M d N
  rw [hOld, Matrix.mul_smul,Matrix.submatrix_smul,← Matrix.mul_assoc M,← Matrix.mul_assoc M]
  change c • ((N * (binaryPad p.1 p.2 ⊗ₖ P) * U).submatrix (fun y => (d+p.1,y)) id) = _
  rw [Matrix.submatrix_mul _ U _ id id Function.bijective_id,Matrix.submatrix_id_id,selectOriginalRaw_pad]

/-- For each original mask and decoded horizontal result, the same
actual raw-report matrix and carried residual implement the original
X/T-padded branch. Its Pauli form uses only the public instruction in
the inverse ciphertext transformation and keeps the ideal gate local. -/
theorem nativeMBQCCarriedRound_originalXT {n : ℕ} {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (physical : W × A ≃ Qubits n)
    (a : Qubits s.outW.length) (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let δ := mbqcHorizontalInstruction mode left right mask
    let msg := List.ofFn (MBQCPadWord.phaseBits δ)
    let key := mbqcCZKeys left right
    let p : W × W := (fun _ => (mask.toNat : ZMod 2),fun _ => key.1.1)
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let P := padXT key.2.1 key.2.2 ⊗ₖ rest
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (d : W),
      let M := nativeMBQCCarriedRound s cap msg physical K a
      let N := nativeMBQCCarriedRound s cap msg physical (K * V) a
      (M * old).submatrix (fun y => (d+p.1,y)) id =
        c • (retainedPaddedBranch N d p * ((1 : Matrix W W ℂ) ⊗ₖ P) * U) := by
  intro chart δ msg key p old V U P
  obtain ⟨c,hc,hRaw⟩ := nativeMBQCOriginalXT_branch (B := Qubits n) mode left right mask rest
  refine ⟨c,hc,?_⟩
  intro K d M N
  have hN : N = M * V := nativeMBQCCarriedRound_comp s cap msg physical K V a
  rw [hN]
  exact hRaw M d

end

end QSampVerif.NativeFixedTranscript
