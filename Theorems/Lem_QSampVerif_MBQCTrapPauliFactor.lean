import Theorems.Lem_QSampVerif_MBQCTrapPauliRecords

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms
open scoped Matrix Classical

noncomputable section

/-- The measured factor of the plaintext trap branch. The Pauli is the
isolated operator on the consumed vertex, after its basis change. -/
def trapMeasuredKet (checked flip sign : Bool) : Bool → ℂ :=
  measuredTrapPauli flip sign *ᵥ (hadamard *ᵥ vertexKet checked)

/-- The checked plaintext wire has a deterministic decoded bit given by
the measured Pauli's X label. -/
theorem trapMeasuredKet_checked (flip sign b : Bool) :
    trapMeasuredKet true flip sign b = if b = flip then 1 else 0 := by
  unfold trapMeasuredKet
  rw [hadamard_trapKet]
  cases flip <;> cases sign <;> cases b <;>
    simp [measuredTrapPauli,pauliX,pauliZ,vertexKet,Matrix.mul_apply,Matrix.mulVec,dotProduct]

private theorem trapMeasuredKet_unchecked (flip sign b : Bool) :
    ‖trapMeasuredKet false flip sign b‖ = (Real.sqrt 2)⁻¹ := by
  have hPos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  cases flip <;> cases sign <;> cases b <;>
    simp [trapMeasuredKet,measuredTrapPauli,pauliX,pauliZ,vertexKet,hadamard,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,abs_of_nonneg hPos]

theorem bornWeight_trapMeasuredKet (checked flip sign : Bool) : bornWeight (trapMeasuredKet checked flip sign) = 1 := by
  cases checked
  · simp only [bornWeight,trapMeasuredKet_unchecked,inv_pow,Fintype.sum_bool,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  · cases flip <;> simp [bornWeight,trapMeasuredKet_checked]

theorem bornWeight_vertexKet (checked : Bool) : bornWeight (vertexKet checked) = 1 := by
  cases checked
  · simp [bornWeight,vertexKet]
  · simp [bornWeight,vertexKet,equatorialState,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

private abbrev Measured (rows cols : ℕ) := Fin rows × Fin (cols-1)

/-- Plaintext trap-copy vector with each decoded outcome retained. Each
vertex's measured degree is consumed exactly once in the brickwork sweep.
Only the last column remains in the ciphertext output bank. -/
def trapPauliCopyBranch (rows cols : ℕ) (color : Bool)
    (flip sign : Measured rows cols → Bool) (decoded : Measured rows cols → Bool) (out : Qubits rows) : ℂ :=
  (∏ v : Measured rows cols,
      trapMeasuredKet (brickColor v == color) (flip v) (sign v) (decoded v)) *
    ∏ r : Fin rows, vertexKet (decide ((r.val+(cols-1))%2 = 1) == color) (out r)

theorem bornWeight_trapPauliCopyBranch {rows cols : ℕ} (color : Bool)
    (flip sign : Measured rows cols → Bool) :
    bornWeight (fun p : (Measured rows cols → Bool) × Qubits rows =>
      trapPauliCopyBranch rows cols color flip sign p.1 p.2) = 1 := by
  let m (v : Measured rows cols) := trapMeasuredKet (brickColor v == color) (flip v) (sign v)
  let u (r : Fin rows) := vertexKet (decide ((r.val+(cols-1))%2 = 1) == color)
  have hm (v : Measured rows cols) : (∑ b, ‖m v b‖ ^ 2) = 1 := bornWeight_trapMeasuredKet _ _ _
  have hu (r : Fin rows) : (∑ b, ‖u r b‖ ^ 2) = 1 := bornWeight_vertexKet _
  change (∑ p : (Measured rows cols → Bool) × Qubits rows,
    ‖(∏ v, m v (p.1 v)) * ∏ r, u r (p.2 r)‖ ^ 2) = 1
  rw [Fintype.sum_prod_type]
  simp only [norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun v b => ‖m v b‖ ^ 2), ← Fintype.prod_sum (fun r b => ‖u r b‖ ^ 2)]
  simp only [hm,hu,Finset.prod_const_one,mul_one]

/-- The verifier's original mask and the selected decoded outcome produce
its chronological raw report word. -/
def trapReplayReport {rows cols : ℕ} (B : MBQCCopyReplay) (decoded : Measured rows cols → Bool) : MBQCCopyReplay :=
  { B with report := fun r c =>
      if h : r < rows ∧ c < cols-1 then xor (decoded (⟨r,h.1⟩,⟨c,h.2⟩)) (B.mask r c) else B.report r c }

/-- The private local copy vector carries the postselected record of the
actual verifier's check, rather than normalizing it. -/
def trapPauliCopyVector (rows cols : ℕ) (color : Bool)
    (B : MBQCCopyReplay) (flip sign : Measured rows cols → Bool) :
    ((Measured rows cols → Bool) × Qubits rows) → ℂ :=
  decodedCopyVector (fun decoded => (trapReplayReport B decoded).accepts cols)
    (trapPauliCopyBranch rows cols color flip sign)

theorem bornWeight_trapPauliCopyVector_le {rows cols : ℕ} (color : Bool)
    (B : MBQCCopyReplay) (flip sign : Measured rows cols → Bool) :
    bornWeight (trapPauliCopyVector rows cols color B flip sign) ≤ 1 := by
  rw [← bornWeight_trapPauliCopyBranch color flip sign, bornWeight, bornWeight]
  apply Finset.sum_le_sum
  rintro ⟨d,out⟩ _
  by_cases hd : (trapReplayReport B d).accepts cols = true <;> simp [trapPauliCopyVector, decodedCopyVector, hd]

theorem trapReplayReport_accepts_iff {rows cols : ℕ} (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hTrap : B.choice = .trap color) (decoded : Measured rows cols → Bool) :
    (trapReplayReport B decoded).accepts cols = true ↔
      ∀ v : Measured rows cols, brickColor v = color → decoded v = false := by
  rw [mbqcCopyReplay_accepts_iff_decodedTrapColor (trapReplayReport B decoded) cols color
    (show (trapReplayReport B decoded).choice = .trap color from hTrap)]
  change (∀ r < B.rows, ∀ c < cols-1,
    decide ((r+c)%2 = 1) = color → xor ((trapReplayReport B decoded).report r c) (B.mask r c) = false) ↔ _
  rw [hRows]
  have hRead (r c : ℕ) (hr : r < rows) (hc : c < cols-1) :
      xor ((trapReplayReport B decoded).report r c) (B.mask r c) = decoded (⟨r,hr⟩,⟨c,hc⟩) := by
    simp only [trapReplayReport,dif_pos (And.intro hr hc)]
    cases B.mask r c <;> cases decoded (⟨r,hr⟩,⟨c,hc⟩) <;> rfl
  constructor
  · rintro h ⟨r,c⟩ hv
    exact (hRead r.val c.val r.isLt c.isLt).symm.trans (h r.val r.isLt c.val c.isLt hv)
  · intro h r hr c hc hv
    exact (hRead r c hr hc).trans (h (⟨r,hr⟩,⟨c,hc⟩) hv)

/-- For a fixed Pauli sequence an attacked trap color has an identically
zero accepted local factor, with the exact replay of the verifier flags. -/
theorem trapPauliCopyVector_color_zero {rows cols : ℕ} (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hTrap : B.choice = .trap color) (flip sign : Measured rows cols → Bool)
    (hReject : ¬ acceptsTrapColor Finset.univ brickColor flip color) :
    trapPauliCopyVector rows cols color B flip sign = 0 := by
  apply decodedCopyVector_trapColor_zero (Finset.univ : Finset (Measured rows cols)) brickColor flip color
    (fun read v => read v)
  · intro decoded out hNonzero v _ hColor
    by_contra hWrong
    apply hNonzero
    unfold trapPauliCopyBranch
    have hKet : trapMeasuredKet (brickColor v == color) (flip v) (sign v) (decoded v) = 0 := by
      simp [hColor,trapMeasuredKet_checked,hWrong]
    rw [Finset.prod_eq_zero (Finset.mem_univ v) hKet,zero_mul]
  · intro decoded hd v _ hv
    exact (trapReplayReport_accepts_iff B hRows color hTrap decoded).mp hd v hv
  · exact hReject

end

end QSampVerif.TrapCopy
