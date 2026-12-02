import Theorems.Lem_QSampVerif_RealCopyTeleportation
import Definitions.Def_QSampVerif_refMass

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- One occupied row and its fresh successor in the real-copy horizontal sweep. -/
structure RealTeleportSite where
  angle : ZMod 8
  leftBit : ZMod 2
  rightBit : ZMod 2
  mask : ZMod 2
  leftPhase : ZMod 8
  rightPhase : ZMod 8
  report : Bool

namespace RealTeleportSite

private abbrev Pair := Bool × Bool

noncomputable def physicalGate (site : RealTeleportSite) : Matrix Pair Pair ℂ :=
  let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
  let δ := teleportInstruction site.angle k.1 k.2.1 site.mask
  ((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ *
    (padXT site.leftBit site.leftPhase ⊗ₖ padXT site.rightBit site.rightPhase)

/-- On an already encrypted left wire, the only newly applied pad belongs to
the fresh right wire. The same raw report controls the retained pad. -/
noncomputable def ciphertextGate (site : RealTeleportSite) : Matrix Pair Pair ℂ :=
  let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
  let δ := teleportInstruction site.angle k.1 k.2.1 site.mask
  ((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ padXT site.rightBit site.rightPhase)

/-- The successor is initialized in `|+⟩` before either of the two pads acts. -/
noncomputable def withSuccessor : Matrix Pair Bool ℂ :=
  Matrix.of fun p q => if p.1 = q then equatorialState 0 p.2 else 0

/-- Retain the second wire at the specified raw computational-basis result. -/
def readLeft (report : Bool) : Matrix Bool Pair ℂ :=
  Matrix.of fun q p => if p = (report, q) then 1 else 0

private theorem withSuccessor_mulVec (ψ : Bool → ℂ) :
    withSuccessor *ᵥ ψ = fun p : Pair => ψ p.1 * equatorialState 0 p.2 := by
  funext ⟨a, b⟩
  cases a <;> simp [withSuccessor, Matrix.mulVec, dotProduct, mul_comm]

private theorem readLeft_mulVec (report : Bool) (ψ : Pair → ℂ) (q : Bool) :
    (readLeft report *ᵥ ψ) q = ψ (report, q) := by
  simp only [readLeft, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A local raw branch of the literal preparation, gates, and readout. -/
noncomputable def branch (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  readLeft site.report * site.physicalGate * withSuccessor

noncomputable def ciphertextBranch (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  readLeft site.report * site.ciphertextGate * withSuccessor

noncomputable def incomingPad (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  padXT site.leftBit site.leftPhase

noncomputable def outgoingPad (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
  let new := teleportOutputKeyEquiv (decodedTeleportBit site.report site.mask) (k.2.2.1, k.2.2.2)
  padXT new.1 new.2

noncomputable def logicalGate (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  hadamard * gateT ^ site.angle.val

/-- The logical gate on this row, with the exact new retained pad. -/
noncomputable def paddedLogical (site : RealTeleportSite) : Matrix Bool Bool ℂ :=
  site.outgoingPad * site.logicalGate

private theorem successor_commutes_left (B : Matrix Bool Bool ℂ) :
    withSuccessor * B = (B ⊗ₖ (1 : Matrix Bool Bool ℂ)) * withSuccessor := by
  ext ⟨a, b⟩ c
  simp [Matrix.mul_apply, withSuccessor, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, mul_comm]

theorem ciphertextBranch_incomingPad (site : RealTeleportSite) :
    site.ciphertextBranch * site.incomingPad = site.branch := by
  have hPad : site.ciphertextGate * (site.incomingPad ⊗ₖ (1 : Matrix Bool Bool ℂ)) = site.physicalGate := by
    unfold ciphertextGate physicalGate incomingPad
    dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  unfold ciphertextBranch branch
  rw [Matrix.mul_assoc, successor_commutes_left, ← Matrix.mul_assoc,
    Matrix.mul_assoc (readLeft site.report), hPad]

theorem branch_eq (site : RealTeleportSite) : ∃ phase : ℂ, ‖phase‖ = 1 ∧
    site.branch = (phase * (Real.sqrt 2 : ℂ)⁻¹) • site.paddedLogical := by
  obtain ⟨phase, hNorm, h⟩ := encryptedRealTeleport_branch site.angle site.leftBit site.rightBit site.mask
    site.leftPhase site.rightPhase site.report
  have hAction (ψ : Bool → ℂ) (q : Bool) : (site.branch *ᵥ ψ) q =
      encryptedRealTeleport site.angle site.leftBit site.rightBit site.mask site.leftPhase site.rightPhase
        ψ (site.report, q) := by
    simp only [branch, ← Matrix.mulVec_mulVec, withSuccessor_mulVec, readLeft_mulVec]
    simp only [physicalGate, encryptedRealTeleport, ← Matrix.mulVec_mulVec]
  refine ⟨phase, hNorm, ?_⟩
  ext q p
  have he := (hAction (Pi.single p 1) q).trans (h (Pi.single p 1) q)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul,
    paddedLogical, outgoingPad, logicalGate] using he

theorem paddedLogical_unitary (site : RealTeleportSite) : site.paddedLogicalᴴ * site.paddedLogical = 1 := by
  have hMul (U V : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
    calc
      _ = Vᴴ * ((Uᴴ * U) * V) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, hV]
  have hPow (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (p : ℕ) : (U ^ p)ᴴ * U ^ p = 1 := by
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ]; exact hMul _ _ ih hU
  have hX : (pauliXᴴ * pauliX : Matrix Bool Bool ℂ) = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]
  have hPhase : star eighthRoot * eighthRoot = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, eighthRoot_norm]
    norm_num
  have hT : gateTᴴ * gateT = 1 := by
    have hExp : Complex.exp (Complex.I * Real.pi / 4) = eighthRoot := rfl
    ext a b
    cases a <;> cases b <;> simp [gateT, Matrix.mul_apply, hExp,
      show (starRingEnd ℂ) eighthRoot * eighthRoot = 1 from hPhase]
  have hH : hadamardᴴ * hadamard = 1 := by
    have hh : hadamardᴴ = hadamard := by
      ext a b
      cases a <;> cases b <;> simp [hadamard, Complex.conj_ofReal, ← Complex.ofReal_inv]
    rw [hh, hadamard_mul_self]
  unfold paddedLogical outgoingPad logicalGate padXT
  apply hMul
  · exact hMul _ _ (hPow _ hX _) (hPow _ hT _)
  · exact hMul _ _ hH (hPow _ hT _)

end RealTeleportSite

/-- Apply one matrix independently on each row of the register. -/
noncomputable def rowTensor {I A B : Type*} [Fintype I] (M : I → Matrix B A ℂ) :
    Matrix (I → B) (I → A) ℂ := Matrix.of fun x y => ∏ i, M i (x i) (y i)

theorem rowTensor_mul {I A B C : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (M : I → Matrix C B ℂ) (N : I → Matrix B A ℂ) :
    rowTensor M * rowTensor N = rowTensor fun i => M i * N i := by
  ext x y
  simp only [rowTensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem rowTensor_smul {I A B : Type*} [Fintype I] (c : I → ℂ) (M : I → Matrix B A ℂ) :
    rowTensor (fun i => c i • M i) = (∏ i, c i) • rowTensor M := by
  ext x y
  simp only [rowTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem rowTensor_one {I A : Type*} [Fintype I] [DecidableEq A] :
    rowTensor (fun _ : I => (1 : Matrix A A ℂ)) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [rowTensor]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- A whole horizontal column, with arbitrary entanglement in the input row register.
Rowwise preparation, the physical gates and the raw report are all explicit. -/
noncomputable def realCopyColumn {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  rowTensor (fun i => RealTeleportSite.readLeft (site i).report) *
    rowTensor (fun i => (site i).physicalGate) *
    rowTensor (fun _ : I => RealTeleportSite.withSuccessor)

noncomputable def realCopyColumn_logical {I : Type*} [Fintype I] (site : I → RealTeleportSite) :
    Matrix (I → Bool) (I → Bool) ℂ := rowTensor fun i => (site i).paddedLogical

/-- The column as applied to an already encrypted row register. -/
noncomputable def realCopyColumnCiphertext {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite) :
    Matrix (I → Bool) (I → Bool) ℂ :=
  rowTensor (fun i => RealTeleportSite.readLeft (site i).report) *
    rowTensor (fun i => (site i).ciphertextGate) *
    rowTensor (fun _ : I => RealTeleportSite.withSuccessor)

theorem realCopyColumnCiphertext_incomingPad {I : Type*} [Fintype I] [DecidableEq I]
    (site : I → RealTeleportSite) :
    realCopyColumnCiphertext site * rowTensor (fun i => (site i).incomingPad) = realCopyColumn site := by
  simp only [realCopyColumnCiphertext, realCopyColumn, rowTensor_mul]
  change rowTensor (fun i => (site i).ciphertextBranch * (site i).incomingPad) =
    rowTensor (fun i => (site i).branch)
  simp only [RealTeleportSite.ciphertextBranch_incomingPad]

/-- Every raw column report implements the intended padded logical column. One
global amplitude has squared modulus `2^(-number of rows)`, even with a reference. -/
theorem realCopyColumn_branch {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ Fintype.card I)⁻¹ ∧
      realCopyColumn site = c • realCopyColumn_logical site := by
  classical
  choose phase hNorm hMatrix using fun i => (site i).branch_eq
  let coefficient (i : I) := phase i * (Real.sqrt 2 : ℂ)⁻¹
  refine ⟨∏ i, coefficient i, ?_, ?_⟩
  · have hLocal (i : I) : ‖coefficient i‖ ^ 2 = (2 : ℝ)⁻¹ := by
      simp only [coefficient, norm_mul, hNorm, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    rw [norm_prod, ← Finset.prod_pow]
    simp only [hLocal, Finset.prod_const, Finset.card_univ, inv_pow]
  · unfold realCopyColumn realCopyColumn_logical
    rw [rowTensor_mul, rowTensor_mul]
    change rowTensor (fun i => (site i).branch) = _
    simp only [hMatrix, rowTensor_smul, coefficient]

/-- The same raw report factor multiplies the branch mass of every input density. -/
theorem realCopyColumn_refMass {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite)
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    refMass ρ (realCopyColumn site) = ((2 : ℝ) ^ Fintype.card I)⁻¹ * refMass ρ (realCopyColumn_logical site) := by
  obtain ⟨c, hNorm, hEq⟩ := realCopyColumn_branch site
  have hScalar : star c * c = Complex.ofReal (((2 : ℝ) ^ Fintype.card I)⁻¹) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
  rw [hEq]
  simp only [refMass, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hScalar, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Each honest horizontal column report has the same probability, including on
mixed inputs. A normalized input gives exactly one uniform bit per row. -/
theorem realCopyColumn_reportMass {I : Type*} [Fintype I] [DecidableEq I] (site : I → RealTeleportSite)
    (ρ : Matrix (I → Bool) (I → Bool) ℂ) :
    refMass ρ (realCopyColumn site) = ((2 : ℝ) ^ Fintype.card I)⁻¹ * ρ.trace.re := by
  have hAdj : (realCopyColumn_logical site)ᴴ = rowTensor fun i => ((site i).paddedLogical)ᴴ := by
    ext x y
    simp only [realCopyColumn_logical, rowTensor, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  have hUnit : (realCopyColumn_logical site)ᴴ * realCopyColumn_logical site = 1 := by
    rw [hAdj, realCopyColumn_logical, rowTensor_mul]
    simp only [RealTeleportSite.paddedLogical_unitary, rowTensor_one]
  rw [realCopyColumn_refMass, refMass, Matrix.trace_mul_comm (realCopyColumn_logical site * ρ),
    ← Matrix.mul_assoc, hUnit, Matrix.one_mul]

/-- One ciphertext column transports the old pad to its exact outgoing pad. The
operator equation permits direct composition with the next physical column. -/
theorem realCopyColumnCiphertext_transport {I : Type*} [Fintype I] [DecidableEq I]
    (site : I → RealTeleportSite) :
    ∃ c : ℂ, ‖c‖ ^ 2 = ((2 : ℝ) ^ Fintype.card I)⁻¹ ∧
      realCopyColumnCiphertext site * rowTensor (fun i => (site i).incomingPad) =
        c • (rowTensor (fun i => (site i).outgoingPad) * rowTensor (fun i => (site i).logicalGate)) := by
  obtain ⟨c, hNorm, h⟩ := realCopyColumn_branch site
  refine ⟨c, hNorm, ?_⟩
  rw [realCopyColumnCiphertext_incomingPad, h, rowTensor_mul]
  rfl

end QSampVerif
