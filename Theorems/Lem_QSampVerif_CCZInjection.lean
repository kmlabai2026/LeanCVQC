import Theorems.Lem_QSampVerif_RealExactGadgets

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms
open scoped Matrix

/-- Coordinates of the three data or magic-state wires, ordered as in Section 10. -/
abbrev Bits := Bool × Bool × Bool

/-- The three reports in Fig. 3, ordered as `(X_c, Z_b, Z_a)`. -/
abbrev Reports := Bool × Bool × Bool

/-- The phase obtained by adding a Boolean exponent to a sign. -/
def sign (x : Bool) : ℝ := if x then -1 else 1

private theorem sign_sq (a : Bool) : sign a ^ 2 = 1 := by
  cases a <;> norm_num [sign]

/-- The real Hadamard entry with row equal to its output bit. -/
noncomputable def hadamardEntry (a b : Bool) : ℝ := (Real.sqrt 2)⁻¹ * sign (a && b)

private theorem invSqrtTwo_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem hadamardEntry_mul_hadamardEntry (a c : Bool) :
    (∑ k : Bool, hadamardEntry a k * hadamardEntry k c) = if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp [hadamardEntry, sign] <;>
    ring_nf <;> rw [invSqrtTwo_sq] <;> norm_num

/-- The magic state is an equal superposition of the triples `(x,y,x && y)`. -/
noncomputable def magicState (x : Bits) : ℝ := if x.2.2 = (x.1 && x.2.1) then 1 / 2 else 0

/-- Translate between the circuit's wire indexing and the three-bit injection model. -/
def wireBasis : Qubits 3 ≃ Bits where
  toFun x := (x 0, x 1, x 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl

/-- The basis formula is the paper's `(I ⊗ I ⊗ H) CCZ |+++⟩`. -/
theorem magicState_eq_realCircuit :
    (magicState ∘ wireBasis) =
      (RealInstr.h (2 : Fin 3)).apply
        ((RealInstr.ccz 0 1 2).apply (fun _ => (Real.sqrt 2)⁻¹ ^ 3)) := by
  funext x
  change (if x 2 = (x 0 && x 1) then (1 : ℝ) / 2 else 0) = _
  have hFourth : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, invSqrtTwo_sq]
    norm_num
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [RealInstr.apply, h0, h1, h2] <;>
    ring_nf <;> rw [hFourth] <;> norm_num

/-- The resource and input amplitudes after both resource-to-data CNOTs and after Hadamard
on the third input and its CNOT back to the third magic-state wire. -/
noncomputable def beforeMeasurement {Ref : Type*} (ψ : Bits → Ref → ℝ)
    (m d : Bits) (r : Ref) : ℝ :=
  ∑ c : Bool, hadamardEntry d.2.2 c *
    (magicState (m.1, m.2.1, xor m.2.2 d.2.2) *
      ψ (xor d.1 m.1, xor d.2.1 m.2.1, c) r)

/-- Read `w, v` in the Z basis and `u` in the X basis, discarding the measured input
register. This is the unnormalized amplitude vector for that measurement branch. -/
noncomputable def measuredBranch {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (m : Bits) (r : Ref) : ℝ :=
  ∑ k : Bool, hadamardEntry reports.1 k *
    beforeMeasurement ψ m (reports.2.2, reports.2.1, k) r

private theorem xor_eq_iff_eq_xor (a b c : Bool) : xor a b = c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem hadamard_measurement_coeff (u k c : Bool) :
    hadamardEntry u k * (hadamardEntry k c * (1 / 2)) =
      (1 / 4) * sign (xor c u && k) := by
  cases u <;> cases k <;> cases c <;> simp [hadamardEntry, sign] <;>
    ring_nf <;> rw [invSqrtTwo_sq] <;> norm_num

/-- For basis input `(a,b,c)`, this expression selects `x=a⊕w`, `y=b⊕v` and leaves the
coefficient `(-1)^((c⊕u)(k⊕xy))/4` on the resource output `(x,y,k)`. -/
theorem measuredBranch_eq {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x y k : Bool) (r : Ref) :
    measuredBranch reports ψ (x, y, k) r =
      ∑ c : Bool, (1 / 4) * sign (xor c reports.1 && xor k (x && y)) *
        ψ (xor reports.2.2 x, xor reports.2.1 y, c) r := by
  unfold measuredBranch beforeMeasurement
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp only [magicState, xor_eq_iff_eq_xor, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← mul_assoc (hadamardEntry (xor k (x && y)) c), ← mul_assoc,
    hadamard_measurement_coeff]

/-- The two diagonal corrections controlled by the X report, `CZ_AB^u` and `Z_C^u`. -/
noncomputable def correctXReport {Ref : Type*} (u : Bool) (φ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) : ℝ :=
  sign (u && (m.1 && m.2.1)) * (sign (u && m.2.2) * φ m r)

/-- The middle correction `X_B^v CNOT_(A,C)^v`. -/
def correctMiddleReport {Ref : Type*} (v : Bool) (φ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) : ℝ :=
  φ (m.1, xor m.2.1 v, xor m.2.2 (v && m.1)) r

/-- The last correction `X_A^w CNOT_(B,C)^w`. -/
def correctLastReport {Ref : Type*} (w : Bool) (φ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) : ℝ :=
  φ (xor m.1 w, m.2.1, xor m.2.2 (w && m.2.1)) r

private theorem report_phase_cancel (u x y k c : Bool) :
    sign (u && (x && y)) * (sign (u && k) * sign (xor c u && xor k (x && y))) =
      sign (c && xor k (x && y)) := by
  cases u <;> cases x <;> cases y <;> cases k <;> cases c <;> norm_num [sign]

/-- Correcting the X report removes its phase at every value of the third output bit. -/
theorem correctXReport_measuredBranch_eq {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (x y k : Bool) (r : Ref) :
    correctXReport reports.1 (measuredBranch reports ψ) (x, y, k) r =
      ∑ c : Bool, (1 / 4) * sign (c && xor k (x && y)) *
        ψ (xor reports.2.2 x, xor reports.2.1 y, c) r := by
  simp only [correctXReport, measuredBranch_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [show sign (reports.1 && (x && y)) *
      (sign (reports.1 && k) *
        (1 / 4 * sign (xor c reports.1 && xor k (x && y)) *
          ψ (xor reports.2.2 x, xor reports.2.1 y, c) r)) =
      (1 / 4) * (sign (reports.1 && (x && y)) *
        (sign (reports.1 && k) * sign (xor c reports.1 && xor k (x && y)))) *
          ψ (xor reports.2.2 x, xor reports.2.1 y, c) r from by ring,
    report_phase_cancel]

/-- The phase identity for the three conditional CNOT/Z/bit-flip corrections. -/
theorem corrected_parity (a b k v w : Bool) :
    xor (xor (xor k (w && b)) (v && xor a w)) (xor a w && xor b v) = xor k (a && b) := by
  cases a <;> cases b <;> cases k <;> cases v <;> cases w <;> decide

/-- Resource amplitudes after all report-dependent operations and before the last Hadamard. -/
noncomputable def correctedBeforeHadamard {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) : Bits → Ref → ℝ :=
  correctLastReport reports.2.2
    (correctMiddleReport reports.2.1 (correctXReport reports.1 (measuredBranch reports ψ)))

/-- After the middle and last reports are corrected, the same input bits are restored and
only the ideal CCZ phase and the final Hadamard on the third wire remain. -/
theorem correctedBeforeHadamard_eq {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (a b k : Bool) (r : Ref) :
    correctedBeforeHadamard reports ψ (a, b, k) r =
      ∑ c : Bool, (1 / 4) * sign (c && xor k (a && b)) * ψ (a, b, c) r := by
  simp only [correctedBeforeHadamard, correctLastReport, correctMiddleReport,
    correctXReport_measuredBranch_eq, corrected_parity]
  have h (x y : Bool) : xor x (xor y x) = y := by
    cases x <;> cases y <;> decide
  simp only [h]

/-- The final reduced vector on the unmeasured resource register and the untouched reference. -/
noncomputable def correctedBranch {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (m : Bits) (r : Ref) : ℝ :=
  ∑ k : Bool, hadamardEntry m.2.2 k *
    correctedBeforeHadamard reports ψ (m.1, m.2.1, k) r

/-- The common scalar for every one of the eight corrected Kraus branches. -/
noncomputable def branchScale : ℝ := (Real.sqrt 8)⁻¹

private theorem branchScale_eq : branchScale = (Real.sqrt 2)⁻¹ / 2 := by
  unfold branchScale
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num]
  ring

private theorem beforeHadamard_coeff (a b k c : Bool) :
    (1 / 4 : ℝ) * sign (c && xor k (a && b)) =
      branchScale * hadamardEntry k c * sign (a && b && c) := by
  rw [branchScale_eq]
  cases a <;> cases b <;> cases k <;> cases c <;> simp [hadamardEntry, sign] <;>
    ring_nf <;> rw [invSqrtTwo_sq] <;> norm_num

/-- Section 10's branchwise identity, including coherent reference amplitudes. -/
theorem correctedBranch_eq {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (a b c : Bool) (r : Ref) :
    correctedBranch reports ψ (a, b, c) r =
      branchScale * sign (a && b && c) * ψ (a, b, c) r := by
  simp only [correctedBranch, correctedBeforeHadamard_eq, beforeHadamard_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ d : Bool, (∑ k : Bool, hadamardEntry c k * hadamardEntry k d) *
        (branchScale * sign (a && b && d) * ψ (a, b, d) r) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [hadamardEntry_mul_hadamardEntry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]


/-- The ideal real CCZ matrix, tensored with the identity on a reference register. -/
def cczOnReference (Ref : Type*) [DecidableEq Ref] : Matrix (Bits × Ref) (Bits × Ref) ℝ :=
  Matrix.diagonal (fun x => sign (x.1.1 && x.1.2.1 && x.1.2.2))

/-- The branch matrix obtained by feeding each basis vector into the actual corrected branch. -/
noncomputable def kraus (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    Matrix (Bits × Ref) (Bits × Ref) ℝ :=
  Matrix.of fun x y => correctedBranch reports
    (fun d r => if (d, r) = y then 1 else 0) x.1 x.2

theorem kraus_eq (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    kraus Ref reports = branchScale • cczOnReference Ref := by
  ext ⟨⟨a, b, c⟩, r⟩ y
  simp only [kraus, Matrix.of_apply, correctedBranch_eq, Matrix.smul_apply, smul_eq_mul,
    cczOnReference, Matrix.diagonal_apply]
  split <;> simp_all

/-- Extend the real Kraus matrix to complex amplitudes. -/
noncomputable def krausComplex (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  (kraus Ref reports).map Complex.ofReal

/-- The ideal CCZ unitary on the data and reference. -/
def cczOnReferenceComplex (Ref : Type*) [DecidableEq Ref] :
    Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  (cczOnReference Ref).map Complex.ofReal

theorem krausComplex_eq (Ref : Type*) [DecidableEq Ref] (reports : Reports) :
    krausComplex Ref reports = (branchScale : ℂ) • cczOnReferenceComplex Ref := by
  rw [krausComplex, kraus_eq]
  ext x y
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    cczOnReferenceComplex]

private theorem branchScale_sq : branchScale ^ 2 = 1 / 8 := by
  rw [branchScale, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), one_div]

/-- With wire-indexed amplitudes, the corrected branch is the repository's CCZ instruction
with the common Kraus scalar. -/
theorem correctedBranch_eq_realInstr {Ref : Type*} (reports : Reports)
    (ψ : Qubits 3 → Ref → ℝ) (x : Qubits 3) (r : Ref) :
    correctedBranch reports (fun m s => ψ (wireBasis.symm m) s) (wireBasis x) r =
      branchScale * (RealInstr.ccz 0 1 2).apply (fun y => ψ y r) x := by
  have hx : wireBasis x = (x 0, x 1, x 2) := rfl
  rw [hx, correctedBranch_eq, ← hx, wireBasis.symm_apply_apply]
  simp only [RealInstr.apply, sign]
  split <;> ring

/-- A normalized input gives a uniform measurement report, even with reference amplitudes. -/
theorem correctedBranch_weight {Ref : Type*} [Fintype Ref] (reports : Reports)
    (ψ : Bits → Ref → ℝ) :
    (∑ m : Bits, ∑ r, (correctedBranch reports ψ m r) ^ 2) =
      (1 / 8) * ∑ m : Bits, ∑ r, (ψ m r) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a, b, c⟩ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [correctedBranch_eq, mul_pow, mul_pow, branchScale_sq, sign_sq, mul_one]

/-- The unnormalized density operator in every reported branch is exactly one eighth
of the ideal CCZ output. This law holds for arbitrary data–reference density operators. -/
theorem reportedChannel_eq {Ref : Type*} [DecidableEq Ref] [Fintype Ref]
    (reports : Reports) (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) :
    krausComplex Ref reports * ρ * (krausComplex Ref reports)ᴴ =
      (1 / 8 : ℂ) • (cczOnReferenceComplex Ref * ρ * (cczOnReferenceComplex Ref)ᴴ) := by
  rw [krausComplex_eq]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hScale : (branchScale : ℂ) * (branchScale : ℂ) = 1 / 8 := by
    rw [← Complex.ofReal_mul, ← pow_two, branchScale_sq, Complex.ofReal_div]
    norm_num
  rw [hScale]

/-- Run the injection protocol without conditioning on a report. -/
noncomputable def channel {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) : Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  ∑ reports : Reports, krausComplex Ref reports * ρ * (krausComplex Ref reports)ᴴ

/-- Section 10's channel identity after discarding the three measurement reports. -/
theorem channel_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) :
    channel ρ = cczOnReferenceComplex Ref * ρ * (cczOnReferenceComplex Ref)ᴴ := by
  simp only [channel, reportedChannel_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool]
  norm_num [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- Run one measured case on a chosen triple while all other coordinates act as a reference. -/
noncomputable def correctedBranchAt {Sites Ref : Type*} [DecidableEq Sites]
    (i : Sites) (reports : Reports) (ψ : (Sites → Bits) → Ref → ℝ)
    (x : Sites → Bits) (r : Ref) : ℝ :=
  correctedBranch reports (fun m s => ψ (Function.update x i m) s) (x i) r

theorem correctedBranchAt_eq {Sites Ref : Type*} [DecidableEq Sites]
    (i : Sites) (reports : Reports) (ψ : (Sites → Bits) → Ref → ℝ)
    (x : Sites → Bits) (r : Ref) :
    correctedBranchAt i reports ψ x r =
      branchScale * sign ((x i).1 && (x i).2.1 && (x i).2.2) * ψ x r := by
  rcases h : x i with ⟨a,b,c⟩
  simp only [correctedBranchAt, h, correctedBranch_eq]
  rw [← h, Function.update_eq_self]

/-- The corrected branches on a list of physical triples apply the corresponding transversal
product of CCZ phases. This specializes to the fourteen physical triples in the paper. -/
theorem transversal_branches_eq {Sites Ref : Type*} [DecidableEq Sites]
    (sites : List Sites) (reports : Sites → Reports) (ψ : (Sites → Bits) → Ref → ℝ)
    (x : Sites → Bits) (r : Ref) :
    sites.foldl (fun φ i => correctedBranchAt i (reports i) φ) ψ x r =
      branchScale ^ sites.length *
        (sites.map fun i => sign ((x i).1 && (x i).2.1 && (x i).2.2)).prod * ψ x r := by
  induction sites generalizing ψ with
  | nil => simp
  | cons i sites ih =>
    rw [List.foldl_cons, ih, correctedBranchAt_eq, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ]
    ring


open QAlgorithms.Complexity

private theorem hMat_eq_hadamardEntry (a b : Bool) :
    hMat a b = (hadamardEntry a b : ℂ) := by
  cases a <;> cases b <;> simp [hMat, hadamardEntry, sign,
    Complex.ofReal_inv, Complex.ofReal_neg]

/-- The Clifford circuit before the measurements, with magic wires 0–2 and data wires 3–5. -/
def beforeMeasurementCircuit : Layered 6 :=
  [[.cnot 0 3 (by decide), .cnot 1 4 (by decide)], [.h 5], [.cnot 5 2 (by decide)]]

/-- The basis formula used for the branch is the actual premeasurement Clifford evolution. -/
theorem run_beforeMeasurementCircuit {Ref : Type*} (ψ : Bits → Ref → ℝ) (z : Qubits 6) (r : Ref) :
    runLayered beforeMeasurementCircuit (fun x =>
      ((magicState (x 0, x 1, x 2) * ψ (x 3, x 4, x 5) r : ℝ) : ℂ)) z =
      (beforeMeasurement ψ (z 0, z 1, z 2) (z 3, z 4, z 5) r : ℂ) := by
  simp [beforeMeasurementCircuit, runLayered, runLayer, Instr.apply, cnotState, apply1,
    hMat_eq_hadamardEntry, beforeMeasurement, Function.update, Complex.ofReal_mul]

/-- An X measurement is the final Hadamard followed by computational-basis readout.
The component on the reported data bits equals the branch contraction. -/
theorem run_reportCircuit {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (m : Bits) (r : Ref) :
    runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun x =>
      ((magicState (x 0, x 1, x 2) * ψ (x 3, x 4, x 5) r : ℝ) : ℂ))
      ![m.1, m.2.1, m.2.2, reports.2.2, reports.2.1, reports.1] =
      (measuredBranch reports ψ m r : ℂ) := by
  let φ : QState 6 := fun x => ((magicState (x 0, x 1, x 2) * ψ (x 3, x 4, x 5) r : ℝ) : ℂ)
  change (Instr.h (5 : Fin 6)).apply (runLayered beforeMeasurementCircuit φ)
    ![m.1, m.2.1, m.2.2, reports.2.2, reports.2.1, reports.1] = _
  have hNative (x : Qubits 6) : runLayered beforeMeasurementCircuit φ x =
    (beforeMeasurement ψ (x 0, x 1, x 2) (x 3, x 4, x 5) r : ℂ) :=
    run_beforeMeasurementCircuit ψ x r
  simp only [Instr.apply, apply1, hMat_eq_hadamardEntry]
  simp_rw [hNative]
  simp [measuredBranch, Function.update, Complex.ofReal_mul]


private theorem sApply_eq {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    (Instr.s i).apply φ x = (if x i then Complex.I else 1) * φ x := by
  have hUpdate (b : Bool) (hb : x i = b) : Function.update x i b = x := by
    rw [← hb, Function.update_eq_self]
  cases hx : x i <;> simp [Instr.apply, apply1, sMat, hx, hUpdate]

private theorem xApply_eq {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    (Instr.x i).apply φ x = φ (Function.update x i (xor (x i) true)) := by
  cases hx : x i <;> simp [Instr.apply, apply1, xMat, hx]

private theorem hApply_eq {n : ℕ} (i : Fin n) (φ : QState n) (x : Qubits n) :
    (Instr.h i).apply φ x = ∑ k : Bool, (hadamardEntry (x i) k : ℂ) *
      φ (Function.update x i k) := by
  simp only [Instr.apply, apply1, hMat_eq_hadamardEntry]

/-- The controlled CZ correction is a selected CNOT between two unconditional Hadamards. -/
def controlledCZCorrection (u : Bool) : Layered 3 :=
  [[.h 1]] ++ (if u then [[.cnot 0 1 (by decide)]] else []) ++ [[.h 1]]

theorem run_controlledCZCorrection (u : Bool) (φ : QState 3) (x : Qubits 3) :
    runLayered (controlledCZCorrection u) φ x = (sign (u && x 0 && x 1) : ℂ) * φ x := by
  have hUpdate (b : Bool) (hb : x 1 = b) : Function.update x 1 b = x := by
    rw [← hb, Function.update_eq_self]
  have hSq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, invSqrtTwo_sq, Complex.ofReal_div]
    norm_num
  cases u <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [controlledCZCorrection, runLayered, runLayer, Instr.apply, apply1, cnotState,
      hMat_eq_hadamardEntry, hadamardEntry, sign, Function.update_idem,
      Function.update_self, hUpdate, h0, h1, Complex.ofReal_neg] <;>
    ring_nf <;> rw [hSq] <;> ring

/-- The first report uses two unconditional Hadamards and at most one CNOT, followed by its Z frame. -/
def xReportCircuit (u : Bool) : Layered 3 :=
  controlledCZCorrection u ++ (if u then [[.s 2], [.s 2]] else [])

/-- The middle report's CNOT and X update use different target wires. -/
def middleReportCircuit (v : Bool) : Layered 3 :=
  if v then [[.cnot 0 2 (by decide)], [.x 1]] else []

/-- The last report's CNOT and X update use different target wires. -/
def lastReportCircuit (w : Bool) : Layered 3 :=
  if w then [[.cnot 1 2 (by decide)], [.x 0]] else []

private theorem runLayered_append {n : ℕ} (a b : Layered n) (φ : QState n) :
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) := List.foldl_append ..

private theorem run_xReportCircuit {Ref : Type*} (u : Bool) (φ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (xReportCircuit u) (fun z => (φ (wireBasis z) r : ℂ)) x =
      (correctXReport u φ (wireBasis x) r : ℂ) := by
  have hWire : wireBasis x = (x 0, x 1, x 2) := rfl
  change runLayered (xReportCircuit u) (fun z => (φ (wireBasis z) r : ℂ)) x =
    (correctXReport u φ (x 0, x 1, x 2) r : ℂ)
  rw [xReportCircuit, runLayered_append]
  cases u
  · change runLayered (controlledCZCorrection false) (fun z => (φ (wireBasis z) r : ℂ)) x = _
    simp [run_controlledCZCorrection, correctXReport, sign, hWire]
  · change (Instr.s (2 : Fin 3)).apply ((Instr.s 2).apply
      (runLayered (controlledCZCorrection true) (fun z => (φ (wireBasis z) r : ℂ)))) x = _
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [sApply_eq, run_controlledCZCorrection, correctXReport, sign, h0, h1, h2,
        ← mul_assoc, Complex.I_mul_I, hWire]

private theorem run_middleReportCircuit {Ref : Type*} (v : Bool) (φ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (middleReportCircuit v) (fun z => (φ (wireBasis z) r : ℂ)) x =
      (correctMiddleReport v φ (wireBasis x) r : ℂ) := by
  have hWire (z : Qubits 3) : wireBasis z = (z 0, z 1, z 2) := rfl
  cases v
  · simp [middleReportCircuit, runLayered, correctMiddleReport, hWire]
  · change (Instr.x (1 : Fin 3)).apply ((Instr.cnot 0 2 (by decide)).apply
      (fun z => (φ (wireBasis z) r : ℂ))) x = _
    rw [xApply_eq]
    simp [Instr.apply, cnotState, correctMiddleReport, hWire, Function.update]

private theorem run_lastReportCircuit {Ref : Type*} (w : Bool) (φ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (lastReportCircuit w) (fun z => (φ (wireBasis z) r : ℂ)) x =
      (correctLastReport w φ (wireBasis x) r : ℂ) := by
  have hWire (z : Qubits 3) : wireBasis z = (z 0, z 1, z 2) := rfl
  cases w
  · simp [lastReportCircuit, runLayered, correctLastReport, hWire]
  · change (Instr.x (0 : Fin 3)).apply ((Instr.cnot 1 2 (by decide)).apply
      (fun z => (φ (wireBasis z) r : ℂ))) x = _
    rw [xApply_eq]
    simp [Instr.apply, cnotState, correctLastReport, hWire, Function.update]

/-- The report-dependent correction circuit followed by the final Hadamard. Pauli-frame
updates are represented by their logical X and Z actions. -/
def correctionCircuit (reports : Reports) : Layered 3 :=
  xReportCircuit reports.1 ++ middleReportCircuit reports.2.1 ++
    lastReportCircuit reports.2.2 ++ [[.h 2]]

/-- The native Clifford correction circuit is the corrected branch map of Section 10. -/
theorem run_correctionCircuit {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    runLayered (correctionCircuit reports) (fun z => (measuredBranch reports ψ (wireBasis z) r : ℂ)) x =
      (correctedBranch reports ψ (wireBasis x) r : ℂ) := by
  have hX (φ : Bits → Ref → ℝ) :
      runLayered (xReportCircuit reports.1) (fun z => (φ (wireBasis z) r : ℂ)) =
        fun z => (correctXReport reports.1 φ (wireBasis z) r : ℂ) :=
    funext fun z => run_xReportCircuit reports.1 φ z r
  have hMiddle (φ : Bits → Ref → ℝ) :
      runLayered (middleReportCircuit reports.2.1) (fun z => (φ (wireBasis z) r : ℂ)) =
        fun z => (correctMiddleReport reports.2.1 φ (wireBasis z) r : ℂ) :=
    funext fun z => run_middleReportCircuit reports.2.1 φ z r
  have hLast (φ : Bits → Ref → ℝ) :
      runLayered (lastReportCircuit reports.2.2) (fun z => (φ (wireBasis z) r : ℂ)) =
        fun z => (correctLastReport reports.2.2 φ (wireBasis z) r : ℂ) :=
    funext fun z => run_lastReportCircuit reports.2.2 φ z r
  simp only [correctionCircuit, runLayered_append, hX, hMiddle, hLast]
  change (Instr.h (2 : Fin 3)).apply
      (fun z => (correctedBeforeHadamard reports ψ (wireBasis z) r : ℂ)) x = _
  have hWire (z : Qubits 3) : wireBasis z = (z 0, z 1, z 2) := rfl
  simp [hApply_eq, correctedBranch, hWire, Function.update, Complex.ofReal_mul]

/-- The reported branch of the full native plaintext circuit, including gate-by-gate
corrections, is the same subnormalized CCZ output for every report. -/
theorem run_reported_injectionCircuit {Ref : Type*} (reports : Reports)
    (ψ : Bits → Ref → ℝ) (x : Qubits 3) (r : Ref) :
    runLayered (correctionCircuit reports) (fun z =>
      runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun y =>
        ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ))
        ![z 0, z 1, z 2, reports.2.2, reports.2.1, reports.1]) x =
      ((branchScale * sign (x 0 && x 1 && x 2) * ψ (x 0, x 1, x 2) r : ℝ) : ℂ) := by
  have hRead (z : Qubits 3) :
      runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun y =>
        ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ))
        ![z 0, z 1, z 2, reports.2.2, reports.2.1, reports.1] =
      (measuredBranch reports ψ (wireBasis z) r : ℂ) :=
    run_reportCircuit reports ψ (z 0, z 1, z 2) r
  simp_rw [hRead]
  rw [run_correctionCircuit]
  change ((correctedBranch reports ψ (x 0, x 1, x 2) r : ℝ) : ℂ) = _
  rw [correctedBranch_eq]

end QSampVerif.CCZInjection
