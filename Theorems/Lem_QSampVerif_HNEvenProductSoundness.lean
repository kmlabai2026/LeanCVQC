import Theorems.Lem_QSampVerif_HNLargeParitySoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def productSign (a : Qubits 9) : Bool := (hammingWeight a / 2) % 2 == 1

theorem sumBool_toNat_modTwo {A : Type*} (s : Finset A) (f : A → Bool) :
    (∑ i ∈ s, f i).toNat = (∑ i ∈ s, (f i).toNat) % 2 := by
  classical
  have hAdd (x y : Bool) : (x + y).toNat = (x.toNat + y.toNat) % 2 := by cases x <;> cases y <;> decide
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hAdd, ih]
    rw [Nat.add_mod (f i).toNat (∑ j ∈ s, (f j).toNat) 2]
    have hx : (f i).toNat % 2 = (f i).toNat := by cases f i <;> decide
    simp only [Nat.add_mod_mod, hx]

theorem dotBits_self_toNat {k : ℕ} (a : Qubits k) :
    (dotBits a a).toNat = hammingWeight a % 2 := by
  have hWeight : (∑ i, (a i).toNat) = hammingWeight a := by
    rw [show (fun i => (a i).toNat) = (fun i => if a i = true then 1 else 0) from by
      funext i
      cases a i <;> rfl]
    exact Finset.sum_boole _ _
  simp only [dotBits, Bool.and_self, sumBool_toNat_modTwo, hWeight]

theorem evenMask_onto {k : ℕ} (a : Qubits (k + 1)) (h : dotBits a a = false) :
    ∃ s : Qubits k, evenMask s = a := by
  let s := Fin.init a
  have hSum : dotBits s s + a (Fin.last k) = false := by
    simp only [dotBits, Fin.sum_univ_castSucc, Bool.and_self] at h
    simpa only [s, Fin.init, dotBits, Bool.and_self] using h
  have hSame (u v : Bool) (h : u + v = false) : u = v := by
    cases u <;> cases v <;> simp_all
  exact ⟨s, by unfold evenMask; rw [hSame _ _ hSum]; exact Fin.snoc_init_self a⟩

private def productTrial (x z y : Axis) (a : Qubits 9) (j : Fin 3) : Trial 9 :=
  productRelation x z y a (j != 2) (j == 1)

private def productExpected (a : Qubits 9) (j : Fin 3) (r : Str) : Bool :=
  if j = 0 then r.getD 0 false else if j = 1 then r.getD 1 false else
    xor (xor (r.getD 0 false) (r.getD 1 false)) (productSign a)

private theorem productTrial_first (x z y : Axis) (a : Qubits 9) (j : Fin 3) :
    (productTrial x z y a j).first = (productTrial x z y a 0).first := by
  fin_cases j <;> rfl

private theorem productTrial_second (x z y : Axis) (a : Qubits 9) (j : Fin 3) :
    (productTrial x z y a j).second = .basis (.pure (![x, z, y] j)) := by
  fin_cases j <;> rfl

private theorem productTrial_report_check (x z y : Axis) (a : Qubits 9) (j : Fin 3) (lab raw : Str)
    (h : (productTrial x z y a j).acceptsReport lab raw = true) :
    dotBits (fun i => raw.getD i.val false) a = productExpected a j lab := by
  let d := dotBits (fun i : Fin 9 => (raw.take 9).getD i.val false) a
  have hd : d = dotBits (fun i => raw.getD i.val false) a := by
    unfold d
    rw [show (fun i : Fin 9 => (raw.take 9).getD i.val false) = (fun i => raw.getD i.val false) from
      funext (fun i => reportPrefix_getD raw i.val 9 i.isLt)]
  rw [← hd]
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have hc := h.2
  have hLab₀ := reportPrefix_getD lab 0 2 (by decide)
  have hLab₁ := reportPrefix_getD lab 1 2 (by decide)
  fin_cases j
  · have hh := (beq_iff_eq.mp (show ((lab.take 2).getD 0 false == d) = true from hc)).symm
    rwa [hLab₀] at hh
  · have hh := (beq_iff_eq.mp (show ((lab.take 2).getD 1 false == d) = true from hc)).symm
    rwa [hLab₁] at hh
  · have hp : xor d (productSign a) = xor ((lab.take 2).getD 0 false) ((lab.take 2).getD 1 false) := beq_iff_eq.mp hc
    rw [hLab₀, hLab₁] at hp
    have hSolve (u v t : Bool) (h : xor u t = v) : u = xor v t := by
      cases u <;> cases v <;> cases t <;> simp_all
    exact hSolve _ _ _ hp

/-- The three literal comparisons of Protocol 8 bound the signed product
of the two complete-report observables on any framed source question. -/
theorem evenProduct_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (x z y : Axis) (a : Qubits 9)
    (hLoss : ∀ j, let ψ := runLayered prep (zeroState n)
      bornWeight ψ - ((productTrial x z y a j).questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η) :
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B x a * pauliBasisMatrix B z a - answerSign (productSign a) • pauliBasisMatrix B y a) ≤
      48 * ε + 4 * η := by
  let T := productTrial x z y a
  let A : Fin 3 → Axis := ![x, z, y]
  let d := productSign a
  let c := (T 0).first
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (c.fixedCode ℓ) ψ
  let lab (r : R) := decodedLabel S κ L ℓ r (c.fixedCode ℓ) decode
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let U (j : Fin 3) := pauliBasisMatrix B (A j) a
  let miss (j : Fin 3) (r : R) := bornWeight ((1 - B.responseEffect (T j).second.code
    (fun v => decide (read v = productExpected a j (lab r)))) *ᵥ φ r)
  have hc : c.jointSize ≤ 3 := by change 2 ≤ 3; decide
  have hLen : (c.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length c hc
  have hMiss (j : Fin 3) : (∑ r, miss j r) ≤ ε := by
    let err (t : Question 9) : ℝ :=
      let w := (t.fixedCode ℓ).length
      ∑ r : CompiledCHSHRecord S κ L w first.outW.length,
        bornWeight ((1 - B.responseEffect (T j).second.code
          (fun v => decide (read v = productExpected a j (decodedLabel S κ L w r (t.fixedCode ℓ) decode)))) *ᵥ
          compiledCHSHFirstState S κ L w first (t.fixedCode ℓ) ψ r)
    have h := fixedTrial_mismatch_defect_le (T j) S κ L ℓ first B ψ decode
      (fun s t => decide (read t = productExpected a j s))
      (fun s t h => decide_eq_true ((reportMask_parity_eq_dot a t hOut).trans (productTrial_report_check x z y a j s t h)))
    change err (T j).first ≤ _ at h
    rw [show (T j).first = c from productTrial_first x z y a j] at h
    unfold err at h
    rw [hLen] at h
    exact h.trans (hLoss j)
  have hEigen (j : Fin 3) (r : R) :
      bornWeight (U j *ᵥ φ r - answerSign (productExpected a j (lab r)) • φ r) = 4 * miss j r := by
    unfold miss
    rw [productTrial_second]
    exact B.responseSign_bit_branch_defect _ _ _ _
  let M := U 0 * U 1 - answerSign d • U 2
  have hLocal (r : R) : bornWeight (M *ᵥ φ r) ≤ 16 * (miss 0 r + miss 1 r + miss 2 r) := by
    let p (j : Fin 3) := productExpected a j (lab r)
    have hParity : xor (xor (p 0) (p 1)) (p 2) = d := by
      change xor (xor ((lab r).getD 0 false) ((lab r).getD 1 false))
        (xor (xor ((lab r).getD 0 false) ((lab r).getD 1 false)) d) = d
      cases d <;> cases (lab r).getD 0 false <;> cases (lab r).getD 1 false <;> rfl
    have h := signedConstraint_branch (U 0) (U 1) (U 2) (pauliBasisMatrix_isometry _ _ _) _ _ _ _ hParity (φ r)
    change bornWeight (M *ᵥ φ r) ≤ _ at h
    dsimp only [p] at h
    rw [hEigen, hEigen, hEigen] at h
    linarith
  have hAll : sourceQuestionError S κ L first prep c M ≤ 48 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hLocal r
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight (M *ᵥ φ r)) ≤ _
    linarith [hMiss 0, hMiss 1, hMiss 2]
  let W (j : Fin 3) := pauliBasisWord B (A j) a
  let u := W 1 ++ W 0
  let v := W 2 ++ if d then nativeNegation wire else []
  have hApp (t s : Layered n) (f : QState n) : runLayered (t ++ s) f = runLayered s (runLayered t f) :=
    List.foldl_append
  have hW (j : Fin 3) (f : QState n) : runLayered (W j) f = U j *ᵥ f := pauliBasisWord_run _ _ _ _
  have hRun (f : QState n) : runLayered u f - runLayered v f = M *ᵥ f := by
    simp only [u, v, M, hApp, hW, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    cases h : d
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hSize : numInstr u + numInstr v ≤ largeParityGateBudget B := by
    have hWSize (j : Fin 3) : numInstr (W j) ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length :=
      pauliBasisWord_numInstr_le _ _ _
    have h₀ := hWSize 0
    have h₁ := hWSize 1
    have h₂ := hWSize 2
    have hn : numInstr (if d then nativeNegation wire else []) ≤ 6 := by cases d <;> simp [numInstr, nativeNegation]
    have hAppN (t s : Layered n) : numInstr (t ++ s) = numInstr t + numInstr s := by simp [numInstr]
    simp only [u, v, hAppN, largeParityGateBudget, magicSquareGateBudget]
    omega
  let pair : Bool → Question 9 := fun b => if b then c else q
  have hPair (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hHide' := hHide pair hPair u v hSize
  have hError (t : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (t.fixedCode ℓ) =
      sourceQuestionError S κ L first prep t M := by
    simp only [framedDifferenceMass_eq, hRun, sourceQuestionError]
    rfl
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v (c.fixedCode ℓ)| ≤ 4 * η at hHide'
  rw [hError, hError] at hHide'
  change sourceQuestionError S κ L first prep q M ≤ _
  linarith [(abs_le.mp hHide').2]

/-- Both even product families are certified by the original sampled score. -/
theorem evenProduct_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (a : Qubits 9) (hEven : dotBits a a = false) :
    let x := if group then G else X
    let y := if group then F else Y
    sourceQuestionError S κ L first prep q
      (pauliBasisMatrix B x a * pauliBasisMatrix B Z a - answerSign (productSign a) • pauliBasisMatrix B y a) ≤
      48 * sourceLocalLoss bits ε η + 4 * η := by
  obtain ⟨s, hs⟩ := evenMask_onto a hEven
  subst a
  apply evenProduct_error_of_hiding S κ L first B prep decode (sourceLocalLoss bits ε η) η wire hOut q hFit
    (if group then G else X) Z (if group then F else Y) (evenMask s) _ hHide
  intro j
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  obtain ⟨c, hc, he⟩ := sourceTrial_evenProduct (sampleSourceCoins 0 (fun i => i.elim0)) group s (j != 2) (j == 1)
    false false
  exact ⟨c, by rw [hc]; decide, by simpa only [wrapConsistency, if_false, Bool.false_eq_true, productTrial] using he⟩

end QSampVerif.HNTest
