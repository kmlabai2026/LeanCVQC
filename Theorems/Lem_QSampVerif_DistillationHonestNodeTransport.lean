import Theorems.Lem_QSampVerif_DistillationPhysicalOuterStep
import Theorems.Lem_QSampVerif_GadgetPhysicalMeasurement
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev WMat (n : ℕ) := Matrix (Word n) (Word n) ℂ

private def ordinaryControlEquiv (n : ℕ) : Equiv.Perm (Copies n) where
  toFun := transversalBackward
  invFun := propagateXLabels
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp [show (2 : ZMod 2) = 0 by decide]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp [show (2 : ZMod 2) = 0 by decide]

private theorem wordHadamard_adjoint (n : ℕ) : (wordHadamard n)ᴴ = wordHadamard n := by
  ext x y
  change star (plusTrapAmplitude n * PauliBinary.sign (y ⬝ᵥ x)) =
    plusTrapAmplitude n * PauliBinary.sign (x ⬝ᵥ y)
  rw [dotProduct_comm y x, star_mul]
  obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x ⬝ᵥ y)
  all_goals simp [h, plusTrapAmplitude]

private theorem measurementBank_adjoint {n : ℕ} (A : Fin 4 → WMat n) :
    (measurementBank A)ᴴ = measurementBank fun j => (A j)ᴴ := by
  ext x y
  change star (∏ j, A j (y j) (x j)) = ∏ j, star (A j (y j) (x j))
  exact map_prod (starRingEnd ℂ) _ _

private theorem measurementBank_id {n : ℕ} :
    measurementBank (fun _ : Fin 4 => (1 : WMat n)) = 1 := by
  ext x y
  change (∏ j : Fin 4, (1 : WMat n) (x j) (y j)) = (1 : Matrix (Copies n) (Copies n) ℂ) x y
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ]
  exact if_congr (show (∀ j, True → x j = y j) ↔ x = y from
    ⟨fun h => funext fun j => h j trivial, fun h j _ => congrFun h j⟩) rfl rfl

private noncomputable def commonMeasurement (n : ℕ) : Matrix (Copies n) (Copies n) ℂ :=
  measurementBank ![1, 1, wordHadamard n, 1]

private theorem commonMeasurement_isometry (n : ℕ) :
    (commonMeasurement n)ᴴ * commonMeasurement n = 1 := by
  unfold commonMeasurement
  rw [measurementBank_adjoint, measurementBank_mul, ← measurementBank_id]
  congr 1
  funext j
  fin_cases j <;> simp [wordHadamard_adjoint, wordHadamard_sq]

private noncomputable def commonNodeBank (n : ℕ) : Matrix (Copies n) (Copies n) ℂ :=
  commonMeasurement n * (ordinaryControlEquiv n).permMatrix ℂ

private theorem commonNodeBank_isometry (n : ℕ) :
    (commonNodeBank n)ᴴ * commonNodeBank n = 1 := by
  let C := (ordinaryControlEquiv n).permMatrix ℂ
  change (commonMeasurement n * C)ᴴ * (commonMeasurement n * C) = _
  calc
    _ = Cᴴ * ((commonMeasurement n)ᴴ * commonMeasurement n) * C := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [commonMeasurement_isometry, Matrix.mul_one]
      change ((ordinaryControlEquiv n).permMatrix ℂ)ᴴ * (ordinaryControlEquiv n).permMatrix ℂ = _
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private theorem trapJoin_inverse {n : ℕ} (x : Word (3 * n)) : trapJoin (trapBlock x) = x := by
  funext i
  change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
  rw [Equiv.apply_symm_apply]

/-- Exact basis split of the three measured copies, survivor, and arbitrary
spectator system for one ordinary CSS-frame node. -/
def commonNodeCoordinates (n : ℕ) (S : Type*) : Word (3 * n) × (Word n × S) ≃ Copies n × S where
  toFun x := (Fin.cons x.2.1 (trapBlock x.1), x.2.2)
  invFun x := (trapJoin (Fin.tail x.1), (x.1 0, x.2))
  left_inv x := by
    apply Prod.ext
    · exact trapJoin_inverse x.1
    · rfl
  right_inv x := by
    apply Prod.ext
    · change Fin.cons (x.1 0) (trapBlock (trapJoin (Fin.tail x.1))) = x.1
      have h : trapBlock (trapJoin (Fin.tail x.1)) = Fin.tail x.1 :=
        funext (trapBlock_trapJoin (Fin.tail x.1))
      rw [h, Fin.cons_self_tail]
    · rfl

/-- Honest CNOTs and physical basis changes before projection, in measured-word
first order. This matrix acts trivially on the entire spectator register. -/
noncomputable def commonNodeTransport (n : ℕ) (S : Type*) [DecidableEq S] :
    Matrix (Word (3 * n) × (Word n × S)) (Copies n × S) ℂ :=
  (commonNodeBank n ⊗ₖ (1 : Matrix S S ℂ)).submatrix (commonNodeCoordinates n S) id

theorem commonNodeTransport_isometry (n : ℕ) (S : Type*) [DecidableEq S] [Fintype S] :
    (commonNodeTransport n S)ᴴ * commonNodeTransport n S = 1 := by
  let A := commonNodeBank n ⊗ₖ (1 : Matrix S S ℂ)
  let e := commonNodeCoordinates n S
  change (A.submatrix e id)ᴴ * A.submatrix e id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ id e id]
  dsimp only [A]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    commonNodeBank_isometry, Matrix.one_mul, Matrix.one_kronecker_one]
  rfl

/-- The honest matrix evaluates to the raw physical CSS measurement amplitude
even when the four active copies are entangled with the untouched system. -/
theorem commonNodeTransport_apply {n : ℕ} {S : Type*} [DecidableEq S] [Fintype S]
    (ψ : Copies n × S → ℂ) (r : Word (3 * n)) (u : Word n) (s : S) :
    (commonNodeTransport n S *ᵥ ψ) (r, (u, s)) =
      rawCSSBasis (fun x => ψ (transversalBackward x, s)) u (trapBlock r) := by
  change (∑ x : Copies n × S, commonNodeBank n (Fin.cons u (trapBlock r)) x.1 *
      ((1 : Matrix S S ℂ) s x.2) * ψ x) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq]
  change (commonNodeBank n *ᵥ (fun x => ψ (x, s))) (Fin.cons u (trapBlock r)) = _
  unfold commonNodeBank
  rw [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  exact measurementBank_second_report _ u (trapBlock r)

/-- Extract the consumed pad coordinates in the actual Z/X/Z word basis. -/
def commonMeasuredKey {n : ℕ} (k : Copies n × Copies n) : Key (3 * n) :=
  (trapJoin ![k.1 1, k.2 2, k.1 3], trapJoin ![k.2 1, k.1 2, k.2 3])

private theorem rawCSSBasis_scale {n : ℕ} (ψ : Copies n → ℂ) (c : ℂ)
    (u : Word n) (r : Fin 3 → Word n) :
    rawCSSBasis (fun x => c * ψ x) u r = c * rawCSSBasis ψ u r := by
  unfold rawCSSBasis binaryWalsh
  have h (x : Word n) :
      PauliBinary.sign (r 1 ⬝ᵥ x) * (c * ψ (Fin.cons u (Function.update r 1 x))) =
        c * (PauliBinary.sign (r 1 ⬝ᵥ x) * ψ (Fin.cons u (Function.update r 1 x))) := by ring
  simp only [h, ← Finset.mul_sum]
  ring

/-- The full incoming pad separates into the outgoing uniform live pad and
the actual measured-basis word pad. The scalar is precisely the Hadamard
conjugation sign due to the fixed order of the two Pauli factors. -/
theorem rawCSSBasis_full_pad {n : ℕ} (k : Copies n × Copies n) (ψ : Copies n → ℂ)
    (u : Word n) (r : Fin 3 → Word n) :
    let q := commonMeasuredKey k
    rawCSSBasis (pauliCopies k.1 k.2 ψ) u r =
      measuredPauliFrameSign q *
        (PauliBinary.sign (q.2 ⬝ᵥ (trapJoin r + q.1)) *
          (PauliBinary.sign (k.2 0 ⬝ᵥ (u + k.1 0)) *
            rawCSSBasis ψ (u + k.1 0) (trapBlock (trapJoin r + q.1)))) := by
  dsimp only
  let q := commonMeasuredKey k
  let P := measuredPaulisOfReport q
  let c := PauliBinary.sign (k.2 0 ⬝ᵥ (u + k.1 0))
  have hx : P.x = Fin.cons 0 (Fin.tail k.1) := by
    funext j
    fin_cases j <;> simp [P, q, commonMeasuredKey, measuredPaulisOfReport, Fin.tail]
    all_goals rfl
  have hz : P.z = Fin.cons 0 (Fin.tail k.2) := by
    funext j
    fin_cases j <;> simp [P, q, commonMeasuredKey, measuredPaulisOfReport, Fin.tail]
    all_goals rfl
  have hInput (y : Word n) :
      pauliCopies k.1 k.2 ψ (Fin.cons u (Function.update r 1 y)) =
        c * pauliCopies P.x P.z ψ (Fin.cons (u + k.1 0) (Function.update r 1 y)) := by
    have hShift : Fin.cons u (Function.update r 1 y) + k.1 =
        Fin.cons (u + k.1 0) (Function.update r 1 y) + P.x := by
      rw [hx]
      funext j
      refine Fin.cases ?_ (fun a => ?_) j
      · simp only [Pi.add_apply, Fin.cons_zero, add_zero]
      · rfl
    have hAt (j : Fin 4) :
        (Fin.cons u (Function.update r 1 y) : Copies n) j + k.1 j =
          (Fin.cons (u + k.1 0) (Function.update r 1 y) : Copies n) j + P.x j :=
      congrFun hShift j
    let x := Fin.cons (u + k.1 0) (Function.update r 1 y) + P.x
    have h0 : x 0 = u + k.1 0 := by
      simp only [x, Pi.add_apply, Fin.cons_zero, P.x_survivor, add_zero]
    have hzTail (i : Fin 3) : P.z i.succ = k.2 i.succ := by rw [hz]; rfl
    have hProd : (∏ j : Fin 4, PauliBinary.sign (k.2 j ⬝ᵥ x j)) =
        c * ∏ j : Fin 4, PauliBinary.sign (P.z j ⬝ᵥ x j) := by
      rw [Fin.prod_univ_succ (fun j : Fin 4 => PauliBinary.sign (k.2 j ⬝ᵥ x j)),
        Fin.prod_univ_succ (fun j : Fin 4 => PauliBinary.sign (P.z j ⬝ᵥ x j))]
      simp only [h0, P.z_survivor, zero_dotProduct, PauliBinary.sign_zero, one_mul, hzTail, c]
    simp only [pauliCopies, hAt, hShift]
    change (∏ j : Fin 4, PauliBinary.sign (k.2 j ⬝ᵥ x j)) * ψ x =
      c * ((∏ j : Fin 4, PauliBinary.sign (P.z j ⬝ᵥ x j)) * ψ x)
    rw [hProd, mul_assoc]
  change binaryWalsh (fun y => pauliCopies k.1 k.2 ψ (Fin.cons u (Function.update r 1 y))) (r 1) = _
  simp_rw [hInput]
  have hW :
      binaryWalsh (fun y => c * pauliCopies P.x P.z ψ (Fin.cons (u + k.1 0) (Function.update r 1 y))) (r 1) =
        c * rawCSSBasis (pauliCopies P.x P.z ψ) (u + k.1 0) r :=
    rawCSSBasis_scale (pauliCopies P.x P.z ψ) c (u + k.1 0) r
  rw [hW, rawCSSBasis_measuredPauli q]
  dsimp only [c, q]
  ring

/-- The actual honest matrix proves the preparation condition for a full
physical input pad, up to the explicit harmless Pauli-order sign. -/
theorem commonNodeTransport_padded {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (children : Fin 4 → Word n → ℂ) (aux : S → ℂ) (k : Copies n × Copies n) :
    let k' := distillationPadUpdate n k
    let p := (k'.1 0, k'.2 0)
    let q := commonMeasuredKey k'
    let plain := fun x : Copies n => ∏ j : Fin 4, children j (x j)
    let input := fun x : Copies n × S => pauliCopies k.1 k.2 plain x.1 * aux x.2
    commonNodeTransport n S *ᵥ input =
      measuredPauliFrameSign q • measuredBasisPad q (preparedPaddedCSSNode children aux p) := by
  dsimp only
  funext x
  obtain ⟨y, u, a⟩ := x
  rw [commonNodeTransport_apply]
  let plain := fun x : Copies n => ∏ j : Fin 4, children j (x j)
  let k' := distillationPadUpdate n k
  let p : Key n := (k'.1 0, k'.2 0)
  let q := commonMeasuredKey k'
  have he : (fun z : Copies n => pauliCopies k.1 k.2 plain (transversalBackward z) * aux a) =
      fun z : Copies n => aux a * pauliCopies k'.1 k'.2 (plain ∘ transversalBackward) z := by
    funext z
    rw [mul_comm]
    exact congrArg (aux a * ·) (congrFun (pauliCopies_distillationPadUpdate k plain) z)
  rw [he, rawCSSBasis_scale, rawCSSBasis_full_pad k']
  change _ = measuredPauliFrameSign q *
    (PauliBinary.sign (q.2 ⬝ᵥ (y + q.1)) *
      (PauliBinary.sign (p.2 ⬝ᵥ (u + p.1)) *
        (rawCSSBasis (plain ∘ transversalBackward) (u + p.1) (trapBlock (y + q.1)) * aux a)))
  rw [trapJoin_inverse]
  ring

private def splitUpdatedCommonNodeKey (n : ℕ) : (Copies n × Copies n) ≃ Key n × Key (3 * n) where
  toFun k := ((k.1 0, k.2 0), commonMeasuredKey k)
  invFun p :=
    let P := measuredPaulisOfReport p.2
    (Fin.cons p.1.1 (Fin.tail P.x), Fin.cons p.1.2 (Fin.tail P.z))
  left_inv k := by
    apply Prod.ext <;> funext j <;> fin_cases j
    all_goals simp [commonMeasuredKey, measuredPaulisOfReport]
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change trapJoin ![trapBlock p.2.1 0, trapBlock p.2.1 1, trapBlock p.2.1 2] = p.2.1
        have he : (![trapBlock p.2.1 0, trapBlock p.2.1 1, trapBlock p.2.1 2] : Fin 3 → Word n) =
            trapBlock p.2.1 := by funext j; fin_cases j <;> rfl
        rw [he, trapJoin_inverse]
      · change trapJoin ![trapBlock p.2.2 0, trapBlock p.2.2 1, trapBlock p.2.2 2] = p.2.2
        have he : (![trapBlock p.2.2 0, trapBlock p.2.2 1, trapBlock p.2.2 2] : Fin 3 → Word n) =
            trapBlock p.2.2 := by funext j; fin_cases j <;> rfl
        rw [he, trapJoin_inverse]

/-- The original four independently uniform pads are equivalent to the live
and consumed measurement-basis pads that actually reach the node. -/
def commonNodeKeySplit (n : ℕ) : (Copies n × Copies n) ≃ Key n × Key (3 * n) :=
  (distillationPadUpdate n).trans (splitUpdatedCommonNodeKey n)

/-- Original four-copy physical input with its individually applied leaf or
child pads. The spectator amplitudes are carried unchanged. -/
def commonNodePhysicalSeed {n : ℕ} {S : Type*} (children : Fin 4 → Word n → ℂ)
    (aux : S → ℂ) (k : Copies n × Copies n) : Copies n × S → ℂ :=
  fun x => pauliCopies k.1 k.2 (fun y => ∏ j : Fin 4, children j (y j)) x.1 * aux x.2

theorem commonNodeTransport_splitPad {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (children : Fin 4 → Word n → ℂ) (aux : S → ℂ) (p : Key n) (q : Key (3 * n)) :
    commonNodeTransport n S *ᵥ commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p, q)) =
      measuredPauliFrameSign q • measuredBasisPad q (preparedPaddedCSSNode children aux p) := by
  let k := (commonNodeKeySplit n).symm (p, q)
  have ht := commonNodeTransport_padded children aux k
  change commonNodeTransport n S *ᵥ commonNodePhysicalSeed children aux k =
    measuredPauliFrameSign (commonNodeKeySplit n k).2 •
      measuredBasisPad (commonNodeKeySplit n k).2 (preparedPaddedCSSNode children aux (commonNodeKeySplit n k).1) at ht
  rw [show commonNodeKeySplit n k = (p, q) from (commonNodeKeySplit n).apply_symm_apply (p, q)] at ht
  exact ht

open Classical in
/-- Actual common-frame round. No pad-transport hypothesis is needed. The
original four independent pads are reconstructed from the selected live pad
and the independently averaged consumed pad. -/
theorem commonNodePhysical_framed_twirl {n : ℕ} {R S B : Type*} [Fintype S]
    (G : Matrix (Copies n × S) (Copies n × S) ℂ)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : Key n) (report : R) (r : Fin 3 → Word n)
    (hAccept : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let W := commonNodeTransport n S
    let J := M * (W * G * Wᴴ)
    (Fintype.card (Key (3 * n)) : ℂ)⁻¹ • (∑ pad : Key (3 * n),
      amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report
        (commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p, pad))))) =
      ∑ q : Key (3 * n), amplitudeDensity
        (framedNodeResidual bad J q report *ᵥ rootPad p (fun x : Word n × S =>
          framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  dsimp only
  let W := commonNodeTransport n S
  let input := fun pad => commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p, pad))
  let seed := fun pad => measuredPauliFrameSign pad • input pad
  have hPrep (pad : Key (3 * n)) : W *ᵥ seed pad = measuredBasisPad pad (preparedPaddedCSSNode children aux p) := by
    change W *ᵥ (measuredPauliFrameSign pad • input pad) = _
    rw [Matrix.mulVec_smul, show W *ᵥ input pad =
      measuredPauliFrameSign pad • measuredBasisPad pad (preparedPaddedCSSNode children aux p) from
        commonNodeTransport_splitPad children aux p pad, smul_smul]
    unfold measuredPauliFrameSign
    rw [← PauliBinary.sign_add, (by decide : ∀ c : ZMod 2, c + c = 0), PauliBinary.sign_zero, one_smul]
  have he := physicalCSSNodeRead_framed_twirl W (commonNodeTransport_isometry n S) G M V s hs bad
    children hClean aux p report r seed hPrep hAccept
  have hf (pad : Key (3 * n)) : amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report (seed pad)) =
      amplitudeDensity (physicalNodeRead W G M (trapJoin r) pad report (input pad)) := by
    have hvec : physicalNodeRead W G M (trapJoin r) pad report (seed pad) =
        measuredPauliFrameSign pad • physicalNodeRead W G M (trapJoin r) pad report (input pad) := by
      funext b
      unfold physicalNodeRead
      simp only [seed, Matrix.mulVec_smul, Pi.smul_apply]
    rw [hvec, measuredPauliFrameSign, amplitudeDensity_sign]
  dsimp only at he
  simpa only [hf] using he

end QSampVerif.Distillation
