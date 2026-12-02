import Theorems.Lem_QSampVerif_TrapCodeHomomorphism

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

private theorem double_zero (x : ZMod 2) : x + x = 0 := by decide +revert

private theorem word_add_self {ι : Type*} (x : BinaryWord ι) : x + x = 0 :=
  funext fun i => double_zero (x i)

/-- Basis changes apply a product of one-qubit Hadamards, expressed as the binary Fourier sum. -/
noncomputable def fourier {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) (k : BinaryWord ι) (r : Ref) : ℂ :=
  plusTrapScale ι * ∑ w, sign (k ⬝ᵥ w) * ψ w r

def unpadEquiv {ι : Type*} (π : Equiv.Perm ι) (x : BinaryWord ι) :
    BinaryWord ι ≃ BinaryWord ι where
  toFun w := (w + x) ∘ π
  invFun v := v ∘ π.symm + x
  left_inv w := by
    have hComp : ((w + x) ∘ π) ∘ π.symm = w + x := by
      funext i
      simp
    change (((w + x) ∘ π) ∘ π.symm) + x = w
    rw [hComp, add_assoc, word_add_self, add_zero]
  right_inv v := by
    change ((v ∘ π.symm + x) + x) ∘ π = v
    rw [add_assoc, word_add_self, add_zero]
    funext i
    simp

private theorem dotProduct_permute {ι : Type*} [Fintype ι] (π : Equiv.Perm ι)
    (a b : BinaryWord ι) : (a ∘ π) ⬝ᵥ (b ∘ π) = a ⬝ᵥ b :=
  Equiv.sum_comp π (fun i => a i * b i)

/-- A raw X-basis report is decoded by removing the Z mask and undoing the wire permutation. -/
def rawXIndex {ι : Type*} (π : Equiv.Perm ι) (p : Pad ι) (a : BinaryWord ι) : BinaryWord ι :=
  (a + p.z) ∘ π

/-- The Fourier amplitude of a padded ciphertext is the unpadded X report amplitude times the
global sign from the ciphertext X mask. The formula preserves arbitrary reference amplitudes. -/
theorem fourier_encrypt {ι Ref : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (p : Pad ι) (ψ : BinaryWord ι → Ref → ℂ) (a : BinaryWord ι) (r : Ref) :
    fourier (encrypt π p ψ) a r =
      sign (a ⬝ᵥ p.x) * fourier ψ (rawXIndex π p a) r := by
  unfold fourier
  rw [mul_left_comm (sign (a ⬝ᵥ p.x))]
  apply congrArg (plusTrapScale ι * ·)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (unpadEquiv π p.x) _ _ ?_
  intro w
  change sign (a ⬝ᵥ w) * (sign (p.z ⬝ᵥ (w + p.x)) * ψ ((w + p.x) ∘ π) r) =
    sign (a ⬝ᵥ p.x) * (sign (((a + p.z) ∘ π) ⬝ᵥ ((w + p.x) ∘ π)) * ψ ((w + p.x) ∘ π) r)
  rw [dotProduct_permute, ← mul_assoc, ← mul_assoc, ← sign_add, ← sign_add]
  congr 2
  calc
    _ = a ⬝ᵥ w + p.z ⬝ᵥ (w + p.x) + ((a ⬝ᵥ p.x) + (a ⬝ᵥ p.x)) := by
      rw [double_zero, add_zero]
    _ = _ := by simp only [add_dotProduct, dotProduct_add]; abel


noncomputable local instance {n : ℕ} (C : Submodule (ZMod 2) (BinaryWord (Fin n))) :
    Fintype C := Fintype.ofFinite _

/-- Summing a binary character over a code gives zero off its orthogonal space. -/
theorem character_sum {n : ℕ} (C : Submodule (ZMod 2) (BinaryWord (Fin n)))
    (x : BinaryWord (Fin n)) :
    (∑ c : C, sign ((c : BinaryWord (Fin n)) ⬝ᵥ x)) =
      if x ∈ binDual C then (Fintype.card C : ℂ) else 0 := by
  classical
  by_cases hx : x ∈ binDual C
  · rw [if_pos hx]
    have hTerm (c : C) : sign ((c : BinaryWord (Fin n)) ⬝ᵥ x) = 1 := by
      have hc : ∀ w ∈ C, w ⬝ᵥ x = 0 := hx
      rw [hc c c.property, sign_zero]
    simp only [hTerm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_univ]
  · rw [if_neg hx]
    change ¬ ∀ w ∈ C, w ⬝ᵥ x = 0 at hx
    push Not at hx
    obtain ⟨u, hu, hDot⟩ := hx
    have hBit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    have hOne : u ⬝ᵥ x = 1 := (hBit _).resolve_left hDot
    let e : C ≃ C := Equiv.addRight ⟨u, hu⟩
    let f (c : C) := sign ((c : BinaryWord (Fin n)) ⬝ᵥ x)
    have hNeg (c : C) : f (e c) = -f c := by
      change sign (((c : BinaryWord (Fin n)) + u) ⬝ᵥ x) = - _
      rw [add_dotProduct, sign_add, hOne, sign_one, mul_neg_one]
    have hSum := Equiv.sum_comp e f
    simp only [hNeg, Finset.sum_neg_distrib] at hSum
    change (∑ c, f c) = 0
    have hTwo : (2 : ℂ) * (∑ c, f c) = 0 := by
      rw [two_mul]
      nth_rw 2 [← hSum]
      simp
    exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)

private def logicalRepresentative (v : ℕ) (b : Bool) : BinaryWord (Fin (7 ^ v)) :=
  fun _ => if b then 1 else 0

private theorem logicalRepresentative_dual (v : ℕ) (b : Bool) :
    logicalRepresentative v b ∈ binDual (Steane.checks v) := by
  cases b
  · exact (binDual _).zero_mem
  · exact (Steane.allOnes_is_logical v).1

private theorem logicalRepresentative_sum (v : ℕ) (b : Bool) :
    (∑ i, logicalRepresentative v b i) = if b then 1 else 0 := by
  cases b <;> simp [logicalRepresentative, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private theorem coset_iff (v : ℕ) (b : Bool) (x : BinaryWord (Fin (7 ^ v))) :
    x + logicalRepresentative v b ∈ Steane.checks v ↔
      x ∈ binDual (Steane.checks v) ∧ CSS.logicalParity x = b := by
  rw [Steane.mem_checks_iff, (binDual (Steane.checks v)).add_mem_iff_left
    (logicalRepresentative_dual v b)]
  apply and_congr_right
  intro _
  simp only [Pi.add_apply, Finset.sum_add_distrib, logicalRepresentative_sum]
  change (∑ i, x i) + (if b then 1 else 0) = 0 ↔ decide ((∑ i, x i) = 1) = b
  have hCases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hCases (∑ i, x i) with h | h <;> cases b <;>
    simp [h, show (1 + 1 : ZMod 2) = 0 by decide]

/-- The unpadded X-basis amplitude of an encoded logical basis state. -/
theorem fourier_logicalState (v : ℕ) (b : Bool) (x : BinaryWord (Fin (7 ^ v))) :
    fourier (fun y (_ : Unit) => (CSS.logicalState v b).ofLp (bitsOfZMod y)) x () =
      if x ∈ binDual (Steane.checks v) then
        plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          (Fintype.card (Steane.checks v) : ℂ) * sign (x ⬝ᵥ logicalRepresentative v b) else 0 := by
  classical
  let C := Steane.checks v
  let u := logicalRepresentative v b
  have hBasis :
      (∑ y : BinaryWord (Fin (7 ^ v)), sign (x ⬝ᵥ y) * (CSS.logicalState v b).ofLp (bitsOfZMod y)) =
        ∑ c : C, sign (x ⬝ᵥ (u + c)) * CSS.logicalNormalization v := by
    simp only [CSS.logicalState_amplitude, ← coset_iff, mul_ite, mul_zero, ← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun (c : C) _ => u + c.1)
    · intro c _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (u + ↑c) + u ∈ C
      have hSum : (u + (c : BinaryWord (Fin (7 ^ v)))) + u = c := by
        rw [add_right_comm, word_add_self, zero_add]
      rw [hSum]
      exact c.property
    · intro c hC d hD h
      exact Subtype.ext (add_left_cancel h)
    · intro y hy
      have hC : y + u ∈ C := (Finset.mem_filter.mp hy).2
      refine ⟨⟨y + u, hC⟩, Finset.mem_univ _, ?_⟩
      change u + (y + u) = y
      rw [add_comm y u, ← add_assoc, word_add_self, zero_add]
    · intro c _
      rfl
  unfold fourier
  rw [hBasis]
  simp only [dotProduct_add, sign_add, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hComm (c : C) : x ⬝ᵥ (c : BinaryWord (Fin (7 ^ v))) = (c : BinaryWord (Fin (7 ^ v))) ⬝ᵥ x :=
    dotProduct_comm _ _
  simp only [hComm]
  rw [character_sum]
  dsimp only [C,u]
  by_cases hx : x ∈ binDual (Steane.checks v)
  · rw [if_pos hx, if_pos hx]
    ring
  · simp only [if_neg hx, mul_zero, zero_mul]


private theorem logicalRepresentative_sign (v : ℕ) (x : BinaryWord (Fin (7 ^ v))) (b : Bool) :
    sign (x ⬝ᵥ logicalRepresentative v b) =
      if CSS.logicalParity x && b then -1 else 1 := by
  cases b
  · simp only [Bool.and_false, Bool.false_eq_true, if_false]
    change sign (x ⬝ᵥ (0 : BinaryWord (Fin (7 ^ v)))) = 1
    simp
  · have hSum : x ⬝ᵥ logicalRepresentative v true = ∑ i, x i := by
      simp [dotProduct, logicalRepresentative]
    rw [hSum]
    change sign (∑ i, x i) = if decide ((∑ i, x i) = 1) && true then -1 else 1
    have hCases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hCases (∑ i, x i) with h | h <;> simp [h]

private theorem sqrtTwo_mul_hadamard (a b : Bool) :
    (Real.sqrt 2 : ℂ) * hadamard a b = if a && b then -1 else 1 := by
  cases a <;> cases b <;> simp [hadamard]

/-- The physical X-basis amplitude vanishes off the strict decoder's support. On that
support the reference amplitudes are the ideal logical Hadamard row times a common scalar. -/
theorem fourier_steaneData {Ref : Type*} (v : ℕ) (ψ : Bool → Ref → ℂ)
    (x : BinaryWord (Fin (7 ^ v))) (r : Ref) :
    fourier (fun y s => ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b s) x r =
      if x ∈ binDual (Steane.checks v) then
        (plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          (Fintype.card (Steane.checks v) : ℂ) * (Real.sqrt 2 : ℂ)) *
          ∑ b : Bool, hadamard (CSS.logicalParity x) b * ψ b r else 0 := by
  have hLinear :
      fourier (fun y s => ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b s) x r =
        ∑ b : Bool, fourier (fun y (_ : Unit) =>
          (CSS.logicalState v b).ofLp (bitsOfZMod y)) x () * ψ b r := by
    unfold fourier
    calc
      _ = plusTrapScale (Fin (7 ^ v)) * ∑ b : Bool, ∑ y : BinaryWord (Fin (7 ^ v)),
            sign (x ⬝ᵥ y) * ((CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b r) := by
        apply congrArg (plusTrapScale (Fin (7 ^ v)) * ·)
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp only [mul_assoc, Finset.sum_mul]
  rw [hLinear]
  by_cases hx : x ∈ binDual (Steane.checks v)
  · simp only [fourier_logicalState, if_pos hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [logicalRepresentative_sign, ← sqrtTwo_mul_hadamard]
    ring
  · simp only [fourier_logicalState, if_neg hx, zero_mul, Finset.sum_const_zero]


def zeroPart {ι : Type*} (a : Block ι) : BinaryWord ι := fun i => a (1, i)

def plusPart {ι : Type*} (a : Block ι) : BinaryWord ι := fun i => a (2, i)

def splitBlock (ι : Type*) : Block ι ≃ BinaryWord ι × BinaryWord ι × BinaryWord ι where
  toFun a := (dataPart a, zeroPart a, plusPart a)
  invFun p i := (![p.1 i.2, p.2.1 i.2, p.2.2 i.2] : Fin 3 → ZMod 2) i.1
  left_inv a := by
    funext ⟨d, i⟩
    fin_cases d <;> rfl
  right_inv p := rfl

private theorem dotProduct_block {ι : Type*} [Fintype ι] (a b : Block ι) :
    a ⬝ᵥ b = dataPart a ⬝ᵥ dataPart b + zeroPart a ⬝ᵥ zeroPart b + plusPart a ⬝ᵥ plusPart b := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, dataPart, zeroPart, plusPart]

theorem zeroTraps_iff {ι : Type*} (a : Block ι) : zeroTraps a ↔ zeroPart a = 0 := by
  rw [funext_iff]
  rfl

/-- Append one ideal zero trap and one ideal plus trap per physical data coordinate. -/
noncomputable def attachTraps {ι Ref : Type*} [Fintype ι]
    (ψ : BinaryWord ι → Ref → ℂ) (a : Block ι) (r : Ref) : ℂ :=
  if zeroTraps a then plusTrapScale ι * ψ (dataPart a) r else 0

theorem character_sum_all (n : ℕ) (x : BinaryWord (Fin n)) :
    (∑ y : BinaryWord (Fin n), sign (x ⬝ᵥ y)) =
      if x = 0 then (Fintype.card (BinaryWord (Fin n)) : ℂ) else 0 := by
  let C : Submodule (ZMod 2) (BinaryWord (Fin n)) := ⊤
  let e : C ≃ BinaryWord (Fin n) :=
    { toFun := Subtype.val
      invFun := fun w => ⟨w, Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTop : x ∈ binDual C ↔ x = 0 := by
    constructor
    · intro hx
      have h : ∀ w ∈ C, w ⬝ᵥ x = 0 := hx
      funext i
      simpa only [single_dotProduct, one_mul, Pi.zero_apply] using h (Pi.single i 1) Submodule.mem_top
    · rintro rfl
      exact (binDual C).zero_mem
  have hSum := Fintype.sum_equiv e (fun c => sign ((c : BinaryWord (Fin n)) ⬝ᵥ x))
    (fun y => sign (x ⬝ᵥ y)) (fun _ => congrArg sign (dotProduct_comm _ _))
  rw [← hSum, character_sum, hTop, Fintype.card_congr e]
  by_cases hx : x = 0 <;> simp [hx]

/-- In the X basis the original plus traps must be zero. The original zero traps contribute
only a common amplitude, leaving the Fourier transform of the encoded data. -/
theorem fourier_attachTraps {Ref : Type*} (n : ℕ)
    (ψ : BinaryWord (Fin n) → Ref → ℂ) (a : Block (Fin n)) (r : Ref) :
    fourier (attachTraps ψ) a r =
      if plusPart a = 0 then
        plusTrapScale (Fin 3 × Fin n) * (Fintype.card (BinaryWord (Fin n)) : ℂ) * fourier ψ (dataPart a) r
      else 0 := by
  have hTerm (w : Block (Fin n)) :
      sign (a ⬝ᵥ w) * attachTraps ψ w r =
        if zeroPart w = 0 then
          sign (dataPart a ⬝ᵥ dataPart w) * (plusTrapScale (Fin n) * ψ (dataPart w) r) *
            sign (plusPart a ⬝ᵥ plusPart w) else 0 := by
    by_cases hw : zeroPart w = 0
    · simp only [attachTraps, zeroTraps_iff, dotProduct_block, hw, if_true, dotProduct_zero,
        add_zero, sign_add]
      ring
    · simp only [attachTraps, zeroTraps_iff, if_neg hw, mul_zero]
  unfold fourier
  calc
    _ = plusTrapScale (Fin 3 × Fin n) * ∑ d : BinaryWord (Fin n), ∑ z : BinaryWord (Fin n),
        ∑ p : BinaryWord (Fin n), if z = 0 then sign (dataPart a ⬝ᵥ d) *
          (plusTrapScale (Fin n) * ψ d r) * sign (plusPart a ⬝ᵥ p) else 0 := by
      apply congrArg (plusTrapScale (Fin 3 × Fin n) * ·)
      have hSplit := Fintype.sum_equiv (splitBlock (Fin n))
        (fun w => sign (a ⬝ᵥ w) * attachTraps ψ w r)
        (fun p => if p.2.1 = 0 then sign (dataPart a ⬝ᵥ p.1) *
          (plusTrapScale (Fin n) * ψ p.1 r) * sign (plusPart a ⬝ᵥ p.2.2) else 0) hTerm
      rw [hSplit, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro d _
      rw [Fintype.sum_prod_type]
    _ = plusTrapScale (Fin 3 × Fin n) * ∑ d : BinaryWord (Fin n),
        (sign (dataPart a ⬝ᵥ d) * (plusTrapScale (Fin n) * ψ d r)) *
          ∑ p : BinaryWord (Fin n), sign (plusPart a ⬝ᵥ p) := by
      apply congrArg (plusTrapScale (Fin 3 × Fin n) * ·)
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
    _ = _ := by
      simp only [character_sum_all]
      by_cases hPlus : plusPart a = 0
      · have hFactor :
            (∑ d, sign (dataPart a ⬝ᵥ d) * (plusTrapScale (Fin n) * ψ d r)) =
              plusTrapScale (Fin n) * ∑ d, sign (dataPart a ⬝ᵥ d) * ψ d r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
        simp only [if_pos hPlus, ← Finset.sum_mul, hFactor]
        ring
      · simp only [if_neg hPlus, mul_zero, Finset.sum_const_zero]

/-- Decode the raw X report by removing the Z mask and checking the plus traps. -/
noncomputable def decodeRawX {ι : Type*} (decode : BinaryWord ι → Option Bool)
    (π : Equiv.Perm (Fin 3 × ι)) (p : Pad (Fin 3 × ι)) (raw : Block ι) : Option Bool :=
  let a := rawXIndex π p raw
  if plusPart a = 0 then decode (dataPart a) else none

/-- Scalar carried by a raw, accepted transversal X-basis report. -/
noncomputable def xBranchScale (v : ℕ) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) : ℂ :=
  sign (raw ⬝ᵥ p.x) * plusTrapScale (Fin 3 × Fin (7 ^ v)) *
    (Fintype.card (BinaryWord (Fin (7 ^ v))) : ℂ) * plusTrapScale (Fin (7 ^ v)) *
    CSS.logicalNormalization v * (Fintype.card (Steane.checks v) : ℂ) * (Real.sqrt 2 : ℂ)

/-- All raw X reports on an honest encoded block have the decoded ideal logical outcome.
On each report the retained amplitudes equal the matching logical Hadamard branch times a
report-dependent scalar coming from the removed traps, the pad and the code normalization. -/
theorem decodeRawX_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (ψ : Bool → Ref → ℂ)
    (raw : Block (Fin (7 ^ v))) (r : Ref) :
    fourier (encrypt π p (encodeWithTraps v ψ)) raw r =
      match decodeRawX (strictDecX (Steane.checks v)) π p raw with
      | none => 0
      | some b => xBranchScale v p raw * ∑ d : Bool, hadamard b d * ψ d r := by
  unfold xBranchScale
  let a := rawXIndex π p raw
  let c := dataPart a
  have hAttach : encodeWithTraps v ψ =
      attachTraps (fun y s => ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b s) := rfl
  rw [fourier_encrypt, hAttach, fourier_attachTraps, decodeRawX]
  dsimp only
  by_cases hTrap : plusPart (rawXIndex π p raw) = 0
  · rw [if_pos hTrap, if_pos hTrap, fourier_steaneData]
    by_cases hCode : c ∈ binDual (Steane.checks v)
    · have hCheck : ∀ w ∈ Steane.checks v, w ⬝ᵥ c = 0 := hCode
      have hParity : decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) = CSS.logicalParity c := by
        change decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) = decide ((∑ i, c i) = 1)
        simp [dotProduct]
      rw [if_pos hCode, strictDecX, if_pos hCheck, hParity]
      ring
    · have hCheck : ¬ ∀ w ∈ Steane.checks v, w ⬝ᵥ c = 0 := hCode
      rw [if_neg hCode, strictDecX, if_neg hCheck]
      simp
  · simp only [if_neg hTrap, mul_zero]


private theorem dotBits_bitsOfZMod {n : ℕ} (a b : BinaryWord (Fin n)) :
    dotBits (bitsOfZMod a) (bitsOfZMod b) = decide (a ⬝ᵥ b = 1) := by
  have hMul : ∀ x y : ZMod 2, (decide (x = 1) && decide (y = 1)) = decide (x * y = 1) := by decide
  have hAdd : ∀ x y : ZMod 2, (decide (x = 1)) + (decide (y = 1)) = decide (x + y = 1) := by decide
  have hSum (s : Finset (Fin n)) :
      (∑ i ∈ s, decide (a i * b i = 1)) = decide ((∑ i ∈ s, a i * b i) = 1) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, ih, hAdd]
  simp only [dotBits, bitsOfZMod, hMul, dotProduct]
  exact hSum Finset.univ

/-- The amplitude Fourier transform is the repository's actual transversal Hadamard matrix
after the binary-coordinate relabeling. -/
theorem fourier_eq_hadamardN {n : ℕ} {Ref : Type*}
    (ψ : BinaryWord (Fin n) → Ref → ℂ) (a : BinaryWord (Fin n)) (r : Ref) :
    fourier ψ a r = (hadamardN n *ᵥ fun b => ψ ((bitsEquiv n).symm b) r) (bitsOfZMod a) := by
  unfold fourier
  rw [Finset.mul_sum]
  change (∑ w, plusTrapScale (Fin n) * (sign (a ⬝ᵥ w) * ψ w r)) =
    ∑ b, hadamardN n (bitsOfZMod a) b * ψ ((bitsEquiv n).symm b) r
  refine Fintype.sum_equiv (bitsEquiv n) _ _ ?_
  intro w
  rw [Equiv.symm_apply_apply]
  simp only [bitsEquiv_apply, hadamardN, Matrix.of_apply, dotBits_bitsOfZMod, dotProduct_comm w a]
  have hCases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hCases (a ⬝ᵥ w) with h | h <;>
    simp [plusTrapScale, h, Complex.ofReal_pow, Complex.ofReal_inv]

/-- Relabeling the wires commutes with the product Hadamard transform. -/
theorem fourier_relabel {ι κ Ref : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (ψ : BinaryWord κ → Ref → ℂ) (a : BinaryWord ι) (r : Ref) :
    fourier (fun w s => ψ (w ∘ e.symm) s) a r = fourier ψ (a ∘ e.symm) r := by
  have hScale : plusTrapScale ι = plusTrapScale κ := by
    rw [plusTrapScale, plusTrapScale, Fintype.card_congr e]
  unfold fourier
  rw [hScale]
  apply congrArg (plusTrapScale κ * ·)
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod 2))) _ _ ?_
  intro w
  change sign (a ⬝ᵥ w) * ψ (w ∘ e.symm) r =
    sign ((a ∘ e.symm) ⬝ᵥ (w ∘ e.symm)) * ψ (w ∘ e.symm) r
  rw [show (a ∘ e.symm) ⬝ᵥ (w ∘ e.symm) = a ⬝ᵥ w from
    Equiv.sum_comp e.symm (fun i => a i * w i)]

/-- In the concatenation order of the three register parts, the X-basis readout is the
actual (3n)-wire Hadamard followed by a computational-basis report. -/
theorem fourier_trapBlock_eq_hadamardN {Ref : Type*} (n : ℕ)
    (ψ : Block (Fin n) → Ref → ℂ) (a : Block (Fin n)) (r : Ref) :
    let e : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
    fourier ψ a r = (hadamardN (3 * n) *ᵥ
      fun v => ψ (((bitsEquiv (3 * n)).symm v) ∘ e) r) (bitsOfZMod (a ∘ e.symm)) := by
  let e : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
  have h := fourier_relabel e (fun w s => ψ (w ∘ e) s) a r
  have hWire (w : Block (Fin n)) : (w ∘ e.symm) ∘ e = w := by
    funext i
    simp
  simp only [hWire] at h
  exact h.trans (fourier_eq_hadamardN _ _ _)

end QSampVerif.TrapCode
