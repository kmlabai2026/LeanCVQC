import Theorems.Lem_QSampVerif_AuthenticatedRegisterReadout
import Theorems.Lem_QSampVerif_TrapCodeLowWeight

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The actual physical Pauli acts before the strict terminal decoder. The
measured physical report remains a fixed original ciphertext label. -/
noncomputable def terminalAttackedCipherBasis (v : ℕ) (π : Equiv.Perm (Positions v))
    (e p : Pad (Positions v)) (b : Bool) (raw : Report v) : ℂ :=
  encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0))) raw ()

private theorem terminalCipherBasis_decode (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (b : Bool) (raw : Report v) :
    cipherBasis v π p b raw =
      if MeasurementBasis.z.decode v π p raw = some b then zBranchScale v p raw else 0 := by
  classical
  change encrypt π p (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) raw () =
    if decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some b then zBranchScale v p raw else 0
  rw [decodeRawZ_branch]
  cases h : decodeRawZ (strictDecZ (Steane.checks v)) π p raw with
  | none => simp
  | some c => by_cases hc : c = b <;> simp [hc,zBranchScale,mul_assoc]

private theorem terminalCipherBasis_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (b : Bool) : ∑ raw, ‖cipherBasis v π p b raw‖ ^ 2 = 1 := by
  unfold cipherBasis
  rw [encrypt_preserves_weight,encodeWithTraps_preserves_weight]
  cases b <;> simp

private theorem sign_norm_terminal (a : ZMod 2) : ‖sign a‖ = 1 := by
  by_cases h : a = 0 <;> simp [sign,h]

/-- With the public report fixed, translating the entire consumed X mask
turns its sum into the complete honest Born sum. This keeps every copy of
the raw report available to an arbitrary ciphertext continuation. -/
theorem terminalCipherBasis_sum_fixedRaw (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : Bool) (raw : Report v) :
    (∑ p : Report v × Report v, ‖cipherBasis v π (padComponents _ p) b raw‖ ^ 2) =
      (Fintype.card (Report v) : ℝ) := by
  classical
  let zeroPad : Pad (Positions v) := ⟨0,0⟩
  have hNorm (p : Report v × Report v) :
      ‖cipherBasis v π (padComponents _ p) b raw‖ ^ 2 =
        ‖cipherBasis v π zeroPad b (raw + p.1)‖ ^ 2 := by
    simp only [cipherBasis,encrypt,rawZIndex,padComponents,zeroPad,add_zero,zero_dotProduct,
      PauliBinary.sign_zero,norm_mul,sign_norm_terminal,one_mul]
    rfl
  simp only [hNorm]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  have h := Equiv.sum_comp (Equiv.addLeft raw) (fun r => ‖cipherBasis v π zeroPad b r‖ ^ 2)
  change (∑ x, ‖cipherBasis v π zeroPad b (raw + x)‖ ^ 2) = ∑ r, ‖cipherBasis v π zeroPad b r‖ ^ 2 at h
  rw [h,terminalCipherBasis_weight,mul_one]

private theorem terminalAttackedCipherBasis_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (e p : Pad (Positions v)) (b : Bool) (raw : Report v) :
    terminalAttackedCipherBasis v π e p b raw =
      MeasurementBasis.z.reportPhase e p raw *
        cipherBasis v π (MeasurementBasis.z.translateKey e p) b raw :=
  MeasurementBasis.z.amplitude_translateKey π e p
    (encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0)) raw ()

/-- If the original decoder accepts, only its decoded logical column can
contribute to an accepted low-weight terminal report. -/
theorem terminalAttackedCipherBasis_eq_zero_of_ne (v : ℕ) (π : Equiv.Perm (Positions v))
    (e p : Pad (Positions v)) (b c : Bool) (raw : Report v)
    (hLow : (MeasurementBasis.z.flipSupport e).card < 3 ^ v)
    (hDecode : MeasurementBasis.z.decode v π p raw = some b) (hNe : c ≠ b) :
    terminalAttackedCipherBasis v π e p c raw = 0 := by
  classical
  rw [terminalAttackedCipherBasis_eq,terminalCipherBasis_decode]
  by_cases h : MeasurementBasis.z.decode v π (MeasurementBasis.z.translateKey e p) raw = some c
  · rw [MeasurementBasis.z.decode_lowWeight π e p raw c hLow h] at hDecode
    split at hDecode
    · exact (hNe (Option.some.inj hDecode)).elim
    · cases hDecode
  · rw [if_neg h,mul_zero]

/-- A fixed low-weight error either vetoes all terminal samples or has the
same uniform original raw report, for every decoded bit and reference. -/
theorem terminalAttackedCipherBasis_sum_fixedRaw (v : ℕ) (π : Equiv.Perm (Positions v))
    (e : Pad (Positions v)) (b : Bool) (raw : Report v)
    (hLow : (MeasurementBasis.z.flipSupport e).card < 3 ^ v) :
    (∑ p : Report v × Report v, if MeasurementBasis.z.decode v π (padComponents _ p) raw = some b then
      ‖terminalAttackedCipherBasis v π e (padComponents _ p) b raw‖ ^ 2 else 0) =
    if MeasurementBasis.z.undetectedFlip v π e then (Fintype.card (Report v) : ℝ) else 0 := by
  classical
  let term (p : Pad (Positions v)) := ‖cipherBasis v π p b raw‖ ^ 2
  have hTerm (p : Pad (Positions v)) :
      (if MeasurementBasis.z.decode v π p raw = some b then
        ‖terminalAttackedCipherBasis v π e p b raw‖ ^ 2 else 0) =
      if MeasurementBasis.z.undetectedFlip v π e then term (MeasurementBasis.z.translateKey e p) else 0 := by
    by_cases hd : MeasurementBasis.z.decode v π (MeasurementBasis.z.translateKey e p) raw = some b
    · rw [MeasurementBasis.z.decode_lowWeight π e p raw b hLow hd]
      by_cases he : MeasurementBasis.z.undetectedFlip v π e
      · simp only [he,if_true,terminalAttackedCipherBasis_eq,MeasurementBasis.reportPhase,norm_mul,
          sign_norm_terminal,one_mul,term]
      · simp [he]
    · simp only [terminalAttackedCipherBasis_eq,term,terminalCipherBasis_decode,hd,if_false,
        mul_zero,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,ite_self]
  simp only [hTerm]
  by_cases he : MeasurementBasis.z.undetectedFlip v π e
  · simp only [he,if_true]
    let changeKey := (padComponents (Positions v)).trans
      ((MeasurementBasis.z.translateKeyEquiv e).trans (padComponents (Positions v)).symm)
    have h := Equiv.sum_comp changeKey (fun p => term (padComponents _ p))
    exact h.trans (terminalCipherBasis_sum_fixedRaw v π b raw)
  · simp [he]

/-- Physical terminal data amplitudes immediately before the strict Z
output projector, after the fixed Pauli label for this good history. -/
noncomputable def terminalAttackedRegister {R : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (errors keys : RegisterKeys v n) (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (r : R) : ℂ :=
  ∑ y : Qubits n, (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (y i) (raw i)) * ψ y r

/-- The fixed Pauli branch acts directly on the complete authenticated
output register. Its physical X shift and phase agree with the packetwise
expansion on every retained reference amplitude. -/
theorem terminalAttackedRegister_physical {R : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (errors keys : RegisterKeys v n) (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (r : R) :
    terminalAttackedRegister π errors keys ψ raw r =
      (∏ i, sign ((errors i).z ⬝ᵥ (raw i + (errors i).x))) *
        encodeRegister v n π keys ψ (fun i => raw i + (errors i).x) r := by
  unfold terminalAttackedRegister encodeRegister
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h (i : Fin n) :
      terminalAttackedCipherBasis v π (errors i) (keys i) (y i) (raw i) =
        sign ((errors i).z ⬝ᵥ (raw i + (errors i).x)) *
          cipherBasis v π (keys i) (y i) (raw i + (errors i).x) := rfl
  simp only [h,Finset.prod_mul_distrib,mul_assoc]

/-- This is an operator-valued terminal branch. It can be followed by an
arbitrary continuation that retains the original report as side information. -/
noncomputable def terminalAttackedDecodedDensity {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n) : Matrix R R ℂ :=
  open Classical in
  if decodeRegisterZ v n π keys raw = some b then
    Matrix.vecMulVec (terminalAttackedRegister π errors keys ψ raw)
      (star (terminalAttackedRegister π errors keys ψ raw))
  else 0

private theorem terminalAttackedDecodedDensity_factor {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n)
    (hLow : ∀ i, (MeasurementBasis.z.flipSupport (errors i)).card < 3 ^ v) :
    terminalAttackedDecodedDensity π errors keys ψ raw b =
      Complex.ofReal (∏ i, if MeasurementBasis.z.decode v π (keys i) (raw i) = some (b i) then
        ‖terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)‖ ^ 2 else 0) •
      Matrix.vecMulVec (ψ b) (star (ψ b)) := by
  classical
  by_cases h : decodeRegisterZ v n π keys raw = some b
  · have hAt := (decodeRegisterZ_eq_some v n π keys raw b).mp h
    have hCoeff (y : Qubits n) : (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (y i) (raw i)) =
        if y = b then ∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i) else 0 := by
      by_cases hy : y = b
      · subst y
        rw [if_pos rfl]
      · rw [if_neg hy]
        obtain ⟨i,hi⟩ : ∃ i, y i ≠ b i := by simpa only [funext_iff,not_forall] using hy
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (terminalAttackedCipherBasis_eq_zero_of_ne v π (errors i) (keys i) (b i) (y i) (raw i) (hLow i) (hAt i) hi)
    have hAmp (r : R) : terminalAttackedRegister π errors keys ψ raw r =
        (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)) * ψ b r := by
      unfold terminalAttackedRegister
      calc
        _ = ∑ y : Qubits n, if y = b then
            (∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)) * ψ b r else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hCoeff]
          by_cases he : y = b
          · subst y
            rw [if_pos rfl,if_pos rfl]
          · rw [if_neg he,if_neg he,zero_mul]
        _ = _ := by rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    ext r s
    simp only [terminalAttackedDecodedDensity,h,if_true,Matrix.vecMulVec_apply,Pi.star_apply,
      Matrix.smul_apply,smul_eq_mul,hAmp,show ∀ i, MeasurementBasis.z.decode v π (keys i) (raw i) = some (b i) from hAt]
    let c := ∏ i, terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)
    have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    change (c * ψ b r) * star (c * ψ b s) = _ * (ψ b r * star (ψ b s))
    rw [star_mul]
    calc
      _ = (c * star c) * (ψ b r * star (ψ b s)) := by ring
      _ = _ := by rw [hc]; simp only [c,norm_prod,Finset.prod_pow,Complex.ofReal_pow,Complex.ofReal_prod]
  · obtain ⟨i,hi⟩ := not_forall.mp (mt (decodeRegisterZ_eq_some v n π keys raw b).mpr h)
    have hz : (if MeasurementBasis.z.decode v π (keys i) (raw i) = some (b i) then
        ‖terminalAttackedCipherBasis v π (errors i) (keys i) (b i) (raw i)‖ ^ 2 else (0 : ℝ)) = 0 := if_neg hi
    rw [terminalAttackedDecodedDensity,if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) hz,Complex.ofReal_zero,zero_smul]

/-- A map on the surviving reference commutes with reading and decoding
a terminal physical packet. This includes a joint map on compiler work
wires and unrelated ciphertext systems. -/
theorem terminalAttackedDecodedDensity_map {R S : Type*} [Fintype R] {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n) (L : Matrix S R ℂ) :
    terminalAttackedDecodedDensity π errors keys (fun y => L *ᵥ ψ y) raw b =
      L * terminalAttackedDecodedDensity π errors keys ψ raw b * Lᴴ := by
  have h (s : S) : terminalAttackedRegister π errors keys (fun y => L *ᵥ ψ y) raw s =
      (L *ᵥ terminalAttackedRegister π errors keys ψ raw) s := by
    simp only [terminalAttackedRegister,Matrix.mulVec,dotProduct,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hh := funext h
  unfold terminalAttackedDecodedDensity
  by_cases hd : decodeRegisterZ v n π keys raw = some b
  · rw [if_pos hd,if_pos hd,hh,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  · simp only [if_neg hd,Matrix.mul_zero,Matrix.zero_mul]

/-- If a fixed terminal Pauli hits a checked trap, the original strict
decoder has zero accepted amplitude on the entire encoded input. The
flip can have arbitrary weight and the report and reference remain fixed. -/
theorem terminalAttackedDecodedDensity_trapZero {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n)
    (j : Fin n)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (errors j)).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    terminalAttackedDecodedDensity π errors keys ψ raw b = 0 := by
  classical
  unfold terminalAttackedDecodedDensity
  by_cases h : decodeRegisterZ v n π keys raw = some b
  · rw [if_pos h]
    have hj := (decodeRegisterZ_eq_some v n π keys raw b).1 h j
    let shifted := MeasurementBasis.z.translateKey (errors j) (keys j)
    have hBack : MeasurementBasis.z.translateKey (errors j) shifted = keys j := by
      have hX : (keys j).x + (errors j).x + (errors j).x = (keys j).x := by
        funext w
        simp only [Pi.add_apply,add_assoc]
        have hz : ∀ t : ZMod 2, t + t = 0 := by decide
        rw [hz,add_zero]
      change Pad.mk ((keys j).x + (errors j).x + (errors j).x) (keys j).z = keys j
      rw [hX]
    have hRejected : MeasurementBasis.z.decode v π shifted (raw j) = none := by
      cases he : MeasurementBasis.z.decode v π shifted (raw j) with
      | none => rfl
      | some c =>
        have hz := MeasurementBasis.z.decode_translate_trap_zero π (errors j) shifted (raw j) c he hTrap
        rw [hBack] at hz
        change MeasurementBasis.z.decode v π (keys j) (raw j) = some (b j) at hj
        rw [hj] at hz
        contradiction
    have hZero (c : Bool) : terminalAttackedCipherBasis v π (errors j) (keys j) c (raw j) = 0 := by
      rw [terminalAttackedCipherBasis_eq,terminalCipherBasis_decode]
      change MeasurementBasis.z.reportPhase (errors j) (keys j) (raw j) * (if
        MeasurementBasis.z.decode v π shifted (raw j) = some c then zBranchScale v shifted (raw j) else 0) = 0
      simp [hRejected]
    have hReg : terminalAttackedRegister π errors keys ψ raw = 0 := by
      funext r
      unfold terminalAttackedRegister
      apply Finset.sum_eq_zero
      intro y _
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hZero (y j)),zero_mul]
    rw [hReg]
    ext r s
    simp only [Matrix.vecMulVec_apply,Pi.zero_apply,zero_mul,Matrix.zero_apply]
  · rw [if_neg h]

/-- Average the actual output pad variables with every original terminal
report fixed. A passing low-weight history leaves the ideal reference dyad
times the uniform raw-report probability. No reference dimension or
product-state assumption is required. -/
theorem terminalAttackedDecodedDensity_average {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (errors : RegisterKeys v n)
    (ψ : Qubits n → R → ℂ) (raw : RegisterBasis v n) (b : Qubits n)
    (hLow : ∀ i, (MeasurementBasis.z.flipSupport (errors i)).card < 3 ^ v) :
    let P := Fin n → Report v × Report v
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
      terminalAttackedDecodedDensity π errors (fun i => padComponents _ (p i)) ψ raw b) =
    if ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i) then
      (Fintype.card (RegisterBasis v n) : ℂ)⁻¹ • Matrix.vecMulVec (ψ b) (star (ψ b))
    else 0 := by
  classical
  dsimp only
  let w (i : Fin n) (p : Report v × Report v) :=
    if MeasurementBasis.z.decode v π (padComponents _ p) (raw i) = some (b i) then
      ‖terminalAttackedCipherBasis v π (errors i) (padComponents _ p) (b i) (raw i)‖ ^ 2 else (0 : ℝ)
  simp only [terminalAttackedDecodedDensity_factor π errors _ ψ raw b hLow]
  change (Fintype.card (Fin n → Report v × Report v) : ℂ)⁻¹ •
      (∑ p : Fin n → Report v × Report v, ((∏ i, w i (p i) : ℝ) : ℂ) • Matrix.vecMulVec (ψ b) (star (ψ b))) = _
  rw [← Finset.sum_smul,← Complex.ofReal_sum,← Fintype.prod_sum w,smul_smul]
  have hOne (i : Fin n) := terminalAttackedCipherBasis_sum_fixedRaw v π (errors i) (b i) (raw i) (hLow i)
  change ∀ i, (∑ p, w i p) =
    if MeasurementBasis.z.undetectedFlip v π (errors i) then (Fintype.card (Report v) : ℝ) else 0 at hOne
  simp only [hOne]
  by_cases hAll : ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i)
  · rw [if_pos hAll]
    simp only [hAll,if_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,
      Fintype.card_prod,Nat.cast_pow,Nat.cast_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
    congr 1
    have hD : (Fintype.card (Report v) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Report v) ≠ 0)
    rw [mul_pow,mul_inv_rev]
    field_simp
  · obtain ⟨i,hi⟩ := not_forall.mp hAll
    rw [if_neg hAll,Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),Complex.ofReal_zero,mul_zero,zero_smul]

end QSampVerif.TrapCode
