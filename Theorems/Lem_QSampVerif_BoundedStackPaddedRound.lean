import Theorems.Lem_QSampVerif_BoundedStackPaddedCircuit

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing E261Clock
open scoped Classical

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem xmask_ofFn {n m : ℕ} (e : Fin n ↪ Fin m) (s : Str) :
    xmask (List.ofFn e) s = Steane.replaceBits e (fun _ => false) (fun i => s.getD i.val false) := by
  let hLen : (List.ofFn e).length = n := List.length_ofFn
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [xmask, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.get_ofFn]
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    constructor
    · rintro ⟨i, hi, hb⟩
      have he : Fin.cast hLen i = a := e.injective hi
      exact (congrArg (fun t : Fin n => s.getD t.val false) he).symm.trans hb
    · intro hb
      exact ⟨Fin.cast hLen.symm a, by simp only [Fin.cast_cast, Fin.cast_eq_self], hb⟩
  · rw [Steane.replaceBits_outside _ _ _ _ hj]
    constructor
    · rintro ⟨i, hi, _⟩
      exact (hj ⟨Fin.cast hLen i, hi⟩).elim
    · simp

private theorem load_basis {n : ℕ} (wires : List (Fin n)) (w : Str) :
    loadX wires w (zeroState n) = basisAmplitudes (xmask wires w) := by
  funext y
  have h : (fun i => xor (y i) (xmask wires w i)) = (fun _ => false) ↔ y = xmask wires w := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      cases hY : y i <;> cases hM : xmask wires w i <;> simp_all
    · intro he
      subst y
      funext i
      cases xmask wires w i <;> rfl
  simp only [loadX, zeroState, basisAmplitudes, h]

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

/-- Run the padded classical computation through the published round interface. -/
def roundStep (cap t : ℕ) : RoundStep (width A cap t) where
  inW := List.ofFn (inputWire A cap t)
  circ := circuit A cap t
  outW := List.ofFn (outputWire A cap t)

theorem roundStep_valid (cap t : ℕ) :
    (roundStep A cap t).inW.Nodup ∧ (roundStep A cap t).outW.Nodup ∧
      ∀ l ∈ (roundStep A cap t).circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective (inputWire A cap t).injective,
    List.nodup_ofFn_ofInjective (outputWire A cap t).injective, circuit_valid A cap t⟩

private theorem roundStep_load (cap t : ℕ) (w : Str) :
    loadX (roundStep A cap t).inW (padEnc w) (zeroState (width A cap t)) =
      basisAmplitudes (initialBasis A cap t w) := by
  rw [load_basis]
  change basisAmplitudes (xmask (List.ofFn (inputWire A cap t)) (padEnc w)) = _
  rw [xmask_ofFn]
  rfl

section Correctness

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The published input operation followed by the fixed circuit deterministically
produces the ordered, padded classical result. -/
theorem roundStep_correct (w : Str) (cap t : ℕ) (ht : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    let step := roundStep M.toTM2ComputableAux cap t
    ∃ y, runLayered step.circ (loadX step.inW (padEnc w) (zeroState (width M.toTM2ComputableAux cap t))) =
      basisAmplitudes y ∧
      (step.outW.map y) = List.ofFn (paddedBank cap (f w)) := by
  dsimp only
  rw [roundStep_load]
  obtain ⟨y, hy, hPadded⟩ := circuit_padded_correct M w t cap ht hCap
  refine ⟨y, hy, ?_⟩
  change (List.ofFn (outputWire M.toTM2ComputableAux cap t)).map y = _
  rw [List.map_ofFn, hPadded]

end Correctness

private theorem eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- Every classical polynomial-time function has fixed valid Clifford+T rounds
for its bounded input lengths. Their widths and gate counts have one polynomial
bound, and the ordered reports are the original padded output strings. -/
theorem exists_poly_size_rounds {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ capacity size : Polynomial ℕ, ∀ N : ℕ,
      ∃ n : ℕ, ∃ step : RoundStep n,
        step.inW.Nodup ∧ step.outW.Nodup ∧ (∀ l ∈ step.circ, LayerOk l) ∧
        n + numInstr step.circ ≤ size.eval N ∧
        ∀ w : Str, w.length ≤ N → ∃ y,
          runLayered step.circ (loadX step.inW (padEnc w) (zeroState n)) = basisAmplitudes y ∧
          step.outW.map y = List.ofFn (paddedBank (capacity.eval N) (f w)) := by
  obtain ⟨M⟩ := hf
  let B := FiniteStackAlphabet.normalize M
  let _ (k : B.tm.K) : Fintype (B.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet M k
  let μ := pushMax B.tm.m
  let capacity := Polynomial.X + B.time * Polynomial.C μ
  let fields := Polynomial.C (Fintype.card B.tm.Λ) + Polynomial.C (Fintype.card B.tm.σ) +
    capacity * Polynomial.C (∑ k, Fintype.card (B.tm.Γ k))
  let arity := lookupArity B.tm.m
  let scale := 2 * arity + 2 ^ arity * (2 * (2 + 35 * (126 * (arity + 1) + 92)) + 75)
  let widthRow (inputs outputs : Polynomial ℕ) (bits : ℕ) :=
    inputs + outputs + outputs * Polynomial.C bits + Polynomial.C bits + 5
  let widthBound := widthRow (2 * capacity) fields 2 +
    (B.time + 1) * widthRow fields fields arity + widthRow fields (2 * capacity) 2
  let gateBound := B.time * (fields * Polynomial.C (scale + 1)) + 131922 * fields + 131920 * (2 * capacity)
  refine ⟨capacity, widthBound + gateBound, fun N => ?_⟩
  let cap := capacity.eval N
  let t := B.time.eval N
  let A := B.toTM2ComputableAux
  let n := width A cap t
  let step := roundStep A cap t
  have hFields : fields.eval N = fieldCount B.tm.Γ B.tm.Λ B.tm.σ cap := by
    simp only [fields, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, fieldCount_eq, cap]
  have hWidth : n = widthBound.eval N := by
    simp only [widthBound, widthRow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_ofNat, Polynomial.eval_one, hFields]
    change width A cap t = _
    unfold width
    simp only [inputCodecWidth, outputCodecWidth, historyWidth, nativeStepWidth, NativeProgramInterpreter.width]
    change _ = (2 * cap + _ + _ * 2 + 2 + 5) + (t + 1) * (_ + _ + _ * arity + arity + 5) +
      (_ + 2 * cap + 2 * cap * 2 + 2 + 5)
    simp only [Nat.add_assoc]
    rfl
  have hStep : numInstr (nativeStep B.tm.m cap) ≤ fieldCount B.tm.Γ B.tm.Λ B.tm.σ cap * scale := by
    simpa only [fieldCount_eq, scale, arity] using nativeStep_numInstr_le B.tm.m cap
  have hGates : numInstr step.circ ≤ gateBound.eval N := by
    have hHist := Nat.mul_le_mul_left t (Nat.add_le_add_right hStep (fieldCount B.tm.Γ B.tm.Λ B.tm.σ cap))
    have hG := (circuit_numInstr_le A cap t).trans
      (Nat.add_le_add_right (Nat.add_le_add_right hHist _) _)
    refine hG.trans_eq ?_
    simp only [gateBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_C, hFields]
    change _ = t * (_ * (scale + 1)) + _ + 131920 * (2 * cap)
    ring
  obtain ⟨hIn, hOut, hOk⟩ := roundStep_valid A cap t
  refine ⟨n, step, hIn, hOut, hOk, ?_, ?_⟩
  · simpa only [Polynomial.eval_add, hWidth] using Nat.add_le_add_left hGates n
  · intro w hw
    have ht : B.time.eval w.length ≤ t := eval_monotone B.time hw
    have hCap : w.length + t * pushMax B.tm.m ≤ cap := by
      simpa only [cap, capacity, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        using Nat.add_le_add_right hw (t * μ)
    exact roundStep_correct B w cap t ht hCap

end

end QSampVerif.BoundedStackExecution.Padded
