import Definitions.Def_QSampVerif_QFHEScheme
import Theorems.Lem_QSampVerif_StackMachineComposition

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem selfDelim_length (s : Str) : (selfDelim s).length = 2 * s.length + 1 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (true :: b :: selfDelim s).length = _
    simp [ih]
    omega

private theorem tup_cons (s : Str) (ss : List Str) : tup (s :: ss) = selfDelim s ++ tup ss := rfl

private theorem tup_pair_length (s t : Str) :
    (tup [s, t]).length = 2 * (s.length + t.length) + 2 := by
  simp only [tup_cons, List.length_append, selfDelim_length]
  change 2 * s.length + 1 + (2 * t.length + 1 + 0) = _
  omega

private theorem tup_triple_length (s t u : Str) :
    (tup [s, t, u]).length = 2 * (s.length + t.length + u.length) + 3 := by
  rw [tup_cons, List.length_append, selfDelim_length, tup_pair_length]
  omega

private theorem encStr_count_le (ss : List Str) : ss.length ≤ (encStr ss).length := by
  simp [encStr, encNat]

private theorem numInstr_le_circFlatCode {n : ℕ} (c : Layered n) :
    numInstr c ≤ (c.map encLayer).flatten.length := by
  induction c with
  | nil => simp [numInstr]
  | cons l c ih =>
    change l.length + numInstr c ≤ (encLayer l ++ (c.map encLayer).flatten).length
    have h : l.length ≤ (encLayer l).length := by
      simpa only [List.length_map, encLayer] using encStr_count_le (l.map encInstr)
    simpa only [List.length_append] using Nat.add_le_add h ih

private theorem numInstr_le_encCirc {n : ℕ} (c : Layered n) :
    numInstr c ≤ (encCirc c).length := by
  exact (numInstr_le_circFlatCode c).trans (by simp [encCirc, encStr])

private theorem wireList_count_le {n : ℕ} (w : List (Fin n)) :
    w.length ≤ (wireList w).length := by
  induction w with
  | nil => simp [wireList, tup]
  | cons i w ih =>
    change w.length + 1 ≤ (selfDelim (unary i.val) ++ wireList w).length
    simp only [List.length_append, selfDelim_length]
    omega

private theorem evalNat_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- The number of evaluation wires, gates and reported ciphertext bits is bounded by
the encoded size of the evaluation circuit itself. -/
theorem EvalCircuit.size_le_encode_length (E : EvalCircuit) :
    E.N + numInstr E.circ + E.outW.length ≤ E.encode.length := by
  rw [EvalCircuit.encode, tup_triple_length]
  have hG := numInstr_le_encCirc E.circ
  have hOut := wireList_count_le E.outW
  simp only [unary, List.length_replicate]
  omega

/-- The efficiency assumption supplies a polynomial bound on the actual number of
qubits, instructions and measured wires in each homomorphic evaluation. -/
theorem QFHEScheme.Efficient.eval_size_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ p : Polynomial ℕ, ∀ ek c ct : Str,
      let E := S.eval ek c ct
      E.N + numInstr E.circ + E.outW.length ≤ p.eval (ek.length + c.length + ct.length) := by
  obtain ⟨_, _, _, _, _, _, ⟨f, hf, hEval⟩, _, _⟩ := hS
  obtain ⟨p, hp⟩ := hf.output_length_polynomial
  refine ⟨p.comp (2 * Polynomial.X + 3), fun ek c ct => ?_⟩
  have h := hp (tup [ek, c, ct])
  rw [hEval, tup_triple_length] at h
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  exact (S.eval ek c ct).size_le_encode_length.trans h

/-- Both key lengths are polynomially bounded in the unary security and depth parameters. -/
theorem QFHEScheme.Efficient.key_lengths_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ p : Polynomial ℕ, ∀ κ L (g : Str), g.length = S.genCoins κ L →
      (S.gen κ L g).1.length + (S.gen κ L g).2.length ≤ p.eval (κ + L) := by
  obtain ⟨⟨bound, hBound⟩, _, _, _, ⟨f, hf, hGen⟩, _, _, _, _⟩ := hS
  obtain ⟨p, hp⟩ := hf.output_length_polynomial
  refine ⟨p.comp (2 * (Polynomial.X + bound) + 3), fun κ L g hg => ?_⟩
  have h := hp (tup [unary κ, unary L, g])
  rw [hGen, tup_pair_length, tup_triple_length] at h
  simp only [unary, List.length_replicate] at h
  have hLen := hBound κ L
  have hComp := evalNat_monotone p (show 2 * (κ + L + g.length) + 3 ≤ 2 * (κ + L + bound.eval (κ + L)) + 3 by omega)
  dsimp only at hComp
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

/-- The encryption algorithm produces polynomial-length ciphertexts when its
randomness has the prescribed length. This bound holds on all messages and keys. -/
theorem QFHEScheme.Efficient.encryption_length_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ p : Polynomial ℕ, ∀ κ (sk x e : Str), e.length = S.encCoins κ x.length →
      (S.enc κ sk x e).length ≤ p.eval (κ + sk.length + x.length) := by
  obtain ⟨_, ⟨bound, hBound⟩, _, _, _, ⟨f, hf, hEnc⟩, _, _, _⟩ := hS
  obtain ⟨p, hp⟩ := hf.output_length_polynomial
  refine ⟨p.comp (2 * (Polynomial.X + bound) + 4), fun κ sk x e he => ?_⟩
  have h := hp (tup [unary κ, sk, x, e])
  rw [hEnc, tup_cons, List.length_append, selfDelim_length, tup_triple_length] at h
  simp only [unary, List.length_replicate] at h
  have hEncCoins := (hBound κ x.length).trans
    (evalNat_monotone bound (show κ + x.length ≤ κ + sk.length + x.length by omega))
  dsimp only at hEncCoins
  have hComp := evalNat_monotone p (show
    (2 * κ + 1) + (2 * (sk.length + x.length + e.length) + 3) ≤
      2 * (κ + sk.length + x.length + bound.eval (κ + sk.length + x.length)) + 4 by omega)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  exact h.trans hComp

end QSampVerif
