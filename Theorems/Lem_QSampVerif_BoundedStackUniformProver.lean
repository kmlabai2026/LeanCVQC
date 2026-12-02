import Theorems.Lem_QSampVerif_BoundedStackPaddedSerialization
import Theorems.Lem_QSampVerif_BoundedStackPaddedRound

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing E261Clock NativeRoundSerializer UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

/-- The same padded round with the canonical singleton-layer serialization. -/
def uniformStep (cap t : ℕ) : RoundStep (width A cap t) :=
  { roundStep A cap t with circ := singletonLayers (circuit A cap t) }

def uniformProver (cap t : ℕ) : Prover :=
  ⟨width A cap t, [uniformStep A cap t]⟩

theorem uniformProver_valid (cap t : ℕ) : (uniformProver A cap t).Valid := by
  intro s hs
  have he : s = uniformStep A cap t := List.mem_singleton.mp hs
  subst s
  obtain ⟨hi, ho, _⟩ := roundStep_valid A cap t
  exact ⟨hi, ho, singletonLayers_layerOk _⟩

private theorem codecOutputWidth {k : ℕ} {cap : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) :
    HasProgram (fun a => outputCodecWidth A (cap a)) := by
  have hn := fieldCount_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hCap
  have hm := mul (constant 2) hCap
  exact add hn (add (add (add hm (mul hm (constant 2))) (constant 2)) (constant 5))

private theorem bank_polytime {base len ambient : ℕ → ℕ → ℕ}
    (e : ∀ cap t, Fin (len cap t) ↪ Fin (ambient cap t))
    (hBase : HasProgram (fun a : Fin 2 → ℕ => base (a 0) (a 1)))
    (hLen : HasProgram (fun a : Fin 2 → ℕ => len (a 0) (a 1)))
    (hFits : ∀ cap t, base cap t + len cap t ≤ ambient cap t)
    (he : ∀ cap t j, (e cap t j).val = base cap t + j.val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = wireList (List.ofFn (e cap t)) := by
  obtain ⟨emit, hEmit, hs⟩ := bankWireList_polytime
  obtain ⟨baseField, hb, hB⟩ := hBase
  obtain ⟨lenField, hl, hL⟩ := hLen
  refine ⟨emit ∘ (fun w => tup [baseField w, lenField w]), hEmit.comp (hb.tup2 hl), fun cap t => ?_⟩
  change emit (tup [baseField (input ![cap, t]), lenField (input ![cap, t])]) = _
  rw [hB, hL]
  change emit (tup [unary (base cap t), unary (len cap t)]) = _
  have hw : wireOffset (base cap t) (hFits cap t) = e cap t := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    exact (he cap t j).symm
  rw [hs _ _ _ (hFits cap t), hw, List.ofFn_eq_map]

/-- Serialize the complete valid one-round prover, including its width and
ordered input and report wires, from the unary simulator bounds. -/
theorem uniformProver_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = (uniformProver A cap t).encode := by
  have hCap := argument (k := 2) 0
  have hTime := argument (k := 2) 1
  have hInput := inputWidth_hasProgram A hCap
  have hHistory := historyWidth_hasProgram A hCap hTime
  have hOutput := codecOutputWidth A hCap
  have hLength : HasProgram (fun a : Fin 2 → ℕ => 2 * a 0) := mul (constant 2) hCap
  have hn := fieldCount_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hCap
  obtain ⟨widthField, hWidth, hWidthSpec⟩ := add (add hInput hHistory) hOutput
  obtain ⟨ins, hIns, hi⟩ := bank_polytime (inputWire A)
    (base := fun _ _ => 0) (constant 0) hLength (fun cap t => by
      change 0 + 2 * cap ≤ inputCodecWidth A cap + historyWidth A.tm.m cap t + outputCodecWidth A cap
      unfold inputCodecWidth
      omega) (fun _ _ j => by change j.val = 0 + j.val; simp)
  obtain ⟨outs, hOuts, ho⟩ := bank_polytime (outputWire A)
    (base := fun c t => inputCodecWidth A c + historyWidth A.tm.m c t + fieldCount A.tm.Γ A.tm.Λ A.tm.σ c)
    (add (add hInput hHistory) hn) hLength (fun cap t => by
      change inputCodecWidth A cap + historyWidth A.tm.m cap t + fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + 2 * cap ≤
        inputCodecWidth A cap + historyWidth A.tm.m cap t + outputCodecWidth A cap
      change _ ≤ inputCodecWidth A cap + historyWidth A.tm.m cap t +
        (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + (2 * cap + (2 * cap) * 2 + 2 + 5))
      omega) (fun c t j => by
        change inputCodecWidth A c + historyWidth A.tm.m c t + (fieldCount A.tm.Γ A.tm.Λ A.tm.σ c + j.val) =
          inputCodecWidth A c + historyWidth A.tm.m c t + fieldCount A.tm.Γ A.tm.Λ A.tm.σ c + j.val
        omega)
  obtain ⟨code, hCode, hc⟩ := circuit_polytime A
  let parts := [ins, code, outs]
  have hp : PolyTimeComputable (fun w => tup (parts.map fun f => f w)) := by
    apply tuple_polytime
    intro f hf
    simp [parts] at hf
    rcases hf with rfl | rfl | rfl
    · exact hIns
    · exact hCode
    · exact hOuts
  let wrap := fun w => tup [w]
  have hWrap : PolyTimeComputable wrap := by
    have eq : wrap = selfDelim := by funext w; simp [wrap, tup]
    exact eq.symm ▸ StringTransducers.selfDelim_polytime
  refine ⟨fun w => tup [widthField w, wrap (tup (parts.map fun f => f w))],
    hWidth.tup2 (hWrap.comp hp), fun cap t => ?_⟩
  simp [parts, wrap, uniformProver, uniformStep, roundStep, Prover.encode, hWidthSpec, hi, ho, hc, width]

/-- Bounds computable from the common input give an actual QPT one-round
prover family under the paper's published uniformity definition. -/
theorem uniformProver_qpt (cap t : ℕ → TargetCircuit → ℕ)
    (hBounds : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input ![cap lam C, t lam C]) :
    IsQPTProver (fun lam C => uniformProver A (cap lam C) (t lam C)) := by
  obtain ⟨bounds, hBounds, hb⟩ := hBounds
  obtain ⟨encode, hEncode, he⟩ := uniformProver_polytime A
  refine ⟨fun lam C => uniformProver_valid A (cap lam C) (t lam C),
    encode ∘ bounds, hEncode.comp hBounds, fun lam C => ?_⟩
  simp [hb, he]

private theorem power_hasProgram {k : ℕ} {v : (Fin k → ℕ) → ℕ} (hv : HasProgram v) (d : ℕ) :
    HasProgram (fun a => v a ^ d) := by
  induction d with
  | zero => exact constant 1
  | succ d ih =>
    simpa only [pow_succ] using mul ih hv

private theorem polynomial_hasProgram {k : ℕ} {v : (Fin k → ℕ) → ℕ} (hv : HasProgram v)
    (p : Polynomial ℕ) : HasProgram (fun a => p.eval (v a)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using add hp hq
  | monomial d c =>
    simpa only [Polynomial.eval_monomial] using mul (constant c) (power_hasProgram hv d)

/-- An actual uniformly generated one-round prover realizes any fixed
polynomial-time string computation on padded messages up to its prescribed
polynomial-time common-input bound. -/
theorem exists_qpt_classicalProver {f : Str → Str} (hf : PolyTimeComputable f)
    (N : ℕ → TargetCircuit → ℕ)
    (hN : ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ lam C, g (commonInput lam C) = unary (N lam C)) :
    ∃ capacity : Polynomial ℕ, ∃ F : ℕ → TargetCircuit → Prover, IsQPTProver F ∧
      ∀ lam C (w : Str), w.length ≤ N lam C →
      ∃ step : RoundStep (F lam C).n, (F lam C).steps = [step] ∧
        ∃ y, runLayered step.circ (loadX step.inW (padEnc w) (zeroState (F lam C).n)) = basisAmplitudes y ∧
          step.outW.map y = List.ofFn (paddedBank (capacity.eval (N lam C)) (f w)) := by
  obtain ⟨M⟩ := hf
  let B := FiniteStackAlphabet.normalize M
  let _ (k : B.tm.K) : Fintype (B.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet M k
  let capacity := Polynomial.X + B.time * Polynomial.C (pushMax B.tm.m)
  let A := B.toTM2ComputableAux
  let cellCap := fun lam C => capacity.eval (N lam C)
  let timeCap := fun lam C => B.time.eval (N lam C)
  let F := fun lam C => uniformProver A (cellCap lam C) (timeCap lam C)
  have hBounds : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input ![cellCap lam C, timeCap lam C] := by
    obtain ⟨g, hg, hgs⟩ := hN
    obtain ⟨c, hc, hcs⟩ := polynomial_hasProgram (argument (k := 1) 0) capacity
    obtain ⟨t, ht, hts⟩ := polynomial_hasProgram (argument (k := 1) 0) B.time
    let packed := selfDelim ∘ g
    have hp : PolyTimeComputable packed := StringTransducers.selfDelim_polytime.comp hg
    refine ⟨fun w => tup [c (packed w), t (packed w)], (hc.comp hp).tup2 (ht.comp hp), fun lam C => ?_⟩
    have hInput : packed (commonInput lam C) = input ![N lam C] := by
      simp [packed, hgs, input, tup, List.ofFn_succ]
    change tup [c (packed (commonInput lam C)), t (packed (commonInput lam C))] = _
    rw [hInput, hcs, hts]
    rfl
  refine ⟨capacity, F, uniformProver_qpt A cellCap timeCap hBounds, fun lam C w hw => ?_⟩
  refine ⟨uniformStep A (cellCap lam C) (timeCap lam C), rfl, ?_⟩
  have hMono (p : Polynomial ℕ) : Monotone p.eval := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro a b h
      simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
    | monomial d c =>
      intro a b h
      simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)
  have ht : B.time.eval w.length ≤ timeCap lam C := hMono B.time hw
  have hc : w.length + timeCap lam C * pushMax B.tm.m ≤ cellCap lam C := by
    simpa only [cellCap, timeCap, capacity, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      using Nat.add_le_add_right hw (timeCap lam C * pushMax B.tm.m)
  obtain ⟨y, hy, hOut⟩ := roundStep_correct B w (cellCap lam C) (timeCap lam C) ht hc
  refine ⟨y, ?_, hOut⟩
  change runLayered (singletonLayers (circuit A (cellCap lam C) (timeCap lam C)))
    (loadX (roundStep A (cellCap lam C) (timeCap lam C)).inW (padEnc w)
      (zeroState (width A (cellCap lam C) (timeCap lam C)))) = basisAmplitudes y
  rw [singletonLayers_run]
  exact hy

end

end QSampVerif.BoundedStackExecution.Padded
