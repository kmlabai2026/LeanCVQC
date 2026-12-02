import Theorems.Lem_QSampVerif_BoundedStackPaddedCircuit
import Theorems.Lem_QSampVerif_BoundedStackPaddedCodecSerialization
import Theorems.Lem_QSampVerif_BoundedStackHistorySerialization

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms.Complexity Turing E261Clock NativeRoundSerializer UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

theorem inputWidth_hasProgram {k : ℕ} {cap : (Fin k → ℕ) → ℕ} (hc : HasProgram cap) :
    HasProgram (fun a => inputCodecWidth A (cap a)) := by
  let C := fun a => fieldCount A.tm.Γ A.tm.Λ A.tm.σ (cap a)
  have hC : HasProgram C := fieldCount_hasProgram hc
  exact add (mul (constant 2) hc)
    (add (add (add hC (mul hC (constant 2))) (constant 2)) (constant 5))

theorem historyWidth_hasProgram {k : ℕ} {cap t : (Fin k → ℕ) → ℕ}
    (hc : HasProgram cap) (ht : HasProgram t) :
    HasProgram (fun a => historyWidth A.tm.m (cap a) (t a)) :=
  mul (add ht (constant 1)) (nativeStepWidth_hasProgram A.tm.m hc)

private abbrev count (cap : ℕ) := fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

private def copyLayout (start : Bool) (cap t : ℕ) :
    NativeWireGather.Layout (width A cap t) (count A cap) (count A cap) :=
  if start then startCopy A cap t else finishCopy A cap t

private theorem copyCircuit_polytime (start : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (NativeWireGather.circuit (copyLayout A start cap t))) := by
  let D := ℕ × ℕ
  let args (d : D) : Fin 2 → ℕ := ![d.1, d.2]
  let L (d : D) := copyLayout A start d.1 d.2
  let e (d : D) (i : Fin (count A d.1)) :=
    NativeWireGather.pairEmbedding ((L d).input i) ((L d).output i) ((L d).disjoint i i)
  let inW (a : Fin 3 → ℕ) := inputCodecWidth A (a 0)
  let runW (a : Fin 3 → ℕ) := historyWidth A.tm.m (a 0) (a 1)
  let stepW (a : Fin 3 → ℕ) := nativeStepWidth A.tm.m (a 0)
  let src (a : Fin 3 → ℕ) := if start then 2 * a 0 + a 2 else inW a + (a 2 + stepW a * a 1)
  let dst (a : Fin 3 → ℕ) := if start then inW a + a 2 else inW a + runW a + a 2
  let value (j : Fin 2) (a : Fin 3 → ℕ) := if j = 0 then src a else dst a
  have hI : HasProgram inW := inputWidth_hasProgram A (argument 0)
  have hR : HasProgram runW := historyWidth_hasProgram A (argument 0) (argument 1)
  have hS : HasProgram stepW := nativeStepWidth_hasProgram A.tm.m (argument 0)
  have hValue : ∀ j, HasProgram (value j) := by
    intro j
    by_cases hj : j = 0
    · cases start
      · simp only [value, if_pos hj, src, Bool.false_eq_true, if_false]
        exact add hI (add (argument 2) (mul hS (argument 1)))
      · simp only [value, if_pos hj, src, if_true]
        exact add (mul (constant 2) (argument 0)) (argument 2)
    · cases start
      · simp only [value, if_neg hj, dst, Bool.false_eq_true, if_false]
        exact add (add hI hR) (argument 2)
      · simp only [value, if_neg hj, dst, if_true]
        exact add hI (argument 2)
  have hPlacement (d : D) (i : Fin (count A d.1)) (j : Fin 2) :
      value j (Fin.snoc (args d) i.val) = (e d i j).val := by
    have h0 : Fin.snoc (α := fun _ : Fin 3 => ℕ) (args d) i.val 0 = d.1 := rfl
    have h1 : Fin.snoc (α := fun _ : Fin 3 => ℕ) (args d) i.val 1 = d.2 := rfl
    have h2 : Fin.snoc (α := fun _ : Fin 3 => ℕ) (args d) i.val 2 = i.val := rfl
    by_cases h : j = 0
    · subst j
      cases start
      · simp only [value, if_pos rfl, src, Bool.false_eq_true, if_false, h0, h1, h2, inW, stepW]
        rfl
      · simp only [value, if_pos rfl, src, if_true, h0, h2]
        rfl
    · simp only [value, if_neg h]
      change _ = (if j = 0 then (L d).input i else (L d).output i).val
      rw [if_neg h]
      cases start
      · simp only [dst, Bool.false_eq_true, if_false, h0, h1, h2, inW, runW]
        rfl
      · simp only [dst, if_true, h0, h2, inW]
        change inputCodecWidth A d.1 + i.val =
          inputCodecWidth A d.1 + (i.val + nativeStepWidth A.tm.m d.1 * 0)
        rw [Nat.mul_zero, Nat.add_zero]
  let n (a : Fin 2 → ℕ) := count A (a 0)
  have hn : HasProgram n := fieldCount_hasProgram (argument 0)
  obtain ⟨f, hf, hs⟩ := NativeCopySerialization.circuit_polytime args hn e value hValue hPlacement
  refine ⟨f, hf, fun cap t => ?_⟩
  have h := hs (cap, t)
  have hRoute : ∀ j, (L (cap, t)).route j = some j := by
    intro j
    cases start <;> rfl
  have he := NativeCopySerialization.circuit_eq_gather (L (cap, t)) hRoute
  exact h.trans (congrArg (fun p => encCirc (singletonLayers p)) he)

private theorem flatten_singletons {n : ℕ} (p : Layered n) :
    (singletonLayers p).flatten = p.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' p.flatten

private theorem flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n) :
    (Steane.embedCircuit e p).flatten = p.flatten.map (Steane.embedInstr e) := by
  rw [Steane.embedCircuit, List.map_flatten]

private theorem prefixParameter_polytime {target : ℕ → Str}
    (hf : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = target cap) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap (_t : ℕ), f (input ![cap, _t]) = target cap := by
  obtain ⟨f, hp, hf⟩ := hf
  obtain ⟨first, hFirst, hF⟩ := argument (k := 2) 0
  refine ⟨f ∘ first, hp.comp hFirst, fun cap t => ?_⟩
  change f (first (input ![cap, t])) = _
  rw [hF]
  exact hf cap

private theorem embed_polytime {localW ambientW : ℕ → ℕ → ℕ}
    (p : ∀ cap t, Layered (localW cap t)) (e : ∀ cap t, Fin (localW cap t) ↪ Fin (ambientW cap t))
    (base : ℕ → ℕ → ℕ) (hb : HasProgram (fun a : Fin 2 → ℕ => base (a 0) (a 1)))
    (hFits : ∀ cap t, base cap t + localW cap t ≤ ambientW cap t)
    (he : ∀ cap t j, (e cap t j).val = base cap t + j.val)
    (hf : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (p cap t))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (Steane.embedCircuit (e cap t) (p cap t))) := by
  obtain ⟨f, hF, hs⟩ := hf
  obtain ⟨b, hB, hBase⟩ := hb
  obtain ⟨move, hMove, hm⟩ := offsetCircuit_polytime
  refine ⟨move ∘ (fun w => tup [b w, f w]), hMove.comp (hB.tup2 hF), fun cap t => ?_⟩
  change move (tup [b (input ![cap, t]), f (input ![cap, t])]) = _
  rw [hBase, hs]
  change move (tup [unary (base cap t), encCirc (singletonLayers (p cap t))]) = _
  rw [hm _ _ (base cap t) (hFits cap t)]
  have hw : wireOffset (base cap t) (hFits cap t) = e cap t := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    exact (he cap t j).symm
  rw [hw]
  apply congrArg encCirc
  change ((Steane.embedCircuit (e cap t) (singletonLayers (p cap t))).flatten.map (fun g => [g])) =
    ((Steane.embedCircuit (e cap t) (p cap t)).flatten.map (fun g => [g]))
  rw [flatten_embed, flatten_singletons, ← flatten_embed]

private def placedParts (cap t : ℕ) : List (Layered (width A cap t)) :=
  [singletonLayers (Steane.embedCircuit (frontend A cap t) (inputCodec A cap)),
   singletonLayers (NativeWireGather.circuit (startCopy A cap t)),
   singletonLayers (Steane.embedCircuit (worker A cap t) (historyCircuit A.tm.m cap t)),
   singletonLayers (NativeWireGather.circuit (finishCopy A cap t)),
   singletonLayers (Steane.embedCircuit (backend A cap t) (outputCodec A cap))]

/-- Uniform native serialization of the entire bounded padded simulator, from
its unary cell capacity and step bound. Its code is independent of the loaded input. -/
theorem circuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (circuit A cap t)) := by
  obtain ⟨front, hFront, hFrontSpec⟩ := embed_polytime (fun c _ => inputCodec A c) (frontend A)
    (fun _ _ => 0) (constant 0) (fun _ _ => by omega) (fun _ _ j => by
        change j.val = 0 + j.val
        simp) (prefixParameter_polytime (inputCodec_polytime A))
  obtain ⟨beginCopy, hBegin, hBeginSpec⟩ := copyCircuit_polytime A true
  obtain ⟨middle, hMiddle, hMiddleSpec⟩ := embed_polytime (historyCircuit A.tm.m) (worker A)
    (fun c _ => inputCodecWidth A c) (inputWidth_hasProgram A (argument 0))
    (fun _ _ => by omega) (fun _ _ _ => rfl) (historyCircuit_polytime A.tm.m)
  obtain ⟨endCopy, hEnd, hEndSpec⟩ := copyCircuit_polytime A false
  obtain ⟨back, hBack, hBackSpec⟩ := embed_polytime (fun c _ => outputCodec A c) (backend A)
    (fun c t => inputCodecWidth A c + historyWidth A.tm.m c t)
    (add (inputWidth_hasProgram A (argument 0)) (historyWidth_hasProgram A (argument 0) (argument 1)))
    (fun _ _ => le_rfl) (fun _ _ _ => rfl) (prefixParameter_polytime (outputCodec_polytime A))
  let fs := [front, beginCopy, middle, endCopy, back]
  have hTuple : PolyTimeComputable (fun w => tup (fs.map fun f => f w)) := by
    apply tuple_polytime
    intro f hf
    simp [fs] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hFront
    · exact hBegin
    · exact hMiddle
    · exact hEnd
    · exact hBack
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ (fun w => tup (fs.map fun f => f w)), hJoin.comp hTuple, fun cap t => ?_⟩
  have hFrame : tup (fs.map fun f => f (input ![cap, t])) = tup ((placedParts A cap t).map encCirc) := by
    simp [fs, placedParts, hFrontSpec, hBeginSpec, hMiddleSpec, hEndSpec, hBackSpec, copyLayout]
  change join (tup (fs.map fun f => f (input ![cap, t]))) = _
  rw [hFrame, hj]
  have hFlat : (placedParts A cap t).flatten.flatten = (circuit A cap t).flatten := by
    simp only [placedParts, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append,
      flatten_singletons, circuit, List.append_assoc]
  simp only [singletonLayers, hFlat]

end

end QSampVerif.BoundedStackExecution.Padded
