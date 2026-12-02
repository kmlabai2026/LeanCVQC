import Theorems.Lem_QSampVerif_BoundedStackNativeSerialization
import Theorems.Lem_QSampVerif_BoundedStackNativeIteration
import Theorems.Lem_QSampVerif_NativeCopySerialization

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms.Complexity
open NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

private abbrev count (cap : ℕ) := fieldCount Γ Λ σ cap

omit [DecidableEq K] in
theorem nativeStepWidth_hasProgram {k : ℕ} (M : Λ → Stmt Γ Λ σ)
    {cap : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) :
    HasProgram (fun a => nativeStepWidth M (cap a)) := by
  let n := fun a => fieldCount Γ Λ σ (cap a)
  have hn : HasProgram n := fieldCount_hasProgram hCap
  exact add hn (add (add (add hn (mul hn (constant (lookupArity M)))) (constant (lookupArity M))) (constant 5))

private abbrev TimeSlot := Σ cap : ℕ, Σ t : ℕ, Fin t

private def stageArgs (d : TimeSlot) : Fin 3 → ℕ := ![d.1, d.2.1, d.2.2.val]

private theorem snoc_pair (a b c : ℕ) : Fin.snoc (![a, b] : Fin 2 → ℕ) c = ![a, b, c] := by
  funext i
  fin_cases i <;> rfl

omit [DecidableEq K] in
private theorem advanceCopy_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t (i : Fin t),
      f (input ![cap, t, i.val]) =
        encCirc (singletonLayers (NativeWireGather.circuit (advanceGather M cap t i))) := by
  let L (d : TimeSlot) := advanceGather M d.1 d.2.1 d.2.2
  let wires (d : TimeSlot) (j : Fin (count (Γ := Γ) (Λ := Λ) (σ := σ) d.1)) :=
    NativeWireGather.pairEmbedding ((L d).input j) ((L d).output j) ((L d).disjoint j j)
  let n (a : Fin 4 → ℕ) := count (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  let w (a : Fin 4 → ℕ) := nativeStepWidth M (a 0)
  let value (b : Fin 2) (a : Fin 4 → ℕ) :=
    if b = 0 then n a + a 3 + w a * a 2 else a 3 + w a * (a 2 + 1)
  have hn : HasProgram n := fieldCount_hasProgram (argument 0)
  have hw : HasProgram w := nativeStepWidth_hasProgram M (argument 0)
  have hValue (b : Fin 2) : HasProgram (value b) := by
    by_cases hb : b = 0
    · simp only [value, if_pos hb]
      exact add (add hn (argument 3)) (mul hw (argument 2))
    · simp only [value, if_neg hb]
      exact add (argument 3) (mul hw (add (argument 2) (constant 1)))
  have he (d : TimeSlot) (j : Fin (count (Γ := Γ) (Λ := Λ) (σ := σ) d.1)) (b : Fin 2) :
      value b (Fin.snoc (stageArgs d) j.val) = (wires d j b).val := by
    have h0 : Fin.snoc (α := fun _ : Fin 4 => ℕ) (stageArgs d) j.val 0 = d.1 := rfl
    have h2 : Fin.snoc (α := fun _ : Fin 4 => ℕ) (stageArgs d) j.val 2 = d.2.2.val := rfl
    have h3 : Fin.snoc (α := fun _ : Fin 4 => ℕ) (stageArgs d) j.val 3 = j.val := rfl
    by_cases hb : b = 0
    · subst b
      simp only [value, if_pos rfl, n, w, h0, h2, h3]
      rfl
    · simp only [value, if_neg hb, w, h0, h2, h3]
      change _ = (if b = 0 then (L d).input j else (L d).output j).val
      rw [if_neg hb]
      rfl
  let nRows (a : Fin 3 → ℕ) := count (Γ := Γ) (Λ := Λ) (σ := σ) (a 0)
  have hRows : HasProgram nRows := fieldCount_hasProgram (argument 0)
  obtain ⟨f, hf, hs⟩ := NativeCopySerialization.circuit_polytime stageArgs hRows wires value hValue he
  refine ⟨f, hf, fun cap t i => ?_⟩
  have ho := hs ⟨cap, t, i⟩
  change f (input ![cap, t, i.val]) = _ at ho
  rw [ho]
  have h := NativeCopySerialization.circuit_eq_gather (L ⟨cap, t, i⟩) (fun _ => rfl)
  change NativeCopySerialization.circuit (wires ⟨cap, t, i⟩) =
    NativeWireGather.circuit (advanceGather M cap t i) at h
  exact congrArg (fun v => encCirc (singletonLayers v)) h

private theorem flatten_singletonLayers {n : ℕ} (c : Layered n) :
    (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

private theorem flatten_embedCircuit {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  rw [Steane.embedCircuit, List.map_flatten]

private theorem serialize_step_shift (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t (i : Fin t),
      f (input ![cap, t, i.val]) =
        encCirc (singletonLayers (Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap))) := by
  obtain ⟨step, hStep, hs⟩ := nativeStep_polytime M
  obtain ⟨offset, hOffset, ho⟩ := offsetCircuit_polytime
  obtain ⟨extract, hExtract, hx⟩ := argument (k := 3) 0
  have hShift := mul (nativeStepWidth_hasProgram M (argument (k := 3) 0)) (argument (k := 3) 2)
  obtain ⟨shift, hShift, hBase⟩ := hShift
  refine ⟨offset ∘ (fun w => tup [shift w, step (extract w)]),
    hOffset.comp (hShift.tup2 (hStep.comp hExtract)), fun cap t i => ?_⟩
  change offset (tup [shift (input ![cap, t, i.val]), step (extract (input ![cap, t, i.val]))]) = _
  rw [hBase, hx, hs]
  let base := nativeStepWidth M cap * i.val
  have hb : base + nativeStepWidth M cap ≤ historyWidth M cap t := by
    dsimp [base]
    rw [← Nat.mul_succ, Nat.mul_comm (nativeStepWidth M cap) (i.val + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : wireOffset base hb = historyBox M cap t i.castSucc := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    change base + j.val = j.val + base
    omega
  change offset (tup [unary base, encCirc (singletonLayers (nativeStep M cap))]) = _
  rw [ho _ _ base hb, he]
  apply congrArg encCirc
  change ((Steane.embedCircuit (historyBox M cap t i.castSucc) (singletonLayers (nativeStep M cap))).flatten.map
    (fun g => [g])) =
    (Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap)).flatten.map (fun g => [g])
  rw [flatten_embedCircuit, flatten_singletonLayers, ← flatten_embedCircuit]

private def stageParts (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) : List (Layered (historyWidth M cap t)) :=
  [singletonLayers (Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap)),
   singletonLayers (NativeWireGather.circuit (advanceGather M cap t i))]

/-- Generate the bounded native history by serializing every transition in
its own workspace and copying its output into the next slot. -/
theorem historyCircuit_polytime (M : Λ → Stmt Γ Λ σ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (historyCircuit M cap t)) := by
  obtain ⟨step, hStep, hs⟩ := serialize_step_shift M
  obtain ⟨copy, hCopy, hc⟩ := advanceCopy_polytime M
  obtain ⟨stages, hStages, hAll⟩ := NativeTemplateStream.indexedTupleRows_polytime
    (hStep.tup2 hCopy) (argument (k := 2) 1)
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ stages, hJoin.comp hStages, fun cap t => ?_⟩
  have hCode : stages (input ![cap, t]) =
      tup (((List.finRange t).flatMap (stageParts M cap t)).map encCirc) := by
    rw [hAll]
    change (List.range t).flatMap _ = _
    rw [← TicketRows.finRange_values, List.flatMap_map, List.map_flatMap, tup, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i hi
    rw [snoc_pair, hs cap t i, hc cap t i]
    rfl
  change join (stages (input ![cap, t])) = _
  rw [hCode, hj, historyCircuit_eq_stages]
  have hFlat (slots : List (Fin t)) : (slots.flatMap (stageParts M cap t)).flatten.flatten =
      (slots.flatMap (historyStage M cap t)).flatten := by
    induction slots with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, List.flatten_append, stageParts, List.flatten_cons, List.flatten_nil,
        List.append_nil, flatten_singletonLayers, historyStage, ih]
  simp only [singletonLayers, hFlat]

end

end QSampVerif.BoundedStackExecution
