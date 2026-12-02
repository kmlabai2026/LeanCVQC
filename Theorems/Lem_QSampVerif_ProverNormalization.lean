import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Only the first `rounds` steps can affect an interaction of that length. -/
def Prover.takeSteps (P : Prover) (rounds : ℕ) : Prover := ⟨P.n, P.steps.take rounds⟩

private theorem runFrom_takeSteps (A : ClassicalParty) (P : Prover) (R : ℕ) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) (h : i + k ≤ R) :
    runFrom A (P.takeSteps R) z i k tr ψ = runFrom A P z i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom]
    rw [show (P.takeSteps R).steps[i]? = P.steps[i]? from
      List.getElem?_take_of_lt (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    cases hStep : P.steps[i]? with
    | none => exact ih _ _ _ (by omega)
    | some s =>
      apply Finset.sum_congr rfl
      intro a _
      exact ih _ _ _ (by omega)

/-- Discarding prover steps after the verifier stops preserves the entire output law. -/
theorem runParty_takeSteps (A : ClassicalParty) (P : Prover) (R : ℕ) (z : Option Str) :
    runParty A (P.takeSteps R) R z = runParty A P R z :=
  runFrom_takeSteps A P R z 0 R [] _ (by omega)

/-- The description of a truncated prover can have at most this many rounds, even when
empty rounds contribute no size in the published prover metric. -/
theorem Prover.takeSteps_length_le (P : Prover) (R : ℕ) : (P.takeSteps R).steps.length ≤ R := by
  simp [takeSteps]

theorem Prover.takeSteps_size_le (P : Prover) (R : ℕ) : (P.takeSteps R).size ≤ P.size := by
  let cost := fun s : RoundStep P.n => s.inW.length + numInstr s.circ + s.outW.length
  change P.n + ((P.steps.take R).map cost).sum ≤ P.n + (P.steps.map cost).sum
  have hSplit := congrArg (fun ls : List (RoundStep P.n) => (ls.map cost).sum)
    (List.take_append_drop R P.steps)
  rw [List.map_append, List.sum_append] at hSplit
  omega

/-- Serialize a circuit's gate order into layers with exactly one instruction apiece. -/
def singletonLayers {n : ℕ} (c : Layered n) : Layered n := c.flatten.map fun g => [g]

private theorem runLayered_eq_runLayer_flatten {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered c ψ = runLayer c.flatten ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    simp only [runLayered, List.foldl_cons, List.flatten_cons, runLayer, List.foldl_append]
    exact ih _

private theorem flatten_singletonLayers {n : ℕ} (c : Layered n) :
    (singletonLayers c).flatten = c.flatten := by
  unfold singletonLayers
  induction c.flatten with
  | nil => rfl
  | cons g gs ih => simp [ih]

theorem singletonLayers_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (singletonLayers c) ψ = runLayered c ψ := by
  simp only [runLayered_eq_runLayer_flatten, flatten_singletonLayers]

theorem singletonLayers_layerOk {n : ℕ} (c : Layered n) :
    ∀ l ∈ singletonLayers c, LayerOk l := by
  intro l hl
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hl
  simp [LayerOk]

theorem singletonLayers_numInstr {n : ℕ} (c : Layered n) :
    numInstr (singletonLayers c) = numInstr c := by
  simp only [numInstr, ← List.length_flatten, flatten_singletonLayers]

/-- Remove parallel grouping from an adversarial distinguisher without changing inputs. -/
def QDistinguisher.serialize (D : QDistinguisher) : QDistinguisher :=
  { D with circ := singletonLayers D.circ }

theorem QDistinguisher.serialize_accept (D : QDistinguisher) (z : Option Str) :
    D.serialize.accept z = D.accept z := by
  simp only [QDistinguisher.serialize, QDistinguisher.accept, singletonLayers_run]
  rfl

theorem QDistinguisher.serialize_size (D : QDistinguisher) :
    D.serialize.size = D.size := by
  simp only [QDistinguisher.serialize, QDistinguisher.size, singletonLayers_numInstr]

theorem QDistinguisher.serialize_valid (D : QDistinguisher) (h : D.inW.Nodup) :
    D.serialize.Valid := ⟨h, singletonLayers_layerOk D.circ⟩

private def RoundStep.serialize {n : ℕ} (s : RoundStep n) : RoundStep n :=
  { s with circ := singletonLayers s.circ }

/-- Group each gate of each round into a separate circuit layer. -/
def Prover.serialize (P : Prover) : Prover := ⟨P.n, P.steps.map RoundStep.serialize⟩

private theorem runFrom_serialize (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    runFrom A P.serialize z i k tr ψ = runFrom A P z i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom]
    rw [show P.serialize.steps[i]? = P.steps[i]?.map RoundStep.serialize from List.getElem?_map]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    cases hStep : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      simp only [Option.map_some, RoundStep.serialize]
      apply Finset.sum_congr rfl
      intro a _
      let tr' := tr ++ [(A.msg tr r, List.ofFn a)]
      let ψ' := loadX s.inW (padEnc (A.msg tr r)) ψ
      have hLayer := congrArg (fun φ : QState P.n =>
        runFrom A P.serialize z (i + 1) k tr' (project s.outW a φ))
        (singletonLayers_run s.circ ψ')
      exact hLayer.trans (ih _ _ _)

theorem runParty_serialize (A : ClassicalParty) (P : Prover) (R : ℕ) (z : Option Str) :
    runParty A P.serialize R z = runParty A P R z := runFrom_serialize A P z 0 R [] _

theorem Prover.serialize_size (P : Prover) : P.serialize.size = P.size := by
  simp only [serialize, size, List.map_map, Function.comp_def, RoundStep.serialize, singletonLayers_numInstr]

theorem Prover.serialize_valid (P : Prover) (h : ∀ s ∈ P.steps, s.inW.Nodup ∧ s.outW.Nodup) :
    P.serialize.Valid := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  exact ⟨(h u hu).1, (h u hu).2, singletonLayers_layerOk u.circ⟩

end QSampVerif
