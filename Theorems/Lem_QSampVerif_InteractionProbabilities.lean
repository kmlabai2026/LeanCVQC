import Definitions.Def_QSampVerif_ClassicalVerifier
import Definitions.Def_QSampVerif_QDistinguisher
import Theorems.Thm_QSampVerif_runLayered_preserves_born_weight

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The total Born weight of an unnormalized state vector. -/
noncomputable def bornWeight {α : Type*} [Fintype α] (ψ : α → ℂ) : ℝ :=
  ∑ y, ‖ψ y‖ ^ 2

private lemma bornWeight_runLayered {n : ℕ} (c : Layered n) (ψ : QState n) :
    bornWeight (runLayered c ψ) = bornWeight ψ :=
  runLayered_preserves_born_weight c ψ

/-- Loading a classical message permutes the basis and preserves Born weight. -/
theorem bornWeight_loadX {n : ℕ} (w : List (Fin n)) (m : Str) (ψ : QState n) :
    bornWeight (loadX w m ψ) = bornWeight ψ := by
  let flip (y : Qubits n) : Qubits n := fun i => xor (y i) (xmask w m i)
  have hflip : Function.Involutive flip := by
    intro y
    funext i
    change xor (xor (y i) (xmask w m i)) (xmask w m i) = y i
    cases y i <;> cases xmask w m i <;> rfl
  exact Fintype.sum_equiv hflip.toPerm _ _ (fun _ => rfl)

/-- The outcome of reading the listed wires is unique for every basis state. -/
theorem bornWeight_sum_project {n : ℕ} (w : List (Fin n)) (ψ : QState n) :
    ∑ a : Qubits w.length, bornWeight (project w a ψ) = bornWeight ψ := by
  simp only [bornWeight, project]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let a : Qubits w.length := fun j => y (w.get j)
  rw [Finset.sum_eq_single a]
  · simp [a]
  · intro b _ hb
    have h : ¬ ∀ j : Fin w.length, y (w.get j) = b j :=
      fun h => hb (funext h).symm
    simp only [if_neg h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · simp

/-- The initial basis vector is normalized. -/
theorem bornWeight_zeroState (n : ℕ) : bornWeight (zeroState n) = 1 := by
  classical
  simp [bornWeight, zeroState, apply_ite, ite_pow]

private lemma uniform_average_const (n : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Qubits n, x = x := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀
      (by positivity : (2 : ℝ) ^ n ≠ 0)]

/-- The probabilities of all possible output strings, including rejection, sum to the
weight of the incoming state. -/
theorem runFrom_hasSum (A : ClassicalParty) (P : Prover)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    HasSum (fun z => runFrom A P z i k tr ψ) (bornWeight ψ) := by
  induction k generalizing i tr ψ with
  | zero =>
    simpa only [runFrom, mul_ite, mul_one, mul_zero, bornWeight, eq_comm] using
      hasSum_ite_eq (A.out tr) (bornWeight ψ)
  | succ k ih =>
    rw [← uniform_average_const (A.coins tr) (bornWeight ψ)]
    simp only [runFrom]
    refine (hasSum_sum ?_).mul_left _
    intro r _
    cases h : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      rw [← bornWeight_loadX s.inW (padEnc (A.msg tr r)) ψ,
        ← bornWeight_runLayered s.circ, ← bornWeight_sum_project s.outW]
      exact hasSum_sum fun a _ => ih _ _ _

theorem runFrom_nonneg (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    0 ≤ runFrom A P z i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero =>
    rw [runFrom]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by split <;> positivity)
  | succ k ih =>
    rw [runFrom]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
    split
    · exact ih _ _ _
    · exact Finset.sum_nonneg fun a _ => ih _ _ _

/-- The output of the verifier is a normalized distribution. -/
theorem outDist_hasSum (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    HasSum (outDist V P lam C) 1 := by
  let x := commonInput lam C
  rw [← uniform_average_const (V.coinLen x) (1 : ℝ)]
  unfold outDist
  refine (hasSum_sum fun r _ => ?_).mul_left _
  rw [← bornWeight_zeroState P.n]
  exact runFrom_hasSum _ _ _ _ _ _

theorem outDist_nonneg (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (z : Option Str) : 0 ≤ outDist V P lam C z := by
  unfold outDist runParty
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => runFrom_nonneg _ _ _ _ _ _ _)

/-- Sum the accepted branches of a distribution and its rejection atom. -/
theorem hasSum_option_real {α : Type*} (f : Option α → ℝ) {s : ℝ}
    (hs : HasSum (fun a => f (some a)) s) :
    HasSum f (s + f none) := by
  let e := Equiv.optionEquivSumPUnit.{0} α
  have hn : HasSum (fun _ : PUnit.{1} => f none) (f none) := hasSum_unique _
  have h : HasSum (fun x => f (e.symm x)) (s + f none) := hs.sum hn
  exact e.symm.hasSum_iff.mp h

/-- The accepted and rejected probabilities exhaust the verifier output distribution. -/
theorem acceptProb_add_reject (V : ClassicalVerifier) (P : Prover) (lam : ℕ)
    (C : TargetCircuit) : acceptProb V P lam C + outDist V P lam C none = 1 := by
  have h := outDist_hasSum V P lam C
  have h_some := h.summable.comp_injective (Option.some_injective Str)
  exact (hasSum_option_real (outDist V P lam C) h_some.hasSum).unique h

theorem acceptProb_bounds (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    0 ≤ acceptProb V P lam C ∧ acceptProb V P lam C ≤ 1 := by
  refine ⟨tsum_nonneg fun s => outDist_nonneg V P lam C (some s), ?_⟩
  linarith [acceptProb_add_reject V P lam C, outDist_nonneg V P lam C none]

theorem TargetCircuit.outputDist_nonneg (C : TargetCircuit) (y : Qubits C.outW.length) :
    0 ≤ C.outputDist y :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem TargetCircuit.sum_outputDist (C : TargetCircuit) : ∑ y, C.outputDist y = 1 := by
  let ψ := runLayered C.circ (zeroState C.n)
  have h (y : Qubits C.outW.length) : C.outputDist y = bornWeight (project C.outW y ψ) := by
    unfold TargetCircuit.outputDist bornWeight project
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp_all [ψ]
  simp only [h, bornWeight_sum_project, ψ, bornWeight_runLayered, bornWeight_zeroState]

theorem TargetCircuit.pushSome_nonneg (C : TargetCircuit) (z : Option Str) : 0 ≤ C.pushSome z := by
  cases z with
  | none => exact le_rfl
  | some s =>
    exact Finset.sum_nonneg fun y _ => by
      split
      · exact C.outputDist_nonneg y
      · exact le_rfl

theorem TargetCircuit.pushSome_hasSum_some (C : TargetCircuit) :
    HasSum (fun s => C.pushSome (some s)) 1 := by
  change HasSum (fun s => ∑ y : Qubits C.outW.length,
    if List.ofFn y = s then C.outputDist y else 0) 1
  rw [← C.sum_outputDist]
  exact hasSum_sum fun y _ => by
    simpa only [eq_comm] using hasSum_ite_eq (List.ofFn y) (C.outputDist y)

/-- The target's Born distribution on verifier outputs is normalized. -/
theorem TargetCircuit.pushSome_hasSum (C : TargetCircuit) : HasSum C.pushSome 1 := by
  simpa only [TargetCircuit.pushSome, add_zero] using
    hasSum_option_real C.pushSome C.pushSome_hasSum_some

/-- The ideal experiment has exactly the same rejection probability as the interaction. -/
theorem idealDist_none (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    idealDist V P lam C none = outDist V P lam C none := by
  change 1 - acceptProb V P lam C = outDist V P lam C none
  linarith [acceptProb_add_reject V P lam C]

/-- The ideal experiment also gives a normalized distribution. -/
theorem idealDist_hasSum (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) :
    HasSum (idealDist V P lam C) 1 := by
  have h := hasSum_option_real (idealDist V P lam C)
    (C.pushSome_hasSum_some.mul_left (acceptProb V P lam C))
  simpa only [idealDist, mul_one, add_sub_cancel] using h

theorem idealDist_nonneg (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (z : Option Str) : 0 ≤ idealDist V P lam C z := by
  cases z with
  | none => simpa only [idealDist_none] using outDist_nonneg V P lam C none
  | some s => exact mul_nonneg (acceptProb_bounds V P lam C).1 (C.pushSome_nonneg (some s))

/-- Gates and input loading are norm preserving, so the outcome of a distinguisher is an effect
on the classical output alphabet. -/
theorem QDistinguisher.accept_bounds (D : QDistinguisher) (z : Option Str) :
    0 ≤ D.accept z ∧ D.accept z ≤ 1 := by
  let ψ := runLayered D.circ (loadX D.inW (padEnc (encOpt z)) (zeroState D.n))
  change 0 ≤ (∑ y, if y D.outWire then ‖ψ y‖ ^ 2 else 0) ∧ _
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  calc
    _ ≤ bornWeight ψ := Finset.sum_le_sum fun _ _ => by
      split
      · exact le_rfl
      · positivity
    _ = 1 := by
      simp only [ψ, bornWeight_runLayered, bornWeight_loadX, bornWeight_zeroState]

end QSampVerif
