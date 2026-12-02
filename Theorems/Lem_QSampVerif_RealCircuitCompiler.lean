import Theorems.Lem_QSampVerif_RealCompilerReadout
import Theorems.Lem_QSampVerif_RealCompilerPrecision
import Theorems.Lem_QSampVerif_RealTicketMatrix
import Theorems.Lem_QSampVerif_ProverNormalization

set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Place an elementary compiled instruction on the global register. All T calls use the same
precision word and share a phase wire and workspace. -/
def compileRealInstr {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits))) :
    Instr n → List (RealInstr (ambientWidth n bits))
  | .h i => [.h (ambientData n bits i)]
  | .s i => RealInstr.czWord (ambientData n bits i) (ambientPhase n bits) (ambientSpare n bits) ++
      RealInstr.cxWord (ambientData n bits i) (ambientPhase n bits) (ambientSpare n bits)
  | .t i => tWord.map (RealInstr.embed (placement bits i))
  | .x i => RealInstr.xWord (ambientData n bits i) (ambientZero n bits) (ambientSpare n bits)
  | .cnot i j _ => RealInstr.cxWord (ambientData n bits i) (ambientData n bits j) (ambientSpare n bits)

/-- Apply the instruction compiler in execution order. -/
def compileRealCircuit {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (c : List (Instr n)) : List (RealInstr (ambientWidth n bits)) :=
  c.flatMap (compileRealInstr bits tWord)

theorem compileRealInstr_length {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits))) (g : Instr n) :
    (compileRealInstr bits tWord g).length ≤ max 30 tWord.length := by
  cases g <;> simp [compileRealInstr]

theorem compileRealCircuit_length {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (c : List (Instr n)) : (compileRealCircuit bits tWord c).length ≤ c.length * max 30 tWord.length := by
  induction c with
  | nil => simp [compileRealCircuit]
  | cons g gs ih =>
    change (compileRealInstr bits tWord g ++ compileRealCircuit bits tWord gs).length ≤
      (gs.length + 1) * max 30 tWord.length
    rw [List.length_append, Nat.add_mul, one_mul]
    have h := compileRealInstr_length bits tWord g
    omega

private theorem embed_distinct {m n : ℕ} (wire : Fin m ↪ Fin n) (g : RealInstr m)
    (h : g.DistinctWires) : (g.embed wire).DistinctWires := by
  cases g with
  | h => trivial
  | ccz i j k => exact ⟨wire.injective.ne h.1, wire.injective.ne h.2.1, wire.injective.ne h.2.2⟩

theorem compileRealInstr_distinct {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (hT : ∀ k ∈ tWord, k.DistinctWires) (g : Instr n) :
    ∀ k ∈ compileRealInstr bits tWord g, k.DistinctWires := by
  cases g with
  | h i => simp [compileRealInstr, RealInstr.DistinctWires]
  | s i =>
    intro k hk
    simp only [compileRealInstr, List.mem_append] at hk
    rcases hk with hk | hk
    · exact RealInstr.czWord_distinct _ _ _ (ambientData_ne_phase n bits i)
        (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits) k hk
    · exact RealInstr.cxWord_distinct _ _ _ (ambientData_ne_phase n bits i)
        (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits) k hk
  | t i =>
    intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact embed_distinct _ _ (hT a ha)
  | x i =>
    have hI : ambientData n bits i ≠ ambientZero n bits :=
      fun h => ambientData_not_mem_blank n bits i (h ▸ ambientZero_mem_blank n bits)
    exact RealInstr.xWord_distinct _ _ _ hI (ambientData_ne_spare n bits i) (ambientZero_ne_spare n bits)
  | cnot i j hij =>
    exact RealInstr.cxWord_distinct _ _ _ ((ambientData n bits).injective.ne hij)
      (ambientData_ne_spare n bits i) (ambientData_ne_spare n bits j)

theorem compileRealCircuit_distinct {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (hT : ∀ k ∈ tWord, k.DistinctWires) (c : List (Instr n)) :
    ∀ k ∈ compileRealCircuit bits tWord c, k.DistinctWires := by
  intro k hk
  obtain ⟨g, _, hk⟩ := List.mem_flatMap.mp hk
  exact compileRealInstr_distinct bits tWord hT g k hk

private abbrev workspaceState {n : ℕ} (bits : ℕ) (ψ : QState n) : Qubits (ambientWidth n bits) → ℝ :=
  rebitWithWorkspace (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) ψ

private noncomputable def workspaceVec {n : ℕ} (bits : ℕ) (ψ : QState n) :
    EuclideanSpace ℝ (Qubits (ambientWidth n bits)) := WithLp.toLp 2 (workspaceState bits ψ)

private noncomputable def logicalVec {n : ℕ} (ψ : QState n) : EuclideanSpace ℝ (Qubits n × Bool) :=
  WithLp.toLp 2 (realifyState ψ)

private theorem norm_logicalVec_sq {n : ℕ} (ψ : QState n) :
    ‖logicalVec ψ‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [logicalVec, WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  simp only [realifyState_marginal]

private theorem norm_logicalVec_gate {n : ℕ} (g : Instr n) (ψ : QState n) :
    ‖logicalVec (g.apply ψ)‖ = ‖logicalVec ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_logicalVec_sq, norm_logicalVec_sq]
  exact runLayered_preserves_born_weight [[g]] ψ

/-- A certified initialized T approximation suffices for every target instruction.
The four Clifford instructions are exact. -/
theorem compileRealInstr_error {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hT : ∀ v : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix tWord) (Matrix.toEuclideanLin (initialization bits) v) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) v)‖ ≤ ε * ‖v‖)
    (g : Instr n) (ψ : QState n) :
    ‖RealInstr.wordCLM (compileRealInstr bits tWord g) (workspaceVec bits ψ) -
      workspaceVec bits (g.apply ψ)‖ ≤ ε * ‖logicalVec ψ‖ := by
  rw [RealInstr.wordCLM_eq_evalWord]
  simp only [workspaceVec, WithLp.ofLp_toLp]
  cases g with
  | h i =>
    have h := rebitWithWorkspace_h (ambientData n bits) (ambientPhase n bits) (ambientBlank n bits) i
      (ambientData_ne_phase n bits i) (ambientData_not_mem_blank n bits i) ψ
    simp only [compileRealInstr, RealInstr.evalWord_singleton, h, sub_self, norm_zero]
    positivity
  | s i =>
    have h := rebitWithWorkspace_s (ambientData n bits) (ambientPhase n bits) (ambientSpare n bits)
      (ambientBlank n bits) i (ambientData_ne_phase n bits) (ambientPhase_not_mem_blank n bits)
      (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits) ψ
    simp only [compileRealInstr, h, sub_self, norm_zero]
    positivity
  | t i => exact norm_rebitWithWorkspace_t_sub_le bits i tWord ε hε hT ψ
  | x i =>
    have h := rebitWithWorkspace_x (ambientData n bits) (ambientPhase n bits) (ambientZero n bits)
      (ambientSpare n bits) (ambientBlank n bits) i (ambientData_ne_phase n bits i)
      (ambientData_not_mem_blank n bits i) (ambientZero_mem_blank n bits) (ambientData_ne_spare n bits i)
      (ambientZero_ne_spare n bits) ψ
    simp only [compileRealInstr, h, sub_self, norm_zero]
    positivity
  | cnot i j hij =>
    have h := rebitWithWorkspace_cnot (ambientData n bits) (ambientPhase n bits) (ambientSpare n bits)
      (ambientBlank n bits) i j hij (ambientData_ne_phase n bits j) (ambientData_not_mem_blank n bits j)
      (ambientData_ne_spare n bits i) (ambientData_ne_spare n bits j) ψ
    simp only [compileRealInstr, h, sub_self, norm_zero]
    positivity

private theorem wordCLM_append_eval {n : ℕ} (u v : List (RealInstr n))
    (x : EuclideanSpace ℝ (Qubits n)) :
    RealInstr.wordCLM (u ++ v) x = RealInstr.wordCLM v (RealInstr.wordCLM u x) := by
  simp only [RealInstr.wordCLM_eq_evalWord, RealInstr.evalWord_append]

/-- Hybrid estimate for the full compiled word. Every approximate physical gate is
norm preserving on the entire register. The local approximation only needs to be proved
on ideal prefix states, where all workspace is still clean. -/
theorem compileRealCircuit_error {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hT : ∀ v : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix tWord) (Matrix.toEuclideanLin (initialization bits) v) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) v)‖ ≤ ε * ‖v‖)
    (c : List (Instr n)) (ψ : QState n) (v : EuclideanSpace ℝ (Qubits (ambientWidth n bits))) :
    ‖RealInstr.wordCLM (compileRealCircuit bits tWord c) v - workspaceVec bits (runLayer c ψ)‖ ≤
      ‖v - workspaceVec bits ψ‖ + (c.length : ℝ) * ε * ‖logicalVec ψ‖ := by
  induction c generalizing v ψ with
  | nil => simp [compileRealCircuit, runLayer, RealInstr.wordCLM_eq_evalWord]
  | cons g gs ih =>
    let U := RealInstr.wordCLM (compileRealInstr bits tWord g)
    have hStep : ‖U v - workspaceVec bits (g.apply ψ)‖ ≤
        ‖v - workspaceVec bits ψ‖ + ε * ‖logicalVec ψ‖ := by
      rw [show U v - workspaceVec bits (g.apply ψ) =
        U (v - workspaceVec bits ψ) + (U (workspaceVec bits ψ) - workspaceVec bits (g.apply ψ)) by
          rw [map_sub]
          abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ (compileRealInstr_error bits tWord ε hε hT g ψ))
      exact (RealInstr.norm_wordCLM_apply _ _).le
    change ‖RealInstr.wordCLM (compileRealInstr bits tWord g ++ compileRealCircuit bits tWord gs) v -
        workspaceVec bits (runLayer gs (g.apply ψ))‖ ≤ _
    rw [wordCLM_append_eval]
    refine (ih (g.apply ψ) (U v)).trans ?_
    rw [norm_logicalVec_gate]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (‖v - workspaceVec bits ψ‖ + ε * ‖logicalVec ψ‖) +
          (gs.length : ℝ) * ε * ‖logicalVec ψ‖ := add_le_add hStep le_rfl
      _ = _ := by ring

/-- The physical output law, starting the real word on the all-zero computational basis. -/
noncomputable def compiledReadoutLaw (C : TargetCircuit) (bits : ℕ)
    (tWord : List (RealInstr (width bits))) : Option Str → ℝ :=
  realBornReadout
    (WithLp.toLp 2 (RealInstr.run (compileRealCircuit bits tWord C.circ.flatten) (fun _ => false)) :
      EuclideanSpace ℝ (Qubits (ambientWidth C.n bits))) (ambientReadout bits C)

private theorem compiledReadoutLaw_eq (C : TargetCircuit) (bits : ℕ)
    (tWord : List (RealInstr (width bits))) :
    compiledReadoutLaw C bits tWord =
      realBornReadout (RealInstr.wordCLM (compileRealCircuit bits tWord C.circ.flatten)
        (workspaceVec bits (zeroState C.n))) (ambientReadout bits C) := by
  unfold compiledReadoutLaw
  rw [RealInstr.wordCLM_eq_evalWord]
  simp only [workspaceVec, WithLp.ofLp_toLp, rebitWithWorkspace_zeroState]
  rfl

/-- The concrete target output error is at most the number of gates times the initialized
error of the one local T word. The readout keeps exactly the original output wires. -/
theorem compiledReadoutLaw_tv_le (C : TargetCircuit) (bits : ℕ)
    (tWord : List (RealInstr (width bits))) (ε : ℝ) (hε : 0 ≤ ε)
    (hT : ∀ v : EuclideanSpace ℝ (Bool × Bool),
      ‖Matrix.toEuclideanLin (RealInstr.wordMatrix tWord) (Matrix.toEuclideanLin (initialization bits) v) -
        Matrix.toEuclideanLin (initialization bits) (Matrix.toEuclideanLin (realifyMatrix tMat) v)‖ ≤ ε * ‖v‖) :
    tvDist (compiledReadoutLaw C bits tWord) C.pushSome ≤ C.circ.flatten.length * ε := by
  let ψ := zeroState C.n
  let v := workspaceVec bits ψ
  have hZero : ‖v‖ = 1 := norm_ambientRebit_zeroState C.n bits
  have hLogical : ‖logicalVec ψ‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_logicalVec_sq]
    simp [ψ, zeroState, apply_ite]
  let y := RealInstr.wordCLM (compileRealCircuit bits tWord C.circ.flatten) v
  have hY : ‖y‖ = 1 := (RealInstr.norm_wordCLM_apply _ _).trans hZero
  let z := workspaceVec bits (runLayered C.circ ψ)
  have hZ : ‖z‖ = 1 := norm_ambientRebit_target bits C
  have hRef : realBornReadout z (ambientReadout bits C) = C.pushSome :=
    realBornReadout_ambient_reference bits C
  rw [compiledReadoutLaw_eq, ← hRef]
  refine (realBornReadout_tv_le y z hY hZ (ambientReadout bits C)).trans ?_
  have h := compileRealCircuit_error bits tWord ε hε hT C.circ.flatten ψ v
  rw [← runLayered_eq_runLayer_flatten, hLogical, mul_one] at h
  simpa only [v, sub_self, norm_zero, zero_add] using h

/-- Precision for the concrete real compiler, with the target's number of gates and the
security scale from the final protocol. -/
def targetTicketBits (lam : ℕ) (C : TargetCircuit) : ℕ :=
  realCompilerTicketBits (2 * protocolScale lam C.encode.length) C.circ.flatten.length

/-- The compiled word, including the shared realification and amplification workspace. -/
def compiledTargetWord (lam : ℕ) (C : TargetCircuit) : List (RealInstr (ambientWidth C.n (targetTicketBits lam C))) :=
  compileRealCircuit (targetTicketBits lam C) (amplifiedTWord (targetTicketBits lam C)) C.circ.flatten

/-- The compiler's exact output distribution on the original target output alphabet. -/
noncomputable def compiledTargetLaw (lam : ℕ) (C : TargetCircuit) : Option Str → ℝ :=
  compiledReadoutLaw C (targetTicketBits lam C) (amplifiedTWord (targetTicketBits lam C))

/-- The explicit H/CCZ word fits the compilation error in the final protocol. -/
theorem compiledTargetLaw_tv_le (lam : ℕ) (C : TargetCircuit) :
    tvDist (compiledTargetLaw lam C) C.pushSome ≤
      Real.exp (-(protocolScale lam C.encode.length : ℝ)) := by
  let bits := targetTicketBits lam C
  let ε := Real.sqrt (240 / (2 : ℝ) ^ bits)
  have hBits : 1 ≤ bits := realCompilerTicketBits_pos ..
  refine (compiledReadoutLaw_tv_le C bits (amplifiedTWord bits) ε (Real.sqrt_nonneg _)
    (norm_amplifiedTWord_initialized_error bits hBits)).trans ?_
  exact realCompilerTicketBits_protocol_error (protocolScale lam C.encode.length) C.circ.flatten.length

/-- The real circuit has at most the target's gate count times a linear number of gates
in the chosen precision. -/
theorem compiledTargetWord_length (lam : ℕ) (C : TargetCircuit) :
    (compiledTargetWord lam C).length ≤
      C.circ.flatten.length * (9000 * (targetTicketBits lam C + 1) + 5000) := by
  let bits := targetTicketBits lam C
  refine (compileRealCircuit_length bits (amplifiedTWord bits) C.circ.flatten).trans ?_
  exact Nat.mul_le_mul_left _ (max_le (by omega) (amplifiedTWord_length bits))

theorem compiledTargetWord_distinct (lam : ℕ) (C : TargetCircuit) :
    ∀ k ∈ compiledTargetWord lam C, k.DistinctWires := by
  let bits := targetTicketBits lam C
  exact compileRealCircuit_distinct bits _ (amplifiedTWord_distinct bits) C.circ.flatten

theorem compiledTargetLaw_none (lam : ℕ) (C : TargetCircuit) : compiledTargetLaw lam C none = 0 := by
  simp [compiledTargetLaw, compiledReadoutLaw, realBornReadout, ambientReadout]

theorem compiledTargetLaw_nonneg (lam : ℕ) (C : TargetCircuit) (z : Option Str) :
    0 ≤ compiledTargetLaw lam C z := by
  unfold compiledTargetLaw compiledReadoutLaw realBornReadout
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

/-- The compiled circuit supplies a normalized accepted-string law to the native protocol. -/
theorem compiledTargetLaw_hasSum_some (lam : ℕ) (C : TargetCircuit) :
    HasSum (fun s => compiledTargetLaw lam C (some s)) 1 := by
  let bits := targetTicketBits lam C
  let y := RealInstr.wordCLM (compiledTargetWord lam C) (workspaceVec bits (zeroState C.n))
  have hy : ‖y‖ = 1 := (RealInstr.norm_wordCLM_apply _ _).trans (norm_ambientRebit_zeroState C.n bits)
  have hWeights : ∑ x, (y.ofLp x) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]
  have h := hasSum_read_history (ambientReadout bits C) (fun x => (y.ofLp x) ^ 2)
  rw [hWeights] at h
  have hLaw : HasSum (compiledTargetLaw lam C) 1 := by
    unfold compiledTargetLaw
    rw [compiledReadoutLaw_eq]
    exact h
  have hSome := hLaw.summable.comp_injective (Option.some_injective Str)
  have hAll := hasSum_option_real (compiledTargetLaw lam C) hSome.hasSum
  have hTotal := hAll.tsum_eq.symm.trans hLaw.tsum_eq
  rw [compiledTargetLaw_none, add_zero] at hTotal
  rw [← hTotal]
  exact hSome.hasSum

end QSampVerif.RealCompilerLayout
