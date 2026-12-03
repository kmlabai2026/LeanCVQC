import Theorems.Lem_QSampVerif_NativeTapeProgram
import Theorems.Lem_QSampVerif_NativeLiteralMatch
import Theorems.Lem_QSampVerif_NativeFairTape
import Theorems.Lem_QSampVerif_NativeFirstSuccessEffects

set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem pattern_updated {m : ℕ} (L : NativeLiteralMatch.Layout m) (x : Qubits m) (b : Bool) :
    NativeLiteralMatch.patternMatches L (Function.update x L.target b) =
      NativeLiteralMatch.patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeLiteralMatch.patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht

private theorem literalCompare_basis {m : ℕ} (L : NativeLiteralMatch.Layout m) (x : Qubits m)
    (hClean : ¬ NativeLiteralMatch.dirty L x) :
    runLayered (NativeLiteralMatch.circuit L) (basisAmplitudes x) =
      basisAmplitudes (Function.update x L.target (xor (x L.target) (NativeLiteralMatch.patternMatches L x))) := by
  let changeTarget (y : Qubits m) :=
    Function.update y L.target (xor (y L.target) (NativeLiteralMatch.patternMatches L y))
  have hCleanState (y : Qubits m) (hy : NativeLiteralMatch.dirty L y) : basisAmplitudes x y = 0 := by
    have he : y ≠ x := by
      intro h
      subst y
      exact hClean hy
    simp [basisAmplitudes, he]
  have hInv (y : Qubits m) : changeTarget (changeTarget y) = y := by
    unfold changeTarget
    rw [Function.update_self, pattern_updated, Function.update_idem]
    have hBit : xor (xor (y L.target) (NativeLiteralMatch.patternMatches L y)) (NativeLiteralMatch.patternMatches L y) =
        y L.target := by cases y L.target <;> cases NativeLiteralMatch.patternMatches L y <;> rfl
    rw [hBit, Function.update_eq_self]
  funext y
  rw [NativeLiteralMatch.run_circuit L _ hCleanState]
  change basisAmplitudes x (changeTarget y) = basisAmplitudes (changeTarget x) y
  have hEq : changeTarget y = x ↔ y = changeTarget x :=
    ⟨fun h => by rw [← h, hInv], fun h => by rw [h, hInv]⟩
  simp [basisAmplitudes, hEq]

variable {m tape : ℕ} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Run the private verifier computation, then coherently mark equality of
its padded result with a fixed desired report or counter tuple. -/
noncomputable def programFlagCircuit (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) : Layered m :=
  programCircuit M cap t P w ++ NativeLiteralMatch.circuit L

private theorem programFlagCircuit_basis_with_local (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord msg : Str) (x : Qubits m)
    (z : Qubits (Padded.width M.toTM2ComputableAux cap t))
    (hz : runLayered (programCircuit M cap t P w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits P.work x z))
    (hOut : z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f msg))
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hClean : ¬NativeLiteralMatch.dirty L x) (hFlag : x L.target = false)
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work) :
    runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes x) =
      basisAmplitudes (Function.update (Steane.replaceBits P.work x z) L.target
        (decide (paddedBank cap (f msg) = paddedBank cap goalWord))) := by
  let before := Steane.replaceBits P.work x z
  have hReady : ¬ NativeLiteralMatch.dirty L before := by
    intro h
    apply hClean
    rcases h with h | ⟨j,h⟩
    · exact Or.inl ((Steane.replaceBits_outside _ _ _ _ hZeroOff).symm.trans h)
    · exact Or.inr ⟨j, (Steane.replaceBits_outside _ _ _ _ (hFlagsOff j)).symm.trans h⟩
  let found := f msg
  have hMatches : NativeLiteralMatch.patternMatches L before = decide (paddedBank cap found = paddedBank cap goalWord) := by
    apply Bool.eq_iff_iff.mpr
    simp only [NativeLiteralMatch.patternMatches, hPattern, List.all_eq_true, beq_iff_eq]
    have hRead (i : Fin (2 * cap)) : before (P.work (Padded.outputWire M.toTM2ComputableAux cap t i)) =
        paddedBank cap found i := (Steane.replaceBits_inside _ _ _ _).trans (congrFun hOut i)
    constructor
    · intro h
      apply decide_eq_true
      funext i
      exact (hRead i).symm.trans (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro h t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact (hRead i).trans (congrFun (of_decide_eq_true h) i)
  have hAppend {n : ℕ} (v u : Layered n) (ψ : QState n) :
      runLayered (v ++ u) ψ = runLayered u (runLayered v ψ) := List.foldl_append
  rw [programFlagCircuit, hAppend, hz, literalCompare_basis L before hReady, hMatches]
  have hBefore : before L.target = false := (Steane.replaceBits_outside _ _ _ _ hTargetOff).trans hFlag
  rw [hBefore, Bool.false_xor]

theorem programFlagCircuit_basis (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord : Str) (x : Qubits m)
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hZero : ∀ i, x (P.work i) = false)
    (hClean : ¬NativeLiteralMatch.dirty L x) (hFlag : x L.target = false)
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes x) = basisAmplitudes y ∧
      y L.target = decide (paddedBank cap (f (instantiate (x ∘ P.source) w)) = paddedBank cap goalWord) ∧
      (∀ j, j ∉ Set.range P.work → j ≠ L.target → y j = x j) := by
  obtain ⟨z, hz, hOut⟩ := programCircuit_basis M cap t P w x hZero hTime hCap
  let bit := decide (paddedBank cap (f (instantiate (x ∘ P.source) w)) = paddedBank cap goalWord)
  let before := Steane.replaceBits P.work x z
  let after := Function.update before L.target bit
  exact ⟨after, programFlagCircuit_basis_with_local M cap t P L w goalWord _ x z hz hOut
    hPattern hClean hFlag hZeroOff hFlagsOff hTargetOff, Function.update_self .., fun j hj ht =>
      (Function.update_of_ne ht bit before).trans (Steane.replaceBits_outside _ _ _ _ hj)⟩


private theorem basisExtension_amplitude {m k : ℕ} (source : Fin k ↪ Fin m) (circ : Layered m)
    (output : Qubits k → Qubits m)
    (hBasis : ∀ a, runLayered circ (basisAmplitudes (Steane.replaceBits source (fun _ => false) a)) =
      basisAmplitudes (output a)) (ψ : QState k) (x : Qubits m) :
    runLayered circ (Steane.onRegister source ψ) x = ∑ a : Qubits k, if x = output a then ψ a else 0 := by
  let out := runLayered circ (Steane.onRegister source ψ)
  have hExpand : Steane.onRegister source ψ =
      ∑ a : Qubits k, ψ a • basisAmplitudes (Steane.replaceBits source (fun _ => false) a) := by
    funext x
    simp only [Steane.onRegister, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes,
      initializedTape_criterion, mul_ite, mul_one, mul_zero]
    by_cases hx : Steane.outsideZero source x
    · simp only [hx, true_and]
      rw [Finset.sum_eq_single (x ∘ source)]
      · simp
      · intro a _ h
        simp [h.symm]
      · simp
    · simp [hx]
  have hOut : out = ∑ a : Qubits k, ψ a • basisAmplitudes (output a) := by
    change runLayered circ (Steane.onRegister source ψ) = _
    rw [hExpand, ← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply, hBasis]
  change out x = _
  rw [hOut]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]

/-- A native reversible record extension that retains the original wires
may be used on an arbitrary coherent input. The observed flag then has
exactly the original event's Born probability. -/
theorem basisFlag_probability {m k : ℕ} (source : Fin k ↪ Fin m) (circ : Layered m)
    (output : Qubits k → Qubits m) (flag : Fin m) (event : Qubits k → Bool)
    (hBasis : ∀ a, runLayered circ (basisAmplitudes (Steane.replaceBits source (fun _ => false) a)) =
      basisAmplitudes (output a))
    (hSource : ∀ a, output a ∘ source = a) (hFlag : ∀ a, output a flag = event a)
    (ψ : QState k) :
    let out := runLayered circ (Steane.onRegister source ψ)
    (∑ x : Qubits m, if x flag then ‖out x‖ ^ 2 else 0) =
      ∑ a : Qubits k, if event a then ‖ψ a‖ ^ 2 else 0 := by
  let out := runLayered circ (Steane.onRegister source ψ)
  have hInjective : Function.Injective output := fun a b h =>
    (hSource a).symm.trans ((congrArg (fun x => x ∘ source) h).trans (hSource b))
  have hAmplitude (x : Qubits m) : out x = ∑ a : Qubits k, if x = output a then ψ a else 0 :=
    basisExtension_amplitude source circ output hBasis ψ x
  have hPower (x : Qubits m) : ‖out x‖ ^ 2 = ∑ a : Qubits k, if x = output a then ‖ψ a‖ ^ 2 else 0 := by
    rw [hAmplitude]
    by_cases hx : x ∈ Set.range output
    · obtain ⟨a, rfl⟩ := hx
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · rw [if_pos rfl, if_pos rfl]
      all_goals
        first
        | intro b _ hb; rw [if_neg (fun h => hb (hInjective h.symm))]
        | simp
    · have hNo (a : Qubits k) : x ≠ output a := fun h => hx ⟨a, h.symm⟩
      simp [hNo]
  dsimp only
  change (∑ x : Qubits m, if x flag then ‖out x‖ ^ 2 else 0) = _
  simp only [hPower]
  trans ∑ x : Qubits m, ∑ a : Qubits k, if x = output a then if event a then ‖ψ a‖ ^ 2 else 0 else 0
  · apply Finset.sum_congr rfl
    intro x _
    trans ∑ a : Qubits k, if x flag then (if x = output a then ‖ψ a‖ ^ 2 else 0) else 0
    · by_cases h : x flag <;> simp [h]
    · apply Finset.sum_congr rfl
      intro a _
      by_cases h : x = output a
      · simp [h, hFlag]
      · simp [h]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp


/-- The actual program-produced flag works coherently for an arbitrary
prefix amplitude. The computed result and workspace remain private. -/
theorem programFlagCircuit_probability (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord : Str)
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work)
    (hZeroSource : L.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, L.flags j ∉ Set.range P.source)
    (hTargetSource : L.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap) (ψ : QState tape) :
    let out := runLayered (programFlagCircuit M cap t P L w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x L.target then ‖out x‖ ^ 2 else 0) =
      ∑ a : Qubits tape, if paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord then ‖ψ a‖ ^ 2 else 0 := by
  let seed (a : Qubits tape) := Steane.replaceBits P.source (fun _ => false) a
  let event (a : Qubits tape) := decide (paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord)
  have hRead (a : Qubits tape) : seed a ∘ P.source = a :=
    funext (Steane.replaceBits_inside P.source (fun _ => false) a)
  have hInit (a : Qubits tape) : ∃ y,
      runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes (seed a)) = basisAmplitudes y ∧
      y ∘ P.source = a ∧ y L.target = event a := by
    have hZero (i : Fin (Padded.width M.toTM2ComputableAux cap t)) : seed a (P.work i) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.disjoint j i hj)
    have hClean : ¬NativeLiteralMatch.dirty L (seed a) := by
      rintro (hz | ⟨j, hj⟩)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ hZeroSource).symm.trans hz)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ (hFlagsSource j)).symm.trans hj)
    have hFlag : seed a L.target = false := Steane.replaceBits_outside _ _ _ _ hTargetSource
    obtain ⟨y, hy, hBit, hOff⟩ := programFlagCircuit_basis M cap t P L w goalWord (seed a)
      hPattern hZero hClean hFlag hZeroOff hFlagsOff hTargetOff hTime hCap
    rw [hRead] at hBit
    refine ⟨y, hy, ?_, hBit⟩
    funext j
    exact (hOff _ (fun ⟨i, hi⟩ => P.disjoint j i hi.symm) (fun h => hTargetSource ⟨j, h⟩)).trans
      (congrFun (hRead a) j)
  choose F hF hSource hBit using hInit
  have h := basisFlag_probability P.source _ F L.target event hF hSource hBit ψ
  simpa only [event, decide_eq_true_eq] using h


/-- Appending a native flag computation preserves every local operator
expectation on the selected ensemble when the record extension commutes
with replacing the payload coordinates. The flag may depend on the rest
of the recorded history. -/
theorem basisFlag_effect {m n k : ℕ} (source : Fin n ↪ Fin m) (payload : Fin k ↪ Fin n) (circ : Layered m)
    (output : Qubits n → Qubits m) (flag : Fin m) (event : Qubits n → Bool)
    (hBasis : ∀ a, runLayered circ (basisAmplitudes (Steane.replaceBits source (fun _ => false) a)) =
      basisAmplitudes (output a))
    (hSource : ∀ a, output a ∘ source = a) (hFlag : ∀ a, output a flag = event a)
    (hReplace : ∀ a v, output (Steane.replaceBits payload a v) =
      Steane.replaceBits (payload.trans source) (output a) v)
    (ψ : QState n) (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered circ (Steane.onRegister source ψ)
    (∑ x : Qubits m, if x flag then star (out x) * (embedOp effect (payload.trans source) *ᵥ out) x else 0) =
      ∑ a : Qubits n, if event a then star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let out := runLayered circ (Steane.onRegister source ψ)
  have hInjective : Function.Injective output := fun a b h =>
    (hSource a).symm.trans ((congrArg (fun x => x ∘ source) h).trans (hSource b))
  have hAt (a : Qubits n) : out (output a) = ψ a := by
    change runLayered circ (Steane.onRegister source ψ) (output a) = _
    rw [basisExtension_amplitude source circ output hBasis ψ, Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b _ hb
      exact if_neg (fun h => hb (hInjective h.symm))
    · simp
  have hZero (x : Qubits m) (hx : x ∉ Set.range output) : out x = 0 := by
    change runLayered circ (Steane.onRegister source ψ) x = _
    rw [basisExtension_amplitude source circ output hBasis ψ]
    exact Finset.sum_eq_zero fun a _ => if_neg (fun h => hx ⟨a, h.symm⟩)
  have hLocal (a : Qubits n) :
      (embedOp effect (payload.trans source) *ᵥ out) (output a) =
        (embedOp effect payload *ᵥ ψ) a := by
    rw [NativeFirstSuccess.embedOp_mulVec_fiber, NativeFirstSuccess.embedOp_mulVec_fiber]
    have hRead : output a ∘ (payload.trans source) = a ∘ payload := by
      funext i
      exact congrFun (hSource a) (payload i)
    simp only [hRead, ← hReplace, hAt]
  let localEffect (a : Qubits n) :=
    if event a then star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0
  change (∑ x : Qubits m, if x flag then star (out x) * (embedOp effect (payload.trans source) *ᵥ out) x else 0)
    = ∑ a, localEffect a
  trans ∑ x : Qubits m, ∑ a : Qubits n, if x = output a then localEffect a else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ Set.range output
    · obtain ⟨a, rfl⟩ := hx
      rw [hFlag, hAt, hLocal, Finset.sum_eq_single a]
      · rw [if_pos rfl]
      · intro b _ hb
        exact if_neg (fun h => hb (hInjective h.symm))
      · simp
    · have hNo (a : Qubits n) : x ≠ output a := fun h => hx ⟨a, h.symm⟩
      simp [hZero x hx, hNo]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp


/-- When the private input template reads only history coordinates, computing
its flag preserves every conditional local payload effect. Computing the
same private history yields the same classical workspace even for entangled
payloads. -/
theorem programFlagCircuit_effect {k : ℕ} (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) (goalWord : Str) (payload : Fin k ↪ Fin tape)
    (hPayload : ∀ a v, instantiate (Steane.replaceBits payload a v) w = instantiate a w)
    (hPattern : L.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap goalWord i)))
    (hZeroOff : L.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, L.flags j ∉ Set.range P.work)
    (hTargetOff : L.target ∉ Set.range P.work)
    (hZeroSource : L.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, L.flags j ∉ Set.range P.source)
    (hTargetSource : L.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState tape) (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (programFlagCircuit M cap t P L w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x L.target then star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits tape, if paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord then
        star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let seed (a : Qubits tape) := Steane.replaceBits P.source (fun _ => false) a
  let key (a : Qubits tape) : {s : Str // s.length = w.length} := ⟨instantiate a w, List.length_map _⟩
  let flag (a : Qubits tape) := decide (paddedBank cap (f (instantiate a w)) = paddedBank cap goalWord)
  choose workspace hOut hRun using (fun s : {s : Str // s.length = w.length} =>
    programCircuit_basis_family M cap t P w s.val s.property hTime hCap)
  let output (a : Qubits tape) :=
    Function.update (Steane.replaceBits P.work (seed a) (workspace (key a))) L.target (flag a)
  have hBasis (a : Qubits tape) :
      runLayered (programFlagCircuit M cap t P L w) (basisAmplitudes (seed a)) = basisAmplitudes (output a) := by
    have hZero (i : Fin (Padded.width M.toTM2ComputableAux cap t)) : seed a (P.work i) = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.disjoint j i hj)
    have hClean : ¬ NativeLiteralMatch.dirty L (seed a) := by
      rintro (hz | ⟨j, hj⟩)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ hZeroSource).symm.trans hz)
      · exact Bool.false_ne_true ((Steane.replaceBits_outside P.source (fun _ => false) a _ (hFlagsSource j)).symm.trans hj)
    have hInit : seed a L.target = false := Steane.replaceBits_outside _ _ _ _ hTargetSource
    have hRead : seed a ∘ P.source = a := funext (Steane.replaceBits_inside P.source (fun _ => false) a)
    have hLocal := hRun (key a) (seed a) hZero (congrArg (fun x => instantiate x w) hRead)
    exact programFlagCircuit_basis_with_local M cap t P L w goalWord (instantiate a w) (seed a) (workspace (key a))
      hLocal (hOut (key a)) hPattern hClean hInit hZeroOff hFlagsOff hTargetOff
  have hSource (a : Qubits tape) : output a ∘ P.source = a := by
    funext i
    change Function.update (Steane.replaceBits P.work (seed a) (workspace (key a))) L.target (flag a)
      (P.source i) = a i
    rw [Function.update_of_ne (fun h => hTargetSource ⟨i, h⟩)]
    exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.disjoint i j hj.symm)).trans
      (Steane.replaceBits_inside P.source (fun _ => false) a i)
  have hFlag (a : Qubits tape) : output a L.target = flag a := Function.update_self ..
  have hReplace (a : Qubits tape) (v : Qubits k) :
      output (Steane.replaceBits payload a v) = Steane.replaceBits (payload.trans P.source) (output a) v := by
    let a' := Steane.replaceBits payload a v
    let wire := payload.trans P.source
    have hKey : key a' = key a := Subtype.ext (hPayload a v)
    have hBit : flag a' = flag a := congrArg (fun s => decide (paddedBank cap (f s) = paddedBank cap goalWord)) (hPayload a v)
    funext j
    by_cases hj : j ∈ Set.range wire
    · obtain ⟨i, rfl⟩ := hj
      exact ((congrFun (hSource a') (payload i)).trans (Steane.replaceBits_inside payload a v i)).trans
        (Steane.replaceBits_inside wire (output a) v i).symm
    · have hSeed : seed a' j = seed a j := by
        by_cases h : j ∈ Set.range P.source
        · obtain ⟨i, rfl⟩ := h
          have hi : i ∉ Set.range payload := fun ⟨u, hu⟩ => hj ⟨u, congrArg P.source hu⟩
          exact ((Steane.replaceBits_inside P.source (fun _ => false) a' i).trans
            (Steane.replaceBits_outside payload a v i hi)).trans
              (Steane.replaceBits_inside P.source (fun _ => false) a i).symm
        · exact (Steane.replaceBits_outside P.source (fun _ => false) a' j h).trans
            (Steane.replaceBits_outside P.source (fun _ => false) a j h).symm
      rw [Steane.replaceBits_outside wire (output a) v j hj]
      change output a' j = output a j
      unfold output
      rw [hKey, hBit]
      by_cases hf : j = L.target
      · subst j
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hf, Function.update_of_ne hf]
        by_cases hw : j ∈ Set.range P.work
        · obtain ⟨i, rfl⟩ := hw
          rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        · rw [Steane.replaceBits_outside _ _ _ _ hw, Steane.replaceBits_outside _ _ _ _ hw]
          exact hSeed
  have he := basisFlag_effect P.source payload (programFlagCircuit M cap t P L w)
    output L.target flag hBasis hSource hFlag hReplace ψ effect
  simpa only [flag, decide_eq_true_eq] using he

theorem programFlagCircuit_numInstr_le (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) :
    numInstr (programFlagCircuit M cap t P L w) ≤
      4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t) +
        (2 + 35 * (126 * (L.pattern.length + 1) + 92)) := by
  have hAppend {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [programFlagCircuit, hAppend]
  exact Nat.add_le_add (programCircuit_numInstr_le M cap t P w) (NativeLiteralMatch.circuit_numInstr_le L)

theorem programFlagCircuit_valid (cap t : ℕ)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (L : NativeLiteralMatch.Layout m) (w : Template tape) :
    ∀ l ∈ programFlagCircuit M cap t P L w, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact programCircuit_valid M cap t P w l h
  · exact NativeLiteralMatch.circuit_valid L l h

end QSampVerif.NativeTapeTemplate
