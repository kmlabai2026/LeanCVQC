import Theorems.Lem_QSampVerif_NativeControlledGates
import Theorems.Lem_QSampVerif_RealBasisReflection

set_option autoImplicit false

namespace QSampVerif.NativeLiteralMatch

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem oneWire_linear {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (a : ℂ) (ψ ξ : QState n) :
    apply1 M i (ψ + a • ξ) = apply1 M i ψ + a • apply1 M i ξ := by
  funext x
  simp only [apply1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem instruction_linear {n : ℕ} (g : Instr n) (a : ℂ) (ψ ξ : QState n) :
    g.apply (ψ + a • ξ) = g.apply ψ + a • g.apply ξ := by
  cases g with
  | h i => exact oneWire_linear _ i a ψ ξ
  | s i => exact oneWire_linear _ i a ψ ξ
  | t i => exact oneWire_linear _ i a ψ ξ
  | x i => exact oneWire_linear _ i a ψ ξ
  | cnot i j h => rfl

private theorem layer_linear {n : ℕ} (layer : List (Instr n)) (a : ℂ) (ψ ξ : QState n) :
    runLayer layer (ψ + a • ξ) = runLayer layer ψ + a • runLayer layer ξ := by
  induction layer generalizing ψ ξ with
  | nil => rfl
  | cons g gs ih =>
    change runLayer gs (g.apply (ψ + a • ξ)) = _
    rw [instruction_linear, ih]
    rfl

private theorem circuit_linear {n : ℕ} (c : Layered n) (a : ℂ) (ψ ξ : QState n) :
    runLayered c (ψ + a • ξ) = runLayered c ψ + a • runLayered c ξ := by
  induction c generalizing ψ ξ with
  | nil => rfl
  | cons layer c ih =>
    change runLayered c (runLayer layer (ψ + a • ξ)) = _
    rw [layer_linear, ih]
    rfl

/-- The native reflection acts diagonally on arbitrary complex amplitudes supported
on its clean workspace. -/
theorem runReflection {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) (ψ : QState n)
    (hClean : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → ψ x = 0) :
    runLayered (nativeLayeredWord (RealInstr.basisReflectionWord p flags z a)) ψ =
      fun x => if p.all (fun t => x t.1 == t.2) then -ψ x else ψ x := by
  let rePart : Qubits n → ℝ := fun x => (ψ x).re
  let imPart : Qubits n → ℝ := fun x => (ψ x).im
  let w := RealInstr.basisReflectionWord p flags z a
  have hDistinct : ∀ h ∈ w, h.DistinctWires :=
    RealInstr.basisReflectionWord_distinct p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags
  have hr : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → rePart x = 0 := by
    intro x hx
    simp [rePart, hClean x hx]
  have hi : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → imPart x = 0 := by
    intro x hx
    simp [imPart, hClean x hx]
  have hSplit : (fun x => (rePart x : ℂ)) + Complex.I • (fun x => (imPart x : ℂ)) = ψ := by
    funext x
    change (ψ x).re + Complex.I * (ψ x).im = ψ x
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (ψ x))
  have h := circuit_linear (nativeLayeredWord w) Complex.I
    (fun x => (rePart x : ℂ)) (fun x => (imPart x : ℂ))
  rw [hSplit, runLayered_nativeLayeredWord _ hDistinct, runLayered_nativeLayeredWord _ hDistinct,
    RealInstr.basisReflectionWord_apply p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags rePart hr,
    RealInstr.basisReflectionWord_apply p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags imPart hi] at h
  rw [h]
  funext x
  have hx := congrFun hSplit x
  change (rePart x : ℂ) + Complex.I * (imPart x : ℂ) = ψ x at hx
  cases hPat : p.all (fun t => x t.1 == t.2) with
  | false => simpa only [hPat, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx
  | true =>
    simp only [hPat, ↓reduceIte, Complex.ofReal_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hx]
    ring

/-- A literal binary program record, a target selection bit, and its clean workspace. -/
structure Layout (n : ℕ) where
  pattern : List (Fin n × Bool)
  target : Fin n
  zero : Fin n
  borrow : Fin n
  flags : Fin ((pattern ++ [(target, true)]).length + 1) ↪ Fin n
  zero_ne_borrow : zero ≠ borrow
  flags_ne_zero : ∀ j, flags j ≠ zero
  flags_ne_borrow : ∀ j, flags j ≠ borrow
  data_ne_zero : ∀ t ∈ pattern ++ [(target, true)], t.1 ≠ zero
  data_ne_borrow : ∀ t ∈ pattern ++ [(target, true)], t.1 ≠ borrow
  data_ne_flags : ∀ t ∈ pattern ++ [(target, true)], ∀ j, t.1 ≠ flags j
  pattern_ne_target : ∀ t ∈ pattern, t.1 ≠ target

private abbrev expanded {n : ℕ} (L : Layout n) := L.pattern ++ [(L.target, true)]

/-- Test the immutable program wires against the literal bit pattern. -/
def patternMatches {n : ℕ} (L : Layout n) (x : Qubits n) : Bool := L.pattern.all fun t => x t.1 == t.2

/-- Amplitudes outside the clean workspace are precisely those with a dirty scratch bit. -/
def dirty {n : ℕ} (L : Layout n) (x : Qubits n) : Prop := x L.zero = true ∨ ∃ j, x (L.flags j) = true

private theorem target_ne_zero {n : ℕ} (L : Layout n) : L.target ≠ L.zero :=
  L.data_ne_zero (L.target, true) (by simp)

private theorem target_ne_flags {n : ℕ} (L : Layout n) (j : Fin ((expanded L).length + 1)) : L.target ≠ L.flags j :=
  L.data_ne_flags (L.target, true) (by simp) j

private theorem dirty_update {n : ℕ} (L : Layout n) (x : Qubits n) (b : Bool) :
    dirty L (Function.update x L.target b) ↔ dirty L x := by
  have hf (j : Fin ((expanded L).length + 1)) :
      Function.update x L.target b (L.flags j) = x (L.flags j) :=
    Function.update_of_ne (target_ne_flags L j).symm b x
  simp only [dirty, Function.update_of_ne (target_ne_zero L).symm, hf]

private theorem matches_update_of_free {n : ℕ} (L : Layout n) (wire : Fin n)
    (hFree : ∀ t ∈ L.pattern, t.1 ≠ wire) (x : Qubits n) (b : Bool) :
    patternMatches L (Function.update x wire b) = patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [Function.update_of_ne (hFree t ht)] using h t ht
  · intro h t ht
    simpa only [Function.update_of_ne (hFree t ht)] using h t ht

private theorem matches_update {n : ℕ} (L : Layout n) (x : Qubits n) (b : Bool) :
    patternMatches L (Function.update x L.target b) = patternMatches L x :=
  matches_update_of_free L L.target L.pattern_ne_target x b

/-- The literal equality test flips one selection bit and leaves the input record available. -/
def circuit {n : ℕ} (L : Layout n) : Layered n :=
  [[.h L.target]] ++ nativeLayeredWord (RealInstr.basisReflectionWord (expanded L) L.flags L.zero L.borrow) ++ [[.h L.target]]

private theorem embed_basisReflectionWord {n m : ℕ} (e : Fin n ↪ Fin m)
    (p : List (Fin n × Bool)) (q : List (Fin m × Bool))
    (f : Fin (p.length + 1) ↪ Fin n) (g : Fin (q.length + 1) ↪ Fin m)
    (z a : Fin n) (hp : q = p.map (fun t => (e t.1, t.2)))
    (hf : ∀ i j, i.val = j.val → g j = e (f i)) :
    RealInstr.basisReflectionWord q g (e z) (e a) =
      (RealInstr.basisReflectionWord p f z a).map (RealInstr.embed e) := by
  have hLen : q.length = p.length := by rw [hp, List.length_map]
  have hx (i : Fin n) : (RealInstr.xWord i z a).map (RealInstr.embed e) =
      RealInstr.xWord (e i) (e z) (e a) := rfl
  have hz (i : Fin n) : (RealInstr.zWord i z a).map (RealInstr.embed e) =
      RealInstr.zWord (e i) (e z) (e a) := rfl
  have hc (i j k : Fin n) : (RealInstr.ccxWord i j k).map (RealInstr.embed e) =
      RealInstr.ccxWord (e i) (e j) (e k) := rfl
  have hRows :
      RealInstr.basisReflectionRows q g (e z) (e a) =
        (RealInstr.basisReflectionRows p f z a).map (List.map (RealInstr.embed e)) := by
    apply List.ext_getElem (by simp [RealInstr.basisReflectionRows, hLen])
    intro i hi hj
    have hiq : i < q.length := by simpa [RealInstr.basisReflectionRows] using hi
    have hip : i < p.length := by simpa [RealInstr.basisReflectionRows] using hj
    have hPair : q[i] = (e p[i].1, p[i].2) := by simp [hp]
    have hPrev := hf (Fin.castSucc ⟨i, hip⟩) (Fin.castSucc ⟨i, hiq⟩) rfl
    have hNext := hf (Fin.succ ⟨i, hip⟩) (Fin.succ ⟨i, hiq⟩) rfl
    simp only [RealInstr.basisReflectionRows, List.getElem_map, List.getElem_ofFn,
      List.get_eq_getElem]
    rw [hPair, hPrev, hNext]
    cases p[i].2 <;> simp [List.map_append, hx, hc]
  rw [RealInstr.basisReflectionWord_eq_rows, RealInstr.basisReflectionWord_eq_rows]
  simp only [List.map_append, List.map_reverse, hRows, ← List.map_flatten, hx, hz,
    hf 0 0 rfl, hf (Fin.last p.length) (Fin.last q.length) hLen.symm]

private theorem embedCircuit_append {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Layered n) :
    Steane.embedCircuit e (a ++ b) = Steane.embedCircuit e a ++ Steane.embedCircuit e b :=
  List.map_append

/-- A literal-match circuit depends only on its ordered pattern and workspace wires. -/
theorem circuit_embed {n m : ℕ} (e : Fin n ↪ Fin m) (L : Layout n) (R : Layout m)
    (hp : R.pattern = L.pattern.map (fun t => (e t.1, t.2)))
    (ht : R.target = e L.target) (hz : R.zero = e L.zero) (ha : R.borrow = e L.borrow)
    (hf : ∀ i j, i.val = j.val → R.flags j = e (L.flags i)) :
    circuit R = Steane.embedCircuit e (circuit L) := by
  have hw : expanded R = (expanded L).map (fun t => (e t.1, t.2)) := by
    simp [expanded, hp, ht]
  have hr := embed_basisReflectionWord e (expanded L) (expanded R) L.flags R.flags L.zero L.borrow hw hf
  rw [circuit, circuit, embedCircuit_append, embedCircuit_append, hz, ha, hr, nativeLayeredWord_embed]
  rw [ht]
  rfl

private theorem run_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

/-- Native Clifford+T implements a literal pattern test coherently. All scratch
wires are restored and the final output bit is toggled exactly upon a match. -/
theorem run_circuit {n : ℕ} (L : Layout n) (ψ : QState n) (hClean : ∀ x, dirty L x → ψ x = 0) (x : Qubits n) :
    runLayered (circuit L) ψ x = ψ (Function.update x L.target (xor (x L.target) (patternMatches L x))) := by
  have hH : ∀ x, dirty L x → apply1 hMat L.target ψ x = 0 := by
    intro y hy
    unfold apply1
    have hz (b : Bool) : ψ (Function.update y L.target b) = 0 := hClean _ ((dirty_update L y b).mpr hy)
    simp [hz]
  simp only [circuit, run_append]
  change apply1 hMat L.target (runLayered (nativeLayeredWord (RealInstr.basisReflectionWord
    (expanded L) L.flags L.zero L.borrow)) (apply1 hMat L.target ψ)) x = _
  rw [runReflection (expanded L) L.flags L.zero L.borrow L.zero_ne_borrow L.flags_ne_zero L.flags_ne_borrow
    L.data_ne_zero L.data_ne_borrow L.data_ne_flags _ hH]
  have hExpr (y : Qubits n) : (expanded L).all (fun t => y t.1 == t.2) = (patternMatches L y && y L.target) := by
    simp [expanded, patternMatches]
  simp only [hExpr]
  exact NativeControlledGates.hadamard_conditionalPhase L.target (patternMatches L) (matches_update L) ψ x

/-- The scratch wires remain zero after every literal test. -/
theorem circuit_clean {n : ℕ} (L : Layout n) (ψ : QState n) (hClean : ∀ x, dirty L x → ψ x = 0)
    (x : Qubits n) (hx : dirty L x) : runLayered (circuit L) ψ x = 0 := by
  rw [run_circuit L ψ hClean]
  exact hClean _ ((dirty_update L x _).mpr hx)

/-- Each literal comparison uses a linear number of native instructions. -/
theorem circuit_numInstr_le {n : ℕ} (L : Layout n) :
    numInstr (circuit L) ≤ 2 + 35 * (126 * (L.pattern.length + 1) + 92) := by
  have h := nativeLayeredWord_numInstr (RealInstr.basisReflectionWord (expanded L) L.flags L.zero L.borrow)
  have hg := RealInstr.basisReflectionWord_length (expanded L) L.flags L.zero L.borrow
  have hL : (expanded L).length = L.pattern.length + 1 := by simp [expanded]
  rw [hL] at hg
  simp only [circuit, numInstr, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.add_zero]
  change 1 + numInstr _ + 1 ≤ _
  omega

private def flipOnMatch {n : ℕ} (L : Layout n) (x : Qubits n) : Qubits n :=
  Function.update x L.target (xor (x L.target) (patternMatches L x))

private theorem flip_involutive {n : ℕ} (L : Layout n) (x : Qubits n) : flipOnMatch L (flipOnMatch L x) = x := by
  have hx := matches_update L x (xor (x L.target) (patternMatches L x))
  dsimp only [flipOnMatch]
  rw [Function.update_self, hx, Function.update_idem]
  have h : xor (xor (x L.target) (patternMatches L x)) (patternMatches L x) = x L.target := by
    cases x L.target <;> cases patternMatches L x <;> rfl
  rw [h, Function.update_eq_self]

private theorem flip_commutes_update {n : ℕ} (L : Layout n) (wire : Fin n) (h : L.target ≠ wire)
    (hPattern : ∀ t ∈ L.pattern, t.1 ≠ wire) (x : Qubits n) (b : Bool) :
    flipOnMatch L (Function.update x wire b) = Function.update (flipOnMatch L x) wire b := by
  unfold flipOnMatch
  rw [Function.update_of_ne h, matches_update_of_free L wire hPattern, Function.update_comm h]

private theorem gate_commutes_match {n : ℕ} (L : Layout n) (g : Instr n)
    (hTarget : L.target ∉ g.support) (hPattern : ∀ t ∈ L.pattern, t.1 ∉ g.support)
    (ψ : QState n) (x : Qubits n) :
    g.apply (ψ ∘ flipOnMatch L) (flipOnMatch L x) = g.apply ψ x := by
  have hOne (M : Matrix Bool Bool ℂ) (i : Fin n) (hi : L.target ≠ i)
      (hs : ∀ t ∈ L.pattern, t.1 ≠ i) :
      apply1 M i (ψ ∘ flipOnMatch L) (flipOnMatch L x) = apply1 M i ψ x := by
    unfold apply1
    have hsame : flipOnMatch L x i = x i := Function.update_of_ne hi.symm _ _
    rw [hsame]
    apply Finset.sum_congr rfl
    intro b _
    rw [Function.comp_apply, ← flip_commutes_update L i hi hs, flip_involutive]
  cases g with
  | h i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | s i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | t i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | x i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | cnot i j hij =>
    have hT : L.target ≠ i ∧ L.target ≠ j := by simpa [Instr.support] using hTarget
    have hP (t : Fin n × Bool) (ht : t ∈ L.pattern) : t.1 ≠ j :=
      (show t.1 ≠ i ∧ t.1 ≠ j by simpa [Instr.support] using hPattern t ht).2
    have hI : flipOnMatch L x i = x i := Function.update_of_ne hT.1.symm _ _
    have hJ : flipOnMatch L x j = x j := Function.update_of_ne hT.2.symm _ _
    change ψ (flipOnMatch L (Function.update (flipOnMatch L x) j
      (xor (flipOnMatch L x j) (flipOnMatch L x i)))) = ψ (Function.update x j (xor (x j) (x i)))
    rw [hI, hJ, ← flip_commutes_update L j hT.2 hP, flip_involutive]

/-- A fixed native gate, selected by equality against a literal program record. -/
structure MatchedInstruction (n : ℕ) where
  layout : Layout n
  gate : Instr n
  targetFree : layout.target ∉ gate.support
  zeroFree : layout.zero ∉ gate.support
  flagsFree : ∀ j, layout.flags j ∉ gate.support
  patternFree : ∀ t ∈ layout.pattern, t.1 ∉ gate.support

def controlledPart {n : ℕ} (g : MatchedInstruction n) : List (Instr n) :=
  NativeControlledGates.controlledInstr g.layout.target g.layout.zero g.gate
    g.targetFree g.zeroFree (target_ne_zero g.layout)

/-- Compute the record match, run the selected gate, and erase the match bit. -/
def matchedCircuit {n : ℕ} (g : MatchedInstruction n) : Layered n :=
  circuit g.layout ++ singletonLayers [controlledPart g] ++ circuit g.layout

/-- A literal-controlled instruction is a fixed template under ordered wire placement. -/
theorem matchedCircuit_embed {n m : ℕ} (e : Fin n ↪ Fin m)
    (L : MatchedInstruction n) (R : MatchedInstruction m)
    (hg : R.gate = Steane.embedInstr e L.gate)
    (hp : R.layout.pattern = L.layout.pattern.map (fun t => (e t.1, t.2)))
    (ht : R.layout.target = e L.layout.target) (hz : R.layout.zero = e L.layout.zero)
    (ha : R.layout.borrow = e L.layout.borrow)
    (hf : ∀ j k, j.val = k.val → R.layout.flags k = e (L.layout.flags j)) :
    matchedCircuit R = Steane.embedCircuit e (matchedCircuit L) := by
  have hControl (flag zero : Fin m) (gate : Instr m)
      (hFlag : flag ∉ gate.support) (hZero : zero ∉ gate.support) (hne : flag ≠ zero)
      (hFlagEq : flag = e L.layout.target) (hZeroEq : zero = e L.layout.zero)
      (hGateEq : gate = Steane.embedInstr e L.gate) :
      NativeControlledGates.controlledInstr flag zero gate hFlag hZero hne =
        (controlledPart L).map (Steane.embedInstr e) := by
    subst flag
    subst zero
    subst gate
    exact NativeControlledGates.controlledInstr_embed e L.layout.target L.layout.zero L.gate
      L.targetFree L.zeroFree (target_ne_zero _) hFlag hZero hne
  have hPart : controlledPart R = (controlledPart L).map (Steane.embedInstr e) :=
    hControl R.layout.target R.layout.zero R.gate R.targetFree R.zeroFree (target_ne_zero _) ht hz hg
  have hC := circuit_embed e L.layout R.layout hp ht hz ha hf
  have hOne (w : List (Instr n)) :
      singletonLayers [w.map (Steane.embedInstr e)] = Steane.embedCircuit e (singletonLayers [w]) := by
    simp [singletonLayers, Steane.embedCircuit, List.map_map, Function.comp_def]
  rw [matchedCircuit, matchedCircuit, embedCircuit_append, embedCircuit_append, hC, hPart, hOne]

theorem matchedCircuit_embed_x {n m : ℕ} (e : Fin n ↪ Fin m)
    (L : MatchedInstruction n) (R : MatchedInstruction m) (i : Fin n)
    (hl : L.gate = .x i) (hr : R.gate = .x (e i))
    (hp : R.layout.pattern = L.layout.pattern.map (fun t => (e t.1, t.2)))
    (ht : R.layout.target = e L.layout.target) (hz : R.layout.zero = e L.layout.zero)
    (ha : R.layout.borrow = e L.layout.borrow)
    (hf : ∀ j k, j.val = k.val → R.layout.flags k = e (L.layout.flags j)) :
    matchedCircuit R = Steane.embedCircuit e (matchedCircuit L) :=
  matchedCircuit_embed e L R (by rw [hl, hr]; rfl) hp ht hz ha hf

private theorem zero_gate_on_fiber {n : ℕ} (g : Instr n) (ψ : QState n) (x : Qubits n)
    (h : ∀ y : Qubits n, (∀ j, j ∉ g.support → y j = x j) → ψ y = 0) : g.apply ψ x = 0 := by
  rw [NativeControlledGates.gate_preserves_fiber g ψ (fun _ => 0) x h]
  cases g <;> simp [Instr.apply, apply1, cnotState]

private theorem dirty_preserved_in_gate_fiber {n : ℕ} (g : MatchedInstruction n) (x y : Qubits n)
    (hy : ∀ j, j ∉ g.gate.support → y j = x j) (hx : dirty g.layout x) : dirty g.layout y := by
  rcases hx with hz | ⟨j, hj⟩
  · exact Or.inl ((hy g.layout.zero g.zeroFree).trans hz)
  · exact Or.inr ⟨j, (hy _ (g.flagsFree j)).trans hj⟩

private theorem controlled_keeps_clean {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hψ : ∀ x, dirty g.layout x → ψ x = 0) :
    ∀ x, dirty g.layout x → runLayer (controlledPart g) ψ x = 0 := by
  intro x hx
  by_cases hZero : x g.layout.zero = false
  · have hg : g.gate.apply ψ x = 0 := by
      apply zero_gate_on_fiber
      intro y hy
      exact hψ y (dirty_preserved_in_gate_fiber g x y hy hx)
    unfold controlledPart
    rw [NativeControlledGates.run_controlledInstr _ _ _ _ _ _ _ _ hZero, hg, hψ x hx, ite_self]
  · have hz : x g.layout.zero = true := Bool.eq_true_of_not_eq_false hZero
    exact NativeControlledGates.controlledInstr_clean g.layout.target g.layout.zero g.gate
      g.targetFree g.zeroFree (target_ne_zero g.layout) ψ (fun y hy => hψ y (.inl hy)) x hz

/-- The fixed circuit reads a padded literal record without changing it, and restores
all scratch, including the selection bit on the initialized branch. -/
theorem run_matchedCircuit {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hClean : ∀ x, dirty g.layout x → ψ x = 0) (x : Qubits n) (hZero : x g.layout.zero = false) :
    runLayered (matchedCircuit g) ψ x =
      if xor (x g.layout.target) (patternMatches g.layout x) then g.gate.apply ψ x else ψ x := by
  let L := g.layout
  let before := runLayered (circuit L) ψ
  let after := runLayer (controlledPart g) before
  have hBefore : ∀ y, dirty L y → before y = 0 := circuit_clean L ψ hClean
  have hAfter : ∀ y, dirty L y → after y = 0 := controlled_keeps_clean g before hBefore
  have hBeforeEq : before = ψ ∘ flipOnMatch L := funext (run_circuit L ψ hClean)
  unfold matchedCircuit
  rw [run_append, run_append, singletonLayers_run]
  change runLayered (circuit L) after x = _
  rw [run_circuit L after hAfter]
  change after (flipOnMatch L x) = _
  have hX : flipOnMatch L x L.zero = false := (Function.update_of_ne (target_ne_zero L).symm _ _).trans hZero
  have hCtrl := NativeControlledGates.run_controlledInstr L.target L.zero g.gate g.targetFree g.zeroFree
    (target_ne_zero L) before (flipOnMatch L x) hX
  change after (flipOnMatch L x) = _ at hCtrl
  rw [hCtrl, hBeforeEq]
  rw [gate_commutes_match L g.gate g.targetFree g.patternFree, Function.comp_apply, flip_involutive]
  rw [show flipOnMatch L x L.target = xor (x L.target) (patternMatches L x) from Function.update_self ..]

/-- A program record with an initialized selection bit applies exactly its matching gate. -/
theorem run_matchedCircuit_cleanFlag {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hClean : ∀ x, dirty g.layout x → ψ x = 0) (x : Qubits n)
    (hZero : x g.layout.zero = false) (hFlag : x g.layout.target = false) :
    runLayered (matchedCircuit g) ψ x = if patternMatches g.layout x then g.gate.apply ψ x else ψ x := by
  rw [run_matchedCircuit g ψ hClean x hZero, hFlag, Bool.false_xor]

/-- The entire compute, dispatch and uncompute word leaves workspace and one-shot
selection wires available for the next record. -/
theorem matchedCircuit_clean {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hClean : ∀ x, dirty g.layout x ∨ x g.layout.target = true → ψ x = 0) (x : Qubits n)
    (hx : dirty g.layout x ∨ x g.layout.target = true) : runLayered (matchedCircuit g) ψ x = 0 := by
  have hd : ∀ y, dirty g.layout y → ψ y = 0 := fun y hy => hClean y (.inl hy)
  by_cases hZero : x g.layout.zero = false
  · have hGate : g.gate.apply ψ x = 0 := by
      apply zero_gate_on_fiber
      intro y hy
      apply hClean
      rcases hx with hDirty | hTrue
      · exact .inl (dirty_preserved_in_gate_fiber g x y hy hDirty)
      · exact .inr ((hy _ g.targetFree).trans hTrue)
    rw [run_matchedCircuit g ψ hd x hZero, hGate, hClean x hx, ite_self]
  · let before := runLayered (circuit g.layout) ψ
    let after := runLayer (controlledPart g) before
    have hBefore : ∀ y, dirty g.layout y → before y = 0 := circuit_clean g.layout ψ hd
    have hAfter : ∀ y, dirty g.layout y → after y = 0 := controlled_keeps_clean g before hBefore
    unfold matchedCircuit
    rw [run_append, run_append, singletonLayers_run]
    change runLayered (circuit g.layout) after x = 0
    exact circuit_clean g.layout after hAfter x (.inl (Bool.eq_true_of_not_eq_false hZero))

/-- The code of a static table of literal program records. Actual program bits are
read from wires when the circuit runs. -/
def tableCircuit {n : ℕ} (table : List (MatchedInstruction n)) : Layered n := table.flatMap matchedCircuit

/-- The gate word specified by literal matches in the program record registers. -/
def selectedGates {n : ℕ} (table : List (MatchedInstruction n)) (x : Qubits n) : List (Instr n) :=
  table.filterMap fun g => if patternMatches g.layout x then some g.gate else none

/-- Reuse the same clean workspace for every literal record in the table. -/
theorem tableCircuit_clean {n : ℕ} (table : List (MatchedInstruction n)) (dirtySpace : Qubits n → Prop)
    (hSpace : ∀ g ∈ table, ∀ x, dirtySpace x ↔ dirty g.layout x ∨ x g.layout.target = true)
    (ψ : QState n) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits n) (hx : dirtySpace x) :
    runLayered (tableCircuit table) ψ x = 0 := by
  induction table generalizing ψ with
  | nil => exact hψ x hx
  | cons g gs ih =>
    have hGate (y : Qubits n) (hy : dirtySpace y) : runLayered (matchedCircuit g) ψ y = 0 :=
      matchedCircuit_clean g ψ (fun z hz => hψ z ((hSpace g List.mem_cons_self z).mpr hz)) y
        ((hSpace g List.mem_cons_self y).mp hy)
    simp only [tableCircuit, List.flatMap_cons, run_append]
    exact ih (fun q hq => hSpace q (List.mem_cons_of_mem _ hq)) _ hGate

private theorem pattern_in_fiber {n : ℕ} (L : Layout n) (g : Instr n) (x y : Qubits n)
    (hFree : ∀ t ∈ L.pattern, t.1 ∉ g.support) (hFiber : ∀ k, k ∉ g.support → y k = x k) :
    patternMatches L y = patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [hFiber t.1 (hFree t ht)] using h t ht
  · intro h t ht
    simpa only [hFiber t.1 (hFree t ht)] using h t ht

/-- A fixed table of padded native-gate records implements the gate word selected
by the program register. The supplied input amplitudes may be entangled with the
program, while its bit values and the initialized workspace are preserved. -/
theorem run_tableCircuit {n : ℕ} (table : List (MatchedInstruction n)) (dirtySpace : Qubits n → Prop)
    (hSpace : ∀ g ∈ table, ∀ x, dirtySpace x ↔ dirty g.layout x ∨ x g.layout.target = true)
    (hData : ∀ a ∈ table, ∀ b ∈ table, ∀ t ∈ a.layout.pattern, t.1 ∉ b.gate.support)
    (ψ : QState n) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits n) (hx : ¬dirtySpace x) :
    runLayered (tableCircuit table) ψ x = runLayer (selectedGates table x) ψ x := by
  induction table using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton word g ih =>
    have hMem : g ∈ word ++ [g] := by simp
    have hSpaceWord : ∀ a ∈ word, ∀ y, dirtySpace y ↔ dirty a.layout y ∨ y a.layout.target = true :=
      fun a ha => hSpace a (List.mem_append_left _ ha)
    have hDataWord : ∀ a ∈ word, ∀ b ∈ word, ∀ t ∈ a.layout.pattern, t.1 ∉ b.gate.support :=
      fun a ha b hb => hData a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
    let state := runLayered (tableCircuit word) ψ
    have hState : ∀ y, dirtySpace y → state y = 0 := tableCircuit_clean word dirtySpace hSpaceWord ψ hψ
    have hZero : x g.layout.zero = false := Bool.eq_false_iff.mpr (fun hz => hx ((hSpace g hMem x).mpr (.inl (.inl hz))))
    have hFlag : x g.layout.target = false := Bool.eq_false_iff.mpr (fun hg => hx ((hSpace g hMem x).mpr (.inr hg)))
    have hRun : runLayered (tableCircuit (word ++ [g])) ψ x = runLayered (matchedCircuit g) state x := by
      simp [tableCircuit, List.flatMap_append, run_append, state]
    have hWord : selectedGates (word ++ [g]) x = selectedGates word x ++
        (if patternMatches g.layout x then [g.gate] else []) := by
      cases hg : patternMatches g.layout x <;> simp [selectedGates, hg]
    rw [hRun, run_matchedCircuit_cleanFlag g state (fun y hy => hState y ((hSpace g hMem y).mpr (.inl hy))) x hZero hFlag,
      hWord]
    cases hg : patternMatches g.layout x with
    | false =>
      simpa [hg, state] using ih hSpaceWord hDataWord x hx
    | true =>
      simp only [↓reduceIte]
      rw [show runLayer (selectedGates word x ++ [g.gate]) ψ x =
        runLayer [g.gate] (runLayer (selectedGates word x) ψ) x from congrFun (List.foldl_append ..) x]
      change g.gate.apply state x = g.gate.apply (runLayer (selectedGates word x) ψ) x
      apply NativeControlledGates.gate_preserves_fiber
      intro y hy
      have hySafe : ¬dirtySpace y := by
        intro hyBad
        apply hx
        have hyW := (hSpace g hMem y).mp hyBad
        apply (hSpace g hMem x).mpr
        rcases hyW with hd | ht
        · exact .inl (dirty_preserved_in_gate_fiber g y x (fun j hj => (hy j hj).symm) hd)
        · exact .inr ((hy g.layout.target g.targetFree).symm.trans ht)
      change runLayered (tableCircuit word) ψ y = _
      rw [ih hSpaceWord hDataWord y hySafe]
      have hSameWord : selectedGates word y = selectedGates word x := by
        apply List.filterMap_congr
        intro a ha
        have he := pattern_in_fiber a.layout g.gate x y (hData a (List.mem_append_left _ ha) g hMem) hy
        rw [he]
      rw [hSameWord]

private theorem numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by
  simp [numInstr]

theorem circuit_valid {n : ℕ} (L : Layout n) : ∀ l ∈ circuit L, LayerOk l := by
  intro l hl
  simp only [circuit, List.mem_append, List.mem_singleton] at hl
  rcases hl with (rfl | hl) | rfl
  · simp [LayerOk]
  · exact nativeLayeredWord_valid _ _ hl
  · simp [LayerOk]

theorem matchedCircuit_valid {n : ℕ} (g : MatchedInstruction n) :
    ∀ l ∈ matchedCircuit g, LayerOk l := by
  intro l hl
  simp only [matchedCircuit, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact circuit_valid _ _ hl
  · exact singletonLayers_layerOk _ _ hl
  · exact circuit_valid _ _ hl

/-- Literal dispatch uses two record comparisons and one controlled native gate. -/
theorem matchedCircuit_numInstr_le {n : ℕ} (g : MatchedInstruction n) :
    numInstr (matchedCircuit g) ≤ 2 * (2 + 35 * (126 * (g.layout.pattern.length + 1) + 92)) + 75 := by
  simp only [matchedCircuit, numInstr_append, singletonLayers_numInstr]
  have hCompare := circuit_numInstr_le g.layout
  have hGate : numInstr [controlledPart g] ≤ 75 := by
    simpa [numInstr, controlledPart] using NativeControlledGates.controlledInstr_length
      g.layout.target g.layout.zero g.gate g.targetFree g.zeroFree (target_ne_zero g.layout)
  omega

theorem tableCircuit_valid {n : ℕ} (table : List (MatchedInstruction n)) :
    ∀ l ∈ tableCircuit table, LayerOk l := by
  intro l hl
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hl
  exact matchedCircuit_valid g l hg

/-- The table cost is linear in both the number and the maximum length of records. -/
theorem tableCircuit_numInstr_le {n : ℕ} (table : List (MatchedInstruction n)) (b : ℕ)
    (hLen : ∀ g ∈ table, g.layout.pattern.length ≤ b) :
    numInstr (tableCircuit table) ≤ table.length * (2 * (2 + 35 * (126 * (b + 1) + 92)) + 75) := by
  induction table with
  | nil => simp only [tableCircuit, List.flatMap_nil, numInstr, List.map_nil, List.sum_nil,
      List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons g gs ih =>
    rw [tableCircuit, List.flatMap_cons, numInstr_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hTail := ih (fun a ha => hLen a (List.mem_cons_of_mem _ ha))
    have hHead := matchedCircuit_numInstr_le g
    have h := hLen g List.mem_cons_self
    change numInstr (gs.flatMap matchedCircuit) ≤ _ at hTail
    omega

end QSampVerif.NativeLiteralMatch
