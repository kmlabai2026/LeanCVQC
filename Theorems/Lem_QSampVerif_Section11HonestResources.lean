import Theorems.Lem_QSampVerif_OrdinaryHonestCiphertext
import Theorems.Lem_QSampVerif_RealCopyCompiledReadout

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- The declaration of an honest gadget trial determines only its public gate
and the geometry for that gate. -/
inductive Section11GadgetType (m : ℕ)
  | hadamard
  | cnot (control target : Fin m) (distinct : control ≠ target)

/-- A fresh, disjoint gadget trial with its actual private order, physical
layout, and original leaf keys. -/
structure Section11GadgetTrial (v : ℕ) where
  arity : ℕ
  width : ℕ
  depth : ℕ
  layout : GadgetEndpoint arity × Fin (Block v) ≃ Fin width
  order : Bool
  kind : Section11GadgetType arity
  keys : LeafPads width depth

noncomputable def Section11GadgetTrial.branch {v : ℕ} (g : Section11GadgetTrial v) :
    TreeReports g.width g.depth → Word g.width → ℂ :=
  match g.kind with
  | .hadamard => honestPaddedGadgetTree g.layout g.order true g.depth g.keys
  | .cnot control target h =>
    fun r => honestPaddedGadgetTree g.layout g.order false g.depth g.keys r ∘
      (gadgetTerminalLowerCNOT g.layout control target h).pullback

noncomputable def Section11GadgetTrial.target {v : ℕ} (g : Section11GadgetTrial v) :
    Word g.width → ℂ :=
  match g.kind with
  | .hadamard =>
    let p := gadgetPublicPattern g.layout true
    wordPadMatrix (distillationTreePadEquiv p g.depth g.keys).1 *ᵥ
      gadgetWholePairPhysicalAmplitudes g.layout g.order true
  | .cnot control target h =>
    let p := gadgetPublicPattern g.layout false
    let C := gadgetTerminalLowerCNOT g.layout control target h
    wordPadMatrix (C.padUpdate (distillationTreePadEquiv p g.depth g.keys).1) *ᵥ
      (gadgetWholePairPhysicalAmplitudes g.layout g.order false ∘ C.pullback)

theorem Section11GadgetTrial.output {v : ℕ} (g : Section11GadgetTrial v) :
    (∑ r, vectorWeight (g.branch r)) = 1 ∧
      ∀ x y, (∑ r, g.branch r x * star (g.branch r y)) = g.target x * star (g.target y) := by
  unfold Section11GadgetTrial.branch Section11GadgetTrial.target
  cases h : g.kind with
  | hadamard => exact honestPaddedGadgetTree_output g.layout g.order true g.depth g.keys
  | cnot control target distinct =>
    exact honestPaddedGadgetTree_terminalCNOT g.layout g.order control target distinct g.depth g.keys

/-- The ordinary zero bank and freshly assigned mixed-arity gadget bank have
separate initial authenticated leaves and their own report coordinates. -/
structure Section11ResourceBank (v zeroRoots gadgetRoots : ℕ) where
  π : Equiv.Perm (Fin (Block v))
  zeroDepth : Fin zeroRoots → ℕ
  zeroKeys : ∀ j, LeafPads (Block v) (zeroDepth j)
  gadget : Fin gadgetRoots → Section11GadgetTrial v

namespace Section11ResourceBank

private abbrev Id (zeros gadgets : ℕ) := Fin zeros ⊕ Fin gadgets

def Report {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    Id zeros gadgets → Type
  | .inl i => TreeReports (Block v) (B.zeroDepth i)
  | .inr i => TreeReports (B.gadget i).width (B.gadget i).depth

abbrev Basis {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    Id zeros gadgets → Type
  | .inl _ => Word (Block v)
  | .inr i => Word (B.gadget i).width

noncomputable instance reportFintype {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : Id zeros gadgets) : Fintype (B.Report i) := by
  cases i <;> exact inferInstanceAs (Fintype (TreeReports _ _))

instance basisFintype {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : Id zeros gadgets) : Fintype (B.Basis i) := by
  cases i <;> exact inferInstanceAs (Fintype (Word _))

noncomputable def branch {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    ∀ i : Id zeros gadgets, B.Report i → B.Basis i → ℂ
  | .inl i => honestPaddedZeroTree B.π (B.zeroDepth i) (B.zeroKeys i)
  | .inr i => (B.gadget i).branch

def zeroRootKeys {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : Fin zeros) : Word (Block v) × Word (Block v) :=
  (distillationTreePadEquiv (fun _ => false) (B.zeroDepth i) (B.zeroKeys i)).1

noncomputable def target {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    ∀ i : Id zeros gadgets, B.Basis i → ℂ
  | .inl i => wordPadMatrix (B.zeroRootKeys i) *ᵥ trapZeroPlaintextAmplitudes v B.π
  | .inr i => (B.gadget i).target

theorem trial_output {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : Id zeros gadgets) :
    (∑ r, ∑ x, ‖B.branch i r x‖ ^ 2) = 1 ∧
      ∀ x y, (∑ r, B.branch i r x * star (B.branch i r y)) = B.target i x * star (B.target i y) := by
  cases i with
  | inl i => exact honestPaddedZeroTree_output B.π (B.zeroDepth i) (B.zeroKeys i)
  | inr i => exact (B.gadget i).output

/-- The concrete combined Bank trial accepts with probability one and gives
exactly its ordered product of authenticated zero and fresh gadget outputs. -/
theorem output {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    (∑ r, ∑ x, ‖bankBranch B.branch r x‖ ^ 2) = 1 ∧
      ∀ x y, (∑ r, bankBranch B.branch r x * star (bankBranch B.branch r y)) =
        (∏ i, B.target i (x i)) * star (∏ i, B.target i (y i)) :=
  ⟨honestBank_mass B.branch (fun i => (B.trial_output i).1),
    honestBank_dyad B.branch B.target (fun i => (B.trial_output i).2)⟩

/-- Select the intended ordinary roots for data, work and spare rows and retain
the exact lifted key used by the physical raw-report adapter. -/
theorem initialized_input {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets)
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (assign : Fin rows ↪ Fin zeros)
    (x : Qubits physical) :
    (realCopyRowPad (selectedTrapRowKey locate assign B.zeroRootKeys) *ᵥ
      selectedTrapZeroInput locate B.π) x =
      ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i) :=
  selectedTrapZeroInput_ciphertext locate assign B.π B.zeroRootKeys x

/-- In the actual joint experiment, reorder the original ordinary address
space by the verifier's assignment and trace only the unassigned zero roots.
Every fresh gadget remains in the joint output with its own exact key. -/
theorem initialized_joint_density {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets)
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (assign : Fin rows ↪ Fin zeros)
    (x y : Qubits physical) (gx gy : ∀ i : Fin gadgets, Word (B.gadget i).width) :
    let U := {j : Fin zeros // j ∉ Set.range assign}
    let assemble : Qubits physical → (∀ i : Fin gadgets, Word (B.gadget i).width) →
      (U → Word (Block v)) → (∀ i : Id zeros gadgets, B.Basis i) := fun input g discard i =>
      match i with
      | .inl j => Sum.elim (trapBankRowChart locate input) discard ((selectedBankSplit assign).symm j)
      | .inr j => g j
    let init := realCopyRowPad (selectedTrapRowKey locate assign B.zeroRootKeys) *ᵥ selectedTrapZeroInput locate B.π
    let kept := fun input (g : ∀ i : Fin gadgets, Word (B.gadget i).width) =>
      init input * ∏ j, (B.gadget j).target (g j)
    (∑ raw, ∑ z, bankBranch B.branch raw (assemble x gx z) * star (bankBranch B.branch raw (assemble y gy z))) =
      kept x gx * star (kept y gy) := by
  classical
  dsimp only
  let U := {j : Fin zeros // j ∉ Set.range assign}
  let chart := trapBankRowChart locate
  let assemble : Qubits physical → (∀ i : Fin gadgets, Word (B.gadget i).width) →
      (U → Word (Block v)) → (∀ i : Id zeros gadgets, B.Basis i) := fun input g discard i =>
      match i with
      | .inl j => Sum.elim (chart input) discard ((selectedBankSplit assign).symm j)
      | .inr j => g j
  let init := realCopyRowPad (selectedTrapRowKey locate assign B.zeroRootKeys) *ᵥ selectedTrapZeroInput locate B.π
  let kept := fun input (g : ∀ i : Fin gadgets, Word (B.gadget i).width) =>
    init input * ∏ j, (B.gadget j).target (g j)
  let rem := fun z : U → Word (Block v) => ∏ j, B.target (.inl j.1) (z j)
  have hWeight (i : Fin zeros) : vectorWeight (B.target (.inl i)) = 1 :=
    (wordPad_weight (B.zeroRootKeys i) _).trans (trapZeroPlaintext_normalized v B.π)
  have hNorm : (∑ z, ‖rem z‖ ^ 2) = 1 := by
    simp only [rem, norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun (j : U) z => ‖B.target (.inl j.1) z‖ ^ 2)).symm.trans
      (Finset.prod_congr rfl (fun j _ => hWeight j.1) |>.trans (by simp))
  have hSplit (input : Qubits physical) (g : ∀ i : Fin gadgets, Word (B.gadget i).width)
      (z : U → Word (Block v)) :
      (∏ i, B.target i (assemble input g z i)) = kept input g * rem z := by
    rw [Fintype.prod_sum_type]
    change (∏ j, B.target (.inl j) (Sum.elim (chart input) z ((selectedBankSplit assign).symm j))) *
      (∏ j, (B.gadget j).target (g j)) = kept input g * rem z
    rw [selectedBank_factor (A := Word (Block v)) assign (fun j => B.target (.inl j)) (chart input) z,
      ← B.initialized_input locate assign input]
    unfold kept
    change (init input * rem z) * (∏ j, (B.gadget j).target (g j)) =
      (init input * ∏ j, (B.gadget j).target (g j)) * rem z
    ac_rfl
  change (∑ raw, ∑ z, bankBranch B.branch raw (assemble x gx z) * star (bankBranch B.branch raw (assemble y gy z))) =
    kept x gx * star (kept y gy)
  rw [Finset.sum_comm]
  calc
    _ = ∑ z, (kept x gx * rem z) * star (kept y gy * rem z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [B.output.2, hSplit, hSplit]
    _ = (kept x gx * star (kept y gy)) * ∑ z, ((‖rem z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hR : rem z * star (rem z) = ((‖rem z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hR, star_mul]
      ac_rfl
    _ = _ := by rw [← Complex.ofReal_sum, hNorm, Complex.ofReal_one, mul_one]

/-- The physical real-copy adapter reads the actual designated root
ciphertexts with their retained pads. Its decoded branch law is that of the
given physical circuit on the initialized trap-encoded input. -/
theorem initialized_compiled_readout {v zeros gadgets rows n : ℕ}
    (B : Section11ResourceBank v zeros gadgets)
    (locate : Fin rows × Fin (Block v) ≃ Fin (n+2)) (assign : Fin rows ↪ Fin zeros)
    (c : Layered n) (slots : ℕ) (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (reports : ℕ → RealCopyColumnRecord (n+2)) (raw : Qubits (n+2)) :
    let key := selectedTrapRowKey locate assign B.zeroRootKeys
    let input := fun x : Qubits (n+2) => ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i)
    let state := selectedTrapZeroInput locate B.π
    let run := runRealCopyCompiled c slots key reports
    ‖(run.2 *ᵥ input) raw‖ ^ 2 =
      ((2 : ℝ) ^ (n+2))⁻¹ ^ (8 * slots) *
        ‖runLayered (brickworkPaddedCircuit c) state (realCopyDecodeOutput run.1 raw)‖ ^ 2 := by
  dsimp only
  let key := selectedTrapRowKey locate assign B.zeroRootKeys
  let state := selectedTrapZeroInput locate B.π
  have hIn : (fun x => ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i)) =
      realCopyRowPad key *ᵥ state := funext fun x => (B.initialized_input locate assign x).symm
  rw [hIn]
  exact runRealCopyCompiled_readout c slots hSlots key reports state raw

end Section11ResourceBank
end QSampVerif
