import Theorems.Lem_QSampVerif_BoundedStackBoolean
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

/-- Number of input bits in each local transition table. This only depends on the
finite stack machine, independently of its runtime or register capacity. -/
abbrev lookupArity (M : Λ → Stmt Γ Λ σ) : ℕ :=
  fieldCount Γ Λ σ (3 * maxReadDepth M + 1)

/-- A native transition retains the old configuration, writes the new one, and
reuses a finite routing workspace. -/
abbrev nativeStepWidth (M : Λ → Stmt Γ Λ σ) (cap : ℕ) : ℕ :=
  let n := fieldCount Γ Λ σ cap
  n + NativeProgramInterpreter.width n n (lookupArity M)

def nativeStepLayout (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    NativeRoutedLookup.Layout (nativeStepWidth M cap) (fieldCount Γ Λ σ cap)
      (fieldCount Γ Λ σ cap) (lookupArity M) :=
  NativeRoutedLookup.onBanks (bitRoute M cap)

/-- The result wire order is the same as the source configuration's wire order. -/
def nativeStepResult (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    Fin (fieldCount Γ Λ σ cap) ↪ Fin (nativeStepWidth M cap) :=
  NativeRoutedLookup.dataWire (nativeStepLayout M cap)

/-- Actual Clifford+T transition circuit for the chosen capacity. -/
def nativeStep (M : Λ → Stmt Γ Λ σ) (cap : ℕ) : Layered (nativeStepWidth M cap) :=
  NativeRoutedLookup.circuit (nativeStepLayout M cap) (bitTable M cap)

omit [DecidableEq K] in
private theorem nativeStep_record {cap : ℕ} (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap)
    (x : Qubits (nativeStepWidth M cap))
    (hInput : ∀ i, x ((nativeStepLayout M cap).gather.input i) = pack R i)
    (hRecord : ∀ i j, x ((nativeStepLayout M cap).lookup
      (recordWire (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M) i j)) = false)
    (i : Fin (fieldCount Γ Λ σ cap)) :
    NativeRoutedLookup.record (nativeStepLayout M cap) x i =
        fun j => ((bitRoute M cap i j).map (pack R)).getD false := by
  have hWire : x ∘ (nativeStepLayout M cap).gather.input = pack R := funext hInput
  funext j
  have h := NativeRoutedLookup.onBanks_record (bitRoute M cap) x hRecord i j
  change _ = ((bitRoute M cap i j).map (x ∘ (nativeStepLayout M cap).gather.input)).getD false at h
  rw [hWire] at h
  exact h

/-- On an encoded source configuration, the fixed circuit XORs its exact next
configuration into the result register. Scratch and source values are preserved. -/
theorem run_nativeStep {cap : ℕ} (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap)
    (ψ : QState (nativeStepWidth M cap))
    (hψ : ∀ x, NativeRoutedLookup.dirty (nativeStepLayout M cap) x → ψ x = 0)
    (x : Qubits (nativeStepWidth M cap))
    (hx : ¬NativeRoutedLookup.dirty (nativeStepLayout M cap) x)
    (hInput : ∀ i, x ((nativeStepLayout M cap).gather.input i) = pack R i)
    (hRecord : ∀ i j, x ((nativeStepLayout M cap).lookup
      (recordWire (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M) i j)) = false) :
    runLayered (nativeStep M cap) ψ x = ψ (Steane.replaceBits (nativeStepResult M cap) x
      (fun i => xor (x (nativeStepResult M cap i)) (pack (stepRegisters M R) i))) := by
  have h := NativeRoutedLookup.run_circuit (nativeStepLayout M cap) (bitTable M cap) ψ hψ x hx
  simpa only [nativeStep_record M R x hInput hRecord, bitTable_correct, nativeStepResult, nativeStep] using h

/-- Applied to a basis configuration with fresh workspace, the transition writes
the next configuration in its original one-hot order. -/
theorem run_nativeStep_basis {cap : ℕ} (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap)
    (x : Qubits (nativeStepWidth M cap))
    (hx : ¬NativeRoutedLookup.dirty (nativeStepLayout M cap) x)
    (hInput : ∀ i, x ((nativeStepLayout M cap).gather.input i) = pack R i)
    (hRecord : ∀ i j, x ((nativeStepLayout M cap).lookup
      (recordWire (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M) i j)) = false)
    (hZero : ∀ i, x (nativeStepResult M cap i) = false) :
    runLayered (nativeStep M cap) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (nativeStepResult M cap) x (pack (stepRegisters M R))) := by
  have h := NativeRoutedLookup.run_basis (nativeStepLayout M cap) (bitTable M cap) x hx
  change runLayered (nativeStep M cap) (basisAmplitudes x) =
    basisAmplitudes (Steane.replaceBits (nativeStepResult M cap) x (fun i =>
      xor (x (nativeStepResult M cap i))
        (bitTable M cap i (NativeRoutedLookup.record (nativeStepLayout M cap) x i)))) at h
  simpa only [nativeStep_record M R x hInput hRecord, bitTable_correct, hZero, Bool.false_xor] using h

theorem nativeStep_clean (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (ψ : QState (nativeStepWidth M cap))
    (hψ : ∀ x, NativeRoutedLookup.dirty (nativeStepLayout M cap) x → ψ x = 0)
    (x : Qubits (nativeStepWidth M cap))
    (hx : NativeRoutedLookup.dirty (nativeStepLayout M cap) x) :
    runLayered (nativeStep M cap) ψ x = 0 :=
  NativeRoutedLookup.circuit_clean _ _ ψ hψ x hx

theorem nativeStep_valid (M : Λ → Stmt Γ Λ σ) (cap : ℕ) : ∀ l ∈ nativeStep M cap, LayerOk l :=
  NativeRoutedLookup.circuit_valid _ _

/-- An actual one-step circuit has a linear number of gates in the register
capacity, with coefficients determined by the machine. -/
theorem nativeStep_numInstr_le (M : Λ → Stmt Γ Λ σ) (cap : ℕ) :
    numInstr (nativeStep M cap) ≤
      (Fintype.card Λ + Fintype.card σ + cap * ∑ k, Fintype.card (Γ k)) *
        (2 * lookupArity M + 2 ^ lookupArity M *
          (2 * (2 + 35 * (126 * (lookupArity M + 1) + 92)) + 75)) := by
  rw [← fieldCount_eq (Γ := Γ) (Λ := Λ) (σ := σ)]
  have h := NativeRoutedLookup.circuit_numInstr_le (nativeStepLayout M cap) (bitTable M cap)
  refine h.trans_eq ?_
  ring

end

end QSampVerif.BoundedStackExecution
