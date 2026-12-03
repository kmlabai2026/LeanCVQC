import Theorems.Lem_QSampVerif_NativeEvalProgram

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramInterpreter

noncomputable section

variable {m n gates reports : ℕ}

private theorem interpreter_static {data slots bits : ℕ}
    (x y : Qubits (NativeProgramInterpreter.width data slots bits))
    (h : ∀ i, data ≤ i.val → y i = x i) :
    (NativeProgramInterpreter.dirty x ↔ NativeProgramInterpreter.dirty y) ∧
      ∀ s, NativeProgramInterpreter.readRecord (n := data) y s =
        NativeProgramInterpreter.readRecord (n := data) x s := by
  have hZero : y (zeroWire data slots bits) = x (zeroWire data slots bits) := h _ (by
    change data ≤ data + slots * bits + bits + 3
    omega)
  have hCarry (i : Fin (bits + 2)) : y (carryWire data slots bits i) = x (carryWire data slots bits i) := h _ (by
    change data ≤ data + slots * bits + 1 + i.val
    omega)
  have hSelect : y (selectionWire data slots bits) = x (selectionWire data slots bits) := h _ (by
    change data ≤ data + slots * bits
    omega)
  refine ⟨?_, fun s => ?_⟩
  · simp only [NativeProgramInterpreter.dirty, hZero, hCarry, hSelect]
  · funext j
    exact h (recordWire data slots bits s j) (by change data ≤ data + s.val * bits + j.val; omega)

/-- Both immutable programs and clean scratch spaces are ready for Eval. -/
def installed (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) : Prop :=
  ¬gateDirty L x ∧ ¬readoutDirty L x ∧ hasGateCode L word x ∧ hasReadout L route x

private theorem installed_static (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x y : Qubits m)
    (hG : ∀ i, n ≤ i.val → y (L.program i) = x (L.program i))
    (hR : ∀ i, n + reports ≤ i.val → y (L.readout i) = x (L.readout i)) :
    installed L word route y ↔ installed L word route x := by
  obtain ⟨hg, hgCode⟩ := interpreter_static (x ∘ L.program) (y ∘ L.program) hG
  obtain ⟨hr, hrCode⟩ := interpreter_static (x ∘ L.readout) (y ∘ L.readout) hR
  simp only [installed, gateDirty, readoutDirty, hasGateCode, hasReadout, ← hg, ← hr, hgCode, hrCode]

private theorem installed_data (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (y : Qubits n) :
    installed L word route (Steane.replaceBits (NativeEvalProgram.dataWire L) x y) ↔
      installed L word route x := by
  apply installed_static
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have hh := congrArg Fin.val (L.program.injective hi)
    change i.val = j.val at hh
    have hI := i.isLt
    omega
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have h := (L.dataAgreement i).symm.trans hi
    have hh := congrArg Fin.val (L.readout.injective h)
    change i.val = j.val at hh
    have hI := i.isLt
    omega

private theorem installed_readout (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (y : Qubits (n + reports)) :
    installed L word route (Steane.replaceBits (readoutMutable L) x y) ↔
      installed L word route x := by
  apply installed_static
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    obtain ⟨q, hq, _⟩ := L.disjointBanks j _ hi.symm
    have hh := congrArg Fin.val hq
    change j.val = q.val at hh
    have hQ := q.isLt
    omega
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have hh := congrArg Fin.val (L.readout.injective hi)
    change i.val = j.val at hh
    have hI := i.isLt
    omega

/-- No nonzero amplitude moves outside its installed program and clean
workspace during the complete native interpreter. -/
theorem circuit_installed {L : Layout m n gates reports} {word : List (Instr n)}
    {route : Fin reports → Option (Fin n)} (ψ : QState m)
    (hψ : ∀ x, ψ x ≠ 0 → installed L word route x)
    (x : Qubits m) (hx : runLayered (circuit L) ψ x ≠ 0) : installed L word route x := by
  classical
  have hGate (y : Qubits m) (h : gateDirty L y) : ψ y = 0 := by
    by_contra hy
    exact (hψ y hy).1 h
  have hRead (y : Qubits m) (h : readoutDirty L y) : ψ y = 0 := by
    by_contra hy
    exact (hψ y hy).2.1 h
  by_contra hBad
  apply hx
  refine circuit_preserves_support L ψ hGate hRead (fun y => ¬installed L word route y)
    (fun y u h => fun hy => h ((installed_data L word route y u).mp hy))
    (fun y u h => fun hy => h ((installed_readout L word route y u).mp hy))
    (fun y h => by by_contra hy; exact h (hψ y hy)) x hBad

end

end QSampVerif.NativeEvalProgram
