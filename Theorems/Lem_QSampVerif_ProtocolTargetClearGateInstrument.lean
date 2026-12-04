import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZBudget
import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedHadamard

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3300000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The strict saved refinement and the exact compatible clear words of
one original compiled instruction. -/
def TargetStrictGateRead (v : ℕ) (π : Equiv.Perm (Positions v)) {width : ℕ} :
    RealInstr width → Type
  | .h _ => Σ b : BellLabel, ↥(strictBellWords v 1 π (fun _ => b))
  | .ccz _ _ _ => Σ b : UseDecodedRecord, NativeUseBareBranchWords v π b 0 10

noncomputable instance targetStrictGateReadFintype (v : ℕ) (π : Equiv.Perm (Positions v))
    {width : ℕ} (g : RealInstr width) : Fintype (TargetStrictGateRead v π g) := by
  cases g <;> dsimp only [TargetStrictGateRead] <;> infer_instance

/-- Read the physical outcome flip of the original H gate from its
absolute Fourier table, using the actual native width. -/
noncomputable def targetHadamardGateMask {v lam : ℕ} {C : TargetCircuit}
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j)) :
    NativeMeasuredWord (1*(3*7^v+3*7^v)) :=
  (Equiv.cast (congrArg NativeMeasuredWord
    (congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate))))
      (q (targetReadGateStart lam C i.val))

/-- Read the window of physical flips at the actual ten original CCZ
cuts. Values outside this window are unused by the branch. -/
noncomputable def targetCCZGateMask {v lam : ℕ} {C : TargetCircuit}
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j)) (s : ℕ) :
    NativeMeasuredWord (nativeUseLayerGroupWidth v s) :=
  if hs : s < 10 then
    (Equiv.cast (congrArg NativeMeasuredWord (congrArg (targetRoundPadWidth v)
      (targetReadRound_ccz lam C i a d e ⟨s,hs⟩ hGate)))) (q (targetReadGateStart lam C i.val+s))
  else 0

/-- The exact reduced gate read acts on the arbitrary carried clear data
and retired register. The untouched fresh future remains outside it. -/
noncomputable def targetClearGateBranch {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin (Last lam C)) (g : RealInstr (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (r : TargetStrictGateRead v π g) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    TargetGateLivePast v lam C R (i.val+1) → ℂ := by
  cases g with
  | h wire =>
    exact targetClearLoadedHadamardGateBranch π i wire hGate r.1 (r.2.val+targetHadamardGateMask i wire hGate q) ψ
  | ccz a d e =>
    exact targetClearLoadedCCZGateBranch π split tracks i a d e hGate (targetCCZGateMask i a d e hGate q) r.1 r.2 ψ

/-- Summing every compatible original refinement at one compiled gate
does not increase the arbitrarily correlated incoming clear mass. -/
theorem targetClearGateBranch_mass_le {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin (Last lam C)) (g : RealInstr (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (ψ : TargetGateLivePast v lam C R i → ℂ) :
    (∑ r : TargetStrictGateRead v π g, nativePlainMass (targetClearGateBranch π split tracks i g hGate q r ψ)) ≤
      nativePlainMass ψ := by
  cases g with
  | h wire =>
    let m := targetHadamardGateMask i wire hGate q
    let value (b : BellLabel) (w : NativeMeasuredWord (1*(3*7^v+3*7^v))) :=
      nativePlainMass (targetClearLoadedHadamardGateBranch π i wire hGate b (w+m) ψ)
    change (∑ r : Σ b : BellLabel, ↥(strictBellWords v 1 π (fun _ => b)), value r.1 r.2.val) ≤ _
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ b : BellLabel, ∑ w ∈ strictBellWords v 1 π (fun _ => b), value b w :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_coe_sort (strictBellWords v 1 π (fun _ => b)) (value b))
      _ ≤ _ := targetClearLoadedHadamardGateBranch_strictMass_le π i wire hGate m ψ
  | ccz a d e =>
    change (∑ r : Σ b : UseDecodedRecord, NativeUseBareBranchWords v π b 0 10,
      nativePlainMass (targetClearLoadedCCZGateBranch π split tracks i a d e hGate
        (targetCCZGateMask i a d e hGate q) r.1 r.2 ψ)) ≤ _
    rw [Fintype.sum_sigma]
    exact targetClearLoadedCCZGateBranch_strictMass_le π split tracks i a d e hGate
      (targetCCZGateMask i a d e hGate q) ψ

/-- Chronological strict refinement of a complete consecutive original
gate window, retaining the input and output live charts. -/
noncomputable def targetClearGateWindowMass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j)) :
    (i count : ℕ) → i+count ≤ Last lam C → (TargetGateLivePast v lam C R i → ℂ) → ℝ
  | _,0,_,ψ => nativePlainMass ψ
  | i,count+1,h,ψ =>
    let j : Fin (Last lam C) := ⟨i,by omega⟩
    let g := (compiledTargetWord lam C)[j]
    ∑ r : TargetStrictGateRead v π g, targetClearGateWindowMass π split tracks q (i+1) count (by omega)
      (targetClearGateBranch π split tracks j g rfl q r ψ)

/-- Every original strict gate trajectory shares one incoming clear
mass budget after the private alternative-member orders are reindexed. -/
theorem targetClearGateWindowMass_le {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (i count : ℕ) (h : i+count ≤ Last lam C) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    targetClearGateWindowMass π split tracks q i count h ψ ≤ nativePlainMass ψ := by
  induction count generalizing i with
  | zero => exact le_rfl
  | succ count ih =>
    let j : Fin (Last lam C) := ⟨i,by omega⟩
    let g := (compiledTargetWord lam C)[j]
    let branch (r : TargetStrictGateRead v π g) := targetClearGateBranch π split tracks j g rfl q r ψ
    change (∑ r : TargetStrictGateRead v π g, targetClearGateWindowMass π split tracks q (i+1) count (by omega)
      (branch r)) ≤ _
    exact (Finset.sum_le_sum (fun r _ => ih (i+1) (by omega) (branch r))).trans
      (targetClearGateBranch_mass_le π split tracks j g rfl q ψ)

end QSampVerif
