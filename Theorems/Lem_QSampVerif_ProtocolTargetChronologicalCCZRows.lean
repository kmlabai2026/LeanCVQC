import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalHadamardRows
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauli

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev LocalWord (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

section

variable {v lam : ℕ} {C : TargetCircuit} (R : Type) (hOut : C.outW.Nodup)
  (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
  (selected : Fin (Last lam C) → Fin 3 → Bool) (i : Fin (Last lam C)) (a d e : Fin (Width lam C))
  (h : (compiledTargetWord lam C)[i] = .ccz a d e)

private abbrev Operand : Fin 3 ↪ Fin (Width lam C) := targetCCZOperandEmbedding lam C i ![a,d,e] h
private abbrev Ref := TargetCCZGateOutside v lam C R i (Operand i a d e h)
private abbrev B := targetChronologicalBasis v lam C R hOut split tracks
private abbrev Clock (s : ℕ) := targetReadGateStart lam C i.val+s

/-- Use the exact selected CCZ register at any finite cut of its
original ten-read chronological window. -/
noncomputable def targetCCZChronologicalClearBasis (s : Fin 11) :
    B (v := v) (lam := lam) R hOut split tracks (Clock i s.val) ≃ NativeUseRegister v split tracks s (Ref (v := v) R i a d e h) :=
  (Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e h s.val
      (Nat.le_of_lt_succ s.isLt))).trans
    ((targetCCZGateWindowEquiv (v := v) R i a d e h (Operand i a d e h) split tracks (selected i) s.val).trans
      (targetCCZPauliFiniteBasis v split tracks (Ref (v := v) R i a d e h) s))

include a d e h in
private theorem targetCCZChronologicalWidth (s : Fin 10) :
    targetReadPadWidth v lam C (Clock i s.val) = (nativeUseLayerGroup s).width v :=
  congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e s h)

variable [Fintype R]

/-- The physical column of each chronological clear read agrees with
the corresponding native CCZ preparation, including its exact decoded
frame and retained lower and unopened packet coordinates. -/
theorem targetChronologicalCCZ_clearRow (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (s : Fin 10) (w : LocalWord v s)
    (ψ : NativeUseRegister v split tracks s.castSucc (Ref (v := v) R i a d e h) → ℂ) :
    let V := Ref (v := v) R i a d e h
    letI : Fintype V := targetCCZGateOutsideFintype v R i (Operand i a d e h)
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    let U := targetChronologicalPrepare (v := v) R hOut split tracks selected (some (π,b))
    let width := targetCCZChronologicalWidth (v := v) i a d e h s
    (fun z : B (v := v) (lam := lam) R hOut split tracks (Clock i s.succ.val) =>
      (U (Clock i s.val) *ᵥ (ψ ∘ E s.castSucc)) (Equiv.cast (congrArg NativeMeasuredWord width.symm) w,z)) =
      (fun z => (nativeUsePlacedDecodedPrepare (Ref := V) v split tracks π s (b.ccz i) *ᵥ ψ) (w,E s.succ z)) := by
  intro V E U width
  let : Fintype V := targetCCZGateOutsideFintype v R i (Operand i a d e h)
  let r := TargetChronologicalRead.ccz i a d e s h
  rw [show U (Clock i s.val) = r.prepare R hOut split tracks selected (some (π,b)) from
    targetChronologicalPrepare_on R hOut split tracks selected (some (π,b)) r]
  let W := nativeUsePlacedDecodedPrepare (Ref := V) v split tracks π s (b.ccz i)
  have hChart : r.prepare R hOut split tracks selected (some (π,b)) =
      targetWindowMatrixMove width (E s.castSucc) (E s.succ) W := by
    simp only [r,TargetChronologicalRead.prepare]
    unfold targetCCZPauliClearAt
    rw [dif_pos s.isLt]
    rfl
  rw [hChart,targetWindowMatrixMove_row]
  have hi : (ψ ∘ E s.castSucc) ∘ (E s.castSucc).symm = ψ := by
    funext z
    exact congrArg ψ ((E s.castSucc).apply_symm_apply z)
  funext z
  exact congrArg (fun f => (W *ᵥ f) (w,E s.succ z)) hi

/-- The clear row trajectory on the absolute native schedule of a
single original CCZ gate. Both original word labels are retained. -/
noncomputable def targetChronologicalCCZClearTrajectory (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, LocalWord v s × LocalWord v s) (y : ∀ s : Fin 10, LocalWord v s)
    (ψ : B (v := v) (lam := lam) R hOut split tracks (Clock i 0) → ℂ) :
    (s : Fin 11) → B (v := v) (lam := lam) R hOut split tracks (Clock i s.val) → ℂ :=
  let U := targetChronologicalPrepare (v := v) R hOut split tracks selected (some (π,b))
  Fin.induction (motive := fun s => B (v := v) (lam := lam) R hOut split tracks (Clock i s.val) → ℂ) ψ (fun s u z =>
    let width := targetCCZChronologicalWidth (v := v) i a d e h s
    (U (Clock i s.val) *ᵥ u)
      (Equiv.cast (congrArg NativeMeasuredWord width.symm) (y s+(q s).1),z))

/-- The literal whole CCZ clear trajectory is the checked native
ten-read trajectory on the same original absolute clock. -/
theorem targetChronologicalCCZClearTrajectory_eq (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, LocalWord v s × LocalWord v s) (y : ∀ s : Fin 10, LocalWord v s)
    (ψ : Qubits 6 → Ref (v := v) R i a d e h → ℂ) (s : Fin 11) :
    let V := Ref (v := v) R i a d e h
    letI : Fintype V := targetCCZGateOutsideFintype v R i (Operand i a d e h)
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
      (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) s =
      targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y s ∘ E s := by
  intro V E
  let : Fintype V := targetCCZGateOutsideFintype v R i (Operand i a d e h)
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    unfold targetChronologicalCCZClearTrajectory targetCCZPauliPlainTrajectory
    rw [Fin.induction_succ,Fin.induction_succ]
    change (fun z => (targetChronologicalPrepare (v := v) R hOut split tracks selected (some (π,b)) (Clock i s.val) *ᵥ
        targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
          (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) s.castSucc)
        (Equiv.cast (congrArg NativeMeasuredWord (targetCCZChronologicalWidth (v := v) i a d e h s).symm) (y s+(q s).1),z)) = _
    rw [ih]
    let localState := targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y s.castSucc
    have hRow := targetChronologicalCCZ_clearRow R hOut split tracks selected i a d e h π b s (y s+(q s).1) localState
    refine hRow.trans ?_
    funext z
    change (nativeUsePlacedDecodedPrepare v split tracks π s (b.ccz i) *ᵥ localState) (y s+(q s).1,E s.succ z) =
      (@measuredWordSlice _ (NativeUseRegister v split tracks s.succ V) instDecidableEqProd (y s+(q s).1) *ᵥ
        (nativeUsePlacedDecodedPrepare v split tracks π s (b.ccz i) *ᵥ localState)) (E s.succ z)
    exact (@nativeMeasuredWordSlice_mulVec _ (NativeUseRegister v split tracks s.succ V)
      _ instDecidableEqProd _ _ _).symm

end

end QSampVerif
