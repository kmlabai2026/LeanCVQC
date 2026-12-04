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

/-- A trap hit on the first high-weight read of the original CCZ gate
annihilates its compatible clear vector on the full carried register. -/
theorem targetChronologicalCCZClearTrajectory_firstTrapZero (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (q : ∀ s : Fin 10, LocalWord v s × LocalWord v s) (y : ∀ s : Fin 10, LocalWord v s)
    (ψ : Qubits 6 → Ref (v := v) R i a d e h → ℂ)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup s))
    (j : Fin 10) (hLow : ∀ s : Fin 10, s < j → nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s))
    (hTrap : ¬nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup j) (q j)) (t : Fin 11) (ht : j.val < t.val) :
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
      (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) t = 0 := by
  intro E
  let V := Ref (v := v) R i a d e h
  let : Fintype V := targetCCZGateOutsideFintype v R i (Operand i a d e h)
  have hEq := targetChronologicalCCZClearTrajectory_eq R hOut split tracks selected i a d e h π b q y ψ t
  change _ = (targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y t) ∘ E t at hEq
  exact hEq.trans (congrArg (fun φ => φ ∘ E t)
    (targetCCZPauliPlainTrajectory_firstTrapZero v split tracks π (b.ccz i) ψ q y hY j hLow hTrap t ht))

/-- For compatible low-weight original replies the clear CCZ vector
rejoins the complete compiled live register. Its scalar and retired
lower bank are retained, including an arbitrary coherent reference. -/
theorem targetChronologicalCCZClearTrajectory_compiled (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (aux : UseAuxiliaryPads (Pad (Positions v)))
    (q : ∀ s : Fin 10, LocalWord v s × LocalWord v s) (y : ∀ s : Fin 10, LocalWord v s)
    (φ : Qubits (Width lam C) →
      ((Fin 3 → GadgetMemberEndpoint 2 → Report v) × TargetGateOutside v lam C R i) → ℂ)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e h
    let op := Operand i a d e h
    let focus := focusSelectedRegister op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) φ
    let ψ (x : Qubits 6) (z : Ref (v := v) R i a d e h) :=
      (magicState (x 0,x 1,x 2) : ℂ) * focus ![x 3,x 4,x 5] (z.2.1,(z.1,z.2.2))
    ∀ x : B (v := v) (lam := lam) R hOut split tracks (Clock i 10),
      let native := E 10 x
      let retired := native.2.2.1
      let spectator := native.2.2.2
      let live := (selectedRegister op (Report v)).symm (native.1,spectator.2.1)
      targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e h π b q y
        (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) 10 x =
      (targetCCZPauliTrajectoryCoeff v split tracks π (b.ccz i) q y 10 * (branchScale : ℂ)) *
        (nativeUseClearLower v tracks 3 retired * encodeRegister v (Width lam C) (Equiv.refl _)
          (fun _ => ⟨0,0⟩) (logicalInstruction (.ccz a d e) φ) live (spectator.1,spectator.2.2)) := by
  intro E op focus ψ x native retired spectator live
  let V := Ref (v := v) R i a d e h
  let : Fintype V := targetCCZGateOutsideFintype v R i (Operand i a d e h)
  have hEq := targetChronologicalCCZClearTrajectory_eq R hOut split tracks selected i a d e h π b q y ψ 10
  have hMove := congrFun hEq x
  change _ = targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y 10 native at hMove
  rw [hMove]
  let focused (z : Qubits 3) (s : V) := focus z (s.2.1,(s.1,s.2.2))
  have hStep := targetCCZPauliPlainTrajectory_ccz v split tracks π aux (b.ccz i) focused q y hY hLow
    native.1 retired spectator
  have hNative : native = (native.1,(),retired,spectator) :=
    Prod.ext rfl (Prod.ext (Subsingleton.elim (α := Unit) _ _) rfl)
  rw [hNative]
  change targetCCZPauliPlainTrajectory v split tracks π (b.ccz i) ψ q y 10 (native.1,(),retired,spectator) = _
  refine hStep.trans ?_
  let W := (Fin 3 → GadgetMemberEndpoint 2 → Report v) × TargetGateOutside v lam C R i
  let ζ := logicalInstruction (.ccz a d e) φ
  have hLogical : focusSelectedRegister op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ζ =
      logicalInstruction (.ccz (0 : Fin 3) 1 2) focus :=
    focusSelectedRegister_ccz op (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
  have hFocus : logicalInstruction (.ccz (0 : Fin 3) 1 2) focused =
      fun z (r : V) => focusSelectedRegister op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ζ z (r.2.1,(r.1,r.2.2)) := by
    rw [hLogical]
    rfl
  rw [hFocus]
  have hReg := encodeRegister_select (Ref := W) op (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) ζ live
    (spectator.1,spectator.2.2)
  have hSplit := (selectedRegister op (Report v)).apply_symm_apply (native.1,spectator.2.1)
  change (live ∘ op,(fun r => live r.val)) = (native.1,spectator.2.1) at hSplit
  rw [(Prod.mk.inj hSplit).1,(Prod.mk.inj hSplit).2] at hReg
  exact congrArg (fun value =>
    (targetCCZPauliTrajectoryCoeff v split tracks π (b.ccz i) q y 10 * (branchScale : ℂ)) *
      (nativeUseClearLower v tracks 3 retired * value)) hReg.symm

end

end QSampVerif
