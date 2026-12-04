import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalBasis

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev TerminalStart (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

theorem targetChronologicalHadamardSucc {lam : ℕ} {C : TargetCircuit}
    (i : Fin (Last lam C)) (r : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .h r) :
    targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val+1 := by
  have he := targetReadGateStart_succ lam C i
  rw [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at he
  exact he

noncomputable def targetWindowMatrixMove {a b : ℕ} {I J I' J' : Type}
    (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (M : Matrix (NativeMeasuredWord b × J) I ℂ) : Matrix (NativeMeasuredWord a × J') I' ℂ :=
  M.submatrix ((Equiv.cast (congrArg NativeMeasuredWord width)).prodCongr result) source

noncomputable def targetChronologicalTerminalEquiv {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : ℕ) :
    targetChronologicalBasis v lam C R hOut split tracks (TerminalStart lam C+s) ≃
      TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R) (TerminalStart lam C+s) := by
  cases s with
  | zero =>
    rw [Nat.add_zero,targetChronologicalBasis_boundary v lam C R hOut split tracks (Last lam C) le_rfl]
    exact targetTerminalGateBasis v lam C hOut R
  | succ s =>
    exact Equiv.cast (targetChronologicalBasis_terminal R hOut split tracks (s+1) (Nat.succ_pos _))

/-- The native loaded matrix at each certified original target step.
The physical side uses the original selected wire order. The clear
side uses the strict decoder's frame and the original trap permutation. -/
noncomputable def TargetChronologicalRead.prepare {v lam : ℕ} {C : TargetCircuit} {k : ℕ}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (select : Fin (Last lam C) → Fin 3 → Bool)
    (r : TargetChronologicalRead lam C k) (clear : Option (Equiv.Perm (Positions v) × TargetPadRefinement lam C)) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × targetChronologicalBasis v lam C R hOut split tracks (k+1))
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ := by
  cases r with
  | hadamard i wire hGate =>
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    have hEnd : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) =
        TargetGateBoundaryBasis v lam C R (i.val+1) := by
      rw [← targetChronologicalHadamardSucc i wire hGate]
      exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt
    let e₁ := Equiv.cast hEnd
    have hWidth : targetReadPadWidth v lam C (targetReadGateStart lam C i.val) = 1*(3*7^v+3*7^v) := by
      rw [targetReadPadWidth,targetReadRound_hadamard lam C i wire hGate,targetRoundPadWidth]
    let Ref := TargetGateOutside v lam C R i
    let H := loadedHadamardPreparation v (Width lam C) wire Ref
    let M : Matrix (HWord v × (RegisterBasis v (Width lam C) × Ref)) (LoadedHadamardBasis v (Width lam C) Ref) ℂ :=
      match clear with
      | none => preparePhysicalBellRead v 1 (Equiv.refl _) H
      | some (π,b) =>
        let frame := Function.update (fun _ : Fin (Width lam C) => (false,false)) wire (b.hadamard i)
        let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
        ((1 : Matrix (HWord v) (HWord v) ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H
    exact targetWindowMatrixMove hWidth (e₀.trans (targetGateHadamardInput R i wire hGate))
      (e₁.trans (targetGateHadamardOutput R i wire hGate).symm) M
  | ccz i a b c s hGate =>
    let operand := targetCCZOperandEmbedding lam C i ![a,b,c] hGate
    let Ref := TargetCCZGateOutside v lam C R i operand
    letI : Fintype Ref := targetCCZGateOutsideFintype v R i operand
    let C₀ := Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a b c hGate s.val s.isLt.le)
    have hNext : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+s.val+1) =
        TargetCCZGateWindowBasis v R i operand split tracks (s.val+1) := by
      rw [Nat.add_assoc]
      exact targetChronologicalBasis_ccz R hOut split tracks i a b c hGate (s.val+1) s.isLt
    let C₁ := Equiv.cast hNext
    let chart := targetCCZGateWindowEquiv (v := v) R i a b c hGate operand split tracks (select i)
    have hWidth : targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) = nativeUseLayerGroupWidth v s := by
      rw [targetReadPadWidth,targetReadRound_ccz lam C i a b c s hGate,targetRoundPadWidth]
      rfl
    let M := match clear with
      | none => targetCCZPauliPrepareAt (R := Ref) v split tracks s
      | some (π,b) => targetCCZPauliClearAt (R := Ref) v split tracks π (b.ccz i) s
    exact targetWindowMatrixMove hWidth (C₀.trans (chart s.val)) (C₁.trans (chart (s.val+1))) M
  | terminal j =>
    let Ref := TargetTerminalGateReference v lam C hOut R
    let E := targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks
    let π := (clear.map Prod.fst).getD (Equiv.refl _)
    let M := targetTerminalDeleteMatrixAt v lam C Ref π (TerminalStart lam C+j.val)
    have hNext : TerminalStart lam C+(j.val+1) = TerminalStart lam C+j.val+1 := (Nat.add_assoc ..).symm
    let endEq := Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) hNext.symm)
    let endDelete := Equiv.cast (congrArg (TargetTerminalDeleteBasis v lam C Ref) hNext)
    exact targetWindowMatrixMove rfl (E j.val) ((endEq.trans (E (j.val+1))).trans endDelete) M

/-- A single preparation schedule on the absolute clock of the
original target verifier, before and after the original pad transport. -/
noncomputable def targetChronologicalPrepare {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (select : Fin (Last lam C) → Fin 3 → Bool) (clear : Option (Equiv.Perm (Positions v) × TargetPadRefinement lam C))
    (k : ℕ) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × targetChronologicalBasis v lam C R hOut split tracks (k+1))
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ :=
  if hk : k < (targetReadRounds lam C).length then
    (targetChronologicalReadAt hk).prepare R hOut split tracks select clear
  else 0

theorem targetChronologicalPrepare_on {v lam : ℕ} {C : TargetCircuit} {k : ℕ} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (select : Fin (Last lam C) → Fin 3 → Bool) (clear : Option (Equiv.Perm (Positions v) × TargetPadRefinement lam C))
    (r : TargetChronologicalRead lam C k) :
    targetChronologicalPrepare R hOut split tracks select clear k = r.prepare R hOut split tracks select clear := by
  have hk : k < (targetReadRounds lam C).length :=
    List.getElem?_eq_some_iff.mp r.getElem |>.choose
  rw [targetChronologicalPrepare,dif_pos hk,Subsingleton.elim (targetChronologicalReadAt hk) r]

private theorem targetWindowMatrixMove_isometry {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (M : Matrix (NativeMeasuredWord b × J) I ℂ) (h : Mᴴ * M = 1) :
    (targetWindowMatrixMove width source result M)ᴴ * targetWindowMatrixMove width source result M = 1 := by
  cases width
  exact nativePacketPreparation_reindex_isometry source result M h

theorem targetChronologicalPrepare_isometry {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (select : Fin (Last lam C) → Fin 3 → Bool) (k : ℕ) (hk : k < (targetReadRounds lam C).length) :
    let W := targetChronologicalPrepare (v := v) R hOut split tracks select none k
    Wᴴ * W = 1 := by
  intro W
  let r := targetChronologicalReadAt hk
  dsimp only [W]
  rw [targetChronologicalPrepare_on R hOut split tracks select none r]
  clear_value r
  cases r with
  | hadamard i wire hGate =>
    rw [TargetChronologicalRead.prepare]
    apply targetWindowMatrixMove_isometry
    let Ref := TargetGateOutside v lam C R i
    let prepared := loadedHadamardPreparation v (Width lam C) wire Ref
    have hLoad := loadedHadamardPreparation_unitary (Ref := Ref) v (Width lam C) wire
    have hRead := (preparePhysicalBellRead_unitary v 1 (Equiv.refl _) prepared (by
      constructor
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.1
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.2
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h)).1
    ext a c
    have h := congrArg (fun M => M a c) hRead
    by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
  | ccz i a b c s hGate =>
    rw [TargetChronologicalRead.prepare]
    apply targetWindowMatrixMove_isometry
    exact targetCCZPauliPrepareAt_unitary v split tracks s s.isLt
  | terminal j =>
    rw [TargetChronologicalRead.prepare]
    apply targetWindowMatrixMove_isometry
    have hj : TerminalStart lam C+j.val < TerminalStart lam C+C.outW.length := by
      rw [← targetTerminalWires_length lam C]
      exact Nat.add_lt_add_left j.isLt _
    let Ref := TargetTerminalGateReference v lam C hOut R
    have hRead := targetTerminalDeleteMatrixAt_isometry v lam C Ref (Equiv.refl _)
      (TerminalStart lam C+j.val) (Nat.le_add_right _ _) hj
    ext a c
    have h := congrArg (fun M => M a c) hRead
    by_cases e : a = c <;> simpa only [Option.map_none,Option.getD_none,Matrix.one_apply,e,if_true,if_false] using h

/-- A scheduled width alignment changes the word coordinate and both
register charts of a pad-transport identity together. -/
theorem targetWindowMatrixMove_transport {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (W U : Matrix (NativeMeasuredWord b × J) I ℂ) (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (p : NativeMeasuredWord b × NativeMeasuredWord b) (phase : ZMod 2)
    (h : W * P = PauliBinary.sign phase • ((wordPadMatrix p ⊗ₖ Q) * U)) :
    targetWindowMatrixMove width source result W * P.submatrix source source =
      PauliBinary.sign phase •
        ((wordPadMatrix ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) width.symm)) p) ⊗ₖ
          Q.submatrix result result) * targetWindowMatrixMove width source result U) := by
  cases width
  exact nativePacketPadTransport_reindex source result W U P Q p phase h

end QSampVerif
