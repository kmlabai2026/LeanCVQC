import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalMatrices
import Theorems.Lem_QSampVerif_NativePacketUniformReference

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)

private theorem matrix_card_eq_of_traces {A B : Type} [Fintype A] [Fintype B]
    (W : Matrix B A ℂ) (h₀ : (Wᴴ*W).trace = (Fintype.card A : ℂ))
    (h₁ : (W*Wᴴ).trace = (Fintype.card B : ℂ)) :
    Fintype.card A = Fintype.card B := by
  have h := Matrix.trace_mul_comm Wᴴ W
  rw [h₀,h₁] at h
  exact_mod_cast h

private theorem targetCCZPauliPrepareAt_card {R : Type} [Fintype R] {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Fintype.card (TargetCCZPauliRegister v split tracks R s.val) =
      Fintype.card (NativeMeasuredWord (nativeUseLayerGroupWidth v s.val) × TargetCCZPauliRegister v split tracks R (s.val+1)) := by
  let E : TargetCCZPauliRegister v split tracks R s.val ≃ NativeUseRegister v split tracks s.castSucc R :=
    Equiv.cast (congrArg (fun j : Fin 11 => NativeUseRegister v split tracks j R) (Fin.ext (min_eq_left s.isLt.le)))
  let F : TargetCCZPauliRegister v split tracks R (s.val+1) ≃ NativeUseRegister v split tracks s.succ R :=
    Equiv.cast (congrArg (fun j : Fin 11 => NativeUseRegister v split tracks j R) (Fin.ext (min_eq_left s.isLt)))
  have h := nativeUsePlacedPrepare_unitary (Ref := R) v split tracks s
  have hCard := matrix_card_eq_of_traces (nativeUsePlacedPrepare (Ref := R) v split tracks s)
    (by simpa only [Matrix.trace_one] using congrArg Matrix.trace h.1)
    (by simpa only [Matrix.trace_one] using congrArg Matrix.trace h.2)
  exact (Fintype.card_congr E).trans (hCard.trans (Fintype.card_congr ((Equiv.refl _).prodCongr F)).symm)

private theorem targetWindowMatrixMove_card_of_card {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] (width : a = b)
    (source : I' ≃ I) (result : J' ≃ J)
    (h : Fintype.card I = Fintype.card (NativeMeasuredWord b × J)) :
    Fintype.card I' = Fintype.card (NativeMeasuredWord a × J') :=
  (Fintype.card_congr source).trans (h.trans
    (Fintype.card_congr ((Equiv.cast (congrArg NativeMeasuredWord width)).prodCongr result)).symm)

/-- Every actual chronological preparation has the same physical
dimension before the read as its measured word times the next chart. -/
theorem targetChronologicalPrepare_card {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (k : ℕ) (hk : k < (targetReadRounds lam C).length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    Fintype.card (B k) = Fintype.card (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) := by
  intro B
  let r := targetChronologicalReadAt hk
  clear_value r
  cases r with
  | hadamard i wire hGate =>
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let e₁ : B (targetReadGateStart lam C i.val+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast (by
        change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) = _
        rw [← targetChronologicalHadamardSucc i wire hGate]
        exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt)
    let width : targetReadPadWidth v lam C (targetReadGateStart lam C i.val) = 1*(3*7^v+3*7^v) :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let Ref := TargetGateOutside v lam C R i
    let M := loadedHadamardPreparation v (Width lam C) wire Ref
    have hLoad := loadedHadamardPreparation_unitary (Ref := Ref) v (Width lam C) wire
    have hRead := preparePhysicalBellRead_unitary v 1 (Equiv.refl _) M (by
      constructor
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.1
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h
      · ext a c
        have h := congrArg (fun D => D a c) hLoad.2
        by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using h)
    have hCard := matrix_card_eq_of_traces (preparePhysicalBellRead v 1 (Equiv.refl _) M)
      (by simpa only [Matrix.trace_one] using congrArg Matrix.trace hRead.1)
      (by simpa only [Matrix.trace_one] using congrArg Matrix.trace hRead.2)
    exact targetWindowMatrixMove_card_of_card width (e₀.trans (targetGateHadamardInput R i wire hGate))
      (e₁.trans (targetGateHadamardOutput R i wire hGate).symm) hCard
  | ccz i a d e s hGate =>
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let Ref := TargetCCZGateOutside v lam C R i op
    let : Fintype Ref := targetCCZGateOutsideFintype v R i op
    let E := targetCCZGateWindowEquiv (v := v) R i a d e hGate op split tracks (fun _ => false)
    let c₀ := Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e hGate s.val s.isLt.le)
    have hNext : B (targetReadGateStart lam C i.val+s.val+1) = TargetCCZGateWindowBasis v R i op split tracks (s.val+1) := by
      change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+s.val+1) = _
      rw [Nat.add_assoc]
      exact targetChronologicalBasis_ccz R hOut split tracks i a d e hGate (s.val+1) s.isLt
    let c₁ := Equiv.cast hNext
    let width : targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) = nativeUseLayerGroupWidth v s.val :=
      congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e s hGate)
    exact targetWindowMatrixMove_card_of_card width (c₀.trans (E s.val)) (c₁.trans (E (s.val+1)))
      (targetCCZPauliPrepareAt_card (R := Ref) split tracks s)
  | terminal i =>
    let j := Start lam C+i.val
    let Ref := TargetTerminalGateReference v lam C hOut R
    let e₀ := targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks i.val
    let hNext : Start lam C+(i.val+1) = j+1 := (Nat.add_assoc ..).symm
    let e₁ := (Equiv.cast (congrArg B hNext.symm)).trans
      ((targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks (i.val+1)).trans
        (Equiv.cast (congrArg (TargetTerminalDeleteBasis v lam C Ref) hNext)))
    have hj : j < Start lam C+C.outW.length := by
      change Start lam C+i.val < Start lam C+C.outW.length
      rw [← targetTerminalWires_length lam C]
      exact Nat.add_lt_add_left i.isLt _
    let terminal := targetTerminalDeleteChart v lam C Ref (Equiv.refl _) j (Nat.le_add_right ..) hj
    exact (Fintype.card_congr e₀).trans ((Fintype.card_congr terminal).trans
      (Fintype.card_congr ((Equiv.refl _).prodCongr e₁)).symm)

/-- The full chronological physical schedule preserves the uniform
Pauli reference at every actual verifier read, without inspecting the
strict refinement or trap permutation. -/
theorem targetChronologicalPrepare_reference {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (Last lam C) → Fin 3 → Bool) (k : ℕ) (hk : k < (targetReadRounds lam C).length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let W := targetChronologicalPrepare (v := v) R hOut split tracks selected none
    nativePreparedPacketReference (W k) (nativePacketUniformReference (B (k+1))) = nativePacketUniformReference (B k) :=
  nativePreparedPacketReference_uniform _
    (targetChronologicalPrepare_isometry R hOut split tracks selected k hk)
    (targetChronologicalPrepare_card R hOut split tracks k hk)

/-- The original physical read schedule and arbitrary native replies
exhaust exactly the incoming uniform ciphertext reference mass. -/
theorem targetChronologicalHistory_reference {v lam n : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (Last lam C) → Fin 3 → Bool) (step : ℕ → RoundStep n)
    (read : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (targetReadPadWidth v lam C k))
    (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let W := targetChronologicalPrepare (v := v) R hOut split tracks selected none
    let Ω (k : ℕ) := nativePacketUniformReference (B k)
    (∑ history : NativePacketPauliHistory m step count, refMass (Ω count)
      (nativePreparedPacketDirectHistoryOperator m step read next initial (fun k _ => W k) G count history)) =
        refMass (Ω 0) G := by
  intro B m count W Ω
  apply nativePreparedPacketDirectHistory_reference_on m step read next initial (fun k _ => W k) G Ω count
  intro k hk tr
  exact (targetChronologicalPrepare_reference R hOut split tracks selected k hk).symm

end QSampVerif
