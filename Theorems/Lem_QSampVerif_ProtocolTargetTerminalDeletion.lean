import Theorems.Lem_QSampVerif_ProtocolTargetTerminalPauliRows
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalChart

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection NativeFixedTranscript RealCompilerLayout TriorthogonalCCZ
open scoped Matrix Classical

noncomputable section

private abbrev Start (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length

private abbrev Remaining (lam : ℕ) (C : TargetCircuit) (j : ℕ) :=
  {i : Fin C.outW.length // j ≤ Start lam C+i.val}

/-- A terminal boundary keeps the unread output packets and exactly the
same external reference. No measured output packet stays in this chart. -/
abbrev TargetTerminalDeleteBasis (v lam : ℕ) (C : TargetCircuit) (R : Type*) (j : ℕ) :=
  (Remaining lam C j → Report v) × R

private def targetTerminalDeleteOrdinal (lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) : Fin C.outW.length :=
  ⟨j-Start lam C,by omega⟩

private theorem targetTerminalDeleteOrdinal_clock (lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    Start lam C+(targetTerminalDeleteOrdinal lam C j hj hj').val = j := by
  change Start lam C+(j-Start lam C) = j
  omega

private def targetTerminalDeleteSplit {v lam : ℕ} {C : TargetCircuit} {R : Type*} (j : ℕ)
    (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    TargetTerminalDeleteBasis v lam C R j ≃ Report v × TargetTerminalDeleteBasis v lam C R (j+1) := by
  let i := targetTerminalDeleteOrdinal lam C j hj hj'
  have hClock : Start lam C+i.val = j := targetTerminalDeleteOrdinal_clock lam C j hj hj'
  let head : Remaining lam C j := ⟨i,hClock.ge⟩
  let tail (r : Remaining lam C (j+1)) : Remaining lam C j := ⟨r.val,(Nat.le_succ j).trans r.property⟩
  refine {
    toFun := fun x => (x.1 head,(x.1 ∘ tail,x.2))
    invFun := fun x =>
      (fun q => if he : q.val = i then x.1 else x.2.1 ⟨q.val,by
        have hq := q.property
        have hn : q.val.val ≠ i.val := fun he' => he (Fin.ext he')
        omega⟩,x.2.2)
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Prod.ext
    · funext q
      change (if he : q.val = i then x.1 head else x.1 (tail ⟨q.val,_⟩)) = x.1 q
      split
      · next he => exact congrArg x.1 (Subtype.ext he.symm)
      · rfl
    · rfl
  · intro x
    apply Prod.ext
    · change (if he : head.val = i then x.1 else _) = x.1
      exact dif_pos (show head.val = i from rfl)
    · apply Prod.ext
      · funext q
        have hn : q.val ≠ i := by
          intro he
          have hq := q.property
          rw [he,hClock] at hq
          omega
        change (if he : q.val = i then x.1 else x.2.1 ⟨q.val,_⟩) = x.2.1 q
        rw [dif_neg hn]
      · rfl

/-- Delete exactly the output packet at the original native read
clock. The first component is its permuted physical word and the second
component retains every other packet and reference coordinate. -/
def targetTerminalDeleteChart (v lam : ℕ) (C : TargetCircuit) (R : Type*) (π : Equiv.Perm (Positions v))
    (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    TargetTerminalDeleteBasis v lam C R j ≃
      NativeMeasuredWord (targetReadPadWidth v lam C j) × TargetTerminalDeleteBasis v lam C R (j+1) :=
  let i := targetTerminalDeleteOrdinal lam C j hj hj'
  let clock := targetTerminalDeleteOrdinal_clock lam C j hj hj'
  let report := (Equiv.arrowCongr π (Equiv.refl (ZMod 2))).trans (targetTerminalReadPacketEquiv v lam C i).symm
  let word := report.trans (Equiv.cast (congrArg (fun j => NativeMeasuredWord (targetReadPadWidth v lam C j)) clock))
  (targetTerminalDeleteSplit j hj hj').trans (word.prodCongr (Equiv.refl _))

private def targetTerminalDeleteTuple {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (report : RegisterBasis v C.outW.length) (reference : R) (j : ℕ) : TargetTerminalDeleteBasis v lam C R j :=
  (report ∘ Subtype.val,reference)

private theorem targetTerminalDeleteChart_tuple {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (report : RegisterBasis v C.outW.length) (reference : R)
    (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    let i := targetTerminalDeleteOrdinal lam C j hj hj'
    let clock := targetTerminalDeleteOrdinal_clock lam C j hj hj'
    let word := (Equiv.cast (congrArg (fun j => NativeMeasuredWord (targetReadPadWidth v lam C j)) clock))
      ((targetTerminalReadPacketEquiv v lam C i).symm (report i ∘ π.symm))
    targetTerminalDeleteChart v lam C R π j hj hj' (targetTerminalDeleteTuple report reference j) =
      (word,targetTerminalDeleteTuple report reference (j+1)) := rfl

private theorem targetTerminalDelete_done_empty (lam : ℕ) (C : TargetCircuit)
    (i : Remaining lam C (physicalReadPathEnd (Start lam C) C.outW.length)) : False := by
  have h : Start lam C + C.outW.length ≤ Start lam C+i.val.val :=
    (physicalReadPathEnd_eq_add (Start lam C) C.outW.length).symm.trans_le i.property
  exact (Nat.not_le_of_gt i.val.isLt) (Nat.le_of_add_le_add_left h)

/-- Once all terminal packets have been measured, the surviving basis
is exactly the reference which was outside those packets at the start. -/
def targetTerminalDeleteResidual (v lam : ℕ) (C : TargetCircuit) (R : Type*) :
    TargetTerminalDeleteBasis v lam C R (physicalReadPathEnd (Start lam C) C.outW.length) ≃ R where
  toFun := Prod.snd
  invFun r := (fun i => (targetTerminalDelete_done_empty lam C i).elim,r)
  left_inv _x := Prod.ext (funext fun i => (targetTerminalDelete_done_empty lam C i).elim) rfl
  right_inv _ := rfl

/-- The terminal input is unpermuted on the output packets. The read
chart supplies the trap permutation when each packet is consumed. -/
def targetTerminalDeleteInput {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (source : Qubits C.outW.length → R → ℂ) (x : TargetTerminalDeleteBasis v lam C R (Start lam C)) : ℂ :=
  encodeRegister v C.outW.length (Equiv.refl _) (fun _ => ⟨0,0⟩) source
    (fun i => x.1 ⟨i,Nat.le_add_right ..⟩) x.2

private theorem targetTerminalDeleteCast_word {v lam : ℕ} {C : TargetCircuit}
    (w : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (Start lam C+i.val)))
    {i j : Fin C.outW.length} (h : i = j) (e : Start lam C+i.val = Start lam C+j.val) :
    (Equiv.cast (congrArg (fun k => NativeMeasuredWord (targetReadPadWidth v lam C k)) e)) (w i) = w j := by
  subst j
  rfl

/-- Instantiation of the terminal input chart by deleting the actual
output packets in their declared order. The basis seen by the joint
terminal diagonal uses the original physical permutation and leaves
exactly the reference outside the complete output packet set. -/
theorem targetTerminalDeleteInput_chart {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Positions v)) (source : Qubits C.outW.length → R → ℂ) :
    let k := Start lam C
    let h := C.outW.length
    let m := targetReadPadWidth v lam C
    let chart := targetTerminalDeleteChart v lam C R π
    ∀ (w : ∀ i : Fin h, NativeMeasuredWord (m (k+i.val)))
      (r : TargetTerminalDeleteBasis v lam C R (physicalReadPathEnd k h)),
      targetTerminalDeleteInput v lam C source
        ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (NativeMeasuredWord ∘ m) k h w,r)) =
      nativeTerminalPauliInput π (fun b (t : TargetTerminalDeleteBasis v lam C R (physicalReadPathEnd k h)) => source b t.2)
        (targetTerminalReadWord v lam C w,r) := by
  intro k h m chart w r
  let report (i : Fin h) := targetTerminalReadPacketEquiv v lam C i (w i) ∘ π
  let x (j : ℕ) := targetTerminalDeleteTuple (lam := lam) report r.2 j
  let word (j : ℕ) : NativeMeasuredWord (m j) :=
    if hj : k ≤ j then
      if hj' : j < k+h then
        let i := targetTerminalDeleteOrdinal lam C j hj hj'
        (Equiv.cast (congrArg (fun j => NativeMeasuredWord (m j))
          (targetTerminalDeleteOrdinal_clock lam C j hj hj'))) (w i)
      else 0
    else 0
  have hStep j (hj : k ≤ j) (hj' : j < k+h) :
      chart j hj hj' (x j) = (word j,x (j+1)) := by
    let i := targetTerminalDeleteOrdinal lam C j hj hj'
    have hReport : report i ∘ π.symm = targetTerminalReadPacketEquiv v lam C i (w i) := by
      funext a
      simp only [report,Function.comp_apply,Equiv.apply_symm_apply]
    have hSame := targetTerminalDeleteChart_tuple π report r.2 j hj hj'
    dsimp only at hSame
    rw [hReport,Equiv.symm_apply_apply] at hSame
    simpa only [x,word,dif_pos hj,dif_pos hj'] using hSame
  have hAt (i : Fin h) : word (k+i.val) = w i := by
    have hj : k ≤ k+i.val := Nat.le_add_right ..
    have hj' : k+i.val < k+h := Nat.add_lt_add_left i.isLt _
    let j := targetTerminalDeleteOrdinal lam C (k+i.val) hj hj'
    have hOrdinal : j = i := Fin.ext (Nat.add_sub_cancel_left ..)
    simpa only [word,dif_pos hj,dif_pos hj'] using
      (targetTerminalDeleteCast_word w hOrdinal (targetTerminalDeleteOrdinal_clock lam C (k+i.val) hj hj'))
  have hLast : x (physicalReadPathEnd k h) = r :=
    Prod.ext (funext fun i => (targetTerminalDelete_done_empty lam C i).elim) rfl
  have hTrajectory := terminalReadBasis_of_trajectory word x k h chart hStep
  rw [hLast,show (fun i : Fin h => word (k+i.val)) = w from funext hAt] at hTrajectory
  have hRestore :
      (terminalReadBasis k h chart).symm (terminalReadWordsEquiv (NativeMeasuredWord ∘ m) k h w,r) = x k :=
    (terminalReadBasis k h chart).symm_apply_eq.mpr hTrajectory.symm
  rw [hRestore,targetTerminalDeleteInput]
  simp only [x,targetTerminalDeleteTuple,nativeTerminalPauliInput,targetTerminalReadWord_packet,Function.comp_apply]
  unfold encodeRegister
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [report,cipherBasis,encrypt,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,one_mul,add_zero]
  rfl

/-- The literal terminal read matrix is the basis change from the still
live chart to its measured output word and the smaller live chart. -/
def targetTerminalDeleteMatrix (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C j) × TargetTerminalDeleteBasis v lam C R (j+1))
      (TargetTerminalDeleteBasis v lam C R j) ℂ :=
  (1 : Matrix (TargetTerminalDeleteBasis v lam C R j) (TargetTerminalDeleteBasis v lam C R j) ℂ).submatrix
    (targetTerminalDeleteChart v lam C R π j hj hj').symm id

theorem targetTerminalDeleteMatrix_apply (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length)
    (u : TargetTerminalDeleteBasis v lam C R j → ℂ) :
    targetTerminalDeleteMatrix v lam C R π j hj hj' *ᵥ u =
      u ∘ (targetTerminalDeleteChart v lam C R π j hj hj').symm := by
  unfold targetTerminalDeleteMatrix
  rw [show id = (Equiv.refl (TargetTerminalDeleteBasis v lam C R j) : _ → _) from rfl,
    Matrix.submatrix_mulVec_equiv]
  simp only [Equiv.refl_symm,Matrix.one_mulVec]
  rfl

private def targetTerminalDeleteStartBasis (v lam : ℕ) (C : TargetCircuit) (R : Type*) :
    RegisterBasis v C.outW.length × R ≃ TargetTerminalDeleteBasis v lam C R (Start lam C) where
  toFun p := targetTerminalDeleteTuple p.1 p.2 _
  invFun x := (fun i => x.1 ⟨i,Nat.le_add_right ..⟩,x.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The initial delete-chart basis is the literal original output packet
placement, read in unpermuted coordinates, and its untouched physical
complement. This works with the output placement from the actual
selector-dependent live register. -/
def targetTerminalDeletePhysicalBasis {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v)) :
    Qubits ambient ≃ TargetTerminalDeleteBasis v lam C (AmbientPacketReference place) (Start lam C) :=
  (ambientPacketBasis place).trans
    (((Equiv.piCongrRight (fun _ : Fin C.outW.length => Equiv.arrowCongr π.symm (Equiv.refl (ZMod 2)))).prodCongr
      (Equiv.refl _)).trans (targetTerminalDeleteStartBasis v lam C (AmbientPacketReference place)))

/-- The actual compact-register input in the original output placement is
the same clear terminal input, transported through the physical basis.
All outside coordinates retain their original amplitudes. -/
theorem targetTerminalDeleteInput_physical {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v))
    (source : Qubits C.outW.length → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    targetTerminalDeleteInput v lam C source (targetTerminalDeletePhysicalBasis (lam := lam) (C := C) place π x) =
      ambientPacketState place (encodeRegister v C.outW.length π (fun _ => ⟨0,0⟩) source) x := by
  let a := ambientPacketBasis place x
  change encodeRegister v C.outW.length (Equiv.refl _) (fun _ => ⟨0,0⟩) source (fun i => a.1 i ∘ π) a.2 =
    encodeRegister v C.outW.length π (fun _ => ⟨0,0⟩) source a.1 a.2
  unfold encodeRegister
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [cipherBasis,encrypt,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,one_mul,add_zero]
  rfl

/-- The computational-basis coordinates of the original ambient state
still present at the terminal clock, with π removed on the live packets. -/
def targetTerminalDeletePhysicalState {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v))
    (x : Qubits ambient) (j : ℕ) : TargetTerminalDeleteBasis v lam C (AmbientPacketReference place) j :=
  let a := ambientPacketBasis place x
  targetTerminalDeleteTuple (fun i => a.1 i ∘ π) a.2 j

theorem targetTerminalDeletePhysicalState_start {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v)) (x : Qubits ambient) :
    targetTerminalDeletePhysicalState (lam := lam) place π x (Start lam C) =
      targetTerminalDeletePhysicalBasis (lam := lam) place π x := rfl

/-- At the literal terminal clock the deleted row is precisely the
previously selected output packet in the original ambient wire map. -/
theorem targetTerminalDeleteChart_physical {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v))
    (x : Qubits ambient) (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    let i := targetTerminalDeleteOrdinal lam C j hj hj'
    let clock := targetTerminalDeleteOrdinal_clock lam C j hj hj'
    let packet (a : Positions v) := packetBit (x (place (i,finProdFinEquiv a)))
    let emitted := (Equiv.cast (congrArg (fun j => NativeMeasuredWord (targetReadPadWidth v lam C j)) clock))
      ((targetTerminalReadPacketEquiv v lam C i).symm packet)
    targetTerminalDeleteChart v lam C (AmbientPacketReference place) π j hj hj'
        (targetTerminalDeletePhysicalState (lam := lam) place π x j) =
      (emitted,targetTerminalDeletePhysicalState (lam := lam) place π x (j+1)) := by
  intro i clock packet emitted
  let a := ambientPacketBasis place x
  let report (i : Fin C.outW.length) := a.1 i ∘ π
  have hRead : report i ∘ π.symm = packet := by
    funext p
    simp only [report,Function.comp_apply,Equiv.apply_symm_apply]
    exact ambientPacketBasis_used place x i p
  have h := targetTerminalDeleteChart_tuple π report a.2 j hj hj'
  dsimp only at h
  rw [hRead] at h
  exact h

end

end QSampVerif
