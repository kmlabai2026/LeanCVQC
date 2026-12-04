import Theorems.Lem_QSampVerif_ProtocolTargetTerminalPauliRows
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalChart
import Theorems.Lem_QSampVerif_ProtocolTargetPacketPadProducts

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection NativeFixedTranscript RealCompilerLayout TriorthogonalCCZ
open scoped Matrix Kronecker Classical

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

private def targetTerminalDeleteClockEquiv (v lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    Report v ≃ NativeMeasuredWord (targetReadPadWidth v lam C j) :=
  let i := targetTerminalDeleteOrdinal lam C j hj hj'
  let e := targetTerminalDeleteOrdinal_clock lam C j hj hj'
  (targetTerminalReadPacketEquiv v lam C i).symm.trans
    (Equiv.cast (congrArg (fun k => NativeMeasuredWord (targetReadPadWidth v lam C k)) e))

private theorem targetTerminalDeleteClockEquiv_add (v lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) (x y : Report v) :
    targetTerminalDeleteClockEquiv v lam C j hj hj' (x+y) =
      targetTerminalDeleteClockEquiv v lam C j hj hj' x + targetTerminalDeleteClockEquiv v lam C j hj hj' y := by
  let i := targetTerminalDeleteOrdinal lam C j hj hj'
  let e := targetTerminalReadPacketEquiv v lam C i
  have hAdd : e.symm (x+y) = e.symm x + e.symm y := rfl
  have step {a b : ℕ} (h : a = b) (u w : NativeMeasuredWord a) :
      (Equiv.cast (congrArg NativeMeasuredWord h)) (u+w) =
        (Equiv.cast (congrArg NativeMeasuredWord h)) u + (Equiv.cast (congrArg NativeMeasuredWord h)) w := by
    cases h
    rfl
  unfold targetTerminalDeleteClockEquiv
  simp only [Equiv.trans_apply]
  rw [show (targetTerminalReadPacketEquiv v lam C i).symm (x+y) = e.symm x + e.symm y from hAdd]
  exact step (congrArg (targetReadPadWidth v lam C) (targetTerminalDeleteOrdinal_clock lam C j hj hj')) _ _

private theorem targetTerminalDeleteClockEquiv_dot (v lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) (x y : Report v) :
    targetTerminalDeleteClockEquiv v lam C j hj hj' x ⬝ᵥ targetTerminalDeleteClockEquiv v lam C j hj hj' y = x ⬝ᵥ y := by
  have step {a b : ℕ} (h : a = b) (u w : NativeMeasuredWord a) :
      (Equiv.cast (congrArg NativeMeasuredWord h)) u ⬝ᵥ (Equiv.cast (congrArg NativeMeasuredWord h)) w = u ⬝ᵥ w := by
    cases h
    rfl
  unfold targetTerminalDeleteClockEquiv
  simp only [Equiv.trans_apply]
  rw [step (congrArg (targetReadPadWidth v lam C) (targetTerminalDeleteOrdinal_clock lam C j hj hj'))]
  exact targetTerminalReadPacketEquiv_symm_dot v lam C _ x y

/-- Read the original X/Z mask of the packet consumed at this precise
literal terminal clock, in that row's native measured-word basis. -/
def targetTerminalDeleteMask (v lam : ℕ) (C : TargetCircuit) (keys : Fin C.outW.length → Pad (Positions v))
    (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    NativeMeasuredWord (targetReadPadWidth v lam C j) × NativeMeasuredWord (targetReadPadWidth v lam C j) :=
  let pack := targetTerminalDeleteClockEquiv v lam C j hj hj'
  let p := keys (targetTerminalDeleteOrdinal lam C j hj hj')
  (pack p.x,pack p.z)

private theorem targetTerminalDeleteMask_entry {v lam : ℕ} {C : TargetCircuit}
    (keys : Fin C.outW.length → Pad (Positions v)) (π : Equiv.Perm (Positions v))
    (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) (x y : Report v) :
    let pack := targetTerminalDeleteClockEquiv v lam C j hj hj'
    let p := keys (targetTerminalDeleteOrdinal lam C j hj hj')
    wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') (pack x) (pack (y ∘ π.symm)) =
      if y = rawZIndex π p x then PauliBinary.sign (p.z ⬝ᵥ (x+p.x)) else 0 := by
  intro pack p
  have hAdd : pack (x+p.x) = pack x + pack p.x := targetTerminalDeleteClockEquiv_add v lam C j hj hj' x p.x
  have hEq : pack (y ∘ π.symm) = pack (x+p.x) ↔ y = rawZIndex π p x := by
    rw [pack.injective.eq_iff]
    constructor
    · intro h
      funext a
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, rawZIndex] using congrFun h (π a)
    · intro h
      funext a
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, rawZIndex] using congrFun h (π.symm a)
  rw [wordPadMatrix_entry]
  change (if pack (y ∘ π.symm) = pack x + pack p.x then
    PauliBinary.sign (pack p.z ⬝ᵥ pack (y ∘ π.symm)) else 0) = _
  rw [← hAdd]
  by_cases hy : pack (y ∘ π.symm) = pack (x+p.x)
  · rw [if_pos hy, if_pos (hEq.mp hy), hy, targetTerminalDeleteClockEquiv_dot]
  · rw [if_neg hy, if_neg (fun h => hy (hEq.mpr h))]

/-- The whole surviving pad at a terminal cut. The same quantum reference
is carried until and after the final physical read. -/
def targetTerminalDeletePad {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v))
    (T : Matrix R R ℂ) (j : ℕ) :
    Matrix (TargetTerminalDeleteBasis v lam C R j) (TargetTerminalDeleteBasis v lam C R j) ℂ :=
  packetBankPadMatrix π (fun i : Remaining lam C j => keys i.val) ⊗ₖ T

private def targetTerminalDeleteIndexSplit (lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    Unit ⊕ Remaining lam C (j+1) ≃ Remaining lam C j := by
  let i := targetTerminalDeleteOrdinal lam C j hj hj'
  have hc := targetTerminalDeleteOrdinal_clock lam C j hj hj'
  let head : Remaining lam C j := ⟨i,hc.ge⟩
  let tail (u : Remaining lam C (j+1)) : Remaining lam C j := ⟨u.val,by omega⟩
  refine Equiv.ofBijective (Sum.elim (fun _ => head) tail) ⟨?_,?_⟩
  · rintro (a | a) (b | b) h
    · cases a; cases b; rfl
    · have hb : b.val = i := (congrArg Subtype.val h).symm
      have hb' := b.property
      rw [hb,hc] at hb'
      omega
    · have ha : a.val = i := congrArg Subtype.val h
      have ha' := a.property
      rw [ha,hc] at ha'
      omega
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : Remaining lam C j => t.val) h))
  · intro a
    by_cases ha : a.val = i
    · exact ⟨.inl (), Subtype.ext ha.symm⟩
    · have hb : a.val.val ≠ i.val := fun h => ha (Fin.ext h)
      exact ⟨.inr ⟨a.val,by omega⟩,rfl⟩

private theorem targetTerminalDeletePad_cut {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v))
    (T : Matrix R R ℂ) (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length)
    (x y : TargetTerminalDeleteBasis v lam C R j) :
    let W := targetTerminalDeleteChart v lam C R (Equiv.refl _) j hj hj'
    let U := targetTerminalDeleteChart v lam C R π j hj hj'
    targetTerminalDeletePad π keys T j x y =
      (wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') ⊗ₖ
        targetTerminalDeletePad π keys T (j+1)) (W x) (U y) := by
  intro W U
  let e := targetTerminalDeleteIndexSplit lam C j hj hj'
  let g (a : Remaining lam C j) := if y.1 a = rawZIndex π (keys a.val) (x.1 a) then
    PauliBinary.sign ((keys a.val).z ⬝ᵥ (x.1 a+(keys a.val).x)) else 0
  have hProd : (∏ a, g a) = g (e (.inl ())) * ∏ a : Remaining lam C (j+1), g (e (.inr a)) := by
    rw [← Equiv.prod_comp e g, Fintype.prod_sum_type, Fintype.prod_unique]
  have hw : (W x).1 = targetTerminalDeleteClockEquiv v lam C j hj hj' (x.1 (e (.inl ()))) := rfl
  have hu : (U y).1 = targetTerminalDeleteClockEquiv v lam C j hj hj' (y.1 (e (.inl ())) ∘ π.symm) := rfl
  simp only [targetTerminalDeletePad, Matrix.kroneckerMap_apply, packetBankPadMatrix_entry_prod, hw, hu]
  change (∏ a, g a) * T x.2 y.2 = _
  rw [hProd, targetTerminalDeleteMask_entry]
  exact mul_assoc _ _ _

private theorem terminalDeleteMatrix_mul_left {A B : Type*} [Fintype A] [DecidableEq A]
    (e : B ≃ A) (P : Matrix A A ℂ) :
    ((1 : Matrix A A ℂ).submatrix e id) * P = P.submatrix e id := by
  change ((1 : Matrix A A ℂ).submatrix e (Equiv.refl A)) * P.submatrix (Equiv.refl A) id = _
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]

private theorem terminalDeleteMatrix_mul_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (e : B ≃ A) (P : Matrix B B ℂ) :
    P * ((1 : Matrix A A ℂ).submatrix e id) = P.submatrix id e.symm := by
  rw [show P = (P.submatrix id e.symm).submatrix id e from by
    ext x y
    exact congrArg (P x) (e.symm_apply_apply y).symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
  ext x y
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]

/-- The physical terminal read transports exactly the measured packet's
original word pad, leaving every other output and the full unmeasured
reference in the next chart. -/
theorem targetTerminalDeletePad_transport {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v))
    (T : Matrix R R ℂ) (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    let W := targetTerminalDeleteMatrix v lam C R (Equiv.refl _) j hj hj'
    let U := targetTerminalDeleteMatrix v lam C R π j hj hj'
    W * targetTerminalDeletePad π keys T j =
      (wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') ⊗ₖ
        targetTerminalDeletePad π keys T (j+1)) * U := by
  intro W U
  let w := targetTerminalDeleteChart v lam C R (Equiv.refl _) j hj hj'
  let u := targetTerminalDeleteChart v lam C R π j hj hj'
  let P := targetTerminalDeletePad (lam := lam) π keys T j
  let D := wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') ⊗ₖ
    targetTerminalDeletePad (lam := lam) π keys T (j+1)
  have hw : W * P = P.submatrix w.symm id := terminalDeleteMatrix_mul_left w.symm P
  have hu : D * U = D.submatrix id u := terminalDeleteMatrix_mul_right u.symm D
  change W * P = D * U
  rw [hw,hu]
  ext x y
  have h := targetTerminalDeletePad_cut π keys T j hj hj'
    ((targetTerminalDeleteChart v lam C R (Equiv.refl _) j hj hj').symm x) y
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq] using h

theorem targetTerminalDeleteMask_at {v lam : ℕ} {C : TargetCircuit}
    (keys : Fin C.outW.length → Pad (Positions v)) (i : Fin C.outW.length)
    (hj : Start lam C ≤ Start lam C+i.val) (hj' : Start lam C+i.val < Start lam C+C.outW.length) :
    let e : 3*7^v = targetReadPadWidth v lam C (Start lam C+i.val) :=
      congrArg (targetRoundPadWidth v)
        (targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)).symm
    targetTerminalDeleteMask v lam C keys (Start lam C+i.val) hj hj' =
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) e))
        (useReportWord v (keys i).x,useReportWord v (keys i).z) := by
  intro e
  let j := Start lam C+i.val
  let a := targetTerminalDeleteOrdinal lam C j hj hj'
  have hOrd : a = i := by
    apply Fin.ext
    change Start lam C+i.val-Start lam C = i.val
    omega
  have hPack (x : Report v) : targetTerminalDeleteClockEquiv v lam C j hj hj' x =
      (Equiv.cast (congrArg NativeMeasuredWord e)) (useReportWord v x) := by
    exact (targetTerminalDeleteCast_word (fun s => (targetTerminalReadPacketEquiv v lam C s).symm x)
      hOrd (targetTerminalDeleteOrdinal_clock lam C j hj hj')).trans
        (targetTerminalReadPacketEquiv_symm_table v lam C i x)
  have hCast {a b : ℕ} (h : a = b) (x z : NativeMeasuredWord a) :
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) h)) (x,z) =
        ((Equiv.cast (congrArg NativeMeasuredWord h)) x,(Equiv.cast (congrArg NativeMeasuredWord h)) z) := by
    cases h
    rfl
  change (targetTerminalDeleteClockEquiv v lam C j hj hj' (keys a).x,
      targetTerminalDeleteClockEquiv v lam C j hj hj' (keys a).z) = _
  rw [hOrd, hCast e]
  exact Prod.ext (hPack _) (hPack _)

/-- The same terminal read operation at every valid suffix clock. Outside
the suffix its value will not be used. -/
def targetTerminalDeleteMatrixAt (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C j) × TargetTerminalDeleteBasis v lam C R (j+1))
      (TargetTerminalDeleteBasis v lam C R j) ℂ :=
  if hj : Start lam C ≤ j then
    if hj' : j < Start lam C+C.outW.length then targetTerminalDeleteMatrix v lam C R π j hj hj' else 0
  else 0

theorem targetTerminalDeleteMatrixAt_isometry (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    (targetTerminalDeleteMatrixAt v lam C R π j)ᴴ * targetTerminalDeleteMatrixAt v lam C R π j = 1 := by
  simp only [targetTerminalDeleteMatrixAt, dif_pos hj, dif_pos hj', targetTerminalDeleteMatrix,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_id_id]

theorem targetTerminalDeletePad_residual {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v)) (T : Matrix R R ℂ) :
    let j := physicalReadPathEnd (Start lam C) C.outW.length
    let e := targetTerminalDeleteResidual v lam C R
    (targetTerminalDeletePad π keys T j).submatrix e.symm e.symm = T := by
  intro j e
  let : IsEmpty (Remaining lam C j) := ⟨targetTerminalDelete_done_empty lam C⟩
  ext x y
  simp [targetTerminalDeletePad, Matrix.kroneckerMap_apply, packetBankPadMatrix_entry_prod, e,
    targetTerminalDeleteResidual]

private abbrev TerminalWordPad (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

private theorem terminalTransportOfTable {B : ℕ → Type*} [∀ j, Fintype (B j)] (m : ℕ → ℕ)
    (W U : ∀ j, Matrix (NativeMeasuredWord (m j) × B (j+1)) (B j) ℂ)
    (P : ∀ j, Matrix (B j) (B j) ℂ) (k h : ℕ)
    (q : ∀ i : Fin h, TerminalWordPad m (k+i.val))
    (hRead : ∀ i : Fin h, W (k+i.val) * P (k+i.val) =
      (wordPadMatrix (q i) ⊗ₖ P (k+i.val+1)) * U (k+i.val)) :
    loadedPadTransportAlong m B W U P P k h (futureUseMasksEquiv m k h q) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by simp only [Fin.val_succ]; omega
    let tail (i : Fin h) : TerminalWordPad m ((k+1)+i.val) := cast (congrArg (TerminalWordPad m) (e i)) (q i.succ)
    let zero : Fin (h+1) := ⟨0,Nat.zero_lt_succ _⟩
    let head : TerminalWordPad m k := q zero
    change (∃ phase : ZMod 2, W k * P k = PauliBinary.sign phase •
      ((wordPadMatrix head ⊗ₖ P (k+1)) * U k)) ∧
        loadedPadTransportAlong m B W U P P (k+1) h (futureUseMasksEquiv m (k+1) h tail)
    refine ⟨⟨0,?_⟩,ih (k+1) tail ?_⟩
    · rw [PauliBinary.sign_zero, one_smul]
      exact hRead zero
    · intro i
      have hLift {a b : ℕ} (eq : a = b) (p : TerminalWordPad m a)
          (hp : W a * P a = (wordPadMatrix p ⊗ₖ P (a+1)) * U a) :
          W b * P b = (wordPadMatrix (cast (congrArg (TerminalWordPad m) eq) p) ⊗ₖ P (b+1)) * U b := by
        cases eq
        exact hp
      exact hLift (e i) (q i.succ) (hRead i.succ)

/-- The original complete terminal key tape transports through every
literal physical output read. The ciphertext cut uses the original wire
basis, while the clear cut places the trap permutation on the read row. -/
theorem targetTerminalDelete_originalPadTransport {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    [Fintype R] [DecidableEq R] (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) (T : Matrix R R ℂ) :
    let k := Start lam C
    let m := targetReadPadWidth v lam C
    let B := TargetTerminalDeleteBasis v lam C R
    let W := targetTerminalDeleteMatrixAt v lam C R (Equiv.refl _)
    let U := targetTerminalDeleteMatrixAt v lam C R π
    let P := targetTerminalDeletePad (lam := lam) π (padComponents _ ∘ keys ∘ targetOutputSelection lam C h) T
    loadedPadTransportAlong m B W U P P k C.outW.length (targetTerminalPadReadEquiv v lam C h keys).1 := by
  intro k m B W U P
  rw [targetTerminalPadReadEquiv_table]
  apply terminalTransportOfTable
  intro i
  let j := k+i.val
  have hj : k ≤ j := Nat.le_add_right ..
  have hj' : j < k+C.outW.length := Nat.add_lt_add_left i.isLt _
  have hAt := targetTerminalDeletePad_transport (lam := lam) π
    (padComponents _ ∘ keys ∘ targetOutputSelection lam C h) T j hj hj'
  rw [targetTerminalDeleteMask_at _ i hj hj'] at hAt
  have hw : W (k+i.val) = targetTerminalDeleteMatrix v lam C R (Equiv.refl _) j hj hj' := by
    simp only [W, targetTerminalDeleteMatrixAt, dif_pos (show Start lam C ≤ k+i.val from hj),
      dif_pos (show k+i.val < Start lam C+C.outW.length from hj')]
    rfl
  have hu : U (k+i.val) = targetTerminalDeleteMatrix v lam C R π j hj hj' := by
    simp only [U, targetTerminalDeleteMatrixAt, dif_pos (show Start lam C ≤ k+i.val from hj),
      dif_pos (show k+i.val < Start lam C+C.outW.length from hj')]
    rfl
  rw [hw, hu]
  exact hAt

end

end QSampVerif
