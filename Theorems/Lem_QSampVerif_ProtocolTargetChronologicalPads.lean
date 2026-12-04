import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalMatrices
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadState
import Theorems.Lem_QSampVerif_ProtocolTargetCCZBoundaryTape
import Theorems.Lem_QSampVerif_ProtocolTargetCCZContinuedPads
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalBornTape

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev TerminalStart (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)

/-- Read the actual member selected by the strict control bit and the
original private order at every CCZ gate. -/
def targetRefinedCCZMember {lam : ℕ} {C : TargetCircuit} (b : TargetPadRefinement lam C)
    (i : Fin (Last lam C)) : Fin 3 → Bool :=
  orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)

noncomputable def targetCCZChronologicalPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {b : TargetPadRefinement lam C} (hOut : C.outW.Nodup) (T : Matrix R R ℂ)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e)
    (state : TargetGatePadState π split tracks b i) (j : ℕ) (hj : j ≤ 10) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+j))
      (targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+j)) ℂ :=
  let op := ![a,d,e]
  let operand := targetCCZOperandEmbedding lam C i op h
  let selected := targetRefinedCCZMember b i
  let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
    (targetCompiledGatePadCut_ccz π split tracks b i op h)) (state.openFuture i).1
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ state.live) fresh
  let p := targetCCZOriginalUsePads tracks selected key
  let rest := targetGateFuturePad π split tracks b (i.val+1) _ (state.openFuture i).2 ⊗ₖ
    targetGatePastPad π T i state.past
  let inactive := (packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 =>
      key (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2))))).submatrix
    (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
  let outside := packetBankPadMatrix π (fun r : OutsideSelection operand => padComponents _ (state.live r.val))
  let chart := (Equiv.cast (targetChronologicalBasis_ccz (v := v) R hOut split tracks i a d e h j hj)).trans
    (targetCCZGateWindowEquiv (v := v) R i a d e h operand split tracks selected j)
  (targetCCZPauliPadAt split tracks π (b.ccz i) p (inactive ⊗ₖ (outside ⊗ₖ rest)) j).submatrix chart chart

noncomputable def targetTerminalChronologicalEquivAt {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : ℕ) (hj : TerminalStart lam C ≤ j) :
    targetChronologicalBasis v lam C R hOut split tracks j ≃
      TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R) j :=
  let e := Nat.add_sub_of_le hj
  (Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) e.symm)).trans
    ((targetChronologicalTerminalEquiv (v := v) (lam := lam) R hOut split tracks (j-TerminalStart lam C)).trans
      (Equiv.cast (congrArg (TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R)) e)))

/-- The surviving physical pad on the chronological terminal chart
keeps each work key and every previously retired key. -/
noncomputable def targetTerminalChronologicalPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {b : TargetPadRefinement lam C} (hOut : C.outW.Nodup) (T : Matrix R R ℂ)
    (state : TargetGatePadState π split tracks b (Last lam C)) (j : ℕ) (hj : TerminalStart lam C ≤ j) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks j)
      (targetChronologicalBasis v lam C R hOut split tracks j) ℂ :=
  let keys := padComponents (Positions v) ∘ state.live
  let outside := packetBankPadMatrix π (targetTerminalWorkKeys lam C hOut keys) ⊗ₖ
    targetGatePastPad π T (Last lam C) state.past
  let chart := targetTerminalChronologicalEquivAt R hOut split tracks j hj
  (targetTerminalDeletePad (lam := lam) π (keys ∘ targetOutputSelection lam C hOut) outside j).submatrix chart chart

private def targetGateBoundaryClock (lam : ℕ) (C : TargetCircuit) (k : ℕ) : Prop :=
  ∃ i, i ≤ Last lam C ∧ targetReadGateStart lam C i = k

private theorem targetGateBoundaryClock_cczInterior {lam : ℕ} {C : TargetCircuit}
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e)
    (j : ℕ) (h₀ : 0 < j) (h₁ : j < 10) :
    ¬targetGateBoundaryClock lam C (targetReadGateStart lam C i.val+j) := by
  rintro ⟨r,hr,hAt⟩
  have hNext := targetReadGateStart_succ lam C i
  rw [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hNext
  rcases le_or_gt r i.val with hBefore | hAfter
  · have hb := targetReadGateStart_mono lam C hBefore
    omega
  · have hb : targetReadGateStart lam C (i.val+1) ≤ targetReadGateStart lam C r :=
      targetReadGateStart_mono lam C (Nat.succ_le_of_lt hAfter)
    omega

private noncomputable def TargetChronologicalRead.originalInternalPad {v lam : ℕ} {C : TargetCircuit}
    {R : Type} {k : ℕ} (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (r : TargetChronologicalRead lam C k) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks k)
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ := by
  cases r with
  | hadamard _ _ _ => exact 0
  | ccz i a d e s hGate =>
    exact targetCCZChronologicalPad hOut T i a d e hGate
      (targetGatePadStateAt π split tracks b p i i.isLt.le) s.val s.isLt.le
  | terminal _ => exact 0

/-- The actual original pad on each carried chronological register.
The tape is consumed by the original compiled pad cut at each
whole-gate boundary and by the native pad identities internally. -/
noncomputable def targetChronologicalPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (k : ℕ) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks k)
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ := by
  classical
  by_cases hk : targetGateBoundaryClock lam C k
  · let i := hk.choose
    have hi := hk.choose_spec.1
    have hClock := hk.choose_spec.2
    let e := (Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) hClock.symm)).trans
      (Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i hi))
    exact ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e
  by_cases hj : TerminalStart lam C ≤ k
  · exact targetTerminalChronologicalPad hOut T (targetGatePadStateAt π split tracks b p (Last lam C) le_rfl) k hj
  by_cases hActual : k < (targetReadRounds lam C).length
  · exact (targetChronologicalReadAt hActual).originalInternalPad hOut π split tracks b T p
  · exact 0

theorem targetChronologicalPad_gate {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (i : ℕ) (hi : i ≤ Last lam C) :
    let e := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i hi)
    targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i) =
      ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e := by
  intro e
  have hk : targetGateBoundaryClock lam C (targetReadGateStart lam C i) := ⟨i,hi,rfl⟩
  rw [targetChronologicalPad,dif_pos hk]
  have hIndex : hk.choose = i :=
    targetReadGateStart_injOn hk.choose_spec.1 hi hk.choose_spec.2
  let f (j : ℕ) (hj : j ≤ Last lam C) (hClock : targetReadGateStart lam C j = targetReadGateStart lam C i) :=
    let e' := (Equiv.cast (congrArg (targetChronologicalBasis v lam C R hOut split tracks) hClock.symm)).trans
      (Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks j hj))
    ((targetGatePadStateAt π split tracks b p j hj).matrix T).submatrix e' e'
  change f hk.choose hk.choose_spec.1 hk.choose_spec.2 = _
  have hh (j : ℕ) (hj : j ≤ Last lam C) (hClock : targetReadGateStart lam C j = targetReadGateStart lam C i)
      (he : j = i) : f j hj hClock = ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e := by
    subst j
    rfl
  exact hh hk.choose hk.choose_spec.1 hk.choose_spec.2 hIndex

theorem targetChronologicalPad_gateAt {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (i : ℕ) (hi : i ≤ Last lam C)
    (k : ℕ) (hc : targetReadGateStart lam C i = k) :
    let e : targetChronologicalBasis v lam C R hOut split tracks k ≃ TargetGateBoundaryBasis v lam C R i :=
      Equiv.cast (by rw [← hc,targetChronologicalBasis_boundary v lam C R hOut split tracks i hi])
    targetChronologicalPad hOut π split tracks b T p k =
      ((targetGatePadStateAt π split tracks b p i hi).matrix T).submatrix e e := by
  cases hc
  exact targetChronologicalPad_gate hOut π split tracks b T p i hi

theorem targetChronologicalPad_cczInterior {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e)
    (s : Fin 10) (hs : 0 < s.val) :
    targetChronologicalPad hOut π split tracks b T p (targetReadGateStart lam C i.val+s.val) =
      targetCCZChronologicalPad hOut T i a d e h (targetGatePadStateAt π split tracks b p i i.isLt.le) s.val s.isLt.le := by
  let k := targetReadGateStart lam C i.val+s.val
  have hBefore : k < TerminalStart lam C := by
    have hNext := targetReadGateStart_succ lam C i
    rw [h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hNext
    have hMono : targetReadGateStart lam C (i.val+1) ≤ TerminalStart lam C :=
      targetReadGateStart_mono lam C i.isLt
    have hLocal := s.isLt
    dsimp only [k]
    omega
  let r := TargetChronologicalRead.ccz i a d e s h
  have hActual : k < (targetReadRounds lam C).length := (List.getElem?_eq_some_iff.mp r.getElem).choose
  rw [targetChronologicalPad,dif_neg (targetGateBoundaryClock_cczInterior i a d e h s.val hs s.isLt),
    dif_neg (Nat.not_le_of_gt hBefore),dif_pos hActual,Subsingleton.elim (targetChronologicalReadAt hActual) r]
  rfl

theorem targetChronologicalPad_terminal {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (j : ℕ) (hj : TerminalStart lam C < j) :
    targetChronologicalPad hOut π split tracks b T p j =
      targetTerminalChronologicalPad hOut T (targetGatePadStateAt π split tracks b p (Last lam C) le_rfl) j hj.le := by
  have hNo : ¬targetGateBoundaryClock lam C j := by
    rintro ⟨i,hi,rfl⟩
    exact (Nat.not_lt_of_ge (targetReadGateStart_mono lam C hi)) hj
  rw [targetChronologicalPad,dif_neg hNo,dif_pos hj.le]

end QSampVerif
