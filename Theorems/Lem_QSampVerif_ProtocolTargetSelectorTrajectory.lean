import Theorems.Lem_QSampVerif_ProtocolTargetOrderTape
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardSuccessor
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSurvivorGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetChartTransport

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PacketWidth (v : ℕ) := 3*7^v
private abbrev LiveAt (v depth lam : ℕ) (C : TargetCircuit) (i : ℕ) :=
  LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C)

private theorem targetCCZAux_absoluteJob {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) :
    (protocolPreparationJobs lam C)[targetInstructionRosterBase lam C i.val.val+p.jobOffset]? = some p.kind := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h w =>
    have hn := i.property
    rw [h] at hn
    exact (hn rfl).elim
  | ccz a b c => exact targetCCZAuxRosterJob lam C i.val a b c p h

private def targetCCZAbsoluteAuxJob {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) : Fin (protocolPreparationJobs lam C).length :=
  ⟨targetInstructionRosterBase lam C i.val.val+p.jobOffset,
    (List.getElem?_eq_some_iff.mp (targetCCZAux_absoluteJob i p)).choose⟩

private theorem targetCCZAbsoluteAuxJob_kind {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) : (protocolPreparationJobs lam C)[targetCCZAbsoluteAuxJob i p] = p.kind :=
  (List.getElem?_eq_some_iff.mp (targetCCZAux_absoluteJob i p)).choose_spec

/-- The physical auxiliary addresses from the original accepted roster
are determined by the instruction and their public resource packet labels. -/
def targetCCZAbsoluteAuxAddress (v depth : ℕ) {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C)
    (p : TargetCCZAuxPacket) (j : Fin (PacketWidth v)) : PreparedRosterAddress v depth (protocolPreparationJobs lam C) :=
  let job := targetCCZAbsoluteAuxJob i p
  let h := targetCCZAbsoluteAuxJob_kind i p
  ⟨job,⟨0,by
    rw [h]
    cases p <;> simp only [TargetCCZAuxPacket.kind,PreparationTreeKind.realCopies,PreparationTreeKind.arity] <;> positivity⟩,
    finProdFinEquiv (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) p.row,j)⟩

private theorem targetCCZAbsoluteAuxAddress_injective (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) :
    Function.Injective (fun x : TargetCCZAuxPacket × Fin (PacketWidth v) => targetCCZAbsoluteAuxAddress v depth i x.1 x.2) := by
  rintro ⟨p,j⟩ ⟨r,k⟩ he
  have hJob := congrArg (fun a => a.1.val) he
  have hRow := congrArg (fun a => a.2.2.val) he
  change targetInstructionRosterBase lam C i.val.val+p.jobOffset = targetInstructionRosterBase lam C i.val.val+r.jobOffset at hJob
  change j.val+PacketWidth v*p.row.val = k.val+PacketWidth v*r.row.val at hRow
  have hWidth : 0 < PacketWidth v := by dsimp only [PacketWidth]; positivity
  have hOrd : p.row.val = r.row.val := by
    have h := congrArg (fun x => x / PacketWidth v) hRow
    simpa only [Nat.add_mul_div_left _ _ hWidth,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt k.isLt,Nat.zero_add] using h
  have hp := TargetCCZAuxPacket.jobRow_injective (Prod.ext (Nat.add_left_cancel hJob) hOrd)
  have hj : j = k := Fin.ext (by rw [hOrd] at hRow; exact Nat.add_right_cancel hRow)
  exact Prod.ext hp hj

/-- Identify the absolute auxiliary chart with the original rooted CCZ
chart used by the literal verifier. -/
theorem targetCCZAbsoluteAuxAddress_transport (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) {before after : List PreparationTreeKind}
    (hJobs : cczGlobalJobs depth before after = protocolPreparationJobs lam C)
    (hBase : before.length = targetInstructionRosterBase lam C i.val.val) (p : TargetCCZAuxPacket) (j : Fin (PacketWidth v)) :
    transportPreparedRosterAddress hJobs (targetCCZFreshPreparedAddress v depth before after p j) =
      targetCCZAbsoluteAuxAddress v depth i p j := by
  let a := transportPreparedRosterAddress hJobs (targetCCZFreshPreparedAddress v depth before after p j)
  let b := targetCCZAbsoluteAuxAddress v depth i p j
  have hJob : a.1 = b.1 := by
    apply Fin.ext
    rw [transportPreparedRosterAddress_job]
    change before.length+p.jobOffset = targetInstructionRosterBase lam C i.val.val+p.jobOffset
    rw [hBase]
  have hCoordinates := transportPreparedRosterAddress_coordinates hJobs (targetCCZFreshPreparedAddress v depth before after p j)
  have hRoot : a.2.1.val = b.2.1.val := hCoordinates.1
  have hRow : a.2.2.val = b.2.2.val := hCoordinates.2
  change a = b
  rcases a with ⟨a,z⟩
  rcases b with ⟨b,t⟩
  dsimp only at hJob hRoot hRow
  subst b
  exact congrArg (Sigma.mk a) (Prod.ext (Fin.ext hRoot) (Fin.ext hRow))

private def targetCCZAbsoluteSurvivingAddress (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (selected : Fin 3 → Bool) :
    Fin 3 × Fin (PacketWidth v) ↪ PreparedRosterAddress v depth (protocolPreparationJobs lam C) :=
  let r : Fin 3 ↪ TargetCCZAuxPacket := ⟨fun x => TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput selected 0 x),
    fun _ _ h => (targetCCZSurvivorAddress selected).injective (congrArg Sum.inr h)⟩
  (r.prodMap (Function.Embedding.refl _)).trans ⟨_,targetCCZAbsoluteAuxAddress_injective v depth i⟩

private theorem targetCCZAbsoluteSurvivingAddress_bounds (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (selected : Fin 3 → Bool) (x : Fin 3 × Fin (PacketWidth v)) :
    targetInstructionRosterBase lam C i.val.val ≤ (targetCCZAbsoluteSurvivingAddress v depth i selected x).1.val ∧
      (targetCCZAbsoluteSurvivingAddress v depth i selected x).1.val < targetInstructionRosterBase lam C (i.val.val+1) := by
  let p := TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput selected 0 x.1)
  let k := targetInstructionRosterBase lam C i.val.val
  change k ≤ k+p.jobOffset ∧ k+p.jobOffset < targetInstructionRosterBase lam C (i.val.val+1)
  have h := targetInstructionRosterBase_succ lam C i.val
  have hTag : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i.val] = true := Bool.eq_true_of_not_eq_false i.property
  dsimp only at h
  rw [hTag,gatePreparationJobs,List.length_append] at h
  have hp := (List.getElem?_eq_some_iff.mp p.rosterKind).choose
  rw [h]
  change k ≤ k+p.jobOffset ∧ k+p.jobOffset < k+_
  omega

/-- The original physical successor of one target CCZ under an explicit
public selector. The live state depends on the selected endpoints alone. -/
noncomputable def targetCCZSelectedSuccessor {v depth lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (operands : Fin 3 ↪ Fin (Width lam C))
    (selected : Fin 3 → Bool) (live : LiveAt v depth lam C i.val.val) : LiveAt v depth lam C (i.val.val+1) :=
  live.replace operands (targetCCZAbsoluteSurvivingAddress v depth i selected)
    (targetInstructionRosterBase_mono lam C (Nat.le_succ _))
    (targetCCZAbsoluteSurvivingAddress_bounds v depth i selected)

/-- The original physical H successor, computed without logical frames
or secret keys. -/
noncomputable def targetHadamardSelectedSuccessor {v depth lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LiveAt v depth lam C i.val) : LiveAt v depth lam C (i.val+1) :=
  (targetHadamardLiveSuccessor i q hGate live (Fintype.equivFin (PreparedRosterAddress v depth
    (protocolPreparationJobs lam C))).toEmbedding).choose

theorem targetHadamardSelectedSuccessor_at {v depth lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LiveAt v depth lam C i.val) :
    let next := targetHadamardSelectedSuccessor i q hGate live
    (∀ j, next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j)) ∧
      ∀ r ≠ q, ∀ j, next.place (r,j) = live.place (r,j) := by
  let E := (Fintype.equivFin (PreparedRosterAddress v depth (protocolPreparationJobs lam C))).toEmbedding
  let h := targetHadamardLiveSuccessor i q hGate live E
  exact ⟨h.choose_spec.1,h.choose_spec.2.1⟩

private noncomputable def targetSelectorLiveStepAt (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (selection : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (compiledTargetWord lam C).length)
    (live : LiveAt v depth lam C i.val) :
    (gate : RealInstr (Width lam C)) → (compiledTargetWord lam C)[i] = gate → LiveAt v depth lam C (i.val+1)
  | .h q, h => targetHadamardSelectedSuccessor i q h live
  | .ccz a b c, h =>
    let ix : TargetCCZIndex lam C := ⟨i,by rw [h]; exact Bool.noConfusion⟩
    let operand := targetCCZOperandEmbedding lam C i ![a,b,c] h
    targetCCZSelectedSuccessor ix operand (fun j => selection (ix,j)) live

/-- The complete original live-wire chronology, in fixed public physical
selector coordinates. All private verifier keys and strict outcomes can
vary while using this same physical chart. -/
noncomputable def targetSelectedLiveTrajectory (v depth lam : ℕ) (C : TargetCircuit)
    (selection : (TargetCCZIndex lam C × Fin 3) → Bool) :
    (i : Fin ((compiledTargetWord lam C).length+1)) → LiveAt v depth lam C i.val :=
  Fin.induction (targetInitialLiveGeometry v depth lam C) (fun i live =>
    targetSelectorLiveStepAt v depth selection i live (compiledTargetWord lam C)[i] rfl)

private theorem targetSelectorLiveStepAt_eq (v depth : ℕ) {lam : ℕ} {C : TargetCircuit}
    (selection : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (compiledTargetWord lam C).length)
    (live : LiveAt v depth lam C i.val) (gate : RealInstr (Width lam C))
    (h : (compiledTargetWord lam C)[i] = gate) :
    targetSelectorLiveStepAt v depth selection i live (compiledTargetWord lam C)[i] rfl =
      targetSelectorLiveStepAt v depth selection i live gate h := by
  cases h
  rfl

theorem targetSelectedLiveTrajectory_hadamard {v depth lam : ℕ} {C : TargetCircuit}
    (selection : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (compiledTargetWord lam C).length)
    (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q) :
    targetSelectedLiveTrajectory v depth lam C selection i.succ =
      targetHadamardSelectedSuccessor i q hGate (targetSelectedLiveTrajectory v depth lam C selection i.castSucc) := by
  unfold targetSelectedLiveTrajectory
  rw [Fin.induction_succ]
  exact targetSelectorLiveStepAt_eq v depth selection i _ (.h q) hGate

theorem targetSelectedLiveTrajectory_ccz {v depth lam : ℕ} {C : TargetCircuit}
    (selection : (TargetCCZIndex lam C × Fin 3) → Bool) (i : TargetCCZIndex lam C)
    (a b d : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i.val] = .ccz a b d) :
    let operand := targetCCZOperandEmbedding lam C i.val ![a,b,d] hGate
    targetSelectedLiveTrajectory v depth lam C selection i.val.succ =
      targetCCZSelectedSuccessor i operand (fun j => selection (i,j))
        (targetSelectedLiveTrajectory v depth lam C selection i.val.castSucc) := by
  intro operand
  unfold targetSelectedLiveTrajectory
  rw [Fin.induction_succ]
  exact targetSelectorLiveStepAt_eq v depth selection i.val _ (.ccz a b d) hGate

/-- At the original CCZ boundary, the selected-chart update moves to
the same survivor endpoint used by the strict original decoder, and its
remaining slots stay on the same physical wires. -/
theorem targetCCZSelectedSuccessor_placed {v depth lam ambient : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (operands : Fin 3 ↪ Fin (Width lam C)) (selected : Fin 3 → Bool)
    (live : LiveAt v depth lam C i.val.val) {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (hJobs : cczGlobalJobs depth before after = protocolPreparationJobs lam C)
    (hBase : before.length = targetInstructionRosterBase lam C i.val.val)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (hAt : ∀ p j, global (transportPreparedRosterAddress hJobs (targetCCZFreshPreparedAddress v depth before after p j)) =
      P.targetUseFreshPlacement (p,j))
    {bank : TargetCCZAuxiliaryBank v before.length depth P.roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry bank incoming ambient)
    (hFresh : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j)) :
    let next := targetCCZSelectedSuccessor i operands selected live
    (∀ r j, global (next.place (operands r,j)) = targetCCZSurvivorPlacement G selected (r,j)) ∧
      ∀ u ∉ Set.range operands, ∀ j, next.place (u,j) = live.place (u,j) := by
  intro next
  let survivor := targetCCZAbsoluteSurvivingAddress v depth i selected
  let hTime := targetInstructionRosterBase_mono lam C (Nat.le_succ i.val.val)
  let hBound := targetCCZAbsoluteSurvivingAddress_bounds v depth i selected
  have hNext : next = live.replace operands survivor hTime hBound := rfl
  refine ⟨?_,?_⟩
  · intro r j
    rw [hNext,live.replace_written operands survivor hTime hBound r j]
    let p := TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput selected 0 r)
    change global (targetCCZAbsoluteAuxAddress v depth i p j) = G.place (.inr p,j)
    rw [← targetCCZAbsoluteAuxAddress_transport v depth i hJobs hBase p j,hAt,hFresh]
  · intro u hu j
    exact live.replace_kept operands survivor hTime hBound u j (fun r hr => hu ⟨r,hr⟩)

end QSampVerif
