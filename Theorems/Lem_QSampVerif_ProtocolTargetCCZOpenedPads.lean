import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuxiliaryPadMatrix
import Theorems.Lem_QSampVerif_ProtocolTargetCCZGateBoundaryPads
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadOperators
import Theorems.Lem_QSampVerif_CCZNativeControlledOutputPads

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The literal six incoming and original auxiliary pad fields of one
compiled CCZ, using three named live operands and its own fresh bank. -/
def targetCCZSelectedGateKeys {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) :
    (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v) :=
  Sum.elim (Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand)) (padComponents _ ∘ fresh.2)

theorem targetCCZSelectedGateKeys_fresh {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) :
    targetCCZPhysicalFreshPads (targetCCZSelectedGateKeys operand old fresh) = fresh := by
  apply Prod.ext
  · funext j
    change (padComponents (Positions v)).symm (Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (j.castAdd 3)) = _
    rw [Fin.append_left]
    exact (padComponents (Positions v)).symm_apply_apply _
  · funext r
    exact (padComponents (Positions v)).symm_apply_apply _

theorem targetCCZSelectedGateKeys_old {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) (j : Fin 3) :
    targetCCZSelectedGateKeys operand old fresh (.inl (Fin.natAdd 3 j)) = old (operand j) := by
  change Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (Fin.natAdd 3 j) = _
  rw [Fin.append_right]
  rfl

private theorem targetCCZSelectedGateKeys_working {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (b : UseDecodedRecord) :
    let p := targetCCZOriginalUsePads tracks selected (targetCCZSelectedGateKeys operand old fresh)
    nativeUseBoundaryWorkingKeys split tracks π p b 0 = Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) := by
  intro p
  funext r
  unfold nativeUseBoundaryWorkingKeys
  rw [nativeUseBoundaryKeys_zero,targetCCZOriginalUsePads_keys]
  change Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (Fin.ofNat 6 r.val) = _
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt r.isLt)

private theorem targetCCZEmptyLowerPad_entry {v : ℕ} (π : Equiv.Perm (Positions v)) (key : RegisterKeys v 0)
    (a c : RegisterBasis v 0) : packetBankPadMatrix π key a c = 1 := by
  rw [packetBankPadMatrix_entry_prod,Fin.prod_univ_zero]

/-- Opening the original selected CCZ member transports the canonical
whole-register input pad to its very first native boundary. Every extra
live packet and every unopened member keeps its original mask. -/
theorem targetCCZSelectedRegisterInput_pad {v n : ℕ} {R : Type*} (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v n) (fresh : TargetCCZPhysicalFreshPads v)
    (b : UseDecodedRecord) (T : Matrix R R ℂ) :
    let k := targetCCZSelectedGateKeys operand old fresh
    let p := targetCCZOriginalUsePads tracks selected k
    let E := targetCCZSelectedRegisterInput v operand split tracks selected R
    let inactive := (packetBankPadMatrix π (fun r : Fin 3 × GadgetMemberEndpoint 2 =>
        k (.inr (.gadget r.1 ((!(selected r.1),r.2.1),r.2.2))))).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    let outside := packetBankPadMatrix π (fun r : OutsideSelection operand => old r.val)
    (packetBankPadMatrix π old ⊗ₖ (targetCCZGateFreshPad π fresh ⊗ₖ T)).submatrix E.symm E.symm =
      nativeUseBoundaryPadMatrix v split tracks π p b 0 (inactive ⊗ₖ (outside ⊗ₖ T)) := by
  intro k p E inactive outside
  let aux := targetCCZLoadedAuxEquiv v split tracks selected
  let work := Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand)
  let focus := selectedRegister operand (Report v)
  let index : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let join := ((Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) (Report v)).symm.trans
    (Equiv.arrowCongr index (Equiv.refl (Report v))))
  have hWork : nativeUseBoundaryWorkingKeys split tracks π p b 0 = work :=
    targetCCZSelectedGateKeys_working operand old fresh π split tracks selected b
  have hAux : (packetBankPadMatrix π (k ∘ Sum.inr)).submatrix aux.symm aux.symm =
      nativeUseResourceTailPadMatrix v split tracks π p 0 10 ⊗ₖ inactive :=
    targetCCZLoadedAuxPad_matrix split tracks π selected k b
  have hFocus := targetPacketBankPadMatrix_focus operand π old
  have hJoin : (packetBankPadMatrix π (padComponents _ ∘ fresh.1) ⊗ₖ packetBankPadMatrix π (old ∘ operand)).submatrix
      join.symm join.symm = packetBankPadMatrix π work :=
    packetBankPadMatrix_append π (padComponents _ ∘ fresh.1) (old ∘ operand)
  ext a c
  let a₀ := E.symm a
  let c₀ := E.symm c
  have hA := targetCCZSelectedRegisterInput_at v operand split tracks selected a₀
  have hC := targetCCZSelectedRegisterInput_at v operand split tracks selected c₀
  change (∀ r, (E a₀).1 (index (.inl r)) = a₀.2.1.1 r) ∧
    (∀ r, (E a₀).1 (index (.inr r)) = a₀.1 (operand r)) ∧
    (E a₀).2.2.2.2 = ((focus a₀.1).2,a₀.2.2) at hA
  change (∀ r, (E c₀).1 (index (.inl r)) = c₀.2.1.1 r) ∧
    (∀ r, (E c₀).1 (index (.inr r)) = c₀.1 (operand r)) ∧
    (E c₀).2.2.2.2 = ((focus c₀.1).2,c₀.2.2) at hC
  have hEa : E a₀ = a := E.apply_symm_apply _
  have hEc : E c₀ = c := E.apply_symm_apply _
  rw [hEa] at hA
  rw [hEc] at hC
  have hAuxA : aux a₀.2.1.2 = (a.2.1,a.2.2.2.1) := by
    have h := targetCCZSelectedRegisterInput_resources v operand split tracks selected a₀
    change ((E a₀).2.1,(E a₀).2.2.2.1) = aux a₀.2.1.2 at h
    rw [E.apply_symm_apply a] at h
    exact h.symm
  have hAuxC : aux c₀.2.1.2 = (c.2.1,c.2.2.2.1) := by
    have h := targetCCZSelectedRegisterInput_resources v operand split tracks selected c₀
    change ((E c₀).2.1,(E c₀).2.2.2.1) = aux c₀.2.1.2 at h
    rw [E.apply_symm_apply c] at h
    exact h.symm
  have hJoinA : join.symm a.1 = (a₀.2.1.1,(focus a₀.1).1) :=
    Prod.ext (funext hA.1) (funext hA.2.1)
  have hJoinC : join.symm c.1 = (c₀.2.1.1,(focus c₀.1).1) :=
    Prod.ext (funext hC.1) (funext hC.2.1)
  have hActive := congrArg (fun M => M a.1 c.1) hJoin
  have hLive := congrArg (fun M => M (focus a₀.1) (focus c₀.1)) hFocus
  have hResources := congrArg (fun M => M (a.2.1,a.2.2.2.1) (c.2.1,c.2.2.2.1)) hAux
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hJoinA,hJoinC] at hActive hLive
  change packetBankPadMatrix π old (focus.symm (focus a₀.1)) (focus.symm (focus c₀.1)) = _ at hLive
  rw [focus.symm_apply_apply,focus.symm_apply_apply] at hLive
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,← hAuxA,← hAuxC,Equiv.symm_apply_apply] at hResources
  rw [hAuxA,hAuxC] at hResources
  let M := nativeUseResourceTailPadMatrix v split tracks π p 0 10
  change packetBankPadMatrix π old a₀.1 c₀.1 *
    ((packetBankPadMatrix π (padComponents _ ∘ fresh.1) a₀.2.1.1 c₀.2.1.1 *
      packetBankPadMatrix π (k ∘ Sum.inr) a₀.2.1.2 c₀.2.1.2) * T a₀.2.2 c₀.2.2) =
    packetBankPadMatrix π (nativeUseBoundaryWorkingKeys split tracks π p b 0) a.1 c.1 *
      (M a.2.1 c.2.1 * (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tracks π p b 0) a.2.2.1 c.2.2.1 *
        (inactive a.2.2.2.1 c.2.2.2.1 * (outside a.2.2.2.2.1 c.2.2.2.2.1 * T a.2.2.2.2.2 c.2.2.2.2.2))))
  rw [hWork,targetCCZEmptyLowerPad_entry,one_mul,hLive,hResources,← hActive]
  have hOutsideA : a.2.2.2.2.1 = (focus a₀.1).2 := congrArg Prod.fst hA.2.2
  have hOutsideC : c.2.2.2.2.1 = (focus c₀.1).2 := congrArg Prod.fst hC.2.2
  have hRefA : a.2.2.2.2.2 = a₀.2.2 := by
    have hp : (a.2.2.2.2.1,a.2.2.2.2.2) = ((focus a₀.1).2,a₀.2.2) := hA.2.2
    exact (Prod.mk.inj hp).2
  have hRefC : c.2.2.2.2.2 = c₀.2.2 := by
    have hp : (c.2.2.2.2.1,c.2.2.2.2.2) = ((focus c₀.1).2,c₀.2.2) := hC.2.2
    exact (Prod.mk.inj hp).2
  rw [hOutsideA,hOutsideC,hRefA,hRefC]
  simp only [outside,M]
  ac_rfl

/-- The canonical incoming gate pad opens exactly the first native CCZ
input matrix with its literal selected physical member. -/
theorem targetGateCCZInput_pad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2))
    (T : Matrix R R ℂ) (keys : Fin (Width lam C) → PadPair v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i ((compiledTargetWord lam C).length-i.val))
    (past : targetGatePastKeys v lam C i) :
    let operand := targetCCZOperandEmbedding lam C i op hGate
    let selected := orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)
    let expanded := cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i)) future
    let head : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op hGate)) expanded.1
    let rest := targetGateFuturePad π split tracks b (i.val+1) _ expanded.2 ⊗ₖ targetGatePastPad π T i past
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ keys) head
    let p := targetCCZOriginalUsePads tracks selected key
    let inactive := (packetBankPadMatrix π (fun j : Fin 3 × GadgetMemberEndpoint 2 =>
        key (.inr (.gadget j.1 ((!(selected j.1),j.2.1),j.2.2))))).submatrix (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    let outside := packetBankPadMatrix π (fun j : OutsideSelection operand => padComponents _ (keys j.val))
    let E := targetGateCCZInput R i (op 0) (op 1) (op 2) hGate operand split tracks selected
    (targetGateBoundaryPad π split tracks b i T keys future past).submatrix E.symm E.symm =
      nativeUseBoundaryPadMatrix v split tracks π p (b.ccz i) 0 (inactive ⊗ₖ (outside ⊗ₖ rest)) := by
  intro operand selected expanded head rest key p inactive outside E
  let opened := targetGateBoundaryOpen R (v := v) i
  let fresh := targetGateFreshPad π split tracks b i expanded.1
  let data := packetBankPadMatrix π (padComponents _ ∘ keys)
  let castFresh := Equiv.cast (targetGateFresh_ccz v i (op 0) (op 1) (op 2) hGate)
  let move := (Equiv.refl (RegisterBasis v (Width lam C))).prodCongr
    (castFresh.prodCongr (Equiv.refl (TargetGateOutside v lam C R i)))
  let openedLocal := targetCCZSelectedRegisterInput v operand split tracks selected (TargetGateOutside v lam C R i)
  let P := targetGateBoundaryPad π split tracks b i T keys future past
  have hOpen : P.submatrix opened.symm opened.symm = data ⊗ₖ (fresh ⊗ₖ rest) :=
    targetGateBoundaryPad_open π split tracks b i T keys future past
  have hFresh : fresh.submatrix castFresh.symm castFresh.symm = targetCCZGateFreshPad π head :=
    targetGateFreshPad_ccz π split tracks b i op hGate expanded.1
  have hMoved : (P.submatrix opened.symm opened.symm).submatrix move.symm move.symm =
      data ⊗ₖ (targetCCZGateFreshPad π head ⊗ₖ rest) := by
    rw [hOpen]
    ext a c
    have h := congrArg (fun M => M a.2.1 c.2.1) hFresh
    change fresh (castFresh.symm a.2.1) (castFresh.symm c.2.1) =
      targetCCZGateFreshPad π head a.2.1 c.2.1 at h
    change data a.1 c.1 * (fresh (castFresh.symm a.2.1) (castFresh.symm c.2.1) * rest a.2.2 c.2.2) = _
    rw [h]
    rfl
  calc
    _ = ((P.submatrix opened.symm opened.symm).submatrix move.symm move.symm).submatrix
        openedLocal.symm openedLocal.symm := rfl
    _ = _ := by
      rw [hMoved]
      exact targetCCZSelectedRegisterInput_pad operand split tracks selected π (padComponents _ ∘ keys) head (b.ccz i) rest

end QSampVerif
