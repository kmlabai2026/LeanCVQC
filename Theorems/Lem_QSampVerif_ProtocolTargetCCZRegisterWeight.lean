import Theorems.Lem_QSampVerif_ProtocolTargetCCZSpectators

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation
open scoped BigOperators Classical

/-- The local data amplitude still accounts for the entire original
logical input, including its coherently encoded untouched packets. -/
theorem targetCCZFocusedRegister_weight {v logical : ℕ} (operand : Fin 3 ↪ Fin logical)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v logical) (next : RegisterKeys v 3) (ψ : QState logical) :
    let focused := focusSelectedRegister operand π old (fun b (_ : Unit) => ψ b)
    let result := logicalInstruction (.ccz 0 1 2) focused
    (∑ off : OutsideSelection operand → Report v, ∑ work : RegisterBasis v 3,
      ‖encodeRegister v 3 π next result work (off,())‖ ^ 2) = bornWeight ψ := by
  intro focused result
  let keys := LivePreparedRoster.replaceKeys operand old next
  let full := logicalInstruction (.ccz (operand 0) (operand 1) (operand 2)) (fun b (_ : Unit) => ψ b)
  let index := selectedRegister operand (Report v)
  have hKeys : keys ∘ operand = next := funext fun i => LivePreparedRoster.replaceKeys_written operand old next i
  have hKeep (j : OutsideSelection operand) : keys j.val = old j.val :=
    LivePreparedRoster.replaceKeys_kept operand old next j.val (fun i hi => j.2 ⟨i,hi⟩)
  have hFocus : focusSelectedRegister operand π keys (fun b (_ : Unit) => ψ b) = focused := by
    funext b r
    unfold focusSelectedRegister focused
    simp only [hKeep]
    rfl
  have hAt (work : RegisterBasis v 3) (off : OutsideSelection operand → Report v) :
      encodeRegister v logical π keys full (index.symm (work,off)) () =
        encodeRegister v 3 π next result work (off,()) := by
    rw [encodeRegister_select operand,hKeys]
    change encodeRegister v 3 π next (focusSelectedRegister operand π keys full)
      (index (index.symm (work,off))).1 ((index (index.symm (work,off))).2,()) = _
    rw [Equiv.apply_symm_apply,show focusSelectedRegister operand π keys full = _ from
      focusSelectedRegister_ccz operand π keys (fun b (_ : Unit) => ψ b),hFocus]
  calc
    _ = ∑ work : RegisterBasis v 3, ∑ off : OutsideSelection operand → Report v,
        ‖encodeRegister v 3 π next result work (off,())‖ ^ 2 := Finset.sum_comm
    _ = ∑ a : RegisterBasis v logical, ‖encodeRegister v logical π keys full a ()‖ ^ 2 := by
      rw [← Equiv.sum_comp index.symm,Fintype.sum_prod_type]
      simp only [hAt]
    _ = _ := by
      rw [encodeRegister_total_weight]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [full,logicalInstruction]
      split <;> simp only [norm_neg]

/-- The retained working data, unused alternative resources and external
history have the same total weight for every accepted CCZ fiber. -/
theorem targetCCZFocusedRetained_weight {v logical ambient : ℕ}
    (bank : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (hIn : ∀ i j, before (operand i,j) ∈ Set.range bank)
    (hOutside : ∀ u : OutsideSelection operand, ∀ j, before (u.val,j) ∉ Set.range bank)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v logical) (next : RegisterKeys v 3)
    (ψ : QState logical) (unused : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hUnused : ∑ u, ‖unused u‖ ^ 2 = 1) (history : (TargetCCZOutside bank before → Bool) → ℂ) :
    let reference := targetCCZRegisterReference bank before operand hOutside (fun _ => ())
    let input (b : Qubits 3) r := focusSelectedRegister operand π old (fun z (_ : Unit) => ψ z) b (reference r)
    let result := logicalInstruction (.ccz 0 1 2) input
    (∑ work : RegisterBasis v 3, ∑ u : Fin 3 → GadgetMemberEndpoint 2 → Report v, ∑ r : AmbientPacketReference bank,
      ‖encodeRegister v 3 π next result work r * (unused u * history (fun w => r ⟨w.val,w.2.1⟩))‖ ^ 2) =
        bornWeight ψ * ∑ ext, ‖history ext‖ ^ 2 := by
  intro reference input result
  let e := targetCCZOutsideEquiv bank before operand hIn hOutside
  let clear := logicalInstruction (.ccz 0 1 2) (focusSelectedRegister operand π old (fun z (_ : Unit) => ψ z))
  have hEncode (work : RegisterBasis v 3) (r : AmbientPacketReference bank) :
      encodeRegister v 3 π next result work r = encodeRegister v 3 π next clear work ((e r).1,()) := by
    unfold encodeRegister
    apply Finset.sum_congr rfl
    intro z _
    have hReference : reference r = ((e r).1,()) := by rw [show e r = _ from targetCCZOutsideEquiv_apply bank before operand hIn hOutside r]; rfl
    dsimp only [result,input,clear,logicalInstruction]
    rw [hReference]
  have hHistory (r : AmbientPacketReference bank) :
      (fun w : TargetCCZOutside bank before => r ⟨w.val,w.2.1⟩) = (e r).2 := by
    exact (congrArg Prod.snd (targetCCZOutsideEquiv_apply bank before operand hIn hOutside r)).symm
  simp_rw [hEncode,hHistory,← Equiv.sum_comp e.symm,Equiv.apply_symm_apply,Fintype.sum_prod_type,norm_mul,mul_pow]
  simp_rw [← Finset.mul_sum]
  have hCollapse (work : RegisterBasis v 3) (u : Fin 3 → GadgetMemberEndpoint 2 → Report v) :
      (∑ off : OutsideSelection operand → Report v,
        ‖encodeRegister v 3 π next clear work (off,())‖ ^ 2 * (‖unused u‖ ^ 2 * ∑ ext, ‖history ext‖ ^ 2)) =
      (∑ off : OutsideSelection operand → Report v, ‖encodeRegister v 3 π next clear work (off,())‖ ^ 2) *
        (‖unused u‖ ^ 2 * ∑ ext, ‖history ext‖ ^ 2) := (Finset.sum_mul ..).symm
  simp only [hCollapse,← Finset.mul_sum,← Finset.sum_mul,hUnused,one_mul]
  congr 1
  rw [Finset.sum_comm]
  exact targetCCZFocusedRegister_weight operand π old next ψ

end QSampVerif
