import Theorems.Lem_QSampVerif_CCZNativeHonestUseEnvironment
import Theorems.Lem_QSampVerif_CCZNativePlacedUseRawRecord

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation HNTest
open scoped Classical

private theorem useMeasuredCount_after_prelude (s : Fin 10) (h : 2 ≤ s.val) : cczUseMeasuredCount s = cczUseReadRoleCount s := by
  fin_cases s
  · change 2 ≤ 0 at h
    omega
  · change 2 ≤ 1 at h
    omega
  all_goals rfl

private theorem controlCut_le (g : Fin 3) : 3 ≤ (cczUseControlCut g).val := by
  fin_cases g <;> decide

/-- The original chosen member's parked lower output packet. It is a
second endpoint in the terminal layer and never part of the live data. -/
def savedUseLowerPacket (i : Fin 14) (selected : Fin 3 → Bool) (g : Fin 3) (r : Fin 2) : CCZNodeAuxPacket :=
  CCZNodeAuxPacket.gadget i g ((selected g,false,true,r),1)

namespace CCZTreeNode

/-- No later command touches a chosen member's parked lower outputs. -/
theorem readRole_ne_earlierLower {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (a : Fin (cczUseReadRoleCount s)) (g : Fin 3) (r : Fin 2) (h : (cczUseControlCut g).val < s.val) :
    node.readRole member split tracks i s a ≠ .inr (node,savedUseLowerPacket i (member node i) g r) := by
  let R := resolveUsePacket (member node) (cczUseReadRole split tracks i s a)
  let L : CCZResolvedUsePacket := .inr (savedUseLowerPacket i (member node i) g r)
  have hStage : 2 ≤ s.val := le_trans (by decide : 2 ≤ 3) (le_trans (controlCut_le g) (Nat.le_of_lt h))
  have hSize := useMeasuredCount_after_prelude s hStage
  have hA : cczUseMeasuredRole s (a.cast hSize.symm) = a := Fin.ext rfl
  have hRead : cczUsePacketReadTime R = some s := by
    unfold R
    rw [← hA]
    exact cczUseMeasuredRole_time split tracks (member node) i s (a.cast hSize.symm)
  have hLower : cczUsePacketReadTime L = none := rfl
  have hNe : R ≠ L := by
    intro he
    have hv : some s = none := hRead.symm.trans ((congrArg cczUsePacketReadTime he).trans hLower)
    cases hv
  let roles (c : Bool) := if c then R else L
  have hinj : Function.Injective roles := by
    intro a b hab
    cases a <;> cases b <;> first | rfl | exact (hNe hab).elim | exact (hNe hab.symm).elim
  have fresh (c : Bool) (j : Fin 3) : roles c ≠ .inr (CCZNodeAuxPacket.outer j i) := by
    cases c
    · intro he
      cases he
    · exact cczUseReadRole_ne_outer split tracks (member node) i s a j i
  intro he
  exact Bool.noConfusion (node.resolveUseAddress_injective member i roles hinj fresh he : true = false)

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)

/-- Physical lower-track basis coordinates of the already executed
controlled commands in this invocation. -/
noncomputable def priorUseLowerBasis (x : Qubits ambient) :
    {g : Fin 3 // (cczUseControlCut g).val < s.val} → Fin 2 → Report v :=
  fun g r p => packetBit (x (P.place (.inr (node,savedUseLowerPacket i (member node i) g.1 r),finProdFinEquiv p)))

/-- Later gates commute with a general multiplicative amplitude on the
parked earlier lower tracks, including the earlier Bell coefficients. -/
theorem runUseGroup_mul_priorLower (ψ : QState ambient)
    (f : ({g : Fin 3 // (cczUseControlCut g).val < s.val} → Fin 2 → Report v) → ℂ) :
    P.runUseGroup node member split tracks i s (fun x => ψ x * f (P.priorUseLowerBasis node member i s x)) =
      fun x => P.runUseGroup node member split tracks i s ψ x * f (P.priorUseLowerBasis node member i s x) := by
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let C : Layered ambient := E.circ
  change @runLayered ambient C (fun x => ψ x * f (P.priorUseLowerBasis node member i s x)) =
      fun x => @runLayered ambient C ψ x * f (P.priorUseLowerBasis node member i s x)
  apply runLayered_mulRef_of_fiber C (P.priorUseLowerBasis node member i s) _ ψ f
  intro word φ
  apply runLayered_historyFiber _ word C _ φ
  intro l hl g hg j hj x b
  have hSup : j ∈ g.support := by cases g <;> simp_all [historyMixingWire,Instr.support]
  obtain ⟨a,k,rfl⟩ := P.useEval_support_role node member split tracks i s g
    (List.mem_flatten.mpr ⟨l,hl,hg⟩) j hSup
  funext u r p
  unfold priorUseLowerBasis
  rw [Function.update_of_ne]
  intro he
  exact node.readRole_ne_earlierLower member split tracks i s a u.1 r u.2
    (congrArg Prod.fst (P.place.injective he)).symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
