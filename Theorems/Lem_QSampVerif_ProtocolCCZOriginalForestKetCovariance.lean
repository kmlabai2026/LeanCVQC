import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureKet
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSlotTransport
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierCovariance

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R T : NativeCCZRun v depth ambient) (B D : TargetAcceptedLayout v depth ambient lam C)
variable (hR : R.jobs = protocolPreparationJobs lam C) (hT : T.jobs = protocolPreparationJobs lam C)

/-- The original pure prepared forest is determined by the occupied
pad table and literal resource geometry, independently of retired
private key bytes in the chosen verifier realization. -/
theorem originalCCZForestPureKet_eq_of_physical
    (hπ : R.π = T.π) (hπB : B.perm = D.perm)
    (past : ℕ) (member : Roots R → CCZPublicMembers depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (left : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (right : T.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Roots R → QState ambient) (blank : QState ambient) :
    let hj := hR.trans hT.symm
    let e := R.originalCCZRootIndexEquiv T hj
    let u := R.originalCCZForestSlotTransport (lam := lam) (C := C) T hj
    (∀ p ∈ R.originalCCZForestSlots lam C past member, right (u p) = left p) →
    (∀ j, (R.originalCCZReplayBlock B hR j).place = (T.originalCCZReplayBlock D hT (e j)).place) →
    (∀ j n, n ∈ R.originalCCZTreeRest past j → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock B hR j).originalPacketPad (.inr (n,a)) B.keyDigits =
        (T.originalCCZReplayBlock D hT (e j)).originalPacketPad (.inr (n,a)) D.keyDigits) →
    (∀ j n, n ∈ R.originalCCZTreeRest past j → ∀ a : CCZPreparedAuxJob,
      (R.originalCCZReplayBlock B hR j).auxOriginalOrder gates reports B.keyDigits hSlots n a =
        (T.originalCCZReplayBlock D hT (e j)).auxOriginalOrder gates reports D.keyDigits hSlots n a) →
    R.originalCCZForestPureKet B hR past member gates reports hSlots clear left order fresh retired blank =
      T.originalCCZForestPureKet D hT past (member ∘ e.symm) gates reports hSlots (clear ∘ e.symm)
        right order fresh (retired ∘ e.symm) blank := by
  intro hj e u hKeys hPlace hSupply hOrders
  funext x
  unfold originalCCZForestPureKet
  apply congrArg₂ (· * ·)
  · rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hm : (member ∘ e.symm) (e j) = member j := congrArg member (e.symm_apply_apply j)
    have hc : (clear ∘ e.symm) (e j) = clear j := congrArg clear (e.symm_apply_apply j)
    have hr : (retired ∘ e.symm) (e j) = retired j := congrArg retired (e.symm_apply_apply j)
    rw [hr]
    apply congrArg (· * retired j x)
    let P := R.originalCCZReplayBlock B hR j
    let Q := T.originalCCZReplayBlock D hT (e j)
    have hpq : P.π = Q.π := hπB
    have hDone : T.originalCCZTreePrefix past (e j) = R.originalCCZTreePrefix past j := rfl
    have hFuture : T.originalCCZTreeRest past (e j) = R.originalCCZTreeRest past j := rfl
    let L := R.originalCCZForestPaddedColumns member clear left j
    let M := T.originalCCZForestPaddedColumns (member ∘ e.symm) (clear ∘ e.symm) right (e j)
    have hLive (a : MagicSource depth) (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix past j)) : L a = M a := by
      unfold L M originalCCZForestPaddedColumns
      rw [hπ,hm,hc]
      apply congrArg (fun k => originalPaddedChildColumn T.π k (clear j a))
      funext r
      exact (hKeys (.inl (j,a.packet (member j) r)) (Or.inl ⟨a,ha,r,rfl⟩)).symm
    have h := P.originalArbitraryFrontier_eq_of_physical Q (hPlace j) hpq gates reports B.keyDigits D.keyDigits hSlots
      (member j) (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j) L M 1 1 hLive (hSupply j) (hOrders j)
    change P.originalArbitraryFrontier _ _ _ _ _ L _ _ 1 1 x =
      Q.originalArbitraryFrontier _ _ _ _ _ M _ _ 1 1 x
    rw [hm,hDone,hFuture]
    exact congrFun h x
  · apply congrArg (· * blank x)
    unfold originalCCZForestFreshKet
    rw [hπ]
    refine Finset.prod_congr rfl fun g _ => ?_
    apply congrArg (fun k => originalTargetFreshCipher T.π order g k _)
    funext r
    exact (hKeys (.inr (originalTargetFreshGroupEquiv lam C ⟨g,r⟩)) trivial).symm

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
