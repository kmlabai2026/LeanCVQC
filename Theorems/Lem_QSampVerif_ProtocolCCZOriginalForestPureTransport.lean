import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureKet
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReplayLayout
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierCovariance

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity
open Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- Reading one actual accepted layout through two ledgers with the
same original geometry transports the pure forest ket exactly along
its physical root and packet names. -/
theorem originalCCZForestPureKet_transport
    {v d ambient lam past : ℕ} {C : TargetCircuit} (R T : NativeCCZRun v d ambient)
    (B : TargetAcceptedLayout v d ambient lam C)
    (hR : R.jobs = protocolPreparationJobs lam C) (hT : T.jobs = protocolPreparationJobs lam C)
    (geometry : R.SuffixGeometryOn T (past*cczDistillationNodeRounds))
    (member : Roots R → CCZPublicMembers d) (gates reports : ℕ)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (retired : Roots R → QState ambient) (blank : QState ambient) :
    let e := R.originalCCZRootIndexEquiv T (hR.trans hT.symm)
    let slot := R.originalCCZForestSlotTransport (lam := lam) (C := C) T (hR.trans hT.symm)
    R.originalCCZForestPureKet B hR past member gates reports slots clear pad order fresh retired blank =
      T.originalCCZForestPureKet B hT past (member ∘ e.symm) gates reports slots
        (clear ∘ e.symm) (pad ∘ slot.symm) order fresh (retired ∘ e.symm) blank := by
  intro e slot
  let memberT := member ∘ e.symm
  let clearT := clear ∘ e.symm
  let padT := pad ∘ slot.symm
  let retiredT := retired ∘ e.symm
  have hPad (a : R.OriginalCCZForestSlot lam C) : padT (slot a) = pad a := congrArg pad (slot.symm_apply_apply a)
  have hMember (j : Roots R) : memberT (e j) = member j := congrArg member (e.symm_apply_apply j)
  have hClear (j : Roots R) : clearT (e j) = clear j := congrArg clear (e.symm_apply_apply j)
  have hRetired (j : Roots R) : retiredT (e j) = retired j := congrArg retired (e.symm_apply_apply j)
  have hColumn (j : Roots R) :
      R.originalCCZForestPaddedColumns member clear pad j = T.originalCCZForestPaddedColumns memberT clearT padT (e j) := by
    funext a
    have hPacket : (fun r => padT (.inl (e j,a.packet (member j) r))) = fun r => pad (.inl (j,a.packet (member j) r)) :=
      funext (fun r => hPad (.inl (j,a.packet (member j) r)))
    unfold originalCCZForestPaddedColumns
    rw [hMember,hClear,hPacket,geometry.perm]
  have hTree (j : Roots R) :
      R.originalCCZForestTreeKet B hR past member gates reports slots clear pad j =
        T.originalCCZForestTreeKet B hT past memberT gates reports slots clearT padT (e j) := by
    let P := R.originalCCZReplayBlock B hR j
    let Q := T.originalCCZReplayBlock B hT (e j)
    obtain ⟨hPlace,hKeys,hOrder⟩ := R.originalCCZReplayBlock_sameLayout T B hR hT geometry gates reports slots j
    have hCode : P.π = Q.π := rfl
    have hPrefix : T.originalCCZTreePrefix past (e j) = R.originalCCZTreePrefix past j := rfl
    have hRest : T.originalCCZTreeRest past (e j) = R.originalCCZTreeRest past j := rfl
    unfold originalCCZForestTreeKet
    rw [hMember,hPrefix,hRest]
    exact P.originalArbitraryFrontier_eq_of_physical Q hPlace hCode gates reports B.keyDigits B.keyDigits slots
      (member j) (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j)
      (R.originalCCZForestPaddedColumns member clear pad j) (T.originalCCZForestPaddedColumns memberT clearT padT (e j))
      1 1 (fun a _ => congrFun (hColumn j) a) (fun n _ a => hKeys (.inr (n,a))) (fun n _ a => hOrder n a)
  have hFresh : R.originalCCZForestFreshKet order fresh pad = T.originalCCZForestFreshKet order fresh padT := by
    funext x
    unfold originalCCZForestFreshKet
    rw [geometry.perm]
    apply Finset.prod_congr rfl
    intro a _
    have he : (fun r => padT (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩))) =
        fun r => pad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)) :=
      funext (fun r => hPad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)))
    rw [he]
  funext x
  unfold originalCCZForestPureKet
  rw [hFresh]
  apply congrArg (· * (T.originalCCZForestFreshKet order fresh padT x * blank x))
  let f (j : Roots T) := T.originalCCZForestTreeKet B hT past memberT gates reports slots clearT padT j x * retiredT j x
  have hx (j : Roots R) : R.originalCCZForestTreeKet B hR past member gates reports slots clear pad j x * retired j x = f (e j) :=
    congrArg₂ (· * ·) (congrFun (hTree j) x) (congrFun (hRetired j).symm x)
  exact (Finset.prod_congr rfl (fun j _ => hx j)).trans (e.prod_comp f)


/-- Before any original node has been opened, only leaf columns are
live. The eventual public member choices therefore leave the starting
physical clear product unchanged. -/
theorem originalCCZForestPureKet_startMembers
    {v d ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v d ambient)
    (B : TargetAcceptedLayout v d ambient lam C) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (left right : Roots R → CCZPublicMembers d) (gates reports : ℕ)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (retired : Roots R → QState ambient) (blank : QState ambient) :
    R.originalCCZForestPureKet B hJobs 0 left gates reports slots clear pad order fresh retired blank =
      R.originalCCZForestPureKet B hJobs 0 right gates reports slots clear pad order fresh retired blank := by
  funext x
  unfold originalCCZForestPureKet
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (· * retired j x)
  unfold originalCCZForestTreeKet originalArbitraryFrontier
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro a ha
  cases a with
  | inl l => rfl
  | inr n =>
    have hz : R.originalCCZTreePrefix 0 j = [] := by simp [originalCCZTreePrefix]
    rw [hz,cczLiveSources_nil] at ha
    simpa using ha

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
