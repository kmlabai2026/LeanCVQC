import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourBank
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixGeometry

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode
open Distillation TriorthogonalCCZ CCZInjection CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

variable {v depth ambient lam : ℕ} {C : TargetCircuit}

/-- The original live CCZ tree places depend on the disclosed
preparation wires. Distinct authenticated pad words can occupy them. -/
theorem originalCCZRootPlaces_eq (L M : TargetAcceptedLayout v depth ambient lam C)
    (R T : NativeCCZRun v depth ambient)
    (hJobsR : R.jobs = protocolPreparationJobs lam C)
    (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hRosterR : L.roster = R.roster) (hRosterT : M.roster = T.roster) (hPlace : L.place = M.place)
    (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length) :
    (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place := by
  let P := R.rootAt ⟨i,hi⟩
  let Q := T.rootAt ⟨i,hj⟩
  have hList : R.jobs = T.jobs := hJobsR.trans hJobsT.symm
  have hPos : P.before.length = Q.before.length := by
    rw [P.prefixLength,Q.prefixLength]
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
      ((congrArg (fun jobs => (cczRootJobIndices jobs)[i]?) hList).trans (List.getElem?_eq_getElem hj)))
  have agree {before after before' after' : List PreparationTreeKind}
      (X : CCZGlobalPreparationLayout v depth ambient before after) (Y : CCZGlobalPreparationLayout v depth ambient before' after')
      (eX : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
      (eY : protocolPreparationJobs lam C = cczGlobalJobs depth before' after')
      (hBefore : before.length = before'.length) (hX : X.roster = L.roster) (hY : Y.roster = M.roster) :
      X.place = Y.place := by
    obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq (eX.symm.trans eY) hBefore
    let X' := L.originalCCZBlock eX
    let Y' := M.originalCCZBlock eY
    have hx : X.roster = X'.roster := hX.trans (L.originalCCZBlock_roster eX).symm
    have hy : Y.roster = Y'.roster := hY.trans (M.originalCCZBlock_roster eY).symm
    have hp : X'.place = Y'.place := by
      apply Function.Embedding.ext
      intro a
      exact (L.originalCCZBlock_place eX a).trans
        ((congrArg (fun e : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient =>
          e (eX.symm ▸ cczTreePreparedAddress v depth before after a)) hPlace).trans (M.originalCCZBlock_place eY a).symm)
    exact (X.place_eq_of_roster X' hx).trans (hp.trans (Y.place_eq_of_roster Y' hy).symm)
  exact agree P.layout Q.layout (hJobsR.symm.trans P.jobsEq) (hJobsT.symm.trans Q.jobsEq) hPos
    (P.rosterEq.trans hRosterR.symm) (Q.rosterEq.trans hRosterT.symm)

/-- Original CCZ suffix geometry is common for fixed disclosed
placement, original trap permutation and original selection order.
Private pad rows remain arbitrary. -/
theorem originalCCZSuffixGeometry_eq (L M : TargetAcceptedLayout v depth ambient lam C)
    (R T : NativeCCZRun v depth ambient)
    (hJobsR : R.jobs = protocolPreparationJobs lam C) (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hPermR : L.perm = flatTrapPermutation R.π) (hPermT : M.perm = flatTrapPermutation T.π)
    (hRosterR : L.roster = R.roster) (hRosterT : M.roster = T.roster)
    (hPlace : L.place = M.place) (hPerm : L.perm = M.perm) (hOrder : R.orders = T.orders) :
    R.SuffixGeometryEq T := by
  have hPiFlat := hPermR.symm.trans (hPerm.trans hPermT)
  have hPi : R.π = T.π := by
    apply Equiv.ext
    intro p
    have he := congrArg (fun q : Equiv.Perm (Fin (3*7^v)) => PreparationTreeKind.reportPerm v q p) hPiFlat
    simpa only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply] using he
  exact NativeCCZRun.SuffixGeometryEq.of_fullOrder (hJobsR.trans hJobsT.symm) hPi hOrder
    (L.originalCCZRootPlaces_eq M R T hJobsR hJobsT hRosterR hRosterT hPlace)

end

end QSampVerif.TargetAcceptedLayout
