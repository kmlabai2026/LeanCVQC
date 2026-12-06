import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestFamilyGeometry

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9250
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open CCZGlobalPreparationLayout NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v d ambient : ℕ}

private def orderAddress (R : NativeCCZRun v d ambient) (k : ℕ) (hk : k < R.horizon) (i : Fin 14) (g : Fin 3) : ℕ :=
  cczUseControlJob (firstNodeJob (R.rootAt (R.roundRoot k hk)).before (R.nodeAt k hk)) i g

private theorem orderAddress_sameJobs {R A : NativeCCZRun v d ambient} (h : R.jobs = A.jobs)
    (k : ℕ) (hr : k < R.horizon) (ha : k < A.horizon) (i : Fin 14) (g : Fin 3) :
    orderAddress R k hr i g = orderAddress A k ha i g := by
  let a := (cczDistillationRoundAddress d k).1
  let P := R.rootAt (R.roundRoot k hr)
  let Q := A.rootAt (A.roundRoot k ha)
  have hP : (cczRootJobIndices R.jobs)[a]? = some P.before.length :=
    (List.getElem?_eq_getElem (R.roundRoot k hr).isLt).trans (congrArg some P.prefixLength.symm)
  have hQ : (cczRootJobIndices A.jobs)[a]? = some Q.before.length :=
    (List.getElem?_eq_getElem (A.roundRoot k ha).isLt).trans (congrArg some Q.prefixLength.symm)
  have hp : P.before.length = Q.before.length := Option.some.inj
    (hP.symm.trans ((congrArg (fun jobs => (cczRootJobIndices jobs)[a]?) h).trans hQ))
  let key (beforeLength : ℕ) := cczUseControlJob
    (cczNodeRosterBase (beforeLength+cczEvaluationJobs.length) (cczTreeNodeOrdinal (R.nodeAt k hr)).val) i g
  exact congrArg key hp

/-- Two original runs sharing the same reference geometry agree on
all remaining Section 10 controls and physical placements. Earlier
consumed private order coins may vary independently. -/
theorem SuffixGeometryOn.pair {R A B : NativeCCZRun v d ambient} {start : ℕ}
    (hA : R.SuffixGeometryOn A start) (hB : R.SuffixGeometryOn B start) : A.SuffixGeometryOn B start := by
  refine ⟨hA.jobs.symm.trans hB.jobs,hA.perm.symm.trans hB.perm,?_,?_⟩
  · intro k hk hFrom i g
    have hr : k < R.horizon := hA.horizon.symm ▸ hk
    have hKey := orderAddress_sameJobs hA.jobs k hr hk i g
    have ha : R.orders.getD (orderAddress R k hr i g) false = A.orders.getD (orderAddress R k hr i g) false :=
      hA.orders k hr hFrom i g
    have hb : R.orders.getD (orderAddress R k hr i g) false = B.orders.getD (orderAddress R k hr i g) false :=
      hB.orders k hr hFrom i g
    let a (i : ℕ) := A.orders.getD i false
    let b (i : ℕ) := B.orders.getD i false
    exact (congrArg a hKey).symm.trans (ha.symm.trans (hb.trans (congrArg b hKey)))
  · intro i hi hj
    have hR : i < (cczRootJobIndices R.jobs).length := hA.jobs.symm ▸ hi
    exact (hA.place i hR hi).symm.trans (hB.place i hR hj)

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

/-- A common original chart supplies the actual pairwise continuing
geometry at every later raw clock of its independent pad family. -/
theorem HasGeometry.pair
    {v d ambient lam past : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str} {start gates reports : ℕ}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {R : NativeCCZRun v d ambient} {member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers d}
    {L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C}
    (h : L.HasGeometry) (p q : R.originalCCZForestSlots lam C past member → Pad (Positions v))
    (clock : ℕ) (hClock : past*cczDistillationNodeRounds ≤ clock) :
    (L.witness p).run.SuffixGeometryOn (L.witness q).run clock :=
  ((h p).pair (h q)).mono hClock

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
