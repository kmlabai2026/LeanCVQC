import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestMonotone
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadSlots
import Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedContinuation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev RetiredReports (v : ℕ) :=
  Use v × Tail v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v

/-- Every retired original report remains outside every later live
forest packet, including the unopened target preparation coordinates. -/
theorem originalCCZForestPastRetired_off
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (past : ℕ) (hPast : past ≤ R.nodes) (member : R.Members) (j : R.Roots)
    (node : CCZTreeNode depth) (hn : node ∈ R.originalCCZTreePrefix past j) :
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C past member)
    ∀ p ∈ node.retiredNodePackets (member j), ∀ u, (R.originalCCZReplayBlock B hJobs j).place (p,u) ∉ Set.range all := by
  intro geom all p hp u h
  have hn' := (R.mem_originalCCZTreePrefix past j node).mp hn
  have hm := R.originalCCZForestSlots_antitone (lam := lam) (C := C) member (Nat.succ_le_of_lt hn') hPast
  have hPlace := R.originalCCZForestPlaceOn_mono geom hm
  exact (R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh member j node).2 p hp u (hPlace h)

/-- Package the exact old spectator and every previously retired
original report into the physical complement of the current cut. -/
noncomputable def originalCCZForestExterior {roles : ℕ} (all : Placed v roles ambient)
    (retired : R.Roots → QState ambient) (blank : QState ambient) : AmbientPacketReference all → ℂ :=
  fun a =>
    let x := (ambientPacketBasis all).symm (0,a)
    (∏ i : R.Roots, retired i x) * blank x

theorem originalCCZForestExterior_at
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (past : ℕ) (hPast : past ≤ R.nodes) (member : R.Members)
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (hRetired : ∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix past i) (retired i)) :
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C past member)
    SupportedAwayFrom (Set.range all) blank → ∀ x : Qubits ambient,
      R.originalCCZForestExterior all retired blank (ambientPacketBasis all x).2 = (∏ i : R.Roots, retired i x) * blank x := by
  intro geom all hBlank x
  let y := (ambientPacketBasis all).symm (0,(ambientPacketBasis all x).2)
  have hWrite (a : Fin ambient) (ha : a ∉ Set.range all) : y a = x a :=
    originalPlacedBankOutside_fill all x a ha
  change (∏ i : R.Roots, retired i y) * blank y = _
  rw [hBlank y x hWrite]
  apply congrArg (· * blank x)
  apply Finset.prod_congr rfl
  intro j _
  apply hRetired j
  intro node hn p u hp
  exact hWrite _ (R.originalCCZForestPastRetired_off B hJobs hRoster fresh hFresh past hPast member j node hn p hp u)

/-- Store the actual removed packets' report by updating only the current
tree's retired factor. This is the same exterior used by the per-row reference. -/
theorem originalCCZForestExterior_retire
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth) (raw : RetiredReports v)
    (retired : R.Roots → QState ambient) (blank : QState ambient) :
    let past := (R.literalForestNodeEquiv (j,node)).val
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C past member)
    let next := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (past+1) member)
    let P := R.originalCCZReplayBlock B hJobs j
    let E := P.originalNodeRetiredParentPlacement node (member j) split tr
    let retired' := Function.update retired j (fun x => if (E x).2 = raw then retired j x else 0)
    (∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix past i) (retired i)) →
    SupportedAwayFrom (Set.range all) blank →
    (∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix (past+1) i) (retired' i)) ∧
    P.originalCCZPlacedNextOutsideColumn node (member j) split tr all next raw (R.originalCCZForestExterior all retired blank) =
      R.originalCCZForestExterior next retired' blank := by
  intro past geom all next P E retired' hRet hBlank
  constructor
  · intro i
    by_cases hi : i = j
    · subst i
      rw [(R.originalCCZTreePrefix_next node (j := j)).2]
      intro x y h
      have h1 : (E x).2 = (E y).2 :=
        P.originalNodeRetiredParentPlacement_reports_congr node (member j) split tr
          (h node (List.mem_append_right _ List.mem_cons_self))
      have h2 : retired j x = retired j y := hRet j x y fun n hn => h n (List.mem_append_left _ hn)
      simp only [retired',Function.update_self,h1,h2]
    · rw [R.originalCCZTreePrefix_other hi node]
      simpa only [retired',Function.update_of_ne hi] using hRet i
  · funext a
    let x := (ambientPacketBasis next).symm (0,a)
    have hp : past ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt.le
    have h := R.originalCCZForestExterior_at B hJobs hRoster fresh hFresh past hp member retired blank hRet hBlank x
    change (if (E x).2 = raw then R.originalCCZForestExterior all retired blank (ambientPacketBasis all x).2 else 0) =
      (∏ i, retired' i x) * blank x
    rw [h,Fintype.prod_eq_mul_prod_compl j,Fintype.prod_eq_mul_prod_compl j]
    have hOld : (∏ i ∈ ({j}ᶜ : Finset R.Roots), retired' i x) = ∏ i ∈ ({j}ᶜ : Finset R.Roots), retired i x := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ j := by simpa using hi
      simp only [retired',Function.update_of_ne hne]
    rw [hOld]
    simp only [retired',Function.update_self]
    by_cases hx : (E x).2 = raw
    · simp only [hx,if_true]
    · simp only [hx,if_false,zero_mul]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
