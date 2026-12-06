import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestClearProduct
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Member := R.Roots → CCZPublicMembers depth
private abbrev Clear := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev PadTable (lam : ℕ) (C : TargetCircuit) := R.OriginalCCZForestSlot lam C → Pad (Positions v)
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

/-- Pad each of the currently live original source columns at its actual
recorded three packet addresses. -/
noncomputable def originalCCZForestPaddedColumns (member : R.Member) (clear : R.Clear) (pad : R.PadTable lam C) :
    R.Clear := fun j a =>
  originalPaddedChildColumn R.π (fun r => pad (.inl (j,a.packet (member j) r))) (clear j a)

/-- The actual unopened original target preparation product. -/
noncomputable def originalCCZForestFreshKet (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C) (pad : R.PadTable lam C) : QState ambient := fun x =>
  ∏ a : OriginalTargetFreshGroup lam C, originalTargetFreshCipher R.π order a
    (fun r => pad (.inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)))
    (fun r p => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv p))))

/-- The physical ket of one original tree at a forest boundary, before
multiplying its exact already retired report indicators. -/
noncomputable def originalCCZForestTreeKet (past : ℕ) (member : R.Member)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.PadTable lam C) (j : R.Roots) : QState ambient :=
  (R.originalCCZReplayBlock B hJobs j).originalArbitraryFrontier (member j) gates reports B.keyDigits hSlots
    (R.originalCCZForestPaddedColumns member clear pad j) (R.originalCCZTreePrefix past j)
    (R.originalCCZTreeRest past j) 1 1

/-- The old original spectator ket remains paired with the retained raw
reports and all currently living physical packets. -/
noncomputable def originalCCZForestPureKet (past : ℕ) (member : R.Member)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.PadTable lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C) (retired : R.Roots → QState ambient) (blank : QState ambient) : QState ambient := fun x =>
  (∏ i : R.Roots, R.originalCCZForestTreeKet B hJobs past member gates reports hSlots clear pad i x * retired i x) *
    (R.originalCCZForestFreshKet order fresh pad x * blank x)

/-- The outside of one tree contains the original fresh target packets,
every other tree's currently live and retired packets, and the same
unmeasured spectator. -/
noncomputable def originalCCZForestTreeExternalKet (past : ℕ) (member : R.Member)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.PadTable lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C) (retired : R.Roots → QState ambient) (blank : QState ambient)
    (j : R.Roots) : QState ambient := fun x =>
  (∏ i ∈ ({j}ᶜ : Finset R.Roots),
    R.originalCCZForestTreeKet B hJobs past member gates reports hSlots clear pad i x * retired i x) *
      (R.originalCCZForestFreshKet order fresh pad x * blank x)

theorem originalCCZForestPureKet_tree (past : ℕ) (member : R.Member)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.PadTable lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C) (retired : R.Roots → QState ambient) (blank : QState ambient)
    (j : R.Roots) :
    let P := R.originalCCZReplayBlock B hJobs j
    let ext := R.originalCCZForestTreeExternalKet B hJobs past member gates reports hSlots clear pad order fresh retired blank j
    R.originalCCZForestPureKet B hJobs past member gates reports hSlots clear pad order fresh retired blank =
      P.originalArbitraryFrontier (member j) gates reports B.keyDigits hSlots (R.originalCCZForestPaddedColumns member clear pad j)
        (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j) (retired j) ext := by
  intro P ext
  funext x
  unfold originalCCZForestPureKet
  rw [Fintype.prod_eq_mul_prod_compl j]
  simp only [ext,originalCCZForestTreeExternalKet,originalCCZForestTreeKet,originalArbitraryFrontier,Pi.one_apply,mul_one]
  ac_rfl

/-- All tree-exterior factors are unchanged under changes to the current
tree's original physical bank. -/
theorem originalCCZForestTreeExternalKet_away_of_disjoint
    (hDisjoint : ∀ i j : R.Roots, i ≠ j →
      Disjoint (Set.range (R.originalCCZReplayBlock B hJobs i).place)
        (Set.range (R.originalCCZReplayBlock B hJobs j).place)) (past : ℕ) (member : R.Member)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.PadTable lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (hRetired : ∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix past i) (retired i)) (j : R.Roots)
    (hBlank : SupportedAwayFrom (Set.range (R.originalCCZReplayBlock B hJobs j).place) blank) :
    SupportedAwayFrom (Set.range (R.originalCCZReplayBlock B hJobs j).place)
      (R.originalCCZForestTreeExternalKet B hJobs past member gates reports hSlots clear pad order fresh retired blank j) := by
  intro x y h
  unfold originalCCZForestTreeExternalKet
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := by simpa using hi
    let P := R.originalCCZReplayBlock B hJobs i
    have hTogether (a : Fin ambient) (ha : a ∈ Set.range P.place) : x a = y a :=
      h a (fun hj => Set.disjoint_left.mp (hDisjoint i j hne) ha hj)
    apply congrArg₂ (· * ·)
    · exact P.originalArbitraryFrontier_owned (member i) gates reports B.keyDigits hSlots
        (R.originalCCZForestPaddedColumns member clear pad i) (R.originalCCZTreePrefix past i) (R.originalCCZTreeRest past i) x y hTogether
    · apply hRetired i
      intro n hn p r hp
      exact hTogether _ ⟨(p,r),rfl⟩
  · rw [hBlank x y h]
    apply congrArg (· * blank y)
    unfold originalCCZForestFreshKet
    apply Finset.prod_congr rfl
    intro g _
    apply congrArg (originalTargetFreshCipher R.π order g _)
    funext r p
    apply congrArg packetBit
    exact h _ (fun hh => Set.disjoint_left.mp (hFresh j) ⟨_,rfl⟩ hh)

/-- All other original forest rows are supported outside this root's
physical bank. -/
theorem originalCCZForestTreeExternalKet_away
    (hRoster : B.roster = R.roster) (past : ℕ) (member : R.Member)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.PadTable lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ j : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs j).place))
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (hRetired : ∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix past i) (retired i)) (j : R.Roots)
    (hBlank : SupportedAwayFrom (Set.range (R.originalCCZReplayBlock B hJobs j).place) blank) :
    SupportedAwayFrom (Set.range (R.originalCCZReplayBlock B hJobs j).place)
      (R.originalCCZForestTreeExternalKet B hJobs past member gates reports hSlots clear pad order fresh retired blank j) :=
  R.originalCCZForestTreeExternalKet_away_of_disjoint B hJobs
    (fun _ _ hne => R.originalCCZReplayBlock_disjoint B hJobs hRoster hne)
    past member gates reports hSlots clear pad order fresh hFresh retired blank hRetired j hBlank

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
