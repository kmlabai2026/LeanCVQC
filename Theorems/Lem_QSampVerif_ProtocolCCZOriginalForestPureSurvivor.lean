import Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideBellRow
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureNext
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestExterior
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierQuantum
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSurvivingPads

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth
private abbrev Clear := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v

/-- The retained parent density emitted by the original decoder is
precisely the next global forest ket in the original packet placement.
Its ciphertext operator and retired word agree with the reference charge. -/
theorem originalCCZForestPureKet_survivor {n : ℕ}
    (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (clear : R.Clear) (old new : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (parent : RegisterBasis v 3 → ℂ) (key : RegisterKeys v 3)
    (hPad : ∀ p ∈ R.OriginalCCZForestOutside (lam := lam) (C := C) member j node, new p = old p)
    (hParent : ∀ r, new (.inl (j,node.retainedPacket (member j) r)) = key r)
    (records : Use v) (tailReport : Tail v) (i : Inactive v) (l : SyndromeRetiredBank v) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let column := R.originalCCZForestPaddedColumns member clear old j
    let next := Function.update clear j (Function.update (clear j) (.inr node) parent)
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear old order fresh retired blank j
    let kept := originalPaddedChildColumn R.π key parent
    let raw := (records,tailReport,i,l)
    let E := P.originalNodeRetiredParentPlacement node (member j) split tr
    let retired' := Function.update retired j (fun x => if (E x).2 = raw then retired j x else 0)
    ∀ Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node (member j)) ℂ,
    P.originalNodeFrontierParentRow node (member j) gates reports B.keyDigits hSlots split tr records tailReport Q i l
      kept column done tail (retired j) ext =
      ∑ a : Alt v, amplitudeDensity
        (P.originalNodeFrontierAmbientOperator node (member j) split tr records tailReport Q i l a *ᵥ
          R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next new order fresh retired' blank) := by
  intro k P column next done tail ext kept raw E retired' Q
  let current := R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next new order fresh retired blank
  let after := R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next new order fresh retired' blank
  have hRow : current = P.originalArbitraryFrontier (member j) gates reports B.keyDigits hSlots
      (Function.update column (.inr node) kept) (done ++ [node]) tail (retired j) ext :=
    R.originalCCZForestPureKet_next_tree B hJobs member j node gates reports hSlots clear old new order fresh retired blank
      parent key hPad hParent
  have hFilter (x : Qubits ambient) : after x = if (E x).2 = raw then current x else 0 := by
    change (∏ g : R.Roots, _ * retired' g x) * _ = _
    unfold current originalCCZForestPureKet
    rw [Fintype.prod_eq_mul_prod_compl j,Fintype.prod_eq_mul_prod_compl j]
    have hOther : (∏ g ∈ ({j}ᶜ : Finset R.Roots),
        R.originalCCZForestTreeKet B hJobs (k+1) member gates reports hSlots next new g x * retired' g x) =
        ∏ g ∈ ({j}ᶜ : Finset R.Roots),
          R.originalCCZForestTreeKet B hJobs (k+1) member gates reports hSlots next new g x * retired g x := by
      apply Finset.prod_congr rfl
      intro g hg
      have hne : g ≠ j := by simpa using hg
      simp only [retired',Function.update_of_ne hne]
    rw [hOther]
    simp only [retired',Function.update_self]
    by_cases hx : (E x).2 = raw
    · simp only [hx,if_true]
    · simp only [hx,if_false,mul_zero,zero_mul]
  unfold originalNodeFrontierParentRow
  dsimp only
  rw [← hRow]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg amplitudeDensity
  unfold originalNodeFrontierAmbientOperator
  dsimp only
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  apply congrArg (_ *ᵥ ·)
  ext x
  simp only [originalNodeRetiredParentInactiveDiagonal,Matrix.mulVec_diagonal]
  change (if (E x).2 = raw then _ else 0) * current x = (if (E x).2 = raw then _ else 0) * after x
  rw [hFilter]
  by_cases hx : (E x).2 = raw
  · simp only [hx,if_true]
  · simp only [hx,if_false,zero_mul]

/-- The actual next pure forest ket reinstalls a clear parent on
the fixed public ciphertext chart, even as outside pad records vary. -/
theorem originalCCZForestPureKet_outsideSurvivor {n : ℕ} {before after : List PreparationTreeKind}
    (L : CCZGlobalPreparationLayout v depth ambient before after)
    (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (hPlace : (R.originalCCZReplayBlock B hJobs j).place = L.place)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (clear : R.Clear) (old new : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (parent : RegisterBasis v 3 → ℂ) (key : RegisterKeys v 3)
    (hPad : ∀ p ∈ R.OriginalCCZForestOutside (lam := lam) (C := C) member j node, new p = old p)
    (hParent : ∀ r, new (.inl (j,node.retainedPacket (member j) r)) = key r)
    (records : Use v) (tailReport : Tail v) (i : Inactive v) (l : SyndromeRetiredBank v) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let column := R.originalCCZForestPaddedColumns member clear old j
    let next := Function.update clear j (Function.update (clear j) (.inr node) parent)
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear old order fresh retired blank j
    let kept := originalPaddedChildColumn R.π key parent
    let raw := (records,tailReport,i,l)
    let _E := L.originalNodeRetiredParentPlacement node (member j) split tr
    let retired' := R.originalCCZForestRetiredUpdate member j node L split tr retired raw
    let out := P.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots column done tail node (retired j) ext
    P.TreeResidueSupported (member j) done (retired j) →
    ∀ Q : Matrix (Qubits n) (L.OriginalDecoderRetainedBasis node (member j)) ℂ,
    L.originalNodeOutsideParentRow node (member j) split tr records tailReport Q i l kept out =
      ∑ a : Alt v, amplitudeDensity
        (L.originalNodeFrontierAmbientOperator node (member j) split tr records tailReport Q i l a *ᵥ
          R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next new order fresh retired' blank) := by
  intro k P column next done tail ext kept raw E retired' out hRet Q
  let current := R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next new order fresh retired blank
  let after := R.originalCCZForestPureKet B hJobs (k+1) member gates reports hSlots next new order fresh retired' blank
  have hRow : current = P.originalArbitraryFrontier (member j) gates reports B.keyDigits hSlots
      (Function.update column (.inr node) kept) (done ++ [node]) tail (retired j) ext :=
    R.originalCCZForestPureKet_next_tree B hJobs member j node gates reports hSlots clear old new order fresh retired blank
      parent key hPad hParent
  have hFilter (x : Qubits ambient) : after x = if (E x).2 = raw then current x else 0 := by
    change (∏ g : R.Roots, _ * retired' g x) * _ = _
    unfold current originalCCZForestPureKet
    rw [Fintype.prod_eq_mul_prod_compl j,Fintype.prod_eq_mul_prod_compl j]
    have hOther : (∏ g ∈ ({j}ᶜ : Finset R.Roots),
        R.originalCCZForestTreeKet B hJobs (k+1) member gates reports hSlots next new g x * retired' g x) =
        ∏ g ∈ ({j}ᶜ : Finset R.Roots),
          R.originalCCZForestTreeKet B hJobs (k+1) member gates reports hSlots next new g x * retired g x := by
      apply Finset.prod_congr rfl
      intro g hg
      have hne : g ≠ j := by simpa using hg
      simp only [retired',originalCCZForestRetiredUpdate,Function.update_of_ne hne]
    rw [hOther]
    simp only [retired',originalCCZForestRetiredUpdate,Function.update_self]
    by_cases hx : ((L.originalNodeRetiredParentPlacement node (member j) split tr) x).2 = raw
    · have h : (E x).2 = raw := hx
      simp only [hx,h,if_true]
    · have h : (E x).2 ≠ raw := hx
      simp only [hx,h,if_false,mul_zero,zero_mul]
  have hAdvance := (P.originalArbitraryFrontier_advance (member j) gates reports B.keyDigits hSlots column kept
    (R.originalCCZTreePrefix_next node (j := j)).1 (retired j) (fun _ => 1) ext hRet (fun _ _ _ => rfl)).2
  have hState : (fun x : Qubits ambient => kept (fun r => L.decoderPacketReport x (node.retainedPacket (member j) r)) * out x) =
      current := by
    funext x
    have hRead (p : CCZTreePacket depth) : P.decoderPacketReport x p = L.decoderPacketReport x p := by
      unfold decoderPacketReport
      rw [hPlace]
    have h := hAdvance x
    change _ = _ at h
    simp only [one_mul,hRead] at h
    rw [hRow]
    exact h.symm
  unfold originalNodeOutsideParentRow
  dsimp only
  rw [hState]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg amplitudeDensity
  unfold originalNodeFrontierAmbientOperator
  dsimp only
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  apply congrArg (_ *ᵥ ·)
  ext x
  simp only [originalNodeRetiredParentInactiveDiagonal,Matrix.mulVec_diagonal]
  change (if (E x).2 = raw then _ else 0) * current x = (if (E x).2 = raw then _ else 0) * after x
  rw [hFilter]
  by_cases hx : (E x).2 = raw
  · simp only [hx,if_true]
  · simp only [hx,if_false,zero_mul]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
