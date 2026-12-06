import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCopyRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPauliSites

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 10000

namespace QSampVerif

open NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

private abbrev W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- On an original graph clock each copy retains a row at its own
addressed cut and a singleton coordinate elsewhere. The index is
independent of whether the actual copy is tested or retained. -/
def MBQCOriginalAddressedWord {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ) (j : ℕ) (i : I) : Type :=
  if owner j = some i then W m j else Unit

instance {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ) (j : ℕ) (i : I) :
    Fintype (MBQCOriginalAddressedWord owner m j i) := by
  unfold MBQCOriginalAddressedWord
  split <;> infer_instance

/-- The original single-cut decoded record is stored only at the
addressed copy. All idle copies carry the same singleton record. -/
def mbqcOriginalAddressedWord_split {I : Type} (owner : ℕ → Option I)
    (m : ℕ → ℕ) (j : ℕ) (i : I) (hi : owner j = some i) :
    W m j ≃ ∀ v, MBQCOriginalAddressedWord owner m j v :=
  let B := MBQCOriginalAddressedWord owner m j
  let E : B i = W m j := if_pos hi
  let F (s : {v : I // v ≠ i}) : B s.val = Unit := if_neg (fun h => s.property (Option.some.inj (h.symm.trans hi)))
  let _idle : Unique (∀ s : {v : I // v ≠ i}, B s.val) := {
    default := fun s => (F s).symm ▸ ()
    uniq := fun _ => funext fun s => (Equiv.cast (F s)).injective (Subsingleton.elim _ _) }
  ((Equiv.prodUnique (W m j) (∀ s : {v : I // v ≠ i}, B s.val)).symm.trans
    ((Equiv.cast E.symm).prodCongr (Equiv.refl _))).trans (Equiv.piSplitAt i B).symm

theorem mbqcOriginalAddressedWord_split_focus {I : Type} (owner : ℕ → Option I)
    (m : ℕ → ℕ) (j : ℕ) (i : I) (hi : owner j = some i) (d : W m j) :
    (mbqcOriginalAddressedWord_split owner m j i hi d) i =
      (Equiv.cast (show MBQCOriginalAddressedWord owner m j i = W m j from if_pos hi).symm) d := by
  unfold mbqcOriginalAddressedWord_split
  change (((Equiv.piSplitAt i (MBQCOriginalAddressedWord owner m j)).symm (_, _)) i) = _
  exact congrArg Prod.fst ((Equiv.piSplitAt i (MBQCOriginalAddressedWord owner m j)).apply_symm_apply _)

/-- A complete original decoded word reindexes bijectively into the
individual recorded copies. The active copy map and all widths are
public physical data, and every idle slot is a singleton. -/
def mbqcOriginalAddressedRecords {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ) :
    (k h : ℕ) → (∀ j, k ≤ j → j < k+h → ∃ i, owner j = some i) →
      MBQCOriginalDecodedWords m k h ≃ ∀ i, MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h
  | _,0,_ => Equiv.ofUnique Unit (I → Unit)
  | k,h+1,hOwner =>
    let i := Classical.choose (hOwner k le_rfl (by omega))
    let hi := Classical.choose_spec (hOwner k le_rfl (by omega))
    ((mbqcOriginalAddressedWord_split owner m k i hi).prodCongr
      (mbqcOriginalAddressedRecords owner m (k+1) h (fun j hj hJ => hOwner j (by omega) (by omega)))).trans
        (Equiv.arrowProdEquivProdArrow I _ _).symm

/-- The original compiler's addressed copy is used at every graph
clock, before any choice-specific terminal processing. -/
def mbqcOriginalGraphRecordOwner (plans : List MBQCCopyPlan) (k : ℕ) : Option (Fin plans.length) :=
  if hk : k < mbqcPlanEdgeRounds plans then some (mbqcOriginalEdgeCopy plans hk) else none

theorem mbqcOriginalGraphRecordOwner_of_lt (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) :
    mbqcOriginalGraphRecordOwner plans k = some (mbqcOriginalEdgeCopy plans hk) := by
  simp only [mbqcOriginalGraphRecordOwner,dif_pos hk]

/-- The actual original roster's complete measured word has precisely
one independent record for each measured copy, in its chronological
coordinates. This depends only on the public original geometry. -/
def mbqcOriginalRosterAddressedRecords (plans : List MBQCCopyPlan) :
    MBQCOriginalDecodedWords (mbqcOriginalRosterGraphWidth plans) 0 (mbqcPlanEdgeRounds plans) ≃
      ∀ i, MBQCOriginalCopyChoices (fun j =>
        MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner plans) (mbqcOriginalRosterGraphWidth plans) j i)
        0 (mbqcPlanEdgeRounds plans) :=
  mbqcOriginalAddressedRecords (mbqcOriginalGraphRecordOwner plans) (mbqcOriginalRosterGraphWidth plans)
    0 (mbqcPlanEdgeRounds plans) (fun j _ hj => ⟨mbqcOriginalEdgeCopy plans (by omega),
      mbqcOriginalGraphRecordOwner_of_lt plans (by omega)⟩)

/-- Evaluate one addressed copy's complete recorded path on its own
coordinates, independently of every other copy's decoded word. -/
def mbqcOriginalAddressedRecordRun {I : Type} {X : ℕ → I → Type*}
    (owner : ℕ → Option I) (m : ℕ → ℕ)
    (step : ∀ j i, X j i → MBQCOriginalAddressedWord owner m j i → X (j+1) i) (i : I) :
    (k h : ℕ) → MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h →
      X k i → X (physicalReadPathEnd k h) i
  | _,0,_,u => u
  | k,h+1,(d,ds),u => mbqcOriginalAddressedRecordRun owner m step i (k+1) h ds (step k i u d)

/-- Read back one original copy's terminal state using the literal
global private clock. At each clock the private row goes to the
actual addressed copy. -/
def mbqcOriginalAddressedGlobalRun {I : Type} {X : ℕ → I → Type*}
    (owner : ℕ → Option I) (m : ℕ → ℕ)
    (step : ∀ j i, X j i → MBQCOriginalAddressedWord owner m j i → X (j+1) i) :
    (k h : ℕ) → (∀ j, k ≤ j → j < k+h → ∃ i, owner j = some i) →
      MBQCOriginalDecodedWords m k h → (∀ i, X k i) → ∀ i, X (physicalReadPathEnd k h) i
  | _,0,_,_,u => u
  | k,h+1,hOwner,(d,ds),u =>
    let p := hOwner k le_rfl (by omega)
    let d₀ := mbqcOriginalAddressedWord_split owner m k (Classical.choose p) (Classical.choose_spec p) d
    mbqcOriginalAddressedGlobalRun owner m step (k+1) h (fun j hj hJ => hOwner j (by omega) (by omega))
      ds (fun i => step k i (u i) (d₀ i))

/-- The global physical word produces exactly the product of local
copy histories on the independently reindexed private records. -/
theorem mbqcOriginalAddressedGlobalRun_record {I : Type} {X : ℕ → I → Type*}
    (owner : ℕ → Option I) (m : ℕ → ℕ)
    (step : ∀ j i, X j i → MBQCOriginalAddressedWord owner m j i → X (j+1) i)
    (k h : ℕ) (hOwner : ∀ j, k ≤ j → j < k+h → ∃ i, owner j = some i)
    (d : MBQCOriginalDecodedWords m k h) (u : ∀ i, X k i) (i : I) :
    mbqcOriginalAddressedGlobalRun owner m step k h hOwner d u i =
      mbqcOriginalAddressedRecordRun owner m step i k h (mbqcOriginalAddressedRecords owner m k h hOwner d i) (u i) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨d,ds⟩ := d
    exact ih (k+1) _ ds _

/-- A local recorded letter applies the original accepted decode check
only on the addressed copy, with the idle singleton always admitted. -/
def mbqcOriginalAddressedWordPass {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ)
    (accept : ∀ j, Finset (W m j)) (j : ℕ) (i : I) (d : MBQCOriginalAddressedWord owner m j i) : Prop :=
  if hi : owner j = some i then (Equiv.cast (show MBQCOriginalAddressedWord owner m j i = W m j from if_pos hi)) d ∈ accept j
  else True

theorem mbqcOriginalAddressedWord_split_pass {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ)
    (accept : ∀ j, Finset (W m j)) (j : ℕ) (i : I) (hi : owner j = some i) (d : W m j) :
    (∀ v, mbqcOriginalAddressedWordPass owner m accept j v (mbqcOriginalAddressedWord_split owner m j i hi d v)) ↔
      d ∈ accept j := by
  have hAt : mbqcOriginalAddressedWordPass owner m accept j i (mbqcOriginalAddressedWord_split owner m j i hi d i) ↔
      d ∈ accept j := by
    rw [mbqcOriginalAddressedWordPass,dif_pos hi,mbqcOriginalAddressedWord_split_focus]
    exact iff_of_eq (congrArg (fun x => x ∈ accept j) (Equiv.apply_symm_apply _ d))
  refine ⟨fun h => hAt.mp (h i),?_⟩
  intro h v
  by_cases hv : v = i
  · subst v
    exact hAt.mpr h
  · have hOff : ¬ owner j = some v := fun he => hv (Option.some.inj (he.symm.trans hi))
    simp only [mbqcOriginalAddressedWordPass,dif_neg hOff]

/-- All local original accepted checks kept in the same copy's private
record. Idle original clocks have singleton entries and no check. -/
def mbqcOriginalAddressedRecordPass {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ)
    (accept : ∀ j, Finset (W m j)) (i : I) :
    (k h : ℕ) → MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h → Prop
  | _,0,_ => True
  | k,h+1,(d,t) => mbqcOriginalAddressedWordPass owner m accept k i d ∧
      mbqcOriginalAddressedRecordPass owner m accept i (k+1) h t

/-- The exact full original private accept predicate is the product of
the local original private checks on the same reindexed raw data. -/
theorem mbqcOriginalAddressedRecords_pass {I : Type} (owner : ℕ → Option I) (m : ℕ → ℕ)
    (accept : ∀ j, Finset (W m j)) (k h : ℕ)
    (hOwner : ∀ j, k ≤ j → j < k+h → ∃ i, owner j = some i)
    (d : MBQCOriginalDecodedWords m k h) :
    (∀ i, mbqcOriginalAddressedRecordPass owner m accept i k h (mbqcOriginalAddressedRecords owner m k h hOwner d i)) ↔
      mbqcOriginalDecodedWordsPass m accept k h d := by
  induction h generalizing k with
  | zero =>
    simp only [mbqcOriginalAddressedRecordPass,mbqcOriginalDecodedWordsPass,implies_true]
  | succ h ih =>
    obtain ⟨d,ds⟩ := d
    let witness := hOwner k le_rfl (by omega)
    let own := fun j (hj : k+1 ≤ j) (hJ : j < k+1+h) => hOwner j (by omega) (by omega)
    change (∀ i, mbqcOriginalAddressedWordPass owner m accept k i
        (mbqcOriginalAddressedWord_split owner m k (Classical.choose witness) (Classical.choose_spec witness) d i) ∧
        mbqcOriginalAddressedRecordPass owner m accept i (k+1) h (mbqcOriginalAddressedRecords owner m (k+1) h own ds i)) ↔
      d ∈ accept k ∧ mbqcOriginalDecodedWordsPass m accept (k+1) h ds
    rw [forall_and,mbqcOriginalAddressedWord_split_pass,ih (k+1) own ds]

end

end QSampVerif
