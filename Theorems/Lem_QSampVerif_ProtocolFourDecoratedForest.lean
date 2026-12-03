import Theorems.Lem_QSampVerif_ProtocolFourRosterAllRoots
import Theorems.Lem_QSampVerif_ProtocolFourTerminalPath
import Theorems.Lem_QSampVerif_NativeFourForestLeaf

set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → Word (jobs[j].resourceRows v) → ℂ

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

def terminalJob (i : Fin (gadgetTerminalJobIndices jobs).length) : Fin jobs.length :=
  ⟨(gadgetTerminalJobIndices jobs)[i],(gadgetTerminalJobIndices_valid jobs _ (List.getElem_mem i.isLt)).1⟩

theorem terminalJob_kind (i : Fin (gadgetTerminalJobIndices jobs).length) : jobs[terminalJob i] = .cnotPair := by
  have h := (gadgetTerminalJobIndices_valid jobs (terminalJob i).val (List.getElem_mem i.isLt)).2
  rwa [List.getD_eq_getElem _ _ (terminalJob i).isLt] at h

def terminalJobRoot (i : Fin (gadgetTerminalJobIndices jobs).length) : Fin (jobs[terminalJob i].realCopies depth) :=
  ⟨0,by rw [jobs[terminalJob i].realCopies_of_four depth (by rw [terminalJob_kind]; decide)]; positivity⟩

private theorem castLeafWire {k k' : PreparationTreeKind} (h : k = k') {q m : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base m q plans) (a : 0 < L.selected.length)
    (b : 0 < (h ▸ L : PreparationLeafPlacement k' v base m q plans).selected.length)
    (x : Fin (k'.resourceRows v)) :
    (h ▸ L : PreparationLeafPlacement k' v base m q plans).wire ⟨0,b⟩ x =
      L.wire ⟨0,a⟩ (Fin.cast (congrArg (fun z => z.resourceRows v) h).symm x) := by
  cases h
  rfl

/-- The original terminal circuit uses the authorized job's first root
leaf, with the identical within-copy resource row order. -/
theorem gadgetPlace_eq_forestLeaf (i : Fin (gadgetTerminalJobIndices jobs).length) :
    let h := congrArg (fun z => z.resourceRows v) (terminalJob_kind i).symm
    R.gadgetPlace i = (finCongr h).toEmbedding.trans
      (fourForestLeaf R.originalWirePlacement (terminalJob i) (terminalJobRoot (depth := depth) i)) := by
  intro h
  let j := terminalJob i
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j
  have hCount : L.selected.length = jobs[j].realCopies depth :=
    preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j
  have hp : 0 < L.selected.length := hCount.symm ▸ (terminalJobRoot (depth := depth) i).isLt
  apply Function.Embedding.ext
  intro q
  change (terminalJob_kind i ▸ L : PreparationLeafPlacement .cnotPair v base ambient sourceRounds _).wire ⟨0,_⟩ q =
    L.wire ⟨0,hp⟩ (Fin.cast h q)
  exact castLeafWire (terminalJob_kind i) L hp _ q

def terminalPullback (v : ℕ) {n : ℕ} (h : PreparationTreeKind.cnotPair.resourceRows v = n) : Word n → Word n := by
  cases h
  exact (gadgetTerminalLayer v).pullback

private theorem terminalCircuit_reindex {n m : ℕ} (v : ℕ) (e : Fin n ↪ Fin m)
    (h : PreparationTreeKind.cnotPair.resourceRows v = n) (ψ : QState m) (x : Qubits m) :
    runLayered (gadgetTerminalCircuit v ((finCongr h).toEmbedding.trans e)) ψ x =
      ψ (Steane.replaceBits e x ((bitsEquiv n) (terminalPullback v h ((bitsEquiv n).symm (x ∘ e))))) := by
  cases h
  have he : (finCongr rfl).toEmbedding.trans e = e := Function.Embedding.ext fun _ => rfl
  rw [he]
  exact gadgetTerminalCircuit_run v e ψ x

def decorate (i : Fin (gadgetTerminalJobIndices jobs).length) (columns : Columns v depth jobs) : Columns v depth jobs :=
  let j := terminalJob i
  let root := terminalJobRoot (depth := depth) i
  let pull := terminalPullback v (congrArg (fun z => z.resourceRows v) (terminalJob_kind i).symm)
  Function.update columns j (Function.update (columns j) root (columns j root ∘ pull))

/-- A literal terminal decoration changes the surviving root column of
its original CNOT job, without acting on any other retained resource. -/
theorem terminalForestStep (i : Fin (gadgetTerminalJobIndices jobs).length) (hg : 2*(3*7^v) ≤ gates)
    (columns : Columns v depth jobs) (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    sharedEvalCoreStep (fourForestState R.originalWirePlacement columns ref) (R.gadgetSharedRecord i hg) =
      fourForestState R.originalWirePlacement (decorate i columns) ref := by
  rw [R.terminalCoreStep i hg]
  have hPlace := R.gadgetPlace_eq_forestLeaf i
  rw [hPlace]
  funext x
  rw [terminalCircuit_reindex]
  exact fourForestState_replaceLeaf R.originalWirePlacement (terminalJob i) (terminalJobRoot (depth := depth) i)
    columns ref _ x

def decorateRoster (columns : Columns v depth jobs) : Columns v depth jobs :=
  (List.finRange (gadgetTerminalJobIndices jobs).length).foldl (fun cols i => decorate i cols) columns

theorem terminalForestFold (hg : 2*(3*7^v) ≤ gates)
    (columns : Columns v depth jobs) (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep
      (fourForestState R.originalWirePlacement columns ref) =
      fourForestState R.originalWirePlacement (decorateRoster columns) ref := by
  let count := (gadgetTerminalJobIndices jobs).length
  have h (is : List (Fin count)) (cols : Columns v depth jobs) :
      (is.map fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep
        (fourForestState R.originalWirePlacement cols ref) =
        fourForestState R.originalWirePlacement (is.foldl (fun data i => decorate i data) cols) ref := by
    induction is generalizing cols with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons,List.foldl_cons,R.terminalForestStep i hg]
      exact ih _
  have hp := h (List.ofFn (id : Fin count → Fin count)) columns
  change _ = _ at hp
  simp only [List.map_ofFn,Function.comp_id] at hp
  exact hp

theorem decorateRoster_other (columns : Columns v depth jobs) (j : Fin jobs.length) (hj : jobs[j] ≠ .cnotPair) :
    decorateRoster columns j = columns j := by
  have h (is : List (Fin (gadgetTerminalJobIndices jobs).length)) (cols : Columns v depth jobs) :
      (is.foldl (fun data i => decorate i data) cols) j = cols j := by
    induction is generalizing cols with
    | nil => rfl
    | cons i rest ih =>
      have hOther : j ≠ terminalJob i := by
        intro he
        exact hj ((congrArg (fun k : Fin jobs.length => jobs[k]) he).trans (terminalJob_kind i))
      rw [List.foldl_cons,ih]
      exact Function.update_of_ne hOther ..
  exact h _ columns

private theorem terminalJob_injective (jobs : List PreparationTreeKind) :
    Function.Injective (terminalJob (jobs := jobs)) := by
  intro i j he
  have hn : (gadgetTerminalJobIndices jobs).Nodup := (List.nodup_range).filter _
  exact List.nodup_iff_injective_getElem.1 hn (congrArg Fin.val he)

private theorem fold_decorate_other (i : Fin (gadgetTerminalJobIndices jobs).length)
    (is : List (Fin (gadgetTerminalJobIndices jobs).length)) (hi : i ∉ is) (columns : Columns v depth jobs) :
    (is.foldl (fun data j => decorate j data) columns) (terminalJob i) = columns (terminalJob i) := by
  induction is generalizing columns with
  | nil => rfl
  | cons j rest ih =>
    have hOther : terminalJob i ≠ terminalJob j := fun h => hi (List.mem_cons.mpr (Or.inl (terminalJob_injective jobs h)))
    have hRest : i ∉ rest := fun hm => hi (List.mem_cons_of_mem _ hm)
    rw [List.foldl_cons,ih hRest]
    exact Function.update_of_ne hOther ..

/-- Each preceding or following decoration addresses a different
original job. The chosen root column therefore undergoes its two
prescribed terminal CNOTs exactly once. -/
theorem decorateRoster_root (columns : Columns v depth jobs) (i : Fin (gadgetTerminalJobIndices jobs).length) :
    decorateRoster columns (terminalJob i) (terminalJobRoot (depth := depth) i) =
      columns (terminalJob i) (terminalJobRoot (depth := depth) i) ∘
        terminalPullback v (congrArg (fun z => z.resourceRows v) (terminalJob_kind i).symm) := by
  let all := List.finRange (gadgetTerminalJobIndices jobs).length
  have hi : i ∈ all := by simp [all]
  obtain ⟨prior,later,hSplit⟩ := List.mem_iff_append.mp hi
  have hn := List.nodup_finRange (gadgetTerminalJobIndices jobs).length
  change all.Nodup at hn
  rw [hSplit] at hn
  have hAfter : i ∉ later := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have hPrior : i ∉ prior := fun h => (List.nodup_append.mp hn).2.2 i h i List.mem_cons_self rfl
  change (all.foldl (fun data j => decorate j data) columns) (terminalJob i) (terminalJobRoot (depth := depth) i) = _
  rw [hSplit,List.foldl_append,List.foldl_cons,fold_decorate_other i later hAfter]
  let early := prior.foldl (fun data j => decorate j data) columns
  have hLocal : decorate i early (terminalJob i) (terminalJobRoot (depth := depth) i) =
      early (terminalJob i) (terminalJobRoot (depth := depth) i) ∘
        terminalPullback v (congrArg (fun z => z.resourceRows v) (terminalJob_kind i).symm) := by
    unfold decorate
    rw [Function.update_self,Function.update_self]
  rw [hLocal]
  change (prior.foldl (fun data j => decorate j data) columns) (terminalJob i) (terminalJobRoot (depth := depth) i) ∘ _ = _
  rw [fold_decorate_other i prior hPrior]

/-- The combined physical Four and terminal projectors produce the
original authenticated forest with exactly its gadget roots decorated. -/
theorem strict_decorated_output (raw : R.StrictReportArray) (hg : 2*(3*7^v) ≤ gates)
    (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    let afterFour := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
    ∃ hist : ∀ j : Fin jobs.length, FourTreeNode depth → Fin 3 → Word (jobs[j].resourceRows v),
      (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep afterFour =
        fourForestState R.originalWirePlacement (decorateRoster (R.columnsThrough hist (rounds jobs depth))) ref := by
  intro ψ afterFour
  obtain ⟨hist,hh⟩ := R.strict_physical_output raw ref
  refine ⟨hist,?_⟩
  change afterFour = _ at hh
  rw [hh,R.terminalForestFold]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
