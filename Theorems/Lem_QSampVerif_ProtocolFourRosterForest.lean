import Theorems.Lem_QSampVerif_ProtocolFourRosterReplay
import Theorems.Lem_QSampVerif_NativeFourForest
import Theorems.Lem_QSampVerif_ProtocolFourResourceCSS
import Theorems.Lem_QSampVerif_ProtocolSelectedJobSeparation

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → Word (jobs[j].resourceRows v) → ℂ

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

def originalWirePlacement : PreparedRosterAddress v depth jobs ↪ Fin ambient :=
  preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount

def originalLeafPads (j : Fin jobs.length) : ℕ → Word (jobs[j].resourceRows v) × Word (jobs[j].resourceRows v) :=
  terminalDistillationLeaves ((preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys
    R.rows R.fits R.keyCount j).distillationBank keys)

def originalJobSecret (j : Fin jobs.length) : Bool :=
  (secrets tapes)[j.val]'(by rw [secrets,List.length_map,← R.rows]; exact j.isLt)

def originalColumns : Columns v depth jobs := fun j l =>
  wordPadMatrix (R.originalLeafPads j l.val) *ᵥ jobs[j].plainResourceColumn v (R.originalJobSecret j) π

theorem originalJobPlacement (r : Fin (rounds jobs depth)) :
    fourForestJobPlacement R.originalWirePlacement (job r) (jobs[job r].realCopies_of_four depth (kind_four r)) =
      (R.leaves r).fourPlacement (R.leaves_length r) := by
  apply Function.Embedding.ext
  intro a
  change (R.leaves r).placement (_,a.2) = (R.leaves r).placement (_,a.2)
  exact congrArg ((R.leaves r).placement) (Prod.ext (Fin.ext rfl) rfl)

def project (r : Fin (rounds jobs depth)) (raw : Reports (jobs[job r].resourceRows v)) (ψ : QState ambient) : QState ambient :=
  nativeDistillationAccepted (jobs[job r].distillationOrientation v)
    ((node r).placement ((R.leaves r).fourPlacement (R.leaves_length r))) (R.decodedCheck r) (R.replayKeys r) raw [] ψ

def advance (r : Fin (rounds jobs depth)) (raw : Reports (jobs[job r].resourceRows v))
    (columns : Columns v depth jobs) : Columns v depth jobs :=
  let h := jobs[job r].realCopies_of_four depth (kind_four r)
  let updated := (node r).updateColumns (jobs[job r].distillationOrientation v) (R.decodedCheck r) (R.replayKeys r) raw
    (fun l => columns (job r) (Fin.cast h.symm l))
  Function.update columns (job r) (fun l => updated (Fin.cast h l))

/-- The actual raw report on the original roster changes exactly its own
job columns, and never changes preparation jobs at other indices. -/
theorem project_forest (r : Fin (rounds jobs depth)) (raw : Reports (jobs[job r].resourceRows v))
    (columns : Columns v depth jobs) (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    R.project r raw (fourForestState R.originalWirePlacement columns ref) =
      fourForestState R.originalWirePlacement (R.advance r raw columns) ref := by
  have h := (node r).acceptedForest R.originalWirePlacement (job r) (jobs[job r].realCopies_of_four depth (kind_four r))
    (jobs[job r].distillationOrientation v) (R.decodedCheck r) (R.replayKeys r) raw [] columns ref
  simpa only [R.originalJobPlacement r,project,advance] using h

theorem advance_other (r : Fin (rounds jobs depth)) (raw : Reports (jobs[job r].resourceRows v))
    (columns : Columns v depth jobs) (j : Fin jobs.length) (hj : j ≠ job r) : R.advance r raw columns j = columns j := by
  unfold advance
  exact Function.update_of_ne hj ..

/-- The actual original native node preserves the entire mass of the
selected preparation roster once its own earlier columns are the
chronological local replay. The other job and unused-wire amplitudes
are arbitrary and travel as the exact untouched reference. -/
theorem original_nodeMass (r : Fin (rounds jobs depth))
    (columns : Columns v depth jobs) (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ)
    (raw : FourTreeNode depth → Reports (jobs[job r].resourceRows v))
    {done future : List (FourTreeNode depth)} (hOrder : fourTreeNodeOrder depth = done ++ node r::future) :
    let j := job r
    let h := jobs[j].realCopies_of_four depth (kind_four r)
    (∀ l : Fin (4^depth), columns j (Fin.cast h.symm l) =
      fourTreeColumns (jobs[j].distillationOrientation v) (R.decodedCheck r) (R.originalLeafPads j) raw done
        (fun a => R.originalColumns j (Fin.cast h.symm a)) l) →
    let ψ := fourForestState R.originalWirePlacement columns ref
    (∑ a : Qubits (3*jobs[j].resourceRows v), bornWeight
      (R.project r ((distillationRawEquiv _).symm a) ψ)) = bornWeight ψ := by
  intro j h hCols ψ
  let L := fourForestJobPlacement R.originalWirePlacement j h
  let other := fourForestJobReference R.originalWirePlacement j h columns ref
  have hState : ψ = fourLeafBankState L (fun l => columns j (Fin.cast h.symm l)) other :=
    fourForestState_job R.originalWirePlacement j h columns ref
  have hPlacement : L = (R.leaves r).fourPlacement (R.leaves_length r) := R.originalJobPlacement r
  have hPhys := nativePreparationFourTree_nodeMass jobs[j] (kind_four r) v L
    (PreparationTreeKind.reportPerm v π) (R.originalJobSecret j) (R.originalLeafPads j) raw [] other hOrder
  have hPlain : flatTrapPermutation (PreparationTreeKind.reportPerm v π) = π := flatTrapPermutation_reportPerm v π
  have hInitial : (fun (l : Fin (4^depth)) => wordPadMatrix (R.originalLeafPads j l.val) *ᵥ
      jobs[j].plainResourceColumn v (R.originalJobSecret j) (flatTrapPermutation (PreparationTreeKind.reportPerm v π))) =
      (fun l => R.originalColumns j (Fin.cast h.symm l)) := by
    funext l
    rw [hPlain]
    rfl
  change (∑ a : Qubits (3*jobs[j].resourceRows v), bornWeight
    (nativeDistillationAccepted (jobs[j].distillationOrientation v) ((node r).placement L)
      (R.decodedCheck r) (R.replayKeys r) ((distillationRawEquiv _).symm a) []
      (fourLeafBankState L (fourTreeColumns (jobs[j].distillationOrientation v) (R.decodedCheck r) (R.originalLeafPads j)
        raw done _) other))) = bornWeight
      (fourLeafBankState L (fourTreeColumns (jobs[j].distillationOrientation v) (R.decodedCheck r) (R.originalLeafPads j)
        raw done _) other) at hPhys
  rw [hInitial,← show (fun l => columns j (Fin.cast h.symm l)) = _ from funext hCols,← hState] at hPhys
  unfold project
  rw [← hPlacement]
  exact hPhys

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
