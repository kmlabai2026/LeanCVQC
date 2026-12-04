import Theorems.Lem_QSampVerif_NativePreparedFlag

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity NativePacket Turing BoundedStackExecution E261Clock

abbrev programFlagWidth (tape work cap : ℕ) := (tape+work)+(3+(2*cap+2))

/-- Append the comparison workspace after the original tape and the
bounded computation, so the flag leaves the full source state available. -/
def appendedProgramFlagProgram (tape work cap : ℕ) : ProgramLayout (programFlagWidth tape work cap) tape work where
  source := (coreWire tape work).trans (coreWire _ _)
  work := (packetWire tape work).trans (coreWire _ _)
  disjoint i j h := by
    have hv := congrArg Fin.val h
    change i.val = tape + j.val at hv
    omega

def appendedProgramFlagLayout {tape work cap : ℕ} (out : Fin (2*cap) ↪ Fin work) (goal : Str) :
    NativeLiteralMatch.Layout (programFlagWidth tape work cap) := by
  let P := appendedProgramFlagProgram tape work cap
  let auxiliary := packetWire (tape+work) (3+(2*cap+2))
  let first := (coreWire 3 (2*cap+2)).trans auxiliary
  let tail := (packetWire 3 (2*cap+2)).trans auxiliary
  let pattern := List.ofFn (fun j => (P.work (out j),paddedBank cap goal j))
  let target := first 0
  let zero := first 1
  let borrow := first 2
  have hLen : ((pattern ++ [(target,true)]).length + 1) = 2*cap+2 := by simp [pattern]
  let flags := (finCongr hLen).toEmbedding.trans tail
  have hFlag (j : _) : tape+work+3 ≤ (flags j).val := by
    change tape+work+3 ≤ tape+work+(3+j.val)
    omega
  have hWork (j : Fin work) : (P.work j).val < tape+work := by
    change tape+j.val < tape+work
    omega
  have hPattern (a : Fin (programFlagWidth tape work cap) × Bool) (ha : a ∈ pattern) : a.1.val < tape+work := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hWork (out j)
  have hPattern' (a : Fin (programFlagWidth tape work cap) × Bool) (ha : a ∈ pattern ++ [(target,true)]) :
      a.1.val ≤ tape+work := by
    rcases List.mem_append.mp ha with h | h
    · exact (hPattern a h).le
    · obtain rfl := List.mem_singleton.mp h
      change tape+work+0 ≤ tape+work
      omega
  have hTarget : target.val = tape+work := by change tape+work+0 = tape+work; omega
  have hZero : zero.val = tape+work+1 := rfl
  have hBorrow : borrow.val = tape+work+2 := rfl
  refine { pattern := pattern, target := target, zero := zero, borrow := borrow, flags := flags
           zero_ne_borrow := ?_, flags_ne_zero := ?_, flags_ne_borrow := ?_, data_ne_zero := ?_,
           data_ne_borrow := ?_, data_ne_flags := ?_, pattern_ne_target := ?_ }
  · intro e
    have hv := congrArg Fin.val e
    omega
  · intro j e
    have hv := congrArg Fin.val e
    have hj := hFlag j
    omega
  · intro j e
    have hv := congrArg Fin.val e
    have hj := hFlag j
    omega
  · intro a ha e
    have hv := congrArg Fin.val e
    have h := hPattern' a ha
    omega
  · intro a ha e
    have hv := congrArg Fin.val e
    have h := hPattern' a ha
    omega
  · intro a ha j e
    have hv := congrArg Fin.val e
    have h := hPattern' a ha
    have hj := hFlag j
    omega
  · intro a ha e
    have hv := congrArg Fin.val e
    have h := hPattern a ha
    omega

theorem appendedProgramFlag_pattern {tape work cap : ℕ} (out : Fin (2*cap) ↪ Fin work) (goal : Str) :
    (appendedProgramFlagLayout (tape := tape) out goal).pattern = List.ofFn
      (fun j => ((appendedProgramFlagProgram tape work cap).work (out j),paddedBank cap goal j)) := rfl

theorem appendedProgramFlag_off {tape work cap : ℕ} (out : Fin (2*cap) ↪ Fin work) (goal : Str) :
    let P := appendedProgramFlagProgram tape work cap
    let F := appendedProgramFlagLayout (tape := tape) out goal
    F.zero ∉ Set.range P.work ∧ (∀ j, F.flags j ∉ Set.range P.work) ∧ F.target ∉ Set.range P.work ∧
    F.zero ∉ Set.range P.source ∧ (∀ j, F.flags j ∉ Set.range P.source) ∧ F.target ∉ Set.range P.source := by
  intro P F
  have hBelowWork (j : Fin work) : (P.work j).val < tape+work := by
    change tape+j.val < tape+work
    omega
  have hBelowTape (j : Fin tape) : (P.source j).val < tape+work := j.isLt.trans_le (Nat.le_add_right tape work)
  have hOutside (j : Fin (programFlagWidth tape work cap)) (hj : tape+work ≤ j.val) :
      j ∉ Set.range P.work ∧ j ∉ Set.range P.source := by
    constructor
    · rintro ⟨k,rfl⟩
      exact (hBelowWork k).not_ge hj
    · rintro ⟨k,rfl⟩
      exact (hBelowTape k).not_ge hj
  have hz : tape+work ≤ F.zero.val := by change tape+work ≤ tape+work+1; omega
  have ht : tape+work ≤ F.target.val := by change tape+work ≤ tape+work+0; omega
  have hf (j : _) : tape+work ≤ (F.flags j).val := by
    change tape+work ≤ tape+work+(3+j.val)
    omega
  exact ⟨(hOutside _ hz).1,fun j => (hOutside _ (hf j)).1,(hOutside _ ht).1,
    (hOutside _ hz).2,fun j => (hOutside _ (hf j)).2,(hOutside _ ht).2⟩

end QSampVerif.NativeTapeTemplate
