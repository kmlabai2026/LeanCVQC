import Theorems.Lem_QSampVerif_BrickworkSwapPositions
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def adjacentTarget (control target : ℕ) : ℕ :=
  if control < target then control+1 else control-1

private def swapStart (control target : ℕ) : ℕ := min (adjacentTarget control target) target

private def swapDistance (control target : ℕ) : ℕ :=
  let near := adjacentTarget control target
  (near-target)+(target-near)

/-- Route the target to the nearest row beside its control and then undo
the transport. The center token is the only gate acting on the control. -/
def brickworkRoutedCnotTokens (control target : ℕ) : List (ℕ × Bool) :=
  let near := adjacentTarget control target
  let route := (brickworkSwapPositions (swapStart control target) (swapDistance control target)).flatMap
    brickworkAdjacentSwapTokens
  route ++ [(min control near,decide (control < near))] ++ route

theorem brickworkRouteCNOT_tokens {n : ℕ} (control target : Fin n) (h : control ≠ target) :
    (brickworkRouteCNOT control target h).map brickworkCnotPosition =
      brickworkRoutedCnotTokens control.val target.val := by
  have hNear : (nearControl control target h).val = adjacentTarget control.val target.val := by
    by_cases h : control.val < target.val <;> simp [nearControl,adjacentTarget,h]
  have hRoute :
      (brickworkWireSwap target (nearControl control target h)).map brickworkCnotPosition =
        (brickworkSwapPositions (swapStart control.val target.val) (swapDistance control.val target.val)).flatMap
          brickworkAdjacentSwapTokens := by
    unfold brickworkWireSwap
    split
    · rename_i he
      rw [brickworkSwapInterval_tokens]
      simp only [swapStart,swapDistance,← hNear,Nat.min_eq_right he,Nat.sub_eq_zero_of_le he,Nat.add_zero]
    · rename_i he
      have hRev : (nearControl control target h).val ≤ target.val := by omega
      rw [brickworkSwapInterval_tokens]
      simp only [swapStart,swapDistance,← hNear,Nat.min_eq_left hRev,Nat.sub_eq_zero_of_le hRev,Nat.zero_add]
  simp only [brickworkRouteCNOT,List.map_append,List.map_singleton,hRoute,brickworkCnotPosition,
    hNear,brickworkRoutedCnotTokens]

private theorem adjacentTarget_program : HasProgram (fun a : Fin 2 → ℕ => adjacentTarget (a 0) (a 1)) :=
  ifLt (argument 0) (argument 1) (add (argument 0) (constant 1)) (sub (argument 0) (constant 1))

private theorem cnotRouteArgs_program (i : Fin 2) :
    HasProgram (fun a : Fin 2 → ℕ => (![swapStart (a 0) (a 1),swapDistance (a 0) (a 1)] : Fin 2 → ℕ) i) := by
  fin_cases i
  · exact min adjacentTarget_program (argument 1)
  · exact add (sub adjacentTarget_program (argument 1)) (sub (argument 1) adjacentTarget_program)

private theorem cnotCenter_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ control target,
    f (tup [unary control,unary target]) =
      selfDelim (brickworkCnotTokenCode (min control (adjacentTarget control target),
        decide (control < adjacentTarget control target))) := by
  obtain ⟨row,hRow,hr⟩ := min (argument (0 : Fin 2)) adjacentTarget_program
  obtain ⟨direction,hDirection,hd⟩ := ifLt (argument (0 : Fin 2)) adjacentTarget_program (constant 1) (constant 0)
  let nonempty (w : Str) := [!(w.isEmpty)]
  have hNonempty : PolyTimeComputable nonempty := by
    have he (w : Str) : w.foldl (fun (_ : Bool) _ => true) false = !w.isEmpty := by
      have hTrue (v : Str) : v.foldl (fun (_ : Bool) _ => true) true = true := by induction v <;> simp_all
      cases w <;> simp [hTrue]
    have hf := FiniteStateReadout.polytime (fun (_ : Bool) (_ : Bool) => true) (fun b => [b]) false
    simpa only [he,nonempty] using hf
  refine ⟨fun w => selfDelim (tup [row w,nonempty (direction w)]),
    StringTransducers.selfDelim_polytime.comp (hRow.tup2 (hNonempty.comp hDirection)),?_⟩
  intro control target
  let w := tup [unary control,unary target]
  change selfDelim (tup [row w,nonempty (direction w)]) = _
  have hAt : row w = unary (min control (adjacentTarget control target)) := hr ![control,target]
  have hDir : direction w = unary (if control < adjacentTarget control target then 1 else 0) := hd ![control,target]
  rw [hAt,hDir]
  by_cases h : control < adjacentTarget control target <;> simp [h,nonempty,brickworkCnotTokenCode,unary]

/-- Emit the literal addressed gates of an arbitrary native CNOT. The
serializer also handles a neighboring CNOT with an empty transport. -/
theorem brickworkRoutedCnotTokens_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ control target,
    f (tup [unary control,unary target]) =
      tup ((brickworkRoutedCnotTokens control target).map brickworkCnotTokenCode) := by
  obtain ⟨args,hArgs,ha⟩ := repack_polytime
    (fun i (a : Fin 2 → ℕ) => (![swapStart (a 0) (a 1),swapDistance (a 0) (a 1)] : Fin 2 → ℕ) i)
    cnotRouteArgs_program
  obtain ⟨swap,hSwap,hs⟩ := brickworkSwapIntervalTokens_polytime
  obtain ⟨center,hCenter,hc⟩ := cnotCenter_polytime
  let route := swap ∘ args
  have hRoute := hSwap.comp hArgs
  refine ⟨fun w => route w ++ center w ++ route w,(hRoute.append hCenter).append hRoute,?_⟩
  intro control target
  let w := tup [unary control,unary target]
  have haEq : args w = tup [unary (swapStart control target),unary (swapDistance control target)] :=
    ha ![control,target]
  change swap (args w) ++ center w ++ swap (args w) = _
  rw [haEq,hs,show center w = _ from hc control target]
  simp [brickworkRoutedCnotTokens,tup,List.append_assoc]

end QSampVerif
