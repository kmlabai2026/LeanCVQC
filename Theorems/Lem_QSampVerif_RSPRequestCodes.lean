import Theorems.Lem_QSampVerif_RSPQuestionSampler
import Theorems.Lem_QSampVerif_FiniteProgramChoice
import Theorems.Lem_QSampVerif_RSPTapeField

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

def RSPComputationMode.codeBit : RSPComputationMode → Bool
  | .computational => false
  | .equatorial => true

def rspModeWord (modes : List RSPComputationMode) : Str := modes.map RSPComputationMode.codeBit

private def preparationIndex (mode : RSPComputationMode) (choice : Fin 4) : Fin 8 :=
  ⟨4 * mode.codeBit.toNat + choice.val, by
    have h := choice.isLt
    cases mode <;> simp only [RSPComputationMode.codeBit, Bool.toNat_true, Bool.toNat_false] <;> omega⟩

private def preparationMode (j : Fin 8) : RSPComputationMode :=
  if j.val < 4 then .computational else .equatorial

private def preparationEquator (j : Fin 8) : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

@[simp] private theorem preparationMode_index (mode : RSPComputationMode) (choice : Fin 4) :
    preparationMode (preparationIndex mode choice) = mode := by
  have h := choice.isLt
  cases mode <;> simp [preparationMode, preparationIndex, RSPComputationMode.codeBit, h]

@[simp] private theorem preparationEquator_index (mode : RSPComputationMode) (choice : Fin 4) :
    preparationEquator (preparationIndex mode choice) = choice := by
  apply Fin.ext
  change (4 * mode.codeBit.toNat + choice.val) % 4 = choice.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt choice.isLt]

/-- Zero is the test sampler. The other indices specify the publicly
prescribed computation mode and the two private equatorial bits. -/
def rspRequestCodeIndex (prepare : Bool) (mode : RSPComputationMode) (choice : Fin 4) : Fin 9 :=
  if prepare then (preparationIndex mode choice).succ else 0

theorem rspRequestCodeIndex_program :
    HasProgram (fun a : Fin 3 → ℕ => if a 0 = 0 then 0 else 1 + 4 * a 1 + a 2) := by
  have h := ifLt (argument (0 : Fin 3)) (constant 1) (constant 0)
    (add (add (constant 1) (mul (constant 4) (argument 1))) (argument 2))
  convert h using 1
  funext a
  simp only [Nat.lt_one_iff]

theorem rspRequestCodeIndex_value (branch : Bool) (mode : RSPComputationMode) (choice : Fin 4) :
    (rspRequestCodeIndex branch mode choice).val =
      if branch.toNat = 0 then 0 else 1 + 4 * mode.codeBit.toNat + choice.val := by
  cases branch <;> simp [rspRequestCodeIndex, preparationIndex] <;> omega

private theorem modeWord_getD (modes : List RSPComputationMode) (i : ℕ) :
    (rspModeWord modes).getD i false = (modes.getD i .computational).codeBit := by
  simp only [rspModeWord, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases modes[i]? <;> rfl

/-- Read the mode at the retained index, including the protocol's
computational fallback once all requested states have been kept. -/
theorem rspModeAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (modes : List RSPComputationMode) (i : ℕ),
      f (tup [unary i, rspModeWord modes]) = unary (modes.getD i .computational).codeBit.toNat := by
  obtain ⟨read, hRead, hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let frame := TicketWordAssembly.affineField 1 0
  let tail := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  let count := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hTail : PolyTimeComputable tail := StringTransducers.rewriteBits_polytime ..
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  let prepare (w : Str) := frame (field 0 w) ++ tail (field 1 w)
  have hPrepare : PolyTimeComputable prepare :=
    ((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).append (hTail.comp (hField 1))
  refine ⟨count ∘ read ∘ prepare, hCount.comp (hRead.comp hPrepare), ?_⟩
  intro modes i
  let w := tup [unary i, rspModeWord modes]
  have h₀ : field 0 w = unary i := hF 0 ![unary i, rspModeWord modes]
  have h₁ : field 1 w = rspModeWord modes := hF 1 ![unary i, rspModeWord modes]
  have hFrame : frame (unary i) = encNat i := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hTailEq : tail (rspModeWord modes) = encNat 1 ++ rspModeWord modes := by
    simp [tail, StringTransducers.rewriteBits]
  change count (read (prepare w)) = _
  simp only [prepare, h₀, h₁, hFrame, hTailEq, hr, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Nat.add_zero, modeWord_getD]
  cases (modes.getD i .computational).codeBit <;> rfl

/-- The two equatorial coin bits are interpreted in the same order as the
original `bitsEquivFin`. -/
theorem rspEquatorIndex_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (coin : Qubits 2), f (List.ofFn coin) = unary (bitsEquivFin 2 coin).val := by
  let out (w : Str) := unary (bitsToNat (fun i : Fin 2 => w.getD i.val false))
  obtain ⟨f, hf, hs⟩ := FiniteStateReadout.bounded_polytime 2 out
  refine ⟨f, hf, fun coin => ?_⟩
  have hRead : (fun i : Fin 2 => (List.ofFn coin).getD i.val false) = coin := by
    funext i
    have hi : i.val < (List.ofFn coin).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  rw [hs _ (by simp), bitsEquivFin_apply]
  simp only [out, hRead]

/-- After the keep decision and the computation mode are selected, a single
polynomial-time program emits both literal question strings. -/
theorem rspAttemptQuestionCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
      (retained : ℕ) (r : RSPAttemptCoins S κ L bits),
      let branch := rspChoosePreparation C₀ modes.length d r.keep
      let mode := modes.getD retained .computational
      let j := rspRequestCodeIndex branch mode (bitsEquivFin 2 r.equatorial)
      let A := rspAttemptRequestAtCount C₀ d modes retained r
      f (tup [unary j.val, tup [List.ofFn r.tags, List.ofFn r.test]]) =
        tup [A.first.fixedCode (Question.frameWidth 9), A.secondMessage] := by
  obtain ⟨test, hTest, hT⟩ := rspTestQuestionCodes_polytime
  choose prep hPrep hP using (fun j : Fin 8 => rspPreparationQuestionCode_polytime
    (preparationMode j) (preparationEquator j))
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let close := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  have hEmpty (w : Str) : close w = [] := by
    simp [close, StringTransducers.rewriteBits]
  let p : Fin 9 → Str → Str := Fin.cases (test ∘ field 1)
    (fun i w => tup [prep i (field 0 w), []])
  have hp (i : Fin 9) : PolyTimeComputable (p i) := by
    cases i using Fin.cases with
    | zero => exact hTest.comp (hField 1)
    | succ j =>
      have hNil : PolyTimeComputable (fun _ : Str => ([] : Str)) := by
        have eq : close = fun _ : Str => ([] : Str) := funext hEmpty
        rw [← eq]
        exact hClose
      exact ((hPrep j).comp (hField 0)).tup2 hNil
  obtain ⟨f, hf, hs⟩ := finiteProgramChoice_polytime p hp
  refine ⟨f, hf, ?_⟩
  intro S κ L bits C₀ d modes retained r
  let mode := modes.getD retained .computational
  let eq := bitsEquivFin 2 r.equatorial
  let payload := tup [List.ofFn r.tags, List.ofFn r.test]
  have h₀ : field 0 payload = List.ofFn r.tags := hF 0 ![List.ofFn r.tags, List.ofFn r.test]
  have h₁ : field 1 payload = List.ofFn r.test := hF 1 ![List.ofFn r.tags, List.ofFn r.test]
  change f (tup [unary (rspRequestCodeIndex (rspChoosePreparation C₀ modes.length d r.keep) mode eq).val, payload]) = _
  rw [hs]
  cases hBranch : rspChoosePreparation C₀ modes.length d r.keep
  · simp only [rspRequestCodeIndex, Bool.false_eq_true, if_false, p, Fin.cases_zero, Function.comp_apply, h₁,
      rspAttemptRequestAtCount, hBranch, RSPAttemptRequest.first, RSPAttemptRequest.secondMessage]
    exact hT _ _
  · simp only [rspRequestCodeIndex, if_true, p, Fin.cases_succ, h₀, hP,
      preparationMode_index, preparationEquator_index, rspAttemptRequestAtCount, hBranch,
      RSPAttemptRequest.first, RSPAttemptRequest.secondMessage, mode, eq]

end QSampVerif.HNTest
