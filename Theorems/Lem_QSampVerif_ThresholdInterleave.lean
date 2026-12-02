import Theorems.Lem_QSampVerif_ComparatorEmitter
import Theorems.Lem_QSampVerif_StringTransducers

set_option autoImplicit false

namespace QSampVerif.ThresholdInterleave

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive Stack where
  | input | lowerReversed | lower | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .lowerReversed, .lower, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | readLower | restore | readUpper | finish
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.readLower, .restore, .readUpper, .finish}
  complete k := by cases k <;> decide

private def program : Label → Stmt Stack Label
  | .readLower => onPop .input (fun tag => if tag then onPop .input
      (fun b => write [(.lowerReversed, b)] (jump .readLower)) .halt else jump .restore) .halt
  | .restore => sweep .lowerReversed (fun b => [(.lower, b)]) .restore (jump .readUpper)
  | .readUpper => onPop .input (fun tag => if tag then onPop .input
      (fun hi => onPop .lower (fun lo => write [(.reversed, lo), (.reversed, hi)] (jump .readUpper))
        (jump .finish)) (jump .finish) else jump .finish) (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (inp lowRev low rev out : Str) : Stacks Stack
  | .input => inp
  | .lowerReversed => lowRev
  | .lower => low
  | .reversed => rev
  | .output => out

private theorem store_input (inp lowRev low rev out : Str) :
    store inp lowRev low rev out .input = inp := rfl

private theorem store_lower (inp lowRev low rev out : Str) :
    store inp lowRev low rev out .lower = low := rfl

private theorem input_update (inp lowRev low rev out tail : Str) :
    Function.update (store inp lowRev low rev out) .input tail = store tail lowRev low rev out := by
  funext k
  cases k <;> rfl

private theorem lower_update (inp lowRev low rev out tail : Str) :
    Function.update (store inp lowRev low rev out) .lower tail = store inp lowRev tail rev out := by
  funext k
  cases k <;> rfl

private def readLowState (inp rev : Str) : Config := cfg .readLower (store inp rev [] [] [])

private def readHighState (inp low rev : Str) : Config := cfg .readUpper (store inp [] low rev [])

private def final (out : Str) : Config := ⟨none, none, store [] [] [] [] out⟩

private def readLowRun (low tail rev : Str) :
    Run (readLowState (selfDelim low ++ tail) rev)
      (cfg .restore (store tail (low.reverse ++ rev) [] [] [])) (low.length + 1) := by
  induction low generalizing rev with
  | nil =>
    apply oneStep
    change some (stepAux (program .readLower) none (store (false :: tail) rev [] [] [])) = _
    rw [program, stepAux_onPop]
    simp only [store_input, Bool.false_eq_true, if_false, input_update, stepAux_jump,
      List.reverse_nil, List.nil_append]
  | cons b low ih =>
    have hStep : Run (readLowState (selfDelim (b :: low) ++ tail) rev)
        (readLowState (selfDelim low ++ tail) (b :: rev)) 1 := by
      let rest := selfDelim low ++ tail
      apply oneStep
      change some (stepAux (program .readLower) none (store (true :: b :: rest) rev [] [] [])) = _
      rw [program, stepAux_onPop]
      simp only [store_input, if_true, input_update]
      change some (stepAux (onPop Stack.input (fun b => write [(Stack.lowerReversed, b)] (jump Label.readLower))
        .halt) (some true) (store (b :: rest) rev [] [] [])) = _
      rw [stepAux_onPop]
      simp only [store_input, input_update]
      change some (stepAux (write [(Stack.lowerReversed, b)] (jump Label.readLower)) (some b)
        (store rest rev [] [] [])) = _
      rw [stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have h := thenRun hStep (ih (b :: rev))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1] using h

private def restoreRun (tail low : Str) :
    Run (cfg .restore (store tail low.reverse [] [] [])) (readHighState tail low []) (low.length + 1) := by
  let S := store tail low.reverse [] [] []
  have h := transferExecution program Stack.lowerReversed .lower .restore (jump .readUpper) rfl (by decide) S
  rw [stepAux_jump] at h
  have hStore : Function.update (Function.update S .lowerReversed []) Stack.lower
      ((S .lowerReversed).reverse ++ S .lower) = store tail [] low [] [] := by
    funext k
    cases k <;> simp [S, store]
  rw [hStore] at h
  simpa [S, store, readHighState] using h

private def readHighRun (low hi rev : Str) (hWidth : low.length = hi.length) :
    Run (readHighState (selfDelim hi) low rev)
      (cfg .finish (store [] [] [] ((ComparatorEmitter.intervalInput low hi).reverse ++ rev) []))
      (hi.length + 1) := by
  induction hi generalizing low rev with
  | nil =>
    have hLow : low = [] := by simpa using hWidth
    subst low
    apply oneStep
    change some (stepAux (program .readUpper) none (store [false] [] [] rev [])) = _
    rw [program, stepAux_onPop]
    simp only [store_input, Bool.false_eq_true, if_false, input_update, stepAux_jump,
      ComparatorEmitter.intervalInput, List.reverse_nil, List.nil_append]
  | cons b hi ih =>
    cases low with
    | nil => simp at hWidth
    | cons a low =>
      have hWidth' : low.length = hi.length := by simpa using hWidth
      have hStep : Run (readHighState (selfDelim (b :: hi)) (a :: low) rev)
          (readHighState (selfDelim hi) low (b :: a :: rev)) 1 := by
        let rest := selfDelim hi
        apply oneStep
        change some (stepAux (program .readUpper) none (store (true :: b :: rest) [] (a :: low) rev [])) = _
        rw [program, stepAux_onPop]
        simp only [store_input, if_true, input_update]
        change some (stepAux (onPop Stack.input (fun bit => onPop Stack.lower
          (fun lo => write [(Stack.reversed, lo), (Stack.reversed, bit)] (jump Label.readUpper))
            (jump Label.finish)) (jump Label.finish)) (some true) (store (b :: rest) [] (a :: low) rev [])) = _
        rw [stepAux_onPop]
        simp only [store_input, input_update]
        change some (stepAux (onPop Stack.lower
          (fun lo => write [(Stack.reversed, lo), (Stack.reversed, b)] (jump Label.readUpper))
            (jump Label.finish)) (some b) (store rest [] (a :: low) rev [])) = _
        rw [stepAux_onPop]
        simp only [store_lower, lower_update]
        change some (stepAux (write [(Stack.reversed, a), (Stack.reversed, b)] (jump Label.readUpper))
          (some a) (store rest [] low rev [])) = _
        rw [stepAux_write, stepAux_jump]
        congr 2
        funext k
        cases k <;> rfl
      have h := thenRun hStep (ih low (b :: a :: rev) hWidth')
      simpa only [ComparatorEmitter.intervalInput, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append, List.length_cons, Nat.add_comm 1] using h

private def finishRun (out : Str) :
    Run (cfg .finish (store [] [] [] out.reverse [])) (final out) (out.length + 1) := by
  let S := store [] [] [] out.reverse []
  have h := transferExecution program Stack.reversed .output .finish .halt rfl (by decide) S
  have hStore : Function.update (Function.update S .reversed []) Stack.output
      ((S .reversed).reverse ++ S .output) = store [] [] [] [] out := by
    funext k
    cases k <;> simp [S, store]
  rw [hStore] at h
  simpa [S, store, final] using h

private theorem interleave_length (lo hi : Str) : (ComparatorEmitter.intervalInput lo hi).length ≤ lo.length + hi.length := by
  induction lo generalizing hi with
  | nil => cases hi <;> simp [ComparatorEmitter.intervalInput]
  | cons a lo ih =>
    cases hi with
    | nil => simp [ComparatorEmitter.intervalInput]
    | cons b hi =>
      have h := ih hi
      simp [ComparatorEmitter.intervalInput]
      omega

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [selfDelim, List.flatMap_cons] at ih ⊢; omega

private def allRun (lo hi : Str) (hWidth : lo.length = hi.length) :
    Run (readLowState (tup [lo, hi]) []) (final (ComparatorEmitter.intervalInput lo hi))
      (6 * ((tup [lo, hi]).length + 1)) := by
  let out := ComparatorEmitter.intervalInput lo hi
  have hLow := readLowRun lo (selfDelim hi) []
  have hHigh := readHighRun lo hi [] hWidth
  rw [List.append_nil] at hLow hHigh
  have h := thenRun (thenRun (thenRun hLow (restoreRun (selfDelim hi) lo)) hHigh) (finishRun out)
  have hInput : tup [lo, hi] = selfDelim lo ++ selfDelim hi := by simp [tup]
  rw [hInput]
  apply weaken h
  have hSize := interleave_length lo hi
  change lo.length + 1 + (lo.length + 1) + (hi.length + 1) + (out.length + 1) ≤ _
  dsimp only [out]
  simp [selfDelim_length]
  omega

/-- Read a framed pair of equal-width strings and emit alternating bits, in order. -/
theorem interleave_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lo hi : Str, lo.length = hi.length → f (tup [lo, hi]) = ComparatorEmitter.intervalInput lo hi := by
  let I := {p : Str × Str // p.1.length = p.2.length}
  let inp (p : I) := tup [p.val.1, p.val.2]
  let out (p : I) := ComparatorEmitter.intervalInput p.val.1 p.val.2
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 6) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (readLowState (inp p) [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 6 * (L + 1) ≤ (L + 6) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (allRun p.val.1 p.val.2 p.property) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 6) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .readLower
    6 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          store (inp p) [] [] [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, readLowState, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun lo hi h => hs ⟨(lo, hi), h⟩⟩

namespace UnaryOffset

private def dropProgram : Bool → Stmt Bool Bool
  | false => onPop false (fun _ => onPop false (fun _ => onPop false (fun _ => jump true) .halt) .halt) .halt
  | true => sweep false (fun bit => [(true, bit)]) true .halt

private def store (n out : ℕ) : Stacks Bool
  | false => unary n
  | true => unary out

private abbrev Config := Cfg Bool Bool
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step dropProgram) a (some b) t

private def final (n : ℕ) : Config := ⟨none, none, store 0 n⟩

private def dropRun (n : ℕ) : Run (cfg false (store (n + 3) 0)) (final n) (n + 2) := by
  have hStart : Run (cfg false (store (n + 3) 0)) (cfg true (store n 0)) 1 := by
    apply oneStep
    change some (stepAux (dropProgram false) none _) = _
    simp [dropProgram, stepAux_onPop, store, unary, List.replicate_succ, stepAux_jump, cfg]
    funext k
    cases k <;> rfl
  have h := transferExecution dropProgram false true true .halt rfl (by decide) (store n 0)
  have hStore : Function.update (Function.update (store n 0) false []) true
      (((store n 0) false).reverse ++ (store n 0) true) = store 0 n := by
    funext k
    cases k <;> simp [store, unary]
  rw [hStore] at h
  have hTime : ((store n 0) false).length + 1 = n + 1 := by simp [store, unary]
  rw [hTime] at h
  have hAll := thenRun hStart h
  have hClock : 1 + (n + 1) = n + 2 := by omega
  rwa [hClock] at hAll

private theorem dropThree_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n : ℕ, f (unary (n + 3)) = unary n := by
  let inp (n : ℕ) := unary (n + 3)
  let out := unary
  have hClock (n : ℕ) :
      ∃ t ≤ ((inp n).length + 1) ^ 1, ∃ cf : Config,
        (flip bind (TM2.step dropProgram))^[t + 1] (some (cfg false (store (n + 3) 0))) = some cf ∧
          cf.l = none ∧ cf.stk true = out n := by
    let h := dropRun n
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ n + 2 := h.steps_le_m
    have hLen : (inp n).length = n + 3 := by simp [inp, unary]
    exact ⟨t, by rw [pow_one, hLen]; omega, final n, he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Bool) (Γ := fun _ => Bool) false true dropProgram false
    1 1 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Bool => ([] : Str)) false (inp n) = store (n + 3) 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock n)
  exact ⟨f, hf, hs⟩

end UnaryOffset

private theorem zerosFlat (w : Str) : w.flatMap (fun _ => [false]) = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih, List.replicate_succ]

private theorem frameBits_polytime (header trailer : Str) :
    PolyTimeComputable (fun w => header ++ w ++ trailer) := by
  have h : StringTransducers.rewriteBits header trailer (fun b => [b]) =
      (fun w => header ++ w ++ trailer) := by funext w; simp [StringTransducers.rewriteBits]
  rw [← h]
  exact StringTransducers.rewriteBits_polytime _ _ _

private theorem frameZeros_polytime (header trailer : Str) :
    PolyTimeComputable (fun w : Str => header ++ List.replicate w.length false ++ trailer) := by
  have h : StringTransducers.rewriteBits header trailer (fun _ => [false]) =
      (fun w => header ++ List.replicate w.length false ++ trailer) := by
    funext w
    unfold StringTransducers.rewriteBits
    rw [zerosFlat]
  rw [← h]
  exact StringTransducers.rewriteBits_polytime _ _ _

private theorem upperCodes (i : Fin 6) : PolyTimeComputable (fun ds => DyadicTickets.upperBitsFromRoot ds i) := by
  fin_cases i
  · exact frameBits_polytime [false] [true, false, false]
  · exact frameZeros_polytime [false, false] [true, false]
  · exact frameBits_polytime [false] [false, true, false]
  · exact frameBits_polytime [false, false] [true, false]
  · exact frameBits_polytime [false] [true, true, false]
  · exact frameZeros_polytime [false, false, false] [true]

private theorem lowerCodes (i : Fin 6) : PolyTimeComputable (fun ds => DyadicTickets.lowerBitsFromRoot ds i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [DyadicTickets.lowerBitsFromRoot, Fin.cases_zero, List.replicate_add, List.nil_append] using
      frameZeros_polytime [] (List.replicate 4 false)
  · exact upperCodes j.castSucc

/-- Serialize each reversible comparator directly from unary ticket precision. The
machine uses exactly the binary root digits proved sufficient for the dyadic endpoints. -/
theorem comparatorFromPrecision_polytime (i : Fin 6) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = ComparatorEmitter.encodeWord (intervalFlagGates (bits + 1)
        (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)) := by
  obtain ⟨drop, hDrop, hd⟩ := UnaryOffset.dropThree_polytime
  obtain ⟨zip, hZip, hz⟩ := interleave_polytime
  let root (w : Str) := thresholdBits w.length (DyadicTickets.powerInverseSqrtTwoFloor w.length)
  let pair (ds : Str) := tup [DyadicTickets.lowerBitsFromRoot ds i, DyadicTickets.upperBitsFromRoot ds i]
  let compose := ComparatorEmitter.encodeInterleavedInterval ∘ (zip ∘ (pair ∘ (root ∘ drop)))
  have hRoot : PolyTimeComputable root := DyadicTickets.binaryRoot_polytime
  have hPair : PolyTimeComputable pair := (lowerCodes i).tup2 (upperCodes i)
  refine ⟨compose, ComparatorEmitter.encodeInterleavedInterval_polytime.comp
    (hZip.comp (hPair.comp (hRoot.comp hDrop))), fun bits hBits => ?_⟩
  let p := bits - 3
  let ds := thresholdBits p (DyadicTickets.powerInverseSqrtTwoFloor p)
  have hBs : bits = p + 3 := (Nat.sub_add_cancel hBits).symm
  have hDropSpec : drop (unary bits) = unary p := by rw [hBs, hd]
  have hRootSpec : root (drop (unary bits)) = ds := by
    rw [hDropSpec]
    simp [root, unary, ds]
  have hLen : (DyadicTickets.lowerBitsFromRoot ds i).length = (DyadicTickets.upperBitsFromRoot ds i).length := by
    rw [DyadicTickets.lowerBitsFromRoot_length, DyadicTickets.upperBitsFromRoot_length]
  obtain ⟨hLower, hUpper⟩ := DyadicTickets.endpoints_eq_fromRoot bits hBits i
  change ComparatorEmitter.encodeInterleavedInterval
    (zip (pair (root (drop (unary bits))))) = _
  rw [hRootSpec]
  unfold pair
  rw [hz _ _ hLen, ComparatorEmitter.encodeInterleavedInterval_spec _ _ hLen, ← hLower, ← hUpper,
    DyadicTickets.lowerBits_length]

end QSampVerif.ThresholdInterleave
