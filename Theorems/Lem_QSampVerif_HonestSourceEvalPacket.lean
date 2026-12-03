import Theorems.Lem_QSampVerif_NativeProgramEncoding
import Theorems.Lem_QSampVerif_TranscriptFieldSelector
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms.Complexity NativeProgramEncoding

/-- The honest source circuit and interpreter bounds are public. The verifier
sends exactly the original two payload fields after this fixed header. -/
def header (n gates reports : ℕ) (C : COCircuit) : Str :=
  tup [unary n, unary gates, unary reports, C.code]

def compilerInput (n gates reports : ℕ) (C : COCircuit) (ek ct : Str) : Str :=
  header n gates reports C ++ tup [ek, ct]

private theorem tupField_polytime {n : ℕ} (i : Fin n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (a : Fin n → Str), f (tup (List.ofFn a)) = a i := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractField_polytime i.val
  refine ⟨f, hf, fun a => ?_⟩
  let fields := List.ofFn a
  have hi : i.val < fields.length := by simp [fields]
  have hTake : (fields.take i.val).length = i.val := by simp [Nat.min_eq_left hi.le]
  have hSplit : fields = fields.take i.val ++ fields[i.val] :: fields.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change f (tup fields) = _
  conv_lhs => rw [hSplit]
  rw [tup, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  change f (tup (fields.take i.val) ++ selfDelim fields[i.val] ++ tup (fields.drop (i.val + 1))) = _
  rw [hs (fields.take i.val) hTake]
  simp [fields]

private theorem compilerInput_fields (n gates reports : ℕ) (C : COCircuit) (ek ct : Str) :
    compilerInput n gates reports C ek ct =
      tup (List.ofFn (![unary n, unary gates, unary reports, C.code, ek, ct] : Fin 6 → Str)) := by
  simp [compilerInput, header, tup, List.ofFn_succ, List.append_assoc]

/-- Parse the literal first verifier message and add its fixed code to the
compiler's classical evaluation input. The same transcript format is used for
both a test and a preparation. -/
theorem packetCompiler_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n gates reports : ℕ) (C : COCircuit) (ek ct : Str), (fits : (S.eval ek C.code ct).N ≤ n) →
      (S.eval ek C.code ct).circ.flatten.length ≤ gates → (S.eval ek C.code ct).outW.length ≤ reports →
      f (compilerInput n gates reports C ek ct) = rawEvalProgram n gates reports (S.eval ek C.code ct) fits := by
  choose field hField hf using (fun i : Fin 6 => tupField_polytime i)
  let evalArgs := fun w => tup [field 4 w, field 3 w, field 5 w]
  have hEvalArgs : PolyTimeComputable evalArgs := by
    apply UnaryTupleArithmetic.tuple_polytime [field 4, field 3, field 5]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl <;> apply hField
  let pack := fun w => tup [field 0 w, field 1 w, field 2 w, evalArgs w]
  have hPack : PolyTimeComputable pack := by
    apply UnaryTupleArithmetic.tuple_polytime [field 0, field 1, field 2, evalArgs]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hEvalArgs
  obtain ⟨build, hBuild, hs⟩ := schemeRawEvalProgram_polytime hS
  refine ⟨build ∘ pack, hBuild.comp hPack, fun n gates reports C ek ct fits hG hR => ?_⟩
  let a : Fin 6 → Str := ![unary n, unary gates, unary reports, C.code, ek, ct]
  change build (pack (compilerInput n gates reports C ek ct)) = _
  rw [compilerInput_fields]
  have hPacked : pack (tup (List.ofFn a)) = tup [unary n, unary gates, unary reports, tup [ek, C.code, ct]] := by
    simp only [pack, evalArgs, hf]
    rfl
  rw [hPacked, hs n gates reports ek C.code ct fits hG hR]

/-- An undersized evaluation leaves the EPR register in place and reports zeros. -/
abbrev dummyEval : EvalCircuit := ⟨0, [], []⟩

theorem dummyEval_program (n gates reports : ℕ) :
    rawEvalProgram n gates reports dummyEval (Nat.zero_le n) =
      List.replicate (gates * NativeProgramCode.recordWidth n + reports * n) false := by
  have hG : gateProgram ([] : List (Instr n)) gates =
      List.replicate (gates * NativeProgramCode.recordWidth n) false := by
    simp [gateProgram_ofFn, NativeProgramCode.slotCode, NativeProgramCode.record]
  have hR : readoutProgram ([] : List (Fin n)) reports = List.replicate (reports * n) false := by
    simp [readoutProgram_ofFn, NativeProgrammableReadout.address]
  change gateProgram ([] : List (Instr n)) gates ++ readoutProgram ([] : List (Fin n)) reports = _
  rw [hG, hR, List.replicate_add]

open UnaryTupleArithmetic in
/-- Use the empty native program when Eval cannot receive the full auxiliary
register. Selecting the fallback uses the two encoded unary widths. -/
theorem packetCompilerWithDummy_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n gates reports : ℕ) (C : COCircuit) (ek ct : Str), (fits : (S.eval ek C.code ct).N ≤ n) →
      (S.eval ek C.code ct).circ.flatten.length ≤ gates → (S.eval ek C.code ct).outW.length ≤ reports →
      f (compilerInput n gates reports C ek ct) =
        if (S.eval ek C.code ct).N < C.k then rawEvalProgram n gates reports dummyEval (Nat.zero_le n)
        else rawEvalProgram n gates reports (S.eval ek C.code ct) fits := by
  obtain ⟨normal, hNormal, hNSpec⟩ := packetCompiler_polytime hS
  obtain ⟨_, _, _, _, _, _, ⟨eval, hEval, hESpec⟩, _, _⟩ := hS
  choose field hField hFSpec using (fun i : Fin 6 => tupField_polytime i)
  obtain ⟨arity, hArity, hASpec⟩ := tupField_polytime (n := 5) 1
  obtain ⟨first, hFirst, hFstSpec⟩ := tupField_polytime (n := 3) 0
  let evalArgs := fun w => tup [field 4 w, field 3 w, field 5 w]
  have hEvalArgs : PolyTimeComputable evalArgs := by
    apply tuple_polytime [field 4, field 3, field 5]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl <;> apply hField
  let bounds := fun w => tup [field 0 w, field 1 w, field 2 w]
  have hBounds : PolyTimeComputable bounds := by
    apply tuple_polytime [field 0, field 1, field 2]
    intro f h
    simp at h
    rcases h with rfl | rfl | rfl <;> apply hField
  let compared := fun w => tup [first (eval (evalArgs w)), arity (field 3 w)]
  have hCompared : PolyTimeComputable compared :=
    (hFirst.comp (hEval.comp hEvalArgs)).tup2 (hArity.comp (hField 3))
  obtain ⟨guard, hGuard, hGSpec⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨count, hCount, hCSpec⟩ := add
    (mul (argument (1 : Fin 3)) (add (constant 5) (add (argument 0) (argument 0))))
    (mul (argument (2 : Fin 3)) (argument 0))
  obtain ⟨repeatBits, hRepeat, hRSpec⟩ := RepeatEmitter.repeatPayload_polytime
  obtain ⟨pick, hPick, hPSpec⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let close := TicketWordAssembly.affineField 1 0
  have hClose : PolyTimeComputable close := TicketWordAssembly.affineField_polytime 1 0
  have hc u : close (unary u) = encNat u := by simp [close, TicketWordAssembly.affineField_spec]
  let blank := fun w => repeatBits (close (count (bounds w)) ++ [false])
  have hFalse : PolyTimeComputable (fun _ : Str => [false]) := by
    convert StringTransducers.rewriteBits_polytime [false] [] (fun _ => []) using 1
    funext w
    simp [StringTransducers.rewriteBits]
  have hBlank : PolyTimeComputable blank := hRepeat.comp ((hClose.comp (hCount.comp hBounds)).append hFalse)
  refine ⟨fun w => pick (close (guard (compared w)) ++ tup [normal w, blank w]),
    hPick.comp ((hClose.comp (hGuard.comp hCompared)).append (hNormal.tup2 hBlank)), ?_⟩
  intro n gates reports C ek ct fits hG hR
  let E := S.eval ek C.code ct
  let w := compilerInput n gates reports C ek ct
  have hA : evalArgs w = tup [ek, C.code, ct] := by simp only [evalArgs, w, compilerInput_fields, hFSpec]; rfl
  have hB : bounds w = input (![n, gates, reports] : Fin 3 → ℕ) := by
    simp only [bounds, w, compilerInput_fields, hFSpec]
    rfl
  have hCW : field 3 w = C.code := by simp only [w, compilerInput_fields, hFSpec]; rfl
  have hAritySpec : arity C.code = unary C.k := by
    simpa [COCircuit.code, List.ofFn_succ] using
      hASpec (![unary C.N, unary C.k, wireList C.inW, encCirc C.circ, wireList C.outW] : Fin 5 → Str)
  have hEvalWidth : first E.encode = unary E.N := by
    simpa [EvalCircuit.encode, List.ofFn_succ] using
      hFstSpec (![unary E.N, encCirc E.circ, wireList E.outW] : Fin 3 → Str)
  have hCompare : compared w = input (![E.N, C.k] : Fin 2 → ℕ) := by
    change tup [first (eval (evalArgs w)), arity (field 3 w)] = _
    rw [hA, hCW, hAritySpec, show eval (tup [ek, C.code, ct]) = E.encode from hESpec .., hEvalWidth]
    rfl
  have hIndex : close (guard (compared w)) = encNat (if E.N < C.k then 1 else 0) := by
    rw [hCompare, hGSpec, hc]
    rfl
  have hBlankSpec : blank w = rawEvalProgram n gates reports dummyEval (Nat.zero_le n) := by
    change repeatBits (close (count (bounds w)) ++ [false]) = _
    rw [hB, hCSpec, hc, hRSpec, dummyEval_program]
    change (List.replicate (gates * NativeProgramCode.recordWidth n + reports * n)
      (List.replicate 1 false)).flatten = _
    simpa only [Nat.mul_one] using
      (List.flatten_replicate_replicate (n := gates * NativeProgramCode.recordWidth n + reports * n)
        (m := 1) (a := false))
  change pick (close (guard (compared w)) ++ tup [normal w, blank w]) = _
  rw [hIndex]
  by_cases h : E.N < C.k
  · change pick (encNat (if E.N < C.k then 1 else 0) ++ tup [normal w, blank w]) =
      if E.N < C.k then _ else _
    rw [if_pos h, if_pos h, ← hBlankSpec]
    simpa [tup, List.append_assoc] using hPSpec [normal w] (blank w) []
  · change pick (encNat (if E.N < C.k then 1 else 0) ++ tup [normal w, blank w]) =
      if E.N < C.k then _ else _
    rw [if_neg h, if_neg h, ← hNSpec n gates reports C ek ct fits hG hR]
    simpa [w, tup, List.append_assoc] using hPSpec [] (normal w) (selfDelim (blank w))

/-- Recover the variable-length encrypted answer from the fixed-width report
before passing it to the scheme's decryption algorithm. -/
theorem take_report (E : EvalCircuit) (reports : ℕ) (hReports : E.outW.length ≤ reports)
    (p : Fin E.N → Bool) :
    (List.ofFn (fun i : Fin reports => (E.outW[i.val]?.map p).getD false)).take E.outW.length =
      E.outW.map p := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hReports]
  · intro i hi hj
    have hIndex : i < E.outW.length := by simpa using hj
    simp only [List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hIndex,
      Option.map_some, Option.getD_some]

end QSampVerif.HonestSourceEval
