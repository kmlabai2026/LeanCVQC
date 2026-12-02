import Theorems.Lem_QSampVerif_StringTransducers

set_option autoImplicit false

namespace QSampVerif.TupleSharedHeader

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

private def pad (w : Str) : Str := w.flatMap (fun b => [true, b])

private theorem pad_length (w : Str) : (pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pad, List.flatMap_cons] at ih ⊢; omega

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
  change (pad w ++ [false]).length = _
  simp [pad_length]

private inductive Stack where
  | input | header | scratch | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .header, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | read (header : Bool) | storeHeader | next | copyHeader | restoreHeader | clearHeader | finish
  deriving DecidableEq, Fintype

private def buffer (header : Bool) : Stack := if header then .scratch else .reversed

private def closeField (header : Bool) : Str := if header then [true, false] else [true, false, false]

private def doneReading (header : Bool) : Label := if header then .storeHeader else .next

private def writeBytes (destination : Stack) (bytes : Str) : List (Stack × Bool) :=
  bytes.map fun b => (destination, b)

private def copyHeaderWrites (b : Bool) : List (Stack × Bool) := [(.scratch, b), (.reversed, b)]

private def program : Label → Stmt Stack Label
  | .read header => onPop .input (fun tag => if tag then onPop .input
      (fun b => write (writeBytes (buffer header) [true, true, true, b]) (jump (.read header))) .halt
      else write (writeBytes (buffer header) (closeField header)) (jump (doneReading header))) .halt
  | .storeHeader => sweep .scratch (fun b => [(.header, b)]) .storeHeader (jump .next)
  | .next => onPop .input (fun b => write [(.input, b)] (jump .copyHeader)) (jump .clearHeader)
  | .copyHeader => sweep .header copyHeaderWrites .copyHeader (jump .restoreHeader)
  | .restoreHeader => sweep .scratch (fun b => [(.header, b)]) .restoreHeader (jump (.read false))
  | .clearHeader => sweep .header (fun _ => []) .clearHeader (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private structure Registers where
  inp : Str := []
  hdr : Str := []
  tmp : Str := []
  rev : Str := []
  out : Str := []

private def Registers.store (r : Registers) : Stacks Stack
  | .input => r.inp
  | .header => r.hdr
  | .scratch => r.tmp
  | .reversed => r.rev
  | .output => r.out

private theorem input_update (R : Registers) (inp : Str) :
    Function.update R.store .input inp = {R with inp := inp}.store := by
  funext k
  cases k <;> rfl

private def keep (R : Registers) (header : Bool) (bytes : Str) : Registers :=
  if header then {R with tmp := bytes.reverse ++ R.tmp} else {R with rev := bytes.reverse ++ R.rev}

private theorem deposit_bytes (R : Registers) (header : Bool) (bytes : Str) :
    deposit (writeBytes (buffer header) bytes) R.store = (keep R header bytes).store := by
  funext k
  rw [deposit_apply]
  cases header <;> cases k <;> simp [writeBytes, buffer, keep, Registers.store, List.filterMap_map]

private theorem keep_append (R : Registers) (header : Bool) (a b : Str) :
    keep (keep R header a) header b = keep R header (a ++ b) := by
  cases header <;> simp [keep, List.reverse_append, List.append_assoc]

private theorem keep_input (R : Registers) (header : Bool) (bytes inp : Str) :
    {(keep R header bytes) with inp := inp} = keep {R with inp := inp} header bytes := by
  cases header <;> rfl

private def readBytes (header : Bool) (field : Str) : Str :=
  pad (selfDelim field) ++ if header then [] else [false]

private theorem readBytes_nil (header : Bool) : readBytes header [] = closeField header := by cases header <;> rfl

private theorem readBytes_cons (header b : Bool) (w : Str) :
    readBytes header (b :: w) = [true, true, true, b] ++ readBytes header w := rfl

private def readRun (header : Bool) (field : Str) (R : Registers) :
    Run (cfg (.read header) {R with inp := selfDelim field ++ R.inp}.store)
      (cfg (doneReading header) (keep R header (readBytes header field)).store) (field.length + 1) := by
  induction field generalizing R with
  | nil =>
    apply oneStep
    change some (stepAux (program (.read header)) none {R with inp := false :: R.inp}.store) = _
    rw [program, stepAux_onPop]
    change some (stepAux (write (writeBytes (buffer header) (closeField header)) (jump (doneReading header)))
      (some false) (Function.update {R with inp := false :: R.inp}.store .input R.inp)) = _
    rw [input_update, stepAux_write, stepAux_jump, readBytes_nil, deposit_bytes]
  | cons b field ih =>
    let S := keep R header [true, true, true, b]
    have hStep : Run (cfg (.read header) {R with inp := selfDelim (b :: field) ++ R.inp}.store)
        (cfg (.read header) {S with inp := selfDelim field ++ R.inp}.store) 1 := by
      let rest := selfDelim field ++ R.inp
      apply oneStep
      change some (stepAux (program (.read header)) none {R with inp := true :: b :: rest}.store) = _
      rw [program, stepAux_onPop]
      change some (stepAux (onPop Stack.input (fun b => write (writeBytes (buffer header)
        [true, true, true, b]) (jump (Label.read header))) .halt) (some true)
          (Function.update {R with inp := true :: b :: rest}.store .input (b :: rest))) = _
      rw [input_update, stepAux_onPop]
      change some (stepAux (write (writeBytes (buffer header) [true, true, true, b]) (jump (Label.read header)))
        (some b) (Function.update {R with inp := b :: rest}.store .input rest)) = _
      rw [input_update, stepAux_write, stepAux_jump, deposit_bytes, keep_input]
    have hRest := ih S
    have hInp : S.inp = R.inp := by cases header <;> rfl
    rw [hInp] at hRest
    have h := thenRun hStep hRest
    simp only [S, keep_append, ← readBytes_cons] at h
    simpa only [List.length_cons, Nat.add_comm 1] using h

private def restoreRun (again done : Label) (R : Registers)
    (hProg : program again = sweep .scratch (fun b => [(.header, b)]) again (jump done)) :
    Run (cfg again R.store) (cfg done {R with tmp := [], hdr := R.tmp.reverse ++ R.hdr}.store)
      (R.tmp.length + 1) := by
  have h := transferExecution program Stack.scratch .header again (jump done) hProg (by decide) R.store
  rw [stepAux_jump] at h
  have hStore : Function.update (Function.update R.store .scratch []) Stack.header
      ((R.store .scratch).reverse ++ R.store .header) = {R with tmp := [], hdr := R.tmp.reverse ++ R.hdr}.store := by
    funext k
    cases k <;> rfl
  rwa [hStore] at h

private def copyRun (R : Registers) (hTmp : R.tmp = []) :
    Run (cfg .copyHeader R.store)
      (cfg (.read false) {R with rev := R.hdr.reverse ++ R.rev}.store) (2 * (R.hdr.length + 1)) := by
  let S := {R with hdr := [], tmp := R.hdr.reverse, rev := R.hdr.reverse ++ R.rev}
  have h := sweepExecution program Stack.header copyHeaderWrites .copyHeader (jump .restoreHeader) rfl
    (by intro b p hp; simp [copyHeaderWrites] at hp; rcases hp with rfl | rfl <;> simp) R.store
  rw [stepAux_jump] at h
  have hStore : deposit ((R.store .header).flatMap copyHeaderWrites)
      (Function.update R.store .header []) = S.store := by
    funext k
    rw [deposit_apply]
    cases k <;> simp [Registers.store, S, copyHeaderWrites, List.filterMap_flatMap, hTmp]
  rw [hStore] at h
  have hRestore := restoreRun .restoreHeader (.read false) S rfl
  have hResult : {S with tmp := [], hdr := S.tmp.reverse ++ S.hdr} = {R with rev := R.hdr.reverse ++ R.rev} := by
    simp [S, hTmp]
  rw [hResult] at hRestore
  simpa [S, Registers.store, two_mul] using thenRun h hRestore

private def nextRun (b : Bool) (tail : Str) (R : Registers) :
    Run (cfg .next {R with inp := b :: tail}.store) (cfg .copyHeader {R with inp := b :: tail}.store) 1 := by
  apply oneStep
  change some (stepAux (program .next) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write [(Stack.input, b)] (jump Label.copyHeader)) (some b)
    (Function.update {R with inp := b :: tail}.store .input tail)) = _
  rw [input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def live (input hdr rev : Str) : Registers := {inp := input, hdr := hdr, rev := rev}

private def makeHeader (h : Str) := pad (selfDelim h)

private def pairedField (h field : Str) := tup [h, field]

private theorem packed_pair (h field : Str) :
    selfDelim (pairedField h field) = makeHeader h ++ readBytes false field := by
  simp [pairedField, makeHeader, readBytes, selfDelim, tup, pad, List.flatMap_append, List.append_assoc]

private def beginRun (header input : Str) :
    Run (cfg (.read true) (live (selfDelim header ++ input) [] []).store)
      (cfg .next (live input (makeHeader header) []).store)
      (header.length + 1 + ((makeHeader header).length + 1)) := by
  let R := live input [] []
  have h := readRun true header R
  have hRead : keep R true (readBytes true header) = { R with tmp := (makeHeader header).reverse } := by
    simp [keep, R, live, readBytes, makeHeader]
  rw [hRead] at h
  have h2 := restoreRun .storeHeader .next {R with tmp := (makeHeader header).reverse} rfl
  simpa [R, live] using thenRun h h2

private def fieldRun (header field input rev : Str) :
    Run (cfg .next (live (selfDelim field ++ input) (makeHeader header) rev).store)
      (cfg .next (live input (makeHeader header) ((selfDelim (pairedField header field)).reverse ++ rev)).store)
      (1 + 2 * ((makeHeader header).length + 1) + (field.length + 1)) := by
  let R := live (selfDelim field ++ input) (makeHeader header) rev
  have hNext : Run (cfg .next R.store) (cfg .copyHeader R.store) 1 := by
    cases field with
    | nil => exact nextRun false input R
    | cons b field => exact nextRun true (b :: selfDelim field ++ input) R
  have hCopy := copyRun R rfl
  let S := live input (makeHeader header) ((makeHeader header).reverse ++ rev)
  have hRead := readRun false field S
  have h := thenRun (thenRun hNext hCopy) hRead
  simpa [R, S, live, doneReading, keep, packed_pair, List.reverse_append, List.append_assoc] using h

private def fieldsRun (header : Str) (fields : List Str) (rev : Str) (L : ℕ)
    (hHeader : (makeHeader header).length ≤ 2 * L) (hSizes : ∀ f ∈ fields, f.length ≤ L) :
    Run (cfg .next (live (tup fields) (makeHeader header) rev).store)
      (cfg .next (live [] (makeHeader header) ((tup (fields.map (pairedField header))).reverse ++ rev)).store)
      (fields.length * (6 * (L + 1))) := by
  induction fields generalizing rev with
  | nil =>
    simp only [tup, List.map_nil, List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons f fs ih =>
    have hFirst := fieldRun header f (tup fs) rev
    have hRest := ih ((selfDelim (pairedField header f)).reverse ++ rev) (fun g hg => hSizes g (List.mem_cons_of_mem _ hg))
    have h := thenRun hFirst hRest
    have hBound : 1 + 2 * ((makeHeader header).length + 1) + (f.length + 1) ≤ 6 * (L + 1) := by
      have := hSizes f List.mem_cons_self
      omega
    simp only [tup, List.map_cons, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (fs.length * (6 * (L + 1)))]
    exact weaken h (Nat.add_le_add_right hBound _)

private def final (out : Str) : Config := ⟨none, none, ({out := out} : Registers).store⟩

private def finishRun (hdr out : Str) :
    Run (cfg .next (live [] hdr out.reverse).store) (final out)
      (1 + (hdr.length + 1) + (out.length + 1)) := by
  let R := live [] hdr out.reverse
  let S := {R with hdr := []}
  have hStart : Run (cfg .next R.store) (cfg .clearHeader R.store) 1 := by
    apply oneStep
    change some (stepAux (program .next) none _) = _
    rw [program, stepAux_onPop]
    rfl
  have hClear := discardExecution program Stack.header .clearHeader (jump .finish) rfl R.store
  have hEnd := transferExecution program Stack.reversed .output .finish .halt rfl (by decide) S.store
  have hClearStore : Function.update R.store .header [] = S.store := by funext k; cases k <;> rfl
  have hOutput : Function.update (Function.update S.store .reversed []) Stack.output
      ((S.store .reversed).reverse ++ S.store .output) = ({out := out} : Registers).store := by
    funext k
    cases k <;> simp [S, R, live, Registers.store]
  rw [hClearStore, stepAux_jump] at hClear
  rw [hOutput] at hEnd
  simpa [R, S, live, Registers.store, final] using thenRun (thenRun hStart hClear) hEnd

private theorem field_length_bound (fields : List Str) : fields.length ≤ (tup fields).length ∧
    ∀ f ∈ fields, f.length ≤ (tup fields).length := by
  induction fields with
  | nil => simp [tup]
  | cons f fs ih =>
    have hL : (tup (f :: fs)).length = 2 * f.length + 1 + (tup fs).length := by
      simp [tup, selfDelim_length]
    constructor
    · rw [hL, List.length_cons]
      have := ih.1
      omega
    · intro g hg
      rw [hL]
      rcases List.mem_cons.mp hg with rfl | hg
      · omega
      · have := ih.2 g hg
        omega

private theorem output_length_bound (header : Str) (fields : List Str) (L : ℕ)
    (hHdr : header.length ≤ L) (hFields : ∀ f ∈ fields, f.length ≤ L) :
    (tup (fields.map (pairedField header))).length ≤ fields.length * (9 * (L + 1)) := by
  induction fields with
  | nil => simp [tup]
  | cons f fs ih =>
    have hOne : (selfDelim (pairedField header f)).length ≤ 9 * (L + 1) := by
      have := hFields f List.mem_cons_self
      simp [pairedField, tup, selfDelim_length]
      omega
    have hTail := ih (fun g hg => hFields g (List.mem_cons_of_mem _ hg))
    simp only [tup, List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul] at *
    omega

private def allRun (header : Str) (fields : List Str) :
    let input := selfDelim header ++ tup fields
    let out := tup (fields.map (pairedField header))
    Run (cfg (.read true) (live input [] []).store) (final out) (30 * (input.length + 1) ^ 2) := by
  let input := selfDelim header ++ tup fields
  let L := input.length
  let out := tup (fields.map (pairedField header))
  have hL : L = (selfDelim header).length + (tup fields).length := List.length_append
  have hHdr : header.length ≤ L := by rw [hL, selfDelim_length]; omega
  have hHead : (makeHeader header).length ≤ 2 * L := by simp only [makeHeader, pad_length, hL]; omega
  obtain ⟨hCount, hSizes⟩ := field_length_bound fields
  have hFields : ∀ f ∈ fields, f.length ≤ L := by
    intro f hf
    have := hSizes f hf
    omega
  have hLen : fields.length ≤ L := by omega
  have hRows := fieldsRun header fields [] L hHead hFields
  rw [List.append_nil] at hRows
  have hRun := thenRun (thenRun (beginRun header (tup fields)) hRows) (finishRun (makeHeader header) out)
  have hSize := (output_length_bound header fields L hHdr hFields).trans (Nat.mul_le_mul_right _ hLen)
  have hRecordTime := Nat.mul_le_mul_right (6 * (L + 1)) hLen
  change Run (cfg (.read true) (live input [] []).store) (final out) (30 * (L + 1) ^ 2)
  apply weaken hRun
  nlinarith only [hHdr, hHead, hSize, hRecordTime]

/-- Copy one framed header into each input record in order. The result is a framed
list of two-field tuples, ready for a polynomial-time record mapper. -/
theorem prependHeader_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (header : Str) (fields : List Str),
      f (selfDelim header ++ tup fields) = tup (fields.map (fun field => tup [header, field])) := by
  let I := Str × List Str
  let inp (p : I) := selfDelim p.1 ++ tup p.2
  let out (p : I) := tup (p.2.map (pairedField p.1))
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 30) ^ 3, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (cfg (.read true) (live (inp p) [] []).store)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 30 * (L + 1) ^ 2 ≤ (L + 30) ^ 3 := by
      rw [pow_succ' (L + 30) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    let h := weaken (allRun p.1 p.2) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 30) ^ 3 := h.steps_le_m
    exact ⟨t, by omega, final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program (.read true)
    30 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) = (live (inp p) [] []).store := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun header fields => hs ⟨header, fields⟩⟩

end QSampVerif.TupleSharedHeader
