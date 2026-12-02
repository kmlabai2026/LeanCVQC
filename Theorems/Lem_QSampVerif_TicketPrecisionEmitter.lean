import Theorems.Lem_QSampVerif_UniformTargetCode
import Theorems.Lem_QSampVerif_CircuitCodeParser

set_option autoImplicit false

namespace QSampVerif.TicketPrecisionEmitter

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive Stack where
  | input | scratch | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | start | check | divide | restore
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.start, .check, .divide, .restore}
  complete k := by cases k <;> decide

private def program : Label → Stmt Stack Label
  | .start => onPop .input (fun _ => jump .check) .halt
  | .check => onPop .input (fun _ => write [(.input, true), (.output, true)] (jump .divide)) .halt
  | .divide => QSampVerif.Steane.UnaryTM2.divide .input 2 [(.scratch, true)] .divide (jump .restore)
  | .restore => sweep .scratch (fun b => [(.input, b)]) .restore (jump .check)

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (inp scratch out : ℕ) : Stacks Stack
  | .input => unary inp
  | .scratch => unary scratch
  | .output => unary out

private def live (l : Label) (n out : ℕ) : Config := cfg l (store n 0 out)

private def final (n : ℕ) : Config := ⟨none, none, store 0 0 n⟩

private def halfRun (n out : ℕ) :
    Run (live .divide n out) (live .check (n / 2) out) (2 * (n / 2 + 1)) := by
  let S := store n 0 out
  let T := store 0 (n / 2) out
  have h := divideExecution program Stack.input 2 [(Stack.scratch, true)] .divide (jump .restore)
    rfl (by decide) (by simp) S
  have hSize : (S .input).length = n := by simp [S, store, unary]
  rw [hSize, stepAux_jump] at h
  have hStore : deposit (List.replicate (n / 2) [(Stack.scratch, true)]).flatten
      (Function.update S .input []) = T := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, T, store, unary]
  rw [hStore] at h
  have hR := transferExecution program Stack.scratch .input .restore (jump .check) rfl (by decide) T
  have hRestore : Function.update (Function.update T .scratch []) Stack.input
      ((T .scratch).reverse ++ T .input) = store (n / 2) 0 out := by
    funext k
    cases k <;> simp [T, store, unary]
  rw [hRestore, stepAux_jump] at hR
  simpa [S, T, live, store, unary, two_mul] using thenRun h hR

private def checkPositiveRun (n out : ℕ) :
    Run (live .check (n + 1) out) (live .divide (n + 1) (out + 1)) 1 := by
  apply oneStep
  change some (stepAux (program .check) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write [(Stack.input, true), (Stack.output, true)] (jump Label.divide)) (some true)
    (Function.update (store (n + 1) 0 out) .input (unary n))) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private theorem clog_step (n : ℕ) (h : 0 < n) :
    Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide) (show 1 < n + 1 by omega)]
  congr 2
  omega

private def checkRun (n out : ℕ) :
    Run (live .check n out) (final (out + Nat.clog 2 (n + 1))) (6 * (n + 1)) := by
  cases n with
  | zero =>
    have hStop : Run (live .check 0 out) (final out) 1 := by
      apply oneStep
      change some (stepAux (program .check) none _) = _
      rw [program, stepAux_onPop]
      rfl
    simpa using weaken hStop (show 1 ≤ 6 * (0 + 1) by decide)
  | succ n =>
    have h := thenRun (thenRun (checkPositiveRun n out) (halfRun (n + 1) (out + 1)))
      (checkRun ((n + 1) / 2) (out + 1))
    rw [clog_step (n + 1) (by omega)]
    have hOut : out + (Nat.clog 2 ((n + 1) / 2 + 1) + 1) =
        out + 1 + Nat.clog 2 ((n + 1) / 2 + 1) := by omega
    rw [hOut]
    exact weaken h (by omega)
termination_by n
decreasing_by omega

private def logRun (n : ℕ) :
    Run (live .start n 0) (final (Nat.clog 2 n)) (7 * (n + 1)) := by
  cases n with
  | zero =>
    apply weaken (m := 1) _ (by decide)
    apply oneStep
    change some (stepAux (program .start) none _) = _
    rw [program, stepAux_onPop]
    rfl
  | succ n =>
    have hStart : Run (live .start (n + 1) 0) (live .check n 0) 1 := by
      apply oneStep
      change some (stepAux (program .start) none _) = _
      rw [program, stepAux_onPop]
      change some (stepAux (jump Label.check) (some true)
        (Function.update (store (n + 1) 0 0) .input (unary n))) = _
      rw [stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have h := thenRun hStart (checkRun n 0)
    simpa only [Nat.zero_add] using weaken h (show 1 + 6 * (n + 1) ≤ 7 * (n + 1 + 1) by omega)

/-- Compute the ceiling binary logarithm of a unary input by repeated division by two. -/
theorem clogUnary_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n : ℕ, f (unary n) = unary (Nat.clog 2 n) := by
  let inp := unary
  let out := fun n : ℕ => unary (Nat.clog 2 n)
  have hClock (n : ℕ) :
      ∃ t ≤ ((inp n).length + 7) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (live .start n 0)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out n := by
    have hLen : (inp n).length = n := by simp [inp, unary]
    have hBound : 7 * (n + 1) ≤ ((inp n).length + 7) ^ 2 := by
      rw [hLen, pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (logRun n) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp n).length + 7) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, final (Nat.clog 2 n), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .start
    7 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp n) = store n 0 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, hInit] using hClock n)
  exact ⟨f, hf, hs⟩

namespace GateCount

private inductive Stack where
  | input | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | tag (code : Fin 5) | first (isCnot : Bool) | second
  deriving DecidableEq, Fintype

private def advance (i : Fin 5) : Fin 5 := i + 1

private def afterTag (i : Fin 5) : Stmt Stack Label := jump (.first (decide (i = 4)))

private def completeGate : Stmt Stack Label := write [(.output, true)] (jump (.tag 0))

private def afterFirst (isCnot : Bool) : Stmt Stack Label :=
  if isCnot then jump .second else completeGate

private def program : Label → Stmt Stack Label
  | .tag code => countUnary .input Label.tag advance afterTag (fun _ => .halt) code
  | .first isCnot => scanUnary .input [] (.first isCnot) (afterFirst isCnot)
  | .second => scanUnary .input [] .second completeGate

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input : Str) (out : ℕ) : Stacks Stack
  | .input => input
  | .output => unary out

private def live (l : Label) (input : Str) (out : ℕ) : Config := cfg l (store input out)

private def final (out : ℕ) : Config := ⟨none, none, store [] out⟩

private theorem update_input (input rest : Str) (out : ℕ) :
    Function.update (store input out) .input rest = store rest out := by
  funext k
  cases k <;> rfl

private def readTag (tag : Fin 5) (rest : Str) (out : ℕ) :
    Run (live (.tag 0) (encNat tag.val ++ rest) out) (live (.first (decide (tag = 4))) rest out)
      (tag.val + 1) := by
  let S := store (encNat tag.val ++ rest) out
  have h := countUnaryExecution program Stack.input Label.tag advance afterTag (fun _ => .halt)
    (fun _ => rfl) 0 S tag.val rest (by simp [S, store, encNat])
  have hTag : advance^[tag.val] (0 : Fin 5) = tag := by fin_cases tag <;> decide
  rw [hTag, afterTag, stepAux_jump, update_input] at h
  exact h

private def argRun (label : Label) (done : Stmt Stack Label)
    (hProg : program label = scanUnary .input [] label done) (j out : ℕ) (rest : Str) :
    Run (live label (encNat j ++ rest) out) (stepAux done (some false) (store rest out)) (j + 1) := by
  let S := store (encNat j ++ rest) out
  have h := scanUnaryExecution program Stack.input [] label done hProg (by simp) S j rest
    (by simp [S, store, encNat])
  simpa [S, live, update_input, deposit] using h

private theorem completeGate_step (rest : Str) (out : ℕ) :
    stepAux (Γ := fun _ : Stack => Bool) completeGate (some false) (store rest out) =
      live (.tag 0) rest (out + 1) := by
  rw [completeGate, stepAux_write, stepAux_jump]
  congr 1
  funext k
  cases k <;> rfl

private def gateRun {n : ℕ} (g : Instr n) (rest : Str) (out : ℕ) :
    Run (live (.tag 0) (encInstr g ++ rest) out) (live (.tag 0) rest (out + 1))
      (encInstr g).length := by
  have hOne (tag : Fin 5) (hT : tag ≠ 4) (j : ℕ) :
      Run (live (.tag 0) ((encNat tag.val ++ encNat j) ++ rest) out)
        (live (.tag 0) rest (out + 1)) (encNat tag.val ++ encNat j).length := by
    have hTag := readTag tag (encNat j ++ rest) out
    rw [decide_eq_false hT] at hTag
    have hArg := argRun (.first false) (afterFirst false) rfl j out rest
    change Run _ (stepAux completeGate (some false) (store rest out)) _ at hArg
    rw [completeGate_step] at hArg
    simpa [encNat, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      thenRun hTag hArg
  cases g with
  | h j => exact hOne 0 (by decide) j.val
  | s j => exact hOne 1 (by decide) j.val
  | t j => exact hOne 2 (by decide) j.val
  | x j => exact hOne 3 (by decide) j.val
  | cnot j k hNe =>
    have hTag := readTag 4 (encNat j.val ++ (encNat k.val ++ rest)) out
    have hLeft := argRun (.first true) (afterFirst true) rfl j.val out (encNat k.val ++ rest)
    change Run _ (stepAux (jump .second) (some false) _) _ at hLeft
    rw [stepAux_jump] at hLeft
    have hRight := argRun .second completeGate rfl k.val out rest
    rw [completeGate_step] at hRight
    simpa [encInstr, encNat, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      thenRun (thenRun hTag hLeft) hRight

private def gatesRun {n : ℕ} (word : List (Instr n)) (out : ℕ) :
    Run (live (.tag 0) (word.flatMap encInstr) out) (live (.tag 0) [] (out + word.length))
      (word.flatMap encInstr).length := by
  induction word generalizing out with
  | nil =>
    simpa using (EvalsToInTime.refl (TM2.step program) (live (.tag 0) [] out))
  | cons g gs ih =>
    have h := thenRun (gateRun g (gs.flatMap encInstr) out) (ih (out + 1))
    have hCount : out + 1 + gs.length = out + (gs.length + 1) := by omega
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, hCount] using h

private def countRun {n : ℕ} (word : List (Instr n)) :
    Run (live (.tag 0) (word.flatMap encInstr) 0) (final word.length) ((word.flatMap encInstr).length + 1) := by
  have hStop : Run (live (.tag 0) [] word.length) (final word.length) 1 := by
    apply oneStep
    change some (stepAux (program (.tag 0)) none _) = _
    rw [program, countUnary, stepAux_onPop]
    rfl
  have h := gatesRun word 0
  simp only [Nat.zero_add] at h
  exact thenRun h hStop

/-- Count instructions in the flattened published gate encoding. -/
theorem countPolytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (word : List (Instr n)), f (word.flatMap encInstr) = unary word.length := by
  let I := (n : ℕ) × List (Instr n)
  let inp (p : I) := p.2.flatMap encInstr
  let out (p : I) := unary p.2.length
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 1) ^ 1, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (live (.tag 0) (inp p) 0)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let h := countRun p.2
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ (inp p).length + 1 := h.steps_le_m
    exact ⟨t, by rw [pow_one]; omega, final p.2.length, he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program (.tag 0)
    1 1 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) = store (inp p) 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n word => hs ⟨n, word⟩⟩

end GateCount

private theorem copies_eq_length (k : ℕ) (w : Str) :
    w.flatMap (fun _ => unary k) = unary (k * w.length) := by
  induction w with
  | nil => simp [unary]
  | cons b w ih =>
    simp only [List.flatMap_cons, List.length_cons, ih, Nat.mul_succ]
    rw [Nat.add_comm (k * w.length)]
    exact (List.replicate_add k (k * w.length) true).symm

private def mult (k : ℕ) := StringTransducers.rewriteBits [] [] (fun _ => unary k)

private theorem mult_eq (k n : ℕ) : mult k (unary n) = unary (k * n) := by
  unfold mult StringTransducers.rewriteBits
  rw [List.nil_append, List.append_nil, copies_eq_length]
  simp [unary]

private theorem securityParameter_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = unary lam := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractField_polytime 0
  refine ⟨f, hf, fun lam C => ?_⟩
  have hCode : commonInput lam C = tup [] ++ selfDelim (unary lam) ++ tup [C.encode] := rfl
  rw [hCode, hs [] rfl]

/-- Serialize the exact compiler precision from the published common input. The two
ceilings are computed by unary halving, so the machine never constructs `2^bits`. -/
theorem targetTicketBits_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = encNat (targetTicketBits lam C) := by
  obtain ⟨sec, hSec, hSecSpec⟩ := securityParameter_polytime
  obtain ⟨target, hTarget, hTargetSpec⟩ := UniformTargetCode.inputTarget_polytime
  obtain ⟨flat, hFlat, hFlatSpec⟩ := CircuitCodeParser.flattenCommonInput_polytime
  obtain ⟨count, hCount, hCountSpec⟩ := GateCount.countPolytime
  obtain ⟨clog, hClog, hClogSpec⟩ := clogUnary_polytime
  let size := StringTransducers.rewriteBits [true, true] [] (fun _ => unary 1)
  let succ := fun w : Str => true :: w
  let finish := StringTransducers.rewriteBits [] (unary 14 ++ [false]) (fun b => [b])
  let secPart := mult 4 ∘ sec
  let sizePart := mult 4 ∘ (clog ∘ (size ∘ target))
  let gatePart := mult 2 ∘ (clog ∘ (succ ∘ (count ∘ flat)))
  have hMult (k : ℕ) : PolyTimeComputable (mult k) := StringTransducers.rewriteBits_polytime _ _ _
  have hSize : PolyTimeComputable size := StringTransducers.rewriteBits_polytime _ _ _
  have hSucc : PolyTimeComputable succ := StringTransducers.prepend_polytime [true]
  have hFinish : PolyTimeComputable finish := StringTransducers.rewriteBits_polytime _ _ _
  have hpSec : PolyTimeComputable secPart := (hMult 4).comp hSec
  have hpSize : PolyTimeComputable sizePart := (hMult 4).comp (hClog.comp (hSize.comp hTarget))
  have hpGate : PolyTimeComputable gatePart := (hMult 2).comp (hClog.comp (hSucc.comp (hCount.comp hFlat)))
  refine ⟨finish ∘ (fun w => secPart w ++ (sizePart w ++ gatePart w)),
    hFinish.comp (hpSec.append (hpSize.append hpGate)), fun lam C => ?_⟩
  have hSizeSpec : size C.encode = unary (C.encode.length + 2) := by
    change unary 2 ++ C.encode.flatMap (fun _ => unary 1) ++ [] = _
    rw [copies_eq_length, Nat.one_mul, List.append_nil, Nat.add_comm C.encode.length 2]
    exact (List.replicate_add 2 C.encode.length true).symm
  have hSuccSpec : succ (unary C.circ.flatten.length) = unary (C.circ.flatten.length + 1) := rfl
  change finish (mult 4 (sec (commonInput lam C)) ++ (mult 4 (clog (size (target (commonInput lam C)))) ++
    mult 2 (clog (succ (count (flat (commonInput lam C))))))) = _
  rw [hSecSpec lam C, hTargetSpec lam C, hFlatSpec lam C, hSizeSpec, hClogSpec,
    show CircuitCodeParser.flattenCode C.circ = C.circ.flatten.flatMap encInstr from rfl,
    hCountSpec C.n C.circ.flatten, hSuccSpec, hClogSpec, mult_eq, mult_eq, mult_eq]
  change (List.replicate (4 * lam) true ++ (List.replicate (4 * Nat.clog 2 (C.encode.length + 2)) true ++
      List.replicate (2 * Nat.clog 2 (C.circ.flatten.length + 1)) true)).flatMap (fun b => [b]) ++
      (List.replicate 14 true ++ [false]) = List.replicate (targetTicketBits lam C) true ++ [false]
  simp only [List.flatMap_singleton', ← List.append_assoc, ← List.replicate_add]
  congr 2
  unfold targetTicketBits realCompilerTicketBits protocolScale
  omega

/-- The only remaining serialization premise is the real gate word. Its native
backend, target width, readout, and exact precision are all uniform. -/
theorem compiledTargetCode_polytime_ofRealCode
    (hReal : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = PhysicalEmitter.encodeWord (compiledTargetWord lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = (compiledTargetCircuit lam C).encode :=
  UniformTargetCode.compiledTargetCode_polytime targetTicketBits_polytime hReal

end QSampVerif.TicketPrecisionEmitter
