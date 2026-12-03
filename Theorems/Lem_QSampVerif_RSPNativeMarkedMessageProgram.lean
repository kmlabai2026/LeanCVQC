import Theorems.Lem_QSampVerif_RSPMarkedPreparationRequest
import Theorems.Lem_QSampVerif_RSPNativeMessageProgram

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate

/-- The inputs are the original private indexed tape, the current stop
predicate, and the actual mark and family record for this retained slot. -/
def rspMarkedRuntimeInput (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (marked : Bool) (family : Option SourceDefectFamily) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, rspMarkedPolicyWord prior d marked family]

theorem rspMarkedRuntimePacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (rspMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family) =
          tup [tup [sk, rspMarkedFirstPacket A reference (sourceSubstitution prior d marked family) seed], A.secondMessage] := by
  obtain ⟨packet, hPacket, hp⟩ := rspMarkedIndexedRequestPacket_polytime hS reference
  obtain ⟨policy, hPolicy, hs⟩ := rspMarkedRequestPolicy_polytime
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let input (w : Str) := tup [field 0 w, policy (field 1 w)]
  have hInput : PolyTimeComputable input := (hField 0).tup2 (hPolicy.comp (hField 1))
  refine ⟨packet ∘ input, hPacket.comp hInput, ?_⟩
  intro C₀ d κ L bits i prior modes tape marked family hC hd hK
  let original := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let selected := sourceSubstitution prior d marked family
  let flags := rspMarkedPolicyWord prior d marked family
  let w := rspMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family
  have hFirst : field 0 w = original := hRead 0 ![original, flags]
  have hSecond : field 1 w = flags := hRead 1 ![original, flags]
  have hIn : input w = rspMarkedIndexedInput C₀ d κ L bits i modes tape selected := by
    simp only [input, hFirst, hSecond, hs, rspMarkedIndexedInput, original, selected, flags]
  change packet (input w) = _
  rw [hIn]
  exact hp _ _ _ _ _ _ _ _ _ hC hd hK

def rspMarkedRuntimeMessage {S : QFHEScheme} (κ L bits C₀ d round prior : ℕ)
    (modes : List RSPComputationMode) (tape : Str) (reference : Question 9) (marked : Bool)
    (family : Option SourceDefectFamily) : Str :=
  let i := round / 2
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  if round % 2 = 0 then
    rspMarkedFirstPacket A reference (sourceSubstitution prior d marked family) (rspAttemptCoinsAt S κ L bits i tape)
  else A.secondMessage

/-- Project the private key out of the output before driving the
prover's actual input or second question wires. -/
theorem rspMarkedRuntimeMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary (round % 2), rspMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes tape marked family]) =
          rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes tape reference marked family := by
  obtain ⟨pack, hPack, hp⟩ := rspMarkedRuntimePacket_polytime hS reference
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let first := field 1 ∘ field 0 ∘ pack
  let second := field 1 ∘ pack
  let word : Fin 2 → Str → Str := ![first, second]
  have hWord (j : Fin 2) : PolyTimeComputable (word j) := by
    fin_cases j
    · exact (hField 1).comp ((hField 0).comp hPack)
    · exact (hField 1).comp hPack
  obtain ⟨f, hf, h⟩ := finiteProgramChoice_polytime word hWord
  refine ⟨f, hf, ?_⟩
  intro C₀ d κ L bits round prior modes tape marked family hC hd hK
  let i := round / 2
  let w := rspMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family
  let j : Fin 2 := ⟨round % 2, Nat.mod_lt _ (by decide)⟩
  let A := rspIndexedRequest C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := rspMarkedFirstPacket A reference (sourceSubstitution prior d marked family) r
  have hPackEq : pack w = tup [tup [sk, msg], A.secondMessage] := hp C₀ d κ L bits i prior modes tape marked family hC hd hK
  change f (tup [unary j.val, w]) = _
  rw [h]
  by_cases hEven : round % 2 = 0
  · have hZero : j = 0 := Fin.ext hEven
    rw [hZero]
    change field 1 (field 0 (pack w)) = _
    rw [hPackEq, show field 0 (tup [tup [sk, msg], A.secondMessage]) = tup [sk, msg] from hRead 0 ![_, _],
      show field 1 (tup [sk, msg]) = msg from hRead 1 ![_, _]]
    simp only [rspMarkedRuntimeMessage, hEven, if_true]
    rfl
  · have hOdd : j = 1 := Fin.ext (show round % 2 = 1 by omega)
    rw [hOdd]
    change field 1 (pack w) = _
    rw [hPackEq, show field 1 (tup [tup [sk, msg], A.secondMessage]) = A.secondMessage from hRead 1 ![_, _]]
    simp only [rspMarkedRuntimeMessage, hEven, if_false]
    rfl

def rspMarkedRuntimeTemplate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) : Template width :=
  let original := (rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes).map (Sum.map id tape)
  let policy := [Sum.inr budget, Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))
  tuple [literal (unary (round % 2)), tuple [original, policy]]

/-- Reading a symbolic tape after wire placement agrees with reading its original coordinates. -/
theorem instantiate_tape_placement {a b : ℕ} (e : Fin a ↪ Fin b) (x : Qubits b) (w : Template a) :
    instantiate x (w.map (Sum.map id e)) = instantiate (x ∘ e) w := by
  simp only [instantiate, List.map_map]
  apply congrArg (fun f => w.map f)
  funext y
  cases y <;> rfl

theorem rspMarkedRuntimeTemplate_instantiate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (x : Qubits width)
    (f : Option SourceDefectFamily)
    (hBudget : x budget = decide (prior < d))
    (hFamily : ∀ i, x (family i) = decide (sourceDefectFamilyIndex f = i)) :
    instantiate x (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes) =
      tup [unary (round % 2),
        rspMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes (List.ofFn (x ∘ tape)) (x mark) f] := by
  simp only [rspMarkedRuntimeTemplate, instantiate_tuple, List.map_cons, List.map_nil,
    instantiate_literal, instantiate_tape_placement, rspIndexedRequestTemplate_instantiate,
    rspMarkedRuntimeInput, rspMarkedPolicyWord]
  have hFlags : instantiate x
      ([Sum.inr budget, Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))) =
      [decide (prior < d), x mark] ++ List.ofFn (fun i => decide (sourceDefectFamilyIndex f = i)) := by
    simp only [instantiate, List.map_append, List.map_cons, List.map_nil, Sum.elim_inr, hBudget, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    exact funext hFamily
  rw [hFlags]

private theorem markedPad_length {n : ℕ} (w : Template n) : (pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (pad w).length + 2 = 2 * (w.length + 1)
    omega

private theorem markedTuple_length {n : ℕ} (w : List (Template n)) :
    (tuple w).length = 2 * (w.map List.length).sum + w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((pad a ++ [Sum.inl false]) ++ tuple w).length =
      2 * (a.length + (w.map List.length).sum) + (w.length + 1)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, markedPad_length, ih]
    omega

/-- The dynamic request has the original linear-size private input and a
fixed number of additional mark and family controls. -/
theorem rspMarkedRuntimeTemplate_length_le {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) :
    (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length ≤
      40 * (size + C₀ + d + κ + L + bits + round + modes.length) + 640 := by
  simp only [rspMarkedRuntimeTemplate, rspIndexedRequestTemplate, markedTuple_length,
    List.length_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, List.length_append, List.length_ofFn,
    literal, unary, List.length_replicate, tapeBits, rspModeWord]
  omega

section MarkedMessageCircuit

open Turing BoundedStackExecution E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The actual bounded-stack machine reads the prepared marked controls
and original tape through one physical template. -/
theorem rspMarkedRuntimeMessage_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (tape : Fin size ↪ Fin width) (budget mark : Fin width)
        (family : Fin 121 → Fin width) (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode)
        (x : Qubits width) (selected : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        x budget = decide (prior < d) → (∀ i, x (family i) = decide (sourceDefectFamilyIndex selected = i)) →
        f (instantiate x (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes)) =
          rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
            (List.ofFn (x ∘ tape)) reference (x mark) selected := by
  obtain ⟨f, ⟨M⟩, h⟩ := rspMarkedRuntimeMessage_polytime hS reference
  refine ⟨f, M, ?_⟩
  intro size width tape budget mark family C₀ d κ L bits round prior modes x selected hC hd hK hBudget hFamily
  rw [rspMarkedRuntimeTemplate_instantiate tape budget mark family C₀ d κ L bits round prior modes x selected hBudget hFamily]
  exact h C₀ d κ L bits round prior modes (List.ofFn (x ∘ tape)) (x mark) selected hC hd hK

/-- The chosen public marked message occupies the native output bank;
the original tape and previous report wires remain physical spectators. -/
theorem rspMarkedRuntimeMessageCircuit_basis {f : Str → Str} {S : QFHEScheme} {size width m : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (tape : Fin size ↪ Fin width) (budget mark : Fin width) (family : Fin 121 → Fin width)
    (cap t C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode)
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (selected : Option SourceDefectFamily)
    (hMessage : f (instantiate (x ∘ P.source) (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes)) =
      rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
        (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected)
    (hZero : ∀ j, x (P.work j) = false)
    (hTime : M.time.eval (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length ≤ t)
    (hCap : (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length + t * pushMax M.tm.m ≤ cap) :
    let template := rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes
    ∃ y, runLayered (programCircuit M cap t P template) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range P.work → y j = x j) ∧
      y ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work = paddedBank cap
        (rspMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
          (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected) := by
  obtain ⟨z, hz, hOut⟩ := programCircuit_basis M cap t P _ x hZero hTime hCap
  refine ⟨Steane.replaceBits P.work x z, hz, fun j hj => Steane.replaceBits_outside _ _ _ _ hj, ?_⟩
  have hRead : Steane.replaceBits P.work x z ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work =
      z ∘ Padded.outputWire M.toTM2ComputableAux cap t := by
    funext j
    exact Steane.replaceBits_inside P.work x z (Padded.outputWire M.toTM2ComputableAux cap t j)
  rw [hRead, hOut, hMessage]

end MarkedMessageCircuit

end QSampVerif.HNTest
