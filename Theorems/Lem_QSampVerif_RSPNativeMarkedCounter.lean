import Theorems.Lem_QSampVerif_RSPNativeCounterFlag

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate HonestSourceEval UnaryTupleArithmetic

/-- The marked counter compiler augments the original verifier's count
record with actual attempt marks, G/B failures, and the current abort bit. -/
def rspMarkedCounterWord (kept tested won marks failures : ℕ) (aborted : Bool) : Str :=
  tup [rspCounterWord kept tested won, unary marks, unary failures, [aborted]]

theorem rspMarkedCounterWord_length (kept tested won marks failures : ℕ) (aborted : Bool) :
    (rspMarkedCounterWord kept tested won marks failures aborted).length =
      4 * (kept + tested + won) + 2 * (marks + failures) + 12 := by
  simp [rspMarkedCounterWord,rspCounterWord,tup, selfDelim_length,unary]
  omega

private def countTrue (word : Str) : Str :=
  StringTransducers.rewriteBits [] [] (fun b => if b then [true] else []) word

private theorem countTrue_polytime : PolyTimeComputable countTrue :=
  StringTransducers.rewriteBits_polytime ..

private theorem countTrue_eq (word : Str) : countTrue word = unary (word.count true) := by
  induction word with
  | nil => rfl
  | cons b tail ih =>
    cases b <;> simp_all [countTrue, StringTransducers.rewriteBits, unary, List.replicate_succ]

/-- Mark and G/B outcome wires are consumed by a single uniform polynomial
time program together with the original encrypted prefix transcript. -/
theorem rspMarkedCounter_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ (unmarked marks failures : Str) (aborted : Bool),
      g (tup [unmarked, marks, failures, [aborted]]) =
        tup [f unmarked, unary (marks.count true), unary (failures.count true), [aborted]] := by
  choose field hField hRead using (fun j : Fin 4 => tupField_polytime j)
  let fields : List (Str → Str) := [f ∘ field 0, countTrue ∘ field 1, countTrue ∘ field 2, field 3]
  have hPpt : PolyTimeComputable (fun x => tup (fields.map (fun g => g x))) := by
    apply tuple_polytime
    intro g hg
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hf.comp (hField 0)
    · exact countTrue_polytime.comp (hField 1)
    · exact countTrue_polytime.comp (hField 2)
    · exact hField 3
  refine ⟨_, hPpt, ?_⟩
  intro unmarked marks fails aborted
  have hLookup (j : Fin 4) :
      field j (tup [unmarked, marks, fails, [aborted]]) =
        (![unmarked, marks, fails, [aborted]] : Fin 4 → Str) j :=
    hRead j ![unmarked, marks, fails, [aborted]]
  simp only [fields, List.map_cons, List.map_nil, Function.comp_apply, hLookup, countTrue_eq]
  rfl

def rspMarkedCounterTemplate {width : ℕ} (original : Template width)
    (marks failures : List (Fin width)) (aborted : Fin width) : Template width :=
  tuple [original, marks.map Sum.inr, failures.map Sum.inr, [Sum.inr aborted]]

theorem rspMarkedCounterTemplate_instantiate {width : ℕ} (original : Template width)
    (marks failures : List (Fin width)) (aborted : Fin width) (x : Qubits width) :
    instantiate x (rspMarkedCounterTemplate original marks failures aborted) =
      tup [instantiate x original, marks.map x, failures.map x, [x aborted]] := by
  simp only [rspMarkedCounterTemplate, instantiate_tuple, List.map_cons, List.map_nil]
  have hm (j : List (Fin width)) : instantiate x (j.map Sum.inr) = j.map x := by
    rw [instantiate, List.map_map]
    rfl
  rw [hm, hm]
  rfl

/-- The extended exact prefix counter remains independent of the retained
quantum payload when the newly recorded bits are on other wires. -/
theorem rspMarkedCounterTemplate_payload_free {width payloadWidth : ℕ} (original : Template width)
    (marks failures : List (Fin width)) (aborted : Fin width) (payload : Fin payloadWidth ↪ Fin width)
    (hOld : ∀ a v, instantiate (Steane.replaceBits payload a v) original = instantiate a original)
    (hMarks : ∀ k ∈ marks, ∀ j, k ≠ payload j)
    (hFailures : ∀ k ∈ failures, ∀ j, k ≠ payload j) (hAbort : ∀ j, aborted ≠ payload j)
    (x : Qubits width) (v : Qubits payloadWidth) :
    instantiate (Steane.replaceBits payload x v) (rspMarkedCounterTemplate original marks failures aborted) =
      instantiate x (rspMarkedCounterTemplate original marks failures aborted) := by
  rw [rspMarkedCounterTemplate_instantiate, rspMarkedCounterTemplate_instantiate, hOld]
  have hPres (j : Fin width) (h : ∀ k, j ≠ payload k) : Steane.replaceBits payload x v j = x j :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨k, he⟩ => h k he.symm)
  have hM : marks.map (Steane.replaceBits payload x v) = marks.map x :=
    List.map_congr_left fun j hj => hPres j (hMarks j hj)
  have hF : failures.map (Steane.replaceBits payload x v) = failures.map x :=
    List.map_congr_left fun j hj => hPres j (hFailures j hj)
  rw [hM, hF, hPres _ hAbort]

theorem rspMarkedCounterWord_eq_iff (k t w m f : ℕ) (a : Bool)
    (k' t' w' m' f' : ℕ) (a' : Bool) :
    rspMarkedCounterWord k t w m f a = rspMarkedCounterWord k' t' w' m' f' a' ↔
      k = k' ∧ t = t' ∧ w = w' ∧ m = m' ∧ f = f' ∧ a = a' := by
  constructor
  · intro h
    choose field _ hField using (fun i : Fin 4 => tupField_polytime i)
    let rows : Fin 4 → Str := ![rspCounterWord k t w, unary m, unary f, [a]]
    let rows' : Fin 4 → Str := ![rspCounterWord k' t' w', unary m', unary f', [a']]
    have hEq : tup (List.ofFn rows) = tup (List.ofFn rows') := h
    have hRow (i : Fin 4) : rows i = rows' i := by
      have hs := congrArg (field i) hEq
      rw [hField i rows, hField i rows'] at hs
      exact hs
    obtain ⟨hk, ht, hw⟩ := (rspCounterWord_eq_iff k t w k' t' w').mp (hRow 0)
    refine ⟨hk, ht, hw, ?_, ?_, ?_⟩
    · simpa [rows, rows', unary] using congrArg List.length (hRow 1)
    · simpa [rows, rows', unary] using congrArg List.length (hRow 2)
    · exact List.cons.inj (hRow 3) |>.1
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- The concrete marked counter program reads the original clipped private
history and the per-attempt native report fields. -/
theorem rspMarkedCounterTemplate_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width size : ℕ} (source : Fin size ↪ Fin width) (rows : List (List (Fin width)))
        (marks failures : List (Fin width)) (aborted : Fin width)
        (clip C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip),
        2 * n = rows.length → 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let original := rspCounterTemplate source rows clip C₀ d κ L bits n modes code input
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (x ∘ source))
          (rows.map fun row => (row.map x).take clip)
        f (instantiate x (rspMarkedCounterTemplate original marks failures aborted)) =
          rspMarkedCounterWord log.retained.length log.tests log.wins
            ((marks.map x).count true) ((failures.map x).count true) (x aborted) := by
  obtain ⟨f, hf, hOld⟩ := rspCounterTemplate_polytime hS
  obtain ⟨g, hg, hNew⟩ := rspMarkedCounter_polytime hf
  refine ⟨g, hg, ?_⟩
  intro width size source rows marks failures aborted clip C₀ d κ L bits n modes code input x V hClip hRows hC hd hK
  dsimp only
  rw [rspMarkedCounterTemplate_instantiate, hNew, hOld source rows clip C₀ d κ L bits n modes code input x V hClip
    hRows hC hd hK]
  rfl

/-- The next retained position reads its actual pre-sampled mark/family
slot. The prefix program supplies the number of previous retained calls. -/
theorem rspMarkedSlot_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧
      ∀ (input : Str) (slots : List Str) (i : ℕ), f input = unary i →
        ∀ (hi : i < slots.length), g (tup [input, tup slots]) = slots[i] := by
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let encode := TicketWordAssembly.affineField 1 0
  have hEncode : PolyTimeComputable encode := TicketWordAssembly.affineField_polytime ..
  let slot := encode ∘ f ∘ field 0
  have hSlot : PolyTimeComputable slot := hEncode.comp (hf.comp (hField 0))
  refine ⟨fun w => select (slot w ++ field 1 w), hSelect.comp (hSlot.append (hField 1)), ?_⟩
  intro input slots i hIndex hi
  let word := tup [input, tup slots]
  have hFirst : field 0 word = input := hRead 0 ![input, tup slots]
  have hSecond : field 1 word = tup slots := hRead 1 ![input, tup slots]
  have hSlotEq : slot word = encNat i := by
    change encode (f (field 0 word)) = _
    rw [hFirst, hIndex]
    simp [encode, TicketWordAssembly.affineField_spec]
  have hSplit : slots = slots.take i ++ slots[i] :: slots.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change select (slot word ++ field 1 word) = slots[i]
  rw [hSlotEq, hSecond]
  conv_lhs => rw [hSplit]
  simpa only [List.length_take, Nat.min_eq_left hi.le, tup, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    using hs (slots.take i) slots[i] (tup (slots.drop (i + 1)))

/-- Compare the physically recorded previous marks with the defect
budget by a uniform classical program compatible with the native flag
compiler. The output is unary one precisely while substitutions are live. -/
theorem rspBeforeMarkBudget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (marks : Str) (d : ℕ),
      f (tup [marks, unary d]) = unary (if marks.count true < d then 1 else 0) := by
  obtain ⟨compare, hCompare, hc⟩ :=
    ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  choose field hField hRead using (fun j : Fin 2 => tupField_polytime j)
  let pack (w : Str) := tup [countTrue (field 0 w), field 1 w]
  have hPack : PolyTimeComputable pack := (countTrue_polytime.comp (hField 0)).tup2 (hField 1)
  refine ⟨compare ∘ pack, hCompare.comp hPack, ?_⟩
  intro marks d
  have hFirst : field 0 (tup [marks, unary d]) = marks := hRead 0 ![marks, unary d]
  have hSecond : field 1 (tup [marks, unary d]) = unary d := hRead 1 ![marks, unary d]
  change compare (tup [countTrue _, _]) = _
  rw [hFirst, hSecond, countTrue_eq]
  exact hc ![marks.count true, d]

section MarkedCounterEffect

open Turing BoundedStackExecution E261Clock
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Conditioning on the physical six-field counter event preserves the
exact unnormalized retained payload effect. The only new wires read are
the actual per-attempt mark, failure, and absorbing-abort records. -/
theorem rspMarkedCounterFlag_effect {f : Str → Str} {m width payloadWidth : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t kept tested won marked failed : ℕ) (abort : Bool)
    (original : Template width) (marks failures : List (Fin width)) (aborted : Fin width)
    (baseCounters : Qubits width → ℕ × ℕ × ℕ)
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin payloadWidth ↪ Fin width)
    (hOriginal : ∀ a v, instantiate (Steane.replaceBits payload a v) original = instantiate a original)
    (hMarks : ∀ k ∈ marks, ∀ j, k ≠ payload j) (hFailures : ∀ k ∈ failures, ∀ j, k ≠ payload j)
    (hAbort : ∀ j, aborted ≠ payload j)
    (hPattern : F.pattern = List.ofFn fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i),
        paddedBank cap (rspMarkedCounterWord kept tested won marked failed abort) i))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval (rspMarkedCounterTemplate original marks failures aborted).length ≤ t)
    (hCap : (rspMarkedCounterTemplate original marks failures aborted).length + t * pushMax M.tm.m ≤ cap)
    (hWidth : ∀ a : Qubits width, (f (instantiate a (rspMarkedCounterTemplate original marks failures aborted))).length ≤ cap)
    (hGoal : (rspMarkedCounterWord kept tested won marked failed abort).length ≤ cap)
    (hOutput : ∀ a : Qubits width,
      f (instantiate a (rspMarkedCounterTemplate original marks failures aborted)) =
        rspMarkedCounterWord (baseCounters a).1 (baseCounters a).2.1 (baseCounters a).2.2
          ((marks.map a).count true) ((failures.map a).count true) (a aborted))
    (ψ : QState width) (effect : Matrix (Qubits payloadWidth) (Qubits payloadWidth) ℂ) :
    let w := rspMarkedCounterTemplate original marks failures aborted
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then
      star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits width, if (baseCounters a).1 = kept ∧ (baseCounters a).2.1 = tested ∧
        (baseCounters a).2.2 = won ∧ (marks.map a).count true = marked ∧
        (failures.map a).count true = failed ∧ a aborted = abort then
          star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let w := rspMarkedCounterTemplate original marks failures aborted
  let word := rspMarkedCounterWord kept tested won marked failed abort
  dsimp only
  rw [programFlagCircuit_effect M cap t P F w word payload
    (rspMarkedCounterTemplate_payload_free original marks failures aborted payload hOriginal hMarks hFailures hAbort)
    hPattern hZeroOff hFlagsOff hTargetOff hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro a _
  have hPack : paddedBank cap (f (instantiate a w)) = paddedBank cap word ↔ f (instantiate a w) = word := by
    constructor
    · intro h
      have he := congrArg unpadBank h
      have h₁ : (f (instantiate a w)).length ≤ cap := hWidth a
      have h₂ : word.length ≤ cap := hGoal
      rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le h₁, List.take_of_length_le h₂] at he
      exact he
    · intro h
      rw [h]
  apply if_congr (hPack.trans ?_) rfl rfl
  change f (instantiate a (rspMarkedCounterTemplate original marks failures aborted)) =
    rspMarkedCounterWord kept tested won marked failed abort ↔ _
  rw [hOutput, rspMarkedCounterWord_eq_iff]

end MarkedCounterEffect

end QSampVerif.HNTest
