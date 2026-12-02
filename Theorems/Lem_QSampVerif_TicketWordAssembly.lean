import Theorems.Lem_QSampVerif_GateWordReverse
import Theorems.Lem_QSampVerif_RealTicketMatrix
import Theorems.Lem_QSampVerif_StringTransducers
import Theorems.Lem_QSampVerif_ThresholdInterleave

set_option autoImplicit false

namespace QSampVerif.TicketWordAssembly

open QAlgorithms.Complexity RealCompilerLayout

private theorem copies_eq_length (k : ℕ) (w : Str) :
    w.flatMap (fun _ => unary k) = unary (k * w.length) := by
  induction w with
  | nil => simp [unary]
  | cons b w ih =>
    simp only [List.flatMap_cons, List.length_cons, ih, Nat.mul_succ]
    rw [Nat.add_comm (k * w.length)]
    exact (List.replicate_add k (k * w.length) true).symm

/-- An affine unary output field can be computed directly without storing a binary integer. -/
def affineField (a b : ℕ) : Str → Str := StringTransducers.rewriteBits (unary b) [false] (fun _ => unary a)

theorem affineField_polytime (a b : ℕ) : PolyTimeComputable (affineField a b) :=
  StringTransducers.rewriteBits_polytime _ _ _

theorem affineField_spec (a b k : ℕ) : affineField a b (unary k) = encNat (a * k + b) := by
  unfold affineField StringTransducers.rewriteBits
  rw [copies_eq_length]
  have hLen : (unary k).length = k := by simp [unary]
  rw [hLen, Nat.add_comm (a * k)]
  unfold encNat unary
  rw [List.replicate_add]

private theorem fixedGateFromWires_polytime {k : ℕ} (field : Fin k → Str → Str)
    (hField : ∀ j, PolyTimeComputable (field j)) (g : RealInstr k) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (w : Str) (n : ℕ) (wire : Fin k ↪ Fin n),
        (∀ i, field i w = encNat (wire i).val) → f w = PhysicalEmitter.encodeGate (g.embed wire) := by
  cases g with
  | h i =>
    let wrap := fun w : Str => false :: w
    have hWrap : PolyTimeComputable wrap := StringTransducers.prepend_polytime [false]
    refine ⟨wrap ∘ field i, hWrap.comp (hField i), fun w n wire hWire => ?_⟩
    simp [wrap, PhysicalEmitter.encodeGate, RealInstr.embed, hWire]
  | ccz i j l =>
    let wrap := fun w : Str => true :: w
    have hWrap : PolyTimeComputable wrap := StringTransducers.prepend_polytime [true]
    have hWires := (hField i).append ((hField j).append (hField l))
    refine ⟨wrap ∘ (fun w => field i w ++ (field j w ++ field l w)), hWrap.comp hWires,
      fun w n wire hWire => ?_⟩
    simp [wrap, PhysicalEmitter.encodeGate, RealInstr.embed, hWire, List.append_assoc]

/-- Serialize a fixed real-gate template given one polynomial-time unary field encoder
for each of its wire parameters. -/
theorem fixedWordFromWires_polytime {k : ℕ} (field : Fin k → Str → Str)
    (hField : ∀ j, PolyTimeComputable (field j)) (word : List (RealInstr k)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (w : Str) (n : ℕ) (wire : Fin k ↪ Fin n),
        (∀ i, field i w = encNat (wire i).val) → f w = PhysicalEmitter.encodeWord (word.map (RealInstr.embed wire)) := by
  induction word with
  | nil =>
    let f := StringTransducers.rewriteBits [] [] (fun _ => [])
    have hF : PolyTimeComputable f := StringTransducers.rewriteBits_polytime ..
    refine ⟨f, hF, fun w n wire hWire => ?_⟩
    simp [f, StringTransducers.rewriteBits, PhysicalEmitter.encodeWord]
  | cons g gs ih =>
    obtain ⟨head, hHead, hHeadSpec⟩ := fixedGateFromWires_polytime field hField g
    obtain ⟨tail, hTail, hTailSpec⟩ := ih
    refine ⟨fun w => head w ++ tail w, hHead.append hTail, fun w n wire hWire => ?_⟩
    change head w ++ tail w = _
    rw [hHeadSpec w n wire hWire, hTailSpec w n wire hWire]
    rfl

/-- Serialize any fixed real-gate template whose wires have a common affine shift. -/
theorem fixedShiftedWord_polytime {k : ℕ} (a b : ℕ) (word : List (RealInstr k)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits n : ℕ) (wire : Fin k ↪ Fin n),
        (∀ i, (wire i).val = a * bits + (b + i.val)) →
        f (unary bits) = PhysicalEmitter.encodeWord (word.map (RealInstr.embed wire)) := by
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime (fun i => affineField a (b + i.val))
    (fun _ => affineField_polytime ..) word
  refine ⟨f, hf, fun bits n wire hWire => hs (unary bits) n wire (fun i => ?_)⟩
  rw [affineField_spec, hWire]

private def branchWires (bits : ℕ) : Fin 5 ↪ Fin (width bits) where
  toFun i := ⟨3 * bits + (5 + i.val), by unfold width; omega⟩
  inj' := by
    intro i j hij
    have h := congrArg Fin.val hij
    apply Fin.ext
    change 3 * bits + (5 + i.val) = 3 * bits + (5 + j.val) at h
    omega

private def branchTemplate (i : Fin 6) : List (RealInstr 5) := realTicketBranchWord 0 1 2 3 4 i

private theorem embed_czWord {m n : ℕ} (w : Fin m ↪ Fin n) (i j a : Fin m) :
    (RealInstr.czWord i j a).map (RealInstr.embed w) = RealInstr.czWord (w i) (w j) (w a) := rfl

private theorem branchTemplate_spec (bits : ℕ) (i : Fin 6) :
    (branchTemplate i).map (RealInstr.embed (branchWires bits)) =
      realTicketBranchWord (comparator bits ⟨3 * (bits + 1) + 2, by omega⟩)
        (data bits) (phase bits) (zero bits) (spare bits) i := by
  have h₀ : branchWires bits 0 = comparator bits ⟨3 * (bits + 1) + 2, by omega⟩ := by
    apply Fin.ext
    change 3 * bits + (5 + 0) = 3 * (bits + 1) + 2
    omega
  have h₁ : branchWires bits 1 = data bits := by
    apply Fin.ext
    change 3 * bits + (5 + 1) = 3 * (bits + 1) + 3
    omega
  have h₂ : branchWires bits 2 = phase bits := by
    apply Fin.ext
    change 3 * bits + (5 + 2) = 3 * (bits + 1) + 4
    omega
  have h₃ : branchWires bits 3 = zero bits := by
    apply Fin.ext
    change 3 * bits + (5 + 3) = 3 * (bits + 1) + 5
    omega
  have h₄ : branchWires bits 4 = spare bits := by
    apply Fin.ext
    change 3 * bits + (5 + 4) = 3 * (bits + 1) + 6
    omega
  fin_cases i <;> simp [branchTemplate, realTicketBranchWord, RealInstr.zWord, RealInstr.xWord,
    RealInstr.cxWord, embed_czWord, RealInstr.embed, h₀, h₁, h₂, h₃, h₄]

/-- Serialize the fixed signed branch operation at whichever precision is provided. -/
theorem branchCode_polytime (i : Fin 6) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ,
      f (unary bits) = PhysicalEmitter.encodeWord
        (realTicketBranchWord (comparator bits ⟨3 * (bits + 1) + 2, by omega⟩)
          (data bits) (phase bits) (zero bits) (spare bits) i) := by
  obtain ⟨f, hf, hs⟩ := fixedShiftedWord_polytime 3 5 (branchTemplate i)
  refine ⟨f, hf, fun bits => ?_⟩
  rw [hs bits _ (branchWires bits) (fun _ => rfl), branchTemplate_spec]

/-- The reversible comparator word for one ticket interval. -/
def intervalCircuit (bits : ℕ) (i : Fin 6) : List ReversibleBitGate :=
  intervalFlagGates (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)

private theorem interval_wires (bits : ℕ) (i : Fin 6) :
    ∀ g ∈ intervalCircuit bits i, ∀ k ∈ g.wires, k < 3 * (bits + 1) + 3 := by
  intro g hg k hk
  have h := intervalFlagGates_wires (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
    (DyadicTickets.lowerBits_length bits i).le (DyadicTickets.upperBits_length bits i).le g hg k hk
  omega

/-- Given the interval word, compile its forward and reverse programs, and insert the
precisely placed signed branch. Every word here uses the verified concrete gate format. -/
theorem controlledCode_polytime (i : Fin 6)
    (hInterval : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = ComparatorEmitter.encodeWord (intervalCircuit bits i)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = PhysicalEmitter.encodeWord
        (realTicketControlledWord bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits) i) := by
  obtain ⟨int, hInt, hi⟩ := hInterval
  obtain ⟨rev, hRev, hr⟩ := GateWordReverse.reverseReversible_polytime
  obtain ⟨emit, hEmit, he⟩ := PhysicalEmitter.emitWord_polytime
  obtain ⟨branch, hBranch, hb⟩ := branchCode_polytime i
  let index₀ := affineField 3 8
  let index₁ := affineField 3 9
  let withIndices (g : Str → Str) (w : Str) := index₀ w ++ (index₁ w ++ g w)
  have hp (g : Str → Str) (hg : PolyTimeComputable g) : PolyTimeComputable (withIndices g) :=
    (affineField_polytime 3 8).append ((affineField_polytime 3 9).append hg)
  let forward := emit ∘ withIndices int
  let backward := emit ∘ withIndices (rev ∘ int)
  have hf : PolyTimeComputable forward := hEmit.comp (hp int hInt)
  have hg : PolyTimeComputable backward := hEmit.comp (hp (rev ∘ int) (hRev.comp hInt))
  refine ⟨fun w => forward w ++ (branch w ++ backward w), hf.append (hBranch.append hg), fun bits hBits => ?_⟩
  have hZero : index₀ (unary bits) = encNat (zero bits).val := by
    dsimp only [index₀]
    rw [affineField_spec]
    congr 1
  have hSpare : index₁ (unary bits) = encNat (spare bits).val := by
    dsimp only [index₁]
    rw [affineField_spec]
    congr 1
  have hIn (word : List ReversibleBitGate) (hInRange : ∀ g ∈ word, ∀ k ∈ g.wires, k < 3 * (bits + 1) + 3) :
      emit (encNat (zero bits).val ++ (encNat (spare bits).val ++ ComparatorEmitter.encodeWord word)) =
        PhysicalEmitter.encodeWord (ReversibleBitGate.compileReal (comparator bits) (zero bits) (spare bits) word) := by
    rw [← List.append_assoc]
    change emit (PhysicalEmitter.input (zero bits).val (spare bits).val word) = _
    rw [he]
    exact PhysicalEmitter.emitWord_compileReal_eq (by unfold width; omega) _ _ word hInRange
  simp only [forward, backward, withIndices, Function.comp_def, hZero, hSpare, hi bits hBits, hb, hr]
  rw [hIn _ (interval_wires bits i), hIn _ (fun g hg => interval_wires bits i g (List.mem_reverse.mp hg))]
  simp [realTicketControlledWord, intervalCircuit, PhysicalEmitter.encodeWord, List.flatMap_append, List.append_assoc]

/-- A uniform serializer for a precision-indexed H/CCZ word on the compiler layout. -/
def WordComputable (word : (bits : ℕ) → List (RealInstr (width bits))) : Prop :=
  ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
    f (unary bits) = PhysicalEmitter.encodeWord (word bits)

theorem WordComputable.append {left right : (bits : ℕ) → List (RealInstr (width bits))}
    (hLeft : WordComputable left) (hRight : WordComputable right) :
    WordComputable (fun bits => left bits ++ right bits) := by
  obtain ⟨f, hf, hs⟩ := hLeft
  obtain ⟨g, hg, ht⟩ := hRight
  exact ⟨fun w => f w ++ g w, hf.append hg, fun bits hBits => by
    simp [hs bits hBits, ht bits hBits, PhysicalEmitter.encodeWord, List.flatMap_append]⟩

theorem WordComputable.reverse {word : (bits : ℕ) → List (RealInstr (width bits))}
    (hWord : WordComputable word) : WordComputable (fun bits => (word bits).reverse) := by
  obtain ⟨f, hf, hs⟩ := hWord
  obtain ⟨rev, hRev, hr⟩ := GateWordReverse.reverseReal_polytime
  exact ⟨rev ∘ f, hRev.comp hf, fun bits hBits => by simp [hs bits hBits, hr]⟩

/-- Combine the six verified interval serializers and the fixed branch operations. -/
theorem selectCode_polytime
    (hIntervals : ∀ i : Fin 6, ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ bits : ℕ, 3 ≤ bits →
      f (unary bits) = ComparatorEmitter.encodeWord (intervalCircuit bits i)) : WordComputable tSelectWord := by
  let branch (i : Fin 6) (bits : ℕ) :=
    realTicketControlledWord bits (comparator bits) (data bits) (phase bits) (zero bits) (spare bits) i
  have hBranch (i : Fin 6) : WordComputable (branch i) := controlledCode_polytime i (hIntervals i)
  have hJoin (ids : List (Fin 6)) : WordComputable (fun bits => ids.flatMap (fun i => branch i bits)) := by
    induction ids with
    | nil =>
      exact ⟨StringTransducers.rewriteBits [] [] (fun _ => []),
        StringTransducers.rewriteBits_polytime ..,
        fun bits _ => by simp [StringTransducers.rewriteBits, PhysicalEmitter.encodeWord]⟩
    | cons i ids ih => exact WordComputable.append (hBranch i) ih
  have hWord : tSelectWord = fun bits => (List.finRange 6).flatMap (fun i => branch i bits) := by
    funext bits
    simp only [tSelectWord, realTicketSelectorWord, List.ofFn_eq_map, List.flatMap, branch]
  rw [hWord]
  exact hJoin (List.finRange 6)

/-- Serialize the full six-way selector directly from unary precision. -/
theorem effectiveSelectCode_polytime : WordComputable tSelectWord :=
  selectCode_polytime ThresholdInterleave.comparatorFromPrecision_polytime

/-- Assemble the exact amplified T word from the ticket preparation, selector,
reflection, and sign words. Forward and adjoint words use one gate-record format. -/
theorem amplifiedCode_polytime (hPrep : WordComputable (fun bits => prepareTicketWord (tickets bits)))
    (hSelect : WordComputable tSelectWord) (hReflect : WordComputable reflectionWord)
    (hMinus : WordComputable minusWord) : WordComputable amplifiedTWord := by
  have hBlock : WordComputable tBlockWord := WordComputable.append (WordComputable.append hPrep hSelect) (WordComputable.reverse hPrep)
  exact WordComputable.append (WordComputable.append (WordComputable.append (WordComputable.append (WordComputable.append hBlock hReflect)
    (WordComputable.reverse hBlock)) hReflect) hBlock) hMinus

end QSampVerif.TicketWordAssembly
