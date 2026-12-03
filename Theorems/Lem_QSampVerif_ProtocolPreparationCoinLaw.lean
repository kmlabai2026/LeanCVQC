import Theorems.Lem_QSampVerif_ProtocolPrivatePermutationTable
import Theorems.Lem_QSampVerif_ProtocolPriorityCoinLaw

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- A private word contains a priority table with independent exact bits
on either side. On a preparation run, these are the order and colors. -/
structure PreparationCoinSlot where
  before : ℕ
  size : ℕ
  after : ℕ

namespace PreparationCoinSlot

private def priorityWidth (s : PreparationCoinSlot) (bits : ℕ) : ℕ := s.size*(2*s.size+bits)

def width (s : PreparationCoinSlot) (bits : ℕ) : ℕ := s.before+s.priorityWidth bits+s.after

abbrev Exact (s : PreparationCoinSlot) := Qubits s.before × Qubits s.after

abbrev Order (s : PreparationCoinSlot) := Equiv.Perm (Fin s.size)

private def seedEquiv (s : PreparationCoinSlot) (bits : ℕ) :
    Qubits (s.width bits) ≃ s.Exact × Qubits (s.priorityWidth bits) :=
  (qubitsAppendEquiv (s.before+s.priorityWidth bits) s.after).trans
    (((qubitsAppendEquiv s.before (s.priorityWidth bits)).prodCongr (Equiv.refl _)).trans
      { toFun := fun ((early,p),late) => ((early,late),p)
        invFun := fun ((early,late),p) => ((early,p),late)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

/-- Interpret one fixed-width private word as the unchanged exact bits and
the permutation determined by its priority ranks. -/
def decode (s : PreparationCoinSlot) (bits : ℕ) (seed : Qubits (s.width bits)) : s.Exact × s.Order :=
  let a := s.seedEquiv bits seed
  (a.1,decodePriorityCoin s.size bits a.2)

end PreparationCoinSlot

/-- Decoding the typed run word preserves the actual order bit, color
word and trap subset selected by the verifier. -/
theorem preparationRunTapeFromWord_decoded (k : PreparationTreeKind) (ell bits : ℕ) :
    let s : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    ∀ seed : Qubits (s.width bits),
      let run := preparationRunTapeFromWord k ell bits (List.ofFn seed)
      let choice := s.decode bits seed
      run.order = choice.1.1 0 ∧ run.colors = choice.1.2 ∧
        run.trapMask = permutationSelection (by
          change k.realCopies ell ≤ k.copies ell
          unfold PreparationTreeKind.copies
          omega) choice.2 := by
  intro s seed run choice
  let raw := s.seedEquiv bits seed
  have hAt (j : ℕ) (h : j < s.width bits) : (List.ofFn seed).getD j false = seed ⟨j,h⟩ := by
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]),List.getElem_ofFn]
  have hOrder : run.order = raw.1.1 0 := by
    change (List.ofFn seed).getD 0 false = seed ⟨0,_⟩
    exact hAt 0 _
  have hColors : run.colors = raw.1.2 := by
    funext j
    change (List.ofFn seed).getD (1+k.copies ell*(2*k.copies ell+bits)+j.val) false = seed ⟨_,_⟩
    exact hAt (1+k.copies ell*(2*k.copies ell+bits)+j.val) _
  have hPriority : run.priorities = raw.2 := by
    funext j
    change (List.ofFn seed).getD (1+j.val) false = seed ⟨_,_⟩
    exact hAt (1+j.val) _
  refine ⟨hOrder,hColors,?_⟩
  unfold PreparationRunTape.trapMask
  rw [hPriority]
  rfl

/-- The first private word is the single shared trap-code permutation.
The remaining words carry the original independent preparation jobs. -/
def protocolPreparationCoinSlots (lam : ℕ) (C : TargetCircuit) : List PreparationCoinSlot :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ⟨0,3*7^v,0⟩ :: (protocolPreparationJobs lam C).map (fun job => ⟨1,job.copies ell,job.copies ell⟩)

theorem protocolPreparationCoinSlots_widths (lam : ℕ) (C : TargetCircuit) :
    (protocolPreparationCoinSlots lam C).map (fun s => s.width (protocolCoinPrecision (protocolScale lam C.encode.length))) =
      protocolPreparationCoinWidths lam C := by
  unfold protocolPreparationCoinSlots protocolPreparationCoinWidths
  simp only [List.map_cons,List.map_map,Function.comp_def,PreparationCoinSlot.width,PreparationCoinSlot.priorityWidth,
    preparationRunCoinWidth,Nat.zero_add,Nat.add_zero]

abbrev PreparationExactCoins (s : List PreparationCoinSlot) :=
  (i : Fin s.length) → PreparationCoinSlot.Exact s[i]

abbrev PreparationPermutations (s : List PreparationCoinSlot) :=
  (i : Fin s.length) → PreparationCoinSlot.Order s[i]

/-- Reindex the original contiguous interval by its independent private words. -/
def preparationSlotWords (s : List PreparationCoinSlot) (bits : ℕ) :
    Qubits (s.map (fun x => x.width bits)).sum ≃ ((i : Fin s.length) → Qubits (s[i].width bits)) :=
  let hLen : (s.map (fun x => x.width bits)).length = s.length := List.length_map _
  (indexedTapeSeeds (s.map (fun x => x.width bits))).trans
    { toFun := fun words i => words (Fin.cast hLen.symm i) ∘ Fin.cast (List.getElem_map ..).symm
      invFun := fun words i => words (Fin.cast hLen i) ∘ Fin.cast (List.getElem_map ..)
      left_inv := by intro words; funext i j; rfl
      right_inv := by intro words; funext i j; rfl }

private theorem prepTapeWords_eq_originalSegments (s : List PreparationCoinSlot) (bits : ℕ)
    (seed : Qubits (s.map (fun x => x.width bits)).sum) (earlier : Str) :
    indexedTapeSegments earlier.length (s.map (fun x => x.width bits)) (earlier++List.ofFn seed) =
      List.ofFn (fun i => List.ofFn (preparationSlotWords s bits seed i)) := by
  rw [indexedTapeSegments_eq_seedWords]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_map]
  · intro j hj hJ
    rw [List.getElem_ofFn,List.getElem_ofFn]
    let i : Fin (s.map (fun x => x.width bits)).length := ⟨j,by simpa only [List.length_ofFn] using hj⟩
    let k : Fin s.length := ⟨j,by simpa only [List.length_ofFn] using hJ⟩
    let hLen : (s.map (fun x => x.width bits)).length = s.length := List.length_map _
    have hCast : Fin.cast hLen.symm k = i := Fin.ext rfl
    let a := indexedTapeSeeds (s.map (fun x => x.width bits)) seed
    change List.ofFn (a i) = List.ofFn (a (Fin.cast hLen.symm k) ∘ Fin.cast (List.getElem_map ..).symm)
    have hWord {n m : ℕ} (hn : n = m) (word : Qubits n) :
        List.ofFn word = List.ofFn (word ∘ Fin.cast hn.symm) := by subst m; rfl
    have he := hWord (List.getElem_map ..) (a (Fin.cast hLen.symm k))
    exact (congrArg (fun t => List.ofFn (a t)) hCast).symm.trans he

/-- Decode the globally shared permutation, the individual trap selection
permutations, and the independent order and color bits from the original
contiguous private tape interval. -/
def decodePreparationCoins (s : List PreparationCoinSlot) (bits : ℕ)
    (seed : Qubits (s.map (fun x => x.width bits)).sum) : PreparationExactCoins s × PreparationPermutations s :=
  let words := preparationSlotWords s bits seed
  (fun i => (s[i].decode bits (words i)).1,fun i => (s[i].decode bits (words i)).2)

/-- The finite verifier preparation tape and the exact independent
permutations give any bounded continued experiment within one collision
allowance per original priority word. -/
theorem preparationCoinSlots_expectation_le (s : List PreparationCoinSlot) (bits : ℕ)
    (test : PreparationExactCoins s → PreparationPermutations s → ℝ)
    (hLower : ∀ e π, 0 ≤ test e π) (hUpper : ∀ e π, test e π ≤ 1) :
    let Tape := Qubits (s.map (fun x => x.width bits)).sum
    let Ideal := PreparationExactCoins s × PreparationPermutations s
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ seed : Tape, test (decodePreparationCoins s bits seed).1 (decodePreparationCoins s bits seed).2) -
      (Fintype.card Ideal : ℝ)⁻¹ * (∑ z : Ideal, test z.1 z.2)| ≤ (s.length : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Tape Ideal
  let width (i : Fin s.length) := s[i].priorityWidth bits
  let Seeds := (i : Fin s.length) → Qubits (width i)
  let E := (preparationSlotWords s bits).trans ((Equiv.piCongrRight (fun i : Fin s.length => s[i].seedEquiv bits)).trans
    { toFun := fun arr => ((fun i => (arr i).1),fun i => (arr i).2)
      invFun := fun (exactBits,seedBits) i => (exactBits i,seedBits i)
      left_inv := by intro arr; funext i; exact Prod.eta _
      right_inv := by intro arr; exact Prod.eta _ })
  have hCard : Fintype.card Tape = Fintype.card (PreparationExactCoins s × Seeds) := Fintype.card_congr E
  have hSum : (∑ seed : Tape, test (decodePreparationCoins s bits seed).1 (decodePreparationCoins s bits seed).2) =
      ∑ z : PreparationExactCoins s × Seeds, test z.1 (fun i => decodePriorityCoin s[i].size bits (z.2 i)) :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  rw [hCard,hSum]
  exact priorityCoinArray_withPrivateCoins_le s.length (fun i => s[i].size) bits test hLower hUpper

/-- The decoder uses the original indexed permutation and preparation-run
words after the earlier source, pad and measurement-mask bits. -/
theorem protocolPreparationCoinSlots_words (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    ∀ seed : Qubits (slots.map (fun s => s.width bits)).sum,
      indexedTapeSegments earlier.length (protocolPreparationCoinWidths lam C) (earlier++List.ofFn seed) =
        List.ofFn (fun i => List.ofFn (preparationSlotWords slots bits seed i)) := by
  intro bits slots seed
  have hWidths : (slots.map (fun s => s.width bits)) = protocolPreparationCoinWidths lam C :=
    protocolPreparationCoinSlots_widths lam C
  rw [← hWidths]
  exact prepTapeWords_eq_originalSegments slots bits seed earlier

/-- The shared code permutation decoded from the first private slot is
exactly the permutation the verifier uses for its physical packet charts. -/
theorem protocolPreparationCoinSlots_permutation (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let first : Fin slots.length := ⟨0,by unfold slots protocolPreparationCoinSlots; simp⟩
    ∀ seed : Qubits (slots.map (fun s => s.width bits)).sum,
      protocolPrivatePermutation lam C earlier.length (earlier++List.ofFn seed) =
        (decodePreparationCoins slots bits seed).2 first := by
  intro bits slots first seed
  let n := 3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3)
  let a := protocolPermutationTape lam C earlier.length (earlier++List.ofFn seed)
  let row := preparationSlotWords slots bits seed first
  have hRead : (indexedTapeSegments earlier.length (protocolPreparationCoinWidths lam C)
      (earlier++List.ofFn seed)).head? = some (List.ofFn a) := by
    unfold indexedTapeSegments
    have hWidths : protocolPreparationCoinWidths lam C = n*(2*n+bits) :: (protocolPreparationCoinWidths lam C).tail := rfl
    conv_lhs => rw [hWidths,List.ofFn_succ,List.head?_cons]
    rfl
  have hHead := congrArg List.head? (protocolPreparationCoinSlots_words lam C earlier seed)
  have hWord : List.ofFn a = List.ofFn row := by
    rw [hRead] at hHead
    change some (List.ofFn a) = (List.ofFn (fun i => List.ofFn (preparationSlotWords slots bits seed i))).head? at hHead
    rw [List.head?_eq_getElem?,List.getElem?_ofFn,dif_pos (show 0 < slots.length from first.isLt)] at hHead
    exact Option.some.inj hHead
  change decodePriorityCoin n bits a = decodePriorityCoin n bits ((slots[first]).seedEquiv bits row).2
  apply congrArg (decodePriorityCoin n bits)
  funext i
  let j : Fin (slots[first].width bits) := ⟨i.val,by
    have hi : i.val < n*(2*n+bits) := i.isLt
    change i.val < 0+n*(2*n+bits)+0
    omega⟩
  have hAt := congrArg (fun w : Str => w.getD i.val false) hWord
  change (List.ofFn a).getD i.val false = (List.ofFn row).getD j.val false at hAt
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn,List.getElem_ofFn] at hAt
  change a i = row j at hAt
  refine hAt.trans (congrArg row (Fin.ext ?_))
  change i.val = 0+i.val
  omega

/-- The one shared code permutation and all original preparation runs cost
only `J+1` collision allowances. The tests may be adaptive once those
coins have been sampled. -/
theorem protocolPreparationCoinSlots_expectation_le (lam : ℕ) (C : TargetCircuit) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Tape := Qubits (slots.map (fun s => s.width bits)).sum
    let Ideal := PreparationExactCoins slots × PreparationPermutations slots
    ∀ (test : PreparationExactCoins slots → PreparationPermutations slots → ℝ),
      (∀ e π, 0 ≤ test e π) → (∀ e π, test e π ≤ 1) →
      |(Fintype.card Tape : ℝ)⁻¹ * (∑ seed : Tape, test (decodePreparationCoins slots bits seed).1 (decodePreparationCoins slots bits seed).2) -
        (Fintype.card Ideal : ℝ)⁻¹ * (∑ z : Ideal, test z.1 z.2)| ≤
        ((protocolPreparationJobs lam C).length+1 : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro bits slots Tape Ideal test hLower hUpper
  have h := preparationCoinSlots_expectation_le slots bits test hLower hUpper
  have hCount : slots.length = (protocolPreparationJobs lam C).length+1 := by
    simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
  simpa only [hCount,Nat.cast_add,Nat.cast_one] using h

end

end QSampVerif
