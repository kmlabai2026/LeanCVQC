import Definitions.QSampVerif_CSSCodespace

/-!
# Strict measurement decoding for concatenated Steane codes

Read the seven children of each block in order. Every child must pass its
inner checks, and the three base checks must vanish on the child parities.
The returned bit is the parity of the whole block.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity
open CSS (logicalParity)
open scoped Matrix

/-- Identify the seven measured bits with a binary word and apply the three Steane checks. -/
def decodeSeven (bits : Str) : Option Bool :=
  let x : Fin 7 → ZMod 2 := fun i => if bits.getD i.val false then 1 else 0
  if checkMatrix *ᵥ x = 0 then some (logicalParity x) else none

/-- Decode a fixed number of consecutive child blocks, keeping their logical bits in order. -/
def readChildren (decode : Str → Option (Bool × Str)) : ℕ → Str → Option (Str × Str)
  | 0, rest => some ([], rest)
  | n + 1, input => do
    let (bit, rest) ← decode input
    let (bits, rest') ← readChildren decode n rest
    return (bit :: bits, rest')

/-- Check a concatenated block at the head of the input, returning its logical bit and the
unconsumed suffix on success. -/
def decodePrefix : ℕ → Str → Option (Bool × Str)
  | 0, [] => none
  | 0, bit :: rest => some (bit, rest)
  | v + 1, input => do
    let (bits, rest) ← readChildren (decodePrefix v) 7 input
    let bit ← decodeSeven bits
    return (bit, rest)

private theorem readChildren_spec {α : Type} (decode : Str → Option (Bool × Str))
    (encode : α → Str) (valid : α → Prop) [DecidablePred valid] (bit : α → Bool)
    (children : List α) (rest : Str)
    (hDecode : ∀ a ∈ children, ∀ tail,
      decode (encode a ++ tail) = if valid a then some (bit a, tail) else none) :
    readChildren decode children.length (children.flatMap encode ++ rest) =
      open Classical in
      if ∀ a ∈ children, valid a then some (children.map bit, rest) else none := by
  classical
  induction children with
  | nil => simp [readChildren]
  | cons a children ih =>
    have hHead := hDecode a (by simp) (children.flatMap encode ++ rest)
    have hTail := ih (fun b hb => hDecode b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, readChildren, List.flatMap_cons, List.append_assoc,
      hHead, List.map_cons, List.forall_mem_cons]
    by_cases ha : valid a
    · by_cases hc : ∀ b ∈ children, valid b
      · have hGood := hTail.trans (if_pos hc)
        rw [if_pos ha, if_pos (And.intro ha hc)]
        change (readChildren decode children.length (children.flatMap encode ++ rest)).bind
          (fun p => some (bit a :: p.1, p.2)) = some (bit a :: List.map bit children, rest)
        rw [hGood]
        rfl
      · have hBad := hTail.trans (if_neg hc)
        simp [ha, hc, hBad]
    · simp [ha]

private theorem logicalParity_eq {n : ℕ} (x : Fin n → ZMod 2) :
    logicalParity x = decide ((∑ i, x i) = 1) := rfl

private theorem strictDecZ_eq {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) :
    strictDecZ C x = (open Classical in if x ∈ binDual C then some (logicalParity x) else none) := by
  classical
  unfold strictDecZ
  by_cases h : x ∈ binDual C
  · have hCheck : ∀ w ∈ C, w ⬝ᵥ x = 0 := h
    rw [if_pos hCheck, if_pos h]
    simp [dotProduct, logicalParity_eq]
  · have hCheck : ¬∀ w ∈ C, w ⬝ᵥ x = 0 := h
    rw [if_neg hCheck, if_neg h]

private theorem decodePrefix_zero (x : Fin (7 ^ 0) → ZMod 2) (rest : Str) :
    decodePrefix 0 (wordStr x ++ rest) = (strictDecZ (checks 0) x).map (fun b => (b, rest)) := by
  have hx : x ∈ binDual (checks 0) := by
    intro y hy
    change y ∈ (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) at hy
    rw [(Submodule.mem_bot (ZMod 2)).mp hy, zero_dotProduct]
  rw [strictDecZ_eq, if_pos hx]
  simp [wordStr, decodePrefix, logicalParity_eq]

private theorem wordStr_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    wordStr x = (List.ofFn (id : Fin 7 → Fin 7)).flatMap (fun i => wordStr (block x i)) := by
  rw [List.flatMap_def, List.map_ofFn, wordStr, List.ofFn_mul]
  simp [wordStr, block, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem logicalParity_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    logicalParity (blockParity x) = logicalParity x := by
  change decide ((∑ i, blockParity x i) = 1) = decide ((∑ i, x i) = 1)
  have h : (∑ i, blockParity x i) = ∑ i, x i := by
    rw [← (finProdFinEquiv : Fin 7 × Fin n ≃ _).sum_comp x, Fintype.sum_prod_type]
    rfl
  rw [h]

private theorem zmod_bit (a : ZMod 2) : (if a = 1 then (1 : ZMod 2) else 0) = a := by decide +revert

private theorem logicalParity_word {n : ℕ} (x : Fin n → ZMod 2) :
    (if logicalParity x then (1 : ZMod 2) else 0) = ∑ i, x i := by
  change (if decide ((∑ i, x i) = 1) then (1 : ZMod 2) else 0) = _
  simpa using zmod_bit (∑ i, x i)

private theorem decodeSeven_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    decodeSeven (List.ofFn fun i : Fin 7 => logicalParity (block x i)) =
      (open Classical in if blockParity x ∈ binDual checkSpace then some (logicalParity x) else none) := by
  have hWord : (fun i : Fin 7 =>
      if (List.ofFn fun j : Fin 7 => logicalParity (block x j)).getD i.val false
      then (1 : ZMod 2) else 0) = blockParity x := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact logicalParity_word (block x i)
  simp only [decodeSeven, hWord, mem_binDual_checkSpace_iff, logicalParity_blocks]

set_option maxHeartbeats 1200000 in
private theorem decodePrefix_succ (v : ℕ)
    (ih : ∀ (c : Fin (7 ^ v) → ZMod 2) (tail : Str),
      decodePrefix v (wordStr c ++ tail) = (strictDecZ (checks v) c).map (fun b => (b, tail)))
    (x : Fin (7 * 7 ^ v) → ZMod 2) (rest : Str) :
    decodePrefix (v + 1) (wordStr x ++ rest) =
      (strictDecZ (concatCheck (checks v)) x).map (fun b => (b, rest)) := by
  classical
  let children := List.ofFn (id : Fin 7 → Fin 7)
  have hRead := readChildren_spec (decodePrefix v) (fun i : Fin 7 => wordStr (block x i))
    (fun i : Fin 7 => block x i ∈ binDual (checks v))
    (fun i : Fin 7 => logicalParity (block x i)) children rest (fun i _ tail => by
      rw [ih, strictDecZ_eq]
      split_ifs <;> rfl)
  have hAll : (∀ i ∈ children, block x i ∈ binDual (checks v)) ↔
      ∀ i : Fin 7, block x i ∈ binDual (checks v) := by
    exact ⟨fun h i => h i (List.mem_ofFn.mpr ⟨i, rfl⟩), fun h i _ => h i⟩
  simp only [children, List.length_ofFn, List.map_ofFn, Function.comp_id] at hRead
  rw [wordStr_blocks, decodePrefix, strictDecZ_eq]
  by_cases h : ∀ i : Fin 7, block x i ∈ binDual (checks v)
  · have hGood := hRead.trans (if_pos (hAll.mpr h))
    by_cases hb : blockParity x ∈ binDual checkSpace
    · have hAccept : x ∈ binDual (concatCheck (checks v)) :=
        (mem_binDual_checks_next_iff v x).mpr ⟨h, hb⟩
      rw [hGood, if_pos hAccept]
      change (decodeSeven (List.ofFn fun i : Fin 7 => logicalParity (block x i))).bind
        (fun b => some (b, rest)) = some (logicalParity x, rest)
      rw [decodeSeven_blocks, if_pos hb]
      rfl
    · have hReject : x ∉ binDual (concatCheck (checks v)) :=
        fun hAccept => hb ((mem_binDual_checks_next_iff v x).mp hAccept).2
      rw [hGood, if_neg hReject]
      change (decodeSeven (List.ofFn fun i : Fin 7 => logicalParity (block x i))).bind
        (fun b => some (b, rest)) = none
      rw [decodeSeven_blocks, if_neg hb]
      rfl
  · have hBad := hRead.trans (if_neg (fun hall => h (hAll.mp hall)))
    have hReject : x ∉ binDual (concatCheck (checks v)) :=
      fun hAccept => h ((mem_binDual_checks_next_iff v x).mp hAccept).1
    rw [hBad, if_neg hReject]
    rfl

private theorem cast_wordStr {n n' : ℕ} (h : n = n') (x : Fin n' → ZMod 2) :
    wordStr x = wordStr (fun i : Fin n => x (Fin.cast h i)) := by
  subst n'
  rfl

private theorem cast_strictDecZ {n n' : ℕ} (h : n = n')
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (x : Fin n' → ZMod 2) :
    strictDecZ (h ▸ C) x = strictDecZ C (fun i => x (Fin.cast h i)) := by
  subst n'
  rfl

/-- The left-to-right decoder implements the published strict Z measurement check. -/
theorem decodePrefix_strictDecZ (v : ℕ) (x : Fin (7 ^ v) → ZMod 2) (rest : Str) :
    decodePrefix v (wordStr x ++ rest) =
      (strictDecZ (checks v) x).map (fun b => (b, rest)) := by
  induction v generalizing rest with
  | zero => exact decodePrefix_zero x rest
  | succ v ih =>
    rw [checks, cast_strictDecZ, cast_wordStr (pow_succ' 7 v).symm x]
    exact decodePrefix_succ v ih (fun i => x (Fin.cast (pow_succ' 7 v).symm i)) rest

/-- The same decoder implements the strict X check, since both check spaces agree. -/
theorem decodePrefix_strictDecX (v : ℕ) (x : Fin (7 ^ v) → ZMod 2) (rest : Str) :
    decodePrefix v (wordStr x ++ rest) =
      (strictDecX (checks v) x).map (fun b => (b, rest)) :=
  decodePrefix_strictDecZ v x rest

private theorem readChildren_length (decode : Str → Option (Bool × Str)) (blockLength : ℕ)
    (hDecode : ∀ input bit rest, decode input = some (bit, rest) →
      rest.length + blockLength = input.length)
    (n : ℕ) (input bits rest : Str)
    (h : readChildren decode n input = some (bits, rest)) :
    rest.length + n * blockLength = input.length := by
  induction n generalizing input bits rest with
  | zero =>
    have hRest : input = rest := by simpa [readChildren] using (congrArg (Option.map Prod.snd) h)
    simp [hRest]
  | succ n ih =>
    cases hb : decode input with
    | none => simp [readChildren, hb] at h
    | some head =>
      rcases head with ⟨bit, mid⟩
      cases ht : readChildren decode n mid with
      | none => simp [readChildren, hb, ht] at h
      | some tail =>
        rcases tail with ⟨bs, suffix⟩
        have hRest : suffix = rest := by
          simpa [readChildren, hb, ht] using (congrArg (Option.map Prod.snd) h)
        have hHead := hDecode input bit mid hb
        have hTail := ih mid bs suffix ht
        rw [← hRest, Nat.succ_mul]
        omega

/-- A successful depth-`v` prefix decode consumes exactly one word of length `7^v`. -/
theorem decodePrefix_length {v : ℕ} {input : Str} {bit : Bool} {rest : Str}
    (h : decodePrefix v input = some (bit, rest)) :
    rest.length + 7 ^ v = input.length := by
  induction v generalizing input bit rest with
  | zero =>
    cases input with
    | nil => simp [decodePrefix] at h
    | cons b input =>
      have hRest : input = rest := by
        simpa [decodePrefix] using (congrArg (Option.map Prod.snd) h)
      simp [hRest]
  | succ v ih =>
    cases hc : readChildren (decodePrefix v) 7 input with
    | none => simp [decodePrefix, hc] at h
    | some child =>
      rcases child with ⟨bits, suffix⟩
      cases hd : decodeSeven bits with
      | none => simp [decodePrefix, hc, hd] at h
      | some b =>
        have hRest : suffix = rest := by
          simpa [decodePrefix, hc, hd] using (congrArg (Option.map Prod.snd) h)
        rw [← hRest, pow_succ']
        exact readChildren_length (decodePrefix v) (7 ^ v) (fun _ _ _ => ih) 7 input bits suffix hc

end QSampVerif.Steane
