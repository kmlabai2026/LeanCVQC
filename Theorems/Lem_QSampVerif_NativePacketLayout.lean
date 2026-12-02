import Theorems.Lem_QSampVerif_BoundedStackPaddedIO

set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open BoundedStackExecution (paddedBank paddedBank_payload presenceWire paddedBank_presence payloadWire)

abbrev inputs (keyCap cipherCap : ℕ) := 2 * keyCap + 2 * cipherCap

/-- Two incoming plaintext classical strings are kept on separate bounded banks.
The first contains the evaluation key and the second the challenge ciphertext. -/
def inputWord (keyCap cipherCap : ℕ) (ek ct : Str) : Qubits (inputs keyCap cipherCap) :=
  Fin.addCases (paddedBank keyCap ek) (paddedBank cipherCap ct)

private abbrev Symbol (keyCap cipherCap : ℕ) := Bool ⊕ Fin (inputs keyCap cipherCap)

private def substitute {I : Type*} (read : I → Bool) : Bool ⊕ I → Bool :=
  Sum.elim id read

private def symbolicSelfDelim {I : Type*} (s : List (Bool ⊕ I)) : List (Bool ⊕ I) :=
  (s.flatMap fun b => [.inl true, b]) ++ [.inl false]

private def symbolicPad {I : Type*} (s : List (Bool ⊕ I)) : List (Bool ⊕ I) :=
  s.flatMap fun b => [.inl true, b]

private theorem substitute_selfDelim {I : Type*} (read : I → Bool) (s : List (Bool ⊕ I)) :
    (symbolicSelfDelim s).map (substitute read) = selfDelim (s.map (substitute read)) := by
  induction s with
  | nil => rfl
  | cons b s ih => simpa [symbolicSelfDelim, selfDelim, substitute] using ih

private theorem substitute_pad {I : Type*} (read : I → Bool) (s : List (Bool ⊕ I)) :
    (symbolicPad s).map (substitute read) = padEnc (s.map (substitute read)) := by
  induction s with
  | nil => rfl
  | cons b s ih => simpa [symbolicPad, padEnc, substitute] using ih

private def leftWire (keyCap cipherCap : ℕ) : Fin (2 * keyCap) ↪ Fin (inputs keyCap cipherCap) :=
  Fin.castAddEmb _

private def rightWire (keyCap cipherCap : ℕ) : Fin (2 * cipherCap) ↪ Fin (inputs keyCap cipherCap) :=
  Fin.natAddEmb _

private def payloadSymbols {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I)
    (length : Fin (cap + 1)) : List (Bool ⊕ I) :=
  List.ofFn fun i : Fin length.val => .inr (w (payloadWire cap ⟨i.val, by omega⟩))

private theorem payloadSymbols_substitute {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I)
    (read : I → Bool) (s : Str) (length : Fin (cap + 1)) (hLen : length.val = s.length)
    (hRead : ∀ i, read (w i) = paddedBank cap s i) :
    (payloadSymbols w length).map (substitute read) = s := by
  have h : ∀ i : Fin length.val, read (w (payloadWire cap ⟨i.val, by omega⟩)) = s[i.val]'(by omega) := by
    intro i
    have hi : i.val < s.length := hLen ▸ i.isLt
    rw [hRead, paddedBank_payload, List.getD_eq_getElem?_getD]
    change s[i.val]?.getD false = _
    rw [List.getElem?_eq_getElem hi]
    rfl
  rw [payloadSymbols, List.map_ofFn]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hLen
  · intro i hL hR
    rw [List.getElem_ofFn]
    exact h ⟨i, by simpa [hLen] using hR⟩

private def symbolicPacket {keyCap cipherCap : ℕ}
    (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) : List (Symbol keyCap cipherCap) :=
  symbolicPad (symbolicSelfDelim (payloadSymbols (leftWire keyCap cipherCap) l) ++
    symbolicSelfDelim (payloadSymbols (rightWire keyCap cipherCap) r))

private theorem symbolicPacket_substitute {keyCap cipherCap : ℕ}
    (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) (ek ct : Str)
    (hl : l.val = ek.length) (hr : r.val = ct.length) :
    (symbolicPacket l r).map (substitute (inputWord keyCap cipherCap ek ct)) = padEnc (tup [ek, ct]) := by
  rw [symbolicPacket, substitute_pad, List.map_append, substitute_selfDelim, substitute_selfDelim,
    payloadSymbols_substitute _ _ ek l hl (fun i => by simp [inputWord, leftWire]),
    payloadSymbols_substitute _ _ ct r hr (fun i => by simp [inputWord, rightWire])]
  simp [tup]

private def readPresence {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I) (i : ℕ) : Option I :=
  if h : i < cap then some (w (presenceWire cap ⟨i, h⟩)) else none

private theorem readPresence_value {I : Type*} {cap : ℕ} (w : Fin (2 * cap) → I)
    (read : I → Bool) (s : Str) (hs : s.length ≤ cap) (i : ℕ)
    (hRead : ∀ j, read (w j) = paddedBank cap s j) :
    ((readPresence w i).map read).getD false = decide (i < s.length) := by
  unfold readPresence
  split
  · simp [hRead, paddedBank_presence]
  · simp [show ¬i < s.length by omega]

private def lengthGuard (length : ℕ) (prev curr : Bool) : Bool :=
  (length == 0 || prev) && !curr

private theorem lengthGuard_value (length actual : ℕ) :
    lengthGuard length (decide (length - 1 < actual)) (decide (length < actual)) =
      decide (length = actual) := by
  apply Bool.eq_iff_iff.mpr
  simp [lengthGuard]
  omega

/-- Four fixed presence wires check the candidate packet lengths. The fifth
lookup input is the one wire that supplies the selected slot, if it is a payload bit. -/
def slotRoute {keyCap cipherCap : ℕ} (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) (i : ℕ) :
    Fin 5 → Option (Fin (inputs keyCap cipherCap)) :=
  let slot := (symbolicPacket l r).getD i (.inl false)
  ![readPresence (leftWire keyCap cipherCap) (l.val - 1), readPresence (leftWire keyCap cipherCap) l.val,
    readPresence (rightWire keyCap cipherCap) (r.val - 1), readPresence (rightWire keyCap cipherCap) r.val,
    slot.elim (fun _ => none) some]

def slotTable {keyCap cipherCap : ℕ} (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1)) (i : ℕ)
    (rec : Fin 5 → Bool) : Bool :=
  lengthGuard l.val (rec 0) (rec 1) && lengthGuard r.val (rec 2) (rec 3) &&
    ((symbolicPacket l r).getD i (.inl false)).elim id (fun _ => rec 4)

/-- Exactly the candidate with the true lengths produces the padded packet bit.
All other length candidates toggle nothing. -/
theorem slotTable_input {keyCap cipherCap : ℕ} (l : Fin (keyCap + 1)) (r : Fin (cipherCap + 1))
    (i : ℕ) (ek ct : Str) (hKey : ek.length ≤ keyCap) (hCipher : ct.length ≤ cipherCap) :
    slotTable l r i (fun j => ((slotRoute l r i j).map (inputWord keyCap cipherCap ek ct)).getD false) =
      if l.val = ek.length ∧ r.val = ct.length then (padEnc (tup [ek, ct])).getD i false else false := by
  let read := inputWord keyCap cipherCap ek ct
  have hL : ∀ j, read (leftWire keyCap cipherCap j) = paddedBank keyCap ek j := by
    intro j
    simp [read, inputWord, leftWire]
  have hR : ∀ j, read (rightWire keyCap cipherCap j) = paddedBank cipherCap ct j := by
    intro j
    simp [read, inputWord, rightWire]
  let slot := (symbolicPacket l r).getD i (.inl false)
  change (lengthGuard l.val (((readPresence (leftWire keyCap cipherCap) (l.val - 1)).map read).getD false)
      (((readPresence (leftWire keyCap cipherCap) l.val).map read).getD false) &&
    lengthGuard r.val (((readPresence (rightWire keyCap cipherCap) (r.val - 1)).map read).getD false)
      (((readPresence (rightWire keyCap cipherCap) r.val).map read).getD false) &&
    slot.elim id (fun _ => ((slot.elim (fun _ => none) some).map read).getD false)) = _
  simp only [readPresence_value _ _ ek hKey _ hL, readPresence_value _ _ ct hCipher _ hR, lengthGuard_value]
  by_cases h : l.val = ek.length ∧ r.val = ct.length
  · have hSlot := congrArg (fun xs : List Bool => xs.getD i false) (symbolicPacket_substitute l r ek ct h.1 h.2)
    change ((symbolicPacket l r).map (substitute read)).getD i (substitute read (.inl false)) = _ at hSlot
    rw [List.getD_map] at hSlot
    rw [if_pos h, ← hSlot]
    simp only [h.1, h.2, decide_true, Bool.true_and]
    change slot.elim id (fun _ => ((slot.elim (fun _ => none) some).map read).getD false) = substitute read slot
    cases slot <;> rfl
  · simp only [if_neg h]
    rcases not_and_or.mp h with h | h
    · simp [h]
    · simp [h]

end QSampVerif.NativePacket
