import Theorems.Lem_QSampVerif_BoundedStackNativeIteration

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open QAlgorithms QAlgorithms.Complexity Turing
open scoped Classical

noncomputable section

private theorem padEnc_present (w : Str) (i : ℕ) :
    (padEnc w)[2 * i]? = w[i]?.map (fun _ => true) := by
  induction w generalizing i with
  | nil => simp [padEnc]
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (true :: b :: padEnc w)[2 * (i + 1)]? = (b :: w)[i + 1]?.map (fun _ => true)
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, ih]

private theorem padEnc_value (w : Str) (i : ℕ) : (padEnc w)[2 * i + 1]? = w[i]? := by
  induction w generalizing i with
  | nil => simp [padEnc]
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (true :: b :: padEnc w)[2 * (i + 1) + 1]? = (b :: w)[i + 1]?
      rw [show 2 * (i + 1) + 1 = ((2 * i + 1) + 1) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, ih]

/-- The verifier's message bits in a fixed-sized bank, with zero fill past the
end of the self-identifying presence/value pairs. -/
def paddedBank (cap : ℕ) (w : Str) : Qubits (2 * cap) := fun i => (padEnc w).getD i.val false

private def pairWire {cap : ℕ} (pos : Fin cap) (bit : Fin 2) : Fin (2 * cap) :=
  ⟨2 * pos.val + bit.val, by have hp := pos.isLt; have hb := bit.isLt; omega⟩

private theorem paddedBank_present {cap : ℕ} (w : Str) (i : Fin cap) :
    paddedBank cap w (pairWire i 0) = (w[i.val]?).isSome := by
  change (padEnc w).getD (2 * i.val) false = _
  rw [List.getD_eq_getElem?_getD, padEnc_present]
  cases w[i.val]? <;> rfl

private theorem paddedBank_value {cap : ℕ} (w : Str) (i : Fin cap) :
    paddedBank cap w (pairWire i 1) = (w[i.val]?).getD false := by
  change (padEnc w).getD (2 * i.val + 1) false = _
  rw [List.getD_eq_getElem?_getD, padEnc_value]

/-- The ordered value wires of the presence/value input format. -/
def payloadWire (cap : ℕ) : Fin cap ↪ Fin (2 * cap) where
  toFun i := pairWire i 1
  inj' i j h := by
    have he := congrArg Fin.val h
    change 2 * i.val + 1 = 2 * j.val + 1 at he
    exact Fin.ext (by omega)

theorem paddedBank_payload (cap : ℕ) (w : Str) (i : Fin cap) :
    paddedBank cap w (payloadWire cap i) = w.getD i.val false := by
  rw [List.getD_eq_getElem?_getD]
  exact paddedBank_value w i

/-- Test whether a position is present in a zero-filled input bank. -/
def presenceWire (cap : ℕ) (i : Fin cap) : Fin (2 * cap) := pairWire i 0

theorem paddedBank_presence (cap : ℕ) (w : Str) (i : Fin cap) :
    paddedBank cap w (presenceWire cap i) = decide (i.val < w.length) := by
  rw [presenceWire, paddedBank_present]
  by_cases hi : i.val < w.length
  · simp [hi]
  · simp [hi]

/-- Decode the presence/value pairs of a fixed bank in their original order. -/
def unpadBank {cap : ℕ} (x : Qubits (2 * cap)) : Str :=
  (List.finRange cap).filterMap (fun i => if x (pairWire i 0) then some (x (pairWire i 1)) else none)

theorem unpadBank_paddedBank (cap : ℕ) (w : Str) : unpadBank (paddedBank cap w) = w.take cap := by
  unfold unpadBank
  have hPairs : (List.finRange cap).filterMap
      (fun i => if paddedBank cap w (pairWire i 0) then some (paddedBank cap w (pairWire i 1)) else none) =
      (List.finRange cap).filterMap (fun i => w[i.val]?) := by
    apply List.filterMap_congr
    intro i _
    rw [paddedBank_present, paddedBank_value]
    cases w[i.val]? <;> rfl
  rw [hPairs]
  clear hPairs
  induction cap generalizing w with
  | zero => rfl
  | succ cap ih =>
    cases w with
    | nil => simp
    | cons b w =>
      simp [List.finRange_succ, List.filterMap_map, ih]

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

section Codec

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

private abbrev count (cap : ℕ) := fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

def inputRegisters (cap : ℕ) (w : Str) : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
  writeRegisters (initList A.tm (w.map A.inputAlphabet.invFun))

def outputRegisters (cap : ℕ) (w : Str) : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
  writeRegisters (haltList A.tm (w.map A.outputAlphabet.invFun))

/-- The input conversion reads only the presence and value of one message bit
for each stack field. The initial label and state are constants. -/
def inputRoute (cap : ℕ) (o : Fin (count A cap)) (b : Fin 2) : Option (Fin (2 * cap)) :=
  match (fieldIndex cap).symm o with
  | .inr (.inr ⟨_, i, _⟩) => some (pairWire i b)
  | _ => none

/-- Convert a presence/value pair to the corresponding one-hot input symbol. -/
def inputTable (cap : ℕ) (o : Fin (count A cap)) (bits : Fin 2 → Bool) : Bool :=
  match (fieldIndex cap).symm o with
  | .inl l => decide (some A.tm.main = some l)
  | .inr (.inl s) => decide (some A.tm.initialState = some s)
  | .inr (.inr ⟨k, _, a⟩) =>
    if h : k = A.tm.k₀ then bits 0 && (bits 1 == A.inputAlphabet (h ▸ a)) else false

private theorem init_stack (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    (initList tm w).stk tm.k₀ = w := by
  simp [initList]

private theorem halt_stack (tm : FinTM2) (w : List (tm.Γ tm.k₁)) :
    (haltList tm w).stk tm.k₁ = w := by
  simp [haltList]

theorem inputTable_correct (cap : ℕ) (w : Str) (o : Fin (count A cap)) :
    inputTable A cap o (fun b => ((inputRoute A cap o b).map (paddedBank cap w)).getD false) =
      pack (inputRegisters A cap w) o := by
  unfold inputTable inputRoute pack
  rcases ho : (fieldIndex cap).symm o with l | (s | ⟨k, i, a⟩)
  · simp only [Function.comp_apply, ho]
    rfl
  · simp only [Function.comp_apply, ho]
    rfl
  · simp only [Function.comp_apply, ho, Option.map_some, Option.getD_some]
    by_cases hk : k = A.tm.k₀
    · subst k
      rw [dif_pos rfl, paddedBank_present, paddedBank_value]
      change (w[i.val]?.isSome && ((w[i.val]?.getD false) == A.inputAlphabet a)) =
        decide (((initList A.tm (w.map A.inputAlphabet.invFun)).stk A.tm.k₀)[i.val]? = some a)
      rw [init_stack, List.getElem?_map]
      cases h : w[i.val]? with
      | none => simp
      | some b =>
        have he : A.inputAlphabet.symm b = a ↔ b = A.inputAlphabet a := by
          constructor
          · intro hb
            rw [← hb, Equiv.apply_symm_apply]
          · intro hb
            rw [hb, Equiv.symm_apply_apply]
        simp [Equiv.invFun_as_coe, he, Bool.beq_eq_decide_eq]
    · simp [hk, fieldBit, inputRegisters, writeRegisters, writeBank, initList]

private def pairCell {cap : ℕ} (i : Fin (2 * cap)) : Fin cap := ⟨i.val / 2, by have hi := i.isLt; omega⟩

/-- Read the two stack symbols that correspond to the output values zero and one. -/
def outputRoute (cap : ℕ) (o : Fin (2 * cap)) (b : Fin 2) : Option (Fin (count A cap)) :=
  some (fieldIndex cap (.inr (.inr ⟨A.tm.k₁, pairCell o, A.outputAlphabet.symm (decide (b = 1))⟩)))

/-- An occupied output cell emits the presence marker and its original value. -/
def outputTable (cap : ℕ) (o : Fin (2 * cap)) (bits : Fin 2 → Bool) : Bool :=
  if o.val % 2 = 0 then bits 0 || bits 1 else bits 1

theorem outputTable_correct (cap : ℕ) (w : Str) (o : Fin (2 * cap)) :
    outputTable cap o (fun b => ((outputRoute A cap o b).map (pack (outputRegisters A cap w))).getD false) =
      paddedBank cap w o := by
  let i := pairCell o
  have hBit (b : Fin 2) :
      ((outputRoute A cap o b).map (pack (outputRegisters A cap w))).getD false = decide (w[i.val]? = some (decide (b = 1))) := by
    simp only [outputRoute, Option.map_some, Option.getD_some, pack, Function.comp_apply, Equiv.symm_apply_apply, fieldBit]
    change decide (((haltList A.tm (w.map A.outputAlphabet.invFun)).stk A.tm.k₁)[i.val]? =
      some (A.outputAlphabet.symm (decide (b = 1)))) = _
    rw [halt_stack, List.getElem?_map]
    cases h : w[i.val]? with
    | none => rfl
    | some z => simp [Equiv.invFun_as_coe, Option.some.injEq]
  simp only [outputTable, hBit]
  by_cases hp : o.val % 2 = 0
  · have he : o = pairWire i 0 := Fin.ext (by change o.val = 2 * (o.val / 2) + 0; omega)
    rw [if_pos hp, he, paddedBank_present]
    cases h : w[i.val]? with
    | none => simp
    | some b => cases b <;> simp
  · have he : o = pairWire i 1 := Fin.ext (by change o.val = 2 * (o.val / 2) + 1; omega)
    rw [if_neg hp, he, paddedBank_value]
    cases h : w[i.val]? with
    | none => simp
    | some b => cases b <;> simp

private theorem run_fresh_lookup {inputs outputs bits : ℕ}
    (route : Fin outputs → Fin bits → Option (Fin inputs)) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits (inputs + NativeProgramInterpreter.width outputs outputs bits))
    (hFresh : ∀ j, x ((NativeRoutedLookup.onBanks route).lookup j) = false) :
    runLayered (NativeRoutedLookup.circuit (NativeRoutedLookup.onBanks route) f) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (NativeRoutedLookup.onBanks route)) x
        (fun i => f i (fun j => ((route i j).map (x ∘ (Fin.castAddEmb _))).getD false))) := by
  have hClean : ¬NativeRoutedLookup.dirty (NativeRoutedLookup.onBanks route) x := by
    simp [NativeRoutedLookup.dirty, NativeProgramInterpreter.dirty, hFresh]
  have hResult (i : Fin outputs) : x (NativeRoutedLookup.dataWire (NativeRoutedLookup.onBanks route) i) = false :=
    hFresh _
  have hRecord (i : Fin outputs) : NativeRoutedLookup.record (NativeRoutedLookup.onBanks route) x i =
      fun j => ((route i j).map (x ∘ (Fin.castAddEmb _))).getD false :=
    funext (NativeRoutedLookup.onBanks_record route x (fun _ _ => hFresh _) i)
  have h := NativeRoutedLookup.run_basis (NativeRoutedLookup.onBanks route) f x hClean
  simpa only [NativeRoutedLookup.toggle, hResult, Bool.false_xor, hRecord] using h

/-- Fixed wires for the input message and its initial stack configuration. -/
abbrev inputCodecWidth (cap : ℕ) : ℕ :=
  2 * cap + NativeProgramInterpreter.width (count A cap) (count A cap) 2

abbrev inputCodecLayout (cap : ℕ) : NativeRoutedLookup.Layout (inputCodecWidth A cap) (2 * cap) (count A cap) 2 :=
  NativeRoutedLookup.onBanks (inputRoute A cap)

def inputCodec (cap : ℕ) : Layered (inputCodecWidth A cap) :=
  NativeRoutedLookup.circuit (inputCodecLayout A cap) (inputTable A cap)

/-- Exact Clifford+T initialization from the padded verifier-message bank. -/
theorem inputCodec_basis (cap : ℕ) (w : Str) (x : Qubits (inputCodecWidth A cap))
    (hInput : x ∘ (inputCodecLayout A cap).gather.input = paddedBank cap w)
    (hFresh : ∀ j, x ((inputCodecLayout A cap).lookup j) = false) :
    runLayered (inputCodec A cap) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (inputCodecLayout A cap)) x
        (pack (inputRegisters A cap w))) := by
  have h := run_fresh_lookup (inputRoute A cap) (inputTable A cap) x hFresh
  change runLayered (inputCodec A cap) (basisAmplitudes x) =
    basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (inputCodecLayout A cap)) x
      (fun o => inputTable A cap o (fun j => ((inputRoute A cap o j).map
        (x ∘ (inputCodecLayout A cap).gather.input)).getD false))) at h
  simpa only [hInput, inputTable_correct] using h

/-- Fixed registers for the halting stack configuration and its padded output. -/
abbrev outputCodecWidth (cap : ℕ) : ℕ :=
  count A cap + NativeProgramInterpreter.width (2 * cap) (2 * cap) 2

abbrev outputCodecLayout (cap : ℕ) : NativeRoutedLookup.Layout (outputCodecWidth A cap) (count A cap) (2 * cap) 2 :=
  NativeRoutedLookup.onBanks (outputRoute A cap)

def outputCodec (cap : ℕ) : Layered (outputCodecWidth A cap) :=
  NativeRoutedLookup.circuit (outputCodecLayout A cap) (outputTable cap)

/-- Exact Clifford+T readout into a fixed-size presence/value register. -/
theorem outputCodec_basis (cap : ℕ) (w : Str) (x : Qubits (outputCodecWidth A cap))
    (hInput : x ∘ (outputCodecLayout A cap).gather.input = pack (outputRegisters A cap w))
    (hFresh : ∀ j, x ((outputCodecLayout A cap).lookup j) = false) :
    runLayered (outputCodec A cap) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (outputCodecLayout A cap)) x
        (paddedBank cap w)) := by
  have h := run_fresh_lookup (outputRoute A cap) (outputTable cap) x hFresh
  change runLayered (outputCodec A cap) (basisAmplitudes x) =
    basisAmplitudes (Steane.replaceBits (NativeRoutedLookup.dataWire (outputCodecLayout A cap)) x
      (fun o => outputTable cap o (fun j => ((outputRoute A cap o j).map
        (x ∘ (outputCodecLayout A cap).gather.input)).getD false))) at h
  simpa only [hInput, outputTable_correct] using h

theorem inputCodec_valid (cap : ℕ) : ∀ l ∈ inputCodec A cap, LayerOk l :=
  NativeRoutedLookup.circuit_valid _ _

theorem outputCodec_valid (cap : ℕ) : ∀ l ∈ outputCodec A cap, LayerOk l :=
  NativeRoutedLookup.circuit_valid _ _

theorem inputCodec_numInstr_le (cap : ℕ) : numInstr (inputCodec A cap) ≤ 131920 * count A cap := by
  have h := NativeRoutedLookup.circuit_numInstr_le (inputCodecLayout A cap) (inputTable A cap)
  calc
    numInstr (inputCodec A cap) ≤ _ := h
    _ = 131920 * count A cap := by ring

theorem outputCodec_numInstr_le (cap : ℕ) : numInstr (outputCodec A cap) ≤ 131920 * (2 * cap) := by
  have h := NativeRoutedLookup.circuit_numInstr_le (outputCodecLayout A cap) (outputTable cap)
  calc
    numInstr (outputCodec A cap) ≤ _ := h
    _ = 131920 * (2 * cap) := by ring

end Codec

end

end QSampVerif.BoundedStackExecution
