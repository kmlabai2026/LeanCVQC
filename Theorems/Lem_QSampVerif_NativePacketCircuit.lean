import Theorems.Lem_QSampVerif_NativePacketLayout

set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)
open scoped Classical

abbrev Lengths (keyCap cipherCap : ℕ) := Fin (keyCap + 1) × Fin (cipherCap + 1)

abbrev width (keyCap cipherCap outputs : ℕ) :=
  inputs keyCap cipherCap + NativeProgramInterpreter.width outputs outputs 5

def inputWire (keyCap cipherCap outputs : ℕ) :
    Fin (inputs keyCap cipherCap) ↪ Fin (width keyCap cipherCap outputs) := Fin.castAddEmb _

def outputWire (keyCap cipherCap outputs : ℕ) : Fin outputs ↪ Fin (width keyCap cipherCap outputs) :=
  (NativeProgramInterpreter.dataWire outputs outputs 5).trans (Fin.natAddEmb _)

private def layout {keyCap cipherCap : ℕ} (outputs : ℕ) (p : Lengths keyCap cipherCap) :
    NativeRoutedLookup.Layout (width keyCap cipherCap outputs) (inputs keyCap cipherCap) outputs 5 :=
  NativeRoutedLookup.onBanks (fun i j => slotRoute p.1 p.2 i.val j)

private def candidateCircuit {keyCap cipherCap : ℕ} (outputs : ℕ) (p : Lengths keyCap cipherCap) :
    Layered (width keyCap cipherCap outputs) :=
  NativeRoutedLookup.circuit (layout outputs p) (fun i => slotTable p.1 p.2 i.val)

private def choices (keyCap cipherCap : ℕ) : List (Lengths keyCap cipherCap) :=
  (List.finRange (keyCap + 1)).product (List.finRange (cipherCap + 1))

/-- A fixed native circuit reconstructs the exact first prover packet after
the CPA challenger supplies its two strings in separate rounds. -/
def circuit (keyCap cipherCap outputs : ℕ) : Layered (width keyCap cipherCap outputs) :=
  (choices keyCap cipherCap).flatMap (candidateCircuit outputs)

theorem circuit_valid (keyCap cipherCap outputs : ℕ) : ∀ l ∈ circuit keyCap cipherCap outputs, LayerOk l := by
  intro l hl
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hl
  exact NativeRoutedLookup.circuit_valid _ _ l hp

theorem circuit_numInstr_le (keyCap cipherCap outputs : ℕ) :
    numInstr (circuit keyCap cipherCap outputs) ≤
      (keyCap + 1) * (cipherCap + 1) * (outputs * 1902058) := by
  have hCandidate (p : Lengths keyCap cipherCap) : numInstr (candidateCircuit outputs p) ≤ outputs * 1902058 := by
    have h := NativeRoutedLookup.circuit_numInstr_le (layout outputs p) (fun i => slotTable p.1 p.2 i.val)
    refine h.trans ?_
    norm_num [Nat.mul_assoc]
    omega
  have hList (ps : List (Lengths keyCap cipherCap)) :
      numInstr (ps.flatMap (candidateCircuit outputs)) ≤ ps.length * (outputs * 1902058) := by
    induction ps with
    | nil => simp [numInstr]
    | cons p ps ih =>
      have hl := hCandidate p
      simp only [List.flatMap_cons, numInstr, List.map_append, List.sum_append, List.length_cons, Nat.add_mul] at *
      omega
  have hc := hList (choices keyCap cipherCap)
  change numInstr (circuit keyCap cipherCap outputs) ≤ _ at hc
  have hLen : (choices keyCap cipherCap).length = (keyCap + 1) * (cipherCap + 1) :=
    (List.length_product (List.finRange (keyCap + 1)) (List.finRange (cipherCap + 1))).trans (by simp)
  rw [hLen] at hc
  exact hc

private theorem input_offOutput (keyCap cipherCap outputs : ℕ)
    (i : Fin (inputs keyCap cipherCap)) (j : Fin outputs) :
    inputWire keyCap cipherCap outputs i ≠ outputWire keyCap cipherCap outputs j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = inputs keyCap cipherCap + j.val at he
  have hi := i.isLt
  omega

private theorem record_offOutput (keyCap cipherCap outputs : ℕ) (i : Fin outputs) (b : Fin 5) (j : Fin outputs) :
    (Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i b) ≠
      outputWire keyCap cipherCap outputs j := by
  intro h
  have he := congrArg Fin.val h
  change inputs keyCap cipherCap + (outputs + i.val * 5 + b.val) = inputs keyCap cipherCap + j.val at he
  have hj := j.isLt
  omega

private abbrev packetWord (outputs : ℕ) (ek ct : Str) : Qubits outputs :=
  fun i => (padEnc (tup [ek, ct])).getD i.val false

variable {keyCap cipherCap outputs : ℕ}

private def actualLengths {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap) :
    Lengths keyCap cipherCap := (⟨ek.length, by omega⟩, ⟨ct.length, by omega⟩)

private noncomputable def writePacket (ek ct : Str) (x : Qubits (width keyCap cipherCap outputs)) :
    Qubits (width keyCap cipherCap outputs) :=
  Steane.replaceBits (outputWire keyCap cipherCap outputs) x
    (fun i => xor (x (outputWire keyCap cipherCap outputs i)) (packetWord outputs ek ct i))

private theorem candidate_toggle {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (p : Lengths keyCap cipherCap) (x : Qubits (width keyCap cipherCap outputs))
    (hInput : x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i j)) = false) :
    NativeRoutedLookup.toggle (layout outputs p) (fun i => slotTable p.1 p.2 i.val) x =
      if p = actualLengths hs ht then writePacket ek ct x else x := by
  have hRec (i : Fin outputs) : NativeRoutedLookup.record (layout outputs p) x i =
      fun j => ((slotRoute p.1 p.2 i.val j).map (inputWord keyCap cipherCap ek ct)).getD false := by
    funext j
    exact (NativeRoutedLookup.onBanks_record _ _ hRecords i j).trans
      (congrArg (fun u => ((slotRoute p.1 p.2 i.val j).map u).getD false) hInput)
  have hEq : (p.1.val = ek.length ∧ p.2.val = ct.length) ↔ p = actualLengths hs ht := by
    constructor
    · rintro ⟨ha, hb⟩
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  change Steane.replaceBits (outputWire keyCap cipherCap outputs) x
    (fun i => xor (x (outputWire keyCap cipherCap outputs i))
      (slotTable p.1 p.2 i.val (NativeRoutedLookup.record (layout outputs p) x i))) = _
  simp only [hRec, slotTable_input _ _ _ _ _ hs ht, hEq]
  by_cases h : p = actualLengths hs ht
  · simp only [h, if_true, writePacket]
  · simp only [if_neg h, Bool.xor_false]
    exact Steane.replaceBits_restrict _ _

private theorem run_choices {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (x : Qubits (width keyCap cipherCap outputs))
    (hInput : x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i j)) = false)
    (hClean : ¬NativeProgramInterpreter.dirty (x ∘ Fin.natAddEmb (inputs keyCap cipherCap)))
    (ps : List (Lengths keyCap cipherCap)) (hNo : ps.Nodup) :
    runLayered (ps.flatMap (candidateCircuit outputs)) (basisAmplitudes x) =
      basisAmplitudes (if actualLengths hs ht ∈ ps then writePacket ek ct x else x) := by
  induction ps generalizing x with
  | nil => simp [runLayered]
  | cons p ps ih =>
    rcases List.nodup_cons.mp hNo with ⟨hpNo, hps⟩
    have hAppend (a b : Layered (width keyCap cipherCap outputs)) (ψ : QState (width keyCap cipherCap outputs)) :
        runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
    have hCleanP : ¬NativeRoutedLookup.dirty (layout outputs p) x := hClean
    rw [List.flatMap_cons, hAppend, candidateCircuit, NativeRoutedLookup.run_basis _ _ _ hCleanP,
      candidate_toggle hs ht p x hInput hRecords]
    by_cases hp : p = actualLengths hs ht
    · subst p
      let p := actualLengths hs ht
      have hi : writePacket ek ct x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct := by
        rw [← hInput]
        funext j
        change writePacket ek ct x (inputWire keyCap cipherCap outputs j) = x (inputWire keyCap cipherCap outputs j)
        unfold writePacket
        exact Steane.replaceBits_outside (outputWire keyCap cipherCap outputs) _ _ _
          (fun ⟨i, he⟩ => input_offOutput _ _ _ j i he.symm)
      have hr (i b) :
          writePacket ek ct x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i b)) = false := by
        unfold writePacket
        rw [Steane.replaceBits_outside (outputWire keyCap cipherCap outputs) _ _ _
          (fun ⟨j, he⟩ => record_offOutput _ _ _ i b j he.symm), hRecords]
      have hd : ¬NativeRoutedLookup.dirty (layout outputs p) (writePacket ek ct x) := by
        have h := NativeRoutedLookup.toggle_dirty (layout outputs p) (fun i => slotTable p.1 p.2 i.val) x
        rw [candidate_toggle hs ht p x hInput hRecords, if_pos rfl] at h
        exact fun he => hClean (h.mp he)
      simp only [if_true, List.mem_cons, true_or]
      rw [ih _ hi hr hd hps, if_neg hpNo]
    · rw [if_neg hp, ih _ hInput hRecords hClean hps]
      simp [List.mem_cons, Ne.symm hp]

/-- With initialized records and scratch, the full circuit writes exactly the
packet that the literal verifier would load into the prover's first invocation. -/
theorem run_basis {ek ct : Str} (hs : ek.length ≤ keyCap) (ht : ct.length ≤ cipherCap)
    (x : Qubits (width keyCap cipherCap outputs))
    (hInput : x ∘ inputWire keyCap cipherCap outputs = inputWord keyCap cipherCap ek ct)
    (hRecords : ∀ i j, x ((Fin.natAddEmb (inputs keyCap cipherCap)) (recordWire outputs outputs 5 i j)) = false)
    (hClean : ¬NativeProgramInterpreter.dirty (x ∘ Fin.natAddEmb (inputs keyCap cipherCap))) :
    runLayered (circuit keyCap cipherCap outputs) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits (outputWire keyCap cipherCap outputs) x
        (fun i => xor (x (outputWire keyCap cipherCap outputs i)) ((padEnc (tup [ek, ct])).getD i.val false))) := by
  have hNo : (choices keyCap cipherCap).Nodup := List.Nodup.product (List.nodup_finRange _) (List.nodup_finRange _)
  have hMem : actualLengths hs ht ∈ choices keyCap cipherCap := by
    exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  simpa only [circuit, if_pos hMem, writePacket] using
    run_choices hs ht x hInput hRecords hClean (choices keyCap cipherCap) hNo

end QSampVerif.NativePacket
