import Theorems.Lem_QSampVerif_NativeGroupedOr
import Theorems.Lem_QSampVerif_NativePacketBanks

set_option autoImplicit false

namespace QSampVerif.NativePacket

open QAlgorithms QAlgorithms.Complexity
open NativeProgramInterpreter (recordWire)

private def groupedScratchWire (K C k : ℕ) : Fin (k + 4) ↪ Fin (width K C k) where
  toFun i := ⟨inputs K C + k + i.val, by
    have hi := i.isLt
    change inputs K C + k + i.val < inputs K C + NativeProgramInterpreter.width k k 5
    simp only [NativeProgramInterpreter.width]
    omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change inputs K C + k + i.val = inputs K C + k + j.val at he
    exact Fin.ext (by omega)

private theorem groupedWireSep (K C k : ℕ) (i : Fin k) (j : Fin (k + 4)) :
    outputWire K C k i ≠ groupedScratchWire K C k j := by
  intro h
  have he := congrArg Fin.val h
  change inputs K C + i.val = inputs K C + k + j.val at he
  have hi := i.isLt
  omega

private def groupedLayout (n K C k : ℕ) : NativeGroupedOr.Layout (n + width K C k) n k :=
  NativeGroupedOr.packetLayout (outputWire K C k) (groupedScratchWire K C k) (groupedWireSep K C k)

private theorem groupedInitialClean {K C k : ℕ} (ek ct : Str) (j : Fin (k + 4)) :
    initial K C k ek ct (groupedScratchWire K C k j) = false := by
  apply Steane.replaceBits_outside
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change i.val = inputs K C + k + j.val at he
  have h := i.isLt
  omega

/-- The same split-packet reconstruction supports all first-round routing lists.
Its reversible OR loader reuses the packet's initialized record and workspace region. -/
def responseGrouped {n : ℕ} (first : RoundStep n) (K C : ℕ) :
    Layered (n + width K C first.inW.length) :=
  let k := first.inW.length
  let p := width K C k
  Steane.embedCircuit (packetWire n p) (circuit K C k) ++
    NativeGroupedOr.circuit first.inW (groupedLayout n K C k) ++
    Steane.embedCircuit (coreWire n p) first.circ

theorem responseGrouped_valid {n : ℕ} (first : RoundStep n) (K C : ℕ)
    (hFirst : ∀ l ∈ first.circ, LayerOk l) :
    ∀ l ∈ responseGrouped first K C, LayerOk l := by
  intro l hl
  simp only [responseGrouped, List.mem_append] at hl
  rcases hl with (h | h) | h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (circuit_valid _ _ _) l h
  · exact NativeGroupedOr.circuit_valid _ _ l h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ hFirst l h

theorem responseGrouped_numInstr_le {n : ℕ} (first : RoundStep n) (K C : ℕ) :
    let k := first.inW.length
    numInstr (responseGrouped first K C) ≤
      (K + 1) * (C + 1) * (k * 1902058) + k * (3 + 35 * (126 * (k + 1) + 92)) +
        numInstr first.circ := by
  have hOr := NativeGroupedOr.circuit_numInstr_le first.inW (groupedLayout n K C first.inW.length)
  have hPacket := circuit_numInstr_le K C first.inW.length
  have hApp {d : ℕ} (u v : Layered d) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  simp only [responseGrouped, hApp, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_right (Nat.add_le_add hPacket hOr) _

private theorem groupedAppend {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

/-- Exact classical-fiber response for arbitrary repeated input wires and a freshly initialized packet. -/
theorem responseGrouped_run {n : ℕ} (first : RoundStep n) {K C : ℕ} (ψ : QState n) (ek ct : Str)
    (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let k := first.inW.length
    let a := initial K C k ek ct
    let m := padEnc (tup [ek, ct])
    let bank := Steane.replaceBits (outputWire K C k) a (fun i => m.getD i.val false)
    runLayered (responseGrouped first K C) (withPacket ψ a) =
      withPacket (runLayered first.circ (loadX first.inW m ψ)) bank := by
  let k := first.inW.length
  let a := initial K C k ek ct
  let m := padEnc (tup [ek, ct])
  let out := outputWire K C k
  let bank := Steane.replaceBits out a (fun i => m.getD i.val false)
  have hOut : ∀ i, bank (out i) = m.getD i.val false := Steane.replaceBits_inside _ _ _
  have hScratch : ∀ j, bank (groupedScratchWire K C k j) = false := by
    intro j
    exact (Steane.replaceBits_outside out _ _ _ (fun ⟨i, h⟩ => groupedWireSep K C k i j h)).trans
      (groupedInitialClean ek ct j)
  have hPacket := run_basis hK hC a (initial_input ek ct) (initial_records ek ct) (initial_clean ek ct)
  simp only [a, initial_result, Bool.false_xor] at hPacket
  dsimp only [responseGrouped]
  rw [groupedAppend, groupedAppend, withPacket_compute _ _ _ hPacket]
  change runLayered _ (runLayered (NativeGroupedOr.circuit first.inW (groupedLayout n K C k))
    (withPacket ψ bank)) = _
  rw [groupedLayout, NativeGroupedOr.withPacket_run _ _ _ _ m ψ bank hOut hScratch, withPacket_embed]


/-- On distinct routing lists, preserve the original circuit and its shorter CNOT transfer. -/
def responseAny {n : ℕ} (first : RoundStep n) (K C : ℕ) :
    Layered (n + width K C first.inW.length) :=
  if h : first.inW.Nodup then response first h K C else responseGrouped first K C

theorem responseAny_of_nodup {n : ℕ} (first : RoundStep n) (K C : ℕ)
    (h : first.inW.Nodup) : responseAny first K C = response first h K C := by
  simp only [responseAny, dif_pos h]

/-- Gate allowance for transferring the reconstructed packet under arbitrary routing. -/
def responseLoadCost {n : ℕ} (w : List (Fin n)) : ℕ :=
  if w.Nodup then w.length else w.length * (3 + 35 * (126 * (w.length + 1) + 92))

theorem responseLoadCost_of_nodup {n : ℕ} (w : List (Fin n)) (h : w.Nodup) :
    responseLoadCost w = w.length := if_pos h

theorem responseLoadCost_map {n m : ℕ} (w : List (Fin n)) (e : Fin n ↪ Fin m) :
    responseLoadCost (w.map e) = responseLoadCost w := by
  simp only [responseLoadCost, List.length_map, List.nodup_map_iff e.injective]

theorem responseLoadCost_le {n : ℕ} (w : List (Fin n)) :
    responseLoadCost w ≤ w.length * (3 + 35 * (126 * (w.length + 1) + 92)) := by
  unfold responseLoadCost
  split
  · conv_lhs => rw [← Nat.mul_one w.length]
    exact Nat.mul_le_mul_left _ (by omega)
  · exact le_rfl

theorem responseAny_numInstr_le {n : ℕ} (first : RoundStep n) (K C : ℕ) :
    let k := first.inW.length
    numInstr (responseAny first K C) ≤
      (K + 1) * (C + 1) * (k * 1902058) + responseLoadCost first.inW + numInstr first.circ := by
  dsimp only
  by_cases h : first.inW.Nodup
  · rw [responseAny_of_nodup _ _ _ h, responseLoadCost, if_pos h]
    exact response_numInstr_le first h K C
  · simp only [responseAny, dif_neg h, responseLoadCost, if_neg h]
    exact responseGrouped_numInstr_le first K C

theorem responseAny_run {n : ℕ} (first : RoundStep n) {K C : ℕ} (ψ : QState n) (ek ct : Str)
    (hK : ek.length ≤ K) (hC : ct.length ≤ C) :
    let k := first.inW.length
    let a := initial K C k ek ct
    let m := padEnc (tup [ek, ct])
    let bank := Steane.replaceBits (outputWire K C k) a (fun i => m.getD i.val false)
    runLayered (responseAny first K C) (withPacket ψ a) =
      withPacket (runLayered first.circ (loadX first.inW m ψ)) bank := by
  dsimp only
  by_cases h : first.inW.Nodup
  · rw [responseAny_of_nodup _ _ _ h]
    exact response_run first h ψ ek ct hK hC _ (initial_input ek ct) (initial_records ek ct)
      (initial_clean ek ct) (initial_result ek ct)
  · simp only [responseAny, dif_neg h]
    exact responseGrouped_run first ψ ek ct hK hC

end QSampVerif.NativePacket
