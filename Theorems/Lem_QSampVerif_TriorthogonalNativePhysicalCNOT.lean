import Theorems.Lem_QSampVerif_TriorthogonalNativeClifford
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCNOT

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical

abbrev AmbientPacketReference {roles width ambient : ℕ} (place : Fin roles × Fin width ↪ Fin ambient) :=
  {j : Fin ambient // j ∉ Set.range place} → Bool

private noncomputable def placedPacketWires {roles width ambient : ℕ} (place : Fin roles × Fin width ↪ Fin ambient) :
    ((Fin roles × Fin width) ⊕ {j : Fin ambient // j ∉ Set.range place}) ≃ Fin ambient :=
  ((Equiv.ofInjective place place.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)

def packetBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem packetBit_xor (a b : Bool) : packetBit (xor a b) = packetBit a + packetBit b := by
  decide +revert

/-- The complete physical basis chart, retaining every omitted wire
as an untouched reference. It is an equivalence on the entire prover
core, so it applies to arbitrary entangled amplitudes. -/
noncomputable def ambientPacketBasis {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) :
    Qubits ambient ≃ RegisterBasis v roles × AmbientPacketReference place :=
  let cells := placedPacketWires place
  let chart := (Equiv.arrowCongr cells.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let index : Fin (3*7^v) ≃ Positions v := finProdFinEquiv.symm
  let packets := (Equiv.curry (Fin roles) (Fin (3*7^v)) Bool).trans
    (Equiv.piCongrRight fun _ : Fin roles => (bitsEquiv (3*7^v)).symm.trans (Equiv.arrowCongr index (Equiv.refl (ZMod 2))))
  chart.trans (packets.prodCongr (Equiv.refl _))

theorem ambientPacketBasis_used {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (r : Fin roles) (p : Positions v) :
    (ambientPacketBasis place x).1 r p = packetBit (x (place (r,finProdFinEquiv p))) := rfl

theorem ambientPacketBasis_unused {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (j : {j : Fin ambient // j ∉ Set.range place}) :
    (ambientPacketBasis place x).2 j = x j.1 := rfl

/-- Embed arbitrary packet/reference amplitudes into the original
ambient coordinate space, preserving all coherence. -/
noncomputable def ambientPacketState {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v roles → AmbientPacketReference place → ℂ) : QState ambient :=
  fun x => φ (ambientPacketBasis place x).1 (ambientPacketBasis place x).2

theorem ambientPacketState_complete {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (ψ : QState ambient) : ambientPacketState place (fun a r => ψ ((ambientPacketBasis place).symm (a,r))) = ψ := by
  funext x
  exact congrArg ψ ((ambientPacketBasis place).symm_apply_apply x)

private theorem alignedCnot_pullback {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (g : Fin 2 ↪ Fin roles) (x : Qubits ambient) :
    let c (i : Fin (3*7^v)) := place (g 0,i)
    let t (i : Fin (3*7^v)) := place (g 1,i)
    let y := (List.finRange (3*7^v)).foldr (alignedCnotPullback c t) x
    let a := ambientPacketBasis place x
    ambientPacketBasis place y = (Function.update a.1 (g 1) (a.1 (g 1) + a.1 (g 0)),a.2) := by
  intro c t y a
  have hSeparate (i j : Fin (3*7^v)) : c i ≠ t j := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (g.injective (congrArg Prod.fst (place.injective h)))
  have hTarget : Function.Injective t := fun i j h => congrArg Prod.snd (place.injective h)
  apply Prod.ext
  · funext r p
    change (ambientPacketBasis place y).1 r p = Function.update a.1 (g 1) (a.1 (g 1) + a.1 (g 0)) r p
    rw [ambientPacketBasis_used]
    by_cases h : r = g 1
    · subst r
      rw [Function.update_self]
      have he := alignedCnotColumns_target c t hTarget hSeparate (List.finRange (3*7^v))
        (List.nodup_finRange _) x (finProdFinEquiv p) (List.mem_finRange _)
      change y (t (finProdFinEquiv p)) = _ at he
      change packetBit (y (t (finProdFinEquiv p))) =
        (ambientPacketBasis place x).1 (g 1) p + (ambientPacketBasis place x).1 (g 0) p
      rw [he,ambientPacketBasis_used,ambientPacketBasis_used,packetBit_xor]
    · rw [Function.update_of_ne h]
      have hOff (j : Fin (3*7^v)) (_ : j ∈ List.finRange (3*7^v)) : place (r,finProdFinEquiv p) ≠ t j :=
        fun he => h (congrArg Prod.fst (place.injective he))
      have he := alignedCnotColumns_preserve c t (List.finRange (3*7^v)) x (place (r,finProdFinEquiv p)) hOff
      change y (place (r,finProdFinEquiv p)) = _ at he
      change packetBit (y (place (r,finProdFinEquiv p))) = (ambientPacketBasis place x).1 r p
      rw [he,ambientPacketBasis_used]
  · funext r
    change (ambientPacketBasis place y).2 r = (ambientPacketBasis place x).2 r
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact alignedCnotColumns_preserve c t (List.finRange (3*7^v)) x r.1
      (fun j _ h => r.2 ⟨(g 1,j),h.symm⟩)

/-- The literal placed bitwise CNOT implements exactly the ciphertext
packet pullback on the complete ambient basis. -/
theorem alignedCnotPacketEval_run {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (g : Fin 2 ↪ Fin roles) (φ : RegisterBasis v roles → AmbientPacketReference place → ℂ) :
    runLayered (packetCliffordEval [PacketGate.cnot g] [] place).circ (ambientPacketState place φ) =
      ambientPacketState place (physicalCNOTAt g φ) := by
  let c (i : Fin (3*7^v)) := place (g 0,i)
  let t (i : Fin (3*7^v)) := place (g 1,i)
  have h (i : Fin (3*7^v)) : c i ≠ t i := fun he =>
    (by decide : (0 : Fin 2) ≠ 1) (g.injective (congrArg Prod.fst (place.injective he)))
  have hCircuit : (packetCliffordEval [PacketGate.cnot g] [] place).circ =
      (List.finRange (3*7^v)).map (fun i => [.cnot (c i) (t i) (h i)]) := by
    rw [packetCliffordEval_circuit]
    simp only [List.flatMap_singleton,List.ofFn_eq_map]
    rfl
  funext x
  rw [hCircuit]
  have hRun := runAlignedCnotColumns c t h (List.finRange (3*7^v)) (ambientPacketState place φ) x
  refine hRun.trans ?_
  let y := (List.finRange (3*7^v)).foldr (alignedCnotPullback c t) x
  change φ (ambientPacketBasis place y).1 (ambientPacketBasis place y).2 = _
  rw [show ambientPacketBasis place y = _ from alignedCnot_pullback place g x]
  rfl

/-- A chronological placed packet CNOT word is exactly the physical
ciphertext circuit used in the native Section 10 analysis. -/
theorem packetCnotWordEval_run {v roles ambient : ℕ} (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (gs : List (Fin 2 ↪ Fin roles)) (reads : List (Fin roles))
    (φ : RegisterBasis v roles → AmbientPacketReference place → ℂ) :
    runLayered (packetCliffordEval (gs.map PacketGate.cnot) reads place).circ (ambientPacketState place φ) =
      ambientPacketState place (runAddressedCnotCipher id gs φ) := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    let a : Layered ambient := (packetCliffordEval [PacketGate.cnot g] [] place).circ
    let b : Layered ambient := (packetCliffordEval (gs.map PacketGate.cnot) reads place).circ
    have hAppend : (packetCliffordEval ((g::gs).map PacketGate.cnot) reads place).circ = a ++ b := by
      simp only [a,b,packetCliffordEval_circuit,List.map_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    have hRun : runLayered (a ++ b) (ambientPacketState place φ) =
        runLayered b (runLayered a (ambientPacketState place φ)) := List.foldl_append ..
    have hA : runLayered a (ambientPacketState place φ) = ambientPacketState place (physicalCNOTAt g φ) :=
      alignedCnotPacketEval_run place g φ
    rw [hAppend]
    change runLayered (a ++ b) (ambientPacketState place φ) = _
    rw [hRun,hA]
    exact ih (physicalCNOTAt g φ)

theorem nativeOuterEncoderEval_run {v ambient : ℕ} (place : Fin 42 × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v 42 → AmbientPacketReference place → ℂ) :
    runLayered (nativeOuterEncoderEval place).circ (ambientPacketState place φ) =
      ambientPacketState place (runThreeBlockCnot outerEncoderGates φ) := by
  rw [runThreeBlockCnot_eq_word]
  exact packetCnotWordEval_run place _ [] φ

theorem nativeOuterDecoderEval_run {v ambient : ℕ} (place : Fin 42 × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v 42 → AmbientPacketReference place → ℂ) :
    runLayered (nativeOuterDecoderEval place).circ (ambientPacketState place φ) =
      ambientPacketState place (runThreeBlockCnot outerDecoderGates φ) := by
  rw [runThreeBlockCnot_eq_word]
  exact packetCnotWordEval_run place _ [] φ

theorem nativeSyndromeCnotEval_run {v ambient : ℕ} (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) :
    runLayered (packetCliffordEval (syndromeCNOTWord.map PacketGate.cnot) [] place).circ (ambientPacketState place φ) =
      ambientPacketState place (runSyndromeCipher φ) := by
  rw [runSyndromeCipher_eq_word]
  exact packetCnotWordEval_run place _ [] φ

end QSampVerif.TriorthogonalCCZ
