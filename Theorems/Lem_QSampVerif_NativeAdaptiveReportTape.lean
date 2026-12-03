import Theorems.Lem_QSampVerif_NativeRuntimeResponse

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private theorem packet_ne_core (n tape : ℕ) (i : Fin tape) (j : Fin n) :
    packetWire n tape i ≠ coreWire n tape j := by
  intro he
  have h := congrArg Fin.val he
  change n+i.val = j.val at h
  have hj := j.isLt
  omega

/-- Copy each original measured wire, with repetitions, to its own
location in the external report tape. -/
def reportIntoTapeLayout {n tape : ℕ} (out : List (Fin n)) (dst : Fin out.length ↪ Fin tape) :
    NativeWireGather.Layout (n+tape) n out.length where
  input := coreWire n tape
  output := dst.trans (packetWire n tape)
  disjoint i j := (packet_ne_core n tape (dst j) i).symm
  route j := some (out.get j)

/-- The new report bank contains the actual raw projection. All other
classical bits and the core coordinates use their original locations. -/
theorem reportIntoTape_fiber {n tape : ℕ} (out : List (Fin n)) (dst : Fin out.length ↪ Fin tape)
    (ψ : QState n) (old : Qubits tape) (hZero : ∀ j, old (dst j) = false) (x : Qubits (n+tape)) :
    let raw := (x ∘ packetWire n tape) ∘ dst
    runLayered (NativeWireGather.circuit (reportIntoTapeLayout out dst)) (withPacket ψ old) x =
      withPacket (project out raw ψ) (Steane.replaceBits dst old raw) x := by
  intro raw
  let G := reportIntoTapeLayout out dst
  let y := NativeWireGather.gatherBasis G x
  let core := x ∘ coreWire n tape
  let current := x ∘ packetWire n tape
  let isMatch : Prop := ∀ j : Fin out.length, core (out.get j) = raw j
  have hCore : y ∘ coreWire n tape = core := by
    funext i
    exact NativeWireGather.gatherBasis_input G x i
  have hAt (j : Fin out.length) : (y ∘ packetWire n tape) (dst j) = xor (raw j) (core (out.get j)) :=
    NativeWireGather.gatherBasis_output G x j
  have hOff (j : Fin tape) (hj : j ∉ Set.range dst) : (y ∘ packetWire n tape) j = current j :=
    NativeWireGather.gatherBasis_outside G x _ (fun ⟨i,he⟩ => hj ⟨i,(packetWire n tape).injective he⟩)
  have hXor (a b : Bool) : xor a b = false ↔ b = a := by cases a <;> cases b <;> decide
  have hCondition : (y ∘ packetWire n tape = old) ↔ isMatch ∧ current = Steane.replaceBits dst old raw := by
    constructor
    · intro hTape
      constructor
      · intro j
        apply (hXor _ _).mp
        rw [← hAt,hTape,hZero]
      · funext j
        by_cases hj : j ∈ Set.range dst
        · obtain ⟨i,rfl⟩ := hj
          exact (Steane.replaceBits_inside dst old raw i).symm
        · rw [Steane.replaceBits_outside _ _ _ _ hj,← hOff j hj,hTape]
    · rintro ⟨hReport,hTape⟩
      funext j
      by_cases hj : j ∈ Set.range dst
      · obtain ⟨i,rfl⟩ := hj
        rw [hAt,hZero]
        exact (hXor _ _).mpr (hReport i)
      · rw [hOff j hj,hTape,Steane.replaceBits_outside _ _ _ _ hj]
  rw [NativeWireGather.run_circuit]
  change withPacket ψ old y = withPacket (project out raw ψ) (Steane.replaceBits dst old raw) x
  unfold withPacket
  rw [hCore]
  change (if (y ∘ packetWire n tape = old) then ψ core else 0) =
    (if current = Steane.replaceBits dst old raw then (if isMatch then ψ core else 0) else 0)
  by_cases hTape : current = Steane.replaceBits dst old raw
  · by_cases hMatch : isMatch
    · rw [if_pos (hCondition.mpr ⟨hMatch,hTape⟩),if_pos hTape,if_pos hMatch]
    · rw [if_neg (fun h => hMatch (hCondition.mp h).1),if_pos hTape,if_neg hMatch]
  · rw [if_neg (fun h => hTape (hCondition.mp h).2),if_neg hTape]

/-- The circuit for a same-width report copy uses at most one CNOT per
raw position and has valid layers. -/
theorem reportIntoTape_cost {n tape : ℕ} (out : List (Fin n)) (dst : Fin out.length ↪ Fin tape) :
    numInstr (NativeWireGather.circuit (reportIntoTapeLayout out dst)) ≤ out.length :=
  NativeWireGather.circuit_numInstr_le _

end QSampVerif.NativeFixedTranscript
