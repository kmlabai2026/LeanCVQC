import Theorems.Lem_QSampVerif_TriorthogonalNativePacketRows

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection TriorthogonalCCZ

/-- The only work for an aligned CNOT is the transversal Clifford on the
two placed packets. Its output packets stay at the same addresses. -/
def nativeAlignedCNOTEval {n ambient : ℕ} (place : Fin 2 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval [PacketGate.cnot (Function.Embedding.refl (Fin 2))] [] place

theorem nativeAlignedCNOTProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 2 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      n ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeAlignedCNOTEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime [PacketGate.cnot (Function.Embedding.refl (Fin 2))] []
  exact ⟨f,hf,fun place gates reports hg => h place gates reports (by simpa using hg) (by simp)⟩

def nativeReadPacketGateWord : MeasurementBasis → List (PacketGate 1)
  | .x => [PacketGate.hadamard 0]
  | .z => []

/-- Measurement in X changes basis on the placed packet. Measurement in
Z reads the same physical wire order directly. -/
def nativePacketReadEval {n ambient : ℕ} (basis : MeasurementBasis) (place : Fin 1 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval (nativeReadPacketGateWord basis) [0] place

theorem nativePacketReadProgram_polytime (basis : MeasurementBasis) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 1 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      n ≤ gates → n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativePacketReadEval basis place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime (nativeReadPacketGateWord basis) [0]
  refine ⟨f,hf,fun place gates reports hg hr => h place gates reports ?_ (by simpa using hr)⟩
  cases basis
  · simp [nativeReadPacketGateWord]
  · simpa [nativeReadPacketGateWord] using hg

def bellReadPacketRole {pairs : ℕ} (i : Fin pairs) (j : Fin 2) : Fin (pairs*2) := finProdFinEquiv (i,j)

def bellReadAddressPair {pairs : ℕ} (i : Fin pairs) : Fin 2 ↪ Fin (pairs*2) where
  toFun := bellReadPacketRole i
  inj' := fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

/-- Each Bell group uses the original aligned CNOT from the first packet
to the second, then rotates the first packet into X basis for readout. -/
def nativeBellReadGateWord (pairs : ℕ) : List (PacketGate (pairs*2)) :=
  (List.finRange pairs).map (PacketGate.cnot ∘ bellReadAddressPair) ++
    (List.finRange pairs).map (fun i => PacketGate.hadamard (bellReadPacketRole i 0))

def nativeBellReadEval {pairs n ambient : ℕ} (place : Fin (pairs*2) × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval (nativeBellReadGateWord pairs) (List.finRange (pairs*2)) place

theorem nativeBellReadGateWord_length (pairs : ℕ) : (nativeBellReadGateWord pairs).length = pairs*2 := by
  simp [nativeBellReadGateWord,Nat.mul_two]

/-- The public fixed-width program for a parallel Bell read emits the
paired X and Z raw packets in physical coordinate order. -/
theorem nativeBellReadProgram_polytime (pairs : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin (pairs*2) × Fin n ↪ Fin ambient) (gates reports : ℕ),
      pairs*2*n ≤ gates → pairs*2*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeBellReadEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime (nativeBellReadGateWord pairs) (List.finRange (pairs*2))
  refine ⟨f,hf,fun place gates reports hg hr => h place gates reports ?_ ?_⟩
  · simpa only [nativeBellReadGateWord_length] using hg
  · simpa only [List.length_finRange] using hr

end QSampVerif
