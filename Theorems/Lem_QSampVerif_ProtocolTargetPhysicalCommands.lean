import Theorems.Lem_QSampVerif_NativeSharedAdaptiveRecords
import Theorems.Lem_QSampVerif_ProtocolTargetCCZTranscriptCommand
import Theorems.Lem_QSampVerif_ProtocolFourDistillationSizes

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif

open QAlgorithms NativeEvalProgram TriorthogonalCCZ TrapCode

/-- The actual terminal Z, Bell H, and all ten CCZ cuts fit the common
shared interpreter's fixed gate and report slots. -/
theorem protocolTargetSlots_fit (lam : ℕ) (C : TargetCircuit) :
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    16*(3*7^v) ≤ protocolFourGateSlots lam C ∧ 16*(3*7^v) ≤ protocolFourReportSlots lam C := by
  intro v
  exact ⟨Nat.mul_le_mul_right _ (by decide),Nat.mul_le_mul_right _ (by decide)⟩

/-- Use the native packet instruction stream as a direct physical
command for the same shared Eval interpreter. -/
def sharedTargetPacketEval {roles width ambient g : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (place : Fin roles × Fin width ↪ Fin ambient) (hGate : ops.length*width ≤ g) :
    SharedEvalCommand ambient g :=
  ⟨packetCliffordEval ops reads place,le_rfl,(packetCliffordEval_sizes ops reads place).1.le.trans hGate⟩

def sharedTargetHadamardEval {width ambient g : ℕ} (place : Fin 2 × Fin width ↪ Fin ambient)
    (hGate : 2*width ≤ g) : SharedEvalCommand ambient g :=
  sharedTargetPacketEval (nativeBellReadGateWord 1) (List.finRange 2) place
    (by simpa only [nativeBellReadGateWord_length,Nat.one_mul] using hGate)

def sharedTargetCCZEval {width ambient g : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient)
    (hGate : 16*width ≤ g) : SharedEvalCommand ambient g :=
  sharedTargetPacketEval (cczUseReadGateWord s) (cczUseReadWord s) place
    ((Nat.mul_le_mul_right width (cczUseReadGateWord_bound s)).trans hGate)

def sharedTargetTerminalEval {width ambient g : ℕ} (place : Fin 1 × Fin width ↪ Fin ambient) : SharedEvalCommand ambient g :=
  sharedTargetPacketEval (nativeReadPacketGateWord .z) [0] place (by simp [nativeReadPacketGateWord])

theorem sharedTargetHadamardEval_circuit {width ambient g : ℕ} (place : Fin 2 × Fin width ↪ Fin ambient)
    (hGate : 2*width ≤ g) : (sharedTargetHadamardEval place hGate).circuit = nativeBellReadEval (pairs := 1) place := rfl

theorem sharedTargetCCZEval_circuit {width ambient g : ℕ} (s : Fin 10)
    (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) (hGate : 16*width ≤ g) :
    (sharedTargetCCZEval s place hGate).circuit = packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place := rfl

theorem sharedTargetTerminalEval_circuit {width ambient g : ℕ} (place : Fin 1 × Fin width ↪ Fin ambient) :
    (sharedTargetTerminalEval (g := g) place).circuit = nativePacketReadEval .z place := rfl

end QSampVerif
