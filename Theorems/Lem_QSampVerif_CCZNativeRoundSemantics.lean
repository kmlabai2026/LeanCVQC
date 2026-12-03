import Theorems.Lem_QSampVerif_CCZNativeContextCommands
import Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeFourier
import Theorems.Lem_QSampVerif_NativePacketSemantics

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- A typed view of the emitted Bell word, in chronological order. -/
def nativeBellCipherWord (pairs : ℕ) : List (CipherPacketGate (pairs*2)) :=
  (List.finRange pairs).map (CipherPacketGate.cnot ∘ bellReadAddressPair) ++
    (List.finRange pairs).map (fun i => CipherPacketGate.hadamard (bellReadPacketRole i 0))

theorem nativeBellCipherWord_placed (pairs : ℕ) :
    (nativeBellCipherWord pairs).map CipherPacketGate.placed = nativeBellReadGateWord pairs := by
  simp only [nativeBellCipherWord,nativeBellReadGateWord,List.map_append,List.map_map]
  rfl

theorem nativeBellReadEval_run {v pairs ambient : ℕ} (place : Fin (pairs*2) × Fin (3*7^v) ↪ Fin ambient)
    (φ : RegisterBasis v (pairs*2) → AmbientPacketReference place → ℂ) :
    runLayered (nativeBellReadEval place).circ (ambientPacketState place φ) =
      ambientPacketState place (runPacketCipher (nativeBellCipherWord pairs) φ) := by
  have h := packetCliffordEval_run place (nativeBellCipherWord pairs) (List.finRange (pairs*2)) φ
  rw [nativeBellCipherWord_placed] at h
  exact h

private def useCipherCases {P : Fin 10 → Type} (z₀ : P 0) (z₁ : P 1) (z₂ : P 2) (z₃ : P 3) (z₄ : P 4)
    (z₅ : P 5) (z₆ : P 6) (z₇ : P 7) (z₈ : P 8) (z₉ : P 9) (i : Fin 10) : P i := by
  refine Fin.cases z₀ (fun a => ?_) i
  refine Fin.cases z₁ (fun a => ?_) a
  refine Fin.cases z₂ (fun a => ?_) a
  refine Fin.cases z₃ (fun a => ?_) a
  refine Fin.cases z₄ (fun a => ?_) a
  refine Fin.cases z₅ (fun a => ?_) a
  refine Fin.cases z₆ (fun a => ?_) a
  refine Fin.cases z₇ (fun a => ?_) a
  refine Fin.cases z₈ (fun a => ?_) a
  exact Fin.cases z₉ (fun a => a.elim0) a

/-- The physical primitives of each injection cut, with the original
transversal prelude CNOTs at the first two cuts. -/
def cczUseCipherWord (s : Fin 10) : List (CipherPacketGate (cczUseReadRoleCount s)) :=
  useCipherCases (P := fun t => List (CipherPacketGate (cczUseReadRoleCount t)))
    ([.cnot (useAddressPair (2 : Fin 6) 3 (by decide)),.cnot (useAddressPair (4 : Fin 6) 5 (by decide)),
      .cnot (useAddressPair (0 : Fin 6) 1 (by decide)),.hadamard (0 : Fin 6)] : List (CipherPacketGate 6))
    ([.cnot (useAddressPair (0 : Fin 2) 1 (by decide)),.hadamard (0 : Fin 2)] : List (CipherPacketGate 2))
    (nativeBellCipherWord 1) (nativeBellCipherWord 8) (nativeBellCipherWord 1) []
    (nativeBellCipherWord 8) [] (nativeBellCipherWord 8) (nativeBellCipherWord 1) s

theorem cczUseCipherWord_placed (s : Fin 10) :
    (cczUseCipherWord s).map CipherPacketGate.placed = cczUseReadGateWord s := by
  fin_cases s <;> rfl

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
variable (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The packet-basis equation for the command sent at the literal encoder round. -/
theorem CCZGlobalPreparationLayout.roundEval_outerEncoder_run
    (k : Fin cczDistillationNodeRounds) (hk : cczDistillationRoundAt k = .outerEncoder)
    (φ : RegisterBasis v 42 → AmbientPacketReference (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    P.roundEval split tracks node member k = nativeOuterEncoderEval place ∧
      runLayered (nativeOuterEncoderEval place).circ (ambientPacketState place φ) =
        ambientPacketState place (runThreeBlockCnot outerEncoderGates φ) := by
  intro place
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,nativeOuterEncoderEval_run place φ⟩

/-- The same correspondence for the decoder, using the actual live child packets. -/
theorem CCZGlobalPreparationLayout.roundEval_outerDecoder_run
    (k : Fin cczDistillationNodeRounds) (hk : cczDistillationRoundAt k = .outerDecoder)
    (φ : RegisterBasis v 42 → AmbientPacketReference (CCZTreeNode.placePackets (node.decoderInputPacket member) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (node.decoderInputPacket member) P.place
    P.roundEval split tracks node member k = nativeOuterDecoderEval place ∧
      runLayered (nativeOuterDecoderEval place).circ (ambientPacketState place φ) =
        ambientPacketState place (runThreeBlockCnot outerDecoderGates φ) := by
  intro place
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,nativeOuterDecoderEval_run place φ⟩

/-- The interpreter's syndrome command gives the exact native physical
branch, including the selected coherent 42-packet output and arbitrary reference. -/
theorem CCZGlobalPreparationLayout.roundEval_syndrome_run
    (k : Fin cczDistillationNodeRounds) (hk : cczDistillationRoundAt k = .syndrome)
    (φ : RegisterBasis v 78 → AmbientPacketReference (CCZTreeNode.placePackets (node.syndromePacket member) P.place) → ℂ)
    (x : Qubits ambient) :
    let place := CCZTreeNode.placePackets (node.syndromePacket member) P.place
    let b := ambientPacketBasis place x
    let a := syndromeRegisterBasis (Report v) b.1
    P.roundEval split tracks node member k = nativeSyndromeEval place ∧
      runLayered (nativeSyndromeEval place).circ (ambientPacketState place φ) x =
        physicalSyndromeRead (runSyndromeCipher φ) (a.2.2,a.2.1) a.1 b.2 := by
  intro place b a
  exact ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,nativeSyndromeEval_run place φ x⟩

/-- Each of the 140 issued group commands applies its actual addressed
native packet gates and measures its original ordered read list. -/
theorem CCZGlobalPreparationLayout.roundEval_use_run
    (k : Fin cczDistillationNodeRounds) (i : Fin 14) (s : Fin 10) (hk : cczDistillationRoundAt k = .use i s)
    (φ : RegisterBasis v (cczUseReadRoleCount s) → AmbientPacketReference (P.useReadPlace node member split tracks i s) → ℂ) :
    let place := P.useReadPlace node member split tracks i s
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place
    P.roundEval split tracks node member k = E ∧
      runLayered E.circ (ambientPacketState place φ) =
        ambientPacketState place (runPacketCipher (cczUseCipherWord s) φ) := by
  intro place E
  refine ⟨by rw [CCZGlobalPreparationLayout.roundEval,hk]; rfl,?_⟩
  have h := packetCliffordEval_run place (cczUseCipherWord s) (cczUseReadWord s) φ
  rw [cczUseCipherWord_placed] at h
  exact h

/-- The terminal decoder reads two Bell packets and preserves all other
wires, including the chosen fresh recipient. -/
theorem CCZGlobalPreparationLayout.roundEval_decoderH_run
    (k : Fin cczDistillationNodeRounds) (g : Fin 11) (hk : cczDistillationRoundAt k = .decoderH g)
    (φ : RegisterBasis v 2 → AmbientPacketReference (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place
    P.roundEval split tracks node member k = nativeBellReadEval (pairs := 1) place ∧
      runLayered (nativeBellReadEval (pairs := 1) place).circ (ambientPacketState place φ) =
        ambientPacketState place (runPacketCipher (nativeBellCipherWord 1) φ) := by
  intro place
  constructor
  · rw [CCZGlobalPreparationLayout.roundEval,hk]
    rfl
  · exact nativeBellReadEval_run (v := v) (pairs := 1) (ambient := ambient) place φ

end QSampVerif.TriorthogonalCCZ
