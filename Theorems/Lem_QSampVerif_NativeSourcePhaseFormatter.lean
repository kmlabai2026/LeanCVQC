import Theorems.Lem_QSampVerif_RSPIndependentMarkedArena
import Theorems.Lem_QSampVerif_RSPMarkedRecordPorts
import Theorems.Lem_QSampVerif_NativeTapeProgramFiber

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeTapeTemplate Turing
open BoundedStackExecution E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- On a fixed original raw-input fiber, the actual bounded-stack
formatter writes the specified native payload and preserves the
complete amplitude on the original prover and record wires. -/
theorem markedProgramRecord_amplitudes {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (word : Str) (record : Qubits size)
    (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length+t*pushMax M.tm.m ≤ cap) (hOutput : f word = List.ofFn record)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 →
      (∀ j, x (P.work j) = false) ∧ instantiate (x ∘ P.source) w = word) :
    ∃ z, (∀ y : Qubits m, y ∘ P.work = z → y ∘ markedProgramRecordPorts M P hFit = record) ∧
      ∀ y, runLayered (programCircuit M cap t P w) ψ y =
        if y ∘ P.work = z then ψ (Steane.replaceBits P.work y (fun _ => false)) else 0 := by
  obtain ⟨z,hOut,hRun⟩ := programCircuit_amplitudes M P w word hLength hTime hCap ψ hReady
  refine ⟨z,?_,hRun⟩
  intro y hy
  funext i
  let j : Fin cap := Fin.castLE hFit i
  let p := Padded.outputWire M.toTM2ComputableAux cap t (payloadWire cap j)
  change y (P.work p) = record i
  rw [show y (P.work p) = z p from congrFun hy p]
  have hBit : z p = paddedBank cap (f word) (payloadWire cap j) := congrFun hOut _
  have hIndex : j.val < (List.ofFn record).length := by simpa only [j,List.length_ofFn,Fin.val_castLE] using i.isLt
  rw [hBit,paddedBank_payload,hOutput,List.getD_eq_getElem _ _ hIndex]
  simp only [List.getElem_ofFn,j,Fin.eta,Fin.val_castLE]

/-- The uniform machine for independent auxiliary axes supplies the
same exact axes and decoded-answer payload on every coherent original
raw fiber with its own initialized workspace. -/
theorem independentMarkedDiagnosis_recordedAmplitude {f : Str → Str}
    {size tape cap t m : ℕ} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (original : Fin size ↪ Fin tape) (budget mark : Fin tape) (family : Fin 121 → Fin tape)
    (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin tape)
    (code : Str) (raw : Template tape) (row : DefectSetting) (word : Str)
    (hFit : 36 ≤ cap)
    (hLength : word.length = (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw).length)
    (hTime : M.time.eval (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw).length ≤ t)
    (hCap : (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw).length +
      t*pushMax M.tm.m ≤ cap)
    (hOutput : f word = markedDefectPayload row)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → (∀ j, x (P.work j) = false) ∧
      instantiate (x ∘ P.source) (independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw) = word) :
    let w := independentMarkedDiagnosisTemplate original budget mark family C₀ d κ L bits i modes fresh code raw
    ∃ z, (∀ y : Qubits m, y ∘ P.work = z → y ∘ markedProgramRecordPorts M P hFit = markedDefectPayloadBits row) ∧
      ∀ y, runLayered (programCircuit M cap t P w) ψ y =
        if y ∘ P.work = z then ψ (Steane.replaceBits P.work y (fun _ => false)) else 0 :=
  markedProgramRecord_amplitudes M P hFit _ word (markedDefectPayloadBits row) hLength hTime hCap
    (hOutput.trans (markedDefectPayload_eq_ofFn row)) ψ hReady

/-- In a paired local phase query, the independently sampled inner
axes determine both the actual outgoing packet and the original
decoded label used by the physical marked branch operator. -/
theorem independentMarkedPhasePacket_label {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (W : SourceAxisRequest) (reference : Question 9) (family : SourceDefectFamily)
    (fresh : Fin 8 → Axis) (seed : RSPAttemptCoins S κ L bits)
    (decode : RSPFirstDecoder) (a : Qubits first.outW.length) :
    let measured := independentMarkedAxes (markedPreparationChoice (.paired family)) W fresh
    let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,a)
    independentMarkedFirstPacket (.prepare W) reference (.paired family) fresh seed =
      rspAttemptFirstPacket (.prepare measured) seed ∧
    rspAttemptDecode decode (.prepare measured) seed (List.ofFn a) =
      oldSourceLabel S κ L first measured decode r := by
  intro measured r
  constructor
  · rw [independentMarkedFirstPacket,independentMarkedFirstQuestion,independentMarkedQuestion_paired]
    rcases family with ⟨⟨i,b⟩,j⟩
    cases i <;> rfl
  · exact rspAttemptDecode_eq_original decode (.prepare measured) seed a


end QSampVerif.HNTest
