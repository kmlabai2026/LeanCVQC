import Theorems.Lem_QSampVerif_NativeSourceTapeRecordPlacement
import Theorems.Lem_QSampVerif_NativeSourceTapePhaseReply

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem nativeSourceLocalSize_append {n : ℕ} (C D : Layered n) :
    numInstr (C++D) = numInstr C+numInstr D := by simp [numInstr]

/-- The literal first and second responses each use their own original
prover gates, with one copy of each raw measured wire. -/
theorem nativeSourceFixedAttempt_size {S : QFHEScheme} {κ L bits tape : ℕ} (P : Prover) (k i : ℕ)
    (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (u : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (v : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    numInstr (nativeSourceFixedAttempt P k i request coins u v) ≤
      2*nativeSourceWidth P.n k+numInstr first.circ+first.outW.length+numInstr next.circ+next.outW.length := by
  intro first next
  rw [nativeSourceFixedAttempt,nativeSourceLocalSize_append]
  change numInstr (nativeSourceFixedReply first (rspAttemptFirstPacket request coins) u)+
    numInstr (nativeSourceFixedReply next request.secondMessage v) ≤ _
  have hFirst := nativeSourceFixedReply_size first (rspAttemptFirstPacket request coins) u
  have hNext := nativeSourceFixedReply_size next request.secondMessage v
  omega

/-- A compiled first phase uses the original response followed by
one copy of the common phase circuit on its allocated chart. -/
theorem nativeSourceTapeFirstPhase_size {n tape : ℕ} (first : RoundStep n) (message : Str)
    (raw : Fin first.outW.length ↪ Fin tape) (phase : Layered (regularTagWidth n+tape+2)) :
    numInstr (nativeSourceTapeFirstPhase first message raw phase) ≤
      n+numInstr first.circ+first.outW.length+numInstr phase := by
  simp only [nativeSourceTapeFirstPhase,nativeSourceLocalSize_append,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_right (nativeSourceFixedReply_size first message raw) _

/-- The diagnosis phase pays for the bounded classical formatter and
the physical extraction, then one fixed table of phase operations. -/
theorem nativeSourceTapeDiagnosisCircuit_size {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (D : DefectRecordLayout n (regularTagWidth n+tape)) (next : RoundStep n) (anchor : Fin 9)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) :
    numInstr (nativeSourceTapeDiagnosisCircuit M L w D next anchor pair z tail) ≤
      4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t)+numInstr (nativeMarkedExtraction next anchor)+
        (5^9*2^9)*(75*(2*96066+2)+9+numInstr tail)*(2*(2+35*(126*38+92))+75) := by
  simp only [nativeSourceTapeDiagnosisCircuit,nativeSourceLocalSize_append,NativeRoutedLookup.embedCircuit_numInstr]
  have hProgram := programCircuit_numInstr_le M cap t L w
  have hPhase := D.extractPhaseCircuit_size next anchor pair z tail
  exact (Nat.add_le_add hProgram hPhase).trans_eq (Nat.add_assoc _ _ _).symm

end QSampVerif.HNTest.NativeLabel
