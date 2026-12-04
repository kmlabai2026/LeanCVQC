import Theorems.Lem_QSampVerif_NativeSourceLocalCosts
import Theorems.Lem_QSampVerif_NativeSourceTapeReentry

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem localNumInstr_append {n : ℕ} (a b : Layered n) : numInstr (a++b) = numInstr a+numInstr b := by
  simp [numInstr]

/-- Moving the existing reconstructed label to its protected row
uses at most one copy and one clearing CNOT for each of its nine bits. -/
theorem nativeSourceTapeReentry_move_size {n tape : ℕ} (answer : Fin 9 ↪ Fin tape) :
    numInstr (nativeSourceTapeReentryLayout n tape answer).moveLabel ≤ 18 := by
  unfold MarkedReentryLayout.moveLabel
  rw [localNumInstr_append,show (18 : ℕ) = 9 + 9 by decide]
  exact Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _)

/-- Count the original reply gates, bounded diagnosis formatter,
retained transformation, and original reserved response. -/
noncomputable def nativeSourceLoggedPhaseCostForGates {n : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (tailGates : ℕ) : ℕ :=
  let second := reentryResponseStep next anchor []
  n + numInstr first.circ + first.outW.length +
    (4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap time) + numInstr (nativeMarkedExtraction next anchor) +
      (5^9*2^9)*(75*(2*96066+2)+9+tailGates)*(2*(2+35*(126*38+92))+75)) +
    (18 + regularTagWidth n + numInstr second.circ + second.outW.length)

noncomputable def nativeSourceLoggedPhaseCost {n : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (tail : Layered (regularTagWidth n)) : ℕ :=
  nativeSourceLoggedPhaseCostForGates M cap time first next anchor (numInstr tail)

theorem nativeSourceLoggedPhaseCost_le {n : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap time : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (tail : Layered (regularTagWidth n)) (B : ℕ)
    (hTail : numInstr tail ≤ B) :
    nativeSourceLoggedPhaseCost M cap time first next anchor tail ≤
      nativeSourceLoggedPhaseCostForGates M cap time first next anchor B := by
  dsimp only [nativeSourceLoggedPhaseCost,nativeSourceLoggedPhaseCostForGates]
  gcongr

theorem nativeSourceLoggedPhase_size {n tape width cap time : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (layout : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap time))
    (w : Template width) (D : DefectRecordLayout n (regularTagWidth n+tape))
    (first next : RoundStep n) (anchor : Fin 9) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (msg : Str) (raw : Fin first.outW.length ↪ Fin tape)
    (reply : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (move : Layered (regularTagWidth n+tape)) (hMove : numInstr move ≤ 18) :
    let layer := nativeSourceTapeDiagnosisCircuit M layout w D next anchor pair z tail
    let second := move ++ nativeSourceFixedReply (reentryResponseStep next anchor []) [] reply
    numInstr (nativeSourceTapeFirstPhase first msg raw layer ++
      Steane.embedCircuit (coreWire (regularTagWidth n+tape) 2) second) ≤
      nativeSourceLoggedPhaseCost M cap time first next anchor tail := by
  intro layer second
  have hFirst := nativeSourceTapeFirstPhase_size first msg raw layer
  have hLayer := nativeSourceTapeDiagnosisCircuit_size M layout w D next anchor pair z tail
  have hReply := nativeSourceFixedReply_size (reentryResponseStep next anchor []) [] reply
  change numInstr layer ≤ _ at hLayer
  simp only [localNumInstr_append,NativeRoutedLookup.embedCircuit_numInstr,second,nativeSourceLoggedPhaseCost,
    nativeSourceLoggedPhaseCostForGates]
  omega

end QSampVerif.HNTest.NativeLabel
