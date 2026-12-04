import Theorems.Lem_QSampVerif_NativeSourceTapeComparison
import Theorems.Lem_QSampVerif_NativeSourceTapeInitialize

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- The initial protected advice tape and the original chronological
prefix prepare the state at the literal encrypted source cutoff. -/
def nativeSourceTapePrepareCut (n tape k : ℕ) (a : Qubits tape)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1)+tape)) :
    Layered (nativeSourceWidth n k+tape) :=
  Steane.embedCircuit (sourceTapeChartPlacement (nativeSourceLiveCore n k) tape) (nativeSourceTapeInitialize a) ++
    nativeSourceTapeCircuit n tape k C

theorem nativeSourceTapePrepareCut_run (n tape k : ℕ) (a : Qubits tape)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1)+tape)) :
    runLayered (nativeSourceTapePrepareCut n tape k a C) (zeroState (nativeSourceWidth n k+tape)) =
      nativeSourceTapeState n tape (withPacket (zeroState n) a) k C := by
  let e := sourceTapeChartPlacement (nativeSourceLiveCore n k) tape
  let U : Layered (n+tape) := nativeSourceTapeInitialize a
  let W := nativeSourceTapeCircuit n tape k C
  change runLayered (Steane.embedCircuit e U ++ W) (zeroState _) = _
  rw [show ∀ X Y : Layered (nativeSourceWidth n k+tape), ∀ ψ : QState (nativeSourceWidth n k+tape),
      runLayered (X++Y) ψ = runLayered Y (runLayered X ψ) from fun _ _ _ => List.foldl_append ..,
    ← Steane.onRegister_zero e,Steane.run_onRegister,← withPacket_zero n tape,nativeSourceTapeInitialize_run]
  exact nativeSourceTapeCircuit_run n tape k C (withPacket (zeroState n) a)

theorem nativeSourceTapePrepareCut_size (n tape k : ℕ) (a : Qubits tape)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1)+tape)) :
    numInstr (nativeSourceTapePrepareCut n tape k a C) ≤ tape+∑ i, numInstr (C i) := by
  have hAppend {m : ℕ} (U W : Layered m) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  rw [nativeSourceTapePrepareCut,hAppend,NativeRoutedLookup.embedCircuit_numInstr,nativeSourceTapeCircuit_size]
  exact Nat.add_le_add_right (nativeSourceTapeInitialize_size a) _

/-- The two-round comparator uses the original first response at the
literal cut. Earlier histories remain coherent in their protected
tape throughout the unchanged response to the challenge. -/
theorem nativeSourceTapePreparedCut_branchValue (n tape k extra K C : ℕ) (a : Qubits tape)
    (stages : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1)+tape))
    (first : RoundStep (nativeSourceWidth n k+tape)) (G : Layered (nativeSourceWidth n (k+extra)+tape))
    (answer : Fin (nativeSourceWidth n (k+extra)+tape)) (ek ct : Str) :
    let prep := nativeSourceTapePrepareCut n tape k a stages
    let core := nativeSourceTapeFuturePlacement n tape k extra
    let e := nativePlacedSourceBodyCore first prep core answer K C
    let state := nativeSourceTapeState n tape (withPacket (zeroState n) a) k stages
    let msg := padEnc (tup [ek,ct])
    let post := Steane.onRegister core (runLayered first.circ (loadX first.inW msg state))
    nativePublicSourceBranchValue first prep core answer K C (Steane.embedCircuit e G) (e answer) ek ct =
      ∑ raw : Qubits (first.outW.map core).length, ∑ x,
        if x answer then ‖runLayered G (project (first.outW.map core) raw post) x‖^2 else 0 := by
  intro prep core e state msg post
  rw [nativePlacedSourceBranchValue_eq_body]
  rw [nativeSourceTapePrepareCut_run]

end QSampVerif.HNTest.NativeLabel
