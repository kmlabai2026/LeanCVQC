import Theorems.Lem_QSampVerif_NativeSourceTapeStages

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

private def sourceTapeBasisWord {tape : ℕ} (a : Qubits tape) : Layered tape :=
  singletonLayers [((List.finRange tape).filter a).map Instr.x]

/-- Install independent fixed advice and active selectors on the
private tape, before any prover gate or challenged sample runs. -/
def nativeSourceTapeInitialize {n tape : ℕ} (a : Qubits tape) : Layered (n+tape) :=
  Steane.embedCircuit (packetWire n tape) (sourceTapeBasisWord a)

theorem nativeSourceTapeInitialize_run {n tape : ℕ} (a : Qubits tape) (ψ : QState n) :
    runLayered (nativeSourceTapeInitialize a) (withPacket ψ (fun _ => false)) = withPacket ψ a := by
  let w := (List.finRange tape).filter a
  have hBasis : runLayered (sourceTapeBasisWord a) (basisAmplitudes (fun _ => false)) = basisAmplitudes a := by
    rw [sourceTapeBasisWord,singletonLayers_run]
    change runLayer (w.map Instr.x) (basisAmplitudes (fun _ => false)) = _
    rw [xWord_run w ((List.nodup_finRange tape).filter _)]
    funext x
    have hMask (j : Fin tape) : decide (j ∈ w) = a j := by
      simp [w]
    have hFlip : (fun j => xor (x j) (decide (j ∈ w))) = (fun _ => false) ↔ x = a := by
      constructor
      · intro h
        funext j
        have hj := congrFun h j
        rw [hMask] at hj
        have hXor (b c : Bool) : xor b c = false → b = c := by cases b <;> cases c <;> decide
        exact hXor _ _ hj
      · intro h
        subst x
        exact funext (fun j => by rw [hMask,Bool.xor_self])
    simp only [basisAmplitudes,hFlip]
  exact withPacket_compute _ _ _ hBasis ψ

theorem nativeSourceTapeInitialize_size {n tape : ℕ} (a : Qubits tape) :
    numInstr (nativeSourceTapeInitialize (n := n) a) ≤ tape := by
  rw [nativeSourceTapeInitialize,NativeRoutedLookup.embedCircuit_numInstr,sourceTapeBasisWord,singletonLayers_numInstr]
  simp only [numInstr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem nativeSourceTapeInitialize_valid {n tape : ℕ} (a : Qubits tape) :
    ∀ l ∈ nativeSourceTapeInitialize (n := n) a, LayerOk l :=
  NativeRoutedLookup.embedCircuit_valid _ _ (singletonLayers_layerOk _)

end QSampVerif.HNTest.NativeLabel
