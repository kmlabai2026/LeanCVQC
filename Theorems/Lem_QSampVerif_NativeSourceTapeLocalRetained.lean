import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord
import Theorems.Lem_QSampVerif_NativeSourceTapeAttemptLayout

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourceRetainedWordKet

/-- On fixed nonchallenged encryption and native word, the retained
call grows the original prover chart and stores the copied first raw
reply, reconstructed answer and original reserved raw reply. -/
noncomputable def nativeSourceFixedRetainedCall {n tape : ℕ} (first next : RoundStep n)
    (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (label : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape)
    (hFirst : ∀ j, a (firstRaw j) = false) (hLabel : ∀ j, a (label j) = false)
    (hSecond : ∀ j, a (secondRaw j) = false)
    (hLF : ∀ j, label j ∉ Set.range firstRaw) (hSF : ∀ j, secondRaw j ∉ Set.range firstRaw)
    (hSL : ∀ j, secondRaw j ∉ Set.range label)
    (hFS : ∀ j, firstRaw j ∉ Set.range secondRaw)
    (hFL : ∀ j, firstRaw j ∉ Set.range label)
    (hLS : ∀ j, label j ∉ Set.range secondRaw) :
    NativeSourceLocalCall n (regularTagWidth n) tape := by
  let C := nativeSourceTapeFixedRetainedWord first next msg anchor word firstRaw label secondRaw
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let second := reentryResponseReport next anchor []
  let write (z : R) := nativeSourceRetainedWordLog first next anchor firstRaw label secondRaw a z.1 z.2.1 z.2.2
  let ket (z : R) (ψ : QState n) := nativeSourceRetainedWordKet first next msg anchor word ψ z.1 z.2.1 z.2.2
  have hReadF (z : R) : write z ∘ firstRaw = z.1 := by
    funext j
    exact (Steane.replaceBits_outside secondRaw _ _ _ (hFS j)).trans
      ((Steane.replaceBits_outside label _ _ _ (hFL j)).trans (Steane.replaceBits_inside firstRaw _ _ j))
  have hReadL (z : R) : write z ∘ label = z.2.1 := by
    funext j
    exact (Steane.replaceBits_outside secondRaw _ _ _ (hLS j)).trans (Steane.replaceBits_inside label _ _ j)
  have hReadS (z : R) : write z ∘ secondRaw = second z.2.2 := funext (Steane.replaceBits_inside secondRaw _ _)
  have hInjective : Function.Injective write := by
    intro z z' h
    have h₁ := (hReadF z).symm.trans ((congrArg (fun q => q ∘ firstRaw) h).trans (hReadF z'))
    have hA := (hReadL z).symm.trans ((congrArg (fun q => q ∘ label) h).trans (hReadL z'))
    have h₂ := (hReadS z).symm.trans ((congrArg (fun q => q ∘ secondRaw) h).trans (hReadS z'))
    exact Prod.ext h₁ (Prod.ext hA (second.injective h₂))
  refine NativeSourceLocalCall.ofTripleReport (regularTagInputWire n) C a (fun _ => true) write ket hInjective ?_
  intro ψ
  change runLayered C (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) =
    ∑ u : Qubits first.outW.length, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
      withPacket (ket (u,v,raw) ψ) (write (u,v,raw))
  have hRun := nativeSourceTapeFixedRetainedWord_run first next msg anchor word firstRaw label secondRaw
    a ψ hFirst hLabel hSecond hLF hSF hSL
  simpa only [C,ket,write,Prod.fst,Prod.snd] using hRun

/-- The selected and ideal retained words use the same canonical source
block. Its first raw reply, reconstructed label and reserved second
reply occupy separate initially blank cells. -/
noncomputable def nativeSourceCanonicalRetainedCall {n : ℕ} (first next : RoundStep n)
    (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    NativeSourceLocalCall n (regularTagWidth n) (nativeSourceAttemptTapeWidth r s work) := by
  intro r s
  let widths := nativeSourceAttemptSlices r s work
  let F := nativeSourceAttemptFirstRaw r s work
  let A := nativeSourceAttemptAnswer r s work
  let B := nativeSourceAttemptSecondRaw r s work
  let a := nativeSourceAttemptSeed r s work
  exact nativeSourceFixedRetainedCall first next msg anchor word F A B a
    (nativeSourceAttemptSeed_blank r s work 0 (by decide))
    (nativeSourceAttemptSeed_blank r s work 2 (by decide))
    (nativeSourceAttemptSeed_blank r s work 1 (by decide))
    (nativeSourceTapeSlice_off widths (by decide : (2 : Fin 6) ≠ 0))
    (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 0))
    (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 2))
    (nativeSourceTapeSlice_off widths (by decide : (0 : Fin 6) ≠ 1))
    (nativeSourceTapeSlice_off widths (by decide : (0 : Fin 6) ≠ 2))
    (nativeSourceTapeSlice_off widths (by decide : (2 : Fin 6) ≠ 1))

theorem nativeSourceCanonicalRetainedCall_circuit {n : ℕ} (first next : RoundStep n)
    (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    (nativeSourceCanonicalRetainedCall first next msg anchor word work).circuit = nativeSourceTapeFixedRetainedWord
      first next msg anchor word (nativeSourceAttemptFirstRaw r s work) (nativeSourceAttemptAnswer r s work)
      (nativeSourceAttemptSecondRaw r s work) := rfl

theorem nativeSourceCanonicalRetainedCall_report {n : ℕ} (first next : RoundStep n)
    (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) :
    let T := nativeSourceCanonicalRetainedCall first next msg anchor word work
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let F := nativeSourceAttemptFirstRaw r s work
    let A := nativeSourceAttemptAnswer r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    T.ket (show T.Report from (u,v,raw)) ψ = nativeSourceRetainedWordKet first next msg anchor word ψ u v raw ∧
      T.record (show T.Report from (u,v,raw)) = nativeSourceRetainedWordLog first next anchor F A B a u v raw := ⟨rfl,rfl⟩

end QSampVerif.HNTest.NativeLabel
