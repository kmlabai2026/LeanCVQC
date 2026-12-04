import Theorems.Lem_QSampVerif_NativeSourceSavedLoggedPaths
import Theorems.Lem_QSampVerif_NativeSourceReconstructedLoggedPaths
import Theorems.Lem_QSampVerif_NativeSourceFormatterBudget
import Theorems.Lem_QSampVerif_NativeSourceLoggedPhaseBudget

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Compile the original saved phase on the canonical physical tape
for every fixed original ciphertext. The raw report equivalence
drops the sole unmeasured unit component. -/
theorem nativeSourceLoggedSaved_calls {n κ L bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (code : Str) (axes : SourceAxisRequest)
    (setup : RSPAttemptSetupCoins bits) (pair : Fin 3) (z : Fin 4)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code message u)) =
        markedDefectPayload (axes,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins
          (instantiate a u))))
    (budget : ℕ) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let c := rspAttemptCoinsFromSections setup
    let template (a : RSPAttemptCipherCoins S κ L) := nativeSourceCanonicalDiagnosisTemplate r s axes (c a) code
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := nativeSourceAttemptTapeWidth r s work+2
    (∀ a, (template a).length ≤ budget) →
    ∃ T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall n (regularTagWidth n) tape,
      (∀ a, (T a).call.input = regularTagInputWire n) ∧
      (∀ a, (T a).call.seed = nativeSourcePhaseBlock (nativeSourceAttemptSeed r s work) (fun _ => false)) ∧
      (∀ a, (T a).tests.length = 2) ∧
      (∀ a, numInstr (T a).call.circuit ≤ nativeSourceLoggedPhaseCost M cap time first next anchor []) ∧
      ∃ e : ∀ a, (Qubits r × Qubits next.outW.length) ≃ (T a).call.Report,
        (∀ a u v, (T a).label ((T a).call.record (e a (u,v))) =
          preparationBits (oldSourceLabel S κ L first axes (sourceFirstDecoder code) (a.1,a.2,u))) ∧
        (∀ a u v ψ, (T a).call.ket (e a (u,v)) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
          nativeSourceSavedPhaseKet first next anchor axes (sourceFirstDecoder code) (c a) pair z [] u v ψ) := by
  intro r s c template time cap work tape hTemplate
  have hFit : 36 ≤ cap := by unfold cap nativeSourceFormatterCapacity; omega
  have hCompile (a : RSPAttemptCipherCoins S κ L) :=
    let hGuard := nativeSourceFormatterCapacity_guard M (template a) (hTemplate a)
    nativeSourceCanonicalSavedCall (cap := cap) (t := time) first next anchor axes (c a) code pair z []
      M hFit (hDecode (c a)) hGuard.1 hGuard.2.1
  choose call e hInput hSeed hTests hCircuit hLabel hKet using hCompile
  have hSize (a : RSPAttemptCipherCoins S κ L) :
      numInstr (call a).call.circuit ≤ nativeSourceLoggedPhaseCost M cap time first next anchor [] := by
    obtain ⟨hA,hS,hApart,hC⟩ := hCircuit a
    dsimp only at hC
    rw [hC]
    let layout := nativeSourceAttemptProgramLayout r s work
    let D := nativeSourceTapeDiagnosisLayout n M layout hFit (nativeSourceAttemptActive r s work)
      (nativeSourceAttemptScratch r s work) hA hS hApart
    simpa only [List.nil_append] using
      nativeSourceLoggedPhase_size M layout (template a) D first next anchor pair z []
        (rspAttemptFirstPacket (.prepare axes) (c a)) (nativeSourceAttemptFirstRaw r s work)
        (nativeSourceAttemptSecondRaw r s work) [] (by simp [numInstr])
  let insert : (Qubits r × Qubits next.outW.length) ≃ (Qubits r × Unit × Qubits next.outW.length) :=
    { toFun := fun q => (q.1,(),q.2)
      invFun := fun q => (q.1,q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_,(),_⟩ => rfl }
  refine ⟨call,hInput,hSeed,hTests,hSize,fun a => insert.trans (e a),?_,?_⟩
  · intro a u v
    exact hLabel a (u,(),v)
  · intro a u v ψ
    exact hKet a (u,(),v) ψ

/-- Compile the reconstructed retained phase for each independent
fixed ciphertext. The same result applies on the forced-axis
settings using their actual chosen tail and diagnosis axes. -/
theorem nativeSourceLoggedReconstructed_calls {n κ L bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (code : Str) (axes : SourceAxisRequest)
    (setup : RSPAttemptSetupCoins bits) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code message u)) =
        markedDefectPayload (axes,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins
          (instantiate a u))))
    (budget : ℕ) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let c := rspAttemptCoinsFromSections setup
    let template (a : RSPAttemptCipherCoins S κ L) := nativeSourceCanonicalDiagnosisTemplate r s axes (c a) code
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := nativeSourceAttemptTapeWidth r s work+2
    (∀ a, (template a).length ≤ budget) →
    ∃ T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall n (regularTagWidth n) tape,
      (∀ a, (T a).call.input = regularTagInputWire n) ∧
      (∀ a, (T a).call.seed = nativeSourcePhaseBlock (nativeSourceAttemptSeed r s work) (fun _ => false)) ∧
      (∀ a, (T a).tests.length = 2) ∧
      (∀ a, numInstr (T a).call.circuit ≤ nativeSourceLoggedPhaseCost M cap time first next anchor tail) ∧
      ∃ e : ∀ a, (Qubits r × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report,
        (∀ a v, (T a).label ((T a).call.record (e a v)) = v.2.1) ∧
        (∀ a v ψ, (T a).call.ket (e a v) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
          nativeSourceReconstructedPhaseOutput S κ L first next anchor axes (sourceFirstDecoder code) pair z tail
            (a.1,a.2,v.1) v.2.1 v.2.2 ψ) := by
  intro r s c template time cap work tape hTemplate
  have hFit : 36 ≤ cap := by unfold cap nativeSourceFormatterCapacity; omega
  have hCompile (a : RSPAttemptCipherCoins S κ L) :=
    let hGuard := nativeSourceFormatterCapacity_guard M (template a) (hTemplate a)
    nativeSourceCanonicalReconstructedCall (cap := cap) (t := time) first next anchor axes (c a) code pair z tail
      M hFit (hDecode (c a)) hGuard.1 hGuard.2.1
  choose call e hInput hSeed hTests hCircuit hLabel hKet using hCompile
  have hSize (a : RSPAttemptCipherCoins S κ L) :
      numInstr (call a).call.circuit ≤ nativeSourceLoggedPhaseCost M cap time first next anchor tail := by
    obtain ⟨hA,hS,hApart,hC⟩ := hCircuit a
    dsimp only at hC
    rw [hC]
    let layout := nativeSourceAttemptProgramLayout r s work
    let D := nativeSourceTapeDiagnosisLayout n M layout hFit (nativeSourceAttemptActive r s work)
      (nativeSourceAttemptScratch r s work) hA hS hApart
    let A := nativeSourceAttemptAnswer r s work
    exact nativeSourceLoggedPhase_size M layout (template a) D first next anchor pair z tail
      (rspAttemptFirstPacket (.prepare axes) (c a)) (nativeSourceAttemptFirstRaw r s work) (nativeSourceAttemptSecondRaw r s work)
      (nativeSourceTapeReentryLayout n (nativeSourceAttemptTapeWidth r s work) A).moveLabel (nativeSourceTapeReentry_move_size A)
  refine ⟨call,hInput,hSeed,hTests,hSize,e,hLabel,?_⟩
  intro a v ψ
  have h := nativeSourceReconstructedCompiledKet_eq first next anchor axes (sourceFirstDecoder code) setup a pair z tail v ψ
  exact (hKet a v ψ).trans (congrArg (fun φ : QState (regularTagWidth n) =>
    (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ • φ) h)

end QSampVerif.HNTest.NativeLabel
