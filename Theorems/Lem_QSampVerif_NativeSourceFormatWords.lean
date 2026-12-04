import Theorems.Lem_QSampVerif_NativeSourceScheduledFormat

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate SourceMarkNativeTicket
open Turing BoundedStackExecution E261Clock

def validTape {original rounds K bits : ℕ} (x : Qubits (width original rounds K bits)) : Prop :=
  let A := tapeLayout original rounds K bits
  let aux := A.read x
  (∀ j, x (A.mark j) = aux.marks j) ∧
    ∀ j q, x (A.family j q) = decide (sourceDefectFamilyIndex (aux.families j) = q)

noncomputable def readDiagnosis {original rounds rawWidth : ℕ} (S : QFHEScheme) (reference : Question 9)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ)
    (x : Qubits (width original rounds modes.length bits)) (raw : Qubits rawWidth) : DefectSetting :=
  let K := modes.length
  independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes
    (List.ofFn (x ∘ originalCoins original rounds K bits)) ((tapeLayout original rounds K bits).read x)
    (x ∘ diagnosisCoins original rounds K bits i) reference code ((List.ofFn raw).take clip)

noncomputable def readContinuation {original rounds : ℕ} (S : QFHEScheme)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
    (x : Qubits (width original rounds modes.length bits)) : MarkedContinuationSetting :=
  let K := modes.length
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ originalCoins original rounds K bits))
  independentMarkedStaticContinuationSetting C₀ d i.val modes coins ((tapeLayout original rounds K bits).read x)
    (x ∘ twirlCoins original rounds K bits i) (x (phaseCoin original rounds K bits i))

noncomputable def readPolicy {original rounds : ℕ} (S : QFHEScheme) (bits C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (i : Fin rounds) (x : Qubits (width original rounds modes.length bits)) :
    SourceSubstitution SourceDefectFamily :=
  let K := modes.length
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ originalCoins original rounds K bits))
  rspIndexedMarkedPolicy C₀ d modes coins ((tapeLayout original rounds K bits).read x) i.val

def FormatWordSpec {original rounds rawWidth : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (f₀ f₁ f₂ : Str → Str) (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
    (code : Str) (clip : ℕ) : Prop :=
    let K := modes.length
    let size := width original rounds K bits
    ∀ z : Qubits (size+rawWidth), let x := z ∘ coreWire size rawWidth
    validTape (original := original) (rounds := rounds) (K := K) (bits := bits) x →
    f₀ (instantiate z (diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip)) =
      markedDefectPayload (readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip x
        (z ∘ packetWire size rawWidth)) ∧
    f₁ (instantiate x (continuationWord (original := original) bits C₀ d κ L modes i)) =
      List.ofFn (readContinuation (original := original) S bits C₀ d κ L modes i x).record ∧
    f₂ (instantiate x (policyWord (original := original) bits C₀ d κ L modes i)) =
      List.ofFn (markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i x))

/-- The actual diagnosis, continuation and policy loaders have one
uniform choice of machines for all original source attempts. -/
theorem scheduledFormat_wordMachines {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) (right : Bool) :
    ∃ f₀ f₁ f₂ : Str → Str,
      ∃ (_ : TM2ComputableInPolyTime (id : Str → Str) id f₀)
        (_ : TM2ComputableInPolyTime (id : Str → Str) id f₁) (_ : TM2ComputableInPolyTime (id : Str → Str) id f₂),
    ∀ (original rounds rawWidth bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
      (code : Str) (clip : ℕ),
    1 ≤ C₀ → 0 < d → d ≤ modes.length →
    FormatWordSpec (original := original) (rawWidth := rawWidth) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip := by
  obtain ⟨f₀,D,hD⟩ := diagnosisWord_machine hS reference
  obtain ⟨f₁,C,hC⟩ := independentMarkedStaticContinuation_machine hS
  obtain ⟨f₂,P,hP⟩ := rspIndexedMarkedPolicyRecord_machine hS right
  refine ⟨f₀,f₁,f₂,D,C,P,?_⟩
  intro original rounds rawWidth bits C₀ d κ L modes i code clip hOne hd hK
  unfold FormatWordSpec
  intro K size z x hValid
  let A := tapeLayout original rounds K bits
  let aux := A.read x
  obtain ⟨hMark,hFamily⟩ := hValid
  exact ⟨hD original rounds rawWidth bits C₀ d κ L modes i code clip z aux hOne hd hK hMark hFamily,
    hC C₀ d κ L bits i.val modes A (twirlCoins original rounds K bits i) (phaseCoin original rounds K bits i) x aux
      hOne hd hK hMark hFamily,
    hP C₀ d κ L bits i.val modes A x aux hOne hd hK hMark hFamily⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
