import Theorems.Lem_QSampVerif_NativeSourceHistoryInputs
import Theorems.Lem_QSampVerif_RSPMarkedClippedReplay
import Theorems.Lem_QSampVerif_NativeSourcePublicGrouping

set_option autoImplicit false
set_option maxRecDepth 11600
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

theorem independentPairedAxes_eq (f : SourceDefectFamily) (W : SourceAxisRequest) (fresh : Fin 8 → Axis) :
    independentMarkedAxes (markedPreparationChoice (.paired f)) W fresh =
      f.1.1.elim W (fun i => independentForcedAxes i fresh) := by
  rcases f with ⟨⟨j,b⟩,p⟩
  cases j <;> rfl

/-- The original marked packet uses the inherited axes or the fresh
forced axes and keeps both original cipher coin fields. -/
theorem independentMarkedFirstPacket_paired_record {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (reference : Question 9) (f : SourceDefectFamily) (W : SourceAxisRequest)
    (fresh : Fin 8 → Axis) (seed : RSPAttemptCoins S κ L bits) (raw : Qubits first.outW.length) :
    let axes := f.1.1.elim W (fun i => independentForcedAxes i fresh)
    independentMarkedFirstPacket (.prepare W) reference (.paired f) fresh seed =
      (nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) (seed.keygen,seed.encrypt,raw)).1 := by
  intro axes
  have hq : independentMarkedFirstQuestion (.prepare W) reference (.paired f) fresh = preparationQuestion 9 axes := by
    change independentMarkedQuestion reference (markedPreparationChoice (.paired f)) W fresh = _
    rw [independentMarkedQuestion_paired]
    unfold axes
    cases f.1.1 <;> rfl
  unfold independentMarkedFirstPacket
  rw [hq]
  rfl

/-- Both clocked requests at a marked preparation agree with the
positive-side source record, including the reserved original reply. -/
theorem NativeSourceHistoryInputs.marked_messages {rounds n bits : ℕ} {S : QFHEScheme}
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (first : RoundStep n)
    (raw : Qubits first.outW.length) (W : SourceAxisRequest) (f : SourceDefectFamily)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .paired f) :
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    let axes := f.1.1.elim W (fun j => independentForcedAxes j (sampleRSPTagAxes bits (x.diagnostic i)))
    x.message S reference C₀ d κ L modes i false =
        (nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) (seed.keygen,seed.encrypt,raw)).1 ∧
      x.message S reference C₀ d κ L modes i true = [] := by
  intro seed axes
  have hlo : (2*i.val+false.toNat)/2 = i.val := by simp
  have hhi : (2*i.val+true.toNat)/2 = i.val := by simp; omega
  have hEven : (2*i.val+false.toNat)%2 = 0 := by simp
  have hOdd : ¬ (2*i.val+true.toNat)%2 = 0 := by simp
  constructor
  · simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,hlo,hEven,if_true,hRequest,hSub]
    exact independentMarkedFirstPacket_paired_record first reference f W _ seed raw
  · simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,hhi,hOdd,if_false,hRequest,RSPAttemptRequest.secondMessage]

/-- The selected signed branch reads the same decoded first label
as the fixed original source record even when the raw answer is wide. -/
theorem NativeSourceHistoryInputs.marked_diagnosis {rounds n bits : ℕ} {S : QFHEScheme}
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (first : RoundStep n)
    (raw : Qubits first.outW.length) (W : SourceAxisRequest) (f : SourceDefectFamily) (code : Str) (clip : ℕ)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .paired f)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) :
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    let axes := f.1.1.elim W (fun j => independentForcedAxes j (sampleRSPTagAxes bits (x.diagnostic i)))
    independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes x.original x.tape (x.diagnostic i)
      reference code ((List.ofFn raw).take clip) =
        (axes,preparationBits (oldSourceLabel S κ L first axes (sourceFirstDecoder code) (seed.keygen,seed.encrypt,raw))) := by
  intro seed axes
  let fresh := sampleRSPTagAxes bits (x.diagnostic i)
  let msg := (nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) (seed.keygen,seed.encrypt,raw)).1
  let sk := (S.gen κ L (List.ofFn seed.keygen)).1
  have hMsg : x.message S reference C₀ d κ L modes i false = msg :=
    (x.marked_messages reference C₀ d κ L modes i first raw W f hRequest hSub).1
  change (S.eval (packetEvaluationKey (x.message S reference C₀ d κ L modes i false)) code
    (packetCiphertext (x.message S reference C₀ d κ L modes i false))).outW.length ≤ clip at hFit
  rw [hMsg] at hFit
  have hClip : decodeFirstReply S sk code msg ((List.ofFn raw).take clip) = decodeFirstReply S sk code msg (List.ofFn raw) :=
    sourceFirstDecoder_take clip sk code [] msg (List.ofFn raw) hFit
  have hPacket : independentMarkedFirstPacket (.prepare W) reference (.paired f) fresh seed = msg :=
    independentMarkedFirstPacket_paired_record first reference f W fresh seed raw
  simp only [independentMarkedStaticDiagnosisSetting,hRequest,hSub,independentPairedAxes_eq]
  change (axes,markedDefectLabels (decodeFirstReply S sk code
    (independentMarkedFirstPacket (.prepare W) reference (.paired f) fresh seed) ((List.ofFn raw).take clip))) = _
  rw [hPacket,hClip]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
