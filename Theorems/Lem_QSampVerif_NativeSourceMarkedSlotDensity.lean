import Theorems.Lem_QSampVerif_NativeSourceMarkedSlotKetAverage
import Theorems.Lem_QSampVerif_NativeSourceMarkedSideDensity
import Theorems.Lem_QSampVerif_NativeSourceRetainedSecondDyad

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeMarkedRoundBranch nativeSourceOriginalPacket oldSourceLabel
  nativeMarkedSecondLinear resetMarkedReport MarkedKeepLayout.signedBranch MarkedContinuationSetting.word
  nativeRetainedSecondTransform nativeSourceQuestionSupport nativeSourceMarkedSidePacketDensity nativeSourceMarkedRecordFold

/-- The selected marked report before the original reserved reply.
Both its original first packet and its live ket remain available. -/
noncomputable def nativeSourceMarkedReportInput {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report : Qubits 9) :
    (Str × Str) × QState (nativeSourceWidth n (k+1)) :=
  let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
  let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from r.2.2)
  let decoded := (a,preparationBits (oldSourceLabel S κ L first a c.decode r))
  let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
  let t : MarkedContinuationSetting := ⟨.paired f,c.axes,w,phase⟩
  let before := resetMarkedReport (n := nativeSourceWidth n k) report (runLayered (t.word (nativeSourceWidth n k))
    (MarkedKeepLayout.signedBranch next c.anchor decoded true good firstKet))
  (packet,before)

/-- Complete one positive marked report on its original retained chart,
keeping its ciphertext, original raw reply and final protected label. -/
noncomputable def nativeSourceMarkedReportDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report label : Qubits 9) :
    NativeSourcePublicState n (k+1) :=
  let input := nativeSourceMarkedReportInput k S κ L first next c f right phase ψ a r w report
  nativeRetainedSecondTransform k next c.anchor
    (Finsupp.single (history ++ [(input.1.1,input.1.2,label)]) (Matrix.vecMulVec input.2 (star input.2)))

/-- The full retained positive density uses the exact normalized law of
its marked first raw report before evaluating the reserved response. -/
theorem nativeSourceMarkedSideRetained_reportDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right phase : Bool) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let c := choose history
    let observe := nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ
    nativeRetainedSecondTransform k next c.anchor
      (nativeSourceMarkedSideFirstDensity k S κ L first next choose f right
        (Finsupp.single history (Matrix.vecMulVec ψ (star ψ)))) =
      nativeSourceMarkedRecordFold f.1.1 c.axes (fun _ => Finset.univ) (fun a r w =>
        nativeSourceCipherWeight S κ L • (if markedReconstructsLabel (.paired f) then
          ∑ label : Qubits 9, observe a r w label label
        else observe a r w (fun _ => false) (preparationBits (oldSourceLabel S κ L first a c.decode r)))) := by
  intro c observe
  let B := nativeRetainedSecondTransform k next c.anchor
  let finish (p : NativeSourcePublicRecord) :
      Matrix (Qubits (regularTagWidth (nativeSourceWidth n k))) (Qubits (regularTagWidth (nativeSourceWidth n k))) ℂ
        →ₗ[ℝ] NativeSourcePublicState n (k+1) := B.comp (Finsupp.lsingle (history++[p]))
  rw [nativeSourceMarkedSideFirstDensity,Finsupp.lsum_single]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply,map_sum]
  change (∑ p ∈ nativeSourceQuestionSupport S κ L first c.reference,
      finish p (nativeSourceMarkedSidePacketDensity S κ L first next c f right p (Matrix.vecMulVec ψ (star ψ)))) = _
  exact nativeSourceMarkedSidePackets_finish_ket S κ L first next c f right phase ψ finish

/-- A single selected marked report has the original complete reserved
raw-reply density, with the physical response matrix on its live ket. -/
theorem nativeSourceMarkedReportDensity_matrix {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report label : Qubits 9) :
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
    let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from r.2.2)
    let decoded := (a,preparationBits (oldSourceLabel S κ L first a c.decode r))
    let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
    let t : MarkedContinuationSetting := ⟨.paired f,c.axes,w,phase⟩
    let before := resetMarkedReport (n := nativeSourceWidth n k) report (runLayered (t.word (nativeSourceWidth n k))
      (MarkedKeepLayout.signedBranch next c.anchor decoded true good firstKet))
    nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w report label =
      ∑ raw : Qubits next.outW.length,
        let φ := (nativeMarkedSecondLinear next c.anchor [] raw).toMatrix' *ᵥ before
        Finsupp.single (history ++ [(packet.1,tup [packet.2,List.ofFn raw],label)]) (Matrix.vecMulVec φ (star φ)) := by
  intro packet firstKet decoded good t before
  exact nativeRetainedSecondTransform_dyad k next c.anchor history (packet.1,packet.2,label) before

end QSampVerif.HNTest.NativeLabel
