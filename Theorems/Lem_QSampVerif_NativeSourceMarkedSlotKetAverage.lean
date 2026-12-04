import Theorems.Lem_QSampVerif_NativeSourceMarkedSlotAverage
import Theorems.Lem_QSampVerif_NativeSourceMarkedRawReplay

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeSourceMarkedSideRecordOp nativeSourceOriginalPacket oldSourceLabel

/-- The positive marked packet average uses the original cipher
probability once and the unweighted physical selected ket. A saved label
contributes exactly one public packet and uses the blank new report. -/
theorem nativeSourceMarkedSidePackets_finish_ket {n : ℕ} {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (ψ : QState n)
    (finish : NativeSourcePublicRecord → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ] T) :
    let observe (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report label : Qubits 9) :=
      let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
      let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from r.2.2)
      let decoded := (a,preparationBits (oldSourceLabel S κ L first a c.decode r))
      let g := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
      let t : MarkedContinuationSetting := ⟨.paired f,c.axes,w,phase⟩
      let φ := resetMarkedReport report (runLayered (t.word n) (MarkedKeepLayout.signedBranch next c.anchor decoded true g firstKet))
      finish (packet.1,packet.2,label) (Matrix.vecMulVec φ (star φ))
    (∑ p ∈ nativeSourceQuestionSupport S κ L first c.reference,
      finish p (nativeSourceMarkedSidePacketDensity S κ L first next c f right p (Matrix.vecMulVec ψ (star ψ)))) =
      nativeSourceMarkedRecordFold f.1.1 c.axes (fun _ => Finset.univ) (fun a r w =>
        nativeSourceCipherWeight S κ L • (if markedReconstructsLabel (.paired f) then
          ∑ label : Qubits 9, observe a r w label label
        else observe a r w (fun _ => false) (preparationBits (oldSourceLabel S κ L first a c.decode r)))) := by
  intro observe
  let mass := nativeSourceCipherWeight S κ L
  have hMass : 0 ≤ mass := by unfold mass nativeSourceCipherWeight; positivity
  rw [nativeSourceMarkedSidePackets_finish_raw]
  apply congrArg (nativeSourceMarkedRecordFold f.1.1 c.axes (fun _ => Finset.univ))
  funext a r w
  let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
  let publicRecord (v : Qubits 9) : NativeSourcePublicRecord := (packet.1,packet.2,v)
  let op (v : Qubits 9) := nativeSourceMarkedSideRecordOp S κ L first next c f right a r w v
  let old := preparationBits (oldSourceLabel S κ L first a c.decode r)
  let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from r.2.2)
  let g := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
  let t : MarkedContinuationSetting := ⟨.paired f,c.axes,w,phase⟩
  let φ (v : Qubits 9) := resetMarkedReport v (runLayered (t.word n) (MarkedKeepLayout.signedBranch next c.anchor (a,old) true g firstKet))
  have hEmit (v label : Qubits 9) : finish (publicRecord label) (op v * Matrix.vecMulVec ψ (star ψ) * (op v)ᴴ) =
      mass • observe a r w v label := by
    have hKet : op v *ᵥ ψ = (Real.sqrt mass : ℂ) • φ v :=
      nativeSourceMarkedSideRecordOp_unweighted S κ L first next c f right a r w phase v ψ
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hKet,nativeSourceWeightedDyad mass hMass,map_smul]
  change (∑ label : Qubits 9, finish (publicRecord label)
      (if markedReconstructsLabel (.paired f) then op label * Matrix.vecMulVec ψ (star ψ) * (op label)ᴴ
       else if label = old then op (fun _ => false) * Matrix.vecMulVec ψ (star ψ) * (op (fun _ => false))ᴴ else 0)) =
    mass • (if markedReconstructsLabel (.paired f) then ∑ label : Qubits 9, observe a r w label label
      else observe a r w (fun _ => false) old)
  by_cases h : markedReconstructsLabel (.paired f) = true
  · simp only [if_pos h,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun label _ => hEmit label label)
  · simp only [if_neg h]
    rw [Finset.sum_eq_single old]
    · rw [if_pos rfl]
      exact hEmit (fun _ => false) old
    · intro label _ hne
      rw [if_neg hne,map_zero]
    · simp

end QSampVerif.HNTest.NativeLabel
