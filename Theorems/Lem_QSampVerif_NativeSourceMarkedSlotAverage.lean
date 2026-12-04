import Theorems.Lem_QSampVerif_NativeSourceMarkedPacketReindex

set_option autoImplicit false
set_option maxRecDepth 9700
set_option maxHeartbeats 3550000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

/-- Read the marked packet and any linear continuation by summing the
original raw first responses, the native auxiliary axes and twirl, and
the measured label. Every ciphertext remains at its literal record. -/
theorem nativeSourceMarkedSidePackets_finish_raw {n : ℕ} {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right : Bool) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (finish : NativeSourcePublicRecord → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ] T) :
    let D (p : NativeSourcePublicRecord) (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let op (label : Qubits 9) := nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label
      if markedReconstructsLabel (.paired f) then op p.2.2 * ρ * (op p.2.2)ᴴ
      else if p.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode r) then
        op (fun _ => false) * ρ * (op (fun _ => false))ᴴ
      else 0
    let emit (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (label : Qubits 9) :=
      let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
      let p : NativeSourcePublicRecord := (packet.1,packet.2,label)
      finish p (D p a r w)
    (∑ p ∈ nativeSourceQuestionSupport S κ L first c.reference,
      finish p (nativeSourceMarkedSidePacketDensity S κ L first next c f right p ρ)) =
      nativeSourceMarkedRecordFold f.1.1 c.axes (fun _ => Finset.univ)
        (fun a r w => ∑ label : Qubits 9, emit a r w label) := by
  intro D emit
  let select (p : NativeSourcePublicRecord) (axes : SourceAxisRequest) :=
    nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 axes)
  have hPacket (p : NativeSourcePublicRecord) :
      finish p (nativeSourceMarkedSidePacketDensity S κ L first next c f right p ρ) =
        nativeSourceMarkedRecordFold f.1.1 c.axes (select p) (fun a r w => finish p (D p a r w)) := by
    rw [nativeSourceMarkedSidePacketDensity_recordFold]
    exact nativeSourceMarkedRecordFold_map f.1.1 c.axes (select p) (D p) (finish p)
  simp_rw [hPacket]
  exact nativeSourceMarkedRecordFold_sum_public S κ L first c.reference f.1.1 c.axes (fun p a r w => finish p (D p a r w))

end QSampVerif.HNTest.NativeLabel
