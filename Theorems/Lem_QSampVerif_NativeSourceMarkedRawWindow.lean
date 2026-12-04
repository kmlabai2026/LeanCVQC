import Theorems.Lem_QSampVerif_NativeSourceFixedRawWindow
import Theorems.Lem_QSampVerif_NativeSourceMarkedSideDensity

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The actual original attempts leading to a marked retained window
produce the before-matrix of its positive physical side. Its whole
original second raw response remains on the same history. -/
theorem nativeSourceOriginalMarkedWindow_density (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (anchor : Fin 9) (f : SourceDefectFamily)
    (right : Bool) (window : List ℕ) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) :
    let R (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true)
    let D (i : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) decode (request i)
    let M (second : Qubits next.outW.length) := (nativeMarkedSecondLinear next anchor [] second).toMatrix'
    nativeRetainedSecondTransform k next anchor
      (nativeSourceMarkedSideFirstDensity k S κ L first next choose f right
        (nativeAttemptWindow D window (Finsupp.single history ρ))) =
      ∑ before : NativeSourceRawWindow R window,
        let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history before
        let c := choose q.1
        ∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference, ∑ second : Qubits next.outW.length,
          Finsupp.single (q.1 ++ [(r.1,tup [r.2.1,List.ofFn second],r.2.2)])
            (krausApply (fun s => M second * nativeSourceMarkedSidePacketKraus S κ L first next c f right r s * q.2) ρ) := by
  intro R D M
  rw [nativeSourceOriginalRawWindow_density P S κ L k decode request window history ρ,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history raw
  exact nativeSourceMarkedSideFixedRawCall_density k S κ L first next anchor choose f right q.1 q.2 ρ

end QSampVerif.HNTest.NativeLabel
