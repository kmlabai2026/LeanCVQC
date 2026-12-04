import Theorems.Lem_QSampVerif_NativeSourceLabelSecond
import Theorems.Lem_QSampVerif_NativeSourceRealPhaseAverage
import Theorems.Lem_QSampVerif_NativeSourceUnretainedPhaseAverage

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private theorem nativeSourceKetDensity_one {n : ℕ} (k : ℕ)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    nativeSourceKetDensity n k (Finsupp.single (history,ψ) 1) =
      Finsupp.single history (Matrix.vecMulVec ψ (star ψ)) := by
  simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul]

/-- Every original test or surplus preparation is the average of its
physical two-reply circuit with fixed independently sampled coins. -/
theorem nativeSourceUnretainedLogged_labelPaths {n bits tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : RSPAttemptRequest) (setup : RSPAttemptSetupCoins bits)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n k) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      (nativeUnretainedPublicRecord S κ L first next decode request ((a.1,a.2,u),raw)).2.2)
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = nativeSourceFixedAttemptKet first next
      (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a)) request.secondMessage (u,raw) ψ) :
    let K := nativeUnretainedKetStep k S κ L first next decode (fun _ => request)
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n k (K (Finsupp.single (history,ψ) 1)) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun labels raw => labels++[(T a).label ((T a).call.record raw)]) x := by
  intro K x
  let D := nativeSourceLabelDensity n k
  let U := nativeUnretainedPublicTransform k S κ L first next decode (fun _ => request)
  let p : NativeSourceKetHistory n k := Finsupp.single (history,ψ) 1
  let ρ := Finsupp.single history (Matrix.vecMulVec ψ (star ψ))
  calc
    _ = D (nativeSourceKetDensity n k (K p)) := nativeSourceLabelKetDensity_eq n k (K p)
    _ = D (U (nativeSourceKetDensity n k p)) := congrArg D
      (nativeSourceKetDensity_unretained k S κ L first next decode (fun _ => request) p)
    _ = D (U ρ) := congrArg (fun y => D (U y)) (nativeSourceKetDensity_one k history ψ)
    _ = _ := nativeSourceUnretainedLogged_average k S κ L first next decode request setup history ψ T e hLabel hKet

/-- The real retained phase uses the original decoded label and
reserved second response, with every cipher weight retained. -/
theorem nativeSourceRealLogged_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits (first k).outW.length × Qubits (next k).outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L (first k) (axes k) decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, let msg := (nativeSourceOriginalPacket S κ L (first k) (preparationQuestion 9 (axes k)) (a.1,a.2,u)).1
      (T a).call.ket (e a (u,raw)) ψ = Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
        (nativeSourceFixedAttemptKet (first k) (next k) msg [] (u,raw) ψ)) :
    let choose := nativeWindowChoice reference decode anchor (fun i _ => axes i)
    let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
    let B := nativeSourceSecondKetStep k (next k) (anchor k)
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (B (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun labels raw => labels++[(T a).label ((T a).call.record raw)]) x := by
  intro choose K B x
  let D := nativeSourceLabelDensity n (k+1)
  let U := nativeSourcePublicTransform S κ L first next choose k
  let F := nativeRetainedSecondTransform k (next k) (anchor k)
  let p : NativeSourceKetHistory n k := Finsupp.single (history,ψ) 1
  let ρ := Finsupp.single history (Matrix.vecMulVec ψ (star ψ))
  calc
    _ = D (nativeSourceKetDensity n (k+1) (B (K p))) := nativeSourceLabelKetDensity_eq n (k+1) (B (K p))
    _ = D (F (nativeSourceKetDensity n (k+1) (K p))) := congrArg D
      (nativeSourceKetDensity_second k (next k) (anchor k) (K p))
    _ = D (F (U (nativeSourceKetDensity n k p))) := congrArg (fun y => D (F y))
      (nativeSourceKetDensity_preparation k S κ L first next choose p)
    _ = D (F (U ρ)) := congrArg (fun y => D (F (U y))) (nativeSourceKetDensity_one k history ψ)
    _ = _ := nativeSourceRealRetained_average S κ L k first next anchor axes reference decode history ψ T e hLabel hKet

end QSampVerif.HNTest.NativeLabel
