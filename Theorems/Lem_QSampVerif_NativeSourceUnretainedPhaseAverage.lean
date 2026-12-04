import Theorems.Lem_QSampVerif_NativeSourceFixedDensityAdvice
import Theorems.Lem_QSampVerif_NativeSourceLabelObservable
import Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity
import Theorems.Lem_QSampVerif_NativeSourceLoggedCall

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The original tests and surplus attempts expose their exact vote
and quantum reply density with every original ciphertext still sampled. -/
theorem nativeSourceUnretainedLogged_average {n bits tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : RSPAttemptRequest) (setup : RSPAttemptSetupCoins bits)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n k) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      (nativeUnretainedPublicRecord S κ L first next decode request ((a.1,a.2,u),raw)).2.2)
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = nativeSourceFixedAttemptKet first next
      (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a)) request.secondMessage (u,raw) ψ) :
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let out := nativeUnretainedPublicTransform k S κ L first next decode (fun _ => request) (Finsupp.single history ρ)
    nativeSourceLabelDensity n k out =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) (Finsupp.single (nativeSourceLabels history) ρ) := by
  intro ρ out
  have hAdvice := nativeSourceUnretained_density_fixedAdvice k S κ L first next decode (fun _ => request) history setup ψ
  change out = _ at hAdvice
  rw [hAdvice,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  apply congrArg (fun D => nativeSourceCipherWeight S κ L • D)
  rw [nativeSourceFixedUnretainedDensity_single,map_sum]
  let R := Qubits first.outW.length × Qubits next.outW.length
  let key (r : R) := nativeUnretainedPublicRecord S κ L first next decode request ((a.1,a.2,r.1),r.2)
  let ket (r : R) := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a))
    request.secondMessage r ψ
  let write (prev : List (Qubits 9)) (raw : (T a).call.Report) := prev ++ [(T a).label ((T a).call.record raw)]
  rw [(T a).call.publicDensityStep_single (e a) write (nativeSourceLabels history) ψ]
  let projected (r : R) := nativeSourceLabelDensity n k
    (Finsupp.single (history ++ [key r]) (Matrix.vecMulVec (ket r) (star (ket r))))
  have hSum : (∑ u : Qubits first.outW.length, nativeSourceLabelDensity n k
      (∑ raw : Qubits next.outW.length, Finsupp.single (history++[key (u,raw)])
        (Matrix.vecMulVec (ket (u,raw)) (star (ket (u,raw)))))) = ∑ r : R, projected r := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => map_sum (nativeSourceLabelDensity n k) _ _
  change _ = _
  refine hSum.trans (Finset.sum_congr rfl fun r _ => ?_)
  change nativeSourceLabelDensity n k (Finsupp.single (history++[key r]) (Matrix.vecMulVec (ket r) (star (ket r)))) =
    Finsupp.single (write (nativeSourceLabels history) (e a r))
      (Matrix.vecMulVec ((T a).call.ket (e a r) ψ) (star ((T a).call.ket (e a r) ψ)))
  rw [nativeSourceLabelDensity_single]
  have hAppend : nativeSourceLabels (history++[key r]) = write (nativeSourceLabels history) (e a r) := by
    have h := nativeSourceLabels_append history (key r).1 (key r).2.1 (key r).2.2
    exact h.trans (congrArg (fun v => nativeSourceLabels history ++ [v]) (hLabel a r.1 r.2).symm)
  rw [hAppend,hKet a r.1 r.2]

end QSampVerif.HNTest.NativeLabel
