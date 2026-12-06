import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefixGeometry

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel
open scoped Classical Matrix

/-- On the same original source rectangle, two private rosters place
the minority-adjusted ciphertext in the same physical graph chart. -/
theorem protocolNativeGraphSourceEntryCipher_geometry {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ r*r) (hq : mbqcPlanVertices q ≤ r*r)
    (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (K : Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ) :
    (protocolNativeGraphSourceEntryCipher q hq conjugate pauli count bound K).submatrix id
      (mbqcOriginalSourceGeometryBasis h r S) =
      protocolNativeGraphSourceEntryCipher p hp conjugate pauli count bound K := by
  unfold protocolNativeGraphSourceEntryCipher
  ext i j
  simp only [Matrix.submatrix_apply,id_eq,mbqcOriginalSourcePrefixBasis_geometry h hp hq]

/-- The same literal Bell response preserves the source ciphertext
transport at the original graph boundary. -/
theorem protocolNativeGraphSourceEntryCipher_bell_geometry {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ r*r) (hq : mbqcPlanVertices q ≤ r*r)
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog) (a : Outcome step)
    (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (K : Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ) :
    let H := responseKraus step ((rspVerifierTagMessage r log).take cap) a
    (H * protocolNativeGraphSourceEntryCipher q hq conjugate pauli count bound K).submatrix id
      (mbqcOriginalSourceGeometryBasis h r S) =
      H * protocolNativeGraphSourceEntryCipher p hp conjugate pauli count bound K := by
  intro H
  rw [Matrix.submatrix_mul _ _ id id (mbqcOriginalSourceGeometryBasis h r S) Function.bijective_id,
    Matrix.submatrix_id_id,protocolNativeGraphSourceEntryCipher_geometry h hp hq]

end QSampVerif.HNTest.NativeMeasurement
