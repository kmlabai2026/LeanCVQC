import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCipherGeometry

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open scoped Classical Matrix

noncomputable section

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S

/-- Use the original common source spectator width for the graph entry.
The only transport is the equality of the two physical roster vertex counts. -/
def mbqcOriginalGraphSourceSpectatorBasis {m r : ℕ} {p : List MBQCCopyPlan}
    (hCount : m = mbqcPlanVertices p) (S : Type*) :
    MBQCOriginalRosterBasis p (Ref r m S) 0 ≃ MBQCOriginalRosterBasis p (Ref r (mbqcPlanVertices p) S) 0 :=
  (Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => Ref r j S) hCount))

private theorem mbqcOriginalGraphSourceSpectatorBasis_geometry {m r : ℕ} {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (S : Type*)
    (a : MBQCOriginalRosterBasis p (Ref r m S) 0) :
    mbqcOriginalSourceGeometryBasis h r S (mbqcOriginalGraphSourceSpectatorBasis (r := r) hp S a) =
      mbqcOriginalGraphSourceSpectatorBasis (r := r) hq S (mbqcOriginalRosterGeometryBasis h (Ref r m S) 0 a) := by
  apply Prod.ext
  · rfl
  · let F := fun j : ℕ => Ref r j S
    let e := congrArg F hp
    let g := congrArg F (congrArg mbqcVertexCount h)
    let f := congrArg F hq
    change Equiv.cast g (Equiv.cast e a.2) = Equiv.cast f a.2
    have hCast := congrArg
      (fun E : F m ≃ F (mbqcPlanVertices q) => E a.2) (Equiv.cast_trans e g)
    exact hCast.symm

/-- The Bell-responded original source coefficient on a common
physical spectator, ready for the ranked original graph replay. -/
def protocolNativeGraphSourceCommonCipher {S : Type*} [Fintype S] {n r m : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hCount : m = mbqcPlanVertices plans) (hFit : m ≤ r*r)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (K : Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ) :
    Matrix (Qubits n) (MBQCOriginalRosterBasis plans (Ref r m S) 0) ℂ :=
  (H * protocolNativeGraphSourceEntryCipher plans (hCount ▸ hFit) conjugate pauli count bound K).submatrix id
    (mbqcOriginalGraphSourceSpectatorBasis (r := r) hCount S)

/-- Changing one original job's rank/color chart changes neither
the Bell-responded source rectangle nor the carried spectator. -/
theorem protocolNativeGraphSourceCommonCipher_geometry {S : Type*} [Fintype S] {n r m : ℕ} [NeZero r]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (hFit : m ≤ r*r)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (K : Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ) :
    (protocolNativeGraphSourceCommonCipher q hq hFit H conjugate pauli count bound K).submatrix id
      (mbqcOriginalRosterGeometryBasis h (Ref r m S) 0) =
        protocolNativeGraphSourceCommonCipher p hp hFit H conjugate pauli count bound K := by
  let P := protocolNativeGraphSourceEntryCipher p (hp ▸ hFit) conjugate pauli count bound K
  let Q := protocolNativeGraphSourceEntryCipher q (hq ▸ hFit) conjugate pauli count bound K
  let E := mbqcOriginalGraphSourceSpectatorBasis (r := r) hp S
  let F := mbqcOriginalGraphSourceSpectatorBasis (r := r) hq S
  let G := mbqcOriginalRosterGeometryBasis h (Ref r m S) 0
  let J := mbqcOriginalSourceGeometryBasis h r S
  have hEntry : Q.submatrix id J = P :=
    protocolNativeGraphSourceEntryCipher_geometry h (hp ▸ hFit) (hq ▸ hFit) conjugate pauli count bound K
  have hTransport : (H * Q).submatrix id J = H * P := by
    rw [Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,hEntry]
  change ((H * Q).submatrix id F).submatrix id G = (H * P).submatrix id E
  rw [← hTransport]
  ext i a
  change (H * Q) i (F (G a)) = (H * Q) i (J (E a))
  rw [mbqcOriginalGraphSourceSpectatorBasis_geometry h hp hq S a]

end

end QSampVerif.HNTest.NativeMeasurement
