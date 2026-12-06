import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReadout
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReference

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

attribute [local irreducible] protocolNativeGraphSourceBellReadout commonInput

private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)

private theorem matrixOne_classical {A : Type*} (d : DecidableEq A) :
    @OfNat.ofNat (Matrix A A ℂ) 1 (@One.toOfNat1 _ (@Matrix.one A ℂ d _ _)) =
      @OfNat.ofNat (Matrix A A ℂ) 1 (@One.toOfNat1 _ (@Matrix.one A ℂ (fun a b => Classical.propDecidable (a = b)) _ _)) :=
  congrArg (fun d' : DecidableEq A => @OfNat.ofNat (Matrix A A ℂ) 1 (@One.toOfNat1 _ (@Matrix.one A ℂ d' _ _)))
    (Subsingleton.elim _ _)

/-- The actual Pauli readout uses the normalized original ciphertext
entry on each arm. The prescribed graph vector and the unused source
spectator keep their physical positions in either majority sector. -/
theorem protocolNativeGraphSourcePhysicalPauliReadout_entry {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (stop bits : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) :
    let x := commonInput lam C
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × Workspace P.n r
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis P.n r
    let F := mbqcOriginalRosterInputEquiv plans R
    let addr := nativeSourceGraphPrefixAddresses hSize
    let s := match conjugate with
      | false => X.orientation marks
      | true => X.graphBankOrientation marks true
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := by
      change (nativeSourceMinoritySites r marks s).card ≤ t
      cases conjugate
      · exact (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
      · exact (nativeSourceMinoritySites_card r marks (X.graphBankOrientation marks true)).trans_le
          ((X.graphBankOrientation_minority marks true).trans_le hSmall)
    let qOf := (minorityOrientationTape U hU q).1
    let Q : RSPTagVertex r → Fin 4 := fun v => if h : v ∈ U then qOf ⟨v,h⟩ else 0
    let cipher op z := (nativeSourceOrientationPathOperator X.calls D I op X.copied trailing z).submatrix id E
    let arm op z := protocolNativeGraphSourceEntryCipher plans hSize conjugate Q U.card t (cipher op z)
    let labels := X.graphLabels marks a
    let ψ (w : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
    let η := nativeSourceGraphSpectatorKet hSize marks s labels ψ₀
    let log := X.log.withCheckedTags r marks a
    let seed := originalRSPGraphSeed plans log tape bits
    let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
    protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape stop bits history decode o plans hSize
      X marks a right trailing hSmall ψ₀ conjugate q =
    match conjugate with
    | true =>
      protocolNativeGraphSourceBellReadout front prior V P.conjugated lam C tape stop r history log decode o plans next seed
        F ψ ψ (Matrix.replicateCol Unit (star η)) (1 : Matrix R R ℂ) (arm X.defect) (arm right)
    | false =>
      protocolNativeGraphSourceBellReadout front prior V P lam C tape stop r history log decode o plans next seed
        F ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) (arm X.defect) (arm right) := by
  cases conjugate <;>
    simp only [protocolNativeGraphSourcePhysicalPauliReadout,protocolNativeGraphSourceEntryCipher,
      Bool.false_eq_true,if_false,if_true,matrixOne_classical]

end QSampVerif.HNTest.NativeMeasurement
