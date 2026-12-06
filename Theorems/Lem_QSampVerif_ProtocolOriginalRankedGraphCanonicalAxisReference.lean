import Theorems.Lem_QSampVerif_ProtocolNativePristineReticketedReference

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation CCZInjection
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ
private abbrev Ref (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Source (P : Prover) (r : ℕ) [NeZero r] := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × Ref P.n r) ℂ
private abbrev Raw (P : Prover) (r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth P.n (r*r)) // j ∉ Set.range (nativeSourceLiveCore P.n (r*r))} → Bool)

/-- The authenticated axis coefficient pays exactly the reference of
the original reticketed source path, with the original score before Bell. -/
theorem originalCanonicalGraphAxisReference_eq {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (pick : ℕ → Bool)
    (hPick : rspIndexedChoice calibration modes.length defect coins = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (base : NativeSourceLowFixedPath P S κ L windows family) (hFull : windows.before.length = r*r)
      (hSlot : m ≤ windows.before.length) (hKeep : r*r ≤ (base.log (r*r)).retained.length)
      (_hRequest : base.request = rspIndexedRequest calibration defect modes coins)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (right : Bool) (tickets : Fin m → Ticket) (answer : Fin windows.before.length → Bool),
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let req := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
    let refill := base.withFreshLabels req (base.computationReplies answer)
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let op := nativeSourceOrientationPathOperator (fun i => (refill.retained (Fin.cast hFull.symm i) right).ideal)
      D I (fun i => (refill.retained (Fin.cast hFull.symm i) right).marked) copied (cast (congrArg (Density P.n) hFull) refill.trailing.2)
    ∀ (hRefill : r*r ≤ (refill.log (r*r)).retained.length)
      (axisCoeff : (Fin m → Axis) → Raw P r I → Source P r),
    let axis (j : Fin m) := (modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
    (∀ z, axisCoeff axis z = (op z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)) →
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X : NativeSourceOrientationHistory S κ L P.n r I :=
      {base.orientationHistory hFull hKeep input hInput false with copied := copied}
    nativeSourceOriginalGraphAxisReference refill hFull hRefill marks tags copied calibration defect right =
      if rspAttemptChecks calibration defect (r*r) ((base.log (r*r)).withCheckedTags r marks tags) then
        ∑ z : Raw P r I, refMass (liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags)) (axisCoeff axis z)
      else 0 := by
  intro windows family base hFull hSlot hKeep hRequest marks tags copied right tickets answer hFit site req refill I D op
    hRefill axisCoeff axis hAxis input hInput X
  have h := nativeSourceOriginalGraphAxisReference_reticketOnSchedule (N := N) (r := r) (m := m)
    P calibration defect modes coins pick hPick
    base hFull hSlot hKeep hRequest marks tags copied right tickets answer hRefill
  exact h.trans (if_congr Iff.rfl (Finset.sum_congr rfl fun z _ =>
    congrArg (refMass (liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags))) (hAxis z).symm) rfl)

end

end QSampVerif.HNTest.NativeMeasurement
