import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawChart

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 17000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristineRankedMarkedSector
  protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

noncomputable def protocolNativePristineRankedPhysicalRawReader {S : QFHEScheme}
    (front prior V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (p : RSPPublicSetup) [NeZero p.side] (N m K : ℕ) (hModes : K = p.modes.length)
    (hGrid : p.modes.length = p.side*p.side) (plans : List MBQCCopyPlan)
    (hSize : mbqcPlanVertices plans ≤ p.side*p.side) (after : Str) (width : ℕ)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (majority : Bool) {t : ℕ} (q : Fin t → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    (Fin m → Qubits 4) → Qubits m → NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
  let marks := nativeSourceCastFamily hModes T f
  fun pad mask =>
    let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
    let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
      (fun s => nativeOutputWord width (some s)) (fun i => if i = o then 1 else 0) t q
    nativeSourcePristineMarkedSectorBranch P p N hGrid marks.1 q physical majority
      (nativeSourceCastFamilyReply hModes T f word) neg

/-- At a fixed original roster the ranked marked sector reads the
shared physical source chart with that roster's actual mode book. -/
theorem protocolNativePristineRankedMarkedSector_onSharedRaw
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (referenceTape : Str)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let μ := protocolScale lam C.encode.length
    let slots := protocolPreparationCoinSlots lam C
    let after := List.ofFn (encodePreparationCoins slots (protocolCoinPrecision μ) roster.1 roster.2)
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let baseline := protocolRosterPlansFromTape lam C boundary referenceTape
    let baseSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length baseline
    ∀ (p : RSPPublicSetup) (hp : p = baseSetup),
    let actual : RSPPublicSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let modes := actual.modes
    let qSetup : RSPPublicSetup := {p with modes := modes}
    let K := (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hBaseGeo := protocolRosterPlansFromTape_geometry lam C boundary referenceTape
    let hS := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length baseline hBaseGeo).1.trans
      (congrArg RSPPublicSetup.side hp.symm)
    let hK : K = p.side*p.side := congrArg (fun n : ℕ => n*n) hS
    let hs' := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let hMode : modes.length = K := h.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hs').symm
    let hBase : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length baseline
    let _ : NeZero p.side := ⟨hBase.2.2.2.1.ne'⟩
    let hSize : m ≤ p.side*p.side := hK ▸ protocolPreparationPublic_fits lam C
    let hPlaced : mbqcPlanVertices plans ≤ qSetup.side*qSetup.side :=
      (congrArg mbqcVertexCount hGeo).le.trans hSize
    let N := rspAttemptCount p.calibration K p.defect
    let read := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P qSetup N m K hMode.symm
      (hMode.trans hK) plans hPlaced after width T f majority q word neg o
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    nativeSourcePristineGraphRawFold (S := S) P p N K m hK hSize (fun _ => default) reference (256*(8*μ) : ℕ) T f
      (nativeSourcePristineGraphModeCellReader P p N K m hK hSize modes hMode (fun _ => default) reference (fun _ => 0) T f read) := by
  intro x boundary μ slots after tape plans baseline baseSetup p hp actual modes qSetup K m hGeo hBaseGeo hS hK hs' h hMode hBase inst
    hSize hPlaced N read
  let _ : NeZero p.side := inst
  let originalCount := rspAttemptCount actual.calibration actual.modes.length actual.defect
  have hCommon : qSetup = actual :=
    (congrArg (fun r : RSPPublicSetup => {r with modes := modes}) hp).trans
      (protocolNativePristineGraphSetup_modes b lam C (family lam C) (suffix x).length boundary referenceTape tape).1
  have hCount : originalCount = N :=
    (congrArg (fun p => rspAttemptCount p.calibration p.modes.length p.defect) hCommon.symm).trans
      (congrArg (fun K => rspAttemptCount p.calibration K p.defect) hMode)
  let graph (p' : RSPPublicSetup) [NeZero p'.side] (n : ℕ) (hIndex : K = p'.modes.length)
      (hGrid : p'.modes.length = p'.side*p'.side) (hPhysical : mbqcPlanVertices plans ≤ p'.side*p'.side) :=
    let marked := nativeSourceCastFamily hIndex T f
    nativeSourceCanonicalPristineGraphRawMean P p' n m hGrid ((congrArg mbqcVertexCount hGeo).symm.le.trans hPhysical)
      (fun _ => default) reference (fun _ => 0) (256*(8*μ) : ℕ) marked.1 marked.2
      (protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P p' n m K hIndex hGrid plans hPhysical after width
        T f majority q word neg o)
  have hGraph (p₁ p₂ : RSPPublicSetup) [NeZero p₁.side] [NeZero p₂.side]
      (n₁ n₂ : ℕ) (h₁ : K = p₁.modes.length) (h₂ : K = p₂.modes.length)
      (hg₁ : p₁.modes.length = p₁.side*p₁.side) (hg₂ : p₂.modes.length = p₂.side*p₂.side)
      (hf₁ : mbqcPlanVertices plans ≤ p₁.side*p₁.side) (hf₂ : mbqcPlanVertices plans ≤ p₂.side*p₂.side)
      (he : p₁ = p₂) (hn : n₁ = n₂) :
      graph p₁ n₁ h₁ hg₁ hf₁ = graph p₂ n₂ h₂ hg₂ hf₂ := by subst p₂; subst n₂; rfl
  let _ : NeZero actual.side := ⟨h.2.2.2.1.ne'⟩
  have hActualFit : mbqcPlanVertices plans ≤ actual.side*actual.side :=
    (congrArg (fun rp => mbqcPlanVertices plans ≤ rp.side*rp.side) hCommon).mp hPlaced
  have hOriginal : protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
      graph actual originalCount hMode.symm h.2.2.2.2 hActualFit :=
    protocolNativePristineRankedMarkedSector_rawCells hFront lam C P reference width roster T f majority q word neg o
  have hMoved := hGraph actual qSetup originalCount N hMode.symm hMode.symm h.2.2.2.2
    (hMode.trans hK) hActualFit hPlaced hCommon.symm hCount
  have hShared := nativeSourceCanonicalPristineGraphRawMean_commonModeChart P p N K m hK hSize modes hMode
    (fun _ => default) reference (fun _ => 0) (256*(8*μ) : ℕ) T f read
  exact hOriginal.trans (hMoved.trans hShared)

/-- For the literal decoded original rosters, average the full
guarded rank fiber inside each common raw source cell. The supplied
profile contributes its exact indicator in that original average. -/
theorem protocolNativePristineRankedMarkedSector_rosterOnSharedRaw
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (referenceTape : Str)
    (profile : PreparationExactCoins (protocolPreparationCoinSlots lam C) ×
      PreparationPermutations (protocolPreparationCoinSlots lam C) → Bool)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let μ := protocolScale lam C.encode.length
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let baseline := protocolRosterPlansFromTape lam C boundary referenceTape
    let baseSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length baseline
    ∀ (p : RSPPublicSetup) (hp : p = baseSetup),
    let K := (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let hBaseGeo := protocolRosterPlansFromTape_geometry lam C boundary referenceTape
    let hS := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length baseline hBaseGeo).1.trans
      (congrArg RSPPublicSetup.side hp.symm)
    let hK : K = p.side*p.side := congrArg (fun n : ℕ => n*n) hS
    let hBase : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length baseline
    let _ : NeZero p.side := ⟨hBase.2.2.2.1.ne'⟩
    let hSize : m ≤ p.side*p.side := hK ▸ protocolPreparationPublic_fits lam C
    let N := rspAttemptCount p.calibration K p.defect
    let rosterRead (roster : Roster) :
        NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
          P p N K m hK hSize (fun _ => default) reference T f :=
      let after := List.ofFn (encodePreparationCoins slots (protocolCoinPrecision μ) roster.1 roster.2)
      let tape := List.replicate boundary false++after
      let plans := protocolRosterPlansFromTape lam C boundary tape
      let actual : RSPPublicSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let modes := actual.modes
      let qSetup : RSPPublicSetup := {p with modes := modes}
      let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
      let hs' := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
      let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
      let hMode : modes.length = K := h.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hs').symm
      let hPlaced : mbqcPlanVertices plans ≤ qSetup.side*qSetup.side :=
        (congrArg mbqcVertexCount hGeo).le.trans hSize
      fun bg full outside raw outTags unchecked tail s tags o =>
        let physical := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P qSetup N m K hMode.symm
          (hMode.trans hK) plans hPlaced after width T f majority q word neg o
        let read := nativeSourcePristineGraphModeCellReader P p N K m hK hSize modes hMode
          (fun _ => default) reference (fun _ => 0) T f physical
        read bg full outside raw outTags unchecked tail s tags
    (Fintype.card Roster : ℂ)⁻¹ • (∑ roster : Roster,
      if profile roster then protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
        roster T f majority q word neg else 0) =
    nativeSourcePristineGraphRawFold (S := S) P p N K m hK hSize (fun _ => default) reference (256*(8*μ) : ℕ) T f
      (fun bg full outside raw outTags unchecked tail s tags =>
        (Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster,
          if profile u then rosterRead u bg full outside raw outTags unchecked tail s tags else 0) := by
  intro x boundary μ slots Roster baseline baseSetup p hp K m hBaseGeo hS hK hBase inst hSize N rosterRead
  let _ : NeZero p.side := inst
  let sourceFold (r : Roster) := nativeSourcePristineGraphRawFold P p N K m hK hSize (fun _ => default) reference
    (256*(8*μ) : ℕ) T f (rosterRead r)
  have hReplay (r : Roster) : protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      r T f majority q word neg = sourceFold r := by
    funext o
    have hPart := protocolNativePristineRankedMarkedSector_onSharedRaw (prior := prior) (V := V) hFront lam C P reference width referenceTape r
      T f majority q word neg o p hp
    have hProjection := nativeSourcePristineGraphRawFold_map P p N K m hK hSize (fun _ => default) reference
      (256*(8*μ) : ℕ) T f (rosterRead r) (LinearMap.proj o : (Qubits width → ℂ) →ₗ[ℂ] ℂ)
    exact hPart.trans hProjection.symm
  rw [show ((Fintype.card Roster : ℂ)⁻¹ • (∑ r : Roster,
      if profile r then protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
        r T f majority q word neg else 0)) =
      (Fintype.card Roster : ℂ)⁻¹ • (∑ r : Roster, if profile r then sourceFold r else 0) by
    simp only [hReplay]]
  exact nativeSourcePristineGraphRawFold_uniformRoster P p N K m hK hSize (fun _ => default) reference
    (256*(8*μ) : ℕ) T f profile rosterRead

end QSampVerif.HNTest.NativeMeasurement
