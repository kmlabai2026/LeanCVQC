import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedSectorPlan
import Theorems.Lem_QSampVerif_ProtocolNativePristineAxisChart

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolNativePristineRankedMarkedSector
  protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

/-- Independent original pad and mask words can be averaged inside
each canonical raw source record. The source setup and all source
operator weights stay fixed while taking this average. -/
theorem nativeSourceCanonicalPristineLowReadout_meanReaders {S : QFHEScheme} {A B Y : Type*}
    [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : A → B → NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let U := Fin N → NativeSourceSetupWithoutTags p.bits
    let val (u : U) (a : A) (b : B) := nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f (read a b)
    let ca := (Fintype.card A : ℝ)⁻¹
    let cb := (Fintype.card B : ℝ)⁻¹
    let cu := (Fintype.card U : ℝ)⁻¹
    ca • (∑ a, cb • ∑ b, cu • ∑ u, val u a b) =
      cu • ∑ u, nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s tags log ρ =>
          ca • ∑ a, cb • ∑ b, read a b pick marks hFull modes hMarked path hKeep s tags log ρ) := by
  intro U val ca cb cu
  let readAll : NativeSourceCanonicalBranchReader (S := S) P p N (A → B → Y) :=
    fun pick marks hFull modes hMarked path hKeep s tags log ρ a b =>
      read a b pick marks hFull modes hMarked path hKeep s tags log ρ
  let proj (a : A) (b : B) : (A → B → Y) →ₗ[ℝ] Y :=
    (LinearMap.proj b : (B → Y) →ₗ[ℝ] Y).comp (LinearMap.proj a : (A → B → Y) →ₗ[ℝ] (B → Y))
  let mean : (A → B → Y) →ₗ[ℝ] Y := ca • ∑ a, cb • ∑ b, proj a b
  let all (u : U) := nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f readAll
  have hProjection (u : U) (a : A) (b : B) : all u a b = val u a b :=
    nativeSourceCanonicalPristineLowReadout_map P p N hK u cipher reference anchor t T f readAll (proj a b)
  have hMean (u : U) := nativeSourceCanonicalPristineLowReadout_map P p N hK u cipher reference anchor t T f readAll mean
  have hInner (u : U) : ca • (∑ a, cb • ∑ b, val u a b) =
      nativeSourceCanonicalPristineLowReadout P p N hK u cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s tags log ρ =>
          ca • ∑ a, cb • ∑ b, read a b pick marks hFull modes hMarked path hKeep s tags log ρ) := by
    have hHere := hMean u
    change mean (all u) = _ at hHere
    simpa only [mean,proj,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      hProjection,readAll] using hHere
  suffices hSwap : ca • (∑ a, cb • ∑ b, cu • ∑ u, val u a b) =
      cu • ∑ u, ca • ∑ a, cb • ∑ b, val u a b by
    exact hSwap.trans (congrArg (cu • ·) (Finset.sum_congr rfl fun u _ => hInner u))
  simp only [← Finset.smul_sum,smul_smul]
  rw [show ca*(cb*cu) = cu*(ca*cb) by ring]
  apply congrArg ((cu*(ca*cb)) • ·)
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset U))]
  exact Finset.sum_comm

/-- The original ranked marked sector uses a single canonical source
chart. The two raw graph tape means are taken inside the branch reader
with that roster held fixed. -/
theorem protocolNativePristineRankedMarkedSector_meanReaders
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let after := List.ofFn (encodePreparationCoins slots bits roster.1 roster.2)
    let x := commonInput lam C
    let boundary := (offset x).length
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
    let marks := nativeSourceCastFamily hK T f
    let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
      have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
        congrArg mbqcVertexCount hGeo
      rw [← hs,hVertices]
      exact protocolPreparationPublic_fits lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let U := Fin N → NativeSourceSetupWithoutTags p.bits
    let t : ℕ := 256*(8*protocolScale lam C.encode.length)
    let read (pad : Pad) (mask : Mask) :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
        (fun s => nativeOutputWord width (some s)) (fun i => if i = o then 1 else 0) t q
      nativeSourcePristineMarkedSectorBranch P p N h.2.2.2.2 marks.1 q physical majority (nativeSourceCastFamilyReply hK T f word) neg
    let average : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
      fun pick vertices hFull modes hMarked path hKeep s tags log ρ =>
        (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
          read pad mask pick vertices hFull modes hMarked path hKeep s tags log ρ
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    (Fintype.card U : ℂ)⁻¹ • ∑ u : U,
      nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u (fun _ => default) reference (fun _ => 0)
        t marks.1 marks.2 average := by
  intro m bits slots Pad Mask after x boundary tape plans p h inst hGeo hs hK marks hSize N U t read average
  let _ : NeZero p.side := inst
  rw [protocolNativePristineRankedMarkedSector_commonPlans hFront lam C P reference width roster T f majority q word neg o]
  unfold protocolNativePristineMarkedSectorForPlans
  let val (u : U) (pad : Pad) (mask : Mask) := nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u
    (fun _ => default) reference (fun _ => 0) (t : ℝ) marks.1 marks.2 (read pad mask)
  change (Fintype.card Pad : ℂ)⁻¹ • (∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
    (Fintype.card U : ℝ)⁻¹ • ∑ u : U, val u pad mask) = _
  have hMean := nativeSourceCanonicalPristineLowReadout_meanReaders P p N h.2.2.2.2
    (fun _ => default) reference (fun _ => 0) (t : ℝ) marks.1 marks.2 read
  change (Fintype.card Pad : ℝ)⁻¹ • (∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
    (Fintype.card U : ℝ)⁻¹ • ∑ u : U, val u pad mask) =
    (Fintype.card U : ℝ)⁻¹ • ∑ u : U,
      nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u (fun _ => default) reference (fun _ => 0)
        (t : ℝ) marks.1 marks.2 average at hMean
  simpa only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul] using hMean

end QSampVerif.HNTest.NativeMeasurement
