import Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape
  protocolNativePristineTailMarkedAmplitude protocolNativePristinePhysicalSourceBranch
  protocolNativeSourceCoinWidth protocolPreparationPublicSetup protocolPreparationGeometry protocolScale commonInput TargetCircuit.encode

private abbrev SourceFamily (K : ℕ) := Σ marks : Finset (Fin K), ↥marks → SourceDefectFamily

/-- Carry the proposed raw reply word along the original marked grid
transport. -/
def nativeSourceCastFamilyReply {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    (↥T → Qubits 9) ≃ (↥(nativeSourceCastFamily h T f).1 → Qubits 9) := by
  subst K'
  exact Equiv.refl _

/-- Restrict the canonical raw source reader to one original majority,
marked reply word and minority Pauli sign. -/
noncomputable def nativeSourcePristineMarkedSectorBranch {S : QFHEScheme} (P : Prover) (p : RSPPublicSetup) [NeZero p.side]
    (N : ℕ) (hK : p.modes.length = p.side*p.side) (marks : Finset (Fin p.modes.length))
    {t : ℕ} (q : Fin t → Fin 4)
    (physical : NativeSourceCanonicalBranchReader (S := S) P p N ℂ)
    (majority : Bool) (word : ↥marks → Qubits 9) (neg : Bool) : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
  fun pick T₀ hFull modes hMarked path hKeep s a log ρ =>
    let side := nativeSourceCanonicalMajority (S := S) P p N
    let answers := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK marks
    let phase := nativeSourceMinorityPauliSign
      (nativeSourceMinoritySites p.side T₀ (nativeSourceCopiedOrientation T₀ s)) q
    let record : Bool × (↥marks → Qubits 9) × Bool :=
      (side pick T₀ hFull modes hMarked path hKeep s a log ρ,
        answers pick T₀ hFull modes hMarked path hKeep s a log ρ,decide (phase = -1))
    if record = (majority,word,neg) then physical pick T₀ hFull modes hMarked path hKeep s a log ρ else 0

/-- Read one original marked source sector with the compiled plans
specified by the physical roster. -/
noncomputable def protocolNativePristineMarkedSectorForPlans (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (plans : List MBQCCopyPlan) (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C)
    (later : Str) (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (t : ℕ) (majority : Bool) (q : Fin t → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) : ℂ :=
  let x := commonInput lam C
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let K := (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
  let hK : K = p.modes.length := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
    have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
      congrArg mbqcVertexCount hGeo
    rw [← hs,hVertices]
    exact protocolPreparationPublic_fits lam C
  let marks : SourceFamily p.modes.length := nativeSourceCastFamily hK T f
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let decode (s : Str) := nativeOutputWord width (some s)
  let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later decode weight t
  let actualWord : ↥marks.1 → Qubits 9 := nativeSourceCastFamilyReply (K := K) (K' := p.modes.length) hK T f word
  let read := nativeSourcePristineMarkedSectorBranch (S := S) P p N h.2.2.2.2 marks.1 q (physical q) majority actualWord neg
  (Fintype.card B : ℝ)⁻¹ • ∑ setup : B,
    nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 setup (fun _ => default) reference (fun _ => 0)
      t marks.1 marks.2 read

/-- A single actual marked source sector before combining the original
minority signs. Its first-reply classification and verifier readout
are exactly those of the original raw source records. -/
noncomputable def protocolNativePristineTailMarkedSector (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (t : ℕ) (majority : Bool) (q : Fin t → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) : ℂ :=
  let boundary := (offset (commonInput lam C)).length
  let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  protocolNativePristineMarkedSectorForPlans S b front prior V suffix family lam C P reference width
    (protocolRosterPlansFromTape lam C boundary tape) (protocolRosterPlansFromTape_geometry lam C boundary tape)
    later weight T f t majority q word neg

private theorem markedSector_read_real {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (w scale : ℝ) (read : A → B → C → D → Bool → ℂ) :
    w * (∑ u, scale * ∑ b, ∑ q, ∑ word, ∑ neg : Bool, (if neg then (-1 : ℝ) else 1) * (read u b q word neg).re) =
    (scale • ∑ b, ∑ q, ∑ word, ∑ neg : Bool,
      (if neg then (-1 : ℂ) else 1) • (w • ∑ u, read u b q word neg)).re := by
  have hSign (b : Bool) (z : ℂ) : ((if b then (-1 : ℂ) else 1) • z).re = (if b then (-1 : ℝ) else 1) * z.re := by
    cases b <;> simp [smul_eq_mul]
  simp only [Complex.smul_re,Complex.re_sum,hSign]
  simp only [smul_eq_mul,Finset.mul_sum]
  let value (u : A) (b : B) (q : C) (word : D) (neg : Bool) :=
    w*(scale*((if neg then (-1 : ℝ) else 1)*(read u b q word neg).re))
  calc
    _ = ∑ u : A, ∑ b : B, ∑ q : C, ∑ word : D, ∑ neg : Bool, value u b q word neg := rfl
    _ = ∑ b : B, ∑ q : C, ∑ word : D, ∑ neg : Bool, ∑ u : A, value u b q word neg := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
      refine Finset.sum_congr rfl fun word _ => ?_
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun word _ =>
        Finset.sum_congr rfl fun neg _ => Finset.sum_congr rfl fun u _ => ?_
      unfold value
      ring

/-- The real original marked amplitude is the exact signed sum of its
physical majority and marked-reply sectors on the public source grid. -/
theorem protocolNativePristineTailMarkedAmplitude_re_sectors
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (later : Str)
    (weight : Qubits width → ℝ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) :
    let x := commonInput lam C
    let t : ℕ := 256*(8*protocolScale lam C.encode.length)
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width later weight T f).re =
      (scale • ∑ side : Bool, ∑ q : Fin t → Fin 4, ∑ word : ↥T → Qubits 9, ∑ neg : Bool,
        (if neg then (-1 : ℂ) else 1) • protocolNativePristineTailMarkedSector S b front prior V suffix offset family lam C P
          reference width later weight T f t side q word neg).re := by
  intro x t scale hTime hClock hPrior
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length base
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hT : 256*p.defect = t := by unfold p t protocolPreparationFrontSetup; rfl
  let sectorSum (k : ℕ) := (((2 : ℝ)^k/(4 : ℝ)^k) • ∑ side : Bool, ∑ q : Fin k → Fin 4, ∑ word : ↥T → Qubits 9,
    ∑ neg : Bool, (if neg then (-1 : ℂ) else 1) • protocolNativePristineTailMarkedSector S b front prior V suffix offset family
      lam C P reference width later weight T f k side q word neg).re
  change _ = sectorSum t
  rw [← hT]
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
  let marks := nativeSourceCastFamily hK T f
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let B := Fin N → NativeSourceSetupWithoutTags p.bits
  let Tapes := Fin (256*p.defect) → Fin 4
  let Words := ↥marks.1 → Qubits 9
  let wordEquiv : (↥T → Qubits 9) ≃ Words := nativeSourceCastFamilyReply hK T f
  have hPauli := protocolNativePristineTailMarkedAmplitude_pauliReadout hFront hSuffix hCap hAcceptFront hNext
    lam C P reference width later weight T f hTime hClock hPrior
  rw [hPauli]
  unfold sectorSum
  let part := protocolNativePristineTailMarkedSector S b front prior V suffix offset family lam C P reference width later weight T f (256*p.defect)
  let value (u : B) (side : Bool) (q : Tapes) (word : Words) (neg : Bool) :=
    let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
      have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
        congrArg mbqcVertexCount hGeo
      rw [← hs,hVertices]
      exact protocolPreparationPublic_fits lam C
    let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
      (fun s => nativeOutputWord width (some s)) weight (256*p.defect)
    nativeSourceCanonicalPristineLowReadout P p N h.2.2.2.2 u (fun _ => default) reference (fun _ => 0)
      ((256*p.defect : ℕ) : ℝ) marks.1 marks.2
        (nativeSourcePristineMarkedSectorBranch P p N h.2.2.2.2 marks.1 q (physical q) side word neg)
  have hPart (side : Bool) (q : Tapes) (word : ↥T → Qubits 9) (neg : Bool) :
      part side q word neg = (Fintype.card B : ℝ)⁻¹ • ∑ u : B, value u side q (wordEquiv word) neg := by
    unfold part protocolNativePristineTailMarkedSector protocolNativePristineMarkedSectorForPlans value wordEquiv
    rfl
  change (Fintype.card B : ℝ)⁻¹ * ∑ u : B, ((2 : ℝ)^(256*p.defect)/(4 : ℝ)^(256*p.defect)) *
    ∑ side : Bool, ∑ q : Tapes, ∑ word : Words, ∑ neg : Bool,
      (if neg then (-1 : ℝ) else 1) * (value u side q word neg).re = _
  refine (markedSector_read_real (Fintype.card B : ℝ)⁻¹ ((2 : ℝ)^(256*p.defect)/(4 : ℝ)^(256*p.defect)) value).trans ?_
  apply congrArg Complex.re
  apply congrArg (((2 : ℝ)^(256*p.defect)/(4 : ℝ)^(256*p.defect)) • ·)
  refine Finset.sum_congr rfl fun side _ => Finset.sum_congr rfl fun q _ => ?_
  refine (wordEquiv.sum_comp (fun word => ∑ neg : Bool, (if neg then (-1 : ℂ) else 1) •
    ((Fintype.card B : ℝ)⁻¹ • ∑ u : B, value u side q word neg))).symm.trans ?_
  exact Finset.sum_congr rfl fun word _ => Finset.sum_congr rfl fun neg _ =>
    congrArg ((if neg then (-1 : ℂ) else 1) • ·) (hPart side q word neg).symm

end QSampVerif.HNTest.NativeMeasurement
