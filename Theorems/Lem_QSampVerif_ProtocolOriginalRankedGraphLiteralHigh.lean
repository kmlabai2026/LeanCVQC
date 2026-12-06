import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHighAccepted

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 13900

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- Discharge the positive observer hypothesis directly from the
literal graph seed observer's authentic tape and history witnesses. -/
theorem protocolNativeSelectedGraphObserver_ofWitness {A O I : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O)
    (tape : I → Str) (history : I → Transcript)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (h : ∀ a, observe a = 0 ∨ ∃ i, observe a = protocolNativeTargetCutOutput front prior V P lam C
      (tape i) (front.rounds (commonInput lam C)) (history i) decode) :
    ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe := by
  intro a
  rcases h a with ha | ⟨i,ha⟩
  · exact Or.inl ha
  · exact Or.inr ⟨tape i,history i,ha⟩

private theorem finiteRecordPaths_reindex {P : Prover} {p : List MBQCCopyPlan} {S : Type*}
    [Fintype S] [DecidableEq S] {cap start : ℕ} {Y : Type*} [AddCommMonoid Y]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (val : r.Hist → r.Tail → Y) :
    (∑ f : r.Hist, ∑ t : r.Tail, val f t) =
      ∑ a : Path P start r.count, ∑ q : FutureUseMasks r.width 0 r.count, ∑ t : r.Tail,
        val (r.literalHistoryEquiv (a,q)) t := by
  rw [← r.literalHistoryEquiv.sum_comp (fun f => ∑ t : r.Tail, val f t),Fintype.sum_prod_type]

/-- The diagonal of the guarded original Fourier rows on the high
graph event is bounded after the literal selected-pad observer. The
index order is the actual raw graph path, its complete Pauli tape,
and its terminal response, as in the guarded seed expansion. -/
theorem originalRankedPreparationGraphHighAccepted_onPaths {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (threshold : ℕ) :
    let m := kind.copies ell
    let plans := originalRankedPreparationPlans kind v ell bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v ell bits π before after order baseRank baseColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry kind v ell bits π before after order baseRank r baseColors c
    ∀ (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ r c, MBQCOriginalRosterCoherentSide P.n (plans r c) S 0)
      (selected : ∀ r c, A ↪ Rows (plans r c))
      (columns : ∀ r c, ∀ i : Fin (plans r c).length, 0 < (plans r c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → (Fin m → Bool) → Prop) [DecidablePred (Function.uncurry active)]
      (observe : Path P start record.count → FutureUseMasks record.width 0 record.count → record.Tail →
        Equiv.Perm (Fin m) → (Fin m → Bool) → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)),
    (∀ a q t r c, active r c → ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe a q t r c)) →
    (∀ r c, active r c → u.cipher = (w r c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom r c) S 0)) →
    (∀ r c, active r c → mbqcOriginalRosterGeometryCharacters (geom r c) 0 u.charge = (w r c).charge) →
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let support (a : Path P start record.count) (q : FutureUseMasks record.width 0 record.count) :=
      originalRankedPreparationDetectedSupport base address marks (record.onPath a q record.terminal).pauli
    let output (a : Path P start record.count) (q : FutureUseMasks record.width 0 record.count) (t : record.Tail)
        (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then
        let actual := (record.onPath a q t).transport (geom r c)
        actual.selectedPairedOutput (columns r c) (w r c) (w r c) actual.frames actual.frames
          (selected r c) aux (observe a q t r c)
      else 0
    let exceptional := ∑ a : Path P start record.count, ∑ q : FutureUseMasks record.width 0 record.count,
      ∑ t : record.Tail, if threshold ≤ (support a q).card then
        (m.factorial : ℂ)⁻¹ • (∑ r, ((2 : ℂ)^m)⁻¹ • ∑ c, output a q t r c) else 0
    acceptedL1 exceptional ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher := by
  intro m plans base address geom record u w selected columns active _ observe hObserve hCipher hCharge hClear hTouched
    support output exceptional
  let E := record.literalHistoryEquiv
  let observer (f : record.Hist) (t : record.Tail) := observe (E.symm f).1 (E.symm f).2 t
  have hPhysical (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) (ha : active r c) :
      ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observer f t r c) :=
    hObserve (E.symm f).1 (E.symm f).2 t r c ha
  let value (f : record.Hist) (t : record.Tail) :=
    if threshold ≤ (originalRankedPreparationDetectedSupport base address marks
      (record.onHistory f record.terminal).pauli).card then
      (m.factorial : ℂ)⁻¹ • ∑ r, ((2 : ℂ)^m)⁻¹ • ∑ c,
        if active r c then ((record.onHistory f t).transport (geom r c)).selectedPositiveOutput
          (columns r c) (w r c) (selected r c) aux (observer f t r c) else 0
    else 0
  have hHigh : acceptedL1 (∑ f : record.Hist, ∑ t : record.Tail, value f t) ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher :=
    originalRankedPreparationGraphHighAccepted_le front prior V P lam C decode cap start kind v ell bits π before after order
      baseRank baseColors marks η hη aux threshold record u w selected columns active observer hPhysical hCipher hCharge hClear hTouched
  have hEq : (∑ f : record.Hist, ∑ t : record.Tail, value f t) = exceptional := by
    rw [finiteRecordPaths_reindex]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
    unfold value support output
    have hObs : observer (record.literalHistoryEquiv (a,q)) t = observe a q t := by
      change observe (E.symm (E (a,q))).1 (E.symm (E (a,q))).2 t = _
      rw [Equiv.symm_apply_apply]
    change (if threshold ≤ (support a q).card then _ else _) = _
    simp only [hObs,MBQCOriginalRankedGraphRecord.selectedPairedOutput_diag]
    rfl
  exact (congrArg acceptedL1 hEq).symm.le.trans hHigh

end

end QSampVerif.HNTest.NativeMeasurement
