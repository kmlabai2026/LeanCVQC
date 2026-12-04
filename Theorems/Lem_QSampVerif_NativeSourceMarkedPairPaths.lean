import Theorems.Lem_QSampVerif_HNNativeLabelIdeal
import Theorems.Lem_QSampVerif_NativeSourcePhysicalWindowPaths
import Theorems.Lem_QSampVerif_NativeMarkedFamilyRecords

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Each branch shares a public history and carries its two independently
evolved states. Its nonnegative classical weight includes only common draws. -/
abbrev NativeSourcePairedHistory (n k : ℕ) :=
  (List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
    QState (nativeSourceWidth n k))) →₀ ℝ

noncomputable def nativeSourcePairedDensity (n k : ℕ) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourcePublicState n k :=
  Finsupp.linearCombination ℝ fun r => Finsupp.single r.1 (Matrix.vecMulVec r.2.1 (star r.2.2))

/-- Select one positive state at the same public record, summing the
weights of all refinements that give it the same state. -/
noncomputable def nativeSourcePairedSide (n k : ℕ) (right : Bool) :
    NativeSourcePairedHistory n k →ₗ[ℝ] NativeSourceKetHistory n k :=
  Finsupp.lmapDomain ℝ ℝ fun p => (p.1,if right then p.2.2 else p.2.1)

theorem nativeSourcePairedSide_single {n k : ℕ} (right : Bool) (h : List NativeSourcePublicRecord)
    (u v : QState (nativeSourceWidth n k)) (weight : ℝ) :
    nativeSourcePairedSide n k right (Finsupp.single (h,(u,v)) weight) =
      Finsupp.single (h,if right then v else u) weight := by
  simp only [nativeSourcePairedSide,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

private noncomputable def nativeSourceMarkedSideKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (axes : SourceAxisRequest)
    (r : SourceRecord S κ L first) (good : Bool) (ψ : QState n) : QState (regularTagWidth n) :=
  let label := preparationBits (oldSourceLabel S κ L first axes c.decode r)
  let code := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  MarkedKeepLayout.signedBranch next c.anchor (axes,label) true good
    (compiledCHSHFirstState S κ L (Question.frameWidth 9) first code ψ r)

/-- The two sides of a marked call start from their own input and apply
their chosen G/B alternatives to the same literal encrypted reply. -/
noncomputable def nativeSourceMarkedPairKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (ψ φ : QState n) :
    QState (regularTagWidth n) × QState (regularTagWidth n) :=
  let pair := sourceDefectPair f.2
  (nativeSourceMarkedSideKet S κ L first next c axes r pair.1 ψ,
   nativeSourceMarkedSideKet S κ L first next c axes r pair.2 φ)

private abbrev NonnegativeSourceWeights (A : Type*) := {f : A →₀ ℝ // ∀ p, 0 ≤ f p}

private def zeroWeights {A : Type*} : NonnegativeSourceWeights A := ⟨0,fun _ => le_rfl⟩

private noncomputable def singleWeight {A : Type*} (p : A) : NonnegativeSourceWeights A :=
  ⟨Finsupp.single p 1,fun q => by rw [Finsupp.single_apply]; exact ite_nonneg zero_le_one le_rfl⟩

private noncomputable def sumWeights {A I : Type*} (s : Finset I)
    (f : I → NonnegativeSourceWeights A) : NonnegativeSourceWeights A :=
  ⟨∑ i ∈ s, (f i).val,fun p => by
    rw [Finset.sum_apply']
    exact Finset.sum_nonneg fun i _ => (f i).property p⟩

private noncomputable def scaleWeights {A : Type*} (c : ℝ) (hc : 0 ≤ c)
    (f : NonnegativeSourceWeights A) : NonnegativeSourceWeights A :=
  ⟨c • f.val,fun p => mul_nonneg hc (f.property p)⟩

private noncomputable def markedReadWeights {n : ℕ} {A : Type*} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (r : NativeSourcePublicRecord)
    (save : Qubits 9 → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → NonnegativeSourceWeights A) :
    NonnegativeSourceWeights A :=
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  let read (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
    if markedReconstructsLabel (.paired f) then save r.2.2 axes s twirl
    else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
      save (fun _ => false) axes s twirl else zeroWeights
  match f.1.1 with
  | none => sumWeights (select (preparationQuestion 9 c.axes)) fun s => read c.axes s (fun _ => false)
  | some i => scaleWeights ((5 : ℝ)^8)⁻¹ (inv_nonneg.mpr (pow_nonneg (by norm_num) 8)) <|
      sumWeights (Finset.univ : Finset (Fin 8 → Axis)) fun tags =>
        let axes := independentForcedAxes i tags
        sumWeights (select (preparationQuestion 9 axes)) fun s =>
          scaleWeights ((1 / 2 : ℝ)^19) (pow_nonneg (by norm_num) 19) <|
            sumWeights (Finset.univ : Finset (Qubits 19)) fun twirl => read axes s twirl

private noncomputable def nativeSourceMarkedPairWeights {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) :
    NonnegativeSourceWeights (List NativeSourcePublicRecord × (QState (nativeSourceWidth n (k+1)) ×
      QState (nativeSourceWidth n (k+1)))) :=
  let w := nativeSourceWidth n k
  markedReadWeights S κ L first c f r fun label axes s twirl =>
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    singleWeight (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
      retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w))

/-- Refine a selected signed family into its literal pair histories. The
unused forced settings occur only on families that physically sample them. -/
noncomputable def nativeSourceMarkedPairPacketPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) : NativeSourcePairedHistory n (k+1) :=
  (nativeSourceMarkedPairWeights k S κ L first next c f h r ψ φ).val

private theorem sumWeights_off_point {A I : Type*} (s : Finset I) (f : I → NonnegativeSourceWeights A)
    (p : A) (h : ∀ i ∈ s, (f i).val p = 0) : (sumWeights s f).val p = 0 := by
  unfold sumWeights
  exact (Finset.sum_apply' p).trans (Finset.sum_eq_zero h)

private theorem scaleWeights_off_point {A : Type*} (w : ℝ) (hw : 0 ≤ w)
    (f : NonnegativeSourceWeights A) (p : A) (h : f.val p = 0) : (scaleWeights w hw f).val p = 0 := by
  simp only [scaleWeights,Finsupp.smul_apply,h,smul_zero]

private theorem markedReadWeights_off_point {n : ℕ} {A : Type*} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (r : NativeSourcePublicRecord)
    (save : Qubits 9 → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → NonnegativeSourceWeights A)
    (p : A) (hSave : ∀ label axes s w, (save label axes s w).val p = 0) :
    (markedReadWeights S κ L first c f r save).val p = 0 := by
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  let read (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (w : Qubits 19) :=
    if markedReconstructsLabel (.paired f) then save r.2.2 axes s w
    else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
      save (fun _ => false) axes s w else zeroWeights
  have hRead (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (w : Qubits 19) :
      (read axes s w).val p = 0 := by
    unfold read
    split
    · exact hSave _ _ _ _
    · split
      · exact hSave _ _ _ _
      · exact Finsupp.zero_apply
  let stage (i : Fin 19) (tags : Fin 8 → Axis) :=
    let axes := independentForcedAxes i tags
    sumWeights (select (preparationQuestion 9 axes)) fun s =>
      scaleWeights ((1 / 2 : ℝ)^19) (pow_nonneg (by norm_num) 19) <|
        sumWeights (Finset.univ : Finset (Qubits 19)) fun w => read axes s w
  let paths := match f.1.1 with
    | none => sumWeights (select (preparationQuestion 9 c.axes)) fun s => read c.axes s (fun _ => false)
    | some i => scaleWeights ((5 : ℝ)^8)⁻¹ (inv_nonneg.mpr (pow_nonneg (by norm_num) 8)) <|
        sumWeights (Finset.univ : Finset (Fin 8 → Axis)) (stage i)
  change paths.val p = 0
  unfold paths
  split
  · exact sumWeights_off_point _ _ p (fun s _ => hRead c.axes s _)
  · rename_i i hi
    apply scaleWeights_off_point
    apply sumWeights_off_point
    intro tags _
    unfold stage
    apply sumWeights_off_point
    intro s _
    apply scaleWeights_off_point
    exact sumWeights_off_point _ _ p (fun w _ => hRead (independentForcedAxes i tags) s w)

/-- Every refinement of one marked packet appends exactly that public
record to the existing shared history. -/
theorem nativeSourceMarkedPairPacketPaths_off_record {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k))
    (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n (k+1)) × QState (nativeSourceWidth n (k+1))))
    (hp : p.1 ≠ h ++ [r]) :
    nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ p = 0 := by
  let save (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
    let w := nativeSourceWidth n k
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    singleWeight (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
      retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w))
  have hSave (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (w : Qubits 19) :
      (save label axes s w).val p = 0 := by
    unfold save singleWeight
    rw [Finsupp.single_eq_of_ne]
    exact fun he => hp (congrArg Prod.fst he)
  exact markedReadWeights_off_point S κ L first c f r save p hSave

/-- The exact choice of inherited or freshly drawn native settings on
a fixed public packet. The reading function receives the complete
compatible raw record and native twirl. -/
noncomputable def nativeSourceMarkedRecordFold {R Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (force : Option (Fin 19)) (axes : SourceAxisRequest) (select : SourceAxisRequest → Finset R)
    (read : SourceAxisRequest → R → Qubits 19 → Y) : Y :=
  match force with
  | none => ∑ s ∈ select axes, read axes s (fun _ => false)
  | some i => ((5 : ℝ)^8)⁻¹ • ∑ tags : Fin 8 → Axis,
      let W := independentForcedAxes i tags
      ∑ s ∈ select W, (1 / 2 : ℝ)^19 • ∑ twirl : Qubits 19, read W s twirl

theorem nativeSourceMarkedRecordFold_map {R Y Z : Type*}
    [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid Z] [Module ℝ Z]
    (force : Option (Fin 19)) (axes : SourceAxisRequest) (select : SourceAxisRequest → Finset R)
    (read : SourceAxisRequest → R → Qubits 19 → Y) (f : Y →ₗ[ℝ] Z) :
    f (nativeSourceMarkedRecordFold force axes select read) =
      nativeSourceMarkedRecordFold force axes select (fun a s t => f (read a s t)) := by
  cases force <;> simp only [nativeSourceMarkedRecordFold,map_sum,map_smul]

/-- Resolve a marked packet at its original public record. Both sides of
each alternative share the complete raw response and the exact
auxiliary axes, reconstruction label and native twirl coins. -/
theorem nativeSourceMarkedPairPacketPaths_fold {n : ℕ} {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (k : ℕ) (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep (nativeSourceWidth n k))
    (c : NativeSourceChoice) (f : SourceDefectFamily) (h : List NativeSourcePublicRecord)
    (r : NativeSourcePublicRecord) (ψ φ : QState (nativeSourceWidth n k))
    (read : NativeSourcePairedHistory n (k+1) →ₗ[ℝ] Y) :
    let w := nativeSourceWidth n k
    let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
    let consume (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
      let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
      read (Finsupp.single (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
        retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w)) 1)
    let raw (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      if markedReconstructsLabel (.paired f) then consume r.2.2 axes s twirl
      else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
        consume (fun _ => false) axes s twirl else 0
    read (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
      match f.1.1 with
      | none => ∑ s ∈ select (preparationQuestion 9 c.axes), raw c.axes s (fun _ => false)
      | some i => ((5 : ℝ)^8)⁻¹ • ∑ tags : Fin 8 → Axis,
          let axes := independentForcedAxes i tags
          ∑ s ∈ select (preparationQuestion 9 axes), (1 / 2 : ℝ)^19 • ∑ twirl : Qubits 19, raw axes s twirl := by
  intro w select consume raw
  let save (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    singleWeight (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
      retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w))
  have hRaw (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :
      read ((if markedReconstructsLabel (.paired f) then save r.2.2 axes s twirl
        else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
          save (fun _ => false) axes s twirl else zeroWeights).val) = raw axes s twirl := by
    unfold raw
    split
    · rfl
    · split
      · rfl
      · exact map_zero read
  cases hF : f.1.1 with
  | none =>
    simp only [nativeSourceMarkedPairPacketPaths, nativeSourceMarkedPairWeights, markedReadWeights,
      hF, sumWeights, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact hRaw c.axes s _
  | some i =>
    simp only [nativeSourceMarkedPairPacketPaths, nativeSourceMarkedPairWeights, markedReadWeights,
      hF, scaleWeights, sumWeights, map_smul, map_sum]
    apply congrArg (fun z : Y => ((5 : ℝ)^8)⁻¹ • z)
    apply Finset.sum_congr rfl
    intro tags _
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun z : Y => (1 / 2 : ℝ)^19 • z)
    apply Finset.sum_congr rfl
    intro twirl _
    exact hRaw _ s twirl

theorem nativeSourceMarkedPairPacketPaths_fold_exact {n : ℕ} {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (k : ℕ) (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep (nativeSourceWidth n k))
    (c : NativeSourceChoice) (f : SourceDefectFamily) (h : List NativeSourcePublicRecord)
    (r : NativeSourcePublicRecord) (ψ φ : QState (nativeSourceWidth n k))
    (read : NativeSourcePairedHistory n (k+1) →ₗ[ℝ] Y) :
    let w := nativeSourceWidth n k
    let select (U : SourceAxisRequest) := nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 U)
    let consume (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
      let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
      read (Finsupp.single (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
        retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w)) 1)
    let raw (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :=
      if markedReconstructsLabel (.paired f) then consume r.2.2 axes s twirl
      else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
        consume (fun _ => false) axes s twirl else 0
    read (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
      nativeSourceMarkedRecordFold f.1.1 c.axes select raw :=
  nativeSourceMarkedPairPacketPaths_fold k S κ L first next c f h r ψ φ read

private theorem sourceWeights_ite_val {A : Type*} (p : Prop) [Decidable p] (a b : NonnegativeSourceWeights A) :
    (if p then a else b).val = if p then a.val else b.val := by split <;> rfl

private theorem markedReadWeights_map_eq {n : ℕ} {A B : Type*} [AddCommMonoid B] [Module ℝ B]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (r : NativeSourcePublicRecord) (T : (A →₀ ℝ) →ₗ[ℝ] B)
    (a b : Qubits 9 → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → NonnegativeSourceWeights A)
    (h : ∀ label axes s twirl, T (a label axes s twirl).val = T (b label axes s twirl).val) :
    T (markedReadWeights S κ L first c f r a).val = T (markedReadWeights S κ L first c f r b).val := by
  rcases f with ⟨⟨i,reconstruct⟩,pair⟩
  cases i with
  | none =>
    simp only [markedReadWeights,sumWeights,sourceWeights_ite_val,zeroWeights,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    split
    · exact h _ _ _ _
    · split
      · exact h _ _ _ _
      · rfl
  | some i =>
    simp only [markedReadWeights,sumWeights,scaleWeights,sourceWeights_ite_val,zeroWeights,map_smul,map_sum]
    apply congrArg (fun x : B => ((5 : ℝ)^8)⁻¹ • x)
    apply Finset.sum_congr rfl
    intro tags _
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun x : B => ((1 / 2 : ℝ)^19) • x)
    apply Finset.sum_congr rfl
    intro twirl _
    split
    · exact h _ _ _ _
    · split
      · exact h _ _ _ _
      · rfl

theorem nativeSourceMarkedPairPacketPaths_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) :
    let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
    nativeSourcePairedDensity n (k+1) (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
      Finsupp.single (h++[r]) (Matrix.reindex e e
        (nativeSourceFilteredFamily S κ L first next c.anchor c.axes c.decode
          (nativeSourcePublicSelection S κ L first (r.1,r.2.1)) (Matrix.vecMulVec ψ (star φ)) f r.2.2)) := by
  intro e
  let w := nativeSourceWidth n k
  let lift := (Finsupp.lsingle (h++[r])).comp
    (Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap
  let D := nativeSourcePairedDensity n (k+1)
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  let ρ := Matrix.vecMulVec ψ (star φ)
  have hSave (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :
      let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ φ
      let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
      D (Finsupp.single (h++[r],(retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis w,
        retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis w)) 1) =
        lift (markedAnswerRead label (nativeWordChannel C (nativeMarkedRawCross S κ L first next c.anchor
          axes c.decode s f.2 ρ))) := by
    intro pair C
    rw [show nativeMarkedRawCross S κ L first next c.anchor axes c.decode s f.2 ρ =
      Matrix.vecMulVec pair.1 (star pair.2) from
      nativeMarkedRawCross_actual S κ L first next c.anchor axes c.decode s f.2 ψ φ]
    rw [nativeWordChannel_dyad,markedAnswerRead_apply,retainedAnswerBlock_vecMulVec]
    simp only [D,nativeSourcePairedDensity,Finsupp.linearCombination_single,one_smul,lift,
      LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv,Finsupp.lsingle_apply]
    rfl
  change D (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
    lift (nativeSourceFilteredFamily S κ L first next c.anchor c.axes c.decode select ρ f r.2.2)
  rw [nativeSourceFilteredFamily_eq_markedRecords]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    simp only [nativeSourceMarkedPairPacketPaths,nativeSourceMarkedPairWeights,markedReadWeights,nativeMarkedFamilyRecordValue,
      sumWeights,sourceWeights_ite_val,singleWeight,zeroWeights,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    split
    · exact hSave _ _ _ _
    · split
      · exact hSave _ _ _ _
      · simp only [map_zero]
  | some i =>
    simp only [nativeSourceMarkedPairPacketPaths,nativeSourceMarkedPairWeights,markedReadWeights,nativeMarkedFamilyRecordValue,
      sumWeights,scaleWeights,sourceWeights_ite_val,singleWeight,zeroWeights,map_smul,map_sum]
    apply congrArg (fun x : NativeSourcePublicState n (k+1) => ((5 : ℝ)^8)⁻¹ • x)
    apply Finset.sum_congr rfl
    intro tags _
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (fun x : NativeSourcePublicState n (k+1) => (1 / 2 : ℝ)^19 • x)
    apply Finset.sum_congr rfl
    intro twirl _
    exact hSave _ _ _ _

theorem nativeSourceMarkedPairPacketPaths_nonneg {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) :
    ∀ p, 0 ≤ nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ p :=
  (nativeSourceMarkedPairWeights k S κ L first next c f h r ψ φ).property

private theorem nativeSourceMarkedPairKet_side_congr {w : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep w) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (record : SourceRecord S κ L first) (ψ φ ψ' φ' : QState w) (right : Bool)
    (hInput : (if right then φ else ψ) = (if right then φ' else ψ')) :
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes record
    (if right then (pair ψ φ).2 else (pair ψ φ).1) =
      (if right then (pair ψ' φ').2 else (pair ψ' φ').1) := by
  intro pair
  cases right with
  | false =>
    simp only [Bool.false_eq_true,if_false] at hInput
    exact congrArg (nativeSourceMarkedSideKet S κ L first next c axes record (sourceDefectPair f.2).1) hInput
  | true =>
    simp only [if_true] at hInput
    exact congrArg (nativeSourceMarkedSideKet S κ L first next c axes record (sourceDefectPair f.2).2) hInput

/-- The positive marginal on a fixed marked family is independent of
the incoming state on the other side of the signed term. -/
theorem nativeSourceMarkedPairPacketPaths_side_congr {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ ψ' φ' : QState (nativeSourceWidth n k)) (right : Bool)
    (hInput : (if right then φ else ψ) = (if right then φ' else ψ')) :
    nativeSourcePairedSide n (k+1) right
      (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
    nativeSourcePairedSide n (k+1) right
      (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ' φ') := by
  let w := nativeSourceWidth n k
  let side := nativeSourcePairedSide n (k+1) right
  let save (a b : QState w) (label : Qubits 9) (axes : SourceAxisRequest) (s : SourceRecord S κ L first)
      (twirl : Qubits 19) : NonnegativeSourceWeights
        (List NativeSourcePublicRecord × (QState (nativeSourceWidth n (k+1)) × QState (nativeSourceWidth n (k+1)))) :=
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes s a b
    let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
    let ket (v : QState (regularTagWidth w)) := retainedRecordedKet label (runLayered C v) ∘ retainedLayoutBasis w
    singleWeight (h++[r],(ket pair.1,ket pair.2))
  change side (markedReadWeights S κ L first c f r (save ψ φ)).val =
    side (markedReadWeights S κ L first c f r (save ψ' φ')).val
  apply markedReadWeights_map_eq
  intro label axes s twirl
  let C := nativeMarkedContinuationWord w (.paired f) c.axes twirl false
  let ket (a : QState (regularTagWidth w)) : QState (nativeSourceWidth n (k+1)) :=
    retainedRecordedKet label (runLayered C a) ∘ retainedLayoutBasis w
  let pair := nativeSourceMarkedPairKet S κ L first next c f axes s
  have hSingle (a b : QState (nativeSourceWidth n (k+1))) :
      side (Finsupp.single (h++[r],(a,b)) 1) =
        Finsupp.single (h++[r],if right then b else a) 1 :=
    nativeSourcePairedSide_single (n := n) (k := k+1) right (h++[r]) a b 1
  change side (Finsupp.single (h++[r],(ket (pair ψ φ).1,ket (pair ψ φ).2)) 1) =
    side (Finsupp.single (h++[r],(ket (pair ψ' φ').1,ket (pair ψ' φ').2)) 1)
  rw [hSingle,hSingle]
  have hSelect := nativeSourceMarkedPairKet_side_congr S κ L first next c f axes s ψ φ ψ' φ' right hInput
  have hRecorded := congrArg (fun a => Finsupp.single (h++[r],ket a) (1 : ℝ)) hSelect
  simpa only [apply_ite] using hRecorded

end QSampVerif.HNTest.NativeLabel
