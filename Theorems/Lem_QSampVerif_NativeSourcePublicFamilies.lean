import Theorems.Lem_QSampVerif_NativeSourcePublicDefect
import Theorems.Lem_QSampVerif_NativeSourceFilteredLinear
import Theorems.Lem_QSampVerif_NativeSourcePublicChronology

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace QSampVerif

/-- Expand the chosen coordinates of a chronological multilinear map
over independent families. All other coordinates keep their supplied
operators. The coefficient is applied once per chosen coordinate. -/
theorem multilinear_selected_family_sum {I F Y : Type*} [DecidableEq I] [Fintype F] [AddCommGroup Y] [Module ℝ Y]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (P : MultilinearMap ℝ V Y) (A : Finset I) (default : ∀ i, V i)
    (coeff : F → ℝ) (term : ∀ i, F → V i) :
    P (fun i => if i ∈ A then ∑ f, coeff f • term i f else default i) =
      ∑ q : (↥A → F), (∏ i : ↥A, coeff (q i)) •
        P (fun i => if h : i ∈ A then term i (q ⟨i,h⟩) else default i) := by
  classical
  let P' := P.domDomRestrict (fun i => i ∈ A) (fun i => default i.val)
  change P' (fun i => ∑ f, coeff f • term i.val f) = _
  rw [P'.map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact P'.map_smul_univ (fun i => coeff (q i)) (fun i => term i.val (q i))

end QSampVerif

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- Public records possible under any of the source's counterfactual
questions. Choices made by a signed source term can generate records
outside the support of the real and reference call alone. -/
noncomputable def nativeSourceQuestionSupport {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (reference : Question 9) : Finset NativeSourcePublicRecord :=
  Finset.univ.image (fun p : (Option SourceAxisRequest × SourceRecord S κ L first) × Qubits 9 =>
    let q := p.1.1.elim reference (preparationQuestion 9)
    let packet := nativeSourceOriginalPacket S κ L first q p.1.2
    (packet.1, packet.2, p.2))

theorem nativeSourcePublicSupport_subset {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (choose : NativeSourceChoice) :
    nativeSourcePublicSupport S κ L first choose ⊆ nativeSourceQuestionSupport S κ L first choose.reference := by
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨⟨b,r⟩, _, rfl⟩
  cases r with
  | inl q =>
    exact Finset.mem_image.mpr ⟨((some choose.axes, q), b), Finset.mem_univ _, rfl⟩
  | inr q =>
    exact Finset.mem_image.mpr ⟨((none, q.2), b), Finset.mem_univ _, rfl⟩

private theorem nativeSourcePublicBranch_zero_of_not_mem {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (r : NativeSourcePublicRecord)
    (hr : r ∉ nativeSourcePublicSupport S κ L first choose) :
    nativeSourcePublicBranch S κ L first next choose r = 0 := by
  ext ρ : 1
  change (∑ p ∈ Finset.univ.filter (fun p => nativeSourcePublicRecord S κ L first choose p = r),
    let K := (nativeCompleteSourceCall S κ L first next choose).op p; K*ρ*Kᴴ) = 0
  have hempty : (Finset.univ.filter (fun p => nativeSourcePublicRecord S κ L first choose p = r)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hr (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
  rw [hempty,Finset.sum_empty]

private noncomputable def appendSourceQuestion {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i)) (k : ℕ)
    (reference : List NativeSourcePublicRecord → Question 9) :
    (List NativeSourcePublicRecord → NativeSourcePublicRecord →
      Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ →ₗ[ℝ]
        Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ) →ₗ[ℝ]
    (NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1)) where
  toFun F := Finsupp.lsum ℝ fun history =>
    ∑ r ∈ nativeSourceQuestionSupport S κ L (first k) (reference history),
      (Finsupp.lsingle (history ++ [r])).comp (F history r)
  map_add' F G := by
    rw [← map_add]
    congr 1
    funext h
    simp only [Pi.add_apply,LinearMap.comp_add,Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext h
    simp only [Pi.smul_apply,LinearMap.comp_smul,Finset.smul_sum]

private theorem nativeSourcePublicTransform_eq_questionSupport {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    nativeSourcePublicTransform S κ L first next choose k =
      appendSourceQuestion S κ L first k (fun h => (choose k h).reference) (fun h r =>
        nativeSourcePublicBranch S κ L (first k) (next k) (choose k h) r) := by
  unfold nativeSourcePublicTransform appendSourceQuestion
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  funext history
  apply Finset.sum_subset (nativeSourcePublicSupport_subset S κ L (first k) (choose k history))
  intro r _ hr
  rw [nativeSourcePublicBranch_zero_of_not_mem S κ L (first k) (next k) (choose k history) r hr,
    LinearMap.comp_zero]

/-- Keep the sent packet, raw reply and final private label while
reindexing the selected rectangular operator to chronological wires. -/
private noncomputable def viewSourceRecord {n : ℕ} (r : NativeSourcePublicRecord) :
    RetainedLabelBlocks n →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  ((Matrix.reindexLinearEquiv ℝ ℂ (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm).toLinearMap).comp
    (LinearMap.proj r.2.2)

/-- A single family contribution at a retained call, retaining every
verifier-visible record for all later message choices. -/
noncomputable def nativeSourceFamilyTransform {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (f : SourceDefectFamily) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  appendSourceQuestion S κ L first k (fun h => (choose k h).reference) fun h r =>
    let c := choose k h
    let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
    (viewSourceRecord r).comp (nativeSourceFilteredFamilyMap S κ L (first k) (next k) c.anchor c.axes c.decode select f)

/-- The outcome-forgotten residual also keeps the opaque packet and raw
answer, so further verifier commands can depend on the same history. -/
noncomputable def nativeSourceResidualTransform {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  appendSourceQuestion S κ L first k (fun h => (choose k h).reference) fun h r =>
    let c := choose k h
    let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
    (viewSourceRecord r).comp (nativeSourceFilteredResidualMap S κ L (first k) (next k) c.anchor c.axes c.reference select)

private theorem nativeSourcePublicBranch_sub_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (r : NativeSourcePublicRecord) :
    let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
    nativeSourcePublicBranch S κ L first next {c with ideal := false} r -
      nativeSourcePublicBranch S κ L first next {c with ideal := true} r =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f •
        (viewSourceRecord r).comp (nativeSourceFilteredFamilyMap S κ L first next c.anchor c.axes c.decode select f)) +
      (viewSourceRecord r).comp (nativeSourceFilteredResidualMap S κ L first next c.anchor c.axes c.reference select) := by
  intro select
  ext ρ : 1
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    ← map_smul,← map_sum,← map_add,nativeSourceFilteredFamilyMap_apply,nativeSourceFilteredResidualMap_apply]
  rcases c with ⟨ideal, anchor, axes, reference, decode⟩
  rcases r with ⟨packet, answer, v⟩
  exact nativeSourcePublicBranch_defect_120 S κ L first next anchor axes decode reference (packet,answer) v ρ

/-- The actual chronological replacement at one position is the sum of
its 120 physical families and its hiding residual, on the original
adaptive classical histories and its incoming quantum register. -/
theorem nativeSourcePublicTransform_sub_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    nativeSourcePublicTransform S κ L first next (fun i h => {choose i h with ideal := false}) k -
      nativeSourcePublicTransform S κ L first next (fun i h => {choose i h with ideal := true}) k =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceFamilyTransform S κ L first next choose k f) +
        nativeSourceResidualTransform S κ L first next choose k := by
  simp only [nativeSourcePublicTransform_eq_questionSupport,nativeSourceFamilyTransform,nativeSourceResidualTransform,
    ← map_add,← map_smul,← map_sum]
  let lift := appendSourceQuestion S κ L first k (fun h => (choose k h).reference)
  let real (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord) :=
    nativeSourcePublicBranch S κ L (first k) (next k) {choose k h with ideal := false} r
  let ideal (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord) :=
    nativeSourcePublicBranch S κ L (first k) (next k) {choose k h with ideal := true} r
  change lift real - lift ideal = _
  have hLift : lift (real - ideal) = lift real - lift ideal := map_sub lift real ideal
  calc
    _ = lift (real - ideal) := hLift.symm
    _ = _ := by
      apply congrArg lift
      funext history r
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
      exact nativeSourcePublicBranch_sub_eq S κ L (first k) (next k) (choose k history) r

/-- At each designated defect, choose one physical signed family or
the outcome-forgotten residual. Calls after the cutoff keep the real
instrument, and all other calls keep the ideal one. -/
theorem nativeSourcePublicStopped_family_sum {n : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (S : QFHEScheme) (κ L : ℕ) (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (k d : ℕ) (A : Finset (Fin k))
    (finish : NativeSourcePublicState n k →ₗ[ℝ] Y) :
    let P := finish.compMultilinearMap (nativeSourcePublicChronologicalApply n ρ k)
    let R (i : Fin k) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin k) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let Δ (i : Fin k) := R i - I i
    let coeff (f : Option SourceDefectFamily) := f.elim 1 sourceDefectCoefficient
    let term (i : Fin k) (f : Option SourceDefectFamily) :=
      f.elim (nativeSourceResidualTransform S κ L first next choose i.val)
        (nativeSourceFamilyTransform S κ L first next choose i.val)
    P (stoppedDefectInput Finset.univ A d R I Δ) =
      ∑ mode : (↥A → Option SourceDefectFamily), (∏ i : ↥A, coeff (mode i)) •
        P (fun i => if h : i ∈ A then term i (mode ⟨i,h⟩)
          else if A.card < d ∨ ∃ j ∈ A, i < j then I i else R i) := by
  intro P R I Δ coeff term
  let outside (i : Fin k) := if A.card < d ∨ ∃ j ∈ A, i < j then I i else R i
  have hTerm (i : Fin k) : Δ i = ∑ f : Option SourceDefectFamily, coeff f • term i f := by
    rw [Fintype.sum_option]
    simp only [coeff,term,Option.elim_none,Option.elim_some,one_smul]
    exact (nativeSourcePublicTransform_sub_eq S κ L first next choose i.val).trans (add_comm _ _)
  have hChoice : stoppedDefectInput Finset.univ A d R I Δ =
      fun i => if i ∈ A then ∑ f : Option SourceDefectFamily, coeff f • term i f else outside i := by
    funext i
    simp only [stoppedDefectInput,Finset.mem_univ,true_and,hTerm,outside]
  rw [hChoice]
  exact multilinear_selected_family_sum P A outside coeff term

/-- A selected residual cut keeps its literal ciphertext packet and
ordered measured first reply, together with the reconstructed label.
The output carries the same earlier public records as its input. -/
theorem nativeSourceResidualTransform_single {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ)
    (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose k history
    let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
    nativeSourceResidualTransform S κ L first next choose k (Finsupp.single history ρ) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L (first k) c.reference,
        let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
        let R := nativeSourceFilteredResidualMap S κ L (first k) (next k) c.anchor c.axes c.reference select ρ r.2.2
        Finsupp.single (history++[r]) (Matrix.reindex e e R) := by
  intro c e
  unfold nativeSourceResidualTransform appendSourceQuestion
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Finsupp.lsum_single,LinearMap.sum_apply,LinearMap.comp_apply]
  rfl

/-- The physical left/right family shares the same earlier history,
public challenge packet, measured first report, and retained label. -/
theorem nativeSourceFamilyTransform_single {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (f : SourceDefectFamily)
    (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose k history
    let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
    nativeSourceFamilyTransform S κ L first next choose k f (Finsupp.single history ρ) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L (first k) c.reference,
        let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
        let R := nativeSourceFilteredFamilyMap S κ L (first k) (next k) c.anchor c.axes c.decode select f ρ r.2.2
        Finsupp.single (history++[r]) (Matrix.reindex e e R) := by
  intro c e
  unfold nativeSourceFamilyTransform appendSourceQuestion
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Finsupp.lsum_single,LinearMap.sum_apply,LinearMap.comp_apply]
  rfl

/-- The exact continuation value of a selected residual sums over full
protected report fibers with the incoming unnormalized operator. -/
theorem nativeSourceResidualTransform_observable {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ)
    (x : NativeSourcePublicState n k) (finish : NativeSourcePublicState n (k+1) →ₗ[ℝ] ℝ) :
    finish (nativeSourceResidualTransform S κ L first next choose k x) =
      ∑ history ∈ x.support,
        let c := choose k history
        let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
        ∑ r ∈ nativeSourceQuestionSupport S κ L (first k) c.reference,
          let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
          let R := nativeSourceFilteredResidualMap S κ L (first k) (next k) c.anchor c.axes c.reference select (x history) r.2.2
          finish (Finsupp.single (history++[r]) (Matrix.reindex e e R)) := by
  have hDecomp : (∑ h ∈ x.support,Finsupp.single h (x h)) = x := by
    ext h : 1
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']
    by_cases hh : h ∈ x.support
    · simp only [hh,if_true]
    · simp only [hh,if_false,Finsupp.notMem_support_iff.mp hh]
  conv_lhs => rw [← hDecomp]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro history _
  have h := nativeSourceResidualTransform_single S κ L first next choose k history (x history)
  dsimp only at h
  rw [h,map_sum]

end QSampVerif.HNTest.NativeLabel
