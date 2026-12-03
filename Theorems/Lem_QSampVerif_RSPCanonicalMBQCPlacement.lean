import Theorems.Lem_QSampVerif_RSPRetainedRoutePlacement
import Theorems.Lem_QSampVerif_RSPHonestRetainedContinuationMass
import Theorems.Lem_QSampVerif_RSPHonestMBQCProver
import Theorems.Lem_QSampVerif_RSPPlacedTerminalEffect
import Theorems.Lem_QSampVerif_RSPRetainedPostEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid NativeRoundSerializer NativeEvalProgram
open BoundedStackExecution Turing
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ}

private def join {a b n : ℕ} (e : Fin a ↪ Fin n) (f : Fin b ↪ Fin n) (h : ∀ i j, e i ≠ f j) : Fin (a+b) ↪ Fin n where
  toFun := Fin.addCases e f
  inj' := by
    intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.addCases_left,Fin.addCases_right] at hij
    · exact congrArg (Fin.castAdd b) (e.injective hij)
    · exact (h _ _ hij).elim
    · exact (h _ _ hij.symm).elim
    · exact congrArg (Fin.natAdd a) (f.injective hij)

/-- Place the chronological retained references and the public output
bank on their actual disjoint data wires, followed by fresh work. -/
def physicalPlacement {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) :
    Fin (width r copies) ↪ Fin (n+mbqcVertexCount copies*7) :=
  let cast : Fin (width r copies) ↪ Fin ((r*r*9+r*r)+mbqcVertexCount copies*7) :=
    Fin.castLEEmb (by unfold width work; omega)
  cast.trans (appendScratchPlacement (join reference destination clear) (mbqcVertexCount copies*7))

theorem physicalPlacement_reference {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) (i : Fin (r*r*9)) :
    physicalPlacement copies reference destination clear (Fin.castAdd (work r copies) i) =
      Fin.castAdd (mbqcVertexCount copies*7) (reference i) := by
  unfold physicalPlacement
  change appendScratchPlacement (join reference destination clear) (mbqcVertexCount copies*7)
    (Fin.castAdd (mbqcVertexCount copies*7) (Fin.castAdd (r*r) i)) = _
  rw [appendScratchPlacement_data]
  have h : join reference destination clear (Fin.castAdd (r*r) i) = reference i := by
    change Fin.addCases (motive := fun _ => Fin n) (fun j => reference j) (fun j => destination j) (Fin.castAdd _ i) = _
    rw [Fin.addCases_left]
  exact congrArg (Fin.castAdd (mbqcVertexCount copies*7)) h

theorem physicalPlacement_destination {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) (i : Fin (r*r)) :
    physicalPlacement copies reference destination clear
      (Fin.cast (by unfold width work; omega) (Fin.castAdd (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9) i))) =
      Fin.castAdd (mbqcVertexCount copies*7) (destination i) := by
  unfold physicalPlacement
  change appendScratchPlacement (join reference destination clear) (mbqcVertexCount copies*7)
    (Fin.castAdd (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9) i)) = _
  rw [appendScratchPlacement_data]
  have h : join reference destination clear (Fin.natAdd (r*r*9) i) = destination i := by
    change Fin.addCases (motive := fun _ => Fin n) (fun j => reference j) (fun j => destination j) (Fin.natAdd _ i) = _
    rw [Fin.addCases_right]
  exact congrArg (Fin.castAdd (mbqcVertexCount copies*7)) h

theorem physicalPlacement_work {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) (i : Fin (mbqcVertexCount copies*7)) :
    physicalPlacement copies reference destination clear
      (Fin.cast (by unfold width work; omega) (Fin.natAdd (r*r*9+r*r) i)) = Fin.natAdd n i := by
  unfold physicalPlacement
  change appendScratchPlacement (join reference destination clear) (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9+r*r) i) = _
  rw [appendScratchPlacement_scratch]

/-- The physical active data and workspace coordinates agree with the
checked placement used by the concrete MBQC prover. -/
theorem physicalPlacement_active {n : ℕ} (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (reference : Fin (r*r*9) ↪ Fin n) (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j)
    (data : ℕ) (fit : data+mbqcVertexCount copies ≤ n) (hDest : ∀ i, (destination i).val = data+i.val) :
    let m := mbqcVertexCount copies
    let part := mbqcSplitPlacement (n := width r copies) m (r*r*9) (r*r*9+r*r) (by omega) (by unfold width work; omega)
    part.trans (physicalPlacement copies reference destination clear) = mbqcSplitPlacement m data n fit (Nat.le_refl _) := by
  intro m part
  let E := physicalPlacement copies reference destination clear
  apply Function.Embedding.ext
  intro i
  induction i using Fin.addCases with
  | left j =>
    have he : part (Fin.castAdd (m*7) j) =
        Fin.cast (by unfold width work; omega) (Fin.castAdd (m*7) (Fin.natAdd (r*r*9) (Fin.castLE hM j))) := by
      apply Fin.ext
      rw [mbqcSplitPlacement_val]
      simp only [Fin.val_castAdd,if_pos j.isLt,Fin.val_cast,Fin.val_natAdd,Fin.val_castLE]
    change E (part (Fin.castAdd (m*7) j)) = _
    rw [he,physicalPlacement_destination]
    apply Fin.ext
    rw [mbqcSplitPlacement_val]
    simp only [Fin.val_castAdd,if_pos j.isLt,hDest,Fin.val_castLE]
  | right j =>
    have h : ¬ (Fin.natAdd m j).val < m := by simp
    have he : part (Fin.natAdd m j) = Fin.cast (by unfold width work; omega) (Fin.natAdd (r*r*9+r*r) j) := by
      apply Fin.ext
      rw [mbqcSplitPlacement_val,if_neg h]
      simp only [Fin.val_natAdd,Fin.val_cast,Nat.add_sub_cancel_left]
    change E (part (Fin.natAdd m j)) = _
    rw [he,physicalPlacement_work]
    apply Fin.ext
    rw [mbqcSplitPlacement_val,if_neg h]
    simp only [Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem physicalPlacement_unoccupiedWork {n t : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j)
    (occupied : Fin t ↪ Fin n) (hDest : ∀ i, destination i ∉ Set.range occupied)
    (j : Fin (work r copies)) :
    physicalPlacement copies reference destination clear (Fin.natAdd (r*r*9) j) ∉
      Set.range (occupied.trans (Fin.castLEEmb (Nat.le_add_right n (mbqcVertexCount copies*7)))) := by
  induction j using Fin.addCases with
  | left i =>
    have he : Fin.natAdd (r*r*9) (Fin.castAdd (mbqcVertexCount copies*7) i) =
        Fin.cast (by omega) (Fin.castAdd (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9) i)) := Fin.ext rfl
    rw [he,physicalPlacement_destination]
    rintro ⟨s,hs⟩
    exact hDest i ⟨s,Fin.ext (congrArg (fun u : Fin (n+mbqcVertexCount copies*7) => u.val) hs)⟩
  | right i =>
    have he : Fin.natAdd (r*r*9) (Fin.natAdd (r*r) i) =
        Fin.cast (by omega) (Fin.natAdd (r*r*9+r*r) i) := by
      apply Fin.ext
      simp only [Fin.val_natAdd,Fin.val_cast,Nat.add_assoc]
    rw [he,physicalPlacement_work]
    rintro ⟨s,hs⟩
    have hv := congrArg Fin.val hs
    change (occupied s).val = n+i.val at hv
    have hf := (occupied s).isLt
    omega

section Honest

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)] (d : HonestRSPSchedule r)

private theorem destination_fits (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) :
    routedComputationBase A d+r*r ≤ d.tag.width A := by
  have h : d.attempts*d.tag.stride + mbqcVertexCount [(r*r,1)] ≤ d.tag.pipeline.data := by
    simpa only [mbqcVertexCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,MBQCDimensions.vertices,Nat.one_mul,Nat.add_zero] using hFull
  simpa only [mbqcVertexCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,MBQCDimensions.vertices,Nat.one_mul,Nat.add_zero]
    using routedComputationBase_fits A d [(r*r,1)] h

def honestDestination (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) : Fin (r*r) ↪ Fin (d.tag.width A) :=
  wireOffset (routedComputationBase A d) (destination_fits A d hFull)

private theorem attemptWire_below_destination (i : Fin d.attempts) (j : Fin d.attempt.n) :
    (d.attemptWire A i j).val < routedComputationBase A d := by
  change d.tag.pipeline.compilerWidth A+d.tag.stride*i.val+j.val < d.tag.pipeline.compilerWidth A+d.attempts*d.tag.stride
  have hi := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ,Nat.mul_comm d.tag.stride d.attempts] at hi
  have hLocal := d.attemptFits
  have hj := j.isLt
  omega

theorem honestDestination_unoccupied (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) (i : Fin (r*r)) :
    honestDestination A d hFull i ∉ Set.range (d.allAttemptWires A) := by
  rintro ⟨q,h⟩
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective q
  simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at h
  have hValue := congrArg Fin.val h
  change (d.attemptWire A j k).val = routedComputationBase A d+i.val at hValue
  exact (Nat.not_lt_of_ge ((Nat.le_add_right (routedComputationBase A d) i.val).trans_eq hValue.symm))
    (attemptWire_below_destination A d j k)

variable [NeZero r]

private theorem honestReferences_disjoint (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : ∀ i j,
    rspTagReferenceBank r (d.attemptReferences A) keep i ≠ honestDestination A d hFull j := by
  intro i j he
  obtain ⟨⟨v,k⟩,rfl⟩ := (rspTagReferenceOrder r).surjective i
  rw [rspTagReferenceBank_at] at he
  apply honestDestination_unoccupied A d hFull j
  refine ⟨finProdFinEquiv (keep v,d.reference k),?_⟩
  simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  exact he

/-- The concrete physical embedding chooses the exact chronological
attempt references, the interpreter's public routed output bank, and
the prover's appended scratch suffix. -/
def honestPlacement (copies : List MBQCDimensions) (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : Fin (width r copies) ↪ Fin (d.tag.width A+mbqcVertexCount copies*7) :=
  physicalPlacement copies (rspTagReferenceBank r (d.attemptReferences A) keep) (honestDestination A d hFull)
    (honestReferences_disjoint A d hFull keep)

/-- The compact canonical active coordinates agree with their literal
placement in the original routed data bank and appended workspace. -/
theorem honestPlacement_compact (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let m := mbqcVertexCount copies
    let small := mbqcSplitPlacement (n := width r copies) m (r*r*9) (r*r*9+r*r)
      (Nat.add_le_add_left hM _) (by unfold width work; omega)
    let fit := routedComputationBase_fits A d copies ((Nat.add_le_add_left hM _).trans hFull)
    small.trans (honestPlacement A d copies hFull keep) =
      mbqcSplitPlacement m (routedComputationBase A d) (d.tag.width A) fit le_rfl := by
  intro m small fit
  exact physicalPlacement_active copies hM (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (honestReferences_disjoint A d hFull keep)
    (routedComputationBase A d) fit (fun _ => rfl)

private theorem honestTag_disjoint (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (p : Fin d.attempts × Fin 9) (v : RSPTagVertex r) :
    d.attemptReferences A p ≠ honestDestination A d hFull (rspTagVertexOrder r v) := by
  intro h
  apply honestDestination_unoccupied A d hFull (rspTagVertexOrder r v)
  refine ⟨finProdFinEquiv (p.1,d.reference p.2),?_⟩
  simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  exact h

def honestLiteralTag (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : RoundStep (d.tag.width A) :=
  rspTagRoutedStep (d.attemptReferences A) keep ((rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull))
    (honestTag_disjoint A d hFull)

/-- The canonical first step placed on the concrete honest schedule uses
the exact original nine-wire attempt references, decoded chronological
selection, and routed output locations. -/
theorem honestPlacement_tag (copies : List MBQCDimensions) (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) (mbqcVertexCount copies*7))
    let out := (rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull)
    let literal := rspTagRoutedStep (d.attemptReferences A) keep out (honestTag_disjoint A d hFull)
    remapStep (honestPlacement A d copies hFull keep) (tag r copies) = remapStep lift literal := by
  intro lift out literal
  let E := honestPlacement A d copies hFull keep
  let source := rspTagReferenceBank r (d.attemptReferences A) keep
  let dest := honestDestination A d hFull
  let clear := honestReferences_disjoint A d hFull keep
  have hOut : (output r copies).trans E = out.trans lift := by
    apply Function.Embedding.ext
    intro v
    exact physicalPlacement_destination copies source dest clear (rspTagVertexOrder r v)
  have hWire (v : RSPTagVertex r) (j : Fin 9) :
      ((original r copies).trans E) (rspTagVertexOrder r v,j) = (d.attemptReferences A).trans lift (keep v,j) := by
    calc
      _ = lift (source (rspTagReferenceOrder r (v,j))) :=
        physicalPlacement_reference copies source dest clear (rspTagReferenceOrder r (v,j))
      _ = _ := congrArg lift (rspTagReferenceBank_at r (d.attemptReferences A) keep v j)
  change remapStep E (tag r copies) = remapStep lift (rspTagRoutedStep (d.attemptReferences A) keep out (honestTag_disjoint A d hFull))
  unfold tag
  rw [rspTagRoutedStep_remap]
  exact (rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOut _ _ hWire).trans
    (rspTagRoutedStep_remap lift (d.attemptReferences A) keep out (honestTag_disjoint A d hFull)).symm

private theorem honestDataTag_disjoint (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (p : Fin d.attempts × Fin 9) (v : RSPTagVertex r) :
    d.tag.attemptBank d.attempts d.bankFits d.dataFits p ≠
      wireOffset (d.attempts*d.tag.stride) hFull (rspTagVertexOrder r v) := by
  intro he
  have h := congrArg Fin.val he
  change d.tag.stride*p.1.val+d.tag.base+p.2.val = d.attempts*d.tag.stride+(rspTagVertexOrder r v).val at h
  have hBefore := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt p.1.isLt)
  rw [Nat.mul_succ,Nat.mul_comm d.tag.stride d.attempts] at hBefore
  have hFit := d.bankFits
  have hPort := p.2.isLt
  omega

/-- The literal native program on the actual shared interpreter data
bank, with the concrete schedule's chronological attempt selection. -/
def honestDataTag (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : RoundStep d.tag.pipeline.data :=
  rspTagRoutedStep (d.tag.attemptBank d.attempts d.bankFits d.dataFits) keep
    ((rspTagVertexOrder r).toEmbedding.trans (wireOffset (d.attempts*d.tag.stride) hFull)) (honestDataTag_disjoint d hFull)

/-- The routed word on the interpreter data registers embeds as the
same literal physical step used by the canonical continuation. -/
theorem honestDataTag_embed (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let e := dataWire (d.tag.pipeline.layout A)
    let step := honestDataTag d hFull keep
    (⟨[],Steane.embedCircuit e step.circ,step.outW.map e⟩ : RoundStep (d.tag.width A)) =
      rspTagRoutedStep (d.attemptReferences A) keep ((rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull))
        (honestTag_disjoint A d hFull) := by
  intro e step
  let bank := d.tag.attemptBank d.attempts d.bankFits d.dataFits
  let out := (rspTagVertexOrder r).toEmbedding.trans (wireOffset (d.attempts*d.tag.stride) hFull)
  have hOut : out.trans e = (rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull) := by
    apply Function.Embedding.ext
    intro v
    apply Fin.ext
    change d.tag.pipeline.compilerWidth A+(d.attempts*d.tag.stride+(rspTagVertexOrder r v).val) =
      d.tag.pipeline.compilerWidth A+d.attempts*d.tag.stride+(rspTagVertexOrder r v).val
    omega
  have hWire (v : RSPTagVertex r) (j : Fin 9) : (bank.trans e) (keep v,j) = d.attemptReferences A (keep v,j) :=
    (d.attemptWire_reference A (keep v) j).symm
  exact (rspTagRoutedStep_embed e bank keep out (honestDataTag_disjoint d hFull)).symm.trans
    (rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOut _ _ hWire)

/-- The complete placed canonical retained word agrees with the
literal physical Bell interpreter program and every native MBQC step. -/
theorem honestPlacement_steps (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let m := mbqcVertexCount copies
    let n := d.tag.width A
    let lift := Fin.castLEEmb (Nat.le_add_right n (m*7))
    let data := routedComputationBase A d
    let fit := routedComputationBase_fits A d copies (Nat.le_trans (Nat.add_le_add_left hM _) hFull)
    let placed := placedMBQCSteps (n := n+m*7) data n copies fit le_rfl
    (steps r copies hM).map (remapStep (honestPlacement A d copies hFull keep)) =
      remapStep lift (honestLiteralTag A d hFull keep) :: (placed.1 ++ placed.2) := by
  intro m n lift data fit placed
  let E := honestPlacement A d copies hFull keep
  have hApart : ∀ a b, ((original r copies).trans E) a ≠ ((output r copies).trans E) b := by
    intro a b he
    have hEq := E.injective he
    have hValue := congrArg Fin.val hEq
    have hIdx := (finProdFinEquiv a).isLt
    change (finProdFinEquiv a).val = r*r*9+(rspTagVertexOrder r b).val at hValue
    omega
  have hActive := physicalPlacement_active copies hM (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (honestReferences_disjoint A d hFull keep) data fit (fun _ => rfl)
  have hMapped := canonicalMBQC_steps_remap copies hM E data n fit (Nat.le_refl _) hApart hActive
  have hTail := (List.cons.inj hMapped).2
  change remapStep E (tag r copies) :: ((tail copies hM).1 ++ (tail copies hM).2).map (remapStep E) = _
  rw [hTail]
  exact congrArg (· :: (placed.1 ++ placed.2)) (honestPlacement_tag A d copies hFull keep)

private theorem honestPlacement_sourceSplit (copies : List MBQCDimensions)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let E := honestPlacement A d copies hFull keep
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) (mbqcVertexCount copies*7))
    (Fin.castLEEmb (Nat.le_add_right (r*r*9) (work r copies))).trans E =
      (rspTagReferenceBank r (d.attemptReferences A) keep).trans lift ∧
    ∀ j : Fin (work r copies), E (Fin.natAdd (r*r*9) j) ∉ Set.range ((d.allAttemptWires A).trans lift) := by
  intro E lift
  refine ⟨?_,physicalPlacement_unoccupiedWork copies (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (honestReferences_disjoint A d hFull keep)
    (d.allAttemptWires A) (honestDestination_unoccupied A d hFull)⟩
  apply Function.Embedding.ext
  intro i
  exact physicalPlacement_reference copies (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (honestReferences_disjoint A d hFull keep) i

/-- On the real honest attempt state, the concrete canonical placement
has exactly the selected source effect and the unselected Born factors. -/
theorem honestPlacement_mass (copies : List MBQCDimensions) (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (T : RetainedContinuation r (work r copies)) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (keep : RSPTagVertex r ↪ Fin d.attempts) (states : Fin d.attempts → QState d.attempt.n) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P := remapProver ⟨width r copies,T.steps⟩ (honestPlacement A d copies hFull keep)
    runFrom (party (T.next axes labels) (T.accept axes labels)) P (some [true]) 0 T.steps.length T.startTranscript
      (appendZeroState (d.bankState A states) (mbqcVertexCount copies*7)) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (T.effect log) (d.retainedProduct keep states s)).re := by
  intro axes labels P
  let E := honestPlacement A d copies hFull keep
  obtain ⟨hRef,hWork⟩ := honestPlacement_sourceSplit A d copies hFull keep
  exact d.bankState_retainedContinuationMass_append A T log hKeep keep states E hRef hWork

/-- A terminal output effect after the placed Bell and copy circuit
evaluates on the same retained source fibers as the finite analytic
effect, with one Born factor per unselected attempt. -/
theorem honestPlacement_outputEffect {m : ℕ} (copies : List MBQCDimensions)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (T : RetainedContinuation r (work r copies)) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (keep : RSPTagVertex r ↪ Fin d.attempts) (states : Fin d.attempts → QState d.attempt.n)
    (active : Fin m ↪ Fin (width r copies))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P : Prover := ⟨width r copies,T.steps⟩
    let E := honestPlacement A d copies hFull keep
    let final (tr : Transcript) := if T.accept axes labels tr then liftReferenceEffect active (finish axes labels tr) else 0
    (quad (adaptiveTerminalEffect (remapProver P E) (T.next axes labels)
      (fun tr => liftReferenceEffect E (final tr)) 0 T.steps.length T.startTranscript)
      (appendZeroState (d.bankState A states) (mbqcVertexCount copies*7))).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (T.effectWithFinal active finish log) (d.retainedProduct keep states s)).re := by
  intro axes labels P E final
  let ψ := appendZeroState (d.bankState A states) (mbqcVertexCount copies*7)
  let M := adaptiveTerminalEffect P (T.next axes labels) final 0 T.steps.length T.startTranscript
  obtain ⟨hRef,hWork⟩ := honestPlacement_sourceSplit A d copies hFull keep
  have hPlaced := adaptiveTerminalEffect_placedTail_marginal P E [] (T.next axes labels) final 0
    T.steps.length T.startTranscript ψ
  have hMass := d.bankState_retainedTrace_append A keep states E hRef hWork M
  have hEffect : T.effectWithFinal active finish log =
      (zeroAppendMatrix (r*r*9) (work r copies))ᴴ * M * zeroAppendMatrix (r*r*9) (work r copies) := by
    unfold RetainedContinuation.effectWithFinal
    rw [dif_pos hKeep]
  rw [hEffect]
  exact hPlaced.trans hMass

end Honest

end

end QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC
