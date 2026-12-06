import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodePhysicalExpansion

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)

noncomputable section

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Old (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (rank R j node) member
private abbrev New (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (rank R j node+1) member
private abbrev Outside (lam : ℕ) (C : TargetCircuit) := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
private abbrev Pads (S : Set (R.OriginalCCZForestSlot lam C)) := S → Pad (Positions v)

private def codeMean {X Y : Type*} [Fintype X] [AddCommMonoid Y] [Module ℂ Y] (f : X → Y) :=
  (Fintype.card X : ℂ)⁻¹ • ∑ x, f x

private theorem codeMean_equiv {X Z Y : Type*} [Fintype X] [Fintype Z] [AddCommMonoid Y] [Module ℂ Y]
    (e : X ≃ Z) (f : Z → Y) : codeMean (fun x => f (e x)) = codeMean f := by
  unfold codeMean
  rw [Fintype.card_congr e,Equiv.sum_comp e f]

private theorem codeMean_prod {X Z Y : Type*} [Fintype X] [Fintype Z] [AddCommMonoid Y] [Module ℂ Y]
    (f : X × Z → Y) : codeMean f = codeMean (fun x : X => codeMean (fun z : Z => f (x,z))) := by
  unfold codeMean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,mul_comm,mul_smul,Finset.smul_sum]

private theorem codeMean_comm {X Z Y : Type*} [Fintype X] [Fintype Z] [AddCommMonoid Y] [Module ℂ Y] (f : X → Z → Y) :
    codeMean (fun x => codeMean (f x)) = codeMean (fun z => codeMean (fun x => f x z)) := by
  simp only [codeMean,← Finset.smul_sum,← mul_smul]
  rw [mul_comm,Finset.sum_comm]

private theorem codeMean_sum {X Z Y : Type*} [Fintype X] [Fintype Z] [AddCommMonoid Y] [Module ℂ Y] (pick : Z → Prop)
    (f : X → Z → Y) :
    codeMean (fun x => ∑ z, if pick z then f x z else 0) = ∑ z, if pick z then codeMean (fun x => f x z) else 0 := by
  unfold codeMean
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : pick z <;> simp only [hz,if_true,if_false,Finset.sum_const_zero,smul_zero]

set_option linter.style.haveILetI false in
/-- The exact selected node readout, averaged over the original
occupied physical pad tape. Its retained key is the actual next
boundary pad coordinate, and each outside pad record keeps its own
original future auxiliary layout. -/
theorem selectedNode_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {before after : List PreparationTreeKind}
    (L : Pads R (Outside R member j node lam C) → CCZGlobalPreparationLayout v depth ambient before after)
    [∀ a, Fintype ((L a).OriginalNodeLoadedReference node (member j))]
    [∀ a, DecidableEq ((L a).OriginalNodeLoadedReference node (member j))]
    [∀ a, Fintype ((L a).OriginalNodeSyndromeSpectators node (member j))]
    [∀ a, DecidableEq ((L a).OriginalNodeSyndromeSpectators node (member j))]
    (hDigits : ∀ a, ∀ w ∈ (L a).keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (B : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (pick : Labels → Prop)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (column : Pads R (Outside R member j node lam C) → MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ : QState ambient) (external : Pads R (Outside R member j node lam C) → QState ambient)
    (hρ : ∀ a, (L a).TreeResidueSupported (member j) done ρ)
    (hExt : ∀ a, (L a).TreeExternal (member j) (external a))
    (cipher : Pads R (Old R member j node lam C) → QState P.n)
    (read : Pads R (New R member j node lam C) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node B p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node B p raw).publicFields = F)
    (hPick : ∀ p b, (onNode R member j node B p raw).selected b ↔ pick b) :
    let U := Old R member j node lam C
    let T := New R member j node lam C
    let J := Outside R member j node lam C
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let N := originalNodeKeyTapeEquiv (v := v) node (member j) tracks
    let W (p : Pads R U) := onNode R member j node B p raw
    letI : Fintype (Pads R U) := Fintype.ofFinite _
    letI : Fintype (Pads R T) := Fintype.ofFinite _
    (∀ u p (a : Pads R J) b, pick b →
      let q := N.symm (p,u)
      let pₐ := E.symm ((p,u),a)
      let out := (L a).originalArbitraryFrontierOutside (member j) gates reports (hDigits a) hSlots (column a)
        done future node ρ (external a)
      let η (z : Fin 14 → RegisterBasis v 3) (r : (L a).OriginalNodePassiveSpectators node (member j)) :=
        ψ z * ((L a).originalNodePreparedInactiveColumn node (member j) π (N.symm (opened,u)).1 order r *
          out (((L a).fullNodeBankBasis node (member j)).symm (0,r.2)))
      cipher pₐ = G *ᵥ (L a).originalNodeArbitraryCipherColumn node (member j) split tracks π q.1 q.2 b.1 η) →
    (Fintype.card (Pads R U) : ℂ)⁻¹ • ∑ p : Pads R U,
      (W p).readout (cipher p) (fun l => read (D.symm (l,(E p).2))) =
      ∑ b : Labels, if pick b then
        (Fintype.card (Pads R T) : ℂ)⁻¹ • ∑ p : Pads R T,
          read p ((L ((D p).2)).originalNodePhysicalFrontierExpansion node (member j) gates reports (hDigits (D p).2) hSlots split tracks π
            (V.msgBound x) F b G (D p).1 ψ (column (D p).2) done future ρ (external (D p).2))
      else 0 := by
  intro U T J E D N W hInput
  letI : Fintype (Pads R U) := Fintype.ofFinite _
  letI : Fintype (Pads R T) := Fintype.ofFinite _
  let readCut (k : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) (a : Pads R J) :=
    (W (E.symm (k,a))).readout (cipher (E.symm (k,a))) (fun l => read (D.symm (l,a)))
  have hW (u : OriginalNodeUnopenedKeys v) (p : OriginalNodeOpenedKeys v) (a : Pads R J) :
      (W (E.symm ((p,u),a))).oldKeys = p := by
    have h := onNode_opened R member j node B (E.symm ((p,u),a)) raw
    change (W (E.symm ((p,u),a))).oldKeys = (E (E.symm ((p,u),a))).1.1 at h
    rwa [E.apply_symm_apply] at h
  letI : Fintype (Pads R J) := Fintype.ofFinite _
  letI : Fintype (OriginalNodeOpenedKeys v) := inferInstance
  letI : Fintype (OriginalNodeUnopenedKeys v) := inferInstance
  let readNext (b : Labels) (l : RegisterKeys v 3) (a : Pads R J) :=
    read (D.symm (l,a)) ((L a).originalNodePhysicalFrontierExpansion node (member j) gates reports
      (hDigits a) hSlots split tracks π (V.msgBound x) F b G l ψ (column a) done future ρ (external a))
  have hPoint (a : Pads R J) :=
    (L a).originalCCZNodeRealizations_frontier node (member j) P V x start gates reports (hDigits a) hSlots split tracks
      (fun u p => W (E.symm ((p,u),a))) π F pick opened order G ψ (column a) hOrder ρ (external a) (hρ a) (hExt a)
      (fun u p => cipher (E.symm ((p,u),a))) (fun l => read (D.symm (l,a)))
      hUse hSyn hBell (fun u p => hCode (E.symm ((p,u),a))) (fun u p => hW u p a)
      (fun u p => hFields (E.symm ((p,u),a))) (fun u p b => hPick (E.symm ((p,u),a)) b)
      (fun u p b hb => hInput u p a b hb)
  have hOld : codeMean (fun p : Pads R U => (W p).readout (cipher p) (fun l => read (D.symm (l,(E p).2)))) =
      codeMean (fun a : Pads R J => codeMean (fun u : OriginalNodeUnopenedKeys v =>
        codeMean (fun p : OriginalNodeOpenedKeys v => readCut (p,u) a))) := by
    have he := codeMean_equiv E (fun q => readCut q.1 q.2)
    simp only [readCut,E.symm_apply_apply] at he
    rw [he,codeMean_prod]
    rw [codeMean_comm]
    apply congrArg (fun f : Pads R J → Y => codeMean f)
    funext a
    rw [codeMean_prod,codeMean_comm]
  have hNew (b : Labels) : codeMean (fun p : Pads R T =>
      read p ((L ((D p).2)).originalNodePhysicalFrontierExpansion node (member j) gates reports (hDigits (D p).2) hSlots split tracks π
        (V.msgBound x) F b G (D p).1 ψ (column (D p).2) done future ρ (external (D p).2))) =
      codeMean (fun a : Pads R J => codeMean (fun l : RegisterKeys v 3 => readNext b l a)) := by
    have he := codeMean_equiv D (fun q => readNext b q.1 q.2)
    simp only [readNext,D.symm_apply_apply] at he
    rw [he,codeMean_prod,codeMean_comm]
  change codeMean (fun p : Pads R U => (W p).readout (cipher p) (fun l => read (D.symm (l,(E p).2)))) =
    ∑ b : Labels, if pick b then codeMean _ else 0
  rw [hOld]
  simp_rw [hNew]
  have hLocal (a : Pads R J) : codeMean (fun u : OriginalNodeUnopenedKeys v =>
      codeMean (fun p : OriginalNodeOpenedKeys v => readCut (p,u) a)) =
      ∑ b : Labels, if pick b then codeMean (fun l : RegisterKeys v 3 => readNext b l a) else 0 := hPoint a
  simp_rw [hLocal]
  exact codeMean_sum pick _

set_option linter.style.haveILetI false in
/-- The original selected node has one common ciphertext chart across
all occupied pad fibers and their original private outside states. -/
theorem selectedNode_average_ofOutside {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {before after : List PreparationTreeKind}
    (L : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (L.OriginalNodeLoadedReference node (member j))]
    [DecidableEq (L.OriginalNodeLoadedReference node (member j))]
    [Fintype (L.OriginalNodeSyndromeSpectators node (member j))]
    [DecidableEq (L.OriginalNodeSyndromeSpectators node (member j))]
    (B : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (pick : Labels → Prop)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (out : Pads R (Outside R member j node lam C) → QState ambient)
    (hOut : ∀ a, SupportedAwayFrom (Set.range (L.fullBankPlace node (member j))) (out a))
    (cipher : Pads R (Old R member j node lam C) → QState P.n)
    (read : Pads R (New R member j node lam C) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node B p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node B p raw).publicFields = F)
    (hPick : ∀ p b, (onNode R member j node B p raw).selected b ↔ pick b) :
    let U := Old R member j node lam C
    let T := New R member j node lam C
    let J := Outside R member j node lam C
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let N := originalNodeKeyTapeEquiv (v := v) node (member j) tracks
    let W (p : Pads R U) := onNode R member j node B p raw
    letI : Fintype (Pads R U) := Fintype.ofFinite _
    letI : Fintype (Pads R T) := Fintype.ofFinite _
    (∀ u p (a : Pads R J) b, pick b →
      let q := N.symm (p,u)
      let pₐ := E.symm ((p,u),a)
      let η (z : Fin 14 → RegisterBasis v 3) (r : L.OriginalNodePassiveSpectators node (member j)) :=
        ψ z * (L.originalNodePreparedInactiveColumn node (member j) π (N.symm (opened,u)).1 order r *
          out a ((L.fullNodeBankBasis node (member j)).symm (0,r.2)))
      cipher pₐ = G *ᵥ L.originalNodeArbitraryCipherColumn node (member j) split tracks π q.1 q.2 b.1 η) →
    (Fintype.card (Pads R U) : ℂ)⁻¹ • ∑ p : Pads R U,
      (W p).readout (cipher p) (fun l => read (D.symm (l,(E p).2))) =
      ∑ b : Labels, if pick b then
        (Fintype.card (Pads R T) : ℂ)⁻¹ • ∑ p : Pads R T,
          read p (L.originalNodePhysicalOutsideExpansion node (member j) split tracks π
            (V.msgBound x) F b G (D p).1 ψ (out (D p).2))
      else 0 := by
  intro U T J E D N W hInput
  letI : Fintype (Pads R U) := Fintype.ofFinite _
  letI : Fintype (Pads R T) := Fintype.ofFinite _
  let readCut (k : OriginalNodeOpenedKeys v × OriginalNodeUnopenedKeys v) (a : Pads R J) :=
    (W (E.symm (k,a))).readout (cipher (E.symm (k,a))) (fun l => read (D.symm (l,a)))
  have hW (u : OriginalNodeUnopenedKeys v) (p : OriginalNodeOpenedKeys v) (a : Pads R J) :
      (W (E.symm ((p,u),a))).oldKeys = p := by
    have h := onNode_opened R member j node B (E.symm ((p,u),a)) raw
    change (W (E.symm ((p,u),a))).oldKeys = (E (E.symm ((p,u),a))).1.1 at h
    rwa [E.apply_symm_apply] at h
  letI : Fintype (Pads R J) := Fintype.ofFinite _
  letI : Fintype (OriginalNodeOpenedKeys v) := inferInstance
  letI : Fintype (OriginalNodeUnopenedKeys v) := inferInstance
  let readNext (b : Labels) (l : RegisterKeys v 3) (a : Pads R J) :=
    read (D.symm (l,a)) (L.originalNodePhysicalOutsideExpansion node (member j) split tracks π (V.msgBound x) F b G l ψ (out a))
  have hPoint (a : Pads R J) :=
    L.originalCCZNodeRealizations_outside node (member j) P V x start gates reports split tracks
      (fun u p => W (E.symm ((p,u),a))) π F pick opened order G ψ (out a) (hOut a)
      (fun u p => cipher (E.symm ((p,u),a))) (fun l => read (D.symm (l,a)))
      hUse hSyn hBell (fun u p => hCode (E.symm ((p,u),a))) (fun u p => hW u p a)
      (fun u p => hFields (E.symm ((p,u),a))) (fun u p b => hPick (E.symm ((p,u),a)) b)
      (fun u p b hb => hInput u p a b hb)
  have hOld : codeMean (fun p : Pads R U => (W p).readout (cipher p) (fun l => read (D.symm (l,(E p).2)))) =
      codeMean (fun a : Pads R J => codeMean (fun u : OriginalNodeUnopenedKeys v =>
        codeMean (fun p : OriginalNodeOpenedKeys v => readCut (p,u) a))) := by
    have he := codeMean_equiv E (fun q => readCut q.1 q.2)
    simp only [readCut,E.symm_apply_apply] at he
    rw [he,codeMean_prod]
    rw [codeMean_comm]
    apply congrArg (fun f : Pads R J → Y => codeMean f)
    funext a
    rw [codeMean_prod,codeMean_comm]
  have hNew (b : Labels) : codeMean (fun p : Pads R T =>
      read p (L.originalNodePhysicalOutsideExpansion node (member j) split tracks π
        (V.msgBound x) F b G (D p).1 ψ (out (D p).2))) =
      codeMean (fun a : Pads R J => codeMean (fun l : RegisterKeys v 3 => readNext b l a)) := by
    have he := codeMean_equiv D (fun q => readNext b q.1 q.2)
    simp only [readNext,D.symm_apply_apply] at he
    rw [he,codeMean_prod,codeMean_comm]
  change codeMean (fun p : Pads R U => (W p).readout (cipher p) (fun l => read (D.symm (l,(E p).2)))) =
    ∑ b : Labels, if pick b then codeMean _ else 0
  rw [hOld]
  simp_rw [hNew]
  have hLocal (a : Pads R J) : codeMean (fun u : OriginalNodeUnopenedKeys v =>
      codeMean (fun p : OriginalNodeOpenedKeys v => readCut (p,u) a)) =
      ∑ b : Labels, if pick b then codeMean (fun l : RegisterKeys v 3 => readNext b l a) else 0 := hPoint a
  simp_rw [hLocal]
  exact codeMean_sum pick _

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
