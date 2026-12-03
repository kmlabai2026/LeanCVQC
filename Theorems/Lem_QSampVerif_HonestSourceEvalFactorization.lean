import Theorems.Lem_QSampVerif_HonestSourceEvalFiber
import Theorems.Lem_QSampVerif_HNNativeSeedEffects
import Theorems.Lem_QSampVerif_PaddedEvalTest
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding HNTest.NativeMeasurement
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem initEval_bornWeight {r k : ℕ} (E : EvalCircuit) (h : k ≤ E.N) (ψ : JVec k r) :
    bornWeight (initEval E k ψ) = bornWeight ψ := by
  let e := (auxiliaryBasis h).prodMap (Function.Embedding.refl (Qubits r))
  change (∑ p, ‖initEval E k ψ p‖ ^ 2) = _
  have hOnly :
      (∑ p ∈ Finset.univ.map e, ‖initEval E k ψ p‖ ^ 2) =
        ∑ p, ‖initEval E k ψ p‖ ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    have hDirty : ¬ ∀ i : Fin E.N, k ≤ i.val → p.1 i = false := by
      intro hc
      apply hp
      exact Finset.mem_map.mpr ⟨(p.1 ∘ Fin.castLEEmb h, p.2), Finset.mem_univ _,
        Prod.ext (auxiliaryBasis_of_clean h p.1 hc) rfl⟩
    simp [initEval, h, hDirty]
  rw [← hOnly, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  have hPrefix : auxiliaryBasis h p.1 ∘ Fin.castLEEmb h = p.1 := by
    funext i
    exact Steane.replaceBits_inside (Fin.castLEEmb h) (fun _ => false) p.1 i
  change ‖initEval E k ψ (auxiliaryBasis h p.1, p.2)‖ ^ 2 = ‖ψ p‖ ^ 2
  unfold initEval
  rw [dif_pos h, if_pos (auxiliaryBasis_clean h p.1)]
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (congrArg (fun u => ψ (u, p.2)) hPrefix)

private theorem liftRun_bornWeight {n r : ℕ} (C : Layered n) (φ : JVec n r) :
    bornWeight (liftRun C φ) = bornWeight φ := by
  unfold bornWeight
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  exact runLayered_preserves_born_weight C (fun w => φ (w, y))

private theorem unitEmbedding_support {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ↪ Y) (φ : X → ℂ) (ψ : Y → ℂ) (hφ : bornWeight φ = 1) (hψ : bornWeight ψ = 1)
    (h : ∀ i, ψ (e i) = φ i) (y : Y) (hy : y ∉ Set.range e) : ψ y = 0 := by
  let image := Finset.univ.map e
  have hSum : (∑ j ∈ image, ‖ψ j‖ ^ 2) = 1 := by
    change (∑ j ∈ Finset.univ.map e, ‖ψ j‖ ^ 2) = 1
    rw [Finset.sum_map]
    simp only [h]
    exact hφ
  by_contra hNonzero
  have hNotMem : y ∉ image := by
    intro hh
    obtain ⟨i, _, hEq⟩ := Finset.mem_map.mp hh
    exact hy ⟨i, hEq⟩
  have hPos : 0 < ‖ψ y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hNonzero) _
  have hLt := Finset.sum_lt_sum_of_subset (Finset.subset_univ image) (Finset.mem_univ y)
    hNotMem hPos (fun z _ _ => sq_nonneg ‖ψ z‖)
  change (∑ j ∈ image, ‖ψ j‖ ^ 2) < bornWeight ψ at hLt
  rw [hSum, hψ] at hLt
  exact (lt_irrefl _ hLt)

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

theorem RoundBounds.eval_off_reference (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin d.source.k) : d.evalInput A E hFit i ≠ d.reference A j := fun h =>
  d.reference_off_eval A j _ h.symm

theorem RoundBounds.eval_off_report (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (i : Fin E.N) (j : Fin d.pipeline.reports) : d.evalInput A E hFit i ≠ d.reportWires A j := by
  intro h
  let L := d.pipeline.layout A
  have hd : dataWire L (Fin.castLEEmb hFit i) = reportWire L j := (d.evalBank A).injective h
  have he := L.dataAgreement (Fin.castLEEmb hFit i)
  have hval := congrArg Fin.val (L.readout.injective (he.symm.trans hd))
  change i.val = d.pipeline.data + j.val at hval
  have hi := i.isLt
  omega

/-- Pad a single ordered Eval report by zeros in the unused slots. -/
def evalReport (E : EvalCircuit) (reports : ℕ) (q : Qubits E.N) : Qubits reports :=
  fun j => ((E.outW[j.val]?).map q).getD false

theorem evalReport_eq (E : EvalCircuit) (reports : ℕ) (h : E.outW.length ≤ reports)
    (q : Qubits E.N) : evalReport E reports q = paddedOutcome h (fun i => q (E.outW.get i)) := by
  funext j
  change ((E.outW[j.val]?).map q).getD false =
    if hj : j.val < E.outW.length then q (E.outW.get ⟨j.val, hj⟩) else false
  by_cases hj : j.val < E.outW.length
  · simp [hj]
  · rw [List.getElem?_eq_none (by omega : E.outW.length ≤ j.val), dif_neg hj]
    rfl

private def packBasis (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) : Qubits (d.width A) :=
  Steane.replaceBits (d.evalInput A E hFit)
    (Steane.replaceBits (d.reference A)
      (Steane.replaceBits (d.reportWires A) base (evalReport E d.pipeline.reports p.1)) p.2) p.1

@[simp] private theorem packBasis_eval (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    packBasis A d E hFit base p ∘ d.evalInput A E hFit = p.1 := by
  funext i
  exact Steane.replaceBits_inside _ _ _ i

@[simp] private theorem packBasis_ref (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    packBasis A d E hFit base p ∘ d.reference A = p.2 := by
  funext j
  change packBasis A d E hFit base p (d.reference A j) = p.2 j
  rw [packBasis, Steane.replaceBits_outside _ _ _ _
    (fun ⟨i, hi⟩ => d.eval_off_reference A E hFit i j hi), Steane.replaceBits_inside]

@[simp] private theorem packBasis_report (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    packBasis A d E hFit base p ∘ d.reportWires A = evalReport E d.pipeline.reports p.1 := by
  funext j
  change packBasis A d E hFit base p (d.reportWires A j) = _
  rw [packBasis, Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => d.eval_off_report A E hFit i j hi),
    Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => d.report_off_reference A j i hi.symm),
    Steane.replaceBits_inside]

private theorem packBasis_spectators (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (p : Qubits E.N × Qubits d.source.k) :
    d.sameSpectators A E hFit base (packBasis A d E hFit base p) := by
  intro j hd hf hr
  rw [packBasis, Steane.replaceBits_outside _ _ _ _ hd, Steane.replaceBits_outside _ _ _ _ hf,
    Steane.replaceBits_outside _ _ _ _ hr]

private def evalBasis (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) : Qubits E.N × Qubits d.source.k ↪ Qubits (d.width A) where
  toFun := packBasis A d E hFit base
  inj' p q h := Prod.ext
    (by simpa only [packBasis_eval] using congrArg (fun y => y ∘ d.evalInput A E hFit) h)
    (by simpa only [packBasis_ref] using congrArg (fun y => y ∘ d.reference A) h)

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The complete first response is the original Eval vector, with its report
copied to the padded bank and one fixed classical spectator assignment. -/
theorem firstStep_eval_factor (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := d.evalInput A E hFit
    ∃ base : Qubits (d.width A), ∀ x,
      runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
        if d.sameSpectators A E hFit base x ∧ x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e) then
          liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k)) (x ∘ e, x ∘ d.reference A)
        else 0 := by
  let A := M.toTM2ComputableAux
  let P := d.firstStep A
  let e := d.evalInput A E hFit
  let ψ := runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A)))
  let φ := liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k))
  have hψ : bornWeight ψ = 1 := by
    unfold ψ
    rw [show bornWeight (runLayered P.circ _) = bornWeight (loadX P.inW (padEnc packet) (zeroState (d.width A)))
          from runLayered_preserves_born_weight .., bornWeight_loadX, bornWeight_zeroState]
  have hφ : bornWeight φ = 1 := by
    rw [show bornWeight φ = bornWeight (initEval E d.source.k (sourceEPR d.source.k)) from liftRun_bornWeight ..,
      initEval_bornWeight E hAux]
    exact sourceEPR_normalized d.source.k
  obtain ⟨ready, hStatic, hAmp⟩ := firstStep_joint_eval_static M d packet hPacket hTime hCap E hFit hAux hG hRaw
  obtain ⟨base, hBase⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra! hh
    have hz : ψ = 0 := funext hh
    simp [hz, bornWeight] at hψ
  have hReady : ready base := by
    by_contra h
    exact hBase ((hAmp base).trans (if_neg (fun hh => h hh.1)))
  let embed := evalBasis A d E hFit base
  have hEmbed (p : Qubits E.N × Qubits d.source.k) : ψ (embed p) = φ p := by
    let x := packBasis A d E hFit base p
    have hr : ready x := (hStatic base x (packBasis_spectators A d E hFit base p)).mp hReady
    have hData : x ∘ e = p.1 := packBasis_eval A d E hFit base p
    have hRef : x ∘ d.reference A = p.2 := packBasis_ref A d E hFit base p
    have hw : x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e) := by
      rw [hData]
      exact packBasis_report A d E hFit base p
    change ψ x = φ p
    have hEq : ψ x = (if ready x ∧ x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e) then
      φ (x ∘ e, x ∘ d.reference A) else 0) := hAmp x
    rw [hEq, if_pos ⟨hr, hw⟩, hData, hRef]
  refine ⟨base, fun x => ?_⟩
  change ψ x = if d.sameSpectators A E hFit base x ∧ x ∘ d.reportWires A = _ then _ else 0
  by_cases h : d.sameSpectators A E hFit base x ∧ x ∘ d.reportWires A = evalReport E d.pipeline.reports (x ∘ e)
  · rw [if_pos h]
    exact (hAmp x).trans (if_pos ⟨(hStatic base x h.1).mp hReady, h.2⟩)
  · rw [if_neg h]
    apply unitEmbedding_support embed φ ψ hφ hψ hEmbed x
    rintro ⟨p, rfl⟩
    apply h
    change d.sameSpectators A E hFit base (packBasis A d E hFit base p) ∧
      packBasis A d E hFit base p ∘ d.reportWires A =
        evalReport E d.pipeline.reports (packBasis A d E hFit base p ∘ e)
    exact ⟨packBasis_spectators A d E hFit base p,
      by rw [show packBasis A d E hFit base p ∘ e = p.1 from packBasis_eval A d E hFit base p, packBasis_report]⟩

end

end QSampVerif.HonestSourceEval
