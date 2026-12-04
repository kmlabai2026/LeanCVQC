import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauliChronology
import Theorems.Lem_QSampVerif_CCZNativeFutureStep
import Theorems.Lem_QSampVerif_CCZNativeBareBranchMatrix
import Theorems.Lem_QSampVerif_NativePacketPauliRefinement
import Theorems.Lem_QSampVerif_ProtocolTargetCCZBornPath

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Matrix Classical

private abbrev W (v k : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v k)

/-- The clear target bank with all of the originally preloaded
resources still present at this chronological CCZ boundary. -/
noncomputable def targetCCZLoadedFromBare {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (k : ℕ) (ψ : NativeUseBareTime v k R → ℂ) :
    TargetCCZPauliRegister v split tracks R k → ℂ :=
  nativeUseFutureTensor v split tracks b (nativeUseBareStage k) ψ

private theorem targetCCZFutureTensor_cast {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) {s t : Fin 11} (e : s = t)
    (ψ : NativeUseBareRegister v s R → ℂ) :
    nativeUseFutureTensor v split tracks b s ψ ∘ (Equiv.cast (congrArg (fun j => NativeUseRegister v split tracks j R) e)).symm =
      nativeUseFutureTensor v split tracks b t (ψ ∘ (Equiv.cast (congrArg (fun j => NativeUseBareRegister v j R) e)).symm) := by
  cases e
  rfl

private theorem targetCCZLabel_cast {v a d : ℕ} (e : a = d) (q : ∀ k, W v k × W v k) :
    (Equiv.cast (congrArg (fun k => W v k × W v k) e)) (q a) = q d := by
  cases e
  rfl

private theorem targetCCZLoadedFromBare_step {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) (w : W v s)
    (ψ : NativeUseBareTime v s R → ℂ) :
    (fun x => (targetCCZPauliClearAt v split tracks π b s *ᵥ targetCCZLoadedFromBare v split tracks b s ψ) (w,x)) =
      targetCCZLoadedFromBare v split tracks b (s.val+1)
        (nativeUseBareCorrectionAt v split tracks b s *ᵥ
          (measuredWordSlice w *ᵥ (nativeUseBarePrepareAt v split tracks π b s *ᵥ ψ))) := by
  let E (t : Fin 11) := NativeUseRegister v split tracks t R
  let B (t : Fin 11) := NativeUseBareRegister v t R
  let before : nativeUseBareStage s = s.castSucc := Fin.ext (min_eq_left s.isLt.le)
  let after : nativeUseBareStage (s.val+1) = s.succ := Fin.ext (min_eq_left s.isLt)
  let I := Equiv.cast (congrArg E before)
  let J := Equiv.cast (congrArg E after)
  let IB := Equiv.cast (congrArg B before)
  let JB := Equiv.cast (congrArg B after)
  let ψ' := ψ ∘ IB.symm
  let f := nativeUseFutureTensor v split tracks b s.castSucc ψ'
  let P := nativeUsePlacedDecodedPrepare (Ref := R) v split tracks π s b
  let U := nativeUseBarePrepare (Ref := R) v split tracks π b s
  let F := (nativeUseBareFrame (Ref := R) v split tracks b s)ᴴ
  let cut := measuredWordSlice w *ᵥ (U *ᵥ ψ')
  have hBefore : targetCCZLoadedFromBare v split tracks b s ψ ∘ I.symm = f :=
    targetCCZFutureTensor_cast v split tracks b before ψ
  have hRead : targetCCZPauliClearAt (R := R) v split tracks π b s = P.submatrix ((Equiv.refl _).prodCongr J) I := by
    unfold targetCCZPauliClearAt
    rw [dif_pos s.isLt]
    rfl
  have hReduced : (nativeUseBareCorrectionAt v split tracks b s *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseBarePrepareAt v split tracks π b s *ᵥ ψ))) ∘ JB.symm = F *ᵥ cut := by
    have hP : nativeUseBarePrepareAt (Ref := R) v split tracks π b s = U.submatrix ((Equiv.refl (W v s)).prodCongr JB) IB := rfl
    have hF : nativeUseBareCorrectionAt (Ref := R) v split tracks b s = F.submatrix JB JB := rfl
    rw [hP,hF,Matrix.submatrix_mulVec_equiv]
    have hr : (measuredWordSlice (A := NativeUseBareTime v (s.val+1) R) w *ᵥ
        (U.submatrix ((Equiv.refl (W v s)).prodCongr JB) IB *ᵥ ψ)) ∘ JB.symm = cut := by
      funext t
      change (measuredWordSlice (A := NativeUseBareTime v (s.val+1) R) w *ᵥ
        (U.submatrix ((Equiv.refl (W v s)).prodCongr JB) IB *ᵥ ψ)) (JB.symm t) =
          (measuredWordSlice (A := NativeUseBareRegister v s.succ R) w *ᵥ (U *ᵥ ψ')) t
      rw [nativeMeasuredWordSlice_mulVec,nativeMeasuredWordSlice_mulVec,Matrix.submatrix_mulVec_equiv]
      simp only [Function.comp_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_symm_apply,ψ']
      rfl
    rw [hr,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  apply (Equiv.arrowCongr J (Equiv.refl ℂ)).injective
  change (fun x => (targetCCZPauliClearAt (R := R) v split tracks π b s *ᵥ
    targetCCZLoadedFromBare v split tracks b s ψ) (w,J.symm x)) = _
  rw [hRead]
  have hShift : (fun x => ((P.submatrix ((Equiv.refl _).prodCongr J) I) *ᵥ
      targetCCZLoadedFromBare v split tracks b s ψ) (w,J.symm x)) = (fun x => (P *ᵥ f) (w,x)) := by
    funext x
    rw [Matrix.submatrix_mulVec_equiv,hBefore]
    simp only [Function.comp_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_symm_apply]
  rw [hShift]
  change (fun x => (P *ᵥ f) (w,x)) =
    targetCCZLoadedFromBare v split tracks b (s.val+1) _ ∘ J.symm
  rw [targetCCZLoadedFromBare,targetCCZFutureTensor_cast v split tracks b after,hReduced]
  funext x
  have h := congrFun (nativeUsePlacedDecodedStep_futureTensor v split tracks π b s ψ' w) x
  simpa only [nativeMeasuredWordSlice_mulVec,P,f,F,cut,U] using h

/-- The actual loaded CCZ clear suffix equals the original on-demand
instrument, with unopened resource amplitudes kept until their cut. -/
theorem targetCCZStrictLoadedSuffix_eq_bare {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : ∀ k, W v k × W v k) (k h : ℕ) (hK : k+h ≤ 10)
    (y : NativeUseBareBranchWords v π b k h) (ψ : NativeUseBareTime v k R → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := TargetCCZPauliRegister v split tracks R
    let mask := fun k => (q k).1
    let tape := futureUseMasksEquiv m k h (fun j => q (k+j.val))
    loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (fun _ => 0) (nativeUseBareAccept v π b)
      k h tape y (targetCCZLoadedFromBare v split tracks b k ψ) =
        targetCCZLoadedFromBare v split tracks b (physicalReadPathEnd k h)
          (nativeUseBareBranchMatrix v split tracks π b mask k h hK y *ᵥ ψ) := by
  intro m V mask tape
  induction h generalizing k with
  | zero =>
    change targetCCZLoadedFromBare v split tracks b k ψ = targetCCZLoadedFromBare v split tracks b k (1 *ᵥ ψ)
    rw [Matrix.one_mulVec]
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k)+(q k).1
    let ψ' := nativeUseBareCorrectionAt v split tracks b s *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseBarePrepareAt v split tracks π b s *ᵥ ψ))
    have hTail : tape.2 = futureUseMasksEquiv m (k+1) h (fun j => q (k+1+j.val)) := by
      dsimp only [tape,futureUseMasksEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
        Fin.consEquiv_symm_apply,Fin.tail,Equiv.piCongrRight_apply,Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext j
      let e : k+j.succ.val = k+1+j.val := by simp only [Fin.val_succ]; omega
      change (Equiv.cast (congrArg (fun k => W v k × W v k) e)) (q (k+j.succ.val)) = q (k+1+j.val)
      exact targetCCZLabel_cast e q
    rw [loadedSuffixPlain,nativeUseBareBranchMatrix]
    dsimp only
    rw [hTail,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have hStep : (fun x => (targetCCZPauliClearAt v split tracks π b k *ᵥ targetCCZLoadedFromBare v split tracks b k ψ) (w,x)) =
          targetCCZLoadedFromBare v split tracks b (k+1) ψ' := by
      exact targetCCZLoadedFromBare_step v split tracks π b s w ψ
    rw [show tape.1.1 = (q k).1 from rfl]
    refine (congrArg (loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (fun _ => 0)
      (nativeUseBareAccept v π b) (k+1) h _ y.2) ?_).trans (ih (k+1) (by omega) y.2 ψ')
    rw [← hStep]
    funext x
    exact nativeMeasuredWordSlice_mulVec _ _ x

private theorem targetCCZLoadedFromBare_end_mass {R : Type*} [Fintype R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (ψ : NativeUseBareTime v 10 R → ℂ) :
    nativePlainMass (targetCCZLoadedFromBare v split tracks b 10 ψ) = nativePlainMass ψ := by
  have he := nativeUseFutureTensor_canonical v split tracks b (10 : Fin 11) ψ
  dsimp only at he
  change nativePlainMass (nativeUseFutureTensor v split tracks b (10 : Fin 11) ψ) = _
  rw [he]
  let e := nativeUseFutureEquiv v split tracks (10 : Fin 11) R
  unfold nativePlainMass
  change (∑ a, ‖(1 : ℂ) * ψ (e a).2‖^2) = _
  rw [Equiv.sum_comp e (fun p => ‖(1 : ℂ) * ψ p.2‖^2),Fintype.sum_prod_type]
  change (∑ _ : Unit, ∑ x : NativeUseBareTime v 10 R, ‖1 * ψ x‖^2) = _
  simp only [one_mul,Fintype.sum_unique]

/-- All strict original target CCZ refinements and compatible shifted
physical rows share the single incoming clear mass, even for states
entangled with the rest of the original computation. -/
theorem targetCCZStrictLoadedSuffix_total_mass_le {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (q : ∀ k, W v k × W v k) (ψ : NativeUseBareTime v 0 R → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := TargetCCZPauliRegister v split tracks R
    let tape := futureUseMasksEquiv m 0 10 (fun j => q (0+j.val))
    (∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
      nativePlainMass (loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (fun _ => 0) (nativeUseBareAccept v π b)
        0 10 tape y (targetCCZLoadedFromBare v split tracks b 0 ψ))) ≤ nativePlainMass ψ := by
  dsimp only
  let mask (k : ℕ) := (q k).1
  calc
    _ = ∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
        nativePlainMass (nativeUseBareBranchMatrix v split tracks π b mask 0 10 (by decide) y *ᵥ ψ) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      let state := nativeUseBareBranchMatrix v split tracks π b mask 0 10 (by decide) y *ᵥ ψ
      have hAt := targetCCZStrictLoadedSuffix_eq_bare v split tracks π b q 0 10 (by decide) y ψ
      exact (congrArg (nativePlainMass (A := TargetCCZPauliRegister v split tracks R 10)) hAt).trans
        (targetCCZLoadedFromBare_end_mass v split tracks b state)
    _ ≤ _ := nativeUseBareBranchMatrix_total_mass_le v split tracks π mask ψ

private theorem targetCCZBareAccept_iff (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (k : ℕ) (word : W v k) :
    word ∈ nativeUseBareAccept v π b k 0 ↔ word ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k) := by
  rw [nativeUseGroupAcceptSet_mem_iff_decode]
  simp only [nativeUseBareAccept,Finset.mem_filter,Finset.mem_univ,true_and]

private noncomputable def targetCCZBareRefinementEquiv (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (raw : ∀ k, W v k) :
    (k h : ℕ) → NativeUseBareBranchWords v π b k h ≃
      FutureUseOutcomes (nativeUseLayerGroupWidth v) raw (fun k _ => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k)) k h
  | _,0 => Equiv.refl _
  | k,h+1 => (Equiv.subtypeEquiv (Equiv.refl _) (targetCCZBareAccept_iff v π b k)).prodCongr
      (targetCCZBareRefinementEquiv v π b raw (k+1) h)

private theorem targetCCZBareRefinementEquiv_plain {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (raw : ∀ k, W v k)
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : NativeUseBareBranchWords v π b k h) (ψ : TargetCCZPauliRegister v split tracks R k → ℂ) :
    let V := TargetCCZPauliRegister v split tracks R
    let U := targetCCZPauliClearAt v split tracks π b
    loadedSuffixPlain (nativeUseLayerGroupWidth v) V U (fun _ => 0) (nativeUseBareAccept v π b) k h q y ψ =
      loadedSuffixPlain (nativeUseLayerGroupWidth v) V U raw (fun k _ => nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k))
        k h q (targetCCZBareRefinementEquiv v π b raw k h y) ψ := by
  intro V U
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    rw [loadedSuffixPlain,loadedSuffixPlain]
    exact ih (k+1) q.2 y.2 _

/-- The single strict plaintext budget for a CCZ instruction uses the
same compatible outcomes as its actual arbitrary native read path. The
full selector, prover messages and raw replies remain in the separate
outer Pauli operator of that path. -/
theorem targetCCZNativeReadPath_strictMass_le {R : Type*} [Fintype R] [DecidableEq R] {ambient : ℕ}
    (v cap : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (fields : NativePacketPathFields ambient)
    (q : ∀ k, W v k × W v k) (ψ : NativeUseBareTime v 0 R → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := TargetCCZPauliRegister v split tracks R
    let tape := futureUseMasksEquiv m 0 10 (fun j => q (0+j.val))
    let path (b : UseDecodedRecord) := targetCCZNativeReadPath cap π b fields
    let raw (b : UseDecodedRecord) (k : ℕ) := (path b).select k ((path b).raw k)
    let accept (b : UseDecodedRecord) (k : ℕ) (_ : W v k) := (path b).accept k
    (∑ b : UseDecodedRecord, ∑ y : FutureUseOutcomes m (raw b) (accept b) 0 10,
      nativePlainMass (loadedSuffixPlain m V (targetCCZPauliClearAt v split tracks π b) (raw b) (accept b)
        0 10 tape y (targetCCZLoadedFromBare v split tracks b 0 ψ))) ≤ nativePlainMass ψ := by
  intro m V tape path raw accept
  refine (le_of_eq ?_).trans (targetCCZStrictLoadedSuffix_total_mass_le v split tracks π q ψ)
  apply Finset.sum_congr rfl
  intro b _
  symm
  let e := targetCCZBareRefinementEquiv v π b (raw b) 0 10
  apply Fintype.sum_equiv e
  intro y
  exact congrArg (nativePlainMass (A := V 10)) (targetCCZBareRefinementEquiv_plain v split tracks π b (raw b)
    0 10 tape y (targetCCZLoadedFromBare v split tracks b 0 ψ))

end QSampVerif
