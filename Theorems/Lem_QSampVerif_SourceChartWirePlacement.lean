import Theorems.Lem_QSampVerif_HNNativeTwirlChart
import Theorems.Lem_QSampVerif_HNNativeFailurePlacement

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket

private def nativeAuxSplit (body tags : ℕ) :
    Fin (width body tags) ≃ (Fin tags ⊕ Fin body) ⊕ Fin tags :=
  (finCongr (width_count body tags)).trans
    ((finSumFinEquiv.symm : Fin (tags+body+tags) ≃ Fin (tags+body) ⊕ Fin tags).trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))

private theorem nativeAuxSplit_selector (body tags : ℕ) (j : Fin tags) :
    nativeAuxSplit body tags (selectorWire body tags j) = .inl (.inl j) := by
  apply (nativeAuxSplit body tags).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

private theorem nativeAuxSplit_body (body tags : ℕ) (j : Fin body) :
    nativeAuxSplit body tags (bodyWire body tags j) = .inl (.inr j) := by
  apply (nativeAuxSplit body tags).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

private theorem nativeAuxSplit_clean (body tags : ℕ) (j : Fin tags) :
    nativeAuxSplit body tags (cleanWire body tags j) = .inr j := by
  apply (nativeAuxSplit body tags).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

private def nativeAnchoredBodyPlacement {k d : ℕ} (e : Fin k ↪ Fin d) : Fin (k+1) ↪ Fin (d+1) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((e.sumMap (Function.Embedding.refl (Fin 1))).trans finSumFinEquiv.toEmbedding)

private theorem nativeAnchoredBodyPlacement_data {k d : ℕ} (e : Fin k ↪ Fin d) (j : Fin k) :
    nativeAnchoredBodyPlacement e (coreWire k 1 j) = coreWire d 1 (e j) := by
  simp only [nativeAnchoredBodyPlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem nativeAnchoredBodyPlacement_tag {k d : ℕ} (e : Fin k ↪ Fin d) :
    nativeAnchoredBodyPlacement e (packetWire k 1 0) = packetWire d 1 0 := by
  simp only [nativeAnchoredBodyPlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Lift a native chart by putting its original body wires on the given
live prover placement. Its selector, phase anchor and clean scratch
wires retain their roles. Remaining wires hold the untouched history. -/
def retainedChartPlacement {k d : ℕ} (e : Fin k ↪ Fin d) : Fin (regularTagWidth k) ↪ Fin (regularTagWidth d) :=
  (nativeAuxSplit (k+1) regularTagCount).toEmbedding.trans
    ((((Function.Embedding.refl (Fin regularTagCount)).sumMap (nativeAnchoredBodyPlacement e)).sumMap
      (Function.Embedding.refl (Fin regularTagCount))).trans
        (nativeAuxSplit (d+1) regularTagCount).symm.toEmbedding)

theorem retainedChartPlacement_selector {k d : ℕ} (e : Fin k ↪ Fin d) (j : Fin regularTagCount) :
    retainedChartPlacement e (selectorWire (k+1) regularTagCount j) = selectorWire (d+1) regularTagCount j := by
  unfold retainedChartPlacement
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,nativeAuxSplit_selector]
  apply (nativeAuxSplit (d+1) regularTagCount).injective
  rw [Equiv.apply_symm_apply,nativeAuxSplit_selector]
  rfl

theorem retainedChartPlacement_clean {k d : ℕ} (e : Fin k ↪ Fin d) (j : Fin regularTagCount) :
    retainedChartPlacement e (cleanWire (k+1) regularTagCount j) = cleanWire (d+1) regularTagCount j := by
  unfold retainedChartPlacement
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,nativeAuxSplit_clean]
  apply (nativeAuxSplit (d+1) regularTagCount).injective
  rw [Equiv.apply_symm_apply,nativeAuxSplit_clean]
  rfl

private theorem retainedChartPlacement_body {k d : ℕ} (e : Fin k ↪ Fin d) (j : Fin (k+1)) :
    retainedChartPlacement e (bodyWire (k+1) regularTagCount j) =
      bodyWire (d+1) regularTagCount (nativeAnchoredBodyPlacement e j) := by
  unfold retainedChartPlacement
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,nativeAuxSplit_body]
  apply (nativeAuxSplit (d+1) regularTagCount).injective
  rw [Equiv.apply_symm_apply,nativeAuxSplit_body]
  rfl

theorem retainedChartPlacement_originalData {k d : ℕ} (e : Fin k ↪ Fin d) (j : Fin k) :
    retainedChartPlacement e (regularTagInputWire k j) = regularTagInputWire d (e j) := by
  unfold regularTagInputWire
  simp only [Function.Embedding.trans_apply,retainedChartPlacement_body,nativeAnchoredBodyPlacement_data]

theorem retainedChartPlacement_anchor {k d : ℕ} (e : Fin k ↪ Fin d) :
    retainedChartPlacement e (bodyWire (k+1) regularTagCount (packetWire k 1 0)) =
      bodyWire (d+1) regularTagCount (packetWire d 1 0) := by
  rw [retainedChartPlacement_body,nativeAnchoredBodyPlacement_tag]

/-- A spectator body wire lies outside the entire placed source
chart, including the selector and its phase anchor. -/
theorem retainedChartPlacement_off_originalData {k d : ℕ} (e : Fin k ↪ Fin d)
    (j : Fin d) (hj : j ∉ Set.range e) :
    regularTagInputWire d j ∉ Set.range (retainedChartPlacement e) := by
  rintro ⟨q,he⟩
  rcases selector_body_clean_cover (k+1) regularTagCount q with ⟨u,rfl⟩ | ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rw [retainedChartPlacement_selector] at he
    have h := congrArg (nativeAuxSplit (d+1) regularTagCount) he
    change nativeAuxSplit _ _ (selectorWire _ _ u) = nativeAuxSplit _ _ (bodyWire _ _ (coreWire d 1 j)) at h
    rw [nativeAuxSplit_selector,nativeAuxSplit_body] at h
    cases h
  · let split : Fin (k+1) ≃ Fin k ⊕ Fin 1 := finSumFinEquiv.symm
    cases h : split u with
    | inl a =>
      have hu : u = coreWire k 1 a := split.injective (h.trans (finSumFinEquiv_symm_apply_castAdd a).symm)
      rw [hu] at he
      change retainedChartPlacement e (regularTagInputWire k a) = regularTagInputWire d j at he
      rw [retainedChartPlacement_originalData] at he
      exact hj ⟨a,(regularTagInputWire d).injective he⟩
    | inr a =>
      have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
      subst a
      have hu : u = packetWire k 1 0 := split.injective (h.trans (finSumFinEquiv_symm_apply_natAdd 0).symm)
      rw [hu,retainedChartPlacement_anchor] at he
      have hv := congrArg Fin.val ((bodyWire (d+1) regularTagCount).injective he)
      change d+0 = j.val at hv
      have ht := j.isLt
      omega
  · rw [retainedChartPlacement_clean] at he
    have h := congrArg (nativeAuxSplit (d+1) regularTagCount) he
    change nativeAuxSplit _ _ (cleanWire _ _ u) = nativeAuxSplit _ _ (bodyWire _ _ (coreWire d 1 j)) at h
    rw [nativeAuxSplit_clean,nativeAuxSplit_body] at h
    cases h


end QSampVerif.HNTest.NativeLabel
