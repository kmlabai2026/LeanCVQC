import Theorems.Lem_QSampVerif_NativeFourOriginalLive
import Theorems.Lem_QSampVerif_NativeFourOriginalMixedOutput

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Copies (n : ℕ) := Fin 4 → Word n

/-- Factor the public live word chart into the ordered children and every
untouched word. The latter can include still-unpurified resources. -/
noncomputable def fourOriginalBeforeWords {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (n : ℕ) :
    (FourOriginalLiveLeaf before → Word n) ≃ (Copies n × (FourOriginalUntouched before node → Word n)) :=
  (Equiv.arrowCongr (fourOriginalBeforeSplit hOrder) (Equiv.refl (Word n))).trans
    (Equiv.sumArrowEquivProdArrow (Fin 4) (FourOriginalUntouched before node) (Word n))

/-- Factor the next public live chart into the survivor on the original
first child wire and the same untouched words. -/
noncomputable def fourOriginalAfterWords {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (n : ℕ) :
    (FourOriginalLiveLeaf (before ++ [node]) → Word n) ≃
      (Word n × (FourOriginalUntouched before node → Word n)) :=
  (Equiv.arrowCongr (fourOriginalAfterSplit hOrder).symm (Equiv.refl (Word n))).trans
    ((Equiv.sumArrowEquivProdArrow Unit (FourOriginalUntouched before node) (Word n)).trans
      ((Equiv.funUnique Unit (Word n)).prodCongr (Equiv.refl _)))

/-- Extend the chosen word basis split by an arbitrary quantum reference. -/
def nativeFourLiveCoordinates {L A B S : Type*} (e : L ≃ A × B) : (L × S) ≃ A × (B × S) :=
  (e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc A B S)

private theorem liveReference_regrouped {L A B S : Type*}
    [Fintype L] [Fintype A] [Fintype B] [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (e : L ≃ A × B) (Ω : Matrix S S ℂ) :
    (liveReference A (liveReference B Ω)).submatrix (nativeFourLiveCoordinates e) (nativeFourLiveCoordinates e) =
      liveReference L Ω := by
  ext ⟨x,s⟩ ⟨y,t⟩
  have hCard : (Fintype.card L : ℂ) = (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
    rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  have hEq : (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 ↔ x = y := by
    rw [← Prod.ext_iff,e.injective.eq_iff]
  change (liveReference A (liveReference B Ω)) ((e x).1,(e x).2,s) ((e y).1,(e y).2,t) = _
  simp only [liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    hCard,mul_inv_rev]
  by_cases ha : (e x).1 = (e y).1 <;> by_cases hb : (e x).2 = (e y).2 <;> simp [ha,hb,← hEq]
  ring

private theorem liveReference_reindex {L A B S O : Type*}
    [Fintype L] [Fintype A] [Fintype B] [Fintype S] [Fintype O]
    [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (e : L ≃ A × B) (Ω : Matrix S S ℂ) (G : Matrix O (L × S) ℂ) :
    refMass (liveReference A (liveReference B Ω)) (G.submatrix id (nativeFourLiveCoordinates e).symm) =
      refMass (liveReference L Ω) G := by
  rw [refMass_reindex_columns]
  exact congrArg (refMass · G) (liveReference_regrouped e Ω)

/-- Keep the same native prover workspace and adapt only the original
analytical live columns. The raw response is never reindexed. -/
noncomputable def nativeFourLiveResponse {n ambient : ℕ} {L₀ L₁ B S : Type*}
    [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (before : L₀ ≃ Copies n × B) (after : L₁ ≃ Word n × B) (pattern : Fin n → Bool)
    (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n)) (msg : Str)
    (G : Matrix (Qubits ambient) (L₀ × S) ℂ) (bad : Fin 4 → Bool)
    (raw : Qubits step.outW.length) (q : Key (3*n)) : Matrix (Qubits ambient) (L₁ × S) ℂ :=
  (nativeFourMixedResidual pattern step select msg (G.submatrix id (nativeFourLiveCoordinates before).symm) bad raw q).submatrix
    id (nativeFourLiveCoordinates after)

/-- The original live-word cuts preserve the same joint reference mass
through an arbitrary native prover response. -/
theorem nativeFourLiveResponse_reference {n ambient : ℕ} {L₀ L₁ B S : Type*}
    [Fintype L₀] [Fintype L₁] [Fintype B] [Fintype S]
    [DecidableEq L₀] [DecidableEq L₁] [DecidableEq B] [DecidableEq S]
    (before : L₀ ≃ Copies n × B) (after : L₁ ≃ Word n × B) (pattern : Fin n → Bool)
    (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n)) (msg : Str)
    (G : Matrix (Qubits ambient) (L₀ × S) ℂ) (bad : Fin 4 → Bool) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : Key (3*n),
      refMass (liveReference L₁ Ω) (nativeFourLiveResponse before after pattern step select msg G bad raw q)) =
      refMass (liveReference L₀ Ω) G := by
  let A := G.submatrix id (nativeFourLiveCoordinates before).symm
  have hOut (raw : Qubits step.outW.length) (q : Key (3*n)) :
      refMass (liveReference L₁ Ω) (nativeFourLiveResponse before after pattern step select msg G bad raw q) =
        refMass (liveReference (Word n) (liveReference B Ω)) (nativeFourMixedResidual pattern step select msg A bad raw q) := by
    let N := nativeFourMixedResidual pattern step select msg A bad raw q
    have h := liveReference_reindex after Ω (N.submatrix id (nativeFourLiveCoordinates after))
    have hK : (N.submatrix id (nativeFourLiveCoordinates after)).submatrix id (nativeFourLiveCoordinates after).symm = N := by
      ext i j
      simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
    rw [hK] at h
    exact h.symm
  simp only [hOut]
  exact (nativeFourOriginalMixedResponse_reference pattern step select msg A bad (liveReference B Ω)).trans
    (liveReference_reindex before Ω G)

end QSampVerif.Distillation
