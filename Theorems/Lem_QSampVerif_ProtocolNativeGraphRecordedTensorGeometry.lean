import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedTensorRead

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

variable {P : Prover} {p q : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- A ranked roster uses the same effective original terminal
ciphertext operator as the shared raw roster. Its only change is the
public physical row chart. -/
theorem fixedEffectiveCipher_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCipher : u.cipher = v.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S 0))
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge) (η : S → ℂ) :
    let t := r.transport h
    let row := mbqcOriginalRosterGeometryRows h
    let E := Equiv.arrowCongr row (Equiv.refl Bool)
    let f := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge cp (r.fixed u).charge
    let g := mbqcOriginalRosterTerminalFlatCharacters q t.last_ge cq (t.fixed v).charge
    graphTerminalEffectiveCipher t.correction (t.matrix cq (t.fixed v)) g η =
      (graphTerminalEffectiveCipher r.correction (r.matrix cp (r.fixed u)) f η).submatrix id E.symm := by
  intro t row E f g
  have hBase := r.fixedTerminal_geometry h cp cq u v hCipher hCharge
  have hM : r.matrix cp (r.fixed u) = (t.matrix cq (t.fixed v)).submatrix id (E.prodCongr (Equiv.refl S)) := hBase.1
  have hf : g = f ∘ row.symm := hBase.2
  have hτ : t.correction = r.correction ∘ row.symm := rfl
  rw [hM,hf,hτ]
  have hE := graphTerminalEffectiveCipher_geometry row r.correction f (t.matrix cq (t.fixed v)) η
  rw [hE,Matrix.submatrix_submatrix]
  let K := graphTerminalEffectiveCipher (r.correction ∘ row.symm) (t.matrix cq (t.fixed v)) (f ∘ row.symm) η
  ext a b
  change K a b = K a (E (E.symm b))
  rw [E.apply_symm_apply]

/-- The original ranked low read uses a single pair of operators from
the shared physical graph row, including their charged terminal cuts
and fixed spectator. The positive estimate is on this same read. -/
theorem transportedRankedSelectedPairedOutput_cross_le {Θ A O : Type*}
    [Fintype Θ] [Fintype A] [Fintype O]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (plans : Θ → List MBQCCopyPlan) (geo : ∀ θ, p.map MBQCCopyPlan.dimensions = (plans θ).map MBQCCopyPlan.dimensions)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (cq : ∀ θ (i : Fin (plans θ).length), 0 < (plans θ)[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0)
    (left right : ∀ θ, MBQCOriginalRosterCoherentSide P.n (plans θ) S 0)
    (hCipherL : ∀ θ, u.cipher = (left θ).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geo θ) S 0))
    (hCipherR : ∀ θ, v.cipher = (right θ).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geo θ) S 0))
    (hChargeL : ∀ θ, mbqcOriginalRosterGeometryCharacters (geo θ) 0 u.charge = (left θ).charge)
    (hChargeR : ∀ θ, mbqcOriginalRosterGeometryCharacters (geo θ) 0 v.charge = (right θ).charge)
    (l b : ℕ → Bool) (η : S → ℂ) (aux : Matrix S S ℂ)
    (hClearL : ∀ θ, (left θ).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans θ)) η)
    (hClearR : ∀ θ, (right θ).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans θ)) η)
    (selected : ∀ θ, A ↪ Rows (plans θ))
    (observe : Θ → (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (marksL marksR : Finset (Fin p.length)) (d : ℕ) (hL : marksL.card ≤ d) (hR : marksR.card ≤ d)
    (weight : Θ → ℝ) (target : O → ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    let record (θ : Θ) := r.transport (geo θ)
    let copies (θ : Θ) := mbqcOriginalRosterGeometryCopies (geo θ)
    let cipher (θ : Θ) := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows (geo θ)) (Equiv.refl Bool)).symm
    let U := {r with frame := l}
    let V := {r with frame := b}
    let X := r.matrix cp (U.fixed u)
    let Y := r.matrix cp (V.fixed v)
    let _F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge cp
    let spectator := aux *ᵥ η
    let a (θ : Θ) (i : Fin p.length) := (record θ).copyVector (cq θ) l (left θ) (copies θ i)
    let c (θ : Θ) (i : Fin p.length) := (record θ).copyVector (cq θ) b (right θ) (copies θ i)
    (∀ θ i, i ∉ marksL ∪ marksR → a θ i = c θ i) →
    let keep (θ : Θ) := (record θ).pairedClearPass (cq θ) (left θ) (right θ) l b η
    let read (θ : Θ) := (record θ).recordedTensorRead (copies θ) (selected θ) (cipher θ) (keep θ) (observe θ)
    (∀ (phase : (marksL ∪ marksR : Finset (Fin p.length)) → Fin 4) (N : Matrix (Qubits P.n) (Rows p → Bool) ℂ),
      let z (θ : Θ) := copywisePolarizedVector (marksL ∪ marksR) (a θ) (c θ) phase
      acceptedL1 (centerAccepted target (∑ θ, (weight θ : ℂ) • read θ (copywiseOuterProduct (z θ) (z θ))
        (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤
          2 * ε * graphEffectiveCipherMass N) →
    acceptedL1 (centerAccepted target (∑ θ, (weight θ : ℂ) •
      (record θ).selectedPairedOutput (cq θ) (left θ) (right θ)
        ({record θ with frame := l} : MBQCOriginalRankedGraphRecord P (plans θ) S cap start).frames
        ({record θ with frame := b} : MBQCOriginalRankedGraphRecord P (plans θ) S cap start).frames
        (selected θ) aux (observe θ))) ≤
      4 * 16 ^ d * ε * Real.sqrt
        (refMass (liveReference (Rows p → Bool) (Matrix.vecMulVec spectator (star spectator))) X *
         refMass (liveReference (Rows p → Bool) (Matrix.vecMulVec spectator (star spectator))) Y) := by
  intro record copies cipher U V X Y F spectator a c hAgree keep read hPositive
  let M := graphTerminalEffectiveCipher r.correction X (F (U.fixed u).charge) spectator
  let N := graphTerminalEffectiveCipher r.correction Y (F (V.fixed v).charge) spectator
  have h := rankedSelectedPairedOutput_cross_le plans record cq left right l b η hClearL hClearR copies selected (fun θ => cipher θ)
    M N aux observe marksL marksR d hL hR weight target ε hε
  dsimp only at h
  have hM := fun θ => U.fixedEffectiveCipher_geometry (geo θ) cp (cq θ) u (left θ) (hCipherL θ) (hChargeL θ) spectator
  have hN := fun θ => V.fixedEffectiveCipher_geometry (geo θ) cp (cq θ) v (right θ) (hCipherR θ) (hChargeR θ) spectator
  have hBound := h hM hN hAgree hPositive
  unfold M N at hBound
  rw [graphTerminalEffectiveCipher_mass,graphTerminalEffectiveCipher_mass] at hBound
  exact hBound


private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- The independent original discarded ciphertext coordinate preserves
exactly the normalized effective reference after averaging. -/
theorem recordedTerminalCipherSlices_mass {A I O Q : Type*} [Fintype A] [Fintype I] [Fintype O] [Fintype Q]
    (selected : A ↪ I) (cipher : (I → Bool) ≃ Q) (N : Matrix O Q ℂ) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let Discard := Drop selected → Bool
    (Fintype.card Discard : ℝ)⁻¹ * ∑ z : Discard,
      graphEffectiveCipherMass (N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)) =
      graphEffectiveCipherMass N := by
  intro _ _ Discard
  let W := A → Bool
  let E := mbqcOriginalTerminalSelectionBasis selected Unit
  let split : Discard × W ≃ Q :=
    ((Equiv.refl Discard).prodCongr (Equiv.prodUnique W Unit).symm).trans
      (E.symm.trans ((Equiv.prodUnique (I → Bool) Unit).trans cipher))
  have hSplit (z : Discard) (x : W) : split (z,x) = cipher (mbqcOriginalTerminalMergedWord selected z x) := rfl
  let G (z : Discard) := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
  let trace (K : Matrix O W ℂ) := bornWeight (ciphertextCoefficients K)
  have hSum : (∑ z : Discard, trace (G z)) = bornWeight (ciphertextCoefficients N) := by
    simp only [trace,bornWeight,ciphertextCoefficients,Fintype.sum_prod_type,G,Matrix.submatrix_apply,id_eq,Function.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    simpa only [Fintype.sum_prod_type,hSplit] using (split.sum_comp (fun q : Q => ‖N o q‖^2))
  have hCard : (Fintype.card Discard : ℝ) * (Fintype.card W : ℝ) = Fintype.card Q := by
    have h := Fintype.card_congr split
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  change (Fintype.card Discard : ℝ)⁻¹ * ∑ z : Discard, ((Fintype.card W : ℝ)⁻¹ * trace (G z)) =
    (Fintype.card Q : ℝ)⁻¹ * bornWeight (ciphertextCoefficients N)
  rw [← Finset.mul_sum,hSum,← mul_assoc,← mul_inv,hCard]


/-- An original positive low continuation may charge each kept private
row and discarded word by its clear weight times the sliced effective
reference. Summing the actual refinements costs exactly the original
normalized reference budget. -/
theorem recordedTensorReference_le {A J Q : Type*} [Fintype A] [Fintype J] [Fintype Q]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Fin p.length)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) ≃ Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1)
    (N : Matrix (Qubits P.n) Q ℂ) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Discard := Drop selected → Bool
    let D := {d : NativeFramedOutcomes r.width r.accepts 0 r.count // keep d}
    let ψ (d : D) (a : Discard) (y : A → Bool) :=
      ∏ i : J, (u i).ofLp (r.decodedCopies d.val (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    let G (z : Discard) := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    ∀ (entered : D → Discard → Discard → ℝ),
    (∀ d a z, entered d a z ≤ bornWeight (ψ d a) * graphEffectiveCipherMass (G z)) →
    (Fintype.card Discard : ℝ)⁻¹ * ∑ d : D, ∑ a : Discard, ∑ z : Discard, entered d a z ≤ graphEffectiveCipherMass N := by
  intro _ _ _ Discard D ψ G entered hEntered
  have hNonneg : 0 ≤ graphEffectiveCipherMass N := by unfold graphEffectiveCipherMass bornWeight; positivity
  have hSlice : (Fintype.card Discard : ℝ)⁻¹ * (∑ z : Discard, graphEffectiveCipherMass (G z)) = graphEffectiveCipherMass N :=
    recordedTerminalCipherSlices_mass selected cipher N
  have hClear : (∑ d : D, ∑ a : Discard, bornWeight (ψ d a)) ≤ 1 :=
    r.recordedTensorSelectedClear_mass_le copies selected keep u hu
  calc
    _ ≤ (Fintype.card Discard : ℝ)⁻¹ * ∑ d : D, ∑ a : Discard, ∑ z : Discard,
        bornWeight (ψ d a) * graphEffectiveCipherMass (G z) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun z _ => hEntered d a z) (by positivity)
    _ = (∑ d : D, ∑ a : Discard, bornWeight (ψ d a)) * graphEffectiveCipherMass N := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      rw [mul_left_comm,hSlice]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hClear hNonneg


end

end QSampVerif.MBQCOriginalRankedGraphRecord
