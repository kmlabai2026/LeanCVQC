import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentSeed

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- The exact native graph reindex preserves a continuation that reads
the original public graph angles and the surviving terminal key book. -/
theorem mbqcOriginalRosterSeedCoherent_average_read {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let F := MBQCOriginalRosterKeys plans e × MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let opened (seed : Seed plans) :=
      K ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
        (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
    ∀ (observe : MBQCOriginalRosterKeys plans e → MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e → Den P.n →ₗ[ℂ] Y),
    let terminal key angles := (observe key angles).comp (mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b key angles)
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      let y := opened seed
      observe y.1 y.2.1 (mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed)) =
    (Fintype.card F : ℂ)⁻¹ • (∑ f : F,
      let angle := mbqcOriginalRosterAngles D default 0 e f.2
      let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
      let finish := mbqcOriginalRosterEndKeys e f.1
      let endDyad j (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
        Matrix.vecMulVec (L.ket (finish j) aux) (star (R.ket (finish j) aux))
      terminal f.1 f.2 (nativeCoherentFramedSuffix m (fun j => (D j).accept) advance advance endDyad 0 e u v)) := by
  intro e cap mode step raw D m default F K opened observe terminal
  let A := MBQCOriginalRosterKeys plans 0 × MBQCOriginalCopyChoices (fun j => (D j).Mask) 0 e
  let B := MBQCOriginalRosterUnusedMask plans → Bool
  let E : Seed plans ≃ A × B :=
    ((mbqcOriginalRosterInputKeysEquiv plans).symm.prodCongr (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step)).trans
      (Equiv.prodAssoc _ _ _).symm
  let f (t : Seed plans) := observe (opened t).1 (opened t).2.1
    (mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v t)
  let g (t : A) :=
    let y := K t
    let angle := mbqcOriginalRosterAngles D default 0 e y.2.1
    let input := Matrix.vecMulVec (u.ket t.1 aux) (star (v.ket t.1 aux))
    terminal y.1 y.2.1 (nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw
      (fun j => (D j).select) (fun j => (D j).accept) 0 e y.2.2 input)
  have hTerm (t : Seed plans) : g (E t).1 = f t := by
    have he := mbqcOriginalRosterSeedCoherentDensity_reindexed P plans S V x start hCols a b aux u v t mode rfl raw rfl
    exact congrArg (observe (opened t).1 (opened t).2.1) he
  have hGroup (t : A) (b : B) : f (E.symm (t,b)) = g t := by
    have h := (hTerm (E.symm (t,b))).symm
    rw [Equiv.apply_symm_apply] at h
    exact h
  change (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ t : Seed plans, f t) = _
  rw [nativeMBQCUniform_reindex_split E f (fun t (_ : B) => g t) hGroup]
  have hCard : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have hOne (t : A) : (Fintype.card B : ℂ)⁻¹ • (∑ _ : B, g t) = g t := by
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hCard,one_smul]
  simp only [hOne]
  exact nativeMBQCOriginalRosterCoherentUniform_average (Y := Y) plans cap mode step raw default
    0 e e (by simp only [Nat.zero_add]; exact le_rfl) (Nat.zero_add e) aux u v terminal

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
