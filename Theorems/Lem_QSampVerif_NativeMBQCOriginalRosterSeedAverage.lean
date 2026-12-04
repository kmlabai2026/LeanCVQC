import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRead
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterMaskTape
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterAverage

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- An original physical retained preparation transcript, with the
actual complete source-slot key and fresh mask tables in the verifier. -/
def mbqcOriginalRosterSeedDensity (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (G : Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S 0 → ℂ) (seed : Seed plans) : Den P.n :=
  let e := mbqcPlanEdgeRounds plans
  let t := (mbqcOriginalTerminalSizes plans).sum
  let keys := List.ofFn seed.1
  let mask := List.ofFn seed.2
  let next := retainedNext plans keys mask V x
  let input := G *ᵥ (mbqcOriginalRosterPadBank ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1) aux *ᵥ ψ)
  let leaf := adaptivePath P next start (e+t) (appendPath P start e t a b) [] input
  if validateCopies plans 0 keys mask V x leaf.1 = true then amplitudeDensity leaf.2 else 0

private theorem originalRosterReplayKeys_ofSeed (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str)
    (tr : Transcript) (seed : Seed plans) :
    let B := mbqcOriginalRosterReplay plans (List.ofFn seed.1) (List.ofFn seed.2) V x tr
    mbqcOriginalRosterReplayKeys plans 0 B = (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1 := by
  intro B
  let E := mbqcOriginalRosterInputKeysEquiv plans
  apply E.injective
  rw [Equiv.apply_symm_apply]
  have hBook := mbqcOriginalRosterInputKeysEquiv_replay plans (List.ofFn seed.1) (List.ofFn seed.2) V x tr
  change E (mbqcOriginalRosterReplayKeys plans 0 B) = _ at hBook
  rw [hBook]
  funext i
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

private theorem mbqcOriginalRosterSeedDensity_reindexed (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (G : Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S 0 → ℂ) (seed : Seed plans)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (hMode : mode = fun j => plans[j].choice.mode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (hRaw : raw = nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start (mbqcPlanEdgeRounds plans) a [])) :
    let e := mbqcPlanEdgeRounds plans
    let step k := nativePacketProverStep P (start+k)
    let cap := V.msgBound x
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let T := ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
    let E := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let y := E T
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let angle := mbqcOriginalRosterAngles D default 0 e y.2.1
    let input := G *ᵥ (mbqcOriginalRosterPadBank T.1 aux *ᵥ ψ)
    mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b y.1 y.2.1
      (nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw (fun j => (D j).select)
        (fun j => (D j).accept) 0 e y.2.2 (amplitudeDensity input)) =
      mbqcOriginalRosterSeedDensity P plans S V x start a b aux G ψ seed := by
  let keys := List.ofFn seed.1
  let mask := List.ofFn seed.2
  let next := retainedNext plans keys mask V x
  let records := adaptiveRecords P next start (mbqcPlanEdgeRounds plans) a []
  let tr := records.map Prod.snd
  let B := mbqcOriginalRosterReplay plans keys mask V x tr
  have hActualMode : mode = fun j => (B j).choice.mode := by
    apply hMode.trans
    funext j
    exact congrArg MBQCCopyChoice.mode (mbqcOriginalRosterReplay_choice plans keys mask V x tr j).symm
  have hActualRaw : raw = nativePacketLiteralRaw P start records :=
    hRaw.trans (nativePacketLiteralRaw_congr P (fun _ => []) next start (mbqcPlanEdgeRounds plans) a [] [])
  clear hMode hRaw
  subst mode
  subst raw
  intro e step cap D m T E y default angle input
  have hT : T = (mbqcOriginalRosterReplayKeys plans 0 B,
      MBQCOriginalCopyChoices.ofFunction (mbqcOriginalRosterReplayMask plans S cap B step) 0 e) := by
    exact Prod.ext (originalRosterReplayKeys_ofSeed plans V x tr seed).symm
      (mbqcOriginalRosterMaskTapeEquiv_replay plans S keys seed.2 V x tr step)
  have h := mbqcOriginalRosterGraphTerminal_reindexed P plans S keys mask V x start hCols a b input
  have hOut : y = E (mbqcOriginalRosterReplayKeys plans 0 B,
      MBQCOriginalCopyChoices.ofFunction (mbqcOriginalRosterReplayMask plans S cap B step) 0 e) := congrArg E hT
  unfold angle
  rw [hOut]
  exact h

/-- The exact original preparation reply history, with arbitrary
original prover and joint incoming ciphertext operator, averages to
the native carried plaintext and ciphertext expansion. The mask split
keeps the complete original verifier seed, including unused bits. -/
theorem mbqcOriginalRosterSeed_average (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (G : Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S 0 → ℂ) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let F := MBQCOriginalRosterKeys plans e × MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let read := mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      mbqcOriginalRosterSeedDensity P plans S V x start a b aux G ψ seed) =
    (Fintype.card F : ℂ)⁻¹ • (∑ f : F,
      let angle := mbqcOriginalRosterAngles D default 0 e f.2
      let cipher j (K : Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S j) ℂ)
          (_ : MBQCOriginalRosterBasis plans S j → ℂ) := (D j).cipher (raw j) (angle j) K
      let finish j (u : MBQCOriginalRosterBasis plans S j → ℂ) := mbqcOriginalRosterPadBank (mbqcOriginalRosterEndKeys e f.1 j) aux *ᵥ u
      read f.1 f.2 (nativeFourFramedSuffix m (fun j => (D j).accept) cipher (fun j => (D j).clear) finish 0 e G ψ)) := by
  intro e cap mode step raw D m default F read
  let A := MBQCOriginalRosterKeys plans 0 × MBQCOriginalCopyChoices (fun j => (D j).Mask) 0 e
  let B := MBQCOriginalRosterUnusedMask plans → Bool
  let E : Seed plans ≃ A × B :=
    ((mbqcOriginalRosterInputKeysEquiv plans).symm.prodCongr (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step)).trans
      (Equiv.prodAssoc _ _ _).symm
  let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
  let f := mbqcOriginalRosterSeedDensity P plans S V x start a b aux G ψ
  let g (t : A) :=
      let y := K t
      let angle := mbqcOriginalRosterAngles D default 0 e y.2.1
      let input := G *ᵥ (mbqcOriginalRosterPadBank t.1 aux *ᵥ ψ)
      read y.1 y.2.1 (nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw
        (fun j => (D j).select) (fun j => (D j).accept) 0 e y.2.2 (amplitudeDensity input))
  have hTerm (t : Seed plans) : g (E t).1 = f t := by
    exact mbqcOriginalRosterSeedDensity_reindexed P plans S V x start hCols a b aux G ψ t mode rfl raw rfl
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
  exact nativeMBQCOriginalRosterUniform_average_atEnd (Y := Den P.n) plans cap mode step raw default
    0 e e (by simp only [Nat.zero_add]; exact le_rfl) (Nat.zero_add e) aux G ψ read

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
