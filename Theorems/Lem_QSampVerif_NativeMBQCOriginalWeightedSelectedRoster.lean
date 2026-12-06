import Theorems.Lem_QSampVerif_NativeMBQCOriginalWeightedRosterReplay
import Theorems.Lem_QSampVerif_NativeMBQCOriginalWeightedTerminalReplay
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeparatedHistory

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

private theorem graphAverage_separate {K Q B C D Y : Type*} [Fintype K] [Fintype Q] [Fintype B]
    [Fintype C] [Fintype D] [AddCommMonoid Y] [Module ℂ Y] (term : K → Q → B → C → D → Y) :
    (Fintype.card K : ℂ)⁻¹ • (∑ k : K, ∑ q : Q, ∑ b : B, ∑ c : C, ∑ d : D, term k q b c d) =
      ∑ q : Q, ∑ b : B, ∑ c : C, ∑ d : D, (Fintype.card K : ℂ)⁻¹ • ∑ k : K, term k q b c d := by
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm,Finset.smul_sum]

private theorem graphEnd_dyad {n j e : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    (h : j = e) (k : MBQCOriginalRosterKeys plans e) (aux : Matrix S S ℂ)
    (L R : MBQCOriginalRosterCoherentSide n plans S j) :
    let E := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide n plans S) h)
    let book := mbqcOriginalRosterEndKeys e k j
    Matrix.vecMulVec (L.ket book aux) (star (R.ket book aux)) =
      Matrix.vecMulVec ((E L).ket k aux) (star ((E R).ket k aux)) := by
  subst j
  simp only [mbqcOriginalRosterEndKeys,Equiv.cast_refl,Equiv.refl_apply,dif_pos True.intro]

/-- The complete original graph average retains every raw response
and any continuation determined by the public angles, public terminal
correction and selected private pads. The resulting physical state is
the selected pad product with its exact traced clear complement. -/
theorem mbqcOriginalRosterSeedSelectedOutput_read {A Y : Type*} [Fintype A] [AddCommMonoid Y] [Module ℂ Y] (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) (selected : A ↪ Rows plans) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols
    let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let opened (seed : Seed plans) := K ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
    ∀ (read : Public → (Rows plans → ZMod 4) → (A → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] Y),
    let observe (k : MBQCOriginalRosterKeys plans e) (f : Public) := read f (key k).2 ((key k).1 ∘ selected)
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S (k := e) le_rfl hCols
    let chars := mbqcOriginalRosterTerminalFlatCharacters plans (k := e) le_rfl hCols
    let operator (f : Public) (τ : Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S e) :
        Matrix (Qubits P.n) ((Rows plans → Bool) × S) ℂ :=
      let carried : Matrix (Qubits P.n) ((Rows plans → Bool) × S) ℂ := w.cipher.submatrix id E.symm
      (mbqcOriginalRosterTerminalOperator P plans S cap start mode raw b f τ * carried) *
        mbqcOriginalTerminalBankUndo (S := S) τ
    let selectedOutput (f : Public) (L R : MBQCOriginalRosterCoherentSide P.n plans S e) : Y :=
      (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows plans → ZMod 4,
        (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
          read f τ p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (operator f τ L) (operator f τ R)
            (L.clear ∘ E.symm) (R.clear ∘ E.symm) (chars L.charge) (chars R.charge))
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      let y := opened seed
      observe y.1 y.2.1 (mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed)) =
    (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
      let angle := mbqcOriginalRosterAngles D default 0 e f
      let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
      let accept j := (D j).accept
      let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
      let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) hEnd)
      ∑ q : FutureUseMasks m 0 e, ∑ l : MBQCOriginalCopyChoices (fun _ => Bool) 0 e,
        ∑ r : MBQCOriginalCopyChoices (fun _ => Bool) 0 e, ∑ d : NativeFramedOutcomes m accept 0 e,
          selectedOutput f (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d l u))
            (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d r v)) := by
  intro e cap mode step raw D m default Public key K opened read observe E chars operator selectedOutput
  let terminal := mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b
  let advance (f : Public) := mbqcOriginalRosterCoherentAdvance plans cap mode step raw (mbqcOriginalRosterAngles D default 0 e f)
  let done (k : MBQCOriginalRosterKeys plans e) (j : ℕ) (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
    let input := mbqcOriginalRosterEndKeys e k j
    Matrix.vecMulVec (L.ket input aux) (star (R.ket input aux))
  let finish (f : Public) (k : MBQCOriginalRosterKeys plans e) :=
    (observe k f).comp (terminal k f)
  let summand (k : MBQCOriginalRosterKeys plans e) (f : Public) := finish f k
    (nativeCoherentFramedSuffix m (fun j => (D j).accept) (advance f) (advance f) (done k) 0 e u v)
  have hSeed := mbqcOriginalRosterSeedCoherent_average_read P plans S V x start hCols a b aux u v observe
  change _ = (Fintype.card (MBQCOriginalRosterKeys plans e × Public) : ℂ)⁻¹ •
    ∑ f : MBQCOriginalRosterKeys plans e × Public, summand f.1 f.2 at hSeed
  refine hSeed.trans ?_
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,Finset.sum_comm,mul_inv_rev,← smul_smul]
  apply congrArg (_ • ·)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  let accept j := (D j).accept
  let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
  let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) hEnd)
  let branch (q : FutureUseMasks m 0 e) (l : MBQCOriginalCopyChoices (fun _ => Bool) 0 e)
      (d : NativeFramedOutcomes m accept 0 e) (w : MBQCOriginalRosterCoherentSide P.n plans S 0) :=
    nativeOriginalCoherentSidePath m accept (advance f) 0 e q d l w
  let term (k : MBQCOriginalRosterKeys plans e) (q : FutureUseMasks m 0 e)
      (l r : MBQCOriginalCopyChoices (fun _ => Bool) 0 e) (d : NativeFramedOutcomes m accept 0 e) :=
    finish f k (done k (physicalReadPathEnd 0 e) (branch q l d u) (branch q r d v))
  have hMap (k : MBQCOriginalRosterKeys plans e) : summand k f =
      ∑ q, ∑ l, ∑ r, ∑ d, term k q l r d := by
    have h := mbqcOriginalCoherentFramedSuffix_separated m accept (advance f) (advance f) (done k) 0 e u v
    exact (congrArg (finish f k) h).trans (by simp only [map_sum,term,branch])
  simp only [hMap]
  rw [graphAverage_separate]
  refine Finset.sum_congr rfl (fun mask _ => Finset.sum_congr rfl (fun l _ =>
    Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun d _ => ?_))))
  let L := castSide (branch mask l d u)
  let R := castSide (branch mask r d v)
  have hDyad (k : MBQCOriginalRosterKeys plans e) : done k (physicalReadPathEnd 0 e) (branch mask l d u) (branch mask r d v) =
      Matrix.vecMulVec (L.ket k aux) (star (R.ket k aux)) :=
    graphEnd_dyad hEnd k aux (branch mask l d u) (branch mask r d v)
  simp only [term,hDyad]
  let q := mbqcOriginalRosterTerminalFlatKeys plans (k := e) le_rfl hCols
  let pad (k : MBQCOriginalRosterKeys plans e) := mbqcOriginalRosterPadBank k aux
  let response := mbqcOriginalRosterTerminalOperator P plans S cap start mode raw b f
  have hPad (k : MBQCOriginalRosterKeys plans e) : pad k = (mbqcOriginalPadBank (q k) aux).submatrix E E :=
    mbqcOriginalRosterTerminalFlat_pad le_rfl hCols k aux
  have hSide (w : MBQCOriginalRosterCoherentSide P.n plans S e) (k : MBQCOriginalRosterKeys plans e) :
      w.ket k aux = mbqcOriginalLiveCharacters (chars w.charge) (q k) • (w.cipher *ᵥ (pad k *ᵥ w.clear)) := by
    unfold MBQCOriginalRosterCoherentSide.ket
    rw [mbqcOriginalRosterTerminalFlatCharacters_value le_rfl hCols]
  have ht := mbqcOriginalTerminalRead_coherentAverage_selected_read E q response aux pad hPad
    L.cipher R.cipher L.clear R.clear (chars L.charge) (chars R.charge) selected (read f)
  simp only [finish,LinearMap.comp_apply,terminal,mbqcOriginalRosterTerminalRead,hSide]
  exact ht

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
