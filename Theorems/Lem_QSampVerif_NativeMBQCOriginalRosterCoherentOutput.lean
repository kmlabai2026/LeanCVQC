import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCoherent

set_option autoImplicit false
set_option maxHeartbeats 7900000
set_option maxRecDepth 9980

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- The exact final original terminal average of a genuine coherent
preparation branch on the complete retained original row bank. -/
def mbqcOriginalRosterTerminalCoherentOutput (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap start : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (angles : MBQCOriginalCopyChoices (fun k =>
      (mbqcOriginalRosterCuts plans S cap mode (fun j => nativePacketProverStep P (start+j)) k).Angle)
      0 (mbqcPlanEdgeRounds plans))
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans)) : Den P.n :=
  let E := mbqcOriginalRosterTerminalFlatEquiv plans S le_rfl hCols
  let chart := mbqcOriginalRosterTerminalFlatCharacters plans le_rfl hCols
  let response := mbqcOriginalRosterTerminalOperator P plans S cap start mode raw tail angles
  let K (τ : Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans)) :=
    (response τ * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
  let part (τ : Rows plans → ZMod 4) (p : Rows plans → ZMod 2 × ZMod 2)
      (w : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans)) :=
    mbqcOriginalTerminalCoherentFrame (chart w.charge) τ p aux (K τ w) (w.clear ∘ E.symm)
  (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ •
    (∑ τ : Rows plans → ZMod 4, (Fintype.card (Rows plans → ZMod 2 × ZMod 2) : ℂ)⁻¹ •
      ∑ p : Rows plans → ZMod 2 × ZMod 2, Matrix.vecMulVec (part τ p u) (star (part τ p v)))

/-- The entire accepted original preparation graph and terminal read
has the coherent plaintext/ciphertext expansion with the actual long
key book integrated out. Public angles and corrections, every complete
raw response, both Fourier branch choices and the shared original
terminal binary pad are retained. -/
theorem mbqcOriginalRosterSeedCoherentOutput_average (P : Prover) (plans : List MBQCCopyPlan)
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
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed) =
    (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
      let angle := mbqcOriginalRosterAngles D default 0 e f
      let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
      let endDyad j (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
        if h : j = e then
          let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) h)
          mbqcOriginalRosterTerminalCoherentOutput P plans S cap start hCols mode raw b f aux (castSide L) (castSide R)
        else 0
      nativeCoherentFramedSuffix m (fun j => (D j).accept) advance advance endDyad 0 e u v := by
  intro e cap mode step raw D m default Public
  let read := mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw b
  let advance (f : Public) := mbqcOriginalRosterCoherentAdvance plans cap mode step raw (mbqcOriginalRosterAngles D default 0 e f)
  let done (k : MBQCOriginalRosterKeys plans e) (j : ℕ) (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
    let key := mbqcOriginalRosterEndKeys e k j
    Matrix.vecMulVec (L.ket key aux) (star (R.ket key aux))
  let endAvg (f : Public) (j : ℕ) (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
    if h : j = e then
      let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) h)
      mbqcOriginalRosterTerminalCoherentOutput P plans S cap start hCols mode raw b f aux (castSide L) (castSide R)
    else 0
  let summand (k : MBQCOriginalRosterKeys plans e) (f : Public) := read k f
    (nativeCoherentFramedSuffix m (fun j => (D j).accept) (advance f) (advance f) (done k) 0 e u v)
  have hSeed := mbqcOriginalRosterSeedCoherent_average P plans S V x start hCols a b aux u v
  change _ = (Fintype.card (MBQCOriginalRosterKeys plans e × Public) : ℂ)⁻¹ •
    ∑ f : MBQCOriginalRosterKeys plans e × Public, summand f.1 f.2 at hSeed
  rw [hSeed,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,Finset.sum_comm,mul_inv_rev,← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let finish (k : MBQCOriginalRosterKeys plans e) (j : ℕ) (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
    read k f (done k j L R)
  have hMap (k : MBQCOriginalRosterKeys plans e) : summand k f =
      nativeCoherentFramedSuffix m (fun j => (D j).accept) (advance f) (advance f) (finish k) 0 e u v :=
    nativeCoherentFramedSuffix_finishMap m (fun j => (D j).accept) (advance f) (advance f) (done k) (read k f) 0 e u v
  simp only [hMap]
  rw [nativeCoherentFramedSuffix_finishAverage]
  have hTerminal (L R : MBQCOriginalRosterCoherentSide P.n plans S e) :
      (Fintype.card (MBQCOriginalRosterKeys plans e) : ℂ)⁻¹ • ∑ k : MBQCOriginalRosterKeys plans e, finish k e L R =
        endAvg f e L R := by
    have ht := mbqcOriginalRosterTerminalCoherent_average P plans S cap start hCols mode raw b f aux L R
    simp only [finish,done,mbqcOriginalRosterEndKeys,dif_pos (show e = e from rfl),endAvg]
    exact ht
  apply nativeCoherentFramedSuffix_finishCongr
  rw [Nat.zero_add]
  exact hTerminal

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
