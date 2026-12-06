import Theorems.Lem_QSampVerif_NativeFourOriginalRosterRawPath
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterRoots
import Theorems.Lem_QSampVerif_NativeFourOriginalCleanDensity
import Theorems.Lem_QSampVerif_NativeFourFramedVariableHistories

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 11200
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

/-- Run the same complete raw Four roster with independently chosen
Pauli labels and with its actual clear refinements. -/
noncomputable def fourOriginalRosterFramedHistory {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (q : ∀ k, Key (W d width k))
    (k : ℕ) (y : ∀ i : Fin k, Word (W d width i.val)) :
    Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ × FourOriginalRosterClear d width pattern V s k :=
  let next (j : ℕ) (X : Matrix (Qubits ambient) (FourOriginalRosterWords d width j × S) ℂ ×
      FourOriginalRosterClear d width pattern V s j) (record : Key (W d width j) × Word (W d width j)) :=
    (fourOriginalRosterResidualAt step msg raw select j X.1 X.2 record.1, X.2.advanceAt record.1 record.2)
  fourVariableChronologicalPath next (G,F) k (fun i => (q i.val,y i))

theorem fourOriginalRosterFramedHistory_clear {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (q : ∀ k, Key (W d width k))
    (k : ℕ) (y : ∀ i : Fin k, Word (W d width i.val)) :
    (fourOriginalRosterFramedHistory step msg raw select G F q k y).2 = F.history q k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((fourOriginalRosterFramedHistory step msg raw select G F q k (fun i => y i.castSucc)).2).advanceAt
      (q k) (y (Fin.last k)) = (F.history q k (fun i => y i.castSucc)).advanceAt (q k) (y (Fin.last k))
    rw [ih]

/-- At fixed physical replies and Pauli labels, the full ciphertext
history does not depend on the discarded clear refinements. -/
theorem fourOriginalRosterFramedHistory_outer {S : Type*} [Fintype S] [DecidableEq S]
    {V' : ∀ j, AddSubgroup (Word (width j))} {s' : Fin jobs → ℂ}
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (F' : FourOriginalRosterClear d width pattern V' s' 0)
    (hBad : ∀ i, (F i).bad = (F' i).bad) (q : ∀ k, Key (W d width k))
    (k : ℕ) (y y' : ∀ i : Fin k, Word (W d width i.val)) :
    (fourOriginalRosterFramedHistory step msg raw select G F q k y).1 =
      (fourOriginalRosterFramedHistory step msg raw select G F' q k y').1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let Y := fourOriginalRosterFramedHistory step msg raw select G F q k (fun i => y i.castSucc)
    let Z := fourOriginalRosterFramedHistory step msg raw select G F' q k (fun i => y' i.castSucc)
    change fourOriginalRosterResidualAt step msg raw select k Y.1 Y.2 (q k) =
      fourOriginalRosterResidualAt step msg raw select k Z.1 Z.2 (q k)
    have hG : Y.1 = Z.1 := ih _ _
    rw [hG]
    apply fourOriginalRosterResidualAt_eq_of_bad
    intro i
    rw [show Y.2 = F.history q k (fun i => y i.castSucc) from fourOriginalRosterFramedHistory_clear _ _ _ _ _ _ _ _ _,
      show Z.2 = F'.history q k (fun i => y' i.castSucc) from fourOriginalRosterFramedHistory_clear _ _ _ _ _ _ _ _ _]
    exact F.history_bad_eq F' q q k _ _ hBad i

private def rosterFiniteKey {N : ℕ} (q : ∀ i : Fin N, Key (W d width i.val)) (k : ℕ) : Key (W d width k) :=
  if hk : k < N then q ⟨k,hk⟩ else 0

/-- The clear branch coefficient of a fixed public Four path. It
depends on the raw-width readiness and decoded CSS checks and retains
no dependence on the outer ciphertext or its spectator state. -/
noncomputable def fourOriginalRosterAcceptedClearWeight (ready : ℕ → Bool)
    (F : FourOriginalRosterClear d width pattern V s 0)
    (q : ∀ i : Fin (jobs*(Order d).length), Key (W d width i.val)) : ℝ :=
  let N := jobs*(Order d).length
  let accept := fourOriginalRosterAccept (d := d) V ready
  ∑ y : (∀ i : Fin N, Word (W d width i.val)),
    if ∀ i : Fin N, y i ∈ accept i.val then (F.history (rosterFiniteKey q) N y).weight else 0

/-- Every below-threshold accepted raw Four roster ends with the exact
original ideal padded roots. On each fixed Pauli continuation the sum
of the clear weights is bounded by the entire entering clear weight. -/
theorem nativeFourOriginalRosterFixedRawPath_cleanDensity_allRoots {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k)) (ready : ℕ → Bool)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let N := jobs*(Order d).length
    let m := W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let Q := ∀ i : Fin N, Key (m i.val)
    let outer (q : Q) := (fourOriginalRosterFramedHistory step msg raw select G F (rosterFiniteKey q) N (fun _ => 0)).1
    let κ (q : Q) := fourOriginalRosterAcceptedClearWeight ready F q
    (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧ ∀ root : ∀ j, Key (width j),
      let finish (k : ℕ) : FourOriginalRosterKeys d width k := fun j _ => root j
      let clearRoot := (fourOriginalRosterIdealRoots d width pattern V s).padded (finish N) aux
      (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ •
        (∑ tape : FutureUseMasks m 0 N, nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
          (amplitudeDensity (G *ᵥ F.padded (fourOriginalRosterKeySuffix pattern finish 0 N tape) aux))) =
      ∑ q : Q, (κ q : ℂ) • amplitudeDensity (outer q *ᵥ clearRoot) := by
  intro N m accept Q outer κ
  let Y := ∀ i : Fin N, Word (m i.val)
  let history (q : Q) (y : Y) := F.history (rosterFiniteKey q) N y
  have hC (q : Q) (y : Y) := (history q y).padded_terminal_eq fault
    (F.history_support (rosterFiniteKey q) N le_rfl y fault hF) hLow hUnit
  choose c hWeight hRoot using hC
  let good (y : Y) := ∀ j : Fin N, y j ∈ accept j.val
  let weight (q : Q) (y : Y) : ℝ := if good y then (history q y).weight else 0
  have h0 (q : Q) (y : Y) : 0 ≤ weight q y := by
    unfold weight
    split
    · exact (history q y).weight_nonneg
    · exact le_rfl
  have hLe (q : Q) (y : Y) : weight q y ≤ (history q y).weight := by
    unfold weight
    split
    · exact le_rfl
    · exact (history q y).weight_nonneg
  have hTotal (q : Q) : κ q ≤ F.weight :=
    (Finset.sum_le_sum (fun y _ => hLe q y)).trans (F.history_weight_sum_le (rosterFiniteKey q) hs N le_rfl)
  refine ⟨fun q => ⟨Finset.sum_nonneg (fun y _ => h0 q y),hTotal q⟩,?_⟩
  intro root finish clearRoot
  rw [nativeFourOriginalRosterFixedRawPath_eq aux hs step msg raw select ready finish 0 N (by simp [N]) G F,
    nativeFourFramedSuffix_complete_variableHistories]
  apply Finset.sum_congr rfl
  intro q _
  rw [show (κ q : ℂ) = ∑ y : Y, (weight q y : ℂ) from Complex.ofReal_sum _ _, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro y _
  let X := fourOriginalRosterFramedHistory step msg raw select G F (rosterFiniteKey q) N y
  have hQ : (fun i : Fin N => rosterFiniteKey q i.val) = q := by
    funext i
    simp only [rosterFiniteKey, dif_pos i.isLt, Fin.eta]
  have hPath : (fun i : Fin N => (rosterFiniteKey q i.val,y i)) = fun i => (q i,y i) :=
    congrArg (fun z i => (z i,y i)) hQ
  have hX : X.2 = history q y := fourOriginalRosterFramedHistory_clear step msg raw select G F _ N y
  have hG : X.1 = outer q := fourOriginalRosterFramedHistory_outer step msg raw select G F F (fun _ => rfl) _ N y _
  change (if good y then _ else 0) = _
  by_cases hy : good y
  · simp only [weight,if_pos hy,hWeight]
    rw [← hPath]
    change amplitudeDensity (X.1 *ᵥ X.2.padded (finish N) aux) = _
    have he := hRoot q y root aux
    change (history q y).padded (finish N) aux = c q y • clearRoot at he
    rw [hG,hX,he, Matrix.mulVec_smul, fourDensity_smul]
  · simp only [weight,if_neg hy,Complex.ofReal_zero,zero_smul]

/-- On fixed kept roots, the guarded density is the weighted sum of
the original clean survivor dyads. -/
theorem nativeFourOriginalRosterFixedRawPath_cleanDensity {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k)) (ready : ℕ → Bool)
    (root : ∀ j, Key (width j)) (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let N := jobs*(Order d).length
    let m := W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let finish (k : ℕ) : FourOriginalRosterKeys d width k := fun j _ => root j
    let clearRoot := (fourOriginalRosterIdealRoots d width pattern V s).padded (finish N) aux
    let Q := ∀ i : Fin N, Key (m i.val)
    let outer (q : Q) := (fourOriginalRosterFramedHistory step msg raw select G F (rosterFiniteKey q) N (fun _ => 0)).1
    ∃ κ : Q → ℝ, (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧
      (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ •
        (∑ tape : FutureUseMasks m 0 N, nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
          (amplitudeDensity (G *ᵥ F.padded (fourOriginalRosterKeySuffix pattern finish 0 N tape) aux))) =
      ∑ q : Q, (κ q : ℂ) • amplitudeDensity (outer q *ᵥ clearRoot) := by
  obtain ⟨hBound,hDensity⟩ := nativeFourOriginalRosterFixedRawPath_cleanDensity_allRoots aux hs step msg raw select
    ready G F fault hF hLow hUnit
  exact ⟨fourOriginalRosterAcceptedClearWeight ready F,hBound,hDensity root⟩

end QSampVerif.Distillation
