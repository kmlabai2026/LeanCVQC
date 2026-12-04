import Theorems.Lem_QSampVerif_NativeSourceMarkedWindowRawDensity

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

/-- Place the dyad of a physical ket at its complete public history. -/
noncomputable def nativeSourceRecordDyad {n k : ℕ} (history : List NativeSourcePublicRecord)
    (φ : QState (nativeSourceWidth n k)) : NativeSourcePublicState n k :=
  Finsupp.single history (Matrix.vecMulVec φ (star φ))

@[simp] theorem nativeSourceRecordDyad_zero {n k : ℕ} (history : List NativeSourcePublicRecord) :
    nativeSourceRecordDyad (n := n) (k := k) history 0 = 0 := by
  simp only [nativeSourceRecordDyad,Matrix.zero_vecMulVec,Finsupp.single_zero]

/-- A change of proof of the live chart size transports a ket without
adding any physical wire or changing its public recorded density. -/
theorem nativeSourceRecordDyad_cast {n a b : ℕ} (e : a = b) (history : List NativeSourcePublicRecord)
    (φ : QState (nativeSourceWidth n a)) :
    nativeSourceRecordDyad (n := n) history
      (Steane.onRegister (finCongr (congrArg (nativeSourceWidth n) e)).toEmbedding φ) =
      cast (congrArg (NativeSourcePublicState n) e) (nativeSourceRecordDyad history φ) := by
  subst b
  have hKet : Steane.onRegister (finCongr (rfl : nativeSourceWidth n a = nativeSourceWidth n a)).toEmbedding φ = φ := by
    funext x
    have h : Steane.outsideZero (finCongr (rfl : nativeSourceWidth n a = nativeSourceWidth n a)).toEmbedding x :=
      fun j hj => (hj ⟨j,rfl⟩).elim
    rw [Steane.onRegister,if_pos h]
    rfl
  rw [hKet]
  rfl

/-- The source chart cast is linear, so a finite recorded raw average
can be transported after all its weights and raw outcomes are summed. -/
theorem nativeSourceRecordedDyads_cast_sum {n a b : ℕ} (e : a = b) {R : Type*} [Fintype R]
    (record : R → List NativeSourcePublicRecord) (weight : R → ℝ) (φ : R → QState (nativeSourceWidth n a)) :
    (∑ r, weight r • nativeSourceRecordDyad (n := n) (record r)
      (Steane.onRegister (finCongr (congrArg (nativeSourceWidth n) e)).toEmbedding (φ r))) =
      cast (congrArg (NativeSourcePublicState n) e) (∑ r, weight r • nativeSourceRecordDyad (record r) (φ r)) := by
  subst b
  simp only [nativeSourceRecordDyad_cast,cast_eq]

theorem nativeSourcePublicState_cast_weightedSum {n a b : ℕ} (e : a = b) {R : Type*} [Fintype R]
    (weight : R → ℝ) (ρ : R → NativeSourcePublicState n a) :
    (∑ r, weight r • cast (congrArg (NativeSourcePublicState n) e) (ρ r)) =
      cast (congrArg (NativeSourcePublicState n) e) (∑ r, weight r • ρ r) := by
  subst b
  rfl

theorem nativeSourcePublicState_cast_sum {n a b : ℕ} (e : a = b) {R : Type*} [Fintype R]
    (ρ : R → NativeSourcePublicState n a) :
    (∑ r, cast (congrArg (NativeSourcePublicState n) e) (ρ r)) =
      cast (congrArg (NativeSourcePublicState n) e) (∑ r, ρ r) := by
  subst b
  rfl

end QSampVerif.HNTest.NativeLabel
