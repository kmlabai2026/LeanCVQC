import Theorems.Lem_QSampVerif_NativeSourceIdealRawDensity


set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourceOriginalPacket nativeCompleteSourceCall nativeMarkedSecondLinear

private theorem sourceFixedIdealDraw_sum {A Cipher First Label Second Twirl V : Type*}
    [Fintype A] [Fintype Cipher] [Fintype First] [Fintype Label] [Fintype Second] [Fintype Twirl]
    [AddCommMonoid V] [Module ℝ V] (pack : Cipher × First ≃ A) (w : ℝ)
    (F : A → Label → Second → Twirl → V) :
    (∑ l : Label, ∑ a : A, ∑ s : Second, ∑ q : Twirl, w • F a l s q) =
      ∑ c : Cipher, ∑ q : Twirl, w • ∑ u : First, ∑ l : Label, ∑ s : Second, F (pack (c,u)) l s q := by
  let g (a : A) (l : Label) := ∑ s : Second, ∑ q : Twirl, w • F a l s q
  calc
    _ = ∑ a : A, ∑ l : Label, g a l := Finset.sum_comm
    _ = ∑ a : Cipher × First, ∑ l : Label, g (pack a) l := (pack.sum_comp _).symm
    _ = ∑ c : Cipher, ∑ u : First, ∑ l : Label, g (pack (c,u)) l := Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      let h (u : First) (l : Label) (q : Twirl) (s : Second) := w • F (pack (c,u)) l s q
      have hInner (u : First) (l : Label) : g (pack (c,u)) l = ∑ q : Twirl, ∑ s : Second, h u l q s := Finset.sum_comm
      simp only [hInner]
      have hMove (u : First) :
          (∑ l : Label, ∑ q : Twirl, ∑ s : Second, h u l q s) = ∑ q : Twirl, ∑ l : Label, ∑ s : Second, h u l q s :=
        Finset.sum_comm
      simp only [hMove,Finset.smul_sum]
      exact Finset.sum_comm

/-- The exact normalized ideal raw density at given preparation
coordinates and at a fixed original cipher and twirl draw. -/
noncomputable def nativeSourceIdealFixedDensityFor {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (c : NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (cipher : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins) : NativeSourcePublicState n (k+1) :=
  ∑ u : Qubits first.outW.length, ∑ label : Qubits 9, ∑ v : Qubits next.outW.length,
    let r : SourceRecord S κ L first := (cipher.1,cipher.2,u)
    let record := nativeSourceIdealFixedRawRecord S κ L first c label r (List.ofFn v)
    let φ := (nativeMarkedSecondLinear next anchor [] v).toMatrix' *ᵥ
      nativeSourceIdealRecordedWord S κ L first next anchor axes reference r q label ψ
    Finsupp.single (history++[record]) (Matrix.vecMulVec φ (star φ))

/-- The normalized ideal slot density at one cipher and twirl draw
keeps the complete original replies and the reconstructed label. -/
noncomputable abbrev nativeSourceIdealFixedDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (cipher : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins) : NativeSourcePublicState n (k+1) :=
  nativeSourceIdealFixedDensityFor k S κ L first next c.anchor c.axes c.reference c history ψ cipher q

/-- Average the original normalized ideal densities using their exact
joint cipher and twirl distribution. -/
noncomputable def nativeSourceIdealDrawAverage {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) : NativeSourcePublicState n (k+1) :=
  ∑ a : RSPAttemptCipherCoins S κ L, ∑ q : IdealTwirlCoins,
    nativeSourceRetainedAdviceWeight S κ L (.inl false) • nativeSourceIdealFixedDensity k S κ L first next c history ψ a q

/-- Rewrite the original ideal window as a draw of its genuine cipher
and ideal word with its full raw replies and public ciphertext. -/
theorem nativeSourceIdealWindow_fixedCipherTwirlRecords {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (hIdeal : (choose k history).ideal = true)
    (before : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
    (ψ : QState (nativeSourceWidth n k)) :
    let A := first k
    let B := next k
    let c := choose k history
    let ρ := Matrix.vecMulVec ψ (star ψ)
    nativeRetainedSecondTransform k B c.anchor
        (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (before * ρ * beforeᴴ))) =
      nativeSourceIdealDrawAverage k S κ L A B c history (before *ᵥ ψ) := by
  intro A B c ρ
  let w := nativeSourceRetainedAdviceWeight S κ L (.inl false)
  let C := RSPAttemptCipherCoins S κ L
  let First := Qubits A.outW.length
  let Label := Qubits 9
  let Second := Qubits B.outW.length
  let Record := SourceRecord S κ L A
  let pack : C × First ≃ Record := Equiv.prodAssoc _ _ _
  let log (r : Record) (label : Label) (v : Second) := history++[nativeSourceIdealFixedRawRecord S κ L A c label r (List.ofFn v)]
  let ket (r : Record) (label : Label) (v : Second) (q : IdealTwirlCoins) :=
    (nativeMarkedSecondLinear B c.anchor [] v).toMatrix' *ᵥ
      (nativeSourceIdealRecordedWord S κ L A B c.anchor c.axes c.reference r q label (before *ᵥ ψ))
  let value (r : Record) (label : Label) (v : Second) (q : IdealTwirlCoins) :=
    Finsupp.single (log r label v) (Matrix.vecMulVec (ket r label v q) (star (ket r label v q)))
  have hRaw := nativeSourceIdealFixedRawCall_density k S κ L first next choose history hIdeal before ρ
  refine hRaw.trans ((Finset.sum_congr rfl fun label _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun v _ => ?_).trans (sourceFixedIdealDraw_sum pack w value))
  let call := nativeSourceIdealFixedRawCall S κ L A B c hIdeal label r before v
  let post : Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ →ₗ[ℝ]
      NativeSourcePublicState n (k+1) := Finsupp.lsingle (log r label v)
  have hTwirl := nativeSourceIdealFixedRawCall_cipherTwirlDensity S κ L A B c hIdeal r label v before ψ
  have hMap : post (krausApply call.original ρ) =
      post (∑ q : IdealTwirlCoins, w • Matrix.vecMulVec (ket r label v q) (star (ket r label v q))) :=
    congrArg post hTwirl
  simpa only [map_sum,map_smul,Finsupp.lsingle_apply,post,value] using hMap

end QSampVerif.HNTest.NativeLabel
