import Theorems.Lem_QSampVerif_NativeSourceIdealFixedSlotDensity
import Theorems.Lem_QSampVerif_NativeSourceIdealClockCall
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeMarkedSecondLinear nativeSourceOriginalPacket nativeSourceIdealDrawAverage

theorem nativeSourceIdealProjectedRows {n k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (log : U × Qubits 9 × V → List NativeSourcePublicRecord)
    (ket : U × Qubits 9 × V → QState (nativeSourceWidth n k)) :
    nativeSourceLabelDensity n k (∑ u : U, ∑ l : Qubits 9, ∑ v : V,
      Finsupp.single (log (u,l,v)) (Matrix.vecMulVec (ket (u,l,v)) (star (ket (u,l,v))))) =
      ∑ r : U × Qubits 9 × V,
        Finsupp.single (nativeSourceLabels (log r)) (Matrix.vecMulVec (ket r) (star (ket r))) := by
  simp only [map_sum,nativeSourceLabelDensity_single,Fintype.sum_prod_type]

theorem nativeSourceIdealRawRecord_label {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (c : NativeSourceChoice) (r : SourceRecord S κ L first) (label : Qubits 9) (raw : Str)
    (history : List NativeSourcePublicRecord) :
    nativeSourceLabels (history ++ [nativeSourceIdealFixedRawRecord S κ L first c label r raw]) =
      nativeSourceLabels history ++ [label] := by
  let packet := nativeSourceOriginalPacket S κ L first c.reference r
  exact nativeSourceLabels_append history packet.1 (tup [packet.2,raw]) label

private theorem sourceIdealProjectedLocalCall {n k l tape : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (T : NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n l) tape)
    (e : (U × Qubits 9 × V) ≃ T.call.Report) (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k))
    (log : U × Qubits 9 × V → List NativeSourcePublicRecord)
    (ket : U × Qubits 9 × V → QState (nativeSourceWidth n l))
    (hKey : ∀ r, nativeSourceLabels (log r) = labels ++ [T.label (T.call.record (e r))])
    (hKet : ∀ r, ket r = T.call.ket (e r) ψ) :
    nativeSourceLabelDensity n l (∑ u : U, ∑ v : Qubits 9, ∑ b : V,
      Finsupp.single (log (u,v,b)) (Matrix.vecMulVec (ket (u,v,b)) (star (ket (u,v,b))))) =
      T.labelStep (Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))) := by
  let write (h : List (Qubits 9)) (r : T.call.Report) := h++[T.label (T.call.record r)]
  have hRaw := T.call.publicDensityStep_single e write labels ψ
  exact (nativeSourceIdealProjectedRows log ket).trans ((Finset.sum_congr rfl (fun r _ =>
    congrArg₂ (fun h ket => Finsupp.single h (Matrix.vecMulVec ket (star ket))) (hKey r) (hKet r))).trans hRaw.symm)

private theorem sourceIdealFixedDensity_labelStep {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins)
    (T : NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ T.call.Report)
    (hLabel : ∀ u v b, T.label (T.call.record (e (u,v,b))) = v)
    (hKet : ∀ u v b, T.call.ket (e (u,v,b)) ψ =
      (nativeMarkedSecondLinear next c.anchor [] b).toMatrix' *ᵥ
        (nativeSourceIdealRecordedWord S κ L first next c.anchor c.axes c.reference (a.1,a.2,u) q v ψ)) :
    nativeSourceLabelDensity n (k+1) (nativeSourceIdealFixedDensity k S κ L first next c history ψ a q) =
      T.labelStep (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))) := by
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let labels := nativeSourceLabels history
  let log (r : R) := history ++ [nativeSourceIdealFixedRawRecord S κ L first c r.2.1 (a.1,a.2,r.1) (List.ofFn r.2.2)]
  let before (r : R) := nativeSourceIdealRecordedWord S κ L first next c.anchor c.axes c.reference (a.1,a.2,r.1) q r.2.1 ψ
  let reserve (r : R) := nativeMarkedSecondLinear next c.anchor [] r.2.2
  let ket (r : R) : QState (nativeSourceWidth n (k+1)) := (reserve r).toMatrix' *ᵥ before r
  have hKetAt (r : R) : ket r = T.call.ket (e r) ψ :=
    (hKet r.1 r.2.1 r.2.2).symm
  have hKey (r : R) : nativeSourceLabels (log r) = labels ++ [T.label (T.call.record (e r))] :=
    (nativeSourceIdealRawRecord_label S κ L first c (a.1,a.2,r.1) r.2.1 (List.ofFn r.2.2) history).trans
      (congrArg (fun v => labels++[v]) (hLabel r.1 r.2.1 r.2.2)).symm
  exact sourceIdealProjectedLocalCall T e labels ψ log ket hKey hKetAt

private theorem sourcePreparationSecond_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (anchor : Fin 9)
    (x : NativeSourceKetHistory n k) :
    let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
    let B := nativeRetainedSecondTransform k (next k) anchor
    let A := nativeSourcePublicTransform S κ L first next choose k
    nativeSourceKetDensity n (k+1) (nativeSourceSecondKetStep k (next k) anchor (K x)) =
      B (A (nativeSourceKetDensity n k x)) := by
  intro K B A
  exact (nativeSourceKetDensity_second k (next k) anchor (K x)).trans
    (congrArg B (nativeSourceKetDensity_preparation k S κ L first next choose x))

private theorem sourceProjectedKetDensity {n k : ℕ} (x : NativeSourceKetHistory n k) (ρ : NativeSourcePublicState n k)
    (h : nativeSourceKetDensity n k x = ρ) :
    nativeSourceLabelKetDensity n k x = nativeSourceLabelDensity n k ρ :=
  (nativeSourceLabelKetDensity_eq n k x).trans (congrArg (nativeSourceLabelDensity n k) h)

private theorem sourcePreparationSecond_pureDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (anchor : Fin 9)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let K := nativeSourcePreparationKetStep (n := n) k S κ L (first k) (next k) (choose k)
    let initial : NativeSourceKetHistory n k := Finsupp.single (history,ψ) 1
    let x := nativeSourceSecondKetStep (n := n) k (next k) anchor (K initial)
    let density (ρ : NativeSourcePublicState n k) := nativeRetainedSecondTransform (n := n) k (next k) anchor
      (nativeSourcePublicTransform (n := n) S κ L first next choose k ρ)
    nativeSourceKetDensity n (k+1) x = density (nativeSourceRecordDyad (n := n) (k := k) history ψ) := by
  intro K initial x density
  have hInput : nativeSourceKetDensity n k initial = nativeSourceRecordDyad (n := n) (k := k) history ψ := by
    simp only [initial,nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul,nativeSourceRecordDyad]
  have hKet : nativeSourceKetDensity n (k+1) x = density (nativeSourceKetDensity n k initial) :=
    sourcePreparationSecond_density (n := n) k S κ L first next choose anchor initial
  exact hKet.trans (congrArg density hInput)

private theorem sourceIdealPreparation_projectedDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j)) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) (hIdeal : (choose k history).ideal = true)
    (c : NativeSourceChoice) (hChoice : choose k history = c) :
    let K := nativeSourcePreparationKetStep (n := n) k S κ L (first k) (next k) (choose k)
    let initial : NativeSourceKetHistory n k := Finsupp.single (history,ψ) 1
    let x := nativeSourceSecondKetStep (n := n) k (next k) c.anchor (K initial)
    let ρ := nativeSourceIdealDrawAverage (n := n) k S κ L (first k) (next k) c history ψ
    nativeSourceLabelKetDensity n (k+1) x = nativeSourceLabelDensity n (k+1) ρ := by
  intro K initial x ρ
  let raw (c' : NativeSourceChoice) := nativeRetainedSecondTransform (n := n) k (next k) c'.anchor
    (nativeSourcePublicTransform (n := n) S κ L first next choose k (nativeSourceRecordDyad (n := n) (k := k) history ψ))
  let normalized (c' : NativeSourceChoice) := nativeSourceIdealDrawAverage (n := n) k S κ L (first k) (next k) c' history ψ
  have hKet : nativeSourceKetDensity n (k+1) x = raw c :=
    sourcePreparationSecond_pureDensity (n := n) k S κ L first next choose c.anchor history ψ
  have hWindow : raw (choose k history) = normalized (choose k history) :=
    MarkedSourcePrepass.nativeSourceIdealWindow_fixedDensity (n := n) k S κ L first next choose history hIdeal ψ
  have hDensity := hKet.trans ((congrArg raw hChoice).symm.trans (hWindow.trans (congrArg normalized hChoice)))
  exact sourceProjectedKetDensity (n := n) (k := k+1) x ρ hDensity

/-- The complete original ideal preparation and reserved raw reply give
exactly the label density of the independently compiled fixed draws. -/
theorem nativeSourceIdealClockCall_ofProjectedDraws {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j)) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) (hIdeal : (choose k history).ideal = true)
    (T : NativeSourceRetainedAdvice S κ L (.inl false) →
      NativeSourceLabelState n k →ₗ[ℝ] NativeSourceLabelState n (k+1)) :
    let c := choose k history
    (∀ a q, nativeSourceLabelDensity n (k+1) (nativeSourceIdealFixedDensity k S κ L (first k) (next k) c history ψ a q) =
      T (a,q) (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ)))) →
    let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k (next k) c.anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ p : NativeSourceRetainedAdvice S κ L (.inl false),
        nativeSourceRetainedAdviceWeight S κ L (.inl false) • T p x := by
  intro c hDraw K x
  refine (sourceIdealPreparation_projectedDensity k S κ L first next choose history ψ hIdeal c rfl).trans ?_
  let A := RSPAttemptCipherCoins S κ L
  let w := nativeSourceRetainedAdviceWeight S κ L (.inl false)
  let value (p : A × IdealTwirlCoins) := w • T p x
  let pack : NativeSourceRetainedAdvice S κ L (.inl false) ≃ (A × IdealTwirlCoins) := Equiv.refl _
  unfold nativeSourceIdealDrawAverage
  simp only [map_sum,map_smul]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => congrArg (w • ·)
    (hDraw a q)).trans ?_
  exact (Fintype.sum_prod_type value).symm.trans (pack.sum_comp value).symm

/-- The complete original ideal preparation and reserved raw reply give
exactly the label density of the independently compiled fixed draws. -/
theorem nativeSourceIdealClockCall_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j)) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) (hIdeal : (choose k history).ideal = true)
    (U : RSPAttemptCipherCoins S κ L → IdealTwirlCoins →
      NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a q, (Qubits (first k).outW.length × Qubits 9 × Qubits (next k).outW.length) ≃ (U a q).call.Report) :
    let c := choose k history
    (∀ a q u v b, (U a q).label ((U a q).call.record (e a q (u,v,b))) = v) →
    (∀ a q u v b, (U a q).call.ket (e a q (u,v,b)) ψ =
      (nativeMarkedSecondLinear (next k) c.anchor [] b).toMatrix' *ᵥ
        (nativeSourceIdealRecordedWord S κ L (first k) (next k) c.anchor c.axes c.reference (a.1,a.2,u) q v ψ)) →
    let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k (next k) c.anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ p : NativeSourceRetainedAdvice S κ L (.inl false),
        nativeSourceRetainedAdviceWeight S κ L (.inl false) • (U p.1 p.2).labelStep x := by
  intro c hLabel hKet K x
  exact nativeSourceIdealClockCall_ofProjectedDraws k S κ L first next choose history ψ hIdeal (fun p => (U p.1 p.2).labelStep)
    (fun a q => sourceIdealFixedDensity_labelStep k S κ L (first k) (next k) c history ψ a q (U a q) (e a q) (hLabel a q) (hKet a q))

end QSampVerif.HNTest.NativeLabel
