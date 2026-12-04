import Theorems.Lem_QSampVerif_NativeSourceIdealClockCall
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private theorem sourceRawReport_reindex
    {A Coin First Label Second Z : Type*} [Fintype A] [Fintype Coin] [Fintype First] [Fintype Label] [Fintype Second]
    [AddCommMonoid Z] (pack : Coin × First ≃ A) (f : A → Label → Second → Z) :
    (∑ v : Label, ∑ a : A, ∑ b : Second, f a v b) =
      ∑ c : Coin, ∑ r : First × Label × Second, f (pack (c,r.1)) r.2.1 r.2.2 := by
  calc
    _ = ∑ a : A, ∑ v : Label, ∑ b : Second, f a v b := Finset.sum_comm
    _ = ∑ a : Coin × First, ∑ v : Label, ∑ b : Second, f (pack a) v b := (pack.sum_comp _).symm
    _ = ∑ c : Coin, ∑ u : First, ∑ v : Label, ∑ b : Second, f (pack (c,u)) v b := Fintype.sum_prod_type _
    _ = _ := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hOuter := Fintype.sum_prod_type (fun p : First × Label × Second => f (pack (c,p.1)) p.2.1 p.2.2)
      refine Eq.trans ?_ hOuter.symm
      exact Finset.sum_congr rfl fun u _ =>
        (Fintype.sum_prod_type (fun p : Label × Second => f (pack (c,u)) p.1 p.2)).symm

/-- Reindex the original ideal instrument by its fixed cipher and
twirl advice, preserving both raw replies and the prepared label. -/
theorem nativeSourceIdealReportDensity {A Coin First Q : Type*} [Fintype A] [Fintype Coin] [Fintype First] [Fintype Q]
    {m tape : ℕ} (T : NativeSourceReservedBranches m (Qubits 9 × (A ⊕ Q × A)))
    (next : RoundStep m) (anchor : Fin 9) (label : List (Qubits 9)) (ψ : QState m) (weight : ℝ)
    (pack : Coin × First ≃ A)
    (U : Coin → Q → NativeSourceLoggedCall m (regularTagWidth m) tape)
    (report : ∀ c q, (First × Qubits 9 × Qubits next.outW.length) ≃ (U c q).call.Report)
    (hLabel : ∀ v r, (T.record (v,r)).2.2 = v) (hZero : ∀ v a, T.state (v,.inl a) = 0)
    (hReport : ∀ c q u v b, (U c q).label ((U c q).call.record (report c q (u,v,b))) = v)
    (hDyad : ∀ c q u v b,
      let φ := nativeMarkedSecondLinear next anchor [] b (T.state (v,.inr (q,pack (c,u))))
      let χ := (U c q).call.ket (report c q (u,v,b)) ψ
      Matrix.vecMulVec φ (star φ) = weight • Matrix.vecMulVec χ (star χ)) :
    T.density Finset.univ next anchor label =
      ∑ q : Q, ∑ c : Coin,
        weight • (U c q).labelStep (Finsupp.single label (Matrix.vecMulVec ψ (star ψ))) := by
  let B := Qubits next.outW.length
  let R := First × Qubits 9 × B
  let D := List (Qubits 9) →₀ Matrix (Qubits (regularTagWidth m)) (Qubits (regularTagWidth m)) ℂ
  let row (v : Qubits 9) (a : A ⊕ Q × A) : D :=
    ∑ b : B,
      let φ := nativeMarkedSecondLinear next anchor [] b (T.state (v,a))
      Finsupp.single (label++[(T.record (v,a)).2.2]) (Matrix.vecMulVec φ (star φ))
  let ket (q : Q) (a : A) (v : Qubits 9) (b : B) :=
    nativeMarkedSecondLinear next anchor [] b (T.state (v,.inr (q,a)))
  let term (q : Q) (a : A) (v : Qubits 9) (b : B) : D :=
    let φ := ket q a v b
    Finsupp.single (label++[v]) (Matrix.vecMulVec φ (star φ))
  have hRow (v : Qubits 9) : (∑ a, row v a) = ∑ q : Q, ∑ a : A, ∑ b : B, term q a v b := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    have hNone (a : A) : row v (.inl a) = 0 := by
      simp only [row,hZero,map_zero,star_zero,Matrix.vecMulVec_zero,Finsupp.single_zero,Finset.sum_const_zero]
    simp only [hNone,Finset.sum_const_zero,zero_add]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by simp only [term,ket,hLabel]
  have hReindex (q : Q) :
      (∑ v : Qubits 9, ∑ a : A, ∑ b : B, term q a v b) =
        ∑ c : Coin, ∑ r : R, term q (pack (c,r.1)) r.2.1 r.2.2 :=
    sourceRawReport_reindex pack (term q)
  calc
    _ = ∑ v : Qubits 9, ∑ a, row v a := Fintype.sum_prod_type _
    _ = ∑ v : Qubits 9, ∑ q : Q, ∑ a : A, ∑ b : B, term q a v b :=
      Finset.sum_congr rfl fun v _ => hRow v
    _ = ∑ q : Q, ∑ v : Qubits 9, ∑ a : A, ∑ b : B, term q a v b := Finset.sum_comm
    _ = ∑ q : Q, ∑ c : Coin, ∑ r : R, term q (pack (c,r.1)) r.2.1 r.2.2 :=
      Finset.sum_congr rfl fun q _ => hReindex q
    _ = _ := by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => ?_
      let stage := U c q
      let write (h : List (Qubits 9)) (r : stage.call.Report) := h++[stage.label (stage.call.record r)]
      let key (r : R) := label++[r.2.1]
      let output (r : R) := ket q (pack (c,r.1)) r.2.1 r.2.2
      have hKey (r : R) : key r = write label (report c q r) :=
        congrArg (fun v => label++[v]) (hReport c q r.1 r.2.1 r.2.2).symm
      have hDensity (r : R) :
          Matrix.vecMulVec (output r) (star (output r)) = weight •
            Matrix.vecMulVec (stage.call.ket (report c q r) ψ) (star (stage.call.ket (report c q r) ψ)) :=
        hDyad c q r.1 r.2.1 r.2.2
      have h := stage.call.publicDensityStep_weighted (Log := List (Qubits 9)) (R := R)
        (report c q) write label ψ weight key output hKey hDensity
      exact h


end QSampVerif.HNTest.NativeLabel
