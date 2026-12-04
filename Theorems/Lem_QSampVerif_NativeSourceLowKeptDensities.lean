import Theorems.Lem_QSampVerif_NativeSourceLowWindowBranches

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

attribute [local irreducible] nativeSourcePublicTransform nativeRetainedSecondTransform nativeCompleteSourceCall
  nativeSourceIdealFixedRawCall NativeSourceFixedIdealCall.original nativeSourceMarkedSidePacketKraus

private theorem nativeSourcePacketSubtype_sum {A B : Type*} [AddCommMonoid B]
    (s : Finset A) (g : A → B) : (∑ a : ↥s, g a.val) = ∑ a ∈ s, g a := by
  classical
  exact Finset.sum_coe_sort s g

private theorem nativeSourceLowKeptTriple_sum {A B C M : Type*}
    [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M] (f : A × B × C → M) :
    (∑ p : A × B × C, f p) = ∑ a : A, ∑ b : B, ∑ c : C, f (a,b,c) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact Fintype.sum_prod_type (fun bc : B × C => f (a,bc))

private theorem nativeSourceLowKeptIdealSum {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (hIdeal : (choose k history).ideal = true)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
    (f : (Qubits 9 × SourceRecord S κ L (first k) × Qubits (next k).outW.length) → NativeSourcePublicState n (k+1))
    (hF : ∀ v r second, let c := choose k history
      f (v,r,second) = Finsupp.single (history ++ [nativeSourceIdealFixedRawRecord S κ L (first k) c v r (List.ofFn second)])
        (krausApply (nativeSourceIdealFixedRawCall S κ L (first k) (next k) c hIdeal v r before second).original ρ)) :
    let c := choose k history
    nativeRetainedSecondTransform k (next k) c.anchor
        (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ p : Qubits 9 × SourceRecord S κ L (first k) × Qubits (next k).outW.length, f p := by
  intro c
  have h := nativeSourceIdealFixedRawCall_density (n := n) k S κ L first next choose history hIdeal before ρ
  refine h.trans ((nativeSourceLowKeptTriple_sum f).trans ?_).symm
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro second _
  exact hF v r second

theorem nativeSourceLowKeptIdeal_emit {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (right : Bool)
    (history : List NativeSourcePublicRecord) (before ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (v : Qubits 9) (r : SourceRecord S κ L first) (second : Qubits next.outW.length) :
    let q := nativeSourceLowKeptBranch S κ L first next c c.anchor none right history before (.inl (v,r,second))
    let ideal : NativeSourceChoice := { c with ideal := true }
    Finsupp.single q.record (q.density none ρ) =
      Finsupp.single (history ++ [nativeSourceIdealFixedRawRecord S κ L first ideal v r (List.ofFn second)])
        (krausApply (nativeSourceIdealFixedRawCall S κ L first next ideal rfl v r before second).original ρ) := by
  intro q ideal
  simp only [q,ideal,nativeSourceLowKeptBranch,NativeSourceLowKeptBranch.density,if_true]

private theorem nativeSourceIdealChoice_same (c : NativeSourceChoice) (h : c.ideal = true) :
    { c with ideal := true } = c := by
  cases c
  cases h
  rfl

private theorem nativeSourceIdealChoice_congr {Y : Type*} {c d : NativeSourceChoice}
    (output : (u : NativeSourceChoice) → u.ideal = true → Y) (hc : c.ideal = true) (hd : d.ideal = true)
    (h : c = d) : output c hc = output d hd := by
  cases h
  rfl

theorem nativeSourceLowKeptNone_density {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (history : List NativeSourcePublicRecord) (hIdeal : (choose k history).ideal = true)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose k history
    nativeRetainedSecondTransform k (next k) c.anchor
      (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (before * ρ * beforeᴴ))) =
    ∑ raw : Qubits 9 × SourceRecord S κ L (first k) × Qubits (next k).outW.length,
      let q := nativeSourceLowKeptBranch S κ L (first k) (next k) c c.anchor none right history before (.inl raw)
      Finsupp.single q.record (q.density none ρ) := by
  intro c
  let value (raw : Qubits 9 × SourceRecord S κ L (first k) × Qubits (next k).outW.length) : NativeSourcePublicState n (k+1) :=
    let q := nativeSourceLowKeptBranch S κ L (first k) (next k) c c.anchor none right history before (.inl raw)
    Finsupp.single q.record (q.density none ρ)
  have hPoint (v : Qubits 9) (r : SourceRecord S κ L (first k)) (second : Qubits (next k).outW.length) :
      value (v,r,second) = Finsupp.single (history ++ [nativeSourceIdealFixedRawRecord S κ L (first k) c v r (List.ofFn second)])
        (krausApply (nativeSourceIdealFixedRawCall S κ L (first k) (next k) c hIdeal v r before second).original ρ) := by
    have h := nativeSourceLowKeptIdeal_emit S κ L (first k) (next k) c right history before ρ v r second
    let output (x : NativeSourceChoice) (hx : x.ideal = true) :=
      Finsupp.single (history ++ [nativeSourceIdealFixedRawRecord S κ L (first k) x v r (List.ofFn second)])
        (krausApply (nativeSourceIdealFixedRawCall S κ L (first k) (next k) x hx v r before second).original ρ)
    have hc : {c with ideal := true} = c := nativeSourceIdealChoice_same c hIdeal
    have hOut : output {c with ideal := true} rfl = output c hIdeal :=
      nativeSourceIdealChoice_congr output rfl hIdeal hc
    exact h.trans hOut
  exact nativeSourceLowKeptIdealSum (n := n) k S κ L first next choose history hIdeal before ρ value hPoint

theorem nativeSourceLowKeptSome_density {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose k history
    nativeRetainedSecondTransform k (next k) c.anchor
      (nativeSourceMarkedSideFirstDensity k S κ L (first k) (next k) (choose k) f right (Finsupp.single history (before * ρ * beforeᴴ))) =
    ∑ raw : ↥(nativeSourceQuestionSupport S κ L (first k) c.reference) × Qubits (next k).outW.length,
      let q := nativeSourceLowKeptBranch S κ L (first k) (next k) c c.anchor (some f) right history before (.inr raw)
      Finsupp.single q.record (q.density (some f) ρ) := by
  intro c
  let value (r : NativeSourcePublicRecord) (second : Qubits (next k).outW.length) : NativeSourcePublicState n (k+1) :=
    Finsupp.single (history ++ [(r.1,tup [r.2.1,List.ofFn second],r.2.2)])
      (krausApply (fun s => (nativeMarkedSecondLinear (next k) c.anchor [] second).toMatrix' *
        nativeSourceMarkedSidePacketKraus S κ L (first k) (next k) c f right r s * before) ρ)
  let support := nativeSourceQuestionSupport S κ L (first k) c.reference
  have hReindex : (∑ p : ↥support × Qubits (next k).outW.length, value p.1.val p.2) =
      ∑ r ∈ support, ∑ second : Qubits (next k).outW.length, value r second :=
    (Fintype.sum_prod_type (fun p : ↥support × Qubits (next k).outW.length => value p.1.val p.2)).trans
      (nativeSourcePacketSubtype_sum support (fun r => ∑ second, value r second))
  have hValue := nativeSourceMarkedSideFixedRawCall_density (n := n) k S κ L (first k) (next k)
    c.anchor (choose k) f right history before ρ
  exact hValue.trans hReindex.symm

end QSampVerif.HNTest.NativeLabel
