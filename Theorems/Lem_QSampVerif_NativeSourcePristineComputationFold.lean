import Theorems.Lem_QSampVerif_NativeSourcePristineLowParts
import Theorems.Lem_QSampVerif_NativeSourcePristineComputationCells

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- The literal original private-tag fold can average the first
computation answers last. Each inner sum uses one original retained
raw background, tag record, and unretained tail. -/
theorem nativeSourcePristineLowFold_computationLast {r N : ℕ} [NeZero r]
    {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (f : ∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B),
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let Comp := NativeSourcePristineSite r marks → Bool
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked checked f =
      w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail, ∑ comp : Comp,
        let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
          family hMarked raw tail other unchecked checked comp
        have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
          have h := hRequest ((nativeSourceExactTagTicketSplit e).symm
            ((fun v => ((nativeSourcePristineLabelEquiv r marks).symm ((checked,unchecked),comp) v).1),other))
          change sourceRequestPrepares p.request = pick at h
          rw [h]
          exact (rspSourceKeepWindows_spec pick (r*r) N).1
        let hKeep := (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen)).ge
        f p hKeep := by
  intro windows order e family hMarked checked f Background Tail Other Unchecked Comp w
  let Cell := (∀ i, Background i) × Other × Comp × Unchecked × Tail
  let cells : Finset Cell := (Finset.univ : Finset (∀ i, Background i)).product
    ((Finset.univ : Finset Other).product ((Finset.univ : Finset Comp).product
      ((Finset.univ : Finset Unchecked).product (Finset.univ : Finset Tail))))
  let pay (raw : ∀ i, Background i) (other : Other) (comp : Comp) (unchecked : Unchecked) (tail : Tail) :=
    let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail other unchecked checked comp
    have hPrep : sourceRequestPrepares p.request = pick := hRequest _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N :=
      (congrArg (fun b => rspKeptIndices b (r*r) N) hPrep).symm ▸ (rspSourceKeepWindows_spec pick (r*r) N).1
    f p (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen).ge)
  change (∑ u ∈ cells, w • pay u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) =
    w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail, ∑ comp : Comp,
      pay raw other comp unchecked tail
  rw [← Finset.smul_sum]
  apply congrArg (w • ·)
  refine (Finset.sum_product _ _ (fun u : Cell => pay u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)).trans ?_
  refine Finset.sum_congr rfl fun raw _ => ?_
  refine (Finset.sum_product _ _ (fun u : Other × Comp × Unchecked × Tail => pay raw u.1 u.2.1 u.2.2.1 u.2.2.2)).trans ?_
  refine Finset.sum_congr rfl fun other _ => ?_
  refine (Finset.sum_product _ _ (fun u : Comp × Unchecked × Tail => pay raw other u.1 u.2.1 u.2.2)).trans ?_
  have hTail (comp : Comp) : (∑ u ∈ (Finset.univ : Finset Unchecked).product (Finset.univ : Finset Tail),
      pay raw other comp u.1 u.2) = ∑ unchecked : Unchecked, ∑ tail : Tail, pay raw other comp unchecked tail :=
    Finset.sum_product _ _ _
  simp only [hTail]
  rw [Finset.sum_comm (f := fun (c : Comp) (u : Unchecked) => ∑ t : Tail, pay raw other c u t)]
  exact Finset.sum_congr rfl fun unchecked _ =>
    Finset.sum_comm (f := fun (c : Comp) (t : Tail) => pay raw other c unchecked t)

/-- The actual first-axis average for the original graph prefix can
be taken in the same fixed raw source cell as the independent pristine
computation replies, with all tag and trailing coordinates outside it. -/
theorem nativeSourcePristineLowFold_axisAndComputationLast {r N : ℕ} [NeZero r]
    {A B : Type*} [Fintype A] [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x axes, sourceRequestPrepares (request x axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (f : A → ∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B),
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let Comp := NativeSourcePristineSite r marks → Bool
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    let aWeight := (Fintype.card A : ℝ)⁻¹
    aWeight • (∑ x : A, nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor (request x)
      (hRequest x) family hMarked checked (f x)) =
      w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
        aWeight • ∑ x : A, ∑ comp : Comp,
          let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor (request x)
            family hMarked raw tail other unchecked checked comp
          have hPrep : sourceRequestPrepares p.request = pick := hRequest x _
          have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
            rw [hPrep]
            exact (rspSourceKeepWindows_spec pick (r*r) N).1
          let hKeep := (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen)).ge
          f x p hKeep := by
  intro windows order e family hMarked checked f Background Tail Other Unchecked Comp w aWeight
  let pay (x : A) (raw : ∀ i, Background i) (other : Other) (unchecked : Unchecked) (tail : Tail) (comp : Comp) :=
    let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor (request x)
      family hMarked raw tail other unchecked checked comp
    have hPrep : sourceRequestPrepares p.request = pick := hRequest x _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
      rw [hPrep]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    f x p (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen).ge)
  have hEach (x : A) : nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor (request x)
      (hRequest x) family hMarked checked (f x) =
      w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail, ∑ comp : Comp,
        pay x raw other unchecked tail comp :=
    nativeSourcePristineLowFold_computationLast P S κ L pick reference marks hLen decode anchor (request x)
      (hRequest x) family hMarked checked (f x)
  simp only [hEach,← Finset.smul_sum]
  rw [smul_comm aWeight w]
  apply congrArg (w • ·)
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun raw _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl fun other _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Finset.sum_comm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
