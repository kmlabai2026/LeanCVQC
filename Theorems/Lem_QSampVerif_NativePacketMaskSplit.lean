import Theorems.Lem_QSampVerif_NativePacketPauliSuffix

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection NativeFixedTranscript
open scoped Matrix Classical

/-- Split the original tape at the indicated absolute read boundary. -/
def splitFutureUseMasks (m : ℕ → ℕ) (k : ℕ) :
    (a b : ℕ) → FutureUseMasks m k (a+b) ≃ FutureUseMasks m k a × FutureUseMasks m (k+a) b
  | 0,b => (Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))).trans {
      toFun := fun x => ((),x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨(),_⟩ => rfl }
  | a+1,b =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    (Equiv.cast (congrArg (FutureUseMasks m k) length)).trans
      ((((Equiv.refl _).prodCongr (splitFutureUseMasks m (k+1) a b)).trans (Equiv.prodAssoc _ _ _).symm).trans
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start))))

private theorem physicalSuffix_lengthCast {n k a b : ℕ} {m : ℕ → ℕ}
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (select : ∀ j, Qubits (step j).outW.length → NativeMeasuredWord (m j))
    (accept : ∀ j, Finset (NativeMeasuredWord (m j))) (e : a = b) (p : FutureUseMasks m k a) :
    nativePacketPhysicalSuffix m step msg raw select accept k b (Equiv.cast (congrArg (FutureUseMasks m k) e) p) =
      nativePacketPhysicalSuffix m step msg raw select accept k a p := by
  cases e
  rfl

private theorem physicalSuffix_startCast {n k j h : ℕ} {m : ℕ → ℕ}
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ i, Qubits (step i).outW.length)
    (select : ∀ i, Qubits (step i).outW.length → NativeMeasuredWord (m i))
    (accept : ∀ i, Finset (NativeMeasuredWord (m i))) (e : k = j) (p : FutureUseMasks m k h) :
    nativePacketPhysicalSuffix m step msg raw select accept j h
      (Equiv.cast (congrArg (fun i => FutureUseMasks m i h) e) p) =
    nativePacketPhysicalSuffix m step msg raw select accept k h p := by
  cases e
  rfl

/-- The complete native accepted Kraus map splits at a chronological
boundary without dropping any original raw response or private test. -/
theorem nativePacketPhysicalSuffix_split {n : ℕ} {m : ℕ → ℕ}
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ i, Qubits (step i).outW.length)
    (select : ∀ i, Qubits (step i).outW.length → NativeMeasuredWord (m i))
    (accept : ∀ i, Finset (NativeMeasuredWord (m i))) (k a b : ℕ) (p : FutureUseMasks m k (a+b)) :
    let r := splitFutureUseMasks m k a b p
    nativePacketPhysicalSuffix m step msg raw select accept k (a+b) p =
      (nativePacketPhysicalSuffix m step msg raw select accept (k+a) b r.2).comp
        (nativePacketPhysicalSuffix m step msg raw select accept k a r.1) := by
  induction a generalizing k with
  | zero =>
    let q := (Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))) p
    have h := physicalSuffix_lengthCast step msg raw select accept (Nat.zero_add b) p
    change nativePacketPhysicalSuffix m step msg raw select accept k (0+b) p =
      (nativePacketPhysicalSuffix m step msg raw select accept k b q).comp LinearMap.id
    rw [LinearMap.comp_id]
    exact h.symm
  | succ a ih =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    let t := (Equiv.cast (congrArg (FutureUseMasks m k) length)) p
    let tail := splitFutureUseMasks m (k+1) a b t.2
    let q := (Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start)) tail.2
    let phys := nativePacketPhysicalSuffix m step msg raw select accept
    let A := physicalConjugation (answerOperator (step k) (msg k) (raw k))
    let good := select k (raw k)+t.1.1 ∈ accept k
    refine (physicalSuffix_lengthCast step msg raw select accept length p).symm.trans ?_
    change (if good then (phys (k+1) (a+b) t.2).comp A else 0) =
      (phys (k+(a+1)) b q).comp (if good then (phys (k+1) a tail.1).comp A else 0)
    have hStart : phys (k+(a+1)) b q = phys (k+1+a) b tail.2 :=
      physicalSuffix_startCast step msg raw select accept start tail.2
    rw [hStart]
    by_cases h : good
    · simp only [if_pos h]
      change (phys (k+1) (a+b) t.2).comp A =
        (phys (k+1+a) b tail.2).comp ((phys (k+1) a tail.1).comp A)
      exact (congrArg (fun L => L.comp A) (ih (k+1) t.2)).trans (LinearMap.comp_assoc _ _ _)
    · simp only [if_neg h,LinearMap.comp_zero]

end QSampVerif.NativeFixedTranscript
