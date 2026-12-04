import Theorems.Lem_QSampVerif_NativePacketCoherentSuffix

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Pad (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- The chronological physical history has one shared Pauli and an
admitted copied decoded row at each original clock, with one separate
coherent label on each side. -/
def NativeCoherentHistory (m : ℕ → ℕ) (accept : ∀ j, Finset (Word m j)) (B C : Type) : ℕ → ℕ → Type
  | _,0 => Unit
  | k,h+1 => (Pad m k × {d : Word m k // d ∈ accept k} × B × C) × NativeCoherentHistory m accept B C (k+1) h

instance nativeCoherentHistory_fintype (m : ℕ → ℕ) (accept : ∀ j, Finset (Word m j))
    (B C : Type) [Fintype B] [Fintype C] : (k h : ℕ) → Fintype (NativeCoherentHistory m accept B C k h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | k,h+1 => @instFintypeProd (Pad m k × {d : Word m k // d ∈ accept k} × B × C)
      (NativeCoherentHistory m accept B C (k+1) h) inferInstance (nativeCoherentHistory_fintype m accept B C (k+1) h)

/-- The exact paired endpoint along a specified original chronological
history, before applying any final density or output effect. -/
def nativeCoherentHistory_end {L R : ℕ → Type*} {B C : Type}
    (m : ℕ → ℕ) (accept : ∀ j, Finset (Word m j))
    (left : ∀ k, L k → Pad m k → Word m k → B → L (k+1))
    (right : ∀ k, R k → Pad m k → Word m k → C → R (k+1)) :
    (k h : ℕ) → NativeCoherentHistory m accept B C k h → L k → R k →
      L (physicalReadPathEnd k h) × R (physicalReadPathEnd k h)
  | _,0,_,u,v => (u,v)
  | k,h+1,((q,d,b,c),tail),u,v =>
    nativeCoherentHistory_end m accept left right (k+1) h tail (left k u q d.val b) (right k v q d.val c)

/-- The chronological coherent fold is the sum over its complete
original refinement histories, carrying the proper endpoint types and
every pair of independent coherent choices. -/
theorem nativeCoherentFramedSuffix_complete_histories {n : ℕ} {L R : ℕ → Type*}
    {B C : Type} [Fintype B] [Fintype C] (m : ℕ → ℕ) (accept : ∀ j, Finset (Word m j))
    (left : ∀ k, L k → Pad m k → Word m k → B → L (k+1))
    (right : ∀ k, R k → Pad m k → Word m k → C → R (k+1))
    (finish : ∀ k, L k → R k → Den n) (k h : ℕ) (u : L k) (v : R k) :
    nativeCoherentFramedSuffix m accept left right finish k h u v =
      ∑ t : NativeCoherentHistory m accept B C k h,
        let out := nativeCoherentHistory_end m accept left right k h t u v
        finish (physicalReadPathEnd k h) out.1 out.2 := by
  induction h generalizing k with
  | zero =>
    change finish k u v = ∑ _ : Unit, finish k u v
    simp
  | succ h ih =>
    let Tail := NativeCoherentHistory m accept B C (k+1) h
    let result (q : Pad m k) (d : Word m k) (b : B) (c : C) (t : Tail) :=
      let out := nativeCoherentHistory_end m accept left right (k+1) h t (left k u q d b) (right k v q d c)
      finish (physicalReadPathEnd (k+1) h) out.1 out.2
    rw [nativeCoherentFramedSuffix]
    change _ = ∑ t : (Pad m k × {d : Word m k // d ∈ accept k} × B × C) × Tail,
      result t.1.1 t.1.2.1.val t.1.2.2.1 t.1.2.2.2 t.2
    conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    have hAttach := Finset.sum_attach (accept k) (fun d => ∑ b : B, ∑ c : C, ∑ t : Tail, result q d b c t)
    change (∑ d ∈ accept k, ∑ b : B, ∑ c : C,
      nativeCoherentFramedSuffix m accept left right finish (k+1) h (left k u q d b) (right k v q d c)) = _
    simp only [Fintype.sum_prod_type]
    change _ = ∑ d ∈ (accept k).attach, ∑ b : B, ∑ c : C, ∑ t : Tail, result q d.val b c t
    rw [hAttach]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl (fun c _ => ih (k+1) (left k u q d b) (right k v q d c))

end

end QSampVerif.NativeFixedTranscript
