import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentRosterReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentHistory

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical MatrixOrder ComplexOrder

noncomputable section

/-- One complete original raw-and-Pauli history over width-varying
native cuts. The two coordinates are both actual physical refinements. -/
abbrev mbqcOriginalCoherentCipherHistory (R : ℕ → Type) (m : ℕ → ℕ) (k h : ℕ) :=
  MBQCOriginalCopyChoices (fun j => R j × (NativeMeasuredWord (m j) × NativeMeasuredWord (m j))) k h

/-- Replay a fixed Fourier choice along every original ciphertext
refinement of the exact graph clock. -/
def mbqcOriginalCoherentCipherHistory.run {X : ℕ → Type*} {R : ℕ → Type} (m : ℕ → ℕ)
    (next : ∀ j, X j → R j → NativeMeasuredWord (m j) × NativeMeasuredWord (m j) → Bool → X (j+1)) :
    (k h : ℕ) → mbqcOriginalCoherentCipherHistory R m k h →
      MBQCOriginalCopyChoices (fun _ => Bool) k h → X k → X (physicalReadPathEnd k h)
  | _,0,_,_,u => u
  | k,h+1,((raw,q),tail),(b,bs),u =>
    run m next (k+1) h tail bs (next k u raw q b)

/-- At fixed Fourier choices, all original ciphertext refinements have
one common input reference. Their total reference mass is exact and
preserves the mass of the backwards reference itself. -/
theorem mbqcOriginalCoherentCipherHistory_pull_reference {A X : ℕ → Type*} {R : ℕ → Type}
    [∀ j, Fintype (A j)] [∀ j, Fintype (R j)] {Out : Type*} [Fintype Out]
    (m : ℕ → ℕ) (cipher : ∀ j, X j → Matrix Out (A j) ℂ)
    (next : ∀ j, X j → R j → NativeMeasuredWord (m j) × NativeMeasuredWord (m j) → Bool → X (j+1))
    (k h : ℕ)
    (pull : ∀ j, Matrix (A (j+1)) (A (j+1)) ℂ → Matrix (A j) (A j) ℂ)
    (hPull : ∀ j, k ≤ j → j < k+h → ∀ (Ω : Matrix (A (j+1)) (A (j+1)) ℂ), Ω.PosSemidef →
      (pull j Ω).PosSemidef ∧ (pull j Ω).trace = Ω.trace)
    (hNext : ∀ j, k ≤ j → j < k+h → ∀ u b Ω,
      (∑ raw : R j, ∑ q : NativeMeasuredWord (m j) × NativeMeasuredWord (m j),
        refMass Ω (cipher (j+1) (next j u raw q b))) = refMass (pull j Ω) (cipher j u))
    (Ω : Matrix (A (physicalReadPathEnd k h)) (A (physicalReadPathEnd k h)) ℂ) (hΩ : Ω.PosSemidef) :
    ∃ start : Matrix (A k) (A k) ℂ, start.PosSemidef ∧ start.trace = Ω.trace ∧
      ∀ (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : X k),
      (∑ p : mbqcOriginalCoherentCipherHistory R m k h,
        refMass Ω (cipher _ (p.run m next k h b u))) = refMass start (cipher k u) := by
  induction h generalizing k with
  | zero =>
    refine ⟨Ω,hΩ,rfl,?_⟩
    intro b u
    change (∑ _ : Unit, refMass Ω (cipher k u)) = _
    exact Fintype.sum_unique _
  | succ h ih =>
    obtain ⟨prior,hPos,hTrace,hEarlier⟩ := ih (k+1)
      (fun j hj hJ => hPull j (by omega) (by omega)) (fun j hj hJ => hNext j (by omega) (by omega)) Ω hΩ
    obtain ⟨hStartPos,hStartTrace⟩ := hPull k le_rfl (by omega) prior hPos
    refine ⟨pull k prior,hStartPos,hStartTrace.trans hTrace,?_⟩
    rintro ⟨b,bs⟩ u
    let Q := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)
    let Tail := mbqcOriginalCoherentCipherHistory R m (k+1) h
    let eval (front : R k × Q) (tail : Tail) := refMass Ω
      (cipher _ (tail.run m next (k+1) h bs (next k u front.1 front.2 b)))
    change (∑ p : (R k × Q) × Tail, eval p.1 p.2) = _
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    calc
      _ = ∑ raw : R k, ∑ q : Q, refMass prior (cipher (k+1) (next k u raw q b)) := by
        apply Finset.sum_congr rfl
        intro raw _
        apply Finset.sum_congr rfl
        intro q _
        change (∑ p : Tail, refMass Ω (cipher (physicalReadPathEnd (k+1) h)
          (p.run m next (k+1) h bs (next k u raw q b)))) = _
        exact hEarlier bs (next k u raw q b)
      _ = _ := hNext k le_rfl (by omega) u b prior

end

end QSampVerif
