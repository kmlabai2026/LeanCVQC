import Theorems.Lem_QSampVerif_NativeKeptSpectatorAmplitude

set_option autoImplicit false
set_option maxRecDepth 6100
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

abbrev NativeArenaAttemptReport (first second : ℕ) := Qubits first × (Bool × Qubits 9) × Qubits second

def nativeArenaAttemptRead {n m first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m) (x : Qubits m) : NativeArenaAttemptReport first second :=
  (x ∘ read₀, (x (slot (kept n).history), x ∘ slot ∘ (reentry n).answer), x ∘ read₁)

noncomputable def nativeArenaAttemptOutput {n m second : ℕ} (slot : Fin (width n) ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (formatted : Qubits m) (p : Bool × Qubits 9) (v : Qubits second) : Qubits m :=
  Steane.replaceBits read₁ (Steane.replaceBits slot formatted (markedKeptRecord (formatted ∘ slot) p.1 p.2)) v

/-- The arena reads the exact original raw pair, the binary side and
the reconstructed label from a branch's own immutable history. -/
theorem nativeArenaAttemptRead_output {n m first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (hSlot₀ : ∀ j, read₀ j ∉ Set.range slot) (hSlot₁ : ∀ j, read₁ j ∉ Set.range slot)
    (hRaw : ∀ j, read₀ j ∉ Set.range read₁) (formatted : Qubits m)
    (report : NativeArenaAttemptReport first second) (hFirst : formatted ∘ read₀ = report.1) :
    nativeArenaAttemptRead slot read₀ read₁ (nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2) = report := by
  let x := nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2
  have hSlot (j : Fin (width n)) : slot j ∉ Set.range read₁ := fun ⟨u,hu⟩ => hSlot₁ u ⟨j,hu.symm⟩
  have hRead₀ : x ∘ read₀ = report.1 := by
    funext j
    exact (Steane.replaceBits_outside _ _ _ _ (hRaw j)).trans
      ((Steane.replaceBits_outside slot _ _ _ (hSlot₀ j)).trans (congrFun hFirst j))
  have hRead₁ : x ∘ read₁ = report.2.2 := funext (Steane.replaceBits_inside _ _ _)
  have hRecord : x ∘ slot = markedKeptRecord (formatted ∘ slot) report.2.1.1 report.2.1.2 := by
    funext j
    exact (Steane.replaceBits_outside read₁ _ _ _ (hSlot j)).trans (Steane.replaceBits_inside slot _ _ j)
  have hSign : x (slot (kept n).history) = report.2.1.1 :=
    (congrFun hRecord _).trans (markedKeptRecord_sign _ _ _)
  have hLabel : x ∘ slot ∘ (reentry n).answer = report.2.1.2 :=
    (congrArg (fun z => z ∘ (reentry n).answer) hRecord).trans (markedKeptRecord_label _ _ _)
  exact Prod.ext hRead₀ (Prod.ext (Prod.ext hSign hLabel) hRead₁)

theorem nativeArenaAttemptOutput_outside {n m second : ℕ} (slot : Fin (width n) ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (formatted : Qubits m) (p : Bool × Qubits 9) (v : Qubits second) (j : Fin m)
    (hSlot : j ∉ Set.range slot) (hRaw : j ∉ Set.range read₁) :
    nativeArenaAttemptOutput slot read₁ formatted p v j = formatted j :=
  (Steane.replaceBits_outside read₁ _ _ _ hRaw).trans (Steane.replaceBits_outside slot _ _ _ hSlot)

/-- The side against which this attempt is counted is the formatter's
original policy bit throughout extraction and the second reply. -/
theorem nativeArenaAttemptOutput_expectedBad {n m second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (read₁ : Fin second ↪ Fin m) (formatted : Qubits m) (p : Bool × Qubits 9) (v : Qubits second)
    (hRaw : slot (outcome n .expectedBad) ∉ Set.range read₁) :
    nativeArenaAttemptOutput slot read₁ formatted p v (slot (outcome n .expectedBad)) = formatted (slot (outcome n .expectedBad)) := by
  let K := kept n
  let w := outcome n .expectedBad
  have hAnswer : w ∉ Set.range (reentry n).answer := fun ⟨j,hj⟩ => answer_ne_outcome n j .expectedBad hj
  have hData : w ∉ Set.range K.defect.data := K.outcomeOff .expectedBad (by decide)
  have hNe (q : NativeMarkedOutcome.Wire) (hq : q ≠ .expectedBad) : w ≠ K.outcome q :=
    fun h => hq ((K.outcome.injective h).symm)
  calc
    _ = markedKeptRecord (formatted ∘ slot) p.1 p.2 w :=
      (Steane.replaceBits_outside read₁ _ _ _ hRaw).trans (Steane.replaceBits_inside slot _ _ w)
    _ = K.reportedBasis (formatted ∘ slot) p.1 w := Steane.replaceBits_outside _ _ _ _ hAnswer
    _ = _ := K.reportedBasis_off _ _ _ hData (K.historyOffOutcome .expectedBad).symm
      (hNe .failure (by decide)) (hNe .wrong (by decide)) (hNe .abortNow (by decide)) (hNe .abortNext (by decide))

/-- Apart from the current local slot and formatter workspace, only the
two copied raw report banks change in the recorded basis assignment. -/
def nativeArenaAttemptTouched {n m bank first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (work : Fin bank ↪ Fin m) (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m) : Set (Fin m) :=
  Set.range slot ∪ Set.range work ∪ Set.range read₀ ∪ Set.range read₁

theorem nativeArenaAttemptOutput_preserves {n m bank first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (work : Fin bank ↪ Fin m) (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (x formatted : Qubits m) (report : NativeArenaAttemptReport first second)
    (h : ∀ j, j ∉ Set.range work → j ∉ Set.range slot → formatted j = Steane.replaceBits read₀ x report.1 j)
    (j : Fin m) (hj : j ∉ nativeArenaAttemptTouched slot work read₀ read₁) :
    nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2 j = x j := by
  have hSlot : j ∉ Set.range slot := fun h => hj (Or.inl (Or.inl (Or.inl h)))
  have hWork : j ∉ Set.range work := fun h => hj (Or.inl (Or.inl (Or.inr h)))
  have hRaw₀ : j ∉ Set.range read₀ := fun h => hj (Or.inl (Or.inr h))
  have hRaw₁ : j ∉ Set.range read₁ := fun h => hj (Or.inr h)
  exact (nativeArenaAttemptOutput_outside slot read₁ formatted report.2.1 report.2.2 j hSlot hRaw₁).trans
    ((h j hWork hSlot).trans (Steane.replaceBits_outside _ _ _ _ hRaw₀))

theorem nativeArenaAttemptRead_formatted {n m bank first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (work : Fin bank ↪ Fin m) (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (x formatted : Qubits m) (report : NativeArenaAttemptReport first second)
    (h : ∀ j, j ∉ Set.range work → j ∉ Set.range slot → formatted j = Steane.replaceBits read₀ x report.1 j)
    (hWork : ∀ j, read₀ j ∉ Set.range work) (hSlot₀ : ∀ j, read₀ j ∉ Set.range slot)
    (hSlot₁ : ∀ j, read₁ j ∉ Set.range slot) (hRaw : ∀ j, read₀ j ∉ Set.range read₁) :
    nativeArenaAttemptRead slot read₀ read₁ (nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2) = report :=
  nativeArenaAttemptRead_output slot read₀ read₁ hSlot₀ hSlot₁ hRaw formatted report
    (funext fun j => (h _ (hWork j) (hSlot₀ j)).trans (Steane.replaceBits_inside _ _ _ j))

/-- Previous records can be read directly from the ambient basis or
from its fixed spectator assignment. -/
theorem nativeArenaAttemptRead_congr {n k m first second : ℕ} (live : Fin k ↪ Fin m) (slot : Fin (width n) ↪ Fin m)
    (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (hRaw₀ : ∀ j, read₀ j ∉ Set.range live) (hRaw₁ : ∀ j, read₁ j ∉ Set.range live)
    (hSign : slot (kept n).history ∉ Set.range live) (hAnswer : ∀ j, slot ((reentry n).answer j) ∉ Set.range live)
    (x y : Qubits m) (h : ∀ j, j ∉ Set.range live → x j = y j) :
    nativeArenaAttemptRead slot read₀ read₁ x = nativeArenaAttemptRead slot read₀ read₁ y :=
  Prod.ext (funext (fun j => h _ (hRaw₀ j)))
    (Prod.ext (Prod.ext (h _ hSign) (funext (fun j => h _ (hAnswer j)))) (funext (fun j => h _ (hRaw₁ j))))

end QSampVerif.HNTest.NativeLabel
