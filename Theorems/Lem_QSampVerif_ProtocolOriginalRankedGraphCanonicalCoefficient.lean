import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCoefficient
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCanonicalKey

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ
private abbrev Ref (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Source (P : Prover) (r : ℕ) [NeZero r] := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × Ref P.n r) ℂ
private abbrev Raw (P : Prover) (r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth P.n (r*r)) // j ∉ Set.range (nativeSourceLiveCore P.n (r*r))} → Bool)

/-- The exact guarded source comparison on a shared original retained schedule. -/
def OriginalCanonicalGraphCoefficientAgreement {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (pick : ℕ → Bool) (schedule : ℕ) : Prop :=
    let windows := rspSourceKeepWindows pick schedule N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r) (D : Finset (Fin (r*r)))
      (_hD : ∀ i : Fin (r*r), i ∈ D ↔ (family (Fin.cast hFull.symm i)).isSome = true)
      (_hProfile : originalGraphMarkedModeProfile D left = originalGraphMarkedModeProfile D right),
    let hFit : m ≤ (rspKeptIndices pick schedule N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick schedule N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick schedule N m hFit
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    ∀ (active : Finset (Fin m)) (_hActive : ∀ i, i ∈ active ↔ (family (i.castLE hSlots)).isSome = true)
      (decoded : ↥active → Bool) (freshL freshR : ∀ i, NativeSourceLowFreshLabel (family i))
      (copied : Fin (r*r) → Bool) (side : Bool),
    let mode (book : List RSPComputationMode) (j : Fin m) := decide (book.getD j.val .computational = .computational)
    let ticket (book : List RSPComputationMode) (key : Fin m → Key) := originalRSPGraphSeedTickets (mode book) key
    let pass (book : List RSPComputationMode) (key : Fin m → Key) := ∀ j : ↥active, (ticket book key j.val).1.2 = decoded j
    let fill (book : List RSPComputationMode) (key : Fin m → Key) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
      path.withFreshLabels (rspIndexedRequest calibration defect book (originalGraphReticketCoins site (ticket book key) coins)) fresh
    let op (p : NativeSourceLowFixedPath P S κ L windows family) (z : Raw P r I) : Source P r :=
      let matrix := nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied (cast (congrArg (Density P.n) hFull) p.trailing.2) z
      matrix.submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    ∀ (K L : (Fin m → Key) → Raw P r I → Source P r),
    (∀ key z, K key z = if pass left key then op (fill left key freshL) z else 0) →
    (∀ key z, L key z = if pass right key then op (fill right key freshR) z else 0) →
    ∀ key, (pass left key ↔ pass right key) ∧ ∀ z, K key z = L key z

/-- At the two actual original roster decoders, the canonical long-key
source coefficients give the same guarded physical matrix. The
reticketing keeps the raw record, the score and the source Kraus word. -/
theorem originalCanonicalGraphCoefficient_agrees {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) :
    OriginalCanonicalGraphCoefficientAgreement (N := N) (m := m) (r := r) P calibration defect left right coins
      (rspIndexedChoice calibration left.length defect coins) left.length := by
  unfold OriginalCanonicalGraphCoefficientAgreement
  intro windows family path hSlots hFull D hD hProfile hFit site I active hActive decoded freshL freshR copied side
    mode ticket pass fill op K L hK hL key
  let answer (i : Fin m) := if h : i ∈ active then decoded ⟨i,h⟩ else false
  let originalPass (book : List RSPComputationMode) := ∀ i : Fin m,
    (family (i.castLE hSlots)).isSome = true → (ticket book key i).1.2 = answer i
  have hGuard (book : List RSPComputationMode) : pass book key ↔ originalPass book := by
    constructor
    · intro h i hi
      have ha := (hActive i).mpr hi
      simpa only [answer,dif_pos ha] using h ⟨i,ha⟩
    · intro h i
      simpa only [answer,dif_pos i.property] using h i.val ((hActive i.val).mp i.property)
  have h := NativeSourceLowFixedPath.originalRankedModeProfile_guardedCoefficient (N := N) (m := m)
    P calibration defect left right coins hLen hTail path hSlots hFull D hD hProfile key answer freshL freshR copied side
  have hPass : originalPass left ↔ originalPass right := h.1
  refine ⟨(hGuard left).trans (hPass.trans (hGuard right).symm),?_⟩
  intro z
  rw [hK,hL]
  have hCell := h.2 z
  change (if originalPass left then op (fill left key freshL) z else 0) =
    (if originalPass right then op (fill right key freshR) z else 0) at hCell
  exact (if_congr (hGuard left) rfl rfl).trans (hCell.trans (if_congr (hGuard right).symm rfl rfl))

/-- Use the common packed original schedule for the two roster books. -/
theorem originalCanonicalGraphCoefficient_agrees_onSchedule {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) (pick : ℕ → Bool) (schedule : ℕ)
    (hPick : rspIndexedChoice calibration left.length defect coins = pick) (hSchedule : left.length = schedule) :
    OriginalCanonicalGraphCoefficientAgreement (N := N) (m := m) (r := r) P calibration defect left right coins pick schedule := by
  subst pick schedule
  exact originalCanonicalGraphCoefficient_agrees (N := N) (m := m) (r := r) P calibration defect left right coins hLen hTail

end

end QSampVerif.HNTest.NativeMeasurement
