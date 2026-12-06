import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAnswerTickets
import Theorems.Lem_QSampVerif_NativeSourcePristineCellReticket

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- In one canonical raw source cell, form the actual graph tickets
from its first-axis and pad words and its unchanged marked replies.
The authenticated ticket refill is precisely the canonical source
path with the new pristine first replies. -/
theorem nativeSourcePristineComputationCell_graphTicketWord {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r) (hFit : m ≤ r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (activeClock : Fin m ↪ Fin N) (site : Fin m ↪ ℕ) (hSite : ∀ j, site j = (activeClock j).val)
    (bg : Fin N → Qubits bits × Qubits (bits+120)) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (baseAxis : Fin m → Qubits 2) (outside : {i : Fin N // i ∉ Set.range activeClock} → Qubits 2) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let order := nativeSourcePristineRetainedOrder pick hFull
    let hSlot : m ≤ windows.before.length := hFit.trans hFull.symm.le
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outsideTags : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (left right : NativeSourcePristineSite r marks → Bool) (axis : Fin m → Qubits 2) (pad : Fin m → Qubits 4),
    let chart := nativeSourcePristineLabelEquiv r marks
    let tags := (nativeSourceExactTagTicketSplit e).symm
      ((fun v => (chart.symm ((checked,unchecked),left) v).1),outsideTags)
    let E := nativeSourceComputationTicketSplit activeClock
    let coins (g : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) := rspSourceSectionCoins
      (nativeSourceSetupFromTagAxes bits N (fun j => (bg j,E.symm (g,outside) j)) tag) cipher
    let request (g : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest calibration defect modes (coins g tag)
    let p := nativeSourcePristineComputationCell P pick reference marks hFull decode anchor (request baseAxis)
      family hMarked raw tail outsideTags unchecked checked left
    let q := nativeSourcePristineComputationCell P pick reference marks hFull decode anchor (request axis)
      family hMarked raw tail outsideTags unchecked checked right
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let word (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (p.raw (j.val.castLE hSlot)).2 0
    let active (j : {i : Fin m // i ∉ marked}) :=
      (F right).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let reply := nativeSourceComputationMarkedAnswers marked word active
    let unused (i : Fin windows.before.length) := nativeSourceGraphUnusedReply hFit marks (F right).2 (order.symm i)
    let tickets (j : Fin m) := ((axis j,reply j),pad j)
    let answer (i : Fin windows.before.length) := if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
    let replay := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets (coins baseAxis tags))
    q = p.withFreshLabels replay (p.computationReplies answer) ∧
      (∀ j : Fin m, let i := j.castLE hSlot; (family i).isSome = true →
        nativeSourceLowActiveKeptLabel (family i) (p.raw i).2 0 = (tickets j).1.2) := by
  intro windows first next e order hSlot family hMarked raw tail outsideTags unchecked checked left right axis pad
    chart tags E coins request p q addr marked F word active reply unused tickets answer replay
  have hAnswers := nativeSourceOriginalGraphAnswerTickets_raw P pick marks hFull hSlot hMarked p right
  change (∀ v : NativeSourcePristineSite r marks, answer (order v.val) = right v) ∧ _ at hAnswers
  have hReticket := nativeSourcePristineComputationCell_graphReticket P calibration defect modes pick reference marks hFull decode anchor
    activeClock site hSite bg cipher baseAxis outside tickets family hMarked raw tail outsideTags unchecked checked left right
    answer hAnswers.1
  exact ⟨hReticket,hAnswers.2⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
