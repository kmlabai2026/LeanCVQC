import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationTickets
import Theorems.Lem_QSampVerif_NativeSourceOriginalPristineAssignment

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 11700

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

noncomputable section

/-- The original exact first-axis coordinate at a pristine attempt
can be resampled independently of the chronological test, marked,
and trailing requests. These are exactly the physical hypotheses
used to remove pristine input descriptions from the ciphertext path. -/
theorem nativeSourcePristineComputationRequests_same
    {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (pick : ℕ → Bool)
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (keepTest : Fin N → Qubits bits × Qubits (bits+120))
    (tags : Fin N → Fin 8 → Axis) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let split := nativeSourceComputationTicketSplit e
    ∀ (outer : {j : Fin N // j ∉ Set.range e} → Qubits 2)
      (left right : NativeSourcePristineSite r marks → Qubits 2),
    let ticket (q : NativeSourcePristineSite r marks → Qubits 2) := split.symm (q,outer)
    let coins (q : NativeSourcePristineSite r marks → Qubits 2) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N (fun j => (keepTest j,ticket q j)) tags) cipher
    let request (q : NativeSourcePristineSite r marks → Qubits 2) := rspIndexedRequest C₀ d modes (coins q)
    rspIndexedChoice C₀ modes.length d (coins left) = pick →
    sourceRequestPrepares (request right) = pick ∧
    (∀ i : Fin windows.before.length, ∀ j ∈ (windows.before.get i).1, request left j = request right j) ∧
    (∀ j ∈ windows.after, request left j = request right j) ∧
    (∀ i : Fin windows.before.length, order.symm i ∈ marks →
      request left (windows.before.get i).2 = request right (windows.before.get i).2) := by
  intro windows order e split outer left right ticket coins request hPick
  have hStep := nativeSourceOriginalComputationSetup_controls keepTest (ticket left) (ticket right) tags cipher C₀ d modes
  have hRight : sourceRequestPrepares (request right) = pick :=
    (nativeSourceIndexedRequest_prepares C₀ d modes (coins right)).trans (hStep.1.symm.trans hPick)
  have hOut (i : Fin N) (hi : i ∉ Set.range e) : request left i.val = request right i.val := by
    apply hStep.2.2 i
    let position : {j : Fin N // j ∉ Set.range e} := ⟨i,hi⟩
    have hTicket (q : NativeSourcePristineSite r marks → Qubits 2) : ticket q i = outer position := by
      have h := congrArg (fun b => b.2 position) (split.apply_symm_apply (q,outer))
      exact (nativeSourceComputationTicketSplit_outside e (ticket q) position).symm.trans h
    exact (hTicket left).trans (hTicket right).symm
  have hUnretained (j : ℕ) (hj : j ∈ (windows.before.flatMap Prod.fst) ++ windows.after) :
      request left j = request right j := by
    obtain ⟨i,hClock,hNo⟩ := nativeSourcePristineAttemptEmbedding_unretained marks pick hLen j hj
    rw [← hClock]
    exact hOut i hNo
  refine ⟨hRight,?_,?_,?_⟩
  · intro i j hj
    exact hUnretained j (List.mem_append_left _ (List.mem_flatMap.mpr ⟨windows.before.get i,List.get_mem _ _,hj⟩))
  · intro j hj
    exact hUnretained j (List.mem_append_right _ hj)
  · intro i hi
    let actual := nativeSourceRetainedAttemptEmbedding pick (r*r) N i
    have hActual : actual.val = (windows.before.get i).2 := rfl
    rw [← hActual]
    apply hOut actual
    rintro ⟨v,hv⟩
    have hRank : order v.val = i :=
      (nativeSourceRetainedAttemptEmbedding pick (r*r) N).injective hv
    rw [← hRank,Equiv.symm_apply_apply] at hi
    exact v.property hi

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
