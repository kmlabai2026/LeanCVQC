import Theorems.Lem_QSampVerif_ProtocolCCZPublicCommands
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourSharedOuter
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourPublicDecoration

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 13400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

/-- The selected original copies determine the same spatial placement
and both physical Four command policies through the decoration cut. -/
theorem originalGraphFour_geometry_of_revealRows
    {v d bits base ambient gates reports sourceRounds : ℕ}
    {jobs : List PreparationTreeKind} {π π' : Equiv.Perm (Fin (3*7^v))} {tapes tapes' keys keys' : List Str}
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (hReveal : preparationRosterRevealRows v d bits π jobs tapes = preparationRosterRevealRows v d bits π' jobs tapes') :
    (∀ i : Fin (rounds jobs d), (L.leaves i).selected = (R.leaves i).selected) ∧
    L.originalWirePlacement = R.originalWirePlacement ∧
    (∀ start, L.originalRosterPublicNext start = R.originalRosterPublicNext start) ∧
    (∀ cap, L.originalRosterPublicDecorationNext cap = R.originalRosterPublicDecorationNext cap) := by
  have hS (j : Fin jobs.length) :
      ((preparationRosterRevealRows v d bits π jobs tapes).getD j.val ([],[])).2 =
        ((preparationRosterRevealRows v d bits π' jobs tapes').getD j.val ([],[])).2 :=
    congrArg (fun x : List PreparationRevealRow => (x.getD j.val ([],[])).2) hReveal
  have hPlace : L.originalWirePlacement = R.originalWirePlacement :=
    preparationRosterWirePlacement_eq_of_publicSelection v d base ambient jobs bits sourceRounds bits sourceRounds
      π π' tapes keys tapes' keys' L.rows R.rows L.fits R.fits L.keyCount R.keyCount hS
  have hSelected (i : Fin (rounds jobs d)) : (L.leaves i).selected = (R.leaves i).selected := hS (job i)
  exact ⟨hSelected,hPlace,fun start => L.originalRosterPublicNext_eq_of_publicSelection R start hSelected,
    fun cap => L.originalRosterPublicDecorationNext_eq_of_wirePlacement R hPlace cap⟩


end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
