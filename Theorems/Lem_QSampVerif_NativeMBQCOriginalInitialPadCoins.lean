import Theorems.Lem_QSampVerif_RSPInitialKeyRuntime
import Theorems.Lem_QSampVerif_MBQCMeasuredKeyReindex

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

private def seedSplit : Qubits 4 ≃ Bool × Qubits 3 :=
  (Fin.consEquiv (fun _ : Fin 4 => Bool)).symm

private theorem initialPadBit (b : Bool) : mbqcReportDecodeEquiv 0 b = (b.toNat : ZMod 2) := by
  cases b <;> decide

/-- An ideal computational label and the original four fresh seed
bits give the exact uniform key pair plus its unused seed bit. -/
def originalComputationalPadCoins : Bool × Qubits 4 ≃ Key × Bool :=
  let toPhase := (bitsEquivFin 3).trans (ZMod.finEquiv 8)
  let split := ((Equiv.refl Bool).prodCongr seedSplit).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  (split.trans (Equiv.prodAssoc _ _ _).symm).trans (((mbqcReportDecodeEquiv 0).prodCongr toPhase).prodCongr (Equiv.refl _))

theorem originalComputationalPadCoins_key (label : Bool) (seed : Qubits 4) :
    (originalComputationalPadCoins (label,seed)).1 = rspInitialPadKeyOfCoins (.computational label) seed := by
  change (mbqcReportDecodeEquiv 0 label,ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail seed))) = _
  rw [initialPadBit]
  rfl

/-- An ideal equatorial label, including the original four-valued
basis choice, and the same seed give the exact uniform key pair plus
the three unused seed bits. -/
noncomputable def originalEquatorialPadCoins : (Fin 4 × Bool) × Qubits 4 ≃ Key × Qubits 3 :=
  let split := ((Equiv.refl (Fin 4 × Bool)).prodCongr seedSplit).trans (Equiv.prodAssoc _ _ _).symm
  split.trans ((((Equiv.refl _).prodCongr (mbqcReportDecodeEquiv 0)).trans rspEquatorPadEquiv).prodCongr (Equiv.refl _))

theorem originalEquatorialPadCoins_key (choice : Fin 4) (label : Bool) (seed : Qubits 4) :
    (originalEquatorialPadCoins ((choice,label),seed)).1 =
      rspInitialPadKeyOfCoins (.equatorial (rspEquatorPhase choice label)) seed := by
  change rspEquatorPadEquiv ((choice,label),mbqcReportDecodeEquiv 0 (seed 0)) = _
  rw [initialPadBit,rspEquatorPad_apply]
  rfl

end QSampVerif.HNTest
