import Theorems.Lem_QSampVerif_RSPPhysicalFrontTape
import Theorems.Lem_QSampVerif_RSPHonestTagAveraged

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HonestSourceEval NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The canonical retained effect evaluated on the exact fixed-tape honest
source outcomes, after the source counter and with every unretained Born
factor included. -/
def HonestRSPSchedule.retainedTapeMass (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hGrid : r*r ≤ modes.length) (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ) (tape : Str) : ℝ :=
  let message := rspIndexedMessage S κ L bits C₀ depth modes tape
  let decode := sourceFirstDecoder sourceCircuit.code
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  ∑ a : Fin d.attempts → d.AttemptOutcome,
    let replies := fun j => (rawAttemptReplies d a).getD j ([],[])
    let log := rspIndexedLog decode C₀ depth modes coins replies d.attempts
    if h : rspAttemptChecks C₀ depth modes.length log = true then
      have hKeep := hGrid.trans (rspAttemptChecks_kept_size h)
      let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies d.attempts
      let keep := rspTagChosenAttempts r log hKeep hb.1 hb.2
      let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
      (∏ i : Outside keep, bornWeight (states i.val)) * ∑ s : RSPTagVertex r → d.AttemptSpectator,
        (quad (effect log) (d.retainedProduct keep states s)).re
    else 0

private def drawSections (N : ℕ) (A B : Type) : ((Fin N → A) × (Fin N → B)) ≃ (Fin N → A × B) where
  toFun p i := (p.1 i,p.2 i)
  invFun p := (fun i => (p i).1,fun i => (p i).2)
  left_inv p := by cases p; rfl
  right_inv p := by funext i; exact Prod.eta (p i)

/-- After fixing the setup fields of the source coins, averaging the physical
retained mass over the cipher fields is exactly the sum over quantum and
cipher draws at that fixed setup. -/
theorem HonestRSPSchedule.retainedTapeMass_cipher_sum (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hGrid : r*r ≤ modes.length) (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r*r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length) :
    (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
      d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect
        (List.ofFn ((rspCoinTapeSections S κ L bits d.attempts).symm (setup,cipher)))) =
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.continuationDrawMass C₀ depth modes setup hKeep effect a := by
  let decode := sourceFirstDecoder sourceCircuit.code
  let N := d.attempts
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let test := d.continuationDrawMass (S := S) (κ := κ) (L := L) C₀ depth modes setup hKeep effect
  let e := drawSections N (RSPAttemptCipherCoins S κ L) d.AttemptOutcome
  have hSum : (∑ a, test a) = ∑ c : Fin N → RSPAttemptCipherCoins S κ L, ∑ a : Fin N → d.AttemptOutcome,
      test (fun i => (c i,a i)) :=
    (e.sum_comp test).symm.trans (Fintype.sum_prod_type (test ∘ e))
  rw [hSum]
  apply Finset.sum_congr rfl
  intro cipher _
  unfold HonestRSPSchedule.retainedTapeMass
  apply Finset.sum_congr rfl
  intro a _
  let draws (i : Fin N) : d.AttemptDraw S κ L := (cipher i,a i)
  let log := d.attemptDrawLog C₀ depth modes decode setup draws
  let states := d.attemptDrawState C₀ depth modes setup draws
  let coins := d.attemptDrawCoins setup draws
  let replies := d.attemptDrawReplies draws
  let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
  have hCount : r*r ≤ log.retained.length :=
    (d.attemptDrawLog_retained_length C₀ depth modes decode setup draws).symm ▸ hKeep
  let mass (k : RSPTagVertex r ↪ Fin N) :=
    (∏ i : Outside k, bornWeight (states i.val)) * ∑ s : RSPTagVertex r → d.AttemptSpectator,
      (quad (effect log) (d.retainedProduct k states s)).re
  have hKept : rspTagChosenAttempts r log hCount hb.1 hb.2 = keep :=
    d.attemptDrawTagChosen_eq_setup C₀ depth modes decode setup draws hKeep
  change (if _h : rspAttemptChecks C₀ depth modes.length log = true then
    mass (rspTagChosenAttempts r log hCount hb.1 hb.2) else 0) =
      if rspAttemptChecks C₀ depth modes.length log then mass keep else 0
  rw [hKept]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
