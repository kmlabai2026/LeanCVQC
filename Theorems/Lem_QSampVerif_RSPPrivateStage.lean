import Theorems.Lem_QSampVerif_RSPFinalRuntime
import Theorems.Lem_QSampVerif_RSPPublicSetup
import Theorems.Lem_QSampVerif_VerifierPrefixView

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

/-- Generate the source request from the verifier's original common input
and its private setup, with the original clipped reports. -/
theorem rspPrivateStageNext_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) (x tape : Str) (tr : List (Str × Str)),
        setup (V.view x tape tr) = p.encode → p.Valid →
        f (V.view x tape tr) = rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x)) := by
  obtain ⟨attach,hAttach,ha⟩ := RSPPublicSetup.runtimeInputFromSetup_polytime hSetup
  obtain ⟨next,hNext,hn⟩ := rspVerifierNext_polytime hS
  refine ⟨next ∘ attach,hNext.comp hAttach,?_⟩
  intro V p x tape tr hP hValid
  obtain ⟨hCalibration,hD,hK,_,_⟩ := hValid
  change next (attach (V.view x tape tr)) = _
  rw [ha V p x tape tr hP]
  exact hn V x tr p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode hCalibration hD hK

/-- Read source acceptance from the original source prefix after the MBQC
or authenticated evaluation phases have appended additional reports. -/
theorem rspPrivateStageAccepted_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) [NeZero p.side] (x tape : Str) (tr : List (Str × Str)) (sourceRounds : ℕ),
        let past := tr.take sourceRounds
        setup (V.view x tape past) = p.encode → p.Valid →
        f (tup [unary sourceRounds,V.view x tape tr]) = unary
          (rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) tape (past.map fun (row : Str × Str) => row.2.take (V.msgBound x))).toNat := by
  obtain ⟨shorten,hShorten,hp⟩ := verifierPrefixView_polytime
  obtain ⟨attach,hAttach,ha⟩ := RSPPublicSetup.runtimeInputFromSetup_polytime hSetup
  obtain ⟨check,hCheck,hc⟩ := rspVerifierAccepted_polytime hS
  refine ⟨check ∘ attach ∘ shorten,hCheck.comp (hAttach.comp hShorten),?_⟩
  intro V p hSide x tape tr sourceRounds past hP hValid
  obtain ⟨hCalibration,hD,hK,_,hGrid⟩ := hValid
  change check (attach (shorten (tup [unary sourceRounds,V.view x tape tr]))) = _
  rw [hp V x tape tr sourceRounds,ha V p x tape past hP]
  exact hc V x past p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode hCalibration hD hK hGrid

end QSampVerif.HNTest
