import Theorems.Lem_QSampVerif_RSPMBQCTrapCompleteness
import Theorems.Lem_QSampVerif_RSPMBQCCompactReplay
import Theorems.Lem_QSampVerif_RSPClassicalExecution

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCSharedRecords MBQCPadWord
open scoped Classical

noncomputable section

def validateCopies (plans : List MBQCCopyPlan) (start : ℕ) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) : Bool :=
  ((mbqcVerifierCopies 0 0 start plans).map fun q =>
    (q.layout.replay q.choice keys mask V x tr).accepts q.layout.columns).all id

/-- The front verifier's native trap checks accept the entire incoming
compact ideal Born mass once the source and Bell tests have accepted. -/
theorem compact_checks_acceptMass (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript) (k : ℕ) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    (∀ a : Path P 0 k,
      let actual := adaptiveRecords P next 0 k a sourceTrace
      let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
      actual = placedRecords bank (jobs copies B)) →
    runFrom (party next (validateCopies plans sourceTrace.length keys mask V x)) P (some [true]) 0 k sourceTrace initial =
      bornWeight initial := by
  intro copies m P bank initial hRecords
  let accept := validateCopies plans sourceTrace.length keys mask V x
  let decision (tr : Transcript) := some [accept tr]
  let baseline (_ : Transcript) : Option Str := some [true]
  have hZero (a : Path P 0 k) :
      let leaf := adaptivePath P next 0 k a sourceTrace initial
      decision leaf.1 ≠ baseline leaf.1 → leaf.2 = 0 := by
    intro leaf hFail
    by_contra hNonzero
    have hAccept : accept leaf.1 = true := compact_all_checks plans keys mask V x next sourceTrace k a (hRecords a) hNonzero
    exact hFail (congrArg (fun b : Bool => some [b]) hAccept)
  have hFail := runFrom_ignore_zeroPaths P next decision baseline (some [false]) 0 k sourceTrace initial hZero
  have hAlways : runFrom (adaptiveParty next baseline) P (some [false]) 0 k sourceTrace initial = 0 := by
    rw [runFrom_eq_adaptivePaths]
    simp [baseline]
  have h := boolean_runFrom_total P next accept 0 k sourceTrace initial
  change runFrom (party next accept) P (some [true]) 0 k sourceTrace initial +
    runFrom (adaptiveParty next decision) P (some [false]) 0 k sourceTrace initial = _ at h
  rw [hFail,hAlways,add_zero] at h
  exact h

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
