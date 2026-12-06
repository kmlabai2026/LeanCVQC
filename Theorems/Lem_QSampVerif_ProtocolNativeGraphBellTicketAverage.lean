import Theorems.Lem_QSampVerif_ProtocolNativeGraphBellSeedAverage
import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphSeedMaskAverage

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel RSPMBQCSharedReplay MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

private abbrev Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev Unused {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :=
  {j : Fin (r*r-m) // nativeSourceGraphPrefixAddresses hFit (.inr j) ∉ marks} → Bool

/-- The canonical physical first axes and first replies, graph pads
and sweep masks are averaged on the same authenticated Bell/graph
readers. The exact marked reply check remains inside the long graph
seed sum while the original Bell, edge and terminal replies move out. -/
theorem protocolNativeGraphSourceBellReadout_ticketAverage {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (hFit : mbqcPlanVertices plans ≤ r*r) (marks : Finset (RSPTagVertex r))
    (mode : Fin (mbqcPlanVertices plans) → Bool)
    (w : Seed (mbqcPlanVertices plans) → Str × Transcript)
    (log : Seed (mbqcPlanVertices plans) → RSPAttemptLog) (priorLog : RSPAttemptLog)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ)
    (U : Unused hFit marks → Matrix R T ℂ) (aux : Matrix R R ℂ)
    (K L : Unused hFit marks → Seed (mbqcPlanVertices plans) → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let m := mbqcPlanVertices plans
    let x := commonInput lam C
    let cap := V.msgBound x
    let step := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun j : Fin m => addr (.inl j) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let G := nativeSourceComputationKeyTableRegroup mode
    let next (s : Seed m) := retainedNext plans (List.ofFn s.1) (List.ofFn s.2) front x
    let originalNext (s : Seed m) := retainedNext plans (rspMBQCKeyList (log s) m (mbqcKeyTape (w s).1 bits m))
      (mbqcMaskTape (w s).1 bits m) front x
    let side (M : Unused hFit marks → Seed m → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
        (f : B → ℂ) (u : Unused hFit marks) (s : Seed m) (a : Outcome step) (i : I) (j : T) : MBQCOriginalRosterCoherentSide P.n plans R 0 :=
      ⟨responseKraus step msg a * M u s i, (fun z => f (E z).1 * U u (E z).2 j), fun _ _ => (0,0)⟩
    (∀ s, originalRSPGraphSeed plans (log s) (w s).1 bits = s) →
    (∀ s, rspVerifierTagMessage r (log s) = rspVerifierTagMessage r priorLog) →
    (∀ s raw, rspTagReplyAccepted r (log s) raw = rspTagReplyAccepted r priorLog raw) →
    ∀ word : ↥marked → Bool,
    let active (c : Comp) (j : {j : Fin m // j ∉ marked}) := (F c).1 ⟨j.val,by
      simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let tickets (axis : Fin m → Qubits 2) (comp : Comp) (pad : Fin m → Qubits 4) :=
      fun j => ((axis j,nativeSourceComputationMarkedAnswers marked word (active comp) j),pad j)
    let allow (s : Seed m) : Prop := (fun j : ↥marked =>
      (nativeSourceComputationKeyAxisReply (mode j.val) (s.1 j.val)).2) = word
    let read (s : Seed m) (u : Unused hFit marks) := protocolNativeGraphSourceBellReadout front prior V P lam C
      (w s).1 stop r (w s).2 (log s) decode o plans (originalNext s)
      (originalRSPGraphSeed plans (log s) (w s).1 bits) E ψ φ (U u) aux (K u s) (L u s)
    (Fintype.card (Fin m → Qubits 2) : ℂ)⁻¹ • ∑ axis : Fin m → Qubits 2, ∑ comp : Comp,
      (Fintype.card (Fin m → Qubits 4) : ℂ)⁻¹ • ∑ pad : Fin m → Qubits 4, (Fintype.card (Qubits m) : ℂ)⁻¹ •
        ∑ mask : Qubits m, read ((G (tickets axis comp pad)).1,mask) (F comp).2 =
    ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ((Fintype.card (Unused hFit marks) : ℂ)⁻¹ • ∑ u : Unused hFit marks,
      ∑ a : Outcome step, if rspTagReplyAccepted r priorLog ((reply step a).take cap) then
        ∑ i : I, ∑ j : T, ∑ edge : Path P start e, ∑ terminal : Path P (start+e) t,
          (Fintype.card (Seed m) : ℂ)⁻¹ * ∑ s : Seed m, if allow s then
            let tail := adaptiveResourceHistory P (next s) start (e+t) (appendPath P start e t edge terminal) []
            protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x)
              ((w s).2++[(msg,reply step a)]++tail) decode
              (mbqcOriginalRosterSeedCoherentDensity P plans R front x start edge terminal aux
                (side K ψ u s a i j) (side L φ u s a i j) s) o
          else 0
      else 0) := by
  intro m x cap step msg start e t addr marked Comp F G next originalNext side hSeed hMessage hAccepted word
    active tickets allow read
  refine (nativeSourceOriginalGraphComputation_seedMaskAverage hFit marks mode word read).trans ?_
  refine congrArg (((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ·) ?_
  refine congrArg (((Fintype.card (Unused hFit marks) : ℂ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := protocolNativeGraphSourceBellReadout_seedAverage front prior V P lam C stop bits r decode o plans
    w log priorLog E ψ φ (U u) aux (K u) (L u) allow hSeed hMessage hAccepted
  simpa only [read,smul_eq_mul] using h

end QSampVerif.HNTest.NativeMeasurement
