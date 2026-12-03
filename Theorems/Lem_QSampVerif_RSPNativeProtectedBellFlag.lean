import Theorems.Lem_QSampVerif_RSPTagTableAccept
import Theorems.Lem_QSampVerif_RSPNativeOpaqueScoreFlag

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate
open BoundedStackExecution E261Clock Turing NativeFixedTranscript
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The Bell check reads only the original report and the protected
retained label bank. The axes and chronological port placement are
fixed independently of the selected ciphertext. -/
def rspProtectedBellTemplate {n : ℕ} (r : ℕ) [NeZero r]
    (axes : RSPTagVertex r × Fin 8 → Axis) (label : RSPTagVertex r × Fin 8 → Fin n)
    (raw : Template n) : Template n :=
  tuple [literal (unary r), tuple (List.ofFn fun i => tuple ([] :: List.ofFn (fun j =>
    let port := ((rspTagVertexOrder r).symm i,j)
    tuple [literal (unary (axes port).val),[Sum.inr (label port)]]))),raw]

theorem rspProtectedBellTemplate_instantiate {n : ℕ} (r : ℕ) [NeZero r]
    (axes : RSPTagVertex r × Fin 8 → Axis) (label : RSPTagVertex r × Fin 8 → Fin n)
    (raw : Template n) (a : Qubits n) :
    instantiate a (rspProtectedBellTemplate r axes label raw) =
      tup [unary r,rspTagPrivateTable r (fun p => (axes p,a (label p))),instantiate a raw] := by
  simp only [rspProtectedBellTemplate,instantiate_tuple,instantiate_literal,List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def]
  rfl

/-- The polynomial-time check matches the original Bell acceptance on
every protected physical label and raw reply assignment. -/
theorem rspProtectedBellTemplate_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n : ℕ} (r : ℕ) [NeZero r] (axes : RSPTagVertex r × Fin 8 → Axis)
        (label : RSPTagVertex r × Fin 8 → Fin n) (raw : Template n) (a : Qubits n) (log : RSPAttemptLog),
        (∀ p, rspTagPrivateLabel r log p = (axes p,a (label p))) →
        f (instantiate a (rspProtectedBellTemplate r axes label raw)) =
          unary (rspTagReplyAccepted r log (instantiate a raw)).toNat := by
  obtain ⟨f,hPPT,hf⟩ := rspTagPrivateTableAccept_polytime
  refine ⟨f,hPPT,?_⟩
  intro n r hz axes label raw a log hLabels
  rw [rspProtectedBellTemplate_instantiate,← funext hLabels,hf,← rspTagReplyAccepted_eq_tableDecision]

/-- The physical Bell decision writes one exact guard bit and preserves
all original raw replies and label inputs outside its declared work. -/
theorem rspProtectedBellFlag_basis {n w : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t : ℕ) (L : ProgramLayout n w (Padded.width M.toTM2ComputableAux cap t))
    (r : ℕ) [NeZero r] (axes : RSPTagVertex r × Fin 8 → Axis) (label : RSPTagVertex r × Fin 8 → Fin w)
    (raw : Template w) (a : Qubits n) (log : RSPAttemptLog)
    (hCapPos : 0 < cap) (hTime : M.time.eval (rspProtectedBellTemplate r axes label raw).length ≤ t)
    (hCap : (rspProtectedBellTemplate r axes label raw).length+t*pushMax M.tm.m ≤ cap)
    (hInit : ∀ j, a (L.work j) = false)
    (hRead : f (instantiate (a ∘ L.source) (rspProtectedBellTemplate r axes label raw)) =
      unary (rspTagReplyAccepted r log (instantiate (a ∘ L.source) raw)).toNat) :
    ∃ b : Qubits n,
      runLayered (programCircuit M cap t L (rspProtectedBellTemplate r axes label raw)) (basisAmplitudes a) = basisAmplitudes b ∧
      b (AdaptiveTapeSchedule.terminalAnswer M cap t L hCapPos) = rspTagReplyAccepted r log (instantiate (a ∘ L.source) raw) ∧
      ∀ j, j ∉ Set.range L.work → b j = a j :=
  rspOpaqueScoreFlag_basis M cap t L _ a _ hCapPos hTime hCap hInit hRead

end QSampVerif.HNTest.NativeMeasurement
