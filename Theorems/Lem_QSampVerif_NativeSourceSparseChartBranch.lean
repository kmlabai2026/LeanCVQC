import Theorems.Lem_QSampVerif_NativeSourceReplyPlacement
import Theorems.Lem_QSampVerif_NativeBlankRegister

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- The original reply preserves additional blank history wires around
the live extracted chart, including its original raw measured wires. -/
theorem nativeChartResponse_lift {n k m : ℕ} (core : Fin n ↪ Fin k) (e : Fin k ↪ Fin m)
    (B : RoundStep n) (message : Str) (ψ : QState k) (raw : Qubits B.outW.length) :
    nativeChartResponse (core.trans e) B message (Steane.onRegister e ψ) raw =
      Steane.onRegister e (nativeChartResponse core B message ψ raw) := by
  funext x
  rw [nativeChartResponse_apply,← native_embedCircuit_trans,Steane.run_onRegister]
  have hRead := nativeChartResponse_apply core B message ψ raw (x ∘ e)
  by_cases hBlank : Steane.outsideZero e x
  · simp only [Steane.onRegister,if_pos hBlank,hRead,Function.Embedding.trans_apply,Function.comp_apply]
  · simp only [Steane.onRegister,if_neg hBlank,ite_self]

/-- The actual signed extraction and reentry act on the same retained
chart in the presence of extra blank attempt registers. -/
theorem nativeMarkedReentryBranch_lift {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (t : MarkedContinuationSetting) (label : Qubits 9) (ψ : QState n) :
    nativeMarkedReentryBranch (placeSourceRound e B) anchor decoded active good t label (Steane.onRegister e ψ) =
      Steane.onRegister (retainedChartPlacement e) (nativeMarkedReentryBranch B anchor decoded active good t label ψ) := by
  funext x
  let f := retainedChartPlacement e
  let F := regularTagInputWire m
  have hBlank : Steane.outsideZero f x ↔ Steane.outsideZero e (x ∘ F) := by
    constructor
    · intro h j hj
      exact h (F j) (retainedChartPlacement_off_originalData e j hj)
    · intro h j hj
      obtain ⟨k,hk⟩ := (retainedChartPlacement_cover e j).resolve_right hj
      have hk' : k ∉ Set.range e := by
        rintro ⟨l,rfl⟩
        exact hj ⟨regularTagInputWire n l,(retainedChartPlacement_originalData e l).trans hk⟩
      exact hk ▸ h k hk'
  have hSide := nativeMarkedReentryBranch_place e he B anchor decoded active good t label (Steane.onRegister e ψ) x
  change _ = nativeMarkedReentryBranch B anchor decoded active good t label
    (fun v => Steane.onRegister e ψ (Steane.replaceBits e (x ∘ F) v)) (x ∘ f) at hSide
  rw [hSide]
  have hInput : (fun v => Steane.onRegister e ψ (Steane.replaceBits e (x ∘ F) v)) =
      if Steane.outsideZero f x then ψ else 0 := by
    funext v
    have hAux : Steane.outsideZero e (Steane.replaceBits e (x ∘ F) v) ↔ Steane.outsideZero f x := by
      rw [hBlank]
      exact ⟨fun h j hj => (Steane.replaceBits_outside e (x ∘ F) v j hj).symm.trans (h j hj),
        fun h j hj => (Steane.replaceBits_outside e (x ∘ F) v j hj).trans (h j hj)⟩
    have hCore : Steane.replaceBits e (x ∘ F) v ∘ e = v := funext (Steane.replaceBits_inside e (x ∘ F) v)
    rw [Steane.onRegister,hCore]
    cases Classical.propDecidable (Steane.outsideZero f x) with
    | isTrue h => rw [if_pos h,if_pos (hAux.mpr h)]
    | isFalse h => rw [if_neg h,if_neg (fun z => h (hAux.mp z))]; rfl
  rw [hInput]
  change _ = if Steane.outsideZero f x then _ else 0
  split
  · rfl
  · rw [nativeMarkedReentryBranch_zero]
    rfl

/-- Every signed result and copied label commute with extending the
original active chart by the blank slots of intervening attempts. -/
theorem nativeMarkedRoundBranch_lift {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (t : MarkedContinuationSetting) (message : Str) (label : Qubits 9)
    (ψ : QState n) (raw : Qubits B.outW.length) :
    nativeMarkedRoundBranch (placeSourceRound e B) anchor decoded active good t message label
        (raw ∘ Fin.cast (placeSourceRound_report_length e B)) (Steane.onRegister e ψ) =
      Steane.onRegister (retainedChartPlacement e) (nativeMarkedRoundBranch B anchor decoded active good t message label raw ψ) := by
  rw [nativeMarkedRoundBranch_eq_reply,nativeMarkedRoundBranch_eq_reply,nativeChartResponse_place e he,
    nativeMarkedReentryBranch_lift e he]
  have h : e.trans (regularTagInputWire m) = (regularTagInputWire n).trans (retainedChartPlacement e) :=
    Function.Embedding.ext (fun j => (retainedChartPlacement_originalData e j).symm)
  rw [h,nativeChartResponse_lift]

private theorem placeSourceRound_trans {k n m : ℕ} (core : Fin k ↪ Fin n) (e : Fin n ↪ Fin m) (B : RoundStep k) :
    placeSourceRound e (placeSourceRound core B) = placeSourceRound (core.trans e) B := by
  cases B
  simp only [placeSourceRound,List.map_map,native_embedCircuit_trans]
  rfl

/-- Lift the signed branch while keeping the reserved raw response in
the submitted prover's original report type. -/
theorem nativeMarkedRoundBranch_lift_original {k n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (core : Fin k ↪ Fin n) (hcore : StrictMono core)
    (B : RoundStep k) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (t : MarkedContinuationSetting) (message : Str) (label : Qubits 9) (ψ : QState n) (raw : Qubits B.outW.length) :
    let large := core.trans e
    nativeMarkedRoundBranch (placeSourceRound large B) anchor decoded active good t message label
        (raw ∘ Fin.cast (placeSourceRound_report_length large B)) (Steane.onRegister e ψ) =
      Steane.onRegister (retainedChartPlacement e)
        (nativeMarkedRoundBranch (placeSourceRound core B) anchor decoded active good t message label
          (raw ∘ Fin.cast (placeSourceRound_report_length core B)) ψ) := by
  intro large
  rw [← nativeChartResponse_reentry_eq_branch large (he.comp hcore) B,
    ← nativeChartResponse_reentry_eq_branch core hcore B]
  have hRe : nativeMarkedReentryBranch (placeSourceRound large B) anchor decoded active good t label (Steane.onRegister e ψ) =
      Steane.onRegister (retainedChartPlacement e)
        (nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded active good t label ψ) := by
    rw [show placeSourceRound large B = _ from (placeSourceRound_trans core e B).symm,nativeMarkedReentryBranch_lift e he]
  have hRoute : large.trans (regularTagInputWire m) = (core.trans (regularTagInputWire n)).trans (retainedChartPlacement e) :=
    Function.Embedding.ext (fun j => (retainedChartPlacement_originalData e (core j)).symm)
  rw [hRe,hRoute,nativeChartResponse_lift]

end QSampVerif.HNTest.NativeLabel
