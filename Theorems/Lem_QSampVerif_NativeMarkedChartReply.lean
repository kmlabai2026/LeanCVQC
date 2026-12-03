import Theorems.Lem_QSampVerif_NativeMarkedReentry
import Theorems.Lem_QSampVerif_NativePhysicalTranscript
import Theorems.Lem_QSampVerif_NativeMarkedContinuationDispatch
import Theorems.Lem_QSampVerif_HNNativePhysicalFailure

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript ExtendedPauli
open scoped Matrix
open NativePacket (coreWire packetWire withPacket withPacket_embed)

/-- The next original prover response on the live core, with arbitrary
remaining extractor or history coordinates as spectators. -/
noncomputable def nativeChartResponse {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n) (message : Str)
    (ψ : QState m) (raw : Qubits B.outW.length) : QState m :=
  fun x => response (some B) message (fun y => ψ (Steane.replaceBits core x y)) raw (x ∘ core)

theorem nativeChartResponse_apply {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n) (message : Str)
    (ψ : QState m) (raw : Qubits B.outW.length) (x : Qubits m) :
    nativeChartResponse core B message ψ raw x =
      if ∀ j : Fin B.outW.length, x (core (B.outW.get j)) = raw j then
        runLayered (Steane.embedCircuit core (B.nativeResponse message)) ψ x else 0 := by
  rw [Steane.runEmbedded_apply, B.nativeResponse_run]
  simp only [nativeChartResponse, response, project, B.responseMatrix_mulVec]
  rfl

/-- Forgetting the second raw reply preserves the entire incoming Born
weight, including arbitrary chart spectators. -/
theorem nativeChartResponse_sum_bornWeight {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n)
    (message : Str) (ψ : QState m) :
    (∑ raw : Qubits B.outW.length, bornWeight (nativeChartResponse core B message ψ raw)) = bornWeight ψ := by
  classical
  let φ := runLayered (Steane.embedCircuit core (B.nativeResponse message)) ψ
  have hf (x : Qubits m) (raw : Qubits B.outW.length) :
      (∀ j, x (core (B.outW.get j)) = raw j) ↔ (fun j => x (core (B.outW.get j))) = raw :=
    ⟨funext, fun h j => congrFun h j⟩
  calc
    _ = bornWeight φ := by
      unfold bornWeight
      simp_rw [nativeChartResponse_apply, hf, ← show ∀ x : Qubits m,
        φ x = runLayered (Steane.embedCircuit core (B.nativeResponse message)) ψ x from fun _ => rfl]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (fun j => x (core (B.outW.get j)))]
      · simp
      · intro u _ hu
        rw [if_neg (Ne.symm hu), norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · simp
    _ = _ := runLayered_preserves_born_weight _ _

/-- The original prover operation and measured wires extend to a chart
with arbitrary entangled spectators, each copied raw reply retaining exactly
its own Kraus branch. -/
theorem nativeChartResponse_fiber {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n) (message : Str)
    (ψ : QState m) (x : Qubits (m + B.outW.length)) :
    let packetCore := coreWire m B.outW.length
    let word := Steane.embedCircuit packetCore (Steane.embedCircuit core (B.nativeResponse message)) ++ copyReport core B.outW
    runLayered word (withPacket ψ (fun _ => false)) x =
      nativeChartResponse core B message ψ (x ∘ packetWire m B.outW.length) (x ∘ packetCore) := by
  dsimp only
  rw [show ∀ (u v : Layered (m + B.outW.length)) φ,
    runLayered (u ++ v) φ = runLayered v (runLayered u φ) from fun _ _ _ => List.foldl_append ..,
    withPacket_embed, copyReport_withPacket, nativeChartResponse_apply]

private noncomputable def xorReport {m k : ℕ} (e : Fin k ↪ Fin m) (v : Qubits k) : Equiv.Perm (Qubits m) :=
  let flip := fun x : Qubits m => Steane.replaceBits e x (fun i => xor (x (e i)) (v i))
  have hFlip : Function.Involutive flip := by
    intro x
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      dsimp only [flip]
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
      cases x (e j) <;> cases v j <;> rfl
    · exact (Steane.replaceBits_outside _ _ _ _ hi).trans (Steane.replaceBits_outside _ _ _ _ hi)
  hFlip.toPerm flip

/-- Moving the measured label to protected history and clearing its old
wires preserves total Born weight when the new label is forgotten. -/
theorem clearReport_sum_bornWeight {m k : ℕ} (e : Fin k ↪ Fin m) (ψ : QState m) :
    (∑ v : Qubits k, bornWeight (fun x =>
      if x ∘ e = (fun _ => false) then ψ (Steane.replaceBits e x v) else 0)) = bornWeight ψ := by
  classical
  have hBranch (v : Qubits k) : bornWeight (fun x =>
      if x ∘ e = (fun _ => false) then ψ (Steane.replaceBits e x v) else 0) =
      ∑ y : Qubits m, if y ∘ e = v then ‖ψ y‖ ^ 2 else 0 := by
    unfold bornWeight
    let p := xorReport e v
    let g (x : Qubits m) : ℝ := ‖if x ∘ e = (fun _ => false) then ψ (Steane.replaceBits e x v) else 0‖ ^ 2
    change (∑ x, g x) = _
    rw [← Equiv.sum_comp p g]
    apply Finset.sum_congr rfl
    intro y _
    have hBit (i : Fin k) : p y (e i) = xor (y (e i)) (v i) := by
      change Steane.replaceBits e y (fun j => xor (y (e j)) (v j)) (e i) = _
      exact Steane.replaceBits_inside e y _ i
    have hCheck : p y ∘ e = (fun _ => false) ↔ y ∘ e = v := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        change p y (e i) = false at hi
        rw [hBit] at hi
        change y (e i) = v i
        cases h₀ : y (e i) <;> cases h₁ : v i <;> simp [h₀, h₁] at hi ⊢
      · intro h
        funext i
        have hi : y (e i) = v i := congrFun h i
        change p y (e i) = false
        rw [hBit, hi]
        cases v i <;> rfl
    by_cases h : y ∘ e = v
    · have hBack : Steane.replaceBits e (p y) v = y := by
        funext i
        by_cases hi : i ∈ Set.range e
        · obtain ⟨j, rfl⟩ := hi
          exact (Steane.replaceBits_inside _ _ _ _).trans (congrFun h j).symm
        · rw [Steane.replaceBits_outside _ _ _ _ hi]
          change Steane.replaceBits e y (fun j => xor (y (e j)) (v j)) i = y i
          exact Steane.replaceBits_outside _ _ _ _ hi
      dsimp only [g]
      rw [if_pos (hCheck.mpr h), if_pos h, hBack]
    · simp only [g, if_neg h, if_neg (fun he => h (hCheck.mp he)), norm_zero, zero_pow (by decide : 2 ≠ 0)]
  simp_rw [hBranch]
  rw [Finset.sum_comm]
  unfold bornWeight
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (y ∘ e)]
  · simp
  · intro v _ hv
    exact if_neg hv.symm
  · simp

/-- The active marked measurement may leave the reentered core entangled
with the rest of the extractor. The actual second raw response is still
its ordinary Kraus action, in the original core coordinates. -/
theorem run_markedChart_reentry_reply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (v : Qubits 9) (φ : QState (regularTagWidth n))
    (x : Qubits (regularTagWidth n + B.outW.length)) :
    let L := retainedLabelLayout n
    let cleared := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L v φ y else 0
    let inverse := inverseNativeCircuit (nativeMarkedExtraction B anchor)
    let e := regularTagInputWire n
    let packetCore := coreWire (regularTagWidth n) B.outW.length
    let native := inverse ++ Steane.embedCircuit e (B.nativeResponse message)
    runLayered (Steane.embedCircuit packetCore native ++ copyReport e B.outW) (withPacket cleared (fun _ => false)) x =
      nativeChartResponse e B message (runLayered inverse cleared) (x ∘ packetWire (regularTagWidth n) B.outW.length)
        (x ∘ packetCore) := by
  let L := retainedLabelLayout n
  let cleared := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L v φ y else 0
  let inverse := inverseNativeCircuit (nativeMarkedExtraction B anchor)
  let e := regularTagInputWire n
  let packetCore := coreWire (regularTagWidth n) B.outW.length
  let next := Steane.embedCircuit e (B.nativeResponse message)
  dsimp only
  change runLayered (Steane.embedCircuit packetCore (inverse ++ next) ++ copyReport e B.outW)
    (withPacket cleared (fun _ => false)) x = _
  have hEmbed : Steane.embedCircuit packetCore (inverse ++ next) ++ copyReport e B.outW =
      Steane.embedCircuit packetCore inverse ++ (Steane.embedCircuit packetCore next ++ copyReport e B.outW) := by
    simp only [Steane.embedCircuit, List.map_append, List.append_assoc]
  rw [hEmbed, show ∀ (u v : Layered (regularTagWidth n + B.outW.length)) ψ,
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) from fun _ _ _ => List.foldl_append .., withPacket_embed]
  exact nativeChartResponse_fiber e B message (runLayered inverse cleared) x

/-- Combine the selected positive G/B branch with native continuation,
reentry, and the exact second report. This operation handles both active
and inactive marked controls. -/
noncomputable def nativeMarkedRoundBranch {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (selected : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (raw : Qubits B.outW.length) (ψ : QState n) : QState (regularTagWidth n) :=
  let L := retainedLabelLayout n
  let branch := MarkedKeepLayout.signedBranch B anchor decoded active good ψ
  let continued := runLayered (selected.word n) branch
  let cleared := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L label continued y else 0
  nativeChartResponse (regularTagInputWire n) B message
    (runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) cleared) raw

/-- The marked operator branch has the identical computational-basis
amplitude as the inverse chart and raw-bit copy in the physical round. -/
theorem nativeMarkedRoundBranch_fiber {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (selected : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (ψ : QState n) (x : Qubits (regularTagWidth n + B.outW.length)) :
    let chart := runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ)
    let L := retainedLabelLayout n
    let projected := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L label chart y else 0
    let e := regularTagInputWire n
    let core := coreWire (regularTagWidth n) B.outW.length
    let raw := x ∘ packetWire (regularTagWidth n) B.outW.length
    let native := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++ Steane.embedCircuit e (B.nativeResponse message)
    runLayered (Steane.embedCircuit core native ++ copyReport e B.outW) (withPacket projected (fun _ => false)) x =
      nativeMarkedRoundBranch B anchor decoded active good selected message label raw ψ (x ∘ core) :=
  run_markedChart_reentry_reply B anchor message label _ x

/-- The enumeration of all reconstructed answers and second replies
leaves the full positive G/B weight on the corresponding chronological
branch. In particular the final inverse and original prover response do
not change the counted failure marginal. -/
theorem nativeMarkedRoundBranch_sum_bornWeight {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (selected : MarkedContinuationSetting) (message : Str) (ψ : QState n) :
    (∑ label : Qubits 9, ∑ raw : Qubits B.outW.length,
      bornWeight (nativeMarkedRoundBranch B anchor decoded active good selected message label raw ψ)) =
      bornWeight (MarkedKeepLayout.signedBranch B anchor decoded active good ψ) := by
  let e := (retainedLabelLayout n).report
  let branch := MarkedKeepLayout.signedBranch B anchor decoded active good ψ
  let continued := runLayered (selected.word n) branch
  let cleared (v : Qubits 9) := fun x => if x ∘ e = (fun _ => false) then continued (Steane.replaceBits e x v) else 0
  calc
    _ = ∑ v : Qubits 9, bornWeight (cleared v) := by
      apply Finset.sum_congr rfl
      intro v _
      change (∑ raw, bornWeight (nativeChartResponse (regularTagInputWire n) B message
        (runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) (cleared v)) raw)) = _
      rw [nativeChartResponse_sum_bornWeight]
      exact runLayered_preserves_born_weight _ _
    _ = bornWeight continued := clearReport_sum_bornWeight e continued
    _ = _ := runLayered_preserves_born_weight _ _

/-- On the counted bad branch, forgetting all later reports recovers the
literal preparation-projector failure, before reentry or any subsequent
prover operation. -/
theorem nativeMarkedRoundBranch_bad_bornWeight {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (axes : Fin 9 → Axis) (lab : Str) (selected : MarkedContinuationSetting) (message : Str) (ψ : QState n) :
    (∑ label : Qubits 9, ∑ raw : Qubits B.outW.length,
      bornWeight (nativeMarkedRoundBranch B anchor (axes, preparationBits lab) true false selected message label raw ψ)) =
      bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ (sourceSignedDilation B anchor *ᵥ ψ)) := by
  rw [nativeMarkedRoundBranch_sum_bornWeight, ← physicalBadAmplitude_bornWeight]
  apply congrArg (bornWeight (α := Qubits (regularTagWidth n)))
  funext x
  let input := sourceSignedDilation B anchor *ᵥ ψ
  let ℒ := retainedDefectLayout n (preparationBits lab)
  let f := retainedSignedDataChart n input
  have hRun := retainedDefectCircuit_slice axes (preparationBits lab) f (retainedSignedDataChart_clean input) false x
  change (if x (retainedDefectWire n) then 0 else
    f x - applySiteEffects ℒ.rotation axes (preparationBits lab) f (List.finRange 9) x) =
      if x (retainedDefectWire n) then 0 else runLayered (defectCircuit ℒ axes) f x
  by_cases h : x (retainedDefectWire n) = true
  · simp [h]
  · have hFalse := Bool.eq_false_of_not_eq_true h
    have hRestored : Function.update x (retainedDefectWire n) false = x := Function.update_eq_self_iff.mpr hFalse.symm
    rw [hRestored] at hRun
    simp only [h]
    exact hRun.symm

end QSampVerif.HNTest.NativeLabel
