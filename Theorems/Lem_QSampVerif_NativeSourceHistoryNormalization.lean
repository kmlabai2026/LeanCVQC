import Theorems.Lem_QSampVerif_NativeSourceHistoryInputs
import Theorems.Lem_QSampVerif_NativeMarkedRealRound

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped BigOperators Classical Matrix

/-- The two recorded G/B branches constitute the original extraction
instrument, including when the scheduled test or continuation skips it. -/
theorem nativeMarkedSignedBranch_sum_bornWeight {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active : Bool) (ψ : QState n) :
    (∑ good : Bool, bornWeight (MarkedKeepLayout.signedBranch B anchor decoded active good ψ)) = bornWeight ψ := by
  let u := sourceSignedDilation B anchor *ᵥ ψ
  let initial := retainedSignedDataChart n u
  have hInitial : bornWeight initial = bornWeight ψ :=
    (retainedSignedDataChart_bornWeight u).trans (bornWeight_isometry _ (sourceSignedDilation_isometry B anchor) ψ)
  cases active with
  | false =>
    have hZero : MarkedKeepLayout.signedBranch B anchor decoded false true ψ = 0 := by
      funext z
      simp [MarkedKeepLayout.signedBranch]
    rw [Fintype.sum_bool,signedBranch_inactive_blank,hZero]
    have hZeroWeight : bornWeight (0 : QState (regularTagWidth n)) = 0 := by simp [bornWeight]
    rw [hZeroWeight,zero_add]
    exact hInitial
  | true =>
    let f := retainedDefectWire n
    let e : Fin 1 ↪ Fin (regularTagWidth n) := ⟨fun _ => f,fun _ _ _ => Subsingleton.elim ..⟩
    let W := defectCircuit (retainedDefectLayout n decoded.2) decoded.1
    let evolved := runLayered W initial
    let E := Equiv.funUnique (Fin 1) Bool
    let branch (v : Qubits 1) := fun x => if x ∘ e = (fun _ => false) then evolved (Steane.replaceBits e x v) else 0
    have hRestore (x : Qubits (regularTagWidth n)) (v : Qubits 1) :
        Steane.replaceBits e x v = Function.update x f (E v) := by
      funext j
      by_cases hj : j = f
      · subst j
        change Steane.replaceBits e x v (e 0) = Function.update x f (v 0) f
        rw [Steane.replaceBits_inside,Function.update_self]
      · exact (Steane.replaceBits_outside _ _ _ j (fun ⟨_,hh⟩ => hj hh.symm)).trans
          (Function.update_of_ne hj _ _).symm
    have hBranch (v : Qubits 1) : branch v = MarkedKeepLayout.signedBranch B anchor decoded true (E v) ψ := by
      funext x
      have hClean : x ∘ e = (fun _ => false) ↔ x f = false :=
        ⟨fun h => congrFun h 0,fun h => funext fun _ => h⟩
      cases hx : x f with
      | false =>
        have hSlice := retainedDefectCircuit_slice decoded.1 decoded.2 initial
          (retainedSignedDataChart_clean u) (E v) x
        have hf : Function.update x f false = x := by rw [← hx, Function.update_eq_self]
        change (if x ∘ e = (fun _ => false) then evolved (Steane.replaceBits e x v) else 0) = _
        rw [if_pos (hClean.mpr hx),hRestore]
        rw [hf] at hSlice
        change _ = if x f then 0 else (if E v then applySiteEffects (retainedDefectLayout n decoded.2).rotation
          decoded.1 decoded.2 initial (List.finRange 9) else
            initial-applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 initial (List.finRange 9)) x
        simpa only [hx,Bool.false_eq_true,if_false] using hSlice
      | true =>
        have hNot : ¬ x ∘ e = (fun _ => false) := fun h => Bool.noConfusion (hx.symm.trans (hClean.mp h))
        change (if x ∘ e = (fun _ => false) then evolved (Steane.replaceBits e x v) else 0) =
          MarkedKeepLayout.signedBranch B anchor decoded true (E v) ψ x
        rw [if_neg hNot]
        change 0 = if x f then 0 else _
        rw [if_pos hx]
    calc
      _ = ∑ v : Qubits 1, bornWeight (branch v) :=
        Fintype.sum_equiv E.symm _ _ (fun good => congrArg bornWeight (by rw [hBranch,Equiv.apply_symm_apply]))
      _ = bornWeight evolved := clearReport_sum_bornWeight e evolved
      _ = _ := (runLayered_preserves_born_weight W initial).trans hInitial

namespace MarkedSourcePrepass

/-- Forgetting the recorded replies, G/B bit and copied label preserves
total Born weight for each original coin tape at its occupied source clock. -/
theorem NativeSourceHistoryInputs.step_sum_bornWeight {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (j : ℕ) (hj : j < rounds)
    (ψ : QState (nativeSourceWidth P.n j)) :
    (∑ p : ScheduledHistoryReport P j, bornWeight (x.step S reference right P C₀ d κ L modes code clip anchor j p ψ)) = bornWeight ψ := by
  let first := markedOriginalStep P (2*j)
  let second := markedOriginalStep P (2*j+1)
  let core := nativeSourceLiveCore P.n j
  let next := placeSourceRound core second
  let i : Fin rounds := ⟨j,hj⟩
  let coins := fun k => rspAttemptCoinsAt S κ L bits k x.original
  let decoded (p : Qubits first.outW.length) := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes
    x.original x.tape (x.diagnostic i) reference code ((List.ofFn p).take clip)
  let selected := independentMarkedStaticContinuationSetting C₀ d j modes coins x.tape (x.twirl i) (x.phase i)
  let active := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape j) 0
  let before h := nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ h
  let msg := x.message S reference C₀ d κ L modes i true
  let cast := Fin.cast (placeSourceRound_report_length core second)
  change (∑ p : Qubits first.outW.length × (Bool × Qubits 9) × Qubits second.outW.length,
    bornWeight (x.step S reference right P C₀ d κ L modes code clip anchor j p ψ)) = _
  simp only [NativeSourceHistoryInputs.step,dif_pos hj]
  change (∑ p : Qubits first.outW.length × (Bool × Qubits 9) × Qubits second.outW.length,
    bornWeight (nativeMarkedRoundBranch next (anchor i) (decoded p.1) active p.2.1.1 selected msg p.2.1.2 (p.2.2 ∘ cast) (before p.1))) = _
  simp only [Fintype.sum_prod_type]
  refine Eq.trans ?_ (nativeChartResponse_sum_bornWeight core first (x.message S reference C₀ d κ L modes i false) ψ)
  apply Finset.sum_congr rfl
  intro raw _
  have reindex (good : Bool) (v : Qubits 9) :
      (∑ z : Qubits second.outW.length, bornWeight (nativeMarkedRoundBranch next (anchor i) (decoded raw) active good selected msg v
        (z ∘ cast) (before raw))) =
      ∑ z : Qubits next.outW.length, bornWeight (nativeMarkedRoundBranch next (anchor i) (decoded raw) active good selected msg v
        z (before raw)) := by
    let e := Equiv.arrowCongr (finCongr (placeSourceRound_report_length core second)).symm (Equiv.refl Bool)
    let f (z : Qubits next.outW.length) := bornWeight (nativeMarkedRoundBranch next (anchor i)
      (decoded raw) active good selected msg v z (before raw))
    have he (z : Qubits second.outW.length) : e z = z ∘ cast := rfl
    exact (Fintype.sum_congr _ _ (fun z => congrArg f (he z).symm)).trans (e.sum_comp f)
  simp_rw [reindex,nativeMarkedRoundBranch_sum_bornWeight]
  exact nativeMarkedSignedBranch_sum_bornWeight next (anchor i) (decoded raw) active (before raw)

/-- On a fixed tape, the full saved history of an occupied prefix has
unit mass, including every path that will ultimately reject. -/
theorem NativeSourceHistoryInputs.history_sum_bornWeight {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (t : ℕ) (ht : t ≤ rounds) :
    (∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
      bornWeight (nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t p)) = 1 := by
  let step := x.step S reference right P C₀ d κ L modes code clip anchor
  induction t with
  | zero =>
    change (∑ _ : Unit, bornWeight (zeroState P.n)) = 1
    simp [bornWeight_zeroState]
  | succ j ih =>
    change (∑ p : NativeArenaHistory (ScheduledHistoryReport P) j × ScheduledHistoryReport P j,
      bornWeight (step j p.2 (nativeArenaHistoryKet step (zeroState P.n) j p.1))) = 1
    rw [Fintype.sum_prod_type]
    simp only [step,x.step_sum_bornWeight S reference right P C₀ d κ L modes code clip anchor j ht]
    exact ih (Nat.le_of_succ_le ht)

end MarkedSourcePrepass

end QSampVerif.HNTest.NativeLabel
