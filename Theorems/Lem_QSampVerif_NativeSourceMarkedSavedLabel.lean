import Theorems.Lem_QSampVerif_NativeSourceMarkedRawReplay

set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 2550000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private theorem signedBranch_label_blank {n : ℕ} (next : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting)
    (active good : Bool) (ψ : QState n) (x : Qubits (regularTagWidth n)) (i : Fin 9)
    (hx : x ((retainedLabelLayout n).report i) = true) :
    MarkedKeepLayout.signedBranch next anchor decoded active good ψ x = 0 := by
  let label := retainedLabelLayout n
  let wire := label.report i
  let initial := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ ψ)
  let projected := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 initial (List.finRange 9)
  have hBlank (z : Qubits (regularTagWidth n)) (hz : z wire = true) : initial z = 0 := by
    let j : Fin regularTagCount := Fin.castLE (by decide : 10 ≤ regularTagCount) i.succ
    exact retainedSignedDataChart_clean _ z j hz
  have hProject : projected x = 0 :=
    applySiteEffects_zero_track _ _ _ _ wire (label.reportOffData i) initial hBlank x hx
  change (if x (retainedDefectWire n) then 0 else
    if active then (if good then projected else initial - projected) x else if good then 0 else initial x) = 0
  have hInitial : initial x = 0 := hBlank x hx
  cases active <;> cases good <;> simp only [Bool.false_eq_true,if_false,if_true,hInitial,hProject,Pi.sub_apply,sub_zero,ite_self]

private theorem savedContinuation_word {n : ℕ} (t : MarkedContinuationSetting) (f : SourceDefectFamily)
    (ht : t.policy = .paired f) (hSaved : markedReconstructsLabel (.paired f) = false) : t.word n = [] := by
  have hForce : f.1.1 = none := by
    cases h : f.1.1 with
    | none => rfl
    | some i => simp only [markedReconstructsLabel,h,Option.isSome_some,Bool.true_or,Bool.true_eq_false] at hSaved
  simp only [MarkedContinuationSetting.word,nativeMarkedContinuationWord,ht,nativeMarkedMemoryWord,hForce,
    Option.elim_none,hSaved,Bool.false_eq_true,if_false,List.nil_append]

/-- For a paired call that retains its old label, the report register
stays blank for an arbitrary incoming state and either positive side. -/
theorem nativeMarkedReset_savedLabel_zero {n : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (good : Bool) (t : MarkedContinuationSetting) (f : SourceDefectFamily)
    (ht : t.policy = .paired f) (hSaved : markedReconstructsLabel (.paired f) = false)
    (report : Qubits 9) (hReport : report ≠ fun _ => false) (ψ : QState n) :
    resetMarkedReport report (runLayered (t.word n) (MarkedKeepLayout.signedBranch next anchor decoded true good ψ)) = 0 := by
  let ket := MarkedKeepLayout.signedBranch next anchor decoded true good ψ
  have hBit : ∃ i, report i = true := by
    by_contra h
    apply hReport
    funext i
    cases hi : report i
    · rfl
    · exact (h ⟨i,hi⟩).elim
  obtain ⟨i,hi⟩ := hBit
  have hReset : resetMarkedReport report ket = 0 := by
    funext x
    unfold resetMarkedReport
    split
    · change ket (Steane.replaceBits (retainedLabelLayout n).report x report) = 0
      apply signedBranch_label_blank next anchor decoded true good ψ _ i
      exact (Steane.replaceBits_inside (retainedLabelLayout n).report x report i).trans hi
    · rfl
  have hWord : t.word n = [] := savedContinuation_word t f ht hSaved
  rw [hWord]
  exact hReset

end QSampVerif.HNTest.NativeLabel
