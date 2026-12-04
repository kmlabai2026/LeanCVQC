import Theorems.Lem_QSampVerif_NativeSourceWindowClockIntertwine
import Theorems.Lem_QSampVerif_NativeSourceOriginalLabelChronology
import Theorems.Lem_QSampVerif_NativeSourceFixedClockValue

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The selected word and every unchanged retained mode use the
original reserved response at their own positions in the attempt clock. -/
noncomputable def nativeSourceWindowWordRetained (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (W : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder) (reference : Question 9) (axes : ℕ → SourceAxisRequest)
    (cut : Fin W.before.length) (mode : Fin W.before.length → SourcePhysicalPhaseMode)
    (word : PublicSourceResidualWord) (q : Question 9) (k i : ℕ) :
    NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) :=
  let first := nativeOriginalRetainedStep P W false
  let next := nativeOriginalRetainedStep P W true
  let choose := nativeWindowChoice reference decode anchor (fun j _ => axes j)
  let paths (j : Fin W.before.length) := nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val) (choose j.val) (mode j)
  let selected := nativeSourceWordKetStep cut.val S κ L (first cut.val) (next cut.val) (anchor cut.val) (axes cut.val) word q
  let kept := Function.update paths cut selected
  if hk : k < W.before.length then
    (nativeSourceSecondKetStep k (nativeOriginalSourceStep P k i true) (anchor k)).comp (kept ⟨k,hk⟩)
  else 0

/-- Read the original stopped word using the checked local replay
at every literal clock position. -/
theorem nativeSourceWindowWordReadout (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (keep : ℕ → Bool) (K N : ℕ) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (reference : Question 9)
    (axes : ℕ → SourceAxisRequest) (effect : List (Qubits 9) → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let W := rspSourceKeepWindows keep K N
    let count := W.before.length
    let rank := nativeSourceAttemptRank W
    let V := NativeSourceLabelState P.n
    ∀ (cut : Fin count) (mode : Fin count → SourcePhysicalPhaseMode)
      (word : PublicSourceResidualWord) (q : Question 9)
      (clock : ∀ i : Fin W.tagged.length, V (rank i.val) →ₗ[ℝ] V (rank (i.val+1))),
      let unretained k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
        (nativeOriginalSourceStep P k j true) decode (request j)
      let retained := nativeSourceWindowWordRetained P S κ L W anchor decode reference axes cut mode word q
      let read := nativeSourceLabelKetDensity P.n
      let U (k j : ℕ) := nativeSourceClockChannel (V := V) W clock j k k
      let R (k j : ℕ) := nativeSourceClockChannel (V := V) W clock j k (k+1)
      let initial : V 0 := Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))
      (∀ i : Fin W.tagged.length, (W.tagged.get i).2 = false →
        ∀ y, read (rank i.val) (unretained (rank i.val) i.val y) =
          U (rank i.val) i.val (read (rank i.val) y)) →
      (∀ i : Fin W.tagged.length, (W.tagged.get i).2 = true →
        ∀ y, read (rank i.val+1) (retained (rank i.val) i.val y) =
          R (rank i.val) i.val (read (rank i.val) y)) →
      nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request reference axes (effect ∘ nativeSourceLabels)
          cut mode word q =
        nativeSourceLabelObservable P.n count effect (nativeAttemptWindow (U count) W.after
          (dependentChronologicalApply V initial count (fun i =>
            (R i.val (W.before.get i).2).comp (nativeAttemptWindow (U i.val) (W.before.get i).1)))) := by
  intro W count rank V cut mode word q clock unretained retained read U R initial hU hR
  let H := NativeSourceKetHistory P.n
  let first := nativeOriginalRetainedStep P W false
  let next := nativeOriginalRetainedStep P W true
  let choice := nativeWindowChoice reference decode anchor (fun i _ => axes i)
  let paths (j : Fin count) := nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val) (choice j.val) (mode j)
  let selected := nativeSourceWordKetStep cut.val S κ L (first cut.val) (next cut.val) (anchor cut.val) (axes cut.val) word q
  let kept := Function.update paths cut selected
  let ket : H 0 := Finsupp.single ([],ψ) 1
  let observe := nativeSourceLabelObservable P.n count effect
  have hWin := nativeSourceWindowClockIntertwine (A := H) (B := V) keep K N ket read unretained retained clock hU hR
  have hKept (i : Fin count) : retained i.val (W.before.get i).2 =
      (nativeSourceSecondKetStep i.val (next i.val) (anchor i.val)).comp (kept i) := by
    simp only [retained,nativeSourceWindowWordRetained,next,nativeOriginalRetainedStep]
    rw [dif_pos i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    rfl
  have hInit : read 0 ket = initial := by
    simp only [read,ket,initial,nativeSourceLabelKetDensity,Finsupp.linearCombination_single,one_smul,nativeSourceLabels,List.map_nil]
  let after (x : H count) := read count (nativeAttemptWindow (unretained count) W.after x)
  let prior (i : Fin count) := nativeAttemptWindow (unretained i.val) (W.before.get i).1
  let stage (i : Fin count) := (retained i.val (W.before.get i).2).comp (prior i)
  let physical (i : Fin count) :=
    ((nativeSourceSecondKetStep i.val (next i.val) (anchor i.val)).comp (kept i)).comp (prior i)
  let run (L : ∀ i : Fin count, H i.val →ₗ[ℝ] H (i.val+1)) :=
    after (dependentChronologicalApply H ket count L)
  let result (x : V 0) := nativeAttemptWindow (U count) W.after
    (dependentChronologicalApply V x count (fun i => (R i.val (W.before.get i).2).comp
      (nativeAttemptWindow (U i.val) (W.before.get i).1)))
  have hClocks : run stage = result (read 0 ket) := hWin
  have hStage : stage = physical := funext (fun i => congrArg (fun L => L.comp (prior i)) (hKept i))
  have hReplay : run physical = result initial :=
    (congrArg run hStage.symm).trans (hClocks.trans (congrArg result hInit))
  have hWord := nativeSourceWindowPhysicalWordValue_labels P S κ L ψ W anchor decode request reference axes effect cut mode word q
  exact hWord.trans (congrArg observe hReplay)

end QSampVerif.HNTest.NativeLabel
