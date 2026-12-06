import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedGauged
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalRecordedProduct

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 12200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev Basis (A S : Type*) := (A → Bool) × S
private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem strictSum_recordedProduct {M C : Type*} [AddCommMonoid M] [Zero C]
    (m : ℕ → ℕ) (accept : ∀ j, Finset (NativeMeasuredWord (m j))) (k h : ℕ)
    (combine : C → C → M) (left right leftRecorded rightRecorded : MBQCOriginalDecodedWords m k h → C)
    (hZero : ∀ c, combine 0 c = 0)
    (hL : ∀ d, (if mbqcOriginalDecodedWordsPass m accept k h d then left d else 0) = leftRecorded d)
    (hR : ∀ d, (if mbqcOriginalDecodedWordsPass m accept k h d then right d else 0) = rightRecorded d) :
    (∑ d : NativeFramedOutcomes m accept k h,
        let p := (mbqcOriginalStrictRecordEquiv m accept k h d).val
        combine (left p) (right p)) = ∑ d, combine (leftRecorded d) (rightRecorded d) := by
  rw [mbqcOriginalStrictRecord_sum m accept k h (fun p => combine (left p) (right p))]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← hL d,← hR d]
  by_cases hs : mbqcOriginalDecodedWordsPass m accept k h d
  · simp only [if_pos hs]
  · simp only [if_neg hs,hZero]

/-- The strictly accepted original graph records can be summed as
independent copied clear records at the actual selected terminal. Both
arms keep their physical Pauli and Fourier coefficients and the
original terminal ciphertext response, which is shared across all
private decoded records. -/
theorem mbqcOriginalRosterSelectedRecord_sum {n k h : ℕ} {A S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b c : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide n plans S k)
    (a f : ∀ i, MBQCOriginalCopyFactor plans k i) (η ξ : S → ℂ)
    (hU : u.clear = mbqcOriginalRosterClearProduct (fun i => (a i).clear) η)
    (hV : v.clear = mbqcOriginalRosterClearProduct (fun i => (f i).clear) ξ)
    (hUC : u.charge = fun i => (a i).charge) (hVC : v.charge = fun i => (f i).charge)
    (selected : A ↪ Rows plans) (τ : Rows plans → ZMod 4)
    (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (response : Matrix (Qubits n) (Qubits n) ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let owner := mbqcOriginalGraphRecordOwner plans
    let _valid (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : ∃ i, owner j = some i :=
      ⟨mbqcOriginalEdgeCopy plans (hj.trans_le hTime),mbqcOriginalGraphRecordOwner_of_lt plans (hj.trans_le hTime)⟩
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    let q := MBQCOriginalCopyChoices.padTape pauli k h
    let B := MBQCOriginalCopyChoices.ofFunction b k h
    let C := MBQCOriginalCopyChoices.ofFunction c k h
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let next (w : MBQCOriginalRosterCoherentSide n plans S k) (s : MBQCOriginalCopyChoices (fun _ => Bool) k h)
        (d : MBQCOriginalDecodedWords m k h) := mbqcOriginalDecodedWordsRun m advance k h q d s w
    let default := MBQCOriginalCopyChoices.ofFunction (fun _ => 0 : ∀ j, NativeMeasuredWord (m j)) k h
    let K (w : MBQCOriginalRosterCoherentSide n plans S (physicalReadPathEnd k h)) :=
      (response * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let G := mbqcOriginalTerminalSelectedOperator selected τ (K (next u B default)) (F (next u B default).charge)
    let H := mbqcOriginalTerminalSelectedOperator selected τ (K (next v C default)) (F (next v C default).charge)
    let L (record : ∀ i, MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h)
        (x : Basis (Rows plans) S) :=
      (∏ i, mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i (hCols i) (a i)
        (record i,fun j => x.1 ⟨i,j⟩)) * η x.2
    let R (record : ∀ i, MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h)
        (x : Basis (Rows plans) S) :=
      (∏ i, mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli c hEnd i (hCols i) (f i)
        (record i,fun j => x.1 ⟨i,j⟩)) * ξ x.2
    (∑ d : NativeFramedOutcomes m accept k h,
      let left := nativeOriginalCoherentSidePath m accept advance k h q d B u
      let right := nativeOriginalCoherentSidePath m accept advance k h q d C v
      mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K left) (K right)
        (left.clear ∘ E.symm) (right.clear ∘ E.symm) (F left.charge) (F right.charge)) =
      ∑ record : ∀ i, MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h,
        mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli p aux) G H (L record) (R record) := by
  intro D m accept owner valid E F q B C advance next default K G H L R
  let split := mbqcOriginalAddressedRecords owner m k h valid
  let frame := mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli p aux) G H
  let clear (w : MBQCOriginalRosterCoherentSide n plans S (physicalReadPathEnd k h)) :=
    mbqcOriginalTerminalCharacterGauge (F w.charge) *ᵥ (w.clear ∘ E.symm)
  have hPoint (d : NativeFramedOutcomes m accept k h) :
      let x := nativeOriginalCoherentSidePath m accept advance k h q d B u
      let y := nativeOriginalCoherentSidePath m accept advance k h q d C v
      let t := (mbqcOriginalStrictRecordEquiv m accept k h d).val
      mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K x) (K y)
        (x.clear ∘ E.symm) (y.clear ∘ E.symm) (F x.charge) (F y.charge) = frame (clear (next u B t)) (clear (next v C t)) := by
    intro x y t
    have hx : x = next u B t := nativeOriginalCoherentSidePath_eq_decodedWordsRun m accept advance k h q d B u
    have hy : y = next v C t := nativeOriginalCoherentSidePath_eq_decodedWordsRun m accept advance k h q d C v
    obtain ⟨hUL,hUC'⟩ := mbqcOriginalRosterDecodedWords_cipherFrame plans cap mode step raw angle k h hTime u u rfl rfl q t default B
    obtain ⟨hVR,hVC'⟩ := mbqcOriginalRosterDecodedWords_cipherFrame plans cap mode step raw angle k h hTime v v rfl rfl q t default C
    have hG : mbqcOriginalTerminalSelectedOperator selected τ (K x) (F x.charge) = G := by
      change (next u B t).cipher = (next u B default).cipher at hUL
      change (next u B t).charge = (next u B default).charge at hUC'
      simp only [K,G,hx,hUL,hUC']
    have hH : mbqcOriginalTerminalSelectedOperator selected τ (K y) (F y.charge) = H := by
      change (next v C t).cipher = (next v C default).cipher at hVR
      change (next v C t).charge = (next v C default).charge at hVC'
      simp only [K,H,hy,hVR,hVC']
    have he := mbqcOriginalTerminalSelectedCoherentAt_gauged selected τ p aux (K x) (K y)
      (x.clear ∘ E.symm) (y.clear ∘ E.symm) (F x.charge) (F y.charge)
    rw [hG,hH] at he
    exact he.trans (by unfold frame clear; rw [hx,hy])
  have hL (d : MBQCOriginalDecodedWords m k h) :
      (if mbqcOriginalDecodedWordsPass m accept k h d then clear (next u B d) else 0) = L (split d) :=
    mbqcOriginalRosterTerminalRecordedProduct plans cap mode step raw angle pauli b hTime hEnd hCols u a η hU hUC d
  have hR (d : MBQCOriginalDecodedWords m k h) :
      (if mbqcOriginalDecodedWordsPass m accept k h d then clear (next v C d) else 0) = R (split d) :=
    mbqcOriginalRosterTerminalRecordedProduct plans cap mode step raw angle pauli c hTime hEnd hCols v f ξ hV hVC d
  calc
    _ = ∑ d : NativeFramedOutcomes m accept k h,
        let t := (mbqcOriginalStrictRecordEquiv m accept k h d).val
        frame (clear (next u B t)) (clear (next v C t)) := Finset.sum_congr rfl (fun d _ => hPoint d)
    _ = ∑ d : MBQCOriginalDecodedWords m k h, frame (L (split d)) (R (split d)) :=
      strictSum_recordedProduct m accept k h frame (fun t => clear (next u B t)) (fun t => clear (next v C t))
        (L ∘ split) (R ∘ split) (mbqcOriginalTerminalSelectedGauged_zero_left selected _ G H) hL hR
    _ = _ := split.sum_comp (fun r => frame (L r) (R r))

end

end QSampVerif
