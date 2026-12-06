import Theorems.Lem_QSampVerif_NativeMBQCOriginalAddressedRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorAdvance

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 12400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Word {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

theorem mbqcOriginalRosterCuts_eq_cutAt {n k : ℕ} (plans : List MBQCCopyPlan) {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) :
    mbqcOriginalRosterCuts plans S cap mode step k = mbqcOriginalRosterCutAt plans S hk cap mode (step k) := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]

/-- The original factored clear and charge state on a specific decoded
letter, updating only its addressed copy. Every other copy receives
its independent singleton record and retains exactly its old factor. -/
def mbqcOriginalRecordedFactorAdvance {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (angle : ∀ k, (mbqcOriginalRosterCuts plans S cap mode step k).Angle)
    (pauli : ∀ k, Word (mbqcOriginalRosterCuts plans S cap mode step k) × Word (mbqcOriginalRosterCuts plans S cap mode step k))
    (bit : ℕ → Bool) (k : ℕ) (i : Fin plans.length)
    (u : MBQCOriginalCopyFactor plans k i)
    (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner plans)
      (fun k => (mbqcOriginalRosterCuts plans S cap mode step k).width) k i) :
    MBQCOriginalCopyFactor plans (k+1) i := by
  by_cases hk : k < mbqcPlanEdgeRounds plans
  · let j := mbqcOriginalEdgeCopy plans hk
    by_cases hi : i = j
    · subst i
      let h := mbqcOriginalRosterCuts_eq_cutAt (S := S) plans hk cap mode step
      let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
      let E := Equiv.cast (congrArg Word h)
      let hOwner := mbqcOriginalGraphRecordOwner_of_lt plans hk
      let row : Word C := E ((Equiv.cast (show
        MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner plans)
          (fun k => (mbqcOriginalRosterCuts plans S cap mode step k).width) k j =
          Word (mbqcOriginalRosterCuts plans S cap mode step k) from if_pos hOwner)) d)
      exact mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode (step k) (raw k)
        ((congrArg MBQCOriginalRosterCut.Angle h).mp (angle k))
        (E (pauli k).1,E (pauli k).2) row (bit k) u
    · exact mbqcOriginalRosterIdleFactor plans hk i hi u
  · exact ⟨0,0⟩

/-- One exact original chronological cut agrees with the independent
recorded local factor update on its native full decoded word. -/
theorem mbqcOriginalRosterCuts_recordedFactors {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (v : ∀ j, MBQCOriginalCopyFactor plans k j) (η : S → ℂ)
    (d : Word (mbqcOriginalRosterCuts plans S cap mode step k)) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let i := mbqcOriginalEdgeCopy plans hk
    let next j := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit k j (v j)
      (mbqcOriginalAddressedWord_split (mbqcOriginalGraphRecordOwner plans) m k i
        (mbqcOriginalGraphRecordOwner_of_lt plans hk) d j)
    let u : MBQCOriginalRosterCoherentSide n plans S k :=
      ⟨G,mbqcOriginalRosterClearProduct (fun j => (v j).clear) η,fun j => (v j).charge⟩
    let out := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle k u (pauli k) d (bit k)
    out.clear = mbqcOriginalRosterClearProduct (fun j => (next j).clear) η ∧ out.charge = fun j => (next j).charge := by
  intro m i next u out
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  let hCut : D = C := mbqcOriginalRosterCuts_eq_cutAt (S := S) plans hk cap mode step
  let E := Equiv.cast (congrArg Word hCut)
  let a : C.Angle := (congrArg MBQCOriginalRosterCut.Angle hCut).mp (angle k)
  let q : Word C × Word C := (E (pauli k).1,E (pauli k).2)
  let d₀ : Word C := E d
  let c := bit k
  let law : C.CoherentLaw (raw k) := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) (raw k),
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) (raw k)⟩
  have hTransport (X : MBQCOriginalRosterCut plans S k (step k)) (h : X = C)
      (x : X.Angle) (q : Word X × Word X) (d : Word X) :
      ((h.symm ▸ law : X.CoherentLaw (raw k)).nextSide x u q d c) =
        law.nextSide ((congrArg MBQCOriginalRosterCut.Angle h).mp x) u
          (Equiv.cast (congrArg Word h) q.1,Equiv.cast (congrArg Word h) q.2)
          (Equiv.cast (congrArg Word h) d) c := by
    subst X
    cases q
    rfl
  have hOut : out = mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) (raw k) a u q d₀ c := by
    unfold out mbqcOriginalRosterCoherentAdvance
    rw [dif_pos hk]
    exact hTransport D hCut (angle k) (pauli k) d
  let active := mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode (step k) (raw k) a q d₀ c (v i)
  let idle (j : {j : Fin plans.length // j ≠ i}) := mbqcOriginalRosterIdleFactor plans hk j.val j.property (v j.val)
  let split := Equiv.piSplitAt i (MBQCOriginalCopyFactor plans (k+1))
  let f := split.symm (active,idle)
  have hFields : split f = (active,idle) := Equiv.apply_symm_apply split _
  have hF : f = next := by
    funext j
    by_cases hj : j = i
    · subst j
      have hAct : f i = active := congrArg Prod.fst hFields
      rw [hAct]
      unfold next mbqcOriginalRecordedFactorAdvance
      simp only [dif_pos hk]
      rw [dif_pos (show i = mbqcOriginalEdgeCopy plans hk from rfl)]
      simp only [mbqcOriginalAddressedWord_split_focus]
      let Dword := MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner plans) m k i
      let pack : Dword ≃ Word D := Equiv.cast (show Dword = Word D from
        if_pos (mbqcOriginalGraphRecordOwner_of_lt plans hk))
      change active = mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode (step k) (raw k)
        a q (E (pack (pack.symm d))) c (v i)
      rw [Equiv.apply_symm_apply]
    · let j₀ : {j : Fin plans.length // j ≠ i} := ⟨j,hj⟩
      have hIdle : f j = idle j₀ := congrFun (congrArg Prod.snd hFields) j₀
      rw [hIdle]
      unfold next mbqcOriginalRecordedFactorAdvance
      simp only [dif_pos hk]
      rw [dif_neg (show j ≠ mbqcOriginalEdgeCopy plans hk from hj)]
  rw [hOut,← hF]
  exact mbqcOriginalRosterCutAt_coherentFactors (S := S) plans hk cap mode (step k) (raw k) a G v η q d₀ c

/-- The complete original graph path has the exact clear product on its
separate local records, with every physical source charge. Each local
factor can be evaluated with only the private word of its own copy. -/
theorem mbqcOriginalRosterDecodedWords_recordedFactors {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, Word (mbqcOriginalRosterCuts plans S cap mode step j) × Word (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (v : ∀ i, MBQCOriginalCopyFactor plans k i) (η : S → ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct (fun i => (v i).clear) η)
    (hCharge : w.charge = fun i => (v i).charge) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let valid (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : ∃ i, mbqcOriginalGraphRecordOwner plans j = some i :=
      ⟨mbqcOriginalEdgeCopy plans (hj.trans_le hTime),mbqcOriginalGraphRecordOwner_of_lt plans (hj.trans_le hTime)⟩
    ∀ (d : MBQCOriginalDecodedWords m k h),
    let q := MBQCOriginalCopyChoices.padTape pauli k h
    let b := MBQCOriginalCopyChoices.ofFunction bit k h
    let out := mbqcOriginalDecodedWordsRun m advance k h q d b w
    let split := mbqcOriginalAddressedRecords owner m k h valid d
    let f i := mbqcOriginalAddressedRecordRun owner m next i k h (split i) (v i)
    out.clear = mbqcOriginalRosterClearProduct (fun i => (f i).clear) η ∧ out.charge = fun i => (f i).charge := by
  let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
  let owner := mbqcOriginalGraphRecordOwner plans
  let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
  let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
  have hRun (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
      (w : MBQCOriginalRosterCoherentSide n plans S k) (v : ∀ i, MBQCOriginalCopyFactor plans k i)
      (hClear : w.clear = mbqcOriginalRosterClearProduct (fun i => (v i).clear) η)
      (hCharge : w.charge = fun i => (v i).charge) (d : MBQCOriginalDecodedWords m k h) :
      let valid (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : ∃ i, mbqcOriginalGraphRecordOwner plans j = some i :=
        ⟨mbqcOriginalEdgeCopy plans (hj.trans_le hTime),mbqcOriginalGraphRecordOwner_of_lt plans (hj.trans_le hTime)⟩
      let q := MBQCOriginalCopyChoices.padTape pauli k h
      let b := MBQCOriginalCopyChoices.ofFunction bit k h
      let out := mbqcOriginalDecodedWordsRun m advance k h q d b w
      let f := mbqcOriginalAddressedGlobalRun owner m next k h valid d v
      out.clear = mbqcOriginalRosterClearProduct (fun i => (f i).clear) η ∧ out.charge = fun i => (f i).charge := by
    induction h generalizing k with
    | zero => exact ⟨hClear,hCharge⟩
    | succ h ih =>
      obtain ⟨d,ds⟩ := d
      have hk : k < mbqcPlanEdgeRounds plans := by omega
      let j := mbqcOriginalEdgeCopy plans hk
      let witness : ∃ i, owner k = some i := ⟨j,mbqcOriginalGraphRecordOwner_of_lt plans hk⟩
      let exactCopy := Classical.choose witness
      have originalCopy : exactCopy = j := Option.some.inj
        ((Classical.choose_spec witness).symm.trans (mbqcOriginalGraphRecordOwner_of_lt plans hk))
      let letter := mbqcOriginalAddressedWord_split owner m k exactCopy (Classical.choose_spec witness) d
      have hLetter (i : Fin plans.length) (hi : owner k = some i) (he : i = j) :
          mbqcOriginalAddressedWord_split owner m k i hi d =
            mbqcOriginalAddressedWord_split owner m k j (mbqcOriginalGraphRecordOwner_of_lt plans hk) d := by
        subst i
        rfl
      let f i := next k i (v i) (letter i)
      let out := advance k w (pauli k) d (bit k)
      let W₀ : MBQCOriginalRosterCoherentSide n plans S k :=
        ⟨w.cipher,mbqcOriginalRosterClearProduct (fun i => (v i).clear) η,fun i => (v i).charge⟩
      have hW : w = W₀ := by
        change w = ⟨w.cipher,_,_⟩
        rw [← hClear,← hCharge]
      have hs := mbqcOriginalRosterCuts_recordedFactors plans hk cap mode step raw angle pauli bit w.cipher v η d
      let letter₀ := mbqcOriginalAddressedWord_split owner m k j (mbqcOriginalGraphRecordOwner_of_lt plans hk) d
      have hSame : letter = letter₀ := hLetter exactCopy (Classical.choose_spec witness) originalCopy
      change (advance k W₀ (pauli k) d (bit k)).clear =
          mbqcOriginalRosterClearProduct (fun i => (next k i (v i) (letter₀ i)).clear) η ∧
        (advance k W₀ (pauli k) d (bit k)).charge = fun i => (next k i (v i) (letter₀ i)).charge at hs
      rw [← hSame] at hs
      change (advance k W₀ (pauli k) d (bit k)).clear = mbqcOriginalRosterClearProduct (fun i => (f i).clear) η ∧
        (advance k W₀ (pauli k) d (bit k)).charge = fun i => (f i).charge at hs
      rw [← hW] at hs
      exact ih (k+1) (by omega) out f hs.1 hs.2 ds
  intro m₀ owner₀ next₀ advance₀ valid d q b out split f
  have hs := hRun k h hTime w v hClear hCharge d
  let g := mbqcOriginalAddressedGlobalRun owner m next k h valid d v
  have hg : g = f := funext fun i => mbqcOriginalAddressedGlobalRun_record owner m next k h valid d v i
  change out.clear = mbqcOriginalRosterClearProduct (fun i => (g i).clear) η ∧ out.charge = fun i => (g i).charge at hs
  rw [hg] at hs
  exact hs

end

end QSampVerif
