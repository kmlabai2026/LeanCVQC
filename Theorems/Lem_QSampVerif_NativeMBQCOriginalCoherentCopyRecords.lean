import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearHistory
import Theorems.Lem_QSampVerif_MBQCPrivateRecordFactors

set_option autoImplicit false
set_option maxHeartbeats 8100000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

/-- The full private decoded word on the varying-width original copy
clock, with a common basis for branches of different acceptance masks. -/
abbrev MBQCOriginalDecodedWords (m : ℕ → ℕ) (k h : ℕ) :=
  MBQCOriginalCopyChoices (W m) k h

/-- The copied private word is admitted precisely when each original
cut accepts its decoded row. Every other record receives zero amplitude. -/
def mbqcOriginalDecodedWordsPass (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j)) :
    (k h : ℕ) → MBQCOriginalDecodedWords m k h → Prop
  | _,0,_ => True
  | k,h+1,(d,t) => d ∈ accept k ∧ mbqcOriginalDecodedWordsPass m accept (k+1) h t

/-- The original chronological clear replay with a fully specified
decoded tape, prior to applying its original checks to the record. -/
def mbqcOriginalDecodedWordsRun {X : ℕ → Type*} (m : ℕ → ℕ)
    (next : ∀ j, X j → W m j × W m j → W m j → Bool → X (j+1)) :
    (k h : ℕ) → FutureUseMasks m k h → MBQCOriginalDecodedWords m k h →
      MBQCOriginalCopyChoices (fun _ => Bool) k h → X k → X (physicalReadPathEnd k h)
  | _,0,_,_,_,u => u
  | k,h+1,(q,qs),(d,ds),(b,bs),u =>
    mbqcOriginalDecodedWordsRun m next (k+1) h qs ds bs (next k u q d b)

/-- Retaining every original private decoded word in its own orthogonal
coordinate preserves the conditional clear norm bound. The full basis
is determined by the public widths, while strict masks are applied
inside the clear vector. -/
theorem mbqcOriginalDecodedWordsRecord_mass_le {X A : ℕ → Type*} [∀ j, Fintype (A j)]
    (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j))
    (next : ∀ j, X j → W m j × W m j → W m j → Bool → X (j+1))
    (clear : ∀ j, X j → A j → ℂ) (k h : ℕ)
    (hNext : ∀ j, k ≤ j → j < k+h → ∀ u q b,
      (∑ d ∈ accept j, bornWeight (clear (j+1) (next j u q d b))) ≤ bornWeight (clear j u))
    (q : FutureUseMasks m k h) (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : X k) :
    let branch (d : MBQCOriginalDecodedWords m k h) := clear (physicalReadPathEnd k h)
      (mbqcOriginalDecodedWordsRun m next k h q d b u)
    bornWeight (decodedCopyVector (fun d => decide (mbqcOriginalDecodedWordsPass m accept k h d)) branch) ≤
      bornWeight (clear k u) := by
  induction h generalizing k with
  | zero =>
    intro branch
    have hPass (d : MBQCOriginalDecodedWords m k 0) : mbqcOriginalDecodedWordsPass m accept k 0 d := trivial
    rw [bornWeight_decodedCopyVector]
    change (∑ d : Unit, if decide (mbqcOriginalDecodedWordsPass m accept k 0 d) then bornWeight (clear k u) else 0) ≤ _
    simp only [decide_eq_true_eq,Fintype.sum_unique]
    rw [if_pos (hPass (default : Unit))]
  | succ h ih =>
    intro branch
    obtain ⟨q,qs⟩ := q
    obtain ⟨b,bs⟩ := b
    simp only [bornWeight_decodedCopyVector,decide_eq_true_eq]
    let Tail := MBQCOriginalDecodedWords m (k+1) h
    let eval (d : W m k) (ds : Tail) := bornWeight (clear (physicalReadPathEnd (k+1) h)
      (mbqcOriginalDecodedWordsRun m next (k+1) h qs ds bs (next k u q d b)))
    let good (ds : Tail) := mbqcOriginalDecodedWordsPass m accept (k+1) h ds
    let f (d : W m k) := ∑ ds : Tail, if good ds then eval d ds else 0
    change (∑ r : W m k × Tail, if mbqcOriginalDecodedWordsPass m accept k (h+1) r then eval r.1 r.2 else 0) ≤ _
    rw [Fintype.sum_prod_type]
    have hGroup (d : W m k) :
        (∑ ds : Tail, if mbqcOriginalDecodedWordsPass m accept k (h+1) (d,ds) then eval d ds else 0) =
          if d ∈ accept k then f d else 0 := by
      by_cases hd : d ∈ accept k
      · simp only [mbqcOriginalDecodedWordsPass,hd,true_and,if_true,f,good]
      · simp only [mbqcOriginalDecodedWordsPass,hd,false_and,if_false,Finset.sum_const_zero]
    simp only [hGroup,← Finset.sum_filter]
    have hFilter : (Finset.univ.filter (fun d : W m k => d ∈ accept k)) = accept k := by
      ext d
      simp
    rw [hFilter]
    calc
      _ ≤ ∑ d ∈ accept k, bornWeight (clear (k+1) (next k u q d b)) := by
        apply Finset.sum_le_sum
        intro d _
        have ht := ih (k+1) (fun j hj hJ => hNext j (by omega) (by omega)) qs bs (next k u q d b)
        simp only [bornWeight_decodedCopyVector,decide_eq_true_eq] at ht
        exact ht
      _ ≤ _ := hNext k le_rfl (by omega) u q b

/-- The original charged copy's retained clear output and copied private
rows form one subnormalized local vector for every fixed Pauli and
Fourier tape, with no dependence on the original output pad. -/
theorem mbqcOriginalCopyCoherentRecordedClear_mass_le {n rows cols : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angle : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (k h : ℕ) (hk : k+h ≤ (brickworkEdges rows cols).length)
    (q : FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : MBQCOriginalCopyCoherentSide n rows cols Unit k) :
    let m := mbqcOriginalCopyMeasuredWidth rows cols
    let accept := mbqcOriginalCopyAccept rows cols mode
    let next (j : ℕ) (v : MBQCOriginalCopyCoherentSide n rows cols Unit j)
        (p : W m j × W m j) (d : W m j) (c : Bool) :=
      mbqcOriginalCopyCoherentAdvance v cap (step j) (raw j) mode angle p d c
    let branch (d : MBQCOriginalDecodedWords m k h) := (mbqcOriginalDecodedWordsRun m next k h q d b u).clear
    bornWeight (decodedCopyVector (fun d => decide (mbqcOriginalDecodedWordsPass m accept k h d)) branch) ≤
      bornWeight u.clear := by
  intro m accept next branch
  refine mbqcOriginalDecodedWordsRecord_mass_le m accept next (fun _ v => v.clear) k h ?_ q b u
  intro j hj hJ v p c
  exact mbqcOriginalCopyCoherentAdvance_clear_mass_le (hJ.trans_le hk) v cap (step j) (raw j) mode angle p c

end

end QSampVerif
