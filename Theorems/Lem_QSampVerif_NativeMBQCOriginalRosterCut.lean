import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCutData

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

private theorem angles_start (rows cols k : ℕ) (a : mbqcOriginalCopyPublicAngle rows cols k) :
    mbqcOriginalCopyAngles rows cols k 1 (a,()) k = a := by
  simp only [mbqcOriginalCopyAngles,dif_pos (show k = k from rfl)]

private theorem ite_irrel {A : Type*} {p : Prop} (x y : A) (a b : Decidable p) :
    @ite A p a x y = @ite A p b x y :=
  congrArg (fun c => @ite A p c x y) (Subsingleton.elim a b)

/-- The literal full raw reply at a placed graph cut, averaged over
the consumed original two-bit pad, yields the exact joint density in
the same pad chart used by the global preparation reference. -/
theorem nativeMBQCOriginalRosterCut_average {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) :
    (mbqcOriginalRosterCutAt plans S hk cap mode s).HasAverage := by
  let D := mbqcOriginalRosterCutAt plans S hk cap mode s
  let word := NativeMeasuredWord D.width
  intro raw aux next G ψ a
  let i := mbqcOriginalEdgeCopy plans hk
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let angles := mbqcOriginalCopyAngles rows cols r 1 (a,())
  let E := mbqcOriginalRosterEdgeKeysBefore plans hk
  let F := mbqcOriginalRosterEdgeKeysAfter plans hk
  let b := F next
  let e := mbqcOriginalCopyFixedRawKeyStep (rows := rows) (cols := cols) (k := r)
    (mbqcOriginalEdgeCopy_at plans hk) cap (mode i) s raw
  have hA : angles r = a := angles_start rows cols r a
  have hKey (p : word × word) : ((D.keys raw).symm (next,a,p)).1 = E.symm
      ((mbqcOriginalCopyInverseKeyStep rows cols (mode i) r (angles r) p (D.select raw+p.1) b.1).1,b.2) := by
    change E.symm ((e.symm (b.1,a,p)).1,b.2) = _
    have he := mbqcOriginalCopyFixedRawKeyStep_inverse (rows := rows) (cols := cols) (k := r) (mbqcOriginalEdgeCopy_at plans hk)
      cap (mode i) angles s raw b.1 p
    rw [hA] at he
    rw [he,hA]
    rfl
  let E₀ := mbqcOriginalRosterEdgeBefore plans S hk
  let E₁ := mbqcOriginalRosterEdgeAfter plans S hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  have hMsg : D.message a = mbqcOriginalCopyPublicMessage rows cols angles r := rfl
  have hSelect : D.select = mbqcOriginalCopyProjectedRaw rows cols cap r s := rfl
  have hAccept : D.accept = mbqcOriginalCopyAccept rows cols (mode i) r := rfl
  have hCipher (q : word × word) : D.cipher raw a G q =
      (mbqcOriginalCopyCipherAdvance rows cols R cap angles r s raw (G.submatrix id E₀.symm) q).submatrix id E₁ := rfl
  have hClear (q : word × word) (d : word) : D.clear ψ q d =
      mbqcOriginalCopyPlainAdvance rows cols R (mode i) r (ψ ∘ E₀.symm) q d ∘ E₁ := rfl
  change (Fintype.card (word × word) : ℂ)⁻¹ • (∑ p : word × word, if D.select raw + p.1 ∈ D.accept then
    amplitudeDensity (answerOperator s (D.message a) raw *ᵥ
      (G *ᵥ (mbqcOriginalRosterPadBank (((D.keys raw).symm (next,a,p)).1) aux *ᵥ ψ))) else 0) =
    ∑ q : word × word, ∑ d ∈ D.accept,
      amplitudeDensity (D.cipher raw a G q *ᵥ (mbqcOriginalRosterPadBank next aux *ᵥ D.clear ψ q d))
  simp only [hKey,hMsg,hSelect,hAccept,hCipher,hClear]
  have hStep := nativeMBQCOriginalRosterStep_average (n := n) (k := k) (S := S)
    plans hk cap (mode i) angles s raw next aux G ψ
  refine Eq.trans ?_ (Eq.trans hStep ?_)
  · congr 1
    apply Finset.sum_congr rfl
    intro p _
    exact ite_irrel _ _ _ _
  · rfl

end QSampVerif
