import Theorems.Lem_QSampVerif_NativeMBQCOriginalChargedClearProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCoherentStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyPlainProduct

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Word (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev V (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev Row (rows cols k : ℕ) := V rows cols k → Bool

private theorem horizontalCopyCoherent_product {n rows cols k row col : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal row col))
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols Unit k) ℂ)
    (u : Row rows cols k → ℂ) (η : S → ℂ) (f : V rows cols k → MBQCOriginalKeyCharacter)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (q : NativeMeasuredWord 1 × NativeMeasuredWord 1) (d : NativeMeasuredWord 1) (b : Bool) :
    let L : MBQCOriginalCopyCoherentSide n rows cols S k := ⟨G,fun p => u p.1 * η p.2,f⟩
    let R : MBQCOriginalCopyCoherentSide n rows cols Unit k := ⟨K,fun p => u p.1,f⟩
    (L.horizontal h cap s raw mode δ q d b).clear =
      fun p => (R.horizontal h cap s raw mode δ q d b).clear (p.1,()) * η p.2 := by
  intro L R
  let Other := {v : V rows cols (k+1) // v ≠ mbqcOriginalHorizontalRight h} → Bool
  let E := mbqcOriginalHorizontalInputChart h S
  let E₁ := mbqcOriginalHorizontalInputChart h Unit
  let F := mbqcOriginalHorizontalOutputChart h S
  let F₁ := mbqcOriginalHorizontalOutputChart h Unit
  let ξ (x : NativeMeasuredWord 1 × (Bool × Other)) := u (E₁.symm (x.1,x.2.1,x.2.2,())).1
  let j := mbqcOriginalHorizontalRight h
  let χ := f (mbqcOriginalHorizontalLeft h)
  let τ := f (mbqcOriginalHorizontalSurvivors h j).val
  have hIn : L.clear ∘ E.symm = fun p : NativeMeasuredWord 1 × (Bool × (Other × S)) =>
      ξ (p.1,p.2.1,p.2.2.1) * η p.2.2.2 := by
    funext p
    obtain ⟨a,y,t,s⟩ := p
    have hChart : E.symm (a,y,t,s) = ((E₁.symm (a,y,t,())).1,s) :=
      mbqcOriginalHorizontalInputChart_reference h S a y t s
    simp only [Function.comp_apply,hChart,L,ξ]
  have hIn₁ : R.clear ∘ E₁.symm = fun p : NativeMeasuredWord 1 × (Bool × (Other × Unit)) =>
      ξ (p.1,p.2.1,p.2.2.1) * (fun _ : Unit => (1 : ℂ)) p.2.2.2 := by
    funext p
    obtain ⟨a,y,t,⟨⟩⟩ := p
    simp only [Function.comp_apply,R,ξ,mul_one]
  funext p
  obtain ⟨w,t⟩ := p
  let a := (F₁ (w,())).1
  let r := (F₁ (w,())).2.1
  have hOut : F (w,t) = (a,r,t) := rfl
  have hOut₁ : F₁ (w,()) = (a,r,()) := rfl
  let _ : Fintype Other := Fintype.ofFinite _
  have hS : (Fintype.ofFinite (Other × S)) = (inferInstance : Fintype (Other × S)) := Subsingleton.elim _ _
  have hUnit : (Fintype.ofFinite (Other × Unit)) = (inferInstance : Fintype (Other × Unit)) := Subsingleton.elim _ _
  change (@mbqcOriginalHorizontalCharacterClear (Other × S) (Fintype.ofFinite _) inferInstance
      mode (L.clear ∘ E.symm) χ τ b q d) (F (w,t)) =
    (@mbqcOriginalHorizontalCharacterClear (Other × Unit) (Fintype.ofFinite _) inferInstance
      mode (R.clear ∘ E₁.symm) χ τ b q d) (F₁ (w,())) * η t
  rw [hIn,hIn₁,hOut,hOut₁,hS,hUnit]
  have hU := mbqcOriginalHorizontalCharacterClear_product mode ξ (fun _ : Unit => (1 : ℂ)) χ τ b q d a r ()
  rw [mbqcOriginalHorizontalCharacterClear_product,hU,mul_one]

/-- A genuine original coherent copy update carries any reference
factor unchanged. This includes one addressed original horizontal
Fourier part and both original physical edge types. -/
theorem mbqcOriginalCopyCoherentAdvance_clear_product {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols Unit k) ℂ)
    (u : Row rows cols k → ℂ) (η : S → ℂ) (f : V rows cols k → MBQCOriginalKeyCharacter)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : Word rows cols k × Word rows cols k) (d : Word rows cols k) (b : Bool) :
    let L : MBQCOriginalCopyCoherentSide n rows cols S k := ⟨G,fun p => u p.1 * η p.2,f⟩
    let R : MBQCOriginalCopyCoherentSide n rows cols Unit k := ⟨K,fun p => u p.1,f⟩
    (mbqcOriginalCopyCoherentAdvance L cap s raw mode angles q d b).clear =
      fun p => (mbqcOriginalCopyCoherentAdvance R cap s raw mode angles q d b).clear (p.1,()) * η p.2 := by
  intro L R
  have hGet := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k] with
  | horizontal r c =>
    have h := hGet.trans (congrArg some he)
    let e := mbqcOriginalCopyHorizontalWord h
    rw [mbqcOriginalCopyCoherentAdvance_horizontal h,mbqcOriginalCopyCoherentAdvance_horizontal h]
    exact horizontalCopyCoherent_product h G K u η f cap s raw (mode r c) (mbqcOriginalCopyAngleAt rows cols angles k) (e q.1,e q.2) (e d) b
  | vertical r c =>
    have h := hGet.trans (congrArg some he)
    rw [mbqcOriginalCopyCoherentAdvance_vertical h,mbqcOriginalCopyCoherentAdvance_vertical h]
    cases b
    · have hProd := mbqcOriginalCopyPlainAdvance_product hk mode u η q d
      simp only [mbqcOriginalCopyPlainAdvance_vertical h] at hProd
      exact hProd
    · funext p
      simp only [MBQCOriginalCopyCoherentSide.vertical,if_true,Pi.zero_apply,zero_mul]

end

end QSampVerif
