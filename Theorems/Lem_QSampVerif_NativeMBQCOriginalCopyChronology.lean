import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep
import Theorems.Lem_QSampVerif_NativeFourFramedSuffix

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev Pad (rows cols k : ℕ) := W rows cols k × W rows cols k
private abbrev Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key

/-- Each original graph cut has the exact accepted pure-state expansion
at fixed complete raw reply, public angle, and surviving key table. -/
theorem nativeMBQCOriginalCopyStep_average {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (hk : k < (brickworkEdges rows cols).length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (s : RoundStep n) (raw : Qubits s.outW.length) (next : Keys rows cols (k+1)) (aux : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let select := mbqcOriginalCopyProjectedRaw rows cols cap k s
    let msg := mbqcOriginalCopyPublicMessage rows cols angles k
    let accept := mbqcOriginalCopyAccept rows cols mode k
    let initial (p : Pad rows cols k) :=
      (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) p (select raw+p.1) next).1
    (Fintype.card (Pad rows cols k) : ℂ)⁻¹ • (∑ p : Pad rows cols k, if select raw+p.1 ∈ accept then
      amplitudeDensity (answerOperator s msg raw *ᵥ (G *ᵥ (mbqcOriginalPadBank (initial p) aux *ᵥ ψ))) else 0) =
    ∑ q : Pad rows cols k, ∑ d ∈ accept,
      amplitudeDensity (mbqcOriginalCopyCipherAdvance rows cols S cap angles k s raw G q *ᵥ
        (mbqcOriginalPadBank next aux *ᵥ mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d)) := by
  intro select msg accept initial
  have hGet : (brickworkEdges rows cols)[k]? = some (brickworkEdges rows cols)[k] := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case horizontal r c =>
    have h := hGet.trans (congrArg some he)
    let word := mbqcOriginalCopyHorizontalWord h
    let pair := word.prodCongr word
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    let δ := mbqcOriginalCopyAngleAt rows cols angles k
    let pass := nativeMBQCOriginalHorizontalPass (mode r c)
    have hAccept : accept = Finset.univ.filter (fun d => pass (word d)) := mbqcOriginalCopyAccept_horizontal h mode
    have hRaw (p : Pad rows cols k) : word (select raw+p.1) = nativeMBQCDirectClippedWord cap raw + (pair p).1 :=
      mbqcOriginalCopyProjectedRaw_add_horizontal h s raw p.1
    have hKey (p : Pad rows cols k) : initial p = ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm
        (next,δ,pair p,nativeMBQCDirectClippedWord cap raw + (pair p).1)).1 := by
      unfold initial
      rw [mbqcOriginalCopyInverseKeyStep_horizontal h,← hRaw]
      rfl
    have hMsg : msg = List.ofFn (MBQCPadWord.phaseBits δ) := mbqcOriginalCopyPublicMessage_horizontal angles h
    have hPlain (q : Pad rows cols k) (d : W rows cols k) :
        mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d =
          nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ E.symm) (pair q) (word d) ∘ F :=
      mbqcOriginalCopyPlainAdvance_horizontal h mode ψ q d
    have hCipher (q : Pad rows cols k) : mbqcOriginalCopyCipherAdvance rows cols S cap angles k s raw G q =
        (nativeMBQCOriginalHorizontalOuter s cap δ (G.submatrix id E.symm) raw (pair q)).submatrix id F :=
      mbqcOriginalCopyCipherAdvance_horizontal h angles s raw G q
    rw [hMsg,hAccept]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_filter,hRaw,hKey,hCipher,hPlain]
    rw [Fintype.card_congr pair]
    let left (p : NativeMeasuredWord 1 × NativeMeasuredWord 1) :=
      let d := nativeMBQCDirectClippedWord cap raw + p.1
      if pass d then amplitudeDensity (answerOperator s (List.ofFn (MBQCPadWord.phaseBits δ)) raw *ᵥ
        (G *ᵥ (mbqcOriginalPadBank ((mbqcOriginalHorizontalKeyCut h (mode r c)).symm (next,δ,p,d)).1 aux *ᵥ ψ))) else 0
    let right (q : NativeMeasuredWord 1 × NativeMeasuredWord 1) (d : NativeMeasuredWord 1) :=
      if pass d then amplitudeDensity ((nativeMBQCOriginalHorizontalOuter s cap δ (G.submatrix id E.symm) raw q).submatrix id F *ᵥ
        (mbqcOriginalPadBank next aux *ᵥ (nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ E.symm) q d ∘ F))) else 0
    change _ • (∑ p : Pad rows cols k, left (pair p)) = ∑ q : Pad rows cols k, ∑ d : W rows cols k, right (pair q) (word d)
    rw [pair.sum_comp left]
    have hSum (q : Pad rows cols k) : (∑ d : W rows cols k, right (pair q) (word d)) = ∑ d, right (pair q) d :=
      word.sum_comp (right (pair q))
    simp only [hSum]
    rw [pair.sum_comp (fun q => ∑ d, right q d)]
    simpa only [left,right,amplitudeDensity,Matrix.mulVec_mulVec,Matrix.mul_assoc] using
      nativeMBQCOriginalFixedRawHorizontal_placed h s cap raw (mode r c) δ next aux G G ψ ψ
  case vertical r c =>
    have h := hGet.trans (congrArg some he)
    have hWidth : mbqcOriginalCopyMeasuredWidth rows cols k = 0 := by
      simp only [mbqcOriginalCopyMeasuredWidth,h]
    let e : W rows cols k ≃ NativeMeasuredWord 0 := Equiv.cast (congrArg NativeMeasuredWord hWidth)
    let _ : Subsingleton (W rows cols k) := e.injective.subsingleton
    let _ : Unique (W rows cols k) := uniqueOfSubsingleton 0
    let _ : Unique (Pad rows cols k) := uniqueOfSubsingleton (0,0)
    let old := (mbqcOriginalVerticalKeyCut h).symm next
    have hKey (p : Pad rows cols k) : initial p = old := mbqcOriginalCopyInverseKeyStep_vertical h mode (angles k) p _ next
    have hAccept : accept = Finset.univ := mbqcOriginalCopyAccept_vertical h mode
    have hMsg : msg = [] := mbqcOriginalCopyPublicMessage_vertical angles h
    rw [hAccept,hMsg]
    simp only [Finset.mem_univ,if_true,Fintype.sum_unique,Fintype.card_unique,Nat.cast_one,inv_one,one_smul,
      hKey,mbqcOriginalCopyCipherAdvance_vertical h,mbqcOriginalCopyPlainAdvance_vertical h]
    have hStep := nativeMBQCOriginalFixedRawVertical h s raw old aux G G ψ ψ
    simpa only [old,Equiv.apply_symm_apply,amplitudeDensity,Matrix.mulVec_mulVec,Matrix.mul_assoc] using hStep

/-- All literal graph responses compose with the carried original live
keys, public inverses and clear branch. Future pad choices remain fixed
through each native response, including its full raw reply. -/
theorem nativeMBQCOriginalCopySuffix_density {n rows cols : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (finish : ∀ j, Keys rows cols j) (aux : Matrix S S ℂ) (k h : ℕ) (hk : k+h ≤ (brickworkEdges rows cols).length)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let m := mbqcOriginalCopyMeasuredWidth rows cols
    let msg := mbqcOriginalCopyPublicMessage rows cols angles
    let select j := mbqcOriginalCopyProjectedRaw rows cols cap j (step j)
    let accept := mbqcOriginalCopyAccept rows cols mode
    let cipher j (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S j) ℂ)
        (_ : MBQCOriginalCopyBasis rows cols S j → ℂ) :=
      mbqcOriginalCopyCipherAdvance rows cols S cap angles j (step j) (raw j) K
    let plain := mbqcOriginalCopyPlainAdvance rows cols S mode
    let seed (j l : ℕ) (t : FutureUseMasks m j l) (u : MBQCOriginalCopyBasis rows cols S j → ℂ) :=
      mbqcOriginalPadBank (mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish j l t) aux *ᵥ u
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m k h,
      nativePacketPhysicalSuffix m step msg raw select accept k h tape (amplitudeDensity (G *ᵥ seed k h tape ψ))) =
    nativeFourFramedSuffix m accept cipher plain (fun j => seed j 0 ()) k h G ψ := by
  intro m msg select accept cipher plain seed
  apply nativeFourFramedSuffix_eq_original m step msg raw select accept cipher plain seed (brickworkEdges rows cols).length _ k h hk G ψ
  intro j l hj tail K u
  exact nativeMBQCOriginalCopyStep_average cap (by omega) mode angles (step j) (raw j)
    (mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish (j+1) l tail) aux K u

end QSampVerif
