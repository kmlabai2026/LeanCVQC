import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCopyReference

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 11900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

private theorem copyReference_horizontal {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyReferenceLayout rows cols S k = .measured (mbqcOriginalCopyMeasuredEquiv S h).symm := by
  unfold mbqcOriginalCopyReferenceLayout
  split
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  all_goals
    rename_i he
    cases h.symm.trans he

private theorem copyReference_vertical {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalCopyReferenceLayout rows cols S k = .raw (mbqcOriginalCopyVerticalEquiv S h) := by
  unfold mbqcOriginalCopyReferenceLayout
  split
  · rename_i he
    cases h.symm.trans he
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.vertical.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  · rename_i he
    cases h.symm.trans he

private theorem copyReferenceUndo_horizontal {rows cols k r c : ℕ} (S : Type*) [DecidableEq S]
    (angle : ℕ → ZMod 8) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyPlacedUndo rows cols S angle (fun _ => 0) k = mbqcOriginalHorizontalPlacedUndo h S (angle k) := by
  unfold mbqcOriginalCopyPlacedUndo
  split
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  all_goals
    rename_i he
    cases h.symm.trans he

private theorem copyReferenceUndo_vertical {rows cols k r c : ℕ} (S : Type*) [DecidableEq S]
    (angle : ℕ → ZMod 8) (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalCopyPlacedUndo rows cols S angle (fun _ => 0) k = mbqcOriginalVerticalPlacedUndo h S := by
  unfold mbqcOriginalCopyPlacedUndo
  split
  · rename_i he
    cases h.symm.trans he
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.vertical.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rfl
  · rename_i he
    cases h.symm.trans he

/-- The fixed Fourier side at any strict original copy clock passes
its exact ciphertext reference through the same public basis change
as the uncharged copy. All complete raw and Pauli outcomes are included. -/
theorem mbqcOriginalCopyCoherentAdvance_reference
    {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length)
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (cap : ℕ) (s : RoundStep n)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (d : W rows cols k) (b : Bool)
    (Ω : Matrix (MBQCOriginalCopyBasis rows cols S (k+1)) (MBQCOriginalCopyBasis rows cols S (k+1)) ℂ) :
    let layout := mbqcOriginalCopyReferenceLayout rows cols S k
    let inverse := mbqcOriginalCopyPlacedUndo rows cols S (mbqcOriginalCopyAngleAt rows cols angles) (fun _ => 0) k
    (∑ raw : Qubits s.outW.length, ∑ q : W rows cols k × W rows cols k,
      refMass Ω (mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b).cipher) =
      refMass (inverse * layout.prior Ω * inverseᴴ) u.cipher := by
  intro layout inverse
  have hEdge := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case horizontal r c =>
    have h := hEdge.trans (congrArg some he)
    let F := mbqcOriginalCopyHorizontalWord h
    let e := F.prodCongr F
    let δ := mbqcOriginalCopyAngleAt rows cols angles k
    have hAdvance (raw : Qubits s.outW.length) (q : W rows cols k × W rows cols k) :
        mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b =
          u.horizontal h cap s raw (mode r c) δ (e q) (F d) b :=
      mbqcOriginalCopyCoherentAdvance_horizontal h u cap s raw mode angles q d b
    have hLayout : layout = .measured (mbqcOriginalCopyMeasuredEquiv S h).symm := copyReference_horizontal S h
    have hInverse : inverse = mbqcOriginalHorizontalPlacedUndo h S δ :=
      copyReferenceUndo_horizontal S _ h
    simp only [hAdvance,hLayout,hInverse]
    have hReindex (raw : Qubits s.outW.length) :
        (∑ q, refMass Ω (u.horizontal h cap s raw (mode r c) δ (e q) (F d) b).cipher) =
          ∑ q, refMass Ω (u.horizontal h cap s raw (mode r c) δ q (F d) b).cipher :=
      e.sum_comp (fun q => refMass Ω (u.horizontal h cap s raw (mode r c) δ q (F d) b).cipher)
    simp only [hReindex]
    exact u.horizontal_reference h cap s (mode r c) δ (F d) b Ω
  case vertical r c =>
    have h := hEdge.trans (congrArg some he)
    have hW : mbqcOriginalCopyMeasuredWidth rows cols k = 0 := by simp only [mbqcOriginalCopyMeasuredWidth,h]
    let e : W rows cols k ≃ NativeMeasuredWord 0 := Equiv.cast (congrArg NativeMeasuredWord hW)
    let _ : Subsingleton (W rows cols k) := e.injective.subsingleton
    let _ : Unique (W rows cols k) := uniqueOfSubsingleton 0
    let _ : Unique (W rows cols k × W rows cols k) := uniqueOfSubsingleton (0,0)
    have hAdvance (raw : Qubits s.outW.length) (q : W rows cols k × W rows cols k) :
        mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b = u.vertical h s raw b :=
      mbqcOriginalCopyCoherentAdvance_vertical h u cap s raw mode angles q d b
    have hLayout : layout = .raw (mbqcOriginalCopyVerticalEquiv S h) := copyReference_vertical S h
    have hInverse : inverse = mbqcOriginalVerticalPlacedUndo h S :=
      copyReferenceUndo_vertical S _ h
    simp only [hAdvance,hLayout,hInverse,Fintype.sum_unique]
    exact u.vertical_reference h s b Ω

end

end QSampVerif
