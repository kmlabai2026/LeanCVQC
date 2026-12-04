import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawKeys

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical

private abbrev Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key
private abbrev Angle := mbqcOriginalCopyPublicAngle
private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev Pad (rows cols k : ℕ) := W rows cols k × W rows cols k

/-- An original fresh horizontal mask is one bit. A vertical turn
has no private choice. -/
def mbqcOriginalCopyFreshMask (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => Bool
  | _ => Unit

noncomputable instance mbqcOriginalCopyFreshMask_fintype (rows cols k : ℕ) :
    Fintype (mbqcOriginalCopyFreshMask rows cols k) := by
  unfold mbqcOriginalCopyFreshMask
  split <;> infer_instance

noncomputable instance mbqcOriginalCopyPublicAngle_fintype (rows cols k : ℕ) :
    Fintype (mbqcOriginalCopyPublicAngle rows cols k) := by
  unfold mbqcOriginalCopyPublicAngle
  split <;> infer_instance

private theorem width_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) : mbqcOriginalCopyMeasuredWidth rows cols k = 0 := by
  simp only [mbqcOriginalCopyMeasuredWidth,h]

private noncomputable def fixedRoundHorizontal {n rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (cap : ℕ)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    (Keys rows cols k × mbqcOriginalCopyFreshMask rows cols k) ≃ Keys rows cols (k+1) × Angle rows cols k × Pad rows cols k :=
  let mask : mbqcOriginalCopyFreshMask rows cols k ≃ Bool := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
  let angle : Angle rows cols k ≃ ZMod 8 := Equiv.cast (by simp only [Angle,mbqcOriginalCopyPublicAngle,h])
  let word := mbqcOriginalCopyHorizontalWord h
  ((Equiv.refl _).prodCongr mask).trans ((mbqcOriginalHorizontalFixedRawKeyCut h (mode r c) (nativeMBQCClippedFirst cap raw)).trans
    ((Equiv.refl _).prodCongr (angle.symm.prodCongr (word.prodCongr word).symm)))

private noncomputable def fixedRoundVertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    (Keys rows cols k × mbqcOriginalCopyFreshMask rows cols k) ≃ Keys rows cols (k+1) × Angle rows cols k × Pad rows cols k :=
  let mask : mbqcOriginalCopyFreshMask rows cols k ≃ Unit := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
  let angle : Angle rows cols k ≃ Unit := Equiv.cast (by simp only [Angle,mbqcOriginalCopyPublicAngle,h])
  let e : W rows cols k ≃ NativeMeasuredWord 0 := Equiv.cast (congrArg NativeMeasuredWord (width_vertical h))
  let _ : Subsingleton (W rows cols k) := e.injective.subsingleton
  let _ : Unique (Unit × Pad rows cols k) := uniqueOfSubsingleton ((),0,0)
  (mbqcOriginalVerticalKeyCut h).prodCongr (mask.trans (Equiv.ofUnique Unit (Unit × Pad rows cols k) |>.trans
    (angle.symm.prodCongr (Equiv.refl _))))

/-- This is the original preparation key cut restricted to the actual
complete raw reply. It has no independent simulated raw bit. -/
noncomputable def mbqcOriginalCopyFixedRawKeyStep {n rows cols k : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    (Keys rows cols k × mbqcOriginalCopyFreshMask rows cols k) ≃ Keys rows cols (k+1) × Angle rows cols k × Pad rows cols k :=
  match h : (brickworkEdges rows cols)[k] with
  | .horizontal _ _ => fixedRoundHorizontal ((List.getElem?_eq_getElem hk).trans (congrArg some h)) cap mode s raw
  | .vertical _ _ => fixedRoundVertical ((List.getElem?_eq_getElem hk).trans (congrArg some h))

private theorem fixedRawKeyStep_horizontal {n rows cols k r c : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw = fixedRoundHorizontal h cap mode s raw := by
  have hAt := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)
  unfold mbqcOriginalCopyFixedRawKeyStep
  split
  · rename_i hH
    have he := hAt.symm.trans hH
    simp only [BrickworkEdge.horizontal.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  · rename_i hV
    cases hAt.symm.trans hV

private theorem fixedRawKeyStep_vertical {n rows cols k r c : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length) :
    mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw = fixedRoundVertical h := by
  have hAt := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)
  unfold mbqcOriginalCopyFixedRawKeyStep
  split
  · rename_i hH
    cases hAt.symm.trans hH
  · rename_i hV
    have he := hAt.symm.trans hV
    simp only [BrickworkEdge.vertical.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl

/-- At a real original horizontal clock, the full fixed-raw key
fiber uses exactly its original new table and published phase. -/
theorem mbqcOriginalCopyFixedRawKeyStep_horizontal_values {n rows cols k r c : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (old : Keys rows cols k) (mask : mbqcOriginalCopyFreshMask rows cols k) :
    let v := mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw (old,mask)
    let e : mbqcOriginalCopyFreshMask rows cols k ≃ Bool := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
    let a : Angle rows cols k ≃ ZMod 8 := Equiv.cast (by simp only [Angle,mbqcOriginalCopyPublicAngle,h])
    let t := mbqcOriginalHorizontalFixedRawKeyCut h (mode r c) (nativeMBQCClippedFirst cap raw) (old,e mask)
    (v.1,a v.2.1) = (t.1,t.2.1) := by
  intro v e a t
  unfold v
  rw [fixedRawKeyStep_horizontal hk h]
  change (t.1,a (a.symm t.2.1)) = _
  rw [Equiv.apply_symm_apply]

/-- The two consumed measured pad coordinates of the original
fixed-raw fiber are preserved by its one-bit width transport. -/
theorem mbqcOriginalCopyFixedRawKeyStep_horizontal_pad {n rows cols k r c : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (old : Keys rows cols k) (mask : mbqcOriginalCopyFreshMask rows cols k) :
    let v := mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw (old,mask)
    let e : mbqcOriginalCopyFreshMask rows cols k ≃ Bool := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
    let t := mbqcOriginalHorizontalFixedRawKeyCut h (mode r c) (nativeMBQCClippedFirst cap raw) (old,e mask)
    let W := mbqcOriginalCopyHorizontalWord h
    (W v.2.2.1,W v.2.2.2) = t.2.2 := by
  intro v e t W
  unfold v
  rw [fixedRawKeyStep_horizontal hk h]
  change (W (W.symm t.2.2.1),W (W.symm t.2.2.2)) = t.2.2
  simp only [Equiv.apply_symm_apply,Prod.eta]

/-- The zero-mask vertical fiber is the original CZ rekey on the
retained chart, with no hidden measurement outcome. -/
theorem mbqcOriginalCopyFixedRawKeyStep_vertical_key {n rows cols k r c : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (old : Keys rows cols k) (mask : mbqcOriginalCopyFreshMask rows cols k) :
    (mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw (old,mask)).1 = mbqcOriginalVerticalKeyCut h old := by
  rw [fixedRawKeyStep_vertical hk h]
  rfl

/-- The fixed-raw reindexing and the backwards graph evaluator recover
exactly the same original live key table at each cut. -/
theorem mbqcOriginalCopyFixedRawKeyStep_inverse {n rows cols k : ℕ} (hk : k < (brickworkEdges rows cols).length)
    (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, Angle rows cols j)
    (s : RoundStep n) (raw : Qubits s.outW.length) (next : Keys rows cols (k+1)) (p : Pad rows cols k) :
    ((mbqcOriginalCopyFixedRawKeyStep hk cap mode s raw).symm (next,angles k,p)).1 =
      (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) p (mbqcOriginalCopyProjectedRaw rows cols cap k s raw+p.1) next).1 := by
  have hGet : (brickworkEdges rows cols)[k]? = some (brickworkEdges rows cols)[k] := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case vertical r c =>
    have h := hGet.trans (congrArg some he)
    rw [fixedRawKeyStep_vertical hk h,mbqcOriginalCopyInverseKeyStep_vertical h]
    rfl
  case horizontal r c =>
    have h := hGet.trans (congrArg some he)
    rw [fixedRawKeyStep_horizontal hk h,mbqcOriginalCopyInverseKeyStep_horizontal h,mbqcOriginalCopyProjectedRaw_add_horizontal h]
    let angle : Angle rows cols k ≃ ZMod 8 := Equiv.cast (by simp only [Angle,mbqcOriginalCopyPublicAngle,h])
    let word := mbqcOriginalCopyHorizontalWord h
    have hδ : angle (angles k) = mbqcOriginalCopyAngleAt rows cols angles k := by
      rw [mbqcOriginalCopyAngleAt.eq_1]
      split
      · rfl
      · rename_i hNo
        exact (hNo r c h).elim
    rw [← hδ]
    exact mbqcOriginalHorizontalFixedRawKeyCut_native (cap := cap) h (mode r c) raw next (angle (angles k)) (word p.1,word p.2)

end QSampVerif
