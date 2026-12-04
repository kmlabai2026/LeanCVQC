import Theorems.Lem_QSampVerif_NativeSourceTapePlacedStage

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Allocate each chronological source attempt its own physical tape
slice, whose width is the size of its actual local workspace. -/
abbrev NativeSourceTapeCells {N : ℕ} (width : Fin N → ℕ) := Σ i : Fin N, Fin (width i)

noncomputable def nativeSourceTapeSlice {N : ℕ} (width : Fin N → ℕ) (i : Fin N) :
    Fin (width i) ↪ Fin (Fintype.card (NativeSourceTapeCells width)) where
  toFun q := Fintype.equivFin (NativeSourceTapeCells width) ⟨i,q⟩
  inj' := by
    intro a b h
    have he := (Fintype.equivFin (NativeSourceTapeCells width)).injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

theorem nativeSourceTapeSlices_width {N : ℕ} (width : Fin N → ℕ) :
    Fintype.card (NativeSourceTapeCells width) = ∑ i : Fin N, width i := by
  simp only [NativeSourceTapeCells,Fintype.card_sigma,Fintype.card_fin]

theorem nativeSourceTapeSlice_off {N : ℕ} (width : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j)
    (k : Fin (width i)) :
    nativeSourceTapeSlice width i k ∉ Set.range (nativeSourceTapeSlice width j) := by
  rintro ⟨r,h⟩
  have he : (⟨j,r⟩ : NativeSourceTapeCells width) = ⟨i,k⟩ :=
    (Fintype.equivFin (NativeSourceTapeCells width)).injective h
  exact hij (congrArg Sigma.fst he).symm

/-- Prepare each chronological scratch block with its own fixed advice
and active selector, before any of the original responses runs. -/
noncomputable def nativeSourceTapeSeed {N : ℕ} (width : Fin N → ℕ) (seed : ∀ i, Qubits (width i)) :
    Qubits (Fintype.card (NativeSourceTapeCells width)) :=
  fun q => let cell := (Fintype.equivFin (NativeSourceTapeCells width)).symm q; seed cell.1 cell.2

theorem nativeSourceTapeSeed_slice {N : ℕ} (width : Fin N → ℕ) (seed : ∀ i, Qubits (width i)) (i : Fin N) :
    nativeSourceTapeSeed width seed ∘ nativeSourceTapeSlice width i = seed i := by
  funext j
  let e := Fintype.equivFin (NativeSourceTapeCells width)
  let cell : NativeSourceTapeCells width := ⟨i,j⟩
  change seed (e.symm (e cell)).1 (e.symm (e cell)).2 = seed i j
  rw [Equiv.symm_apply_apply]

/-- Later source or terminal stages preserve every previously placed
guard and raw record outside their allocated tape blocks. -/
theorem nativeSourceTapePlacedStage_cross_guard {n m N : ℕ} (width : Fin N → ℕ) {i j : Fin N}
    (hij : i ≠ j) (data : Fin n ↪ Fin m) (C : Layered (n+width j)) (read : Qubits (width i) → Bool) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let dst := nativeSourceTapeSlice width j
    let src := nativeSourceTapeSlice width i
    let G := Steane.embedCircuit (nativeSourceTapeSlicePlacement m dst)
      (Steane.embedCircuit (sourceTapeChartPlacement data (width j)) C)
    ∀ l ∈ G, ∀ g ∈ l, ∀ k, historyMixingWire g = some k →
      ∀ x b, read ((Function.update x k b ∘ packetWire m tape) ∘ src) = read ((x ∘ packetWire m tape) ∘ src) := by
  intro tape dst src G l hl g hg k hk x b
  apply congrArg read
  funext t
  apply Function.update_of_ne
  intro he
  have hOff : src t ∉ Set.range dst := nativeSourceTapeSlice_off width hij t
  exact nativeSourceTapePlacedStage_preserves_unallocated data dst C (src t) hOff l hl g hg (he ▸ hk)

/-- The final tape holds the branch selected at each physical call. -/
noncomputable def nativeSourceTapeFold {tape : ℕ} (initial : Qubits tape) :
    (N : ℕ) → (width : Fin N → ℕ) → (∀ i, Fin (width i) ↪ Fin tape) →
    (∀ i, Qubits (width i)) → Qubits tape
  | 0,_,_,_ => initial
  | N+1,width,slot,out =>
    Steane.replaceBits (slot (Fin.last N))
      (nativeSourceTapeFold initial N (fun i => width i.castSucc) (fun i => slot i.castSucc)
        (fun i => out i.castSucc))
      (out (Fin.last N))

theorem nativeSourceTapeFold_slice {tape N : ℕ} (initial : Qubits tape) (width : Fin N → ℕ)
    (slot : ∀ i, Fin (width i) ↪ Fin tape) (out : ∀ i, Qubits (width i))
    (hDisjoint : ∀ i j, i ≠ j → ∀ k, slot i k ∉ Set.range (slot j)) (i : Fin N) :
    nativeSourceTapeFold initial N width slot out ∘ slot i = out i := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    refine Fin.lastCases ?_ ?_ i
    · funext k
      exact Steane.replaceBits_inside (slot (Fin.last N)) _ _ k
    · intro j
      funext k
      let prior := nativeSourceTapeFold initial N (fun i => width i.castSucc)
        (fun i => slot i.castSucc) (fun i => out i.castSucc)
      have hj : j.castSucc ≠ Fin.last N := Fin.castSucc_ne_last j
      have hRead : prior (slot j.castSucc k) = out j.castSucc k :=
        congrFun (ih (fun i => width i.castSucc) (fun i => slot i.castSucc) (fun i => out i.castSucc)
          (fun i l h => hDisjoint i.castSucc l.castSucc (fun he => h (Fin.castSucc_injective _ he))) j) k
      exact (Steane.replaceBits_outside (slot (Fin.last N)) prior (out (Fin.last N)) (slot j.castSucc k)
        (hDisjoint _ _ hj k)).trans hRead

/-- Distinct local raw branches occupy distinct final protected tapes. -/
theorem nativeSourceTapeFold_injective {N : ℕ} {R : Fin N → Type*} (width : Fin N → ℕ)
    (initial : Qubits (Fintype.card (NativeSourceTapeCells width))) (record : ∀ i, R i → Qubits (width i))
    (hRecord : ∀ i, Function.Injective (record i)) :
    Function.Injective (fun r : ∀ i, R i => nativeSourceTapeFold initial N width (nativeSourceTapeSlice width)
      (fun i => record i (r i))) := by
  intro a b h
  funext i
  apply hRecord i
  have hDisjoint (i j : Fin N) (hij : i ≠ j) (k : Fin (width i)) :
      nativeSourceTapeSlice width i k ∉ Set.range (nativeSourceTapeSlice width j) := nativeSourceTapeSlice_off width hij k
  change nativeSourceTapeFold initial N width (nativeSourceTapeSlice width) (fun i => record i (a i)) =
    nativeSourceTapeFold initial N width (nativeSourceTapeSlice width) (fun i => record i (b i)) at h
  rw [← nativeSourceTapeFold_slice initial width (nativeSourceTapeSlice width) (fun k => record k (a k)) hDisjoint i,
    h,nativeSourceTapeFold_slice initial width (nativeSourceTapeSlice width) (fun k => record k (b k)) hDisjoint i]

end QSampVerif.HNTest.NativeLabel
