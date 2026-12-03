import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows
import Theorems.Lem_QSampVerif_NativeBlankRegister

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The prover's complete live state at the selected source cut occupies
this fixed register inside the eventual source circuit. -/
def nativeSourceFuturePlacement (n k : ℕ) : (extra : ℕ) →
    Fin (nativeSourceWidth n k) ↪ Fin (nativeSourceWidth n (k+extra))
  | 0 => Function.Embedding.refl _
  | extra+1 => (nativeSourceFuturePlacement n k extra).trans (regularTagInputWire (nativeSourceWidth n (k+extra)))

theorem nativeSourceLiveCore_trans_future (n k extra : ℕ) :
    (nativeSourceLiveCore n k).trans (nativeSourceFuturePlacement n k extra) =
      nativeSourceLiveCore n (k+extra) := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change ((nativeSourceLiveCore n k).trans (nativeSourceFuturePlacement n k extra)).trans
      (regularTagInputWire (nativeSourceWidth n (k+extra))) = _
    rw [ih]
    rfl

/-- Each native stage acts on the exact live coordinates and the single
next fresh extraction chart. Compile these growing stages into one
fixed-width circuit by assigning their actual retained coordinates. -/
def nativeSourceGrowingCircuit (n : ℕ) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) → Layered (nativeSourceWidth n K)
  | 0, _ => []
  | K+1, C =>
    let older : Layered (nativeSourceWidth n (K+1)) := Steane.embedCircuit (regularTagInputWire (nativeSourceWidth n K))
      (nativeSourceGrowingCircuit n K (fun j => C j.castSucc))
    let last : Layered (nativeSourceWidth n (K+1)) := C (Fin.last K)
    older ++ last

noncomputable def nativeSourceGrowingState (n : ℕ) (ψ : QState n) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) → QState (nativeSourceWidth n K)
  | 0, _ => ψ
  | K+1, C => runLayered (C (Fin.last K)) (Steane.onRegister (regularTagInputWire (nativeSourceWidth n K))
      (nativeSourceGrowingState n ψ K (fun j => C j.castSucc)))

/-- Every padded chart is zero exactly when introduced, so embedding
the batch leaves each earlier response on the same chronological state. -/
theorem nativeSourceGrowingCircuit_run (n K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) (ψ : QState n) :
    runLayered (nativeSourceGrowingCircuit n K C) (Steane.onRegister (nativeSourceLiveCore n K) ψ) =
      nativeSourceGrowingState n ψ K C := by
  induction K with
  | zero =>
    change Steane.onRegister (Function.Embedding.refl (Fin n)) ψ = ψ
    funext x
    unfold Steane.onRegister
    have h : Steane.outsideZero (Function.Embedding.refl (Fin n)) x := by
      intro j hj
      exact (hj ⟨j,rfl⟩).elim
    rw [if_pos h]
    rfl
  | succ K ih =>
    let e := regularTagInputWire (nativeSourceWidth n K)
    let a : Layered (nativeSourceWidth n (K+1)) := C (Fin.last K)
    let b : Layered (nativeSourceWidth n (K+1)) := Steane.embedCircuit e (nativeSourceGrowingCircuit n K (fun j => C j.castSucc))
    change runLayered (b ++ a)
      (Steane.onRegister ((nativeSourceLiveCore n K).trans e) ψ) = _
    rw [← Steane.onRegister_comp,show ∀ a b : Layered (nativeSourceWidth n (K+1)), ∀ u : QState (nativeSourceWidth n (K+1)),
      runLayered (a++b) u = runLayered b (runLayered a u) from fun _ _ _ => List.foldl_append ..]
    unfold b
    rw [Steane.run_onRegister,ih]
    rfl

theorem nativeSourceGrowingCircuit_valid (n K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)))
    (hC : ∀ i l, l ∈ C i → LayerOk l) :
    ∀ l ∈ nativeSourceGrowingCircuit n K C, LayerOk l := by
  induction K with
  | zero => simp [nativeSourceGrowingCircuit]
  | succ K ih =>
    intro l hl
    rw [nativeSourceGrowingCircuit] at hl
    rcases List.mem_append.mp hl with h | h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (ih _ (fun j => hC j.castSucc)) _ h
    · exact hC (Fin.last K) l h

/-- Growing the source chart spends exactly the sum of the stage gate
counts. Fresh wire allocation contributes no hidden gates. -/
theorem nativeSourceGrowingCircuit_size (n K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) :
    numInstr (nativeSourceGrowingCircuit n K C) = ∑ j : Fin K, numInstr (C j) := by
  induction K with
  | zero => simp [nativeSourceGrowingCircuit,numInstr]
  | succ K ih =>
    have hApp {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    rw [nativeSourceGrowingCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr,ih,Fin.sum_univ_castSucc]

end QSampVerif.HNTest.NativeLabel
