import Theorems.Lem_QSampVerif_NativeSourceCoreKetReplay

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

private theorem nativeUnretainedWindow_place {n k : ℕ} (e : Fin n ↪ Fin (nativeSourceWidth n k))
    (S : QFHEScheme) (κ L : ℕ) (first next : ℕ → RoundStep n) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (calls : List ℕ)
    (x : NativeSourceKetHistory n 0) :
    nativeSourceKets_place e (nativeAttemptWindow (fun i => nativeUnretainedKetStep 0 S κ L
        (first i) (next i) decode (request i)) calls x) =
      nativeAttemptWindow (fun i => nativeUnretainedKetStep k S κ L
        (placeSourceRound e (first i)) (placeSourceRound e (next i)) decode (request i)) calls
        (nativeSourceKets_place e x) := by
  simp only [nativeAttemptWindow_apply]
  induction calls generalizing x with
  | nil => rfl
  | cons i calls ih =>
    simp only [List.foldl_cons,ih]
    rw [← nativeUnretainedKetStep_place e S κ L (first i) (next i) decode (request i) x]

/-- Replay each chronological attempt on the original live prover width.
The emitted record keeps both raw replies of test and retained calls. -/
noncomputable def nativeSourceCoreWindowPaths (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (ψ : QState P.n) :
    NativeSourceKetHistory P.n 0 :=
  let fixed i := nativeUnretainedKetStep 0 S κ L (markedOriginalStep P (2*i))
    (markedOriginalStep P (2*i+1)) decode (request i)
  let start : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  nativeAttemptWindow fixed windows.after
    (dependentChronologicalApply (fun _ => NativeSourceKetHistory P.n 0) start windows.before.length
      (fun k =>
        let i := (windows.before.get k).2
        (nativeSourceCoreRetainedStep S κ L (markedOriginalStep P (2*i)) (markedOriginalStep P (2*i+1))
          (axes k.val) decode).comp (nativeAttemptWindow fixed (windows.before.get k).1)))

/-- All real paths of the growing source instrument are exactly the
original live-core paths with clean extraction workspace. This
includes tests and surplus attempts in their original positions. -/
theorem nativeSourceRealWindowPaths_eq_core (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (ψ : QState P.n) :
    nativeSourceRealWindowPaths P S κ L windows decode request axes ψ =
      nativeSourceKets_place (nativeSourceLiveCore P.n windows.before.length)
        (nativeSourceCoreWindowPaths P S κ L windows decode request axes ψ) := by
  let B := windows.before.length
  let first i := markedOriginalStep P (2*i)
  let next i := markedOriginalStep P (2*i+1)
  let F := fun k => nativeSourceKets_place (nativeSourceLiveCore P.n k)
  let fixed i := nativeUnretainedKetStep 0 S κ L (first i) (next i) decode (request i)
  let fixed' k i := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let init : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  let K (k : Fin B) := ((nativeSourceCoreRetainedStep S κ L (first (windows.before.get k).2)
    (next (windows.before.get k).2) (axes k.val) decode).comp (nativeAttemptWindow fixed (windows.before.get k).1))
  let K' (k : Fin B) := ((nativeRetainedKetStep k.val S κ L (nativeOriginalRetainedStep P windows false k.val)
    (nativeOriginalRetainedStep P windows true k.val) (axes k.val) decode).comp
      (nativeAttemptWindow (fixed' k.val) (windows.before.get k).1))
  have hInit : F 0 init = init := by
    have hRegister : Steane.onRegister (Function.Embedding.refl (Fin P.n)) ψ = ψ := by
      funext u
      simp [Steane.onRegister,Steane.outsideZero,Function.comp_def]
    simp only [F,init,nativeSourceLiveCore,nativeSourceKets_place,Finsupp.linearCombination_single,one_smul,hRegister]
  have hStep (k : Fin B) (x : NativeSourceKetHistory P.n 0) : F (k.val+1) (K k x) = K' k (F k.val x) := by
    let i := (windows.before.get k).2
    let e := nativeSourceLiveCore P.n k.val
    let y := nativeAttemptWindow fixed (windows.before.get k).1 x
    have hGet : (windows.before[k.val]?).getD ([],0) = windows.before.get k := by
      rw [List.getElem?_eq_getElem k.isLt,Option.getD_some]
      rfl
    have hFirst : nativeOriginalRetainedStep P windows false k.val = placeSourceRound e (first i) := by
      unfold nativeOriginalRetainedStep nativeOriginalSourceStep
      rw [hGet]
      rfl
    have hSecond : nativeOriginalRetainedStep P windows true k.val = placeSourceRound e (next i) := by
      unfold nativeOriginalRetainedStep nativeOriginalSourceStep
      rw [hGet]
      rfl
    simp only [K',LinearMap.comp_apply,hFirst,hSecond]
    have h := nativeRetainedKetStep_place e S κ L (first i) (next i) (axes k.val) decode y
    have hWindow := nativeUnretainedWindow_place e S κ L first next decode request (windows.before.get k).1 x
    change nativeSourceKets_place (k := k.val+1)
        (e.trans (regularTagInputWire (nativeSourceWidth P.n k.val)))
        (nativeSourceCoreRetainedStep S κ L (first i) (next i) (axes k.val) decode y) =
      nativeRetainedKetStep k.val S κ L (placeSourceRound e (first i)) (placeSourceRound e (next i)) (axes k.val) decode
        (nativeAttemptWindow (fixed' k.val) (windows.before.get k).1 (nativeSourceKets_place e x))
    exact h.symm.trans (congrArg _ hWindow)
  have hApplied := dependentChronologicalApply_map F init B K K' hStep
  rw [hInit] at hApplied
  change nativeAttemptWindow (fixed' B) windows.after
      (dependentChronologicalApply (NativeSourceKetHistory P.n) init B K') =
    F B (nativeAttemptWindow fixed windows.after
      (dependentChronologicalApply (fun _ => NativeSourceKetHistory P.n 0) init B K))
  have hSuffix := nativeUnretainedWindow_place (nativeSourceLiveCore P.n B) S κ L first next decode request windows.after
    (dependentChronologicalApply (fun _ => NativeSourceKetHistory P.n 0) init B K)
  exact (congrArg (nativeAttemptWindow (fixed' B) windows.after) hApplied.symm).trans hSuffix.symm

end QSampVerif.HNTest.NativeLabel
