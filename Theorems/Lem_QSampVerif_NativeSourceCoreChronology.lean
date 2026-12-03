import Theorems.Lem_QSampVerif_NativeSourceCoreWindowReplay
import Theorems.Lem_QSampVerif_RSPFixedWindowTags

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The original preparation axes when the keep pattern selects this
attempt. Only a preparation request can occur at a retained position. -/
def sourceRequestAxes : RSPAttemptRequest → SourceAxisRequest
  | .prepare axes => axes
  | .test _ => fun _ => Z

/-- A literal chronological core step. Nonretained attempts keep their
original test or surplus preparation response without adding a chart. -/
noncomputable def nativeSourceCoreTaggedStep (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (tag : ℕ × Bool) : NativeSourceKetHistory P.n 0 →ₗ[ℝ] NativeSourceKetHistory P.n 0 :=
  let first := markedOriginalStep P (2*tag.1)
  let next := markedOriginalStep P (2*tag.1+1)
  if tag.2 then nativeSourceCoreRetainedStep S κ L first next (sourceRequestAxes ∘ request tag.1) decode
  else nativeUnretainedKetStep 0 S κ L first next decode (request tag.1)

private theorem dependentChronologicalApply_constant {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (initial : V) (K : Fin n → V →ₗ[ℝ] V) :
    dependentChronologicalApply (fun _ => V) initial n K =
      (List.finRange n).foldl (fun state i => K i state) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dependentChronologicalApply_succ,List.finRange_succ_last,List.foldl_append,List.foldl_map]
    rw [ih]
    rfl

/-- Running the original fixed keep windows on the live core is
identical to following the single tagged list of native attempts. -/
theorem nativeSourceCoreWindowPaths_eq_tagged (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (ψ : QState P.n)
    (hReq : ∀ (k : Fin windows.before.length) h,
      request (windows.before.get k).2 h = .prepare (axes k.val h)) :
    nativeSourceCoreWindowPaths P S κ L windows decode request axes ψ =
      windows.tagged.foldl (fun state tag => nativeSourceCoreTaggedStep P S κ L decode request tag state)
        (Finsupp.single ([],ψ) 1) := by
  let x : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  let call := nativeSourceCoreTaggedStep P S κ L decode request
  let step (state : NativeSourceKetHistory P.n 0) (tag : ℕ × Bool) := call tag state
  let tags (row : List ℕ × ℕ) := row.1.map (fun j => (j,false)) ++ [(row.2,true)]
  let fixed i := nativeUnretainedKetStep 0 S κ L (markedOriginalStep P (2*i))
    (markedOriginalStep P (2*i+1)) decode (request i)
  have hFixed (is : List ℕ) (ρ : NativeSourceKetHistory P.n 0) :
      nativeAttemptWindow fixed is ρ = (is.map (fun j => (j,false))).foldl step ρ := by
    rw [nativeAttemptWindow_apply,List.foldl_map]
    rfl
  have hRetain (k : Fin windows.before.length) :
      let i := (windows.before.get k).2
      nativeSourceCoreRetainedStep S κ L (markedOriginalStep P (2*i)) (markedOriginalStep P (2*i+1))
        (axes k.val) decode = call (i,true) := by
    intro i
    have hAxes : axes k.val = sourceRequestAxes ∘ request i := by
      funext h
      change axes k.val h = sourceRequestAxes (request i h)
      rw [hReq k h]
      rfl
    unfold call nativeSourceCoreTaggedStep
    simp only [if_true,hAxes]
  let K (k : Fin windows.before.length) :=
    (nativeSourceCoreRetainedStep S κ L (markedOriginalStep P (2*(windows.before.get k).2))
      (markedOriginalStep P (2*(windows.before.get k).2+1)) (axes k.val) decode).comp
        (nativeAttemptWindow fixed (windows.before.get k).1)
  change nativeAttemptWindow fixed windows.after
    (dependentChronologicalApply (fun _ => NativeSourceKetHistory P.n 0) x windows.before.length K) = _
  rw [dependentChronologicalApply_constant]
  rw [hFixed]
  unfold RSPKeepWindows.tagged
  change _ = ((windows.before.flatMap tags) ++ windows.after.map (fun j => (j,false))).foldl step x
  rw [List.foldl_append,List.foldl_flatMap]
  congr 1
  have hAt (state : NativeSourceKetHistory P.n 0) (k : Fin windows.before.length) :
      (nativeSourceCoreRetainedStep S κ L (markedOriginalStep P (2*(windows.before.get k).2))
          (markedOriginalStep P (2*(windows.before.get k).2+1)) (axes k.val) decode)
        (nativeAttemptWindow fixed (windows.before.get k).1 state) = (tags (windows.before.get k)).foldl step state := by
    rw [hRetain k,hFixed]
    simp only [tags,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
  simp only [K,LinearMap.comp_apply,hAt]
  rw [← List.foldl_map]
  rw [show (fun i => tags (windows.before.get i)) = tags ∘ windows.before.get from rfl,
    ← List.map_map,List.map_get_finRange,List.foldl_map]

/-- A fixed source setup gives one original chronological replay
through all attempts, with the real core calls selected by its kept list. -/
theorem nativeSourceCoreWindowPaths_eq_originalOrder {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d attempts : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (decode : RSPFirstDecoder) (ψ : QState P.n) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length attempts
    let request := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
    let axes := fun k h => sourceRequestAxes (request ((windows.before[k]?).getD ([],0)).2 h)
    nativeSourceCoreWindowPaths P S κ L windows decode request axes ψ =
      (List.range attempts).foldl
        (fun state i => nativeSourceCoreTaggedStep P S κ L decode request
          (i,decide (i ∈ rspKeptIndices choose modes.length attempts)) state)
        (Finsupp.single ([],ψ) 1) := by
  intro choose windows request axes
  rw [nativeSourceCoreWindowPaths_eq_tagged P S κ L windows decode request axes ψ]
  · change (rspSourceKeepWindows choose modes.length attempts).tagged.foldl _ _ = _
    rw [rspSourceKeepWindows_tagged,List.foldl_map]
  · intro k h
    obtain ⟨a,ha⟩ := rspSourceKeepWindows_request_prepare C₀ d attempts modes coins k
    have hGet : (windows.before[k.val]?).getD ([],0) = windows.before.get k := by
      rw [List.getElem?_eq_getElem k.isLt,Option.getD_some]
      rfl
    change rspIndexedRequest C₀ d modes coins (windows.before.get k).2 =
      .prepare (sourceRequestAxes (rspIndexedRequest C₀ d modes coins ((windows.before[k.val]?).getD ([],0)).2))
    rw [hGet,ha]
    rfl

end QSampVerif.HNTest.NativeLabel
