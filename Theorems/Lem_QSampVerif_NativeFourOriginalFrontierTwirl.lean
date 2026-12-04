import Theorems.Lem_QSampVerif_NativeFourOriginalClearFrontier

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

namespace QSampVerif.Distillation.FourOriginalClearFrontier

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n

variable {depth n ambient : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
    {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}

def supportedCSSReport (V : AddSubgroup (Word n)) (r : Reports n) : Prop :=
  r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V

noncomputable instance (V : AddSubgroup (Word n)) (r : Reports n) : Decidable (supportedCSSReport V r) :=
  inferInstanceAs (Decidable (r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V))

/-- The accepted native Four step consumes exactly its fresh original
pad. The incoming and outgoing bank are in their literal chronological
charts, with all untouched live ciphertexts under their same pads. -/
theorem padded_accepted_twirl (F : FourOriginalClearFrontier pattern V s before) (hs : s ≠ 0)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (live : FourOriginalLiveLeaf (before ++ [node]) → Key n)
    (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n)) (msg : Str)
    (raw : Qubits step.outW.length)
    (G : Matrix (Qubits ambient) ((FourOriginalLiveLeaf before → Word n) × S) ℂ) :
    let E := fourOriginalNodeLiveEmbedding hOrder
    let K := fourOriginalKeyCut hOrder pattern
    let next q := nativeFourLiveResponse (fourOriginalBeforeWords hOrder n) (fourOriginalAfterWords hOrder n)
      pattern step select msg G (fun j => F.bad (E j)) raw q
    (Fintype.card (Key (3*n)) : ℂ)⁻¹ • (∑ pad : Key (3*n),
      if supportedCSSReport V (trapBlock (select raw+pad.1)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ F.padded (K.symm (live,pad)) aux))
      else 0) =
    ∑ q : Key (3*n), ∑ r : Reports n, if supportedCSSReport V r then
      amplitudeDensity (next q *ᵥ (F.advance hOrder q r).padded live aux)
      else 0 := by
  intro E K next
  let A := fourOriginalAfterSplit hOrder
  let W := fourOriginalBeforeWords hOrder n
  let J := fourOriginalAfterWords hOrder n
  let child := fun j => F.columns (E j)
  let bad := fun j => F.bad (E j)
  let p := live (A (.inl ()))
  let spectator (x : (FourOriginalUntouched before node → Word n) × S) :=
    (∏ l : FourOriginalUntouched before node, (wordPadMatrix (live (A (.inr l))) *ᵥ F.columns l.val) (x.1 l)) * aux x.2
  let orig (pad : Key (3*n)) := K.symm (live,pad)
  have hAt (pad : Key (3*n)) : K (orig pad) = (live,pad) := K.apply_symm_apply _
  have hLive (pad : Key (3*n)) : (K (orig pad)).1 = live := congrArg Prod.fst (hAt pad)
  have hPad (pad : Key (3*n)) : (distillationMixedKeySplit pattern (fun j => orig pad (E j))).1 = p := by
    have h := fourOriginalKeyCut_at hOrder pattern (orig pad) (A (.inl ()))
    change (K (orig pad)).1 (A (.inl ())) = if node.childLeaf 0 = node.childLeaf 0 then _ else _ at h
    rw [if_pos rfl,hLive pad] at h
    exact h.symm
  have hSide (pad : Key (3*n)) (u : FourOriginalUntouched before node) : orig pad u.val = live (A (.inr u)) := by
    have h := fourOriginalKeyCut_at hOrder pattern (orig pad) (A (.inr u))
    change (K (orig pad)).1 (A (.inr u)) = if node.childLeaf 0 = u.val.val then _ else orig pad u.val at h
    rw [if_neg (fun e => u.property ⟨0,e⟩),hLive pad] at h
    exact h.symm
  have hSplit (pad : Key (3*n)) : (distillationMixedKeySplit pattern (fun j => orig pad (E j))) = (p,pad) := by
    refine Prod.ext (hPad pad) ?_
    have h := fourOriginalKeyCut_consumed hOrder pattern (orig pad)
    change (K (orig pad)).2 = _ at h
    exact h.symm.trans (congrArg Prod.snd (hAt pad))
  let clearSeed (pad : Key (3*n)) :=
    let ks := (distillationMixedKeySplit pattern).symm (p,pad)
    commonNodePhysicalSeed child spectator ((fun j => (ks j).1),(fun j => (ks j).2)) ∘ nativeFourLiveCoordinates W
  have hSeed (pad : Key (3*n)) : F.padded (orig pad) aux = clearSeed pad := by
    have h := F.padded_before hOrder (orig pad) aux
    dsimp only at h
    have hKeys : (fun j => orig pad (E j)) = (distillationMixedKeySplit pattern).symm (p,pad) := by
      rw [← hSplit pad,Equiv.symm_apply_apply]
    have hSpectator : (fun x : (FourOriginalUntouched before node → Word n) × S =>
        (∏ l : FourOriginalUntouched before node, (wordPadMatrix (orig pad l.val) *ᵥ F.columns l.val) (x.1 l)) * aux x.2) =
        spectator := by
      funext x
      simp only [hSide,spectator]
    rw [hSpectator] at h
    change F.padded (orig pad) aux = commonNodePhysicalSeed child spectator
      ((fun j => (orig pad (E j)).1),(fun j => (orig pad (E j)).2)) ∘ nativeFourLiveCoordinates W at h
    have hPair := congrArg (fun ks : Fin 4 → Key n => ((fun j => (ks j).1),(fun j => (ks j).2))) hKeys
    rw [hPair] at h
    exact h
  have hOut (q : Key (3*n)) (r : Reports n) : (F.advance hOrder q r).padded live aux =
      rootPad p (fun x : Word n × ((FourOriginalUntouched before node → Word n) × S) =>
        nativeFourMixedClearBody pattern V s bad child q r x.1 * spectator x.2) ∘ nativeFourLiveCoordinates J := by
    have h := F.padded_after hOrder q r (orig 0) aux
    dsimp only at h
    change (F.advance hOrder q r).padded (K (orig 0)).1 aux = _ at h
    rw [hLive 0,hPad 0] at h
    simp only [hSide] at h
    exact h
  have hSeed' (pad : Key (3*n)) : F.padded (K.symm (live,pad)) aux = clearSeed pad := hSeed pad
  simp only [hSeed',hOut]
  have h := nativeFourLiveResponse_physical_twirl W J pattern step select msg raw G V s hs
    bad child spectator p (F.children_clean hOrder)
  dsimp only at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply congrArg (_ • ·)
    apply Finset.sum_congr rfl
    intro pad _
    let r := trapBlock (select raw+pad.1)
    by_cases hv : supportedCSSReport V r
    · have hv' : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := hv
      rw [if_pos hv,if_pos hv']
    · have hv' : ¬ (r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) := hv
      rw [if_neg hv,if_neg hv']
  · apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    by_cases hv : supportedCSSReport V r
    · have hv' : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := hv
      rw [if_pos hv,if_pos hv']
    · have hv' : ¬ (r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) := hv
      rw [if_neg hv,if_neg hv']

end QSampVerif.Distillation.FourOriginalClearFrontier
