import Theorems.Lem_QSampVerif_NativeFourOriginalFrontierTwirl
import Theorems.Lem_QSampVerif_NativeFourFramedSuffix

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 11500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev Prefix (d k : ℕ) := (Order d).take k
private abbrev Clear {n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) (d k : ℕ) :=
  FourOriginalClearFrontier pattern V s (Prefix d k)

def fourReportWordEquiv (n : ℕ) : Word (3*n) ≃ Reports n where
  toFun := trapBlock
  invFun := trapJoin
  left_inv x := by
    funext i
    change x ((finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)) (finProdFinEquiv.symm i)) = x i
    rw [Equiv.apply_symm_apply]
  right_inv x := funext (trapBlock_trapJoin x)

private def fourOriginalRelabel {d : ℕ} {a b : List (FourTreeNode d)} (h : a = b) (B : Type*) :
    (FourOriginalLiveLeaf a → B) ≃ (FourOriginalLiveLeaf b → B) :=
  Equiv.arrowCongr (Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t) h)) (Equiv.refl B)

private noncomputable def fourOriginalKeySuffix {d n : ℕ} (pattern : Fin n → Bool)
    (finish : ∀ k, FourOriginalTreeKeys d n k) :
    (k h : ℕ) → FutureUseMasks (fun _ => 3*n) k h → FourOriginalTreeKeys d n k
  | k,0,_ => finish k
  | k,h+1,(p,tail) => if hx : k < (Order d).length then
      (fourOriginalKeyAtCut pattern k hx).symm (fourOriginalKeySuffix pattern finish (k+1) h tail,p)
    else fun _ => (0,0)

noncomputable def fourOriginalClearAdvance {d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (k : ℕ) (F : Clear pattern V s d k) (q : Key (3*n)) (y : Word (3*n)) :
    Clear pattern V s d (k+1) :=
  if hk : k < (Order d).length then
    let eq := (List.take_succ_eq_append_getElem hk).symm
    cast (congrArg (FourOriginalClearFrontier pattern V s) eq) (F.advance (fourOriginalTree_prefix hk) q (trapBlock y))
  else ⟨fun _ => 0,fun _ => true,by simp⟩

noncomputable def fourOriginalFixedRawResidual {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n))
    (k : ℕ) (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ)
    (F : Clear pattern V s d k) (q : Key (3*n)) : Matrix (Qubits ambient) (FourOriginalTreeWords d n (k+1) × S) ℂ :=
  if hk : k < (Order d).length then
    let hOrder := fourOriginalTree_prefix hk
    let e := fourOriginalRelabel (List.take_succ_eq_append_getElem hk) (Word n)
    nativeFourLiveResponse (fourOriginalBeforeWords hOrder n) (e.trans (fourOriginalAfterWords hOrder n))
      pattern (step k) (select k) (msg k) G (fun j => F.bad (fourOriginalNodeLiveEmbedding hOrder j)) (raw k) q
  else 0

/-- For the same physical raw and Pauli labels, the carried ciphertext
has no dependence on the hidden CSS code or clear report refinements. -/
theorem fourOriginalFixedRawResidual_eq_of_bad {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V V' : AddSubgroup (Word n)} {s s' : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n))
    (k : ℕ) (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ)
    (F : Clear pattern V s d k) (F' : Clear pattern V' s' d k) (q : Key (3*n)) (hBad : F.bad = F'.bad) :
    fourOriginalFixedRawResidual pattern step msg raw select k G F q =
      fourOriginalFixedRawResidual pattern step msg raw select k G F' q := by
  unfold fourOriginalFixedRawResidual
  split
  · simp only [hBad]
  · rfl

private theorem fourOriginalClearBad_cast {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
    {a b : List (FourTreeNode d)} (e : a = b) (F : FourOriginalClearFrontier pattern V s a) :
    (cast (congrArg (FourOriginalClearFrontier pattern V s) e) F).bad =
      fourOriginalRelabel e Bool F.bad := by
  subst b
  rfl

/-- The support trajectory is determined by the original low-support
component, independently of all chosen private clear or measured rows. -/
theorem fourOriginalClearAdvance_bad_eq {d n : ℕ} (pattern : Fin n → Bool)
    {V V' : AddSubgroup (Word n)} {s s' : ℂ} (k : ℕ)
    (F : Clear pattern V s d k) (F' : Clear pattern V' s' d k)
    (q q' : Key (3*n)) (y y' : Word (3*n)) (hBad : F.bad = F'.bad) :
    (fourOriginalClearAdvance pattern V s k F q y).bad = (fourOriginalClearAdvance pattern V' s' k F' q' y').bad := by
  unfold fourOriginalClearAdvance
  split
  · rename_i hk
    let e := (List.take_succ_eq_append_getElem hk).symm
    let hOrder := fourOriginalTree_prefix hk
    have h := advance_bad_eq F F' hOrder q q' (trapBlock y) (trapBlock y') hBad
    exact (fourOriginalClearBad_cast e _).trans
      ((congrArg (fourOriginalRelabel e Bool) h).trans (fourOriginalClearBad_cast e _).symm)
  · rfl

private theorem fourOriginalPaddedCut_cast {ambient d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} (hs : s ≠ 0) {before after last : List (FourTreeNode d)} {node : FourTreeNode d}
    (hOrder : Order d = before ++ node::after) (hEq : last = before ++ [node])
    {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ) (F : FourOriginalClearFrontier pattern V s before)
    (live : FourOriginalLiveLeaf last → Key n) (step : RoundStep ambient)
    (select : Qubits step.outW.length → Word (3*n)) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits ambient) ((FourOriginalLiveLeaf before → Word n) × S) ℂ) :
    let cut := (fourOriginalKeyCut hOrder pattern).trans ((fourOriginalRelabel hEq.symm (Key n)).prodCongr (Equiv.refl _))
    let next q := nativeFourLiveResponse (fourOriginalBeforeWords hOrder n)
      ((fourOriginalRelabel hEq (Word n)).trans (fourOriginalAfterWords hOrder n))
      pattern step select msg G (fun j => F.bad (fourOriginalNodeLiveEmbedding hOrder j)) raw q
    let advance (q : Key (3*n)) (r : Reports n) :=
      cast (congrArg (FourOriginalClearFrontier pattern V s) hEq.symm) (F.advance hOrder q r)
    (Fintype.card (Key (3*n)) : ℂ)⁻¹ • (∑ pad : Key (3*n),
      if supportedCSSReport V (trapBlock (select raw+pad.1)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ F.padded (cut.symm (live,pad)) aux)) else 0) =
    ∑ q : Key (3*n), ∑ r : Reports n,
      if supportedCSSReport V r then amplitudeDensity (next q *ᵥ (advance q r).padded live aux) else 0 := by
  subst last
  exact F.padded_accepted_twirl hs hOrder aux live step select msg raw G

/-- Peel one measured key on the exact local cut of an original Four
job, leaving the complete spectator and original raw response fixed. -/
theorem nativeFourOriginalFixedRawCut_eq {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n))
    (k : ℕ) (hk : k < (Order d).length) (F : Clear pattern V s d k)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ) (live : FourOriginalTreeKeys d n (k+1)) :
    (Fintype.card (Key (3*n)) : ℂ)⁻¹ • (∑ pad : Key (3*n),
      if supportedCSSReport V (trapBlock (select k (raw k)+pad.1)) then
        amplitudeDensity (answerOperator (step k) (msg k) (raw k) *ᵥ
          (G *ᵥ F.padded ((fourOriginalKeyAtCut pattern k hk).symm (live,pad)) aux)) else 0) =
    ∑ q : Key (3*n), ∑ y : Word (3*n), if supportedCSSReport V (trapBlock y) then
      amplitudeDensity (fourOriginalFixedRawResidual pattern step msg raw select k G F q *ᵥ
        (fourOriginalClearAdvance pattern V s k F q y).padded live aux) else 0 := by
  let e := List.take_succ_eq_append_getElem hk
  have h := fourOriginalPaddedCut_cast hs (fourOriginalTree_prefix hk) e aux F live (step k)
    (select k) (msg k) (raw k) G
  dsimp only at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro q _
  rw [← (fourReportWordEquiv n).sum_comp]
  simp only [fourReportWordEquiv,Equiv.coe_fn_mk,fourOriginalFixedRawResidual,fourOriginalClearAdvance,dif_pos hk]
  rfl

/-- The original local residual spends the entire joint reference over
all raw replies and their Pauli labels, without observing the other words. -/
theorem fourOriginalFixedRawResidual_reference {ambient d n : ℕ} (pattern : Fin n → Bool)
    {V : AddSubgroup (Word n)} {s : ℂ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (msg : Str) (select : Qubits step.outW.length → Word (3*n))
    (k : ℕ) (hk : k < (Order d).length) (F : Clear pattern V s d k)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : Key (3*n), refMass (liveReference (FourOriginalTreeWords d n (k+1)) Ω)
      (fourOriginalFixedRawResidual pattern (fun _ => step) (fun _ => msg) (fun _ => raw) (fun _ => select) k G F q)) =
      refMass (liveReference (FourOriginalTreeWords d n k) Ω) G := by
  simp only [fourOriginalFixedRawResidual,dif_pos hk]
  exact nativeFourLiveResponse_reference _ _ pattern step select msg G _ Ω

/-- Peel the original independent pad tape in the complete native Four
clock. The exact plaintext and ciphertext frontiers at every cut are the
retained physical words of the original bottom-up schedule. -/
theorem nativeFourOriginalFixedRawPath_eq {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n))
    (ready : ℕ → Bool) (finish : ∀ k, FourOriginalTreeKeys d n k)
    (k h : ℕ) (hk : k+h ≤ (Order d).length)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n k × S) ℂ) (F : Clear pattern V s d k) :
    let m := fun _ => 3*n
    let accept (j : ℕ) := if ready j then Finset.univ.filter (fun y : Word (3*n) => supportedCSSReport V (trapBlock y)) else ∅
    let key := fourOriginalKeySuffix pattern finish
    let seed (j t : ℕ) (tape : FutureUseMasks m j t) (ψ : Clear pattern V s d j) := ψ.padded (key j t tape) aux
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (amplitudeDensity (G *ᵥ seed k h tape F))) =
    nativeFourFramedSuffix m accept (fourOriginalFixedRawResidual pattern step msg raw select)
      (fourOriginalClearAdvance pattern V s) (fun j => seed j 0 ()) k h G F := by
  intro m accept key seed
  apply nativeFourFramedSuffix_eq_original m step msg raw select accept _ _ seed (Order d).length _ k h hk G F
  intro j t hFit tail K ψ
  have hj : j < (Order d).length := by omega
  let hOrder := fourOriginalTree_prefix hj
  let hList := List.take_succ_eq_append_getElem hj
  let p := fourOriginalKeySuffix pattern finish (j+1) t tail
  cases hReady : ready j with
  | false =>
    have hEmpty : accept j = ∅ := by simp [accept,hReady]
    simp only [hEmpty,Finset.notMem_empty,if_false,Finset.sum_const_zero,smul_zero,Finset.sum_empty]
  | true =>
    have hAccept (y : Word (3*n)) : y ∈ accept j ↔ supportedCSSReport V (trapBlock y) := by
      simp only [accept,hReady,if_true,Finset.mem_filter,Finset.mem_univ,true_and]
    have hCut := fourOriginalPaddedCut_cast hs hOrder hList aux ψ p (step j) (select j) (msg j) (raw j) K
    dsimp only at hCut
    have hSeed (pad : Key (3*n)) : seed j (t+1) (pad,tail) ψ =
        ψ.padded ((fourOriginalKeyAtCut pattern j hj).symm (p,pad)) aux := by
      change ψ.padded (fourOriginalKeySuffix pattern finish j (t+1) (pad,tail)) aux = _
      rw [fourOriginalKeySuffix, dif_pos hj]
    simp only [hSeed]
    unfold fourOriginalKeyAtCut
    refine Eq.trans ?_ (hCut.trans ?_)
    · apply congrArg (_ • ·)
      apply Finset.sum_congr rfl
      intro pad _
      split
      · rename_i hv
        have hV := (hAccept _).mp hv
        rw [if_pos hV]
        rfl
      · rename_i hv
        have hV := mt (hAccept _).mpr hv
        rw [if_neg hV]
    · apply Finset.sum_congr rfl
      intro q _
      rw [← Equiv.sum_comp (fourReportWordEquiv n)]
      have hFilter : accept j = Finset.univ.filter (fun y : Word (3*n) => supportedCSSReport V (trapBlock y)) := by
        ext y
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hAccept y
      rw [hFilter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      split
      · rename_i hv
        have hV : supportedCSSReport V (trapBlock y) := hv
        rw [if_pos hV]
        simp only [fourOriginalFixedRawResidual,fourOriginalClearAdvance,dif_pos hj,seed,key,p,fourReportWordEquiv]
        try rfl
      · rename_i hv
        have hV : ¬ supportedCSSReport V (trapBlock y) := hv
        rw [if_neg hV]

private def fourOriginalMasksOf {n : ℕ} (q : ℕ → Key (3*n)) :
    (k h : ℕ) → FutureUseMasks (fun _ => 3*n) k h
  | _,0 => ()
  | k,h+1 => (q k,fourOriginalMasksOf q (k+1) h)

private theorem fourOriginalMasksOf_table {n : ℕ} (q : ℕ → Key (3*n)) (k h : ℕ) :
    fourOriginalMasksOf q k h = futureUseMasksEquiv (fun _ => 3*n) k h (fun i => q (k+i.val)) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change (q k,fourOriginalMasksOf q (k+1) h) = (q k,futureUseMasksEquiv (fun _ => 3*n) (k+1) h _)
    refine Prod.ext ?_ ?_
    · rfl
    rw [ih]
    apply congrArg (fun table : Fin h → Key (3*n) => futureUseMasksEquiv (fun _ => 3*n) (k+1) h table)
    funext i
    change q (k+1+i.val) = q (k+i.succ.val)
    exact congrArg q (by simp only [Fin.val_succ]; omega)

private theorem fourOriginalKeyTape_step {d n : ℕ} (pattern : Fin n → Bool) (old : FourOriginalTreeKeys d n 0)
    (k : ℕ) (hk : k < (Order d).length) :
    fourOriginalKeyAtCut pattern k hk (fourOriginalKeyTape pattern k hk.le old).1 =
      ((fourOriginalKeyTape pattern (k+1) (Nat.succ_le_of_lt hk) old).1,
        (fourOriginalKeyTape pattern (k+1) (Nat.succ_le_of_lt hk) old).2 (Fin.last k)) := by
  refine Prod.ext ?_ ?_
  · rfl
  change (fourOriginalKeyAtCut pattern k hk (fourOriginalKeyTape pattern k hk.le old).1).2 =
    Fin.snoc (α := fun _ => Key (3*n)) (fourOriginalKeyTape pattern k hk.le old).2
      (fourOriginalKeyAtCut pattern k hk (fourOriginalKeyTape pattern k hk.le old).1).2 (Fin.last k)
  rw [Fin.snoc_last]

/-- Reconstruct each earlier original live key table from the actual
retained terminal keys and the same consumed pad word at each native cut. -/
private theorem fourOriginalKeySuffix_reconstruct {d n : ℕ} (pattern : Fin n → Bool)
    (old : FourOriginalTreeKeys d n 0) (finish : ∀ k, FourOriginalTreeKeys d n k) (q : ℕ → Key (3*n))
    (hSpent : ∀ j (hj : j < (Order d).length),
      q j = (fourOriginalKeyTape pattern (j+1) (Nat.succ_le_of_lt hj) old).2 (Fin.last j))
    (k h : ℕ) (hk : k+h ≤ (Order d).length)
    (hFinish : finish (k+h) = (fourOriginalKeyTape pattern (k+h) hk old).1) :
    fourOriginalKeySuffix pattern finish k h (fourOriginalMasksOf q k h) =
      (fourOriginalKeyTape pattern k (by omega : k ≤ (Order d).length) old).1 := by
  induction h generalizing k with
  | zero => exact hFinish
  | succ h ih =>
    have hi : k < (Order d).length := by omega
    have he : k+1+h = k+(h+1) := by omega
    have hNext : k+1+h ≤ (Order d).length := he.symm ▸ hk
    have hTerm : finish (k+1+h) = (fourOriginalKeyTape pattern (k+1+h) hNext old).1 := by
      exact (show ∀ u (hu : u ≤ (Order d).length), u = k+(h+1) →
          finish u = (fourOriginalKeyTape pattern u hu old).1 from fun u hu eq => by subst u; exact hFinish) _ _ he
    change fourOriginalKeySuffix pattern finish k (h+1) (q k,fourOriginalMasksOf q (k+1) h) = _
    rw [fourOriginalKeySuffix,dif_pos hi,ih (k+1) hNext hTerm,hSpent k hi,
      ← fourOriginalKeyTape_step pattern old k hi,Equiv.symm_apply_apply]

private noncomputable def fourOriginalTerminalKeyEquiv (d n : ℕ) : FourOriginalTreeKeys d n (Order d).length ≃ Key n :=
  let root : FourOriginalLiveLeaf (Prefix d (Order d).length) ≃ Unit :=
    (Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t) (List.take_length (l := Order d)))).trans
      (fourOriginalLiveLeaf_done d)
  (Equiv.arrowCongr root (Equiv.refl (Key n))).trans (Equiv.funUnique Unit (Key n))

/-- The initial original leaf key table is exactly one retained physical
root pad and a uniform chronological table of consumed pads. -/
noncomputable def fourOriginalChronologicalKeyEquiv {d n : ℕ} (pattern : Fin n → Bool) :
    FourOriginalTreeKeys d n 0 ≃ Key n × FutureUseMasks (fun _ => 3*n) 0 (Order d).length :=
  (fourOriginalKeyTape pattern (Order d).length le_rfl).trans
    ((fourOriginalTerminalKeyEquiv d n).prodCongr (futureUseMasksEquiv (fun _ => 3*n) 0 (Order d).length))

private theorem fourOriginalChronologicalKeyEquiv_inverse {d n : ℕ} (pattern : Fin n → Bool)
    (root : Key n) (tape : FutureUseMasks (fun _ => 3*n) 0 (Order d).length) :
    fourOriginalKeySuffix pattern (d := d) (fun _ _ => root) 0 (Order d).length tape =
      (fourOriginalChronologicalKeyEquiv pattern).symm (root,tape) := by
  let N := (Order d).length
  let E := fourOriginalChronologicalKeyEquiv (d := d) pattern
  let old := E.symm (root,tape)
  let table := (futureUseMasksEquiv (fun _ => 3*n) 0 N).symm tape
  let q (j : ℕ) := if h : j < N then table ⟨j,h⟩ else 0
  let finish : ∀ k, FourOriginalTreeKeys d n k := fun _ _ => root
  have hE : E old = (root,tape) := E.apply_symm_apply _
  have hRoot : fourOriginalTerminalKeyEquiv d n (fourOriginalKeyTape pattern N le_rfl old).1 = root :=
    congrArg Prod.fst hE
  have hLast : finish N = (fourOriginalKeyTape pattern N le_rfl old).1 := by
    apply (fourOriginalTerminalKeyEquiv d n).injective
    exact hRoot.symm
  have hTape : (fourOriginalKeyTape pattern N le_rfl old).2 = table := by
    have hh : futureUseMasksEquiv (fun _ => 3*n) 0 N (fourOriginalKeyTape pattern N le_rfl old).2 = tape := congrArg Prod.snd hE
    exact (Equiv.symm_apply_apply _ _).symm.trans
      (congrArg (futureUseMasksEquiv (fun _ => 3*n) 0 N).symm hh)
  have hSpent (j : ℕ) (hj : j < N) :
      q j = (fourOriginalKeyTape pattern (j+1) (Nat.succ_le_of_lt hj) old).2 (Fin.last j) := by
    change (if h : j < N then table ⟨j,h⟩ else 0) = _
    rw [dif_pos hj,← hTape,fourOriginalKeyTape_spent pattern old N le_rfl ⟨j,hj⟩]
  have hMasks : fourOriginalMasksOf q 0 N = tape := by
    rw [fourOriginalMasksOf_table]
    have hp : (fun i : Fin N => q (0+i.val)) = table := by
      funext i
      simp only [q,Nat.zero_add,dif_pos i.isLt,Fin.eta]
    rw [hp,(futureUseMasksEquiv (fun _ => 3*n) 0 N).apply_symm_apply]
  change fourOriginalKeySuffix pattern finish 0 N tape = old
  rw [← hMasks]
  have hTerm (u : ℕ) (hu : u ≤ N) (he : u = N) : finish u = (fourOriginalKeyTape pattern u hu old).1 := by
    subst u
    exact hLast
  exact fourOriginalKeySuffix_reconstruct pattern old finish q hSpent 0 N (by omega) (hTerm _ _ (Nat.zero_add N))

/-- For each retained physical root key, averaging the literal original
leaf-key fiber gives the complete framed exclusive native Four replay.
The root key is still available to the original target controller. -/
theorem nativeFourOriginalFixedRootRawPath_eq {ambient d n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) {S : Type*} [Fintype S] [DecidableEq S] (aux : S → ℂ)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (3*n)) (ready : ℕ → Bool) (root : Key n)
    (G : Matrix (Qubits ambient) (FourOriginalTreeWords d n 0 × S) ℂ) (F : Clear pattern V s d 0) :
    let m := fun _ => 3*n
    let N := (Order d).length
    let accept (j : ℕ) := if ready j then Finset.univ.filter (fun y : Word (3*n) => supportedCSSReport V (trapBlock y)) else ∅
    let E := fourOriginalChronologicalKeyEquiv (d := d) pattern
    (Fintype.card (FutureUseMasks m 0 N) : ℂ)⁻¹ • (∑ tape : FutureUseMasks m 0 N,
      nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
        (amplitudeDensity (G *ᵥ F.padded (E.symm (root,tape)) aux))) =
    nativeFourFramedSuffix m accept (fourOriginalFixedRawResidual pattern step msg raw select)
      (fourOriginalClearAdvance pattern V s) (fun _ ψ => ψ.padded (fun _ => root) aux) 0 N G F := by
  intro m N accept E
  have h := nativeFourOriginalFixedRawPath_eq pattern V s hs aux step msg raw select ready
    (fun _ _ => root) 0 N (by omega) G F
  dsimp only at h
  refine Eq.trans ?_ h
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro tape _
  exact congrArg (fun key => nativePacketPhysicalSuffix m step msg raw select accept 0 N tape
    (amplitudeDensity (G *ᵥ F.padded key aux))) (fourOriginalChronologicalKeyEquiv_inverse pattern root tape).symm

end QSampVerif.Distillation
