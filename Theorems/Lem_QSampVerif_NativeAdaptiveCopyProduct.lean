import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {N : ℕ} {w : I → ℕ}

/-- Each copy has a persistent ordered bank that can become entangled
internally while remaining factored from the other copies. -/
def copyProduct (bank : ∀ i, Fin (w i) ↪ Fin N) (v : ∀ i, QState (w i))
    (passive : QState N) : QState N :=
  fun x => passive x * ∏ i, v i (x ∘ bank i)

private theorem fiber_read {n : ℕ} (e : Fin n ↪ Fin N) (u : Qubits n)
    (rest : {i : Fin N // i ∉ Set.range e} → Bool) :
    (wireSubsetBasisEquiv e).symm (u,rest) ∘ e = u :=
  congrArg Prod.fst ((wireSubsetBasisEquiv e).apply_symm_apply (u,rest))

private theorem fiber_other {n : ℕ} (e : Fin n ↪ Fin N) (u v : Qubits n)
    (rest : {i : Fin N // i ∉ Set.range e} → Bool) (q : Fin N) (hq : q ∉ Set.range e) :
    (wireSubsetBasisEquiv e).symm (u,rest) q = (wireSubsetBasisEquiv e).symm (v,rest) q := by
  let j : {i : Fin N // i ∉ Set.range e} := ⟨q,hq⟩
  have read (p : Qubits n) : (wireSubsetBasisEquiv e).symm (p,rest) q = rest j :=
    congrFun (congrArg Prod.snd ((wireSubsetBasisEquiv e).apply_symm_apply (p,rest))) j
  exact (read u).trans (read v).symm

theorem copyProduct_zero {bank : ∀ i, Fin (w i) ↪ Fin N} {v : ∀ i, QState (w i)}
    {passive : QState N} (i : I) (h : v i = 0) : copyProduct bank v passive = 0 := by
  funext x
  change passive x * (∏ j, v j (x ∘ bank j)) = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h _), mul_zero]

/-- A complete contiguous record on one bank updates exactly that copy's
local state. The passive bank and all the other copy vectors are held
in the same computational-basis fibers. -/
theorem replay_copyProduct (bank : ∀ i, Fin (w i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (v : ∀ i, QState (w i)) (passive : QState N)
    (hPassive : ∀ i (x y : Qubits N), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (i : I) (records : List (RoundRecord (w i))) :
    (records.map (remapRecord (bank i))).foldl replayRecord (copyProduct bank v passive) =
      copyProduct bank (Function.update v i (records.foldl replayRecord (v i))) passive := by
  let e := bank i
  let split := wireSubsetBasisEquiv e
  let restOf (a : ∀ j, QState (w j)) (s : {i : Fin N // i ∉ Set.range e} → Bool) : ℂ :=
    let x := split.symm (fun _ => false,s)
    passive x * ∏ j ∈ (Finset.univ : Finset I).erase i, a j (x ∘ bank j)
  have hFactor (a : ∀ j, QState (w j)) (x : Qubits (w i)) (s : {i : Fin N // i ∉ Set.range e} → Bool) :
      copyProduct bank a passive (split.symm (x,s)) = restOf a s * a i x := by
    let y := split.symm (x,s)
    let z := split.symm (fun _ => false,s)
    have hOff (q : Fin N) (hq : q ∉ Set.range e) : y q = z q :=
      fiber_other e x (fun _ => false) s q hq
    have hRead (j : I) (hj : j ≠ i) : y ∘ bank j = z ∘ bank j := by
      funext q
      apply hOff
      intro hx
      obtain ⟨p,he⟩ := hx
      exact hSep i j hj.symm p q he
    change passive y * (∏ j, a j (y ∘ bank j)) = restOf a s * a i x
    rw [hPassive i y z hOff, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hHere : y ∘ bank i = x := fiber_read e x s
    rw [hHere]
    have hProd : (∏ j ∈ (Finset.univ : Finset I).erase i, a j (y ∘ bank j)) =
        ∏ j ∈ (Finset.univ : Finset I).erase i, a j (z ∘ bank j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hRead j (Finset.mem_erase.mp hj).1]
    rw [hProd]
    change _ = (passive z * (∏ j ∈ (Finset.univ : Finset I).erase i, a j (z ∘ bank j))) * a i x
    rw [mul_assoc]
  let new := Function.update v i (records.foldl replayRecord (v i))
  have hRest (s : {i : Fin N // i ∉ Set.range e} → Bool) : restOf new s = restOf v s := by
    dsimp only [restOf]
    apply congrArg (fun z => passive (split.symm (fun _ => false,s)) * z)
    apply Finset.prod_congr rfl
    intro j hj
    rw [show new j = v j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  funext y
  let x := (split y).1
  let s := (split y).2
  have hy : split.symm (x,s) = y := split.symm_apply_apply y
  rw [← hy]
  calc
    _ = restOf v s * records.foldl replayRecord (v i) x :=
      replayRecords_remap_product e records (copyProduct bank v passive) (v i) (restOf v) (hFactor v) x s
    _ = _ := by
      rw [hFactor new x s,hRest,show new i = records.foldl replayRecord (v i) from Function.update_self _ _ _]

abbrev CopyRecords (w : I → ℕ) := (i : I) × List (RoundRecord (w i))

def placedRecords (bank : ∀ i, Fin (w i) ↪ Fin N) (schedule : List (CopyRecords w)) : List (RoundRecord N) :=
  schedule.flatMap fun r => r.2.map (remapRecord (bank r.1))

def localRecords (v : ∀ i, QState (w i)) (schedule : List (CopyRecords w)) : ∀ i, QState (w i) :=
  schedule.foldl (fun state r => Function.update state r.1 (r.2.foldl replayRecord (state r.1))) v

/-- The actual full record fold factors into the ordered bank records.
The schedule may visit one copy again after others, as happens when
all edge sweeps precede the terminal downgrade phase. -/
theorem replay_copyProducts (bank : ∀ i, Fin (w i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (v : ∀ i, QState (w i)) (passive : QState N)
    (hPassive : ∀ i (x y : Qubits N), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (schedule : List (CopyRecords w)) :
    (placedRecords bank schedule).foldl replayRecord (copyProduct bank v passive) =
      copyProduct bank (localRecords v schedule) passive := by
  induction schedule generalizing v with
  | nil => rfl
  | cons r tail ih =>
    simp only [placedRecords, List.flatMap_cons, List.foldl_append, localRecords, List.foldl_cons]
    rw [replay_copyProduct bank hSep v passive hPassive r.1 r.2]
    exact ih _

/-- Apply the bank factorization to an adaptive run after reading its
literal scheduled records, before any selected output is revealed. -/
theorem adaptivePath_copyProducts (P : Prover) (next : Transcript → Str) (i k : ℕ) (a : Path P i k)
    (tr : Transcript) (bank : ∀ i, Fin (w i) ↪ Fin P.n)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b)
    (v : ∀ i, QState (w i)) (passive : QState P.n)
    (hPassive : ∀ i (x y : Qubits P.n), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (schedule : List (CopyRecords w)) (hRecords : adaptiveRecords P next i k a tr = placedRecords bank schedule) :
    (adaptivePath P next i k a tr (copyProduct bank v passive)).2 = copyProduct bank (localRecords v schedule) passive := by
  have h := congrArg Prod.snd (adaptivePath_eq_replay P next i k a tr (copyProduct bank v passive))
  dsimp only at h
  rw [h,hRecords]
  exact replay_copyProducts bank hSep v passive hPassive schedule

def copyWires (bank : ∀ i, Fin (w i) ↪ Fin N) : Finset (Fin N) :=
  Finset.univ.biUnion (fun i : I => Finset.univ.map (bank i))

def unusedProduct (bank : ∀ i, Fin (w i) ↪ Fin N) (ket : Fin N → Bool → ℂ) : QState N :=
  fun x => ∏ q ∈ Finset.univ \ copyWires bank, ket q (x q)

theorem unusedProduct_independent (bank : ∀ i, Fin (w i) ↪ Fin N) (ket : Fin N → Bool → ℂ)
    (i : I) (x y : Qubits N) (h : ∀ q, q ∉ Set.range (bank i) → x q = y q) :
    unusedProduct bank ket x = unusedProduct bank ket y := by
  unfold unusedProduct
  apply Finset.prod_congr rfl
  intro q hq
  apply congrArg (ket q)
  apply h q
  rintro ⟨j,rfl⟩
  apply (Finset.mem_sdiff.mp hq).2
  unfold copyWires
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩

/-- An initial product of qubit preparations splits into the real and
trap copy vectors on the checked disjoint physical banks. -/
theorem preparation_split (bank : ∀ i, Fin (w i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b) (ket : Fin N → Bool → ℂ) :
    (fun x : Qubits N => ∏ q, ket q (x q)) =
      copyProduct bank (fun i x => ∏ j : Fin (w i), ket (bank i j) (x j)) (unusedProduct bank ket) := by
  funext x
  let S : I → Finset (Fin N) := fun i => Finset.univ.map (bank i)
  have hSep' : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro q hi hj
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hj
    exact hSep i j hij a b (ha.trans hb.symm)
  have hProduct : (∏ q ∈ copyWires bank, ket q (x q)) =
      ∏ i : I, ∏ j : Fin (w i), ket (bank i j) (x (bank i j)) := by
    change (∏ q ∈ Finset.univ.biUnion S, ket q (x q)) = _
    rw [Finset.prod_biUnion hSep']
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.prod_map _ _ _
  have h := Finset.prod_sdiff (Finset.subset_univ (copyWires bank)) (f := fun q => ket q (x q))
  change _ = (∏ q ∈ Finset.univ \ copyWires bank, ket q (x q)) *
    ∏ i : I, ∏ j : Fin (w i), ket (bank i j) (x (bank i j))
  rw [← hProduct]
  exact h.symm

end

end QSampVerif.NativeFixedTranscript
