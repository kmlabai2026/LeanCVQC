import Theorems.Lem_QSampVerif_NativeFourOriginalMixedOutput

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- Per-node physical plaintext replay in the original mixed orientation,
for a fixed raw/Pauli history and all its strict clear refinements. -/
noncomputable def nativeFourMixedClearTree {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) :
    {h : ℕ} → AcceptedCSSTree n h → TreeReports n h → Word n → ℂ
  | _, .leaf fault, _ => mixedSingleWalsh (publicFrameSplit pattern) (fault.getD (cssAmplitudes V s))
  | _, .node P ch, r =>
    mixedSingleWalsh (publicFrameSplit pattern)
      (framedNode V s P (fun j => (ch j).supportTree.rootBad)
        (fun j => mixedSingleWalsh (publicFrameSplit pattern)
          (nativeFourMixedClearTree pattern V s (ch j) (r.1 j))) r.2)

/-- Returning each survivor to its actual original frame commutes with
the complete tree's framed plaintext calculation. -/
theorem nativeFourMixedClearTree_eq_framed {n h : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (T : AcceptedCSSTree n h) (r : TreeReports n h) :
    nativeFourMixedClearTree pattern V s T r = mixedSingleWalsh (publicFrameSplit pattern) (framedTree V s T r) := by
  induction T with
  | leaf => rfl
  | @node h P ch ih =>
    have hChildren : (fun j => mixedSingleWalsh (publicFrameSplit pattern)
        (nativeFourMixedClearTree pattern V s (ch j) (r.1 j))) =
        fun j => framedTree V s (ch j) (r.1 j) := by
      funext j
      rw [ih j (r.1 j),mixedSingleWalsh_involutive]
    simp only [nativeFourMixedClearTree,framedTree,hChildren]

/-- On a node whose Pauli is the measured label from the native raw
coefficient, the physical replay is exactly the one-cut Kraus body. -/
theorem nativeFourMixedClearTree_node {n h : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (q : Key (3*n)) (ch : Fin 4 → AcceptedCSSTree n h)
    (prior : Fin 4 → TreeReports n h) (r : Reports n) :
    nativeFourMixedClearTree pattern V s (.node (measuredPaulisOfReport q) ch) (prior,r) =
      nativeFourMixedClearBody pattern V s (fun j => (ch j).supportTree.rootBad)
        (fun j => nativeFourMixedClearTree pattern V s (ch j) (prior j)) q r := rfl

/-- All accepted refinements of a below-threshold Four tree have the
original clean physical direction. Its acceptance scalar stays on the
plaintext side, with mass bounded by the original leaf mass. -/
theorem nativeFourMixedClearTree_density_below_threshold {n h : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (T : AcceptedCSSTree n h) (hLeaves : T.supportTree.badLeafCount < 2^h) :
    let ideal := mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)
    let κ := treeMass V s T
    (∑ r : TreeReports n h, amplitudeDensity (nativeFourMixedClearTree pattern V s T r)) =
      (κ : ℂ) • amplitudeDensity ideal ∧
      0 ≤ κ ∧ κ ≤ leafMass V s T := by
  intro ideal κ
  have hGood : T.supportTree.rootBad = false := by
    cases hb : T.supportTree.rootBad
    · rfl
    · exact False.elim ((Nat.not_le_of_gt hLeaves)
        (DistillationTree.pow_le_badLeafCount T.supportTree T.supportTree_obeys hb))
  choose c hC using fun r : TreeReports n h => framedTree_clean V s T hGood r
  have hPhysical (r : TreeReports n h) : nativeFourMixedClearTree pattern V s T r = c r • ideal := by
    have h := hC r
    have hScale : (fun x => cssAmplitudes V s x * c r) = c r • cssAmplitudes V s := by
      funext x
      exact mul_comm _ _
    rw [hScale] at h
    rw [nativeFourMixedClearTree_eq_framed,h,mixedSingleWalsh_smul]
  have hMass (r : TreeReports n h) : vectorWeight (framedTree V s T r) = ‖c r‖^2 := by
    rw [hC r]
    simp only [vectorWeight,norm_mul,mul_pow,← Finset.sum_mul]
    change vectorWeight (cssAmplitudes V s) * ‖c r‖^2 = _
    rw [hNorm,one_mul]
  have hκ : κ = ∑ r, ‖c r‖^2 := Finset.sum_congr rfl fun r _ => hMass r
  refine ⟨?_,treeMass_nonneg V s T,treeMass_le_leafMass V s hs T⟩
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,hPhysical,hκ,amplitudeDensity,Matrix.vecMulVec_apply,
    Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  have hNorm : c r * star (c r) = ((‖c r‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← hNorm]
  ring

end QSampVerif.Distillation
