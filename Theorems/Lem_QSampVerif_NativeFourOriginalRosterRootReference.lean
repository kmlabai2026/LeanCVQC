import Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanAverage
import Theorems.Lem_QSampVerif_PauliSecrecy
import Theorems.Lem_QSampVerif_GadgetPhysicalOneFault

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10300
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix Kronecker

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev N (d jobs : ℕ) := jobs*(fourTreeNodeOrder d).length

private theorem padEntry_mean {n : ℕ} (ψ : Word n → ℂ) (hUnit : vectorWeight ψ = 1) (u v : Word n) :
    (Fintype.card (Key n) : ℂ)⁻¹ *
      ∑ p : Key n, amplitudeDensity (wordPadMatrix p *ᵥ ψ) u v =
      if u = v then (Fintype.card (Word n) : ℂ)⁻¹ else 0 := by
  let f (x : Word n) (z : Word n) := amplitudeDensity (wordPadMatrix (x,z) *ᵥ ψ) u v
  have hSignReal (z : ZMod 2) : star (PauliBinary.sign z) = PauliBinary.sign z := by
    by_cases hz : z = 0 <;> simp [PauliBinary.sign,hz]
  have hPoint (x z : Word n) : f x z =
      PauliBinary.sign (z ⬝ᵥ (u+v)) * (ψ (u+x) * star (ψ (v+x))) := by
    have hX : x+x = 0 := by funext j; exact CharTwo.add_eq_zero.mpr rfl
    have hAdd : u+x+(v+x) = u+v := by calc
      _ = u+v+(x+x) := by abel
      _ = _ := by rw [hX,add_zero]
    have hSigns : PauliBinary.sign (z ⬝ᵥ (u+x)) * PauliBinary.sign (z ⬝ᵥ (v+x)) =
        PauliBinary.sign (z ⬝ᵥ (u+v)) := by rw [← PauliBinary.sign_add,← dotProduct_add,hAdd]
    simp only [f,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,wordPadMatrix_apply,star_mul,hSignReal]
    rw [← hSigns]
    ring
  have hSame : u+v = 0 ↔ u = v := by
    constructor
    · intro h
      funext j
      exact CharTwo.add_eq_zero.mp (congrFun h j)
    · rintro rfl
      funext j
      exact CharTwo.add_eq_zero.mpr rfl
  change (Fintype.card (Word n × Word n) : ℂ)⁻¹ * (∑ p : Word n × Word n, f p.1 p.2) = _
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp_rw [hPoint,← Finset.sum_mul,sum_sign_pairing,hSame]
  by_cases h : u = v
  · subst v
    have hReindex : (∑ x : Word n, ψ (u+x) * star (ψ (u+x))) = ∑ x : Word n, ψ x * star (ψ x) :=
      Equiv.sum_comp (Equiv.addLeft u) (fun x => ψ x * star (ψ x))
    rw [← Finset.mul_sum,hReindex,if_pos rfl]
    have hTrace : (∑ x, ψ x * star (ψ x)) = 1 := by
      simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum]
      change ((vectorWeight ψ : ℝ) : ℂ) = 1
      rw [hUnit,Complex.ofReal_one]
    rw [hTrace,mul_one]
    have hCard : (Fintype.card (Word n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [if_true,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hCard,mul_one]
  · simp only [if_neg h,zero_mul,Finset.sum_const_zero,mul_zero]

variable {jobs d : ℕ} (width : Fin jobs → ℕ)

private noncomputable def finalLive (j : Fin jobs) :
    FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d (N d jobs) j)) ≃ Unit :=
  (Equiv.cast (congrArg (fun k => FourOriginalLiveLeaf ((fourTreeNodeOrder d).take k))
    (fourOriginalRosterProgress_end d j))).trans (fourOriginalClearTerminalRoot d)

/-- The last Four chart contains one surviving word at each original
roster job, with its own physical width. -/
noncomputable def fourOriginalRosterRootWordsEquiv :
    FourOriginalRosterWords d width (N d jobs) ≃ (∀ j, Word (width j)) :=
  Equiv.piCongrRight (fun j => ((Equiv.arrowCongr (finalLive (d := d) j) (Equiv.refl _)).trans
    (Equiv.funUnique Unit (Word (width j)))))

/-- A uniform average over the genuine kept original root pads gives
the live maximally mixed reference while retaining the exact outside
density. This also covers the depth-zero and empty rosters. -/
theorem fourOriginalRosterIdealRoots_mean {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (Word (width j))) (s : Fin jobs → ℂ) (aux : S → ℂ)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let Roots := ∀ j, Key (width j)
    let L := FourOriginalRosterWords d width (N d jobs)
    (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, amplitudeDensity
      ((fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux)) =
      liveReference L (amplitudeDensity aux) := by
  intro Roots L
  let E := fourOriginalRosterRootWordsEquiv (d := d) width
  let ψ j := mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))
  let ket (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
  have hKet (root : Roots) (u : L) (r : S) :
      ket root (u,r) = (∏ j : Fin jobs, (wordPadMatrix (root j) *ᵥ ψ j) (E u j)) * aux r := by
    unfold ket FourOriginalRosterClear.padded
    apply congrArg (· * aux r)
    apply Finset.prod_congr rfl
    intro j _
    let e := finalLive (d := d) j
    change (∏ l, (wordPadMatrix (root j) *ᵥ ψ j) (u j l)) * 1 = _
    rw [mul_one,← e.symm.prod_comp,Fintype.prod_unique]
    rfl
  ext ⟨u,r⟩ ⟨v,z⟩
  let f (j : Fin jobs) (p : Key (width j)) := amplitudeDensity (wordPadMatrix p *ᵥ ψ j) (E u j) (E v j)
  have hEntry (root : Roots) : amplitudeDensity (ket root) (u,r) (v,z) =
      (∏ j : Fin jobs, f j (root j)) * amplitudeDensity aux r z := by
    simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,hKet,star_mul,f]
    rw [show star (∏ j : Fin jobs, (wordPadMatrix (root j) *ᵥ ψ j) (E v j)) =
      ∏ j : Fin jobs, star ((wordPadMatrix (root j) *ᵥ ψ j) (E v j)) from map_prod (starRingEnd ℂ) _ _,
      Finset.prod_mul_distrib]
    ring
  have hCard : (Fintype.card Roots : ℂ)⁻¹ = ∏ j : Fin jobs, (Fintype.card (Key (width j)) : ℂ)⁻¹ := by
    change (Fintype.card (∀ j, Key (width j)) : ℂ)⁻¹ = _
    rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib]
  have hDim : (Fintype.card L : ℂ)⁻¹ = ∏ j : Fin jobs, (Fintype.card (Word (width j)) : ℂ)⁻¹ := by
    rw [Fintype.card_congr E,Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib]
  have hTwirl (j : Fin jobs) : (Fintype.card (Key (width j)) : ℂ)⁻¹ * (∑ p, f j p) =
      if E u j = E v j then (Fintype.card (Word (width j)) : ℂ)⁻¹ else 0 :=
    padEntry_mean (ψ j) (hUnit j) (E u j) (E v j)
  change ((_ : ℂ) • (∑ p : Roots, amplitudeDensity (ket p))) (u,r) (v,z) = _
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,hEntry,← Finset.sum_mul]
  rw [← Fintype.prod_sum f,hCard,← mul_assoc,← Finset.prod_mul_distrib]
  simp only [hTwirl,liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hDim]
  by_cases h : u = v
  · subst v
    simp only [if_true,mul_one]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp (fun hEq : E u = E v => h (E.injective hEq))
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),zero_mul,mul_zero,zero_mul]

/-- The kept-root reference is the exact average born mass after any
fixed outer ciphertext map and the same outside ket. -/
theorem fourOriginalRosterIdealRoots_meanMass {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B]
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (Word (width j))) (s : Fin jobs → ℂ) (aux : S → ℂ)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1)
    (G : Matrix B (FourOriginalRosterWords d width (N d jobs) × S) ℂ) :
    let Roots := ∀ j, Key (width j)
    let L := FourOriginalRosterWords d width (N d jobs)
    (Fintype.card Roots : ℝ)⁻¹ * (∑ root : Roots, bornWeight (G *ᵥ
      (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux)) =
      refMass (liveReference L (amplitudeDensity aux)) G := by
  intro Roots L
  have h := congrArg (fun ρ => refMass ρ G) (fourOriginalRosterIdealRoots_mean (d := d) width pattern V s aux hUnit)
  change refMass ((Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, amplitudeDensity
    ((fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux))) G = _ at h
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,refMass_realScale,refMass_sum] at h
  simpa only [amplitudeDensity,refMass_ket,bornWeight] using h

end QSampVerif.Distillation
