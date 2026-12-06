import Theorems.Lem_QSampVerif_NativeFourOriginalRosterClear

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9800

namespace QSampVerif.Distillation

open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev Cut (d n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((Order d).take k)

private noncomputable def ideal (n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) : Word n → ℂ :=
  mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)

/-- The clear vector on every final original root before applying its
original key. Its chart also retains the case of a depth-zero job. -/
noncomputable def fourOriginalRosterIdealRoots {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (Word (width j))) (s : Fin jobs → ℂ) :
    FourOriginalRosterClear d width pattern V s (jobs*(Order d).length) :=
  fun j => ⟨fun _ => ideal (width j) (pattern j) (V j) (s j), fun _ => false,
    fun _ _ => ⟨1, by simp only [ideal, mixedSingleWalsh_involutive, mul_one]⟩⟩

private theorem terminalComponent {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
    {k : ℕ} (hk : k = (Order d).length) (F : Cut d n pattern V s k)
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter fun j => fault j = true).card < 2^d)
    (hUnit : vectorWeight (ideal n pattern V s) = 1) :
    ∃ c : ℂ, F.weight = ‖c‖^2 ∧
      ∀ key : FourOriginalTreeKeys d n k, ∀ x : FourOriginalTreeWords d n k,
      F.padded key (fun _ : Unit => 1) (x,()) =
        c * ∏ l : FourOriginalLiveLeaf ((Order d).take k), (wordPadMatrix (key l) *ᵥ ideal n pattern V s) (x l) := by
  subst k
  let E := fourOriginalClearTerminalRoot d
  let l := E.symm ()
  obtain ⟨c,hc⟩ := fourOriginalClearTerminal_clean F fault hF hLow l
  change F.columns l = c • ideal n pattern V s at hc
  have hOne (g : FourOriginalLiveLeaf ((Order d).take (Order d).length) → ℂ) : (∏ i, g i) = g l := by
    rw [← E.symm.prod_comp]
    exact Fintype.prod_unique _
  refine ⟨c,?_,?_⟩
  · unfold FourOriginalClearFrontier.weight
    rw [← E.symm.prod_comp,Fintype.prod_unique]
    change vectorWeight (F.columns l) = _
    rw [hc]
    simp only [vectorWeight, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    change ‖c‖^2 * vectorWeight (ideal n pattern V s) = _
    rw [hUnit,mul_one]
  · intro key x
    simp only [FourOriginalClearFrontier.padded, mul_one, hOne, hc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Every below-threshold job in the original mixed-width roster ends
in its ideal padded root. One joint scalar accounts for the complete
clear branch beside the arbitrary shared ciphertext reference. -/
theorem FourOriginalRosterClear.padded_terminal_eq {jobs : ℕ} {d : ℕ} {width : Fin jobs → ℕ}
    {pattern : ∀ j, Fin (width j) → Bool} {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}
    (F : FourOriginalRosterClear d width pattern V s (jobs*(Order d).length))
    (fault : Fin jobs → Fin (4^d) → Bool) (hF : ∀ j, (F j).SupportBound (fault j))
    (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    ∃ c : ℂ, F.weight = ‖c‖^2 ∧ ∀ (key : ∀ j, Key (width j)) {S : Type*} (aux : S → ℂ),
      F.padded (fun j _ => key j) aux = c • (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => key j) aux := by
  have hEach (j : Fin jobs) := terminalComponent (fourOriginalRosterProgress_end d j) (F j) (fault j) (hF j) (hLow j) (hUnit j)
  choose c hMass hColumn using hEach
  refine ⟨∏ j, c j, ?_,?_⟩
  · simp only [FourOriginalRosterClear.weight, hMass, norm_prod, Finset.prod_pow]
  · intro key S aux
    funext x
    have hProduct : (∏ j, (F j).padded (fun _ => key j) (fun _ : Unit => 1) (x.1 j,())) =
        ∏ j, c j * ∏ l, (wordPadMatrix (key j) *ᵥ ideal (width j) (pattern j) (V j) (s j)) (x.1 j l) :=
      Finset.prod_congr rfl fun j _ => hColumn j (fun _ => key j) (x.1 j)
    rw [FourOriginalRosterClear.padded, hProduct, Finset.prod_mul_distrib]
    simp only [FourOriginalRosterClear.padded, Pi.smul_apply, smul_eq_mul,
      fourOriginalRosterIdealRoots, FourOriginalClearFrontier.padded, mul_one, mul_assoc]

end QSampVerif.Distillation
