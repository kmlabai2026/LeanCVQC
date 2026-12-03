import Theorems.Lem_QSampVerif_HonestBasicHadamardTree
import Theorems.Lem_QSampVerif_GadgetNativeResourceChart

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.TrapCode

open QAlgorithms Distillation PauliBinary
open scoped Matrix

private abbrev FlatTrapWidth (v : ℕ) := 3 * 7 ^ v
private abbrev Word (w : ℕ) := Fin w → ZMod 2

/-- Express an ordinary pair of native physical words in the basic source's
unpermuted two-block coordinate convention. -/
def basicPairChart {v : ℕ} (π : Equiv.Perm (Positions v)) (a b : Report v) : Word (2 * FlatTrapWidth v) :=
  pairJoin ![flatTrapReport (a ∘ π), flatTrapReport (b ∘ π)]

/-- The native evaluation resource keys are the two original surviving
endpoint pads from the basic H tree, transported through its private chart. -/
noncomputable def basicHadamardRootPads (v h : ℕ) (k : LeafPads (2 * FlatTrapWidth v) h)
    (π : Equiv.Perm (Positions v)) (j : Fin 2) : Pad (Positions v) :=
  let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
  let e : Positions v ≃ Fin (FlatTrapWidth v) := finProdFinEquiv
  ⟨pairBlock key.1 j ∘ e ∘ π.symm, pairBlock key.2 j ∘ e ∘ π.symm⟩

private theorem basicPairChart_coordinate {v : ℕ} (π : Equiv.Perm (Positions v))
    (a b : Report v) (s : Fin 2) (j : Fin (FlatTrapWidth v)) :
    basicPairChart π a b (finProdFinEquiv (s,j)) =
      (![flatTrapReport (a ∘ π),flatTrapReport (b ∘ π)] : Fin 2 → Word (FlatTrapWidth v)) s j :=
  congrFun (pairBlock_pairJoin _ s) j

private theorem basicPairChart_add {v : ℕ} (π : Equiv.Perm (Positions v)) (a b c d : Report v) :
    basicPairChart π a b + basicPairChart π c d = basicPairChart π (a+c) (b+d) := by
  funext l
  obtain ⟨⟨s,j⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (FlatTrapWidth v) ≃ _).surjective l
  rw [Pi.add_apply,basicPairChart_coordinate,basicPairChart_coordinate,basicPairChart_coordinate]
  fin_cases s <;> rfl

private theorem basicPairChart_dot {v : ℕ} (π : Equiv.Perm (Positions v)) (a b c d : Report v) :
    basicPairChart π a b ⬝ᵥ basicPairChart π c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  unfold dotProduct
  let e : Fin 2 × Fin (FlatTrapWidth v) ≃ Fin (2 * FlatTrapWidth v) := finProdFinEquiv
  let f : Fin (FlatTrapWidth v) ≃ Positions v := finProdFinEquiv.symm.trans π
  rw [← Equiv.sum_comp e (fun j => basicPairChart π a b j * basicPairChart π c d j),Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [e,basicPairChart_coordinate,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrArg₂ (· + ·) (Equiv.sum_comp f (fun i => a i * c i)) (Equiv.sum_comp f (fun i => b i * d i))

private theorem basicPairChart_restore {v : ℕ} (π : Equiv.Perm (Positions v)) (w : Word (2 * FlatTrapWidth v)) :
    let e : Positions v ≃ Fin (FlatTrapWidth v) := finProdFinEquiv
    basicPairChart π (pairBlock w 0 ∘ e ∘ π.symm) (pairBlock w 1 ∘ e ∘ π.symm) = w := by
  dsimp only
  funext l
  let e : Positions v ≃ Fin (FlatTrapWidth v) := finProdFinEquiv
  let f : Fin 2 × Fin (FlatTrapWidth v) ≃ Fin (2 * FlatTrapWidth v) := finProdFinEquiv
  obtain ⟨⟨s,j⟩,rfl⟩ := f.surjective l
  rw [basicPairChart_coordinate]
  have h (i : Fin 2) : flatTrapReport ((pairBlock w i ∘ e ∘ π.symm) ∘ π) j = pairBlock w i j := by
    change pairBlock w i (e (π.symm (π (e.symm j)))) = _
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  fin_cases s <;> exact h _

/-- The actual accepted native-address root of the ordinary H tree has
exactly the resource amplitude consumed by the evaluator. -/
theorem honestBasicHadamardTree_native_resource (v h : ℕ) (k : LeafPads (2 * FlatTrapWidth v) h)
    (π : Equiv.Perm (Positions v)) (a b : Report v) :
    let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
    let p := basicHadamardRootPads v h k π
    (wordPadMatrix key *ᵥ trapHadamardAmplitudes v) (basicPairChart π a b) =
      encryptedHadamardResource v π (p 0) (p 1) a b := by
  dsimp only
  let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
  let p := basicHadamardRootPads v h k π
  have hX : basicPairChart π (p 0).x (p 1).x = key.1 := basicPairChart_restore π key.1
  have hZ : basicPairChart π (p 0).z (p 1).z = key.2 := basicPairChart_restore π key.2
  change (wordPadMatrix key *ᵥ trapHadamardAmplitudes v) (basicPairChart π a b) = _
  rw [wordPadMatrix_apply,← hX,← hZ,basicPairChart_add,basicPairChart_dot,encryptedHadamardResource_pairChart]
  rfl

/-- Summing the original raw preparation reports leaves the exact native H
resource density with no probabilistic loss. -/
theorem honestBasicHadamardTree_native_density (v h : ℕ) (k : LeafPads (2 * FlatTrapWidth v) h)
    (π : Equiv.Perm (Positions v)) (a b a' b' : Report v) :
    let out := honestBasicHadamardTree v h k
    let p := basicHadamardRootPads v h k π
    (∑ r, out r (basicPairChart π a b) * star (out r (basicPairChart π a' b'))) =
      encryptedHadamardResource v π (p 0) (p 1) a b * star (encryptedHadamardResource v π (p 0) (p 1) a' b') := by
  have hOut := (honestBasicHadamardTree_output v h k).2 (basicPairChart π a b) (basicPairChart π a' b')
  rw [honestBasicHadamardTree_native_resource, honestBasicHadamardTree_native_resource] at hOut
  exact hOut

end QSampVerif.TrapCode
