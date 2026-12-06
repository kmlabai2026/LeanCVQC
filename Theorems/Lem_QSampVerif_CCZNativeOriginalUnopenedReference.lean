import Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedPassive
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeInputTape
import Theorems.Lem_QSampVerif_CCZNativeUnusedGadgetPads

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7050
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript GardenHose
open scoped Classical Matrix Kronecker

private theorem productMean {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] (f : J → K → ℂ) :
    (Fintype.card (J → K) : ℂ)⁻¹ * (∑ k : J → K, ∏ j, f j (k j)) =
      ∏ j, (Fintype.card K : ℂ)⁻¹ * ∑ k : K, f j k := by
  rw [← Fintype.prod_sum f,Finset.prod_mul_distrib,Finset.prod_const,Fintype.card_fun,Nat.cast_pow,inv_pow]
  rfl

private theorem productMean₂ {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    (f : I → J → K → ℂ) :
    (Fintype.card (I → J → K) : ℂ)⁻¹ * (∑ k : I → J → K, ∏ i, ∏ j, f i j (k i j)) =
      ∏ i, ∏ j, (Fintype.card K : ℂ)⁻¹ * ∑ k : K, f i j k := by
  calc
    _ = ∏ i : I, (Fintype.card (J → K) : ℂ)⁻¹ * ∑ k : J → K, ∏ j, f i j (k j) :=
      productMean (J := I) (K := J → K) (fun i k => ∏ j, f i j (k j))
    _ = _ := Finset.prod_congr rfl fun i _ => productMean (f i)

private theorem productMul₂ {I J : Type*} [Fintype I] [Fintype J] (f g : I → J → ℂ) :
    (∏ i, ∏ j, f i j) * (∏ i, ∏ j, g i j) = ∏ i, ∏ j, f i j * g i j := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_distrib).symm

private theorem uniformReference_product {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    (a b : J → A) : (∏ j, nativePacketUniformReference A (a j) (b j)) =
      nativePacketUniformReference (J → A) a b := by
  simp only [nativePacketUniformReference,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases h : a = b
  · subst b
    simp only [if_true,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow,inv_pow]
  · rw [if_neg h,mul_zero]
    have hd : ∃ j, a j ≠ b j := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨j,hj⟩ := hd
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj,mul_zero])

private theorem matrixMean_apply_reindex {K L A : Type*} [Fintype K] [Fintype L]
    (e : K ≃ L) (ρ : L → Matrix A A ℂ) (T : Matrix A A ℂ) (a b : A)
    (h : (Fintype.card K : ℂ)⁻¹ • (∑ k : K, ρ (e k)) = T) :
    (Fintype.card L : ℂ)⁻¹ * (∑ k : L, ρ k a b) = T a b := by
  rw [Equiv.sum_comp e ρ,Fintype.card_congr e] at h
  simpa only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul] using congrArg (fun M => M a b) h

private theorem unusedMemberAverage {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool)
    (a b : GadgetMemberEndpoint 2 → Report v) :
    let Key := GadgetMemberEndpoint 2 → Pad (Positions v)
    let z (k : Key) := indexedCipherColumn π k (decoratedRoutedMember c 0 1)
    (Fintype.card Key : ℂ)⁻¹ * (∑ k : Key, z k a * star (z k b)) =
      nativePacketUniformReference (GadgetMemberEndpoint 2 → Report v) a b := by
  intro Key z
  let e := Equiv.piCongrRight (fun _ : GadgetMemberEndpoint 2 => padComponents (Positions v))
  exact matrixMean_apply_reindex e (fun k : Key => amplitudeDensity (z k))
    (nativePacketUniformReference _) a b (nativeCCZUnusedGadgetMember_average π c)

private theorem jointProductPadMean {I J K A R : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [Fintype A] [DecidableEq A]
    (column : I → J → K → A → ℂ) (χ : R → ℂ)
    (hMember : ∀ i j a b, (Fintype.card K : ℂ)⁻¹ * (∑ k : K, column i j k a * star (column i j k b)) =
      nativePacketUniformReference A a b) :
    let z (k : I → J → K) (r : (I → J → A) × R) := (∏ i, ∏ j, column i j (k i j) (r.1 i j)) * χ r.2
    (Fintype.card (I → J → K) : ℂ)⁻¹ • (∑ k : I → J → K, amplitudeDensity (z k)) =
      liveReference (I → J → A) (amplitudeDensity χ) := by
  intro z
  ext a b
  let f (i : I) (j : J) (k : K) := column i j k (a.1 i j) * star (column i j k (b.1 i j))
  let value (k : I → J → K) := ∏ i : I, ∏ j : J, f i j (k i j)
  have hElem (k : I → J → K) : z k a * star (z k b) = value k * (χ a.2 * star (χ b.2)) := by
    unfold z
    rw [star_mul,star_prod]
    simp only [star_prod]
    have h : (∏ i, ∏ j, column i j (k i j) (a.1 i j)) *
        (∏ i, ∏ j, star (column i j (k i j) (b.1 i j))) = value k :=
      productMul₂ (fun i j => column i j (k i j) (a.1 i j)) (fun i j => star (column i j (k i j) (b.1 i j)))
    rw [← h]
    ring
  have hAverage : (Fintype.card (I → J → K) : ℂ)⁻¹ * (∑ k : I → J → K, value k) =
      nativePacketUniformReference (I → J → A) a.1 b.1 := by
    calc
      _ = ∏ i : I, ∏ j : J, (Fintype.card K : ℂ)⁻¹ * ∑ k : K, f i j k := productMean₂ f
      _ = ∏ i : I, ∏ j : J, nativePacketUniformReference A (a.1 i j) (b.1 i j) := by
        exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hMember i j (a.1 i j) (b.1 i j)
      _ = _ := by simp only [uniformReference_product]
  calc
    _ = ((Fintype.card (I → J → K) : ℂ)⁻¹ * (∑ k, value k)) * (χ a.2 * star (χ b.2)) := by
      simp only [Matrix.smul_apply,Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul,hElem,
        ← Finset.sum_mul,mul_assoc]
    _ = _ := by
      rw [hAverage]
      simp only [nativePacketUniformReference,liveReference,Matrix.smul_apply,Matrix.kroneckerMap_apply,amplitudeDensity,
        Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul,mul_assoc]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Inactive (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Outside := AmbientPacketReference (P.fullBankPlace node member)

attribute [local irreducible] nativePacketUniformReference liveReference amplitudeDensity

/-- The actual inactive prepared column uses only the unopened half
of the original node pad record. -/
theorem originalNodePreparedInactiveColumn_opened_eq
    (split : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p o : OriginalNodeOpenedKeys v) (u : OriginalNodeUnopenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (r : P.OriginalNodePassiveSpectators node member) :
    let E := originalNodeKeyTapeEquiv node member split
    P.originalNodePreparedInactiveColumn node member π (E.symm (p,u)).1 order r =
      P.originalNodePreparedInactiveColumn node member π (E.symm (o,u)).1 order r := by
  intro E
  let F (a : OriginalNodeOpenedKeys v) (i : Fin 14) (g : Fin 3) (e : GadgetMemberEndpoint 2) :=
    (E.symm (a,u)).1 (CCZNodeAuxPacket.gadget i g ((!(member node i g),e.1),e.2))
  have hF (a : OriginalNodeOpenedKeys v) : F a = u :=
    congrArg Prod.snd (E.apply_symm_apply (a,u))
  have he (i : Fin 14) (g : Fin 3) : F p i g = F o i g :=
    congrArg (fun k => k i g) ((hF p).trans (hF o).symm)
  unfold originalNodePreparedInactiveColumn originalNodeInactive
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro g _
  exact congrArg (fun key => indexedCipherColumn π key
    (decoratedRoutedMember (xor (!(member node i g)) (order i g)) 0 1) (r.1 i g)) (he i g)

/-- The original unopened pad keys average to the same normalized
inactive register for every secret permutation and order table.
The actual remaining coherent exterior is preserved. -/
theorem originalNodePreparedInactive_average
    (split : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool) (χ : P.Outside node member → ℂ) :
    let E := originalNodeKeyTapeEquiv node member split
    let z (k : OriginalNodeUnopenedKeys v) (r : P.OriginalNodePassiveSpectators node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,k)).1 order r * χ r.2
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ •
      ∑ k : OriginalNodeUnopenedKeys v, amplitudeDensity (z k) =
      liveReference (Inactive v) (amplitudeDensity χ) := by
  intro E z
  let K := GadgetMemberEndpoint 2 → Pad (Positions v)
  let B := GadgetMemberEndpoint 2 → Report v
  let m (i : Fin 14) (g : Fin 3) := !(member node i g)
  let column (i : Fin 14) (g : Fin 3) (k : K) := indexedCipherColumn π k (decoratedRoutedMember (xor (m i g) (order i g)) 0 1)
  have hz (k : OriginalNodeUnopenedKeys v) (r : P.OriginalNodePassiveSpectators node member) :
      z k r = (∏ i : Fin 14, ∏ g : Fin 3, column i g (k i g) (r.1 i g)) * χ r.2 := by
    have hKey : (fun i g a => (E.symm (opened,k)).1
        (CCZNodeAuxPacket.gadget i g ((m i g,a.1),a.2))) = k :=
      congrArg Prod.snd (E.apply_symm_apply (opened,k))
    unfold z originalNodePreparedInactiveColumn originalNodeInactive
    change (∏ i : Fin 14, ∏ g : Fin 3, column i g
      (fun a => (E.symm (opened,k)).1 (CCZNodeAuxPacket.gadget i g ((m i g,a.1),a.2))) (r.1 i g)) * χ r.2 = _
    have hk (i : Fin 14) (g : Fin 3) :
        (fun a => (E.symm (opened,k)).1 (CCZNodeAuxPacket.gadget i g ((m i g,a.1),a.2))) = k i g :=
      congrFun (congrFun hKey i) g
    simp only [hk]
  let packed (k : OriginalNodeUnopenedKeys v) (r : P.OriginalNodePassiveSpectators node member) :=
    (∏ i : Fin 14, ∏ g : Fin 3, column i g (k i g) (r.1 i g)) * χ r.2
  have hPacked : z = packed := funext fun k => funext fun r => hz k r
  have hEach (i : Fin 14) (j : Fin 3) (a b : B) : (Fintype.card K : ℂ)⁻¹ *
      (∑ k : K, column i j k a * star (column i j k b)) = nativePacketUniformReference B a b :=
    unusedMemberAverage π (xor (m i j) (order i j)) a b
  have h := jointProductPadMean (I := Fin 14) (J := Fin 3) (K := K) (A := B)
    (R := P.Outside node member) column χ hEach
  rw [hPacked]
  exact h

private theorem meanLiveReference_refMass {K L R O : Type*} [Fintype K] [Fintype L] [Fintype R]
    [Fintype O] [DecidableEq L] (ρ : K → Matrix R R ℂ) (σ : Matrix R R ℂ)
    (G : Matrix O (L × R) ℂ)
    (h : (Fintype.card K : ℂ)⁻¹ • (∑ k, ρ k) = σ) :
    (Fintype.card K : ℝ)⁻¹ * (∑ k : K, refMass (liveReference L (ρ k)) G) = refMass (liveReference L σ) G := by
  rw [← refMass_sum,← refMass_realScale,← h]
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  apply congrArg (fun M => refMass M G)
  ext a b
  simp only [liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,← Finset.mul_sum]
  ring

/-- The actual original unopened key expectation of the carried
ciphertext reference charge is independent of both its private
permutation and the unused alternate's logical label. -/
theorem originalNodePreparedInactive_referenceMass_average {L O : Type*}
    [Fintype L] [DecidableEq L] [Fintype O]
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool) (χ : P.Outside node member → ℂ)
    (G : Matrix O (L × P.OriginalNodePassiveSpectators node member) ℂ) :
    let E := originalNodeKeyTapeEquiv node member tr
    let z (k : OriginalNodeUnopenedKeys v) (r : P.OriginalNodePassiveSpectators node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,k)).1 order r * χ r.2
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ *
      (∑ k : OriginalNodeUnopenedKeys v, refMass (liveReference L (amplitudeDensity (z k))) G) =
      refMass (liveReference L (liveReference (Inactive v) (amplitudeDensity χ))) G := by
  intro E z
  exact meanLiveReference_refMass (fun k => amplitudeDensity (z k)) _ G
    (P.originalNodePreparedInactive_average node member tr π opened order χ)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
