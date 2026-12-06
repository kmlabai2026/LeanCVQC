import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierStart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyAverage
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationPadRegroup
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedSlotEmbeddings

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord HNTest HNTest.NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix ComplexOrder

noncomputable section

private abbrev Vertices (plans : List MBQCCopyPlan) (k : ℕ) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans k i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

private def rosterKeyDescriptions (plans : List MBQCCopyPlan) (k : ℕ) :
    MBQCOriginalRosterKeys plans k ≃ ((Vertices plans k → ZMod 8) × (Vertices plans k → ZMod 2)) :=
  let curry := Equiv.piCurry (fun (j : Fin plans.length) (_ : MBQCOriginalRosterVertex plans k j) => Key)
  let placed := Equiv.piCongrRight (fun (_ : Vertices plans k) => equatorPadKeyEquiv)
  let separate := Equiv.arrowProdEquivProdArrow (Vertices plans k) (fun _ => ZMod 2) (fun _ => ZMod 8)
  curry.symm.trans (placed.trans (separate.trans (Equiv.prodComm _ _)))

private theorem embedding_uniformMean {I A T Y : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype T] [Nonempty T]
    [AddCommMonoid Y] [Module ℂ Y] (e : I ↪ A) (read : (I → T) → Y) :
    (Fintype.card (A → T) : ℂ)⁻¹ • ∑ book : A → T, read (book ∘ e) =
      (Fintype.card (I → T) : ℂ)⁻¹ • ∑ group : I → T, read group := by
  let U := {a : A // a ∉ Set.range e} → T
  let selected := Equiv.ofInjective e e.injective
  let E := (Equiv.piEquivPiSubtypeProd (fun a => a ∈ Set.range e) (fun _ => T)).trans
    ((Equiv.piCongrLeft (fun _ => T) selected.symm).prodCongr (Equiv.refl U))
  have hE (book : A → T) : (E book).1 = book ∘ e := by
    funext i
    simp only [E,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.piEquivPiSubtypeProd_apply,Prod.map_fst]
    simp [Equiv.piCongrLeft_apply_eq_cast,selected,Function.comp_apply]
  have h := nativeMBQCUniform_reindex_split E (fun book => read (book ∘ e)) (fun group (_ : U) => read group) (by
    intro group outside
    rw [← hE,Equiv.apply_symm_apply])
  refine h.trans (congrArg (((Fintype.card (I → T) : ℂ)⁻¹) • ·) ?_)
  refine Finset.sum_congr rfl fun group _ => ?_
  have hCard : (Fintype.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hCard,one_smul]

/-- The actual uniform long keys give independent uniform source
Fourier descriptions on the designated original vertices. -/
theorem mbqcOriginalRosterSourceDescriptions_average {plans : List MBQCCopyPlan} {k e z : ℕ}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k) (read : Labels e z → Y) :
    (Fintype.card (MBQCOriginalRosterKeys plans k) : ℂ)⁻¹ • ∑ key, read (mbqcOriginalRosterSourceDescriptions equator comp key) =
      (Fintype.card (Labels e z) : ℂ)⁻¹ • ∑ w : Labels e z, read w := by
  let V := Vertices plans k
  let E := rosterKeyDescriptions plans k
  have hBook (key : MBQCOriginalRosterKeys plans k) :
      mbqcOriginalRosterSourceDescriptions equator comp key = ((E key).1 ∘ equator,(E key).2 ∘ comp) := rfl
  have h := nativeMBQCUniform_reindex_split E (fun key => read (mbqcOriginalRosterSourceDescriptions equator comp key))
    (fun a b => read (a ∘ equator,b ∘ comp)) (by
      intro a b
      rw [hBook,Equiv.apply_symm_apply])
  refine h.trans ?_
  have hComp (a : V → ZMod 8) := embedding_uniformMean comp (fun b => read (a ∘ equator,b))
  have hEquator := embedding_uniformMean equator (fun a => (Fintype.card (Fin z → ZMod 2) : ℂ)⁻¹ •
    ∑ b : Fin z → ZMod 2, read (a,b))
  calc
    _ = (Fintype.card (V → ZMod 8) : ℂ)⁻¹ • ∑ a : V → ZMod 8,
        (Fintype.card (Fin z → ZMod 2) : ℂ)⁻¹ • ∑ b : Fin z → ZMod 2, read (a ∘ equator,b) :=
      congrArg (((Fintype.card (V → ZMod 8) : ℂ)⁻¹) • ·) (Finset.sum_congr rfl fun a _ => hComp a)
    _ = (Fintype.card (Fin e → ZMod 8) : ℂ)⁻¹ • ∑ a : Fin e → ZMod 8,
        (Fintype.card (Fin z → ZMod 2) : ℂ)⁻¹ • ∑ b : Fin z → ZMod 2, read (a,b) := hEquator
    _ = _ := by
      simp only [Labels,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,
        Finset.smul_sum,smul_smul,mul_comm]

/-- Every source description admitted by the physical operator chart
has a representative in the original long key space. -/
theorem mbqcOriginalRosterSourceDescriptions_surjective {plans : List MBQCCopyPlan} {k e z : ℕ}
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k) :
    Function.Surjective (mbqcOriginalRosterSourceDescriptions equator comp) := by
  intro w
  let E := rosterKeyDescriptions plans k
  let phase := Function.extend equator w.1 (fun _ => 0)
  let bit := Function.extend comp w.2 (fun _ => 0)
  let book := E.symm (phase,bit)
  refine ⟨book,?_⟩
  change ((E book).1 ∘ equator,(E book).2 ∘ comp) = w
  rw [E.apply_symm_apply]
  apply Prod.ext
  · funext i
    change phase (equator i) = w.1 i
    exact equator.injective.extend_apply w.1 (fun _ => 0) i
  · funext i
    change bit (comp i) = w.2 i
    exact comp.injective.extend_apply w.2 (fun _ => 0) i

/-- A family of physical operators invariant under changes outside the
marked first axes and replies can be used directly as a family on the
rigid source Fourier description group. -/
theorem mbqcOriginalRosterSourceDescriptions_factor {plans : List MBQCCopyPlan} {k e z : ℕ}
    {Y : Type*} [Nonempty Y] (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k)
    (family : MBQCOriginalRosterKeys plans k → Y)
    (same : ∀ a b : MBQCOriginalRosterKeys plans k,
      (∀ i, let v := equator i; nativeSourceComputationKeyAxisReply false (a v.1 v.2) =
        nativeSourceComputationKeyAxisReply false (b v.1 v.2)) →
      (∀ i, let v := comp i; nativeSourceComputationKeyAxisReply true (a v.1 v.2) =
        nativeSourceComputationKeyAxisReply true (b v.1 v.2)) → family a = family b) :
    ∃ K : Labels e z → Y, ∀ key, K (mbqcOriginalRosterSourceDescriptions equator comp key) = family key := by
  let describe := mbqcOriginalRosterSourceDescriptions equator comp
  have hThrough : family.FactorsThrough describe := by
    intro a b h
    apply same a b
    · intro i v
      have hPhase := congrFun (congrArg Prod.fst h) i
      change equatorPadExponent (a v.1 v.2).1 (a v.1 v.2).2 =
        equatorPadExponent (b v.1 v.2).1 (b v.1 v.2).2 at hPhase
      simp only [nativeSourceComputationKeyAxisReply,Bool.false_eq_true,if_false,hPhase]
    · intro i v
      have hBit := congrFun (congrArg Prod.snd h) i
      change (a v.1 v.2).1 = (b v.1 v.2).1 at hBit
      simp only [nativeSourceComputationKeyAxisReply,if_true,hBit]
  exact ⟨Function.extend describe family (fun _ => Classical.arbitrary Y),hThrough.extend_apply _⟩

/-- Read a marked source profile at original chronological graph ranks
using their matching physical per-copy embeddings. Any operator that
depends only on the marked first axes and replies has this exact
Fourier description, including a prescribed marked-reply guard. -/
theorem mbqcOriginalRosterSourceDescriptions_rankFactor {Y : Type*} [Nonempty Y]
    (plans : List MBQCCopyPlan) (marked : Finset (Fin (mbqcPlanVertices plans)))
    (mode : Fin (mbqcPlanVertices plans) → Bool) (family : (Fin (mbqcPlanVertices plans) → Key) → Y)
    (same : ∀ a b : Fin (mbqcPlanVertices plans) → Key,
      (∀ j ∈ marked, nativeSourceComputationKeyAxisReply (mode j) (a j) =
        nativeSourceComputationKeyAxisReply (mode j) (b j)) → family a = family b) :
    let equator := marked.filter fun j => mode j = false
    let comp := marked.filter fun j => mode j = true
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    ∃ K : Labels equator.card comp.card → Y, ∀ key : MBQCOriginalRosterKeys plans 0,
      K (describe key) = family (mbqcOriginalRosterInputKeysEquiv plans key) := by
  intro equator comp describe
  let E := mbqcOriginalRosterInputKeysEquiv plans
  let e (s : Finset (Fin (mbqcPlanVertices plans))) := mbqcOriginalGraphMarkedEmbedding plans s
  have hKey (book : MBQCOriginalRosterKeys plans 0) (s : Finset (Fin (mbqcPlanVertices plans))) (i : Fin s.card) :
      let v := e s i
      book v.1 v.2 = E book (s.orderEmbOfFin rfl i) := by
    intro v
    have hv : mbqcOriginalRosterVertexOrder plans v = s.orderEmbOfFin rfl i :=
      (mbqcOriginalRosterVertexOrder plans).apply_symm_apply _
    calc
      book v.1 v.2 = (E.symm (E book)) v.1 v.2 := by rw [Equiv.symm_apply_apply]
      _ = E book (mbqcOriginalRosterVertexOrder plans v) := rfl
      _ = _ := congrArg (E book) hv
  apply mbqcOriginalRosterSourceDescriptions_factor (e equator) (e comp)
  intro a b ha hb
  apply same
  intro j hj
  cases hm : mode j with
  | false =>
    have hE : j ∈ equator := Finset.mem_filter.mpr ⟨hj,hm⟩
    have hRange : j ∈ Set.range (equator.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hE
    obtain ⟨i,hi⟩ := hRange
    have h := ha i
    dsimp only at h
    rw [hKey a equator i,hKey b equator i,hi] at h
    exact h
  | true =>
    have hC : j ∈ comp := Finset.mem_filter.mpr ⟨hj,hm⟩
    have hRange : j ∈ Set.range (comp.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hC
    obtain ⟨i,hi⟩ := hRange
    have h := hb i
    dsimp only at h
    rw [hKey a comp i,hKey b comp i,hi] at h
    exact h

/-- The reference mass of a guarded physical source family on its
Fourier description group is bounded by its unguarded mass averaged
over the complete original key book. -/
theorem mbqcOriginalRosterSourceDescriptions_guardedReference {plans : List MBQCCopyPlan} {k e z : ℕ}
    {A B : Type*} [Fintype A] [Fintype B]
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef)
    (cipher : MBQCOriginalRosterKeys plans k → Matrix B A ℂ) (guard : MBQCOriginalRosterKeys plans k → Prop)
    [DecidablePred guard] (F : Labels e z → Matrix B A ℂ)
    (hF : ∀ key, F (mbqcOriginalRosterSourceDescriptions equator comp key) = if guard key then cipher key else 0) :
    (Fintype.card (Labels e z) : ℝ)⁻¹ * ∑ w : Labels e z, refMass Ω (F w) ≤
      (Fintype.card (MBQCOriginalRosterKeys plans k) : ℝ)⁻¹ * ∑ key, refMass Ω (cipher key) := by
  have hAvg := mbqcOriginalRosterSourceDescriptions_average equator comp (fun w => (refMass Ω (F w) : ℂ))
  have hAvg' : (Fintype.card (MBQCOriginalRosterKeys plans k) : ℝ)⁻¹ *
      ∑ key, refMass Ω (F (mbqcOriginalRosterSourceDescriptions equator comp key)) =
      (Fintype.card (Labels e z) : ℝ)⁻¹ * ∑ w : Labels e z, refMass Ω (F w) := by
    apply Complex.ofReal_injective
    simpa only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum] using hAvg
  rw [← hAvg']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun key _ => ?_
  rw [hF]
  by_cases hk : guard key
  · rw [if_pos hk]
  · rw [if_neg hk]
    simp only [refMass,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    exact (RCLike.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same (cipher key)).trace_nonneg).1

/-- Bound the guarded Fourier reference by the original independent
first-axis reference average. Both charts use the same original mode
at each retained graph input rank. -/
theorem mbqcOriginalRosterSourceDescriptions_axisReference {plans : List MBQCCopyPlan} {e z : ℕ}
    {A B : Type*} [Fintype A] [Fintype B]
    (equator : Fin e ↪ Vertices plans 0) (comp : Fin z ↪ Vertices plans 0)
    (mode : Fin (mbqcPlanVertices plans) → Bool) (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef)
    (cipher : (Fin (mbqcPlanVertices plans) → Axis) → Matrix B A ℂ)
    (guard : MBQCOriginalRosterKeys plans 0 → Prop) [DecidablePred guard] (F : Labels e z → Matrix B A ℂ) :
    let m := mbqcPlanVertices plans
    let E := mbqcOriginalRosterInputKeysEquiv plans
    let operator (book : MBQCOriginalRosterKeys plans 0) := cipher (fun j =>
      (nativeSourceComputationKeyAxisReply (mode j) (E book j)).1)
    (∀ book, F (mbqcOriginalRosterSourceDescriptions equator comp book) = if guard book then operator book else 0) →
    (Fintype.card (Labels e z) : ℝ)⁻¹ * ∑ w : Labels e z, refMass Ω (F w) ≤
      (Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ * ∑ axis : Fin m → Qubits 2, refMass Ω (cipher (fun j =>
        (if mode j then RSPComputationMode.computational else .equatorial).axis (bitsEquivFin 2 (axis j)))) := by
  intro m E operator hF
  refine (mbqcOriginalRosterSourceDescriptions_guardedReference equator comp Ω hΩ operator guard F hF).trans_eq ?_
  let mass (key : Fin m → Key) := refMass Ω (cipher (fun j => (nativeSourceComputationKeyAxisReply (mode j) (key j)).1))
  have hSum : (∑ key : MBQCOriginalRosterKeys plans 0, refMass Ω (operator key)) = ∑ key : Fin m → Key, mass key :=
    E.sum_comp mass
  rw [hSum,Fintype.card_congr E]
  have h := nativeSourceComputationKeyTableRegroup_axisAverage mode (fun a => (refMass Ω (cipher a) : ℂ))
  apply Complex.ofReal_injective
  simpa only [mass,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum] using h

end

end QSampVerif
