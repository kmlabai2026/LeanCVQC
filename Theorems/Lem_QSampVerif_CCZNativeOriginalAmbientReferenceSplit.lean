import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierWireChart
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7700

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

private theorem packetBit_inj_local : Function.Injective packetBit := by
  intro a b h
  cases a <;> cases b <;> simp [packetBit] at *

theorem originalPlacedBankWord_eq_iff {v roles ambient : ℕ}
    (p : Placed v roles ambient) (x y : Qubits ambient) :
    (ambientPacketBasis p x).1 = (ambientPacketBasis p y).1 ↔ ∀ j ∈ Set.range p, x j = y j := by
  constructor
  · intro h j hj
    obtain ⟨⟨r,t⟩,rfl⟩ := hj
    let i : Positions v := finProdFinEquiv.symm t
    have e := congrFun (congrFun h r) i
    simp only [ambientPacketBasis_used,finProdFinEquiv.apply_symm_apply,i] at e
    exact packetBit_inj_local e
  · intro h
    funext r a
    rw [ambientPacketBasis_used,ambientPacketBasis_used,h _ ⟨_,rfl⟩]

private theorem placedBankCard_union {v n k l ambient : ℕ}
    (p : Placed v k ambient) (q : Placed v l ambient) (all : Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q)) (hAll : Set.range all = Set.range p ∪ Set.range q) :
    Fintype.card (RegisterBasis v n) = Fintype.card (RegisterBasis v k) * Fintype.card (RegisterBasis v l) := by
  have hSize := Fintype.card_congr ((Equiv.setCongr hAll).trans (Equiv.Set.union hApart))
  simp only [Fintype.card_sum,Fintype.card_range,Fintype.card_prod,Fintype.card_fin,← Nat.add_mul] at hSize
  have hRoles : n = k+l := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3*7^v) hSize
  simp only [RegisterBasis,hRoles,Fintype.card_fun,Fintype.card_fin,pow_add]

/-- Read the future live packet word and final outside word from the
complement of one original node. Zero fill affects only the node's
own wire coordinates. -/
noncomputable def originalCCZOutsideReferenceChart {v n k l ambient : ℕ}
    (p : Placed v k ambient) (q : Placed v l ambient) (all : Placed v n ambient)
    (x : AmbientPacketReference p) : RegisterBasis v l × AmbientPacketReference all :=
  let y := (ambientPacketBasis p).symm (0,x)
  ((ambientPacketBasis q y).1,(ambientPacketBasis all y).2)

theorem originalPlacedBankOutside_fill {v roles ambient : ℕ} (p : Placed v roles ambient) (x : Qubits ambient)
    (j : Fin ambient) (hj : j ∉ Set.range p) :
    (ambientPacketBasis p).symm (0,(ambientPacketBasis p x).2) j = x j := by
  let B := ambientPacketBasis p
  let y := B.symm (0,(B x).2)
  have h := congrArg Prod.snd (B.apply_symm_apply (0,(B x).2))
  exact congrFun h ⟨j,hj⟩

theorem originalCCZOutsideReferenceChart_at {v n k l ambient : ℕ}
    (p : Placed v k ambient) (q : Placed v l ambient) (all : Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q))
    (hAll : Set.range all = Set.range p ∪ Set.range q) (x : Qubits ambient) :
    originalCCZOutsideReferenceChart p q all (ambientPacketBasis p x).2 =
      ((ambientPacketBasis q x).1,(ambientPacketBasis all x).2) := by
  apply Prod.ext
  · apply (originalPlacedBankWord_eq_iff q _ x).mpr
    intro j hj
    exact originalPlacedBankOutside_fill p x j (fun h => (Set.disjoint_left.mp hApart) h hj)
  · funext j
    have hMem (h : j.1 ∈ Set.range p) : j.1 ∈ Set.range all :=
      (Set.ext_iff.mp hAll j.1).mpr (Or.inl h)
    exact originalPlacedBankOutside_fill p x j.1 (fun h => j.2 (hMem h))

/-- Tensoring the normalized packet references of two disjoint live
banks gives exactly the normalized reference on their original
physical union, preserving an arbitrary joint outside matrix. -/
theorem originalCCZPlacedLiveReference_split {v n k l ambient : ℕ}
    (p : Placed v k ambient) (q : Placed v l ambient) (all : Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q))
    (hAll : Set.range all = Set.range p ∪ Set.range q)
    (Ω : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ) :
    let B := ambientPacketBasis p
    let A := ambientPacketBasis all
    let D := originalCCZOutsideReferenceChart p q all
    (liveReference (RegisterBasis v k) ((liveReference (RegisterBasis v l) Ω).submatrix D D)).submatrix B B =
      (liveReference (RegisterBasis v n) Ω).submatrix A A := by
  intro B A D
  have hWords (x : Qubits ambient) : D (B x).2 = ((ambientPacketBasis q x).1,(A x).2) :=
    originalCCZOutsideReferenceChart_at p q all hApart hAll x
  have hAgree (x y : Qubits ambient) : (A x).1 = (A y).1 ↔
      (B x).1 = (B y).1 ∧ (ambientPacketBasis q x).1 = (ambientPacketBasis q y).1 := by
    rw [originalPlacedBankWord_eq_iff,originalPlacedBankWord_eq_iff,originalPlacedBankWord_eq_iff,hAll]
    constructor
    · intro h
      exact ⟨fun j hj => h j (Or.inl hj),fun j hj => h j (Or.inr hj)⟩
    · rintro ⟨hp,hq⟩ j (hj|hj)
      · exact hp j hj
      · exact hq j hj
  ext x y
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hWords,hAgree,placedBankCard_union p q all hApart hAll,
    Nat.cast_mul,mul_inv_rev]
  by_cases hp : (B x).1 = (B y).1 <;> by_cases hq : (ambientPacketBasis q x).1 = (ambientPacketBasis q y).1 <;>
    simp only [hp,hq,if_true,if_false,true_and,false_and,mul_zero,zero_mul,mul_one]
  ring

end QSampVerif.TriorthogonalCCZ
