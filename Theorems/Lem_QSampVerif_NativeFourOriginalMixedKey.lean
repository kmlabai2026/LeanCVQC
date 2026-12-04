import Theorems.Lem_QSampVerif_DistillationHonestNodeTransport
import Theorems.Lem_QSampVerif_GadgetMeasuredPad

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7500

namespace QSampVerif.Distillation

open scoped Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n

private theorem originalFourPad_update_publicFrame {n : ℕ} (pattern : Fin n → Bool) (k : Fin 4 → Key n) (j : Fin 4) :
    let c := fun j => measurementPadEquiv pattern (k j)
    let b := distillationPadUpdate n ((fun j => (c j).1),(fun j => (c j).2))
    let a := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
    measurementPadEquiv pattern (a.1 j,a.2 j) = (b.1 j,b.2 j) := by
  intro c b a
  have hB : b = (propagateXLabels (fun j => (c j).1),propagateZLabels (fun j => (c j).2)) := rfl
  rw [hB]
  apply Prod.ext <;> funext i <;> cases hp : pattern i <;> fin_cases j <;>
    simp [a,c,measurementPadEquiv,hp,mixedDistillationPadUpdate_shift,
      mixedDistillationPadUpdate_phase,propagateXLabels,propagateZLabels]

private theorem originalFourCommonMeasured_at {n : ℕ} (b : Copies n × Copies n) (j : Fin 3) :
    let f (i : Fin n) := if j = 1 then b.2 j.succ i else b.1 j.succ i
    let g (i : Fin n) := if j = 1 then b.1 j.succ i else b.2 j.succ i
    (trapBlock (commonMeasuredKey b).1 j,trapBlock (commonMeasuredKey b).2 j) = (f,g) := by
  intro f g
  apply Prod.ext <;> funext i <;> fin_cases j <;> simp [commonMeasuredKey,f,g,Fin.isValue]

private theorem originalFourPhysicalMeasured_at {n : ℕ} (pattern : Fin n → Bool)
    (k : Fin 4 → Key n) (j : Fin 3) :
    let a := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
    let q := (distillationMixedKeySplit pattern k).2
    let basis (i : Fin n) := if j = 1 then !(pattern i) else pattern i
    measurementPadEquiv basis (a.1 j.succ,a.2 j.succ) = (trapBlock q.1 j,trapBlock q.2 j) := by
  intro a q basis
  apply Prod.ext <;> funext i
  · change (if basis i then a.2 j.succ i else a.1 j.succ i) =
      (if measuredPattern pattern (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i)))
    simp only [basis,measuredPattern,trapJoin,Equiv.symm_apply_apply]
  · change (if basis i then a.1 j.succ i else a.2 j.succ i) =
      (if measuredPattern pattern (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i)))
    simp only [basis,measuredPattern,trapJoin,Equiv.symm_apply_apply]

private theorem originalFourConsumedWord {n : ℕ} (pattern : Fin n → Bool) (k : Fin 4 → Key n) (j : Fin 3) :
    let c := fun j => measurementPadEquiv pattern (k j)
    let b := distillationPadUpdate n ((fun j => (c j).1),(fun j => (c j).2))
    let q := (distillationMixedKeySplit pattern k).2
    (trapBlock (commonMeasuredKey b).1 j,trapBlock (commonMeasuredKey b).2 j) =
      (trapBlock q.1 j,trapBlock q.2 j) := by
  intro c b q
  rw [originalFourCommonMeasured_at b j,← originalFourPhysicalMeasured_at pattern k j]
  have hFrame := originalFourPad_update_publicFrame pattern k j.succ
  apply Prod.ext <;> funext i
  all_goals
    have hU := congrFun (congrArg Prod.fst hFrame) i
    have hV := congrFun (congrArg Prod.snd hFrame) i
    dsimp only at hU hV
    fin_cases j <;> cases hp : pattern i <;>
      simp [measurementPadEquiv,hp,b,c,Fin.isValue] at hU hV ⊢ <;>
      first | exact hU.symm | exact hV.symm

theorem nativeFourOriginalMixedKey_split {n : ℕ} (pattern : Fin n → Bool) (k : Fin 4 → Key n) :
    let p := distillationMixedKeySplit pattern k
    let c := fun j => measurementPadEquiv pattern (k j)
    commonNodeKeySplit n ((fun j => (c j).1),(fun j => (c j).2)) =
      (measurementPadEquiv pattern p.1,p.2) := by
  intro p c
  let b := distillationPadUpdate n ((fun j => (c j).1),(fun j => (c j).2))
  let a := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
  have hFirst : p.1 = (a.1 0,a.2 0) := rfl
  have hNode : commonNodeKeySplit n ((fun j => (c j).1),(fun j => (c j).2)) =
      ((b.1 0,b.2 0),commonMeasuredKey b) := rfl
  rw [hNode]
  apply Prod.ext
  · rw [hFirst]
    exact (originalFourPad_update_publicFrame pattern k 0).symm
  · apply Prod.ext <;> funext w
    all_goals
      let t := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm w
      have ht : finProdFinEquiv (t.1,t.2) = w :=
        (congrArg (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)) (Prod.eta t)).trans
          ((finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).apply_symm_apply w)
      have h := originalFourConsumedWord pattern k t.1
      first
      | exact (congrArg (fun w => (commonMeasuredKey b).1 w) ht).symm.trans
          ((congrFun (congrArg Prod.fst h) t.2).trans (congrArg (fun w => p.2.1 w) ht))
      | exact (congrArg (fun w => (commonMeasuredKey b).2 w) ht).symm.trans
          ((congrFun (congrArg Prod.snd h) t.2).trans (congrArg (fun w => p.2.2 w) ht))

end QSampVerif.Distillation
