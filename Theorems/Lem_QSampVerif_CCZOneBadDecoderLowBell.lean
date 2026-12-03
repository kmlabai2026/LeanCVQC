import Theorems.Lem_QSampVerif_CCZOneBadDecoderPhysicalBell
import Theorems.Lem_QSampVerif_CCZOneBadLowClassification

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1050000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode Distillation PauliBinary CCZInjection
open scoped Matrix Classical

private abbrev T := 14*10
private abbrev Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) ×
  (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)
private abbrev DecoderKeyPair (v : ℕ) := (Report v × Report v) × (Report v × Report v)

private theorem sign_real_norm (x : ZMod 2) : ‖sign x‖ = 1 := by
  have h : x = 0 ∨ x = 1 := by decide +revert
  rcases h with rfl | rfl <;> simp

/-- For every original pair of consumed keys the physical reconstructed
Bell row and the effective Bell row have identical output density. -/
theorem reconstructedDecoderBell_density {Ref : Type*} (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (x y : Ref) :
    let d := decoderMeasuredControlPads i syn
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
    let A := readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
      (bellPairBankDataFault v 11 d (encodeBellPairs v 11 π p r ψ)) raw
    A x * star (A y) = attackedBellPairs v 11 π p r e f ψ raw x *
      star (attackedBellPairs v 11 π p r e f ψ raw y) := by
  dsimp only
  rw [reconstructedDecoderBell_eq_effective,reconstructedDecoderBell_eq_effective]
  let d := decoderMeasuredControlPads i syn
  let c := ∏ j, sign ((decoder j).1.z ⬝ᵥ (d j).x + (decoder j).2.z ⬝ᵥ (d j).x)
  let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
  let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
  let H := attackedBellPairs v 11 π p r e f ψ raw
  have hc : ‖c‖ = 1 := by simp only [c,norm_prod,sign_real_norm,Finset.prod_const_one]
  have hcc : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    norm_num
  change (c * H x) * star (c * H y) = H x * star (H y)
  rw [star_mul]
  calc
    _ = (c * star c) * (H x * star (H y)) := by ring
    _ = _ := by rw [hcc,one_mul]

/-- Low-weight one-bad reduction on the actual reconstructed original
decoder Bell read. The original raw transcript stays fixed while the
correctness comparison averages exactly the consumed native pad banks. -/
theorem reconstructedDecoderBell_low_weight_normalForm {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : ∀ k : Fin T, Q v k) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (raw : Fin 11 → BellRecord v)
    (b : Fin 11 → BellLabel) (x y : Ref)
    (h : firstOneBadHighRead v split i q syn decoder = none) :
    let d := decoderMeasuredControlPads i syn
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
    (∑ k : Fin 11 → DecoderKeyPair v,
      let p j := padComponents (Positions v) (k j).1
      let r j := padComponents (Positions v) (k j).2
      let A := readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
        (bellPairBankDataFault v 11 d (encodeBellPairs v 11 π p r ψ)) raw
      if decodeBellPairs v 11 π p r raw = some b then A x * star (A y) else 0) =
    if bellPairHistoryPasses v 11 π e f then
      ∑ k : Fin 11 → DecoderKeyPair v,
        let p j := padComponents (Positions v) (k j).1
        let r j := padComponents (Positions v) (k j).2
        let H := measureRawPairs v 11 (encodeBellPairs v 11 π p r ψ) raw
        if decodeBellPairs v 11 π p r raw = some b then H x * star (H y) else 0
    else 0 := by
  dsimp only
  simp only [reconstructedDecoderBell_density v i π syn decoder]
  exact decoderEffectiveBell_normalForm v i π syn decoder ψ raw b x y
    (firstOneBadHighRead_none_effectiveDecoderLowWeight v split i q syn decoder h)

end QSampVerif.TriorthogonalCCZ
