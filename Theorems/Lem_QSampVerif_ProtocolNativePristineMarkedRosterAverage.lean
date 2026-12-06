import Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedAmplitude
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphSeedInverse

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineRankAmplitude protocolNativePristineTailMarkedAmplitude
  protocolPreparationGeometry protocolPreparationCoinSlots protocolPreparationPublicSetup protocolCoinPrecision protocolScale

/-- In each original marked term, fix the independent authenticated
roster first. The remaining literal graph coins are the original
uniform table of four-bit pads and the original uniform edge masks. -/
theorem protocolNativePristineRankAmplitude_markedRosterFirst
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (o : Qubits width) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision μ
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let Pad := Fin vertices → Qubits 4
    let Mask := Qubits vertices
    let tape (u : Roster) (pad : Pad) (mask : Mask) :=
      List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits u.1 u.2)
    let weight (i : Qubits width) : ℝ := if i = o then 1 else 0
    protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width o =
      ∑ j ∈ Finset.range (8*μ), ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (((∏ i : ↥T, sourceDefectCoefficient (f i)) : ℝ) : ℂ) *
          ((Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster,
            (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
              (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
                protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width
                  (tape u pad mask) weight T f) := by
  intro μ pu K vertices bits slots Roster Pad Mask tape weight
  let Coins := Qubits (4*vertices) × Qubits vertices × PreparationExactCoins slots × PreparationPermutations slots
  let α : ℝ := ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
    (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹
  let literal (u : Coins) := List.ofFn u.1++List.ofFn u.2.1++List.ofFn (encodePreparationCoins slots bits u.2.2.1 u.2.2.2)
  let E₀ : Coins ≃ Roster × Qubits (4*vertices) × Mask :=
    ⟨fun u => (u.2.2,u.1,u.2.1),fun u => (u.2.1,u.2.2,u.1),fun _ => rfl,fun _ => rfl⟩
  let E : Coins ≃ Roster × Pad × Mask :=
    E₀.trans ((Equiv.refl Roster).prodCongr ((originalRSPGraphSeedWordEquiv vertices).symm.prodCongr (Equiv.refl Mask)))
  have hTape (u : Roster × Pad × Mask) : literal (E.symm u) = tape u.1 u.2.1 u.2.2 := rfl
  have hSize (n : ℕ) : Fintype.card (Qubits n) = 2^n := by
    simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have hPad : Fintype.card Pad = 2^(4*vertices) :=
    (Fintype.card_congr (originalRSPGraphSeedWordEquiv vertices)).trans (hSize _)
  have hScale : (α : ℂ) = (Fintype.card Roster : ℂ)⁻¹ * ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Mask : ℂ)⁻¹) := by
    simp only [α,Roster,Mask,Fintype.card_prod,hPad,hSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_natCast,mul_inv_rev]
    ring
  rw [protocolNativePristineRankAmplitude_marked]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun f _ => ?_
  let pay (later : Str) := protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference
    width later weight T f
  have hSum : (∑ u : Coins, pay (literal u)) = ∑ u : Roster × Pad × Mask, pay (tape u.1 u.2.1 u.2.2) := by
    simpa only [Function.comp_def,hTape] using (E.symm.sum_comp (fun u : Coins => pay (literal u))).symm
  change _ * ((α : ℂ) * ∑ u : Coins, pay (literal u)) = _ *
    ((Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster, (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
      (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, pay (tape u pad mask))
  rw [hSum,hScale]
  simp only [Fintype.sum_prod_type,smul_eq_mul,← Finset.mul_sum,mul_assoc]
  apply congrArg (fun value : ℂ => ((∏ i : ↥T, sourceDefectCoefficient (f i) : ℝ) : ℂ) *
    ((Fintype.card Roster : ℂ)⁻¹ * ((Fintype.card Pad : ℂ)⁻¹ * ((Fintype.card Mask : ℂ)⁻¹ * value))))
  exact Finset.sum_congr (by ext u; simp) (fun u _ =>
    Finset.sum_congr (by ext pad; simp) (fun pad _ => Finset.sum_congr (by ext mask; simp) (fun _ _ => rfl)))

end QSampVerif.HNTest.NativeMeasurement
