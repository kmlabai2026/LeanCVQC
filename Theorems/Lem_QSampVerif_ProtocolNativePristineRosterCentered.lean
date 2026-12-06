import Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedRosterAverage
import Theorems.Lem_QSampVerif_NativePhysicalCanonicalMarkedAnswers

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineRankAmplitude protocolNativePristineTailMarkedAmplitude
  protocolPreparationGeometry protocolPreparationCoinSlots protocolPreparationPublicSetup protocolCoinPrecision protocolScale

/-- Reduce the actual ranked output estimate to the physical sectors
of each fixed original authenticated roster. All private graph pads,
choices, permutations, and marked replies retain their original weights. -/
theorem protocolNativePristineRankAmplitude_centered_of_rosters
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier)
    (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (target : Qubits width → ℝ) (J M distance : ℕ) (h : ℝ) :
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let d := 8*μ
    let t := 256*d
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision μ
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let Pad := Fin vertices → Qubits 4
    let Mask := Qubits vertices
    let tape (u : Roster) (pad : Pad) (mask : Mask) :=
      List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits u.1 u.2)
    let scale : ℝ := (2 : ℝ)^t/(4 : ℝ)^t
    ∀ (sector : Roster → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → Qubits width → ℂ)
      (weight : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → ℝ),
    let value (u : Roster) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (o : Qubits width) :=
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
        protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family lam C P reference width
          (tape u pad mask) (fun i => if i = o then 1 else 0) T f
    let averaged (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin t → Fin 4)
        (answers : ↥T → Qubits 9) (sign : Bool) :=
      (Fintype.card Roster : ℂ)⁻¹ • ∑ u : Roster, sector u T f majority q answers sign
    (∀ u (T : Finset (Fin K)), T.card < d → ∀ f o, (value u T f o).re =
      (scale • ∑ majority : Bool, ∑ q : Fin t → Fin 4, ∑ answers : ↥T → Qubits 9, ∑ sign : Bool,
        (if sign then (-1 : ℂ) else 1) • sector u T f majority q answers sign o).re) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers,
      (∑ sign : Bool, weight T f majority q answers sign) ≤ (100 : ℝ)^T.card) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers sign,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (averaged T f majority q answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight T f majority q answers sign) →
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Z o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro μ pu K d t vertices bits slots Roster Pad Mask tape scale sector weight value averaged hValue hWeight hOutput Z
  let coefficient (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : ℝ := ∏ i : ↥T, sourceDefectCoefficient (f i)
  let term (u : Roster) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    ∑ majority : Bool, ∑ q : Fin t → Fin 4, ∑ answers : ↥T → Qubits 9, ∑ sign : Bool,
      (if sign then (-1 : ℂ) else 1) • sector u T f majority q answers sign
  let Y (u : Roster) : Qubits width → ℂ :=
    ∑ j ∈ Finset.range d, (scale : ℂ) • ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) • term u T f
  let a := (Fintype.card Roster : ℂ)⁻¹
  let ar := (Fintype.card Roster : ℝ)⁻¹
  have ha : a = (ar : ℂ) := by simp only [a,ar,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hRank (o : Qubits width) : Z o = a • ∑ u : Roster,
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o := by
    have h := protocolNativePristineRankAmplitude_markedRosterFirst S b front prior V suffix offset family lam C P reference width o
    change Z o = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * (a • ∑ u : Roster, value u T f o) at h
    rw [h]
    simp only [smul_eq_mul,mul_left_comm (coefficient _ _ : ℂ) a,← Finset.mul_sum]
    congr 1
    have hF (T : Finset (Fin K)) :
        (∑ f : ↥T → SourceDefectFamily, ∑ u : Roster, (coefficient T f : ℂ) * value u T f o) =
        ∑ u : Roster, ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o := Finset.sum_comm
    have hT (j : ℕ) :
        (∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ u : Roster,
          ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o) =
        ∑ u : Roster, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
          ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o := Finset.sum_comm
    simp only [Finset.mul_sum,hF,hT]
    exact Finset.sum_comm
  have hY (u : Roster) (o : Qubits width) :
      (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o).re = (Y u o).re := by
    simp only [Y,Finset.smul_sum,Finset.sum_apply,Pi.smul_apply,Complex.re_sum,← Complex.real_smul,
      Complex.smul_re,smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun f _ => ?_
    have hCard : T.card < d := (Finset.mem_powersetCard.mp hT).2.symm ▸ Finset.mem_range.mp hj
    have hHere := hValue u T hCard f o
    simp only [term,Complex.re_sum,Complex.smul_re,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hHere ⊢
    rw [hHere]
    ring
  have hActual : (fun o => ((Z o).re : ℂ)) = a • ∑ u : Roster, fun o => ((Y u o).re : ℂ) := by
    funext o
    rw [hRank,ha]
    change (( (ar • ∑ u : Roster, ∑ j ∈ Finset.range d,
        ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
          ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) * value u T f o).re : ℝ) : ℂ) = _
    rw [Complex.smul_re,Complex.re_sum]
    simp only [hY,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sum]
  let combined : Qubits width → ℂ :=
    ∑ j ∈ Finset.range d, (scale : ℂ) • ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (coefficient T f : ℂ) • ∑ majority : Bool, ∑ q : Fin t → Fin 4,
        ∑ answers : ↥T → Qubits 9, ∑ sign : Bool, (if sign then (-1 : ℂ) else 1) • averaged T f majority q answers sign
  have hCombine : a • (∑ u : Roster, Y u) = combined := by
    simp only [Y,combined,term,averaged,Finset.smul_sum,smul_smul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Roster))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun majority _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun answers _ =>
        Finset.sum_congr rfl fun sign _ => Finset.sum_congr rfl fun u _ => ?_
    apply congrArg (· • sector u T f majority q answers sign)
    change a*((scale : ℂ)*_) = (scale : ℂ)*_
    ring
  have hMean : (a • ∑ u : Roster, fun o => ((Y u o).re : ℂ)) = fun o => ((combined o).re : ℂ) := by
    rw [← hCombine,ha]
    funext o
    simp only [Pi.smul_apply,Finset.sum_apply,← Complex.real_smul,Complex.smul_re,Complex.re_sum,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_sum]
  rw [hActual,hMean]
  exact nativePhysicalCanonicalMarkedAnswersCentered_le K d t J M distance h target averaged weight hWeight hOutput

end QSampVerif.HNTest.NativeMeasurement
