import Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedSectors
import Theorems.Lem_QSampVerif_ProtocolNativePristineRosterCentered

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

attribute [local irreducible] protocolNativePristineRankAmplitude protocolNativePristineTailMarkedAmplitude
  protocolNativePristineTailMarkedSector protocolPreparationGeometry protocolPreparationCoinSlots
  protocolPreparationPublicSetup protocolCoinPrecision protocolScale

/-- Physical marked sectors at one exact original preparation roster.
Only its literal raw graph pad and sweep-mask coordinates are averaged
here; the actual signed source experiment is evaluated at each tape. -/
noncomputable def protocolNativePristineRankedMarkedSector (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) : ℂ :=
  let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
  let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
  let slots := protocolPreparationCoinSlots lam C
  let Pad := Fin vertices → Qubits 4
  let Mask := Qubits vertices
  (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask,
    protocolNativePristineTailMarkedSector S b front prior V suffix offset family lam C P reference width
      (List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits roster.1 roster.2))
      (fun i => if i = o then 1 else 0) T f (256*(8*protocolScale lam C.encode.length)) majority q word neg

private theorem markedSector_real_average {A B Q D : Type*} [Fintype A] [Fintype B] [Fintype Q] [Fintype D]
    (scale : ℝ) (value : A → B → ℂ) (sector : A → B → Bool → Q → D → Bool → ℂ)
    (h : ∀ a b, (value a b).re =
      (scale • ∑ majority : Bool, ∑ q : Q, ∑ word : D, ∑ neg : Bool,
        (if neg then (-1 : ℂ) else 1) • sector a b majority q word neg).re) :
    ((Fintype.card A : ℂ)⁻¹ • ∑ a, (Fintype.card B : ℂ)⁻¹ • ∑ b, value a b).re =
    (scale • ∑ majority : Bool, ∑ q : Q, ∑ word : D, ∑ neg : Bool, (if neg then (-1 : ℂ) else 1) •
      ((Fintype.card A : ℂ)⁻¹ • ∑ a, (Fintype.card B : ℂ)⁻¹ • ∑ b, sector a b majority q word neg)).re := by
  let I := Bool × Q × D × Bool
  let phase (i : I) : ℂ := if i.2.2.2 then -1 else 1
  let extract : (I → ℂ) →ₗ[ℂ] ℂ := (scale : ℂ) • ∑ i : I, phase i • LinearMap.proj i
  let cell (a : A) (b : B) (i : I) := sector a b i.1 i.2.1 i.2.2.1 i.2.2.2
  let cA := (Fintype.card A : ℂ)⁻¹
  let cB := (Fintype.card B : ℂ)⁻¹
  have hExtract (v : I → ℂ) : extract v =
      scale • ∑ majority : Bool, ∑ q : Q, ∑ word : D, ∑ neg : Bool,
        (if neg then (-1 : ℂ) else 1) • v (majority,q,word,neg) := by
    simp only [extract,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.proj_apply,I,Fintype.sum_prod_type,
      phase,Complex.real_smul,smul_eq_mul]
  have hReal (a : A) (b : B) : (value a b).re = (extract (cell a b)).re := by
    rw [hExtract]
    exact h a b
  have hMean : (cA • ∑ a, cB • ∑ b, value a b).re = (cA • ∑ a, cB • ∑ b, extract (cell a b)).re := by
    simp only [cA,cB,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.real_smul,
      Complex.smul_re,Complex.re_sum,hReal]
  change (cA • ∑ a, cB • ∑ b, value a b).re = _
  rw [hMean]
  have hLin : cA • (∑ a, cB • ∑ b, extract (cell a b)) = extract (cA • ∑ a, cB • ∑ b, cell a b) := by
    simp only [map_smul,map_sum]
  rw [hLin,hExtract]
  simp only [Pi.smul_apply,Finset.sum_apply,cell,cA,cB]

/-- Use the actual physical marked sectors as the fixed-roster terms of
the centered ranked reconstruction. The only remaining estimates are
their joint reference budgets and their centered physical readouts. -/
theorem protocolNativePristineRankAmplitude_centered_of_rankedMarkedSectors
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (target : Qubits width → ℝ) (J M distance : ℕ) (h : ℝ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let pu := protocolPreparationPublicSetup lam C
    let K := pu.side*pu.side
    let d := 8*μ
    let t := 256*d
    let slots := protocolPreparationCoinSlots lam C
    let Roster := PreparationExactCoins slots × PreparationPermutations slots
    let sector := protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    ∀ (weight : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (↥T → Qubits 9) → Bool → ℝ),
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers,
      (∑ sign : Bool, weight T f majority q answers sign) ≤ (100 : ℝ)^T.card) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority q answers sign,
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) ((Fintype.card Roster : ℂ)⁻¹ •
        ∑ u : Roster, sector u T f majority q answers sign)) ≤
        (4*(16 : ℝ)^d*nativeFactorizableError J M distance h)*weight T f majority q answers sign) →
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference width
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Z o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M distance h := by
  intro x μ pu K d t slots Roster sector hTime hClock hPrior weight hWeight hSector Z
  apply protocolNativePristineRankAmplitude_centered_of_rosters S b front prior V suffix offset family lam C P reference width
    target J M distance h sector weight _ hWeight hSector
  intro u T hT f o
  let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
  let bits := protocolCoinPrecision μ
  let Pad := Fin vertices → Qubits 4
  let Mask := Qubits vertices
  let tape (pad : Pad) (mask : Mask) := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++
    List.ofFn (encodePreparationCoins slots bits u.1 u.2)
  let value (pad : Pad) (mask : Mask) := protocolNativePristineTailMarkedAmplitude S b front prior V suffix offset family
    lam C P reference width (tape pad mask) (fun i => if i = o then 1 else 0) T f
  let part (pad : Pad) (mask : Mask) := protocolNativePristineTailMarkedSector S b front prior V suffix offset family
    lam C P reference width (tape pad mask) (fun i => if i = o then 1 else 0) T f t
  exact markedSector_real_average ((2 : ℝ)^t/(4 : ℝ)^t) value (fun pad mask majority q word neg => part pad mask majority q word neg)
    (fun pad mask => protocolNativePristineTailMarkedAmplitude_re_sectors hFront hSuffix hCap hAcceptFront hNext
      lam C P reference width (tape pad mask) (fun i => if i = o then 1 else 0) T f hTime hClock hPrior)

end QSampVerif.HNTest.NativeMeasurement
