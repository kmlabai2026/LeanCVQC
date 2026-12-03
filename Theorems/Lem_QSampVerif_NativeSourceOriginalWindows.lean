import Theorems.Lem_QSampVerif_NativeSourceFixedWindows
import Theorems.Lem_QSampVerif_NativeRetainedSecondInstrument
import Theorems.Lem_QSampVerif_HNNativeResponsePlacement
import Theorems.Lem_QSampVerif_RSPNativeMarkedRun

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The prover's own core occupies its original subset as the reference
space grows with each retained preparation. -/
def nativeSourceLiveCore (n : ℕ) : (k : ℕ) → Fin n ↪ Fin (nativeSourceWidth n k)
  | 0 => Function.Embedding.refl _
  | k+1 => (nativeSourceLiveCore n k).trans (regularTagInputWire (nativeSourceWidth n k))

/-- Select the actual prover step in the fixed attempt schedule. The
measured wire order and repeated input destinations are preserved. -/
def nativeOriginalSourceStep (P : Prover) (k i : ℕ) (second : Bool) : RoundStep (nativeSourceWidth P.n k) :=
  placeSourceRound (nativeSourceLiveCore P.n k) (markedOriginalStep P (2 * i + second.toNat))

/-- Both real and substituted preparations still produce their original
raw second reply on the reserved empty-message round. It is retained
alongside the first raw reply in the common attempt history. -/
def recordRetainedSecond (history : List NativeSourcePublicRecord) (raw : Str) : List NativeSourcePublicRecord :=
  match history.getLast? with
  | none => []
  | some r => history.dropLast ++ [(r.1,tup [r.2.1, raw],r.2.2)]

theorem recordRetainedSecond_append (history : List NativeSourcePublicRecord) (prior : NativeSourcePublicRecord) (raw : Str) :
    recordRetainedSecond (history ++ [prior]) raw = history ++ [(prior.1,tup [prior.2.1,raw],prior.2.2)] := by
  simp [recordRetainedSecond]

/-- Apply the exact second reply to the reentered live state. Its full
Kraus fiber is kept with the original challenge and first raw response. -/
noncomputable def nativeRetainedSecondTransform {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) :
    NativeSourcePublicState n (k+1) →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  Finsupp.lsum ℝ fun history =>
    nativePublicRecordedChannel (fun raw => (nativeMarkedSecondLinear B anchor [] raw).toMatrix')
      (fun raw => recordRetainedSecond history (List.ofFn raw))

theorem nativeRetainedSecondTransform_single {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9)
    (history : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ) :
    nativeRetainedSecondTransform k B anchor (Finsupp.single (history ++ [r]) ρ) =
      ∑ raw : Qubits B.outW.length,
        let T := (nativeMarkedSecondLinear B anchor [] raw).toMatrix'
        Finsupp.single (history ++ [(r.1,tup [r.2.1,List.ofFn raw],r.2.2)]) (T*ρ*Tᴴ) := by
  rw [nativeRetainedSecondTransform,Finsupp.lsum_single]
  simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,recordRetainedSecond_append]

/-- Original first or second step at the selected retained attempt. -/
def nativeOriginalRetainedStep (P : Prover) (windows : RSPKeepWindows) (second : Bool)
    (k : ℕ) : RoundStep (nativeSourceWidth P.n k) :=
  nativeOriginalSourceStep P k ((windows.before[k]?).getD ([],0)).2 second

private def finishRetained {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    (post : W →ₗ[ℝ] W) : (V →ₗ[ℝ] W) →ₗ[ℝ] (V →ₗ[ℝ] W) where
  toFun C := post.comp C
  map_add' C D := by ext x; simp
  map_smul' a C := by ext x; simp

/-- Compose source calls at their literal prover step indices. The
variable operations are the retained preparation Kraus families. The
reserved second response and every intervening test or surplus call
remain at their original positions. -/
noncomputable def nativeSourceOriginalWindows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) :
    MultilinearMap ℝ (fun i : Fin windows.before.length => NativeSourcePublicState P.n i.val →ₗ[ℝ]
      NativeSourcePublicState P.n (i.val+1)) (NativeSourcePublicState P.n windows.before.length) :=
  let fixed k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  (nativeSourceWithWindows P.n ρ windows fixed).compLinearMap fun i =>
    finishRetained (nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val))

/-- The fixed tests and the original second replies occur at their
literal positions in the retained window schedule. -/
theorem nativeSourceOriginalWindows_apply (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows) (anchor : ℕ → Fin 9)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length,
      NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1)) :
    let fixed k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) decode (request i)
    nativeSourceOriginalWindows P S κ L ρ windows anchor decode request retained =
      nativeAttemptWindow (fixed windows.before.length) windows.after
        (nativeSourcePublicChronologicalApply P.n ρ windows.before.length (fun i =>
          ((nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp
            (retained i)).comp (nativeAttemptWindow (fixed i.val) (windows.before.get i).1))) := by
  intro fixed
  unfold nativeSourceOriginalWindows
  rw [MultilinearMap.compLinearMap_apply, nativeSourceWithWindows_apply]
  rw [nativeAttemptWindow_apply]
  rfl

/-- Both choices use the same outer axes, fixed reference question,
original decoder and extraction anchor. Each of these can be chosen
before the challenged key generation. -/
def nativeWindowChoice (reference : Question 9) (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (k : ℕ) (h : List NativeSourcePublicRecord) :
    NativeSourceChoice := ⟨false, anchor k, axes k h, reference, decode⟩

/-- The occurrence indices in the plain- and substituted-prover programs
are identical, so the exact stopped signed expansion can use the same
original test and second-response operators everywhere. -/
theorem nativeSourceOriginalWindows_expansion {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] Y) (d : ℕ) :
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) k.val
    let I (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) k.val
    let Δ (k : Fin windows.before.length) := R k - I k
    F R = (∑ A ∈ Finset.univ.powerset.filter (fun A => A.card < d), F (A.piecewise Δ I)) +
      ∑ A ∈ Finset.univ.powersetCard d, F (stoppedDefectInput Finset.univ A d R I Δ) := by
  intro F first next choose R I Δ
  have h := multilinear_low_add_stopped_high F Finset.univ d R I Δ (fun i _ => by dsimp only [Δ]; abel)
  simpa only [Finset.piecewise_univ] using h

/-- Resolve every selected defect into its physical 120-family choice or
public-packet residual while leaving all intermediate prover rounds
in the original chronology. -/
theorem nativeSourceOriginalWindows_selected_families {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] Y) (d : ℕ) (A : Finset (Fin windows.before.length)) :
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) k.val
    let I (k : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) k.val
    let Δ (k : Fin windows.before.length) := R k - I k
    let coeff (f : Option SourceDefectFamily) := f.elim 1 sourceDefectCoefficient
    let term (k : Fin windows.before.length) (f : Option SourceDefectFamily) :=
      f.elim (nativeSourceResidualTransform S κ L first next choose k.val)
        (nativeSourceFamilyTransform S κ L first next choose k.val)
    F (stoppedDefectInput Finset.univ A d R I Δ) =
      ∑ mode : (↥A → Option SourceDefectFamily), (∏ i : ↥A, coeff (mode i)) •
        F (fun i => if h : i ∈ A then term i (mode ⟨i,h⟩)
          else if A.card < d ∨ ∃ j ∈ A, i < j then I i else R i) := by
  intro F first next choose R I Δ coeff term
  let outside (i : Fin windows.before.length) := if A.card < d ∨ ∃ j ∈ A, i < j then I i else R i
  have hTerm (i : Fin windows.before.length) : Δ i = ∑ f : Option SourceDefectFamily, coeff f • term i f := by
    rw [Fintype.sum_option]
    simp only [coeff,term,Option.elim_none,Option.elim_some,one_smul]
    exact (nativeSourcePublicTransform_sub_eq S κ L first next choose i.val).trans (add_comm _ _)
  have hChoice : stoppedDefectInput Finset.univ A d R I Δ =
      fun i => if i ∈ A then ∑ f : Option SourceDefectFamily, coeff f • term i f else outside i := by
    funext i
    simp only [stoppedDefectInput,Finset.mem_univ,true_and,hTerm,outside]
  rw [hChoice]
  exact multilinear_selected_family_sum F A outside coeff term

/-- Retained windows use the original computation mode and tag axes at
that physical attempt. Test decisions and raw responses cannot change
these choices. -/
theorem rspSourceKeepWindows_request_prepare {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d attempts : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (i : Fin (rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length attempts).before.length) :
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length attempts
    ∃ axes, rspIndexedRequest C₀ d modes coins (windows.before.get i).2 = .prepare axes := by
  intro windows
  let choose := rspIndexedChoice C₀ modes.length d coins
  let row := windows.before.get i
  have hMap : windows.before.map Prod.snd = rspKeptIndices choose modes.length attempts :=
    (rspSourceKeepWindows_spec choose modes.length attempts).1
  have hRow : row.2 ∈ windows.before.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) (List.get_mem _ _)
  rw [hMap] at hRow
  have hKeep : choose row.2 = true := (List.mem_filter.mp (List.mem_of_mem_take hRow)).2
  change rspChoosePreparation C₀ modes.length d (coins (windows.before.get i).2).keep = true at hKeep
  simp only [rspIndexedRequest,rspAttemptRequestAtCount,hKeep,if_true]
  exact ⟨_,rfl⟩

end QSampVerif.HNTest.NativeLabel
