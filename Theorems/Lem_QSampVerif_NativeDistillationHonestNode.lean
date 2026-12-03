import Theorems.Lem_QSampVerif_NativeDistillationMixedBasis
import Theorems.Lem_QSampVerif_HonestMixedDistillationTree

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CSS
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- The checked physical report branch in the original ambient basis.
The check uses the exact consumed shift mask computed from the four
original child keys. -/
def nativeDistillationAccepted {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : Reports n → Prop)
    (key : Fin 4 → Key n) (r : Reports n) (msg : Str) (ψ : QState ambient) : QState ambient :=
  if check (decodeGadgetReport (distillationMixedKeySplit p key).2 r) then
    rawResponse (some (nativeDistillationRound p place)) msg (distillationRawReport r) ψ
  else 0

private theorem copies_cons_read {n : ℕ} (a : Copies n) (r : Reports n)
    (h : (fun j : Fin 3 => a j.succ) = r) : a = Fin.cons (a 0) r := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact congrFun h j

/-- The original reported node computes the accepted abstract padded
node in each unchanged reference fiber, with the original report
register still present and projected onto its actual raw value. -/
theorem nativeDistillationAccepted_fiber {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : Reports n → Prop) (key : Fin 4 → Key n)
    (r : Reports n) (msg : Str) (ψ : QState ambient) (x : Qubits ambient) :
    nativeDistillationAccepted p place check key r msg ψ x =
      let C := distillationBasisChart place
      if (fun j : Fin 3 => (C x).1 j.succ) = r then
        acceptedDistillationPadded p check key (fun y => ψ (C.symm (y,(C x).2))) r ((C x).1 0)
      else 0 := by
  let C := distillationBasisChart place
  by_cases hCheck : check (decodeGadgetReport (distillationMixedKeySplit p key).2 r)
  · rw [nativeDistillationAccepted,if_pos hCheck,nativeDistillationRound_rawMixedBasis]
    change (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0) =
      (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0)
    by_cases hRead : (fun j : Fin 3 => (C x).1 j.succ) = r
    · simp only [if_pos hRead,acceptedDistillationPadded,if_pos hCheck]
      exact congrArg _ (copies_cons_read _ _ hRead)
    · simp only [if_neg hRead]
  · rw [nativeDistillationAccepted,if_neg hCheck]
    simp [acceptedDistillationPadded,hCheck]

/-- For honest product ciphertext inputs, every checked physical
branch factors exactly into its decoded report amplitude, its updated
live ciphertext, and its unchanged external reference. -/
theorem nativeDistillationAccepted_honestFactor {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : Reports n → Prop) (key : Fin 4 → Key n)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2)
    (r : Reports n) (msg : Str) :
    let update := distillationMixedKeySplit p key
    let decoded := decodeGadgetReport update.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x,
      nativeDistillationAccepted p place check key r msg ψ x =
        let C := distillationBasisChart place
        if (fun j : Fin 3 => (C x).1 j.succ) = r then
          (c * honestReportAmplitude V a decoded) *
            (wordPadMatrix update.1 *ᵥ physical) ((C x).1 0) * ref (C x).2
        else 0 := by
  intro update decoded
  obtain ⟨c,hc,hFactor⟩ := honestMixedNode_factor p check V a physical hFrame hCheck key r
  refine ⟨c,hc,fun x => ?_⟩
  let C := distillationBasisChart place
  rw [nativeDistillationAccepted_fiber]
  by_cases hRead : (fun j : Fin 3 => (C x).1 j.succ) = r
  · change (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0) =
      (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0)
    rw [if_pos hRead,if_pos hRead]
    let bank (y : Copies n) := ∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) (y j)
    have hFiber : (fun y => ψ (C.symm (y,(C x).2))) = ref (C x).2 • bank := by
      funext y
      rw [hInput]
      have hChart : distillationBasisChart place (C.symm (y,(C x).2)) = (y,(C x).2) := C.apply_symm_apply _
      rw [hChart]
      simp only [bank,Pi.smul_apply,smul_eq_mul]
      exact mul_comm _ _
    rw [hFiber,acceptedDistillationPadded_smul,hFactor]
    simp only [Pi.smul_apply,smul_eq_mul,update,decoded]
    ring
  · change (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0) =
      (if (fun j : Fin 3 => (C x).1 j.succ) = r then _ else 0)
    simp only [if_neg hRead]

/-- For normalized child ciphertexts the accepted physical branch has
exactly the reported CSS Born weight times the input reference mass. -/
theorem nativeDistillationAccepted_honestWeight {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : Reports n → Prop) (key : Fin 4 → Key n)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2)
    (r : Reports n) (msg : Str) :
    let update := distillationMixedKeySplit p key
    let decoded := decodeGadgetReport update.2 r
    bornWeight (nativeDistillationAccepted p place check key r msg ψ) =
      ‖honestReportAmplitude V a decoded‖ ^ 2 * bornWeight ref := by
  intro update decoded
  obtain ⟨c,hc,hFactor⟩ := nativeDistillationAccepted_honestFactor p place check key V a physical
    hFrame hCheck ref ψ hInput r msg
  let C := distillationBasisChart place
  let L := wordPadMatrix update.1 *ᵥ physical
  let A := honestReportAmplitude V a decoded
  let e := ((Fin.consEquiv (fun _ : Fin 4 => Word n)).prodCongr (Equiv.refl _)).trans C.symm
  let f (x : Qubits ambient) := ‖nativeDistillationAccepted p place check key r msg ψ x‖ ^ 2
  change (∑ x, f x) = ‖A‖ ^ 2 * bornWeight ref
  rw [← e.sum_comp f,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hEntry (u : Word n) (q : Reports n) (t : DistillationReference place) :
      f (e ((u,q),t)) = if q = r then ‖A‖ ^ 2 * ‖L u‖ ^ 2 * ‖ref t‖ ^ 2 else 0 := by
    have hCoordinates : C (e ((u,q),t)) = (Fin.cons u q,t) := C.apply_symm_apply _
    change ‖nativeDistillationAccepted p place check key r msg ψ (e ((u,q),t))‖ ^ 2 = _
    rw [hFactor]
    change ‖(if (fun j : Fin 3 => (C (e ((u,q),t))).1 j.succ) = r then
      (c * A) * L ((C (e ((u,q),t))).1 0) * ref (C (e ((u,q),t))).2 else 0)‖ ^ 2 = _
    rw [hCoordinates]
    by_cases h : q = r
    · simp only [Fin.cons_succ,Fin.cons_zero,if_pos h,norm_mul,mul_pow,hc,one_mul]
    · simp only [Fin.cons_succ,if_neg h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hSum (u : Word n) : ∑ q : Reports n, ∑ t : DistillationReference place, f (e ((u,q),t)) =
      ‖A‖ ^ 2 * ‖L u‖ ^ 2 * bornWeight ref := by
    simp only [hEntry]
    rw [Finset.sum_eq_single r]
    · simp only [if_true,← Finset.mul_sum,bornWeight]
    · intro q _ h
      simp [h]
    · simp
  simp only [hSum,mul_assoc,← Finset.mul_sum]
  have hLive : (∑ u, ‖L u‖ ^ 2) = 1 := (wordPad_weight _ _).trans hNorm
  rw [← Finset.sum_mul,hLive,one_mul]

/-- Summing once over every native report gives the full reference mass.
The equality tracks the unnormalized reference through the node. -/
theorem nativeDistillationAccepted_honestMass {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : Reports n → Prop) (key : Fin 4 → Key n)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2) (msg : Str) :
    (∑ r : Qubits (3*n), bornWeight
      (nativeDistillationAccepted p place check key ((distillationRawEquiv n).symm r) msg ψ)) =
      bornWeight ref := by
  let update := distillationMixedKeySplit p key
  let decode := decodeGadgetReport update.2
  have hWeight (r : Reports n) :
      bornWeight (nativeDistillationAccepted p place check key r msg ψ) =
        ‖honestReportAmplitude V a (decode r)‖ ^ 2 * bornWeight ref :=
    nativeDistillationAccepted_honestWeight p place check key V a physical hFrame hCheck hNorm ref ψ hInput r msg
  have hCss : vectorWeight (cssAmplitudes V a) = 1 := by
    rw [← hFrame,mixedSingleWalsh_weight,hNorm]
  rw [← (distillationRawEquiv n).sum_comp
    (fun r => bornWeight (nativeDistillationAccepted p place check key ((distillationRawEquiv n).symm r) msg ψ))]
  simp only [Equiv.symm_apply_apply,hWeight,← Finset.sum_mul]
  rw [Equiv.sum_comp decode (fun r => ‖honestReportAmplitude V a r‖ ^ 2),honestReportAmplitude_weight V a hCss,one_mul]

/-- The original strict node passes the full incoming Born mass when
its four live columns are the honest ciphertexts. -/
theorem nativeDistillationAccepted_preservesMass {n ambient : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (check : Reports n → Prop) (key : Fin 4 → Key n)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : DistillationReference place → ℂ) (ψ : QState ambient)
    (hInput : ∀ x, ψ x = (∏ j : Fin 4, (wordPadMatrix (key j) *ᵥ physical) ((distillationBasisChart place x).1 j)) *
      ref (distillationBasisChart place x).2) (msg : Str) :
    (∑ r : Qubits (3*n), bornWeight
      (nativeDistillationAccepted p place check key ((distillationRawEquiv n).symm r) msg ψ)) =
      bornWeight ψ := by
  rw [nativeDistillationAccepted_honestMass p place check key V a physical hFrame hCheck hNorm ref ψ hInput]
  let C := distillationBasisChart place
  let w (j : Fin 4) (u : Word n) := ‖(wordPadMatrix (key j) *ᵥ physical) u‖ ^ 2
  have hColumn (j : Fin 4) : ∑ u, w j u = 1 := (wordPad_weight _ _).trans hNorm
  have hProduct : (∑ u : Copies n, ∏ j, w j (u j)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hColumn]
  have hTerm (u : Copies n) (t : DistillationReference place) :
      ‖ψ (C.symm (u,t))‖ ^ 2 = (∏ j, w j (u j)) * ‖ref t‖ ^ 2 := by
    rw [hInput]
    change ‖(∏ j : Fin 4, _) * ref (C (C.symm (u,t))).2‖ ^ 2 = _
    simp only [C,Equiv.apply_symm_apply,norm_mul,mul_pow,norm_prod,← Finset.prod_pow,w]
  change bornWeight ref = ∑ x, ‖ψ x‖ ^ 2
  rw [← Equiv.sum_comp C.symm (fun x => ‖ψ x‖ ^ 2),Fintype.sum_prod_type]
  simp only [hTerm,← Finset.mul_sum]
  rw [← Finset.sum_mul,hProduct,one_mul]
  rfl

end

end QSampVerif.Distillation
