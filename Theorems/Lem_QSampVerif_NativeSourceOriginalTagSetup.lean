import Theorems.Lem_QSampVerif_NativeSourceDiagnosticAxes
import Theorems.Lem_QSampVerif_NativeSourceCanonicalHighRemainder

set_option autoImplicit false
set_option maxRecDepth 8100
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- The literal source setup retains the original keep, test, and
computation-axis coins when the eight private tag axes are resampled. -/
abbrev NativeSourceSetupWithoutTags (bits : ℕ) := (Qubits bits × Qubits (bits+120)) × Qubits 2

def nativeSourceSetupTagSplit (bits : ℕ) :
    RSPAttemptSetupCoins bits ≃ NativeSourceSetupWithoutTags bits × Qubits (tagSampleBits bits) where
  toFun a := ((a.1.1,a.2),a.1.2)
  invFun a := ((a.1.1,a.2),a.1.2)
  left_inv a := by rcases a with ⟨⟨u,v⟩,w⟩; rfl
  right_inv a := by rcases a with ⟨⟨u,v⟩,w⟩; rfl

def nativeSourceSetupTagArraySplit (bits rounds : ℕ) :
    (Fin rounds → RSPAttemptSetupCoins bits) ≃
      (Fin rounds → NativeSourceSetupWithoutTags bits) × (Fin rounds → Qubits (tagSampleBits bits)) :=
  (Equiv.piCongrRight (fun _ : Fin rounds => nativeSourceSetupTagSplit bits)).trans (Equiv.arrowProdEquivProdArrow _ _ _)

noncomputable def nativeSourceSetupFromTagAxes (bits rounds : ℕ)
    (base : Fin rounds → NativeSourceSetupWithoutTags bits) (axes : Fin rounds → Fin 8 → Axis) :
    Fin rounds → RSPAttemptSetupCoins bits :=
  fun i => (((base i).1,sourceDiagnosticRepresentative bits (axes i)),(base i).2)

theorem nativeSourceSetupFromTagAxes_sample (bits rounds : ℕ)
    (base : Fin rounds → NativeSourceSetupWithoutTags bits) (axes : Fin rounds → Fin 8 → Axis) (i : Fin rounds) :
    sampleRSPTagAxes bits (nativeSourceSetupFromTagAxes bits rounds base axes i).1.2 = axes i :=
  sourceDiagnosticRepresentative_sample bits (axes i)

/-- Reindex the exact original setup distribution into its fixed
background fields and independent original rounded tag draws. -/
theorem nativeSourceOriginalTagSetup_average (bits rounds : ℕ)
    (F : (Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) → ℝ) :
    let U := Fin rounds → RSPAttemptSetupCoins bits
    let B := Fin rounds → NativeSourceSetupWithoutTags bits
    let e := nativeSourceSetupTagArraySplit bits rounds
    (Fintype.card U : ℝ)⁻¹ * (∑ u : U, F (e u).1 (fun i => sampleRSPTagAxes bits ((e u).2 i))) =
      (Fintype.card B : ℝ)⁻¹ * ∑ b : B, ∑ a : Fin rounds → Fin 8 → Axis,
        (∏ i, sourceDiagnosticRoundedLaw bits (a i)) * F b a := by
  intro U B e
  let T := Fin rounds → Qubits (tagSampleBits bits)
  have hCard := Fintype.card_congr e
  rw [Fintype.card_prod] at hCard
  let g (p : B × T) := F p.1 (fun i => sampleRSPTagAxes bits (p.2 i))
  change (↑(Fintype.card U) : ℝ)⁻¹ * (∑ u : U, g (e u)) = _
  rw [e.sum_comp g,Fintype.sum_prod_type g,hCard,Nat.cast_mul,mul_inv_rev]
  have hCardTags : (Fintype.card T : ℝ)⁻¹ = ∏ _ : Fin rounds, ((2 : ℝ)^tagSampleBits bits)⁻¹ := by
    simp only [T,Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Finset.prod_const,
      Finset.card_univ,← inv_pow]
  change (↑(Fintype.card T) : ℝ)⁻¹ * (↑(Fintype.card B) : ℝ)⁻¹ * _ = _
  rw [mul_comm ((Fintype.card T : ℝ)⁻¹),mul_assoc,Finset.mul_sum]
  apply congrArg (fun v : ℝ => (Fintype.card B : ℝ)⁻¹ * v)
  apply Finset.sum_congr rfl
  intro b _
  rw [hCardTags,Finset.mul_sum]
  exact sourceDiagnosticProduct_average rounds bits (F b)

private theorem rspIndexedRequest_tag_projection {S : QFHEScheme} {κ L bits : ℕ}
    (left right : ℕ → RSPAttemptCoins S κ L bits) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (hKeep : ∀ i, (left i).keep = (right i).keep) (i : ℕ)
    (hTest : (left i).test = (right i).test) (hComp : (left i).equatorial = (right i).equatorial) :
    match rspIndexedRequest C₀ d modes left i, rspIndexedRequest C₀ d modes right i with
    | .test t, .test u => t = u
    | .prepare A, .prepare B => A 0 = B 0
    | _, _ => False := by
  have hBefore : rspIndexedChoice C₀ modes.length d left = rspIndexedChoice C₀ modes.length d right :=
    funext (fun j => congrArg (rspChoosePreparation C₀ modes.length d) (hKeep j))
  unfold rspIndexedRequest rspAttemptRequestAtCount
  rw [hBefore,hKeep i,hTest,hComp]
  by_cases he : rspChoosePreparation C₀ modes.length d (right i).keep = true
  · rw [if_pos he,if_pos he]
    rfl
  · rw [if_neg he,if_neg he]

/-- Changing the original tag tickets cannot move a test or retained
attempt, or change the exact sampled test at that clock position. -/
theorem nativeSourceOriginalTagSetup_controls {S : QFHEScheme} {κ L bits rounds : ℕ}
    (base : Fin rounds → NativeSourceSetupWithoutTags bits)
    (left right : Fin rounds → Fin 8 → Axis) (cipher : Fin rounds → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) :
    let coins (axes : Fin rounds → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits rounds base axes) cipher
    let choose (axes : Fin rounds → Fin 8 → Axis) := rspIndexedChoice C₀ modes.length d (coins axes)
    let req (axes : Fin rounds → Fin 8 → Axis) := rspIndexedRequest C₀ d modes (coins axes)
    choose left = choose right ∧
    (∀ i, match req left i, req right i with
      | .test t, .test u => t = u
      | .prepare a, .prepare b => a 0 = b 0
      | _, _ => False) := by
  intro coins choose req
  have hFields (i : ℕ) :
      ((coins left i).keep,(coins left i).test,(coins left i).equatorial) =
        ((coins right i).keep,(coins right i).test,(coins right i).equatorial) := by
    unfold coins rspSourceSectionCoins
    by_cases hi : i < rounds
    · simp only [dif_pos hi]
      rfl
    · simp only [dif_neg hi]
  let keep : ℕ → Prop := fun i => (coins left i).keep = (coins right i).keep
  have hKeep (i : ℕ) : keep i :=
    congrArg (fun f : Qubits bits × Qubits (bits+120) × Qubits 2 => f.1) (hFields i)
  constructor
  · exact funext (fun i => congrArg (rspChoosePreparation C₀ modes.length d) (hKeep i))
  · intro i
    have hTest : (coins left i).test = (coins right i).test :=
      congrArg (fun f : Qubits bits × Qubits (bits+120) × Qubits 2 => f.2.1) (hFields i)
    have hComp : (coins left i).equatorial = (coins right i).equatorial :=
      congrArg (fun f : Qubits bits × Qubits (bits+120) × Qubits 2 => f.2.2) (hFields i)
    exact rspIndexedRequest_tag_projection (coins left) (coins right) C₀ d modes hKeep i hTest hComp

/-- A retained bank position occupies one original clock slot, and
distinct retained positions use distinct original tag tickets. -/
def nativeSourceRetainedAttemptEmbedding (pick : ℕ → Bool) (K N : ℕ) :
    Fin (rspSourceKeepWindows pick K N).before.length ↪ Fin N := by
  let windows := rspSourceKeepWindows pick K N
  have hMap : windows.before.map Prod.snd = rspKeptIndices pick K N :=
    (rspSourceKeepWindows_spec pick K N).1
  have hBound (i : Fin windows.before.length) : (windows.before.get i).2 < N := by
    have hm : (windows.before.get i).2 ∈ rspKeptIndices pick K N := by
      rw [← hMap]
      exact List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩
    exact List.mem_range.mp (List.mem_of_mem_filter (List.mem_of_mem_take hm))
  refine ⟨fun i => ⟨(windows.before.get i).2,hBound i⟩,?_⟩
  intro i j h
  have hOrder : (rspKeptIndices pick K N).Nodup :=
    ((List.nodup_range.filter _).take)
  have hUnique : (windows.before.map Prod.snd).Nodup := hMap.symm ▸ hOrder
  let e := Fin.cast (by simp : windows.before.length = (windows.before.map Prod.snd).length)
  have hi (k : Fin windows.before.length) : (windows.before.map Prod.snd).get (e k) = (windows.before.get k).2 := by
    simp only [e,List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  have hi' : e i = e j := hUnique.get_inj_iff.mp ((hi i).trans ((congrArg Fin.val h).trans (hi j).symm))
  exact Fin.ext (congrArg (fun k : Fin (windows.before.map Prod.snd).length => k.val) hi')

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
