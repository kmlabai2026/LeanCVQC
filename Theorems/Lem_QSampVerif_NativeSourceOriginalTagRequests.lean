import Theorems.Lem_QSampVerif_NativeSourceOriginalTagSetup
import Theorems.Lem_QSampVerif_NativeSourceLowGraphRecords

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

private theorem rspIndexedRequest_eq_of_localCoins {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (left right : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ)
    (hChoice : rspIndexedChoice C₀ modes.length d left = rspIndexedChoice C₀ modes.length d right)
    (hLocal : left i = right i) :
    rspIndexedRequest C₀ d modes left i = rspIndexedRequest C₀ d modes right i := by
  unfold rspIndexedRequest
  rw [hChoice,hLocal]

/-- The full native request at a physical attempt is unchanged when
only other attempts' tag tickets are resampled. -/
theorem nativeSourceOriginalTagSetup_request_eq {S : QFHEScheme} {κ L bits rounds : ℕ}
    (base : Fin rounds → NativeSourceSetupWithoutTags bits)
    (left right : Fin rounds → Fin 8 → Axis) (cipher : Fin rounds → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (hTags : left i = right i) :
    let coins (axes : Fin rounds → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits rounds base axes) cipher
    rspIndexedRequest C₀ d modes (coins left) i.val = rspIndexedRequest C₀ d modes (coins right) i.val := by
  intro coins
  apply rspIndexedRequest_eq_of_localCoins C₀ d modes (coins left) (coins right) i.val
  · exact (nativeSourceOriginalTagSetup_controls base left right cipher C₀ d modes).1
  · change rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits rounds base left) cipher i.val =
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits rounds base right) cipher i.val
    rw [rspSourceSectionCoins_fin,rspSourceSectionCoins_fin]
    have hSetup : nativeSourceSetupFromTagAxes bits rounds base left i =
        nativeSourceSetupFromTagAxes bits rounds base right i := by
      unfold nativeSourceSetupFromTagAxes
      rw [hTags]
    rw [hSetup]

/-- The retained clock positions distinguish every tag-ticket
replacement from the intervening and trailing native requests. -/
theorem nativeSourceOriginalTagSetup_unretainedRequests_eq {S : QFHEScheme} {κ L bits rounds : ℕ}
    (base : Fin rounds → NativeSourceSetupWithoutTags bits)
    (left right : Fin rounds → Fin 8 → Axis) (cipher : Fin rounds → RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (windows : RSPKeepWindows)
    (hClock : windows.flatten = List.range rounds)
    (hTags : ∀ i : Fin rounds, i.val ∉ windows.before.map Prod.snd → left i = right i) :
    let coins (axes : Fin rounds → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits rounds base axes) cipher
    ∀ j ∈ (windows.before.flatMap Prod.fst) ++ windows.after,
      rspIndexedRequest C₀ d modes (coins left) j = rspIndexedRequest C₀ d modes (coins right) j := by
  intro coins j hj
  have hFlat : j ∈ windows.flatten := by
    rcases List.mem_append.mp hj with hBefore | hAfter
    · obtain ⟨w,hw,hj'⟩ := List.mem_flatMap.mp hBefore
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨w,hw,List.mem_append_left _ hj'⟩)
    · exact List.mem_append_right _ hAfter
  rw [hClock] at hFlat
  let i : Fin rounds := ⟨j,List.mem_range.mp hFlat⟩
  have ho : i.val ∉ windows.before.map Prod.snd :=
    fun hi => (rspKeepWindows_unretained_disjoint windows rounds hClock) hj hi
  exact nativeSourceOriginalTagSetup_request_eq base left right cipher C₀ d modes i (hTags i ho)

/-- Every kept original request reads the tag axes from its own
physical ticket while reading the computation axis from the original
mode and the independent equatorial coins. -/
theorem nativeSourceOriginalTagSetup_prepare {S : QFHEScheme} {κ L bits rounds : ℕ}
    (base : Fin rounds → NativeSourceSetupWithoutTags bits) (tags : Fin rounds → Fin 8 → Axis)
    (cipher : Fin rounds → RSPAttemptCipherCoins S κ L) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (i : Fin rounds) :
    let coins := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits rounds base tags) cipher
    let pick := rspIndexedChoice C₀ modes.length d coins
    pick i.val = true →
    rspIndexedRequest C₀ d modes coins i.val = .prepare
      (rspPreparationAxes (modes.getD (rspKeptIndices pick modes.length i.val).length .computational)
        (bitsEquivFin 2 (base i).2) (tags i)) := by
  intro coins pick hPick
  unfold rspIndexedRequest rspAttemptRequestAtCount
  change (if pick i.val then _ else _) = _
  rw [if_pos hPick]
  have hEquator : (coins i.val).equatorial = (base i).2 := by
    unfold coins
    rw [rspSourceSectionCoins_fin]
    rfl
  have hAxes : sampleRSPTagAxes bits (coins i.val).tags = tags i := by
    unfold coins
    rw [rspSourceSectionCoins_fin]
    exact nativeSourceSetupFromTagAxes_sample bits rounds base tags i
  rw [hEquator,hAxes]

/-- Reading the original request ignores the particular dyadic tag
ticket that produced its axes and the separate ciphertext coins. -/
theorem nativeSourceOriginalTagSetup_representative_request {S : QFHEScheme} {κ L bits rounds : ℕ}
    (θ : Fin rounds → RSPAttemptSetupCoins bits)
    (left right : Fin rounds → RSPAttemptCipherCoins S κ L) (C₀ d : ℕ) (modes : List RSPComputationMode) :
    let base := nativeSourceSetupTagArraySplit bits rounds θ
    let axes (i : Fin rounds) := sampleRSPTagAxes bits (base.2 i)
    let original := rspSourceSectionCoins θ left
    let reconstructed := rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits rounds base.1 axes) right
    rspIndexedChoice C₀ modes.length d original = rspIndexedChoice C₀ modes.length d reconstructed ∧
      rspIndexedRequest C₀ d modes original = rspIndexedRequest C₀ d modes reconstructed := by
  intro base axes original reconstructed
  have fields (i : ℕ) :
      ((original i).keep,(original i).test,(original i).equatorial,sampleRSPTagAxes bits (original i).tags) =
        ((reconstructed i).keep,(reconstructed i).test,(reconstructed i).equatorial,
          sampleRSPTagAxes bits (reconstructed i).tags) := by
    by_cases hi : i < rounds
    · let j : Fin rounds := ⟨i,hi⟩
      have hl : original i = rspAttemptCoinsFromSections (θ j) (left j) :=
        rspSourceSectionCoins_fin θ left j
      have hr : reconstructed i = rspAttemptCoinsFromSections
          (nativeSourceSetupFromTagAxes bits rounds base.1 axes j) (right j) :=
        rspSourceSectionCoins_fin (nativeSourceSetupFromTagAxes bits rounds base.1 axes) right j
      rw [hl,hr]
      change ((θ j).1.1.1,(θ j).1.1.2,(θ j).2,axes j) =
        ((θ j).1.1.1,(θ j).1.1.2,(θ j).2,
          sampleRSPTagAxes bits (nativeSourceSetupFromTagAxes bits rounds base.1 axes j).1.2)
      rw [nativeSourceSetupFromTagAxes_sample]
    · simp only [original,reconstructed,rspSourceSectionCoins,dif_neg hi]
  have hKeep (i : ℕ) : (original i).keep = (reconstructed i).keep :=
    congrArg (fun z : Qubits bits × Qubits (bits+120) × Qubits 2 × (Fin 8 → Axis) => z.1) (fields i)
  have hChoice : rspIndexedChoice C₀ modes.length d original = rspIndexedChoice C₀ modes.length d reconstructed :=
    funext fun i => congrArg (rspChoosePreparation C₀ modes.length d) (hKeep i)
  refine ⟨hChoice,funext ?_⟩
  intro i
  have hTest : (original i).test = (reconstructed i).test :=
    congrArg (fun z : Qubits bits × Qubits (bits+120) × Qubits 2 × (Fin 8 → Axis) => z.2.1) (fields i)
  have hEquator : (original i).equatorial = (reconstructed i).equatorial :=
    congrArg (fun z : Qubits bits × Qubits (bits+120) × Qubits 2 × (Fin 8 → Axis) => z.2.2.1) (fields i)
  have hTags : sampleRSPTagAxes bits (original i).tags = sampleRSPTagAxes bits (reconstructed i).tags :=
    congrArg (fun z : Qubits bits × Qubits (bits+120) × Qubits 2 × (Fin 8 → Axis) => z.2.2.2) (fields i)
  unfold rspIndexedRequest rspAttemptRequestAtCount
  rw [hChoice,hKeep i,hTest,hEquator,hTags]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
