import Theorems.Lem_QSampVerif_ProtocolTargetCCZSharedReadout
import Theorems.Lem_QSampVerif_CCZNativePlacedUseRawRecord

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

/-- A raw prefix containing whole packet rows has the same ordered bit
coordinates as those rows in the full padded evaluator reply. -/
theorem nativeRawPacket_paddedPrefix {v count leading reports : ℕ} (hWidth : count*(3*7^v) ≤ reports)
    (hPrefix : leading ≤ count) (words : Fin count → Report v) (i : Fin leading) :
    let raw := List.ofFn (paddedOutcome hWidth ((nativeRawPacketEquiv v count).symm words))
    nativeRawPacket (reports := leading) (fun j => raw.getD j.val false) i = words (Fin.castLE hPrefix i) := by
  intro raw
  let bits := (nativeRawPacketEquiv v count).symm words
  have he : nativeRawPacket bits (Fin.castLE hPrefix i) = words (Fin.castLE hPrefix i) :=
    congrFun ((nativeRawPacketEquiv v count).apply_symm_apply words) _
  rw [← he]
  funext p
  let j : Fin (leading*(3*7^v)) := finProdFinEquiv (i,finProdFinEquiv p)
  let k : Fin (count*(3*7^v)) := finProdFinEquiv (Fin.castLE hPrefix i,finProdFinEquiv p)
  have hIndex : j.val = k.val := rfl
  change ((raw.getD j.val false).toNat : ZMod 2) = ((bits k).toNat : ZMod 2)
  have hFit : j.val < raw.length := by rw [hIndex]; simpa only [raw,List.length_ofFn] using k.isLt.trans_le hWidth
  rw [List.getD_eq_getElem _ _ hFit]
  simp only [raw,List.getElem_ofFn]
  change ((if h : j.val < count*(3*7^v) then bits ⟨j.val,h⟩ else false).toNat : ZMod 2) = _
  have hNative : j.val < count*(3*7^v) := hIndex.trans_lt k.isLt
  rw [dif_pos hNative]
  exact congrArg (fun b : Bool => (b.toNat : ZMod 2)) (congrArg bits (Fin.ext hIndex))

/-- The actual literal grouping of a native CCZ use preserves every
original strict Bell, controlled Bell, and direct raw report. -/
theorem targetCCZPaddedDecode_original {v reports : ℕ} (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) :
    let padded (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let words := useBankRawRecord raw
    (∀ g : Fin 4, nativeBellRawPair (pairs := 1) (fun j => (padded (cczUseOpenHadamard g)).getD j.val false) 0 = words.1 g) ∧
    (∀ g : Fin 3, ∀ j : Fin 8, nativeBellRawPair (pairs := 8) (fun a => (padded (cczUseControlCut g)).getD a.val false) j = words.2.1 g j) ∧
    (∀ g : Fin 3, nativeRawPacket (reports := 1) (fun a => (padded (![1,5,7] g)).getD a.val false) 0 = words.2.2 g) := by
  intro padded words
  constructor
  · intro g
    fin_cases g <;> unfold nativeBellRawPair <;> apply Prod.ext
    all_goals exact nativeRawPacket_paddedPrefix (hCount _) (by decide) (raw _) _
  constructor
  · intro g j
    fin_cases g <;> unfold nativeBellRawPair <;> apply Prod.ext
    all_goals exact nativeRawPacket_paddedPrefix (hCount _) (by decide) (raw _) _
  · intro g
    fin_cases g <;> exact nativeRawPacket_paddedPrefix (hCount _) (by decide) (raw _) _

end QSampVerif
