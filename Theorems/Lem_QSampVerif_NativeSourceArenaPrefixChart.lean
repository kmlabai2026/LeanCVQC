import Theorems.Lem_QSampVerif_NativeSourceArenaChart
import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- For replay of the entire recorded schedule, keep each elapsed
attempt's chart. The real suffix can later remove any blank charts. -/
structure NativeArenaPrefixChart (n rounds extra t : ℕ) where
  live : Fin (nativeSourceWidth n t) ↪ Fin (arenaWidth n rounds extra)
  core : (nativeSourceLiveCore n t).trans live = arenaCore n rounds extra
  support : nativeArenaChartSupport live {i : Fin rounds | i.val < t}

noncomputable def nativeArenaPrefixChart (n rounds extra : ℕ) : (t : ℕ) → t ≤ rounds → NativeArenaPrefixChart n rounds extra t
  | 0, _ => ⟨arenaCore n rounds extra, rfl, by
      intro j
      simp⟩
  | t+1, ht => by
      let prev := nativeArenaPrefixChart n rounds extra t (Nat.le_of_succ_le ht)
      let i : Fin rounds := ⟨t,ht⟩
      let E := nativeArenaChartExtension_attempt (nativeSourceLiveCore n t) prev.live _ prev.support prev.core i (Nat.lt_irrefl _)
      refine ⟨E.ambient, ?_, ?_⟩
      · change ((nativeSourceLiveCore n t).trans (regularTagInputWire (nativeSourceWidth n t))).trans E.ambient = _
        exact (congrArg (fun g => (nativeSourceLiveCore n t).trans g) E.carried).trans prev.core
      · have hUsed : insert i {j : Fin rounds | j.val < t} = {j : Fin rounds | j.val < t+1} := by
          ext j
          change (j = i ∨ j.val < t) ↔ j.val < t+1
          rw [Fin.ext_iff]
          change (j.val = t ∨ j.val < t) ↔ j.val < t+1
          omega
        exact hUsed ▸ E.support prev.support

theorem nativeArenaPrefixChart_extend (n rounds extra : ℕ) (i : Fin rounds) :
    let prev := nativeArenaPrefixChart n rounds extra i.val i.isLt.le
    let next := nativeArenaPrefixChart n rounds extra (i.val+1) i.isLt
    let E := nativeArenaChartExtension_attempt (nativeSourceLiveCore n i.val) prev.live _ prev.support prev.core i (Nat.lt_irrefl _)
    E.ambient = next.live := rfl

end QSampVerif.HNTest.NativeLabel
