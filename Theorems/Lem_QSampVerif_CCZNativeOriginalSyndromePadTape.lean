import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeTwirl
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeWord

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection NativeFixedTranscript
open scoped Classical

private noncomputable def registerCNOTKeysEquiv {v n : ℕ} (place : Fin 2 ↪ Fin n) : RegisterKeys v n ≃ RegisterKeys v n :=
  let e := selectedRegister place (Pad (Positions v))
  let f := finTwoArrowEquiv (Pad (Positions v))
  e.trans (((f.trans ((cnotPadEquiv (Positions v)).trans f.symm)).prodCongr (Equiv.refl _)).trans e.symm)

private theorem registerCNOTKeysEquiv_apply {v n : ℕ} (place : Fin 2 ↪ Fin n) (k : RegisterKeys v n) :
    registerCNOTKeysEquiv place k = registerCNOTKeys place k := rfl

/-- Each actual address-distinct CNOT update composes a permutation of
the complete physical pad table. -/
noncomputable def addressedCnotKeysEquiv {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n) :
    List G → RegisterKeys v n ≃ RegisterKeys v n
  | [] => Equiv.refl _
  | g::gs => (registerCNOTKeysEquiv (address g)).trans (addressedCnotKeysEquiv address gs)

theorem addressedCnotKeysEquiv_apply {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (k : RegisterKeys v n) : addressedCnotKeysEquiv address gs k = runAddressedCnotKeys address gs k := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    change addressedCnotKeysEquiv address gs (registerCNOTKeysEquiv (address g) k) =
      runAddressedCnotKeys address gs (registerCNOTKeys (address g) k)
    rw [registerCNOTKeysEquiv_apply,ih]

/-- The literal syndrome CNOT word bijectively updates the entire
original 78-packet pad table. -/
noncomputable def runSyndromeKeysEquiv (v : ℕ) : RegisterKeys v 78 ≃ RegisterKeys v 78 :=
  addressedCnotKeysEquiv id syndromeCNOTWord

theorem runSyndromeKeysEquiv_apply {v : ℕ} (keys : RegisterKeys v 78) :
    runSyndromeKeysEquiv v keys = runSyndromeKeys keys := by
  rw [runSyndromeKeys_eq_word]
  exact addressedCnotKeysEquiv_apply id syndromeCNOTWord keys

/-- The independent measured syndrome masks and the live 42-packet
keys are a bijective chart of the actual original syndrome pad tape. -/
noncomputable def nativeOriginalSyndromePadTape (v : ℕ) : RegisterKeys v 78 ≃
    (NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))) × RegisterKeys v 42 :=
  (runSyndromeKeysEquiv v).trans
    ((syndromeRegisterBasis (Pad (Positions v))).trans
      ((Equiv.prodComm _ _).trans (((Equiv.prodComm _ _).trans (nativeOriginalSyndromeMaskEquiv v)).prodCongr (Equiv.refl _))))

theorem nativeOriginalSyndromePadTape_apply {v : ℕ} (keys : RegisterKeys v 78) :
    nativeOriginalSyndromePadTape v keys =
      (nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys keys)),syndromeDataKeys (runSyndromeKeys keys)) := by
  unfold nativeOriginalSyndromePadTape
  rw [Equiv.trans_apply,runSyndromeKeysEquiv_apply]
  rfl

attribute [local irreducible] nativeOriginalSyndromePadTape

theorem nativeOriginalSyndromePadTape_symm {v : ℕ}
    (s : (NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))) × RegisterKeys v 42) :
    let p := (nativeOriginalSyndromePadTape v).symm s
    (nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys p)),syndromeDataKeys (runSyndromeKeys p)) = s := by
  intro p
  rw [← nativeOriginalSyndromePadTape_apply]
  exact (nativeOriginalSyndromePadTape v).apply_symm_apply s

end QSampVerif.TriorthogonalCCZ
