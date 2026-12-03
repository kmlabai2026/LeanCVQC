import Theorems.Lem_QSampVerif_ProtocolTargetCCZWorkingKeys
import Theorems.Lem_QSampVerif_CCZNativeBoundaryKeys

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection TriorthogonalCCZ

private theorem useHKeys_usePauliKeys_comm {v : ℕ} (π : Equiv.Perm (Positions v)) (i j : Fin 6)
    (h : i ≠ j) (g : Fin 4) (b : BellLabel) (x z : Bool) (p : NativeUseKeys v) :
    useHKeys π i g b (usePauliKeys π j x z p) = usePauliKeys π j x z (useHKeys π i g b p) := by
  funext k
  have hWire : useWire i ≠ useWire j := fun he => h (Sum.inl.inj he)
  have hFresh : useHadamardEndpoint g ≠ useWire j := by decide +revert
  by_cases hi : k = useWire i
  · rw [hi,useHKeys_live,usePauliKeys_away π j x z p _ hFresh,
      usePauliKeys_away π j x z _ _ hWire,useHKeys_live]
  by_cases hg : k = useHadamardEndpoint g
  · rw [hg,useHKeys_consumed,usePauliKeys_away π j x z p _ hWire,
      usePauliKeys_away π j x z _ _ hFresh,useHKeys_consumed]
  rw [useHKeys_away π i g b _ k hi hg]
  by_cases hj : k = useWire j
  · rw [hj,usePauliKeys_at,usePauliKeys_at,useHKeys_away π i g b _ _ (Ne.symm hWire) (Ne.symm hFresh)]
  · rw [usePauliKeys_away π j x z _ k hj,usePauliKeys_away π j x z _ k hj,useHKeys_away π i g b _ k hi hg]

/-- The literal target verifier folds its first virtual Z correction into
the preceding controlled cut. This shifts only the one intermediate
boundary before the disjoint H on the next working wire. -/
def targetCCZAlignedBoundaryKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v)
    (s : Fin 11) : NativeUseKeys v :=
  let keys := nativeUseBoundaryKeys split tracks π decoded initial s
  if s = 4 then usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) keys else keys

/-- The analytic key map of the literal target callback at one physical cut.
The earlier application of the disjoint Pauli correction affects only the
first controlled cut and the immediately following Hadamard cut. -/
noncomputable def targetCCZAlignedAfterKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord)
    (s : Fin 10) (initial : NativeUseKeys v) : NativeUseKeys v :=
  let next := nativeUseAfterReportKeys split tracks π decoded (nativeUseLayerGroup s) initial
  if s = 3 then usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) next
  else if s = 4 then useHKeys π 1 2 (decoded.1 2) initial
  else next

theorem targetCCZAlignedBoundaryKeys_succ {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v)
    (s : Fin 10) :
    targetCCZAlignedBoundaryKeys split tracks π decoded initial s.succ =
      targetCCZAlignedAfterKeys split tracks π decoded s
        (nativeUsePreludeKeys s (targetCCZAlignedBoundaryKeys split tracks π decoded initial s.castSucc)) := by
  fin_cases s <;> try rfl
  let pre := nativeUseBoundaryKeys split tracks π decoded initial (4 : Fin 11)
  change usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) (useHKeys π 1 2 (decoded.1 2) pre) =
    useHKeys π 1 2 (decoded.1 2) (usePauliKeys π 2 false (useDecodedBit decoded.2.2 0) pre)
  exact (useHKeys_usePauliKeys_comm π 1 2 (by decide) 2 (decoded.1 2) false (useDecodedBit decoded.2.2 0) pre).symm

theorem targetCCZAlignedBoundaryKeys_initial {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v) :
    targetCCZAlignedBoundaryKeys split tracks π decoded initial 0 = initial := rfl

theorem targetCCZAlignedBoundaryKeys_final {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v) :
    targetCCZAlignedBoundaryKeys split tracks π decoded initial (Fin.last 10) =
      useKeyTrajectory split tracks π decoded.1 decoded.2.1 decoded.2.2 initial := rfl

end QSampVerif
