import Theorems.Lem_QSampVerif_ProtocolTargetResourceKeyUnique
import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ RealCompilerLayout

private theorem wordStr_injective {n : ℕ} : Function.Injective (wordStr (N := n)) := by
  intro a b h
  have hBits := List.ofFn_injective h
  funext j
  have hj : decide (a j = 1) = decide (b j = 1) := congrFun hBits j
  generalize a j = c at hj ⊢
  generalize b j = d at hj ⊢
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  fin_cases c <;> fin_cases d
  · rfl
  · change decide ((0 : ZMod 2) = 1) = decide ((1 : ZMod 2) = 1) at hj
    exact False.elim (h01 (of_decide_eq_true (hj.trans (by decide))))
  · change decide ((1 : ZMod 2) = 1) = decide ((0 : ZMod 2) = 1) at hj
    exact False.elim (h01 (of_decide_eq_true (hj.symm.trans (by decide))))
  · rfl

private theorem flatTrapReport_injective {v : ℕ} : Function.Injective (flatTrapReport (v := v)) := by
  intro a b h
  funext j
  let E : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
  have hj : a (E.symm (E j)) = b (E.symm (E j)) := congrFun h (E j)
  simpa only [E.symm_apply_apply] using hj

private theorem nativePacketKey_injective {v : ℕ} : Function.Injective (nativePacketKey (v := v)) := by
  intro a b h
  have hKeys := targetRosterTuple_injective h
  exact congrArg₂ Pad.mk (flatTrapReport_injective (wordStr_injective (List.cons.inj hKeys).1))
    (flatTrapReport_injective (wordStr_injective (List.cons.inj (List.cons.inj hKeys).2).1))

/-- A live authenticated table determines every packet key, independent
of which typed chart was used to represent its recorded addresses. -/
theorem targetLiveRecords_keys_eq {v logical ambient : ℕ}
    (left right : Fin logical × Fin (3*7^v) → Fin ambient) (a b : RegisterKeys v logical)
    (h : tup (targetLiveRecords left a) = tup (targetLiveRecords right b)) : a = b := by
  have hRows : (fun q => targetLivePacket (fun j => left (q,j)) (a q)) =
      fun q => targetLivePacket (fun j => right (q,j)) (b q) :=
    List.ofFn_injective (targetRosterTuple_injective h)
  funext q
  have hFields := targetRosterTuple_injective (congrFun hRows q)
  exact nativePacketKey_injective (List.cons.inj (List.cons.inj hFields).2).1

end QSampVerif
