import Theorems.Lem_QSampVerif_Section11NativePreparedMagic
import Theorems.Lem_QSampVerif_RealCircuitCompiler

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ RealCompilerLayout
open scoped Classical

/-- Decoded protocol output on the original target wires, with the honest
CCZ states prepared by their assigned physical distillation trees. -/
noncomputable def Section11ResourceBank.preparedCompiledReadoutLaw {v zeros gadgets d : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (lam : ℕ) (C : TargetCircuit)
    (assign : Fin (ambientWidth C.n (targetTicketBits lam C)) ↪ Fin zeros)
    (supply : HonestCircuitResources v _ (compiledTargetWord lam C))
    (trees : CCZGateSlots (HonestCCZTree v d) (compiledTargetWord lam C)) (s : Option Str) : ℝ :=
  ∑ b, if ambientReadout (targetTicketBits lam C) C b = s then
    supply.treeSuppliedDecodedMass (splitTrapPermutation B.π) trees (B.initialRegisterKeys assign)
      (fun x (_ : Unit) => zeroState _ x) b () else 0

/-- After marginalizing the compiler's phase and work rows, the fully
prepared native execution has exactly the compiler's Born law. -/
theorem Section11ResourceBank.preparedCompiledReadoutLaw_eq {v zeros gadgets d : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (lam : ℕ) (C : TargetCircuit)
    (assign : Fin (ambientWidth C.n (targetTicketBits lam C)) ↪ Fin zeros)
    (supply : HonestCircuitResources v _ (compiledTargetWord lam C))
    (trees : CCZGateSlots (HonestCCZTree v d) (compiledTargetWord lam C)) :
    B.preparedCompiledReadoutLaw lam C assign supply trees = compiledTargetLaw lam C := by
  funext s
  unfold Section11ResourceBank.preparedCompiledReadoutLaw compiledTargetLaw compiledReadoutLaw realBornReadout
  apply Finset.sum_congr rfl
  intro b _
  rw [B.honest_prepared_magic_target assign supply trees b]
  rfl

/-- Physical preparation and evaluation of the compiled target have the
explicit exponentially small sampling error of the checked real compiler. -/
theorem Section11ResourceBank.preparedCompiledReadoutLaw_tv_le {v zeros gadgets d : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (lam : ℕ) (C : TargetCircuit)
    (assign : Fin (ambientWidth C.n (targetTicketBits lam C)) ↪ Fin zeros)
    (supply : HonestCircuitResources v _ (compiledTargetWord lam C))
    (trees : CCZGateSlots (HonestCCZTree v d) (compiledTargetWord lam C)) :
    tvDist (B.preparedCompiledReadoutLaw lam C assign supply trees) C.pushSome ≤
      Real.exp (-(protocolScale lam C.encode.length : ℝ)) := by
  rw [B.preparedCompiledReadoutLaw_eq lam C assign supply trees]
  exact compiledTargetLaw_tv_le lam C

end QSampVerif
