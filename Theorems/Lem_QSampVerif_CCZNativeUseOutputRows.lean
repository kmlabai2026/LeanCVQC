import Theorems.Lem_QSampVerif_CCZNativeGlobalUse

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity CCZInjection GardenHose

/-- Physical second endpoint left by the mandatory Hadamard gadget. -/
def cczUseHadamardOutputAddress (i : Fin 14) (g : Fin 4) : CCZUsePacketChoice := useHadamard i g 1

/-- Four original second endpoints of the chosen member, in exactly
the layout of the native controlled-CNOT output-frame word. -/
def cczUseControlledOutputAddress (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3) (r : Fin 4) :
    CCZUsePacketChoice := useGadget i g ((false,tracks r),1)

theorem cczUseControlledOutputAddress_selected (tracks : Fin 4 ≃ Bool × Fin 2)
    (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (r : Fin 4) :
    resolveUsePacket m (cczUseControlledOutputAddress tracks i g r) =
      .inr (CCZNodeAuxPacket.gadget i g ((m i g,false,tracks r),1)) := by
  change Sum.inr (if m i g then _ else _) = _
  cases m i g <;> rfl

def cczUseCorrectionCut (g : Fin 3) : Fin 10 := ![3,6,8] g

def cczUseCorrectionWire (g : Fin 3) : Fin 6 := ![2,1,0] g

def cczUseCorrectionInstructionIndex (g : Fin 3) : ℕ := ![8,11,14] g

/-- The live packet receiving the Pauli update driven by one of the
three decoded direct measurements. It retains this physical address
through the intervening controlled gate and any disjoint Hadamard. -/
def cczUseCorrectionAddress (i : Fin 14) (g : Fin 3) : CCZUsePacketChoice :=
  useActiveAddress i (cczUseCorrectionCut g) (cczUseCorrectionWire g)

theorem cczUseCorrectionAddress_live (i : Fin 14) (g : Fin 3) :
    useWorkingAddress i (cczUseCorrectionCut g) (cczUseCorrectionWire g) = some (cczUseCorrectionAddress i g) ∧
    usePrefixAddress i (cczUseCorrectionInstructionIndex g) (cczUseCorrectionWire g) =
      some (cczUseCorrectionAddress i g) := by
  fin_cases g <;> exact ⟨rfl,rfl⟩

theorem cczUseCorrectionInstruction (g : Fin 3) :
    nativeUseInstructions[cczUseCorrectionInstructionIndex g]? =
      some (.pauli (cczUseCorrectionWire g) (g != 0) (g == 0) g) := by
  fin_cases g <;> rfl

/-- Compile all output and patch addresses needed by the verifier at
one cut in the original local injection chronology. A direct-only read
has no updates. The control cut also supplies its separately corrected
live packet, following the four output-frame rows. -/
def cczUseUpdateChoices (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) : List CCZUsePacketChoice :=
  ![[cczUseHadamardOutputAddress i 0],[],[cczUseHadamardOutputAddress i 1],
    List.ofFn (cczUseControlledOutputAddress tracks i 0) ++ [cczUseCorrectionAddress i 0],
    [cczUseHadamardOutputAddress i 2],[],
    List.ofFn (cczUseControlledOutputAddress tracks i 1) ++ [cczUseCorrectionAddress i 1],[],
    List.ofFn (cczUseControlledOutputAddress tracks i 2) ++ [cczUseCorrectionAddress i 2],
    [cczUseHadamardOutputAddress i 3]] s

theorem cczUseUpdateRows_polytime (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool)
      (incoming : Fin 6 × Fin width → Fin ambient),
      f (tup [tup [unary base,unary width,cczPublicMemberWord member,tup roster],
        tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => incoming (r,j)))]) =
        tup ((cczUseUpdateChoices tracks i s).map fun q =>
          wireList (List.ofFn (cczUsePacketWire R member incoming q))) := by
  let plan := cczUseUpdateChoices tracks i s
  obtain ⟨f,hf,h⟩ := cczUsePacketChoicesRows_polytime (fun r : Fin plan.length => plan[r])
  refine ⟨f,hf,?_⟩
  intro width ambient base roster R member incoming
  rw [h R member incoming]
  apply congrArg tup
  exact (List.ofFn_getElem_eq_map plan (fun q => wireList (List.ofFn (cczUsePacketWire R member incoming q))))

end QSampVerif.TriorthogonalCCZ
