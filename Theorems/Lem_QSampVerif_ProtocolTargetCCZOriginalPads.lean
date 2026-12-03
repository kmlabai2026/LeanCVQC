import Theorems.Lem_QSampVerif_ProtocolTargetCCZBankKeys
import Theorems.Lem_QSampVerif_CCZNativeGroupedVerifier

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ CCZInjection Distillation

/-- The logical verifier's fixed slots start with either an actual incoming
packet or a genuine recipient endpoint of the selected resource member. -/
def targetCCZInitialPadSlot (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) :
    UsePadSlot → Fin 6 ⊕ TargetCCZAuxPacket
  | .inl r => .inl r
  | .inr (.inl g) => .inr (.hadamard g 1)
  | .inr (.inr (g,j)) => .inr (.gadget g ((selected g,false,tracks j),1))

/-- Original physical pads for the two eligible resource tracks and their
Hadamard and lower-zero auxiliaries, picked from the accepted target roster. -/
def targetCCZOriginalUsePads {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) : OriginalUsePads v :=
  let pack := (padComponents (Positions v)).symm ∘ key
  (pack ∘ targetCCZInitialPadSlot tracks selected, fun g => pack (.inr (.hadamard g 0)), fun g =>
    { lowerInput := fun j => pack (.inr (.lower g j))
      firstLeft := fun j => pack (.inr (.gadget g ((selected g,true,tracks j),0)))
      firstRight := fun j => pack (.inr (.gadget g ((selected g,true,tracks j),1)))
      secondLeft := fun j => pack (.inr (.gadget g ((selected g,false,tracks j),0))) })

theorem targetCCZOriginalUsePads_keys {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    originalNativeUseKeys (targetCCZOriginalUsePads tracks selected key) = key ∘ targetCCZInitialPadSlot tracks selected := by
  funext p
  exact (padComponents (Positions v)).apply_symm_apply _

theorem targetCCZOriginalUsePads_aux {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    originalNativeUseAux (targetCCZOriginalUsePads tracks selected key) =
      (fun g => key (.inr (.hadamard g 0)),fun g =>
        { lowerInput := fun j => key (.inr (.lower g j))
          firstLeft := fun j => key (.inr (.gadget g ((selected g,true,tracks j),0)))
          firstRight := fun j => key (.inr (.gadget g ((selected g,true,tracks j),1)))
          secondLeft := fun j => key (.inr (.gadget g ((selected g,false,tracks j),0))) }) := by
  refine Prod.ext ?_ ?_
  · funext g
    exact (padComponents (Positions v)).apply_symm_apply _
  · funext g
    apply ControlledUseAuxiliaryPads.ext <;> funext j <;>
      exact (padComponents (Positions v)).apply_symm_apply _

/-- The original selected seed of the honest analytic decoder is supplied
by the literal typed store and the accepted roster fallback at each row. -/
noncomputable def targetCCZSelectedOriginalPads {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (keys : RegisterKeys v 6) : OriginalUsePads v :=
  targetCCZOriginalUsePads tracks selected (targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys))

theorem targetCCZSelectedOriginalPads_incoming {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (keys : RegisterKeys v 6) (r : Fin 6) :
    originalNativeUseKeys (targetCCZSelectedOriginalPads G fallback tracks selected keys) (useWire r) = keys r := by
  unfold targetCCZSelectedOriginalPads
  rw [targetCCZOriginalUsePads_keys]
  exact targetCCZBankKey_initial G fallback keys (.inl r)

end QSampVerif
