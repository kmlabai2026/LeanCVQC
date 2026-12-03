import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCNOT
import Theorems.Lem_QSampVerif_ProtocolNativeRootPads

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode GardenHose CCZInjection TriorthogonalCCZ PauliBinary HonestSourceEval Distillation

private def terminalGadgetPacketGate (member : Bool) : Fin 2 ↪ Fin 32 :=
  if member then useAddressPair 29 31 (by decide) else useAddressPair 13 15 (by decide)

private def terminalGadgetPacketWord : List (Fin 2 ↪ Fin 32) :=
  [terminalGadgetPacketGate false,terminalGadgetPacketGate true]

/-- Apply the terminal decoration to both original bare-gadget members,
preserving the packet order of the accepted first-leaf bank. -/
noncomputable def gadgetTerminalPacketKeys {v : ℕ} (keys : RegisterKeys v 32) : RegisterKeys v 32 :=
  runAddressedCnotKeys id terminalGadgetPacketWord keys

private theorem nativeRegisterCNOTKey_ite {v roles : ℕ} (select : Fin 2 ↪ Fin roles)
    (keys : RegisterKeys v roles) (r : Fin roles) :
    registerCNOTKeys select keys r =
      if r = select 0 then (cnotPadUpdate (keys (select 0)) (keys (select 1))).1
      else if r = select 1 then (cnotPadUpdate (keys (select 0)) (keys (select 1))).2 else keys r := by
  by_cases h0 : r = select 0
  · subst r
    rw [if_pos rfl,nativeRegisterCNOTKey_control]
    rfl
  · by_cases h1 : r = select 1
    · subst r
      rw [if_neg h0,if_pos rfl,nativeRegisterCNOTKey_target]
      rfl
    · rw [if_neg h0,if_neg h1,nativeRegisterCNOTKey_other select keys r h0 h1]

private theorem gadgetTerminalPacketKeys_at {v : ℕ} (keys : RegisterKeys v 32) (r : Fin 32) :
    gadgetTerminalPacketKeys keys r =
      if r = 13 then (cnotPadUpdate (keys 13) (keys 15)).1
      else if r = 15 then (cnotPadUpdate (keys 13) (keys 15)).2
      else if r = 29 then (cnotPadUpdate (keys 29) (keys 31)).1
      else if r = 31 then (cnotPadUpdate (keys 29) (keys 31)).2
      else keys r := by
  let a := useAddressPair (13 : Fin 32) 15 (by decide)
  let b := useAddressPair (29 : Fin 32) 31 (by decide)
  change registerCNOTKeys b (registerCNOTKeys a keys) r = _
  rw [nativeRegisterCNOTKey_ite,nativeRegisterCNOTKey_ite,nativeRegisterCNOTKey_ite,nativeRegisterCNOTKey_ite]
  have ha0 : a 0 = 13 := rfl
  have ha1 : a 1 = 15 := rfl
  have hb0 : b 0 = 29 := rfl
  have hb1 : b 1 = 31 := rfl
  rw [ha0,ha1,hb0,hb1]
  fin_cases r <;> rfl

def flattenGadgetPacketKeys {v : ℕ} (keys : RegisterKeys v 32) :
    (Fin (PreparationTreeKind.cnotPair.resourceRows v) → ZMod 2) ×
      (Fin (PreparationTreeKind.cnotPair.resourceRows v) → ZMod 2) :=
  let E : Fin 32 × Fin (3*7^v) ≃ Fin (PreparationTreeKind.cnotPair.resourceRows v) := finProdFinEquiv
  (fun i => flatTrapReport (keys (E.symm i).1).x (E.symm i).2,
   fun i => flatTrapReport (keys (E.symm i).1).z (E.symm i).2)

theorem gadgetTerminalPacketKeys_flat {v : ℕ} (keys : RegisterKeys v 32) :
    flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys) =
      (gadgetTerminalLayer v).padUpdate (flattenGadgetPacketKeys keys) := by
  let p := flattenGadgetPacketKeys keys
  have hFlat (table : RegisterKeys v 32) (e : GadgetEndpoint 2) (j : Fin (3*7^v)) :
      (flattenGadgetPacketKeys table).1 (gadgetTerminalLayout v (e,j)) =
        flatTrapReport (table (PreparationTreeKind.cnotGadgetEndpoints e)).x j ∧
      (flattenGadgetPacketKeys table).2 (gadgetTerminalLayout v (e,j)) =
        flatTrapReport (table (PreparationTreeKind.cnotGadgetEndpoints e)).z j := by
    let E : Fin 32 × Fin (3*7^v) ≃ Fin (PreparationTreeKind.cnotPair.resourceRows v) := finProdFinEquiv
    have h : gadgetTerminalLayout v (e,j) = E (PreparationTreeKind.cnotGadgetEndpoints e,j) := rfl
    rw [h]
    change flatTrapReport (table (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).1).x
      (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).2 = _ ∧
      flatTrapReport (table (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).1).z
        (E.symm (E (PreparationTreeKind.cnotGadgetEndpoints e,j))).2 = _
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  have h13 : PreparationTreeKind.cnotGadgetEndpoints ((false,true,true,0),1) = 13 := by decide
  have h15 : PreparationTreeKind.cnotGadgetEndpoints ((false,true,true,1),1) = 15 := by decide
  have h29 : PreparationTreeKind.cnotGadgetEndpoints ((true,true,true,0),1) = 29 := by decide
  have h31 : PreparationTreeKind.cnotGadgetEndpoints ((true,true,true,1),1) = 31 := by decide
  have hAt (e : GadgetEndpoint 2) (j : Fin (3*7^v)) :
      (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)).1 (gadgetTerminalLayout v (e,j)) =
        ((gadgetTerminalLayer v).padUpdate p).1 (gadgetTerminalLayout v (e,j)) ∧
      (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)).2 (gadgetTerminalLayout v (e,j)) =
        ((gadgetTerminalLayer v).padUpdate p).2 (gadgetTerminalLayout v (e,j)) := by
    obtain ⟨⟨member,input,lower,port⟩,side⟩ := e
    obtain ⟨hx,hz⟩ := gadgetTerminal_pad_at v p member input lower port side j
    rw [(hFlat _ _ _).1,(hFlat _ _ _).2,hx,hz,
      show p.1 _ = _ from (hFlat keys ((member,input,lower,port),side) j).1,
      show p.1 _ = _ from (hFlat keys ((member,input,lower,0),side) j).1,
      show p.2 _ = _ from (hFlat keys ((member,input,lower,port),side) j).2,
      show p.2 _ = _ from (hFlat keys ((member,input,lower,1),side) j).2,gadgetTerminalPacketKeys_at]
    cases member <;> cases input <;> cases lower <;> fin_cases port <;> fin_cases side <;>
      simp (config := {decide := true}) [cnotPadUpdate,flatTrapReport,h13,h15,h29,h31]
  apply Prod.ext
  · funext i
    obtain ⟨⟨e,j⟩,rfl⟩ := (gadgetTerminalLayout v).surjective i
    exact (hAt e j).1
  · funext i
    obtain ⟨⟨e,j⟩,rfl⟩ := (gadgetTerminalLayout v).surjective i
    exact (hAt e j).2

/-- Decode the native gadget's private root pads from its accepted
terminal records and include the exact final lower-track gate update. -/
theorem nativeGadgetTerminalPacketKeys_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (bank : List (Str × List Str)) first height,
      first+4^height ≤ bank.length →
      (∀ leaf ∈ bank, PreparationTreeKind.cnotPair.resourceRows v ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      f (tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]) =
        nativePacketKeys (gadgetTerminalPacketKeys
          (distillationReplayPacketKey (PreparationTreeKind.cnotPair.distillationOrientation v) bank first height)) := by
  obtain ⟨initial,hInitial,hi⟩ := nativePreparationRunPacketKeys_polytime .cnotPair
  obtain ⟨update,hUpdate,hu⟩ := nativePacketCNOTWordKeys_polytime terminalGadgetPacketWord
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 4)
  refine ⟨fun w => update (tup [width w,initial w]),hUpdate.comp (hWidth.tup2 hInitial),?_⟩
  intro v bank first height hFit hWidth' hDigits
  let a : Fin 4 → Str := ![unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]
  let w := tup (List.ofFn a)
  change update (tup [width w,initial w]) = _
  rw [show width w = unary (3*7^v) from hw a,show initial w = _ from hi v bank first height hFit hWidth' hDigits]
  exact hu _

end QSampVerif
