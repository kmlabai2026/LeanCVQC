import Theorems.Lem_QSampVerif_ProtocolSelectedLeafPlacement
import Theorems.Lem_QSampVerif_GadgetTerminalLowerCNOT
import Theorems.Lem_QSampVerif_NativeProgramEncoding

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation PauliBinary
open NativeProgramEncoding
open scoped Classical Matrix

noncomputable section

private abbrev cnotKind := PreparationTreeKind.cnotPair
private abbrev blockSize (v : ℕ) := 3*7^v
private abbrev cnotRows (v : ℕ) := cnotKind.resourceRows v

/-- The original bare gadget's physical chart, ordered by member, layer,
track, input block, endpoint side, and within-block coordinate. -/
def gadgetTerminalLayout (v : ℕ) : GadgetEndpoint 2 × Fin (blockSize v) ≃ Fin (cnotRows v) :=
  (PreparationTreeKind.cnotGadgetEndpoints.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The two transversal gates act on the second endpoints of the lower
input track of both members. The secret route bit is absent from this word. -/
def gadgetTerminalRow (v : ℕ) (member : Bool) (port : Fin 2) (j : Fin (blockSize v)) : Fin (cnotRows v) :=
  gadgetTerminalLayout v (((member,true,true,port),1),j)

theorem gadgetTerminalRow_val (v : ℕ) (member : Bool) (port : Fin 2) (j : Fin (blockSize v)) :
    (gadgetTerminalRow v member port j).val =
      (if member then (if port = 0 then 29 else 31) else (if port = 0 then 13 else 15)) * blockSize v+j.val := by
  have h : (PreparationTreeKind.cnotGadgetEndpoints ((member,true,true,port),1)).val =
      (if member then (if port = 0 then 29 else 31) else (if port = 0 then 13 else 15)) := by
    cases member <;> fin_cases port <;> decide
  change j.val+blockSize v*(PreparationTreeKind.cnotGadgetEndpoints ((member,true,true,port),1)).val = _
  rw [h]
  ac_rfl

/-- The ambient addresses come from the original first selected leaf.
Successful distillation only retains that leaf's register. -/
abbrev gadgetTerminalFirstLeaf {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement cnotKind v base ambient sourceRounds plans)
    (hFirst : 0 < L.selected.length) : Fin (cnotRows v) ↪ Fin ambient :=
  L.wire ⟨0,hFirst⟩

private def terminalColumns (v : ℕ) : List (Bool × Fin (blockSize v)) :=
  List.ofFn (fun j => (false,j)) ++ List.ofFn (fun j => (true,j))

private theorem terminalColumns_nodup (v : ℕ) : (terminalColumns v).Nodup := by
  rw [terminalColumns,List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr (fun _ _ h => congrArg Prod.snd h),
    List.nodup_ofFn.mpr (fun _ _ h => congrArg Prod.snd h),?_⟩
  intro a ha b hb h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  exact Bool.false_ne_true (congrArg Prod.fst h)

private theorem terminalColumns_mem (v : ℕ) (s : Bool × Fin (blockSize v)) : s ∈ terminalColumns v := by
  obtain ⟨b,j⟩ := s
  cases b
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

private theorem column_target_injective (v : ℕ) :
    Function.Injective (fun a : Bool × Fin (blockSize v) => gadgetTerminalRow v a.1 1 a.2) := by
  intro a b h
  have he := (gadgetTerminalLayout v).injective h
  exact Prod.ext (congrArg (fun z => z.1.1.1) he)
    (congrArg (fun z : GadgetEndpoint 2 × Fin (blockSize v) => z.2) he)

private theorem column_separated (v : ℕ) (a b : Bool × Fin (blockSize v)) :
    gadgetTerminalRow v a.1 0 a.2 ≠ gadgetTerminalRow v b.1 1 b.2 := by
  intro h
  have he := congrArg (fun z => z.1.1.2.2.2) ((gadgetTerminalLayout v).injective h)
  exact (by decide : (0 : Fin 2) ≠ 1) he

/-- Execute exactly one CNOT for each member and within-endpoint position,
using the original physical placement and no output measurement. -/
def gadgetTerminalCircuit {ambient : ℕ} (v : ℕ) (place : Fin (cnotRows v) ↪ Fin ambient) : Layered ambient :=
  (terminalColumns v).map fun a : Bool × Fin (blockSize v) =>
    [Instr.cnot (place (gadgetTerminalRow v a.1 0 a.2)) (place (gadgetTerminalRow v a.1 1 a.2))
      (fun h => column_separated v a a (place.injective h))]

/-- The gate at one within-block coordinate of the chosen physical member. -/
def gadgetTerminalInstruction {ambient : ℕ} (v : ℕ) (place : Fin (cnotRows v) ↪ Fin ambient)
    (b : Bool) (i : Fin (blockSize v)) : Instr ambient :=
  .cnot (place (gadgetTerminalRow v b 0 i)) (place (gadgetTerminalRow v b 1 i))
    (fun h => column_separated v (b,i) (b,i) (place.injective h))

theorem gadgetTerminalCircuit_members {ambient : ℕ} (v : ℕ) (place : Fin (cnotRows v) ↪ Fin ambient) :
    gadgetTerminalCircuit v place =
      (List.ofFn fun i => [gadgetTerminalInstruction v place false i]) ++
      (List.ofFn fun i => [gadgetTerminalInstruction v place true i]) := by
  simp only [gadgetTerminalCircuit,terminalColumns,List.map_append,List.map_ofFn]
  rfl

def gadgetTerminalEval {ambient : ℕ} (v : ℕ) (place : Fin (cnotRows v) ↪ Fin ambient) : EvalCircuit :=
  ⟨ambient,gadgetTerminalCircuit v place,[]⟩

def gadgetTerminalProgram {ambient : ℕ} (v : ℕ) (place : Fin (cnotRows v) ↪ Fin ambient)
    (gates reports : ℕ) : Str :=
  evalProgram ambient gates reports (gadgetTerminalEval v place) le_rfl

theorem gadgetTerminalCircuit_gateCount {ambient : ℕ} (v : ℕ) (place : Fin (cnotRows v) ↪ Fin ambient) :
    (gadgetTerminalCircuit v place).flatten.length = 2*blockSize v := by
  have hLen (b : Bool) : (List.ofFn (fun i => [gadgetTerminalInstruction v place b i])).flatten.length = blockSize v := by
    rw [List.ofFn_eq_map]
    change ((List.finRange (blockSize v)).flatMap (fun i => [gadgetTerminalInstruction v place b i])).length = _
    rw [← List.flatMap_map (gadgetTerminalInstruction v place b) (fun g => [g]),
      List.flatMap_singleton',List.length_map,List.length_finRange]
  rw [gadgetTerminalCircuit_members,List.flatten_append,List.length_append,hLen,hLen,Nat.two_mul]

/-- This is the existing physical word and Pauli-key update in the original
first-leaf chart. It leaves the common permutation and private order bit alone. -/
def gadgetTerminalLayer (v : ℕ) : CNOTLayer (cnotRows v) :=
  gadgetTerminalLowerCNOT (gadgetTerminalLayout v) 0 1 (by decide)

def alignedCnotPullback {ι : Type*} {n : ℕ} (c t : ι → Fin n) (a : ι) (x : Qubits n) : Qubits n :=
  Function.update x (t a) (xor (x (t a)) (x (c a)))

theorem runAlignedCnotColumns {ι : Type*} {n : ℕ} (c t : ι → Fin n) (h : ∀ a, c a ≠ t a)
    (ls : List ι) (ψ : QState n) (x : Qubits n) :
    runLayered (ls.map fun a => [.cnot (c a) (t a) (h a)]) ψ x = ψ (ls.foldr (alignedCnotPullback c t) x) := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons a rest ih =>
    simp only [runLayered,List.map_cons,List.foldl_cons]
    rw [← runLayered,ih]
    rfl

theorem alignedCnotColumns_preserve {ι : Type*} {n : ℕ} (c t : ι → Fin n) (ls : List ι) (x : Qubits n)
    (j : Fin n) (hj : ∀ a ∈ ls, j ≠ t a) : ls.foldr (alignedCnotPullback c t) x j = x j := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldr_cons,alignedCnotPullback,Function.update_of_ne (hj a List.mem_cons_self)]
    exact ih (fun b hb => hj b (List.mem_cons_of_mem a hb))

theorem alignedCnotColumns_target {ι : Type*} {n : ℕ} (c t : ι → Fin n) (ht : Function.Injective t)
    (hs : ∀ a b, c a ≠ t b) (ls : List ι) (hls : ls.Nodup) (x : Qubits n) (a : ι) (ha : a ∈ ls) :
    ls.foldr (alignedCnotPullback c t) x (t a) = xor (x (t a)) (x (c a)) := by
  classical
  induction ls with
  | nil => simp at ha
  | cons b rest ih =>
    rw [List.foldr_cons,alignedCnotPullback]
    by_cases h : a = b
    · subst b
      rw [Function.update_self,alignedCnotColumns_preserve c t rest x (c a) (fun b _ => hs a b)]
      rw [alignedCnotColumns_preserve c t rest x (t a)
        (fun b hb he => (List.nodup_cons.mp hls).1 (ht he ▸ hb))]
    · rw [Function.update_of_ne (fun he => h (ht he))]
      exact ih (List.nodup_cons.mp hls).2 ((List.mem_cons.mp ha).resolve_left h)

/-- This native gate list realizes the formal Section 8 CNOT layer exactly,
including an arbitrary quantum vector on spectator wires. -/
theorem gadgetTerminalCircuit_run {ambient : ℕ} (v : ℕ) (place : Fin (cnotRows v) ↪ Fin ambient)
    (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (gadgetTerminalCircuit v place) ψ x =
      ψ (Steane.replaceBits place x ((bitsEquiv _)
        ((gadgetTerminalLayer v).pullback ((bitsEquiv _).symm (x ∘ place))))) := by
  let c (a : Bool × Fin (blockSize v)) := place (gadgetTerminalRow v a.1 0 a.2)
  let t (a : Bool × Fin (blockSize v)) := place (gadgetTerminalRow v a.1 1 a.2)
  have hSep (a b : Bool × Fin (blockSize v)) : c a ≠ t b := fun h => column_separated v a b (place.injective h)
  change runLayered ((terminalColumns v).map (fun a => [.cnot (c a) (t a) (hSep a a)])) ψ x = _
  rw [runAlignedCnotColumns]
  apply congrArg ψ
  funext j
  by_cases hj : j ∈ Set.range place
  · obtain ⟨i,rfl⟩ := hj
    obtain ⟨⟨⟨⟨b,input,lower,port⟩,side⟩,k⟩,rfl⟩ := (gadgetTerminalLayout v).surjective i
    rw [Steane.replaceBits_inside]
    have hLayer := gadgetTerminalLowerCNOT_at (gadgetTerminalLayout v) 0 1 (by decide)
      ((bitsEquiv _).symm (x ∘ place)) b input lower port side k
    change (gadgetTerminalLayer v).pullback _ _ = _ at hLayer
    change _ = decide ((gadgetTerminalLayer v).pullback _ _ = 1)
    rw [hLayer]
    by_cases hOn : input && lower && decide (side = 1) && decide (port = 1)
    · have hParts : input = true ∧ lower = true ∧ side = 1 ∧ port = 1 := by simpa [and_assoc] using hOn
      rcases hParts with ⟨rfl,rfl,rfl,rfl⟩
      let a : Bool × Fin (blockSize v) := ⟨b,k⟩
      change _ = decide ((if _ then _ else _) = (1 : ZMod 2))
      rw [if_pos (by decide : true && true && decide ((1 : Fin 2) = 1) && decide ((1 : Fin 2) = 1))]
      have hAt := alignedCnotColumns_target c t (place.injective.comp (column_target_injective v)) hSep
        (terminalColumns v) (terminalColumns_nodup v) x a (terminalColumns_mem v a)
      change (terminalColumns v).foldr (alignedCnotPullback c t) x (t a) = _
      rw [hAt]
      change xor (x (t a)) (x (c a)) =
        decide (((if x (t a) then 1 else 0) : ZMod 2)+(if x (c a) then 1 else 0) = 1)
      cases x (t a) <;> cases x (c a) <;> decide
    · rw [if_neg hOn]
      let i := gadgetTerminalLayout v (((b,input,lower,port),side),k)
      have hOff (a : Bool × Fin (blockSize v)) (_ : a ∈ terminalColumns v) : place i ≠ t a := by
        intro he
        have hChart := (gadgetTerminalLayout v).injective (place.injective he)
        have hi : input = true := congrArg (fun z => z.1.1.2.1) hChart
        have hl : lower = true := congrArg (fun z => z.1.1.2.2.1) hChart
        have hs : side = 1 := congrArg (fun z => z.1.2) hChart
        have hp : port = 1 := congrArg (fun z => z.1.1.2.2.2) hChart
        exact hOn (by simp [hi,hl,hs,hp])
      rw [alignedCnotColumns_preserve c t (terminalColumns v) x (place i) hOff]
      exact congrFun ((bitsEquiv _).apply_symm_apply (x ∘ place)).symm i
  · rw [Steane.replaceBits_outside _ _ _ _ hj]
    exact alignedCnotColumns_preserve c t (terminalColumns v) x j (fun a _ he => hj ⟨gadgetTerminalRow v a.1 1 a.2,he.symm⟩)

/-- The exact physical root pad update is conjugation by the same lower-track
gate, with no reordering of the encrypted gadget members or their endpoints. -/
theorem gadgetTerminal_pad (v : ℕ) (p : (Fin (cnotRows v) → ZMod 2) × (Fin (cnotRows v) → ZMod 2))
    (ψ : (Fin (cnotRows v) → ZMod 2) → ℂ) :
    (wordPadMatrix p *ᵥ ψ) ∘ (gadgetTerminalLayer v).pullback =
      wordPadMatrix ((gadgetTerminalLayer v).padUpdate p) *ᵥ (ψ ∘ (gadgetTerminalLayer v).pullback) :=
  (gadgetTerminalLayer v).wordPad p ψ

/-- The native survivor update uses the original physical coordinates.
On an active pair, X propagates from control to target and Z from target
to control, with the same ordering in both members. -/
theorem gadgetTerminal_pad_at (v : ℕ)
    (p : (Fin (cnotRows v) → ZMod 2) × (Fin (cnotRows v) → ZMod 2))
    (member input lower : Bool) (port side : Fin 2) (j : Fin (blockSize v)) :
    let i := gadgetTerminalLayout v (((member,input,lower,port),side),j)
    let c := gadgetTerminalLayout v (((member,input,lower,0),side),j)
    let t := gadgetTerminalLayout v (((member,input,lower,1),side),j)
    (((gadgetTerminalLayer v).padUpdate p).1 i =
      if input && lower && decide (side = 1) && decide (port = 1) then p.1 i+p.1 c else p.1 i) ∧
    (((gadgetTerminalLayer v).padUpdate p).2 i =
      if input && lower && decide (side = 1) && decide (port = 0) then p.2 i+p.2 t else p.2 i) := by
  intro i c t
  constructor
  · exact gadgetTerminalLowerCNOT_at (gadgetTerminalLayout v) 0 1 (by decide) p.1 member input lower port side j
  · let L := gadgetTerminalLayer v
    have hPair (port : Fin 2) :
        L.pairing (gadgetTerminalLayout v (((member,input,lower,port),side),j)) =
          gadgetTerminalLayout v (((member,input,lower,(Equiv.swap 0 1) port),side),j) := by
      simp only [L,gadgetTerminalLayer,gadgetTerminalLowerCNOT,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    have hTarget (port : Fin 2) :
        L.target (gadgetTerminalLayout v (((member,input,lower,port),side),j)) =
          (input && lower && decide (side = 1) && decide (port = 1)) := by
      simp only [L,gadgetTerminalLayer,gadgetTerminalLowerCNOT,Equiv.symm_apply_apply]
      rfl
    change p.2 i+(if L.target (L.pairing i) then p.2 (L.pairing i) else 0) = _
    unfold i
    rw [hPair,hTarget]
    fin_cases port <;> simp [t,add_ite]

end

end QSampVerif
