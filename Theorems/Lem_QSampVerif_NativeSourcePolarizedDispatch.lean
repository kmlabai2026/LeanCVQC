import Theorems.Lem_QSampVerif_NativeRetainedDefectDispatch
import Theorems.Lem_QSampVerif_NativeSourceDefectPolarized

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch
open scoped Classical

/-- The original controlled source marker for one axes/decoded-answer
row, with the chosen phase and the same retained outcome on both arms. -/
def polarizedDefectWord (n : ℕ) (pair : Fin 3) (z : Fin 4) (row : DefectSetting) : Layered (regularTagWidth n+1+1) :=
  let flag : Fin 1 ↪ Fin (regularTagWidth n) := ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  nativeSourcePolarizationCircuit (C++sourceAlignAcceptedFlags flag (fun _ => (sourceDefectPair pair).1))
    (C++sourceAlignAcceptedFlags flag (fun _ => (sourceDefectPair pair).2)) z

/-- Execute the physical polarization coherently on the literal
classical decoded label record, which remains readable downstream. -/
def polarizedDefectDispatch {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4) : Layered m :=
  NativeWordDispatch.circuit L settings (fun row => (polarizedDefectWord n pair z row).flatten)

theorem polarizedDefectDispatch_valid {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4) :
    ∀ l ∈ polarizedDefectDispatch L settings pair z, LayerOk l := NativeWordDispatch.circuit_valid _ _ _

private theorem nativePolarizedDispatch_embed_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit,List.flatten_cons,List.map_append]

/-- Each actual stored question and decoded answer fiber acts as its
exact local phase circuit on the common quantum payload. -/
theorem polarizedDefectDispatch_apply {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup) (pair : Fin 3) (z : Fin 4)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (chosen : Option DefectSetting) (hPresent : ∀ a, chosen = some a → a ∈ settings)
    (hMatch : ∀ a ∈ settings, patternMatches (L.branch a) x = decide (chosen = some a)) :
    runLayered (polarizedDefectDispatch L settings pair z) ψ x =
      match chosen with
      | none => ψ x
      | some a => runLayered (Steane.embedCircuit L.data (polarizedDefectWord n pair z a)) ψ x := by
  rw [polarizedDefectDispatch,NativeWordDispatch.circuit_apply L settings hDistinct _ dirtySpace hSpace ψ hψ x hx chosen hMatch]
  cases chosen with
  | none => rfl
  | some a =>
    simp only
    rw [if_pos (hPresent a rfl),runLayered_eq_runLayer_flatten,nativePolarizedDispatch_embed_flatten]

/-- The protected decoded-label selector has polynomial gate cost in
its fixed table and the original retained marking word. -/
theorem polarizedDefectDispatch_size {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4) (markerBound recordBound : ℕ)
    (hMarker : ∀ row ∈ settings, numInstr (defectCircuit (retainedDefectLayout n row.2) row.1) ≤ markerBound)
    (hRecord : ∀ row ∈ settings, (L.branch row).pattern.length ≤ recordBound) :
    numInstr (polarizedDefectDispatch L settings pair z) ≤
      settings.length*(75*(2*markerBound+2)+7)*(2*(2+35*(126*(recordBound+1)+92))+75) := by
  apply NativeWordDispatch.circuit_numInstr_le L settings _ _ recordBound _ hRecord
  intro row hRow
  let flag : Fin 1 ↪ Fin (regularTagWidth n) := ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩
  let G := defectCircuit (retainedDefectLayout n row.2) row.1
  let left := (sourceDefectPair pair).1
  let right := (sourceDefectPair pair).2
  have h := (nativeSourcePolarization_alignedFlags G G flag (fun _ => left) (fun _ => right) z (0 : QState (regularTagWidth n))).1
  change numInstr (polarizedDefectWord n pair z row) ≤ _ at h
  have hLen : (polarizedDefectWord n pair z row).flatten.length = numInstr (polarizedDefectWord n pair z row) := by
    simp only [numInstr,List.length_flatten]
  rw [hLen]
  exact h.trans (by have hm := hMarker row hRow; change numInstr G ≤ markerBound at hm; omega)

private def embedLiteralLayout {n m : ℕ} (e : Fin n ↪ Fin m) (L : NativeLiteralMatch.Layout n) : NativeLiteralMatch.Layout m :=
  let map (p : Fin n × Bool) := (e p.1,p.2)
  let new := L.pattern.map map
  let f : Fin ((new++[(e L.target,true)]).length+1) ↪ Fin ((L.pattern++[(L.target,true)]).length+1) :=
    Fin.castLEEmb (by simp only [new,List.length_append,List.length_singleton,List.length_map,le_refl])
  let flags := (f.trans L.flags).trans e
  have hAppend : new++[(e L.target,true)] = (L.pattern++[(L.target,true)]).map map := by rw [List.map_append]; rfl
  { pattern := new
    target := e L.target
    zero := e L.zero
    borrow := e L.borrow
    flags := flags
    zero_ne_borrow := fun h => L.zero_ne_borrow (e.injective h)
    flags_ne_zero := fun j h => L.flags_ne_zero (f j) (e.injective h)
    flags_ne_borrow := fun j h => L.flags_ne_borrow (f j) (e.injective h)
    data_ne_zero := by
      intro p hp h
      rw [hAppend] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.data_ne_zero q hq (e.injective h)
    data_ne_borrow := by
      intro p hp h
      rw [hAppend] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.data_ne_borrow q hq (e.injective h)
    data_ne_flags := by
      intro p hp j h
      rw [hAppend] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.data_ne_flags q hq (f j) (e.injective h)
    pattern_ne_target := by
      intro p hp h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.pattern_ne_target q hq (e.injective h) }

private def appendDispatchData {n m : ℕ} (e : Fin n ↪ Fin m) : Fin (n+2) ↪ Fin (m+2) :=
  finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim (fun i => NativePacket.coreWire m 2 (e i)) (NativePacket.packetWire m 2),by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (e.injective ((NativePacket.coreWire m 2).injective h))
      | inr y =>
        have hv : (e x).val = m+y.val := congrArg Fin.val h
        have hlt := (e x).isLt
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hv : m+x.val = (e y).val := congrArg Fin.val h
        have hlt := (e y).isLt
        omega
      | inr y => exact congrArg Sum.inr ((NativePacket.packetWire m 2).injective h)⟩

private theorem appendDispatchData_old_off {n m : ℕ} (e : Fin n ↪ Fin m) (p : Fin m)
    (hp : p ∉ Set.range e) : NativePacket.coreWire m 2 p ∉ Set.range (appendDispatchData e) := by
  rintro ⟨x,hx⟩
  unfold appendDispatchData at hx
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply] at hx
  cases h : finSumFinEquiv.symm x with
  | inl i =>
    rw [h] at hx
    change NativePacket.coreWire m 2 (e i) = NativePacket.coreWire m 2 p at hx
    exact hp ⟨i,(NativePacket.coreWire m 2).injective hx⟩
  | inr j =>
    rw [h] at hx
    change NativePacket.packetWire m 2 j = NativePacket.coreWire m 2 p at hx
    have hv : m+j.val = p.val := congrArg Fin.val hx
    have hlt := p.isLt
    omega

/-- Extend an existing decoded-label dispatcher by two clean trailing
wires for its local phase control and auxiliary bit. All prior record
addresses and selector workspace retain their physical placement. -/
def extendPolarizedDefectLayout {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) :
    NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) (m+1+1) where
  data := appendDispatchData L.data
  branch := fun s => embedLiteralLayout (NativePacket.coreWire m 2) (L.branch s)
  targetOff := fun s => appendDispatchData_old_off L.data _ (L.targetOff s)
  zeroOff := fun s => appendDispatchData_old_off L.data _ (L.zeroOff s)
  flagsOff := fun s j => appendDispatchData_old_off L.data _ (L.flagsOff s _)
  patternOff := by
    intro s p hp
    change p ∈ (L.branch s).pattern.map (fun q => (NativePacket.coreWire m 2 q.1,q.2)) at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact appendDispatchData_old_off L.data _ (L.patternOff s q hq)

theorem extendPolarizedDefectLayout_pattern {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (s : DefectSetting) (x : Qubits (m+1+1)) :
    patternMatches ((extendPolarizedDefectLayout L).branch s) x =
      patternMatches (L.branch s) (x ∘ NativePacket.coreWire m 2) := by
  simp only [patternMatches,extendPolarizedDefectLayout,embedLiteralLayout,List.all_map,Function.comp_def]

end QSampVerif.HNTest.NativeLabel
