import Theorems.Lem_QSampVerif_HNChshCpaComparison
import Theorems.Lem_QSampVerif_NativeRoundSerializer
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeForgottenReport

abbrev chshAuxWidth {n : ℕ} (out : List (Fin n)) := n + 1 + (out.map Fin.succ).length

def chshOriginalWires {n : ℕ} (out : List (Fin n)) : Fin n ↪ Fin (chshAuxWidth out) :=
  (Fin.succEmb n).trans (dataWire (n + 1) (out.map Fin.succ).length)

noncomputable def chshFreshInput {n : ℕ} (out : List (Fin n)) (ψ : QState n) : QState (chshAuxWidth out) :=
  freshReport (out.map Fin.succ) (zeroControlInput ψ)

theorem chshFreshInput_zero {n : ℕ} (out : List (Fin n)) :
    chshFreshInput out (zeroState n) = zeroState (chshAuxWidth out) := by
  funext x
  let d := n + 1
  let p := (out.map Fin.succ).length
  let xD := x ∘ dataWire d p
  have hData : xD = (fun _ => false) ↔ xD 0 = false ∧ Fin.tail xD = (fun _ => false) := by
    constructor
    · intro he
      exact ⟨congrFun he 0, congrArg Fin.tail he⟩
    · rintro ⟨h0, hTail⟩
      funext i
      exact Fin.cases (motive := fun j => xD j = false) h0 (congrFun hTail) i
  have hX : x = (fun _ => false) ↔ xD = (fun _ => false) ∧ ∀ i : Fin p, x (reportWire d p i) = false := by
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨hD, hR⟩
      funext i
      exact Fin.addCases (motive := fun j => x j = false) (congrFun hD) hR i
  change (if ∀ i : Fin p, x (reportWire d p i) = false then
    if xD 0 then 0 else if Fin.tail xD = (fun _ => false) then 1 else 0 else (0 : ℂ)) = _
  simp only [zeroState, hX, hData]
  by_cases hp : ∀ i : Fin p, x (reportWire d p i) = false <;>
    by_cases ht : Fin.tail xD = (fun _ => false) <;> cases xD 0 <;> simp [hp, ht]

private theorem chshFreshInput_fiber {n : ℕ} (out : List (Fin n)) (ψ : QState n)
    (x : Qubits (chshAuxWidth out)) (y : Qubits n) :
    chshFreshInput out ψ (Steane.replaceBits (chshOriginalWires out) x y) =
      if (∀ i : Fin (out.map Fin.succ).length, x (reportWire (n + 1) (out.map Fin.succ).length i) = false) ∧
          x (dataWire (n + 1) (out.map Fin.succ).length 0) = false then ψ y else 0 := by
  let out' := out.map Fin.succ
  let e := chshOriginalWires out
  let data := dataWire (n + 1) out'.length
  let report := reportWire (n + 1) out'.length
  have hData : Fin.tail (Steane.replaceBits e x y ∘ data) = y := by
    funext i
    exact Steane.replaceBits_inside e x y i
  have hControl : Steane.replaceBits e x y (data 0) = x (data 0) := by
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he : i.succ = 0 := data.injective hi
    exact Fin.succ_ne_zero _ he
  have hReport (j : Fin out'.length) : Steane.replaceBits e x y (report j) = x (report j) := by
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val + 1 = n + 1 + j.val at he
    have hn := i.isLt
    omega
  unfold chshFreshInput freshReport zeroControlInput
  change (if ∀ i : Fin out'.length, Steane.replaceBits e x y (report i) = false then
    if Steane.replaceBits e x y (data 0) then 0 else ψ (Fin.tail (Steane.replaceBits e x y ∘ data)) else 0) = _
  simp only [hReport, hControl, hData]
  by_cases ha : ∀ i : Fin out'.length, x (report i) = false <;> cases hc : x (data 0) <;> simp [ha, out', report]

theorem embed_chshFreshInput {n : ℕ} (out : List (Fin n)) (c : Layered n) (w : List (Fin n))
    (m : Str) (ψ : QState n) :
    runLayered (Steane.embedCircuit (chshOriginalWires out) c)
      (loadX (w.map (chshOriginalWires out)) m (chshFreshInput out ψ)) =
        chshFreshInput out (runLayered c (loadX w m ψ)) := by
  funext x
  rw [Steane.runEmbedded_apply, NativeRoundSerializer.loadX_embedded]
  let out' := out.map Fin.succ
  let e := chshOriginalWires out
  let hBlank := (∀ i : Fin out'.length, x (reportWire (n + 1) out'.length i) = false) ∧
    x (dataWire (n + 1) out'.length 0) = false
  have hFiber : (fun y => chshFreshInput out ψ (Steane.replaceBits e x y)) = if hBlank then ψ else 0 := by
    funext y
    rw [chshFreshInput_fiber]
    split <;> rfl
  have hPoint (φ : QState n) : chshFreshInput out φ x = if hBlank then φ (x ∘ e) else 0 := by
    have h := chshFreshInput_fiber out φ x (x ∘ e)
    rwa [Steane.replaceBits_restrict] at h
  rw [hFiber, hPoint]
  by_cases h : hBlank
  · simp only [if_pos h, e]
  · simp only [if_neg h]
    exact congrFun (Steane.runLayered_zero c) _

end QSampVerif.HNTest
