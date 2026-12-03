import Theorems.Lem_QSampVerif_GadgetMeasuredPad
import Theorems.Lem_QSampVerif_GadgetTerminalLowerCNOT

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev Word (w : ℕ) := Fin w → ZMod 2
private abbrev Key (w : ℕ) := Word w × Word w
private abbrev Copies (w : ℕ) := Fin 4 → Word w
private abbrev Reports (w : ℕ) := Fin 3 → Word w
private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- Decode the whole tree of actual reports with the original leaf keys, in the
same order as the Clifford updates used by the honesty experiment. -/
def decodeTreeGadgetReports {w : ℕ} :
    (h : ℕ) → ConsumedPads w h → Equiv.Perm (TreeReports w h)
  | 0, _ => Equiv.refl _
  | h + 1, k =>
    (Equiv.piCongrRight fun j : Fin 4 => decodeTreeGadgetReports h (k.1 j)).prodCongr
      (decodeGadgetReport k.2)

/-- Execute every honest padded physical round and check its actual decoded
reports before using the surviving ciphertext in the parent round. -/
noncomputable def honestPaddedGadgetTree {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) : (h : ℕ) → LeafPads w h → TreeReports w h → Word w → ℂ
  | 0, k, _ => wordPadMatrix k *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH
  | h + 1, k, r =>
    let p := gadgetPublicPattern layout targetH
    let live := fun j : Fin 4 => (distillationTreePadEquiv p h (k j)).1
    let seed := fun x : Copies w => ∏ j, honestPaddedGadgetTree layout secret targetH h (k j) (r.1 j) (x j)
    acceptedGadgetPadded layout secret targetH live seed r.2

private theorem acceptedGadgetPadded_smul {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (k : Fin 4 → Key w) (c : ℂ) (seed : Copies w → ℂ) (r : Reports w) :
    acceptedGadgetPadded layout secret targetH k (c • seed) r =
      c • acceptedGadgetPadded layout secret targetH k seed r := by
  classical
  unfold acceptedGadgetPadded
  dsimp only
  split
  · funext u
    have h : (c • seed) ∘ mixedControlBackward (publicFrameSplit (gadgetPublicPattern layout targetH)) =
        c • (seed ∘ mixedControlBackward (publicFrameSplit (gadgetPublicPattern layout targetH))) := rfl
    rw [h, Matrix.mulVec_smul]
    rfl
  · simp

/-- Product of independently scaled, padded child columns at the original
four-copy addresses. -/
theorem product_pad {w : ℕ} (children : Fin 4 → Word w → ℂ) (k : Fin 4 → Key w) (c : Fin 4 → ℂ) :
    (fun x : Copies w => ∏ j : Fin 4, (c j • (wordPadMatrix (k j) *ᵥ children j)) (x j)) =
      (∏ j, c j) • pauliCopies (fun j => (k j).1) (fun j => (k j).2) (fun x => ∏ j, children j (x j)) := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply, pauliCopies, Pi.add_apply,
    Finset.prod_mul_distrib]

private theorem noMeasuredPaulis_apply {w : ℕ} (ψ : Copies w → ℂ) :
    pauliCopies (noMeasuredPaulis w).x (noMeasuredPaulis w).z ψ = ψ := by
  funext x
  simp [noMeasuredPaulis, pauliCopies]

set_option maxHeartbeats 1250000 in
/-- Pointwise, for every original leaf key and every original raw report, the
accepted physical branch is its honest decoded counterpart with the exact
updated ciphertext key and one scalar phase of modulus one. -/
theorem honestPaddedGadgetTree_factor {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (h : ℕ) (k : LeafPads w h) (r : TreeReports w h) :
    let p := gadgetPublicPattern layout targetH
    let keys := distillationTreePadEquiv p h k
    let d := decodeTreeGadgetReports h keys.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧
      honestPaddedGadgetTree layout secret targetH h k r =
        c • (wordPadMatrix keys.1 *ᵥ rawGadgetTreeRoot layout secret targetH (honestTree w h) d) := by
  dsimp only
  let p := gadgetPublicPattern layout targetH
  induction h with
  | zero =>
    refine ⟨1,norm_one,?_⟩
    rw [one_smul]
    rfl
  | succ h ih =>
    let keys := fun j : Fin 4 => distillationTreePadEquiv p h (k j)
    let live := fun j : Fin 4 => (keys j).1
    let updated := distillationMixedKeySplit p live
    let d := fun j : Fin 4 => decodeTreeGadgetReports h (keys j).2 (r.1 j)
    let dr := decodeGadgetReport updated.2 r.2
    let children := fun j : Fin 4 => rawGadgetTreeRoot layout secret targetH (honestTree w h) (d j)
    let seed := fun x : Copies w => ∏ j : Fin 4, children j (x j)
    choose c hc he using (fun j : Fin 4 => ih (k j) (r.1 j))
    have hin : (fun x : Copies w => ∏ j : Fin 4, honestPaddedGadgetTree layout secret targetH h (k j) (r.1 j) (x j)) =
        (∏ j, c j) • pauliCopies (fun j => (live j).1) (fun j => (live j).2) seed := by
      calc
        _ = (fun x : Copies w => ∏ j : Fin 4, (c j • (wordPadMatrix (live j) *ᵥ children j)) (x j)) := by
          funext x
          exact Finset.prod_congr rfl fun j _ => congrFun (he j) (x j)
        _ = _ := product_pad children live c
    obtain ⟨a, ha, hA⟩ := acceptedGadgetPadded_factor layout secret targetH live seed r.2
    refine ⟨(∏ j, c j) * a, by simp only [norm_mul,norm_prod,hc,ha,Finset.prod_const_one,mul_one], ?_⟩
    have hk : (distillationTreePadEquiv (gadgetPublicPattern layout targetH) (h+1) k).1 = updated.1 := rfl
    have hr : decodeTreeGadgetReports (h+1)
        (distillationTreePadEquiv (gadgetPublicPattern layout targetH) (h+1) k).2 r =
        ((d,dr) : TreeReports w (h+1)) := rfl
    rw [honestPaddedGadgetTree, hk, hr]
    rw [hin, acceptedGadgetPadded_smul, hA, smul_smul]
    dsimp only [honestTree, rawGadgetTreeRoot]
    rw [noMeasuredPaulis_apply]
    have hChildren : (fun x : Copies w => ∏ j : Fin 4,
      framedGadgetTree layout secret targetH (honestTree w h) (d j) (x j)) = seed := by
      simp_rw [← rawGadgetTreeRoot_honest_eq_framed]
      rfl
    rw [hChildren]

theorem wordPad_weight {w : ℕ} (k : Key w) (ψ : Word w → ℂ) :
    vectorWeight (wordPadMatrix k *ᵥ ψ) = vectorWeight ψ := by
  unfold vectorWeight
  have hSign (b : ZMod 2) : ‖PauliBinary.sign b‖ = 1 := by
    obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b <;> simp [h]
  simp only [wordPadMatrix_apply, norm_mul, hSign, one_mul]
  exact Equiv.sum_comp (Equiv.addRight k.1) (fun x => ‖ψ x‖ ^ 2)

/-- Honest Section 8 distillation with arbitrary original leaf pads. It accepts
with probability one and its accepted output is exactly the trap ciphertext
under the root key computed by the protocol. -/
theorem honestPaddedGadgetTree_output {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool)
    (h : ℕ) (k : LeafPads w h) :
    let p := gadgetPublicPattern layout targetH
    let keys := distillationTreePadEquiv p h k
    let out := honestPaddedGadgetTree layout secret targetH h k
    let target := wordPadMatrix keys.1 *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH
    (∑ r : TreeReports w h, vectorWeight (out r)) = 1 ∧
      ∀ u y, (∑ r : TreeReports w h, out r u * star (out r y)) = target u * star (target y) := by
  dsimp only
  let p := gadgetPublicPattern layout targetH
  let keys := distillationTreePadEquiv p h k
  let d := decodeTreeGadgetReports h keys.2
  let raw := rawGadgetTreeRoot layout secret targetH (honestTree w h)
  let out := honestPaddedGadgetTree layout secret targetH h k
  obtain ⟨hm,hd⟩ := honestGadgetTree_physical layout secret targetH h
  choose c hc he using (fun r : TreeReports w h => honestPaddedGadgetTree_factor layout secret targetH h k r)
  have hFactor (r : TreeReports w h) :
      out r = c r • (wordPadMatrix keys.1 *ᵥ raw (d r)) := he r
  refine ⟨?_, fun u y => ?_⟩
  · have hWeight (r : TreeReports w h) : vectorWeight (out r) = vectorWeight (raw (d r)) := by
      rw [hFactor]
      change (∑ x, ‖(c r • (wordPadMatrix keys.1 *ᵥ raw (d r))) x‖ ^ 2) = _
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
      exact wordPad_weight _ _
    calc
      _ = (∑ r, vectorWeight (raw (d r))) := Finset.sum_congr rfl (fun r _ => hWeight r)
      _ = 1 := (Equiv.sum_comp d (fun r => vectorWeight (raw r))).trans hm
  · let u' := u + keys.1.1
    let y' := y + keys.1.1
    let α := PauliBinary.sign (keys.1.2 ⬝ᵥ u')
    let β := PauliBinary.sign (keys.1.2 ⬝ᵥ y')
    have hDyad (r : TreeReports w h) :
        out r u * star (out r y) = (raw (d r) u' * star (raw (d r) y')) * (α * star β) := by
      rw [hFactor]
      simp only [Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply, star_mul]
      have hz : c r * star (c r) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
        norm_num
      calc
        _ = (c r * star (c r)) * ((raw (d r) u' * star (raw (d r) y')) * (α * star β)) := by
          dsimp only [α, β, u', y']
          ac_rfl
        _ = _ := by rw [hz, one_mul]
    calc
      _ = ∑ r, (raw (d r) u' * star (raw (d r) y')) * (α * star β) :=
        Finset.sum_congr rfl fun r _ => hDyad r
      _ = (∑ r, raw r u' * star (raw r y')) * (α * star β) := by
        rw [← Finset.sum_mul, Equiv.sum_comp d (fun r => raw r u' * star (raw r y'))]
      _ = _ := by
        have ht := hd u' y'
        change (∑ r, raw r u' * star (raw r y')) = _ at ht
        rw [ht]
        simp only [wordPadMatrix_apply, star_mul]
        ac_rfl

/-- Honest controlled-CNOT gadget distillation, including the exact simultaneous
terminal gate and corresponding update to the retained ciphertext key. -/
theorem honestPaddedGadgetTree_terminalCNOT {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret : Bool)
    (ctrl tgt : Fin m) (hDistinct : ctrl ≠ tgt) (h : ℕ) (k : LeafPads w h) :
    let p := gadgetPublicPattern layout false
    let key := (distillationTreePadEquiv p h k).1
    let L := gadgetTerminalLowerCNOT layout ctrl tgt hDistinct
    let out := fun r => honestPaddedGadgetTree layout secret false h k r ∘ L.pullback
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret false ∘ L.pullback
    let target := wordPadMatrix (L.padUpdate key) *ᵥ ideal
    (∑ r : TreeReports w h, vectorWeight (out r)) = 1 ∧
      ∀ u y, (∑ r : TreeReports w h, out r u * star (out r y)) = target u * star (target y) := by
  dsimp only
  let L := gadgetTerminalLowerCNOT layout ctrl tgt hDistinct
  let key := (distillationTreePadEquiv (gadgetPublicPattern layout false) h k).1
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret false
  obtain ⟨hm, hd⟩ := honestPaddedGadgetTree_output layout secret false h k
  refine ⟨?_, fun u y => ?_⟩
  · exact (Finset.sum_congr rfl (fun r _ => L.weight_pullback (honestPaddedGadgetTree layout secret false h k r))).trans hm
  · rw [← L.wordPad key ideal]
    exact hd (L.pullback u) (L.pullback y)

end QSampVerif.Distillation
