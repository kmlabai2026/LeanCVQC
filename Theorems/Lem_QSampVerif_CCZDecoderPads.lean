import Theorems.Lem_QSampVerif_CCZDecoderHistory
import Theorems.Lem_QSampVerif_TrapCodeLowWeight

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode
open scoped Matrix Classical

private def decodePacketPadsInverse {ι : Type*} (p : Fin 14 → Pad ι) : Fin 14 → Pad ι :=
  fun j => ⟨fun k => (packetColumn (fun i => (p i).x) k ᵥ* encoderMatrix) j,
    fun k => (decoderMatrix *ᵥ packetColumn (fun i => (p i).z) k) j⟩

private theorem pad_eq {ι : Type*} {p q : Pad ι} (hx : p.x = q.x) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  cases hx
  cases hz
  rfl

/-- The transversal CNOT decoder preserves the independent uniform keys on every
data packet, before the prescribed Hadamard consumptions. -/
def decodePacketPadsEquiv (ι : Type*) : Equiv.Perm (Fin 14 → Pad ι) where
  toFun := decodePacketPads
  invFun := decodePacketPadsInverse
  left_inv p := by
    funext j
    apply pad_eq <;> funext k
    · change ((packetColumn (fun i => (p i).x) k ᵥ* decoderMatrix) ᵥ* encoderMatrix) j = _
      rw [Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one]
      rfl
    · change (decoderMatrix *ᵥ (encoderMatrix *ᵥ packetColumn (fun i => (p i).z) k)) j = _
      rw [Matrix.mulVec_mulVec, decoder_mul_encoder, Matrix.one_mulVec]
      rfl
  right_inv p := by
    funext j
    apply pad_eq <;> funext k
    · change ((packetColumn (fun i => (p i).x) k ᵥ* encoderMatrix) ᵥ* decoderMatrix) j = _
      rw [Matrix.vecMul_vecMul, encoder_mul_decoder, Matrix.vecMul_one]
      rfl
    · change (encoderMatrix *ᵥ (decoderMatrix *ᵥ packetColumn (fun i => (p i).z) k)) j = _
      rw [Matrix.mulVec_mulVec, encoder_mul_decoder, Matrix.one_mulVec]
      rfl

/-- The source's eleven data endpoints are pairwise disjoint and have definite slots
in the live key table. -/
def decoderHadamardWire : Fin 11 ↪ Fin 3 × Fin 14 :=
  ⟨fun i => decoderHadamards.get i, fun _ _ h => (List.Nodup.get_inj_iff decoderHadamards_nodup).mp h⟩

private noncomputable def swapEndpointPads {A B K : Type*} (site : A ↪ B) :
    Equiv.Perm ((B → K) × (A → K)) := by
  let swap : (B → K) × (A → K) → (B → K) × (A → K) :=
    fun p => (fun b => if h : ∃ i, site i = b then p.2 (Classical.choose h) else p.1 b,
      fun i => p.1 (site i))
  refine (show Function.Involutive swap from ?_).toPerm
  intro p
  apply Prod.ext
  · funext b
    change (if h : ∃ i, site i = b then p.1 (site (Classical.choose h))
      else (if h : ∃ i, site i = b then p.2 (Classical.choose h) else p.1 b)) = p.1 b
    by_cases h : ∃ i, site i = b
    · rw [dif_pos h, Classical.choose_spec h]
    · rw [dif_neg h, dif_neg h]
  · funext i
    change (if h : ∃ a, site a = site i then p.2 (Classical.choose h) else p.1 (site i)) = p.2 i
    have h : ∃ a, site a = site i := ⟨i, rfl⟩
    rw [dif_pos h, site.injective (Classical.choose_spec h)]

private theorem swapEndpointPads_at {A B K : Type*} (site : A ↪ B)
    (data : B → K) (fresh : A → K) (i : A) :
    (swapEndpointPads site (data, fresh)).1 (site i) = fresh i := by
  unfold swapEndpointPads
  dsimp only [Function.Involutive.coe_toPerm]
  have h : ∃ j, site j = site i := ⟨i, rfl⟩
  rw [dif_pos h, site.injective (Classical.choose_spec h)]

/-- A fixed decoded Bell record translates the fresh endpoint pad by an independent
logical Pauli mask. -/
def absorbLogicalFrameEquiv {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (x z : Bool) :
    Equiv.Perm (Pad (Fin 3 × ι)) :=
  Function.Involutive.toPerm (fun p => absorbLogicalFrame π p x z) (by
    intro p
    have h (a : BinaryWord (Fin 3 × ι)) : a + a = 0 :=
      funext fun i => (show ∀ b : ZMod 2, b + b = 0 by decide) (a i)
    cases p
    simp [absorbLogicalFrame, add_assoc, h])

private def packetTableCurry (ι : Type*) : ((Fin 3 × Fin 14) → Pad ι) ≃ (Fin 3 → Fin 14 → Pad ι) where
  toFun p r i := p (r,i)
  invFun p ri := p ri.1 ri.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Joint bijection from the incoming data pads and fresh output endpoint pads to
the final live pad table and the eleven consumed incoming pads, pointwise in the
decoded Bell transcript. Pads of the first gadget endpoints are untouched by this map. -/
noncomputable def decoderKeyTableEquiv {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → Bool × Bool) :
    Equiv.Perm (((Fin 3 × Fin 14) → Pad (Fin 3 × ι)) × (Fin 11 → Pad (Fin 3 × ι))) := by
  let D := packetTableCurry (Fin 3 × ι)
  let D' := (D.trans (Equiv.piCongrRight (fun _ : Fin 3 => decodePacketPadsEquiv (Fin 3 × ι)))).trans D.symm
  let E := Equiv.piCongrRight (fun i : Fin 11 => absorbLogicalFrameEquiv π (t i).1 (t i).2)
  exact (D'.prodCongr E).trans (swapEndpointPads decoderHadamardWire)

/-- Each fresh H endpoint goes into exactly its public table position, and the displaced
packet pad is consumed. -/
theorem decoderKeyTableEquiv_atHadamard {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → Bool × Bool) (data : (Fin 3 × Fin 14) → Pad (Fin 3 × ι))
    (fresh : Fin 11 → Pad (Fin 3 × ι)) (i : Fin 11) :
    (decoderKeyTableEquiv π t (data, fresh)).1 (decoderHadamardWire i) =
      absorbLogicalFrame π (fresh i) (t i).1 (t i).2 ∧
    (decoderKeyTableEquiv π t (data, fresh)).2 i =
      decodePacketPads (fun j => data ((decoderHadamardWire i).1, j)) (decoderHadamardWire i).2 := by
  constructor
  · unfold decoderKeyTableEquiv
    rw [Equiv.trans_apply]
    exact swapEndpointPads_at decoderHadamardWire _ _ i
  · rfl

end QSampVerif.TriorthogonalCCZ
