import Theorems.Lem_QSampVerif_CCZOneBadSyndromeHandoff
import Theorems.Lem_QSampVerif_CCZNativeTerminalPad
import Theorems.Lem_QSampVerif_CCZPacketBankLayout

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Kronecker Classical

private abbrev N := 14*10
private abbrev LP (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DP (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

abbrev SyndromeRetiredBank (v : ℕ) := Fin 14 × Fin 6 → Report v

private def syndromeDataAddresses : (Fin 14 × Fin 3) ≃ Fin 42 :=
  (Equiv.prodComm (Fin 14) (Fin 3)).trans finProdFinEquiv

/-- Place the retained invocation-major packets at their original
row-major syndrome positions. Keep all 84 retired packets and the
reference as spectators of the syndrome circuit. -/
def nativeUseLayerSyndromeBankEquiv {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerRegister v split tr N Ref ≃ RegisterBasis v 42 × (SyndromeRetiredBank v × Ref) :=
  (nativeUseLayerTerminalBankEquiv v split tr Ref).trans
    ((Equiv.arrowCongr syndromeDataAddresses (Equiv.refl (Report v))).prodCongr (Equiv.refl _))

theorem nativeUseLayerSyndromeBankEquiv_data {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) :
    (nativeUseLayerSyndromeBankEquiv v split tr x).1 = nativeUseLayerSyndromeData v split tr x := rfl

theorem nativeUseLayerSyndromeBankEquiv_retired {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) (i : Fin 14) (k : Fin 6) :
    (nativeUseLayerSyndromeBankEquiv v split tr x).2.1 (i,k) =
      (nativeUseLayerTerminalEquiv v split tr Ref x).1.2 i k := rfl

theorem nativeUseLayerSyndromeBankEquiv_ref {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr N Ref) :
    (nativeUseLayerSyndromeBankEquiv v split tr x).2.2 = x.2 := rfl

/-- The actual original live terminal pads in the literal input
ordering of the syndrome extractor. -/
def nativeUseLayerSyndromeKeys (v : ℕ) (p : LP v) : RegisterKeys v 42 :=
  fun j => let i := syndromeDataAddresses.symm j; padComponents (Positions v) (p i.1 i.2)

theorem nativeUseLayerSyndromeKeys_coordinate (v : ℕ) (p : LP v) (i : Fin 14) (r : Fin 3) :
    nativeUseLayerSyndromeKeys v p (transversalAddress i r) = padComponents (Positions v) (p i r) := by
  change padComponents (Positions v) (p (syndromeDataAddresses.symm (syndromeDataAddresses (i,r))).1
    (syndromeDataAddresses.symm (syndromeDataAddresses (i,r))).2) = _
  rw [Equiv.symm_apply_apply]

/-- Original private terminal key retention commutes exactly with the
native syndrome address chart, including phases and reference entries. -/
theorem nativeUseLayerTerminalPadMatrix_syndromeBank {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (l : LP v) (d : DP v) :
    let E := nativeUseLayerSyndromeBankEquiv (Ref := Ref) v split tr
    (nativeUseLayerTerminalPadMatrix v split tr π l d).submatrix E.symm E.symm =
      packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) ⊗ₖ
        (packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ (1 : Matrix Ref Ref ℂ)) := by
  dsimp only
  let E := nativeUseLayerTerminalBankEquiv v split tr Ref
  let S := (Equiv.arrowCongr syndromeDataAddresses (Equiv.refl (Report v))).prodCongr (Equiv.refl (SyndromeRetiredBank v × Ref))
  let A := packetBankPadMatrix π (fun i : Fin 14 × Fin 3 => padComponents (Positions v) (l i.1 i.2))
  let B := packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ (1 : Matrix Ref Ref ℂ)
  change ((A ⊗ₖ B).submatrix E E).submatrix (E.trans S).symm (E.trans S).symm = _
  rw [Matrix.submatrix_submatrix]
  have h : E ∘ (E.trans S).symm = S.symm := by
    funext z
    simp only [Function.comp_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rw [h]
  ext x y
  change A (x.1 ∘ syndromeDataAddresses) (y.1 ∘ syndromeDataAddresses) * B x.2 y.2 =
    packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) x.1 y.1 * B x.2 y.2
  have hh := packetBankPadMatrix_relabel syndromeDataAddresses.symm π
    (fun i : Fin 14 × Fin 3 => padComponents (Positions v) (l i.1 i.2))
  exact congrArg (· * B x.2 y.2) (congrFun (congrFun hh x.1) y.1)

end QSampVerif.CCZInjection
