import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZ

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private def targetCCZClearWorkSplit (v : ℕ) :
    RegisterBasis v 6 ≃ RegisterBasis v 3 × RegisterBasis v 3 :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl (Report v))).trans
    (Equiv.sumArrowEquivProdArrow _ _ (Report v))

private theorem targetCCZClearWorkSplit_at (v : ℕ) (x : RegisterBasis v 6) :
    targetCCZClearWorkSplit v x = (x ∘ Fin.castAdd 3,x ∘ Fin.natAdd 3) := rfl

/-- The normalized original magic column changes no mass in the bare
input, even with arbitrary coherent live and retired amplitudes. -/
theorem targetClearLoadedCCZBare_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (i : ℕ) (op : Fin 3 ↪ Fin (Width lam C)) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    nativePlainMass (targetClearLoadedCCZBare i op ψ) = nativePlainMass ψ := by
  let W := targetCCZClearWorkSplit v
  let focus := selectedRegister op (Report v)
  let B := NativeUseBareRegister v 0 (TargetGateCCZCoreReference v lam C R i op)
  let low : RegisterBasis v (nativeUseLowerCount (0 : Fin 11)) := fun _ => 0
  let E : B ≃ RegisterBasis v 3 × TargetGateLivePast v lam C R i :=
    { toFun := fun x => ((W x.1).1,focus.symm ((W x.1).2,x.2.2.1),x.2.2.2)
      invFun := fun x => (W.symm (x.1,(focus x.2.1).1),low,(focus x.2.1).2,x.2.2)
      left_inv := by
        rintro ⟨w,l,r,s⟩
        simp only [Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]
        have hl : low = l := by
          funext p
          exact p.elim0
        rw [hl]
      right_inv := by
        rintro ⟨magic,live,past⟩
        simp only [Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply] }
  let magic := authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)
  let tensor (x : RegisterBasis v 3 × TargetGateLivePast v lam C R i) := magic x.1 * ψ x.2
  have h : targetClearLoadedCCZBare i op ψ = tensor ∘ E := by
    funext x
    change magic (x.1 ∘ Fin.castAdd 3) * ψ (focus.symm (x.1 ∘ Fin.natAdd 3,x.2.2.1),x.2.2.2) =
      magic (W x.1).1 * ψ (focus.symm ((W x.1).2,x.2.2.1),x.2.2.2)
    rw [show W x.1 = _ from targetCCZClearWorkSplit_at v x.1]
  rw [h,nativePlainMass_comp_equiv]
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [tensor,norm_mul,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
  change nativePlainMass magic * nativePlainMass ψ = nativePlainMass ψ
  rw [show nativePlainMass magic = 1 from authenticatedMagicColumn_weight _ _,one_mul]

end QSampVerif
