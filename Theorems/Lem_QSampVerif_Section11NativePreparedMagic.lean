import Theorems.Lem_QSampVerif_NativeCCZTreeSupply

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms TriorthogonalCCZ
open scoped Classical

private abbrev Cipher (v n : ℕ) (Ref : Type*) := RegisterBasis v n → Ref → ℂ

/-- Prepare all circuit-assigned CCZ resources and feed the actual retained
ciphertexts into the literal evaluation, using the resulting verifier keys. -/
noncomputable def HonestCircuitResources.runTreeSupplied {Ref : Type*} {v n d : ℕ}
    {gs : List (RealInstr n)} (P : HonestCircuitResources v n gs) (π : Equiv.Perm (Positions v))
    (trees : CCZGateSlots (HonestCCZTree v d) gs) (prepared : CCZGateSlots (HonestCCZTreeReports v d) gs)
    (e : CCZGateSlots (HonestCCZTreeDiscarded v d) gs) (raw : InstructionRecords v gs)
    (k : RegisterKeys v n) (f : Cipher v n Ref) : Option (RegisterKeys v n × Cipher v n Ref) :=
  match loadNativeMagicTrees π P trees prepared e with
  | none => none
  | some supplied => supplied.1.runSupplied π supplied.2 raw k f

/-- The exact joint decoded mass with the circuit's magic states prepared
by (and physically consumed from) their own specified iterative trees. -/
noncomputable def HonestCircuitResources.treeSuppliedDecodedMass {Ref : Type*} {v n d : ℕ}
    {gs : List (RealInstr n)} (P : HonestCircuitResources v n gs) (π : Equiv.Perm (Positions v))
    (trees : CCZGateSlots (HonestCCZTree v d) gs) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (b : Qubits n) (t : Ref) : ℝ :=
  ∑ prepared, ∑ env, ∑ raw,
    (P.runTreeSupplied π trees prepared env raw k (encodeRegister v n π k ψ)).elim 0 (fun out =>
      ∑ readout, if decodeRegisterZ v n π out.1 readout = some b then ‖out.2 readout t‖ ^ 2 else 0)

private theorem readout_scale {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (b : Qubits n) (t : Ref) (c : ℂ) (out : Option (RegisterKeys v n × Cipher v n Ref)) :
    (out.map (fun p => (p.1,c • p.2))).elim 0 (fun p =>
      ∑ readout, if decodeRegisterZ v n π p.1 readout = some b then ‖p.2 readout t‖ ^ 2 else 0) =
      ‖c‖ ^ 2 * (out.elim 0 (fun p =>
        ∑ readout, if decodeRegisterZ v n π p.1 readout = some b then ‖p.2 readout t‖ ^ 2 else 0)) := by
  cases out with
  | none => simp
  | some p =>
    simp only [Option.map_some,Option.elim_some,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp [*, mul_pow]

private theorem decodedMass_sum_elim {Ref : Type*} {v n : ℕ} {π : Equiv.Perm (Positions v)}
    {gs : List (RealInstr n)} (P : HonestAuthenticatedSchedule v n Ref π gs) (k : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (b : Qubits n) (t : Ref) :
    (∑ raw, (P.runPhysical raw k (encodeRegister v n π k ψ)).elim 0 (fun p =>
      ∑ readout, if decodeRegisterZ v n π p.1 readout = some b then ‖p.2 readout t‖ ^ 2 else 0)) =
        P.decodedMass k ψ b t := by
  unfold HonestAuthenticatedSchedule.decodedMass
  apply Finset.sum_congr rfl
  intro raw _
  cases P.runPhysical raw k (encodeRegister v n π k ψ) <;> rfl

/-- The full honest native evaluator, starting with its actual tree-prepared
CCZ supply, reproduces the ideal logical output weight at all original report
histories summed together. -/
theorem HonestCircuitResources.treeSuppliedDecodedMass_eq {Ref : Type*} {v n d : ℕ}
    {gs : List (RealInstr n)} (P : HonestCircuitResources v n gs) (π : Equiv.Perm (Positions v))
    (trees : CCZGateSlots (HonestCCZTree v d) gs) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (b : Qubits n) (t : Ref) :
    P.treeSuppliedDecodedMass π trees k ψ b t = ‖(gs.foldl (fun φ g => logicalInstruction g φ) ψ) b t‖ ^ 2 := by
  let target := ‖(gs.foldl (fun φ g => logicalInstruction g φ) ψ) b t‖ ^ 2
  let f := encodeRegister v n π k ψ
  let readout (p : RegisterKeys v n × Cipher v n Ref) :=
    ∑ x, if decodeRegisterZ v n π p.1 x = some b then ‖p.2 x t‖ ^ 2 else 0
  have h (prepared : CCZGateSlots (HonestCCZTreeReports v d) gs) :
      (∑ e, ∑ raw, (P.runTreeSupplied π trees prepared e raw k f).elim 0 readout) =
        nativeMagicTraceWeight (loadNativeMagicTrace π P trees prepared) * target := by
    have hCert := loadNativeMagicTrees_factor π P trees prepared
    cases ht : loadNativeMagicTrace π P trees prepared with
    | none =>
      rw [ht] at hCert
      simp only [HonestCircuitResources.runTreeSupplied, hCert, nativeMagicTraceWeight,
        Option.elim_none, Finset.sum_const_zero, zero_mul]
    | some p =>
      rw [ht] at hCert
      obtain ⟨env,hWeight,hLoad⟩ := hCert
      let c := nativeMagicWeight gs p.2
      have hEach (e : CCZGateSlots (HonestCCZTreeDiscarded v d) gs) :
          (∑ raw, (P.runTreeSupplied π trees prepared e raw k f).elim 0 readout) =
            ‖c * env e‖ ^ 2 * target := by
        obtain ⟨w,hw,hLoaded⟩ := hLoad e
        have hRaw (raw : InstructionRecords v gs) :
            P.runTreeSupplied π trees prepared e raw k f =
              ((p.1.schedule π).runPhysical raw k f).map (fun out => (out.1,(c * env e) • out.2)) := by
          unfold HonestCircuitResources.runTreeSupplied
          rw [hLoaded]
          have hScale := p.1.runSupplied_scale π w raw k 1 f
          simpa only [one_smul, one_mul, hw] using hScale
        simp only [hRaw, readout, readout_scale π b t, ← Finset.mul_sum]
        change ‖c * env e‖ ^ 2 *
          (∑ raw, ((p.1.schedule π).runPhysical raw k (encodeRegister v n π k ψ)).elim 0
            (fun o => ∑ x, if decodeRegisterZ v n π o.1 x = some b then ‖o.2 x t‖ ^ 2 else 0)) = _
        rw [decodedMass_sum_elim, HonestAuthenticatedSchedule.decodedMass_eq]
      rw [Finset.sum_congr rfl (fun e _ => hEach e)]
      simp only [nativeMagicTraceWeight, Option.elim_some, norm_mul, mul_pow, ← Finset.sum_mul,
        ← Finset.mul_sum, hWeight, mul_one, c]
  change (∑ prepared, ∑ e, ∑ raw, (P.runTreeSupplied π trees prepared e raw k f).elim 0 readout) = target
  rw [Finset.sum_congr rfl (fun prepared _ => h prepared), ← Finset.sum_mul, loadNativeMagicTrace_totalWeight, one_mul]

end QSampVerif.TrapCode

namespace QSampVerif

open QAlgorithms TrapCode TriorthogonalCCZ

/-- The native encoded evaluator fed by the actual iterative magic-preparation
circuits has the real target Born law after initializing from the selected
ordinary distillation bank. -/
theorem Section11ResourceBank.honest_prepared_magic_target {v zeros gadgets rows d : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    {gs : List (RealInstr rows)} (supply : HonestCircuitResources v rows gs)
    (trees : CCZGateSlots (HonestCCZTree v d) gs) (b : Qubits rows) :
    supply.treeSuppliedDecodedMass (splitTrapPermutation B.π) trees (B.initialRegisterKeys assign)
      (fun x (_ : Unit) => zeroState rows x) b () = (RealInstr.run gs (fun _ => false) b) ^ 2 := by
  rw [HonestCircuitResources.treeSuppliedDecodedMass_eq]
  calc
    _ = (supply.schedule (splitTrapPermutation B.π)).decodedMass (B.initialRegisterKeys assign)
      (fun x (_ : Unit) => zeroState rows x) b () := (HonestAuthenticatedSchedule.decodedMass_eq _ _ _ _ _).symm
    _ = _ := B.honest_native_decoded_target assign supply b

end QSampVerif
