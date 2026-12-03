import Theorems.Lem_QSampVerif_NativeDistillationPhysicalFeedback
import Theorems.Lem_QSampVerif_ProtocolDistillationTreePrograms

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode HonestSourceEval UnaryTupleArithmetic

private abbrev Block (v : ℕ) := 3*7^v

/-- Section 7 checks one block or an endpoint pair. Section 8 uses all
sixteen privately paired slots of the same publicly measured gadget. -/
def distillationChecks : (k : PreparationTreeKind) → Bool →
    List (Sum (Fin k.logicalWires) (Fin 2 → Fin k.logicalWires))
  | .zero,_ => [.inl ⟨0,by decide⟩]
  | .plus,_ => [.inl ⟨0,by decide⟩]
  | .hadamard,_ => [.inr id]
  | .cnotPair,secret =>
    List.ofFn fun j : Fin 16 =>
      let slot := (cnotGadgetEndpoints.symm (finProdFinEquiv (j,(0 : Fin 2)))).1
      .inr fun q => cnotGadgetEndpoints (gadgetEndpointLayout secret (slot,q))
  | .ccz,_ => []

private def distillationCheckCode {blocks : ℕ} (orientation : Fin blocks → Bool) :
    Sum (Fin blocks) (Fin 2 → Fin blocks) → Str
  | .inl j => tup [[false],tup (List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex orientation i j)]
  | .inr endpoints => tup [[true],tup (List.ofFn fun i : Fin (3*2) =>
    distillationPhysicalReportIndex orientation (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2))]

private theorem distillationCheckCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) secret, f (k.code ++ [secret]) =
      tup ((k.distillationChecks secret).map (distillationCheckCode k.distillationBlockOrientation)) := by
  let read (input : Str) :=
    let k := if input.getD 0 false then PreparationTreeKind.ccz
      else if input.getD 1 false then (if input.getD 2 false then .cnotPair else .hadamard)
      else if input.getD 2 false then .plus else .zero
    let secret := input.getD 3 false
    tup ((k.distillationChecks secret).map (distillationCheckCode k.distillationBlockOrientation))
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 4 read
  refine ⟨f,hf,?_⟩
  intro k secret
  rw [h _ (by cases k <;> simp [code])]
  cases k <;> rfl

open Classical in
/-- The actual typed acceptance condition of one ciphertext bundle.
All checked readouts are decoded after removal of the correct updated
physical masks and with the common original secret permutation. -/
noncomputable def distillationCheckAccept {blocks v : ℕ} (π : Equiv.Perm (Positions v))
    (orientation : Fin blocks → Bool) (raw : Qubits (3*(blocks*Block v)))
    (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2)
    (selection : Sum (Fin blocks) (Fin 2 → Fin blocks)) : Bool :=
  let read (i : Fin 3) (j : Fin blocks) :=
    let r := nativeDistillationBlockReport orientation raw x z i j
    r.basis.decode v π r.pad r.raw
  match selection with
  | .inl j => decide (acceptSingleDistillation fun i => read i j)
  | .inr e => decide (acceptPairDistillation fun i q => read i (e q))

private theorem checkList_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have h (w : Str) (b : Bool) : w.foldl Bool.and b = (b && w.all id) := by
    induction w generalizing b with
    | nil => simp
    | cons w ws ih => simp [ih,Bool.and_assoc]
  have he : (fun w : Str => [w.foldl Bool.and true]) = fun w => [w.all id] := by
    funext w
    simp [h]
  exact he ▸ FiniteStateReadout.polytime Bool.and (fun b => [b]) true

/-- Apply the full Section 7 check to a genuine native report word and
the same pad columns used by the next tree node. Ordinary pairs have
one check and CNOT gadget pairs check every privately paired slot. -/
theorem nativeBundleDistillationFeedback_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) (secret : Bool) {v : ℕ} (π : Equiv.Perm (Positions v))
      (raw : Qubits (3*(k.logicalWires*Block v))) (x z : Fin 4 → Fin (k.logicalWires*Block v) → ZMod 2),
      f (tup [k.code ++ [secret],distillationPhysicalReportHeader π raw x z]) =
        [((k.distillationChecks secret).map (distillationCheckAccept π k.distillationBlockOrientation raw x z)).all id] := by
  obtain ⟨index,hIndex,hi⟩ := distillationCheckCodes_polytime
  obtain ⟨verify,hVerify,hOne,hTwo⟩ := nativeDistillationPhysicalFeedback_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let args (w : Str) := tup [pair 0 (pair 1 w),pair 0 w,pair 1 (pair 1 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [pair 0 ∘ pair 1,pair 0,pair 1 ∘ pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hPair 0).comp (hPair 1)
    · exact hPair 0
    · exact (hPair 1).comp (hPair 1)
  obtain ⟨read,hRead,hr⟩ := StackMachineComposition.TupleMap.map_polytime (hVerify.comp hArgs)
  let checks (w : Str) := share (selfDelim (pair 1 w) ++ index (pair 0 w))
  have hChecks : PolyTimeComputable checks := hShare.comp
    ((StringTransducers.selfDelim_polytime.comp (hPair 1)).append (hIndex.comp (hPair 0)))
  refine ⟨fun w => [((read (checks w))).all id],checkList_polytime.comp (hRead.comp hChecks),?_⟩
  intro k secret v π raw x z
  let hdr := distillationPhysicalReportHeader π raw x z
  let token := k.code ++ [secret]
  let w := tup [token,hdr]
  let tests := k.distillationChecks secret
  let codes := tests.map (distillationCheckCode k.distillationBlockOrientation)
  have hChecks' : checks w = tup (codes.map fun c => tup [hdr,c]) := by
    change share (selfDelim (pair 1 w) ++ index (pair 0 w)) = _
    rw [show pair 0 w = token from hP 0 ![token,hdr],show pair 1 w = hdr from hP 1 ![token,hdr],hi,hs]
  have hx (selection : Sum (Fin k.logicalWires) (Fin 2 → Fin k.logicalWires)) :
      (verify ∘ args) (tup [hdr,distillationCheckCode k.distillationBlockOrientation selection]) =
        [distillationCheckAccept π k.distillationBlockOrientation raw x z selection] := by
    cases selection with
    | inl j =>
      let rows := tup (List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex k.distillationBlockOrientation i j)
      let r := tup [hdr,tup [[false],rows]]
      have h0 : pair 0 r = hdr := hP 0 ![hdr,tup [[false],rows]]
      have h1 : pair 1 r = tup [[false],rows] := hP 1 ![hdr,tup [[false],rows]]
      change verify (tup [pair 0 (pair 1 r),pair 0 r,pair 1 (pair 1 r)]) = _
      rw [h0,h1,show pair 0 (tup [[false],rows]) = [false] from hP 0 ![[false],rows],
        show pair 1 (tup [[false],rows]) = rows from hP 1 ![[false],rows]]
      exact hOne π k.distillationBlockOrientation raw x z j
    | inr e =>
      let rows := tup (List.ofFn fun i : Fin (3*2) => distillationPhysicalReportIndex k.distillationBlockOrientation
        (finProdFinEquiv.symm i).1 (e (finProdFinEquiv.symm i).2))
      let r := tup [hdr,tup [[true],rows]]
      have h0 : pair 0 r = hdr := hP 0 ![hdr,tup [[true],rows]]
      have h1 : pair 1 r = tup [[true],rows] := hP 1 ![hdr,tup [[true],rows]]
      change verify (tup [pair 0 (pair 1 r),pair 0 r,pair 1 (pair 1 r)]) = _
      rw [h0,h1,show pair 0 (tup [[true],rows]) = [true] from hP 0 ![[true],rows],
        show pair 1 (tup [[true],rows]) = rows from hP 1 ![[true],rows]]
      exact hTwo π k.distillationBlockOrientation raw x z e
  change [(read (checks w)).all id] = _
  rw [hChecks',hr,List.flatMap_map,show codes = tests.map (distillationCheckCode k.distillationBlockOrientation) from rfl,
    List.flatMap_map,List.flatMap_congr (fun selection _ => hx selection)]
  have hFlat :
      tests.flatMap (fun selection => [distillationCheckAccept π k.distillationBlockOrientation raw x z selection]) =
        tests.map (distillationCheckAccept π k.distillationBlockOrientation raw x z) := by
    simpa only [List.flatMap_map,Function.comp_def] using
      List.flatMap_singleton' (tests.map (distillationCheckAccept π k.distillationBlockOrientation raw x z))
  rw [hFlat]

end QSampVerif.PreparationTreeKind
