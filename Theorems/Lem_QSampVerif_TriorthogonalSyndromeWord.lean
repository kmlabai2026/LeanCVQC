import Theorems.Lem_QSampVerif_AddressedCNOT
import Theorems.Lem_QSampVerif_TriorthogonalJointHonestSyndrome
import Theorems.Lem_QSampVerif_CCZRegisterPadTransport

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix

abbrev SyndromeXLabels := Fin 3 → Check
abbrev SyndromeZLabels := Fin 3 → Fin 9 → ZMod 2
abbrev SyndromeSite := (Fin 3 × Fin 14) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9))

/-- Concrete address chart for the 42 outer data, nine X-check, and 27 Z-check wires. -/
def syndromeSites : SyndromeSite ≃ Fin 78 :=
  (finProdFinEquiv.sumCongr ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def syndromeDataSite (r : Fin 3) (i : Fin 14) : Fin 78 := syndromeSites (.inl (r,i))
def syndromeXSite (r : Fin 3) (j : Fin 3) : Fin 78 := syndromeSites (.inr (.inl (r,j)))
def syndromeZSite (r : Fin 3) (j : Fin 9) : Fin 78 := syndromeSites (.inr (.inr (r,j)))

private abbrev Edge (checks : ℕ) := Fin 3 × Fin checks × Fin 14

private def checkChoices (checks : ℕ) : List (Edge checks) :=
  (List.finRange 3).product ((List.finRange checks).product (List.finRange 14))

private def checkGates {checks : ℕ} (support : Matrix (Fin checks) (Fin 14) (ZMod 2)) : List (Edge checks) :=
  (checkChoices checks).filter (fun e => decide (support e.2.1 e.2.2 = 1))

private def xGate (e : Edge 3) : Fin 2 ↪ Fin 78 :=
  useAddressPair (syndromeXSite e.1 e.2.1) (syndromeDataSite e.1 e.2.2) (fun h => by
    have he := syndromeSites.injective h
    cases he)

private def zGate (e : Edge 9) : Fin 2 ↪ Fin 78 :=
  useAddressPair (syndromeDataSite e.1 e.2.2) (syndromeZSite e.1 e.2.1) (fun h => by
    have he := syndromeSites.injective h
    cases he)

private theorem xGate_bipartite (g h : Edge 3) : xGate g 0 ≠ xGate h 1 := by
  intro hEq
  change syndromeXSite g.1 g.2.1 = syndromeDataSite h.1 h.2.2 at hEq
  have e := syndromeSites.injective hEq
  cases e

private theorem zGate_bipartite (g h : Edge 9) : zGate g 0 ≠ zGate h 1 := by
  intro hEq
  change syndromeDataSite g.1 g.2.2 = syndromeZSite h.1 h.2.1 at hEq
  have e := syndromeSites.injective hEq
  cases e

private theorem sum_list_filter {A : Type*} (l : List A) (p : A → Bool) (f : A → ZMod 2) :
    ((l.filter p).map f).sum = (l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : p a <;> simp [h, ih]

private theorem sum_list_product {A B : Type*} (xs : List A) (ys : List B) (f : A×B → ZMod 2) :
    ((xs.product ys).map f).sum = (xs.map fun x => (ys.map (fun y => f (x,y))).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (((ys.map (fun y => (x,y))) ++ xs.product ys).map f).sum = _
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_cons,List.sum_cons,ih]

private theorem sum_checkGates {checks : ℕ} (support : Matrix (Fin checks) (Fin 14) (ZMod 2))
    (f : Edge checks → ZMod 2) :
    ((checkGates support).map f).sum =
      ∑ r : Fin 3, ∑ c : Fin checks, ∑ j : Fin 14, support c j * f (r,c,j) := by
  unfold checkGates checkChoices
  rw [sum_list_filter, sum_list_product]
  simp only [sum_list_product, ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  have hb (t : ZMod 2) : t = 0 ∨ t = 1 := by decide +revert
  rcases hb (support c j) with h | h <;> simp [h]

/-- Pack the data and both physical readout families into the native circuit coordinates. -/
def syndromeBinaryWord (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) : Fin 78 → ZMod 2 :=
  fun a => match syndromeSites.symm a with
    | .inl (r,i) => p r i
    | .inr (.inl (r,j)) => x r j
    | .inr (.inr (r,j)) => z r j

private theorem syndromeBinaryWord_data (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 14) : syndromeBinaryWord p x z (syndromeDataSite r i) = p r i := by
  simp [syndromeBinaryWord,syndromeDataSite]

private theorem syndromeBinaryWord_x (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 3) : syndromeBinaryWord p x z (syndromeXSite r i) = x r i := by
  simp [syndromeBinaryWord,syndromeXSite]

private theorem syndromeBinaryWord_z (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 9) : syndromeBinaryWord p x z (syndromeZSite r i) = z r i := by
  simp [syndromeBinaryWord,syndromeZSite]

private theorem x_contribution (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 14) :
    ((checkGates xCheck).map (fun g => if syndromeDataSite r i = xGate g 1
      then syndromeBinaryWord p x z (xGate g 0) else 0)).sum = xCheckShift (x r) i := by
  rw [sum_checkGates]
  have h (s : Fin 3) (c : Fin 3) (j : Fin 14) :
      (if syndromeDataSite r i = xGate (s,c,j) 1 then syndromeBinaryWord p x z (xGate (s,c,j) 0) else 0) =
        if r = s ∧ i = j then x s c else 0 := by
    change (if syndromeDataSite r i = syndromeDataSite s j then syndromeBinaryWord p x z (syndromeXSite s c) else 0) = _
    simp [syndromeDataSite, syndromeBinaryWord_x]
  simp only [h, mul_ite, mul_zero]
  have hx (s : Fin 3) (c : Fin 3) :
      (∑ j : Fin 14, if r = s ∧ i = j then xCheck c j * x s c else 0) =
        if r = s then xCheck c i * x s c else 0 := by
    by_cases hEq : r = s <;> simp [hEq, Finset.sum_ite_eq]
  simp only [hx]
  have hOuter (s : Fin 3) :
      (∑ c : Fin 3, if r = s then xCheck c i * x s c else 0) =
      if r = s then ∑ c : Fin 3, xCheck c i * x s c else 0 := by
    split <;> simp_all
  simp only [hOuter, Finset.sum_ite_eq, Finset.mem_univ, if_true, xCheckShift]
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm _ _

private theorem z_contribution (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels)
    (r : Fin 3) (i : Fin 9) :
    ((checkGates zCheck).map (fun g => if syndromeZSite r i = zGate g 1
      then syndromeBinaryWord p x z (zGate g 0) else 0)).sum = zCheckSyndrome (p r) i := by
  rw [sum_checkGates]
  have h (s : Fin 3) (c : Fin 9) (j : Fin 14) :
      (if syndromeZSite r i = zGate (s,c,j) 1 then syndromeBinaryWord p x z (zGate (s,c,j) 0) else 0) =
        if r = s ∧ i = c then p s j else 0 := by
    change (if syndromeZSite r i = syndromeZSite s c then syndromeBinaryWord p x z (syndromeDataSite s j) else 0) = _
    simp [syndromeZSite, syndromeBinaryWord_data]
  simp only [h, mul_ite, mul_zero]
  have hz (s : Fin 3) (c : Fin 9) :
      (∑ j : Fin 14, if r = s ∧ i = c then zCheck c j * p s j else 0) =
        if r = s ∧ i = c then zCheckSyndrome (p s) c else 0 := by
    by_cases he : r = s ∧ i = c <;> simp [he,zCheckSyndrome,dotProduct]
  simp only [hz]
  have hOuter (s : Fin 3) :
      (∑ c : Fin 9, if r = s ∧ i = c then zCheckSyndrome (p s) c else 0) =
      if r = s then zCheckSyndrome (p s) i else 0 := by
    by_cases he : r = s <;> simp [he, Finset.sum_ite_eq]
  simp only [hOuter, Finset.sum_ite_eq, Finset.mem_univ, if_true]


private theorem x_pullback {Ref : Type*} (φ : Qubits 78 → Ref → ℂ)
    (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) (r : Ref) :
    runAddressedCnotLogical xGate (checkGates xCheck) φ (bitsEquiv 78 (syndromeBinaryWord p x z)) r =
      φ (bitsEquiv 78 (syndromeBinaryWord (fun i => p i + xCheckShift (x i)) x z)) r := by
  rw [addressedCnot_logical_bipartite xGate _ (fun g _ h _ => xGate_bipartite g h)]
  apply congrArg (fun a => φ (bitsEquiv 78 a) r)
  funext addr
  obtain ⟨tag,rfl⟩ := syndromeSites.surjective addr
  rcases tag with ⟨r,i⟩ | (⟨r,i⟩ | ⟨r,i⟩)
  · change syndromeBinaryWord p x z (syndromeDataSite r i) +
      ((checkGates xCheck).map (fun g => if syndromeDataSite r i = xGate g 1 then
        syndromeBinaryWord p x z (xGate g 0) else 0)).sum =
      syndromeBinaryWord (fun j => p j + xCheckShift (x j)) x z (syndromeDataSite r i)
    rw [x_contribution, syndromeBinaryWord_data, syndromeBinaryWord_data]
    rfl
  · change syndromeBinaryWord p x z (syndromeXSite r i) + _ =
      syndromeBinaryWord (fun j => p j + xCheckShift (x j)) x z (syndromeXSite r i)
    rw [syndromeBinaryWord_x, syndromeBinaryWord_x, sum_checkGates]
    simp only [xGate, useAddressPair]
    simp [syndromeXSite,syndromeDataSite]
  · change syndromeBinaryWord p x z (syndromeZSite r i) + _ =
      syndromeBinaryWord (fun j => p j + xCheckShift (x j)) x z (syndromeZSite r i)
    rw [syndromeBinaryWord_z, syndromeBinaryWord_z, sum_checkGates]
    simp only [xGate, useAddressPair]
    simp [syndromeDataSite]

private theorem z_pullback {Ref : Type*} (φ : Qubits 78 → Ref → ℂ)
    (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) (r : Ref) :
    runAddressedCnotLogical zGate (checkGates zCheck) φ (bitsEquiv 78 (syndromeBinaryWord p x z)) r =
      φ (bitsEquiv 78 (syndromeBinaryWord p x (z + fun i => zCheckSyndrome (p i)))) r := by
  rw [addressedCnot_logical_bipartite zGate _ (fun g _ h _ => zGate_bipartite g h)]
  apply congrArg (fun a => φ (bitsEquiv 78 a) r)
  funext addr
  obtain ⟨tag,rfl⟩ := syndromeSites.surjective addr
  rcases tag with ⟨r,i⟩ | (⟨r,i⟩ | ⟨r,i⟩)
  · change syndromeBinaryWord p x z (syndromeDataSite r i) + _ =
      syndromeBinaryWord p x (z + fun j => zCheckSyndrome (p j)) (syndromeDataSite r i)
    rw [syndromeBinaryWord_data, syndromeBinaryWord_data, sum_checkGates]
    simp only [zGate,useAddressPair]
    simp [syndromeDataSite,syndromeZSite]
  · change syndromeBinaryWord p x z (syndromeXSite r i) + _ =
      syndromeBinaryWord p x (z + fun j => zCheckSyndrome (p j)) (syndromeXSite r i)
    rw [syndromeBinaryWord_x, syndromeBinaryWord_x, sum_checkGates]
    simp only [zGate,useAddressPair]
    simp [syndromeZSite]
  · change syndromeBinaryWord p x z (syndromeZSite r i) +
      ((checkGates zCheck).map (fun g => if syndromeZSite r i = zGate g 1 then
        syndromeBinaryWord p x z (zGate g 0) else 0)).sum =
      syndromeBinaryWord p x (z + fun j => zCheckSyndrome (p j)) (syndromeZSite r i)
    rw [z_contribution, syndromeBinaryWord_z, syndromeBinaryWord_z]
    rfl

/-- The X-edge gates followed by the Z-edge gates are the literal syndrome CNOT network. -/
def runSyndromeCipher {Ref : Type*} {v : ℕ} (f : RegisterBasis v 78 → Ref → ℂ) :
    RegisterBasis v 78 → Ref → ℂ :=
  runAddressedCnotCipher zGate (checkGates zCheck) (runAddressedCnotCipher xGate (checkGates xCheck) f)

/-- Packet addresses of the physical sequence of syndrome CNOTs, in the
same order as the exact ciphertext semantics. -/
def syndromeCNOTWord : List (Fin 2 ↪ Fin 78) :=
  (checkGates xCheck).map xGate ++ (checkGates zCheck).map zGate

theorem runSyndromeCipher_eq_word {Ref : Type*} {v : ℕ} (f : RegisterBasis v 78 → Ref → ℂ) :
    runSyndromeCipher f = runAddressedCnotCipher id syndromeCNOTWord f := by
  simp only [runSyndromeCipher, syndromeCNOTWord, runAddressedCnotCipher,
    List.foldl_append, List.foldl_map, id_eq]

private def addressCnotPackets {v n : ℕ} (address : Fin 2 ↪ Fin n) (a : RegisterBasis v n) :
    RegisterBasis v n := Function.update a (address 1) (a (address 1) + a (address 0))

private theorem physical_pullback {G Ref : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (φ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    runAddressedCnotCipher address gates φ a r =
      φ (gates.reverse.foldl (fun x g => addressCnotPackets (address g) x) a) r := by
  induction gates generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    have h : runAddressedCnotCipher address (g::gs) φ =
        runAddressedCnotCipher address gs (physicalCNOTAt (address g) φ) := rfl
    rw [h,ih,List.reverse_cons,List.foldl_append]
    rfl

private theorem packet_slice {v n : ℕ} (g : Fin 2 ↪ Fin n) (a : RegisterBasis v n) (u : Positions v) :
    (fun j => addressCnotPackets g a j u) = addressCnotBinary g (fun j => a j u) := by
  funext j
  by_cases h : j = g 1
  · subst j
    rw [addressCnotPackets,addressCnotBinary,Function.update_self,Function.update_self]
    rfl
  · rw [addressCnotPackets,addressCnotBinary,Function.update_of_ne h,Function.update_of_ne h]

private theorem fold_packet_slice {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (a : RegisterBasis v n) (u : Positions v) :
    (fun j => gates.foldl (fun x g => addressCnotPackets (address g) x) a j u) =
      gates.foldl (fun x g => addressCnotBinary (address g) x) (fun j => a j u) := by
  induction gates generalizing a with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,ih,packet_slice]

private theorem observe_bits (p q : Fin 78 → ZMod 2)
    (h : ∀ j, (if bitsEquiv 78 p j then 1 else 0 : ℂ) = if bitsEquiv 78 q j then 1 else 0) : p = q := by
  apply (bitsEquiv 78).injective
  funext j
  specialize h j
  cases hp : bitsEquiv 78 p j <;> cases hq : bitsEquiv 78 q j <;> simp_all

private theorem binary_x_pullback (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) :
    (checkGates xCheck).reverse.foldl (fun a g => addressCnotBinary (xGate g) a) (syndromeBinaryWord p x z) =
      syndromeBinaryWord (fun i => p i + xCheckShift (x i)) x z := by
  apply observe_bits
  intro j
  let test (a : Qubits 78) (_ : Unit) : ℂ := if a j then 1 else 0
  have h := x_pullback test p x z ()
  rw [addressedCnot_logical_pullback] at h
  exact h

private theorem binary_z_pullback (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) :
    (checkGates zCheck).reverse.foldl (fun a g => addressCnotBinary (zGate g) a) (syndromeBinaryWord p x z) =
      syndromeBinaryWord p x (z + fun i => zCheckSyndrome (p i)) := by
  apply observe_bits
  intro j
  let test (a : Qubits 78) (_ : Unit) : ℂ := if a j then 1 else 0
  have h := z_pullback test p x z ()
  rw [addressedCnot_logical_pullback] at h
  exact h

/-- An arbitrary physical packet in each original syndrome location,
with the same bit ordering used by the exact 78-address circuit. -/
def syndromePacketWord {v : ℕ} (p : Fin 3 → Fin 14 → Report v)
    (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) : RegisterBasis v 78 :=
  fun j u => syndromeBinaryWord (fun r i => p r i u) (fun r c => x r c u) (fun r c => z r c u) j

private def packetZ {v : ℕ} (a : RegisterBasis v 78) : RegisterBasis v 78 :=
  (checkGates zCheck).reverse.foldl (fun a g => addressCnotPackets (zGate g) a) a

private def packetX {v : ℕ} (a : RegisterBasis v 78) : RegisterBasis v 78 :=
  (checkGates xCheck).reverse.foldl (fun a g => addressCnotPackets (xGate g) a) a

private def binaryZ (a : Fin 78 → ZMod 2) : Fin 78 → ZMod 2 :=
  (checkGates zCheck).reverse.foldl (fun a g => addressCnotBinary (zGate g) a) a

private def binaryX (a : Fin 78 → ZMod 2) : Fin 78 → ZMod 2 :=
  (checkGates xCheck).reverse.foldl (fun a g => addressCnotBinary (xGate g) a) a

private theorem packetZSlices {v : ℕ} (a : RegisterBasis v 78) (u : Positions v) :
    (fun j => packetZ a j u) = binaryZ (fun j => a j u) :=
  fold_packet_slice zGate (checkGates zCheck).reverse a u

private theorem packetXSlices {v : ℕ} (a : RegisterBasis v 78) (u : Positions v) :
    (fun j => packetX a j u) = binaryX (fun j => a j u) :=
  fold_packet_slice xGate (checkGates xCheck).reverse a u

private theorem packetPullback {v : ℕ} (p : Fin 3 → Fin 14 → Report v)
    (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) :
    packetX (packetZ (syndromePacketWord p x z)) = syndromePacketWord
      (fun j i u => p j i u + xCheckShift (fun c => x j c u) i) x
      (fun j c u => z j c u + zCheckSyndrome (fun i => p j i u) c) := by
  funext j u
  let pp (r : Fin 3) (i : Fin 14) := p r i u
  let xx (r c : Fin 3) := x r c u
  let zz (r : Fin 3) (c : Fin 9) := z r c u
  let z' := zz + fun r => zCheckSyndrome (pp r)
  have hZ : (fun j => packetZ (syndromePacketWord p x z) j u) = syndromeBinaryWord pp xx z' :=
    (packetZSlices (syndromePacketWord p x z) u).trans (binary_z_pullback pp xx zz)
  have hX := (packetXSlices (packetZ (syndromePacketWord p x z)) u).trans (congrArg binaryX hZ)
  exact congrFun (hX.trans (binary_x_pullback pp xx z')) j

/-- The actual syndrome CNOT word has the exact packetwise parity
pullback even on arbitrary physical ciphertext and arbitrary reference. -/
theorem runSyndromeCipher_packet_pullback {Ref : Type*} {v : ℕ} (φ : RegisterBasis v 78 → Ref → ℂ)
    (p : Fin 3 → Fin 14 → Report v) (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) (r : Ref) :
    runSyndromeCipher φ (syndromePacketWord p x z) r = φ (syndromePacketWord
      (fun j i u => p j i u + xCheckShift (fun c => x j c u) i) x
      (fun j c u => z j c u + zCheckSyndrome (fun i => p j i u) c)) r := by
  let a := syndromePacketWord p x z
  let f := runAddressedCnotCipher xGate (checkGates xCheck) φ
  have hz : runSyndromeCipher φ a r = f (packetZ a) r := physical_pullback zGate (checkGates zCheck) f a r
  have hx : f (packetZ a) r = φ (packetX (packetZ a)) r := physical_pullback xGate (checkGates xCheck) φ _ r
  exact hz.trans (hx.trans (congrArg (fun b => φ b r) (packetPullback p x z)))

noncomputable def runSyndromeKeys {v : ℕ} (k : RegisterKeys v 78) : RegisterKeys v 78 :=
  runAddressedCnotKeys zGate (checkGates zCheck) (runAddressedCnotKeys xGate (checkGates xCheck) k)

theorem runSyndromeKeys_eq_word {v : ℕ} (k : RegisterKeys v 78) :
    runSyndromeKeys k = runAddressedCnotKeys id syndromeCNOTWord k := by
  simp only [runSyndromeKeys, syndromeCNOTWord, runAddressedCnotKeys,
    List.foldl_append, List.foldl_map, id_eq]

private theorem addressedCipher_zeroKeys {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n) (gs : List G) :
    runAddressedCnotKeys (v := v) address gs (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : registerCNOTKeys (v := v) (address g) (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
      unfold registerCNOTKeys
      apply (selectedRegister (address g) (Pad (Positions v))).injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext ?_ rfl
      funext j
      fin_cases j <;> simp [cnotPadUpdate]
    change runAddressedCnotKeys address gs (registerCNOTKeys (address g) (fun _ => ⟨0,0⟩)) = _
    rw [h,ih]

/-- Every literal syndrome CNOT preserves the clear chart of the keys. -/
theorem runSyndromeKeys_zero (v : ℕ) : runSyndromeKeys (v := v) (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
  unfold runSyndromeKeys
  rw [addressedCipher_zeroKeys,addressedCipher_zeroKeys]

/-- An addressed physical CNOT word transports every original packet
pad with coherence on all remaining physical ports. -/
theorem addressedCipher_applyPads {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (f : RegisterBasis v n → Ref → ℂ) :
    runAddressedCnotCipher address gs (applyRegisterPads π k f) =
      applyRegisterPads π (runAddressedCnotKeys address gs k) (runAddressedCnotCipher address gs f) := by
  induction gs generalizing k f with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher address gs (physicalCNOTAt (address g) (applyRegisterPads π k f)) =
      applyRegisterPads π (runAddressedCnotKeys address gs (registerCNOTKeys (address g) k))
        (runAddressedCnotCipher address gs (physicalCNOTAt (address g) f))
    have h := funext fun a => funext fun r => physicalCNOTAt_applyRegisterPads (address g) π k f a r
    rw [h]
    exact ih (registerCNOTKeys (address g) k) (physicalCNOTAt (address g) f)

/-- Transport the exact original pad table through the syndrome CNOTs
on every physical state, including arbitrary corrupted code columns. -/
theorem runSyndromeCipher_applyRegisterPads {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (f : RegisterBasis v 78 → Ref → ℂ) :
    runSyndromeCipher (applyRegisterPads π k f) =
      applyRegisterPads π (runSyndromeKeys k) (runSyndromeCipher f) := by
  unfold runSyndromeCipher runSyndromeKeys
  rw [addressedCipher_applyPads,addressedCipher_applyPads]

noncomputable def syndromeRegisterState {Ref : Type*}
    (φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ) (a : Qubits 78) (r : Ref) : ℂ :=
  let w := (bitsEquiv 78).symm a
  φ (fun j i => w (syndromeDataSite j i)) (fun j i => w (syndromeXSite j i)) (fun j i => w (syndromeZSite j i)) r

private theorem syndrome_register_pack {Ref : Type*}
    (φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ)
    (p : OuterBlockLabels) (x : SyndromeXLabels) (z : SyndromeZLabels) (r : Ref) :
    syndromeRegisterState φ (bitsEquiv 78 (syndromeBinaryWord p x z)) r = φ p x z r := by
  unfold syndromeRegisterState
  rw [Equiv.symm_apply_apply]
  simp only [syndromeBinaryWord_data, syndromeBinaryWord_x, syndromeBinaryWord_z]

/-- The actual 78-wire authenticated CNOTs implement the source's logical
syndrome pullback, preserving an arbitrary coherent joint input. -/
theorem runSyndromeCipher_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ) :
    runSyndromeCipher (encodeRegister v 78 π k (syndromeRegisterState φ)) =
      encodeRegister v 78 π (runSyndromeKeys k) (syndromeRegisterState (threeSyndromePullback φ)) := by
  unfold runSyndromeCipher runSyndromeKeys
  rw [runAddressedCnotCipher_factor, runAddressedCnotCipher_factor]
  apply congrArg (encodeRegister v 78 π _)
  funext a r
  let w := (bitsEquiv 78).symm a
  let p := fun j i => w (syndromeDataSite j i)
  let x := fun j i => w (syndromeXSite j i)
  let z := fun j i => w (syndromeZSite j i)
  have hp : syndromeBinaryWord p x z = w := by
    funext i
    obtain ⟨tag,rfl⟩ := syndromeSites.surjective i
    rcases tag with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩)
    · exact syndromeBinaryWord_data p x z i j
    · exact syndromeBinaryWord_x p x z i j
    · exact syndromeBinaryWord_z p x z i j
  have ha : bitsEquiv 78 (syndromeBinaryWord p x z) = a :=
    (congrArg (bitsEquiv 78) hp).trans ((bitsEquiv 78).apply_symm_apply a)
  rw [← ha, z_pullback, x_pullback, syndrome_register_pack, syndrome_register_pack]
  rfl

/-- For the honest encoded data and prepared syndrome ancillas, the literal
transversal extraction changes only the exactly replayed verifier pads. -/
theorem runSyndromeCipher_honest {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (ψ : Blocks Logical → Ref → ℂ) (plusScale : ℂ) :
    let φ : OuterBlockLabels → SyndromeXLabels → SyndromeZLabels → Ref → ℂ :=
      fun p _ z r => if z = 0 then plusScale * nativeOuterEncoding ψ p r else 0
    runSyndromeCipher (encodeRegister v 78 π k (syndromeRegisterState φ)) =
      encodeRegister v 78 π (runSyndromeKeys k) (syndromeRegisterState φ) := by
  classical
  dsimp only
  rw [runSyndromeCipher_factor]
  apply congrArg (encodeRegister v 78 π (runSyndromeKeys k))
  unfold syndromeRegisterState
  funext a r
  exact threeSyndromePullback_honest ψ plusScale _ _ _ r

end QSampVerif.TriorthogonalCCZ
