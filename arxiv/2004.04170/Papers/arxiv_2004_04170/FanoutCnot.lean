module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kianna Wan, "Exponentially faster
   implementations of Select(H) for fermionic Hamiltonians", arXiv:2004.04170,
   https://arxiv.org/abs/2004.04170, DOI: https://doi.org/10.22331/q-2021-01-12-380. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04170.Decompositions
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parallel CNOT Layers and Ancilla-Free Logarithmic-Depth Fanout CNOT

This module builds parallel disjoint CNOT layers (`cnotLayer`) and the ancilla-free
`O(log m)`-depth multi-target CNOT gadget (`fanoutCnotCircuit`) used in Appendices A.1–A.2 of
`arXiv:2004.04170`, achieving `0` ancillae, `0` `T`-gates, `2m - 1` CNOTs, and
`2 ⌈log₂ m⌉ + 1` Clifford layers.

## Main definitions

* `Papers.arxiv_2004_04170.PairDisjoint`, `applyCnotPairs`, `cnotLayer`: parallel disjoint CNOT
  layers and their `𝔽₂`-linear computational-basis action.
* `Papers.arxiv_2004_04170.fanoutTreeCircuit`, `fanoutCnotCircuit`: binary fanout tree and
  ancilla-free multi-target CNOT circuit on `m + 1` qubits.

## Main results

* `Papers.arxiv_2004_04170.eval_cnotLayer_ket`: exact basis-state evaluation of `cnotLayer`.
* `Papers.arxiv_2004_04170.fanoutCnotCircuit_eval_ket`: exact multi-target CNOT action.
* `Papers.arxiv_2004_04170.fanoutCnotCircuit_cliffordCount`,
  `fanoutCnotCircuit_cliffordDepth`: exact `2m - 1` CNOT count and `2 ⌈log₂ m⌉ + 1` Clifford depth.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-! ### Parallel layers of disjoint CNOT gates -/

/-- Two wire pairs `(c₁, t₁)` and `(c₂, t₂)` are completely disjoint on all four endpoints. -/
@[expose]
def PairDisjoint {N : ℕ} (p q : Fin N × Fin N) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- `PairDisjoint` is symmetric. -/
theorem PairDisjoint.symm {N : ℕ} {p q : Fin N × Fin N} (h : PairDisjoint p q) :
    PairDisjoint q p :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Apply a list of `(control, target)` CNOT pairs sequentially to a bitstring `x`. -/
def applyCnotPairs {N : ℕ} (pairs : List (Fin N × Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  pairs.foldl (fun s p ↦ Function.update s p.2 (s p.2 ^^ s p.1)) x

/-- `applyCnotPairs` on an empty list is the identity. -/
@[simp]
theorem applyCnotPairs_nil {N : ℕ} (x : Fin N → Bool) : applyCnotPairs [] x = x := by rfl

/-- `applyCnotPairs` on `p :: ps`. -/
@[simp]
theorem applyCnotPairs_cons {N : ℕ} (p : Fin N × Fin N) (ps : List (Fin N × Fin N))
    (x : Fin N → Bool) :
    applyCnotPairs (p :: ps) x = applyCnotPairs ps (Function.update x p.2 (x p.2 ^^ x p.1)) := by
  rfl

/-- `applyCnotPairs` is `𝔽₂`-linear on bitstrings. -/
theorem applyCnotPairs_linear {N : ℕ} (pairs : List (Fin N × Fin N)) (x y : Fin N → Bool) :
    applyCnotPairs pairs (fun i ↦ x i ^^ y i) =
      fun i ↦ applyCnotPairs pairs x i ^^ applyCnotPairs pairs y i := by
  induction pairs generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyCnotPairs_cons]
    have hupd : Function.update (fun i ↦ x i ^^ y i) p.2
        ((x p.2 ^^ y p.2) ^^ (x p.1 ^^ y p.1)) =
        fun i ↦ Function.update x p.2 (x p.2 ^^ x p.1) i ^^
          Function.update y p.2 (y p.2 ^^ y p.1) i := by
      funext i
      by_cases hi : i = p.2
      · subst hi
        simp only [Function.update_self]
        cases x p.2 <;> cases y p.2 <;> cases x p.1 <;> cases y p.1 <;> rfl
      · simp [hi]
    rw [hupd, ih]

/-- Any wire not appearing as a target is preserved by `applyCnotPairs`. -/
theorem applyCnotPairs_of_not_target {N : ℕ} (pairs : List (Fin N × Fin N)) (x : Fin N → Bool)
    (j : Fin N) (hj : ∀ p ∈ pairs, p.2 ≠ j) :
    applyCnotPairs pairs x j = x j := by
  induction pairs generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyCnotPairs_cons]
    rw [ih _ (fun q hq ↦ hj q (List.mem_cons_of_mem _ hq))]
    have hne : j ≠ p.2 := (hj p List.mem_cons_self).symm
    simp [hne]

/-- On a pairwise-disjoint list of CNOT pairs, every target wire `p.2` receives `x p.2 ^^ x p.1`. -/
theorem applyCnotPairs_of_mem_disjoint {N : ℕ} (pairs : List (Fin N × Fin N))
    (hdisj : pairs.Pairwise PairDisjoint) (x : Fin N → Bool)
    {p : Fin N × Fin N} (hp : p ∈ pairs) :
    applyCnotPairs pairs x p.2 = (x p.2 ^^ x p.1) := by
  induction pairs generalizing x with
  | nil => cases hp
  | cons q qs ih =>
    rw [List.pairwise_cons] at hdisj
    simp only [applyCnotPairs_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · rw [applyCnotPairs_of_not_target qs _ p.2 (fun r hr ↦ (hdisj.1 r hr).2.2.2.symm)]
      simp
    · rw [ih hdisj.2 _ hmem]
      have hqp := hdisj.1 p hmem
      have h1 : p.2 ≠ q.2 := hqp.2.2.2.symm
      have h2 : p.1 ≠ q.2 := hqp.2.2.1.symm
      simp [h1, h2]

/-- Construct a single Clifford layer from a pairwise-disjoint list of `(control, target)` CNOT
pairs. -/
def cnotLayer {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hdisj : pairs.Pairwise PairDisjoint) : Layer N where
  isTLayer := false
  gates := pairs.pmap (fun p hp ↦ PlacedElemGate.mk2 .gCNOT rfl p.1 p.2 hp) hne
  kind_ok := by
    intro g hg
    rw [List.mem_pmap] at hg
    rcases hg with ⟨p, _, rfl⟩
    rfl
  disjoint := by
    rw [List.pairwise_pmap]
    refine hdisj.imp_of_mem fun {p q} _ _ hpq _ _ ↦ ?_
    intro i j hij
    change (if i.val = 0 then p.1 else p.2) = (if j.val = 0 then q.1 else q.2) at hij
    fin_cases i <;> fin_cases j
    · exact hpq.1 hij
    · exact hpq.2.1 hij
    · exact hpq.2.2.1 hij
    · exact hpq.2.2.2 hij

/-- `cnotLayer` is a Clifford layer (`isTLayer = false`). -/
@[simp]
theorem isTLayer_cnotLayer {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint) :
    (cnotLayer pairs hne hdisj).isTLayer = false := by rfl

/-- `cnotLayer` has `T`-count `0`. -/
@[simp]
theorem tCount_cnotLayer {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint) :
    (cnotLayer pairs hne hdisj).tCount = 0 :=
  Layer.tCount_of_not_isTLayer _ (isTLayer_cnotLayer pairs hne hdisj)

/-- `cnotLayer` has Clifford-count `pairs.length`. -/
@[simp]
theorem cliffordCount_cnotLayer {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint) :
    (cnotLayer pairs hne hdisj).cliffordCount = pairs.length := by
  rw [Layer.cliffordCount_of_not_isTLayer _ (isTLayer_cnotLayer pairs hne hdisj)]
  simp [cnotLayer]

/-- Singleton-layer circuit wrapping `cnotLayer` has `T`-count `0`. -/
@[simp]
theorem tCount_cnotLayer_circuit {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint) :
    (⟨[cnotLayer pairs hne hdisj]⟩ : LayeredCircuit N).tCount = 0 := by
  rw [LayeredCircuit.tCount_singleton_layer, tCount_cnotLayer]

/-- Singleton-layer circuit wrapping `cnotLayer` has `T`-depth `0`. -/
@[simp]
theorem tDepth_cnotLayer_circuit {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint) :
    (⟨[cnotLayer pairs hne hdisj]⟩ : LayeredCircuit N).tDepth = 0 := by
  rw [LayeredCircuit.tDepth_singleton_layer, isTLayer_cnotLayer]; rfl

/-- Singleton-layer circuit wrapping `cnotLayer` has Clifford-count `pairs.length`. -/
@[simp]
theorem cliffordCount_cnotLayer_circuit {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint) :
    (⟨[cnotLayer pairs hne hdisj]⟩ : LayeredCircuit N).cliffordCount = pairs.length := by
  rw [LayeredCircuit.cliffordCount_singleton_layer, cliffordCount_cnotLayer]

/-- Singleton-layer circuit wrapping `cnotLayer` has Clifford-depth `1`. -/
@[simp]
theorem cliffordDepth_cnotLayer_circuit {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint) :
    (⟨[cnotLayer pairs hne hdisj]⟩ : LayeredCircuit N).cliffordDepth = 1 := by
  rw [LayeredCircuit.cliffordDepth_singleton_layer, isTLayer_cnotLayer]; rfl

/-- Exact computational-basis evaluation of a `cnotLayer` circuit. -/
theorem eval_cnotLayer_ket {N : ℕ} (pairs : List (Fin N × Fin N))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hdisj : pairs.Pairwise PairDisjoint)
    (x : Fin N → Bool) :
    (⟨[cnotLayer pairs hne hdisj]⟩ : LayeredCircuit N).eval (ket x) =
      ket (applyCnotPairs pairs x) := by
  have haux : ∀ (ps : List (Fin N × Fin N)) (hps : ∀ p ∈ ps, p.1 ≠ p.2) (z : Fin N → Bool),
      Circuit.eval
        ((ps.pmap (fun p hp ↦ PlacedElemGate.mk2 .gCNOT rfl p.1 p.2 hp) hps).map
          PlacedElemGate.toPlacedGate)
        (ket z) = ket (applyCnotPairs ps z) := by
    intro ps
    induction ps with
    | nil =>
      intro _ z
      simp [Circuit.eval]
    | cons p ps ih =>
      intro hps z
      simp only [List.pmap, List.map_cons, applyCnotPairs_cons]
      have hhead : Circuit.eval [(PlacedElemGate.mk2 .gCNOT rfl p.1 p.2
            (hps p List.mem_cons_self)).toPlacedGate] (ket z) =
          ket (Function.update z p.2 (z p.2 ^^ z p.1)) := by
        have h := eval_single2_cnot p.1 p.2 (hps p List.mem_cons_self) z
        rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.matrix_eq_circuit_matrix] at h
        have htc : (LayeredCircuit.single2 .gCNOT rfl p.1 p.2
            (hps p List.mem_cons_self)).toCircuit =
            [(PlacedElemGate.mk2 .gCNOT rfl p.1 p.2 (hps p List.mem_cons_self)).toPlacedGate] :=
          LayeredCircuit.toCircuit_single2 .gCNOT rfl p.1 p.2 (hps p List.mem_cons_self)
        rw [htc] at h
        exact h
      have hcons :
          (PlacedElemGate.mk2 .gCNOT rfl p.1 p.2 (hps p List.mem_cons_self)).toPlacedGate ::
            (ps.pmap (fun q hq ↦ PlacedElemGate.mk2 .gCNOT rfl q.1 q.2 hq)
              (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))).map PlacedElemGate.toPlacedGate =
          [(PlacedElemGate.mk2 .gCNOT rfl p.1 p.2 (hps p List.mem_cons_self)).toPlacedGate] ++
            (ps.pmap (fun q hq ↦ PlacedElemGate.mk2 .gCNOT rfl q.1 q.2 hq)
              (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))).map PlacedElemGate.toPlacedGate :=
        rfl
      rw [hcons, Circuit.eval_append, hhead]
      exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) _
  rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.matrix_eq_circuit_matrix,
    LayeredCircuit.toCircuit_singleton_layer, Layer.toCircuit_eq_map]
  exact haux pairs hne x

/-- Adjoint evaluation of a permutation circuit on `ket (f x)`. -/
theorem eval_dagger_ket_of_eval_ket {N : ℕ} (C : LayeredCircuit N)
    (f : (Fin N → Bool) → (Fin N → Bool))
    (hf : ∀ x, C.eval (ket x) = ket (f x)) (x : Fin N → Bool) :
    C.dagger.eval (ket (f x)) = ket x := by
  rw [← hf x, ← LayeredCircuit.eval_append, LayeredCircuit.eval_eq_unitaryEquiv,
    LayeredCircuit.matrix_append, LayeredCircuit.matrix_dagger, inv_mul_cancel]
  ext y
  simp

/-- Surjectivity of any classical map `f` implemented by a unitary circuit on basis kets. -/
theorem surjective_of_eval_ket {N : ℕ} (C : LayeredCircuit N)
    (f : (Fin N → Bool) → (Fin N → Bool))
    (hf : ∀ x, C.eval (ket x) = ket (f x)) : Function.Surjective f := by
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    have hket : ket (f x₁) = ket (f x₂) := congrArg ket h
    rw [← hf x₁, ← hf x₂] at hket
    have hkx : ket x₁ = ket x₂ := C.eval.injective hket
    have h1 := congrArg (fun ψ : Qubits N ↦ ψ.ofLp x₁) hkx
    simp only [ket_apply, ↓reduceIte] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact one_ne_zero h1
  exact Finite.injective_iff_surjective.mp hinj

/-! ### Ancilla-free `O(log m)`-depth multi-target CNOT (Appendices A.1–A.2) -/

/-- Layer `r` of the binary fanout tree on `m` wires: `CNOT(t - 2^r → t)` for
`2^r ≤ t < 2^(r+1)`. -/
def fanoutTreePairs (m r : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).filterMap fun t ↦
    if h : 2 ^ r ≤ t.val ∧ t.val < 2 ^ (r + 1) then
      some (⟨t.val - 2 ^ r, by omega⟩, t)
    else none

private lemma fanoutTreePairs_ne (m r : ℕ) : ∀ p ∈ fanoutTreePairs m r, p.1 ≠ p.2 := by
  intro p hp
  simp only [fanoutTreePairs, List.mem_filterMap] at hp
  rcases hp with ⟨t, _, ht⟩
  split_ifs at ht with h
  · injection ht with hp'
    subst hp'
    intro heq
    have hv := congrArg Fin.val heq
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    dsimp only at hv
    omega

private lemma fanoutTreePairs_disjoint (m r : ℕ) :
    (fanoutTreePairs m r).Pairwise PairDisjoint := by
  have hnd : (List.finRange m).Pairwise (· ≠ ·) := List.nodup_finRange m
  rw [fanoutTreePairs, List.pairwise_filterMap]
  refine hnd.imp fun {t₁ t₂} hne p hp q hq ↦ ?_
  split_ifs at hp with h₁
  cases hp
  split_ifs at hq with h₂
  cases hq
  have htval : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
  have hp2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
  refine ⟨?_, ?_, ?_, hne⟩
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  · intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega

/-- Binary fanout tree layer `r` on `m` wires. -/
def fanoutTreeLayer (m r : ℕ) : Layer m :=
  cnotLayer (fanoutTreePairs m r) (fanoutTreePairs_ne m r) (fanoutTreePairs_disjoint m r)

/-- Prefix of the binary fanout tree consisting of layers `0, 1, ..., d - 1`. -/
def fanoutTreePrefix (m : ℕ) : ℕ → LayeredCircuit m
  | 0 => LayeredCircuit.empty
  | d + 1 => fanoutTreePrefix m d ++ ⟨[fanoutTreeLayer m d]⟩

/-- Ancilla-free binary fanout tree circuit on `m` wires (`Nat.clog 2 m` CNOT layers). -/
def fanoutTreeCircuit (m : ℕ) : LayeredCircuit m :=
  fanoutTreePrefix m (Nat.clog 2 m)

/-- `fanoutTreePrefix` has `T`-count `0`. -/
@[simp]
theorem fanoutTreePrefix_tCount (m d : ℕ) : (fanoutTreePrefix m d).tCount = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [fanoutTreePrefix, fanoutTreeLayer, ih]

/-- `fanoutTreePrefix` has `T`-depth `0`. -/
@[simp]
theorem fanoutTreePrefix_tDepth (m d : ℕ) : (fanoutTreePrefix m d).tDepth = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [fanoutTreePrefix, fanoutTreeLayer, ih]

/-- `fanoutTreePrefix` has Clifford-depth `d`. -/
@[simp]
theorem fanoutTreePrefix_cliffordDepth (m d : ℕ) :
    (fanoutTreePrefix m d).cliffordDepth = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [fanoutTreePrefix, fanoutTreeLayer, ih]

private lemma fanoutTreePairs_length (m r : ℕ) :
    (fanoutTreePairs m r).length =
      ((Finset.univ : Finset (Fin m)).filter fun t ↦ 2 ^ r ≤ t.val ∧ t.val < 2 ^ (r + 1)).card := by
  rw [fanoutTreePairs]
  have haux : ∀ (l : List (Fin m)),
      (l.filterMap fun t ↦
        if h : 2 ^ r ≤ t.val ∧ t.val < 2 ^ (r + 1) then
          some ((⟨t.val - 2 ^ r, by omega⟩ : Fin m), t)
        else none).length =
      (l.filter fun t ↦ decide (2 ^ r ≤ t.val ∧ t.val < 2 ^ (r + 1))).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      by_cases h : 2 ^ r ≤ a.val ∧ a.val < 2 ^ (r + 1)
      · simp [h, ih]
      · simp [h, ih]
  rw [haux]
  have hcard : ((Finset.univ : Finset (Fin m)).filter fun t ↦
      2 ^ r ≤ t.val ∧ t.val < 2 ^ (r + 1)).card =
      ((List.finRange m).filter fun t ↦ decide (2 ^ r ≤ t.val ∧ t.val < 2 ^ (r + 1))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1; ext t; simp
  exact hcard.symm

/-- `fanoutTreePrefix m d` has Clifford-count equal to the number of wires `1 ≤ t < 2^d`. -/
theorem fanoutTreePrefix_cliffordCount (m d : ℕ) :
    (fanoutTreePrefix m d).cliffordCount =
      ((Finset.univ : Finset (Fin m)).filter fun t ↦ 1 ≤ t.val ∧ t.val < 2 ^ d).card := by
  induction d with
  | zero =>
    have h0 : ((Finset.univ : Finset (Fin m)).filter fun t ↦ 1 ≤ t.val ∧ t.val < 1) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    simp only [fanoutTreePrefix, LayeredCircuit.cliffordCount_empty, pow_zero, h0,
      Finset.card_empty]
  | succ d ih =>
    simp only [fanoutTreePrefix, LayeredCircuit.cliffordCount_append, ih, fanoutTreeLayer,
      cliffordCount_cnotLayer_circuit, fanoutTreePairs_length]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have hlt : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · rw [Finset.disjoint_filter]
      intro t _ h1 h2; omega

/-- `fanoutTreeCircuit m` has Clifford-count `m - 1`. -/
theorem fanoutTreeCircuit_cliffordCount (m : ℕ) :
    (fanoutTreeCircuit m).cliffordCount = m - 1 := by
  rw [fanoutTreeCircuit, fanoutTreePrefix_cliffordCount]
  have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) m
  cases m with
  | zero => simp
  | succ k =>
    have hfilt : ((Finset.univ : Finset (Fin (k + 1))).filter
        fun t ↦ 1 ≤ t.val ∧ t.val < 2 ^ Nat.clog 2 (k + 1)) =
        (Finset.univ : Finset (Fin (k + 1))).erase 0 := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro h h0; rw [h0] at h; simp at h
      · intro h
        have hpos : 0 < t.val := Nat.pos_of_ne_zero fun hv ↦ h (Fin.ext hv)
        exact ⟨hpos, lt_of_lt_of_le t.isLt hle⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private def fanoutTreeMap (m : ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | 0, x => x
  | d + 1, x => applyCnotPairs (fanoutTreePairs m d) (fanoutTreeMap m d x)

private lemma fanoutTreePrefix_eval_ket (m d : ℕ) (x : Fin m → Bool) :
    (fanoutTreePrefix m d).eval (ket x) = ket (fanoutTreeMap m d x) := by
  induction d with
  | zero => simp [fanoutTreePrefix, fanoutTreeMap]
  | succ d ih =>
    rw [fanoutTreePrefix, LayeredCircuit.eval_append, ih, fanoutTreeLayer, eval_cnotLayer_ket]
    rfl

private lemma fanoutTreeMap_linear (m d : ℕ) (x y : Fin m → Bool) :
    fanoutTreeMap m d (fun i ↦ x i ^^ y i) =
      fun i ↦ fanoutTreeMap m d x i ^^ fanoutTreeMap m d y i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [fanoutTreeMap, ih]
    exact applyCnotPairs_linear _ _ _

private lemma fanoutTreeMap_e0 (m d : ℕ) :
    fanoutTreeMap m d (fun i : Fin m ↦ decide (i.val = 0)) =
      fun i : Fin m ↦ decide (i.val < 2 ^ d) := by
  induction d with
  | zero =>
    funext i; simp [fanoutTreeMap]
  | succ d ih =>
    simp only [fanoutTreeMap, ih]
    funext i
    by_cases hband : 2 ^ d ≤ i.val ∧ i.val < 2 ^ (d + 1)
    · have hmem : (⟨i.val - 2 ^ d, by omega⟩, i) ∈ fanoutTreePairs m d := by
        simp only [fanoutTreePairs, List.mem_filterMap]
        exact ⟨i, List.mem_finRange i, by simp [hband]⟩
      rw [applyCnotPairs_of_mem_disjoint _ (fanoutTreePairs_disjoint m d) _ hmem]
      have h1 : ¬i.val < 2 ^ d := by omega
      have hp2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, Nat.mul_two]
      have h2 : i.val - 2 ^ d < 2 ^ d := by omega
      simp [h1, h2, hband.2]
    · rw [applyCnotPairs_of_not_target]
      · by_cases hlt : i.val < 2 ^ d
        · have hlt' : i.val < 2 ^ (d + 1) :=
            lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
          simp [hlt, hlt']
        · have hge : ¬i.val < 2 ^ (d + 1) := by omega
          simp [hlt, hge]
      · intro p hp
        simp only [fanoutTreePairs, List.mem_filterMap] at hp
        rcases hp with ⟨t, _, ht⟩
        split_ifs at ht with h
        · injection ht with hp'
          subst hp'
          intro heq
          subst heq
          exact hband h

private def succEmb (m : ℕ) : Fin m ↪ Fin (m + 1) :=
  ⟨Fin.succ, Fin.succ_injective m⟩

/-- Ancilla-free `O(log m)`-depth multi-target CNOT circuit on `m + 1` qubits: wire `0` is the
control and wires `1, ..., m` are the `m` targets (Appendices A.1–A.2). -/
def fanoutCnotCircuit : (m : ℕ) → LayeredCircuit (m + 1)
  | 0 => LayeredCircuit.empty
  | k + 1 =>
    (fanoutTreeCircuit (k + 1)).dagger.mapWires (succEmb (k + 1)) ++
      LayeredCircuit.single2 .gCNOT rfl 0 1 Fin.zero_ne_one ++
      (fanoutTreeCircuit (k + 1)).mapWires (succEmb (k + 1))

/-- `fanoutCnotCircuit m` uses zero `T` gates. -/
@[simp]
theorem fanoutCnotCircuit_tCount (m : ℕ) : (fanoutCnotCircuit m).tCount = 0 := by
  cases m with
  | zero => rfl
  | succ k => simp [fanoutCnotCircuit, fanoutTreeCircuit]

/-- `fanoutCnotCircuit m` has `T`-depth `0`. -/
@[simp]
theorem fanoutCnotCircuit_tDepth (m : ℕ) : (fanoutCnotCircuit m).tDepth = 0 := by
  cases m with
  | zero => rfl
  | succ k => simp [fanoutCnotCircuit, fanoutTreeCircuit]

/-- `fanoutCnotCircuit m` uses `2m - 1` CNOT gates for `m ≥ 1` (and `0` for `m = 0`). -/
theorem fanoutCnotCircuit_cliffordCount (m : ℕ) :
    (fanoutCnotCircuit m).cliffordCount = if m = 0 then 0 else 2 * m - 1 := by
  cases m with
  | zero => rfl
  | succ k =>
    simp only [fanoutCnotCircuit, LayeredCircuit.cliffordCount_append,
      LayeredCircuit.cliffordCount_mapWires, LayeredCircuit.cliffordCount_dagger,
      fanoutTreeCircuit_cliffordCount, cliffordCount_single2, ElemGate.isT_gCNOT,
      Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero]
    omega

/-- `fanoutCnotCircuit m` has Clifford-depth `2 ⌈log₂ m⌉ + 1` for `m ≥ 1` (and `0` for `m = 0`). -/
theorem fanoutCnotCircuit_cliffordDepth (m : ℕ) :
    (fanoutCnotCircuit m).cliffordDepth = if m = 0 then 0 else 2 * Nat.clog 2 m + 1 := by
  cases m with
  | zero => rfl
  | succ k =>
    simp only [fanoutCnotCircuit, LayeredCircuit.cliffordDepth_append,
      LayeredCircuit.cliffordDepth_mapWires, LayeredCircuit.cliffordDepth_dagger,
      fanoutTreeCircuit, fanoutTreePrefix_cliffordDepth, cliffordDepth_single2, ElemGate.isT_gCNOT,
      Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero]
    omega

private lemma eval_mapWires_succEmb_ket {m : ℕ} (C : LayeredCircuit m)
    (f : (Fin m → Bool) → (Fin m → Bool))
    (hf : ∀ z, C.eval (ket z) = ket (f z)) (x : Fin (m + 1) → Bool) :
    (C.mapWires (succEmb m)).eval (ket x) =
      ket (Fin.cons (x 0) (f (fun i ↦ x i.succ))) := by
  ext y
  rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, ket_apply]
  have hmat : C.matrix.1 (y ∘ succEmb m) (x ∘ succEmb m) =
      if y ∘ succEmb m = f (x ∘ succEmb m) then 1 else 0 := by
    have h := congrArg (fun ψ : Qubits m ↦ ψ.ofLp (y ∘ succEmb m)) (hf (x ∘ succEmb m))
    rw [LayeredCircuit.eval_ket_apply, ket_apply] at h
    exact h
  rw [hmat]
  have hiff : (AgreeOff (succEmb m) y x ∧ y ∘ succEmb m = f (x ∘ succEmb m)) ↔
      y = Fin.cons (x 0) (f (fun i ↦ x i.succ)) := by
    constructor
    · intro ⟨h1, h2⟩
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have h0 : y 0 = x 0 := h1 0 fun i hi ↦ Fin.succ_ne_zero i hi
        simp [h0]
      · exact congrFun h2 i
    · intro h
      subst h
      refine ⟨fun j ↦ ?_, funext fun i ↦ by simp [succEmb]; rfl⟩
      refine Fin.cases (fun _ ↦ by simp) (fun i hj ↦ ?_) j
      exact absurd (show succEmb m i = i.succ from rfl) (hj i)
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Exact action of `fanoutCnotCircuit m`: XORs control wire `0` into all `m` target wires
`1, ..., m` using zero ancilla qubits. -/
theorem fanoutCnotCircuit_eval_ket (m : ℕ) (x : Fin (m + 1) → Bool) :
    (fanoutCnotCircuit m).eval (ket x) =
      ket (fun j ↦ if j.val = 0 then x j else x j ^^ x 0) := by
  cases m with
  | zero =>
    simp only [fanoutCnotCircuit, LayeredCircuit.eval_empty]
    congr 1; funext j; rw [Fin.eq_zero j]; simp
  | succ k =>
    let L := fanoutTreeMap (k + 1) (Nat.clog 2 (k + 1))
    have hL_eval : ∀ z, (fanoutTreeCircuit (k + 1)).eval (ket z) = ket (L z) :=
      fanoutTreePrefix_eval_ket (k + 1) (Nat.clog 2 (k + 1))
    have hL_lin : ∀ a b, L (fun i ↦ a i ^^ b i) = fun i ↦ L a i ^^ L b i :=
      fanoutTreeMap_linear (k + 1) (Nat.clog 2 (k + 1))
    have hL_e0 : L (fun i : Fin (k + 1) ↦ decide (i.val = 0)) = fun _ ↦ true := by
      rw [show L (fun i : Fin (k + 1) ↦ decide (i.val = 0)) =
          fun i : Fin (k + 1) ↦ decide (i.val < 2 ^ Nat.clog 2 (k + 1)) from
        fanoutTreeMap_e0 (k + 1) (Nat.clog 2 (k + 1))]
      funext i
      have hlt : i.val < 2 ^ Nat.clog 2 (k + 1) :=
        lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by omega) (k + 1))
      simp [hlt]
    have hsurj : Function.Surjective L :=
      surjective_of_eval_ket (fanoutTreeCircuit (k + 1)) L hL_eval
    obtain ⟨u, hu⟩ := hsurj (fun i : Fin (k + 1) ↦ x i.succ)
    have hdag : ((fanoutTreeCircuit (k + 1)).dagger.mapWires (succEmb (k + 1))).eval (ket x) =
        ket (Fin.cons (x 0) u) := by
      have hx_eq : x = Fin.cons (x 0) (L u) := by
        funext j; refine Fin.cases (by simp) (fun i ↦ by simp [hu]) j
      have hfwd : ((fanoutTreeCircuit (k + 1)).mapWires (succEmb (k + 1))).eval
          (ket (Fin.cons (x 0) u)) = ket x := by
        rw [eval_mapWires_succEmb_ket _ L hL_eval]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hx_eq]
      rw [LayeredCircuit.mapWires_dagger]
      rw [← hfwd, ← LayeredCircuit.eval_append, LayeredCircuit.eval_eq_unitaryEquiv,
        LayeredCircuit.matrix_append, LayeredCircuit.matrix_dagger, inv_mul_cancel]
      ext y; simp
    simp only [fanoutCnotCircuit, LayeredCircuit.eval_append]
    rw [hdag, eval_single2_cnot, eval_mapWires_succEmb_ket _ L hL_eval]
    congr 1
    let v : Fin (k + 2) → Bool := Fin.cons (x 0) u
    have hstep : (fun i : Fin (k + 1) ↦
        (Function.update v 1 (v 1 ^^ v 0)) i.succ) =
        fun i : Fin (k + 1) ↦
          u i ^^ (if x 0 then decide (i.val = 0) else false) := by
      funext i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp [v]
      · have hne : i'.succ.succ ≠ (1 : Fin (k + 2)) := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        simp [v, hne]
    change Fin.cons (α := fun _ ↦ Bool) (Function.update v 1 (v 1 ^^ v 0) 0)
        (L fun i ↦ (Function.update v 1 (v 1 ^^ v 0)) i.succ) = _
    rw [hstep, hL_lin, hu]
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [v]
    · simp only [Fin.cons_succ, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      cases hx0 : x 0
      · have hL0 : L (fun _ ↦ false) = fun _ ↦ false := by
          have h := hL_lin (fun _ ↦ false) (fun _ ↦ false)
          funext t
          have ht := congrFun h t
          simp only [Bool.false_xor] at ht
          cases hval : L (fun _ ↦ false) t <;> simp [hval] at ht ⊢
        simp [hL0]
      · simp only [↓reduceIte, hL_e0]

end Papers.arxiv_2004_04170
