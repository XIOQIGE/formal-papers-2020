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

public import Papers.arxiv_2004_04170.JordanWigner
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General `k`-Spin-Orbital Fermionic Hamiltonians and LCU `Select(H)`

This module formalizes second-quantized Hermitian even-degree `k`-spin-orbital fermionic
Hamiltonians, proves the Section 2.3 CAR-based nonnegative LCU reduction onto canonical
Pauli-string unitaries, and defines the LCU `selectUnitary` operator (Eq. (1)) with the Section 2
basis-state equivalence criterion.

## Main definitions

* `Papers.arxiv_2004_04170.FermionOp`, `FermionMonomial`, `FermionicHamiltonian`:
  second-quantized `k`-spin-orbital fermionic Hamiltonians.
* `Papers.arxiv_2004_04170.CanonicalFermionicPauliTerm`: canonical Section 2.3 Pauli-string term.
* `Papers.arxiv_2004_04170.selectUnitary`: the multiply-controlled LCU `Select(H)` unitary.

## Main results

* `Papers.arxiv_2004_04170.fermionicHamiltonian_lcu_decomp`: nonnegative LCU decomposition for
  arbitrary Hermitian even-degree `k`-spin-orbital fermionic Hamiltonians.
* `Papers.arxiv_2004_04170.eq_selectUnitary_of_eval_basis`: Section 2 basis-state criterion.
-/

public section

namespace Papers.arxiv_2004_04170

open Cslib.Quantum Matrix Finset

/-- A single second-quantized fermionic creation or annihilation operator on `n` spin-orbitals. -/
inductive FermionOp (n : ℕ) : Type
  | create (p : Fin n)
  | annihilate (p : Fin n)
  deriving DecidableEq, Repr

/-- The spin-orbital index of a fermionic operator. -/
def FermionOp.site {n : ℕ} : FermionOp n → Fin n
  | .create p => p
  | .annihilate p => p

/-- `FermionOp.site` on a creation operator. -/
theorem FermionOp.site_create {n : ℕ} (p : Fin n) : (FermionOp.create p).site = p := by rfl

/-- `FermionOp.site` on an annihilation operator. -/
theorem FermionOp.site_annihilate {n : ℕ} (p : Fin n) : (FermionOp.annihilate p).site = p := by rfl

/-- Jordan–Wigner matrix of a single fermionic operator. -/
noncomputable def FermionOp.toMatrix {n : ℕ} :
    FermionOp n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | .create p => jwCreate n p
  | .annihilate p => jwAnnihilate n p

/-- `FermionOp.toMatrix` on a creation operator. -/
theorem FermionOp.toMatrix_create {n : ℕ} (p : Fin n) :
    (FermionOp.create p).toMatrix = jwCreate n p := by rfl

/-- `FermionOp.toMatrix` on an annihilation operator. -/
theorem FermionOp.toMatrix_annihilate {n : ℕ} (p : Fin n) :
    (FermionOp.annihilate p).toMatrix = jwAnnihilate n p := by rfl

/-- A product (monomial) of fermionic creation and annihilation operators. -/
abbrev FermionMonomial (n : ℕ) := List (FermionOp n)

/-- Set of distinct spin-orbitals appearing in a fermionic monomial. -/
def FermionMonomial.sites {n : ℕ} (m : FermionMonomial n) : Finset (Fin n) :=
  (m.map FermionOp.site).toFinset

/-- Explicit formula for `FermionMonomial.sites`. -/
theorem FermionMonomial.sites_eq {n : ℕ} (m : FermionMonomial n) :
    m.sites = (m.map FermionOp.site).toFinset := by rfl

/-- Jordan–Wigner matrix of a fermionic monomial (product of its operator matrices). -/
noncomputable def FermionMonomial.toMatrix {n : ℕ} :
    FermionMonomial n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | o :: os => o.toMatrix * FermionMonomial.toMatrix os

/-- `FermionMonomial.toMatrix` on the empty monomial. -/
theorem FermionMonomial.toMatrix_nil {n : ℕ} :
    FermionMonomial.toMatrix ([] : FermionMonomial n) = 1 := by rfl

/-- `FermionMonomial.toMatrix` on a cons monomial. -/
theorem FermionMonomial.toMatrix_cons {n : ℕ} (o : FermionOp n) (os : FermionMonomial n) :
    FermionMonomial.toMatrix (o :: os) = o.toMatrix * FermionMonomial.toMatrix os := by rfl

/-- A second-quantized Hermitian even-degree fermionic Hamiltonian on `n` spin-orbitals in which
each term involves at most `k` distinct spin-orbitals (Section 1 & Section 2.3). -/
structure FermionicHamiltonian (n k : ℕ) where
  /-- Finite list of `(coefficient, monomial)` terms. -/
  terms : List (ℂ × FermionMonomial n)
  /-- Every term has even fermionic degree (Footnote 6 / Section 2.3). -/
  even_degree : ∀ t ∈ terms, t.2.length % 2 = 0
  /-- Every term involves at most `k` distinct spin-orbitals. -/
  max_sites : ∀ t ∈ terms, t.2.sites.card ≤ k
  /-- The Jordan–Wigner matrix of the Hamiltonian is Hermitian. -/
  hermitian : star ((terms.map fun t ↦ t.1 • t.2.toMatrix).sum) =
    (terms.map fun t ↦ t.1 • t.2.toMatrix).sum

/-- Jordan–Wigner matrix of a `FermionicHamiltonian`. -/
noncomputable def FermionicHamiltonian.toMatrix {n k : ℕ} (H : FermionicHamiltonian n k) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (H.terms.map fun t ↦ t.1 • t.2.toMatrix).sum

/-- Explicit sum formula for `FermionicHamiltonian.toMatrix`. -/
theorem FermionicHamiltonian.toMatrix_eq {n k : ℕ} (H : FermionicHamiltonian n k) :
    H.toMatrix = (H.terms.map fun t ↦ t.1 • t.2.toMatrix).sum := by rfl

/-- Canonical Section 2.3 Pauli-string term:
`(-1)^sgn · (∏_{m < r} (P_{2m})_{p_{2m}} Z⃗_{p_{2m}, p_{2m+1}} (P_{2m+1})_{p_{2m+1}}) ·`
`(∏_{u < w} Z_{t_u})` with `2r + w ≤ k` and strictly ordered interaction endpoints
`p_{2m} < p_{2m+1}`. -/
structure CanonicalFermionicPauliTerm (n k : ℕ) where
  /-- Overall sign bit (`false` for `+1`, `true` for `-1`). -/
  sgn : Bool
  /-- Number of interaction pairs `r` (`2r ≤ k`). -/
  r : ℕ
  /-- Number of additional number-operator `Z` factors `w`. -/
  w : ℕ
  /-- Total spin-orbital budget `2r + w ≤ k`. -/
  budget : 2 * r + w ≤ k
  /-- Endpoints `(p_{2m}, p_{2m+1})` of each interaction pair (`p_{2m} < p_{2m+1}`). -/
  intPairs : Fin r → Fin n × Fin n
  /-- Strictly ordered pair endpoints. -/
  intPairs_lt : ∀ m, (intPairs m).1 < (intPairs m).2
  /-- Strictly increasing across consecutive interaction pairs (non-overlapping intervals). -/
  intPairs_chain : ∀ (m₁ m₂ : Fin r), m₁ < m₂ → (intPairs m₁).2 < (intPairs m₂).1
  /-- Pauli labels `(false ↦ X, true ↦ Y)` at the left and right endpoints of each pair. -/
  intPaulis : Fin r → Bool × Bool
  /-- Spin-orbital sites of the `w` additional `Z` operators. -/
  zSites : Fin w → Fin n

/-- The Pauli string `Fin n → Pauli1` determined by a `CanonicalFermionicPauliTerm`. -/
noncomputable def CanonicalFermionicPauliTerm.pauliString {n k : ℕ}
    (T : CanonicalFermionicPauliTerm n k) (j : Fin n) : Pauli1 :=
  let base : Pauli1 :=
    if hL : ∃ m : Fin T.r, (T.intPairs m).1 = j then
      if (T.intPaulis hL.choose).1 then .Y else .X
    else if hR : ∃ m : Fin T.r, (T.intPairs m).2 = j then
      if (T.intPaulis hR.choose).2 then .Y else .X
    else if ∃ m : Fin T.r, (T.intPairs m).1 < j ∧ j < (T.intPairs m).2 then
      .Z
    else .I
  let zParity : Bool :=
    ((Finset.univ : Finset (Fin T.w)).filter fun u ↦ T.zSites u = j).card % 2 == 1
  if zParity then base.mul .Z else base

/-- Open-interval `Z`-string unitary `Z⃗_{p,q} = ∏_{p < j < q} Z_j`. -/
noncomputable def zStringGate (n : ℕ) (p q : Fin n) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨zStringMat n p q, by
    rw [Matrix.mem_unitaryGroup_iff, star_zStringMat, zStringMat_mul_self]⟩

/-- Underlying matrix of `zStringGate n p q`. -/
@[simp]
theorem zStringGate_val (n : ℕ) (p q : Fin n) : (zStringGate n p q).1 = zStringMat n p q := by rfl

/-- Unitary operator
`(-1)^sgn · (∏_u Z_{t_u}) · (∏_m (P_{2m})_{p_{2m}} Z⃗_{p_{2m},p_{2m+1}} (P_{2m+1})_{p_{2m+1}})`
of a `CanonicalFermionicPauliTerm` (matching Eq. (15) / `\eqref{hi}` circuit order: interaction
operators act first, followed by number-operator `Z` gates and the overall sign). -/
noncomputable def CanonicalFermionicPauliTerm.toUnitary {n k : ℕ}
    (T : CanonicalFermionicPauliTerm n k) : unitaryGroup (Fin n → Bool) ℂ :=
  let signU : unitaryGroup (Fin n → Bool) ℂ :=
    ⟨(if T.sgn then (-1 : ℂ) else 1) • (1 : Matrix _ _ ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      cases T.sgn <;> simp⟩
  let intProd : unitaryGroup (Fin n → Bool) ℂ :=
    ((List.finRange T.r).map fun m ↦
      let p := (T.intPairs m).1
      let q := (T.intPairs m).2
      let U1 := if (T.intPaulis m).1 then pauliYGate n p else pauliXGate n p
      let U2 := if (T.intPaulis m).2 then pauliYGate n q else pauliXGate n q
      U1 * zStringGate n p q * U2).prod
  let zProd : unitaryGroup (Fin n → Bool) ℂ :=
    ((List.finRange T.w).map fun u ↦ pauliZGate n (T.zSites u)).prod
  signU * zProd * intProd

/-- Product factorization of `CanonicalFermionicPauliTerm.toUnitary`. -/
theorem CanonicalFermionicPauliTerm.toUnitary_eq {n k : ℕ}
    (T : CanonicalFermionicPauliTerm n k) :
    T.toUnitary =
      (⟨(if T.sgn then (-1 : ℂ) else 1) • (1 : Matrix _ _ ℂ), by
        rw [Matrix.mem_unitaryGroup_iff]; cases T.sgn <;> simp⟩ :
        unitaryGroup (Fin n → Bool) ℂ) *
      ((List.finRange T.w).map fun u ↦ pauliZGate n (T.zSites u)).prod *
      ((List.finRange T.r).map fun m ↦
        (if (T.intPaulis m).1 then pauliYGate n (T.intPairs m).1
          else pauliXGate n (T.intPairs m).1) *
        zStringGate n (T.intPairs m).1 (T.intPairs m).2 *
        (if (T.intPaulis m).2 then pauliYGate n (T.intPairs m).2
          else pauliXGate n (T.intPairs m).2)).prod := by
  rfl

private lemma prod_neg_one_ite_eq_rangeXor {n : ℕ} (z : Fin n → Bool) {a b : ℕ} (hab : a ≤ b) :
    (∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b),
      if z j then (-1 : ℂ) else 1) =
      if rangeXor z a b then (-1 : ℂ) else 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear hab
  induction k with
  | zero =>
    have hempty : (Finset.univ : Finset (Fin n)).filter
        (fun j : Fin n ↦ a ≤ j.val ∧ j.val < a + 0) = ∅ := by ext j; simp
    rw [hempty, Finset.prod_empty, Nat.add_zero, rangeXor_self]
    rfl
  | succ k ih =>
    rw [show a + (k + 1) = (a + k).succ by omega]
    rw [rangeXor_split z (Nat.le_add_right a k) (Nat.le_succ _), rangeXor_succ]
    by_cases hlt : a + k < n
    · rw [dite_eq_left hlt]
      let w : Fin n := ⟨a + k, hlt⟩
      have hset : (Finset.univ : Finset (Fin n)).filter
            (fun j : Fin n ↦ a ≤ j.val ∧ j.val < (a + k).succ) =
          insert w ((Finset.univ : Finset (Fin n)).filter
            (fun j : Fin n ↦ a ≤ j.val ∧ j.val < a + k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w]
        constructor
        · intro ⟨h1, h2⟩
          by_cases heq : j.val = a + k
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
          · exact ⟨h1, by omega⟩
      have hnm : w ∉ (Finset.univ : Finset (Fin n)).filter
          (fun j : Fin n ↦ a ≤ j.val ∧ j.val < a + k) := by
        simp [w]
      rw [hset, Finset.prod_insert hnm, ih]
      cases rangeXor z a (a + k) <;> cases z w <;> norm_num
    · rw [dite_eq_right hlt, Bool.xor_false]
      have hset : (Finset.univ : Finset (Fin n)).filter
            (fun j : Fin n ↦ a ≤ j.val ∧ j.val < (a + k).succ) =
          (Finset.univ : Finset (Fin n)).filter
            (fun j : Fin n ↦ a ≤ j.val ∧ j.val < a + k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := j.isLt; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hset, ih]

private def jwOpPauli {n : ℕ} (p : Fin n) (isY : Bool) : Fin n → Pauli1 :=
  fun j ↦ if j < p then .Z else if j = p then (if isY then .Y else .X) else .I

private lemma jwOpPauli_mat {n : ℕ} (p : Fin n) (isY : Bool) :
    pauliStringMat (jwOpPauli p isY) =
      zPrefixMat n p.val * (if isY then pauliYMat n p else pauliXMat n p) := by
  ext y x
  rw [pauliStringMat_apply, Matrix.mul_apply]
  have hzpref : (∑ z : Fin n → Bool, zPrefixMat n p.val y z *
      (if isY then pauliYMat n p else pauliXMat n p) z x) =
      (if rangeXor y 0 p.val then (-1 : ℂ) else 1) *
        (if isY then pauliYMat n p else pauliXMat n p) y x := by
    simp only [zPrefixMat_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hzpref]
  have hfactor : (∏ j : Fin n, (jwOpPauli p isY j).toGate.1 (fun _ ↦ y j) (fun _ ↦ x j)) =
      (∏ j ∈ (Finset.univ : Finset (Fin n)).filter (· < p),
        Gate.pauliZ.1 (fun _ ↦ y j) (fun _ ↦ x j)) *
      ((if isY then pauliY else Gate.not).1 (fun _ ↦ y p) (fun _ ↦ x p)) *
      (∏ j ∈ (Finset.univ : Finset (Fin n)).filter (p < ·),
        (1 : Gate 1).1 (fun _ ↦ y j) (fun _ ↦ x j)) := by
    have huniv : (Finset.univ : Finset (Fin n)) =
        ((Finset.univ.filter (· < p)) ∪ {p}) ∪ (Finset.univ.filter (p < ·)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy j p with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hd1 : Disjoint (Finset.univ.filter (· < p)) {p} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hd2 : Disjoint ((Finset.univ.filter (· < p)) ∪ {p}) (Finset.univ.filter (p < ·)) := by
      rw [Finset.disjoint_union_left]
      constructor
      · rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl j)
      · rw [Finset.disjoint_singleton_left]; simp
    conv_lhs => rw [huniv]
    rw [Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [jwOpPauli, hj]
      · simp only [jwOpPauli, lt_irrefl, ↓reduceIte]
        cases isY <;> rfl
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have h1 : ¬j < p := not_lt_of_gt hj
      have h2 : j ≠ p := ne_of_gt hj
      simp [jwOpPauli, h1, h2]
  rw [hfactor]
  by_cases hagree : ∀ j : Fin n, j ≠ p → y j = x j
  · have hlt : (∏ j ∈ (Finset.univ : Finset (Fin n)).filter (· < p),
        Gate.pauliZ.1 (fun _ ↦ y j) (fun _ ↦ x j)) =
        if rangeXor y 0 p.val then (-1 : ℂ) else 1 := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)).filter (· < p),
          Gate.pauliZ.1 (fun _ ↦ y j) (fun _ ↦ x j) = if y j then (-1 : ℂ) else 1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have heq := hagree j (ne_of_lt hj)
        rw [Gate.pauliZ_apply, heq]; simp
      rw [Finset.prod_congr rfl hterm]
      have hset : (Finset.univ : Finset (Fin n)).filter (· < p) =
          (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ 0 ≤ j.val ∧ j.val < p.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
      rw [hset]
      exact prod_neg_one_ite_eq_rangeXor y (Nat.zero_le p.val)
    have hgt : (∏ j ∈ (Finset.univ : Finset (Fin n)).filter (p < ·),
        (1 : Gate 1).1 (fun _ ↦ y j) (fun _ ↦ x j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have heq := hagree j (ne_of_gt hj)
      rw [heq]; simp
    rw [hlt, hgt, mul_one]
    congr 1
    have hupd : y = Function.update x p (!x p) ↔ y p = !x p := by
      constructor
      · intro h; simp [h]
      · intro h; funext j; by_cases hj : j = p
        · subst hj; simp [h]
        · simp [hj, hagree j hj]
    cases isY
    · simp only [Bool.false_eq_true, ↓reduceIte, pauliXMat_apply, Gate.not_apply]
      have h1 : ((fun _ : Fin 1 ↦ y p) = fun _ ↦ !x p) ↔ y p = !x p :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      rw [if_congr h1 rfl rfl, if_congr hupd rfl rfl]
    · simp only [↓reduceIte, pauliYMat_apply, pauliY_apply, if_congr hupd rfl rfl]
  · push Not at hagree
    rcases hagree with ⟨j, hne, hyx⟩
    have hnotupd : y ≠ Function.update x p (!x p) := fun h ↦ hyx (by simp [h, hne])
    have hrhs : (if isY then pauliYMat n p else pauliXMat n p) y x = 0 := by
      cases isY <;> simp [pauliXMat_apply, pauliYMat_apply, hnotupd]
    rw [hrhs, mul_zero]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz0 : (∏ i ∈ (Finset.univ : Finset (Fin n)).filter (· < p),
          Gate.pauliZ.1 (fun _ ↦ y i) (fun _ ↦ x i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) ?_
        rw [Gate.pauliZ_apply]
        simp [hyx]
      rw [hz0, zero_mul, zero_mul]
    · have hi0 : (∏ i ∈ (Finset.univ : Finset (Fin n)).filter (p < ·),
          (1 : Gate 1).1 (fun _ ↦ y i) (fun _ ↦ x i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩) ?_
        have : (fun _ : Fin 1 ↦ y j) ≠ fun _ ↦ x j := fun h ↦ hyx (congrFun h 0)
        simp [this]
      rw [hi0, mul_zero]

/-- Predicate characterizing Pauli strings `P : Fin n → Pauli1` realizable by a
`CanonicalFermionicPauliTerm n k` (even number of `{X, Y}` sites, total support of `{X, Y}` plus
extra `Z` corrections at most `k`). -/
def IsFermionicPauliString {n : ℕ} (k : ℕ) (P : Fin n → Pauli1) : Prop :=
  ∃ (S : Finset (Fin n)), S.card ≤ k ∧
    ((Finset.univ.filter fun j ↦ (P j).isXY).card % 2 = 0) ∧
    (∀ j, (P j).isXY → j ∈ S) ∧
    (∀ j, j ∉ S →
      P j = if ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1)
            then .Z else .I)

private lemma fermionicOp_expansion {n : ℕ} (o : FermionOp n) :
    o.toMatrix =
      (1 / 2 : ℂ) • pauliStringMat (jwOpPauli o.site false) +
      (match o with | .create _ => -(Complex.I / 2) | .annihilate _ => Complex.I / 2) •
        pauliStringMat (jwOpPauli o.site true) := by
  cases o with
  | create p =>
    simp only [FermionOp.toMatrix, FermionOp.site, jwCreate_eq_pauli, jwOpPauli_mat,
      Bool.false_eq_true, ↓reduceIte, Matrix.mul_smul, Matrix.mul_sub, smul_sub, smul_smul]
    ext y x
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  | annihilate p =>
    simp only [FermionOp.toMatrix, FermionOp.site, jwAnnihilate_eq_pauli, jwOpPauli_mat,
      Bool.false_eq_true, ↓reduceIte, Matrix.mul_smul, Matrix.mul_add, smul_add, smul_smul]
    ext y x
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma monomial_pauli_expansion {n : ℕ} (m : FermionMonomial n) :
    ∃ c : (Fin n → Pauli1) → ℂ,
      m.toMatrix = ∑ P : Fin n → Pauli1, c P • pauliStringMat P ∧
      ∀ P, c P ≠ 0 →
        ((Finset.univ.filter fun j ↦ (P j).isXY).card % 2 = m.length % 2) ∧
        (∀ j, (P j).isXY → j ∈ m.sites) ∧
        (∀ j, j ∉ m.sites →
          P j = if ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1)
                then .Z else .I) := by
  induction m with
  | nil =>
    refine ⟨fun P ↦ if P = fun _ ↦ .I then 1 else 0, ?_, ?_⟩
    · simp only [FermionMonomial.toMatrix, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ext y x
      rw [pauliStringMat_apply, Matrix.one_apply]
      by_cases hyx : y = x
      · subst hyx; rw [ite_eq_left rfl]
        exact (Finset.prod_eq_one fun _ _ ↦ by simp).symm
      · rw [ite_eq_right hyx]
        have hex : ∃ j, y j ≠ x j := by by_contra h; push Not at h; exact hyx (funext h)
        rcases hex with ⟨j, hj⟩
        symm; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have : (fun _ : Fin 1 ↦ y j) ≠ fun _ ↦ x j := fun h ↦ hj (congrFun h 0)
        simp [this]
    · intro P hP
      have hPI : P = fun _ ↦ .I := by by_contra h; exact hP (ite_eq_right h)
      subst hPI
      refine ⟨by simp, fun j hj ↦ by simp at hj,
        fun j _ ↦ by simp⟩
  | cons o os ih =>
    obtain ⟨c₀, hc₀_eq, hc₀_supp⟩ := ih
    let α : ℂ := match o with | .create _ => -(Complex.I / 2) | .annihilate _ => Complex.I / 2
    let p₀ := o.site
    let mul0 : (Fin n → Pauli1) → (Fin n → Pauli1) := fun Q j ↦ (jwOpPauli p₀ false j).mul (Q j)
    let mul1 : (Fin n → Pauli1) → (Fin n → Pauli1) := fun Q j ↦ (jwOpPauli p₀ true j).mul (Q j)
    let ph0 : (Fin n → Pauli1) → ℂ := fun Q ↦ ∏ j : Fin n, (jwOpPauli p₀ false j).mulPhase (Q j)
    let ph1 : (Fin n → Pauli1) → ℂ := fun Q ↦ ∏ j : Fin n, (jwOpPauli p₀ true j).mulPhase (Q j)
    let c : (Fin n → Pauli1) → ℂ := fun P ↦
      ∑ Q : Fin n → Pauli1,
        ((if mul0 Q = P then (1 / 2 : ℂ) * c₀ Q * ph0 Q else 0) +
         (if mul1 Q = P then α * c₀ Q * ph1 Q else 0))
    refine ⟨c, ?_, ?_⟩
    · rw [FermionMonomial.toMatrix, hc₀_eq, fermionicOp_expansion o,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_sum,
        Finset.smul_sum, Finset.smul_sum]
      have h0 : (∑ Q : Fin n → Pauli1,
          (1 / 2 : ℂ) • (pauliStringMat (jwOpPauli o.site false) * (c₀ Q • pauliStringMat Q))) =
          ∑ Q : Fin n → Pauli1, ((1 / 2 : ℂ) * c₀ Q * ph0 Q) • pauliStringMat (mul0 Q) := by
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [Matrix.mul_smul, pauliStringMat_mul, smul_smul, smul_smul]
      have h1 : (∑ Q : Fin n → Pauli1,
          α • (pauliStringMat (jwOpPauli o.site true) * (c₀ Q • pauliStringMat Q))) =
          ∑ Q : Fin n → Pauli1, (α * c₀ Q * ph1 Q) • pauliStringMat (mul1 Q) := by
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [Matrix.mul_smul, pauliStringMat_mul, smul_smul, smul_smul]
      change (∑ Q, (1 / 2 : ℂ) • (pauliStringMat (jwOpPauli o.site false) *
        (c₀ Q • pauliStringMat Q))) +
        (∑ Q, α • (pauliStringMat (jwOpPauli o.site true) * (c₀ Q • pauliStringMat Q))) = _
      rw [h0, h1]
      calc
        (∑ Q : Fin n → Pauli1, ((1 / 2 : ℂ) * c₀ Q * ph0 Q) • pauliStringMat (mul0 Q)) +
            (∑ Q : Fin n → Pauli1, (α * c₀ Q * ph1 Q) • pauliStringMat (mul1 Q))
          = ∑ Q : Fin n → Pauli1,
              (((1 / 2 : ℂ) * c₀ Q * ph0 Q) • pauliStringMat (mul0 Q) +
                (α * c₀ Q * ph1 Q) • pauliStringMat (mul1 Q)) := (Finset.sum_add_distrib).symm
        _ = ∑ Q : Fin n → Pauli1, ∑ P : Fin n → Pauli1,
              ((if mul0 Q = P then (1 / 2 : ℂ) * c₀ Q * ph0 Q else 0) +
               (if mul1 Q = P then α * c₀ Q * ph1 Q else 0)) • pauliStringMat P := by
              refine Finset.sum_congr rfl fun Q _ ↦ ?_
              simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ P : Fin n → Pauli1, c P • pauliStringMat P := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun P _ ↦ ?_
              rw [Finset.sum_smul]
    · intro P hP
      have hex : ∃ Q : Fin n → Pauli1, c₀ Q ≠ 0 ∧ (mul0 Q = P ∨ mul1 Q = P) := by
        by_contra hall; push Not at hall
        apply hP; refine Finset.sum_eq_zero fun Q _ ↦ ?_
        by_cases hQ : c₀ Q = 0
        · simp [hQ]
        · have hne := hall Q hQ
          simp [hne.1, hne.2]
      rcases hex with ⟨Q, hQ, hmul⟩
      obtain ⟨hparQ, hxyQ, houtQ⟩ := hc₀_supp Q hQ
      have hisXY_P : ∀ j : Fin n, (P j).isXY = ((j == p₀) ^^ (Q j).isXY) := by
        intro j
        rcases hmul with rfl | rfl
        · simp only [mul0, pauli1_isXY_mul, jwOpPauli]
          by_cases hlt : j < p₀
          · have hne : (j == p₀) = false := beq_eq_false_iff_ne.mpr (ne_of_lt hlt)
            simp [hlt, hne]
          · by_cases heq : j = p₀
            · subst heq; simp
            · have hne : (j == p₀) = false := beq_eq_false_iff_ne.mpr heq
              simp [hlt, heq, hne]
        · simp only [mul1, pauli1_isXY_mul, jwOpPauli]
          by_cases hlt : j < p₀
          · have hne : (j == p₀) = false := beq_eq_false_iff_ne.mpr (ne_of_lt hlt)
            simp [hlt, hne]
          · by_cases heq : j = p₀
            · subst heq; simp
            · have hne : (j == p₀) = false := beq_eq_false_iff_ne.mpr heq
              simp [hlt, heq, hne]
      have hcard_xor :
          (Finset.univ.filter fun j : Fin n ↦ (P j).isXY).card % 2 =
            ((Finset.univ.filter fun j : Fin n ↦ (Q j).isXY).card + 1) % 2 := by
        by_cases hQp : (Q p₀).isXY
        · have hset : (Finset.univ.filter fun j : Fin n ↦ (P j).isXY) =
              (Finset.univ.filter fun j : Fin n ↦ (Q j).isXY).erase p₀ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hisXY_P]
            by_cases hj : j = p₀
            · subst hj; simp [hQp]
            · simp [hj, beq_eq_false_iff_ne.mpr hj]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hQp⟩)]
          have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n ↦ (Q j).isXY).card :=
            Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hQp⟩⟩
          omega
        · have hset : (Finset.univ.filter fun j : Fin n ↦ (P j).isXY) =
              insert p₀ (Finset.univ.filter fun j : Fin n ↦ (Q j).isXY) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hisXY_P]
            by_cases hj : j = p₀
            · subst hj; simp [hQp]
            · simp [hj, beq_eq_false_iff_ne.mpr hj]
          have hnotmem : p₀ ∉ (Finset.univ.filter fun j : Fin n ↦ (Q j).isXY) := by simp [hQp]
          rw [hset, Finset.card_insert_of_notMem hnotmem]
      refine ⟨?_, ?_, ?_⟩
      · rw [hcard_xor, List.length_cons, Nat.add_mod, hparQ, ← Nat.add_mod]
      · intro j hj
        rw [hisXY_P] at hj
        simp only [FermionMonomial.sites, List.map_cons, List.toFinset_cons, Finset.mem_insert]
        by_cases hjp : j = p₀
        · exact Or.inl hjp
        · rw [beq_eq_false_iff_ne.mpr hjp, Bool.false_xor] at hj
          exact Or.inr (hxyQ j hj)
      · intro j hj
        simp only [FermionMonomial.sites, List.map_cons, List.toFinset_cons, Finset.mem_insert,
          not_or] at hj
        have hQj := houtQ j hj.2
        have hjne : j ≠ p₀ := hj.1
        have hstep : P j = (if j < p₀ then Pauli1.Z else Pauli1.I).mul (Q j) := by
          rcases hmul with rfl | rfl <;> simp [mul0, mul1, jwOpPauli, hjne]
        have hcnt :
            ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1) =
              ((decide (j < p₀)) ^^
                ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY).card % 2 == 1)) := by
          by_cases hjp : j < p₀
          · rw [decide_eq_true_iff.mpr hjp, Bool.true_xor]
            by_cases hQp : (Q p₀).isXY
            · have hset : (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY) =
                  (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY).erase p₀ := by
                ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                  hisXY_P]
                by_cases ha : a = p₀
                · subst ha; simp [hQp]
                · simp [ha, beq_eq_false_iff_ne.mpr ha]
              rw [hset, Finset.card_erase_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hjp, hQp⟩)]
              have hpos : 1 ≤ (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY).card :=
                Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hjp, hQp⟩⟩
              generalize (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY).card = c at hpos ⊢
              rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
              · simp [show (c - 1) % 2 = 1 by omega, h0]
              · simp [show (c - 1) % 2 = 0 by omega, h1]
            · have hset : (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY) =
                  insert p₀ (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY) := by
                ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  hisXY_P]
                by_cases ha : a = p₀
                · subst ha; simp [hjp, hQp]
                · simp [ha, beq_eq_false_iff_ne.mpr ha]
              have hnm : p₀ ∉ (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY) := by
                simp [hQp]
              rw [hset, Finset.card_insert_of_notMem hnm]
              generalize (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY).card = c
              rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
              · simp [Nat.add_mod, h0]
              · simp [Nat.add_mod, h1]
          · rw [decide_eq_false_iff_not.mpr hjp, Bool.false_xor]
            have hset : (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY) =
                (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisXY_P]
              by_cases ha : a = p₀
              · subst ha; simp [hjp]
              · simp [beq_eq_false_iff_ne.mpr ha]
            rw [hset]
        rw [hstep, hQj, hcnt]
        by_cases hjp : j < p₀ <;>
          cases ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (Q a).isXY).card % 2 == 1) <;>
          simp [hjp]

/-- Every `IsFermionicPauliString k P` (with a sign bit) is realized exactly by a
`CanonicalFermionicPauliTerm n k`. -/
theorem exists_canonicalTerm_of_isFermionicPauliString {n k : ℕ} (sgn : Bool)
    (P : Fin n → Pauli1) (hP : IsFermionicPauliString k P) :
    ∃ T : CanonicalFermionicPauliTerm n k,
      T.toUnitary.1 = (if sgn then (-1 : ℂ) else 1) • pauliStringMat P := by
  rcases hP with ⟨S, hSk, heven, hxyS, hout⟩
  let A : Finset (Fin n) := Finset.univ.filter fun j ↦ (P j).isXY
  have hAS : A ⊆ S := fun j hj ↦ hxyS j (Finset.mem_filter.mp hj).2
  have hAeven : A.card % 2 = 0 := heven
  let r := A.card / 2
  have h2r : 2 * r = A.card := by dsimp only [r]; omega
  let aList : List (Fin n) := A.sort (· ≤ ·)
  have halen : aList.length = 2 * r := by rw [Finset.length_sort, h2r]
  let getA : Fin (2 * r) → Fin n := fun idx ↦ aList.get ⟨idx.val, by omega⟩
  have hgetA_mono : ∀ i j : Fin (2 * r), i < j → getA i < getA j := by
    intro i j hij
    have hi : i.val < aList.length := by rw [halen]; exact i.isLt
    have hj : j.val < aList.length := by rw [halen]; exact j.isLt
    have hle := List.pairwise_iff_get.mp (A.pairwise_sort (· ≤ ·)) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    have hne : getA i ≠ getA j := by
      intro h
      have heq := (List.nodup_iff_injective_get.mp (A.sort_nodup (· ≤ ·))) h
      have hv := congrArg (Fin.val (n := aList.length)) heq
      dsimp only at hv
      have hlt : i.val < j.val := hij
      omega
    exact lt_of_le_of_ne hle hne
  have hgetA_mem : ∀ i : Fin (2 * r), getA i ∈ A := by
    intro i
    have hm : getA i ∈ aList := List.get_mem aList _
    exact (Finset.mem_sort (· ≤ ·)).mp hm
  have hmem_getA : ∀ j ∈ A, ∃ i : Fin (2 * r), getA i = j := by
    intro j hj
    have hm : j ∈ aList := (Finset.mem_sort (· ≤ ·)).mpr hj
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨⟨idx.val, by omega⟩, rfl⟩
  let intPairs : Fin r → Fin n × Fin n :=
    fun m ↦ (getA ⟨2 * m.val, by omega⟩, getA ⟨2 * m.val + 1, by omega⟩)
  let intPaulis : Fin r → Bool × Bool :=
    fun m ↦ (P (intPairs m).1 == .Y, P (intPairs m).2 == .Y)
  -- Extra Z sites inside S \ A where the interval Z-string disagrees with P j
  let W : Finset (Fin n) := (S \ A).filter fun j ↦
    let inInt : Bool :=
      ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1)
    (P j == .Z) ≠ inInt
  have hWS : W ⊆ S \ A := Finset.filter_subset _ _
  have hbud : 2 * r + W.card ≤ k := by
    have hdisj : Disjoint A (S \ A) := disjoint_sdiff_self_right
    have hunion : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hAS
    have hcard : A.card + (S \ A).card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hWle : W.card ≤ (S \ A).card := Finset.card_le_card hWS
    omega
  let wList : List (Fin n) := W.sort (· ≤ ·)
  have hwlen : wList.length = W.card := Finset.length_sort _
  let zSites : Fin W.card → Fin n := fun u ↦ wList.get ⟨u.val, by omega⟩
  let T : CanonicalFermionicPauliTerm n k :=
    { sgn := sgn
      r := r
      w := W.card
      budget := hbud
      intPairs := intPairs
      intPairs_lt := fun m ↦ hgetA_mono ⟨2 * m.val, by omega⟩ ⟨2 * m.val + 1, by omega⟩
        (by simp [Fin.lt_def])
      intPairs_chain := fun m₁ m₂ hm ↦ hgetA_mono ⟨2 * m₁.val + 1, by omega⟩
        ⟨2 * m₂.val, by omega⟩ (by simp [Fin.lt_def]; omega)
      intPaulis := intPaulis
      zSites := zSites }
  refine ⟨T, ?_⟩
  -- Compare T.toUnitary.1 and (-1)^sgn • pauliStringMat P on every computational basis ket!
  have heqU : T.toUnitary =
      ⟨(if sgn then (-1 : ℂ) else 1) • pauliStringMat P, by
        rw [Matrix.mem_unitaryGroup_iff, star_smul, star_pauliStringMat, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, pauliStringMat_mul_self]
        cases sgn <;> simp⟩ := by
    apply unitary_eq_of_eval_ket
    intro x
    -- Helper: parity of `{a ∈ A | j < a}` equals `∃ m, p_{2m} < j < p_{2m+1}` for any `j ∉ A`
    have hinterval_iff : ∀ j : Fin n, j ∉ A →
        (((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1) = true ↔
         ∃ m : Fin r, (intPairs m).1 < j ∧ j < (intPairs m).2) := by
      intro j hjA
      have hcard_eq : (Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card =
          (Finset.univ.filter fun idx : Fin (2 * r) ↦ j < getA idx).card := by
        refine Finset.card_bij (fun a ha ↦ (hmem_getA a (Finset.mem_filter.mpr
            ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.2⟩)).choose) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          have hch := (hmem_getA a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.2⟩)).choose_spec
          rw [hch]; exact ha.1
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := (hmem_getA a₁ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ a₁, (Finset.mem_filter.mp ha₁).2.2⟩)).choose_spec
          have h2 := (hmem_getA a₂ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ a₂, (Finset.mem_filter.mp ha₂).2.2⟩)).choose_spec
          rw [← h1, ← h2, heq]
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
          have hmem := hgetA_mem idx
          have hxy : (P (getA idx)).isXY = true := (Finset.mem_filter.mp hmem).2
          refine ⟨getA idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx, hxy⟩, ?_⟩
          have hch := (hmem_getA (getA idx) hmem).choose_spec
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (hgetA_mono _ _ hlt) hch
          · exact ne_of_gt (hgetA_mono _ _ hgt) hch
      rw [hcard_eq]
      have hcount : ∀ m : ℕ, m ≤ r →
          ((Finset.univ.filter fun idx : Fin (2 * r) ↦ idx.val < 2 * m ∧ j < getA idx).card % 2
            = 1 ↔ ∃ u : Fin r, u.val < m ∧ (intPairs u).1 < j ∧ j < (intPairs u).2) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          let i0 : Fin (2 * r) := ⟨2 * m, by omega⟩
          let i1 : Fin (2 * r) := ⟨2 * m + 1, by omega⟩
          have hlt01 : getA i0 < getA i1 := hgetA_mono i0 i1 (by simp [i0, i1, Fin.lt_def])
          have hne0 : getA i0 ≠ j := fun h ↦ hjA (h ▸ hgetA_mem i0)
          have hne1 : getA i1 ≠ j := fun h ↦ hjA (h ▸ hgetA_mem i1)
          let prev := Finset.univ.filter fun idx : Fin (2 * r) ↦ idx.val < 2 * m ∧ j < getA idx
          let curr := Finset.univ.filter fun idx : Fin (2 * r) ↦ idx.val < 2 * (m + 1) ∧
            j < getA idx
          by_cases h0 : j < getA i0
          · have h1 : j < getA i1 := lt_trans h0 hlt01
            have hcurr : curr = insert i0 (insert i1 prev) := by
              ext idx; simp only [curr, prev, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · intro ⟨hlt, hjg⟩
                by_cases h1' : idx = i0
                · exact Or.inl h1'
                · by_cases h2' : idx = i1
                  · exact Or.inr (Or.inl h2')
                  · refine Or.inr (Or.inr ⟨?_, hjg⟩)
                    have hv1 : idx.val ≠ 2 * m := fun h ↦ h1' (Fin.ext h)
                    have hv2 : idx.val ≠ 2 * m + 1 := fun h ↦ h2' (Fin.ext h)
                    omega
              · rintro (rfl | rfl | ⟨hlt, hjg⟩)
                · exact ⟨by dsimp only [i0]; omega, h0⟩
                · exact ⟨by dsimp only [i1]; omega, h1⟩
                · exact ⟨by omega, hjg⟩
            have hni1 : i1 ∉ prev := by simp [prev, i1]
            have hni0 : i0 ∉ insert i1 prev := by
              simp only [Finset.mem_insert, prev, Finset.mem_filter, Finset.mem_univ, true_and,
                not_or]
              exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this,
                by simp [i0]⟩
            change curr.card % 2 = 1 ↔ _
            rw [hcurr, Finset.card_insert_of_notMem hni0, Finset.card_insert_of_notMem hni1]
            have hmod : (prev.card + 1 + 1) % 2 = prev.card % 2 := by omega
            rw [hmod, ih (by omega)]
            constructor
            · rintro ⟨u, hum, hu⟩; exact ⟨u, by omega, hu⟩
            · rintro ⟨u, hum, hu1, hu2⟩
              by_cases hum' : u.val < m
              · exact ⟨u, hum', hu1, hu2⟩
              · have hu_eq : u.val = m := by omega
                have hga : (intPairs u).1 = getA i0 := by
                  dsimp only [intPairs, i0]
                  exact congrArg getA (Fin.ext (by dsimp only; omega))
                rw [hga] at hu1
                exact absurd (lt_trans h0 hu1) (lt_irrefl j)
          · have h0lt : getA i0 < j := lt_of_le_of_ne (not_lt.mp h0) hne0
            by_cases h1 : j < getA i1
            · have hcurr : curr = {i1} := by
                ext idx; simp only [curr, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                constructor
                · intro ⟨hlt, hjg⟩
                  by_contra hne
                  have hlt2 : idx.val ≤ 2 * m := by
                    have hv : idx.val ≠ 2 * m + 1 := fun h ↦ hne (Fin.ext h)
                    omega
                  have hle : getA idx ≤ getA i0 := by
                    rcases lt_or_eq_of_le hlt2 with h | h
                    · exact le_of_lt (hgetA_mono idx i0 (by simpa [i0, Fin.lt_def] using h))
                    · exact le_of_eq (congrArg getA (Fin.ext h))
                  exact not_lt_of_gt (lt_of_le_of_lt hle h0lt) hjg
                · intro h; subst h; exact ⟨by dsimp only [i1]; omega, h1⟩
              change curr.card % 2 = 1 ↔ _
              rw [hcurr, Finset.card_singleton]
              simp only [Nat.one_mod, true_iff]
              exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, h0lt, h1⟩
            · have h1lt : getA i1 < j := lt_of_le_of_ne (not_lt.mp h1) hne1
              have hcurr0 : curr = ∅ := by
                ext idx; simp only [curr, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false, not_and]
                intro hlt
                have hle : getA idx ≤ getA i1 := by
                  rcases lt_or_eq_of_le (show idx.val ≤ 2 * m + 1 by omega) with h | h
                  · exact le_of_lt (hgetA_mono idx i1 (by simpa [i1, Fin.lt_def] using h))
                  · exact le_of_eq (congrArg getA (Fin.ext h))
                exact not_lt_of_gt (lt_of_le_of_lt hle h1lt)
              change curr.card % 2 = 1 ↔ _
              rw [hcurr0, Finset.card_empty]
              simp only [Nat.zero_mod, zero_ne_one, false_iff, not_exists, not_and]
              intro u hum hu1 hu2
              have hle : (intPairs u).2 ≤ getA i1 := by
                have h2u : 2 * u.val + 1 ≤ 2 * m + 1 := by omega
                rcases lt_or_eq_of_le h2u with h | h
                · exact le_of_lt (hgetA_mono _ i1 (by simpa [i1, Fin.lt_def] using h))
                · exact le_of_eq (congrArg getA (Fin.ext h))
              exact not_lt_of_gt (lt_of_le_of_lt hle h1lt) hu2
      have hfull := hcount r le_rfl
      have hfilt_eq : (Finset.univ.filter fun idx : Fin (2 * r) ↦ idx.val < 2 * r ∧ j < getA idx) =
          (Finset.univ.filter fun idx : Fin (2 * r) ↦ j < getA idx) := by
        ext idx; simp
      rw [hfilt_eq] at hfull
      simp only [beq_iff_eq, hfull]
      constructor
      · rintro ⟨u, _, hu⟩; exact ⟨u, hu⟩
      · rintro ⟨u, hu⟩; exact ⟨u, u.isLt, hu⟩
    -- Now compute the exact ket action of T.toUnitary and (-1)^sgn • pauliStringMat P!
    let flipX : Fin n → Bool := fun j ↦ if (P j).isXY then !x j else x j
    have hP_eval : unitaryEquiv
        ⟨(if sgn then (-1 : ℂ) else 1) • pauliStringMat P, by
          rw [Matrix.mem_unitaryGroup_iff, star_smul, star_pauliStringMat, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, pauliStringMat_mul_self]
          cases sgn <;> simp⟩ (ket x) =
        ((if sgn then (-1 : ℂ) else 1) *
          ∏ j : Fin n,
            match P j with
            | .I => (1 : ℂ)
            | .X => 1
            | .Y => if x j then -Complex.I else Complex.I
            | .Z => if x j then -1 else 1) • ket flipX := by
      ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, Matrix.smul_apply,
        pauliStringMat_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hy : y = flipX
      · subst hy
        rw [ite_eq_left rfl]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        cases hPj : P j <;> cases hxj : x j <;>
          simp [flipX, hPj, hxj, Gate.not_apply, pauliY_apply,
            Gate.pauliZ_apply]
      · rw [ite_eq_right hy]
        have hex : ∃ j, y j ≠ flipX j := by by_contra h; push Not at h; exact hy (funext h)
        rcases hex with ⟨j, hj⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
        cases hPj : P j
        · simp only [flipX, hPj, Pauli1.isXY_I, Bool.false_eq_true, ↓reduceIte] at hj
          have : (fun _ : Fin 1 ↦ y j) ≠ fun _ ↦ x j := fun h ↦ hj (congrFun h 0)
          simp [this]
        · simp only [flipX, hPj, Pauli1.isXY_X, ↓reduceIte] at hj
          have : (fun _ : Fin 1 ↦ y j) ≠ fun _ ↦ !x j := fun h ↦ hj (congrFun h 0)
          simp [Gate.not_apply, this]
        · simp only [flipX, hPj, Pauli1.isXY_Y, ↓reduceIte] at hj
          simp [pauliY_apply, hj]
        · simp only [flipX, hPj, Pauli1.isXY_Z, Bool.false_eq_true, ↓reduceIte] at hj
          simp [Gate.pauliZ_apply, hj]
    rw [hP_eval]
    -- Evaluate T.toUnitary on ket x step-by-step: intProd, then zProd, then signU
    have hcomp : ∀ (U V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n),
        unitaryEquiv (U * V) ψ = unitaryEquiv U (unitaryEquiv V ψ) := by
      intro U V ψ; ext y; simp only [unitaryEquiv_apply]
      change ((U.1 * V.1) *ᵥ ψ.ofLp) y = (U.1 *ᵥ (V.1 *ᵥ ψ.ofLp)) y
      rw [Matrix.mulVec_mulVec]
    have hevalZ : ∀ (q : Fin n) (z : Fin n → Bool),
        unitaryEquiv (pauliZGate n q) (ket z) = (if z q then (-1 : ℂ) else 1) • ket z := by
      intro q z; ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        pauliZGate_val, pauliZMat_apply]
    have hevalX : ∀ (q : Fin n) (z : Fin n → Bool),
        unitaryEquiv (pauliXGate n q) (ket z) = ket (Function.update z q (!z q)) := by
      intro q z; ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        pauliXGate_val, pauliXMat_apply]
    have hevalY : ∀ (q : Fin n) (z : Fin n → Bool),
        unitaryEquiv (pauliYGate n q) (ket z) =
          (if z q then -Complex.I else Complex.I) • ket (Function.update z q (!z q)) := by
      intro q z; ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        pauliYGate_val, pauliYMat_apply]
    have hzProd_eval : ∀ (l : List (Fin W.card)) (z : Fin n → Bool),
        unitaryEquiv ((l.map fun u ↦ pauliZGate n (zSites u)).prod) (ket z) =
          (l.map fun u ↦ if z (zSites u) then (-1 : ℂ) else 1).prod • ket z := by
      intro l z; induction l with
      | nil => simp
      | cons u us ih =>
        rw [List.map_cons, List.prod_cons, hcomp, ih, map_smul, hevalZ, smul_smul, List.map_cons,
          List.prod_cons, mul_comm]
    have hZs_eval : ∀ (p q : Fin n) (hpq : p < q) (z : Fin n → Bool),
        unitaryEquiv (zStringGate n p q) (ket z) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j ∧ j < q),
            if z j then (-1 : ℂ) else 1) • ket z := by
      intro p q hpq z
      have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j ∧ j < q),
          if z j then (-1 : ℂ) else 1) =
          if rangeXor z (p.val + 1) q.val then (-1 : ℂ) else 1 := by
        have hset : Finset.univ.filter (fun j : Fin n ↦ p < j ∧ j < q) =
            Finset.univ.filter (fun j : Fin n ↦ p.val + 1 ≤ j.val ∧ j.val < q.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
        rw [hset]
        exact prod_neg_one_ite_eq_rangeXor z (Nat.succ_le_of_lt hpq)
      rw [hprod_eq]; ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        zStringGate_val, zStringMat_apply, ite_eq_left hpq]
    have hpair_eval : ∀ (m : Fin r) (z : Fin n → Bool),
        let p := (intPairs m).1
        let q := (intPairs m).2
        let U1 := if (intPaulis m).1 then pauliYGate n p else pauliXGate n p
        let U2 := if (intPaulis m).2 then pauliYGate n q else pauliXGate n q
        unitaryEquiv (U1 * zStringGate n p q * U2) (ket z) =
          ((if (intPaulis m).1 then (if z p then -Complex.I else Complex.I) else 1) *
           (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j ∧ j < q),
             if z j then (-1 : ℂ) else 1) *
           (if (intPaulis m).2 then (if z q then -Complex.I else Complex.I) else 1)) •
          ket (Function.update (Function.update z q (!z q)) p (!z p)) := by
      intro m z p q U1 U2
      have hpq : p < q := T.intPairs_lt m
      have hne : p ≠ q := ne_of_lt hpq
      rw [hcomp, hcomp]
      have hU2 : unitaryEquiv U2 (ket z) =
          (if (intPaulis m).2 then (if z q then -Complex.I else Complex.I) else 1) •
          ket (Function.update z q (!z q)) := by
        cases h2 : (intPaulis m).2 <;> simp [U2, h2, hevalX, hevalY]
      rw [hU2, map_smul, hZs_eval p q hpq, map_smul, map_smul]
      have hU1 : unitaryEquiv U1 (ket (Function.update z q (!z q))) =
          (if (intPaulis m).1 then (if z p then -Complex.I else Complex.I) else 1) •
          ket (Function.update (Function.update z q (!z q)) p (!z p)) := by
        cases h1 : (intPaulis m).1 <;> simp [U1, h1, hevalX, hevalY, Function.update_of_ne hne]
      rw [hU1, smul_smul, smul_smul]
      congr 1
      have hprod_same :
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j ∧ j < q),
            if Function.update z q (!z q) j then (-1 : ℂ) else 1) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ p < j ∧ j < q),
            if z j then (-1 : ℂ) else 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hlt : j < q := (Finset.mem_filter.mp hj).2.2
        rw [Function.update_of_ne (ne_of_lt hlt)]
      rw [hprod_same]; ring
    have hintProd_eval : ∀ (l : List (Fin r)) (hnd : l.Nodup) (z : Fin n → Bool),
        unitaryEquiv
          ((l.map fun m ↦
            let p := (intPairs m).1
            let q := (intPairs m).2
            let U1 := if (intPaulis m).1 then pauliYGate n p else pauliXGate n p
            let U2 := if (intPaulis m).2 then pauliYGate n q else pauliXGate n q
            U1 * zStringGate n p q * U2).prod) (ket z) =
          ((l.map fun m ↦
            (if (intPaulis m).1 then (if z (intPairs m).1 then -Complex.I else Complex.I) else 1) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (intPairs m).1 < j ∧ j < (intPairs m).2),
              if z j then (-1 : ℂ) else 1) *
            (if (intPaulis m).2 then
              (if z (intPairs m).2 then -Complex.I else Complex.I) else 1)).prod) •
          ket (fun j ↦ if ∃ m ∈ l, j = (intPairs m).1 ∨ j = (intPairs m).2 then !z j else z j) := by
      intro l
      induction l with
      | nil =>
        intro _ z; simp
      | cons a l ih =>
        intro hnd z
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, hcomp, ih hnd.2, map_smul, hpair_eval a, smul_smul,
          List.map_cons, List.prod_cons]
        have hdisj_a : ∀ m ∈ l,
            (intPairs a).1 ≠ (intPairs m).1 ∧ (intPairs a).1 ≠ (intPairs m).2 ∧
            (intPairs a).2 ≠ (intPairs m).1 ∧ (intPairs a).2 ≠ (intPairs m).2 ∧
            ∀ j, (intPairs a).1 < j → j < (intPairs a).2 →
              j ≠ (intPairs m).1 ∧ j ≠ (intPairs m).2 := by
          intro m hm
          have hne : a ≠ m := fun h ↦ hnd.1 (h ▸ hm)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hch := T.intPairs_chain a m hlt
            have ha := T.intPairs_lt a
            have hm' := T.intPairs_lt m
            exact ⟨ne_of_lt (lt_trans ha hch), ne_of_lt (lt_trans ha (lt_trans hch hm')),
              ne_of_lt hch, ne_of_lt (lt_trans hch hm'),
              fun j _ hj2 ↦ ⟨ne_of_lt (lt_trans hj2 hch),
                ne_of_lt (lt_trans hj2 (lt_trans hch hm'))⟩⟩
          · have hch := T.intPairs_chain m a hgt
            have ha := T.intPairs_lt a
            have hm' := T.intPairs_lt m
            exact ⟨ne_of_gt (lt_trans hm' hch), ne_of_gt hch,
              ne_of_gt (lt_trans hm' (lt_trans hch ha)), ne_of_gt (lt_trans hch ha),
              fun j hj1 _ ↦ ⟨ne_of_gt (lt_trans hm' (lt_trans hch hj1)),
                ne_of_gt (lt_trans hch hj1)⟩⟩
        have hnot1 : ¬∃ m ∈ l, (intPairs a).1 = (intPairs m).1 ∨
          (intPairs a).1 = (intPairs m).2 := by
          rintro ⟨m, hm, h | h⟩
          · exact (hdisj_a m hm).1 h
          · exact (hdisj_a m hm).2.1 h
        have hnot2 : ¬∃ m ∈ l, (intPairs a).2 = (intPairs m).1 ∨
          (intPairs a).2 = (intPairs m).2 := by
          rintro ⟨m, hm, h | h⟩
          · exact (hdisj_a m hm).2.2.1 h
          · exact (hdisj_a m hm).2.2.2.1 h
        refine congrArg₂ (· • ·) ?_ (congrArg ket (funext fun j ↦ ?_))
        · rw [mul_comm]
          simp only [ite_eq_right hnot1, ite_eq_right hnot2]
          congr 1; congr 1; congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hnj : ¬∃ m ∈ l, j = (intPairs m).1 ∨ j = (intPairs m).2 := by
            rintro ⟨m, hm, h | h⟩
            · exact ((hdisj_a m hm).2.2.2.2 j hj.1 hj.2).1 h
            · exact ((hdisj_a m hm).2.2.2.2 j hj.1 hj.2).2 h
          rw [ite_eq_right hnj]
        · by_cases h1 : j = (intPairs a).1
          · subst h1
            simp [hnot1]
          · by_cases h2 : j = (intPairs a).2
            · subst h2
              simp [hnot2, h1]
            · have hiff : (∃ m ∈ l, j = (intPairs m).1 ∨ j = (intPairs m).2) ↔
                  (∃ m ∈ a :: l, j = (intPairs m).1 ∨ j = (intPairs m).2) := by
                constructor
                · rintro ⟨m, hm, h⟩; exact ⟨m, List.mem_cons_of_mem _ hm, h⟩
                · rintro ⟨m, hm, h⟩
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · rcases h with rfl | rfl <;> contradiction
                  · exact ⟨m, hm', h⟩
              simp [h1, h2, if_congr hiff rfl rfl]
    -- Now combine signU * zProd * intProd!
    have hket_eq : (fun j : Fin n ↦
        if ∃ m ∈ List.finRange r, j = (intPairs m).1 ∨ j = (intPairs m).2 then !x j else x j) =
        flipX := by
      funext j
      have hiff : (∃ m ∈ List.finRange r, j = (intPairs m).1 ∨ j = (intPairs m).2) ↔
          (P j).isXY = true := by
        constructor
        · rintro ⟨m, _, rfl | rfl⟩
          · exact (Finset.mem_filter.mp (hgetA_mem ⟨2 * m.val, by omega⟩)).2
          · exact (Finset.mem_filter.mp (hgetA_mem ⟨2 * m.val + 1, by omega⟩)).2
        · intro hxy
          obtain ⟨idx, hidx⟩ := hmem_getA j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxy⟩)
          refine ⟨⟨idx.val / 2, by omega⟩, List.mem_finRange _, ?_⟩
          rcases Nat.mod_two_eq_zero_or_one idx.val with h0 | h1
          · left; rw [← hidx]; dsimp only [intPairs]
            exact congrArg getA (Fin.ext (by dsimp only; omega))
          · right; rw [← hidx]; dsimp only [intPairs]
            exact congrArg getA (Fin.ext (by dsimp only; omega))
      simp only [flipX, if_congr hiff rfl rfl]
    have hflip_zSites : ∀ u : Fin W.card, flipX (zSites u) = x (zSites u) := by
      intro u
      have hm : zSites u ∈ W := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem wList _)
      have hnotA : zSites u ∉ A := (Finset.mem_sdiff.mp (hWS hm)).2
      have hfalse : (P (zSites u)).isXY = false := by
        by_contra h
        exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩)
      simp [flipX, hfalse]
    change unitaryEquiv (_ * _ * _) (ket x) = _
    rw [hcomp, hcomp, hintProd_eval (List.finRange r) (List.nodup_finRange r), hket_eq,
      map_smul, hzProd_eval, smul_smul, map_smul]
    have hsign_eval : ∀ ψ : Qubits n,
        unitaryEquiv
          ⟨(if sgn then (-1 : ℂ) else 1) • (1 : Matrix _ _ ℂ), by
            rw [Matrix.mem_unitaryGroup_iff]; cases sgn <;> simp⟩ ψ =
          (if sgn then (-1 : ℂ) else 1) • ψ := by
      intro ψ; ext y
      simp only [unitaryEquiv_apply, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [hsign_eval, smul_smul]
    refine congrArg (· • ket flipX) ?_
    have hz_flip_eq : ((List.finRange W.card).map fun u ↦ if flipX (zSites u) then (-1 : ℂ) else 1)
        = (List.finRange W.card).map fun u ↦ if x (zSites u) then (-1 : ℂ) else 1 :=
      List.map_congr_left fun u _ ↦ by rw [hflip_zSites u]
    rw [hz_flip_eq, mul_comm _ (if sgn then (-1 : ℂ) else 1)]
    refine congrArg ((if sgn then (-1 : ℂ) else 1) * ·) ?_
    have hz_to_W : ((List.finRange W.card).map fun u ↦ if x (zSites u) then (-1 : ℂ) else 1).prod =
        ∏ j ∈ W, if x j then (-1 : ℂ) else 1 := by
      rw [← List.prod_toFinset _ (List.nodup_finRange W.card)]
      refine Finset.prod_bij (fun u _ ↦ zSites u) ?_ ?_ ?_ ?_
      · intro u _
        have hm : zSites u ∈ wList := List.get_mem wList _
        exact (Finset.mem_sort (· ≤ ·)).mp hm
      · intro u₁ _ u₂ _ heq
        have hnd : wList.Nodup := W.sort_nodup (· ≤ ·)
        have h := (List.nodup_iff_injective_get.mp hnd) heq
        exact Fin.ext (congrArg (Fin.val (n := wList.length)) h)
      · intro j hj
        have hm : j ∈ wList := (Finset.mem_sort (· ≤ ·)).mpr hj
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hm
        exact ⟨⟨idx.val, by omega⟩, by simp, rfl⟩
      · intro _ _; rfl
    rw [hz_to_W]
    have hint_prod_eq :
        ((List.finRange r).map fun m ↦
          (if (intPaulis m).1 then (if x (intPairs m).1 then -Complex.I else Complex.I) else 1) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (intPairs m).1 < j ∧ j < (intPairs m).2),
            if x j then (-1 : ℂ) else 1) *
          (if (intPaulis m).2 then
            (if x (intPairs m).2 then -Complex.I else Complex.I) else 1)).prod
        =
        (∏ j ∈ A, if P j = .Y then (if x j then -Complex.I else Complex.I) else 1) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ∃ m : Fin r, (intPairs m).1 < j ∧
          j < (intPairs m).2),
          if x j then (-1 : ℂ) else 1) := by
      rw [← List.prod_toFinset _ (List.nodup_finRange r)]
      have hfinset : (List.finRange r).toFinset = Finset.univ := by ext m; simp
      rw [hfinset, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hXY_prod :
          (∏ m : Fin r, if (intPaulis m).1 then
            (if x (intPairs m).1 then -Complex.I else Complex.I) else 1) *
          (∏ m : Fin r, if (intPaulis m).2 then
            (if x (intPairs m).2 then -Complex.I else Complex.I) else 1) =
          ∏ j ∈ A, if P j = .Y then (if x j then -Complex.I else Complex.I) else 1 := by
        let A0 : Finset (Fin n) := Finset.univ.image fun m : Fin r ↦ (intPairs m).1
        let A1 : Finset (Fin n) := Finset.univ.image fun m : Fin r ↦ (intPairs m).2
        have hdisj : Disjoint A0 A1 := by
          rw [Finset.disjoint_left]
          intro j hj0 hj1
          obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hj0
          obtain ⟨m₂, _, hm2⟩ := Finset.mem_image.mp hj1
          rcases lt_trichotomy m₁ m₂ with h | rfl | h
          · exact ne_of_lt (lt_trans (T.intPairs_lt m₁) (lt_trans (T.intPairs_chain m₁ m₂ h)
              (T.intPairs_lt m₂))) hm2.symm
          · exact ne_of_lt (T.intPairs_lt m₁) hm2.symm
          · exact ne_of_gt (T.intPairs_chain m₂ m₁ h) hm2.symm
        have hunion : A0 ∪ A1 = A := by
          ext j; simp only [A0, A1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
            · exact hgetA_mem ⟨2 * m.val, by omega⟩
            · exact hgetA_mem ⟨2 * m.val + 1, by omega⟩
          · intro hj
            obtain ⟨idx, rfl⟩ := hmem_getA j hj
            rcases Nat.mod_two_eq_zero_or_one idx.val with h0 | h1
            · left; refine ⟨⟨idx.val / 2, by omega⟩, ?_⟩
              dsimp only [intPairs]; exact congrArg getA (Fin.ext (by dsimp only; omega))
            · right; refine ⟨⟨idx.val / 2, by omega⟩, ?_⟩
              dsimp only [intPairs]; exact congrArg getA (Fin.ext (by dsimp only; omega))
        rw [← hunion, Finset.prod_union hdisj]
        congr 1
        · rw [Finset.prod_image]
          · refine Finset.prod_congr rfl fun m _ ↦ by simp [intPaulis]
          · intro m₁ _ m₂ _ h
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ne_of_lt (lt_trans (T.intPairs_lt m₁) (T.intPairs_chain m₁ m₂ hlt)) h
            · exact ne_of_gt (lt_trans (T.intPairs_lt m₂) (T.intPairs_chain m₂ m₁ hgt)) h
        · rw [Finset.prod_image]
          · refine Finset.prod_congr rfl fun m _ ↦ by simp [intPaulis]
          · intro m₁ _ m₂ _ h
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ne_of_lt (lt_trans (T.intPairs_chain m₁ m₂ hlt) (T.intPairs_lt m₂)) h
            · exact ne_of_gt (lt_trans (T.intPairs_chain m₂ m₁ hgt) (T.intPairs_lt m₁)) h
      have hZ_prod :
          (∏ m : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦
              (intPairs m).1 < j ∧ j < (intPairs m).2), if x j then (-1 : ℂ) else 1) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦
              ∃ m : Fin r, (intPairs m).1 < j ∧ j < (intPairs m).2),
            if x j then (-1 : ℂ) else 1 := by
        rw [← Finset.prod_biUnion]
        · congr 1; ext j; simp
        · intro m₁ _ m₂ _ hne
          rw [Function.onFun, Finset.disjoint_filter]
          intro j _ h1 h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd (lt_trans h1.2 (lt_trans (T.intPairs_chain m₁ m₂ hlt) h2.1)) (lt_irrefl j)
          · exact absurd (lt_trans h2.2 (lt_trans (T.intPairs_chain m₂ m₁ hgt) h1.1)) (lt_irrefl j)
      rw [← hXY_prod, ← hZ_prod]; ring
    rw [hint_prod_eq]
    -- Split `∏ j : Fin n` into `A` and `Aᶜ`!
    let Iset := Finset.univ.filter (fun j : Fin n ↦ ∃ m : Fin r, (intPairs m).1 < j ∧
      j < (intPairs m).2)
    have hIA_disj : Disjoint Iset A := by
      rw [Finset.disjoint_left]
      intro j hjI hjA
      obtain ⟨m, hm1, hm2⟩ := (Finset.mem_filter.mp hjI).2
      obtain ⟨idx, rfl⟩ := hmem_getA j hjA
      have h1 : 2 * m.val < idx.val := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with h | h
        · exact absurd (lt_trans (hgetA_mono idx ⟨2 * m.val,
          by omega⟩ (by simpa [Fin.lt_def] using h)) hm1)
            (lt_irrefl _)
        · have hEq : idx = ⟨2 * m.val, by omega⟩ := Fin.ext h
          exact absurd (congrArg getA hEq ▸ hm1) (lt_irrefl _)
      have h2 : idx.val < 2 * m.val + 1 := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with h | h
        · exact absurd (lt_trans hm2 (hgetA_mono ⟨2 * m.val + 1, by omega⟩ idx
            (by simpa [Fin.lt_def] using h))) (lt_irrefl _)
        · have hEq : (⟨2 * m.val + 1, by omega⟩ : Fin (2 * r)) = idx := Fin.ext h
          exact absurd (congrArg getA hEq ▸ hm2) (lt_irrefl _)
      omega
    have hWA_disj : Disjoint W A := Finset.disjoint_of_subset_left hWS disjoint_sdiff_self_left
    have hZ_combined :
        (∏ j ∈ Iset, if x j then (-1 : ℂ) else 1) * (∏ j ∈ W, if x j then (-1 : ℂ) else 1) =
        ∏ j ∈ Aᶜ, if P j = .Z then (if x j then (-1 : ℂ) else 1) else 1 := by
      have hIsub : Iset ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_right.mpr hIA_disj
      have hWsub : W ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_right.mpr hWA_disj
      have h1 : (∏ j ∈ Iset, if x j then (-1 : ℂ) else 1) =
          ∏ j ∈ Aᶜ, if j ∈ Iset then (if x j then (-1 : ℂ) else 1) else 1 := by
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hIsub]
      have h2 : (∏ j ∈ W, if x j then (-1 : ℂ) else 1) =
          ∏ j ∈ Aᶜ, if j ∈ W then (if x j then (-1 : ℂ) else 1) else 1 := by
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hWsub]
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjA : j ∉ A := Finset.mem_compl.mp hj
      have hI_iff : j ∈ Iset ↔
          ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1) = true := by
        simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hinterval_iff j hjA).symm
      by_cases hjS : j ∈ S
      · have hjW : j ∈ W ↔ ((P j == .Z) ≠
            ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1)) := by
          simp [W, hjS, hjA]
        have hnotXY : (P j).isXY = false := by
          by_contra h; exact hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa using h⟩)
        cases hPj : P j <;> simp [hPj] at hnotXY
        · by_cases hI : j ∈ Iset
          · have hI' := hI_iff.mp hI
            have hW' : j ∈ W := hjW.mpr (by simp [hPj, hI'])
            rw [ite_eq_left hI, ite_eq_left hW']; cases x j <;> simp
          · have hI' : ((Finset.univ.filter fun a : Fin n ↦ j < a ∧
            (P a).isXY).card % 2 == 1) = false := by
              cases hb : ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1)
              · rfl
              · exact absurd (hI_iff.mpr hb) hI
            have hW' : j ∉ W := fun h ↦ by have := hjW.mp h; simp [hPj, hI'] at this
            rw [ite_eq_right hI, ite_eq_right hW']; simp
        · by_cases hI : j ∈ Iset
          · have hI' := hI_iff.mp hI
            have hW' : j ∉ W := fun h ↦ by have := hjW.mp h; simp [hPj, hI'] at this
            rw [ite_eq_left hI, ite_eq_right hW', mul_one, ite_eq_left rfl]
          · have hI' : ((Finset.univ.filter fun a : Fin n ↦ j < a ∧
            (P a).isXY).card % 2 == 1) = false := by
              cases hb : ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1)
              · rfl
              · exact absurd (hI_iff.mpr hb) hI
            have hW' : j ∈ W := hjW.mpr (by simp [hPj, hI'])
            rw [ite_eq_right hI, ite_eq_left hW', one_mul, ite_eq_left rfl]
      · have hW' : j ∉ W := fun h ↦ hjS (Finset.mem_sdiff.mp (hWS h)).1
        have hPj := hout j hjS
        rw [ite_eq_right hW', mul_one]
        by_cases hI : j ∈ Iset
        · have hI' := hI_iff.mp hI
          rw [hI', ite_eq_left rfl] at hPj
          simp [hI, hPj]
        · have hI' : ((Finset.univ.filter fun a : Fin n ↦ j < a ∧
          (P a).isXY).card % 2 == 1) = false := by
            cases hb : ((Finset.univ.filter fun a : Fin n ↦ j < a ∧ (P a).isXY).card % 2 == 1)
            · rfl
            · exact absurd (hI_iff.mpr hb) hI
          rw [hI'] at hPj; simp [hI, hPj]
    rw [mul_assoc, hZ_combined]
    have hsplit_univ :
        (∏ j : Fin n,
          match P j with
          | .I => (1 : ℂ)
          | .X => 1
          | .Y => if x j then -Complex.I else Complex.I
          | .Z => if x j then -1 else 1) =
        (∏ j ∈ A, if P j = .Y then (if x j then -Complex.I else Complex.I) else 1) *
        (∏ j ∈ Aᶜ, if P j = .Z then (if x j then (-1 : ℂ) else 1) else 1) := by
      have hdA : Disjoint A Aᶜ :=
        Finset.disjoint_left.mpr fun j hj h ↦ Finset.mem_compl.mp h hj
      rw [show (Finset.univ : Finset (Fin n)) = A ∪ Aᶜ from (Finset.union_compl A).symm,
        Finset.prod_union hdA]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hxy : (P j).isXY = true := (Finset.mem_filter.mp hj).2
        cases hPj : P j <;> simp [hPj] at hxy ⊢
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hnotXY : (P j).isXY = false := by
          by_contra h
          exact Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa using h⟩)
        cases hPj : P j <;> simp [hPj] at hnotXY ⊢
    exact hsplit_univ.symm
  exact congrArg Subtype.val heqU

/-- Section 2.3 CAR LCU reduction theorem: every Hermitian even-degree `k`-spin-orbital fermionic
Hamiltonian `H` admits a nonnegative real linear combination of `CanonicalFermionicPauliTerm n k`
unitaries. -/
theorem fermionicHamiltonian_lcu_decomp {n k : ℕ} (H : FermionicHamiltonian n k) :
    ∃ terms : List (ℝ × CanonicalFermionicPauliTerm n k),
      (∀ t ∈ terms, 0 ≤ t.1) ∧
      H.toMatrix = (terms.map fun t ↦ (t.1 : ℂ) • t.2.toUnitary.1).sum := by
  classical
  have hexp : ∀ t ∈ H.terms, ∃ c : (Fin n → Pauli1) → ℂ,
      t.1 • t.2.toMatrix = ∑ P : Fin n → Pauli1, c P • pauliStringMat P ∧
      ∀ P, c P ≠ 0 → IsFermionicPauliString k P := by
    intro t ht
    obtain ⟨c₀, hc₀_eq, hc₀_supp⟩ := monomial_pauli_expansion t.2
    refine ⟨fun P ↦ t.1 * c₀ P, ?_, ?_⟩
    · rw [hc₀_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ by rw [smul_smul]
    · intro P hP
      have hc0 : c₀ P ≠ 0 := right_ne_zero_of_mul hP
      obtain ⟨hpar, hxy, hout⟩ := hc₀_supp P hc0
      rw [H.even_degree t ht] at hpar
      exact ⟨t.2.sites, H.max_sites t ht, hpar, hxy, hout⟩
  have hsum_all : ∀ (l : List (ℂ × FermionMonomial n)),
      (∀ t ∈ l, t ∈ H.terms) →
      ∃ c : (Fin n → Pauli1) → ℂ,
        (l.map fun t ↦ t.1 • t.2.toMatrix).sum = ∑ P : Fin n → Pauli1, c P • pauliStringMat P ∧
        ∀ P, c P ≠ 0 → IsFermionicPauliString k P := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨fun _ ↦ 0, by simp, fun _ h ↦ absurd rfl h⟩
    | cons t ts ih =>
      intro hmem
      obtain ⟨c₁, hc₁_eq, hc₁_supp⟩ := hexp t (hmem t List.mem_cons_self)
      obtain ⟨c₂, hc₂_eq, hc₂_supp⟩ := ih (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
      refine ⟨fun P ↦ c₁ P + c₂ P, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hc₁_eq, hc₂_eq, add_smul, Finset.sum_add_distrib]
      · intro P hP
        by_cases h1 : c₁ P = 0
        · apply hc₂_supp P; simpa [h1] using hP
        · exact hc₁_supp P h1
  obtain ⟨c, hc_eq, hc_supp⟩ := hsum_all H.terms (fun _ h ↦ h)
  have hreal : ∀ P : Fin n → Pauli1, (c P).im = 0 := by
    intro P
    have hH : star (∑ Q : Fin n → Pauli1, c Q • pauliStringMat Q) =
        ∑ Q : Fin n → Pauli1, c Q • pauliStringMat Q := by
      rw [← hc_eq]; exact H.hermitian
    have hst := pauliString_coeff_real_of_hermitian c hH P
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  let supp : Finset (Fin n → Pauli1) := Finset.univ.filter fun P ↦ c P ≠ 0
  have hbuild : ∀ (s : Finset (Fin n → Pauli1)), s ⊆ supp →
      ∃ terms : List (ℝ × CanonicalFermionicPauliTerm n k),
        (∀ t ∈ terms, 0 ≤ t.1) ∧
        (∑ P ∈ s, c P • pauliStringMat P) =
          (terms.map fun t ↦ (t.1 : ℂ) • t.2.toUnitary.1).sum := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _; exact ⟨[], by simp, by simp⟩
    | insert P s hPs ih =>
      intro hsub
      obtain ⟨ts, hts_nonneg, hts_eq⟩ := ih (Finset.Subset.trans (Finset.subset_insert P s) hsub)
      have hPne : c P ≠ 0 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self P s))).2
      have hPf : IsFermionicPauliString k P := hc_supp P hPne
      let sgn : Bool := decide ((c P).re < 0)
      obtain ⟨T, hT⟩ := exists_canonicalTerm_of_isFermionicPauliString sgn P hPf
      refine ⟨(|(c P).re|, T) :: ts, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact abs_nonneg _
        · exact hts_nonneg t ht'
      · rw [Finset.sum_insert hPs, hts_eq, List.map_cons, List.sum_cons, hT, smul_smul]
        congr 1; congr 1
        have hcP : c P = ((c P).re : ℂ) := Complex.ext rfl (by simp [hreal P])
        conv_lhs => rw [hcP]
        by_cases hneg : (c P).re < 0
        · simp only [sgn, decide_eq_true_iff.mpr hneg, ↓reduceIte, abs_of_neg hneg]
          push_cast; ring
        · simp only [sgn, decide_eq_false_iff_not.mpr hneg, Bool.false_eq_true, ↓reduceIte,
            abs_of_nonneg (not_lt.mp hneg), mul_one]
  obtain ⟨terms, hnonneg, heq⟩ := hbuild supp (Finset.Subset.refl supp)
  refine ⟨terms, hnonneg, ?_⟩
  rw [FermionicHamiltonian.toMatrix, hc_eq, ← heq]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun P _ hPn ↦ ?_
  have hc0 : c P = 0 := by
    by_contra hne; exact hPn (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hne⟩)
  simp [hc0]

/-! ### LCU `Select(H)` unitary operator (Eq. (1) and Section 2 basis-state criterion) -/

/-- The multiply-controlled LCU unitary `Select(H) := ∑_ℓ |ℓ⟩⟨ℓ| ⊗ H_ℓ` of Eq. (1) on `m + n`
qubits (`m`-qubit selection register and `n`-qubit system register). -/
noncomputable def selectUnitary {m n : ℕ}
    (H : (Fin m → Bool) → unitaryGroup (Fin n → Bool) ℂ) :
    unitaryGroup (Fin (m + n) → Bool) ℂ :=
  let M : Matrix (Fin (m + n) → Bool) (Fin (m + n) → Bool) ℂ :=
    Matrix.of fun y x ↦
      if (fun i : Fin m ↦ y (Fin.castAdd n i)) = (fun i : Fin m ↦ x (Fin.castAdd n i)) then
        (H (fun i : Fin m ↦ x (Fin.castAdd n i))).1
          (fun j : Fin n ↦ y (Fin.natAdd m j)) (fun j : Fin n ↦ x (Fin.natAdd m j))
      else 0
  ⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Matrix.star_apply, Matrix.of_apply]
    by_cases hsel : (fun i : Fin m ↦ y (Fin.castAdd n i)) = (fun i : Fin m ↦ x (Fin.castAdd n i))
    · let ℓ : Fin m → Bool := fun i ↦ x (Fin.castAdd n i)
      have hsum :
          (∑ z : Fin (m + n) → Bool,
            (if (fun i ↦ y (Fin.castAdd n i)) = (fun i ↦ z (Fin.castAdd n i)) then
              (H (fun i ↦ z (Fin.castAdd n i))).1 (fun j ↦ y (Fin.natAdd m j))
                (fun j ↦ z (Fin.natAdd m j)) else 0) *
            star (if (fun i ↦ x (Fin.castAdd n i)) = (fun i ↦ z (Fin.castAdd n i)) then
              (H (fun i ↦ z (Fin.castAdd n i))).1 (fun j ↦ x (Fin.natAdd m j))
                (fun j ↦ z (Fin.natAdd m j)) else 0)) =
          ∑ φ : Fin n → Bool,
            (H ℓ).1 (fun j ↦ y (Fin.natAdd m j)) φ *
            star ((H ℓ).1 (fun j ↦ x (Fin.natAdd m j)) φ) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.append ℓ)) (Finset.subset_univ _)]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun φ _ ↦ ?_
            have hL : (fun i : Fin m ↦ Fin.append ℓ φ (Fin.castAdd n i)) = ℓ :=
              funext fun i ↦ Fin.append_left ℓ φ i
            have hR : (fun j : Fin n ↦ Fin.append ℓ φ (Fin.natAdd m j)) = φ :=
              funext fun j ↦ Fin.append_right ℓ φ j
            rw [hL, hR, ite_eq_left hsel, ite_eq_left rfl]
          · intro φ₁ _ φ₂ _ h
            funext j; have := congrFun h (Fin.natAdd m j); simpa [Fin.append_right] using this
        · intro z _ hz
          by_cases hzℓ : (fun i : Fin m ↦ z (Fin.castAdd n i)) = ℓ
          · exfalso; apply hz
            refine Finset.mem_image.mpr ⟨fun j ↦ z (Fin.natAdd m j), Finset.mem_univ _, ?_⟩
            funext w
            by_cases hw : w.val < m
            · have : w = Fin.castAdd n ⟨w.val, hw⟩ := Fin.ext rfl
              rw [this, Fin.append_left, ← congrFun hzℓ ⟨w.val, hw⟩]
            · have : w = Fin.natAdd m ⟨w.val - m, by omega⟩ := Fin.ext (by simp; omega)
              rw [this, Fin.append_right]
          · rw [ite_eq_right (Ne.symm hzℓ), star_zero, mul_zero]
      rw [hsum]
      have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (H ℓ).2)
        (fun j ↦ y (Fin.natAdd m j))) (fun j ↦ x (Fin.natAdd m j))
      rw [Matrix.mul_apply, Matrix.one_apply] at hU
      simp only [Matrix.star_apply] at hU
      rw [hU]
      have hiff : (fun j : Fin n ↦ y (Fin.natAdd m j)) = (fun j : Fin n ↦ x (Fin.natAdd m j)) ↔
          y = x := by
        constructor
        · intro h; funext w
          by_cases hw : w.val < m
          · have : w = Fin.castAdd n ⟨w.val, hw⟩ := Fin.ext rfl
            rw [this]; exact congrFun hsel ⟨w.val, hw⟩
          · have : w = Fin.natAdd m ⟨w.val - m, by omega⟩ := Fin.ext (by simp; omega)
            rw [this]; exact congrFun h ⟨w.val - m, by omega⟩
        · intro h; subst h; rfl
      rw [if_congr hiff rfl rfl]
    · have hne : y ≠ x := fun h ↦ hsel (by subst h; rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : (fun i : Fin m ↦ y (Fin.castAdd n i)) = (fun i : Fin m ↦ z (Fin.castAdd n i))
      · have h2 : (fun i : Fin m ↦ x (Fin.castAdd n i)) ≠ (fun i : Fin m ↦ z (Fin.castAdd n i)) :=
          fun h ↦ hsel (h1.trans h.symm)
        rw [ite_eq_right h2, star_zero, mul_zero]
      · rw [ite_eq_right h1, zero_mul]⟩

/-- Action of `selectUnitary H` on a computational basis state `|ℓ⟩ ⊗ |φ⟩`. -/
theorem selectUnitary_eval_ket {m n : ℕ}
    (H : (Fin m → Bool) → unitaryGroup (Fin n → Bool) ℂ)
    (ℓ : Fin m → Bool) (φ : Fin n → Bool) (y : Fin (m + n) → Bool) :
    (unitaryEquiv (selectUnitary H) (ket (Fin.append ℓ φ))).ofLp y =
      if (fun i : Fin m ↦ y (Fin.castAdd n i)) = ℓ then
        (H ℓ).1 (fun j : Fin n ↦ y (Fin.natAdd m j)) φ
      else 0 := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, selectUnitary, Matrix.of_apply]
  have hL : (fun i : Fin m ↦ Fin.append ℓ φ (Fin.castAdd n i)) = ℓ :=
    funext fun i ↦ Fin.append_left ℓ φ i
  have hR : (fun j : Fin n ↦ Fin.append ℓ φ (Fin.natAdd m j)) = φ :=
    funext fun j ↦ Fin.append_right ℓ φ j
  rw [hL, hR]

/-- Section 2 basis-state criterion (line 123): a unitary `U` on `m + n` qubits equals
`selectUnitary H` if and only if it agrees on every computational basis state `|ℓ⟩ ⊗ |φ⟩`. -/
theorem eq_selectUnitary_of_eval_basis {m n : ℕ}
    (U : unitaryGroup (Fin (m + n) → Bool) ℂ)
    (H : (Fin m → Bool) → unitaryGroup (Fin n → Bool) ℂ)
    (h : ∀ (ℓ : Fin m → Bool) (φ : Fin n → Bool),
      unitaryEquiv U (ket (Fin.append ℓ φ)) =
        unitaryEquiv (selectUnitary H) (ket (Fin.append ℓ φ))) :
    U = selectUnitary H := by
  apply unitary_eq_of_eval_ket
  intro z
  have hz : z = Fin.append (fun i : Fin m ↦ z (Fin.castAdd n i))
      (fun j : Fin n ↦ z (Fin.natAdd m j)) := by
    funext w
    by_cases hw : w.val < m
    · have : w = Fin.castAdd n ⟨w.val, hw⟩ := Fin.ext rfl
      rw [this, Fin.append_left]
    · have : w = Fin.natAdd m ⟨w.val - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [this, Fin.append_right]
  rw [hz]
  exact h _ _

end Papers.arxiv_2004_04170
