module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_08357.FockInner

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit Highest-Weight Vectors in Harmonic Spaces `ℋ_k`

Constructs the explicit highest-weight vectors `harmHwVec n k` in the harmonic homogeneous spaces
`ℋ_k` (`0 ≤ k ≤ 2n + 1`) for `osp(1|2n)`, proves their harmonicity, Cartan weight, annihilation by
positive root vectors, parity homogeneity, and non-vanishing under the super-Hermitian
Bargmann–Fock pairing `superFockInner`, supporting Lemma 2.2 (`HkIrred`) in Section 2 of
Dene Lepine, *Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
`\frak{osp}(1|2n)`* (`CdCalculation.tex`, `arXiv:2011.08357v1`).

## Main declarations

- `pairElem`, `prefixSet`, `prefixProd`, `upperSet`, `pairSet`, `harmHwCoeff`, `pairProd`,
  `pairTerm`, `harmHwVec`.
- `harmHwVec_ne_zero`, `harmHwVec_mem_harmonicHomog`, `harmHwVec_isWeightVec`,
  `harmHwVec_isAnnihilatedByPosRoots`, `harmHwVec_isHighestWeightVec`,
  `harmHwVec_isHomogeneous_parity`, `superFockInner_harmHwVec_self_ne_zero`.

## Source correspondence

- §2 (`lines 219–224`, `HkIrred`): `harmHwVec`, `harmHwVec_mem_harmonicHomog`,
  `harmHwVec_isHighestWeightVec`, `superFockInner_harmHwVec_self_ne_zero`.
-/

public section

open scoped DirectSum TensorProduct Matrix ComplexConjugate

namespace Papers.arxiv_2011_08357

/-! ### Explicit highest-weight vectors `harmHwVec n k` in `ℋ_k` -/

/-- Even nilpotent pair element `x_{j+n} x_j` in `SuperPoly n`. -/
noncomputable def pairElem (n : ℕ) (j : Fin n) : SuperPoly n :=
  genX n (oddCoord₂ j) * genX n (oddCoord₁ j)

/-- Definitional expansion of `pairElem`. -/
theorem pairElem_def (n : ℕ) (j : Fin n) :
    pairElem n j = genX n (oddCoord₂ j) * genX n (oddCoord₁ j) := by rfl

/-- Exterior index set `{x_0, ..., x_{m-1}}` of length `min m n`. -/
def prefixSet (n m : ℕ) : Finset (Fin (2 * n)) :=
  (Finset.univ.filter fun j : Fin n ↦ j.val < m).image oddCoord₁

/-- Definitional expansion of `prefixSet`. -/
theorem prefixSet_def (n m : ℕ) :
    prefixSet n m = (Finset.univ.filter fun j : Fin n ↦ j.val < m).image oddCoord₁ := by rfl

/-- Prefix monomial `x_0 ⋯ x_{m-1}` in `SuperPoly n`. -/
noncomputable def prefixProd (n m : ℕ) : SuperPoly n := monom n 0 (prefixSet n m)

/-- Definitional expansion of `prefixProd`. -/
theorem prefixProd_def (n m : ℕ) : prefixProd n m = monom n 0 (prefixSet n m) := by rfl

/-- Tail index set `{j : Fin n | m ≤ j}`. -/
def upperSet (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ m ≤ j.val

/-- Definitional expansion of `upperSet`. -/
theorem upperSet_def (n m : ℕ) :
    upperSet n m = Finset.univ.filter fun j : Fin n ↦ m ≤ j.val := by rfl

/-- Combined exterior support of `prefixProd n m` and `pairProd n T`. -/
def pairSet (n m : ℕ) (T : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  prefixSet n m ∪ T.image oddCoord₁ ∪ T.image oddCoord₂

/-- Definitional expansion of `pairSet`. -/
theorem pairSet_def (n m : ℕ) (T : Finset (Fin n)) :
    pairSet n m T = prefixSet n m ∪ T.image oddCoord₁ ∪ T.image oddCoord₂ := by rfl

/-- Recursive coefficient `c_t` of the highest-weight vector `harmHwVec n k`. -/
def harmHwCoeff (k m : ℕ) : ℕ → ℂ
  | 0 => 1
  | t + 1 => -(((k - m - 2 * t : ℕ) : ℂ)) * harmHwCoeff k m t

/-- Base case of `harmHwCoeff`. -/
@[simp] theorem harmHwCoeff_zero (k m : ℕ) : harmHwCoeff k m 0 = 1 := by rfl

/-- Step recurrence for `harmHwCoeff`. -/
@[simp] theorem harmHwCoeff_succ (k m t : ℕ) :
    harmHwCoeff k m (t + 1) = -(((k - m - 2 * t : ℕ) : ℂ)) * harmHwCoeff k m t := by rfl

theorem commute_of_mem_parity_zero {n : ℕ} {a : SuperPoly n}
    (ha : a ∈ superPolyParityGrading n 0) (b : SuperPoly n) : Commute a b := by
  induction b using superPoly_induction with
  | h0 => exact Commute.zero_right a
  | hsmul c u hu => exact hu.smul_right c
  | hadd u v hu hv => exact hu.add_right hv
  | hmon d S =>
    have h := Superalgebra.IsSuperCommutative.supercommutator_eq_zero
      (𝒜 := superPolyParityGrading n) ha (monom_mem_superPolyParityGrading n d S)
    rw [Superalgebra.supercommutator_zero_left] at h; exact sub_eq_zero.mp h

private lemma anticomm_of_mem_parity_one {n : ℕ} {a b : SuperPoly n}
    (ha : a ∈ superPolyParityGrading n 1) (hb : b ∈ superPolyParityGrading n 1) :
    a * b = -(b * a) := by
  have h := Superalgebra.IsSuperCommutative.supercommutator_eq_zero
    (𝒜 := superPolyParityGrading n) ha hb
  rw [Superalgebra.supercommutator_one_one] at h; exact eq_neg_of_add_eq_zero_left h

theorem pairElem_mem_parity_zero (n : ℕ) (j : Fin n) :
    pairElem n j ∈ superPolyParityGrading n 0 := by
  have h := superPolyParityGrading_mul_mem (genX_mem_superPolyParityGrading n (oddCoord₂ j))
    (genX_mem_superPolyParityGrading n (oddCoord₁ j))
  rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h

/-- Order-independent product `∏_{j ∈ T} x_{j+n} x_j` of commuting even pair elements. -/
noncomputable def pairProd (n : ℕ) (T : Finset (Fin n)) : SuperPoly n :=
  T.noncommProd (pairElem n) fun i _ _ _ _ ↦
    commute_of_mem_parity_zero (pairElem_mem_parity_zero n i) _

/-- Empty product `pairProd n ∅ = 1`. -/
theorem pairProd_empty (n : ℕ) : pairProd n ∅ = 1 := by exact Finset.noncommProd_empty _ _

private lemma pairProd_insert (n : ℕ) {i : Fin n} {T : Finset (Fin n)} (hi : i ∉ T) :
    pairProd n (insert i T) = pairElem n i * pairProd n T :=
  Finset.noncommProd_insert_of_notMem T i (pairElem n) _ hi

private lemma pairProd_mem_parity_zero (n : ℕ) (T : Finset (Fin n)) :
    pairProd n T ∈ superPolyParityGrading n 0 := by
  classical
  induction T using Finset.induction with
  | empty => rw [pairProd_empty, ← monom_zero_empty]; exact monom_mem_superPolyParityGrading n 0 ∅
  | insert j T hj ih =>
    rw [pairProd_insert n hj]
    have h := superPolyParityGrading_mul_mem (pairElem_mem_parity_zero n j) ih
    rwa [add_zero] at h

/-- Basis term `prefixProd n m * (y^a * ∏_{j ∈ T} pairElem n j)`. -/
noncomputable def pairTerm (n m a : ℕ) (T : Finset (Fin n)) : SuperPoly n :=
  prefixProd n m * (genY n ^ a * pairProd n T)

/-- Definitional expansion of `pairTerm`. -/
theorem pairTerm_def (n m a : ℕ) (T : Finset (Fin n)) :
    pairTerm n m a T = prefixProd n m * (genY n ^ a * pairProd n T) := by rfl

/-- Explicit highest-weight vector in `ℋ_k` (`0 ≤ k ≤ 2n + 1`) of weight
`λ_k = ∑_{j < min (2n + 1 - k) k} δ_j`. -/
noncomputable def harmHwVec (n k : ℕ) : SuperPoly n :=
  if k ≤ n then prefixProd n k
  else
    let m := 2 * n + 1 - k
    prefixProd n m * ∑ T ∈ (upperSet n m).powerset,
      harmHwCoeff k m T.card • (genY n ^ (k - m - 2 * T.card) * pairProd n T)

/-- Definitional expansion of `harmHwVec` in the low-degree regime `k ≤ n`. -/
theorem harmHwVec_of_le {n k : ℕ} (hle : k ≤ n) : harmHwVec n k = prefixProd n k := by
  rw [harmHwVec, ite_eq_left_iff.mpr fun h ↦ absurd hle h]

/-- Every power `genY n ^ a` lies in the even part `superPolyParityGrading n 0`. -/
theorem genY_pow_mem_parity_zero (n a : ℕ) : genY n ^ a ∈ superPolyParityGrading n 0 := by
  induction a with
  | zero => rw [pow_zero, ← monom_zero_empty]; exact monom_mem_superPolyParityGrading n 0 ∅
  | succ a ih =>
    rw [pow_succ]
    have h := superPolyParityGrading_mul_mem ih (genY_mem_superPolyParityGrading n)
    rwa [add_zero] at h

private lemma genY_pow_mul_monom (n a b : ℕ) (S : Finset (Fin (2 * n))) :
    genY n ^ a * monom n b S = monom n (a + b) S := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, ih, ← mulY_apply, mulY_monom, Nat.succ_add]

private lemma card_prefixSet {n m : ℕ} (hm : m ≤ n) : (prefixSet n m).card = m := by
  rw [prefixSet, Finset.card_image_of_injective _ fun _ _ h ↦ oddCoord₁_inj h]
  have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < m).card = (Finset.range m).card :=
    Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- Cardinality of `upperSet n m` for `m ≤ n`. -/
theorem card_upperSet {n m : ℕ} (hm : m ≤ n) : (upperSet n m).card = n - m := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.val < m) (upperSet n m) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : (Finset.univ.filter fun j : Fin n ↦ j.val < m) ∪ upperSet n m = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, upperSet,
      iff_true]; omega
  have h1 : (Finset.univ.filter fun j : Fin n ↦ j.val < m).card = m :=
    (Finset.card_image_of_injective _ fun _ _ h ↦ oddCoord₁_inj h).symm.trans (card_prefixSet hm)
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, h1] at htot; omega

/-- Membership of `oddCoord₁ j` in `pairSet n m T`. -/
theorem mem_pairSet_oddCoord₁ {n m : ℕ} {T : Finset (Fin n)} (j : Fin n) :
    oddCoord₁ j ∈ pairSet n m T ↔ j.val < m ∨ j ∈ T := by
  simp only [pairSet, prefixSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨r, hr, h⟩ | ⟨r, hr, h⟩) | ⟨r, _, h⟩)
    · exact Or.inl (oddCoord₁_inj h ▸ hr)
    · exact Or.inr (oddCoord₁_inj h ▸ hr)
    · exact absurd h.symm (oddCoord₁_ne_oddCoord₂ j r)
  · rintro (hj | hj)
    · exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)

/-- Membership of `oddCoord₂ j` in `pairSet n m T`. -/
theorem mem_pairSet_oddCoord₂ {n m : ℕ} {T : Finset (Fin n)} (j : Fin n) :
    oddCoord₂ j ∈ pairSet n m T ↔ j ∈ T := by
  simp only [pairSet, prefixSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨r, _, h⟩ | ⟨r, _, h⟩) | ⟨r, hr, h⟩)
    · exact absurd h (oddCoord₁_ne_oddCoord₂ r j)
    · exact absurd h (oddCoord₁_ne_oddCoord₂ r j)
    · exact oddCoord₂_inj h ▸ hr
  · exact fun hj ↦ Or.inr ⟨j, hj, rfl⟩

/-- Injectivity of `pairSet n m` in the subset `T`. -/
theorem pairSet_inj {n m : ℕ} {T₁ T₂ : Finset (Fin n)}
    (h : pairSet n m T₁ = pairSet n m T₂) : T₁ = T₂ :=
  Finset.ext fun j ↦ by rw [← mem_pairSet_oddCoord₂ (m := m), h, mem_pairSet_oddCoord₂]

/-- Cardinality of `pairSet n m T` when `m ≤ n` and `T ⊆ upperSet n m`. -/
theorem card_pairSet {n m : ℕ} (hm : m ≤ n) {T : Finset (Fin n)} (hT : T ⊆ upperSet n m) :
    (pairSet n m T).card = m + 2 * T.card := by
  have hd1 : Disjoint (prefixSet n m) (T.image oddCoord₁) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, hj, h⟩
      have := oddCoord₁_inj h; have := (Finset.mem_filter.mp hi).2
      have := (Finset.mem_filter.mp (hT hj)).2; omega
  have hd2 : Disjoint (prefixSet n m ∪ T.image oddCoord₁) (T.image oddCoord₂) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h | h <;>
        (rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact oddCoord₁_ne_oddCoord₂ i j hi)
  rw [pairSet, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    card_prefixSet hm, Finset.card_image_of_injective _ fun _ _ h ↦ oddCoord₁_inj h,
    Finset.card_image_of_injective _ fun _ _ h ↦ oddCoord₂_inj h]; omega

private lemma monomWeight_pairSet {n m : ℕ} {T : Finset (Fin n)} (hT : T ⊆ upperSet n m)
    (i : Fin n) : monomWeight n (pairSet n m T) i = if i.val < m then 1 else 0 := by
  simp only [monomWeight_def, mem_pairSet_oddCoord₁, mem_pairSet_oddCoord₂]
  by_cases hi : i.val < m
  · have hni : i ∉ T := fun h ↦ by have := (Finset.mem_filter.mp (hT h)).2; omega
    simp [hi, hni]
  · by_cases hmem : i ∈ T <;> simp [hi, hmem]

/-- Every `pairTerm n m a T` with `T ⊆ upperSet n m` is a `±1`-multiple of a basis monomial. -/
theorem pairTerm_eq_unit_smul_monom {n m a : ℕ} {T : Finset (Fin n)} (hT : T ⊆ upperSet n m) :
    ∃ ε : ℤˣ, pairTerm n m a T = ((ε : ℤ) : ℂ) • monom n a (pairSet n m T) := by
  classical
  induction T using Finset.induction with
  | empty =>
    refine ⟨1, ?_⟩
    rw [pairTerm, pairProd_empty, mul_one,
      (commute_of_mem_parity_zero (genY_pow_mem_parity_zero n a) _).eq.symm, prefixProd,
      genY_pow_mul_monom, add_zero, pairSet, Finset.image_empty, Finset.image_empty,
      Finset.union_empty, Finset.union_empty, Units.val_one, Int.cast_one, one_smul]
  | insert j T hj ih =>
    have hTsub : T ⊆ upperSet n m := Finset.Subset.trans (Finset.subset_insert j T) hT
    have hj_ge : m ≤ j.val := (Finset.mem_filter.mp (hT (Finset.mem_insert_self j T))).2
    obtain ⟨ε, hε⟩ := ih hTsub
    have hstep : pairTerm n m a (insert j T) = pairElem n j * pairTerm n m a T := by
      rw [pairTerm, pairProd_insert n hj, pairTerm, ← mul_assoc, ← mul_assoc]
      have hcomm := (commute_of_mem_parity_zero (pairElem_mem_parity_zero n j)
        (prefixProd n m * genY n ^ a)).eq.symm
      rw [← mul_assoc (prefixProd n m), hcomm, mul_assoc, mul_assoc]
    have h1 : oddCoord₁ j ∉ pairSet n m T := by
      rw [mem_pairSet_oddCoord₁]; push Not; exact ⟨by omega, hj⟩
    have h2 : oddCoord₂ j ∉ insert (oddCoord₁ j) (pairSet n m T) := by
      simp only [Finset.mem_insert, mem_pairSet_oddCoord₂]
      rintro (h | h)
      · exact oddCoord₁_ne_oddCoord₂ j j h.symm
      · exact hj h
    have hset : insert (oddCoord₂ j) (insert (oddCoord₁ j) (pairSet n m T)) =
        pairSet n m (insert j T) := by
      ext x; simp only [pairSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | (h | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
        · exact Or.inr ⟨j, Or.inl rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨j, Or.inl rfl, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨a, Or.inr ha, rfl⟩)
        · exact Or.inr ⟨a, Or.inr ha, rfl⟩
      · rintro ((h | ⟨a, rfl | ha, rfl⟩) | ⟨a, rfl | ha, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ha, rfl⟩)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
    refine ⟨ε * (-1 : ℤˣ) ^ ((pairSet n m T).filter (· < oddCoord₁ j)).card *
        (-1 : ℤˣ) ^ (((insert (oddCoord₁ j) (pairSet n m T)).filter (· < oddCoord₂ j)).card), ?_⟩
    rw [hstep, hε, mul_smul_comm, pairElem, mul_assoc, ← mulX_apply, ← mulX_apply, mulX_monom,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1, ← Int.cast_smul_eq_zsmul ℂ, map_smul, mulX_monom,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2, ← Int.cast_smul_eq_zsmul ℂ, hset, smul_smul,
      smul_smul]
    congr 1; push_cast; ring

private lemma derivY_pairTerm {n m a : ℕ} (T : Finset (Fin n)) :
    derivY n (pairTerm n m a T) = if a = 0 then 0 else (a : ℂ) • pairTerm n m (a - 1) T := by
  have hpre : derivY n (prefixProd n m) = 0 := by rw [prefixProd, derivY_monom]; simp
  have hprod : derivY n (pairProd n T) = 0 := by
    classical
    induction T using Finset.induction with
    | empty => rw [pairProd_empty, ← monom_zero_empty, derivY_monom]; simp
    | insert j T hj ih =>
      rw [pairProd_insert n hj, (isSuperderivation_derivY n).leibniz (pairElem_mem_parity_zero n j),
        ih, mul_zero, smul_zero, add_zero, pairElem,
        (isSuperderivation_derivY n).leibniz (genX_mem_superPolyParityGrading n _)]
      have hg : ∀ c, derivY n (genX n c) = 0 := fun c ↦ by rw [genX_eq_monom, derivY_monom]; simp
      rw [hg, hg, zero_mul, mul_zero, smul_zero, add_zero, zero_mul]
  have heq : ∀ k, genY n ^ k = monom n k ∅ := fun k ↦ by
    rw [← mul_one (genY n ^ k), ← monom_zero_empty, genY_pow_mul_monom, add_zero]
  have hy : derivY n (genY n ^ a) = if a = 0 then 0 else (a : ℂ) • genY n ^ (a - 1) := by
    rw [heq a, derivY_monom]; split_ifs with ha
    · rfl
    · rw [heq (a - 1)]
  have hpre_par : prefixProd n m ∈ superPolyParityGrading n ((prefixSet n m).card : ZMod 2) :=
    monom_mem_superPolyParityGrading n 0 (prefixSet n m)
  rw [pairTerm, (isSuperderivation_derivY n).leibniz hpre_par, hpre, zero_mul, zero_add,
    Superalgebra.koszulSign_zero_left, one_smul,
    (isSuperderivation_derivY n).leibniz (genY_pow_mem_parity_zero n a), hprod, mul_zero,
    smul_zero, add_zero, hy]
  split_ifs
  · simp
  · rw [pairTerm, smul_mul_assoc, mul_smul_comm]

private lemma superPoly_mul_neg {n : ℕ} (a b : SuperPoly n) : a * (-b) = -(a * b) := by
  rw [← neg_one_smul ℂ b, mul_smul_comm, neg_one_smul]

private lemma superPoly_neg_mul {n : ℕ} (a b : SuperPoly n) : (-a) * b = -(a * b) := by
  rw [← neg_one_smul ℂ a, smul_mul_assoc, neg_one_smul]

private lemma koszulSign_smul_eq {n : ℕ} (d e : ZMod 2) (x : SuperPoly n) :
    Superalgebra.koszulSign d e • x = ((Superalgebra.koszulSign d e : ℤ) : ℂ) • x := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

private lemma derivX_genX {n : ℕ} (a b : Fin (2 * n)) :
    derivX n a (genX n b) = if a = b then 1 else 0 := by
  rw [genX_eq_monom, derivX_monom]; by_cases h : a = b
  · subst h; simp [Finset.filter_singleton]
  · simp [h]

private lemma derivX_oddCoord₁_pairElem (n : ℕ) (i j : Fin n) :
    derivX n (oddCoord₁ i) (pairElem n j) = if i = j then -genX n (oddCoord₂ j) else 0 := by
  rw [pairElem, (isSuperderivation_derivX n _).leibniz (genX_mem_superPolyParityGrading n _),
    derivX_genX, derivX_genX, ite_eq_right_iff.mpr fun h ↦ absurd h (oddCoord₁_ne_oddCoord₂ i j),
    zero_mul, zero_add, Superalgebra.koszulSign_one_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_zsmul, one_zsmul]
  by_cases h : i = j
  · subst h; simp
  · have hne : oddCoord₁ i ≠ oddCoord₁ j := fun he ↦ h (oddCoord₁_inj he)
    simp [h, hne]

private lemma derivX_oddCoord₂_pairElem (n : ℕ) (i j : Fin n) :
    derivX n (oddCoord₂ i) (pairElem n j) = if i = j then genX n (oddCoord₁ j) else 0 := by
  rw [pairElem, (isSuperderivation_derivX n _).leibniz (genX_mem_superPolyParityGrading n _),
    derivX_genX, derivX_genX, show (if oddCoord₂ i = oddCoord₁ j then (1 : SuperPoly n) else 0) = 0
      from ite_eq_right_iff.mpr fun h ↦ absurd h.symm (oddCoord₁_ne_oddCoord₂ j i),
    mul_zero, smul_zero, add_zero]
  by_cases h : i = j
  · subst h; simp
  · have hne : oddCoord₂ i ≠ oddCoord₂ j := fun he ↦ h (oddCoord₂_inj he)
    simp [h, hne]

private lemma derivX_genY_pow (n : ℕ) (c : Fin (2 * n)) (a : ℕ) :
    derivX n c (genY n ^ a) = 0 := by
  rw [← mul_one (genY n ^ a), ← monom_zero_empty, genY_pow_mul_monom, add_zero, derivX_monom]
  simp

private lemma derivX_oddCoord₁_pairProd (n : ℕ) (i : Fin n) (T : Finset (Fin n)) :
    derivX n (oddCoord₁ i) (pairProd n T) =
      if i ∈ T then -(genX n (oddCoord₂ i) * pairProd n (T.erase i)) else 0 := by
  classical
  induction T using Finset.induction with
  | empty => rw [pairProd_empty, ← monom_zero_empty, derivX_monom]; simp
  | insert j T hj ih =>
    rw [pairProd_insert n hj, (isSuperderivation_derivX n _).leibniz (pairElem_mem_parity_zero n j),
      Superalgebra.koszulSign_zero_right, one_smul, derivX_oddCoord₁_pairElem, ih]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self i T) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj, Finset.erase_insert hj, superPoly_neg_mul,
        mul_zero, add_zero]
    · by_cases hi : i ∈ T
      · simp only [hij, ↓reduceIte, zero_mul, zero_add, hi, Finset.mem_insert, false_or,
          Finset.erase_insert_of_ne (Ne.symm hij),
          pairProd_insert n (fun h ↦ hj (Finset.mem_of_mem_erase h))]
        rw [superPoly_mul_neg, ← mul_assoc,
          (commute_of_mem_parity_zero (pairElem_mem_parity_zero n j) (genX n (oddCoord₂ i))).eq,
          mul_assoc]
      · simp [hij, hi]

private lemma derivX_oddCoord₂_pairProd (n : ℕ) (i : Fin n) (T : Finset (Fin n)) :
    derivX n (oddCoord₂ i) (pairProd n T) =
      if i ∈ T then genX n (oddCoord₁ i) * pairProd n (T.erase i) else 0 := by
  classical
  induction T using Finset.induction with
  | empty => rw [pairProd_empty, ← monom_zero_empty, derivX_monom]; simp
  | insert j T hj ih =>
    rw [pairProd_insert n hj, (isSuperderivation_derivX n _).leibniz (pairElem_mem_parity_zero n j),
      Superalgebra.koszulSign_zero_right, one_smul, derivX_oddCoord₂_pairElem, ih]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self i T) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj, Finset.erase_insert hj, mul_zero, add_zero]
    · by_cases hi : i ∈ T
      · simp only [hij, ↓reduceIte, zero_mul, zero_add, hi, Finset.mem_insert, false_or,
          Finset.erase_insert_of_ne (Ne.symm hij),
          pairProd_insert n (fun h ↦ hj (Finset.mem_of_mem_erase h))]
        rw [← mul_assoc,
          (commute_of_mem_parity_zero (pairElem_mem_parity_zero n j) (genX n (oddCoord₁ i))).eq,
          mul_assoc]
      · simp [hij, hi]

private lemma koszulSign_one_nat (m : ℕ) :
    ((Superalgebra.koszulSign (1 : ZMod 2) (m : ZMod 2) : ℤ) : ℂ) = (-1 : ℂ) ^ m := by
  rw [Superalgebra.koszulSign_eq_ite]
  by_cases hm : (m : ZMod 2) = 0
  · simp [hm, (ZMod.natCast_eq_zero_iff_even.mp hm).neg_one_pow]
  · have hm1 : (m : ZMod 2) = 1 := (zmod2_eq_zero_or_one _).resolve_left hm
    have hodd : Odd m := Nat.not_even_iff_odd.mp fun h ↦ hm (ZMod.natCast_eq_zero_iff_even.mpr h)
    simp [hm1, hodd.neg_one_pow]

/-- Commutation sign for multiplying an odd element `x` across `prefixProd n m`. -/
theorem mul_prefixProd_of_mem_parity_one {n m : ℕ} (hm : m ≤ n) {x : SuperPoly n}
    (hx : x ∈ superPolyParityGrading n 1) :
    x * prefixProd n m = ((-1 : ℂ) ^ m) • (prefixProd n m * x) := by
  have hpre : prefixProd n m ∈ superPolyParityGrading n (m : ZMod 2) := by
    have h := monom_mem_superPolyParityGrading n 0 (prefixSet n m)
    rwa [card_prefixSet hm] at h
  have h := Superalgebra.IsSuperCommutative.supercommutator_eq_zero
    (𝒜 := superPolyParityGrading n) hx hpre
  rw [Superalgebra.supercommutator_def, koszulSign_smul_eq, koszulSign_one_nat] at h
  exact sub_eq_zero.mp h

private lemma derivX_prefixProd_mul {n m : ℕ} (hm : m ≤ n) {c : Fin (2 * n)}
    (hc : c ∉ prefixSet n m) (u : SuperPoly n) :
    derivX n c (prefixProd n m * u) = ((-1 : ℂ) ^ m) • (prefixProd n m * derivX n c u) := by
  have hpre : prefixProd n m ∈ superPolyParityGrading n (m : ZMod 2) := by
    have h := monom_mem_superPolyParityGrading n 0 (prefixSet n m)
    rwa [card_prefixSet hm] at h
  rw [(isSuperderivation_derivX n c).leibniz hpre u, prefixProd, derivX_monom_of_notMem hc,
    zero_mul, zero_add, koszulSign_smul_eq, koszulSign_one_nat]

private lemma derivX_pairTerm_of_notMem {n m a : ℕ} (hm : m ≤ n) {c : Fin (2 * n)}
    (hc : c ∉ prefixSet n m) (T : Finset (Fin n)) :
    derivX n c (pairTerm n m a T) =
      ((-1 : ℂ) ^ m) • (prefixProd n m * (genY n ^ a * derivX n c (pairProd n T))) := by
  rw [pairTerm, derivX_prefixProd_mul hm hc,
    (isSuperderivation_derivX n c).leibniz (genY_pow_mem_parity_zero n a), derivX_genY_pow,
    zero_mul, zero_add, Superalgebra.koszulSign_zero_right, one_smul]

/-- Action of the super Laplace operator `∇^2` on a basis term `pairTerm n m a T`. -/
theorem laplaceOp_pairTerm {n m : ℕ} (hm : m ≤ n) (a : ℕ) {T : Finset (Fin n)}
    (hT : T ⊆ upperSet n m) :
    laplaceOp n (pairTerm n m a T) =
      ((a * (a - 1) : ℕ) : ℂ) • pairTerm n m (a - 2) T +
        ∑ i ∈ T, (2 : ℂ) • pairTerm n m a (T.erase i) := by
  classical
  rw [laplaceOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    derivY_pairTerm]
  have hy2 : derivY n (if a = 0 then 0 else (a : ℂ) • pairTerm n m (a - 1) T) =
      ((a * (a - 1) : ℕ) : ℂ) • pairTerm n m (a - 2) T := by
    rcases a with _ | _ | a
    · simp
    · simp [derivY_pairTerm]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, map_smul,
        derivY_pairTerm, Nat.add_sub_cancel, smul_smul, Nat.cast_mul,
        show a + 1 + 1 - 2 = a by omega]
  have hsum : ∑ i : Fin n, ((2 : ℂ) • (derivX n (oddCoord₂ i) ∘ₗ derivX n (oddCoord₁ i)))
      (pairTerm n m a T) = -(∑ i ∈ T, (2 : ℂ) • pairTerm n m a (T.erase i)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ge : m ≤ i.val := (Finset.mem_filter.mp (hT hi)).2
      have h1 : oddCoord₁ i ∉ prefixSet n m := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩
        have := oddCoord₁_inj heq; have := (Finset.mem_filter.mp hj).2; omega
      have h2 : oddCoord₂ i ∉ prefixSet n m := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨j, _, heq⟩; exact oddCoord₁_ne_oddCoord₂ j i heq
      simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      rw [derivX_pairTerm_of_notMem hm h1, derivX_oddCoord₁_pairProd,
        ite_eq_left_iff.mpr fun h ↦ absurd hi h, superPoly_mul_neg, superPoly_mul_neg, smul_neg,
        map_neg, map_smul, derivX_prefixProd_mul hm h2,
        (isSuperderivation_derivX n (oddCoord₂ i)).leibniz (genY_pow_mem_parity_zero n a),
        derivX_genY_pow, zero_mul, zero_add, Superalgebra.koszulSign_zero_right, one_smul,
        (isSuperderivation_derivX n (oddCoord₂ i)).leibniz (genX_mem_superPolyParityGrading n _),
        derivX_genX, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, derivX_oddCoord₂_pairProd,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_erase i T), mul_zero, smul_zero,
        add_zero, smul_smul, ← pow_add, ← two_mul, pow_mul]
      norm_num; rw [pairTerm, genY_eq_monom]
    · intro i _ hi
      simp only [LinearMap.smul_apply, LinearMap.comp_apply]
      obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := a) hT
      have hni : oddCoord₂ i ∉ pairSet n m T := by rw [mem_pairSet_oddCoord₂]; exact hi
      rw [hε, map_smul, map_smul, derivX_monom]; split_ifs
      · rw [map_zsmul, derivX_monom_of_notMem fun h ↦ hni (Finset.mem_of_mem_erase h),
          smul_zero, smul_zero, smul_zero]
      · simp
  rw [hy2, hsum, sub_neg_eq_add]

/-- Action of the odd positive root vector `ospP n i` on `pairTerm n m a T`. -/
theorem glAction_ospP_pairTerm {n m : ℕ} (hm : m ≤ n) (a : ℕ) {T : Finset (Fin n)}
    (hT : T ⊆ upperSet n m) (i : Fin n) :
    glAction n (ospP n i).1 (pairTerm n m a T) =
      if i.val < m then 0
      else if i ∈ T then
        ((-1 : ℂ) ^ m) • (prefixProd n m *
          (genY n ^ (a + 1) * genX n (oddCoord₁ i) * pairProd n (T.erase i)))
      else if a = 0 then 0
      else ((-1 : ℂ) ^ m) • ((a : ℂ) • (prefixProd n m *
        (genY n ^ (a - 1) * genX n (oddCoord₁ i) * pairProd n T))) := by
  have hexp : glAction n (ospP n i).1 =
      mulX n (oddCoord₁ i) ∘ₗ derivY n + mulY n ∘ₗ derivX n (oddCoord₂ i) := by
    rw [ospP_val, map_add, glAction_single, glAction_single, one_smul, one_smul,
      ← oddCoord₁_succ, ← oddCoord₂_succ, coordMul_succ, coordDeriv_zero, coordMul_zero,
      coordDeriv_succ]
  rw [hexp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, derivY_pairTerm]
  have h2not : oddCoord₂ i ∉ prefixSet n m := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨j, _, heq⟩; exact oddCoord₁_ne_oddCoord₂ j i heq
  have hterm2 : mulY n (derivX n (oddCoord₂ i) (pairTerm n m a T)) =
      if i ∈ T then ((-1 : ℂ) ^ m) • (prefixProd n m *
        (genY n ^ (a + 1) * genX n (oddCoord₁ i) * pairProd n (T.erase i))) else 0 := by
    rw [derivX_pairTerm_of_notMem hm h2not, derivX_oddCoord₂_pairProd]
    split_ifs with hi
    · rw [map_smul, mulY_apply, ← mul_assoc,
        (commute_of_mem_parity_zero (genY_mem_superPolyParityGrading n) _).eq, mul_assoc,
        ← mul_assoc (genY n), ← pow_succ', ← mul_assoc (genY n ^ (a + 1))]
    · simp
  rw [hterm2]
  by_cases him : i.val < m
  · have hni : i ∉ T := fun h ↦ by have := (Finset.mem_filter.mp (hT h)).2; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd him h, ite_eq_right_iff.mpr fun h ↦ absurd h hni,
      add_zero]
    split_ifs
    · simp
    · obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := a - 1) hT
      rw [map_smul, hε, map_smul, mulX_monom,
        ite_eq_left_iff.mpr fun h ↦ absurd (by rw [mem_pairSet_oddCoord₁]; exact Or.inl him) h,
        smul_zero, smul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him]
    by_cases hi : i ∈ T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      suffices h0 : mulX n (oddCoord₁ i)
          (if a = 0 then 0 else (a : ℂ) • pairTerm n m (a - 1) T) = 0 by
        rw [h0, zero_add]
      split_ifs
      · simp
      · obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := a - 1) hT
        rw [map_smul, hε, map_smul, mulX_monom,
          ite_eq_left_iff.mpr fun h ↦ absurd (by rw [mem_pairSet_oddCoord₁]; exact Or.inr hi) h,
          smul_zero, smul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        add_zero]
      split_ifs with ha
      · simp
      · rw [map_smul, mulX_apply, pairTerm, ← mul_assoc,
          mul_prefixProd_of_mem_parity_one hm (genX_mem_superPolyParityGrading n _), smul_mul_assoc,
          smul_comm, mul_assoc, ← mul_assoc (genX n _),
          (commute_of_mem_parity_zero (genY_pow_mem_parity_zero n (a - 1)) _).eq.symm, mul_assoc]

private lemma glAction_ospB_of_ospP_eq_zero {n : ℕ} {v : SuperPoly n}
    (hP : ∀ i : Fin n, glAction n (ospP n i).1 v = 0) :
    (∀ i : Fin n, glAction n (ospBDiag n i).1 v = 0) ∧
      (∀ i j : Fin n, glAction n (ospB n i j).1 v = 0) := by
  have hB : ∀ i j : Fin n, glAction n (ospB n i j).1 v = 0 := fun i j ↦ by
    have hmat : (ospB n i j).1 = (ospP n i).1 * (ospP n j).1 + (ospP n j).1 * (ospP n i).1 := by
      rw [ospB_val, ospP_val, ospP_val, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
        single_mul_single_ite, single_mul_single_ite, single_mul_single_ite, single_mul_single_ite,
        single_mul_single_ite, single_mul_single_ite, single_mul_single_ite, single_mul_single_ite]
      simp [zero_ne_oddIdx₁, (zero_ne_oddIdx₂ _).symm, (oddIdx₁_ne_oddIdx₂ _ _).symm]
    have hPi : (ospP n i).1 ∈ glGrading n 1 := ospP_mem_ospGrading n i
    have hPj : (ospP n j).1 ∈ glGrading n 1 := ospP_mem_ospGrading n j
    have hb := glAction_bracket n hPi hPj
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (glGrading n) hPi hPj,
      Superalgebra.supercommutator_one_one, Superalgebra.supercommutator_one_one] at hb
    rw [hmat, hb, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hP j, hP i,
      map_zero, map_zero, add_zero]
  refine ⟨fun i ↦ ?_, hB⟩
  have h2 : (2 : ℂ) • glAction n (ospBDiag n i).1 v = 0 := by
    rw [← LinearMap.smul_apply, ← map_smul,
      show (2 : ℂ) • (ospBDiag n i).1 = (ospB n i i).1 by rw [ospB_val, ospBDiag_val, two_smul]]
    exact hB i i
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma mulX_derivX_mul {n : ℕ} (a b : Fin (2 * n)) (u v : SuperPoly n) :
    mulX n a (derivX n b (u * v)) = mulX n a (derivX n b u) * v + u * mulX n a (derivX n b v) := by
  induction u using superPoly_induction with
  | h0 => simp
  | hsmul c x hx =>
    rw [smul_mul_assoc, map_smul, map_smul, hx, map_smul, map_smul, smul_mul_assoc,
      smul_mul_assoc, smul_add]
  | hadd x y hx hy => simp [add_mul, hx, hy]; abel
  | hmon d S =>
    rw [(isSuperderivation_derivX n b).leibniz (monom_mem_superPolyParityGrading n d S), map_add,
      koszulSign_smul_eq, map_smul, mulX_apply, mulX_apply, mulX_apply, ← mul_assoc]
    congr 1
    have hcomm := Superalgebra.IsSuperCommutative.supercommutator_eq_zero
      (𝒜 := superPolyParityGrading n) (genX_mem_superPolyParityGrading n a)
      (monom_mem_superPolyParityGrading n d S)
    rw [Superalgebra.supercommutator_def, koszulSign_smul_eq] at hcomm
    have hswap : genX n a * monom n d S =
        ((Superalgebra.koszulSign (1 : ZMod 2) (S.card : ZMod 2) : ℤ) : ℂ) •
          (monom n d S * genX n a) :=
      sub_eq_zero.mp hcomm
    rw [← mul_assoc, hswap, smul_mul_assoc, smul_smul, mul_assoc]
    have hk : ((Superalgebra.koszulSign (1 : ZMod 2) (S.card : ZMod 2) : ℤ) : ℂ) *
        ((Superalgebra.koszulSign (1 : ZMod 2) (S.card : ZMod 2) : ℤ) : ℂ) = 1 := by
      rw [Superalgebra.koszulSign_eq_ite]; split_ifs <;> norm_num
    rw [hk, one_smul, mulX_apply]

private lemma glAction_ospA_apply {n : ℕ} (i j : Fin n) (u : SuperPoly n) :
    glAction n (ospA n i j).1 u =
      mulX n (oddCoord₁ i) (derivX n (oddCoord₁ j) u) -
        mulX n (oddCoord₂ j) (derivX n (oddCoord₂ i) u) := by
  rw [ospA_val, map_sub, glAction_single, glAction_single, one_smul, one_smul,
    ← oddCoord₁_succ, ← oddCoord₁_succ, ← oddCoord₂_succ, ← oddCoord₂_succ,
    coordMul_succ, coordDeriv_succ, coordMul_succ, coordDeriv_succ,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]

private lemma glAction_ospA_mul {n : ℕ} (i j : Fin n) (u v : SuperPoly n) :
    glAction n (ospA n i j).1 (u * v) =
      glAction n (ospA n i j).1 u * v + u * glAction n (ospA n i j).1 v := by
  simp only [glAction_ospA_apply, mulX_derivX_mul, sub_mul, mul_sub]; abel

private lemma glAction_ospA_pairElem {n : ℕ} (i j r : Fin n) :
    glAction n (ospA n i j).1 (pairElem n r) =
      (if r = j then genX n (oddCoord₂ j) * genX n (oddCoord₁ i) else 0) -
        (if r = i then genX n (oddCoord₂ j) * genX n (oddCoord₁ i) else 0) := by
  rw [glAction_ospA_apply, derivX_oddCoord₁_pairElem, derivX_oddCoord₂_pairElem]
  congr 1
  · split_ifs with h1 h2 h2
    · subst h1; rw [map_neg, mulX_apply, anticomm_of_mem_parity_one
        (genX_mem_superPolyParityGrading n _) (genX_mem_superPolyParityGrading n _), neg_neg]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · split_ifs with h1 h2 h2
    · subst h1; rw [mulX_apply]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

private lemma sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → β) :
    ∑ T ∈ (insert a s).powerset, f T = ∑ T ∈ s.powerset, (f T + f (insert a T)) := by
  rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun T hT hI ↦ by
      rcases Finset.mem_image.mp hI with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))),
    Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq ↦ by
      have h1 : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
      have h2 : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
      rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]),
    Finset.sum_add_distrib]

/-- Sum-of-`pairTerm` expansion of `harmHwVec n k` in the high-degree regime `n < k`. -/
theorem harmHwVec_eq_sum_pairTerm {n k : ℕ} (hgt : ¬k ≤ n) :
    harmHwVec n k = ∑ T ∈ (upperSet n (2 * n + 1 - k)).powerset,
      harmHwCoeff k (2 * n + 1 - k) T.card •
        pairTerm n (2 * n + 1 - k) (k - (2 * n + 1 - k) - 2 * T.card) T := by
  rw [harmHwVec, ite_eq_right_iff.mpr fun h ↦ absurd h hgt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [mul_smul_comm, pairTerm]

theorem harmHwVec_ne_zero (n k : ℕ) : harmHwVec n k ≠ 0 := by
  by_cases hle : k ≤ n
  · rw [harmHwVec_of_le hle, prefixProd, monom_def]
    exact (superPolyBasis n).ne_zero _
  · rw [harmHwVec_eq_sum_pairTerm hle]; set m := 2 * n + 1 - k; intro h0
    have hrep := congrArg (fun u ↦ (superPolyBasis n).repr u (k - m, prefixSet n m)) h0
    rw [map_zero, Finsupp.zero_apply, map_sum, Finset.sum_apply',
      Finset.sum_eq_single (∅ : Finset (Fin n))] at hrep
    · obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (n := n) (m := m) (a := k - m)
        (Finset.empty_subset (upperSet n m))
      rw [Finset.card_empty, mul_zero, Nat.sub_zero, harmHwCoeff_zero, one_smul, hε, pairSet,
        Finset.image_empty, Finset.image_empty, Finset.union_empty, Finset.union_empty,
        map_smul, Finsupp.smul_apply, monom_def, (superPolyBasis n).repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hrep
      exact Int.cast_ne_zero.mpr (Units.ne_zero ε) hrep
    · intro T hT hne
      obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * T.card)
        (Finset.mem_powerset.mp hT)
      rw [hε, smul_smul, map_smul, Finsupp.smul_apply, monom_def, (superPolyBasis n).repr_self,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (pairSet_inj
          (by simpa [pairSet] using (Prod.mk.inj heq).2))), smul_zero]
    · exact fun hna ↦ absurd (Finset.empty_mem_powerset _) hna

theorem harmHwVec_mem_harmonicHomog (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    harmHwVec n k ∈ harmonicHomog n k := by
  classical
  rw [mem_harmonicHomog_iff]
  by_cases hle : k ≤ n
  · rw [harmHwVec_of_le hle]
    refine ⟨?_, ?_⟩
    · have h := monom_mem_superPolyHomog n 0 (prefixSet n k)
      rwa [zero_add, card_prefixSet hle] at h
    · have h0 := laplaceOp_pairTerm hle 0 (Finset.empty_subset (upperSet n k))
      have heq : pairTerm n k 0 ∅ = prefixProd n k := by
        rw [pairTerm, pairProd_empty, pow_zero, mul_one, mul_one]
      rw [← heq, h0]; simp
  · rw [harmHwVec_eq_sum_pairTerm hle]; set m := 2 * n + 1 - k
    have hm : m ≤ n := by omega
    have hkm : k - m = 2 * (n - m) + 1 := by omega
    refine ⟨Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_, ?_⟩
    · have hTsub := Finset.mem_powerset.mp hT
      have hcard : T.card ≤ n - m := by rw [← card_upperSet hm]; exact Finset.card_le_card hTsub
      obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * T.card) hTsub
      rw [hε]; refine Submodule.smul_mem _ _ ?_
      have h := monom_mem_superPolyHomog n (k - m - 2 * T.card) (pairSet n m T)
      rwa [card_pairSet hm hTsub, show k - m - 2 * T.card + (m + 2 * T.card) = k by omega] at h
    · rw [map_sum]
      have hstep : ∀ T ∈ (upperSet n m).powerset,
          laplaceOp n (harmHwCoeff k m T.card • pairTerm n m (k - m - 2 * T.card) T) =
            (harmHwCoeff k m T.card *
              (((k - m - 2 * T.card) * (k - m - 2 * T.card - 1) : ℕ) : ℂ)) •
              pairTerm n m (k - m - 2 * T.card - 2) T +
            ∑ i ∈ T, (2 * harmHwCoeff k m T.card) •
              pairTerm n m (k - m - 2 * T.card) (T.erase i) := fun T hT ↦ by
        rw [map_smul, laplaceOp_pairTerm hm _ (Finset.mem_powerset.mp hT), smul_add, smul_smul,
          Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, mul_comm (harmHwCoeff k m T.card) 2]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      have hreidx : ∑ T ∈ (upperSet n m).powerset,
          ∑ i ∈ T, (2 * harmHwCoeff k m T.card) • pairTerm n m (k - m - 2 * T.card) (T.erase i) =
          ∑ S ∈ (upperSet n m).powerset,
            (((upperSet n m \ S).card : ℂ) * (2 * harmHwCoeff k m (S.card + 1))) •
              pairTerm n m (k - m - 2 * S.card - 2) S := by
        have h1 : ∀ S ∈ (upperSet n m).powerset,
            (((upperSet n m \ S).card : ℂ) * (2 * harmHwCoeff k m (S.card + 1))) •
              pairTerm n m (k - m - 2 * S.card - 2) S =
            ∑ _ ∈ upperSet n m \ S, (2 * harmHwCoeff k m (S.card + 1)) •
              pairTerm n m (k - m - 2 * (S.card + 1)) S := fun S _ ↦ by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            show k - m - 2 * (S.card + 1) = k - m - 2 * S.card - 2 by omega]
        rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨T, i⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hp ⊢
          exact ⟨Finset.Subset.trans (Finset.erase_subset i T) hp.1,
            hp.1 hp.2, Finset.notMem_erase i T⟩
        · intro ⟨T₁, i₁⟩ h1 ⟨T₂, i₂⟩ h2 heq
          simp only [Finset.mem_sigma] at h1 h2
          have hi : i₁ = i₂ := by injection heq
          subst hi; have hT : T₁.erase i₁ = T₂.erase i₁ := by injection heq
          have : T₁ = T₂ := by rw [← Finset.insert_erase h1.2, hT, Finset.insert_erase h2.2]
          subst this; rfl
        · intro ⟨S, i⟩ hS; simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hS
          exact ⟨⟨insert i S, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset_iff.mpr ⟨hS.2.1, hS.1⟩), Finset.mem_insert_self i S⟩,
            by simp [Finset.erase_insert hS.2.2]⟩
        · intro ⟨T, i⟩ hp; simp only [Finset.mem_sigma] at hp; rw [Finset.card_erase_add_one hp.2]
      rw [hreidx, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [← add_smul]
      have hTsub := Finset.mem_powerset.mp hT
      have hcard : T.card ≤ n - m := by rw [← card_upperSet hm]; exact Finset.card_le_card hTsub
      have hsdiff : (upperSet n m \ T).card = n - m - T.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, card_upperSet hm]
      rw [hsdiff, harmHwCoeff_succ]
      have hcoef : harmHwCoeff k m T.card *
          (((k - m - 2 * T.card) * (k - m - 2 * T.card - 1) : ℕ) : ℂ) +
          ((n - m - T.card : ℕ) : ℂ) *
            (2 * (-(((k - m - 2 * T.card : ℕ) : ℂ)) * harmHwCoeff k m T.card)) = 0 := by
        have ha1 : k - m - 2 * T.card - 1 = 2 * (n - m - T.card) := by omega
        rw [ha1, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hcoef, zero_smul]

theorem harmHwVec_isWeightVec (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    IsWeightVec n (fundamentalWeight n (min (2 * n + 1 - k) k)) (harmHwVec n k) := by
  by_cases hle : k ≤ n
  · rw [min_eq_right (by omega : k ≤ 2 * n + 1 - k), harmHwVec_of_le hle]
    intro i; have hm := monomWeight_pairSet (n := n) (m := k) (T := ∅) (Finset.empty_subset _) i
    simp only [pairSet, Finset.image_empty, Finset.union_empty] at hm
    rw [prefixProd, cartanH_monom, hm, fundamentalWeight_def]; split_ifs <;> simp
  · rw [min_eq_left (by omega : 2 * n + 1 - k ≤ k), harmHwVec_eq_sum_pairTerm hle]
    set m := 2 * n + 1 - k; intro i; rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * T.card)
      (Finset.mem_powerset.mp hT)
    rw [hε, map_smul, map_smul, cartanH_monom, monomWeight_pairSet (Finset.mem_powerset.mp hT) i,
      fundamentalWeight_def, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; split_ifs <;> simp

theorem harmHwVec_isAnnihilatedByPosRoots (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    IsAnnihilatedByPosRoots n (harmHwVec n k) := by
  classical
  have hP : ∀ i : Fin n, glAction n (ospP n i).1 (harmHwVec n k) = 0 := fun i ↦ by
    by_cases hle : k ≤ n
    · rw [harmHwVec_of_le hle]
      have h0 := glAction_ospP_pairTerm hle 0 (Finset.empty_subset (upperSet n k)) i
      have heq : pairTerm n k 0 ∅ = prefixProd n k := by
        rw [pairTerm, pairProd_empty, pow_zero, mul_one, mul_one]
      rw [← heq, h0]; simp
    · rw [harmHwVec_eq_sum_pairTerm hle, map_sum]; set m := 2 * n + 1 - k
      have hm : m ≤ n := by omega
      by_cases him : i.val < m
      · refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [map_smul, glAction_ospP_pairTerm hm _ (Finset.mem_powerset.mp hT) i,
          ite_eq_left_iff.mpr fun h ↦ absurd him h, smul_zero]
      · have hi_mem : i ∈ upperSet n m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← Finset.insert_erase hi_mem, sum_powerset_insert (Finset.notMem_erase i _)]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hSsub : S ⊆ upperSet n m :=
          Finset.Subset.trans (Finset.mem_powerset.mp hS) (Finset.erase_subset i _)
        have hni : i ∉ S := fun h ↦ Finset.notMem_erase i _ (Finset.mem_powerset.mp hS h)
        have hiSsub : insert i S ⊆ upperSet n m := Finset.insert_subset_iff.mpr ⟨hi_mem, hSsub⟩
        have hScard : S.card < n - m := by
          rw [← card_upperSet hm]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, fun heq ↦ hni (heq ▸ hi_mem)⟩)
        have ha0 : k - m - 2 * S.card ≠ 0 := by omega
        have haeq : k - m - 2 * (insert i S).card + 1 = k - m - 2 * S.card - 1 := by
          rw [Finset.card_insert_of_notMem hni]; omega
        rw [map_smul, map_smul, glAction_ospP_pairTerm hm _ hSsub i,
          glAction_ospP_pairTerm hm _ hiSsub i, ite_eq_right_iff.mpr fun h ↦ absurd h him,
          ite_eq_right_iff.mpr fun h ↦ absurd h him, ite_eq_right_iff.mpr fun h ↦ absurd h hni,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self i S) h,
          Finset.erase_insert hni, haeq, Finset.card_insert_of_notMem hni, harmHwCoeff_succ,
          smul_smul, smul_smul, smul_smul, ← add_smul]
        have hcz : harmHwCoeff k m S.card * (-1 : ℂ) ^ m * ((k - m - 2 * S.card : ℕ) : ℂ) +
            -(((k - m - 2 * S.card : ℕ) : ℂ)) * harmHwCoeff k m S.card * (-1 : ℂ) ^ m = 0 := by
          ring
        rw [hcz, zero_smul]
  obtain ⟨hBD, hB⟩ := glAction_ospB_of_ospP_eq_zero hP
  refine ⟨fun i j hij ↦ ?_, hBD, fun i j _ ↦ hB i j, hP⟩
  have hospA_lt : ∀ {m a : ℕ} {T : Finset (Fin n)}, T ⊆ upperSet n m → i.val < m →
      glAction n (ospA n i j).1 (pairTerm n m a T) = 0 := fun {m a T} hT him ↦ by
    obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := a) hT
    have hni : oddCoord₂ i ∉ pairSet n m T := by
      rw [mem_pairSet_oddCoord₂]; intro h; have := (Finset.mem_filter.mp (hT h)).2; omega
    rw [hε, map_smul, glAction_ospA_apply, derivX_monom_of_notMem hni, map_zero, sub_zero,
      derivX_monom]
    split_ifs
    · rw [map_zsmul, mulX_monom, ite_eq_left_iff.mpr fun h ↦ absurd
        (Finset.mem_erase.mpr ⟨fun he ↦ ne_of_lt hij (oddCoord₁_inj he),
          by rw [mem_pairSet_oddCoord₁]; exact Or.inl him⟩) h, smul_zero, smul_zero]
    · simp
  by_cases hle : k ≤ n
  · rw [harmHwVec_of_le hle]
    by_cases hik : i.val < k
    · have heq : pairTerm n k 0 ∅ = prefixProd n k := by
        rw [pairTerm, pairProd_empty, pow_zero, mul_one, mul_one]
      rw [← heq]; exact hospA_lt (Finset.empty_subset _) hik
    · have h1 : oddCoord₁ j ∉ prefixSet n k := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨r, hr, heq⟩
        have := oddCoord₁_inj heq; have := (Finset.mem_filter.mp hr).2
        have : i.val < j.val := hij; omega
      have h2 : oddCoord₂ i ∉ prefixSet n k := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨r, _, heq⟩; exact oddCoord₁_ne_oddCoord₂ r i heq
      rw [glAction_ospA_apply, prefixProd, derivX_monom_of_notMem h1, derivX_monom_of_notMem h2,
        map_zero, map_zero, sub_self]
  · set m := 2 * n + 1 - k
    by_cases him : i.val < m
    · rw [harmHwVec_eq_sum_pairTerm hle, map_sum]
      exact Finset.sum_eq_zero fun T hT ↦ by
        rw [map_smul, hospA_lt (Finset.mem_powerset.mp hT) him, smul_zero]
    · have hgenY : ∀ a, glAction n (ospA n i j).1 (genY n ^ a) = 0 := fun a ↦ by
        induction a with
        | zero =>
          rw [pow_zero, ← monom_zero_empty, glAction_ospA_apply,
            derivX_monom_of_notMem (by simp), derivX_monom_of_notMem (by simp),
            map_zero, map_zero, sub_self]
        | succ a ih =>
          rw [pow_succ, glAction_ospA_mul, ih, zero_mul, zero_add]
          have hg : glAction n (ospA n i j).1 (genY n) = 0 := by
            rw [glAction_ospA_apply, genY_eq_monom, derivX_monom_of_notMem (by simp),
              derivX_monom_of_notMem (by simp), map_zero, map_zero, sub_self]
          rw [hg, mul_zero]
      have hpre : glAction n (ospA n i j).1 (prefixProd n m) = 0 := by
        have h1 : oddCoord₁ j ∉ prefixSet n m := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨r, hr, heq⟩
          have := oddCoord₁_inj heq; have := (Finset.mem_filter.mp hr).2
          have : i.val < j.val := hij; omega
        have h2 : oddCoord₂ i ∉ prefixSet n m := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨r, _, heq⟩; exact oddCoord₁_ne_oddCoord₂ r i heq
        rw [glAction_ospA_apply, prefixProd, derivX_monom_of_notMem h1, derivX_monom_of_notMem h2,
          map_zero, map_zero, sub_self]
      have hadd : glAction n (ospA n i j).1 (pairElem n i + pairElem n j) = 0 := by
        rw [map_add, glAction_ospA_pairElem i j i, glAction_ospA_pairElem i j j]
        simp [ne_of_lt hij, (ne_of_lt hij).symm]
      have hmul : glAction n (ospA n i j).1 (pairElem n i * pairElem n j) = 0 := by
        rw [glAction_ospA_mul, glAction_ospA_pairElem i j i, glAction_ospA_pairElem i j j]
        simp only [ne_of_lt hij, (ne_of_lt hij).symm, ↓reduceIte, zero_sub, sub_zero]
        have hsq : ∀ c, genX n c * genX n c = 0 := fun c ↦ by
          rw [← mulX_apply, genX_eq_monom, mulX_monom]; simp
        have h1 : genX n (oddCoord₂ j) * genX n (oddCoord₁ i) * pairElem n j = 0 := by
          rw [pairElem, ← mul_assoc, mul_assoc (genX n (oddCoord₂ j)),
            anticomm_of_mem_parity_one (genX_mem_superPolyParityGrading n _)
              (genX_mem_superPolyParityGrading n _), superPoly_mul_neg, superPoly_neg_mul,
            ← mul_assoc, hsq, zero_mul, zero_mul, neg_zero]
        have h2 : pairElem n i * (genX n (oddCoord₂ j) * genX n (oddCoord₁ i)) = 0 := by
          rw [pairElem, mul_assoc, ← mul_assoc (genX n (oddCoord₁ i)),
            anticomm_of_mem_parity_one (genX_mem_superPolyParityGrading n _)
              (genX_mem_superPolyParityGrading n _), superPoly_neg_mul, mul_assoc, hsq, mul_zero,
            neg_zero, mul_zero]
        rw [superPoly_neg_mul, h1, h2, neg_zero, add_zero]
      have hi_mem : i ∈ upperSet n m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hj_mem : j ∈ (upperSet n m).erase i :=
        Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have : i.val < j.val := hij; omega⟩⟩
      let R := ((upperSet n m).erase i).erase j
      have hR : upperSet n m = insert i (insert j R) := by
        rw [Finset.insert_erase hj_mem, Finset.insert_erase hi_mem]
      rw [harmHwVec, ite_eq_right_iff.mpr fun h ↦ absurd h hle, glAction_ospA_mul, hpre, zero_mul,
        zero_add, hR, sum_powerset_insert (fun h ↦
          (Finset.mem_insert.mp h).elim (ne_of_lt hij)
            (fun h' ↦ Finset.notMem_erase i _ (Finset.mem_of_mem_erase h'))),
        sum_powerset_insert (Finset.notMem_erase j _), map_sum]
      let g : Finset (Fin n) → SuperPoly n := fun U ↦
        harmHwCoeff k m U.card • (genY n ^ (k - m - 2 * U.card) * pairProd n U)
      suffices h0 : ∀ S ∈ R.powerset, glAction n (ospA n i j).1
          (g S + g (insert i S) + (g (insert j S) + g (insert i (insert j S)))) = 0 by
        rw [Finset.sum_eq_zero h0, mul_zero]
      intro S hS
      have hni : i ∉ S := fun h ↦
        Finset.notMem_erase i _ (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hS h))
      have hnj : j ∉ S := fun h ↦ Finset.notMem_erase j _ (Finset.mem_powerset.mp hS h)
      have hni' : i ∉ insert j S := fun h ↦ (Finset.mem_insert.mp h).elim (ne_of_lt hij) hni
      have hPS : glAction n (ospA n i j).1 (pairProd n S) = 0 := by
        have hSsub := Finset.mem_powerset.mp hS
        clear hS hni hnj hni'
        induction S using Finset.induction with
        | empty =>
          rw [pairProd_empty, ← monom_zero_empty, glAction_ospA_apply,
            derivX_monom_of_notMem (by simp), derivX_monom_of_notMem (by simp),
            map_zero, map_zero, sub_self]
        | insert r S' hr ih =>
          have hrR : r ∈ R := hSsub (Finset.mem_insert_self r S')
          have hrj : r ≠ j := (Finset.mem_erase.mp hrR).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hrR)).1
          rw [pairProd_insert n hr, glAction_ospA_mul, glAction_ospA_pairElem i j r,
            ih (Finset.Subset.trans (Finset.subset_insert r S') hSsub)]
          simp [hri, hrj]
      dsimp only [g]
      rw [Finset.card_insert_of_notMem hni, Finset.card_insert_of_notMem hnj,
        Finset.card_insert_of_notMem hni', Finset.card_insert_of_notMem hnj,
        pairProd_insert n hni, pairProd_insert n hnj, pairProd_insert n hni', pairProd_insert n hnj]
      have hre :
          harmHwCoeff k m (S.card + 1) •
            (genY n ^ (k - m - 2 * (S.card + 1)) * (pairElem n i * pairProd n S)) +
          harmHwCoeff k m (S.card + 1) •
            (genY n ^ (k - m - 2 * (S.card + 1)) * (pairElem n j * pairProd n S)) =
          harmHwCoeff k m (S.card + 1) •
            (genY n ^ (k - m - 2 * (S.card + 1)) *
              ((pairElem n i + pairElem n j) * pairProd n S)) := by
        rw [← smul_add, ← mul_add, ← add_mul]
      have hassoc : ∀ a b c d : SuperPoly n, a + b + (c + d) = a + (b + c) + d :=
        fun _ _ _ _ ↦ by abel
      rw [hassoc, hre, map_add, map_add, map_smul, map_smul, map_smul, ← mul_assoc (pairElem n i),
        glAction_ospA_mul, glAction_ospA_mul, glAction_ospA_mul, glAction_ospA_mul,
        glAction_ospA_mul, hgenY, hgenY, hgenY, hadd, hmul, hPS]
      simp

theorem harmHwVec_isHighestWeightVec (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    IsHighestWeightVec n (fundamentalWeight n (min (2 * n + 1 - k) k)) (harmHwVec n k) :=
  ⟨harmHwVec_ne_zero n k, harmHwVec_isWeightVec n k hk, harmHwVec_isAnnihilatedByPosRoots n k hk⟩

theorem harmHwVec_isHomogeneous_parity (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    harmHwVec n k ∈ superPolyParityGrading n ((min (2 * n + 1 - k) k : ℕ) : ZMod 2) := by
  by_cases hle : k ≤ n
  · rw [min_eq_right (by omega : k ≤ 2 * n + 1 - k), harmHwVec_of_le hle]
    have h := monom_mem_superPolyParityGrading n 0 (prefixSet n k)
    rwa [card_prefixSet hle] at h
  · rw [min_eq_left (by omega : 2 * n + 1 - k ≤ k), harmHwVec_eq_sum_pairTerm hle]
    set m := 2 * n + 1 - k; have hm : m ≤ n := by omega
    refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨ε, hε⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * T.card)
      (Finset.mem_powerset.mp hT)
    rw [hε]; refine Submodule.smul_mem _ _ ?_
    have hpar : ((pairSet n m T).card : ZMod 2) = (m : ZMod 2) := by
      rw [card_pairSet hm (Finset.mem_powerset.mp hT), Nat.cast_add, Nat.cast_mul,
        show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, add_zero]
    rw [← hpar]; exact monom_mem_superPolyParityGrading n _ _

/-! ### Non-vanishing of `⟪harmHwVec n k, harmHwVec n k⟫_super` -/

private noncomputable def polyInt (p : Polynomial ℚ) : ℚ := p.sum fun i c ↦ c / (i + 1 : ℚ)

private lemma polyInt_add (p q : Polynomial ℚ) : polyInt (p + q) = polyInt p + polyInt q :=
  Polynomial.sum_add_index p q _ (fun _ ↦ zero_div _) (fun _ _ _ ↦ add_div _ _ _)

private lemma polyInt_smul (r : ℚ) (p : Polynomial ℚ) : polyInt (r • p) = r * polyInt p := by
  rw [polyInt, Polynomial.sum_smul_index' _ _ _ (fun _ ↦ zero_div _), polyInt, Polynomial.sum_def,
    Polynomial.sum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma polyInt_derivative (p : Polynomial ℚ) :
    polyInt p.derivative = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.derivative_add, polyInt_add, hp, hq, Polynomial.eval_add, Polynomial.eval_add]
    ring
  | monomial k c =>
    rw [← Polynomial.smul_X_eq_monomial, Polynomial.derivative_smul, polyInt_smul,
      Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul]
    rcases k with _ | k
    · simp [polyInt]
    · rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul,
        polyInt_smul, polyInt, Polynomial.sum_def, Polynomial.X_pow_eq_monomial,
        Polynomial.support_monomial k one_ne_zero, Finset.sum_singleton,
        Polynomial.coeff_monomial_same, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_X, one_pow, zero_pow (Nat.succ_ne_zero k)]; field_simp; push_cast; ring

private lemma polyInt_beta (a b : ℕ) :
    polyInt (Polynomial.X ^ a * ((1 : Polynomial ℚ) - Polynomial.X) ^ b) =
      (a.factorial * b.factorial : ℚ) / ((a + b + 1).factorial : ℚ) := by
  induction b generalizing a with
  | zero =>
    rw [pow_zero, mul_one, polyInt, Polynomial.sum_def, Polynomial.X_pow_eq_monomial,
      Polynomial.support_monomial a one_ne_zero, Finset.sum_singleton,
      Polynomial.coeff_monomial_same, Nat.factorial_zero, Nat.add_zero, Nat.factorial_succ]
    push_cast; field_simp
  | succ b ih =>
    have h0 := polyInt_derivative
      (Polynomial.X ^ (a + 1) * ((1 : Polynomial ℚ) - Polynomial.X) ^ (b + 1))
    have hev : (Polynomial.X ^ (a + 1) * ((1 : Polynomial ℚ) - Polynomial.X) ^ (b + 1)).eval 1 -
        (Polynomial.X ^ (a + 1) * ((1 : Polynomial ℚ) - Polynomial.X) ^ (b + 1)).eval 0 = 0 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hder :
        (Polynomial.X ^ (a + 1) * ((1 : Polynomial ℚ) - Polynomial.X) ^ (b + 1)).derivative =
        ((a + 1 : ℕ) : ℚ) • (Polynomial.X ^ a * ((1 : Polynomial ℚ) - Polynomial.X) ^ (b + 1)) +
          (-((b + 1 : ℕ) : ℚ)) • (Polynomial.X ^ (a + 1) *
            ((1 : Polynomial ℚ) - Polynomial.X) ^ b) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub,
        Nat.add_sub_cancel, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
        map_neg]; ring
    rw [hev, hder, polyInt_add, polyInt_smul, polyInt_smul, ih (a + 1)] at h0
    have hs := eq_neg_of_add_eq_zero_left h0; rw [neg_mul, neg_neg] at hs
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a) : ((a + 1 : ℕ) : ℚ) ≠ 0) ?_
    rw [hs, show a + (b + 1) + 1 = a + 1 + b + 1 by omega, Nat.factorial_succ a,
      Nat.factorial_succ b, Nat.cast_mul, Nat.cast_mul]; ring

private def oddDFact : ℕ → ℕ
  | 0 => 1
  | r + 1 => (2 * r + 3) * oddDFact r

private lemma oddDFact_mul_two_pow_mul_fact (r : ℕ) :
    oddDFact r * 2 ^ r * r.factorial = (2 * r + 1).factorial := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [oddDFact, pow_succ, Nat.factorial_succ,
      show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc (2 * r + 3) * oddDFact r * (2 ^ r * 2) * ((r + 1) * r.factorial)
        = (2 * r + 1 + 2) * (2 * r + 1 + 1) * (oddDFact r * 2 ^ r * r.factorial) := by ring
      _ = _ := by rw [ih]; ring

/-- Non-vanishing of the super-Fock self-pairing of `harmHwVec n k` for `0 ≤ k ≤ 2n + 1`. -/
theorem superFockInner_harmHwVec_self_ne_zero (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    superFockInner n (harmHwVec n k) (harmHwVec n k) ≠ 0 := by
  by_cases hle : k ≤ n
  · rw [harmHwVec_of_le hle, prefixProd, superFockInner_monom_monom,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact Int.cast_ne_zero.mpr (by rw [superSign_def]; exact pow_ne_zero _ (by norm_num))
  · rw [harmHwVec_eq_sum_pairTerm hle]; set m := 2 * n + 1 - k; set N := n - m
    have hm : m ≤ n := by omega
    have hkm : k - m = 2 * N + 1 := by omega
    have hss : ∀ t, superSign (m + 2 * t) = (-1 : ℤ) ^ t * superSign m := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show m + 2 * (t + 1) = (m + 2 * t + 1) + 1 by omega, superSign_succ, superSign_succ,
          ih, pow_succ', pow_succ', mul_assoc, ← mul_assoc ((-1 : ℤ) ^ (m + 2 * t)),
          show (-1 : ℤ) ^ (m + 2 * t) * (-1 : ℤ) ^ (m + 2 * t) = 1 by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num, one_mul, mul_assoc]
    have hpi : ∀ T₁ ∈ (upperSet n m).powerset, ∀ T₂ ∈ (upperSet n m).powerset,
        superFockInner n (pairTerm n m (k - m - 2 * T₁.card) T₁)
          (pairTerm n m (k - m - 2 * T₂.card) T₂) =
        if T₁ = T₂ then (superSign (m + 2 * T₁.card) : ℂ) * ((k - m - 2 * T₁.card).factorial : ℂ)
        else 0 := fun T₁ hT₁ T₂ hT₂ ↦ by
      obtain ⟨ε₁, hε₁⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * T₁.card)
        (Finset.mem_powerset.mp hT₁)
      by_cases heq : T₁ = T₂
      · subst heq
        have hu : ((ε₁ : ℤ) : ℂ) * ((ε₁ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> norm_num
        rw [hε₁, map_smulₛₗ, map_intCast, map_smul, LinearMap.smul_apply,
          superFockInner_monom_monom, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, card_pairSet hm (Finset.mem_powerset.mp hT₁),
          smul_eq_mul, smul_eq_mul, ← mul_assoc, hu, one_mul]
      · obtain ⟨ε₂, hε₂⟩ := pairTerm_eq_unit_smul_monom (a := k - m - 2 * T₂.card)
          (Finset.mem_powerset.mp hT₂)
        rw [hε₁, hε₂, map_smulₛₗ, map_intCast, map_smul, LinearMap.smul_apply,
          superFockInner_monom_monom,
          ite_eq_right_iff.mpr fun ⟨_, hS⟩ ↦ absurd (pairSet_inj hS) heq,
          ite_eq_right_iff.mpr fun h ↦ absurd h heq, smul_zero, smul_zero]
    have hcr : ∀ t, star (harmHwCoeff k m t) = harmHwCoeff k m t := fun t ↦ by
      induction t with
      | zero => simp [harmHwCoeff_zero]
      | succ t ih => simp [harmHwCoeff_succ, ih]
    have hsum1 : superFockInner n (∑ T ∈ (upperSet n m).powerset, harmHwCoeff k m T.card •
          pairTerm n m (k - m - 2 * T.card) T)
        (∑ T ∈ (upperSet n m).powerset, harmHwCoeff k m T.card •
          pairTerm n m (k - m - 2 * T.card) T) =
        (superSign m : ℂ) * ∑ t ∈ Finset.range (N + 1), ((N.choose t : ℂ) * (-1 : ℂ) ^ t *
          (harmHwCoeff k m t) ^ 2 * ((2 * (N - t) + 1).factorial : ℂ)) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_smulₛₗ,
        smul_eq_mul]
      have hdiag : ∀ T₂ ∈ (upperSet n m).powerset,
          starRingEnd ℂ (harmHwCoeff k m T₂.card) * ∑ T₁ ∈ (upperSet n m).powerset,
            harmHwCoeff k m T₁.card * superFockInner n (pairTerm n m (k - m - 2 * T₁.card) T₁)
              (pairTerm n m (k - m - 2 * T₂.card) T₂) =
          (superSign m : ℂ) * ((-1 : ℂ) ^ T₂.card * (harmHwCoeff k m T₂.card) ^ 2 *
            ((2 * (N - T₂.card) + 1).factorial : ℂ)) := fun T₂ hT₂ ↦ by
        rw [Finset.sum_eq_single T₂]
        · have hleT : T₂.card ≤ N := by
            dsimp only [N]; rw [← card_upperSet hm]
            exact Finset.card_le_card (Finset.mem_powerset.mp hT₂)
          rw [hpi T₂ hT₂ T₂ hT₂, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← Complex.star_def,
            hcr, hss, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
            show k - m - 2 * T₂.card = 2 * (N - T₂.card) + 1 by omega]; ring
        · intro T₁ hT₁ hne; rw [hpi T₁ hT₁ T₂ hT₂, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            mul_zero]
        · exact fun hna ↦ absurd hT₂ hna
      rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]; congr 1
      have hce : (upperSet n m).card = N := card_upperSet hm
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
        (fun T hT ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hce ▸ Finset.card_le_card (Finset.mem_powerset.mp hT))))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2], Finset.sum_const,
        show ((upperSet n m).powerset.filter fun T ↦ T.card = t) = (upperSet n m).powersetCard t
          by ext T; simp [Finset.mem_powersetCard],
        Finset.card_powersetCard, hce, nsmul_eq_mul]; ring
    have hpoly : polyInt ((4 * Polynomial.X * ((1 : Polynomial ℚ) - Polynomial.X) - 1) ^ N) =
        (-1 : ℚ) ^ N / (2 * N + 1 : ℚ) := by
      have hid : (4 * Polynomial.X * ((1 : Polynomial ℚ) - Polynomial.X) - 1) ^ N =
          (-1 : ℚ) ^ N • ((1 : Polynomial ℚ) - 2 * Polynomial.X) ^ (2 * N) := by
        rw [Polynomial.smul_eq_C_mul, pow_mul, map_pow, ← mul_pow]
        congr 1; simp only [map_neg, map_one]; ring
      have hev_i : polyInt (((1 : Polynomial ℚ) - 2 * Polynomial.X) ^ (2 * N)) =
          1 / (2 * N + 1 : ℚ) := by
        have h := polyInt_derivative (((1 : Polynomial ℚ) - 2 * Polynomial.X) ^ (2 * N + 1))
        have hd : (((1 : Polynomial ℚ) - 2 * Polynomial.X) ^ (2 * N + 1)).derivative =
            (-2 * (2 * N + 1 : ℚ)) • ((1 : Polynomial ℚ) - 2 * Polynomial.X) ^ (2 * N) := by
          rw [Polynomial.derivative_pow, Nat.add_sub_cancel, Polynomial.derivative_sub,
            Polynomial.derivative_one, Polynomial.derivative_mul, Polynomial.derivative_X,
            show (2 : Polynomial ℚ).derivative = 0 from Polynomial.derivative_ofNat 2,
            zero_mul, zero_add, mul_one, zero_sub, Polynomial.smul_eq_C_mul]
          simp only [map_mul, map_add, map_neg, map_ofNat, map_one, map_natCast, Nat.cast_add,
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
        have he : (((1 : Polynomial ℚ) - 2 * Polynomial.X) ^ (2 * N + 1)).eval 1 -
            (((1 : Polynomial ℚ) - 2 * Polynomial.X) ^ (2 * N + 1)).eval 0 = -2 := by
          simp [pow_succ]; norm_num
        rw [hd, polyInt_smul, he] at h
        have h21 : (2 * N + 1 : ℚ) ≠ 0 := by
          rw [show (2 * N + 1 : ℚ) = ((2 * N + 1 : ℕ) : ℚ) by push_cast; rfl]
          exact Nat.cast_ne_zero.mpr (by omega)
        refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℚ) ≠ 0) h21) ?_
        rw [h]; field_simp
      rw [hid, polyInt_smul, hev_i]; ring
    have hexp : polyInt ((4 * Polynomial.X * ((1 : Polynomial ℚ) - Polynomial.X) - 1) ^ N) =
        ∑ t ∈ Finset.range (N + 1), (N.choose t : ℚ) * (-1 : ℚ) ^ t * (4 : ℚ) ^ (N - t) *
          (((N - t).factorial : ℚ) ^ 2 / ((2 * (N - t) + 1).factorial : ℚ)) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
          polyInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt (f i) := fun s f ↦ by
        classical induction s using Finset.induction with
          | empty => simp [polyInt]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyInt_add, ih]
      rw [hlin]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [show (-1 : Polynomial ℚ) ^ t *
          (4 * Polynomial.X * ((1 : Polynomial ℚ) - Polynomial.X)) ^ (N - t) *
          (N.choose t : Polynomial ℚ) = ((N.choose t : ℚ) * (-1 : ℚ) ^ t * (4 : ℚ) ^ (N - t)) •
            (Polynomial.X ^ (N - t) * ((1 : Polynomial ℚ) - Polynomial.X) ^ (N - t)) by
          rw [Polynomial.smul_eq_C_mul, mul_pow, mul_pow]
          simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_ofNat]; ring,
        polyInt_smul, polyInt_beta, show N - t + (N - t) + 1 = 2 * (N - t) + 1 by omega]; ring
    have hdf : ∀ t ≤ N, harmHwCoeff k m t * (oddDFact (N - t) : ℂ) =
        (-1 : ℂ) ^ t * (oddDFact N : ℂ) := fun t ↦ by
      induction t with
      | zero => intro _; simp [harmHwCoeff_zero]
      | succ t ih =>
        intro ht; have hih := ih (by omega)
        rw [show N - t = (N - (t + 1)) + 1 by omega, oddDFact, Nat.cast_mul] at hih
        rw [harmHwCoeff_succ, show k - m - 2 * t = 2 * (N - (t + 1)) + 3 by omega, pow_succ']
        calc -(((2 * (N - (t + 1)) + 3 : ℕ) : ℂ)) * harmHwCoeff k m t *
              (oddDFact (N - (t + 1)) : ℂ)
            = -(harmHwCoeff k m t * (((2 * (N - (t + 1)) + 3 : ℕ) : ℂ) *
                (oddDFact (N - (t + 1)) : ℂ))) := by ring
          _ = (-1 : ℂ) * (-1 : ℂ) ^ t * (oddDFact N : ℂ) := by rw [hih]; ring
    have hterm : ∀ t ∈ Finset.range (N + 1),
        (N.choose t : ℂ) * (-1 : ℂ) ^ t * (harmHwCoeff k m t) ^ 2 *
          ((2 * (N - t) + 1).factorial : ℂ) =
        ((oddDFact N : ℂ) ^ 2) * (Rat.castHom ℂ ((N.choose t : ℚ) * (-1 : ℚ) ^ t *
          (4 : ℚ) ^ (N - t) * (((N - t).factorial : ℚ) ^ 2 /
            ((2 * (N - t) + 1).factorial : ℚ)))) := fun t ht ↦ by
      have hfac := congrArg (Nat.cast (R := ℂ)) (oddDFact_mul_two_pow_mul_fact (N - t))
      push_cast at hfac
      have hsq : (harmHwCoeff k m t) ^ 2 * (oddDFact (N - t) : ℂ) ^ 2 = (oddDFact N : ℂ) ^ 2 := by
        calc (harmHwCoeff k m t) ^ 2 * (oddDFact (N - t) : ℂ) ^ 2
            = (harmHwCoeff k m t * (oddDFact (N - t) : ℂ)) ^ 2 := by ring
          _ = ((-1 : ℂ) ^ 2) ^ t * (oddDFact N : ℂ) ^ 2 := by
              rw [hdf t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), mul_pow, ← pow_mul,
                mul_comm t 2, pow_mul]
          _ = (oddDFact N : ℂ) ^ 2 := by norm_num
      have hne_f : ((2 * (N - t) + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [map_mul, map_div₀, map_pow, map_natCast, map_neg, map_one, map_ofNat]
      refine mul_right_cancel₀ hne_f ?_
      rw [mul_assoc ((oddDFact N : ℂ) ^ 2), mul_assoc _ (_ / _), div_mul_cancel₀ _ hne_f,
        show (4 : ℂ) ^ (N - t) = ((2 : ℂ) ^ (N - t)) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      calc (N.choose t : ℂ) * (-1 : ℂ) ^ t * harmHwCoeff k m t ^ 2 *
            ((2 * (N - t) + 1).factorial : ℂ) * ((2 * (N - t) + 1).factorial : ℂ)
          = (N.choose t : ℂ) * (-1 : ℂ) ^ t *
            (harmHwCoeff k m t ^ 2 * (oddDFact (N - t) : ℂ) ^ 2) *
            ((2 : ℂ) ^ (N - t)) ^ 2 * ((N - t).factorial : ℂ) ^ 2 := by rw [← hfac]; ring
        _ = _ := by rw [hsq]; ring
    rw [hsum1, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← hexp, hpoly]
    simp only [map_div₀, map_pow, map_neg, map_one, map_add]
    rw [map_mul, map_ofNat, map_natCast]
    have hne_odf : oddDFact N ≠ 0 := by
      induction N with
      | zero => decide
      | succ r ih => rw [oddDFact]; exact mul_ne_zero (by omega) ih
    have h2N1 : (2 * (N : ℂ) + 1) ≠ 0 := by
      rw [show (2 * (N : ℂ) + 1) = ((2 * N + 1 : ℕ) : ℂ) by push_cast; rfl]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero
      (Int.cast_ne_zero.mpr (by rw [superSign_def]; exact pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hne_odf))
        (div_ne_zero (pow_ne_zero _ (by norm_num)) h2N1))

end Papers.arxiv_2011_08357
