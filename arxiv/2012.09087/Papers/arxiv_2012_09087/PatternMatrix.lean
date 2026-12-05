module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jia, B. M. Shali, H. J. van Waarde, M.
   K. Camlibel, H. L. Trentelman, "Scalable controllability analysis of structured networks",
   arXiv:2012.09087 (v1), https://arxiv.org/abs/2012.09087v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Ring

/-!
# Pattern Matrices, Pattern Classes, and Algebraic Realization Identities

This module formalizes the algebra and linear-algebraic realization theory of pattern matrices
with entries in $\{0, \ast, ?\}$ for "Scalable controllability analysis of structured networks"
(J. Jia, B. M. Shali, H. J. van Waarde, M. K. Camlibel, and H. L. Trentelman,
`arXiv:2012.09087v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_09087.PatternEntry`: the pattern alphabet $\{0, \ast, ?\}$ with its
  commutative semiring structure (`instCommSemiringPatternEntry`).
* `Papers.arxiv_2012_09087.PatternEntry.Matches`: entrywise compatibility predicate with sum and
  product realization characterizations (`matches_add_iff`, `matches_sum_iff`, `matches_mul`).
* `Papers.arxiv_2012_09087.PatternMatrix`, `Papers.arxiv_2012_09087.patternClassOver`,
  `Papers.arxiv_2012_09087.patternClass`, `Papers.arxiv_2012_09087.canonicalMatrix`: pattern
  matrices, pattern classes $\mathcal{P}(\mathcal{M})$, and canonical $\{0,1\}$ representatives.
* `Papers.arxiv_2012_09087.HasFullRowRank`, `Papers.arxiv_2012_09087.IsPatternIndependent`:
  full row rank across $\mathcal{P}(\mathcal{M})$ and pattern vector independence.
* `Papers.arxiv_2012_09087.patternClass_add`, `Papers.arxiv_2012_09087.patternClass_mul_subset`,
  `Papers.arxiv_2012_09087.exists_patternClass_mul_ne`: Minkowski-sum exactness, product
  inclusion, and an explicit $2 \times 2$ strict-inclusion witness.
* `Papers.arxiv_2012_09087.HasUnitStarRows`, `Papers.arxiv_2012_09087.HasUnitStarCols`,
  `Papers.arxiv_2012_09087.patternClass_mul_eq_of_unitStar`,
  `Papers.arxiv_2012_09087.exists_common_realization_of_unitStar`: unit-$\ast$ exactness and
  simultaneous realization of $X = A + BWC$ and $Y = BH$ with common
  $B \in \mathcal{P}(\mathcal{B})$.
* `Papers.arxiv_2012_09087.diagModify`: the diagonal modification
  $\bar{\mathcal{X}} = \mathcal{X} + I$.

## Source correspondence

* Section II (, lines 288–309): `PatternEntry`, `PatternMatrix`, `patternClass`,
  `HasFullRowRank`, `hasFullRowRank_iff_forall_rank_eq_card`, `card_le_of_hasFullRowRank`.
* Section IV, Table I, Definition 3, Proposition 4, and Definition 5 (, lines 497–559):
  `PatternEntry.add`,
  `PatternEntry.mul`, `instCommSemiringPatternEntry`, `patternClass_add`,
  `patternClass_mul_subset`, `exists_patternClass_mul_ne`.
* Section IV, Lemma 6 (, lines 611–642) and Theorem 9 (,
  lines 660–672): `HasUnitStarRows`, `HasUnitStarCols`,
  `image_canonicalMatrix_mul_eq_patternClass_mul`, `image_mul_canonicalMatrix_eq_patternClass_mul`,
  `patternClass_mul_eq_of_unitStar`, `exists_common_realization_of_unitStar`.
* Diagonal modification $\bar{\mathcal{X}}$ (Section IV, lines 676–694): `diagModify`,
  `diagModify_eq_add_one`, `diagModify_add`, `diagModify_blockDiagonal'`.
* Section V, Definition 15 (, lines 919–924): `IsPatternIndependent`,
  `isPatternIndependent_iff_fromRows`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2012_09087

/-! ### 1. Pattern symbols (`PatternEntry`) and the Table I commutative semiring -/

/-- The three-element alphabet $\{0, \ast, ?\}$ of entries of a pattern matrix, representing
identically zero entries (`zero`), nonzero entries (`star`), and unconstrained entries (`qmark`). -/
inductive PatternEntry : Type
  | zero | star | qmark
  deriving DecidableEq, Repr

/-- Default `Inhabited` instance on `PatternEntry` with default symbol `zero`. -/
instance instInhabitedPatternEntry : Inhabited PatternEntry := ⟨.zero⟩

/-- Finite enumeration of the three pattern symbols `{zero, star, qmark}`. -/
instance instFintypePatternEntry : Fintype PatternEntry where
  elems := {.zero, .star, .qmark}
  complete x := by cases x <;> simp

/-- The pattern symbol alphabet `{0, *, ?}` has cardinality `3`. -/
@[simp, grind =] theorem card_patternEntry : Fintype.card PatternEntry = 3 := rfl

namespace PatternEntry

/-- Symbolic addition on `{0, *, ?}`: `zero` is the additive identity, while adding `star` or
`qmark` to any nonzero symbol yields `qmark`. -/
def add : PatternEntry → PatternEntry → PatternEntry
  | .zero, y => y | x, .zero => x | _, _ => .qmark

/-- Symbolic multiplication on `{0, *, ?}`: `zero` is absorbing, `star` is the multiplicative
identity, and `qmark * qmark = qmark`. -/
def mul : PatternEntry → PatternEntry → PatternEntry
  | .zero, _ => .zero | _, .zero => .zero | .star, y => y | x, .star => x | .qmark, .qmark => .qmark

/-- Zero instance on `PatternEntry` given by `zero`. -/
instance instZeroPatternEntry : Zero PatternEntry := ⟨.zero⟩

/-- Multiplicative identity instance on `PatternEntry` given by `star`. -/
instance instOnePatternEntry : One PatternEntry := ⟨.star⟩

/-- Addition instance on `PatternEntry` given by `PatternEntry.add`. -/
instance instAddPatternEntry : Add PatternEntry := ⟨add⟩

/-- Multiplication instance on `PatternEntry` given by `PatternEntry.mul`. -/
instance instMulPatternEntry : Mul PatternEntry := ⟨mul⟩

/-- Commutative semiring structure on `PatternEntry` with `0 = .zero` and `1 = .star`, inducing
standard matrix addition and multiplication on `PatternMatrix p q = Matrix p q PatternEntry`. -/
instance instCommSemiringPatternEntry : CommSemiring PatternEntry where
  add := add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := .zero
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .star
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- `PatternEntry` is nontrivial since `0 ≠ star`. -/
instance instNontrivialPatternEntry : Nontrivial PatternEntry := ⟨⟨.zero, .star, by decide⟩⟩

/-- `PatternEntry` has no zero divisors. -/
instance instNoZeroDivisorsPatternEntry : NoZeroDivisors PatternEntry where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by revert h; cases a <;> cases b <;> decide

/-- Normal-form rewrite identifying `PatternEntry.zero` with `0`. -/
@[grind =] lemma zero_eq_zero : PatternEntry.zero = 0 := rfl

/-- Identification of `PatternEntry.star` with `1 : PatternEntry`. -/
lemma star_eq_one : PatternEntry.star = 1 := rfl

/-- Symmetry of `star_eq_one`, rewriting `1 : PatternEntry` as `PatternEntry.star`. -/
lemma one_eq_star : (1 : PatternEntry) = .star := rfl

/-- `star` and `0` are distinct pattern symbols. -/
@[simp] lemma star_ne_zero : PatternEntry.star ≠ 0 := by decide

/-- `0` and `star` are distinct pattern symbols. -/
@[simp] lemma zero_ne_star : (0 : PatternEntry) ≠ .star := by decide

/-- `qmark` and `0` are distinct pattern symbols. -/
@[simp] lemma qmark_ne_zero : PatternEntry.qmark ≠ 0 := by decide

/-- `0` and `qmark` are distinct pattern symbols. -/
@[simp] lemma zero_ne_qmark : (0 : PatternEntry) ≠ .qmark := by decide

/-- `qmark` and `star` are distinct pattern symbols. -/
@[simp] lemma qmark_ne_star : PatternEntry.qmark ≠ .star := by decide

/-- `star` and `qmark` are distinct pattern symbols. -/
@[simp] lemma star_ne_qmark : PatternEntry.star ≠ .qmark := by decide

/-- Adding two `star` symbols produces `qmark` (`* + * = ?`). -/
@[simp, grind =] lemma star_add_star : PatternEntry.star + .star = .qmark := rfl

/-- Adding `1` to `1` in `PatternEntry` produces `qmark`. -/
@[simp, grind =] lemma one_add_one : (1 : PatternEntry) + 1 = .qmark := rfl

/-- Adding `1` to `star` in `PatternEntry` produces `qmark`. -/
@[simp, grind =] lemma one_add_star : (1 : PatternEntry) + .star = .qmark := rfl

/-- Adding `star` to `1` in `PatternEntry` produces `qmark`. -/
@[simp, grind =] lemma star_add_one : PatternEntry.star + 1 = .qmark := rfl

/-- `qmark` is absorbing for pattern symbol addition on the left (`? + x = ?`). -/
@[simp, grind =] lemma qmark_add (x : PatternEntry) : .qmark + x = .qmark := by cases x <;> rfl

/-- `qmark` is absorbing for pattern symbol addition on the right (`x + ? = ?`). -/
@[simp, grind =] lemma add_qmark (x : PatternEntry) : x + .qmark = .qmark := by cases x <;> rfl

/-- Adding `qmark` to `star` yields `qmark`. -/
lemma star_add_qmark : PatternEntry.star + .qmark = .qmark := rfl

/-- Adding `star` to `qmark` yields `qmark`. -/
lemma qmark_add_star : PatternEntry.qmark + .star = .qmark := rfl

/-- `star` acts as a left multiplicative identity (`* * x = x`). -/
@[simp, grind =] lemma star_mul (x : PatternEntry) : .star * x = x := one_mul x

/-- `star` acts as a right multiplicative identity (`x * * = x`). -/
@[simp, grind =] lemma mul_star (x : PatternEntry) : x * .star = x := mul_one x

/-- Multiplying two `qmark` symbols yields `qmark` (`? * ? = ?`). -/
@[simp, grind =] lemma qmark_mul_qmark : PatternEntry.qmark * .qmark = .qmark := rfl

/-- A sum of two pattern symbols is `0` if and only if both summands are `0`. -/
@[simp, grind =] lemma add_eq_zero_iff {a b : PatternEntry} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  cases a <;> cases b <;> decide

/-- A sum of two pattern symbols is `star` iff one summand is `star` and the other is `0`. -/
@[simp, grind =] lemma add_eq_star_iff {a b : PatternEntry} :
    a + b = .star ↔ (a = .star ∧ b = 0) ∨ (a = 0 ∧ b = .star) := by cases a <;> cases b <;> decide

/-- A product of two pattern symbols is `0` if and only if at least one factor is `0`. -/
lemma mul_eq_zero_iff {a b : PatternEntry} : a * b = 0 ↔ a = 0 ∨ b = 0 := mul_eq_zero

/-- A product of two pattern symbols is `star` if and only if both factors are `star`. -/
@[simp, grind =] lemma mul_eq_star_iff {a b : PatternEntry} :
    a * b = .star ↔ a = .star ∧ b = .star := by cases a <;> cases b <;> decide

/-- A product of two pattern symbols is `1` if and only if both factors are `1`. -/
@[simp, grind =] lemma mul_eq_one_iff {a b : PatternEntry} : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  mul_eq_star_iff

/-- A finite sum of pattern symbols is `0` if and only if every term in the sum is `0`. -/
@[simp, grind =] lemma sum_eq_zero_iff {ι : Type*} {s : Finset ι} {f : ι → PatternEntry} :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, add_eq_zero_iff, ih, Finset.forall_mem_cons]

/-- A finite sum of pattern symbols equals `star` if and only if exactly one term in the sum is
`star` and all other terms are `0`. -/
lemma sum_eq_star_iff {ι : Type*} {s : Finset ι} {f : ι → PatternEntry} :
    ∑ i ∈ s, f i = .star ↔ ∃ i ∈ s, f i = .star ∧ ∀ j ∈ s, j ≠ i → f j = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, add_eq_star_iff, ih, sum_eq_zero_iff]
    constructor
    · rintro (⟨hfa, ht⟩ | ⟨hfa, i, hit, hfi, hrest⟩)
      · exact ⟨a, Finset.mem_cons_self a t, hfa,
          fun j hj hja ↦ ht j (Finset.mem_of_mem_cons_of_ne hj hja)⟩
      · refine ⟨i, Finset.mem_cons_of_mem hit, hfi, fun j hj hji ↦ ?_⟩
        rcases Finset.mem_cons.mp hj with rfl | hjt
        · exact hfa
        · exact hrest j hjt hji
    · rintro ⟨i, hi, hfi, hrest⟩
      rcases Finset.mem_cons.mp hi with rfl | hit
      · exact Or.inl ⟨hfi, fun j hjt ↦
          hrest j (Finset.mem_cons_of_mem hjt) (fun hja ↦ ha (hja ▸ hjt))⟩
      · exact Or.inr ⟨hrest a (Finset.mem_cons_self a t) (fun hai ↦ ha (hai ▸ hit)), i, hit, hfi,
          fun j hjt hji ↦ hrest j (Finset.mem_cons_of_mem hjt) hji⟩

/-! ### 2. Entry matching and scalar arithmetic characterizations -/

/-- Compatibility of a scalar `x : K` with a pattern symbol `e : PatternEntry`: `0` matches only
`0`, `star` matches nonzero scalars, and `qmark` matches every scalar. -/
def Matches {K : Type*} [Zero K] (e : PatternEntry) (x : K) : Prop :=
  match e with | .zero => x = 0 | .star => x ≠ 0 | .qmark => True

/-- Explicit case-split unfolding of `PatternEntry.Matches`. -/
lemma matches_def {K : Type*} [Zero K] (e : PatternEntry) (x : K) :
    e.Matches x = match e with | .zero => x = 0 | .star => x ≠ 0 | .qmark => True := rfl

/-- The zero pattern symbol matches `x` if and only if `x = 0`. -/
@[simp, grind =] lemma matches_zero {K : Type*} [Zero K] (x : K) :
    (0 : PatternEntry).Matches x ↔ x = 0 := Iff.rfl

/-- Constructor-form rewrite for `PatternEntry.zero.Matches`. -/
@[simp, grind =] lemma matches_zero_sym {K : Type*} [Zero K] (x : K) :
    PatternEntry.zero.Matches x ↔ x = 0 := Iff.rfl

/-- The `star` pattern symbol matches `x` if and only if `x ≠ 0`. -/
@[simp, grind =] lemma matches_star {K : Type*} [Zero K] (x : K) :
    PatternEntry.star.Matches x ↔ x ≠ 0 := Iff.rfl

/-- The multiplicative identity `1 : PatternEntry` matches `x` if and only if `x ≠ 0`. -/
@[simp, grind =] lemma matches_one {K : Type*} [Zero K] (x : K) :
    (1 : PatternEntry).Matches x ↔ x ≠ 0 := Iff.rfl

/-- The `qmark` pattern symbol matches every scalar `x`. -/
@[simp] lemma matches_qmark {K : Type*} [Zero K] (x : K) : PatternEntry.qmark.Matches x := trivial

/-- A pattern symbol matches `0 : K` if and only if the symbol is not `star`. -/
@[grind =] lemma matches_zero_right {K : Type*} [Zero K] (e : PatternEntry) :
    e.Matches (0 : K) ↔ e ≠ .star := by cases e <;> simp

/-- Entry-level Minkowski sum exactness over `ℝ`: a real number `z` is a sum of realizations of
`a` and `b` if and only if `z` matches `a + b`. -/
theorem matches_add_iff {a b : PatternEntry} {z : ℝ} :
    (∃ x y : ℝ, a.Matches x ∧ b.Matches y ∧ x + y = z) ↔ (a + b).Matches z := by
  cases a <;> cases b
  · simp [zero_eq_zero, eq_comm]
  · simp [zero_eq_zero]
  · simp [zero_eq_zero]
  · simp [zero_eq_zero]
  · simp only [star_add_star, matches_qmark, iff_true, matches_star]
    by_cases hz : z = 1
    · subst hz; exact ⟨2, -1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, z - 1, one_ne_zero, sub_ne_zero.mpr hz, add_sub_cancel 1 z⟩
  · simp only [add_qmark, matches_qmark, iff_true, matches_star, true_and]
    exact ⟨1, z - 1, one_ne_zero, add_sub_cancel 1 z⟩
  · simp [zero_eq_zero]
  · simp only [qmark_add, matches_qmark, iff_true, matches_star, true_and]
    exact ⟨z - 1, 1, one_ne_zero, sub_add_cancel z 1⟩
  · simp only [qmark_add, matches_qmark, iff_true, true_and]; exact ⟨z, 0, add_zero z⟩

/-- Finite-sum Minkowski realization over `ℝ`: `z` is a sum over `s` of termwise realizations of
`f i` if and only if `z` matches `∑ i ∈ s, f i`. -/
theorem matches_sum_iff {ι : Type*} (s : Finset ι) (f : ι → PatternEntry) (z : ℝ) :
    (∃ g : ι → ℝ, (∀ i ∈ s, (f i).Matches (g i)) ∧ ∑ i ∈ s, g i = z) ↔
      (∑ i ∈ s, f i).Matches z := by
  classical
  induction s using Finset.cons_induction generalizing z with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty, true_and,
      matches_zero, eq_comm (b := z)]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨0, h⟩⟩
  | cons a t ha ih =>
    rw [Finset.sum_cons, ← matches_add_iff]
    constructor
    · rintro ⟨g, hg, hsum⟩
      exact ⟨g a, ∑ i ∈ t, g i, hg a (Finset.mem_cons_self a t),
        (ih (∑ i ∈ t, g i)).mp ⟨g, fun i hi ↦ hg i (Finset.mem_cons_of_mem hi), rfl⟩,
        by rwa [← Finset.sum_cons]⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      obtain ⟨g, hg, hgy⟩ := (ih y).mpr hy
      refine ⟨Function.update g a x, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_cons.mp hi with rfl | hit
        · simpa using hx
        · simpa [Function.update_of_ne (fun h : i = a ↦ ha (h ▸ hit))] using hg i hit
      · rw [Finset.sum_cons, Function.update_self,
          Finset.sum_congr rfl fun i hit ↦
            Function.update_of_ne (fun h : i = a ↦ ha (h ▸ hit)) x g,
          hgy, hxy]

/-- Compatibility with multiplication in a semiring without zero divisors: if `x` matches `a` and
`y` matches `b`, then `x * y` matches `a * b`. -/
lemma matches_mul {K : Type*} [Semiring K] [NoZeroDivisors K] {a b : PatternEntry} {x y : K}
    (ha : a.Matches x) (hb : b.Matches y) : (a * b).Matches (x * y) := by
  cases a <;> cases b <;> simp_all [zero_eq_zero]

/-- Left scaling by a nonzero element of a `GroupWithZero` preserves `PatternEntry.Matches`. -/
@[simp, grind =] lemma matches_mul_left_iff {K : Type*} [GroupWithZero K] {a : PatternEntry}
    {c x : K} (hc : c ≠ 0) : a.Matches (c * x) ↔ a.Matches x := by cases a <;> simp [hc]

/-- Right scaling by a nonzero element of a `GroupWithZero` preserves `PatternEntry.Matches`. -/
@[simp, grind =] lemma matches_mul_right_iff {K : Type*} [GroupWithZero K] {a : PatternEntry}
    {c x : K} (hc : c ≠ 0) : a.Matches (x * c) ↔ a.Matches x := by cases a <;> simp [hc]

/-- Coercion from `ℝ` to `ℂ` preserves `PatternEntry.Matches`. -/
@[simp, grind =] lemma matches_complex_ofReal {a : PatternEntry} {x : ℝ} :
    a.Matches (x : ℂ) ↔ a.Matches x := by cases a <;> simp

/-- `algebraMap ℝ ℂ` preserves `PatternEntry.Matches`. -/
lemma matches_map_algebraMap_complex {a : PatternEntry} {x : ℝ} :
    a.Matches (algebraMap ℝ ℂ x) ↔ a.Matches x := by simp

end PatternEntry

/-! ### 3. Pattern matrices and pattern classes $\mathcal{P}(\mathcal{M})$ -/

/-- A $p \times q$ pattern matrix is a matrix over the pattern symbol semiring `PatternEntry`. -/
abbrev PatternMatrix (p q : Type*) := Matrix p q PatternEntry

/-- The pattern class $\mathcal{P}_K(\mathcal{M})$ over a scalar type `K` with zero: the set of
matrices $M \in K^{p \times q}$ whose entries match $\mathcal{M}$ entrywise. -/
def patternClassOver (K : Type*) [Zero K] {p q : Type*} (𝓜 : PatternMatrix p q) :
    Set (Matrix p q K) :=
  { M | ∀ i j, (𝓜 i j).Matches (M i j) }

/-- Explicit set-builder unfolding of `patternClassOver`. -/
lemma patternClassOver_def (K : Type*) [Zero K] {p q : Type*} (𝓜 : PatternMatrix p q) :
    patternClassOver K 𝓜 = { M | ∀ i j, (𝓜 i j).Matches (M i j) } := rfl

/-- Entrywise characterization of membership in `patternClassOver K 𝓜`. -/
lemma mem_patternClassOver_iff {K : Type*} [Zero K] {p q : Type*} {𝓜 : PatternMatrix p q}
    {M : Matrix p q K} :
    M ∈ patternClassOver K 𝓜 ↔ ∀ i j, (𝓜 i j).Matches (M i j) := Iff.rfl

/-- The real pattern class $\mathcal{P}(\mathcal{M}) \subseteq \mathbb{R}^{p \times q}$ of all
real matrices matching the pattern matrix $\mathcal{M}$. -/
abbrev patternClass {p q : Type*} (𝓜 : PatternMatrix p q) : Set (Matrix p q ℝ) :=
  patternClassOver ℝ 𝓜

/-- Entrywise characterization of membership in the real pattern class `patternClass 𝓜`. -/
lemma mem_patternClass_iff {p q : Type*} {𝓜 : PatternMatrix p q} {M : Matrix p q ℝ} :
    M ∈ patternClass 𝓜 ↔ ∀ i j, (𝓜 i j).Matches (M i j) := Iff.rfl

/-- Membership in `patternClassOver K 0` holds if and only if the matrix is identically zero. -/
@[simp, grind =] lemma mem_patternClassOver_zero_iff {K : Type*} [Zero K] {p q : Type*}
    {M : Matrix p q K} : M ∈ patternClassOver K (0 : PatternMatrix p q) ↔ M = 0 := by
  simp [mem_patternClassOver_iff, ← Matrix.ext_iff]

/-- Canonical $\{0,1\}$-valued realization of a pattern matrix $\mathcal{M}$, placing `1` at every
`star` entry and `0` at every `0` or `qmark` entry. -/
def canonicalMatrix (K : Type*) [Zero K] [One K] {p q : Type*} (𝓜 : PatternMatrix p q) :
    Matrix p q K :=
  Matrix.of fun i j ↦ if 𝓜 i j = .star then 1 else 0

/-- Explicit definition of `canonicalMatrix`. -/
lemma canonicalMatrix_def (K : Type*) [Zero K] [One K] {p q : Type*} (𝓜 : PatternMatrix p q) :
    canonicalMatrix K 𝓜 = Matrix.of (fun i j ↦ if 𝓜 i j = .star then 1 else 0) := rfl

/-- Entrywise evaluation of `canonicalMatrix`. -/
@[simp, grind =] lemma canonicalMatrix_apply (K : Type*) [Zero K] [One K] {p q : Type*}
    (𝓜 : PatternMatrix p q) (i : p) (j : q) :
    canonicalMatrix K 𝓜 i j = if 𝓜 i j = .star then 1 else 0 := rfl

/-- Transpose commutes with `canonicalMatrix`. -/
@[simp, grind =] lemma canonicalMatrix_transpose (K : Type*) [Zero K] [One K] {p q : Type*}
    (𝓜 : PatternMatrix p q) : (canonicalMatrix K 𝓜)ᵀ = canonicalMatrix K 𝓜ᵀ := by ext; rfl

/-- Over any scalar type with `1 ≠ 0`, `canonicalMatrix K 𝓜` belongs to `patternClassOver K 𝓜`. -/
@[simp] lemma canonicalMatrix_mem_patternClassOver (K : Type*) [Zero K] [One K] [NeZero (1 : K)]
    {p q : Type*} (𝓜 : PatternMatrix p q) :
    canonicalMatrix K 𝓜 ∈ patternClassOver K 𝓜 := fun i j ↦ by
  rw [canonicalMatrix_apply]; cases 𝓜 i j <;> simp [NeZero.ne (1 : K)]

/-- The real canonical `{0,1}` matrix belongs to `patternClass 𝓜`. -/
lemma canonicalMatrix_mem_patternClass {p q : Type*} (𝓜 : PatternMatrix p q) :
    canonicalMatrix ℝ 𝓜 ∈ patternClass 𝓜 :=
  canonicalMatrix_mem_patternClassOver ℝ 𝓜

/-- Every real pattern class $\mathcal{P}(\mathcal{M})$ is nonempty. -/
lemma patternClass_nonempty {p q : Type*} (𝓜 : PatternMatrix p q) :
    (patternClass 𝓜).Nonempty :=
  ⟨canonicalMatrix ℝ 𝓜, canonicalMatrix_mem_patternClass 𝓜⟩

/-- `M` belongs to `patternClassOver K 𝓜ᵀ` if and only if `Mᵀ` belongs to `patternClassOver K 𝓜`. -/
lemma mem_patternClassOver_transpose_iff {K : Type*} [Zero K] {p q : Type*}
    {𝓜 : PatternMatrix p q} {M : Matrix q p K} :
    M ∈ patternClassOver K 𝓜ᵀ ↔ Mᵀ ∈ patternClassOver K 𝓜 :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Real specialization of `mem_patternClassOver_transpose_iff`. -/
lemma mem_patternClass_transpose_iff {p q : Type*} {𝓜 : PatternMatrix p q} {M : Matrix q p ℝ} :
    M ∈ patternClass 𝓜ᵀ ↔ Mᵀ ∈ patternClass 𝓜 :=
  mem_patternClassOver_transpose_iff

/-- `Mᵀ` belongs to `patternClassOver K 𝓜ᵀ` iff `M` belongs to `patternClassOver K 𝓜`. -/
@[simp, grind =] lemma transpose_mem_patternClassOver_transpose_iff {K : Type*} [Zero K]
    {p q : Type*} {𝓜 : PatternMatrix p q} {M : Matrix p q K} :
    Mᵀ ∈ patternClassOver K 𝓜ᵀ ↔ M ∈ patternClassOver K 𝓜 :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Taking transposes maps `patternClass 𝓜` bijectively onto `patternClass 𝓜ᵀ`. -/
@[simp, grind =] theorem image_transpose_patternClass {p q : Type*} (𝓜 : PatternMatrix p q) :
    Matrix.transpose '' patternClass 𝓜 = patternClass 𝓜ᵀ := by
  ext M
  exact ⟨fun ⟨_, hN, hEq⟩ ↦ hEq ▸ transpose_mem_patternClassOver_transpose_iff.mpr hN,
    fun hM ↦ ⟨Mᵀ, mem_patternClass_transpose_iff.mp hM, Matrix.transpose_transpose M⟩⟩

/-- Reindexing rows and columns by equivalences preserves pattern-class membership. -/
@[simp, grind =] lemma mem_patternClass_submatrix_iff {p q p' q' : Type*}
    (e₁ : p' ≃ p) (e₂ : q' ≃ q) {𝓜 : PatternMatrix p q} {M : Matrix p q ℝ} :
    M.submatrix e₁ e₂ ∈ patternClass (𝓜.submatrix e₁ e₂) ↔ M ∈ patternClass 𝓜 :=
  ⟨fun h i j ↦ by simpa using h (e₁.symm i) (e₂.symm j), fun h i j ↦ h (e₁ i) (e₂ j)⟩

/-- `Matrix.reindex` by row and column equivalences preserves pattern-class membership. -/
lemma mem_patternClass_reindex_iff {p q p' q' : Type*} (e₁ : p ≃ p') (e₂ : q ≃ q')
    {𝓜 : PatternMatrix p q} {M : Matrix p q ℝ} :
    M.reindex e₁ e₂ ∈ patternClass (𝓜.reindex e₁ e₂) ↔ M ∈ patternClass 𝓜 :=
  mem_patternClass_submatrix_iff e₁.symm e₂.symm

/-- Membership of `T` in `patternClass (Matrix.fromRows 𝓜₁ 𝓜₂)` decomposes into `T.toRows₁` and
`T.toRows₂`. -/
lemma mem_patternClass_fromRows_iff {p₁ p₂ q : Type*} {𝓜₁ : PatternMatrix p₁ q}
    {𝓜₂ : PatternMatrix p₂ q} {T : Matrix (p₁ ⊕ p₂) q ℝ} :
    T ∈ patternClass (Matrix.fromRows 𝓜₁ 𝓜₂) ↔
      T.toRows₁ ∈ patternClass 𝓜₁ ∧ T.toRows₂ ∈ patternClass 𝓜₂ := by
  simp only [mem_patternClass_iff, Sum.forall, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.toRows₁_apply, Matrix.toRows₂_apply]

/-- `Matrix.fromRows M₁ M₂` belongs to `patternClass (Matrix.fromRows 𝓜₁ 𝓜₂)` iff both blocks
match. -/
@[simp, grind =] lemma fromRows_mem_patternClass_iff {p₁ p₂ q : Type*} {𝓜₁ : PatternMatrix p₁ q}
    {𝓜₂ : PatternMatrix p₂ q} {M₁ : Matrix p₁ q ℝ} {M₂ : Matrix p₂ q ℝ} :
    Matrix.fromRows M₁ M₂ ∈ patternClass (Matrix.fromRows 𝓜₁ 𝓜₂) ↔
      M₁ ∈ patternClass 𝓜₁ ∧ M₂ ∈ patternClass 𝓜₂ :=
  mem_patternClass_fromRows_iff

/-- Membership of `T` in `patternClass (Matrix.fromCols 𝓜₁ 𝓜₂)` decomposes into `T.toCols₁` and
`T.toCols₂`. -/
lemma mem_patternClass_fromCols_iff {p q₁ q₂ : Type*} {𝓜₁ : PatternMatrix p q₁}
    {𝓜₂ : PatternMatrix p q₂} {T : Matrix p (q₁ ⊕ q₂) ℝ} :
    T ∈ patternClass (Matrix.fromCols 𝓜₁ 𝓜₂) ↔
      T.toCols₁ ∈ patternClass 𝓜₁ ∧ T.toCols₂ ∈ patternClass 𝓜₂ := by
  simp only [mem_patternClass_iff, Sum.forall, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.toCols₁_apply, Matrix.toCols₂_apply, forall_and]

/-- `Matrix.fromCols M₁ M₂` belongs to `patternClass (Matrix.fromCols 𝓜₁ 𝓜₂)` iff both blocks
match. -/
@[simp, grind =] lemma fromCols_mem_patternClass_iff {p q₁ q₂ : Type*} {𝓜₁ : PatternMatrix p q₁}
    {𝓜₂ : PatternMatrix p q₂} {M₁ : Matrix p q₁ ℝ} {M₂ : Matrix p q₂ ℝ} :
    Matrix.fromCols M₁ M₂ ∈ patternClass (Matrix.fromCols 𝓜₁ 𝓜₂) ↔
      M₁ ∈ patternClass 𝓜₁ ∧ M₂ ∈ patternClass 𝓜₂ :=
  mem_patternClass_fromCols_iff

/-- Every realization `M ∈ patternClass (Matrix.blockDiagonal' 𝓜)` is strictly block-diagonal and
therefore equal to `Matrix.blockDiagonal' (Matrix.blockDiag' M)`. -/
theorem eq_blockDiagonal'_of_mem_patternClass_blockDiagonal' {ι : Type*} [DecidableEq ι]
    {X Y : ι → Type*} {𝓜 : ∀ k, PatternMatrix (X k) (Y k)}
    {M : Matrix (Σ k, X k) (Σ k, Y k) ℝ}
    (hM : M ∈ patternClass (Matrix.blockDiagonal' 𝓜)) :
    M = Matrix.blockDiagonal' (Matrix.blockDiag' M) := by
  ext ⟨k, i⟩ ⟨k', j⟩
  obtain rfl | hkk' := eq_or_ne k k'
  · simp [Matrix.blockDiag'_apply]
  · have hzero := hM ⟨k, i⟩ ⟨k', j⟩
    rw [Matrix.blockDiagonal'_apply_ne 𝓜 i j hkk', PatternEntry.matches_zero] at hzero
    rw [hzero, Matrix.blockDiagonal'_apply_ne _ i j hkk']

/-- Characterization of membership in `patternClass (Matrix.blockDiagonal' 𝓜)`: each diagonal
block belongs to `patternClass (𝓜 k)` and all off-diagonal blocks vanish. -/
theorem mem_patternClass_blockDiagonal'_iff {ι : Type*} [DecidableEq ι]
    {X Y : ι → Type*} {𝓜 : ∀ k, PatternMatrix (X k) (Y k)}
    {M : Matrix (Σ k, X k) (Σ k, Y k) ℝ} :
    M ∈ patternClass (Matrix.blockDiagonal' 𝓜) ↔
      (∀ k, Matrix.blockDiag' M k ∈ patternClass (𝓜 k)) ∧
        ∀ k k' (i : X k) (j : Y k'), k ≠ k' → M ⟨k, i⟩ ⟨k', j⟩ = 0 := by
  constructor
  · intro hM
    refine ⟨fun k i j ↦ by simpa [Matrix.blockDiag'_apply] using hM ⟨k, i⟩ ⟨k, j⟩,
      fun k k' i j hkk' ↦ ?_⟩
    have h := hM ⟨k, i⟩ ⟨k', j⟩
    rwa [Matrix.blockDiagonal'_apply_ne 𝓜 i j hkk', PatternEntry.matches_zero] at h
  · rintro ⟨hdiag, hoff⟩ ⟨k, i⟩ ⟨k', j⟩
    obtain rfl | hkk' := eq_or_ne k k'
    · simpa [Matrix.blockDiag'_apply] using hdiag k i j
    · rw [Matrix.blockDiagonal'_apply_ne 𝓜 i j hkk', PatternEntry.matches_zero]
      exact hoff k k' i j hkk'

/-- `Matrix.blockDiagonal' B` belongs to `patternClass (Matrix.blockDiagonal' 𝓜)` iff every block
`B k` belongs to `patternClass (𝓜 k)`. -/
@[simp, grind =] lemma blockDiagonal'_mem_patternClass_iff {ι : Type*} [DecidableEq ι]
    {X Y : ι → Type*} {𝓜 : ∀ k, PatternMatrix (X k) (Y k)}
    {B : ∀ k, Matrix (X k) (Y k) ℝ} :
    Matrix.blockDiagonal' B ∈ patternClass (Matrix.blockDiagonal' 𝓜) ↔
      ∀ k, B k ∈ patternClass (𝓜 k) := by
  rw [mem_patternClass_blockDiagonal'_iff, Matrix.blockDiag'_blockDiagonal']
  exact and_iff_left (fun k k' i j hkk' ↦ Matrix.blockDiagonal'_apply_ne B i j hkk')

/-- Left multiplication by a diagonal matrix with nonzero diagonal entries preserves
`patternClass 𝓜`. -/
@[simp, grind =] lemma diagonal_mul_mem_patternClass_iff {p q : Type*} [Fintype p] [DecidableEq p]
    {d : p → ℝ} (hd : ∀ i, d i ≠ 0) {𝓜 : PatternMatrix p q} {M : Matrix p q ℝ} :
    Matrix.diagonal d * M ∈ patternClass 𝓜 ↔ M ∈ patternClass 𝓜 := by
  simp only [mem_patternClass_iff, Matrix.diagonal_mul]
  exact forall₂_congr fun i _ ↦ PatternEntry.matches_mul_left_iff (hd i)

/-- Right multiplication by a diagonal matrix with nonzero diagonal entries preserves
`patternClass 𝓜`. -/
@[simp, grind =] lemma mul_diagonal_mem_patternClass_iff {p q : Type*} [Fintype q] [DecidableEq q]
    {d : q → ℝ} (hd : ∀ j, d j ≠ 0) {𝓜 : PatternMatrix p q} {M : Matrix p q ℝ} :
    M * Matrix.diagonal d ∈ patternClass 𝓜 ↔ M ∈ patternClass 𝓜 := by
  simp only [mem_patternClass_iff, Matrix.mul_diagonal]
  exact forall₂_congr fun _ j ↦ PatternEntry.matches_mul_right_iff (hd j)

/-- Mapping `M ∈ patternClass 𝓜` along `algebraMap ℝ ℂ` yields a realization in
`patternClassOver ℂ 𝓜`. -/
lemma map_complex_mem_patternClassOver {p q : Type*} {𝓜 : PatternMatrix p q} {M : Matrix p q ℝ}
    (hM : M ∈ patternClass 𝓜) :
    M.map (algebraMap ℝ ℂ) ∈ patternClassOver ℂ 𝓜 := fun i j ↦ by
  simpa [Matrix.map_apply, PatternEntry.matches_map_algebraMap_complex] using hM i j

/-! ### 4. Full row rank and pattern vector independence -/

/-- Over a field, `M.vecMul` is injective if and only if `M.rank = Fintype.card p`. -/
private lemma vecMul_injective_iff_rank_eq_card {K p q : Type*} [Field K] [Fintype p] [Fintype q]
    (M : Matrix p q K) :
    Function.Injective M.vecMul ↔ M.rank = Fintype.card p := by
  rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hdim := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  rw [Module.finrank_fintype_fun_eq_card K] at hdim
  have hrng : Module.finrank K (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  rw [hrng] at hdim; omega

/-- A pattern matrix $\mathcal{M} \in \{0,\ast,?\}^{p \times q}$ has full row rank if every real
realization $M \in \mathcal{P}(\mathcal{M})$ has injective row-combination map `M.vecMul`
(equivalently, linearly independent rows or rank $|p|$). -/
def HasFullRowRank {p q : Type*} [Fintype p] (𝓜 : PatternMatrix p q) : Prop :=
  ∀ M ∈ patternClass 𝓜, Function.Injective M.vecMul

/-- Definitional unfolding of `HasFullRowRank`. -/
lemma hasFullRowRank_def {p q : Type*} [Fintype p] (𝓜 : PatternMatrix p q) :
    HasFullRowRank 𝓜 = ∀ M ∈ patternClass 𝓜, Function.Injective M.vecMul := rfl

/-- Left kernel characterization of `HasFullRowRank`: $\mathcal{M}$ has full row rank iff
$z^\top M = 0 \implies z = 0$ for all $M \in \mathcal{P}(\mathcal{M})$ and $z \in \mathbb{R}^p$. -/
theorem hasFullRowRank_iff_forall_vecMul_eq_zero {p q : Type*} [Fintype p]
    (𝓜 : PatternMatrix p q) :
    HasFullRowRank 𝓜 ↔ ∀ M ∈ patternClass 𝓜, ∀ z : p → ℝ, z ᵥ* M = 0 → z = 0 := by
  refine forall₂_congr fun M _ ↦ ?_
  rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; simp

/-- Row linear independence characterization of `HasFullRowRank`. -/
theorem hasFullRowRank_iff_forall_linearIndependent {p q : Type*} [Fintype p]
    (𝓜 : PatternMatrix p q) :
    HasFullRowRank 𝓜 ↔ ∀ M ∈ patternClass 𝓜, LinearIndependent ℝ M :=
  forall₂_congr fun _ _ ↦ Matrix.vecMul_injective_iff

/-- Matrix rank characterization of `HasFullRowRank`: every $M \in \mathcal{P}(\mathcal{M})$ has
$\mathrm{rank}(M) = |p|$. -/
theorem hasFullRowRank_iff_forall_rank_eq_card {p q : Type*} [Fintype p] [Fintype q]
    (𝓜 : PatternMatrix p q) :
    HasFullRowRank 𝓜 ↔ ∀ M ∈ patternClass 𝓜, M.rank = Fintype.card p :=
  forall₂_congr fun M _ ↦ vecMul_injective_iff_rank_eq_card M

/-- Any pattern matrix with full row rank has at least as many columns as rows (`|p| ≤ |q|`). -/
theorem card_le_of_hasFullRowRank {p q : Type*} [Fintype p] [Fintype q]
    {𝓜 : PatternMatrix p q} (h : HasFullRowRank 𝓜) :
    Fintype.card p ≤ Fintype.card q := by
  have hrank : (canonicalMatrix ℝ 𝓜).rank = Fintype.card p :=
    (hasFullRowRank_iff_forall_rank_eq_card 𝓜).mp h (canonicalMatrix ℝ 𝓜)
      (canonicalMatrix_mem_patternClass 𝓜)
  exact hrank ▸ Matrix.rank_le_card_width (canonicalMatrix ℝ 𝓜)

/-- One-way helper transporting `HasFullRowRank` back along row and column equivalences. -/
private lemma hasFullRowRank_of_submatrix {p q p' q' : Type*} [Fintype p] [Fintype p']
    (e₁ : p' ≃ p) (e₂ : q' ≃ q) {𝓜 : PatternMatrix p q}
    (h : HasFullRowRank (𝓜.submatrix e₁ e₂)) : HasFullRowRank 𝓜 := by
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero] at h ⊢
  intro M hM z hz
  have hM' : M.submatrix e₁ e₂ ∈ patternClass (𝓜.submatrix e₁ e₂) :=
    (mem_patternClass_submatrix_iff e₁ e₂).mpr hM
  have hz' : (z ∘ e₁) ᵥ* M.submatrix e₁ e₂ = 0 := by
    ext j'
    have hj := congr_fun hz (e₂ j')
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Pi.zero_apply] at hj ⊢
    rwa [e₁.sum_comp (fun i ↦ z i * M i (e₂ j'))]
  have hzero := h (M.submatrix e₁ e₂) hM' (z ∘ e₁) hz'
  ext i
  simpa using congr_fun hzero (e₁.symm i)

/-- `Matrix.submatrix` along equivalences preserves `HasFullRowRank`. -/
@[simp, grind =] theorem hasFullRowRank_submatrix_iff {p q p' q' : Type*} [Fintype p] [Fintype p']
    (e₁ : p' ≃ p) (e₂ : q' ≃ q) (𝓜 : PatternMatrix p q) :
    HasFullRowRank (𝓜.submatrix e₁ e₂) ↔ HasFullRowRank 𝓜 :=
  ⟨hasFullRowRank_of_submatrix e₁ e₂, fun h ↦
    hasFullRowRank_of_submatrix e₁.symm e₂.symm (by simpa using h)⟩

/-- Reindexing rows and columns by equivalences preserves `HasFullRowRank`. -/
theorem hasFullRowRank_reindex_iff {p q p' q' : Type*} [Fintype p] [Fintype p']
    (e₁ : p ≃ p') (e₂ : q ≃ q') (𝓜 : PatternMatrix p q) :
    HasFullRowRank (𝓜.reindex e₁ e₂) ↔ HasFullRowRank 𝓜 :=
  hasFullRowRank_submatrix_iff e₁.symm e₂.symm 𝓜

/-- Appending extra pattern columns on the right preserves `HasFullRowRank`. -/
theorem hasFullRowRank_fromCols_of_left {p q₁ q₂ : Type*} [Fintype p]
    {𝓜 : PatternMatrix p q₁} (h𝓜 : HasFullRowRank 𝓜) (𝓝 : PatternMatrix p q₂) :
    HasFullRowRank (Matrix.fromCols 𝓜 𝓝) := by
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero] at h𝓜 ⊢
  intro T hT z hz
  rw [← Matrix.fromCols_toCols T, Matrix.vecMul_fromCols] at hz
  exact h𝓜 T.toCols₁ (mem_patternClass_fromCols_iff.mp hT).1 z
    (funext fun j ↦ by simpa using congr_fun hz (Sum.inl j))

/-- Left vector-matrix multiplication against `Matrix.blockDiagonal'` acts blockwise. -/
private lemma vecMul_blockDiagonal'_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ k, Fintype (X k)] (B : ∀ k, Matrix (X k) (Y k) ℝ)
    (z : (Σ k, X k) → ℝ) (k : ι) (j : Y k) :
    (z ᵥ* Matrix.blockDiagonal' B) ⟨k, j⟩ = ((fun i ↦ z ⟨k, i⟩) ᵥ* B k) j := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single k]
  · simp
  · exact fun k' hk' ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne B i j hk', mul_zero]

/-- A dependent block-diagonal pattern matrix `Matrix.blockDiagonal' 𝓜` has full row rank if and
only if every diagonal block `𝓜 k` has full row rank. -/
@[simp, grind =] theorem hasFullRowRank_blockDiagonal'_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ k, Fintype (X k)]
    (𝓜 : ∀ k, PatternMatrix (X k) (Y k)) :
    HasFullRowRank (Matrix.blockDiagonal' 𝓜) ↔ ∀ k, HasFullRowRank (𝓜 k) := by
  simp only [hasFullRowRank_iff_forall_vecMul_eq_zero]
  constructor
  · intro h k Mk hMk zk hzk
    let B : ∀ l, Matrix (X l) (Y l) ℝ := fun l ↦
      if hlk : l = k then hlk ▸ Mk else canonicalMatrix ℝ (𝓜 l)
    have hB : Matrix.blockDiagonal' B ∈ patternClass (Matrix.blockDiagonal' 𝓜) := by
      rw [blockDiagonal'_mem_patternClass_iff]; intro l; dsimp [B]
      split_ifs with hlk
      · subst hlk; exact hMk
      · exact canonicalMatrix_mem_patternClass (𝓜 l)
    let z : (Σ l, X l) → ℝ := fun ⟨l, i⟩ ↦ if hlk : l = k then zk (hlk ▸ i) else 0
    have hz : z ᵥ* Matrix.blockDiagonal' B = 0 := by
      ext ⟨l, j⟩
      rw [vecMul_blockDiagonal'_apply, Pi.zero_apply]
      obtain rfl | hlk := eq_or_ne l k
      · simpa [z, B] using congr_fun hzk j
      · rw [show (fun i : X l ↦ z ⟨l, i⟩) = 0 from funext fun _ ↦ dite_eq_right hlk,
          Matrix.zero_vecMul, Pi.zero_apply]
    have hzero := h (Matrix.blockDiagonal' B) hB z hz
    ext i; simpa [z] using congr_fun hzero ⟨k, i⟩
  · intro h M hM z hz
    rw [eq_blockDiagonal'_of_mem_patternClass_blockDiagonal' hM] at hz
    have hblocks := (mem_patternClass_blockDiagonal'_iff.mp hM).1
    ext ⟨k, i⟩
    have hzk : (fun i' ↦ z ⟨k, i'⟩) ᵥ* Matrix.blockDiag' M k = 0 := by
      ext j; rw [← vecMul_blockDiagonal'_apply, hz, Pi.zero_apply, Pi.zero_apply]
    exact congr_fun (h k (Matrix.blockDiag' M k) (hblocks k) _ hzk) i

/-- Column equivalence identifying `(Σ k, Y k) ⊕ (Σ k, Z k)` with `Σ k, Y k ⊕ Z k`. -/
private def sigmaSumDistribEquiv {ι : Type*} {Y Z : ι → Type*} :
    ((Σ k, Y k) ⊕ (Σ k, Z k)) ≃ Σ k, Y k ⊕ Z k where
  toFun | Sum.inl ⟨k, y⟩ => ⟨k, Sum.inl y⟩ | Sum.inr ⟨k, z⟩ => ⟨k, Sum.inr z⟩
  invFun | ⟨k, Sum.inl y⟩ => Sum.inl ⟨k, y⟩ | ⟨k, Sum.inr z⟩ => Sum.inr ⟨k, z⟩
  left_inv x := by rcases x with ⟨k, y⟩ | ⟨k, z⟩ <;> rfl
  right_inv x := by rcases x with ⟨k, y | z⟩ <;> rfl

/-- Reindexing the columns of `Matrix.fromCols (Matrix.blockDiagonal' 𝓐) (Matrix.blockDiagonal' 𝓑)`
by `sigmaSumDistribEquiv` yields `Matrix.blockDiagonal' (fun k ↦ Matrix.fromCols (𝓐 k) (𝓑 k))`. -/
private lemma fromCols_blockDiagonal'_reindex {ι α : Type*} [DecidableEq ι] [Zero α]
    {X Y Z : ι → Type*} (𝓐 : ∀ k, Matrix (X k) (Y k) α) (𝓑 : ∀ k, Matrix (X k) (Z k) α) :
    (Matrix.fromCols (Matrix.blockDiagonal' 𝓐) (Matrix.blockDiagonal' 𝓑)).reindex
      (Equiv.refl (Σ k, X k)) sigmaSumDistribEquiv =
      Matrix.blockDiagonal' (fun k ↦ Matrix.fromCols (𝓐 k) (𝓑 k)) := by
  ext ⟨k, i⟩ ⟨k', y | z⟩ <;> obtain rfl | hkk' := eq_or_ne k k' <;>
    simp [sigmaSumDistribEquiv, Matrix.blockDiagonal'_apply_ne, *]

/-- Full row rank of `[bdiag(𝓐_1,…,𝓐_N)  bdiag(𝓑_1,…,𝓑_N)]` is equivalent to `[𝓐_k  𝓑_k]` having
full row rank for every node index `k`. -/
theorem hasFullRowRank_fromCols_blockDiagonal'_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : ι → Type*} [∀ k, Fintype (X k)]
    (𝓐 : ∀ k, PatternMatrix (X k) (Y k)) (𝓑 : ∀ k, PatternMatrix (X k) (Z k)) :
    HasFullRowRank (Matrix.fromCols (Matrix.blockDiagonal' 𝓐) (Matrix.blockDiagonal' 𝓑)) ↔
      ∀ k, HasFullRowRank (Matrix.fromCols (𝓐 k) (𝓑 k)) := by
  rw [← hasFullRowRank_reindex_iff (Equiv.refl (Σ k, X k)) sigmaSumDistribEquiv,
    fromCols_blockDiagonal'_reindex, hasFullRowRank_blockDiagonal'_iff]

/-- A single-row pattern vector $\mathcal{M} \in \{0,\ast,?\}^{1 \times q}$ is pattern-independent
of $\mathcal{N} \in \{0,\ast,?\}^{r \times q}$ if for every $M \in \mathcal{P}(\mathcal{M})$,
$N \in \mathcal{P}(\mathcal{N})$, $z_1 \in \mathbb{R}$, and $z_2 \in \mathbb{R}^r$, the relation
$z_1 M_0 + z_2^\top N = 0$ forces $z_1 = 0$. -/
def IsPatternIndependent {q r : Type*} [Fintype r]
    (𝓜 : PatternMatrix (Fin 1) q) (𝓝 : PatternMatrix r q) : Prop :=
  ∀ M ∈ patternClass 𝓜, ∀ N ∈ patternClass 𝓝, ∀ (z₁ : ℝ) (z₂ : r → ℝ),
    z₁ • M 0 + z₂ ᵥ* N = 0 → z₁ = 0

/-- Definitional unfolding of `IsPatternIndependent`. -/
lemma isPatternIndependent_def {q r : Type*} [Fintype r]
    (𝓜 : PatternMatrix (Fin 1) q) (𝓝 : PatternMatrix r q) :
    IsPatternIndependent 𝓜 𝓝 =
      ∀ M ∈ patternClass 𝓜, ∀ N ∈ patternClass 𝓝, ∀ (z₁ : ℝ) (z₂ : r → ℝ),
        z₁ • M 0 + z₂ ᵥ* N = 0 → z₁ = 0 := rfl

/-- Stacked-matrix characterization of `IsPatternIndependent`: $\mathcal{M}$ is independent of
$\mathcal{N}$ if and only if every vector in the left kernel of any realization
$T \in \mathcal{P}(\mathrm{col}(\mathcal{M}, \mathcal{N}))$ has zero first coordinate. -/
theorem isPatternIndependent_iff_fromRows {q r : Type*} [Fintype r]
    (𝓜 : PatternMatrix (Fin 1) q) (𝓝 : PatternMatrix r q) :
    IsPatternIndependent 𝓜 𝓝 ↔
      ∀ T ∈ patternClass (Matrix.fromRows 𝓜 𝓝), ∀ z : Fin 1 ⊕ r → ℝ,
        z ᵥ* T = 0 → z (Sum.inl 0) = 0 := by
  constructor
  · intro h T hT z hz
    have hblocks := mem_patternClass_fromRows_iff.mp hT
    rw [← Matrix.fromRows_toRows T, Matrix.vecMul_fromRows] at hz
    have hrow0 : (z ∘ Sum.inl) ᵥ* T.toRows₁ = z (Sum.inl 0) • T.toRows₁ 0 := by
      ext j; simp [Matrix.vecMul, dotProduct]
    rw [hrow0] at hz
    exact h T.toRows₁ hblocks.1 T.toRows₂ hblocks.2 (z (Sum.inl 0)) (z ∘ Sum.inr) hz
  · intro h M hM N hN z₁ z₂ hz
    let z : Fin 1 ⊕ r → ℝ := Sum.elim (fun _ ↦ z₁) z₂
    refine h (Matrix.fromRows M N) (fromRows_mem_patternClass_iff.mpr ⟨hM, hN⟩) z ?_
    rw [Matrix.vecMul_fromRows]
    have hrow0 : (z ∘ Sum.inl) ᵥ* M = z₁ • M 0 := by ext j; simp [z, Matrix.vecMul, dotProduct]
    rw [hrow0]; exact hz

/-- One-way helper transporting `IsPatternIndependent` back along row and column equivalences. -/
private lemma isPatternIndependent_of_reindex {q q' r r' : Type*} [Fintype r] [Fintype r']
    (e_col : q ≃ q') (e_row : r ≃ r')
    {𝓜 : PatternMatrix (Fin 1) q} {𝓝 : PatternMatrix r q}
    (h : IsPatternIndependent (𝓜.reindex (Equiv.refl (Fin 1)) e_col) (𝓝.reindex e_row e_col)) :
    IsPatternIndependent 𝓜 𝓝 := by
  intro M hM N hN z₁ z₂ hz
  refine h _ ((mem_patternClass_reindex_iff _ _).mpr hM) _
    ((mem_patternClass_reindex_iff _ _).mpr hN) z₁ (z₂ ∘ e_row.symm) ?_
  ext j'
  have hj := congr_fun hz (e_col.symm j')
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
    Pi.zero_apply] at hj ⊢
  have hM0 : (M.reindex (Equiv.refl (Fin 1)) e_col) 0 j' = M 0 (e_col.symm j') := rfl
  have hNsum : (∑ i : r', (z₂ ∘ e_row.symm) i * (N.reindex e_row e_col) i j') =
      ∑ x : r, z₂ x * N x (e_col.symm j') :=
    e_row.symm.sum_comp (fun x ↦ z₂ x * N x (e_col.symm j'))
  rw [hM0, hNsum]; exact hj

/-- `IsPatternIndependent` is invariant under reindexing columns by `e_col : q ≃ q'` and rows of
`𝓝` by `e_row : r ≃ r'`. -/
theorem isPatternIndependent_reindex_iff {q q' r r' : Type*} [Fintype r] [Fintype r']
    (e_col : q ≃ q') (e_row : r ≃ r')
    (𝓜 : PatternMatrix (Fin 1) q) (𝓝 : PatternMatrix r q) :
    IsPatternIndependent (𝓜.reindex (Equiv.refl (Fin 1)) e_col) (𝓝.reindex e_row e_col) ↔
      IsPatternIndependent 𝓜 𝓝 :=
  ⟨isPatternIndependent_of_reindex e_col e_row, fun h ↦
    isPatternIndependent_of_reindex e_col.symm e_row.symm (by simpa using h)⟩

/-- Column reindexing invariance of `IsPatternIndependent`. -/
theorem isPatternIndependent_submatrix_col_iff {q q' r : Type*} [Fintype r]
    (e_col : q' ≃ q) (𝓜 : PatternMatrix (Fin 1) q) (𝓝 : PatternMatrix r q) :
    IsPatternIndependent (𝓜.submatrix id e_col) (𝓝.submatrix id e_col) ↔
      IsPatternIndependent 𝓜 𝓝 :=
  isPatternIndependent_reindex_iff e_col.symm (Equiv.refl r) 𝓜 𝓝

/-- Row reindexing invariance of `IsPatternIndependent` in its second argument. -/
theorem isPatternIndependent_submatrix_row_iff {q r r' : Type*} [Fintype r] [Fintype r']
    (e_row : r' ≃ r) (𝓜 : PatternMatrix (Fin 1) q) (𝓝 : PatternMatrix r q) :
    IsPatternIndependent 𝓜 (𝓝.submatrix e_row id) ↔ IsPatternIndependent 𝓜 𝓝 :=
  isPatternIndependent_reindex_iff (Equiv.refl q) e_row.symm 𝓜 𝓝

/-! ### 5. Pattern matrix addition, multiplication, and unit-star exactness -/

/-- Pointwise matrix multiplication $\mathcal{S} \cdot \mathcal{T} = \{MN \mid M \in \mathcal{S},
N \in \mathcal{T}\}$ of sets of matrices of compatible dimensions, extending `Pointwise` `Set.mul`
from square matrices to rectangular matrices. -/
@[default_instance 100]
scoped instance instHMulSetMatrix {p q s α : Type*} [Fintype q] [Mul α] [AddCommMonoid α] :
    HMul (Set (Matrix p q α)) (Set (Matrix q s α)) (Set (Matrix p s α)) where
  hMul S T := Set.image2 (· * ·) S T

/-- Membership in the pointwise product `patternClass 𝓜 * patternClass 𝓝` of two pattern classes. -/
lemma mem_patternClass_mul_iff {p q s : Type*} [Fintype q]
    {𝓜 : PatternMatrix p q} {𝓝 : PatternMatrix q s} {P : Matrix p s ℝ} :
    P ∈ patternClass 𝓜 * patternClass 𝓝 ↔
      ∃ M ∈ patternClass 𝓜, ∃ N ∈ patternClass 𝓝, M * N = P := Iff.rfl

/-- Explicit `Set.image2` form of the Minkowski sum `patternClass 𝓜 + patternClass 𝓝`. -/
lemma patternClass_pointwise_add_eq_image2 {p q : Type*} (𝓜 𝓝 : PatternMatrix p q) :
    patternClass 𝓜 + patternClass 𝓝 = Set.image2 (· + ·) (patternClass 𝓜) (patternClass 𝓝) :=
  Set.image2_add.symm

/-- Explicit `Set.image2` form of the pointwise matrix product `patternClass 𝓜 * patternClass 𝓝`. -/
lemma patternClass_pointwise_mul_eq_image2 {p q s : Type*} [Fintype q]
    (𝓜 : PatternMatrix p q) (𝓝 : PatternMatrix q s) :
    patternClass 𝓜 * patternClass 𝓝 = Set.image2 (· * ·) (patternClass 𝓜) (patternClass 𝓝) := rfl

/-- Exactness of Minkowski addition for pattern classes:
$\mathcal{P}(\mathcal{M}) + \mathcal{P}(\mathcal{N}) = \mathcal{P}(\mathcal{M} + \mathcal{N})$. -/
theorem patternClass_add {p q : Type*} (𝓜 𝓝 : PatternMatrix p q) :
    patternClass 𝓜 + patternClass 𝓝 = patternClass (𝓜 + 𝓝) := by
  ext S; rw [Set.mem_add, mem_patternClass_iff]
  refine ⟨fun ⟨M, hM, N, hN, hEq⟩ i j ↦
    hEq ▸ PatternEntry.matches_add_iff.mp ⟨M i j, N i j, hM i j, hN i j, rfl⟩, fun hS ↦ ?_⟩
  choose X Y hX hY hXY using fun i j ↦ PatternEntry.matches_add_iff.mpr (hS i j)
  exact ⟨Matrix.of X, hX, Matrix.of Y, hY, Matrix.ext hXY⟩

/-- `Set.image2` formulation of `patternClass_add` without `Pointwise` notation. -/
theorem image2_add_patternClass {p q : Type*} (𝓜 𝓝 : PatternMatrix p q) :
    Set.image2 (· + ·) (patternClass 𝓜) (patternClass 𝓝) = patternClass (𝓜 + 𝓝) := by
  rw [← patternClass_pointwise_add_eq_image2, patternClass_add]

/-- General inclusion $\mathcal{P}(\mathcal{M})\mathcal{P}(\mathcal{N}) \subseteq
\mathcal{P}(\mathcal{M}\mathcal{N})$ for arbitrary pattern matrices of compatible dimensions. -/
theorem patternClass_mul_subset {p q s : Type*} [Fintype q]
    (𝓜 : PatternMatrix p q) (𝓝 : PatternMatrix q s) :
    patternClass 𝓜 * patternClass 𝓝 ⊆ patternClass (𝓜 * 𝓝) := by
  rintro _ ⟨M, hM, N, hN, rfl⟩ i j; dsimp only; rw [Matrix.mul_apply, Matrix.mul_apply]
  exact (PatternEntry.matches_sum_iff Finset.univ (fun l ↦ 𝓜 i l * 𝓝 l j) _).mp
    ⟨fun l ↦ M i l * N l j, fun l _ ↦ PatternEntry.matches_mul (hM i l) (hN l j), rfl⟩

/-- `Set.image2` formulation of `patternClass_mul_subset` without `Pointwise` notation. -/
theorem image2_mul_patternClass_subset {p q s : Type*} [Fintype q]
    (𝓜 : PatternMatrix p q) (𝓝 : PatternMatrix q s) :
    Set.image2 (· * ·) (patternClass 𝓜) (patternClass 𝓝) ⊆ patternClass (𝓜 * 𝓝) :=
  patternClass_mul_subset 𝓜 𝓝

/-- Explicit $2 \times 1$ and $1 \times 2$ all-`star` witness showing that equality
$\mathcal{P}(\mathcal{M})\mathcal{P}(\mathcal{N}) = \mathcal{P}(\mathcal{M}\mathcal{N})$ fails in
general because every matrix in $\mathcal{P}(\mathcal{M})\mathcal{P}(\mathcal{N})$ has rank at
most $1$, whereas $\begin{bmatrix} 1 & 2 \\ 3 & 4 \end{bmatrix} \in
\mathcal{P}(\mathcal{M}\mathcal{N})$ is nonsingular. -/
theorem exists_patternClass_mul_ne :
    ∃ (𝓜 : PatternMatrix (Fin 2) (Fin 1)) (𝓝 : PatternMatrix (Fin 1) (Fin 2)),
      patternClass 𝓜 * patternClass 𝓝 ≠ patternClass (𝓜 * 𝓝) := by
  let 𝓜 : PatternMatrix (Fin 2) (Fin 1) := Matrix.of fun _ _ ↦ .star
  let 𝓝 : PatternMatrix (Fin 1) (Fin 2) := Matrix.of fun _ _ ↦ .star
  refine ⟨𝓜, 𝓝, fun hEq ↦ ?_⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
  have hS : S ∈ patternClass (𝓜 * 𝓝) := by
    rw [mem_patternClass_iff]
    simp only [Fin.forall_fin_two, S, 𝓜, 𝓝, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      PatternEntry.mul_star, PatternEntry.matches_star, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [← hEq, mem_patternClass_mul_iff] at hS
  rcases hS with ⟨M, _, N, _, hMN⟩
  have h00 : M 0 0 * N 0 0 = 1 := by simpa [S, Matrix.mul_apply] using congr_fun₂ hMN 0 0
  have h01 : M 0 0 * N 0 1 = 2 := by simpa [S, Matrix.mul_apply] using congr_fun₂ hMN 0 1
  have h10 : M 1 0 * N 0 0 = 3 := by simpa [S, Matrix.mul_apply] using congr_fun₂ hMN 1 0
  have h11 : M 1 0 * N 0 1 = 4 := by simpa [S, Matrix.mul_apply] using congr_fun₂ hMN 1 1
  have hdet : (M 0 0 * N 0 0) * (M 1 0 * N 0 1) = (M 0 0 * N 0 1) * (M 1 0 * N 0 0) := by ring
  rw [h00, h01, h10, h11] at hdet; norm_num at hdet

/-- Unit-$\ast$ row condition on a pattern matrix $\mathcal{N}$: every row of $\mathcal{N}$ has
exactly one entry equal to `star` and all remaining entries equal to `0`. -/
def HasUnitStarRows {q s : Type*} (𝓝 : PatternMatrix q s) : Prop :=
  ∀ i : q, ∃ j : s, 𝓝 i j = .star ∧ ∀ j' : s, j' ≠ j → 𝓝 i j' = 0

/-- Definitional unfolding of `HasUnitStarRows`. -/
lemma hasUnitStarRows_def {q s : Type*} (𝓝 : PatternMatrix q s) :
    HasUnitStarRows 𝓝 = ∀ i : q, ∃ j : s, 𝓝 i j = .star ∧ ∀ j' : s, j' ≠ j → 𝓝 i j' = 0 := rfl

/-- Unit-$\ast$ column condition on a pattern matrix $\mathcal{M}$: every column of $\mathcal{M}$
has exactly one entry equal to `star` and all remaining entries equal to `0`. -/
def HasUnitStarCols {p q : Type*} (𝓜 : PatternMatrix p q) : Prop :=
  ∀ j : q, ∃ i : p, 𝓜 i j = .star ∧ ∀ i' : p, i' ≠ i → 𝓜 i' j = 0

/-- Definitional unfolding of `HasUnitStarCols`. -/
lemma hasUnitStarCols_def {p q : Type*} (𝓜 : PatternMatrix p q) :
    HasUnitStarCols 𝓜 = ∀ j : q, ∃ i : p, 𝓜 i j = .star ∧ ∀ i' : p, i' ≠ i → 𝓜 i' j = 0 := rfl

/-- Transpose duality: `𝓝ᵀ` has unit-`star` columns if and only if `𝓝` has unit-`star` rows. -/
@[simp, grind =] lemma hasUnitStarCols_transpose_iff {q s : Type*} (𝓝 : PatternMatrix q s) :
    HasUnitStarCols 𝓝ᵀ ↔ HasUnitStarRows 𝓝 := Iff.rfl

/-- Transpose duality: `𝓜ᵀ` has unit-`star` rows if and only if `𝓜` has unit-`star` columns. -/
@[simp, grind =] lemma hasUnitStarRows_transpose_iff {p q : Type*} (𝓜 : PatternMatrix p q) :
    HasUnitStarRows 𝓜ᵀ ↔ HasUnitStarCols 𝓜 := Iff.rfl

/-- A dependent block-diagonal pattern matrix `Matrix.blockDiagonal' 𝓝` has unit-`star` rows if
and only if each diagonal block `𝓝 k` has unit-`star` rows. -/
@[simp, grind =] theorem hasUnitStarRows_blockDiagonal'_iff {ι : Type*} [DecidableEq ι]
    {Q S : ι → Type*} (𝓝 : ∀ k, PatternMatrix (Q k) (S k)) :
    HasUnitStarRows (Matrix.blockDiagonal' 𝓝) ↔ ∀ k, HasUnitStarRows (𝓝 k) := by
  constructor
  · intro h k i
    obtain ⟨⟨k', j⟩, hstar, hzero⟩ := h ⟨k, i⟩
    obtain rfl | hkk' := eq_or_ne k k'
    · refine ⟨j, by simpa using hstar, fun j' hj' ↦ ?_⟩
      simpa using hzero ⟨k, j'⟩ (fun heq ↦ hj' (eq_of_heq (Sigma.mk.inj heq).2))
    · rw [Matrix.blockDiagonal'_apply_ne 𝓝 i j hkk'] at hstar
      exact absurd hstar PatternEntry.zero_ne_star
  · intro h ⟨k, i⟩
    obtain ⟨j, hstar, hzero⟩ := h k i
    refine ⟨⟨k, j⟩, by simpa using hstar, fun ⟨k', j'⟩ hne ↦ ?_⟩
    obtain rfl | hkk' := eq_or_ne k k'
    · simpa using hzero j' (fun hjj ↦ hne (congrArg (Sigma.mk k) hjj))
    · exact Matrix.blockDiagonal'_apply_ne 𝓝 i j' hkk'

/-- A dependent block-diagonal pattern matrix `Matrix.blockDiagonal' 𝓜` has unit-`star` columns if
and only if each diagonal block `𝓜 k` has unit-`star` columns. -/
@[simp, grind =] theorem hasUnitStarCols_blockDiagonal'_iff {ι : Type*} [DecidableEq ι]
    {P Q : ι → Type*} (𝓜 : ∀ k, PatternMatrix (P k) (Q k)) :
    HasUnitStarCols (Matrix.blockDiagonal' 𝓜) ↔ ∀ k, HasUnitStarCols (𝓜 k) := by
  rw [← hasUnitStarRows_transpose_iff, Matrix.blockDiagonal'_transpose,
    hasUnitStarRows_blockDiagonal'_iff]; simp

/-- When `𝓜` has unit-`star` columns, every matrix in $\mathcal{P}(\mathcal{M}\mathcal{N})$ is
realized as `canonicalMatrix ℝ 𝓜 * N` for a suitable $N \in \mathcal{P}(\mathcal{N})$ — a single
fixed $\{0,1\}$-valued matrix in $\mathcal{P}(\mathcal{M})$ suffices simultaneously for all right
factors. -/
theorem image_canonicalMatrix_mul_eq_patternClass_mul {p q s : Type*} [Fintype q]
    {𝓜 : PatternMatrix p q} (h𝓜 : HasUnitStarCols 𝓜) (𝓝 : PatternMatrix q s) :
    (fun N ↦ canonicalMatrix ℝ 𝓜 * N) '' patternClass 𝓝 = patternClass (𝓜 * 𝓝) := by
  classical
  ext S; refine ⟨fun ⟨N, hN, hEq⟩ ↦ hEq ▸ patternClass_mul_subset 𝓜 𝓝
    ⟨canonicalMatrix ℝ 𝓜, canonicalMatrix_mem_patternClass 𝓜, N, hN, rfl⟩, fun hS ↦ ?_⟩
  choose φ hφ_star hφ_zero using h𝓜
  have hfib : ∀ (i : p) (j : s), (∑ l : q with φ l = i, 𝓝 l j).Matches (S i j) := fun i j ↦ by
    have hsum_eq : (𝓜 * 𝓝) i j = ∑ l : q with φ l = i, 𝓝 l j := by
      rw [Matrix.mul_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hli : φ l = i
      · subst hli; rw [ite_eq_left rfl, hφ_star l, PatternEntry.star_mul]
      · rw [ite_eq_right hli, hφ_zero l i (Ne.symm hli), zero_mul]
    exact hsum_eq ▸ hS i j
  choose g hg_match hg_sum using fun i j ↦
    (PatternEntry.matches_sum_iff _ (fun l ↦ 𝓝 l j) (S i j)).mpr (hfib i j)
  refine ⟨Matrix.of fun l j ↦ g (φ l) j l,
    fun l j ↦ hg_match (φ l) j l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, rfl⟩), ?_⟩
  dsimp only; ext i j
  rw [Matrix.mul_apply, ← hg_sum i j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [canonicalMatrix_apply]
  by_cases hli : φ l = i
  · subst hli; simp [hφ_star l]
  · simp [hli, hφ_zero l i (Ne.symm hli)]

/-- Dual canonical-realization theorem: when `𝓝` has unit-`star` rows, every matrix in
$\mathcal{P}(\mathcal{M}\mathcal{N})$ is realized as `M * canonicalMatrix ℝ 𝓝` for some
$M \in \mathcal{P}(\mathcal{M})$. -/
theorem image_mul_canonicalMatrix_eq_patternClass_mul {p q s : Type*} [Fintype q]
    (𝓜 : PatternMatrix p q) {𝓝 : PatternMatrix q s} (h𝓝 : HasUnitStarRows 𝓝) :
    (fun M ↦ M * canonicalMatrix ℝ 𝓝) '' patternClass 𝓜 = patternClass (𝓜 * 𝓝) := by
  have hdual := image_canonicalMatrix_mul_eq_patternClass_mul (𝓜 := 𝓝ᵀ) h𝓝 𝓜ᵀ
  ext S; refine ⟨fun ⟨M, hM, hEq⟩ ↦ hEq ▸ patternClass_mul_subset 𝓜 𝓝
    ⟨M, hM, canonicalMatrix ℝ 𝓝, canonicalMatrix_mem_patternClass 𝓝, rfl⟩, fun hS ↦ ?_⟩
  have hSt : Sᵀ ∈ patternClass (𝓝ᵀ * 𝓜ᵀ) := by
    rw [← Matrix.transpose_mul]; exact transpose_mem_patternClassOver_transpose_iff.mpr hS
  rw [← hdual] at hSt; rcases hSt with ⟨Mt, hMt, hEq⟩
  refine ⟨Mtᵀ, mem_patternClass_transpose_iff.mp hMt, ?_⟩
  apply_fun Matrix.transpose at hEq
  simpa [Matrix.transpose_mul, canonicalMatrix_transpose] using hEq

/-- Exactness of pattern-class multiplication under unit-`star` structure:
$\mathcal{P}(\mathcal{M})\mathcal{P}(\mathcal{N}) = \mathcal{P}(\mathcal{M}\mathcal{N})$ whenever
either $\mathcal{N}$ has unit-$\ast$ rows or $\mathcal{M}$ has unit-$\ast$ columns. -/
theorem patternClass_mul_eq_of_unitStar {p q s : Type*} [Fintype q]
    {𝓜 : PatternMatrix p q} {𝓝 : PatternMatrix q s}
    (h : HasUnitStarRows 𝓝 ∨ HasUnitStarCols 𝓜) :
    patternClass 𝓜 * patternClass 𝓝 = patternClass (𝓜 * 𝓝) := by
  refine Set.Subset.antisymm (patternClass_mul_subset 𝓜 𝓝) ?_
  rcases h with h𝓝 | h𝓜
  · rw [← image_mul_canonicalMatrix_eq_patternClass_mul 𝓜 h𝓝]
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨M, hM, canonicalMatrix ℝ 𝓝, canonicalMatrix_mem_patternClass 𝓝, rfl⟩
  · rw [← image_canonicalMatrix_mul_eq_patternClass_mul h𝓜 𝓝]
    rintro _ ⟨N, hN, rfl⟩
    exact ⟨canonicalMatrix ℝ 𝓜, canonicalMatrix_mem_patternClass 𝓜, N, hN, rfl⟩

/-- `Set.image2` formulation of `patternClass_mul_eq_of_unitStar` without `Pointwise` notation. -/
theorem image2_mul_patternClass_eq_of_unitStar {p q s : Type*} [Fintype q]
    {𝓜 : PatternMatrix p q} {𝓝 : PatternMatrix q s}
    (h : HasUnitStarRows 𝓝 ∨ HasUnitStarCols 𝓜) :
    Set.image2 (· * ·) (patternClass 𝓜) (patternClass 𝓝) = patternClass (𝓜 * 𝓝) :=
  patternClass_mul_eq_of_unitStar h

/-- Simultaneous structured-network realization theorem: when $\mathcal{B}$ has unit-$\ast$ columns
and $\mathcal{C}$ has unit-$\ast$ rows, any pair $X \in \mathcal{P}(\mathcal{A} +
\mathcal{B}\mathcal{W}\mathcal{C})$ and $Y \in \mathcal{P}(\mathcal{B}\mathcal{H})$ can be
realized simultaneously as $X = A + BWC$ and $Y = BH$ with a **common** matrix
$B \in \mathcal{P}(\mathcal{B})$ together with $A \in \mathcal{P}(\mathcal{A})$,
$C \in \mathcal{P}(\mathcal{C})$, $W \in \mathcal{P}(\mathcal{W})$, and
$H \in \mathcal{P}(\mathcal{H})$. -/
theorem exists_common_realization_of_unitStar {n r p m : Type*} [Fintype r] [Fintype p]
    {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n r} {𝓒 : PatternMatrix p n}
    {𝓦 : PatternMatrix r p} {𝓗 : PatternMatrix r m}
    (h𝓑 : HasUnitStarCols 𝓑) (h𝓒 : HasUnitStarRows 𝓒)
    {X : Matrix n n ℝ} {Y : Matrix n m ℝ}
    (hX : X ∈ patternClass (𝓐 + 𝓑 * 𝓦 * 𝓒)) (hY : Y ∈ patternClass (𝓑 * 𝓗)) :
    ∃ A ∈ patternClass 𝓐, ∃ B ∈ patternClass 𝓑, ∃ C ∈ patternClass 𝓒,
      ∃ W ∈ patternClass 𝓦, ∃ H ∈ patternClass 𝓗, X = A + B * W * C ∧ Y = B * H := by
  rw [Matrix.mul_assoc, ← patternClass_add, Set.mem_add] at hX
  rcases hX with ⟨A, hA, Z, hZ, rfl⟩
  rw [← image_canonicalMatrix_mul_eq_patternClass_mul h𝓑 (𝓦 * 𝓒)] at hZ
  rcases hZ with ⟨U, hU, rfl⟩
  rw [← image_mul_canonicalMatrix_eq_patternClass_mul 𝓦 h𝓒] at hU
  rcases hU with ⟨W, hW, rfl⟩
  rw [← image_canonicalMatrix_mul_eq_patternClass_mul h𝓑 𝓗] at hY
  rcases hY with ⟨H, hH, rfl⟩
  exact ⟨A, hA, canonicalMatrix ℝ 𝓑, canonicalMatrix_mem_patternClass 𝓑,
    canonicalMatrix ℝ 𝓒, canonicalMatrix_mem_patternClass 𝓒, W, hW, H, hH,
    by rw [Matrix.mul_assoc], rfl⟩

/-! ### 6. Diagonal modification $\bar{\mathcal{X}}$ (`diagModify`) -/

/-- Diagonal modification $\bar{\mathcal{X}}$ of a square pattern matrix $\mathcal{X}$: diagonal
entries equal to `0` become `star`, nonzero diagonal entries (`star` or `qmark`) become `qmark`,
and off-diagonal entries are unchanged. -/
def diagModify {n : Type*} [DecidableEq n] (𝓧 : PatternMatrix n n) : PatternMatrix n n :=
  Matrix.of fun i j ↦ if i = j then (if 𝓧 i j = 0 then .star else .qmark) else 𝓧 i j

/-- Explicit definition of `diagModify`. -/
lemma diagModify_def {n : Type*} [DecidableEq n] (𝓧 : PatternMatrix n n) :
    diagModify 𝓧 =
      Matrix.of (fun i j ↦ if i = j then (if 𝓧 i j = 0 then .star else .qmark) else 𝓧 i j) :=
  rfl

/-- Diagonal entry evaluation of `diagModify 𝓧`. -/
@[simp, grind =] lemma diagModify_apply_diag {n : Type*} [DecidableEq n] (𝓧 : PatternMatrix n n)
    (i : n) : diagModify 𝓧 i i = if 𝓧 i i = 0 then .star else .qmark := by simp [diagModify]

/-- Off-diagonal entry evaluation of `diagModify 𝓧`. -/
@[simp, grind =] lemma diagModify_apply_offDiag {n : Type*} [DecidableEq n]
    (𝓧 : PatternMatrix n n) {i j : n} (hij : i ≠ j) :
    diagModify 𝓧 i j = 𝓧 i j := by simp [diagModify, hij]

/-- In `PatternEntry`, the diagonal modification $\bar{\mathcal{X}}$ equals $\mathcal{X} + I$. -/
theorem diagModify_eq_add_one {n : Type*} [DecidableEq n] (𝓧 : PatternMatrix n n) :
    diagModify 𝓧 = 𝓧 + 1 := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · rw [diagModify_apply_diag, Matrix.add_apply, Matrix.one_apply_eq]; cases 𝓧 i i <;> rfl
  · rw [diagModify_apply_offDiag 𝓧 hij, Matrix.add_apply, Matrix.one_apply_ne hij, add_zero]

/-- Diagonal modification commutes with adding any square pattern matrix on the right:
$\overline{\mathcal{X} + \mathcal{Y}} = \bar{\mathcal{X}} + \mathcal{Y}$. -/
theorem diagModify_add {n : Type*} [DecidableEq n] (𝓧 𝓨 : PatternMatrix n n) :
    diagModify (𝓧 + 𝓨) = diagModify 𝓧 + 𝓨 := by
  rw [diagModify_eq_add_one, diagModify_eq_add_one, add_right_comm]

/-- Diagonal modification distributes across dependent block-diagonal pattern matrices:
$\overline{\mathrm{bdiag}(\mathcal{A}_1, \ldots, \mathcal{A}_N)} =
\mathrm{bdiag}(\bar{\mathcal{A}}_1, \ldots, \bar{\mathcal{A}}_N)$. -/
@[simp, grind =] theorem diagModify_blockDiagonal' {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ k, DecidableEq (X k)] (𝓐 : ∀ k, PatternMatrix (X k) (X k)) :
    diagModify (Matrix.blockDiagonal' 𝓐) =
      Matrix.blockDiagonal' (fun k ↦ diagModify (𝓐 k)) := by
  simp_rw [diagModify_eq_add_one]
  rw [← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_add]; rfl

/-- Shifting any matrix $X \in \mathcal{P}_K(\mathcal{X})$ by a nonzero scalar multiple of the
identity produces a matrix in $\mathcal{P}_K(\bar{\mathcal{X}})$. -/
lemma sub_smul_one_mem_patternClassOver_diagModify {K n : Type*} [Ring K] [DecidableEq n]
    {𝓧 : PatternMatrix n n} {X : Matrix n n K} (hX : X ∈ patternClassOver K 𝓧)
    {s : K} (hs : s ≠ 0) :
    X - s • (1 : Matrix n n K) ∈ patternClassOver K (diagModify 𝓧) := fun i j ↦ by
  obtain rfl | hij := eq_or_ne i j
  · have hii := hX i i
    rw [diagModify_apply_diag, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    cases h : 𝓧 i i <;> simp_all [PatternEntry.zero_eq_zero]
  · simpa [hij] using hX i j

end Papers.arxiv_2012_09087
