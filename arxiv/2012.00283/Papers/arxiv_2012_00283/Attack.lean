module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chris Monico and Ayan Mahalanobis, "A remark on MAKE -- a Matrix Action Key Exchange",
arXiv:2012.00283 (v1), https://arxiv.org/abs/2012.00283. Original paper copyright (c) 2020 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2012_00283.Protocol
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Linear-Algebraic Attack on MAKE (Section 3)

This module formalizes Section 3 (*An attack on MAKE*) of Chris Monico and Ayan Mahalanobis,
"A remark on MAKE -- a Matrix Action Key Exchange" (`arXiv:2012.00283v1`,
`make_paper.tex`, lines 68–125).

Given public MAKE parameters $M, H$ and intercepted public matrices
$A = \sum_{i=0}^{m-1} H^i M H^i$ and $B = \sum_{i=0}^{n-1} H^i M H^i$, an eavesdropper defines the
public target difference matrix
$$Z = H A H + M - A = H^m M H^m.$$
1. **Key-recovery criterion (`lemma_RS`, Lemma 1)**: Any matrices $R, S$ commuting with $H$ and
   satisfying $R M S = H A H + M - A$ recover the shared secret key via $R B S + A = K$, without
   recovering the private exponents $m, n$.
2. **Polynomial attack Equation (1) (`IsMAKEPolySolution`)**: Seeking polynomials
   $f, g \in R[t]$ with $f(H) M = Z g(H)$ and $g(H)$ invertible yields $R = f(H)$ and
   $S = g(H)^{-1}$ satisfying Lemma 1. When $H$ has multiplicative order $\nu = \mathrm{orderOf}(H)$
   (or any $\nu > 0$ with $H^\nu = 1$), the monomials $f(t) = t^m$ and $g(t) = t^{\nu - m}$ (for
   $m \le \nu$) or $g(t) = t^{\nu - (m \bmod \nu)}$ (for arbitrary $m \in \mathbb{N}$) always form
   a valid solution with $g(H)$ invertible.
3. **Cayley–Hamilton degree reduction and homogeneous linear system Equation (2)**: By the
   Cayley–Hamilton theorem (`exists_evalTrunc_eq_aeval`), every polynomial evaluation $P(H)$ on a
   $k \times k$ matrix $H$ reduces to a degree-$\le k-1$ truncated evaluation
   $\mathrm{evalTrunc}(H, c) = \sum_{i=0}^{k-1} c_i H^i$. Equation (1) therefore
   reduces to the homogeneous linear system Equation (2)
   $$\sum_{i=0}^{k-1} f_i H^i M = \sum_{i=0}^{k-1} g_i Z H^i$$
   of $k^2$ equations in $2k$ unknowns (`makeLinearSystemMap`, `makeSolutionSubmodule`).
4. **1-dimensional solution space property**: When the solution space `makeSolutionSubmodule` has
   dimension $1$ over a finite field, every nonzero solution $(f, g)$ automatically produces an
   invertible matrix $g(H)$.

## Main declarations

* `Papers.arxiv_2012_00283.makeZ`: The public target difference matrix $Z = H A H + M - A$.
* `Papers.arxiv_2012_00283.makeZ_eq_pow_mul_pow`: The telescoping identity $Z = H^m M H^m$.
* `Papers.arxiv_2012_00283.lemma_RS`, `Papers.arxiv_2012_00283.lemma_RS_with_keys`,
  `Papers.arxiv_2012_00283.lemma_RS_matrix`: Lemma 1 proving $R B S + A = K$
  whenever $R, S$ commute with $H$ and $R M S = H A H + M - A$.
* `Papers.arxiv_2012_00283.IsMAKEPolySolution`: Polynomial Equation (1),
  $f(H) M = Z g(H)$.
* `Papers.arxiv_2012_00283.lemma_RS_of_isMAKEPolySolution`,
  `Papers.arxiv_2012_00283.lemma_RS_of_isMAKEPolySolution_matrix`: Reduction of Lemma 1 to
  polynomial solutions with invertible $g(H)$.
* `Papers.arxiv_2012_00283.isMAKEPolySolution_monomial_of_le`,
  `Papers.arxiv_2012_00283.isMAKEPolySolution_monomial_mod`,
  `Papers.arxiv_2012_00283.orderOf_pos_of_isUnit`,
  `Papers.arxiv_2012_00283.isMAKEPolySolution_monomial_orderOf_of_le`,
  `Papers.arxiv_2012_00283.exists_isMAKEPolySolution_of_isUnit`: Existence of polynomial
  solutions $(t^m, t^{\nu-m})$ from finite multiplicative order $\nu = \mathrm{orderOf}(H)$.
* `Papers.arxiv_2012_00283.evalTrunc`, `Papers.arxiv_2012_00283.exists_evalTrunc_eq_aeval`:
  Truncated degree-$\le k-1$ evaluation $\sum_{i=0}^{k-1} c_i H^i$ and Cayley–Hamilton degree
  reduction.
* `Papers.arxiv_2012_00283.IsMAKELinearSolution`, `Papers.arxiv_2012_00283.makeLinearSystemMap`,
  `Papers.arxiv_2012_00283.makeSolutionSubmodule`,
  `Papers.arxiv_2012_00283.exists_mem_makeSolutionSubmodule_isUnit`: Homogeneous linear system
  Equation (2) of $k^2$ equations in $2k$ unknowns and existence of an invertible solution.
* `Papers.arxiv_2012_00283.isUnit_evalTrunc_of_finrank_makeSolutionSubmodule_eq_one`: When the
  solution space has dimension $1$, every nonzero solution yields an invertible $g(H)$.

## Source correspondence

* Section 3, Lemma 1 (lines 73–93): `lemma_RS`, `lemma_RS_with_keys`, `lemma_RS_matrix`.
* Section 3, Equation (1) (lines 95–104): `IsMAKEPolySolution`,
  `lemma_RS_of_isMAKEPolySolution`, `lemma_RS_of_isMAKEPolySolution_matrix`,
  `isMAKEPolySolution_monomial_of_le`, `isUnit_aeval_monomial_sub_of_pow_eq_one`,
  `isMAKEPolySolution_monomial_mod`, `isUnit_aeval_monomial_mod_of_pow_eq_one`,
  `exists_pow_eq_one_of_isUnit`, `orderOf_pos_of_isUnit`,
  `isMAKEPolySolution_monomial_orderOf_of_le`, `isMAKEPolySolution_monomial_orderOf_mod`,
  `exists_isMAKEPolySolution_of_isUnit`.
* Section 3, Cayley–Hamilton reduction and Equation (2) (lines 105–117):
  `makeZ`, `evalTrunc`, `exists_evalTrunc_eq_aeval`, `IsMAKELinearSolution`,
  `makeLinearSystemMap`, `makeSolutionSubmodule`, `exists_mem_makeSolutionSubmodule_isUnit`.
* Section 3, 1-dimensional solution space property (lines 122–124):
  `isUnit_evalTrunc_of_finrank_makeSolutionSubmodule_eq_one`.
-/

public section

namespace Papers.arxiv_2012_00283

section LemmaRS

variable {α : Type*} [Ring α]

/-- The public target difference matrix $Z = H A H + M - A$ computed from Alice's public matrix
$A = \mathrm{makeSum}(M, H, m)$ and the public parameters $M, H$. -/
def makeZ (M H : α) (m : ℕ) : α :=
  H * makeSum M H m * H + M - makeSum M H m

/-- Unfolding lemma for `makeZ`. -/
@[grind =]
theorem makeZ_def (M H : α) (m : ℕ) :
    makeZ M H m = H * makeSum M H m * H + M - makeSum M H m := by
  rfl

@[simp, grind =]
theorem makeZ_zero (M H : α) : makeZ M H 0 = M := by
  simp [makeZ]

/-- Telescoping identity $H A H + M - A = H^m M H^m$ for the target matrix `makeZ M H m`. -/
theorem makeZ_eq_pow_mul_pow (M H : α) (m : ℕ) :
    makeZ M H m = H ^ m * M * H ^ m := by
  rw [makeZ_def, ← makeSum_succ', makeSum_succ, add_sub_cancel_left]

/-- **Lemma 1** of Monico–Mahalanobis (`arXiv:2012.00283v1`): if $R$ and $S$ commute with $H$ and
satisfy $R M S = H A H + M - A$ where $A = \mathrm{makeSum}(M, H, m)$, then for
$B = \mathrm{makeSum}(M, H, n)$ the quantity $R B S + A$ equals the shared secret key
$K = \mathrm{makeSharedKey}(M, H, m, n)$. -/
theorem lemma_RS (M H R S : α) (m n : ℕ)
    (hRH : Commute R H) (hSH : Commute S H)
    (hRMS : R * M * S = H * makeSum M H m * H + M - makeSum M H m) :
    R * makeSum M H n * S + makeSum M H m = makeSharedKey M H m n := by
  have hRMS' : R * M * S = H ^ m * M * H ^ m := by
    rw [hRMS, ← makeZ_def, makeZ_eq_pow_mul_pow]
  have hB : R * makeSum M H n * S = H ^ m * makeSum M H n * H ^ m := by
    rw [makeSum_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      R * (H ^ i * M * H ^ i) * S
        = (R * H ^ i) * M * (H ^ i * S) := by simp only [mul_assoc]
      _ = (H ^ i * R) * M * (S * H ^ i) := by
        rw [(hRH.pow_right i).eq, (hSH.pow_right i).eq]
      _ = H ^ i * (R * M * S) * H ^ i := by simp only [mul_assoc]
      _ = (H ^ i * H ^ m) * M * (H ^ m * H ^ i) := by
        rw [hRMS']
        simp only [mul_assoc]
      _ = (H ^ m * H ^ i) * M * (H ^ i * H ^ m) := by
        rw [← pow_add, ← pow_add, add_comm]
      _ = H ^ m * (H ^ i * M * H ^ i) * H ^ m := by simp only [mul_assoc]
  rw [hB, ← makeAliceKey_def, makeAliceKey_eq_makeSharedKey]

/-- **Lemma 1** stated with explicit binders $A, B, K$ for Alice's public matrix, Bob's public
matrix, and the shared secret key. -/
theorem lemma_RS_with_keys (M H A B K R S : α) (m n : ℕ)
    (hA : A = makeSum M H m) (hB : B = makeSum M H n) (hK : K = makeSharedKey M H m n)
    (hRH : Commute R H) (hSH : Commute S H)
    (hRMS : R * M * S = H * A * H + M - A) :
    R * B * S + A = K := by
  subst hA hB hK
  exact lemma_RS M H R S m n hRH hSH hRMS

/-- **Lemma 1** specialized to $k \times k$ matrices over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem lemma_RS_matrix {k p : ℕ} (M H R S : Matrix (Fin k) (Fin k) (ZMod p)) (m n : ℕ)
    (hRH : Commute R H) (hSH : Commute S H)
    (hRMS : R * M * S = H * makeSum M H m * H + M - makeSum M H m) :
    R * makeSum M H n * S + makeSum M H m = makeSharedKey M H m n :=
  lemma_RS M H R S m n hRH hSH hRMS

end LemmaRS

section PolyAttack

variable {R : Type*} [CommRing R] {α : Type*} [Ring α] [Algebra R α]

/-- Every polynomial in $H$ commutes with $H$. -/
theorem commute_aeval_self (H : α) (P : Polynomial R) :
    Commute (Polynomial.aeval H P) H := by
  change Polynomial.aeval H P * H = H * Polynomial.aeval H P
  calc
    Polynomial.aeval H P * H
      = Polynomial.aeval H P * Polynomial.aeval (R := R) H Polynomial.X := by
        rw [Polynomial.aeval_X]
    _ = Polynomial.aeval H (P * Polynomial.X) := (map_mul _ _ _).symm
    _ = Polynomial.aeval H (Polynomial.X * P) := by rw [mul_comm]
    _ = Polynomial.aeval (R := R) H Polynomial.X * Polynomial.aeval H P := map_mul _ _ _
    _ = H * Polynomial.aeval H P := by rw [Polynomial.aeval_X]

/-- A pair of polynomials $(f, g) \in R[t] \times R[t]$ satisfies Equation (1) of
Monico–Mahalanobis (`make_paper.tex` lines 97–99) if $f(H) M = (H A H + M - A) g(H)$, where
$A = \mathrm{makeSum}(M, H, m)$. -/
def IsMAKEPolySolution (M H : α) (m : ℕ) (f g : Polynomial R) : Prop :=
  Polynomial.aeval H f * M = makeZ M H m * Polynomial.aeval H g

@[simp, grind =]
theorem isMAKEPolySolution_iff (M H : α) (m : ℕ) (f g : Polynomial R) :
    IsMAKEPolySolution M H m f g ↔
      Polynomial.aeval H f * M =
        (H * makeSum M H m * H + M - makeSum M H m) * Polynomial.aeval H g := by
  rfl

/-- If $(f, g)$ is a polynomial solution to Equation (1) and $S$ is a two-sided inverse to $g(H)$,
then $R = f(H)$ and $S = g(H)^{-1}$ satisfy the hypotheses of Lemma 1 and recover the shared key
$K = f(H) B S + A$. -/
theorem lemma_RS_of_isMAKEPolySolution (M H S : α) (m n : ℕ) (f g : Polynomial R)
    (hfg : IsMAKEPolySolution M H m f g)
    (hS_right : Polynomial.aeval H g * S = 1)
    (hS_left : S * Polynomial.aeval H g = 1) :
    Polynomial.aeval H f * makeSum M H n * S + makeSum M H m = makeSharedKey M H m n := by
  have hRH : Commute (Polynomial.aeval H f) H := commute_aeval_self H f
  have hGH : Commute (Polynomial.aeval H g) H := commute_aeval_self H g
  have hSH : Commute S H := by
    change S * H = H * S
    calc
      S * H = S * H * (Polynomial.aeval H g * S) := by rw [hS_right, mul_one]
      _ = S * (H * Polynomial.aeval H g) * S := by simp only [mul_assoc]
      _ = S * (Polynomial.aeval H g * H) * S := by rw [hGH.eq]
      _ = (S * Polynomial.aeval H g) * H * S := by simp only [mul_assoc]
      _ = H * S := by rw [hS_left, one_mul]
  have hRMS : Polynomial.aeval H f * M * S = H * makeSum M H m * H + M - makeSum M H m := by
    rw [isMAKEPolySolution_iff] at hfg
    calc
      Polynomial.aeval H f * M * S
        = (H * makeSum M H m * H + M - makeSum M H m) * (Polynomial.aeval H g * S) := by
          rw [hfg, mul_assoc]
      _ = H * makeSum M H m * H + M - makeSum M H m := by rw [hS_right, mul_one]
  exact lemma_RS M H (Polynomial.aeval H f) S m n hRH hSH hRMS

/-- Matrix specialization of `lemma_RS_of_isMAKEPolySolution` (`make_paper.tex` lines 102–103):
if $(f, g)$ satisfies Equation (1) and $g(H)$ is invertible, then $R = f(H)$ and $S = g(H)^{-1}$
satisfy the hypotheses of Lemma 1 and recover the shared secret key $K = f(H) B g(H)^{-1} + A$. -/
theorem lemma_RS_of_isMAKEPolySolution_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M H : Matrix ι ι R) (m n : ℕ) (f g : Polynomial R)
    (hfg : IsMAKEPolySolution M H m f g) (hg : IsUnit (Polynomial.aeval H g)) :
    Polynomial.aeval H f * makeSum M H n * (Polynomial.aeval H g)⁻¹ + makeSum M H m =
      makeSharedKey M H m n := by
  have hdet : IsUnit (Polynomial.aeval H g).det := (Matrix.isUnit_iff_isUnit_det _).mp hg
  exact lemma_RS_of_isMAKEPolySolution M H (Polynomial.aeval H g)⁻¹ m n f g hfg
    (Matrix.mul_nonsing_inv _ hdet) (Matrix.nonsing_inv_mul _ hdet)

/-- If $H^\nu = 1$ and $m \le \nu$, the monomials $f(t) = t^m$ and $g(t) = t^{\nu - m}$ satisfy
Equation (1) (`make_paper.tex` lines 100–102). -/
theorem isMAKEPolySolution_monomial_of_le (M H : α) (m ν : ℕ)
    (hH : H ^ ν = 1) (hm : m ≤ ν) :
    IsMAKEPolySolution M H m (Polynomial.X ^ m : Polynomial R)
      (Polynomial.X ^ (ν - m) : Polynomial R) := by
  rw [IsMAKEPolySolution, makeZ_eq_pow_mul_pow, map_pow, map_pow, Polynomial.aeval_X,
    mul_assoc, ← pow_add, Nat.add_sub_of_le hm, hH, mul_one]

/-- If $H^\nu = 1$ and $m \le \nu$, evaluating $g(t) = t^{\nu - m}$ at $H$ produces an invertible
element with inverse $H^m$. -/
theorem isUnit_aeval_monomial_sub_of_pow_eq_one (H : α) (m ν : ℕ)
    (hH : H ^ ν = 1) (hm : m ≤ ν) :
    IsUnit (Polynomial.aeval H (Polynomial.X ^ (ν - m) : Polynomial R)) := by
  rw [map_pow, Polynomial.aeval_X]
  refine isUnit_iff_exists.mpr ⟨H ^ m, ?_, ?_⟩
  · rw [← pow_add, Nat.sub_add_cancel hm, hH]
  · rw [← pow_add, Nat.add_sub_of_le hm, hH]

/-- For arbitrary $m \in \mathbb{N}$ and $H^\nu = 1$ with $\nu > 0$, the monomials $f(t) = t^m$ and
$g(t) = t^{\nu - (m \bmod \nu)}$ satisfy Equation (1). -/
theorem isMAKEPolySolution_monomial_mod (M H : α) (m ν : ℕ)
    (hH : H ^ ν = 1) (hν : 0 < ν) :
    IsMAKEPolySolution M H m (Polynomial.X ^ m : Polynomial R)
      (Polynomial.X ^ (ν - m % ν) : Polynomial R) := by
  have hmod : H ^ m = H ^ (m % ν) := by
    conv_lhs => rw [← Nat.mod_add_div m ν]
    rw [pow_add, pow_mul, hH, one_pow, mul_one]
  rw [IsMAKEPolySolution, makeZ_eq_pow_mul_pow, map_pow, map_pow, Polynomial.aeval_X]
  calc
    H ^ m * M = H ^ m * M * 1 := (mul_one _).symm
    _ = H ^ m * M * H ^ ν := by rw [hH]
    _ = H ^ m * M * (H ^ (m % ν) * H ^ (ν - m % ν)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt m hν))]
    _ = H ^ m * M * H ^ m * H ^ (ν - m % ν) := by
      rw [← hmod]
      simp only [mul_assoc]

/-- For arbitrary $m \in \mathbb{N}$ and $H^\nu = 1$ with $\nu > 0$, evaluating
$g(t) = t^{\nu - (m \bmod \nu)}$ at $H$ produces an invertible element. -/
theorem isUnit_aeval_monomial_mod_of_pow_eq_one (H : α) (m ν : ℕ)
    (hH : H ^ ν = 1) (hν : 0 < ν) :
    IsUnit (Polynomial.aeval H (Polynomial.X ^ (ν - m % ν) : Polynomial R)) :=
  isUnit_aeval_monomial_sub_of_pow_eq_one H (m % ν) ν hH (Nat.le_of_lt (Nat.mod_lt m hν))

/-- Every invertible matrix over a finite commutative ring has a positive multiplicative exponent
$\nu > 0$ such that $H^\nu = 1$. -/
theorem exists_pow_eq_one_of_isUnit [Finite R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n R) (hH : IsUnit H) :
    ∃ ν > 0, H ^ ν = 1 := by
  let u : (Matrix n n R)ˣ := hH.unit
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ u ^ k)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have hu : u ^ (j - i) = 1 := by
      apply mul_right_cancel (b := u ^ i)
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), ← heq, one_mul]
    simpa [u] using congrArg Units.val hu
  · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
    have hu : u ^ (i - j) = 1 := by
      apply mul_right_cancel (b := u ^ j)
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hgt), heq, one_mul]
    simpa [u] using congrArg Units.val hu

/-- Every invertible matrix $H$ over a finite commutative ring has positive finite multiplicative
order $\nu = \mathrm{orderOf}(H) > 0$. -/
theorem orderOf_pos_of_isUnit [Finite R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n R) (hH : IsUnit H) :
    0 < orderOf H := by
  have hfin : IsOfFinOrder H :=
    isOfFinOrder_iff_pow_eq_one.mpr (exists_pow_eq_one_of_isUnit H hH)
  exact hfin.orderOf_pos

/-- Direct monomial solution with $\nu = \mathrm{orderOf}(H)$ (`make_paper.tex` lines 100–102):
for $m \le \mathrm{orderOf}(H)$, the polynomials $f(t) = t^m$ and
$g(t) = t^{\mathrm{orderOf}(H) - m}$ satisfy Equation (1) with $g(H)$ invertible. -/
theorem isMAKEPolySolution_monomial_orderOf_of_le
    (M H : α) (m : ℕ) (hm : m ≤ orderOf H) :
    IsMAKEPolySolution M H m (Polynomial.X ^ m : Polynomial R)
      (Polynomial.X ^ (orderOf H - m) : Polynomial R) ∧
      IsUnit (Polynomial.aeval H (Polynomial.X ^ (orderOf H - m) : Polynomial R)) :=
  ⟨isMAKEPolySolution_monomial_of_le M H m (orderOf H) (pow_orderOf_eq_one H) hm,
    isUnit_aeval_monomial_sub_of_pow_eq_one H m (orderOf H) (pow_orderOf_eq_one H) hm⟩

/-- Modular monomial solution with $\nu = \mathrm{orderOf}(H)$ for arbitrary $m \in \mathbb{N}$:
$f(t) = t^m$ and $g(t) = t^{\mathrm{orderOf}(H) - (m \bmod \mathrm{orderOf}(H))}$ satisfy
Equation (1) with $g(H)$ invertible. -/
theorem isMAKEPolySolution_monomial_orderOf_mod [Finite R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M H : Matrix n n R) (m : ℕ) (hH : IsUnit H) :
    IsMAKEPolySolution M H m (Polynomial.X ^ m : Polynomial R)
      (Polynomial.X ^ (orderOf H - m % orderOf H) : Polynomial R) ∧
      IsUnit (Polynomial.aeval H (Polynomial.X ^ (orderOf H - m % orderOf H) : Polynomial R)) :=
  ⟨isMAKEPolySolution_monomial_mod M H m (orderOf H) (pow_orderOf_eq_one H)
      (orderOf_pos_of_isUnit H hH),
    isUnit_aeval_monomial_mod_of_pow_eq_one H m (orderOf H) (pow_orderOf_eq_one H)
      (orderOf_pos_of_isUnit H hH)⟩

/-- For any invertible matrix $H$ over a finite commutative ring, there always exist polynomials
$f, g \in R[t]$ satisfying Equation (1) such that $g(H)$ is invertible (`make_paper.tex` lines
100–103). -/
theorem exists_isMAKEPolySolution_of_isUnit [Finite R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M H : Matrix n n R) (m : ℕ) (hH : IsUnit H) :
    ∃ f g : Polynomial R, IsMAKEPolySolution M H m f g ∧ IsUnit (Polynomial.aeval H g) :=
  ⟨Polynomial.X ^ m, Polynomial.X ^ (orderOf H - m % orderOf H),
    isMAKEPolySolution_monomial_orderOf_mod M H m hH⟩

end PolyAttack

section LinearSystem

variable {k : ℕ} {R : Type*} [CommRing R]

/-- Truncated degree-$\le k-1$ polynomial evaluation
$\mathrm{evalTrunc}(H, c) = \sum_{i=0}^{k-1} c_i H^i$ on a $k \times k$ matrix $H$. -/
def evalTrunc (H : Matrix (Fin k) (Fin k) R) (c : Fin k → R) : Matrix (Fin k) (Fin k) R :=
  ∑ i : Fin k, c i • H ^ (i : ℕ)

/-- Unfolding lemma for `evalTrunc`. -/
@[grind =]
theorem evalTrunc_def (H : Matrix (Fin k) (Fin k) R) (c : Fin k → R) :
    evalTrunc H c = ∑ i : Fin k, c i • H ^ (i : ℕ) := by
  rfl

@[simp, grind =]
theorem evalTrunc_zero (H : Matrix (Fin k) (Fin k) R) :
    evalTrunc H (0 : Fin k → R) = 0 := by
  simp [evalTrunc]

@[simp, grind =]
theorem evalTrunc_add (H : Matrix (Fin k) (Fin k) R) (c₁ c₂ : Fin k → R) :
    evalTrunc H (c₁ + c₂) = evalTrunc H c₁ + evalTrunc H c₂ := by
  simp only [evalTrunc, Pi.add_apply, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
theorem evalTrunc_smul (H : Matrix (Fin k) (Fin k) R) (a : R) (c : Fin k → R) :
    evalTrunc H (a • c) = a • evalTrunc H c := by
  simp only [evalTrunc, Pi.smul_apply, smul_assoc, ← Finset.smul_sum]

/-- Every truncated polynomial evaluation $\sum_{i=0}^{k-1} c_i H^i$ commutes with $H$. -/
theorem commute_evalTrunc (H : Matrix (Fin k) (Fin k) R) (c : Fin k → R) :
    Commute (evalTrunc H c) H := by
  rw [evalTrunc_def]
  refine Commute.sum_left Finset.univ _ _ fun i _ ↦ ?_
  exact (Commute.self_pow H (i : ℕ)).symm.smul_left (c i)

/-- By the Cayley–Hamilton theorem, every polynomial evaluation $P(H)$ on a $k \times k$ matrix $H$
($k \ge 1$) equals a truncated degree-$\le k-1$ evaluation $\sum_{i=0}^{k-1} c_i H^i$
(`make_paper.tex` lines 105–107). -/
theorem exists_evalTrunc_eq_aeval [NeZero k]
    (H : Matrix (Fin k) (Fin k) R) (P : Polynomial R) :
    ∃ c : Fin k → R, evalTrunc H c = Polynomial.aeval H P := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let q : Polynomial R := P %ₘ H.charpoly
    have hmonic : H.charpoly.Monic := Matrix.charpoly_monic H
    have hP : Polynomial.aeval H P = Polynomial.aeval H q := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div P H.charpoly]
      simp [q, Matrix.aeval_self_charpoly]
    have hchar_deg : H.charpoly.natDegree = k := by
      simp
    have hq_deg : q.natDegree < k := by
      by_cases hq0 : q = 0
      · rw [hq0, Polynomial.natDegree_zero]
        exact NeZero.pos k
      · rw [← hchar_deg]
        exact Polynomial.natDegree_lt_natDegree hq0 (Polynomial.degree_modByMonic_lt P hmonic)
    refine ⟨fun i : Fin k ↦ q.coeff (i : ℕ), ?_⟩
    rw [hP, evalTrunc_def, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ q.coeff i • H ^ i) k]
    conv_rhs => rw [Polynomial.as_sum_range' q k hq_deg]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, ← Algebra.smul_def]

/-- The homogeneous linear system Equation (2) (`make_paper.tex` lines 108–110):
$$f_0 M + f_1 H M + \cdots + f_{k-1} H^{k-1} M = g_0 Z + g_1 Z H + \cdots + g_{k-1} Z H^{k-1},$$
where $Z = H A H + M - A = \mathrm{makeZ}(M, H, m)$. -/
def IsMAKELinearSolution (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) (f g : Fin k → R) : Prop :=
  ∑ i : Fin k, f i • (H ^ (i : ℕ) * M) = ∑ i : Fin k, g i • (makeZ M H m * H ^ (i : ℕ))

/-- Unfolding lemma for `IsMAKELinearSolution`. -/
@[grind =]
theorem isMAKELinearSolution_def (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) (f g : Fin k → R) :
    IsMAKELinearSolution M H m f g ↔
      ∑ i : Fin k, f i • (H ^ (i : ℕ) * M) = ∑ i : Fin k, g i • (makeZ M H m * H ^ (i : ℕ)) := by
  rfl

/-- Equation (2) (`IsMAKELinearSolution`) is equivalent to the matrix equation
$\mathrm{evalTrunc}(H, f) \cdot M = \mathrm{makeZ}(M, H, m) \cdot \mathrm{evalTrunc}(H, g)$. -/
@[simp, grind =]
theorem isMAKELinearSolution_iff_evalTrunc (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (f g : Fin k → R) :
    IsMAKELinearSolution M H m f g ↔ evalTrunc H f * M = makeZ M H m * evalTrunc H g := by
  rw [isMAKELinearSolution_def, evalTrunc_def, evalTrunc_def, Finset.sum_mul, Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm]

/-- The $R$-linear map $((f_0, \ldots, f_{k-1}), (g_0, \ldots, g_{k-1})) \mapsto f(H) M - Z g(H)$
whose kernel is the space of solutions to the homogeneous linear system Equation (2). -/
def makeLinearSystemMap (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) :
    ((Fin k → R) × (Fin k → R)) →ₗ[R] Matrix (Fin k) (Fin k) R where
  toFun v := evalTrunc H v.1 * M - makeZ M H m * evalTrunc H v.2
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, evalTrunc_add, add_mul, mul_add]
    abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, evalTrunc_smul, smul_mul_assoc, mul_smul_comm,
      RingHom.id_apply, smul_sub]

@[simp, grind =]
theorem makeLinearSystemMap_apply (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (v : (Fin k → R) × (Fin k → R)) :
    makeLinearSystemMap M H m v = evalTrunc H v.1 * M - makeZ M H m * evalTrunc H v.2 := by
  rfl

/-- The submodule of solutions $(f, g) \in R^k \times R^k \cong R^{2k}$ to the homogeneous linear
system Equation (2) (`make_paper.tex` lines 111–115). -/
def makeSolutionSubmodule (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) :
    Submodule R ((Fin k → R) × (Fin k → R)) :=
  LinearMap.ker (makeLinearSystemMap M H m)

@[simp, grind =]
theorem mem_makeSolutionSubmodule_iff (M H : Matrix (Fin k) (Fin k) R) (m : ℕ)
    (v : (Fin k → R) × (Fin k → R)) :
    v ∈ makeSolutionSubmodule M H m ↔ IsMAKELinearSolution M H m v.1 v.2 := by
  rw [makeSolutionSubmodule, LinearMap.mem_ker, makeLinearSystemMap_apply, sub_eq_zero,
    isMAKELinearSolution_iff_evalTrunc]

/-- Combining finite multiplicative order and Cayley–Hamilton degree reduction, for any invertible
$k \times k$ matrix $H$ ($k \ge 1$) over a finite commutative ring, the homogeneous linear system
Equation (2) always admits a solution $(f, g) \in \mathrm{makeSolutionSubmodule}(M, H, m)$ for
which $g(H) = \mathrm{evalTrunc}(H, g)$ is invertible (`make_paper.tex` lines 100–117). -/
theorem exists_mem_makeSolutionSubmodule_isUnit [NeZero k] [Finite R]
    (M H : Matrix (Fin k) (Fin k) R) (m : ℕ) (hH : IsUnit H) :
    ∃ v ∈ makeSolutionSubmodule M H m, IsUnit (evalTrunc H v.2) := by
  obtain ⟨F, G, hFG, hG⟩ := exists_isMAKEPolySolution_of_isUnit M H m hH
  obtain ⟨f, hf⟩ := exists_evalTrunc_eq_aeval H F
  obtain ⟨g, hg⟩ := exists_evalTrunc_eq_aeval H G
  refine ⟨(f, g), ?_, ?_⟩
  · rw [mem_makeSolutionSubmodule_iff, isMAKELinearSolution_iff_evalTrunc, hf, hg]
    exact hFG
  · rw [hg]
    exact hG

end LinearSystem

section DimensionOne

variable {k : ℕ} [NeZero k] {F : Type*} [Field F]

/-- If the solution space `makeSolutionSubmodule M H m` has dimension $1$ over a finite field $F$,
then every nonzero solution $v = (f, g)$ yields an invertible matrix
$g(H) = \mathrm{evalTrunc}(H, g)$ (`make_paper.tex` lines 122–124). -/
theorem isUnit_evalTrunc_of_finrank_makeSolutionSubmodule_eq_one [Finite F]
    (M H : Matrix (Fin k) (Fin k) F) (m : ℕ) (hH : IsUnit H)
    (hdim : Module.finrank F (makeSolutionSubmodule M H m) = 1)
    {v : (Fin k → F) × (Fin k → F)} (hv : v ∈ makeSolutionSubmodule M H m) (hne : v ≠ 0) :
    IsUnit (evalTrunc H v.2) := by
  obtain ⟨w, hw, hunit⟩ := exists_mem_makeSolutionSubmodule_isUnit M H m hH
  have hv_ne : (⟨v, hv⟩ : makeSolutionSubmodule M H m) ≠ 0 := by
    intro h
    exact hne (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (⟨v, hv⟩ : makeSolutionSubmodule M H m) hv_ne).mp hdim ⟨w, hw⟩
  have hcw : c • v.2 = w.2 := congrArg (fun x : makeSolutionSubmodule M H m ↦ x.1.2) hc
  have hceval : c • evalTrunc H v.2 = evalTrunc H w.2 := by
    rw [← evalTrunc_smul, hcw]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hceval
    rw [← hceval] at hunit
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
    exact not_isUnit_zero hunit
  have hveq : evalTrunc H v.2 =
      algebraMap F (Matrix (Fin k) (Fin k) F) c⁻¹ * evalTrunc H w.2 := by
    rw [← Algebra.smul_def, ← hceval, inv_smul_smul₀ hc0]
  rw [hveq]
  exact ((Units.mk0 c⁻¹ (inv_ne_zero hc0)).isUnit.map _).mul hunit

end DimensionOne

end Papers.arxiv_2012_00283
