module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11493.CapGeometry
public import Papers.arxiv_2012_11493.CapIndexing
public import Papers.arxiv_2012_11493.CircularHarmonics

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Orthogonal Polynomials on Spherical Caps

This module formalizes Proposition 1 (`\label{prop:construction}`), Definition 3
(`\label{def:constuction}`), the squared-norm formula (`\label{eqn:normscop}`), and the
exact orthogonal basis expansion theorem for trivariate polynomials on the spherical cap
$\Omega \subset \mathbb{S}^2$ from Section 2.1 of Snowball & Olver (`arXiv:2012.11493`).

## Main declarations

* `Papers.«arxiv-2012.11493».capPolyOfR` and `Papers.«arxiv-2012.11493».prop_construction`:
  general orthogonal polynomial construction on $\Omega$ (`\label{prop:construction}`).
* `Papers.«arxiv-2012.11493».capPolyQ`, `Papers.«arxiv-2012.11493».capFunQ`,
  `Papers.«arxiv-2012.11493».capInner`, and `Papers.«arxiv-2012.11493».capInner_capFunQ`:
  one-parameter spherical-cap OPs $Q_{n, k, i}^{(a)}$ and their orthogonality and norm identity
  $\|Q_{n, k, i}^{(a)}\|_{Q^{(a)}}^2 = \pi \omega_R^{(a, 2k)}$ (`\label{eqn:normscop}`).
* `Papers.«arxiv-2012.11493».capPolyQ_basis_expansion`: exact orthogonal basis expansion of every
  trivariate polynomial of total degree $\le N$ on $\mathbb{S}^2$.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Proposition `\label{prop:construction}` (lines 114–127): `capPolyOfR`, `prop_construction`.
* Definition `\label{def:constuction}` & `\label{eqn:normscop}` (lines 148–163): `capPolyQ`,
  `capFunQ`, `capInner`, `capInner_capFunQ`, `capPolyQ_basis_expansion`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory MvPolynomial Polynomial Set
open scoped Polynomial Real

namespace Papers.arxiv_2012_11493

/-- Continuity of evaluation of a trivariate polynomial on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_mvPoly_eval (P : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ ↦ c)
  | add p q hp hq =>
    have h : (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x (p + q)) =
        fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x p + MvPolynomial.eval x q := by
      ext x; simp
    rw [h]
    exact Continuous.add hp hq
  | mul_X p j hp =>
    have hX : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) :=
      (EuclideanSpace.proj j).continuous
    have h : (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x (p * MvPolynomial.X j)) =
        fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x p * x j := by ext x; simp
    rw [h]
    exact Continuous.mul hp hX

/-- General 3D polynomial construction on $\Omega$ (`\label{prop:construction}`):
$Q_{n, k, i}(x, y, z) = r_{n - k, k}(z)\, H_{k, i}(x, y)$, agreeing with
$r_{n - k, k}(z)\, \rho(z)^k Y_{k, i}(x / \rho(z), y / \rho(z))$ everywhere on $\Omega$. -/
noncomputable def capPolyOfR (r : ℕ → ℕ → ℝ[X]) (n k : ℕ) (i : Fin 2) :
    MvPolynomial (Fin 3) ℝ :=
  Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) (r (n - k) k) *
    MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) (circHarmHomog k i)

theorem eval_capPolyOfR (r : ℕ → ℕ → ℝ[X]) (n k : ℕ) (i : Fin 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval v (capPolyOfR r n k i) =
      (r (n - k) k).eval (v 2) * MvPolynomial.eval ![v 0, v 1] (circHarmHomog k i) := by
  rw [capPolyOfR, map_mul, eval_poly_aeval, MvPolynomial.eval_X, MvPolynomial.eval_rename]
  congr 1
  have hfn : ((v : Fin 3 → ℝ) ∘ Fin.castLE (by decide : 2 ≤ 3)) = ![v 0, v 1] := by
    ext j; fin_cases j <;> rfl
  rw [hfn]

theorem eval_capPolyOfR_capParamZ (r : ℕ → ℕ → ℝ[X]) (n k : ℕ) (i : Fin 2) (z θ : ℝ) :
    MvPolynomial.eval (capParamZ z θ) (capPolyOfR r n k i) =
      (r (n - k) k).eval z * rho z ^ k * circHarmAngle k i θ := by
  rw [eval_capPolyOfR, capParamZ_zero, capParamZ_one, capParamZ_two,
    eval_circHarmHomog_polar, mul_assoc]

theorem eval_capPolyOfR_on_cap (r : ℕ → ℕ → ℝ[X]) (n k : ℕ) (i : Fin 2)
    {α : ℝ} (hα0 : -1 ≤ α) {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : u ∈ sphericalCap α) :
    MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) (capPolyOfR r n k i) =
      (r (n - k) k).eval ((u : EuclideanSpace ℝ (Fin 3)) 2) *
        rho ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ k *
        MvPolynomial.eval
          ![(u : EuclideanSpace ℝ (Fin 3)) 0 / rho ((u : EuclideanSpace ℝ (Fin 3)) 2),
            (u : EuclideanSpace ℝ (Fin 3)) 1 / rho ((u : EuclideanSpace ℝ (Fin 3)) 2)]
          (circHarmPoly k i) := by
  rw [eval_capPolyOfR]
  have hz1 : -1 < (u : EuclideanSpace ℝ (Fin 3)) 2 := lt_of_le_of_lt hα0 hu.1
  have hz2 : (u : EuclideanSpace ℝ (Fin 3)) 2 < 1 := hu.2
  have hnorm : (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) (show ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 by simp)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
  have hxy : (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      rho ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
    rw [rho_sq hz1.le hz2.le]; linarith
  rw [eval_circHarmHomog_eq_pow_mul_circHarmPoly k i (rho_pos hz1 hz2) hxy, mul_assoc]

/-- **Proposition 1 (`\label{prop:construction}`)**: if for every $k$ the univariate polynomials
$\{r_{m, k}\}_{m \ge 0}$ are orthogonal on $(\alpha, 1)$ with respect to $\rho(z)^{2k} w(z)$, then
the 3D polynomials `capPolyOfR r n k i` are orthogonal on $\Omega$ with respect to
$w(z)\,\mathrm{d}A$. -/
theorem prop_construction {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc α 1))
    {r : ℕ → ℕ → ℝ[X]}
    (hr : ∀ k m₁ m₂ : ℕ, m₁ ≠ m₂ →
      ∫ z in α..1, (r m₁ k).eval z * (r m₂ k).eval z * (rho z ^ (2 * k) * w z) = 0)
    {n m k j : ℕ} {i h : Fin 2} (hk : k ≤ n) (hj : j ≤ m)
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0)
    (hne : (n, k, i) ≠ (m, j, h)) :
    ∫ u in sphericalCap α,
        MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) (capPolyOfR r n k i) *
        MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) (capPolyOfR r m j h) *
        w ((u : EuclideanSpace ℝ (Fin 3)) 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 0 := by
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval x (capPolyOfR r n k i) * MvPolynomial.eval x (capPolyOfR r m j h)) :=
    (continuous_mvPoly_eval (capPolyOfR r n k i)).mul
      (continuous_mvPoly_eval (capPolyOfR r m j h))
  rw [integral_sphericalCap_mul_weight_eq hα0 hα1 hf hw]
  have hstep : ∀ z : ℝ,
      (∫ θ in (0 : ℝ)..(2 * π),
        MvPolynomial.eval (capParamZ z θ) (capPolyOfR r n k i) *
        MvPolynomial.eval (capParamZ z θ) (capPolyOfR r m j h)) * w z =
      ((r (n - k) k).eval z * (r (m - j) j).eval z * (rho z ^ (k + j) * w z)) *
        (∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ) := fun z ↦ by
    have hfun : (fun θ : ℝ ↦
        MvPolynomial.eval (capParamZ z θ) (capPolyOfR r n k i) *
        MvPolynomial.eval (capParamZ z θ) (capPolyOfR r m j h)) =
        fun θ : ℝ ↦ ((r (n - k) k).eval z * (r (m - j) j).eval z * rho z ^ (k + j)) *
          (circHarmAngle k i θ * circHarmAngle j h θ) := by
      ext θ
      rw [eval_capPolyOfR_capParamZ, eval_capPolyOfR_capParamZ, pow_add]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hstep, intervalIntegral.integral_mul_const, integral_circHarmAngle_mul hi hh]
  by_cases hkj : k = j ∧ i = h
  · rcases hkj with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hnm : n ≠ m := fun heq ↦ hne (by simp [heq])
    have hsub : n - k ≠ m - k := by omega
    rw [show k + k = 2 * k by omega, hr k (n - k) (m - k) hsub, zero_mul]
  · simp [hkj]

/-- One-parameter spherical-cap orthogonal polynomial $Q_{n, k, i}^{(a)} \in \mathbb{R}[x, y, z]$
(Definition `\label{def:constuction}`). -/
noncomputable def capPolyQ (α a : ℝ) (n k : ℕ) (i : Fin 2) : MvPolynomial (Fin 3) ℝ :=
  capPolyOfR (fun m j ↦ polyR α a ((2 * j : ℕ) : ℝ) m) n k i

/-- Evaluation function of $Q_{n, k, i}^{(a)}$ on $\mathbb{R}^3$. -/
noncomputable def capFunQ (α a : ℝ) (n k : ℕ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  MvPolynomial.eval x (capPolyQ α a n k i)

theorem capPolyQ_def (α a : ℝ) (n k : ℕ) (i : Fin 2) :
    capPolyQ α a n k i = capPolyOfR (fun m j ↦ polyR α a ((2 * j : ℕ) : ℝ) m) n k i := rfl

theorem capFunQ_def (α a : ℝ) (n k : ℕ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    capFunQ α a n k i x = MvPolynomial.eval x (capPolyQ α a n k i) := rfl

theorem continuous_capFunQ (α a : ℝ) (n k : ℕ) (i : Fin 2) :
    Continuous (capFunQ α a n k i) :=
  continuous_mvPoly_eval (capPolyQ α a n k i)

theorem capFunQ_capParamZ (α a : ℝ) (n k : ℕ) (i : Fin 2) (z θ : ℝ) :
    capFunQ α a n k i (capParamZ z θ) =
      (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z * rho z ^ k * circHarmAngle k i θ :=
  eval_capPolyOfR_capParamZ _ n k i z θ

theorem capFunQ_on_cap {α a : ℝ} (hα0 : -1 ≤ α) (n k : ℕ) (i : Fin 2)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hu : u ∈ sphericalCap α) :
    capFunQ α a n k i (u : EuclideanSpace ℝ (Fin 3)) =
      (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval ((u : EuclideanSpace ℝ (Fin 3)) 2) *
        rho ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ k *
        MvPolynomial.eval
          ![(u : EuclideanSpace ℝ (Fin 3)) 0 / rho ((u : EuclideanSpace ℝ (Fin 3)) 2),
            (u : EuclideanSpace ℝ (Fin 3)) 1 / rho ((u : EuclideanSpace ℝ (Fin 3)) 2)]
          (circHarmPoly k i) :=
  eval_capPolyOfR_on_cap _ n k i hα0 hu

theorem totalDegree_capPolyQ_le {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n k : ℕ} (hk : k ≤ n) (i : Fin 2) :
    (capPolyQ α a n k i).totalDegree ≤ n := by
  rw [capPolyQ_def, capPolyOfR]
  set p : ℝ[X] := polyR α a ((2 * k : ℕ) : ℝ) (n - k)
  have h1 : (Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) p).totalDegree
      ≤ n - k := by
    have hdeg : p.natDegree = n - k := natDegree_polyR hα0 hα1 ha (Nat.cast_nonneg _) (n - k)
    rw [Polynomial.aeval_eq_sum_range, hdeg]
    have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin 3) ℝ) (B : ℕ),
        (∀ d ∈ s, (f d).totalDegree ≤ B) → (∑ d ∈ s, f d).totalDegree ≤ B := by
      intro s f B hB
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (hB a (Finset.mem_insert_self a s))
            (ih fun d hd ↦ hB d (Finset.mem_insert_of_mem hd)))
    refine hsum_le _ _ (n - k) fun d hd ↦ ?_
    have hdle : d ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    calc
      (p.coeff d • (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ d).totalDegree
          ≤ ((MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ d).totalDegree :=
        MvPolynomial.totalDegree_smul_le _ _
      _ ≤ d := by
        calc
          ((MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ d).totalDegree
              ≤ d * (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree :=
            MvPolynomial.totalDegree_pow _ d
          _ = d := by rw [MvPolynomial.totalDegree_X, mul_one]
      _ ≤ n - k := hdle
  have h2 : (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3))
      (circHarmHomog k i)).totalDegree ≤ k :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_circHarmHomog_le k i)
  calc
    (Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) p *
        MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) (circHarmHomog k i)).totalDegree
        ≤ (Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) p).totalDegree +
          (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3))
            (circHarmHomog k i)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ (n - k) + k := add_le_add h1 h2
    _ = n := Nat.sub_add_cancel hk

/-- The weighted inner product on the spherical cap $\Omega$:
$\langle p, q \rangle_{Q^{(a)}} = \int_\Omega p(\mathbf{x}) q(\mathbf{x})
w_R^{(a, 0)}(z)\,\mathrm{d}A$. -/
noncomputable def capInner (α a : ℝ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ u in sphericalCap α,
    f (u : EuclideanSpace ℝ (Fin 3)) * g (u : EuclideanSpace ℝ (Fin 3)) *
      weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

theorem capInner_def (α a : ℝ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capInner α a f g =
      ∫ u in sphericalCap α,
        f (u : EuclideanSpace ℝ (Fin 3)) * g (u : EuclideanSpace ℝ (Fin 3)) *
          weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := rfl

theorem capInner_comm (α a : ℝ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capInner α a f g = capInner α a g f := by
  simp only [capInner_def, mul_comm (f _) (g _)]

theorem capInner_eq_iterated_z_theta {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    capInner α a f g =
      ∫ z in α..1,
        (∫ θ in (0 : ℝ)..(2 * π), f (capParamZ z θ) * g (capParamZ z θ)) *
          weightR α a 0 z :=
  integral_sphericalCap_mul_weight_eq hα0 hα1 (hf.mul hg) (continuousOn_weightR ha le_rfl)

theorem capInner_add_left {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    capInner α a (fun x ↦ f₁ x + f₂ x) g = capInner α a f₁ g + capInner α a f₂ g := by
  have hf12 : Continuous (fun x ↦ f₁ x + f₂ x) := hf₁.add hf₂
  rw [capInner_eq_iterated_z_theta hα0 hα1 ha hf12 hg,
    capInner_eq_iterated_z_theta hα0 hα1 ha hf₁ hg,
    capInner_eq_iterated_z_theta hα0 hα1 ha hf₂ hg]
  have hinner : ∀ z : ℝ,
      (∫ θ in (0 : ℝ)..(2 * π), (f₁ (capParamZ z θ) + f₂ (capParamZ z θ)) * g (capParamZ z θ)) *
          weightR α a 0 z =
        (∫ θ in (0 : ℝ)..(2 * π), f₁ (capParamZ z θ) * g (capParamZ z θ)) * weightR α a 0 z +
        (∫ θ in (0 : ℝ)..(2 * π), f₂ (capParamZ z θ) * g (capParamZ z θ)) * weightR α a 0 z := by
    intro z
    have h1 : IntervalIntegrable (fun θ ↦ f₁ (capParamZ z θ) * g (capParamZ z θ))
        volume 0 (2 * π) :=
      (((hf₁.mul hg).comp (continuous_capParamZ.comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 (2 * π)
    have h2 : IntervalIntegrable (fun θ ↦ f₂ (capParamZ z θ) * g (capParamZ z θ))
        volume 0 (2 * π) :=
      (((hf₂.mul hg).comp (continuous_capParamZ.comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 (2 * π)
    have heq : (fun θ ↦ (f₁ (capParamZ z θ) + f₂ (capParamZ z θ)) * g (capParamZ z θ)) =
        fun θ ↦ f₁ (capParamZ z θ) * g (capParamZ z θ) +
          f₂ (capParamZ z θ) * g (capParamZ z θ) := by ext θ; ring
    rw [heq, intervalIntegral.integral_add h1 h2, add_mul]
  simp_rw [hinner]
  have hunc1 : Continuous (Function.uncurry fun z θ : ℝ ↦
      f₁ (capParamZ z θ) * g (capParamZ z θ)) := (hf₁.mul hg).comp continuous_capParamZ
  have hunc2 : Continuous (Function.uncurry fun z θ : ℝ ↦
      f₂ (capParamZ z θ) * g (capParamZ z θ)) := (hf₂.mul hg).comp continuous_capParamZ
  have hi1 : IntervalIntegrable (fun z ↦
      (∫ θ in (0 : ℝ)..(2 * π), f₁ (capParamZ z θ) * g (capParamZ z θ)) * weightR α a 0 z)
      volume α 1 :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hunc1 0 (2 * π)).continuousOn.mul
      (continuousOn_weightR ha le_rfl)).intervalIntegrable_of_Icc hα1.le
  have hi2 : IntervalIntegrable (fun z ↦
      (∫ θ in (0 : ℝ)..(2 * π), f₂ (capParamZ z θ) * g (capParamZ z θ)) * weightR α a 0 z)
      volume α 1 :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hunc2 0 (2 * π)).continuousOn.mul
      (continuousOn_weightR ha le_rfl)).intervalIntegrable_of_Icc hα1.le
  exact intervalIntegral.integral_add hi1 hi2

theorem capInner_smul_left (α a c : ℝ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    capInner α a (fun x ↦ c * f x) g = c * capInner α a f g := by
  simp only [capInner_def]
  have h : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      c * f (u : EuclideanSpace ℝ (Fin 3)) * g (u : EuclideanSpace ℝ (Fin 3)) *
        weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        c * (f (u : EuclideanSpace ℝ (Fin 3)) * g (u : EuclideanSpace ℝ (Fin 3)) *
          weightR α a 0 ((u : EuclideanSpace ℝ (Fin 3)) 2)) := by ext u; ring
  rw [h, integral_const_mul]

private lemma continuous_sum_fn {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem capInner_sum_left {ι : Type*} {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g) :
    capInner α a (fun x ↦ ∑ i ∈ s, f i x) g = ∑ i ∈ s, capInner α a (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [capInner_def]
  | insert i s hi ih =>
    have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : Continuous (fun x ↦ ∑ j ∈ s, f j x) :=
      continuous_sum_fn s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [capInner_add_left hα0 hα1 ha hfi hfs hg,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Orthogonality and squared-norm formula (`\label{eqn:normscop}`):
$\langle Q_{n, k, i}^{(a)}, Q_{m, j, h}^{(a)} \rangle_{Q^{(a)}} =
\pi \omega_R^{(a, 2k)} \delta_{n, m} \delta_{k, j} \delta_{i, h}$. -/
theorem capInner_capFunQ {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    {n m k j : ℕ} {i h : Fin 2} (hk : k ≤ n) (hj : j ≤ m)
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) :
    capInner α a (capFunQ α a n k i) (capFunQ α a m j h) =
      if n = m ∧ k = j ∧ i = h then π * omegaR α a ((2 * k : ℕ) : ℝ) else 0 := by
  rw [capInner_eq_iterated_z_theta hα0 hα1 ha (continuous_capFunQ α a n k i)
    (continuous_capFunQ α a m j h)]
  have hstep : ∀ z : ℝ,
      (∫ θ in (0 : ℝ)..(2 * π),
        capFunQ α a n k i (capParamZ z θ) * capFunQ α a m j h (capParamZ z θ)) *
        weightR α a 0 z =
      ((polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
        (polyR α a ((2 * j : ℕ) : ℝ) (m - j)).eval z *
        (rho z ^ (k + j) * weightR α a 0 z)) *
        (∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ) := fun z ↦ by
    have hfun : (fun θ : ℝ ↦
        capFunQ α a n k i (capParamZ z θ) * capFunQ α a m j h (capParamZ z θ)) =
        fun θ : ℝ ↦
          ((polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
            (polyR α a ((2 * j : ℕ) : ℝ) (m - j)).eval z * rho z ^ (k + j)) *
          (circHarmAngle k i θ * circHarmAngle j h θ) := by
      ext θ
      rw [capFunQ_capParamZ, capFunQ_capParamZ, pow_add]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hstep, intervalIntegral.integral_mul_const, integral_circHarmAngle_mul hi hh]
  by_cases hkj : k = j ∧ i = h
  · rcases hkj with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, and_true]
    have hcongr : EqOn
        (fun z : ℝ ↦ (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
          (polyR α a ((2 * k : ℕ) : ℝ) (m - k)).eval z *
          (rho z ^ (k + k) * weightR α a 0 z))
        (fun z : ℝ ↦ (polyR α a ((2 * k : ℕ) : ℝ) (n - k)).eval z *
          (polyR α a ((2 * k : ℕ) : ℝ) (m - k)).eval z *
          weightR α a ((2 * k : ℕ) : ℝ) z) (uIcc α 1) := by
      intro z _
      dsimp only
      have hw : rho z ^ (k + k) * weightR α a 0 z = weightR α a ((2 * k : ℕ) : ℝ) z := by
        rw [weightR_def, weightR_def, Real.rpow_zero, mul_one, Real.rpow_natCast,
          show k + k = 2 * k by omega, mul_comm]
      rw [hw]
    rw [intervalIntegral.integral_congr hcongr,
      integral_polyR_mul hα0 hα1 ha (Nat.cast_nonneg _) (n - k) (m - k)]
    have hiff : n - k = m - k ↔ n = m := by omega
    simp only [hiff]
    split_ifs <;> ring
  · simp only [hkj, ↓reduceIte, mul_zero, and_false]

/-! ### Orthogonal basis theorem on the spherical cap and unit sphere -/

/-- Subspace of real-valued functions on $\mathbb{S}^2$ given by evaluating trivariate polynomials
of total degree at most $N$. -/
noncomputable def spherePolySubmodule (N : ℕ) :
    Submodule ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
  Submodule.span ℝ {f | ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ N ∧
    f = fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) P}

private lemma mem_span_reducedMonomials {N : ℕ} (a b c : ℕ) (hdeg : a + b + c ≤ N) :
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 3)) 0 ^ a *
        (u : EuclideanSpace ℝ (Fin 3)) 1 ^ b *
        (u : EuclideanSpace ℝ (Fin 3)) 2 ^ c) ∈
      Submodule.span ℝ
        ((fun p : {q : ℕ × ℕ × Fin 2 // q.1 + q.2.1 + q.2.2.1 ≤ N} ↦
            fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (u : EuclideanSpace ℝ (Fin 3)) 0 ^ p.1.1 *
              (u : EuclideanSpace ℝ (Fin 3)) 1 ^ p.1.2.2.1 *
              (u : EuclideanSpace ℝ (Fin 3)) 2 ^ p.1.2.1) '' Set.univ) := by
  induction b using Nat.strong_induction_on generalizing a c with
  | _ b ih =>
    match b with
    | 0 =>
      refine Submodule.subset_span ?_
      refine ⟨⟨(a, c, 0), by dsimp; omega⟩, Set.mem_univ _, ?_⟩
      ext u; simp
    | 1 =>
      refine Submodule.subset_span ?_
      refine ⟨⟨(a, c, 1), by dsimp; omega⟩, Set.mem_univ _, ?_⟩
      ext u; simp
    | k + 2 =>
      have hsplit : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (u : EuclideanSpace ℝ (Fin 3)) 0 ^ a *
            (u : EuclideanSpace ℝ (Fin 3)) 1 ^ (k + 2) *
            (u : EuclideanSpace ℝ (Fin 3)) 2 ^ c) =
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (u : EuclideanSpace ℝ (Fin 3)) 0 ^ a *
              (u : EuclideanSpace ℝ (Fin 3)) 1 ^ k *
              (u : EuclideanSpace ℝ (Fin 3)) 2 ^ c) -
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (u : EuclideanSpace ℝ (Fin 3)) 0 ^ (a + 2) *
              (u : EuclideanSpace ℝ (Fin 3)) 1 ^ k *
              (u : EuclideanSpace ℝ (Fin 3)) 2 ^ c) -
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (u : EuclideanSpace ℝ (Fin 3)) 0 ^ a *
              (u : EuclideanSpace ℝ (Fin 3)) 1 ^ k *
              (u : EuclideanSpace ℝ (Fin 3)) 2 ^ (c + 2)) := by
        ext u
        have hnorm : (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
            (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
            (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ ↦ t ^ 2)
            (show ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 by simp)
          rw [EuclideanSpace.norm_sq_eq] at h
          simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
        have hy2 : (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
            1 - (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
          linarith
        dsimp only [Pi.sub_apply]
        calc
          (u : EuclideanSpace ℝ (Fin 3)) 0 ^ a * (u : EuclideanSpace ℝ (Fin 3)) 1 ^ (k + 2) *
              (u : EuclideanSpace ℝ (Fin 3)) 2 ^ c
              = (u : EuclideanSpace ℝ (Fin 3)) 0 ^ a * (u : EuclideanSpace ℝ (Fin 3)) 1 ^ k *
                  (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 *
                  (u : EuclideanSpace ℝ (Fin 3)) 2 ^ c := by ring
          _ = (u : EuclideanSpace ℝ (Fin 3)) 0 ^ a * (u : EuclideanSpace ℝ (Fin 3)) 1 ^ k *
                  (1 - (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 -
                    (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) *
                  (u : EuclideanSpace ℝ (Fin 3)) 2 ^ c := by rw [hy2]
          _ = _ := by ring
      rw [hsplit]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (ih k (by omega) a c (by omega))
          (ih k (by omega) (a + 2) c (by omega)))
        (ih k (by omega) a (c + 2) (by omega))

private lemma reducedMonomials_spanning (N : ℕ) :
    ∃ (S : Finset (ℕ × ℕ × Fin 2)) (g : S → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)),
      spherePolySubmodule N ≤ Submodule.span ℝ (Set.range g) ∧ S.card = (N + 1) ^ 2 := by
  let S : Finset (ℕ × ℕ × Fin 2) :=
    (Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.univ)).filter
      (fun q ↦ q.1 + q.2.1 + q.2.2.1 ≤ N)
  let g : S → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
    fun p u ↦ (u : EuclideanSpace ℝ (Fin 3)) 0 ^ p.1.1 *
      (u : EuclideanSpace ℝ (Fin 3)) 1 ^ p.1.2.2.1 *
      (u : EuclideanSpace ℝ (Fin 3)) 2 ^ p.1.2.1
  refine ⟨S, g, ?_, ?_⟩
  · rw [spherePolySubmodule, Submodule.span_le]
    rintro f ⟨P, hP, rfl⟩
    have hPeq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) P) =
        ∑ d ∈ P.support, P.coeff d •
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (u : EuclideanSpace ℝ (Fin 3)) 0 ^ d 0 *
            (u : EuclideanSpace ℝ (Fin 3)) 1 ^ d 1 *
            (u : EuclideanSpace ℝ (Fin 3)) 2 ^ d 2) := by
      ext u
      rw [MvPolynomial.eval_eq', Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, Fin.prod_univ_three, mul_assoc]
    rw [hPeq]
    refine Submodule.sum_mem _ fun d hd ↦ Submodule.smul_mem _ _ ?_
    have hd_deg : d 0 + d 1 + d 2 ≤ N := by
      have h1 : d.sum (fun _ e ↦ e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd
      have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
      omega
    have hmem := mem_span_reducedMonomials (N := N) (d 0) (d 1) (d 2) hd_deg
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨⟨⟨a, c, i⟩, haci⟩, -, rfl⟩
    refine ⟨⟨(a, c, i), ?_⟩, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    dsimp only at haci ⊢
    exact ⟨⟨by omega, by omega⟩, haci⟩
  · have hsplit : S =
        (S.filter fun q ↦ q.2.2 = 0) ∪ (S.filter fun q ↦ q.2.2 = 1) := by
      ext ⟨a, c, i⟩
      fin_cases i <;> simp
    have hdisj : Disjoint (S.filter fun q ↦ q.2.2 = 0) (S.filter fun q ↦ q.2.2 = 1) := by
      rw [Finset.disjoint_filter]
      intro q _ h0 h1
      rw [h0] at h1
      exact Fin.zero_ne_one h1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hcard0 : (S.filter fun q ↦ q.2.2 = 0).card =
        ∑ a ∈ Finset.range (N + 1), (N + 1 - a) := by
      have hbij : (S.filter fun q ↦ q.2.2 = 0).card =
          (Finset.sigma (Finset.range (N + 1)) fun a ↦ Finset.range (N + 1 - a)).card := by
        refine Finset.card_bij (fun q _ ↦ ⟨q.1, q.2.1⟩) ?_ ?_ ?_
        · intro q hq
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
            and_true, Finset.mem_sigma] at hq ⊢
          rcases hq with ⟨⟨⟨ha, hc⟩, hsum⟩, hi0⟩
          rw [hi0] at hsum
          exact ⟨ha, by dsimp at hsum; omega⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          simp only [Finset.mem_filter] at hq₁ hq₂
          rcases q₁ with ⟨a₁, c₁, i₁⟩
          rcases q₂ with ⟨a₂, c₂, i₂⟩
          dsimp only at hq₁ hq₂
          have ha : a₁ = a₂ := congrArg Sigma.fst heq
          have hc : c₁ = c₂ := by
            have := Sigma.mk.inj_iff.mp heq
            subst ha
            exact eq_of_heq this.2
          have hi : i₁ = i₂ := by rw [hq₁.2, hq₂.2]
          subst ha; subst hc; subst hi; rfl
        · intro ⟨a, c⟩ hac
          simp only [Finset.mem_sigma, Finset.mem_range] at hac
          refine ⟨(a, c, 0), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
            and_true]
          exact ⟨⟨hac.1, by omega⟩, by change a + c + 0 ≤ N; omega⟩
      rw [hbij, Finset.card_sigma]
      simp
    have hcard1 : (S.filter fun q ↦ q.2.2 = 1).card =
        ∑ a ∈ Finset.range (N + 1), (N - a) := by
      have hbij : (S.filter fun q ↦ q.2.2 = 1).card =
          (Finset.sigma (Finset.range (N + 1)) fun a ↦ Finset.range (N - a)).card := by
        refine Finset.card_bij (fun q _ ↦ ⟨q.1, q.2.1⟩) ?_ ?_ ?_
        · intro q hq
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
            and_true, Finset.mem_sigma] at hq ⊢
          rcases hq with ⟨⟨⟨ha, hc⟩, hsum⟩, hi1⟩
          rw [hi1] at hsum
          exact ⟨ha, by dsimp at hsum; omega⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          simp only [Finset.mem_filter] at hq₁ hq₂
          rcases q₁ with ⟨a₁, c₁, i₁⟩
          rcases q₂ with ⟨a₂, c₂, i₂⟩
          dsimp only at hq₁ hq₂
          have ha : a₁ = a₂ := congrArg Sigma.fst heq
          have hc : c₁ = c₂ := by
            have := Sigma.mk.inj_iff.mp heq
            subst ha
            exact eq_of_heq this.2
          have hi : i₁ = i₂ := by rw [hq₁.2, hq₂.2]
          subst ha; subst hc; subst hi; rfl
        · intro ⟨a, c⟩ hac
          simp only [Finset.mem_sigma, Finset.mem_range] at hac
          refine ⟨(a, c, 1), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
            and_true]
          exact ⟨⟨hac.1, by omega⟩, by change a + c + 1 ≤ N; omega⟩
      rw [hbij, Finset.card_sigma]
      simp
    rw [hcard0, hcard1, ← Finset.sum_add_distrib]
    have htri : ∀ M : ℕ, ∑ a ∈ Finset.range (M + 1), ((M + 1 - a) + (M - a)) = (M + 1) ^ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have hstep : ∑ x ∈ Finset.range (m + 1),
            ((m + 1 + 1 - (x + 1)) + (m + 1 - (x + 1))) = (m + 1) ^ 2 := by
          simpa [Nat.succ_sub_succ_eq_sub] using ih
        rw [hstep]
        have : (m + 1 + 1 - 0) + (m + 1 - 0) = 2 * m + 3 := by omega
        linarith
    exact htri N

/-- **Orthogonal basis expansion on the spherical cap and unit sphere**: every trivariate polynomial
$P \in \mathbb{R}[x, y, z]$ of total degree at most $N$ expands uniquely on $\mathbb{S}^2$ in the
$\{Q_{n, k, i}^{(a)}\}_{0 \le k \le n \le N}$ basis with orthogonal projection coefficients
$\langle P, Q_{n, k, i}^{(a)} \rangle_{Q^{(a)}} / (\pi \omega_R^{(a, 2k)})$. -/
theorem capPolyQ_basis_expansion {α a : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a)
    (N : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ N)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    MvPolynomial.eval (u : EuclideanSpace ℝ (Fin 3)) P =
      ∑ idx : CapIdxLE N,
        (capInner α a (fun x ↦ MvPolynomial.eval x P)
            (capFunQ α a idx.1.n idx.1.k idx.1.i) /
          (π * omegaR α a ((2 * idx.1.k : ℕ) : ℝ))) *
          capFunQ α a idx.1.n idx.1.k idx.1.i (u : EuclideanSpace ℝ (Fin 3)) := by
  let v : CapIdxLE N → spherePolySubmodule N := fun idx ↦
    ⟨fun w ↦ capFunQ α a idx.1.n idx.1.k idx.1.i (w : EuclideanSpace ℝ (Fin 3)),
      Submodule.subset_span ⟨capPolyQ α a idx.1.n idx.1.k idx.1.i,
        (totalDegree_capPolyQ_le hα0 hα1 ha idx.1.hk idx.1.i).trans idx.2, rfl⟩⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx₀
    have hfun : (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ idx : CapIdxLE N, c idx * capFunQ α a idx.1.n idx.1.k idx.1.i
          (w : EuclideanSpace ℝ (Fin 3))) = 0 := by
      ext w
      have hw := congrArg (fun f : spherePolySubmodule N ↦ (f : _ → ℝ) w) hc
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hw
    have hzero : capInner α a
        (fun x ↦ ∑ idx : CapIdxLE N, c idx * capFunQ α a idx.1.n idx.1.k idx.1.i x)
        (capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i) = 0 := by
      rw [capInner_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun w _ ↦ ?_
      have hw := congrFun hfun w
      dsimp at hw
      rw [hw, zero_mul, zero_mul]
    rw [capInner_sum_left hα0 hα1 ha Finset.univ
      (fun idx : CapIdxLE N ↦ fun x ↦ c idx * capFunQ α a idx.1.n idx.1.k idx.1.i x)
      (fun idx _ ↦ continuous_const.mul (continuous_capFunQ α a idx.1.n idx.1.k idx.1.i))
      (continuous_capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i)] at hzero
    have hterm : ∑ idx : CapIdxLE N,
        capInner α a (fun x ↦ c idx * capFunQ α a idx.1.n idx.1.k idx.1.i x)
          (capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i) =
        c idx₀ * (π * omegaR α a ((2 * idx₀.1.k : ℕ) : ℝ)) := by
      rw [Finset.sum_eq_single idx₀]
      · rw [capInner_smul_left,
          capInner_capFunQ hα0 hα1 ha idx₀.1.hk idx₀.1.hk idx₀.1.hi idx₀.1.hi]
        simp
      · intro idx _ hne
        rw [capInner_smul_left,
          capInner_capFunQ hα0 hα1 ha idx.1.hk idx₀.1.hk idx.1.hi idx₀.1.hi]
        have hne' : ¬ (idx.1.n = idx₀.1.n ∧ idx.1.k = idx₀.1.k ∧ idx.1.i = idx₀.1.i) := by
          rintro ⟨h1, h2, h3⟩
          apply hne
          apply Subtype.ext
          exact CapIdx.ext h1 h2 h3
        simp [hne']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hterm] at hzero
    have hnorm_ne : π * omegaR α a ((2 * idx₀.1.k : ℕ) : ℝ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (omegaR_ne_zero hα0 hα1 ha (Nat.cast_nonneg _))
    exact (mul_eq_zero.mp hzero).resolve_right hnorm_ne
  obtain ⟨S, g, hsub, hScard⟩ := reducedMonomials_spanning N
  have hfd_span : FiniteDimensional ℝ (Submodule.span ℝ (Set.range g)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  have hfin : FiniteDimensional ℝ (spherePolySubmodule N) :=
    FiniteDimensional.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective _)
  have hcard_ge : Module.finrank ℝ (spherePolySubmodule N) ≤ Fintype.card (CapIdxLE N) := by
    rw [card_capIdxLE]
    classical
    calc
      Module.finrank ℝ (spherePolySubmodule N)
          ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range g)) := Submodule.finrank_mono hsub
      _ ≤ (Set.range g).toFinset.card := finrank_span_le_card (Set.range g)
      _ = (Finset.univ.image g).card := by rw [Set.toFinset_range]
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = S.card := by simp
      _ = (N + 1) ^ 2 := hScard
  have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _)
        (hcard_ge.trans (by rw [finrank_span_eq_card hli])))
  let Psub : spherePolySubmodule N :=
    ⟨fun w ↦ MvPolynomial.eval (w : EuclideanSpace ℝ (Fin 3)) P,
      Submodule.subset_span ⟨P, hP, rfl⟩⟩
  have hmem : Psub ∈ Submodule.span ℝ (Set.range v) := by rw [htop]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hPeval : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      MvPolynomial.eval (w : EuclideanSpace ℝ (Fin 3)) P =
        ∑ idx : CapIdxLE N, c idx * capFunQ α a idx.1.n idx.1.k idx.1.i
          (w : EuclideanSpace ℝ (Fin 3)) := fun w ↦ by
    have hw := congrArg (fun f : spherePolySubmodule N ↦ (f : _ → ℝ) w) hc
    simpa [Psub, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hw.symm
  have hcoeff : ∀ idx₀ : CapIdxLE N,
      c idx₀ = capInner α a (fun x ↦ MvPolynomial.eval x P)
          (capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i) /
        (π * omegaR α a ((2 * idx₀.1.k : ℕ) : ℝ)) := by
    intro idx₀
    have hcongr : capInner α a (fun x ↦ MvPolynomial.eval x P)
        (capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i) =
        capInner α a
          (fun x ↦ ∑ idx : CapIdxLE N, c idx * capFunQ α a idx.1.n idx.1.k idx.1.i x)
          (capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i) := by
      rw [capInner_def, capInner_def]
      refine setIntegral_congr_fun (measurableSet_sphericalCap α) fun w _ ↦ ?_
      rw [hPeval w]
    rw [hcongr, capInner_sum_left hα0 hα1 ha Finset.univ
      (fun idx : CapIdxLE N ↦ fun x ↦ c idx * capFunQ α a idx.1.n idx.1.k idx.1.i x)
      (fun idx _ ↦ continuous_const.mul (continuous_capFunQ α a idx.1.n idx.1.k idx.1.i))
      (continuous_capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i)]
    have hterm : ∑ idx : CapIdxLE N,
        capInner α a (fun x ↦ c idx * capFunQ α a idx.1.n idx.1.k idx.1.i x)
          (capFunQ α a idx₀.1.n idx₀.1.k idx₀.1.i) =
        c idx₀ * (π * omegaR α a ((2 * idx₀.1.k : ℕ) : ℝ)) := by
      rw [Finset.sum_eq_single idx₀]
      · rw [capInner_smul_left,
          capInner_capFunQ hα0 hα1 ha idx₀.1.hk idx₀.1.hk idx₀.1.hi idx₀.1.hi]
        simp
      · intro idx _ hne
        rw [capInner_smul_left,
          capInner_capFunQ hα0 hα1 ha idx.1.hk idx₀.1.hk idx.1.hi idx₀.1.hi]
        have hne' : ¬ (idx.1.n = idx₀.1.n ∧ idx.1.k = idx₀.1.k ∧ idx.1.i = idx₀.1.i) := by
          rintro ⟨h1, h2, h3⟩
          apply hne
          apply Subtype.ext
          exact CapIdx.ext h1 h2 h3
        simp [hne']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hterm]
    have hnorm_ne : π * omegaR α a ((2 * idx₀.1.k : ℕ) : ℝ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (omegaR_ne_zero hα0 hα1 ha (Nat.cast_nonneg _))
    exact (mul_div_cancel_right₀ (c idx₀) hnorm_ne).symm
  rw [hPeval u]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [hcoeff idx]

end Papers.arxiv_2012_11493
