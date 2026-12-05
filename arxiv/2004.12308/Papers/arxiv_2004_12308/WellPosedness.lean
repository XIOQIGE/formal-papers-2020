module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenzhen Lu, Yongguang Yu, YangQuan Chen,
   Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin, "A fractional-order SEIHDR model for COVID-19
   with inter-city networked coupling effects", arXiv:2004.12308 (v1),
   https://arxiv.org/abs/2004.12308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2004_12308.Model
public import Papers.arxiv_2004_12308.Preliminaries

import PaperLib.Analysis.FractionalCalculus.MatignonStability
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global Well-Posedness, Nonnegativity, and Boundedness of the Fractional SEIHDR Model

Formalizes Section 3.1 (Theorem 3.1) of Lu et al. (`arXiv:2004.12308v1`): global existence,
uniqueness, componentwise nonnegativity, exact per-city population conservation, and uniform
boundedness on $[0, T]$ and $[0, \infty)$ for the $n$-city fractional-order SEIHDR system with
$0 < \alpha \le 1$, together with counterexamples documenting the statement discrepancies on the
printed Lipschitz constant formula and the necessity of $\alpha \le 1$ for nonnegativity.

## Main declarations

- `Papers.arxiv_2004_12308.seihdrVecRhs`,
  `Papers.arxiv_2004_12308.IsSEIHDRVolterraSolOn`: vector-space encoding of the SEIHDR
  vector field in $\mathbb{R}^{\mathrm{Fin}\,n \times \mathrm{Fin}\,6}$ and Volterra integral
  solution predicate.
- `Papers.arxiv_2004_12308.total_eq_init_of_isSEIHDRVolterraSolOn`: exact per-city population
  conservation $N_k(t) = N_k(0)$.
- `Papers.arxiv_2004_12308.lipschitzOnWith_seihdrVecRhs_box`: explicit Lipschitz constant on
  nonnegative bounded boxes.
- `Papers.arxiv_2004_12308.existsUnique_seihdrVolterraSolOn_Icc`,
  `Papers.arxiv_2004_12308.existsUnique_seihdrVolterraSolOn_Ici`,
  `Papers.arxiv_2004_12308.existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial`: global existence,
  uniqueness, nonnegativity, conservation, and boundedness on $[0, T]$ and $[0, \infty)$.
- `Papers.arxiv_2004_12308.sampleSEIHDR_global_wellPosed`: concrete non-vacuous instantiation.
- `Papers.arxiv_2004_12308.not_paper_L_k_lipschitz_formula`,
  `Papers.arxiv_2004_12308.not_nonneg_of_alpha_gt_one`: formalization note counterexamples.

## Source correspondence

* `ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`):
  - Section 3.1 (Theorem 3.1, lines 207–245): `IsSEIHDRVolterraSolOn`,
    `total_eq_init_of_isSEIHDRVolterraSolOn`, `existsUnique_seihdrVolterraSolOn_Icc`,
    `existsUnique_seihdrVolterraSolOn_Ici`, `existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial`.
  - Section 3.1 (lines 222–229): `lipschitzOnWith_seihdrVecRhs_box`,
    `not_paper_L_k_lipschitz_formula`.
  - Section 3.1 & Section 4 (line 207, line 324): `not_nonneg_of_alpha_gt_one`.
-/

public section

namespace Papers.arxiv_2004_12308

open Filter Function MeasureTheory Metric Set
open scoped Matrix NNReal Topology

noncomputable section

/-! ### Vector-Space Bridge and SEIHDR Solution Predicate -/

/-- Vector-space encoding of `seihdrRhs p t` on `Fin n → Fin 6 → ℝ`. -/
def seihdrVecRhs {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) : Fin 6 → ℝ :=
  (seihdrRhs p t (fun j ↦ CityState.ofFin6 (v j)) k).toFin6

/-- Definitional unfolding of `seihdrVecRhs`. -/
lemma seihdrVecRhs_def {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) :
    seihdrVecRhs p t v k =
      (seihdrRhs p t (fun j ↦ CityState.ofFin6 (v j)) k).toFin6 := by rfl

lemma seihdrVecRhs_toFin6 {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState)
    (k : Fin n) :
    seihdrVecRhs p t (fun j ↦ (x j).toFin6) k = (seihdrRhs p t x k).toFin6 := by
  simp [seihdrVecRhs_def]

@[simp]
lemma seihdrVecRhs_apply_0 {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) :
    seihdrVecRhs p t v k 0 =
      -∑ j : Fin n, p.β k j * (v k 0 * v j 2 / p.N k + v k 0 * v j 1 / p.N k) := by
  rw [seihdrVecRhs_def]; rfl

@[simp]
lemma seihdrVecRhs_apply_1 {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) :
    seihdrVecRhs p t v k 1 =
      (∑ j : Fin n, p.β k j * (v k 0 * v j 2 / p.N k + v k 0 * v j 1 / p.N k)) -
        p.μ₁ k * v k 1 - p.r k * v k 1 := by rw [seihdrVecRhs_def]; rfl

@[simp]
lemma seihdrVecRhs_apply_2 {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) :
    seihdrVecRhs p t v k 2 = p.r k * v k 1 - p.δ k * v k 2 - p.μ₂ k * v k 2 := by
  rw [seihdrVecRhs_def]; rfl

@[simp]
lemma seihdrVecRhs_apply_3 {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) :
    seihdrVecRhs p t v k 3 = p.δ k * v k 2 - p.lam k t * v k 3 - p.κ k t * v k 3 := by
  rw [seihdrVecRhs_def]; rfl

@[simp]
lemma seihdrVecRhs_apply_4 {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) :
    seihdrVecRhs p t v k 4 = p.lam k t * v k 3 := by rw [seihdrVecRhs_def]; rfl

@[simp]
lemma seihdrVecRhs_apply_5 {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (v : Fin n → Fin 6 → ℝ)
    (k : Fin n) :
    seihdrVecRhs p t v k 5 = p.μ₁ k * v k 1 + p.μ₂ k * v k 2 + p.κ k t * v k 3 := by
  rw [seihdrVecRhs_def]; rfl

/-- Exact per-city population conservation for `seihdrVecRhs`. -/
theorem sum_seihdrVecRhs_eq_zero {n : ℕ} (p : SEIHDRParams n) (t : ℝ)
    (v : Fin n → Fin 6 → ℝ) (k : Fin n) :
    ∑ c : Fin 6, seihdrVecRhs p t v k c = 0 := by
  simp only [Fin.sum_univ_six, seihdrVecRhs_apply_0, seihdrVecRhs_apply_1,
    seihdrVecRhs_apply_2, seihdrVecRhs_apply_3, seihdrVecRhs_apply_4, seihdrVecRhs_apply_5]
  ring

/-- Volterra integral solution predicate on `I ⊆ ℝ` for the $n$-city fractional-order SEIHDR
system with initial state `x₀`. -/
def IsSEIHDRVolterraSolOn {n : ℕ} (p : SEIHDRParams n) (I : Set ℝ)
    (x₀ : Fin n → CityState) (x : ℝ → Fin n → CityState) : Prop :=
  IsNonautonomousVolterraSolOn p.α 0 I Set.univ (seihdrVecRhs p)
    (fun k ↦ (x₀ k).toFin6) (fun t k ↦ (x t k).toFin6)

/-- Definitional unfolding of `IsSEIHDRVolterraSolOn`. -/
lemma isSEIHDRVolterraSolOn_def {n : ℕ} (p : SEIHDRParams n) (I : Set ℝ)
    (x₀ : Fin n → CityState) (x : ℝ → Fin n → CityState) :
    IsSEIHDRVolterraSolOn p I x₀ x ↔
      IsNonautonomousVolterraSolOn p.α 0 I Set.univ (seihdrVecRhs p)
        (fun k ↦ (x₀ k).toFin6) (fun t k ↦ (x t k).toFin6) :=
  Iff.rfl

private lemma fun_toFin6_eq_iff {n : ℕ} (a b : Fin n → CityState) :
    (fun k ↦ (a k).toFin6) = (fun k ↦ (b k).toFin6) ↔ a = b :=
  ⟨fun h ↦ funext fun k ↦ by
      simpa only [CityState.ofFin6_toFin6] using congrArg (fun f ↦ CityState.ofFin6 (f k)) h,
    fun h ↦ h ▸ rfl⟩

/-- Characterization of `IsSEIHDRVolterraSolOn`. -/
@[simp, grind =]
theorem isSEIHDRVolterraSolOn_iff {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState} :
    IsSEIHDRVolterraSolOn p I x₀ x ↔
      ContinuousOn (fun t k ↦ (x t k).toFin6) I ∧ x 0 = x₀ ∧
        ∀ t ∈ I, 0 ≤ t →
          (fun k ↦ (x t k).toFin6) = (fun k ↦ (x₀ k).toFin6) +
            riemannLiouvilleIntegral p.α 0
              (fun s ↦ seihdrVecRhs p s (fun j ↦ (x s j).toFin6)) t := by
  rw [isSEIHDRVolterraSolOn_def, isNonautonomousVolterraSolOn_iff]
  simp [mapsTo_univ, fun_toFin6_eq_iff]

/-- Restriction of `IsSEIHDRVolterraSolOn` to a subset `J ⊆ I`. -/
theorem IsSEIHDRVolterraSolOn.mono {n : ℕ} {p : SEIHDRParams n} {I J : Set ℝ}
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) (hJI : J ⊆ I) :
    IsSEIHDRVolterraSolOn p J x₀ x :=
  IsNonautonomousVolterraSolOn.mono hx hJI

/-- Pointwise congruence of `IsSEIHDRVolterraSolOn` on an order-connected interval containing
`0`. -/
theorem IsSEIHDRVolterraSolOn.congr {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    {x₀ : Fin n → CityState} {x y : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) (h0 : (0 : ℝ) ∈ I) [OrdConnected I]
    (hxy : EqOn x y I) :
    IsSEIHDRVolterraSolOn p I x₀ y :=
  IsNonautonomousVolterraSolOn.congr hx h0 fun t ht ↦ by simp [hxy ht]

private lemma continuousOn_seihdrVecRhs_comp {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {I : Set ℝ} {u : ℝ → Fin n → Fin 6 → ℝ}
    (hu : ContinuousOn u I) :
    ContinuousOn (fun s ↦ seihdrVecRhs p s (u s)) I := by
  rw [continuousOn_pi]; intro k; rw [continuousOn_pi]; intro c
  have hu_c : ∀ j d, ContinuousOn (fun s ↦ u s j d) I := fun j d ↦
    (continuousOn_pi.mp ((continuousOn_pi.mp hu) j)) d
  have hsum : ContinuousOn
      (fun s ↦ ∑ j : Fin n, p.β k j * (u s k 0 * u s j 2 / p.N k + u s k 0 * u s j 1 / p.N k))
      I := continuousOn_finsetSum Finset.univ fun j _ ↦
    continuousOn_const.mul (((hu_c k 0).mul (hu_c j 2) |>.div_const _).add
      ((hu_c k 0).mul (hu_c j 1) |>.div_const _))
  have hlam : ContinuousOn (p.lam k) I := (hp.hlam_cont k).continuousOn
  have hκ : ContinuousOn (p.κ k) I := (hp.hκ_cont k).continuousOn
  fin_cases c
  · change ContinuousOn (fun s ↦ seihdrVecRhs p s (u s) k 0) I
    simp only [seihdrVecRhs_apply_0]; exact hsum.neg
  · change ContinuousOn (fun s ↦ seihdrVecRhs p s (u s) k 1) I; simp only [seihdrVecRhs_apply_1]
    exact (hsum.sub (continuousOn_const.mul (hu_c k 1))).sub (continuousOn_const.mul (hu_c k 1))
  · change ContinuousOn (fun s ↦ seihdrVecRhs p s (u s) k 2) I; simp only [seihdrVecRhs_apply_2]
    exact ((continuousOn_const.mul (hu_c k 1)).sub (continuousOn_const.mul (hu_c k 2))).sub
      (continuousOn_const.mul (hu_c k 2))
  · change ContinuousOn (fun s ↦ seihdrVecRhs p s (u s) k 3) I; simp only [seihdrVecRhs_apply_3]
    exact ((continuousOn_const.mul (hu_c k 2)).sub (hlam.mul (hu_c k 3))).sub
      (hκ.mul (hu_c k 3))
  · change ContinuousOn (fun s ↦ seihdrVecRhs p s (u s) k 4) I; simp only [seihdrVecRhs_apply_4]
    exact hlam.mul (hu_c k 3)
  · change ContinuousOn (fun s ↦ seihdrVecRhs p s (u s) k 5) I; simp only [seihdrVecRhs_apply_5]
    exact ((continuousOn_const.mul (hu_c k 1)).add (continuousOn_const.mul (hu_c k 2))).add
      (hκ.mul (hu_c k 3))

private def coordProj (n : ℕ) (k : Fin n) (c : Fin 6) : (Fin n → Fin 6 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) c).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin 6 → ℝ) k)

@[simp]
private lemma coordProj_apply {n : ℕ} (k : Fin n) (c : Fin 6) (v : Fin n → Fin 6 → ℝ) :
    coordProj n k c v = v k c := rfl

private lemma coordProj_riemannLiouvilleIntegral {n : ℕ} {α a t : ℝ}
    {F : ℝ → Fin n → Fin 6 → ℝ} (hF : RiemannLiouvilleIntegrable α a F t)
    (k : Fin n) (c : Fin 6) :
    riemannLiouvilleIntegral α a F t k c =
      riemannLiouvilleIntegral α a (fun s ↦ F s k c) t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  rw [riemannLiouvilleIntegrable_iff] at hF
  change coordProj n k c (∫ s in Ioo a t, ((t - s) ^ (α - 1) / Real.Gamma α) • F s) = _
  rw [← (coordProj n k c).integral_comp_comm hF]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [map_smul, coordProj_apply]

private lemma isSEIHDRVolterraSolOn_coord_eq {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    (hp : IsValidSEIHDRParams p) (h0 : (0 : ℝ) ∈ I) [hord : OrdConnected I]
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t)
    (k : Fin n) (c : Fin 6) :
    (x t k).toFin6 c = (x₀ k).toFin6 c +
      riemannLiouvilleIntegral p.α 0 (fun s ↦ (seihdrRhs p s (x s) k).toFin6 c) t := by
  rw [isSEIHDRVolterraSolOn_iff] at hx
  have hF_int : RiemannLiouvilleIntegrable p.α 0
      (fun s ↦ seihdrVecRhs p s (fun j ↦ (x s j).toFin6)) t :=
    (continuousOn_seihdrVecRhs_comp hp (hx.1.mono (hord.out h0 ht))).riemannLiouvilleIntegrable
      hp.hα_pos
  have hvec := congrArg (fun v : Fin n → Fin 6 → ℝ ↦ v k c) (hx.2.2 t ht ht0)
  dsimp only [Pi.add_apply] at hvec
  rw [hvec, coordProj_riemannLiouvilleIntegral hF_int k c]
  exact congrArg _ (riemannLiouvilleIntegral_congr fun s _ ↦ by rw [seihdrVecRhs_toFin6])

/-- Coordinatewise Volterra integral equation for $S_k$. -/
theorem isSEIHDRVolterraSolOn_S_eq {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    (hp : IsValidSEIHDRParams p) (h0 : (0 : ℝ) ∈ I) [OrdConnected I]
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) (k : Fin n) :
    (x t k).S = (x₀ k).S +
      riemannLiouvilleIntegral p.α 0 (fun s ↦ (seihdrRhs p s (x s) k).S) t :=
  isSEIHDRVolterraSolOn_coord_eq hp h0 hx ht ht0 k 0

/-- Coordinatewise Volterra integral equation for $E_k$. -/
theorem isSEIHDRVolterraSolOn_E_eq {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    (hp : IsValidSEIHDRParams p) (h0 : (0 : ℝ) ∈ I) [OrdConnected I]
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) (k : Fin n) :
    (x t k).E = (x₀ k).E +
      riemannLiouvilleIntegral p.α 0 (fun s ↦ (seihdrRhs p s (x s) k).E) t :=
  isSEIHDRVolterraSolOn_coord_eq hp h0 hx ht ht0 k 1

/-- Coordinatewise Volterra integral equation for $I_k$. -/
theorem isSEIHDRVolterraSolOn_I_eq {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    (hp : IsValidSEIHDRParams p) (h0 : (0 : ℝ) ∈ I) [OrdConnected I]
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) (k : Fin n) :
    (x t k).I = (x₀ k).I +
      riemannLiouvilleIntegral p.α 0 (fun s ↦ (seihdrRhs p s (x s) k).I) t :=
  isSEIHDRVolterraSolOn_coord_eq hp h0 hx ht ht0 k 2

/-- Coordinatewise Volterra integral equation for $H_k$. -/
theorem isSEIHDRVolterraSolOn_H_eq {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    (hp : IsValidSEIHDRParams p) (h0 : (0 : ℝ) ∈ I) [OrdConnected I]
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) (k : Fin n) :
    (x t k).H = (x₀ k).H +
      riemannLiouvilleIntegral p.α 0 (fun s ↦ (seihdrRhs p s (x s) k).H) t :=
  isSEIHDRVolterraSolOn_coord_eq hp h0 hx ht ht0 k 3

/-- Coordinatewise Volterra integral equation for $R_k$. -/
theorem isSEIHDRVolterraSolOn_R_eq {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    (hp : IsValidSEIHDRParams p) (h0 : (0 : ℝ) ∈ I) [OrdConnected I]
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) (k : Fin n) :
    (x t k).R = (x₀ k).R +
      riemannLiouvilleIntegral p.α 0 (fun s ↦ (seihdrRhs p s (x s) k).R) t :=
  isSEIHDRVolterraSolOn_coord_eq hp h0 hx ht ht0 k 4

/-- Coordinatewise Volterra integral equation for $D_k$. -/
theorem isSEIHDRVolterraSolOn_D_eq {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    (hp : IsValidSEIHDRParams p) (h0 : (0 : ℝ) ∈ I) [OrdConnected I]
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) (k : Fin n) :
    (x t k).D = (x₀ k).D +
      riemannLiouvilleIntegral p.α 0 (fun s ↦ (seihdrRhs p s (x s) k).D) t :=
  isSEIHDRVolterraSolOn_coord_eq hp h0 hx ht ht0 k 5

/-- At $\alpha = 1$, a SEIHDR Volterra solution on $[0, T]$ satisfies the classical ODE
derivative identity `HasDerivWithinAt` at every $t \in [0, T]$. -/
theorem hasDerivWithinAt_of_isSEIHDRVolterraSolOn_one {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (hα : p.α = 1) {T : ℝ} {x₀ : Fin n → CityState}
    {x : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s k ↦ (x s k).toFin6)
      (seihdrVecRhs p t (fun j ↦ (x t j).toFin6)) (Icc 0 T) t := by
  have hx1 : IsNonautonomousVolterraSolOn 1 0 (Icc 0 T) Set.univ (seihdrVecRhs p)
      (fun k ↦ (x₀ k).toFin6) (fun s k ↦ (x s k).toFin6) := by rwa [← hα]
  exact hasDerivWithinAt_of_isNonautonomousVolterraSolOn_one hx1
    (continuousOn_seihdrVecRhs_comp hp hx1.continuousOn) ht

/-! ### Exact Population Conservation and Lipschitz Bounds -/

private def sumCityProj (n : ℕ) (k : Fin n) : (Fin n → Fin 6 → ℝ) →L[ℝ] ℝ :=
  ∑ c : Fin 6, coordProj n k c

private lemma sumCityProj_apply {n : ℕ} (k : Fin n) (v : Fin n → Fin 6 → ℝ) :
    sumCityProj n k v = ∑ c : Fin 6, v k c := by simp [sumCityProj]

private lemma sumCityProj_toFin6 {n : ℕ} (k : Fin n) (x : Fin n → CityState) :
    sumCityProj n k (fun j ↦ (x j).toFin6) = (x k).total := by
  rw [sumCityProj_apply, Fin.sum_univ_six, CityState.total_def]; rfl

/-- Exact per-city population conservation: for any SEIHDR Volterra solution on $I \subseteq
\mathbb{R}$, $(x(t)_k).\mathrm{total} = (x_{0,k}).\mathrm{total}$ for all $t \in I$ with
$t \ge 0$ and all cities $k$. -/
theorem total_eq_init_of_isSEIHDRVolterraSolOn {n : ℕ} {p : SEIHDRParams n} {I : Set ℝ}
    {x₀ : Fin n → CityState} {x : ℝ → Fin n → CityState}
    (hx : IsSEIHDRVolterraSolOn p I x₀ x) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) (k : Fin n) :
    (x t k).total = (x₀ k).total := by
  rw [isSEIHDRVolterraSolOn_iff] at hx
  have hvol := congrArg (sumCityProj n k) (hx.2.2 t ht ht0)
  rw [map_add, sumCityProj_toFin6, sumCityProj_toFin6] at hvol
  have hint0 : sumCityProj n k (riemannLiouvilleIntegral p.α 0
      (fun s ↦ seihdrVecRhs p s (fun j ↦ (x s j).toFin6)) t) = 0 := by
    rw [riemannLiouvilleIntegral_def]
    by_cases hInt : IntegrableOn (fun s ↦ ((t - s) ^ (p.α - 1) / Real.Gamma p.α) •
        seihdrVecRhs p s (fun j ↦ (x s j).toFin6)) (Ioo 0 t)
    · rw [← (sumCityProj n k).integral_comp_comm hInt]
      simp [map_smul, sumCityProj_apply, sum_seihdrVecRhs_eq_zero]
    · rw [integral_undef hInt, map_zero]
  linarith

/-- Explicit uniform Lipschitz constant on the nonnegative bounded box
$\{v : \mathrm{Fin}\,n \to \mathrm{Fin}\,6 \to \mathbb{R} \mid
\forall k\, c,\; 0 \le v_{k,c} \le M_k\}$. -/
def seihdrBoxLip {n : ℕ} (p : SEIHDRParams n) (M : Fin n → ℝ) : ℝ≥0 :=
  ⟨∑ k : Fin n, (∑ j : Fin n, 2 * |p.β k j| * (max (M j) 0 + max (M k) 0) / |p.N k| +
      |p.μ₁ k| + |p.r k| + |p.δ k| + |p.μ₂ k| + |p.M₁ k| + |p.M₂ k|),
    Finset.sum_nonneg fun k _ ↦ by positivity⟩

lemma seihdrBoxLip_coe {n : ℕ} (p : SEIHDRParams n) (M : Fin n → ℝ) :
    (seihdrBoxLip p M : ℝ) =
      ∑ k : Fin n, (∑ j : Fin n, 2 * |p.β k j| * (max (M j) 0 + max (M k) 0) / |p.N k| +
        |p.μ₁ k| + |p.r k| + |p.δ k| + |p.μ₂ k| + |p.M₁ k| + |p.M₂ k|) := by rfl

private lemma seihdrBoxLip_coe_of_valid {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {B : Fin n → ℝ} (hB : ∀ k, 0 ≤ B k) :
    (seihdrBoxLip p B : ℝ) =
      ∑ k : Fin n, (∑ j : Fin n, 2 * p.β k j * (B j + B k) / p.N k +
        p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k) := by
  rw [seihdrBoxLip_coe]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hp.hβ_nonneg k j),
      max_eq_left (hB j), max_eq_left (hB k), abs_of_pos (hp.hN_pos k)],
    abs_of_pos (hp.hμ₁_pos k), abs_of_pos (hp.hr_pos k), abs_of_pos (hp.hδ_pos k),
    abs_of_pos (hp.hμ₂_pos k), abs_of_pos (hp.hM₁_pos k), abs_of_pos (hp.hM₂_pos k)]

private lemma norm_seihdrVecRhs_sub_le_of_bound {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {t : ℝ} (ht : 0 ≤ t) {B : Fin n → ℝ}
    (hB : ∀ k, 0 ≤ B k) {u v : Fin n → Fin 6 → ℝ}
    (hu : ∀ k c, |u k c| ≤ B k) (hv : ∀ k c, |v k c| ≤ B k) :
    ‖seihdrVecRhs p t u - seihdrVecRhs p t v‖ ≤
      (∑ k : Fin n, (∑ j : Fin n, 2 * p.β k j * (B j + B k) / p.N k +
        p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k)) * ‖u - v‖ := by
  let L : ℝ := ∑ k : Fin n, (∑ j : Fin n, 2 * p.β k j * (B j + B k) / p.N k +
    p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k)
  have hsum_nn (m : Fin n) : 0 ≤ ∑ j : Fin n, 2 * p.β m j * (B j + B m) / p.N m :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (hp.hβ_nonneg m j)) (add_nonneg (hB j) (hB m))) (hp.hN_pos m).le
  have hterm_nn (m : Fin n) : 0 ≤ ∑ j : Fin n, 2 * p.β m j * (B j + B m) / p.N m +
      p.μ₁ m + p.r m + p.δ m + p.μ₂ m + p.M₁ m + p.M₂ m := by
    have := hsum_nn m; have := hp.hμ₁_pos m; have := hp.hr_pos m; have := hp.hδ_pos m
    have := hp.hμ₂_pos m; have := hp.hM₁_pos m; have := hp.hM₂_pos m; linarith
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun m _ ↦ hterm_nn m
  have hd : ∀ k c, |u k c - v k c| ≤ ‖u - v‖ := fun k c ↦
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm (u k - v k) c).trans (norm_le_pi_norm (u - v) k))
  have hfoi : ∀ k,
      |∑ j : Fin n, p.β k j * (u k 0 * u j 2 / p.N k + u k 0 * u j 1 / p.N k) -
        ∑ j : Fin n, p.β k j * (v k 0 * v j 2 / p.N k + v k 0 * v j 1 / p.N k)| ≤
      (∑ j : Fin n, 2 * p.β k j * (B j + B k) / p.N k) * ‖u - v‖ := fun k ↦ by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hprod (d : Fin 6) : |u k 0 * u j d - v k 0 * v j d| ≤ (B j + B k) * ‖u - v‖ := by
      rw [show u k 0 * u j d - v k 0 * v j d =
        (u k 0 - v k 0) * u j d + v k 0 * (u j d - v j d) by ring]
      have h1 := mul_le_mul (hd k 0) (hu j d) (abs_nonneg _) (norm_nonneg _)
      have h2 := mul_le_mul (hv k 0) (hd j d) (abs_nonneg _) (hB k)
      rw [← abs_mul] at h1 h2
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hNk := hp.hN_pos k
    rw [show p.β k j * (u k 0 * u j 2 / p.N k + u k 0 * u j 1 / p.N k) -
        p.β k j * (v k 0 * v j 2 / p.N k + v k 0 * v j 1 / p.N k) =
        (p.β k j / p.N k) * ((u k 0 * u j 2 - v k 0 * v j 2) +
          (u k 0 * u j 1 - v k 0 * v j 1)) by field_simp [hNk.ne']; ring,
      abs_mul, abs_of_nonneg (div_nonneg (hp.hβ_nonneg k j) hNk.le)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hprod 2) (hprod 1)))
      (div_nonneg (hp.hβ_nonneg k j) hNk.le)).trans_eq (by ring)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]; intro k
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]; intro c
  have hk_le : ∀ a : ℝ, a ≤ ∑ j : Fin n, 2 * p.β k j * (B j + B k) / p.N k +
      p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k → a * ‖u - v‖ ≤ L * ‖u - v‖ :=
    fun a ha ↦ mul_le_mul_of_nonneg_right
      (ha.trans (Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_univ k))) (norm_nonneg _)
  have hs_nn := hsum_nn k
  have hμ₁ := (hp.hμ₁_pos k).le; have hr := (hp.hr_pos k).le; have hδ := (hp.hδ_pos k).le
  have hμ₂ := (hp.hμ₂_pos k).le; have hM₁ := (hp.hM₁_pos k).le; have hM₂ := (hp.hM₂_pos k).le
  have hlam := hp.hlam_bound k t ht; have hκ := hp.hκ_bound k t ht
  have hbd_c : ∀ {a M : ℝ}, |a| ≤ M → ∀ d : Fin 6, |a * u k d - a * v k d| ≤ M * ‖u - v‖ :=
    fun ha d ↦ by
      rw [← mul_sub, abs_mul]; exact mul_le_mul ha (hd k d) (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hbd_p : ∀ {a : ℝ}, 0 ≤ a → ∀ d : Fin 6, |a * u k d - a * v k d| ≤ a * ‖u - v‖ :=
    fun ha d ↦ hbd_c (abs_of_nonneg ha).le d
  have hsub3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
      |(a₁ - b₁ - c₁) - (a₂ - b₂ - c₂)| ≤ |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| := by
    rw [show (a₁ - b₁ - c₁) - (a₂ - b₂ - c₂) = (a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hadd3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
      |(a₁ + b₁ + c₁) - (a₂ + b₂ + c₂)| ≤ |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| := by
    rw [show (a₁ + b₁ + c₁) - (a₂ + b₂ + c₂) = (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  fin_cases c
  · change |seihdrVecRhs p t u k 0 - seihdrVecRhs p t v k 0| ≤ _
    simp only [seihdrVecRhs_apply_0, neg_sub_neg]; rw [abs_sub_comm]
    exact (hfoi k).trans (hk_le _ (by linarith))
  · change |seihdrVecRhs p t u k 1 - seihdrVecRhs p t v k 1| ≤ _
    simp only [seihdrVecRhs_apply_1]
    exact ((hsub3 _ _ _ _ _ _).trans (add_le_add (add_le_add (hfoi k) (hbd_p hμ₁ 1))
      (hbd_p hr 1))).trans (by rw [← add_mul, ← add_mul]; exact hk_le _ (by linarith))
  · change |seihdrVecRhs p t u k 2 - seihdrVecRhs p t v k 2| ≤ _
    simp only [seihdrVecRhs_apply_2]
    exact ((hsub3 _ _ _ _ _ _).trans (add_le_add (add_le_add (hbd_p hr 1) (hbd_p hδ 2))
      (hbd_p hμ₂ 2))).trans (by rw [← add_mul, ← add_mul]; exact hk_le _ (by linarith))
  · change |seihdrVecRhs p t u k 3 - seihdrVecRhs p t v k 3| ≤ _
    simp only [seihdrVecRhs_apply_3]
    exact ((hsub3 _ _ _ _ _ _).trans (add_le_add (add_le_add (hbd_p hδ 2) (hbd_c hlam 3))
      (hbd_c hκ 3))).trans (by rw [← add_mul, ← add_mul]; exact hk_le _ (by linarith))
  · change |seihdrVecRhs p t u k 4 - seihdrVecRhs p t v k 4| ≤ _
    simp only [seihdrVecRhs_apply_4]
    exact (hbd_c hlam 3).trans (hk_le _ (by linarith))
  · change |seihdrVecRhs p t u k 5 - seihdrVecRhs p t v k 5| ≤ _
    simp only [seihdrVecRhs_apply_5]
    exact ((hadd3 _ _ _ _ _ _).trans (add_le_add (add_le_add (hbd_p hμ₁ 1) (hbd_p hμ₂ 2))
      (hbd_c hκ 3))).trans (by rw [← add_mul, ← add_mul]; exact hk_le _ (by linarith))

/-- Explicit uniform Lipschitz continuity of `seihdrVecRhs p t` on the nonnegative bounded box
$\{v \mid \forall k\, c,\; 0 \le v_{k,c} \le M_k\}$ for all $t \ge 0$. -/
theorem lipschitzOnWith_seihdrVecRhs_box {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (M : Fin n → ℝ) (hM : ∀ k, 0 ≤ M k) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzOnWith (seihdrBoxLip p M) (seihdrVecRhs p t)
      {v : Fin n → Fin 6 → ℝ | ∀ k c, 0 ≤ v k c ∧ v k c ≤ M k} := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  have hle := norm_seihdrVecRhs_sub_le_of_bound hp ht hM
    (fun k c ↦ by rw [abs_of_nonneg (hu k c).1]; exact (hu k c).2)
    (fun k c ↦ by rw [abs_of_nonneg (hv k c).1]; exact (hv k c).2)
  rwa [dist_eq_norm, dist_eq_norm, seihdrBoxLip_coe_of_valid hp hM]

private lemma lipschitzOnWith_seihdrVecRhs_closedBall {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {R : ℝ} (hR : 0 ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzOnWith (seihdrBoxLip p (fun _ ↦ R)) (seihdrVecRhs p t)
      (Metric.closedBall (0 : Fin n → Fin 6 → ℝ) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  have hball : ∀ w ∈ Metric.closedBall (0 : Fin n → Fin 6 → ℝ) R, ∀ k c, |w k c| ≤ R :=
    fun w hw k c ↦ (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (w k) c).trans
      ((norm_le_pi_norm w k).trans (by simpa [dist_zero_right] using hw)))
  have hle := norm_seihdrVecRhs_sub_le_of_bound hp ht (fun _ ↦ hR) (hball u hu) (hball v hv)
  rwa [dist_eq_norm, dist_eq_norm, seihdrBoxLip_coe_of_valid hp (fun _ ↦ hR)]

/-! ### Nonnegativity of Mittag-Leffler Resolvent Kernels for $0 < \alpha \le 1$ -/

/-- Nonnegativity of the Prabhakar resolvent kernel $e_{\alpha,\alpha}^{-A}(x)$ for
$0 < \alpha \le 1$, $A \ge 0$, and $x > 0$. -/
theorem prabhakarKernel_self_nonneg {α A x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hA : 0 ≤ A) (hx : 0 < x) : 0 ≤ Real.prabhakarKernel α α (-A) 1 x := by
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, show -A * x ^ α = -(A * x ^ α) by ring]
  exact mul_nonneg (Real.rpow_nonneg hx.le _)
    (Real.mittagLeffler_neg_pos hα0 hα1 le_rfl (mul_nonneg hA (Real.rpow_nonneg hx.le _))).le

private lemma abs_prabhakarKernel_self_le {α A x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hA : 0 ≤ A) (hx : 0 < x) :
    |Real.prabhakarKernel α α (-A) 1 x| ≤ x ^ (α - 1) / Real.Gamma α := by
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx _), show -A * x ^ α = -(A * x ^ α) by ring, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (Real.abs_mittagLeffler_self_neg_le_inv_Gamma hα0 hα1
      (mul_nonneg hA (Real.rpow_nonneg hx.le _)))
    (Real.rpow_nonneg hx.le _)

/-- Identity $E_\alpha(-A t^\alpha) + A (E_{\alpha,\alpha}^{-A} * 1)(t) = 1$ for $\alpha > 0$
and $t \ge 0$. -/
theorem mittagLefflerOne_add_prabhakarIntegral_one {α A t : ℝ} (hα0 : 0 < α)
    (ht : 0 ≤ t) :
    Real.mittagLefflerOne α (-A * t ^ α) +
      A * prabhakarIntegral α α (-A) 1 0 (fun _ ↦ (1 : ℝ)) t = 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hα0.ne']
  · have hcongr : prabhakarIntegral α α (-A) 1 0 (fun _ ↦ (1 : ℝ)) t =
        prabhakarIntegral α α (-A) 1 0 (fun u ↦ Real.prabhakarKernel α 1 (-A) 0 (u - 0)) t :=
      prabhakarIntegral_congr fun u _ ↦ by
        rw [Real.prabhakarKernel_zero_gamma, sub_self, Real.rpow_zero, Real.Gamma_one, div_one]
    rw [hcongr, prabhakarIntegral_prabhakarKernel_sub hα0 hα0 zero_lt_one ht_pos, sub_zero,
      add_zero, Real.prabhakarKernel_def, Real.prabhakar_one_gamma, add_sub_cancel_right]
    have hml := Real.mul_mittagLeffler_add_left hα0 1 (-A * t ^ α)
    rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hml
    linarith [show A * (t ^ α * Real.mittagLeffler α (α + 1) (-A * t ^ α)) =
      -((-A * t ^ α) * Real.mittagLeffler α (α + 1) (-A * t ^ α)) by ring]

/-- Riemann–Liouville integral identity
$A (I_{0^+}^\alpha E_\alpha(-A (\cdot)^\alpha))(t) = 1 - E_\alpha(-A t^\alpha)$. -/
theorem mul_riemannLiouvilleIntegral_mittagLefflerOne {α A t : ℝ} (hα0 : 0 < α)
    (ht : 0 ≤ t) :
    A * riemannLiouvilleIntegral α 0 (fun s ↦ Real.mittagLefflerOne α (-A * s ^ α)) t =
      1 - Real.mittagLefflerOne α (-A * t ^ α) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hα0.ne']
  · rw [← prabhakarIntegral_zero_gamma α α (-A) 0 _ t]
    have hcongr : prabhakarIntegral α α (-A) 0 0
        (fun s ↦ Real.mittagLefflerOne α (-A * s ^ α)) t =
        prabhakarIntegral α α (-A) 0 0 (fun s ↦ Real.prabhakarKernel α 1 (-A) 1 (s - 0)) t :=
      prabhakarIntegral_congr fun s _ ↦ by
        rw [Real.prabhakarKernel_def, sub_zero, sub_self, Real.rpow_zero, one_mul,
          Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
    rw [hcongr, prabhakarIntegral_prabhakarKernel_sub hα0 hα0 zero_lt_one ht_pos, sub_zero,
      zero_add, Real.prabhakarKernel_def, Real.prabhakar_one_gamma, add_sub_cancel_right]
    have hml := Real.mul_mittagLeffler_add_left hα0 1 (-A * t ^ α)
    rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hml
    linarith [show A * (t ^ α * Real.mittagLeffler α (α + 1) (-A * t ^ α)) =
      -((-A * t ^ α) * Real.mittagLeffler α (α + 1) (-A * t ^ α)) by ring]

/-- Prabhakar–Riemann–Liouville resolvent identity
$(\mathcal{E}_{\alpha,\alpha,-A} f)(t) + A (I_{0^+}^\alpha \mathcal{E}_{\alpha,\alpha,-A} f)(t)
= (I_{0^+}^\alpha f)(t)$. -/
theorem prabhakarIntegral_add_mul_rl {α A T t : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α)
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    prabhakarIntegral α α (-A) 1 0 f t +
      A * riemannLiouvilleIntegral α 0 (prabhakarIntegral α α (-A) 1 0 f) t =
      riemannLiouvilleIntegral α 0 f t := by
  rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
  · rw [← h0, prabhakarIntegral_same, riemannLiouvilleIntegral_same,
      riemannLiouvilleIntegral_same, mul_zero, add_zero]
  · rw [← prabhakarIntegral_zero_gamma α α (-A) 0 (prabhakarIntegral α α (-A) 1 0 f) t,
      prabhakarIntegral_prabhakarIntegral hα0 hα0 hα0 hf ht, zero_add,
      ← prabhakarIntegral_zero_gamma α α (-A) 0 f t]
    have hf_t := hf.mono (Icc_subset_Icc_right ht.2)
    rw [prabhakarIntegral_def, prabhakarIntegral_def, prabhakarIntegral_def, ← integral_const_mul,
      ← integral_add (integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0 hf_t
          (ρ := α) (ω := -A) (γ := 1))
        ((integrableOn_prabhakarKernel_smul_of_continuousOn hα0 (by linarith) hf_t
          (ρ := α) (μ := α + α) (ω := -A) (γ := 1)).const_mul A)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hy : 0 < t - u := sub_pos.mpr hu.2
    have hid : Real.prabhakarKernel α α (-A) 1 (t - u) +
        A * Real.prabhakarKernel α (α + α) (-A) 1 (t - u) =
        Real.prabhakarKernel α α (-A) 0 (t - u) := by
      rw [Real.prabhakarKernel_def, Real.prabhakarKernel_def, Real.prabhakarKernel_zero_gamma,
        Real.prabhakar_one_gamma, Real.prabhakar_one_gamma,
        show (t - u) ^ (α + α - 1) = (t - u) ^ (α - 1) * (t - u) ^ α by
          rw [← Real.rpow_add hy]; congr 1; ring]
      have hml := Real.mul_mittagLeffler_add_left hα0 α (-A * (t - u) ^ α)
      calc (t - u) ^ (α - 1) * Real.mittagLeffler α α (-A * (t - u) ^ α) +
            A * ((t - u) ^ (α - 1) * (t - u) ^ α *
              Real.mittagLeffler α (α + α) (-A * (t - u) ^ α))
          = (t - u) ^ (α - 1) * (Real.mittagLeffler α α (-A * (t - u) ^ α) -
              (-A * (t - u) ^ α) * Real.mittagLeffler α (α + α) (-A * (t - u) ^ α)) := by ring
        _ = (t - u) ^ (α - 1) / Real.Gamma α := by rw [hml, div_eq_mul_inv]; ring
    simp only [smul_eq_mul]; rw [← hid]; ring

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨min (max t 0) T, ⟨le_min (le_max_right t 0) hT, min_le_right _ _⟩⟩

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (by fun_prop) _

private lemma clampIcc_eq_self {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (clampIcc hT t : ℝ) = t := by
  dsimp [clampIcc]; rw [max_eq_left ht.1, min_eq_left ht.2]

private def seihdrShiftConst {n : ℕ} (p : SEIHDRParams n) (M : Fin n → ℝ) : ℝ :=
  1 + ∑ k : Fin n, (∑ j : Fin n, 2 * p.β k j * M j / p.N k +
    p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k)

private lemma seihdrShiftConst_term_nonneg {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {M : Fin n → ℝ} (hM : ∀ k, 0 ≤ M k) (k : Fin n) :
    0 ≤ ∑ j : Fin n, 2 * p.β k j * M j / p.N k +
      p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k := by
  have hs : 0 ≤ ∑ j : Fin n, 2 * p.β k j * M j / p.N k := Finset.sum_nonneg fun j _ ↦
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hp.hβ_nonneg k j)) (hM j)) (hp.hN_pos k).le
  linarith [hp.hμ₁_pos k, hp.hr_pos k, hp.hδ_pos k, hp.hμ₂_pos k, hp.hM₁_pos k, hp.hM₂_pos k]

private lemma seihdrShiftConst_pos {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {M : Fin n → ℝ} (hM : ∀ k, 0 ≤ M k) :
    0 < seihdrShiftConst p M :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ ↦ seihdrShiftConst_term_nonneg hp hM k)

private lemma le_seihdrShiftConst {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {M : Fin n → ℝ} (hM : ∀ k, 0 ≤ M k) (k : Fin n) :
    ∑ j : Fin n, 2 * p.β k j * M j / p.N k +
      p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k ≤ seihdrShiftConst p M :=
  (Finset.single_le_sum (fun m _ ↦ seihdrShiftConst_term_nonneg hp hM m)
    (Finset.mem_univ k)).trans (by rw [seihdrShiftConst]; linarith)

private def seihdrSimplex {n : ℕ} (M : Fin n → ℝ) : Set (Fin n → Fin 6 → ℝ) :=
  {v | (∀ k c, 0 ≤ v k c) ∧ (∀ k, ∑ c : Fin 6, v k c = M k)}

private lemma isClosed_seihdrSimplex {n : ℕ} (M : Fin n → ℝ) : IsClosed (seihdrSimplex M) := by
  rw [show seihdrSimplex M = (⋂ k, ⋂ c, {v : Fin n → Fin 6 → ℝ | 0 ≤ v k c}) ∩
      (⋂ k, {v : Fin n → Fin 6 → ℝ | ∑ c : Fin 6, v k c = M k}) by ext v; simp [seihdrSimplex]]
  exact IsClosed.inter (isClosed_iInter fun k ↦ isClosed_iInter fun c ↦
    isClosed_le continuous_const ((continuous_apply c).comp (continuous_apply k)))
    (isClosed_iInter fun k ↦ isClosed_eq (by fun_prop) continuous_const)

private lemma le_of_mem_seihdrSimplex {n : ℕ} {M : Fin n → ℝ} {v : Fin n → Fin 6 → ℝ}
    (hv : v ∈ seihdrSimplex M) (k : Fin n) (c : Fin 6) : 0 ≤ v k c ∧ v k c ≤ M k :=
  ⟨hv.1 k c, by linarith [hv.2 k, Finset.single_le_sum (fun d _ ↦ hv.1 k d) (Finset.mem_univ c)]⟩

private def shiftedSeihdrRhs {n : ℕ} (p : SEIHDRParams n) (A t : ℝ)
    (v : Fin n → Fin 6 → ℝ) (k : Fin n) (c : Fin 6) : ℝ :=
  seihdrVecRhs p t v k c + A * v k c

private lemma shiftedSeihdrRhs_nonneg {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {M : Fin n → ℝ} (hM : ∀ k, 0 ≤ M k) {A : ℝ} (hA_pos : 0 < A)
    (hA_ge : ∀ k, ∑ j : Fin n, 2 * p.β k j * M j / p.N k +
      p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k ≤ A)
    {t : ℝ} (ht : 0 ≤ t) {v : Fin n → Fin 6 → ℝ} (hv : v ∈ seihdrSimplex M)
    (k : Fin n) (c : Fin 6) :
    0 ≤ shiftedSeihdrRhs p A t v k c := by
  have hv_le := le_of_mem_seihdrSimplex hv
  have hkA := hA_ge k
  have hμ₁ := (hp.hμ₁_pos k).le; have hr := (hp.hr_pos k).le; have hδ := (hp.hδ_pos k).le
  have hμ₂ := (hp.hμ₂_pos k).le; have hM₁ := (hp.hM₁_pos k).le; have hM₂ := (hp.hM₂_pos k).le
  have hsum_nn : 0 ≤ ∑ j : Fin n, 2 * p.β k j * M j / p.N k :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (hp.hβ_nonneg k j)) (hM j)) (hp.hN_pos k).le
  have hfoi_nn : 0 ≤ ∑ j : Fin n, p.β k j * (v k 0 * v j 2 / p.N k + v k 0 * v j 1 / p.N k) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.hβ_nonneg k j) (add_nonneg
      (div_nonneg (mul_nonneg (hv_le k 0).1 (hv_le j 2).1) (hp.hN_pos k).le)
      (div_nonneg (mul_nonneg (hv_le k 0).1 (hv_le j 1).1) (hp.hN_pos k).le))
  have hfoi_le : ∑ j : Fin n, p.β k j * (v k 0 * v j 2 / p.N k + v k 0 * v j 1 / p.N k) ≤
      (∑ j : Fin n, 2 * p.β k j * M j / p.N k) * v k 0 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show v j 2 + v j 1 ≤ 2 * M j by linarith [(hv_le j 2).2, (hv_le j 1).2])
      (hp.hN_pos k).le) (hv_le k 0).1
    exact (mul_le_mul_of_nonneg_left hj (hp.hβ_nonneg k j)).trans_eq' (by ring) |>.trans_eq
      (by ring)
  dsimp only [shiftedSeihdrRhs]; fin_cases c
  · change 0 ≤ seihdrVecRhs p t v k 0 + A * v k 0; simp only [seihdrVecRhs_apply_0]
    linarith [mul_nonneg (by linarith : 0 ≤ A - ∑ j, 2 * p.β k j * M j / p.N k) (hv_le k 0).1]
  · change 0 ≤ seihdrVecRhs p t v k 1 + A * v k 1; simp only [seihdrVecRhs_apply_1]
    linarith [mul_nonneg (by linarith : 0 ≤ A - p.μ₁ k - p.r k) (hv_le k 1).1]
  · change 0 ≤ seihdrVecRhs p t v k 2 + A * v k 2; simp only [seihdrVecRhs_apply_2]
    linarith [mul_nonneg hr (hv_le k 1).1,
      mul_nonneg (by linarith : 0 ≤ A - p.δ k - p.μ₂ k) (hv_le k 2).1]
  · change 0 ≤ seihdrVecRhs p t v k 3 + A * v k 3; simp only [seihdrVecRhs_apply_3]
    have hlam := (le_abs_self _).trans (hp.hlam_bound k t ht)
    have hκ := (le_abs_self _).trans (hp.hκ_bound k t ht)
    linarith [mul_nonneg hδ (hv_le k 2).1,
      mul_nonneg (by linarith : 0 ≤ A - p.lam k t - p.κ k t) (hv_le k 3).1]
  · change 0 ≤ seihdrVecRhs p t v k 4 + A * v k 4; simp only [seihdrVecRhs_apply_4]
    exact add_nonneg (mul_nonneg (hp.hlam_nonneg k t ht) (hv_le k 3).1)
      (mul_nonneg hA_pos.le (hv_le k 4).1)
  · change 0 ≤ seihdrVecRhs p t v k 5 + A * v k 5; simp only [seihdrVecRhs_apply_5]
    linarith [mul_nonneg hμ₁ (hv_le k 1).1, mul_nonneg hμ₂ (hv_le k 2).1,
      mul_nonneg (hp.hκ_nonneg k t ht) (hv_le k 3).1, mul_nonneg hA_pos.le (hv_le k 5).1]

private lemma shiftedSeihdrRhs_sum {n : ℕ} (p : SEIHDRParams n) {M : Fin n → ℝ} (A t : ℝ)
    {v : Fin n → Fin 6 → ℝ} (hv : v ∈ seihdrSimplex M) (k : Fin n) :
    ∑ c : Fin 6, shiftedSeihdrRhs p A t v k c = A * M k := by
  simp only [shiftedSeihdrRhs, Finset.sum_add_distrib, sum_seihdrVecRhs_eq_zero, zero_add,
    ← Finset.mul_sum, hv.2 k]

private lemma shiftedSeihdrRhs_lip {n : ℕ} {p : SEIHDRParams n} (hp : IsValidSEIHDRParams p)
    {M : Fin n → ℝ} (hM : ∀ k, 0 ≤ M k) {A : ℝ} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t)
    {u v : Fin n → Fin 6 → ℝ} (hu : u ∈ seihdrSimplex M) (hv : v ∈ seihdrSimplex M) :
    ‖shiftedSeihdrRhs p A t u - shiftedSeihdrRhs p A t v‖ ≤
      ((seihdrBoxLip p M : ℝ) + A) * ‖u - v‖ := by
  have hlip := (lipschitzOnWith_seihdrVecRhs_box hp M hM ht).dist_le_mul u
    (le_of_mem_seihdrSimplex hu) v (le_of_mem_seihdrSimplex hv)
  rw [dist_eq_norm, dist_eq_norm] at hlip
  rw [show shiftedSeihdrRhs p A t u - shiftedSeihdrRhs p A t v =
      (seihdrVecRhs p t u - seihdrVecRhs p t v) + A • (u - v) by
    ext k c; simp [shiftedSeihdrRhs]; ring, add_mul]
  rw [← show ‖A • (u - v)‖ = A * ‖u - v‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA]]
  exact (norm_add_le _ _).trans (add_le_add hlip le_rfl)

private lemma continuousOn_shiftedSeihdrRhs {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) (A : ℝ) {I : Set ℝ} {u : ℝ → Fin n → Fin 6 → ℝ}
    (hu : ContinuousOn u I) :
    ContinuousOn (fun s ↦ shiftedSeihdrRhs p A s (u s)) I :=
  (continuousOn_seihdrVecRhs_comp hp hu).add (hu.const_smul A)

private lemma continuousOn_shiftedSeihdrRhs_clamp {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {T : ℝ} (hT : 0 ≤ T) (A : ℝ)
    (u : C(Icc (0 : ℝ) T, Fin n → Fin 6 → ℝ)) (k : Fin n) (c : Fin 6) :
    ContinuousOn (fun s ↦ shiftedSeihdrRhs p A s (u (clampIcc hT s)) k c) (Icc 0 T) :=
  (continuousOn_pi.mp ((continuousOn_pi.mp (continuousOn_shiftedSeihdrRhs hp A
    (u.continuous.comp (continuous_clampIcc hT)).continuousOn)) k)) c

private def prabhakarSeihdrOp {n : ℕ} (p : SEIHDRParams n) (hp : IsValidSEIHDRParams p)
    {T : ℝ} (hT : 0 ≤ T) (v₀ : Fin n → Fin 6 → ℝ) (A : ℝ)
    (u : C(Icc (0 : ℝ) T, Fin n → Fin 6 → ℝ)) :
    C(Icc (0 : ℝ) T, Fin n → Fin 6 → ℝ) :=
  ⟨fun t k c ↦ Real.mittagLefflerOne p.α (-A * (t : ℝ) ^ p.α) * v₀ k c +
      prabhakarIntegral p.α p.α (-A) 1 0
        (fun s ↦ shiftedSeihdrRhs p A s (u (clampIcc hT s)) k c) t,
    continuous_pi fun k ↦ continuous_pi fun c ↦
      (((Real.contDiff_mittagLefflerOne hp.hα_pos).continuous.comp
        (continuous_const.mul ((Real.continuous_rpow_const hp.hα_pos.le).comp
          continuous_subtype_val))).mul continuous_const).add
        ((continuousOn_prabhakarIntegral hp.hα_pos hp.hα_pos hT
          (continuousOn_shiftedSeihdrRhs_clamp hp hT A u k c)).comp_continuous
          continuous_subtype_val fun t ↦ t.2)⟩

private lemma prabhakarSeihdrOp_apply {n : ℕ} (p : SEIHDRParams n) (hp : IsValidSEIHDRParams p)
    {T : ℝ} (hT : 0 ≤ T) (v₀ : Fin n → Fin 6 → ℝ) (A : ℝ)
    (u : C(Icc (0 : ℝ) T, Fin n → Fin 6 → ℝ)) (t : Icc (0 : ℝ) T) (k : Fin n) (c : Fin 6) :
    prabhakarSeihdrOp p hp hT v₀ A u t k c =
      Real.mittagLefflerOne p.α (-A * (t : ℝ) ^ p.α) * v₀ k c +
        prabhakarIntegral p.α p.α (-A) 1 0
          (fun s ↦ shiftedSeihdrRhs p A s (u (clampIcc hT s)) k c) t :=
  rfl

private lemma prabhakarSeihdrOp_mapsTo {n : ℕ} (p : SEIHDRParams n) (hp : IsValidSEIHDRParams p)
    {T : ℝ} (hT : 0 ≤ T) {M : Fin n → ℝ} (hM : ∀ k, 0 ≤ M k) {v₀ : Fin n → Fin 6 → ℝ}
    (hv₀ : v₀ ∈ seihdrSimplex M) {A : ℝ} (hA_pos : 0 < A)
    (hA_ge : ∀ k, ∑ j : Fin n, 2 * p.β k j * M j / p.N k +
      p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k ≤ A) :
    MapsTo (prabhakarSeihdrOp p hp hT v₀ A)
      {u | ∀ t, u t ∈ seihdrSimplex M} {u | ∀ t, u t ∈ seihdrSimplex M} := by
  intro u hu t
  refine ⟨fun k c ↦ ?_, fun k ↦ ?_⟩
  · rw [prabhakarSeihdrOp_apply, prabhakarIntegral_def]
    refine add_nonneg (mul_nonneg ?_ (hv₀.1 k c))
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
    · rw [Real.mittagLefflerOne_def, show -A * (t : ℝ) ^ p.α = -(A * (t : ℝ) ^ p.α) by ring]
      exact (Real.mittagLeffler_neg_pos hp.hα_pos hp.hα_le hp.hα_le
        (mul_nonneg hA_pos.le (Real.rpow_nonneg t.2.1 _))).le
    · rw [smul_eq_mul]
      exact mul_nonneg (prabhakarKernel_self_nonneg hp.hα_pos hp.hα_le hA_pos.le
        (sub_pos.mpr hs.2)) (shiftedSeihdrRhs_nonneg hp hM hA_pos hA_ge hs.1.le (hu _) k c)
  · simp only [prabhakarSeihdrOp_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hv₀.2 k]
    have hsum_int : ∑ c : Fin 6, prabhakarIntegral p.α p.α (-A) 1 0
        (fun s ↦ shiftedSeihdrRhs p A s (u (clampIcc hT s)) k c) t =
        (A * M k) * prabhakarIntegral p.α p.α (-A) 1 0 (fun _ ↦ (1 : ℝ)) t := by
      simp only [prabhakarIntegral_def]
      rw [← integral_finsetSum _ fun c _ ↦ integrableOn_prabhakarKernel_smul_of_continuousOn
        hp.hα_pos hp.hα_pos
        ((continuousOn_shiftedSeihdrRhs_clamp hp hT A u k c).mono (Icc_subset_Icc_right t.2.2))]
      simp only [smul_eq_mul]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [← Finset.mul_sum, shiftedSeihdrRhs_sum p A s (hu _) k]; ring
    rw [hsum_int, mul_right_comm A (M k), ← add_mul,
      mittagLefflerOne_add_prabhakarIntegral_one hp.hα_pos t.2.1, one_mul]

private lemma prabhakarSeihdrOp_iterate_norm_le {n : ℕ} (p : SEIHDRParams n)
    (hp : IsValidSEIHDRParams p) {T : ℝ} (hT : 0 ≤ T)
    [CompactSpace (Icc (0 : ℝ) T)] {M : Fin n → ℝ} (hM : ∀ k, 0 ≤ M k)
    {v₀ : Fin n → Fin 6 → ℝ} (hv₀ : v₀ ∈ seihdrSimplex M) {A : ℝ} (hA_pos : 0 < A)
    (hA_ge : ∀ k, ∑ j : Fin n, 2 * p.β k j * M j / p.N k +
      p.μ₁ k + p.r k + p.δ k + p.μ₂ k + p.M₁ k + p.M₂ k ≤ A)
    (m : ℕ) {u v : C(Icc (0 : ℝ) T, Fin n → Fin 6 → ℝ)}
    (hu : ∀ s, u s ∈ seihdrSimplex M) (hv : ∀ s, v s ∈ seihdrSimplex M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let 𝒯 := prabhakarSeihdrOp p hp hT v₀ A
    let L_g := (seihdrBoxLip p M : ℝ) + A
    ‖(𝒯^[m] u) ⟨t, ht⟩ - (𝒯^[m] v) ⟨t, ht⟩‖ ≤
      dist u v * L_g ^ m / Real.Gamma ((m : ℝ) * p.α + 1) * t ^ ((m : ℝ) * p.α) := by
  dsimp only; have hα := hp.hα_pos
  set 𝒯 := prabhakarSeihdrOp p hp hT v₀ A; set L_g : ℝ := (seihdrBoxLip p M : ℝ) + A
  have hL_g_nn : 0 ≤ L_g := add_nonneg (seihdrBoxLip p M).2 hA_pos.le
  have hmaps := prabhakarSeihdrOp_mapsTo p hp hT hM hv₀ hA_pos hA_ge
  induction m generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, pow_zero, zero_mul, zero_add,
      Real.Gamma_one, div_one, Real.rpow_zero, mul_one, ← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Icc (0 : ℝ) T)
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set um := 𝒯^[m] u; set vm := 𝒯^[m] v
    have hum := hmaps.iterate m hu; have hvm := hmaps.iterate m hv
    have hGα := Real.Gamma_pos_of_pos hα
    have hGm : 0 < Real.Gamma ((m : ℝ) * p.α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG1 : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) * p.α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hrhs_nn : 0 ≤ dist u v * L_g ^ (m + 1) / Real.Gamma (((m + 1 : ℕ) : ℝ) * p.α + 1) *
        t ^ (((m + 1 : ℕ) : ℝ) * p.α) :=
      mul_nonneg (div_nonneg (mul_nonneg dist_nonneg (pow_nonneg hL_g_nn _)) hG1.le)
        (Real.rpow_nonneg ht.1 _)
    rw [pi_norm_le_iff_of_nonneg hrhs_nn]; intro k; rw [pi_norm_le_iff_of_nonneg hrhs_nn]; intro c
    have hg_u := continuousOn_shiftedSeihdrRhs_clamp hp hT A um k c
    have hg_v := continuousOn_shiftedSeihdrRhs_clamp hp hT A vm k c
    have hdiff_kc : (𝒯 um) ⟨t, ht⟩ k c - (𝒯 vm) ⟨t, ht⟩ k c =
        prabhakarIntegral p.α p.α (-A) 1 0
          (fun s ↦ shiftedSeihdrRhs p A s (um (clampIcc hT s)) k c -
            shiftedSeihdrRhs p A s (vm (clampIcc hT s)) k c) t := by
      simp only [𝒯, prabhakarSeihdrOp_apply, add_sub_add_left_eq_sub, ← prabhakarIntegral_sub
        (integrableOn_prabhakarKernel_smul_of_continuousOn hα hα
          (hg_u.mono (Icc_subset_Icc_right ht.2)) (ρ := p.α) (ω := -A) (γ := 1))
        (integrableOn_prabhakarKernel_smul_of_continuousOn hα hα
          (hg_v.mono (Icc_subset_Icc_right ht.2)) (ρ := p.α) (ω := -A) (γ := 1))]; rfl
    change |(𝒯 um) ⟨t, ht⟩ k c - (𝒯 vm) ⟨t, ht⟩ k c| ≤ _; rw [hdiff_kc]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [prabhakarIntegral_same, abs_zero]; exact hrhs_nn
    · set C : ℝ := dist u v * L_g ^ (m + 1) / Real.Gamma ((m : ℝ) * p.α + 1)
      have hint_lhs := integrableOn_prabhakarKernel_smul_of_continuousOn hα hα
        ((hg_u.sub hg_v).mono (Icc_subset_Icc_right ht.2)) (ρ := p.α) (ω := -A) (γ := 1)
      have hint_rhs : IntegrableOn
          (fun s ↦ ((t - s) ^ (p.α - 1) / Real.Gamma p.α) * (C * s ^ ((m : ℝ) * p.α)))
          (Ioo 0 t) := by
        simpa [smul_eq_mul] using (riemannLiouvilleIntegrable_iff).mp
          ((continuous_const.mul (Real.continuous_rpow_const (by positivity))).continuousOn
            |>.riemannLiouvilleIntegrable hα)
      have hle_int : |prabhakarIntegral p.α p.α (-A) 1 0
          (fun s ↦ shiftedSeihdrRhs p A s (um (clampIcc hT s)) k c -
            shiftedSeihdrRhs p A s (vm (clampIcc hT s)) k c) t| ≤
          C * riemannLiouvilleIntegral p.α 0 (fun s ↦ (s - 0) ^ ((m : ℝ) * p.α)) t := by
        rw [prabhakarIntegral_def, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint_lhs.norm
          hint_rhs measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_)
        · have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          let d := shiftedSeihdrRhs p A s (um ⟨s, hs_mem⟩) -
            shiftedSeihdrRhs p A s (vm ⟨s, hs_mem⟩)
          have hc_le : |d k c| ≤ ‖d‖ := (Real.norm_eq_abs _).symm.trans_le
            ((norm_le_pi_norm (d k) c).trans (norm_le_pi_norm d k))
          have hcl : clampIcc hT s = ⟨s, hs_mem⟩ := Subtype.ext (clampIcc_eq_self hT hs_mem)
          dsimp only [Pi.sub_apply]; rw [hcl, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul (abs_prabhakarKernel_self_le hα hp.hα_le hA_pos.le
            (sub_pos.mpr hs.2)) ?_ (abs_nonneg _)
            (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hGα.le)
          calc _ ≤ L_g * ‖um ⟨s, hs_mem⟩ - vm ⟨s, hs_mem⟩‖ := hc_le.trans
                (shiftedSeihdrRhs_lip hp hM hA_pos.le hs.1.le (hum ⟨s, hs_mem⟩) (hvm ⟨s, hs_mem⟩))
            _ ≤ L_g * (dist u v * L_g ^ m / Real.Gamma ((m : ℝ) * p.α + 1) *
                  s ^ ((m : ℝ) * p.α)) := mul_le_mul_of_nonneg_left (ih hs_mem) hL_g_nn
            _ = C * s ^ ((m : ℝ) * p.α) := by dsimp [C]; rw [pow_succ]; ring
        · rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            rw [sub_zero, smul_eq_mul]; ring
      rw [riemannLiouvilleIntegral_sub_rpow hα
        (by linarith [mul_nonneg (Nat.cast_nonneg m) hα.le]) ht_pos, sub_zero] at hle_int
      refine hle_int.trans_eq ?_
      rw [show p.α + (m : ℝ) * p.α + 1 = ((m + 1 : ℕ) : ℝ) * p.α + 1 by push_cast; ring,
        show p.α + (m : ℝ) * p.α = ((m + 1 : ℕ) : ℝ) * p.α by push_cast; ring]
      dsimp [C]; field_simp [hGm.ne']

private lemma prabhakarSeihdrOp_fixedPoint_isVolterraSol {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {T : ℝ} (hT : 0 ≤ T) {x₀ : Fin n → CityState}
    {A : ℝ} {u : C(Icc (0 : ℝ) T, Fin n → Fin 6 → ℝ)}
    (hu_fix : prabhakarSeihdrOp p hp hT (fun k ↦ (x₀ k).toFin6) A u = u) :
    let x : ℝ → Fin n → CityState := fun s k ↦ CityState.ofFin6 (u (clampIcc hT s) k)
    IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ x := by
  dsimp only; have hα := hp.hα_pos
  set v₀ : Fin n → Fin 6 → ℝ := fun k ↦ (x₀ k).toFin6
  set x : ℝ → Fin n → CityState := fun s k ↦ CityState.ofFin6 (u (clampIcc hT s) k)
  have hx_toFin6 : ∀ s k, (x s k).toFin6 = u (clampIcc hT s) k := fun _ _ ↦
    CityState.toFin6_ofFin6 _
  have hu_clamp_cont : ContinuousOn (fun s ↦ u (clampIcc hT s)) (Icc 0 T) :=
    (u.continuous.comp (continuous_clampIcc hT)).continuousOn
  have hx_cont : ContinuousOn (fun s k ↦ (x s k).toFin6) (Icc 0 T) := by
    rwa [show (fun s k ↦ (x s k).toFin6) = fun s ↦ u (clampIcc hT s) by ext s k c; rw [hx_toFin6]]
  have hu_val : ∀ k c {s} (hs : s ∈ Icc 0 T),
      u (clampIcc hT s) k c = Real.mittagLefflerOne p.α (-A * s ^ p.α) * v₀ k c +
        prabhakarIntegral p.α p.α (-A) 1 0
          (fun r ↦ shiftedSeihdrRhs p A r (u (clampIcc hT r)) k c) s := fun k c {s} hs ↦ by
    rw [show clampIcc hT s = ⟨s, hs⟩ from Subtype.ext (clampIcc_eq_self hT hs),
      congrArg (fun w : C(Icc (0 : ℝ) T, Fin n → Fin 6 → ℝ) ↦ w ⟨s, hs⟩ k c) hu_fix.symm,
      prabhakarSeihdrOp_apply]
  have hx_init : x 0 = x₀ := by
    rw [← fun_toFin6_eq_iff]; ext k c
    rw [hx_toFin6, hu_val k c ⟨le_rfl, hT⟩, Real.zero_rpow hα.ne', mul_zero,
      Real.mittagLefflerOne_zero, one_mul, prabhakarIntegral_same, add_zero]
  refine isSEIHDRVolterraSolOn_iff.mpr ⟨hx_cont, hx_init, fun t ht _ ↦ ?_⟩
  have hF_int : RiemannLiouvilleIntegrable p.α 0
      (fun s ↦ seihdrVecRhs p s (fun j ↦ (x s j).toFin6)) t :=
    (continuousOn_seihdrVecRhs_comp hp
      (hx_cont.mono (Icc_subset_Icc_right ht.2))).riemannLiouvilleIntegrable hα
  ext k c
  have hcongr_rhs : riemannLiouvilleIntegral p.α 0
      (fun s ↦ seihdrVecRhs p s (fun j ↦ (x s j).toFin6) k c) t =
      riemannLiouvilleIntegral p.α 0 (fun s ↦ seihdrVecRhs p s (u (clampIcc hT s)) k c) t :=
    riemannLiouvilleIntegral_congr fun s _ ↦ by
      congr 1; ext j d; exact congrArg (fun f : Fin 6 → ℝ ↦ f d) (hx_toFin6 s j)
  dsimp only [Pi.add_apply]
  rw [hx_toFin6, coordProj_riemannLiouvilleIntegral hF_int k c, hcongr_rhs]
  have hu_eq := hu_val k c ht
  have hg_cont := continuousOn_shiftedSeihdrRhs_clamp hp hT A u k c
  have hml_cont : ContinuousOn (fun s ↦ Real.mittagLefflerOne p.α (-A * s ^ p.α) * v₀ k c)
      (Icc 0 t) := (((Real.contDiff_mittagLefflerOne hα).continuous.comp
    (continuous_const.mul (Real.continuous_rpow_const hα.le))).mul continuous_const).continuousOn
  have hprab_cont := continuousOn_prabhakarIntegral (ω := -A) (γ := 1) hα hα ht.1
    (hg_cont.mono (Icc_subset_Icc_right ht.2))
  have hcongr_u : riemannLiouvilleIntegral p.α 0 (fun s ↦ A * u (clampIcc hT s) k c) t =
      (1 - Real.mittagLefflerOne p.α (-A * t ^ p.α)) * v₀ k c +
      A * riemannLiouvilleIntegral p.α 0 (prabhakarIntegral p.α p.α (-A) 1 0
        (fun s ↦ shiftedSeihdrRhs p A s (u (clampIcc hT s)) k c)) t := by
    have h1 : riemannLiouvilleIntegral p.α 0 (fun s ↦ A * u (clampIcc hT s) k c) t =
        A * riemannLiouvilleIntegral p.α 0
          ((fun s ↦ Real.mittagLefflerOne p.α (-A * s ^ p.α) * v₀ k c) +
            prabhakarIntegral p.α p.α (-A) 1 0
              (fun r ↦ shiftedSeihdrRhs p A r (u (clampIcc hT r)) k c)) t := by
      rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
      exact riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [hu_val k c ⟨hs.1.le, hs.2.le.trans ht.2⟩]; rfl
    have hconst_v : riemannLiouvilleIntegral p.α 0
        (fun s ↦ Real.mittagLefflerOne p.α (-A * s ^ p.α) * v₀ k c) t =
        v₀ k c * riemannLiouvilleIntegral p.α 0 (fun s ↦ Real.mittagLefflerOne p.α (-A * s ^ p.α))
          t := by
      rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by simp [mul_comm]
    rw [h1, riemannLiouvilleIntegral_add (hml_cont.riemannLiouvilleIntegrable hα)
      (hprab_cont.riemannLiouvilleIntegrable hα), hconst_v, mul_add, ← mul_assoc,
      mul_right_comm A (v₀ k c), mul_riemannLiouvilleIntegral_mittagLefflerOne hα ht.1]
  have hid2 := prabhakarIntegral_add_mul_rl hα hg_cont ht (A := A)
  have hsplit_g : riemannLiouvilleIntegral p.α 0
      (fun s ↦ shiftedSeihdrRhs p A s (u (clampIcc hT s)) k c) t =
      riemannLiouvilleIntegral p.α 0 (fun s ↦ seihdrVecRhs p s (u (clampIcc hT s)) k c) t +
        riemannLiouvilleIntegral p.α 0 (fun s ↦ A * u (clampIcc hT s) k c) t :=
    riemannLiouvilleIntegral_add ((((continuousOn_pi.mp ((continuousOn_pi.mp
      (continuousOn_seihdrVecRhs_comp hp hu_clamp_cont)) k)) c).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα)
      (((continuousOn_const (c := A)).mul (((continuousOn_pi.mp
        ((continuousOn_pi.mp hu_clamp_cont) k)) c).mono
        (Icc_subset_Icc_right ht.2))).riemannLiouvilleIntegrable hα)
  change u (clampIcc hT t) k c = v₀ k c + _; linarith

private lemma exists_nonneg_seihdrVolterraSolOn_Icc {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {T : ℝ} (hT : 0 ≤ T) {x₀ : Fin n → CityState}
    (hx₀ : ∀ k, (x₀ k).Nonneg) :
    ∃ x : ℝ → Fin n → CityState, IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ x ∧
      ∀ t ∈ Icc 0 T, ∀ k, (x t k).Nonneg := by
  have hα := hp.hα_pos
  let M : Fin n → ℝ := fun k ↦ (x₀ k).total
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ by
    rcases (CityState.nonneg_iff (x₀ k)).mp (hx₀ k) with ⟨_, _, _, _, _, _⟩
    dsimp [M]; rw [CityState.total_def]; linarith
  let v₀ : Fin n → Fin 6 → ℝ := fun k ↦ (x₀ k).toFin6
  have hv₀_mem : v₀ ∈ seihdrSimplex M := ⟨fun k c ↦ by
    rcases (CityState.nonneg_iff (x₀ k)).mp (hx₀ k) with ⟨_, _, _, _, _, _⟩
    fin_cases c <;> assumption,
    fun k ↦ by dsimp [v₀, M]; rw [Fin.sum_univ_six, CityState.total_def]; rfl⟩
  let A := seihdrShiftConst p M; have hA_pos : 0 < A := seihdrShiftConst_pos hp hM_nn
  let I := Icc (0 : ℝ) T
  have _ : Nonempty I := ⟨⟨0, le_rfl, hT⟩⟩
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let 𝒯 := prabhakarSeihdrOp p hp hT v₀ A
  let S_fun : Set C(I, Fin n → Fin 6 → ℝ) := {u | ∀ t, u t ∈ seihdrSimplex M}
  have hS_closed : IsClosed S_fun := by
    rw [show S_fun = ⋂ t : I, {u : C(I, Fin n → Fin 6 → ℝ) | u t ∈ seihdrSimplex M} by
      ext u; simp [S_fun]]
    exact isClosed_iInter fun t ↦ (isClosed_seihdrSimplex M).preimage (continuous_eval_const t)
  have h𝒯_maps :=
    prabhakarSeihdrOp_mapsTo p hp hT hM_nn hv₀_mem hA_pos (le_seihdrShiftConst hp hM_nn)
  let L_g : ℝ := (seihdrBoxLip p M : ℝ) + A
  have hL_g_nn : 0 ≤ L_g := add_nonneg (seihdrBoxLip p M).2 hA_pos.le
  have htend : Tendsto (fun m : ℕ ↦ (L_g * T ^ p.α) ^ m / Real.Gamma (p.α * m + 1)) atTop (𝓝 0) :=
    (Real.hasSum_mittagLeffler hα 1 (L_g * T ^ p.α)).summable.tendsto_atTop_zero
  obtain ⟨m, _, hm_lt⟩ := (eventually_ge_atTop 1 |>.and
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  let κ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hκ : κ < 1 := NNReal.coe_lt_coe.mp (by change (1 / 2 : ℝ) < 1; norm_num)
  have hm_maps : MapsTo (𝒯^[m]) S_fun S_fun := h𝒯_maps.iterate m
  have hcontr : ContractingWith κ (hm_maps.restrict (𝒯^[m]) S_fun S_fun) := by
    refine ⟨hκ, LipschitzWith.of_dist_le_mul fun u v ↦ (ContinuousMap.dist_le
      (mul_nonneg κ.2 dist_nonneg)).mpr fun t ↦ ?_⟩
    have hbd := prabhakarSeihdrOp_iterate_norm_le p hp hT hM_nn hv₀_mem hA_pos
      (le_seihdrShiftConst hp hM_nn) m u.2 v.2 t.2
    have hG : 0 < Real.Gamma ((m : ℝ) * p.α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hterm_eq : (L_g * T ^ p.α) ^ m / Real.Gamma (p.α * m + 1) =
        L_g ^ m / Real.Gamma ((m : ℝ) * p.α + 1) * T ^ ((m : ℝ) * p.α) := by
      rw [mul_pow, ← Real.rpow_natCast (T ^ p.α) m, ← Real.rpow_mul hT, mul_comm p.α (m : ℝ)]; ring
    change ‖(𝒯^[m] u.1) t - (𝒯^[m] v.1) t‖ ≤ (κ : ℝ) * dist u.1 v.1
    exact ((hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.2.1 t.2.2 (by positivity))
      (div_nonneg (mul_nonneg dist_nonneg (pow_nonneg hL_g_nn _)) hG.le))).trans_eq
      (by rw [hterm_eq]; ring)).trans (mul_le_mul_of_nonneg_right hm_lt.le dist_nonneg)
  obtain ⟨u, hu_mem, hu_fix, _⟩ := hcontr.exists_fixedPoint' hS_closed.isComplete hm_maps
    (show ContinuousMap.const I v₀ ∈ S_fun from fun _ ↦ hv₀_mem) (edist_ne_top _ _)
  have h𝒯u : 𝒯 u = u := by
    have hfix' : 𝒯^[m] (𝒯 u) = 𝒯 u := by
      rw [← Function.iterate_succ_apply 𝒯 m u, Function.iterate_succ_apply' 𝒯 m u, hu_fix.eq]
    have hl := hcontr.dist_le_mul ⟨𝒯 u, h𝒯_maps hu_mem⟩ ⟨u, hu_mem⟩
    change dist ((𝒯^[m]) (𝒯 u)) ((𝒯^[m]) u) ≤ (κ : ℝ) * dist (𝒯 u) u at hl
    rw [hfix', hu_fix.eq] at hl
    exact dist_eq_zero.mp (le_antisymm (by
      have : (κ : ℝ) < 1 := hκ; nlinarith [dist_nonneg (x := 𝒯 u) (y := u)]) dist_nonneg)
  refine ⟨fun s k ↦ CityState.ofFin6 (u (clampIcc hT s) k),
    prabhakarSeihdrOp_fixedPoint_isVolterraSol hp hT h𝒯u, fun t ht k ↦ ?_⟩
  have hcl : clampIcc hT t = ⟨t, ht⟩ := Subtype.ext (clampIcc_eq_self hT ht)
  have hnn := (hu_mem ⟨t, ht⟩).1 k
  dsimp only; rw [CityState.nonneg_iff, hcl]
  exact ⟨hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5⟩

private lemma seihdrVolterraSolOn_unique_Icc {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {T : ℝ} (hT : 0 ≤ T) {x₀ : Fin n → CityState}
    {x y : ℝ → Fin n → CityState} (hx : IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ x)
    (hy : IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ y) : EqOn x y (Icc 0 T) := by
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn (isSEIHDRVolterraSolOn_iff.mp hx).1
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn (isSEIHDRVolterraSolOn_iff.mp hy).1
  let R : ℝ := max (max Rx Ry) 0; have hR_nn : 0 ≤ R := le_max_right _ _
  let fExt : ℝ → (Fin n → Fin 6 → ℝ) → (Fin n → Fin 6 → ℝ) :=
    fun t v ↦ seihdrVecRhs p t (clampBall 0 R v)
  have hfExt_lip : ∀ t ∈ Icc 0 T, LipschitzWith (seihdrBoxLip p (fun _ ↦ R) * 2) (fExt t) :=
    fun t ht ↦ LipschitzWith.of_dist_le_mul fun u v ↦
      (((lipschitzOnWith_seihdrVecRhs_closedBall hp hR_nn ht.1).dist_le_mul
        (clampBall 0 R u) (mem_closedBall_clampBall 0 hR_nn u)
        (clampBall 0 R v) (mem_closedBall_clampBall 0 hR_nn v)).trans
        (mul_le_mul_of_nonneg_left ((lipschitzWith_clampBall 0 hR_nn).dist_le_mul u v)
          (seihdrBoxLip p _).2)).trans_eq (by push_cast; ring)
  obtain ⟨_, _, hz_uniq⟩ := existsUnique_globalNonautonomousVolterra_Icc hp.hα_pos hT
    (x₀ := fun k ↦ (x₀ k).toFin6)
    (fun v ↦ continuousOn_seihdrVecRhs_comp hp continuousOn_const) hfExt_lip
  have hlift : ∀ {w : ℝ → Fin n → CityState} {C : ℝ}, C ≤ R →
      IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ w → (∀ t ∈ Icc 0 T, ‖fun k ↦ (w t k).toFin6‖ ≤ C) →
      IsNonautonomousVolterraSolOn p.α 0 (Icc 0 T) Set.univ fExt (fun k ↦ (x₀ k).toFin6)
        (fun t k ↦ (w t k).toFin6) := fun {w} {C} hCR hw hbd ↦ by
    rw [isSEIHDRVolterraSolOn_iff] at hw
    refine ⟨hw.1, by simp [hw.2.1], mapsTo_univ _ _, fun t ht ht0 ↦ ?_⟩
    rw [hw.2.2 t ht ht0]; congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      have hball : (fun k ↦ (w s k).toFin6) ∈ Metric.closedBall (0 : Fin n → Fin 6 → ℝ) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hbd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans hCR
      dsimp only [fExt]; rw [clampBall_eq_self hball]
  intro t ht
  exact (fun_toFin6_eq_iff (x t) (y t)).mp
    ((hz_uniq _ (hlift ((le_max_left Rx Ry).trans (le_max_left _ _)) hx hRx) ht).trans
      (hz_uniq _ (hlift ((le_max_right Rx Ry).trans (le_max_left _ _)) hy hRy) ht).symm)

/-! ### Main Global Well-Posedness Theorems (Theorem 3.1) -/

/-- **Theorem 3.1 (on `[0, T]`)**: global existence, uniqueness, componentwise nonnegativity,
exact population conservation, and uniform boundedness of solutions to the fractional SEIHDR
system on $[0, T]$ for $0 < \alpha \le 1$. -/
theorem existsUnique_seihdrVolterraSolOn_Icc {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {T : ℝ} (hT : 0 ≤ T) {x₀ : Fin n → CityState}
    (hx₀ : ∀ k, (x₀ k).Nonneg) :
    ∃ x : ℝ → Fin n → CityState,
      IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ x ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        (x t k).Nonneg ∧ (x t k).total = (x₀ k).total ∧ (x t k).BoundedBy (x₀ k).total) ∧
      (∀ y : ℝ → Fin n → CityState,
        IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ y → EqOn y x (Icc 0 T)) := by
  obtain ⟨x, hx_sol, hx_nn⟩ := exists_nonneg_seihdrVolterraSolOn_Icc hp hT hx₀
  refine ⟨x, hx_sol, fun t ht k ↦ ?_, fun y hy ↦ seihdrVolterraSolOn_unique_Icc hp hT hy hx_sol⟩
  have htot := total_eq_init_of_isSEIHDRVolterraSolOn hx_sol ht ht.1 k
  exact ⟨hx_nn t ht k, htot, htot ▸ CityState.boundedBy_total_of_nonneg (hx_nn t ht k)⟩

/-- **Theorem 3.1 (on `[0, ∞)`)**: global existence, uniqueness, componentwise nonnegativity,
exact population conservation, and uniform boundedness of solutions to the fractional SEIHDR
system on $[0, \infty)$ for $0 < \alpha \le 1$. -/
theorem existsUnique_seihdrVolterraSolOn_Ici {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {x₀ : Fin n → CityState} (hx₀ : ∀ k, (x₀ k).Nonneg) :
    ∃ x : ℝ → Fin n → CityState,
      IsSEIHDRVolterraSolOn p (Ici 0) x₀ x ∧
      (∀ t ∈ Ici 0, ∀ k,
        (x t k).Nonneg ∧ (x t k).total = (x₀ k).total ∧ (x t k).BoundedBy (x₀ k).total) ∧
      (∀ y : ℝ → Fin n → CityState,
        IsSEIHDRVolterraSolOn p (Ici 0) x₀ y → EqOn y x (Ici 0)) := by
  let sol (T : ℝ) (hT : 0 ≤ T) := Classical.choose (existsUnique_seihdrVolterraSolOn_Icc hp hT hx₀)
  have hsol : ∀ {T : ℝ} (hT : 0 ≤ T), IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ (sol T hT) ∧
      (∀ t ∈ Icc 0 T, ∀ k, (sol T hT t k).Nonneg ∧ (sol T hT t k).total = (x₀ k).total ∧
        (sol T hT t k).BoundedBy (x₀ k).total) ∧
      (∀ y, IsSEIHDRVolterraSolOn p (Icc 0 T) x₀ y → EqOn y (sol T hT) (Icc 0 T)) :=
    fun hT ↦ Classical.choose_spec (existsUnique_seihdrVolterraSolOn_Icc hp hT hx₀)
  let x : ℝ → Fin n → CityState := fun t ↦ sol (max t 0) (le_max_right t 0) t
  have hx_eq : ∀ {T : ℝ} (hT : 0 ≤ T), EqOn x (sol T hT) (Icc 0 T) := fun {T} hT s hs ↦
    ((hsol (le_max_right s 0)).2.2 (sol T hT)
      ((hsol hT).1.mono (Icc_subset_Icc_right (max_le hs.2 hT))) ⟨hs.1, le_max_left s 0⟩).symm
  have hx_cont : ContinuousOn (fun t k ↦ (x t k).toFin6) (Ici 0) := fun t₀ ht₀ ↦ by
    have ht1 : (0 : ℝ) ≤ t₀ + 1 := by linarith [show (0 : ℝ) ≤ t₀ from ht₀]
    have hcont_at : ContinuousWithinAt (fun t k ↦ (sol (t₀ + 1) ht1 t k).toFin6) (Ici 0) t₀ :=
      (continuousWithinAt_inter (Iic_mem_nhds (lt_add_one t₀))).mp (by
        rw [Ici_inter_Iic]
        exact (isSEIHDRVolterraSolOn_iff.mp (hsol ht1).1).1 t₀ ⟨ht₀, by linarith⟩)
    have hmem : Icc (0 : ℝ) (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t₀)))
    exact hcont_at.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun s hs ↦ by
      simp [hx_eq ht1 hs]) (by simp [hx_eq ht1 ⟨ht₀, by linarith⟩])
  have hx_init : x 0 = x₀ := by
    rw [hx_eq le_rfl ⟨le_rfl, le_rfl⟩, (isSEIHDRVolterraSolOn_iff.mp (hsol le_rfl).1).2.1]
  have hx_sol : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x := by
    refine isSEIHDRVolterraSolOn_iff.mpr ⟨hx_cont, hx_init, fun t _ ht0 ↦ ?_⟩
    rw [hx_eq ht0 ⟨ht0, le_rfl⟩,
      (isSEIHDRVolterraSolOn_iff.mp (hsol ht0).1).2.2 t ⟨ht0, le_rfl⟩ ht0]
    congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by rw [hx_eq ht0 ⟨hs.1.le, hs.2.le⟩]
  refine ⟨x, hx_sol, fun t ht k ↦ ?_, fun y hy t ht ↦ ?_⟩
  · rw [hx_eq ht ⟨ht, le_rfl⟩]; exact (hsol ht).2.1 t ⟨ht, le_rfl⟩ k
  · rw [hx_eq ht ⟨ht, le_rfl⟩]; exact (hsol ht).2.2 y (hy.mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩

/-- Specialization of Theorem 3.1 to the paper's nontrivial initial condition
$X_k(0) \ge (\not\equiv) 0$ with $N_k = (x_{0,k}).\mathrm{total}$: the unique solution remains
strictly positive in total population with $N_k(t) = N_k$ and componentwise bound $N_k$. -/
theorem existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial {n : ℕ} {p : SEIHDRParams n}
    (hp : IsValidSEIHDRParams p) {x₀ : Fin n → CityState}
    (hx₀ : ∀ k, (x₀ k).Nonneg ∧ x₀ k ≠ 0) (hN : ∀ k, p.N k = (x₀ k).total) :
    ∃ x : ℝ → Fin n → CityState,
      IsSEIHDRVolterraSolOn p (Ici 0) x₀ x ∧
      (∀ t ∈ Ici 0, ∀ k,
        (x t k).Nonneg ∧ 0 < (x t k).total ∧ (x t k).total = p.N k ∧
          (x t k).BoundedBy (p.N k)) ∧
      (∀ y : ℝ → Fin n → CityState,
        IsSEIHDRVolterraSolOn p (Ici 0) x₀ y → EqOn y x (Ici 0)) := by
  have htot_pos : ∀ k, 0 < (x₀ k).total := fun k ↦ by
    rcases (CityState.nonneg_iff (x₀ k)).mp (hx₀ k).1 with ⟨_, _, _, _, _, _⟩
    rw [CityState.total_def]; by_contra hle; push Not at hle
    exact (hx₀ k).2 (by ext <;> simp <;> linarith)
  obtain ⟨x, hx_sol, hx_bd, hx_uniq⟩ :=
    existsUnique_seihdrVolterraSolOn_Ici hp (fun k ↦ (hx₀ k).1)
  refine ⟨x, hx_sol, fun t ht k ↦ ?_, hx_uniq⟩
  obtain ⟨hnn, htot, hbd⟩ := hx_bd t ht k
  exact ⟨hnn, htot.symm ▸ htot_pos k, htot.trans (hN k).symm, hN k ▸ hbd⟩

/-- Non-vacuity instantiation of Theorem 3.1 on `sampleSEIHDRParams` with nontrivial initial
states $(990, 5, 5, 0, 0, 0)$ in each city. -/
theorem sampleSEIHDR_global_wellPosed :
    let x₀ : Fin 2 → CityState := fun _ ↦ ⟨990, 5, 5, 0, 0, 0⟩
    ∃ x : ℝ → Fin 2 → CityState,
      IsSEIHDRVolterraSolOn sampleSEIHDRParams (Ici 0) x₀ x ∧
      (∀ t ∈ Ici 0, ∀ k,
        (x t k).Nonneg ∧ 0 < (x t k).total ∧ (x t k).total = sampleSEIHDRParams.N k ∧
          (x t k).BoundedBy (sampleSEIHDRParams.N k)) := by
  let x₀ : Fin 2 → CityState := fun _ ↦ ⟨990, 5, 5, 0, 0, 0⟩
  have hx₀ : ∀ k, (x₀ k).Nonneg ∧ x₀ k ≠ 0 := fun _ ↦
    ⟨by simp [x₀], fun h ↦ by have := congrArg CityState.S h; norm_num [x₀] at this⟩
  have hN : ∀ k, sampleSEIHDRParams.N k = (x₀ k).total := fun _ ↦ by
    rw [CityState.total_def]; change (1000 : ℝ) = 990 + 5 + 5 + 0 + 0 + 0; norm_num
  obtain ⟨x, hx_sol, hx_bd, _⟩ :=
    existsUnique_seihdrVolterraSolOn_Ici_of_nontrivial sampleValidSEIHDRParams hx₀ hN
  exact ⟨x, hx_sol, hx_bd⟩

/-! ### Formalization Note Counterexamples -/

/-- Formalization note witness (Section 3.1, eq. (4)): the printed formula
$L_k = \max(L_{1k}, L_{2k}, L_{3k}, L_{4k}, L_{5k})$ is not an $\ell^1$ Lipschitz constant for
$F_k$ on the nonnegative bounded simplex; for $n = 1$ with $\mu_1 = \mu_2 = r = \delta = 1$,
$\lambda = \kappa = M_1 = M_2 = 10$, $X = (0, 0, 0, 1, 0, 0)$, and $Y = 0$,
$L_{\mathrm{paper}} = 20$ whereas $\sum_c |F_0(X)_c - F_0(Y)_c| = 40 > 20 \cdot 1$. -/
theorem not_paper_L_k_lipschitz_formula :
    ∃ (p : SEIHDRParams 1) (X Y : Fin 1 → CityState),
      IsValidSEIHDRParams p ∧
      (X 0).Nonneg ∧ (Y 0).Nonneg ∧
      (X 0).total = p.N 0 ∧ (Y 0).total ≤ p.N 0 ∧
      (let L₁ := 2 * p.β 0 0 * p.N 0 / p.N 0
       let L₂ := L₁ + p.μ₁ 0 + p.r 0
       let L₃ := p.r 0 + p.μ₂ 0 + p.δ 0
       let L₄ := p.M₁ 0 + p.M₂ 0
       let L₅ := p.μ₁ 0 + p.μ₂ 0 + p.M₂ 0
       let L_paper := max L₁ (max L₂ (max L₃ (max L₄ L₅)))
       L_paper * (∑ c : Fin 6, |(X 0).toFin6 c - (Y 0).toFin6 c|) <
         ∑ c : Fin 6, |(seihdrRhs p 0 X 0).toFin6 c - (seihdrRhs p 0 Y 0).toFin6 c|) := by
  let p : SEIHDRParams 1 :=
    { α := 1 / 2, β := Matrix.of fun _ _ ↦ 1, N := fun _ ↦ 1, μ₁ := fun _ ↦ 1,
      μ₂ := fun _ ↦ 1, r := fun _ ↦ 1, δ := fun _ ↦ 1, lam := fun _ _ ↦ 10,
      κ := fun _ _ ↦ 10, M₁ := fun _ ↦ 10, M₂ := fun _ ↦ 10 }
  have hp : IsValidSEIHDRParams p := by
    constructor <;> first | exact fun _ ↦ continuous_const | (intros; norm_num [p])
  let X : Fin 1 → CityState := fun _ ↦ ⟨0, 0, 0, 1, 0, 0⟩
  let Y : Fin 1 → CityState := 0
  refine ⟨p, X, Y, hp, by simp [X], by simp [Y], by simp [X, p, CityState.total_def],
    by simp [Y, p], ?_⟩
  have hsum : ∀ a b : CityState, ∑ c : Fin 6, |a.toFin6 c - b.toFin6 c| =
      |a.S - b.S| + |a.E - b.E| + |a.I - b.I| + |a.H - b.H| + |a.R - b.R| + |a.D - b.D| :=
    fun a b ↦ by rw [Fin.sum_univ_six]; rfl
  rw [hsum, hsum]
  simp only [seihdrRhs_S, seihdrRhs_E, seihdrRhs_I, seihdrRhs_H, seihdrRhs_R, seihdrRhs_D,
    forceOfInfection_def, Fin.sum_univ_one, Matrix.of_apply, p, X, Y, Pi.zero_apply,
    CityState.zero_S, CityState.zero_E, CityState.zero_I, CityState.zero_H,
    CityState.zero_R, CityState.zero_D]
  norm_num

private lemma volterra_two_of_hasDerivAt {y y' y'' : ℝ → ℝ}
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (y'' s) s)
    (hy''_cont : Continuous y'') (hy'0 : y' 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    y t = y 0 + riemannLiouvilleIntegral 2 0 y'' t := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, one_mul, Real.Gamma_one]
  have hrl : riemannLiouvilleIntegral 2 0 y'' t = ∫ s in (0 : ℝ)..t, (t - s) * y'' s := by
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hG2, div_one, smul_eq_mul]
  let g : ℝ → ℝ := fun s ↦ (t - s) * y' s + y s
  have hg_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt g ((t - s) * y'' s) s := fun s _ ↦
    ((((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s)).mul (hy' s)).add
      (hy s)).congr_deriv (by ring)
  rw [hrl, intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (((continuous_const.sub continuous_id).mul hy''_cont).intervalIntegrable 0 t)]
  dsimp only [g]; rw [sub_self, zero_mul, zero_add, sub_zero, hy'0, mul_zero, zero_add]; ring

/-- Necessity of $\alpha \le 1$ in Theorem 3.1 (contrasting Section 4's fitted orders
$\alpha > 1$): at $\alpha = 2$, both the scalar linear equation
$({}^C D_{0^+}^2 y)(t) = -y(t)$, $y(0) = 1$, $y'(0) = 0$ (solved by $y(t) = \cos t$) and a
$1$-city SEIHDR system satisfying every positivity, continuity, and boundedness hypothesis of
`IsValidSEIHDRParams` except $\alpha \le 1$ admit Volterra solutions taking negative values at
$t = \pi$ ($E_0(\pi) = \cos \pi = -1 < 0$). -/
theorem not_nonneg_of_alpha_gt_one :
    IsNonautonomousVolterraSolOn 2 0 (Ici 0) Set.univ (fun _ y ↦ -y) 1 Real.cos ∧
    Real.cos Real.pi < 0 ∧
    ∃ (p : SEIHDRParams 1) (x₀ : Fin 1 → CityState) (x : ℝ → Fin 1 → CityState),
      1 < p.α ∧
      (0 < p.α ∧ (∀ k j, 0 ≤ p.β k j) ∧ (∀ k, 0 < p.N k) ∧ (∀ k, 0 < p.μ₁ k) ∧
        (∀ k, 0 < p.μ₂ k) ∧ (∀ k, 0 < p.r k) ∧ (∀ k, 0 < p.δ k) ∧
        (∀ k, 0 < p.M₁ k) ∧ (∀ k, 0 < p.M₂ k) ∧
        (∀ k, Continuous (p.lam k)) ∧ (∀ k, Continuous (p.κ k)) ∧
        (∀ k t, 0 ≤ t → 0 ≤ p.lam k t) ∧ (∀ k t, 0 ≤ t → 0 ≤ p.κ k t) ∧
        (∀ k t, 0 ≤ t → |p.lam k t| ≤ p.M₁ k) ∧ (∀ k t, 0 ≤ t → |p.κ k t| ≤ p.M₂ k)) ∧
      (∀ k, (x₀ k).Nonneg ∧ x₀ k ≠ 0 ∧ p.N k = (x₀ k).total) ∧
      IsSEIHDRVolterraSolOn p (Ici 0) x₀ x ∧
      (x Real.pi 0).E < 0 := by
  have hcos_sol : IsNonautonomousVolterraSolOn 2 0 (Ici 0) Set.univ (fun _ y ↦ -y) 1 Real.cos :=
    ⟨Real.continuous_cos.continuousOn, Real.cos_zero, mapsTo_univ _ _, fun t _ ht ↦
      volterra_two_of_hasDerivAt Real.hasDerivAt_cos (fun s ↦ (Real.hasDerivAt_sin s).neg)
        Real.continuous_cos.neg (by simp) ht |>.trans (by simp [Real.cos_zero])⟩
  let p : SEIHDRParams 1 :=
    { α := 2, β := Matrix.of fun _ _ ↦ 1, N := fun _ ↦ 1, μ₁ := fun _ ↦ 1 / 2,
      μ₂ := fun _ ↦ 1 / 2, r := fun _ ↦ 1 / 2, δ := fun _ ↦ 1 / 2, lam := fun _ _ ↦ 0,
      κ := fun _ _ ↦ 0, M₁ := fun _ ↦ 1, M₂ := fun _ ↦ 1 }
  let x₀ : Fin 1 → CityState := fun _ ↦ ⟨0, 1, 0, 0, 0, 0⟩
  let e := Real.cos; let i : ℝ → ℝ := fun t ↦ t * Real.sin t / 4
  let h : ℝ → ℝ := fun t ↦ (2 - 2 * Real.cos t - t * Real.sin t) / 8
  let d : ℝ → ℝ := fun t ↦ 1 - e t - i t - h t
  let x : ℝ → Fin 1 → CityState := fun t _ ↦ ⟨0, e t, i t, h t, 0, d t⟩
  let e' : ℝ → ℝ := fun t ↦ -Real.sin t; let e'' : ℝ → ℝ := fun t ↦ -Real.cos t
  let i' : ℝ → ℝ := fun t ↦ (Real.sin t + t * Real.cos t) / 4
  let i'' : ℝ → ℝ := fun t ↦ (2 * Real.cos t - t * Real.sin t) / 4
  let h' : ℝ → ℝ := fun t ↦ (Real.sin t - t * Real.cos t) / 8
  let h'' : ℝ → ℝ := fun t ↦ t * Real.sin t / 8
  let d' : ℝ → ℝ := fun t ↦ -e' t - i' t - h' t; let d'' : ℝ → ℝ := fun t ↦ -e'' t - i'' t - h'' t
  have he1 : ∀ s, HasDerivAt e (e' s) s := Real.hasDerivAt_cos
  have he2 : ∀ s, HasDerivAt e' (e'' s) s := fun s ↦ (Real.hasDerivAt_sin s).neg
  have hi1 : ∀ s, HasDerivAt i (i' s) s := fun s ↦ by
    simpa [i, i'] using ((hasDerivAt_id' s).mul (Real.hasDerivAt_sin s)).div_const 4
  have hi2 : ∀ s, HasDerivAt i' (i'' s) s := fun s ↦ (((Real.hasDerivAt_sin s).add
    ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))).div_const 4).congr_deriv
      (by dsimp [i'']; ring)
  have hh1 : ∀ s, HasDerivAt h (h' s) s := fun s ↦ ((((hasDerivAt_const s 2).sub
    ((Real.hasDerivAt_cos s).const_mul 2)).sub ((hasDerivAt_id' s).mul
      (Real.hasDerivAt_sin s))).div_const 8).congr_deriv (by dsimp [h']; ring)
  have hh2 : ∀ s, HasDerivAt h' (h'' s) s := fun s ↦ (((Real.hasDerivAt_sin s).sub
    ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))).div_const 8).congr_deriv
      (by dsimp [h'']; ring)
  have hd1 : ∀ s, HasDerivAt d (d' s) s := fun s ↦
    ((((hasDerivAt_const s 1).sub (he1 s)).sub (hi1 s)).sub (hh1 s)).congr_deriv
      (by dsimp [d']; ring)
  have hd2 : ∀ s, HasDerivAt d' (d'' s) s := fun s ↦ ((he2 s).neg.sub (hi2 s)).sub (hh2 s)
  let F : ℝ → Fin 1 → Fin 6 → ℝ := fun s ↦ seihdrVecRhs p s (fun j ↦ (x s j).toFin6)
  have hx_fin : ∀ s, (x s 0).toFin6 = ![0, e s, i s, h s, 0, d s] := fun s ↦ by
    ext c; fin_cases c <;> rfl
  have hF0 : (fun s ↦ F s 0 0) = 0 := by ext s; simp [F, seihdrVecRhs_apply_0, hx_fin]
  have hF1 : (fun s ↦ F s 0 1) = e'' := by
    ext s; simp [F, seihdrVecRhs_apply_1, hx_fin, p, e, e'']; ring
  have hF2 : (fun s ↦ F s 0 2) = i'' := by
    ext s; simp [F, seihdrVecRhs_apply_2, hx_fin, p, e, i, i'']; ring
  have hF3 : (fun s ↦ F s 0 3) = h'' := by
    ext s; simp [F, seihdrVecRhs_apply_3, hx_fin, p, i, h'']; ring
  have hF4 : (fun s ↦ F s 0 4) = 0 := by ext s; simp [F, seihdrVecRhs_apply_4, p]
  have hF5 : (fun s ↦ F s 0 5) = d'' := by
    ext s; simp [F, seihdrVecRhs_apply_5, hx_fin, p, e, i, e'', i'', h'', d'']; ring
  have hF_cont : Continuous F := continuous_pi fun k ↦ continuous_pi fun c ↦ by
    rw [Fin.eq_zero k]; fin_cases c
    · change Continuous (fun s ↦ F s 0 0); rw [hF0]; fun_prop
    · change Continuous (fun s ↦ F s 0 1); rw [hF1]; dsimp only [e'']; fun_prop
    · change Continuous (fun s ↦ F s 0 2); rw [hF2]; dsimp only [i'']; fun_prop
    · change Continuous (fun s ↦ F s 0 3); rw [hF3]; dsimp only [h'']; fun_prop
    · change Continuous (fun s ↦ F s 0 4); rw [hF4]; fun_prop
    · change Continuous (fun s ↦ F s 0 5); rw [hF5]; dsimp only [d'', e'', i'', h'']; fun_prop
  have hx_sol : IsSEIHDRVolterraSolOn p (Ici 0) x₀ x := by
    rw [isSEIHDRVolterraSolOn_iff]
    refine ⟨(continuous_pi fun k ↦ by
        rw [Fin.eq_zero k]; simp_rw [hx_fin]
        exact continuous_pi fun c ↦ by
          fin_cases c <;> dsimp [e, i, h, d] <;> fun_prop).continuousOn,
      by funext k; rw [Fin.eq_zero k]; ext <;> simp [x, x₀, e, i, h, d], fun t _ ht ↦ ?_⟩
    have hF_int : RiemannLiouvilleIntegrable 2 0 F t :=
      hF_cont.continuousOn.riemannLiouvilleIntegrable (by norm_num : (0 : ℝ) < 2)
    ext k c; rw [Fin.eq_zero k, Pi.add_apply, Pi.add_apply, show p.α = 2 from rfl,
      coordProj_riemannLiouvilleIntegral hF_int 0 c]
    fin_cases c
    · change 0 = 0 + riemannLiouvilleIntegral 2 0 (fun s ↦ F s 0 0) t
      rw [hF0, riemannLiouvilleIntegral_zero, add_zero]
    · change e t = 1 + riemannLiouvilleIntegral 2 0 (fun s ↦ F s 0 1) t; rw [hF1]
      simpa [e] using volterra_two_of_hasDerivAt he1 he2 Real.continuous_cos.neg (by simp [e']) ht
    · change i t = 0 + riemannLiouvilleIntegral 2 0 (fun s ↦ F s 0 2) t; rw [hF2]
      simpa [i] using volterra_two_of_hasDerivAt hi1 hi2
        (by dsimp [i'']; fun_prop) (by simp [i']) ht
    · change h t = 0 + riemannLiouvilleIntegral 2 0 (fun s ↦ F s 0 3) t; rw [hF3]
      simpa [h] using volterra_two_of_hasDerivAt hh1 hh2
        (by dsimp [h'']; fun_prop) (by simp [h']) ht
    · change 0 = 0 + riemannLiouvilleIntegral 2 0 (fun s ↦ F s 0 4) t
      rw [hF4, riemannLiouvilleIntegral_zero, add_zero]
    · change d t = 0 + riemannLiouvilleIntegral 2 0 (fun s ↦ F s 0 5) t; rw [hF5]
      simpa [d, e, i, h] using volterra_two_of_hasDerivAt hd1 hd2
        (by dsimp [d'', e'', i'', h'']; fun_prop) (by simp [d', e', i', h']) ht
  refine ⟨hcos_sol, by rw [Real.cos_pi]; norm_num, p, x₀, x, by norm_num [p], ?_, fun k ↦
    ⟨by simp [x₀], fun hc ↦ by have := congrArg CityState.E hc; norm_num [x₀] at this,
      by simp [p, x₀, CityState.total_def]⟩, hx_sol, by simp [x, e, Real.cos_pi]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact fun _ ↦ continuous_const | (intros; norm_num [p])

end

end Papers.arxiv_2004_12308

end
