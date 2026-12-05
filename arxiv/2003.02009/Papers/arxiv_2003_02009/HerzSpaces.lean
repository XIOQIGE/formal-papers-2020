module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, "Boundedness
   of weighted multilinear $p$-adic Hardy operator on Herz type spaces", arXiv:2003.02009 (v1),
   https://arxiv.org/abs/2003.02009. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HerzSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2003_02009.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Homogeneous $p$-Adic Herz and Morrey-Herz Spaces

This module formalizes the homogeneous $p$-adic Herz spaces $\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$
and homogeneous $p$-adic Morrey-Herz spaces $M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)$
for `arXiv:2003.02009v1`:

1. **Topological clopenness of $p$-adic balls and spheres and $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n
   \setminus \{0\})$ characterization**:
   Balls $B_\gamma(\mathbf{a})$ and spheres $S_\gamma(\mathbf{a})$ in $\mathbb{Q}_p^n$ are both
   compact and open, so a measurable function belongs to $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n
   \setminus \{0\})$ ($0 < q < \infty$) if and only if its restriction to every sphere $S_k$
   ($k \in \mathbb{Z}$) lies in $L^q(S_k)$.
2. **Extended $p$-adic Herz and Morrey-Herz quasi-seminorms (`padicHomHerzENorm`,
   `padicMorreyHerzENorm`)**:
   Defined in $\mathbb{R}_{\ge 0}^\infty$ for all $\alpha, r, q, \lambda \in \mathbb{R}$, with
   $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{0\})$ membership predicates (`MemPadicHomHerz`,
   `MemPadicMorreyHerz`), Minkowski triangle inequalities ($1 \le r, q$), quasi-triangle
   inequalities, a.e.-vanishing characterization ($n \ge 1$), and Banach completeness.
3. **Coincidence identities**:
   Exact identities $\dot{K}^{\alpha/q, q}_q(\mathbb{Q}_p^n) = L^q(|\mathbf{x}|_p^\alpha)$,
   $\dot{K}^{0, q}_q(\mathbb{Q}_p^n) = L^q(\mathbb{Q}_p^n)$ ($n \ge 1$), and
   $M\dot{K}^{\alpha, 0}_{r, q}(\mathbb{Q}_p^n) = \dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$.
4. **Banach spaces `PadicHomHerzSpace` and `PadicMorreyHerzSpace`**:
   Quotient spaces of `padicVecHaar`-a.e. equivalence classes equipped with `NormedAddCommGroup`,
   `NormedSpace ℝ`, and `CompleteSpace` instances for $1 \le r, q$ and $n \ge 1$.

## Source correspondence

* `main.tex` (Section 1, lines 83–91):
  - Definition 1.1: `padicHomHerzENorm`, `MemPadicHomHerz`, `PadicHomHerzSpace`
  - Definition 1.2: `padicMorreyHerzENorm`, `MemPadicMorreyHerz`,
    `PadicMorreyHerzSpace`
  - Coincidences (lines 88 & 91): `padicHomHerzENorm_diag_eq_lintegral`,
    `padicHomHerzENorm_zero_diag_eq_eLpNorm`, `padicMorreyHerzENorm_zero_lam_eq_padicHomHerzENorm`

## Formalization Notes

* In Definition 1.1 (`main.tex` lines 85–86), the outer exponent was printed as $1/q$ instead of
  $1/r$ and the ambient class as $L^q(\mathbb{Q}_p^n)$ instead of
  $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{0\})$; in Definition 1.2 (line 89),
  the inner sum was printed over $\mathbb{Z}$ instead of $\{k \in \mathbb{Z} : k \le k_0\}$. Both
  definitions are formalized here in their standard mathematical form matching the proofs of
  Sections 2–3; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section ClopenBallsAndLocalLp

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

private lemma normalizedAbsoluteValue_coe_real (y : ℚ_[p]) :
    (TauCeti.normalizedAbsoluteValue ℚ_[p] y : ℝ) = ‖y‖ := by
  have h : ((TauCeti.normalizedAbsoluteValue ℚ_[p] y : ℚ≥0) : ℝ≥0) = ‖y‖₊ :=
    Padic.normalizedAbsoluteValue_eq_nnnorm p y
  exact (congrArg NNReal.toReal h).trans (coe_nnNorm y)

/-- Centered $p$-adic balls $B_\gamma$ ($\gamma \in \mathbb{Z}$) are compact. -/
theorem isCompact_padicOriginBall (γ : ℤ) : IsCompact (padicOriginBall p n γ) := by
  rw [padicOriginBall_eq_univ_pi]
  refine isCompact_univ_pi fun _ ↦ ?_
  have hclosed :
      TauCeti.valuationBall ℚ_[p] (-γ) = Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ γ) := by
    ext y
    simp only [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
      Padic.natCard_residueField, neg_neg, Metric.mem_closedBall, dist_zero_right]
    rw [← NNRat.cast_le (K := ℝ), normalizedAbsoluteValue_coe_real p y]
    push_cast
    rfl
  rw [hclosed]
  exact isCompact_closedBall 0 _

/-- Centered $p$-adic balls $B_\gamma$ ($\gamma \in \mathbb{Z}$) are open. -/
theorem isOpen_padicOriginBall (γ : ℤ) : IsOpen (padicOriginBall p n γ) := by
  rw [padicOriginBall_eq_univ_pi]
  refine isOpen_set_pi Set.finite_univ fun _ _ ↦ ?_
  have hopen :
      TauCeti.valuationBall ℚ_[p] (-γ) = Metric.ball (0 : ℚ_[p]) ((p : ℝ) ^ (γ + 1)) := by
    ext y
    simp only [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
      Padic.natCard_residueField, neg_neg, Metric.mem_ball, dist_zero_right]
    rw [← NNRat.cast_le (K := ℝ), normalizedAbsoluteValue_coe_real p y, NNRat.cast_zpow,
      NNRat.cast_natCast]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rcases eq_or_ne y 0 with rfl | hy
    · simp only [norm_zero]
      constructor <;> intro _ <;> positivity
    · have hm : ‖y‖ = (p : ℝ) ^ (-y.valuation) := Padic.norm_eq_zpow_neg_valuation hy
      rw [hm, zpow_le_zpow_iff_right₀ hp1, zpow_lt_zpow_iff_right₀ hp1]
      omega
  rw [hopen]
  exact Metric.isOpen_ball

/-- Arbitrary $p$-adic balls $B_\gamma(\mathbf{a})$ are compact. -/
theorem isCompact_padicBall (γ : ℤ) (a : Fin n → ℚ_[p]) :
    IsCompact (padicBall p n γ a) := by
  have himg : padicBall p n γ a = (Homeomorph.vadd a) '' padicOriginBall p n γ := by
    ext x
    simp [Homeomorph.vadd_apply, vadd_eq_add, add_comm, sub_eq_add_neg]
  rw [himg]
  exact (isCompact_padicOriginBall p n γ).image (Homeomorph.vadd a).continuous

/-- Arbitrary $p$-adic balls $B_\gamma(\mathbf{a})$ are open. -/
theorem isOpen_padicBall (γ : ℤ) (a : Fin n → ℚ_[p]) : IsOpen (padicBall p n γ a) := by
  have himg : padicBall p n γ a = (Homeomorph.vadd a) '' padicOriginBall p n γ := by
    ext x
    simp [Homeomorph.vadd_apply, vadd_eq_add, add_comm, sub_eq_add_neg]
  rw [himg]
  exact (Homeomorph.vadd a).isOpenMap _ (isOpen_padicOriginBall p n γ)

/-- Arbitrary $p$-adic spheres $S_\gamma(\mathbf{a})$ are compact. -/
theorem isCompact_padicSphere (γ : ℤ) (a : Fin n → ℚ_[p]) :
    IsCompact (padicSphere p n γ a) := by
  rw [padicSphere_eq_sdiff]
  exact (isCompact_padicBall p n γ a).diff (isOpen_padicBall p n (γ - 1) a)

/-- Arbitrary $p$-adic spheres $S_\gamma(\mathbf{a})$ are open. -/
theorem isOpen_padicSphere (γ : ℤ) (a : Fin n → ℚ_[p]) : IsOpen (padicSphere p n γ a) := by
  rw [padicSphere_eq_sdiff]
  exact (isOpen_padicBall p n γ a).sdiff (isClosed_padicBall p n (γ - 1) a)

/-- Centered $p$-adic spheres $S_\gamma$ are compact. -/
theorem isCompact_padicOriginSphere (γ : ℤ) : IsCompact (padicOriginSphere p n γ) :=
  isCompact_padicSphere p n γ 0

/-- Centered $p$-adic spheres $S_\gamma$ are open. -/
theorem isOpen_padicOriginSphere (γ : ℤ) : IsOpen (padicOriginSphere p n γ) :=
  isOpen_padicSphere p n γ 0

/-- Every compact subset of $\mathbb{Q}_p^n \setminus \{\mathbf{0}\}$ is covered by finitely many
centered spheres $S_k$. -/
theorem exists_finset_subset_iUnion_padicOriginSphere_of_isCompact {K : Set (Fin n → ℚ_[p])}
    (hK : IsCompact K) (hK0 : K ⊆ ({0} : Set (Fin n → ℚ_[p]))ᶜ) :
    ∃ s : Finset ℤ, K ⊆ ⋃ k ∈ s, padicOriginSphere p n k := by
  have hsub : K ⊆ ⋃ k : ℤ, padicOriginSphere p n k := by
    rw [iUnion_padicOriginSphere_eq_compl_zero]
    exact hK0
  exact hK.elim_finite_subcover (padicOriginSphere p n) (isOpen_padicOriginSphere p n) hsub

section LocalLp

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Membership in $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{\mathbf{0}\})$ for $q > 0$:
`f` is a.e. strongly measurable on $\mathbb{Q}_p^n \setminus \{\mathbf{0}\}$ and has finite
$L^q(K)$ seminorm on every compact $K \subseteq \mathbb{Q}_p^n \setminus \{\mathbf{0}\}$. -/
def MemPadicLocallyLpOnComplZero (q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) : Prop :=
  AEStronglyMeasurable f ((padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ) ∧
    ∀ K : Set (Fin n → ℚ_[p]), IsCompact K → K ⊆ ({0} : Set (Fin n → ℚ_[p]))ᶜ →
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict K) < ∞

theorem memPadicLocallyLpOnComplZero_def (q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) :
    MemPadicLocallyLpOnComplZero p n q f =
      (AEStronglyMeasurable f ((padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ) ∧
        ∀ K : Set (Fin n → ℚ_[p]), IsCompact K → K ⊆ ({0} : Set (Fin n → ℚ_[p]))ᶜ →
          eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict K) < ∞) := rfl

/-- When $n \ge 1$, $\{\mathbf{0}\}$ has Haar measure zero so a.e. strong measurability on
$\mathbb{Q}_p^n \setminus \{\mathbf{0}\}$ agrees with a.e. strong measurability on $\mathbb{Q}_p^n$.
-/
theorem aestronglyMeasurable_restrict_compl_zero_iff [NeZero n] {E : Type*} [TopologicalSpace E]
    (f : (Fin n → ℚ_[p]) → E) :
    AEStronglyMeasurable f ((padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ) ↔
      AEStronglyMeasurable f (padicVecHaar p n) := by
  rw [restrict_compl_singleton]

/-- Characterization of $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{\mathbf{0}\})$ ($0 < q$)
via sphere restrictions: `f` is locally in $L^q$ away from $\mathbf{0}$ iff `f` is a.e. strongly
measurable and $f \chi_{S_k} \in L^q(\mathbb{Q}_p^n)$ for every $k \in \mathbb{Z}$. -/
theorem memPadicLocallyLpOnComplZero_iff_forall_sphere {q : ℝ} (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    MemPadicLocallyLpOnComplZero p n q f ↔
      AEStronglyMeasurable f ((padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ) ∧
        ∀ k : ℤ, eLpNorm f (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k)) < ∞ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨fun ⟨hf, hK⟩ ↦ ⟨hf, fun k ↦ hK (padicOriginSphere p n k)
      (isCompact_padicOriginSphere p n k) (fun _ hx h0 ↦
        zero_notMem_padicOriginSphere p n k (h0 ▸ hx))⟩,
    fun ⟨hf, hk⟩ ↦ ⟨hf, fun K hK hK0 ↦ ?_⟩⟩
  obtain ⟨s, hKs⟩ := exists_finset_subset_iUnion_padicOriginSphere_of_isCompact p n hK hK0
  have hf_all : ∀ k : ℤ, AEStronglyMeasurable f
      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) := by
    intro k
    have hsub : padicOriginSphere p n k ⊆ ({0} : Set (Fin n → ℚ_[p]))ᶜ :=
      fun _ hx h0 ↦ zero_notMem_padicOriginSphere p n k (h0 ▸ hx)
    have hres : (padicVecHaar p n).restrict (padicOriginSphere p n k) =
        ((padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ).restrict
          (padicOriginSphere p n k) := by
      rw [Measure.restrict_restrict (measurableSet_padicOriginSphere p n k),
        inter_eq_left.mpr hsub]
    rw [hres]
    exact hf.restrict
  have hfK : AEStronglyMeasurable f ((padicVecHaar p n).restrict K) := by
    have hres : (padicVecHaar p n).restrict K =
        ((padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ).restrict K := by
      rw [Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hK0]
    rw [hres]
    exact hf.restrict
  have hpow_lt : eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict K) ^ q < ∞ := by
    calc eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict K) ^ q
      _ = ∫⁻ x in K, ‖f x‖ₑ ^ q ∂(padicVecHaar p n) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hfK,
            ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
            ENNReal.rpow_one]
      _ ≤ ∫⁻ x in (⋃ k : s, padicOriginSphere p n k), ‖f x‖ₑ ^ q ∂(padicVecHaar p n) :=
          lintegral_mono_set (hKs.trans fun x hx ↦ by simpa using hx)
      _ ≤ ∑' k : s, ∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n) :=
          lintegral_iUnion_le (fun k : s ↦ padicOriginSphere p n k) _
      _ = ∑ k ∈ s, ∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n) := by
          rw [tsum_fintype]
          exact Finset.sum_coe_sort s
            (fun k : ℤ ↦ ∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n))
      _ < ∞ := by
          refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
          have hkr :
              (∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n)) ^ (1 / q) < ∞ := by
            simpa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hf_all k),
              ENNReal.toReal_ofReal hq.le] using hk k
          calc ∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n)
            _ = ((∫⁻ x in padicOriginSphere p n k, ‖f x‖ₑ ^ q ∂(padicVecHaar p n)) ^
                  (1 / q)) ^ q := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
            _ < ∞ ^ q := ENNReal.rpow_lt_rpow hkr hq
            _ = ∞ := ENNReal.top_rpow_of_pos hq
  rw [← ENNReal.rpow_lt_top_iff_of_pos hq]
  exact hpow_lt

end LocalLp

end ClopenBallsAndLocalLp

section PadicHerzNorms

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Extended homogeneous $p$-adic Herz quasi-seminorm
$\|f\|_{\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)} =
\left(\sum_{k \in \mathbb{Z}} p^{k \alpha r} \|f \chi_{S_k}\|_{L^q(\mathbb{Q}_p^n)}^r\right)^{1/r}$
in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def padicHomHerzENorm (α r q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) : ℝ≥0∞ :=
  eFamLpNorm (ENNReal.ofReal r) fun k : ℤ ↦
    ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k))

theorem padicHomHerzENorm_def (α r q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q f =
      eFamLpNorm (ENNReal.ofReal r) fun k : ℤ ↦
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
  rfl

/-- Explicit series formula for `padicHomHerzENorm` when $0 < r$. -/
theorem padicHomHerzENorm_eq_tsum (α : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q f =
      (∑' k : ℤ, (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k))) ^ r) ^ (1 / r) := by
  have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  rw [padicHomHerzENorm_def, eFamLpNorm_eq_tsum hr0 hr_top, ENNReal.toReal_ofReal hr.le]

/-- Single-sphere lower bound for `padicHomHerzENorm` when $0 < r$. -/
theorem le_padicHomHerzENorm (α : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) (k : ℤ) :
    ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤
      padicHomHerzENorm p n α r q f :=
  le_eFamLpNorm (ENNReal.ofReal_pos.mpr hr)
    (fun j : ℤ ↦ ENNReal.ofReal ((p : ℝ) ^ ((j : ℝ) * α)) *
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n j))) k

/-- A.e. congruence for `padicHomHerzENorm`. -/
theorem padicHomHerzENorm_congr_ae (α r q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    {f g : (Fin n → ℚ_[p]) → E} (h : f =ᵐ[padicVecHaar p n] g) :
    padicHomHerzENorm p n α r q f = padicHomHerzENorm p n α r q g := by
  simp_rw [padicHomHerzENorm_def, eLpNorm_congr_ae (ae_restrict_of_ae h)]

/-- Pointwise a.e. monotonicity for `padicHomHerzENorm`. -/
theorem padicHomHerzENorm_mono_ae (α r q : ℝ) {E F : Type*} [TopologicalSpace E] [ENorm E]
    [TopologicalSpace F] [ENorm F] {f : (Fin n → ℚ_[p]) → E} {g : (Fin n → ℚ_[p]) → F}
    (hf : AEStronglyMeasurable f (padicVecHaar p n))
    (h : ∀ᵐ x ∂(padicVecHaar p n), ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    padicHomHerzENorm p n α r q f ≤ padicHomHerzENorm p n α r q g := by
  refine eFamLpNorm_mono fun _ ↦ ?_
  gcongr
  exact eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)

@[simp, grind =]
theorem padicHomHerzENorm_zero (α r q : ℝ) {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] :
    padicHomHerzENorm p n α r q (0 : (Fin n → ℚ_[p]) → E) = 0 := by
  simp_rw [padicHomHerzENorm_def, eLpNorm_zero, mul_zero, eFamLpNorm_eq_eLpNorm_count]
  exact eLpNorm_zero

@[simp, grind =]
theorem padicHomHerzENorm_neg (α r q : ℝ) {E : Type*} [NormedAddCommGroup E]
    (f : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q (-f) = padicHomHerzENorm p n α r q f := by
  simp_rw [padicHomHerzENorm_def, eLpNorm_neg]

/-- Positive homogeneity of `padicHomHerzENorm` under scalar multiplication when $0 < r$. -/
theorem padicHomHerzENorm_const_smul (α : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ)
    {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) (f : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q (c • f) = ‖c‖ₑ * padicHomHerzENorm p n α r q f := by
  have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  simp_rw [padicHomHerzENorm_def, eLpNorm_const_smul, mul_left_comm _ ‖c‖ₑ]
  rw [eFamLpNorm_const_mul, ite_eq_right hr0]

/-- Sub-homogeneity of `padicHomHerzENorm` under scalar multiplication for all
$r, q \in \mathbb{R}$. -/
theorem padicHomHerzENorm_const_smul_le (α r q : ℝ)
    {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (f : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q (c • f) ≤ ‖c‖ₑ * padicHomHerzENorm p n α r q f := by
  by_cases hr : 0 < r
  · have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
    simp_rw [padicHomHerzENorm_def]
    refine (eFamLpNorm_mono fun _ ↦ (mul_le_mul_right eLpNorm_const_smul_le _).trans_eq
      (mul_left_comm _ _ _)).trans_eq ?_
    rw [eFamLpNorm_const_mul, ite_eq_right hr0]
  · have hr0 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos (le_of_not_gt hr)
    simp [padicHomHerzENorm_def, hr0]

/-- Minkowski triangle inequality for `padicHomHerzENorm` when $1 \le r$ and $1 \le q$. -/
theorem padicHomHerzENorm_add_le (α : ℝ) {r q : ℝ} (hr : 1 ≤ r) (hq : 1 ≤ q)
    {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E] [ContinuousAdd E]
    (f g : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q (f + g) ≤
      padicHomHerzENorm p n α r q f + padicHomHerzENorm p n α r q g := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  simp_rw [padicHomHerzENorm_def]
  refine (eFamLpNorm_mono fun _ ↦ ?_).trans (eFamLpNorm_add_le hr1 _ _)
  rw [← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hq1) _

/-- Quasi-triangle inequality for `padicHomHerzENorm` for all $r, q \in \mathbb{R}$. -/
theorem padicHomHerzENorm_add_le' (α r q : ℝ)
    {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E] [ContinuousAdd E]
    (f g : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q (f + g) ≤
      ENNReal.LpAddConst (ENNReal.ofReal r) * ENNReal.LpAddConst (ENNReal.ofReal q) *
        (padicHomHerzENorm p n α r q f + padicHomHerzENorm p n α r q g) := by
  by_cases hr : 0 < r
  · have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
    let uf : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k))
    let ug : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm g (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k))
    simp_rw [padicHomHerzENorm_def]
    calc eFamLpNorm (ENNReal.ofReal r) (fun k : ℤ ↦ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm (f + g) (ENNReal.ofReal q)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k)))
      _ ≤ eFamLpNorm (ENNReal.ofReal r)
            (fun k : ℤ ↦ ENNReal.LpAddConst (ENNReal.ofReal q) * (uf k + ug k)) := by
          refine eFamLpNorm_mono fun k ↦ ?_
          calc ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                eLpNorm (f + g) (ENNReal.ofReal q)
                  ((padicVecHaar p n).restrict (padicOriginSphere p n k))
            _ ≤ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                  (ENNReal.LpAddConst (ENNReal.ofReal q) *
                    (eLpNorm f (ENNReal.ofReal q)
                      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) +
                    eLpNorm g (ENNReal.ofReal q)
                      ((padicVecHaar p n).restrict (padicOriginSphere p n k)))) :=
                mul_le_mul_right (eLpNorm_add_le' (ENNReal.ofReal q)) _
            _ = ENNReal.LpAddConst (ENNReal.ofReal q) * (uf k + ug k) := by
                dsimp only [uf, ug]
                ring
      _ = ENNReal.LpAddConst (ENNReal.ofReal q) *
            eFamLpNorm (ENNReal.ofReal r) (fun k : ℤ ↦ uf k + ug k) := by
          rw [eFamLpNorm_const_mul, ite_eq_right hr0]
      _ ≤ ENNReal.LpAddConst (ENNReal.ofReal q) *
            (ENNReal.LpAddConst (ENNReal.ofReal r) *
              (eFamLpNorm (ENNReal.ofReal r) uf + eFamLpNorm (ENNReal.ofReal r) ug)) :=
          mul_le_mul_right (eFamLpNorm_add_le' (ENNReal.ofReal r) uf ug) _
      _ = _ := by ring
  · have hr0 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos (le_of_not_gt hr)
    simp [padicHomHerzENorm_def, hr0]

/-- When $n \ge 1$ and $r, q > 0$, `padicHomHerzENorm` vanishes on a.e. strongly measurable
functions iff the function vanishes `padicVecHaar`-a.e. -/
theorem padicHomHerzENorm_eq_zero_iff [NeZero n] (α : ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ENormedAddMonoid E]
    (f : (Fin n → ℚ_[p]) → E) :
    padicHomHerzENorm p n α r q f = 0 ↔ f =ᵐ[padicVecHaar p n] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ (padicHomHerzENorm_congr_ae p n α r q h0).trans
    (padicHomHerzENorm_zero p n α r q)⟩
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h_ae_sphere : ∀ k : ℤ,
      f =ᵐ[(padicVecHaar p n).restrict (padicOriginSphere p n k)] 0 := by
    intro k
    have hle := le_padicHomHerzENorm p n α hr q f k
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with hw0 | hlp0
    · exact absurd hw0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
    · exact (eLpNorm_eq_zero_iff hq0).mp hlp0
  have h_ae_union :
      f =ᵐ[(padicVecHaar p n).restrict (⋃ k : ℤ, padicOriginSphere p n k)] 0 :=
    (ae_restrict_iUnion_iff (padicOriginSphere p n) _).mpr h_ae_sphere
  rwa [iUnion_padicOriginSphere_eq_compl_zero, restrict_compl_singleton] at h_ae_union

/-- Membership predicate for the homogeneous $p$-adic Herz space
$\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$: $f \in L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{0\})$
and $\|f\|_{\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)} < \infty$. -/
def MemPadicHomHerz (α r q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) : Prop :=
  MemPadicLocallyLpOnComplZero p n q f ∧ padicHomHerzENorm p n α r q f < ∞

theorem memPadicHomHerz_def (α r q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) :
    MemPadicHomHerz p n α r q f =
      (MemPadicLocallyLpOnComplZero p n q f ∧ padicHomHerzENorm p n α r q f < ∞) := rfl

theorem MemPadicHomHerz.memPadicLocallyLpOnComplZero {α r q : ℝ}
    {E : Type*} [TopologicalSpace E] [ENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicHomHerz p n α r q f) : MemPadicLocallyLpOnComplZero p n q f := hf.1

theorem MemPadicHomHerz.aestronglyMeasurable [NeZero n] {α r q : ℝ}
    {E : Type*} [TopologicalSpace E] [ENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicHomHerz p n α r q f) : AEStronglyMeasurable f (padicVecHaar p n) :=
  (aestronglyMeasurable_restrict_compl_zero_iff p n f).mp hf.1.1

theorem MemPadicHomHerz.eNorm_lt_top {α r q : ℝ}
    {E : Type*} [TopologicalSpace E] [ENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicHomHerz p n α r q f) : padicHomHerzENorm p n α r q f < ∞ := hf.2

/-- When $n \ge 1$ and $r, q > 0$, finiteness of `padicHomHerzENorm` automatically implies
$L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{\mathbf{0}\})$, so `MemPadicHomHerz` reduces to
a.e. strong measurability together with `padicHomHerzENorm p n α r q f < ∞`. -/
theorem memPadicHomHerz_iff [NeZero n] {α r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    MemPadicHomHerz p n α r q f ↔
      AEStronglyMeasurable f (padicVecHaar p n) ∧ padicHomHerzENorm p n α r q f < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨fun hf ↦ ⟨hf.aestronglyMeasurable p n, hf.2⟩, fun ⟨hf_meas, hf_fin⟩ ↦ ⟨?_, hf_fin⟩⟩
  rw [memPadicLocallyLpOnComplZero_iff_forall_sphere p n hq]
  refine ⟨(aestronglyMeasurable_restrict_compl_zero_iff p n f).mpr hf_meas, fun k ↦ ?_⟩
  have hw_pos : 0 < ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)
  have hw_top : ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hle : ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) < ∞ :=
    (le_padicHomHerzENorm p n α hr q f k).trans_lt hf_fin
  have heq : eLpNorm f (ENNReal.ofReal q)
      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)))⁻¹ *
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f (ENNReal.ofReal q)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hw_pos.ne' hw_top, one_mul]
  rw [heq]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hw_pos.ne')) hle

theorem MemPadicHomHerz.congr_ae [NeZero n] {α r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ENorm E] {f g : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicHomHerz p n α r q f) (h : f =ᵐ[padicVecHaar p n] g) :
    MemPadicHomHerz p n α r q g := by
  rw [memPadicHomHerz_iff p n hr hq] at hf ⊢
  exact ⟨hf.1.congr h, (padicHomHerzENorm_congr_ae p n α r q h) ▸ hf.2⟩

theorem MemPadicHomHerz.zero (α r q : ℝ) {E : Type*} [NormedAddCommGroup E] :
    MemPadicHomHerz p n α r q (0 : (Fin n → ℚ_[p]) → E) := by
  refine ⟨⟨aestronglyMeasurable_zero, fun K _ _ ↦ ?_⟩, by simp⟩
  rw [eLpNorm_zero]
  exact ENNReal.zero_lt_top

theorem MemPadicHomHerz.neg {α r q : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℚ_[p]) → E} (hf : MemPadicHomHerz p n α r q f) :
    MemPadicHomHerz p n α r q (-f) :=
  ⟨⟨hf.1.1.neg, fun K hK hK0 ↦ by simpa only [eLpNorm_neg] using hf.1.2 K hK hK0⟩,
    by simpa only [padicHomHerzENorm_neg] using hf.2⟩

theorem MemPadicHomHerz.const_smul {α r q : ℝ} {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : (Fin n → ℚ_[p]) → E} (hf : MemPadicHomHerz p n α r q f) (c : 𝕜) :
    MemPadicHomHerz p n α r q (c • f) := by
  refine ⟨⟨hf.1.1.const_smul c, fun K hK hK0 ↦ ?_⟩, ?_⟩
  · exact eLpNorm_const_smul_le.trans_lt
      (ENNReal.mul_lt_top _root_.eNorm_lt_top (hf.1.2 K hK hK0))
  · exact (padicHomHerzENorm_const_smul_le p n α r q c f).trans_lt
      (ENNReal.mul_lt_top _root_.eNorm_lt_top hf.2)

theorem MemPadicHomHerz.add {α r q : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f g : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicHomHerz p n α r q f) (hg : MemPadicHomHerz p n α r q g) :
    MemPadicHomHerz p n α r q (f + g) := by
  refine ⟨⟨hf.1.1.add hg.1.1, fun K hK hK0 ↦ ?_⟩, ?_⟩
  · exact (eLpNorm_add_le' (ENNReal.ofReal q)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
        (ENNReal.add_lt_top.mpr ⟨hf.1.2 K hK hK0, hg.1.2 K hK hK0⟩))
  · exact (padicHomHerzENorm_add_le' p n α r q f g).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _) (ENNReal.LpAddConst_lt_top _))
        (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩))

theorem MemPadicHomHerz.sub {α r q : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f g : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicHomHerz p n α r q f) (hg : MemPadicHomHerz p n α r q g) :
    MemPadicHomHerz p n α r q (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add p n hg.neg

end PadicHerzNorms

section PadicMorreyHerzNorms

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Truncated Morrey-Herz shell norm at cut-off $k_0 \in \mathbb{Z}$:
$p^{-k_0 \lambda} \left(\sum_{k=-\infty}^{k_0} p^{k \alpha r}
\|f \chi_{S_k}\|_{L^q(\mathbb{Q}_p^n)}^r\right)^{1/r}$. -/
noncomputable def padicMorreyHerzTruncENorm (α r q lam : ℝ) (k₀ : ℤ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) : ℝ≥0∞ :=
  ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
    eFamLpNorm (ENNReal.ofReal r) fun k : ℤ ↦
      if k ≤ k₀ then
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k))
      else 0

/-- Extended homogeneous $p$-adic Morrey-Herz quasi-seminorm
$\|f\|_{M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)} = \sup_{k_0 \in \mathbb{Z}}
p^{-k_0 \lambda} \left(\sum_{k=-\infty}^{k_0} p^{k \alpha r}
\|f \chi_{S_k}\|_{L^q(\mathbb{Q}_p^n)}^r\right)^{1/r}$ (Definition 1.2). -/
noncomputable def padicMorreyHerzENorm (α r q lam : ℝ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) : ℝ≥0∞ :=
  ⨆ k₀ : ℤ, padicMorreyHerzTruncENorm p n α r q lam k₀ f

theorem padicMorreyHerzTruncENorm_def (α r q lam : ℝ) (k₀ : ℤ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzTruncENorm p n α r q lam k₀ f =
      ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
        eFamLpNorm (ENNReal.ofReal r) fun k : ℤ ↦
          if k ≤ k₀ then
            ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
              eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k))
          else 0 := rfl

theorem padicMorreyHerzENorm_def (α r q lam : ℝ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q lam f =
      ⨆ k₀ : ℤ, padicMorreyHerzTruncENorm p n α r q lam k₀ f := rfl

theorem padicMorreyHerzTruncENorm_le (α r q lam : ℝ) (k₀ : ℤ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzTruncENorm p n α r q lam k₀ f ≤ padicMorreyHerzENorm p n α r q lam f :=
  le_iSup (fun k ↦ padicMorreyHerzTruncENorm p n α r q lam k f) k₀

/-- Single-sphere lower bound for `padicMorreyHerzENorm` obtained by taking $k_0 = k$. -/
theorem le_padicMorreyHerzENorm (α : ℝ) {r : ℝ} (hr : 0 < r) (q lam : ℝ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) (k : ℤ) :
    ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * lam)) *
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k))) ≤
      padicMorreyHerzENorm p n α r q lam f := by
  refine le_trans ?_ (padicMorreyHerzTruncENorm_le p n α r q lam k f)
  rw [padicMorreyHerzTruncENorm_def]
  have hle := le_eFamLpNorm (ENNReal.ofReal_pos.mpr hr)
    (fun j : ℤ ↦ if j ≤ k then ENNReal.ofReal ((p : ℝ) ^ ((j : ℝ) * α)) *
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n j)) else 0)
    k
  simp only [le_refl, ↓reduceIte] at hle
  gcongr

theorem padicMorreyHerzENorm_congr_ae (α r q lam : ℝ)
    {E : Type*} [TopologicalSpace E] [ENorm E] {f g : (Fin n → ℚ_[p]) → E}
    (h : f =ᵐ[padicVecHaar p n] g) :
    padicMorreyHerzENorm p n α r q lam f = padicMorreyHerzENorm p n α r q lam g := by
  simp_rw [padicMorreyHerzENorm_def, padicMorreyHerzTruncENorm_def,
    eLpNorm_congr_ae (ae_restrict_of_ae h)]

theorem padicMorreyHerzENorm_mono_ae (α r q lam : ℝ) {E F : Type*} [TopologicalSpace E] [ENorm E]
    [TopologicalSpace F] [ENorm F] {f : (Fin n → ℚ_[p]) → E} {g : (Fin n → ℚ_[p]) → F}
    (hf : AEStronglyMeasurable f (padicVecHaar p n))
    (h : ∀ᵐ x ∂(padicVecHaar p n), ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    padicMorreyHerzENorm p n α r q lam f ≤ padicMorreyHerzENorm p n α r q lam g := by
  refine iSup_le fun k₀ ↦ ?_
  calc padicMorreyHerzTruncENorm p n α r q lam k₀ f
    _ ≤ padicMorreyHerzTruncENorm p n α r q lam k₀ g := by
        rw [padicMorreyHerzTruncENorm_def, padicMorreyHerzTruncENorm_def]
        gcongr
        refine eFamLpNorm_mono fun k : ℤ ↦ ?_
        split_ifs
        · gcongr
          exact eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)
        · exact le_rfl
    _ ≤ padicMorreyHerzENorm p n α r q lam g :=
        padicMorreyHerzTruncENorm_le p n α r q lam k₀ g

@[simp, grind =]
theorem padicMorreyHerzENorm_zero (α r q lam : ℝ) {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] :
    padicMorreyHerzENorm p n α r q lam (0 : (Fin n → ℚ_[p]) → E) = 0 := by
  simp [padicMorreyHerzENorm_def, padicMorreyHerzTruncENorm_def, eFamLpNorm_eq_eLpNorm_count]

@[simp, grind =]
theorem padicMorreyHerzENorm_neg (α r q lam : ℝ) {E : Type*} [NormedAddCommGroup E]
    (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q lam (-f) = padicMorreyHerzENorm p n α r q lam f := by
  simp_rw [padicMorreyHerzENorm_def, padicMorreyHerzTruncENorm_def, eLpNorm_neg]

theorem padicMorreyHerzENorm_const_smul (α : ℝ) {r : ℝ} (hr : 0 < r) (q lam : ℝ)
    {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q lam (c • f) =
      ‖c‖ₑ * padicMorreyHerzENorm p n α r q lam f := by
  have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  simp_rw [padicMorreyHerzENorm_def, padicMorreyHerzTruncENorm_def, ENNReal.mul_iSup]
  congr 1
  ext k₀
  have hterm : (fun k : ℤ ↦ if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        (‖c‖ₑ * eLpNorm f (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k))) else 0) =
      fun k : ℤ ↦ ‖c‖ₑ * (if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0) := by
    ext k
    split_ifs <;> ring
  simp_rw [eLpNorm_const_smul, hterm, eFamLpNorm_const_mul, ite_eq_right hr0]
  ring

theorem padicMorreyHerzENorm_const_smul_le (α r q lam : ℝ)
    {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q lam (c • f) ≤
      ‖c‖ₑ * padicMorreyHerzENorm p n α r q lam f := by
  by_cases hr : 0 < r
  · have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
    refine iSup_le fun k₀ ↦ ?_
    calc padicMorreyHerzTruncENorm p n α r q lam k₀ (c • f)
      _ ≤ ‖c‖ₑ * padicMorreyHerzTruncENorm p n α r q lam k₀ f := by
          rw [padicMorreyHerzTruncENorm_def, padicMorreyHerzTruncENorm_def, mul_left_comm]
          gcongr
          have hconst := eFamLpNorm_const_mul (ENNReal.ofReal r) ‖c‖ₑ
            (fun k : ℤ ↦ if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
              eLpNorm f (ENNReal.ofReal q)
                ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0)
          rw [ite_eq_right hr0] at hconst
          rw [← hconst]
          refine eFamLpNorm_mono fun k ↦ ?_
          split_ifs
          · rw [mul_left_comm]
            gcongr
            exact eLpNorm_const_smul_le
          · simp
      _ ≤ ‖c‖ₑ * padicMorreyHerzENorm p n α r q lam f := by
          gcongr
          exact padicMorreyHerzTruncENorm_le p n α r q lam k₀ f
  · have hr0 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos (le_of_not_gt hr)
    simp only [padicMorreyHerzENorm_def, padicMorreyHerzTruncENorm_def, hr0,
      eFamLpNorm_exponent_zero, mul_zero, iSup_const, zero_le]

/-- Minkowski triangle inequality for `padicMorreyHerzENorm` when $1 \le r$ and $1 \le q$. -/
theorem padicMorreyHerzENorm_add_le (α : ℝ) {r q : ℝ} (hr : 1 ≤ r) (hq : 1 ≤ q) (lam : ℝ)
    {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E] [ContinuousAdd E]
    (f g : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q lam (f + g) ≤
      padicMorreyHerzENorm p n α r q lam f + padicMorreyHerzENorm p n α r q lam g := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  refine iSup_le fun k₀ ↦ ?_
  have htrunc : padicMorreyHerzTruncENorm p n α r q lam k₀ (f + g) ≤
      padicMorreyHerzTruncENorm p n α r q lam k₀ f +
        padicMorreyHerzTruncENorm p n α r q lam k₀ g := by
    rw [padicMorreyHerzTruncENorm_def, padicMorreyHerzTruncENorm_def,
      padicMorreyHerzTruncENorm_def, ← mul_add]
    gcongr
    refine (eFamLpNorm_mono fun k : ℤ ↦ ?_).trans (eFamLpNorm_add_le hr1 _ _)
    split_ifs
    · rw [← mul_add]
      gcongr
      exact eLpNorm_add_le hq1
    · simp
  exact htrunc.trans (add_le_add (padicMorreyHerzTruncENorm_le p n α r q lam k₀ f)
    (padicMorreyHerzTruncENorm_le p n α r q lam k₀ g))

/-- Quasi-triangle inequality for `padicMorreyHerzENorm` for all $r, q, \lambda \in \mathbb{R}$. -/
theorem padicMorreyHerzENorm_add_le' (α r q lam : ℝ)
    {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E] [ContinuousAdd E]
    (f g : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q lam (f + g) ≤
      ENNReal.LpAddConst (ENNReal.ofReal r) * ENNReal.LpAddConst (ENNReal.ofReal q) *
        (padicMorreyHerzENorm p n α r q lam f + padicMorreyHerzENorm p n α r q lam g) := by
  by_cases hr : 0 < r
  · have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
    refine iSup_le fun k₀ ↦ ?_
    let uf : ℤ → ℝ≥0∞ := fun k ↦ if k ≤ k₀ then
      ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0
    let ug : ℤ → ℝ≥0∞ := fun k ↦ if k ≤ k₀ then
      ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm g (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0
    have htrunc : padicMorreyHerzTruncENorm p n α r q lam k₀ (f + g) ≤
        ENNReal.LpAddConst (ENNReal.ofReal r) * ENNReal.LpAddConst (ENNReal.ofReal q) *
          (padicMorreyHerzTruncENorm p n α r q lam k₀ f +
            padicMorreyHerzTruncENorm p n α r q lam k₀ g) := by
      rw [padicMorreyHerzTruncENorm_def]
      calc ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
            eFamLpNorm (ENNReal.ofReal r) (fun k : ℤ ↦ if k ≤ k₀ then
              ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                eLpNorm (f + g) (ENNReal.ofReal q)
                  ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0)
        _ ≤ ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
              eFamLpNorm (ENNReal.ofReal r)
                (fun k : ℤ ↦ ENNReal.LpAddConst (ENNReal.ofReal q) * (uf k + ug k)) := by
            gcongr
            refine eFamLpNorm_mono fun k : ℤ ↦ ?_
            by_cases hk : k ≤ k₀
            · simp only [hk, ↓reduceIte, uf, ug]
              calc ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                    eLpNorm (f + g) (ENNReal.ofReal q)
                      ((padicVecHaar p n).restrict (padicOriginSphere p n k))
                _ ≤ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                      (ENNReal.LpAddConst (ENNReal.ofReal q) *
                        (eLpNorm f (ENNReal.ofReal q)
                          ((padicVecHaar p n).restrict (padicOriginSphere p n k)) +
                        eLpNorm g (ENNReal.ofReal q)
                          ((padicVecHaar p n).restrict (padicOriginSphere p n k)))) := by
                    gcongr
                    exact eLpNorm_add_le' (ENNReal.ofReal q)
                _ = _ := by ring
            · simp [hk, uf, ug]
        _ = ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
              (ENNReal.LpAddConst (ENNReal.ofReal q) *
                eFamLpNorm (ENNReal.ofReal r) (fun k : ℤ ↦ uf k + ug k)) := by
            rw [eFamLpNorm_const_mul, ite_eq_right hr0]
        _ ≤ ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
              (ENNReal.LpAddConst (ENNReal.ofReal q) *
                (ENNReal.LpAddConst (ENNReal.ofReal r) *
                  (eFamLpNorm (ENNReal.ofReal r) uf + eFamLpNorm (ENNReal.ofReal r) ug))) := by
            gcongr
            exact eFamLpNorm_add_le' (ENNReal.ofReal r) uf ug
        _ = _ := by
            rw [padicMorreyHerzTruncENorm_def, padicMorreyHerzTruncENorm_def]
            dsimp only [uf, ug]
            ring
    refine htrunc.trans ?_
    gcongr
    · exact padicMorreyHerzTruncENorm_le p n α r q lam k₀ f
    · exact padicMorreyHerzTruncENorm_le p n α r q lam k₀ g
  · have hr0 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos (le_of_not_gt hr)
    simp only [padicMorreyHerzENorm_def, padicMorreyHerzTruncENorm_def, hr0,
      eFamLpNorm_exponent_zero, mul_zero, iSup_const, zero_le]

/-- When $n \ge 1$ and $r, q > 0$, `padicMorreyHerzENorm` vanishes on a.e. strongly measurable
functions iff the function vanishes `padicVecHaar`-a.e. -/
theorem padicMorreyHerzENorm_eq_zero_iff [NeZero n] (α : ℝ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (lam : ℝ) {E : Type*} [TopologicalSpace E] [ENormedAddMonoid E]
    (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q lam f = 0 ↔ f =ᵐ[padicVecHaar p n] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ (padicMorreyHerzENorm_congr_ae p n α r q lam h0).trans
    (padicMorreyHerzENorm_zero p n α r q lam)⟩
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h_ae_sphere : ∀ k : ℤ,
      f =ᵐ[(padicVecHaar p n).restrict (padicOriginSphere p n k)] 0 := by
    intro k
    have hle := le_padicMorreyHerzENorm p n α hr q lam f k
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero, mul_eq_zero] at hle
    rcases hle with hlam0 | (hw0 | hlp0)
    · exact absurd hlam0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
    · exact absurd hw0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
    · exact (eLpNorm_eq_zero_iff hq0).mp hlp0
  have h_ae_union :
      f =ᵐ[(padicVecHaar p n).restrict (⋃ k : ℤ, padicOriginSphere p n k)] 0 :=
    (ae_restrict_iUnion_iff (padicOriginSphere p n) _).mpr h_ae_sphere
  rwa [iUnion_padicOriginSphere_eq_compl_zero, restrict_compl_singleton] at h_ae_union

/-- Membership predicate for the homogeneous $p$-adic Morrey-Herz space
$M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)$ (Definition 1.2). -/
def MemPadicMorreyHerz (α r q lam : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) : Prop :=
  MemPadicLocallyLpOnComplZero p n q f ∧ padicMorreyHerzENorm p n α r q lam f < ∞

theorem memPadicMorreyHerz_def (α r q lam : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E]
    (f : (Fin n → ℚ_[p]) → E) :
    MemPadicMorreyHerz p n α r q lam f =
      (MemPadicLocallyLpOnComplZero p n q f ∧ padicMorreyHerzENorm p n α r q lam f < ∞) := rfl

theorem MemPadicMorreyHerz.memPadicLocallyLpOnComplZero {α r q lam : ℝ}
    {E : Type*} [TopologicalSpace E] [ENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicMorreyHerz p n α r q lam f) : MemPadicLocallyLpOnComplZero p n q f := hf.1

theorem MemPadicMorreyHerz.aestronglyMeasurable [NeZero n] {α r q lam : ℝ}
    {E : Type*} [TopologicalSpace E] [ENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicMorreyHerz p n α r q lam f) : AEStronglyMeasurable f (padicVecHaar p n) :=
  (aestronglyMeasurable_restrict_compl_zero_iff p n f).mp hf.1.1

theorem MemPadicMorreyHerz.eNorm_lt_top {α r q lam : ℝ}
    {E : Type*} [TopologicalSpace E] [ENorm E] {f : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicMorreyHerz p n α r q lam f) : padicMorreyHerzENorm p n α r q lam f < ∞ := hf.2

/-- When $n \ge 1$ and $r, q > 0$, finiteness of `padicMorreyHerzENorm` automatically implies
$L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{\mathbf{0}\})$, so `MemPadicMorreyHerz` reduces to
a.e. strong measurability together with `padicMorreyHerzENorm p n α r q lam f < ∞`. -/
theorem memPadicMorreyHerz_iff [NeZero n] {α r q lam : ℝ} (hr : 0 < r) (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    MemPadicMorreyHerz p n α r q lam f ↔
      AEStronglyMeasurable f (padicVecHaar p n) ∧ padicMorreyHerzENorm p n α r q lam f < ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨fun hf ↦ ⟨hf.aestronglyMeasurable p n, hf.2⟩, fun ⟨hf_meas, hf_fin⟩ ↦ ⟨?_, hf_fin⟩⟩
  rw [memPadicLocallyLpOnComplZero_iff_forall_sphere p n hq]
  refine ⟨(aestronglyMeasurable_restrict_compl_zero_iff p n f).mpr hf_meas, fun k ↦ ?_⟩
  let c : ℝ≥0∞ :=
    ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * lam)) * ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α))
  have hc_pos : 0 < c := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
  have hc_top : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hle : c *
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) < ∞ := by
    rw [mul_assoc]
    exact (le_padicMorreyHerzENorm p n α hr q lam f k).trans_lt hf_fin
  have heq : eLpNorm f (ENNReal.ofReal q)
      ((padicVecHaar p n).restrict (padicOriginSphere p n k)) =
      c⁻¹ * (c * eLpNorm f (ENNReal.ofReal q)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k))) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_mul]
  rw [heq]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc_pos.ne')) hle

theorem MemPadicMorreyHerz.congr_ae [NeZero n] {α r q lam : ℝ} (hr : 0 < r) (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ENorm E] {f g : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicMorreyHerz p n α r q lam f) (h : f =ᵐ[padicVecHaar p n] g) :
    MemPadicMorreyHerz p n α r q lam g := by
  rw [memPadicMorreyHerz_iff p n hr hq] at hf ⊢
  exact ⟨hf.1.congr h, (padicMorreyHerzENorm_congr_ae p n α r q lam h) ▸ hf.2⟩

theorem MemPadicMorreyHerz.zero (α r q lam : ℝ) {E : Type*} [NormedAddCommGroup E] :
    MemPadicMorreyHerz p n α r q lam (0 : (Fin n → ℚ_[p]) → E) := by
  refine ⟨⟨aestronglyMeasurable_zero, fun K _ _ ↦ ?_⟩, by simp⟩
  rw [eLpNorm_zero]
  exact ENNReal.zero_lt_top

theorem MemPadicMorreyHerz.neg {α r q lam : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ℚ_[p]) → E} (hf : MemPadicMorreyHerz p n α r q lam f) :
    MemPadicMorreyHerz p n α r q lam (-f) :=
  ⟨⟨hf.1.1.neg, fun K hK hK0 ↦ by simpa only [eLpNorm_neg] using hf.1.2 K hK hK0⟩,
    by simpa only [padicMorreyHerzENorm_neg] using hf.2⟩

theorem MemPadicMorreyHerz.const_smul {α r q lam : ℝ} {𝕜 E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : (Fin n → ℚ_[p]) → E} (hf : MemPadicMorreyHerz p n α r q lam f) (c : 𝕜) :
    MemPadicMorreyHerz p n α r q lam (c • f) := by
  refine ⟨⟨hf.1.1.const_smul c, fun K hK hK0 ↦ ?_⟩, ?_⟩
  · exact eLpNorm_const_smul_le.trans_lt
      (ENNReal.mul_lt_top _root_.eNorm_lt_top (hf.1.2 K hK hK0))
  · exact (padicMorreyHerzENorm_const_smul_le p n α r q lam c f).trans_lt
      (ENNReal.mul_lt_top _root_.eNorm_lt_top hf.2)

theorem MemPadicMorreyHerz.add {α r q lam : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f g : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicMorreyHerz p n α r q lam f) (hg : MemPadicMorreyHerz p n α r q lam g) :
    MemPadicMorreyHerz p n α r q lam (f + g) := by
  refine ⟨⟨hf.1.1.add hg.1.1, fun K hK hK0 ↦ ?_⟩, ?_⟩
  · exact (eLpNorm_add_le' (ENNReal.ofReal q)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
        (ENNReal.add_lt_top.mpr ⟨hf.1.2 K hK hK0, hg.1.2 K hK hK0⟩))
  · exact (padicMorreyHerzENorm_add_le' p n α r q lam f g).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _) (ENNReal.LpAddConst_lt_top _))
        (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩))

theorem MemPadicMorreyHerz.sub {α r q lam : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f g : (Fin n → ℚ_[p]) → E}
    (hf : MemPadicMorreyHerz p n α r q lam f) (hg : MemPadicMorreyHerz p n α r q lam g) :
    MemPadicMorreyHerz p n α r q lam (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add p n hg.neg

end PadicMorreyHerzNorms

section Coincidences

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Diagonal coincidence $\dot{K}^{\alpha/q, q}_q(\mathbb{Q}_p^n) = L^q(|\mathbf{x}|_p^\alpha)$
($0 < q < \infty$): on $\mathbb{Q}_p^n \setminus \{\mathbf{0}\}$, the $q$-th power of the
$\dot{K}^{\alpha/q, q}_q$ quasi-seminorm equals $\int_{\mathbb{Q}_p^n \setminus \{\mathbf{0}\}}
\|f(\mathbf{x})\|^q |\mathbf{x}|_p^\alpha \, d\mathbf{x}$. -/
theorem padicHomHerzENorm_diag_eq_lintegral (α : ℝ) {q : ℝ} (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : (Fin n → ℚ_[p]) → E} (hf : AEStronglyMeasurable f (padicVecHaar p n)) :
    padicHomHerzENorm p n (α / q) q q f ^ q =
      ∫⁻ x in ({0} : Set (Fin n → ℚ_[p]))ᶜ,
        ‖f x‖ₑ ^ q * ENNReal.ofReal (‖x‖ ^ α) ∂(padicVecHaar p n) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [padicHomHerzENorm_eq_tsum p n (α / q) hq q f, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, ← iUnion_padicOriginSphere_eq_compl_zero,
    lintegral_iUnion (measurableSet_padicOriginSphere p n)
      (pairwiseDisjoint_padicOriginSphere p n)]
  refine tsum_congr fun k ↦ ?_
  have hcongr : ∫⁻ x in padicOriginSphere p n k,
      ‖f x‖ₑ ^ q * ENNReal.ofReal (‖x‖ ^ α) ∂(padicVecHaar p n) =
      ∫⁻ x in padicOriginSphere p n k,
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) * ‖f x‖ₑ ^ q ∂(padicVecHaar p n) := by
    refine setLIntegral_congr_fun (measurableSet_padicOriginSphere p n k) (fun x hx ↦ ?_)
    rw [mem_padicOriginSphere_iff] at hx
    rw [hx, ← Real.rpow_intCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le, mul_comm]
  rw [hcongr, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.restrict,
    ENNReal.toReal_ofReal hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp_pos _),
    ← Real.rpow_mul hp_pos.le,
    show (k : ℝ) * (α / q) * q = (k : ℝ) * α by field_simp,
    ← lintegral_const_mul'' _ (hf.restrict.eNorm.pow_const q)]

/-- Coincidence $\dot{K}^{0, q}_q(\mathbb{Q}_p^n) = L^q(\mathbb{Q}_p^n)$ for $n \ge 1$ and
$0 < q < \infty$. -/
theorem padicHomHerzENorm_zero_diag_eq_eLpNorm [NeZero n] {q : ℝ} (hq : 0 < q)
    {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : (Fin n → ℚ_[p]) → E} (hf : AEStronglyMeasurable f (padicVecHaar p n)) :
    padicHomHerzENorm p n 0 q q f = eLpNorm f (ENNReal.ofReal q) (padicVecHaar p n) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hpow : padicHomHerzENorm p n 0 q q f ^ q =
      eLpNorm f (ENNReal.ofReal q) (padicVecHaar p n) ^ q := by
    have hdiag := padicHomHerzENorm_diag_eq_lintegral p n 0 hq hf
    rw [zero_div] at hdiag
    rw [hdiag, restrict_compl_singleton,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf, ENNReal.toReal_ofReal hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
    · simp [hx0]
    · simp
  calc padicHomHerzENorm p n 0 q q f
    _ = (padicHomHerzENorm p n 0 q q f ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    _ = (eLpNorm f (ENNReal.ofReal q) (padicVecHaar p n) ^ q) ^ (1 / q) := by rw [hpow]
    _ = eLpNorm f (ENNReal.ofReal q) (padicVecHaar p n) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Coincidence
$M\dot{K}^{\alpha, 0}_{r, q}(\mathbb{Q}_p^n) = \dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$
at Morrey index $\lambda = 0$ (`main.tex` line 91). -/
theorem padicMorreyHerzENorm_zero_lam_eq_padicHomHerzENorm (α : ℝ) {r : ℝ} (hr : 0 < r)
    (q : ℝ) {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    padicMorreyHerzENorm p n α r q 0 f = padicHomHerzENorm p n α r q f := by
  let u : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
    eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p n).restrict (padicOriginSphere p n k))
  have htsum : (⨆ k₀ : ℤ, ∑' k : ℤ, if k ≤ k₀ then u k ^ r else 0) = ∑' k : ℤ, u k ^ r := by
    refine le_antisymm (iSup_le fun k₀ ↦ _root_.tsum_le_tsum fun k ↦ by
      split_ifs <;> simp) ?_
    rw [_root_.tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    by_cases hs : s.Nonempty
    · refine le_trans ?_ (le_iSup (fun k₀ : ℤ ↦ ∑' k : ℤ, if k ≤ k₀ then u k ^ r else 0)
        (s.max' hs))
      calc ∑ k ∈ s, u k ^ r
        _ = ∑ k ∈ s, (if k ≤ s.max' hs then u k ^ r else 0) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [s.le_max' k hk]
        _ ≤ ∑' k : ℤ, (if k ≤ s.max' hs then u k ^ r else 0) :=
            _root_.sum_le_tsum s
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact bot_le
  have htrunc : ∀ k₀ : ℤ, padicMorreyHerzTruncENorm p n α r q 0 k₀ f =
      (∑' k : ℤ, if k ≤ k₀ then u k ^ r else 0) ^ (1 / r) := by
    intro k₀
    have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
    have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
    rw [padicMorreyHerzTruncENorm_def, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      eFamLpNorm_eq_tsum hr0 hr_top, ENNReal.toReal_ofReal hr.le]
    congr 1
    refine tsum_congr fun k ↦ ?_
    split_ifs
    · rfl
    · exact ENNReal.zero_rpow_of_pos hr
  rw [padicMorreyHerzENorm_def, padicHomHerzENorm_eq_tsum p n α hr q f]
  simp_rw [htrunc]
  let φ := (ENNReal.strictMono_rpow_of_pos (one_div_pos.mpr hr)).orderIsoOfSurjective _
    (ENNReal.rpow_left_bijective (one_div_pos.mpr hr).ne').2
  change (⨆ k₀ : ℤ, φ (∑' k : ℤ, if k ≤ k₀ then u k ^ r else 0)) = φ (∑' k : ℤ, u k ^ r)
  rw [← φ.map_iSup, htsum]

/-- Membership coincidence $M\dot{K}^{\alpha, 0}_{r, q}(\mathbb{Q}_p^n) =
\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ at $\lambda = 0$. -/
theorem memPadicMorreyHerz_zero_lam_iff (α : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ)
    {E : Type*} [TopologicalSpace E] [ENorm E] (f : (Fin n → ℚ_[p]) → E) :
    MemPadicMorreyHerz p n α r q 0 f ↔ MemPadicHomHerz p n α r q f := by
  rw [memPadicMorreyHerz_def, memPadicHomHerz_def,
    padicMorreyHerzENorm_zero_lam_eq_padicHomHerzENorm p n α hr q f]

end Coincidences

section Completeness

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [NeZero n] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma eFamLpNorm_le_liminf {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q : ℝ≥0∞} {u : ι → ℝ≥0∞} {v : ℕ → ι → ℝ≥0∞}
    (hlim : ∀ i, u i ≤ atTop.liminf fun m ↦ v m i) :
    eFamLpNorm q u ≤ atTop.liminf fun m ↦ eFamLpNorm q (v m) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [eFamLpNorm_exponent_top]
    exact iSup_le fun i ↦ (hlim i).trans (liminf_le_liminf (.of_forall fun m ↦ le_iSup (v m) i))
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpow_liminf {r : ℝ} (hr : 0 < r) (w : ℕ → ℝ≥0∞) :
        (atTop.liminf w) ^ r = atTop.liminf fun m ↦ w m ^ r := by
      have hmono := ENNReal.strictMono_rpow_of_pos hr
      have hsurj := (ENNReal.rpow_left_bijective hr.ne').2
      exact (hmono.orderIsoOfSurjective _ hsurj).liminf_apply (f := atTop) (u := w)
        (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault)
    simp only [eFamLpNorm_eq_tsum hq0 hq_top]
    have hpow : ∑' i : ι, u i ^ q.toReal ≤ atTop.liminf fun m ↦ ∑' i : ι, v m i ^ q.toReal := by
      simp_rw [← lintegral_count (α := ι)]
      calc ∫⁻ i, u i ^ q.toReal ∂Measure.count
        _ ≤ ∫⁻ i, atTop.liminf (fun m ↦ v m i ^ q.toReal) ∂Measure.count :=
            lintegral_mono fun i ↦
              (ENNReal.rpow_le_rpow (hlim i) hqr.le).trans_eq (hpow_liminf hqr _)
        _ ≤ atTop.liminf fun m ↦ ∫⁻ i, v m i ^ q.toReal ∂Measure.count :=
            lintegral_liminf_le fun _ ↦ Measurable.of_discrete
    exact (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq
      (hpow_liminf (one_div_pos.mpr hqr) _)

private lemma exists_ae_limit_of_sphere_cauchy
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {q : ℝ} (hq : 1 ≤ q) {w : ℤ → ℝ≥0∞} (hw_pos : ∀ k, 0 < w k) (hw_top : ∀ k, w k ≠ ∞)
    {f : ℕ → (Fin n → ℚ_[p]) → E} (hmeas : ∀ m, AEStronglyMeasurable (f m) (padicVecHaar p n))
    {B : ℕ → ℝ≥0∞} (hB : ∑' i, B i ≠ ∞)
    (h_cau : ∀ k : ℤ, ∀ N m₁ m₂ : ℕ, N ≤ m₁ → N ≤ m₂ →
      w k * eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤ B N) :
    ∃ f_lim : (Fin n → ℚ_[p]) → E, AEStronglyMeasurable f_lim (padicVecHaar p n) ∧
      ∀ k : ℤ, ∀ m₁ : ℕ,
        eLpNorm (f m₁ - f_lim) (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤
          atTop.liminf fun m₂ ↦ eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k)) := by
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hae_k (k : ℤ) : ∀ᵐ x ∂(padicVecHaar p n).restrict (padicOriginSphere p n k),
      ∃ l : E, Tendsto (fun m ↦ f m x) atTop (𝓝 l) := by
    let B' : ℕ → ℝ≥0∞ := fun N ↦ (w k)⁻¹ * (B N + (1 / 2) ^ N)
    have hB' : ∑' N, B' N ≠ ∞ := by
      dsimp only [B']
      rw [ENNReal.tsum_mul_left, _root_.tsum_add]
      refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hw_pos k).ne')
        (ENNReal.add_ne_top.mpr ⟨hB, ?_⟩)
      exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (fun m ↦ (hmeas m).restrict) hq1 hB'
      fun N m₁ m₂ hm₁ hm₂ ↦ ?_
    have hle := h_cau k N m₁ m₂ hm₁ hm₂
    calc eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k))
      _ = (w k)⁻¹ * (w k * eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (hw_pos k).ne' (hw_top k), one_mul]
      _ ≤ (w k)⁻¹ * B N := by gcongr
      _ < (w k)⁻¹ * (B N + (1 / 2) ^ N) := by
          refine ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr (hw_top k))
            (ENNReal.inv_ne_top.mpr (hw_pos k).ne') ?_
          have hBN : B N ≠ ∞ := _root_.ne_top_of_tsum_ne_top hB N
          exact ENNReal.lt_add_right hBN (ENNReal.pow_pos (by norm_num) N).ne'
  have hae : ∀ᵐ x ∂padicVecHaar p n, ∃ l : E, Tendsto (fun m ↦ f m x) atTop (𝓝 l) := by
    have hcompl : padicVecHaar p n =
        (padicVecHaar p n).restrict ({0} : Set (Fin n → ℚ_[p]))ᶜ :=
      (restrict_compl_singleton (0 : Fin n → ℚ_[p])).symm
    rw [hcompl, ← iUnion_padicOriginSphere_eq_compl_zero]
    exact (ae_restrict_iUnion_iff (padicOriginSphere p n) _).mpr hae_k
  obtain ⟨f_lim, hf_meas, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hmeas hae
  refine ⟨f_lim, hf_meas.aestronglyMeasurable, fun k m₁ ↦ ?_⟩
  have hlim_k : ∀ᵐ x ∂(padicVecHaar p n).restrict (padicOriginSphere p n k),
      Tendsto (fun m₂ ↦ f m₂ x) atTop (𝓝 (f_lim x)) :=
    ae_restrict_of_ae hlim
  refine Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m₂ ↦ ((hmeas m₁).sub (hmeas m₂)).restrict)
    (f m₁ - f_lim) ((hmeas m₁).restrict.sub hf_meas.aestronglyMeasurable.restrict) ?_
  filter_upwards [hlim_k] with x hx
  simpa only [Pi.sub_apply, sub_eq_add_neg] using tendsto_const_nhds.add hx.neg

/-- **Banach completeness for homogeneous $p$-adic Herz spaces** (`1 ≤ r, q`, `n ≥ 1`). -/
theorem cauchy_complete_padicHomHerzENorm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (α : ℝ) {r q : ℝ} (hr : 1 ≤ r) (hq : 1 ≤ q) {f : ℕ → (Fin n → ℚ_[p]) → E}
    (hf : ∀ m, MemPadicHomHerz p n α r q (f m)) {B : ℕ → ℝ≥0∞} (hB : ∑' i, B i ≠ ∞)
    (h_cau : ∀ N m₁ m₂ : ℕ, N ≤ m₁ → N ≤ m₂ →
      padicHomHerzENorm p n α r q (f m₁ - f m₂) < B N) :
    ∃ f_lim : (Fin n → ℚ_[p]) → E, MemPadicHomHerz p n α r q f_lim ∧
      Tendsto (fun m ↦ padicHomHerzENorm p n α r q (f m - f_lim)) atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let w : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α))
  have hw_pos : ∀ k : ℤ, 0 < w k := fun k ↦ ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)
  have hw_top : ∀ k : ℤ, w k ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  obtain ⟨f_lim, hf_meas, hfatou⟩ := exists_ae_limit_of_sphere_cauchy p n hq hw_pos hw_top
    (fun m ↦ (hf m).aestronglyMeasurable p n) hB
    fun k N m₁ m₂ hm₁ hm₂ ↦
      (le_padicHomHerzENorm p n α hr_pos q (f m₁ - f m₂) k).trans (h_cau N m₁ m₂ hm₁ hm₂).le
  have htendsto : Tendsto (fun m ↦ padicHomHerzENorm p n α r q (f m - f_lim)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hB)
      ε hε
    refine ⟨N, fun m₁ hm₁ ↦ ?_⟩
    have hstep : ∀ k : ℤ,
        w k * eLpNorm (f m₁ - f_lim) (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤
        atTop.liminf fun m₂ ↦ w k * eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k)) := by
      intro k
      calc w k * eLpNorm (f m₁ - f_lim) (ENNReal.ofReal q)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k))
        _ ≤ w k * atTop.liminf fun m₂ ↦ eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
              ((padicVecHaar p n).restrict (padicOriginSphere p n k)) := by
            gcongr
            exact hfatou k m₁
        _ = atTop.liminf fun m₂ ↦ w k * eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
              ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
            (ENNReal.liminf_const_mul_of_ne_top (hw_top k)).symm
    exact (eFamLpNorm_le_liminf hstep).trans <|
      liminf_le_of_frequently_le' (frequently_atTop.mpr fun N₁ ↦ ⟨max N N₁, le_max_right _ _,
        (h_cau N m₁ (max N N₁) hm₁ (le_max_left _ _)).le.trans (hN N le_rfl)⟩)
  have hf_fin : padicHomHerzENorm p n α r q f_lim < ∞ := by
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htendsto 1 zero_lt_one
    have hadd : f_lim = -(f N - f_lim) + f N := by abel
    calc padicHomHerzENorm p n α r q f_lim
      _ = padicHomHerzENorm p n α r q (-(f N - f_lim) + f N) := by rw [← hadd]
      _ ≤ padicHomHerzENorm p n α r q (-(f N - f_lim)) + padicHomHerzENorm p n α r q (f N) :=
          padicHomHerzENorm_add_le p n α hr hq _ _
      _ = padicHomHerzENorm p n α r q (f N - f_lim) + padicHomHerzENorm p n α r q (f N) := by
          rw [padicHomHerzENorm_neg]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨(hN N le_rfl).trans_lt ENNReal.one_lt_top, (hf N).2⟩
  exact ⟨f_lim, (memPadicHomHerz_iff p n hr_pos hq_pos f_lim).mpr ⟨hf_meas, hf_fin⟩, htendsto⟩

/-- **Banach completeness for homogeneous $p$-adic Morrey-Herz spaces** (`1 ≤ r, q`, `n ≥ 1`). -/
theorem cauchy_complete_padicMorreyHerzENorm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (α : ℝ) {r q : ℝ} (hr : 1 ≤ r) (hq : 1 ≤ q) (lam : ℝ) {f : ℕ → (Fin n → ℚ_[p]) → E}
    (hf : ∀ m, MemPadicMorreyHerz p n α r q lam (f m)) {B : ℕ → ℝ≥0∞} (hB : ∑' i, B i ≠ ∞)
    (h_cau : ∀ N m₁ m₂ : ℕ, N ≤ m₁ → N ≤ m₂ →
      padicMorreyHerzENorm p n α r q lam (f m₁ - f m₂) < B N) :
    ∃ f_lim : (Fin n → ℚ_[p]) → E, MemPadicMorreyHerz p n α r q lam f_lim ∧
      Tendsto (fun m ↦ padicMorreyHerzENorm p n α r q lam (f m - f_lim)) atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let w : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * lam)) * ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α))
  have hw_pos : ∀ k : ℤ, 0 < w k := fun k ↦ ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
  have hw_top : ∀ k : ℤ, w k ≠ ∞ := fun _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨f_lim, hf_meas, hfatou⟩ := exists_ae_limit_of_sphere_cauchy p n hq hw_pos hw_top
    (fun m ↦ (hf m).aestronglyMeasurable p n) hB
    fun k N m₁ m₂ hm₁ hm₂ ↦ by
      dsimp only [w]
      rw [mul_assoc]
      exact (le_padicMorreyHerzENorm p n α hr_pos q lam (f m₁ - f m₂) k).trans
        (h_cau N m₁ m₂ hm₁ hm₂).le
  have htendsto :
      Tendsto (fun m ↦ padicMorreyHerzENorm p n α r q lam (f m - f_lim)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hB)
      ε hε
    refine ⟨N, fun m₁ hm₁ ↦ ?_⟩
    have htrunc_le : ∀ k₀ : ℤ,
        padicMorreyHerzTruncENorm p n α r q lam k₀ (f m₁ - f_lim) ≤ B N := by
      intro k₀
      let c₀ : ℝ≥0∞ := ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam))
      have hc₀_top : c₀ ≠ ∞ := ENNReal.ofReal_ne_top
      have hstep : ∀ k : ℤ,
          (if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm (f m₁ - f_lim) (ENNReal.ofReal q)
              ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0) ≤
          atTop.liminf fun m₂ ↦ if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
              ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0 := by
        intro k
        by_cases hk : k ≤ k₀
        · simp only [hk, ↓reduceIte]
          calc ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                eLpNorm (f m₁ - f_lim) (ENNReal.ofReal q)
                  ((padicVecHaar p n).restrict (padicOriginSphere p n k))
            _ ≤ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                  atTop.liminf fun m₂ ↦ eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
                    ((padicVecHaar p n).restrict (padicOriginSphere p n k)) := by
                gcongr
                exact hfatou k m₁
            _ = atTop.liminf fun m₂ ↦ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                  eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
                    ((padicVecHaar p n).restrict (padicOriginSphere p n k)) :=
                (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
        · simp [hk]
      rw [padicMorreyHerzTruncENorm_def]
      calc c₀ * eFamLpNorm (ENNReal.ofReal r) (fun k : ℤ ↦ if k ≤ k₀ then
              ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                eLpNorm (f m₁ - f_lim) (ENNReal.ofReal q)
                  ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0)
        _ ≤ c₀ * atTop.liminf (fun m₂ ↦ eFamLpNorm (ENNReal.ofReal r) (fun k : ℤ ↦
              if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
                eLpNorm (f m₁ - f m₂) (ENNReal.ofReal q)
                  ((padicVecHaar p n).restrict (padicOriginSphere p n k)) else 0)) := by
            gcongr
            exact eFamLpNorm_le_liminf hstep
        _ = atTop.liminf (fun m₂ ↦ padicMorreyHerzTruncENorm p n α r q lam k₀ (f m₁ - f m₂)) := by
            simp_rw [padicMorreyHerzTruncENorm_def]
            exact (ENNReal.liminf_const_mul_of_ne_top hc₀_top).symm
        _ ≤ B N := liminf_le_of_frequently_le' (frequently_atTop.mpr fun N₁ ↦ ⟨max N N₁,
            le_max_right _ _, (padicMorreyHerzTruncENorm_le p n α r q lam k₀
              (f m₁ - f (max N N₁))).trans (h_cau N m₁ (max N N₁) hm₁ (le_max_left _ _)).le⟩)
    exact (iSup_le htrunc_le).trans (hN N le_rfl)
  have hf_fin : padicMorreyHerzENorm p n α r q lam f_lim < ∞ := by
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htendsto 1 zero_lt_one
    have hadd : f_lim = -(f N - f_lim) + f N := by abel
    calc padicMorreyHerzENorm p n α r q lam f_lim
      _ = padicMorreyHerzENorm p n α r q lam (-(f N - f_lim) + f N) := by rw [← hadd]
      _ ≤ padicMorreyHerzENorm p n α r q lam (-(f N - f_lim)) +
            padicMorreyHerzENorm p n α r q lam (f N) :=
          padicMorreyHerzENorm_add_le p n α hr hq lam _ _
      _ = padicMorreyHerzENorm p n α r q lam (f N - f_lim) +
            padicMorreyHerzENorm p n α r q lam (f N) := by
          rw [padicMorreyHerzENorm_neg]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨(hN N le_rfl).trans_lt ENNReal.one_lt_top, (hf N).2⟩
  exact ⟨f_lim, (memPadicMorreyHerz_iff p n hr_pos hq_pos f_lim).mpr ⟨hf_meas, hf_fin⟩, htendsto⟩

end Completeness

end Papers.arxiv_2003_02009
