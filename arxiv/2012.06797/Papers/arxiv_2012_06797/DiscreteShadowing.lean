module

public import PaperLib.Dynamics.NonautonomousDichotomy.Discrete

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete-Time Nonautonomous Dichotomies and Quasi-Shadowing

Discrete-time generalized $(\mu, \nu)$-trichotomies, backward range-equivalence evolution
operators, adapted discrete Lyapunov norms, and discrete-time quasi-shadowing and shadowing on
Banach spaces. For the Green sum with $A_m y_m + f_m(y_m + w_m) - y_{m+1}$, projections $P^i_{m+1}$,
and weights $\nu_{m+1}^d$, Lipschitz and pseudo-orbit bounds use $\mu_{n+1}^\lambda \nu_{n+1}^d$,
the central residual lies in $\mathrm{Im}\,P^3_{n+1}$ with bound $C\delta(2D+1)$, and
$\nu_n^d$-weighted hypotheses are recovered whenever $\nu_{n+1} \le K\nu_n$.

## Main declarations

- `IsDiscreteMuRate`, `IsDiscreteMuRate.of_isDiscreteGrowthRate`, `IsRangeEquiv`,
  `isRangeEquiv_of_bijective`, `discreteTrichotomyBack`,
  `discreteEvol_comp_discreteTrichotomyBack`, `eq_discreteTrichotomyBack_of_comp`,
  `discreteTrichotomyBack_comp`, `A_comp_discreteTrichotomyBack_succ`, `HasDiscreteTrichotomyWith`,
  `HasDiscreteTrichotomyWith.opNorm_P₁_le`, `HasDiscreteTrichotomyWith.opNorm_P₂_le`,
  `HasDiscreteTrichotomyWith.opNorm_P₃_le_mul`, `adaptedDiscreteTrichotomyNorm`,
  `norm_le_adaptedDiscreteTrichotomyNorm_of_mem_range`,
  `norm_id_sub_P₃_le_adaptedDiscreteTrichotomyNorm`, `norm_le_adaptedDiscreteTrichotomyNorm`,
  `adaptedDiscreteTrichotomyNorm_fwd_proj_le`, `adaptedDiscreteTrichotomyNorm_bwd_proj_le`,
  `discrete_quasiShadowing`, `discrete_quasiShadowing_nu`,
  `discrete_quasiShadowing_of_bounded_nu_ratio`, `discrete_shadowing`, `discrete_linear_shadowing`,
  `exists_threeWay_discreteTrichotomy`, `not_hasDiscreteTrichotomyWith_id_of_P₃_eq_zero`.

## Source correspondence

`arXiv:2012.06797v1`, Section 6 (lines 804–1179): equations (6.1)–(6.9), Lemma 6.1, Theorem 6.2,
and Remark 6.5.

## Formalization notes

In Section 6, equations (6.6) and (6.8) write $\nu_n^d$ instead of $\nu_{n+1}^d$, lines 934 and
937–939 omit $(\mathcal{T}\mathbf{z})_0$ and write $\mathcal{A}(n, m) P^i_m$ instead of
$\mathcal{A}(n, m+1) P^i_{m+1}$, and line 910 writes $\mathrm{Im}\,P^3_n$ instead of
$\mathrm{Im}\,P^3_{n+1}$. The theorems below use the corrected target-time indices, and
`discrete_quasiShadowing_of_bounded_nu_ratio` recovers the $\nu_n^d$-weighted hypotheses whenever
$\nu_{n+1} \le K\nu_n$.
-/

public section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2012_06797

/-! ### 1. Discrete growth rates -/

section DiscreteMuRate

/-- Discrete growth rate (`arXiv:2012.06797v1`, lines 813–814): `StrictMono μ`, `1 ≤ μ 0`,
`μ → +∞`. -/
@[expose] def IsDiscreteMuRate (μ : ℕ → ℝ) : Prop :=
  StrictMono μ ∧ 1 ≤ μ 0 ∧ Tendsto μ atTop atTop

lemma isDiscreteMuRate_def (μ : ℕ → ℝ) :
    IsDiscreteMuRate μ = (StrictMono μ ∧ 1 ≤ μ 0 ∧ Tendsto μ atTop atTop) := rfl

lemma isDiscreteMuRate_iff {μ : ℕ → ℝ} :
    IsDiscreteMuRate μ ↔ StrictMono μ ∧ 1 ≤ μ 0 ∧ Tendsto μ atTop atTop := Iff.rfl

/-- Every `Dynamics.IsDiscreteGrowthRate` satisfies `IsDiscreteMuRate`. -/
theorem IsDiscreteMuRate.of_isDiscreteGrowthRate {μ : ℕ → ℝ}
    (hμ : Dynamics.IsDiscreteGrowthRate μ) : IsDiscreteMuRate μ :=
  ⟨hμ.strictMono, hμ.apply_zero ▸ le_rfl, hμ.tendsto_atTop⟩

namespace IsDiscreteMuRate

variable {μ : ℕ → ℝ}
lemma strictMono (hμ : IsDiscreteMuRate μ) : StrictMono μ := hμ.1
lemma tendsto_atTop (hμ : IsDiscreteMuRate μ) : Tendsto μ atTop atTop := hμ.2.2
lemma lt_of_lt (hμ : IsDiscreteMuRate μ) {m n : ℕ} (h : m < n) : μ m < μ n := hμ.strictMono h
lemma le_of_le (hμ : IsDiscreteMuRate μ) {m n : ℕ} (h : m ≤ n) : μ m ≤ μ n :=
  hμ.strictMono.monotone h
lemma one_le (hμ : IsDiscreteMuRate μ) (n : ℕ) : 1 ≤ μ n :=
  hμ.2.1.trans (hμ.le_of_le (Nat.zero_le n))
lemma pos (hμ : IsDiscreteMuRate μ) (n : ℕ) : 0 < μ n := zero_lt_one.trans_le (hμ.one_le n)
lemma rpow_lt_rpow (hμ : IsDiscreteMuRate μ) {m n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hmn : m < n) :
    μ m ^ lam < μ n ^ lam := Real.rpow_lt_rpow (hμ.pos m).le (hμ.lt_of_lt hmn) hlam
lemma rpow_le_rpow (hμ : IsDiscreteMuRate μ) {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hmn : m ≤ n) :
    μ m ^ lam ≤ μ n ^ lam := Real.rpow_le_rpow (hμ.pos m).le (hμ.le_of_le hmn) hlam
lemma rpow_pos (hμ : IsDiscreteMuRate μ) (n : ℕ) (lam : ℝ) : 0 < μ n ^ lam :=
  Real.rpow_pos_of_pos (hμ.pos n) lam
lemma rpow_sub_pos (hμ : IsDiscreteMuRate μ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < μ (n + 1) ^ lam - μ n ^ lam :=
  _root_.sub_pos.mpr (hμ.rpow_lt_rpow hlam (Nat.lt_succ_self n))

/-- For `lam > 0`, `1 / μ n ^ lam → 0` as `n → ∞`. -/
theorem tendsto_inv_rpow_atTop (hμ : IsDiscreteMuRate μ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ 1 / μ n ^ lam) atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop hlam).comp hμ.tendsto_atTop).congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [Real.rpow_neg (hμ.pos n).le, inv_eq_one_div]

/-- Telescoping summability of `k ↦ 1 / μ (n + k) ^ lam - 1 / μ (n + k + 1) ^ lam`. -/
theorem hasSum_inv_rpow_sub (hμ : IsDiscreteMuRate μ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / μ (n + k) ^ lam - 1 / μ (n + k + 1) ^ lam) (1 / μ n ^ lam) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ K : ℕ, ∑ k ∈ Finset.range K, (1 / μ (n + k) ^ lam - 1 / μ (n + k + 1) ^ lam) =
        1 / μ n ^ lam - 1 / μ (n + K) ^ lam := fun K ↦ by
      simpa only [← Nat.add_assoc, Nat.add_zero] using
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / μ (n + k) ^ lam) K
    simp_rw [hsum]; simpa only [sub_zero] using tendsto_const_nhds.sub (((hμ.tendsto_inv_rpow_atTop
      hlam).comp (tendsto_add_atTop_nat n)).congr fun k ↦ by simp [Nat.add_comm])
  · exact fun k ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (hμ.rpow_pos _ lam)
      (hμ.rpow_le_rpow hlam.le (Nat.le_succ _)))

end IsDiscreteMuRate
end DiscreteMuRate

/-! ### 2. Range equivalence and backward discrete evolution -/

section RangeEquivAndBack

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `L : X →L[ℝ] X` restricts to a topological linear isomorphism from `Im P₁` onto `Im P₂`. -/
@[expose] def IsRangeEquiv (L P₁ P₂ : X →L[ℝ] X) : Prop :=
  ∃ e : LinearMap.range (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.range (P₂ : X →ₗ[ℝ] X),
    ∀ v : LinearMap.range (P₁ : X →ₗ[ℝ] X), (e v : X) = L v

lemma isRangeEquiv_def (L P₁ P₂ : X →L[ℝ] X) : IsRangeEquiv L P₁ P₂ =
    (∃ e : LinearMap.range (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.range (P₂ : X →ₗ[ℝ] X),
      ∀ v : LinearMap.range (P₁ : X →ₗ[ℝ] X), (e v : X) = L v) := rfl

lemma isRangeEquiv_iff {L P₁ P₂ : X →L[ℝ] X} : IsRangeEquiv L P₁ P₂ ↔
    ∃ e : LinearMap.range (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.range (P₂ : X →ₗ[ℝ] X),
      ∀ v : LinearMap.range (P₁ : X →ₗ[ℝ] X), (e v : X) = L v := Iff.rfl

lemma isRangeEquiv_id (P : X →L[ℝ] X) : IsRangeEquiv (ContinuousLinearMap.id ℝ X) P P :=
  ⟨ContinuousLinearEquiv.refl ℝ _, fun _ ↦ rfl⟩

lemma IsRangeEquiv.comp {L₁ L₂ P₁ P₂ P₃ : X →L[ℝ] X} (h₂ : IsRangeEquiv L₂ P₂ P₃)
    (h₁ : IsRangeEquiv L₁ P₁ P₂) : IsRangeEquiv (L₂.comp L₁) P₁ P₃ := by
  rcases h₁ with ⟨e₁, he₁⟩; rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun v ↦ by simp [he₂ (e₁ v), he₁ v]⟩

/-- Bounded inverse theorem on ranges of continuous idempotents in a Banach space. -/
theorem isRangeEquiv_of_bijective [CompleteSpace X] {L P₁ P₂ : X →L[ℝ] X}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂)
    (hbij : BijOn L (LinearMap.range (P₁ : X →ₗ[ℝ] X)) (LinearMap.range (P₂ : X →ₗ[ℝ] X))) :
    IsRangeEquiv L P₁ P₂ := by
  have hc : ∀ P : X →L[ℝ] X, IsIdempotentElem P →
      CompleteSpace (LinearMap.range (P : X →ₗ[ℝ] X)) := fun P hP ↦
    ((show (LinearMap.range (P : X →ₗ[ℝ] X) : Set X) = LinearMap.ker ((ContinuousLinearMap.id ℝ
      X - P : X →L[ℝ] X) : X →ₗ[ℝ] X) from Set.ext fun x ↦ by
        simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
        exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (DFunLike.congr_fun hP y).symm, fun hx ↦ ⟨x, hx.symm⟩⟩) ▸
      (ContinuousLinearMap.id ℝ X - P).isClosed_ker).completeSpace_coe
  have := hc P₁ hP₁; have := hc P₂ hP₂
  let fwd := (L.comp (LinearMap.range (P₁ : X →ₗ[ℝ] X)).subtypeL).codRestrict
    (LinearMap.range (P₂ : X →ₗ[ℝ] X)) fun v ↦ hbij.mapsTo v.2
  refine ⟨ContinuousLinearEquiv.ofBijective fwd (LinearMap.ker_eq_bot.mpr fun v₁ v₂ hv ↦
    Subtype.ext (hbij.injOn v₁.2 v₂.2 (congrArg Subtype.val hv))) (LinearMap.range_eq_top.mpr
      fun w ↦ by obtain ⟨x, hx, hxw⟩ := hbij.surjOn w.2; exact ⟨⟨x, hx⟩, Subtype.ext hxw⟩),
    fun _ ↦ rfl⟩

/-- Backward discrete evolution operator `\mathcal{A}(m, n) P₂ n` for `m ≤ n`. -/
@[expose] noncomputable def discreteTrichotomyBack (A P₂ : ℕ → X →L[ℝ] X) (m n : ℕ) :
    X →L[ℝ] X := by
  classical
  exact if h : m ≤ n ∧ IsRangeEquiv (Dynamics.discreteEvol A n m) (P₂ m) (P₂ n) then
    ((LinearMap.range (P₂ m : X →ₗ[ℝ] X)).subtypeL.comp ((Classical.choose h.2).symm : _ →L[ℝ]
      _)).comp ((P₂ n).codRestrict (LinearMap.range (P₂ n : X →ₗ[ℝ] X)) fun x ↦ ⟨x, rfl⟩) else 0

lemma discreteTrichotomyBack_def (A P₂ : ℕ → X →L[ℝ] X) (m n : ℕ) :
    discreteTrichotomyBack A P₂ m n = by
      classical
      exact if h : m ≤ n ∧ IsRangeEquiv (Dynamics.discreteEvol A n m) (P₂ m) (P₂ n) then
        ((LinearMap.range (P₂ m : X →ₗ[ℝ] X)).subtypeL.comp ((Classical.choose h.2).symm :
          _ →L[ℝ] _)).comp ((P₂ n).codRestrict (LinearMap.range (P₂ n : X →ₗ[ℝ] X))
          fun x ↦ ⟨x, rfl⟩) else 0 := rfl

lemma discreteTrichotomyBack_apply_mem_range (A P₂ : ℕ → X →L[ℝ] X) (m n : ℕ) (x : X) :
    discreteTrichotomyBack A P₂ m n x ∈ LinearMap.range (P₂ m : X →ₗ[ℝ] X) := by
  classical
  rw [discreteTrichotomyBack_def]; split_ifs
  exacts [Submodule.coe_mem _, Submodule.zero_mem _]

/-- Left inverse relation: `discreteEvol A n m ∘ discreteTrichotomyBack A P₂ m n = P₂ n`. -/
theorem discreteEvol_comp_discreteTrichotomyBack {A P₂ : ℕ → X →L[ℝ] X} {m n : ℕ}
    (hmn : m ≤ n) (hiso : IsRangeEquiv (Dynamics.discreteEvol A n m) (P₂ m) (P₂ n)) :
    (Dynamics.discreteEvol A n m).comp (discreteTrichotomyBack A P₂ m n) = P₂ n := by
  classical
  have h : m ≤ n ∧ IsRangeEquiv (Dynamics.discreteEvol A n m) (P₂ m) (P₂ n) := ⟨hmn, hiso⟩
  ext x; rw [ContinuousLinearMap.comp_apply, discreteTrichotomyBack_def,
    dite_eq_left_of_eq_true (eq_true h)]
  change Dynamics.discreteEvol A n m ((Classical.choose h.2).symm ⟨P₂ n x, x, rfl⟩ : X) = P₂ n x
  rw [← Classical.choose_spec h.2 ((Classical.choose h.2).symm _),
    (Classical.choose h.2).apply_symm_apply]

/-- Uniqueness of `discreteTrichotomyBack A P₂ m n`. -/
theorem eq_discreteTrichotomyBack_of_comp {A P₂ : ℕ → X →L[ℝ] X} {m n : ℕ} {B : X →L[ℝ] X}
    (hmn : m ≤ n) (hiso : IsRangeEquiv (Dynamics.discreteEvol A n m) (P₂ m) (P₂ n))
    (hrange : ∀ x : X, B x ∈ LinearMap.range (P₂ m : X →ₗ[ℝ] X))
    (hcomp : (Dynamics.discreteEvol A n m).comp B = P₂ n) :
    B = discreteTrichotomyBack A P₂ m n := by
  rcases hiso with ⟨e, he⟩; have hb := discreteEvol_comp_discreteTrichotomyBack hmn ⟨e, he⟩
  ext x; refine congrArg Subtype.val (e.injective (Subtype.ext (show (e ⟨B x, hrange x⟩ : X) =
    (e ⟨discreteTrichotomyBack A P₂ m n x, discreteTrichotomyBack_apply_mem_range A P₂ m n x⟩ :
      X) by rw [he, he]; exact (DFunLike.congr_fun hcomp x).trans (DFunLike.congr_fun hb x).symm)))

@[simp, grind =] lemma discreteTrichotomyBack_self (A P₂ : ℕ → X →L[ℝ] X) (n : ℕ) :
    discreteTrichotomyBack A P₂ n n = P₂ n := by
  symm; refine eq_discreteTrichotomyBack_of_comp le_rfl ?_ (fun x ↦ ⟨x, rfl⟩)
    (by rw [Dynamics.discreteEvol_self, ContinuousLinearMap.id_comp])
  rw [Dynamics.discreteEvol_self]; exact isRangeEquiv_id (P₂ n)

lemma P₂_comp_discreteTrichotomyBack {A P₂ : ℕ → X →L[ℝ] X} {m n : ℕ}
    (hPm : IsIdempotentElem (P₂ m)) :
    (P₂ m).comp (discreteTrichotomyBack A P₂ m n) = discreteTrichotomyBack A P₂ m n := by
  ext x; obtain ⟨u, hu⟩ := discreteTrichotomyBack_apply_mem_range A P₂ m n x
  rw [ContinuousLinearMap.comp_apply, ← hu]; exact DFunLike.congr_fun hPm u

/-- Backward cocycle law for `discreteTrichotomyBack` when `m ≤ n ≤ k`. -/
theorem discreteTrichotomyBack_comp {A P₂ : ℕ → X →L[ℝ] X} {m n k : ℕ}
    (hmn : m ≤ n) (hnk : n ≤ k) (hPn : IsIdempotentElem (P₂ n))
    (hiso₁ : IsRangeEquiv (Dynamics.discreteEvol A n m) (P₂ m) (P₂ n))
    (hiso₂ : IsRangeEquiv (Dynamics.discreteEvol A k n) (P₂ n) (P₂ k)) :
    (discreteTrichotomyBack A P₂ m n).comp (discreteTrichotomyBack A P₂ n k) =
      discreteTrichotomyBack A P₂ m k := by
  refine eq_discreteTrichotomyBack_of_comp (le_trans hmn hnk) (Dynamics.discreteEvol_comp A hnk hmn
    ▸ hiso₂.comp hiso₁) (fun _ ↦ discreteTrichotomyBack_apply_mem_range A P₂ m n _) ?_
  rw [← Dynamics.discreteEvol_comp A hnk hmn, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (Dynamics.discreteEvol A n m),
    discreteEvol_comp_discreteTrichotomyBack hmn hiso₁, P₂_comp_discreteTrichotomyBack hPn,
    discreteEvol_comp_discreteTrichotomyBack hnk hiso₂]

lemma discreteTrichotomyBack_comp_P₂ {A P₂ : ℕ → X →L[ℝ] X} {m n : ℕ}
    (hPn : IsIdempotentElem (P₂ n)) :
    (discreteTrichotomyBack A P₂ m n).comp (P₂ n) = discreteTrichotomyBack A P₂ m n := by
  classical
  by_cases h : m ≤ n ∧ IsRangeEquiv (Dynamics.discreteEvol A n m) (P₂ m) (P₂ n)
  · refine eq_discreteTrichotomyBack_of_comp h.1 h.2 (fun x ↦
      discreteTrichotomyBack_apply_mem_range A P₂ m n (P₂ n x)) ?_
    rw [← ContinuousLinearMap.comp_assoc, discreteEvol_comp_discreteTrichotomyBack h.1 h.2]
    exact hPn
  · rw [discreteTrichotomyBack_def, dite_eq_right_of_eq_false (eq_false h),
      ContinuousLinearMap.zero_comp]

private lemma comp_discreteTrichotomyBack_eq_zero {A P₂ : ℕ → X →L[ℝ] X} (Q : X →L[ℝ] X)
    (m n : ℕ) (hQ : Q.comp (P₂ m) = 0) : Q.comp (discreteTrichotomyBack A P₂ m n) = 0 := by
  ext x; obtain ⟨u, hu⟩ := discreteTrichotomyBack_apply_mem_range A P₂ m n x
  rw [ContinuousLinearMap.comp_apply, ← hu, zero_apply]; exact DFunLike.congr_fun hQ u

lemma P₁_comp_discreteTrichotomyBack {A P₁ P₂ : ℕ → X →L[ℝ] X} {m n : ℕ}
    (horth : (P₁ m).comp (P₂ m) = 0) : (P₁ m).comp (discreteTrichotomyBack A P₂ m n) = 0 :=
  comp_discreteTrichotomyBack_eq_zero (P₁ m) m n horth

lemma P₃_comp_discreteTrichotomyBack {A P₂ P₃ : ℕ → X →L[ℝ] X} {m n : ℕ}
    (horth : (P₃ m).comp (P₂ m) = 0) : (P₃ m).comp (discreteTrichotomyBack A P₂ m n) = 0 :=
  comp_discreteTrichotomyBack_eq_zero (P₃ m) m n horth

/-- Step relation on the left for `discreteTrichotomyBack`. -/
theorem A_comp_discreteTrichotomyBack_succ {A P₂ : ℕ → X →L[ℝ] X} {m n : ℕ}
    (hmn : m ≤ n) (hcomm : (A m).comp (P₂ m) = (P₂ (m + 1)).comp (A m))
    (hiso₁ : IsRangeEquiv (Dynamics.discreteEvol A (n + 1) m) (P₂ m) (P₂ (n + 1)))
    (hiso₂ : IsRangeEquiv (Dynamics.discreteEvol A (n + 1) (m + 1)) (P₂ (m + 1)) (P₂ (n + 1))) :
    (A m).comp (discreteTrichotomyBack A P₂ m (n + 1)) =
      discreteTrichotomyBack A P₂ (m + 1) (n + 1) := by
  refine eq_discreteTrichotomyBack_of_comp (Nat.succ_le_succ hmn) hiso₂ (fun x ↦ ?_) ?_
  · obtain ⟨u, hu⟩ := discreteTrichotomyBack_apply_mem_range A P₂ m (n + 1) x
    rw [ContinuousLinearMap.comp_apply, ← hu]; exact ⟨A m u, (DFunLike.congr_fun hcomm u).symm⟩
  · rw [← ContinuousLinearMap.comp_assoc, Dynamics.discreteEvol_succ_right A (Nat.succ_le_succ hmn),
      discreteEvol_comp_discreteTrichotomyBack (Nat.le_succ_of_le hmn) hiso₁]

end RangeEquivAndBack

/-! ### 3. Three-way discrete trichotomy -/

section DiscreteTrichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Three-way discrete `(μ, ν)`-dichotomy / trichotomy (`arXiv:2012.06797v1`, lines 818–847). -/
@[expose] def HasDiscreteTrichotomyWith (A P₁ P₂ P₃ : ℕ → X →L[ℝ] X) (μ ν : ℕ → ℝ) (D lam d : ℝ) :
    Prop :=
  0 < D ∧ 0 < lam ∧ 0 ≤ d ∧ (∀ n : ℕ, 1 ≤ ν n) ∧ (∀ n : ℕ, P₁ n + P₂ n + P₃ n =
    ContinuousLinearMap.id ℝ X) ∧ (∀ n : ℕ, (P₁ n).comp (P₂ n) = 0 ∧ (P₁ n).comp (P₃ n) = 0 ∧
      (P₂ n).comp (P₁ n) = 0 ∧ (P₂ n).comp (P₃ n) = 0 ∧ (P₃ n).comp (P₁ n) = 0 ∧
      (P₃ n).comp (P₂ n) = 0) ∧ (∀ n : ℕ, (A n).comp (P₁ n) = (P₁ (n + 1)).comp (A n) ∧
      (A n).comp (P₂ n) = (P₂ (n + 1)).comp (A n) ∧ (A n).comp (P₃ n) = (P₃ (n + 1)).comp (A n)) ∧
    (∀ n : ℕ, IsRangeEquiv (A n) (P₂ n) (P₂ (n + 1))) ∧ (∀ m n : ℕ, n ≤ m →
      ‖(Dynamics.discreteEvol A m n).comp (P₁ n)‖ ≤ D * (μ m / μ n) ^ (-lam) * ν n ^ d) ∧
    (∀ m n : ℕ, m ≤ n → ‖discreteTrichotomyBack A P₂ m n‖ ≤ D * (μ n / μ m) ^ (-lam) * ν n ^ d)

lemma hasDiscreteTrichotomyWith_def (A P₁ P₂ P₃ : ℕ → X →L[ℝ] X) (μ ν : ℕ → ℝ) (D lam d : ℝ) :
    HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d = (0 < D ∧ 0 < lam ∧ 0 ≤ d ∧
      (∀ n : ℕ, 1 ≤ ν n) ∧ (∀ n : ℕ, P₁ n + P₂ n + P₃ n = ContinuousLinearMap.id ℝ X) ∧
      (∀ n : ℕ, (P₁ n).comp (P₂ n) = 0 ∧ (P₁ n).comp (P₃ n) = 0 ∧ (P₂ n).comp (P₁ n) = 0 ∧
        (P₂ n).comp (P₃ n) = 0 ∧ (P₃ n).comp (P₁ n) = 0 ∧ (P₃ n).comp (P₂ n) = 0) ∧
      (∀ n : ℕ, (A n).comp (P₁ n) = (P₁ (n + 1)).comp (A n) ∧ (A n).comp (P₂ n) =
        (P₂ (n + 1)).comp (A n) ∧ (A n).comp (P₃ n) = (P₃ (n + 1)).comp (A n)) ∧
      (∀ n : ℕ, IsRangeEquiv (A n) (P₂ n) (P₂ (n + 1))) ∧ (∀ m n : ℕ, n ≤ m →
        ‖(Dynamics.discreteEvol A m n).comp (P₁ n)‖ ≤ D * (μ m / μ n) ^ (-lam) * ν n ^ d) ∧
      (∀ m n : ℕ, m ≤ n → ‖discreteTrichotomyBack A P₂ m n‖ ≤
        D * (μ n / μ m) ^ (-lam) * ν n ^ d)) := rfl

lemma hasDiscreteTrichotomyWith_iff {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X}
    {μ ν : ℕ → ℝ} {D lam d : ℝ} : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d ↔ (0 < D ∧
      0 < lam ∧ 0 ≤ d ∧ (∀ n : ℕ, 1 ≤ ν n) ∧ (∀ n : ℕ, P₁ n + P₂ n + P₃ n =
        ContinuousLinearMap.id ℝ X) ∧ (∀ n : ℕ, (P₁ n).comp (P₂ n) = 0 ∧ (P₁ n).comp (P₃ n) = 0 ∧
        (P₂ n).comp (P₁ n) = 0 ∧ (P₂ n).comp (P₃ n) = 0 ∧ (P₃ n).comp (P₁ n) = 0 ∧
        (P₃ n).comp (P₂ n) = 0) ∧ (∀ n : ℕ, (A n).comp (P₁ n) = (P₁ (n + 1)).comp (A n) ∧
        (A n).comp (P₂ n) = (P₂ (n + 1)).comp (A n) ∧ (A n).comp (P₃ n) =
        (P₃ (n + 1)).comp (A n)) ∧ (∀ n : ℕ, IsRangeEquiv (A n) (P₂ n) (P₂ (n + 1))) ∧
      (∀ m n : ℕ, n ≤ m → ‖(Dynamics.discreteEvol A m n).comp (P₁ n)‖ ≤ D * (μ m / μ n) ^ (-lam) *
        ν n ^ d) ∧ (∀ m n : ℕ, m ≤ n → ‖discreteTrichotomyBack A P₂ m n‖ ≤
        D * (μ n / μ m) ^ (-lam) * ν n ^ d)) := Iff.rfl

/-- Evolution-family commutativity for `n ≤ m` from one-step commutativity. -/
theorem discreteEvol_comm_proj (A P : ℕ → X →L[ℝ] X)
    (hcomm : ∀ k : ℕ, (A k).comp (P k) = (P (k + 1)).comp (A k)) {m n : ℕ} (hnm : n ≤ m) :
    (Dynamics.discreteEvol A m n).comp (P n) = (P m).comp (Dynamics.discreteEvol A m n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; induction d with
  | zero => simp
  | succ d ih => have hnd := Nat.le_add_right n d; rw [← Nat.add_assoc,
      Dynamics.discreteEvol_succ_left A hnd, ContinuousLinearMap.comp_assoc, ih hnd,
      ← ContinuousLinearMap.comp_assoc, hcomm (n + d), ContinuousLinearMap.comp_assoc]

/-- Range-equivalence propagation for `n ≤ m` from one-step range equivalences. -/
theorem discreteEvol_isRangeEquiv (A P : ℕ → X →L[ℝ] X)
    (hiso : ∀ k : ℕ, IsRangeEquiv (A k) (P k) (P (k + 1))) {m n : ℕ} (hnm : n ≤ m) :
    IsRangeEquiv (Dynamics.discreteEvol A m n) (P n) (P m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; induction d with
  | zero => simpa using isRangeEquiv_id (P n)
  | succ d ih => have hnd := Nat.le_add_right n d; rw [← Nat.add_assoc,
      Dynamics.discreteEvol_succ_left A hnd]; exact (hiso (n + d)).comp (ih hnd)

private lemma comp_idem {U V W : X →L[ℝ] X} (hsum : U + V + W = ContinuousLinearMap.id ℝ X)
    (hUV : U.comp V = 0) (hUW : U.comp W = 0) : IsIdempotentElem U := by
  change U.comp U = U; rw [show U.comp U = U.comp (U + V + W) by
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, hUV, hUW, add_zero, add_zero],
    hsum, ContinuousLinearMap.comp_id]

namespace HasDiscreteTrichotomyWith
section API
variable {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d : ℝ}
  (h : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
include h

lemma D_pos : 0 < D := h.1
lemma lam_pos : 0 < lam := h.2.1
lemma d_nonneg : 0 ≤ d := h.2.2.1
lemma one_le_nu (n : ℕ) : 1 ≤ ν n := h.2.2.2.1 n
lemma one_le_nu_rpow (n : ℕ) : 1 ≤ ν n ^ d := Real.one_le_rpow (h.one_le_nu n) h.d_nonneg
lemma sum_proj (n : ℕ) : P₁ n + P₂ n + P₃ n = ContinuousLinearMap.id ℝ X := h.2.2.2.2.1 n
lemma ortho₁₂ (n : ℕ) : (P₁ n).comp (P₂ n) = 0 := (h.2.2.2.2.2.1 n).1
lemma ortho₁₃ (n : ℕ) : (P₁ n).comp (P₃ n) = 0 := (h.2.2.2.2.2.1 n).2.1
lemma ortho₂₁ (n : ℕ) : (P₂ n).comp (P₁ n) = 0 := (h.2.2.2.2.2.1 n).2.2.1
lemma ortho₂₃ (n : ℕ) : (P₂ n).comp (P₃ n) = 0 := (h.2.2.2.2.2.1 n).2.2.2.1
lemma ortho₃₁ (n : ℕ) : (P₃ n).comp (P₁ n) = 0 := (h.2.2.2.2.2.1 n).2.2.2.2.1
lemma ortho₃₂ (n : ℕ) : (P₃ n).comp (P₂ n) = 0 := (h.2.2.2.2.2.1 n).2.2.2.2.2
lemma comm₁ (n : ℕ) : (A n).comp (P₁ n) = (P₁ (n + 1)).comp (A n) := (h.2.2.2.2.2.2.1 n).1
lemma comm₂ (n : ℕ) : (A n).comp (P₂ n) = (P₂ (n + 1)).comp (A n) := (h.2.2.2.2.2.2.1 n).2.1
lemma comm₃ (n : ℕ) : (A n).comp (P₃ n) = (P₃ (n + 1)).comp (A n) := (h.2.2.2.2.2.2.1 n).2.2
lemma rangeEquiv₂ (n : ℕ) : IsRangeEquiv (A n) (P₂ n) (P₂ (n + 1)) := h.2.2.2.2.2.2.2.1 n
lemma bound₁ {m n : ℕ} (hnm : n ≤ m) : ‖(Dynamics.discreteEvol A m n).comp (P₁ n)‖ ≤
    D * (μ m / μ n) ^ (-lam) * ν n ^ d := h.2.2.2.2.2.2.2.2.1 m n hnm
lemma bound₂ {m n : ℕ} (hmn : m ≤ n) : ‖discreteTrichotomyBack A P₂ m n‖ ≤
    D * (μ n / μ m) ^ (-lam) * ν n ^ d := h.2.2.2.2.2.2.2.2.2 m n hmn
lemma idem₁ (n : ℕ) : IsIdempotentElem (P₁ n) :=
  comp_idem (h.sum_proj n) (h.ortho₁₂ n) (h.ortho₁₃ n)
lemma idem₂ (n : ℕ) : IsIdempotentElem (P₂ n) :=
  comp_idem (by rw [← h.sum_proj n]; abel) (h.ortho₂₁ n) (h.ortho₂₃ n)
lemma idem₃ (n : ℕ) : IsIdempotentElem (P₃ n) :=
  comp_idem (by rw [← h.sum_proj n]; abel) (h.ortho₃₁ n) (h.ortho₃₂ n)
lemma P₁_apply_P₁ (n : ℕ) (x : X) : P₁ n (P₁ n x) = P₁ n x := DFunLike.congr_fun (h.idem₁ n) x
lemma P₂_apply_P₂ (n : ℕ) (x : X) : P₂ n (P₂ n x) = P₂ n x := DFunLike.congr_fun (h.idem₂ n) x
lemma P₃_apply_P₃ (n : ℕ) (x : X) : P₃ n (P₃ n x) = P₃ n x := DFunLike.congr_fun (h.idem₃ n) x
lemma P₁_apply_P₂ (n : ℕ) (x : X) : P₁ n (P₂ n x) = 0 := DFunLike.congr_fun (h.ortho₁₂ n) x
lemma P₁_apply_P₃ (n : ℕ) (x : X) : P₁ n (P₃ n x) = 0 := DFunLike.congr_fun (h.ortho₁₃ n) x
lemma P₂_apply_P₁ (n : ℕ) (x : X) : P₂ n (P₁ n x) = 0 := DFunLike.congr_fun (h.ortho₂₁ n) x
lemma P₂_apply_P₃ (n : ℕ) (x : X) : P₂ n (P₃ n x) = 0 := DFunLike.congr_fun (h.ortho₂₃ n) x
lemma P₃_apply_P₁ (n : ℕ) (x : X) : P₃ n (P₁ n x) = 0 := DFunLike.congr_fun (h.ortho₃₁ n) x
lemma P₃_apply_P₂ (n : ℕ) (x : X) : P₃ n (P₂ n x) = 0 := DFunLike.congr_fun (h.ortho₃₂ n) x
lemma P₁_add_P₂_eq_id_sub_P₃ (n : ℕ) :
    P₁ n + P₂ n = ContinuousLinearMap.id ℝ X - P₃ n := eq_sub_of_add_eq (h.sum_proj n)
lemma discreteEvol_comm₁ {m n : ℕ} (hnm : n ≤ m) : (Dynamics.discreteEvol A m n).comp (P₁ n) =
    (P₁ m).comp (Dynamics.discreteEvol A m n) := discreteEvol_comm_proj A P₁ h.comm₁ hnm
lemma discreteEvol_comm₂ {m n : ℕ} (hnm : n ≤ m) : (Dynamics.discreteEvol A m n).comp (P₂ n) =
    (P₂ m).comp (Dynamics.discreteEvol A m n) := discreteEvol_comm_proj A P₂ h.comm₂ hnm
lemma discreteEvol_comm₃ {m n : ℕ} (hnm : n ≤ m) : (Dynamics.discreteEvol A m n).comp (P₃ n) =
    (P₃ m).comp (Dynamics.discreteEvol A m n) := discreteEvol_comm_proj A P₃ h.comm₃ hnm
lemma discreteEvol_isRangeEquiv₂ {m n : ℕ} (hnm : n ≤ m) : IsRangeEquiv
    (Dynamics.discreteEvol A m n) (P₂ n) (P₂ m) := discreteEvol_isRangeEquiv A P₂ h.rangeEquiv₂ hnm

/-- Operator norm bound `‖P₁ n‖ ≤ D * ν n ^ d`. -/
theorem opNorm_P₁_le (hμ : IsDiscreteMuRate μ) (n : ℕ) : ‖P₁ n‖ ≤ D * ν n ^ d := by
  have hb := h.bound₁ (m := n) (n := n) le_rfl
  rwa [Dynamics.discreteEvol_self, ContinuousLinearMap.id_comp, div_self (hμ.pos n).ne',
    Real.one_rpow, mul_one] at hb

/-- Operator norm bound `‖P₂ n‖ ≤ D * ν n ^ d`. -/
theorem opNorm_P₂_le (hμ : IsDiscreteMuRate μ) (n : ℕ) : ‖P₂ n‖ ≤ D * ν n ^ d := by
  have hb := h.bound₂ (m := n) (n := n) le_rfl
  rwa [discreteTrichotomyBack_self, div_self (hμ.pos n).ne', Real.one_rpow, mul_one] at hb

/-- Central projection norm bound `‖P₃ n‖ ≤ (2 * D + 1) * ν n ^ d` (`arXiv:2012.06797v1`,
line 991). -/
theorem opNorm_P₃_le_mul (hμ : IsDiscreteMuRate μ) (n : ℕ) : ‖P₃ n‖ ≤ (2 * D + 1) * ν n ^ d := by
  rw [show P₃ n = ContinuousLinearMap.id ℝ X - P₁ n - P₂ n by rw [← h.sum_proj n]; abel]
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ContinuousLinearMap.norm_id_le (h.opNorm_P₁_le hμ n))) (h.opNorm_P₂_le hμ n))).trans
    (by have := h.one_le_nu_rpow n; linarith)

lemma norm_P₃_apply_le (hμ : IsDiscreteMuRate μ) (n : ℕ) (x : X) : ‖P₃ n x‖ ≤
    (2 * D + 1) * ν n ^ d * ‖x‖ := (ContinuousLinearMap.le_opNorm (P₃ n) x).trans
  (mul_le_mul_of_nonneg_right (h.opNorm_P₃_le_mul hμ n) (norm_nonneg x))
end API
end HasDiscreteTrichotomyWith
end DiscreteTrichotomy

/-! ### 4. Adapted discrete Lyapunov norms and comparison lemma -/

section AdaptedDiscreteNorm
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Adapted discrete Lyapunov norm `|x|_n` (`arXiv:2012.06797v1`, lines 853–868). -/
@[expose] noncomputable def adaptedDiscreteTrichotomyNorm (A P₁ P₂ P₃ : ℕ → X →L[ℝ] X)
    (μ : ℕ → ℝ) (lam : ℝ) (n : ℕ) (x : X) : ℝ :=
  sSup ((fun m : ℕ ↦ ‖Dynamics.discreteEvol A m n (P₁ n x)‖ * (μ m / μ n) ^ lam) '' Ici n) +
    sSup ((fun m : ℕ ↦ ‖discreteTrichotomyBack A P₂ m n (P₂ n x)‖ * (μ n / μ m) ^ lam) ''
      Iic n) + (μ (n + 1) ^ lam / (μ (n + 1) ^ lam - μ n ^ lam)) * ‖P₃ n x‖

lemma adaptedDiscreteTrichotomyNorm_def (A P₁ P₂ P₃ : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ) (lam : ℝ)
    (n : ℕ) (x : X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x =
      sSup ((fun m : ℕ ↦ ‖Dynamics.discreteEvol A m n (P₁ n x)‖ * (μ m / μ n) ^ lam) '' Ici n) +
      sSup ((fun m : ℕ ↦ ‖discreteTrichotomyBack A P₂ m n (P₂ n x)‖ * (μ n / μ m) ^ lam) ''
        Iic n) + (μ (n + 1) ^ lam / (μ (n + 1) ^ lam - μ n ^ lam)) * ‖P₃ n x‖ := rfl

private lemma csSup_image_zero {S : Set ℕ} (hS : S.Nonempty) {f : ℕ → ℝ}
    (hf : ∀ m ∈ S, f m = 0) : sSup (f '' S) = 0 := by
  rw [show f '' S = {0} from Set.ext fun y ↦ ⟨by rintro ⟨m, hm, rfl⟩; exact hf m hm,
    by rintro rfl; obtain ⟨m, hm⟩ := hS; exact ⟨m, hm, hf m hm⟩⟩, csSup_singleton]
private lemma csSup_smul_eq (S : Set ℕ) (hS : S.Nonempty) {a : ℝ} (ha : 0 < a) {f g : ℕ → ℝ}
    (hf : BddAbove (f '' S)) (hg : BddAbove (g '' S)) (hfg : ∀ m ∈ S, g m = a * f m) :
    sSup (g '' S) = a * sSup (f '' S) :=
  le_antisymm (csSup_le (hS.image g) fun _ ⟨m, hm, h⟩ ↦ h ▸ hfg m hm ▸ mul_le_mul_of_nonneg_left
    (le_csSup hf ⟨m, hm, rfl⟩) ha.le) ((le_div_iff₀' ha).mp <| csSup_le (hS.image f)
    fun _ ⟨m, hm, h⟩ ↦ h ▸ (le_div_iff₀' ha).mpr (hfg m hm ▸ le_csSup hg ⟨m, hm, rfl⟩))
private lemma csSup_add_le {S : Set ℕ} (hS : S.Nonempty) {L : ℕ → X →L[ℝ] X} {w : ℕ → ℝ}
    {x y : X} (hw : ∀ m ∈ S, 0 ≤ w m) (hbx : BddAbove ((fun m ↦ ‖L m x‖ * w m) '' S))
    (hby : BddAbove ((fun m ↦ ‖L m y‖ * w m) '' S)) : sSup ((fun m ↦ ‖L m (x + y)‖ * w m) ''
      S) ≤ sSup ((fun m ↦ ‖L m x‖ * w m) '' S) + sSup ((fun m ↦ ‖L m y‖ * w m) '' S) :=
  csSup_le (hS.image _) fun _ ⟨m, hm, hEq⟩ ↦ hEq ▸ by
    dsimp only; rw [map_add]; exact ((mul_le_mul_of_nonneg_right (norm_add_le _ _)
      (hw m hm)).trans_eq (add_mul _ _ _)).trans (add_le_add (le_csSup hbx ⟨m, hm, rfl⟩)
        (le_csSup hby ⟨m, hm, rfl⟩))
private lemma term_le_of_bound {D lam : ℝ} {L : X →L[ℝ] X} {r M : ℝ} (hr : 0 < r)
    (hb : ‖L‖ ≤ D * r ^ (-lam) * M) (x : X) : ‖L x‖ * r ^ lam ≤ D * M * ‖x‖ :=
  (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm L x).trans (mul_le_mul_of_nonneg_right
    hb (norm_nonneg x))) (Real.rpow_nonneg hr.le _)).trans_eq (by
      rw [show D * r ^ (-lam) * M * ‖x‖ * r ^ lam = D * (r ^ (-lam) * r ^ lam) * M * ‖x‖ by ring,
        ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one])
private lemma rpow_neg_div_eq {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ (-lam) = b ^ lam / a ^ lam := by
  rw [Real.rpow_neg (div_nonneg ha.le hb.le), Real.div_rpow ha.le hb.le, inv_div]
private lemma div_rpow_mul {a b c lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a / b) ^ lam * (b / c) ^ lam = (a / c) ^ lam := by
  rw [← Real.mul_rpow (div_nonneg ha.le hb.le) (div_nonneg hb.le hc.le), div_mul_div_cancel₀ hb.ne']

section NormProperties
variable {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d : ℝ}
private lemma fwd_term_le (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) {m n : ℕ} (hm : n ≤ m) (x : X) : ‖Dynamics.discreteEvol A m n
      (P₁ n x)‖ * (μ m / μ n) ^ lam ≤ D * ν n ^ d * ‖x‖ :=
  term_le_of_bound (div_pos (hμ.pos m) (hμ.pos n)) (htrich.bound₁ hm) x
private lemma bwd_term_le (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) {m n : ℕ} (hm : m ≤ n) (x : X) : ‖discreteTrichotomyBack A P₂ m n
      (P₂ n x)‖ * (μ n / μ m) ^ lam ≤ D * ν n ^ d * ‖x‖ := by
  rw [← ContinuousLinearMap.comp_apply (discreteTrichotomyBack A P₂ m n),
    discreteTrichotomyBack_comp_P₂ (htrich.idem₂ n)]
  exact term_le_of_bound (div_pos (hμ.pos n) (hμ.pos m)) (htrich.bound₂ hm) x
private lemma bddAbove_fwd_term (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) (n : ℕ) (x : X) : BddAbove ((fun m : ℕ ↦
      ‖Dynamics.discreteEvol A m n (P₁ n x)‖ * (μ m / μ n) ^ lam) '' Ici n) :=
  ⟨D * ν n ^ d * ‖x‖, fun _ ⟨_, hm, hEq⟩ ↦ hEq ▸ fwd_term_le htrich hμ hm x⟩
private lemma bddAbove_bwd_term (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) (n : ℕ) (x : X) : BddAbove ((fun m : ℕ ↦
      ‖discreteTrichotomyBack A P₂ m n (P₂ n x)‖ * (μ n / μ m) ^ lam) '' Iic n) :=
  ⟨D * ν n ^ d * ‖x‖, fun _ ⟨_, hm, hEq⟩ ↦ hEq ▸ bwd_term_le htrich hμ hm x⟩
private lemma ctr_weight_nonneg (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) (n : ℕ) : 0 ≤ μ (n + 1) ^ lam / (μ (n + 1) ^ lam - μ n ^ lam) :=
  div_nonneg (hμ.rpow_pos _ lam).le (hμ.rpow_sub_pos htrich.lam_pos n).le

@[simp] lemma adaptedDiscreteTrichotomyNorm_zero (A P₁ P₂ P₃ : ℕ → X →L[ℝ] X) (μ : ℕ → ℝ)
    (lam : ℝ) (n : ℕ) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n 0 = 0 := by
  rw [adaptedDiscreteTrichotomyNorm_def, csSup_image_zero ⟨n, mem_Ici.mpr le_rfl⟩ (fun _ _ ↦ by
    simp), csSup_image_zero ⟨n, mem_Iic.mpr le_rfl⟩ (fun _ _ ↦ by simp)]; simp

lemma adaptedDiscreteTrichotomyNorm_nonneg
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) (x : X) : 0 ≤ adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x := by
  have hr := Real.rpow_nonneg (div_nonneg (hμ.pos n).le (hμ.pos n).le) lam
  rw [adaptedDiscreteTrichotomyNorm_def]
  exact add_nonneg (add_nonneg ((mul_nonneg (norm_nonneg _) hr).trans (le_csSup
    (bddAbove_fwd_term htrich hμ n x) ⟨n, mem_Ici.mpr le_rfl, rfl⟩)) ((mul_nonneg (norm_nonneg _)
    hr).trans (le_csSup (bddAbove_bwd_term htrich hμ n x) ⟨n, mem_Iic.mpr le_rfl, rfl⟩)))
    (mul_nonneg (ctr_weight_nonneg htrich hμ n) (norm_nonneg _))

/-- Triangle inequality for `adaptedDiscreteTrichotomyNorm`. -/
theorem adaptedDiscreteTrichotomyNorm_add_le
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) (x y : X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (x + y) ≤
      adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x +
        adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n y := by
  have h1 := csSup_add_le ⟨n, mem_Ici.mpr le_rfl⟩ (L := fun m ↦ (Dynamics.discreteEvol A m n).comp
    (P₁ n)) (w := fun m ↦ (μ m / μ n) ^ lam) (fun m _ ↦ Real.rpow_nonneg (div_nonneg
    (hμ.pos m).le (hμ.pos n).le) _) (bddAbove_fwd_term htrich hμ n x) (bddAbove_fwd_term htrich
    hμ n y)
  have h2 := csSup_add_le ⟨n, mem_Iic.mpr le_rfl⟩ (L := fun m ↦ (discreteTrichotomyBack A P₂ m
    n).comp (P₂ n)) (w := fun m ↦ (μ n / μ m) ^ lam) (fun m _ ↦ Real.rpow_nonneg (div_nonneg
    (hμ.pos n).le (hμ.pos m).le) _) (bddAbove_bwd_term htrich hμ n x) (bddAbove_bwd_term htrich
    hμ n y)
  simp only [ContinuousLinearMap.comp_apply] at h1 h2; simp only [adaptedDiscreteTrichotomyNorm_def]
  linarith [mul_le_mul_of_nonneg_left (map_add (P₃ n) x y ▸ norm_add_le (P₃ n x) (P₃ n y))
    (ctr_weight_nonneg htrich hμ n)]

/-- Positive homogeneity of `adaptedDiscreteTrichotomyNorm`. -/
theorem adaptedDiscreteTrichotomyNorm_smul
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) (a : ℝ) (x : X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (a • x) =
      |a| * adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x := by
  by_cases ha : a = 0
  · simp [ha]
  · have h1 := csSup_smul_eq (Ici n) ⟨n, mem_Ici.mpr le_rfl⟩ (abs_pos.mpr ha) (bddAbove_fwd_term
      htrich hμ n x) (bddAbove_fwd_term htrich hμ n (a • x)) fun m _ ↦ by
        rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]; ring
    have h2 := csSup_smul_eq (Iic n) ⟨n, mem_Iic.mpr le_rfl⟩ (abs_pos.mpr ha) (bddAbove_bwd_term
      htrich hμ n x) (bddAbove_bwd_term htrich hμ n (a • x)) fun m _ ↦ by
        rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]; ring
    rw [adaptedDiscreteTrichotomyNorm_def, adaptedDiscreteTrichotomyNorm_def, h1, h2, map_smul,
      norm_smul, Real.norm_eq_abs]; ring

lemma adaptedDiscreteTrichotomyNorm_neg (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) (n : ℕ) (x : X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n
      (-x) = adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x := by
  simpa using adaptedDiscreteTrichotomyNorm_smul htrich hμ n (-1) x

lemma adaptedDiscreteTrichotomyNorm_P₁ (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (n : ℕ) (x : X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₁ n x) = sSup
      ((fun m : ℕ ↦ ‖Dynamics.discreteEvol A m n (P₁ n x)‖ * (μ m / μ n) ^ lam) '' Ici n) := by
  rw [adaptedDiscreteTrichotomyNorm_def, htrich.P₁_apply_P₁ n x, csSup_image_zero ⟨n, mem_Iic.mpr
    le_rfl⟩ (fun _ _ ↦ by simp [htrich.P₂_apply_P₁ n x]), htrich.P₃_apply_P₁]; simp

lemma adaptedDiscreteTrichotomyNorm_P₂ (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (n : ℕ) (x : X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₂ n x) = sSup
      ((fun m : ℕ ↦ ‖discreteTrichotomyBack A P₂ m n (P₂ n x)‖ * (μ n / μ m) ^ lam) '' Iic n) := by
  rw [adaptedDiscreteTrichotomyNorm_def, csSup_image_zero ⟨n, mem_Ici.mpr le_rfl⟩ (fun _ _ ↦ by
    simp [htrich.P₁_apply_P₂ n x]), htrich.P₂_apply_P₂, htrich.P₃_apply_P₂]; simp

lemma adaptedDiscreteTrichotomyNorm_P₃ (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (n : ℕ) (x : X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₃ n x) =
      (μ (n + 1) ^ lam / (μ (n + 1) ^ lam - μ n ^ lam)) * ‖P₃ n x‖ := by
  rw [adaptedDiscreteTrichotomyNorm_def, csSup_image_zero ⟨n, mem_Ici.mpr le_rfl⟩ (fun _ _ ↦ by
    simp [htrich.P₁_apply_P₃ n x]), csSup_image_zero ⟨n, mem_Iic.mpr le_rfl⟩ (fun _ _ ↦ by
    simp [htrich.P₂_apply_P₃ n x]), htrich.P₃_apply_P₃, add_zero, zero_add]

lemma adaptedDiscreteTrichotomyNorm_eq_add_proj
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (n : ℕ) (x : X) :
    adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x = adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ
      lam n (P₁ n x) + adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₂ n x) +
      adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₃ n x) := by
  rw [adaptedDiscreteTrichotomyNorm_def, adaptedDiscreteTrichotomyNorm_P₁ htrich n,
    adaptedDiscreteTrichotomyNorm_P₂ htrich n, adaptedDiscreteTrichotomyNorm_P₃ htrich n]

/-- Continuity of `x ↦ adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x`. -/
theorem continuous_adaptedDiscreteTrichotomyNorm
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) : Continuous (adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n) := by
  let N := adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n
  set C := 2 * D * ν n ^ d +
    (μ (n + 1) ^ lam / (μ (n + 1) ^ lam - μ n ^ lam)) * (2 * D + 1) * ν n ^ d
  have hC : 0 ≤ C := by
    have := htrich.D_pos.le; have := zero_le_one.trans (htrich.one_le_nu_rpow n)
    have := ctr_weight_nonneg htrich hμ n; positivity
  have hle : ∀ z : X, N z ≤ C * ‖z‖ := fun z ↦ by
    have h1 : sSup ((fun m : ℕ ↦ ‖Dynamics.discreteEvol A m n (P₁ n z)‖ * (μ m / μ n) ^ lam) ''
        Ici n) ≤ D * ν n ^ d * ‖z‖ := csSup_le ⟨_, ⟨n, mem_Ici.mpr le_rfl, rfl⟩⟩
      fun _ ⟨_, hm, hEq⟩ ↦ hEq ▸ fwd_term_le htrich hμ hm z
    have h2 : sSup ((fun m : ℕ ↦ ‖discreteTrichotomyBack A P₂ m n (P₂ n z)‖ * (μ n / μ m) ^ lam) ''
        Iic n) ≤ D * ν n ^ d * ‖z‖ := csSup_le ⟨_, ⟨n, mem_Iic.mpr le_rfl, rfl⟩⟩
      fun _ ⟨_, hm, hEq⟩ ↦ hEq ▸ bwd_term_le htrich hμ hm z
    dsimp only [N]; rw [adaptedDiscreteTrichotomyNorm_def]
    linarith [mul_le_mul_of_nonneg_left (htrich.norm_P₃_apply_le hμ n z)
      (ctr_weight_nonneg htrich hμ n)]
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦
    ?_⟩; rw [dist_eq_norm] at hy; rw [Real.dist_eq]
  have habs : |N y - N x| ≤ N (y - x) := abs_sub_le_iff.mpr
    ⟨by have h := adaptedDiscreteTrichotomyNorm_add_le htrich hμ n (y - x) x
        rw [sub_add_cancel] at h; linarith,
     by have h := adaptedDiscreteTrichotomyNorm_add_le htrich hμ n (x - y) y
        rw [sub_add_cancel, ← neg_sub y x, adaptedDiscreteTrichotomyNorm_neg htrich hμ n] at h
        linarith⟩
  exact (habs.trans ((hle (y - x)).trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
    (norm_nonneg _)))).trans_lt ((mul_lt_mul_of_pos_left hy (by linarith)).trans_eq
    (mul_div_cancel₀ ε (by linarith)))

/-- Norm comparison lemma (Lemma 6.1), part 1 (`arXiv:2012.06797v1`, equation (6.3)). -/
theorem norm_le_adaptedDiscreteTrichotomyNorm_of_mem_range
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) {x : X}
    (hx : x ∈ LinearMap.range (P₁ n : X →ₗ[ℝ] X) ∨ x ∈ LinearMap.range (P₂ n : X →ₗ[ℝ] X)) :
    ‖x‖ ≤ adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x := by
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · have hP₁ : P₁ n x = x := hy ▸ htrich.P₁_apply_P₁ n y
    have hle := (le_csSup (bddAbove_fwd_term htrich hμ n x) ⟨n, mem_Ici.mpr le_rfl, rfl⟩).trans_eq
      (adaptedDiscreteTrichotomyNorm_P₁ htrich n x).symm; dsimp only at hle
    rwa [hP₁, Dynamics.discreteEvol_self, ContinuousLinearMap.id_apply, div_self (hμ.pos n).ne',
      Real.one_rpow, mul_one] at hle
  · have hP₂ : P₂ n x = x := hy ▸ htrich.P₂_apply_P₂ n y
    have hle := (le_csSup (bddAbove_bwd_term htrich hμ n x) ⟨n, mem_Iic.mpr le_rfl, rfl⟩).trans_eq
      (adaptedDiscreteTrichotomyNorm_P₂ htrich n x).symm; dsimp only at hle
    rwa [hP₂, discreteTrichotomyBack_self, hP₂, div_self (hμ.pos n).ne', Real.one_rpow,
      mul_one] at hle

private lemma norm_id_sub_P₃_le_parts (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) (n : ℕ) (x : X) : ‖(ContinuousLinearMap.id ℝ X - P₃ n) x‖ ≤
      adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₁ n x) +
        adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₂ n x) := by
  rw [← htrich.P₁_add_P₂_eq_id_sub_P₃ n, add_apply]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_adaptedDiscreteTrichotomyNorm_of_mem_range
    htrich hμ n (Or.inl ⟨x, rfl⟩)) (norm_le_adaptedDiscreteTrichotomyNorm_of_mem_range htrich hμ n
      (Or.inr ⟨x, rfl⟩)))

/-- Hyperbolic-part bound `‖(Id - P₃ n) x‖ ≤ |x|_n`. -/
theorem norm_id_sub_P₃_le_adaptedDiscreteTrichotomyNorm
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) (x : X) : ‖(ContinuousLinearMap.id ℝ X - P₃ n) x‖ ≤
      adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x := by
  rw [adaptedDiscreteTrichotomyNorm_eq_add_proj htrich n x]
  linarith [norm_id_sub_P₃_le_parts htrich hμ n x,
    adaptedDiscreteTrichotomyNorm_nonneg htrich hμ n (P₃ n x)]

/-- Global lower bound `‖x‖ ≤ |x|_n`. -/
theorem norm_le_adaptedDiscreteTrichotomyNorm
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) (x : X) : ‖x‖ ≤ adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n x := by
  have h3 : ‖P₃ n x‖ ≤ adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (P₃ n x) := by
    rw [adaptedDiscreteTrichotomyNorm_P₃ htrich n]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div (hμ.rpow_sub_pos htrich.lam_pos
      n)).mpr (by linarith [(hμ.rpow_pos n lam).le]))
  have htri : ‖x‖ ≤ ‖(ContinuousLinearMap.id ℝ X - P₃ n) x‖ + ‖P₃ n x‖ := by
    simpa only [sub_apply, ContinuousLinearMap.id_apply, sub_add_cancel] using
      norm_add_le ((ContinuousLinearMap.id ℝ X - P₃ n) x) (P₃ n x)
  rw [adaptedDiscreteTrichotomyNorm_eq_add_proj htrich n x]
  linarith [norm_id_sub_P₃_le_parts htrich hμ n x]

/-- Norm comparison lemma (Lemma 6.1), part 2 (`arXiv:2012.06797v1`, equation (6.4)). -/
theorem adaptedDiscreteTrichotomyNorm_fwd_proj_le
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    {n m : ℕ} (hmn : m ≤ n) (x : X) :
    adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (Dynamics.discreteEvol A n m (P₁ m x)) ≤
      D * (μ n / μ m) ^ (-lam) * ν m ^ d * ‖x‖ := by
  have hcomm : Dynamics.discreteEvol A n m (P₁ m x) = P₁ n (Dynamics.discreteEvol A n m x) :=
    DFunLike.congr_fun (htrich.discreteEvol_comm₁ hmn) x
  rw [hcomm, adaptedDiscreteTrichotomyNorm_P₁ htrich n, ← hcomm]
  refine csSup_le ⟨_, ⟨n, mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨r, hr, hEq⟩ ↦ hEq ▸ by
    dsimp only; rw [← ContinuousLinearMap.comp_apply (Dynamics.discreteEvol A r n),
      Dynamics.discreteEvol_comp A hr hmn, show (μ r / μ n) ^ lam = (μ n / μ m) ^ (-lam) *
        (μ r / μ m) ^ lam by rw [rpow_neg_div_eq (hμ.pos n) (hμ.pos m), ← div_rpow_mul (hμ.pos r)
          (hμ.pos m) (hμ.pos n), Real.div_rpow (hμ.pos m).le (hμ.pos n).le, mul_comm],
      ← mul_assoc, mul_comm ‖_‖ ((μ n / μ m) ^ (-lam)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (fwd_term_le htrich hμ (le_trans hmn hr) x)
      (Real.rpow_nonneg (div_nonneg (hμ.pos n).le (hμ.pos m).le) _)).trans_eq (by ring)

/-- Norm comparison lemma (Lemma 6.1), part 3 (`arXiv:2012.06797v1`, equation (6.5)). -/
theorem adaptedDiscreteTrichotomyNorm_bwd_proj_le
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    {n m : ℕ} (hnm : n ≤ m) (x : X) :
    adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (discreteTrichotomyBack A P₂ n m x) ≤
      D * (μ m / μ n) ^ (-lam) * ν m ^ d * ‖x‖ := by
  have hP₂ : P₂ n (discreteTrichotomyBack A P₂ n m x) = discreteTrichotomyBack A P₂ n m x :=
    DFunLike.congr_fun (P₂_comp_discreteTrichotomyBack (A := A) (m := n) (n := m)
      (htrich.idem₂ n)) x
  rw [← hP₂, adaptedDiscreteTrichotomyNorm_P₂ htrich n]
  refine csSup_le ⟨_, ⟨n, mem_Iic.mpr le_rfl, rfl⟩⟩ fun _ ⟨r, hr, hEq⟩ ↦ hEq ▸ by
    dsimp only; rw [hP₂, ← ContinuousLinearMap.comp_apply (discreteTrichotomyBack A P₂ r n),
      discreteTrichotomyBack_comp hr hnm (htrich.idem₂ n) (htrich.discreteEvol_isRangeEquiv₂ hr)
        (htrich.discreteEvol_isRangeEquiv₂ hnm), show (μ n / μ r) ^ lam = (μ m / μ n) ^ (-lam) *
        (μ m / μ r) ^ lam by rw [rpow_neg_div_eq (hμ.pos m) (hμ.pos n), ← div_rpow_mul (hμ.pos n)
          (hμ.pos m) (hμ.pos r), Real.div_rpow (hμ.pos n).le (hμ.pos m).le],
      ← mul_assoc, mul_comm ‖_‖ ((μ m / μ n) ^ (-lam)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (term_le_of_bound (div_pos (hμ.pos m) (hμ.pos r))
      (htrich.bound₂ (le_trans hr hnm)) x)
      (Real.rpow_nonneg (div_nonneg (hμ.pos m).le (hμ.pos n).le) _)).trans_eq (by ring)
end NormProperties
end AdaptedDiscreteNorm

/-! ### 5. Repaired discrete quasi-shadowing and shadowing theorems -/

section DiscreteShadowing
private noncomputable def greenOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A P₁ P₂ : ℕ → X →L[ℝ] X) (g : ℕ → X) (n : ℕ) : X :=
  (∑ m ∈ Finset.range n, Dynamics.discreteEvol A n (m + 1) (P₁ (m + 1) (g m))) -
    ∑' k : ℕ, discreteTrichotomyBack A P₂ n (n + k + 1) (g (n + k))
private noncomputable def discWeight (μ ν : ℕ → ℝ) (lam d : ℝ) (m : ℕ) : ℝ :=
  (μ (m + 1) ^ lam - μ m ^ lam) / (μ (m + 1) ^ lam * ν (m + 1) ^ d)

section Helpers
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private noncomputable def picardSeq (A P₁ P₂ : ℕ → X →L[ℝ] X) (f : ℕ → X → X)
    (y : ℕ → X) : ℕ → ℕ → X
  | 0 => fun _ ↦ 0
  | k + 1 => greenOp A P₁ P₂ fun m ↦ A m (y m) + f m (y m + picardSeq A P₁ P₂ f y k m) - y (m + 1)
private lemma discWeight_nonneg {μ ν : ℕ → ℝ} {D lam d : ℝ} {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (m : ℕ) : 0 ≤ discWeight μ ν lam d m :=
  div_nonneg (hμ.rpow_sub_pos htrich.lam_pos m).le (mul_nonneg (hμ.rpow_pos _ lam).le
    (Real.rpow_nonneg (zero_le_one.trans (htrich.one_le_nu _)) _))
private lemma adaptedNorm_sum_le {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d : ℝ}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → X) : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam
      n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (adaptedDiscreteTrichotomyNorm_add_le htrich hμ n _ _).trans (add_le_add_right ih _)
private lemma greenOp_sub (A P₁ P₂ : ℕ → X →L[ℝ] X) {g₁ g₂ : ℕ → X}
    (hg₁ : ∀ n : ℕ, Summable (fun k : ℕ ↦ discreteTrichotomyBack A P₂ n (n + k + 1) (g₁ (n + k))))
    (hg₂ : ∀ n : ℕ, Summable (fun k : ℕ ↦ discreteTrichotomyBack A P₂ n (n + k + 1) (g₂ (n + k))))
    (n : ℕ) :
    greenOp A P₁ P₂ g₁ n - greenOp A P₁ P₂ g₂ n = greenOp A P₁ P₂ (fun m ↦ g₁ m - g₂ m) n := by
  simp only [greenOp, map_sub, Finset.sum_sub_distrib, (hg₁ n).tsum_sub (hg₂ n)]; abel

private lemma greenOp_step {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d : ℝ}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) {g : ℕ → X}
    (hg : ∀ n : ℕ, Summable (fun k : ℕ ↦ discreteTrichotomyBack A P₂ n (n + k + 1) (g (n + k))))
    (n : ℕ) :
    greenOp A P₁ P₂ g (n + 1) - A n (greenOp A P₁ P₂ g n) = (P₁ (n + 1) + P₂ (n + 1)) (g n) := by
  have hfwd : (∑ m ∈ Finset.range (n + 1), Dynamics.discreteEvol A (n + 1) (m + 1)
      (P₁ (m + 1) (g m))) = A n (∑ m ∈ Finset.range n, Dynamics.discreteEvol A n (m + 1)
      (P₁ (m + 1) (g m))) + P₁ (n + 1) (g n) := by
    rw [Finset.sum_range_succ, Dynamics.discreteEvol_self, ContinuousLinearMap.id_apply, map_sum]
    exact congrArg (· + P₁ (n + 1) (g n)) (Finset.sum_congr rfl fun m hm ↦ by
      rw [← ContinuousLinearMap.comp_apply (A n),
        ← Dynamics.discreteEvol_succ_left A (Finset.mem_range.mp hm)])
  have hbwd : A n (∑' k : ℕ, discreteTrichotomyBack A P₂ n (n + k + 1) (g (n + k))) = P₂ (n + 1)
      (g n) + ∑' k : ℕ, discreteTrichotomyBack A P₂ (n + 1) (n + 1 + k + 1) (g (n + 1 + k)) := by
    rw [(A n).map_tsum (hg n), ((A n).summable (hg n)).tsum_eq_zero_add]; congr 1
    · simpa [ContinuousLinearMap.comp_apply, discreteTrichotomyBack_self] using DFunLike.congr_fun
        (A_comp_discreteTrichotomyBack_succ le_rfl (htrich.comm₂ n)
          (htrich.discreteEvol_isRangeEquiv₂ (Nat.le_succ n))
          (htrich.discreteEvol_isRangeEquiv₂ le_rfl)) (g n)
    · refine tsum_congr fun k ↦ ?_
      simpa only [ContinuousLinearMap.comp_apply, show n + (k + 1) + 1 = n + k + 1 + 1 by omega,
        show n + 1 + k + 1 = n + k + 1 + 1 by omega, show n + (k + 1) = n + 1 + k by omega] using
        DFunLike.congr_fun (A_comp_discreteTrichotomyBack_succ (by omega) (htrich.comm₂ n)
          (htrich.discreteEvol_isRangeEquiv₂ (by omega))
          (htrich.discreteEvol_isRangeEquiv₂ (by omega))) (g (n + 1 + k))
  rw [greenOp, greenOp, map_sub, hfwd, hbwd, add_apply]; abel

private lemma green_bwd_term_bound {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d : ℝ}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    {M : ℝ} (hM : 0 ≤ M) {g : ℕ → X} (hg : ∀ m : ℕ, ‖g m‖ ≤ M * discWeight μ ν lam d m)
    (n k : ℕ) : D * (μ (n + k + 1) / μ n) ^ (-lam) * ν (n + k + 1) ^ d * ‖g (n + k)‖ ≤
      D * M * μ n ^ lam * (1 / μ (n + k) ^ lam - 1 / μ (n + k + 1) ^ lam) := by
  have hlam := htrich.lam_pos; have hμn := hμ.pos n; have hμk1 := hμ.pos (n + k + 1)
  have hnu := Real.rpow_pos_of_pos (zero_lt_one.trans_le (htrich.one_le_nu (n + k + 1))) d
  have hkp := hμ.rpow_pos (n + k) lam; have hk1p := hμ.rpow_pos (n + k + 1) lam
  have hdiv : (μ (n + k + 1) ^ lam - μ (n + k) ^ lam) / (μ (n + k + 1) ^ lam *
      μ (n + k + 1) ^ lam) ≤ 1 / μ (n + k) ^ lam - 1 / μ (n + k + 1) ^ lam :=
    (div_le_div_of_nonneg_left (hμ.rpow_sub_pos hlam (n + k)).le (mul_pos hkp hk1p)
      (mul_le_mul_of_nonneg_right (hμ.rpow_le_rpow hlam.le (Nat.le_succ _)) hk1p.le)).trans_eq
      (by field_simp [hkp.ne', hk1p.ne'])
  calc D * (μ (n + k + 1) / μ n) ^ (-lam) * ν (n + k + 1) ^ d * ‖g (n + k)‖
      ≤ D * (μ (n + k + 1) / μ n) ^ (-lam) * ν (n + k + 1) ^ d * (M * discWeight μ ν lam d
          (n + k)) := mul_le_mul_of_nonneg_left (hg (n + k)) (mul_nonneg (mul_nonneg htrich.D_pos.le
        (Real.rpow_nonneg (div_nonneg hμk1.le hμn.le) _)) hnu.le)
    _ = D * M * μ n ^ lam * ((μ (n + k + 1) ^ lam - μ (n + k) ^ lam) / (μ (n + k + 1) ^ lam *
          μ (n + k + 1) ^ lam)) := by
        rw [discWeight, rpow_neg_div_eq hμk1 hμn]; field_simp [hk1p.ne', hnu.ne']
    _ ≤ D * M * μ n ^ lam * (1 / μ (n + k) ^ lam - 1 / μ (n + k + 1) ^ lam) :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg (mul_nonneg htrich.D_pos.le hM)
          (hμ.rpow_pos n lam).le)

variable [CompleteSpace X] {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d : ℝ}

private lemma greenOp_properties (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) {M : ℝ} (hM : 0 ≤ M) {g : ℕ → X}
    (hg : ∀ m : ℕ, ‖g m‖ ≤ M * discWeight μ ν lam d m) :
    (∀ n : ℕ, Summable (fun k : ℕ ↦ discreteTrichotomyBack A P₂ n (n + k + 1) (g (n + k)))) ∧
      (∀ n : ℕ, P₃ n (greenOp A P₁ P₂ g n) = 0) ∧ (∀ n : ℕ,
        adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (greenOp A P₁ P₂ g n) ≤ 2 * D * M) := by
  have hD := htrich.D_pos.le; have hlam := htrich.lam_pos
  have hsum_bwd : ∀ n : ℕ, Summable (fun k : ℕ ↦ discreteTrichotomyBack A P₂ n (n + k + 1)
      (g (n + k))) := fun n ↦ Summable.of_norm_bounded ((hμ.hasSum_inv_rpow_sub hlam
      n).summable.mul_left (D * M * μ n ^ lam)) fun k ↦ ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (htrich.bound₂ ((Nat.le_add_right n k).trans (Nat.le_succ _)))
        (norm_nonneg _))).trans (green_bwd_term_bound htrich hμ hM hg n k)
  refine ⟨hsum_bwd, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [greenOp, map_sub, map_sum, (P₃ n).map_tsum (hsum_bwd n)]
    have hf : ∀ m ∈ Finset.range n, P₃ n (Dynamics.discreteEvol A n (m + 1) (P₁ (m + 1) (g m))) =
        0 := fun m hm ↦ by
      have h1 := DFunLike.congr_fun (htrich.discreteEvol_comm₃ (Finset.mem_range.mp hm))
        (P₁ (m + 1) (g m))
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [← h1, htrich.P₃_apply_P₁ (m + 1) (g m), map_zero]
    have hb : ∀ k : ℕ, P₃ n (discreteTrichotomyBack A P₂ n (n + k + 1) (g (n + k))) = 0 :=
      fun k ↦ DFunLike.congr_fun (P₃_comp_discreteTrichotomyBack (htrich.ortho₃₂ n)) _
    simp [Finset.sum_eq_zero hf, hb]
  · have hnp := hμ.rpow_pos n lam
    have hfwd : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n (∑ m ∈ Finset.range n,
        Dynamics.discreteEvol A n (m + 1) (P₁ (m + 1) (g m))) ≤ D * M := by
      have hterm : ∀ m ∈ Finset.range n, adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n
          (Dynamics.discreteEvol A n (m + 1) (P₁ (m + 1) (g m))) ≤ (D * M / μ n ^ lam) *
            (μ (m + 1) ^ lam - μ m ^ lam) := fun m hm ↦ by
        have hnu := Real.rpow_pos_of_pos (zero_lt_one.trans_le (htrich.one_le_nu (m + 1))) d
        refine (adaptedDiscreteTrichotomyNorm_fwd_proj_le htrich hμ (Finset.mem_range.mp hm)
          (g m)).trans ((mul_le_mul_of_nonneg_left (hg m) (mul_nonneg (mul_nonneg hD
          (Real.rpow_nonneg (div_nonneg (hμ.pos n).le (hμ.pos _).le) _)) hnu.le)).trans_eq ?_)
        rw [discWeight, rpow_neg_div_eq (hμ.pos n) (hμ.pos (m + 1))]
        field_simp [(hμ.rpow_pos (m + 1) lam).ne', hnu.ne', hnp.ne']
      refine (adaptedNorm_sum_le htrich hμ n _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.mul_sum, show ∑ m ∈ Finset.range n, (μ (m + 1) ^ lam - μ m ^ lam) =
        μ n ^ lam - μ 0 ^ lam by simpa using Finset.sum_range_sub (fun m : ℕ ↦ μ m ^ lam) n]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hμ.rpow_pos 0 lam).le)
        (div_nonneg (mul_nonneg hD hM) hnp.le)).trans_eq (div_mul_cancel₀ _ hnp.ne')
    have hbwd : adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam n
        (∑' k : ℕ, discreteTrichotomyBack A P₂ n (n + k + 1) (g (n + k))) ≤ D * M := by
      refine le_of_tendsto ((continuous_adaptedDiscreteTrichotomyNorm htrich hμ
          n).continuousAt.tendsto.comp (hsum_bwd n).hasSum.tendsto_sum_nat)
        (Eventually.of_forall fun K ↦ (adaptedNorm_sum_le htrich hμ n _ _).trans ?_)
      refine (Finset.sum_le_sum fun k _ ↦ (adaptedDiscreteTrichotomyNorm_bwd_proj_le htrich hμ
        ((Nat.le_add_right n k).trans (Nat.le_succ _)) (g (n + k))).trans
        (green_bwd_term_bound htrich hμ hM hg n k)).trans ?_
      have htel : ∑ k ∈ Finset.range K, (1 / μ (n + k) ^ lam - 1 / μ (n + k + 1) ^ lam) =
          1 / μ n ^ lam - 1 / μ (n + K) ^ lam := by
        simpa only [← Nat.add_assoc, Nat.add_zero] using
          Finset.sum_range_sub' (fun k : ℕ ↦ 1 / μ (n + k) ^ lam) K
      rw [← Finset.mul_sum, htel]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_nonneg.mpr (hμ.rpow_pos _ lam).le))
        (mul_nonneg (mul_nonneg hD hM) hnp.le)).trans_eq (by field_simp [hnp.ne'])
    rw [greenOp, sub_eq_add_neg]; exact (adaptedDiscreteTrichotomyNorm_add_le htrich hμ n _ _).trans
      (by rw [adaptedDiscreteTrichotomyNorm_neg htrich hμ n]; linarith)

private lemma exists_greenOp_fixedPoint
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    {c : ℝ} {f : ℕ → X → X} (hc : 0 ≤ c) (hf : ∀ n : ℕ, ∀ x z : X, ‖f n x - f n z‖ ≤
      c * discWeight μ ν lam d n * ‖x - z‖) (hq : c * (4 * D + 1) < 1) {δ : ℝ} (hδ : 0 < δ)
    {y : ℕ → X} (hy : ∀ n : ℕ, ‖y (n + 1) - A n (y n) - f n (y n)‖ ≤
      δ * discWeight μ ν lam d n) :
    ∃ w : ℕ → X, (∀ n : ℕ, P₃ n (w n) = 0) ∧ (∀ n : ℕ,
        ‖w n‖ ≤ ((4 * D + 1) / (1 - c * (4 * D + 1))) * δ) ∧ (∀ n : ℕ, Summable (fun k : ℕ ↦
        discreteTrichotomyBack A P₂ n (n + k + 1) (A (n + k) (y (n + k)) +
          f (n + k) (y (n + k) + w (n + k)) - y (n + k + 1)))) ∧ (∀ n : ℕ, greenOp A P₁ P₂
        (fun m ↦ A m (y m) + f m (y m + w m) - y (m + 1)) n = w n) := by
  classical
  set q := c * (4 * D + 1); have h4D : 0 < 4 * D + 1 := by linarith [htrich.D_pos]
  have hq_nn : 0 ≤ q := mul_nonneg hc h4D.le; have h1q : 0 < 1 - q := sub_pos.mpr hq
  set C := (4 * D + 1) / (1 - q); have hC : 0 < C := div_pos h4D h1q; set r := (4 * D + 1) * δ
  let g : (ℕ → X) → ℕ → X := fun w m ↦ A m (y m) + f m (y m + w m) - y (m + 1)
  let u := picardSeq A P₁ P₂ f y; let N := adaptedDiscreteTrichotomyNorm A P₁ P₂ P₃ μ lam
  have hg0 : ∀ m : ℕ, ‖g (u 0) m‖ ≤ δ * discWeight μ ν lam d m := fun m ↦ by
    rw [show g (u 0) m = -(y (m + 1) - A m (y m) - f m (y m)) by simp [g, u, picardSeq]; abel,
      norm_neg]; exact hy m
  have hg_lip : ∀ {w₁ w₂ : ℕ → X} {R : ℝ}, (∀ m : ℕ, ‖w₁ m - w₂ m‖ ≤ R) → ∀ m : ℕ,
      ‖g w₁ m - g w₂ m‖ ≤ (c * R) * discWeight μ ν lam d m := fun {w₁ w₂ R} hR m ↦ by
    rw [show g w₁ m - g w₂ m = f m (y m + w₁ m) - f m (y m + w₂ m) by simp [g]]
    exact ((hf m _ _).trans (mul_le_mul_of_nonneg_left (by simpa using hR m) (mul_nonneg hc
      (discWeight_nonneg htrich hμ m)))).trans_eq (by ring)
  have hg_ball : ∀ {w : ℕ → X} {R : ℝ}, (∀ m : ℕ, ‖w m‖ ≤ R) → ∀ m : ℕ, ‖g w m‖ ≤ (δ + c * R) *
      discWeight μ ν lam d m := fun {w R} hw m ↦ by
    simpa only [add_sub_cancel] using ((norm_add_le (g (u 0) m) (g w m - g (u 0) m)).trans
      (add_le_add (hg0 m) (hg_lip (fun k ↦ by simpa [u, picardSeq] using hw k) m))).trans_eq
      (by ring)
  have hle := norm_le_adaptedDiscreteTrichotomyNorm htrich hμ
  have hlip_op : ∀ {w₁ w₂ : ℕ → X} {R : ℝ}, 0 ≤ R →
      (∀ n : ℕ, Summable (fun k : ℕ ↦ discreteTrichotomyBack A P₂ n (n + k + 1) (g w₁ (n + k)))) →
      (∀ n : ℕ, Summable (fun k : ℕ ↦ discreteTrichotomyBack A P₂ n (n + k + 1) (g w₂ (n + k)))) →
      (∀ m : ℕ, ‖w₁ m - w₂ m‖ ≤ R) →
      ∀ n : ℕ, N n (greenOp A P₁ P₂ (g w₁) n - greenOp A P₁ P₂ (g w₂) n) ≤ 2 * D * c * R :=
    fun {w₁ w₂ R} hR_nn hs₁ hs₂ hR n ↦ by
      rw [greenOp_sub A P₁ P₂ hs₁ hs₂ n]
      exact ((greenOp_properties htrich hμ (mul_nonneg hc hR_nn) (hg_lip hR)).2.2 n).trans_eq
        (by ring)
  have hpicard : ∀ k : ℕ, (∀ n : ℕ, P₃ n (u k n) = 0) ∧
      (∀ n : ℕ, N n (u k n) ≤ C * δ) ∧ (∀ n : ℕ, N n (u (k + 1) n - u k n) ≤ r * q ^ k) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun n ↦ by simp [u, picardSeq], fun n ↦ ?_, fun n ↦ ?_⟩
      · dsimp only [N]; rw [show u 0 n = 0 from rfl, adaptedDiscreteTrichotomyNorm_zero]
        exact mul_nonneg hC.le hδ.le
      · rw [show u 1 n - u 0 n = greenOp A P₁ P₂ (g (u 0)) n by simp [u, picardSeq, g]]
        exact ((greenOp_properties htrich hμ hδ.le hg0).2.2 n).trans ((mul_le_mul_of_nonneg_right
          (by linarith [htrich.D_pos] : 2 * D ≤ 4 * D + 1) hδ.le).trans_eq (by simp [r]))
    | succ k ih =>
      rcases ih with ⟨_, hbk, hdiffk⟩; have hM_nn : 0 ≤ δ + c * (C * δ) := by positivity
      have hpk := greenOp_properties htrich hμ hM_nn (hg_ball fun m ↦ (hle m _).trans (hbk m))
      have h1cC : δ + c * (C * δ) = (1 / (1 - q)) * δ := by
        dsimp only [C]; field_simp [h1q.ne']; dsimp only [q]; ring
      have hbk1 : ∀ n : ℕ, N n (u (k + 1) n) ≤ C * δ := fun n ↦ (hpk.2.2 n).trans <| by
        rw [h1cC, show 2 * D * ((1 / (1 - q)) * δ) = 2 * D * (1 / (1 - q)) * δ by ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [htrich.D_pos] :
          2 * D ≤ 4 * D + 1) (one_div_nonneg.mpr h1q.le)) hδ.le).trans_eq (by simp only [C]; ring)
      have hpk1 := greenOp_properties htrich hμ hM_nn (hg_ball fun m ↦ (hle m _).trans (hbk1 m))
      refine ⟨hpk.2.1, hbk1, fun n ↦ ?_⟩
      calc N n (u (k + 2) n - u (k + 1) n) ≤ 2 * D * c * (r * q ^ k) := hlip_op
            (mul_nonneg (mul_nonneg h4D.le hδ.le) (pow_nonneg hq_nn k)) hpk1.1 hpk.1
            (fun m ↦ (hle m _).trans (hdiffk m)) n
        _ = 2 * D * (c * (r * q ^ k)) := by ring
        _ ≤ (4 * D + 1) * (c * (r * q ^ k)) := mul_le_mul_of_nonneg_right
            (by linarith [htrich.D_pos]) (mul_nonneg hc (mul_nonneg (mul_nonneg h4D.le hδ.le)
              (pow_nonneg hq_nn k)))
        _ = r * q ^ (k + 1) := by simp only [r, q, pow_succ]; ring
  have hstep_dist : ∀ n k : ℕ, dist (u k n) (u (k + 1) n) ≤ r * q ^ k := fun n k ↦ by
    rw [dist_eq_norm, norm_sub_rev]; exact (hle n _).trans ((hpicard k).2.2 n)
  choose w hw_lim using fun n : ℕ ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q r hq (hstep_dist n))
  have hw_dist : ∀ k n : ℕ, ‖u k n - w n‖ ≤ C * δ * q ^ k := fun k n ↦ (dist_eq_norm (u k n) (w n)
    ▸ dist_le_of_le_geometric_of_tendsto q r hq (hstep_dist n) (hw_lim n) k).trans_eq
    (by simp only [C, r]; ring)
  have hw_norm : ∀ n : ℕ, ‖w n‖ ≤ C * δ := fun n ↦ by simpa [u, picardSeq] using hw_dist 0 n
  have hM_nn : 0 ≤ δ + c * (C * δ) := by positivity
  have hpw := greenOp_properties htrich hμ hM_nn (hg_ball hw_norm)
  refine ⟨w, fun n ↦ tendsto_nhds_unique (((P₃ n).continuous.continuousAt.tendsto.comp
    (hw_lim n)).congr fun k ↦ by rw [Function.comp_apply, (hpicard k).1 n]) tendsto_const_nhds,
    hw_norm, hpw.1, fun n ↦ ?_⟩
  have hbound : ∀ k : ℕ, ‖u (k + 1) n - greenOp A P₁ P₂ (g w) n‖ ≤ (2 * D * c * C * δ) * q ^ k :=
    fun k ↦ by
      have hpk := greenOp_properties htrich hμ hM_nn (hg_ball fun m ↦ (hle m _).trans ((hpicard
        k).2.1 m))
      change ‖greenOp A P₁ P₂ (g (u k)) n - greenOp A P₁ P₂ (g w) n‖ ≤ _; rw [norm_sub_rev]
      exact ((hle n _).trans (hlip_op (mul_nonneg (mul_nonneg hC.le hδ.le) (pow_nonneg hq_nn k))
        hpw.1 hpk.1 (fun m ↦ by simpa [norm_sub_rev] using hw_dist k m) n)).trans_eq (by ring)
  have hlim_q : Tendsto (fun k : ℕ ↦ (2 * D * c * C * δ) * q ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq).const_mul _
  exact tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦
    norm_nonneg _) hbound hlim_q)) ((hw_lim n).comp (tendsto_add_atTop_nat 1))
end Helpers

/-- Repaired discrete quasi-shadowing (`arXiv:2012.06797v1`, Theorem 6.2, lines 897–916): for
three-way $(\mu, \nu)$-trichotomies with $\nu_{n+1}^d$-weighted Lipschitz and pseudo-orbit bounds,
the central residual lies in $\mathrm{Im}\,P^3_{n+1}$ with sharp bound $C\delta(2D+1)$. -/
theorem discrete_quasiShadowing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d c : ℝ}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    {f : ℕ → X → X} (hc : 0 ≤ c) (hf : ∀ n : ℕ, ∀ x z : X, ‖f n x - f n z‖ ≤ c *
      ((μ (n + 1) ^ lam - μ n ^ lam) / (μ (n + 1) ^ lam * ν (n + 1) ^ d)) * ‖x - z‖)
    (hq : c * (4 * D + 1) < 1) : ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ y : ℕ → X, (∀ n : ℕ,
      ‖y (n + 1) - A n (y n) - f n (y n)‖ ≤ δ * ((μ (n + 1) ^ lam - μ n ^ lam) /
        (μ (n + 1) ^ lam * ν (n + 1) ^ d))) → ∃ x : ℕ → X, (∀ n : ℕ, P₃ n (x n - y n) = 0) ∧
      (∀ n : ℕ, ‖x n - y n‖ ≤ C * δ) ∧ (∀ n : ℕ, x (n + 1) - A n (x n) - f n (x n) ∈
        LinearMap.range (P₃ (n + 1) : X →ₗ[ℝ] X)) ∧ (∀ n : ℕ,
        ‖x (n + 1) - A n (x n) - f n (x n)‖ ≤ C * δ * (2 * D + 1)) := by
  have hD := htrich.D_pos; have h1q : 0 < 1 - c * (4 * D + 1) := sub_pos.mpr hq
  set C := (4 * D + 1) / (1 - c * (4 * D + 1)); have hC : 0 < C := div_pos (by linarith) h1q
  refine ⟨C, hC, fun δ hδ y hy ↦ ?_⟩
  obtain ⟨w, hw_P3, hw_norm, hpw, hw_fp⟩ := exists_greenOp_fixedPoint htrich hμ hc hf hq hδ hy
  let g : ℕ → X := fun m ↦ A m (y m) + f m (y m + w m) - y (m + 1)
  have hres : ∀ n : ℕ, (y (n + 1) + w (n + 1)) - A n (y n + w n) - f n (y n + w n) =
      -P₃ (n + 1) (g n) := fun n ↦ by
    have hstep := greenOp_step htrich (g := g) hpw n
    rw [hw_fp (n + 1), hw_fp n, htrich.P₁_add_P₂_eq_id_sub_P₃ (n + 1), sub_apply,
      ContinuousLinearMap.id_apply] at hstep
    rw [show (y (n + 1) + w (n + 1)) - A n (y n + w n) - f n (y n + w n) =
        (w (n + 1) - A n (w n)) - g n by simp only [g, map_add]; abel, hstep]; abel
  refine ⟨fun n ↦ y n + w n, fun n ↦ by simpa using hw_P3 n,
    fun n ↦ by simpa using hw_norm n, fun n ↦ ⟨-g n, by rw [hres n, map_neg]; rfl⟩, fun n ↦ ?_⟩
  rw [hres n, norm_neg]
  have hgn : ‖g n‖ ≤ (δ + c * (C * δ)) * discWeight μ ν lam d n := by
    have h0 : ‖A n (y n) + f n (y n) - y (n + 1)‖ ≤ δ * discWeight μ ν lam d n := by
      rw [show A n (y n) + f n (y n) - y (n + 1) = -(y (n + 1) - A n (y n) - f n (y n)) by abel,
        norm_neg]; exact hy n
    have hlip : ‖f n (y n + w n) - f n (y n)‖ ≤ c * (C * δ) * discWeight μ ν lam d n := by
      have h := (hf n (y n + w n) (y n)).trans (mul_le_mul_of_nonneg_left
        (by simpa using hw_norm n) (mul_nonneg hc (discWeight_nonneg htrich hμ n)))
      rw [discWeight]; exact h.trans_eq (by ring)
    rw [show g n = (A n (y n) + f n (y n) - y (n + 1)) + (f n (y n + w n) - f n (y n)) by
      simp only [g]; abel]
    exact ((norm_add_le _ _).trans (add_le_add h0 hlip)).trans_eq (by ring)
  have hnu := Real.rpow_pos_of_pos (zero_lt_one.trans_le (htrich.one_le_nu (n + 1))) d
  have h1cC : 1 + c * C ≤ C := by
    rw [show 1 + c * C = 1 / (1 - c * (4 * D + 1)) by dsimp only [C]; field_simp [h1q.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) h1q.le
  calc ‖P₃ (n + 1) (g n)‖ ≤ (2 * D + 1) * ν (n + 1) ^ d * ‖g n‖ :=
        htrich.norm_P₃_apply_le hμ (n + 1) (g n)
    _ ≤ (2 * D + 1) * (1 + c * C) * δ * ((μ (n + 1) ^ lam - μ n ^ lam) / μ (n + 1) ^ lam) := by
        refine (mul_le_mul_of_nonneg_left hgn (mul_nonneg (by linarith) hnu.le)).trans_eq ?_
        rw [discWeight]; field_simp [hnu.ne']
    _ ≤ C * δ * (2 * D + 1) := (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        h1cC (by linarith)) hδ.le) (div_le_one_of_le₀ (sub_le_self _ (hμ.rpow_pos n lam).le)
          (hμ.rpow_pos (n + 1) lam).le) (div_nonneg (hμ.rpow_sub_pos htrich.lam_pos n).le
            (hμ.rpow_pos _ lam).le) (by positivity)).trans_eq (by ring)

/-- Weighted residual bounds (`arXiv:2012.06797v1`, equation (6.9)) for
`discrete_quasiShadowing`. -/
theorem discrete_quasiShadowing_nu {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d c : ℝ}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    {f : ℕ → X → X} (hc : 0 ≤ c) (hf : ∀ n : ℕ, ∀ x z : X, ‖f n x - f n z‖ ≤ c *
      ((μ (n + 1) ^ lam - μ n ^ lam) / (μ (n + 1) ^ lam * ν (n + 1) ^ d)) * ‖x - z‖)
    (hq : c * (4 * D + 1) < 1) : ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ y : ℕ → X, (∀ n : ℕ,
      ‖y (n + 1) - A n (y n) - f n (y n)‖ ≤ δ * ((μ (n + 1) ^ lam - μ n ^ lam) /
        (μ (n + 1) ^ lam * ν (n + 1) ^ d))) → ∃ x : ℕ → X, (∀ n : ℕ, P₃ n (x n - y n) = 0) ∧
      (∀ n : ℕ, ‖x n - y n‖ ≤ C * δ) ∧ (∀ n : ℕ, x (n + 1) - A n (x n) - f n (x n) ∈
        LinearMap.range (P₃ (n + 1) : X →ₗ[ℝ] X)) ∧
      (∀ n : ℕ, ‖x (n + 1) - A n (x n) - f n (x n)‖ ≤ C * δ * (2 * D + 1) * ν n ^ d) ∧
      (∀ n : ℕ, ‖x (n + 1) - A n (x n) - f n (x n)‖ ≤ C * δ * (2 * D + 1) * ν (n + 1) ^ d) := by
  obtain ⟨C, hC, h⟩ := discrete_quasiShadowing htrich hμ hc hf hq
  refine ⟨C, hC, fun δ hδ y hy ↦ ?_⟩; obtain ⟨x, hp, hx, hr, hb⟩ := h δ hδ y hy
  have hnn := mul_nonneg (mul_nonneg hC.le hδ.le) (by linarith [htrich.D_pos] : 0 ≤ 2 * D + 1)
  exact ⟨x, hp, hx, hr, fun n ↦ (hb n).trans (le_mul_of_one_le_right hnn (htrich.one_le_nu_rpow n)),
    fun n ↦ (hb n).trans (le_mul_of_one_le_right hnn (htrich.one_le_nu_rpow (n + 1)))⟩

/-- Under `∀ n, ν (n + 1) ≤ K * ν n` (`1 ≤ K`), the `ν n ^ d`-weighted Lipschitz and pseudo-orbit
hypotheses imply the repaired discrete quasi-shadowing conclusions with constant `K ^ d * C₀`. -/
theorem discrete_quasiShadowing_of_bounded_nu_ratio {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ}
    {D lam d c K : ℝ} (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsDiscreteMuRate μ) (hK : 1 ≤ K) (hnu : ∀ n : ℕ, ν (n + 1) ≤ K * ν n)
    {f : ℕ → X → X} (hc : 0 ≤ c) (hf : ∀ n : ℕ, ∀ x z : X, ‖f n x - f n z‖ ≤ c *
      ((μ (n + 1) ^ lam - μ n ^ lam) / (μ (n + 1) ^ lam * ν n ^ d)) * ‖x - z‖)
    (hq : c * K ^ d * (4 * D + 1) < 1) : ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ y : ℕ → X, (∀ n : ℕ,
      ‖y (n + 1) - A n (y n) - f n (y n)‖ ≤ δ * ((μ (n + 1) ^ lam - μ n ^ lam) /
        (μ (n + 1) ^ lam * ν n ^ d))) → ∃ x : ℕ → X, (∀ n : ℕ, P₃ n (x n - y n) = 0) ∧
      (∀ n : ℕ, ‖x n - y n‖ ≤ C * δ) ∧ (∀ n : ℕ, x (n + 1) - A n (x n) - f n (x n) ∈
        LinearMap.range (P₃ (n + 1) : X →ₗ[ℝ] X)) ∧ (∀ n : ℕ,
        ‖x (n + 1) - A n (x n) - f n (x n)‖ ≤ C * δ * (2 * D + 1)) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK; have hKd_pos := Real.rpow_pos_of_pos hK_pos d
  have hratio : ∀ n : ℕ, (μ (n + 1) ^ lam - μ n ^ lam) / (μ (n + 1) ^ lam * ν n ^ d) ≤ K ^ d *
      ((μ (n + 1) ^ lam - μ n ^ lam) / (μ (n + 1) ^ lam * ν (n + 1) ^ d)) := fun n ↦ by
    have hnu_n := zero_lt_one.trans_le (htrich.one_le_nu n)
    have hnu_n1 := zero_lt_one.trans_le (htrich.one_le_nu (n + 1))
    have hpow : ν (n + 1) ^ d ≤ K ^ d * ν n ^ d := by
      simpa only [Real.mul_rpow hK_pos.le hnu_n.le] using
        Real.rpow_le_rpow hnu_n1.le (hnu n) htrich.d_nonneg
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (hμ.rpow_pos _ lam) (Real.rpow_pos_of_pos hnu_n
      d)) (mul_pos (hμ.rpow_pos _ lam) (Real.rpow_pos_of_pos hnu_n1 d))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (hμ.rpow_pos _ lam).le)
      (hμ.rpow_sub_pos htrich.lam_pos n).le).trans_eq (by ring)
  obtain ⟨C₀, hC₀, h⟩ := discrete_quasiShadowing htrich hμ (mul_nonneg hc hKd_pos.le) (fun n x z ↦
    (hf n x z).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hratio n)
      hc).trans_eq (by ring)) (norm_nonneg _))) hq
  refine ⟨K ^ d * C₀, mul_pos hKd_pos hC₀, fun δ hδ y hy ↦ ?_⟩
  obtain ⟨x, hp, hx, hr, hb⟩ := h (K ^ d * δ) (mul_pos hKd_pos hδ) y fun n ↦
    (hy n).trans ((mul_le_mul_of_nonneg_left (hratio n) hδ.le).trans_eq (by ring))
  exact ⟨x, hp, fun n ↦ (hx n).trans_eq (by ring), hr, fun n ↦ (hb n).trans_eq (by ring)⟩

/-- Discrete nonlinear shadowing when `P₃ = 0` (`arXiv:2012.06797v1`, line 1158). -/
theorem discrete_shadowing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d c : ℝ}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (hP₃ : ∀ n : ℕ, P₃ n = 0) {f : ℕ → X → X} (hc : 0 ≤ c) (hf : ∀ n : ℕ, ∀ x z : X,
      ‖f n x - f n z‖ ≤ c * ((μ (n + 1) ^ lam - μ n ^ lam) /
        (μ (n + 1) ^ lam * ν (n + 1) ^ d)) * ‖x - z‖) (hq : c * (4 * D + 1) < 1) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ y : ℕ → X, (∀ n : ℕ, ‖y (n + 1) - A n (y n) - f n (y n)‖ ≤
      δ * ((μ (n + 1) ^ lam - μ n ^ lam) / (μ (n + 1) ^ lam * ν (n + 1) ^ d))) →
      ∃ x : ℕ → X, (∀ n : ℕ, x (n + 1) = A n (x n) + f n (x n)) ∧
        (∀ n : ℕ, ‖x n - y n‖ ≤ C * δ) := by
  obtain ⟨C, hC, h⟩ := discrete_quasiShadowing htrich hμ hc hf hq
  refine ⟨C, hC, fun δ hδ y hy ↦ ?_⟩; obtain ⟨x, _, hx, hr, _⟩ := h δ hδ y hy
  refine ⟨x, fun n ↦ ?_, hx⟩; obtain ⟨u, hu⟩ := hr n
  have hzero : x (n + 1) - A n (x n) - f n (x n) = 0 := by
    rw [← hu]; change P₃ (n + 1) u = 0; rw [hP₃ (n + 1), zero_apply]
  rw [← sub_zero (x (n + 1)), ← hzero]; abel

/-- Discrete linear shadowing when `P₃ = 0` (`arXiv:2012.06797v1`, line 1158). -/
theorem discrete_linear_shadowing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam d : ℝ}
    (htrich : HasDiscreteTrichotomyWith A P₁ P₂ P₃ μ ν D lam d) (hμ : IsDiscreteMuRate μ)
    (hP₃ : ∀ n : ℕ, P₃ n = 0) : ∃ C > 0, ∀ δ : ℝ, 0 < δ → ∀ y : ℕ → X, (∀ n : ℕ,
      ‖y (n + 1) - A n (y n)‖ ≤ δ * ((μ (n + 1) ^ lam - μ n ^ lam) /
        (μ (n + 1) ^ lam * ν (n + 1) ^ d))) →
      ∃ x : ℕ → X, (∀ n : ℕ, x (n + 1) = A n (x n)) ∧ (∀ n : ℕ, ‖x n - y n‖ ≤ C * δ) := by
  obtain ⟨C, hC, h⟩ := discrete_shadowing htrich hμ hP₃ (f := fun _ _ ↦ 0) le_rfl
    (fun _ _ _ ↦ by simp) (by norm_num)
  refine ⟨C, hC, fun δ hδ y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := h δ hδ y fun n ↦ by simpa only [sub_zero] using hy n
  exact ⟨x, fun n ↦ by simpa only [add_zero] using hx n, hxy⟩
end DiscreteShadowing

/-! ### 6. Non-vacuity and separation witnesses -/

section Witnesses

private noncomputable def proj₁ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
private noncomputable def proj₂ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
private noncomputable def proj₃ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
private noncomputable def diagOp : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (1 / 2 : ℝ) • proj₁ + (2 : ℝ) • proj₂ + proj₃
private lemma discreteEvol_diagOp (m n : ℕ) (hnm : n ≤ m) : Dynamics.discreteEvol
    (fun _ : ℕ ↦ diagOp) m n = ((1 / 2 : ℝ) ^ (m - n)) • proj₁ + ((2 : ℝ) ^ (m - n)) • proj₂ +
    proj₃ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; induction d with
  | zero => rw [add_zero, Dynamics.discreteEvol_self]; ext <;> simp [proj₁, proj₂, proj₃]
  | succ d ih =>
    rw [← Nat.add_assoc, Dynamics.discreteEvol_succ_left _ (Nat.le_add_right n d),
      ih (Nat.le_add_right n d), show n + d - n = d by omega, show n + d + 1 - n = d + 1 by omega]
    ext <;> simp [diagOp, proj₁, proj₂, proj₃, pow_succ'] <;> ring
private lemma isRangeEquiv_proj₂_smul (c : ℝ) (hc : c ≠ 0) :
    IsRangeEquiv (c • proj₂) proj₂ proj₂ := by
  let R := LinearMap.range (proj₂ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ))
  let mk : ℝ → R →L[ℝ] R := fun a ↦ ((a • ContinuousLinearMap.id ℝ _).comp
      R.subtypeL).codRestrict R fun v ↦ by
    obtain ⟨u, hu⟩ := v.2
    exact ⟨a • u, by change proj₂ (a • u) = a • (v : ℝ × ℝ × ℝ); rw [map_smul, ← hu]; rfl⟩
  refine ⟨ContinuousLinearEquiv.equivOfInverse (mk c) (mk c⁻¹)
    (fun _ ↦ by ext <;> simp [mk, hc]) (fun _ ↦ by ext <;> simp [mk, hc]), fun v ↦ ?_⟩
  obtain ⟨u, hu⟩ := v.2; change c • (v : ℝ × ℝ × ℝ) = (c • proj₂) (v : ℝ × ℝ × ℝ)
  rw [← hu, smul_apply]; simp [proj₂]

/-- Concrete 3-way discrete trichotomy witness on `ℝ × ℝ × ℝ` with `A = diag(1/2, 2, 1)`. -/
theorem exists_threeWay_discreteTrichotomy :
    ∃ (A P₁ P₂ P₃ : ℕ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)), HasDiscreteTrichotomyWith A P₁ P₂ P₃
      Dynamics.discreteExpRate (fun _ ↦ 1) 1 (Real.log 2) 0 ∧ P₁ 0 ≠ 0 ∧ P₂ 0 ≠ 0 ∧ P₃ 0 ≠ 0 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hrate : ∀ a b : ℕ, b ≤ a → (1 : ℝ) * (Dynamics.discreteExpRate a /
      Dynamics.discreteExpRate b) ^ (-Real.log 2) * (1 : ℝ) ^ (0 : ℝ) = (1 / 2 : ℝ) ^ (a - b) := by
    intro a b hab; rw [Real.rpow_zero, mul_one, one_mul, Dynamics.discreteExpRate_apply,
      Dynamics.discreteExpRate_apply, ← Real.exp_sub, ← Nat.cast_sub hab, ← Real.exp_mul]
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num),
      one_div], ← Real.exp_nat_mul]
  refine ⟨fun _ ↦ diagOp, fun _ ↦ proj₁, fun _ ↦ proj₂, fun _ ↦ proj₃, ?_,
    fun h0 ↦ by have := DFunLike.congr_fun h0 (1, 0, 0); simp [proj₁] at this,
    fun h0 ↦ by have := DFunLike.congr_fun h0 (0, 1, 0); simp [proj₂] at this,
    fun h0 ↦ by have := DFunLike.congr_fun h0 (0, 0, 1); simp [proj₃] at this⟩
  refine ⟨zero_lt_one, Real.log_pos (by norm_num), le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ by ext <;> simp [proj₁, proj₂, proj₃],
    fun _ ↦ by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [proj₁, proj₂, proj₃],
    fun _ ↦ by refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [diagOp, proj₁, proj₂, proj₃],
    fun _ ↦ ?_, fun m n hnm ↦ ?_, fun m n hmn ↦ ?_⟩
  · obtain ⟨e, he⟩ := isRangeEquiv_proj₂_smul (2 : ℝ) (by norm_num)
    refine ⟨e, fun v ↦ ?_⟩; obtain ⟨u, hu⟩ := v.2; rw [he v]
    simp [diagOp, proj₁, proj₂, proj₃, show (v : ℝ × ℝ × ℝ) = (0, u.2.1, 0) by
      simpa [proj₂] using hu.symm]
  · rw [discreteEvol_diagOp m n hnm, hrate m n hnm]
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hhalf (m - n)) fun x ↦ ?_
    rw [show (((1 / 2 : ℝ) ^ (m - n)) • proj₁ + ((2 : ℝ) ^ (m - n)) • proj₂ + proj₃).comp
        proj₁ x = ((1 / 2 : ℝ) ^ (m - n) * x.1, 0, 0) by ext <;> simp [proj₁, proj₂, proj₃],
      Prod.norm_mk, Prod.norm_mk, norm_zero, max_self, max_eq_left (norm_nonneg _), norm_mul,
      Real.norm_of_nonneg (pow_nonneg hhalf (m - n))]
    exact mul_le_mul_of_nonneg_left (norm_fst_le x) (pow_nonneg hhalf (m - n))
  · have hback : discreteTrichotomyBack (fun _ : ℕ ↦ diagOp) (fun _ : ℕ ↦ proj₂) m n =
        ((1 / 2 : ℝ) ^ (n - m)) • proj₂ := by
      symm; refine eq_discreteTrichotomyBack_of_comp hmn ?_ (fun x ↦ ⟨(1 / 2 : ℝ) ^ (n - m) • x,
          by change proj₂ ((1 / 2 : ℝ) ^ (n - m) • x) = _; rw [map_smul, smul_apply]⟩)
        (by rw [discreteEvol_diagOp n m hmn]; ext <;> simp [proj₁, proj₂, proj₃])
      obtain ⟨e, he⟩ := isRangeEquiv_proj₂_smul ((2 : ℝ) ^ (n - m)) (pow_ne_zero _ (by norm_num))
      refine ⟨e, fun v ↦ ?_⟩; obtain ⟨u, hu⟩ := v.2; rw [he v, discreteEvol_diagOp n m hmn]
      simp [proj₁, proj₂, proj₃, show (v : ℝ × ℝ × ℝ) = (0, u.2.1, 0) by
        simpa [proj₂] using hu.symm]
    rw [hback, hrate n m hmn]
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hhalf (n - m)) fun x ↦ ?_
    rw [show (((1 / 2 : ℝ) ^ (n - m)) • proj₂) x = (0, (1 / 2 : ℝ) ^ (n - m) * x.2.1, 0) by
        ext <;> simp [proj₂], Prod.norm_mk, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
      max_eq_right (norm_nonneg _), norm_mul, Real.norm_of_nonneg (pow_nonneg hhalf (n - m))]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le x.2).trans (norm_snd_le x))
      (pow_nonneg hhalf (n - m))

/-- Negative `[Nontrivial]` witness: on any nontrivial normed space `X`, `A n = id` does not admit
a uniform (`d = 0`) discrete trichotomy with `P₃ = 0`. -/
theorem not_hasDiscreteTrichotomyWith_id_of_P₃_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {P₁ P₂ P₃ : ℕ → X →L[ℝ] X} {μ ν : ℕ → ℝ} {D lam : ℝ}
    (hμ : IsDiscreteMuRate μ) (hP₃ : ∀ n : ℕ, P₃ n = 0) :
    ¬ HasDiscreteTrichotomyWith (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ X) P₁ P₂ P₃ μ ν D lam 0 := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hev_id : ∀ m n : ℕ, n ≤ m → Dynamics.discreteEvol (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ X)
      m n = ContinuousLinearMap.id ℝ X := fun m n hnm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, Dynamics.discreteEvol_succ_left _ (Nat.le_add_right n k),
        ih (Nat.le_add_right n k), ContinuousLinearMap.id_comp]
  have hlim' : Tendsto (fun n : ℕ ↦ μ n ^ (-lam)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop h.lam_pos).comp hμ.tendsto_atTop
  have hlim : Tendsto (fun n : ℕ ↦ D * (μ n / μ 0) ^ (-lam) * ‖v‖) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ D * (μ n / μ 0) ^ (-lam) * ‖v‖) = fun n : ℕ ↦ D * μ 0 ^ lam * ‖v‖ *
        μ n ^ (-lam) from funext fun n ↦ by
      rw [rpow_neg_div_eq (hμ.pos n) (hμ.pos 0), Real.rpow_neg (hμ.pos n).le]; ring]
    simpa only [mul_zero] using hlim'.const_mul (D * μ 0 ^ lam * ‖v‖)
  by_cases hP₁v : P₁ 0 v = 0
  · have hP₂v : P₂ 0 v = v := by simpa only [add_apply, hP₁v, hP₃ 0, zero_apply, zero_add,
      add_zero, ContinuousLinearMap.id_apply] using DFunLike.congr_fun (h.sum_proj 0) v
    have hP₂c : ∀ n : ℕ, P₂ n = P₂ 0 := fun n ↦ by
      have h1 := h.discreteEvol_comm₂ (Nat.zero_le n); rwa [hev_id n 0 (Nat.zero_le n),
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, eq_comm] at h1
    refine absurd (ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_))
      (not_le.mpr (norm_pos_iff.mpr hv))
    have hback : discreteTrichotomyBack (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ X) P₂ 0 n = P₂ 0 :=
      (eq_discreteTrichotomyBack_of_comp (Nat.zero_le n)
        (h.discreteEvol_isRangeEquiv₂ (Nat.zero_le n)) (fun x ↦ ⟨x, rfl⟩)
        (by rw [hev_id n 0 (Nat.zero_le n), ContinuousLinearMap.id_comp, hP₂c n])).symm
    have hb := h.bound₂ (Nat.zero_le n); rw [hback, Real.rpow_zero, mul_one] at hb
    have hle := ContinuousLinearMap.le_opNorm (P₂ 0) v; rw [hP₂v] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  · refine absurd (ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_))
      (not_le.mpr (norm_pos_iff.mpr hP₁v))
    have hb := h.bound₁ (Nat.zero_le n)
    rw [hev_id n 0 (Nat.zero_le n), ContinuousLinearMap.id_comp, Real.rpow_zero, mul_one] at hb
    exact (ContinuousLinearMap.le_opNorm (P₁ 0) v).trans (mul_le_mul_of_nonneg_right hb
      (norm_nonneg v))
end Witnesses
end Papers.arxiv_2012_06797
