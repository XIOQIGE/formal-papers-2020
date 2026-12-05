module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Mosunov, "On the Area of the
   Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities",
   arXiv:2012.13274, https://arxiv.org/abs/2012.13274, DOI: https://doi.org/10.1112/mtk.12087.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BinaryForm.BeanExtremal
public import Papers.arxiv_2012_13274.ChebyshevTBeanBound
public import Papers.arxiv_2012_13274.ChebyshevUBeanBound
public import Papers.arxiv_2012_13274.TrigMinpoly

import PaperLib.NumberTheory.Cyclotomic.Evaluation
import PaperLib.NumberTheory.Cyclotomic.RealMinpoly

/-!
# Bean's Conjecture and Asymptotics of $Q(\Psi_n)$, $Q(\Pi_n)$, $Q(T_n)$, $Q(U_n)$

This module completes Section 8 of Mosunov (`arXiv:2012.13274`):

1. **Asymptotics of Bean's invariant for $\Psi_n$ and $\Pi_n$**:
   - From $1 \le |D_{\Psi_n}| \le n^{\varphi(n)/2}$ (`one_le_norm_binaryFormClassicDiscr_psiForm`,
     `norm_binaryFormClassicDiscr_psiForm_le`) and $n^{1/(\varphi(n)/2 - 1)} \to 1$
     (`Nat.tendsto_rpow_inv_half_totient_sub_one`), we prove
     $\lim_{n \to \infty} |D_{\Psi_n}|^{1/(d_n (d_n - 1))} = 1$ where $d_n = \varphi(n) / 2$.
   - Combining with Theorem 1.1 (`tendsto_fundamentalRegionArea_psiForm`) and Corollary 1.2
     (`piForm_eq_psiForm_sinConjIndex`, `tendsto_sinConjIndex`) yields
     $\lim_{n \to \infty} Q(\Psi_n) = \lim_{n \to \infty} Q(\Pi_n) = 16 / 3$.
2. **Full Proposition 8.1**:
   - Combines $Q(T_n) \le Q(S_n)$ and $Q(U_n) \le Q(S_n)$ for all $n \ge 3$ with all four limits
     $\lim_{n \to \infty} Q(\Psi_n) = \lim_{n \to \infty} Q(\Pi_n) = \lim_{n \to \infty} Q(T_n) =
     \lim_{n \to \infty} Q(U_n) = 16 / 3$.
3. **Conjecture 1.5**:
   - Records the conditional maximality of $S_n$ and limit $M_n \to 2\pi$ under the canonical
     `Polynomial.BeanConjecture` predicate from `PaperLib.NumberTheory.BinaryForm.BeanExtremal`.

## Main declarations

- `Papers.arxiv_2012_13274.tendsto_norm_discr_rpow_psiForm`,
  `Papers.arxiv_2012_13274.tendsto_beanInvariant_psiForm`,
  `Papers.arxiv_2012_13274.tendsto_beanInvariant_psiForm_natDegree`,
  `Papers.arxiv_2012_13274.beanInvariant_piForm_eq`,
  `Papers.arxiv_2012_13274.tendsto_beanInvariant_piForm`.
- `Papers.arxiv_2012_13274.proposition_bean`.
- `Papers.arxiv_2012_13274.beanConjecture_scaledBeanForm_sup_and_limit`,
  `Papers.arxiv_2012_13274.beanConjecture_eq_iff_isComplexScaleGL2REquiv_scaledBeanForm`.
- `Papers.arxiv_2012_13274.beanInvariant_psiForm_seven_pos`,
  `Papers.arxiv_2012_13274.beanInvariant_chebyshev_three_eq_scaledBeanForm`.

## Source correspondence

Corresponds to `mosunov-chebyshev-area.tex` (`arXiv:2012.13274`):

- Section 1 (, `lines 218–257`) and Section 8 (,
  Proposition 8.1 , `lines 1034–1125`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open Filter Polynomial Topology

/-! ### Section 1: Discriminant Root Limit and Bean Invariant Limits for $\Psi_n$ and $\Pi_n$ -/

private lemma eventually_six_le_totient :
    ∀ᶠ n : ℕ in atTop, 6 ≤ n.totient := by
  filter_upwards [eventually_ge_atTop 72] with n hn
  have hreal : (6 : ℝ) ≤ (n.totient : ℝ) :=
    ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by
      have : (72 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)).trans (Nat.sqrt_half_le_totient n)
  exact_mod_cast hreal

/-- The normalized discriminant root $|D_{\Psi_n}|^{1/(d_n(d_n - 1))}$ with $d_n = \varphi(n) / 2$
converges to $1$ as $n \to \infty$. -/
theorem tendsto_norm_discr_rpow_psiForm :
    Tendsto
      (fun n : ℕ ↦
        ‖binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖ ^
          ((1 : ℝ) / (((n.totient / 2 : ℕ) : ℝ) * (((n.totient / 2 : ℕ) : ℝ) - 1))))
      atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    Nat.tendsto_rpow_inv_half_totient_sub_one ?_ ?_
  · filter_upwards [eventually_six_le_totient] with n hn
    have h1 : (1 : ℝ) ≤ ‖binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖ :=
      one_le_norm_binaryFormClassicDiscr_psiForm (by omega)
    have hd3 : (3 : ℝ) ≤ ((n.totient / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ n.totient / 2)
    have hexp_nn :
        0 ≤ (1 : ℝ) / (((n.totient / 2 : ℕ) : ℝ) * (((n.totient / 2 : ℕ) : ℝ) - 1)) := by
      have : 0 < ((n.totient / 2 : ℕ) : ℝ) * (((n.totient / 2 : ℕ) : ℝ) - 1) := by nlinarith
      positivity
    exact Real.one_le_rpow h1 hexp_nn
  · filter_upwards [eventually_six_le_totient, eventually_ge_atTop 3] with n hphi hn3
    have hD_le :
        ‖binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖ ≤ (n : ℝ) ^ (n.totient / 2) :=
      norm_binaryFormClassicDiscr_psiForm_le (by omega)
    have hd_cast : ((n.totient / 2 : ℕ) : ℝ) = (n.totient : ℝ) / 2 := by
      have hev : Even n.totient := Nat.totient_even (by omega)
      obtain ⟨k, hk⟩ := hev
      have hdiv : n.totient / 2 = k := by omega
      rw [hdiv, hk, Nat.cast_add]; ring
    have hd3 : (3 : ℝ) ≤ (n.totient : ℝ) / 2 := by
      have : (6 : ℝ) ≤ (n.totient : ℝ) := by exact_mod_cast hphi
      linarith
    have hexp_nn :
        0 ≤ (1 : ℝ) / (((n.totient / 2 : ℕ) : ℝ) * (((n.totient / 2 : ℕ) : ℝ) - 1)) := by
      rw [hd_cast]
      have : 0 < (n.totient : ℝ) / 2 * ((n.totient : ℝ) / 2 - 1) := by nlinarith
      positivity
    have hstep :
        ‖binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖ ^
            ((1 : ℝ) / (((n.totient / 2 : ℕ) : ℝ) * (((n.totient / 2 : ℕ) : ℝ) - 1))) ≤
          ((n : ℝ) ^ (n.totient / 2)) ^
            ((1 : ℝ) / (((n.totient / 2 : ℕ) : ℝ) * (((n.totient / 2 : ℕ) : ℝ) - 1))) :=
      Real.rpow_le_rpow (norm_nonneg _) hD_le hexp_nn
    refine hstep.trans_eq ?_
    rw [← Real.rpow_natCast (n : ℝ) (n.totient / 2), ← Real.rpow_mul (by positivity), hd_cast]
    congr 1
    have hne1 : (n.totient : ℝ) / 2 ≠ 0 := by linarith
    have hne2 : (n.totient : ℝ) / 2 - 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]

/-- Bean's invariant $Q(\Psi_n)$ (indexed by degree $\varphi(n) / 2$) converges to $16 / 3$
as $n \to \infty$. -/
theorem tendsto_beanInvariant_psiForm :
    Tendsto (fun n : ℕ ↦ beanInvariant (n.totient / 2) (psiForm n)) atTop (nhds (16 / 3)) := by
  have hprod := tendsto_norm_discr_rpow_psiForm.mul tendsto_fundamentalRegionArea_psiForm
  rw [one_mul] at hprod
  exact hprod.congr fun n ↦ (beanInvariant_def (n.totient / 2) (psiForm n)).symm

/-- Bean's invariant $Q(\Psi_n)$ (indexed by $\deg \Psi_n$) converges to $16 / 3$
as $n \to \infty$. -/
theorem tendsto_beanInvariant_psiForm_natDegree :
    Tendsto (fun n : ℕ ↦ beanInvariant (psiPoly n).natDegree (psiForm n))
      atTop (nhds (16 / 3)) := by
  refine tendsto_beanInvariant_psiForm.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [natDegree_psiPoly hn]

/-- For every $1 \le n$, Bean's invariant of $\Pi_n$ equals that of $\Psi_{c(n)}$. -/
theorem beanInvariant_piForm_eq {n : ℕ} (hn : 1 ≤ n) :
    beanInvariant (piPoly n).natDegree (piForm n) =
      beanInvariant (psiPoly (sinConjIndex n)).natDegree (psiForm (sinConjIndex n)) := by
  rw [piPoly_eq_psiPoly_sinConjIndex hn, piForm_eq_psiForm_sinConjIndex hn]

/-- Bean's invariant $Q(\Pi_n)$ converges to $16 / 3$ as $n \to \infty$. -/
theorem tendsto_beanInvariant_piForm :
    Tendsto (fun n : ℕ ↦ beanInvariant (piPoly n).natDegree (piForm n)) atTop (nhds (16 / 3)) := by
  refine (tendsto_beanInvariant_psiForm_natDegree.comp tendsto_sinConjIndex).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (beanInvariant_piForm_eq hn).symm

/-! ### Section 2: Proposition 8.1 and Conjecture 1.5 -/

/-- **Proposition 8.1**: for every integer $n \ge 3$,
$Q(T_n) \le Q(S_n)$ and $Q(U_n) \le Q(S_n)$, and all four families $\Psi_n$, $\Pi_n$, $T_n$, $U_n$
have Bean's invariant converging to $16 / 3$ as $n \to \infty$. -/
theorem proposition_bean :
    (∀ n : ℕ, 3 ≤ n →
      beanInvariant n (chebyshevTForm n) ≤
        beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) ∧
      beanInvariant n (chebyshevUForm n) ≤
        beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n))) ∧
    Tendsto (fun n : ℕ ↦ beanInvariant (psiPoly n).natDegree (psiForm n)) atTop (nhds (16 / 3)) ∧
    Tendsto (fun n : ℕ ↦ beanInvariant (piPoly n).natDegree (piForm n)) atTop (nhds (16 / 3)) ∧
    Tendsto (fun n : ℕ ↦ beanInvariant n (chebyshevTForm n)) atTop (nhds (16 / 3)) ∧
    Tendsto (fun n : ℕ ↦ beanInvariant n (chebyshevUForm n)) atTop (nhds (16 / 3)) :=
  ⟨fun _ hn ↦ ⟨beanInvariant_chebyshevTForm_le_scaledBeanForm hn,
      beanInvariant_chebyshevUForm_le_scaledBeanForm hn⟩,
    tendsto_beanInvariant_psiForm_natDegree,
    tendsto_beanInvariant_piForm,
    tendsto_beanInvariant_chebyshevTForm,
    tendsto_beanInvariant_chebyshevUForm⟩

/-- Conditional consequence of **Conjecture 1.5**: assuming
`Polynomial.BeanConjecture`, for every $n \ge 3$ the maximum $M_n$ of $Q(F)$ over nondegenerate
degree-$n$ complex binary forms equals $Q(S_n) = Q(F_n^*)$, and $\lim_{n \to \infty} M_n = 2\pi$. -/
theorem beanConjecture_scaledBeanForm_sup_and_limit (h : BeanConjecture) :
    (∀ n : ℕ, 3 ≤ n →
      sSup (beanInvariant n ''
          {F : MvPolynomial (Fin 2) ℂ | F.IsHomogeneous n ∧ binaryFormClassicDiscr n F ≠ 0}) =
        beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n))) ∧
    Tendsto
      (fun n : ℕ ↦ sSup (beanInvariant n ''
        {F : MvPolynomial (Fin 2) ℂ | F.IsHomogeneous n ∧ binaryFormClassicDiscr n F ≠ 0}))
      atTop (nhds (2 * Real.pi)) := by
  refine ⟨fun n hn ↦ ?_, tendsto_sSup_beanInvariant_of_beanConjecture h⟩
  rw [sSup_beanInvariant_of_beanConjectureAt (by omega) (h n hn), beanInvariant_scaledBeanForm hn]

/-- Conditional equality characterization in **Conjecture 1.5**:
assuming `Polynomial.BeanConjecture`, for every $n \ge 3$ and every homogeneous degree-$n$
complex binary form $F$ with nonzero discriminant, $Q(F) = M_n$ if and only if $F$ is
$(\mathbb{C}^\times \times \mathrm{GL}_2(\mathbb{R}))$-equivalent to $S_n$. -/
theorem beanConjecture_eq_iff_isComplexScaleGL2REquiv_scaledBeanForm
    (h : BeanConjecture) {n : ℕ} (hn : 3 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (hD : binaryFormClassicDiscr n F ≠ 0) :
    beanInvariant n F =
        sSup (beanInvariant n ''
          {G : MvPolynomial (Fin 2) ℂ | G.IsHomogeneous n ∧ binaryFormClassicDiscr n G ≠ 0}) ↔
      IsComplexScaleGL2REquiv (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) F := by
  rw [sSup_beanInvariant_of_beanConjectureAt hn (h n hn), (h n hn F hF hD).2]
  exact ⟨fun hEF ↦ (isComplexScaleGL2REquiv_beanExtremalForm_scaledBeanForm n).symm.trans hEF,
    fun hSF ↦ (isComplexScaleGL2REquiv_beanExtremalForm_scaledBeanForm n).trans hSF⟩

/-! ### Section 3: Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- At degree $3$, $Q(T_3) = Q(U_3) = Q(S_3) = 3 B(1 / 3, 1 / 3)$. -/
theorem beanInvariant_chebyshev_three_eq_scaledBeanForm :
    beanInvariant 3 (chebyshevTForm 3) =
      beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 3)) ∧
    beanInvariant 3 (chebyshevUForm 3) =
      beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 3)) ∧
    beanInvariant 3 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 3)) =
      3 * ProbabilityTheory.beta (1 / 3) (1 / 3) :=
  ⟨beanInvariant_chebyshevTForm_three.trans beanInvariant_scaledBeanForm_three.symm,
    beanInvariant_chebyshevUForm_three.trans beanInvariant_scaledBeanForm_three.symm,
    beanInvariant_scaledBeanForm_three⟩

/-- Concrete cubic non-vacuity witness at $n = 7$ ($\varphi(7) = 6$, degree $3$):
$Q(\Psi_7) > 0$. -/
theorem beanInvariant_psiForm_seven_pos :
    0 < beanInvariant (psiPoly 7).natDegree (psiForm 7) := by
  have hdeg : (psiPoly 7).natDegree = 3 := by
    rw [natDegree_psiPoly (by decide)]; decide
  rw [hdeg, beanInvariant_def]
  have hD : (0 : ℝ) < ‖binaryFormClassicDiscr 3 (psiForm 7)‖ :=
    norm_pos_iff.mpr binaryFormClassicDiscr_psiForm_seven_ne_zero
  have hA : 0 < fundamentalRegionArea (psiForm 7) :=
    lt_trans (by positivity) fundamentalRegionArea_psiForm_seven_bounds.1
  exact mul_pos (Real.rpow_pos_of_pos hD _) hA

end Papers.arxiv_2012_13274
