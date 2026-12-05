module

/- Source paper attribution (adapted work):
   Title: Local-to-Global Contraction in Simplicial Complexes
   Authors: Heng Guo and Giorgos Mousa
   Source: https://arxiv.org/abs/2012.14317 (arXiv:2012.14317v1, 28 Dec 2020)
   Copyright © 2020 Heng Guo and Giorgos Mousa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint,
   provided as-is without warranties (see Section 5 of CC BY 4.0) and without endorsement. -/

public import Papers.arxiv_2012_14317.ContractionRecursion
public import Papers.arxiv_2012_14317.LinkDecomposition
public import Papers.arxiv_2012_14317.TricklingDownLink

/-!
# Local-to-Global Variance and Entropy Contraction in Simplicial Complexes

Formalizes the main local-to-global variance contraction theorem, spectral gap bounds,
trickling-down corollaries, local-to-global relative entropy contraction theorem, modified
log-Sobolev constant bounds, and a concrete non-vacuity witness on the triangle boundary complex
from Guo and Mousa (`arXiv:2012.14317v1`).

## Main declarations

* `l2Var_contraction_of_isLocalSpectralExpander`,
  `secondEigenvalue_downUpWalk_le_of_isLocalSpectralExpander`,
  `secondEigenvalue_upDownWalk_le_of_isLocalSpectralExpander`: Theorem 4 (`thm:main-var`),
  local-to-global variance contraction and eigenvalue bounds for `P_k^∨` and `P_{k-1}^∧`.
* `secondEigenvalue_downUpWalk_le_of_top_link_bound`,
  `secondEigenvalue_upDownWalk_le_of_top_link_bound`,
  `secondEigenvalue_downUpWalk_le_one_sub_inv_sq`: Corollary 5 (`cor:trickling-down-profile`)
  and Corollary 6 (`cor:1/k`), eigenvalue bounds from top-level link expansion via Oppenheim's
  trickling-down theorem.
* `discreteEntropy_contraction_of_local`, `modLogSobolevConst_downUpWalk_ge`,
  `modLogSobolevConst_upDownWalk_ge`: Theorem 9 (`thm:main-ent`) and Section 4 Corollary,
  local-to-global relative entropy contraction and modified log-Sobolev constant bounds for
  `P_k^∨` and `P_{k-1}^∧`.
* `completeTriangleComplex`, `completeTriangleComplex_isLocalSpectralExpander`,
  `completeTriangleComplex_isAdmissible`,
  `completeTriangleComplex_secondEigenvalue_downUpWalk_le`: non-vacuity witness on the complete
  `1`-skeleton on `3` vertices (`dim = 2`).

## Source correspondence

* `local_contraction_simplicial.tex` (Section 3 & Section 4):
  - Section 3: `l2Var_contraction_of_isLocalSpectralExpander`,
    `secondEigenvalue_downUpWalk_le_of_isLocalSpectralExpander`,
    `secondEigenvalue_upDownWalk_le_of_isLocalSpectralExpander` (`thm:main-var`),
    `secondEigenvalue_downUpWalk_le_of_top_link_bound`,
    `secondEigenvalue_upDownWalk_le_of_top_link_bound` (`cor:trickling-down-profile`),
    `secondEigenvalue_downUpWalk_le_one_sub_inv_sq` (`cor:1/k`).
  - Section 4: `discreteEntropy_contraction_of_local` (`thm:main-ent`),
    `modLogSobolevConst_downUpWalk_ge`, `modLogSobolevConst_upDownWalk_ge`.
-/

public section

open Finset Matrix ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2012_14317

namespace WeightedSimplicialComplex

section ContractionMain

variable {V : Type*} [Fintype V] [DecidableEq V] (C : WeightedSimplicialComplex V)

/-! ### 1. Local-to-global variance contraction and eigenvalue bounds (`thm:main-var`) -/

private lemma link_upOp_one_linkRestrict_add_two {m : ℕ} (hm : m + 2 ≤ C.dim)
    (S : C.Face m) (f : C.Face (m + 2) → ℝ) :
    (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).upOp 1 *ᵥ
        C.linkRestrict (by have := S.2.2; omega) S 2 f =
      C.linkRestrict (by have := S.2.2; omega) S 1 (C.levelDown (m + 2) (m + 1) f) := by
  ext e
  have h := congrFun (C.link_upOp_one_linkRestrict (k := m + 2) (by omega) hm
    ⟨S.1, S.2.1, by have := S.2.2; omega⟩ f) e
  change ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).upOp 1 *ᵥ
      C.linkRestrict (by have := S.2.2; omega) S 2 f) e =
    C.levelDown (m + 2) (m + 1) f ⟨S.1 ∪ e.1,
      ((C.link_isFace_iff S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).mp e.2.1).2,
      by have := S.2.2; have := e.2.2
         rw [Finset.card_union_of_disjoint
           ((C.link_isFace_iff S.2.1 (by omega : S.1.card < C.dim)).mp e.2.1).1.symm]
         omega⟩ at h
  simpa only [linkRestrict_apply] using h

private lemma l2Var_add_two_ge {a : ℕ → ℝ} (ha_exp : C.IsLocalSpectralExpander a)
    (ha_gt : ∀ i, i + 2 ≤ C.dim → -1 < a i) {m : ℕ} (hm : m + 2 ≤ C.dim)
    (f : C.Face (m + 2) → ℝ) :
    (2 / (1 + a m)) *
        (l2Var (C.dist (m + 1)) (C.levelDown (m + 2) (m + 1) f) -
          l2Var (C.dist m) (C.levelDown (m + 2) m f)) +
      l2Var (C.dist m) (C.levelDown (m + 2) m f) ≤
      l2Var (C.dist (m + 2)) f := by
  have h1a_nonneg : 0 ≤ 2 / (1 + a m) :=
    div_nonneg (by norm_num) (by linarith [ha_gt m hm])
  have hloc_sum :
      (2 / (1 + a m)) *
          ∑ S : C.Face m, C.dist m S *
            l2Var ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
              (C.linkRestrict (by have := S.2.2; omega) S 1
                (C.levelDown (m + 2) (m + 1) f)) ≤
        ∑ S : C.Face m, C.dist m S *
          l2Var ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2)
            (C.linkRestrict (by have := S.2.2; omega) S 2 f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    have hS : S.1.card < C.dim := by have := S.2.2; omega
    have hS2 : S.1.card + 2 ≤ C.dim := by have := S.2.2; omega
    have hlink := C.l2Var_link_upOp_le S.2.1 hS2 (ha_gt m hm) (ha_exp m hm S)
      (C.linkRestrict (by have := S.2.2; omega) S 2 f)
    rw [C.link_upOp_one_linkRestrict_add_two hm S f] at hlink
    calc (2 / (1 + a m)) *
          (C.dist m S *
            l2Var ((C.link S.2.1 hS).dist 1)
              (C.linkRestrict (by have := S.2.2; omega) S 1
                (C.levelDown (m + 2) (m + 1) f)))
        = C.dist m S *
            ((2 / (1 + a m)) *
              l2Var ((C.link S.2.1 hS).dist 1)
                (C.linkRestrict (by have := S.2.2; omega) S 1
                  (C.levelDown (m + 2) (m + 1) f))) := by
          ring
      _ ≤ C.dist m S *
            l2Var ((C.link S.2.1 hS).dist 2)
              (C.linkRestrict (by have := S.2.2; omega) S 2 f) :=
          mul_le_mul_of_nonneg_left hlink (C.dist_nonneg m S)
  have hsum1 := C.sum_dist_mul_l2Var_link_one (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ C.dim)
    (C.levelDown (m + 2) (m + 1) f)
  change (∑ S : C.Face m, C.dist m S *
      l2Var ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
        (C.linkRestrict (by have := S.2.2; omega) S 1 (C.levelDown (m + 2) (m + 1) f))) =
    (C.downUpWalk (m + 1)).dirichletEnergy (C.dist (m + 1))
      (C.levelDown (m + 2) (m + 1) f) at hsum1
  have hdir1 := C.dirichletEnergy_downUpWalk (by omega : 1 ≤ m + 1)
    (C.levelDown (m + 2) (m + 1) f)
  change (C.downUpWalk (m + 1)).dirichletEnergy (C.dist (m + 1))
      (C.levelDown (m + 2) (m + 1) f) =
    l2Var (C.dist (m + 1)) (C.levelDown (m + 2) (m + 1) f) -
      l2Var (C.dist m) (C.levelDown (m + 1) m (C.levelDown (m + 2) (m + 1) f)) at hdir1
  have hlev_step : C.levelDown (m + 1) m (C.levelDown (m + 2) (m + 1) f) =
      C.levelDown (m + 2) m f := by
    rw [C.levelDown_succ le_rfl, C.levelDown_self,
      ← C.levelDown_eq_upOp_step (by omega : m < m + 2) f]
  rw [hlev_step] at hdir1
  have hdecomp := C.l2Var_eq_sum_link_two_add_levelDown (by omega : 2 ≤ m + 2) hm f
  change l2Var (C.dist (m + 2)) f =
    (∑ S : C.Face m, C.dist m S *
      l2Var ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2)
        (C.linkRestrict (by have := S.2.2; omega) S 2 f)) +
      l2Var (C.dist m) (C.levelDown (m + 2) m f) at hdecomp
  have hsum1' :
      (∑ S : C.Face m, C.dist m S *
        l2Var ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
          (C.linkRestrict (by have := S.2.2; omega) S 1
            (C.levelDown (m + 2) (m + 1) f))) =
      l2Var (C.dist (m + 1)) (C.levelDown (m + 2) (m + 1) f) -
        l2Var (C.dist m) (C.levelDown (m + 2) m f) :=
    hsum1.trans hdir1
  rw [hsum1'] at hloc_sum
  linarith

/-- Theorem 4 (`thm:main-var`, variance contraction): for any `(a_0, …, a_{d-2})`-local-spectral
expander with `-1 < a_i ≤ 1` and `2 ≤ k ≤ d`,
`v_{k-2} Var_{π_{k-1}}(f^{(k-1)}) ≤ Var_{π_k}(f^{(k)})`. -/
theorem l2Var_contraction_of_isLocalSpectralExpander {a : ℕ → ℝ}
    (ha_exp : C.IsLocalSpectralExpander a)
    (ha_gt : ∀ i, i + 2 ≤ C.dim → -1 < a i)
    (ha_le : ∀ i, i + 2 ≤ C.dim → a i ≤ 1)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) (f : C.Face k → ℝ) :
    spectralContractionSeq a (k - 2) * l2Var (C.dist (k - 1)) (C.levelDown k (k - 1) f) ≤
      l2Var (C.dist k) f := by
  revert f
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro f
    have hstep := C.l2Var_add_two_ge ha_exp ha_gt (m := 0) hk2 f
    let _ := C.uniqueFaceZero
    have hvar0 : l2Var (C.dist 0) (C.levelDown 2 0 f) = 0 :=
      l2Var_of_subsingleton (C.isProbDist_dist 0 (by omega)) _
    rw [hvar0, sub_zero, add_zero] at hstep
    simpa only [Nat.sub_self, spectralContractionSeq_zero] using hstep
  | succ k hk ih =>
    intro f
    have hk2' : k ≤ C.dim := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hidx1 : m + 1 + 1 - 2 = (m - 1) + 1 := by omega
    have ha_idx : a (1 + (m - 1)) = a m := by congr 1; omega
    let g : C.Face (m + 1) → ℝ := C.levelDown (m + 2) (m + 1) f
    have hlev : C.levelDown (m + 1) m g = C.levelDown (m + 2) m f := by
      dsimp only [g]
      rw [C.levelDown_succ le_rfl, C.levelDown_self,
        ← C.levelDown_eq_upOp_step (by omega : m < m + 2) f]
    have hih := ih hk2' g
    change spectralContractionSeq a (m - 1) *
      l2Var (C.dist m) (C.levelDown (m + 1) m g) ≤ l2Var (C.dist (m + 1)) g at hih
    rw [hlev] at hih
    have hstep := C.l2Var_add_two_ge ha_exp ha_gt (m := m) hk2 f
    set s : ℝ := 2 / (1 + a m)
    set v : ℝ := spectralContractionSeq a (m - 1)
    set A : ℝ := l2Var (C.dist (m + 1)) g
    set B : ℝ := l2Var (C.dist m) (C.levelDown (m + 2) m f)
    have hs_ge : 1 ≤ s :=
      (one_le_div (by linarith [ha_gt m hk2])).mpr (by linarith [ha_le m hk2])
    have hv_ge : 1 ≤ v := one_le_spectralContractionSeq
      (fun i hi ↦ ha_gt i (by omega)) (fun i hi ↦ ha_le i (by omega))
    have hv_pos : 0 < v := zero_lt_one.trans_le hv_ge
    have hid : s * (A - B) + B - (s - (s - 1) / v) * A = ((s - 1) / v) * (A - v * B) := by
      field_simp [hv_pos.ne']
      ring
    have hrem_nonneg : 0 ≤ ((s - 1) / v) * (A - v * B) :=
      mul_nonneg (div_nonneg (by linarith) hv_pos.le) (by linarith)
    have hrec : spectralContractionSeq a (m + 1 + 1 - 2) = s - (s - 1) / v := by
      rw [hidx1, spectralContractionSeq_succ, add_comm (m - 1) 1, ha_idx]
    change spectralContractionSeq a (m + 1 + 1 - 2) * A ≤ l2Var (C.dist (m + 2)) f
    rw [hrec]
    linarith

/-- Theorem 4 (`thm:main-var`, down-up walk eigenvalue bound): for any
`(a_0, …, a_{d-2})`-local-spectral expander with `-1 < a_i ≤ 1` and `2 ≤ k ≤ d`,
`λ_2(P_k^∨) ≤ 1 / v_{k-2}`. -/
theorem secondEigenvalue_downUpWalk_le_of_isLocalSpectralExpander {a : ℕ → ℝ}
    (ha_exp : C.IsLocalSpectralExpander a)
    (ha_gt : ∀ i, i + 2 ≤ C.dim → -1 < a i)
    (ha_le : ∀ i, i + 2 ≤ C.dim → a i ≤ 1)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) :
    (C.downUpWalk k).secondEigenvalue ≤ 1 / spectralContractionSeq a (k - 2) := by
  set v : ℝ := spectralContractionSeq a (k - 2)
  have hv_ge : 1 ≤ v := one_le_spectralContractionSeq
    (fun i hi ↦ ha_gt i (by omega)) (fun i hi ↦ ha_le i (by omega))
  have hv_pos : 0 < v := zero_lt_one.trans_le hv_ge
  have hgap : 1 - 1 / v ≤ (C.downUpWalk k).spectralGap := by
    rcases subsingleton_or_nontrivial (C.Face k) with hsub | hnt
    · have _ := C.nonempty_face_of_le hk2
      rw [Matrix.spectralGap_of_subsingleton (C.isStochasticMatrix_downUpWalk (by omega) hk2)]
      have hdiv_nonneg : 0 ≤ 1 / v := one_div_nonneg.mpr hv_pos.le
      linarith
    · rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le
        (C.isStochasticMatrix_downUpWalk (by omega) hk2)
        (C.isReversibleMeasure_downUpWalk (by omega))
        (C.isProbDist_dist k hk2) (C.dist_pos k)]
      intro f
      have hcon := C.l2Var_contraction_of_isLocalSpectralExpander ha_exp ha_gt ha_le hk1 hk2 f
      have hdiv : l2Var (C.dist (k - 1)) (C.levelDown k (k - 1) f) ≤
          (1 / v) * l2Var (C.dist k) f := by
        rw [one_div_mul_eq_div, le_div_iff₀ hv_pos, mul_comm]
        exact hcon
      rw [C.dirichletEnergy_downUpWalk (by omega : 1 ≤ k) f]
      linarith
  rw [Matrix.spectralGap_def] at hgap
  linarith

/-- Theorem 4 (`thm:main-var`, up-down walk eigenvalue bound): for any
`(a_0, …, a_{d-2})`-local-spectral expander with `-1 < a_i ≤ 1` and `2 ≤ k ≤ d`,
`λ_2(P_{k-1}^∧) ≤ 1 / v_{k-2}`. -/
theorem secondEigenvalue_upDownWalk_le_of_isLocalSpectralExpander {a : ℕ → ℝ}
    (ha_exp : C.IsLocalSpectralExpander a)
    (ha_gt : ∀ i, i + 2 ≤ C.dim → -1 < a i)
    (ha_le : ∀ i, i + 2 ≤ C.dim → a i ≤ 1)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) :
    (C.upDownWalk (k - 1)).secondEigenvalue ≤ 1 / spectralContractionSeq a (k - 2) := by
  rw [← C.secondEigenvalue_downUpWalk_eq_upDownWalk (by omega : 1 ≤ k)]
  exact C.secondEigenvalue_downUpWalk_le_of_isLocalSpectralExpander ha_exp ha_gt ha_le hk1 hk2

/-! ### 2. Trickling-down profile corollaries (`cor:trickling-down-profile`, `cor:1/k`) -/

private lemma tricklingDownProfile_lt_one {γ : ℝ} {d r : ℕ}
    (hγ_le : γ ≤ 1 / ((d - 1 : ℕ) : ℝ)) (hr : r + 1 < d - 1) :
    tricklingDownProfile γ d (d - 2 - r) < 1 := by
  have hd_sub : d - 2 - (d - 2 - r) = r := by omega
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_mul : ((d - 1 : ℕ) : ℝ) * γ ≤ 1 := by
    have := (le_div_iff₀ hd1_pos).mp hγ_le
    linarith
  have hdenom : 0 < 1 - (r : ℝ) * γ := by
    rcases le_or_gt 0 γ with hγ0 | hγ0
    · have hr_lt : (r : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith
    · have : (r : ℝ) * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hγ0.le
      linarith
  rw [tricklingDownProfile_def, hd_sub, div_lt_one hdenom]
  rcases le_or_gt 0 γ with hγ0 | hγ0
  · rcases lt_or_eq_of_le hγ0 with hγ_pos | rfl
    · have hr1_lt : ((r + 1 : ℕ) : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hr
      have hstrict : ((r + 1 : ℕ) : ℝ) * γ < ((d - 1 : ℕ) : ℝ) * γ :=
        mul_lt_mul_of_pos_right hr1_lt hγ_pos
      push_cast at hstrict
      linarith
    · norm_num
  · have : (r : ℝ) * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hγ0.le
    linarith

private lemma isLocalSpectralExpander_tricklingDownProfile (hdim : 2 ≤ C.dim)
    {γ : ℝ} (hγ_le : γ ≤ 1 / ((C.dim - 1 : ℕ) : ℝ))
    (hconn : ∀ (m : ℕ) (hm : m + 2 < C.dim) (S : C.Face m),
      (C.link S.2.1 (by omega)).localWalk.secondEigenvalue < 1)
    (htop : ∀ T : C.Face (C.dim - 2),
      (C.link T.2.1 (by omega)).localWalk.secondEigenvalue ≤ γ) :
    C.IsLocalSpectralExpander (tricklingDownProfile γ C.dim) := by
  have hind : ∀ (r m : ℕ) (hm : m + r = C.dim - 2) (S : C.Face m),
      (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).localWalk.secondEigenvalue ≤
        tricklingDownProfile γ C.dim m := by
    intro r
    induction r with
    | zero =>
      intro m hm S
      have hm_eq : m = C.dim - 2 := by omega
      have hd_sub : C.dim - 2 - m = 0 := by omega
      rw [tricklingDownProfile_def, hd_sub]
      simp only [Nat.cast_zero, zero_mul, sub_zero, div_one]
      let T : C.Face (C.dim - 2) := ⟨S.1, S.2.1, by have := S.2.2; omega⟩
      exact htop T
    | succ r ih =>
      intro m hm S
      have hm_lt : m + 2 < C.dim := by omega
      have hm1_eq : m + 1 = C.dim - 2 - r := by omega
      have hT : ∀ T : C.Face (m + 1),
          (C.link T.2.1 (by have := T.2.2; omega : T.1.card < C.dim)).localWalk.secondEigenvalue ≤
            tricklingDownProfile γ C.dim (m + 1) :=
        fun T ↦ ih (m + 1) (by omega) T
      have hγ'_lt : tricklingDownProfile γ C.dim (m + 1) < 1 := by
        rw [hm1_eq]
        exact tricklingDownProfile_lt_one hγ_le (by omega)
      have htd := C.tricklingDown_localWalk (k := m + 1) (by omega) (by omega) hγ'_lt hT
        (hconn m hm_lt S)
      have hS_eq :
          (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).localWalk.secondEigenvalue ≤
            tricklingDownProfile γ C.dim (m + 1) /
              (1 - tricklingDownProfile γ C.dim (m + 1)) := by
        simpa only [Nat.add_sub_cancel] using htd
      have hd_sub1 : C.dim - 2 - (m + 1) = r := by omega
      have hd_sub0 : C.dim - 2 - m = r + 1 := by omega
      have hd1_pos : (0 : ℝ) < ((C.dim - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hγ_mul : ((C.dim - 1 : ℕ) : ℝ) * γ ≤ 1 := by
        have := (le_div_iff₀ hd1_pos).mp hγ_le
        linarith
      have hD0_pos : 0 < 1 - (r : ℝ) * γ := by
        rcases le_or_gt 0 γ with hγ0 | hγ0
        · have : (r : ℝ) < ((C.dim - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
          nlinarith
        · have : (r : ℝ) * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hγ0.le
          linarith
      have hD1_pos : 0 < 1 - ((r + 1 : ℕ) : ℝ) * γ := by
        rcases le_or_gt 0 γ with hγ0 | hγ0
        · have : ((r + 1 : ℕ) : ℝ) < ((C.dim - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
          nlinarith
        · have : ((r + 1 : ℕ) : ℝ) * γ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (r + 1)) hγ0.le
          linarith
      have hD0_ne' : 1 - γ * (r : ℝ) ≠ 0 := by linarith
      have hD1_ne : 1 - ((r + 1 : ℕ) : ℝ) * γ ≠ 0 := hD1_pos.ne'
      have hD1_ne' : 1 - γ * ((r : ℝ) + 1) ≠ 0 := by
        push_cast at hD1_ne
        rwa [mul_comm] at hD1_ne
      have hden_eq : 1 - tricklingDownProfile γ C.dim (m + 1) =
          (1 - γ * ((r : ℝ) + 1)) / (1 - γ * (r : ℝ)) := by
        rw [tricklingDownProfile_def, hd_sub1]
        field_simp [hD0_ne']
        ring
      have hratio_eq :
          tricklingDownProfile γ C.dim (m + 1) /
              (1 - tricklingDownProfile γ C.dim (m + 1)) =
            tricklingDownProfile γ C.dim m := by
        rw [hden_eq, tricklingDownProfile_def, tricklingDownProfile_def, hd_sub1, hd_sub0]
        push_cast
        field_simp [hD0_ne', hD1_ne']
      rwa [hratio_eq] at hS_eq
  intro m hm S
  exact hind (C.dim - 2 - m) m (by omega) S

/-- Corollary 5 (`cor:trickling-down-profile`, down-up walk): if `λ_2(G_T) ≤ γ ≤ 1 / (d - 1)` for
all top links `T ∈ C(d - 2)` and lower links are connected (`λ_2(G_S) < 1`), then for all
`2 ≤ k ≤ d`, `λ_2(P_k^∨) ≤ 1 - (1 / k) ((1 - (d - 1) γ) / (1 - (d - k) γ))`. -/
theorem secondEigenvalue_downUpWalk_le_of_top_link_bound (hdim : 2 ≤ C.dim)
    {γ : ℝ} (hγ_gt : -1 < γ) (hγ_le : γ ≤ 1 / ((C.dim - 1 : ℕ) : ℝ))
    (hconn : ∀ (m : ℕ) (hm : m + 2 < C.dim) (S : C.Face m),
      (C.link S.2.1 (by omega)).localWalk.secondEigenvalue < 1)
    (htop : ∀ T : C.Face (C.dim - 2),
      (C.link T.2.1 (by omega)).localWalk.secondEigenvalue ≤ γ)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) :
    (C.downUpWalk k).secondEigenvalue ≤
      1 - (1 / (k : ℝ)) * ((1 - ((C.dim - 1 : ℕ) : ℝ) * γ) / (1 - ((C.dim - k : ℕ) : ℝ) * γ)) := by
  have ha_exp := C.isLocalSpectralExpander_tricklingDownProfile hdim hγ_le hconn htop
  have ha_gt : ∀ i, i + 2 ≤ C.dim → -1 < tricklingDownProfile γ C.dim i :=
    fun i hi ↦ (tricklingDownProfile_bounds hdim hγ_gt hγ_le hi).1
  have ha_le : ∀ i, i + 2 ≤ C.dim → tricklingDownProfile γ C.dim i ≤ 1 :=
    fun i hi ↦ (tricklingDownProfile_bounds hdim hγ_gt hγ_le hi).2
  have h1 := C.secondEigenvalue_downUpWalk_le_of_isLocalSpectralExpander ha_exp ha_gt ha_le hk1 hk2
  have h2 := inv_spectralContractionSeq_tricklingDown_le hdim hγ_gt hγ_le ha_gt
    (fun _ _ ↦ le_rfl) hk1 hk2
  exact h1.trans h2

/-- Corollary 5 (`cor:trickling-down-profile`, up-down walk): if `λ_2(G_T) ≤ γ ≤ 1 / (d - 1)` for
all top links `T ∈ C(d - 2)` and lower links are connected (`λ_2(G_S) < 1`), then for all
`2 ≤ k ≤ d`, `λ_2(P_{k-1}^∧) ≤ 1 - (1 / k) ((1 - (d - 1) γ) / (1 - (d - k) γ))`. -/
theorem secondEigenvalue_upDownWalk_le_of_top_link_bound (hdim : 2 ≤ C.dim)
    {γ : ℝ} (hγ_gt : -1 < γ) (hγ_le : γ ≤ 1 / ((C.dim - 1 : ℕ) : ℝ))
    (hconn : ∀ (m : ℕ) (hm : m + 2 < C.dim) (S : C.Face m),
      (C.link S.2.1 (by omega)).localWalk.secondEigenvalue < 1)
    (htop : ∀ T : C.Face (C.dim - 2),
      (C.link T.2.1 (by omega)).localWalk.secondEigenvalue ≤ γ)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) :
    (C.upDownWalk (k - 1)).secondEigenvalue ≤
      1 - (1 / (k : ℝ)) * ((1 - ((C.dim - 1 : ℕ) : ℝ) * γ) / (1 - ((C.dim - k : ℕ) : ℝ) * γ)) := by
  rw [← C.secondEigenvalue_downUpWalk_eq_upDownWalk (by omega : 1 ≤ k)]
  exact C.secondEigenvalue_downUpWalk_le_of_top_link_bound hdim hγ_gt hγ_le hconn htop hk1 hk2

/-- Corollary 6 (`cor:1/k`): if `λ_2(G_T) ≤ 1 / d` for all `T ∈ C(d - 2)` and lower links are
connected (`λ_2(G_S) < 1`), then for all `2 ≤ k ≤ d`, `λ_2(P_k^∨) ≤ 1 - 1 / k^2`. -/
theorem secondEigenvalue_downUpWalk_le_one_sub_inv_sq (hdim : 2 ≤ C.dim)
    (hconn : ∀ (m : ℕ) (hm : m + 2 < C.dim) (S : C.Face m),
      (C.link S.2.1 (by omega)).localWalk.secondEigenvalue < 1)
    (htop : ∀ T : C.Face (C.dim - 2),
      (C.link T.2.1 (by omega)).localWalk.secondEigenvalue ≤ 1 / (C.dim : ℝ))
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) :
    (C.downUpWalk k).secondEigenvalue ≤ 1 - 1 / ((k : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < (C.dim : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((C.dim - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_le : ((C.dim - 1 : ℕ) : ℝ) ≤ (C.dim : ℝ) := Nat.cast_le.mpr (by omega)
  have hγ_gt : -1 < 1 / (C.dim : ℝ) := by
    have : 0 < 1 / (C.dim : ℝ) := one_div_pos.mpr hd_pos
    linarith
  have hγ_le : 1 / (C.dim : ℝ) ≤ 1 / ((C.dim - 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hd1_pos hd1_le
  have hbound := C.secondEigenvalue_downUpWalk_le_of_top_link_bound
    hdim hγ_gt hγ_le hconn htop hk1 hk2
  have hd_ne : (C.dim : ℝ) ≠ 0 := hd_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < k)).ne'
  have hd1_cast : ((C.dim - 1 : ℕ) : ℝ) = (C.dim : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ C.dim), Nat.cast_one]
  have hdk_cast : ((C.dim - k : ℕ) : ℝ) = (C.dim : ℝ) - (k : ℝ) :=
    Nat.cast_sub hk2
  have heq :
      1 - (1 / (k : ℝ)) *
          ((1 - ((C.dim - 1 : ℕ) : ℝ) * (1 / (C.dim : ℝ))) /
            (1 - ((C.dim - k : ℕ) : ℝ) * (1 / (C.dim : ℝ)))) =
        1 - 1 / ((k : ℝ) ^ 2) := by
    rw [hd1_cast, hdk_cast]
    field_simp [hd_ne, hk_ne]
    ring
  rwa [heq] at hbound

/-! ### 3. Local-to-global entropy contraction and modified log-Sobolev bounds (`thm:main-ent`) -/

private lemma levelDown_nonneg :
    ∀ {k i : ℕ} {f : C.Face k → ℝ}, (∀ I, 0 ≤ f I) → ∀ S : C.Face i, 0 ≤ C.levelDown k i f S
  | 0, 0, _, hf, S => hf S
  | 0, _ + 1, _, _, _ => le_rfl
  | k + 1, i, f, hf, S => by
    rw [levelDown]
    split_ifs with h1 h2
    · exact levelDown_nonneg
        (fun U ↦ Finset.sum_nonneg fun I _ ↦ mul_nonneg (C.upOp_nonneg k U I) (hf I)) S
    · exact hf _
    · exact le_rfl

private lemma discreteEntropy_add_two_ge {s : ℕ → ℝ}
    (hs : ∀ i, i + 2 ≤ C.dim → 1 ≤ s i)
    (hloc : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) (S : C.Face (k - 2))
      (g : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2 → ℝ),
      (∀ T, 0 ≤ g T) →
      s (k - 2) *
          discreteEntropy
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).upOp 1 *ᵥ g) ≤
        discreteEntropy
          ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2) g)
    {m : ℕ} (hm : m + 2 ≤ C.dim) {f : C.Face (m + 2) → ℝ} (hf : ∀ I, 0 ≤ f I) :
    s m * (discreteEntropy (C.dist (m + 1)) (C.levelDown (m + 2) (m + 1) f) -
        discreteEntropy (C.dist m) (C.levelDown (m + 2) m f)) +
      discreteEntropy (C.dist m) (C.levelDown (m + 2) m f) ≤
      discreteEntropy (C.dist (m + 2)) f := by
  have hs_nonneg : 0 ≤ s m := zero_le_one.trans (hs m hm)
  have hloc_sum :
      s m *
          ∑ S : C.Face m, C.dist m S *
            discreteEntropy ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
              (C.linkRestrict (by have := S.2.2; omega) S 1 (C.levelDown (m + 2) (m + 1) f)) ≤
        ∑ S : C.Face m, C.dist m S *
          discreteEntropy ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2)
            (C.linkRestrict (by have := S.2.2; omega) S 2 f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    have hS : S.1.card < C.dim := by have := S.2.2; omega
    have hlink := hloc (m + 2) (by omega) hm ⟨S.1, S.2.1, by have := S.2.2; omega⟩
      (C.linkRestrict (by have := S.2.2; omega) S 2 f)
      (fun T ↦ hf _)
    rw [C.link_upOp_one_linkRestrict_add_two hm S f] at hlink
    calc s m *
          (C.dist m S *
            discreteEntropy ((C.link S.2.1 hS).dist 1)
              (C.linkRestrict (by have := S.2.2; omega) S 1 (C.levelDown (m + 2) (m + 1) f)))
        = C.dist m S *
            (s m *
              discreteEntropy ((C.link S.2.1 hS).dist 1)
                (C.linkRestrict (by have := S.2.2; omega) S 1
                  (C.levelDown (m + 2) (m + 1) f))) := by
          ring
      _ ≤ C.dist m S *
            discreteEntropy ((C.link S.2.1 hS).dist 2)
              (C.linkRestrict (by have := S.2.2; omega) S 2 f) :=
          mul_le_mul_of_nonneg_left hlink (C.dist_nonneg m S)
  have hsucc := C.discreteEntropy_succ_eq_sum_link_one_add_upOp (by omega : m < C.dim)
    (C.levelDown_nonneg hf)
  rw [← C.levelDown_eq_upOp_step (by omega : m < m + 2) f] at hsucc
  have hdecomp := C.discreteEntropy_eq_sum_link_two_add_levelDown (by omega : 2 ≤ m + 2) hm hf
  change discreteEntropy (C.dist (m + 2)) f =
    (∑ S : C.Face m, C.dist m S *
      discreteEntropy ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2)
        (C.linkRestrict (by have := S.2.2; omega) S 2 f)) +
      discreteEntropy (C.dist m) (C.levelDown (m + 2) m f) at hdecomp
  have hsum_eq :
      (∑ S : C.Face m, C.dist m S *
        discreteEntropy ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
          (C.linkRestrict (by have := S.2.2; omega) S 1 (C.levelDown (m + 2) (m + 1) f))) =
      discreteEntropy (C.dist (m + 1)) (C.levelDown (m + 2) (m + 1) f) -
        discreteEntropy (C.dist m) (C.levelDown (m + 2) m f) := by
    linarith
  rw [hsum_eq] at hloc_sum
  linarith

/-- Theorem 9 (`thm:main-ent`): if every two-step link satisfies local entropy contraction with
factor `s_{k-2} ≥ 1`, then `v_{k-2} Ent_{π_{k-1}}(f^{(k-1)}) ≤ Ent_{π_k}(f^{(k)})`. -/
theorem discreteEntropy_contraction_of_local {s : ℕ → ℝ}
    (hs : ∀ i, i + 2 ≤ C.dim → 1 ≤ s i)
    (hloc : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) (S : C.Face (k - 2))
      (g : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2 → ℝ),
      (∀ T, 0 ≤ g T) →
      s (k - 2) *
          discreteEntropy
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).upOp 1 *ᵥ g) ≤
        discreteEntropy
          ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2) g)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) {f : C.Face k → ℝ} (hf : ∀ I, 0 ≤ f I) :
    contractionRecurrence s (k - 2) * discreteEntropy (C.dist (k - 1)) (C.levelDown k (k - 1) f) ≤
      discreteEntropy (C.dist k) f := by
  revert f
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro f hf
    have hstep := C.discreteEntropy_add_two_ge hs hloc (m := 0) hk2 hf
    let _ := C.uniqueFaceZero
    have hconst : C.levelDown 2 0 f = fun _ ↦ C.levelDown 2 0 f default :=
      funext fun S ↦ congrArg (C.levelDown 2 0 f) (Subsingleton.elim S default)
    have hent0 : discreteEntropy (C.dist 0) (C.levelDown 2 0 f) = 0 := by
      rw [hconst]
      exact discreteEntropy_const (C.isProbDist_dist 0 (by omega)) _
    rw [hent0, sub_zero, add_zero] at hstep
    simpa only [Nat.sub_self, contractionRecurrence_zero] using hstep
  | succ k hk ih =>
    intro f hf
    have hk2' : k ≤ C.dim := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hidx1 : m + 1 + 1 - 2 = (m - 1) + 1 := by omega
    have hs_idx : s (1 + (m - 1)) = s m := by congr 1; omega
    let g : C.Face (m + 1) → ℝ := C.levelDown (m + 2) (m + 1) f
    have hlev : C.levelDown (m + 1) m g = C.levelDown (m + 2) m f := by
      dsimp only [g]
      rw [C.levelDown_succ le_rfl, C.levelDown_self,
        ← C.levelDown_eq_upOp_step (by omega : m < m + 2) f]
    have hih := ih hk2' (C.levelDown_nonneg hf)
    change contractionRecurrence s (m - 1) *
      discreteEntropy (C.dist m) (C.levelDown (m + 1) m g) ≤
        discreteEntropy (C.dist (m + 1)) g at hih
    rw [hlev] at hih
    have hstep := C.discreteEntropy_add_two_ge hs hloc (m := m) hk2 hf
    set v : ℝ := contractionRecurrence s (m - 1)
    set A : ℝ := discreteEntropy (C.dist (m + 1)) g
    set B : ℝ := discreteEntropy (C.dist m) (C.levelDown (m + 2) m f)
    have hs_ge : 1 ≤ s m := hs m hk2
    have hv_ge : 1 ≤ v := one_le_contractionRecurrence (fun i hi ↦ hs i (by omega))
    have hv_pos : 0 < v := zero_lt_one.trans_le hv_ge
    have hid :
        s m * (A - B) + B - (s m - (s m - 1) / v) * A = ((s m - 1) / v) * (A - v * B) := by
      field_simp [hv_pos.ne']
      ring
    have hrem_nonneg : 0 ≤ ((s m - 1) / v) * (A - v * B) :=
      mul_nonneg (div_nonneg (by linarith) hv_pos.le) (by linarith)
    have hrec : contractionRecurrence s (m + 1 + 1 - 2) = s m - (s m - 1) / v := by
      rw [hidx1, contractionRecurrence_succ, add_comm (m - 1) 1, hs_idx]
    change contractionRecurrence s (m + 1 + 1 - 2) * A ≤ discreteEntropy (C.dist (m + 2)) f
    rw [hrec]
    linarith

/-- Section 4 Corollary (down-up walk mLSI bound): under the local entropy contraction hypotheses
of Theorem 9, `1 - 1 / v_{k-2} ≤ ρ(P_k^∨)` for all `2 ≤ k ≤ d` whenever `C(k)` is nontrivial. -/
theorem modLogSobolevConst_downUpWalk_ge {s : ℕ → ℝ}
    (hs : ∀ i, i + 2 ≤ C.dim → 1 ≤ s i)
    (hloc : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) (S : C.Face (k - 2))
      (g : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2 → ℝ),
      (∀ T, 0 ≤ g T) →
      s (k - 2) *
          discreteEntropy
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).upOp 1 *ᵥ g) ≤
        discreteEntropy
          ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2) g)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) [Nontrivial (C.Face k)] :
    1 - 1 / contractionRecurrence s (k - 2) ≤ modLogSobolevConst (C.downUpWalk k) (C.dist k) := by
  set v : ℝ := contractionRecurrence s (k - 2)
  have hv_ge : 1 ≤ v := one_le_contractionRecurrence (fun i hi ↦ hs i (by omega))
  have hv_pos : 0 < v := zero_lt_one.trans_le hv_ge
  rw [le_modLogSobolevConst_iff (C.isStochasticMatrix_downUpWalk (by omega) hk2)
    (C.isReversibleMeasure_downUpWalk (by omega))
    (C.isProbDist_dist k hk2) (C.dist_pos k)]
  intro f hf
  have hcon := C.discreteEntropy_contraction_of_local hs hloc hk1 hk2 (fun U ↦ (hf U).le)
  have hdiv : discreteEntropy (C.dist (k - 1)) (C.levelDown k (k - 1) f) ≤
      (1 / v) * discreteEntropy (C.dist k) f := by
    rw [one_div_mul_eq_div, le_div_iff₀ hv_pos, mul_comm]
    exact hcon
  have hform := C.dirichletForm_downUpWalk_log_ge (by omega : 1 ≤ k) hk2 hf
  linarith

/-- Section 4 Corollary (up-down walk mLSI bound): under the local entropy contraction hypotheses
of Theorem 9, `1 - 1 / v_{k-1} ≤ ρ(P_k^∧)` for all `1 ≤ k ≤ d - 1`. -/
theorem modLogSobolevConst_upDownWalk_ge {s : ℕ → ℝ}
    (hs : ∀ i, i + 2 ≤ C.dim → 1 ≤ s i)
    (hloc : ∀ (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ C.dim) (S : C.Face (k - 2))
      (g : (C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).Face 2 → ℝ),
      (∀ T, 0 ≤ g T) →
      s (k - 2) *
          discreteEntropy
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 1)
            ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).upOp 1 *ᵥ g) ≤
        discreteEntropy
          ((C.link S.2.1 (by have := S.2.2; omega : S.1.card < C.dim)).dist 2) g)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ C.dim) :
    1 - 1 / contractionRecurrence s (k - 1) ≤ modLogSobolevConst (C.upDownWalk k) (C.dist k) := by
  have _ : Nontrivial (C.Face k) := C.nontrivial_face_of_pos_of_lt hk1 (by omega : k < C.dim)
  rw [le_modLogSobolevConst_iff (C.isStochasticMatrix_upDownWalk (by omega : k < C.dim))
    (C.isReversibleMeasure_upDownWalk k)
    (C.isProbDist_dist k (by omega)) (C.dist_pos k)]
  intro g hg
  set v : ℝ := contractionRecurrence s (k - 1)
  have hv_ge : 1 ≤ v := one_le_contractionRecurrence (fun i hi ↦ hs i (by omega))
  have hv_pos : 0 < v := zero_lt_one.trans_le hv_ge
  let f : C.Face (k + 1) → ℝ := C.downOp (k + 1) *ᵥ g
  have hf_nn : ∀ I, 0 ≤ f I := fun I ↦
    Finset.sum_nonneg fun S _ ↦ mul_nonneg (C.downOp_nonneg (k + 1) I S) (hg S).le
  have hlev_eq : C.levelDown (k + 1) k f = C.upDownWalk k *ᵥ g := by
    rw [C.levelDown_succ le_rfl, C.levelDown_self]
    dsimp only [f]
    rw [C.downOp_succ_mulVec k g, C.upDownWalk_def k, Matrix.mulVec_mulVec]
    rfl
  have hcon := C.discreteEntropy_contraction_of_local hs hloc (by omega : 2 ≤ k + 1) hk2 hf_nn
  change contractionRecurrence s (k - 1) *
    discreteEntropy (C.dist k) (C.levelDown (k + 1) k f) ≤
      discreteEntropy (C.dist (k + 1)) f at hcon
  rw [hlev_eq] at hcon
  have hdown := C.discreteEntropy_downOp_le (by omega : 1 ≤ k + 1) hk2 (fun S ↦ (hg S).le)
  have hdiv : discreteEntropy (C.dist k) (C.upDownWalk k *ᵥ g) ≤
      (1 / v) * discreteEntropy (C.dist k) g := by
    rw [one_div_mul_eq_div, le_div_iff₀ hv_pos, mul_comm]
    exact hcon.trans hdown
  have hform := discreteEntropy_sub_mulVec_le_dirichletForm
    (C.isStochasticMatrix_upDownWalk (by omega : k < C.dim))
    (C.isReversibleMeasure_upDownWalk k) (C.dist_nonneg k) hg
  linarith

/-! ### 4. Non-vacuity sanity witness (`completeTriangleComplex`) -/

private lemma mem_triangleComplex_two_iff (T : Finset (Fin 3)) :
    (T ∈ PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3)) ∧
        T.card = 2) ↔
      T.card = 2 := by
  refine ⟨fun h ↦ h.2, fun hc ↦ ⟨?_, hc⟩⟩
  refine PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
    ⟨Finset.card_pos.mp (by omega), Finset.ssubset_univ_iff.mpr fun h ↦ ?_⟩
  subst h
  simp at hc

/-- The complete `1`-skeleton on `3` vertices (`dim = 2`) with uniform top weights `1 / 3` on the
three edges. -/
noncomputable def completeTriangleComplex : WeightedSimplicialComplex (Fin 3) where
  complex := PreAbstractSimplicialComplex.simplexBoundary Finset.univ
  dim := 2
  dim_pos := by omega
  nonvoid := by
    intro hbot
    have hmem : ({0} : Finset (Fin 3)) ∈
        PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3)) :=
      PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
        ⟨Finset.singleton_nonempty 0, Finset.ssubset_univ_iff.mpr (by decide)⟩
    rw [hbot] at hmem
    exact hmem.elim
  pure := PreAbstractSimplicialComplex.isPure_simplexBoundary (by decide)
  topWeight _ := 1 / 3
  topWeight_pos _ _ _ := by norm_num
  topWeight_sum := by
    have hfilt : (Finset.univ.filter fun T : Finset (Fin 3) ↦
        T ∈ PreAbstractSimplicialComplex.simplexBoundary Finset.univ ∧ T.card = 2) =
        Finset.univ.filter fun T : Finset (Fin 3) ↦ T.card = 2 := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triangleComplex_two_iff]
    have hcard : (Finset.univ.filter fun T : Finset (Fin 3) ↦ T.card = 2).card = 3 := by
      decide
    rw [hfilt, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num

private def triangleVertexFace (i : Fin 3) : completeTriangleComplex.Face 1 :=
  ⟨{i}, Or.inr (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
    ⟨Finset.singleton_nonempty i,
      Finset.ssubset_univ_iff.mpr (by fin_cases i <;> decide)⟩), Finset.card_singleton i⟩

private lemma triangleVertexFace_bijective : Function.Bijective triangleVertexFace := by
  refine ⟨fun i j h ↦ ?_, fun u ↦ ?_⟩
  · exact Finset.singleton_injective (Subtype.mk.inj h)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp u.2.2
    exact ⟨i, Subtype.ext hi.symm⟩

private lemma completeTriangleComplex_weight_singleton (i : Fin 3) :
    completeTriangleComplex.weight (triangleVertexFace i).1 = 2 / 3 := by
  rw [completeTriangleComplex.weight_eq_factorial_mul_sum (triangleVertexFace i).2.1]
  have hfilt : (Finset.univ.filter fun U : Finset (Fin 3) ↦
      U ∈ completeTriangleComplex.complex ∧ (triangleVertexFace i).1 ⊆ U ∧
        U.card = completeTriangleComplex.dim) =
      Finset.univ.filter fun U : Finset (Fin 3) ↦ {i} ⊆ U ∧ U.card = 2 := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨?_, h2, h3⟩⟩
    change U ∈ PreAbstractSimplicialComplex.simplexBoundary Finset.univ
    exact ((mem_triangleComplex_two_iff U).mpr h3).1
  have hcard : (Finset.univ.filter fun U : Finset (Fin 3) ↦ {i} ⊆ U ∧ U.card = 2).card = 2 := by
    fin_cases i <;> decide
  have hfac :
      ((completeTriangleComplex.dim - (triangleVertexFace i).1.card).factorial : ℝ) = 1 := by
    change ((2 - ({i} : Finset (Fin 3)).card).factorial : ℝ) = 1
    simp
  rw [hfilt, hfac, one_mul]
  simp only [completeTriangleComplex, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

private lemma completeTriangleComplex_dist_one (u : completeTriangleComplex.Face 1) :
    completeTriangleComplex.dist 1 u = 1 / 3 := by
  obtain ⟨i, rfl⟩ := triangleVertexFace_bijective.2 u
  rw [dist_apply, completeTriangleComplex_weight_singleton]
  change ((1 : ℕ).factorial : ℝ) / ((2 : ℕ).factorial : ℝ) * (2 / 3 : ℝ) = 1 / 3
  norm_num

private lemma completeTriangleComplex_localWalk_apply (u v : completeTriangleComplex.Face 1) :
    completeTriangleComplex.localWalk u v = if u = v then 0 else 1 / 2 := by
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl,
      completeTriangleComplex.localWalk_apply_self (by decide : 2 ≤ completeTriangleComplex.dim)]
  · rw [ite_eq_right huv, completeTriangleComplex.localWalk_apply_of_ne u v huv]
    obtain ⟨i, rfl⟩ := triangleVertexFace_bijective.2 u
    obtain ⟨j, rfl⟩ := triangleVertexFace_bijective.2 v
    have hij : i ≠ j := fun h ↦ huv (congrArg triangleVertexFace h)
    have hcard2 : ((triangleVertexFace i).1 ∪ (triangleVertexFace j).1).card = 2 := by
      change ({i} ∪ {j} : Finset (Fin 3)).card = 2
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hij),
        Finset.card_singleton, Finset.card_singleton]
    have hface : completeTriangleComplex.IsFace
        ((triangleVertexFace i).1 ∪ (triangleVertexFace j).1) := by
      refine Or.inr ?_
      change _ ∈ PreAbstractSimplicialComplex.simplexBoundary Finset.univ
      exact ((mem_triangleComplex_two_iff _).mpr hcard2).1
    rw [ite_eq_left hface, completeTriangleComplex.weight_of_card_eq hcard2,
      completeTriangleComplex_weight_singleton]
    change (1 / 3 : ℝ) / (2 / 3 : ℝ) = 1 / 2
    norm_num

/-- Non-vacuity witness: the complete triangle complex on `3` vertices is a
`(-1/2)`-local-spectral expander (`λ_2(G_∅) = -1/2`). -/
theorem completeTriangleComplex_isLocalSpectralExpander :
    completeTriangleComplex.IsLocalSpectralExpander (fun _ ↦ -(1 / 2 : ℝ)) := by
  have hdim : 2 ≤ completeTriangleComplex.dim := by decide
  have hloc_le : completeTriangleComplex.localWalk.secondEigenvalue ≤ -(1 / 2 : ℝ) := by
    have : Nontrivial (completeTriangleComplex.Face 1) :=
      completeTriangleComplex.nontrivial_face_of_pos_of_lt le_rfl (by decide)
    have hgap : 1 - -(1 / 2 : ℝ) ≤ completeTriangleComplex.localWalk.spectralGap := by
      rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le
        (completeTriangleComplex.isStochasticMatrix_localWalk hdim)
        completeTriangleComplex.isReversibleMeasure_localWalk
        (completeTriangleComplex.isProbDist_dist 1 (by decide))
        (completeTriangleComplex.dist_pos 1)]
      intro f
      let e : Fin 3 ≃ completeTriangleComplex.Face 1 :=
        Equiv.ofBijective triangleVertexFace triangleVertexFace_bijective
      have hsum3 : ∀ φ : completeTriangleComplex.Face 1 → ℝ,
          (∑ u : completeTriangleComplex.Face 1, φ u) =
            φ (triangleVertexFace 0) + φ (triangleVertexFace 1) + φ (triangleVertexFace 2) :=
        fun φ ↦ by
          rw [← e.sum_comp φ, Fin.sum_univ_three]
          rfl
      have hvar : l2Var (completeTriangleComplex.dist 1) f =
          (1 / 3 : ℝ) * (f (triangleVertexFace 0) ^ 2 + f (triangleVertexFace 1) ^ 2 +
              f (triangleVertexFace 2) ^ 2) -
            ((1 / 3 : ℝ) * (f (triangleVertexFace 0) + f (triangleVertexFace 1) +
              f (triangleVertexFace 2))) ^ 2 := by
        rw [l2Var_def, l2Inner_def, l2Inner_def, hsum3, hsum3]
        simp only [completeTriangleComplex_dist_one, mul_one, sq]
        ring
      have hdir : completeTriangleComplex.localWalk.dirichletEnergy
          (completeTriangleComplex.dist 1) f =
          (1 / 2 : ℝ) *
            ((1 / 3 : ℝ) * (1 / 2 : ℝ) *
                (f (triangleVertexFace 0) - f (triangleVertexFace 1)) ^ 2 +
              (1 / 3 : ℝ) * (1 / 2 : ℝ) *
                (f (triangleVertexFace 0) - f (triangleVertexFace 2)) ^ 2 +
              (1 / 3 : ℝ) * (1 / 2 : ℝ) *
                (f (triangleVertexFace 1) - f (triangleVertexFace 2)) ^ 2 +
              (1 / 3 : ℝ) * (1 / 2 : ℝ) *
                (f (triangleVertexFace 1) - f (triangleVertexFace 0)) ^ 2 +
              (1 / 3 : ℝ) * (1 / 2 : ℝ) *
                (f (triangleVertexFace 2) - f (triangleVertexFace 0)) ^ 2 +
              (1 / 3 : ℝ) * (1 / 2 : ℝ) *
                (f (triangleVertexFace 2) - f (triangleVertexFace 1)) ^ 2) := by
        rw [completeTriangleComplex.localWalk.dirichletEnergy_eq_half_sum_sq_sub
          (completeTriangleComplex.isStochasticMatrix_localWalk hdim)
          (completeTriangleComplex.isReversibleMeasure_localWalk.isStationaryMeasure
            (completeTriangleComplex.isStochasticMatrix_localWalk hdim))]
        congr 1
        rw [hsum3]
        simp only [hsum3, completeTriangleComplex_dist_one, completeTriangleComplex_localWalk_apply]
        have h01 : triangleVertexFace 0 ≠ triangleVertexFace 1 := by decide
        have h02 : triangleVertexFace 0 ≠ triangleVertexFace 2 := by decide
        have h12 : triangleVertexFace 1 ≠ triangleVertexFace 2 := by decide
        simp only [↓reduceIte, h01, h02, h12, h01.symm, h02.symm, h12.symm, ne_eq,
          not_false_eq_true, sub_self, OfNat.ofNat_ne_zero, zero_pow, mul_zero,
          zero_add, add_zero]
        ring
      rw [hvar, hdir]
      linarith
    rw [Matrix.spectralGap_def] at hgap
    linarith
  intro k hk S
  have hk0 : k = 0 := by change k + 2 ≤ 2 at hk; omega
  subst hk0
  have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp S.2.2
  have hlink_eq :
      (completeTriangleComplex.link S.2.1
        (by have := S.2.2; omega : S.1.card < completeTriangleComplex.dim)) =
      completeTriangleComplex.link completeTriangleComplex.isFace_empty
        (by decide : (∅ : Finset (Fin 3)).card < completeTriangleComplex.dim) := by
    congr 1
  rw [hlink_eq, completeTriangleComplex.secondEigenvalue_linkEmpty_localWalk hdim]
  exact hloc_le

/-- Non-vacuity witness: the constant spectral profile `(-1/2)` is admissible in dimension `2`. -/
theorem completeTriangleComplex_isAdmissible :
    IsAdmissibleSpectralProfile (fun _ ↦ -(1 / 2 : ℝ)) 2 := by
  rw [isAdmissibleSpectralProfile_iff]
  refine ⟨fun i _ ↦ by norm_num, fun i hi1 hi2 ↦ by omega⟩

/-- Concrete instantiation of Theorem 4 (`thm:main-var`) on `completeTriangleComplex`:
`λ_2(P_2^∨) ≤ 1 / 4`. -/
theorem completeTriangleComplex_secondEigenvalue_downUpWalk_le :
    (completeTriangleComplex.downUpWalk 2).secondEigenvalue ≤ 1 / 4 := by
  have h := completeTriangleComplex.secondEigenvalue_downUpWalk_le_of_isLocalSpectralExpander
    completeTriangleComplex_isLocalSpectralExpander
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) le_rfl (by decide)
  have hv : spectralContractionSeq (fun _ ↦ -(1 / 2 : ℝ)) 0 = 4 := by
    rw [spectralContractionSeq_zero]
    norm_num
  rwa [hv] at h

end ContractionMain

end WeightedSimplicialComplex

end Papers.arxiv_2012_14317
