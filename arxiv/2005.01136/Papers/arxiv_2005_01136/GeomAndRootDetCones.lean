module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Papers.arxiv_2005_01136.NormAndSpectralCones

import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.MeanInequalities

/-!
# Geometric-Mean and Root-Determinant Cones

This module formalizes under standard Lean axioms the geometric-mean cone
($\mathcal{K}_{\mathrm{geom}}$) and its dual cone, its exponential-cone extended formulation
(EF-exp), the root-determinant cone ($\mathcal{K}_{\mathrm{rtdet}}$) and its dual cone, the
repaired lower-triangular semidefinite extended formulation of $\mathcal{K}_{\mathrm{rtdet}}$,
and the explicit $2 \times 2$ counterexample documenting the missing lower-triangularity condition
in Coey, Kapelevich, and Vielma, *Solving natural conic formulations with Hypatia.jl*
(`arXiv:2005.01136`, Subsections 4.3–4.4).

## Main declarations

- `Papers.arxiv_2005_01136.geomMeanCone`, `Papers.arxiv_2005_01136.geomMeanDualCone`,
  `Papers.arxiv_2005_01136.innerDual_geomMeanCone`,
  `Papers.arxiv_2005_01136.isRegular_geomMeanCone`,
  `Papers.arxiv_2005_01136.pairVec_mem_geomMeanCone_iff_exists_expCone`,
  `Papers.arxiv_2005_01136.flatExpProdCone`,
  `Papers.arxiv_2005_01136.geomMeanConeEF`.
- `Papers.arxiv_2005_01136.rootDetCone`, `Papers.arxiv_2005_01136.rootDetDualCone`,
  `Papers.arxiv_2005_01136.innerDual_rootDetCone`,
  `Papers.arxiv_2005_01136.isRegular_rootDetCone`,
  `Papers.arxiv_2005_01136.lowerTriOfVec`,
  `Papers.arxiv_2005_01136.pairVec_mem_rootDetCone_iff_exists_lowerTriangular`,
  `Papers.arxiv_2005_01136.geomMeanPsdProdCone`,
  `Papers.arxiv_2005_01136.rootDetConeEF`,
  `Papers.arxiv_2005_01136.not_rootDetCone_symmEF_d_two`.

## Source correspondence

- `sections/cones.tex`:
  `geomMeanCone`, `geomMeanDualCone`, `innerDual_geomMeanCone`, `innerDual_geomMeanDualCone`,
  `isRegular_geomMeanCone`, `pairVec_mem_geomMeanCone_iff_exists_expCone`, `geomMeanConeEF`.
- `sections/cones.tex`: `rootDetCone`, `rootDetDualCone`, `innerDual_rootDetCone`,
  `innerDual_rootDetDualCone`, `isRegular_rootDetCone`,
  `pairVec_mem_rootDetCone_iff_exists_lowerTriangular`, `rootDetConeEF`,
  `not_rootDetCone_symmEF_d_two`.

## Formalization Notes

- In `sections/cones.tex`, $\Theta = \mathrm{mat}(\theta)$ is stated as
  a symmetric matrix ($\mathbb{S}^d$) instead of a lower-triangular matrix. As proved in
  `not_rootDetCone_symmEF_d_two`, for $d = 2$, $u = 1$,
  $W = \frac{1}{8}\begin{bmatrix}17 & 16 \\ 16 & 17\end{bmatrix} \succ 0$ ($\det W = 33/64 < 1$),
  the symmetric matrix $\Theta = \begin{bmatrix}1 & 1 \\ 1 & 1\end{bmatrix}$ satisfies
  $(u, \mathrm{diag}(\Theta)) \in \mathcal{K}_{\mathrm{geom}}$
  and $\begin{bmatrix}W & \Theta \\ \Theta^\top & \mathrm{Diag}(\mathrm{diag}(\Theta))\end{bmatrix}
  \succeq 0$, even though $(u, \mathrm{vec}(W)) \notin \mathcal{K}_{\mathrm{rtdet}}$. Replacing the
  symmetric matrix $\Theta$ by a lower-triangular matrix restores exact equivalence
  (`pairVec_mem_rootDetCone_iff_exists_lowerTriangular`, `rootDetConeEF`).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2005_01136

/-! ### 1. Geometric mean cone, dual cone, regularity, and EF-exp -/

theorem continuous_prod_rpow_inv (d : ℕ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (∏ i : Fin d, w i) ^ (1 / (d : ℝ))) := by
  have hprod : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, w i) :=
    continuous_finsetProd Finset.univ fun i _ ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  exact hprod.rpow_const fun _ ↦ Or.inr (by positivity)

/-- Geometric mean cone $\mathcal{K}_{\mathrm{geom}} = \{(u, w) \in \mathbb{R} \times
\mathbb{R}_{\ge 0}^d : u \le (\prod_i w_i)^{1/d}\}$ (`eq:geom`, for $d \ge 1$). -/
noncomputable def geomMeanCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + d))) where
  carrier := {z | (∀ i : Fin d, 0 ≤ tailVec z i) ∧
    headCoord z ≤ (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have ha0 : ∀ i : Fin d, 0 ≤ tailVec a i := ha.1
    have hb0 : ∀ i : Fin d, 0 ≤ tailVec b i := hb.1
    have hh : headCoord (a + b) = headCoord a + headCoord b := rfl
    refine ⟨fun i ↦ by rw [tailVec_add]; exact add_nonneg (ha0 i) (hb0 i), ?_⟩
    rw [tailVec_add, hh]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsum_w : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
      simp [Finset.card_univ, div_eq_mul_inv, mul_inv_cancel₀ hd_pos.ne']
    have hsup := Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
      (w := fun _ : Fin d ↦ 1 / (d : ℝ)) (a := fun i ↦ tailVec a i) (b := fun i ↦ tailVec b i)
      (fun _ _ ↦ by positivity) hsum_w (fun i _ ↦ ha0 i) (fun i _ ↦ hb0 i)
    rw [Real.finsetProd_rpow Finset.univ (fun i ↦ tailVec a i) (fun i _ ↦ ha0 i) (1 / (d : ℝ)),
      Real.finsetProd_rpow Finset.univ (fun i ↦ tailVec b i) (fun i _ ↦ hb0 i) (1 / (d : ℝ)),
      Real.finsetProd_rpow Finset.univ (fun i ↦ tailVec a i + tailVec b i)
        (fun i _ ↦ add_nonneg (ha0 i) (hb0 i)) (1 / (d : ℝ))] at hsup
    exact (add_le_add ha.2 hb.2).trans hsup
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have hprod0 : (∏ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl
    refine ⟨fun i ↦ by rw [tailVec_zero]; exact le_rfl, ?_⟩
    rw [tailVec_zero, hprod0, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))]
    rfl
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change (∀ i : Fin d, 0 ≤ tailVec ((c : ℝ) • a) i) ∧
      headCoord ((c : ℝ) • a) ≤ (∏ i : Fin d, tailVec ((c : ℝ) • a) i) ^ (1 / (d : ℝ))
    have hh : headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a := rfl
    refine ⟨fun i ↦ by rw [tailVec_smul]; exact mul_nonneg c.2 (ha.1 i), ?_⟩
    rw [tailVec_smul, hh]
    have hprod_mul : (∏ i : Fin d, ((c : ℝ) • tailVec a) i) =
        (c : ℝ) ^ d * ∏ i : Fin d, tailVec a i := by
      change (∏ i : Fin d, (c : ℝ) * tailVec a i) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnonneg : 0 ≤ ∏ i : Fin d, tailVec a i := Finset.prod_nonneg fun i _ ↦ ha.1 i
    rw [hprod_mul, Real.mul_rpow (pow_nonneg c.2 d) hnonneg,
      ← Real.rpow_natCast (c : ℝ) d, ← Real.rpow_mul c.2,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ha.2 c.2
  isClosed' := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) | ∀ i : Fin d, 0 ≤ tailVec z i} := by
      rw [show {z : EuclideanSpace ℝ (Fin (1 + d)) | ∀ i : Fin d, 0 ≤ tailVec z i} =
        ⋂ i : Fin d, {z | 0 ≤ tailVec z i} by ext; simp]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const ((PiLp.continuous_apply 2 _ i).comp (tailVecCLM d).continuous)
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) |
        headCoord z ≤ (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))} :=
      isClosed_le (headCoordCLM d).continuous
        ((continuous_prod_rpow_inv d).comp (tailVecCLM d).continuous)
    rw [show {z : EuclideanSpace ℝ (Fin (1 + d)) | (∀ i : Fin d, 0 ≤ tailVec z i) ∧
        headCoord z ≤ (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))} =
      {z | ∀ i : Fin d, 0 ≤ tailVec z i} ∩
        {z | headCoord z ≤ (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))} by ext; simp]
    exact h1.inter h2
lemma geomMeanCone_def (d : ℕ) (hd : 0 < d) :
    (geomMeanCone d hd : Set (EuclideanSpace ℝ (Fin (1 + d)))) =
      {z | (∀ i : Fin d, 0 ≤ tailVec z i) ∧
        headCoord z ≤ (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))} := rfl

@[simp, grind =] lemma mem_geomMeanCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (1 + d))} :
    z ∈ geomMeanCone d hd ↔
      (∀ i : Fin d, 0 ≤ tailVec z i) ∧
        headCoord z ≤ (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) := .rfl
lemma pairVec_mem_geomMeanCone_iff {d : ℕ} {hd : 0 < d} (u : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w ∈ geomMeanCone d hd ↔
      (∀ i : Fin d, 0 ≤ w i) ∧ u ≤ (∏ i : Fin d, w i) ^ (1 / (d : ℝ)) := by simp

/-- Dual geometric mean cone $\mathcal{K}_{\mathrm{geom}}^\ast = \{(u, w) \in
\mathbb{R}_{\le 0} \times \mathbb{R}_{\ge 0}^d : u \ge -d (\prod_i w_i)^{1/d}\}$ (for $d \ge 1$).
-/
noncomputable def geomMeanDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + d))) where
  carrier := {z | headCoord z ≤ 0 ∧ (∀ i : Fin d, 0 ≤ tailVec z i) ∧
    -(d : ℝ) * (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤ headCoord z}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have ha0 : ∀ i : Fin d, 0 ≤ tailVec a i := ha.2.1
    have hb0 : ∀ i : Fin d, 0 ≤ tailVec b i := hb.2.1
    have hh : headCoord (a + b) = headCoord a + headCoord b := rfl
    refine ⟨add_nonpos ha.1 hb.1,
      fun i ↦ by rw [tailVec_add]; exact add_nonneg (ha0 i) (hb0 i), ?_⟩
    rw [tailVec_add, hh]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsum_w : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
      simp [Finset.card_univ, div_eq_mul_inv, mul_inv_cancel₀ hd_pos.ne']
    have hsup := Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
      (w := fun _ : Fin d ↦ 1 / (d : ℝ)) (a := fun i ↦ tailVec a i) (b := fun i ↦ tailVec b i)
      (fun _ _ ↦ by positivity) hsum_w (fun i _ ↦ ha0 i) (fun i _ ↦ hb0 i)
    rw [Real.finsetProd_rpow Finset.univ (fun i ↦ tailVec a i) (fun i _ ↦ ha0 i) (1 / (d : ℝ)),
      Real.finsetProd_rpow Finset.univ (fun i ↦ tailVec b i) (fun i _ ↦ hb0 i) (1 / (d : ℝ)),
      Real.finsetProd_rpow Finset.univ (fun i ↦ tailVec a i + tailVec b i)
        (fun i _ ↦ add_nonneg (ha0 i) (hb0 i)) (1 / (d : ℝ))] at hsup
    have hsum_tail : (∏ i : Fin d, (tailVec a + tailVec b) i) =
        ∏ i : Fin d, (tailVec a i + tailVec b i) := rfl
    rw [hsum_tail]
    have hmul := mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg d)
    linarith [ha.2.2, hb.2.2]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have hprod0 : (∏ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl
    refine ⟨le_rfl, fun i ↦ by rw [tailVec_zero]; exact le_rfl, ?_⟩
    rw [tailVec_zero, hprod0, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))]
    change -(d : ℝ) * 0 ≤ (0 : ℝ); norm_num
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change headCoord ((c : ℝ) • a) ≤ 0 ∧ (∀ i : Fin d, 0 ≤ tailVec ((c : ℝ) • a) i) ∧
      -(d : ℝ) * (∏ i : Fin d, tailVec ((c : ℝ) • a) i) ^ (1 / (d : ℝ)) ≤ headCoord ((c : ℝ) • a)
    have hh : headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a := rfl
    refine ⟨mul_nonpos_of_nonneg_of_nonpos c.2 ha.1,
      fun i ↦ by rw [tailVec_smul]; exact mul_nonneg c.2 (ha.2.1 i), ?_⟩
    rw [tailVec_smul, hh]
    have hprod_mul : (∏ i : Fin d, ((c : ℝ) • tailVec a) i) =
        (c : ℝ) ^ d * ∏ i : Fin d, tailVec a i := by
      change (∏ i : Fin d, (c : ℝ) * tailVec a i) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnonneg : 0 ≤ ∏ i : Fin d, tailVec a i := Finset.prod_nonneg fun i _ ↦ ha.2.1 i
    rw [hprod_mul, Real.mul_rpow (pow_nonneg c.2 d) hnonneg,
      ← Real.rpow_natCast (c : ℝ) d, ← Real.rpow_mul c.2,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left ha.2.2 c.2
    linarith
  isClosed' := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) | headCoord z ≤ 0} :=
      isClosed_le (headCoordCLM d).continuous continuous_const
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) | ∀ i : Fin d, 0 ≤ tailVec z i} := by
      rw [show {z : EuclideanSpace ℝ (Fin (1 + d)) | ∀ i : Fin d, 0 ≤ tailVec z i} =
        ⋂ i : Fin d, {z | 0 ≤ tailVec z i} by ext; simp]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const ((PiLp.continuous_apply 2 _ i).comp (tailVecCLM d).continuous)
    have h3 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + d)) |
        -(d : ℝ) * (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤ headCoord z} :=
      isClosed_le (continuous_const.mul ((continuous_prod_rpow_inv d).comp
        (tailVecCLM d).continuous)) (headCoordCLM d).continuous
    rw [show {z : EuclideanSpace ℝ (Fin (1 + d)) | headCoord z ≤ 0 ∧
        (∀ i : Fin d, 0 ≤ tailVec z i) ∧
        -(d : ℝ) * (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤ headCoord z} =
      {z | headCoord z ≤ 0} ∩ ({z | ∀ i : Fin d, 0 ≤ tailVec z i} ∩
        {z | -(d : ℝ) * (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤ headCoord z}) by ext; simp]
    exact h1.inter (h2.inter h3)
lemma geomMeanDualCone_def (d : ℕ) (hd : 0 < d) :
    (geomMeanDualCone d hd : Set (EuclideanSpace ℝ (Fin (1 + d)))) =
      {z | headCoord z ≤ 0 ∧ (∀ i : Fin d, 0 ≤ tailVec z i) ∧
        -(d : ℝ) * (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤ headCoord z} := rfl

@[simp, grind =] lemma mem_geomMeanDualCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (1 + d))} :
    z ∈ geomMeanDualCone d hd ↔
      headCoord z ≤ 0 ∧ (∀ i : Fin d, 0 ≤ tailVec z i) ∧
        -(d : ℝ) * (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤ headCoord z := .rfl
lemma pairVec_mem_geomMeanDualCone_iff {d : ℕ} {hd : 0 < d} (u : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w ∈ geomMeanDualCone d hd ↔
      u ≤ 0 ∧ (∀ i : Fin d, 0 ≤ w i) ∧ -(d : ℝ) * (∏ i : Fin d, w i) ^ (1 / (d : ℝ)) ≤ u := by
  simp

@[simp] theorem innerDual_geomMeanCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (geomMeanCone d hd : Set (EuclideanSpace ℝ (Fin (1 + d)))) =
      geomMeanDualCone d hd := by
  classical
  ext z
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_geomMeanDualCone_iff]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨fun hz ↦ ?_, fun ⟨hz0, hzw, hzg⟩ x hx ↦ ?_⟩
  · have hu : headCoord z ≤ 0 := by
      have hmem : pairVec (-1) (0 : EuclideanSpace ℝ (Fin d)) ∈ geomMeanCone d hd := by
        rw [pairVec_mem_geomMeanCone_iff]
        have hprod0 : (∏ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl
        refine ⟨fun _ ↦ le_rfl, ?_⟩
        rw [hprod0, Real.zero_rpow (one_div_ne_zero hd_pos.ne')]; norm_num
      have h0 := hz (x := pairVec (-1) 0) hmem
      rw [← pairVec_headCoord_tailVec z, inner_pairVec, inner_zero_left, add_zero] at h0
      linarith
    have hw : ∀ i : Fin d, 0 ≤ tailVec z i := by
      intro i
      let eᵢ : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j : Fin d ↦ if j = i then (1 : ℝ) else 0
      have hmem : pairVec 0 eᵢ ∈ geomMeanCone d hd := by
        rw [pairVec_mem_geomMeanCone_iff]
        refine ⟨fun j ↦ ?_, ?_⟩
        · change 0 ≤ if j = i then (1 : ℝ) else 0; split_ifs <;> norm_num
        · exact Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦ by
            change 0 ≤ if j = i then (1 : ℝ) else 0; split_ifs <;> norm_num) _
      have h0 := hz (x := pairVec 0 eᵢ) hmem
      rw [← pairVec_headCoord_tailVec z, inner_pairVec, zero_mul, zero_add, PiLp.inner_apply] at h0
      have hsum : (∑ j : Fin d, inner ℝ (eᵢ j) (tailVec z j)) = tailVec z i := by
        rw [Finset.sum_eq_single i]
        · change inner ℝ (if i = i then (1 : ℝ) else 0) (tailVec z i) = tailVec z i; simp
        · intro j _ hne
          change inner ℝ (if j = i then (1 : ℝ) else 0) (tailVec z j) = 0
          split_ifs with h
          · exact False.elim (hne h)
          · simp
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rwa [hsum] at h0
    refine ⟨hu, hw, ?_⟩
    by_cases hpos : ∀ i : Fin d, 0 < tailVec z i
    · let g : ℝ := (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))
      have hg_pos : 0 < g := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hpos i) _
      let w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ g / tailVec z i
      have hw'_mem : pairVec 1 w' ∈ geomMeanCone d hd := by
        rw [pairVec_mem_geomMeanCone_iff]
        refine ⟨fun i ↦ div_nonneg hg_pos.le (hw i), ?_⟩
        have hprod : (∏ i : Fin d, w' i) = 1 := by
          change (∏ i : Fin d, g / tailVec z i) = 1
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hgd : g ^ d = ∏ i : Fin d, tailVec z i := by
            change ((∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))) ^ d = ∏ i : Fin d, tailVec z i
            rw [← Real.rpow_natCast ((∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))) d,
              ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ hw i),
              one_div_mul_cancel hd_pos.ne', Real.rpow_one]
          rw [hgd, div_self (Finset.prod_pos fun i _ ↦ hpos i).ne']
        rw [hprod, Real.one_rpow]
      have h0 := hz (x := pairVec 1 w') hw'_mem
      rw [← pairVec_headCoord_tailVec z, inner_pairVec, one_mul, PiLp.inner_apply] at h0
      have hsum : (∑ i : Fin d, inner ℝ (w' i) (tailVec z i)) = (d : ℝ) * g := by
        have hterm (i : Fin d) : inner ℝ (w' i) (tailVec z i) = g := by
          rw [RCLike.inner_apply, conj_trivial]
          change tailVec z i * (g / tailVec z i) = g
          rw [mul_div_cancel₀ _ (hpos i).ne']
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum] at h0
      change -(d : ℝ) * g ≤ headCoord z; linarith
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hi₀_eq : tailVec z i₀ = 0 := le_antisymm hi₀ (hw i₀)
      have hprod0 : (∏ i : Fin d, tailVec z i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_eq
      rw [hprod0, Real.zero_rpow (one_div_ne_zero hd_pos.ne'), mul_zero]
      by_contra hlt; push Not at hlt
      let S : ℝ := ∑ j ∈ Finset.univ.erase i₀, tailVec z j
      let t : ℝ := (|S| + 1) / (-headCoord z)
      have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
      let w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ if j = i₀ then t ^ d else 1
      have hw'_mem : pairVec t w' ∈ geomMeanCone d hd := by
        rw [pairVec_mem_geomMeanCone_iff]
        refine ⟨fun j ↦ ?_, ?_⟩
        · change 0 ≤ if j = i₀ then t ^ d else 1
          split_ifs <;> [exact pow_nonneg ht_pos.le d; exact zero_le_one]
        · have hprod : (∏ j : Fin d, w' j) = t ^ d := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h1 : (∏ j ∈ Finset.univ.erase i₀, w' j) = 1 := Finset.prod_eq_one fun j hj ↦ by
              change (if j = i₀ then t ^ d else 1) = 1
              split_ifs with heq
              · exact False.elim (Finset.ne_of_mem_erase hj heq)
              · rfl
            rw [h1, mul_one]; change (if i₀ = i₀ then t ^ d else 1) = t ^ d; simp
          rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
            mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      have h0 := hz (x := pairVec t w') hw'_mem
      rw [← pairVec_headCoord_tailVec z, inner_pairVec, PiLp.inner_apply] at h0
      have hsum : (∑ j : Fin d, inner ℝ (w' j) (tailVec z j)) = S := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi0 : inner ℝ (w' i₀) (tailVec z i₀) = 0 := by rw [hi₀_eq, inner_zero_right]
        rw [hi0, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [RCLike.inner_apply, conj_trivial]
        change tailVec z j * (if j = i₀ then t ^ d else 1) = tailVec z j
        split_ifs with heq
        · exact False.elim (Finset.ne_of_mem_erase hj heq)
        · exact mul_one _
      rw [hsum] at h0
      have hmul : t * headCoord z = -(|S| + 1) := by
        have hne : headCoord z ≠ 0 := hlt.ne; dsimp [t]; field_simp
      linarith [le_abs_self S]
  · obtain ⟨hxw, hxu⟩ := mem_geomMeanCone_iff.mp hx
    rw [← pairVec_headCoord_tailVec x, ← pairVec_headCoord_tailVec z, inner_pairVec,
      PiLp.inner_apply]
    have hprod_ge : (d : ℝ) * (∏ i : Fin d, tailVec x i) ^ (1 / (d : ℝ)) *
        (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤
        ∑ i : Fin d, inner ℝ (tailVec x i) (tailVec z i) := by
      have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin d ↦ (1 : ℝ) / d)
        (fun i ↦ tailVec x i * tailVec z i) (fun _ _ ↦ by positivity)
        (by simp [Finset.card_univ, div_eq_mul_inv, mul_inv_cancel₀ hd_pos.ne'])
        (fun i _ ↦ mul_nonneg (hxw i) (hzw i))
      have hprod_eq : (∏ i : Fin d, (tailVec x i * tailVec z i) ^ (1 / (d : ℝ))) =
          (∏ i : Fin d, tailVec x i * tailVec z i) ^ (1 / (d : ℝ)) :=
        Real.finsetProd_rpow Finset.univ (fun i ↦ tailVec x i * tailVec z i)
          (fun i _ ↦ mul_nonneg (hxw i) (hzw i)) (1 / (d : ℝ))
      rw [hprod_eq, Finset.prod_mul_distrib,
        Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ hxw i) (Finset.prod_nonneg fun i _ ↦ hzw i),
        ← Finset.mul_sum] at ham
      have hsum_eq : (∑ i : Fin d, inner ℝ (tailVec x i) (tailVec z i)) =
          ∑ i : Fin d, tailVec x i * tailVec z i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_left ham hd_pos.le
      have hcancel : (d : ℝ) * ((1 / (d : ℝ)) * ∑ i : Fin d, tailVec x i * tailVec z i) =
          ∑ i : Fin d, tailVec x i * tailVec z i := by field_simp [hd_pos.ne']
      linarith
    have h1 : (∏ i : Fin d, tailVec x i) ^ (1 / (d : ℝ)) * headCoord z ≤
        headCoord x * headCoord z := mul_le_mul_of_nonpos_right hxu hz0
    have h2 : -(d : ℝ) * (∏ i : Fin d, tailVec x i) ^ (1 / (d : ℝ)) *
        (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ)) ≤
        (∏ i : Fin d, tailVec x i) ^ (1 / (d : ℝ)) * headCoord z := by
      have hnonneg : 0 ≤ (∏ i : Fin d, tailVec x i) ^ (1 / (d : ℝ)) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hxw i) _
      nlinarith [mul_le_mul_of_nonneg_left hzg hnonneg]
    linarith

@[simp] theorem innerDual_geomMeanDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (geomMeanDualCone d hd : Set (EuclideanSpace ℝ (Fin (1 + d)))) =
      geomMeanCone d hd := by
  rw [← innerDual_geomMeanCone d hd, ProperCone.innerDual_innerDual]

theorem isSalient_geomMeanCone (d : ℕ) (hd : 0 < d) : (geomMeanCone d hd).IsSalient := by
  intro z hz hnz
  have h1 := mem_geomMeanCone_iff.mp hz
  have h2 := mem_geomMeanCone_iff.mp hnz
  have hh : headCoord (-z) = -headCoord z := rfl
  rw [tailVec_neg] at h2
  have hw0 : tailVec z = 0 := by
    ext i
    have hi1 := h1.1 i
    have hi2 : 0 ≤ -tailVec z i := h2.1 i
    change tailVec z i = 0
    linarith
  have hprod0 : (∏ i : Fin d, tailVec z i) = 0 := by
    rw [hw0]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl
  have hd_ne : (1 / (d : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  have hzu : headCoord z ≤ 0 := by
    have h := h1.2
    rwa [hprod0, Real.zero_rpow hd_ne] at h
  have hznu : -headCoord z ≤ 0 := by
    have hprodn : (∏ i : Fin d, (-tailVec z) i) = 0 := by
      rw [hw0, neg_zero]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl
    have h := h2.2
    rwa [hh, hprodn, Real.zero_rpow hd_ne] at h
  have hu0 : headCoord z = 0 := by linarith
  rw [← pairVec_headCoord_tailVec z, hu0, hw0, pairVec_zero]

theorem isSolid_geomMeanCone (d : ℕ) (hd : 0 < d) : (geomMeanCone d hd).IsSolid := by
  refine ⟨pairVec 0 (onesVec d), ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin (1 + d))) :=
    {z | (∀ i : Fin d, 0 < tailVec z i) ∧
      headCoord z < (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))}
  have hS_open : IsOpen S := by
    have ho1 : IsOpen {z : EuclideanSpace ℝ (Fin (1 + d)) | ∀ i : Fin d, 0 < tailVec z i} := by
      rw [show {z : EuclideanSpace ℝ (Fin (1 + d)) | ∀ i : Fin d, 0 < tailVec z i} =
        ⋂ i : Fin d, {z | 0 < tailVec z i} by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp (tailVecCLM d).continuous)
    have ho2 : IsOpen {z : EuclideanSpace ℝ (Fin (1 + d)) |
        headCoord z < (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))} :=
      isOpen_lt (headCoordCLM d).continuous
        ((continuous_prod_rpow_inv d).comp (tailVecCLM d).continuous)
    rw [show S = {z | ∀ i : Fin d, 0 < tailVec z i} ∩
        {z | headCoord z < (∏ i : Fin d, tailVec z i) ^ (1 / (d : ℝ))} by ext; simp [S]]
    exact ho1.inter ho2
  have hS_sub : S ⊆ geomMeanCone d hd := fun z hz ↦
    mem_geomMeanCone_iff.mpr ⟨fun i ↦ (hz.1 i).le, hz.2.le⟩
  refine interior_maximal hS_sub hS_open ⟨fun i ↦ by simp, ?_⟩
  simp [headCoord_pairVec, tailVec_pairVec]

theorem isRegular_geomMeanCone (d : ℕ) (hd : 0 < d) : (geomMeanCone d hd).IsRegular :=
  ⟨isSalient_geomMeanCone d hd, isSolid_geomMeanCone d hd⟩

theorem isRegular_geomMeanDualCone (d : ℕ) (hd : 0 < d) : (geomMeanDualCone d hd).IsRegular := by
  rw [← innerDual_geomMeanCone d hd, ProperCone.isRegular_innerDual_iff]
  exact isRegular_geomMeanCone d hd

/-- `eq:cones:geomlog`: `(u, w) ∈ K_geom` iff
`∃ θ ≥ 0, λ ∈ ℝ^d, e' λ ≥ 0 ∧ ∀ i, (λ_i, u + θ, w_i) ∈ K_exp`. -/
theorem pairVec_mem_geomMeanCone_iff_exists_expCone {d : ℕ} (hd : 0 < d) (u : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    pairVec u w ∈ geomMeanCone d hd ↔
      ∃ (θ : ℝ) (lmd : EuclideanSpace ℝ (Fin d)),
        0 ≤ θ ∧ 0 ≤ inner ℝ (onesVec d) lmd ∧
          ∀ i : Fin d, ProperCone.expTriple (lmd i) (u + θ) (w i) ∈ expCone3 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [pairVec_mem_geomMeanCone_iff]
  refine ⟨fun ⟨hw, hu⟩ ↦ ?_, fun ⟨θ, lmd, hθ, hsum, hexp⟩ ↦ ?_⟩
  · by_cases hpos : ∀ i : Fin d, 0 < w i
    · let g : ℝ := (∏ i : Fin d, w i) ^ (1 / (d : ℝ))
      have hg_pos : 0 < g := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hpos i) _
      let θ : ℝ := g - u
      let lmd : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ g * Real.log (w i / g)
      refine ⟨θ, lmd, sub_nonneg.mpr hu, ?_, fun i ↦ ?_⟩
      · rw [inner_onesVec_left]
        have hsum : (∑ i : Fin d, lmd i) = g * Real.log ((∏ i : Fin d, w i) / g ^ d) := by
          have hl : ∀ i : Fin d, lmd i = g * Real.log (w i / g) := fun _ ↦ rfl
          simp_rw [hl, ← Finset.mul_sum]
          congr 1
          rw [← Real.log_prod (fun i _ ↦ (div_pos (hpos i) hg_pos).ne'),
            Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hgd : g ^ d = ∏ i : Fin d, w i := by
          dsimp [g]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ hw i),
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        rw [hsum, hgd, div_self (Finset.prod_pos fun i _ ↦ hpos i).ne', Real.log_one, mul_zero]
      · have hug : u + θ = g := by dsimp [θ]; ring
        rw [hug, expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff]
        refine Or.inl ⟨hg_pos, ?_⟩
        change g * Real.exp (g * Real.log (w i / g) / g) ≤ w i
        rw [mul_div_cancel_left₀ _ hg_pos.ne', Real.exp_log (div_pos (hpos i) hg_pos),
          mul_div_cancel₀ _ hg_pos.ne']
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hi₀_eq : w i₀ = 0 := le_antisymm hi₀ (hw i₀)
      have hprod0 : (∏ i : Fin d, w i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_eq
      rw [hprod0, Real.zero_rpow (one_div_ne_zero hd_pos.ne')] at hu
      refine ⟨-u, 0, neg_nonneg.mpr hu, by simp, fun i ↦ ?_⟩
      rw [add_neg_cancel, expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff]
      exact Or.inr ⟨le_rfl, rfl, hw i⟩
  · rw [inner_onesVec_left] at hsum
    have hw_nn : ∀ i : Fin d, 0 ≤ w i := fun i ↦ by
      have hi := hexp i
      rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at hi
      rcases hi with ⟨hy, hle⟩ | ⟨_, _, hwi⟩
      · exact (mul_pos hy (Real.exp_pos _)).le.trans hle
      · exact hwi
    refine ⟨hw_nn, ?_⟩
    have huy : 0 ≤ u + θ := by
      have h0 := hexp ⟨0, hd⟩
      rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at h0
      rcases h0 with ⟨hy, _⟩ | ⟨_, hy0, _⟩
      · exact hy.le
      · exact hy0.symm.le
    rcases eq_or_lt_of_le huy with heq0 | hpos
    · have hu_le : u ≤ 0 := by linarith
      exact hu_le.trans (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn i) _)
    · have hprod_le : (u + θ) ^ d ≤ ∏ i : Fin d, w i := by
        have hterm (i : Fin d) : (u + θ) * Real.exp (lmd i / (u + θ)) ≤ w i := by
          have hi := hexp i
          rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at hi
          rcases hi with ⟨_, hle⟩ | ⟨_, h0, _⟩
          · exact hle
          · exact False.elim (hpos.ne' h0)
        have hmul : (∏ i : Fin d, (u + θ) * Real.exp (lmd i / (u + θ))) ≤ ∏ i : Fin d, w i :=
          Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg hpos.le (Real.exp_pos _).le) fun i _ ↦ hterm i
        have hfac : (∏ i : Fin d, (u + θ) * Real.exp (lmd i / (u + θ))) =
            (u + θ) ^ d * Real.exp ((∑ i : Fin d, lmd i) / (u + θ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum, Finset.sum_div]
        have hexp_ge : 1 ≤ Real.exp ((∑ i : Fin d, lmd i) / (u + θ)) :=
          Real.one_le_exp_iff.mpr (div_nonneg hsum hpos.le)
        calc (u + θ) ^ d = (u + θ) ^ d * 1 := (mul_one _).symm
          _ ≤ (u + θ) ^ d * Real.exp ((∑ i : Fin d, lmd i) / (u + θ)) :=
            mul_le_mul_of_nonneg_left hexp_ge (pow_nonneg hpos.le d)
          _ = ∏ i : Fin d, (u + θ) * Real.exp (lmd i / (u + θ)) := hfac.symm
          _ ≤ ∏ i : Fin d, w i := hmul
      have hrpow := Real.rpow_le_rpow (pow_nonneg hpos.le d) hprod_le
        (by positivity : 0 ≤ 1 / (d : ℝ))
      rw [← Real.rpow_natCast (u + θ) d, ← Real.rpow_mul hpos.le,
        mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
      linarith

/-- Continuous linear projection extracting the `i`-th 3-coordinate exponential-cone block
from `EuclideanSpace ℝ (Fin (2 + 3 * d))`. -/
noncomputable def expBlockCLM (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin (2 + 3 * d)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ProperCone.expTriple
        (z ⟨2 + 3 * i.1, by have := i.2; omega⟩)
        (z ⟨2 + 3 * i.1 + 1, by have := i.2; omega⟩)
        (z ⟨2 + 3 * i.1 + 2, by have := i.2; omega⟩)
      map_add' := fun x y ↦ by
        rw [ProperCone.expTriple_add]; rfl
      map_smul' := fun c x ↦ by
        rw [ProperCone.expTriple_smul]; rfl }

/-- Flattened proper cone $\mathbb{R}_{\ge 0}^2 \times (\mathcal{K}_{\exp})^d \subset
\mathbb{R}^{2 + 3 d}$. -/
noncomputable def flatExpProdCone (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (2 + 3 * d))) where
  carrier := {z | 0 ≤ z ⟨0, by omega⟩ ∧ 0 ≤ z ⟨1, by omega⟩ ∧
    ∀ i : Fin d, expBlockCLM d i z ∈ expCone3}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    refine ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1, fun i ↦ ?_⟩
    rw [map_add]; exact expCone3.add_mem (ha.2.2 i) (hb.2.2 i)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨le_rfl, le_rfl, fun i ↦ by rw [map_zero]; exact expCone3.zero_mem⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change 0 ≤ (c : ℝ) * a ⟨0, by omega⟩ ∧ 0 ≤ (c : ℝ) * a ⟨1, by omega⟩ ∧
      ∀ i : Fin d, expBlockCLM d i ((c : ℝ) • a) ∈ expCone3
    refine ⟨mul_nonneg c.2 ha.1, mul_nonneg c.2 ha.2.1, fun i ↦ ?_⟩
    rw [map_smul]; exact expCone3.smul_mem (ha.2.2 i) c.2
  isClosed' := by
    have h0 : IsClosed {z : EuclideanSpace ℝ (Fin (2 + 3 * d)) | 0 ≤ z ⟨0, by omega⟩} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (2 + 3 * d)) | 0 ≤ z ⟨1, by omega⟩} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (2 + 3 * d)) |
        ∀ i : Fin d, expBlockCLM d i z ∈ expCone3} := by
      rw [show {z : EuclideanSpace ℝ (Fin (2 + 3 * d)) |
          ∀ i : Fin d, expBlockCLM d i z ∈ expCone3} =
        ⋂ i : Fin d, {z | expBlockCLM d i z ∈ expCone3} by ext; simp]
      exact isClosed_iInter fun i ↦ expCone3.isClosed.preimage (expBlockCLM d i).continuous
    rw [show {z : EuclideanSpace ℝ (Fin (2 + 3 * d)) | 0 ≤ z ⟨0, by omega⟩ ∧
        0 ≤ z ⟨1, by omega⟩ ∧ ∀ i : Fin d, expBlockCLM d i z ∈ expCone3} =
      {z | 0 ≤ z ⟨0, by omega⟩} ∩ ({z | 0 ≤ z ⟨1, by omega⟩} ∩
        {z | ∀ i : Fin d, expBlockCLM d i z ∈ expCone3}) by ext; simp]
    exact h0.inter (h1.inter h2)
lemma flatExpProdCone_def (d : ℕ) :
    (flatExpProdCone d : Set (EuclideanSpace ℝ (Fin (2 + 3 * d)))) =
      {z | 0 ≤ z ⟨0, by omega⟩ ∧ 0 ≤ z ⟨1, by omega⟩ ∧
        ∀ i : Fin d, expBlockCLM d i z ∈ expCone3} := rfl

@[simp, grind =] lemma mem_flatExpProdCone_iff {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 + 3 * d))} :
    z ∈ flatExpProdCone d ↔ 0 ≤ z ⟨0, by omega⟩ ∧ 0 ≤ z ⟨1, by omega⟩ ∧
      ∀ i : Fin d, expBlockCLM d i z ∈ expCone3 := .rfl

/-- Packs two scalar coordinates `(a, b)` and `d` triples `T` into
`EuclideanSpace ℝ (Fin (2 + 3 * d))`. -/
noncomputable def packExpCoords {d : ℕ} (a b : ℝ)
    (T : Fin d → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin (2 + 3 * d)) :=
  WithLp.toLp 2 fun k : Fin (2 + 3 * d) ↦
    if k.1 = 0 then a
    else if k.1 = 1 then b
    else
      let idx := (k.1 - 2) / 3
      let rem := (k.1 - 2) % 3
      if h : idx < d then T ⟨idx, h⟩ ⟨rem, by omega⟩ else 0
lemma packExpCoords_zero {d : ℕ} (a b : ℝ) (T : Fin d → EuclideanSpace ℝ (Fin 3)) :
    packExpCoords a b T ⟨0, by omega⟩ = a := rfl
lemma packExpCoords_one {d : ℕ} (a b : ℝ) (T : Fin d → EuclideanSpace ℝ (Fin 3)) :
    packExpCoords a b T ⟨1, by omega⟩ = b := rfl
private lemma packExpCoords_tri {d : ℕ} (a b : ℝ) (T : Fin d → EuclideanSpace ℝ (Fin 3))
    (i : Fin d) (r : ℕ) (hr : r < 3) (hlt : 2 + 3 * i.1 + r < 2 + 3 * d) :
    packExpCoords a b T ⟨2 + 3 * i.1 + r, hlt⟩ = T i ⟨r, hr⟩ := by
  have hdiv : (2 + 3 * i.1 + r - 2) / 3 = i.1 := by
    rw [show 2 + 3 * i.1 + r - 2 = r + 3 * i.1 by omega,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hr, zero_add]
  have hmod : (2 + 3 * i.1 + r - 2) % 3 = r := by
    rw [show 2 + 3 * i.1 + r - 2 = r + 3 * i.1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  dsimp only [packExpCoords]
  split_ifs with h0 h1 hd_lt
  · omega
  · omega
  · have hi : (⟨(2 + 3 * i.1 + r - 2) / 3, hd_lt⟩ : Fin d) = i := Fin.ext hdiv
    have hr' : (⟨(2 + 3 * i.1 + r - 2) % 3, by omega⟩ : Fin 3) = ⟨r, hr⟩ := Fin.ext hmod
    simp only [hi, hr']
  · omega
lemma expBlockCLM_packExpCoords {d : ℕ} (a b : ℝ)
    (T : Fin d → EuclideanSpace ℝ (Fin 3)) (i : Fin d) :
    expBlockCLM d i (packExpCoords a b T) = T i := by
  ext k; fin_cases k
  · exact packExpCoords_tri a b T i 0 (by decide) _
  · exact packExpCoords_tri a b T i 1 (by decide) _
  · exact packExpCoords_tri a b T i 2 (by decide) _
private lemma packExpCoords_add {d : ℕ} (a₁ a₂ b₁ b₂ : ℝ)
    (T₁ T₂ : Fin d → EuclideanSpace ℝ (Fin 3)) :
    packExpCoords (a₁ + a₂) (b₁ + b₂) (fun i ↦ T₁ i + T₂ i) =
      packExpCoords a₁ b₁ T₁ + packExpCoords a₂ b₂ T₂ := by
  ext k; simp only [packExpCoords, PiLp.add_apply]; split_ifs <;> simp
private lemma packExpCoords_smul {d : ℕ} (c a b : ℝ)
    (T : Fin d → EuclideanSpace ℝ (Fin 3)) :
    packExpCoords (c * a) (c * b) (fun i ↦ c • T i) = c • packExpCoords a b T := by
  ext k; simp only [packExpCoords, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Extended formulation `eq:cones:geomlog` (EF-exp) of `geomMeanCone d hd`. -/
noncomputable def geomMeanConeEF (d : ℕ) (hd : 0 < d) :
    ExtendedFormulation (geomMeanCone d hd) (1 + d) 0 (2 + 3 * d) where
  C := 0
  D := 0
  H₀ := 0
  Hs := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ packExpCoords 0 0 fun i ↦ ProperCone.expTriple 0 (headCoord z) (tailVec z i)
      map_add' := fun x y ↦ by
        rw [← packExpCoords_add 0 0 0 0, zero_add]
        congr 1; funext i
        rw [ProperCone.expTriple_add, show headCoord (x + y) = headCoord x + headCoord y from rfl,
          tailVec_add, PiLp.add_apply, add_zero]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← packExpCoords_smul c 0 0, mul_zero]
        congr 1; funext i
        rw [ProperCone.expTriple_smul, show headCoord (c • x) = c * headCoord x from rfl,
          tailVec_smul, PiLp.smul_apply, smul_eq_mul, mul_zero] }
  Hu := LinearMap.toContinuousLinearMap
    { toFun := fun tl ↦ packExpCoords (headCoord tl) (inner ℝ (onesVec d) (tailVec tl))
        fun i ↦ ProperCone.expTriple (tailVec tl i) (headCoord tl) 0
      map_add' := fun x y ↦ by
        rw [← packExpCoords_add, show headCoord (x + y) = headCoord x + headCoord y from rfl,
          tailVec_add, inner_add_right]
        congr 1; funext i
        rw [ProperCone.expTriple_add, PiLp.add_apply, add_zero]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← packExpCoords_smul,
          show headCoord (c • x) = c * headCoord x from rfl, tailVec_smul, inner_smul_right]
        congr 1; funext i
        rw [ProperCone.expTriple_smul, PiLp.smul_apply, smul_eq_mul, mul_zero] }
  KBar := flatExpProdCone d
  equiv_iff s := by
    have hpack : ∀ (tl : EuclideanSpace ℝ (Fin (1 + d))),
        (0 : EuclideanSpace ℝ (Fin (2 + 3 * d))) +
          packExpCoords 0 0 (fun i ↦ ProperCone.expTriple 0 (headCoord s) (tailVec s i)) +
          packExpCoords (headCoord tl) (inner ℝ (onesVec d) (tailVec tl))
            (fun i ↦ ProperCone.expTriple (tailVec tl i) (headCoord tl) 0) =
          packExpCoords (headCoord tl) (inner ℝ (onesVec d) (tailVec tl))
            (fun i ↦ ProperCone.expTriple (tailVec tl i) (headCoord s + headCoord tl)
              (tailVec s i)) := by
      intro tl
      rw [zero_add, ← packExpCoords_add, zero_add, zero_add]
      congr 1; funext i
      rw [ProperCone.expTriple_add, zero_add, add_zero]
    rw [← pairVec_headCoord_tailVec s, pairVec_mem_geomMeanCone_iff_exists_expCone hd]
    refine ⟨fun ⟨θ, lmd, hθ, hsum, hexp⟩ ↦ ⟨pairVec θ lmd, by simp, ?_⟩,
      fun ⟨tl, _, hmem⟩ ↦ ?_⟩
    · dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, zero_apply]
      rw [pairVec_headCoord_tailVec s, hpack (pairVec θ lmd), mem_flatExpProdCone_iff,
        packExpCoords_zero, packExpCoords_one, headCoord_pairVec, tailVec_pairVec]
      refine ⟨hθ, hsum, fun i ↦ ?_⟩
      rw [expBlockCLM_packExpCoords]
      exact hexp i
    · dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, zero_apply] at hmem
      rw [pairVec_headCoord_tailVec s, hpack tl, mem_flatExpProdCone_iff, packExpCoords_zero,
        packExpCoords_one] at hmem
      refine ⟨headCoord tl, tailVec tl, hmem.1, hmem.2.1, fun i ↦ ?_⟩
      have hi := hmem.2.2 i
      rwa [expBlockCLM_packExpCoords] at hi

/-! ### 2. Root-determinant cone, dual cone, repaired EF, and symmetric-`Θ` counterexample -/

theorem continuous_det_rpow_inv (d : ℕ) :
    Continuous (fun w : EuclideanSpace ℝ (Fin (sdim d)) ↦
      (matSymm w).det ^ (1 / (d : ℝ))) :=
  (Continuous.matrix_det (matSymmCLM d).continuous).rpow_const fun _ ↦ Or.inr (by positivity)

/-- Root-determinant cone $\mathcal{K}_{\mathrm{rtdet}} = \{(u, w) \in \mathbb{R}^{1 +
\mathrm{sd}(d)} : \mathrm{mat}(w) \succeq 0,\, u \le \det(\mathrm{mat}(w))^{1/d}\}$
(`eq:rootdet`, for $d \ge 1$). -/
noncomputable def rootDetCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + sdim d))) where
  carrier := {z | (matSymm (tailVec z)).PosSemidef ∧
    headCoord z ≤ (matSymm (tailVec z)).det ^ (1 / (d : ℝ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have htail : matSymm (tailVec (a + b)) = matSymm (tailVec a) + matSymm (tailVec b) := by
      rw [tailVec_add]; exact (matSymmCLM d).map_add _ _
    have hh : headCoord (a + b) = headCoord a + headCoord b := rfl
    refine ⟨htail ▸ ha.1.add hb.1, ?_⟩
    rw [htail, hh]
    have hmink := ha.1.det_rpow_add_det_rpow_le hb.1
    rw [Fintype.card_fin, ← one_div] at hmink
    exact (add_le_add ha.2 hb.2).trans hmink
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h0 : matSymm (tailVec (0 : EuclideanSpace ℝ (Fin (1 + sdim d)))) = 0 := by
      rw [tailVec_zero]; exact (matSymmCLM d).map_zero
    refine ⟨h0 ▸ Matrix.PosSemidef.zero, ?_⟩
    rw [h0, Matrix.det_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))]
    rfl
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change (matSymm (tailVec ((c : ℝ) • a))).PosSemidef ∧
      headCoord ((c : ℝ) • a) ≤ (matSymm (tailVec ((c : ℝ) • a))).det ^ (1 / (d : ℝ))
    have ht : matSymm (tailVec ((c : ℝ) • a)) = (c : ℝ) • matSymm (tailVec a) := by
      rw [tailVec_smul]; exact (matSymmCLM d).map_smul _ _
    have hh : headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a := rfl
    refine ⟨ht ▸ ha.1.smul c.2, ?_⟩
    rw [ht, hh, Matrix.det_smul, Fintype.card_fin,
      Real.mul_rpow (pow_nonneg c.2 d) ha.1.det_nonneg,
      ← Real.rpow_natCast (c : ℝ) d, ← Real.rpow_mul c.2,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ha.2 c.2
  isClosed' := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + sdim d)) |
        (matSymm (tailVec z)).PosSemidef} :=
      (isClosed_setOfPred_posSemidef (n := Fin d)).preimage
        ((matSymmCLM d).continuous.comp (tailVecCLM (sdim d)).continuous)
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + sdim d)) |
        headCoord z ≤ (matSymm (tailVec z)).det ^ (1 / (d : ℝ))} :=
      isClosed_le (headCoordCLM (sdim d)).continuous
        ((continuous_det_rpow_inv d).comp (tailVecCLM (sdim d)).continuous)
    rw [show {z : EuclideanSpace ℝ (Fin (1 + sdim d)) | (matSymm (tailVec z)).PosSemidef ∧
        headCoord z ≤ (matSymm (tailVec z)).det ^ (1 / (d : ℝ))} =
      {z | (matSymm (tailVec z)).PosSemidef} ∩
        {z | headCoord z ≤ (matSymm (tailVec z)).det ^ (1 / (d : ℝ))} by ext; simp]
    exact h1.inter h2
lemma rootDetCone_def (d : ℕ) (hd : 0 < d) :
    (rootDetCone d hd : Set (EuclideanSpace ℝ (Fin (1 + sdim d)))) =
      {z | (matSymm (tailVec z)).PosSemidef ∧
        headCoord z ≤ (matSymm (tailVec z)).det ^ (1 / (d : ℝ))} := rfl

@[simp, grind =] lemma mem_rootDetCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (1 + sdim d))} :
    z ∈ rootDetCone d hd ↔
      (matSymm (tailVec z)).PosSemidef ∧
        headCoord z ≤ (matSymm (tailVec z)).det ^ (1 / (d : ℝ)) := .rfl
lemma pairVec_vecSymm_mem_rootDetCone_iff {d : ℕ} {hd : 0 < d} (u : ℝ)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) :
    pairVec u (vecSymm W) ∈ rootDetCone d hd ↔ W.PosSemidef ∧ u ≤ W.det ^ (1 / (d : ℝ)) := by
  simp [mem_rootDetCone_iff, matSymm_vecSymm hW]

/-- Dual root-determinant cone $\mathcal{K}_{\mathrm{rtdet}}^\ast = \{(u, w) \in
\mathbb{R}_{\le 0} \times \mathbb{R}^{\mathrm{sd}(d)} : \mathrm{mat}(w) \succeq 0,\,
u \ge -d \det(\mathrm{mat}(w))^{1/d}\}$ (for $d \ge 1$). -/
noncomputable def rootDetDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + sdim d))) where
  carrier := {z | headCoord z ≤ 0 ∧ (matSymm (tailVec z)).PosSemidef ∧
    -(d : ℝ) * (matSymm (tailVec z)).det ^ (1 / (d : ℝ)) ≤ headCoord z}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have htail : matSymm (tailVec (a + b)) = matSymm (tailVec a) + matSymm (tailVec b) := by
      rw [tailVec_add]; exact (matSymmCLM d).map_add _ _
    have hh : headCoord (a + b) = headCoord a + headCoord b := rfl
    refine ⟨add_nonpos ha.1 hb.1, htail ▸ ha.2.1.add hb.2.1, ?_⟩
    rw [htail, hh]
    have hmink := ha.2.1.det_rpow_add_det_rpow_le hb.2.1
    rw [Fintype.card_fin] at hmink
    have hmul := mul_le_mul_of_nonneg_left hmink (Nat.cast_nonneg d)
    rw [← one_div] at hmul
    linarith [ha.2.2, hb.2.2]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h0 : matSymm (tailVec (0 : EuclideanSpace ℝ (Fin (1 + sdim d)))) = 0 := by
      rw [tailVec_zero]; exact (matSymmCLM d).map_zero
    refine ⟨le_rfl, h0 ▸ Matrix.PosSemidef.zero, ?_⟩
    rw [h0, Matrix.det_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne'))]
    change -(d : ℝ) * 0 ≤ (0 : ℝ); norm_num
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change headCoord ((c : ℝ) • a) ≤ 0 ∧ (matSymm (tailVec ((c : ℝ) • a))).PosSemidef ∧
      -(d : ℝ) * (matSymm (tailVec ((c : ℝ) • a))).det ^ (1 / (d : ℝ)) ≤ headCoord ((c : ℝ) • a)
    have ht : matSymm (tailVec ((c : ℝ) • a)) = (c : ℝ) • matSymm (tailVec a) := by
      rw [tailVec_smul]; exact (matSymmCLM d).map_smul _ _
    have hh : headCoord ((c : ℝ) • a) = (c : ℝ) * headCoord a := rfl
    refine ⟨mul_nonpos_of_nonneg_of_nonpos c.2 ha.1, ht ▸ ha.2.1.smul c.2, ?_⟩
    rw [ht, hh, Matrix.det_smul, Fintype.card_fin,
      Real.mul_rpow (pow_nonneg c.2 d) ha.2.1.det_nonneg,
      ← Real.rpow_natCast (c : ℝ) d, ← Real.rpow_mul c.2,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left ha.2.2 c.2
    linarith
  isClosed' := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + sdim d)) | headCoord z ≤ 0} :=
      isClosed_le (headCoordCLM (sdim d)).continuous continuous_const
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + sdim d)) |
        (matSymm (tailVec z)).PosSemidef} :=
      (isClosed_setOfPred_posSemidef (n := Fin d)).preimage
        ((matSymmCLM d).continuous.comp (tailVecCLM (sdim d)).continuous)
    have h3 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + sdim d)) |
        -(d : ℝ) * (matSymm (tailVec z)).det ^ (1 / (d : ℝ)) ≤ headCoord z} :=
      isClosed_le (continuous_const.mul ((continuous_det_rpow_inv d).comp
        (tailVecCLM (sdim d)).continuous)) (headCoordCLM (sdim d)).continuous
    rw [show {z : EuclideanSpace ℝ (Fin (1 + sdim d)) | headCoord z ≤ 0 ∧
        (matSymm (tailVec z)).PosSemidef ∧
        -(d : ℝ) * (matSymm (tailVec z)).det ^ (1 / (d : ℝ)) ≤ headCoord z} =
      {z | headCoord z ≤ 0} ∩ ({z | (matSymm (tailVec z)).PosSemidef} ∩
        {z | -(d : ℝ) * (matSymm (tailVec z)).det ^ (1 / (d : ℝ)) ≤ headCoord z}) by
      ext; simp]
    exact h1.inter (h2.inter h3)
lemma rootDetDualCone_def (d : ℕ) (hd : 0 < d) :
    (rootDetDualCone d hd : Set (EuclideanSpace ℝ (Fin (1 + sdim d)))) =
      {z | headCoord z ≤ 0 ∧ (matSymm (tailVec z)).PosSemidef ∧
        -(d : ℝ) * (matSymm (tailVec z)).det ^ (1 / (d : ℝ)) ≤ headCoord z} := rfl

@[simp, grind =] lemma mem_rootDetDualCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (1 + sdim d))} :
    z ∈ rootDetDualCone d hd ↔
      headCoord z ≤ 0 ∧ (matSymm (tailVec z)).PosSemidef ∧
        -(d : ℝ) * (matSymm (tailVec z)).det ^ (1 / (d : ℝ)) ≤ headCoord z := .rfl

@[simp] theorem innerDual_rootDetCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (rootDetCone d hd : Set (EuclideanSpace ℝ (Fin (1 + sdim d)))) =
      rootDetDualCone d hd := by
  ext z
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_rootDetDualCone_iff]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let Z : Matrix (Fin d) (Fin d) ℝ := matSymm (tailVec z)
  have hZ_symm : Z.IsSymm := isSymm_matSymm _
  refine ⟨fun hz ↦ ?_, fun ⟨hz0, hZ_psd, hzg⟩ x hx ↦ ?_⟩
  · have hu : headCoord z ≤ 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have h0vec : vecSymm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
        rw [← vecSymmCLM_apply, map_zero]
      have hmem : pairVec (-1) (0 : EuclideanSpace ℝ (Fin (sdim d))) ∈ rootDetCone d hd := by
        rw [← h0vec, pairVec_vecSymm_mem_rootDetCone_iff (-1) Matrix.isSymm_zero]
        refine ⟨Matrix.PosSemidef.zero, ?_⟩
        rw [Matrix.det_zero, Real.zero_rpow (one_div_ne_zero hd_pos.ne')]
        norm_num
      have h0 := hz (x := pairVec (-1) 0) hmem
      rw [← pairVec_headCoord_tailVec z, inner_pairVec, inner_zero_left, add_zero] at h0
      linarith
    have hZ_psd : Z.PosSemidef := by
      have hmem_dual : tailVec z ∈ ProperCone.innerDual
          (psdVecCone d : Set (EuclideanSpace ℝ (Fin (sdim d)))) := by
        rw [ProperCone.mem_innerDual]
        intro w hw
        have hw' : pairVec 0 w ∈ rootDetCone d hd := by
          rw [mem_rootDetCone_iff, headCoord_pairVec, tailVec_pairVec]
          exact ⟨mem_psdVecCone_iff.mp hw, Real.rpow_nonneg (mem_psdVecCone_iff.mp hw).det_nonneg _⟩
        have h0 := hz (x := pairVec 0 w) hw'
        rw [← pairVec_headCoord_tailVec z, inner_pairVec, zero_mul, zero_add] at h0
        exact h0
      rw [innerDual_psdVecCone, mem_psdVecCone_iff] at hmem_dual
      exact hmem_dual
    refine ⟨hu, hZ_psd, ?_⟩
    by_cases hpos : Z.PosDef
    · have hinv : Z⁻¹.PosDef := hpos.inv
      have hinv_symm : Z⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hinv.1
      have hdet_pos : 0 < Z.det := hpos.det_pos
      have hmem : pairVec (Z.det ^ (-1 / (d : ℝ))) (vecSymm Z⁻¹) ∈ rootDetCone d hd := by
        rw [pairVec_vecSymm_mem_rootDetCone_iff _ hinv_symm]
        refine ⟨hinv.posSemidef, ?_⟩
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.inv_rpow hdet_pos.le,
          ← Real.rpow_neg hdet_pos.le, neg_div]
      have h0 := hz (x := pairVec (Z.det ^ (-1 / (d : ℝ))) (vecSymm Z⁻¹)) hmem
      rw [← pairVec_headCoord_tailVec z, ← vecSymm_matSymm (tailVec z), inner_pairVec,
        inner_vecSymm_eq_trace hinv_symm hZ_symm] at h0
      have htr : ((Z⁻¹)ᵀ * Z).trace = (d : ℝ) := by
        rw [hinv_symm.eq, Matrix.nonsing_inv_mul Z (isUnit_iff_ne_zero.mpr hdet_pos.ne'),
          Matrix.trace_one, Fintype.card_fin]
      rw [htr] at h0
      have hpow_pos : 0 < Z.det ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hdet_pos _
      have hinv_eq : Z.det ^ (-1 / (d : ℝ)) = (Z.det ^ (1 / (d : ℝ)))⁻¹ := by
        rw [neg_div, Real.rpow_neg hdet_pos.le]
      rw [hinv_eq] at h0
      have hmul := mul_le_mul_of_nonneg_right h0 hpow_pos.le
      have hcancel : ((Z.det ^ (1 / (d : ℝ)))⁻¹ * headCoord z + (d : ℝ)) *
          Z.det ^ (1 / (d : ℝ)) =
          headCoord z + (d : ℝ) * Z.det ^ (1 / (d : ℝ)) := by
        rw [add_mul, mul_assoc, mul_comm (headCoord z), ← mul_assoc,
          inv_mul_cancel₀ hpow_pos.ne', one_mul]
      rw [hcancel, zero_mul] at hmul
      linarith
    · have hdet0 : Z.det = 0 := by
        by_contra hne
        exact hpos (hZ_psd.posDef_iff_det_ne_zero.mpr hne)
      rw [hdet0, Real.zero_rpow (one_div_ne_zero hd_pos.ne'), mul_zero]
      by_contra hlt
      push Not at hlt
      let hH := hZ_psd.1
      let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
      let μ : Fin d → ℝ := hH.eigenvalues
      have hU_mul : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hU_mul' : Uᵀ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hH.eigenvectorUnitary
      have hspec : Z = U * Matrix.diagonal μ * Uᵀ := by
        simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
      have hdet_prod : Z.det = ∏ i : Fin d, μ i := by
        simpa [μ] using hH.det_eq_prod_eigenvalues
      rw [hdet0] at hdet_prod
      obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hdet_prod.symm
      let T : ℝ := ((|Z.trace| + 1) / (-headCoord z)) ^ d
      have hT_pos : 0 < T := pow_pos (div_pos (by positivity) (neg_pos.mpr hlt)) d
      let lam : Fin d → ℝ := fun i ↦ if i = i₀ then T else 1
      have hlam_pos : ∀ i : Fin d, 0 < lam i := fun i ↦ by
        dsimp [lam]; split_ifs <;> [exact hT_pos; exact zero_lt_one]
      let X : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal lam * Uᵀ
      have hX_symm : X.IsSymm := by
        rw [Matrix.IsSymm]
        simp only [X, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      have hX_psd : X.PosSemidef := by
        have hd_psd : (Matrix.diagonal lam).PosSemidef :=
          Matrix.PosSemidef.diagonal fun i ↦ (hlam_pos i).le
        have hmul := hd_psd.mul_mul_conjTranspose_same U
        simpa [X, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hmul
      have hX_det : X.det = T := by
        have hUdet : U.det * Uᵀ.det = 1 := by
          rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
        calc X.det = U.det * (Matrix.diagonal lam).det * Uᵀ.det := by
              simp only [X, Matrix.det_mul]
          _ = (U.det * Uᵀ.det) * ∏ i : Fin d, lam i := by
              rw [Matrix.det_diagonal]; ring
          _ = ∏ i : Fin d, lam i := by rw [hUdet, one_mul]
          _ = T := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              have h1 : (∏ j ∈ Finset.univ.erase i₀, lam j) = 1 := Finset.prod_eq_one fun j hj ↦ by
                dsimp [lam]
                split_ifs with heq
                · exact False.elim (Finset.ne_of_mem_erase hj heq)
                · rfl
              rw [h1, mul_one]; simp [lam]
      have hXZ_tr : (X * Z).trace = Z.trace := by
        have hmul : X * Z = U * Matrix.diagonal (fun i ↦ lam i * μ i) * Uᵀ := by
          calc X * Z = (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal μ * Uᵀ) := by
                rw [hspec]
            _ = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal μ) * Uᵀ := by
                simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal lam * Matrix.diagonal μ) * Uᵀ := by
                rw [hU_mul', Matrix.mul_one]
            _ = U * Matrix.diagonal (fun i ↦ lam i * μ i) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
        rw [hmul, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
        have hsum : (∑ i : Fin d, lam i * μ i) = ∑ i : Fin d, μ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [lam]; split_ifs with h
          · rw [h, hi₀, mul_zero]
          · exact one_mul _
        rw [hsum]
        simpa [μ] using hH.trace_eq_sum_eigenvalues.symm
      let u0 : ℝ := T ^ (1 / (d : ℝ))
      have hu0_eq : u0 = (|Z.trace| + 1) / (-headCoord z) := by
        dsimp [u0, T]
        rw [← Real.rpow_natCast ((|Z.trace| + 1) / (-headCoord z)) d,
          ← Real.rpow_mul (div_pos (by positivity) (neg_pos.mpr hlt)).le,
          mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      have hmem : pairVec u0 (vecSymm X) ∈ rootDetCone d hd := by
        rw [pairVec_vecSymm_mem_rootDetCone_iff u0 hX_symm]
        exact ⟨hX_psd, by rw [hX_det]⟩
      have h0 := hz (x := pairVec u0 (vecSymm X)) hmem
      rw [← pairVec_headCoord_tailVec z, ← vecSymm_matSymm (tailVec z), inner_pairVec,
        inner_vecSymm_eq_trace hX_symm hZ_symm, hX_symm.eq, hXZ_tr, hu0_eq] at h0
      have hmul : ((|Z.trace| + 1) / (-headCoord z)) * headCoord z = -(|Z.trace| + 1) := by
        have hne : headCoord z ≠ 0 := hlt.ne
        field_simp
      linarith [le_abs_self Z.trace]
  · obtain ⟨hx_psd, hxu⟩ := mem_rootDetCone_iff.mp hx
    let X : Matrix (Fin d) (Fin d) ℝ := matSymm (tailVec x)
    have hmix := hx_psd.det_mul_det_le_trace_mul_div_card_pow hZ_psd
    rw [Fintype.card_fin] at hmix
    have htr_nn : 0 ≤ (X * Z).trace := by
      have h := (innerDual_psdVecCone d).symm ▸ (mem_psdVecCone_iff.mpr hZ_psd)
      have hinner : 0 ≤ inner ℝ (tailVec x) (tailVec z) := h (mem_psdVecCone_iff.mpr hx_psd)
      rwa [← inner_matSymm_eq_trace] at hinner
    have hrpow := Real.rpow_le_rpow (mul_nonneg hx_psd.det_nonneg hZ_psd.det_nonneg) hmix
      (by positivity : 0 ≤ 1 / (d : ℝ))
    rw [Real.mul_rpow hx_psd.det_nonneg hZ_psd.det_nonneg,
      ← Real.rpow_natCast ((X * Z).trace / (d : ℝ)) d,
      ← Real.rpow_mul (div_nonneg htr_nn hd_pos.le),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
    have hprod_bound : (d : ℝ) * X.det ^ (1 / (d : ℝ)) * Z.det ^ (1 / (d : ℝ)) ≤ (X * Z).trace := by
      have hmul := mul_le_mul_of_nonneg_left hrpow hd_pos.le
      have hcancel : (d : ℝ) * ((X * Z).trace / (d : ℝ)) = (X * Z).trace := by
        field_simp [hd_pos.ne']
      linarith
    rw [← pairVec_headCoord_tailVec x, ← pairVec_headCoord_tailVec z, inner_pairVec,
      ← inner_matSymm_eq_trace]
    have h1 : X.det ^ (1 / (d : ℝ)) * headCoord z ≤ headCoord x * headCoord z :=
      mul_le_mul_of_nonpos_right hxu hz0
    have h2 : -(d : ℝ) * X.det ^ (1 / (d : ℝ)) * Z.det ^ (1 / (d : ℝ)) ≤
        X.det ^ (1 / (d : ℝ)) * headCoord z := by
      nlinarith [mul_le_mul_of_nonneg_left hzg (Real.rpow_nonneg hx_psd.det_nonneg (1 / (d : ℝ)))]
    linarith

@[simp] theorem innerDual_rootDetDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (rootDetDualCone d hd : Set (EuclideanSpace ℝ (Fin (1 + sdim d)))) =
      rootDetCone d hd := by
  rw [← innerDual_rootDetCone d hd, ProperCone.innerDual_innerDual]

theorem isSalient_rootDetCone (d : ℕ) (hd : 0 < d) : (rootDetCone d hd).IsSalient := by
  intro z hz hnz
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := mem_rootDetCone_iff.mp hz
  have h2 := mem_rootDetCone_iff.mp hnz
  have hh : headCoord (-z) = -headCoord z := rfl
  have hm : matSymm (tailVec (-z)) = -matSymm (tailVec z) := by
    rw [tailVec_neg]; exact (matSymmCLM d).map_neg _
  have hW0 : matSymm (tailVec z) = 0 := by
    have hmem : tailVec z ∈ psdVecCone d := mem_psdVecCone_iff.mpr h1.1
    have hnmem : -tailVec z ∈ psdVecCone d := by
      rw [mem_psdVecCone_iff, ← tailVec_neg, hm]; rw [hm] at h2; exact h2.1
    have h0 := (isRegular_psdVecCone d).isSalient hmem hnmem
    rw [h0]; exact (matSymmCLM d).map_zero
  have htw0 : tailVec z = 0 := by
    rw [← vecSymm_matSymm (tailVec z), hW0, ← vecSymmCLM_apply, map_zero]
  have hdet0 : (matSymm (tailVec z)).det = 0 := by
    rw [hW0, Matrix.det_zero]
  have hdetn0 : (matSymm (tailVec (-z))).det = 0 := by
    rw [hm, hW0, neg_zero, Matrix.det_zero]
  have hd_ne : (1 / (d : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  have hu1 : headCoord z ≤ 0 := by
    have := h1.2
    rwa [hdet0, Real.zero_rpow hd_ne] at this
  have hu2 : -headCoord z ≤ 0 := by
    have := h2.2
    rwa [hh, hdetn0, Real.zero_rpow hd_ne] at this
  have hu0 : headCoord z = 0 := by linarith
  rw [← pairVec_headCoord_tailVec z, hu0, htw0, pairVec_zero]

theorem isSolid_rootDetCone (d : ℕ) (hd : 0 < d) : (rootDetCone d hd).IsSolid := by
  refine ⟨pairVec 0 (vecSymm (1 : Matrix (Fin d) (Fin d) ℝ)), ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin (1 + sdim d))) :=
    {z | (matSymm (tailVec z)).PosDef ∧
      headCoord z < (matSymm (tailVec z)).det ^ (1 / (d : ℝ))}
  have hS_open : IsOpen S := by
    have ho1 : IsOpen {z : EuclideanSpace ℝ (Fin (1 + sdim d)) |
        (matSymm (tailVec z)).PosDef} := by
      let f : EuclideanSpace ℝ (Fin (1 + sdim d)) → Matrix.SymmFrobenius (Fin d) :=
        fun z ↦ (symmFrobeniusEquiv d).symm (tailVecCLM (sdim d) z)
      have hpre : {z : EuclideanSpace ℝ (Fin (1 + sdim d)) | (matSymm (tailVec z)).PosDef} =
          f ⁻¹' interior (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) := by
        ext z
        change (matSymm (tailVec z)).PosDef ↔
          (symmFrobeniusEquiv d).symm (tailVec z) ∈
            interior (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))
        rw [ProperCone.mem_interior_psdCone_iff]
        rfl
      rw [hpre]
      exact isOpen_interior.preimage
        ((symmFrobeniusEquiv d).symm.continuous.comp (tailVecCLM (sdim d)).continuous)
    have ho2 : IsOpen {z : EuclideanSpace ℝ (Fin (1 + sdim d)) |
        headCoord z < (matSymm (tailVec z)).det ^ (1 / (d : ℝ))} :=
      isOpen_lt (headCoordCLM (sdim d)).continuous
        ((continuous_det_rpow_inv d).comp (tailVecCLM (sdim d)).continuous)
    rw [show S = {z | (matSymm (tailVec z)).PosDef} ∩
        {z | headCoord z < (matSymm (tailVec z)).det ^ (1 / (d : ℝ))} by ext; simp [S]]
    exact ho1.inter ho2
  have hS_sub : S ⊆ rootDetCone d hd := fun z hz ↦
    mem_rootDetCone_iff.mpr ⟨hz.1.posSemidef, hz.2.le⟩
  refine interior_maximal hS_sub hS_open ⟨?_, ?_⟩
  · simp [matSymm_vecSymm Matrix.isSymm_one, Matrix.PosDef.one]
  · simp [headCoord_pairVec, tailVec_pairVec, matSymm_vecSymm Matrix.isSymm_one]

theorem isRegular_rootDetCone (d : ℕ) (hd : 0 < d) : (rootDetCone d hd).IsRegular :=
  ⟨isSalient_rootDetCone d hd, isSolid_rootDetCone d hd⟩

theorem isRegular_rootDetDualCone (d : ℕ) (hd : 0 < d) : (rootDetDualCone d hd).IsRegular := by
  rw [← innerDual_rootDetCone d hd, ProperCone.isRegular_innerDual_iff]
  exact isRegular_rootDetCone d hd

/-- Extracts a lower-triangular matrix from `θ ∈ ℝ^{sd(d)}` by keeping entries with `j ≤ i`
from `matSymm θ` and zeroing entries with `i < j`. -/
noncomputable def lowerTriOfVec {d : ℕ} (θ : EuclideanSpace ℝ (Fin (sdim d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then matSymm θ i j else 0
lemma isLowerTriangular_lowerTriOfVec {d : ℕ} (θ : EuclideanSpace ℝ (Fin (sdim d))) :
    (lowerTriOfVec θ).IsLowerTriangular := fun i j hij ↦ by
  dsimp [lowerTriOfVec]
  split_ifs with h
  · exact False.elim ((not_le.mpr hij) h)
  · rfl

@[simp] lemma lowerTriOfVec_diag {d : ℕ} (θ : EuclideanSpace ℝ (Fin (sdim d))) (i : Fin d) :
    lowerTriOfVec θ i i = matSymm θ i i := by
  simp [lowerTriOfVec]

/-- Continuous linear map extracting a lower-triangular matrix `lowerTriOfVec θ` from
`θ : EuclideanSpace ℝ (Fin (sdim d))`. -/
noncomputable def lowerTriOfVecCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (sdim d)) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := lowerTriOfVec
      map_add' := fun x y ↦ by
        ext i j
        have hm := congrFun (congrFun ((matSymmCLM d).map_add x y) i) j
        change (if j ≤ i then matSymm (x + y) i j else 0) =
          (if j ≤ i then matSymm x i j else 0) + (if j ≤ i then matSymm y i j else 0)
        split_ifs
        · exact hm
        · ring
      map_smul' := fun c x ↦ by
        ext i j
        have hm := congrFun (congrFun ((matSymmCLM d).map_smul c x) i) j
        change (if j ≤ i then matSymm (c • x) i j else 0) =
          c * (if j ≤ i then matSymm x i j else 0)
        split_ifs
        · exact hm
        · ring }
lemma exists_vecSymm_lowerTriOfVec_eq {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L.IsLowerTriangular) :
    ∃ θ : EuclideanSpace ℝ (Fin (sdim d)), lowerTriOfVec θ = L := by
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if j ≤ i then L i j else L j i
  have hS : S.IsSymm := by
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · split_ifs <;> first | exact False.elim (lt_irrefl _ (hij.trans_le ‹_›)) | rfl |
        exact absurd hij.le ‹_›
    · simp
    · split_ifs <;> first | exact False.elim (lt_irrefl _ (hji.trans_le ‹_›)) | rfl |
        exact absurd hji.le ‹_›
  refine ⟨vecSymm S, ?_⟩
  ext i j
  simp only [lowerTriOfVec, Matrix.of_apply, matSymm_vecSymm hS]
  split_ifs with hji
  · simp [S, hji]
  · exact (hL (not_le.mp hji)).symm

/-- **Repaired** extended formulation `eq:cones:rootdet` (with lower-triangular `Θ`) for
`rootDetCone d hd`. -/
theorem pairVec_mem_rootDetCone_iff_exists_lowerTriangular {d : ℕ} (hd : 0 < d) (u : ℝ)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm) :
    pairVec u (vecSymm W) ∈ rootDetCone d hd ↔
      ∃ Θ : Matrix (Fin d) (Fin d) ℝ, Θ.IsLowerTriangular ∧
        pairVec u (WithLp.toLp 2 (Matrix.diag Θ)) ∈ geomMeanCone d hd ∧
        (Matrix.fromBlocks W Θ Θᵀ (Matrix.diagonal (Matrix.diag Θ))).PosSemidef := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [pairVec_vecSymm_mem_rootDetCone_iff u hW]
  refine ⟨fun ⟨hW_psd, hu⟩ ↦ ?_, fun ⟨Θ, hΘ_tri, hgeom, hblk⟩ ↦ ?_⟩
  · obtain ⟨L, hL_tri, hL_diag, rfl⟩ := hW_psd.exists_isLowerTriangular_mul_transpose_self
    let Θ : Matrix (Fin d) (Fin d) ℝ := L * Matrix.diagonal (Matrix.diag L)
    refine ⟨Θ, ?_, ?_, ?_⟩
    · intro i j hij
      simp [Θ, Matrix.mul_apply, Matrix.diagonal_apply, hL_tri hij]
    · rw [pairVec_mem_geomMeanCone_iff]
      have hdiag : ∀ i : Fin d, Θ.diag i = L i i ^ 2 := fun i ↦ by
        simp [Θ, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, sq]
      refine ⟨fun i ↦ by change 0 ≤ Θ.diag i; rw [hdiag i]; exact sq_nonneg _, ?_⟩
      have hprod_eq : (∏ i : Fin d, Θ.diag i) = (L * Lᵀ).det := by
        have hLdet : L.det = ∏ i : Fin d, L i i := Matrix.det_of_isLowerTriangular L hL_tri
        simp only [hdiag, Matrix.det_mul, Matrix.det_transpose, hLdet, ← sq, Finset.prod_pow]
      change u ≤ (∏ i : Fin d, Θ.diag i) ^ (1 / (d : ℝ))
      rwa [hprod_eq]
    · have hblk_symm : (Matrix.fromBlocks (L * Lᵀ) Θ Θᵀ
          (Matrix.diagonal (Matrix.diag Θ))).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
          Matrix.diagonal_transpose, Matrix.transpose_transpose]
        have hLL : (L * Lᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
        rw [hLL.eq]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hblk_symm, fun xy ↦ ?_⟩
      let x : Fin d → ℝ := xy ∘ Sum.inl
      let y : Fin d → ℝ := xy ∘ Sum.inr
      have hxy : xy = Sum.elim x y := (Sum.elim_comp_inl_inr xy).symm
      rw [hxy, star_trivial, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      let DL : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Matrix.diag L)
      let v : Fin d → ℝ := Lᵀ *ᵥ x + DL *ᵥ y
      have hv_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
      have hdiag_L : ∀ i : Fin d, Θ.diag i = L i i ^ 2 := fun i ↦ by
        simp [Θ, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, sq]
      have hDΘ : DL * DL = Matrix.diagonal (Matrix.diag Θ) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i; rw [hdiag_L i, sq]; rfl
      have h1 : x ⬝ᵥ ((L * Lᵀ) *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h2 : x ⬝ᵥ (Θ *ᵥ y) = (Lᵀ *ᵥ x) ⬝ᵥ (DL *ᵥ y) := by
        rw [show Θ = L * DL from rfl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      have h3 : y ⬝ᵥ (Θᵀ *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (DL *ᵥ y) := by
        rw [show Θᵀ = DL * Lᵀ by rw [Matrix.transpose_mul L DL, Matrix.diagonal_transpose],
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hDL : DLᵀ = DL := Matrix.diagonal_transpose _
        rw [hDL, dotProduct_comm]
      have h4 : y ⬝ᵥ (Matrix.diagonal (Matrix.diag Θ) *ᵥ y) = (DL *ᵥ y) ⬝ᵥ (DL *ᵥ y) := by
        rw [← hDΘ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.diagonal_transpose]
      have heq : x ⬝ᵥ ((L * Lᵀ) *ᵥ x + Θ *ᵥ y) +
          y ⬝ᵥ (Θᵀ *ᵥ x + Matrix.diagonal (Matrix.diag Θ) *ᵥ y) = v ⬝ᵥ v := by
        rw [dotProduct_add, dotProduct_add, h1, h2, h3, h4]
        change _ = (Lᵀ *ᵥ x + DL *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ x + DL *ᵥ y)
        rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (DL *ᵥ y) (Lᵀ *ᵥ x)]
      change 0 ≤ x ⬝ᵥ ((L * Lᵀ) *ᵥ x + Θ *ᵥ y) +
        y ⬝ᵥ (Θᵀ *ᵥ x + Matrix.diagonal (Matrix.diag Θ) *ᵥ y)
      rwa [heq]
  · have hW_psd : W.PosSemidef := by simpa using hblk.toBlocks₁₁
    rw [pairVec_mem_geomMeanCone_iff] at hgeom
    obtain ⟨hdiag_nn, hu_le⟩ := hgeom
    refine ⟨hW_psd, ?_⟩
    by_cases hpos : ∀ i : Fin d, 0 < Θ.diag i
    · let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Matrix.diag Θ)
      have hD_pos : D.PosDef := Matrix.PosDef.diagonal hpos
      let _ := hD_pos.isUnit.invertible
      have hschur : (W - Θ * D⁻¹ * Θᵀ).PosSemidef := by
        have hblk' : (Matrix.fromBlocks W Θ Θᴴ D).PosSemidef := by
          simpa [D, Matrix.conjTranspose_eq_transpose_of_trivial] using hblk
        exact (Matrix.PosDef.fromBlocks₂₂ W Θ hD_pos).mp hblk'
      have hG_psd : (Θ * D⁻¹ * Θᵀ).PosSemidef := by
        have hDinv : D⁻¹.PosSemidef := hD_pos.inv.posSemidef
        simpa [Matrix.mul_assoc] using hDinv.mul_mul_conjTranspose_same Θ
      have hle_W : Θ * D⁻¹ * Θᵀ ≤ W := Matrix.le_iff.mpr (by simpa using hschur)
      have hdet_le : (Θ * D⁻¹ * Θᵀ).det ≤ W.det := hG_psd.det_le_det hle_W
      have hΘ_det : Θ.det = ∏ i : Fin d, Θ.diag i := Matrix.det_of_isLowerTriangular Θ hΘ_tri
      have hD_det : D.det = ∏ i : Fin d, Θ.diag i := Matrix.det_diagonal
      have hprod_pos : 0 < ∏ i : Fin d, Θ.diag i := Finset.prod_pos fun i _ ↦ hpos i
      have hG_det : (Θ * D⁻¹ * Θᵀ).det = ∏ i : Fin d, Θ.diag i := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose,
          Ring.inverse_eq_inv, hΘ_det, hD_det]
        field_simp [hprod_pos.ne']
      rw [hG_det] at hdet_le
      have hrpow := Real.rpow_le_rpow hprod_pos.le hdet_le (by positivity : 0 ≤ 1 / (d : ℝ))
      exact hu_le.trans (by simpa using hrpow)
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hi₀_eq : Θ.diag i₀ = 0 := le_antisymm hi₀ (hdiag_nn i₀)
      have hprod0 : (∏ i : Fin d,
          (WithLp.toLp 2 (Matrix.diag Θ) : EuclideanSpace ℝ (Fin d)) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_eq
      rw [hprod0, Real.zero_rpow (one_div_ne_zero hd_pos.ne')] at hu_le
      exact hu_le.trans (Real.rpow_nonneg hW_psd.det_nonneg _)

/-- Flattened target cone `geomMeanCone d hd × psdVecCone (d + d)`. -/
noncomputable def geomMeanPsdProdCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin ((1 + d) + sdim (d + d)))) :=
  ((geomMeanCone d hd).prodLp (psdVecCone (d + d))).comap
    (splitAddEquiv (1 + d) (sdim (d + d))).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma mem_geomMeanPsdProdCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin ((1 + d) + sdim (d + d)))} :
    z ∈ geomMeanPsdProdCone d hd ↔
      leftVec z ∈ geomMeanCone d hd ∧ rightVec z ∈ psdVecCone (d + d) := by
  rw [geomMeanPsdProdCone, ProperCone.mem_comap]
  change (splitAddEquiv (1 + d) (sdim (d + d))).symm z ∈
      (geomMeanCone d hd).prodLp (psdVecCone (d + d)) ↔ _
  rw [ProperCone.mem_prodLp_iff]; rfl

/-- Linear map embedding the cone variable `z = (u, w)` into the flattened `geomMeanCone × psd`
extended formulation space for `rootDetConeEF`. -/
noncomputable def rootDetHsFun {d : ℕ} (z : EuclideanSpace ℝ (Fin (1 + sdim d))) :
    EuclideanSpace ℝ (Fin ((1 + d) + sdim (d + d))) :=
  appendVec (pairVec (headCoord z) 0)
    (vecSymm (blockMatrixFromParts (matSymm (tailVec z)) 0 0))
lemma rootDetHsFun_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (1 + sdim d))) :
    rootDetHsFun (x + y) = rootDetHsFun x + rootDetHsFun y := by
  have hm : matSymm (tailVec (x + y)) = matSymm (tailVec x) + matSymm (tailVec y) := by
    rw [tailVec_add]; exact (matSymmCLM d).map_add _ _
  have hb := blockMatrixFromParts_add (matSymm (tailVec x)) (matSymm (tailVec y))
    (0 : Matrix (Fin d) (Fin d) ℝ) 0 0 0
  have hp : pairVec (headCoord x + headCoord y) (0 : EuclideanSpace ℝ (Fin d)) =
      pairVec (headCoord x) 0 + pairVec (headCoord y) 0 := by rw [← pairVec_add, zero_add]
  simp only [rootDetHsFun, hm, add_zero] at *; rw [hb, show headCoord (x + y) = headCoord x +
    headCoord y from rfl, hp, ← vecSymmCLM_apply, map_add, vecSymmCLM_apply, vecSymmCLM_apply,
    appendVec_add]
lemma rootDetHsFun_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (1 + sdim d))) :
    rootDetHsFun (c • x) = c • rootDetHsFun x := by
  have hm : matSymm (tailVec (c • x)) = c • matSymm (tailVec x) := by
    rw [tailVec_smul]; exact (matSymmCLM d).map_smul _ _
  have hb := blockMatrixFromParts_smul c (matSymm (tailVec x)) (0 : Matrix (Fin d) (Fin d) ℝ) 0
  have hp : pairVec (c * headCoord x) (0 : EuclideanSpace ℝ (Fin d)) =
      c • pairVec (headCoord x) 0 := by rw [← pairVec_smul, smul_zero]
  simp only [rootDetHsFun, hm, smul_zero] at *; rw [hb, show headCoord (c • x) = c * headCoord x
    from rfl, hp, ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply, appendVec_smul]

/-- Linear map embedding the auxiliary variable `θ` (encoding lower-triangular `Θ`) into the
flattened `geomMeanCone × psd` extended formulation space for `rootDetConeEF`. -/
noncomputable def rootDetHuFun {d : ℕ} (θ : EuclideanSpace ℝ (Fin (sdim d))) :
    EuclideanSpace ℝ (Fin ((1 + d) + sdim (d + d))) :=
  appendVec (pairVec 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec θ))))
    (vecSymm (blockMatrixFromParts 0 (lowerTriOfVec θ)
      (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ)))))
lemma rootDetHuFun_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (sdim d))) :
    rootDetHuFun (x + y) = rootDetHuFun x + rootDetHuFun y := by
  have hlt : lowerTriOfVec (x + y) = lowerTriOfVec x + lowerTriOfVec y :=
    (lowerTriOfVecCLM d).map_add x y
  have hdiag : (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x + lowerTriOfVec y)) :
      EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x)) +
      WithLp.toLp 2 (Matrix.diag (lowerTriOfVec y)) := by ext i; simp [Matrix.diag_apply]
  have hDiag : Matrix.diagonal (Matrix.diag (lowerTriOfVec x + lowerTriOfVec y)) =
      Matrix.diagonal (Matrix.diag (lowerTriOfVec x)) +
        Matrix.diagonal (Matrix.diag (lowerTriOfVec y)) := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.add_apply]
    split_ifs <;> simp
  have hb := blockMatrixFromParts_add (0 : Matrix (Fin d) (Fin d) ℝ) 0 (lowerTriOfVec x)
    (lowerTriOfVec y) (Matrix.diagonal (Matrix.diag (lowerTriOfVec x)))
    (Matrix.diagonal (Matrix.diag (lowerTriOfVec y)))
  have hp : pairVec 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x)) +
        WithLp.toLp 2 (Matrix.diag (lowerTriOfVec y))) =
      pairVec 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x))) +
        pairVec 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec y))) := by rw [← pairVec_add, zero_add]
  simp only [rootDetHuFun, hlt, hdiag, hDiag, zero_add] at *; rw [hb, hp, ← vecSymmCLM_apply,
    map_add, vecSymmCLM_apply, vecSymmCLM_apply, appendVec_add]
lemma rootDetHuFun_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (sdim d))) :
    rootDetHuFun (c • x) = c • rootDetHuFun x := by
  have hlt : lowerTriOfVec (c • x) = c • lowerTriOfVec x := (lowerTriOfVecCLM d).map_smul c x
  have hdiag : (WithLp.toLp 2 (Matrix.diag (c • lowerTriOfVec x)) : EuclideanSpace ℝ (Fin d)) =
      c • WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x)) := by ext i; simp [Matrix.diag_apply]
  have hDiag : Matrix.diagonal (Matrix.diag (c • lowerTriOfVec x)) =
      c • Matrix.diagonal (Matrix.diag (lowerTriOfVec x)) := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hb := blockMatrixFromParts_smul c (0 : Matrix (Fin d) (Fin d) ℝ) (lowerTriOfVec x)
    (Matrix.diagonal (Matrix.diag (lowerTriOfVec x)))
  have hp : pairVec 0 (c • WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x))) =
      c • pairVec 0 (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec x))) := by
    rw [← pairVec_smul, mul_zero]
  simp only [rootDetHuFun, hlt, hdiag, hDiag, smul_zero] at *; rw [hb, hp, ← vecSymmCLM_apply,
    map_smul, vecSymmCLM_apply, appendVec_smul]

/-- **Repaired** `ExtendedFormulation` (`eq:cones:rootdet`) for `rootDetCone d hd`. -/
noncomputable def rootDetConeEF (d : ℕ) (hd : 0 < d) :
    ExtendedFormulation (rootDetCone d hd) (sdim d) 0 ((1 + d) + sdim (d + d)) where
  C := 0
  D := 0
  H₀ := 0
  Hs := LinearMap.toContinuousLinearMap
    { toFun := rootDetHsFun, map_add' := rootDetHsFun_add, map_smul' := rootDetHsFun_smul }
  Hu := LinearMap.toContinuousLinearMap
    { toFun := rootDetHuFun, map_add' := rootDetHuFun_add, map_smul' := rootDetHuFun_smul }
  KBar := geomMeanPsdProdCone d hd
  equiv_iff z := by
    have hsum : ∀ θ : EuclideanSpace ℝ (Fin (sdim d)),
        (0 : EuclideanSpace ℝ (Fin ((1 + d) + sdim (d + d)))) +
          rootDetHsFun z + rootDetHuFun θ =
          appendVec (pairVec (headCoord z) (WithLp.toLp 2 (Matrix.diag (lowerTriOfVec θ))))
            (vecSymm (blockMatrixFromParts (matSymm (tailVec z)) (lowerTriOfVec θ)
              (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ))))) := fun θ ↦ by
      have hb : blockMatrixFromParts (matSymm (tailVec z)) (0 : Matrix (Fin d) (Fin d) ℝ) 0 +
          blockMatrixFromParts 0 (lowerTriOfVec θ)
            (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ))) =
          blockMatrixFromParts (matSymm (tailVec z)) (lowerTriOfVec θ)
            (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ))) := by
        rw [← blockMatrixFromParts_add, add_zero, zero_add, zero_add]
      rw [zero_add, rootDetHsFun, rootDetHuFun, ← appendVec_add, ← pairVec_add, add_zero, zero_add]
      simp_rw [← vecSymmCLM_apply]
      rw [← map_add, hb]
    have hsym : ∀ θ : EuclideanSpace ℝ (Fin (sdim d)),
        (blockMatrixFromParts (matSymm (tailVec z)) (lowerTriOfVec θ)
          (Matrix.diagonal (Matrix.diag (lowerTriOfVec θ)))).IsSymm := fun θ ↦
      isSymm_blockMatrixFromParts (isSymm_matSymm _) (Matrix.diagonal_transpose _)
    have hz_eq : z = pairVec (headCoord z) (vecSymm (matSymm (tailVec z))) := by
      rw [vecSymm_matSymm, pairVec_headCoord_tailVec]
    conv_lhs => rw [hz_eq]
    rw [pairVec_mem_rootDetCone_iff_exists_lowerTriangular hd _ (isSymm_matSymm _)]
    refine ⟨fun ⟨Θ, hΘ_tri, hgeom, hpsd⟩ ↦ ?_, fun ⟨θ, _, hmem⟩ ↦ ?_⟩
    · obtain ⟨θ, rfl⟩ := exists_vecSymm_lowerTriOfVec_eq hΘ_tri
      refine ⟨θ, by simp, ?_⟩
      change (0 : EuclideanSpace ℝ (Fin ((1 + d) + sdim (d + d)))) +
        rootDetHsFun z + rootDetHuFun θ ∈ geomMeanPsdProdCone d hd
      rw [hsum θ, mem_geomMeanPsdProdCone_iff, leftVec_appendVec, rightVec_appendVec,
        vecSymm_mem_psdVecCone_iff (hsym θ), posSemidef_blockMatrixFromParts_iff]
      exact ⟨hgeom, hpsd⟩
    · change (0 : EuclideanSpace ℝ (Fin ((1 + d) + sdim (d + d)))) +
        rootDetHsFun z + rootDetHuFun θ ∈ geomMeanPsdProdCone d hd at hmem
      rw [hsum θ, mem_geomMeanPsdProdCone_iff, leftVec_appendVec, rightVec_appendVec,
        vecSymm_mem_psdVecCone_iff (hsym θ), posSemidef_blockMatrixFromParts_iff] at hmem
      exact ⟨lowerTriOfVec θ, isLowerTriangular_lowerTriOfVec θ, hmem.1, hmem.2⟩

/-- Explicit $2 \times 2$ counterexample demonstrating that `sections/cones.tex`
 fails when $\Theta = \mathrm{mat}(\theta)$ is constrained to be
symmetric rather than lower triangular. -/
theorem not_rootDetCone_symmEF_d_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![(17 : ℝ) / 8, 2; 2, 17 / 8]
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    W.IsSymm ∧ W.PosDef ∧ Θ.IsSymm ∧
      pairVec 1 (WithLp.toLp 2 (Matrix.diag Θ)) ∈ geomMeanCone 2 (by decide) ∧
      (Matrix.fromBlocks W Θ Θᵀ (Matrix.diagonal (Matrix.diag Θ))).PosSemidef ∧
      pairVec 1 (vecSymm W) ∉ rootDetCone 2 (by decide) := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![(17 : ℝ) / 8, 2; 2, 17 / 8]
  let Θ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  have hW_symm : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W]
  have hΘ_symm : Θ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Θ]
  have hW_pd : W.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr hW_symm, fun x hx ↦ ?_⟩
    rw [star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hsq : x 0 * (17 / 8 * x 0 + 2 * x 1) + x 1 * (2 * x 0 + 17 / 8 * x 1) =
        17 / 8 * (x 0 + 16 / 17 * x 1) ^ 2 + 33 / 136 * x 1 ^ 2 := by ring
    rw [hsq]; rcases hnz with h0 | h1
    · rcases eq_or_ne (x 1) 0 with h1z | h1nz
      · have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        rw [h1z]; nlinarith
      · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hgeom : pairVec 1 (WithLp.toLp 2 (Matrix.diag Θ)) ∈ geomMeanCone 2 (by decide) := by
    rw [pairVec_mem_geomMeanCone_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [Θ, Matrix.diag_apply], ?_⟩
    simp [Fin.prod_univ_two, Θ, Matrix.diag_apply]
  have hblk : (Matrix.fromBlocks W Θ Θᵀ (Matrix.diagonal (Matrix.diag Θ))).PosSemidef := by
    have hsym : (Matrix.fromBlocks W Θ Θᵀ (Matrix.diagonal (Matrix.diag Θ))).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
        Matrix.diagonal_transpose, Matrix.transpose_transpose, hW_symm.eq]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun xy ↦ ?_⟩
    let x : Fin 2 → ℝ := xy ∘ Sum.inl
    let y : Fin 2 → ℝ := xy ∘ Sum.inr
    rw [show xy = Sum.elim x y from (Sum.elim_comp_inl_inr xy).symm, star_trivial,
      Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hsq : (∑ i : Fin 2, x i * (W *ᵥ x + Θ *ᵥ y) i) +
        (∑ i : Fin 2, y i * (Θᵀ *ᵥ x + Matrix.diagonal (Matrix.diag Θ) *ᵥ y) i) =
        (x 0 + x 1 + y 0) ^ 2 + (x 0 + x 1 + y 1) ^ 2 + 1 / 8 * x 0 ^ 2 + 1 / 8 * x 1 ^ 2 := by
      simp only [Fin.sum_univ_two, Pi.add_apply, Matrix.mulVec, dotProduct, W, Θ,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
    rw [hsq]; positivity
  have hnot : pairVec 1 (vecSymm W) ∉ rootDetCone 2 (by decide) := by
    rw [pairVec_vecSymm_mem_rootDetCone_iff 1 hW_symm, not_and]
    intro _
    have hdet : W.det = 33 / 64 := by simp [Matrix.det_fin_two, W]; norm_num
    rw [hdet, not_le]; norm_num; rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨hW_symm, hW_pd, hΘ_symm, hgeom, hblk, hnot⟩

end Papers.arxiv_2005_01136
