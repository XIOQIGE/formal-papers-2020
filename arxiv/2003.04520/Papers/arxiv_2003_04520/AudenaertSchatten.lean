module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2003_04520.PartialTraceTranspose

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Audenaert's Schatten Norm Inequality for Partial Traces

Unconditional proof under standard Lean axioms of Audenaert's Schatten $q$-norm inequality (`1 ≤ q`)
for bipartite positive semidefinite matrices (`arXiv:2003.04520v2`, `main.tex`, lines 716–726;
K.M.R. Audenaert, *J. Math. Phys.* 48 (2007), 083507), via the classical marginal `ℓ_q` bound,
product-eigenbasis pinching, and Schur–Horn convexity, with sharpness (`0 < q < 1`) and witnesses.

## Main declarations

* `audenaert_marginal_lp_le`, `schattenNorm_eq_rpow_sum_eigenvalues`,
  `audenaert_schattenNorm_partialTrace_le`, `pptCounterexample_schattenNorm`,
  `not_audenaert_schattenNorm_of_lt_one`, `pptCounterexample_audenaert_strict_of_one_lt`,
  `audenaertWitnessTwo`, `audenaertWitnessTwo_strict`.

## Source correspondence

`main.tex`, ,  (lines 716–726).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2003_04520

open Matrix
open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Classical marginal `ℓ_q` inequality -/

private lemma exists_dual_lp_weights {α : Type*} [Fintype α] {z : α → ℝ} (hz : ∀ a, 0 ≤ z a)
    {q r : ℝ} (hq1 : 1 < q) (hr : r = q / (q - 1)) :
    ∃ u : α → ℝ, (∀ a, 0 ≤ u a ∧ u a ≤ 1) ∧
      (∑ a, u a * z a = (∑ a, z a ^ q) ^ (1 / q)) ∧ ∑ a, u a ^ r ≤ 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq1; have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hr0 : 0 < r := hr ▸ div_pos hq0 hqm1; set S : ℝ := ∑ a, z a ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (hz a) q
  set Z : ℝ := S ^ (1 / q)
  rcases eq_or_lt_of_le hS0 with hSz | hS_pos
  · exact ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      by simp [Z, ← hSz, Real.zero_rpow (inv_pos.mpr hq0).ne'], by simp [Real.zero_rpow hr0.ne']⟩
  · have hZ_pos : 0 < Z := Real.rpow_pos_of_pos hS_pos (1 / q)
    have hZ_pow : Z ^ q = S := by
      simp only [Z, ← Real.rpow_mul hS0, one_div_mul_cancel hq0.ne', Real.rpow_one]
    refine ⟨fun a ↦ (z a / Z) ^ (q - 1),
      fun a ↦ ⟨Real.rpow_nonneg (div_nonneg (hz a) hZ_pos.le) _, ?_⟩, ?_, ?_⟩
    · exact Real.rpow_le_one (div_nonneg (hz a) hZ_pos.le) ((div_le_one hZ_pos).mpr
        ((Real.rpow_le_rpow_iff (hz a) hZ_pos.le hq0).mp (hZ_pow ▸
          Finset.single_le_sum (fun b _ ↦ Real.rpow_nonneg (hz b) q) (Finset.mem_univ a)))) hqm1.le
    · simp_rw [show ∀ a, (z a / Z) ^ (q - 1) * z a = z a ^ q / Z ^ (q - 1) from fun a ↦ by
        rcases eq_or_lt_of_le (hz a) with h0 | hpos
        · simp [← h0, Real.zero_rpow hqm1.ne', Real.zero_rpow hq0.ne']
        · rw [Real.div_rpow hpos.le hZ_pos.le, div_mul_eq_mul_div, ← Real.rpow_add_one hpos.ne',
            sub_add_cancel], ← Finset.sum_div]
      change S / Z ^ (q - 1) = Z
      rw [← hZ_pow, ← Real.rpow_sub hZ_pos, sub_sub_cancel, Real.rpow_one]
    · simp_rw [show ∀ a, ((z a / Z) ^ (q - 1)) ^ r = z a ^ q / Z ^ q from fun a ↦ by
        rw [← Real.rpow_mul (div_nonneg (hz a) hZ_pos.le), hr, mul_div_cancel₀ q hqm1.ne',
          Real.div_rpow (hz a) hZ_pos.le], ← Finset.sum_div]
      change S / Z ^ q ≤ 1; rw [hZ_pow, div_self hS_pos.ne']

/-- Classical marginal `ℓ_q` inequality for nonnegative bipartite arrays (`1 ≤ q`). -/
theorem audenaert_marginal_lp_le {m n : Type*} [Fintype m] [Fintype n]
    {p : m → n → ℝ} (hp : ∀ i j, 0 ≤ p i j) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i, (∑ j, p i j) ^ q) ^ (1 / q) + (∑ j, (∑ i, p i j) ^ q) ^ (1 / q) ≤
      (∑ i, ∑ j, p i j) + (∑ i, ∑ j, p i j ^ q) ^ (1 / q) := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp only [div_self one_ne_zero, Real.rpow_one]; rw [Finset.sum_comm (f := fun j i ↦ p i j)]
  · have hq0 : 0 < q := zero_lt_one.trans hq1; set r : ℝ := q / (q - 1)
    have hr0 : 0 < r := div_pos hq0 (sub_pos.mpr hq1)
    have hconj : q.HolderConjugate r := (Real.holderConjugate_iff_eq_conjExponent hq1).mpr rfl
    set x : m → ℝ := fun i ↦ ∑ j, p i j; set y : n → ℝ := fun j ↦ ∑ i, p i j
    obtain ⟨u, hu01, hux, hur⟩ :=
      exists_dual_lp_weights (fun i ↦ Finset.sum_nonneg fun j _ ↦ hp i j) hq1 rfl
    obtain ⟨v, hv01, hvy, hvr⟩ :=
      exists_dual_lp_weights (fun j ↦ Finset.sum_nonneg fun i _ ↦ hp i j) hq1 rfl
    have hlin : (∑ i, x i ^ q) ^ (1 / q) + (∑ j, y j ^ q) ^ (1 / q) ≤
        (∑ i, ∑ j, p i j) + ∑ i, ∑ j, p i j * (u i * v j) := by
      have h1 : (∑ i, u i * x i) = ∑ i, ∑ j, p i j * u i := Finset.sum_congr rfl fun i _ ↦ by
        simp only [x, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h2 : (∑ j, v j * y j) = ∑ i, ∑ j, p i j * v j := by
        rw [show (∑ j, v j * y j) = ∑ j, ∑ i, p i j * v j from Finset.sum_congr rfl fun j _ ↦ by
          simp only [y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
          Finset.sum_comm]
      rw [← hux, ← hvy, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      linarith [mul_le_mul_of_nonneg_left (show u i + v j ≤ 1 + u i * v j by
        nlinarith [(hu01 i).2, (hv01 j).2]) (hp i j)]
    have hhold : ∑ i, ∑ j, p i j * (u i * v j) ≤ (∑ i, ∑ j, p i j ^ q) ^ (1 / q) := by
      have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ (α := m × n))
        (f := fun w : m × n ↦ p w.1 w.2) (g := fun w : m × n ↦ u w.1 * v w.2) hconj
        (fun w _ ↦ hp w.1 w.2) (fun w _ ↦ mul_nonneg (hu01 w.1).1 (hv01 w.2).1)
      simp only [Fintype.sum_prod_type] at hh
      have hprod_r : ∑ i : m, ∑ j : n, (u i * v j) ^ r ≤ 1 := by
        rw [show (∑ i : m, ∑ j : n, (u i * v j) ^ r) = (∑ i : m, u i ^ r) * ∑ j : n, v j ^ r by
          rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
            fun j _ ↦ Real.mul_rpow (hu01 i).1 (hv01 j).1]
        exact (mul_le_mul hur hvr (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hv01 j).1 r)
          zero_le_one).trans_eq (one_mul 1)
      exact hh.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          Real.rpow_nonneg (mul_nonneg (hu01 i).1 (hv01 j).1) r) hprod_r (one_div_pos.mpr hr0).le)
        (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          Real.rpow_nonneg (hp i j) q) _)).trans_eq (mul_one _))
    dsimp only [x, y] at hlin; linarith

/-! ### 2. Eigenvalue formula, product eigenbasis pinching, and Audenaert's inequality -/

/-- For any positive semidefinite matrix `M`, `M.schattenNorm q = (∑ i, λ_i(M) ^ q) ^ (1 / q)`. -/
theorem schattenNorm_eq_rpow_sum_eigenvalues {𝕜 k : Type*} [RCLike 𝕜] [Fintype k]
    [DecidableEq k] {M : Matrix k k 𝕜} (hM : M.PosSemidef) (q : ℝ) :
    M.schattenNorm q = (∑ i : k, hM.isHermitian.eigenvalues i ^ q) ^ (1 / q) := by
  rw [schattenNorm_def]; congr 1
  refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card k))) _ _ fun r ↦
    ?_
  rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq,
    singularValues_toEuclideanLin_of_posSemidef hM]

private lemma sum_eigenvalues_eq_re_trace {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.IsHermitian) : ∑ i : k, hM.eigenvalues i = M.trace.re := by
  have htr := congrArg RCLike.re hM.trace_eq_sum_eigenvalues; simp [map_sum] at htr
  simpa using htr.symm

private noncomputable def prodVec {m n : Type*} (u : EuclideanSpace ℂ m)
    (v : EuclideanSpace ℂ n) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 fun x : m × n ↦ u.ofLp x.1 * v.ofLp x.2

@[simp] private lemma prodVec_ofLp {m n : Type*} (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n)
    (x : m × n) : (prodVec u v).ofLp x = u.ofLp x.1 * v.ofLp x.2 := rfl

private lemma norm_prodVec_eq_one {m n : Type*} [Fintype m] [Fintype n]
    {u : EuclideanSpace ℂ m} {v : EuclideanSpace ℂ n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖prodVec u v‖ = 1 := by
  have h : ⟪prodVec u v, prodVec u v⟫_ℂ = ⟪u, u⟫_ℂ * ⟪v, v⟫_ℂ := by
    simp only [PiLp.inner_apply, prodVec_ofLp, RCLike.inner_apply, map_mul]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    hu, hv] at h
  nlinarith [norm_nonneg (prodVec u v), (by exact_mod_cast (show (‖prodVec u v‖ : ℂ) ^ 2 = 1 by
    simpa using h) : ‖prodVec u v‖ ^ 2 = 1)]

private lemma sum_orthonormalBasis_coord_mul_star {k : Type*} [Fintype k] [DecidableEq k]
    (b : OrthonormalBasis k ℂ (EuclideanSpace ℂ k)) (x₁ x₂ : k) :
    ∑ r : k, (b r).ofLp x₂ * star ((b r).ofLp x₁) = if x₁ = x₂ then 1 else 0 := by
  let e (x : k) : EuclideanSpace ℂ k := WithLp.toLp 2 (Pi.single x (1 : ℂ))
  have hl (r : k) : ⟪e x₂, b r⟫_ℂ = (b r).ofLp x₂ := by
    simp [e, PiLp.inner_apply, RCLike.inner_apply]
  have hr (r : k) : ⟪b r, e x₁⟫_ℂ = star ((b r).ofLp x₁) := by
    simp [e, PiLp.inner_apply, RCLike.inner_apply]
  have hsing : ⟪e x₂, e x₁⟫_ℂ = if x₁ = x₂ then 1 else 0 := by
    simp [e, PiLp.inner_apply, RCLike.inner_apply, eq_comm]
  simpa only [hl, hr, hsing] using b.sum_inner_mul_inner (e x₂) (e x₁)

private lemma re_inner_toEuclideanLin_eq_re_dotProduct {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℂ) (x : EuclideanSpace ℂ k) :
    RCLike.re ⟪M.toEuclideanLin x, x⟫_ℂ = (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re := by
  have hsymm : RCLike.re ⟪M.toEuclideanLin x, x⟫_ℂ = RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ := by
    rw [← inner_conj_symm x (M.toEuclideanLin x), RCLike.conj_re]
  rw [hsymm, RCLike.re_eq_complex_re]; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, toEuclideanLin, toLpLin_apply,
    Pi.star_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_quad_prodVec_right {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix (m × n) (m × n) ℂ) (u : EuclideanSpace ℂ m)
    (bL : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    (∑ j : n, star (prodVec u (bL j)).ofLp ⬝ᵥ (A *ᵥ (prodVec u (bL j)).ofLp)) =
      star u.ofLp ⬝ᵥ (A.partialTraceRight *ᵥ u.ofLp) := by
  classical
  have hexp (j : n) : star (prodVec u (bL j)).ofLp ⬝ᵥ (A *ᵥ (prodVec u (bL j)).ofLp) =
      ∑ a₁ : m, ∑ b₁ : n, ∑ a₂ : m, ∑ b₂ : n,
        (star (u.ofLp a₁) * A (a₁, b₁) (a₂, b₂) * u.ofLp a₂) *
          ((bL j).ofLp b₂ * star ((bL j).ofLp b₁)) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, prodVec_ofLp, star_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b₂ _ ↦ by ring
  calc (∑ j : n, star (prodVec u (bL j)).ofLp ⬝ᵥ (A *ᵥ (prodVec u (bL j)).ofLp))
      = ∑ a₁ : m, ∑ b₁ : n, ∑ a₂ : m, star (u.ofLp a₁) * A (a₁, b₁) (a₂, b₁) * u.ofLp a₂ := by
        simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_orthonormalBasis_coord_mul_star bL b₁]
        simp
    _ = star u.ofLp ⬝ᵥ (A.partialTraceRight *ᵥ u.ofLp) := by
        simp only [dotProduct, mulVec, partialTraceRight_apply, Pi.star_apply]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b₁ _ ↦ by ring

private lemma re_eigenvector_quad_eq_eigenvalue {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.IsHermitian) (i : k) :
    (star (hM.eigenvectorBasis i).ofLp ⬝ᵥ (M *ᵥ (hM.eigenvectorBasis i).ofLp)).re =
      hM.eigenvalues i := by
  have hdot : star (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
    rw [← show ⟪hM.eigenvectorBasis i, hM.eigenvectorBasis i⟫_ℂ = 1 by
      rw [inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.orthonormal.1 i]; norm_num]
    simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hM.mulVec_eigenvectorBasis i, show (hM.eigenvalues i) • (hM.eigenvectorBasis i).ofLp =
      (hM.eigenvalues i : ℂ) • (hM.eigenvectorBasis i).ofLp by ext x; simp [Complex.real_smul],
    dotProduct_smul, hdot, smul_eq_mul, mul_one, Complex.ofReal_re]

private lemma sum_sq_norm_inner_prodVec {m n : Type*} [Fintype m] [Fintype n]
    (bR : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (bL : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (z : EuclideanSpace ℂ (m × n)) :
    (∑ i : m, ∑ j : n, ‖⟪z, prodVec (bR i) (bL j)⟫_ℂ‖ ^ 2) = ‖z‖ ^ 2 := by
  let zSlice (b : n) : EuclideanSpace ℂ m := WithLp.toLp 2 fun a : m ↦ z.ofLp (a, b)
  let zProj (i : m) : EuclideanSpace ℂ n := WithLp.toLp 2 fun b : n ↦ ⟪bR i, zSlice b⟫_ℂ
  have hinner (i : m) (j : n) : ‖⟪z, prodVec (bR i) (bL j)⟫_ℂ‖ = ‖⟪bL j, zProj i⟫_ℂ‖ := by
    rw [norm_inner_symm]; congr 1
    simp only [PiLp.inner_apply, prodVec_ofLp, zProj, zSlice, RCLike.inner_apply, map_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hinner, bL.sum_sq_norm_inner_right,
    show ∀ i, ‖zProj i‖ ^ 2 = ∑ b : n, ‖⟪bR i, zSlice b⟫_ℂ‖ ^ 2 from fun i ↦ by
      simp [EuclideanSpace.norm_sq_eq, zProj]]
  rw [Finset.sum_comm]; simp_rw [bR.sum_sq_norm_inner_right,
    show ∀ b, ‖zSlice b‖ ^ 2 = ∑ a : m, ‖z.ofLp (a, b)‖ ^ 2 from fun b ↦ by
      simp [EuclideanSpace.norm_sq_eq, zSlice]]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type fun x : m × n ↦ ‖z.ofLp x‖ ^ 2).symm.trans
    (EuclideanSpace.norm_sq_eq z).symm

/-- Audenaert's Schatten $q$-norm inequality for partial traces: for any bipartite positive
semidefinite matrix `A : Matrix (m × n) (m × n) ℂ` and `1 ≤ q`,
`A.partialTraceLeft.schattenNorm q + A.partialTraceRight.schattenNorm q ≤
A.trace.re + A.schattenNorm q`. -/
theorem audenaert_schattenNorm_partialTrace_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) {q : ℝ}
    (hq : 1 ≤ q) :
    A.partialTraceLeft.schattenNorm q + A.partialTraceRight.schattenNorm q ≤
      A.trace.re + A.schattenNorm q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let hR := hA.partialTraceRight; let hL := hA.partialTraceLeft
  let bR := hR.isHermitian.eigenvectorBasis; let bL := hL.isHermitian.eigenvectorBasis
  let p : m → n → ℝ := fun i j ↦
    RCLike.re ⟪A.toEuclideanLin (prodVec (bR i) (bL j)), prodVec (bR i) (bL j)⟫_ℂ
  have hp_nonneg (i : m) (j : n) : 0 ≤ p i j := by
    dsimp only [p]; rw [re_inner_toEuclideanLin_eq_re_dotProduct]; exact hA.re_dotProduct_nonneg _
  have hmarg_R (i : m) : ∑ j : n, p i j = hR.isHermitian.eigenvalues i := by
    dsimp only [p]; simp_rw [re_inner_toEuclideanLin_eq_re_dotProduct, ← Complex.re_sum,
      sum_quad_prodVec_right A (bR i) bL]; exact re_eigenvector_quad_eq_eigenvalue hR.isHermitian i
  have hmarg_L (j : n) : ∑ i : m, p i j = hL.isHermitian.eigenvalues j := by
    dsimp only [p]
    have hswap (i : m) :
        star (prodVec (bR i) (bL j)).ofLp ⬝ᵥ (A *ᵥ (prodVec (bR i) (bL j)).ofLp) =
          star (prodVec (bL j) (bR i)).ofLp ⬝ᵥ ((blockSwap A) *ᵥ (prodVec (bL j) (bR i)).ofLp) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, prodVec_ofLp,
        blockSwap_apply, Prod.swap_prod_mk]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦
        Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [mul_comm ((bL j).ofLp b₁)]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [re_inner_toEuclideanLin_eq_re_dotProduct, hswap, ← Complex.re_sum,
      sum_quad_prodVec_right (blockSwap A) (bL j) bR,
      ← partialTraceLeft_eq_partialTraceRight_blockSwap]
    exact re_eigenvector_quad_eq_eigenvalue hL.isHermitian j
  have htot : ∑ i : m, hR.isHermitian.eigenvalues i = A.trace.re := by
    rw [sum_eigenvalues_eq_re_trace hR.isHermitian, trace_partialTraceRight]
  have hpinch : ∑ i : m, ∑ j : n, p i j ^ q ≤ ∑ k : m × n, hA.isHermitian.eigenvalues k ^ q := by
    let bA := hA.isHermitian.eigenvectorBasis
    have hp_conv (i : m) (j : n) : p i j ^ q ≤ ∑ k : m × n,
        ‖⟪bA k, prodVec (bR i) (bL j)⟫_ℂ‖ ^ 2 * (hA.isHermitian.eigenvalues k ^ q) := by
      let w := prodVec (bR i) (bL j)
      have hw : ‖w‖ = 1 := norm_prodVec_eq_one (bR.orthonormal.1 i) (bL.orthonormal.1 j)
      have hp_spec : p i j = ∑ k : m × n, ‖⟪bA k, w⟫_ℂ‖ ^ 2 * hA.isHermitian.eigenvalues k := by
        have hcfc := re_inner_toEuclideanLin_cfc_eq_sum hA.isHermitian (fun t : ℝ ↦ t) w
        rw [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint] at hcfc
        exact hcfc.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      simpa only [smul_eq_mul, ← hp_spec] using
        (convexOn_rpow hq).map_sum_le (t := Finset.univ)
          (w := fun k : m × n ↦ ‖⟪bA k, w⟫_ℂ‖ ^ 2) (p := hA.isHermitian.eigenvalues)
          (fun _ _ ↦ sq_nonneg _) (by rw [bA.sum_sq_norm_inner_right w, hw, one_pow])
          (fun k _ ↦ hA.eigenvalues_nonneg k)
    calc ∑ i : m, ∑ j : n, p i j ^ q
        ≤ ∑ i : m, ∑ j : n, ∑ k : m × n,
            ‖⟪bA k, prodVec (bR i) (bL j)⟫_ℂ‖ ^ 2 * (hA.isHermitian.eigenvalues k ^ q) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp_conv i j
      _ = ∑ k : m × n, (∑ i : m, ∑ j : n, ‖⟪bA k, prodVec (bR i) (bL j)⟫_ℂ‖ ^ 2) *
            (hA.isHermitian.eigenvalues k ^ q) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [← Finset.sum_mul]
      _ = ∑ k : m × n, hA.isHermitian.eigenvalues k ^ q := Finset.sum_congr rfl fun k _ ↦ by
          rw [sum_sq_norm_inner_prodVec bR bL (bA k), bA.orthonormal.1 k, one_pow, one_mul]
  have hpinch_rpow : (∑ i : m, ∑ j : n, p i j ^ q) ^ (1 / q) ≤ A.schattenNorm q := by
    rw [schattenNorm_eq_rpow_sum_eigenvalues hA q]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hp_nonneg i j) q)
      hpinch (one_div_pos.mpr hq0).le
  have hmarg := audenaert_marginal_lp_le hp_nonneg hq; simp_rw [hmarg_R, hmarg_L] at hmarg
  rw [← schattenNorm_eq_rpow_sum_eigenvalues hR q,
    ← schattenNorm_eq_rpow_sum_eigenvalues hL q, htot] at hmarg; linarith

/-! ### 3. Sharpness for `0 < q < 1` and strict witnesses for `1 < q` and `q = 2` -/

private lemma pptCounterexample_partialTraces_and_trace :
    pptCounterexample.partialTraceLeft = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      pptCounterexample.partialTraceRight = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      pptCounterexample.trace.re = 2 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [partialTraceLeft_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [partialTraceRight_apply], ?_⟩
  simp only [trace, diag_apply, pptCounterexample_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- For every `0 < q`, `pptCounterexample.schattenNorm q = 2` (singular values `2, 0, 0, 0`). -/
theorem pptCounterexample_schattenNorm {q : ℝ} (hq : 0 < q) :
    pptCounterexample.schattenNorm q = 2 := by
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℝ) • pptCounterexample
  have hP : P.PosSemidef := posSemidef_pptCounterexample.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hP_idem : P * P = P := by
    ext ⟨i, l⟩ ⟨j, k⟩; fin_cases i <;> fin_cases l <;> fin_cases j <;> fin_cases k <;>
      norm_num [P, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul]
  have heig_rpow (r : Fin 2 × Fin 2) :
      hP.isHermitian.eigenvalues r ^ q = hP.isHermitian.eigenvalues r := by
    let μ := hP.isHermitian.eigenvalues r; let v := (hP.isHermitian.eigenvectorBasis r).ofLp
    have hv_mv : P *ᵥ v = μ • v := hP.isHermitian.mulVec_eigenvectorBasis r
    have hv_sq : (P * P) *ᵥ v = (μ * μ) • v := by
      rw [← Matrix.mulVec_mulVec, hv_mv, mulVec_smul, hv_mv, smul_smul]
    rw [hP_idem, hv_mv] at hv_sq
    have hv_ne : v ≠ 0 := fun h ↦ by
      have hv_norm := hP.isHermitian.eigenvectorBasis.orthonormal.1 r
      rw [(WithLp.ofLp_injective 2 h : hP.isHermitian.eigenvectorBasis r = 0), norm_zero] at hv_norm
      norm_num at hv_norm
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne; have hx_eq := congrFun hv_sq x
    simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul] at hx_eq
    have hsub : (((μ * μ - μ : ℝ) : ℂ)) * v x = 0 := by push_cast; linear_combination -hx_eq
    rcases mul_eq_zero.mp hsub with h0 | hvx
    · rcases mul_eq_zero.mp (show μ * (μ - 1) = 0 by linarith [Complex.ofReal_eq_zero.mp h0])
        with hμ0 | hμ1
      · change μ ^ q = μ; rw [hμ0, Real.zero_rpow hq.ne']
      · change μ ^ q = μ; rw [show μ = 1 by linarith, Real.one_rpow]
    · exact absurd hvx hx
  have hP_norm : P.schattenNorm q = 1 := by
    rw [schattenNorm_eq_rpow_sum_eigenvalues hP q]; simp_rw [heig_rpow]
    rw [sum_eigenvalues_eq_re_trace hP.isHermitian]
    simp only [P, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, pptCounterexample_partialTraces_and_trace.2.2]
    norm_num
  rw [show pptCounterexample = (2 : ℂ) • P by ext ⟨i, l⟩ ⟨j, k⟩; simp [P, Complex.real_smul],
    schattenNorm_smul hq, hP_norm]; norm_num

/-- Sharpness of `1 ≤ q` in Audenaert's inequality: for `0 < q < 1`, `pptCounterexample` strictly
reverses the bound (`4 < 2 * 2 ^ (1 / q)`). -/
theorem not_audenaert_schattenNorm_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    pptCounterexample.trace.re + pptCounterexample.schattenNorm q <
      pptCounterexample.partialTraceLeft.schattenNorm q +
        pptCounterexample.partialTraceRight.schattenNorm q := by
  obtain ⟨htrL, htrR, htr⟩ := pptCounterexample_partialTraces_and_trace
  rw [htrL, htrR, htr, pptCounterexample_schattenNorm hq0, schattenNorm_one_fin_two q]
  have hgt : (2 : ℝ) < (2 : ℝ) ^ (1 / q) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (one_lt_one_div hq0 hq1)
  linarith

/-- On `pptCounterexample`, Audenaert's inequality is strict for every `1 < q`. -/
theorem pptCounterexample_audenaert_strict_of_one_lt {q : ℝ} (hq1 : 1 < q) :
    pptCounterexample.partialTraceLeft.schattenNorm q +
      pptCounterexample.partialTraceRight.schattenNorm q <
      pptCounterexample.trace.re + pptCounterexample.schattenNorm q := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  obtain ⟨htrL, htrR, htr⟩ := pptCounterexample_partialTraces_and_trace
  rw [htrL, htrR, htr, pptCounterexample_schattenNorm hq0, schattenNorm_one_fin_two q]
  have hlt : (2 : ℝ) ^ (1 / q) < 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ((div_lt_one hq0).mpr hq1)
  linarith

/-- Non-diagonal complex `Fin 2 × Fin 2` positive-definite witness `diag(1, 2, 1, 1) + v v*`
with `v = (1, i, 1, 1)` for strict Audenaert inequality at `q = 2` (`2 √45 < 9 + √33`). -/
def audenaertWitnessTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then Complex.I else 1
  diagonal (fun p ↦ if p = (0, 1) then 2 else 1) + vecMulVec v (star v)
/-- Definitional expansion of `audenaertWitnessTwo`. -/
theorem audenaertWitnessTwo_def : audenaertWitnessTwo =
    diagonal (fun p : Fin 2 × Fin 2 ↦ if p = (0, 1) then (2 : ℂ) else 1) +
      vecMulVec (fun p ↦ if p = (0, 1) then Complex.I else 1)
        (star fun p ↦ if p = (0, 1) then Complex.I else 1) := by rfl
@[simp, grind =] theorem audenaertWitnessTwo_apply (p q : Fin 2 × Fin 2) :
    audenaertWitnessTwo p q = diagonal (fun r ↦ if r = (0, 1) then (2 : ℂ) else 1) p q +
      (if p = (0, 1) then Complex.I else 1) * star (if q = (0, 1) then Complex.I else 1) := by rfl

/-- Strict verification of Audenaert's Schatten-`2` inequality on `audenaertWitnessTwo`. -/
theorem audenaertWitnessTwo_strict :
    let A := audenaertWitnessTwo
    A.PosDef ∧ A (0, 0) (0, 1) ≠ 0 ∧ A ≠ Aᵀ ∧ A.partialTraceLeft ≠ A.partialTraceRight ∧
      A.partialTraceLeft.schattenNorm 2 + A.partialTraceRight.schattenNorm 2 <
        A.trace.re + A.schattenNorm 2 := by
  dsimp only; let A := audenaertWitnessTwo
  have hpd : A.PosDef := by
    rw [show A = _ from audenaertWitnessTwo_def]
    exact (PosDef.diagonal fun ⟨i, l⟩ ↦ by fin_cases i <;> fin_cases l <;> norm_num).add_posSemidef
      (posSemidef_vecMulVec_self_star _)
  have hnt : A ≠ Aᵀ := fun h ↦ by
    have h01 := congrArg Complex.im (congrFun (congrFun h (0, 0)) (0, 1)); simp [A] at h01
    norm_num at h01
  have hneq_tr : A.partialTraceLeft ≠ A.partialTraceRight := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [A, partialTraceLeft_apply, partialTraceRight_apply, Fin.sum_univ_two] at h00
  have hL : A.partialTraceLeft.schattenNorm 2 < 7 := by
    nlinarith [schattenNorm_nonneg 2 A.partialTraceLeft,
      (show A.partialTraceLeft.schattenNorm 2 ^ 2 = 45 by
        rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
        norm_num [A, trace, Matrix.mul_apply, conjTranspose_apply, partialTraceLeft_apply,
          Fin.sum_univ_two])]
  have hR : A.partialTraceRight.schattenNorm 2 < 7 := by
    nlinarith [schattenNorm_nonneg 2 A.partialTraceRight,
      (show A.partialTraceRight.schattenNorm 2 ^ 2 = 45 by
        rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
        norm_num [A, trace, Matrix.mul_apply, conjTranspose_apply, partialTraceRight_apply,
          Fin.sum_univ_two])]
  have hA5 : 5 < A.schattenNorm 2 := by
    nlinarith [schattenNorm_nonneg 2 A, (show A.schattenNorm 2 ^ 2 = 33 by
      rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
      norm_num [A, trace, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two])]
  have htr : A.trace.re = 9 := by norm_num [A, trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ⟨hpd, by simp, hnt, hneq_tr, by linarith⟩

end Papers.arxiv_2003_04520
