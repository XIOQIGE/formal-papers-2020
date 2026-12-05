module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin
   Sheu, "On Separation of level sets for a pair of quadratic functions", arXiv:2012.10308,
   https://arxiv.org/abs/2012.10308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10308.LevelSetTopology

/-!
# Reduction to Hyperplane Separation

Formalizes Theorem , Remark 2.4, and supporting quadratic
ray/polynomial helpers from Section 2 of H.-Q. Nguyen, Y.-C. Chu, and R.-L. Sheu,
"On Separation of level sets for a pair of quadratic functions" (`arXiv:2012.10308`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_10308.quad_nonneg_of_forall_gt`,
  `Papers.arxiv_2012_10308.quad_nonneg_of_forall_real`,
  `Papers.arxiv_2012_10308.linear_eq_zero_of_forall_gt`: polynomial sign-positivity lemmas.
- `Papers.arxiv_2012_10308.inhomogQuad_linear_expansion`,
  `Papers.arxiv_2012_10308.inhomogQuad_ray_expansion`: affine and ray expansions for
  `Matrix.inhomogQuad`.
- `Papers.arxiv_2012_10308.sum_ite_lt_one`,
  `Papers.arxiv_2012_10308.canonicalForm1_single_i0_eq_zero`,
  `Papers.arxiv_2012_10308.canonicalForm1_add_tail_eq_zero`: evaluation helpers on
  `canonicalForm1`.
- `Papers.arxiv_2012_10308.separation_reduce_linear`: Theorem
   — `{g = 0}` separates `{f = 0}` iff `B = λ • A` and
  `{-λ f + g = 0}` separates `{f = 0}`.
- `Papers.arxiv_2012_10308.neg_smul_add_eq_affine_of_eq_smul`: Remark 2.4 — when `B = λ • A`,
  `-λ f + g` simplifies to an affine quadratic function.

## Source correspondence

- `Sep-level_20210105.tex` (`arXiv:2012.10308`):
  - Theorem  (lines 433–531): `separation_reduce_linear`.
  - Remark 2.4 (lines 533–535): `neg_smul_add_eq_affine_of_eq_smul`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2012_10308

section AlgebraicHelpers

private lemma dotProduct_mulVec_comm_symm {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (x y : n → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

private lemma eq_zero_of_isSymm_forall_dotProduct_mulVec_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (h : ∀ x : n → ℝ, x ⬝ᵥ M *ᵥ x = 0) : M = 0 := by
  classical
  by_contra hne
  have h1 : IsNonConstantQuad M (0 : n → ℝ) := (isNonConstantQuad_iff M 0).mpr (Or.inl hne)
  obtain ⟨x, y, hxy⟩ := (isNonConstantQuad_iff_exists_ne hM 0 0).mp h1
  simp only [Matrix.inhomogQuad_apply, h x, h y, zero_dotProduct, mul_zero] at hxy
  exact hxy rfl

/-- If `a₂ t² + a₁ t + a₀ > 0` for all `t > 1`, then `a₂ ≥ 0`. -/
lemma quad_nonneg_of_forall_gt {a₂ a₁ a₀ : ℝ}
    (h : ∀ t : ℝ, 1 < t → 0 < a₂ * t ^ 2 + a₁ * t + a₀) : 0 ≤ a₂ := by
  by_contra! ha₂
  let R : ℝ := max 2 ((|a₁| + |a₀| + 1) / (-a₂))
  have hR1 : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR2 : 2 ≤ R := le_max_left _ _
  have h1 : |a₁| + |a₀| + 1 ≤ -a₂ * R := by
    simpa [mul_comm] using (div_le_iff₀ (neg_pos.mpr ha₂)).mp (le_max_right 2 _)
  have h2 : (|a₁| + |a₀| + 1) * R ≤ -a₂ * R ^ 2 := by nlinarith
  have h3 : a₁ * R + a₀ ≤ |a₁| * R + |a₀| * R := by
    have ha1 : a₁ * R ≤ |a₁| * R := mul_le_mul_of_nonneg_right (le_abs_self a₁) (by linarith)
    have ha0 : |a₀| ≤ |a₀| * R := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith [le_abs_self a₀]
  have hlt := h R hR1
  nlinarith

/-- If `a₂ t² + a₁ t + a₀ ≥ 0` for all `t : ℝ`, then `a₂ ≥ 0`. -/
lemma quad_nonneg_of_forall_real {a₂ a₁ a₀ : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a₂ * t ^ 2 + a₁ * t + a₀) : 0 ≤ a₂ := by
  by_contra! ha₂
  have hneg : 0 < -a₂ := neg_pos.mpr ha₂
  refine absurd (quad_nonneg_of_forall_gt (a₂ := a₂) (a₁ := a₁) (a₀ := a₀ + 1)
    fun t _ ↦ by linarith [h t]) (not_le.mpr ha₂)

private lemma coeff_nonneg_of_forall_sqrt_gt {A B : ℝ}
    (h : ∀ t : ℝ, 1 < t → 0 < A * Real.sqrt (t ^ 2 - 1) + B) : 0 ≤ A := by
  by_contra! hA
  let R : ℝ := (|B| + 1) / (-A)
  have hRpos : 0 < R := div_pos (by positivity) (neg_pos.mpr hA)
  let t : ℝ := Real.sqrt (R ^ 2 + 1)
  have ht1 : 1 < t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_pos_of_pos hRpos])
  have hsq : Real.sqrt (t ^ 2 - 1) = R := by
    have htsq : t ^ 2 = R ^ 2 + 1 := Real.sq_sqrt (by positivity)
    rw [htsq, add_sub_cancel_right, Real.sqrt_sq hRpos.le]
  have hlt := h t ht1
  rw [hsq] at hlt
  have hAR : A * R = -(|B| + 1) := by
    dsimp [R]
    field_simp [hA.ne]
  linarith [le_abs_self B]

/-- If `a₁ t + a₀ > 0` for all `t : ℝ`, then `a₁ = 0`. -/
lemma linear_eq_zero_of_forall_gt {a₁ a₀ : ℝ}
    (h : ∀ t : ℝ, 0 < a₁ * t + a₀) : a₁ = 0 := by
  by_contra hne
  have ht1 := h ((-a₀ - 1) / a₁)
  have hval : a₁ * ((-a₀ - 1) / a₁) + a₀ = -1 := by field_simp [hne]; ring
  linarith

/-- Linear expansion of `Matrix.inhomogQuad A a a₀ (d + x₀)` around `x₀`. -/
lemma inhomogQuad_linear_expansion {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (a : n → ℝ) (a₀ : ℝ) (x₀ d : n → ℝ) :
    Matrix.inhomogQuad A a a₀ (d + x₀) =
      d ⬝ᵥ A *ᵥ d + 2 * ((A *ᵥ x₀ + a) ⬝ᵥ d) + Matrix.inhomogQuad A a a₀ x₀ := by
  simp only [Matrix.inhomogQuad_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    dotProduct_mulVec_comm_symm hA x₀ d, dotProduct_comm (A *ᵥ x₀) d, dotProduct_comm a d]
  ring

/-- Ray expansion of `Matrix.inhomogQuad A a a₀ (x₀ + t • d)` as a quadratic polynomial in `t`. -/
lemma inhomogQuad_ray_expansion {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (a : n → ℝ) (a₀ : ℝ) (x₀ d : n → ℝ) (t : ℝ) :
    Matrix.inhomogQuad A a a₀ (x₀ + t • d) =
      (d ⬝ᵥ A *ᵥ d) * t ^ 2 + 2 * ((A *ᵥ x₀ + a) ⬝ᵥ d) * t + Matrix.inhomogQuad A a a₀ x₀ := by
  rw [add_comm x₀ (t • d), inhomogQuad_linear_expansion hA a a₀ x₀ (t • d), Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_smul, smul_eq_mul]
  ring

private lemma quad_polar_from_symm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {L : (n → ℝ) ≃ₗ[ℝ] (n → ℝ)} {w : n → ℝ}
    (hL : ∀ i : n, (L (Pi.single i 1)) ⬝ᵥ M *ᵥ (L (Pi.single i 1)) = w i)
    (hoff : ∀ i j : n, i ≠ j → (L (Pi.single i 1)) ⬝ᵥ M *ᵥ (L (Pi.single j 1)) = 0)
    (y : n → ℝ) :
    L y ⬝ᵥ M *ᵥ L y = ∑ i : n, w i * y i ^ 2 := by
  have hy : y = ∑ i : n, y i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc L y ⬝ᵥ M *ᵥ L y
      = (∑ i : n, y i • L (Pi.single i 1)) ⬝ᵥ
          ∑ j : n, y j • (M *ᵥ L (Pi.single j 1)) := by
          nth_rw 1 [hy]; nth_rw 2 [hy]
          simp [map_sum, map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    _ = ∑ i : n, ∑ j : n, (y i * y j) * (L (Pi.single i 1) ⬝ᵥ M *ᵥ L (Pi.single j 1)) := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul, mul_assoc]
    _ = ∑ i : n, w i * y i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i
            (fun j _ hji ↦ by rw [hoff i j hji.symm, mul_zero])
            (fun hi ↦ absurd (Finset.mem_univ i) hi), hL i]
          ring

/-- Coordinate-`0` projection of `∑ i : Fin n, if (i : ℕ) < 1 then g i else 0`. -/
lemma sum_ite_lt_one {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    (∑ i : Fin n, if (i : ℕ) < 1 then g i else 0) = g ⟨0, hn⟩ := by
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < 1 := fun hlt ↦ hi (Fin.ext (by change (i : ℕ) = 0; omega))
    simp [hnot]
  · intro hi; exact absurd (Finset.mem_univ _) hi

private lemma fin_ne_zero_of_one_le {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : 1 ≤ (i : ℕ)) :
    i ≠ ⟨0, hn⟩ :=
  fun h ↦ by have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega

private lemma sum_ite_one_lt_single {n m : ℕ} {j : Fin n}
    (hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < m) (g : Fin n → ℝ)
    (hzero : ∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) < m → i ≠ j → g i = 0) :
    (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then g i else 0) = g j := by
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro i _ hij
    by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
    · simp [hi, hzero i hi.1 hi.2 hij]
    · simp [hi]
  · intro hi; exact absurd (Finset.mem_univ j) hi

private lemma sum_ite_one_lt_eq_zero {n m : ℕ} (g : Fin n → ℝ)
    (hzero : ∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) < m → g i = 0) :
    (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then g i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    split_ifs with hi
    · exact hzero i hi.1 hi.2
    · rfl

/-- Evaluation of `canonicalForm1 n 1 m δ 1` on `s • Pi.single ⟨0, hn⟩ 1` (`s = ±1`). -/
lemma canonicalForm1_single_i0_eq_zero {n m : ℕ} (hn : 0 < n) (δ s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    canonicalForm1 n 1 m δ 1 (s • Pi.single ⟨0, hn⟩ 1) = 0 := by
  have hs0 : (∑ i : Fin n,
      if (i : ℕ) < 1 then (s • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℝ)) i ^ 2 else 0) = 1 := by
    rw [sum_ite_lt_one hn]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rcases hs with rfl | rfl <;> norm_num
  have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then
      (s • (Pi.single ⟨0, hn⟩ 1 : Fin n → ℝ)) i ^ 2 else 0) = 0 :=
    sum_ite_one_lt_eq_zero _ fun i hi _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (fin_ne_zero_of_one_le hn hi),
        mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [canonicalForm1_apply, hs0, hs1, mul_zero, add_zero, neg_add_cancel]

/-- Evaluation of `canonicalForm1 n 1 m δ 1` on `s • e₀ + t • u` for tail vectors `u`. -/
lemma canonicalForm1_add_tail_eq_zero {n m : ℕ} (hn : 0 < n) (hm1 : 1 ≤ m) (δ : ℝ)
    {u : Fin n → ℝ} (hu : ∀ j : Fin n, (j : ℕ) < m → u j = 0)
    (s t : ℝ) (hs : s = 1 ∨ s = -1) :
    canonicalForm1 n 1 m δ 1 (s • Pi.single ⟨0, hn⟩ 1 + t • u) = 0 := by
  let y : Fin n → ℝ := s • Pi.single ⟨0, hn⟩ 1 + t • u
  change canonicalForm1 n 1 m δ 1 y = 0
  have hu0 : u ⟨0, hn⟩ = 0 := hu ⟨0, hn⟩ hm1
  have hsum0 : (∑ j : Fin n, if (j : ℕ) < 1 then y j ^ 2 else 0) = 1 := by
    rw [sum_ite_lt_one hn]
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hu0, mul_one,
      mul_zero, add_zero]
    rcases hs with rfl | rfl <;> norm_num
  have hsum1 : (∑ j : Fin n, if 1 ≤ (j : ℕ) ∧ (j : ℕ) < m then y j ^ 2 else 0) = 0 :=
    sum_ite_one_lt_eq_zero _ fun j hj1 hjm ↦ by
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (fin_ne_zero_of_one_le hn hj1), hu j hjm, mul_zero, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [canonicalForm1_apply, hsum0, hsum1, mul_zero, add_zero, neg_add_cancel]

end AlgebraicHelpers

/-! ### Reduction to Hyperplane Separation (, Remark 2.4) -/

section ReductionToHyperplane

private lemma step1_coord_tail_vec {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (b' : Fin n → ℝ) (b₀' δ : ℝ) (hn : 0 < n)
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hf : ∀ y : Fin n → ℝ, canonicalForm1 n 1 m δ 1 y = 0 →
      (y ⟨0, hn⟩ < 0 → L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀' < 0) ∧
      (0 < y ⟨0, hn⟩ → 0 < L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀'))
    (u : Fin n → ℝ) (hu0 : u ⟨0, hn⟩ = 0)
    (hu_mem : ∀ s t : ℝ, s = 1 ∨ s = -1 →
      canonicalForm1 n 1 m δ 1 (s • Pi.single ⟨0, hn⟩ 1 + t • u) = 0) :
    L u ⬝ᵥ B *ᵥ L u = 0 ∧
      L (Pi.single ⟨0, hn⟩ 1) ⬝ᵥ B *ᵥ L u = 0 ∧
      L u ⬝ᵥ B *ᵥ L (Pi.single ⟨0, hn⟩ 1) = 0 ∧
      b' ⬝ᵥ u = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e0 : Fin n → ℝ := Pi.single i₀ 1
  let B00 := L e0 ⬝ᵥ B *ᵥ L e0
  let Buu := L u ⬝ᵥ B *ᵥ L u
  let B0u := L e0 ⬝ᵥ B *ᵥ L u
  have hneg_lt : ∀ t : ℝ, 0 < (-Buu) * t ^ 2 + (2 * B0u - 2 * (b' ⬝ᵥ u)) * t +
      (-(B00 - 2 * b' i₀ + b₀')) := fun t ↦ by
    have hy0 : ((-1 : ℝ) • e0 + t • u) i₀ < 0 := by simp [i₀, e0, hu0]
    have h := (hf ((-1 : ℝ) • e0 + t • u) (hu_mem (-1) t (Or.inr rfl))).1 hy0
    have hexp : L ((-1 : ℝ) • e0 + t • u) ⬝ᵥ B *ᵥ L ((-1 : ℝ) • e0 + t • u) +
        2 * (b' ⬝ᵥ ((-1 : ℝ) • e0 + t • u)) + b₀' =
        Buu * t ^ 2 + (-2 * B0u + 2 * (b' ⬝ᵥ u)) * t + (B00 - 2 * b' i₀ + b₀') := by
      simp only [map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_mulVec_comm_symm hB (L u) (L e0), e0, dotProduct_single, mul_one]
      change (-1) * ((-1) * B00 + t * B0u) + t * ((-1) * B0u + t * Buu) +
          2 * (-1 * b' i₀ + t * (b' ⬝ᵥ u)) + b₀' = _
      ring
    linarith
  have hpos_gt : ∀ t : ℝ, 0 < Buu * t ^ 2 + (2 * B0u + 2 * (b' ⬝ᵥ u)) * t +
      (B00 + 2 * b' i₀ + b₀') := fun t ↦ by
    have hy0 : 0 < ((1 : ℝ) • e0 + t • u) i₀ := by simp [i₀, e0, hu0]
    have h := (hf ((1 : ℝ) • e0 + t • u) (hu_mem 1 t (Or.inl rfl))).2 hy0
    have hexp : L ((1 : ℝ) • e0 + t • u) ⬝ᵥ B *ᵥ L ((1 : ℝ) • e0 + t • u) +
        2 * (b' ⬝ᵥ ((1 : ℝ) • e0 + t • u)) + b₀' =
        Buu * t ^ 2 + (2 * B0u + 2 * (b' ⬝ᵥ u)) * t + (B00 + 2 * b' i₀ + b₀') := by
      simp only [map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_mulVec_comm_symm hB (L u) (L e0), e0, dotProduct_single, mul_one]
      change 1 * (1 * B00 + t * B0u) + t * (1 * B0u + t * Buu) +
          2 * (1 * b' i₀ + t * (b' ⬝ᵥ u)) + b₀' = _
      ring
    linarith
  have hBuu_nonneg : 0 ≤ Buu := quad_nonneg_of_forall_real fun t ↦ (hpos_gt t).le
  have hBuu_nonpos : 0 ≤ -Buu := quad_nonneg_of_forall_real fun t ↦ (hneg_lt t).le
  have hBuu_zero : Buu = 0 := le_antisymm (by linarith) hBuu_nonneg
  have hlin1 : 2 * B0u - 2 * (b' ⬝ᵥ u) = 0 := linear_eq_zero_of_forall_gt fun t ↦ by
    have ht := hneg_lt t; rw [hBuu_zero, neg_zero, zero_mul, zero_add] at ht; exact ht
  have hlin2 : 2 * B0u + 2 * (b' ⬝ᵥ u) = 0 := linear_eq_zero_of_forall_gt fun t ↦ by
    have ht := hpos_gt t; rw [hBuu_zero, zero_mul, zero_add] at ht; exact ht
  have hB0u_zero : B0u = 0 := by linarith
  have hbu_zero : b' ⬝ᵥ u = 0 := by linarith
  have hBu0_zero : L u ⬝ᵥ B *ᵥ L e0 = 0 := (dotProduct_mulVec_comm_symm hB _ _).trans hB0u_zero
  exact ⟨hBuu_zero, hB0u_zero, hBu0_zero, hbu_zero⟩

private lemma step1_coord_tail {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (b' : Fin n → ℝ) (b₀' δ : ℝ) (hn : 0 < n) (hm1 : 1 ≤ m)
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hf : ∀ y : Fin n → ℝ, canonicalForm1 n 1 m δ 1 y = 0 →
      (y ⟨0, hn⟩ < 0 → L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀' < 0) ∧
      (0 < y ⟨0, hn⟩ → 0 < L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀')) :
    ∀ i : Fin n, m ≤ (i : ℕ) →
      (L (Pi.single i 1)) ⬝ᵥ B *ᵥ (L (Pi.single i 1)) = 0 ∧
      (L (Pi.single ⟨0, hn⟩ 1)) ⬝ᵥ B *ᵥ (L (Pi.single i 1)) = 0 ∧
      (L (Pi.single i 1)) ⬝ᵥ B *ᵥ (L (Pi.single ⟨0, hn⟩ 1)) = 0 ∧
      b' i = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  intro i him
  have hu : ∀ j : Fin n, (j : ℕ) < m → (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 := fun j hj ↦ by
    have hij : j ≠ i := fun h ↦ by subst h; omega
    simp [Pi.single_eq_of_ne hij]
  have hu0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) i₀ = 0 := hu i₀ hm1
  have hres := step1_coord_tail_vec hB b' b₀' δ hn L hf (Pi.single i 1) hu0
    (canonicalForm1_add_tail_eq_zero hn hm1 δ hu)
  exact ⟨hres.1, hres.2.1, hres.2.2.1, by simpa [dotProduct_single] using hres.2.2.2⟩

private lemma step2_cross_tail {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (b' : Fin n → ℝ) (b₀' : ℝ) (hn : 0 < n)
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hf : ∀ y : Fin n → ℝ, canonicalForm1 n 1 m 1 1 y = 0 →
      0 < y ⟨0, hn⟩ → 0 < L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀')
    (htail : ∀ i : Fin n, m ≤ (i : ℕ) →
      (L (Pi.single i 1)) ⬝ᵥ B *ᵥ (L (Pi.single i 1)) = 0 ∧
      (L (Pi.single ⟨0, hn⟩ 1)) ⬝ᵥ B *ᵥ (L (Pi.single i 1)) = 0 ∧
      (L (Pi.single i 1)) ⬝ᵥ B *ᵥ (L (Pi.single ⟨0, hn⟩ 1)) = 0 ∧
      b' i = 0) :
    ∀ j i : Fin n, 1 ≤ (j : ℕ) → (j : ℕ) < m → m ≤ (i : ℕ) →
      (L (Pi.single j 1)) ⬝ᵥ B *ᵥ (L (Pi.single i 1)) = 0 ∧
      (L (Pi.single i 1)) ⬝ᵥ B *ᵥ (L (Pi.single j 1)) = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  intro j i hj1 hjm him
  let e0 : Fin n → ℝ := Pi.single i₀ 1
  let ej : Fin n → ℝ := Pi.single j 1
  let ei : Fin n → ℝ := Pi.single i 1
  have hji0 : j ≠ i₀ := fin_ne_zero_of_one_le hn hj1
  have hii0 : i ≠ i₀ := fin_ne_zero_of_one_le hn (by omega)
  have hji : j ≠ i := fun h ↦ by subst h; omega
  obtain ⟨hBii, hB0i, _, hbi⟩ := htail i him
  change L e0 ⬝ᵥ B *ᵥ L ei = 0 at hB0i
  have hlin : 2 * (L ej ⬝ᵥ B *ᵥ L ei) = 0 := linear_eq_zero_of_forall_gt fun t ↦ by
    let y : Fin n → ℝ := Real.sqrt 2 • e0 + ej + t • ei
    have hy0 : y i₀ = Real.sqrt 2 := by simp [y, e0, ej, ei, hji0.symm, hii0.symm]
    have hmem : canonicalForm1 n 1 m 1 1 y = 0 := by
      have hs0 : (∑ k : Fin n, if (k : ℕ) < 1 then y k ^ 2 else 0) = 2 := by
        rw [sum_ite_lt_one hn]
        change y i₀ ^ 2 = 2
        rw [hy0, Real.sq_sqrt (by norm_num)]
      have hs1 : (∑ k : Fin n, if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m then y k ^ 2 else 0) = 1 := by
        rw [sum_ite_one_lt_single ⟨hj1, hjm⟩ _ fun k hk1 hkm hkj ↦ by
          have hki0 : k ≠ i₀ := fin_ne_zero_of_one_le hn hk1
          have hki : k ≠ i := fun h ↦ by subst h; omega
          simp [y, e0, ej, ei, hki0, hkj, hki]]
        simp [y, e0, ej, ei, hji0, hji]
      rw [canonicalForm1_apply, hs0, hs1, one_mul]; norm_num
    have hpos := hf y hmem (hy0 ▸ Real.sqrt_pos.mpr (by norm_num))
    have hexp : L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀' =
        2 * (L ej ⬝ᵥ B *ᵥ L ei) * t +
          (2 * (L e0 ⬝ᵥ B *ᵥ L e0) + L ej ⬝ᵥ B *ᵥ L ej +
            2 * Real.sqrt 2 * (L e0 ⬝ᵥ B *ᵥ L ej) +
            2 * Real.sqrt 2 * b' i₀ + 2 * b' j + b₀') := by
      simp only [y, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_mulVec_comm_symm hB (L ej) (L e0),
        dotProduct_mulVec_comm_symm hB (L ei) (L e0),
        dotProduct_mulVec_comm_symm hB (L ei) (L ej),
        hBii, hB0i, e0, ej, ei, dotProduct_single, hbi, mul_one, mul_zero]
      ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hexp] at hpos; exact hpos
  have hBji : L ej ⬝ᵥ B *ᵥ L ei = 0 := by linarith
  exact ⟨hBji, (dotProduct_mulVec_comm_symm hB (L ei) (L ej)).trans hBji⟩

private lemma step3_diag_and_first {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (b' : Fin n → ℝ) (b₀' : ℝ) (hn : 0 < n) (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hf : ∀ y : Fin n → ℝ, canonicalForm1 n 1 m 1 1 y = 0 →
      (y ⟨0, hn⟩ < 0 → L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀' < 0) ∧
      (0 < y ⟨0, hn⟩ → 0 < L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀')) :
    ∀ j : Fin n, 1 ≤ (j : ℕ) → (j : ℕ) < m →
      (L (Pi.single j 1)) ⬝ᵥ B *ᵥ (L (Pi.single j 1)) =
        -((L (Pi.single ⟨0, hn⟩ 1)) ⬝ᵥ B *ᵥ (L (Pi.single ⟨0, hn⟩ 1))) ∧
      (L (Pi.single ⟨0, hn⟩ 1)) ⬝ᵥ B *ᵥ (L (Pi.single j 1)) = 0 ∧
      (L (Pi.single j 1)) ⬝ᵥ B *ᵥ (L (Pi.single ⟨0, hn⟩ 1)) = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  intro j hj1 hjm
  let e0 : Fin n → ℝ := Pi.single i₀ 1
  let ej : Fin n → ℝ := Pi.single j 1
  have hji0 : j ≠ i₀ := fin_ne_zero_of_one_le hn hj1
  let B00 := L e0 ⬝ᵥ B *ᵥ L e0
  let Bjj := L ej ⬝ᵥ B *ᵥ L ej
  let B0j := L e0 ⬝ᵥ B *ᵥ L ej
  have hmem : ∀ s1 s2 t : ℝ, 1 < t → s1 = 1 ∨ s1 = -1 → s2 = 1 ∨ s2 = -1 →
      canonicalForm1 n 1 m 1 1 ((s1 * t) • e0 + (s2 * Real.sqrt (t ^ 2 - 1)) • ej) = 0 := by
    intro s1 s2 t ht hs1 hs2
    let y : Fin n → ℝ := (s1 * t) • e0 + (s2 * Real.sqrt (t ^ 2 - 1)) • ej
    have hs0 : (∑ k : Fin n, if (k : ℕ) < 1 then y k ^ 2 else 0) = t ^ 2 := by
      rw [sum_ite_lt_one hn]
      change y i₀ ^ 2 = t ^ 2
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, ej, Pi.single_eq_same,
        Pi.single_eq_of_ne hji0.symm, mul_one, mul_zero, add_zero]
      rcases hs1 with rfl | rfl <;> ring
    have hs1' : (∑ k : Fin n, if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m then y k ^ 2 else 0) =
        t ^ 2 - 1 := by
      rw [sum_ite_one_lt_single ⟨hj1, hjm⟩ _ fun k hk1 _ hkj ↦ by
        have hki0 : k ≠ i₀ := fin_ne_zero_of_one_le hn hk1
        simp [y, e0, ej, hki0, hkj]]
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, ej,
        Pi.single_eq_of_ne hji0, Pi.single_eq_same, mul_zero, mul_one, zero_add]
      have hsq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      rcases hs2 with rfl | rfl <;> nlinarith
    rw [canonicalForm1_apply, hs0, hs1', one_mul]; ring
  have hexp (s1 s2 t : ℝ) :
      L ((s1 * t) • e0 + (s2 * Real.sqrt (t ^ 2 - 1)) • ej) ⬝ᵥ B *ᵥ
        L ((s1 * t) • e0 + (s2 * Real.sqrt (t ^ 2 - 1)) • ej) +
        2 * (b' ⬝ᵥ ((s1 * t) • e0 + (s2 * Real.sqrt (t ^ 2 - 1)) • ej)) + b₀' =
      (s1 ^ 2 * B00) * t ^ 2 + (s2 ^ 2 * Bjj) * Real.sqrt (t ^ 2 - 1) ^ 2 +
        2 * (s1 * s2 * B0j) * t * Real.sqrt (t ^ 2 - 1) +
        2 * (s1 * b' i₀) * t + 2 * (s2 * b' j) * Real.sqrt (t ^ 2 - 1) + b₀' := by
    simp only [map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec_comm_symm hB (L ej) (L e0), e0, ej, dotProduct_single, mul_one]
    change (s1 * t) * ((s1 * t) * B00 + (s2 * Real.sqrt (t ^ 2 - 1)) * B0j) +
        (s2 * Real.sqrt (t ^ 2 - 1)) * ((s1 * t) * B0j + (s2 * Real.sqrt (t ^ 2 - 1)) * Bjj) +
        2 * ((s1 * t) * b' i₀ + (s2 * Real.sqrt (t ^ 2 - 1)) * b' j) + b₀' = _
    ring
  have hcond (s1 s2 : ℝ) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
      ∀ t : ℝ, 1 < t →
      s1 * (B00 * t ^ 2 + Bjj * (t ^ 2 - 1) + 2 * (s1 * s2 * B0j) * t * Real.sqrt (t ^ 2 - 1) +
        2 * (s1 * b' i₀) * t + 2 * (s2 * b' j) * Real.sqrt (t ^ 2 - 1) + b₀') > 0 := fun t ht ↦ by
    have hev := hexp s1 s2 t
    rw [Real.sq_sqrt (by nlinarith)] at hev
    have hs1sq : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2sq : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    rw [hs1sq, hs2sq, one_mul, one_mul] at hev
    rcases hs1 with rfl | rfl
    · have hy0 : 0 < ((1 * t) • e0 + (s2 * Real.sqrt (t ^ 2 - 1)) • ej) i₀ := by
        simp [i₀, e0, ej, hji0.symm]; linarith
      have h := (hf _ (hmem 1 s2 t ht (Or.inl rfl) hs2)).2 hy0
      linarith
    · have hy0 : (((-1) * t) • e0 + (s2 * Real.sqrt (t ^ 2 - 1)) • ej) i₀ < 0 := by
        simp [i₀, e0, ej, hji0.symm]; linarith
      have h := (hf _ (hmem (-1) s2 t ht (Or.inr rfl) hs2)).1 hy0
      linarith
  have hm18 := hcond 1 1 (Or.inl rfl) (Or.inl rfl)
  have hm19 := hcond 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hm20 := hcond (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hm21 := hcond (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hsum_pos : 0 ≤ 2 * (B00 + Bjj) := quad_nonneg_of_forall_gt
      (a₁ := 4 * b' i₀) (a₀ := 2 * b₀' - 2 * Bjj) fun t ht ↦ by
    have h1 := hm18 t ht; have h2 := hm19 t ht; linarith
  have hsum_neg : 0 ≤ -(2 * (B00 + Bjj)) := quad_nonneg_of_forall_gt
      (a₁ := 4 * b' i₀) (a₀ := 2 * Bjj - 2 * b₀') fun t ht ↦ by
    have h1 := hm20 t ht; have h2 := hm21 t ht; linarith
  have hBjj : Bjj = -B00 := by linarith
  have hB0j_nonneg : 0 ≤ B0j := coeff_nonneg_of_forall_sqrt_gt fun t ht ↦ by
    have h4 : 0 < t * (4 * (B0j * Real.sqrt (t ^ 2 - 1) + b' i₀)) := by
      linarith [hm18 t ht, hm20 t ht]
    have hpos := pos_of_mul_pos_right h4 (by linarith)
    linarith
  have hB0j_nonpos : 0 ≤ -B0j := coeff_nonneg_of_forall_sqrt_gt fun t ht ↦ by
    have h4 : 0 < t * (4 * (-B0j * Real.sqrt (t ^ 2 - 1) + b' i₀)) := by
      linarith [hm19 t ht, hm21 t ht]
    have hpos := pos_of_mul_pos_right h4 (by linarith)
    linarith
  have hB0j : B0j = 0 := by linarith
  exact ⟨hBjj, hB0j, (dotProduct_mulVec_comm_symm hB (L ej) (L e0)).trans hB0j⟩

private lemma step4_off_pos {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (b' : Fin n → ℝ) (b₀' : ℝ) (hn : 0 < n) (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hf : ∀ y : Fin n → ℝ, canonicalForm1 n 1 m 1 1 y = 0 →
      0 < y ⟨0, hn⟩ → 0 < L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀')
    (hdiag : ∀ j : Fin n, 1 ≤ (j : ℕ) → (j : ℕ) < m →
      (L (Pi.single j 1)) ⬝ᵥ B *ᵥ (L (Pi.single j 1)) =
        -((L (Pi.single ⟨0, hn⟩ 1)) ⬝ᵥ B *ᵥ (L (Pi.single ⟨0, hn⟩ 1))) ∧
      (L (Pi.single ⟨0, hn⟩ 1)) ⬝ᵥ B *ᵥ (L (Pi.single j 1)) = 0 ∧
      (L (Pi.single j 1)) ⬝ᵥ B *ᵥ (L (Pi.single ⟨0, hn⟩ 1)) = 0) :
    ∀ j k : Fin n, 1 ≤ (j : ℕ) → (j : ℕ) < m → 1 ≤ (k : ℕ) → (k : ℕ) < m → j ≠ k →
      (L (Pi.single j 1)) ⬝ᵥ B *ᵥ (L (Pi.single k 1)) = 0 := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  intro j k hj1 hjm hk1 hkm hjk
  let e0 : Fin n → ℝ := Pi.single i₀ 1
  let ej : Fin n → ℝ := Pi.single j 1
  let ek : Fin n → ℝ := Pi.single k 1
  have hj0 : j ≠ i₀ := fin_ne_zero_of_one_le hn hj1
  have hk0 : k ≠ i₀ := fin_ne_zero_of_one_le hn hk1
  obtain ⟨hBjj, hB0j, _⟩ := hdiag j hj1 hjm
  obtain ⟨hBkk, hB0k, _⟩ := hdiag k hk1 hkm
  let B00 := L e0 ⬝ᵥ B *ᵥ L e0
  let Bjk := L ej ⬝ᵥ B *ᵥ L ek
  change L ej ⬝ᵥ B *ᵥ L ej = -B00 at hBjj
  change L e0 ⬝ᵥ B *ᵥ L ej = 0 at hB0j
  change L ek ⬝ᵥ B *ᵥ L ek = -B00 at hBkk
  change L e0 ⬝ᵥ B *ᵥ L ek = 0 at hB0k
  let c : ℝ := Real.sqrt 2 / 2
  have hc2 : c ^ 2 = 1 / 2 := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hexp (s1 s2 t : ℝ) (ht : 1 < t) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
      0 < s1 * s2 * Bjk * (t ^ 2 - 1) + 2 * b' i₀ * t +
        2 * (s1 * c * b' j + s2 * c * b' k) * Real.sqrt (t ^ 2 - 1) + (B00 + b₀') := by
    let r := Real.sqrt (t ^ 2 - 1)
    let y : Fin n → ℝ := t • e0 + (s1 * c * r) • ej + (s2 * c * r) • ek
    have hsq : r ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hs1sq : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2sq : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    have hmem : canonicalForm1 n 1 m 1 1 y = 0 := by
      have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) = t ^ 2 := by
        rw [sum_ite_lt_one hn]
        change y i₀ ^ 2 = t ^ 2
        simp [y, e0, ej, ek, hj0.symm, hk0.symm]
      have hs1' : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) =
          t ^ 2 - 1 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin n)))]
        have hrest : (∑ i ∈ Finset.univ \ {j, k},
            if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hnot := (Finset.mem_sdiff.mp hi).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases hi1 : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
            · have hi0 : i ≠ i₀ := fin_ne_zero_of_one_le hn hi1.1
              simp [hi1, y, e0, ej, ek, hi0, hnot.1, hnot.2]
            · simp [hi1]
        rw [hrest, zero_add, Finset.sum_pair hjk]
        have hjv : y j = s1 * c * r := by simp [y, e0, ej, ek, hj0, hjk]
        have hkv : y k = s2 * c * r := by simp [y, e0, ej, ek, hk0, hjk.symm]
        simp only [hj1, hjm, hk1, hkm, and_self, ↓reduceIte, hjv, hkv]
        calc (s1 * c * r) ^ 2 + (s2 * c * r) ^ 2
            = (s1 ^ 2 + s2 ^ 2) * c ^ 2 * r ^ 2 := by ring
          _ = (1 + 1) * (1 / 2) * (t ^ 2 - 1) := by rw [hs1sq, hs2sq, hc2, hsq]
          _ = t ^ 2 - 1 := by ring
      rw [canonicalForm1_apply, hs0, hs1', one_mul]; ring
    have hy0 : 0 < y i₀ := by simp [y, i₀, e0, ej, ek, hj0.symm, hk0.symm]; linarith
    have hlt := hf y hmem hy0
    have hval : L y ⬝ᵥ B *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀' =
        s1 * s2 * Bjk * (t ^ 2 - 1) + 2 * b' i₀ * t +
          2 * (s1 * c * b' j + s2 * c * b' k) * r + (B00 + b₀') := by
      have hc2' : c * c = 1 / 2 := by linear_combination hc2
      simp only [y, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_mulVec_comm_symm hB (L ej) (L e0),
        dotProduct_mulVec_comm_symm hB (L ek) (L e0),
        dotProduct_mulVec_comm_symm hB (L ek) (L ej),
        hB0j, hB0k, hBjj, hBkk, e0, ej, ek, dotProduct_single, mul_one]
      have hid :
          t * (t * B00 + s1 * c * r * 0 + s2 * c * r * 0) +
          s1 * c * r * (t * 0 + s1 * c * r * (-B00) + s2 * c * r * Bjk) +
          s2 * c * r * (t * 0 + s1 * c * r * Bjk + s2 * c * r * (-B00)) =
          B00 * t ^ 2 - B00 * (c * c * s1 ^ 2 + c * c * s2 ^ 2) * r ^ 2 +
            2 * (c * c) * s1 * s2 * Bjk * r ^ 2 := by ring
      change t * (t * B00 + s1 * c * r * 0 + s2 * c * r * 0) +
          s1 * c * r * (t * 0 + s1 * c * r * (-B00) + s2 * c * r * Bjk) +
          s2 * c * r * (t * 0 + s1 * c * r * Bjk + s2 * c * r * (-B00)) +
          2 * (t * b' i₀ + s1 * c * r * b' j + s2 * c * r * b' k) + b₀' = _
      rw [hid, hc2', hs1sq, hs2sq, hsq]; ring
    linarith
  have hm26 := fun t ht ↦ hexp 1 1 t ht (Or.inl rfl) (Or.inl rfl)
  have hm27 := fun t ht ↦ hexp 1 (-1) t ht (Or.inl rfl) (Or.inr rfl)
  have hm28 := fun t ht ↦ hexp (-1) 1 t ht (Or.inr rfl) (Or.inl rfl)
  have hm29 := fun t ht ↦ hexp (-1) (-1) t ht (Or.inr rfl) (Or.inr rfl)
  have hBjk_nonneg : 0 ≤ 2 * Bjk := quad_nonneg_of_forall_gt
      (a₁ := 4 * b' i₀) (a₀ := 2 * (B00 + b₀') - 2 * Bjk) fun t ht ↦ by
    have h1 := hm26 t ht; have h2 := hm29 t ht; linarith
  have hBjk_nonpos : 0 ≤ -(2 * Bjk) := quad_nonneg_of_forall_gt
      (a₁ := 4 * b' i₀) (a₀ := 2 * (B00 + b₀') + 2 * Bjk) fun t ht ↦ by
    have h1 := hm27 t ht; have h2 := hm28 t ht; linarith
  linarith

/-- Hyperplane reduction for quadratic level-set separation: for real symmetric quadratic
functions `f = Matrix.inhomogQuad A a a₀` and `g = Matrix.inhomogQuad B b b₀`, `{g = 0}` separates
`{f = 0}` if and only if `B = lam • A` for some `lam : ℝ` and the hyperplane `{-lam * f + g = 0}`
separates `{f = 0}`. -/
theorem separation_reduce_linear {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (a b : Fin n → ℝ) (a₀ b₀ : ℝ) :
    let f := Matrix.inhomogQuad A a a₀
    let g := Matrix.inhomogQuad B b b₀
    Separates {x : Fin n → ℝ | f x = 0} g ↔
      ∃ lam : ℝ, B = lam • A ∧
        Separates {x : Fin n → ℝ | f x = 0} (fun x ↦ -lam * f x + g x) := by
  classical
  intro f g
  constructor
  · intro hsep
    have hne := hsep.isNonConstantQuad_of_zeroSet (continuous_inhomogQuad B b b₀)
    have hdis := hsep.not_isPreconnected (continuous_inhomogQuad B b b₀).continuousOn
    obtain ⟨m, δ, α, s, T, hn, hm1, _, hδ, hδ0, hα, hs, hT,
        hC₁, hC₂, _, hunion, _⟩ :=
      exists_two_components_eq_of_not_isPreconnected hA hne a₀ hdis
    have hsign := hsep.sign_components (continuous_inhomogQuad B b b₀).continuousOn
      hC₁ hC₂ hunion.symm
    let σg : ℝ := if ∀ x : Fin n → ℝ, f x = 0 → T.symm x ⟨0, hn⟩ < 0 → g x < 0 then 1 else -1
    have hσg_sq : σg ^ 2 = 1 := by dsimp only [σg]; split_ifs <;> norm_num
    have hg_sign : (∀ x : Fin n → ℝ, f x = 0 → T.symm x ⟨0, hn⟩ < 0 → σg * g x < 0) ∧
        (∀ x : Fin n → ℝ, f x = 0 → 0 < T.symm x ⟨0, hn⟩ → 0 < σg * g x) := by
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hc : ∀ x : Fin n → ℝ, f x = 0 → T.symm x ⟨0, hn⟩ < 0 → g x < 0 :=
          fun x hx hlt ↦ h1 x ⟨hx, hlt⟩
        have hif : σg = 1 := by dsimp only [σg]; split_ifs; rfl
        rw [hif]; simp only [one_mul]
        exact ⟨hc, fun x hx hgt ↦ h2 x ⟨hx, hgt⟩⟩
      · have hnot : ¬ ∀ x : Fin n → ℝ, f x = 0 → T.symm x ⟨0, hn⟩ < 0 → g x < 0 := by
          intro hhc
          obtain ⟨c₁, hc₁⟩ := hC₁.nonempty
          linarith [h1 c₁ hc₁, hhc c₁ hc₁.1 hc₁.2]
        have hif : σg = -1 := by dsimp only [σg]; split_ifs; rfl
        rw [hif]
        exact ⟨fun x hx hlt ↦ by linarith [h1 x ⟨hx, hlt⟩],
          fun x hx hgt ↦ by linarith [h2 x ⟨hx, hgt⟩]⟩
    let L := T.linear
    let x₀ := T 0
    have hTy (y : Fin n → ℝ) : T y = L y + x₀ := by simpa [L, x₀] using T.map_vadd 0 y
    let Bs := σg • B
    have hBs : Bs.IsSymm := hB.smul σg
    let bs : Fin n → ℝ := σg • b
    let bs₀ : ℝ := σg * b₀
    have hgs (x : Fin n → ℝ) : σg * g x = Matrix.inhomogQuad Bs bs bs₀ x := by
      simp only [g, Bs, bs, bs₀, Matrix.inhomogQuad_apply, Matrix.smul_mulVec, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]; ring
    let b' : Fin n → ℝ := fun i ↦ (Bs *ᵥ x₀ + bs) ⬝ᵥ L (Pi.single i 1)
    let b₀' : ℝ := Matrix.inhomogQuad Bs bs bs₀ x₀
    have hb'_dot (y : Fin n → ℝ) : (Bs *ᵥ x₀ + bs) ⬝ᵥ L y = b' ⬝ᵥ y := by
      have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      calc (Bs *ᵥ x₀ + bs) ⬝ᵥ L y
          = (Bs *ᵥ x₀ + bs) ⬝ᵥ L (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) := by nth_rw 1 [hy]
        _ = ∑ i : Fin n, y i * b' i := by
            simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, b']
        _ = b' ⬝ᵥ y := by simp only [dotProduct, mul_comm]
    have hgT (y : Fin n → ℝ) : σg * g (T y) = L y ⬝ᵥ Bs *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀' := by
      rw [hgs, hTy, inhomogQuad_linear_expansion hBs bs bs₀ x₀ (L y), hb'_dot]
    have hfcan (y : Fin n → ℝ) (hcy : canonicalForm1 n 1 m δ 1 y = 0) :
        (y ⟨0, hn⟩ < 0 → L y ⬝ᵥ Bs *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀' < 0) ∧
        (0 < y ⟨0, hn⟩ → 0 < L y ⬝ᵥ Bs *ᵥ L y + 2 * (b' ⬝ᵥ y) + b₀') := by
      have hfy : f (T y) = 0 := by
        have h := hT y
        rw [hcy, mul_zero, mul_eq_zero] at h
        refine h.resolve_left ?_
        rcases hs with rfl | rfl <;> norm_num
      have hTy0 : T.symm (T y) ⟨0, hn⟩ = y ⟨0, hn⟩ := by simp
      exact ⟨fun hlt ↦ (hgT y) ▸ hg_sign.1 (T y) hfy (hTy0 ▸ hlt),
        fun hgt ↦ (hgT y) ▸ hg_sign.2 (T y) hfy (hTy0 ▸ hgt)⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let μ := -(L (Pi.single i₀ 1) ⬝ᵥ Bs *ᵥ L (Pi.single i₀ 1))
    have htail := step1_coord_tail hBs b' b₀' δ hn hm1 L hfcan
    have hdiag_quad (y : Fin n → ℝ) :
        L y ⬝ᵥ Bs *ᵥ L y = μ * (-(∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0)) := by
      let w : Fin n → ℝ := fun i ↦
        μ * (if (i : ℕ) < 1 then -1 else if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then δ else 0)
      have hquad : L y ⬝ᵥ Bs *ᵥ L y = ∑ i : Fin n, w i * y i ^ 2 := by
        refine quad_polar_from_symm ?_ ?_ y
        · intro i
          by_cases hi0 : (i : ℕ) < 1
          · have hieq : i = i₀ := Fin.ext (by change (i : ℕ) = 0; omega)
            subst hieq; simp only [w, μ, hi0, ↓reduceIte]; ring
          · by_cases him : (i : ℕ) < m
            · have hi1 : 1 ≤ (i : ℕ) := by omega
              rcases hδ with rfl | rfl
              · have := hδ0 rfl; omega
              · have h3 := step3_diag_and_first hBs b' b₀' hn L hfcan i hi1 him
                simp only [w, μ, hi0, hi1, him, and_self, ↓reduceIte, mul_one, h3.1]; rfl
            · simp only [w, hi0, him, and_false, ↓reduceIte, mul_zero, (htail i (by omega)).1]
        · intro i j hij
          have hone_le : ∀ x : Fin n, x ≠ i₀ → 1 ≤ (x : ℕ) := fun x hx ↦ by
            by_contra! hlt
            exact hx (Fin.ext (by change (x : ℕ) = 0; omega))
          by_cases him : m ≤ (i : ℕ)
          · by_cases hj0 : j = i₀
            · subst hj0; exact (htail i him).2.2.1
            · by_cases hjm : m ≤ (j : ℕ)
              · have hp1 := (htail i him).1
                have hp2 := (htail j hjm).1
                have hu_zero : ∀ k : Fin n, (k : ℕ) < m →
                    (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin n → ℝ) k = 0 := fun k hk ↦ by
                  have hki : k ≠ i := fun h ↦ by subst h; omega
                  have hkj : k ≠ j := fun h ↦ by subst h; omega
                  simp [Pi.add_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
                have hpadd := (step1_coord_tail_vec hBs b' b₀' δ hn L hfcan
                  (Pi.single i 1 + Pi.single j 1) (hu_zero i₀ hm1)
                  (canonicalForm1_add_tail_eq_zero hn hm1 δ hu_zero)).1
                simp only [map_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
                  dotProduct_mulVec_comm_symm hBs (L (Pi.single j 1)) (L (Pi.single i 1)),
                  hp1, hp2] at hpadd
                linarith
              · rcases hδ with rfl | rfl
                · have hj1 := hone_le j hj0; have := hδ0 rfl; omega
                · exact (step2_cross_tail hBs b' b₀' hn L
                    (fun z hcz hz ↦ (hfcan z hcz).2 hz) htail j i (hone_le j hj0) (by omega) him).2
          · by_cases hjm : m ≤ (j : ℕ)
            · by_cases hi0 : i = i₀
              · subst hi0; exact (htail j hjm).2.1
              · rcases hδ with rfl | rfl
                · have hi1 := hone_le i hi0; have := hδ0 rfl; omega
                · exact (step2_cross_tail hBs b' b₀' hn L
                    (fun z hcz hz ↦ (hfcan z hcz).2 hz) htail i j (hone_le i hi0) (by omega) hjm).1
            · rcases hδ with rfl | rfl
              · have hm_eq := hδ0 rfl
                have hieq : i = i₀ := Fin.ext (by change (i : ℕ) = 0; omega)
                have hjeq : j = i₀ := Fin.ext (by change (j : ℕ) = 0; omega)
                exact absurd (hieq.trans hjeq.symm) hij
              · have him' : (i : ℕ) < m := by omega
                have hjm' : (j : ℕ) < m := by omega
                by_cases hi0 : i = i₀
                · subst hi0
                  exact (step3_diag_and_first hBs b' b₀' hn L hfcan j
                    (hone_le j hij.symm) hjm').2.1
                · by_cases hj0' : j = i₀
                  · subst hj0'
                    exact (step3_diag_and_first hBs b' b₀' hn L hfcan i
                      (hone_le i hi0) him').2.2
                  · exact step4_off_pos hBs b' b₀' hn L
                      (fun z hcz hz ↦ (hfcan z hcz).2 hz)
                      (step3_diag_and_first hBs b' b₀' hn L hfcan)
                      i j (hone_le i hi0) him' (hone_le j hj0') hjm' hij
      rw [hquad]
      have hsplit : (∑ i : Fin n, w i * y i ^ 2) =
          -(μ * ∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) +
          (μ * δ) * ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0 := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : (i : ℕ) < 1
        · have hnot : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) < m) := by omega
          simp only [w, h1, hnot, ↓reduceIte]; ring
        · by_cases h2 : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
          · simp only [w, h1, h2.1, h2.2, and_self, ↓reduceIte]; ring
          · simp only [w, h1, h2, ↓reduceIte]; ring
      rw [hsplit]; ring
    have hf_quad (y : Fin n → ℝ) :
        s * (L y ⬝ᵥ A *ᵥ L y) = α * (-(∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0)) := by
      have h0 : s * Matrix.inhomogQuad A a a₀ x₀ = α := by
        simpa [x₀, canonicalForm1_apply] using hT 0
      have hpy : s * (L y ⬝ᵥ A *ᵥ L y + 2 * ((A *ᵥ x₀ + a) ⬝ᵥ L y) +
          Matrix.inhomogQuad A a a₀ x₀) = α * canonicalForm1 n 1 m δ 1 y := by
        have h := hT y
        rw [hTy y, inhomogQuad_linear_expansion hA a a₀ x₀ (L y)] at h
        exact h
      have hny : s * (L y ⬝ᵥ A *ᵥ L y - 2 * ((A *ᵥ x₀ + a) ⬝ᵥ L y) +
          Matrix.inhomogQuad A a a₀ x₀) = α * canonicalForm1 n 1 m δ 1 y := by
        have h := hT (-y)
        have hca : canonicalForm1 n 1 m δ 1 (-y) = canonicalForm1 n 1 m δ 1 y := by
          simp [canonicalForm1_apply]
        rw [hTy (-y), map_neg, inhomogQuad_linear_expansion hA a a₀ x₀ (-L y), hca,
          Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg] at h
        linarith [h]
      rw [canonicalForm1_apply] at hpy hny
      linarith
    let lam : ℝ := (σg * s * μ) / α
    refine ⟨lam, ?_, ?_⟩
    · have hlam_eq : ∀ x : Fin n → ℝ, x ⬝ᵥ (B - lam • A) *ᵥ x = 0 := fun x ↦ by
        obtain ⟨y, rfl⟩ := L.surjective x
        have h1 := hdiag_quad y
        have h2 := hf_quad y
        have hBs_eq : L y ⬝ᵥ Bs *ᵥ L y = σg * (L y ⬝ᵥ B *ᵥ L y) := by
          simp [Bs, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hmul : L y ⬝ᵥ B *ᵥ L y = lam * (L y ⬝ᵥ A *ᵥ L y) := by
          have hs_eq : 1 * (L y ⬝ᵥ B *ᵥ L y) = lam * (L y ⬝ᵥ A *ᵥ L y) := by
            calc 1 * (L y ⬝ᵥ B *ᵥ L y)
                = σg ^ 2 * (L y ⬝ᵥ B *ᵥ L y) := by rw [hσg_sq]
              _ = σg * (L y ⬝ᵥ Bs *ᵥ L y) := by rw [hBs_eq]; ring
              _ = σg * μ * (-(∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) +
                    δ * ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) := by
                  rw [h1]; ring
              _ = (σg * μ / α) * (s * (L y ⬝ᵥ A *ᵥ L y)) := by
                  rw [h2]; field_simp [hα.ne']
              _ = lam * (L y ⬝ᵥ A *ᵥ L y) := by dsimp [lam]; ring
          linarith
        simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, hmul, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_isSymm_forall_dotProduct_mulVec_eq_zero
        (hB.sub (hA.smul lam)) hlam_eq)
    · simpa [one_mul] using separates_linear_comb hsep (α := -lam) (β := 1) (γ := 1)
        one_ne_zero one_ne_zero
  · rintro ⟨lam, _, hsep'⟩
    rw [separates_zeroSet_iff] at hsep' ⊢
    obtain ⟨hdisj, u, hu, v, hv, huv⟩ := hsep'
    have hfz : ∀ x : Fin n → ℝ, f x = 0 → -lam * f x + g x = g x := fun x hx ↦ by
      rw [hx, mul_zero, zero_add]
    refine ⟨?_, u, hu, v, hv, ?_⟩
    · ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hfx hgx
      have hmem : x ∈ {y | f y = 0} ∩ {y | -lam * f y + g y = 0} :=
        ⟨hfx, by change -lam * f x + g x = 0; rw [hfz x hfx]; exact hgx⟩
      rw [hdisj] at hmem
      exact hmem
    · rw [← hfz u hu, ← hfz v hv]; exact huv

/-- Affine simplification under proportional quadratic matrices: when `B = lam • A`,
`-lam * f + g` simplifies to the affine quadratic function
`Matrix.inhomogQuad 0 (b - lam • a) (b₀ - lam * a₀)`. -/
theorem neg_smul_add_eq_affine_of_eq_smul {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    {a b : n → ℝ} {a₀ b₀ lam : ℝ} (hB : B = lam • A) (x : n → ℝ) :
    -lam * Matrix.inhomogQuad A a a₀ x + Matrix.inhomogQuad B b b₀ x =
      Matrix.inhomogQuad 0 (b - lam • a) (b₀ - lam * a₀) x := by
  subst hB
  simp only [Matrix.inhomogQuad_apply, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, Matrix.zero_mulVec, dotProduct_zero, zero_add, sub_dotProduct]
  ring

end ReductionToHyperplane

end Papers.arxiv_2012_10308
