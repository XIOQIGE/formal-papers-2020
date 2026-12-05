module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Dan Feldman, Harry
   Lang, Daniela Rus, Adiel Statman, "Sparse Coresets for SVD on Infinite Streams",
   arXiv:2002.06296, https://arxiv.org/abs/2002.06296. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_06296.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic

/-!
# Thin SVD, Sensitivity, and Algorithm 1 (`arXiv:2002.06296`, Section 6)

Formalizes Section 6 ("Computing Sensitivity") and Lemma 3 (`lem:totalSens`) of Braverman,
Feldman, Lang, Rus, and Statman, *Sparse Coresets for SVD on Infinite Streams*
(`arXiv:2002.06296`), together with the stream monotonicity invariants needed in Section 7.

## Main definitions

- `offlineAlg`: Canonical deterministic realization of Algorithm 1 (`alg:offline`,
  `main.tex:362-377`) returning `Z = V D⁻¹ ∈ ℝ^{d × r}`.
- `gramSensitivity`: Sensitivity oracle computed solely from the `d × d` Gram matrix `Ψ`.
- `offlineAlgOps`: Explicit arithmetic-operation count model for Algorithm 1.

## Main results

- `exists_thinSVD`, `rank_eq_of_thinSVD`, `thinSVD_singVals_unique`: Existence of a Thin SVD of
  order `A.rank` (via `Matrix.OrderedSVD.exists_svd_factorization`) and uniqueness of its singular
  values.
- `sensitivity_eq_row_norm_sq`, `sensitivity_eq_sum_sq_row`: Lemma 1 (`lem:sensIsNorm`,
  `main.tex:302-304`): for any Thin SVD `(U, D, V)` of `A`, `s_A(a_i) = ‖u_i‖₂²`.
- `rank_transpose_mul_self`: Fact 1 (`fact:rank`, `main.tex:310-317`): `rank(Aᵀ A) = rank(A)`.
- `thinSVD_U_eq_V_of_posSemidef`: Any Thin SVD of a symmetric positive-semidefinite matrix has
  `U = V` (`main.tex:321`).
- `offline_mul_orthonormal`, `offline_mul_invariant`, `offlineThinSVD`: Lemma 2 (`lem:orthCols`,
  `main.tex:330-356`): for any matrix `Z` output by Algorithm 1 on `Aᵀ A`, `A Z` has orthonormal
  columns, is independent of the choice of right-inverse `Z`, and `(A Z, √Λ, V)` is a Thin SVD
  of `A`.
- `ram_sensitivity_eq_sq`, `ram_sensitivity_eq_transpose_mulVec_norm_sq`, `exists_offlineOutput`,
  `offlineAlg_isOfflineOutput`, `offlineAlgOps_le`: Theorem 3 (`thm:ram`, `main.tex:284-286`,
  repaired with the squared norm `‖A_{i•} Z‖₂²` matching `main.tex:303,381,440`).
- `ram_unsquared_counterexample`: Compiling counterexample refuting the literal un-squared
  `s_A(a_i) = ‖A_{i•} Z‖₂` formula in `main.tex:285,359`.
- `sum_sensitivity_eq_rank`: Lemma 3 (`lem:totalSens`, `main.tex:495-509`):
  `∑_i s_A(a_i) = rank(A)`.
- `rank_prefix_step_mono`, `keepThreshold_step_antitone`, `keepThreshold_antitone`: Monotonicity
  of prefix rank and antitonicity of Algorithm 2's survival threshold `s_n(a_i) / (s_n(a_i) + r_n)`.
-/

public section

namespace Papers.arxiv_2002_06296

open scoped Matrix RealInnerProductSpace

noncomputable section

private theorem rank_le_min_fin {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    A.rank ≤ min n d :=
  le_min
    (by simpa [Fintype.card_fin] using Matrix.rank_le_height A)
    (by simpa [Fintype.card_fin] using Matrix.rank_le_width A)

private theorem eq_zero_of_transpose_mul_self_eq_zero {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    (h : Mᵀ * M = 0) : M = 0 := by
  ext i j
  have hdiag := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hdiag
  have hsq : ∑ k : Fin n, (M k j) ^ 2 = 0 := by
    simpa only [sq] using hdiag
  have hi : (M i j) ^ 2 = 0 :=
    le_antisymm
      (le_trans (Finset.single_le_sum (f := fun k : Fin n ↦ (M k j) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)) hsq.le)
      (sq_nonneg _)
  exact sq_eq_zero_iff.mp hi

private theorem exists_unitary_extension {m r : ℕ} (hrm : r ≤ m) (Q : Matrix (Fin m) (Fin r) ℝ)
    (hQ : Qᵀ * Q = 1) :
    ∃ U : Matrix.unitaryGroup (Fin m) ℝ,
      ∀ (i : Fin m) (k : Fin r), (U : Matrix (Fin m) (Fin m) ℝ) i (Fin.castLE hrm k) = Q i k := by
  let qcol : Fin r → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ WithLp.toLp 2 (fun i ↦ Q i k)
  have hq_orth : Orthonormal ℝ qcol := by
    rw [orthonormal_iff_ite]
    intro a b
    have hent := congrFun (congrFun hQ a) b
    rw [PiLp.inner_apply]
    simpa only [qcol, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, mul_comm] using hent
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range qcol)
  have hfinW : Module.finrank ℝ W = r := by
    rw [finrank_span_eq_card hq_orth.linearIndependent, Fintype.card_fin]
  have hfinWperp : Module.finrank ℝ Wᗮ = m - r := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, hfinW] at hadd
    omega
  let bPerp : OrthonormalBasis (Fin (m - r)) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hfinWperp]))
  let efun : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦
    if h : (j : ℕ) < r then qcol ⟨j, h⟩
    else (bPerp ⟨j - r, by omega⟩ : EuclideanSpace ℝ (Fin m))
  have he_orth : Orthonormal ℝ efun := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
    · simp only [efun, hi, hj, ↓reduceDIte]
      have := (orthonormal_iff_ite.mp hq_orth) ⟨i, hi⟩ ⟨j, hj⟩
      simpa [Fin.ext_iff] using this
    · simp only [efun, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hne, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (f := qcol) (⟨i, hi⟩ : Fin r)))
        (bPerp _).property
    · simp only [efun, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (f := qcol) (⟨j, hj⟩ : Fin r)))
        (bPerp _).property
    · simp only [efun, hi, hj, ↓reduceDIte]
      have := (orthonormal_iff_ite.mp bPerp.orthonormal)
        ⟨i - r, by omega⟩ ⟨j - r, by omega⟩
      have hiff : (⟨(i : ℕ) - r, by omega⟩ : Fin (m - r)) = ⟨(j : ℕ) - r, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]
        omega
      simpa [hiff] using this
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ efun j i
  have hMtM : Mᵀ * M = 1 := by
    ext a b
    have h1 := (orthonormal_iff_ite.mp he_orth) b a
    rw [PiLp.inner_apply] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    have hcomm : (if b = a then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
      simp only [eq_comm]
    rw [hcomm] at h1
    simpa only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      using h1
  have hmem : M ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hMtM
  refine ⟨⟨M, hmem⟩, fun i k ↦ ?_⟩
  simp [M, efun, qcol, k.isLt]

/-! ### Fact 1 (`fact:rank`, `main.tex:310-317`) and Thin SVD existence/uniqueness -/

/-- Fact 1 (`fact:rank`, `main.tex:310-317`): for any real matrix `A ∈ ℝ^{n × d}`,
`rank(Aᵀ A) = rank(A)`. -/
theorem rank_transpose_mul_self {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    (Aᵀ * A).rank = A.rank := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.rank_conjTranspose_mul_self A

/-- Every Thin SVD `A = U D Vᵀ` of order `r` has `r = A.rank`. -/
theorem rank_eq_of_thinSVD {n d r : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} (svd : ThinSVD A r) :
    A.rank = r := by
  have hfac := svd.factor_eq
  have hle1 : A.rank ≤ r := by
    rw [hfac, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left svd.U _).trans
      (by simpa [Fintype.card_fin] using Matrix.rank_le_width svd.U)
  have hle2 : r ≤ A.rank := by
    have hD : svd.Uᵀ * A * svd.V = Matrix.diagonal svd.singVals := by
      calc
        svd.Uᵀ * A * svd.V
          = svd.Uᵀ * (svd.U * Matrix.diagonal svd.singVals * svd.Vᵀ) * svd.V :=
            congrArg (fun M ↦ svd.Uᵀ * M * svd.V) hfac
        _ = (svd.Uᵀ * svd.U) * Matrix.diagonal svd.singVals * (svd.Vᵀ * svd.V) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * Matrix.diagonal svd.singVals * 1 := by
            rw [svd.U_orthonormal, svd.V_orthonormal]
        _ = Matrix.diagonal svd.singVals := by simp
    have hrk : (Matrix.diagonal svd.singVals).rank = r := by
      rw [Matrix.rank_diagonal]
      have hne : ∀ k : Fin r, svd.singVals k ≠ 0 := fun k ↦ (svd.singVals_pos k).ne'
      simp [hne]
    have hmul : (svd.Uᵀ * A * svd.V).rank ≤ A.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    rw [hD, hrk] at hmul
    exact hmul
  exact le_antisymm hle1 hle2

/-- Existence of a Thin SVD of order `A.rank` for every real matrix `A ∈ ℝ^{n × d}`
(Definition 4, `main.tex:292-298`), constructed by truncating the full ordered SVD from
`PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic`. -/
theorem exists_thinSVD {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    Nonempty (ThinSVD A A.rank) := by
  obtain ⟨U, V, hUV⟩ := Matrix.OrderedSVD.exists_svd_factorization A
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hUV
  have hrle : A.rank ≤ min n d := rank_le_min_fin A
  have hrn : A.rank ≤ n := hrle.trans (Nat.min_le_left n d)
  have hrd : A.rank ≤ d := hrle.trans (Nat.min_le_right n d)
  let Uthin : Matrix (Fin n) (Fin A.rank) ℝ :=
    Matrix.of fun i k ↦ (U : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE hrn k)
  let Vthin : Matrix (Fin d) (Fin A.rank) ℝ :=
    Matrix.of fun j k ↦ (V : Matrix (Fin d) (Fin d) ℝ) j (Fin.castLE hrd k)
  let σ : Fin A.rank → ℝ := fun k ↦ Matrix.OrderedSVD.singVal A (Fin.castLE hrle k)
  have hUunit : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hVunit : (V : Matrix (Fin d) (Fin d) ℝ)ᵀ * (V : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp V.property
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUorth : Uthinᵀ * Uthin = 1 := by
    ext a b
    have hent := congrFun (congrFun hUunit (Fin.castLE hrn a)) (Fin.castLE hrn b)
    simpa only [Uthin, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using hent
  have hVorth : Vthinᵀ * Vthin = 1 := by
    ext a b
    have hent := congrFun (congrFun hVunit (Fin.castLE hrd a)) (Fin.castLE hrd b)
    simpa only [Vthin, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using hent
  have hσ_pos : ∀ k : Fin A.rank, 0 < σ k := by
    intro k
    exact (Matrix.OrderedSVD.singVal_pos_iff_lt_rank A (Fin.castLE hrle k)).mpr k.isLt
  have hσ_anti : Antitone σ := by
    intro a b hab
    exact Matrix.OrderedSVD.singVal_antitone A (show (Fin.castLE hrle a : ℕ) ≤ Fin.castLE hrle b
      from hab)
  have hfactor : A = Uthin * Matrix.diagonal σ * Vthinᵀ := by
    conv_lhs => rw [hUV]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, star_trivial, Uthin, Vthin, Matrix.of_apply]
    have hL :
        ∑ x : Fin d, (∑ y : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i y *
          Matrix.OrderedSVD.rectDiag n d (Matrix.OrderedSVD.singVal A) y x) *
          (V : Matrix (Fin d) (Fin d) ℝ) j x =
        ∑ k : Fin (min n d),
          (U : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE (Nat.min_le_left n d) k) *
          Matrix.OrderedSVD.singVal A k *
          (V : Matrix (Fin d) (Fin d) ℝ) j (Fin.castLE (Nat.min_le_right n d) k) := by
      have hinner : ∀ x : Fin d,
          ∑ y : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i y *
            Matrix.OrderedSVD.rectDiag n d (Matrix.OrderedSVD.singVal A) y x =
          if hx : (x : ℕ) < min n d then
            (U : Matrix (Fin n) (Fin n) ℝ) i ⟨x, lt_of_lt_of_le hx (Nat.min_le_left n d)⟩ *
              Matrix.OrderedSVD.singVal A ⟨x, hx⟩
          else 0 := by
        intro x
        split_ifs with hx
        · rw [Finset.sum_eq_single ⟨x, lt_of_lt_of_le hx (Nat.min_le_left n d)⟩]
          · rw [Matrix.OrderedSVD.rectDiag_apply_of_eq n d _ rfl]
          · intro y _ hy
            have hne : (y : ℕ) ≠ (x : ℕ) := fun h ↦ hy (Fin.ext h)
            rw [Matrix.OrderedSVD.rectDiag_apply_of_ne n d _ hne, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · refine Finset.sum_eq_zero fun y _ ↦ ?_
          have hne : (y : ℕ) ≠ (x : ℕ) := by
            intro heq
            exact hx (Nat.lt_min.mpr ⟨heq ▸ y.isLt, x.isLt⟩)
          rw [Matrix.OrderedSVD.rectDiag_apply_of_ne n d _ hne, mul_zero]
      simp_rw [hinner, dite_mul, zero_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin d ↦ (x : ℕ) < min n d)]
      have hzero_rest :
          ∑ x ∈ Finset.univ.filter (fun x : Fin d ↦ ¬(x : ℕ) < min n d),
            (if hx : (x : ℕ) < min n d then
              (U : Matrix (Fin n) (Fin n) ℝ) i ⟨x, lt_of_lt_of_le hx (Nat.min_le_left n d)⟩ *
                Matrix.OrderedSVD.singVal A ⟨x, hx⟩ * (V : Matrix (Fin d) (Fin d) ℝ) j x
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp [(Finset.mem_filter.mp hx).2]
      rw [hzero_rest, add_zero]
      symm
      refine Finset.sum_bij (fun k _ ↦ Fin.castLE (Nat.min_le_right n d) k)
        (fun k _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
          exact k.isLt)
        (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ by simp only [Fin.val_castLE, k.isLt, ↓reduceDIte]; rfl)
    have hR :
        ∑ x : Fin A.rank,
          (∑ y : Fin A.rank, (U : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE hrn y) *
            if y = x then σ y else 0) *
          (V : Matrix (Fin d) (Fin d) ℝ) j (Fin.castLE hrd x) =
        ∑ k : Fin A.rank,
          (U : Matrix (Fin n) (Fin n) ℝ) i (Fin.castLE hrn k) * σ k *
          (V : Matrix (Fin d) (Fin d) ℝ) j (Fin.castLE hrd k) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hR]
    have hzero : ∀ k : Fin (min n d), ¬ (k : ℕ) < A.rank →
        Matrix.OrderedSVD.singVal A k = 0 := by
      intro k hk
      have hnotpos : ¬ 0 < Matrix.OrderedSVD.singVal A k := fun hpos ↦
        hk ((Matrix.OrderedSVD.singVal_pos_iff_lt_rank A k).mp hpos)
      exact le_antisymm (not_lt.mp hnotpos) (Matrix.OrderedSVD.singVal_nonneg A k)
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (min n d) ↦ (k : ℕ) < A.rank)
      (Finset.subset_univ _)]
    · symm
      refine Finset.sum_bij (fun k _ ↦ Fin.castLE hrle k)
        (fun k _ ↦ by simp [k.isLt])
        (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ by simp [σ])
    · intro k _ hk
      have hge : ¬ (k : ℕ) < A.rank := by simpa using hk
      simp [hzero k hge]
  exact ⟨{
    U := Uthin
    singVals := σ
    V := Vthin
    U_orthonormal := hUorth
    V_orthonormal := hVorth
    singVals_pos := hσ_pos
    singVals_antitone := hσ_anti
    factor_eq := hfactor
  }⟩

/-- Every Thin SVD of `A` recovers the canonical ordered singular values
`Matrix.OrderedSVD.singVal` on indices `< r`, hence `D_A` is unique (`main.tex:300`). -/
theorem thinSVD_singVals_unique {n d r : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (svd₁ svd₂ : ThinSVD A r) :
    svd₁.singVals = svd₂.singVals := by
  have hle_min : r ≤ min n d := by
    rw [← rank_eq_of_thinSVD svd₁]
    exact rank_le_min_fin A
  have hsing : ∀ svd : ThinSVD A r, ∀ k : Fin r,
      svd.singVals k = Matrix.OrderedSVD.singVal A (Fin.castLE hle_min k) := by
    intro svd
    have hrn : r ≤ n := hle_min.trans (Nat.min_le_left n d)
    have hrd : r ≤ d := hle_min.trans (Nat.min_le_right n d)
    obtain ⟨Ufull, hUfull⟩ := exists_unitary_extension hrn svd.U svd.U_orthonormal
    obtain ⟨Vfull, hVfull⟩ := exists_unitary_extension hrd svd.V svd.V_orthonormal
    let dExt : Fin (min n d) → ℝ := fun k ↦
      if h : (k : ℕ) < r then svd.singVals ⟨k, h⟩ else 0
    have hdExt_nn : ∀ k, 0 ≤ dExt k := by
      intro k
      simp only [dExt]
      split_ifs with h
      · exact (svd.singVals_pos _).le
      · exact le_refl 0
    have hdExt_anti : Antitone dExt := by
      intro a b hab
      simp only [dExt]
      split_ifs with hb ha ha
      · exact svd.singVals_antitone (show (⟨a, ha⟩ : Fin r) ≤ ⟨b, hb⟩ from hab)
      · exact absurd (lt_of_le_of_lt (show (a : ℕ) ≤ (b : ℕ) from hab) hb) ha
      · exact (svd.singVals_pos _).le
      · exact le_refl 0
    have hfull : A = (Ufull : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.OrderedSVD.rectDiag n d dExt * (Vfull : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
      conv_lhs => rw [svd.factor_eq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, star_trivial]
      have hL :
          ∑ x : Fin r, (∑ y : Fin r, svd.U i y * if y = x then svd.singVals y else 0) *
            svd.V j x =
          ∑ k : Fin r, svd.U i k * svd.singVals k * svd.V j k := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hR :
          ∑ x : Fin d, (∑ y : Fin n, (Ufull : Matrix (Fin n) (Fin n) ℝ) i y *
            Matrix.OrderedSVD.rectDiag n d dExt y x) *
            (Vfull : Matrix (Fin d) (Fin d) ℝ) j x =
          ∑ k : Fin r, svd.U i k * svd.singVals k * svd.V j k := by
        have hinner : ∀ x : Fin d,
            ∑ y : Fin n, (Ufull : Matrix (Fin n) (Fin n) ℝ) i y *
              Matrix.OrderedSVD.rectDiag n d dExt y x =
            if hx : (x : ℕ) < r then
              svd.U i ⟨x, hx⟩ * svd.singVals ⟨x, hx⟩
            else 0 := by
          intro x
          split_ifs with hx
          · have hxn : (x : ℕ) < n := lt_of_lt_of_le hx hrn
            rw [Finset.sum_eq_single ⟨x, hxn⟩]
            · rw [Matrix.OrderedSVD.rectDiag_apply_of_eq n d dExt rfl]
              have hd : dExt ⟨x, Nat.lt_min.mpr ⟨hxn, x.isLt⟩⟩ = svd.singVals ⟨x, hx⟩ := by
                simp [dExt, hx]
              rw [hd, ← hUfull i ⟨x, hx⟩]
              rfl
            · intro y _ hy
              have hne : (y : ℕ) ≠ (x : ℕ) := fun h ↦ hy (Fin.ext h)
              rw [Matrix.OrderedSVD.rectDiag_apply_of_ne n d dExt hne, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · refine Finset.sum_eq_zero fun y _ ↦ ?_
            by_cases heq : (y : ℕ) = (x : ℕ)
            · rw [Matrix.OrderedSVD.rectDiag_apply_of_eq n d dExt heq]
              have hd0 : dExt ⟨y, Nat.lt_min.mpr ⟨y.isLt, heq ▸ x.isLt⟩⟩ = 0 := by
                simp [dExt, heq, hx]
              rw [hd0, mul_zero]
            · rw [Matrix.OrderedSVD.rectDiag_apply_of_ne n d dExt heq, mul_zero]
        simp_rw [hinner, dite_mul, zero_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin d ↦ (x : ℕ) < r)]
        have hzero_rest :
            ∑ x ∈ Finset.univ.filter (fun x : Fin d ↦ ¬(x : ℕ) < r),
              (if hx : (x : ℕ) < r then
                svd.U i ⟨x, hx⟩ * svd.singVals ⟨x, hx⟩ *
                  (Vfull : Matrix (Fin d) (Fin d) ℝ) j x
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          simp [(Finset.mem_filter.mp hx).2]
        rw [hzero_rest, add_zero]
        refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun k _ ↦ ⟨Fin.castLE hrd k, by simp [k.isLt], Fin.ext rfl⟩)
          (fun x hx ↦ ?_)
        have hlt : (x : ℕ) < r := (Finset.mem_filter.mp hx).2
        simp only [hlt, ↓reduceDIte]
        rw [← hVfull j ⟨x, hlt⟩]
        rfl
      rw [hL, hR]
    have heq := Matrix.OrderedSVD.singVal_eq_of_svd_factorization A dExt hdExt_nn hdExt_anti
      Ufull Vfull hfull
    intro k
    have hk := congrFun heq (Fin.castLE hle_min k)
    simpa [dExt, k.isLt] using hk.symm
  ext k
  rw [hsing svd₁ k, hsing svd₂ k]

/-! ### Lemma 1 (`lem:sensIsNorm`, `main.tex:302-304`) -/

/-- Lemma 1 (`lem:sensIsNorm`, `main.tex:302-304`, Corollary of Lemma 3.1 of Maalouf–Jubran–Feldman
2019): for any Thin SVD `(U, D, V)` of `A`, the sensitivity of row `a_i` equals `‖u_i‖₂²`. -/
theorem sensitivity_eq_row_norm_sq {n d r : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (svd : ThinSVD A r) (i : Fin n) :
    sensitivity A i = ‖rowVec svd.U i‖ ^ 2 := by
  by_cases hr : r = 0
  · subst hr
    have hA0 : A = 0 := by
      conv_lhs => rw [svd.factor_eq]
      ext a b
      simp [Matrix.mul_apply]
    subst hA0
    rw [sensitivity_zero]
    simp [EuclideanSpace.norm_sq_eq]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    have hrd : r ≤ d := by
      have h1 := rank_eq_of_thinSVD svd
      have h2 := rank_le_min_fin A
      omega
    have hd : 1 ≤ d := le_trans hr_pos hrd
    have hmul_row : ∀ (v : EuclideanSpace ℝ (Fin d)) (k : Fin n),
        ⟪rowVec A k, v⟫ =
          ⟪rowVec svd.U k, WithLp.toLp 2 (svd.D *ᵥ (svd.Vᵀ *ᵥ v.ofLp))⟫ := by
      intro v k
      rw [inner_rowVec_eq_mulVec, inner_rowVec_eq_mulVec]
      simp only [ThinSVD.D_eq_diagonal, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc]
      have hfac := svd.factor_eq
      conv_lhs => rw [hfac]
    have hdist_eq : ∀ {v : EuclideanSpace ℝ (Fin d)}, ‖v‖ = 1 →
        sqDistMat A (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) =
          ‖WithLp.toLp 2 (svd.D *ᵥ (svd.Vᵀ *ᵥ v.ofLp))‖ ^ 2 := by
      intro v hv
      rw [sqDistMat_perpHyperplane A hv]
      let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (svd.D *ᵥ (svd.Vᵀ *ᵥ v.ofLp))
      have hsum : ∑ k : Fin n, ⟪rowVec A k, v⟫ ^ 2 = ∑ k : Fin n, ⟪rowVec svd.U k, y⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hmul_row v k]
      rw [hsum, sum_inner_rowVec_sq_eq_gram svd.U y, svd.U_orthonormal, Matrix.one_mulVec,
        EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Real.norm_eq_abs, sq_abs]
      simp only [sq]
      rfl
    apply le_antisymm
    · apply sensitivity_le_of_forall A i (sq_nonneg _)
      intro S hS hpos
      obtain ⟨v, hv, rfl⟩ := exists_unit_normal_of_isLinearHyperplane hd hS
      let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (svd.D *ᵥ (svd.Vᵀ *ᵥ v.ofLp))
      rw [hdist_eq hv] at hpos
      rw [sqDistPt_perpHyperplane hv, hmul_row v i, hdist_eq hv]
      have hcs : ⟪rowVec svd.U i, y⟫ ^ 2 ≤ ‖rowVec svd.U i‖ ^ 2 * ‖y‖ ^ 2 := by
        have h1 := abs_real_inner_le_norm (rowVec svd.U i) y
        have h2 : |⟪rowVec svd.U i, y⟫| ^ 2 ≤ (‖rowVec svd.U i‖ * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa only [sq_abs, mul_pow] using h2
      exact (div_le_iff₀ hpos).mpr hcs
    · by_cases hui : rowVec svd.U i = 0
      · rw [hui, norm_zero, zero_pow (by norm_num)]
        exact sensitivity_nonneg A i
      · let dInv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun k ↦ (svd.singVals k)⁻¹
        let w : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 (svd.V *ᵥ (dInv *ᵥ (rowVec svd.U i).ofLp))
        have hDVw : svd.D *ᵥ (svd.Vᵀ *ᵥ w.ofLp) = (rowVec svd.U i).ofLp := by
          simp only [w, ThinSVD.D_eq_diagonal, Matrix.mulVec_mulVec]
          rw [← Matrix.mul_assoc svd.Vᵀ svd.V dInv, svd.V_orthonormal, Matrix.one_mul,
            Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun k ↦ svd.singVals k * (svd.singVals k)⁻¹) = 1 := by
            have hfun : (fun k : Fin r ↦ svd.singVals k * (svd.singVals k)⁻¹) = fun _ ↦ 1 := by
              ext k; exact mul_inv_cancel₀ (svd.singVals_pos k).ne'
            rw [hfun, Matrix.diagonal_one]
          rw [h1, Matrix.one_mulVec]
        have hw_ne : w ≠ 0 := by
          intro hw0
          have h0 : (rowVec svd.U i).ofLp = 0 := by
            rw [← hDVw, hw0]
            simp
          exact hui (by ext k; exact congrFun h0 k)
        let v : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
        have hv_norm : ‖v‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
        have hv_ne : v ≠ 0 := by intro h; simp [h] at hv_norm
        have hDVv : WithLp.toLp 2 (svd.D *ᵥ (svd.Vᵀ *ᵥ v.ofLp)) = ‖w‖⁻¹ • rowVec svd.U i := by
          ext k
          have hof : v.ofLp = ‖w‖⁻¹ • w.ofLp := rfl
          simp only [hof, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hDVw]
          rfl
        have hwinv_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne)
        have hui_pos : 0 < ‖rowVec svd.U i‖ := norm_pos_iff.mpr hui
        have hApos : 0 < sqDistMat A (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [hdist_eq hv_norm, hDVv, norm_smul, Real.norm_of_nonneg hwinv_pos.le, mul_pow]
          positivity
        have hratio := div_sqDistMat_le_sensitivity A i
          (isLinearHyperplane_perpHyperplane hv_ne) hApos
        have heval :
            sqDistPt (rowVec A i) (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) /
              sqDistMat A (perpHyperplane v : Set (EuclideanSpace ℝ (Fin d))) =
            ‖rowVec svd.U i‖ ^ 2 := by
          rw [sqDistPt_perpHyperplane hv_norm, hmul_row v i, hdist_eq hv_norm, hDVv,
            inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
            Real.norm_of_nonneg hwinv_pos.le, mul_pow, mul_pow]
          have h1 : (‖w‖⁻¹) ^ 2 ≠ 0 := (sq_pos_of_pos hwinv_pos).ne'
          have h2 : ‖rowVec svd.U i‖ ^ 2 ≠ 0 := (sq_pos_of_pos hui_pos).ne'
          field_simp [h1, h2]
        rw [heval] at hratio
        exact hratio

/-- Coordinate form of Lemma 1 (`lem:sensIsNorm`): `s_A(a_i) = ∑_j U_{ij}²`. -/
theorem sensitivity_eq_sum_sq_row {n d r : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (svd : ThinSVD A r) (i : Fin n) :
    sensitivity A i = ∑ j : Fin r, (svd.U i j) ^ 2 := by
  rw [sensitivity_eq_row_norm_sq svd i, EuclideanSpace.norm_sq_eq]
  simp only [rowVec_apply, Real.norm_eq_abs, sq_abs]

/-! ### Lemma 3 (`lem:totalSens`, `main.tex:495-509`) -/

/-- Lemma 3 (`lem:totalSens`, `main.tex:495-509`): the total sensitivity of `A ∈ ℝ^{n × d}` equals
its rank `A.rank`. -/
theorem sum_sensitivity_eq_rank {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∑ i : Fin n, sensitivity A i = (A.rank : ℝ) := by
  obtain ⟨svd⟩ := exists_thinSVD A
  simp_rw [sensitivity_eq_sum_sq_row svd]
  rw [Finset.sum_comm]
  have hcol : ∀ j : Fin A.rank, ∑ i : Fin n, (svd.U i j) ^ 2 = 1 := by
    intro j
    have hent := congrFun (congrFun svd.U_orthonormal j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hent
  simp [hcol]

/-! ### Symmetric PSD Thin SVD, Lemma 2 (`lem:orthCols`), and Theorem 3 (`thm:ram`) -/

/-- For any symmetric positive-semidefinite matrix `Ψ`, every Thin SVD `(U, Λ, V)` has `U = V`
(`main.tex:321`). -/
theorem thinSVD_U_eq_V_of_posSemidef {d r : ℕ} {Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hΨ : Ψ.PosSemidef) (svd : ThinSVD Ψ r) :
    svd.U = svd.V := by
  have hfac := svd.factor_eq
  have hsymm : Ψᵀ = Ψ := by
    have h := hΨ.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hΨ_colV : ∀ j : Fin r, Ψ *ᵥ (fun k ↦ svd.V k j) = svd.singVals j • (fun k ↦ svd.U k j) := by
    intro j
    have hVt : svd.Vᵀ *ᵥ (fun l ↦ svd.V l j) = Pi.single j (1 : ℝ) := by
      ext a
      have hent := congrFun (congrFun svd.V_orthonormal a) j
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hent
    calc
      Ψ *ᵥ (fun k ↦ svd.V k j)
        = (svd.U * Matrix.diagonal svd.singVals * svd.Vᵀ) *ᵥ (fun k ↦ svd.V k j) :=
          congrArg (fun M ↦ M *ᵥ fun k ↦ svd.V k j) hfac
      _ = svd.U *ᵥ (Matrix.diagonal svd.singVals *ᵥ (svd.Vᵀ *ᵥ (fun k ↦ svd.V k j))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = svd.singVals j • (fun k ↦ svd.U k j) := by
          rw [hVt]
          have hds : Matrix.diagonal svd.singVals *ᵥ Pi.single j (1 : ℝ) =
              Pi.single j (svd.singVals j) := by
            ext k
            rw [Matrix.mulVec_diagonal]
            by_cases hk : k = j
            · subst hk; simp
            · simp [Pi.single_eq_of_ne hk]
          rw [hds, Matrix.mulVec_single]
          ext k; simp [mul_comm]
  have hΨ_colU : ∀ j : Fin r, Ψ *ᵥ (fun k ↦ svd.U k j) = svd.singVals j • (fun k ↦ svd.V k j) := by
    intro j
    have hΨT : Ψ = svd.V * Matrix.diagonal svd.singVals * svd.Uᵀ := by
      calc
        Ψ = Ψᵀ := hsymm.symm
        _ = (svd.U * Matrix.diagonal svd.singVals * svd.Vᵀ)ᵀ :=
            congrArg Matrix.transpose hfac
        _ = svd.V * Matrix.diagonal svd.singVals * svd.Uᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
    have hUt : svd.Uᵀ *ᵥ (fun l ↦ svd.U l j) = Pi.single j (1 : ℝ) := by
      ext a
      have hent := congrFun (congrFun svd.U_orthonormal a) j
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hent
    calc
      Ψ *ᵥ (fun k ↦ svd.U k j)
        = (svd.V * Matrix.diagonal svd.singVals * svd.Uᵀ) *ᵥ (fun k ↦ svd.U k j) :=
          congrArg (fun M ↦ M *ᵥ fun k ↦ svd.U k j) hΨT
      _ = svd.V *ᵥ (Matrix.diagonal svd.singVals *ᵥ (svd.Uᵀ *ᵥ (fun k ↦ svd.U k j))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = svd.singVals j • (fun k ↦ svd.V k j) := by
          rw [hUt]
          have hds : Matrix.diagonal svd.singVals *ᵥ Pi.single j (1 : ℝ) =
              Pi.single j (svd.singVals j) := by
            ext k
            rw [Matrix.mulVec_diagonal]
            by_cases hk : k = j
            · subst hk; simp
            · simp [Pi.single_eq_of_ne hk]
          rw [hds, Matrix.mulVec_single]
          ext k; simp [mul_comm]
  ext k j
  let w : Fin d → ℝ := fun l ↦ svd.U l j - svd.V l j
  have hΨw : Ψ *ᵥ w = -(svd.singVals j) • w := by
    change Ψ *ᵥ ((fun l ↦ svd.U l j) - (fun l ↦ svd.V l j)) = _
    rw [Matrix.mulVec_sub, hΨ_colU j, hΨ_colV j]
    ext l
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
    ring
  have hnonneg : 0 ≤ dotProduct w (Ψ *ᵥ w) := by
    simpa [star_trivial] using hΨ.dotProduct_mulVec_nonneg w
  rw [hΨw, dotProduct_smul, smul_eq_mul] at hnonneg
  have hww_nonneg : 0 ≤ dotProduct w w := Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (w l)
  have hlam : 0 < svd.singVals j := svd.singVals_pos j
  have hww_zero : dotProduct w w = 0 := by nlinarith
  have hsq : ∑ l : Fin d, (w l) ^ 2 = 0 := by simpa [dotProduct, sq] using hww_zero
  have hwk : (w k) ^ 2 = 0 :=
    le_antisymm
      (le_trans (Finset.single_le_sum (f := fun l : Fin d ↦ (w l) ^ 2)
        (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)) hsq.le)
      (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hwk)

/-- Lemma 2 (`lem:orthCols`, `main.tex:330-356`): for any matrix `Z` output by Algorithm 1 on
`Aᵀ A`, the columns of `A Z` are orthonormal: `(A Z)ᵀ (A Z) = I_r`. -/
theorem offline_mul_orthonormal {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin r) ℝ) (hZ : IsOfflineOutput (Aᵀ * A) r Z) :
    (A * Z)ᵀ * (A * Z) = 1 := by
  obtain ⟨svd, hDZ⟩ := isOfflineOutput_iff.mp hZ
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hUV : svd.U = svd.V := thinSVD_U_eq_V_of_posSemidef hpsd svd
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun k ↦ Real.sqrt (svd.singVals k)
  have hDsq : D * D = Matrix.diagonal svd.singVals := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    exact Real.mul_self_sqrt (svd.singVals_pos k).le
  have hAtA : Aᵀ * A = svd.V * D * (D * svd.Vᵀ) := by
    calc
      Aᵀ * A = svd.U * Matrix.diagonal svd.singVals * svd.Vᵀ := svd.factor_eq
      _ = svd.V * (D * D) * svd.Vᵀ := by rw [hUV, hDsq]
      _ = svd.V * D * (D * svd.Vᵀ) := by simp only [Matrix.mul_assoc]
  have hD_symm : Dᵀ = D := Matrix.diagonal_transpose _
  calc
    (A * Z)ᵀ * (A * Z) = Zᵀ * (Aᵀ * A) * Z := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Zᵀ * (svd.V * D * (D * svd.Vᵀ)) * Z :=
      congrArg (fun M ↦ Zᵀ * M * Z) hAtA
    _ = (D * svd.Vᵀ * Z)ᵀ * (D * svd.Vᵀ * Z) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hD_symm, Matrix.mul_assoc]
    _ = 1ᵀ * 1 := by rw [hDZ]
    _ = 1 := by simp

/-- Invariance under choice of right-inverse (`main.tex:336`): for a fixed Thin SVD `(U, Λ, V)`
of `Aᵀ A`, any two right-inverses `Z₁, Z₂` of `√Λ Vᵀ` yield the exact same matrix `A Z₁ = A Z₂`. -/
theorem offline_mul_invariant {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (svd : ThinSVD (Aᵀ * A) r) (Z₁ Z₂ : Matrix (Fin d) (Fin r) ℝ)
    (hZ₁ : Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ * Z₁ = 1)
    (hZ₂ : Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ * Z₂ = 1) :
    A * Z₁ = A * Z₂ := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hUV : svd.U = svd.V := thinSVD_U_eq_V_of_posSemidef hpsd svd
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun k ↦ Real.sqrt (svd.singVals k)
  have hDsq : D * D = Matrix.diagonal svd.singVals := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    exact Real.mul_self_sqrt (svd.singVals_pos k).le
  have hAtA : Aᵀ * A = svd.V * D * (D * svd.Vᵀ) := by
    calc
      Aᵀ * A = svd.U * Matrix.diagonal svd.singVals * svd.Vᵀ := svd.factor_eq
      _ = svd.V * (D * D) * svd.Vᵀ := by rw [hUV, hDsq]
      _ = svd.V * D * (D * svd.Vᵀ) := by simp only [Matrix.mul_assoc]
  have hdiff0 : D * svd.Vᵀ * (Z₁ - Z₂) = 0 := by
    rw [Matrix.mul_sub, hZ₁, hZ₂, sub_self]
  have hgram0 : (A * (Z₁ - Z₂))ᵀ * (A * (Z₁ - Z₂)) = 0 := by
    calc
      (A * (Z₁ - Z₂))ᵀ * (A * (Z₁ - Z₂))
        = (Z₁ - Z₂)ᵀ * (Aᵀ * A) * (Z₁ - Z₂) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Z₁ - Z₂)ᵀ * (svd.V * D * (D * svd.Vᵀ)) * (Z₁ - Z₂) :=
          congrArg (fun M ↦ (Z₁ - Z₂)ᵀ * M * (Z₁ - Z₂)) hAtA
      _ = (Z₁ - Z₂)ᵀ * (svd.V * D) * (D * svd.Vᵀ * (Z₁ - Z₂)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hdiff0, Matrix.mul_zero]
  have hAZ0 : A * (Z₁ - Z₂) = 0 := eq_zero_of_transpose_mul_self_eq_zero hgram0
  rw [Matrix.mul_sub, sub_eq_zero] at hAZ0
  exact hAZ0

/-- Given any output `Z` of Algorithm 1 on `Aᵀ A` (via Thin SVD `svd` of `Aᵀ A`), `(A Z, √Λ, V)`
is a Thin SVD of `A` (`main.tex:358`). -/
def offlineThinSVD {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (svd : ThinSVD (Aᵀ * A) r) (Z : Matrix (Fin d) (Fin r) ℝ)
    (hZ : Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ * Z = 1) :
    ThinSVD A r where
  U := A * Z
  singVals := fun k ↦ Real.sqrt (svd.singVals k)
  V := svd.V
  U_orthonormal := offline_mul_orthonormal A Z (isOfflineOutput_iff.mpr ⟨svd, hZ⟩)
  V_orthonormal := svd.V_orthonormal
  singVals_pos := fun k ↦ Real.sqrt_pos.mpr (svd.singVals_pos k)
  singVals_antitone := fun _ _ hab ↦ Real.sqrt_le_sqrt (svd.singVals_antitone hab)
  factor_eq := by
    have hpsd : (Aᵀ * A).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
    have hUV : svd.U = svd.V := thinSVD_U_eq_V_of_posSemidef hpsd svd
    let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun k ↦ Real.sqrt (svd.singVals k)
    have hDsq : D * D = Matrix.diagonal svd.singVals := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext k
      exact Real.mul_self_sqrt (svd.singVals_pos k).le
    have hAtA : Aᵀ * A = svd.V * D * (D * svd.Vᵀ) := by
      calc
        Aᵀ * A = svd.U * Matrix.diagonal svd.singVals * svd.Vᵀ := svd.factor_eq
        _ = svd.V * (D * D) * svd.Vᵀ := by rw [hUV, hDsq]
        _ = svd.V * D * (D * svd.Vᵀ) := by simp only [Matrix.mul_assoc]
    have hVt_kill : D * svd.Vᵀ * (1 - Z * D * svd.Vᵀ) = 0 := by
      calc
        D * svd.Vᵀ * (1 - Z * D * svd.Vᵀ)
          = D * svd.Vᵀ - (D * svd.Vᵀ * Z) * D * svd.Vᵀ := by
            simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = D * svd.Vᵀ - 1 * D * svd.Vᵀ := by rw [hZ]
        _ = 0 := by simp
    let E : Matrix (Fin n) (Fin d) ℝ := A - A * Z * D * svd.Vᵀ
    have hE_eq : E = A * (1 - Z * D * svd.Vᵀ) := by
      simp only [E, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    have hEtE : Eᵀ * E = 0 := by
      calc
        Eᵀ * E = (1 - Z * D * svd.Vᵀ)ᵀ * (Aᵀ * A) * (1 - Z * D * svd.Vᵀ) := by
          rw [hE_eq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (1 - Z * D * svd.Vᵀ)ᵀ * (svd.V * D * (D * svd.Vᵀ)) * (1 - Z * D * svd.Vᵀ) :=
          congrArg (fun M ↦ (1 - Z * D * svd.Vᵀ)ᵀ * M * (1 - Z * D * svd.Vᵀ)) hAtA
        _ = (1 - Z * D * svd.Vᵀ)ᵀ * (svd.V * D) * (D * svd.Vᵀ * (1 - Z * D * svd.Vᵀ)) := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hVt_kill, Matrix.mul_zero]
    exact sub_eq_zero.mp (eq_zero_of_transpose_mul_self_eq_zero hEtE)

/-- Theorem 3 (`thm:ram`, `main.tex:284-286`, repaired with the squared norm `‖A_{i•} Z‖₂²`
matching `main.tex:303,381,440`): for any output `Z` of Algorithm 1 on `Aᵀ A`,
`s_A(a_i) = ‖(A Z)_{i•}‖₂²` for every row `i`. -/
theorem ram_sensitivity_eq_sq {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin r) ℝ) (hZ : IsOfflineOutput (Aᵀ * A) r Z) (i : Fin n) :
    sensitivity A i = ‖rowVec (A * Z) i‖ ^ 2 := by
  obtain ⟨svd, hDZ⟩ := isOfflineOutput_iff.mp hZ
  exact sensitivity_eq_row_norm_sq (offlineThinSVD A svd Z hDZ) i

/-- Equivalent Algorithm 2 Line 440 form of Theorem 3: `s_A(a_i) = ‖Zᵀ a_i‖₂²`. -/
theorem ram_sensitivity_eq_transpose_mulVec_norm_sq {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin r) ℝ) (hZ : IsOfflineOutput (Aᵀ * A) r Z) (i : Fin n) :
    sensitivity A i = ‖WithLp.toLp 2 (Zᵀ *ᵥ (rowVec A i).ofLp)‖ ^ 2 := by
  rw [ram_sensitivity_eq_sq A Z hZ i]
  have hvec : rowVec (A * Z) i = WithLp.toLp 2 (Zᵀ *ᵥ (rowVec A i).ofLp) := by
    ext j
    simp only [rowVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      mul_comm]
  rw [hvec]

/-- Canonical deterministic realization of Algorithm 1 (`alg:offline`, `main.tex:362-377`):
takes `Ψ ∈ ℝ^{d × d}`, chooses a Thin SVD `(U, Λ, V)` of `Ψ`, and returns `Z = V (√Λ)⁻¹`. -/
def offlineAlg {d : ℕ} (Ψ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin Ψ.rank) ℝ :=
  let svd := (exists_thinSVD Ψ).some
  svd.V * Matrix.diagonal fun k ↦ (Real.sqrt (svd.singVals k))⁻¹

/-- `offlineAlg Ψ` always satisfies `IsOfflineOutput Ψ Ψ.rank` (existence of a right-inverse in
Algorithm 1, `main.tex:325`). -/
theorem offlineAlg_isOfflineOutput {d : ℕ} (Ψ : Matrix (Fin d) (Fin d) ℝ) :
    IsOfflineOutput Ψ Ψ.rank (offlineAlg Ψ) := by
  rw [isOfflineOutput_iff]
  let svd := (exists_thinSVD Ψ).some
  refine ⟨svd, ?_⟩
  change Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ *
      (svd.V * Matrix.diagonal fun k ↦ (Real.sqrt (svd.singVals k))⁻¹) = 1
  calc
    Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ *
        (svd.V * Matrix.diagonal fun k ↦ (Real.sqrt (svd.singVals k))⁻¹)
      = Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * (svd.Vᵀ * svd.V) *
          Matrix.diagonal fun k ↦ (Real.sqrt (svd.singVals k))⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) *
          Matrix.diagonal fun k ↦ (Real.sqrt (svd.singVals k))⁻¹ := by
        rw [svd.V_orthonormal, Matrix.mul_one]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        have hfun : (fun k : Fin Ψ.rank ↦
            Real.sqrt (svd.singVals k) * (Real.sqrt (svd.singVals k))⁻¹) = fun _ ↦ 1 := by
          ext k
          exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (svd.singVals_pos k)).ne'
        rw [hfun, Matrix.diagonal_one]

/-- Existence of a valid Algorithm 1 output `Z ∈ ℝ^{d × rank(A)}` for `Aᵀ A`. -/
theorem exists_offlineOutput {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∃ Z : Matrix (Fin d) (Fin A.rank) ℝ, IsOfflineOutput (Aᵀ * A) A.rank Z := by
  have hrk : (Aᵀ * A).rank = A.rank := rank_transpose_mul_self A
  refine ⟨(offlineAlg (Aᵀ * A)).submatrix id (Fin.cast hrk.symm), ?_⟩
  obtain ⟨svd, hDZ⟩ := isOfflineOutput_iff.mp (offlineAlg_isOfflineOutput (Aᵀ * A))
  let svd' : ThinSVD (Aᵀ * A) A.rank :=
    { U := svd.U.submatrix id (Fin.cast hrk.symm)
      singVals := fun k ↦ svd.singVals (Fin.cast hrk.symm k)
      V := svd.V.submatrix id (Fin.cast hrk.symm)
      U_orthonormal := by
        ext a b
        have hent := congrFun (congrFun svd.U_orthonormal (Fin.cast hrk.symm a))
          (Fin.cast hrk.symm b)
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hent
      V_orthonormal := by
        ext a b
        have hent := congrFun (congrFun svd.V_orthonormal (Fin.cast hrk.symm a))
          (Fin.cast hrk.symm b)
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hent
      singVals_pos := fun k ↦ svd.singVals_pos _
      singVals_antitone := fun _ _ hab ↦ svd.singVals_antitone hab
      factor_eq := by
        conv_lhs => rw [svd.factor_eq]
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          Matrix.submatrix_apply, id_eq]
        let e : Fin (Aᵀ * A).rank ≃ Fin A.rank := (Fin.castOrderIso hrk).toEquiv
        refine Fintype.sum_equiv e _ _ fun x ↦ ?_
        have hinner :
            (∑ y : Fin (Aᵀ * A).rank,
              svd.U i y * if y = x then svd.singVals y else 0) =
            ∑ y : Fin A.rank,
              svd.U i (Fin.cast hrk.symm y) *
                if y = e x then svd.singVals (Fin.cast hrk.symm y) else 0 := by
          refine Fintype.sum_equiv e _ _ fun y ↦ ?_
          have h1 : Fin.cast hrk.symm (e y) = y := e.symm_apply_apply y
          simp only [h1, e.injective.eq_iff]
        have h2 : Fin.cast hrk.symm (e x) = x := e.symm_apply_apply x
        rw [hinner, h2] }
  rw [isOfflineOutput_iff]
  refine ⟨svd', ?_⟩
  ext a b
  have hent := congrFun (congrFun hDZ (Fin.cast hrk.symm a)) (Fin.cast hrk.symm b)
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, svd'] at hent ⊢
  let e : Fin A.rank ≃ Fin (Aᵀ * A).rank := (Fin.castOrderIso hrk.symm).toEquiv
  have hsum : ∀ x : Fin d,
      ∑ x_1 : Fin A.rank,
        (if a = x_1 then √(svd.singVals (Fin.cast hrk.symm a)) else 0) *
          svd.V x (Fin.cast hrk.symm x_1) =
      ∑ x_1 : Fin (Aᵀ * A).rank,
        (if Fin.cast hrk.symm a = x_1 then √(svd.singVals (Fin.cast hrk.symm a)) else 0) *
          svd.V x x_1 := by
    intro x
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    simp [e, Fin.ext_iff]
  simp_rw [hsum]
  simpa only [Fin.ext_iff, Fin.val_cast] using hent

/-- Sensitivity oracle computed solely from the `d × d` Gram matrix `Ψ` via `offlineAlg`:
`gramSensitivity Ψ a = ‖(offlineAlg Ψ)ᵀ a‖₂²`. -/
def gramSensitivity {d : ℕ} (Ψ : Matrix (Fin d) (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp 2 ((offlineAlg Ψ)ᵀ *ᵥ a.ofLp)‖ ^ 2

/-- For every prefix `A_n`, `gramSensitivity (A_nᵀ A_n) a_i` equals `sensitivity A_n i`. -/
theorem gramSensitivity_eq_sensitivity {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    gramSensitivity (Aᵀ * A) (rowVec A i) = sensitivity A i :=
  (ram_sensitivity_eq_transpose_mulVec_norm_sq A (offlineAlg (Aᵀ * A))
    (offlineAlg_isOfflineOutput (Aᵀ * A)) i).symm

/-- Arithmetic-operation count model for Algorithm 1 on a `d × d` matrix of rank `r ≤ d`:
`d³` operations for the Thin SVD (`main.tex:301`), `r` square roots/inversions, and `d * r`
scalings to form `Z = V D⁻¹`. -/
def offlineAlgOps (d r : ℕ) : ℕ :=
  d ^ 3 + r + d * r

/-- Algorithm 1 uses at most `3 d³` scalar arithmetic operations (`O(d³)` scalar time, i.e.
`O(d²)` row-vector operations as in Theorem 3, `main.tex:285`). -/
theorem offlineAlgOps_le {d r : ℕ} (hr : r ≤ d) :
    offlineAlgOps d r ≤ 3 * d ^ 3 := by
  unfold offlineAlgOps
  have h1 : r ≤ d ^ 3 := le_trans hr (Nat.le_self_pow (by norm_num) d)
  have h2 : d * r ≤ d ^ 3 := by
    calc
      d * r ≤ d * d := Nat.mul_le_mul_left d hr
      _ = d ^ 2 := (sq d).symm
      _ ≤ d ^ 3 := by
        cases d with
        | zero => simp
        | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num)
  omega

/-- Counterexample refuting the literal un-squared formula `s_A(a_i) = ‖A_{i•} Z‖₂` in
`main.tex:285` and `main.tex:359` (Formalization Note 2): for `A = [[1], [1]] ∈ ℝ^{2 × 1}` and
`Z = [[1 / √2]] ∈ ℝ^{1 × 1}`, `Z` is a valid Algorithm 1 output on `Aᵀ A = [[2]]`, yet
`s_A(a_0) = 1 / 2 ≠ 1 / √2 = ‖A_{0•} Z‖₂`. -/
theorem ram_unsquared_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let Z : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(Real.sqrt 2)⁻¹]]
    IsOfflineOutput (Aᵀ * A) 1 Z ∧
      sensitivity A 0 = 1 / 2 ∧
      ‖rowVec (A * Z) 0‖ = (Real.sqrt 2)⁻¹ ∧
      sensitivity A 0 ≠ ‖rowVec (A * Z) 0‖ := by
  intro A Z
  have hAtA : Aᵀ * A = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  let svd : ThinSVD (Aᵀ * A) 1 :=
    { U := 1
      singVals := fun _ ↦ 2
      V := 1
      U_orthonormal := by simp
      V_orthonormal := by simp
      singVals_pos := fun _ ↦ by norm_num
      singVals_antitone := fun _ _ _ ↦ le_refl 2
      factor_eq := by simp [hAtA] }
  have hDZ : Matrix.diagonal (fun k ↦ Real.sqrt (svd.singVals k)) * svd.Vᵀ * Z = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [svd, Z, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hout : IsOfflineOutput (Aᵀ * A) 1 Z := isOfflineOutput_iff.mpr ⟨svd, hDZ⟩
  have hnorm : ‖rowVec (A * Z) 0‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖rowVec (A * Z) 0‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [A, Z, Real.norm_eq_abs, sq_abs]
    have hnn1 : 0 ≤ ‖rowVec (A * Z) 0‖ := norm_nonneg _
    have hnn2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
    nlinarith
  have hsens : sensitivity A 0 = 1 / 2 := by
    rw [ram_sensitivity_eq_sq A Z hout 0, hnorm, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hne : sensitivity A 0 ≠ ‖rowVec (A * Z) 0‖ := by
    rw [hsens, hnorm]
    intro heq
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [inv_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hout, hsens, hnorm, hne⟩

/-! ### Stream prefix rank and threshold monotonicity (for Section 7) -/

/-- Prefix rank `r_n = rank(A_n)` cannot decrease when a new row arrives (`main.tex:511`). -/
theorem rank_prefix_step_mono {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (prefixMatrix a n).rank ≤ (prefixMatrix a (n + 1)).rank := by
  let P : Matrix (Fin n) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ if i.castSucc = j then 1 else 0
  have hmul : P * prefixMatrix a (n + 1) = prefixMatrix a n := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, prefixMatrix_apply, Fin.val_castSucc]
  rw [← hmul]
  exact Matrix.rank_mul_le_right P (prefixMatrix a (n + 1))

/-- Prefix rank `r_n = rank(A_n)` is monotone in `n`. -/
theorem rank_prefix_mono {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) {m n : ℕ} (h : m ≤ n) :
    (prefixMatrix a m).rank ≤ (prefixMatrix a n).rank := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (rank_prefix_step_mono a _)

/-- Prefix rank is always bounded above by `d` (`main.tex:512`). -/
theorem rank_prefix_le_dim {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (prefixMatrix a n).rank ≤ d := by
  simpa [Fintype.card_fin] using Matrix.rank_le_width (prefixMatrix a n)

/-- A matrix with a nonzero row has strictly positive rank. -/
theorem rank_pos_of_row_ne_zero {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {i : Fin n}
    (hi : A i ≠ 0) :
    0 < A.rank := by
  by_contra h
  have hr0 : A.rank = 0 := Nat.eq_zero_of_not_pos h
  obtain ⟨svd⟩ := exists_thinSVD A
  have hA0 : A = 0 := by
    conv_lhs => rw [svd.factor_eq]
    ext a b
    simp [Matrix.mul_apply, hr0]
  apply hi
  ext j
  simp [hA0]

/-- A nonzero matrix has strictly positive rank. -/
theorem rank_pos_of_ne_zero {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} (hA : A ≠ 0) :
    0 < A.rank := by
  have hex : ∃ i : Fin n, A i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA
    ext i j
    exact congrFun (hall i) j
  obtain ⟨i, hi⟩ := hex
  exact rank_pos_of_row_ne_zero hi

/-- Algorithm 2's survival threshold `s_n(a_i) / (s_n(a_i) + r_n)` is monotonically non-increasing
as new rows arrive in the stream. -/
theorem keepThreshold_step_antitone {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (i : Fin n) :
    keepThreshold a (n + 1) i.castSucc ≤ keepThreshold a n i := by
  by_cases hai : a i = 0
  · have hrow : prefixMatrix a (n + 1) i.castSucc = 0 := by
      ext j
      change prefixMatrix a (n + 1) i.castSucc j = 0
      rw [prefixMatrix_apply, Fin.val_castSucc, hai]
      rfl
    have hs0 : sensitivity (prefixMatrix a (n + 1)) i.castSucc = 0 :=
      sensitivity_eq_zero_of_row_eq_zero _ _ hrow
    rw [keepThreshold_eq_zero_of_sensitivity_eq_zero a (n + 1) i.castSucc hs0]
    exact keepThreshold_nonneg a n i
  · have hrow : prefixMatrix a n i ≠ 0 := by
      intro h0
      apply hai
      ext j
      have hj := congrFun h0 j
      change (a i).ofLp j = 0
      simpa only [prefixMatrix_apply, Pi.zero_apply] using hj
    have hrn : 0 < (prefixMatrix a n).rank := rank_pos_of_row_ne_zero hrow
    have hrn1 : 0 < (prefixMatrix a (n + 1)).rank :=
      lt_of_lt_of_le hrn (rank_prefix_step_mono a n)
    rw [keepThreshold_of_rank_pos a (n + 1) i.castSucc hrn1,
      keepThreshold_of_rank_pos a n i hrn]
    set s₁ := sensitivity (prefixMatrix a (n + 1)) i.castSucc
    set s₀ := sensitivity (prefixMatrix a n) i
    set r₁ : ℝ := ((prefixMatrix a (n + 1)).rank : ℝ)
    set r₀ : ℝ := ((prefixMatrix a n).rank : ℝ)
    have hs₁0 : 0 ≤ s₁ := sensitivity_nonneg _ _
    have hs₀0 : 0 ≤ s₀ := sensitivity_nonneg _ _
    have hs_le : s₁ ≤ s₀ := sensitivity_prefix_step_antitone a n i
    have hr₀_pos : 0 < r₀ := Nat.cast_pos.mpr hrn
    have hr₁_pos : 0 < r₁ := Nat.cast_pos.mpr hrn1
    have hr_le : r₀ ≤ r₁ := Nat.cast_le.mpr (rank_prefix_step_mono a n)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Iterated antitonicity of Algorithm 2's survival threshold across any stream steps `m ≤ n`. -/
theorem keepThreshold_antitone {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    keepThreshold a n (Fin.castLE hmn i) ≤ keepThreshold a m i := by
  induction hmn with
  | refl => exact le_refl _
  | @step k hmk ih =>
    have hstep := keepThreshold_step_antitone a k (Fin.castLE hmk i)
    exact le_trans hstep ih

end

end Papers.arxiv_2002_06296
