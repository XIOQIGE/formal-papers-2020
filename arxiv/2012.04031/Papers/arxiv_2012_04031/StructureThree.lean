module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04031.StructureNMinusTwo

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 7.3: Structure Theorem for $k = 3$

Formalizes Section 7.3 of *Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices*
(`arXiv:2012.04031`) under standard Lean axioms: Lemma `lem:n-1orn-2`, the $n = 6$ exclusion when
all $5 \times 5$ principal minors vanish, the $(n - 1)$ and $(n - 2)$ submatrix extension cases,
and Theorem `thm:k3` for all $n \ge 5$.

## Main declarations

- `isDiagonallyCongruent_genMat_iff_perm`, `IsNLS.submatrix_of_isUnit_det`,
  `IsNLS.submatrix_equiv`: permutation and submatrix invariance helpers for diagonal congruence to
  $G(n, k)$ and NLS.
- `exists_ne_zero_principalMinor_sub_one_or_two`: Lemma `lem:n-1orn-2` — every nonsingular
  symmetric $n \times n$ matrix ($n \ge 2$) has a nonzero principal minor of size $n - 1$ or
  $n - 2$.
- `not_isNLS_three_six_of_all_five_minors_zero`: $(6, 3)$-NLS exclusion when all $5 \times 5$
  principal minors vanish via a $R(3, 3) \le 6$ triangle argument on $M^{-1}$.
- `step_of_submatrix_n_sub_one`, `step_of_submatrix_n_sub_two`: extending diagonal congruence from
  an $(n - 1) \times (n - 1)$ ($n \ge 6$) or $(n - 2) \times (n - 2)$ ($n \ge 7$) principal
  submatrix to all of $M$.
- `thm_k3`: Theorem `thm:k3` — every $(n, 3)$-NLS matrix ($n \ge 5$) is diagonally congruent to
  $G(n, 3)$.

## Source correspondence

- Section 7.3 (`revision.tex`, L978–1125): `thm_k3`,
  `exists_ne_zero_principalMinor_sub_one_or_two` (`lem:n-1orn-2`, L988–993),
  `step_of_submatrix_n_sub_one` (L1000–1066), `step_of_submatrix_n_sub_two` (L1071–1105),
  `not_isNLS_three_six_of_all_five_minors_zero` (L1111–1124).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Finset

/-! ### 1. Permutation and Submatrix Helpers -/

/-- Diagonal congruence to $G(n, k)$ is invariant under simultaneous row/column permutations. -/
theorem isDiagonallyCongruent_genMat_iff_perm {n k : ℕ} (hk : 2 ≤ k) (e : Fin n ≃ Fin n)
    {M : Matrix (Fin n) (Fin n) ℝ} :
    IsDiagonallyCongruent (M.submatrix e e) (genMat n k) ↔
      IsDiagonallyCongruent M (genMat n k) := by
  constructor
  · intro h
    have h1 := h.submatrix e.symm.toEmbedding
    have hM : (M.submatrix e e).submatrix e.symm.toEmbedding e.symm.toEmbedding = M := by
      ext i j; simp
    rw [hM, genMat_submatrix hk e.symm.toEmbedding] at h1
    exact h1
  · intro h
    have h1 := h.submatrix e.toEmbedding
    rwa [genMat_submatrix hk e.toEmbedding] at h1

/-- Any nonsingular principal submatrix of an $(n, k)$-NLS matrix is $(m, k)$-NLS. -/
theorem IsNLS.submatrix_of_isUnit_det {m n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNLS k M)
    (e : Fin m ↪ Fin n) (hdet : IsUnit (M.submatrix e e).det) :
    IsNLS k (M.submatrix e e) := by
  have hM' := hM
  rw [isNLS_def, isLocallySingular_def] at hM' ⊢
  refine ⟨⟨(isKLocallyPosSemidef_def _ _).mpr ⟨hM'.1.1.isHermitian.submatrix e, fun s hs ↦ ?_⟩,
    fun s hs ↦ ?_⟩, hdet⟩
  · have hsub := hM'.1.1.submatrix_posSemidef (s := s.map e) (by simpa using hs)
    let φ : s → ↥(s.map e) := fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
    exact hsub.submatrix φ
  · rw [Matrix.principalMinor_submatrix]
    exact hM'.1.2 (s.map e) (by simpa using hs)

/-- Simultaneous row/column permutation preserves `IsNLS k`. -/
theorem IsNLS.submatrix_equiv {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNLS k M)
    (e : Fin n ≃ Fin n) : IsNLS k (M.submatrix e e) := by
  have hM' := hM
  rw [isNLS_def, isLocallySingular_def] at hM'
  refine hM.submatrix_of_isUnit_det e.toEmbedding ?_
  change IsUnit (M.submatrix e e).det
  rw [Matrix.det_submatrix_equiv_self]
  exact hM'.2

private theorem exists_perm_extend_emb {r n : ℕ} (hr : r ≤ n) (e : Fin r ↪ Fin n) :
    ∃ σ : Fin n ≃ Fin n, ∀ a : Fin r, σ (Fin.castLE hr a) = e a := by
  let s : Finset (Fin n) := Finset.univ.map e
  have hsc : (sᶜ : Finset (Fin n)).card = n - r := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let φ : Fin (n - r) ≃ ↥(sᶜ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hsc)).symm
  let f : Fin n → Fin n := fun i ↦ if h : i.1 < r then e ⟨i.1, h⟩ else (φ ⟨i.1 - r, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (e.injective hij))
    · have hmem : e ⟨i.1, hi⟩ ∈ s := Finset.mem_map.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩
      exact absurd (hij ▸ hmem) (Finset.mem_compl.mp (φ ⟨j.1 - r, by omega⟩).2)
    · have hmem : e ⟨j.1, hj⟩ ∈ s := Finset.mem_map.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
      exact absurd (hij.symm ▸ hmem) (Finset.mem_compl.mp (φ ⟨i.1 - r, by omega⟩).2)
    · have hidx := congrArg Fin.val (φ.injective (Subtype.ext hij))
      exact Fin.ext (by dsimp at hidx; omega)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩)
  refine ⟨σ, fun a ↦ ?_⟩
  change f (Fin.castLE hr a) = e a
  simp [f, a.2]

private theorem principalMinor_orderEmb {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {s : Finset (Fin n)} (hs : s.card = r) :
    (M.submatrix (s.orderEmbOfFin hs).toEmbedding (s.orderEmbOfFin hs).toEmbedding).det =
      M.principalMinor s := by
  rw [Matrix.principalMinor_def]
  let φ : s ≃ Fin r := (s.orderIsoOfFin hs).symm.toEquiv
  have hmat : M.submatrix (s.orderEmbOfFin hs).toEmbedding (s.orderEmbOfFin hs).toEmbedding =
      (M.submatrix Subtype.val Subtype.val).reindex φ φ := by
    ext a b; simp [φ, Matrix.reindex_apply, Equiv.symm_symm]
  rw [hmat, Matrix.det_reindex_self]

private theorem det_three_symm_diag_zero (a b c : ℝ) :
    !![(0 : ℝ), a, b; a, 0, c; b, c, 0].det = 2 * a * b * c := by
  rw [Matrix.det_fin_three]; simp; ring

private theorem det_three_symm_diag_one (a b c : ℝ) :
    !![(1 : ℝ), a, b; a, 1, c; b, c, 1].det = 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by
  rw [Matrix.det_fin_three]; simp; ring

/-! ### 2. Lemma `lem:n-1orn-2` -/

/-- **Lemma `lem:n-1orn-2`**: Every nonsingular symmetric $n \times n$ matrix ($n \ge 2$) has a
nonzero principal minor of size $n - 1$ or $n - 2$. -/
theorem exists_ne_zero_principalMinor_sub_one_or_two {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hunit : IsUnit M.det) :
    (∃ s : Finset (Fin n), s.card = n - 1 ∧ M.principalMinor s ≠ 0) ∨
      (∃ s : Finset (Fin n), s.card = n - 2 ∧ M.principalMinor s ≠ 0) := by
  by_contra! h
  rcases h with ⟨h1, h2⟩
  let N : Matrix (Fin n) (Fin n) ℝ := M⁻¹
  have hN_symm : N.IsSymm := isHermitian_iff_isSymm.mp hM.inv
  have hN_diag : ∀ i : Fin n, N i i = 0 := fun i ↦ by
    have hj := jacobi_complementary_minors hunit ({i}ᶜ : Finset (Fin n))
    rw [compl_compl, principalMinor_singleton,
      h1 ({i}ᶜ) (by simp [Finset.card_compl])] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left hunit.ne_zero
  have hN_off : ∀ {i j : Fin n}, i ≠ j → N i j = 0 := fun {i j} hij ↦ by
    have hj := jacobi_complementary_minors hunit ({i, j}ᶜ : Finset (Fin n))
    have hc2 : ({i, j}ᶜ : Finset (Fin n)).card = n - 2 := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
    rw [compl_compl, h2 ({i, j}ᶜ) hc2] at hj
    have hmin : N.principalMinor {i, j} = 0 :=
      (mul_eq_zero.mp hj.symm).resolve_left hunit.ne_zero
    rw [principalMinor_pair N hij, hN_diag i, hN_diag j, hN_symm.apply i j] at hmin
    have hsq : N i j * N i j = 0 := by linarith
    exact mul_self_eq_zero.mp hsq
  have hN0 : N = 0 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · exact hN_diag i
    · exact hN_off hij
  have hdet0 : N.det = 0 := by
    rw [hN0]; exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun _ ↦ rfl
  have hmul := congrArg Matrix.det (Matrix.mul_nonsing_inv M hunit)
  rw [Matrix.det_mul, show M⁻¹ = N from rfl, hdet0, mul_zero, Matrix.det_one] at hmul
  exact zero_ne_one hmul

/-! ### 3. The `n = 6` Exclusion When All `5 × 5` Principal Minors Vanish -/

private theorem exists_zero_triangle_of_three_minors_zero {N : Matrix (Fin 6) (Fin 6) ℝ}
    (hN_symm : N.IsSymm) (hN_diag : ∀ i, N i i = 0)
    (hN_three : ∀ s : Finset (Fin 6), s.card = 3 → N.principalMinor s = 0) :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ N a b = 0 ∧ N a c = 0 ∧ N b c = 0 := by
  have htri : ∀ {x y z : Fin 6}, x ≠ y → x ≠ z → y ≠ z →
      N x y = 0 ∨ N x z = 0 ∨ N y z = 0 := fun {x y z} hxy hxz hyz ↦ by
    have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]; simp [hxy, hxz]
    have h0 := hN_three {x, y, z} hcard
    rw [principalMinor_triple N hxy hxz hyz, hN_diag x, hN_diag y, hN_diag z, hN_symm.apply x y,
      hN_symm.apply x z, hN_symm.apply y z, det_three_symm_diag_zero] at h0
    have hprod : N x y * N x z * N y z = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hxy0 | hyz0
    · rcases mul_eq_zero.mp hxy0 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr hyz0)
  classical
  let rest : Finset (Fin 6) := Finset.univ.erase 0
  let s0 : Finset (Fin 6) := rest.filter fun x ↦ N 0 x = 0
  let s1 : Finset (Fin 6) := rest.filter fun x ↦ N 0 x ≠ 0
  have hsum : s0.card + s1.card = 5 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := rest) (p := fun x ↦ N 0 x = 0)
    simpa [s0, s1, rest] using hpart
  by_cases h1 : 3 ≤ s1.card
  · obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h1
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht_card
    have ha : a ∈ s1 := ht_sub (Finset.mem_insert_self a _)
    have hb : b ∈ s1 := ht_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have hc : c ∈ s1 := ht_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self c)))
    have ha0 : (0 : Fin 6) ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1.symm
    have hb0 : (0 : Fin 6) ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1.symm
    have hc0 : (0 : Fin 6) ≠ c := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1.symm
    have hn0a : N 0 a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hn0b : N 0 b ≠ 0 := (Finset.mem_filter.mp hb).2
    have hn0c : N 0 c ≠ 0 := (Finset.mem_filter.mp hc).2
    have hab0 : N a b = 0 := by
      rcases htri ha0 hb0 hab with h | h | h
      · exact absurd h hn0a
      · exact absurd h hn0b
      · exact h
    have hac0 : N a c = 0 := by
      rcases htri ha0 hc0 hac with h | h | h
      · exact absurd h hn0a
      · exact absurd h hn0c
      · exact h
    have hbc0 : N b c = 0 := by
      rcases htri hb0 hc0 hbc with h | h | h
      · exact absurd h hn0b
      · exact absurd h hn0c
      · exact h
    exact ⟨a, b, c, hab, hac, hbc, hab0, hac0, hbc0⟩
  · have h0 : 3 ≤ s0.card := by omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h0
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht_card
    have ha := ht_sub (Finset.mem_insert_self a _)
    have hb := ht_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have hc := ht_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self c)))
    have ha0 : (0 : Fin 6) ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1.symm
    have hb0 : (0 : Fin 6) ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1.symm
    have hc0 : (0 : Fin 6) ≠ c := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1.symm
    have hz0a : N 0 a = 0 := (Finset.mem_filter.mp ha).2
    have hz0b : N 0 b = 0 := (Finset.mem_filter.mp hb).2
    have hz0c : N 0 c = 0 := (Finset.mem_filter.mp hc).2
    rcases htri hab hac hbc with hab0 | hac0 | hbc0
    · exact ⟨0, a, b, ha0, hb0, hab, hz0a, hz0b, hab0⟩
    · exact ⟨0, a, c, ha0, hc0, hac, hz0a, hz0c, hac0⟩
    · exact ⟨0, b, c, hb0, hc0, hbc, hz0b, hz0c, hbc0⟩

private theorem principalMinor_compl_eq_zero_of_zero_triangle {N : Matrix (Fin 6) (Fin 6) ℝ}
    (hN_symm : N.IsSymm) (hN_diag : ∀ i, N i i = 0) {a b c d : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hzab : N a b = 0) (hzac : N a c = 0) (hzbc : N b c = 0) :
    N.principalMinor ({d}ᶜ : Finset (Fin 6)) = 0 := by
  classical
  have hcomp_card : (({a, b, c, d} : Finset (Fin 6))ᶜ).card = 2 := by
    have hcard4 : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
      · simp [hbd, hbc]
      · simp [had, hab, hac]
    rw [Finset.card_compl, Fintype.card_fin, hcard4]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcomp_card
  have hmem_uv : ∀ x : Fin 6, x ≠ d → x = a ∨ x = b ∨ x = c ∨ x = u ∨ x = v := fun x hxd ↦ by
    by_cases h4 : x ∈ ({a, b, c, d} : Finset (Fin 6))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl hxd
    · have h5 : x ∈ ({u, v} : Finset (Fin 6)) := by
        rw [← huv_eq]; exact Finset.mem_compl.mpr h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5
      rcases h5 with rfl | rfl <;> simp
  have ha_sub : a ∈ ({d}ᶜ : Finset (Fin 6)) :=
    Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr had)
  have hb_sub : b ∈ ({d}ᶜ : Finset (Fin 6)) :=
    Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hbd)
  have hc_sub : c ∈ ({d}ᶜ : Finset (Fin 6)) :=
    Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hcd)
  let B : Matrix ↥({d}ᶜ : Finset (Fin 6)) ↥({d}ᶜ : Finset (Fin 6)) ℝ :=
    N.submatrix Subtype.val Subtype.val
  have hvanish : ∀ (α β γ : ℝ),
      α * N a u + β * N b u + γ * N c u = 0 →
      α * N a v + β * N b v + γ * N c v = 0 →
      (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) →
      B.det = 0 := fun α β γ hu hv hne ↦ by
    let w : ↥({d}ᶜ : Finset (Fin 6)) → ℝ := fun x ↦
      if x.1 = a then α else if x.1 = b then β else if x.1 = c then γ else 0
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      rcases hne with h | h | h
      · exact h (by simpa [w] using congrFun hw0 ⟨a, ha_sub⟩)
      · exact h (by simpa [w, hab.symm] using congrFun hw0 ⟨b, hb_sub⟩)
      · exact h (by simpa [w, hac.symm, hbc.symm] using congrFun hw0 ⟨c, hc_sub⟩)
    have hw_mul : B *ᵥ w = 0 := by
      ext y
      have hsum : (B *ᵥ w) y = α * N y.1 a + β * N y.1 b + γ * N y.1 c := by
        have hsub : ∀ z : ↥({d}ᶜ : Finset (Fin 6)),
            z ≠ ⟨a, ha_sub⟩ → z ≠ ⟨b, hb_sub⟩ → z ≠ ⟨c, hc_sub⟩ → w z = 0 := by
          intro z hza hzb hzc
          simp [w, Subtype.ext_iff.not.mp hza, Subtype.ext_iff.not.mp hzb,
            Subtype.ext_iff.not.mp hzc]
        calc (B *ᵥ w) y
            = ∑ z : ↥({d}ᶜ : Finset (Fin 6)), N y.1 z.1 * w z := rfl
          _ = N y.1 a * w ⟨a, ha_sub⟩ + N y.1 b * w ⟨b, hb_sub⟩ + N y.1 c * w ⟨c, hc_sub⟩ := by
              have hs_sub : ({⟨a, ha_sub⟩, ⟨b, hb_sub⟩, ⟨c, hc_sub⟩} :
                  Finset ↥({d}ᶜ : Finset (Fin 6))) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hs_sub]
              · have h12 : (⟨a, ha_sub⟩ : ↥({d}ᶜ : Finset (Fin 6))) ∉
                    ({⟨b, hb_sub⟩, ⟨c, hc_sub⟩} : Finset ↥({d}ᶜ : Finset (Fin 6))) := by
                  simp [Subtype.ext_iff, hab, hac]
                have h23 : (⟨b, hb_sub⟩ : ↥({d}ᶜ : Finset (Fin 6))) ≠ ⟨c, hc_sub⟩ := by
                  simp [Subtype.ext_iff, hbc]
                rw [Finset.sum_insert h12, Finset.sum_pair h23]; ring
              · intro z _ hz
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
                rw [hsub z hz.1 hz.2.1 hz.2.2, mul_zero]
          _ = α * N y.1 a + β * N y.1 b + γ * N y.1 c := by
              simp [w, hab.symm, hac.symm, hbc.symm]; ring
      rw [hsum, Pi.zero_apply]
      have hyd : y.1 ≠ d := Finset.mem_singleton.not.mp (Finset.mem_compl.mp y.2)
      rcases hmem_uv y.1 hyd with hy | hy | hy | hy | hy
      · rw [hy]; simp [hN_diag a, hzab, hzac]
      · rw [hy]; simp [hN_symm.apply a b, hzab, hN_diag b, hzbc]
      · rw [hy]; simp [hN_symm.apply a c, hzac, hN_symm.apply b c, hzbc, hN_diag c]
      · rw [hy]; simpa [hN_symm.apply u a, hN_symm.apply u b, hN_symm.apply u c] using hu
      · rw [hy]; simpa [hN_symm.apply v a, hN_symm.apply v b, hN_symm.apply v c] using hv
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_mul⟩
  rw [Matrix.principalMinor_def]
  let c_a := N b u * N c v - N c u * N b v
  let c_b := N c u * N a v - N a u * N c v
  let c_c := N a u * N b v - N b u * N a v
  by_cases hcc : c_a ≠ 0 ∨ c_b ≠ 0 ∨ c_c ≠ 0
  · exact hvanish c_a c_b c_c (by dsimp [c_a, c_b, c_c]; ring)
      (by dsimp [c_a, c_b, c_c]; ring) hcc
  · push Not at hcc
    by_cases hau : N a u = 0 ∧ N a v = 0
    · exact hvanish 1 0 0 (by simp [hau.1]) (by simp [hau.2]) (Or.inl one_ne_zero)
    · by_cases hau0 : N a u ≠ 0
      · exact hvanish (-N b u) (N a u) 0 (by ring)
          (by have := hcc.2.2; dsimp [c_c] at this; linarith) (Or.inr (Or.inl hau0))
      · have hav0 : N a v ≠ 0 := fun h0 ↦ hau ⟨not_not.mp hau0, h0⟩
        exact hvanish (-N b v) (N a v) 0
          (by have := hcc.2.2; dsimp [c_c] at this; linarith) (by ring) (Or.inr (Or.inl hav0))

/-- Case $n = 6$ of Theorem `thm:k3`: an NLS matrix in $\mathcal{S}^{6,3}$ cannot have all
$5 \times 5$ principal minors equal to zero. -/
theorem not_isNLS_three_six_of_all_five_minors_zero {M : Matrix (Fin 6) (Fin 6) ℝ}
    (hM : IsNLS 3 M) (h5 : ∀ s : Finset (Fin 6), s.card = 5 → M.principalMinor s = 0) :
    False := by
  have hdiag := diag_pos_of_isNLS (by decide : 2 ≤ 3) (by decide : 3 ≤ 6) hM
  have hM_copy := hM; rw [isNLS_def, isLocallySingular_def] at hM_copy
  obtain ⟨⟨hM_k, hM_min⟩, hM_unit⟩ := hM_copy
  let N : Matrix (Fin 6) (Fin 6) ℝ := M⁻¹
  have hN_symm : N.IsSymm := isHermitian_iff_isSymm.mp hM_k.isHermitian.inv
  have hN_diag : ∀ i : Fin 6, N i i = 0 := fun i ↦ by
    have hj := jacobi_complementary_minors hM_unit ({i}ᶜ : Finset (Fin 6))
    rw [compl_compl, principalMinor_singleton, h5 ({i}ᶜ) (by simp [Finset.card_compl])] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left hM_unit.ne_zero
  have hN_three : ∀ s : Finset (Fin 6), s.card = 3 → N.principalMinor s = 0 := fun s hs ↦ by
    have hj := jacobi_complementary_minors hM_unit sᶜ
    rw [compl_compl, hM_min sᶜ (by rw [Finset.card_compl, Fintype.card_fin, hs])] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left hM_unit.ne_zero
  obtain ⟨a, b, c, hab, hac, hbc, hzab, hzac, hzbc⟩ :=
    exists_zero_triangle_of_three_minors_zero hN_symm hN_diag hN_three
  have hlt : ({a, b, c} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
    have hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
    simp [hcard3]
  obtain ⟨d, _, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
  have hmin0 := principalMinor_compl_eq_zero_of_zero_triangle hN_symm hN_diag hab hac hbc
    (Ne.symm hd_not.1) (Ne.symm hd_not.2.1) (Ne.symm hd_not.2.2) hzab hzac hzbc
  have hj := jacobi_complementary_minors hM_unit ({d} : Finset (Fin 6))
  rw [principalMinor_singleton, hmin0, mul_zero] at hj
  exact (hdiag d).ne' hj

/-! ### 4. Last-Column Classification and Submatrix Extension Cases -/

private theorem det_three_genMat_three_col (a b : ℝ) :
    !![(1 : ℝ), -(1 / 2 : ℝ), a; -(1 / 2 : ℝ), 1, b; a, b, 1].det =
      3 / 4 - a ^ 2 - a * b - b ^ 2 := by
  rw [det_three_symm_diag_one]; ring

private theorem lastCol_classification {m : ℕ} (hm : 4 ≤ m) (v : Fin m → ℝ)
    (hv : ∀ i j : Fin m, i ≠ j → 3 / 4 - v i ^ 2 - v i * v j - v j ^ 2 = 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ((∀ i : Fin m, ε * v i = -1 / 2) ∨
        ∃ r : Fin m, ε * v r = 1 ∧ ∀ i ≠ r, ε * v i = -1 / 2) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let i3 : Fin m := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  have hpair : ∃ p q : Fin m, p ≠ q ∧ v p = v q := by
    by_contra! hneq
    have e1 := hv i0 i1 h01
    have e2 := hv i0 i2 h02
    have e3 := hv i0 i3 h03
    have hprod12 : (v i1 - v i2) * (v i1 + v i2 + v i0) = 0 := by linarith
    have hprod13 : (v i1 - v i3) * (v i1 + v i3 + v i0) = 0 := by linarith
    have hs12 : v i1 + v i2 + v i0 = 0 :=
      (mul_eq_zero.mp hprod12).resolve_left (sub_ne_zero.mpr (hneq i1 i2 h12))
    have hs13 : v i1 + v i3 + v i0 = 0 :=
      (mul_eq_zero.mp hprod13).resolve_left (sub_ne_zero.mpr (hneq i1 i3 h13))
    exact hneq i2 i3 h23 (by linarith)
  obtain ⟨p, q, hpq, hv_eq⟩ := hpair
  have hvpq := hv p q hpq
  rw [← hv_eq] at hvpq
  have hvp_sq : (v p - 1 / 2) * (v p + 1 / 2) = 0 := by linear_combination -hvpq / 3
  let ε : ℝ := if v p = 1 / 2 then -1 else 1
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
  have hε_sq : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  have hv'p : ε * v p = -1 / 2 := by
    rcases mul_eq_zero.mp hvp_sq with h | h
    · have h1 : v p = 1 / 2 := by linarith
      dsimp [ε]; split_ifs; linarith
    · have h1 : v p = -1 / 2 := by linarith
      dsimp [ε]; split_ifs <;> linarith
  have hv'_eq : ∀ i j : Fin m, i ≠ j →
      3 / 4 - (ε * v i) ^ 2 - (ε * v i) * (ε * v j) - (ε * v j) ^ 2 = 0 := fun i j hij ↦ by
    have h0 := hv i j hij
    calc 3 / 4 - (ε * v i) ^ 2 - (ε * v i) * (ε * v j) - (ε * v j) ^ 2
        = 3 / 4 - ε ^ 2 * (v i ^ 2 + v i * v j + v j ^ 2) := by ring
      _ = 3 / 4 - 1 * (v i ^ 2 + v i * v j + v j ^ 2) := by rw [hε_sq]
      _ = 0 := by linarith
  have hv'_vals : ∀ r : Fin m, ε * v r = 1 ∨ ε * v r = -1 / 2 := fun r ↦ by
    rcases eq_or_ne r p with rfl | hrp
    · exact Or.inr hv'p
    · have h0 := hv'_eq p r hrp.symm
      rw [hv'p] at h0
      have hfac : -(ε * v r - 1) * (ε * v r + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  refine ⟨ε, hε, ?_⟩
  by_cases hall : ∀ i : Fin m, ε * v i = -1 / 2
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨r, hr_ne⟩ := hall
    have hr1 : ε * v r = 1 := (hv'_vals r).resolve_right hr_ne
    refine Or.inr ⟨r, hr1, fun i hir ↦ ?_⟩
    rcases hv'_vals i with hi1 | hi_half
    · have hbad := hv'_eq r i hir.symm
      rw [hr1, hi1] at hbad; norm_num at hbad
    · exact hi_half

/-- Extending diagonal congruence from an $(n - 1) \times (n - 1)$ principal submatrix ($n \ge 6$)
to all of $M$. -/
theorem step_of_submatrix_n_sub_one {n : ℕ} (hn : 6 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNLS 3 M) (e : Fin (n - 1) ↪ Fin n)
    (hsub : IsDiagonallyCongruent (M.submatrix e e) (genMat (n - 1) 3)) :
    IsDiagonallyCongruent M (genMat n 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 5 ≤ m := by omega
  let e' : Fin m ↪ Fin (m + 1) := e
  change IsDiagonallyCongruent (M.submatrix e' e') (genMat m 3) at hsub
  obtain ⟨σ, hσ⟩ := exists_perm_extend_emb (Nat.le_succ m) e'
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M.submatrix σ σ
  have hM₁_nls : IsNLS 3 M₁ := hM.submatrix_equiv σ
  have hcast : ∀ i : Fin m, σ i.castSucc = e' i := fun i ↦ hσ i
  have hM₁_sub : M₁.submatrix Fin.castSucc Fin.castSucc = M.submatrix e' e' := by
    ext i j; simp [M₁, hcast i, hcast j]
  rw [← hM₁_sub] at hsub
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := (isDiagonallyCongruent_def _ _).mp hsub.symm
  have hdiag_last :=
    diag_pos_of_isNLS (by decide : 2 ≤ 3) (by omega : 3 ≤ m + 1) hM₁_nls (Fin.last m)
  let sLast : ℝ := (Real.sqrt (M₁ (Fin.last m) (Fin.last m)))⁻¹
  have hsLast : sLast ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hdiag_last).ne'
  let d : Fin (m + 1) → ℝ := fun k ↦ if h : k.1 < m then d₀ ⟨k.1, h⟩ else sLast
  have hd : ∀ k, d k ≠ 0 := fun k ↦ by by_cases h : k.1 < m <;> simp [d, h, hd₀, hsLast]
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal d * M₁ * Matrix.diagonal d
  have hM'_cong : IsDiagonallyCongruent M' M₁ := (isDiagonallyCongruent_def _ _).mpr ⟨d, hd, rfl⟩
  have hM'_nls : IsNLS 3 M' := hM'_cong.isNLS_iff.mpr hM₁_nls
  have hM'_copy := hM'_nls; rw [isNLS_def, isLocallySingular_def] at hM'_copy
  have hM'_symm : M'.IsSymm := isHermitian_iff_isSymm.mp hM'_copy.1.1.isHermitian
  have hM'_top : ∀ i j : Fin m, M' i.castSucc j.castSucc = genMat m 3 i j := fun i j ↦ by
    have hij := congrFun (congrFun hd₀_eq i) j
    simpa [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d, i.2, j.2] using hij.symm
  have hM'_last : M' (Fin.last m) (Fin.last m) = 1 := by
    have hsq := Real.sq_sqrt hdiag_last.le
    have hsr := (Real.sqrt_pos.mpr hdiag_last).ne'
    simp only [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d, Fin.val_last, lt_self_iff_false,
      ↓reduceDIte, sLast]
    field_simp [hsr]; exact hsq.symm
  let v : Fin m → ℝ := fun i ↦ M' i.castSucc (Fin.last m)
  have hv : ∀ i j : Fin m, i ≠ j → 3 / 4 - v i ^ 2 - v i * v j - v j ^ 2 = 0 := fun i j hij ↦ by
    have h01 : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective m h)
    have h02 : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
    have h12 : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
    have hcard : ({i.castSucc, j.castSucc, Fin.last m} : Finset (Fin (m + 1))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    have hmin := hM'_copy.1.2 {i.castSucc, j.castSucc, Fin.last m} hcard
    rw [principalMinor_triple M' h01 h02 h12, hM'_top i i, hM'_top j j, hM'_top i j, hM'_top j i,
      genMat_apply_diag (by decide : 2 ≤ 3), genMat_apply_diag (by decide : 2 ≤ 3),
      genMat_apply_ne hij, genMat_apply_ne hij.symm, hM'_last,
      hM'_symm.apply i.castSucc (Fin.last m), hM'_symm.apply j.castSucc (Fin.last m),
      show -(1 : ℝ) / ((3 : ℕ) - 1) = -(1 / 2 : ℝ) by norm_num] at hmin
    dsimp only [v]
    rw [← det_three_genMat_three_col]
    exact hmin
  obtain ⟨ε, hε, hclass⟩ := lastCol_classification (by omega : 4 ≤ m) v hv
  let dε : Fin (m + 1) → ℝ := fun k ↦ if k = Fin.last m then ε else 1
  have hdε : ∀ k, dε k ≠ 0 := fun k ↦ by
    by_cases hk : k = Fin.last m <;> rcases hε with rfl | rfl <;> simp [dε, hk]
  let M'' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal dε * M' * Matrix.diagonal dε
  have hM''_cong : IsDiagonallyCongruent M'' M' :=
    (isDiagonallyCongruent_def _ _).mpr ⟨dε, hdε, rfl⟩
  have hM''_nls : IsNLS 3 M'' := hM''_cong.isNLS_iff.mpr hM'_nls
  have hM''_top : ∀ i j : Fin m, M'' i.castSucc j.castSucc = genMat m 3 i j := fun i j ↦ by
    simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, Fin.castSucc_ne_last, hM'_top]
  have hM''_last : M'' (Fin.last m) (Fin.last m) = 1 := by
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, hM'_last, hε2]
  have hM''_col : ∀ i : Fin m, M'' i.castSucc (Fin.last m) = ε * v i := fun i ↦ by
    simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, Fin.castSucc_ne_last, v, mul_comm]
  have hM''_row : ∀ i : Fin m, M'' (Fin.last m) i.castSucc = ε * v i := fun i ↦ by
    have hs := (hM''_cong.isHermitian hM'_copy.1.1.isHermitian).apply i.castSucc (Fin.last m)
    simpa [hM''_col i] using hs
  rcases hclass with hall | ⟨r, hr1, hrother⟩
  · have hM''_eq : M'' = genMat (m + 1) 3 := by
      ext a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · rw [hM''_last, genMat_apply_diag (by decide : 2 ≤ 3)]
      · rw [hM''_row j, hall j, genMat_apply_ne (Fin.castSucc_ne_last j).symm]; norm_num
      · rw [hM''_col i, hall i, genMat_apply_ne (Fin.castSucc_ne_last i)]; norm_num
      · rw [hM''_top i j]
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [genMat_apply_ne hij, genMat_apply_ne (Fin.castSucc_injective m |>.ne hij)]
    rw [hM''_eq] at hM''_cong
    exact (isDiagonallyCongruent_genMat_iff_perm (by decide : 2 ≤ 3) σ).mp
      (hM'_cong.symm.trans hM''_cong.symm)
  · exfalso
    have hrow : M'' r.castSucc = M'' (Fin.last m) := by
      ext b
      refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · rw [hM''_col r, hr1, hM''_last]
      · rw [hM''_top r j, hM''_row j]
        rcases eq_or_ne r j with rfl | hrj
        · rw [genMat_apply_diag (by decide : 2 ≤ 3), hr1]
        · rw [genMat_apply_ne hrj, hrother j hrj.symm]; norm_num
    have hdet0 : M''.det = 0 := Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last r) hrow
    have hM''_copy := hM''_nls; rw [isNLS_def] at hM''_copy
    exact hM''_copy.2.ne_zero hdet0

/-- Extending diagonal congruence from an $(n - 2) \times (n - 2)$ principal submatrix ($n \ge 7$)
to all of $M$. -/
theorem step_of_submatrix_n_sub_two {n : ℕ} (hn : 7 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNLS 3 M) (e : Fin (n - 2) ↪ Fin n)
    (hsub : IsDiagonallyCongruent (M.submatrix e e) (genMat (n - 2) 3)) :
    IsDiagonallyCongruent M (genMat n 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 5 ≤ m := by omega
  let e' : Fin m ↪ Fin (m + 2) := e
  change IsDiagonallyCongruent (M.submatrix e' e') (genMat m 3) at hsub
  obtain ⟨σ, hσ⟩ := exists_perm_extend_emb (by omega : m ≤ m + 2) e'
  let M₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := M.submatrix σ σ
  have hM₁_nls : IsNLS 3 M₁ := hM.submatrix_equiv σ
  have hcast : ∀ i : Fin m, σ (Fin.castAdd 2 i) = e' i := fun i ↦ hσ i
  have hM₁_sub : M₁.submatrix (Fin.castAdd 2) (Fin.castAdd 2) = M.submatrix e' e' := by
    ext i j; simp [M₁, hcast i, hcast j]
  rw [← hM₁_sub] at hsub
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := (isDiagonallyCongruent_def _ _).mp hsub.symm
  let p₁ : Fin (m + 2) := ⟨m, by omega⟩
  let p₂ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  have hp_cast : ∀ i : Fin m, Fin.castAdd 2 i ≠ p₁ ∧ Fin.castAdd 2 i ≠ p₂ := fun i ↦
    ⟨by simp [p₁, Fin.ext_iff]; omega, by simp [p₂, Fin.ext_iff]; omega⟩
  have hd1_pos := diag_pos_of_isNLS (by decide : 2 ≤ 3) (by omega : 3 ≤ m + 2) hM₁_nls p₁
  have hd2_pos := diag_pos_of_isNLS (by decide : 2 ≤ 3) (by omega : 3 ≤ m + 2) hM₁_nls p₂
  let s₁ : ℝ := (Real.sqrt (M₁ p₁ p₁))⁻¹
  let s₂ : ℝ := (Real.sqrt (M₁ p₂ p₂))⁻¹
  have hs₁ : s₁ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hd1_pos).ne'
  have hs₂ : s₂ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hd2_pos).ne'
  let d : Fin (m + 2) → ℝ :=
    fun k ↦ if h : k.1 < m then d₀ ⟨k.1, h⟩ else if k.1 = m then s₁ else s₂
  have hd : ∀ k, d k ≠ 0 := fun k ↦ by
    by_cases h : k.1 < m
    · simp [d, h, hd₀]
    · by_cases hm' : k.1 = m <;> simp [d, h, hm', hs₁, hs₂]
  let M' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.diagonal d * M₁ * Matrix.diagonal d
  have hM'_cong : IsDiagonallyCongruent M' M₁ := (isDiagonallyCongruent_def _ _).mpr ⟨d, hd, rfl⟩
  have hM'_nls : IsNLS 3 M' := hM'_cong.isNLS_iff.mpr hM₁_nls
  have hM'_copy := hM'_nls; rw [isNLS_def, isLocallySingular_def] at hM'_copy
  have hM'_symm : M'.IsSymm := isHermitian_iff_isSymm.mp hM'_copy.1.1.isHermitian
  have hM'_top : ∀ i j : Fin m, M' (Fin.castAdd 2 i) (Fin.castAdd 2 j) = genMat m 3 i j :=
    fun i j ↦ by
      have hij := congrFun (congrFun hd₀_eq i) j
      simpa [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d, i.2, j.2] using hij.symm
  have hM'_p1 : M' p₁ p₁ = 1 := by
    have hsq := Real.sq_sqrt hd1_pos.le; have hsr := (Real.sqrt_pos.mpr hd1_pos).ne'
    have hp1v : p₁.1 = m := rfl
    simp only [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d, hp1v, lt_self_iff_false,
      ↓reduceDIte, ↓reduceIte, s₁]
    field_simp [hsr]; exact hsq.symm
  have hM'_p2 : M' p₂ p₂ = 1 := by
    have hsq := Real.sq_sqrt hd2_pos.le; have hsr := (Real.sqrt_pos.mpr hd2_pos).ne'
    have hp2v : p₂.1 = m + 1 := rfl
    simp only [M', Matrix.mul_diagonal, Matrix.diagonal_mul, d, hp2v,
      show ¬ m + 1 < m by omega, ↓reduceDIte, show m + 1 ≠ m by omega, ↓reduceIte, s₂]
    field_simp [hsr]; exact hsq.symm
  have hv_cond : ∀ (p : Fin (m + 2)), M' p p = 1 → (∀ i : Fin m, Fin.castAdd 2 i ≠ p) →
      ∀ i j : Fin m, i ≠ j →
        3 / 4 - M' (Fin.castAdd 2 i) p ^ 2 - M' (Fin.castAdd 2 i) p * M' (Fin.castAdd 2 j) p -
          M' (Fin.castAdd 2 j) p ^ 2 = 0 := fun p hpp hp_ne i j hij ↦ by
    have h01 : Fin.castAdd 2 i ≠ Fin.castAdd 2 j := fun h ↦ hij (by simpa [Fin.ext_iff] using h)
    have hcard : ({Fin.castAdd 2 i, Fin.castAdd 2 j, p} : Finset (Fin (m + 2))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (hp_ne j)]; simp [h01, hp_ne i]
    have hmin := hM'_copy.1.2 {Fin.castAdd 2 i, Fin.castAdd 2 j, p} hcard
    rw [principalMinor_triple M' h01 (hp_ne i) (hp_ne j), hM'_top i i, hM'_top j j,
      hM'_top i j, hM'_top j i, genMat_apply_diag (by decide : 2 ≤ 3),
      genMat_apply_diag (by decide : 2 ≤ 3), genMat_apply_ne hij, genMat_apply_ne hij.symm, hpp,
      hM'_symm.apply (Fin.castAdd 2 i) p, hM'_symm.apply (Fin.castAdd 2 j) p,
      show -(1 : ℝ) / ((3 : ℕ) - 1) = -(1 / 2 : ℝ) by norm_num] at hmin
    rw [← det_three_genMat_three_col]
    exact hmin
  obtain ⟨ε₁, hε₁, hcl₁⟩ := lastCol_classification (by omega : 4 ≤ m)
    (fun i ↦ M' (Fin.castAdd 2 i) p₁) (hv_cond p₁ hM'_p1 fun i ↦ (hp_cast i).1)
  obtain ⟨ε₂, hε₂, hcl₂⟩ := lastCol_classification (by omega : 4 ≤ m)
    (fun i ↦ M' (Fin.castAdd 2 i) p₂) (hv_cond p₂ hM'_p2 fun i ↦ (hp_cast i).2)
  let dε : Fin (m + 2) → ℝ := fun k ↦ if k = p₁ then ε₁ else if k = p₂ then ε₂ else 1
  have hdε : ∀ k, dε k ≠ 0 := fun k ↦ by
    by_cases h1 : k = p₁ <;> by_cases h2 : k = p₂ <;>
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
      simp [dε, h1, h2, hp12.symm]
  let M'' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.diagonal dε * M' * Matrix.diagonal dε
  have hM''_cong : IsDiagonallyCongruent M'' M' :=
    (isDiagonallyCongruent_def _ _).mpr ⟨dε, hdε, rfl⟩
  have hM''_nls : IsNLS 3 M'' := hM''_cong.isNLS_iff.mpr hM'_nls
  have hM''_copy := hM''_nls; rw [isNLS_def, isLocallySingular_def] at hM''_copy
  have hM''_symm : M''.IsSymm := isHermitian_iff_isSymm.mp hM''_copy.1.1.isHermitian
  have hM''_top : ∀ i j : Fin m, M'' (Fin.castAdd 2 i) (Fin.castAdd 2 j) = genMat m 3 i j :=
    fun i j ↦ by simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, (hp_cast i).1,
      (hp_cast i).2, (hp_cast j).1, (hp_cast j).2, hM'_top]
  have hM''_p1 : M'' p₁ p₁ = 1 := by
    have hε12 : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, hM'_p1, hε12]
  have hM''_p2 : M'' p₂ p₂ = 1 := by
    have hε22 : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
    simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, hp12.symm, hM'_p2, hε22]
  have hM''_v : ∀ i : Fin m, M'' (Fin.castAdd 2 i) p₁ = ε₁ * M' (Fin.castAdd 2 i) p₁ :=
    fun i ↦ by simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, (hp_cast i).1,
      (hp_cast i).2, mul_comm]
  have hM''_w : ∀ i : Fin m, M'' (Fin.castAdd 2 i) p₂ = ε₂ * M' (Fin.castAdd 2 i) p₂ :=
    fun i ↦ by simp [M'', Matrix.mul_diagonal, Matrix.diagonal_mul, dε, (hp_cast i).1,
      (hp_cast i).2, hp12.symm, mul_comm]
  have hfinish : IsDiagonallyCongruent M'' (genMat (m + 2) 3) →
      IsDiagonallyCongruent M (genMat (m + 2) 3) := fun h ↦
    (isDiagonallyCongruent_genMat_iff_perm (by decide : 2 ≤ 3) σ).mp
      (hM'_cong.symm.trans (hM''_cong.symm.trans h))
  rcases hcl₁ with hall₁ | ⟨r₁, hr₁, hrother₁⟩
  · let e₁ : Fin (m + 1) ↪ Fin (m + 2) := Fin.castSuccEmb
    have hsub₁ : M''.submatrix e₁ e₁ = genMat (m + 1) 3 := by
      ext a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · have hlast : e₁ (Fin.last m) = p₁ := by simp [e₁, p₁, Fin.ext_iff]
        simp [Matrix.submatrix_apply, hlast, hM''_p1]
      · have hlast : e₁ (Fin.last m) = p₁ := by simp [e₁, p₁, Fin.ext_iff]
        have hjb : e₁ j.castSucc = Fin.castAdd 2 j := by simp [e₁, Fin.ext_iff]
        rw [Matrix.submatrix_apply, hlast, hjb, hM''_symm.apply (Fin.castAdd 2 j) p₁, hM''_v j,
          hall₁ j, genMat_apply_ne (Fin.castSucc_ne_last j).symm]; norm_num
      · have hlast : e₁ (Fin.last m) = p₁ := by simp [e₁, p₁, Fin.ext_iff]
        have hia : e₁ i.castSucc = Fin.castAdd 2 i := by simp [e₁, Fin.ext_iff]
        rw [Matrix.submatrix_apply, hlast, hia, hM''_v i, hall₁ i,
          genMat_apply_ne (Fin.castSucc_ne_last i)]; norm_num
      · have hia : e₁ i.castSucc = Fin.castAdd 2 i := by simp [e₁, Fin.ext_iff]
        have hjb : e₁ j.castSucc = Fin.castAdd 2 j := by simp [e₁, Fin.ext_iff]
        rw [Matrix.submatrix_apply, hia, hjb, hM''_top i j]
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [genMat_apply_ne hij, genMat_apply_ne (Fin.castSucc_injective m |>.ne hij)]
    exact hfinish (step_of_submatrix_n_sub_one (by omega : 6 ≤ m + 2) hM''_nls e₁
      (hsub₁ ▸ IsDiagonallyCongruent.refl _))
  · rcases hcl₂ with hall₂ | ⟨r₂, hr₂, hrother₂⟩
    · let e₂ : Fin (m + 1) ↪ Fin (m + 2) :=
        ⟨fun a ↦ if h : a.1 < m then Fin.castAdd 2 ⟨a.1, h⟩ else p₂, fun a b hab ↦ by
          dsimp only at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by simpa [Fin.ext_iff] using hab)
          · exact absurd hab (hp_cast ⟨a.1, ha⟩).2
          · exact absurd hab.symm (hp_cast ⟨b.1, hb⟩).2
          · have ha' := a.2; have hb' := b.2; exact Fin.ext (by omega)⟩
      have he₂_cast : ∀ i : Fin m, e₂ i.castSucc = Fin.castAdd 2 i :=
        fun i ↦ by simp [e₂, i.2, Fin.ext_iff]
      have hsub₂ : M''.submatrix e₂ e₂ = genMat (m + 1) 3 := by
        ext a b
        refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · have hlast : e₂ (Fin.last m) = p₂ := by simp [e₂]
          simp [Matrix.submatrix_apply, hlast, hM''_p2]
        · have hlast : e₂ (Fin.last m) = p₂ := by simp [e₂]
          rw [Matrix.submatrix_apply, hlast, he₂_cast j, hM''_symm.apply (Fin.castAdd 2 j) p₂,
            hM''_w j, hall₂ j, genMat_apply_ne (Fin.castSucc_ne_last j).symm]; norm_num
        · have hlast : e₂ (Fin.last m) = p₂ := by simp [e₂]
          rw [Matrix.submatrix_apply, hlast, he₂_cast i, hM''_w i, hall₂ i,
            genMat_apply_ne (Fin.castSucc_ne_last i)]; norm_num
        · rw [Matrix.submatrix_apply, he₂_cast i, he₂_cast j, hM''_top i j]
          rcases eq_or_ne i j with rfl | hij
          · simp
          · simp [genMat_apply_ne hij, genMat_apply_ne (Fin.castSucc_injective m |>.ne hij)]
      exact hfinish (step_of_submatrix_n_sub_one (by omega : 6 ≤ m + 2) hM''_nls e₂
        (hsub₂ ▸ IsDiagonallyCongruent.refl _))
    · exfalso
      have hcard3 : ({Fin.castAdd 2 r₁, p₁, p₂} : Finset (Fin (m + 2))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hp12]
        simp [(hp_cast r₁).1, (hp_cast r₁).2]
      have hmin3 := hM''_copy.1.2 {Fin.castAdd 2 r₁, p₁, p₂} hcard3
      rw [principalMinor_triple M'' (hp_cast r₁).1 (hp_cast r₁).2 hp12, hM''_top r₁ r₁,
        genMat_apply_diag (by decide : 2 ≤ 3), hM''_p1, hM''_p2,
        hM''_symm.apply (Fin.castAdd 2 r₁) p₁, hM''_v r₁, hr₁,
        hM''_symm.apply (Fin.castAdd 2 r₁) p₂, hM''_symm.apply p₁ p₂] at hmin3
      let x := M'' p₁ p₂
      have hcast_of_ne : ∀ k : Fin (m + 2), k ≠ p₁ → k ≠ p₂ → ∃ j : Fin m, Fin.castAdd 2 j = k :=
        fun k hk1 hk2 ↦ by
          have hk_b := k.2
          have hne1 : k.1 ≠ m := fun h ↦ hk1 (Fin.ext h)
          have hne2 : k.1 ≠ m + 1 := fun h ↦ hk2 (Fin.ext h)
          exact ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩
      have hrow_eq : M'' (Fin.castAdd 2 r₁) = M'' p₁ := by
        rcases eq_or_ne r₁ r₂ with rfl | hr12
        · rw [hM''_w r₁, hr₂, det_three_symm_diag_one] at hmin3
          have hx : (x - 1) ^ 2 = 0 := by linarith
          have hx1 : x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
          ext k
          by_cases hk1 : k = p₁
          · rw [hk1, hM''_v r₁, hr₁, hM''_p1]
          · by_cases hk2 : k = p₂
            · rw [hk2, hM''_w r₁, hr₂]; exact hx1.symm
            · obtain ⟨j, rfl⟩ := hcast_of_ne k hk1 hk2
              rw [hM''_top r₁ j, hM''_symm.apply (Fin.castAdd 2 j) p₁, hM''_v j]
              rcases eq_or_ne r₁ j with rfl | hrj
              · rw [genMat_apply_diag (by decide : 2 ≤ 3), hr₁]
              · rw [genMat_apply_ne hrj, hrother₁ j hrj.symm]; norm_num
        · rw [hM''_w r₁, hrother₂ r₁ hr12, det_three_symm_diag_one] at hmin3
          have hx : (x + 1 / 2) ^ 2 = 0 := by linarith
          have hx2 : x = -1 / 2 := by linarith [sq_eq_zero_iff.mp hx]
          ext k
          by_cases hk1 : k = p₁
          · rw [hk1, hM''_v r₁, hr₁, hM''_p1]
          · by_cases hk2 : k = p₂
            · rw [hk2, hM''_w r₁, hrother₂ r₁ hr12]; exact hx2.symm
            · obtain ⟨j, rfl⟩ := hcast_of_ne k hk1 hk2
              rw [hM''_top r₁ j, hM''_symm.apply (Fin.castAdd 2 j) p₁, hM''_v j]
              rcases eq_or_ne r₁ j with rfl | hrj
              · rw [genMat_apply_diag (by decide : 2 ≤ 3), hr₁]
              · rw [genMat_apply_ne hrj, hrother₁ j hrj.symm]; norm_num
      exact hM''_copy.2.ne_zero (Matrix.det_zero_of_row_eq (hp_cast r₁).1 hrow_eq)

/-! ### 5. Main Structure Theorem for $k = 3$ (`thm:k3`) -/

/-- **Theorem `thm:k3`**: For every $n \ge 5$, every $(n, 3)$-NLS matrix is diagonally congruent
to $G(n, 3)$. -/
theorem thm_k3 {n : ℕ} (hn : 5 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNLS 3 M) :
    IsDiagonallyCongruent M (genMat n 3) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn6
    · simpa using thm_kn_2 (by decide : 4 ≤ 5) hM
    · have hM_copy := hM; rw [isNLS_def, isLocallySingular_def] at hM_copy
      by_cases h1 : ∃ s : Finset (Fin n), s.card = n - 1 ∧ M.principalMinor s ≠ 0
      · obtain ⟨s, hs, hs_ne⟩ := h1
        let e : Fin (n - 1) ↪ Fin n := (s.orderEmbOfFin hs).toEmbedding
        have hdet : IsUnit (M.submatrix e e).det := by
          rw [principalMinor_orderEmb M hs]; exact IsUnit.mk0 _ hs_ne
        have hsub_nls := hM.submatrix_of_isUnit_det e hdet
        have hsub_cong := ih (n - 1) (by omega) (by omega) hsub_nls
        exact step_of_submatrix_n_sub_one (by omega : 6 ≤ n) hM e hsub_cong
      · push Not at h1
        rcases Nat.eq_or_lt_of_le (by omega : 6 ≤ n) with rfl | hn7
        · exact False.elim (not_isNLS_three_six_of_all_five_minors_zero hM h1)
        · have hor := exists_ne_zero_principalMinor_sub_one_or_two (by omega : 2 ≤ n)
            hM_copy.1.1.isHermitian hM_copy.2
          have h2 : ∃ s : Finset (Fin n), s.card = n - 2 ∧ M.principalMinor s ≠ 0 := by
            rcases hor with ⟨s, hs, hs_ne⟩ | h2
            · exact absurd (h1 s hs) hs_ne
            · exact h2
          obtain ⟨s, hs, hs_ne⟩ := h2
          let e : Fin (n - 2) ↪ Fin n := (s.orderEmbOfFin hs).toEmbedding
          have hdet : IsUnit (M.submatrix e e).det := by
            rw [principalMinor_orderEmb M hs]; exact IsUnit.mk0 _ hs_ne
          have hsub_nls := hM.submatrix_of_isUnit_det e hdet
          have hsub_cong := ih (n - 2) (by omega) (by omega) hsub_nls
          exact step_of_submatrix_n_sub_two (by omega : 7 ≤ n) hM e hsub_cong

end Papers.arxiv_2012_04031
