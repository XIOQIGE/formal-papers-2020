module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09936.FullMatrix

/-!
# Reduced Full Matrix `\mathbf{F}_{n, c}` and Full-Rank Transfer to `X_{2, n, c}`

Formalizes the second half of Section 6 (Full Matrices) of Amir Dahari and
Nati Linial, *Hyperpaths* (`arXiv:2011.09936v1`):

1. **Rank bound and reduced square matrix `\mathbf{F}_{n, c}`**:
   The `n - 1` duplicate column pairs `(a, -(c + 1) * a)` and `(-(c + 1) * a, a)` imply
   `(fullMatrix n c).rank ≤ n ^ 2 - n`, and the row-dependence identity
   `∑_{j ≠ k} ρ_{k, j} = ∑_{i ≠ k} ρ_{i, k}` preserves rank upon deleting rows `(0, k)` and
   duplicate columns `(-(c + 1) * a, a)` to form the `(n^2 - n) × (n^2 - n)` matrix
   `fullMatrixReduced`.
2. **Full-rank transfer** (Claim 6.3):
   Via the projection `F_L = [I_m, -I_m, 0_L] * F_reduced`, columns `(x, x, -2x/c)` and
   `(a, -(c + 1)a, a)` vanish in `F_L`, columns `(y, x, z)` equal `-` columns `(x, y, z)`, and
   the first `m = C(n - 1, 2)` columns equal the non-star submatrix `A_reduced`. Hence
   `(fullMatrix n c).rank = n ^ 2 - n` implies `(boundaryOperatorMatrix 2 n c).rank = C(n - 1, 2)`
   and that `X_{2, n, c}` is a `2`-hypertree and `2`-hyperpath.

## Main declarations

- `Papers.arxiv_2011_09936.rank_fullMatrix_le`,
  `Papers.arxiv_2011_09936.fullMatrix_row_sum_eq`,
  `Papers.arxiv_2011_09936.ReducedFullRow`,
  `Papers.arxiv_2011_09936.ReducedFullCol`,
  `Papers.arxiv_2011_09936.fullMatrixReduced`,
  `Papers.arxiv_2011_09936.rank_fullMatrixReduced_eq`.
- `Papers.arxiv_2011_09936.NonStarOrderedPair`,
  `Papers.arxiv_2011_09936.card_nonStarOrderedPair`,
  `Papers.arxiv_2011_09936.nonStarDerivedMatrix`,
  `Papers.arxiv_2011_09936.rank_nonStarDerivedMatrix_eq_fullDerivedMatrix`,
  `Papers.arxiv_2011_09936.fullLeftProj`,
  `Papers.arxiv_2011_09936.fullLeftProj_eq_nonStarDerivedMatrix`,
  `Papers.arxiv_2011_09936.rank_boundaryOperatorMatrix_eq_of_rank_fullMatrix`,
  `Papers.arxiv_2011_09936.isHypertree_of_rank_fullMatrix`,
  `Papers.arxiv_2011_09936.isHyperpath_of_rank_fullMatrix`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 6:
  - Rank bound `rank(F_{n, c}) ≤ n^2 - n` (line 1102): `rank_fullMatrix_le`.
  - Equation (6.2) (lines 1110–1115): `fullMatrix_row_sum_eq`,
    `rank_fullMatrixReduced_eq`.
  - Claim 6.3 and Equations (6.3)–(6.4) (lines 1105–1160): `fullLeftProj_eq_nonStarDerivedMatrix`,
    `rank_boundaryOperatorMatrix_eq_of_rank_fullMatrix`, `isHypertree_of_rank_fullMatrix`,
    `isHyperpath_of_rank_fullMatrix`.

## Formalization Notes

- Minor indexing note in line 1132: the paper writes `(-(c+1)x, x, x)` for the last `n - 1`
  columns of `\mathbf{F}`, whereas line 1110 deleted `(-(c+1)a, a, a)` leaving `(a, -(c+1)a, a)`;
  since these two columns of `F_{n, c}` are identical (line 1102), either representative produces
  the same matrix `\mathbf{F}` up to column relabeling.
-/

@[expose] public section

open scoped Papers.arxiv_2011_09936 Matrix

namespace Papers.arxiv_2011_09936

/-! ### 1. Rank bound `rank(F_{n, c}) ≤ n^2 - n` and reduction to `\mathbf{F}_{n, c}` -/

section ReducedFullMatrix

variable {n : ℕ} [Fact n.Prime] {c : ZMod n}

theorem dupCol_ne_zero (a : (ZMod n)ˣ) :
    ((a : ZMod n), -(c + 1) * (a : ZMod n)) ≠ (0, 0) :=
  fun h ↦ a.ne_zero (congrArg Prod.fst h)

theorem dupCol_swap_ne_zero (a : (ZMod n)ˣ) :
    (-(c + 1) * (a : ZMod n), (a : ZMod n)) ≠ (0, 0) :=
  fun h ↦ a.ne_zero (congrArg Prod.snd h)

theorem dupCol_ne_swap (hc_neg2 : c ≠ -2) (a : (ZMod n)ˣ) :
    ((a : ZMod n), -(c + 1) * (a : ZMod n)) ≠ (-(c + 1) * (a : ZMod n), (a : ZMod n)) := by
  intro h
  have h1 : (a : ZMod n) = -(c + 1) * (a : ZMod n) := congrArg Prod.fst h
  have hmul : (c + 2) * (a : ZMod n) = 0 := by linear_combination h1
  have hc2 : c + 2 ≠ 0 := fun h0 ↦ hc_neg2 (by linear_combination h0)
  exact a.ne_zero ((mul_eq_zero.mp hmul).resolve_left hc2)

/-- For every `a ∈ 𝔽_n^*`, the two columns `(a, -(c + 1) * a)` and `(-(c + 1) * a, a)` of
`F_{n, c}` are identical (and distinct when `c ≠ -2`). -/
theorem fullMatrix_col_dup_eq (hc0 : c ≠ 0) (a : (ZMod n)ˣ) (u : FullPair n) :
    fullMatrix n c u ⟨((a : ZMod n), -(c + 1) * (a : ZMod n)), dupCol_ne_zero a⟩ =
      fullMatrix n c u ⟨(-(c + 1) * (a : ZMod n), (a : ZMod n)), dupCol_swap_ne_zero a⟩ := by
  have hz1 : fullThird c ((a : ZMod n), -(c + 1) * (a : ZMod n)) = (a : ZMod n) :=
    (fullThird_eq_iff hc0).mpr (by ring)
  have hz2 : fullThird c (-(c + 1) * (a : ZMod n), (a : ZMod n)) = (a : ZMod n) :=
    (fullThird_eq_iff hc0).mpr (by ring)
  simp only [fullMatrix_apply, hz1, hz2]
  exact if_congr (by tauto) rfl rfl

/-- Row index type of the `(n^2 - n) × (n^2 - n)` reduced matrix `\mathbf{F}_{n, c}`: pairs
`(u, v) ∈ 𝔽_n^2` with `u ≠ 0` (deleting all `(0, k)` star rows). -/
abbrev ReducedFullRow (n : ℕ) : Type := {u : ZMod n × ZMod n // u.1 ≠ 0}

/-- Column index type of the `(n^2 - n) × (n^2 - n)` reduced matrix `\mathbf{F}_{n, c}`: pairs
`(x, y) ∈ FullPair n` omitting the `n - 1` duplicate columns `(-(c + 1) * a, a)`. -/
abbrev ReducedFullCol (n : ℕ) (c : ZMod n) : Type :=
  {v : FullPair n // v.1.1 + (c + 1) * v.1.2 ≠ 0}

theorem reducedFullRow_ne_zero {n : ℕ} (u : ReducedFullRow n) : u.1 ≠ (0, 0) :=
  fun h ↦ u.2 (congrArg Prod.fst h)

theorem card_reducedFullRow :
    Fintype.card (ReducedFullRow n) = n ^ 2 - n := by
  classical
  let e : ReducedFullRow n ≃ (ZMod n)ˣ × ZMod n :=
    { toFun := fun u ↦ (Units.mk0 u.1.1 u.2, u.1.2)
      invFun := fun p ↦ ⟨((p.1 : ZMod n), p.2), p.1.ne_zero⟩
      left_inv := fun u ↦ by ext <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card_units, ZMod.card]
  have h1 : 1 ≤ n := (Fact.out : n.Prime).pos
  calc (n - 1) * n = n * n - n := by rw [Nat.sub_mul, one_mul, mul_comm]
    _ = n ^ 2 - n := by rw [sq]

theorem card_reducedFullCol (c : ZMod n) :
    Fintype.card (ReducedFullCol n c) = n ^ 2 - n := by
  classical
  let dup : (ZMod n)ˣ → FullPair n := fun a ↦
    ⟨(-(c + 1) * (a : ZMod n), (a : ZMod n)), dupCol_swap_ne_zero a⟩
  have hsplit := Fintype.card_subtype_compl (α := FullPair n) (fun v ↦ v.1.1 + (c + 1) * v.1.2 = 0)
  have hneg : Fintype.card {v : FullPair n // v.1.1 + (c + 1) * v.1.2 = 0} = n - 1 := by
    let e : {v : FullPair n // v.1.1 + (c + 1) * v.1.2 = 0} ≃ (ZMod n)ˣ :=
      { toFun := fun v ↦ Units.mk0 v.1.1.2 (fun h0 ↦ by
          have hv := v.2; rw [h0, mul_zero, add_zero] at hv; exact v.1.2 (Prod.ext hv h0))
        invFun := fun a ↦ ⟨dup a, by dsimp [dup]; ring⟩
        left_inv := fun v ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · have hv := v.2; dsimp [dup]; linear_combination -hv
          · rfl
        right_inv := fun a ↦ by ext; rfl }
    rw [Fintype.card_congr e, ZMod.card_units]
  rw [hsplit, hneg, card_fullPair]
  have hn_pos : 1 ≤ n := (Fact.out : n.Prime).pos
  have hn_sq : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  omega

/-- The `(n^2 - n) × (n^2 - n)` reduced matrix `\mathbf{F}_{n, c}` obtained from `F_{n, c}` by
deleting rows `(0, k)` (`k ≠ 0`) and duplicate columns `(-(c + 1) * a, a)` (`a ≠ 0`). -/
def fullMatrixReduced (n : ℕ) (c : ZMod n) :
    Matrix (ReducedFullRow n) (ReducedFullCol n c) ℚ :=
  (fullMatrix n c).submatrix (fun u ↦ ⟨u.1, reducedFullRow_ne_zero u⟩) Subtype.val

theorem fullMatrixReduced_def (n : ℕ) (c : ZMod n) :
    fullMatrixReduced n c =
      (fullMatrix n c).submatrix (fun u ↦ ⟨u.1, reducedFullRow_ne_zero u⟩) Subtype.val := rfl

@[simp, grind =]
theorem fullMatrixReduced_apply (n : ℕ) (c : ZMod n)
    (u : ReducedFullRow n) (v : ReducedFullCol n c) :
    fullMatrixReduced n c u v = fullMatrix n c ⟨u.1, reducedFullRow_ne_zero u⟩ v.1 := rfl

/-- Column-deleted submatrix of `F_{n, c}` keeping all `n^2 - 1` rows and the `n^2 - n`
`ReducedFullCol n c` columns. -/
private def fullMatrixColReduced (n : ℕ) (c : ZMod n) :
    Matrix (FullPair n) (ReducedFullCol n c) ℚ :=
  (fullMatrix n c).submatrix id Subtype.val

private theorem rank_fullMatrixColReduced_eq (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2) :
    (fullMatrixColReduced n c).rank = (fullMatrix n c).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℚ (Set.range (fullMatrixColReduced n c).col) =
      Submodule.span ℚ (Set.range (fullMatrix n c).col) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact Submodule.subset_span ⟨v.1, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩
      by_cases hv : v.1.1 + (c + 1) * v.1.2 ≠ 0
      · exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
      · push Not at hv
        have hv2 : v.1.2 ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero, add_zero] at hv; exact v.2 (Prod.ext hv h0)
        let a : (ZMod n)ˣ := Units.mk0 v.1.2 hv2
        let w : FullPair n := ⟨((a : ZMod n), -(c + 1) * (a : ZMod n)), dupCol_ne_zero a⟩
        have hw_ok : w.1.1 + (c + 1) * w.1.2 ≠ 0 := by
          have hmul : (a : ZMod n) + (c + 1) * (-(c + 1) * (a : ZMod n)) =
              -(c * (c + 2)) * (a : ZMod n) := by ring
          dsimp only [w]; rw [hmul]
          exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc0
            (fun h0 ↦ hc_neg2 (by linear_combination h0)))) a.ne_zero
        have hv_eq : v = ⟨(-(c + 1) * (a : ZMod n), (a : ZMod n)), dupCol_swap_ne_zero a⟩ := by
          apply Subtype.ext; apply Prod.ext
          · change v.1.1 = -(c + 1) * v.1.2; linear_combination hv
          · rfl
        have hcol : (fullMatrix n c).col v = (fullMatrixColReduced n c).col ⟨w, hw_ok⟩ := by
          ext u; exact (hv_eq ▸ fullMatrix_col_dup_eq hc0 a u).symm
        rw [hcol]; exact Submodule.subset_span ⟨⟨w, hw_ok⟩, rfl⟩
  rw [hspan]

/-- **Rank upper bound `rank(F_{n, c}) ≤ n^2 - n`** (Section 6, line 1102). -/
theorem rank_fullMatrix_le (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2) :
    (fullMatrix n c).rank ≤ n ^ 2 - n := by
  rw [← rank_fullMatrixColReduced_eq hc0 hc_neg2]
  exact (Matrix.rank_le_card_width (fullMatrixColReduced n c)).trans (by rw [card_reducedFullCol])

/-- **Row-sum identity (Equation (6.2))**: for every `k ∈ 𝔽_n^*`,
`∑_{j ≠ k} ρ_{k, j} = ∑_{i ≠ k} ρ_{i, k}` in `F_{n, c}`. -/
theorem fullMatrix_row_sum_eq (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2) {k : ZMod n} (hk : k ≠ 0)
    (v : FullPair n) :
    ∑ j ∈ (Finset.univ : Finset (ZMod n)).erase k,
        fullMatrix n c ⟨(k, j), fun h ↦ hk (congrArg Prod.fst h)⟩ v =
      ∑ i ∈ (Finset.univ : Finset (ZMod n)).erase k,
        fullMatrix n c ⟨(i, k), fun h ↦ hk (congrArg Prod.snd h)⟩ v := by
  classical
  set x := v.1.1; set y := v.1.2; set z := fullThird c v.1
  have hdisj := fullPair_three_disjoint hc0 hc_neg2 v
  have hsum_row : ∀ a b : ZMod n,
      ∑ j ∈ (Finset.univ : Finset (ZMod n)).erase k, (if (k, j) = (a, b) then (1 : ℚ) else 0) =
        if k = a ∧ b ≠ k then 1 else 0 := fun a b ↦ by
    by_cases hka : k = a <;> by_cases hbk : b ≠ k
    · rw [Finset.sum_eq_single b]
      · have heq : (k, b) = (a, b) := Prod.ext hka rfl
        rw [ite_eq_left heq, ite_eq_left ⟨hka, hbk⟩]
      · intro j _ hjb; simp [Prod.ext_iff, hjb]
      · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hbk, Finset.mem_univ b⟩))
    · rw [Finset.sum_eq_zero]
      · simp [hbk]
      · intro j hj; split_ifs with h
        · have hb : j = b := (Prod.ext_iff.mp h).2
          exact False.elim ((Finset.mem_erase.mp hj).1 (hb.trans (not_not.mp hbk)))
        · rfl
    · rw [Finset.sum_eq_zero]
      · simp [hka]
      · intro j _; split_ifs with h
        · exact False.elim (hka (Prod.ext_iff.mp h).1)
        · rfl
    · rw [Finset.sum_eq_zero]
      · simp [hka]
      · intro j _; split_ifs with h
        · exact False.elim (hka (Prod.ext_iff.mp h).1)
        · rfl
  have hsum_col : ∀ a b : ZMod n,
      ∑ i ∈ (Finset.univ : Finset (ZMod n)).erase k, (if (i, k) = (a, b) then (1 : ℚ) else 0) =
        if k = b ∧ a ≠ k then 1 else 0 := fun a b ↦ by
    by_cases hkb : k = b <;> by_cases hak : a ≠ k
    · rw [Finset.sum_eq_single a]
      · have heq : (a, k) = (a, b) := Prod.ext rfl hkb
        rw [ite_eq_left heq, ite_eq_left ⟨hkb, hak⟩]
      · intro i _ hia; simp [Prod.ext_iff, hia]
      · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hak, Finset.mem_univ a⟩))
    · rw [Finset.sum_eq_zero]
      · simp [hak]
      · intro i hi; split_ifs with h
        · have ha : i = a := (Prod.ext_iff.mp h).1
          exact False.elim ((Finset.mem_erase.mp hi).1 (ha.trans (not_not.mp hak)))
        · rfl
    · rw [Finset.sum_eq_zero]
      · simp [hkb]
      · intro i _; split_ifs with h
        · exact False.elim (hkb (Prod.ext_iff.mp h).2)
        · rfl
    · rw [Finset.sum_eq_zero]
      · simp [hkb]
      · intro i _; split_ifs with h
        · exact False.elim (hkb (Prod.ext_iff.mp h).2)
        · rfl
  have hdisj_xy : (x, y) ≠ (y, z) := hdisj.1
  have hdisj_xz : (x, y) ≠ (z, x) := hdisj.2.1
  have hdisj_yz : (y, z) ≠ (z, x) := hdisj.2.2
  have hL : ∀ j ∈ (Finset.univ : Finset (ZMod n)).erase k,
      fullMatrix n c ⟨(k, j), fun h ↦ hk (congrArg Prod.fst h)⟩ v =
        (if (k, j) = (x, y) then 1 else 0) +
          (if (k, j) = (y, z) then 1 else 0) +
          (if (k, j) = (z, x) then 1 else 0) := fun j _ ↦ by
    simp only [fullMatrix_apply]
    change (if (k, j) = (x, y) ∨ (k, j) = (y, z) ∨ (k, j) = (z, x) then (1 : ℚ) else 0) = _
    by_cases a1 : (k, j) = (x, y)
    · have ha2 : (k, j) ≠ (y, z) := fun h ↦ hdisj_xy (a1.symm.trans h)
      have ha3 : (k, j) ≠ (z, x) := fun h ↦ hdisj_xz (a1.symm.trans h)
      rw [ite_eq_left (Or.inl a1), ite_eq_left a1, ite_eq_right ha2, ite_eq_right ha3]; norm_num
    · by_cases a2 : (k, j) = (y, z)
      · have ha3 : (k, j) ≠ (z, x) := fun h ↦ hdisj_yz (a2.symm.trans h)
        rw [ite_eq_left (Or.inr (Or.inl a2)), ite_eq_right a1, ite_eq_left a2, ite_eq_right ha3]
        norm_num
      · by_cases a3 : (k, j) = (z, x)
        · rw [ite_eq_left (Or.inr (Or.inr a3)), ite_eq_right a1, ite_eq_right a2, ite_eq_left a3]
          norm_num
        · rw [ite_eq_right (by simp [a1, a2, a3]), ite_eq_right a1, ite_eq_right a2,
            ite_eq_right a3]; norm_num
  have hR : ∀ i ∈ (Finset.univ : Finset (ZMod n)).erase k,
      fullMatrix n c ⟨(i, k), fun h ↦ hk (congrArg Prod.snd h)⟩ v =
        (if (i, k) = (x, y) then 1 else 0) +
          (if (i, k) = (y, z) then 1 else 0) +
          (if (i, k) = (z, x) then 1 else 0) := fun i _ ↦ by
    simp only [fullMatrix_apply]
    change (if (i, k) = (x, y) ∨ (i, k) = (y, z) ∨ (i, k) = (z, x) then (1 : ℚ) else 0) = _
    by_cases a1 : (i, k) = (x, y)
    · have ha2 : (i, k) ≠ (y, z) := fun h ↦ hdisj_xy (a1.symm.trans h)
      have ha3 : (i, k) ≠ (z, x) := fun h ↦ hdisj_xz (a1.symm.trans h)
      rw [ite_eq_left (Or.inl a1), ite_eq_left a1, ite_eq_right ha2, ite_eq_right ha3]; norm_num
    · by_cases a2 : (i, k) = (y, z)
      · have ha3 : (i, k) ≠ (z, x) := fun h ↦ hdisj_yz (a2.symm.trans h)
        rw [ite_eq_left (Or.inr (Or.inl a2)), ite_eq_right a1, ite_eq_left a2, ite_eq_right ha3]
        norm_num
      · by_cases a3 : (i, k) = (z, x)
        · rw [ite_eq_left (Or.inr (Or.inr a3)), ite_eq_right a1, ite_eq_right a2, ite_eq_left a3]
          norm_num
        · rw [ite_eq_right (by simp [a1, a2, a3]), ite_eq_right a1, ite_eq_right a2,
            ite_eq_right a3]; norm_num
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    hsum_row x y, hsum_row y z, hsum_row z x,
    hsum_col x y, hsum_col y z, hsum_col z x]
  by_cases hkx : k = x <;> by_cases hky : k = y <;> by_cases hkz : k = z <;>
    simp_all [eq_comm]

private theorem fullMatrix_row_zero_in_span (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2)
    {k : ZMod n} (hk : k ≠ 0) :
    (fun v : ReducedFullCol n c ↦
        fullMatrix n c ⟨(0, k), fun h ↦ hk (congrArg Prod.snd h)⟩ v.1) ∈
      Submodule.span ℚ (Set.range (fullMatrixReduced n c)ᵀ.col) := by
  classical
  let rowVec : (ZMod n × ZMod n) → (ReducedFullCol n c → ℚ) := fun p v ↦
    if hp : p ≠ (0, 0) then fullMatrix n c ⟨p, hp⟩ v.1 else 0
  have hmem_span : ∀ p : ZMod n × ZMod n, p.1 ≠ 0 →
      rowVec p ∈ Submodule.span ℚ (Set.range (fullMatrixReduced n c)ᵀ.col) := fun p hp1 ↦ by
    have hp0 : p ≠ (0, 0) := fun h ↦ hp1 (congrArg Prod.fst h)
    have heq : rowVec p = (fullMatrixReduced n c)ᵀ.col ⟨p, hp1⟩ := by
      ext v; simp [rowVec, hp0, fullMatrixReduced_apply]
    rw [heq]; exact Submodule.subset_span ⟨⟨p, hp1⟩, rfl⟩
  let s : Finset (ZMod n) := (Finset.univ : Finset (ZMod n)).erase k
  let s0 : Finset (ZMod n) := s.erase 0
  have h0_mem : (0 : ZMod n) ∈ s := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ 0⟩
  have hvec_eq :
      (fun v : ReducedFullCol n c ↦
          fullMatrix n c ⟨(0, k), fun h ↦ hk (congrArg Prod.snd h)⟩ v.1) =
        (∑ j ∈ s, rowVec (k, j)) - ∑ i ∈ s0, rowVec (i, k) := by
    ext v
    have hid := fullMatrix_row_sum_eq hc0 hc_neg2 hk v.1
    have hsplit := Finset.add_sum_erase s (fun i ↦
      fullMatrix n c ⟨(i, k), fun h ↦ hk (congrArg Prod.snd h)⟩ v.1) h0_mem
    have hL : (∑ j ∈ s, rowVec (k, j)) v =
        ∑ j ∈ s, fullMatrix n c ⟨(k, j), fun h ↦ hk (congrArg Prod.fst h)⟩ v.1 := by
      rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (k, j) ≠ (0, 0) := fun h ↦ hk (congrArg Prod.fst h)
      dsimp only [rowVec]; split_ifs; rfl
    have hR : (∑ i ∈ s0, rowVec (i, k)) v =
        ∑ i ∈ s0, fullMatrix n c ⟨(i, k), fun h ↦ hk (congrArg Prod.snd h)⟩ v.1 := by
      rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : (i, k) ≠ (0, 0) := fun h ↦ hk (congrArg Prod.snd h)
      dsimp only [rowVec]; split_ifs; rfl
    simp only [Pi.sub_apply]; rw [hL, hR]; change _ = _; linear_combination hsplit - hid
  rw [hvec_eq]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ ↦ hmem_span (k, j) hk)
    (Submodule.sum_mem _ fun i hi ↦ hmem_span (i, k) (Finset.mem_erase.mp hi).1)

/-- **Rank preservation for `\mathbf{F}_{n, c}`**: deleting the `n - 1` rows `(0, k)` (`k ≠ 0`) and
the `n - 1` duplicate columns `(-(c + 1) * a, a)` preserves the rank of `F_{n, c}`. -/
theorem rank_fullMatrixReduced_eq (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2) :
    (fullMatrixReduced n c).rank = (fullMatrix n c).rank := by
  classical
  rw [← rank_fullMatrixColReduced_eq hc0 hc_neg2, ← Matrix.rank_transpose (fullMatrixReduced n c),
    ← Matrix.rank_transpose (fullMatrixColReduced n c),
    Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℚ (Set.range (fullMatrixReduced n c)ᵀ.col) =
      Submodule.span ℚ (Set.range (fullMatrixColReduced n c)ᵀ.col) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩
      exact Submodule.subset_span ⟨⟨u.1, reducedFullRow_ne_zero u⟩, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩
      by_cases hu1 : u.1.1 = 0
      · have hu2 : u.1.2 ≠ 0 := fun h0 ↦ u.2 (Prod.ext hu1 h0)
        have heq : (fullMatrixColReduced n c)ᵀ.col u =
            fun v : ReducedFullCol n c ↦
              fullMatrix n c ⟨(0, u.1.2), fun h ↦ hu2 (congrArg Prod.snd h)⟩ v.1 := by
          ext v
          change fullMatrix n c u v.1 = _
          have hpair : u.1 = ((0 : ZMod n), u.1.2) := Prod.ext hu1 rfl
          have heq_iff : (u.1 = v.1.1 ∨ u.1 = (v.1.1.2, fullThird c v.1.1) ∨
              u.1 = (fullThird c v.1.1, v.1.1.1)) ↔
              ((0, u.1.2) = v.1.1 ∨ (0, u.1.2) = (v.1.1.2, fullThird c v.1.1) ∨
                (0, u.1.2) = (fullThird c v.1.1, v.1.1.1)) := by
            simp only [Prod.ext_iff, hu1]
          simp only [fullMatrix_apply]
          exact if_congr heq_iff rfl rfl
        rw [heq]
        exact fullMatrix_row_zero_in_span hc0 hc_neg2 hu2
      · exact Submodule.subset_span ⟨⟨u.1, hu1⟩, rfl⟩
  rw [hspan]

end ReducedFullMatrix

/-! ### 2. Full-rank transfer from `\mathbf{F}_{n, c}` to `A_{n, c}` and `X_{2, n, c}` -/

section FullRankTransfer

/-- Non-star ordered pairs `(u, v) ∈ 𝔽_n^2` with `0 < u < v`, indexing the rows of
`\mathbf{A}_{n, c}` (`nonStarDerivedMatrix`). -/
abbrev NonStarOrderedPair (n : ℕ) [NeZero n] : Type :=
  {p : ZMod n × ZMod n // 0 < p.1 ∧ p.1 < p.2}

theorem nonStarOrderedPair_ne_zero {n : ℕ} [NeZero n] (p : NonStarOrderedPair n) :
    p.1 ≠ (0, 0) :=
  fun h ↦ (ne_of_lt p.2.1).symm (congrArg Prod.fst h)

theorem nonStarOrderedPair_swap_ne_zero {n : ℕ} [NeZero n] (p : NonStarOrderedPair n) :
    (p.1.2, p.1.1) ≠ (0, 0) :=
  fun h ↦ (ne_of_lt p.2.1).symm (congrArg Prod.snd h)

theorem card_nonStarOrderedPair (n : ℕ) [NeZero n] :
    Fintype.card (NonStarOrderedPair n) = (n - 1).choose 2 := by
  classical
  let e : NonStarOrderedPair n ≃ ((Finset.univ : Finset (ZMod n)).erase 0).powersetCard 2 :=
    { toFun := fun p ↦ ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨(ne_of_lt p.2.1).symm, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨(ne_of_lt (lt_trans p.2.1 p.2.2)).symm, Finset.mem_univ _⟩,
        Finset.card_pair (ne_of_lt p.2.2)⟩⟩
      invFun := fun s ↦
        have hs := Finset.mem_powersetCard.mp s.2
        have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
        ⟨(s.1.min' hne, s.1.max' hne), by
          have hm : s.1.min' hne ≠ 0 := (Finset.mem_erase.mp (hs.1 (Finset.min'_mem _ hne))).1
          have h0 : (0 : ZMod n) ≤ s.1.min' hne := by
            rw [zmod_le_iff_val_le, ZMod.val_zero]; exact Nat.zero_le _
          exact ⟨lt_of_le_of_ne h0 hm.symm, pair_min_lt_max hs.2 hne⟩⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; dsimp only
        have hne : ({p.1.1, p.1.2} : Finset (ZMod n)).Nonempty := by simp
        have hmin : ({p.1.1, p.1.2} : Finset (ZMod n)).min' hne = p.1.1 :=
          le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> [exact le_rfl; exact le_of_lt p.2.2])
        have hmax : ({p.1.1, p.1.2} : Finset (ZMod n)).max' hne = p.1.2 :=
          le_antisymm (Finset.max'_le _ _ _ fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> [exact le_of_lt p.2.2; exact le_rfl])
            (Finset.le_max' _ _ (by simp))
        exact Prod.ext hmin hmax
      right_inv := fun s ↦ by
        apply Subtype.ext; dsimp only
        have hs := Finset.mem_powersetCard.mp s.2
        have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
        exact Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (Finset.min'_mem _ hne)
            (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ hne)))
          (by rw [Finset.card_pair (pair_min_lt_max hs.2 hne).ne, hs.2]) }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- The `C(n - 1, 2) × C(n - 1, 2)` submatrix `\mathbf{A}_{n, c}` obtained from `M_{n, c}` by
deleting the `n - 1` star rows `(0, k)` (`k > 0`). -/
def nonStarDerivedMatrix (n : ℕ) [NeZero n] (c : ZMod n) :
    Matrix (NonStarOrderedPair n) (OrderedFaceTriple n c) ℚ :=
  (fullDerivedMatrix n c).submatrix (fun p ↦ ⟨p.1, p.2.2⟩) id

theorem nonStarDerivedMatrix_def (n : ℕ) [NeZero n] (c : ZMod n) :
    nonStarDerivedMatrix n c =
      (fullDerivedMatrix n c).submatrix (fun p ↦ ⟨p.1, p.2.2⟩) id := rfl

@[simp, grind =]
theorem nonStarDerivedMatrix_apply (n : ℕ) [NeZero n] (c : ZMod n)
    (p : NonStarOrderedPair n) (t : OrderedFaceTriple n c) :
    nonStarDerivedMatrix n c p t = fullDerivedMatrix n c ⟨p.1, p.2.2⟩ t := rfl

/-- The left-projection matrix `[I_m, -I_m, 0_L]` from `\mathbf{F}_{n, c}` to `\mathbf{F}_L` in
Equations (6.3) and (6.4). -/
def fullLeftSelector (n : ℕ) [NeZero n] :
    Matrix (NonStarOrderedPair n) (ReducedFullRow n) ℚ :=
  Matrix.of fun r u ↦ (if u.1 = r.1 then 1 else 0) - (if u.1 = (r.1.2, r.1.1) then 1 else 0)

theorem fullLeftSelector_def (n : ℕ) [NeZero n] :
    fullLeftSelector n = Matrix.of fun r u ↦
      (if u.1 = r.1 then 1 else 0) - (if u.1 = (r.1.2, r.1.1) then 1 else 0) := rfl

@[simp, grind =]
theorem fullLeftSelector_apply (n : ℕ) [NeZero n] (r : NonStarOrderedPair n)
    (u : ReducedFullRow n) :
    fullLeftSelector n r u =
      (if u.1 = r.1 then 1 else 0) - (if u.1 = (r.1.2, r.1.1) then 1 else 0) := rfl

/-- The matrix `\mathbf{F}_L := [I_m, -I_m, 0_L] \mathbf{F}_{n, c}` of Equation (6.4). -/
def fullLeftProj (n : ℕ) [NeZero n] (c : ZMod n) :
    Matrix (NonStarOrderedPair n) (ReducedFullCol n c) ℚ :=
  fullLeftSelector n * fullMatrixReduced n c

theorem fullLeftProj_def (n : ℕ) [NeZero n] (c : ZMod n) :
    fullLeftProj n c = fullLeftSelector n * fullMatrixReduced n c := rfl

section TransferProofs

variable {n : ℕ} [Fact n.Prime] {c : ZMod n}

theorem rank_fullLeftSelector_eq :
    (fullLeftSelector n).rank = (n - 1).choose 2 := by
  classical
  let R : Matrix (ReducedFullRow n) (NonStarOrderedPair n) ℚ :=
    Matrix.of fun u r ↦ if u.1 = r.1 then 1 else 0
  have hmul : fullLeftSelector n * R =
      (1 : Matrix (NonStarOrderedPair n) (NonStarOrderedPair n) ℚ) := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ u : ReducedFullRow n, fullLeftSelector n r₁ u * R u r₂ =
        fullLeftSelector n r₁ ⟨r₂.1, (ne_of_lt r₂.2.1).symm⟩ := by
      rw [Finset.sum_eq_single ⟨r₂.1, (ne_of_lt r₂.2.1).symm⟩]
      · simp [R]
      · intro u _ hu
        have hne : u.1 ≠ r₂.1 := fun h ↦ hu (Subtype.ext h)
        simp [R, hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum, fullLeftSelector_apply]
    have hswap : r₂.1 ≠ (r₁.1.2, r₁.1.1) := by
      intro h
      have h1 : r₂.1.1 = r₁.1.2 := congrArg Prod.fst h
      have h2 : r₂.1.2 = r₁.1.1 := congrArg Prod.snd h
      have hlt2 := r₂.2.2; rw [h1, h2] at hlt2; exact lt_asymm hlt2 r₁.2.2
    by_cases heq : r₁ = r₂
    · subst heq; simp [hswap]
    · have hne : r₂.1 ≠ r₁.1 := fun h ↦ heq (Subtype.ext h).symm
      simp [heq, hne, hswap]
  have hle1 : (fullLeftSelector n).rank ≤ Fintype.card (NonStarOrderedPair n) :=
    Matrix.rank_le_card_height _
  have hle2 : Fintype.card (NonStarOrderedPair n) ≤ (fullLeftSelector n).rank := by
    have hr := congrArg Matrix.rank hmul
    rw [Matrix.rank_one] at hr; rw [← hr]; exact Matrix.rank_mul_le_left _ _
  rw [le_antisymm hle1 hle2, card_nonStarOrderedPair]

theorem fullLeftProj_apply_eq (r : NonStarOrderedPair n) (v : ReducedFullCol n c) :
    fullLeftProj n c r v =
      fullMatrix n c ⟨r.1, nonStarOrderedPair_ne_zero r⟩ v.1 -
        fullMatrix n c ⟨(r.1.2, r.1.1), nonStarOrderedPair_swap_ne_zero r⟩ v.1 := by
  classical
  rw [fullLeftProj_def, Matrix.mul_apply]
  let u₁ : ReducedFullRow n := ⟨r.1, (ne_of_lt r.2.1).symm⟩
  let u₂ : ReducedFullRow n := ⟨(r.1.2, r.1.1), (ne_of_lt (lt_trans r.2.1 r.2.2)).symm⟩
  have hu12 : u₁ ≠ u₂ := fun h ↦ (ne_of_lt r.2.2) (congrArg Prod.fst (congrArg Subtype.val h))
  rw [Finset.sum_eq_add u₁ u₂ hu12]
  · have hsw : u₁.1 ≠ (r.1.2, r.1.1) := fun h ↦ (ne_of_lt r.2.2) (congrArg Prod.fst h)
    have hsw2 : u₂.1 ≠ r.1 := fun h ↦ (ne_of_lt r.2.2) (congrArg Prod.fst h).symm
    have heq1 : u₁.1 = r.1 := rfl
    have heq2 : u₂.1 = (r.1.2, r.1.1) := rfl
    simp only [fullLeftSelector_apply, fullMatrixReduced_apply, heq1, heq2, ↓reduceIte]
    rw [ite_eq_right hsw, ite_eq_right hsw2]
    ring
  · intro u _ ⟨hu1, hu2⟩
    have hne1 : u.1 ≠ r.1 := fun h ↦ hu1 (Subtype.ext h)
    have hne2 : u.1 ≠ (r.1.2, r.1.1) := fun h ↦ hu2 (Subtype.ext h)
    simp [fullLeftSelector_apply, hne1, hne2]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- **Equation (6.3) & Items 1–3 of Claim 6.3**:
for every `r : NonStarOrderedPair n`, on `OrderedFaceTriple` columns `(x, y, z)`, `\mathbf{F}_L`
agrees with `\mathbf{A}_{n, c}`. -/
theorem fullLeftProj_eq_nonStarDerivedMatrix
    (t : OrderedFaceTriple n c) (ht_ok : t.1.1 + (c + 1) * t.1.2.1 ≠ 0)
    (r : NonStarOrderedPair n) :
    fullLeftProj n c r ⟨⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩, ht_ok⟩ =
      nonStarDerivedMatrix n c r t := by
  rw [fullLeftProj_apply_eq, nonStarDerivedMatrix_apply, fullDerivedMatrix_apply]

theorem fullLeftProj_diag_col_eq_zero (v : ReducedFullCol n c) (hxy : v.1.1.1 = v.1.1.2)
    (r : NonStarOrderedPair n) :
    fullLeftProj n c r v = 0 := by
  rw [fullLeftProj_apply_eq]
  set x := v.1.1.1
  have hv_eq : v.1.1 = (x, x) := Prod.ext rfl hxy.symm
  have hr_ne : r.1 ≠ (x, x) := fun h ↦
    (ne_of_lt r.2.2) ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  have hrsw_ne : (r.1.2, r.1.1) ≠ (x, x) := fun h ↦
    (ne_of_lt r.2.2) ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm)
  simp only [fullMatrix_apply]
  rw [hv_eq]
  simp only [hr_ne, hrsw_ne, false_or]
  have hor : (r.1 = (x, fullThird c (x, x)) ∨ r.1 = (fullThird c (x, x), x)) ↔
      ((r.1.2, r.1.1) = (x, fullThird c (x, x)) ∨ (r.1.2, r.1.1) = (fullThird c (x, x), x)) := by
    simp [Prod.ext_iff]; tauto
  rw [if_congr hor rfl rfl, sub_self]

theorem fullLeftProj_dup_col_eq_zero (v : ReducedFullCol n c)
    (hxz : v.1.1.1 = fullThird c v.1.1) (r : NonStarOrderedPair n) :
    fullLeftProj n c r v = 0 := by
  rw [fullLeftProj_apply_eq]
  set x := v.1.1.1; set y := v.1.1.2
  have hz_eq : fullThird c v.1.1 = x := hxz.symm
  have hr_ne : r.1 ≠ (x, x) := fun h ↦
    (ne_of_lt r.2.2) ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  have hrsw_ne : (r.1.2, r.1.1) ≠ (x, x) := fun h ↦
    (ne_of_lt r.2.2) ((congrArg Prod.snd h).trans (congrArg Prod.fst h).symm)
  simp only [fullMatrix_apply, hz_eq]
  have hv_eq : v.1.1 = (x, y) := rfl
  rw [hv_eq]
  have hor : (r.1 = (x, y) ∨ r.1 = (y, x) ∨ r.1 = (x, x)) ↔
      ((r.1.2, r.1.1) = (x, y) ∨ (r.1.2, r.1.1) = (y, x) ∨ (r.1.2, r.1.1) = (x, x)) := by
    simp [Prod.ext_iff, hr_ne, hrsw_ne]; tauto
  rw [if_congr hor rfl rfl, sub_self]

theorem fullLeftProj_swap_col_eq_neg (hc0 : c ≠ 0) (v : ReducedFullCol n c)
    (hyx : v.1.1.2 < v.1.1.1) (hxz : v.1.1.1 ≠ fullThird c v.1.1)
    (hyz : v.1.1.2 ≠ fullThird c v.1.1) (r : NonStarOrderedPair n) :
    let t : OrderedFaceTriple n c :=
      ⟨(v.1.1.2, v.1.1.1, fullThird c v.1.1), hyx, hyz, hxz, by
        have hs := mul_fullThird_add hc0 v.1.1; linear_combination hs⟩
    fullLeftProj n c r v = -nonStarDerivedMatrix n c r t := by
  intro t
  rw [fullLeftProj_apply_eq, nonStarDerivedMatrix_apply, fullDerivedMatrix_apply]
  set x := v.1.1.2
  set y := v.1.1.1
  set z := fullThird c v.1.1
  have hz_t : fullThird c (x, y) = z := (fullThird_eq_iff hc0).mpr (by
    have hs := mul_fullThird_add hc0 v.1.1; linear_combination hs)
  have hflip : ∀ p q : ZMod n × ZMod n, q = (p.2, p.1) →
      ((p = v.1.1 ∨ p = (v.1.1.2, fullThird c v.1.1) ∨ p = (fullThird c v.1.1, v.1.1.1)) ↔
        (q = (x, y) ∨ q = (y, z) ∨ q = (z, x))) := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hq
    rcases Prod.ext_iff.mp hq with ⟨rfl, rfl⟩
    simp only [Prod.ext_iff, x, y, z]
    tauto
  have h1 : fullMatrix n c ⟨r.1, nonStarOrderedPair_ne_zero r⟩ v.1 =
      fullMatrix n c ⟨(r.1.2, r.1.1), orderedPair_swap_ne_zero ⟨r.1, r.2.2⟩⟩
        ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩ := by
    simp only [fullMatrix_apply]
    change (if r.1 = v.1.1 ∨ r.1 = (v.1.1.2, fullThird c v.1.1) ∨
        r.1 = (fullThird c v.1.1, v.1.1.1) then (1 : ℚ) else 0) =
      if (r.1.2, r.1.1) = (x, y) ∨ (r.1.2, r.1.1) = (y, fullThird c (x, y)) ∨
          (r.1.2, r.1.1) = (fullThird c (x, y), x) then 1 else 0
    rw [hz_t]
    exact if_congr (hflip r.1 (r.1.2, r.1.1) rfl) rfl rfl
  have h2 : fullMatrix n c ⟨(r.1.2, r.1.1), nonStarOrderedPair_swap_ne_zero r⟩ v.1 =
      fullMatrix n c ⟨r.1, orderedPair_ne_zero ⟨r.1, r.2.2⟩⟩
        ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩ := by
    simp only [fullMatrix_apply]
    change (if (r.1.2, r.1.1) = v.1.1 ∨ (r.1.2, r.1.1) = (v.1.1.2, fullThird c v.1.1) ∨
        (r.1.2, r.1.1) = (fullThird c v.1.1, v.1.1.1) then (1 : ℚ) else 0) =
      if r.1 = (x, y) ∨ r.1 = (y, fullThird c (x, y)) ∨
          r.1 = (fullThird c (x, y), x) then 1 else 0
    rw [hz_t]
    exact if_congr (hflip (r.1.2, r.1.1) r.1 rfl) rfl rfl
  rw [h1, h2]
  ring

/-- Deleting the `n - 1` star rows `(0, k)` (`k > 0`) preserves the rank of `M_{n, c}`. -/
theorem rank_nonStarDerivedMatrix_eq_fullDerivedMatrix (hc0 : c ≠ 0) (hc_neg2 : c ≠ -2) :
    (nonStarDerivedMatrix n c).rank = (fullDerivedMatrix n c).rank := by
  classical
  rw [← Matrix.rank_transpose (nonStarDerivedMatrix n c),
    ← Matrix.rank_transpose (fullDerivedMatrix n c),
    Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℚ (Set.range (nonStarDerivedMatrix n c)ᵀ.col) =
      Submodule.span ℚ (Set.range (fullDerivedMatrix n c)ᵀ.col) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨⟨r.1, r.2.2⟩, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      by_cases hr0 : r.1.1 = 0
      · have hk0 : r.1.2 ≠ 0 := fun h0 ↦ (ne_of_lt r.2) (hr0.trans h0.symm)
        let rowPair : (ZMod n × ZMod n) → (OrderedFaceTriple n c → ℚ) := fun p t ↦
          if hp : p.1 < p.2 then fullDerivedMatrix n c ⟨p, hp⟩ t
          else if hp2 : p.2 < p.1 then -fullDerivedMatrix n c ⟨(p.2, p.1), hp2⟩ t
          else 0
        have hmem_ns : ∀ j : ZMod n, j ≠ 0 → j ≠ r.1.2 →
            rowPair (r.1.2, j) ∈ Submodule.span ℚ (Set.range (nonStarDerivedMatrix n c)ᵀ.col) := by
          intro j hj0 hjk
          have hpos : ∀ w : ZMod n, w ≠ 0 → (0 : ZMod n) < w := fun w hw ↦
            lt_of_le_of_ne (by rw [zmod_le_iff_val_le, ZMod.val_zero]; exact Nat.zero_le _) hw.symm
          rcases lt_trichotomy r.1.2 j with hlt | rfl | hgt
          · have heq : rowPair (r.1.2, j) =
                (nonStarDerivedMatrix n c)ᵀ.col ⟨(r.1.2, j), hpos _ hk0, hlt⟩ := by
              ext t; dsimp only [rowPair]; split_ifs <;> rfl
            rw [heq]; exact Submodule.subset_span ⟨⟨(r.1.2, j), hpos _ hk0, hlt⟩, rfl⟩
          · exact False.elim (hjk rfl)
          · have heq : rowPair (r.1.2, j) =
                -(nonStarDerivedMatrix n c)ᵀ.col ⟨(j, r.1.2), hpos _ hj0, hgt⟩ := by
              ext t; dsimp only [rowPair]
              rw [dite_eq_right (not_lt_of_gt hgt), dite_eq_left hgt]; rfl
            rw [heq]
            exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(j, r.1.2), hpos _ hj0, hgt⟩, rfl⟩)
        let s : Finset (ZMod n) := ((Finset.univ : Finset (ZMod n)).erase 0).erase r.1.2
        have hs_eq : ((Finset.univ : Finset (ZMod n)).erase r.1.2).erase 0 = s := by
          ext w; simp [s, and_comm]
        have hvec_eq : (fullDerivedMatrix n c)ᵀ.col r = ∑ j ∈ s, rowPair (r.1.2, j) := by
          ext t
          set v : FullPair n := ⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩
          have hid := fullMatrix_row_sum_eq hc0 hc_neg2 hk0 v
          let f : ZMod n → ℚ := fun j ↦
            if hj : j ≠ r.1.2 then
              fullMatrix n c ⟨(r.1.2, j), fun h ↦ hk0 (congrArg Prod.fst h)⟩ v -
                fullMatrix n c ⟨(j, r.1.2), fun h ↦ hk0 (congrArg Prod.snd h)⟩ v
            else 0
          have hsum_erase_k : ∑ j ∈ (Finset.univ : Finset (ZMod n)).erase r.1.2, f j = 0 := by
            have heq1 : ∑ j ∈ (Finset.univ : Finset (ZMod n)).erase r.1.2, f j =
                ∑ j ∈ (Finset.univ : Finset (ZMod n)).erase r.1.2,
                  (fullMatrix n c ⟨(r.1.2, j), fun h ↦ hk0 (congrArg Prod.fst h)⟩ v -
                    fullMatrix n c ⟨(j, r.1.2), fun h ↦ hk0 (congrArg Prod.snd h)⟩ v) :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hj' := (Finset.mem_erase.mp hj).1
                dsimp only [f]; split_ifs; rfl
            rw [heq1, Finset.sum_sub_distrib, hid, sub_self]
          have h0_mem : (0 : ZMod n) ∈ (Finset.univ : Finset (ZMod n)).erase r.1.2 :=
            Finset.mem_erase.mpr ⟨hk0.symm, Finset.mem_univ 0⟩
          have hsplit := Finset.add_sum_erase ((Finset.univ : Finset (ZMod n)).erase r.1.2) f h0_mem
          rw [hsum_erase_k, hs_eq] at hsplit
          have hf0 : f 0 = -fullDerivedMatrix n c r t := by
            have hr_eq : r = ⟨(0, r.1.2), by rw [← hr0]; exact r.2⟩ :=
              Subtype.ext (Prod.ext hr0 rfl)
            dsimp only [f]; split_ifs with h0ne
            · conv_rhs => rw [hr_eq]
              rw [fullDerivedMatrix_apply]; ring
            · exact False.elim (h0ne hk0.symm)
          have hsum_s : (∑ j ∈ s, rowPair (r.1.2, j)) t = ∑ j ∈ s, f j := by
            rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_ne : j ≠ r.1.2 := (Finset.mem_erase.mp hj).1
            dsimp only [f, rowPair]
            rcases lt_trichotomy r.1.2 j with hlt | rfl | hgt
            · split_ifs <;> try order
              rw [fullDerivedMatrix_apply]
            · exact False.elim (hj_ne rfl)
            · split_ifs <;> try order
              rw [fullDerivedMatrix_apply]; ring
          rw [hsum_s]; change fullDerivedMatrix n c r t = ∑ j ∈ s, f j
          linear_combination -hsplit + hf0
        rw [hvec_eq]
        exact Submodule.sum_mem _ fun j hj ↦ hmem_ns j
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
      · have hr_pos : (0 : ZMod n) < r.1.1 := lt_of_le_of_ne
          (by rw [zmod_le_iff_val_le, ZMod.val_zero]; exact Nat.zero_le _) (Ne.symm hr0)
        exact Submodule.subset_span ⟨⟨r.1, hr_pos, r.2⟩, rfl⟩
  rw [hspan]

/-- **Rank preservation for `F_{n, c} → A_{n, c}`** (Claim 6.3):
for prime `n` and `c ∈ 𝔽_n \ {0, 1, -2}` (in particular `c ∈ {2, …, n - 3}`), if
`(fullMatrix n c).rank = n ^ 2 - n`, then `(boundaryOperatorMatrix 2 n c).rank = (n - 1).choose 2`.
-/
theorem rank_boundaryOperatorMatrix_eq_of_rank_fullMatrix (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hc_neg2 : c ≠ -2) (hrank : (fullMatrix n c).rank = n ^ 2 - n) :
    (boundaryOperatorMatrix 2 n c).rank = (n - 1).choose 2 := by
  classical
  have hred_range : LinearMap.range (fullMatrixReduced n c).mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      change (fullMatrixReduced n c).rank = _
      rw [rank_fullMatrixReduced_eq hc0 hc_neg2, hrank, Module.finrank_pi, card_reducedFullRow])
  have hFL_rank : (fullLeftProj n c).rank = (n - 1).choose 2 := by
    rw [fullLeftProj_def, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp,
      hred_range, Submodule.map_top]
    exact rank_fullLeftSelector_eq
  have hFL_eq_ns : (fullLeftProj n c).rank = (nonStarDerivedMatrix n c).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    have hspan : Submodule.span ℚ (Set.range (fullLeftProj n c).col) =
        Submodule.span ℚ (Set.range (nonStarDerivedMatrix n c).col) := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩
        by_cases hxy : v.1.1.1 = v.1.1.2
        · have h0 : (fullLeftProj n c).col v = 0 :=
            funext fun r ↦ fullLeftProj_diag_col_eq_zero v hxy r
          rw [h0]; exact Submodule.zero_mem _
        · by_cases hxz : v.1.1.1 = fullThird c v.1.1
          · have h0 : (fullLeftProj n c).col v = 0 :=
              funext fun r ↦ fullLeftProj_dup_col_eq_zero v hxz r
            rw [h0]; exact Submodule.zero_mem _
          · have hyz : v.1.1.2 ≠ fullThird c v.1.1 := fun h ↦ v.2 (by
              have hs := mul_fullThird_add hc0 v.1.1; rw [← h] at hs; linear_combination hs)
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · let t : OrderedFaceTriple n c :=
                ⟨(v.1.1.1, v.1.1.2, fullThird c v.1.1), hlt, hxz, hyz, mul_fullThird_add hc0 v.1.1⟩
              have hcol : (fullLeftProj n c).col v = (nonStarDerivedMatrix n c).col t :=
                funext fun r ↦ fullLeftProj_eq_nonStarDerivedMatrix t v.2 r
              rw [hcol]; exact Submodule.subset_span ⟨t, rfl⟩
            · let t : OrderedFaceTriple n c :=
                ⟨(v.1.1.2, v.1.1.1, fullThird c v.1.1), hgt, hyz, hxz, by
                  have hs := mul_fullThird_add hc0 v.1.1; linear_combination hs⟩
              have hcol : (fullLeftProj n c).col v = -(nonStarDerivedMatrix n c).col t :=
                funext fun r ↦ fullLeftProj_swap_col_eq_neg hc0 v hgt hxz hyz r
              rw [hcol]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨t, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
        have ht_ok : t.1.1 + (c + 1) * t.1.2.1 ≠ 0 := fun h0 ↦ by
          have hmul : c * (t.1.2.2 - t.1.2.1) = 0 := by linear_combination t.2.2.2.2 - h0
          exact t.2.2.2.1 ((sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc0)).symm)
        let v : ReducedFullCol n c := ⟨⟨(t.1.1, t.1.2.1), orderedFaceTriple_ne_zero t⟩, ht_ok⟩
        have hcol : (nonStarDerivedMatrix n c).col t = (fullLeftProj n c).col v :=
          funext fun r ↦ (fullLeftProj_eq_nonStarDerivedMatrix t ht_ok r).symm
        rw [hcol]; exact Submodule.subset_span ⟨v, rfl⟩
    rw [hspan]
  rw [← rank_fullDerivedMatrix_eq hc0 hc1,
    ← rank_nonStarDerivedMatrix_eq_fullDerivedMatrix hc0 hc_neg2, ← hFL_eq_ns, hFL_rank]

/-- **Claim 6.3 (hypertree criterion)**:
for prime `n` and `c ∈ 𝔽_n \ {0, 1, -2}` (in particular `c ∈ {2, …, n - 3}`), if
`(fullMatrix n c).rank = n ^ 2 - n`, then `X_{2, n, c}` is a `2`-hypertree. -/
theorem isHypertree_of_rank_fullMatrix (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hc_neg2 : c ≠ -2) (hrank : (fullMatrix n c).rank = n ^ 2 - n) :
    (hyperpathComplex 2 n c).IsHypertree 2 := by
  classical
  exact (isHypertree_two_iff_rank_eq hc_neg2 hc1).mpr
    (rank_boundaryOperatorMatrix_eq_of_rank_fullMatrix hc0 hc1 hc_neg2 hrank)

/-- **Claim 6.3 (hyperpath criterion)**:
for prime `n` and `c ∈ 𝔽_n \ {0, 1, -2}` (in particular `c ∈ {2, …, n - 3}`), if
`(fullMatrix n c).rank = n ^ 2 - n`, then `X_{2, n, c}` is a `2`-hyperpath. -/
theorem isHyperpath_of_rank_fullMatrix (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hc_neg2 : c ≠ -2) (hrank : (fullMatrix n c).rank = n ^ 2 - n) :
    (hyperpathComplex 2 n c).IsHyperpath 2 := by
  classical
  exact (isHyperpath_two_iff_rank_eq hc0 hc1 hc_neg2).mpr
    (rank_boundaryOperatorMatrix_eq_of_rank_fullMatrix hc0 hc1 hc_neg2 hrank)

end TransferProofs

end FullRankTransfer

end Papers.arxiv_2011_09936
