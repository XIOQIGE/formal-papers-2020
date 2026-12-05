module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_11752.CommutatorFourier

/-!
# Distance Level Sets, Commutator Diagonalization, and Neutral Spectrum on $\mathcal{C}_3^N$

This module formalizes the first half of Section 3 of Hogan–Lakey (`arXiv:2012.11752`) on
$\mathcal{C}_3^N$: level-set cardinalities ($|\Sigma_r| = 2^r \binom{N}{r}$), neutral neighbors,
coordinate formulas for $A_+$ and $A_0$, commutator diagonalization $C f = (2N - 3r) f - A_0 f$ on
$\Sigma_r$, reflection-parity eigenvectors and the exact $A_0$-spectrum
$\{2s - r \mid 0 \le s \le r\}$ with Hadamard–Walsh realizations, and raising of $A_0$-eigenvalues
by $A_+$.

## Main declarations

- `Papers.arxiv_2012_11752.C3.coordLevel_le_one`, `coordLevel_eq_one_iff`,
  `pathDist_le_dim`, `pathDist_eq_card_nonzero`, `card_distLevelSet`, `sum_card_distLevelSet`.
- `Papers.arxiv_2012_11752.C3.adj_and_eq_coordReflect_of_eq_off_coord`,
  `outerAdjOp_apply_c3`, `neutralAdjOp_apply_c3`, `outerAdjOp_pow_eq_zero_of_lt`.
- `Papers.arxiv_2012_11752.C3.commOp_apply_c3`, `commOp_eq_of_supportedOn`,
  `commOp_add_neutralAdjOp_eq_of_supportedOn`.
- `Papers.arxiv_2012_11752.C3.neutralAdjOp_eigen_of_reflectSymm`,
  `neutralAdjOp_annihilatingPoly_of_supportedOn`, `exists_eigenvalue_eq_two_mul_sub`,
  `exists_eigenvector_two_mul_sub`.
- `Papers.arxiv_2012_11752.C3.neutralAdjOp_comp_outerAdjOp`,
  `neutralAdjOp_outerAdjOp_eigen`, `neutralAdjOp_outerAdjOp_supportedOn`.

## Source correspondence

References to `hl_jfaa_2020.tex` (`arXiv:2012.11752`), Section 3:
- Lines 221–229: `coordLevel_le_one`, `coordLevel_eq_one_iff`, `pathDist_le_dim`,
  `pathDist_eq_card_nonzero`, `card_distLevelSet`, `sum_card_distLevelSet`,
  `adj_and_eq_coordReflect_of_eq_off_coord`, `outerAdjOp_apply_c3`, `neutralAdjOp_apply_c3`,
  `outerAdjOp_pow_eq_zero_of_lt`.
- Theorem 2 (, lines 231–245): `commOp_apply_c3`,
  `commOp_eq_of_supportedOn`, `commOp_add_neutralAdjOp_eq_of_supportedOn`.
- Lemma 3 and $A_0$-spectrum (lines 247–260, 280–288): `neutralAdjOp_eigen_of_reflectSymm`,
  `neutralAdjOp_annihilatingPoly_of_supportedOn`, `exists_eigenvalue_eq_two_mul_sub`,
  `exists_eigenvector_two_mul_sub`.
- Lemma 4 (, lines 262–277): `neutralAdjOp_comp_outerAdjOp`,
  `neutralAdjOp_outerAdjOp_eigen`, `neutralAdjOp_outerAdjOp_supportedOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_11752.C3

open Finset

private abbrev EndC3 (N : ℕ) := ((Fin N → ZMod 3) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 3) → ℂ)

/-! ### 1. Coordinate Levels and Distance Level Set Cardinalities -/

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Every coordinate in `ZMod 3` has cyclic level at most `1`. -/
theorem coordLevel_le_one (x : ZMod 3) : coordLevel 3 x ≤ 1 := by fin_cases x <;> decide

/-- A coordinate in `ZMod 3` has cyclic level `1` if and only if it is nonzero. -/
theorem coordLevel_eq_one_iff {x : ZMod 3} : coordLevel 3 x = 1 ↔ x ≠ 0 := by revert x; decide

/-- The path distance of any vertex in `(ZMod 3)^N` is at most `N`. -/
theorem pathDist_le_dim (N : ℕ) (v : Fin N → ZMod 3) : pathDist 3 N v ≤ N := by
  calc pathDist 3 N v = ∑ k : Fin N, coordLevel 3 (v k) := pathDist_def 3 N v
    _ ≤ ∑ _k : Fin N, 1 := Finset.sum_le_sum fun k _ ↦ coordLevel_le_one (v k)
    _ = N := by simp

/-- In `(ZMod 3)^N`, the path distance equals the number of level-one coordinates. -/
theorem pathDist_eq_card_nonzero (N : ℕ) (v : Fin N → ZMod 3) :
    pathDist 3 N v = (Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1).card := by
  rw [pathDist_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rcases zmod3_cases (v k) with hk | hk | hk <;> rw [hk] <;> decide

private lemma filter_coordReflect_eq {N : ℕ} (k : Fin N) (v : Fin N → ZMod 3) :
    (Finset.univ.filter fun j ↦ coordLevel 3 (coordReflect k v j) = 1) =
    (Finset.univ.filter fun j ↦ coordLevel 3 (v j) = 1) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp [coordLevel_neg]
  · simp [hjk]

/-- Cardinality of `Σ_r` in `(ZMod 3)^N`: `|Σ_r| = 2^r * Nat.choose N r`. -/
theorem card_distLevelSet (N r : ℕ) :
    (Finset.univ.filter fun v : Fin N → ZMod 3 ↦ v ∈ distLevelSet 3 N r).card =
      2 ^ r * Nat.choose N r := by
  let supp (v : Fin N → ZMod 3) := Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin N → ZMod 3 ↦ v ∈ distLevelSet 3 N r),
      supp v ∈ (Finset.univ : Finset (Fin N)).powersetCard r := fun v hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_distLevelSet_iff,
      pathDist_eq_card_nonzero] at hv
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
      ((Finset.univ.filter fun v : Fin N → ZMod 3 ↦ v ∈ distLevelSet 3 N r).filter
        fun v ↦ supp v = S).card = 2 ^ r := by
    intro S hS; have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    let encode : (S → Bool) → (Fin N → ZMod 3) := fun b k ↦
      if hk : k ∈ S then if b ⟨k, hk⟩ then 1 else -1 else 0
    have hinj : Set.InjOn encode (↑(Finset.univ : Finset (S → Bool))) := by
      intro b₁ _ b₂ _ heq; ext ⟨k, hk⟩
      have hk_eq := congrFun heq k; simp only [encode, hk, ↓reduceDIte] at hk_eq
      cases hb₁ : b₁ ⟨k, hk⟩ <;> cases hb₂ : b₂ ⟨k, hk⟩ <;> rw [hb₁, hb₂] at hk_eq <;>
        revert hk_eq <;> decide
    have himg : (Finset.univ : Finset (S → Bool)).image encode =
        (Finset.univ.filter fun v : Fin N → ZMod 3 ↦ v ∈ distLevelSet 3 N r).filter
          fun v ↦ supp v = S := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        mem_distLevelSet_iff, pathDist_eq_card_nonzero]
      refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨_, hv⟩ ↦ ?_⟩
      · subst hb; have hsupp : supp (encode b) = S := by
          ext k; by_cases hk : k ∈ S
          · simp [supp, encode, hk, show coordLevel 3 (if b ⟨k, hk⟩ then (1 : ZMod 3) else -1) = 1
              by cases b ⟨k, hk⟩ <;> decide]
          · simp [supp, encode, hk]
        exact ⟨by rw [congrArg Finset.card hsupp, hScard], hsupp⟩
      · subst hv; refine ⟨fun ⟨k, _⟩ ↦ decide (v k = 1), funext fun k ↦ ?_⟩
        by_cases hk : k ∈ supp v
        · have hk' : coordLevel 3 (v k) = 1 := by simpa [supp] using hk
          simp only [encode, hk, ↓reduceDIte]
          rcases zmod3_cases (v k) with h | h | h <;> simp only [h] at hk' ⊢ <;>
            revert hk' <;> decide
        · simp [encode, hk, not_not.mp (coordLevel_eq_one_iff.not.mp (by simpa [supp] using hk))]
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, hScard]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_comm, Nat.cast_id]

/-- Partition identity `∑_{r=0}^N |Σ_r| = 3^N` for `(ZMod 3)^N`. -/
theorem sum_card_distLevelSet (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1),
      (Finset.univ.filter fun v : Fin N → ZMod 3 ↦ v ∈ distLevelSet 3 N r).card) = 3 ^ N := by
  simp_rw [card_distLevelSet]; simpa [add_comm] using (add_pow (2 : ℕ) 1 N).symm

/-! ### 2. Neutral Neighbors and Coordinate Partial Adjacency Formulas -/

private lemma zmod3_eq_neg_of_level_eq_of_ne {x y : ZMod 3}
    (hl : coordLevel 3 x = coordLevel 3 y) (hne : x ≠ y) :
    y = -x ∧ (y = x + 1 ∨ y = x - 1) := by revert x y; decide

/-- Two distinct vertices in `Σ_r` on `(ZMod 3)^N` that agree in all coordinates except `k`
are adjacent and related by the `k`-th coordinate reflection. -/
theorem adj_and_eq_coordReflect_of_eq_off_coord {N r : ℕ} {v w : Fin N → ZMod 3} {k : Fin N}
    (hv : v ∈ distLevelSet 3 N r) (hw : w ∈ distLevelSet 3 N r) (hne : v ≠ w)
    (hoff : ∀ j : Fin N, j ≠ k → v j = w j) :
    (cycleProductGraph 3 N).Adj v w ∧ w = coordReflect k v := by
  have hdist : pathDist 3 N v = pathDist 3 N w := by rw [mem_distLevelSet_iff] at hv hw; omega
  rw [pathDist_split 3 N v k, pathDist_split 3 N w k,
    Finset.sum_congr rfl fun j hj ↦ by rw [hoff j (Finset.ne_of_mem_erase hj)]] at hdist
  have hvne : v k ≠ w k := fun hvk ↦ hne <| funext fun j ↦
    if hjk : j = k then hjk ▸ hvk else hoff j hjk
  obtain ⟨hneg, hstep⟩ := zmod3_eq_neg_of_level_eq_of_ne (Nat.add_right_cancel hdist) hvne
  refine ⟨(cycleProductGraph_adj_iff (by omega : 3 ≤ 3)).mpr ⟨k, ?_⟩, funext fun j ↦ ?_⟩
  · rcases hstep with h | h
    · exact Or.inl <| funext fun j ↦ by
        by_cases hjk : j = k; · subst hjk; simp [h]
        simp [Pi.single_eq_of_ne hjk, hoff j hjk]
    · exact Or.inr <| funext fun j ↦ by
        by_cases hjk : j = k; · subst hjk; simp [h]
        simp [Pi.single_eq_of_ne hjk, hoff j hjk]
  · by_cases hjk : j = k
    · subst hjk; rw [coordReflect_apply_same, hneg]
    · rw [coordReflect_apply_ne hjk, ← hoff j hjk]

private lemma zmod3_outer_step (x : ZMod 3) (b : Bool) :
    coordLevel 3 (x + signStep 3 b) < coordLevel 3 x ↔
      (x = 1 ∧ b = false) ∨ (x = 2 ∧ b = true) := by revert x b; decide

private lemma zmod3_neutral_step (x : ZMod 3) (b : Bool) :
    coordLevel 3 (x + signStep 3 b) = coordLevel 3 x ↔
      (x = 1 ∧ b = true) ∨ (x = 2 ∧ b = false) := by revert x b; decide

private lemma add_single_eq_update {N : ℕ} (v : Fin N → ZMod 3) (k : Fin N) (c y : ZMod 3)
    (h : v k + c = y) : v + Pi.single k c = Function.update v k y := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp [h]
  · simp [Pi.single_eq_of_ne hjk, Function.update_of_ne hjk]

private lemma add_single_eq_coordReflect {N : ℕ} (v : Fin N → ZMod 3) (k : Fin N) (c : ZMod 3)
    (h : v k + c = -v k) : v + Pi.single k c = coordReflect k v := by
  rw [coordReflect_def]; exact add_single_eq_update v k c (-v k) h

/-- Coordinate formula for `A_+` on `(ZMod 3)^N`: `(A_+ f)(v) = ∑_{k : d_k(v)=1} f(v_k^-)`. -/
theorem outerAdjOp_apply_c3 (N : ℕ) (f : (Fin N → ZMod 3) → ℂ) (v : Fin N → ZMod 3) :
    outerAdjOp 3 N f v =
      ∑ k ∈ Finset.univ.filter (fun k ↦ coordLevel 3 (v k) = 1), f (Function.update v k 0) := by
  rw [outerAdjOp_apply_coords (by omega : 3 ≤ 3), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [zmod3_outer_step]; rw [Fintype.sum_bool]
  rcases zmod3_cases (v k) with hk | hk | hk
  · rw [hk]; simp [show (0 : ZMod 3) ≠ 2 by decide]
  · rw [add_single_eq_update v k (signStep 3 false) 0 (by rw [hk]; decide), hk]
    simp [show coordLevel 3 (1 : ZMod 3) = 1 by decide, show (1 : ZMod 3) ≠ 2 by decide]
  · rw [add_single_eq_update v k (signStep 3 true) 0 (by rw [hk]; decide), hk]
    simp [show coordLevel 3 (2 : ZMod 3) = 1 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- Coordinate formula for `A_0` on `(ZMod 3)^N`: `(A_0 f)(v) = ∑_{k : d_k(v)=1} f(ṽ_k)`. -/
theorem neutralAdjOp_apply_c3 (N : ℕ) (f : (Fin N → ZMod 3) → ℂ) (v : Fin N → ZMod 3) :
    neutralAdjOp 3 N f v =
      ∑ k ∈ Finset.univ.filter (fun k ↦ coordLevel 3 (v k) = 1), f (coordReflect k v) := by
  rw [neutralAdjOp_apply_coords (by omega : 3 ≤ 3), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [zmod3_neutral_step]; rw [Fintype.sum_bool]
  rcases zmod3_cases (v k) with hk | hk | hk
  · rw [hk]; simp [show (0 : ZMod 3) ≠ 2 by decide]
  · rw [add_single_eq_coordReflect v k (signStep 3 true) (by rw [hk]; decide), hk]
    simp [show coordLevel 3 (1 : ZMod 3) = 1 by decide, show (1 : ZMod 3) ≠ 2 by decide]
  · rw [add_single_eq_coordReflect v k (signStep 3 false) (by rw [hk]; decide), hk]
    simp [show coordLevel 3 (2 : ZMod 3) = 1 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- If `f` is supported in `Σ_r` on `(ZMod 3)^N` and `k > N - r`, then `A_+^k f = 0`. -/
theorem outerAdjOp_pow_eq_zero_of_lt {N r k : ℕ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r)) (hk : N - r < k) :
    (outerAdjOp 3 N ^ k) f = 0 := by
  have hsupp := mem_supportedOn_iff.mp (outerAdjOp_pow_maps_distLevelSet (k := k) hf)
  ext v; by_cases hv : pathDist 3 N v = r + k
  · have hle := pathDist_le_dim N v; omega
  · exact hsupp v (by simpa [mem_distLevelSet_iff] using hv)

/-! ### 3. Commutator Diagonalization on `Σ_r` -/

private lemma zmod3_comm_first (x : ZMod 3) (b₁ b₂ : Bool) :
    (coordLevel 3 x < coordLevel 3 (x + signStep 3 b₁) ∧
      coordLevel 3 (x + signStep 3 b₁ + signStep 3 b₂) < coordLevel 3 (x + signStep 3 b₁)) ↔
      (x = 0 ∧ b₂ = !b₁) := by revert x b₁ b₂; decide

private lemma zmod3_comm_second (x : ZMod 3) (b₂ b₁ : Bool) :
    (coordLevel 3 (x + signStep 3 b₂) < coordLevel 3 x ∧
      coordLevel 3 (x + signStep 3 b₂) < coordLevel 3 (x + signStep 3 b₂ + signStep 3 b₁)) ↔
      ((x = 1 ∧ b₂ = false) ∨ (x = 2 ∧ b₂ = true)) := by revert x b₂ b₁; decide

/-- Pointwise commutator `(C f)(v) = (2N - 3 d(v)) f(v) - (A_0 f)(v)` on `(ZMod 3)^N`. -/
theorem commOp_apply_c3 (N : ℕ) (f : (Fin N → ZMod 3) → ℂ) (v : Fin N → ZMod 3) :
    commOp 3 N f v = (((2 * (N : ℤ) - 3 * (pathDist 3 N v : ℤ) : ℤ) : ℂ) * f v) -
      neutralAdjOp 3 N f v := by
  rw [commOp_apply_eq_sum_coord (by omega : 3 ≤ 3), neutralAdjOp_apply_c3]
  have hsplit : ∀ k : Fin N, coordComm1D k f v =
      if coordLevel 3 (v k) = 1 then -f v - f (coordReflect k v) else 2 * f v := by
    intro k; rw [coordComm1D_def]; simp_rw [zmod3_comm_first, zmod3_comm_second]
    iterate 6 rw [Fintype.sum_bool]
    have hs1 : signStep 3 true + signStep 3 false = (0 : ZMod 3) := by decide
    have hs2 : signStep 3 false + signStep 3 true = (0 : ZMod 3) := by decide
    rcases zmod3_cases (v k) with hk | hk | hk
    · rw [hk]; simp only [show ¬coordLevel 3 (0 : ZMod 3) = 1 by decide,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        and_true, and_false, or_self, ↓reduceIte, hs1, hs2, Pi.single_zero, add_zero]; ring
    · rw [add_single_eq_coordReflect v k (signStep 3 false + signStep 3 false)
        (by rw [hk]; decide), hk]
      simp only [show coordLevel 3 (1 : ZMod 3) = 1 by decide,
        show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
        Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, and_false, or_false,
        ↓reduceIte, hs2, Pi.single_zero, add_zero]; ring
    · rw [add_single_eq_coordReflect v k (signStep 3 true + signStep 3 true)
        (by rw [hk]; decide), hk]
      simp only [show coordLevel 3 (2 : ZMod 3) = 1 by decide,
        show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
        Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, and_false, false_or,
        ↓reduceIte, hs1, Pi.single_zero, add_zero]; ring
  simp_rw [hsplit]
  let S1 : Finset (Fin N) := Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1
  let S0 : Finset (Fin N) := Finset.univ.filter fun k ↦ ¬coordLevel 3 (v k) = 1
  have hdisj : Disjoint S1 S0 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S1 ∪ S0 = Finset.univ := by
    ext k; simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact em _
  have hc1 : S1.card = pathDist 3 N v := (pathDist_eq_card_nonzero N v).symm
  have hc0 : S0.card = N - pathDist 3 N v := by
    have hsumc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hc1] at hsumc; omega
  calc (∑ k : Fin N, if coordLevel 3 (v k) = 1 then -f v - f (coordReflect k v) else 2 * f v)
      = (∑ k ∈ S1, (-f v - f (coordReflect k v))) + ∑ _k ∈ S0, 2 * f v := by
        rw [← hunion, Finset.sum_union hdisj]; congr 1
        · exact Finset.sum_congr rfl fun k hk ↦
            ite_eq_left_iff.mpr fun hn ↦ (hn (Finset.mem_filter.mp hk).2).elim
        · exact Finset.sum_congr rfl fun k hk ↦
            ite_eq_right_iff.mpr fun hc ↦ ((Finset.mem_filter.mp hk).2 hc).elim
    _ = (((2 * (N : ℤ) - 3 * (pathDist 3 N v : ℤ) : ℤ) : ℂ) * f v) -
          ∑ k ∈ S1, f (coordReflect k v) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const,
          nsmul_eq_mul, hc1, hc0]; push_cast [pathDist_le_dim N v]; ring

/-- On functions `f` supported in `Σ_r` on `(ZMod 3)^N`, `C f = (2N - 3r) f - A_0 f`. -/
theorem commOp_eq_of_supportedOn {N r : ℕ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r)) :
    commOp 3 N f = (((2 * (N : ℤ) - 3 * (r : ℤ) : ℤ) : ℂ) • f) - neutralAdjOp 3 N f := by
  have hfsupp := mem_supportedOn_iff.mp hf
  ext v; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, commOp_apply_c3]
  by_cases hv : pathDist 3 N v = r; · rw [hv]
  rw [hfsupp v (by simpa [mem_distLevelSet_iff] using hv), mul_zero, mul_zero]

/-- On functions `f` supported in `Σ_r`, `C + A_0` acts diagonally as `2N - 3r`. -/
theorem commOp_add_neutralAdjOp_eq_of_supportedOn {N r : ℕ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r)) :
    (commOp 3 N + neutralAdjOp 3 N) f = (((2 * (N : ℤ) - 3 * (r : ℤ) : ℤ) : ℂ) • f) := by
  rw [LinearMap.add_apply, commOp_eq_of_supportedOn hf, sub_add_cancel]

/-! ### 4. Reflection-Parity Eigenvectors, Spectrum of `A_0`, and Hadamard Vectors -/

/-- If `f` is supported in `Σ_r` on `(ZMod 3)^N` and at every `v ∈ Σ_r` is `k`-symmetric in `s`
level-one coordinates and `k`-antisymmetric in the remaining `r - s` level-one coordinates,
then `A_0 f = (2s - r) f`. -/
theorem neutralAdjOp_eigen_of_reflectSymm {N r s : ℕ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r))
    (hsym : ∀ v ∈ distLevelSet 3 N r,
      ∃ S ⊆ (Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1), S.card = s ∧
        (∀ k ∈ S, f (coordReflect k v) = f v) ∧
        (∀ k ∈ (Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1) \ S,
          f (coordReflect k v) = -f v)) :
    neutralAdjOp 3 N f = (((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) • f) := by
  have hfsupp := mem_supportedOn_iff.mp hf
  ext v; rw [Pi.smul_apply, smul_eq_mul, neutralAdjOp_apply_c3]
  by_cases hv : v ∈ distLevelSet 3 N r
  · obtain ⟨S, hSsub, hScard, hSpos, hSneg⟩ := hsym v hv
    let L1 : Finset (Fin N) := Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1
    have hL1card : L1.card = r := by simpa [L1, pathDist_eq_card_nonzero] using hv
    have hsle : s ≤ r := by rw [← hScard, ← hL1card]; exact Finset.card_le_card hSsub
    have hdisj : Disjoint S (L1 \ S) :=
      Finset.disjoint_left.mpr fun _ hk1 hk2 ↦ (Finset.mem_sdiff.mp hk2).2 hk1
    rw [← Finset.union_sdiff_of_subset hSsub, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun k hk ↦ hSpos k hk, Finset.sum_congr rfl fun k hk ↦ hSneg k hk,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hSsub, hL1card, hScard]; push_cast [hsle]; ring
  · rw [Finset.sum_eq_zero fun k _ ↦ hfsupp _ (by simpa [mem_distLevelSet_iff] using hv),
      hfsupp v hv, mul_zero]

private theorem eigen_prod_preserve {α V : Type*} [AddCommGroup V] [Module ℂ V]
    {T X : V →ₗ[ℂ] V} (hcomm : T ∘ₗ X = X ∘ₗ T) {ε : ℂ} (g : α → ℂ) :
    ∀ (l : List α) {h : V}, T h = ε • h →
      T (((l.map fun a ↦ X - g a • LinearMap.id).prod : V →ₗ[ℂ] V) h) =
        ε • (((l.map fun a ↦ X - g a • LinearMap.id).prod : V →ₗ[ℂ] V) h)
  | [], _, hh => by simpa [one_apply_eq_self] using hh
  | a :: l, h, hh => by
    have ih := eigen_prod_preserve hcomm g l hh
    set u := ((l.map fun b ↦ X - g b • LinearMap.id).prod : V →ₗ[ℂ] V) h
    have hTX : T (X u) = X (T u) := LinearMap.congr_fun hcomm u
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [map_sub, hTX, map_smul, ih, map_smul, smul_sub, smul_comm]

private theorem comm_prod_shift {α V : Type*} [AddCommGroup V] [Module ℂ V]
    {T X : V →ₗ[ℂ] V} (hcomm : T ∘ₗ X = X ∘ₗ T) {ε : ℂ} (g : α → ℂ) :
    ∀ (l : List α) {h : V}, T h = ε • h →
      (((l.map fun a ↦ (T + X) - g a • LinearMap.id).prod : V →ₗ[ℂ] V) h) =
        (((l.map fun a ↦ X - (g a - ε) • LinearMap.id).prod : V →ₗ[ℂ] V) h)
  | [], _, _ => by simp [one_apply_eq_self]
  | a :: l, h, hh => by
    have ih := comm_prod_shift hcomm g l hh
    have hTu := eigen_prod_preserve hcomm (fun b ↦ g b - ε) l hh
    set u := ((l.map fun b ↦ X - (g b - ε) • LinearMap.id).prod : V →ₗ[ℂ] V) h
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [ih, hTu, sub_smul, sub_sub_eq_add_sub, add_comm (ε • u) (X u)]

private theorem sum_reflectOp_annihilatingPoly {N : ℕ} (S : Finset (Fin N)) :
    (((List.range (S.card + 1)).map fun (s : ℕ) ↦
      (∑ k ∈ S, reflectOp 3 N k) -
        (((2 * (s : ℤ) - (S.card : ℤ) : ℤ) : ℂ) • LinearMap.id)).prod : EndC3 N) = 0 := by
  induction S using Finset.induction_on with
  | empty => refine LinearMap.ext fun f ↦ funext fun v ↦ ?_; simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    set r := S.card; set T := reflectOp 3 N a; set X := ∑ k ∈ S, reflectOp 3 N k
    have hcomm : T ∘ₗ X = X ∘ₗ T := LinearMap.ext fun f ↦ funext fun v ↦ by
      simp only [T, X, LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_apply,
        reflectOp_apply, coordReflect_comm]
    have hTT : ∀ f, T (T f) = f := LinearMap.congr_fun (reflectOp_comp_self 3 N a)
    refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
    set P : EndC3 N := ((List.range (r + 1 + 1)).map fun (s : ℕ) ↦
      (T + X) - (((2 * (s : ℤ) - ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) • LinearMap.id)).prod
    let hpos := f + T f; let hneg := f - T f
    have hTpos : T hpos = (1 : ℂ) • hpos := by simp [hpos, map_add, hTT, add_comm]
    have hTneg : T hneg = (-1 : ℂ) • hneg := by simp [hneg, map_sub, hTT, neg_sub]
    have hPpos : P hpos = 0 := by
      rw [show P hpos = _ from comm_prod_shift hcomm _ (List.range (r + 1 + 1)) hTpos,
        List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons, mul_apply_eq_comp]
      have htail : (List.map ((fun s : ℕ ↦ X -
            ((((2 * (s : ℤ) - ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) - 1) • LinearMap.id)) ∘ (· + 1))
          (List.range (r + 1))) = ((List.range (r + 1)).map fun s : ℕ ↦
            X - (((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) • LinearMap.id)) :=
        List.map_congr_left fun s _ ↦ by
          simp only [Function.comp_apply, show (((2 * ((s + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) : ℤ) :
            ℂ) - 1) = ((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) by push_cast; ring]
      rw [htail, ih, LinearMap.zero_apply, map_zero]
    have hPneg : P hneg = 0 := by
      rw [show P hneg = _ from comm_prod_shift hcomm _ (List.range (r + 1 + 1)) hTneg,
        List.range_succ, List.map_append, List.prod_append, mul_apply_eq_comp]
      have hinit : ((List.range (r + 1)).map fun s : ℕ ↦
            X - ((((2 * (s : ℤ) - ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) - (-1)) • LinearMap.id)) =
          ((List.range (r + 1)).map fun s : ℕ ↦
            X - (((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) • LinearMap.id)) :=
        List.map_congr_left fun s _ ↦ by
          rw [show (((2 * (s : ℤ) - ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) - (-1)) =
            ((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) by push_cast; ring]
      rw [hinit, ih, LinearMap.zero_apply]
    have hf_decomp : f = (2⁻¹ : ℂ) • (hpos + hneg) := by
      ext w; simp only [hpos, hneg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    change P f v = 0; rw [hf_decomp, map_smul, map_add, hPpos, hPneg, add_zero, smul_zero]; rfl

private theorem neutralAdjOp_prod_eq_sum_reflectOp_prod {α : Type*} {N : ℕ}
    (S : Finset (Fin N)) (g : α → ℂ) :
    ∀ (l : List α) (f : (Fin N → ZMod 3) → ℂ) {v : Fin N → ZMod 3},
      (Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1) = S →
      (((l.map fun a ↦ neutralAdjOp 3 N - g a • LinearMap.id).prod : EndC3 N) f) v =
        (((l.map fun a ↦ (∑ k ∈ S, reflectOp 3 N k) - g a • LinearMap.id).prod : EndC3 N) f) v
  | [], _, _, _ => by simp [one_apply_eq_self]
  | a :: l, f, v, hvS => by
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply]
    rw [neutralAdjOp_apply_c3, hvS, LinearMap.sum_apply, Finset.sum_apply,
      neutralAdjOp_prod_eq_sum_reflectOp_prod S g l f hvS]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [reflectOp_apply,
        neutralAdjOp_prod_eq_sum_reflectOp_prod S g l f ((filter_coordReflect_eq k v).trans hvS)]

private theorem neutralAdjOp_prod_maps_supportedOn {α : Type*} {N r : ℕ} (g : α → ℂ) :
    ∀ (l : List α) {f : (Fin N → ZMod 3) → ℂ},
      f ∈ supportedOn (distLevelSet 3 N r) →
      (((l.map fun a ↦ neutralAdjOp 3 N - g a • LinearMap.id).prod : EndC3 N) f) ∈
        supportedOn (distLevelSet 3 N r)
  | [], _, hf => by simpa [one_apply_eq_self] using hf
  | a :: l, _, hf => by
    have ih := neutralAdjOp_prod_maps_supportedOn g l hf
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    exact Submodule.sub_mem _ (neutralAdjOp_maps_distLevelSet ih) (Submodule.smul_mem _ _ ih)

/-- On functions `f` supported in `Σ_r` on `(ZMod 3)^N`, `A_0` satisfies the annihilating
polynomial identity `∏_{s=0}^r (A_0 - (2s - r) I) f = 0`. -/
theorem neutralAdjOp_annihilatingPoly_of_supportedOn {N r : ℕ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r)) :
    (((List.range (r + 1)).map fun (s : ℕ) ↦
        neutralAdjOp 3 N - (((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) • LinearMap.id)).prod :
      ((Fin N → ZMod 3) → ℂ) →ₗ[ℂ] ((Fin N → ZMod 3) → ℂ)) f = 0 := by
  have hsupp := mem_supportedOn_iff.mp <| neutralAdjOp_prod_maps_supportedOn
    (fun s : ℕ ↦ ((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ)) (List.range (r + 1)) hf
  ext v; by_cases hv : v ∈ distLevelSet 3 N r
  · let S : Finset (Fin N) := Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1
    have hScard : S.card = r := by simpa [S, pathDist_eq_card_nonzero] using hv
    rw [neutralAdjOp_prod_eq_sum_reflectOp_prod S _ (List.range (r + 1)) f rfl]
    simp_rw [← hScard]; rw [sum_reflectOp_annihilatingPoly S, LinearMap.zero_apply, Pi.zero_apply]
  · exact hsupp v hv

private theorem prod_sub_smul_apply_of_eigen {α V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : V →ₗ[ℂ] V} {lam : ℂ} {f : V} (heig : A f = lam • f) (g : α → ℂ) :
    ∀ l : List α, (((l.map fun a ↦ A - g a • LinearMap.id).prod : V →ₗ[ℂ] V) f) =
      ((l.map fun a ↦ lam - g a).prod : ℂ) • f
  | [] => by simp [one_apply_eq_self]
  | a :: l => by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, prod_sub_smul_apply_of_eigen heig g l,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, heig, ← sub_smul,
      smul_smul, List.map_cons, List.prod_cons, mul_comm]

/-- Every `A_0`-eigenvalue `λ` of a nonzero function supported in `Σ_r` on `(ZMod 3)^N` has the
form `2s - r` for some `0 ≤ s ≤ r`. -/
theorem exists_eigenvalue_eq_two_mul_sub {N r : ℕ} {lam : ℂ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r)) (hne : f ≠ 0)
    (heig : neutralAdjOp 3 N f = lam • f) :
    ∃ s ≤ r, lam = ((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) := by
  have hann := neutralAdjOp_annihilatingPoly_of_supportedOn hf
  rw [prod_sub_smul_apply_of_eigen heig _ (List.range (r + 1)), smul_eq_zero] at hann
  rcases hann with hprod | hf0
  · obtain ⟨s, hslt, hz0⟩ := by
      simpa only [List.mem_map, List.mem_range] using List.prod_eq_zero_iff.mp hprod
    exact ⟨s, Nat.lt_succ_iff.mp hslt, sub_eq_zero.mp hz0⟩
  · exact (hne hf0).elim

private def zmod3SignInt (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

private lemma zmod3SignInt_neg (x : ZMod 3) : zmod3SignInt (-x) = -zmod3SignInt x := by
  revert x; decide

/-- Every value `2s - r` with `0 ≤ s ≤ r ≤ N` is realized as an `A_0`-eigenvalue by a nonzero
Hadamard–Walsh vector supported in `Σ_r`. -/
theorem exists_eigenvector_two_mul_sub {N r s : ℕ} (hr : r ≤ N) (hs : s ≤ r) :
    ∃ f ∈ supportedOn (distLevelSet 3 N r), f ≠ 0 ∧
      neutralAdjOp 3 N f = (((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) • f) := by
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
    (by simpa using hr : r ≤ (Finset.univ : Finset (Fin N)).card)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hScard.symm ▸ hs)
  let f : (Fin N → ZMod 3) → ℂ := fun v ↦
    if (Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1) = S then
      ∏ k ∈ S \ T, (zmod3SignInt (v k) : ℂ) else 0
  have hsupp : f ∈ supportedOn (distLevelSet 3 N r) :=
    mem_supportedOn_iff.mpr fun v hv ↦ ite_eq_right_iff.mpr fun hvS ↦
      (hv (by rw [mem_distLevelSet_iff, pathDist_eq_card_nonzero, hvS, hScard])).elim
  refine ⟨f, hsupp, fun h0 ↦ ?_, neutralAdjOp_eigen_of_reflectSymm hsupp fun v hv ↦ ?_⟩
  · let v0 : Fin N → ZMod 3 := fun k ↦ if k ∈ S then 1 else 0
    have hv0S : (Finset.univ.filter fun k ↦ coordLevel 3 (v0 k) = 1) = S := by
      ext k; by_cases hk : k ∈ S <;> simp [v0, hk, show coordLevel 3 (1 : ZMod 3) = 1 by decide]
    have hval := congrFun h0 v0; dsimp only [f] at hval
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hv0S).elim, Pi.zero_apply,
      Finset.prod_eq_one fun k hk ↦ by
        simp [v0, (Finset.mem_sdiff.mp hk).1, show zmod3SignInt 1 = 1 by decide]] at hval
    exact one_ne_zero hval
  · by_cases hvS : (Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1) = S
    · refine ⟨T, hvS ▸ hTS, hTcard, fun k hkT ↦ ?_, fun k hkdiff ↦ ?_⟩
      · dsimp only [f]; rw [filter_coordReflect_eq,
          ite_eq_left_iff.mpr fun hn ↦ (hn hvS).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hvS).elim]
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [coordReflect_apply_ne (fun heq : j = k ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hkT))]
      · rw [hvS] at hkdiff; dsimp only [f]
        rw [filter_coordReflect_eq,
          ite_eq_left_iff.mpr fun hn ↦ (hn hvS).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hvS).elim,
          ← Finset.mul_prod_erase _ _ hkdiff, ← Finset.mul_prod_erase _ _ hkdiff,
          coordReflect_apply_same, zmod3SignInt_neg, Int.cast_neg, neg_mul]
        congr 2; exact Finset.prod_congr rfl fun j hj ↦ by
          rw [coordReflect_apply_ne (Finset.ne_of_mem_erase hj)]
    · have hcard : (Finset.univ.filter fun k ↦ coordLevel 3 (v k) = 1).card = r := by
        simpa [pathDist_eq_card_nonzero] using hv
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hs)
      exact ⟨U, hUsub, hUcard, fun k _ ↦ by simp [f, filter_coordReflect_eq, hvS],
        fun k _ ↦ by simp [f, filter_coordReflect_eq, hvS]⟩

/-! ### 5. Raising of `A_0`-Eigenvectors by `A_+` -/

/-- Operator commutation relation `A_0 ∘ A_+ = A_+ ∘ A_0 + A_+` on `(ZMod 3)^N`. -/
theorem neutralAdjOp_comp_outerAdjOp (N : ℕ) :
    neutralAdjOp 3 N ∘ₗ outerAdjOp 3 N =
      outerAdjOp 3 N ∘ₗ neutralAdjOp 3 N + outerAdjOp 3 N := by
  refine LinearMap.ext fun f ↦ funext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply,
    neutralAdjOp_apply_c3, outerAdjOp_apply_c3]
  simp_rw [filter_coordReflect_eq]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  let S : Finset (Fin N) := Finset.univ.filter fun k ↦ coordLevel 3 (w k) = 1
  rw [← Finset.add_sum_erase S _ hν, add_comm (f (Function.update (coordReflect ν w) ν 0))]
  congr 1
  · calc ∑ μ ∈ S.erase ν, f (Function.update (coordReflect μ w) ν 0)
        = ∑ μ ∈ S.erase ν, f (coordReflect μ (Function.update w ν 0)) :=
          Finset.sum_congr rfl fun μ hμ ↦ congrArg f <| funext fun j ↦ by
            have hμν : μ ≠ ν := Finset.ne_of_mem_erase hμ
            by_cases hjν : j = ν; · subst hjν; simp [hμν.symm]
            by_cases hjμ : j = μ <;> [subst hjμ; skip] <;> simp [*]
      _ = ∑ μ ∈ Finset.univ.filter (fun k ↦ coordLevel 3 (Function.update w ν 0 k) = 1),
            f (coordReflect μ (Function.update w ν 0)) := by
          congr 1; ext μ; by_cases hμν : μ = ν <;> [subst hμν; skip] <;>
            simp [S, coordLevel_zero, *]
  · congr 1; ext j; by_cases hjν : j = ν <;> [subst hjν; skip] <;> simp [*]

/-- If `f` is a `λ`-eigenvector of `A_0` on `(ZMod 3)^N`, then `A_+ f` is a `(λ + 1)`-eigenvector
of `A_0`. -/
theorem neutralAdjOp_outerAdjOp_eigen {N : ℕ} {lam : ℂ} {f : (Fin N → ZMod 3) → ℂ}
    (heig : neutralAdjOp 3 N f = lam • f) :
    neutralAdjOp 3 N (outerAdjOp 3 N f) = (lam + 1) • outerAdjOp 3 N f := by
  have h := LinearMap.congr_fun (neutralAdjOp_comp_outerAdjOp N) f
  simp only [LinearMap.comp_apply, LinearMap.add_apply, heig, map_smul] at h
  rw [h, add_smul, one_smul]

/-- If `f` is supported in `Σ_r` on `(ZMod 3)^N` and `A_0 f = λ f`, then `A_+ f` is supported in
`Σ_{r+1}` and satisfies `A_0 (A_+ f) = (λ + 1) A_+ f`. -/
theorem neutralAdjOp_outerAdjOp_supportedOn {N r : ℕ} {lam : ℂ} {f : (Fin N → ZMod 3) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 3 N r)) (heig : neutralAdjOp 3 N f = lam • f) :
    outerAdjOp 3 N f ∈ supportedOn (distLevelSet 3 N (r + 1)) ∧
      neutralAdjOp 3 N (outerAdjOp 3 N f) = (lam + 1) • outerAdjOp 3 N f :=
  ⟨outerAdjOp_maps_distLevelSet hf, neutralAdjOp_outerAdjOp_eigen heig⟩

end Papers.arxiv_2012_11752.C3
