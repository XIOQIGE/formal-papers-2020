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
# Adjacency-Invariant Spaces on $\mathcal{C}_4^N$ (Section 4)

This module formalizes Section 4 of Hogan–Lakey (`arXiv:2012.11752`) on the $N$-fold Cartesian
product of $4$-cycles $\mathcal{C}_4^N$:

1. **Level decomposition and vanishing of $A_0$ (lines 332–333, 391)**:
   Coordinate levels lie in $\{0, 1, 2\}$ (`coordLevel_le_two`), path distance satisfies
   $d(v) \le 2N$ (`pathDist_le_two_mul_dim`), distance level sets decompose as
   $\Sigma_r = \bigcup_{p + 2q = r} \Sigma_{p,q}$ (`mem_distLevelSet_iff_exists_twoLevelSet`,
   `distLevelSet_eq_biUnion_twoLevelSet`, `distLevelSet_five_eq`), and $A_0 = 0$
   (`neutralAdjOp_eq_zero`), giving $A = A_+ + A_-$ (`adjOp_eq_outer_add_inner`).
2. **Theorem 7 (, lines 336–371)**:
   Level-one two-step terms $f(v) + f(\tilde{v}_k)$ cancel between $A_- A_+$ and $A_+ A_-$, while
   level-zero and level-two coordinates contribute $2 f(v)$ and $-2 f(v)$ (`coordComm1D_eq_c4`),
   giving $(C f)(v) = 2(N - d(v)) f(v)$ (`commOp_apply_c4`) and $C f = 2(N - r) f$ on $\Sigma_r$
   (`commOp_eq_of_supportedOn`).
3. **Lemma 8 (lines 374–385)**:
   If $f$ is supported in $\Sigma_{p,q}$ and $A_- f = 0$, then
   $A_- (A_+^{k+1} f) = m(p + 2q, k) A_+^k f$ (`innerAdjOp_outerAdjOp_pow`), with multiplier
   recurrence `outerMultiplier` and closed form `outerMultiplier_eq`.
4. **Theorem 9 (, lines 387–401)**:
   With upper sum bound $2N - (p + 2q)$ (`outerAdjOp_pow_eq_zero_of_lt`), both the cyclic family
   `cyclicSet N p q` and its span `invariantSpace N p q` over `baseSpace N p q`
   ($\mathcal{W}_{p,q,0}$) are $A$-invariant (`adjOp_mem_cyclicSet`, `adjOp_mem_invariantSpace`),
   and $A$ acts via the tridiagonal matrix `levelMatrix N p q`
   (`adjOp_linearCombination_eq_levelMatrix`).

## Main declarations

- `Papers.arxiv_2012_11752.C4.coordLevel_le_two`, `pathDist_le_two_mul_dim`,
  `pathDist_eq_p_add_two_q`, `mem_distLevelSet_iff_exists_twoLevelSet`,
  `distLevelSet_eq_biUnion_twoLevelSet`, `distLevelSet_five_eq`,
  `neutralAdjOp_eq_zero`, `adjOp_eq_outer_add_inner`.
- `Papers.arxiv_2012_11752.C4.coordComm1D_eq_c4`, `commOp_apply_c4`,
  `commOp_eq_of_supportedOn`.
- `Papers.arxiv_2012_11752.C4.outerMultiplier`, `outerMultiplier_zero`,
  `outerMultiplier_succ`, `outerMultiplier_eq`, `innerAdjOp_outerAdjOp_pow`.
- `Papers.arxiv_2012_11752.C4.baseSpace`, `mem_baseSpace_iff`,
  `outerAdjOp_pow_eq_zero_of_lt`, `levelMatrix`, `adjOp_linearCombination_eq_levelMatrix`,
  `cyclicSet`, `adjOp_mem_cyclicSet`, `invariantSpace`, `adjOp_mem_invariantSpace`.

## Source correspondence

All references are to `hl_jfaa_2020.tex` (`arXiv:2012.11752`),
Section 4 (lines 330–402):
- Lines 332–333, 391: `coordLevel_le_two`, `pathDist_le_two_mul_dim`, `pathDist_eq_p_add_two_q`,
  `mem_distLevelSet_iff_exists_twoLevelSet`, `distLevelSet_eq_biUnion_twoLevelSet`,
  `distLevelSet_five_eq`, `neutralAdjOp_eq_zero`, `adjOp_eq_outer_add_inner`.
- Theorem 7 (, lines 336–371): `coordComm1D_eq_c4`, `commOp_apply_c4`,
  `commOp_eq_of_supportedOn`.
- Lemma 8 (lines 374–385): `outerMultiplier`, `outerMultiplier_zero`, `outerMultiplier_succ`,
  `outerMultiplier_eq`, `innerAdjOp_outerAdjOp_pow`.
- Theorem 9 (, lines 387–401): `baseSpace`, `mem_baseSpace_iff`,
  `outerAdjOp_pow_eq_zero_of_lt`, `levelMatrix`, `adjOp_linearCombination_eq_levelMatrix`,
  `cyclicSet`, `adjOp_mem_cyclicSet`, `invariantSpace`, `adjOp_mem_invariantSpace`.

## Formalization Notes

1. In Lemma 8 (line 374), the statement prints $(A_- A_+^{k+1} f)(v) = m(r, k) f(v)$, omitting the
   factor $A_+^k$, whereas its proof (lines 380–382) derives and Theorem 9 (lines 393–394) applies
   $A_- A_+^{k+1} f = m(r, k) A_+^k f$ (`innerAdjOp_outerAdjOp_pow`).
2. In Theorem 9 (, lines 387–401), the upper sum index is
   written as $N - r$ (and level-matrix size $N + 1 - r$) rather than $2N - r$ ($2N + 1 - r$),
   truncating nonzero powers $A_+^k f$ when $N - r < k \le 2N - r$. Using $2N - (p + 2q)$ restores
   $A$-invariance; see `README.md#formalization-notes` and
   `Papers/arxiv_2012_11752/Errata.lean`.
-/

public section

namespace Papers.arxiv_2012_11752.C4

open Finset

/-! ### 1. Coordinate Levels, Two-Level Strata, and Partial Adjacencies on `C_4^N` -/

private theorem zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

private theorem coordLevel4_one : coordLevel 4 (1 : ZMod 4) = 1 := by decide
private theorem coordLevel4_two : coordLevel 4 (2 : ZMod 4) = 2 := by decide
private theorem coordLevel4_three : coordLevel 4 (3 : ZMod 4) = 1 := by decide

/-- Every coordinate in `ZMod 4` has cyclic level at most `2`. -/
theorem coordLevel_le_two (x : ZMod 4) : coordLevel 4 x ≤ 2 := by
  revert x; decide

/-- Every vertex in `C_4^N` has path distance at most `2 * N` from the origin. -/
theorem pathDist_le_two_mul_dim (N : ℕ) (v : Fin N → ZMod 4) : pathDist 4 N v ≤ 2 * N := by
  calc pathDist 4 N v = ∑ k : Fin N, coordLevel 4 (v k) := pathDist_def 4 N v
    _ ≤ ∑ _k : Fin N, 2 := Finset.sum_le_sum fun k _ ↦ coordLevel_le_two (v k)
    _ = 2 * N := by simp [mul_comm]

/-- On `C_4^N`, the path distance `d(v)` equals `p + 2q`, where `p` and `q` count the level-one
and level-two coordinates of `v`. -/
theorem pathDist_eq_p_add_two_q (N : ℕ) (v : Fin N → ZMod 4) :
    pathDist 4 N v =
      (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 1).card +
      2 * (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 2).card := by
  rw [pathDist_def, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases zmod4_cases (v k) with hk | hk | hk | hk <;> rw [hk] <;> decide

/-- The counts of level-zero, level-one, and level-two coordinates of `v` in `C_4^N` sum to `N`. -/
theorem card_coordLevel_zero_add (N : ℕ) (v : Fin N → ZMod 4) :
    (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 0).card +
    (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 1).card +
    (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 2).card = N := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∀ k : Fin N,
      ((if coordLevel 4 (v k) = 0 then 1 else 0) +
       (if coordLevel 4 (v k) = 1 then 1 else 0) +
       (if coordLevel 4 (v k) = 2 then 1 else 0)) = 1 := fun k ↦ by
    rcases zmod4_cases (v k) with hk | hk | hk | hk <;> rw [hk] <;> decide
  simp [h1]

/-- Decomposition of the distance level set `Σ_r` on `C_4^N` into two-level strata `Σ_{p,q}`
with `p + 2q = r`. -/
theorem mem_distLevelSet_iff_exists_twoLevelSet (N r : ℕ) (v : Fin N → ZMod 4) :
    v ∈ distLevelSet 4 N r ↔ ∃ p q, p + 2 * q = r ∧ v ∈ twoLevelSet 4 N p q := by
  constructor
  · intro hv
    rw [mem_distLevelSet_iff] at hv
    refine ⟨(Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 1).card,
      (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 2).card, ?_, ?_⟩
    · rw [← pathDist_eq_p_add_two_q, hv]
    · rw [mem_twoLevelSet_iff]; exact ⟨rfl, rfl⟩
  · rintro ⟨p, q, hpq, hv⟩
    rw [mem_twoLevelSet_iff] at hv
    rw [mem_distLevelSet_iff, pathDist_eq_p_add_two_q, hv.1, hv.2, hpq]

/-- Set-level identity `Σ_r = ⋃_{p + 2q = r} Σ_{p,q}` on `C_4^N`. -/
theorem distLevelSet_eq_biUnion_twoLevelSet (N r : ℕ) :
    distLevelSet 4 N r = ⋃ p, ⋃ (q : ℕ) (_ : p + 2 * q = r), twoLevelSet 4 N p q := by
  ext v
  rw [mem_distLevelSet_iff_exists_twoLevelSet]
  simp only [Set.mem_iUnion, exists_prop]

/-- Explicit decomposition `Σ_5 = Σ_{5,0} ∪ Σ_{3,1} ∪ Σ_{1,2}` on `C_4^N`. -/
theorem distLevelSet_five_eq (N : ℕ) :
    distLevelSet 4 N 5 =
      twoLevelSet 4 N 5 0 ∪ twoLevelSet 4 N 3 1 ∪ twoLevelSet 4 N 1 2 := by
  ext v
  rw [mem_distLevelSet_iff_exists_twoLevelSet]
  simp only [Set.mem_union]
  constructor
  · rintro ⟨p, q, hpq, hv⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (p = 5 ∧ q = 0) ∨ (p = 3 ∧ q = 1) ∨ (p = 1 ∧ q = 2) := by omega
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv
  · rintro ((hv | hv) | hv)
    · exact ⟨5, 0, rfl, hv⟩
    · exact ⟨3, 1, rfl, hv⟩
    · exact ⟨1, 2, rfl, hv⟩

/-- Any vertex function supported in `Σ_{p,q}` is supported in `Σ_r` for `r = p + 2q`. -/
theorem supportedOn_twoLevelSet_le_distLevelSet {N p q r : ℕ} (hr : p + 2 * q = r) :
    supportedOn (twoLevelSet 4 N p q) ≤ supportedOn (distLevelSet 4 N r) := by
  intro f hf
  rw [mem_supportedOn_iff] at hf ⊢
  intro v hv
  exact hf v fun hv2 ↦ hv ((mem_distLevelSet_iff_exists_twoLevelSet N r v).mpr ⟨p, q, hr, hv2⟩)

/-- There are no neutral adjacencies on `C_4^N`, so `A_0 = 0`. -/
theorem neutralAdjOp_eq_zero (N : ℕ) : neutralAdjOp 4 N = 0 := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  rw [neutralAdjOp_apply_coords (by omega : 3 ≤ 4), LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  have hne : coordLevel 4 (v k + signStep 4 b) ≠ coordLevel 4 (v k) := by
    rcases zmod4_cases (v k) with hk | hk | hk | hk <;> rw [hk] <;> cases b <;> decide
  exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim

/-- On `C_4^N`, the adjacency operator decomposes as `A = A_+ + A_-`. -/
theorem adjOp_eq_outer_add_inner (N : ℕ) :
    adjOp 4 N = outerAdjOp 4 N + innerAdjOp 4 N := by
  rw [adjOp_eq_sum, neutralAdjOp_eq_zero, add_zero]

/-! ### 2. Coordinatewise Commutator Cancellation and Commutator Multiplier -/

private theorem sum_bool_pair {α : Type*} [AddCommMonoid α] (F : Bool → Bool → α) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, F b₁ b₂) =
      F true true + F true false + (F false true + F false false) := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]

private theorem ite_true_of_decide {P : Prop} [Decidable P] (h : decide P = true) (a : ℂ) :
    (if P then a else 0) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd (of_decide_eq_true h) hn

private theorem ite_false_of_decide {P : Prop} [Decidable P] (h : decide P = false) (a : ℂ) :
    (if P then a else 0) = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ by simp [hp] at h

private theorem signStep4_tt : signStep 4 true + signStep 4 true = (2 : ZMod 4) := by decide
private theorem signStep4_tf : signStep 4 true + signStep 4 false = (0 : ZMod 4) := by decide
private theorem signStep4_ft : signStep 4 false + signStep 4 true = (0 : ZMod 4) := by decide
private theorem signStep4_ff : signStep 4 false + signStep 4 false = (2 : ZMod 4) := by decide

private theorem oneDimOuterInner_eq (x : ZMod 4) (g : ZMod 4 → ℂ) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
      if coordLevel 4 x < coordLevel 4 (x + signStep 4 b₁) ∧
         coordLevel 4 (x + signStep 4 b₁ + signStep 4 b₂) <
           coordLevel 4 (x + signStep 4 b₁) then
        g (signStep 4 b₁ + signStep 4 b₂)
      else 0) =
      if coordLevel 4 x = 0 then 2 * g 0
      else if coordLevel 4 x = 1 then g 0 + g 2
      else 0 := by
  rw [sum_bool_pair]
  rcases zmod4_cases x with rfl | rfl | rfl | rfl
  · rw [ite_false_of_decide (by decide), ite_true_of_decide (by decide),
      ite_true_of_decide (by decide), ite_false_of_decide (by decide), signStep4_tf, signStep4_ft]
    simp only [coordLevel_zero, ↓reduceIte]; ring
  · rw [ite_true_of_decide (by decide), ite_true_of_decide (by decide),
      ite_false_of_decide (by decide), ite_false_of_decide (by decide), signStep4_tt, signStep4_tf]
    simp only [coordLevel4_one, one_ne_zero, ↓reduceIte]; ring
  · rw [ite_false_of_decide (by decide), ite_false_of_decide (by decide),
      ite_false_of_decide (by decide), ite_false_of_decide (by decide)]
    simp [coordLevel4_two]
  · rw [ite_false_of_decide (by decide), ite_false_of_decide (by decide),
      ite_true_of_decide (by decide), ite_true_of_decide (by decide), signStep4_ft, signStep4_ff]
    simp only [coordLevel4_three, one_ne_zero, ↓reduceIte]; ring

private theorem oneDimInnerOuter_eq (x : ZMod 4) (g : ZMod 4 → ℂ) :
    (∑ b₂ : Bool, ∑ b₁ : Bool,
      if coordLevel 4 (x + signStep 4 b₂) < coordLevel 4 x ∧
         coordLevel 4 (x + signStep 4 b₂) <
           coordLevel 4 (x + signStep 4 b₂ + signStep 4 b₁) then
        g (signStep 4 b₂ + signStep 4 b₁)
      else 0) =
      if coordLevel 4 x = 2 then 2 * g 0
      else if coordLevel 4 x = 1 then g 0 + g 2
      else 0 := by
  rw [sum_bool_pair]
  have h12 : (1 : ℕ) ≠ 2 := by decide
  rcases zmod4_cases x with rfl | rfl | rfl | rfl
  · rw [ite_false_of_decide (by decide), ite_false_of_decide (by decide),
      ite_false_of_decide (by decide), ite_false_of_decide (by decide)]
    simp
  · rw [ite_false_of_decide (by decide), ite_false_of_decide (by decide),
      ite_true_of_decide (by decide), ite_true_of_decide (by decide), signStep4_ft, signStep4_ff]
    simp only [coordLevel4_one, h12, ↓reduceIte]; ring
  · rw [ite_false_of_decide (by decide), ite_true_of_decide (by decide),
      ite_true_of_decide (by decide), ite_false_of_decide (by decide), signStep4_tf, signStep4_ft]
    simp only [coordLevel4_two, ↓reduceIte]; ring
  · rw [ite_true_of_decide (by decide), ite_true_of_decide (by decide),
      ite_false_of_decide (by decide), ite_false_of_decide (by decide), signStep4_tt, signStep4_tf]
    simp only [coordLevel4_three, h12, ↓reduceIte]; ring

/-- On `C_4^N`, the `k`-th coordinate commutator contributes `2 f(v)` at level `0`, `0` at
level `1` (where the `f(v) + f(ṽ_k)` terms cancel between `A_- A_+` and `A_+ A_-`), and
`-2 f(v)` at level `2`. -/
theorem coordComm1D_eq_c4 {N : ℕ} (k : Fin N) (f : (Fin N → ZMod 4) → ℂ)
    (v : Fin N → ZMod 4) :
    coordComm1D k f v =
      if coordLevel 4 (v k) = 0 then 2 * f v
      else if coordLevel 4 (v k) = 2 then -2 * f v
      else 0 := by
  rw [coordComm1D_def]
  have hs1 := oneDimOuterInner_eq (v k) (fun s ↦ f (v + Pi.single k s))
  have hs2 := oneDimInnerOuter_eq (v k) (fun s ↦ f (v + Pi.single k s))
  rw [hs1, hs2]
  have hg0 : f (v + Pi.single k 0) = f v := by simp
  rw [hg0]
  rcases zmod4_cases (v k) with hk | hk | hk | hk <;> rw [hk]
  · simp
  · simp [coordLevel4_one]
  · simp [coordLevel4_two]
  · simp [coordLevel4_three]

/-- Pointwise commutator identity `(C f)(v) = 2 (N - d(v)) f(v)` for arbitrary vertex functions
on `C_4^N`. -/
theorem commOp_apply_c4 {N : ℕ} (f : (Fin N → ZMod 4) → ℂ) (v : Fin N → ZMod 4) :
    commOp 4 N f v = (((2 * ((N : ℤ) - (pathDist 4 N v : ℤ)) : ℤ) : ℂ) * f v) := by
  rw [commOp_apply_eq_sum_coord (by omega : 3 ≤ 4)]
  simp_rw [coordComm1D_eq_c4]
  let z := (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 0).card
  let p := (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 1).card
  let q := (Finset.univ.filter fun k ↦ coordLevel 4 (v k) = 2).card
  have hcard : z + p + q = N := card_coordLevel_zero_add N v
  have hdist : pathDist 4 N v = p + 2 * q := pathDist_eq_p_add_two_q N v
  have hsplit :
      (∑ k : Fin N, if coordLevel 4 (v k) = 0 then (2 : ℂ)
        else if coordLevel 4 (v k) = 2 then -2 else 0) =
      (∑ _k ∈ Finset.univ.filter (fun k ↦ coordLevel 4 (v k) = 0), (2 : ℂ)) +
      (∑ _k ∈ Finset.univ.filter (fun k ↦ coordLevel 4 (v k) = 2), (-2 : ℂ)) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases zmod4_cases (v k) with hk | hk | hk | hk <;> rw [hk]
    · simp
    · simp [coordLevel4_one]
    · simp [coordLevel4_two]
    · simp [coordLevel4_three]
  have hfac : ∀ k : Fin N,
      (if coordLevel 4 (v k) = 0 then 2 * f v
        else if coordLevel 4 (v k) = 2 then -2 * f v else 0) =
      (if coordLevel 4 (v k) = 0 then (2 : ℂ)
        else if coordLevel 4 (v k) = 2 then -2 else 0) * f v := fun _ ↦ by
    split_ifs <;> ring
  simp_rw [hfac, ← Finset.sum_mul, hsplit, Finset.sum_const, nsmul_eq_mul]
  have hzq : (z : ℤ) - (q : ℤ) = (N : ℤ) - (pathDist 4 N v : ℤ) := by omega
  have hzqc : (z : ℂ) - (q : ℂ) = ((N : ℤ) - (pathDist 4 N v : ℤ) : ℂ) := by exact_mod_cast hzq
  have hlin : ((z : ℂ) * 2 + (q : ℂ) * (-2)) * f v = 2 * ((z : ℂ) - (q : ℂ)) * f v := by ring
  rw [hlin, hzqc]
  push_cast
  ring

/-- On functions `f` supported in the distance level set `Σ_r` on `C_4^N`, the commutator
`C = A_- A_+ - A_+ A_-` acts as scalar multiplication by `2(N - r)`. -/
theorem commOp_eq_of_supportedOn {N r : ℕ} {f : (Fin N → ZMod 4) → ℂ}
    (hf : f ∈ supportedOn (distLevelSet 4 N r)) :
    commOp 4 N f = (((2 * ((N : ℤ) - (r : ℤ)) : ℤ) : ℂ) • f) := by
  ext v
  rw [commOp_apply_c4, Pi.smul_apply, smul_eq_mul]
  by_cases hv : pathDist 4 N v = r
  · rw [hv]
  · have hfv0 : f v = 0 :=
      (mem_supportedOn_iff.mp hf) v (by simpa [mem_distLevelSet_iff] using hv)
    rw [hfv0, mul_zero, mul_zero]

/-! ### 3. Iterated Outer Adjacency Powers and Multiplier Recurrence -/

/-- Recursive multiplier `m(r, k)` governing `A_- (A_+^{k+1} f) = m(r, k) A_+^k f` on `C_4^N`. -/
def outerMultiplier (N r : ℕ) : ℕ → ℂ
  | 0 => (2 * ((N : ℤ) - (r : ℤ)) : ℂ)
  | k + 1 => outerMultiplier N r k + (2 * ((N : ℤ) - ((r + (k + 1) : ℕ) : ℤ)) : ℂ)

@[simp]
theorem outerMultiplier_zero (N r : ℕ) :
    outerMultiplier N r 0 = (2 * ((N : ℤ) - (r : ℤ)) : ℂ) := by rfl

@[simp]
theorem outerMultiplier_succ (N r k : ℕ) :
    outerMultiplier N r (k + 1) =
      outerMultiplier N r k + (2 * ((N : ℤ) - ((r + (k + 1) : ℕ) : ℤ)) : ℂ) := by rfl

/-- Closed-form expression `m(r, k) = (k + 1) (2(N - r) - k)` for `outerMultiplier`. -/
theorem outerMultiplier_eq (N r k : ℕ) :
    outerMultiplier N r k = (((k : ℤ) + 1) * (2 * ((N : ℤ) - (r : ℤ)) - (k : ℤ)) : ℂ) := by
  induction k with
  | zero => rw [outerMultiplier_zero]; push_cast; ring
  | succ k ih => rw [outerMultiplier_succ, ih]; push_cast; ring

/-- If `f` is supported in `Σ_{p,q}` on `C_4^N` and `A_- f = 0`, then for every `k : ℕ`,
`A_- (A_+^{k+1} f) = m(p + 2q, k) • A_+^k f`. -/
theorem innerAdjOp_outerAdjOp_pow {N p q : ℕ} {f : (Fin N → ZMod 4) → ℂ}
    (hsupp : f ∈ supportedOn (twoLevelSet 4 N p q))
    (hker : innerAdjOp 4 N f = 0) :
    ∀ k : ℕ, innerAdjOp 4 N ((outerAdjOp 4 N ^ (k + 1)) f) =
      outerMultiplier N (p + 2 * q) k • (outerAdjOp 4 N ^ k) f := by
  let r := p + 2 * q
  have hsuppr : f ∈ supportedOn (distLevelSet 4 N r) :=
    supportedOn_twoLevelSet_le_distLevelSet rfl hsupp
  intro k
  induction k with
  | zero =>
    have hcomm := commOp_eq_of_supportedOn hsuppr
    have hid : innerAdjOp 4 N (outerAdjOp 4 N f) =
        commOp 4 N f + outerAdjOp 4 N (innerAdjOp 4 N f) := by
      ext v; simp [commOp_apply]
    rw [pow_one, pow_zero, one_apply_eq_self, hid, hker, map_zero, add_zero, hcomm,
      outerMultiplier_zero]
    simp [r]
  | succ k ih =>
    have hpow_supp : (outerAdjOp 4 N ^ (k + 1)) f ∈ supportedOn (distLevelSet 4 N (r + (k + 1))) :=
      outerAdjOp_pow_maps_distLevelSet hsuppr
    have hcomm := commOp_eq_of_supportedOn hpow_supp
    have hsplit : innerAdjOp 4 N ((outerAdjOp 4 N ^ (k + 2)) f) =
        commOp 4 N ((outerAdjOp 4 N ^ (k + 1)) f) +
        outerAdjOp 4 N (innerAdjOp 4 N ((outerAdjOp 4 N ^ (k + 1)) f)) := by
      ext v
      have hpow : (outerAdjOp 4 N ^ (k + 2)) f =
          outerAdjOp 4 N ((outerAdjOp 4 N ^ (k + 1)) f) := by rw [pow_succ', mul_apply_eq_comp]
      rw [hpow]; simp [commOp_apply]
    rw [hsplit, hcomm, ih, map_smul,
      show (outerAdjOp 4 N ^ (k + 1)) f = outerAdjOp 4 N ((outerAdjOp 4 N ^ k) f) by
        rw [pow_succ', mul_apply_eq_comp]]
    ext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, outerMultiplier_succ]
    dsimp [r]; push_cast; ring

/-! ### 4. Cyclic Invariant Spaces and Tridiagonal Level Matrix on `C_4^N` -/

/-- The base subspace `W_{p,q,0}` on `C_4^N` consisting of vertex functions supported in `Σ_{p,q}`
that lie in the kernel of `A_-`. -/
def baseSpace (N p q : ℕ) : Submodule ℂ ((Fin N → ZMod 4) → ℂ) where
  carrier := {f | f ∈ supportedOn (twoLevelSet 4 N p q) ∧ innerAdjOp 4 N f = 0}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    exact ⟨add_mem hf1 hg1, by simp [map_add, hf2, hg2]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    exact ⟨Submodule.smul_mem _ c hf1, by simp [map_smul, hf2]⟩

@[simp]
theorem mem_baseSpace_iff {N p q : ℕ} {f : (Fin N → ZMod 4) → ℂ} :
    f ∈ baseSpace N p q ↔
      f ∈ supportedOn (twoLevelSet 4 N p q) ∧ innerAdjOp 4 N f = 0 := by rfl

/-- If `f` is supported in `Σ_{p,q}` on `C_4^N` and `k > 2N - (p + 2q)`, then `A_+^k f = 0`
because the maximum path distance on `C_4^N` is `2N`. -/
theorem outerAdjOp_pow_eq_zero_of_lt {N p q k : ℕ} {f : (Fin N → ZMod 4) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 4 N p q)) (hk : 2 * N - (p + 2 * q) < k) :
    (outerAdjOp 4 N ^ k) f = 0 := by
  have hsuppr : f ∈ supportedOn (distLevelSet 4 N (p + 2 * q)) :=
    supportedOn_twoLevelSet_le_distLevelSet rfl hf
  have hpow := outerAdjOp_pow_maps_distLevelSet (k := k) hsuppr
  rw [mem_supportedOn_iff] at hpow
  ext v
  by_cases hv : pathDist 4 N v = p + 2 * q + k
  · have hle := pathDist_le_two_mul_dim N v
    omega
  · exact hpow v (by simpa [mem_distLevelSet_iff] using hv)

/-- When `p + 2q > 2N`, the two-level stratum `Σ_{p,q}` on `C_4^N` is empty, so every function
supported in `Σ_{p,q}` vanishes identically. -/
theorem eq_zero_of_mem_supportedOn_twoLevelSet_of_gt {N p q : ℕ}
    {f : (Fin N → ZMod 4) → ℂ} (hf : f ∈ supportedOn (twoLevelSet 4 N p q))
    (hgt : 2 * N < p + 2 * q) : f = 0 := by
  rw [mem_supportedOn_iff] at hf
  ext v
  apply hf v
  intro hv2
  rw [mem_twoLevelSet_iff] at hv2
  have hd : pathDist 4 N v = p + 2 * q := by rw [pathDist_eq_p_add_two_q, hv2.1, hv2.2]
  have hle := pathDist_le_two_mul_dim N v
  omega

/-- The `(2N + 1 - (p + 2q)) × (2N + 1 - (p + 2q))` tridiagonal level matrix representing the
action of `A` on `V_{p,q}`, with `1` on the subdiagonal, `0` on the main diagonal, and
`m(p + 2q, i)` on the superdiagonal. -/
def levelMatrix (N p q : ℕ) :
    Matrix (Fin (2 * N + 1 - (p + 2 * q))) (Fin (2 * N + 1 - (p + 2 * q))) ℂ :=
  Matrix.of fun i j ↦
    if i.val = j.val + 1 then 1
    else if j.val = i.val + 1 then outerMultiplier N (p + 2 * q) i.val
    else 0

theorem levelMatrix_def (N p q : ℕ) :
    levelMatrix N p q =
      Matrix.of fun i j ↦
        if i.val = j.val + 1 then 1
        else if j.val = i.val + 1 then outerMultiplier N (p + 2 * q) i.val
        else 0 := by rfl

@[simp]
theorem levelMatrix_apply (N p q : ℕ)
    (i j : Fin (2 * N + 1 - (p + 2 * q))) :
    levelMatrix N p q i j =
      if i.val = j.val + 1 then 1
      else if j.val = i.val + 1 then outerMultiplier N (p + 2 * q) i.val
      else 0 := by rfl

/-- Explicit tridiagonal level-matrix representation of `A` on cyclic combinations over
`baseSpace N p q` on `C_4^N`. -/
theorem adjOp_linearCombination_eq_levelMatrix {N p q : ℕ}
    {f : (Fin N → ZMod 4) → ℂ} (hf : f ∈ baseSpace N p q)
    (c : Fin (2 * N + 1 - (p + 2 * q)) → ℂ) :
    adjOp 4 N (∑ k : Fin (2 * N + 1 - (p + 2 * q)), c k • (outerAdjOp 4 N ^ k.val) f) =
      ∑ i : Fin (2 * N + 1 - (p + 2 * q)),
        (Matrix.mulVec (levelMatrix N p q) c) i • (outerAdjOp 4 N ^ i.val) f := by
  rw [mem_baseSpace_iff] at hf
  by_cases hr : p + 2 * q ≤ 2 * N
  · let M := 2 * N + 1 - (p + 2 * q)
    have houter :
        outerAdjOp 4 N (∑ k : Fin M, c k • (outerAdjOp 4 N ^ k.val) f) =
          ∑ i : Fin M,
            (∑ j : Fin M, (if i.val = j.val + 1 then (1 : ℂ) else 0) * c j) •
              (outerAdjOp 4 N ^ i.val) f := by
      rw [map_sum]
      have hkill : (outerAdjOp 4 N ^ M) f = 0 := outerAdjOp_pow_eq_zero_of_lt hf.1 (by omega)
      have hstep : ∀ k : Fin M,
          outerAdjOp 4 N (c k • (outerAdjOp 4 N ^ k.val) f) =
            ∑ i : Fin M,
              ((if i.val = k.val + 1 then (1 : ℂ) else 0) * c k) • (outerAdjOp 4 N ^ i.val) f := by
        intro k
        rw [map_smul, show outerAdjOp 4 N ((outerAdjOp 4 N ^ k.val) f) =
          (outerAdjOp 4 N ^ (k.val + 1)) f by rw [pow_succ', mul_apply_eq_comp]]
        by_cases hlt : k.val + 1 < M
        · let i0 : Fin M := ⟨k.val + 1, hlt⟩
          rw [Finset.sum_eq_single i0]
          · simp [i0]
          · intro i _ hi
            have hne : i.val ≠ k.val + 1 := fun heq ↦ hi (Fin.ext heq)
            rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul, zero_smul]
          · intro hi; exact (hi (Finset.mem_univ i0)).elim
        · have hlast : k.val + 1 = M := by omega
          rw [hlast, hkill, smul_zero]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : i.val ≠ M := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul, zero_smul]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_smul]
    have hinner :
        innerAdjOp 4 N (∑ k : Fin M, c k • (outerAdjOp 4 N ^ k.val) f) =
          ∑ i : Fin M,
            (∑ j : Fin M,
              (if j.val = i.val + 1 then outerMultiplier N (p + 2 * q) i.val else 0) * c j) •
                (outerAdjOp 4 N ^ i.val) f := by
      rw [map_sum]
      have hstep : ∀ k : Fin M,
          innerAdjOp 4 N (c k • (outerAdjOp 4 N ^ k.val) f) =
            ∑ i : Fin M,
              ((if k.val = i.val + 1 then outerMultiplier N (p + 2 * q) i.val else 0) * c k) •
                (outerAdjOp 4 N ^ i.val) f := by
        intro k
        rw [map_smul]
        rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
        · simp only [hk0, pow_zero, one_apply_eq_self, hf.2, smul_zero]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : (0 : ℕ) ≠ i.val + 1 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul, zero_smul]
        · let i0 : Fin M := ⟨k.val - 1, by omega⟩
          have hksucc : k.val = i0.val + 1 := by simp [i0]; omega
          rw [hksucc, innerAdjOp_outerAdjOp_pow hf.1 hf.2 i0.val, ← smul_assoc, smul_eq_mul,
            mul_comm]
          symm
          rw [Finset.sum_eq_single i0]
          · simp [i0]
          · intro i _ hi
            have hne : i0.val + 1 ≠ i.val + 1 := fun h ↦ hi (Fin.ext (by omega))
            rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul, zero_smul]
          · intro hi; exact (hi (Finset.mem_univ i0)).elim
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_smul]
    rw [adjOp_eq_outer_add_inner, LinearMap.add_apply, houter, hinner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, levelMatrix_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h1 h2 <;> first | omega | ring
  · have hf0 : f = 0 := eq_zero_of_mem_supportedOn_twoLevelSet_of_gt hf.1 (by omega)
    simp [hf0]

/-- The set of single-generator cyclic level combinations
`{ ∑_{k=0}^{2N - (p + 2q)} c_k A_+^k f | f ∈ W_{p,q,0}, c_k ∈ ℂ }` on `C_4^N`. -/
def cyclicSet (N p q : ℕ) : Set ((Fin N → ZMod 4) → ℂ) :=
  {g | ∃ f ∈ baseSpace N p q, ∃ c : Fin (2 * N + 1 - (p + 2 * q)) → ℂ,
    g = ∑ k : Fin (2 * N + 1 - (p + 2 * q)), c k • (outerAdjOp 4 N ^ k.val) f}

theorem cyclicSet_def (N p q : ℕ) :
    cyclicSet N p q =
      {g | ∃ f ∈ baseSpace N p q, ∃ c : Fin (2 * N + 1 - (p + 2 * q)) → ℂ,
        g = ∑ k : Fin (2 * N + 1 - (p + 2 * q)), c k • (outerAdjOp 4 N ^ k.val) f} := by rfl

@[simp]
theorem mem_cyclicSet_iff {N p q : ℕ} {g : (Fin N → ZMod 4) → ℂ} :
    g ∈ cyclicSet N p q ↔
      ∃ f ∈ baseSpace N p q, ∃ c : Fin (2 * N + 1 - (p + 2 * q)) → ℂ,
        g = ∑ k : Fin (2 * N + 1 - (p + 2 * q)), c k • (outerAdjOp 4 N ^ k.val) f := by rfl

/-- The cyclic family `cyclicSet N p q` is invariant under the adjacency operator `A` on `C_4^N`. -/
theorem adjOp_mem_cyclicSet {N p q : ℕ} {g : (Fin N → ZMod 4) → ℂ}
    (hg : g ∈ cyclicSet N p q) :
    adjOp 4 N g ∈ cyclicSet N p q := by
  rcases mem_cyclicSet_iff.mp hg with ⟨f, hf, c, rfl⟩
  exact mem_cyclicSet_iff.mpr
    ⟨f, hf, Matrix.mulVec (levelMatrix N p q) c, adjOp_linearCombination_eq_levelMatrix hf c⟩

/-- The `ℂ`-subspace `V_{p,q}` on `C_4^N` spanned by `cyclicSet N p q`. -/
def invariantSpace (N p q : ℕ) : Submodule ℂ ((Fin N → ZMod 4) → ℂ) :=
  Submodule.span ℂ (cyclicSet N p q)

theorem invariantSpace_def (N p q : ℕ) :
    invariantSpace N p q = Submodule.span ℂ (cyclicSet N p q) := by rfl

/-- Every cyclic level combination over `baseSpace N p q` belongs to `invariantSpace N p q`. -/
theorem linearCombination_mem_invariantSpace {N p q : ℕ}
    {f : (Fin N → ZMod 4) → ℂ} (hf : f ∈ baseSpace N p q)
    (c : Fin (2 * N + 1 - (p + 2 * q)) → ℂ) :
    (∑ k : Fin (2 * N + 1 - (p + 2 * q)), c k • (outerAdjOp 4 N ^ k.val) f) ∈
      invariantSpace N p q :=
  Submodule.subset_span (mem_cyclicSet_iff.mpr ⟨f, hf, c, rfl⟩)

/-- Every outer-adjacency power `A_+^k f` of `f ∈ baseSpace N p q` belongs to
`invariantSpace N p q`. -/
theorem outerAdjOp_pow_mem_invariantSpace {N p q : ℕ}
    {f : (Fin N → ZMod 4) → ℂ} (hf : f ∈ baseSpace N p q) (k : ℕ) :
    (outerAdjOp 4 N ^ k) f ∈ invariantSpace N p q := by
  by_cases hk : k < 2 * N + 1 - (p + 2 * q)
  · let k' : Fin (2 * N + 1 - (p + 2 * q)) := ⟨k, hk⟩
    have heq : (outerAdjOp 4 N ^ k) f =
        ∑ j : Fin (2 * N + 1 - (p + 2 * q)),
          (if j = k' then (1 : ℂ) else 0) • (outerAdjOp 4 N ^ j.val) f := by simp [k']
    rw [heq]
    exact linearCombination_mem_invariantSpace hf _
  · rw [mem_baseSpace_iff] at hf
    by_cases hr : p + 2 * q ≤ 2 * N
    · rw [outerAdjOp_pow_eq_zero_of_lt hf.1 (by omega)]
      exact (invariantSpace N p q).zero_mem
    · rw [eq_zero_of_mem_supportedOn_twoLevelSet_of_gt hf.1 (by omega), map_zero]
      exact (invariantSpace N p q).zero_mem

/-- The subspace `invariantSpace N p q` (`V_{p,q}`) is invariant under the adjacency operator `A`
on `C_4^N`. -/
theorem adjOp_mem_invariantSpace {N p q : ℕ} {g : (Fin N → ZMod 4) → ℂ}
    (hg : g ∈ invariantSpace N p q) :
    adjOp 4 N g ∈ invariantSpace N p q := by
  rw [invariantSpace_def] at hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (adjOp_mem_cyclicSet hx)
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [map_add] using (invariantSpace N p q).add_mem hx hy
  | smul a x _ hx =>
    simpa only [map_smul] using (invariantSpace N p q).smul_mem a hx

end Papers.arxiv_2012_11752.C4
