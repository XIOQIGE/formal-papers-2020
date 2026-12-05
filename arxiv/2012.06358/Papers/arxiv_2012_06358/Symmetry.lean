module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Degrees in random uniform
   minimal factorizations", arXiv:2012.06358, https://arxiv.org/abs/2012.06358, DOI:
   https://doi.org/10.1016/j.disc.2021.112715. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2012_06358.Defs

/-!
# Exchange Symmetry of Minimal Factorizations and the Second Generating Function

This module establishes, under standard Lean axioms, the bijective exchange symmetry of minimal
transposition factorizations of the `n`-cycle (`2 ≤ n`) and the resulting symmetry in the first two
variables of the trivariate generating function `G_n(x, y, z)`:

1. **Modular reflection involution `gammaPerm` (`\gamma`)**: for `2 ≤ n`, the involutive
   permutation `k ↦ 3 - k mod n` on `vertexSet n = {1, ..., n}` exchanging `1` and `2`, sending
   `k` to `n + 3 - k` for `3 ≤ k ≤ n`, and conjugating `(longCycle n)⁻¹` back to `longCycle n`.
2. **Reversal-conjugation bijection `symmetryEquiv` (`\phi`)**: general partial-product formula
   `prefixProd_rev_conj` for reversed, involution-conjugated tuples of involutions, inducing the
   involutive equivalence `symmetryEquiv hn : MinimalFactorization n ≃ MinimalFactorization n`
   that reverses the trajectory of `1` up to `gammaPerm hn`, swaps `\mathbb{T}_1^{(n)}` and
   `\mathbb{T}_2^{(n)}` (`statT`), and preserves `\mathbb{M}_1^{(n)}` (`statM`).
3. **Symmetry of `G_n` and of the joint law of `(\mathbb{T}_1^{(n)}, \mathbb{T}_2^{(n)})`**:
   `G_n(x, y, z) = G_n(y, x, z)` in both evaluated (`evalGenG_swap`) and multivariate polynomial
   (`genG_swap`) forms, together with exchangeability of `(\mathbb{T}_1^{(n)}, \mathbb{T}_2^{(n)})`
   under the uniform probability measure on `\mathfrak{M}_n` (`uniformOn_statT_swap`,
   `prob_statT_swap`).

## Main declarations

- `Papers.arxiv_2012_06358.gammaPerm`, `Papers.arxiv_2012_06358.gammaPerm_modEq`,
  `Papers.arxiv_2012_06358.gammaPerm_conj_longCycle_inv`
- `Papers.arxiv_2012_06358.prefixProd_rev_conj`,
  `Papers.arxiv_2012_06358.prefixProd_rev_conj_last`,
  `Papers.arxiv_2012_06358.symmetryEquiv`,
  `Papers.arxiv_2012_06358.trajectory_symmetryEquiv_one`,
  `Papers.arxiv_2012_06358.statT_symmetryEquiv_one`,
  `Papers.arxiv_2012_06358.statT_symmetryEquiv_two`,
  `Papers.arxiv_2012_06358.statM_symmetryEquiv_one`
- `Papers.arxiv_2012_06358.evalGenG_swap`, `Papers.arxiv_2012_06358.genG_swap`,
  `Papers.arxiv_2012_06358.uniformOn_statT_swap`, `Papers.arxiv_2012_06358.prob_statT_swap`

## Source correspondence

Source file: `main.tex`

- Section 4.1 (`a sym result`, Proposition `sym of gn`): `gammaPerm`, `gammaPerm_modEq`,
  `gammaPerm_conj_longCycle_inv`, `symmetryEquiv`, `statT_symmetryEquiv_one`,
  `statT_symmetryEquiv_two`, `statM_symmetryEquiv_one`, `evalGenG_swap`, `genG_swap`,
  `prob_statT_swap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_06358

/-! ### 1. The Modular Reflection Involution `\gamma` on `{1, ..., n}` -/

/-- The modular reflection permutation `\gamma` on `vertexSet n` (`2 ≤ n`), sending each `v` in
`{1, ..., n}` to the unique representative congruent to `3 - v` modulo `n` (`1 ↔ 2`, and
`k ↦ n + 3 - k` for `3 ≤ k ≤ n`). -/
def gammaPerm {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (vertexSet n) where
  toFun v := ⟨if v.1 ≤ 2 then 3 - v.1 else n + 3 - v.1, by
    have hv := mem_vertexSet_iff.mp v.2
    rw [mem_vertexSet_iff]
    split_ifs <;> omega⟩
  invFun v := ⟨if v.1 ≤ 2 then 3 - v.1 else n + 3 - v.1, by
    have hv := mem_vertexSet_iff.mp v.2
    rw [mem_vertexSet_iff]
    split_ifs <;> omega⟩
  left_inv v := by
    ext
    have hv := mem_vertexSet_iff.mp v.2
    dsimp only
    split_ifs <;> omega
  right_inv v := by
    ext
    have hv := mem_vertexSet_iff.mp v.2
    dsimp only
    split_ifs <;> omega

/-- Explicit value formula for `gammaPerm hn v`. -/
theorem gammaPerm_def {n : ℕ} (hn : 2 ≤ n) (v : vertexSet n) :
    (gammaPerm hn v).1 = if v.1 ≤ 2 then 3 - v.1 else n + 3 - v.1 := rfl

/-- On `{1, 2}`, `gammaPerm hn` maps `v` to `3 - v`. -/
theorem gammaPerm_apply_of_le_two {n : ℕ} (hn : 2 ≤ n) {v : vertexSet n} (h : v.1 ≤ 2) :
    (gammaPerm hn v).1 = 3 - v.1 := by
  rw [gammaPerm_def, ite_eq_left_iff.mpr fun c ↦ (c h).elim]

/-- On `{3, ..., n}`, `gammaPerm hn` maps `v` to `n + 3 - v`. -/
theorem gammaPerm_apply_of_gt_two {n : ℕ} (hn : 2 ≤ n) {v : vertexSet n} (h : 2 < v.1) :
    (gammaPerm hn v).1 = n + 3 - v.1 := by
  rw [gammaPerm_def, ite_eq_right_iff.mpr fun c ↦ (not_lt_of_ge c h).elim]

/-- Modular congruence characterization: `(gammaPerm hn v : ℤ) ≡ 3 - v [ZMOD n]`. -/
theorem gammaPerm_modEq {n : ℕ} (hn : 2 ≤ n) (v : vertexSet n) :
    ((gammaPerm hn v).1 : ℤ) ≡ 3 - (v.1 : ℤ) [ZMOD (n : ℤ)] := by
  have hv := mem_vertexSet_iff.mp v.2
  rw [gammaPerm_def, Int.modEq_iff_dvd]
  split_ifs with hle
  · have hcast : ((3 - v.1 : ℕ) : ℤ) = 3 - (v.1 : ℤ) := by omega
    rw [hcast, sub_self]
    exact dvd_zero (n : ℤ)
  · have hcast : ((n + 3 - v.1 : ℕ) : ℤ) = (n : ℤ) + 3 - (v.1 : ℤ) := by omega
    rw [hcast]
    exact ⟨-1, by ring⟩

/-- `gammaPerm hn` sends vertex `1` to vertex `2`. -/
@[simp, grind =]
theorem gammaPerm_one {n : ℕ} (hn : 2 ≤ n) {h1 : 1 ∈ vertexSet n} :
    gammaPerm hn ⟨1, h1⟩ = ⟨2, two_mem_vertexSet hn⟩ := by
  ext
  exact gammaPerm_apply_of_le_two hn (by dsimp only; omega)

/-- `gammaPerm hn` sends vertex `2` to vertex `1`. -/
@[simp, grind =]
theorem gammaPerm_two {n : ℕ} (hn : 2 ≤ n) {h2 : 2 ∈ vertexSet n} :
    gammaPerm hn ⟨2, h2⟩ = ⟨1, one_mem_vertexSet (by omega)⟩ := by
  ext
  exact gammaPerm_apply_of_le_two hn (by dsimp only; omega)

/-- `gammaPerm hn` is an involution on `vertexSet n`. -/
@[simp, grind =]
theorem gammaPerm_apply_gammaPerm {n : ℕ} (hn : 2 ≤ n) (v : vertexSet n) :
    gammaPerm hn (gammaPerm hn v) = v :=
  (gammaPerm hn).left_inv v

/-- In the permutation group `Equiv.Perm (vertexSet n)`, `gammaPerm hn * gammaPerm hn = 1`. -/
@[simp, grind =]
theorem gammaPerm_mul_self {n : ℕ} (hn : 2 ≤ n) : gammaPerm hn * gammaPerm hn = 1 := by
  ext v
  simp

/-- The inverse of `gammaPerm hn` equals `gammaPerm hn`. -/
@[simp, grind =]
theorem gammaPerm_inv {n : ℕ} (hn : 2 ≤ n) : (gammaPerm hn)⁻¹ = gammaPerm hn := rfl

/-- For `2 ≤ n`, `longCycle n` maps vertex `1` to vertex `2`. -/
@[simp, grind =]
theorem longCycle_one {n : ℕ} (hn : 2 ≤ n) {h1 : 1 ∈ vertexSet n} :
    longCycle n ⟨1, h1⟩ = ⟨2, two_mem_vertexSet hn⟩ := by
  ext
  exact longCycle_apply_lt (v := ⟨1, h1⟩) (by dsimp only; omega)

/-- For `2 ≤ n`, `(longCycle n)⁻¹` maps vertex `2` back to vertex `1`. -/
@[simp, grind =]
theorem longCycle_inv_two {n : ℕ} (hn : 2 ≤ n) {h2 : 2 ∈ vertexSet n} :
    (longCycle n)⁻¹ ⟨2, h2⟩ = ⟨1, one_mem_vertexSet (by omega)⟩ := by
  rw [Equiv.Perm.inv_eq_iff_eq, longCycle_one hn]

private lemma longCycle_mul_gammaPerm_mul_longCycle {n : ℕ} (hn : 2 ≤ n) :
    longCycle n * gammaPerm hn * longCycle n = gammaPerm hn := by
  ext w
  have hw := mem_vertexSet_iff.mp w.2
  simp only [Equiv.Perm.mul_apply]
  by_cases hwn : w.1 < n
  · have hcw : (longCycle n w).1 = w.1 + 1 := longCycle_apply_lt hwn
    by_cases hw1 : w.1 = 1
    · have hgcw : gammaPerm hn (longCycle n w) = ⟨1, one_mem_vertexSet (by omega)⟩ := by
        ext
        rw [gammaPerm_apply_of_le_two hn (by omega), hcw, hw1]
      rw [hgcw, longCycle_one hn, gammaPerm_apply_of_le_two hn (by omega)]
      dsimp only
      omega
    · have hgcw : (gammaPerm hn (longCycle n w)).1 = n + 2 - w.1 := by
        rw [gammaPerm_apply_of_gt_two hn (by omega), hcw]; omega
      by_cases hw2 : w.1 = 2
      · rw [longCycle_apply_eq (by omega) (by omega : (gammaPerm hn (longCycle n w)).1 = n),
          gammaPerm_apply_of_le_two hn (by omega)]
        omega
      · rw [longCycle_apply_lt (by omega : (gammaPerm hn (longCycle n w)).1 < n), hgcw,
          gammaPerm_apply_of_gt_two hn (by omega)]
        omega
  · have hweq : w.1 = n := by omega
    have hcw : longCycle n w = ⟨1, one_mem_vertexSet (by omega)⟩ := by
      ext; exact longCycle_apply_eq (by omega) hweq
    rw [hcw, gammaPerm_one hn]
    by_cases hn2 : n = 2
    · rw [longCycle_apply_eq (by omega) (by dsimp only; omega),
        gammaPerm_apply_of_le_two hn (by omega)]
      omega
    · rw [longCycle_apply_lt (by dsimp only; omega), gammaPerm_apply_of_gt_two hn (by omega)]
      dsimp only
      omega

/-- Conjugating `(longCycle n)⁻¹` by the reflection involution `gammaPerm hn` (`2 ≤ n`) recovers
`longCycle n`. -/
theorem gammaPerm_conj_longCycle_inv {n : ℕ} (hn : 2 ≤ n) :
    gammaPerm hn * (longCycle n)⁻¹ * gammaPerm hn = longCycle n := by
  have h := longCycle_mul_gammaPerm_mul_longCycle hn
  calc gammaPerm hn * (longCycle n)⁻¹ * gammaPerm hn
      = gammaPerm hn * (longCycle n)⁻¹ * (longCycle n * (gammaPerm hn * longCycle n)) := by
          rw [← mul_assoc (longCycle n), h]
    _ = gammaPerm hn * ((longCycle n)⁻¹ * (longCycle n * (gammaPerm hn * longCycle n))) := by
          rw [mul_assoc]
    _ = (gammaPerm hn * gammaPerm hn) * longCycle n := by
          rw [inv_mul_cancel_left, mul_assoc]
    _ = longCycle n := by
          rw [gammaPerm_mul_self, one_mul]

/-! ### 2. Reversal-Conjugation Bijection `\phi : \mathfrak{M}_n \simeq \mathfrak{M}_n` -/

/-- Reversing an `m`-tuple of involutions `τ` (`∀ i, τ i * τ i = 1`) and conjugating each factor
by an involution `γ` (`γ * γ = 1`) yields partial products
`prefixProd (fun i ↦ γ * τ i.rev * γ) j` equal to
`γ * prefixProd τ j.rev * (prefixProd τ (Fin.last m))⁻¹ * γ`. -/
theorem prefixProd_rev_conj {α : Type*} {m : ℕ} (τ : Fin m → Equiv.Perm α)
    (hτ : ∀ i, τ i * τ i = 1) (γ : Equiv.Perm α) (hγ : γ * γ = 1) :
    ∀ j : Fin (m + 1),
      prefixProd (fun i : Fin m ↦ γ * τ i.rev * γ) j =
        γ * prefixProd τ j.rev * (prefixProd τ (Fin.last m))⁻¹ * γ := by
  refine Fin.induction ?_ (fun i ih ↦ ?_)
  · rw [prefixProd_zero, Fin.rev_zero, mul_assoc γ, mul_inv_cancel, mul_one, hγ]
  · rw [prefixProd_succ, ih, Fin.rev_castSucc, Fin.rev_succ, prefixProd_succ]
    calc (γ * τ i.rev * γ) *
            (γ * (τ i.rev * prefixProd τ i.rev.castSucc) * (prefixProd τ (Fin.last m))⁻¹ * γ)
        = γ * τ i.rev * (γ * γ) * (τ i.rev * prefixProd τ i.rev.castSucc) *
            (prefixProd τ (Fin.last m))⁻¹ * γ := by group
      _ = γ * (τ i.rev * τ i.rev) * prefixProd τ i.rev.castSucc *
            (prefixProd τ (Fin.last m))⁻¹ * γ := by rw [hγ, mul_one]; group
      _ = γ * prefixProd τ i.rev.castSucc * (prefixProd τ (Fin.last m))⁻¹ * γ := by
          rw [hτ i.rev, mul_one]

/-- Full product of a reversed, `γ`-conjugated tuple of involutions:
`prefixProd (fun i ↦ γ * τ i.rev * γ) (Fin.last m) = γ * (prefixProd τ (Fin.last m))⁻¹ * γ`. -/
theorem prefixProd_rev_conj_last {α : Type*} {m : ℕ} (τ : Fin m → Equiv.Perm α)
    (hτ : ∀ i, τ i * τ i = 1) (γ : Equiv.Perm α) (hγ : γ * γ = 1) :
    prefixProd (fun i : Fin m ↦ γ * τ i.rev * γ) (Fin.last m) =
      γ * (prefixProd τ (Fin.last m))⁻¹ * γ := by
  rw [prefixProd_rev_conj τ hτ γ hγ (Fin.last m), Fin.rev_last, prefixProd_zero, mul_one]

private lemma isSwap_mul_self {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} (h : σ.IsSwap) :
    σ * σ = 1 := by
  obtain ⟨a, b, _, rfl⟩ := h
  ext x
  simp

private lemma isSwap_conj_of_involution {α : Type*} [DecidableEq α] {σ γ : Equiv.Perm α}
    (hσ : σ.IsSwap) (hγ : ∀ x, γ (γ x) = x) : (γ * σ * γ).IsSwap := by
  obtain ⟨a, b, hab, rfl⟩ := hσ
  refine ⟨γ a, γ b, γ.injective.ne hab, ?_⟩
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = γ a
  · subst hxa
    rw [hγ a, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hxb : x = γ b
    · subst hxb
      rw [hγ b, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hya : γ x ≠ a := fun h ↦ hxa (by rw [← h, hγ x])
      have hyb : γ x ≠ b := fun h ↦ hxb (by rw [← h, hγ x])
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb, hγ x, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- The reversal-conjugation involution `\phi` on `MinimalFactorization n` (`2 ≤ n`), mapping an
`(n - 1)`-tuple `(τ₁, ..., τ_{n-1})` of transpositions to `(γ τ_{n-1} γ, ..., γ τ₁ γ)` with
`γ = gammaPerm hn`. -/
def symmetryEquiv {n : ℕ} (hn : 2 ≤ n) : MinimalFactorization n ≃ MinimalFactorization n where
  toFun f :=
    { transpositions := fun i ↦ gammaPerm hn * f.transpositions i.rev * gammaPerm hn
      isSwap := by
        intro i
        exact isSwap_conj_of_involution (f.isSwap i.rev) (gammaPerm_apply_gammaPerm hn)
      prod_eq := by
        rw [prefixProd_rev_conj_last f.transpositions (fun i ↦ isSwap_mul_self (f.isSwap i))
          (gammaPerm hn) (gammaPerm_mul_self hn), f.prod_eq, gammaPerm_conj_longCycle_inv hn] }
  invFun f :=
    { transpositions := fun i ↦ gammaPerm hn * f.transpositions i.rev * gammaPerm hn
      isSwap := by
        intro i
        exact isSwap_conj_of_involution (f.isSwap i.rev) (gammaPerm_apply_gammaPerm hn)
      prod_eq := by
        rw [prefixProd_rev_conj_last f.transpositions (fun i ↦ isSwap_mul_self (f.isSwap i))
          (gammaPerm hn) (gammaPerm_mul_self hn), f.prod_eq, gammaPerm_conj_longCycle_inv hn] }
  left_inv f := by
    ext i v
    simp [Fin.rev_rev]
  right_inv f := by
    ext i v
    simp [Fin.rev_rev]

/-- Explicit transposition formula for `symmetryEquiv hn f`. -/
@[simp, grind =]
theorem transpositions_symmetryEquiv {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n)
    (i : Fin (n - 1)) :
    (symmetryEquiv hn f).transpositions i =
      gammaPerm hn * f.transpositions i.rev * gammaPerm hn := rfl

/-- The inverse equivalence `(symmetryEquiv hn).symm` equals `symmetryEquiv hn`. -/
@[simp, grind =]
theorem symmetryEquiv_symm {n : ℕ} (hn : 2 ≤ n) :
    (symmetryEquiv hn).symm = symmetryEquiv hn := rfl

/-- `symmetryEquiv hn` is an involution on `MinimalFactorization n`. -/
@[simp, grind =]
theorem symmetryEquiv_apply_self {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    symmetryEquiv hn (symmetryEquiv hn f) = f :=
  (symmetryEquiv hn).left_inv f

/-- Action of `symmetryEquiv hn` on the trajectory of vertex `1`: at step `j`, the trajectory in
`symmetryEquiv hn f` is the `gammaPerm hn`-image of the trajectory in `f` at reversed step
`j.rev`. -/
theorem trajectory_symmetryEquiv_one {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n)
    {h1 : 1 ∈ vertexSet n} (j : Fin (n - 1 + 1)) :
    trajectory (symmetryEquiv hn f) ⟨1, h1⟩ j = gammaPerm hn (trajectory f ⟨1, h1⟩ j.rev) := by
  rw [trajectory_def, trajectory_def]
  change prefixProd (fun i : Fin (n - 1) ↦ gammaPerm hn * f.transpositions i.rev * gammaPerm hn)
    j ⟨1, h1⟩ = gammaPerm hn (prefixProd f.transpositions j.rev ⟨1, h1⟩)
  rw [prefixProd_rev_conj f.transpositions (fun i ↦ isSwap_mul_self (f.isSwap i))
    (gammaPerm hn) (gammaPerm_mul_self hn) j, f.prod_eq]
  simp only [Equiv.Perm.mul_apply, gammaPerm_one hn, longCycle_inv_two hn]

/-- `symmetryEquiv hn` transforms the transposition count `\mathbb{T}_1^{(n)}` into
`\mathbb{T}_2^{(n)}`. -/
@[simp, grind =]
theorem statT_symmetryEquiv_one {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    statT (symmetryEquiv hn f) 1 = statT f 2 := by
  have h1 : 1 ∈ vertexSet n := one_mem_vertexSet (by omega)
  have h2 : 2 ∈ vertexSet n := two_mem_vertexSet hn
  rw [statT_of_mem _ h1, statT_of_mem _ h2]
  refine Finset.card_bij (fun ℓ _ ↦ ℓ.rev) ?_ ?_ ?_
  · intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmove := hℓ.2
    rw [transpositions_symmetryEquiv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      gammaPerm_one hn] at hmove
    exact fun heq ↦ hmove (by rw [heq, gammaPerm_two hn])
  · intro a _ b _ hab
    simpa using congrArg Fin.rev hab
  · intro b hb
    refine ⟨b.rev, ?_, Fin.rev_rev b⟩
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [transpositions_symmetryEquiv, Fin.rev_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      gammaPerm_one hn]
    intro heq
    apply hb.2
    have hval := congrArg (gammaPerm hn) heq
    rwa [gammaPerm_apply_gammaPerm, gammaPerm_one hn] at hval

/-- `symmetryEquiv hn` transforms the transposition count `\mathbb{T}_2^{(n)}` into
`\mathbb{T}_1^{(n)}`. -/
theorem statT_symmetryEquiv_two {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    statT (symmetryEquiv hn f) 2 = statT f 1 := by
  simpa using (statT_symmetryEquiv_one hn (symmetryEquiv hn f)).symm

/-- `symmetryEquiv hn` preserves the trajectory-move statistic `\mathbb{M}_1^{(n)}`. -/
@[simp, grind =]
theorem statM_symmetryEquiv_one {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    statM (symmetryEquiv hn f) 1 = statM f 1 := by
  have h1 : 1 ∈ vertexSet n := one_mem_vertexSet (by omega)
  rw [statM_of_mem _ h1, statM_of_mem _ h1]
  have hiff : ∀ ℓ : Fin (n - 1),
      (prefixProd (symmetryEquiv hn f).transpositions ℓ.castSucc ⟨1, h1⟩ ≠
        prefixProd (symmetryEquiv hn f).transpositions ℓ.succ ⟨1, h1⟩) ↔
      (prefixProd f.transpositions ℓ.rev.castSucc ⟨1, h1⟩ ≠
        prefixProd f.transpositions ℓ.rev.succ ⟨1, h1⟩) := fun ℓ ↦ by
    change trajectory (symmetryEquiv hn f) ⟨1, h1⟩ ℓ.castSucc ≠
        trajectory (symmetryEquiv hn f) ⟨1, h1⟩ ℓ.succ ↔
      trajectory f ⟨1, h1⟩ ℓ.rev.castSucc ≠ trajectory f ⟨1, h1⟩ ℓ.rev.succ
    rw [trajectory_symmetryEquiv_one hn f ℓ.castSucc, trajectory_symmetryEquiv_one hn f ℓ.succ,
      (gammaPerm hn).injective.ne_iff, Fin.rev_castSucc, Fin.rev_succ, ne_comm]
  refine Finset.card_bij (fun ℓ _ ↦ ℓ.rev) ?_ ?_ ?_
  · intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ ⊢
    exact ⟨Finset.mem_univ _, (hiff ℓ).mp hℓ.2⟩
  · intro a _ b _ hab
    simpa using congrArg Fin.rev hab
  · intro b hb
    refine ⟨b.rev, ?_, Fin.rev_rev b⟩
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, (hiff b.rev).mpr ?_⟩
    simpa [Fin.rev_rev] using hb.2

/-! ### 3. Exchange Symmetry of `G_n(x, y, z)` and of `(\mathbb{T}_1^{(n)}, \mathbb{T}_2^{(n)})` -/

/-- For every `2 ≤ n` and elements `x, y, z` in any commutative ring `R`,
`G_n(x, y, z) = G_n(y, x, z)`. -/
theorem evalGenG_swap {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (x y z : R) :
    evalGenG n x y z = evalGenG n y x z := by
  rw [evalGenG_def, evalGenG_def, ← (symmetryEquiv hn).sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [statT_symmetryEquiv_one, statT_symmetryEquiv_two, statM_symmetryEquiv_one]
  ring

/-- Polynomial symmetry of `G_n` (`2 ≤ n`): swapping the first two variables `X_0` and `X_1` in
`genG n` leaves `genG n` invariant. -/
theorem genG_swap {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) (genG n) = genG n := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  calc MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) (genG n)
      = evalGenG n (MvPolynomial.X 1) (MvPolynomial.X 0) (MvPolynomial.X 2) := by
          rw [genG_def, evalGenG_def, map_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          simp [MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h20 h21]
    _ = evalGenG n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) :=
          evalGenG_swap hn _ _ _
    _ = genG n := rfl

/-- Exchangeability of `(\mathbb{T}_1^{(n)}, \mathbb{T}_2^{(n)})` under the `ENNReal`-valued
uniform probability measure on `MinimalFactorization n` (`2 ≤ n`). -/
theorem uniformOn_statT_swap {n : ℕ} (hn : 2 ≤ n) (i j : ℕ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n)))
      {f | statT f 1 = i ∧ statT f 2 = j} =
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n)))
      {f | statT f 1 = j ∧ statT f 2 = i} := by
  have hunif : (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))) =
      (Fintype.card (MinimalFactorization n) : ENNReal)⁻¹ • MeasureTheory.Measure.count := by
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond, MeasureTheory.Measure.restrict_univ,
      MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card]
    rfl
  rw [hunif]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  rw [MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _),
    MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  refine Finset.card_bij (fun f _ ↦ symmetryEquiv hn f) ?_ ?_ ?_
  · intro f hf
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hf ⊢
    rw [statT_symmetryEquiv_one, statT_symmetryEquiv_two]
    exact ⟨hf.2, hf.1⟩
  · intro a _ b _ hab
    exact (symmetryEquiv hn).injective hab
  · intro b hb
    refine ⟨symmetryEquiv hn b, ?_, symmetryEquiv_apply_self hn b⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb ⊢
    rw [statT_symmetryEquiv_one, statT_symmetryEquiv_two]
    exact ⟨hb.2, hb.1⟩

/-- Exchangeability of the real-valued joint uniform probability of
`(\mathbb{T}_1^{(n)}, \mathbb{T}_2^{(n)})` on `MinimalFactorization n` (`2 ≤ n`):
`\mathbb{P}(\mathbb{T}_1^{(n)} = i, \mathbb{T}_2^{(n)} = j)` equals
`\mathbb{P}(\mathbb{T}_1^{(n)} = j, \mathbb{T}_2^{(n)} = i)`. -/
theorem prob_statT_swap {n : ℕ} (hn : 2 ≤ n) (i j : ℕ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
      {f | statT f 1 = i ∧ statT f 2 = j} =
    (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))).real
      {f | statT f 1 = j ∧ statT f 2 = i} := by
  simp only [MeasureTheory.Measure.real, uniformOn_statT_swap hn i j]

end Papers.arxiv_2012_06358
