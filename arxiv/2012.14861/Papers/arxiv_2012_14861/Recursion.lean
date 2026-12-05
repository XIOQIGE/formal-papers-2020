module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14861.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# Recursive Structure of the Trinomial Companion Product

This module formalizes the recursive relations and coefficient expansions for the
$\sigma$-companion matrix product $A_k = C_L C_L^\sigma \cdots C_L^{\sigma^{k-1}}$
associated with the linearized trinomial $L(x) = a x + b x^\sigma - x^{\sigma^d}$:

* **Proposition 3.1** (`companionProd_trinomial_apply`, `trinomialM_rec`):
  entry formula $(A_k)_{l, j} = M_{l, k - d + j + 1}$ (0-indexed) and the two-term recurrence
  $M_{l, k} = M_{l, k - d} a^{\sigma^{k-1}} + M_{l, k - d + 1} b^{\sigma^{k-1}}$ for $k \ge 1$.
* **Proposition 3.2** (`trinomialM_zero_one`, `trinomialM_zero_eq_zero_of_mem_range`):
  vanishing bands of the first row $M_{0, j} = 0$ for $i d + 2 \le j \le (i + 1) d - (i + 1)$.
* **Proposition 3.3** (`trinomialM_eq_one_of_eq_sub_d`, `trinomialM_eq_zero_of_nonpos_ne`,
  `trinomialM_eq_b_pow`, `trinomialM_eq_a_pow`, `trinomialM_eq_zero_of_pos_lt_d`,
  `trinomialM_small_cases`): explicit evaluation of $M_{l, k}$ for small indices $k$.
* **Equations (5)–(6)** (`trinomialC_eq_zero_of_gt`, `trinomialC_zero_eq_prod`,
  `trinomialC_self_eq_prod`, `trinomialM_eq_sum_trinomialC`, `trinomialCSum`,
  `trinomialC_eq_csum`, `trinomialC_eq_closedSum`): iterated expansion of $M_{l, k}$ and
  identification of the recursive coefficients $c_{j, t}^k$ with the explicit multi-index sum.
* **Lemma 3.5** (`trinomialZ_comm_step`, `trinomialZ_succ_eq_right`,
  `trinomialC_eq_choose_mul_trinomialZ`, `trinomialM_eq_sum_choose_trinomialZ`):
  Pascal-triangle factorization $c_{j, i}^k = \binom{j}{i} z_{j, i}^k$ under the commutation
  condition $a^{\sigma^d} b = a^\sigma b^{\sigma^d}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_14861

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

section CompanionRecurrence

private lemma mul_trinomialCompanion_map_of_lt (σ : E ≃ₐ[F] E) {d : ℕ} (a b : E)
    (M : Matrix (Fin d) (Fin d) E) (m : ℕ) (l j : Fin d) (hj : j.1 + 1 < d) :
    (M * (trinomialCompanion d a b).map (σ ^ m)) l j = M l ⟨j.1 + 1, hj⟩ := by
  rw [Matrix.mul_apply]
  have hterm : ∀ i : Fin d,
      M l i * ((trinomialCompanion d a b).map (σ ^ m)) i j =
        if i = ⟨j.1 + 1, hj⟩ then M l i else 0 := by
    intro i
    simp only [Matrix.map_apply, trinomialCompanion_apply, hj.ne, ↓reduceIte]
    by_cases hi : i = ⟨j.1 + 1, hj⟩
    · subst hi; simp
    · have hne : j.1 + 1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [hi, hne]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp

private lemma mul_trinomialCompanion_map_last (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E)
    (M : Matrix (Fin d) (Fin d) E) (m : ℕ) (l : Fin d) :
    (M * (trinomialCompanion d a b).map (σ ^ m)) l ⟨d - 1, by omega⟩ =
      M l ⟨0, by omega⟩ * (σ ^ m) a + M l ⟨1, by omega⟩ * (σ ^ m) b := by
  rw [Matrix.mul_apply]
  have hlast : (⟨d - 1, by omega⟩ : Fin d).1 + 1 = d := by dsimp; omega
  have hterm : ∀ i : Fin d,
      M l i * ((trinomialCompanion d a b).map (σ ^ m)) i ⟨d - 1, by omega⟩ =
        (if i = ⟨0, by omega⟩ then M l i * (σ ^ m) a else 0) +
        (if i = ⟨1, by omega⟩ then M l i * (σ ^ m) b else 0) := by
    intro i
    simp only [Matrix.map_apply, trinomialCompanion_apply, hlast, ↓reduceIte]
    by_cases h0 : i = ⟨0, by omega⟩
    · subst h0; simp
    · by_cases h1 : i = ⟨1, by omega⟩
      · subst h1; simp
      · have h0' : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : i.1 ≠ 1 := fun h => h1 (Fin.ext h)
        simp [h0, h1, h0', h1']
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
  simp

/-- Every entry `(l, j)` of the `k`-th companion matrix product `A_k` equals
`M_{l, k - d + j + 1}` (in 0-indexed coordinates). -/
theorem companionProd_trinomial_apply (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E)
    (k : ℕ) (l j : Fin d) :
    companionProd σ (trinomialCompanion d a b) k l j =
      trinomialM σ d a b l ((k : ℤ) - d + j.1 + 1) := by
  induction k generalizing j with
  | zero =>
    rw [companionProd_zero, Matrix.one_apply]
    have hle : ((0 : ℕ) : ℤ) - d + j.1 + 1 ≤ 0 := by omega
    rw [trinomialM_of_nonpos σ d a b l hle]
    by_cases hlj : l = j
    · subst hlj; simp; omega
    · have hne : ((0 : ℕ) : ℤ) - (d : ℤ) + (j.1 : ℤ) + 1 ≠ (l.1 : ℤ) + 1 - (d : ℤ) := by
        intro heq
        exact hlj (Fin.ext (by omega))
      simp only [hlj, hne, ↓reduceIte]
  | succ k ih =>
    by_cases hj : j.1 + 1 < d
    · rw [companionProd_succ, mul_trinomialCompanion_map_of_lt σ a b _ k l j hj,
        ih ⟨j.1 + 1, hj⟩]
      congr 1; push_cast; ring
    · have hd1 : d - 1 < d := by omega
      have hj_eq : j = ⟨d - 1, hd1⟩ := Fin.ext (by dsimp; omega)
      subst hj_eq
      have hidx : (((k + 1 : ℕ) : ℤ) - d + ((d - 1 : ℕ) : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by
        have : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        omega
      rw [hidx, trinomialM_of_pos σ d a b l (by positivity)]
      simp

/-- Two-term recurrence for `trinomialM`: for every row `l` and every integer `k ≥ 1`,
`M_{l, k} = M_{l, k - d} * a^{\sigma^{k-1}} + M_{l, k - d + 1} * b^{\sigma^{k-1}}`. -/
theorem trinomialM_rec (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E) (l : Fin d)
    {k : ℤ} (hk : 1 ≤ k) :
    trinomialM σ d a b l k =
      trinomialM σ d a b l (k - d) * (σ ^ (k - 1)) a +
        trinomialM σ d a b l (k - d + 1) * (σ ^ (k - 1)) b := by
  set m : ℕ := (k - 1).toNat
  have hkm1 : k - 1 = (m : ℤ) := by omega
  have htoNat : k.toNat = m + 1 := by omega
  rw [trinomialM_of_pos σ d a b l (by omega), htoNat, companionProd_succ,
    mul_trinomialCompanion_map_last σ hd a b _ m l,
    companionProd_trinomial_apply σ hd a b m l ⟨0, by omega⟩,
    companionProd_trinomial_apply σ hd a b m l ⟨1, by omega⟩]
  have h0 : (m : ℤ) - d + ((⟨0, by omega⟩ : Fin d).1 : ℤ) + 1 = k - d := by dsimp; omega
  have h1 : (m : ℤ) - d + ((⟨1, by omega⟩ : Fin d).1 : ℤ) + 1 = k - d + 1 := by dsimp; omega
  rw [h0, h1, hkm1, zpow_natCast]

end CompanionRecurrence

section FirstRowAndSmallIndices

/-- The first positive entry in row `0` is `M_{0, 1} = a`. -/
theorem trinomialM_zero_one (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E) :
    trinomialM σ d a b ⟨0, by omega⟩ 1 = a := by
  rw [trinomialM_rec σ hd a b ⟨0, by omega⟩ (by omega),
    trinomialM_of_nonpos σ d a b ⟨0, by omega⟩ (by omega),
    trinomialM_of_nonpos σ d a b ⟨0, by omega⟩ (by omega)]
  simp

/-- Vanishing intervals in row `0`: for `0 ≤ i ≤ d - 3` and
`i * d + 2 ≤ j ≤ (i + 1) * d - (i + 1)`, we have `M_{0, j} = 0`. -/
theorem trinomialM_zero_eq_zero_of_mem_range (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E)
    {i : ℕ} (hi : i ≤ d - 3) {j : ℤ}
    (hlo : (i : ℤ) * d + 2 ≤ j) (hhi : j ≤ ((i : ℤ) + 1) * d - ((i : ℤ) + 1)) :
    trinomialM σ d a b ⟨0, by omega⟩ j = 0 := by
  induction i generalizing j with
  | zero =>
    have hjd : j - d ≤ 0 := by simp at hhi; omega
    have hjd1 : j - d + 1 ≤ 0 := by simp at hhi; omega
    rw [trinomialM_rec σ hd a b ⟨0, by omega⟩ (by simp at hlo; omega),
      trinomialM_of_nonpos σ d a b ⟨0, by omega⟩ hjd,
      trinomialM_of_nonpos σ d a b ⟨0, by omega⟩ hjd1]
    have h1 : j ≠ 1 := by simp at hlo; omega
    have h2 : j - d + 1 ≠ 1 - d := by simp at hlo; omega
    simp [h1, h2]
  | succ i ih =>
    have hj1 : 1 ≤ j := by
      have : (0 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) * d := by positivity
      omega
    rw [trinomialM_rec σ hd a b ⟨0, by omega⟩ hj1]
    push_cast at hlo hhi
    rw [ih (by omega) (by linarith) (by linarith), ih (by omega) (by linarith) (by linarith)]
    simp

/-- At the diagonal non-positive index `k = l + 1 - d`, `M_{l, k} = 1`. -/
theorem trinomialM_eq_one_of_eq_sub_d (σ : E ≃ₐ[F] E) {d : ℕ} (a b : E) (l : Fin d)
    {k : ℤ} (hk : k = (l.1 : ℤ) + 1 - d) :
    trinomialM σ d a b l k = 1 := by
  rw [trinomialM_of_nonpos σ d a b l (by omega)]
  simp [hk]

/-- For every non-positive index `k ≠ l + 1 - d`, `M_{l, k} = 0`. -/
theorem trinomialM_eq_zero_of_nonpos_ne (σ : E ≃ₐ[F] E) {d : ℕ} (a b : E) (l : Fin d)
    {k : ℤ} (hk : k ≤ 0) (hne : k ≠ (l.1 : ℤ) + 1 - d) :
    trinomialM σ d a b l k = 0 := by
  rw [trinomialM_of_nonpos σ d a b l hk]
  simp [hne]

/-- For every row `l` with `1 ≤ l.1`, `M_{l, l} = b^{\sigma^{l - 1}}`. -/
theorem trinomialM_eq_b_pow (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E)
    {l : Fin d} (hl : 1 ≤ l.1) :
    trinomialM σ d a b l (l.1 : ℤ) = (σ ^ (l.1 - 1)) b := by
  rw [trinomialM_rec σ hd a b l (by omega),
    trinomialM_of_nonpos σ d a b l (by omega),
    trinomialM_of_nonpos σ d a b l (by omega)]
  have hne : (l.1 : ℤ) - d ≠ (l.1 : ℤ) + 1 - d := by omega
  have heq : (l.1 : ℤ) - d + 1 = (l.1 : ℤ) + 1 - d := by omega
  have hexp : (l.1 : ℤ) - 1 = ((l.1 - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]
  simp [hne, heq]

/-- For every row `l` and every index `1 ≤ k ≤ d - 1` distinct from `l` and `l + 1`,
`M_{l, k} = 0`. -/
theorem trinomialM_eq_zero_of_pos_lt_d (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E)
    (l : Fin d) {k : ℤ} (hk1 : 1 ≤ k) (hkd : k ≤ (d : ℤ) - 1)
    (hne1 : k ≠ (l.1 : ℤ)) (hne2 : k ≠ (l.1 : ℤ) + 1) :
    trinomialM σ d a b l k = 0 := by
  rw [trinomialM_rec σ hd a b l hk1,
    trinomialM_of_nonpos σ d a b l (by omega),
    trinomialM_of_nonpos σ d a b l (by omega)]
  have h1 : k - d ≠ (l.1 : ℤ) + 1 - d := by omega
  have h2 : k - d + 1 ≠ (l.1 : ℤ) + 1 - d := by omega
  simp [h1, h2]

/-- For every row `l`, `M_{l, l + 1} = a^{\sigma^l}`. -/
theorem trinomialM_eq_a_pow (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E) (l : Fin d) :
    trinomialM σ d a b l ((l.1 : ℤ) + 1) = (σ ^ l.1) a := by
  rw [trinomialM_rec σ hd a b l (by omega),
    trinomialM_eq_one_of_eq_sub_d σ a b l rfl]
  have hsecond : trinomialM σ d a b l ((l.1 : ℤ) + 1 - d + 1) = 0 := by
    by_cases hlt : l.1 + 1 < d
    · exact trinomialM_eq_zero_of_nonpos_ne σ a b l (by omega) (by omega)
    · have hidx : (l.1 : ℤ) + 1 - d + 1 = 1 := by omega
      rw [hidx]
      exact trinomialM_eq_zero_of_pos_lt_d σ hd a b l (by omega) (by omega)
        (by omega) (by omega)
  have hexp : (l.1 : ℤ) + 1 - 1 = (l.1 : ℤ) := by omega
  rw [hsecond, hexp, zpow_natCast]
  simp

/-- Piecewise summary of `M_{l, k}` for rows `1 ≤ l.1` and indices `k ≤ d - 1`
(as well as `k = l.1 + 1`, which includes `k = d` when `l.1 = d - 1`). -/
theorem trinomialM_small_cases (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E)
    {l : Fin d} (hl : 1 ≤ l.1) {k : ℤ} (hk : k ≤ (d : ℤ) - 1 ∨ k = (l.1 : ℤ) + 1) :
    trinomialM σ d a b l k =
      if k = (l.1 : ℤ) + 1 - d then 1
      else if k = (l.1 : ℤ) then (σ ^ (l.1 - 1)) b
      else if k = (l.1 : ℤ) + 1 then (σ ^ l.1) a
      else 0 := by
  split_ifs with h1 h2 h3
  · exact trinomialM_eq_one_of_eq_sub_d σ a b l h1
  · rw [h2]; exact trinomialM_eq_b_pow σ hd a b hl
  · rw [h3]; exact trinomialM_eq_a_pow σ hd a b l
  · rcases hk with hkd | hkl
    · by_cases hk0 : k ≤ 0
      · exact trinomialM_eq_zero_of_nonpos_ne σ a b l hk0 h1
      · exact trinomialM_eq_zero_of_pos_lt_d σ hd a b l (by omega) hkd h2 h3
    · exact absurd hkl h3

end FirstRowAndSmallIndices

section ExpansionCoefficients

/-- The expansion coefficient `c_{j, t}^k` vanishes whenever `j < t`. -/
theorem trinomialC_eq_zero_of_gt (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ)
    {j t : ℕ} (h : j < t) :
    trinomialC σ d a b k j t = 0 := by
  induction j generalizing t with
  | zero =>
    rw [trinomialC_zero]
    simp [show t ≠ 0 by omega]
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [trinomialC_succ_succ, ih (by omega), ih (by omega)]
      simp

/-- Boundary product formula for `c_{j, 0}^k`. -/
theorem trinomialC_zero_eq_prod (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (j : ℕ) :
    trinomialC σ d a b k j 0 = ∏ j₀ ∈ Finset.range j, (σ ^ (k - (j₀ : ℤ) * d - 1)) a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [trinomialC_succ_zero, ih, Finset.prod_range_succ]

/-- Diagonal boundary product formula for `c_{j, j}^k`. -/
theorem trinomialC_self_eq_prod (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (j : ℕ) :
    trinomialC σ d a b k j j = ∏ u ∈ Finset.range j, (σ ^ (k - (u : ℤ) * d + u - 1)) b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [trinomialC_succ_succ, trinomialC_eq_zero_of_gt σ d a b k (Nat.lt_succ_self j),
      zero_mul, zero_add, ih, Finset.prod_range_succ]

/-- Iterated `j`-step expansion of `M_{l, k}` in terms of `c_{j, t}^k`. -/
theorem trinomialM_eq_sum_trinomialC (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (a b : E)
    (l : Fin d) (k : ℤ) (j : ℕ) (hkj : ((j : ℤ) - 1) * d < k) :
    trinomialM σ d a b l k =
      ∑ t ∈ Finset.range (j + 1),
        trinomialC σ d a b k j t * trinomialM σ d a b l (k - (j : ℤ) * d + t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hbase : (j : ℤ) * d < k := by push_cast at hkj; linarith
    have hkj_prev : ((j : ℤ) - 1) * d < k := by nlinarith
    rw [ih hkj_prev]
    set fa : ℕ → E := fun t =>
      trinomialC σ d a b k j t * (σ ^ (k - (j : ℤ) * d + t - 1)) a *
        trinomialM σ d a b l (k - ((j + 1 : ℕ) : ℤ) * d + t)
    set fb : ℕ → E := fun t =>
      trinomialC σ d a b k j t * (σ ^ (k - (j : ℤ) * d + t - 1)) b *
        trinomialM σ d a b l (k - ((j + 1 : ℕ) : ℤ) * d + ((t + 1 : ℕ) : ℤ))
    have hsplit :
        ∑ t ∈ Finset.range (j + 1),
          trinomialC σ d a b k j t * trinomialM σ d a b l (k - (j : ℤ) * d + t) =
        (∑ t ∈ Finset.range (j + 1), fa t) + (∑ t ∈ Finset.range (j + 1), fb t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [trinomialM_rec σ hd a b l (by omega)]
      have h1 : k - (j : ℤ) * d + t - d = k - ((j + 1 : ℕ) : ℤ) * d + t := by
        push_cast; ring
      have h2 : k - ((j + 1 : ℕ) : ℤ) * d + t + 1 =
          k - ((j + 1 : ℕ) : ℤ) * d + ((t + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1, h2]
      dsimp [fa, fb]
      ring
    have hext : ∑ t ∈ Finset.range (j + 1), fa t = ∑ t ∈ Finset.range (j + 2), fa t := by
      symm
      rw [Finset.sum_range_succ]
      simp [fa, trinomialC_eq_zero_of_gt σ d a b k (Nat.lt_succ_self j)]
    rw [hsplit, hext, Finset.sum_range_succ', Finset.sum_range_succ' (n := j + 1)]
    have h0 : fa 0 = trinomialC σ d a b k (j + 1) 0 *
        trinomialM σ d a b l (k - ((j + 1 : ℕ) : ℤ) * d + (0 : ℕ)) := by
      simp [fa, trinomialC_succ_zero]
    have hrest :
        (∑ t ∈ Finset.range (j + 1), fa (t + 1)) + (∑ t ∈ Finset.range (j + 1), fb t) =
        ∑ t ∈ Finset.range (j + 1),
          trinomialC σ d a b k (j + 1) (t + 1) *
            trinomialM σ d a b l (k - ((j + 1 : ℕ) : ℤ) * d + ((t + 1 : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [fa, fb]
      rw [trinomialC_succ_succ]
      have hexp : k - (j : ℤ) * d + ((t : ℤ) + 1) - 1 = k - (j : ℤ) * d + t := by ring
      rw [hexp]; ring
    rw [add_right_comm, hrest, h0]

/-- General multi-index composition sum expressing `c_{m, t}^k` for arbitrary `k : ℤ` and
`t ≤ m`. -/
def trinomialCSum (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (m t : ℕ) : E :=
  ∑ i ∈ (Fintype.piFinset fun _ : Fin (t + 1) => Finset.range (m - t + 1)).filter
      (fun i => ∑ u, i u = m - t),
    (∏ u : Fin (t + 1),
      ∏ r ∈ Finset.Icc 1 (i u),
        (σ ^ (k - (((∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 < u.1), i w : ℕ) : ℤ) +
          (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1)) a) *
    (∏ u : Fin t,
      (σ ^ (k - (((∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 ≤ u.1), i w : ℕ) : ℤ) +
        (u.1 : ℤ)) * d + (u.1 : ℤ) - 1)) b)

lemma trinomialCSum_def (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (m t : ℕ) :
    trinomialCSum σ d a b k m t =
      ∑ i ∈ (Fintype.piFinset fun _ : Fin (t + 1) => Finset.range (m - t + 1)).filter
          (fun i => ∑ u, i u = m - t),
        (∏ u : Fin (t + 1),
          ∏ r ∈ Finset.Icc 1 (i u),
            (σ ^ (k - (((∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 < u.1),
              i w : ℕ) : ℤ) + (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1)) a) *
        (∏ u : Fin t,
          (σ ^ (k - (((∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 ≤ u.1),
            i w : ℕ) : ℤ) + (u.1 : ℤ)) * d + (u.1 : ℤ) - 1)) b) := by rfl

private def compIndexSet (m t : ℕ) : Finset (Fin (t + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (t + 1) => Finset.range (m - t + 1)).filter
    (fun i => ∑ u, i u = m - t)

private lemma mem_compIndexSet_iff {m t : ℕ} {i : Fin (t + 1) → ℕ} :
    i ∈ compIndexSet m t ↔ ∑ u, i u = m - t := by
  simp only [compIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum u
  have hle : i u ≤ ∑ w : Fin (t + 1), i w :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  omega

private def prefixLt {t : ℕ} (i : Fin (t + 1) → ℕ) (u : Fin (t + 1)) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 < u.1), i w

private def prefixLe {t : ℕ} (i : Fin (t + 1) → ℕ) (u : Fin t) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 ≤ u.1), i w

private def trinomialCTerm (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (t : ℕ)
    (i : Fin (t + 1) → ℕ) : E :=
  (∏ u : Fin (t + 1),
    ∏ r ∈ Finset.Icc 1 (i u),
      (σ ^ (k - ((prefixLt i u : ℤ) + (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1)) a) *
  (∏ u : Fin t,
    (σ ^ (k - ((prefixLe i u : ℤ) + (u.1 : ℤ)) * d + (u.1 : ℤ) - 1)) b)

private lemma prefixLt_snoc {t : ℕ} (i' : Fin (t + 1) → ℕ) (c : ℕ) (u : Fin (t + 1)) :
    prefixLt (Fin.snoc (α := fun _ => ℕ) i' c) u.castSucc = prefixLt i' u := by
  unfold prefixLt
  refine Finset.sum_bij (fun w hw => ⟨w.1, by simp at hw; omega⟩) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro w hw
    refine ⟨w.castSucc, by simpa using hw, by ext; rfl⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hw
    have hlt : w.1 < t + 1 := lt_trans hw u.isLt
    exact Fin.snoc_castSucc (α := fun _ => ℕ) c i' ⟨w.1, hlt⟩

private lemma prefixLe_snoc {t : ℕ} (i' : Fin (t + 1) → ℕ) (c : ℕ) (u : Fin t) :
    prefixLe (Fin.snoc (α := fun _ => ℕ) i' c) u.castSucc = prefixLe i' u := by
  unfold prefixLe
  refine Finset.sum_bij (fun w hw => ⟨w.1, by simp at hw; omega⟩) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro w hw
    refine ⟨w.castSucc, by simpa using hw, by ext; rfl⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hw
    have hlt : w.1 < t + 1 := by omega
    exact Fin.snoc_castSucc (α := fun _ => ℕ) c i' ⟨w.1, hlt⟩

private lemma prefixLe_snoc_last {t : ℕ} (i' : Fin (t + 1) → ℕ) (c : ℕ) :
    prefixLe (Fin.snoc (α := fun _ => ℕ) i' c) (Fin.last t) = ∑ w : Fin (t + 1), i' w := by
  unfold prefixLe
  refine Finset.sum_bij (fun w hw => ⟨w.1, by simp at hw; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro w₁ _ w₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro w _
    refine ⟨w.castSucc, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castSucc, Fin.val_last]; omega, by ext; rfl⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hw
    have hlt : w.1 < t + 1 := by omega
    exact Fin.snoc_castSucc (α := fun _ => ℕ) c i' ⟨w.1, hlt⟩

private lemma prefixLt_update_last {t : ℕ} (i' : Fin (t + 2) → ℕ) (c : ℕ) (u : Fin (t + 2)) :
    prefixLt (Function.update i' (Fin.last (t + 1)) c) u = prefixLt i' u := by
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hne : w ≠ Fin.last (t + 1) := fun h => by subst h; simp at hw; omega
  exact Function.update_of_ne hne c i'

private lemma prefixLe_update_last {t : ℕ} (i' : Fin (t + 2) → ℕ) (c : ℕ) (u : Fin (t + 1)) :
    prefixLe (Function.update i' (Fin.last (t + 1)) c) u = prefixLe i' u := by
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hne : w ≠ Fin.last (t + 1) := fun h => by subst h; simp at hw; omega
  exact Function.update_of_ne hne c i'

private lemma prefixLt_last_add_last {t : ℕ} (i' : Fin (t + 2) → ℕ) :
    prefixLt i' (Fin.last (t + 1)) + i' (Fin.last (t + 1)) = ∑ w : Fin (t + 2), i' w := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  unfold prefixLt
  refine Finset.sum_bij (fun w hw => ⟨w.1, by simp at hw; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro w₁ _ w₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro w _
    refine ⟨w.castSucc, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castSucc, Fin.val_last]; exact w.isLt, by ext; rfl⟩
  · intro w hw; congr 1

private lemma trinomialCTerm_snoc_zero (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ)
    {m t : ℕ} (ht : t ≤ m) (i' : Fin (t + 1) → ℕ) (hi' : ∑ u, i' u = m - t) :
    trinomialCTerm σ d a b k (t + 1) (Fin.snoc (α := fun _ => ℕ) i' 0) =
      trinomialCTerm σ d a b k t i' * (σ ^ (k - (m : ℤ) * d + t - 1)) b := by
  unfold trinomialCTerm
  have ha :
      (∏ u : Fin (t + 2), ∏ r ∈ Finset.Icc 1 (Fin.snoc (α := fun _ => ℕ) i' 0 u),
        (σ ^ (k - ((prefixLt (Fin.snoc (α := fun _ => ℕ) i' 0) u : ℤ) +
          (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1)) a) =
      ∏ u : Fin (t + 1), ∏ r ∈ Finset.Icc 1 (i' u),
        (σ ^ (k - ((prefixLt i' u : ℤ) + (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1)) a := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    have hempty : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.prod_empty, mul_one]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Fin.snoc_castSucc, prefixLt_snoc]
    rfl
  have hb :
      (∏ u : Fin (t + 1),
        (σ ^ (k - ((prefixLe (Fin.snoc (α := fun _ => ℕ) i' 0) u : ℤ) +
          (u.1 : ℤ)) * d + (u.1 : ℤ) - 1)) b) =
      (∏ u : Fin t,
        (σ ^ (k - ((prefixLe i' u : ℤ) + (u.1 : ℤ)) * d + (u.1 : ℤ) - 1)) b) *
      (σ ^ (k - (m : ℤ) * d + t - 1)) b := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [prefixLe_snoc]; rfl
    · rw [prefixLe_snoc_last, hi', Fin.val_last]
      have hmt : ((m - t : ℕ) : ℤ) + (t : ℤ) = (m : ℤ) := by omega
      rw [hmt]
  rw [ha, hb]; ring

private lemma trinomialCTerm_update_succ (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ)
    {m t : ℕ} (ht : t + 1 ≤ m) (i' : Fin (t + 2) → ℕ) (hi' : ∑ u, i' u = m - (t + 1)) :
    trinomialCTerm σ d a b k (t + 1)
        (Function.update i' (Fin.last (t + 1)) (i' (Fin.last (t + 1)) + 1)) =
      trinomialCTerm σ d a b k (t + 1) i' * (σ ^ (k - (m : ℤ) * d + t)) a := by
  set i := Function.update i' (Fin.last (t + 1)) (i' (Fin.last (t + 1)) + 1)
  unfold trinomialCTerm
  have hb :
      (∏ u : Fin (t + 1), (σ ^ (k - ((prefixLe i u : ℤ) + (u.1 : ℤ)) * d + (u.1 : ℤ) - 1)) b) =
      ∏ u : Fin (t + 1), (σ ^ (k - ((prefixLe i' u : ℤ) + (u.1 : ℤ)) * d + (u.1 : ℤ) - 1)) b :=
    Finset.prod_congr rfl fun u _ => by rw [prefixLe_update_last]
  have ha :
      (∏ u : Fin (t + 2), ∏ r ∈ Finset.Icc 1 (i u),
        (σ ^ (k - ((prefixLt i u : ℤ) + (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1)) a) =
      (∏ u : Fin (t + 2), ∏ r ∈ Finset.Icc 1 (i' u),
        (σ ^ (k - ((prefixLt i' u : ℤ) + (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1)) a) *
      (σ ^ (k - (m : ℤ) * d + t)) a := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (n := t + 1)]
    have hinit :
        (∏ u : Fin (t + 1), ∏ r ∈ Finset.Icc 1 (i u.castSucc),
          (σ ^ (k - ((prefixLt i u.castSucc : ℤ) + (u.castSucc.1 : ℤ) + (r : ℤ) - 1) * d +
            (u.castSucc.1 : ℤ) - 1)) a) =
        ∏ u : Fin (t + 1), ∏ r ∈ Finset.Icc 1 (i' u.castSucc),
          (σ ^ (k - ((prefixLt i' u.castSucc : ℤ) + (u.castSucc.1 : ℤ) + (r : ℤ) - 1) * d +
            (u.castSucc.1 : ℤ) - 1)) a := by
      refine Finset.prod_congr rfl fun u _ => ?_
      have hiu : i u.castSucc = i' u.castSucc :=
        Function.update_of_ne (Fin.castSucc_ne_last u) _ i'
      rw [hiu]
      exact Finset.prod_congr rfl fun r _ => by rw [prefixLt_update_last]
    have hlast :
        (∏ r ∈ Finset.Icc 1 (i (Fin.last (t + 1))),
          (σ ^ (k - ((prefixLt i (Fin.last (t + 1)) : ℤ) + ((Fin.last (t + 1)).1 : ℤ) +
            (r : ℤ) - 1) * d + ((Fin.last (t + 1)).1 : ℤ) - 1)) a) =
        (∏ r ∈ Finset.Icc 1 (i' (Fin.last (t + 1))),
          (σ ^ (k - ((prefixLt i' (Fin.last (t + 1)) : ℤ) + ((Fin.last (t + 1)).1 : ℤ) +
            (r : ℤ) - 1) * d + ((Fin.last (t + 1)).1 : ℤ) - 1)) a) *
        (σ ^ (k - (m : ℤ) * d + t)) a := by
      rw [show i (Fin.last (t + 1)) = i' (Fin.last (t + 1)) + 1 from
        Function.update_self (Fin.last (t + 1)) _ i', Finset.prod_Icc_succ_top (by omega)]
      congr 1
      · exact Finset.prod_congr rfl fun r _ => by rw [prefixLt_update_last]
      · rw [prefixLt_update_last, Fin.val_last]
        have hsum := prefixLt_last_add_last i'
        rw [hi'] at hsum
        have hexp :
            k - ((prefixLt i' (Fin.last (t + 1)) : ℤ) + ((t + 1 : ℕ) : ℤ) +
              ((i' (Fin.last (t + 1)) + 1 : ℕ) : ℤ) - 1) * d + ((t + 1 : ℕ) : ℤ) - 1 =
            k - (m : ℤ) * d + t := by
          have h1 : (prefixLt i' (Fin.last (t + 1)) : ℤ) + (i' (Fin.last (t + 1)) : ℤ) =
              ((m - (t + 1) : ℕ) : ℤ) := by exact_mod_cast hsum
          have h2 : ((m - (t + 1) : ℕ) : ℤ) + ((t + 1 : ℕ) : ℤ) = (m : ℤ) := by omega
          push_cast at h1 h2 ⊢
          linear_combination (-(h1 + h2)) * (d : ℤ)
        rw [hexp]
    rw [hinit, hlast]; ring
  rw [ha, hb]; ring

/-- Identification of the recursively defined coefficient `c_{m, t}^k` with the explicit
multi-index sum `trinomialCSum` for all `t ≤ m`. -/
theorem trinomialC_eq_csum (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ)
    {m t : ℕ} (ht : t ≤ m) :
    trinomialC σ d a b k m t = trinomialCSum σ d a b k m t := by
  induction m generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    rw [trinomialC_zero, trinomialCSum_def]
    have hset : compIndexSet 0 0 = {fun _ => 0} := by
      ext i
      simp only [mem_compIndexSet_iff, Nat.sub_self, Finset.mem_singleton]
      exact ⟨fun h0 => funext fun u => by fin_cases u; simpa using h0, fun h => by subst h; rfl⟩
    change (if (0 : ℕ) = 0 then (1 : E) else 0) =
      ∑ i ∈ compIndexSet 0 0, trinomialCTerm σ d a b k 0 i
    rw [hset, Finset.sum_singleton]
    simp [trinomialCTerm]
  | succ m ih =>
    cases t with
    | zero =>
      rw [trinomialC_zero_eq_prod, trinomialCSum_def]
      have hset : compIndexSet (m + 1) 0 = {fun _ => m + 1} := by
        ext i
        simp only [mem_compIndexSet_iff, Nat.sub_zero, Finset.mem_singleton]
        exact ⟨fun h => funext fun u => by fin_cases u; simpa using h, fun h => by subst h; rfl⟩
      change _ = ∑ i ∈ compIndexSet (m + 1) 0, trinomialCTerm σ d a b k 0 i
      rw [hset, Finset.sum_singleton]
      simp only [trinomialCTerm, Fin.prod_univ_zero, mul_one]
      rw [Fin.prod_univ_one]
      have hplt0 : prefixLt (fun _ : Fin 1 => m + 1) 0 = 0 := by
        simp [prefixLt]
      rw [hplt0]
      refine Finset.prod_bij (fun j₀ _ => j₀ + 1) ?_ ?_ ?_ ?_
      · intro j₀ hj₀; simp only [Finset.mem_range] at hj₀; simp only [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro r hr; simp only [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j₀ _; congr 1; simp
    | succ t =>
      rw [trinomialC_succ_succ, trinomialCSum_def]
      change _ = ∑ i ∈ compIndexSet (m + 1) (t + 1), trinomialCTerm σ d a b k (t + 1) i
      rw [← Finset.sum_filter_add_sum_filter_not (compIndexSet (m + 1) (t + 1))
        (fun i => i (Fin.last (t + 1)) ≠ 0)]
      have hpart0 :
          ∑ i ∈ (compIndexSet (m + 1) (t + 1)).filter (fun i => ¬ i (Fin.last (t + 1)) ≠ 0),
            trinomialCTerm σ d a b k (t + 1) i =
          trinomialC σ d a b k m t * (σ ^ (k - (m : ℤ) * d + t - 1)) b := by
        rw [ih (by omega), trinomialCSum_def, Finset.sum_mul]
        change _ = ∑ i' ∈ compIndexSet m t,
          trinomialCTerm σ d a b k t i' * (σ ^ (k - (m : ℤ) * d + t - 1)) b
        refine (Finset.sum_bij (fun i' _ => Fin.snoc (α := fun _ => ℕ) i' 0) ?_ ?_ ?_ ?_).symm
        · intro i' hi'
          rw [mem_compIndexSet_iff] at hi'
          simp only [Finset.mem_filter, mem_compIndexSet_iff, not_not, Fin.snoc_last, and_true]
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, hi']
        · intro i₁ _ i₂ _ h
          ext u; simpa [Fin.snoc_castSucc] using congrFun h u.castSucc
        · intro i hi
          simp only [Finset.mem_filter, mem_compIndexSet_iff, not_not] at hi
          refine ⟨fun u => i u.castSucc, ?_, ?_⟩
          · rw [mem_compIndexSet_iff]
            have hsum := hi.1
            rw [Fin.sum_univ_castSucc, hi.2, add_zero] at hsum
            simpa using hsum
          · ext u
            refine Fin.lastCases ?_ (fun v => by simp [Fin.snoc_castSucc]) u
            simp [Fin.snoc_last, hi.2]
        · intro i' hi'
          rw [mem_compIndexSet_iff] at hi'
          exact (trinomialCTerm_snoc_zero σ d a b k (by omega) i' hi').symm
      have hpart1 :
          ∑ i ∈ (compIndexSet (m + 1) (t + 1)).filter (fun i => i (Fin.last (t + 1)) ≠ 0),
            trinomialCTerm σ d a b k (t + 1) i =
          trinomialC σ d a b k m (t + 1) * (σ ^ (k - (m : ℤ) * d + t)) a := by
        by_cases htm : t + 1 ≤ m
        · rw [ih htm, trinomialCSum_def, Finset.sum_mul]
          change _ = ∑ i' ∈ compIndexSet m (t + 1),
            trinomialCTerm σ d a b k (t + 1) i' * (σ ^ (k - (m : ℤ) * d + t)) a
          refine (Finset.sum_bij
            (fun i' _ => Function.update i' (Fin.last (t + 1)) (i' (Fin.last (t + 1)) + 1))
            ?_ ?_ ?_ ?_).symm
          · intro i' hi'
            rw [mem_compIndexSet_iff] at hi'
            simp only [Finset.mem_filter, mem_compIndexSet_iff, Function.update_self, ne_eq,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, and_true]
            rw [Fin.sum_univ_castSucc, Function.update_self]
            have hinit :
                ∑ u : Fin (t + 1),
                  Function.update i' (Fin.last (t + 1)) (i' (Fin.last (t + 1)) + 1) u.castSucc =
                ∑ u : Fin (t + 1), i' u.castSucc :=
              Finset.sum_congr rfl fun u _ => Function.update_of_ne (Fin.castSucc_ne_last u) _ i'
            rw [hinit, ← add_assoc, ← Fin.sum_univ_castSucc, hi']
            omega
          · intro i₁ _ i₂ _ h
            ext u
            refine Fin.lastCases ?_ ?_ u
            · have := congrFun h (Fin.last (t + 1))
              simp only [Function.update_self] at this; omega
            · intro v
              simpa [Function.update_of_ne (Fin.castSucc_ne_last v)] using congrFun h v.castSucc
          · intro i hi
            simp only [Finset.mem_filter, mem_compIndexSet_iff] at hi
            refine ⟨Function.update i (Fin.last (t + 1)) (i (Fin.last (t + 1)) - 1), ?_, ?_⟩
            · rw [mem_compIndexSet_iff, Fin.sum_univ_castSucc, Function.update_self]
              have hinit :
                  ∑ u : Fin (t + 1),
                    Function.update i (Fin.last (t + 1)) (i (Fin.last (t + 1)) - 1) u.castSucc =
                  ∑ u : Fin (t + 1), i u.castSucc :=
                Finset.sum_congr rfl fun u _ => Function.update_of_ne (Fin.castSucc_ne_last u) _ i
              rw [hinit]
              have hsum := hi.1
              rw [Fin.sum_univ_castSucc] at hsum
              have hpos : 1 ≤ i (Fin.last (t + 1)) := Nat.pos_of_ne_zero hi.2
              omega
            · ext u
              refine Fin.lastCases ?_ (fun v => by simp) u
              simp only [Function.update_self]
              have hpos : 1 ≤ i (Fin.last (t + 1)) := Nat.pos_of_ne_zero hi.2
              omega
          · intro i' hi'
            rw [mem_compIndexSet_iff] at hi'
            exact (trinomialCTerm_update_succ σ d a b k htm i' hi').symm
        · rw [trinomialC_eq_zero_of_gt σ d a b k (by omega), zero_mul]
          refine Finset.sum_eq_zero fun i hi => ?_
          simp only [Finset.mem_filter, mem_compIndexSet_iff] at hi
          have hsum0 : ∑ u : Fin (t + 2), i u = 0 := by rw [hi.1]; omega
          have hle : i (Fin.last (t + 1)) ≤ ∑ u : Fin (t + 2), i u :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
      rw [hpart1, hpart0]

/-- Specialization of the multi-index expansion at `j = d - 1` and
`k = d * (d - 2) + g + 1`, recovering `trinomialClosedSum`. -/
theorem trinomialC_eq_closedSum (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) (g : ℕ) (a b : E)
    {t : ℕ} (ht : t ≤ d - 1) :
    trinomialC σ d a b ((d * (d - 2) + g + 1 : ℕ) : ℤ) (d - 1) t =
      trinomialClosedSum σ d g a b t := by
  rw [trinomialC_eq_csum σ d a b _ ht, trinomialCSum_def, trinomialClosedSum_def]
  have hrange : d - 1 - t + 1 = d - t := by omega
  rw [hrange]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hi
  have hsum : ∑ u : Fin (t + 1), i u = d - 1 - t := hi.2
  congr 1
  · refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    set p := ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 < u.1), i w
    have hplt_le : p + i u ≤ ∑ w : Fin (t + 1), i w := by
      have hdisj : Disjoint (Finset.univ.filter (fun w : Fin (t + 1) => w.1 < u.1)) {u} := by
        simp [Finset.disjoint_singleton_right]
      calc
        p + i u = ∑ w ∈ (Finset.univ.filter (fun w : Fin (t + 1) => w.1 < u.1)) ∪ {u}, i w := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ w : Fin (t + 1), i w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hbound : p + r + u.1 ≤ d - 1 := by
      have hu : u.1 ≤ t := by omega
      omega
    have hexp :
        ((d * (d - 2) + g + 1 : ℕ) : ℤ) - ((p : ℤ) + (u.1 : ℤ) + (r : ℤ) - 1) * d + (u.1 : ℤ) - 1 =
          ((d * (d - 1 - p - r - u.1) + g + u.1 : ℕ) : ℤ) := by
      have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
      have hsub : ((d - 1 - p - r - u.1 : ℕ) : ℤ) = (d : ℤ) - 1 - p - r - u.1 := by omega
      push_cast; rw [hd2, hsub]; ring
    rw [hexp, zpow_natCast]
  · refine Finset.prod_congr rfl fun u _ => ?_
    set p := ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 1) => w.1 ≤ u.1), i w
    have hple_le : p ≤ ∑ w : Fin (t + 1), i w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hbound : p + u.1 ≤ d - 2 := by
      have hu : u.1 + 1 ≤ t := u.isLt
      omega
    have hexp :
        ((d * (d - 2) + g + 1 : ℕ) : ℤ) - ((p : ℤ) + (u.1 : ℤ)) * d + (u.1 : ℤ) - 1 =
          ((d * (d - 2 - p - u.1) + u.1 + g : ℕ) : ℤ) := by
      have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
      have hsub : ((d - 2 - p - u.1 : ℕ) : ℤ) = (d : ℤ) - 2 - p - u.1 := by omega
      push_cast; rw [hd2, hsub]; ring
    rw [hexp, zpow_natCast]

end ExpansionCoefficients

section PascalFactorization

private lemma comm_shift (σ : E ≃ₐ[F] E) {d : ℕ} {a b : E}
    (hcomm : (σ ^ d) a * b = σ a * (σ ^ d) b) (m : ℤ) :
    (σ ^ (m + d)) a * (σ ^ m) b = (σ ^ (m + 1)) a * (σ ^ (m + d)) b := by
  have h := congrArg (σ ^ m) hcomm
  simp only [map_mul] at h
  have h1 : (σ ^ m) ((σ ^ d) a) = (σ ^ (m + d)) a := by
    rw [zpow_add, zpow_natCast, AlgEquiv.mul_apply]
  have h2 : (σ ^ m) (σ a) = (σ ^ (m + 1)) a := by
    rw [zpow_add, zpow_one, AlgEquiv.mul_apply]
  have h3 : (σ ^ m) ((σ ^ d) b) = (σ ^ (m + d)) b := by
    rw [zpow_add, zpow_natCast, AlgEquiv.mul_apply]
  rw [h1, h2, h3] at h
  exact h

private lemma trinomialZ_succ_of_lt_succ (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ)
    {j i : ℕ} (hi : i < j + 1) :
    trinomialZ σ d a b k (j + 1) i =
      trinomialZ σ d a b k j i * (σ ^ (k - (j : ℤ) * d + i - 1)) a := by
  cases i with
  | zero => rw [trinomialZ_succ_zero]; simp
  | succ i => exact trinomialZ_succ_of_lt σ d a b k (Nat.succ_pos i) hi

/-- Under the commutation relation `a^{\sigma^d} b = a^\sigma b^{\sigma^d}`, the two paths
into `(j + 1, i)` produce identical `z`-weights for every `0 < i < j + 1`. -/
theorem trinomialZ_comm_step (σ : E ≃ₐ[F] E) {d : ℕ} {a b : E}
    (hcomm : (σ ^ d) a * b = σ a * (σ ^ d) b) (k : ℤ) {j i : ℕ}
    (hi0 : 0 < i) (hij : i < j + 1) :
    trinomialZ σ d a b k j i * (σ ^ (k - (j : ℤ) * d + i - 1)) a =
      trinomialZ σ d a b k j (i - 1) * (σ ^ (k - (j : ℤ) * d + i - 2)) b := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases htop : i = j + 1
    · subst htop
      rw [trinomialZ_succ_self, Nat.add_sub_cancel,
        trinomialZ_succ_of_lt_succ σ d a b k (Nat.lt_succ_self j)]
      have hshift := comm_shift σ hcomm (k - ((j + 1 : ℕ) : ℤ) * d + j - 1)
      have he1 : k - ((j + 1 : ℕ) : ℤ) * d + j - 1 + d = k - (j : ℤ) * d + j - 1 := by
        push_cast; ring
      have he2 : k - ((j + 1 : ℕ) : ℤ) * d + j - 1 + 1 =
          k - ((j + 1 : ℕ) : ℤ) * d + ((j + 1 : ℕ) : ℤ) - 1 := by
        push_cast; ring
      have he3 : k - ((j + 1 : ℕ) : ℤ) * d + ((j + 1 : ℕ) : ℤ) - 2 =
          k - ((j + 1 : ℕ) : ℤ) * d + j - 1 := by
        push_cast; ring
      rw [he1, he2] at hshift
      rw [he3]
      linear_combination -(trinomialZ σ d a b k j j) * hshift
    · have hij' : i < j + 1 := by omega
      rw [trinomialZ_succ_of_lt σ d a b k hi0 hij', ih hi0 hij',
        trinomialZ_succ_of_lt_succ σ d a b k (by omega)]
      have hshift := comm_shift σ hcomm (k - ((j + 1 : ℕ) : ℤ) * d + i - 2)
      have he1 : k - ((j + 1 : ℕ) : ℤ) * d + i - 2 + d = k - (j : ℤ) * d + i - 2 := by
        push_cast; ring
      have he2 : k - ((j + 1 : ℕ) : ℤ) * d + i - 2 + 1 =
          k - ((j + 1 : ℕ) : ℤ) * d + i - 1 := by
        push_cast; ring
      have he3 : k - (j : ℤ) * d + ((i - 1 : ℕ) : ℤ) - 1 = k - (j : ℤ) * d + i - 2 := by
        have : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
        omega
      rw [he1, he2] at hshift
      rw [he3]
      linear_combination -(trinomialZ σ d a b k j (i - 1)) * hshift

/-- Right-step recursion for `trinomialZ` valid for all `1 ≤ i ≤ j + 1`. -/
theorem trinomialZ_succ_eq_right (σ : E ≃ₐ[F] E) {d : ℕ} {a b : E}
    (hcomm : (σ ^ d) a * b = σ a * (σ ^ d) b) (k : ℤ) {j i : ℕ}
    (hi0 : 0 < i) (hij : i ≤ j + 1) :
    trinomialZ σ d a b k (j + 1) i =
      trinomialZ σ d a b k j (i - 1) * (σ ^ (k - (j : ℤ) * d + i - 2)) b := by
  by_cases hlt : i < j + 1
  · rw [trinomialZ_succ_of_lt σ d a b k hi0 hlt]
    exact trinomialZ_comm_step σ hcomm k hi0 hlt
  · have heq : i = j + 1 := by omega
    subst heq
    rw [trinomialZ_succ_self, Nat.add_sub_cancel]
    have hexp : k - (j : ℤ) * d + ((j + 1 : ℕ) : ℤ) - 2 = k - (j : ℤ) * d + j - 1 := by
      push_cast; ring
    rw [hexp]

/-- Under `a^{\sigma^d} b = a^\sigma b^{\sigma^d}`, every expansion coefficient factors as
`c_{j, i}^k = (Nat.choose j i : E) * z_{j, i}^k`. -/
theorem trinomialC_eq_choose_mul_trinomialZ (σ : E ≃ₐ[F] E) {d : ℕ} {a b : E}
    (hcomm : (σ ^ d) a * b = σ a * (σ ^ d) b) (k : ℤ) (j i : ℕ) :
    trinomialC σ d a b k j i = (Nat.choose j i : E) * trinomialZ σ d a b k j i := by
  induction j generalizing i with
  | zero =>
    cases i <;> simp
  | succ j ih =>
    cases i with
    | zero =>
      rw [trinomialC_succ_zero, trinomialZ_succ_zero, ih 0]; simp
    | succ i =>
      rw [trinomialC_succ_succ, ih (i + 1), ih i]
      by_cases hlt : i + 1 < j + 1
      · have hleft :
            trinomialZ σ d a b k j (i + 1) * (σ ^ (k - (j : ℤ) * d + i)) a =
              trinomialZ σ d a b k (j + 1) (i + 1) := by
          rw [trinomialZ_succ_of_lt σ d a b k (Nat.succ_pos i) hlt]
          have hexp : k - (j : ℤ) * d + ((i + 1 : ℕ) : ℤ) - 1 = k - (j : ℤ) * d + i := by
            push_cast; ring
          rw [hexp]
        have hright :
            trinomialZ σ d a b k j i * (σ ^ (k - (j : ℤ) * d + i - 1)) b =
              trinomialZ σ d a b k (j + 1) (i + 1) := by
          rw [trinomialZ_succ_eq_right σ hcomm k (Nat.succ_pos i) (by omega),
            Nat.succ_sub_one]
          have hexp : k - (j : ℤ) * d + ((i + 1 : ℕ) : ℤ) - 2 = k - (j : ℤ) * d + i - 1 := by
            push_cast; ring
          rw [hexp]
        rw [mul_assoc, hleft, mul_assoc, hright, ← add_mul, ← Nat.cast_add,
          add_comm (Nat.choose j (i + 1)), ← Nat.choose_succ_succ]
      · by_cases heq : i + 1 = j + 1
        · obtain rfl : i = j := by omega
          rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i), Nat.cast_zero, zero_mul,
            zero_mul, zero_add, Nat.choose_self, Nat.choose_self, Nat.cast_one, one_mul,
            one_mul, trinomialZ_succ_self]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
            Nat.choose_eq_zero_of_lt (by omega)]
          simp

/-- Pascal-form expansion of `M_{l, k}` under `a^{\sigma^d} b = a^\sigma b^{\sigma^d}`:
for `d ≥ 3` and `j ≤ (k - 1) / d + 1`,
`M_{l, k} = ∑ i ∈ range (j + 1), (Nat.choose j i : E) * z_{j, i}^k * M_{l, k - j * d + i}`. -/
theorem trinomialM_eq_sum_choose_trinomialZ (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 3 ≤ d) {a b : E}
    (hcomm : (σ ^ d) a * b = σ a * (σ ^ d) b) (l : Fin d) (k : ℤ) (j : ℕ)
    (hj : (j : ℤ) ≤ (k - 1) / d + 1) :
    trinomialM σ d a b l k =
      ∑ i ∈ Finset.range (j + 1),
        (Nat.choose j i : E) * trinomialZ σ d a b k j i *
          trinomialM σ d a b l (k - (j : ℤ) * d + i) := by
  have hd_pos : (0 : ℤ) < d := by omega
  have hmul : ((k - 1) / d) * d ≤ k - 1 := Int.ediv_mul_le (k - 1) hd_pos.ne'
  have hkj : ((j : ℤ) - 1) * d < k := by
    have h1 : ((j : ℤ) - 1) * d ≤ ((k - 1) / d) * d :=
      mul_le_mul_of_nonneg_right (by omega) hd_pos.le
    omega
  rw [trinomialM_eq_sum_trinomialC σ hd a b l k j hkj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trinomialC_eq_choose_mul_trinomialZ σ hcomm k j i]

end PascalFactorization

end Papers.arxiv_2012_14861
