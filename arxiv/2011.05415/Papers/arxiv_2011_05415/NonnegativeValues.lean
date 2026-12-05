module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, "A note on $p$-adic denseness
   of quotients of values of quadratic forms", arXiv:2011.05415,
   https://arxiv.org/abs/2011.05415. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05415.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quotients of Nonnegative Values of Quadratic Forms (`arXiv:2011.05415`)

Formalization of Section 3 (`main.tex`, lines 173–200) of
Piotr Miska, *A note on $p$-adic denseness of quotients of values of quadratic forms*
(`arXiv:2011.05415`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a quadratic form $Q$ over $\mathbb{Z}$ (or $\mathbb{Q}$) in $n$ variables and a prime $p$,
this module proves that if $Q$ represents at least one positive integer on $\mathbb{Z}^n$ (or
$\mathbb{N}^n$), then every ratio in $R(Q(\mathbb{Z}^n))$ (respectively $R(Q(\mathbb{N}^n))$) lies
in the $p$-adic closure of $R(\mathbb{N}_+ \cap Q(\mathbb{Z}^n))$ (respectively
$R(\mathbb{N}_+ \cap Q(\mathbb{N}^n))$), via the quadratic perturbation
$x \mapsto x + p^k z$ (combined with denominator-clearing scaling $x \mapsto m x$ for rational
coefficients). Consequently, the $p$-adic denseness of the quotient set of nonnegative or positive
integer values of $Q$ is equivalent to the $p$-adic denseness of the full quotient set together
with the existence of at least one represented positive integer.

Note: we omit the paper's assumption $n > 0$ from all equivalences, since when $n = 0$ both sides
of every equivalence are false (`Set.range Q = {0}` has empty ratio set and empty positive
intersection), so the stated equivalences hold unconditionally for all $n : \mathbb{N}$.

## Main declarations

* `ratioSet_int_subset_closure_pos`, `ratioSet_nat_subset_closure_pos`: $p$-adic closure
  inclusions $R(Q(\mathbb{Z}^n)) \subseteq \overline{R(\mathbb{N}_+ \cap Q(\mathbb{Z}^n))}$ and
  $R(Q(\mathbb{N}^n)) \subseteq \overline{R(\mathbb{N}_+ \cap Q(\mathbb{N}^n))}$ for integral
  quadratic forms.
* `dense_ratioSet_pos_int_iff`, `dense_ratioSet_nonneg_int_iff`, `dense_ratioSet_pos_nat_iff`,
  `dense_ratioSet_nonneg_nat_iff`: characterization of $p$-adic denseness of quotient sets of
  nonnegative and positive integer values of an integral quadratic form on $\mathbb{Z}^n$ and
  $\mathbb{N}^n$.
* `ratioSet_rat_int_subset_closure_pos`, `ratioSet_rat_nat_subset_closure_pos`: $p$-adic closure
  inclusions for rational quadratic forms using denominator-clearing scaling.
* `dense_ratioSet_pos_rat_int_iff`, `dense_ratioSet_nonneg_rat_int_iff`,
  `dense_ratioSet_pos_rat_nat_iff`, `dense_ratioSet_nonneg_rat_nat_iff`: extension of the
  denseness characterization to quadratic forms with rational coefficients.

## Source correspondence

* Section 3 (`main.tex`, lines 173–200):
  * Theorem 2 (, lines 177–192): `ratioSet_int_subset_closure_pos`,
    `ratioSet_nat_subset_closure_pos`, `dense_ratioSet_pos_int_iff`,
    `dense_ratioSet_nonneg_int_iff`, `dense_ratioSet_pos_nat_iff`,
    `dense_ratioSet_nonneg_nat_iff`.
  * Remark 3 (lines 198–200): `ratioSet_rat_int_subset_closure_pos`,
    `ratioSet_rat_nat_subset_closure_pos`, `dense_ratioSet_pos_rat_int_iff`,
    `dense_ratioSet_nonneg_rat_int_iff`, `dense_ratioSet_pos_rat_nat_iff`,
    `dense_ratioSet_nonneg_rat_nat_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_05415

/-! ### Quadratic perturbation and $p$-adic approximation helpers -/

section PerturbationHelpers

private lemma quad_add_smul {R : Type*} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x z : Fin n → R) (t : R) :
    Q (x + t • z) = Q x + t * QuadraticMap.polar Q x z + t ^ 2 * Q z := by
  rw [QuadraticMap.map_add Q, QuadraticMap.polar_smul_right, Q.map_smul, smul_eq_mul, smul_eq_mul,
    ← sq]
  ring

private lemma eventually_pos_quad_pow (p : ℕ) [Fact p.Prime] (A B C : ℤ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in Filter.atTop, (0 : ℤ) < A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C := by
  rw [Filter.eventually_atTop]
  refine ⟨A.natAbs + B.natAbs + 1, fun k hk ↦ ?_⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hk_lt : k < p ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp k)
  have hN_nat : A.natAbs + B.natAbs + 1 ≤ p ^ k := le_trans hk (le_of_lt hk_lt)
  have hN : |A| + |B| + 1 ≤ (p : ℤ) ^ k := by
    have h1 : ((A.natAbs + B.natAbs + 1 : ℕ) : ℤ) ≤ ((p ^ k : ℕ) : ℤ) := by
      exact_mod_cast hN_nat
    simpa [Int.natCast_natAbs] using h1
  set N : ℤ := (p : ℤ) ^ k
  have hN1 : 1 ≤ N := by
    have := abs_nonneg A
    have := abs_nonneg B
    linarith
  have hA : -|A| ≤ A := neg_abs_le A
  have hB : -|B| ≤ B := neg_abs_le B
  have hC1 : (1 : ℤ) ≤ C := hC
  have h1 : N ^ 2 ≤ N ^ 2 * C := le_mul_of_one_le_right (sq_nonneg N) hC1
  have h2 : N * (|A| + |B| + 1) ≤ N ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hN (by linarith)
  have h3 : |A| ≤ N * |A| := le_mul_of_one_le_left (abs_nonneg A) hN1
  have h4 : -(N * |B|) ≤ N * B := by
    have : N * (-|B|) ≤ N * B := mul_le_mul_of_nonneg_left hB (by linarith)
    linarith
  linarith

private lemma tendsto_quad_pow_padic (p : ℕ) [Fact p.Prime] (A B C : ℤ) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C : ℤ) : ℚ_[p]))
      Filter.atTop (nhds (A : ℚ_[p])) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
    have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_lt_one_of_one_lt₀ hp
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow
  have hsub : ((A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C : ℤ) : ℚ_[p]) - (A : ℚ_[p]) =
      (p : ℚ_[p]) ^ k * ((B + (p : ℤ) ^ k * C : ℤ) : ℚ_[p]) := by
    push_cast
    ring
  rw [hsub, norm_mul, norm_pow, Padic.norm_p]
  calc
    ((p : ℝ)⁻¹) ^ k * ‖((B + (p : ℤ) ^ k * C : ℤ) : ℚ_[p])‖
      ≤ ((p : ℝ)⁻¹) ^ k * 1 := by
        gcongr
        exact Padic.norm_int_le_one _
    _ = ((p : ℝ)⁻¹) ^ k := mul_one _

private lemma div_mem_closure_ratioSet_of_tendsto {p : ℕ} [Fact p.Prime] {S : Set ℚ_[p]}
    {x y : ℚ_[p]} (hy0 : y ≠ 0) {u v : ℕ → ℚ_[p]}
    (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (hv : Filter.Tendsto v Filter.atTop (nhds y))
    (huS : ∀ᶠ k in Filter.atTop, u k ∈ S)
    (hvS : ∀ᶠ k in Filter.atTop, v k ∈ S)
    (hv0 : ∀ᶠ k in Filter.atTop, v k ≠ 0) :
    x / y ∈ closure (ratioSet S) := by
  refine mem_closure_of_tendsto (hu.div hv hy0) ?_
  filter_upwards [huS, hvS, hv0] with k huk hvk hvk0
  exact div_mem_ratioSet huk hvk hvk0

private lemma dense_ratioSet_pos_iff_of_subset_closure {p : ℕ} [Fact p.Prime]
    {A_pos A_all : Set ℚ_[p]} (hsub : A_pos ⊆ A_all)
    (hclos : A_pos.Nonempty → ratioSet A_all ⊆ closure (ratioSet A_pos)) :
    Dense (ratioSet A_pos) ↔ Dense (ratioSet A_all) ∧ A_pos.Nonempty := by
  constructor
  · intro hd
    refine ⟨hd.mono (ratioSet_mono hsub), ?_⟩
    obtain ⟨_, hmem⟩ := hd.nonempty
    rw [mem_ratioSet] at hmem
    obtain ⟨_, _, b, hb, -, -⟩ := hmem
    exact ⟨b, hb⟩
  · rintro ⟨hd, hne⟩
    rw [dense_iff_closure_eq] at hd ⊢
    apply Set.eq_univ_of_univ_subset
    rw [← hd]
    exact closure_minimal (hclos hne) isClosed_closure

private lemma dense_ratioSet_nonneg_iff_of_pos {p : ℕ} [Fact p.Prime]
    {A_pos A_nonneg A_all : Set ℚ_[p]}
    (hpos : A_pos ⊆ A_nonneg) (hnonneg : A_nonneg ⊆ A_all)
    (hnz : ∀ b ∈ A_nonneg, b ≠ 0 → b ∈ A_pos)
    (hclos : A_pos.Nonempty → ratioSet A_all ⊆ closure (ratioSet A_pos)) :
    Dense (ratioSet A_nonneg) ↔ Dense (ratioSet A_all) ∧ A_pos.Nonempty := by
  constructor
  · intro hd
    refine ⟨hd.mono (ratioSet_mono hnonneg), ?_⟩
    obtain ⟨_, hmem⟩ := hd.nonempty
    rw [mem_ratioSet] at hmem
    obtain ⟨_, _, b, hb, hb0, -⟩ := hmem
    exact ⟨b, hnz b hb hb0⟩
  · intro h
    have hd_pos : Dense (ratioSet A_pos) :=
      (dense_ratioSet_pos_iff_of_subset_closure (hpos.trans hnonneg) hclos).mpr h
    exact hd_pos.mono (ratioSet_mono hpos)

end PerturbationHelpers

/-! ### Integral quadratic forms on `ℤ^n` and `ℕ^n` -/

section IntegralForms

private lemma int_perturb_eq {n : ℕ} (p : ℕ) (Q : QuadraticForm ℤ (Fin n → ℤ))
    (x z : Fin n → ℤ) (k : ℕ) :
    Q (fun i ↦ x i + (p : ℤ) ^ k * z i) =
      Q x + (p : ℤ) ^ k * QuadraticMap.polar Q x z + ((p : ℤ) ^ k) ^ 2 * Q z := by
  have hvec : (fun i : Fin n ↦ x i + (p : ℤ) ^ k * z i) = x + ((p : ℤ) ^ k) • z := by
    ext i
    simp
  rw [hvec, quad_add_smul]

private lemma eventually_pos_and_tendsto_int_perturb (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) (x z : Fin n → ℤ) (hz : 0 < Q z) :
    (∀ᶠ k : ℕ in Filter.atTop, (0 : ℤ) < Q (fun i ↦ x i + (p : ℤ) ^ k * z i)) ∧
      Filter.Tendsto (fun k : ℕ ↦ (Q (fun i ↦ x i + (p : ℤ) ^ k * z i) : ℚ_[p]))
        Filter.atTop (nhds (Q x : ℚ_[p])) := by
  simp_rw [int_perturb_eq p Q x z]
  exact ⟨eventually_pos_quad_pow p (Q x) (QuadraticMap.polar Q x z) (Q z) hz,
    tendsto_quad_pow_padic p (Q x) (QuadraticMap.polar Q x z) (Q z)⟩

/-- If an integral quadratic form `Q : QuadraticForm ℤ (Fin n → ℤ)` represents a positive integer
on `ℤ^n`, then the ratio set of `Q(ℤ^n)` is contained in the `p`-adic closure of the ratio set of
`ℕ_+ ∩ Q(ℤ^n)`. -/
theorem ratioSet_int_subset_closure_pos (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ))
    (hpos : ({m : ℤ | 0 < m} ∩ Set.range Q).Nonempty) :
    ratioSet ((Int.cast : ℤ → ℚ_[p]) '' Set.range Q) ⊆
      closure (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 < m} ∩ Set.range Q))) := by
  obtain ⟨_, hz_pos, z, rfl⟩ := hpos
  intro r hr
  rw [mem_ratioSet] at hr
  rcases hr with ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, hy0, rfl⟩
  obtain ⟨hx_pos, hx_lim⟩ := eventually_pos_and_tendsto_int_perturb p Q x z hz_pos
  obtain ⟨hy_pos, hy_lim⟩ := eventually_pos_and_tendsto_int_perturb p Q y z hz_pos
  refine div_mem_closure_ratioSet_of_tendsto hy0 hx_lim hy_lim ?_ ?_ ?_
  · filter_upwards [hx_pos] with k hk
    exact ⟨_, ⟨hk, _, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    exact ⟨_, ⟨hk, _, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    exact Int.cast_ne_zero.mpr (ne_of_gt hk)

/-- The ratio set of positive integer values of `Q : QuadraticForm ℤ (Fin n → ℤ)` on `ℤ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℤ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℤ^n`. -/
theorem dense_ratioSet_pos_int_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 < m} ∩ Set.range Q))) ↔
      Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' Set.range Q)) ∧
        ({m : ℤ | 0 < m} ∩ Set.range Q).Nonempty := by
  have h := dense_ratioSet_pos_iff_of_subset_closure
    (Set.image_mono Set.inter_subset_right)
    (fun hne ↦ ratioSet_int_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty] using h

/-- The ratio set of nonnegative integer values of `Q : QuadraticForm ℤ (Fin n → ℤ)` on `ℤ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℤ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℤ^n`. -/
theorem dense_ratioSet_nonneg_int_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 ≤ m} ∩ Set.range Q))) ↔
      Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) '' Set.range Q)) ∧
        ({m : ℤ | 0 < m} ∩ Set.range Q).Nonempty := by
  have hpos_sub :
      (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 < m} ∩ Set.range Q) ⊆
        (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 ≤ m} ∩ Set.range Q) :=
    Set.image_mono (Set.inter_subset_inter_left _ (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt))
  have hnz : ∀ b ∈ (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 ≤ m} ∩ Set.range Q), b ≠ 0 →
      b ∈ (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 < m} ∩ Set.range Q) := by
    rintro _ ⟨m, ⟨hm0, hmQ⟩, rfl⟩ hne
    have hm_ne : m ≠ 0 := fun h ↦ hne (by simp [h])
    exact ⟨m, ⟨lt_of_le_of_ne hm0 (Ne.symm hm_ne), hmQ⟩, rfl⟩
  have h := dense_ratioSet_nonneg_iff_of_pos hpos_sub
    (Set.image_mono Set.inter_subset_right) hnz
    (fun hne ↦ ratioSet_int_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty] using h

/-- If an integral quadratic form `Q : QuadraticForm ℤ (Fin n → ℤ)` represents a positive integer
on `ℕ^n`, then the ratio set of `Q(ℕ^n)` is contained in the `p`-adic closure of the ratio set of
`ℕ_+ ∩ Q(ℕ^n)`. -/
theorem ratioSet_nat_subset_closure_pos (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ))
    (hpos : ({m : ℤ | 0 < m} ∩
      Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))).Nonempty) :
    ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
        Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))) ⊆
      closure (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
        ({m : ℤ | 0 < m} ∩ Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))))) := by
  obtain ⟨_, hz_pos, z, rfl⟩ := hpos
  intro r hr
  rw [mem_ratioSet] at hr
  rcases hr with ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, hy0, rfl⟩
  have hcast : ∀ (w : Fin n → ℕ) (k : ℕ),
      (fun i : Fin n ↦ ((w i + p ^ k * z i : ℕ) : ℤ)) =
        fun i : Fin n ↦ (w i : ℤ) + (p : ℤ) ^ k * (z i : ℤ) := by
    intro w k
    ext i
    push_cast
    rfl
  obtain ⟨hx_pos, hx_lim⟩ :=
    eventually_pos_and_tendsto_int_perturb p Q (fun i ↦ (x i : ℤ)) (fun i ↦ (z i : ℤ)) hz_pos
  obtain ⟨hy_pos, hy_lim⟩ :=
    eventually_pos_and_tendsto_int_perturb p Q (fun i ↦ (y i : ℤ)) (fun i ↦ (z i : ℤ)) hz_pos
  have hx_lim' : Filter.Tendsto
      (fun k : ℕ ↦ (Q (fun i ↦ ((x i + p ^ k * z i : ℕ) : ℤ)) : ℚ_[p]))
      Filter.atTop (nhds (Q (fun i ↦ (x i : ℤ)) : ℚ_[p])) := by
    simpa only [hcast x] using hx_lim
  have hy_lim' : Filter.Tendsto
      (fun k : ℕ ↦ (Q (fun i ↦ ((y i + p ^ k * z i : ℕ) : ℤ)) : ℚ_[p]))
      Filter.atTop (nhds (Q (fun i ↦ (y i : ℤ)) : ℚ_[p])) := by
    simpa only [hcast y] using hy_lim
  refine div_mem_closure_ratioSet_of_tendsto hy0 hx_lim' hy_lim' ?_ ?_ ?_
  · filter_upwards [hx_pos] with k hk
    rw [← hcast x k] at hk
    exact ⟨_, ⟨hk, fun i ↦ x i + p ^ k * z i, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    rw [← hcast y k] at hk
    exact ⟨_, ⟨hk, fun i ↦ y i + p ^ k * z i, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    rw [← hcast y k] at hk
    exact Int.cast_ne_zero.mpr (ne_of_gt hk)

/-- The ratio set of positive integer values of `Q : QuadraticForm ℤ (Fin n → ℤ)` on `ℕ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℕ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℕ^n`. -/
theorem dense_ratioSet_pos_nat_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
        ({m : ℤ | 0 < m} ∩ Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))))) ↔
      Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ))))) ∧
        ({m : ℤ | 0 < m} ∩
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))).Nonempty := by
  have h := dense_ratioSet_pos_iff_of_subset_closure
    (Set.image_mono Set.inter_subset_right)
    (fun hne ↦ ratioSet_nat_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty] using h

/-- The ratio set of nonnegative integer values of `Q : QuadraticForm ℤ (Fin n → ℤ)` on `ℕ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℕ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℕ^n`. -/
theorem dense_ratioSet_nonneg_nat_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
        ({m : ℤ | 0 ≤ m} ∩ Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))))) ↔
      Dense (ratioSet ((Int.cast : ℤ → ℚ_[p]) ''
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ))))) ∧
        ({m : ℤ | 0 < m} ∩
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))).Nonempty := by
  let S : Set ℤ := Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℤ)))
  have hpos_sub :
      (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 < m} ∩ S) ⊆
        (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 ≤ m} ∩ S) :=
    Set.image_mono (Set.inter_subset_inter_left _ (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt))
  have hnz : ∀ b ∈ (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 ≤ m} ∩ S), b ≠ 0 →
      b ∈ (Int.cast : ℤ → ℚ_[p]) '' ({m : ℤ | 0 < m} ∩ S) := by
    rintro _ ⟨m, ⟨hm0, hmS⟩, rfl⟩ hne
    have hm_ne : m ≠ 0 := fun h ↦ hne (by simp [h])
    exact ⟨m, ⟨lt_of_le_of_ne hm0 (Ne.symm hm_ne), hmS⟩, rfl⟩
  have h := dense_ratioSet_nonneg_iff_of_pos hpos_sub
    (Set.image_mono Set.inter_subset_right) hnz
    (fun hne ↦ ratioSet_nat_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty, S] using h

end IntegralForms

/-! ### Rational quadratic forms on `ℤ^n` and `ℕ^n` -/

section RationalForms

private lemma exists_int_of_den_dvd {q : ℚ} {m : ℕ} (hdvd : q.den ∣ m) :
    ∃ k : ℤ, (m : ℚ) * q = (k : ℚ) := by
  rcases hdvd with ⟨d, rfl⟩
  refine ⟨(d : ℤ) * q.num, ?_⟩
  push_cast
  have hden : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  calc
    (q.den : ℚ) * (d : ℚ) * q = (d : ℚ) * (q * (q.den : ℚ)) := by ring
    _ = (d : ℚ) * (q.num : ℚ) := by rw [hden]

private lemma sum_mem_range_intCast {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ k : ℤ, f i = (k : ℚ)) :
    ∃ k : ℤ, ∑ i ∈ s, f i = (k : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k₁, hk₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨k₂, hk₂⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact ⟨k₁ + k₂, by rw [Finset.sum_insert ha, hk₁, hk₂, Int.cast_add]⟩

private lemma exists_pos_denom_mul_mem_int {n : ℕ} (Q : QuadraticForm ℚ (Fin n → ℚ)) :
    ∃ m : ℕ, 0 < m ∧
      (∀ x : Fin n → ℤ, ∃ k : ℤ, (m : ℚ) * Q (fun i ↦ (x i : ℚ)) = (k : ℚ)) ∧
      (∀ x y : Fin n → ℤ, ∃ k : ℤ,
        (m : ℚ) * QuadraticMap.polar Q (fun i ↦ (x i : ℚ)) (fun i ↦ (y i : ℚ)) = (k : ℚ)) := by
  let m₁ : ℕ := ∏ i : Fin n, (Q (Pi.single i 1)).den
  let m₂ : ℕ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)).den
  let m : ℕ := m₁ * m₂
  have hm₁ : 0 < m₁ := Finset.prod_pos fun i _ ↦ (Q (Pi.single i 1)).den_pos
  have hm₂ : 0 < m₂ := Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j _ ↦ (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)).den_pos
  have hm : 0 < m := Nat.mul_pos hm₁ hm₂
  have hQ : ∀ x : Fin n → ℤ, ∃ k : ℤ, (m : ℚ) * Q (fun i ↦ (x i : ℚ)) = (k : ℚ) := by
    intro x
    rw [fin_apply_eq_sum Q (fun i ↦ (x i : ℚ)), mul_add, Finset.mul_sum, Finset.mul_sum]
    have hdiag : ∃ k : ℤ,
        ∑ i : Fin n, (m : ℚ) * (Q (Pi.single i 1) * (x i : ℚ) ^ 2) = (k : ℚ) := by
      refine sum_mem_range_intCast Finset.univ _ fun i _ ↦ ?_
      have hdvd : (Q (Pi.single i 1)).den ∣ m :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) m₂
      obtain ⟨c, hc⟩ := exists_int_of_den_dvd hdvd
      refine ⟨c * x i ^ 2, ?_⟩
      rw [← mul_assoc, hc]
      push_cast
      rfl
    have hoff : ∃ k : ℤ,
        ∑ i : Fin n, (m : ℚ) * ∑ j ∈ Finset.Ioi i,
          QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) *
            ((x i : ℚ) * (x j : ℚ)) = (k : ℚ) := by
      refine sum_mem_range_intCast Finset.univ _ fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_mem_range_intCast (Finset.Ioi i) _ fun j hj ↦ ?_
      have hdvd_i : (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)).den ∣
          ∏ j' ∈ Finset.Ioi i,
            (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j' 1)).den :=
        Finset.dvd_prod_of_mem _ hj
      have hdvd_m₂ :
          (∏ j' ∈ Finset.Ioi i,
            (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j' 1)).den) ∣ m₂ :=
        Finset.dvd_prod_of_mem
          (fun i' : Fin n ↦
            ∏ j' ∈ Finset.Ioi i', (QuadraticMap.polar Q (Pi.single i' 1) (Pi.single j' 1)).den)
          (Finset.mem_univ i)
      have hdvd : (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)).den ∣ m :=
        dvd_mul_of_dvd_right (dvd_trans hdvd_i hdvd_m₂) m₁
      obtain ⟨c, hc⟩ := exists_int_of_den_dvd hdvd
      refine ⟨c * (x i * x j), ?_⟩
      rw [← mul_assoc, hc]
      push_cast
      rfl
    obtain ⟨k₁, hk₁⟩ := hdiag
    obtain ⟨k₂, hk₂⟩ := hoff
    exact ⟨k₁ + k₂, by rw [hk₁, hk₂, Int.cast_add]⟩
  refine ⟨m, hm, hQ, fun x y ↦ ?_⟩
  have hxy : (fun i : Fin n ↦ (x i : ℚ)) + (fun i : Fin n ↦ (y i : ℚ)) =
      fun i ↦ ((x i + y i : ℤ) : ℚ) := by
    ext i
    simp
  obtain ⟨k₁, hk₁⟩ := hQ (fun i ↦ x i + y i)
  obtain ⟨k₂, hk₂⟩ := hQ x
  obtain ⟨k₃, hk₃⟩ := hQ y
  refine ⟨k₁ - k₂ - k₃, ?_⟩
  rw [QuadraticMap.polar, hxy, mul_sub, mul_sub, hk₁, hk₂, hk₃]
  push_cast
  ring

private lemma eventually_pos_and_tendsto_rat_perturb (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ (Fin n → ℚ)) {m : ℕ}
    (hQ_int : ∀ x : Fin n → ℤ, ∃ k : ℤ, (m : ℚ) * Q (fun i ↦ (x i : ℚ)) = (k : ℚ))
    (hpolar_int : ∀ x y : Fin n → ℤ, ∃ k : ℤ,
      (m : ℚ) * QuadraticMap.polar Q (fun i ↦ (x i : ℚ)) (fun i ↦ (y i : ℚ)) = (k : ℚ))
    (x z : Fin n → ℤ) {q₀ : ℕ} (hq₀ : 0 < q₀) (hz : Q (fun i ↦ (z i : ℚ)) = (q₀ : ℚ)) :
    (∀ᶠ k : ℕ in Filter.atTop,
        Q (fun i ↦ (((m : ℤ) * x i + (p : ℤ) ^ k * z i : ℤ) : ℚ)) ∈
          (Nat.cast : ℕ → ℚ) '' {t : ℕ | 0 < t}) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ (Q (fun i ↦ (((m : ℤ) * x i + (p : ℤ) ^ k * z i : ℤ) : ℚ)) : ℚ_[p]))
        Filter.atTop (nhds ((m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (x i : ℚ)) : ℚ_[p]))) := by
  obtain ⟨a, ha⟩ := hQ_int x
  obtain ⟨B, hB⟩ := hpolar_int x z
  let A : ℤ := (m : ℤ) * a
  let C : ℤ := (q₀ : ℤ)
  have hC : (0 : ℤ) < C := Int.natCast_pos.mpr hq₀
  have hA_eq : (A : ℚ) = (m : ℚ) ^ 2 * Q (fun i ↦ (x i : ℚ)) := by
    dsimp only [A]
    push_cast
    rw [sq, mul_assoc, ha]
  have hval : ∀ k : ℕ,
      Q (fun i ↦ (((m : ℤ) * x i + (p : ℤ) ^ k * z i : ℤ) : ℚ)) =
        ((A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C : ℤ) : ℚ) := by
    intro k
    have hvec : (fun i : Fin n ↦ (((m : ℤ) * x i + (p : ℤ) ^ k * z i : ℤ) : ℚ)) =
        (m : ℚ) • (fun i ↦ (x i : ℚ)) + ((p : ℚ) ^ k) • (fun i ↦ (z i : ℚ)) := by
      ext i
      simp
    rw [hvec, quad_add_smul, Q.map_smul, smul_eq_mul, ← sq, QuadraticMap.polar_smul_left,
      smul_eq_mul, hB, hz, ← hA_eq]
    dsimp only [C]
    push_cast
    ring
  constructor
  · filter_upwards [eventually_pos_quad_pow p A B C hC] with k hk
    rw [hval k]
    refine ⟨(A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C).toNat, ?_, ?_⟩
    · change 0 < (A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C).toNat
      omega
    · have hnonneg : 0 ≤ A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C := le_of_lt hk
      have htoNat :
          (((A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C).toNat : ℕ) : ℤ) =
            A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C := Int.toNat_of_nonneg hnonneg
      exact_mod_cast htoNat
  · have hlim_val :
        (fun k : ℕ ↦ (Q (fun i ↦ (((m : ℤ) * x i + (p : ℤ) ^ k * z i : ℤ) : ℚ)) : ℚ_[p])) =
          fun k : ℕ ↦ ((A + (p : ℤ) ^ k * B + ((p : ℤ) ^ k) ^ 2 * C : ℤ) : ℚ_[p]) := by
      ext k
      rw [hval k, Rat.cast_intCast]
    have hA_padic : (A : ℚ_[p]) = (m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (x i : ℚ)) : ℚ_[p]) := by
      have h1 := congrArg (Rat.cast : ℚ → ℚ_[p]) hA_eq
      simpa using h1
    rw [hlim_val, ← hA_padic]
    exact tendsto_quad_pow_padic p A B C

/-- If a rational quadratic form `Q : QuadraticForm ℚ (Fin n → ℚ)` represents a positive integer
on `ℤ^n`, then the ratio set of `Q(ℤ^n)` is contained in the `p`-adic closure of the ratio set of
`ℕ_+ ∩ Q(ℤ^n)`. -/
theorem ratioSet_rat_int_subset_closure_pos (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ (Fin n → ℚ))
    (hpos : (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
      Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))).Nonempty) :
    ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))) ⊆
      closure (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))))) := by
  obtain ⟨m, hm, hQ_int, hpolar_int⟩ := exists_pos_denom_mul_mem_int Q
  obtain ⟨_, ⟨q₀, hq₀, rfl⟩, z, hz⟩ := hpos
  intro r hr
  rw [mem_ratioSet] at hr
  rcases hr with ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, hy0, rfl⟩
  obtain ⟨hx_pos, hx_lim⟩ :=
    eventually_pos_and_tendsto_rat_perturb p Q hQ_int hpolar_int x z hq₀ hz
  obtain ⟨hy_pos, hy_lim⟩ :=
    eventually_pos_and_tendsto_rat_perturb p Q hQ_int hpolar_int y z hq₀ hz
  have hm2_ne : (m : ℚ_[p]) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (ne_of_gt hm))
  have hy_scaled_ne : (m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (y i : ℚ)) : ℚ_[p]) ≠ 0 :=
    mul_ne_zero hm2_ne hy0
  have hdiv_eq :
      (Q (fun i ↦ (x i : ℚ)) : ℚ_[p]) / (Q (fun i ↦ (y i : ℚ)) : ℚ_[p]) =
        ((m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (x i : ℚ)) : ℚ_[p])) /
          ((m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (y i : ℚ)) : ℚ_[p])) :=
    (mul_div_mul_left _ _ hm2_ne).symm
  rw [hdiv_eq]
  refine div_mem_closure_ratioSet_of_tendsto hy_scaled_ne hx_lim hy_lim ?_ ?_ ?_
  · filter_upwards [hx_pos] with k hk
    exact ⟨_, ⟨hk, fun i ↦ (m : ℤ) * x i + (p : ℤ) ^ k * z i, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    exact ⟨_, ⟨hk, fun i ↦ (m : ℤ) * y i + (p : ℤ) ^ k * z i, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    rcases hk with ⟨t, ht, hteq⟩
    rw [← hteq]
    simpa using (Nat.cast_ne_zero.mpr (ne_of_gt ht) : (t : ℚ_[p]) ≠ 0)

/-- The ratio set of positive integer values of `Q : QuadraticForm ℚ (Fin n → ℚ)` on `ℤ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℤ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℤ^n`. -/
theorem dense_ratioSet_pos_rat_int_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ (Fin n → ℚ)) :
    Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))))) ↔
      Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
          Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ))))) ∧
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))).Nonempty := by
  have h := dense_ratioSet_pos_iff_of_subset_closure
    (Set.image_mono Set.inter_subset_right)
    (fun hne ↦ ratioSet_rat_int_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty] using h

/-- The ratio set of nonnegative integer values of `Q : QuadraticForm ℚ (Fin n → ℚ)` on `ℤ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℤ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℤ^n`. -/
theorem dense_ratioSet_nonneg_rat_int_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ (Fin n → ℚ)) :
    Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        (Set.range (Nat.cast : ℕ → ℚ) ∩
          Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))))) ↔
      Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
          Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ))))) ∧
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))).Nonempty := by
  let S : Set ℚ := Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ)))
  have hpos_sub :
      (Rat.cast : ℚ → ℚ_[p]) '' (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩ S) ⊆
        (Rat.cast : ℚ → ℚ_[p]) '' (Set.range (Nat.cast : ℕ → ℚ) ∩ S) :=
    Set.image_mono (Set.inter_subset_inter_left _ (Set.image_subset_range _ _))
  have hnz : ∀ b ∈ (Rat.cast : ℚ → ℚ_[p]) '' (Set.range (Nat.cast : ℕ → ℚ) ∩ S), b ≠ 0 →
      b ∈ (Rat.cast : ℚ → ℚ_[p]) '' (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩ S) := by
    rintro _ ⟨q, ⟨⟨k, rfl⟩, hqS⟩, rfl⟩ hne
    have hk_ne : k ≠ 0 := fun h ↦ hne (by simp [h])
    exact ⟨(k : ℚ), ⟨⟨k, Nat.pos_of_ne_zero hk_ne, rfl⟩, hqS⟩, rfl⟩
  have h := dense_ratioSet_nonneg_iff_of_pos hpos_sub
    (Set.image_mono Set.inter_subset_right) hnz
    (fun hne ↦ ratioSet_rat_int_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty, S] using h

/-- If a rational quadratic form `Q : QuadraticForm ℚ (Fin n → ℚ)` represents a positive integer
on `ℕ^n`, then the ratio set of `Q(ℕ^n)` is contained in the `p`-adic closure of the ratio set of
`ℕ_+ ∩ Q(ℕ^n)`. -/
theorem ratioSet_rat_nat_subset_closure_pos (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ (Fin n → ℚ))
    (hpos : (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
      Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))).Nonempty) :
    ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))) ⊆
      closure (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))))) := by
  obtain ⟨m, hm, hQ_int, hpolar_int⟩ := exists_pos_denom_mul_mem_int Q
  obtain ⟨_, ⟨q₀, hq₀, rfl⟩, z, hz⟩ := hpos
  intro r hr
  rw [mem_ratioSet] at hr
  rcases hr with ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, hy0, rfl⟩
  have hcast : ∀ (w : Fin n → ℕ) (k : ℕ),
      (fun i : Fin n ↦ ((m * w i + p ^ k * z i : ℕ) : ℚ)) =
        fun i : Fin n ↦ (((m : ℤ) * (w i : ℤ) + (p : ℤ) ^ k * (z i : ℤ) : ℤ) : ℚ) := by
    intro w k
    ext i
    push_cast
    rfl
  have hz' : Q (fun i ↦ ((z i : ℤ) : ℚ)) = (q₀ : ℚ) := by
    simpa using hz
  obtain ⟨hx_pos, hx_lim⟩ :=
    eventually_pos_and_tendsto_rat_perturb p Q hQ_int hpolar_int
      (fun i ↦ (x i : ℤ)) (fun i ↦ (z i : ℤ)) hq₀ hz'
  obtain ⟨hy_pos, hy_lim⟩ :=
    eventually_pos_and_tendsto_rat_perturb p Q hQ_int hpolar_int
      (fun i ↦ (y i : ℤ)) (fun i ↦ (z i : ℤ)) hq₀ hz'
  have hx_lim' : Filter.Tendsto
      (fun k : ℕ ↦ (Q (fun i ↦ ((m * x i + p ^ k * z i : ℕ) : ℚ)) : ℚ_[p]))
      Filter.atTop (nhds ((m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (x i : ℚ)) : ℚ_[p]))) := by
    simpa only [hcast x, Int.cast_natCast] using hx_lim
  have hy_lim' : Filter.Tendsto
      (fun k : ℕ ↦ (Q (fun i ↦ ((m * y i + p ^ k * z i : ℕ) : ℚ)) : ℚ_[p]))
      Filter.atTop (nhds ((m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (y i : ℚ)) : ℚ_[p]))) := by
    simpa only [hcast y, Int.cast_natCast] using hy_lim
  have hm2_ne : (m : ℚ_[p]) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (ne_of_gt hm))
  have hy_scaled_ne : (m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (y i : ℚ)) : ℚ_[p]) ≠ 0 :=
    mul_ne_zero hm2_ne hy0
  have hdiv_eq :
      (Q (fun i ↦ (x i : ℚ)) : ℚ_[p]) / (Q (fun i ↦ (y i : ℚ)) : ℚ_[p]) =
        ((m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (x i : ℚ)) : ℚ_[p])) /
          ((m : ℚ_[p]) ^ 2 * (Q (fun i ↦ (y i : ℚ)) : ℚ_[p])) :=
    (mul_div_mul_left _ _ hm2_ne).symm
  rw [hdiv_eq]
  refine div_mem_closure_ratioSet_of_tendsto hy_scaled_ne hx_lim' hy_lim' ?_ ?_ ?_
  · filter_upwards [hx_pos] with k hk
    rw [← hcast x k] at hk
    exact ⟨_, ⟨hk, fun i ↦ m * x i + p ^ k * z i, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    rw [← hcast y k] at hk
    exact ⟨_, ⟨hk, fun i ↦ m * y i + p ^ k * z i, rfl⟩, rfl⟩
  · filter_upwards [hy_pos] with k hk
    rw [← hcast y k] at hk
    rcases hk with ⟨t, ht, hteq⟩
    rw [← hteq]
    simpa using (Nat.cast_ne_zero.mpr (ne_of_gt ht) : (t : ℚ_[p]) ≠ 0)

/-- The ratio set of positive integer values of `Q : QuadraticForm ℚ (Fin n → ℚ)` on `ℕ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℕ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℕ^n`. -/
theorem dense_ratioSet_pos_rat_nat_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ (Fin n → ℚ)) :
    Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))))) ↔
      Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ))))) ∧
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))).Nonempty := by
  have h := dense_ratioSet_pos_iff_of_subset_closure
    (Set.image_mono Set.inter_subset_right)
    (fun hne ↦ ratioSet_rat_nat_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty] using h

/-- The ratio set of nonnegative integer values of `Q : QuadraticForm ℚ (Fin n → ℚ)` on `ℕ^n` is
dense in `ℚ_[p]` if and only if the full ratio set of `Q(ℕ^n)` is dense in `ℚ_[p]` and `Q`
represents at least one positive integer on `ℕ^n`. -/
theorem dense_ratioSet_nonneg_rat_nat_iff (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ (Fin n → ℚ)) :
    Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
        (Set.range (Nat.cast : ℕ → ℚ) ∩
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))))) ↔
      Dense (ratioSet ((Rat.cast : ℚ → ℚ_[p]) ''
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ))))) ∧
        (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩
          Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))).Nonempty := by
  let S : Set ℚ := Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ)))
  have hpos_sub :
      (Rat.cast : ℚ → ℚ_[p]) '' (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩ S) ⊆
        (Rat.cast : ℚ → ℚ_[p]) '' (Set.range (Nat.cast : ℕ → ℚ) ∩ S) :=
    Set.image_mono (Set.inter_subset_inter_left _ (Set.image_subset_range _ _))
  have hnz : ∀ b ∈ (Rat.cast : ℚ → ℚ_[p]) '' (Set.range (Nat.cast : ℕ → ℚ) ∩ S), b ≠ 0 →
      b ∈ (Rat.cast : ℚ → ℚ_[p]) '' (((Nat.cast : ℕ → ℚ) '' {k : ℕ | 0 < k}) ∩ S) := by
    rintro _ ⟨q, ⟨⟨k, rfl⟩, hqS⟩, rfl⟩ hne
    have hk_ne : k ≠ 0 := fun h ↦ hne (by simp [h])
    exact ⟨(k : ℚ), ⟨⟨k, Nat.pos_of_ne_zero hk_ne, rfl⟩, hqS⟩, rfl⟩
  have h := dense_ratioSet_nonneg_iff_of_pos hpos_sub
    (Set.image_mono Set.inter_subset_right) hnz
    (fun hne ↦ ratioSet_rat_nat_subset_closure_pos p Q (Set.image_nonempty.mp hne))
  simpa [Set.image_nonempty, S] using h

end RationalForms

end Papers.arxiv_2011_05415
