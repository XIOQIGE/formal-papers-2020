module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Knospe, "A note on regularized
   Bernoulli distributions and p-adic Dirichlet expansions", arXiv:2012.15271
   (arXiv:2012.15271v1), https://arxiv.org/abs/2012.15271v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15271.PadicLAnalyticity

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# $p$-adic Dirichlet Series Expansions and Zeta Branches

This module formalizes Section 3 (Corollary 3.1) of Heiko Knospe, *"A note on regularized
Bernoulli distributions and $p$-adic Dirichlet expansions"* (`arXiv:2012.15271v1`), together with
genuine-carrier counterexamples documenting the mathematical errata recorded in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2012_15271.dirichletExpansionPartialSum`: the level-$n$ $p$-adic Dirichlet
  partial sum $\sum_{a = 1,\, p \nmid a}^{p^n} \frac{(-1)^a}{2}\, \chi\omega^{-1}(a)
  \langle a \rangle^{-s} \in K$ for every prime-power level $m \ge 0$.
* `Papers.arxiv_2012_15271.tendsto_dirichletExpansionPartialSum_mul`,
  `Papers.arxiv_2012_15271.tendsto_dirichletExpansionPartialSum_eq`,
  `Papers.arxiv_2012_15271.one_sub_two_factor_eq_zero_iff`: cleared-denominator convergence
  to $-(1 - \chi(2)\langle 2 \rangle^{1-s}) L_p(s, \chi)$ for $(\chi, s) \neq (1, 1)$, exact
  nonvanishing characterization $1 - \chi(2)\langle 2 \rangle^{1-s} = 0 \iff \chi(2) = 1 \land
  s = 1$, and the divided expansion for $L_p(s, \chi)$.
* `Papers.arxiv_2012_15271.padicZetaBranch`,
  `Papers.arxiv_2012_15271.padicZetaBranchPadic`,
  `Papers.arxiv_2012_15271.zetaBranchPartialSum`,
  `Papers.arxiv_2012_15271.tendsto_zetaBranchPartialSum_eq`,
  `Papers.arxiv_2012_15271.analyticOnNhd_padicZetaBranchPadic_of_not_dvd`,
  `Papers.arxiv_2012_15271.meromorphicOrderAt_padicZetaBranchPadic_one`,
  `Papers.arxiv_2012_15271.padicZetaBranch_eq_zero_of_even`,
  `Papers.arxiv_2012_15271.padicZetaBranch_one_sub_nat`: the $p - 1$ branches
  $\zeta_{p, i}(s) = L_p(s, \omega^{1 - i})$ ($i \in \mathbb{Z}$), their $c = 2$ Dirichlet
  series expansion, analyticity when $(p - 1) \nmid (1 - i)$, simple pole at $s = 1$ for
  $i = 1$, vanishing for even $i$, and Bernoulli interpolation at $s = 1 - k$.
* `Papers.arxiv_2012_15271.erratum_cor31_pole_at_trivial_not_teichmuller`,
  `Papers.arxiv_2012_15271.erratum_sec1_c_neg_one_vanishes_denominator`,
  `Papers.arxiv_2012_15271.erratum_cor31_c_two_vanishes_at_s_one`: genuine-carrier
  counterexamples for the source discrepancies in `README.md#formalization-notes`.

## Source correspondence

- `Bernoulli-p-adic-Dirichlet.tex` (`arXiv:2012.15271v1`,
  Section 3, Corollary 3.1, lines 138–142):
  - $p$-adic Dirichlet series expansion at $c = 2$:
    `dirichletExpansionPartialSum`, `tendsto_dirichletExpansionPartialSum_mul`,
    `tendsto_dirichletExpansionPartialSum_eq`, `one_sub_two_factor_eq_zero_iff`.
  - Branches $\zeta_{p, i}(s) = L_p(s, \omega^{1-i})$ ($i = 0, \dots, p - 2$, generalized to
    $i \in \mathbb{Z}$): `padicZetaBranch`, `zetaBranchPartialSum`,
    `tendsto_zetaBranchPartialSum_eq`, `analyticOnNhd_padicZetaBranchPadic_of_not_dvd`,
    `meromorphicOrderAt_padicZetaBranchPadic_one`, `padicZetaBranch_eq_zero_of_even`,
    `padicZetaBranch_one_sub_nat`.

## Formalization Notes

- Three mathematical discrepancies in `arXiv:2012.15271v1` (`README.md#formalization-notes`, items
  1–3) are
  explicitly proved on concrete non-degenerate fields ($\mathbb{Q}_3$, $\mathbb{Q}_{17}$):
  1. Simple pole at $s = 1$ occurs at $\chi = \mathbf{1}$ ($i = 1$), not $\chi = \omega$
     (`erratum_cor31_pole_at_trivial_not_teichmuller`).
  2. In Section 1, $c = -1$ satisfies $c \neq 1, p \nmid c$ yet $1 - \chi(-1)\langle -1
     \rangle^{1-s} \equiv 0$ for even $\chi$ (`erratum_sec1_c_neg_one_vanishes_denominator`).
  3. At $c = 2$, $1 - \chi(2)\langle 2 \rangle^{1-s}$ vanishes at $s = 1$ whenever $\chi(2) = 1$,
     e.g. $p = 17$, $\chi = \omega^8$ (`erratum_cor31_c_two_vanishes_at_s_one`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2012_15271

/-! ### 1. Dirichlet series expansion at $c = 2$ -/

section DirichletSeries

/-- Level-$n$ partial sum of the $c = 2$ $p$-adic Dirichlet series for any prime-power level
$m \ge 0$:
$$\sum_{\substack{a = 1 \\ p \nmid a}}^{p^n} \frac{(-1)^a}{2}\, \chi\omega^{-1}(a)
  \langle a \rangle^{-s} \in K.$$ -/
noncomputable def dirichletExpansionPartialSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (n : ℕ) : K :=
  ∑ a ∈ Finset.Icc 1 (p ^ n),
    if ha : ¬ p ∣ a then
      ((-1 : K) ^ a / 2) *
        (liftDirichletChar χ (natUnit ha) *
          (liftDirichletChar (teichmullerCharLevelOne p hp2 K) (natUnit ha))⁻¹) *
        principalPow p (natUnit ha) (-s)
    else 0

/-- Unfolding of `dirichletExpansionPartialSum`. -/
theorem dirichletExpansionPartialSum_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (n : ℕ) :
    dirichletExpansionPartialSum p hp2 χ s n =
      ∑ a ∈ Finset.Icc 1 (p ^ n),
        if ha : ¬ p ∣ a then
          ((-1 : K) ^ a / 2) *
            (liftDirichletChar χ (natUnit ha) *
              (liftDirichletChar (teichmullerCharLevelOne p hp2 K) (natUnit ha))⁻¹) *
            principalPow p (natUnit ha) (-s)
        else 0 := by
  rfl

private lemma dirichletTerm_eq_weightCharacter {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) {a : ℕ} (ha : ¬ p ∣ a) :
    ((-1 : K) ^ a / 2) *
        (liftDirichletChar χ (natUnit ha) *
          (liftDirichletChar (teichmullerCharLevelOne p hp2 K) (natUnit ha))⁻¹) *
        principalPow p (natUnit ha) (-s) =
      ((-1 : K) ^ a / 2) * (a : K)⁻¹ * weightCharacter p hp2 χ s (natUnit ha) := by
  have ha_ne : (a : K) ≠ 0 := by
    have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    refine Nat.cast_ne_zero.mpr ?_
    intro h0
    subst h0
    exact ha (dvd_zero p)
  have hj_nat : TauCeti.padicIntAlgebraMap p K (natUnit ha : ℤ_[p]) = (a : K) := by
    rw [val_natUnit ha, map_natCast]
  rw [weightCharacter_eq_teichmuller_twist hp2 χ s (natUnit ha), hj_nat]
  field_simp [ha_ne]

/-- Exact vanishing criterion for the $c = 2$ Euler-like prefactor
$1 - \chi(2)\langle 2 \rangle^{1-s}$: since $2 \in \mathbb{Z}_p^\times$ has infinite multiplicative
order in $\mathbb{Z}_p^\times / \mu_{p-1}$, $1 - \chi(2)\langle 2 \rangle^{1-s} = 0$ holds if and
only if $\chi(2) = 1$ and $s = 1$. -/
theorem one_sub_two_factor_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) :
    1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
        principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s) = 0 ↔
      liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) = 1 ∧ s = 1 := by
  let u2 : ℤ_[p]ˣ := PadicInt.intUnit (two_not_dvd hp2)
  change 1 - liftDirichletChar χ u2 * principalPow p u2 (1 - s) = 0 ↔
    liftDirichletChar χ u2 = 1 ∧ s = 1
  constructor
  · intro h0
    have hprod : liftDirichletChar χ u2 * principalPow p (K := K) u2 (1 - s) = 1 :=
      (sub_eq_zero.mp h0).symm
    have hord : (PadicInt.unitsToZModPow m u2) ^ ((p - 1) * p ^ m) = 1 := by
      have hdiv : Fintype.card (ZMod (p ^ m))ˣ ∣ (p - 1) * p ^ m := by
        rw [ZMod.card_units_eq_totient]
        cases m with
        | zero => simp
        | succ k =>
          rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime), pow_succ]
          exact ⟨p, by ring⟩
      rcases hdiv with ⟨q, hq⟩
      rw [hq, pow_mul, pow_card_eq_one, one_pow]
    let N : ℕ := (p - 1) * p ^ m
    have hN_pos : 0 < N :=
      Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
        (pow_pos (Fact.out : p.Prime).pos m)
    have hchiN : (liftDirichletChar χ u2) ^ N = 1 := by
      rw [liftDirichletChar_apply, ← map_pow, ← Units.val_pow_eq_pow_val, hord,
        Units.val_one, map_one]
    have hpowN : principalPow p (K := K) u2 ((N : ℤ_[p]) * (1 - s)) = 1 := by
      have hp1 := congrArg (fun x : K ↦ x ^ N) hprod
      rw [mul_pow, one_pow, hchiN, one_mul] at hp1
      have hp2_ind : ∀ r : ℕ,
          (principalPow p (K := K) u2 (1 - s)) ^ r =
            principalPow p (K := K) u2 ((r : ℤ_[p]) * (1 - s)) := by
        intro r
        induction r with
        | zero => simp [principalPow_zero]
        | succ r ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, principalPow_add hp2]
      rwa [hp2_ind N] at hp1
    have hnorm0 : ‖principalPow p (K := K) u2 ((N : ℤ_[p]) * (1 - s)) - 1‖ = 0 := by
      rw [hpowN, sub_self, norm_zero]
    rw [norm_principalPow_sub_one_eq hp2, PadicInt.coe_mul, norm_mul] at hnorm0
    have hprin2_ne : ‖((principalUnit p u2 : ℤ_[p]ˣ) : ℚ_[p]) - 1‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro h1
      have hpu1 : principalUnit p u2 = 1 :=
        Units.ext (Subtype.ext (by simpa using h1))
      have htu : u2 = teichmullerUnit p u2 := by
        have hm1 := (teichmullerUnit_mul_principalUnit u2).symm
        rwa [hpu1, mul_one] at hm1
      have hpow_u2 : u2 ^ (p - 1) = 1 := by
        rw [htu]
        exact teichmullerUnit_pow_sub_one u2
      have hval := congrArg (fun x : ℤ_[p]ˣ ↦ (x : ℤ_[p])) hpow_u2
      rw [Units.val_pow_eq_pow_val, Units.val_one, PadicInt.val_intUnit] at hval
      have h2_cast : ((2 ^ (p - 1) : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        simpa using hval
      have hnat : 2 ^ (p - 1) = 1 := Nat.cast_injective h2_cast
      have hp_ge2 := (Fact.out : p.Prime).two_le
      have hgt : 1 < 2 ^ (p - 1) := Nat.one_lt_pow (by omega) (by decide)
      omega
    have hN_ne : ‖((N : ℤ_[p]) : ℚ_[p])‖ ≠ 0 := by
      rw [PadicInt.coe_natCast, norm_ne_zero_iff]
      exact Nat.cast_ne_zero.mpr hN_pos.ne'
    have h1s_norm : ‖((1 - s : ℤ_[p]) : ℚ_[p])‖ = 0 := by
      rcases mul_eq_zero.mp hnorm0 with h1 | h23
      · exact absurd h1 hprin2_ne
      · rcases mul_eq_zero.mp h23 with h2 | h3
        · exact absurd h2 hN_ne
        · exact h3
    have hs1 : s = 1 :=
      (sub_eq_zero.mp (PadicInt.coe_eq_zero.mp (norm_eq_zero.mp h1s_norm))).symm
    refine ⟨?_, hs1⟩
    rw [hs1, sub_self, principalPow_zero, mul_one] at hprod
    exact hprod
  · rintro ⟨hchi, rfl⟩
    rw [hchi, sub_self, principalPow_zero, mul_one, sub_self]

/-- Nonvanishing of $1 - \chi(2)\langle 2 \rangle^{1-s}$ for every
$s \in \mathbb{Z}_p \setminus \{1\}$ and every Dirichlet character $\chi$ of $p$-power
conductor. -/
theorem one_sub_two_factor_ne_zero_of_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) {s : ℤ_[p]} (hs : s ≠ 1) :
    1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
        principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s) ≠ 0 := by
  rw [ne_eq, one_sub_two_factor_eq_zero_iff hp2]
  exact fun h ↦ hs h.2

/-- Cleared-denominator $p$-adic Dirichlet series expansion for every $m \ge 0$ and
$(\chi, s) \neq (1, 1)$:
$$\lim_{n \to \infty} \sum_{\substack{a = 1 \\ p \nmid a}}^{p^n} \frac{(-1)^a}{2}\,
  \chi\omega^{-1}(a)\langle a \rangle^{-s}
  = -\bigl(1 - \chi(2)\langle 2 \rangle^{1-s}\bigr) L_p(s, \chi).$$ -/
theorem tendsto_dirichletExpansionPartialSum_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p]) (hne : ¬ (χ = 1 ∧ s = 1)) :
    Tendsto (dirichletExpansionPartialSum p hp2 χ s) atTop
      (𝓝 (-(1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
            principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s)) *
          padicLFunction p hp2 χ s)) := by
  have htend := tendsto_dirichlet_sum_kubotaLeopoldtNumerator_two hp2 (weightCharacter p hp2 χ s)
  have hmellin := one_sub_weightCharacter_mul_padicLFunction hp2 χ s hne (two_not_dvd hp2)
  rw [weightCharacter_apply] at hmellin
  have hlim_eq :
      (weightCharacter p hp2 χ s).extendedCharacterRingHom
        (TauCeti.padicIntAlgebraMap p K) TauCeti.norm_padicIntAlgebraMap_le_one
        (AbstractMeasure.kubotaLeopoldtNumerator (PadicInt.intUnit (two_not_dvd hp2))) =
      -(1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
          principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s)) *
        padicLFunction p hp2 χ s := by
    linear_combination hmellin
  rw [← hlim_eq]
  refine htend.congr fun n ↦ ?_
  rw [dirichletExpansionPartialSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : ¬ p ∣ a
  · simp only [ha, dirichletTerm_eq_weightCharacter hp2 χ s ha]
  · simp only [ha, ↓reduceDIte]

/-- $p$-adic Dirichlet series expansion for every $m \ge 0$ whenever
$1 - \chi(2)\langle 2 \rangle^{1-s} \neq 0$ (equivalently, whenever $s \neq 1$ or
$\chi(2) \neq 1$):
$$L_p(s, \chi) = \frac{-1}{1 - \chi(2)\langle 2 \rangle^{1-s}} \cdot
  \lim_{n \to \infty} \sum_{\substack{a = 1 \\ p \nmid a}}^{p^n} \frac{(-1)^a}{2}\,
  \chi\omega^{-1}(a)\langle a \rangle^{-s}.$$ -/
theorem tendsto_dirichletExpansionPartialSum_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ}
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (χ : DirichletCharacter K (p ^ m)) (s : ℤ_[p])
    (hdenom : 1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
        principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s) ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        (-(1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
            principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s))⁻¹) *
          dirichletExpansionPartialSum p hp2 χ s n)
      atTop (𝓝 (padicLFunction p hp2 χ s)) := by
  have hne : ¬ (χ = 1 ∧ s = 1) := by
    rintro ⟨rfl, rfl⟩
    apply hdenom
    rw [liftDirichletChar_one, sub_self, principalPow_zero, mul_one, sub_self]
  have htend := (tendsto_dirichletExpansionPartialSum_mul hp2 χ s hne).const_mul
    (-(1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
        principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s))⁻¹)
  set d : K :=
    1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd hp2)) *
      principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s)
  have hd : (-d⁻¹) * (-d * padicLFunction p hp2 χ s) = padicLFunction p hp2 χ s := by
    calc
      (-d⁻¹) * (-d * padicLFunction p hp2 χ s) =
        (d⁻¹ * d) * padicLFunction p hp2 χ s := by ring
      _ = padicLFunction p hp2 χ s := by rw [inv_mul_cancel₀ hdenom, one_mul]
  rwa [hd] at htend

end DirichletSeries

/-! ### 2. The $p - 1$ branches of the $p$-adic zeta function -/

section ZetaBranches

/-- The $i$-th branch ($i \in \mathbb{Z}$, in particular $i = 0, 1, \dots, p - 2$) of the
Kubota--Leopoldt $p$-adic zeta function:
$$\zeta_{p, i}(s) = L_p(s, \omega^{1 - i}).$$ -/
noncomputable def padicZetaBranch (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℤ_[p]) : K :=
  padicLFunction p hp2 ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) s

/-- Extension of `padicZetaBranch` to $\mathbb{Q}_p$ (supported on the closed unit disc
$\mathbb{Z}_p$) for analyticity and meromorphic pole statements. -/
noncomputable def padicZetaBranchPadic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℚ_[p]) : K :=
  padicLFunctionPadic p hp2 ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) s

/-- Unfolding of `padicZetaBranch`. -/
theorem padicZetaBranch_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℤ_[p]) :
    padicZetaBranch p hp2 K i s =
      padicLFunction p hp2 ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) s := by
  rfl

/-- Unfolding of `padicZetaBranchPadic`. -/
theorem padicZetaBranchPadic_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℚ_[p]) :
    padicZetaBranchPadic p hp2 K i s =
      padicLFunctionPadic p hp2 ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) s := by
  rfl

/-- Agreement of `padicZetaBranchPadic` with `padicZetaBranch` on $\mathbb{Z}_p \subset
\mathbb{Q}_p$. -/
theorem padicZetaBranchPadic_coe (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℤ_[p]) :
    padicZetaBranchPadic p hp2 K i (s : ℚ_[p]) = padicZetaBranch p hp2 K i s :=
  padicLFunctionPadic_coe hp2 _ s

/-- Level-$n$ partial sum for the $i$-th $p$-adic zeta branch:
$$\sum_{\substack{a = 1 \\ p \nmid a}}^{p^n} \frac{(-1)^a}{2}\, \omega(a)^{-i}
  \langle a \rangle^{-s}.$$ -/
noncomputable def zetaBranchPartialSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℤ_[p]) (n : ℕ) : K :=
  ∑ a ∈ Finset.Icc 1 (p ^ n),
    if ha : ¬ p ∣ a then
      ((-1 : K) ^ a / 2) *
        (teichmullerChar p hp2 K (a : ZMod p)) ^ (-i) *
        principalPow p (natUnit ha) (-s)
    else 0

/-- Unfolding of `zetaBranchPartialSum`. -/
theorem zetaBranchPartialSum_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℤ_[p]) (n : ℕ) :
    zetaBranchPartialSum p hp2 K i s n =
      ∑ a ∈ Finset.Icc 1 (p ^ n),
        if ha : ¬ p ∣ a then
          ((-1 : K) ^ a / 2) *
            (teichmullerChar p hp2 K (a : ZMod p)) ^ (-i) *
            principalPow p (natUnit ha) (-s)
        else 0 := by
  rfl

private lemma liftDirichletChar_zpow_apply {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type*}
    [Field K] [TopologicalSpace K] (χ : DirichletCharacter K (p ^ m)) (n : ℤ) (u : ℤ_[p]ˣ) :
    liftDirichletChar (χ ^ n) u = (liftDirichletChar χ u) ^ n := by
  have hunit_ne : liftDirichletChar χ u ≠ 0 := by
    rw [liftDirichletChar_apply]
    exact ((Units.isUnit _).map χ).ne_zero
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ (by exact_mod_cast hunit_ne), zpow_add_one, liftDirichletChar_mul_apply, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add₀ hunit_ne, zpow_neg_one,
      liftDirichletChar_mul_apply, liftDirichletChar_inv_apply, ih]

private lemma liftDirichletChar_teichmullerCharLevelOne_intUnit {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) :
    liftDirichletChar (teichmullerCharLevelOne p hp2 K) (PadicInt.intUnit hc) =
      teichmullerChar p hp2 K (c : ZMod p) := by
  have hdvd : p ∣ p ^ 1 := by rw [pow_one]
  let u₀ : (ZMod (p ^ 1))ˣ := PadicInt.unitsToZModPow 1 (PadicInt.intUnit hc)
  have hu₀ : (u₀ : ZMod (p ^ 1)) = (c : ZMod (p ^ 1)) := by
    dsimp only [u₀]
    rw [PadicInt.coe_unitsToZModPow_apply, PadicInt.val_intUnit]
    simp
  rw [liftDirichletChar_intUnit, ← hu₀, teichmullerCharLevelOne_def]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := teichmullerChar p hp2 K) hdvd u₀,
    hu₀, ZMod.cast_intCast hdvd]

private lemma liftDirichletChar_teichmullerCharLevelOne_natUnit {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {a : ℕ} (ha : ¬ p ∣ a) :
    liftDirichletChar (teichmullerCharLevelOne p hp2 K) (natUnit ha) =
      teichmullerChar p hp2 K (a : ZMod p) := by
  have hdvd : p ∣ p ^ 1 := by rw [pow_one]
  let u₀ : (ZMod (p ^ 1))ˣ := PadicInt.unitsToZModPow 1 (natUnit ha)
  have hu₀ : (u₀ : ZMod (p ^ 1)) = (a : ZMod (p ^ 1)) := by
    dsimp only [u₀]
    rw [PadicInt.coe_unitsToZModPow_apply, val_natUnit]
    simp
  rw [liftDirichletChar_natUnit, ← hu₀, teichmullerCharLevelOne_def]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := teichmullerChar p hp2 K) hdvd u₀,
    hu₀, ZMod.cast_natCast hdvd]

private lemma zetaBranchPartialSum_eq_dirichlet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℤ_[p]) (n : ℕ) :
    zetaBranchPartialSum p hp2 K i s n =
      dirichletExpansionPartialSum p hp2 ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) s n := by
  rw [zetaBranchPartialSum_def, dirichletExpansionPartialSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : ¬ p ∣ a
  · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha)]
    congr 2
    rw [liftDirichletChar_zpow_apply, liftDirichletChar_teichmullerCharLevelOne_natUnit hp2 ha]
    have hne : teichmullerChar p hp2 K (a : ZMod p) ≠ 0 := by
      have hu : IsUnit (a : ZMod p) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        exact ha
      exact (hu.map (teichmullerChar p hp2 K)).ne_zero
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_one, mul_comm (teichmullerChar p hp2 K (a : ZMod p)),
      mul_assoc, mul_inv_cancel₀ hne, mul_one]
  · simp only [ha, ↓reduceDIte]

/-- Exact order of `teichmullerCharLevelOne p hp2 K` in `DirichletCharacter K (p ^ 1)`:
$(\omega_{\mathrm{lvl}\,1})^n = 1 \iff (p - 1 : \mathbb{Z}) \mid n$. -/
theorem teichmullerCharLevelOne_zpow_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℤ) :
    (teichmullerCharLevelOne p hp2 K) ^ n = 1 ↔ ((p - 1 : ℕ) : ℤ) ∣ n := by
  constructor
  · intro hn
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    have hinj_sec : Function.Injective (teichmullerZModUnits p hp2) := by
      intro d₁ d₂ hd
      have h1 := unitsToZModPow_one_teichmullerZModUnits hp2 d₁
      have h2 := unitsToZModPow_one_teichmullerZModUnits hp2 d₂
      rw [hd] at h1
      exact h1.symm.trans h2
    let u_g : ℤ_[p]ˣ := teichmullerZModUnits p hp2 g
    have hlift_g :
        liftDirichletChar (teichmullerCharLevelOne p hp2 K) u_g =
          TauCeti.padicIntAlgebraMap p K (u_g : ℤ_[p]) := by
      have h1 := liftDirichletChar_teichmullerChar_changeLevel hp2 (le_rfl : 1 ≤ 1) (K := K) u_g
      rw [teichmullerCharLevelOne_def, h1]
      congr 2
      dsimp only [u_g]
      rw [← teichmullerZModUnits_unitsToZModPow_one hp2 (teichmullerZModUnits p hp2 g),
        unitsToZModPow_one_teichmullerZModUnits hp2 g]
    have hzpow1 : (TauCeti.padicIntAlgebraMap p K (u_g : ℤ_[p])) ^ n = 1 := by
      rw [← hlift_g, ← liftDirichletChar_zpow_apply, hn, liftDirichletChar_one]
    let φK : ℤ_[p]ˣ →* Kˣ := Units.map (TauCeti.padicIntAlgebraMap p K).toMonoidHom
    have hinj_φK : Function.Injective φK := by
      intro x y hxy
      have hval : TauCeti.padicIntAlgebraMap p K (x : ℤ_[p]) =
          TauCeti.padicIntAlgebraMap p K (y : ℤ_[p]) := by
        simpa [φK] using congrArg (fun z : Kˣ ↦ (z : K)) hxy
      rw [TauCeti.padicIntAlgebraMap_apply, TauCeti.padicIntAlgebraMap_apply] at hval
      exact Units.ext (Subtype.ext ((algebraMap ℚ_[p] K).injective hval))
    have hφ_zpow : (φK u_g) ^ n = 1 := by
      ext
      rw [Units.val_zpow_eq_zpow_val, Units.val_one]
      exact hzpow1
    have hord_φg : orderOf (φK u_g) = p - 1 := by
      change orderOf ((φK.comp (teichmullerZModUnits p hp2)) g) = p - 1
      rw [orderOf_injective (φK.comp (teichmullerZModUnits p hp2)) (hinj_φK.comp hinj_sec) g,
        hord_g]
    rw [← hord_φg]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hφ_zpow
  · rintro ⟨q, rfl⟩
    have hpow_sub : (teichmullerCharLevelOne p hp2 K) ^ (p - 1) = 1 := by
      rw [← liftDirichletChar_eq_one_iff]
      ext u
      have h1 := liftDirichletChar_teichmullerChar_changeLevel hp2 (le_rfl : 1 ≤ 1) (K := K) u
      have hz := liftDirichletChar_zpow_apply (teichmullerCharLevelOne p hp2 K) ((p - 1 : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast] at hz
      rw [hz, ContinuousMonoidHom.coe_one, Pi.one_apply, teichmullerCharLevelOne_def, h1,
        ← map_pow, ← Units.val_pow_eq_pow_val, teichmullerUnit_pow_sub_one, Units.val_one,
        map_one]
    rw [zpow_mul, zpow_natCast, hpow_sub, one_zpow]

/-- Dirichlet series expansion for $\zeta_{p, i}$ whenever
$1 - \omega(2)^{1-i}\langle 2 \rangle^{1-s} \neq 0$:
$$\zeta_{p, i}(s) = L_p(s, \omega^{1 - i})
  = \frac{-1}{1 - \omega(2)^{1-i}\langle 2 \rangle^{1-s}} \cdot
    \lim_{n \to \infty} \sum_{\substack{a = 1 \\ p \nmid a}}^{p^n} \frac{(-1)^a}{2}\,
    \omega(a)^{-i}\langle a \rangle^{-s}.$$ -/
theorem tendsto_zetaBranchPartialSum_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (i : ℤ) (s : ℤ_[p])
    (hdenom : 1 - (teichmullerChar p hp2 K (2 : ZMod p)) ^ (1 - i) *
        principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s) ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        (-(1 - (teichmullerChar p hp2 K (2 : ZMod p)) ^ (1 - i) *
            principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s))⁻¹) *
          zetaBranchPartialSum p hp2 K i s n)
      atTop (𝓝 (padicZetaBranch p hp2 K i s)) := by
  have h2_val :
      liftDirichletChar ((teichmullerCharLevelOne p hp2 K) ^ (1 - i))
          (PadicInt.intUnit (two_not_dvd hp2)) =
        (teichmullerChar p hp2 K (2 : ZMod p)) ^ (1 - i) := by
    rw [liftDirichletChar_zpow_apply,
      liftDirichletChar_teichmullerCharLevelOne_intUnit hp2 (two_not_dvd hp2)]
    simp
  have hdenom' :
      1 - liftDirichletChar ((teichmullerCharLevelOne p hp2 K) ^ (1 - i))
            (PadicInt.intUnit (two_not_dvd hp2)) *
          principalPow p (PadicInt.intUnit (two_not_dvd hp2)) (1 - s) ≠ 0 := by
    rwa [h2_val]
  have htend := tendsto_dirichletExpansionPartialSum_eq hp2
    ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) s hdenom'
  rw [← padicZetaBranch_def] at htend
  refine htend.congr fun n ↦ ?_
  rw [h2_val, zetaBranchPartialSum_eq_dirichlet]

/-- Analyticity of the $i$-th $p$-adic zeta branch $\zeta_{p, i}(s) = L_p(s, \omega^{1 - i})$ on
the entire closed unit disc $\mathbb{Z}_p$ whenever $i \not\equiv 1 \pmod{p - 1}$. -/
theorem analyticOnNhd_padicZetaBranchPadic_of_not_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] {i : ℤ} (hi : ¬ ((p - 1 : ℕ) : ℤ) ∣ (1 - i)) :
    AnalyticOnNhd ℚ_[p] (padicZetaBranchPadic p hp2 K i) (Metric.closedBall (0 : ℚ_[p]) 1) :=
  analyticOnNhd_padicLFunctionPadic_of_ne_one hp2
    (fun h1 ↦ hi ((teichmullerCharLevelOne_zpow_eq_one_iff hp2 (1 - i)).mp h1))

/-- Simple pole at $s = 1$ for the branch $i = 1$, $\zeta_{p, 1}(s) = L_p(s, \mathbf{1})$:
$\mathrm{ord}_{s = 1} \zeta_{p, 1}(s) = -1$. -/
theorem meromorphicOrderAt_padicZetaBranchPadic_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] :
    meromorphicOrderAt (padicZetaBranchPadic p hp2 K 1) 1 = (-1 : WithTop ℤ) := by
  have heq : padicZetaBranchPadic p hp2 K 1 =
      padicLFunctionPadic p hp2 (1 : DirichletCharacter K (p ^ 1)) := by
    ext s
    simp [padicZetaBranchPadic]
  rw [heq]
  exact meromorphicOrderAt_padicLFunctionPadic_one hp2

/-- Identical vanishing of even branches $\zeta_{p, i}(s) = 0$ on $\mathbb{Z}_p$ whenever $i$ is
even (so $1 - i$ is odd and $\omega^{1 - i}(-1) = -1$). -/
theorem padicZetaBranch_eq_zero_of_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    {i : ℤ} (hi : Even i) (s : ℤ_[p]) :
    padicZetaBranch p hp2 K i s = 0 := by
  rw [padicZetaBranch_def]
  refine padicLFunction_eq_zero_of_odd hp2 _ ?_ s
  have hval :
      ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) (-1 : ZMod (p ^ 1)) =
        (liftDirichletChar ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) (-1 : ℤ_[p]ˣ)) := by
    rw [liftDirichletChar_neg_one]
  rw [hval, liftDirichletChar_zpow_apply]
  have hneg1 : (-1 : ℤ_[p]ˣ) = PadicInt.intUnit (p := p) (by
      intro hdvd
      exact (Fact.out : p.Prime).not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd)) :
        ¬ (p : ℤ) ∣ (-1 : ℤ)) := by
    apply Units.ext
    rw [PadicInt.val_intUnit]
    simp
  rw [hneg1, liftDirichletChar_teichmullerCharLevelOne_intUnit hp2]
  simp only [Int.cast_neg, Int.cast_one, teichmullerChar_neg_one]
  rcases hi with ⟨k, rfl⟩
  have hodd : Odd (1 - (k + k)) := ⟨-k, by ring⟩
  exact hodd.neg_one_zpow

/-- Bernoulli-number interpolation for the $i$-th $p$-adic zeta branch
$\zeta_{p, i}(s) = L_p(s, \omega^{1 - i})$: when $k \ge 1$ satisfies
$(p - 1) \mid (1 - i - k)$ (i.e. $k \equiv 1 - i \pmod{p - 1}$ so
$\omega^{1 - i - k} = \mathbf{1}$), $\zeta_{p, i}(1 - k) = -(1 - p^{k - 1}) B_k / k$. -/
theorem padicZetaBranch_one_sub_nat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    {i : ℤ} {k : ℕ} (hk : 1 ≤ k) (hcong : ((p - 1 : ℕ) : ℤ) ∣ (1 - i - (k : ℤ))) :
    padicZetaBranch p hp2 K i (1 - (k : ℤ_[p])) =
      -(1 - (p : K) ^ (k - 1)) * ((_root_.bernoulli k : K) / (k : K)) := by
  rw [padicZetaBranch_def]
  refine padicLFunction_one_sub_nat_of_twist_eq_one hp2 _ hk ?_
  have htwist :
      teichmullerTwist p hp2 ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) k =
        (teichmullerCharLevelOne p hp2 K) ^ (1 - i) *
          (teichmullerCharLevelOne p hp2 K)⁻¹ ^ k := by
    change DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_left 1 1))
        ((teichmullerCharLevelOne p hp2 K) ^ (1 - i)) *
      (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (Nat.le_max_right 1 1))
        (teichmullerCharLevelOne p hp2 K))⁻¹ ^ k = _
    simp only [DirichletCharacter.changeLevel_self]
  rw [htwist]
  have hinv_pow :
      (teichmullerCharLevelOne p hp2 K)⁻¹ ^ k =
        (teichmullerCharLevelOne p hp2 K) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hinv_pow, ← zpow_add, teichmullerCharLevelOne_zpow_eq_one_iff hp2]
  simpa [sub_eq_add_neg] using hcong

end ZetaBranches

/-! ### 3. Genuine-carrier counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- **Erratum 1 counterexample** (Corollary 3.1, line 140 of `Bernoulli-p-adic-Dirichlet.tex`):
Knospe writes *"$L_p(s, \chi)$ is analytic in $s \in \mathbb{Z}_p$, except a simple pole at
$s = 1$ for $\chi = \omega$"*, immediately before writing $\zeta_{p, i}(s) = L_p(s, \omega^{1-i})$
on line 141 (where $i = 1$ gives $\zeta_{p, 1}(s) = L_p(s, \mathbf{1})$).
For every odd prime $p \neq 2$ (e.g. $p = 3$), $\chi = \omega$ is an odd character
($\omega(-1) = -1$), so $L_p(s, \omega) = 0$ identically on $\mathbb{Z}_p$ and is **analytic** at
$s = 1$ with no pole; the simple pole at $s = 1$ occurs instead at the **trivial** character
$\chi = \mathbf{1}$ (corresponding to branch $i = 1$ of
$\zeta_{p, i}(s) = L_p(s, \omega^{1-i})$). -/
theorem erratum_cor31_pole_at_trivial_not_teichmuller :
    (∀ s : ℤ_[3],
      padicLFunction 3 (by decide) (teichmullerCharLevelOne 3 (by decide) ℚ_[3]) s = 0) ∧
    AnalyticAt ℚ_[3]
      (padicLFunctionPadic 3 (by decide) (teichmullerCharLevelOne 3 (by decide) ℚ_[3])) 1 ∧
    meromorphicOrderAt
      (padicLFunctionPadic 3 (by decide) (1 : DirichletCharacter ℚ_[3] (3 ^ 1))) 1 =
      (-1 : WithTop ℤ) := by
  have hp2 : (3 : ℕ) ≠ 2 := by decide
  refine ⟨?_, ?_, meromorphicOrderAt_padicLFunctionPadic_one hp2⟩
  · intro s
    have hz := padicZetaBranch_eq_zero_of_even (p := 3) hp2 (K := ℚ_[3])
      (i := 0) ⟨0, rfl⟩ s
    rw [padicZetaBranch_def, sub_zero, zpow_one] at hz
    exact hz
  · have han := analyticOnNhd_padicZetaBranchPadic_of_not_dvd (p := 3) hp2 (K := ℚ_[3])
      (i := 0) (by decide) 1 (by simp)
    have hfun :
        padicZetaBranchPadic 3 hp2 ℚ_[3] 0 =
          padicLFunctionPadic 3 hp2 (teichmullerCharLevelOne 3 hp2 ℚ_[3]) := by
      ext s
      rw [padicZetaBranchPadic_def, sub_zero, zpow_one]
    rwa [hfun] at han

/-- **Erratum 2 counterexample** (Section 1, lines 90 and 98 of `Bernoulli-p-adic-Dirichlet.tex`):
Section 1 chooses $c \in \mathbb{Z}$ assuming only $c \neq 1$ and $c \notin p\mathbb{Z}$, and
writes $L_p(s, \chi) = \frac{-1}{1 - \chi(c)\langle c \rangle^{1-s}} \int_{\mathbb{Z}_p^\times}
\chi\omega^{-1}(a)\langle a \rangle^{-s}\, dE_{1,c}$. For $p = 3$, $c = -1$ satisfies $c \neq 1$
and $3 \nmid c$, yet $\langle -1 \rangle = 1$, so for $\chi = \mathbf{1}$ the denominator
$1 - \chi(-1)\langle -1 \rangle^{1-s}$ vanishes identically for **all** $s \in \mathbb{Z}_3$
(including every $s \neq 1$). -/
theorem erratum_sec1_c_neg_one_vanishes_denominator :
    ((-1 : ℤ) ≠ 1) ∧
    (¬ ((3 : ℤ) ∣ (-1 : ℤ))) ∧
    ∀ s : ℤ_[3],
      1 - liftDirichletChar (1 : DirichletCharacter ℚ_[3] (3 ^ 1))
            (PadicInt.intUnit (p := 3) (by decide : ¬ (3 : ℤ) ∣ (-1 : ℤ))) *
          principalPow 3
            (PadicInt.intUnit (p := 3) (by decide : ¬ (3 : ℤ) ∣ (-1 : ℤ))) (1 - s) = 0 := by
  refine ⟨by decide, by decide, fun s ↦ ?_⟩
  have hu : PadicInt.intUnit (p := 3) (by decide : ¬ (3 : ℤ) ∣ (-1 : ℤ)) = (-1 : ℤ_[3]ˣ) := by
    apply Units.ext
    rw [PadicInt.val_intUnit]
    simp
  have hprin : principalUnit 3 (-1 : ℤ_[3]ˣ) = 1 := by
    have hm := teichmullerUnit_mul_principalUnit (p := 3) (-1 : ℤ_[3]ˣ)
    rw [teichmullerUnit_neg_one (by decide)] at hm
    exact mul_left_cancel (hm.trans (mul_one (-1 : ℤ_[3]ˣ)).symm)
  rw [hu, liftDirichletChar_one, one_mul, principalPow_eq_principalPowPadic, principalPowPadic_def,
    hprin]
  have hsub0 : (((1 : ℤ_[3]ˣ) : ℚ_[3]) - 1) = 0 := by simp
  rw [hsub0, Padic.oneAddPowSeries_zero, PowerSeries.evalAt_one, map_one, sub_self]

/-- **Erratum 3 counterexample** (Section 3, Corollary 3.1, lines 138–141 of
`Bernoulli-p-adic-Dirichlet.tex`):
For $c = 2$, even when $\chi$ is an **even** nontrivial character ($\chi \neq \mathbf{1}$, so
$L_p(s, \chi)$ is analytic at $s = 1$), the denominator $1 - \chi(2)\langle 2 \rangle^{1-s}$ of
Corollary 3.1 vanishes at $s = 1$ whenever $\chi(2) = 1$. Concretely, for $p = 17$ and the even
nontrivial quadratic character $\chi = \omega^8 \pmod{17}$ ($\chi(-1) = 1$, $\chi \neq \mathbf{1}$),
$2^8 = 256 \equiv 1 \pmod{17}$ gives $\chi(2) = \omega(2)^8 = \omega(2^8) = 1$, so at $s = 1$
both the denominator $1 - \chi(2)\langle 2 \rangle^{1-s}$ and the Dirichlet limit vanish while
$L_{17}(s, \chi)$ is analytic at $s = 1$. -/
theorem erratum_cor31_c_two_vanishes_at_s_one :
    let χ : DirichletCharacter ℚ_[17] (17 ^ 1) :=
      (teichmullerCharLevelOne 17 (by decide) ℚ_[17]) ^ (8 : ℤ)
    χ ≠ 1 ∧
    χ (-1) = 1 ∧
    AnalyticAt ℚ_[17] (padicLFunctionPadic 17 (by decide) χ) 1 ∧
    1 - liftDirichletChar χ (PadicInt.intUnit (two_not_dvd (p := 17) (by decide))) *
        principalPow 17 (PadicInt.intUnit (two_not_dvd (p := 17) (by decide)))
          (1 - (1 : ℤ_[17])) = 0 := by
  have hp2 : (17 : ℕ) ≠ 2 := by decide
  intro χ
  have hχ_ne1 : χ ≠ 1 := by
    dsimp only [χ]
    rw [ne_eq, teichmullerCharLevelOne_zpow_eq_one_iff hp2]
    decide
  refine ⟨hχ_ne1, ?_, ?_, ?_⟩
  · dsimp only [χ]
    rw [← liftDirichletChar_neg_one, liftDirichletChar_zpow_apply]
    have hneg1 :
        (-1 : ℤ_[17]ˣ) = PadicInt.intUnit (p := 17) (by decide : ¬ (17 : ℤ) ∣ (-1 : ℤ)) := by
      apply Units.ext
      rw [PadicInt.val_intUnit]
      simp
    rw [hneg1, liftDirichletChar_teichmullerCharLevelOne_intUnit hp2]
    simp only [Int.cast_neg, Int.cast_one, teichmullerChar_neg_one]
    norm_num
  · exact analyticOnNhd_padicLFunctionPadic_of_ne_one hp2 hχ_ne1 1 (by simp)
  · rw [one_sub_two_factor_eq_zero_iff hp2]
    refine ⟨?_, rfl⟩
    dsimp only [χ]
    rw [liftDirichletChar_zpow_apply,
      liftDirichletChar_teichmullerCharLevelOne_intUnit hp2 (two_not_dvd hp2)]
    simp only [Int.cast_ofNat]
    have hz8 : (8 : ℤ) = ((8 : ℕ) : ℤ) := rfl
    rw [hz8, zpow_natCast, ← map_pow]
    have h256 : ((2 : ZMod 17) ^ 8) = (1 : ZMod 17) := by decide
    rw [h256, map_one]

end ErrataCounterexamples

end Papers.arxiv_2012_15271
