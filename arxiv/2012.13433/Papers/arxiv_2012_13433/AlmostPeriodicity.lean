module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2012_13433.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# Bohr-Set Almost-Periodicity for Dense Sumsets

Formalization of the Bohr-set almost-periodicity theorems from Section 2 of `arXiv:2012.13433v1`:

1. **Convolution $L^q$ lower bound and almost-periodicity reduction**
   (`rpow_sum_addConvolution_ge`, `exists_vadd_bohrFinset_inter_ge_of_rpow_sum_le`):
   for $q \ge 1$ and subsets $A, B \subseteq G$ with $|A| \ge \alpha |G|$, $|B| \ge \beta |G|$,
   $\kappa = \sqrt{\alpha\beta}$, Jensen's inequality yields
   $\sum_{x \in G} (A * B)(x)^q \ge \kappa^{2q} |G|^{q+1}$, and any nonempty Bohr set
   $\mathcal{B}$ obeying the convolution $L^q$-almost-periodicity bound
   $\sum_{x \in G} \sum_{t \in \mathcal{B}} |(A * B)(x + t) - (A * B)(x)|^q \le
   (\eta \kappa |G|)^q |\mathcal{B}| |G|$ admits a translate $x + \mathcal{B}$ with
   $|(A + B) \cap (x + \mathcal{B})| \ge (1 - (\eta/\kappa)^q) |\mathcal{B}|$.
2. **Empirical Fourier $L^{2m}$ and Croot–Łaba–Sisask $L^q$-almost-periodicity**
   (`exists_charSet_rpow_even_moment_addConvolution_sub_le`,
   `exists_bohrFinset_rpow_norm_addConvolution_sub_le`,
   `not_exists_abs_const_rpow_norm_addConvolution_sub_le_of_le`,
   `exists_bohrFinset_cls_almostPeriod`, Theorem 4 / `\label{t:CLS}` and eq. `\eqref{f:CLS}`):
   there exist genuine absolute constants $c > 0$ and $C > 0$ (namely $c = 1/2$ and $C = 769$,
   quantified outside $\forall G$) such that for every finite additive abelian group $G$,
   $q \ge 2$, $\varepsilon \in (0, 1)$, and subsets $A, B \subseteq G$ with $|A| \ge \alpha |G|$,
   $|B| \ge \beta |G|$, and $\kappa = \sqrt{\alpha\beta}$, empirical Fourier sampling at even
   exponent $2\lceil q/2 \rceil$ yields a character set $\Gamma$ with
   $|\Gamma| \le C q / \varepsilon^2$ and a shift $x \in G$ satisfying
   $|(A + B) \cap (x + \mathrm{Bohr}(\Gamma, c\varepsilon))| \ge
   (1 - (\varepsilon/\kappa)^q) |\mathrm{Bohr}(\Gamma, c\varepsilon)|$.

(Theorem 3 / `\label{t:Green_AP}`, Green's Bohr-set almost-periodicity in $\mathbb{Z}/p\mathbb{Z}$,
is formalized in `Papers.arxiv_2012_13433.GreenAlmostPeriodicity`.)

## Main declarations

- `Papers.arxiv_2012_13433.rpow_sum_addConvolution_ge`
- `Papers.arxiv_2012_13433.exists_vadd_bohrFinset_inter_ge_of_rpow_sum_le`
- `Papers.arxiv_2012_13433.exists_charSet_rpow_even_moment_addConvolution_sub_le`
- `Papers.arxiv_2012_13433.exists_bohrFinset_rpow_norm_addConvolution_sub_le`
- `Papers.arxiv_2012_13433.not_exists_abs_const_rpow_norm_addConvolution_sub_le_of_le`
- `Papers.arxiv_2012_13433.exists_bohrFinset_cls_almostPeriod`

## Source correspondence

- `main.tex` (`arXiv:2012.13433v1`):
  - Section 2, Theorem 4 (`\label{t:CLS}`, lines 295–315, eq. `\eqref{f:CLS}`):
    `exists_bohrFinset_cls_almostPeriod`, `exists_bohrFinset_rpow_norm_addConvolution_sub_le`,
    `not_exists_abs_const_rpow_norm_addConvolution_sub_le_of_le`,
    `rpow_sum_addConvolution_ge`, `exists_vadd_bohrFinset_inter_ge_of_rpow_sum_le`.

## Formalization Notes

- In the justification of Theorem 4 (`main.tex`, line 310), the intermediate $L^q$ convolution
  almost-periodicity bound $\sum_x \sum_{t \in \mathcal{B}} |(A * B)(x + t) - (A * B)(x)|^q \le
  (\varepsilon \kappa N)^q |\mathcal{B}| N$ from Croot–Łaba–Sisask (Theorem 1.2) holds with
  absolute constants $c, C > 0$ for the **exact** densities $\alpha = |A|/N, \beta = |B|/N$
  (`exists_bohrFinset_rpow_norm_addConvolution_sub_le`), whereas under loose density lower bounds
  $|A| \ge \alpha N, |B| \ge \beta N$ with $\alpha, \beta$ allowed to be arbitrarily smaller than
  $|A|/N, |B|/N$ it fails for every choice of absolute constants $c, C > 0$
  (`not_exists_abs_const_rpow_norm_addConvolution_sub_le_of_le`). Theorem 4 itself
  (`exists_bohrFinset_cls_almostPeriod`) holds with genuine absolute constants $c, C > 0$ under
  $|A| \ge \alpha N, |B| \ge \beta N$ via monotonicity $1 - (\varepsilon/\kappa)^q \le
  1 - (\varepsilon/\kappa')^q$ for $\kappa' = \sqrt{(|A|/N)(|B|/N)} \ge \kappa$.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators Pointwise ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2012_13433

/-! ### Convolution $L^q$ Lower Bound and Reduction to Sumset Bohr Intersection -/

section ConvolutionReduction

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Lower bound `κ ^ (2 * q) * N ^ (q + 1) ≤ ∑ x : G, (A.addConvolution B x : ℝ) ^ q` for
`1 ≤ q`, `α * N ≤ #A`, `β * N ≤ #B`, and `κ = Real.sqrt (α * β)`. -/
theorem rpow_sum_addConvolution_ge (A B : Finset G) {α β κ q : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hA : α * (Fintype.card G : ℝ) ≤ #A) (hB : β * (Fintype.card G : ℝ) ≤ #B)
    (hκ : κ = Real.sqrt (α * β)) (hq : 1 ≤ q) :
    κ ^ (2 * q) * (Fintype.card G : ℝ) ^ (q + 1) ≤
      ∑ x : G, (A.addConvolution B x : ℝ) ^ q := by
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq0 : 0 < q := by linarith
  have hκ0 : 0 ≤ κ := hκ ▸ Real.sqrt_nonneg _
  have hsum_conv : ∑ x : G, (A.addConvolution B x : ℝ) = (#A : ℝ) * #B := by
    exact_mod_cast Finset.sum_addConvolution_eq_mul A B
  have hκ_sq : κ ^ 2 = α * β := by
    rw [hκ, Real.sq_sqrt (mul_nonneg hα0 hβ0)]
  have hprod_lb : κ ^ 2 * N ^ 2 ≤ ∑ x : G, (A.addConvolution B x : ℝ) := by
    rw [hsum_conv]
    calc κ ^ 2 * N ^ 2 = (α * N) * (β * N) := by rw [hκ_sq]; ring
      _ ≤ (#A : ℝ) * #B := mul_le_mul hA hB (mul_nonneg hβ0 hNpos.le) (Nat.cast_nonneg _)
  have hjensen := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun x : G ↦ (A.addConvolution B x : ℝ)) hq (fun _ _ ↦ Nat.cast_nonneg _)
  rw [Finset.card_univ] at hjensen
  have hpow_lb : (κ ^ 2 * N ^ 2) ^ q ≤ (∑ x : G, (A.addConvolution B x : ℝ)) ^ q :=
    Real.rpow_le_rpow (by positivity) hprod_lb hq0.le
  have hpow_id : (κ ^ 2 * N ^ 2) ^ q = κ ^ (2 * q) * N ^ (2 * q) := by
    rw [Real.mul_rpow (sq_nonneg κ) (sq_nonneg N), ← Real.rpow_natCast κ 2,
      ← Real.rpow_natCast N 2, ← Real.rpow_mul hκ0, ← Real.rpow_mul hNpos.le]
    norm_num
  have hN_split : N ^ (2 * q) = N ^ (q - 1) * N ^ (q + 1) := by
    rw [← Real.rpow_add hNpos]
    congr 1; ring
  have hN_qm1_pos : 0 < N ^ (q - 1) := Real.rpow_pos_of_pos hNpos _
  have hcomb : N ^ (q - 1) * (κ ^ (2 * q) * N ^ (q + 1)) ≤
      N ^ (q - 1) * ∑ x : G, (A.addConvolution B x : ℝ) ^ q := by
    calc N ^ (q - 1) * (κ ^ (2 * q) * N ^ (q + 1))
        = (κ ^ 2 * N ^ 2) ^ q := by rw [hpow_id, hN_split]; ring
      _ ≤ (∑ x : G, (A.addConvolution B x : ℝ)) ^ q := hpow_lb
      _ ≤ N ^ (q - 1) * ∑ x : G, (A.addConvolution B x : ℝ) ^ q := hjensen
  exact le_of_mul_le_mul_left hcomb hN_qm1_pos

private lemma card_bohrFinset_sdiff_add_translate {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A B B_set : Finset H) (x : H) :
    (#{t ∈ B_set | x + t ∉ A + B} : ℝ) =
      (#B_set : ℝ) - (#((A + B) ∩ (x +ᵥ B_set)) : ℝ) := by
  have hsdiff : #{t ∈ B_set | x + t ∉ A + B} + #{t ∈ B_set | x + t ∈ A + B} = #B_set := by
    have heq : {t ∈ B_set | x + t ∉ A + B} = B_set \ {t ∈ B_set | x + t ∈ A + B} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B_set)
  have hbij : #{t ∈ B_set | x + t ∈ A + B} = #((A + B) ∩ (x +ᵥ B_set)) := by
    refine Finset.card_bij (fun t _ ↦ x + t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_inter, Finset.mem_vadd_finset]
      exact ⟨ht.2, ⟨t, ht.1, rfl⟩⟩
    · intro t₁ _ t₂ _ h
      exact add_left_cancel h
    · intro y hy
      rw [Finset.mem_inter, Finset.mem_vadd_finset] at hy
      obtain ⟨hyAB, t, htB, rfl⟩ := hy
      exact ⟨t, Finset.mem_filter.mpr ⟨htB, hyAB⟩, rfl⟩
  rw [hbij] at hsdiff
  have hreal : (#{t ∈ B_set | x + t ∉ A + B} : ℝ) + (#((A + B) ∩ (x +ᵥ B_set)) : ℝ) =
      (#B_set : ℝ) := by
    exact_mod_cast hsdiff
  linarith

/-- Reduction from convolution $L^q$-almost-periodicity on a nonempty Bohr set `B_set` to the
existence of a shift `x : G` with `(1 - (η / κ) ^ q) * #B_set ≤ #((A + B) ∩ (x +ᵥ B_set))`. -/
theorem exists_vadd_bohrFinset_inter_ge_of_rpow_sum_le
    (A B B_set : Finset G) (hB_ne : B_set.Nonempty)
    {α β κ η q : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hA : α * (Fintype.card G : ℝ) ≤ #A) (hB : β * (Fintype.card G : ℝ) ≤ #B)
    (hκ : κ = Real.sqrt (α * β)) (hη0 : 0 ≤ η) (hq : 1 ≤ q)
    (hconv : ∑ x : G, ∑ t ∈ B_set,
      |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q ≤
        (η * κ * (Fintype.card G : ℝ)) ^ q * (#B_set : ℝ) * (Fintype.card G : ℝ)) :
    ∃ x : G, (1 - (η / κ) ^ q) * (#B_set : ℝ) ≤ #((A + B) ∩ (x +ᵥ B_set)) := by
  have hκ0 : 0 < κ := hκ ▸ Real.sqrt_pos.mpr (mul_pos hα0 hβ0)
  by_cases hratio : 1 ≤ η / κ
  · refine ⟨0, ?_⟩
    have hpow1 : 1 ≤ (η / κ) ^ q := Real.one_le_rpow hratio (by linarith)
    have hnonpos : (1 - (η / κ) ^ q) * (#B_set : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow1) (Nat.cast_nonneg _)
    exact hnonpos.trans (Nat.cast_nonneg _)
  push Not at hratio
  by_contra hall
  push Not at hall
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hBpos : (0 : ℝ) < #B_set := Nat.cast_pos.mpr hB_ne.card_pos
  have hinner : ∀ x : G,
      (η / κ) ^ q * (#B_set : ℝ) * (A.addConvolution B x : ℝ) ^ q <
        ∑ t ∈ B_set, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q ∨
      ((A.addConvolution B x : ℝ) = 0 ∧
        0 ≤ ∑ t ∈ B_set,
          |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q) := by
    intro x
    rcases Nat.eq_zero_or_pos (A.addConvolution B x) with h0 | hpos
    · right
      refine ⟨by simp [h0], Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) _⟩
    · left
      let Sx := B_set.filter fun t ↦ x + t ∉ A + B
      have hSx_gt : (η / κ) ^ q * (#B_set : ℝ) < (#Sx : ℝ) := by
        have hdiff := card_bohrFinset_sdiff_add_translate A B B_set x
        have hxlt := hall x
        dsimp [Sx]
        linarith
      have hsub_le : ∑ t ∈ Sx, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q ≤
          ∑ t ∈ B_set, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have heq_Sx : ∑ t ∈ Sx, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q =
          (#Sx : ℝ) * (A.addConvolution B x : ℝ) ^ q := by
        have hterm : ∀ t ∈ Sx,
            |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q =
              (A.addConvolution B x : ℝ) ^ q := by
          intro t ht
          have hnot : x + t ∉ A + B := (Finset.mem_filter.mp ht).2
          have hconv0 : A.addConvolution B (x + t) = 0 := by
            by_contra hne
            exact hnot (Finset.addConvolution_pos.mp (Nat.pos_of_ne_zero hne))
          simp only [hconv0, CharP.cast_eq_zero, zero_sub, abs_neg]
          rw [abs_of_nonneg (Nat.cast_nonneg (A.addConvolution B x))]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hconv_pos : 0 < (A.addConvolution B x : ℝ) ^ q :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos) _
      calc (η / κ) ^ q * (#B_set : ℝ) * (A.addConvolution B x : ℝ) ^ q
          < (#Sx : ℝ) * (A.addConvolution B x : ℝ) ^ q :=
            mul_lt_mul_of_pos_right hSx_gt hconv_pos
        _ = ∑ t ∈ Sx, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q :=
            heq_Sx.symm
        _ ≤ ∑ t ∈ B_set, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q :=
            hsub_le
  have hsum_gt :
      (η / κ) ^ q * (#B_set : ℝ) * ∑ x : G, (A.addConvolution B x : ℝ) ^ q <
        ∑ x : G, ∑ t ∈ B_set,
          |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q := by
    rw [Finset.mul_sum]
    have hex_pos : ∃ x : G, 0 < A.addConvolution B x := by
      have hApos : 0 < #A := by
        have : 0 < α * N := mul_pos hα0 hNpos
        exact Nat.cast_pos.mp (lt_of_lt_of_le this hA)
      have hBpos' : 0 < #B := by
        have : 0 < β * N := mul_pos hβ0 hNpos
        exact Nat.cast_pos.mp (lt_of_lt_of_le this hB)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hApos
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hBpos'
      exact ⟨a + b, Finset.addConvolution_pos.mpr (Finset.add_mem_add ha hb)⟩
    obtain ⟨x₀, hx₀⟩ := hex_pos
    refine Finset.sum_lt_sum ?_ ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · intro x _
      rcases hinner x with hlt | ⟨h0, hge⟩
      · exact hlt.le
      · rw [h0] at hge ⊢
        rw [Real.zero_rpow (by linarith), mul_zero]
        exact hge
    · rcases hinner x₀ with hlt | ⟨h0, _⟩
      · exact hlt
      · have : (0 : ℝ) < A.addConvolution B x₀ := Nat.cast_pos.mpr hx₀
        linarith
  have hlb := rpow_sum_addConvolution_ge A B hα0.le hβ0.le hA hB hκ hq
  have hfactor_nonneg : 0 ≤ (η / κ) ^ q * (#B_set : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hη0 hκ0.le) _) hBpos.le
  have hid : (η / κ) ^ q * (#B_set : ℝ) * (κ ^ (2 * q) * N ^ (q + 1)) =
      (η * κ * N) ^ q * (#B_set : ℝ) * N := by
    have h1 : (η / κ) ^ q = η ^ q / κ ^ q := Real.div_rpow hη0 hκ0.le q
    have h2 : (η * κ * N) ^ q = η ^ q * κ ^ q * N ^ q := by
      rw [Real.mul_rpow (mul_nonneg hη0 hκ0.le) hNpos.le, Real.mul_rpow hη0 hκ0.le]
    have h3 : κ ^ (2 * q) = κ ^ q * κ ^ q := by
      rw [← Real.rpow_add hκ0]; congr 1; ring
    have h4 : N ^ (q + 1) = N ^ q * N := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    rw [h1, h2, h3, h4]
    have hκq_ne : κ ^ q ≠ 0 := (Real.rpow_pos_of_pos hκ0 q).ne'
    field_simp [hκq_ne]
  have hcontra : (η * κ * N) ^ q * (#B_set : ℝ) * N <
      ∑ x : G, ∑ t ∈ B_set,
        |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q := by
    calc (η * κ * N) ^ q * (#B_set : ℝ) * N
        = (η / κ) ^ q * (#B_set : ℝ) * (κ ^ (2 * q) * N ^ (q + 1)) := hid.symm
      _ ≤ (η / κ) ^ q * (#B_set : ℝ) * ∑ x : G, (A.addConvolution B x : ℝ) ^ q :=
          mul_le_mul_of_nonneg_left hlb hfactor_nonneg
      _ < ∑ x : G, ∑ t ∈ B_set,
            |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q := hsum_gt
  linarith

end ConvolutionReduction

/-! ### Empirical Fourier Approximation and Even-Moment Sub-Gaussian Bounds -/

section EmpiricalFourierMoment

private lemma exp_mul_le_cosh_add_sinh_mul (t : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp (t * x) ≤ Real.cosh t + Real.sinh t * x := by
  have hx' := abs_le.mp hx
  have hconv := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1 + x) / 2 by linarith) (show 0 ≤ (1 - x) / 2 by linarith) (by ring)
  have hlhs : ((1 + x) / 2) • t + ((1 - x) / 2) • (-t) = t * x := by
    simp only [smul_eq_mul]; ring
  have hrhs : ((1 + x) / 2) • Real.exp t + ((1 - x) / 2) • Real.exp (-t) =
      Real.cosh t + Real.sinh t * x := by
    rw [Real.cosh_eq, Real.sinh_eq]; simp only [smul_eq_mul]; ring
  rwa [hlhs, hrhs] at hconv

private lemma cosh_le_exp_sq_div_two_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) :
    Real.cosh s ≤ Real.exp (s ^ 2 / 2) := by
  have h1 : Real.cosh s ≤ Real.exp (|s| ^ 2 / 2) := by
    have hb1 := (abs_sub_le_iff.mp (Real.exp_bound hs (by decide : 0 < 4))).1
    have hb2 := (abs_sub_le_iff.mp
      (Real.exp_bound (by simpa using hs : |-s| ≤ 1) (by decide : 0 < 4))).1
    rw [abs_neg] at hb2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one] at hb1 hb2
    have h4 : 0 ≤ |s| ^ 4 := by positivity
    have hsq1 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    have hsq2 : (-s) ^ 2 = |s| ^ 2 := by rw [neg_sq, sq_abs]
    have hcube : (-s) ^ 3 = -(s ^ 3) := by ring
    have hfourth : (|s| ^ 2 / 2) ^ 2 / 2 = |s| ^ 4 / 8 := by ring
    have hcosh : Real.cosh s ≤ 1 + (|s| ^ 2 / 2) + (|s| ^ 2 / 2) ^ 2 / 2 := by
      rw [Real.cosh_eq]; linarith
    have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ |s| ^ 2 / 2 by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    linarith
  rwa [sq_abs] at h1

private lemma cosh_le_exp_sq_div_two (t : ℝ) :
    Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  by_cases ht : 2 ≤ |t|
  · have htsq : |t| ≤ |t| ^ 2 / 2 := by nlinarith
    have he1 : Real.exp t ≤ Real.exp (t ^ 2 / 2) :=
      Real.exp_le_exp.mpr ((le_abs_self t).trans (htsq.trans_eq (by rw [sq_abs])))
    have he2 : Real.exp (-t) ≤ Real.exp (t ^ 2 / 2) :=
      Real.exp_le_exp.mpr ((neg_le_abs t).trans (htsq.trans_eq (by rw [sq_abs])))
    rw [Real.cosh_eq]; linarith
  · push Not at ht
    have hs : |t / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hhalf := cosh_le_exp_sq_div_two_of_abs_le_one hs
    have hcosh_double : Real.cosh t = 2 * (Real.cosh (t / 2)) ^ 2 - 1 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (Real.exp t + Real.exp (-t)) / 2
          = (Real.exp (t / 2) ^ 2 + Real.exp (-(t / 2)) ^ 2) / 2 := by rw [h1, h2]
        _ = 2 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 -
              Real.exp (t / 2) * Real.exp (-(t / 2)) := by ring
        _ = 2 * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 - 1 := by rw [h3]
    have hsq_exp : (Real.exp ((t / 2) ^ 2 / 2)) ^ 2 = Real.exp (t ^ 2 / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_quad : 2 * Real.exp (t ^ 2 / 4) - 1 ≤ Real.exp (t ^ 2 / 2) := by
      have hsq : 0 ≤ (Real.exp (t ^ 2 / 4) - 1) ^ 2 := sq_nonneg _
      have he : Real.exp (t ^ 2 / 2) = (Real.exp (t ^ 2 / 4)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith
    have hcosh_nonneg : 0 ≤ Real.cosh (t / 2) := (Real.cosh_pos _).le
    have hpow : (Real.cosh (t / 2)) ^ 2 ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ 2 :=
      pow_le_pow_left₀ hcosh_nonneg hhalf 2
    linarith

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (n + 1) (ih.trans ?_)
    exact Nat.pow_le_pow_left (Nat.le_succ n) n

private lemma weighted_sum_pow_two_mul_le {α : Type*} [Fintype α] {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    {X : α → ℝ} (hX0 : ∑ a, w a * X a = 0) {B : ℝ} (hB : 0 < B)
    (hX : ∀ a, |X a| ≤ B) :
    (∑ γ : Fin k → α, (∏ i, w (γ i)) * (∑ i, X (γ i)) ^ (2 * m)) ≤
      (12 * (m : ℝ) * (k : ℝ) * B ^ 2) ^ m := by
  classical
  let W : (Fin k → α) → ℝ := fun γ ↦ ∏ i : Fin k, w (γ i)
  have hW0 : ∀ γ, 0 ≤ W γ := fun γ ↦ Finset.prod_nonneg fun i _ ↦ hw0 (γ i)
  have hmgf_single : ∀ t : ℝ, ∑ a : α, w a * Real.exp (t * X a) ≤ Real.exp ((t * B) ^ 2 / 2) := by
    intro t
    have hpt : ∀ a : α, w a * Real.exp (t * X a) ≤
        w a * (Real.cosh (t * B) + Real.sinh (t * B) * (X a / B)) := fun a ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hw0 a)
      have hid : t * X a = (t * B) * (X a / B) := by field_simp [hB.ne']
      rw [hid]
      refine exp_mul_le_cosh_add_sinh_mul (t * B) ?_
      rw [abs_div, abs_of_pos hB, div_le_one hB]
      exact hX a
    calc ∑ a : α, w a * Real.exp (t * X a)
        ≤ ∑ a : α, w a * (Real.cosh (t * B) + Real.sinh (t * B) * (X a / B)) :=
          Finset.sum_le_sum fun a _ ↦ hpt a
      _ = Real.cosh (t * B) * ∑ a : α, w a + (Real.sinh (t * B) / B) * ∑ a : α, w a * X a := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = Real.cosh (t * B) := by rw [hw1, hX0]; ring
      _ ≤ Real.exp ((t * B) ^ 2 / 2) := cosh_le_exp_sq_div_two (t * B)
  have hmgf_prod : ∀ t : ℝ, ∑ γ : Fin k → α, W γ * Real.exp (t * ∑ i : Fin k, X (γ i)) ≤
      Real.exp ((k : ℝ) * t ^ 2 * B ^ 2 / 2) := by
    intro t
    have hdecomp : ∀ γ : Fin k → α,
        W γ * Real.exp (t * ∑ i : Fin k, X (γ i)) =
          ∏ i : Fin k, (w (γ i) * Real.exp (t * X (γ i))) := fun γ ↦ by
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    simp_rw [hdecomp]
    rw [← Fintype.prod_sum (fun (_ : Fin k) a ↦ w a * Real.exp (t * X a))]
    calc ∏ _i : Fin k, ∑ a : α, w a * Real.exp (t * X a)
        ≤ ∏ _i : Fin k, Real.exp ((t * B) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun a _ ↦
            mul_nonneg (hw0 a) (Real.exp_pos _).le) (fun _ _ ↦ hmgf_single t)
      _ = (Real.exp ((t * B) ^ 2 / 2)) ^ k := by rw [Finset.prod_const, Finset.card_fin]
      _ = Real.exp ((k : ℝ) * t ^ 2 * B ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set t : ℝ := Real.sqrt (2 * (m : ℝ) / ((k : ℝ) * B ^ 2))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 2 * (m : ℝ) / ((k : ℝ) * B ^ 2) := Real.sq_sqrt (by positivity)
  have hexp_val : (k : ℝ) * t ^ 2 * B ^ 2 / 2 = (m : ℝ) := by
    rw [ht_sq]; field_simp [hk_pos.ne', hB.ne']
  have hpt_pow : ∀ γ : Fin k → α, (∑ i : Fin k, X (γ i)) ^ (2 * m) ≤
      ((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) *
        (Real.exp (t * ∑ i : Fin k, X (γ i)) + Real.exp (-t * ∑ i : Fin k, X (γ i))) := by
    intro γ
    set S : ℝ := ∑ i : Fin k, X (γ i)
    have hterm_le : |t * S| ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.exp |t * S| := by
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg (t * S)) (2 * m + 1)
      exact (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self (2 * m)))).trans hsum
    have hexp_abs : Real.exp |t * S| ≤ Real.exp (t * S) + Real.exp (-t * S) := by
      rcases le_total 0 (t * S) with hts | hts
      · rw [abs_of_nonneg hts]; linarith [Real.exp_pos (-t * S)]
      · rw [abs_of_nonpos hts, ← neg_mul]; linarith [Real.exp_pos (t * S)]
    have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1 : |t * S| ^ (2 * m) ≤
        ((2 * m).factorial : ℝ) * (Real.exp (t * S) + Real.exp (-t * S)) :=
      ((div_le_iff₀ hfac_pos).mp (hterm_le.trans hexp_abs)).trans_eq (mul_comm _ _)
    have hs_eq : S ^ (2 * m) = t⁻¹ ^ (2 * m) * |t * S| ^ (2 * m) := by
      rw [abs_mul, abs_of_pos ht_pos, mul_pow, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ ht_pos.ne', one_pow, one_mul, pow_mul, pow_mul, sq_abs]
    rw [hs_eq]
    calc t⁻¹ ^ (2 * m) * |t * S| ^ (2 * m)
        ≤ t⁻¹ ^ (2 * m) * (((2 * m).factorial : ℝ) * (Real.exp (t * S) + Real.exp (-t * S))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) * (Real.exp (t * S) + Real.exp (-t * S)) := by
          ring
  have hsum_bound : ∑ γ : Fin k → α, W γ * (∑ i : Fin k, X (γ i)) ^ (2 * m) ≤
      2 * ((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) * Real.exp (m : ℝ) := by
    calc ∑ γ : Fin k → α, W γ * (∑ i : Fin k, X (γ i)) ^ (2 * m)
        ≤ ∑ γ : Fin k → α, W γ * (((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) *
            (Real.exp (t * ∑ i : Fin k, X (γ i)) + Real.exp (-t * ∑ i : Fin k, X (γ i)))) :=
          Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (hpt_pow γ) (hW0 γ)
      _ = ((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) *
            ((∑ γ : Fin k → α, W γ * Real.exp (t * ∑ i : Fin k, X (γ i))) +
              (∑ γ : Fin k → α, W γ * Real.exp (-t * ∑ i : Fin k, X (γ i)))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun γ _ ↦ by ring
      _ ≤ ((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) *
            (Real.exp ((k : ℝ) * t ^ 2 * B ^ 2 / 2) +
              Real.exp ((k : ℝ) * (-t) ^ 2 * B ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hmgf_prod t) (hmgf_prod (-t))) (by positivity)
      _ = 2 * ((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) * Real.exp (m : ℝ) := by
          rw [neg_sq, hexp_val]; ring
  have hfac_le : ((2 * m).factorial : ℝ) ≤ (2 * (m : ℝ)) ^ (2 * m) := by
    have hnat : ((2 * m).factorial : ℝ) ≤ (((2 * m) ^ (2 * m) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (factorial_le_pow_self (2 * m))
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hnat
  have ht_inv_pow : t⁻¹ ^ (2 * m) = ((k : ℝ) * B ^ 2 / (2 * (m : ℝ))) ^ m := by
    rw [pow_mul, inv_pow, ht_sq, inv_div]
  have hexp_le_pow : 2 * Real.exp (m : ℝ) ≤ (6 : ℝ) ^ m := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hem : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
      have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexp_eq]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 m
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm
    calc 2 * Real.exp (m : ℝ) ≤ (2 : ℝ) ^ m * (3 : ℝ) ^ m :=
          mul_le_mul h2pow hem (Real.exp_pos _).le (by positivity)
      _ = (6 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  calc ∑ γ : Fin k → α, W γ * (∑ i : Fin k, X (γ i)) ^ (2 * m)
      ≤ 2 * ((2 * m).factorial : ℝ) * t⁻¹ ^ (2 * m) * Real.exp (m : ℝ) := hsum_bound
    _ ≤ 2 * (2 * (m : ℝ)) ^ (2 * m) * ((k : ℝ) * B ^ 2 / (2 * (m : ℝ))) ^ m * Real.exp (m : ℝ) := by
        rw [ht_inv_pow]
        gcongr
    _ = (((2 * (m : ℝ)) ^ 2) ^ m * ((k : ℝ) * B ^ 2 / (2 * (m : ℝ))) ^ m) *
          (2 * Real.exp (m : ℝ)) := by
        rw [pow_mul]; ring
    _ = ((2 * (m : ℝ)) * (k : ℝ) * B ^ 2) ^ m * (2 * Real.exp (m : ℝ)) := by
        rw [← mul_pow]; congr 2; field_simp [hm_pos.ne']
    _ ≤ ((2 * (m : ℝ)) * (k : ℝ) * B ^ 2) ^ m * (6 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hexp_le_pow (by positivity)
    _ = (12 * (m : ℝ) * (k : ℝ) * B ^ 2) ^ m := by rw [← mul_pow]; congr 1; ring

private noncomputable def dftL1Norm {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ χ : AddChar G ℂ, ‖AddChar.dft (fun x ↦ (f x : ℂ)) χ‖

private lemma abs_apply_le_dftL1Norm {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (x : G) : |f x| ≤ dftL1Norm f := by
  have hinv := fourier_inversion_sum (fun y ↦ (f y : ℂ)) x
  have hnorm : |f x| = ‖(f x : ℂ)‖ := (Complex.norm_real (f x)).symm
  rw [hnorm, hinv, norm_mul, norm_inv, Complex.norm_natCast, dftL1Norm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc ‖∑ χ : AddChar G ℂ, AddChar.dft (fun y ↦ (f y : ℂ)) χ * χ x‖
      ≤ ∑ χ : AddChar G ℂ, ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ * χ x‖ := norm_sum_le _ _
    _ = ∑ χ : AddChar G ℂ, ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖ :=
        Finset.sum_congr rfl fun χ _ ↦ by rw [norm_mul, χ.norm_apply, mul_one]

private noncomputable def empTrigPoly {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) {k : ℕ} (γ : Fin k → AddChar G ℂ) (x : G) : ℂ :=
  let M : ℝ := dftL1Norm f
  let φ : AddChar G ℂ → ℂ := fun χ ↦
    let c := AddChar.dft (fun y ↦ (f y : ℂ)) χ
    if c = 0 then 0 else c / (‖c‖ : ℂ)
  ((M : ℂ) / (k : ℂ)) * ∑ i : Fin k, φ (γ i) * (γ i) x

private lemma real_empirical_pointwise_moment_le {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (hMpos : 0 < dftL1Norm f) {k m : ℕ} (hk1 : 1 ≤ k) (hm1 : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hk_ge : 192 * (m : ℝ) * ε⁻¹ ^ 2 ≤ (k : ℝ)) (x : G) :
    let M : ℝ := dftL1Norm f
    let w : AddChar G ℂ → ℝ := fun χ ↦
      ((Fintype.card G : ℝ)⁻¹ * ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖) / M
    ∑ γ : Fin k → AddChar G ℂ, (∏ i, w (γ i)) * |(empTrigPoly f γ x).re - f x| ^ (2 * m) ≤
      (ε * M / 2) ^ (2 * m) := by
  classical
  set M : ℝ := dftL1Norm f
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let dftf : AddChar G ℂ → ℂ := AddChar.dft (fun y ↦ (f y : ℂ))
  let w : AddChar G ℂ → ℝ := fun χ ↦ (N⁻¹ * ‖dftf χ‖) / M
  let φ : AddChar G ℂ → ℂ := fun χ ↦ if dftf χ = 0 then 0 else dftf χ / (‖dftf χ‖ : ℂ)
  have hw0 : ∀ χ, 0 ≤ w χ := fun χ ↦ by dsimp [w]; positivity
  have hw1 : ∑ χ : AddChar G ℂ, w χ = 1 := by
    simp only [w, ← Finset.sum_div, ← Finset.mul_sum]
    change M / M = 1
    exact div_self hMpos.ne'
  have hφ_norm : ∀ χ, ‖φ χ‖ ≤ 1 := fun χ ↦ by
    dsimp [φ]; split_ifs with h0
    · simp
    · have hnp : 0 < ‖dftf χ‖ := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnp.le, div_self hnp.ne']
  have hwφ : ∀ χ : AddChar G ℂ, (w χ : ℂ) * φ χ = (N : ℂ)⁻¹ * dftf χ / (M : ℂ) := fun χ ↦ by
    dsimp [w, φ]; split_ifs with h0
    · simp [h0]
    · have hnp : (‖dftf χ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      push_cast; field_simp [hnp]
  let Z : AddChar G ℂ → ℝ := fun χ ↦ (φ χ * χ x).re - f x / M
  have hZ_sum : ∑ χ : AddChar G ℂ, w χ * Z χ = 0 := by
    have hZ_C : ∑ χ : AddChar G ℂ, (w χ : ℂ) * (φ χ * χ x - (f x : ℂ) / (M : ℂ)) = 0 := by
      have hinv : ∑ χ : AddChar G ℂ, (N : ℂ)⁻¹ * (dftf χ * χ x) = (f x : ℂ) := by
        rw [← Finset.mul_sum]
        exact (fourier_inversion_sum (fun y ↦ (f y : ℂ)) x).symm
      have h1 : ∑ χ : AddChar G ℂ, (w χ : ℂ) * (φ χ * χ x) = (f x : ℂ) / (M : ℂ) := by
        have hterm : ∀ χ : AddChar G ℂ,
            (w χ : ℂ) * (φ χ * χ x) = ((N : ℂ)⁻¹ * (dftf χ * χ x)) / (M : ℂ) := fun χ ↦ by
          rw [← mul_assoc, hwφ]; ring
        simp_rw [hterm, ← Finset.sum_div, hinv]
      have h2 : ∑ χ : AddChar G ℂ, (w χ : ℂ) * ((f x : ℂ) / (M : ℂ)) = (f x : ℂ) / (M : ℂ) := by
        rw [← Finset.sum_mul, show ∑ χ : AddChar G ℂ, (w χ : ℂ) = 1 by exact_mod_cast hw1, one_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    have hre := congrArg Complex.re hZ_C
    rw [Complex.zero_re] at hre
    refine Eq.trans ?_ hre
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    simp [Z]
  have hZ_abs : ∀ χ : AddChar G ℂ, |Z χ| ≤ 2 := fun χ ↦ by
    have h1 : |(φ χ * χ x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, χ.norm_apply, mul_one]; exact hφ_norm χ)
    have h2 : |f x / M| ≤ 1 := by
      rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
      exact abs_apply_le_dftL1Norm f x
    dsimp [Z]
    linarith [abs_sub (φ χ * χ x).re (f x / M)]
  have hbd := weighted_sum_pow_two_mul_le hk1 hm1 hw0 hw1 hZ_sum zero_lt_two hZ_abs
  have hdiff_eq : ∀ γ : Fin k → AddChar G ℂ,
      |(empTrigPoly f γ x).re - f x| ^ (2 * m) =
        (M / (k : ℝ)) ^ (2 * m) * (∑ i : Fin k, Z (γ i)) ^ (2 * m) := fun γ ↦ by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hM_ne : M ≠ 0 := hMpos.ne'
    have hsub : (empTrigPoly f γ x).re - f x = (M / (k : ℝ)) * ∑ i : Fin k, Z (γ i) := by
      have hpoly_eq : (empTrigPoly f γ x).re =
          (M / (k : ℝ)) * ∑ i : Fin k, (φ (γ i) * (γ i) x).re := by
        dsimp [empTrigPoly, φ, dftf]
        have hcast : ((dftL1Norm f : ℂ) / (k : ℂ)) = (((M / (k : ℝ)) : ℝ) : ℂ) := by
          dsimp [M]; push_cast; rfl
        rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      rw [hpoly_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hk_ne, hM_ne]
    rw [hsub, abs_mul, abs_of_pos (div_pos hMpos hk_pos), mul_pow]
    congr 1
    rw [pow_mul, sq_abs, ← pow_mul]
  have hratio : M ^ 2 * (48 * (m : ℝ) / (k : ℝ)) ≤ (ε * M / 2) ^ 2 := by
    have h48 : 48 * (m : ℝ) / (k : ℝ) ≤ (ε / 2) ^ 2 := by
      rw [div_le_iff₀ hk_pos]
      have h1 : (ε / 2) ^ 2 * (192 * (m : ℝ) * ε⁻¹ ^ 2) = 48 * (m : ℝ) := by
        field_simp [hε.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hk_ge (sq_nonneg (ε / 2))]
    calc M ^ 2 * (48 * (m : ℝ) / (k : ℝ))
        ≤ M ^ 2 * (ε / 2) ^ 2 := mul_le_mul_of_nonneg_left h48 (sq_nonneg M)
      _ = (ε * M / 2) ^ 2 := by ring
  calc ∑ γ : Fin k → AddChar G ℂ, (∏ i, w (γ i)) * |(empTrigPoly f γ x).re - f x| ^ (2 * m)
      = (M / (k : ℝ)) ^ (2 * m) *
          ∑ γ : Fin k → AddChar G ℂ, (∏ i, w (γ i)) * (∑ i : Fin k, Z (γ i)) ^ (2 * m) := by
        simp_rw [hdiff_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
    _ ≤ (M / (k : ℝ)) ^ (2 * m) * (12 * (m : ℝ) * (k : ℝ) * (2 : ℝ) ^ 2) ^ m :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (M ^ 2 * (48 * (m : ℝ) / (k : ℝ))) ^ m := by
        rw [pow_mul, ← mul_pow]; congr 1; field_simp [hk_pos.ne']; ring
    _ ≤ ((ε * M / 2) ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hratio m
    _ = (ε * M / 2) ^ (2 * m) := by rw [← pow_mul]

private lemma exists_charTuple_rpow_avg_le {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (hMpos : 0 < dftL1Norm f) {k m : ℕ} (hk1 : 1 ≤ k) (hm1 : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hk_ge : 192 * (m : ℝ) * ε⁻¹ ^ 2 ≤ (k : ℝ)) :
    ∃ γ₀ : Fin k → AddChar G ℂ,
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, |(empTrigPoly f γ₀ x).re - f x| ^ (2 * m) ≤
        (ε * dftL1Norm f / 2) ^ (2 * m) := by
  classical
  set M : ℝ := dftL1Norm f
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let w : AddChar G ℂ → ℝ := fun χ ↦
    (N⁻¹ * ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖) / M
  have hw0 : ∀ χ, 0 ≤ w χ := fun χ ↦ by dsimp [w]; positivity
  have hw1 : ∑ χ : AddChar G ℂ, w χ = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact div_self hMpos.ne'
  let W : (Fin k → AddChar G ℂ) → ℝ := fun γ ↦ ∏ i : Fin k, w (γ i)
  have hW0 : ∀ γ, 0 ≤ W γ := fun γ ↦ Finset.prod_nonneg fun i _ ↦ hw0 (γ i)
  have hW1 : ∑ γ : Fin k → AddChar G ℂ, W γ = 1 := by
    rw [show ∑ γ : Fin k → AddChar G ℂ, W γ = ∏ _i : Fin k, ∑ χ : AddChar G ℂ, w χ from
      (Fintype.prod_sum (fun (_ : Fin k) χ ↦ w χ)).symm]
    simp [hw1]
  have havg : ∑ γ : Fin k → AddChar G ℂ,
      W γ * (N⁻¹ * ∑ x : G, |(empTrigPoly f γ x).re - f x| ^ (2 * m)) ≤
      (ε * M / 2) ^ (2 * m) := by
    have hcomm : ∑ γ : Fin k → AddChar G ℂ,
        W γ * (N⁻¹ * ∑ x : G, |(empTrigPoly f γ x).re - f x| ^ (2 * m)) =
        N⁻¹ * ∑ x : G, ∑ γ : Fin k → AddChar G ℂ,
          W γ * |(empTrigPoly f γ x).re - f x| ^ (2 * m) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [hcomm]
    calc N⁻¹ * ∑ x : G, ∑ γ : Fin k → AddChar G ℂ,
            W γ * |(empTrigPoly f γ x).re - f x| ^ (2 * m)
        ≤ N⁻¹ * ∑ _x : G, (ε * M / 2) ^ (2 * m) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ ↦
              real_empirical_pointwise_moment_le f hMpos hk1 hm1 hε hk_ge x)
            (inv_nonneg.mpr hNpos.le)
      _ = (ε * M / 2) ^ (2 * m) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]
  by_contra hnot
  push Not at hnot
  have hexW : ∃ γ₁ : Fin k → AddChar G ℂ, 0 < W γ₁ := by
    by_contra hall; push Not at hall
    have hzero : ∑ γ : Fin k → AddChar G ℂ, W γ = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ le_antisymm (hall γ) (hW0 γ)
    linarith [hW1]
  obtain ⟨γ₁, hγ₁⟩ := hexW
  have hgt : (ε * M / 2) ^ (2 * m) <
      ∑ γ : Fin k → AddChar G ℂ,
        W γ * (N⁻¹ * ∑ x : G, |(empTrigPoly f γ x).re - f x| ^ (2 * m)) :=
    calc (ε * M / 2) ^ (2 * m)
        = ∑ γ : Fin k → AddChar G ℂ, W γ * (ε * M / 2) ^ (2 * m) := by
          rw [← Finset.sum_mul, hW1, one_mul]
      _ < ∑ γ : Fin k → AddChar G ℂ,
            W γ * (N⁻¹ * ∑ x : G, |(empTrigPoly f γ x).re - f x| ^ (2 * m)) :=
          Finset.sum_lt_sum (fun γ _ ↦ mul_le_mul_of_nonneg_left (hnot γ).le (hW0 γ))
            ⟨γ₁, Finset.mem_univ _, mul_lt_mul_of_pos_left (hnot γ₁) hγ₁⟩
  linarith

end EmpiricalFourierMoment

/-! ### Bohr Oscillation, Convolution Spectral Norm, and Theorem 4 -/

section BohrAndCLS

private lemma empTrigPoly_bohr_oscillation_le {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) {k : ℕ} (hk_pos : (0 : ℝ) < (k : ℝ)) (γ₀ : Fin k → AddChar G ℂ)
    {Γ : Finset (AddChar G ℂ)} (hΓ_mem : ∀ i : Fin k, γ₀ i ∈ Γ)
    {ρ : ℝ} {t : G} (ht : t ∈ AddChar.bohrFinset Γ ρ) (x : G) :
    |(empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re| ≤ ρ * dftL1Norm f := by
  set M : ℝ := dftL1Norm f
  have hM0 : 0 ≤ M := by
    dsimp [M, dftL1Norm]; positivity
  let φ : AddChar G ℂ → ℂ := fun χ ↦
    let c := AddChar.dft (fun y ↦ (f y : ℂ)) χ
    if c = 0 then 0 else c / (‖c‖ : ℂ)
  have hφ_norm : ∀ χ, ‖φ χ‖ ≤ 1 := fun χ ↦ by
    dsimp [φ]; split_ifs with h0
    · simp
    · have hnp : 0 < ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖ := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnp.le, div_self hnp.ne']
  have hdiff : empTrigPoly f γ₀ (x + t) - empTrigPoly f γ₀ x =
      ((M : ℂ) / (k : ℂ)) * ∑ i : Fin k, φ (γ₀ i) * (γ₀ i) x * ((γ₀ i) t - 1) := by
    dsimp [empTrigPoly, M, φ]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(γ₀ i).map_add_eq_mul]
    ring
  calc |(empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re|
      ≤ ‖empTrigPoly f γ₀ (x + t) - empTrigPoly f γ₀ x‖ :=
        Complex.abs_re_le_norm (empTrigPoly f γ₀ (x + t) - empTrigPoly f γ₀ x)
    _ = (M / (k : ℝ)) * ‖∑ i : Fin k, φ (γ₀ i) * (γ₀ i) x * ((γ₀ i) t - 1)‖ := by
        rw [hdiff, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hM0,
          Complex.norm_natCast]
    _ ≤ (M / (k : ℝ)) * ∑ i : Fin k, ‖φ (γ₀ i) * (γ₀ i) x * ((γ₀ i) t - 1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (M / (k : ℝ)) * ∑ _i : Fin k, ρ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [norm_mul, norm_mul, (γ₀ i).norm_apply, mul_one]
        have h1 : ‖φ (γ₀ i)‖ ≤ 1 := hφ_norm (γ₀ i)
        have h2 : ‖(γ₀ i) t - 1‖ ≤ ρ := AddChar.mem_bohrFinset_iff.mp ht (γ₀ i) (hΓ_mem i)
        have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans h2
        nlinarith [norm_nonneg (φ (γ₀ i)), norm_nonneg ((γ₀ i) t - 1)]
    _ = ρ * M := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne']

private lemma dftL1Norm_addConvolution_bounds {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    0 < dftL1Norm (fun x : G ↦ (A.addConvolution B x : ℝ)) ∧
      dftL1Norm (fun x : G ↦ (A.addConvolution B x : ℝ)) ≤
        Real.sqrt ((#A : ℝ) * (#B : ℝ)) := by
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let f : G → ℝ := fun x ↦ (A.addConvolution B x : ℝ)
  let indA : G → ℂ := fun y ↦ if y ∈ A then 1 else 0
  let indB : G → ℂ := fun y ↦ if y ∈ B then 1 else 0
  have hf_eq : ∀ y : G, (f y : ℂ) = AddChar.discreteConv indA indB y := by
    intro y
    dsimp [f]
    rw [AddChar.discreteConv_apply, ← Finset.card_add_eq]
    have hterm : ∀ z : G, (if z ∈ A then (1 : ℂ) else 0) * (if y - z ∈ B then (1 : ℂ) else 0) =
        if z ∈ A ∧ y - z ∈ B then (1 : ℂ) else 0 := fun z ↦ by
      by_cases hz : z ∈ A <;> by_cases hyz : y - z ∈ B <;> simp [hz, hyz]
    rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_boole]
    congr 1
    refine Finset.card_nbij' (fun ab ↦ ab.1) (fun z ↦ (z, y - z))
      (fun ab hab ↦ ?_) (fun z hz ↦ ?_) (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at hab ⊢
      exact ⟨hab.1.1, by rw [← hab.2, add_sub_cancel_left]; exact hab.1.2⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product] at hz ⊢; exact ⟨⟨hz.1, hz.2⟩, add_sub_cancel z y⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hab
      exact Prod.ext rfl (eq_sub_of_add_eq' hab.2).symm
  have hsum_f : ∑ x : G, f x = (#A : ℝ) * (#B : ℝ) := by
    have hnat : ∑ x : G, A.addConvolution B x = #A * #B := Finset.sum_addConvolution_eq_mul A B
    simpa only [f, Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
  have hpos_sum : 0 < ∑ x : G, f x := by
    rw [hsum_f]
    exact mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
  have hpos : 0 < dftL1Norm f := by
    have hle : ∑ x : G, f x ≤ N * dftL1Norm f :=
      calc ∑ x : G, f x ≤ ∑ _x : G, dftL1Norm f :=
            Finset.sum_le_sum fun x _ ↦ (le_abs_self (f x)).trans (abs_apply_le_dftL1Norm f x)
        _ = N * dftL1Norm f := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith
  have hdft_norm : ∀ χ : AddChar G ℂ,
      ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖ =
        ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖ := fun χ ↦ by
    have hfun : (fun y ↦ (f y : ℂ)) = AddChar.discreteConv indA indB := funext hf_eq
    rw [hfun, AddChar.dft_discreteConv_apply, norm_mul]
  have hsum_sq : ∀ S : Finset G,
      ∑ χ : AddChar G ℂ, ‖AddChar.dft (fun y ↦ if y ∈ S then (1 : ℂ) else 0) χ‖ ^ 2 =
        N * (#S : ℝ) := by
    intro S
    rw [AddChar.sum_norm_dft_sq_eq]
    congr 1
    have hterm : ∀ x : G, ‖(if x ∈ S then (1 : ℂ) else 0)‖ ^ 2 = if x ∈ S then (1 : ℝ) else 0 :=
      fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcs : (∑ χ : AddChar G ℂ, ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖) ^ 2 ≤
      (N * Real.sqrt ((#A : ℝ) * (#B : ℝ))) ^ 2 := by
    simp_rw [hdft_norm]
    calc (∑ χ : AddChar G ℂ, ‖AddChar.dft indA χ‖ * ‖AddChar.dft indB χ‖) ^ 2
        ≤ (∑ χ : AddChar G ℂ, ‖AddChar.dft indA χ‖ ^ 2) *
            (∑ χ : AddChar G ℂ, ‖AddChar.dft indB χ‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (N * (#A : ℝ)) * (N * (#B : ℝ)) := by rw [hsum_sq A, hsum_sq B]
      _ = N ^ 2 * ((#A : ℝ) * (#B : ℝ)) := by ring
      _ = (N * Real.sqrt ((#A : ℝ) * (#B : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsum_le : ∑ χ : AddChar G ℂ, ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖ ≤
      N * Real.sqrt ((#A : ℝ) * (#B : ℝ)) :=
    (abs_le_of_sq_le_sq' hcs (by positivity)).2
  refine ⟨hpos, ?_⟩
  dsimp [dftL1Norm]
  calc N⁻¹ * ∑ χ : AddChar G ℂ, ‖AddChar.dft (fun y ↦ (f y : ℂ)) χ‖
      ≤ N⁻¹ * (N * Real.sqrt ((#A : ℝ) * (#B : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
    _ = Real.sqrt ((#A : ℝ) * (#B : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

private lemma sum_swap_finset_le {G : Type*} [Fintype G]
    (S : Finset G) (g : G → G → ℝ) (C : ℝ)
    (hinner : ∀ t ∈ S, ∑ x : G, g x t ≤ C * (Fintype.card G : ℝ)) :
    ∑ x : G, ∑ t ∈ S, g x t ≤ C * (#S : ℝ) * (Fintype.card G : ℝ) := by
  rw [Finset.sum_comm]
  calc ∑ t ∈ S, ∑ x : G, g x t
      ≤ ∑ _t ∈ S, C * (Fintype.card G : ℝ) := Finset.sum_le_sum hinner
    _ = (#S : ℝ) * (C * (Fintype.card G : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * (#S : ℝ) * (Fintype.card G : ℝ) := by ring

private lemma rpow_avg_add_sub_le_of_trigPoly {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) {k m : ℕ} (hm : 1 ≤ m) (γ₀ : Fin k → AddChar G ℂ)
    {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (havg : ((Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, |(empTrigPoly f γ₀ x).re - f x| ^ (2 * m)) ^ ((2 * m : ℝ)⁻¹) ≤ δ₁)
    {t : G} (hosc : ∀ x : G, |(empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re| ≤ δ₂) :
    ∑ x : G, |f (x + t) - f x| ^ (2 * m) ≤
      (2 * δ₁ + δ₂) ^ (2 * m) * (Fintype.card G : ℝ) := by
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set q : ℝ := ((2 * m : ℕ) : ℝ)
  have hq1 : 1 ≤ q := by
    have hnat : 1 ≤ 2 * m := by omega
    dsimp [q]; exact_mod_cast hnat
  have hq0 : 0 < q := by linarith
  have hcast_q : (2 * m : ℝ) = q := by dsimp [q]; push_cast; rfl
  rw [hcast_q] at havg
  let a : G → ℝ := fun x ↦ |f (x + t) - (empTrigPoly f γ₀ (x + t)).re|
  let b : G → ℝ := fun x ↦ |(empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re|
  let c : G → ℝ := fun x ↦ |(empTrigPoly f γ₀ x).re - f x|
  have hpt : ∀ x : G, |f (x + t) - f x| ^ q ≤ (a x + (b x + c x)) ^ q := fun x ↦ by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    have hid : f (x + t) - f x = (f (x + t) - (empTrigPoly f γ₀ (x + t)).re) +
        (((empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re) +
          ((empTrigPoly f γ₀ x).re - f x)) := by ring
    have htri1 := abs_add_le (f (x + t) - (empTrigPoly f γ₀ (x + t)).re)
      (((empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re) +
        ((empTrigPoly f γ₀ x).re - f x))
    have htri2 := abs_add_le ((empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re)
      ((empTrigPoly f γ₀ x).re - f x)
    rw [hid]
    dsimp [a, b, c]
    linarith
  have hmink₁ := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := a) (g := fun x ↦ b x + c x) hq1
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hmink₂ := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := b) (g := c) hq1
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
  have ha_avg : (N⁻¹ * ∑ x : G, a x ^ q) ^ (1 / q) ≤ δ₁ := by
    have heq : ∑ x : G, a x ^ q = ∑ x : G, c x ^ q := by
      refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x ↦ ?_
      simp [a, c, abs_sub_comm]
    rw [heq, one_div]
    simpa only [c, q, Real.rpow_natCast] using havg
  have hc_avg : (N⁻¹ * ∑ x : G, c x ^ q) ^ (1 / q) ≤ δ₁ := by
    rw [one_div]
    simpa only [c, q, Real.rpow_natCast] using havg
  have hb_avg : (N⁻¹ * ∑ x : G, b x ^ q) ^ (1 / q) ≤ δ₂ := by
    have hsum_b : ∑ x : G, b x ^ q ≤ N * δ₂ ^ q :=
      calc ∑ x : G, b x ^ q ≤ ∑ _x : G, δ₂ ^ q :=
            Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hosc x) hq0.le
        _ = N * δ₂ ^ q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (N⁻¹ * ∑ x : G, b x ^ q) ^ (1 / q)
        ≤ (N⁻¹ * (N * δ₂ ^ q)) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hsum_b (inv_nonneg.mpr hNpos.le)) (by positivity)
      _ = (δ₂ ^ q) ^ (1 / q) := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      _ = δ₂ := by rw [← Real.rpow_mul hδ₂, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hN_scale : ∀ u : G → ℝ, (∀ x, 0 ≤ u x) →
      (N⁻¹ * ∑ x : G, u x ^ q) ^ (1 / q) = N⁻¹ ^ (1 / q) * (∑ x : G, u x ^ q) ^ (1 / q) :=
    fun u hu ↦ Real.mul_rpow (inv_nonneg.mpr hNpos.le)
      (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hu x) q)
  have htot_avg : (N⁻¹ * ∑ x : G, |f (x + t) - f x| ^ q) ^ (1 / q) ≤ 2 * δ₁ + δ₂ :=
    calc (N⁻¹ * ∑ x : G, |f (x + t) - f x| ^ q) ^ (1 / q)
        ≤ (N⁻¹ * ∑ x : G, (a x + (b x + c x)) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt x)
              (inv_nonneg.mpr hNpos.le)) (by positivity)
      _ = N⁻¹ ^ (1 / q) * (∑ x : G, (a x + (b x + c x)) ^ q) ^ (1 / q) :=
          hN_scale _ (fun _ ↦ add_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      _ ≤ N⁻¹ ^ (1 / q) * ((∑ x : G, a x ^ q) ^ (1 / q) +
            (∑ x : G, (b x + c x) ^ q) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left hmink₁ (by positivity)
      _ ≤ N⁻¹ ^ (1 / q) * ((∑ x : G, a x ^ q) ^ (1 / q) +
            ((∑ x : G, b x ^ q) ^ (1 / q) + (∑ x : G, c x ^ q) ^ (1 / q))) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hmink₂ _) (by positivity)
      _ = (N⁻¹ * ∑ x : G, a x ^ q) ^ (1 / q) +
            ((N⁻¹ * ∑ x : G, b x ^ q) ^ (1 / q) + (N⁻¹ * ∑ x : G, c x ^ q) ^ (1 / q)) := by
          rw [hN_scale a (fun _ ↦ abs_nonneg _), hN_scale b (fun _ ↦ abs_nonneg _),
            hN_scale c (fun _ ↦ abs_nonneg _)]
          ring
      _ ≤ δ₁ + (δ₂ + δ₁) := add_le_add ha_avg (add_le_add hb_avg hc_avg)
      _ = 2 * δ₁ + δ₂ := by ring
  have hpow := Real.rpow_le_rpow (by positivity) htot_avg hq0.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
  have hmul := (inv_mul_le_iff₀ hNpos).mp hpow
  simpa only [q, Real.rpow_natCast, mul_comm N] using hmul

private lemma exists_charSet_pointwise_even_moment_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    {m : ℕ} (hm1 : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : Finset (AddChar G ℂ),
      1 ≤ #Γ ∧ #Γ ≤ max 1 ⌈192 * (m : ℝ) * ε⁻¹ ^ 2⌉₊ + 1 ∧
      ∀ {r : ℝ}, 0 ≤ r → ∀ t ∈ AddChar.bohrFinset Γ r,
        ∑ x : G, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ (2 * m) ≤
          ((ε + r) * Real.sqrt ((#A : ℝ) * (#B : ℝ))) ^ (2 * m) * (Fintype.card G : ℝ) := by
  classical
  set k : ℕ := max 1 ⌈192 * (m : ℝ) * ε⁻¹ ^ 2⌉₊
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge : 192 * (m : ℝ) * ε⁻¹ ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let f : G → ℝ := fun x ↦ (A.addConvolution B x : ℝ)
  obtain ⟨hMpos, hM_le⟩ := dftL1Norm_addConvolution_bounds A B hA hB
  obtain ⟨γ₀, hγ₀⟩ := exists_charTuple_rpow_avg_le f hMpos hk1 hm1 hε hk_ge
  let Γ : Finset (AddChar G ℂ) := insert 0 (Finset.univ.image γ₀)
  have hΓ_ge1 : 1 ≤ #Γ := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
  have hΓ_le : #Γ ≤ k + 1 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin k)) 1)
  have havg_bound : ((Fintype.card G : ℝ)⁻¹ *
      ∑ x : G, |(empTrigPoly f γ₀ x).re - f x| ^ (2 * m)) ^ ((2 * m : ℝ)⁻¹) ≤
      ε * dftL1Norm f / 2 := by
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_nn : 0 ≤ (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, |(empTrigPoly f γ₀ x).re - f x| ^ (2 * m) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
    have hcast : (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hbase_nn _)
      (div_nonneg (mul_nonneg hε.le hMpos.le) (by norm_num)) h2m_pos).mp ?_
    rw [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ h2m_pos.ne', Real.rpow_one, Real.rpow_natCast]
    exact hγ₀
  refine ⟨Γ, hΓ_ge1, hΓ_le, fun {r} hr0 t ht ↦ ?_⟩
  have hosc : ∀ x : G,
      |(empTrigPoly f γ₀ (x + t)).re - (empTrigPoly f γ₀ x).re| ≤ r * dftL1Norm f :=
    fun x ↦ empTrigPoly_bohr_oscillation_le f hk_pos γ₀
      (fun i ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))) ht x
  have hstep := rpow_avg_add_sub_le_of_trigPoly f hm1 γ₀ (mul_nonneg hr0 hMpos.le)
    havg_bound hosc
  have hbase_le : 2 * (ε * dftL1Norm f / 2) + r * dftL1Norm f ≤
      (ε + r) * Real.sqrt ((#A : ℝ) * (#B : ℝ)) := by
    calc 2 * (ε * dftL1Norm f / 2) + r * dftL1Norm f
        = (ε + r) * dftL1Norm f := by ring
      _ ≤ (ε + r) * Real.sqrt ((#A : ℝ) * (#B : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_le (by linarith)
  refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact pow_le_pow_left₀ (by positivity) hbase_le (2 * m)

/-- Empirical Fourier even-moment Bohr almost-periodicity of convolutions: for any finite additive
abelian group `G`, nonempty subsets `A, B ⊆ G`, integer `m ≥ 1`, and accuracy `ε > 0`, there exists
a nonempty character set `Γ ⊆ AddChar G ℂ` of cardinality
`1 ≤ #Γ ≤ max 1 ⌈192 * m * ε⁻¹ ^ 2⌉₊ + 1` such that for every Bohr radius `r ≥ 0`, setting
`B_set := AddChar.bohrFinset Γ r`,
`∑ x : G, ∑ t ∈ B_set, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ (2 * m) ≤
  ((ε + r) * Real.sqrt (#A * #B)) ^ (2 * m) * #B_set * Fintype.card G`. -/
theorem exists_charSet_rpow_even_moment_addConvolution_sub_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    {m : ℕ} (hm1 : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : Finset (AddChar G ℂ),
      1 ≤ #Γ ∧ #Γ ≤ max 1 ⌈192 * (m : ℝ) * ε⁻¹ ^ 2⌉₊ + 1 ∧
      ∀ {r : ℝ}, 0 ≤ r →
        let B_set := AddChar.bohrFinset Γ r
        ∑ x : G, ∑ t ∈ B_set,
          |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ (2 * m) ≤
          ((ε + r) * Real.sqrt ((#A : ℝ) * (#B : ℝ))) ^ (2 * m) *
            (#B_set : ℝ) * (Fintype.card G : ℝ) := by
  obtain ⟨Γ, hΓ1, hΓ_le, hpt⟩ :=
    exists_charSet_pointwise_even_moment_le A B hA hB hm1 hε
  refine ⟨Γ, hΓ1, hΓ_le, fun {r} hr0 ↦ ?_⟩
  exact sum_swap_finset_le (AddChar.bohrFinset Γ r)
    (fun x t ↦ |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ (2 * m)) _
    fun t ht ↦ hpt hr0 t ht

private lemma sum_rpow_le_of_sum_pow_two_mul_le {G : Type*} [Fintype G] [Nonempty G]
    (u : G → ℝ) (hu : ∀ x, 0 ≤ u x) {q : ℝ} {m : ℕ} (hq0 : 0 < q)
    (hqm : q ≤ ((2 * m : ℕ) : ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hsum : ∑ x : G, u x ^ (2 * m) ≤ B ^ (2 * m) * (Fintype.card G : ℝ)) :
    ∑ x : G, u x ^ q ≤ B ^ q * (Fintype.card G : ℝ) := by
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set p : ℝ := ((2 * m : ℕ) : ℝ) / q
  have hp1 : 1 ≤ p := (one_le_div hq0).mpr hqm
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hjensen := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun x : G ↦ u x ^ q) hp1 (fun x _ ↦ Real.rpow_nonneg (hu x) q)
  rw [Finset.card_univ] at hjensen
  have hterm : ∀ x : G, (u x ^ q) ^ p = u x ^ (2 * m) := fun x ↦ by
    rw [← Real.rpow_mul (hu x), mul_div_cancel₀ _ hq0.ne', Real.rpow_natCast]
  simp_rw [hterm] at hjensen
  have hrhs_pow : (B ^ q * N) ^ p = N ^ (p - 1) * (B ^ (2 * m) * N) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hB q) hNpos.le, ← Real.rpow_mul hB,
      mul_div_cancel₀ _ hq0.ne', Real.rpow_natCast]
    have hNp : N ^ (p - 1) * N = N ^ p := by
      rw [← Real.rpow_add_one hNpos.ne', sub_add_cancel]
    rw [← hNp]; ring
  have hcomb : (∑ x : G, u x ^ q) ^ p ≤ (B ^ q * N) ^ p :=
    hjensen.trans ((mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hNpos.le _)).trans_eq
      hrhs_pow.symm)
  exact (Real.rpow_le_rpow_iff
    (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hu x) q)
    (mul_nonneg (Real.rpow_nonneg hB q) hNpos.le) hp0).mp hcomb

/-- **Croot–Łaba–Sisask convolution $L^q$-almost-periodicity** (eq. `\eqref{f:CLS}`, line 310 of
`arXiv:2012.13433v1`): there exist genuine absolute constants `c > 0` and `C > 0` such that for
every finite additive abelian group `G`, subsets `A, B ⊆ G` of exact densities `#A = α * |G|` and
`#B = β * |G|` (`α, β > 0`, `κ = √(αβ)`), `ε ∈ (0, 1)`, and `q ≥ 2`, there exists a character set
`Γ` with `#Γ ≤ C * q / ε ^ 2` such that `B_set := AddChar.bohrFinset Γ (c * ε)` satisfies
`∑ x : G, ∑ t ∈ B_set, |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q ≤
(ε * κ * Fintype.card G) ^ q * #B_set * Fintype.card G`. -/
theorem exists_bohrFinset_rpow_norm_addConvolution_sub_le :
    ∃ c > 0, ∃ C > 0,
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (A B : Finset G) {α β κ ε q : ℝ},
        0 < α → 0 < β →
        (#A : ℝ) = α * (Fintype.card G : ℝ) →
        (#B : ℝ) = β * (Fintype.card G : ℝ) →
        κ = Real.sqrt (α * β) →
        0 < ε → ε < 1 → 2 ≤ q →
        ∃ Γ : Finset (AddChar G ℂ),
          (#Γ : ℝ) ≤ C * q / ε ^ 2 ∧
          ∑ x : G, ∑ t ∈ AddChar.bohrFinset Γ (c * ε),
            |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q ≤
              (ε * κ * (Fintype.card G : ℝ)) ^ q *
                #(AddChar.bohrFinset Γ (c * ε)) * (Fintype.card G : ℝ) := by
  refine ⟨1 / 2, by norm_num, 769, by norm_num, ?_⟩
  intro G _ _ _ A B α β κ ε q hα0 hβ0 hA hB hκ hε0 hε1 hq
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq0 : 0 < q := by linarith
  have hκ0 : 0 < κ := hκ ▸ Real.sqrt_pos.mpr (mul_pos hα0 hβ0)
  have hA_ne : A.Nonempty :=
    Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by rw [hA]; exact mul_pos hα0 hNpos))
  have hB_ne : B.Nonempty :=
    Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by rw [hB]; exact mul_pos hβ0 hNpos))
  set m : ℕ := ⌈q / 2⌉₊
  have hm_ge : q / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
    have : (m : ℝ) = 0 := by simp [hm0]
    linarith
  have hm_le_q : (m : ℝ) ≤ q := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ q / 2 by linarith)
    dsimp [m] at *; linarith
  have hq_le_2m : q ≤ ((2 * m : ℕ) : ℝ) := by
    push_cast; linarith
  obtain ⟨Γ, _, hΓ_nat, hpt⟩ :=
    exists_charSet_pointwise_even_moment_le A B hA_ne hB_ne hm1 (half_pos hε0)
  refine ⟨Γ, ?_, ?_⟩
  · have hεsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hεsq_lt1 : ε ^ 2 < 1 := by nlinarith
    have h768_eq : 192 * (m : ℝ) * (ε / 2)⁻¹ ^ 2 = 768 * (m : ℝ) / ε ^ 2 := by
      field_simp [hε0.ne']; ring
    have h768_ge1 : 1 ≤ 768 * (m : ℝ) / ε ^ 2 := by
      rw [one_le_div hεsq_pos]
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hceil_ge1 : 1 ≤ ⌈192 * (m : ℝ) * (ε / 2)⁻¹ ^ 2⌉₊ := by
      rw [h768_eq]
      exact Nat.ceil_pos.mpr (by positivity)
    have hmax_eq : max 1 ⌈192 * (m : ℝ) * (ε / 2)⁻¹ ^ 2⌉₊ =
        ⌈768 * (m : ℝ) / ε ^ 2⌉₊ := by
      rw [max_eq_right hceil_ge1, h768_eq]
    have hΓ_r : (#Γ : ℝ) ≤ (⌈768 * (m : ℝ) / ε ^ 2⌉₊ : ℝ) + 1 := by
      rw [hmax_eq] at hΓ_nat
      exact_mod_cast hΓ_nat
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ 768 * (m : ℝ) / ε ^ 2 by positivity)
    have htwo_le : 2 ≤ q / ε ^ 2 := by
      rw [le_div_iff₀ hεsq_pos]; nlinarith
    have hm_div_le : 768 * (m : ℝ) / ε ^ 2 ≤ 768 * q / ε ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hεsq_pos.le
    calc (#Γ : ℝ) ≤ 768 * (m : ℝ) / ε ^ 2 + 2 := by linarith
      _ ≤ 768 * q / ε ^ 2 + q / ε ^ 2 := add_le_add hm_div_le htwo_le
      _ = 769 * q / ε ^ 2 := by ring
  · set B_set := AddChar.bohrFinset Γ ((1 / 2) * ε)
    refine sum_swap_finset_le B_set
      (fun x t ↦ |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q) _
      fun t ht ↦ ?_
    have h2m := hpt (by positivity : (0 : ℝ) ≤ (1 / 2) * ε) t ht
    have hprod_eq : (ε / 2 + (1 / 2) * ε) * Real.sqrt ((#A : ℝ) * (#B : ℝ)) = ε * κ * N := by
      have hab : (#A : ℝ) * (#B : ℝ) = (α * β) * N ^ 2 := by rw [hA, hB]; ring
      rw [hab, Real.sqrt_mul (mul_nonneg hα0.le hβ0.le), Real.sqrt_sq hNpos.le, ← hκ]
      ring
    rw [hprod_eq] at h2m
    exact sum_rpow_le_of_sum_pow_two_mul_le
      (fun x ↦ |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)|)
      (fun _ ↦ abs_nonneg _) hq0 hq_le_2m (by positivity) h2m

/-- Counterexample on `ZMod M` demonstrating that equation (`main.tex`, line 310) cannot hold with
absolute constants `c > 0` and `C > 0` under loose density lower bounds `α * |G| ≤ #A` and
`β * |G| ≤ #B` rather than exact densities `#A = α * |G|` and `#B = β * |G|`: for fixed `c, C > 0`,
taking `G = ZMod M` for sufficiently large `M`, `A = B = {0}`, `q = 2`, `ε = 1 / 2`, and
`α = β = κ = 1 / M ^ 3` forces `#(AddChar.bohrFinset Γ (c * ε)) ≥ 2` (yielding a nonzero shift
`t₀ ∈ B_set` where `|(A * B)(0 + t₀) - (A * B)(0)| ^ 2 ≥ 1`), whereas the right-hand side is at
most `1 / (4 * M ^ 2) < 1`. -/
theorem not_exists_abs_const_rpow_norm_addConvolution_sub_le_of_le :
    ¬ ∃ c > 0, ∃ C > 0,
      ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (A B : Finset G) {α β κ ε q : ℝ},
        0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
        α * (Fintype.card G : ℝ) ≤ #A → β * (Fintype.card G : ℝ) ≤ #B →
        κ = Real.sqrt (α * β) →
        0 < ε → ε < 1 → 2 ≤ q →
        ∃ Γ : Finset (AddChar G ℂ),
          (#Γ : ℝ) ≤ C * q / ε ^ 2 ∧
          ∑ x : G, ∑ t ∈ AddChar.bohrFinset Γ (c * ε),
            |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q ≤
              (ε * κ * (Fintype.card G : ℝ)) ^ q *
                #(AddChar.bohrFinset Γ (c * ε)) * (Fintype.card G : ℝ) := by
  rintro ⟨c, hc0, C, hC0, hall⟩
  set D : ℕ := ⌊8 * C⌋₊
  set r₀ : ℝ := min (c * (1 / 2)) 1
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) zero_lt_one
  have hr₀_le1 : r₀ ≤ 1 := min_le_right _ _
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hr₀_lt_2pi : r₀ < 2 * Real.pi := lt_of_le_of_lt hr₀_le1 (by linarith [Real.two_le_pi])
  set M : ℕ := max 2 (⌊((2 * Real.pi) / r₀) ^ D⌋₊ + 2)
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hM2_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have : NeZero M := ⟨by omega⟩
  set α₀ : ℝ := 1 / (M : ℝ) ^ 3
  have hα₀_pos : 0 < α₀ := by positivity
  have hM3_ge : (M : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith [sq_nonneg (M : ℝ)]
  have hα₀_le1 : α₀ ≤ 1 := by
    dsimp [α₀]
    rw [div_le_one (by positivity)]
    linarith
  have hA_lb : α₀ * (Fintype.card (ZMod M) : ℝ) ≤ #({0} : Finset (ZMod M)) := by
    rw [ZMod.card M, Finset.card_singleton, Nat.cast_one]
    dsimp [α₀]
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    exact hM3_ge
  have hκ₀ : α₀ = Real.sqrt (α₀ * α₀) := by
    rw [← sq, Real.sqrt_sq hα₀_pos.le]
  obtain ⟨Γ, hΓ_le, hsum_le⟩ :=
    hall ({0} : Finset (ZMod M)) ({0} : Finset (ZMod M))
      hα₀_pos hα₀_le1 hα₀_pos hα₀_le1 hA_lb hA_lb hκ₀
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (le_rfl : (2 : ℝ) ≤ 2)
  have hΓ_D : #Γ ≤ D := by
    apply Nat.le_floor
    have h8 : C * 2 / (1 / 2 : ℝ) ^ 2 = 8 * C := by norm_num; ring
    linarith
  set B_set := AddChar.bohrFinset Γ (c * (1 / 2))
  have hB_card_gt1 : 1 < (#B_set : ℝ) := by
    have hM_gt : ((2 * Real.pi) / r₀) ^ D < (M : ℝ) := by
      have h1 := Nat.lt_floor_add_one (((2 * Real.pi) / r₀) ^ D)
      have h2 : ((⌊((2 * Real.pi) / r₀) ^ D⌋₊ + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 2 _
      push_cast at h2
      linarith
    have hpow_pos : 0 < (r₀ / (2 * Real.pi)) ^ D := by positivity
    have hprod1 : (r₀ / (2 * Real.pi)) ^ D * ((2 * Real.pi) / r₀) ^ D = 1 := by
      rw [← mul_pow]
      have hmul : (r₀ / (2 * Real.pi)) * ((2 * Real.pi) / r₀) = 1 := by
        field_simp [hr₀_pos.ne', h2pi_pos.ne']
      rw [hmul, one_pow]
    have h1_lt : 1 < (r₀ / (2 * Real.pi)) ^ D * (M : ℝ) := by
      calc (1 : ℝ) = (r₀ / (2 * Real.pi)) ^ D * ((2 * Real.pi) / r₀) ^ D := hprod1.symm
        _ < (r₀ / (2 * Real.pi)) ^ D * (M : ℝ) := mul_lt_mul_of_pos_left hM_gt hpow_pos
    have hpow_mono : (r₀ / (2 * Real.pi)) ^ D ≤ (r₀ / (2 * Real.pi)) ^ #Γ :=
      pow_le_pow_of_le_one (by positivity) (div_le_iff₀ h2pi_pos |>.mpr (by linarith)) hΓ_D
    have hvol := card_bohrFinset_ge_div_two_pi_pow Γ hr₀_pos hr₀_lt_2pi
    rw [ZMod.card M] at hvol
    have hmono : #(AddChar.bohrFinset Γ r₀) ≤ #B_set :=
      Finset.card_le_card (AddChar.bohrFinset_mono (Finset.Subset.refl Γ) (min_le_left _ _))
    calc (1 : ℝ) < (r₀ / (2 * Real.pi)) ^ D * (M : ℝ) := h1_lt
      _ ≤ (r₀ / (2 * Real.pi)) ^ #Γ * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_mono hM_pos.le
      _ ≤ (#(AddChar.bohrFinset Γ r₀) : ℝ) := hvol
      _ ≤ (#B_set : ℝ) := by exact_mod_cast hmono
  have hB_ge2 : 2 ≤ #B_set := by
    have hlt_nat : 1 < #B_set := by exact_mod_cast hB_card_gt1
    omega
  obtain ⟨t₁, ht₁, t₂, ht₂, ht_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < #B_set)
  obtain ⟨t₀, ht₀B, ht₀_ne⟩ : ∃ t₀ ∈ B_set, t₀ ≠ 0 := by
    by_cases h1 : t₁ = 0
    · exact ⟨t₂, ht₂, fun h2 ↦ ht_ne (h1.trans h2.symm)⟩
    · exact ⟨t₁, ht₁, h1⟩
  have hconv0 : ({0} : Finset (ZMod M)).addConvolution {0} (0 + t₀) = 0 := by
    refine Finset.addConvolution_eq_zero.mpr fun hmem ↦ ht₀_ne ?_
    simpa using hmem
  have hconv_pos : 1 ≤ ({0} : Finset (ZMod M)).addConvolution {0} 0 :=
    Finset.addConvolution_pos.mpr (by simp)
  have hterm_ge1 : (1 : ℝ) ≤
      |(0 : ℝ) - (({0} : Finset (ZMod M)).addConvolution {0} 0 : ℝ)| ^ (2 : ℝ) := by
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_two]
    have hc1 : (1 : ℝ) ≤ (({0} : Finset (ZMod M)).addConvolution {0} 0 : ℝ) := by
      exact_mod_cast hconv_pos
    nlinarith
  have hlhs_ge1 : (1 : ℝ) ≤
      ∑ x : ZMod M, ∑ t ∈ B_set,
        |(({0} : Finset (ZMod M)).addConvolution {0} (x + t) : ℝ) -
          (({0} : Finset (ZMod M)).addConvolution {0} x : ℝ)| ^ (2 : ℝ) := by
    let term : ZMod M → ZMod M → ℝ := fun x t ↦
      |(({0} : Finset (ZMod M)).addConvolution {0} (x + t) : ℝ) -
        (({0} : Finset (ZMod M)).addConvolution {0} x : ℝ)| ^ (2 : ℝ)
    have h1 : term 0 t₀ ≤ ∑ t ∈ B_set, term 0 t :=
      Finset.single_le_sum (f := term 0) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ht₀B
    have h2 : ∑ t ∈ B_set, term 0 t ≤ ∑ x : ZMod M, ∑ t ∈ B_set, term x t :=
      Finset.single_le_sum (f := fun x ↦ ∑ t ∈ B_set, term x t)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.mem_univ 0)
    have h0t₀ : (1 : ℝ) ≤ term 0 t₀ := by
      dsimp [term]
      rw [hconv0, Nat.cast_zero]
      exact hterm_ge1
    exact h0t₀.trans (h1.trans h2)
  have hrhs_lt1 : ((1 / 2 : ℝ) * α₀ * (Fintype.card (ZMod M) : ℝ)) ^ (2 : ℝ) *
      (#B_set : ℝ) * (Fintype.card (ZMod M) : ℝ) < 1 := by
    rw [ZMod.card M, Real.rpow_two]
    have hB_le_M : (#B_set : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_le_univ B_set).trans_eq (ZMod.card M)
    have hprod_le : ((1 / 2 : ℝ) * α₀ * (M : ℝ)) ^ 2 * (#B_set : ℝ) * (M : ℝ) ≤
        ((1 / 2 : ℝ) * α₀ * (M : ℝ)) ^ 2 * (M : ℝ) * (M : ℝ) := by gcongr
    have heq : ((1 / 2 : ℝ) * α₀ * (M : ℝ)) ^ 2 * (M : ℝ) * (M : ℝ) =
        1 / (4 * (M : ℝ) ^ 2) := by
      dsimp [α₀]; field_simp [hM_pos.ne']; ring
    have hlt1 : 1 / (4 * (M : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  linarith

/-- **Theorem 4 (`\label{t:CLS}`, Croot–Łaba–Sisask Bohr almost-periodicity)**: there exist genuine
absolute constants `c > 0` and `C > 0` such that for every finite additive abelian group `G`,
subsets `A, B ⊆ G` with `#A ≥ α * |G|`, `#B ≥ β * |G|`, `κ = √(αβ)`, `ε ∈ (0, 1)`, and `q ≥ 2`,
there exist a shift `x : G` and a character set `Γ` with `#Γ ≤ C * q / ε ^ 2` such that
`B_set := AddChar.bohrFinset Γ (c * ε)` satisfies
`(1 - (ε / κ) ^ q) * #B_set ≤ #((A + B) ∩ (x +ᵥ B_set))`. -/
theorem exists_bohrFinset_cls_almostPeriod :
    ∃ c > 0, ∃ C > 0,
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (A B : Finset G) {α β κ ε q : ℝ},
        0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
        α * (Fintype.card G : ℝ) ≤ #A → β * (Fintype.card G : ℝ) ≤ #B →
        κ = Real.sqrt (α * β) →
        0 < ε → ε < 1 → 2 ≤ q →
        ∃ x : G, ∃ Γ : Finset (AddChar G ℂ),
          (#Γ : ℝ) ≤ C * q / ε ^ 2 ∧
          (1 - (ε / κ) ^ q) * (#(AddChar.bohrFinset Γ (c * ε)) : ℝ) ≤
            #((A + B) ∩ (x +ᵥ AddChar.bohrFinset Γ (c * ε))) := by
  obtain ⟨c, hc0, C, hC0, hcls⟩ := exists_bohrFinset_rpow_norm_addConvolution_sub_le
  refine ⟨c, hc0, C, hC0, ?_⟩
  intro G _ _ _ A B α β κ ε q hα0 _ hβ0 _ hA hB hκ hε0 hε1 hq
  set N : ℝ := (Fintype.card G : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hκ0 : 0 < κ := hκ ▸ Real.sqrt_pos.mpr (mul_pos hα0 hβ0)
  set α' : ℝ := (#A : ℝ) / N
  set β' : ℝ := (#B : ℝ) / N
  set κ' : ℝ := Real.sqrt (α' * β')
  have hα'_ge : α ≤ α' := (le_div_iff₀ hNpos).mpr hA
  have hβ'_ge : β ≤ β' := (le_div_iff₀ hNpos).mpr hB
  have hα'_pos : 0 < α' := lt_of_lt_of_le hα0 hα'_ge
  have hβ'_pos : 0 < β' := lt_of_lt_of_le hβ0 hβ'_ge
  have hκ'_ge : κ ≤ κ' := by
    rw [hκ]
    exact Real.sqrt_le_sqrt (mul_le_mul hα'_ge hβ'_ge hβ0.le hα'_pos.le)
  have hA_eq : (#A : ℝ) = α' * N := (div_mul_cancel₀ _ hNpos.ne').symm
  have hB_eq : (#B : ℝ) = β' * N := (div_mul_cancel₀ _ hNpos.ne').symm
  obtain ⟨Γ, hΓ, hconv⟩ := hcls A B hα'_pos hβ'_pos hA_eq hB_eq rfl hε0 hε1 hq
  set B_set := AddChar.bohrFinset Γ (c * ε)
  have hB_ne : B_set.Nonempty := ⟨0, AddChar.zero_mem_bohrFinset (mul_nonneg hc0.le hε0.le)⟩
  obtain ⟨x, hx⟩ := exists_vadd_bohrFinset_inter_ge_of_rpow_sum_le
    A B B_set hB_ne hα'_pos hβ'_pos hA_eq.ge hB_eq.ge rfl hε0.le (by linarith) hconv
  have hdiv_le : ε / κ' ≤ ε / κ := div_le_div_of_nonneg_left hε0.le hκ0 hκ'_ge
  have hpow_le : (ε / κ') ^ q ≤ (ε / κ) ^ q :=
    Real.rpow_le_rpow (div_nonneg hε0.le (lt_of_lt_of_le hκ0 hκ'_ge).le) hdiv_le (by linarith)
  have hcoeff_le : 1 - (ε / κ) ^ q ≤ 1 - (ε / κ') ^ q := sub_le_sub_left hpow_le 1
  exact ⟨x, Γ, hΓ, (mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)).trans hx⟩

end BohrAndCLS

end Papers.arxiv_2012_13433
