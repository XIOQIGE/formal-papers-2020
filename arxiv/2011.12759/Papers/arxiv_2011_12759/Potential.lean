module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Alim, "Difference equation for the
   Gromov-Witten potential of the resolved conifold", arXiv:2011.12759,
   https://arxiv.org/abs/2011.12759, DOI: https://doi.org/10.1016/j.geomphys.2022.104688.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator
public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Yukawa
public import PaperLib.RingTheory.LaurentSeries.ExponentialShift
public import PaperLib.RingTheory.PowerSeries.BernoulliSecondDiff
public import PaperLib.RingTheory.PowerSeries.FormalPolylog
public import Mathlib.RingTheory.LaurentSeries

/-!
# Gromov-Witten Potentials and the Resolved Conifold

This module formalizes Section 2 of Murad Alim, *Difference equation for the Gromov-Witten
potential of the resolved conifold* (`arXiv:2011.12759`,
DOI `10.1016/j.geomphys.2022.104688`):

1. Formal genus-expanded Gromov-Witten potentials `evenGenusLaurent f = ∑_{g ≥ 0} λ^{2g-2} f_g`
   and their decomposition `F = F_{β=0} + \tilde{F}` into constant-map and non-constant-map parts.
2. The Faber-Pandharipande universal higher-genus constant-map contribution `F^g_{β=0}` (`g ≥ 2`).
3. The non-constant-map Gromov-Witten potential `\tilde{F}(λ, t) = ∑_{g ≥ 0} λ^{2g-2} \tilde{F}^g`
   of the resolved conifold `O(-1) ⊕ O(-1) → ℙ^1`, its Euler-derivative presentation
   `\tilde{F}^g = ((-1)^{g-1} B_{2g} / (2g (2g-2)!)) θ_q^{2g-2} Li_1(q)`, its genus-0 bridge to
   `AlgebraicGeometry.gopakumarVafaToGW`, and its transposed Fourier-mode representations via
   `LaurentSeries.sinSqInvLaurent` and `LaurentSeries.bernoulliSecondDiffLaurent`.
4. The scaled differential operator `scaledDerivT i = i θ_q` (`(1 / 2π) ∂_t` under
   `q = exp(2π i t)`) and symmetric difference operator
   `symmSecondDiff i F = F(λ, t + λ / 2π) - 2 F(λ, t) + F(λ, t - λ / 2π)`.

## Main declarations

* `Papers.arxiv_2011_12759.evenGenusLaurent`: genus expansion `∑_{g ≥ 0} λ^{2g-2} f_g`.
* `Papers.arxiv_2011_12759.constMapPart`, `Papers.arxiv_2011_12759.nonConstMapPart`:
  decomposition `F = F_{β=0} + \tilde{F}` into constant-map and non-constant-map contributions.
* `Papers.arxiv_2011_12759.constMapContribution`: Faber-Pandharipande constant-map term
  `F^g_{β=0}` for `g ≥ 2`.
* `Papers.arxiv_2011_12759.conifoldGenusCoeff`,
  `Papers.arxiv_2011_12759.conifoldGenusPotential`,
  `Papers.arxiv_2011_12759.conifoldPotential`: resolved conifold non-constant-map GW potential.
* `Papers.arxiv_2011_12759.natMulIUnit`,
  `Papers.arxiv_2011_12759.coeff_transpose_conifoldPotential`,
  `Papers.arxiv_2011_12759.coeff_transpose_conifoldPotential_eq_bernoulli`:
  exact `[q^n]` Laurent-mode identities linking `\tilde{F}` to `sinSqInvLaurent` and
  `bernoulliSecondDiffLaurent`.
* `Papers.arxiv_2011_12759.scaledDerivT`, `Papers.arxiv_2011_12759.symmSecondDiff`:
  formal `(1 / 2π) ∂_t` derivation and symmetric second-difference operator.

## Source correspondence

Source file: `main.tex` (`arXiv:2011.12759`):

* Section 2, eq. (2.1) (lines 143-145): `evenGenusLaurent`.
* Section 2, eq. (2.2) (lines 149-151): `constMapPart_add_nonConstMapPart`.
* Section 2, eq. (2.3) (lines 153-155): `constMapContribution`,
  `constMapContribution_of_two_le`, `constMapContribution_two`.
* Section 2, eq. (2.5) (lines 162-164): `conifoldGenusPotential`, `conifoldPotential`,
  `conifoldGenusPotential_zero`, `conifoldGenusPotential_of_pos`,
  `coeff_conifoldGenusPotential_zero_eq_gopakumarVafaToGW`.
* Section 3, eq. (3.3) (line 189): `conifoldGenusPotential_eq_eulerTheta`.
* Section 3, eq. (3.7) (line 207): `coeff_transpose_conifoldPotential_eq_bernoulli`.

## Formalization Notes

Equation (2.6) (`main.tex:167`) prints the lower summation index of `Li_s(z)` as `n = 0` rather
than `n = 1`; see `README.md#formalization-notes` and `Papers/arxiv_2011_12759/Errata.lean`.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2011_12759

private lemma bernoulli_four_eq : bernoulli 4 = -(1 / 30 : ℚ) := by
  have h5 := sum_bernoulli 5
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, hb3, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at h5
  norm_num [Nat.choose] at h5
  linarith

section EvenGenusLaurent

variable {R : Type*} [CommRing R]

/-- Formal even-genus Laurent expansion `∑_{g ≥ 0} λ^{2g - 2} f g ∈ R⸨λ⸩`. -/
noncomputable def evenGenusLaurent (f : ℕ → R) : LaurentSeries R :=
  HahnSeries.ofSuppBddBelow
    (fun r : ℤ ↦ if (-2 : ℤ) ≤ r ∧ Even (r + 2).toNat then f ((r + 2).toNat / 2) else 0)
    ⟨-2, fun r hr ↦ by
      by_contra hlt
      have hnot : ¬ (-2 : ℤ) ≤ r := not_le.mpr (not_le.mp hlt)
      exact hr (by simp [hnot])⟩

/-- Definitional expansion of `evenGenusLaurent`. -/
theorem evenGenusLaurent_def (f : ℕ → R) :
    evenGenusLaurent f = HahnSeries.ofSuppBddBelow
      (fun r : ℤ ↦ if (-2 : ℤ) ≤ r ∧ Even (r + 2).toNat then f ((r + 2).toNat / 2) else 0)
      ⟨-2, fun r hr ↦ by
        by_contra hlt
        have hnot : ¬ (-2 : ℤ) ≤ r := not_le.mpr (not_le.mp hlt)
        exact hr (by simp [hnot])⟩ := by
  rfl

/-- General coefficient formula for `evenGenusLaurent`. -/
@[simp, grind =]
theorem coeff_evenGenusLaurent (f : ℕ → R) (r : ℤ) :
    (evenGenusLaurent f).coeff r =
      if (-2 : ℤ) ≤ r ∧ Even (r + 2).toNat then f ((r + 2).toNat / 2) else 0 := by
  rfl

/-- Extracting the genus-`g` coefficient `[λ^{2g - 2}]` from `evenGenusLaurent f`. -/
@[grind =]
theorem coeff_two_mul_sub_two_evenGenusLaurent (f : ℕ → R) (g : ℕ) :
    (evenGenusLaurent f).coeff (2 * (g : ℤ) - 2) = f g := by
  have hge : (-2 : ℤ) ≤ 2 * (g : ℤ) - 2 := by omega
  have hto : (2 * (g : ℤ) - 2 + 2).toNat = 2 * g := by omega
  rw [coeff_evenGenusLaurent, ite_eq_left ⟨hge, hto ▸ ⟨g, by ring⟩⟩, hto,
    show 2 * g / 2 = g by omega]

/-- Every coefficient of `evenGenusLaurent f` below degree `-2` vanishes. -/
theorem coeff_evenGenusLaurent_of_lt_neg_two (f : ℕ → R) {r : ℤ} (hr : r < -2) :
    (evenGenusLaurent f).coeff r = 0 := by
  rw [coeff_evenGenusLaurent, ite_eq_right]
  rintro ⟨hge, _⟩
  omega

/-- Every odd-degree coefficient of `evenGenusLaurent f` vanishes. -/
theorem coeff_evenGenusLaurent_of_odd (f : ℕ → R) {r : ℤ} (hr : Odd r) :
    (evenGenusLaurent f).coeff r = 0 := by
  rw [coeff_evenGenusLaurent, ite_eq_right]
  rintro ⟨hge, ⟨m, hm⟩⟩
  obtain ⟨k, rfl⟩ := hr
  omega

/-- `evenGenusLaurent` vanishes on the zero sequence. -/
@[simp]
theorem evenGenusLaurent_zero : evenGenusLaurent (0 : ℕ → R) = 0 := by
  ext r
  simp

/-- `evenGenusLaurent` is additive in the genus sequence. -/
theorem evenGenusLaurent_add (f g : ℕ → R) :
    evenGenusLaurent (f + g) = evenGenusLaurent f + evenGenusLaurent g := by
  ext r
  simp only [coeff_evenGenusLaurent, HahnSeries.coeff_add, Pi.add_apply]
  split_ifs <;> simp

/-- `evenGenusLaurent` commutes with scalar multiplication by constants in `R`. -/
theorem evenGenusLaurent_smul (c : R) (f : ℕ → R) :
    evenGenusLaurent (fun g ↦ c * f g) = HahnSeries.C c * evenGenusLaurent f := by
  ext r
  rw [coeff_evenGenusLaurent, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
    coeff_evenGenusLaurent]
  split_ifs <;> simp

/-- `evenGenusLaurent` is injective on genus sequences. -/
theorem evenGenusLaurent_injective : Function.Injective (evenGenusLaurent (R := R)) := by
  intro f g h
  ext n
  have hcoeff := congrArg (fun F : LaurentSeries R ↦ F.coeff (2 * (n : ℤ) - 2)) h
  rwa [coeff_two_mul_sub_two_evenGenusLaurent, coeff_two_mul_sub_two_evenGenusLaurent] at hcoeff

end EvenGenusLaurent

section ConstantMapSplit

variable {A : Type*} [CommRing A]

/-- Constant-map part `F_{β = 0}` of a univariate Gromov-Witten potential `F ∈ A⟦X⟧⸨λ⸩`, extracting
the degree-`0` power-series term at every Laurent degree in `λ`. -/
noncomputable def constMapPart (F : LaurentSeries (A⟦X⟧)) : LaurentSeries (A⟦X⟧) :=
  HahnSeries.ofSuppBddBelow
    (fun r : ℤ ↦ PowerSeries.C (PowerSeries.constantCoeff (F.coeff r)))
    ⟨F.order, fun r hr ↦ by
      by_contra hlt
      have hlt' : r < F.order := not_le.mp hlt
      exact hr (by simp [HahnSeries.coeff_eq_zero_of_lt_order hlt'])⟩

/-- Non-constant-map part `\tilde{F} = F - F_{β = 0}` of a univariate potential `F ∈ A⟦X⟧⸨λ⸩`. -/
noncomputable def nonConstMapPart (F : LaurentSeries (A⟦X⟧)) : LaurentSeries (A⟦X⟧) :=
  F - constMapPart F

/-- Definitional expansion of `constMapPart`. -/
theorem constMapPart_def (F : LaurentSeries (A⟦X⟧)) :
    constMapPart F = HahnSeries.ofSuppBddBelow
      (fun r : ℤ ↦ PowerSeries.C (PowerSeries.constantCoeff (F.coeff r)))
      ⟨F.order, fun r hr ↦ by
        by_contra hlt
        have hlt' : r < F.order := not_le.mp hlt
        exact hr (by simp [HahnSeries.coeff_eq_zero_of_lt_order hlt'])⟩ := by
  rfl

/-- Definitional expansion of `nonConstMapPart`. -/
theorem nonConstMapPart_def (F : LaurentSeries (A⟦X⟧)) :
    nonConstMapPart F = F - constMapPart F := by
  rfl

/-- Coefficient formula for `constMapPart`. -/
@[simp, grind =]
theorem coeff_constMapPart (F : LaurentSeries (A⟦X⟧)) (r : ℤ) :
    (constMapPart F).coeff r = PowerSeries.C (PowerSeries.constantCoeff (F.coeff r)) := by
  rfl

/-- Coefficient formula for `nonConstMapPart`. -/
@[simp, grind =]
theorem coeff_nonConstMapPart (F : LaurentSeries (A⟦X⟧)) (r : ℤ) :
    (nonConstMapPart F).coeff r =
      F.coeff r - PowerSeries.C (PowerSeries.constantCoeff (F.coeff r)) := by
  rfl

/-- Decomposition `F = F_{β = 0} + \tilde{F}` for any univariate GW potential `F`. -/
theorem constMapPart_add_nonConstMapPart (F : LaurentSeries (A⟦X⟧)) :
    constMapPart F + nonConstMapPart F = F := by
  rw [nonConstMapPart_def, add_sub_cancel]

/-- Every `λ`-coefficient of `nonConstMapPart F` has zero constant term in `q`. -/
@[grind =]
theorem constantCoeff_coeff_nonConstMapPart (F : LaurentSeries (A⟦X⟧)) (r : ℤ) :
    PowerSeries.constantCoeff ((nonConstMapPart F).coeff r) = 0 := by
  simp

end ConstantMapSplit

section FaberPandharipandeConstantMap

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The Faber-Pandharipande universal higher-genus constant-map contribution
`F^g_{β=0} = χ (-1)^{g-1} B_{2g} B_{2g-2} / (4g (2g-2) (2g-2)!)` for `g ≥ 2` (and `0` for
`g < 2`, where constant-map terms are `t`-dependent). -/
def constMapContribution (χ : A) (g : ℕ) : A :=
  if 2 ≤ g then
    χ * algebraMap ℚ A
      ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) * bernoulli (2 * g - 2) /
        ((4 * g : ℚ) * (2 * g - 2 : ℚ) * ((2 * g - 2)! : ℚ)))
  else 0

/-- Definitional expansion of `constMapContribution`. -/
theorem constMapContribution_def (χ : A) (g : ℕ) :
    constMapContribution χ g =
      if 2 ≤ g then
        χ * algebraMap ℚ A
          ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) * bernoulli (2 * g - 2) /
            ((4 * g : ℚ) * (2 * g - 2 : ℚ) * ((2 * g - 2)! : ℚ)))
      else 0 := by
  rfl

/-- Exact Faber-Pandharipande formula for `constMapContribution χ g` whenever `g ≥ 2`. -/
theorem constMapContribution_of_two_le (χ : A) {g : ℕ} (hg : 2 ≤ g) :
    constMapContribution χ g =
      χ * algebraMap ℚ A
        ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) * bernoulli (2 * g - 2) /
          ((4 * g : ℚ) * (2 * g - 2 : ℚ) * ((2 * g - 2)! : ℚ))) := by
  rw [constMapContribution_def, ite_eq_left hg]

/-- Genus-`2` constant-map contribution `F^2_{β=0} = χ / 5760`. -/
theorem constMapContribution_two (χ : A) :
    constMapContribution χ 2 = χ * algebraMap ℚ A (1 / 5760 : ℚ) := by
  rw [constMapContribution_of_two_le χ le_rfl]
  congr 2
  rw [show 2 * 2 = 4 by rfl, show 4 - 2 = 2 by rfl, bernoulli_four_eq, bernoulli_two]
  norm_num [Nat.factorial]

/-- For the resolved conifold (`χ = 2`), the genus-`2` constant-map contribution is `1 / 2880`. -/
theorem constMapContribution_conifold_two :
    constMapContribution (2 : ℚ) 2 = 1 / 2880 := by
  rw [constMapContribution_two]
  norm_num

end FaberPandharipandeConstantMap

section ResolvedConifold

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- Rational prefactor of the genus-`g` resolved-conifold GW potential: `1` at `g = 0` and
`(-1)^{g-1} B_{2g} / (2g (2g - 2)!)` for `g ≥ 1`. -/
def conifoldGenusCoeff (g : ℕ) : A :=
  if g = 0 then 1
  else algebraMap ℚ A
    ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) / ((2 * g : ℚ) * ((2 * g - 2)! : ℚ)))

/-- Genus-`g` non-constant-map Gromov-Witten potential `\tilde{F}^g(q) ∈ A⟦q⟧` of the resolved
conifold: `\tilde{F}^0 = Li_3(q)` and
`\tilde{F}^g = ((-1)^{g-1} B_{2g} / (2g (2g-2)!)) Li_{3-2g}(q)` for `g ≥ 1`. -/
noncomputable def conifoldGenusPotential (g : ℕ) : A⟦X⟧ :=
  PowerSeries.C (conifoldGenusCoeff A g) * PowerSeries.formalPolylog A (3 - 2 * (g : ℤ))

/-- All-genus non-constant-map Gromov-Witten potential
`\tilde{F}(λ, q) = ∑_{g ≥ 0} λ^{2g - 2} \tilde{F}^g(q) ∈ A⟦q⟧⸨λ⸩` of the resolved conifold. -/
noncomputable def conifoldPotential : LaurentSeries (A⟦X⟧) :=
  evenGenusLaurent (conifoldGenusPotential A)

/-- The unit `n • i ∈ Aˣ` associated to a positive integer `n` and a square root `i` of `-1`
in a `ℚ`-algebra `A`. -/
noncomputable def natMulIUnit {i : A} (hi : i ^ 2 = -1) {n : ℕ} (hn : 0 < n) : Aˣ :=
  Units.mk (n • i) (-(algebraMap ℚ A (n : ℚ)⁻¹ * i))
    (by
      rw [nsmul_eq_mul, show (n : A) = algebraMap ℚ A (n : ℚ) by simp]
      calc
        algebraMap ℚ A (n : ℚ) * i * -(algebraMap ℚ A (n : ℚ)⁻¹ * i)
            = -(algebraMap ℚ A (n : ℚ) * algebraMap ℚ A (n : ℚ)⁻¹ * i ^ 2) := by ring
        _ = -(algebraMap ℚ A ((n : ℚ) * (n : ℚ)⁻¹) * (-1)) := by rw [← map_mul, hi]
        _ = 1 := by
          rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]
          ring)
    (by
      rw [nsmul_eq_mul, show (n : A) = algebraMap ℚ A (n : ℚ) by simp]
      calc
        -(algebraMap ℚ A (n : ℚ)⁻¹ * i) * (algebraMap ℚ A (n : ℚ) * i)
            = -(algebraMap ℚ A (n : ℚ)⁻¹ * algebraMap ℚ A (n : ℚ) * i ^ 2) := by ring
        _ = -(algebraMap ℚ A ((n : ℚ)⁻¹ * (n : ℚ)) * (-1)) := by rw [← map_mul, hi]
        _ = 1 := by
          rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]
          ring)

variable {A}

/-- Coercion of `natMulIUnit A hi hn` to `A` is `n • i`. -/
@[simp, grind =]
theorem coe_natMulIUnit {i : A} (hi : i ^ 2 = -1) {n : ℕ} (hn : 0 < n) :
    ((natMulIUnit A hi hn : Aˣ) : A) = n • i := by
  rfl

/-- Inverse coercion of `natMulIUnit A hi hn` to `A` is `-(n⁻¹ · i)`. -/
@[simp, grind =]
theorem coe_inv_natMulIUnit {i : A} (hi : i ^ 2 = -1) {n : ℕ} (hn : 0 < n) :
    (((natMulIUnit A hi hn)⁻¹ : Aˣ) : A) = -(algebraMap ℚ A (n : ℚ)⁻¹ * i) := by
  rfl

/-- Definitional expansion of `conifoldGenusCoeff`. -/
theorem conifoldGenusCoeff_def (g : ℕ) :
    conifoldGenusCoeff A g =
      if g = 0 then 1
      else algebraMap ℚ A
        ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) / ((2 * g : ℚ) * ((2 * g - 2)! : ℚ))) := by
  rfl

/-- At genus `0`, `conifoldGenusCoeff A 0 = 1`. -/
@[simp, grind =]
theorem conifoldGenusCoeff_zero : conifoldGenusCoeff A 0 = 1 := by
  simp [conifoldGenusCoeff_def]

/-- For `g ≥ 1`, `conifoldGenusCoeff A g` equals `(-1)^{g-1} B_{2g} / (2g (2g-2)!)`. -/
theorem conifoldGenusCoeff_of_pos {g : ℕ} (hg : 1 ≤ g) :
    conifoldGenusCoeff A g =
      algebraMap ℚ A
        ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) / ((2 * g : ℚ) * ((2 * g - 2)! : ℚ))) := by
  rw [conifoldGenusCoeff_def, ite_eq_right (by omega)]

/-- At genus `1`, `conifoldGenusCoeff A 1 = 1 / 12`. -/
@[simp, grind =]
theorem conifoldGenusCoeff_one :
    conifoldGenusCoeff A 1 = algebraMap ℚ A (1 / 12 : ℚ) := by
  rw [conifoldGenusCoeff_of_pos le_rfl]
  congr 1
  rw [show 2 * 1 = 2 by rfl, bernoulli_two]
  norm_num [Nat.factorial]

/-- At genus `2`, `conifoldGenusCoeff A 2 = 1 / 240`. -/
@[simp, grind =]
theorem conifoldGenusCoeff_two :
    conifoldGenusCoeff A 2 = algebraMap ℚ A (1 / 240 : ℚ) := by
  rw [conifoldGenusCoeff_of_pos (by decide)]
  congr 1
  rw [show 2 * 2 = 4 by rfl, bernoulli_four_eq]
  norm_num [Nat.factorial]

/-- Agreement of `conifoldGenusCoeff A g` with `[u^{2g - 2}] ℐ_sin(u)` for every `g : ℕ`. -/
theorem conifoldGenusCoeff_eq_coeff_sinSqInvLaurent (g : ℕ) :
    conifoldGenusCoeff A g = (LaurentSeries.sinSqInvLaurent A).coeff (2 * (g : ℤ) - 2) := by
  cases g with
  | zero =>
    simp [LaurentSeries.coeff_sinSqInvLaurent]
  | succ g =>
    rw [conifoldGenusCoeff_of_pos (Nat.succ_pos g),
      LaurentSeries.coeff_two_mul_sub_two_sinSqInvLaurent (Nat.succ_pos g)]

/-- Definitional expansion of `conifoldGenusPotential`. -/
theorem conifoldGenusPotential_def (g : ℕ) :
    conifoldGenusPotential A g =
      PowerSeries.C (conifoldGenusCoeff A g) * PowerSeries.formalPolylog A (3 - 2 * (g : ℤ)) := by
  rfl

/-- Genus-`0` resolved conifold potential `\tilde{F}^0 = Li_3(q)`. -/
@[simp, grind =]
theorem conifoldGenusPotential_zero :
    conifoldGenusPotential A 0 = PowerSeries.formalPolylog A 3 := by
  simp [conifoldGenusPotential_def]

/-- Higher-genus resolved conifold potential for `g ≥ 1`. -/
theorem conifoldGenusPotential_of_pos {g : ℕ} (hg : 1 ≤ g) :
    conifoldGenusPotential A g =
      PowerSeries.C (algebraMap ℚ A
        ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) / ((2 * g : ℚ) * ((2 * g - 2)! : ℚ)))) *
        PowerSeries.formalPolylog A (3 - 2 * (g : ℤ)) := by
  rw [conifoldGenusPotential_def, conifoldGenusCoeff_of_pos hg]

/-- Genus-`1` potential `\tilde{F}^1(q) = (1 / 12) Li_1(q)`. -/
theorem conifoldGenusPotential_one :
    conifoldGenusPotential A 1 =
      PowerSeries.C (algebraMap ℚ A (1 / 12 : ℚ)) * PowerSeries.formalPolylog A 1 := by
  rw [conifoldGenusPotential_def, conifoldGenusCoeff_one]
  norm_num

/-- Genus-`2` potential `\tilde{F}^2(q) = (1 / 240) Li_{-1}(q)`. -/
theorem conifoldGenusPotential_two :
    conifoldGenusPotential A 2 =
      PowerSeries.C (algebraMap ℚ A (1 / 240 : ℚ)) * PowerSeries.formalPolylog A (-1) := by
  rw [conifoldGenusPotential_def, conifoldGenusCoeff_two]
  norm_num

/-- Euler-derivative presentation `\tilde{F}^g = c_g · θ_q^{2g - 2} Li_1(q)` for `g ≥ 1`. -/
theorem conifoldGenusPotential_eq_eulerTheta {g : ℕ} (hg : 1 ≤ g) :
    conifoldGenusPotential A g =
      conifoldGenusCoeff A g •
        (PowerSeries.eulerTheta A ^ (2 * g - 2)) (PowerSeries.formalPolylog A 1) := by
  rw [conifoldGenusPotential_def, PowerSeries.pow_eulerTheta_formalPolylog_one hg,
    PowerSeries.smul_eq_C_mul]

/-- Coefficient formula for `conifoldGenusPotential A g`. -/
@[simp, grind =]
theorem coeff_conifoldGenusPotential (g n : ℕ) :
    PowerSeries.coeff n (conifoldGenusPotential A g) =
      if n = 0 then 0
      else conifoldGenusCoeff A g * algebraMap ℚ A ((n : ℚ) ^ (2 * (g : ℤ) - 3)) := by
  rw [conifoldGenusPotential_def, PowerSeries.coeff_C_mul, PowerSeries.coeff_formalPolylog]
  split_ifs with hn
  · simp
  · congr 2
    ring

/-- Every `conifoldGenusPotential A g` has zero constant term. -/
@[simp, grind =]
theorem constantCoeff_conifoldGenusPotential (g : ℕ) :
    PowerSeries.constantCoeff (conifoldGenusPotential A g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_conifoldGenusPotential]
  simp

/-- The genus-`0` resolved conifold potential matches the Gopakumar-Vafa multiple-cover transform
`AlgebraicGeometry.gopakumarVafaToGW` with `n^0_1 = 1` and `n^0_d = 0` for `d ≠ 1`. -/
theorem coeff_conifoldGenusPotential_zero_eq_gopakumarVafaToGW (d : ℕ) :
    PowerSeries.coeff d (conifoldGenusPotential A 0) =
      AlgebraicGeometry.gopakumarVafaToGW (fun n : ℕ ↦ if n = 1 then (1 : A) else 0) d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [AlgebraicGeometry.gopakumarVafaToGW_zero]
  · rw [AlgebraicGeometry.gopakumarVafaToGW_def, coeff_conifoldGenusPotential, ite_eq_right hd,
      conifoldGenusCoeff_zero, one_mul]
    have hd_mem : d ∈ d.divisors := Nat.mem_divisors_self d hd
    rw [Finset.sum_eq_single d]
    · rw [Nat.div_self (Nat.pos_of_ne_zero hd), ite_eq_left rfl, mul_one]
      congr 1
      rw [show 2 * ((0 : ℕ) : ℤ) - 3 = (-3 : ℤ) by norm_num, zpow_neg,
        show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, one_div]
    · intro k hk hkd
      have hdiv : d / k ≠ 1 := by
        intro h1
        have hkdvd : k ∣ d := (Nat.mem_divisors.mp hk).1
        have hmul := Nat.div_mul_cancel hkdvd
        rw [h1, one_mul] at hmul
        exact hkd hmul
      rw [ite_eq_right hdiv, mul_zero]
    · intro hnot
      exact absurd hd_mem hnot

/-- Definitional expansion of `conifoldPotential`. -/
theorem conifoldPotential_def :
    conifoldPotential A = evenGenusLaurent (conifoldGenusPotential A) := by
  rfl

/-- Genus-`g` coefficient `[λ^{2g - 2}] \tilde{F} = \tilde{F}^g`. -/
@[grind =]
theorem coeff_two_mul_sub_two_conifoldPotential (g : ℕ) :
    (conifoldPotential A).coeff (2 * (g : ℤ) - 2) = conifoldGenusPotential A g :=
  coeff_two_mul_sub_two_evenGenusLaurent (conifoldGenusPotential A) g

/-- General Laurent coefficient formula for `conifoldPotential A`. -/
@[simp, grind =]
theorem coeff_conifoldPotential (r : ℤ) :
    (conifoldPotential A).coeff r =
      if (-2 : ℤ) ≤ r ∧ Even (r + 2).toNat then
        conifoldGenusPotential A ((r + 2).toNat / 2)
      else 0 := by
  rfl

/-- Every coefficient of `conifoldPotential A` below degree `-2` vanishes. -/
theorem coeff_conifoldPotential_of_lt_neg_two {r : ℤ} (hr : r < -2) :
    (conifoldPotential A).coeff r = 0 :=
  coeff_evenGenusLaurent_of_lt_neg_two (conifoldGenusPotential A) hr

/-- `conifoldPotential A` is purely non-constant (`\tilde{F} = nonConstMapPart \tilde{F}`). -/
theorem nonConstMapPart_conifoldPotential :
    nonConstMapPart (conifoldPotential A) = conifoldPotential A := by
  ext r n
  rw [coeff_nonConstMapPart, coeff_conifoldPotential]
  split_ifs with h
  · simp [constantCoeff_conifoldGenusPotential]
  · simp

/-- The degree-`0` mode of the transposed resolved conifold potential vanishes. -/
@[simp, grind =]
theorem coeff_zero_transpose_conifoldPotential :
    PowerSeries.coeff 0 (LaurentSeries.laurentPowerTranspose A (conifoldPotential A)) = 0 := by
  ext r
  rw [LaurentSeries.coeff_coeff_laurentPowerTranspose, coeff_conifoldPotential,
    HahnSeries.coeff_zero]
  split_ifs <;> simp

private lemma coe_natUnit_zpow {n : ℕ} (hn : 0 < n) (r : ℤ) :
    ((LaurentSeries.natUnit A hn ^ r : Aˣ) : A) = algebraMap ℚ A ((n : ℚ) ^ r) := by
  have h1 : ((LaurentSeries.natUnit A hn : Aˣ) : A) = algebraMap ℚ A (n : ℚ) := by
    rw [LaurentSeries.coe_natUnit]
    simp
  have hinv : (((LaurentSeries.natUnit A hn)⁻¹ : Aˣ) : A) = algebraMap ℚ A ((n : ℚ)⁻¹) := by
    have hmul : algebraMap ℚ A (n : ℚ) * (((LaurentSeries.natUnit A hn)⁻¹ : Aˣ) : A) = 1 := by
      rw [← h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hq := congrArg (algebraMap ℚ A ((n : ℚ)⁻¹) * ·) hmul
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one, one_mul,
      mul_one] at hq
    exact hq
  cases r with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, h1, map_pow]
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hinv, ← map_pow, inv_pow]

/-- Exact Fourier-mode formula for the transposed resolved conifold potential: for every `n > 0`,
`[q^n] \tilde{F}^T(λ, q) = (1 / n) · (2 sin(n λ / 2))^{-2}` in `A⸨λ⸩`. -/
theorem coeff_transpose_conifoldPotential {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (LaurentSeries.laurentPowerTranspose A (conifoldPotential A)) =
      HahnSeries.C (algebraMap ℚ A (1 / (n : ℚ))) *
        LaurentSeries.rescaleUnit (LaurentSeries.natUnit A hn)
          (LaurentSeries.sinSqInvLaurent A) := by
  ext r
  rw [LaurentSeries.coeff_coeff_laurentPowerTranspose, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, sub_zero, LaurentSeries.coeff_rescaleUnit,
    coeff_conifoldPotential, coe_natUnit_zpow hn r]
  by_cases hcond : (-2 : ℤ) ≤ r ∧ Even (r + 2).toNat
  · obtain ⟨hge, ⟨g, hg⟩⟩ := hcond
    have hr : r = 2 * (g : ℤ) - 2 := by omega
    have hdiv : (r + 2).toNat / 2 = g := by omega
    rw [ite_eq_left ⟨hge, ⟨g, hg⟩⟩, hdiv, coeff_conifoldGenusPotential, ite_eq_right hn.ne',
      conifoldGenusCoeff_eq_coeff_sinSqInvLaurent, hr]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow : algebraMap ℚ A (1 / (n : ℚ)) * algebraMap ℚ A ((n : ℚ) ^ (2 * (g : ℤ) - 2)) =
        algebraMap ℚ A ((n : ℚ) ^ (2 * (g : ℤ) - 3)) := by
      rw [← map_mul, one_div, ← zpow_neg_one, ← zpow_add₀ hnq]
      congr 2
      ring
    rw [← mul_assoc, hpow, mul_comm]
  · rw [ite_eq_right hcond, map_zero, LaurentSeries.coeff_sinSqInvLaurent]
    split_ifs with h1 h2
    · exfalso
      apply hcond
      subst h1
      exact ⟨le_rfl, ⟨0, rfl⟩⟩
    · exfalso
      apply hcond
      obtain ⟨h0, ⟨m, hm⟩⟩ := h2
      exact ⟨by omega, ⟨m + 1, by omega⟩⟩
    · simp

/-- Exact Bernoulli-series mode formula for the transposed resolved conifold potential: when
`i ∈ A` satisfies `i^2 = -1` and `n > 0`, `[q^n] \tilde{F}^T = -(1 / n) · σ_{i n}(ℐ_B(λ))` in
`A⸨λ⸩`. -/
theorem coeff_transpose_conifoldPotential_eq_bernoulli {i : A} (hi : i ^ 2 = -1) {n : ℕ}
    (hn : 0 < n) :
    PowerSeries.coeff n (LaurentSeries.laurentPowerTranspose A (conifoldPotential A)) =
      -HahnSeries.C (algebraMap ℚ A (1 / (n : ℚ))) *
        LaurentSeries.rescaleUnit (natMulIUnit A hi hn)
          (LaurentSeries.bernoulliSecondDiffLaurent A) := by
  let u := natMulIUnit A hi hn
  have hu_even : ∀ g : ℕ, ((u ^ (2 * (g : ℤ) - 2) : Aˣ) : A) =
      (-1 : A) ^ (g + 1) * algebraMap ℚ A ((n : ℚ) ^ (2 * (g : ℤ) - 2)) := by
    intro g
    cases g with
    | zero =>
      rw [show 2 * ((0 : ℕ) : ℤ) - 2 = (-2 : ℤ) by norm_num, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
        coe_inv_natMulIUnit, show (0 + 1 : ℕ) = 1 by rfl, pow_one, neg_one_mul, zpow_neg,
        zpow_natCast]
      calc
        (-(algebraMap ℚ A (n : ℚ)⁻¹ * i)) ^ 2
            = (algebraMap ℚ A (n : ℚ)⁻¹) ^ 2 * i ^ 2 := by ring
        _ = -(algebraMap ℚ A ((n : ℚ)⁻¹ ^ 2)) := by rw [hi, map_pow]; ring
        _ = -(algebraMap ℚ A (((n : ℚ) ^ 2)⁻¹)) := by rw [inv_pow]
    | succ g =>
      have hexp : (2 * ((g + 1 : ℕ) : ℤ) - 2) = ((2 * g : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, coe_natMulIUnit, nsmul_eq_mul,
        show (n : A) = algebraMap ℚ A (n : ℚ) by simp, mul_pow, pow_mul i 2 g, hi,
        ← map_pow, zpow_natCast,
        show (-1 : A) ^ (g + 1 + 1) = (-1 : A) ^ g by
          rw [show g + 1 + 1 = g + 2 by ring, pow_add]
          norm_num]
      ring
  ext r
  rw [LaurentSeries.coeff_coeff_laurentPowerTranspose, coeff_conifoldPotential, neg_mul,
    HahnSeries.coeff_neg, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
    LaurentSeries.coeff_rescaleUnit, LaurentSeries.coeff_bernoulliSecondDiffLaurent]
  by_cases hcond : (-2 : ℤ) ≤ r ∧ Even (r + 2).toNat
  · obtain ⟨hge, ⟨g, hg⟩⟩ := hcond
    have hr : r = 2 * (g : ℤ) - 2 := by omega
    have hto : (r + 2).toNat = 2 * g := by omega
    have hdiv : (r + 2).toNat / 2 = g := by omega
    rw [ite_eq_left ⟨hge, ⟨g, hg⟩⟩, ite_eq_left hge, hdiv, hto, coeff_conifoldGenusPotential,
      ite_eq_right hn.ne', hr]
    change conifoldGenusCoeff A g * algebraMap ℚ A ((n : ℚ) ^ (2 * (g : ℤ) - 3)) =
      -(algebraMap ℚ A (1 / (n : ℚ)) * (((u ^ (2 * (g : ℤ) - 2) : Aˣ) : A) *
        PowerSeries.coeff (2 * g) (PowerSeries.bernoulliSecondDiffSeries A)))
    rw [hu_even g]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    cases g with
    | zero =>
      rw [conifoldGenusCoeff_zero, one_mul, mul_zero,
        PowerSeries.coeff_zero_bernoulliSecondDiffSeries, mul_one,
        show (0 + 1 : ℕ) = 1 by rfl, pow_one, neg_one_mul, mul_neg, neg_neg, ← map_mul]
      congr 1
      rw [one_div, ← zpow_neg_one, ← zpow_add₀ hnq]
      congr 1
    | succ g =>
      rw [conifoldGenusCoeff_of_pos (Nat.succ_pos g),
        PowerSeries.coeff_two_mul_bernoulliSecondDiffSeries (Nat.succ_pos g),
        show (-1 : A) ^ (g + 1 + 1) = algebraMap ℚ A ((-1 : ℚ) ^ g) by
          rw [show g + 1 + 1 = g + 2 by ring, pow_add]
          simp]
      simp only [← map_mul, ← map_neg]
      congr 1
      have hexp : (n : ℚ)⁻¹ * (n : ℚ) ^ (2 * ((g + 1 : ℕ) : ℤ) - 2) =
          (n : ℚ) ^ (2 * ((g + 1 : ℕ) : ℤ) - 3) := by
        rw [← zpow_neg_one, ← zpow_add₀ hnq]
        congr 1
        ring
      rw [one_div, ← hexp, show g + 1 - 1 = g by omega]
      ring
  · rw [ite_eq_right hcond, map_zero]
    by_cases hge : (-2 : ℤ) ≤ r
    · have hodd : Odd (r + 2).toNat :=
        Nat.not_even_iff_odd.mp fun hev ↦ hcond ⟨hge, hev⟩
      rw [ite_eq_left hge, PowerSeries.coeff_bernoulliSecondDiffSeries_of_odd hodd,
        mul_zero, mul_zero, neg_zero]
    · rw [ite_eq_right hge, mul_zero, mul_zero, neg_zero]

end ResolvedConifold

section OperatorsAndWitness

variable {A : Type*} [CommRing A]

/-- Scaled formal `t`-derivation `(1 / 2π) ∂_t = i · θ_q` on `A⟦q⟧`, where `q = exp(2π i t)`. -/
noncomputable def scaledDerivT (i : A) : A⟦X⟧ →ₗ[A] A⟦X⟧ :=
  i • PowerSeries.eulerTheta A

/-- Definitional expansion of `scaledDerivT`. -/
theorem scaledDerivT_def (i : A) :
    scaledDerivT i = i • PowerSeries.eulerTheta A := by
  rfl

/-- Pointwise evaluation of `scaledDerivT`. -/
@[simp, grind =]
theorem scaledDerivT_apply (i : A) (f : A⟦X⟧) :
    scaledDerivT i f = i • PowerSeries.eulerTheta A f := by
  rfl

/-- Iterating `scaledDerivT i` `k` times multiplies `θ_q^k` by `i^k`. -/
theorem pow_scaledDerivT (i : A) (k : ℕ) (f : A⟦X⟧) :
    (scaledDerivT i ^ k) f = i ^ k • (PowerSeries.eulerTheta A ^ k) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, scaledDerivT_apply, map_smul, pow_succ',
      smul_smul, pow_succ', mul_apply_eq_comp]

/-- Square of `scaledDerivT i` when `i^2 = -1`: `((1 / 2π) ∂_t)^2 = -θ_q^2`. -/
theorem sq_scaledDerivT {i : A} (hi : i ^ 2 = -1) (f : A⟦X⟧) :
    (scaledDerivT i ^ 2) f = -((PowerSeries.eulerTheta A ^ 2) f) := by
  rw [pow_scaledDerivT, hi, neg_one_smul]

/-- Coefficient formula for `(scaledDerivT i ^ k) f`. -/
@[simp, grind =]
theorem coeff_pow_scaledDerivT (i : A) (k n : ℕ) (f : A⟦X⟧) :
    PowerSeries.coeff n ((scaledDerivT i ^ k) f) = i ^ k * (n : A) ^ k * PowerSeries.coeff n f := by
  rw [pow_scaledDerivT, map_smul, PowerSeries.coeff_pow_eulerTheta, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_pow, mul_assoc]

/-- Over a `ℚ`-algebra with `i^2 = -1`, `((1 / 2π) ∂_t)^2 = -θ_q^2` is injective on power series
with zero constant term. -/
theorem sq_scaledDerivT_injective_of_constantCoeff_zero [Algebra ℚ A] {i : A} (hi : i ^ 2 = -1)
    {f g : A⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0)
    (h : (scaledDerivT i ^ 2) f = (scaledDerivT i ^ 2) g) :
    f = g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hf.trans hg.symm
  · have hcoeff := congrArg (PowerSeries.coeff n) h
    simp only [coeff_pow_scaledDerivT, hi, neg_one_mul] at hcoeff
    have hmul : algebraMap ℚ A ((n : ℚ) ^ 2) * PowerSeries.coeff n f =
        algebraMap ℚ A ((n : ℚ) ^ 2) * PowerSeries.coeff n g := by
      have hcast : algebraMap ℚ A ((n : ℚ) ^ 2) = (n : A) ^ 2 := by simp
      rw [hcast]
      linear_combination -hcoeff
    have hnq : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn)
    have hinv := congrArg (algebraMap ℚ A (((n : ℚ) ^ 2)⁻¹) * ·) hmul
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hnq, map_one, one_mul, one_mul] at hinv
    exact hinv

/-- Symmetric second-difference operator
`F(λ, t + \check{λ}) - 2 F(λ, t) + F(λ, t - \check{λ})` (`\check{λ} = λ / 2π`), realized on
`LaurentSeries (A⟦q⟧)` via `q ↦ q e^{± i λ}`. -/
noncomputable def symmSecondDiff [Algebra ℚ A] (i : A) (F : LaurentSeries (A⟦X⟧)) :
    (LaurentSeries A)⟦X⟧ :=
  LaurentSeries.laurentPowerShift A i F - 2 * LaurentSeries.laurentPowerShift A 0 F +
    LaurentSeries.laurentPowerShift A (-i) F

/-- Definitional expansion of `symmSecondDiff`. -/
theorem symmSecondDiff_def [Algebra ℚ A] (i : A) (F : LaurentSeries (A⟦X⟧)) :
    symmSecondDiff i F =
      LaurentSeries.laurentPowerShift A i F - 2 * LaurentSeries.laurentPowerShift A 0 F +
        LaurentSeries.laurentPowerShift A (-i) F := by
  rfl

/-- Mode-by-mode formula for `symmSecondDiff i F` at `[q^n]`. -/
@[simp, grind =]
theorem coeff_symmSecondDiff [Algebra ℚ A] (i : A) (F : LaurentSeries (A⟦X⟧)) (n : ℕ) :
    PowerSeries.coeff n (symmSecondDiff i F) =
      (LaurentSeries.expLaurent A (n • i) - 2 + LaurentSeries.expLaurent A (n • (-i))) *
        PowerSeries.coeff n (LaurentSeries.laurentPowerTranspose A F) := by
  rw [symmSecondDiff_def, map_add, map_sub,
    show (2 : (LaurentSeries A)⟦X⟧) * LaurentSeries.laurentPowerShift A 0 F =
      PowerSeries.C (2 : LaurentSeries A) * LaurentSeries.laurentPowerShift A 0 F from rfl,
    PowerSeries.coeff_C_mul, LaurentSeries.coeff_laurentPowerShift,
    LaurentSeries.coeff_laurentPowerShift, LaurentSeries.coeff_laurentPowerShift,
    nsmul_zero, LaurentSeries.expLaurent_zero, one_mul]
  ring

/-- `symmSecondDiff i` is additive. -/
theorem symmSecondDiff_add [Algebra ℚ A] (i : A) (F G : LaurentSeries (A⟦X⟧)) :
    symmSecondDiff i (F + G) = symmSecondDiff i F + symmSecondDiff i G := by
  simp only [symmSecondDiff_def, map_add]
  ring

/-- Non-vacuity witness: over any nontrivial `ℚ`-algebra `A`, `conifoldPotential A ≠ 0`. -/
theorem conifoldPotential_ne_zero [Algebra ℚ A] [Nontrivial A] :
    conifoldPotential A ≠ 0 := by
  intro h
  have h0 := congrArg (fun F : LaurentSeries (A⟦X⟧) ↦ PowerSeries.coeff 1 (F.coeff (-2))) h
  have hval : PowerSeries.coeff 1 ((conifoldPotential A).coeff (-2)) = 1 := by
    rw [show (-2 : ℤ) = 2 * ((0 : ℕ) : ℤ) - 2 by norm_num,
      coeff_two_mul_sub_two_conifoldPotential]
    simp
  rw [hval, HahnSeries.coeff_zero, map_zero] at h0
  exact one_ne_zero h0

end OperatorsAndWitness

end Papers.arxiv_2011_12759
