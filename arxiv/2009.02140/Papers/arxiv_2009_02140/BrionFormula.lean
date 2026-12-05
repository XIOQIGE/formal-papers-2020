module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Curran, Leo Goldmakher,
   "Khovanskii's theorem and effective results on sumset structure", arXiv:2009.02140
   (Discrete Analysis 2021:27, DOI 10.19086/da.28814), https://arxiv.org/abs/2009.02140.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2009_02140.VirtualGenerators

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A Brion-Type Formula for One-Dimensional Sumsets

Formalization of rational generating functions of finite integer sets, Laurent expansions of
tangent cones, the bivariate cone generating series and extraneous-point rational decomposition,
the one-dimensional Brion-type formula for iterated sumsets $hA \subseteq \mathbb{Z}$, and the
worked example $A = \{0, 2, 5\}$ from `arXiv:2009.02140` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.ratFuncInvSubst`, `Papers.arxiv_2009_02140.finsetRatFunc`,
  `Papers.arxiv_2009_02140.posLaurentSeries`, `Papers.arxiv_2009_02140.negLaurentSeries`:
  involution $x \mapsto x^{-1}$, generating functions $\sigma_S(x)$, and Laurent series.
- `Papers.arxiv_2009_02140.bivariateConeSeries`, `Papers.arxiv_2009_02140.extraneousPoly`,
  `Papers.arxiv_2009_02140.bivariateConeSeries_eq_poly_add_sum_virtualGenerator`: bivariate
  cone series $\mathcal{C}_A(x, t)$ and its virtual-generator rational decomposition.
- `Papers.arxiv_2009_02140.tangentConeZeroRatFunc`,
  `Papers.arxiv_2009_02140.tangentConeMaxRatFunc`,
  `Papers.arxiv_2009_02140.sumset_brion_formula`: Brion-type formula for $h \ge 2b - 4$.
- `Papers.arxiv_2009_02140.tangentConeZeroRatFunc_zero_two_five`,
  `Papers.arxiv_2009_02140.tangentConeMaxRatFunc_zero_two_five`,
  `Papers.arxiv_2009_02140.finsetRatFunc_nsmul_zero_two_five`: closed forms on $\{0, 2, 5\}$.

## Source correspondence

- Eqs. (13)–(14): `finsetRatFunc`, `posLaurentSeries`, `negLaurentSeries`,
  `coe_finsetRatFunc_eq_posLaurentSeries`, `coe_invSubst_finsetRatFunc_eq_negLaurentSeries`.
- Eqs. (17) and (19): `bivariateConeSeries`, `coeff_bivariateConeSeries`, `extraneousPoly`,
  `bivariateConeSeries_eq_poly_add_sum_virtualGenerator`.
- Theorem 5.1 and Eq. (15): `tangentConeZeroRatFunc`, `tangentConeMaxRatFunc`,
  `sumset_brion_formula`, and $\{0, 2, 5\}$ worked-example identities.

## Formalization notes

See `VirtualGenerators.lean` and `README.md` (`## Formalization Notes`) for the reflection-sign
convention in Proposition 5.5.
-/

public section
noncomputable section
open scoped Finset Pointwise Polynomial LaurentSeries RatFunc

namespace Papers.arxiv_2009_02140

/-! ### Involution $x \mapsto x^{-1}$ on $\mathbb{Q}(x)$ -/

private def ratFuncXInvEvalHom : ℚ[X] →+* RatFunc ℚ :=
  Polynomial.eval₂RingHom RatFunc.C (RatFunc.X⁻¹ : RatFunc ℚ)
private lemma ratFuncXInvEvalHom_injective : Function.Injective ratFuncXInvEvalHom := by
  rw [injective_iff_map_eq_zero]; intro p hp
  let _ : Invertible (RatFunc.X⁻¹ : RatFunc ℚ) :=
    ⟨RatFunc.X, mul_inv_cancel₀ RatFunc.X_ne_zero, inv_mul_cancel₀ RatFunc.X_ne_zero⟩
  have hrev := (Polynomial.eval₂_reverse_eq_zero_iff RatFunc.C (RatFunc.X⁻¹ : RatFunc ℚ) p).mpr hp
  have hrev' : algebraMap ℚ[X] (RatFunc ℚ) p.reverse = 0 := by
    rw [← hrev]; induction p.reverse using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.reverse_eq_zero.mp
    ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp hrev')
private def ratFuncInvRingHom : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom ratFuncXInvEvalHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ ratFuncXInvEvalHom_injective)
private lemma ratFuncInvRingHom_X : ratFuncInvRingHom RatFunc.X = RatFunc.X⁻¹ := by
  simp [ratFuncInvRingHom, ratFuncXInvEvalHom]
private lemma ratFuncInvRingHom_involutive (f : RatFunc ℚ) :
    ratFuncInvRingHom (ratFuncInvRingHom f) = f := by
  have hpoly : (ratFuncInvRingHom.comp ratFuncInvRingHom).comp (algebraMap ℚ[X] (RatFunc ℚ)) =
      algebraMap ℚ[X] (RatFunc ℚ) := by
    apply Polynomial.ringHom_ext'
    · ext q; simp [ratFuncInvRingHom, ratFuncXInvEvalHom]
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, ratFuncInvRingHom_X, map_inv₀, inv_inv]
  induction f using RatFunc.induction_on with
  | f p q _ =>
    have hp := RingHom.congr_fun hpoly p; have hq := RingHom.congr_fun hpoly q
    simp only [RingHom.comp_apply] at hp hq; rw [map_div₀, map_div₀, hp, hq]

/-- The $\mathbb{Q}$-algebra involution of $\mathbb{Q}(x)$ substituting $x \mapsto x^{-1}$. -/
def ratFuncInvSubst : RatFunc ℚ ≃ₐ[ℚ] RatFunc ℚ where
  toFun := ratFuncInvRingHom
  invFun := ratFuncInvRingHom
  left_inv := ratFuncInvRingHom_involutive
  right_inv := ratFuncInvRingHom_involutive
  map_mul' := ratFuncInvRingHom.map_mul'
  map_add' := ratFuncInvRingHom.map_add'
  commutes' _ := by simp

@[simp, grind =] theorem ratFuncInvSubst_X : ratFuncInvSubst RatFunc.X = RatFunc.X⁻¹ :=
  ratFuncInvRingHom_X
@[simp, grind =] theorem ratFuncInvSubst_involutive (f : RatFunc ℚ) :
    ratFuncInvSubst (ratFuncInvSubst f) = f := ratFuncInvRingHom_involutive f
@[simp, grind =] theorem ratFuncInvSubst_symm : ratFuncInvSubst.symm = ratFuncInvSubst := by
  ext f; exact ratFuncInvSubst.injective (by simp)

/-- Substituting $x \mapsto x^{-1}$ in $\mathbb{Q}(x)$ sends $x^n$ to $x^{-n}$ for every
$n \in \mathbb{Z}$. -/
@[grind =] theorem ratFuncInvSubst_zpow (n : ℤ) :
    ratFuncInvSubst ((RatFunc.X : RatFunc ℚ) ^ n) = (RatFunc.X : RatFunc ℚ) ^ (-n) := by
  rw [map_zpow₀, ratFuncInvSubst_X, inv_zpow, ← zpow_neg]

/-! ### Generating Functions, Formal Laurent Series, and Reflected Tangent Cones -/

/-- The rational generating function $\sigma_S(x) = \sum_{a \in S} x^a \in \mathbb{Q}(x)$ of a
finite set of integers $S \subseteq \mathbb{Z}$. -/
def finsetRatFunc (S : Finset ℤ) : RatFunc ℚ := ∑ a ∈ S, (RatFunc.X : RatFunc ℚ) ^ a

theorem finsetRatFunc_def (S : Finset ℤ) :
    finsetRatFunc S = ∑ a ∈ S, (RatFunc.X : RatFunc ℚ) ^ a := by rfl
@[simp, grind =] theorem finsetRatFunc_empty : finsetRatFunc ∅ = 0 := by simp [finsetRatFunc]
@[simp, grind =] theorem finsetRatFunc_singleton (a : ℤ) :
    finsetRatFunc {a} = (RatFunc.X : RatFunc ℚ) ^ a := by simp [finsetRatFunc]

/-- Generating function of `insert a S` when `a ∉ S`. -/
theorem finsetRatFunc_insert {a : ℤ} {S : Finset ℤ} (ha : a ∉ S) :
    finsetRatFunc (insert a S) = (RatFunc.X : RatFunc ℚ) ^ a + finsetRatFunc S := by
  simp [finsetRatFunc, Finset.sum_insert ha]

/-- Additivity of `finsetRatFunc` across disjoint finite sets. -/
theorem finsetRatFunc_union_disjoint {S T : Finset ℤ} (h : Disjoint S T) :
    finsetRatFunc (S ∪ T) = finsetRatFunc S + finsetRatFunc T := by
  simp [finsetRatFunc, Finset.sum_union h]

@[simp, grind =] theorem ratFuncInvSubst_finsetRatFunc (S : Finset ℤ) :
    ratFuncInvSubst (finsetRatFunc S) = finsetRatFunc (-S) := by
  classical
  simp only [finsetRatFunc, map_sum, ratFuncInvSubst_zpow]
  rw [← Finset.image_neg_eq_neg, Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]

/-- The formal Laurent series $\sum_{a \in S} x^a \in \mathbb{Q}(\!(x)\!)$ associated to a
bounded-below subset $S \subseteq \mathbb{Z}$. -/
def posLaurentSeries (S : Set ℤ) (hS : BddBelow S) : LaurentSeries ℚ :=
  HahnSeries.ofSuppBddBelow (fun a : ℤ ↦ by classical exact if a ∈ S then (1 : ℚ) else 0) <| by
    refine hS.mono fun a ha ↦ ?_; classical by_contra hnot; simp [hnot] at ha

@[simp, grind =] theorem coeff_posLaurentSeries (S : Set ℤ) (hS : BddBelow S) (a : ℤ) :
    (posLaurentSeries S hS).coeff a = by classical exact if a ∈ S then 1 else 0 := by rfl

/-- The formal Laurent series in $y = x^{-1}$ associated to a bounded-above subset
$S \subseteq \mathbb{Z}$, whose coefficient at $m \in \mathbb{Z}$ is $1$ if $-m \in S$ and $0$
otherwise. -/
def negLaurentSeries (S : Set ℤ) (hS : BddAbove S) : LaurentSeries ℚ :=
  posLaurentSeries (-S) hS.neg

theorem negLaurentSeries_def (S : Set ℤ) (hS : BddAbove S) :
    negLaurentSeries S hS = posLaurentSeries (-S) hS.neg := by rfl
@[simp, grind =] theorem coeff_negLaurentSeries (S : Set ℤ) (hS : BddAbove S) (m : ℤ) :
    (negLaurentSeries S hS).coeff m = by classical exact if -m ∈ S then 1 else 0 := by
  classical simp only [negLaurentSeries, coeff_posLaurentSeries, Set.mem_neg]

private lemma coe_ratFunc_zpow (n : ℤ) :
    (((RatFunc.X : RatFunc ℚ) ^ n : RatFunc ℚ) : LaurentSeries ℚ) =
      HahnSeries.single n (1 : ℚ) := by
  change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) ((RatFunc.X : RatFunc ℚ) ^ n) = _
  rw [map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow]

/-- For any finite set $S \subseteq \mathbb{Z}$, the Laurent expansion of $\sigma_S(x)$ in $x$
coincides with `posLaurentSeries S`. -/
theorem coe_finsetRatFunc_eq_posLaurentSeries (S : Finset ℤ) :
    ((finsetRatFunc S : RatFunc ℚ) : LaurentSeries ℚ) =
      posLaurentSeries (S : Set ℤ) S.bddBelow := by
  classical
  ext a; change (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (finsetRatFunc S)).coeff a = _
  simp only [finsetRatFunc, map_sum, coeff_posLaurentSeries, Finset.mem_coe]
  rw [show (∑ x ∈ S, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) ((RatFunc.X : RatFunc ℚ) ^ x)) =
    ∑ x ∈ S, HahnSeries.single x (1 : ℚ) from Finset.sum_congr rfl fun x _ ↦ coe_ratFunc_zpow x,
    HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]; convert Finset.sum_ite_eq S a (fun _ ↦ (1 : ℚ))

/-- For any finite set $S \subseteq \mathbb{Z}$, the Laurent expansion of $\sigma_S(x^{-1})$
coincides with `negLaurentSeries S`. -/
theorem coe_invSubst_finsetRatFunc_eq_negLaurentSeries (S : Finset ℤ) :
    ((ratFuncInvSubst (finsetRatFunc S) : RatFunc ℚ) : LaurentSeries ℚ) =
      negLaurentSeries (S : Set ℤ) S.bddAbove := by
  rw [ratFuncInvSubst_finsetRatFunc, coe_finsetRatFunc_eq_posLaurentSeries]; ext m; simp

private lemma neg_nsmul_finset (h : ℕ) (S : Finset ℤ) : -(h • S) = h • (-S) := by
  induction h with
  | zero => simp
  | succ h ih => rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul, neg_add_rev, ih, add_comm]

/-- Negating the tangent cone $T_b(A)$ yields the zero tangent cone $T_0(b - A)$. -/
theorem neg_tangentConeInt_eq_tangentConeInt_zero_sub {A : Finset ℤ} (b : ℤ) :
    -tangentConeInt A b = tangentConeInt (A.image (b - ·)) 0 := by
  ext x; rw [Set.mem_neg, mem_tangentConeInt_iff, mem_tangentConeInt_zero_iff]
  have himg : -(A.image (· - b)) = A.image (b - ·) := by
    ext y; rw [← Finset.image_neg_eq_neg]; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩,
      by rintro ⟨a, ha, rfl⟩; exact ⟨a - b, ⟨a, ha, rfl⟩, by ring⟩⟩
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨h, ?_⟩⟩
  · rw [← himg, ← neg_nsmul_finset, ← Finset.image_neg_eq_neg]
    exact Finset.mem_image.mpr ⟨-x, hh, neg_neg x⟩
  · rw [← himg, ← neg_nsmul_finset, ← Finset.image_neg_eq_neg] at hh
    rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩; simpa using hy

/-- If every element of $A$ is at most $b$, then the tangent cone $T_b(A)$ is bounded above. -/
theorem bddAbove_tangentConeInt_max {A : Finset ℤ} {b : ℤ} (hmax : ∀ a ∈ A, a ≤ b) :
    BddAbove (tangentConeInt A b) := by
  rw [← bddBelow_neg, neg_tangentConeInt_eq_tangentConeInt_zero_sub]
  refine bddBelow_tangentConeInt_zero fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; linarith [hmax a ha]

/-! ### Bivariate Cone Generating Series and Virtual-Generator Rational Decomposition -/

/-- The bivariate generating series $\mathcal{C}_A(x, t) = \sum_{h \ge 0} \sigma_{hA}(x) t^h \in
\mathbb{Q}(x)\llbracket t \rrbracket$ of the lifted sumset cone $\mathcal{C}_A$. -/
def bivariateConeSeries (A : Finset ℤ) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun h ↦ finsetRatFunc (h • A)

/-- The $t^h$-coefficient of $\mathcal{C}_A(x, t)$ is the rational generating function
$\sigma_{hA}(x)$ of the $h$-fold sumset $hA$. -/
@[simp, grind =] theorem coeff_bivariateConeSeries (A : Finset ℤ) (h : ℕ) :
    PowerSeries.coeff h (bivariateConeSeries A) = finsetRatFunc (h • A) :=
  PowerSeries.coeff_mk h _

/-- The $(x^n t^h)$-coefficient of $\mathcal{C}_A(x, t)$ detects membership $(n, h) \in
\mathcal{C}_A$. -/
theorem coeff_laurent_coeff_bivariateConeSeries (A : Finset ℤ) (h : ℕ) (n : ℤ) :
    ((PowerSeries.coeff h (bivariateConeSeries A) : RatFunc ℚ) : LaurentSeries ℚ).coeff n =
      by classical exact if (n, (h : ℤ)) ∈ coneInt A then 1 else 0 := by
  classical
  rw [coeff_bivariateConeSeries, coe_finsetRatFunc_eq_posLaurentSeries, coeff_posLaurentSeries]
  have hiff : n ∈ ((h • A : Finset ℤ) : Set ℤ) ↔ (n, (h : ℤ)) ∈ coneInt A := by
    rw [Finset.mem_coe, mem_coneInt_iff]
    exact ⟨fun hn ↦ ⟨h, rfl, hn⟩, fun ⟨h', hh', hn⟩ ↦ Nat.cast_inj.mp hh'.symm ▸ hn⟩
  by_cases hn : n ∈ ((h • A : Finset ℤ) : Set ℤ)
  · have hn' := hiff.mp hn; simp only [hn, hn', ↓reduceIte]
  · have hn' := mt hiff.mpr hn; simp only [hn, hn', ↓reduceIte]

/-- The bivariate extraneous-point correction polynomial
$Q(x, t) = -\sum_{a = 0}^{b - 1} \sum_{(n, h) \in E_a} x^n t^h \in (\mathbb{Q}[x])[t]$. -/
def extraneousPoly (A : Finset ℤ) (b : ℤ) : Polynomial ℚ[X] := by
  classical
  exact -∑ a ∈ Finset.Ico (0 : ℤ) b,
    if hfin : (extraneousSet A b a).Finite then
      ∑ p ∈ hfin.toFinset, Polynomial.monomial p.2.toNat ((Polynomial.X : ℚ[X]) ^ p.1.toNat)
    else 0

private lemma nonneg_of_mem_extraneousSet {A : Finset ℤ} {b a : ℤ} (hb : 0 < b)
    {p : ℤ × ℤ} (hp : p ∈ extraneousSet A b a) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rw [extraneousSet_def, Set.mem_sdiff, mem_vadd_vertexConeInt_iff hb] at hp
  rcases hp.1 with ⟨⟨n, hn⟩, hle1, hle2⟩; dsimp at hn hle1 hle2
  have hg1 : (0 : ℤ) ≤ (virtualGenerator A b a).1 := Nat.cast_nonneg _
  have hg2 : (0 : ℤ) ≤ (virtualGenerator A b a).2 := Nat.cast_nonneg _
  exact ⟨by linarith, by nlinarith⟩
private lemma one_sub_X_mul_one_sub_C_X_mul_series {R : Type*} [CommRing R] (c r : R) (h₀ : ℕ) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C r * PowerSeries.X) *
      PowerSeries.mk (fun h ↦
        if h₀ ≤ h then ∑ n ∈ Finset.range (h - h₀ + 1), c * r ^ n else 0) =
      PowerSeries.C c * PowerSeries.X ^ h₀ := by
  let U : PowerSeries R := PowerSeries.mk fun h ↦ if h₀ ≤ h then c else 0
  let W : PowerSeries R := PowerSeries.mk fun h ↦
    if h₀ ≤ h then ∑ n ∈ Finset.range (h - h₀ + 1), c * r ^ n else 0
  have h1 : (1 - PowerSeries.C r * PowerSeries.X) * W = U := by
    ext h; rw [sub_mul, one_mul, mul_assoc, map_sub, ← PowerSeries.smul_eq_C_mul,
      PowerSeries.coeff_smul, smul_eq_mul]
    cases h with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
      by_cases hh : h₀ ≤ 0
      · simp [show h₀ = 0 by omega]
      · simp [hh]
    | succ h =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
      by_cases hh : h₀ ≤ h
      · have hh1 : h₀ ≤ h + 1 := Nat.le_succ_of_le hh
        simp only [hh, hh1, ↓reduceIte, show h + 1 - h₀ = (h - h₀) + 1 by omega]
        rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum,
          show ∑ k ∈ Finset.range (h - h₀ + 1), c * r ^ (k + 1) =
            ∑ k ∈ Finset.range (h - h₀ + 1), r * (c * r ^ k) from
            Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
      · by_cases heq : h₀ = h + 1
        · subst heq; simp [hh]
        · simp [hh, show ¬ (h₀ ≤ h + 1) by omega]
  have h2 : (1 - PowerSeries.X) * U = PowerSeries.C c * PowerSeries.X ^ h₀ := by
    ext h; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul_X_pow]
    cases h with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_mk]
      by_cases hh : 0 = h₀
      · subst hh; simp
      · simp [hh, show ¬ (h₀ ≤ 0) by omega]
    | succ h =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      by_cases heq : h + 1 = h₀
      · subst heq; simp
      · by_cases hh : h₀ ≤ h
        · simp [heq, hh, Nat.le_succ_of_le hh]
        · simp [heq, hh, show ¬ (h₀ ≤ h + 1) by omega]
  change (1 - PowerSeries.X) * (1 - PowerSeries.C r * PowerSeries.X) * W = _
  rw [mul_assoc, h1, h2]
private lemma mem_vadd_slice_iff {b : ℤ} (hb : 0 < b) (gh : ℕ × ℕ) (h : ℕ) (x : ℤ) :
    (x ∈ (if gh.2 ≤ h then
        (Finset.range (h - gh.2 + 1)).image (fun n : ℕ ↦ (gh.1 : ℤ) + (n : ℤ) * b)
      else ∅)) ↔
      (x, (h : ℤ)) ∈ ((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b := by
  rw [mem_vadd_vertexConeInt_iff hb]
  by_cases hle : gh.2 ≤ h
  · simp only [hle, ↓reduceIte, Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨n, hn, rfl⟩
      have hn_le : (n : ℤ) ≤ (h : ℤ) - (gh.2 : ℤ) := by omega
      exact ⟨⟨n, by ring⟩, by nlinarith, by nlinarith⟩
    · rintro ⟨⟨n, hn⟩, hle1, hle2⟩
      have hn0 : 0 ≤ n := by nlinarith
      have hn_le : n ≤ (h : ℤ) - (gh.2 : ℤ) := by nlinarith
      exact ⟨n.toNat, by omega, by rw [Int.toNat_of_nonneg hn0]; linarith⟩
  · simp only [hle, ↓reduceIte, Finset.notMem_empty, false_iff]
    rintro ⟨_, hle1, hle2⟩; have hlt : (h : ℤ) - (gh.2 : ℤ) ≤ -1 := by omega
    nlinarith

/-- Bivariate generating-series decomposition of $\mathcal{C}_A(x, t)$ via virtual generators:
for $\min A = 0$, $\max A = b$, and $\gcd A = 1$, the correction polynomial
$Q = \mathrm{extraneousPoly}\ A\ b \in (\mathbb{Q}[x])[t]$ vanishes when $b \le 2$, has
$t$-degree at most $2b - 5$ when $b \ge 3$, and satisfies
$$\mathcal{C}_A(x, t) = Q(x, t) + \frac{1}{(1 - t)(1 - x^b t)}
\sum_{a = 0}^{b - 1} x^{g_a} t^{h_a}$$
in $\mathbb{Q}(x)\llbracket t \rrbracket$. -/
theorem bivariateConeSeries_eq_poly_add_sum_virtualGenerator {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    (b ≤ 2 → extraneousPoly A b = 0) ∧
      (3 ≤ b → ((extraneousPoly A b).natDegree : ℤ) ≤ 2 * b - 5) ∧
      (1 - PowerSeries.X) *
          (1 - PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ b) * PowerSeries.X) *
          bivariateConeSeries A =
        (1 - PowerSeries.X) *
          (1 - PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ b) * PowerSeries.X) *
          ((extraneousPoly A b).map (algebraMap ℚ[X] (RatFunc ℚ)) :
            PowerSeries (RatFunc ℚ)) +
          ∑ a ∈ Finset.Ico (0 : ℤ) b,
            PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((virtualGenerator A b a).1 : ℤ)) *
              PowerSeries.X ^ (virtualGenerator A b a).2 ∧
      bivariateConeSeries A =
        ((extraneousPoly A b).map (algebraMap ℚ[X] (RatFunc ℚ)) : PowerSeries (RatFunc ℚ)) +
          ((1 - PowerSeries.X) *
            (1 - PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ b) * PowerSeries.X))⁻¹ *
            ∑ a ∈ Finset.Ico (0 : ℤ) b,
              PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((virtualGenerator A b a).1 : ℤ)) *
                PowerSeries.X ^ (virtualGenerator A b a).2 := by
  classical
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  have hQ_zero : b ≤ 2 → extraneousPoly A b = 0 := fun hb2 ↦ by
    unfold extraneousPoly; rw [neg_eq_zero]; refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha; split_ifs with hfin
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpE : p ∈ extraneousSet A b a := hfin.mem_toFinset.mp hp
      have hp_nn := (nonneg_of_mem_extraneousSet hb_pos hpE).2
      have hp_ub := height_le_two_mul_sub_five_of_mem_extraneousSet hmin hmax hgcd ha.1 ha.2 hpE
      omega
    · rfl
  have hQ_deg : 3 ≤ b → ((extraneousPoly A b).natDegree : ℤ) ≤ 2 * b - 5 := fun hb3 ↦ by
    have hd_nn : 0 ≤ 2 * b - 5 := by omega
    have hle_nat : (extraneousPoly A b).natDegree ≤ (2 * b - 5).toNat := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro N hN; unfold extraneousPoly
      rw [Polynomial.coeff_neg, neg_eq_zero, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [Finset.mem_Ico] at ha; split_ifs with hfin
      · rw [Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hpE : p ∈ extraneousSet A b a := hfin.mem_toFinset.mp hp
        have hp_nn := (nonneg_of_mem_extraneousSet hb_pos hpE).2
        have hp_ub :=
          height_le_two_mul_sub_five_of_mem_extraneousSet hmin hmax hgcd ha.1 ha.2 hpE
        rw [Polynomial.coeff_monomial]; simp [show p.2.toNat ≠ N by omega]
      · simp
    have hcast : ((extraneousPoly A b).natDegree : ℤ) ≤ ((2 * b - 5).toNat : ℤ) :=
      Nat.cast_le.mpr hle_nat
    rwa [Int.toNat_of_nonneg hd_nn] at hcast
  let Q_ps : PowerSeries (RatFunc ℚ) :=
    ((extraneousPoly A b).map (algebraMap ℚ[X] (RatFunc ℚ)) : PowerSeries (RatFunc ℚ))
  let W_series : ℤ → PowerSeries (RatFunc ℚ) := fun a ↦
    let gh := virtualGenerator A b a
    PowerSeries.mk fun h ↦
      if gh.2 ≤ h then
        ∑ n ∈ Finset.range (h - gh.2 + 1),
          (RatFunc.X : RatFunc ℚ) ^ (gh.1 : ℤ) * ((RatFunc.X : RatFunc ℚ) ^ b) ^ n
      else 0
  have hdiff : bivariateConeSeries A - Q_ps = ∑ a ∈ Finset.Ico (0 : ℤ) b, W_series a := by
    ext h; rw [map_sub, coeff_bivariateConeSeries, map_sum]
    have hQ_coeff : -PowerSeries.coeff h Q_ps =
        ∑ a ∈ Finset.Ico (0 : ℤ) b,
          if hfin : (extraneousSet A b a).Finite then
            ∑ p ∈ hfin.toFinset with p.2 = (h : ℤ), (RatFunc.X : RatFunc ℚ) ^ p.1
          else 0 := by
      dsimp [Q_ps]
      rw [Polynomial.coeff_coe, Polynomial.coeff_map, extraneousPoly, Polynomial.coeff_neg,
        map_neg, neg_neg, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with hfin
      · rw [Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_nn := nonneg_of_mem_extraneousSet hb_pos (hfin.mem_toFinset.mp hp)
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          apply_ite (algebraMap ℚ[X] (RatFunc ℚ)), map_zero, map_pow, RatFunc.algebraMap_X,
          ← zpow_natCast, Int.toNat_of_nonneg hp_nn.1]
        simp [show (p.2.toNat = h) ↔ (p.2 = (h : ℤ)) by omega]
      · simp
    have hpart : finsetRatFunc (h • A) =
        ∑ a ∈ Finset.Ico (0 : ℤ) b, finsetRatFunc ((h • A).filter fun x ↦ x % b = a) := by
      simp only [finsetRatFunc]; symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun x _ ↦ Finset.mem_Ico.mpr ⟨Int.emod_nonneg x hb_pos.ne', Int.emod_lt_of_pos x hb_pos⟩)
        _
    rw [sub_eq_add_neg, hQ_coeff, hpart, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    have hfin : (extraneousSet A b a).Finite := finite_extraneousSet hmin hmax hgcd ha.1 ha.2
    simp only [hfin, ↓reduceDIte]
    let gh := virtualGenerator A b a
    have hvg_sub := ((isVirtualGenerator_def A b a gh).mp
      (isVirtualGenerator_virtualGenerator hmin hmax hgcd ha.1 ha.2)).1
    have hdvd_gh : b ∣ ((gh.1 : ℤ) - a) := dvd_virtualGenerator_fst_sub hmin hmax hgcd ha.1 ha.2
    let V : Finset ℤ := if gh.2 ≤ h then
      (Finset.range (h - gh.2 + 1)).image (fun n : ℕ ↦ (gh.1 : ℤ) + (n : ℤ) * b) else ∅
    have hV_mem (x : ℤ) : x ∈ V ↔ (x, (h : ℤ)) ∈ ((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b :=
      mem_vadd_slice_iff hb_pos gh h x
    have hV_mod {x : ℤ} (hxV : x ∈ V) : x % b = a := by
      rcases ((mem_vadd_vertexConeInt_iff hb_pos).mp ((hV_mem x).mp hxV)).1 with ⟨k₁, hk₁⟩
      rcases hdvd_gh with ⟨k₂, hk₂⟩; dsimp at hk₁
      rw [show x = a + (k₁ + k₂) * b by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt ha.1 ha.2]
    have hfilt1 : V.filter (· ∈ h • A) = (h • A).filter (fun x ↦ x % b = a) := by
      ext x; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hxV, hxA⟩ ↦ ⟨hxA, hV_mod hxV⟩, fun ⟨hxA, hxmod⟩ ↦ ⟨?_, hxA⟩⟩
      exact (hV_mem x).mpr (hvg_sub (mem_residueClassInt_iff.mpr
        ⟨mem_coneInt_iff.mpr ⟨h, rfl, hxA⟩, ⟨x / b, by
          have := Int.emod_add_mul_ediv x b; linarith⟩⟩))
    have himg2 : (V.filter (· ∉ h • A)).image (fun x : ℤ ↦ (x, (h : ℤ))) =
        hfin.toFinset.filter (fun p ↦ p.2 = (h : ℤ)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, extraneousSet_def,
        Set.mem_sdiff, Prod.mk.injEq]
      constructor
      · rintro ⟨z, ⟨hzV, hzA⟩, rfl, rfl⟩
        refine ⟨⟨(hV_mem z).mp hzV, fun hres ↦ hzA ?_⟩, rfl⟩
        rcases mem_coneInt_iff.mp (mem_residueClassInt_iff.mp hres).1 with ⟨h', hh', hh'A⟩
        exact Nat.cast_inj.mp hh'.symm ▸ hh'A
      · rintro ⟨⟨hxvadd, hxnot⟩, rfl⟩
        have hxV : x ∈ V := (hV_mem x).mpr hxvadd
        refine ⟨x, ⟨hxV, fun hxA ↦ hxnot ?_⟩, rfl, rfl⟩
        exact mem_residueClassInt_iff.mpr ⟨mem_coneInt_iff.mpr ⟨h, rfl, hxA⟩,
          ⟨x / b, by have := Int.emod_add_mul_ediv x b; have := hV_mod hxV; linarith⟩⟩
    have hsum_ext : (∑ p ∈ hfin.toFinset with p.2 = (h : ℤ), (RatFunc.X : RatFunc ℚ) ^ p.1) =
        ∑ x ∈ V.filter (· ∉ h • A), (RatFunc.X : RatFunc ℚ) ^ x := by
      rw [← himg2, Finset.sum_image (fun x₁ _ x₂ _ heq ↦ (Prod.mk.inj heq).1)]
    rw [finsetRatFunc, ← hfilt1, hsum_ext, Finset.sum_filter_add_sum_filter_not]
    change (∑ x ∈ (if gh.2 ≤ h then
        (Finset.range (h - gh.2 + 1)).image (fun n : ℕ ↦ (gh.1 : ℤ) + (n : ℤ) * b) else ∅),
        (RatFunc.X : RatFunc ℚ) ^ x) =
      PowerSeries.coeff h (PowerSeries.mk fun m ↦
        if gh.2 ≤ m then ∑ n ∈ Finset.range (m - gh.2 + 1),
          (RatFunc.X : RatFunc ℚ) ^ (gh.1 : ℤ) * ((RatFunc.X : RatFunc ℚ) ^ b) ^ n else 0)
    rw [PowerSeries.coeff_mk]
    by_cases hle : gh.2 ≤ h
    · simp only [hle, ↓reduceIte]
      rw [Finset.sum_image (fun n₁ _ n₂ _ heq ↦ Nat.cast_inj.mp
        (mul_right_cancel₀ hb_pos.ne' (by linarith)))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ b), ← zpow_mul, mul_comm b (n : ℤ),
        ← zpow_add₀ RatFunc.X_ne_zero]
    · simp [hle]
  let D : PowerSeries (RatFunc ℚ) :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ b) * PowerSeries.X)
  let S : PowerSeries (RatFunc ℚ) := ∑ a ∈ Finset.Ico (0 : ℤ) b,
    PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((virtualGenerator A b a).1 : ℤ)) *
      PowerSeries.X ^ (virtualGenerator A b a).2
  have hmul_eq : D * bivariateConeSeries A = D * Q_ps + S := by
    have hsub_mul : D * (bivariateConeSeries A - Q_ps) = S := by
      rw [hdiff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ one_sub_X_mul_one_sub_C_X_mul_series _ _ _
    rw [mul_sub] at hsub_mul; linear_combination hsub_mul
  have hD_ne : PowerSeries.constantCoeff D ≠ 0 := by dsimp [D]; simp
  have hinv : D⁻¹ * D = 1 := by rw [mul_comm, PowerSeries.mul_inv_cancel D hD_ne]
  have hsolved : bivariateConeSeries A = Q_ps + D⁻¹ * S := by
    calc bivariateConeSeries A
        = D⁻¹ * (D * bivariateConeSeries A) := by rw [← mul_assoc, hinv, one_mul]
      _ = D⁻¹ * (D * Q_ps + S) := by rw [hmul_eq]
      _ = Q_ps + D⁻¹ * S := by rw [mul_add, ← mul_assoc, hinv, one_mul]
  exact ⟨hQ_zero, hQ_deg, hmul_eq, hsolved⟩

/-! ### Rational Generating Functions of Tangent Cones and Brion-Type Formula -/

/-- The rational function
$\sigma_0(x) = \sum_{a = 0}^{b - 1} \frac{x^{g_a}}{1 - x^b} \in \mathbb{Q}(x)$
representing the generating series of the tangent cone $T_0(A)$. -/
def tangentConeZeroRatFunc (A : Finset ℤ) (b : ℤ) : RatFunc ℚ :=
  ∑ a ∈ Finset.Ico (0 : ℤ) b,
    (RatFunc.X : RatFunc ℚ) ^ ((virtualGenerator A b a).1 : ℤ) /
      (1 - (RatFunc.X : RatFunc ℚ) ^ b)

/-- The rational function $\sigma_b(x) = \sigma'_0(x^{-1}) \in \mathbb{Q}(x)$ representing the
generating series of the tangent cone $T_b(A)$, where $\sigma'_0$ is the zero-tangent-cone
rational function of $b - A$. -/
def tangentConeMaxRatFunc (A : Finset ℤ) (b : ℤ) : RatFunc ℚ :=
  ratFuncInvSubst (tangentConeZeroRatFunc (A.image (b - ·)) b)

private lemma one_sub_single_pos_mul_geom {b : ℤ} (hb : 0 < b) (g : ℤ) :
    ((1 : LaurentSeries ℚ) - HahnSeries.single b 1) *
      posLaurentSeries {x : ℤ | ∃ n : ℕ, x = g + b * (n : ℤ)}
        ⟨g, by rintro x ⟨n, rfl⟩; nlinarith⟩ = HahnSeries.single g 1 := by
  classical
  let S : Set ℤ := {x : ℤ | ∃ n : ℕ, x = g + b * (n : ℤ)}
  have hbdd : BddBelow S := ⟨g, by rintro x ⟨n, rfl⟩; nlinarith⟩
  change (1 - HahnSeries.single b 1) * posLaurentSeries S hbdd = HahnSeries.single g 1
  rw [sub_mul, one_mul]; ext k
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_single,
    coeff_posLaurentSeries, coeff_posLaurentSeries]
  by_cases h1 : k ∈ S
  · rcases h1 with ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp [show g ∈ S from ⟨0, by simp⟩, show g - b ∉ S by rintro ⟨m, _⟩; nlinarith]
    · have hin2 : g + b * (n : ℤ) - b ∈ S :=
        ⟨n - 1, by push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hn)]; ring⟩
      have hne : g + b * (n : ℤ) ≠ g := by have : (1 : ℤ) ≤ (n : ℤ) := by omega
                                           nlinarith
      simp [show g + b * (n : ℤ) ∈ S from ⟨n, rfl⟩, hin2, hne]
  · simp [h1, show k - b ∉ S by rintro ⟨m, _⟩; exact h1 ⟨m + 1, by push_cast; linarith⟩,
      show k ≠ g by rintro rfl; exact h1 ⟨0, by simp⟩]

/-- The Laurent expansion of `tangentConeZeroRatFunc A b` in $x$ equals the formal generating
series `posLaurentSeries (tangentConeInt A 0)`. -/
theorem coe_tangentConeZeroRatFunc_eq {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    ((tangentConeZeroRatFunc A b : RatFunc ℚ) : LaurentSeries ℚ) =
      posLaurentSeries (tangentConeInt A 0) (bddBelow_tangentConeInt_zero hmin.2) := by
  classical
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  have h1_sub_ne : (1 : LaurentSeries ℚ) - HahnSeries.single b 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h0; simp [hb_pos.ne] at hc
  have hcoe_denom :
      (((1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ b : RatFunc ℚ) : LaurentSeries ℚ) =
        (1 : LaurentSeries ℚ) - HahnSeries.single b 1 := by
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (1 - (RatFunc.X : RatFunc ℚ) ^ b) = _
    rw [map_sub, map_one, coe_ratFunc_zpow]
  let coset : ℤ → Set ℤ := fun a ↦
    {x : ℤ | ∃ n : ℕ, x = ((virtualGenerator A b a).1 : ℤ) + b * (n : ℤ)}
  have hbdd (a : ℤ) : BddBelow (coset a) :=
    ⟨((virtualGenerator A b a).1 : ℤ), by rintro x ⟨n, rfl⟩; nlinarith⟩
  have hterm : ∀ a ∈ Finset.Ico (0 : ℤ) b,
      ((((RatFunc.X : RatFunc ℚ) ^ ((virtualGenerator A b a).1 : ℤ) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ b) : RatFunc ℚ)) : LaurentSeries ℚ) =
        posLaurentSeries (coset a) (hbdd a) := fun a _ ↦ by
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) _ = _
    rw [map_div₀, coe_ratFunc_zpow,
      div_eq_iff (by rw [← hcoe_denom] at h1_sub_ne; exact h1_sub_ne)]
    change _ = _ * ((1 - (RatFunc.X : RatFunc ℚ) ^ b : RatFunc ℚ) : LaurentSeries ℚ)
    rw [hcoe_denom, mul_comm]; exact (one_sub_single_pos_mul_geom hb_pos _).symm
  change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (tangentConeZeroRatFunc A b) = _
  rw [tangentConeZeroRatFunc, map_sum, Finset.sum_congr rfl hterm]; ext k
  rw [HahnSeries.coeff_sum, coeff_posLaurentSeries]
  have hunion := tangentConeInt_zero_eq_iUnion_virtualGenerator hmin hmax hgcd
  have hdisj := pairwiseDisjoint_virtualGenerator_cosets hmin hmax hgcd
  split_ifs with hk
  · rw [hunion, Set.mem_iUnion₂] at hk; rcases hk with ⟨a₀, ha₀, hka₀⟩
    rw [Finset.sum_eq_single a₀]
    · simp [coeff_posLaurentSeries, hka₀, coset]
    · intro a₁ ha₁ hne
      have hnot : k ∉ coset a₁ :=
        Set.disjoint_left.mp
          (hdisj (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr ha₁) hne.symm) hka₀
      simp [coeff_posLaurentSeries, hnot, coset]
    · intro hnot; exact absurd ha₀ hnot
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hnot : k ∉ coset a := fun hka ↦
      hk (by rw [hunion]; exact Set.mem_iUnion₂.mpr ⟨a, ha, hka⟩)
    simp [coeff_posLaurentSeries, hnot, coset]

/-- Explicit closed form for $\sigma_b(x)$ in terms of the virtual generators $(g_a, h_a)$ of $A$:
$\sigma_b(x) = \sum_{a = 0}^{b - 1} \frac{x^{g_a - b h_a}}{1 - x^{-b}}$. -/
theorem tangentConeMaxRatFunc_eq_sum {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    tangentConeMaxRatFunc A b =
      ∑ a ∈ Finset.Ico (0 : ℤ) b,
        (RatFunc.X : RatFunc ℚ) ^
          (((virtualGenerator A b a).1 : ℤ) - b * ((virtualGenerator A b a).2 : ℤ)) /
          (1 - (RatFunc.X : RatFunc ℚ) ^ (-b)) := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  rw [tangentConeMaxRatFunc, tangentConeZeroRatFunc, map_sum]
  have h1 : ratFuncInvSubst (1 - (RatFunc.X : RatFunc ℚ) ^ b) =
      1 - (RatFunc.X : RatFunc ℚ) ^ (-b) := by rw [map_sub, map_one, ratFuncInvSubst_zpow]
  simp only [map_div₀, ratFuncInvSubst_zpow, h1]; symm
  refine Finset.sum_nbij (fun a : ℤ ↦ (b - a) % b) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg _ hb_pos.ne', Int.emod_lt_of_pos _ hb_pos⟩)
  · intro a₁ ha₁ a₂ ha₂ heq; dsimp at heq; rw [Finset.mem_coe, Finset.mem_Ico] at ha₁ ha₂
    rcases ha₁.1.eq_or_lt with rfl | h1pos <;> rcases ha₂.1.eq_or_lt with rfl | h2pos
    · rfl
    · rw [sub_zero, Int.emod_self, Int.emod_eq_of_lt (by linarith) (by linarith)] at heq; linarith
    · rw [sub_zero, Int.emod_self, Int.emod_eq_of_lt (by linarith) (by linarith)] at heq; linarith
    · rw [Int.emod_eq_of_lt (by linarith) (by linarith),
        Int.emod_eq_of_lt (by linarith) (by linarith)] at heq; linarith
  · intro r hr; rw [Finset.mem_coe, Finset.mem_Ico] at hr
    refine ⟨(b - r) % b, Finset.mem_coe.mpr (Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg _ hb_pos.ne', Int.emod_lt_of_pos _ hb_pos⟩), ?_⟩
    dsimp; rcases hr.1.eq_or_lt with rfl | hrpos
    · simp
    · have hmod : (b - r) % b = b - r := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod, show b - (b - r) = r by omega, Int.emod_eq_of_lt hr.1 hr.2]
  · intro a ha; rw [Finset.mem_Ico] at ha
    have href := (virtualGenerator_reflect hmin hmax hgcd ha.1 ha.2).2
    rw [show (((virtualGenerator A b a).1 : ℤ) - b * ((virtualGenerator A b a).2 : ℤ)) =
      -(((virtualGenerator (A.image (b - ·)) b ((b - a) % b)).1 : ℤ)) by linarith]

/-- The Laurent expansion of $\sigma'_0(x)$ (equivalently $\sigma_b(x^{-1})$) in $x$ equals the
formal generating series `negLaurentSeries (tangentConeInt A b)`. -/
theorem coe_invSubst_tangentConeMaxRatFunc_eq {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    ((ratFuncInvSubst (tangentConeMaxRatFunc A b) : RatFunc ℚ) : LaurentSeries ℚ) =
      negLaurentSeries (tangentConeInt A b) (bddAbove_tangentConeInt_max hmax.2) := by
  obtain ⟨hmin', hmax', hgcd'⟩ := reflect_standing_assumptions hmin hmax hgcd
  rw [tangentConeMaxRatFunc, ratFuncInvSubst_involutive,
    coe_tangentConeZeroRatFunc_eq hmin' hmax' hgcd']
  ext m; simp only [coeff_posLaurentSeries, coeff_negLaurentSeries]
  rw [← neg_tangentConeInt_eq_tangentConeInt_zero_sub (A := A) b, Set.mem_neg]

private lemma one_sub_ratFunc_X_zpow_ne_zero {b : ℤ} (hb : b ≠ 0) :
    (1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ b ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun f : RatFunc ℚ ↦ ((f : LaurentSeries ℚ).coeff 0)) h0
  have hcoe : (((1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ b : RatFunc ℚ) : LaurentSeries ℚ) =
      (1 : LaurentSeries ℚ) - HahnSeries.single b 1 := by
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (1 - (RatFunc.X : RatFunc ℚ) ^ b) = _
    rw [map_sub, map_one, coe_ratFunc_zpow]
  rw [hcoe] at hc; simp [hb.symm] at hc

private lemma finsetRatFunc_nsmul_eq_of_no_extraneous_at_height {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (h : ℕ)
    (hheight : ∀ a ∈ Finset.Ico (0 : ℤ) b, ((virtualGenerator A b a).2 : ℤ) ≤ (h : ℤ) + 1)
    (hextr : ∀ a ∈ Finset.Ico (0 : ℤ) b, ∀ x : ℤ, (x, (h : ℤ)) ∉ extraneousSet A b a) :
    finsetRatFunc (h • A) =
      tangentConeZeroRatFunc A b +
        (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * b) * tangentConeMaxRatFunc A b := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  rw [tangentConeZeroRatFunc, tangentConeMaxRatFunc_eq_sum hmin hmax hgcd, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hpart : finsetRatFunc (h • A) =
      ∑ a ∈ Finset.Ico (0 : ℤ) b, finsetRatFunc ((h • A).filter fun x ↦ x % b = a) := by
    simp only [finsetRatFunc]; symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun x _ ↦ Finset.mem_Ico.mpr ⟨Int.emod_nonneg x hb_pos.ne', Int.emod_lt_of_pos x hb_pos⟩) _
  rw [hpart]; refine Finset.sum_congr rfl fun a ha_mem ↦ ?_
  have ha := Finset.mem_Ico.mp ha_mem
  let gh := virtualGenerator A b a
  have hvg_sub := ((isVirtualGenerator_def A b a gh).mp
    (isVirtualGenerator_virtualGenerator hmin hmax hgcd ha.1 ha.2)).1
  have h1_sub_ne := one_sub_ratFunc_X_zpow_ne_zero hb_pos.ne'
  have h1_sub_inv_ne := one_sub_ratFunc_X_zpow_ne_zero (neg_ne_zero.mpr hb_pos.ne')
  have hX_ne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hrhs_term :
      (RatFunc.X : RatFunc ℚ) ^ (gh.1 : ℤ) / (1 - (RatFunc.X : RatFunc ℚ) ^ b) +
        (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * b) *
          ((RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) - b * (gh.2 : ℤ)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ (-b))) =
        ((RatFunc.X : RatFunc ℚ) ^ (gh.1 : ℤ) -
          (RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) + ((h : ℤ) + 1 - (gh.2 : ℤ)) * b)) /
          (1 - (RatFunc.X : RatFunc ℚ) ^ b) := by
    have hsecond :
        (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * b) *
          ((RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) - b * (gh.2 : ℤ)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ (-b))) =
        -((RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) + ((h : ℤ) + 1 - (gh.2 : ℤ)) * b) /
          (1 - (RatFunc.X : RatFunc ℚ) ^ b)) := by
      rw [mul_div_assoc', ← neg_div, div_eq_div_iff h1_sub_inv_ne h1_sub_ne]
      have hkey : (1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ b =
          -(RatFunc.X : RatFunc ℚ) ^ b * (1 - (RatFunc.X : RatFunc ℚ) ^ (-b)) := by
        rw [neg_mul, mul_sub, mul_one, ← zpow_add₀ hX_ne, add_neg_cancel, zpow_zero]; ring
      have hexp :
          (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * b) *
              (RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) - b * (gh.2 : ℤ)) *
              (RatFunc.X : RatFunc ℚ) ^ b =
            (RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) + ((h : ℤ) + 1 - (gh.2 : ℤ)) * b) := by
        rw [← zpow_add₀ hX_ne, ← zpow_add₀ hX_ne]; congr 1; ring
      rw [hkey]; linear_combination -(1 - (RatFunc.X : RatFunc ℚ) ^ (-b)) * hexp
    rw [hsecond, ← sub_eq_add_neg, div_sub_div_same]
  rw [hrhs_term]
  have hh_le : (gh.2 : ℤ) ≤ (h : ℤ) + 1 := hheight a ha_mem
  rcases (by omega : (gh.2 : ℤ) ≤ (h : ℤ) ∨ (gh.2 : ℤ) = (h : ℤ) + 1) with hgh_le_h | hgh_eq
  · let N : ℕ := h - gh.2
    have hN : (N : ℤ) = (h : ℤ) - (gh.2 : ℤ) := by omega
    have hslice : ((h • A).filter fun x ↦ x % b = a) =
        (Finset.range (N + 1)).image (fun n : ℕ ↦ (gh.1 : ℤ) + (n : ℤ) * b) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]; constructor
      · rintro ⟨hxA, hxmod⟩
        have hres : (x, (h : ℤ)) ∈ residueClassInt A b a :=
          mem_residueClassInt_iff.mpr ⟨mem_coneInt_iff.mpr ⟨h, rfl, hxA⟩,
            ⟨x / b, by have := Int.emod_add_mul_ediv x b; linarith⟩⟩
        obtain ⟨⟨k, hk⟩, hle1, hle2⟩ := (mem_vadd_vertexConeInt_iff hb_pos).mp (hvg_sub hres)
        dsimp at hk hle1 hle2; have hk0 : 0 ≤ k := by nlinarith
        have hkN : k ≤ N := by nlinarith
        exact ⟨k.toNat, by omega, by rw [Int.toNat_of_nonneg hk0]; linarith⟩
      · rintro ⟨n, hn_lt, rfl⟩
        have hin_vadd : ((gh.1 : ℤ) + (n : ℤ) * b, (h : ℤ)) ∈
            ((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b := by
          refine (mem_vadd_vertexConeInt_iff hb_pos).mpr
            ⟨⟨n, by dsimp; ring⟩, by dsimp; nlinarith, ?_⟩
          dsimp; have hn_le : (n : ℤ) ≤ N := by omega
          nlinarith
        have hin_res : ((gh.1 : ℤ) + (n : ℤ) * b, (h : ℤ)) ∈ residueClassInt A b a := by
          by_contra hnot
          exact hextr a ha_mem ((gh.1 : ℤ) + (n : ℤ) * b) (by
            rw [extraneousSet_def]; exact ⟨hin_vadd, hnot⟩)
        rcases mem_coneInt_iff.mp (mem_residueClassInt_iff.mp hin_res).1 with ⟨h', hh'2, hh'1⟩
        dsimp at hh'2 hh'1; rw [Nat.cast_inj.mp hh'2.symm] at hh'1; refine ⟨hh'1, ?_⟩
        rcases (mem_residueClassInt_iff.mp hin_res).2 with ⟨q, hq⟩; dsimp at hq
        rw [show (gh.1 : ℤ) + (n : ℤ) * b = a + q * b by linarith,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha.1 ha.2]
    rw [hslice, finsetRatFunc, Finset.sum_image (fun n₁ _ n₂ _ heq ↦
      Nat.cast_inj.mp (mul_right_cancel₀ hb_pos.ne' (by linarith))), eq_div_iff h1_sub_ne]
    have hgeom : (∑ n ∈ Finset.range (N + 1),
        (RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) + (n : ℤ) * b)) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ b) =
        (RatFunc.X : RatFunc ℚ) ^ (gh.1 : ℤ) -
          (RatFunc.X : RatFunc ℚ) ^ ((gh.1 : ℤ) + ((N + 1 : ℕ) : ℤ) * b) := by
      clear hslice; induction N with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul,
          add_zero, Nat.cast_one, one_mul, mul_sub, mul_one, ← zpow_add₀ hX_ne]
      | succ M ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← zpow_add₀ hX_ne,
          show (gh.1 : ℤ) + ((M + 1 : ℕ) : ℤ) * b + b =
            (gh.1 : ℤ) + ((M + 1 + 1 : ℕ) : ℤ) * b by push_cast; ring]; ring
    rw [hgeom, show ((N + 1 : ℕ) : ℤ) = (h : ℤ) + 1 - (gh.2 : ℤ) by omega]
  · have hempty : ((h • A).filter fun x ↦ x % b = a) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hxA hxmod
      have hres : (x, (h : ℤ)) ∈ residueClassInt A b a :=
        mem_residueClassInt_iff.mpr ⟨mem_coneInt_iff.mpr ⟨h, rfl, hxA⟩,
          ⟨x / b, by have := Int.emod_add_mul_ediv x b; linarith⟩⟩
      obtain ⟨_, hle1, hle2⟩ := (mem_vadd_vertexConeInt_iff hb_pos).mp (hvg_sub hres)
      dsimp at hle1 hle2; nlinarith
    rw [hempty, finsetRatFunc_empty, show (h : ℤ) + 1 - (gh.2 : ℤ) = 0 by omega,
      zero_mul, add_zero, sub_self, zero_div]

/-- One-dimensional Brion-type formula for iterated sumsets: for a finite set
$A \subseteq \mathbb{Z}$ with $\min A = 0$, $\max A = b$, and $\gcd A = 1$, the rational functions
$\sigma_0, \sigma_b \in \mathbb{Q}(x)$ have formal Laurent expansions representing the tangent
cones $T_0(A)$ (in $x$) and $T_b(A)$ (in $x^{-1}$), and for every $h \in \mathbb{N}$ with
$h \ge 2b - 4$,
$$\sigma_{hA}(x) = \sigma_0(x) + x^{hb}\sigma_b(x)$$
in $\mathbb{Q}(x)$. -/
theorem sumset_brion_formula {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    ((tangentConeZeroRatFunc A b : RatFunc ℚ) : LaurentSeries ℚ) =
        posLaurentSeries (tangentConeInt A 0) (bddBelow_tangentConeInt_zero hmin.2) ∧
      ((ratFuncInvSubst (tangentConeMaxRatFunc A b) : RatFunc ℚ) : LaurentSeries ℚ) =
        negLaurentSeries (tangentConeInt A b) (bddAbove_tangentConeInt_max hmax.2) ∧
      ∀ h : ℕ, 2 * b - 4 ≤ (h : ℤ) →
        finsetRatFunc (h • A) =
          tangentConeZeroRatFunc A b +
            (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * b) * tangentConeMaxRatFunc A b := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  refine ⟨coe_tangentConeZeroRatFunc_eq hmin hmax hgcd,
    coe_invSubst_tangentConeMaxRatFunc_eq hmin hmax hgcd, fun h hh ↦ ?_⟩
  refine finsetRatFunc_nsmul_eq_of_no_extraneous_at_height hmin hmax hgcd h (fun a ha ↦ ?_)
    (fun a ha x hx ↦ ?_)
  · rw [Finset.mem_Ico] at ha
    have hbnd := virtualGenerator_height_le hmin hmax hgcd ha.1 ha.2; omega
  · rw [Finset.mem_Ico] at ha
    have hbnd := height_le_two_mul_sub_five_of_mem_extraneousSet hmin hmax hgcd ha.1 ha.2 hx
    dsimp at hbnd; omega

/-! ### Worked Example $A = \{0, 2, 5\}$ -/

private lemma vg_zero_two_five :
    virtualGenerator ({0, 2, 5} : Finset ℤ) 5 0 = (0, 0) ∧
      virtualGenerator ({0, 2, 5} : Finset ℤ) 5 1 = (6, 3) ∧
      virtualGenerator ({0, 2, 5} : Finset ℤ) 5 2 = (2, 1) ∧
      virtualGenerator ({0, 2, 5} : Finset ℤ) 5 3 = (8, 4) ∧
      virtualGenerator ({0, 2, 5} : Finset ℤ) 5 4 = (4, 2) :=
  ⟨by simpa using (virtualGenerator_zero_two_five (m := 0) (by omega)).1,
   by simpa using (virtualGenerator_zero_two_five (m := 3) (by omega)).1,
   by simpa using (virtualGenerator_zero_two_five (m := 1) (by omega)).1,
   by simpa using (virtualGenerator_zero_two_five (m := 4) (by omega)).1,
   by simpa using (virtualGenerator_zero_two_five (m := 2) (by omega)).1⟩

private lemma sum_Ico_five {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ a ∈ Finset.Ico (0 : ℤ) 5, f a = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Ico (0 : ℤ) 5 = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4} : Finset ℤ)), Finset.sum_singleton]
  abel

/-- Closed form of the zero-tangent-cone rational generating function for $A = \{0, 2, 5\}$:
$\sigma_0(x) = \frac{1 + x^2 + x^4 + x^6 + x^8}{1 - x^5}$. -/
theorem tangentConeZeroRatFunc_zero_two_five :
    tangentConeZeroRatFunc ({0, 2, 5} : Finset ℤ) 5 =
      (1 + (RatFunc.X : RatFunc ℚ) ^ 2 + (RatFunc.X : RatFunc ℚ) ^ 4 +
        (RatFunc.X : RatFunc ℚ) ^ 6 + (RatFunc.X : RatFunc ℚ) ^ 8) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ 5) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := vg_zero_two_five
  rw [tangentConeZeroRatFunc, sum_Ico_five, h0, h1, h2, h3, h4]; norm_num; ring

/-- Closed form of the upper-tangent-cone rational generating function for $A = \{0, 2, 5\}$:
$\sigma_5(x) = \frac{1 + x^{-3} + x^{-6} + x^{-9} + x^{-12}}{1 - x^{-5}}$. -/
theorem tangentConeMaxRatFunc_zero_two_five :
    tangentConeMaxRatFunc ({0, 2, 5} : Finset ℤ) 5 =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (-3 : ℤ) + (RatFunc.X : RatFunc ℚ) ^ (-6 : ℤ) +
        (RatFunc.X : RatFunc ℚ) ^ (-9 : ℤ) + (RatFunc.X : RatFunc ℚ) ^ (-12 : ℤ)) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ)) := by
  obtain ⟨hmin, hmax, hgcd⟩ := standing_zero_two_five
  obtain ⟨h0, h1, h2, h3, h4⟩ := vg_zero_two_five
  rw [tangentConeMaxRatFunc_eq_sum hmin hmax hgcd, sum_Ico_five, h0, h1, h2, h3, h4]
  norm_num; ring

/-- Rational generating function of $h \cdot \{0, 2, 5\}$ for every $h \ge 3$:
$$\sigma_{h\{0, 2, 5\}}(x) = \frac{1 + x^2 + x^4 + x^6 + x^8 -
x^{5h - 7}(1 + x^3 + x^6 + x^9 + x^{12})}{1 - x^5}.$$ -/
theorem finsetRatFunc_nsmul_zero_two_five {h : ℕ} (hh : 3 ≤ h) :
    finsetRatFunc (h • ({0, 2, 5} : Finset ℤ)) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ 2 + (RatFunc.X : RatFunc ℚ) ^ 4 +
        (RatFunc.X : RatFunc ℚ) ^ 6 + (RatFunc.X : RatFunc ℚ) ^ 8 -
        (RatFunc.X : RatFunc ℚ) ^ (5 * (h : ℤ) - 7) *
          (1 + (RatFunc.X : RatFunc ℚ) ^ 3 + (RatFunc.X : RatFunc ℚ) ^ 6 +
            (RatFunc.X : RatFunc ℚ) ^ 9 + (RatFunc.X : RatFunc ℚ) ^ 12)) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ 5) := by
  obtain ⟨hmin, hmax, hgcd⟩ := standing_zero_two_five
  obtain ⟨h0, h1, h2, h3, h4⟩ := vg_zero_two_five
  have hbrion : finsetRatFunc (h • ({0, 2, 5} : Finset ℤ)) =
      tangentConeZeroRatFunc ({0, 2, 5} : Finset ℤ) 5 +
        (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * 5) *
          tangentConeMaxRatFunc ({0, 2, 5} : Finset ℤ) 5 := by
    refine finsetRatFunc_nsmul_eq_of_no_extraneous_at_height hmin hmax hgcd h (fun a ha ↦ ?_)
      (fun a ha x hx ↦ ?_)
    · rw [show Finset.Ico (0 : ℤ) 5 = {0, 1, 2, 3, 4} by decide] at ha
      rcases (by simpa using ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with
        rfl | rfl | rfl | rfl | rfl <;> simp only [h0, h1, h2, h3, h4] <;> omega
    · rw [show Finset.Ico (0 : ℤ) 5 = {0, 1, 2, 3, 4} by decide] at ha
      have hemp : extraneousSet ({0, 2, 5} : Finset ℤ) 5 a = ∅ := by
        rcases (by simpa using ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with
          rfl | rfl | rfl | rfl | rfl
        · simpa using (virtualGenerator_zero_two_five (m := 0) (by omega)).2
        · simpa using (virtualGenerator_zero_two_five (m := 3) (by omega)).2
        · simpa using (virtualGenerator_zero_two_five (m := 1) (by omega)).2
        · simpa using (virtualGenerator_zero_two_five (m := 4) (by omega)).2
        · simpa using (virtualGenerator_zero_two_five (m := 2) (by omega)).2
      rw [hemp] at hx; exact hx
  rw [hbrion, tangentConeZeroRatFunc_zero_two_five, tangentConeMaxRatFunc_zero_two_five]
  have h1_sub_ne : (1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ 5 ≠ 0 := by
    simpa using one_sub_ratFunc_X_zpow_ne_zero (b := 5) (by omega)
  have h1_sub_inv_ne : (1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ) ≠ 0 :=
    one_sub_ratFunc_X_zpow_ne_zero (b := -5) (by omega)
  have hX_ne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have htail :
      (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * 5) *
        ((1 + (RatFunc.X : RatFunc ℚ) ^ (-3 : ℤ) + (RatFunc.X : RatFunc ℚ) ^ (-6 : ℤ) +
          (RatFunc.X : RatFunc ℚ) ^ (-9 : ℤ) + (RatFunc.X : RatFunc ℚ) ^ (-12 : ℤ)) /
          (1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ))) =
      -((RatFunc.X : RatFunc ℚ) ^ (5 * (h : ℤ) - 7) *
          (1 + (RatFunc.X : RatFunc ℚ) ^ 3 + (RatFunc.X : RatFunc ℚ) ^ 6 +
            (RatFunc.X : RatFunc ℚ) ^ 9 + (RatFunc.X : RatFunc ℚ) ^ 12) /
          (1 - (RatFunc.X : RatFunc ℚ) ^ 5)) := by
    rw [mul_div_assoc', ← neg_div, div_eq_div_iff h1_sub_inv_ne h1_sub_ne]
    have hkey : (1 : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ) ^ 5 =
        -(RatFunc.X : RatFunc ℚ) ^ (5 : ℤ) * (1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ)) := by
      rw [neg_mul, mul_sub, mul_one, ← zpow_add₀ hX_ne, add_neg_cancel, zpow_zero]; norm_num
    have hexp (m : ℤ) (k : ℕ) (hmk : (h : ℤ) * 5 + m + 5 = (5 * (h : ℤ) - 7) + (k : ℤ)) :
        (RatFunc.X : RatFunc ℚ) ^ ((h : ℤ) * 5) * (RatFunc.X : RatFunc ℚ) ^ m *
          (RatFunc.X : RatFunc ℚ) ^ (5 : ℤ) =
          (RatFunc.X : RatFunc ℚ) ^ (5 * (h : ℤ) - 7) * (RatFunc.X : RatFunc ℚ) ^ k := by
      rw [← zpow_add₀ hX_ne, ← zpow_add₀ hX_ne, hmk, zpow_add₀ hX_ne, zpow_natCast]
    have he0 := hexp 0 12 (by omega); have he3 := hexp (-3) 9 (by omega)
    have he6 := hexp (-6) 6 (by omega); have he9 := hexp (-9) 3 (by omega)
    have he12 := hexp (-12) 0 (by omega)
    simp only [zpow_zero, pow_zero, mul_one] at he0 he12; rw [hkey]
    linear_combination
      -(1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ)) * he0 -
        (1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ)) * he3 -
        (1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ)) * he6 -
        (1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ)) * he9 -
        (1 - (RatFunc.X : RatFunc ℚ) ^ (-5 : ℤ)) * he12
  rw [htail, ← sub_eq_add_neg, div_sub_div_same]

end Papers.arxiv_2009_02140
end
