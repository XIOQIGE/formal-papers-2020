module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel L. Lapidus, Hùng Lũ', Machiel van
   Frankenhuijsen, "$p$-adic fractal strings of arbitrary rational dimensions and Cantor
   strings", arXiv:2012.11535 (v1), https://arxiv.org/abs/2012.11535v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.Analysis.Normed.AbsoluteValue.Equivalence
public import PaperLib.NumberTheory.Padics.DigitPeriodicity
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Logarithmic Valuations on $\mathbb{Q}$ and $p$-adic Expansions

Section 2 ("Preliminaries", lines 193--246 and 258--262) and Section 3 of
Michel L. Lapidus, Hùng Lũ', and Machiel van Frankenhuijsen (`arXiv:2012.11535v1`), developing
the archimedean and $p$-adic logarithmic valuations on $\mathbb{Q}$, Ostrowski's theorem in
logarithmic valuation form, the Artin--Whaples sum and product formulas on $\mathbb{Q}$, the
closed unit-ball characterization and total disconnectedness of $\mathbb{Z}_p$, and unique
base-$p$ digit and Laurent expansions in $\mathbb{Z}_p$ and $\mathbb{Q}_p$.

## Main declarations

* `instFactPrimeVal`: scoped `Fact p.1.Prime` instance for `p : Nat.Primes`.
* `archimedeanLogValuation`, `padicLogValuation`, `ostrowski_rat_logValuation`: archimedean and
  $p$-adic logarithmic valuations on $\mathbb{Q}$ and Ostrowski's classification up to positive
  scaling.
* `artin_whaples_sum_rat`, `hasProd_padicNorm_rat`, `artin_whaples_prod_rat`: Artin--Whaples
  sum and product formulas across all places of $\mathbb{Q}$.
* `closedBall_zero_one_eq_range_padicInt`, `totallyDisconnectedSpace_padicInt`: unit-ball subring
  realization of $\mathbb{Z}_p \subseteq \mathbb{Q}_p$ and total disconnectedness of $\mathbb{Z}_p$.
* `existsUnique_padicInt_digit_expansion`, `existsUnique_padic_laurent_expansion`: unique base-$p$
  power-series and Laurent expansions in $\mathbb{Z}_p$ and $\mathbb{Q}_p \setminus \{0\}$.

## Source correspondence

* Section 2, lines 193--221: `archimedeanLogValuation`, `archimedeanLogValuation_mul`,
  `padicLogValuation`, `padicLogValuation_mul`, `padicLogValuation_pos_iff_dvd_den`,
  `exp_archimedeanLogValuation`, `exp_padicLogValuation`, `exp_log_absVal_apply`,
  `log_absVal_injective`, `ostrowski_rat_logValuation`, `finite_support_padicLogValuation`,
  `summable_padicLogValuation`, `artin_whaples_sum_rat`, `hasProd_padicNorm_rat`,
  `artin_whaples_prod_rat`.
* Section 2, lines 236--246: `closedBall_zero_one_eq_range_padicInt`,
  `add_mem_closedBall_zero_one`, `mul_mem_closedBall_zero_one`,
  `existsUnique_padicInt_digit_expansion`, `existsUnique_padic_laurent_expansion`.
* Section 2, line 261 & Section 3: `totallyDisconnectedSpace_padicInt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_11535

/-- Every `p : Nat.Primes` carries a canonical scoped `Fact p.1.Prime` instance. -/
scoped instance instFactPrimeVal (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

section LogValuations

/-- The archimedean logarithmic valuation $v_\infty(x) = \log |x|_\infty$ on $\mathbb{Q}$. -/
noncomputable def archimedeanLogValuation (x : ℚ) : ℝ := Real.log |(x : ℝ)|
/-- Definitional unfolding of `archimedeanLogValuation`. -/
theorem archimedeanLogValuation_def (x : ℚ) :
    archimedeanLogValuation x = Real.log |(x : ℝ)| := rfl
/-- The archimedean logarithmic valuation vanishes at $1$. -/
@[simp, grind =] theorem archimedeanLogValuation_one : archimedeanLogValuation 1 = 0 := by
  simp [archimedeanLogValuation_def]
/-- Symmetry $v_\infty(-x) = v_\infty(x)$ of `archimedeanLogValuation`. -/
@[simp, grind =] theorem archimedeanLogValuation_neg (x : ℚ) :
    archimedeanLogValuation (-x) = archimedeanLogValuation x := by
  simp [archimedeanLogValuation_def]
/-- Logarithmic additivity $v_\infty(xy) = v_\infty(x) + v_\infty(y)$ for nonzero rationals. -/
theorem archimedeanLogValuation_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    archimedeanLogValuation (x * y) =
      archimedeanLogValuation x + archimedeanLogValuation y := by
  rw [archimedeanLogValuation_def, archimedeanLogValuation_def, archimedeanLogValuation_def,
    Rat.cast_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hx))
      (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hy))]

/-- The $p$-adic logarithmic valuation $v_p(x) = -\mathrm{ord}_p(x) \log p$ on $\mathbb{Q}$. -/
noncomputable def padicLogValuation (p : ℕ) (x : ℚ) : ℝ :=
  -(padicValRat p x : ℝ) * Real.log (p : ℝ)
/-- Definitional unfolding of `padicLogValuation`. -/
theorem padicLogValuation_def (p : ℕ) (x : ℚ) :
    padicLogValuation p x = -(padicValRat p x : ℝ) * Real.log (p : ℝ) := rfl
/-- The $p$-adic logarithmic valuation vanishes at $1$. -/
@[simp, grind =] theorem padicLogValuation_one (p : ℕ) : padicLogValuation p 1 = 0 := by
  simp [padicLogValuation_def]
/-- Symmetry $v_p(-x) = v_p(x)$ of `padicLogValuation`. -/
@[simp, grind =] theorem padicLogValuation_neg (p : ℕ) (x : ℚ) :
    padicLogValuation p (-x) = padicLogValuation p x := by simp [padicLogValuation_def]
/-- Logarithmic additivity $v_p(xy) = v_p(x) + v_p(y)$ at a prime $p$ for nonzero rationals. -/
theorem padicLogValuation_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicLogValuation p (x * y) = padicLogValuation p x + padicLogValuation p y := by
  rw [padicLogValuation_def, padicLogValuation_def, padicLogValuation_def, padicValRat.mul hx hy]
  push_cast; ring

/-- For prime $p$ and $x \in \mathbb{Q} \setminus \{0\}$, $v_p(x) > 0$ if and only if $p$ divides
the reduced denominator `x.den`. -/
theorem padicLogValuation_pos_iff_dvd_den {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    0 < padicLogValuation p x ↔ p ∣ x.den := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  rw [padicLogValuation_def, mul_pos_iff_of_pos_right hlog, neg_pos, Int.cast_lt_zero,
    padicValRat.defn p hx x.num_divInt_den.symm, ← Int.multiplicity_natAbs,
    Int.natCast_multiplicity, sub_lt_zero, Nat.cast_lt]
  refine ⟨fun hlt ↦ Nat.multiplicity_dvd_of_ne_zero (by omega), fun hdvd ↦ ?_⟩
  have h0 := multiplicity_eq_zero_of_not_dvd
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mp (x.reduced.symm.coprime_dvd_left hdvd))
  have h1 := one_le_multiplicity_of_dvd x.den_nz hdvd; omega

/-- Exponentiating $v_\infty(x)$ recovers $|x|_\infty$ for $x \in \mathbb{Q} \setminus \{0\}$. -/
theorem exp_archimedeanLogValuation {x : ℚ} (hx : x ≠ 0) :
    Real.exp (archimedeanLogValuation x) = |(x : ℝ)| :=
  Real.exp_log (abs_pos.mpr (Rat.cast_ne_zero.mpr hx))
/-- Exponentiating $v_p(x)$ recovers $|x|_p$ (`padicNorm p x`) for prime $p$ and $x \neq 0$. -/
theorem exp_padicLogValuation {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    Real.exp (padicLogValuation p x) = (padicNorm p x : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [padicLogValuation_def, padicNorm.eq_zpow_of_ne_zero hx, Rat.cast_zpow, Rat.cast_natCast,
    ← Real.rpow_intCast, Real.rpow_def_of_pos hp_pos, Int.cast_neg]; ring_nf

private lemma log_real_eq_archimedeanLogValuation {x : ℚ} (hx : x ≠ 0) :
    Real.log (Rat.AbsoluteValue.real x) = archimedeanLogValuation x := by
  rw [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs, ← exp_archimedeanLogValuation hx, Real.log_exp]
private lemma log_padic_eq_padicLogValuation (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    Real.log (Rat.AbsoluteValue.padic p x) = padicLogValuation p x := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, ← exp_padicLogValuation hx, Real.log_exp]

/-- For any `v : AbsoluteValue ℚ ℝ` and $x \neq 0$, $\exp(\log v(x)) = v(x)$. -/
theorem exp_log_absVal_apply (v : AbsoluteValue ℚ ℝ) {x : ℚ} (hx : x ≠ 0) :
    Real.exp (Real.log (v x)) = v x := Real.exp_log (v.pos hx)

/-- Injectivity of $v \mapsto (x \mapsto \log v(x))$ on `AbsoluteValue ℚ ℝ` restricted to
$\mathbb{Q} \setminus \{0\}$. -/
theorem log_absVal_injective :
    Function.Injective
      (fun (v : AbsoluteValue ℚ ℝ) (x : {x : ℚ // x ≠ 0}) ↦ Real.log (v x.1)) := by
  intro v w h
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_eq : Real.log (v x) = Real.log (w x) := congrFun h ⟨x, hx⟩
    rw [← exp_log_absVal_apply v hx, ← exp_log_absVal_apply w hx, hx_eq]

private lemma absVal_eq_rpow_of_log_eq {v a : AbsoluteValue ℚ ℝ} {u : ℚ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ x : ℚ, x ≠ 0 → Real.log (a x) = u x)
    (hv : ∀ x : ℚ, x ≠ 0 → Real.log (v x) = c * u x) (x : ℚ) : v x = a x ^ c := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hc.ne']
  · rw [← exp_log_absVal_apply v hx, hv x hx, ← ha x hx, mul_comm,
      ← Real.rpow_def_of_pos (a.pos hx)]

/-- **Ostrowski's theorem on $\mathbb{Q}$ in logarithmic valuation form**: every nontrivial real
absolute value on $\mathbb{Q}$ has logarithm uniquely proportional either to $v_\infty$ with
$c \in (0, 1]$ or to $v_p$ at a unique prime $p$ with $c > 0$. -/
theorem ostrowski_rat_logValuation {v : AbsoluteValue ℚ ℝ} (hv : v.IsNontrivial) :
    (¬ IsNonarchimedean v ∧ ∃! c : ℝ, (0 < c ∧ c ≤ 1) ∧
      ∀ x : ℚ, x ≠ 0 → Real.log (v x) = c * archimedeanLogValuation x) ∨
    (IsNonarchimedean v ∧ ∃! p : Nat.Primes, ∃! c : ℝ, 0 < c ∧
      ∀ x : ℚ, x ≠ 0 → Real.log (v x) = c * padicLogValuation p.1 x) := by
  obtain ⟨a, ⟨ha_std, hva⟩, ha_uniq⟩ :=
    PaperLib.Rat.AbsoluteValue.existsUnique_isStandard_isEquiv hv
  rcases PaperLib.Rat.AbsoluteValue.isStandard_iff.mp ha_std with rfl | ⟨p, hp, rfl⟩
  · left
    have harch := mt (PaperLib.AbsoluteValue.IsEquiv.isNonarchimedean_iff hva).mp
      ((PaperLib.Rat.AbsoluteValue.IsStandard.not_isNonarchimedean_iff
        Rat.AbsoluteValue.IsStandard.real).mpr rfl)
    obtain ⟨c, ⟨⟨hc₀, hc₁⟩, hvc⟩, hc_uniq⟩ :=
      PaperLib.Rat.AbsoluteValue.existsUnique_rpow_real hv harch
    refine ⟨harch, c, ⟨⟨hc₀, hc₁⟩, fun x hx ↦ ?_⟩, fun c' ⟨⟨hc'₀, hc'₁⟩, hvc'⟩ ↦
      hc_uniq c' ⟨⟨hc'₀, hc'₁⟩, absVal_eq_rpow_of_log_eq hc'₀
        (fun _ ↦ log_real_eq_archimedeanLogValuation) hvc'⟩⟩
    rw [hvc x, Real.log_rpow (Rat.AbsoluteValue.real.pos hx),
      log_real_eq_archimedeanLogValuation hx]
  · right
    refine ⟨(PaperLib.AbsoluteValue.IsEquiv.isNonarchimedean_iff hva).mpr
        ((PaperLib.Rat.AbsoluteValue.IsStandard.isNonarchimedean_iff
          (Rat.AbsoluteValue.IsStandard.padic p)).mpr ⟨p, hp, rfl⟩), ⟨p, hp.out⟩, ?_, ?_⟩
    · obtain ⟨c, ⟨hc₀, hvc⟩, hc_uniq⟩ := PaperLib.AbsoluteValue.IsEquiv.existsUnique_rpow_eq
        (Rat.AbsoluteValue.IsStandard.padic p).isNontrivial hva.symm
      refine ⟨c, ⟨hc₀, fun x hx ↦ ?_⟩, fun c' ⟨hc'₀, hvc'⟩ ↦ hc_uniq c' ⟨hc'₀, fun x ↦
        (absVal_eq_rpow_of_log_eq hc'₀ (fun _ ↦ log_padic_eq_padicLogValuation p) hvc' x).symm⟩⟩
      rw [← hvc x, Real.log_rpow ((Rat.AbsoluteValue.padic p).pos hx),
        log_padic_eq_padicLogValuation p hx]
    · rintro q ⟨c', ⟨hc'₀, hvc'⟩, _⟩
      have hv_eq := absVal_eq_rpow_of_log_eq hc'₀ (fun _ ↦ log_padic_eq_padicLogValuation q.1) hvc'
      have hvq := (AbsoluteValue.isEquiv_iff_exists_rpow_eq.mpr
        ⟨c', hc'₀, funext fun x ↦ (hv_eq x).symm⟩).symm
      exact Subtype.ext ((PaperLib.Rat.AbsoluteValue.padic_eq_padic_iff q.1 p).mp
        (ha_uniq (Rat.AbsoluteValue.padic q.1) ⟨Rat.AbsoluteValue.IsStandard.padic q.1, hvq⟩))

private lemma hasSum_multiplicity_mul_log_nat {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun p : Nat.Primes ↦
      (multiplicity (p : ℕ) n : ℝ) * Real.log (p : ℝ)).Finite ∧
      HasSum (fun p : Nat.Primes ↦ (multiplicity (p : ℕ) n : ℝ) * Real.log (p : ℝ))
        (Real.log (n : ℝ)) := by
  let emb : {q // q ∈ n.primeFactors} ↪ Nat.Primes :=
    ⟨fun q ↦ ⟨q.1, (Nat.mem_primeFactors.mp q.2).1⟩,
      fun a b hab ↦ Subtype.ext (congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hab)⟩
  let S : Finset Nat.Primes := n.primeFactors.attach.map emb
  have hzero : ∀ p : Nat.Primes, p ∉ S → (multiplicity (p : ℕ) n : ℝ) * Real.log (p : ℝ) = 0 :=
    fun p hpS ↦ by
      have hndvd : ¬ (p : ℕ) ∣ n := fun hdvd ↦ hpS (Finset.mem_map.mpr
        ⟨⟨p.1, Nat.mem_primeFactors.mpr ⟨p.2, hdvd, hn⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
      simp [multiplicity_eq_zero_of_not_dvd hndvd]
  refine ⟨S.finite_toSet.subset (fun p hp ↦ Classical.byContradiction fun h ↦ hp (hzero p h)), ?_⟩
  have hsum_eq :
      (∑ p ∈ S, (multiplicity (p : ℕ) n : ℝ) * Real.log (p : ℝ)) = Real.log (n : ℝ) := by
    rw [Finset.sum_map]
    simp_rw [show ∀ x : {q // q ∈ n.primeFactors}, (emb x : ℕ) = x.1 from fun _ ↦ rfl]
    rw [Finset.sum_attach n.primeFactors fun q ↦ (multiplicity q n : ℝ) * Real.log (q : ℝ)]
    have hprod_nat : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn
    have hprod := congrArg ((↑) : ℕ → ℝ) hprod_nat
    push_cast at hprod
    rw [← hprod, Real.log_prod]
    · exact Finset.sum_congr rfl fun q hq ↦ by
        rw [Real.log_pow, Nat.factorization_def n (Nat.mem_primeFactors.mp hq).1]
    · exact fun q hq ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hq).1.ne_zero)
  exact hsum_eq ▸ hasSum_sum_of_ne_finset_zero hzero

private lemma padicLogValuation_eq_sub_multiplicity (p : Nat.Primes) (x : ℚ) :
    padicLogValuation (p : ℕ) x = (multiplicity (p : ℕ) x.den : ℝ) * Real.log (p : ℝ) -
      (multiplicity (p : ℕ) x.num.natAbs : ℝ) * Real.log (p : ℝ) := by
  rw [padicLogValuation_def, padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]
  ring

/-- For $x \neq 0$, $p \mapsto v_p(x)$ over `Nat.Primes` has finite support. -/
theorem finite_support_padicLogValuation {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun p : Nat.Primes ↦ padicLogValuation p.1 x).Finite := by
  have hnum : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  refine ((hasSum_multiplicity_mul_log_nat x.den_nz).1.union
    (hasSum_multiplicity_mul_log_nat hnum).1).subset fun p hp ↦ ?_
  rw [Function.mem_support] at hp
  have hterm : padicLogValuation p.1 x = _ := padicLogValuation_eq_sub_multiplicity p x
  rw [hterm] at hp
  by_contra hnot
  rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at hnot
  exact hp (by linarith [hnot.1, hnot.2])

private lemma hasSum_padicLogValuation {x : ℚ} (hx : x ≠ 0) :
    HasSum (fun p : Nat.Primes ↦ padicLogValuation p.1 x) (-archimedeanLogValuation x) := by
  have hnum : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hsum := (hasSum_multiplicity_mul_log_nat x.den_nz).2.sub
    (hasSum_multiplicity_mul_log_nat hnum).2
  have hfun := funext fun p ↦ (padicLogValuation_eq_sub_multiplicity p x).symm
  have hval : Real.log (x.den : ℝ) - Real.log (x.num.natAbs : ℝ) = -archimedeanLogValuation x := by
    have habs : |(x : ℝ)| = (x.num.natAbs : ℝ) / (x.den : ℝ) := by
      rw [Rat.cast_def, abs_div, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
        abs_of_pos (Nat.cast_pos.mpr x.pos)]
    rw [archimedeanLogValuation_def, habs,
      Real.log_div (Nat.cast_ne_zero.mpr hnum) (Nat.cast_ne_zero.mpr x.den_nz)]
    ring
  rwa [hfun, hval] at hsum

/-- Summability of $\sum_{p} v_p(x)$ over `Nat.Primes` for $x \in \mathbb{Q} \setminus \{0\}$. -/
theorem summable_padicLogValuation {x : ℚ} (hx : x ≠ 0) :
    Summable (fun p : Nat.Primes ↦ padicLogValuation p.1 x) :=
  (hasSum_padicLogValuation hx).summable

/-- **Artin--Whaples sum formula on $\mathbb{Q}$**: $v_\infty(x) + \sum_{p} v_p(x) = 0$. -/
theorem artin_whaples_sum_rat {x : ℚ} (hx : x ≠ 0) :
    archimedeanLogValuation x + ∑' p : Nat.Primes, padicLogValuation p.1 x = 0 := by
  rw [(hasSum_padicLogValuation hx).tsum_eq, add_neg_cancel]

/-- Unconditional convergence of $\prod_{p} |x|_p$ to $|x|_\infty^{-1}$ for $x \neq 0$. -/
theorem hasProd_padicNorm_rat {x : ℚ} (hx : x ≠ 0) :
    HasProd (fun p : Nat.Primes ↦ (padicNorm p.1 x : ℝ)) |(x : ℝ)|⁻¹ := by
  classical
  let S : Finset Nat.Primes := (finite_support_padicLogValuation hx).toFinset
  have h0 : ∀ p : Nat.Primes, p ∉ S → padicLogValuation p.1 x = 0 := fun p hpS ↦
    Classical.byContradiction fun h ↦ hpS ((finite_support_padicLogValuation hx).mem_toFinset.mpr h)
  have h1 : ∀ p : Nat.Primes, p ∉ S → (padicNorm p.1 x : ℝ) = 1 := fun p hpS ↦ by
    rw [← exp_padicLogValuation hx, h0 p hpS, Real.exp_zero]
  have hsum_S := (hasSum_sum_of_ne_finset_zero h0).unique (hasSum_padicLogValuation hx)
  have hprod_S : ∏ p ∈ S, (padicNorm p.1 x : ℝ) = |(x : ℝ)|⁻¹ := by
    rw [Finset.prod_congr rfl fun p _ ↦ (exp_padicLogValuation hx).symm, ← Real.exp_sum,
      hsum_S, Real.exp_neg, exp_archimedeanLogValuation hx]
  exact hprod_S ▸ hasProd_prod_of_ne_finset_one h1

/-- **Artin--Whaples product formula on $\mathbb{Q}$**: $|x|_\infty \prod_{p} |x|_p = 1$. -/
theorem artin_whaples_prod_rat {x : ℚ} (hx : x ≠ 0) :
    |(x : ℝ)| * ∏' p : Nat.Primes, (padicNorm p.1 x : ℝ) = 1 := by
  rw [(hasProd_padicNorm_rat hx).tprod_eq,
    mul_inv_cancel₀ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hx))]

end LogValuations

section UnitBall

variable {p : ℕ} [Fact p.Prime]

/-- The closed unit ball $\overline{B}(0, 1)$ in $\mathbb{Q}_p$ is the image of $\mathbb{Z}_p$. -/
theorem closedBall_zero_one_eq_range_padicInt :
    Metric.closedBall (0 : ℚ_[p]) 1 = Set.range ((↑) : ℤ_[p] → ℚ_[p]) := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_range]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- Ultrametric closure of $\overline{B}(0, 1) \subseteq \mathbb{Q}_p$ under addition. -/
theorem add_mem_closedBall_zero_one {x y : ℚ_[p]}
    (hx : x ∈ Metric.closedBall (0 : ℚ_[p]) 1) (hy : y ∈ Metric.closedBall (0 : ℚ_[p]) 1) :
    x + y ∈ Metric.closedBall (0 : ℚ_[p]) 1 := by
  rw [closedBall_zero_one_eq_range_padicInt] at hx hy ⊢
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, rfl⟩

/-- Multiplicative closure of $\overline{B}(0, 1) \subseteq \mathbb{Q}_p$. -/
theorem mul_mem_closedBall_zero_one {x y : ℚ_[p]}
    (hx : x ∈ Metric.closedBall (0 : ℚ_[p]) 1) (hy : y ∈ Metric.closedBall (0 : ℚ_[p]) 1) :
    x * y ∈ Metric.closedBall (0 : ℚ_[p]) 1 := by
  rw [closedBall_zero_one_eq_range_padicInt] at hx hy ⊢
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a * b, rfl⟩

end UnitBall

/-- The ring of $p$-adic integers $\mathbb{Z}_p$ is totally disconnected in its ultrametric
topology. -/
theorem totallyDisconnectedSpace_padicInt (p : ℕ) [Fact p.Prime] :
    TotallyDisconnectedSpace ℤ_[p] :=
  inferInstance

section Expansions

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Unique base-$p$ digit expansion in $\mathbb{Z}_p$**: every $y \in \mathbb{Z}_p$ has a unique
digit sequence $a : \mathbb{N} \to \mathbb{N}$ with $a_j < p$ and $\sum_{j=0}^{\infty} a_j p^j = y$.
-/
theorem existsUnique_padicInt_digit_expansion (y : ℤ_[p]) :
    ∃! a : ℕ → ℕ, (∀ j, a j < p) ∧ HasSum (fun j ↦ (a j : ℤ_[p]) * (p : ℤ_[p]) ^ j) y := by
  refine ⟨y.digit, ⟨y.digit_lt, PadicInt.hasSum_digit_mul_pow y⟩, fun b ⟨hb_lt, hb_sum⟩ ↦ ?_⟩
  ext j
  rw [← hb_sum.tsum_eq, PadicInt.digit_tsum_natCast_mul_pow hb_lt]

private lemma norm_eq_one_iff_digit_zero_ne_zero (z : ℤ_[p]) : ‖z‖ = 1 ↔ z.digit 0 ≠ 0 := by
  have hshift : ‖(p : ℤ_[p]) * z.digitShift‖ < 1 := by
    rw [norm_mul, PadicInt.norm_p]
    calc (p : ℝ)⁻¹ * ‖z.digitShift‖ ≤ (p : ℝ)⁻¹ * 1 := by
          gcongr
          exact PadicInt.norm_le_one z.digitShift
      _ < 1 := by
          rw [mul_one, inv_lt_one_iff₀]
          exact .inr (by exact_mod_cast hp.out.one_lt)
  refine ⟨fun hnorm h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hz := PadicInt.eq_digit_zero_add_mul_digitShift z
    rw [h0, Nat.cast_zero, zero_add] at hz
    rw [hz] at hnorm
    exact hshift.ne hnorm
  · have hndvd := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (z.digit_lt 0)
    have hd_norm : ‖(z.digit 0 : ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp
        ((PadicInt.norm_int_lt_one_iff_dvd (z.digit 0 : ℤ)).not.mpr (by exact_mod_cast hndvd)))
    have htail : ‖(p : ℤ_[p]) * z.digitShift‖ < ‖(z.digit 0 : ℤ_[p])‖ := hd_norm.symm ▸ hshift
    rw [PadicInt.eq_digit_zero_add_mul_digitShift z]
    exact ((PadicInt.norm_add_eq_max_of_ne htail.ne').trans (max_eq_left htail.le)).trans hd_norm

private lemma hasSum_coe_padicInt_mul_zpow (z : ℤ_[p]) (k : ℤ) :
    HasSum (fun j : ℕ ↦ (z.digit j : ℚ_[p]) * (p : ℚ_[p]) ^ (k + (j : ℤ)))
      ((z : ℚ_[p]) * (p : ℚ_[p]) ^ k) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hcoe : HasSum (fun j : ℕ ↦ ((z.digit j : ℤ_[p]) * (p : ℤ_[p]) ^ j : ℚ_[p])) (z : ℚ_[p]) :=
    (PadicInt.hasSum_digit_mul_pow z).map PadicInt.Coe.ringHom continuous_subtype_val
  refine (hcoe.mul_right ((p : ℚ_[p]) ^ k)).congr_fun fun j ↦ ?_
  push_cast
  rw [mul_assoc, ← zpow_natCast (p : ℚ_[p]) j, ← zpow_add₀ hp_ne (j : ℤ) k, add_comm]

/-- **Unique Laurent $p$-adic expansion in $\mathbb{Q}_p \setminus \{0\}$**: every nonzero
$x \in \mathbb{Q}_p$ admits a unique pair $(k, a)$ with $a_0 \neq 0$, $a_j < p$, and
$\sum_{j=0}^{\infty} a_j p^{k+j} = x$. -/
theorem existsUnique_padic_laurent_expansion {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃! ka : ℤ × (ℕ → ℕ), ka.2 0 ≠ 0 ∧ (∀ j, ka.2 j < p) ∧
      HasSum (fun j : ℕ ↦ (ka.2 j : ℚ_[p]) * (p : ℚ_[p]) ^ (ka.1 + (j : ℤ))) x := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let k : ℤ := x.valuation
  have hnorm_u : ‖x * (p : ℚ_[p]) ^ (-k)‖ = 1 := by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, norm_zpow, Padic.norm_p, inv_zpow, zpow_neg,
      inv_inv, inv_mul_cancel₀ (zpow_ne_zero _ hp_pos.ne')]
  let u : ℤ_[p] := ⟨x * (p : ℚ_[p]) ^ (-k), hnorm_u.le⟩
  have hu_d0 := (norm_eq_one_iff_digit_zero_ne_zero u).mp hnorm_u
  have hu_recover : (u : ℚ_[p]) * (p : ℚ_[p]) ^ k = x := by
    change x * (p : ℚ_[p]) ^ (-k) * (p : ℚ_[p]) ^ k = x
    rw [mul_assoc, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨(k, u.digit), ⟨hu_d0, u.digit_lt, hu_recover ▸ hasSum_coe_padicInt_mul_zpow u k⟩, ?_⟩
  rintro ⟨k', b⟩ ⟨hb0, hb_lt, hb_sum⟩
  let z : ℤ_[p] := ∑' j : ℕ, (b j : ℤ_[p]) * (p : ℤ_[p]) ^ j
  have hz_digit : z.digit = b := funext fun j ↦ PadicInt.digit_tsum_natCast_mul_pow hb_lt j
  have hz_norm := (norm_eq_one_iff_digit_zero_ne_zero z).mpr (hz_digit ▸ hb0)
  have hx_eq : x = (z : ℚ_[p]) * (p : ℚ_[p]) ^ k' :=
    hb_sum.unique (by simpa only [hz_digit] using hasSum_coe_padicInt_mul_zpow z k')
  have hk_eq : k' = k := by
    have hnx : ‖x‖ = (p : ℝ) ^ (-k') := by
      rw [hx_eq, norm_mul, PadicInt.norm_coe, hz_norm, one_mul, norm_zpow, Padic.norm_p, inv_zpow,
        ← zpow_neg]
    exact neg_inj.mp ((zpow_right_inj₀ hp_pos hp_gt1.ne').mp
      ((Padic.norm_eq_zpow_neg_valuation hx).symm.trans hnx)).symm
  subst hk_eq
  have hz_eq_u : z = u := Subtype.ext <|
    mul_right_cancel₀ (zpow_ne_zero k hp_ne) (hx_eq.symm.trans hu_recover.symm)
  exact Prod.ext rfl (hz_digit.symm.trans (congrArg PadicInt.digit hz_eq_u))

end Expansions

end Papers.arxiv_2012_11535
