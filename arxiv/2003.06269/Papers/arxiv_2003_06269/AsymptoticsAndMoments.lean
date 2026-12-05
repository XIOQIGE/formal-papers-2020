module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Steinicke, Markus Penz, Bine
   Penz, "On a combinatorial problem in the Secret Santa ritual", arXiv:2003.06269 (v1),
   https://arxiv.org/abs/2003.06269. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_06269.Basic
public import Papers.arxiv_2003_06269.BonaAndExactPairs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Probabilities, Constructive Skorokhod Coupling, and Moment Convergence

Formalization of the asymptotic and probabilistic results in Section III.C and Section IV of
`arXiv:2003.06269v1` under standard Lean axioms:

- **Relative proportion (Eq. (26))**: Positivity of $|F_N|$ for $N \ge 2$, the pair
  probabilities $|P_N| / |F_N|$ and $|P_N^k| / |F_N|$, and
  $|P_N| / |F_N| = 1 - g_{\ge 3}(N) / |F_N|$.
- **Asymptotic probabilities (Eq. (28))**: $\lim_{N \to \infty} g_{\ge 3}(N) / N! =
  e^{-3/2}$, $\lim_{N \to \infty} |P_N| / |F_N| = 1 - e^{-1/2}$, Poisson($1/2$) convergence
  $\lim_{N \to \infty} |P_N^k| / |F_N| = (1/2)^k e^{-1/2} / k!$, and the $k = 3$ approximation
  $\approx 0.013$.
- **Constructive Skorokhod representation & moment convergence**: Quantile random variables
  `pairCountRV N` and `poissonHalfRV` on `((0, 1], Lebesgue)`, almost-sure convergence
  `pairCountRV N ω → poissonHalfRV ω`, the uniform exponential moment bound
  $\mathbb{E}[e^{s X_N}] \le 3 e^{e^s / 2 + 3 / 2}$ for $N \ge 2$, and convergence of all
  exponential and polynomial moments (in particular $\mathbb{E}[X_N] \to 1/2$).
- **At least three pairs (Eq. (33)), $N = 20$ choir, and Fig. 2 peak at $N = 6$**:
  $\lim_{N \to \infty} \mathbb{P}(X_N \ge 3) = 1 - 13 e^{-1/2} / 8$, the unique maximum
  $3 / 53$ at $N = 6$ among all $N \ge 2$, and $7$-digit agreement at $N = 20$.

## Main declarations

- `Papers.arxiv_2003_06269.secretSantaPairProb`: the probability $|P_N| / |F_N|$ of at least one
  mutual gift-exchange pair.
- `Papers.arxiv_2003_06269.secretSantaExactPairsProb`: the probability $|P_N^k| / |F_N|$ of
  exactly $k$ mutual gift-exchange pairs.
- `Papers.arxiv_2003_06269.secretSantaPairProb_eq_one_sub`: identity
  $|P_N| / |F_N| = 1 - g_{\ge 3}(N) / |F_N|$ (Eq. (26)).
- `Papers.arxiv_2003_06269.tendsto_secretSantaPairProb`: limit
  $\lim_{N \to \infty} |P_N| / |F_N| = 1 - e^{-1/2}$ (Eq. (28)).
- `Papers.arxiv_2003_06269.tendsto_secretSantaExactPairsProb`: Poisson($1/2$) point-mass limit
  for $|P_N^k| / |F_N|$.
- `Papers.arxiv_2003_06269.ae_tendsto_pairCountRV`: almost-sure convergence in the constructive
  Skorokhod representation on `((0, 1], Lebesgue)`.
- `Papers.arxiv_2003_06269.mgf_secretSantaExactPairsProb_le`: uniform exponential moment bound
  $\mathbb{E}[e^{s X_N}] \le 3 \exp(e^s / 2 + 3 / 2)$ for $N \ge 2$.
- `Papers.arxiv_2003_06269.tendsto_mgf_pairCountRV` and `tendsto_moment_pairCountRV`: convergence
  of all exponential and polynomial moments.
- `Papers.arxiv_2003_06269.tendsto_secretSantaAtLeastThreePairsProb`: limit
  $1 - 13 e^{-1/2} / 8$ (Eq. (33)).
- `Papers.arxiv_2003_06269.secretSantaAtLeastThreePairsProb_le_six` and
  `secretSantaAtLeastThreePairsProb_twenty_approx`: peak at $N = 6$ ($3 / 53$) and $7$-digit
  accuracy at $N = 20$.

## Source correspondence

- `arXiv:2003.06269v1`, Section III.C (Eq. (26), Eq. (28)) and Section IV
  (Eq. (33), lines 250–281).
-/

public section

namespace Papers.arxiv_2003_06269

open Filter MeasureTheory ProbabilityTheory Topology

/-! ### Section III.C: Non-Vanishing and Relative Proportion (Eq. (26)) -/

section RelativeProportion

/-- For every $N \ge 2$, the set $F_N$ of derangements is nonempty (`|F_N| > 0`). -/
private lemma numDerangements_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < numDerangements N :=
  Nat.numDerangements_pos_of_two_le hN

/-- The probability $|P_N| / |F_N|$ that a uniformly random Secret Santa configuration on $N$
participants contains at least one mutual gift-exchange pair. -/
noncomputable def secretSantaPairProb (N : ℕ) : ℝ :=
  ((twoCycleDerangements N).card : ℝ) / (numDerangements N : ℝ)

theorem secretSantaPairProb_def (N : ℕ) :
    secretSantaPairProb N = ((twoCycleDerangements N).card : ℝ) / (numDerangements N : ℝ) := by
  unfold secretSantaPairProb; rfl

/-- The probability $|P_N^k| / |F_N|$ that a uniformly random Secret Santa configuration on $N$
participants contains exact $k$ mutual gift-exchange pairs. -/
noncomputable def secretSantaExactPairsProb (N k : ℕ) : ℝ :=
  ((exactTwoCycleDerangements N k).card : ℝ) / (numDerangements N : ℝ)

theorem secretSantaExactPairsProb_def (N k : ℕ) :
    secretSantaExactPairsProb N k =
      ((exactTwoCycleDerangements N k).card : ℝ) / (numDerangements N : ℝ) := by
  unfold secretSantaExactPairsProb; rfl

theorem secretSantaExactPairsProb_nonneg (N k : ℕ) :
    0 ≤ secretSantaExactPairsProb N k := by
  rw [secretSantaExactPairsProb_def]
  positivity

theorem secretSantaExactPairsProb_of_lt {N k : ℕ} (hk : N < 2 * k) :
    secretSantaExactPairsProb N k = 0 := by
  rw [secretSantaExactPairsProb_def, card_exactTwoCycleDerangements_of_lt hk]
  simp

theorem sum_secretSantaExactPairsProb {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range (N / 2 + 1), secretSantaExactPairsProb N k = 1 := by
  simp_rw [secretSantaExactPairsProb_def]
  rw [← Finset.sum_div]
  have hsum : ∑ k ∈ Finset.range (N / 2 + 1), ((exactTwoCycleDerangements N k).card : ℝ) =
      (numDerangements N : ℝ) := by
    exact_mod_cast sum_card_exactTwoCycleDerangements N
  have hpos : (numDerangements N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDerangements_pos_of_two_le hN))
  rw [hsum, div_self hpos]

theorem tsum_secretSantaExactPairsProb {N : ℕ} (hN : 2 ≤ N) :
    ∑' k : ℕ, secretSantaExactPairsProb N k = 1 := by
  rw [tsum_eq_sum (s := Finset.range (N / 2 + 1)) fun k hk ↦ ?_,
    sum_secretSantaExactPairsProb hN]
  rw [Finset.mem_range] at hk
  exact secretSantaExactPairsProb_of_lt (by omega)

private lemma card_permsCycleLengthsGeThree_le_numDerangements (N : ℕ) :
    (permsCycleLengthsGeThree N).card ≤ numDerangements N := by
  rw [permsCycleLengthsGeThree_eq_exactTwoCycleDerangements_zero, ← card_secretSantaConfigs,
    exactTwoCycleDerangements_def]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Relative proportion formula $|P_N| / |F_N| = 1 - g_{\ge 3}(N) / |F_N|$ for $N \ge 2$
(`arXiv:2003.06269v1`, Section III.C, Eq. (26)). -/
theorem secretSantaPairProb_eq_one_sub {N : ℕ} (hN : 2 ≤ N) :
    secretSantaPairProb N =
      1 - ((permsCycleLengthsGeThree N).card : ℝ) / (numDerangements N : ℝ) := by
  rw [secretSantaPairProb_def, card_twoCycleDerangements_eq_numDerangements_sub,
    Nat.cast_sub (card_permsCycleLengthsGeThree_le_numDerangements N), sub_div]
  have hpos : (numDerangements N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDerangements_pos_of_two_le hN))
  rw [div_self hpos]

end RelativeProportion

/-! ### Section III.C & Section IV: Asymptotic Probabilities (Eq. (28)) -/

section Asymptotics

private noncomputable def seqA (m : ℕ) : ℝ := (-1 : ℝ) ^ m / (m.factorial : ℝ)

private noncomputable def seqB (j : ℕ) : ℝ :=
  if Even j then (-1 : ℝ) ^ (j / 2) / (((j / 2).factorial : ℝ) * (2 : ℝ) ^ (j / 2)) else 0

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_even_seq (f : ℕ → ℝ) (L : ℝ) (hf : HasSum f L) :
    HasSum (fun j : ℕ ↦ if Even j then f (j / 2) else 0) L := by
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) :=
    fun _ _ h ↦ Nat.mul_left_cancel (by decide) h
  have h0 : ∀ j ∉ Set.range (fun r : ℕ ↦ 2 * r), (if Even j then f (j / 2) else 0) = 0 := by
    intro j hj
    exact ite_eq_right fun hev ↦ by
      obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hev; exact hj ⟨r, rfl⟩
  rw [← Function.Injective.hasSum_iff hinj h0]
  have hcomp : (fun j : ℕ ↦ if Even j then f (j / 2) else 0) ∘ (fun r : ℕ ↦ 2 * r) = f := by
    ext r
    simp only [Function.comp_apply, ite_eq_left (even_two.mul_right r),
      Nat.mul_div_cancel_left r (by decide : 0 < 2)]
  rwa [hcomp]

private lemma hasSum_seqA : HasSum seqA (Real.exp (-1 : ℝ)) := hasSum_pow_div_factorial (-1 : ℝ)

private lemma hasSum_norm_seqA : HasSum (fun m ↦ ‖seqA m‖) (Real.exp 1) := by
  have h : (fun m ↦ ‖seqA m‖) = fun m ↦ (1 : ℝ) ^ m / (m.factorial : ℝ) := by
    ext m; rw [seqA, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, Nat.abs_cast]
  rw [h]; exact hasSum_pow_div_factorial (1 : ℝ)

private lemma hasSum_seqB : HasSum seqB (Real.exp (-1 / 2 : ℝ)) := by
  have hrew : seqB = fun j : ℕ ↦
      if Even j then (-1 / 2 : ℝ) ^ (j / 2) / ((j / 2).factorial : ℝ) else 0 := by
    ext j; rw [seqB]
    by_cases hj : Even j
    · rw [ite_eq_left hj, ite_eq_left hj, div_pow]
      have h2 : (2 : ℝ) ^ (j / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hrf : ((j / 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    · rw [ite_eq_right hj, ite_eq_right hj]
  rw [hrew]; exact hasSum_even_seq _ _ (hasSum_pow_div_factorial (-1 / 2 : ℝ))

private lemma hasSum_norm_seqB : HasSum (fun j ↦ ‖seqB j‖) (Real.exp (1 / 2 : ℝ)) := by
  have hrew : (fun j ↦ ‖seqB j‖) = fun j : ℕ ↦
      if Even j then (1 / 2 : ℝ) ^ (j / 2) / ((j / 2).factorial : ℝ) else 0 := by
    ext j; rw [seqB]
    by_cases hj : Even j
    · rw [ite_eq_left hj, ite_eq_left hj, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one,
        one_pow, abs_of_pos (by positivity : (0 : ℝ) < ((j / 2).factorial : ℝ) * (2 : ℝ) ^ (j / 2)),
        div_pow, one_pow]
      have h2 : (2 : ℝ) ^ (j / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hrf : ((j / 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    · rw [ite_eq_right hj, ite_eq_right hj, norm_zero]
  rw [hrew]; exact hasSum_even_seq _ _ (hasSum_pow_div_factorial (1 / 2 : ℝ))

private def antidiagEquiv : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ where
  toFun p := p.2.1
  invFun q := ⟨q.1 + q.2, ⟨q, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := fun ⟨_, ⟨⟨_, _⟩, h⟩⟩ ↦ by obtain rfl := Finset.mem_antidiagonal.mp h; rfl
  right_inv _ := rfl

private lemma hasSum_antidiagonal_of_summable_norm {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable fun m ↦ ‖f m‖) (hgn : Summable fun j ↦ ‖g j‖) :
    HasSum (fun k ↦ ∑ p ∈ Finset.antidiagonal k, f p.1 * g p.2) (a * b) := by
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖f p.1 * g p.2‖ := by
    simp_rw [norm_mul]; exact hfn.mul_of_nonneg hgn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (a * b) := hf.mul hg hprod_norm.of_norm
  refine ((Equiv.hasSum_iff antidiagEquiv).mpr hprod).sigma fun k ↦ ?_
  rw [← Finset.sum_coe_sort (Finset.antidiagonal k) (fun p ↦ f p.1 * g p.2)]
  exact hasSum_fintype fun c : Finset.antidiagonal k ↦ f c.1.1 * g c.1.2

private lemma hasSum_cauchy_seqA_seqB :
    HasSum (fun k ↦ ∑ p ∈ Finset.antidiagonal k, seqA p.1 * seqB p.2)
      (Real.exp (-3 / 2 : ℝ)) := by
  have hprod := hasSum_antidiagonal_of_summable_norm
    hasSum_seqA hasSum_seqB hasSum_norm_seqA.summable hasSum_norm_seqB.summable
  have hval : Real.exp (-1 : ℝ) * Real.exp (-1 / 2 : ℝ) = Real.exp (-3 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rwa [hval] at hprod

private lemma card_permsCycleLengthsGeThree_div_factorial_eq_sum (N : ℕ) :
    ((permsCycleLengthsGeThree N).card : ℝ) / (N.factorial : ℝ) =
      ∑ k ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal k, seqA p.1 * seqB p.2 := by
  have hq : ((permsCycleLengthsGeThree N).card : ℝ) =
      (N.factorial : ℝ) *
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
          if Even j then
            (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ (j / 2) /
              (((k - j).factorial : ℝ) * ((j / 2).factorial : ℝ) * (2 : ℝ) ^ (j / 2))
          else 0 := by
    have h := congrArg (Rat.cast (K := ℝ)) (card_permsCycleLengthsGeThree_eq_double_sum N)
    simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)),
      Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero] at h
    exact h
  have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [hq, mul_div_cancel_left₀ _ hNf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ seqA a * seqB b) k,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.succ_sub_one, Nat.sub_sub_self hjk, seqA, seqB]
  split_ifs <;> ring

/-- Asymptotic density $\lim_{N \to \infty} g_{\ge 3}(N) / N! = e^{-3/2}$ of permutations with all
cycle lengths at least $3$. -/
theorem tendsto_card_permsCycleLengthsGeThree_div_factorial :
    Tendsto (fun N ↦ ((permsCycleLengthsGeThree N).card : ℝ) / (N.factorial : ℝ))
      atTop (nhds (Real.exp (-3 / 2 : ℝ))) := by
  simp_rw [card_permsCycleLengthsGeThree_div_factorial_eq_sum]
  exact hasSum_cauchy_seqA_seqB.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Asymptotic probability $\lim_{N \to \infty} |P_N| / |F_N| = 1 - e^{-1/2}$ of having at least
one mutual gift-exchange pair (`arXiv:2003.06269v1`, Section III.C, Eq. (28)). -/
theorem tendsto_secretSantaPairProb :
    Tendsto secretSantaPairProb atTop (nhds (1 - Real.exp (-1 / 2 : ℝ))) := by
  have hratio : Tendsto
      (fun N ↦ ((permsCycleLengthsGeThree N).card : ℝ) / (numDerangements N : ℝ))
      atTop (nhds (Real.exp (-1 / 2 : ℝ))) := by
    have hdiv := tendsto_card_permsCycleLengthsGeThree_div_factorial.div
      numDerangements_tendsto_inv_e (Real.exp_ne_zero (-1))
    have hval : Real.exp (-3 / 2 : ℝ) / Real.exp (-1 : ℝ) = Real.exp (-1 / 2 : ℝ) := by
      rw [← Real.exp_sub]; congr 1; norm_num
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    simp only [Pi.div_apply]
    have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    field_simp
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (secretSantaPairProb_eq_one_sub hN).symm

private lemma two_pow_mul_factorial_dvd_two_mul_factorial (k : ℕ) :
    2 ^ k * k.factorial ∣ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ m ihm =>
    have hstep : 2 ^ (m + 1) * (m + 1).factorial = (2 * m + 2) * (2 ^ m * m.factorial) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have hfac : (2 * (m + 1)).factorial =
        (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m, Nat.factorial_succ, Nat.factorial_succ]
    rw [hstep, hfac]; exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right ihm _)

/-- Asymptotic Poisson($1/2$) point-mass limit
$\lim_{N \to \infty} |P_N^k| / |F_N| = (1/2)^k e^{-1/2} / k!$ (`arXiv:2003.06269v1`,
Section IV, line 253). -/
theorem tendsto_secretSantaExactPairsProb (k : ℕ) :
    Tendsto (fun N ↦ secretSantaExactPairsProb N k)
      atTop (nhds ((1 / 2 : ℝ) ^ k * Real.exp (-1 / 2 : ℝ) / (k.factorial : ℝ))) := by
  have hshift : Tendsto
      (fun N ↦ ((permsCycleLengthsGeThree (N - 2 * k)).card : ℝ) /
        ((N - 2 * k).factorial : ℝ))
      atTop (nhds (Real.exp (-3 / 2 : ℝ))) :=
    tendsto_card_permsCycleLengthsGeThree_div_factorial.comp (tendsto_sub_atTop_nat (2 * k))
  have hdiv := hshift.div numDerangements_tendsto_inv_e (Real.exp_ne_zero (-1))
  have hscale := (tendsto_const_nhds (x := (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)))).mul hdiv
  have hval :
      ((1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
          (Real.exp (-3 / 2 : ℝ) / Real.exp (-1 : ℝ)) =
        (1 / 2 : ℝ) ^ k * Real.exp (-1 / 2 : ℝ) / (k.factorial : ℝ) := by
    rw [← Real.exp_sub]
    have hsub : (-3 / 2 : ℝ) - (-1 : ℝ) = -1 / 2 := by norm_num
    rw [hsub, div_pow, one_pow]; ring
  rw [hval] at hscale
  refine hscale.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 * k))] with N hN
  simp only [Pi.div_apply]
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNk : 2 * k ≤ N := le_trans (le_max_right _ _) hN
  rw [secretSantaExactPairsProb_def, card_exactTwoCycleDerangements_of_two_mul_le hNk]
  have hdvd : (N - 2 * k).factorial * 2 ^ k * k.factorial ∣ N.factorial := by
    have hmul : (N - 2 * k).factorial * (2 * k).factorial ∣ N.factorial := by
      refine ⟨N.choose (2 * k), ?_⟩
      calc
        N.factorial = N.choose (2 * k) * (2 * k).factorial * (N - 2 * k).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hNk).symm
        _ = (N - 2 * k).factorial * (2 * k).factorial * N.choose (2 * k) := by ring
    rw [mul_assoc]
    exact dvd_trans (mul_dvd_mul_left _ (two_pow_mul_factorial_dvd_two_mul_factorial k)) hmul
  rw [Nat.cast_mul, Nat.cast_div hdvd (by positivity)]
  push_cast
  have h1 : (((N - 2 * k).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have h3 : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h4 : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have h5 : (numDerangements N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDerangements_pos_of_two_le hN2))
  field_simp

private lemma exp_neg_half_bounds (lo hi : ℝ) (hlo_pos : 0 < lo) (hhi_pos : 0 < hi)
    (hlo_sq : lo * lo < 2.7182818283) (hhi_sq : 2.7182818286 < hi * hi) :
    1 / hi < Real.exp (-1 / 2 : ℝ) ∧ Real.exp (-1 / 2 : ℝ) < 1 / lo := by
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hlt : Real.exp (1 / 2 : ℝ) < hi := by
    by_contra hge; push Not at hge
    have hmul := mul_self_le_mul_self (le_of_lt hhi_pos) hge
    linarith [Real.exp_one_lt_d9]
  have hgt : lo < Real.exp (1 / 2 : ℝ) := by
    by_contra hle; push Not at hle
    have hmul := mul_self_le_mul_self (le_of_lt hpos) hle
    linarith [Real.exp_one_gt_d9]
  have hneg : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; norm_num
  rw [hneg, ← one_div]
  exact ⟨one_div_lt_one_div_of_lt hpos hlt, one_div_lt_one_div_of_lt hlo_pos hgt⟩

/-- Numerical approximation $(1/2)^3 e^{-1/2} / 3! \approx 0.013$ for the limiting probability
of exactly $3$ pairs (`arXiv:2003.06269v1`, Section IV, line 255). -/
theorem three_pairs_asymptotic_approx :
    |(1 / 2 : ℝ) ^ 3 * Real.exp (-1 / 2 : ℝ) / ((3 : ℕ).factorial : ℝ) - (13 / 1000 : ℝ)| <
      (1 / 1000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_neg_half_bounds 1.6487 1.6488
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac, abs_lt]; constructor <;> linarith

end Asymptotics

/-! ### Section IV: Constructive Skorokhod Representation and Moment Convergence -/

section SkorokhodAndMoments

/-- The standard unit probability space $(0, 1]$ equipped with restricted Lebesgue measure. -/
abbrev UnitProbSpace := Set.Ioc (0 : ℝ) 1

/-- Restricted Lebesgue probability measure on $(0, 1]$. -/
noncomputable def unitProbMeasure : Measure UnitProbSpace :=
  Measure.comap Subtype.val (volume.restrict (Set.Ioc 0 1))

theorem unitProbMeasure_def :
    unitProbMeasure = Measure.comap Subtype.val (volume.restrict (Set.Ioc 0 1)) := by
  unfold unitProbMeasure; rfl

private lemma unitProbMeasure_preimage_eq {A : Set ℝ} (hA : MeasurableSet A) :
    unitProbMeasure {ω : UnitProbSpace | ω.1 ∈ A} = volume (A ∩ Set.Ioc 0 1) := by
  have hpre : {ω : UnitProbSpace | ω.1 ∈ A} = Subtype.val ⁻¹' A := rfl
  have hm : MeasurableSet (Subtype.val ⁻¹' A : Set UnitProbSpace) := measurable_subtype_coe hA
  have himg : MeasurableSet ((Subtype.val : UnitProbSpace → ℝ) '' (Subtype.val ⁻¹' A)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hm
  rw [hpre, unitProbMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hs)
      _ hm,
    Measure.restrict_apply (μ := volume) (s := Set.Ioc 0 1) himg, Subtype.image_preimage_coe,
    Set.inter_comm (Set.Ioc 0 1) A, Set.inter_assoc, Set.inter_self]

instance instIsProbabilityMeasureUnitProbMeasure : IsProbabilityMeasure unitProbMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set UnitProbSpace) = {ω : UnitProbSpace | ω.1 ∈ Set.univ} := rfl
    rw [huniv, unitProbMeasure_preimage_eq MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    norm_num

private lemma unitProbMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitProbMeasure {ω : UnitProbSpace | ω.1 ∈ Set.Ioc a b} = ENNReal.ofReal (b - a) := by
  rw [unitProbMeasure_preimage_eq measurableSet_Ioc]
  have hinter : Set.Ioc a b ∩ Set.Ioc 0 1 = Set.Ioc a b :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb)
  rw [hinter, Real.volume_Ioc]

private noncomputable def pmfCdf (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), p j

private noncomputable def pmfCdfLt (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, p j

private lemma pmfCdf_eq_pmfCdfLt_add (p : ℕ → ℝ) (k : ℕ) :
    pmfCdf p k = pmfCdfLt p k + p k := by
  rw [pmfCdf, pmfCdfLt, Finset.sum_range_succ]

private lemma pmfCdf_mono {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) : Monotone (pmfCdf p) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hp _

private lemma pmfCdfLt_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (k : ℕ) : 0 ≤ pmfCdfLt p k :=
  Finset.sum_nonneg fun _ _ ↦ hp _

private lemma pmfCdf_le_one {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) (k : ℕ) :
    pmfCdf p k ≤ 1 := by
  rw [← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum _ (fun _ _ ↦ hp _)

private noncomputable def quantileImpl (p : ℕ → ℝ) (ω : UnitProbSpace) : ℕ :=
  @dite _ (∃ k : ℕ, ω.1 ≤ pmfCdf p k) (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0)

private lemma exists_le_pmfCdf_of_lt_one {p : ℕ → ℝ} (hsum : HasSum p 1) {u : ℝ} (hu : u < 1) :
    ∃ k : ℕ, u ≤ pmfCdf p k := by
  have ht : Tendsto (pmfCdf p) atTop (nhds 1) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (ht.eventually (eventually_gt_nhds hu)).exists
  exact ⟨k, le_of_lt hk⟩

private lemma quantileImpl_le_iff {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {ω : UnitProbSpace} (hex : ∃ k : ℕ, ω.1 ≤ pmfCdf p k) (k : ℕ) :
    quantileImpl p ω ≤ k ↔ ω.1 ≤ pmfCdf p k := by
  rw [quantileImpl, dite_eq_left hex]
  refine ⟨fun hle ↦ le_trans (Nat.find_spec hex) (pmfCdf_mono hp hle),
    fun hk ↦ Nat.find_min' hex hk⟩

private lemma quantileImpl_eq_iff_mem_Ioc {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    {ω : UnitProbSpace} (hex : ∃ k : ℕ, ω.1 ≤ pmfCdf p k) (k : ℕ) :
    quantileImpl p ω = k ↔ ω.1 ∈ Set.Ioc (pmfCdfLt p k) (pmfCdf p k) := by
  cases k with
  | zero =>
    rw [Nat.le_zero.symm, quantileImpl_le_iff hp hex 0, Set.mem_Ioc, pmfCdfLt,
      Finset.range_zero, Finset.sum_empty]
    exact ⟨fun h ↦ ⟨ω.2.1, h⟩, fun h ↦ h.2⟩
  | succ m =>
    have heq : quantileImpl p ω = m + 1 ↔
        ¬ (quantileImpl p ω ≤ m) ∧ quantileImpl p ω ≤ m + 1 := by omega
    rw [heq, quantileImpl_le_iff hp hex m, quantileImpl_le_iff hp hex (m + 1),
      not_le, Set.mem_Ioc, pmfCdfLt, pmfCdf]

/-- Constructive discrete random variable $X_N$ on `UnitProbSpace` having the exact distribution
$k \mapsto |P_N^k| / |F_N|$ for $N \ge 2$. -/
noncomputable def pairCountRV (N : ℕ) (ω : UnitProbSpace) : ℕ :=
  quantileImpl (secretSantaExactPairsProb N) ω

/-- Constructive limiting Poisson($1/2$) random variable $X$ on `UnitProbSpace`. -/
noncomputable def poissonHalfRV (ω : UnitProbSpace) : ℕ :=
  quantileImpl (fun k ↦ (poissonMeasure (1 / 2 : NNReal)).real {k}) ω

private lemma card_permsCycleLengthsGeThree_zero :
    (permsCycleLengthsGeThree 0).card = 1 := by
  have huniv : permsCycleLengthsGeThree 0 = Finset.univ := by
    ext σ
    simp only [mem_permsCycleLengthsGeThree_iff, Finset.mem_univ, iff_true]
    have h1 : σ = 1 := Subsingleton.elim σ 1
    subst h1
    refine ⟨fun x ↦ Fin.elim0 x, fun c hc ↦ ?_⟩
    simp at hc
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma card_permsCycleLengthsGeThree_one :
    (permsCycleLengthsGeThree 1).card = 0 := by
  have hle := card_permsCycleLengthsGeThree_le_numDerangements 1
  simp only [numDerangements_one, nonpos_iff_eq_zero] at hle
  exact hle

private lemma hasSum_secretSantaExactPairsProb {N : ℕ} (hN : 2 ≤ N) :
    HasSum (secretSantaExactPairsProb N) 1 := by
  rw [← tsum_secretSantaExactPairsProb hN]
  refine Summable.hasSum (summable_of_ne_finset_zero (s := Finset.range (N / 2 + 1)) fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  exact secretSantaExactPairsProb_of_lt (by omega)

private lemma hasSum_poissonHalf_real :
    HasSum (fun k ↦ (poissonMeasure (1 / 2 : NNReal)).real {k}) 1 := by
  have h := hasSum_one_poissonMeasure (1 / 2 : NNReal)
  refine h.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]

private lemma poissonHalf_real_pos (k : ℕ) :
    0 < (poissonMeasure (1 / 2 : NNReal)).real {k} :=
  poissonMeasure_real_singleton_pos k (by norm_num)

private lemma exists_le_pmfCdf_secretSanta_of_ne_one {N : ℕ} (hN : N ≠ 1) (ω : UnitProbSpace) :
    ∃ m, ω.1 ≤ pmfCdf (secretSantaExactPairsProb N) m := by
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨0, ?_⟩
    rw [pmfCdf, Finset.range_one, Finset.sum_singleton, secretSantaExactPairsProb_def,
      card_exactTwoCycleDerangements_zero, card_permsCycleLengthsGeThree_zero]
    simp only [Nat.cast_one, numDerangements_zero, div_one]
    exact ω.2.2
  · have hN2 : 2 ≤ N := by omega
    exact ⟨N / 2, by
      have h1 : pmfCdf (secretSantaExactPairsProb N) (N / 2) = 1 :=
        sum_secretSantaExactPairsProb hN2
      rw [h1]
      exact ω.2.2⟩

private lemma pairCountRV_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1) (ω : UnitProbSpace) :
    pairCountRV N ω = 0 := by
  interval_cases N
  · rw [Nat.le_zero.symm, pairCountRV,
      quantileImpl_le_iff (secretSantaExactPairsProb_nonneg 0)
        (exists_le_pmfCdf_secretSanta_of_ne_one (by decide) ω),
      pmfCdf, Finset.range_one, Finset.sum_singleton, secretSantaExactPairsProb_def,
      card_exactTwoCycleDerangements_zero, card_permsCycleLengthsGeThree_zero]
    simp only [Nat.cast_one, numDerangements_zero, div_one]
    exact ω.2.2
  · have hno : ¬ ∃ k : ℕ, ω.1 ≤ pmfCdf (secretSantaExactPairsProb 1) k := by
      rintro ⟨k, hk⟩
      have hzero : pmfCdf (secretSantaExactPairsProb 1) k = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [secretSantaExactPairsProb_def, numDerangements_one]
        simp
      linarith [ω.2.1]
    rw [pairCountRV, quantileImpl, dite_eq_right hno]

private lemma pairCountRV_le_half {N : ℕ} (hN : 2 ≤ N) (ω : UnitProbSpace) :
    pairCountRV N ω ≤ N / 2 := by
  rw [pairCountRV, quantileImpl_le_iff (secretSantaExactPairsProb_nonneg N)
    (exists_le_pmfCdf_secretSanta_of_ne_one (by omega) ω)]
  have h1 : pmfCdf (secretSantaExactPairsProb N) (N / 2) = 1 := sum_secretSantaExactPairsProb hN
  rw [h1]
  exact ω.2.2

/-- Exact finite-sample law $\mathbb{P}(X_N = k) = |P_N^k| / |F_N|$ for $N \ge 2$. -/
theorem unitProbMeasure_pairCountRV_eq {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    unitProbMeasure {ω : UnitProbSpace | pairCountRV N ω = k} =
      ENNReal.ofReal (secretSantaExactPairsProb N k) := by
  have hset : {ω : UnitProbSpace | pairCountRV N ω = k} =
      {ω : UnitProbSpace | ω.1 ∈ Set.Ioc
        (pmfCdfLt (secretSantaExactPairsProb N) k) (pmfCdf (secretSantaExactPairsProb N) k)} := by
    ext ω
    rw [Set.mem_ofPred_eq, pairCountRV,
      quantileImpl_eq_iff_mem_Ioc (secretSantaExactPairsProb_nonneg N)
        (exists_le_pmfCdf_secretSanta_of_ne_one (by omega) ω)]
    rfl
  rw [hset, unitProbMeasure_Ioc (pmfCdfLt_nonneg (secretSantaExactPairsProb_nonneg N) k)
    (pmfCdf_le_one (secretSantaExactPairsProb_nonneg N) (hasSum_secretSantaExactPairsProb hN) k),
    pmfCdf_eq_pmfCdfLt_add, add_sub_cancel_left]

/-- Exact Poisson($1/2$) law $\mathbb{P}(X = k) = \mathrm{Po}(1/2)\{k\}$ for the limiting
random variable `poissonHalfRV`. -/
theorem unitProbMeasure_poissonHalfRV_eq (k : ℕ) :
    unitProbMeasure {ω : UnitProbSpace | poissonHalfRV ω = k} =
      poissonMeasure (1 / 2 : NNReal) {k} := by
  let p : ℕ → ℝ := fun j ↦ (poissonMeasure (1 / 2 : NNReal)).real {j}
  have hp : ∀ j, 0 ≤ p j := fun _ ↦ measureReal_nonneg
  have hnull : unitProbMeasure {ω : UnitProbSpace | ω.1 = 1} = 0 := by
    have hpre : {ω : UnitProbSpace | ω.1 = 1} = {ω : UnitProbSpace | ω.1 ∈ ({1} : Set ℝ)} := rfl
    rw [hpre, unitProbMeasure_preimage_eq (measurableSet_singleton 1),
      Set.singleton_inter_of_mem (Set.right_mem_Ioc.mpr zero_lt_one), measure_singleton]
  have hae : {ω : UnitProbSpace | poissonHalfRV ω = k} =ᵐ[unitProbMeasure]
      {ω : UnitProbSpace | ω.1 ∈ Set.Ioc (pmfCdfLt p k) (pmfCdf p k)} := by
    have hae_ne : ∀ᵐ ω ∂unitProbMeasure, ω.1 ≠ 1 := by
      rw [ae_iff]
      convert hnull using 2
      ext ω
      simp
    rw [MeasureTheory.ae_eq_set]
    have hiff : ∀ᵐ ω ∂unitProbMeasure,
        poissonHalfRV ω = k ↔ ω.1 ∈ Set.Ioc (pmfCdfLt p k) (pmfCdf p k) := by
      refine hae_ne.mono fun ω hne1 ↦ ?_
      have hlt1 : ω.1 < 1 := lt_of_le_of_ne ω.2.2 hne1
      have hex : ∃ m, ω.1 ≤ pmfCdf p m := exists_le_pmfCdf_of_lt_one hasSum_poissonHalf_real hlt1
      exact quantileImpl_eq_iff_mem_Ioc hp hex k
    constructor
    · refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hiff)
      rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hω
      rw [Set.mem_ofPred_eq]
      exact fun h ↦ hω.2 (h.mp hω.1)
    · refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hiff)
      rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hω
      rw [Set.mem_ofPred_eq]
      exact fun h ↦ hω.2 (h.mpr hω.1)
  rw [measure_congr hae,
    unitProbMeasure_Ioc (pmfCdfLt_nonneg hp k) (pmfCdf_le_one hp hasSum_poissonHalf_real k),
    pmfCdf_eq_pmfCdfLt_add, add_sub_cancel_left, poissonMeasure_singleton]
  congr 1
  exact poissonMeasure_real_singleton (1 / 2 : NNReal) k

theorem measurable_pairCountRV (N : ℕ) : Measurable (pairCountRV N) := by
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hN1 : N = 1
  · subst hN1
    have hpre : pairCountRV 1 ⁻¹' {k} = {ω : UnitProbSpace | (0 : ℕ) = k} := by
      ext ω
      simp [pairCountRV_eq_zero_of_le_one le_rfl ω]
    rw [hpre]
    by_cases hk : (0 : ℕ) = k
    · subst hk; simp
    · simp [hk]
  · have hpre : pairCountRV N ⁻¹' {k} =
        {ω : UnitProbSpace | ω.1 ∈ Set.Ioc
          (pmfCdfLt (secretSantaExactPairsProb N) k) (pmfCdf (secretSantaExactPairsProb N) k)} := by
      ext ω
      rw [Set.mem_preimage, Set.mem_singleton_iff, pairCountRV,
        quantileImpl_eq_iff_mem_Ioc (secretSantaExactPairsProb_nonneg N)
          (exists_le_pmfCdf_secretSanta_of_ne_one hN1 ω)]
      rfl
    rw [hpre]
    exact measurable_subtype_coe measurableSet_Ioc

theorem measurable_poissonHalfRV : Measurable poissonHalfRV := by
  refine measurable_to_countable' fun k ↦ ?_
  let p : ℕ → ℝ := fun j ↦ (poissonMeasure (1 / 2 : NNReal)).real {j}
  have hp : ∀ j, 0 ≤ p j := fun _ ↦ measureReal_nonneg
  have hsplit : poissonHalfRV ⁻¹' {k} =
      ({ω : UnitProbSpace | ω.1 < 1} ∩
        {ω : UnitProbSpace | ω.1 ∈ Set.Ioc (pmfCdfLt p k) (pmfCdf p k)}) ∪
      ({ω : UnitProbSpace | ω.1 = 1} ∩
        {ω : UnitProbSpace | (if 0 = k then True else False)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    by_cases h1 : ω.1 = 1
    · simp only [h1, true_and]
      have hno : ¬ ∃ m, (1 : ℝ) ≤ pmfCdf p m := by
        rintro ⟨m, hm⟩
        have hlt1 := pmfCdf_le_one hp hasSum_poissonHalf_real (m + 1)
        have hstep := pmfCdf_eq_pmfCdfLt_add p (m + 1)
        have hpos := poissonHalf_real_pos (m + 1)
        have hprev : pmfCdfLt p (m + 1) = pmfCdf p m := rfl
        linarith
      rw [poissonHalfRV, quantileImpl, h1, dite_eq_right hno]
      split_ifs with hk <;> simp [hk]
    · have hlt : ω.1 < 1 := lt_of_le_of_ne ω.2.2 h1
      simp only [hlt, true_and, h1, false_and, or_false]
      have hex := exists_le_pmfCdf_of_lt_one hasSum_poissonHalf_real hlt
      exact quantileImpl_eq_iff_mem_Ioc hp hex k
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · exact ((isOpen_Iio (a := (1 : ℝ))).measurableSet.preimage measurable_subtype_coe).inter
      (measurableSet_Ioc.preimage measurable_subtype_coe)
  · refine ((measurableSet_singleton (1 : ℝ)).preimage measurable_subtype_coe).inter ?_
    split_ifs <;> simp

theorem map_poissonHalfRV_unitProbMeasure :
    Measure.map poissonHalfRV unitProbMeasure = poissonMeasure (1 / 2 : NNReal) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply measurable_poissonHalfRV (measurableSet_singleton k)]
  exact unitProbMeasure_poissonHalfRV_eq k

/-- Constructive Skorokhod representation (`arXiv:2003.06269v1`, Section IV, line 257):
$X_N(\omega) \to X(\omega)$ as $N \to \infty$ for `unitProbMeasure`-almost every
$\omega \in (0, 1]$. -/
theorem ae_tendsto_pairCountRV :
    ∀ᵐ ω ∂unitProbMeasure, Tendsto (fun N ↦ pairCountRV N ω) atTop (nhds (poissonHalfRV ω)) := by
  let p : ℕ → ℝ := fun j ↦ (poissonMeasure (1 / 2 : NNReal)).real {j}
  have hp : ∀ j, 0 ≤ p j := fun _ ↦ measureReal_nonneg
  let jumpSet : Set ℝ := insert (1 : ℝ) (Set.range (pmfCdf p))
  have hcount : jumpSet.Countable := (Set.countable_range _).insert (1 : ℝ)
  have hnull : unitProbMeasure {ω : UnitProbSpace | ω.1 ∈ jumpSet} = 0 := by
    rw [unitProbMeasure_preimage_eq hcount.measurableSet]
    exact measure_mono_null Set.inter_subset_left (hcount.measure_zero volume)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hnull
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  have hne1 : ω.1 ≠ 1 := fun h1 ↦ hnot (Or.inl h1)
  have hlt1 : ω.1 < 1 := lt_of_le_of_ne ω.2.2 hne1
  have hne_cdf : ∀ k : ℕ, ω.1 ≠ pmfCdf p k := fun k hk ↦ hnot (Or.inr ⟨k, hk.symm⟩)
  have hex_inf := exists_le_pmfCdf_of_lt_one hasSum_poissonHalf_real hlt1
  have hmem0 : ω.1 ∈ Set.Ioc (pmfCdfLt p (poissonHalfRV ω)) (pmfCdf p (poissonHalfRV ω)) :=
    (quantileImpl_eq_iff_mem_Ioc hp hex_inf (poissonHalfRV ω)).mp rfl
  have hupper : ω.1 < pmfCdf p (poissonHalfRV ω) :=
    lt_of_le_of_ne hmem0.2 (hne_cdf (poissonHalfRV ω))
  have hterm_tendsto : ∀ j : ℕ,
      Tendsto (fun N ↦ secretSantaExactPairsProb N j) atTop (nhds (p j)) := by
    intro j
    have hj := tendsto_secretSantaExactPairsProb j
    have heq : p j = (1 / 2 : ℝ) ^ j * Real.exp (-1 / 2 : ℝ) / (j.factorial : ℝ) := by
      dsimp only [p]
      rw [poissonMeasure_real_singleton]
      norm_num
      ring
    rwa [heq]
  have hcdf_tendsto : ∀ k : ℕ,
      Tendsto (fun N ↦ pmfCdf (secretSantaExactPairsProb N) k) atTop (nhds (pmfCdf p k)) := by
    intro k
    induction k with
    | zero =>
      simpa [pmfCdf] using hterm_tendsto 0
    | succ m ihm =>
      simpa [pmfCdf, Finset.sum_range_succ] using ihm.add (hterm_tendsto (m + 1))
  have hev_eq : ∀ᶠ N in atTop, pairCountRV N ω = poissonHalfRV ω := by
    have hev2 : ∀ᶠ N in atTop, N ≠ 1 :=
      (eventually_ge_atTop 2).mono fun _ h ↦ by omega
    have hev_hi : ∀ᶠ N in atTop, ω.1 ≤ pmfCdf (secretSantaExactPairsProb N) (poissonHalfRV ω) := by
      filter_upwards [(hcdf_tendsto (poissonHalfRV ω)).eventually (eventually_gt_nhds hupper)]
        with N hN
      exact le_of_lt hN
    rcases hk₀ : poissonHalfRV ω with _ | m
    · filter_upwards [hev2, hev_hi] with N hN1 hhi
      rw [hk₀] at hhi
      rw [Nat.le_zero.symm, pairCountRV,
        quantileImpl_le_iff (secretSantaExactPairsProb_nonneg N)
          (exists_le_pmfCdf_secretSanta_of_ne_one hN1 ω)]
      exact hhi
    · have hlower : pmfCdf p m < ω.1 := by
        have hlt := hmem0.1
        rw [hk₀, pmfCdfLt] at hlt
        exact hlt
      have hev_lo : ∀ᶠ N in atTop, pmfCdf (secretSantaExactPairsProb N) m < ω.1 :=
        (hcdf_tendsto m).eventually (eventually_lt_nhds hlower)
      filter_upwards [hev2, hev_hi, hev_lo] with N hN1 hhi hlo
      rw [hk₀] at hhi
      rw [pairCountRV, quantileImpl_eq_iff_mem_Ioc (secretSantaExactPairsProb_nonneg N)
        (exists_le_pmfCdf_secretSanta_of_ne_one hN1 ω), Set.mem_Ioc, pmfCdfLt]
      exact ⟨hlo, hhi⟩
  exact hω (tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm))

private lemma one_third_factorial_le_numDerangements {N : ℕ} (hN : 2 ≤ N) :
    (N.factorial : ℝ) / 3 ≤ (numDerangements N : ℝ) := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · simp [numDerangements]
    norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN3) with rfl | hN4
  · simp [numDerangements]
    norm_num
  have hrem := abs_derangementRemainder_lt_inv_succ N
  rw [derangementRemainder_def, abs_lt] at hrem
  have hN1 : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
  have hinv : 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) hN1
  have hfac24 : (24 : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast (show (4 : ℕ).factorial ≤ N.factorial from Nat.factorial_le (by omega))
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hdiv : (N.factorial : ℝ) / 2.72 ≤ (N.factorial : ℝ) / Real.exp 1 :=
    div_le_div_of_nonneg_left (by positivity) hexp_pos (le_of_lt hexp_lt)
  have hgap : (N.factorial : ℝ) / 3 + 1 / 5 ≤ (N.factorial : ℝ) / 2.72 := by
    have hcoeff : (1 / 3 : ℝ) * 24 + 1 / 5 ≤ (1 / 2.72 : ℝ) * 24 := by norm_num
    have hlin : (1 / 3 : ℝ) * (N.factorial : ℝ) + 1 / 5 ≤
        (1 / 2.72 : ℝ) * (N.factorial : ℝ) := by linarith
    ring_nf at hlin ⊢
    linarith
  linarith

private lemma card_permsCycleLengthsGeThree_le_factorial_mul_exp (M : ℕ) :
    ((permsCycleLengthsGeThree M).card : ℝ) ≤ (M.factorial : ℝ) * Real.exp (3 / 2 : ℝ) := by
  have hprod := hasSum_antidiagonal_of_summable_norm hasSum_norm_seqA hasSum_norm_seqB
    hasSum_norm_seqA.summable.norm hasSum_norm_seqB.summable.norm
  have hval : Real.exp 1 * Real.exp (1 / 2 : ℝ) = Real.exp (3 / 2 : ℝ) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [hval] at hprod
  have hle_sum : ((permsCycleLengthsGeThree M).card : ℝ) / (M.factorial : ℝ) ≤
      Real.exp (3 / 2 : ℝ) := by
    rw [card_permsCycleLengthsGeThree_div_factorial_eq_sum M]
    calc
      ∑ k ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal k, seqA p.1 * seqB p.2
        ≤ ∑ k ∈ Finset.range (M + 1), |∑ p ∈ Finset.antidiagonal k, seqA p.1 * seqB p.2| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ ≤ ∑ k ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal k, ‖seqA p.1‖ * ‖seqB p.2‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa only [Real.norm_eq_abs, abs_mul] using
            (Finset.abs_sum_le_sum_abs (fun p : ℕ × ℕ ↦ seqA p.1 * seqB p.2)
              (Finset.antidiagonal k))
      _ ≤ ∑' k, ∑ p ∈ Finset.antidiagonal k, ‖seqA p.1‖ * ‖seqB p.2‖ :=
          hprod.summable.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      _ = Real.exp (3 / 2 : ℝ) := hprod.tsum_eq
  have hMf : 0 < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  rwa [div_le_iff₀ hMf, mul_comm] at hle_sum

private lemma secretSantaExactPairsProb_le_three_mul {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    secretSantaExactPairsProb N k ≤
      3 * Real.exp (3 / 2 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
  by_cases hk : 2 * k ≤ N
  · rw [secretSantaExactPairsProb_def, card_exactTwoCycleDerangements_of_two_mul_le hk,
      Nat.cast_mul]
    have hdiv_le : ((N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) : ℕ) : ℝ) ≤
        (N.factorial : ℝ) / (((N - 2 * k).factorial : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ)) := by
      have hcast := Nat.cast_div_le (m := N.factorial)
        (n := (N - 2 * k).factorial * 2 ^ k * k.factorial) (α := ℝ)
      push_cast at hcast
      exact hcast
    have hg3 := card_permsCycleLengthsGeThree_le_factorial_mul_exp (N - 2 * k)
    have h1 : (((N - 2 * k).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have h3 : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnum_le :
        ((N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) : ℕ) : ℝ) *
            ((permsCycleLengthsGeThree (N - 2 * k)).card : ℝ) ≤
          (N.factorial : ℝ) * Real.exp (3 / 2 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
      calc
        ((N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) : ℕ) : ℝ) *
            ((permsCycleLengthsGeThree (N - 2 * k)).card : ℝ)
          ≤ ((N.factorial : ℝ) /
              (((N - 2 * k).factorial : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ))) *
              (((N - 2 * k).factorial : ℝ) * Real.exp (3 / 2 : ℝ)) :=
            mul_le_mul hdiv_le hg3 (Nat.cast_nonneg _) (by positivity)
        _ = (N.factorial : ℝ) * Real.exp (3 / 2 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
            field_simp
    have hFN := one_third_factorial_le_numDerangements hN
    have hNf_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    calc
      ((N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) : ℕ) : ℝ) *
          ((permsCycleLengthsGeThree (N - 2 * k)).card : ℝ) / (numDerangements N : ℝ)
        ≤ ((N.factorial : ℝ) * Real.exp (3 / 2 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) /
            ((N.factorial : ℝ) / 3) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hFN
      _ = 3 * Real.exp (3 / 2 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by field_simp
  · rw [secretSantaExactPairsProb_of_lt (by omega)]
    positivity

/-- Uniform exponential moment bound $\mathbb{E}[e^{s X_N}] \le 3 \exp(e^s / 2 + 3 / 2)$ for all
$N \ge 2$ and $s \in \mathbb{R}$ (`arXiv:2003.06269v1`, Section IV, Eq. (32)). -/
theorem mgf_secretSantaExactPairsProb_le {N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    ∑' k : ℕ, Real.exp (s * (k : ℝ)) * secretSantaExactPairsProb N k ≤
      3 * Real.exp (Real.exp s / 2 + 3 / 2) := by
  let maj : ℕ → ℝ := fun k ↦
    3 * Real.exp (3 / 2 : ℝ) * ((Real.exp s / 2) ^ k / (k.factorial : ℝ))
  have hmaj_sum : HasSum maj (3 * Real.exp (Real.exp s / 2 + 3 / 2)) := by
    have hexp := (hasSum_pow_div_factorial (Real.exp s / 2)).mul_left (3 * Real.exp (3 / 2 : ℝ))
    have hval : 3 * Real.exp (3 / 2 : ℝ) * Real.exp (Real.exp s / 2) =
        3 * Real.exp (Real.exp s / 2 + 3 / 2) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rwa [hval] at hexp
  have hterm : ∀ k : ℕ, Real.exp (s * (k : ℝ)) * secretSantaExactPairsProb N k ≤ maj k := by
    intro k
    calc
      Real.exp (s * (k : ℝ)) * secretSantaExactPairsProb N k
        ≤ Real.exp (s * (k : ℝ)) *
            (3 * Real.exp (3 / 2 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (secretSantaExactPairsProb_le_three_mul hN k)
            (Real.exp_nonneg _)
      _ = maj k := by
          dsimp only [maj]
          rw [mul_comm s (k : ℝ), Real.exp_nat_mul, div_pow]
          have h2 : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
          have h3 : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          field_simp
  have hsumm : Summable fun k : ℕ ↦ Real.exp (s * (k : ℝ)) * secretSantaExactPairsProb N k :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _)
      (secretSantaExactPairsProb_nonneg N _)) hterm hmaj_sum.summable
  exact (hsumm.tsum_le_tsum hterm hmaj_sum.summable).trans (le_of_eq hmaj_sum.tsum_eq)

private lemma integral_comp_poissonHalfRV (f : ℕ → ℝ) :
    ∫ ω : UnitProbSpace, f (poissonHalfRV ω) ∂unitProbMeasure =
      ∫ k : ℕ, f k ∂poissonMeasure (1 / 2 : NNReal) := by
  rw [← map_poissonHalfRV_unitProbMeasure,
    integral_map measurable_poissonHalfRV.aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)]

private lemma integrable_one_sub_rpow_neg_half :
    Integrable (fun ω : UnitProbSpace ↦ (1 - ω.1) ^ (-1 / 2 : ℝ)) unitProbMeasure := by
  have hint0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    simpa using (hint0.comp_sub_left (1 : ℝ)).symm
  have hfull : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
  rw [← integrableOn_univ, unitProbMeasure_def]
  have hiff := hemb.integrableOn_iff_comap (f := fun x : ℝ ↦ (1 - x) ^ (-1 / 2 : ℝ))
    (s := Set.Ioc (0 : ℝ) 1) (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (by rw [Subtype.range_coe])
  have hfull' :
      IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-1 / 2 : ℝ)) (Set.Ioc (0 : ℝ) 1)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simpa [IntegrableOn] using hfull
  have h := hiff.mp hfull'
  rwa [Subtype.coe_preimage_self] at h

private lemma integrable_exp_dom_bound (s : ℝ) :
    ∃ bound : UnitProbSpace → ℝ,
      Integrable bound unitProbMeasure ∧
      ∀ N : ℕ, ∀ᵐ ω ∂unitProbMeasure,
        ‖Real.exp (s * (pairCountRV N ω : ℝ))‖ ≤ bound ω := by
  let r : ℝ := 2 * |s| + 1
  have hr : 0 < r := by positivity
  let C : ℝ := 3 * Real.exp (Real.exp r / 2 + 3 / 2)
  have hC1 : 1 ≤ C := by
    have hexp1 : 1 ≤ Real.exp (Real.exp r / 2 + 3 / 2) := Real.one_le_exp (by positivity)
    linarith
  refine ⟨fun ω ↦ Real.sqrt C * (1 - ω.1) ^ (-1 / 2 : ℝ),
    integrable_one_sub_rpow_neg_half.const_mul (Real.sqrt C), ?_⟩
  intro N
  have hnull : unitProbMeasure {ω : UnitProbSpace | ω.1 = 1} = 0 := by
    have hpre : {ω : UnitProbSpace | ω.1 = 1} = {ω : UnitProbSpace | ω.1 ∈ ({1} : Set ℝ)} := rfl
    rw [hpre, unitProbMeasure_preimage_eq (measurableSet_singleton 1),
      Set.singleton_inter_of_mem (Set.right_mem_Ioc.mpr zero_lt_one), measure_singleton]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hnull
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hne1
  have hlt1 : ω.1 < 1 := lt_of_le_of_ne ω.2.2 hne1
  have h1sub : 0 < 1 - ω.1 := sub_pos.mpr hlt1
  have h1sub_le : 1 - ω.1 ≤ 1 := by linarith [ω.2.1]
  apply hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsq_le : Real.exp (s * (pairCountRV N ω : ℝ)) ^ 2 ≤ C / (1 - ω.1) := by
    rcases hk : pairCountRV N ω with _ | m
    · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_pow]
      rw [le_div_iff₀ h1sub]
      linarith
    · have hN2 : 2 ≤ N := by
        by_contra hlt2
        have h0 := pairCountRV_eq_zero_of_le_one (N := N) (by omega) ω
        omega
      have hgt : pmfCdf (secretSantaExactPairsProb N) m < ω.1 := by
        have hnotle : ¬ (pairCountRV N ω ≤ m) := by omega
        rw [pairCountRV, quantileImpl_le_iff (secretSantaExactPairsProb_nonneg N)
          (exists_le_pmfCdf_secretSanta_of_ne_one (by omega) ω)] at hnotle
        exact lt_of_not_ge hnotle
      have htail_eq : 1 - pmfCdf (secretSantaExactPairsProb N) m =
          ∑ j ∈ Finset.Icc (m + 1) (N / 2 + m + 1), secretSantaExactPairsProb N j := by
        have h1 : pmfCdf (secretSantaExactPairsProb N) (N / 2 + m + 1) = 1 := by
          have hle_sum : 1 ≤ pmfCdf (secretSantaExactPairsProb N) (N / 2 + m + 1) := by
            rw [← sum_secretSantaExactPairsProb hN2]
            exact pmfCdf_mono (secretSantaExactPairsProb_nonneg N) (by omega)
          exact le_antisymm
            (pmfCdf_le_one (secretSantaExactPairsProb_nonneg N)
              (hasSum_secretSantaExactPairsProb hN2) _)
            hle_sum
        rw [← h1, pmfCdf, pmfCdf]
        have hsub_sum : Finset.Icc (m + 1) (N / 2 + m + 1) =
            Finset.range (N / 2 + m + 1 + 1) \ Finset.range (m + 1) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
          omega
        rw [hsub_sum, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))]
      have hmarkov : Real.exp (r * ((m + 1 : ℕ) : ℝ)) *
          (1 - pmfCdf (secretSantaExactPairsProb N) m) ≤ C := by
        rw [htail_eq, Finset.mul_sum]
        have hsumm : Summable fun j : ℕ ↦
            Real.exp (r * (j : ℝ)) * secretSantaExactPairsProb N j := by
          refine summable_of_ne_finset_zero (s := Finset.range (N / 2 + 1)) fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [secretSantaExactPairsProb_of_lt (by omega), mul_zero]
        calc
          ∑ j ∈ Finset.Icc (m + 1) (N / 2 + m + 1),
              Real.exp (r * ((m + 1 : ℕ) : ℝ)) * secretSantaExactPairsProb N j
            ≤ ∑ j ∈ Finset.Icc (m + 1) (N / 2 + m + 1),
                Real.exp (r * (j : ℝ)) * secretSantaExactPairsProb N j := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjm' : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) :=
                Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjm' (le_of_lt hr)))
                (secretSantaExactPairsProb_nonneg N j)
          _ ≤ ∑' j : ℕ, Real.exp (r * (j : ℝ)) * secretSantaExactPairsProb N j :=
              hsumm.sum_le_tsum _ fun _ _ ↦ mul_nonneg (Real.exp_nonneg _)
                (secretSantaExactPairsProb_nonneg N _)
          _ ≤ C := mgf_secretSantaExactPairsProb_le hN2 r
      have h1sub_lt : 1 - ω.1 < 1 - pmfCdf (secretSantaExactPairsProb N) m := by linarith
      have hexp_rk : Real.exp (r * ((m + 1 : ℕ) : ℝ)) ≤ C / (1 - ω.1) := by
        rw [le_div_iff₀ h1sub]
        have hpos_e : 0 < Real.exp (r * ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
        nlinarith
      have h2s_le : Real.exp (s * ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ Real.exp (r * ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hm1 : 0 ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hs_abs : s ≤ |s| := le_abs_self s
        dsimp only [r]
        push_cast
        nlinarith
      exact h2s_le.trans hexp_rk
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (Real.exp_nonneg _), Real.sqrt_div (by positivity), div_eq_mul_inv,
    Real.sqrt_eq_rpow (1 - ω.1), ← Real.rpow_neg (le_of_lt h1sub)] at hsqrt
  have hneg : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  rwa [hneg] at hsqrt

/-- Convergence of the moment generating functions
$\lim_{N \to \infty} \mathbb{E}[e^{s X_N}] = \mathbb{E}[e^{s X}] = \exp((e^s - 1)/2)$ for all
$s \in \mathbb{R}$ (`arXiv:2003.06269v1`, Section IV, line 265). -/
theorem tendsto_mgf_pairCountRV (s : ℝ) :
    Tendsto (fun N ↦ ∫ ω : UnitProbSpace, Real.exp (s * (pairCountRV N ω : ℝ)) ∂unitProbMeasure)
      atTop (nhds (Real.exp ((Real.exp s - 1) * (1 / 2 : ℝ)))) := by
  obtain ⟨bound, hbound_int, hbound_le⟩ := integrable_exp_dom_bound s
  have hlim_int :
      Tendsto (fun N ↦ ∫ ω : UnitProbSpace, Real.exp (s * (pairCountRV N ω : ℝ)) ∂unitProbMeasure)
        atTop
        (nhds (∫ ω : UnitProbSpace, Real.exp (s * (poissonHalfRV ω : ℝ)) ∂unitProbMeasure)) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun N ↦ ((Measurable.of_discrete (f := fun n : ℕ ↦ Real.exp (s * (n : ℝ)))).comp
        (measurable_pairCountRV N)).aestronglyMeasurable)
      hbound_int hbound_le ?_
    filter_upwards [ae_tendsto_pairCountRV] with ω hω
    have hcont : Continuous fun n : ℕ ↦ Real.exp (s * (n : ℝ)) := continuous_of_discreteTopology
    exact (hcont.tendsto _).comp hω
  have hpoi :
      ∫ ω : UnitProbSpace, Real.exp (s * (poissonHalfRV ω : ℝ)) ∂unitProbMeasure =
        Real.exp ((Real.exp s - 1) * (1 / 2 : ℝ)) := by
    rw [integral_comp_poissonHalfRV (fun k ↦ Real.exp (s * (k : ℝ))),
      integral_poissonMeasure (1 / 2 : NNReal) (fun k : ℕ ↦ Real.exp (s * (k : ℝ)))]
    have hsum := TauCeti.Probability.hasSum_pow_poissonMeasure (1 / 2 : NNReal) (Real.exp s)
    have heq : (fun k : ℕ ↦
        (Real.exp (-((1 / 2 : NNReal) : ℝ)) * ((1 / 2 : NNReal) : ℝ) ^ k / (k.factorial : ℝ)) •
          Real.exp (s * (k : ℝ))) =
        fun k : ℕ ↦
          Real.exp (-((1 / 2 : NNReal) : ℝ)) * ((1 / 2 : NNReal) : ℝ) ^ k / (k.factorial : ℝ) *
            (Real.exp s) ^ k := by
      ext k
      rw [smul_eq_mul, mul_comm s (k : ℝ), Real.exp_nat_mul]
    rw [heq, hsum.tsum_eq]
    norm_num
  rwa [hpoi] at hlim_int

/-- Convergence of all positive integer moments $\lim_{N \to \infty} \mathbb{E}[X_N^m] =
\mathbb{E}[X^m]$ for every $m \in \mathbb{N}$ (`arXiv:2003.06269v1`, Section IV, line 265). -/
theorem tendsto_moment_pairCountRV (m : ℕ) :
    Tendsto (fun N ↦ ∫ ω : UnitProbSpace, (pairCountRV N ω : ℝ) ^ m ∂unitProbMeasure)
      atTop (nhds (∫ ω : UnitProbSpace, (poissonHalfRV ω : ℝ) ^ m ∂unitProbMeasure)) := by
  obtain ⟨bound, hbound_int, hbound_le⟩ := integrable_exp_dom_bound 1
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (m.factorial : ℝ) * bound ω)
    (fun N ↦ ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ m)).comp
      (measurable_pairCountRV N)).aestronglyMeasurable)
    (hbound_int.const_mul (m.factorial : ℝ)) ?_ ?_
  · intro N
    filter_upwards [hbound_le N] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow :
        ((pairCountRV N ω : ℝ) ^ m) ≤ (m.factorial : ℝ) * Real.exp (pairCountRV N ω : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (pairCountRV N ω)) (m + 1)
      have hterm := Finset.single_le_sum
        (f := fun i ↦ (pairCountRV N ω : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hmf : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hle1 : (pairCountRV N ω : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (pairCountRV N ω : ℝ) :=
        hterm.trans hsum
      rwa [div_le_iff₀ hmf, mul_comm] at hle1
    have hω' : Real.exp (pairCountRV N ω : ℝ) ≤ bound ω := by
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hω
    exact hpow.trans (mul_le_mul_of_nonneg_left hω' (Nat.cast_nonneg m.factorial))
  · filter_upwards [ae_tendsto_pairCountRV] with ω hω
    have hcont : Continuous fun n : ℕ ↦ (n : ℝ) ^ m := continuous_of_discreteTopology
    exact (hcont.tendsto _).comp hω

/-- Convergence of the expected number of mutual gift-exchange pairs
$\lim_{N \to \infty} \mathbb{E}[X_N] = 1 / 2$ (`arXiv:2003.06269v1`, Section IV, line 266). -/
theorem tendsto_expectation_pairCountRV :
    Tendsto (fun N ↦ ∫ ω : UnitProbSpace, (pairCountRV N ω : ℝ) ∂unitProbMeasure)
      atTop (nhds (1 / 2 : ℝ)) := by
  have h1 := tendsto_moment_pairCountRV 1
  simp only [pow_one] at h1
  have hpoi : ∫ ω : UnitProbSpace, (poissonHalfRV ω : ℝ) ∂unitProbMeasure = 1 / 2 := by
    rw [integral_comp_poissonHalfRV (fun k : ℕ ↦ (k : ℝ)),
      TauCeti.Probability.integral_natCast_poissonMeasure (1 / 2 : NNReal)]
    norm_num
  rwa [hpoi] at h1

end SkorokhodAndMoments

/-! ### Section IV: Probability of at Least Three Pairs (Eq. (33)), $N = 20$, and
Fig. 2 -/

section AtLeastThreePairs

/-- The probability $(|F_N| - |P_N^0| - |P_N^1| - |P_N^2|) / |F_N|$ that a uniformly random
Secret Santa configuration on $N$ participants contains at least three mutual gift-exchange
pairs. -/
noncomputable def secretSantaAtLeastThreePairsProb (N : ℕ) : ℝ :=
  ((numDerangements N : ℝ) - ((exactTwoCycleDerangements N 0).card : ℝ) -
    ((exactTwoCycleDerangements N 1).card : ℝ) -
    ((exactTwoCycleDerangements N 2).card : ℝ)) / (numDerangements N : ℝ)

theorem secretSantaAtLeastThreePairsProb_def (N : ℕ) :
    secretSantaAtLeastThreePairsProb N =
      ((numDerangements N : ℝ) - ((exactTwoCycleDerangements N 0).card : ℝ) -
        ((exactTwoCycleDerangements N 1).card : ℝ) -
        ((exactTwoCycleDerangements N 2).card : ℝ)) / (numDerangements N : ℝ) := by
  unfold secretSantaAtLeastThreePairsProb; rfl

private lemma numDerangements_sub_zero_one_two_eq_sum_Icc (N : ℕ) :
    (numDerangements N : ℝ) - ((exactTwoCycleDerangements N 0).card : ℝ) -
        ((exactTwoCycleDerangements N 1).card : ℝ) -
        ((exactTwoCycleDerangements N 2).card : ℝ) =
      ∑ k ∈ Finset.Icc 3 (N / 2), ((exactTwoCycleDerangements N k).card : ℝ) := by
  have htot : (numDerangements N : ℝ) =
      ∑ k ∈ Finset.range (N / 2 + 1), ((exactTwoCycleDerangements N k).card : ℝ) := by
    exact_mod_cast (sum_card_exactTwoCycleDerangements N).symm
  rw [htot]
  rcases lt_or_ge (N / 2) 3 with hlt | hge
  · have hemp : Finset.Icc 3 (N / 2) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    interval_cases hN2 : N / 2
    · have hN1 : N ≤ 1 := by omega
      rw [Finset.range_one, Finset.sum_singleton,
        card_exactTwoCycleDerangements_of_lt (by omega : N < 2 * 1),
        card_exactTwoCycleDerangements_of_lt (by omega : N < 2 * 2)]
      simp
    · have hN3 : N ≤ 3 := by omega
      rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        card_exactTwoCycleDerangements_of_lt (by omega : N < 2 * 2)]
      simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      ring
  · have hsplit : Finset.range (N / 2 + 1) = {0, 1, 2} ∪ Finset.Icc 3 (N / 2) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 (N / 2)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      simp only [Finset.mem_Icc] at hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring

theorem secretSantaAtLeastThreePairsProb_eq_one_sub {N : ℕ} (hN : 2 ≤ N) :
    secretSantaAtLeastThreePairsProb N =
      1 - secretSantaExactPairsProb N 0 - secretSantaExactPairsProb N 1 -
        secretSantaExactPairsProb N 2 := by
  rw [secretSantaAtLeastThreePairsProb_def, secretSantaExactPairsProb_def,
    secretSantaExactPairsProb_def, secretSantaExactPairsProb_def]
  have hpos : (numDerangements N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numDerangements_pos_of_two_le hN))
  rw [sub_div, sub_div, sub_div, div_self hpos]

/-- Asymptotic probability of at least three mutual gift-exchange pairs
$\lim_{N \to \infty} (|F_N| - |P_N^0| - |P_N^1| - |P_N^2|) / |F_N| = 1 - 13 e^{-1/2} / 8$
(`arXiv:2003.06269v1`, Section IV, Eq. (33)). -/
theorem tendsto_secretSantaAtLeastThreePairsProb :
    Tendsto secretSantaAtLeastThreePairsProb atTop
      (nhds (1 - 13 * Real.exp (-1 / 2 : ℝ) / 8)) := by
  have h0 := tendsto_secretSantaExactPairsProb 0
  have h1 := tendsto_secretSantaExactPairsProb 1
  have h2 := tendsto_secretSantaExactPairsProb 2
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ)).sub h0).sub h1).sub h2
  have hval :
      1 - (1 / 2 : ℝ) ^ 0 * Real.exp (-1 / 2 : ℝ) / ((0 : ℕ).factorial : ℝ) -
          (1 / 2 : ℝ) ^ 1 * Real.exp (-1 / 2 : ℝ) / ((1 : ℕ).factorial : ℝ) -
          (1 / 2 : ℝ) ^ 2 * Real.exp (-1 / 2 : ℝ) / ((2 : ℕ).factorial : ℝ) =
        1 - 13 * Real.exp (-1 / 2 : ℝ) / 8 := by
    norm_num
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (secretSantaAtLeastThreePairsProb_eq_one_sub hN).symm

/-- Exact value at $N = 6$: $(|F_6| - |P_6^0| - |P_6^1| - |P_6^2|) / |F_6| = 3 / 53$
(the peak visible in Fig. 2 of `arXiv:2003.06269v1`). -/
theorem secretSantaAtLeastThreePairsProb_six :
    secretSantaAtLeastThreePairsProb 6 = 3 / 53 := by
  rw [secretSantaAtLeastThreePairsProb_def, numDerangements_sub_zero_one_two_eq_sum_Icc]
  have hIcc : Finset.Icc 3 (6 / 2) = {3} := by decide
  rw [hIcc, Finset.sum_singleton, card_exactTwoCycleDerangements_of_two_mul_le (by decide),
    card_permsCycleLengthsGeThree_zero]
  have hF6 : numDerangements 6 = 265 := by decide
  rw [hF6]
  norm_num

private lemma two_mul_numDerangements_le_factorial {M : ℕ} (hM : 1 ≤ M) :
    2 * numDerangements M ≤ M.factorial := by
  induction M using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · simp [numDerangements]
    · rcases k with _ | m
      · simp [numDerangements]
      · rw [numDerangements_add_two]
        have h1 := ih (m + 2) (by omega) (by omega)
        have h2 := ih (m + 1) (by omega) (by omega)
        have hfac : (m + 3).factorial = (m + 2) * ((m + 2).factorial + (m + 1).factorial) := by
          rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]
          ring
        nlinarith

private lemma tail_sum_inv_two_pow_mul_factorial_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 3 K, (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤
      Real.exp (1 / 2 : ℝ) - 13 / 8 := by
  have hexp := hasSum_pow_div_factorial (1 / 2 : ℝ)
  have hrewrite : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) =
      fun k : ℕ ↦ (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
    ext k
    rw [div_pow, one_pow, div_div]
  rw [hrewrite] at hexp
  have h012 : ∑ k ∈ Finset.range 3, (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) = 13 / 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    norm_num
  rcases lt_or_ge K 3 with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hle : ∑ k ∈ Finset.range 3, (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤
        Real.exp (1 / 2 : ℝ) :=
      (hexp.summable.sum_le_tsum _ fun _ _ ↦ by positivity).trans (le_of_eq hexp.tsum_eq)
    linarith
  · have hsub : Finset.Icc 3 K = Finset.range (K + 1) \ Finset.range 3 := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
      omega
    have hle_tsum : ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤
        Real.exp (1 / 2 : ℝ) :=
      (hexp.summable.sum_le_tsum _ fun _ _ ↦ by positivity).trans (le_of_eq hexp.tsum_eq)
    rw [hsub, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega)), h012]
    linarith

/-- Strict peak at $N = 6$: for every $N \ge 2$ with $N \ne 6$, the probability of at least three
pairs is strictly smaller than at $N = 6$ (`arXiv:2003.06269v1`, Section IV, Fig. 2). -/
theorem secretSantaAtLeastThreePairsProb_lt_six {N : ℕ} (hN : 2 ≤ N) (hN6 : N ≠ 6) :
    secretSantaAtLeastThreePairsProb N < secretSantaAtLeastThreePairsProb 6 := by
  rw [secretSantaAtLeastThreePairsProb_six]
  rcases lt_or_ge N 8 with hlt8 | hge8
  · interval_cases N
    · rw [secretSantaAtLeastThreePairsProb_def, numDerangements_sub_zero_one_two_eq_sum_Icc]; simp
    · rw [secretSantaAtLeastThreePairsProb_def, numDerangements_sub_zero_one_two_eq_sum_Icc]; simp
    · rw [secretSantaAtLeastThreePairsProb_def, numDerangements_sub_zero_one_two_eq_sum_Icc]; simp
    · rw [secretSantaAtLeastThreePairsProb_def, numDerangements_sub_zero_one_two_eq_sum_Icc]; simp
    · exact absurd rfl hN6
    · rw [secretSantaAtLeastThreePairsProb_def, numDerangements_sub_zero_one_two_eq_sum_Icc]
      have hIcc : Finset.Icc 3 (7 / 2) = {3} := by decide
      rw [hIcc, Finset.sum_singleton, card_exactTwoCycleDerangements_of_two_mul_le (by decide),
        card_permsCycleLengthsGeThree_one]
      simp
  · rw [secretSantaAtLeastThreePairsProb_def, numDerangements_sub_zero_one_two_eq_sum_Icc]
    have hterm : ∀ k ∈ Finset.Icc 3 (N / 2),
        ((exactTwoCycleDerangements N k).card : ℝ) ≤
          (N.factorial : ℝ) *
            ((1 / 2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) +
              if 2 * k = N then (1 : ℝ) / 384 else 0) := by
      intro k hk
      have hk_bounds := Finset.mem_Icc.mp hk
      have h2k : 2 * k ≤ N := by omega
      rw [card_exactTwoCycleDerangements_of_two_mul_le h2k, Nat.cast_mul]
      have hdiv_le : ((N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) : ℕ) : ℝ) ≤
          (N.factorial : ℝ) / (((N - 2 * k).factorial : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ)) := by
        have hcast := Nat.cast_div_le (m := N.factorial)
          (n := (N - 2 * k).factorial * 2 ^ k * k.factorial) (α := ℝ)
        push_cast at hcast; exact hcast
      by_cases heq : 2 * k = N
      · rw [ite_eq_left heq]
        have hsub0 : N - 2 * k = 0 := by omega
        have h1mul : (N - 2 * k).factorial * 2 ^ k * k.factorial = 2 ^ k * k.factorial := by
          rw [hsub0, Nat.factorial_zero]; ring
        have hdiv_le' : ((N.factorial / (2 ^ k * k.factorial) : ℕ) : ℝ) ≤
            (N.factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
          have hcast := Nat.cast_div_le (m := N.factorial) (n := 2 ^ k * k.factorial) (α := ℝ)
          push_cast at hcast; exact hcast
        rw [h1mul, hsub0, card_permsCycleLengthsGeThree_zero, Nat.cast_one, mul_one]
        have hk4 : 4 ≤ k := by omega
        have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast (show 2 ^ 4 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk4)
        have hfac : (24 : ℝ) ≤ (k.factorial : ℝ) := by
          exact_mod_cast (show (4 : ℕ).factorial ≤ k.factorial from Nat.factorial_le hk4)
        have h384 : (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ 1 / 384 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        calc
          ((N.factorial / (2 ^ k * k.factorial) : ℕ) : ℝ)
            ≤ (N.factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := hdiv_le'
          _ = (N.factorial : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) := by ring
          _ ≤ (N.factorial : ℝ) *
                ((1 / 2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) + 1 / 384) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hnonneg : 0 ≤ (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by positivity
              linarith
      · rw [ite_eq_right heq, add_zero]
        have hpos_rem : 1 ≤ N - 2 * k := by omega
        have hg3_le := card_permsCycleLengthsGeThree_le_numDerangements (N - 2 * k)
        have hhalf_nat := le_trans (Nat.mul_le_mul_left 2 hg3_le)
          (two_mul_numDerangements_le_factorial hpos_rem)
        have hhalf : ((permsCycleLengthsGeThree (N - 2 * k)).card : ℝ) ≤
            (1 / 2 : ℝ) * ((N - 2 * k).factorial : ℝ) := by
          have hcast : 2 * ((permsCycleLengthsGeThree (N - 2 * k)).card : ℝ) ≤
              ((N - 2 * k).factorial : ℝ) := by exact_mod_cast hhalf_nat
          linarith
        have h1 : (((N - 2 * k).factorial : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        have h3 : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        calc
          ((N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) : ℕ) : ℝ) *
              ((permsCycleLengthsGeThree (N - 2 * k)).card : ℝ)
            ≤ ((N.factorial : ℝ) /
                (((N - 2 * k).factorial : ℝ) * (2 : ℝ) ^ k * (k.factorial : ℝ))) *
                ((1 / 2 : ℝ) * ((N - 2 * k).factorial : ℝ)) :=
              mul_le_mul hdiv_le hhalf (Nat.cast_nonneg _) (by positivity)
          _ = (N.factorial : ℝ) *
                ((1 / 2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)))) := by
              field_simp
    have hsum_le :
        (∑ k ∈ Finset.Icc 3 (N / 2), ((exactTwoCycleDerangements N k).card : ℝ)) ≤
          (N.factorial : ℝ) *
            ((1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ) - 13 / 8) + 1 / 384) := by
      calc
        ∑ k ∈ Finset.Icc 3 (N / 2), ((exactTwoCycleDerangements N k).card : ℝ)
          ≤ ∑ k ∈ Finset.Icc 3 (N / 2),
              (N.factorial : ℝ) *
                ((1 / 2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) +
                  if 2 * k = N then (1 : ℝ) / 384 else 0) :=
            Finset.sum_le_sum hterm
        _ = (N.factorial : ℝ) *
              ((1 / 2 : ℝ) *
                  (∑ k ∈ Finset.Icc 3 (N / 2), (1 : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) +
                ∑ k ∈ Finset.Icc 3 (N / 2), if 2 * k = N then (1 : ℝ) / 384 else 0) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (N.factorial : ℝ) *
              ((1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ) - 13 / 8) + 1 / 384) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
            · exact mul_le_mul_of_nonneg_left (tail_sum_inv_two_pow_mul_factorial_le (N / 2))
                (by norm_num)
            · by_cases hmem : N / 2 ∈ Finset.Icc 3 (N / 2) ∧ 2 * (N / 2) = N
              · rw [Finset.sum_eq_single (N / 2)
                  (fun k _ hkne ↦ ite_eq_right fun h2k ↦ hkne (by omega))
                  (fun hnot ↦ absurd hmem.1 hnot), ite_eq_left hmem.2]
              · have hzero : ∑ k ∈ Finset.Icc 3 (N / 2),
                    (if 2 * k = N then (1 : ℝ) / 384 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h2k ↦ hmem ⟨?_, ?_⟩
                  · have hk' : k = N / 2 := by omega
                    rwa [hk'] at hk
                  · omega
                rw [hzero]; norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) < 1.65 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      by_contra hge; push Not at hge
      have hmul := mul_self_le_mul_self (by norm_num) hge
      linarith [Real.exp_one_lt_d9]
    have hFN := one_third_factorial_le_numDerangements hN
    have hNf_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hnum_nonneg :
        0 ≤ ∑ k ∈ Finset.Icc 3 (N / 2), ((exactTwoCycleDerangements N k).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hrhs_nonneg : 0 ≤ (N.factorial : ℝ) *
        ((1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ) - 13 / 8) + 1 / 384) := hnum_nonneg.trans hsum_le
    calc
      (∑ k ∈ Finset.Icc 3 (N / 2), ((exactTwoCycleDerangements N k).card : ℝ)) /
          (numDerangements N : ℝ)
        ≤ ((N.factorial : ℝ) *
              ((1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ) - 13 / 8) + 1 / 384)) /
            ((N.factorial : ℝ) / 3) := div_le_div₀ hrhs_nonneg hsum_le (by positivity) hFN
      _ = 3 * ((1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ) - 13 / 8) + 1 / 384) := by field_simp
      _ < 3 / 53 := by linarith

/-- Global peak at $N = 6$ (`arXiv:2003.06269v1`, Section IV, Fig. 2):
for every $N \ge 2$, $(|F_N| - |P_N^0| - |P_N^1| - |P_N^2|) / |F_N| \le 3 / 53$. -/
theorem secretSantaAtLeastThreePairsProb_le_six {N : ℕ} (hN : 2 ≤ N) :
    secretSantaAtLeastThreePairsProb N ≤ secretSantaAtLeastThreePairsProb 6 := by
  by_cases hN6 : N = 6
  · subst hN6; exact le_rfl
  · exact le_of_lt (secretSantaAtLeastThreePairsProb_lt_six hN hN6)

private lemma sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private def gGeThreeInt (N : ℕ) : ℤ :=
  ((List.range (N + 1)).map fun k ↦ (-1 : ℤ) ^ k *
    ((List.range (k / 2 + 1)).map fun j ↦
      (-1 : ℤ) ^ j *
        ((N.factorial / ((k - 2 * j).factorial * j.factorial * 2 ^ j) : ℕ) : ℤ)).sum).sum

private lemma card_permsCycleLengthsGeThree_eq_gGeThreeInt (N : ℕ) :
    ((permsCycleLengthsGeThree N).card : ℤ) = gGeThreeInt N := by
  have hq : (((permsCycleLengthsGeThree N).card : ℤ) : ℚ) = (gGeThreeInt N : ℚ) := by
    rw [Int.cast_natCast, card_permsCycleLengthsGeThree_eq_contracted_sum N, Finset.mul_sum]
    simp only [gGeThreeInt, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, ← sum_range_eq_list_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2k : 2 * j ≤ k := by
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    have hdvd : (k - 2 * j).factorial * j.factorial * 2 ^ j ∣ N.factorial := by
      have hk_dvd : k.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hkN
      have h2j_dvd : (k - 2 * j).factorial * (2 * j).factorial ∣ k.factorial := by
        refine ⟨k.choose (2 * j), ?_⟩
        calc
          k.factorial = k.choose (2 * j) * (2 * j).factorial * (k - 2 * j).factorial :=
            (Nat.choose_mul_factorial_mul_factorial hj2k).symm
          _ = (k - 2 * j).factorial * (2 * j).factorial * k.choose (2 * j) := by ring
      have hpair : j.factorial * 2 ^ j ∣ (2 * j).factorial := by
        rw [mul_comm]; exact two_pow_mul_factorial_dvd_two_mul_factorial j
      rw [mul_assoc]
      exact dvd_trans (mul_dvd_mul_left _ hpair) (dvd_trans h2j_dvd hk_dvd)
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  exact Int.cast_injective hq

private lemma card_permsCycleLengthsGeThree_of_decide {N : ℕ} {v : ℤ}
    (hd : gGeThreeInt N = v) : ((permsCycleLengthsGeThree N).card : ℤ) = v := by
  rw [card_permsCycleLengthsGeThree_eq_gGeThreeInt, hd]

private def derangementsInt (N : ℕ) : ℤ :=
  ((List.range (N + 1)).map fun k ↦ (-1 : ℤ) ^ k * ((N.factorial / k.factorial : ℕ) : ℤ)).sum

private lemma numDerangements_twenty :
    numDerangements 20 = 895014631192902121 := by
  have hq : ((numDerangements 20 : ℤ) : ℚ) = (derangementsInt 20 : ℚ) := by
    rw [Int.cast_natCast, numDerangements_eq_sum_alternating 20]
    simp only [derangementsInt, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, ← sum_range_eq_list_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk20 : k ≤ 20 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hk20) (by positivity)]
  have hz : (numDerangements 20 : ℤ) = derangementsInt 20 := Int.cast_injective hq
  have hd : derangementsInt 20 = 895014631192902121 := by decide
  rw [hd] at hz; exact_mod_cast hz

private lemma secretSantaAtLeastThreePairsProb_twenty_val :
    secretSantaAtLeastThreePairsProb 20 =
      12877188844113945 / 895014631192902121 := by
  have h16 : (permsCycleLengthsGeThree 16).card = 4668504894480 := by
    have hz := card_permsCycleLengthsGeThree_of_decide (by decide : gGeThreeInt 16 = 4668504894480)
    exact_mod_cast hz
  have h18 : (permsCycleLengthsGeThree 18).card = 1428562679845888 := by
    have hz := card_permsCycleLengthsGeThree_of_decide
      (by decide : gGeThreeInt 18 = 1428562679845888)
    exact_mod_cast hz
  have h20 : (permsCycleLengthsGeThree 20).card = 542853814536802656 := by
    have hz := card_permsCycleLengthsGeThree_of_decide
      (by decide : gGeThreeInt 20 = 542853814536802656)
    exact_mod_cast hz
  rw [secretSantaAtLeastThreePairsProb_def,
    card_exactTwoCycleDerangements_of_two_mul_le (by decide : 2 * 0 ≤ 20),
    card_exactTwoCycleDerangements_of_two_mul_le (by decide : 2 * 1 ≤ 20),
    card_exactTwoCycleDerangements_of_two_mul_le (by decide : 2 * 2 ≤ 20),
    h20, h18, h16, numDerangements_twenty]
  norm_num [Nat.factorial]

/-- Choir $N = 20$ $7$-digit agreement (`arXiv:2003.06269v1`, Section IV, line 273):
the exact probability for $N = 20$ agrees with the asymptotic limit $1 - 13 e^{-1/2} / 8$
to within $10^{-7}$. -/
theorem secretSantaAtLeastThreePairsProb_twenty_approx :
    |secretSantaAtLeastThreePairsProb 20 - (1 - 13 * Real.exp (-1 / 2 : ℝ) / 8)| <
      (1 / 10000000 : ℝ) := by
  rw [secretSantaAtLeastThreePairsProb_twenty_val, abs_lt]
  obtain ⟨hlo, hhi⟩ := exp_neg_half_bounds 1.6487212706 1.6487212708
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlo hhi
  have hexp_eq : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1 / 2 : ℝ) := by norm_num
  rw [hexp_eq] at hlo hhi
  constructor <;> (ring_nf at *; linarith)

end AtLeastThreePairs

end Papers.arxiv_2003_06269
