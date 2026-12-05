module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Matsoukas, "The Smoluchowski
   Ensemble: Statistical Mechanics of Aggregation", arXiv:2009.07017 (v1),
   https://arxiv.org/abs/2009.07017, DOI: https://doi.org/10.3390/e22101181. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2009_07017.PartitionFn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shannon Functional, Scaling-Limit Thermodynamics, Second Law, and Stability

This module formalizes the homogeneous Shannon functional `shannonFunctional`, finite-size
microcanonical weight bounds, the generalized canonical most probable distribution `canonicalMPD`,
Euler's fundamental identity, partial derivatives $\beta$ and $\log q$, Legendre transformation,
Gibbs–Duhem relations, the Second Law variational inequality with an explicit non-vacuity witness,
and thermodynamic stability for Themis Matsoukas, *The Smoluchowski Ensemble: Statistical Mechanics
of Aggregation* (`arXiv:2009.07017v1`, *Entropy* 2020, 22(10), 1181) under standard Lean axioms.

## Main declarations

- `shannonFunctional`, `shannonFunctional_eq_neg_sum_mul_log`, `shannonFunctional_smul`,
  `hasDerivAt_shannonFunctional_coord`, `shannonFunctional_euler`, `shannonFunctional_add_ge`,
  `shannonFunctional_concave`: Shannon functional via `Real.negMulLog`.
- `microcanonical_weight_le_partitionFn`, `log_multiplicity_add_log_selectionFunctional_le`,
  `thermoProb_le_one`: finite-size microcanonical weight bounds.
- `canonicalMPD`, `euler_fundamental_intensive`, `euler_fundamental`, `hasDerivAt_logOmegaExt_fst`,
  `hasDerivAt_logOmegaExt_snd`, `legendre_logQ`, `hasDerivAt_logQ_of_euler_intensive`,
  `gibbs_duhem_intensive_of_extensive`, `hasDerivAt_comp_logQ_beta`: scaling-limit thermodynamics.
- `second_law_le`, `second_law_eq_iff`, `second_law_const_witness`, `stability_deriv_iff`,
  `stability_hasDerivAt_iff`, `concaveOn_logOmega_of_deriv_nonpos`: Second Law and stability.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 3, §3.2 (Eqs. (21)–(25), lines 463–500): `shannonFunctional`,
  `hasDerivAt_shannonFunctional_coord`, `shannonFunctional_euler`, `shannonFunctional_add_ge`,
  `shannonFunctional_concave`.
- Chapter 4 (line 620), Eq. (39) (line 684), Eq. (40) (line 697), Eqs. (42)–(43) (lines 719–721),
  Eq. (44) (line 732), Eq. (45) (line 742), Eq. (46) (line 756), Eq. (47) (line 774), Eq. (48)
  (line 785), and Table 2 (line 801): `canonicalMPD` and the thermodynamic identities above.
- Appendix A.3, Eq. (A18) (line 2047): `concaveOn_logOmega_of_deriv_nonpos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2009_07017

open scoped Nat Topology

noncomputable section

/-! ### Section 1: The Shannon Functional -/

/-- Homogeneous Shannon functional
$H(\mathbf{a}) = -\sum_{i \in s} a_i \log(a_i / \sum_{k \in s} a_k)$ via `Real.negMulLog`. -/
def shannonFunctional (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, Real.negMulLog (a i / ∑ k ∈ s, a k) * (∑ k ∈ s, a k)

lemma shannonFunctional_def (s : Finset ℕ) (a : ℕ → ℝ) :
    shannonFunctional s a = ∑ i ∈ s, Real.negMulLog (a i / ∑ k ∈ s, a k) * (∑ k ∈ s, a k) := by
  unfold shannonFunctional; rfl

/-- Explicit logarithmic sum form of `shannonFunctional` when the coordinate sum on `s` is
strictly positive. -/
theorem shannonFunctional_eq_neg_sum_mul_log {s : Finset ℕ} {a : ℕ → ℝ}
    (hA : 0 < ∑ k ∈ s, a k) :
    shannonFunctional s a = -∑ i ∈ s, a i * Real.log (a i / ∑ k ∈ s, a k) := by
  have hAne : ∑ k ∈ s, a k ≠ 0 := ne_of_gt hA
  unfold shannonFunctional; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.negMulLog_def]; field_simp

/-- Positive $1$-homogeneity of `shannonFunctional` under scaling by `c ≥ 0`. -/
theorem shannonFunctional_smul (s : Finset ℕ) (a : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    shannonFunctional s (fun i ↦ c * a i) = c * shannonFunctional s a := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [shannonFunctional]
  · unfold shannonFunctional; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_mul_left _ _ (ne_of_gt hc_pos)]; ring

/-- Coordinate partial derivative $\frac{\partial H(\mathbf{a})}{\partial a_i} =
-\log(a_i / \sum_k a_k)$ at an interior positive coordinate `a i > 0` (`a k ≥ 0` on `s`). -/
theorem hasDerivAt_shannonFunctional_coord {s : Finset ℕ} {a : ℕ → ℝ} {i : ℕ}
    (hi : i ∈ s) (hai : 0 < a i) (ha : ∀ k ∈ s, 0 ≤ a k) :
    HasDerivAt (fun x ↦ shannonFunctional s (Function.update a i x))
      (-Real.log (a i / ∑ k ∈ s, a k)) (a i) := by
  let A₀ := ∑ k ∈ s.erase i, a k
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun k hk ↦ ha k (Finset.mem_of_mem_erase hk)
  have hA_eq : ∑ k ∈ s, a k = a i + A₀ := by rw [← Finset.add_sum_erase s a hi]
  let c₀ := -∑ j ∈ s.erase i, a j * Real.log (a j)
  let g : ℝ → ℝ := fun x ↦ (Real.negMulLog x + c₀) + (x + A₀) * Real.log (x + A₀)
  have hev : (fun x ↦ shannonFunctional s (Function.update a i x)) =ᶠ[nhds (a i)] g := by
    filter_upwards [eventually_gt_nhds hai] with x hx
    have hxA : 0 < x + A₀ := by linarith
    have hsum_upd : ∑ k ∈ s, Function.update a i x k = x + A₀ := by
      rw [← Finset.add_sum_erase s _ hi, Function.update_self]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) x a
    rw [shannonFunctional_eq_neg_sum_mul_log (hsum_upd ▸ hxA), hsum_upd,
      ← Finset.add_sum_erase s _ hi, Function.update_self,
      Real.log_div (ne_of_gt hx) (ne_of_gt hxA)]
    have herase : ∑ j ∈ s.erase i, Function.update a i x j *
        Real.log (Function.update a i x j / (x + A₀)) =
        (∑ j ∈ s.erase i, a j * Real.log (a j)) - A₀ * Real.log (x + A₀) := by
      have hterm : ∀ j ∈ s.erase i, Function.update a i x j *
          Real.log (Function.update a i x j / (x + A₀)) =
          a j * Real.log (a j) - a j * Real.log (x + A₀) := fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rcases eq_or_lt_of_le (ha j (Finset.mem_of_mem_erase hj)) with hj0 | hj_pos
        · simp [← hj0]
        · rw [Real.log_div (ne_of_gt hj_pos) (ne_of_gt hxA)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [g, c₀]; rw [herase, Real.negMulLog_def]; ring
  have hA_pos : 0 < a i + A₀ := by linarith
  have hd1 : HasDerivAt (fun x ↦ Real.negMulLog x + c₀) (-Real.log (a i) - 1) (a i) :=
    (Real.hasDerivAt_negMulLog (ne_of_gt hai)).add_const c₀
  have hd2 : HasDerivAt (fun x ↦ (x + A₀) * Real.log (x + A₀))
      (Real.log (a i + A₀) + 1) (a i) := by
    have hcomp := (Real.hasDerivAt_mul_log (ne_of_gt hA_pos)).comp (a i)
      ((hasDerivAt_id (a i)).add_const A₀)
    have hfun : ((fun x ↦ x * Real.log x) ∘ fun x ↦ id x + A₀) =
        fun x ↦ (x + A₀) * Real.log (x + A₀) := by ext x; simp
    rw [hfun, mul_one] at hcomp; exact hcomp
  have hdg : HasDerivAt g (-Real.log (a i / ∑ k ∈ s, a k)) (a i) := by
    convert hd1.add hd2 using 1
    rw [hA_eq, Real.log_div (ne_of_gt hai) (ne_of_gt hA_pos)]; ring
  exact hdg.congr_of_eventuallyEq hev

/-- Euler homogeneity identity $H(\mathbf{a}) = \sum_{i \in s} a_i (-\log(a_i / \sum_k a_k))$. -/
theorem shannonFunctional_euler {s : Finset ℕ} {a : ℕ → ℝ} (hA : 0 < ∑ k ∈ s, a k) :
    ∑ i ∈ s, a i * (-Real.log (a i / ∑ k ∈ s, a k)) = shannonFunctional s a := by
  rw [shannonFunctional_eq_neg_sum_mul_log hA, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Superadditivity of the Shannon functional:
$H(\mathbf{a}) + H(\mathbf{b}) \le H(\mathbf{a} + \mathbf{b})$ for nonnegative vectors. -/
theorem shannonFunctional_add_ge {s : Finset ℕ} {a b : ℕ → ℝ}
    (hab : ∀ i ∈ s, 0 ≤ a i ∧ 0 ≤ b i) :
    shannonFunctional s a + shannonFunctional s b ≤ shannonFunctional s (a + b) := by
  let A := ∑ k ∈ s, a k; let B := ∑ k ∈ s, b k
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i hi ↦ (hab i hi).1
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i hi ↦ (hab i hi).2
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ (hab j hj).1)).mp hA0.symm i hi
    have hHa : shannonFunctional s a = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [ha0 i hi]
    have hHab : shannonFunctional s (a + b) = shannonFunctional s b :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hsum_eq : ∑ k ∈ s, (a + b) k = ∑ k ∈ s, b k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [ha0 k hk]
        simp only [Pi.add_apply] at hsum_eq ⊢; rw [hsum_eq, ha0 i hi, zero_add]
    linarith
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hb0 : ∀ i ∈ s, b i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ (hab j hj).2)).mp hB0.symm i hi
    have hHb : shannonFunctional s b = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hb0 i hi]
    have hHab : shannonFunctional s (a + b) = shannonFunctional s a :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hsum_eq : ∑ k ∈ s, (a + b) k = ∑ k ∈ s, a k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [hb0 k hk]
        simp only [Pi.add_apply] at hsum_eq ⊢; rw [hsum_eq, hb0 i hi, add_zero]
    linarith
  let C := A + B; have hC_pos : 0 < C := by linarith
  have hC_eq : ∑ k ∈ s, (a + b) k = C := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, A, B, C]
  have hα : 0 ≤ A / C := div_nonneg (le_of_lt hA_pos) (le_of_lt hC_pos)
  have hβ : 0 ≤ B / C := div_nonneg (le_of_lt hB_pos) (le_of_lt hC_pos)
  have hαβ : A / C + B / C = 1 := by rw [← add_div, div_self (ne_of_gt hC_pos)]
  unfold shannonFunctional; simp only [hC_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hAne : A ≠ 0 := ne_of_gt hA_pos; have hBne : B ≠ 0 := ne_of_gt hB_pos
  have hCne : C ≠ 0 := ne_of_gt hC_pos
  have hcomb : (A / C) * (a i / A) + (B / C) * (b i / B) = (a + b) i / C := by
    simp only [Pi.add_apply]; field_simp
  have hconc := Real.concaveOn_negMulLog.2
    (Set.mem_Ici.mpr (div_nonneg (hab i hi).1 (le_of_lt hA_pos)))
    (Set.mem_Ici.mpr (div_nonneg (hab i hi).2 (le_of_lt hB_pos))) hα hβ hαβ
  simp only [smul_eq_mul] at hconc; rw [hcomb] at hconc
  have hmul := mul_le_mul_of_nonneg_right hconc (le_of_lt hC_pos)
  calc Real.negMulLog (a i / A) * A + Real.negMulLog (b i / B) * B
      = ((A / C) * Real.negMulLog (a i / A) + (B / C) * Real.negMulLog (b i / B)) * C := by
        field_simp
    _ ≤ Real.negMulLog ((a + b) i / C) * C := hmul

/-- Concavity of the Shannon functional on the nonnegative cone. -/
theorem shannonFunctional_concave {s : Finset ℕ} {a b : ℕ → ℝ}
    (hab : ∀ i ∈ s, 0 ≤ a i ∧ 0 ≤ b i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * shannonFunctional s a + (1 - α) * shannonFunctional s b ≤
      shannonFunctional s (fun i ↦ α * a i + (1 - α) * b i) := by
  have h1α : 0 ≤ 1 - α := by linarith
  rw [← shannonFunctional_smul s a hα0, ← shannonFunctional_smul s b h1α]
  exact shannonFunctional_add_ge fun i hi ↦
    ⟨mul_nonneg hα0 (hab i hi).1, mul_nonneg h1α (hab i hi).2⟩

/-! ### Section 2: Finite-Size Microcanonical Weight Inequality -/

/-- Each distribution's microcanonical weight is bounded by the partition function:
$\mathbf{n}! W(\mathbf{n}) \le \Omega_{M,N}$. -/
theorem microcanonical_weight_le_partitionFn (K : AggKernel) {M N : ℕ} (n : FeasibleDist M N) :
    (multiplicity n.1 : ℝ) * selectionFunctional K M (M - N) n.1 ≤ partitionFn K M N := by
  rw [partitionFn_def]
  exact Finset.single_le_sum
    (f := fun m : FeasibleDist M N ↦
      (multiplicity m.1 : ℝ) * selectionFunctional K M (M - N) m.1)
    (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (selectionFunctional_nonneg K M (M - N) m.1))
    ((mem_ensembleFinset_iff M N n).mpr trivial)

/-- Finite-size extensive variational inequality:
$\log \mathbf{n}! + \log W(\mathbf{n}) \le \log \Omega_{M,N}$. -/
theorem log_multiplicity_add_log_selectionFunctional_le (K : AggKernel) {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    Real.log (multiplicity n.1 : ℝ) + Real.log (selectionFunctional K M (M - N) n.1) ≤
      Real.log (partitionFn K M N) := by
  have hm_pos : (0 : ℝ) < (multiplicity n.1 : ℝ) := Nat.cast_pos.mpr (multiplicity_pos n.1)
  have hW_pos : 0 < selectionFunctional K M (M - N) n.1 :=
    selectionFunctional_pos K (by omega)
      ⟨n.1, n.2.1, by rw [Nat.sub_sub_self hNM]; exact n.2.2.1, n.2.2.2⟩
  rw [← Real.log_mul hm_pos.ne' hW_pos.ne']
  exact Real.log_le_log (mul_pos hm_pos hW_pos) (microcanonical_weight_le_partitionFn K n)

/-- Every thermodynamic ensemble probability satisfies `thermoProb K M N n ≤ 1`. -/
theorem thermoProb_le_one (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (n : FeasibleDist M N) : thermoProb K M N n ≤ 1 := by
  rw [thermoProb_def]
  exact (div_le_one (partitionFn_pos K hN hNM)).mpr (microcanonical_weight_le_partitionFn K n)

/-! ### Section 3: Canonical MPD, Euler Relation, Partial Derivatives, and Gibbs–Duhem -/

/-- Generalized canonical most probable distribution $p^*_k = w^*_k \frac{e^{-\beta k}}{q}$. -/
def canonicalMPD (w : ℕ → ℝ) (β q : ℝ) (k : ℕ) : ℝ :=
  w k * Real.exp (-β * (k : ℝ)) / q

lemma canonicalMPD_def (w : ℕ → ℝ) (β q : ℝ) (k : ℕ) :
    canonicalMPD w β q k = w k * Real.exp (-β * (k : ℝ)) / q := by
  unfold canonicalMPD; rfl

lemma canonicalMPD_pos {w : ℕ → ℝ} {β q : ℝ} {k : ℕ} (hw : 0 < w k) (hq : 0 < q) :
    0 < canonicalMPD w β q k :=
  div_pos (mul_pos hw (Real.exp_pos _)) hq

lemma canonicalMPD_nonneg {w : ℕ → ℝ} {β q : ℝ} {k : ℕ} (hw : 0 ≤ w k) (hq : 0 ≤ q) :
    0 ≤ canonicalMPD w β q k :=
  div_nonneg (mul_nonneg hw (Real.exp_nonneg _)) hq

lemma log_canonicalMPD_div {w : ℕ → ℝ} {β q : ℝ} {k : ℕ} (hw : 0 < w k) (hq : 0 < q) :
    Real.log (canonicalMPD w β q k / w k) = -β * (k : ℝ) - Real.log q := by
  have hw_ne : w k ≠ 0 := ne_of_gt hw
  have hdiv : canonicalMPD w β q k / w k = Real.exp (-β * (k : ℝ)) / q := by
    unfold canonicalMPD; field_simp
  rw [hdiv, Real.log_div (Real.exp_ne_zero _) (ne_of_gt hq), Real.log_exp]

/-- Intensive Euler fundamental relation
$-\sum_k p^*_k \log(p^*_k / w^*_k) = \beta \bar{x} + \log q$. -/
theorem euler_fundamental_intensive {s : Finset ℕ} {w : ℕ → ℝ} {β q xBar : ℝ}
    (hq : 0 < q) (hw : ∀ k ∈ s, 0 < w k)
    (hsum : ∑ k ∈ s, canonicalMPD w β q k = 1)
    (hmean : ∑ k ∈ s, (k : ℝ) * canonicalMPD w β q k = xBar) :
    -∑ k ∈ s, canonicalMPD w β q k * Real.log (canonicalMPD w β q k / w k) =
      β * xBar + Real.log q := by
  have hterm : ∀ k ∈ s, canonicalMPD w β q k * Real.log (canonicalMPD w β q k / w k) =
      -β * ((k : ℝ) * canonicalMPD w β q k) - Real.log q * canonicalMPD w β q k := fun k hk ↦ by
    rw [log_canonicalMPD_div (hw k hk) hq]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hmean, hsum]; ring

/-- Extensive Euler fundamental equation $N \left(-\sum_k p^*_k \log(p^*_k / w^*_k)\right) =
\beta M + (\log q) N$. -/
theorem euler_fundamental {s : Finset ℕ} {w : ℕ → ℝ} {β q M N : ℝ}
    (hN : N ≠ 0) (hq : 0 < q) (hw : ∀ k ∈ s, 0 < w k)
    (hsum : ∑ k ∈ s, canonicalMPD w β q k = 1)
    (hmean : ∑ k ∈ s, (k : ℝ) * canonicalMPD w β q k = M / N) :
    N * (-∑ k ∈ s, canonicalMPD w β q k * Real.log (canonicalMPD w β q k / w k)) =
      β * M + Real.log q * N := by
  rw [euler_fundamental_intensive hq hw hsum hmean]; field_simp

/-- Partial derivative with respect to total mass $M$ of a $1$-homogeneous extensive partition
function $\log \Omega(M, N) = N \log \omega(M / N)$:
$\left(\frac{\partial \log \Omega}{\partial M}\right)_N = \beta(M / N)$. -/
theorem hasDerivAt_logOmegaExt_fst {logOmegaInt β : ℝ → ℝ} {M N : ℝ} (hN : N ≠ 0)
    (hOmega : HasDerivAt logOmegaInt (β (M / N)) (M / N)) :
    HasDerivAt (fun m ↦ N * logOmegaInt (m / N)) (β (M / N)) M := by
  have hcomp := (hOmega.comp M ((hasDerivAt_id M).div_const N)).const_mul N
  exact hcomp.congr_deriv (by field_simp)

/-- Partial derivative with respect to cluster count $N$ of a $1$-homogeneous extensive partition
function $\log \Omega(M, N) = N \log \omega(M / N)$ satisfying Euler's relation
$\log \omega(x) = \beta(x) x + \log q(x)$:
$\left(\frac{\partial \log \Omega}{\partial N}\right)_M = \log q(M / N)$. -/
theorem hasDerivAt_logOmegaExt_snd {logOmegaInt β q : ℝ → ℝ} {M N : ℝ} (hN : N ≠ 0)
    (hOmega : HasDerivAt logOmegaInt (β (M / N)) (M / N))
    (heuler : logOmegaInt (M / N) = β (M / N) * (M / N) + Real.log (q (M / N))) :
    HasDerivAt (fun n ↦ n * logOmegaInt (M / n)) (Real.log (q (M / N))) N := by
  have hdiv : HasDerivAt (fun n ↦ M / n) (-M / N ^ 2) N :=
    ((hasDerivAt_const N M).div (hasDerivAt_id N) hN).congr_deriv (by simp [id_eq])
  exact ((hasDerivAt_id N).mul (hOmega.comp N hdiv)).congr_deriv <| by
    simp only [Function.comp_apply, id_eq]; rw [heuler]; field_simp; ring

/-- Extensive Legendre transformation $\log Q = \log \Omega - M \left(\frac{\partial \log \Omega}
{\partial M}\right)_N = N \log q$. -/
theorem legendre_logQ {logOmegaInt β logQ : ℝ → ℝ} {M N : ℝ} (hN : N ≠ 0)
    (heuler : logOmegaInt (M / N) = β (M / N) * (M / N) + logQ (M / N)) :
    N * logOmegaInt (M / N) - M * β (M / N) = N * logQ (M / N) := by
  rw [heuler]; field_simp; ring

/-- Differential Gibbs–Duhem identity along an intensive thermodynamic curve
$\log \omega(\bar{x}) = \beta(\bar{x})\bar{x} + \log q(\bar{x})$ with
$\frac{d\log\omega}{d\bar{x}} = \beta(\bar{x})$:
$\frac{d\log q}{d\bar{x}} = -\bar{x}\frac{d\beta}{d\bar{x}}$. -/
theorem hasDerivAt_logQ_of_euler_intensive {logOmega β logQ : ℝ → ℝ} {xBar dβ : ℝ}
    (heuler : ∀ᶠ x in 𝓝 xBar, logOmega x = β x * x + logQ x)
    (homega : HasDerivAt logOmega (β xBar) xBar)
    (hβ : HasDerivAt β dβ xBar) :
    HasDerivAt logQ (-xBar * dβ) xBar := by
  have hsub : HasDerivAt (fun x ↦ logOmega x - β x * x)
      (β xBar - (dβ * xBar + β xBar * 1)) xBar :=
    homega.sub (hβ.mul (hasDerivAt_id' xBar))
  rw [show β xBar - (dβ * xBar + β xBar * 1) = -xBar * dβ by ring] at hsub
  exact hsub.congr_of_eventuallyEq (heuler.mono fun x hx ↦ by linarith)

/-- Extensive and intensive algebraic forms of the Gibbs–Duhem identity
$M d\beta + N d\log q = 0$. -/
theorem gibbs_duhem_intensive_of_extensive {M N dβ dlogQ : ℝ} (hN : N ≠ 0)
    (hgd : M * dβ + N * dlogQ = 0) : (M / N) * dβ + dlogQ = 0 := by
  calc (M / N) * dβ + dlogQ = (M * dβ + N * dlogQ) / N := by field_simp
    _ = 0 := by rw [hgd, zero_div]

/-- Canonical derivative identity $\bar{x} = -\frac{d\log q}{d\beta}$ along an inverse
parameterization $\bar{x}(\beta)$. -/
theorem hasDerivAt_comp_logQ_beta {logQ xOfBeta : ℝ → ℝ} {β₀ xBar dβ_dx dx_dβ : ℝ}
    (hx_eq : xOfBeta β₀ = xBar)
    (hlogQ : HasDerivAt logQ (-xBar * dβ_dx) xBar)
    (hx : HasDerivAt xOfBeta dx_dβ β₀)
    (hinv : dβ_dx * dx_dβ = 1) :
    HasDerivAt (fun b ↦ logQ (xOfBeta b)) (-xBar) β₀ :=
  ((hx_eq ▸ hlogQ).comp β₀ hx).congr_deriv <| by
    rw [hx_eq]
    calc (-xBar * dβ_dx) * dx_dβ = -xBar * (dβ_dx * dx_dβ) := by ring
      _ = -xBar := by rw [hinv, mul_one]

/-! ### Section 4: Second Law Variational Inequality, Witness, and Stability -/

private lemma second_law_kl_identity {s : Finset ℕ} {w : ℕ → ℝ} {β q xBar : ℝ}
    (hq : 0 < q) (hw : ∀ k ∈ s, 0 < w k)
    (hpStar_sum : ∑ k ∈ s, canonicalMPD w β q k = 1)
    {p : ℕ → ℝ} (hp_nonneg : ∀ k ∈ s, 0 ≤ p k)
    (hp_sum : ∑ k ∈ s, p k = 1)
    (hp_mean : ∑ k ∈ s, (k : ℝ) * p k = xBar) :
    (β * xBar + Real.log q) - (-∑ k ∈ s, p k * Real.log (p k / w k)) =
      ∑ k ∈ s, canonicalMPD w β q k *
        ((1 - p k / canonicalMPD w β q k) - Real.negMulLog (p k / canonicalMPD w β q k)) := by
  let pStar := canonicalMPD w β q
  have h1 : ∑ k ∈ s, pStar k * (1 - p k / pStar k) = 0 := by
    have hterm1 : ∀ k ∈ s, pStar k * (1 - p k / pStar k) = pStar k - p k := fun k hk ↦ by
      have hpS_ne : pStar k ≠ 0 := ne_of_gt (canonicalMPD_pos (hw k hk) hq); field_simp
    rw [Finset.sum_congr rfl hterm1, Finset.sum_sub_distrib, hpStar_sum, hp_sum, sub_self]
  have h2 : ∑ k ∈ s, pStar k * Real.negMulLog (p k / pStar k) =
      (-∑ k ∈ s, p k * Real.log (p k / w k)) - (β * xBar + Real.log q) := by
    have hterm2 : ∀ k ∈ s, pStar k * Real.negMulLog (p k / pStar k) =
        -(p k * Real.log (p k / w k)) + p k * (-β * (k : ℝ) - Real.log q) := fun k hk ↦ by
      have hpS_pos : 0 < pStar k := canonicalMPD_pos (hw k hk) hq
      have hpS_ne : pStar k ≠ 0 := ne_of_gt hpS_pos
      have hw_pos : 0 < w k := hw k hk; have hw_ne : w k ≠ 0 := ne_of_gt hw_pos
      rcases eq_or_lt_of_le (hp_nonneg k hk) with hpk0 | hpk_pos
      · rw [← hpk0]; simp
      · have hdiv_eq : p k / w k = (p k / pStar k) * (pStar k / w k) := by field_simp
        rw [hdiv_eq, Real.log_mul (ne_of_gt (div_pos hpk_pos hpS_pos))
          (ne_of_gt (div_pos hpS_pos hw_pos)), log_canonicalMPD_div hw_pos hq, Real.negMulLog_def]
        field_simp; ring
    rw [Finset.sum_congr rfl hterm2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hlin : ∑ k ∈ s, p k * (-β * (k : ℝ) - Real.log q) = -(β * xBar + Real.log q) := by
      rw [Finset.sum_congr rfl fun k _ ↦ show p k * (-β * (k : ℝ) - Real.log q) =
          -β * ((k : ℝ) * p k) - Real.log q * p k by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_mean, hp_sum]; ring
    rw [hlin]; ring
  simp only [pStar] at h1 h2
  simp_rw [mul_sub] at h1 ⊢; rw [Finset.sum_sub_distrib, h1, h2]; ring

/-- Second Law / Variational Inequality: among all probability distributions `p` on `s` with mean
`xBar`, the generalized canonical MPD maximizes $-\sum_k p_k \log(p_k / w^*_k)$ with maximum
$\beta \bar{x} + \log q$. -/
theorem second_law_le {s : Finset ℕ} {w : ℕ → ℝ} {β q xBar : ℝ}
    (hq : 0 < q) (hw : ∀ k ∈ s, 0 < w k)
    (hpStar_sum : ∑ k ∈ s, canonicalMPD w β q k = 1)
    {p : ℕ → ℝ} (hp_nonneg : ∀ k ∈ s, 0 ≤ p k)
    (hp_sum : ∑ k ∈ s, p k = 1)
    (hp_mean : ∑ k ∈ s, (k : ℝ) * p k = xBar) :
    -∑ k ∈ s, p k * Real.log (p k / w k) ≤ β * xBar + Real.log q := by
  have hgap := second_law_kl_identity hq hw hpStar_sum hp_nonneg hp_sum hp_mean
  have hnonneg : 0 ≤ ∑ k ∈ s, canonicalMPD w β q k *
      ((1 - p k / canonicalMPD w β q k) - Real.negMulLog (p k / canonicalMPD w β q k)) :=
    Finset.sum_nonneg fun k hk ↦ by
      have hpS_pos : 0 < canonicalMPD w β q k := canonicalMPD_pos (hw k hk) hq
      exact mul_nonneg (le_of_lt hpS_pos)
        (sub_nonneg.mpr (Real.negMulLog_le_one_sub_self
          (div_nonneg (hp_nonneg k hk) (le_of_lt hpS_pos))))
  linarith

/-- Strict equality characterization for the Second Law variational inequality: equality holds if
and only if `p` coincides with `canonicalMPD w β q` everywhere on `s`. -/
theorem second_law_eq_iff {s : Finset ℕ} {w : ℕ → ℝ} {β q xBar : ℝ}
    (hq : 0 < q) (hw : ∀ k ∈ s, 0 < w k)
    (hpStar_sum : ∑ k ∈ s, canonicalMPD w β q k = 1)
    {p : ℕ → ℝ} (hp_nonneg : ∀ k ∈ s, 0 ≤ p k)
    (hp_sum : ∑ k ∈ s, p k = 1)
    (hp_mean : ∑ k ∈ s, (k : ℝ) * p k = xBar) :
    -∑ k ∈ s, p k * Real.log (p k / w k) = β * xBar + Real.log q ↔
      ∀ k ∈ s, p k = canonicalMPD w β q k := by
  let pStar := canonicalMPD w β q
  constructor
  · intro heq
    have hgap := second_law_kl_identity hq hw hpStar_sum hp_nonneg hp_sum hp_mean
    rw [heq, sub_self] at hgap
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ by
      have hpS_pos : 0 < pStar k := canonicalMPD_pos (hw k hk) hq
      exact mul_nonneg (le_of_lt hpS_pos)
        (sub_nonneg.mpr (Real.negMulLog_le_one_sub_self
          (div_nonneg (hp_nonneg k hk) (le_of_lt hpS_pos))))).mp hgap.symm
    intro k hk; have hpS_pos : 0 < pStar k := canonicalMPD_pos (hw k hk) hq
    have hdiff0 : (1 - p k / pStar k) - Real.negMulLog (p k / pStar k) = 0 :=
      Or.resolve_left (mul_eq_zero.mp (hall_zero k hk)) (ne_of_gt hpS_pos)
    have hratio1 : p k / pStar k = 1 := by
      by_contra hne
      have hlt := Real.negMulLog_lt_one_sub_self
        (div_nonneg (hp_nonneg k hk) (le_of_lt hpS_pos)) hne
      linarith
    exact (div_eq_one_iff_eq (ne_of_gt hpS_pos)).mp hratio1
  · intro hp_eq
    have hsum_eq : ∑ k ∈ s, p k * Real.log (p k / w k) =
        ∑ k ∈ s, pStar k * Real.log (pStar k / w k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hp_eq k hk]
    have hmeanStar : ∑ k ∈ s, (k : ℝ) * pStar k = xBar := by
      rw [← hp_mean]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hp_eq k hk]
    rw [hsum_eq]; exact euler_fundamental_intensive hq hw hpStar_sum hmeanStar

/-- Explicit non-vacuity witness demonstrating that the hypotheses of `euler_fundamental_intensive`,
`second_law_le`, and `second_law_eq_iff` are jointly inhabited on `{1, 2, 3}` with `w = 1`,
`β = log 2`, `q = 7/8`, and `xBar = 11/7`, together with a competing distribution achieving
strict inequality. -/
theorem second_law_const_witness :
    let s : Finset ℕ := Finset.Icc 1 3
    let w : ℕ → ℝ := fun _ ↦ 1
    let β : ℝ := Real.log 2
    let q : ℝ := 7 / 8
    let p : ℕ → ℝ := fun k ↦ if k = 1 then 5 / 7 else if k = 3 then 2 / 7 else 0
    ∑ k ∈ s, canonicalMPD w β q k = 1 ∧
      ∑ k ∈ s, (k : ℝ) * canonicalMPD w β q k = 11 / 7 ∧
      -∑ k ∈ s, p k * Real.log (p k / w k) < β * (11 / 7) + Real.log q := by
  intro s w β q p
  have hs : s = {1, 2, 3} := by decide
  have h1 : canonicalMPD w β q 1 = 4 / 7 := by
    rw [canonicalMPD_def]; simp only [w, β, q, Nat.cast_one, mul_one, one_mul, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h2 : canonicalMPD w β q 2 = 2 / 7 := by
    rw [canonicalMPD_def]; simp only [w, β, q, Nat.cast_ofNat, one_mul]
    rw [show -Real.log 2 * 2 = (-2 : ℝ) * Real.log 2 by ring, ← Real.log_rpow (by norm_num),
      Real.exp_log (by norm_num)]
    norm_num
  have h3 : canonicalMPD w β q 3 = 1 / 7 := by
    rw [canonicalMPD_def]; simp only [w, β, q, Nat.cast_ofNat, one_mul]
    rw [show -Real.log 2 * 3 = (-3 : ℝ) * Real.log 2 by ring, ← Real.log_rpow (by norm_num),
      Real.exp_log (by norm_num)]
    norm_num
  have hsum3 : ∀ f : ℕ → ℝ, ∑ k ∈ s, f k = f 1 + f 2 + f 3 := fun f ↦ by
    rw [hs]; simp [add_assoc]
  have hmpd_sum : ∑ k ∈ s, canonicalMPD w β q k = 1 := by
    rw [hsum3, h1, h2, h3]; norm_num
  have hmpd_mean : ∑ k ∈ s, (k : ℝ) * canonicalMPD w β q k = 11 / 7 := by
    rw [hsum3, h1, h2, h3]; norm_num
  have hp_nn : ∀ k ∈ s, 0 ≤ p k := fun k _ ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp_sum : ∑ k ∈ s, p k = 1 := by rw [hsum3]; norm_num [p]
  have hp_mean : ∑ k ∈ s, (k : ℝ) * p k = 11 / 7 := by rw [hsum3]; norm_num [p]
  have hle := second_law_le (by norm_num : 0 < q) (fun _ _ ↦ zero_lt_one) hmpd_sum hp_nn hp_sum
    hp_mean
  have hne : -∑ k ∈ s, p k * Real.log (p k / w k) ≠ β * (11 / 7) + Real.log q := by
    intro heq
    have hall := (second_law_eq_iff (by norm_num : 0 < q) (fun _ _ ↦ zero_lt_one) hmpd_sum
      hp_nn hp_sum hp_mean).mp heq 2 (by decide)
    rw [h2] at hall; norm_num [p] at hall
  exact ⟨hmpd_sum, hmpd_mean, lt_of_le_of_ne hle hne⟩

/-- Thermodynamic stability equivalence $\frac{d\beta}{d\bar{x}} \le 0 \iff
\frac{d\log q}{d\bar{x}} \ge 0$ for $\bar{x} > 0$. -/
theorem stability_deriv_iff {xBar dβ : ℝ} (hx : 0 < xBar) :
    dβ ≤ 0 ↔ 0 ≤ -xBar * dβ :=
  ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Derivative-level thermodynamic stability equivalence under the Gibbs–Duhem relation
$\frac{d\log q}{d\bar{x}} = -\bar{x}\frac{d\beta}{d\bar{x}}$. -/
theorem stability_hasDerivAt_iff {logQ : ℝ → ℝ} {xBar dβ dlogQ : ℝ}
    (hx : 0 < xBar) (hlogQ : HasDerivAt logQ dlogQ xBar)
    (hgd : HasDerivAt logQ (-xBar * dβ) xBar) :
    dβ ≤ 0 ↔ 0 ≤ dlogQ := by
  rw [hlogQ.unique hgd]; exact stability_deriv_iff hx

/-- Concavity of the intensive partition function $\log \omega(\bar{x})$ on $(0, \infty)$ is
implied by $\frac{d\beta}{d\bar{x}} \le 0$. -/
theorem concaveOn_logOmega_of_deriv_nonpos {logOmega β dβ : ℝ → ℝ}
    (hcont : ContinuousOn logOmega (Set.Ioi 0))
    (hβ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt logOmega (β x) x)
    (hdβ : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt β (dβ x) x)
    (hnonpos : ∀ x ∈ Set.Ioi (0 : ℝ), dβ x ≤ 0) :
    ConcaveOn ℝ (Set.Ioi 0) logOmega := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0) hcont (f' := β) (f'' := dβ) ?_ ?_ ?_
  · intro x hx; rw [interior_Ioi] at hx; exact (hβ x hx).hasDerivWithinAt
  · intro x hx; rw [interior_Ioi] at hx; exact (hdβ x hx).hasDerivWithinAt
  · intro x hx; rw [interior_Ioi] at hx; exact hnonpos x hx

end

end Papers.arxiv_2009_07017
