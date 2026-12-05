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

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2009_07017.GibbsKernels
public import Papers.arxiv_2009_07017.Thermodynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase Behavior, Concavity of the Partition Function, and the Sol–Gel Transition

This module formalizes partition-function concavity and supermultiplicativity, the stability
landscape of homogeneous power-law kernels, and the sol–gel phase-splitting transition for Themis
Matsoukas, *The Smoluchowski Ensemble: Statistical Mechanics of Aggregation* (`arXiv:2009.07017v1`,
*Entropy* 2020, 22(10), 1181) under standard Lean axioms.

## Main declarations

- Concavity and supermultiplicativity: `concaveOn_iff_superadditive_of_posHom`, `feasibleDistAdd`,
  `multiplicity_mul_le_add`, `unbiasedPartitionFn_mul_le_add`,
  `microcanonical_weight_mul_le_partitionFn_add`, `shannon_add_logW_superadd`,
  `gibbsSelectionFunctional_mul_eq_add`,
  `microcanonical_weight_mul_le_partitionFn_add_of_isGibbsClusterWeight`.
- Power-law stability: `AggKernel.brownian`, `AggKernel.brownian_diag`,
  `AggKernel.floryStockmayer`, `AggKernel.tendsto_floryStockmayer_atTop`, `AggKernel.powerLaw`,
  `powerLawBeta`, `powerLawQ`, `hasDerivAt_powerLawBeta`, `hasDerivAt_powerLawQ`,
  `powerLaw_stable_of_le_one`, `powerLaw_stable_on_Ioo`, `powerLaw_unstable_on_Ioo`,
  `criticalMeanSize`, `powerLaw_stable_boundary_iff`, `hasDerivAt_powerLawBeta_xbar`,
  `hasDerivAt_powerLawQ_xbar`, `hasDerivAt_log_powerLawQ_xbar`.
- Sol–gel phase transition: `maxClusterMass`, `giant_cluster_sum_le_one`, `solMassFraction`,
  `gelMassFraction`, `solMassFraction_add_gelMassFraction_eq_one`, `tieLineSolFraction`,
  `tieLineGelFraction`, `tieLineSolMeanSize`, `tieLineSolFraction_add_gelFraction`,
  `existsUnique_retracing_thetaSol`, `flory_prod_retracing_solution`, `tieLine_postGel_bounds`.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Appendix A.3 (lines 1969–2064, Eqs. (A13)–(A20), including Eq. (A18) at line 2047 and Eq. (A20)
  at line 2060): concavity and supermultiplicativity results.
- Chapter 2, Table 1 (lines 248–250) and Chapter 6, §6.1 (line 1304; Eq. (83), line 1312;
  Eq. (85), line 1341; Eq. (86), line 1351; Eq. (88), line 1373; Fig. 4, lines 1293–1298):
  power-law kernel family, multipliers, and stability threshold.
- Chapter 6, §6.2 (line 1381; Eq. (89), lines 1402–1413; Eq. (90), line 1423; Eq. (93),
  line 1474; Eq. (94), line 1488; Eq. (95), line 1498; lines 1524, 1562):
  giant-cluster uniqueness, repaired mass-weighted sol/gel fractions, and retracing tie line.

## Formalization notes

- Formalization Note 7 in `README.md` (`## Formalization Notes`): Eq. (89) (lines 1402–1413) omits
  cluster mass weight $k$ in $\phi_{\mathrm{sol}}$ and $\phi_{\mathrm{gel}}$; counterexample in
  `ContinuousLimit.lean`, repaired weighted definitions proved here.
-/

public section

namespace Papers.arxiv_2009_07017

open Finset
open scoped Nat Topology

noncomputable section

private lemma feasible_support_subset_Icc_M {M N : ℕ} (n : FeasibleDist M N) (hN : 1 ≤ N)
    (hNM : N ≤ M) : n.1.support ⊆ Icc 1 M :=
  n.support_subset_Icc_one_M hN hNM

/-! ### Section 1: Concavity and Superadditivity of the Partition Function -/

/-- A function on a convex cone closed under addition and positive scaling that is positively
homogeneous of degree $1$ is concave if and only if it is superadditive. -/
theorem concaveOn_iff_superadditive_of_posHom {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : Set V} (hconv : Convex ℝ C) (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hsmul : ∀ {c : ℝ}, 0 < c → ∀ x ∈ C, c • x ∈ C)
    {f : V → ℝ} (hhom : ∀ {c : ℝ}, 0 ≤ c → ∀ x ∈ C, f (c • x) = c * f x) :
    ConcaveOn ℝ C f ↔ ∀ x ∈ C, ∀ y ∈ C, f x + f y ≤ f (x + y) := by
  refine ⟨fun hconc x hx y hy ↦ ?_, fun hsup ↦ ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have h1 := hconc.2 hx hy hhalf.le hhalf.le (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hsm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by rw [smul_add]
    rw [hsm, hhom hhalf.le (x + y) (hadd x hx y hy), smul_eq_mul, smul_eq_mul] at h1
    linarith
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · calc a * f x + b * f y = f (a • x) + f (b • y) := by rw [hhom ha x hx, hhom hb y hy]
          _ ≤ f (a • x + b • y) := hsup (a • x) (hsmul ha_pos x hx) (b • y) (hsmul hb_pos y hy)

/-- Direct sum of two microcanonical distributions $\mathbf{n}_A \in \mathcal{E}_{M_A, N_A}$ and
$\mathbf{n}_B \in \mathcal{E}_{M_B, N_B}$ belongs to $\mathcal{E}_{M_A + M_B, N_A + N_B}$. -/
def feasibleDistAdd {MA NA MB NB : ℕ} (nA : FeasibleDist MA NA) (nB : FeasibleDist MB NB) :
    FeasibleDist (MA + MB) (NA + NB) :=
  ⟨nA.1 + nB.1,
    by rw [Finsupp.coe_add, Pi.add_apply, nA.apply_zero, nB.apply_zero],
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), nA.sum_count, nB.sum_count],
    by rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun i b₁ b₂ ↦ Nat.mul_add i b₁ b₂),
         nA.sum_mass, nB.sum_mass]⟩

@[simp] lemma feasibleDistAdd_val {MA NA MB NB : ℕ} (nA : FeasibleDist MA NA)
    (nB : FeasibleDist MB NB) : (feasibleDistAdd nA nB).1 = nA.1 + nB.1 := by
  unfold feasibleDistAdd; rfl

private lemma multinomial_mul_le_add (s : Finset ℕ) (a b : ℕ → ℕ) :
    Nat.multinomial s a * Nat.multinomial s b ≤ Nat.multinomial s (a + b) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Nat.multinomial_insert hx, Nat.multinomial_insert hx, Nat.multinomial_insert hx]
    have hchoose : (a x + ∑ i ∈ s, a i).choose (a x) * (b x + ∑ i ∈ s, b i).choose (b x) ≤
        ((a + b) x + ∑ i ∈ s, (a + b) i).choose ((a + b) x) := by
      have hv := Nat.add_choose_eq (a x + ∑ i ∈ s, a i) (b x + ∑ i ∈ s, b i) (a x + b x)
      have hsum_eq : (a x + ∑ i ∈ s, a i) + (b x + ∑ i ∈ s, b i) =
          (a + b) x + ∑ i ∈ s, (a + b) i := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
      rw [hsum_eq] at hv
      exact hv ▸ Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
          (a x + ∑ i ∈ s, a i).choose kl.1 * (b x + ∑ i ∈ s, b i).choose kl.2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_antidiagonal (a := (a x, b x)).mpr rfl)
    calc ((a x + ∑ i ∈ s, a i).choose (a x) * Nat.multinomial s a) *
          ((b x + ∑ i ∈ s, b i).choose (b x) * Nat.multinomial s b)
        = ((a x + ∑ i ∈ s, a i).choose (a x) * (b x + ∑ i ∈ s, b i).choose (b x)) *
            (Nat.multinomial s a * Nat.multinomial s b) := by ring
      _ ≤ ((a + b) x + ∑ i ∈ s, (a + b) i).choose ((a + b) x) * Nat.multinomial s (a + b) :=
          Nat.mul_le_mul hchoose ih

/-- Supermultiplicativity of multinomial multiplicities:
$\mathbf{n}_A! \, \mathbf{n}_B! \le (\mathbf{n}_A + \mathbf{n}_B)!$. -/
theorem multiplicity_mul_le_add (a b : ℕ →₀ ℕ) :
    multiplicity a * multiplicity b ≤ multiplicity (a + b) := by
  let s := a.support ∪ b.support
  have ha : a.support ⊆ s := Finset.subset_union_left
  have hb : b.support ⊆ s := Finset.subset_union_right
  have hab : (a + b).support ⊆ s := Finsupp.support_add
  rw [multiplicity_def, multiplicity_def, multiplicity_def,
    Finsupp.multinomial_eq_of_support_subset ha,
    Finsupp.multinomial_eq_of_support_subset hb, Finsupp.multinomial_eq_of_support_subset hab]
  exact multinomial_mul_le_add s a b

/-- Unbiased partition function supermultiplicativity (constant-kernel case):
$\Omega^\circ_{M_A, N_A} \Omega^\circ_{M_B, N_B} \le \Omega^\circ_{M_A + M_B, N_A + N_B}$
for all $1 \le N_A \le M_A$ and $1 \le N_B \le M_B$. -/
theorem unbiasedPartitionFn_mul_le_add {MA NA MB NB : ℕ}
    (hNA : 1 ≤ NA) (hNAMA : NA ≤ MA) (hNB : 1 ≤ NB) (hNBMB : NB ≤ MB) :
    unbiasedPartitionFn MA NA * unbiasedPartitionFn MB NB ≤
      unbiasedPartitionFn (MA + MB) (NA + NB) := by
  rw [unbiasedPartitionFn_def, unbiasedPartitionFn_def, unbiasedPartitionFn_def]
  have hv := Nat.add_choose_eq (MA - 1) (MB - 1) ((NA - 1) + (NB - 1))
  have h1 : (MA - 1).choose (NA - 1) * (MB - 1).choose (NB - 1) ≤
      ((MA - 1) + (MB - 1)).choose ((NA - 1) + (NB - 1)) := by
    rw [hv]
    exact Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
        (MA - 1).choose kl.1 * (MB - 1).choose kl.2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_antidiagonal (a := (NA - 1, NB - 1)).mpr rfl)
  have h2 : ((MA - 1) + (MB - 1)).choose ((NA - 1) + (NB - 1)) ≤
      (MA + MB - 1).choose (NA + NB - 1) := by
    rw [show (MA - 1) + (MB - 1) = MA + MB - 2 by omega,
      show (NA - 1) + (NB - 1) = NA + NB - 2 by omega,
      show MA + MB - 1 = (MA + MB - 2) + 1 by omega,
      show NA + NB - 1 = (NA + NB - 2) + 1 by omega,
      Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  exact h1.trans h2

/-- Microcanonical weight bound for composite distributions: for any
$\mathbf{n}_A \in \mathcal{E}_{M_A, N_A}$ and $\mathbf{n}_B \in \mathcal{E}_{M_B, N_B}$ and any
supermultiplicative selection functional $W$,
$(\mathbf{n}_A! W(\mathbf{n}_A))(\mathbf{n}_B! W(\mathbf{n}_B)) \le \Omega_{M_A + M_B, N_A + N_B}$.
-/
theorem microcanonical_weight_mul_le_partitionFn_add (K : AggKernel) {MA NA MB NB : ℕ}
    (nA : FeasibleDist MA NA) (nB : FeasibleDist MB NB)
    (hW : selectionFunctional K MA (MA - NA) nA.1 * selectionFunctional K MB (MB - NB) nB.1 ≤
      selectionFunctional K (MA + MB) (MA + MB - (NA + NB)) (nA.1 + nB.1)) :
    ((multiplicity nA.1 : ℝ) * selectionFunctional K MA (MA - NA) nA.1) *
      ((multiplicity nB.1 : ℝ) * selectionFunctional K MB (MB - NB) nB.1) ≤
    partitionFn K (MA + MB) (NA + NB) := by
  have hm : (multiplicity nA.1 : ℝ) * (multiplicity nB.1 : ℝ) ≤
      (multiplicity (nA.1 + nB.1) : ℝ) := by
    exact_mod_cast multiplicity_mul_le_add nA.1 nB.1
  have hw_nn : 0 ≤ selectionFunctional K MA (MA - NA) nA.1 *
      selectionFunctional K MB (MB - NB) nB.1 :=
    mul_nonneg (selectionFunctional_nonneg K MA _ _) (selectionFunctional_nonneg K MB _ _)
  have hle_sum :
      ((multiplicity nA.1 : ℝ) * (multiplicity nB.1 : ℝ)) *
        (selectionFunctional K MA (MA - NA) nA.1 * selectionFunctional K MB (MB - NB) nB.1) ≤
      (multiplicity (nA.1 + nB.1) : ℝ) *
        selectionFunctional K (MA + MB) (MA + MB - (NA + NB)) (nA.1 + nB.1) :=
    mul_le_mul hm hW hw_nn (Nat.cast_nonneg _)
  have hle_single :
      ((multiplicity nA.1 : ℝ) * selectionFunctional K MA (MA - NA) nA.1) *
        ((multiplicity nB.1 : ℝ) * selectionFunctional K MB (MB - NB) nB.1) ≤
      (multiplicity (feasibleDistAdd nA nB).1 : ℝ) *
        selectionFunctional K (MA + MB) (MA + MB - (NA + NB)) (feasibleDistAdd nA nB).1 := by
    rw [feasibleDistAdd_val]
    calc ((multiplicity nA.1 : ℝ) * selectionFunctional K MA (MA - NA) nA.1) *
          ((multiplicity nB.1 : ℝ) * selectionFunctional K MB (MB - NB) nB.1)
        = ((multiplicity nA.1 : ℝ) * (multiplicity nB.1 : ℝ)) *
            (selectionFunctional K MA (MA - NA) nA.1 *
              selectionFunctional K MB (MB - NB) nB.1) := by ring
      _ ≤ (multiplicity (nA.1 + nB.1) : ℝ) *
            selectionFunctional K (MA + MB) (MA + MB - (NA + NB)) (nA.1 + nB.1) := hle_sum
  have hmem : feasibleDistAdd nA nB ∈ ensembleFinset (MA + MB) (NA + NB) :=
    (mem_ensembleFinset_iff (MA + MB) (NA + NB) (feasibleDistAdd nA nB)).mpr trivial
  rw [partitionFn_def]
  exact hle_single.trans (Finset.single_le_sum
    (f := fun m : FeasibleDist (MA + MB) (NA + NB) ↦
      (multiplicity m.1 : ℝ) * selectionFunctional K (MA + MB) (MA + MB - (NA + NB)) m.1)
    (fun m _ ↦ mul_nonneg (Nat.cast_nonneg (multiplicity m.1))
      (selectionFunctional_nonneg K (MA + MB) (MA + MB - (NA + NB)) m.1)) hmem)

/-- Variational superadditivity of the extensive log-weight $H(\mathbf{n}) + \log W(\mathbf{n})$. -/
theorem shannon_add_logW_superadd {s : Finset ℕ} {a b : ℕ → ℝ} {logW : (ℕ → ℝ) → ℝ}
    (hab : ∀ i ∈ s, 0 ≤ a i ∧ 0 ≤ b i)
    (hW : logW a + logW b ≤ logW (a + b)) :
    (shannonFunctional s a + logW a) + (shannonFunctional s b + logW b) ≤
      shannonFunctional s (a + b) + logW (a + b) := by
  linarith [shannonFunctional_add_ge hab]

/-- Product-form Gibbs selection functionals are strictly multiplicative under disjoint cluster
composition: $W(\mathbf{n}_A + \mathbf{n}_B) = W(\mathbf{n}_A) W(\mathbf{n}_B)$. -/
theorem gibbsSelectionFunctional_mul_eq_add (w : ℕ → ℝ) {MA NA MB NB : ℕ}
    (nA : FeasibleDist MA NA) (nB : FeasibleDist MB NB)
    (hNA : 1 ≤ NA) (hNAMA : NA ≤ MA) (hNB : 1 ≤ NB) (hNBMB : NB ≤ MB) :
    gibbsSelectionFunctional w MA nA.1 * gibbsSelectionFunctional w MB nB.1 =
      gibbsSelectionFunctional w (MA + MB) (nA.1 + nB.1) := by
  have hsubA : Icc 1 MA ⊆ Icc 1 (MA + MB) := Icc_subset_Icc_right (Nat.le_add_right _ _)
  have hsubB : Icc 1 MB ⊆ Icc 1 (MA + MB) := Icc_subset_Icc_right (Nat.le_add_left _ _)
  have hA : gibbsSelectionFunctional w MA nA.1 =
      ∏ i ∈ Icc 1 (MA + MB), w i ^ nA.1 i := by
    rw [gibbsSelectionFunctional_def]
    refine prod_subset hsubA fun i _ hnot ↦ ?_
    have hn0 : nA.1 i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦
      hnot (nA.support_subset_Icc_one_M hNA hNAMA hs)
    rw [hn0, pow_zero]
  have hB : gibbsSelectionFunctional w MB nB.1 =
      ∏ i ∈ Icc 1 (MA + MB), w i ^ nB.1 i := by
    rw [gibbsSelectionFunctional_def]
    refine prod_subset hsubB fun i _ hnot ↦ ?_
    have hn0 : nB.1 i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦
      hnot (nB.support_subset_Icc_one_M hNB hNBMB hs)
    rw [hn0, pow_zero]
  rw [hA, hB, ← prod_mul_distrib, gibbsSelectionFunctional_def]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.coe_add, Pi.add_apply, pow_add]

/-- Concrete partition-function supermultiplicativity for any kernel `K` solving
`IsGibbsClusterWeight K w`, discharging the selection-functional multiplicativity hypothesis
unconditionally. -/
theorem microcanonical_weight_mul_le_partitionFn_add_of_isGibbsClusterWeight
    {K : AggKernel} {w : ℕ → ℝ} (hw : IsGibbsClusterWeight K w) {MA NA MB NB : ℕ}
    (hNA : 1 ≤ NA) (hNAMA : NA ≤ MA) (hNB : 1 ≤ NB) (hNBMB : NB ≤ MB)
    (nA : FeasibleDist MA NA) (nB : FeasibleDist MB NB) :
    ((multiplicity nA.1 : ℝ) * selectionFunctional K MA (MA - NA) nA.1) *
      ((multiplicity nB.1 : ℝ) * selectionFunctional K MB (MB - NB) nB.1) ≤
    partitionFn K (MA + MB) (NA + NB) := by
  refine microcanonical_weight_mul_le_partitionFn_add K nA nB ?_
  have hWA := selectionFunctional_eq_gibbsSelectionFunctional_of_isGibbsClusterWeight hw
    (by omega : MA - NA < MA)
    ⟨nA.1, nA.2.1, by rw [Nat.sub_sub_self hNAMA]; exact nA.2.2.1, nA.2.2.2⟩
  have hWB := selectionFunctional_eq_gibbsSelectionFunctional_of_isGibbsClusterWeight hw
    (by omega : MB - NB < MB)
    ⟨nB.1, nB.2.1, by rw [Nat.sub_sub_self hNBMB]; exact nB.2.2.1, nB.2.2.2⟩
  let nAB := feasibleDistAdd nA nB
  have hWAB := selectionFunctional_eq_gibbsSelectionFunctional_of_isGibbsClusterWeight hw
    (by omega : (MA + MB) - (NA + NB) < MA + MB)
    ⟨nAB.1, nAB.2.1, by rw [Nat.sub_sub_self (by omega : NA + NB ≤ MA + MB)]; exact nAB.2.2.1,
      nAB.2.2.2⟩
  dsimp only [nAB] at hWAB
  dsimp only at hWA hWB hWAB
  rw [feasibleDistAdd_val] at hWAB
  rw [hWA, hWB, hWAB, gibbsSelectionFunctional_mul_eq_add w nA nB hNA hNAMA hNB hNBMB]

/-! ### Section 2: Power-Law Kernels and Stability Landscape -/

/-- Brownian coagulation kernel $K_{i,j} = \frac{1}{4}\left(2 + (i/j)^{1/3} + (j/i)^{1/3}\right)$.
-/
def AggKernel.brownian : AggKernel :=
  ⟨fun i j ↦ (1 / 4) * (2 + ((i : ℝ) / (j : ℝ)) ^ ((1 : ℝ) / 3) +
      ((j : ℝ) / (i : ℝ)) ^ ((1 : ℝ) / 3)),
    fun i j ↦ by ring,
    fun {i j} hi hj ↦ by
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have h1 : 0 < ((i : ℝ) / (j : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (div_pos hi_pos hj_pos) _
      have h2 : 0 < ((j : ℝ) / (i : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (div_pos hj_pos hi_pos) _
      linarith,
    by norm_num⟩

@[simp] lemma AggKernel.brownian_rate (i j : ℕ) :
    AggKernel.brownian.rate i j = (1 / 4) * (2 + ((i : ℝ) / (j : ℝ)) ^ ((1 : ℝ) / 3) +
      ((j : ℝ) / (i : ℝ)) ^ ((1 : ℝ) / 3)) := by
  unfold AggKernel.brownian; rfl

/-- Setting $i = j \ge 1$ in the Brownian coagulation kernel recovers `1` (`AggKernel.const`). -/
theorem AggKernel.brownian_diag {i : ℕ} (hi : 1 ≤ i) : AggKernel.brownian.rate i i = 1 := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [div_self hi_ne]; norm_num

/-- Flory–Stockmayer polymerization kernel $K_{i,j} = \frac{(f i - 2 i + 2)(f j - 2 j + 2)}{f^2}$
for monomer functionality $f \ge 2$. -/
def AggKernel.floryStockmayer (f : ℝ) (hf : 2 ≤ f) : AggKernel :=
  ⟨fun i j ↦ ((f * (i : ℝ) - 2 * (i : ℝ) + 2) * (f * (j : ℝ) - 2 * (j : ℝ) + 2)) / f ^ 2,
    fun _ _ ↦ by ring,
    fun {i j} hi hj ↦ by
      have hf_pos : 0 < f := by linarith
      have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
      have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
      have ha : 0 < f * (i : ℝ) - 2 * (i : ℝ) + 2 := by nlinarith
      have hb : 0 < f * (j : ℝ) - 2 * (j : ℝ) + 2 := by nlinarith
      exact div_pos (mul_pos ha hb) (sq_pos_of_pos hf_pos),
    by have hf_ne : f ≠ 0 := by linarith
       simp only [Nat.cast_one, mul_one]; field_simp [hf_ne]; ring⟩

@[simp] lemma AggKernel.floryStockmayer_rate (f : ℝ) (hf : 2 ≤ f) (i j : ℕ) :
    (AggKernel.floryStockmayer f hf).rate i j =
      ((f * (i : ℝ) - 2 * (i : ℝ) + 2) * (f * (j : ℝ) - 2 * (j : ℝ) + 2)) / f ^ 2 := by
  unfold AggKernel.floryStockmayer; rfl

/-- As the monomer functionality $f \to \infty$, the Flory–Stockmayer kernel converges pointwise
to the product kernel $K_{i,j} = i j$. -/
theorem AggKernel.tendsto_floryStockmayer_atTop (i j : ℕ) :
    Filter.Tendsto
      (fun f : ℝ ↦ if hf : 2 ≤ f then (AggKernel.floryStockmayer f hf).rate i j else 0)
      Filter.atTop (𝓝 (AggKernel.prod.rate i j)) := by
  have hi_lim : Filter.Tendsto (fun f : ℝ ↦ (i : ℝ) + (2 - 2 * (i : ℝ)) / f)
      Filter.atTop (𝓝 (i : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (i : ℝ))).add
      ((tendsto_const_nhds (x := 2 - 2 * (i : ℝ))).div_atTop (Filter.tendsto_id (α := ℝ)))
  have hj_lim : Filter.Tendsto (fun f : ℝ ↦ (j : ℝ) + (2 - 2 * (j : ℝ)) / f)
      Filter.atTop (𝓝 (j : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (j : ℝ))).add
      ((tendsto_const_nhds (x := 2 - 2 * (j : ℝ))).div_atTop (Filter.tendsto_id (α := ℝ)))
  rw [AggKernel.prod_rate]
  refine (hi_lim.mul hj_lim).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with f hf
  have hf_ne : f ≠ 0 := by linarith
  rw [dite_eq_left_of_eq_true (eq_true hf), AggKernel.floryStockmayer_rate]
  field_simp [hf_ne]; ring

/-- Homogeneous power-law aggregation kernel $K_{i,j} = (i j)^{\nu / 2}$ for degree $\nu$. -/
def AggKernel.powerLaw (ν : ℝ) : AggKernel :=
  ⟨fun i j ↦ ((i : ℝ) * (j : ℝ)) ^ (ν / 2),
    fun i j ↦ by rw [mul_comm],
    fun {i j} hi hj ↦ Real.rpow_pos_of_pos
      (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) _,
    by norm_num⟩

@[simp] lemma AggKernel.powerLaw_rate (ν : ℝ) (i j : ℕ) :
    (AggKernel.powerLaw ν).rate i j = ((i : ℝ) * (j : ℝ)) ^ (ν / 2) := by
  unfold AggKernel.powerLaw; rfl

/-- The power-law kernel of degree `0` coincides with the constant kernel. -/
theorem AggKernel.powerLaw_zero_eq_const : AggKernel.powerLaw 0 = AggKernel.const :=
  AggKernel.ext fun _ _ ↦ by simp

/-- The power-law kernel of degree `2` coincides with the product kernel. -/
theorem AggKernel.powerLaw_two_eq_prod : AggKernel.powerLaw 2 = AggKernel.prod :=
  AggKernel.ext fun _ _ ↦ by simp

/-- Scaling-limit multiplier $\beta(\nu, \theta) = \nu \theta - \log \theta$ for the power-law
kernel of degree $\nu$. -/
def powerLawBeta (ν θ : ℝ) : ℝ := ν * θ - Real.log θ

lemma powerLawBeta_def (ν θ : ℝ) : powerLawBeta ν θ = ν * θ - Real.log θ := by
  unfold powerLawBeta; rfl

/-- Scaling-limit canonical partition function $q(\nu, \theta) = \theta (1 - \theta)^{\nu - 1}$ for
the power-law kernel of degree $\nu$. -/
def powerLawQ (ν θ : ℝ) : ℝ := θ * (1 - θ) ^ (ν - 1)

lemma powerLawQ_def (ν θ : ℝ) : powerLawQ ν θ = θ * (1 - θ) ^ (ν - 1) := by
  unfold powerLawQ; rfl

/-- Specialization of `powerLawBeta` at $\nu = 0$: $\beta(0, \theta) = -\log \theta$. -/
theorem powerLawBeta_zero (θ : ℝ) : powerLawBeta 0 θ = -Real.log θ := by
  simp [powerLawBeta]

/-- Specialization of `powerLawQ` at $\nu = 0$ for $\theta \ne 1$:
$q(0, \theta) = \theta / (1 - \theta)$. -/
theorem powerLawQ_zero {θ : ℝ} (hθ1 : θ ≠ 1) : powerLawQ 0 θ = θ / (1 - θ) := by
  have h1 : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.symm
  simp [powerLawQ, Real.rpow_neg_one, div_eq_mul_inv]

/-- Specialization of `powerLawBeta` at $\nu = 1$: $\beta(1, \theta) = \theta - \log \theta$. -/
theorem powerLawBeta_one (θ : ℝ) : powerLawBeta 1 θ = θ - Real.log θ := by
  simp [powerLawBeta]

/-- Specialization of `powerLawQ` at $\nu = 1$: $q(1, \theta) = \theta$. -/
theorem powerLawQ_one (θ : ℝ) : powerLawQ 1 θ = θ := by
  simp [powerLawQ]

/-- Specialization of `powerLawBeta` at $\nu = 2$: $\beta(2, \theta) = 2\theta - \log \theta$. -/
theorem powerLawBeta_two (θ : ℝ) : powerLawBeta 2 θ = 2 * θ - Real.log θ := by
  simp [powerLawBeta]

/-- Specialization of `powerLawQ` at $\nu = 2$: $q(2, \theta) = \theta (1 - \theta)$. -/
theorem powerLawQ_two (θ : ℝ) : powerLawQ 2 θ = θ * (1 - θ) := by
  rw [powerLawQ, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- Derivative $\frac{d\beta}{d\theta} = \nu - \frac{1}{\theta}$ for $\theta \ne 0$. -/
theorem hasDerivAt_powerLawBeta (ν : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (powerLawBeta ν) (ν - 1 / θ) θ := by
  change HasDerivAt (fun t : ℝ ↦ ν * t - Real.log t) (ν - 1 / θ) θ
  convert ((hasDerivAt_id θ).const_mul ν).sub (Real.hasDerivAt_log hθ) using 1
  · rfl
  · simp

/-- Derivative $\frac{dq}{d\theta} = (1 - \theta)^{\nu - 2} (1 - \nu\theta)$ for $\theta < 1$. -/
theorem hasDerivAt_powerLawQ (ν : ℝ) {θ : ℝ} (hθ1 : θ < 1) :
    HasDerivAt (powerLawQ ν) ((1 - θ) ^ (ν - 2) * (1 - ν * θ)) θ := by
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ) using 1
    · rfl
    · ring
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (ν - 1))
      ((ν - 1) * (1 - θ) ^ (ν - 2) * (-1)) θ :=
    ((Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl h1.ne')).comp θ hd_sub).congr_deriv
      (by rw [show ν - 1 - 1 = ν - 2 by ring])
  change HasDerivAt (fun t : ℝ ↦ t * (1 - t) ^ (ν - 1)) ((1 - θ) ^ (ν - 2) * (1 - ν * θ)) θ
  convert (hasDerivAt_id θ).mul hd_pow using 1
  · rfl
  · have hpow : (1 - θ) ^ (ν - 1) = (1 - θ) * (1 - θ) ^ (ν - 2) := by
      have : ν - 1 = (ν - 2) + 1 := by ring
      rw [this, Real.rpow_add h1, Real.rpow_one]; ring
    rw [hpow]; simp only [id_eq]; ring

/-- Stability for $\nu \le 1$: for all $\theta \in (0, 1)$, $\frac{d\beta}{d\theta} < 0$ and
$\frac{dq}{d\theta} > 0$. -/
theorem powerLaw_stable_of_le_one {ν θ : ℝ} (hν1 : ν ≤ 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (powerLawBeta ν) (ν - 1 / θ) θ ∧ ν - 1 / θ < 0 ∧
      HasDerivAt (powerLawQ ν) ((1 - θ) ^ (ν - 2) * (1 - ν * θ)) θ ∧
      0 < (1 - θ) ^ (ν - 2) * (1 - ν * θ) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 1 < 1 / θ := one_lt_one_div hθ0 hθ1
  have hνθ : ν * θ < 1 := by nlinarith
  exact ⟨hasDerivAt_powerLawBeta ν hθ0.ne', by linarith,
    hasDerivAt_powerLawQ ν hθ1,
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hθ1) _) (by linarith)⟩

/-- Pre-gel stability for $\nu > 1$ on $\theta \in (0, 1/\nu)$: $\frac{d\beta}{d\theta} < 0$ and
$\frac{dq}{d\theta} > 0$. -/
theorem powerLaw_stable_on_Ioo {ν θ : ℝ} (hν : 1 < ν) (hθ0 : 0 < θ) (hθs : θ < 1 / ν) :
    ν - 1 / θ < 0 ∧ 0 < (1 - θ) ^ (ν - 2) * (1 - ν * θ) := by
  have hν_pos : 0 < ν := by linarith
  have hνθ : ν * θ < 1 := (lt_div_iff₀' hν_pos).mp hθs
  have hθ1 : θ < 1 := lt_trans hθs ((div_lt_one hν_pos).mpr hν)
  have h1θ : ν < 1 / θ := (lt_div_iff₀ hθ0).mpr (by linarith)
  exact ⟨by linarith, mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hθ1) _) (by linarith)⟩

/-- Post-gel instability for $\nu > 1$ on $\theta \in (1/\nu, 1)$: $\frac{d\beta}{d\theta} > 0$ and
$\frac{dq}{d\theta} < 0$. -/
theorem powerLaw_unstable_on_Ioo {ν θ : ℝ} (hν : 1 < ν) (hθs : 1 / ν < θ) (hθ1 : θ < 1) :
    0 < ν - 1 / θ ∧ (1 - θ) ^ (ν - 2) * (1 - ν * θ) < 0 := by
  have hν_pos : 0 < ν := by linarith
  have hνθ : 1 < ν * θ := (div_lt_iff₀' hν_pos).mp hθs
  have hθ0 : 0 < θ := lt_trans (one_div_pos.mpr hν_pos) hθs
  have h1θ : 1 / θ < ν := (div_lt_iff₀ hθ0).mpr (by linarith)
  exact ⟨by linarith,
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (sub_pos.mpr hθ1) _) (by linarith)⟩

/-- Critical mean cluster mass $\bar{x}^* = \frac{1}{1 - \theta^*} = \frac{\nu}{\nu - 1}$ at the
stability boundary $\theta^* = 1/\nu$ for $\nu > 1$. -/
def criticalMeanSize (ν : ℝ) : ℝ := ν / (ν - 1)

/-- Equivalence between $1 / (1 - 1/\nu)$ and `criticalMeanSize ν` for $\nu > 1$. -/
theorem criticalMeanSize_eq_inv_one_sub {ν : ℝ} (hν : 1 < ν) :
    1 / (1 - 1 / ν) = criticalMeanSize ν := by
  have hν0 : ν ≠ 0 := by linarith
  have hν1 : ν - 1 ≠ 0 := by linarith
  unfold criticalMeanSize; field_simp [hν0, hν1]

/-- Critical mean cluster mass $\bar{x}^* = 2$ for the product kernel ($\nu = 2$). -/
theorem criticalMeanSize_two : criticalMeanSize 2 = 2 := by
  norm_num [criticalMeanSize]

/-- Phase-diagram stability boundaries: for $\theta \in (0, 1)$,
$\frac{d\beta}{d\theta} \le 0 \iff \beta \le 1 - \log\theta$ and
$\frac{dq}{d\theta} \ge 0 \iff q \ge \theta (1 - \theta)^{1/\theta - 1}$. -/
theorem powerLaw_stable_boundary_iff {ν θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (ν - 1 / θ ≤ 0 ↔ powerLawBeta ν θ ≤ 1 - Real.log θ) ∧
      (0 ≤ (1 - θ) ^ (ν - 2) * (1 - ν * θ) ↔
        θ * (1 - θ) ^ (1 / θ - 1) ≤ powerLawQ ν θ) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpow_pos : 0 < (1 - θ) ^ (ν - 2) := Real.rpow_pos_of_pos h1θ _
  have hβ_iff : ν - 1 / θ ≤ 0 ↔ powerLawBeta ν θ ≤ 1 - Real.log θ := by
    rw [powerLawBeta, sub_le_sub_iff_right]
    constructor
    · intro h; nlinarith [(mul_one_div_cancel hθ0.ne' : θ * (1 / θ) = 1)]
    · intro h; rw [sub_nonpos, le_div_iff₀ hθ0]; exact h
  have hq_iff : 0 ≤ (1 - θ) ^ (ν - 2) * (1 - ν * θ) ↔
      θ * (1 - θ) ^ (1 / θ - 1) ≤ powerLawQ ν θ := by
    rw [powerLawQ, mul_le_mul_iff_right₀ hθ0,
      Real.rpow_le_rpow_left_iff_of_base_lt_one h1θ (by linarith : 1 - θ < 1),
      mul_nonneg_iff_of_pos_left hpow_pos, sub_le_sub_iff_right, le_div_iff₀ hθ0]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨hβ_iff, hq_iff⟩

/-- Mean-size parameterization derivative
$\frac{d\beta}{d\bar{x}} = \frac{\nu - 1/\theta}{\bar{x}^2}$ under $\theta(\bar{x}) = 1 -
1/\bar{x}$ for $\bar{x} > 1$. -/
theorem hasDerivAt_powerLawBeta_xbar (ν : ℝ) {xbar : ℝ} (hx : 1 < xbar) :
    HasDerivAt (fun x ↦ powerLawBeta ν (1 - 1 / x))
      ((ν - 1 / (1 - 1 / xbar)) / xbar ^ 2) xbar := by
  have hx0 : xbar ≠ 0 := by linarith
  have hθ0 : 1 - 1 / xbar ≠ 0 := by
    have : 1 / xbar < 1 := (div_lt_one (by linarith : 0 < xbar)).mpr hx; linarith
  have hd_θ : HasDerivAt (fun x : ℝ ↦ 1 - 1 / x) (1 / xbar ^ 2) xbar := by
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(xbar ^ 2)⁻¹) xbar := by
      simpa only [one_div] using hasDerivAt_inv hx0
    exact ((hasDerivAt_const xbar (1 : ℝ)).sub hd_inv).congr_deriv (by ring)
  refine ((hasDerivAt_powerLawBeta ν hθ0).comp xbar hd_θ).congr_deriv ?_
  ring

/-- Mean-size parameterization derivative $\frac{dq}{d\bar{x}} =
\frac{(1-\theta)^{\nu-2}(1 - \nu\theta)}{\bar{x}^2}$ under $\theta(\bar{x}) = 1 - 1/\bar{x}$ for
$\bar{x} > 1$. -/
theorem hasDerivAt_powerLawQ_xbar (ν : ℝ) {xbar : ℝ} (hx : 1 < xbar) :
    HasDerivAt (fun x ↦ powerLawQ ν (1 - 1 / x))
      (((1 - (1 - 1 / xbar)) ^ (ν - 2) * (1 - ν * (1 - 1 / xbar))) / xbar ^ 2) xbar := by
  have hx0 : xbar ≠ 0 := by linarith
  have hθ1 : 1 - 1 / xbar < 1 := by
    have : 0 < 1 / xbar := one_div_pos.mpr (by linarith); linarith
  have hd_θ : HasDerivAt (fun x : ℝ ↦ 1 - 1 / x) (1 / xbar ^ 2) xbar := by
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(xbar ^ 2)⁻¹) xbar := by
      simpa only [one_div] using hasDerivAt_inv hx0
    exact ((hasDerivAt_const xbar (1 : ℝ)).sub hd_inv).congr_deriv (by ring)
  refine ((hasDerivAt_powerLawQ ν hθ1).comp xbar hd_θ).congr_deriv ?_
  ring

/-- Direct verification of the Gibbs–Duhem relation
$\frac{d\log q}{d\bar{x}} = -\bar{x}\frac{d\beta}{d\bar{x}}$ along the power-law kernel family
$K_{i,j} = (ij)^{\nu/2}$ for $\bar{x} > 1$. -/
theorem hasDerivAt_log_powerLawQ_xbar (ν : ℝ) {xbar : ℝ} (hx : 1 < xbar) :
    HasDerivAt (fun x ↦ Real.log (powerLawQ ν (1 - 1 / x)))
      (-xbar * ((ν - 1 / (1 - 1 / xbar)) / xbar ^ 2)) xbar := by
  have hx0 : (0 : ℝ) < xbar := by linarith
  set θ : ℝ := 1 - 1 / xbar
  have hθ0 : 0 < θ := sub_pos.mpr ((div_lt_one hx0).mpr hx)
  have hθ1 : θ < 1 := by dsimp [θ]; have : 0 < 1 / xbar := one_div_pos.mpr hx0; linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hq_pos : 0 < powerLawQ ν θ := mul_pos hθ0 (Real.rpow_pos_of_pos h1θ _)
  have hlog := (Real.hasDerivAt_log hq_pos.ne').comp xbar (hasDerivAt_powerLawQ_xbar ν hx)
  refine hlog.congr_deriv ?_
  have hpow : (1 - θ) ^ (ν - 1) = (1 - θ) * (1 - θ) ^ (ν - 2) := by
    have : ν - 1 = (ν - 2) + 1 := by ring
    rw [this, Real.rpow_add h1θ, Real.rpow_one]; ring
  have h1θ_eq : 1 - θ = 1 / xbar := by dsimp [θ]; ring
  have hq_eq : powerLawQ ν θ = θ * (1 / xbar) * (1 - θ) ^ (ν - 2) := by
    rw [powerLawQ, hpow, h1θ_eq]; ring
  change (powerLawQ ν θ)⁻¹ * (((1 - θ) ^ (ν - 2) * (1 - ν * θ)) / xbar ^ 2) =
    -xbar * ((ν - 1 / θ) / xbar ^ 2)
  rw [hq_eq]
  have hpow_ne : (1 - θ) ^ (ν - 2) ≠ 0 := (Real.rpow_pos_of_pos h1θ _).ne'
  field_simp [hx0.ne', hθ0.ne', hpow_ne]; ring

/-! ### Section 3: Phase Splitting and the Sol–Gel Transition -/

/-- Maximum possible cluster mass $k_{\max} = M - N + 1$ in $\mathcal{E}_{M,N}$. -/
def maxClusterMass (M N : ℕ) : ℕ := M - N + 1

lemma maxClusterMass_def (M N : ℕ) : maxClusterMass M N = M - N + 1 := by
  unfold maxClusterMass; rfl

/-- Giant-component uniqueness: in any microcanonical distribution
$\mathbf{n} \in \mathcal{E}_{M,N}$ ($1 \le N \le M$), at most one cluster can lie in the gel
region $k > (k_{\max} + 1) / 2$. -/
theorem giant_cluster_sum_le_one {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (n : FeasibleDist M N) :
    ∑ k ∈ Icc ((maxClusterMass M N + 1) / 2 + 1) (maxClusterMass M N), n.1 k ≤ 1 := by
  let kmax := maxClusterMass M N
  let k' := (kmax + 1) / 2
  let G := Icc (k' + 1) kmax
  by_contra hgt; push Not at hgt
  have hsupp := n.support_subset_Icc
  have hsub : G ⊆ Icc 1 M := fun k hk ↦ by
    have := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega, by dsimp [kmax, maxClusterMass] at this; omega⟩
  have hcount_G : ∑ k ∈ G, n.1 k ≤ N := by
    calc ∑ k ∈ G, n.1 k ≤ ∑ k ∈ Icc 1 M, n.1 k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      _ = N := (n.1.sum_of_support_subset (feasible_support_subset_Icc_M n hN hNM)
          (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans n.sum_count
  have hmass_Icc : ∑ k ∈ Icc 1 M, k * n.1 k = M :=
    (n.1.sum_of_support_subset (feasible_support_subset_Icc_M n hN hNM)
      (fun k c ↦ k * c) (fun _ _ ↦ by simp)).symm.trans n.sum_mass
  have hsplit : ∑ k ∈ Icc 1 M, k * n.1 k =
      (∑ k ∈ G, k * n.1 k) + ∑ k ∈ Icc 1 M \ G, k * n.1 k :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have hG_mass : k' * ∑ k ∈ G, n.1 k + ∑ k ∈ G, n.1 k ≤ ∑ k ∈ G, k * n.1 k := by
    rw [← Nat.succ_mul, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    exact Nat.mul_le_mul_right _ (mem_Icc.mp hk).1
  have hS_mass : ∑ k ∈ Icc 1 M \ G, n.1 k ≤ ∑ k ∈ Icc 1 M \ G, k * n.1 k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 := (mem_Icc.mp (mem_sdiff.mp hk).1).1
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hS_count : (∑ k ∈ G, n.1 k) + ∑ k ∈ Icc 1 M \ G, n.1 k = N := by
    rw [add_comm, Finset.sum_sdiff hsub]
    exact (n.1.sum_of_support_subset (feasible_support_subset_Icc_M n hN hNM)
      (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans n.sum_count
  have hk'_lin : ((M - N + 1 + 1) / 2) * 2 ≤ k' * ∑ k ∈ G, n.1 k := by
    have hmul := Nat.mul_le_mul_left k' hgt
    dsimp [k', kmax, maxClusterMass] at hmul
    exact hmul
  have hM_eq : (M - N) + N = M := Nat.sub_add_cancel hNM
  dsimp [G, k', kmax, maxClusterMass] at *
  omega

/-- Ensemble sol mass fraction $\phi_{\mathrm{sol}}$. -/
def solMassFraction {M N : ℕ} (P : FeasibleDist M N → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ n ∈ ensembleFinset M N,
    P n * ∑ k ∈ Icc 1 ((maxClusterMass M N + 1) / 2), (k : ℝ) * (n.1 k : ℝ)

lemma solMassFraction_def {M N : ℕ} (P : FeasibleDist M N → ℝ) :
    solMassFraction P = (1 / (M : ℝ)) * ∑ n ∈ ensembleFinset M N,
      P n * ∑ k ∈ Icc 1 ((maxClusterMass M N + 1) / 2), (k : ℝ) * (n.1 k : ℝ) := by
  unfold solMassFraction; rfl

/-- Ensemble gel mass fraction $\phi_{\mathrm{gel}}$. -/
def gelMassFraction {M N : ℕ} (P : FeasibleDist M N → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ n ∈ ensembleFinset M N,
    P n * ∑ k ∈ Icc ((maxClusterMass M N + 1) / 2 + 1) (maxClusterMass M N), (k : ℝ) * (n.1 k : ℝ)

lemma gelMassFraction_def {M N : ℕ} (P : FeasibleDist M N → ℝ) :
    gelMassFraction P = (1 / (M : ℝ)) * ∑ n ∈ ensembleFinset M N,
      P n * ∑ k ∈ Icc ((maxClusterMass M N + 1) / 2 + 1) (maxClusterMass M N),
        (k : ℝ) * (n.1 k : ℝ) := by
  unfold gelMassFraction; rfl

/-- Mass conservation across the sol–gel partition: $\phi_{\mathrm{sol}} + \phi_{\mathrm{gel}} = 1$
for any normalized ensemble probability distribution $P$ on $\mathcal{E}_{M,N}$ ($1 \le N \le M$).
-/
theorem solMassFraction_add_gelMassFraction_eq_one {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {P : FeasibleDist M N → ℝ} (hP : ∑ n ∈ ensembleFinset M N, P n = 1) :
    solMassFraction P + gelMassFraction P = 1 := by
  let kmax := maxClusterMass M N
  let k' := (kmax + 1) / 2
  have hk'_le : k' ≤ kmax := by dsimp [k', kmax, maxClusterMass]; omega
  have hIcc_split : ∀ g : ℕ → ℝ,
      (∑ k ∈ Icc 1 k', g k) + ∑ k ∈ Icc (k' + 1) kmax, g k = ∑ k ∈ Icc 1 kmax, g k := fun g ↦ by
    have hunion : Icc 1 k' ∪ Icc (k' + 1) kmax = Icc 1 kmax := by
      ext x; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 k') (Icc (k' + 1) kmax) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    rw [← Finset.sum_union hdisj, hunion]
  have hn_mass : ∀ n : FeasibleDist M N, ∑ k ∈ Icc 1 kmax, (k : ℝ) * (n.1 k : ℝ) = (M : ℝ) := by
    intro n
    exact_mod_cast (n.1.sum_of_support_subset n.support_subset_Icc
      (fun k c ↦ k * c) (fun _ _ ↦ by simp)).symm.trans n.sum_mass
  have hterm : ∀ n ∈ ensembleFinset M N,
      P n * (∑ k ∈ Icc 1 k', (k : ℝ) * (n.1 k : ℝ)) +
        P n * (∑ k ∈ Icc (k' + 1) kmax, (k : ℝ) * (n.1 k : ℝ)) = P n * (M : ℝ) := fun n _ ↦ by
    rw [← mul_add, hIcc_split, hn_mass]
  unfold solMassFraction gelMassFraction
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    hP, one_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM_ne]

/-- Sol mass fraction $\phi_{\mathrm{sol}} = \frac{1 - \theta}{1 - \theta_{\mathrm{sol}}}$ along
the post-gel tie line. -/
def tieLineSolFraction (θ θSol : ℝ) : ℝ := (1 - θ) / (1 - θSol)

/-- Gel mass fraction $\phi_{\mathrm{gel}} = 1 - \phi_{\mathrm{sol}} =
\frac{\theta - \theta_{\mathrm{sol}}}{1 - \theta_{\mathrm{sol}}}$ along the post-gel tie line.
-/
def tieLineGelFraction (θ θSol : ℝ) : ℝ := (θ - θSol) / (1 - θSol)

/-- Mean cluster size $\bar{x}_{\mathrm{sol}} = \frac{1}{1 - \theta_{\mathrm{sol}}}$ of the sol
phase along the post-gel tie line. -/
def tieLineSolMeanSize (θSol : ℝ) : ℝ := 1 / (1 - θSol)

/-- Sum of the sol and gel mass fractions along the post-gel tie line equals $1$ whenever
$\theta_{\mathrm{sol}} \ne 1$. -/
theorem tieLineSolFraction_add_gelFraction {θ θSol : ℝ} (hSol : θSol ≠ 1) :
    tieLineSolFraction θ θSol + tieLineGelFraction θ θSol = 1 := by
  have h1 : 1 - θSol ≠ 0 := sub_ne_zero.mpr hSol.symm
  unfold tieLineSolFraction tieLineGelFraction; field_simp [h1]; ring

/-- Existence and uniqueness of the retracing sol-phase state $\theta_{\mathrm{sol}} \in (0, 1/\nu)$
solving $q(\theta_{\mathrm{sol}}) = q(\theta)$ in the post-gel regime $\theta \in (1/\nu, 1)$ for
any power-law kernel with $\nu > 1$. -/
theorem existsUnique_retracing_thetaSol {ν θ : ℝ} (hν : 1 < ν)
    (hθs : 1 / ν < θ) (hθ1 : θ < 1) :
    ∃! θSol : ℝ, θSol ∈ Set.Ioo (0 : ℝ) (1 / ν) ∧ powerLawQ ν θSol = powerLawQ ν θ := by
  have hν_pos : 0 < ν := by linarith
  have hs_pos : 0 < 1 / ν := one_div_pos.mpr hν_pos
  have hs_lt1 : 1 / ν < 1 := (div_lt_one hν_pos).mpr hν
  have hcont : ContinuousOn (powerLawQ ν) (Set.Icc 0 1) := by
    refine continuousOn_id.mul ?_
    exact (continuous_const.sub continuous_id).continuousOn.rpow_const
      fun x _ ↦ Or.inr (by linarith)
  have hmono : StrictMonoOn (powerLawQ ν) (Set.Icc 0 (1 / ν)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / ν))
      (hcont.mono (Set.Icc_subset_Icc_right hs_lt1.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact (hasDerivAt_powerLawQ ν (lt_trans hx.2 hs_lt1)).deriv ▸
      (powerLaw_stable_on_Ioo hν hx.1 hx.2).2
  have hanti : StrictAntiOn (powerLawQ ν) (Set.Icc (1 / ν) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (1 / ν) 1)
      (hcont.mono (Set.Icc_subset_Icc_left hs_pos.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact (hasDerivAt_powerLawQ ν hx.2).deriv ▸
      (powerLaw_unstable_on_Ioo hν hx.1 hx.2).2
  have hq0 : powerLawQ ν 0 = 0 := by simp [powerLawQ]
  have hqθ_pos : 0 < powerLawQ ν θ :=
    mul_pos (lt_trans hs_pos hθs) (Real.rpow_pos_of_pos (sub_pos.mpr hθ1) _)
  have hqθ_lt : powerLawQ ν θ < powerLawQ ν (1 / ν) :=
    hanti ⟨le_rfl, hs_lt1.le⟩ ⟨hθs.le, hθ1.le⟩ hθs
  obtain ⟨θSol, hmem, hval⟩ := intermediate_value_Icc hs_pos.le
    (hcont.mono (Set.Icc_subset_Icc_right hs_lt1.le))
    ⟨hq0.symm ▸ hqθ_pos.le, hqθ_lt.le⟩
  have hSol0 : θSol ≠ 0 := fun h0 ↦ by rw [h0, hq0] at hval; linarith
  have hSols : θSol ≠ 1 / ν := fun hs ↦ by rw [hs] at hval; linarith
  have hSol_ioo : θSol ∈ Set.Ioo (0 : ℝ) (1 / ν) :=
    ⟨lt_of_le_of_ne hmem.1 (Ne.symm hSol0), lt_of_le_of_ne hmem.2 hSols⟩
  refine ⟨θSol, ⟨hSol_ioo, hval⟩, fun y ⟨hy_ioo, hy_val⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hy_ioo.1.le, hy_ioo.2.le⟩ hmem (hy_val.trans hval.symm)

/-- Explicit Flory retracing solution for the product kernel ($\nu = 2$) in the post-gel regime
$\theta \in (1/2, 1)$: $\theta_{\mathrm{sol}} = 1 - \theta$,
$\phi_{\mathrm{sol}} = (1 - \theta) / \theta$, $\phi_{\mathrm{gel}} = (2\theta - 1) / \theta$,
and $\bar{x}_{\mathrm{sol}} = 1 / \theta$. -/
theorem flory_prod_retracing_solution {θ : ℝ} (hθhalf : 1 / 2 < θ) (hθ1 : θ < 1) :
    (1 - θ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      powerLawQ 2 (1 - θ) = powerLawQ 2 θ ∧
      tieLineSolFraction θ (1 - θ) = (1 - θ) / θ ∧
      tieLineGelFraction θ (1 - θ) = (2 * θ - 1) / θ ∧
      tieLineSolMeanSize (1 - θ) = 1 / θ := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · simp only [powerLawQ_two]; ring
  · unfold tieLineSolFraction; rw [sub_sub_cancel]
  · unfold tieLineGelFraction; rw [sub_sub_cancel]; congr 1; ring
  · unfold tieLineSolMeanSize; rw [sub_sub_cancel]

/-- Along the post-gel retracing tie line ($\nu > 1$, $1/\nu < \theta < 1$,
$\theta_{\mathrm{sol}} \in (0, 1/\nu)$ solving $q(\theta_{\mathrm{sol}}) = q(\theta)$), both phase
fractions stay strictly in $(0, 1)$ and the sol mean cluster mass satisfies
$1 < \bar{x}_{\mathrm{sol}} < \bar{x}^*$. -/
theorem tieLine_postGel_bounds {ν θ θSol : ℝ} (hν : 1 < ν) (hθs : 1 / ν < θ) (hθ1 : θ < 1)
    (hSol : θSol ∈ Set.Ioo (0 : ℝ) (1 / ν)) :
    0 < tieLineSolFraction θ θSol ∧ tieLineSolFraction θ θSol < 1 ∧
      0 < tieLineGelFraction θ θSol ∧ tieLineGelFraction θ θSol < 1 ∧
      1 < tieLineSolMeanSize θSol ∧ tieLineSolMeanSize θSol < criticalMeanSize ν := by
  have hν_pos : 0 < ν := by linarith
  have hs_lt1 : 1 / ν < 1 := (div_lt_one hν_pos).mpr hν
  have hSol1 : θSol < 1 := lt_trans hSol.2 hs_lt1
  have hSol_lt_θ : θSol < θ := lt_trans hSol.2 hθs
  have hden_pos : 0 < 1 - θSol := sub_pos.mpr hSol1
  have hden_s_pos : 0 < 1 - 1 / ν := sub_pos.mpr hs_lt1
  have hSol_pos : 0 < tieLineSolFraction θ θSol := by
    unfold tieLineSolFraction; exact div_pos (sub_pos.mpr hθ1) hden_pos
  have hSol_lt_one : tieLineSolFraction θ θSol < 1 := by
    unfold tieLineSolFraction; rw [div_lt_one hden_pos]; linarith
  have hGel_pos : 0 < tieLineGelFraction θ θSol := by
    unfold tieLineGelFraction; exact div_pos (sub_pos.mpr hSol_lt_θ) hden_pos
  have hGel_lt_one : tieLineGelFraction θ θSol < 1 := by
    unfold tieLineGelFraction; rw [div_lt_one hden_pos]; linarith
  have hx_gt_one : 1 < tieLineSolMeanSize θSol := by
    unfold tieLineSolMeanSize; rw [one_lt_div hden_pos]; linarith [hSol.1]
  have hx_lt_crit : tieLineSolMeanSize θSol < criticalMeanSize ν := by
    unfold tieLineSolMeanSize; rw [← criticalMeanSize_eq_inv_one_sub hν]
    exact one_div_lt_one_div_of_lt hden_s_pos (by linarith [hSol.2])
  exact ⟨hSol_pos, hSol_lt_one, hGel_pos, hGel_lt_one, hx_gt_one, hx_lt_crit⟩

end

end Papers.arxiv_2009_07017
