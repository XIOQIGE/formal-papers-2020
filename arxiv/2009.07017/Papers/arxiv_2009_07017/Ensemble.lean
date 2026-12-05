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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Smoluchowski Ensemble: Microcanonical Distributions, Kernels, and Merge Stoichiometry

This module formalizes the microcanonical cluster-distribution ensemble $\mathcal{E}_{M,N}$, its
bijection with `Nat.Partition M`, exact $M = 7$ aggregation-graph layer cardinalities, positive
symmetric aggregation kernels `AggKernel`, and binary merge stoichiometry of Themis Matsoukas,
*The Smoluchowski Ensemble: Statistical Mechanics of Aggregation* (`arXiv:2009.07017v1`, *Entropy*
2020, 22(10), 1181) under standard Lean axioms.

## Main declarations

- `FeasibleDist M N`, `ensembleFinset M N`, `instFintypeFeasibleDist`: subtype and finite
  enumeration of feasible multiplicity vectors via `Nat.Partition M`.
- `monomerDist`, `singleClusterDist`, `extremeClusterDist`, `nonempty_feasibleDist`,
  `ensembleFinset_self_eq_singleton`, `ensembleFinset_one_eq`, `ensembleFinset_seven_cards`.
- `AggKernel` (`const`, `sum`, `prod`, `linearComb`): symmetric positive kernels normalized by
  $K_{1,1} = 1$.
- `CanMerge`, `mergeDist`, `mergeDist_apply_int`, `mergeDist_apply_real`,
  `mergeDist_mem_feasible`: elementary binary merge stoichiometry.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 2 (line 144), constraints Eq. (3) (lines 160–163): `FeasibleDist`,
  `FeasibleDist.support_subset_Icc`, `mem_ensembleFinset_iff`.
- Figure 1 (lines 177–182): `ensembleFinset_seven_cards`.
- Binary aggregation kernels (Table 1, lines 248–250; Chapter 5, line 938):
  `AggKernel`, `AggKernel.const`, `AggKernel.sum`, `AggKernel.prod`, `AggKernel.linearComb`.
- Binary merge reaction Eq. (2) (line 150), Eq. (4) (line 193), and stoichiometry Eq. (13)
  (line 358): `CanMerge`, `mergeDist`, `mergeDist_apply_int`, `mergeDist_mem_feasible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2009_07017

/-! ### Section 1: Microcanonical Ensemble $\mathcal{E}_{M,N}$ -/

/-- Microcanonical cluster multiplicity vectors `n : ℕ →₀ ℕ` with `n 0 = 0`, $\sum_i n_i = N$, and
$\sum_i i n_i = M$. -/
abbrev FeasibleDist (M N : ℕ) : Type :=
  {n : ℕ →₀ ℕ // n 0 = 0 ∧ n.sum (fun _ c ↦ c) = N ∧ n.sum (fun i c ↦ i * c) = M}

lemma FeasibleDist.apply_zero {M N : ℕ} (n : FeasibleDist M N) : n.1 0 = 0 := n.2.1

lemma FeasibleDist.sum_count {M N : ℕ} (n : FeasibleDist M N) :
    n.1.sum (fun _ c ↦ c) = N := n.2.2.1

lemma FeasibleDist.sum_mass {M N : ℕ} (n : FeasibleDist M N) :
    n.1.sum (fun i c ↦ i * c) = M := n.2.2.2

/-- Every occupied cluster size in $\mathcal{E}_{M,N}$ lies in `[1, M - N + 1]`. -/
theorem FeasibleDist.support_subset_Icc {M N : ℕ} (n : FeasibleDist M N) :
    n.1.support ⊆ Finset.Icc 1 (M - N + 1) := fun k hk ↦ by
  have hk_pos : 1 ≤ n.1 k := Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hk |>.bot_lt)
  have hk_ne : k ≠ 0 := by rintro rfl; rw [n.apply_zero] at hk_pos; omega
  have h_le : ∑ i ∈ n.1.support.erase k, n.1 i ≤ ∑ i ∈ n.1.support.erase k, i * n.1 i :=
    Finset.sum_le_sum fun i hi ↦
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, n.apply_zero] at hi)
  have h_c : n.1 k + ∑ i ∈ n.1.support.erase k, n.1 i = N := by
    simpa [Finsupp.sum] using (Finset.add_sum_erase _ (fun i ↦ n.1 i) hk).trans n.sum_count
  have h_m : k * n.1 k + ∑ i ∈ n.1.support.erase k, i * n.1 i = M := by
    simpa [Finsupp.sum] using (Finset.add_sum_erase _ (fun i ↦ i * n.1 i) hk).trans n.sum_mass
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n.1 k ≠ 0)
  have h1 : c ≤ k * c := Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero hk_ne)
  rw [hc, Nat.mul_succ] at h_m; rw [hc] at h_c; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma FeasibleDist.support_subset_Icc_one_M {M N : ℕ} (n : FeasibleDist M N) (hN : 1 ≤ N)
    (hNM : N ≤ M) : n.1.support ⊆ Finset.Icc 1 M :=
  n.support_subset_Icc.trans (Finset.Icc_subset_Icc_right (by omega))

/-- Multiplicity vector `i ↦ p.parts.count i` associated with `p : Nat.Partition M`. -/
def partitionToFinsupp {M : ℕ} (p : Nat.Partition M) : ℕ →₀ ℕ :=
  ⟨p.parts.toFinset, fun i ↦ p.parts.count i, fun _ ↦ by simp⟩

@[simp] lemma partitionToFinsupp_apply {M : ℕ} (p : Nat.Partition M) (i : ℕ) :
    partitionToFinsupp p i = p.parts.count i := by
  unfold partitionToFinsupp; rfl

lemma partitionToFinsupp_injective {M : ℕ} : Function.Injective (partitionToFinsupp (M := M)) :=
  fun _ _ h ↦ by ext1; ext i; exact DFunLike.congr_fun h i

/-- Embed a partition of `M` into `N` parts as a feasible distribution in $\mathcal{E}_{M,N}$. -/
def partitionToDist {M N : ℕ} (p : Nat.Partition M) (hp : p.parts.card = N) : FeasibleDist M N :=
  ⟨partitionToFinsupp p,
    by simp only [partitionToFinsupp_apply, Multiset.count_eq_zero]
       exact fun h0 ↦ Nat.ne_of_gt (p.parts_pos h0) rfl,
    by rw [Finsupp.sum]; unfold partitionToFinsupp
       simpa using (Multiset.toFinset_sum_count_eq _).trans hp,
    by rw [Finsupp.sum]; unfold partitionToFinsupp
       simpa [Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _, Finset.sum_multiset_count] using
         p.parts_sum⟩

/-- Finite enumeration of $\mathcal{E}_{M,N}$ induced by partitions of `M` into `N` parts. -/
def ensembleFinset (M N : ℕ) : Finset (FeasibleDist M N) :=
  ((Finset.univ : Finset (Nat.Partition M)).filter (fun p ↦ p.parts.card = N)).attach.map
    ⟨fun ⟨p, hp⟩ ↦ partitionToDist p (Finset.mem_filter.mp hp).2, fun _ _ h ↦ by
      ext1; exact partitionToFinsupp_injective (congrArg Subtype.val h)⟩

/-- Every feasible distribution in $\mathcal{E}_{M,N}$ appears in `ensembleFinset M N`. -/
@[simp] theorem mem_ensembleFinset_iff (M N : ℕ) (n : FeasibleDist M N) :
    n ∈ ensembleFinset M N ↔ True := by
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let l : Multiset ℕ := ∑ i ∈ n.1.support, Multiset.replicate (n.1 i) i
  have hl_count : ∀ i : ℕ, l.count i = n.1 i := fun i ↦ by
    simp only [l, Multiset.count_sum', Multiset.count_replicate]
    by_cases hi : i ∈ n.1.support
    · rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji]) (fun hni ↦ absurd hi hni)]; simp
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]]
      exact (Finsupp.notMem_support_iff.mp hi).symm
  have hl_sum : l.sum = M := by
    simp only [l, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
    exact (Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _).trans n.sum_mass
  let p : Nat.Partition M := Nat.Partition.ofSums M l hl_sum
  have hp_count : ∀ i : ℕ, p.parts.count i = n.1 i := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Nat.Partition.count_ofSums_zero, n.apply_zero]
    · rw [Nat.Partition.count_ofSums_of_ne_zero hl_sum hi, hl_count]
  have hp_card : p.parts.card = N := by
    rw [← Multiset.toFinset_sum_count_eq p.parts, show p.parts.toFinset = n.1.support by
      ext i; rw [Multiset.mem_toFinset, ← Multiset.count_pos, hp_count, Finsupp.mem_support_iff,
        Nat.pos_iff_ne_zero]]
    exact (Finset.sum_congr rfl fun i _ ↦ hp_count i).trans n.sum_count
  rw [← (by ext i; exact hp_count i : partitionToDist p hp_card = n)]
  unfold ensembleFinset
  exact Finset.mem_map.mpr ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_card⟩⟩,
    Finset.mem_attach _ _, rfl⟩

/-- Decidable `Fintype` instance on `FeasibleDist M N` via `ensembleFinset M N`. -/
instance instFintypeFeasibleDist (M N : ℕ) : Fintype (FeasibleDist M N) :=
  ⟨ensembleFinset M N, fun n ↦ (mem_ensembleFinset_iff M N n).mpr trivial⟩

lemma card_ensembleFinset_eq_fintype_card (M N : ℕ) :
    (ensembleFinset M N).card = Fintype.card (FeasibleDist M N) := by
  unfold instFintypeFeasibleDist; rfl

noncomputable section

/-- The monomeric initial distribution ($g = 0$, $N = M$) with $M$ monomers of mass $1$. -/
def monomerDist (M : ℕ) : FeasibleDist M M :=
  ⟨Finsupp.single 1 M, by simp, by simp [Finsupp.sum_single_index],
    by simp [Finsupp.sum_single_index]⟩

@[simp] lemma monomerDist_val (M : ℕ) : (monomerDist M).1 = Finsupp.single 1 M := by
  unfold monomerDist; rfl

/-- The single-cluster terminal distribution ($g = M - 1$, $N = 1$) with one $M$-mer. -/
def singleClusterDist (M : ℕ) (hM : 1 ≤ M) : FeasibleDist M 1 :=
  ⟨Finsupp.single M 1, by simp [Nat.ne_of_gt hM], by simp [Finsupp.sum_single_index],
    by simp [Finsupp.sum_single_index]⟩

@[simp] lemma singleClusterDist_val (M : ℕ) (hM : 1 ≤ M) :
    (singleClusterDist M hM).1 = Finsupp.single M 1 := by
  unfold singleClusterDist; rfl

/-- The extreme distribution in $\mathcal{E}_{M,N}$ with one cluster of size $M - N + 1$ and
$N - 1$ monomers. -/
def extremeClusterDist (M N : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) : FeasibleDist M N :=
  ⟨Finsupp.single (M - N + 1) 1 + Finsupp.single 1 (N - 1), by simp,
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp only [Finsupp.sum_single_index]; omega,
    by rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp only [Finsupp.sum_single_index, mul_zero, mul_one, one_mul]; omega⟩

/-- The ensemble $\mathcal{E}_{M,N}$ is nonempty whenever $1 \le N \le M$. -/
theorem nonempty_feasibleDist {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    Nonempty (FeasibleDist M N) := ⟨extremeClusterDist M N hN hNM⟩

/-- At $N = M$, $\mathcal{E}_{M,M}$ consists solely of the all-monomer distribution. -/
theorem ensembleFinset_self_eq_singleton (M : ℕ) :
    ensembleFinset M M = {monomerDist M} := by
  ext n; simp only [mem_ensembleFinset_iff, Finset.mem_singleton, true_iff]; ext k
  have hsupp : n.1.support ⊆ {1} := by simpa using n.support_subset_Icc
  by_cases hk1 : k = 1
  · subst hk1; have hcount := n.sum_count
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl), Finset.sum_singleton] at hcount
    simp [monomerDist_val, hcount]
  · rw [Finsupp.notMem_support_iff.mp fun hk ↦ hk1 (Finset.mem_singleton.mp (hsupp hk))]
    simp [monomerDist_val, Ne.symm hk1]

/-- At $N = 1$, $\mathcal{E}_{M,1}$ consists solely of the single $M$-mer distribution. -/
theorem ensembleFinset_one_eq {M : ℕ} (hM : 1 ≤ M) :
    ensembleFinset M 1 = {singleClusterDist M hM} := by
  ext n; simp only [mem_ensembleFinset_iff, Finset.mem_singleton, true_iff]
  refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
  have hs := n.support_subset_Icc
  have hleM : ∀ x ∈ n.1.support, x ≤ M := fun x hx ↦ by
    have := (Finset.mem_Icc.mp (hs hx)).2; rwa [Nat.sub_add_cancel hM] at this
  have hdiff : ∑ i ∈ n.1.support, (M - i) * n.1 i = 0 := by
    have h1 : ∑ i ∈ n.1.support, (M - i) * n.1 i + ∑ i ∈ n.1.support, i * n.1 i =
        ∑ i ∈ n.1.support, M * n.1 i := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Nat.add_mul, Nat.sub_add_cancel (hleM i hi)]
    rw [← Finset.mul_sum] at h1
    change _ + n.1.sum (fun i c ↦ i * c) = M * n.1.sum (fun _ c ↦ c) at h1
    rw [n.sum_mass, n.sum_count, mul_one] at h1; omega
  have hsupp : n.1.support ⊆ {M} := fun x hx ↦ by
    have hterm : (M - x) * n.1 x = 0 := Nat.le_zero.mp
      ((Finset.single_le_sum (f := fun i ↦ (M - i) * n.1 i) (fun _ _ ↦ Nat.zero_le _) hx).trans_eq
        hdiff)
    rcases Nat.mul_eq_zero.mp hterm with hMx | hnx
    · have := hleM x hx; exact Finset.mem_singleton.mpr (by omega)
    · exact absurd hnx (Finsupp.mem_support_iff.mp hx)
  change n.1 i = (Finsupp.single M 1) i
  by_cases hiM : i = M
  · subst hiM; have hc := n.sum_count
    rw [n.1.sum_of_support_subset hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl),
      Finset.sum_singleton] at hc
    simp [hc]
  · rw [Finsupp.notMem_support_iff.mp fun hs' ↦ hiM (Finset.mem_singleton.mp (hsupp hs'))]
    simp [Ne.symm hiM]

private def sevenSixTuples (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Icc 0 3 ×ˢ Finset.Icc 0 2 ×ˢ Finset.Icc 0 1 ×ˢ
    Finset.Icc 0 1 ×ˢ Finset.Icc 0 1 ×ˢ Finset.Icc 0 1).filter fun r ↦
    r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2 ≤ N ∧
    N + r.1 + 2 * r.2.1 + 3 * r.2.2.1 + 4 * r.2.2.2.1 + 5 * r.2.2.2.2.1 + 6 * r.2.2.2.2.2 = 7

private def mkSevenDist {N : ℕ} (r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (hr : r ∈ sevenSixTuples N) : FeasibleDist 7 N :=
  have hr' := (Finset.mem_filter.mp hr).2
  ⟨Finsupp.single 1 (N - (r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2)) +
      Finsupp.single 2 r.1 + Finsupp.single 3 r.2.1 + Finsupp.single 4 r.2.2.1 +
      Finsupp.single 5 r.2.2.2.1 + Finsupp.single 6 r.2.2.2.2.1 + Finsupp.single 7 r.2.2.2.2.2,
    by simp,
    by repeat rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
       simp only [Finsupp.sum_single_index]; omega,
    by repeat rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
       simp only [Finsupp.sum_single_index, mul_zero]; omega⟩

private lemma card_ensembleFinset_seven_eq {N : ℕ} (hN : 1 ≤ N) (hN7 : N ≤ 7) :
    (ensembleFinset 7 N).card = (sevenSixTuples N).card := by
  symm; refine Finset.card_bij (fun r hr ↦ mkSevenDist r hr)
    (fun _ _ ↦ (mem_ensembleFinset_iff 7 N _).mpr trivial) ?_ ?_
  · intro ⟨_, _, _, _, _, _⟩ _ ⟨_, _, _, _, _, _⟩ _ heq
    have h := fun k ↦ DFunLike.congr_fun (congrArg Subtype.val heq) k
    have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp only [mkSevenDist, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      at h2 h3 h4 h5 h6 h7
    norm_num at h2 h3 h4 h5 h6 h7; simp only [Prod.mk.injEq]; exact ⟨h2, h3, h4, h5, h6, h7⟩
  · intro n _; let r := (n.1 2, n.1 3, n.1 4, n.1 5, n.1 6, n.1 7)
    have hsupp := n.support_subset_Icc_one_M hN hN7
    have h_hi : ∀ k ≥ 8, n.1 k = 0 := fun k hk ↦
      Finsupp.notMem_support_iff.mp fun hs ↦ by have := (Finset.mem_Icc.mp (hsupp hs)).2; omega
    have hsum7 : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.Icc 1 7, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f ↦ by
      rw [show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]; simp [add_assoc]
    have hc := (hsum7 (n.1 ·)).symm.trans <|
      (Finsupp.sum_of_support_subset _ hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans n.sum_count
    have hm := (hsum7 fun i ↦ i * n.1 i).symm.trans <|
      (Finsupp.sum_of_support_subset _ hsupp (fun i c ↦ i * c) (fun _ _ ↦ by simp)).symm.trans
        n.sum_mass
    refine ⟨r, by simp only [sevenSixTuples, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, r]; omega, ?_⟩
    ext k; by_cases hk8 : k < 8
    · interval_cases k <;> simp [mkSevenDist, r, n.apply_zero]; omega
    · simp [mkSevenDist, h_hi k (by omega), show k ≠ 1 by omega, show k ≠ 2 by omega,
        show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega,
        show k ≠ 7 by omega]

/-- Exact layer cardinalities of the aggregation graph for $M = 7$:
`1, 1, 2, 3, 4, 3, 1` for `N = 7, 6, 5, 4, 3, 2, 1`. -/
theorem ensembleFinset_seven_cards :
    (ensembleFinset 7 7).card = 1 ∧ (ensembleFinset 7 6).card = 1 ∧
    (ensembleFinset 7 5).card = 2 ∧ (ensembleFinset 7 4).card = 3 ∧
    (ensembleFinset 7 3).card = 4 ∧ (ensembleFinset 7 2).card = 3 ∧
    (ensembleFinset 7 1).card = 1 := by
  repeat rw [card_ensembleFinset_seven_eq (by decide) (by decide)]
  decide

/-! ### Section 2: Aggregation Kernels and Binary Merge Stoichiometry -/

/-- Binary aggregation kernel $K_{i,j}$ satisfying symmetry $K_{i,j} = K_{j,i}$, positivity on
positive cluster masses, and monomer normalization $K_{1,1} = 1$. -/
structure AggKernel where
  /-- Coagulation rate constant $K_{i,j}$ for cluster masses `i` and `j`. -/
  rate : ℕ → ℕ → ℝ
  /-- Symmetry $K_{i,j} = K_{j,i}$. -/
  symm : ∀ i j, rate i j = rate j i
  /-- Strict positivity on positive cluster masses. -/
  pos : ∀ ⦃i j⦄, 1 ≤ i → 1 ≤ j → 0 < rate i j
  /-- Monomer normalization $K_{1,1} = 1$. -/
  norm_one_one : rate 1 1 = 1

@[ext] lemma AggKernel.ext {K₁ K₂ : AggKernel} (h : ∀ i j, K₁.rate i j = K₂.rate i j) :
    K₁ = K₂ := by
  cases K₁; cases K₂; congr 1; funext i j; exact h i j

lemma AggKernel.nonneg (K : AggKernel) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    0 ≤ K.rate i j :=
  le_of_lt (K.pos hi hj)

/-- The constant kernel $K_{i,j} = 1$. -/
def AggKernel.const : AggKernel :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ rfl, fun _ _ _ _ ↦ zero_lt_one, rfl⟩

@[simp] lemma AggKernel.const_rate (i j : ℕ) : AggKernel.const.rate i j = 1 := by
  unfold AggKernel.const; rfl

/-- The normalized sum kernel $K_{i,j} = (i + j) / 2$. -/
def AggKernel.sum : AggKernel :=
  ⟨fun i j ↦ ((i : ℝ) + (j : ℝ)) / 2, fun _ _ ↦ by ring, fun {i j} hi hj ↦ by
    have : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi; have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    linarith, by norm_num⟩

@[simp] lemma AggKernel.sum_rate (i j : ℕ) :
    AggKernel.sum.rate i j = ((i : ℝ) + (j : ℝ)) / 2 := by
  unfold AggKernel.sum; rfl

/-- The product kernel $K_{i,j} = i j$. -/
def AggKernel.prod : AggKernel :=
  ⟨fun i j ↦ (i : ℝ) * (j : ℝ), fun _ _ ↦ by ring,
    fun {_ _} hi hj ↦ mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
    by norm_num⟩

@[simp] lemma AggKernel.prod_rate (i j : ℕ) :
    AggKernel.prod.rate i j = (i : ℝ) * (j : ℝ) := by
  unfold AggKernel.prod; rfl

/-- Normalized affine linear combinations of the constant and sum kernels:
$K_{i,j} = (1 - t) + t \frac{i + j}{2}$ for $t \ge 0$ (strictly positive on $i, j \ge 1$ since
$(i + j)/2 \ge 1$, with $K_{1,1} = 1$). -/
def AggKernel.linearComb (t : ℝ) (ht : 0 ≤ t) : AggKernel :=
  ⟨fun i j ↦ (1 - t) + t * (((i : ℝ) + (j : ℝ)) / 2), fun _ _ ↦ by ring,
    fun {i j} hi hj ↦ by
      have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi
      have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
      have hhalf : (1 : ℝ) ≤ ((i : ℝ) + (j : ℝ)) / 2 := by linarith
      nlinarith,
    by norm_num⟩

@[simp] lemma AggKernel.linearComb_rate (t : ℝ) (ht : 0 ≤ t) (i j : ℕ) :
    (AggKernel.linearComb t ht).rate i j = (1 - t) + t * (((i : ℝ) + (j : ℝ)) / 2) := by
  unfold AggKernel.linearComb; rfl

/-- At `t = 0`, `AggKernel.linearComb` specializes to `AggKernel.const`. -/
theorem AggKernel.linearComb_zero : AggKernel.linearComb 0 le_rfl = AggKernel.const :=
  AggKernel.ext fun _ _ ↦ by simp

/-- At `t = 1`, `AggKernel.linearComb` specializes to `AggKernel.sum`. -/
theorem AggKernel.linearComb_one : AggKernel.linearComb 1 zero_le_one = AggKernel.sum :=
  AggKernel.ext fun _ _ ↦ by simp

/-- Truncated pointwise subtraction on `ℕ →₀ ℕ`. -/
def finsuppSub (f g : ℕ →₀ ℕ) : ℕ →₀ ℕ := f.zipWith (· - ·) (Nat.sub_self 0) g

@[simp] lemma finsuppSub_apply (f g : ℕ →₀ ℕ) (k : ℕ) : finsuppSub f g k = f k - g k := by
  unfold finsuppSub; exact Finsupp.zipWith_apply

/-- Result of merging a cluster of mass `a` and a cluster of mass `b` in distribution `n'`. -/
def mergeDist (n' : ℕ →₀ ℕ) (a b : ℕ) : ℕ →₀ ℕ :=
  finsuppSub (finsuppSub (n' + Finsupp.single (a + b) 1) (Finsupp.single a 1)) (Finsupp.single b 1)

lemma mergeDist_def (n' : ℕ →₀ ℕ) (a b : ℕ) : mergeDist n' a b =
    finsuppSub (finsuppSub (n' + Finsupp.single (a + b) 1) (Finsupp.single a 1))
      (Finsupp.single b 1) := by
  unfold mergeDist; rfl

/-- Availability predicate for merging clusters of masses `a` and `b` in distribution `n'`. -/
def CanMerge (n' : ℕ →₀ ℕ) (a b : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ (if a = b then 2 ≤ n' a else 1 ≤ n' a ∧ 1 ≤ n' b)

lemma canMerge_iff (n' : ℕ →₀ ℕ) (a b : ℕ) :
    CanMerge n' a b ↔ 1 ≤ a ∧ 1 ≤ b ∧ (if a = b then 2 ≤ n' a else 1 ≤ n' a ∧ 1 ≤ n' b) := by
  unfold CanMerge; rfl

/-- Decidability of the binary merge availability predicate `CanMerge n' a b`. -/
instance instDecidableCanMerge (n' : ℕ →₀ ℕ) (a b : ℕ) : Decidable (CanMerge n' a b) :=
  decidable_of_iff' _ (canMerge_iff n' a b)

lemma mergeDist_symm (n' : ℕ →₀ ℕ) (a b : ℕ) : mergeDist n' a b = mergeDist n' b a := by
  ext k; simp only [mergeDist, finsuppSub_apply, Finsupp.coe_add, Pi.add_apply, Nat.add_comm a b]
  omega

lemma canMerge_symm (n' : ℕ →₀ ℕ) (a b : ℕ) : CanMerge n' a b ↔ CanMerge n' b a := by
  unfold CanMerge; split_ifs <;> subst_vars <;> omega

/-- Exact stoichiometric balance in `ℤ` for an admissible binary merge `(a) + (b) → (a + b)`. -/
theorem mergeDist_apply_int {n' : ℕ →₀ ℕ} {a b : ℕ} (h : CanMerge n' a b) (k : ℕ) :
    (mergeDist n' a b k : ℤ) = (n' k : ℤ) + (if k = a + b then 1 else 0) -
      (if k = a then 1 else 0) - (if k = b then 1 else 0) := by
  rcases h with ⟨_, _, hab⟩
  simp only [mergeDist, finsuppSub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs at hab ⊢ <;> subst_vars <;> omega

/-- Exact stoichiometric balance in `ℝ` for an admissible binary merge `(a) + (b) → (a + b)`. -/
theorem mergeDist_apply_real {n' : ℕ →₀ ℕ} {a b : ℕ} (h : CanMerge n' a b) (k : ℕ) :
    (mergeDist n' a b k : ℝ) = (n' k : ℝ) + (if k = a + b then 1 else 0) -
      (if k = a then 1 else 0) - (if k = b then 1 else 0) := by
  exact_mod_cast mergeDist_apply_int h k

private lemma sum_finsupp_signed {f n : ℕ →₀ ℕ} {u v w : ℕ} (s₁ s₂ s₃ : ℤ)
    (hsupp : f.support ⊆ n.support ∪ {u, v, w})
    (happly : ∀ k : ℕ, (f k : ℤ) = (n k : ℤ) + (if k = u then s₁ else 0) +
      (if k = v then s₂ else 0) + (if k = w then s₃ else 0)) :
    ((f.sum fun _ c ↦ c : ℕ) : ℤ) = ((n.sum fun _ c ↦ c : ℕ) : ℤ) + s₁ + s₂ + s₃ ∧
      ((f.sum fun i c ↦ i * c : ℕ) : ℤ) =
        ((n.sum fun i c ↦ i * c : ℕ) : ℤ) + s₁ * u + s₂ * v + s₃ * w := by
  let s := n.support ∪ {u, v, w}; have hsub : n.support ⊆ s := Finset.subset_union_left
  have hu : u ∈ s := Finset.mem_union_right _ (by simp)
  have hv : v ∈ s := Finset.mem_union_right _ (by simp)
  have hw : w ∈ s := Finset.mem_union_right _ (by simp)
  have hf_c : f.sum (fun _ c ↦ c) = ∑ k ∈ s, f k :=
    Finsupp.sum_of_support_subset f hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl)
  have hn_c : n.sum (fun _ c ↦ c) = ∑ k ∈ s, n k :=
    Finsupp.sum_of_support_subset n hsub (fun _ c ↦ c) (fun _ _ ↦ rfl)
  have hf_m : f.sum (fun i c ↦ i * c) = ∑ k ∈ s, k * f k :=
    Finsupp.sum_of_support_subset f hsupp (fun i c ↦ i * c) (fun _ _ ↦ by simp)
  have hn_m : n.sum (fun i c ↦ i * c) = ∑ k ∈ s, k * n k :=
    Finsupp.sum_of_support_subset n hsub (fun i c ↦ i * c) (fun _ _ ↦ by simp)
  refine ⟨by rw [hf_c, hn_c, Nat.cast_sum, Nat.cast_sum]; simp_rw [happly]
             simp [Finset.sum_add_distrib, hu, hv, hw, add_assoc], ?_⟩
  rw [hf_m, hn_m, Nat.cast_sum, Nat.cast_sum]; simp only [Nat.cast_mul]
  rw [Finset.sum_congr rfl fun (k : ℕ) _ ↦ show (k : ℤ) * (f k : ℤ) = (k : ℤ) * (n k : ℤ) +
      (if k = u then s₁ * (k : ℤ) else 0) + (if k = v then s₂ * (k : ℤ) else 0) +
      (if k = w then s₃ * (k : ℤ) else 0)
    by rw [happly k]; split_ifs <;> ring]
  simp [Finset.sum_add_distrib, hu, hv, hw, add_assoc]

/-- Merging any available pair `(a, b)` in a distribution of $\mathcal{E}_{M,N+1}$ produces a
feasible distribution in $\mathcal{E}_{M,N}$. -/
theorem mergeDist_mem_feasible {M N : ℕ} (n' : FeasibleDist M (N + 1)) {a b : ℕ}
    (h : CanMerge n'.1 a b) : mergeDist n'.1 a b 0 = 0 ∧
      (mergeDist n'.1 a b).sum (fun _ c ↦ c) = N ∧
      (mergeDist n'.1 a b).sum (fun i c ↦ i * c) = M := by
  rcases h with ⟨ha, hb, hab⟩
  have h0 : mergeDist n'.1 a b 0 = 0 := Int.ofNat_eq_zero.mp <| by
    rw [mergeDist_apply_int ⟨ha, hb, hab⟩ 0, n'.apply_zero]; split_ifs <;> omega
  have hsupp : (mergeDist n'.1 a b).support ⊆ n'.1.support ∪ {a + b, a, b} := fun k hk ↦ by
    by_cases hkab : k = a + b; · exact Finset.mem_union_right _ (by simp [hkab])
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr fun hnk ↦
      Finsupp.mem_support_iff.mp hk ?_)
    have hint := mergeDist_apply_int ⟨ha, hb, hab⟩ k; rw [hnk] at hint; split_ifs at hint <;> omega
  obtain ⟨hc, hm⟩ := sum_finsupp_signed 1 (-1) (-1) hsupp fun k ↦ by
    rw [mergeDist_apply_int ⟨ha, hb, hab⟩ k]; split_ifs <;> ring
  rw [n'.sum_count] at hc; rw [n'.sum_mass] at hm
  exact ⟨h0, Int.ofNat_inj.mp (by push_cast at hc; omega),
    Int.ofNat_inj.mp (by push_cast at hm; omega)⟩

end

end Papers.arxiv_2009_07017
