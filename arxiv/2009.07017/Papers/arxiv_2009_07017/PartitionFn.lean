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

public import Papers.arxiv_2009_07017.Kinetics
public import Papers.arxiv_2009_07017.Multiplicity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection Functional, Partition Function, and Propagation Equations

This module formalizes the recursive selection functional $W(\mathbf{n})$, microcanonical partition
function $\Omega_{M,N}$, exact equivalence with master-equation ensemble probabilities, the
unbiased constant-kernel identity, partition propagation recursion, and the closed-form product
representation of $\Omega_{M,N}$ for Themis Matsoukas, *The Smoluchowski Ensemble: Statistical
Mechanics of Aggregation* (`arXiv:2009.07017v1`, *Entropy* 2020, 22(10), 1181) under standard Lean
axioms.

## Main declarations

- `unmerge`, `selectionFunctional`, `partitionFn`, `thermoProb`: recursive selection functional
  and thermodynamic ensemble weights.
- `selectionFunctional_pos`, `partitionFn_pos`, `selectionFunctional_const`.
- `thermoProb_eq_ensembleProb`, `thermoProb_const_eq_unbiased`.
- `selectionFunctional_recursion_ratio`, `partitionFn_propagation`,
  `partitionFn_selection_ratio`, `partitionFn_eq_unbiased_mul_prod_meanKernel`.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 3, §3.1 (Eq. (18), line 428; Eq. (20), line 448): `thermoProb`, `partitionFn`,
  `thermoProb_eq_ensembleProb`.
- Chapter 3, §3.3 (Eq. (28), lines 536–541): `thermoProb_const_eq_unbiased`,
  `selectionFunctional_const`.
- Chapter 3, §3.4 (Eq. (33), line 607; Eq. (30), line 572; Eq. (31), line 583; repaired Eq. (29),
  lines 551–560; repaired Eq. (32), line 596) and Appendix A.2, Eq. (A12) (lines 1949–1964):
  `selectionFunctional`, `selectionFunctional_recursion_ratio`, `partitionFn_propagation`,
  `partitionFn_selection_ratio`, `partitionFn_eq_unbiased_mul_prod_meanKernel`.

## Formalization notes

- Formalization Notes 2 and 3 in `README.md` (`## Formalization Notes`): Eq. (32) upper index
  `M - N + 1` vs `M - N - 1`, and Eq. (29) / Appendix A.2, Eq. (A12) (line 1958) duplicate
  factors; counterexamples in `ContinuousLimit.lean`, repaired statements proved here.
-/

public section

namespace Papers.arxiv_2009_07017

noncomputable section

/-- Reverse binary transition splitting a cluster of mass `a + b` back into `a` and `b`. -/
def unmerge (n : ℕ →₀ ℕ) (a b : ℕ) : ℕ →₀ ℕ :=
  finsuppSub n (Finsupp.single (a + b) 1) + Finsupp.single a 1 + Finsupp.single b 1

lemma unmerge_def (n : ℕ →₀ ℕ) (a b : ℕ) :
    unmerge n a b =
      finsuppSub n (Finsupp.single (a + b) 1) + Finsupp.single a 1 + Finsupp.single b 1 := by
  unfold unmerge; rfl

lemma unmerge_symm (n : ℕ →₀ ℕ) (a b : ℕ) : unmerge n a b = unmerge n b a := by
  ext k; simp only [unmerge, finsuppSub_apply, Finsupp.coe_add, Pi.add_apply, Nat.add_comm a b]
  omega

lemma unmerge_properties {M N : ℕ} (n : FeasibleDist M N) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hnab : 1 ≤ n.1 (a + b)) :
    let n' := unmerge n.1 a b
    (n' 0 = 0 ∧ n'.sum (fun _ c ↦ c) = N + 1 ∧ n'.sum (fun k c ↦ k * c) = M) ∧
      CanMerge n' a b ∧ mergeDist n' a b = n.1 := by
  dsimp only; let n' := unmerge n.1 a b
  have hn'_int : ∀ k : ℕ, (n' k : ℤ) = (n.1 k : ℤ) - (if k = a + b then 1 else 0) +
      (if k = a then 1 else 0) + (if k = b then 1 else 0) := fun k ↦ by
    simp only [n', unmerge, finsuppSub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    rcases eq_or_ne k (a + b) with rfl | hkab <;> split_ifs at hnab ⊢ <;> omega
  have hn'0 : n' 0 = 0 := Int.ofNat_eq_zero.mp <| by
    rw [hn'_int 0, n.apply_zero]; split_ifs <;> omega
  have hsupp' : n'.support ⊆ n.1.support ∪ {a + b, a, b} := fun k hk ↦ by
    by_cases hka : k = a; · exact Finset.mem_union_right _ (by simp [hka])
    by_cases hkb : k = b; · exact Finset.mem_union_right _ (by simp [hkb])
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr fun hnk ↦
      Finsupp.mem_support_iff.mp hk ?_)
    have hi := hn'_int k; rw [hnk] at hi; split_ifs at hi <;> omega
  let s := n.1.support ∪ {a + b, a, b}
  have hab_m : a + b ∈ s := Finset.mem_union_right _ (by simp)
  have ha_m : a ∈ s := Finset.mem_union_right _ (by simp)
  have hb_m : b ∈ s := Finset.mem_union_right _ (by simp)
  have hsum_c : n'.sum (fun _ c ↦ c) = N + 1 := by
    have h1 := Finsupp.sum_of_support_subset n' hsupp' (fun _ c ↦ c) (fun _ _ ↦ rfl)
    have h2 := Finsupp.sum_of_support_subset n.1 (Finset.subset_union_left (s₂ := {a + b, a, b}))
      (fun _ c ↦ c) (fun _ _ ↦ rfl)
    have hz : ((∑ k ∈ s, n' k : ℕ) : ℤ) = ((∑ k ∈ s, n.1 k : ℕ) : ℤ) + 1 := by
      rw [Nat.cast_sum, Nat.cast_sum]; simp_rw [hn'_int]
      simp [Finset.sum_add_distrib, hab_m, ha_m, hb_m]
    rw [h1, Int.ofNat_inj.mp hz, ← h2, n.sum_count]
  have hsum_m : n'.sum (fun k c ↦ k * c) = M := by
    have h1 := Finsupp.sum_of_support_subset n' hsupp' (fun k c ↦ k * c) (fun _ _ ↦ by simp)
    have h2 := Finsupp.sum_of_support_subset n.1 (Finset.subset_union_left (s₂ := {a + b, a, b}))
      (fun k c ↦ k * c) (fun _ _ ↦ by simp)
    have hpt : ∀ k ∈ s, (k : ℤ) * (n' k : ℤ) = (k : ℤ) * (n.1 k : ℤ) -
        (if k = a + b then (k : ℤ) else 0) + (if k = a then (k : ℤ) else 0) +
        (if k = b then (k : ℤ) else 0) := fun k _ ↦ by rw [hn'_int k]; split_ifs <;> ring
    have hz : ((∑ k ∈ s, k * n' k : ℕ) : ℤ) = ((∑ k ∈ s, k * n.1 k : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Nat.cast_sum,
        Finset.sum_congr rfl fun k hk ↦ by rw [Nat.cast_mul, hpt k hk]]
      simp [Finset.sum_add_distrib, hab_m, ha_m, hb_m]; ring
    rw [h1, Int.ofNat_inj.mp hz, ← h2, n.sum_mass]
  have hcm : CanMerge n' a b := by
    rw [canMerge_iff]; refine ⟨ha, hb, ?_⟩
    have hia := hn'_int a; have hib := hn'_int b
    rcases eq_or_ne a b with rfl | hne
    · simp only [↓reduceIte, show a ≠ a + a by omega] at hia ⊢; omega
    · simp only [hne, hne.symm, ↓reduceIte, show a ≠ a + b by omega,
        show b ≠ a + b by omega] at hia hib ⊢; omega
  have hmerge : mergeDist n' a b = n.1 := by
    ext k; have hm_int := mergeDist_apply_int hcm k; rw [hn'_int k] at hm_int
    exact Int.ofNat_inj.mp (by omega)
  exact ⟨⟨hn'0, hsum_c, hsum_m⟩, hcm, hmerge⟩

private lemma unmerge_eq_of_mergeDist {n' : ℕ →₀ ℕ} {a b : ℕ} (h : CanMerge n' a b) :
    unmerge (mergeDist n' a b) a b = n' := by
  have h' := h; rw [canMerge_iff] at h'
  rcases h' with ⟨ha, hb, hab⟩
  have hm_ab := mergeDist_apply_int h (a + b)
  have hnab : 1 ≤ mergeDist n' a b (a + b) := by split_ifs at hm_ab <;> omega
  ext k; have hm_int := mergeDist_apply_int h k
  simp only [unmerge, finsuppSub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  rcases eq_or_ne k (a + b) with rfl | hkab <;> split_ifs at hm_int hnab ⊢ <;> omega

/-- Selection functional $W(\mathbf{n})$ propagated recursively by generation $g = M - N$ from
$W(\mathbf{n}^0) = 1$ at $g = 0$. -/
def selectionFunctional (K : AggKernel) (M : ℕ) : (g : ℕ) → (ℕ →₀ ℕ) → ℝ
  | 0, _ => 1
  | g + 1, n =>
    (1 / (g + 1 : ℝ)) * ∑ i ∈ Finset.Icc 2 M, (n i : ℝ) *
      ∑ j ∈ Finset.Icc 1 (i - 1), K.rate (i - j) j *
        selectionFunctional K M g (unmerge n (i - j) j)

@[simp] lemma selectionFunctional_zero (K : AggKernel) (M : ℕ) (n : ℕ →₀ ℕ) :
    selectionFunctional K M 0 n = 1 := by
  unfold selectionFunctional; rfl

lemma selectionFunctional_succ (K : AggKernel) (M g : ℕ) (n : ℕ →₀ ℕ) :
    selectionFunctional K M (g + 1) n =
      (1 / (g + 1 : ℝ)) * ∑ i ∈ Finset.Icc 2 M, (n i : ℝ) *
        ∑ j ∈ Finset.Icc 1 (i - 1), K.rate (i - j) j *
          selectionFunctional K M g (unmerge n (i - j) j) := by
  conv_lhs => unfold selectionFunctional

lemma selectionFunctional_nonneg (K : AggKernel) (M : ℕ) (g : ℕ) (n : ℕ →₀ ℕ) :
    0 ≤ selectionFunctional K M g n := by
  induction g generalizing n with
  | zero => simp [selectionFunctional_zero]
  | succ g ih =>
    rw [selectionFunctional_succ]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j hj ↦ ?_))
    obtain ⟨hj1, hji⟩ := Finset.mem_Icc.mp hj
    exact mul_nonneg (K.nonneg (by omega) hj1) (ih _)

/-- For the constant kernel $K_{i,j} = 1$, $W(\mathbf{n}) = 1$ identically across all
generations. -/
theorem selectionFunctional_const {M g : ℕ} (hg : g < M) (n : FeasibleDist M (M - g)) :
    selectionFunctional AggKernel.const M g n.1 = 1 := by
  induction g with
  | zero => exact selectionFunctional_zero AggKernel.const M n.1
  | succ g ih =>
    let N := M - (g + 1); have hsupp := n.support_subset_Icc_one_M (by omega) (by omega)
    rw [selectionFunctional_succ]
    have hinner : ∀ i ∈ Finset.Icc 2 M, (n.1 i : ℝ) *
        ∑ j ∈ Finset.Icc 1 (i - 1), AggKernel.const.rate (i - j) j *
          selectionFunctional AggKernel.const M g (unmerge n.1 (i - j) j) =
        (n.1 i : ℝ) * ((i : ℝ) - 1) := fun i hi ↦ by
      obtain ⟨hi2, _⟩ := Finset.mem_Icc.mp hi
      rcases Nat.eq_zero_or_pos (n.1 i) with hni0 | hni_pos
      · simp [hni0]
      · have hsum_j : ∑ j ∈ Finset.Icc 1 (i - 1), AggKernel.const.rate (i - j) j *
            selectionFunctional AggKernel.const M g (unmerge n.1 (i - j) j) = (i : ℝ) - 1 := by
          have hterm : ∀ j ∈ Finset.Icc 1 (i - 1), AggKernel.const.rate (i - j) j *
              selectionFunctional AggKernel.const M g (unmerge n.1 (i - j) j) = 1 := fun j hj ↦ by
            obtain ⟨hj1, hji⟩ := Finset.mem_Icc.mp hj
            have hab : (i - j) + j = i := Nat.sub_add_cancel (by omega)
            obtain ⟨hfeas, _, _⟩ := unmerge_properties n (by omega) hj1 (hab.symm ▸ hni_pos)
            have hfeas' : (unmerge n.1 (i - j) j) 0 = 0 ∧
                (unmerge n.1 (i - j) j).sum (fun _ c ↦ c) = M - g ∧
                (unmerge n.1 (i - j) j).sum (fun k c ↦ k * c) = M := by
              rw [show M - g = N + 1 by omega]; exact hfeas
            rw [ih (by omega) ⟨unmerge n.1 (i - j) j, hfeas'⟩, AggKernel.const_rate, one_mul]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (by omega)
          rw [show i - 1 + 1 - 1 = i - 1 by omega, Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring
        rw [hsum_j]
    rw [Finset.sum_congr rfl hinner]
    have hsum1 : ∑ i ∈ Finset.Icc 2 M, (n.1 i : ℝ) * ((i : ℝ) - 1) =
        ∑ i ∈ Finset.Icc 1 M, (n.1 i : ℝ) * ((i : ℝ) - 1) := by
      have hioc : Finset.Ioc 1 M = Finset.Icc 2 M := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ M), hioc]; simp
    have hcount : ∑ i ∈ Finset.Icc 1 M, (n.1 i : ℝ) = (N : ℝ) := by
      exact_mod_cast (Finsupp.sum_of_support_subset _ hsupp (fun _ c ↦ c)
        (fun _ _ ↦ rfl)).symm.trans n.sum_count
    have hmass : ∑ i ∈ Finset.Icc 1 M, (i : ℝ) * (n.1 i : ℝ) = (M : ℝ) := by
      exact_mod_cast (Finsupp.sum_of_support_subset _ hsupp (fun i c ↦ i * c)
        (fun _ _ ↦ by simp)).symm.trans n.sum_mass
    rw [hsum1, show ∑ i ∈ Finset.Icc 1 M, (n.1 i : ℝ) * ((i : ℝ) - 1) =
        (∑ i ∈ Finset.Icc 1 M, (i : ℝ) * (n.1 i : ℝ)) - ∑ i ∈ Finset.Icc 1 M, (n.1 i : ℝ) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hmass, hcount]
    have hMN : (M : ℝ) - (N : ℝ) = (g : ℝ) + 1 := by
      have : M = N + (g + 1) := by omega
      rw [this]; push_cast; ring
    rw [hMN]
    have hg1 : (g : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Microcanonical partition function $\Omega_{M,N} = \sum_{\mathbf{n} \in \mathcal{E}_{M,N}}
\mathbf{n}! W(\mathbf{n})$. -/
def partitionFn (K : AggKernel) (M N : ℕ) : ℝ :=
  ∑ n ∈ ensembleFinset M N, (multiplicity n.1 : ℝ) * selectionFunctional K M (M - N) n.1

lemma partitionFn_def (K : AggKernel) (M N : ℕ) :
    partitionFn K M N =
      ∑ n ∈ ensembleFinset M N, (multiplicity n.1 : ℝ) * selectionFunctional K M (M - N) n.1 := by
  unfold partitionFn; rfl

/-- Thermodynamic ensemble probability
$P(\mathbf{n}) = \frac{\mathbf{n}! W(\mathbf{n})}{\Omega_{M,N}}$. -/
def thermoProb (K : AggKernel) (M N : ℕ) (n : FeasibleDist M N) : ℝ :=
  (multiplicity n.1 : ℝ) * selectionFunctional K M (M - N) n.1 / partitionFn K M N

lemma thermoProb_def (K : AggKernel) (M N : ℕ) (n : FeasibleDist M N) :
    thermoProb K M N n =
      (multiplicity n.1 : ℝ) * selectionFunctional K M (M - N) n.1 / partitionFn K M N := by
  unfold thermoProb; rfl

private lemma ordered_unmerge_sum_eq_unordered {M N : ℕ} (hN : 1 ≤ N) (hNM : N + 1 ≤ M)
    (n : FeasibleDist M N) (Φ : (ℕ →₀ ℕ) → ℕ → ℕ → ℝ) (hΦ : ∀ m a b, Φ m a b = Φ m b a) :
    (∑ i ∈ Finset.Icc 2 M, (n.1 i : ℝ) * ∑ j ∈ Finset.Icc 1 (i - 1),
      Φ (unmerge n.1 (i - j) j) (i - j) j) =
    ∑ n' ∈ ensembleFinset M (N + 1), ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc a M,
      if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1 then
        (n.1 (a + b) : ℝ) * (2 / (1 + if a = b then 1 else 0)) * Φ n'.1 a b
      else 0 := by
  have hsupp := n.support_subset_Icc_one_M hN (by omega)
  let psi : ℕ → ℕ → ℝ := fun a b ↦
    if 1 ≤ n.1 (a + b) then (n.1 (a + b) : ℝ) * Φ (unmerge n.1 a b) a b else 0
  have hpsi_symm : ∀ a b, psi a b = psi b a := fun a b ↦ by
    dsimp only [psi]; rw [Nat.add_comm a b, unmerge_symm, hΦ]
  have hL1 : (∑ i ∈ Finset.Icc 2 M, (n.1 i : ℝ) * ∑ j ∈ Finset.Icc 1 (i - 1),
      Φ (unmerge n.1 (i - j) j) (i - j) j) =
      ∑ i ∈ Finset.Icc 2 M, ∑ j ∈ Finset.Icc 1 (i - 1), psi (i - j) j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; obtain ⟨_, hji⟩ := Finset.mem_Icc.mp hj
    dsimp only [psi]; rw [Nat.sub_add_cancel (by omega)]
    by_cases h0 : n.1 i = 0
    · simp [h0]
    · have hpos : 1 ≤ n.1 i := Nat.pos_of_ne_zero h0; simp [hpos]
  have hL2 : (∑ i ∈ Finset.Icc 2 M, ∑ j ∈ Finset.Icc 1 (i - 1), psi (i - j) j) =
      ∑ j ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc 2 M, if j ≤ i - 1 then psi (i - j) j else 0 := by
    have hstep : ∀ i ∈ Finset.Icc 2 M, (∑ j ∈ Finset.Icc 1 (i - 1), psi (i - j) j) =
        ∑ j ∈ Finset.Icc 1 M, if j ≤ i - 1 then psi (i - j) j else 0 := fun i hi ↦ by
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
      symm; rw [← Finset.sum_filter]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact Iff.intro (fun h ↦ And.intro h.1.1 h.2)
        (fun h ↦ And.intro (And.intro h.1 (by omega)) h.2)
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hL3 : (∑ j ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc 2 M, if j ≤ i - 1 then psi (i - j) j else 0) =
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, psi a b := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
    have hzero_a : ∀ a ∈ Finset.Icc 1 M, ¬ (a + j ≤ M) → psi a j = 0 := fun a _ h ↦ by
      dsimp only [psi]
      have hnot : n.1 (a + j) = 0 := Finsupp.notMem_support_iff.mp fun hs ↦
        h (Finset.mem_Icc.mp (hsupp hs)).2
      simp [hnot]
    rw [← Finset.sum_filter, ← Finset.sum_subset
      (Finset.filter_subset (fun a ↦ a + j ≤ M) (Finset.Icc 1 M))
      (fun a ha hnot ↦ hzero_a a ha fun hle ↦ hnot (Finset.mem_filter.mpr ⟨ha, hle⟩))]
    refine Finset.sum_bij (fun i _ ↦ i - j)
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        exact ⟨a + j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha.2⟩, by omega⟩,
          by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hL1, hL2, hL3,
    show ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, psi a b =
      2 * ((1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, psi a b) by ring,
    ← unordered_sum_eq_half_ordered_sum (M := M) hpsi_symm, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := ensembleFinset M (N + 1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨hab, _⟩ := Finset.mem_Icc.mp hb
  rcases Nat.eq_zero_or_pos (n.1 (a + b)) with h0 | hpos
  · have hno : ∀ n' ∈ ensembleFinset M (N + 1),
        ¬ (CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1) := fun n' _ ⟨hcm, hm⟩ ↦ by
      have hi := mergeDist_apply_int hcm (a + b); rw [hm] at hi; simp only [↓reduceIte] at hi; omega
    simp [psi, h0, hno]
  · obtain ⟨hfeas, hcm, hmerge⟩ := unmerge_properties n ha1 (le_trans ha1 hab) hpos
    let n'₀ : FeasibleDist M (N + 1) := ⟨unmerge n.1 a b, hfeas⟩
    rw [Finset.sum_eq_single n'₀
      (fun n' _ hne ↦ ite_eq_right_iff.mpr fun hc ↦ absurd (Subtype.ext (by
        rw [← unmerge_eq_of_mergeDist hc.1, hc.2])) hne)
      (fun hnot ↦ absurd ((mem_ensembleFinset_iff M (N + 1) n'₀).mpr trivial) hnot)]
    simp only [psi, show 1 ≤ n.1 (a + b) from hpos, hcm, hmerge, and_self, ↓reduceIte, n'₀]; ring

private lemma thermo_induction (K : AggKernel) {M : ℕ} :
    ∀ g < M,
      (∀ n : FeasibleDist M (M - g), 0 < selectionFunctional K M g n.1) ∧
      0 < partitionFn K M (M - g) ∧
      (∀ n : FeasibleDist M (M - g), thermoProb K M (M - g) n = ensembleProb K M (M - g) n) ∧
      (∀ g' < g, partitionFn K M (M - g') / partitionFn K M (M - (g' + 1)) =
        (((g' + 1 : ℕ) : ℝ) / ((M - (g' + 1) : ℕ) : ℝ)) *
          (1 / meanEnsembleKernel K M (M - g'))) := by
  intro g hg; induction g with
  | zero =>
    have hpart : partitionFn K M M = 1 := by
      unfold partitionFn; rw [ensembleFinset_self_eq_singleton M, Finset.sum_singleton]
      simp [monomerDist_val, multiplicity_single, selectionFunctional_zero]
    refine ⟨fun _ ↦ zero_lt_one, by simp [hpart], fun n ↦ ?_,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    have hmem : n ∈ ({monomerDist M} : Finset (FeasibleDist M M)) := by
      rw [← ensembleFinset_self_eq_singleton M]; exact (mem_ensembleFinset_iff M M n).mpr trivial
    rw [Finset.mem_singleton.mp hmem]; unfold thermoProb
    simp [hpart, ensembleProb_self, monomerDist_val, multiplicity_single, selectionFunctional_zero]
  | succ g ih =>
    obtain ⟨ih_W, ih_Z, ih_P, ih_rec⟩ := ih (by omega)
    let N := M - (g + 1)
    have hN : 1 ≤ N := by omega
    have hNM : N + 1 ≤ M := by omega
    have hMg : M - g = N + 1 := by omega
    have hMN : M - N = g + 1 := by omega
    have hW_pos : ∀ n : FeasibleDist M N, 0 < selectionFunctional K M (g + 1) n.1 := fun n ↦ by
      obtain ⟨n'₀, a₀, b₀, ha₀, hb₀, hcm₀, hmerge₀⟩ := exists_parent_merge n hN (by omega)
      obtain ⟨ha₀1, _⟩ := Finset.mem_Icc.mp ha₀; obtain ⟨hab₀, _⟩ := Finset.mem_Icc.mp hb₀
      let i₀ := a₀ + b₀
      have hni₀ : 1 ≤ n.1 i₀ := by
        have hi := mergeDist_apply_int hcm₀ (a₀ + b₀); rw [hmerge₀] at hi
        simp only [↓reduceIte, show a₀ + b₀ ≠ a₀ by omega, show a₀ + b₀ ≠ b₀ by omega] at hi
        dsimp only [i₀]; omega
      have hi₀M : i₀ ≤ M := (Finset.mem_Icc.mp (n.support_subset_Icc_one_M hN (by omega)
        (Finsupp.mem_support_iff.mpr (by omega)))).2
      have hunm : unmerge n.1 (i₀ - b₀) b₀ = n'₀.1 := by
        rw [show i₀ - b₀ = a₀ by omega, ← hmerge₀, unmerge_eq_of_mergeDist hcm₀]
      let n'₀_g : FeasibleDist M (M - g) :=
        ⟨n'₀.1, n'₀.2.1, by rw [hMg]; exact n'₀.2.2.1, n'₀.2.2.2⟩
      have hterm_pos : 0 < (n.1 i₀ : ℝ) * (K.rate (i₀ - b₀) b₀ *
          selectionFunctional K M g (unmerge n.1 (i₀ - b₀) b₀)) := by
        rw [hunm, show i₀ - b₀ = a₀ by omega]
        exact mul_pos (Nat.cast_pos.mpr hni₀)
          (mul_pos (K.pos ha₀1 (le_trans ha₀1 hab₀)) (ih_W n'₀_g))
      have hle_j := Finset.single_le_sum (f := fun j ↦ (n.1 i₀ : ℝ) * (K.rate (i₀ - j) j *
          selectionFunctional K M g (unmerge n.1 (i₀ - j) j)))
        (fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
          (K.nonneg (by have := (Finset.mem_Icc.mp hj).2; omega : 1 ≤ i₀ - j)
            (Finset.mem_Icc.mp hj).1)
          (selectionFunctional_nonneg K M g _)))
        (Finset.mem_Icc.mpr ⟨le_trans ha₀1 hab₀, (by omega : b₀ ≤ i₀ - 1)⟩)
      have hle_i := Finset.single_le_sum (f := fun i ↦ (n.1 i : ℝ) * ∑ j ∈ Finset.Icc 1 (i - 1),
          K.rate (i - j) j * selectionFunctional K M g (unmerge n.1 (i - j) j))
        (fun i hi ↦ by
          have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
          exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j hj ↦
            mul_nonneg (K.nonneg (by have := (Finset.mem_Icc.mp hj).2; omega : 1 ≤ i - j)
              (Finset.mem_Icc.mp hj).1)
              (selectionFunctional_nonneg K M g _)))
        (Finset.mem_Icc.mpr ⟨(by omega : 2 ≤ i₀), hi₀M⟩)
      rw [selectionFunctional_succ]; rw [Finset.mul_sum] at hle_i
      exact mul_pos (by positivity) (lt_of_lt_of_le (lt_of_lt_of_le hterm_pos hle_j) hle_i)
    let C : ℝ := ((N : ℝ) / ((g + 1 : ℕ) : ℝ)) *
      meanEnsembleKernel K M (N + 1) * partitionFn K M (N + 1)
    have hZ_prev_pos : 0 < partitionFn K M (N + 1) := by rw [← hMg]; exact ih_Z
    have hK_pos : 0 < meanEnsembleKernel K M (N + 1) := meanEnsembleKernel_pos K (by omega) hNM
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hmaster : ∀ n : FeasibleDist M N,
        (multiplicity n.1 : ℝ) * selectionFunctional K M (g + 1) n.1 =
          C * ensembleProb K M N n := fun n ↦ by
      have hunord := ordered_unmerge_sum_eq_unordered hN hNM n
        (fun m a b ↦ K.rate a b * selectionFunctional K M g m) (fun m a b ↦ by rw [K.symm])
      have hm_ne : (multiplicity n.1 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multiplicity_pos n.1))
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hg1_ne : ((g + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hK_ne : meanEnsembleKernel K M (N + 1) ≠ 0 := ne_of_gt hK_pos
      have hR_eq := meanParentRate_eq_mul_meanEnsembleKernel K M (N + 1) (by omega)
      have hterm_eq : ∀ (n' : FeasibleDist M (N + 1)) (a b : ℕ),
          (if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1 then
            (n.1 (a + b) : ℝ) * (2 / (1 + if a = b then 1 else 0)) *
              (K.rate a b * selectionFunctional K M g n'.1)
          else 0) =
          (((g + 1 : ℕ) : ℝ) / (multiplicity n.1 : ℝ)) * C *
            (ensembleProb K M (N + 1) n' *
              ((if CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1 then
                  transitionRate K n'.1 a b else 0) / meanParentRate K M (N + 1))) :=
        fun n' a b ↦ by
        by_cases hc : CanMerge n'.1 a b ∧ mergeDist n'.1 a b = n.1
        · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc hnot),
            ite_eq_left_iff.mpr (fun hnot ↦ absurd hc hnot)]
          have hratio := multiplicity_merge_ratio n' hc.1; dsimp only at hratio; rw [hc.2] at hratio
          have hP' : thermoProb K M (N + 1) n' = ensembleProb K M (N + 1) n' := by
            have h0 := ih_P ⟨n'.1, n'.2.1, by rw [hMg]; exact n'.2.2.1, n'.2.2.2⟩
            unfold thermoProb at h0 ⊢; rw [ensembleProb_def] at h0 ⊢
            simp only [hMg, show M - (N + 1) = g by omega, show N + 1 ≤ M from hNM] at h0 ⊢
            exact h0
          have hm'_ne : (multiplicity n'.1 : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multiplicity_pos n'.1))
          have hW_from_P : selectionFunctional K M g n'.1 =
              ensembleProb K M (N + 1) n' * partitionFn K M (N + 1) / (multiplicity n'.1 : ℝ) := by
            unfold thermoProb at hP'; rw [show M - (N + 1) = g by omega] at hP'
            rw [div_eq_iff (ne_of_gt hZ_prev_pos)] at hP'; rw [eq_div_iff hm'_ne]; linarith
          have hD_ne : (n'.1 a : ℝ) * ((n'.1 b : ℝ) - if a = b then 1 else 0) ≠ 0 := by
            have hc1 := hc.1; rw [canMerge_iff] at hc1
            rcases hc1 with ⟨_, _, hab⟩; rcases eq_or_ne a b with rfl | hne
            · simp only [↓reduceIte] at hab ⊢
              have ha2 : (2 : ℝ) ≤ (n'.1 a : ℝ) := by exact_mod_cast hab
              nlinarith
            · simp only [hne, ↓reduceIte, sub_zero] at hab ⊢
              have ha1 : (1 : ℝ) ≤ (n'.1 a : ℝ) := by exact_mod_cast hab.1
              have hb1 : (1 : ℝ) ≤ (n'.1 b : ℝ) := by exact_mod_cast hab.2
              nlinarith
          have h1d_ne : (1 + if a = b then (1 : ℝ) else 0) ≠ 0 := by split_ifs <;> norm_num
          have hratio_mul : (multiplicity n'.1 : ℝ) *
              ((n'.1 a : ℝ) * ((n'.1 b : ℝ) - if a = b then 1 else 0)) =
              ((N + 1 : ℝ) * (n.1 (a + b) : ℝ)) * (multiplicity n.1 : ℝ) :=
            (div_eq_div_iff hm_ne hD_ne).mp hratio
          rw [hW_from_P, transitionRate_def, hR_eq]; dsimp only [C]
          have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hN1m1 : ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by push_cast; ring
          rw [hN1m1]; push_cast at hratio_mul ⊢
          have hN1R : (N : ℝ) + 1 ≠ 0 := by positivity
          have hg1R : (g : ℝ) + 1 ≠ 0 := by positivity
          calc (n.1 (a + b) : ℝ) * (2 / (1 + if a = b then 1 else 0)) *
                (K.rate a b * (ensembleProb K M (N + 1) n' * partitionFn K M (N + 1) /
                  (multiplicity n'.1 : ℝ)))
              = (2 * K.rate a b * ensembleProb K M (N + 1) n' * partitionFn K M (N + 1) *
                  (((N : ℝ) + 1) * (n.1 (a + b) : ℝ) * (multiplicity n.1 : ℝ))) /
                ((1 + if a = b then 1 else 0) * (multiplicity n'.1 : ℝ) * ((N : ℝ) + 1) *
                  (multiplicity n.1 : ℝ)) := by field_simp
            _ = (2 * K.rate a b * ensembleProb K M (N + 1) n' * partitionFn K M (N + 1) *
                  ((multiplicity n'.1 : ℝ) *
                    ((n'.1 a : ℝ) * ((n'.1 b : ℝ) - if a = b then 1 else 0)))) /
                ((1 + if a = b then 1 else 0) * (multiplicity n'.1 : ℝ) * ((N : ℝ) + 1) *
                  (multiplicity n.1 : ℝ)) := by rw [← hratio_mul]
            _ = (((g : ℝ) + 1) / (multiplicity n.1 : ℝ)) *
                  (((N : ℝ) / ((g : ℝ) + 1)) * meanEnsembleKernel K M (N + 1) *
                    partitionFn K M (N + 1)) *
                  (ensembleProb K M (N + 1) n' *
                    (K.rate a b * ((n'.1 a : ℝ) * ((n'.1 b : ℝ) - if a = b then 1 else 0)) /
                      (1 + if a = b then 1 else 0) /
                      ((((N : ℝ) + 1) * (N : ℝ) / 2) * meanEnsembleKernel K M (N + 1)))) := by
                field_simp
        · rw [ite_eq_right_iff.mpr (fun hnot ↦ absurd hnot hc),
            ite_eq_right_iff.mpr (fun hnot ↦ absurd hnot hc)]; ring
      simp_rw [hterm_eq, ← Finset.mul_sum, ← Finset.sum_div] at hunord
      rw [selectionFunctional_succ, hunord, ensembleProb_step K hNM n]; push_cast; field_simp
    have hZ_eq : partitionFn K M N = C := by
      unfold partitionFn; simp_rw [hMN, hmaster]
      rw [← Finset.mul_sum, sum_ensembleProb_eq_one K hN (by omega), mul_one]
    refine ⟨hW_pos, ?_, fun n ↦ ?_, fun g' hg' ↦ ?_⟩
    · rw [hZ_eq]; exact hC_pos
    · unfold thermoProb; rw [hMN, hmaster n, hZ_eq]
      exact mul_div_cancel_left₀ _ (ne_of_gt hC_pos)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hlt | hg_eq
      · exact ih_rec g' hlt
      · subst hg_eq; rw [show M - (g' + 1) = N by omega, show M - g' = N + 1 by omega, hZ_eq]
        dsimp only [C]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hg1_ne : ((g' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hK_ne : meanEnsembleKernel K M (N + 1) ≠ 0 := ne_of_gt hK_pos
        have hZ1_ne : partitionFn K M (N + 1) ≠ 0 := ne_of_gt hZ_prev_pos
        field_simp

/-- Positivity of `selectionFunctional K M g n.1` for every feasible distribution `n` at
generation `g < M`. -/
theorem selectionFunctional_pos (K : AggKernel) {M g : ℕ} (hg : g < M)
    (n : FeasibleDist M (M - g)) : 0 < selectionFunctional K M g n.1 :=
  (thermo_induction K g hg).1 n

/-- Positivity of the microcanonical partition function `partitionFn K M N` for `1 ≤ N ≤ M`. -/
theorem partitionFn_pos (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    0 < partitionFn K M N := by
  have h := (thermo_induction K (M - N) (by omega : M - N < M)).2.1
  rwa [Nat.sub_sub_self hNM] at h

/-- Exact equivalence between the thermodynamic ensemble probability $P(\mathbf{n}) =
\mathbf{n}! W(\mathbf{n}) / \Omega_{M,N}$ and the master-equation probability. -/
theorem thermoProb_eq_ensembleProb (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (n : FeasibleDist M N) : thermoProb K M N n = ensembleProb K M N n := by
  have h := (thermo_induction K (M - N) (by omega : M - N < M)).2.2.1
  have hsub : M - (M - N) = N := Nat.sub_sub_self hNM
  revert n; rw [hsub] at h; exact h

/-- Unbiased probability $P^\circ(\mathbf{n}) = \mathbf{n}! / \binom{M - 1}{N - 1}$ for the
constant kernel. -/
theorem thermoProb_const_eq_unbiased {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (n : FeasibleDist M N) :
    thermoProb AggKernel.const M N n =
      (multiplicity n.1 : ℝ) / (unbiasedPartitionFn M N : ℝ) := by
  have hg : M - N < M := by omega
  have hsub : M - (M - N) = N := Nat.sub_sub_self hNM
  have hW : ∀ m : FeasibleDist M N, selectionFunctional AggKernel.const M (M - N) m.1 = 1 :=
    fun m ↦ selectionFunctional_const hg ⟨m.1, m.2.1, by rw [hsub]; exact m.2.2.1, m.2.2.2⟩
  rw [thermoProb_def, hW n, mul_one, partitionFn_def, Finset.sum_congr rfl fun m _ ↦ by
    rw [hW m, mul_one], ← Nat.cast_sum, sum_multiplicity_eq_unbiasedPartitionFn hN hNM]

/-- Selection-functional recursion ratio identity: for every feasible distribution
$\mathbf{n} \in \mathcal{E}_{M,N}$ (`1 ≤ N < M`),
$\sum_{i=2}^{M} \frac{n_i}{M - N} \sum_{j=1}^{i-1} \frac{W(\mathbf{n}')}{W(\mathbf{n})}
K_{i-j, j} = 1$. -/
theorem selectionFunctional_recursion_ratio (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N)
    (hNM : N < M) (n : FeasibleDist M N) :
    ∑ i ∈ Finset.Icc 2 M, ((n.1 i : ℝ) / ((M : ℝ) - (N : ℝ))) *
      ∑ j ∈ Finset.Icc 1 (i - 1),
        (selectionFunctional K M (M - N - 1) (unmerge n.1 (i - j) j) /
          selectionFunctional K M (M - N) n.1) * K.rate (i - j) j = 1 := by
  have hW_pos : 0 < selectionFunctional K M (M - N) n.1 :=
    selectionFunctional_pos K (by omega)
      ⟨n.1, n.2.1, by rw [Nat.sub_sub_self hNM.le]; exact n.2.2.1, n.2.2.2⟩
  have hW_ne : selectionFunctional K M (M - N) n.1 ≠ 0 := hW_pos.ne'
  have hsucc : selectionFunctional K M (M - N) n.1 =
      (1 / ((M : ℝ) - (N : ℝ))) * ∑ i ∈ Finset.Icc 2 M, (n.1 i : ℝ) *
        ∑ j ∈ Finset.Icc 1 (i - 1), K.rate (i - j) j *
          selectionFunctional K M (M - N - 1) (unmerge n.1 (i - j) j) := by
    have h1 := selectionFunctional_succ K M (M - N - 1) n.1
    have hcast : ((M - N - 1 : ℕ) : ℝ) + 1 = (M : ℝ) - (N : ℝ) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, show M - N - 1 + 1 = M - N by omega,
        Nat.cast_sub hNM.le]
    rw [show M - N - 1 + 1 = M - N by omega, hcast] at h1
    exact h1
  have hsum_eq : ∑ i ∈ Finset.Icc 2 M, ((n.1 i : ℝ) / ((M : ℝ) - (N : ℝ))) *
      ∑ j ∈ Finset.Icc 1 (i - 1),
        (selectionFunctional K M (M - N - 1) (unmerge n.1 (i - j) j) /
          selectionFunctional K M (M - N) n.1) * K.rate (i - j) j =
      ((1 / ((M : ℝ) - (N : ℝ))) * ∑ i ∈ Finset.Icc 2 M, (n.1 i : ℝ) *
        ∑ j ∈ Finset.Icc 1 (i - 1), K.rate (i - j) j *
          selectionFunctional K M (M - N - 1) (unmerge n.1 (i - j) j)) /
        selectionFunctional K M (M - N) n.1 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq, ← hsucc, div_self hW_ne]

/-- Partition function propagation recursion $\frac{\Omega_{M,N+1}}{\Omega_{M,N}} =
\frac{M - N}{N} \frac{1}{\langle K \rangle_{M,N+1}}$. -/
theorem partitionFn_propagation (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N + 1 ≤ M) :
    partitionFn K M (N + 1) / partitionFn K M N =
      (((M - N : ℕ) : ℝ) / (N : ℝ)) * (1 / meanEnsembleKernel K M (N + 1)) := by
  have h := (thermo_induction K (M - N) (by omega : M - N < M)).2.2.2
    (M - (N + 1)) (by omega : M - (N + 1) < M - N)
  have h1 : M - (M - (N + 1)) = N + 1 := by omega
  have h2 : M - (M - (N + 1) + 1) = N := by omega
  have h3 : M - (N + 1) + 1 = M - N := by omega
  rw [h1, h2, h3] at h; exact h

/-- Combined partition-function and selection-functional recursion (single-denominator form without
a duplicate $\langle K \rangle_{M,N+1}$ divisor): for every $\mathbf{n} \in \mathcal{E}_{M,N}$
(`1 ≤ N < M`),
$\frac{\Omega_{M,N+1}}{\Omega_{M,N}} =
\left(\frac{M - N}{N} \frac{1}{\langle K \rangle_{M,N+1}}\right)
\sum_{i=2}^{M} \frac{n_i}{M - N} \sum_{j=1}^{i-1} K_{i-j,j}
\frac{W(\mathbf{n}')}{W(\mathbf{n})}$. -/
theorem partitionFn_selection_ratio (K : AggKernel) {M N : ℕ} (hN : 1 ≤ N) (hNM : N < M)
    (n : FeasibleDist M N) :
    partitionFn K M (N + 1) / partitionFn K M N =
      (((M : ℝ) - (N : ℝ)) / (N : ℝ) * (1 / meanEnsembleKernel K M (N + 1))) *
        ∑ i ∈ Finset.Icc 2 M, ((n.1 i : ℝ) / ((M : ℝ) - (N : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (i - 1), K.rate (i - j) j *
            (selectionFunctional K M (M - N - 1) (unmerge n.1 (i - j) j) /
              selectionFunctional K M (M - N) n.1) := by
  have hW := selectionFunctional_recursion_ratio K hN hNM n
  have hW' : ∑ i ∈ Finset.Icc 2 M, ((n.1 i : ℝ) / ((M : ℝ) - (N : ℝ))) *
      ∑ j ∈ Finset.Icc 1 (i - 1), K.rate (i - j) j *
        (selectionFunctional K M (M - N - 1) (unmerge n.1 (i - j) j) /
          selectionFunctional K M (M - N) n.1) = 1 := by
    convert hW using 4 with i _ j _; ring
  rw [hW', mul_one, ← Nat.cast_sub hNM.le]
  exact partitionFn_propagation K hN (by omega)

/-- Closed-form product representation of the partition function in terms of the unbiased
partition function and the sequence of ensemble mean kernels:
$\Omega_{M,N} = \Omega^\circ_{M,N}
\prod_{\gamma = 0}^{M - N - 1} \langle K \rangle_{M, M - \gamma}$. -/
theorem partitionFn_eq_unbiased_mul_prod_meanKernel (K : AggKernel) {M N : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ M) :
    partitionFn K M N = (unbiasedPartitionFn M N : ℝ) *
      ∏ γ ∈ Finset.range (M - N), meanEnsembleKernel K M (M - γ) := by
  suffices hgen : ∀ g < M, partitionFn K M (M - g) = (unbiasedPartitionFn M (M - g) : ℝ) *
      ∏ γ ∈ Finset.range g, meanEnsembleKernel K M (M - γ) by
    have h := hgen (M - N) (by omega : M - N < M); rwa [Nat.sub_sub_self hNM] at h
  intro g hg; induction g with
  | zero =>
    have hunb : unbiasedPartitionFn M M = 1 := by
      rw [unbiasedPartitionFn_def]; exact Nat.choose_self _
    unfold partitionFn
    rw [Nat.sub_zero, ensembleFinset_self_eq_singleton M, Finset.sum_singleton, hunb]
    simp [monomerDist_val, multiplicity_single, selectionFunctional_zero]
  | succ g ih =>
    let N' := M - (g + 1); have hN' : 1 ≤ N' := by omega
    have hprop := partitionFn_propagation K hN' (by omega : N' + 1 ≤ M)
    rw [show N' + 1 = M - g by omega, show M - N' = g + 1 by omega] at hprop
    have hZ_ne : partitionFn K M N' ≠ 0 := ne_of_gt (partitionFn_pos K hN' (by omega))
    have hK_ne : meanEnsembleKernel K M (M - g) ≠ 0 :=
      ne_of_gt (meanEnsembleKernel_pos K (by omega) (by omega))
    have hN'_ne : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg1_ne : ((g + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hZ_ne] at hprop
    have hZ_step : partitionFn K M N' = ((N' : ℝ) / ((g + 1 : ℕ) : ℝ)) *
        meanEnsembleKernel K M (M - g) * partitionFn K M (M - g) := by
      have hmul : partitionFn K M (M - g) * ((N' : ℝ) * meanEnsembleKernel K M (M - g)) =
          ((g + 1 : ℕ) : ℝ) * partitionFn K M N' := by rw [hprop]; field_simp
      calc partitionFn K M N'
          = (partitionFn K M (M - g) * ((N' : ℝ) * meanEnsembleKernel K M (M - g))) /
              ((g + 1 : ℕ) : ℝ) := by rw [hmul]; field_simp
        _ = ((N' : ℝ) / ((g + 1 : ℕ) : ℝ)) * meanEnsembleKernel K M (M - g) *
              partitionFn K M (M - g) := by field_simp
    have hchoose : (unbiasedPartitionFn M (M - g) : ℝ) * (N' : ℝ) =
        (unbiasedPartitionFn M N' : ℝ) * ((g + 1 : ℕ) : ℝ) := by
      rw [unbiasedPartitionFn_def, unbiasedPartitionFn_def]
      have hc := Nat.choose_succ_right_eq (M - 1) (N' - 1)
      have h1 : (N' - 1) + 1 = M - g - 1 := by omega
      have h2 : M - 1 - (N' - 1) = g + 1 := by omega
      rw [h1, h2] at hc
      have hnat : (M - 1).choose (M - g - 1) * N' = (M - 1).choose (N' - 1) * (g + 1) := by
        rwa [show M - g - 1 = N' by omega] at hc
      exact_mod_cast hnat
    change partitionFn K M N' = (unbiasedPartitionFn M N' : ℝ) *
      ∏ γ ∈ Finset.range (g + 1), meanEnsembleKernel K M (M - γ)
    rw [hZ_step, ih (by omega), Finset.prod_range_succ]
    calc ((N' : ℝ) / ((g + 1 : ℕ) : ℝ)) * meanEnsembleKernel K M (M - g) *
          ((unbiasedPartitionFn M (M - g) : ℝ) *
            ∏ γ ∈ Finset.range g, meanEnsembleKernel K M (M - γ))
        = (((unbiasedPartitionFn M (M - g) : ℝ) * (N' : ℝ)) / ((g + 1 : ℕ) : ℝ)) *
            ((∏ γ ∈ Finset.range g, meanEnsembleKernel K M (M - γ)) *
              meanEnsembleKernel K M (M - g)) := by ring
      _ = (unbiasedPartitionFn M N' : ℝ) *
            ((∏ γ ∈ Finset.range g, meanEnsembleKernel K M (M - γ)) *
              meanEnsembleKernel K M (M - g)) := by rw [hchoose]; field_simp

end

end Papers.arxiv_2009_07017
