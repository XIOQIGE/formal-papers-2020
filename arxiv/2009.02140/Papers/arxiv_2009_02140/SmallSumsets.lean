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

public import PaperLib.Combinatorics.Additive.Khovanskii
public import Papers.arxiv_2009_02140.TruncatedCones

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $(d + 2)$-Element Sumset Formula and Khovanskii's Theorem

This module exports Khovanskii's polynomial sumset growth theorem in $\mathbb{Z}^d$, proves the
inclusion-exclusion cancellation and exact piecewise binomial cardinality formula for arbitrary
(not necessarily simplicial) $(d + 2)$-element lattice-generating subsets of $\mathbb{Z}^d$,
identifies the phase-transition threshold $H = \mathrm{vol}(\Delta_A) \cdot d!$ via Khovanskii's
leading-coefficient theorem, and establishes unique sumset representation below the threshold and
the general generating-series identity $(1 - X)^{d + 2} \mathcal{C}_A(X) = 1 - X^D$ from the
Introduction and Section 6 of Michael J. Curran and Leo Goldmakher, *Khovanskii's Theorem and
Effective Results on Sumset Structure* (`arXiv:2009.02140`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.khovanskii_theorem`,
  `Papers.arxiv_2009_02140.khovanskii_theorem_degree`: Khovanskii's polynomial growth, degree,
  and leading-coefficient volume theorem for finite subsets of $\mathbb{Z}^d$.
- `Papers.arxiv_2009_02140.phaseTransitionH_eq_normalizedVolumeNat`,
  `Papers.arxiv_2009_02140.cast_phaseTransitionH_eq_volume_mul_factorial`: exact identification
  $H = \mathrm{vol}(\Delta_A) \cdot d!$ for $(d + 2)$-element lattice-generating subsets.
- `Papers.arxiv_2009_02140.card_nsmul_of_card_eq_add_two_all`,
  `Papers.arxiv_2009_02140.card_nsmul_of_card_eq_add_two_lt_general`,
  `Papers.arxiv_2009_02140.card_nsmul_of_card_eq_add_two_ge_general`,
  `Papers.arxiv_2009_02140.dplus2_sumset_cardinality`,
  `Papers.arxiv_2009_02140.khovanskiiPoly_eq_of_card_eq_add_two`,
  `Papers.arxiv_2009_02140.existsUnique_sum_rep_of_card_eq_add_two_lt`,
  `Papers.arxiv_2009_02140.one_sub_X_pow_mul_cardGenSeries_card_eq_add_two_general`: exact
  piecewise binomial cardinality, Khovanskii polynomial, unique representation below the
  threshold, and generating-series formulas for general $(d + 2)$-element lattice-generating
  subsets without any simplex hypothesis.

## Source correspondence

- Theorem 1.1: `khovanskii_theorem`, `khovanskii_theorem_degree`.
- Section 6, Eqs. (21)–(23): `residueQuotients`, `nsmul_insert_eq_biUnion_mod_quotientOrder`,
  `pairwiseDisjoint_biUnion_mod_quotientOrder`, `card_biUnion_shiftedTruncatedCone_inclusion`,
  `card_inf'_shiftedTruncatedCone_add_mul`, `sum_powerset_min_max_Icc_eq_zero`,
  `card_nsmul_insert_eq_sum_sub_sum`, `card_nsmul_insert_eq_choose_of_lt_phaseTransitionH`,
  `card_nsmul_insert_eq_choose_sub_choose`, `cast_phaseTransitionH_eq_volume_mul_factorial`,
  `phaseTransitionH_eq_normalizedVolumeNat`.
- Theorem 1.2 and following Remark (general proof in Section 6):
  `card_nsmul_of_card_eq_add_two_all`, `card_nsmul_of_card_eq_add_two_lt_general`,
  `card_nsmul_of_card_eq_add_two_ge_general`, `dplus2_sumset_cardinality`,
  `khovanskiiPoly_eq_of_card_eq_add_two`, `existsUnique_sum_rep_of_card_eq_add_two_lt`,
  `one_sub_X_pow_mul_cardGenSeries_card_eq_add_two_general`.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise Polynomial

/-! ### 1. Khovanskii's Sumset Polynomial Growth Theorem -/

/-- Khovanskii's polynomial sumset growth theorem: for any finite subset $A \subseteq \mathbb{Z}^d$,
there exists $p \in \mathbb{Q}[X]$ of degree at most $d$ such that $|hA| = p(h)$ for all
sufficiently large $h \in \mathbb{N}$; moreover, if $A - A$ generates $\mathbb{Z}^d$ additively,
then $\mathrm{natDegree}(p) = d$ and the leading coefficient of $p$ equals $\mathrm{vol}(\Delta_A)$.
-/
theorem khovanskii_theorem (d : ℕ) (A : Finset (Fin d → ℤ)) :
    ∃ p : ℚ[X], p.natDegree ≤ d ∧
      (∃ H : ℕ, ∀ h ≥ H, ((#(h • A) : ℕ) : ℚ) = p.eval (h : ℚ)) ∧
      (GeneratesIntLattice A →
        p.natDegree = d ∧
        (p.leadingCoeff : ℝ) =
          MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A)) := by
  refine ⟨A.khovanskiiPoly, ?_, Finset.exists_eventually_card_nsmul_eq_khovanskiiPoly A,
    fun hGen ↦ ⟨?_, ?_⟩⟩
  · simpa using Finset.khovanskiiPoly_natDegree_le_card A
  · simpa using Finset.khovanskiiPoly_natDegree_eq_card_of_closure_sub_eq_top
      (generatesIntLattice_iff.mp hGen)
  · simpa [convexHullA_def] using Finset.leadingCoeff_khovanskiiPoly_eq_volume_of_closure_sub_eq_top
      (generatesIntLattice_iff.mp hGen)

/-- Exact `WithBot ℕ` polynomial degree of `A.khovanskiiPoly` when $A$ is nonempty and $A - A$
generates $\mathbb{Z}^d$. -/
theorem khovanskii_theorem_degree {d : ℕ} {A : Finset (Fin d → ℤ)} (hA : A.Nonempty)
    (hGen : GeneratesIntLattice A) :
    (A.khovanskiiPoly).degree = d := by
  simpa using Finset.khovanskiiPoly_degree_eq_card hA (generatesIntLattice_iff.mp hGen)

/-! ### 2. Residue-Class Partition, Inclusion-Exclusion, and Interval Cancellation -/

/-- The initial interval $[\lfloor (h - j) / N \rfloor] = \{0, \dots, (h - j) / N\}$ of quotient
indices for $j \le h$, and $\varnothing$ for $j > h$. -/
def residueQuotients (N j h : ℕ) : Finset ℕ :=
  if h < j then ∅ else Finset.range ((h - j) / N + 1)

/-- Definitional characterization of `residueQuotients`. -/
theorem residueQuotients_def (N j h : ℕ) :
    residueQuotients N j h = if h < j then ∅ else Finset.range ((h - j) / N + 1) := by rfl

/-- When $0 < N$, $a \in \mathrm{residueQuotients}\, N\, j\, h$ iff $j + a N \le h$. -/
@[simp] theorem mem_residueQuotients {N j h a : ℕ} (hN : 0 < N) :
    a ∈ residueQuotients N j h ↔ j + a * N ≤ h := by
  rw [residueQuotients_def]
  split_ifs with hlt
  · simp only [Finset.notMem_empty, false_iff]; omega
  · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hN]; omega

/-- Partition of $hA$ across residue classes modulo $N = \mathrm{quotientOrder}\, \bm{v}_0\, B$:
$hA = \bigcup_{j = 0}^{N - 1} \bigcup_{a} A_{j + aN, h}$. -/
theorem nsmul_insert_eq_biUnion_mod_quotientOrder {d : ℕ} (v₀ : Fin d → ℤ)
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (h : ℕ) :
    h • (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ)) =
      (Finset.range (quotientOrder v₀ B)).biUnion fun j ↦
        (residueQuotients (quotientOrder v₀ B) j h).biUnion fun a ↦
          shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h := by
  set N := quotientOrder v₀ B
  have hN : 0 < N := quotientOrder_pos v₀ hB
  rw [nsmul_insert_zero_insert_eq_biUnion_shiftedTruncatedCone]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_residueQuotients hN]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hxk⟩
    have hdiv : k % N + k / N * N = k := by rw [mul_comm]; exact Nat.mod_add_div k N
    exact ⟨k % N, Nat.mod_lt k hN, k / N, by omega, hdiv.symm ▸ hxk⟩
  · rintro ⟨j, _, a, hja, hxk⟩
    exact ⟨j + a * N, by omega, hxk⟩

/-- Pairwise disjointness of the residue-class unions $\bigcup_a A_{j + aN, h}$ for
$0 \le j < N$. -/
theorem pairwiseDisjoint_biUnion_mod_quotientOrder {d : ℕ} (v₀ : Fin d → ℤ)
    (B : Fin d → Fin d → ℤ) (h : ℕ) :
    Set.PairwiseDisjoint ↑(Finset.range (quotientOrder v₀ B)) fun j ↦
      (residueQuotients (quotientOrder v₀ B) j h).biUnion fun a ↦
        shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h := by
  set N := quotientOrder v₀ B
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
  intro a₂ _ a₁ _
  by_contra hnd
  have hmod : (j₁ + a₁ * N) % N = (j₂ + a₂ * N) % N :=
    modEq_quotientOrder_of_not_disjoint_shiftedTruncatedCone hnd
  have hm1 : (j₁ + a₁ * N) % N = j₁ := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁]
  have hm2 : (j₂ + a₂ * N) % N = j₂ := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₂]
  exact hne (hm1.symm.trans (hmod.trans hm2))

/-- Inclusion-exclusion expansion for a single residue class modulo $N$. -/
theorem card_biUnion_shiftedTruncatedCone_inclusion {d : ℕ} (v₀ : Fin d → ℤ)
    (B : Fin d → Fin d → ℤ) (j h : ℕ) :
    ((#((residueQuotients (quotientOrder v₀ B) j h).biUnion fun a ↦
        shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h) : ℕ) : ℤ) =
      ∑ I ∈ ((residueQuotients (quotientOrder v₀ B) j h).powerset.filter Finset.Nonempty).attach,
        (-1 : ℤ) ^ (#I.1 + 1) *
          ((#(I.1.inf' (Finset.mem_filter.mp I.2).2 fun a ↦
            shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h) : ℕ) : ℤ) :=
  Finset.inclusion_exclusion_card_biUnion (residueQuotients (quotientOrder v₀ B) j h)
    (fun a ↦ shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h)

/-- Multi-intersection cardinality formula inside a single residue class: for any nonempty finite
set $I \subseteq \mathbb{N}$ with $m = \min I$ and $M = \max I$,
$|\bigcap_{a \in I} A_{j + aN, h}| = |C_{h - (j + mN) - (M - m)H}|$. -/
theorem card_inf'_shiftedTruncatedCone_add_mul {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)))
    {I : Finset ℕ} (hI : I.Nonempty) (j h : ℕ) :
    #(I.inf' hI fun a ↦ shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h) =
      #(truncatedCone B ((h : ℤ) - ((j + I.min' hI * quotientOrder v₀ B : ℕ) : ℤ) -
        ((I.max' hI - I.min' hI : ℕ) : ℤ) * (phaseTransitionH v₀ B : ℤ))) := by
  set N := quotientOrder v₀ B
  have hN : 0 < N := quotientOrder_pos v₀ hB
  let f : ℕ → ℕ := fun a ↦ j + a * N
  have hf_mono : StrictMono f := fun a₁ a₂ hlt ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
    hlt hN) j
  let J : Finset ℕ := I.image f
  have hJ : J.Nonempty := hI.image f
  have hinf_eq : (I.inf' hI fun a ↦ shiftedTruncatedCone v₀ B (f a) h) =
      J.inf' hJ (fun k ↦ shiftedTruncatedCone v₀ B k h) := by
    ext x; simp [J, Finset.mem_inf']
  have hmod : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≡ k₂ [MOD N] := by
    intro k₁ hk₁ k₂ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨a₂, _, rfl⟩
    simp [f, Nat.ModEq, Nat.add_mul_mod_self_right]
  have hminJ : J.min' hJ = f (I.min' hI) := le_antisymm
    (Finset.min'_le J _ (Finset.mem_image_of_mem f (Finset.min'_mem I hI)))
    (Finset.le_min' J hJ _ fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
      exact hf_mono.monotone (Finset.min'_le I a ha))
  have hmaxJ : J.max' hJ = f (I.max' hI) := le_antisymm
    (Finset.max'_le J hJ _ fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
      exact hf_mono.monotone (Finset.le_max' I a ha))
    (Finset.le_max' J _ (Finset.mem_image_of_mem f (Finset.max'_mem I hI)))
  have hmM : I.min' hI ≤ I.max' hI := Finset.min'_le I _ (Finset.max'_mem I hI)
  have hfM : f (I.max' hI) = f (I.min' hI) + (I.max' hI - I.min' hI) * N := by
    dsimp only [f]
    calc j + I.max' hI * N = j + (I.min' hI + (I.max' hI - I.min' hI)) * N := by
          rw [Nat.add_sub_cancel' hmM]
      _ = (j + I.min' hI * N) + (I.max' hI - I.min' hI) * N := by rw [add_mul, add_assoc]
  rw [hinf_eq, inf'_shiftedTruncatedCone_eq_inter_min'_max' hB hJ hmod h, hminJ, hmaxJ, hfM,
    shiftedTruncatedCone_inter_add_mul hB, Finset.vadd_finset_def]
  exact Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h

/-- Alternating binomial cancellation for subsets $I \subseteq \{m, \dots, M\}$ fixing endpoints
$m, M$ with $M \ge m + 2$: $\sum_{m, M \in I \subseteq [m, M]} (-1)^{|I| + 1} = 0$. -/
theorem sum_powerset_min_max_Icc_eq_zero {m M : ℕ} (hmM : m + 2 ≤ M) :
    (∑ I ∈ (Finset.Icc m M).powerset.filter (fun I ↦ m ∈ I ∧ M ∈ I),
      (-1 : ℤ) ^ (#I + 1)) = 0 := by
  let mid : Finset ℕ := Finset.Ioo m M
  have hmid_ne : mid.Nonempty := ⟨m + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
  let ins : Finset ℕ → Finset ℕ := fun J ↦ insert m (insert M J)
  have hbij : (Finset.Icc m M).powerset.filter (fun I ↦ m ∈ I ∧ M ∈ I) =
      mid.powerset.image ins := by
    ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hsub, hmI, hMI⟩
      refine ⟨(I.erase M).erase m, fun x hx ↦ ?_, ?_⟩
      · obtain ⟨hxm, hxIM⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxM, hxI⟩ := Finset.mem_erase.mp hxIM
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hsub hxI)
        exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · simp only [ins]
        rw [Finset.insert_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨by omega, hmI⟩),
          Finset.insert_erase hMI]
    · rintro ⟨J, hJ, rfl⟩
      refine ⟨fun x hx ↦ ?_, by simp [ins], by simp [ins]⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · rcases Finset.mem_insert.mp hx' with rfl | hxJ
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp (hJ hxJ)
          exact Finset.mem_Icc.mpr ⟨h1.le, h2.le⟩
  have hinj : Set.InjOn ins ↑mid.powerset := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hJ₁ hJ₂
    ext x; have hx := Finset.ext_iff.mp heq x
    by_cases hxm : x = m
    · subst hxm
      exact iff_of_false (fun h ↦ (Finset.mem_Ioo.mp (hJ₁ h)).1.ne rfl)
        (fun h ↦ (Finset.mem_Ioo.mp (hJ₂ h)).1.ne rfl)
    · by_cases hxM : x = M
      · subst hxM
        exact iff_of_false (fun h ↦ (Finset.mem_Ioo.mp (hJ₁ h)).2.ne rfl)
          (fun h ↦ (Finset.mem_Ioo.mp (hJ₂ h)).2.ne rfl)
      · simpa [ins, hxm, hxM] using hx
  rw [hbij, Finset.sum_image hinj]
  have hrew : (∑ J ∈ mid.powerset, (-1 : ℤ) ^ (#(ins J) + 1)) =
      -(∑ J ∈ mid.powerset, (-1 : ℤ) ^ #J) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [Finset.mem_powerset] at hJ
    have hmJ : m ∉ J := fun h ↦ (Finset.mem_Ioo.mp (hJ h)).1.ne rfl
    have hMJ : M ∉ J := fun h ↦ (Finset.mem_Ioo.mp (hJ h)).2.ne rfl
    have hm_ins : m ∉ insert M J := by simp [show m ≠ M by omega, hmJ]
    simp only [ins, Finset.card_insert_of_notMem hm_ins, Finset.card_insert_of_notMem hMJ]
    rw [show #J + 1 + 1 + 1 = #J + 3 by omega, pow_add]; ring
  rw [hrew, Finset.sum_powerset_neg_one_pow_card]
  simp [hmid_ne.ne_empty]

/-- Telescoping cancellation for alternating sums depending only on `min'` and `max'` over
`Finset.range L` in any additive commutative group $G$: all subsets except singletons and
consecutive pairs cancel. -/
theorem alternating_sum_min'_max'_range {G : Type*} [AddCommGroup G] (L : ℕ) (F : ℕ → ℕ → G) :
    (∑ I ∈ ((Finset.range L).powerset.filter Finset.Nonempty).attach,
      (-1 : ℤ) ^ (#I.1 + 1) •
        F (I.1.min' (Finset.mem_filter.mp I.2).2)
          (I.1.max' (Finset.mem_filter.mp I.2).2)) =
      (∑ a ∈ Finset.range L, F a a) - ∑ a ∈ Finset.range (L - 1), F a (a + 1) := by
  let g : (ℕ → ℕ → G) → Finset ℕ → G := fun F' I ↦
    if h : I.Nonempty then (-1 : ℤ) ^ (#I + 1) • F' (I.min' h) (I.max' h) else 0
  have hrew_attach : ∀ n (F' : ℕ → ℕ → G),
      (∑ I ∈ ((Finset.range n).powerset.filter Finset.Nonempty).attach,
        (-1 : ℤ) ^ (#I.1 + 1) •
          F' (I.1.min' (Finset.mem_filter.mp I.2).2)
            (I.1.max' (Finset.mem_filter.mp I.2).2)) =
        ∑ I ∈ (Finset.range n).powerset.filter Finset.Nonempty, g F' I := fun n F' ↦ by
    rw [← Finset.sum_attach _ (g F')]
    exact Finset.sum_congr rfl fun I _ ↦ by
      simp only [g, (Finset.mem_filter.mp I.2).2, ↓reduceDIte]
  induction L generalizing F with
  | zero =>
    rw [hrew_attach]
    have hemp : ((Finset.range 0).powerset.filter Finset.Nonempty) = ∅ := by decide
    rw [hemp]; simp
  | succ L ih =>
    rcases L with _ | L
    · rw [hrew_attach]
      have huniv : ((Finset.range 1).powerset.filter Finset.Nonempty) = {{0}} := by decide
      rw [huniv]; simp [g]
    · rw [hrew_attach]
      let M := L + 1
      let P := (Finset.range (M + 1)).powerset.filter Finset.Nonempty
      let P₀ := (Finset.range M).powerset.filter Finset.Nonempty
      let P₁ := P₀.image (insert M)
      have hdisj01 : Disjoint P₀ P₁ := by
        rw [Finset.disjoint_left]; intro I hI₀ hI₁
        rcases Finset.mem_image.mp hI₁ with ⟨J, _, rfl⟩
        exact lt_irrefl M (Finset.mem_range.mp
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hI₀).1 (Finset.mem_insert_self M J)))
      have hM_not_P₀ : {M} ∉ P₀ := fun h ↦ lt_irrefl M (Finset.mem_range.mp
        (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1 (Finset.mem_singleton_self M)))
      have hM_not_P₁ : {M} ∉ P₁ := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨J, hJ, heq⟩
        obtain ⟨x, hxJ⟩ := (Finset.mem_filter.mp hJ).2
        have hxM : x = M := Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem hxJ)
        have hlt := Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 hxJ)
        omega
      have hP_eq : P = insert {M} (P₀ ∪ P₁) := by
        ext I; simp only [P, P₀, P₁, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Finset.mem_powerset, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨hsub, hne⟩
          by_cases hMI : M ∈ I
          · by_cases hsing : I = {M}
            · exact Or.inl hsing
            · right; right
              refine ⟨I.erase M, ⟨fun x hx ↦ ?_, ?_⟩, Finset.insert_erase hMI⟩
              · obtain ⟨hxM, hxI⟩ := Finset.mem_erase.mp hx
                have hlt := Finset.mem_range.mp (hsub hxI)
                exact Finset.mem_range.mpr (by omega)
              · by_contra hemp'
                rw [Finset.not_nonempty_iff_eq_empty] at hemp'
                exact hsing (Finset.ext fun z ↦ ⟨fun hz ↦ Finset.mem_singleton.mpr <| by
                  by_contra hzM
                  exact Finset.notMem_empty z (hemp' ▸ Finset.mem_erase.mpr ⟨hzM, hz⟩),
                  fun hz ↦ Finset.mem_singleton.mp hz ▸ hMI⟩)
          · right; left
            refine ⟨fun x hx ↦ ?_, hne⟩
            have hlt := Finset.mem_range.mp (hsub hx)
            have hxM : x ≠ M := fun h ↦ hMI (h ▸ hx)
            exact Finset.mem_range.mpr (by omega)
        · rintro (rfl | ⟨hsub, hne⟩ | ⟨J, ⟨hsub, hne⟩, rfl⟩)
          · exact ⟨fun x hx ↦ Finset.mem_range.mpr (by rw [Finset.mem_singleton.mp hx]; omega),
              ⟨M, Finset.mem_singleton_self M⟩⟩
          · exact ⟨fun x hx ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_lt (Finset.mem_range.mp (hsub hx))), hne⟩
          · refine ⟨fun x hx ↦ ?_, Finset.insert_nonempty M J⟩
            rcases Finset.mem_insert.mp hx with rfl | hxJ
            · exact Finset.mem_range.mpr (by omega)
            · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hsub hxJ)))
      change ∑ I ∈ P, g F I = _
      rw [hP_eq, Finset.sum_insert (Finset.notMem_union.mpr ⟨hM_not_P₀, hM_not_P₁⟩),
        Finset.sum_union hdisj01]
      have hgM : g F {M} = F M M := by simp [g]
      have hsum0 : ∑ I ∈ P₀, g F I =
          (∑ a ∈ Finset.range M, F a a) - ∑ a ∈ Finset.range L, F a (a + 1) := by
        rw [← hrew_attach M F, ih F]; rfl
      have hinj_ins : Set.InjOn (insert M) (P₀ : Set (Finset ℕ)) := by
        intro J₁ hJ₁ J₂ hJ₂ heq
        have hnot1 : M ∉ J₁ := fun h ↦ lt_irrefl M
          (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₁).1 h))
        have hnot2 : M ∉ J₂ := fun h ↦ lt_irrefl M
          (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₂).1 h))
        simpa [hnot1, hnot2] using congrArg (Finset.erase · M) heq
      have hsum1 : ∑ I ∈ P₁, g F I = -F L M := by
        rw [Finset.sum_image hinj_ins, ← Finset.sum_attach P₀ (fun J ↦ g F (insert M J))]
        have hcongr : ∑ J ∈ P₀.attach, g F (insert M J.1) =
            -(∑ J ∈ P₀.attach, (-1 : ℤ) ^ (#J.1 + 1) •
              F (J.1.min' (Finset.mem_filter.mp J.2).2) M) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          obtain ⟨hsub, hne⟩ := Finset.mem_filter.mp J.2
          rw [Finset.mem_powerset] at hsub
          have hMJ : M ∉ J.1 := fun h ↦ lt_irrefl M (Finset.mem_range.mp (hsub h))
          have hne_ins : (insert M J.1).Nonempty := Finset.insert_nonempty M J.1
          have hmin : (insert M J.1).min' hne_ins = J.1.min' hne := le_antisymm
            (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem J.1 hne)))
            (Finset.le_min' _ _ _ fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hxJ
              · exact (Finset.mem_range.mp (hsub (Finset.min'_mem J.1 hne))).le
              · exact Finset.min'_le J.1 x hxJ)
          have hmax : (insert M J.1).max' hne_ins = M := le_antisymm
            (Finset.max'_le _ _ _ fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hxJ
              · exact le_rfl
              · exact (Finset.mem_range.mp (hsub hxJ)).le)
            (Finset.le_max' _ _ (Finset.mem_insert_self M J.1))
          simp only [g, hne_ins, ↓reduceDIte, Finset.card_insert_of_notMem hMJ, hmin, hmax]
          rw [show #J.1 + 1 + 1 = (#J.1 + 1) + 1 by omega, pow_succ, mul_neg, mul_one, neg_smul]
        rw [hcongr, ih (fun a _ ↦ F a M)]
        simp only [M, Nat.add_sub_cancel, Finset.sum_range_succ]; abel
      rw [hgM, hsum0, hsum1]
      simp only [M, Nat.add_sub_cancel, Finset.sum_range_succ]; abel

/-- Exact difference-of-cones cardinality formula for $hA$ when
$A = \{0, \bm{v}_0, \bm{v}_1, \dots, \bm{v}_d\}$: for every $h \in \mathbb{N}$,
$|hA| = \sum_{k=0}^h |C_{h - k}| - \sum_{k=0}^h |C_{h - k - H}|$. -/
theorem card_nsmul_insert_eq_sum_sub_sum {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (h : ℕ) :
    ((#(h • (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ))) : ℕ) : ℤ) =
      (∑ k ∈ Finset.range (h + 1), (#(truncatedCone B ((h : ℤ) - (k : ℤ))) : ℤ)) -
        ∑ k ∈ Finset.range (h + 1),
          (#(truncatedCone B ((h : ℤ) - (k : ℤ) - (phaseTransitionH v₀ B : ℤ))) : ℤ) := by
  set N := quotientOrder v₀ B
  set H := phaseTransitionH v₀ B
  have hN : 0 < N := quotientOrder_pos v₀ hB
  have hNH : N ≤ H := quotientOrder_le_phaseTransitionH v₀ hB
  rw [nsmul_insert_eq_biUnion_mod_quotientOrder v₀ hB h,
    Finset.card_biUnion (pairwiseDisjoint_biUnion_mod_quotientOrder v₀ B h), Nat.cast_sum]
  have hres : ∀ j ∈ Finset.range N,
      ((#((residueQuotients N j h).biUnion fun a ↦
        shiftedTruncatedCone v₀ B (j + a * N) h) : ℕ) : ℤ) =
        ∑ a ∈ residueQuotients N j h,
          ((#(truncatedCone B ((h : ℤ) - ((j + a * N : ℕ) : ℤ))) : ℤ) -
            (#(truncatedCone B ((h : ℤ) - ((j + a * N : ℕ) : ℤ) - (H : ℤ))) : ℤ)) := by
    intro j _
    by_cases hlt : h < j
    · have hQ : residueQuotients N j h = ∅ := by simp [residueQuotients_def, hlt]
      simp [hQ]
    · rw [card_biUnion_shiftedTruncatedCone_inclusion]
      let q := (h - j) / N
      let L : ℕ := q + 1
      have hQ : residueQuotients N j h = Finset.range L := by
        simp [residueQuotients_def, hlt, L, q]
      let F : ℕ → ℕ → ℤ := fun m M ↦
        (#(truncatedCone B ((h : ℤ) - ((j + m * N : ℕ) : ℤ) -
          ((M - m : ℕ) : ℤ) * (H : ℤ))) : ℤ)
      have hterm : (∑ I ∈ ((residueQuotients N j h).powerset.filter Finset.Nonempty).attach,
          (-1 : ℤ) ^ (#I.1 + 1) *
            ((#(I.1.inf' (Finset.mem_filter.mp I.2).2 fun a ↦
              shiftedTruncatedCone v₀ B (j + a * N) h) : ℕ) : ℤ)) =
          ∑ I ∈ ((Finset.range L).powerset.filter Finset.Nonempty).attach,
            (-1 : ℤ) ^ (#I.1 + 1) •
              F (I.1.min' (Finset.mem_filter.mp I.2).2)
                (I.1.max' (Finset.mem_filter.mp I.2).2) := by
        rw [hQ]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [card_inf'_shiftedTruncatedCone_add_mul hB (Finset.mem_filter.mp I.2).2 j h,
          zsmul_eq_mul, Int.cast_id]
      rw [hterm, alternating_sum_min'_max'_range L F, hQ]
      have htop_zero : F q (q + 1) = 0 := by
        dsimp only [F]
        have hdiv : h - j < N * (q + 1) := Nat.lt_mul_div_succ (h - j) hN
        have hdiv' : h - j < q * N + N := by rw [mul_comm, add_mul, one_mul] at hdiv; exact hdiv
        have hneg : (h : ℤ) - ((j + q * N : ℕ) : ℤ) - (((q + 1 - q : ℕ) : ℤ) * (H : ℤ)) < 0 := by
          rw [show q + 1 - q = 1 by omega, Nat.cast_one, one_mul]
          push_cast; omega
        rw [truncatedCone_of_neg B hneg]; simp
      have hL1 : L - 1 = q := Nat.add_sub_cancel q 1
      have hsum_snd : ∑ a ∈ Finset.range q, F a (a + 1) =
          ∑ a ∈ Finset.range L, F a (a + 1) := by
        dsimp only [L]
        rw [Finset.sum_range_succ, htop_zero, add_zero]
      rw [hL1, hsum_snd, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun a _ ↦ by simp [F]
      · exact Finset.sum_congr rfl fun a _ ↦ by simp [F]
  let term : ℕ → ℤ := fun k ↦
    (#(truncatedCone B ((h : ℤ) - (k : ℤ))) : ℤ) -
      (#(truncatedCone B ((h : ℤ) - (k : ℤ) - (H : ℤ))) : ℤ)
  let S : ℕ → Finset ℕ := fun j ↦ (residueQuotients N j h).image (fun a ↦ j + a * N)
  have hsum_img : ∀ j ∈ Finset.range N,
      ((#((residueQuotients N j h).biUnion fun a ↦
        shiftedTruncatedCone v₀ B (j + a * N) h) : ℕ) : ℤ) = ∑ k ∈ S j, term k := by
    intro j hj
    rw [hres j hj, Finset.sum_image]
    intro a₁ _ a₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel heq)
  have hdisj_S : Set.PairwiseDisjoint ↑(Finset.range N) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    change Disjoint (S j₁) (S j₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨a₂, _, heq⟩
    have hm1 : (j₁ + a₁ * N) % N = j₁ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁]
    have hm2 : (j₂ + a₂ * N) % N = j₂ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₂]
    exact hne (hm1.symm.trans ((congrArg (· % N) heq.symm).trans hm2))
  have hbiU_S : (Finset.range N).biUnion S = Finset.range (h + 1) := by
    ext k
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_residueQuotients hN]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, _, a, hja, rfl⟩; omega
    · intro hk
      have hdiv : k % N + k / N * N = k := by rw [mul_comm]; exact Nat.mod_add_div k N
      exact ⟨k % N, Nat.mod_lt k hN, k / N, by omega, hdiv⟩
  rw [Finset.sum_congr rfl hsum_img, ← Finset.sum_biUnion hdisj_S, hbiU_S, Finset.sum_sub_distrib]

/-! ### 3. Hockey-Stick Evaluation and Identification $H = \mathrm{vol}(\Delta_A) \cdot d!$ -/

private lemma sum_range_choose_add (d n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (r + d).choose d = (n + d + 1).choose (d + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + d = n + d + 1 by omega,
      add_comm ((n + d + 1).choose (d + 1)) ((n + d + 1).choose d),
      Nat.choose_succ_succ (n + d + 1) d]

private lemma sum_card_truncatedCone_range {d : ℕ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (#(truncatedCone B ((n : ℤ) - (k : ℤ))) : ℤ) =
      ((n + d + 1).choose (d + 1) : ℤ) := by
  have hrew : ∑ k ∈ Finset.range (n + 1), (#(truncatedCone B ((n : ℤ) - (k : ℤ))) : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (((n - k + d).choose d : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, card_truncatedCone_of_nonneg hB]
  rw [hrew, ← Nat.cast_sum]
  congr 1
  rw [← sum_range_choose_add d n, ← Finset.sum_range_reflect (fun r ↦ (r + d).choose d) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact congrArg (fun m : ℕ ↦ (m + d).choose d) (by omega)

/-- Exact binomial formula for `#(h • insert 0 (insert v₀ (Finset.univ.image B)))` for every
$h \in \mathbb{N}$: $|hA| = \binom{h + d + 1}{d + 1} - \binom{h + d + 1 - H}{d + 1}$. -/
theorem card_nsmul_insert_eq_choose_sub_choose {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (h : ℕ) :
    #(h • (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ))) =
      (h + d + 1).choose (d + 1) - (h + d + 1 - phaseTransitionH v₀ B).choose (d + 1) := by
  set H := phaseTransitionH v₀ B
  have hdiff := card_nsmul_insert_eq_sum_sub_sum v₀ hB h
  rw [sum_card_truncatedCone_range hB h] at hdiff
  by_cases hhH : h < H
  · have hzero : ∑ k ∈ Finset.range (h + 1),
        (#(truncatedCone B ((h : ℤ) - (k : ℤ) - (H : ℤ))) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [truncatedCone_of_neg B (by omega)]; simp
    rw [hzero, sub_zero] at hdiff
    have hch0 : (h + d + 1 - H).choose (d + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0, Nat.sub_zero]
    exact_mod_cast hdiff
  · have hHle : H ≤ h := not_lt.mp hhH
    have hsub_sum : ∑ k ∈ Finset.range (h + 1),
        (#(truncatedCone B ((h : ℤ) - (k : ℤ) - (H : ℤ))) : ℤ) =
        ∑ k ∈ Finset.range (h - H + 1),
          (#(truncatedCone B (((h - H : ℕ) : ℤ) - (k : ℤ))) : ℤ) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : h - H + 1 ≤ h + 1))]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (h : ℤ) - (k : ℤ) - (H : ℤ) = ((h - H : ℕ) : ℤ) - (k : ℤ) by omega]
      · intro k hk hnot
        rw [Finset.mem_range] at hk hnot
        rw [truncatedCone_of_neg B (by omega)]; simp
    rw [hsub_sum, sum_card_truncatedCone_range hB (h - H),
      show h - H + d + 1 = h + d + 1 - H by omega] at hdiff
    have hmono : (h + d + 1 - H).choose (d + 1) ≤ (h + d + 1).choose (d + 1) :=
      Nat.choose_le_choose (d + 1) (Nat.sub_le _ _)
    have hdiff' : ((#(h • (insert 0 (insert v₀ (Finset.univ.image B)) : Finset _)) : ℕ) : ℤ) =
        (((h + d + 1).choose (d + 1) - (h + d + 1 - H).choose (d + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hmono]; exact hdiff
    exact_mod_cast hdiff'

/-- Below the phase-transition threshold $H$, `#(h • insert 0 (insert v₀ (Finset.univ.image B)))`
equals $\binom{h + d + 1}{d + 1}$. -/
theorem card_nsmul_insert_eq_choose_of_lt_phaseTransitionH {d : ℕ} (v₀ : Fin d → ℤ)
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) {h : ℕ}
    (hh : h < phaseTransitionH v₀ B) :
    #(h • (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ))) =
      (h + d + 1).choose (d + 1) := by
  rw [card_nsmul_insert_eq_choose_sub_choose v₀ hB h,
    Nat.choose_eq_zero_of_lt (by omega : h + d + 1 - phaseTransitionH v₀ B < d + 1), Nat.sub_zero]

private lemma coeff_sub_preHilbertPoly_self (d H : ℕ) :
    (Polynomial.preHilbertPoly ℚ (d + 1) 0 -
      Polynomial.preHilbertPoly ℚ (d + 1) H).coeff d = (H : ℚ) * (d.factorial : ℚ)⁻¹ := by
  let L₂ := Polynomial.hilbertPoly_linearMap ℚ (d + 2)
  let L₁ := Polynomial.hilbertPoly_linearMap ℚ (d + 1)
  have h0 : Polynomial.preHilbertPoly ℚ (d + 1) 0 = L₂ 1 := by
    rw [← Polynomial.hilbertPoly_X_pow_succ (F := ℚ) (d + 1) 0, pow_zero]; rfl
  have hH : Polynomial.preHilbertPoly ℚ (d + 1) H = L₂ (Polynomial.X ^ H) := by
    rw [← Polynomial.hilbertPoly_X_pow_succ (F := ℚ) (d + 1) H]; rfl
  have hgeom : (1 - Polynomial.X ^ H : ℚ[X]) =
      (∑ m ∈ Finset.range H, Polynomial.X ^ m) * (1 - Polynomial.X) :=
    (geom_sum_mul_neg (Polynomial.X : ℚ[X]) H).symm
  have hlin : Polynomial.preHilbertPoly ℚ (d + 1) 0 - Polynomial.preHilbertPoly ℚ (d + 1) H =
      ∑ m ∈ Finset.range H, Polynomial.preHilbertPoly ℚ d m := by
    rw [h0, hH, ← map_sub, hgeom]
    change Polynomial.hilbertPoly
      ((∑ m ∈ Finset.range H, (Polynomial.X : ℚ[X]) ^ m) * (1 - Polynomial.X)) (d + 2) = _
    rw [Polynomial.hilbertPoly_mul_one_sub_succ]
    change L₁ (∑ m ∈ Finset.range H, Polynomial.X ^ m) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Polynomial.hilbertPoly_X_pow_succ d m
  rw [hlin]
  change Polynomial.lcoeff ℚ d (∑ m ∈ Finset.range H, Polynomial.preHilbertPoly ℚ d m) = _
  rw [map_sum]
  simp [Polynomial.coeff_preHilbertPoly_self]

/-- Khovanskii's leading-coefficient volume theorem identifies the phase-transition threshold
$H = \mathrm{vol}(\Delta_A) \cdot d!$ over $\mathbb{R}$ when
$A = \{0, \bm{v}_0, \bm{v}_1, \dots, \bm{v}_d\}$ generates $\mathbb{Z}^d$. -/
theorem cast_phaseTransitionH_eq_volume_mul_factorial {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)))
    (hGen : GeneratesIntLattice
      (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ))) :
    (phaseTransitionH v₀ B : ℝ) =
      MeasureTheory.Measure.real MeasureTheory.volume
        (convexHullA (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ))) *
          (d.factorial : ℝ) := by
  let A : Finset (Fin d → ℤ) := insert 0 (insert v₀ (Finset.univ.image B))
  set H := phaseTransitionH v₀ B
  let q : ℚ[X] :=
    Polynomial.preHilbertPoly ℚ (d + 1) 0 - Polynomial.preHilbertPoly ℚ (d + 1) H
  have hq_eq : q = A.khovanskiiPoly := by
    refine Finset.eq_khovanskiiPoly_of_eventually_eval ⟨H, fun h hh ↦ ?_⟩
    have hmono : (h + d + 1 - H).choose (d + 1) ≤ (h + d + 1).choose (d + 1) :=
      Nat.choose_le_choose (d + 1) (Nat.sub_le _ _)
    rw [card_nsmul_insert_eq_choose_sub_choose v₀ hB h, Nat.cast_sub hmono]
    simp only [q, Polynomial.eval_sub]
    rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (d + 1) (by omega : 0 ≤ h + (d + 1)),
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (d + 1) (by omega : H ≤ h + (d + 1)),
      Nat.sub_zero, ← add_assoc]
  have hvol : ((A.khovanskiiPoly).coeff d : ℝ) =
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) := by
    simpa [convexHullA_def] using
      Finset.coeff_card_khovanskiiPoly_eq_volume (generatesIntLattice_iff.mp hGen)
  have hcoeffQ : (q.coeff d : ℝ) = (H : ℝ) * ((d.factorial : ℝ))⁻¹ := by
    dsimp only [q]
    rw [coeff_sub_preHilbertPoly_self d H]
    push_cast; rfl
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [← hq_eq, hcoeffQ] at hvol
  calc (H : ℝ) = ((H : ℝ) * ((d.factorial : ℝ))⁻¹) * (d.factorial : ℝ) := by
        rw [mul_assoc, inv_mul_cancel₀ hfac_ne, mul_one]
    _ = MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) := by
        rw [hvol]

/-- Exact integer equality $H = \mathrm{normalizedVolumeNat}(A)$ when
$A = \{0, \bm{v}_0, \bm{v}_1, \dots, \bm{v}_d\}$ generates $\mathbb{Z}^d$. -/
theorem phaseTransitionH_eq_normalizedVolumeNat {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)))
    (hGen : GeneratesIntLattice
      (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ))) :
    phaseTransitionH v₀ B =
      normalizedVolumeNat (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ)) := by
  have hR := (cast_phaseTransitionH_eq_volume_mul_factorial hB hGen).trans
    (cast_normalizedVolumeNat
      (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ))).symm
  exact_mod_cast hR

/-! ### 4. General Theorem 1.2, Unique Representation, and Generating Series -/

/-- Unified exact cardinality formula for any $(d + 2)$-element subset $A \subseteq \mathbb{Z}^d$
whose difference set generates $\mathbb{Z}^d$: for every $h \in \mathbb{N}$,
$|hA| = \binom{h + d + 1}{d + 1} - \binom{h + d + 1 - \mathrm{normalizedVolumeNat}(A)}{d + 1}$. -/
theorem card_nsmul_of_card_eq_add_two_all {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) (h : ℕ) :
    #(h • A) = (h + d + 1).choose (d + 1) -
      (h + d + 1 - normalizedVolumeNat A).choose (d + 1) := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  let A' := translateFinset A a₀
  have hcard' : #A' = d + 2 := by simp [A', hcard]
  have h0' : (0 : Fin d → ℤ) ∈ A' := by
    simpa [A'] using sub_mem_translateFinset (v₀ := a₀) ha₀
  have hGen' : GeneratesIntLattice A' := (generatesIntLattice_translateFinset A a₀).mpr hGen
  have hspan' : AddSubgroup.closure (A' : Set (Fin d → ℤ)) = ⊤ :=
    (generatesIntLattice_iff_closure_eq_top_of_zero_mem h0').mp hGen'
  obtain ⟨v₀, B, _, hB, hA'_eq, _, _⟩ := exists_basis_decomp_of_card_eq_add_two hcard' h0' hspan'
  have hH : phaseTransitionH v₀ B = normalizedVolumeNat A := by
    rw [phaseTransitionH_eq_normalizedVolumeNat hB (hA'_eq ▸ hGen'), ← hA'_eq,
      normalizedVolumeNat_translateFinset]
  rw [← card_nsmul_translateFinset A a₀ h, show translateFinset A a₀ = A' from rfl, hA'_eq,
    card_nsmul_insert_eq_choose_sub_choose v₀ hB h, hH]

/-- For any $(d + 2)$-element subset $A \subseteq \mathbb{Z}^d$ with $A - A$ generating
$\mathbb{Z}^d$, $|hA| = \binom{h + d + 1}{d + 1}$ whenever $h < \mathrm{normalizedVolumeNat}(A)$. -/
theorem card_nsmul_of_card_eq_add_two_lt_normalizedVolumeNat {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) {h : ℕ}
    (hh : h < normalizedVolumeNat A) :
    #(h • A) = (h + d + 1).choose (d + 1) := by
  rw [card_nsmul_of_card_eq_add_two_all hcard hGen h,
    Nat.choose_eq_zero_of_lt (by omega : h + d + 1 - normalizedVolumeNat A < d + 1), Nat.sub_zero]

/-- Small-$h$ sumset cardinality formula: for any $(d + 2)$-element subset
$A \subseteq \mathbb{Z}^d$ whose difference set generates $\mathbb{Z}^d$ and any
$h < \mathrm{vol}(\Delta_A) \cdot d! - d - 1$, $|hA| = \binom{h + d + 1}{d + 1}$. -/
theorem card_nsmul_of_card_eq_add_two_lt_general {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) {h : ℕ}
    (hh : (h : ℝ) <
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) -
        (d : ℝ) - 1) :
    #(h • A) = (h + d + 1).choose (d + 1) := by
  have hlt : h < normalizedVolumeNat A := by
    have hR : (h : ℝ) < (normalizedVolumeNat A : ℝ) := by
      rw [cast_normalizedVolumeNat]; linarith
    exact_mod_cast hR
  exact card_nsmul_of_card_eq_add_two_lt_normalizedVolumeNat hcard hGen hlt

/-- Large-$h$ sumset cardinality formula: for any $(d + 2)$-element subset
$A \subseteq \mathbb{Z}^d$ whose difference set generates $\mathbb{Z}^d$ and any
$h \ge \mathrm{vol}(\Delta_A) \cdot d! - d - 1$,
$|hA| = \binom{h + d + 1}{d + 1} - \binom{h - \mathrm{vol}(\Delta_A) \cdot d! + d + 1}{d + 1}$. -/
theorem card_nsmul_of_card_eq_add_two_ge_general {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) {h : ℕ}
    (hh : MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) -
      (d : ℝ) - 1 ≤ (h : ℝ)) :
    normalizedVolumeNat A ≤ h + d + 1 ∧
      #(h • A) = (h + d + 1).choose (d + 1) -
        (h + d + 1 - normalizedVolumeNat A).choose (d + 1) := by
  have hle : normalizedVolumeNat A ≤ h + d + 1 := by
    have hR : (normalizedVolumeNat A : ℝ) ≤ ((h + d + 1 : ℕ) : ℝ) := by
      rw [cast_normalizedVolumeNat]; push_cast; linarith
    exact_mod_cast hR
  exact ⟨hle, card_nsmul_of_card_eq_add_two_all hcard hGen h⟩

/-- Complete explicit sumset cardinality formula across both dilation regimes for any
$(d + 2)$-element subset $A \subseteq \mathbb{Z}^d$ whose difference set generates $\mathbb{Z}^d$,
without any simplex assumption on $\Delta_A$. -/
theorem dplus2_sumset_cardinality {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) (h : ℕ) :
    ((h : ℝ) <
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) -
        (d : ℝ) - 1 →
      #(h • A) = (h + d + 1).choose (d + 1)) ∧
    (MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) -
      (d : ℝ) - 1 ≤ (h : ℝ) →
      normalizedVolumeNat A ≤ h + d + 1 ∧
        #(h • A) = (h + d + 1).choose (d + 1) -
          (h + d + 1 - normalizedVolumeNat A).choose (d + 1)) :=
  ⟨card_nsmul_of_card_eq_add_two_lt_general hcard hGen,
   card_nsmul_of_card_eq_add_two_ge_general hcard hGen⟩

/-- Explicit Khovanskii polynomial and exact phase-transition threshold
$\mathrm{vol}(\Delta_A) \cdot d! - d - 1$ for any $(d + 2)$-element lattice-generating subset
$A \subseteq \mathbb{Z}^d$. -/
theorem khovanskiiPoly_eq_of_card_eq_add_two {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) :
    A.khovanskiiPoly =
      Polynomial.preHilbertPoly ℚ (d + 1) 0 -
        Polynomial.preHilbertPoly ℚ (d + 1) (normalizedVolumeNat A) ∧
    ∀ h : ℕ,
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) -
        (d : ℝ) - 1 ≤ (h : ℝ) →
      ((#(h • A) : ℕ) : ℚ) = (A.khovanskiiPoly).eval (h : ℚ) := by
  set D := normalizedVolumeNat A
  let q : ℚ[X] := Polynomial.preHilbertPoly ℚ (d + 1) 0 - Polynomial.preHilbertPoly ℚ (d + 1) D
  have hq_eval : ∀ h : ℕ, D ≤ h + d + 1 → ((#(h • A) : ℕ) : ℚ) = q.eval (h : ℚ) := by
    intro h hle
    have hmono : (h + d + 1 - D).choose (d + 1) ≤ (h + d + 1).choose (d + 1) :=
      Nat.choose_le_choose (d + 1) (Nat.sub_le _ _)
    rw [card_nsmul_of_card_eq_add_two_all hcard hGen h, Nat.cast_sub hmono]
    simp only [q, Polynomial.eval_sub]
    rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (d + 1) (by omega : 0 ≤ h + (d + 1)),
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (d + 1) (by omega : D ≤ h + (d + 1)),
      Nat.sub_zero, ← add_assoc]
  have hq_eq : A.khovanskiiPoly = q :=
    (Finset.eq_khovanskiiPoly_of_eventually_eval ⟨D, fun h hh ↦ hq_eval h (by omega)⟩).symm
  refine ⟨hq_eq, fun h hh ↦ ?_⟩
  rw [hq_eq]
  exact hq_eval h (card_nsmul_of_card_eq_add_two_ge_general hcard hGen hh).1

private lemma image_evalW_weightSimplex {d k : ℕ} {A : Finset (Fin d → ℤ)} (e : Fin k ≃ A)
    (n : ℕ) :
    (Finset.weightSimplex k n).image (fun u ↦ ∑ i, u i • (e i).1) = n • A := by
  induction n with
  | zero =>
    ext z; simp only [zero_nsmul, Finset.mem_zero, Finset.mem_image, Finset.mem_weightSimplex]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      have hu0 : ∀ i, u i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hu.le)
      simp [hu0]
    · rintro rfl; exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    ext z; simp only [Finset.mem_image, Finset.mem_weightSimplex, Finset.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, u i ≠ 0)
      let v : Fin k → ℕ := Function.update u i₀ (u i₀ - 1)
      have hv_sum : ∑ i, v i = n := by
        have hadd : (∑ i, v i) + 1 = ∑ i, u i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ u (Finset.mem_univ i₀)]
          have heq : ∑ y ∈ Finset.univ.erase i₀, v y = ∑ y ∈ Finset.univ.erase i₀, u y :=
            Finset.sum_congr rfl fun y hy ↦ Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _
          rw [heq]; simp only [v, Function.update_self]; omega
        omega
      have hv_eval : (∑ i, v i • (e i).1) + (e i₀).1 = ∑ i, u i • (e i).1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ (fun i ↦ u i • (e i).1) (Finset.mem_univ i₀)]
        have heq : ∑ y ∈ Finset.univ.erase i₀, v y • (e y).1 =
            ∑ y ∈ Finset.univ.erase i₀, u y • (e y).1 :=
          Finset.sum_congr rfl fun y hy ↦ by
            dsimp only [v]
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
        rw [heq]; simp only [v, Function.update_self]
        calc (u i₀ - 1) • (e i₀).1 + (∑ y ∈ Finset.univ.erase i₀, u y • (e y).1) + (e i₀).1
            = ((u i₀ - 1) + 1) • (e i₀).1 + ∑ y ∈ Finset.univ.erase i₀, u y • (e y).1 := by
              rw [add_nsmul, one_nsmul]; abel
          _ = u i₀ • (e i₀).1 + ∑ y ∈ Finset.univ.erase i₀, u y • (e y).1 := by
              rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi₀)]
      exact ⟨_, ⟨v, hv_sum, rfl⟩, (e i₀).1, (e i₀).2, hv_eval⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, a, ha, rfl⟩
      let i₀ := e.symm ⟨a, ha⟩
      let u : Fin k → ℕ := v + Pi.single i₀ 1
      refine ⟨u, ?_, ?_⟩
      · simp only [u, Pi.add_apply, Finset.sum_add_distrib, hv]
        rw [Fintype.sum_eq_single i₀ (fun i hi ↦ Pi.single_eq_of_ne hi 1), Pi.single_eq_same]
      · simp only [u, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
        congr 1
        rw [Fintype.sum_eq_single i₀ (fun i hi ↦ by simp [Pi.single_eq_of_ne hi])]
        simp [i₀]

/-- For any $(d + 2)$-element lattice-generating subset $A \subseteq \mathbb{Z}^d$ and any
$h < \mathrm{normalizedVolumeNat}(A)$ (in particular whenever
$h < \mathrm{vol}(\Delta_A) \cdot d! - d - 1$), every element of $hA$ has a unique representation
as an $h$-fold nonnegative integer combination of elements of $A$. -/
theorem existsUnique_sum_rep_of_card_eq_add_two_lt {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) {h : ℕ}
    (hh : h < normalizedVolumeNat A) {x : Fin d → ℤ} (hx : x ∈ h • A) :
    ∃! c : A → ℕ, (∑ a : A, c a = h) ∧ ∑ a : A, c a • a.1 = x := by
  classical
  let e : Fin (d + 2) ≃ A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hcard)).symm
  let evalW : (Fin (d + 2) → ℕ) → (Fin d → ℤ) := fun u ↦ ∑ i, u i • (e i).1
  have himg : (Finset.weightSimplex (d + 2) h).image evalW = h • A :=
    image_evalW_weightSimplex e h
  have hcard_eq : #((Finset.weightSimplex (d + 2) h).image evalW) =
      #(Finset.weightSimplex (d + 2) h) := by
    rw [himg, card_nsmul_of_card_eq_add_two_lt_normalizedVolumeNat hcard hGen hh,
      Finset.card_weightSimplex (d + 1) h, show h + d + 1 = h + (d + 1) by omega]
  have hinj : Set.InjOn evalW (Finset.weightSimplex (d + 2) h) :=
    Finset.injOn_of_card_image_eq hcard_eq
  rw [← himg, Finset.mem_image] at hx
  rcases hx with ⟨u₀, hu₀, rfl⟩
  refine ⟨fun a ↦ u₀ (e.symm a), ⟨?_, ?_⟩, fun c ⟨hc_sum, hc_eval⟩ ↦ ?_⟩
  · rw [← e.sum_comp (fun a ↦ u₀ (e.symm a))]
    simpa using Finset.mem_weightSimplex.mp hu₀
  · rw [← e.sum_comp (fun a ↦ u₀ (e.symm a) • a.1)]
    simp [evalW]
  · have hcu_mem : (fun i ↦ c (e i)) ∈ Finset.weightSimplex (d + 2) h := by
      rw [Finset.mem_weightSimplex, e.sum_comp c]; exact hc_sum
    have hcu_eval : evalW (fun i ↦ c (e i)) = evalW u₀ := by
      change (∑ i, c (e i) • (e i).1) = evalW u₀
      rw [e.sum_comp (fun a : A ↦ c a • a.1), hc_eval]
    have heq := hinj hcu_mem hu₀ hcu_eval
    ext a
    simpa using congrFun heq (e.symm a)

/-- Exact generating-series formula $(1 - X)^{d + 2} \mathcal{C}_A(X) = 1 - X^D$ for arbitrary
(not necessarily simplicial) $(d + 2)$-element lattice-generating subsets
$A \subseteq \mathbb{Z}^d$, where $D = \mathrm{normalizedVolumeNat}(A) = \mathrm{vol}(\Delta_A)
\cdot d!$. -/
theorem one_sub_X_pow_mul_cardGenSeries_card_eq_add_two_general {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (hGen : GeneratesIntLattice A) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 2) * cardGenSeries A =
      1 - PowerSeries.X ^ normalizedVolumeNat A := by
  set D := normalizedVolumeNat A
  have hser : cardGenSeries A =
      (PowerSeries.invOneSubPow ℚ (d + 2)).val * (1 - PowerSeries.X ^ D) := by
    rw [mul_comm]
    ext h
    rw [coeff_cardGenSeries, card_nsmul_of_card_eq_add_two_all hcard hGen h, sub_mul, one_mul,
      map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk, show d + 1 + h = h + d + 1 by omega]
    split_ifs with hDh
    · rw [PowerSeries.coeff_mk, show d + 1 + (h - D) = h + d + 1 - D by omega]
      exact Nat.cast_sub (Nat.choose_le_choose (d + 1) (Nat.sub_le _ _))
    · rw [Nat.choose_eq_zero_of_lt (by omega : h + d + 1 - D < d + 1), Nat.sub_zero, sub_zero]
  rw [hser, ← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ (d + 2),
    Units.inv_val, one_mul]

end Papers.arxiv_2009_02140
