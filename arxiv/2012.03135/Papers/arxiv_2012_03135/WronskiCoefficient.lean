module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.KeyIdentity

/-!
# Section 2 Coefficient Factorization and Subset Sum Identity

This module formalizes the Section 2 operator expansion (2.5), the explicit product factorization
(2.7)--(2.9) of $A_I(x) H_{\lambda - \epsilon_I}(x + \epsilon_I \delta)$, and the subset-sum
vanishing identity (2.6) of Noumi and Sano (`arXiv:2012.03135`), reducing the
operator Wronski recurrence to Lemma 2.3 (`hirota_key_identity_subset_cleared`).

## Main declarations

* `Papers.arxiv_2012_03135.suppVec`: support $\{i \in \mathrm{Fin}\,n \mid \lambda_i > 0\}$ of a
  multi-index $\lambda : \mathrm{Fin}\,n \to \mathbb{N}$.
* `Papers.arxiv_2012_03135.ruijsenaarsOp_mul_higherRuijsenaarsOp_eq`: equation (2.5) expanding
  $D_r H_s$ ($r + s = l$) by total shift multi-index $\lambda$ ($|\lambda| = l$) and subsets
  $I \subseteq \mathrm{supp}(\lambda)$ of cardinality $r$.
* `Papers.arxiv_2012_03135.ruijsenaarsCoeff_mul_higherCoeff_shift`: equation (2.9) factoring
  $A_I(x) H_{\lambda - \epsilon_I}(x + \epsilon_I \delta)$ for $I \subseteq \mathrm{supp}(\lambda)$.
* `sum_subset_ruijsenaarsCoeff_mul_higherCoeff_eq_zero`: equation (2.6), vanishing of the
  $\mathrm{supp}(\lambda)$-subset alternating sum.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`):
* Lines 424--575 (Section 2, equations (2.5)--(2.13)): operator expansion of $D_r H_s$,
  explicit coefficient computation, and reduction of  to Lemma 2.3 via
  $z_i = x_i$, $w_i = x_i + \lambda_i \delta$, $a = \kappa - \delta$.

## Formalization Notes

* Lines 460, 465, 497: missing `\delta` in `H_{\lambda - \epsilon_I}(x + \epsilon_I)` (should be
  `x + \epsilon_I \delta`, matching line 449).
* Line 518 (equation (2.9)): subscript typo `[x_j - x_i + \lambda_i \delta]` (corrected to
  `[x_j - x_i + \lambda_j \delta]` on line 531).
* Line 559 (equation (2.12)): variable-count typo `(|\nu| + m - |I|)\delta` for
  $L = \{1, \ldots, n\}$ (should be `(|\nu| + n - |I|)\delta`).

## Domain assumptions

* In equation (1.7), the $i = j$ factor of the denominator of $H_\mu(x)$ is
  $[\delta]_{\mu_i} = \prod_{m=1}^{\mu_i} [m\delta]$, so generic validity requires
  `∀ m : ℕ, 1 ≤ m → m ≤ ∑ i, lam i → f ((m : ℂ) * δ) ≠ 0`.
-/

public section

namespace Papers.arxiv_2012_03135

open Filter Topology Finset RuijsenaarsMacdonald
open scoped BigOperators

/-! ### 1. Multi-index support and expansion of $D_r H_s$ (equation 2.5) -/

/-- Support $\{i \in \mathrm{Fin}\,n \mid \lambda_i > 0\}$ of a multi-index
$\lambda : \mathrm{Fin}\,n \to \mathbb{N}$ (Section 2, line 452). -/
def suppVec {n : ℕ} (lam : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < lam i

/-- Unapplied definitional expansion of `suppVec`. -/
theorem suppVec_def {n : ℕ} (lam : Fin n → ℕ) :
    suppVec lam = Finset.univ.filter fun i ↦ 0 < lam i := by
  rfl

@[simp, grind =]
theorem mem_suppVec_iff {n : ℕ} {lam : Fin n → ℕ} {i : Fin n} :
    i ∈ suppVec lam ↔ 0 < lam i := by
  simp [suppVec_def]

/-- The support cardinality $|\mathrm{supp}(\lambda)|$ is at most $|\lambda|$. -/
theorem card_suppVec_le_sum {n : ℕ} (lam : Fin n → ℕ) :
    (suppVec lam).card ≤ ∑ i : Fin n, lam i := by
  calc
    (suppVec lam).card = ∑ _i ∈ suppVec lam, 1 := by simp
    _ ≤ ∑ i ∈ suppVec lam, lam i :=
      Finset.sum_le_sum fun i hi ↦ Nat.succ_le_of_lt (mem_suppVec_iff.mp hi)
    _ ≤ ∑ i : Fin n, lam i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma sum_single_finset_aux {f : ℂ → ℂ} {n : ℕ} {δ : ℂ} {α : Type*}
    (S : Finset α) (m : Fin n → ℕ) (g : α → Complex.RegularShiftLocus f n δ → ℂ) :
    (∑ a ∈ S, (ShiftDiffOp.single m (g a) : DiffOp f n δ)) =
      ShiftDiffOp.single m (fun x ↦ ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    change (0 : DiffOp f n δ) = ShiftDiffOp.single m (0 : Complex.RegularShiftLocus f n δ → ℂ)
    rw [ShiftDiffOp.single_zero]
  | cons a S hnot ih =>
    rw [Finset.sum_cons, ih, ← ShiftDiffOp.single_add]
    congr 1; ext x; exact (Finset.sum_cons (f := fun b ↦ g b x) hnot).symm

/-- **Operator product expansion (equation 2.5)**: when $r + s = l$,
$$D_r H_s = \sum_{|\lambda| = l} \left(\sum_{I \subseteq \mathrm{supp}(\lambda),\, |I| = r}
  A_I(x) H_{\lambda - \epsilon_I}(x + \epsilon_I \delta)\right) T_x^{\lambda \delta}.$$ -/
theorem ruijsenaarsOp_mul_higherRuijsenaarsOp_eq (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ)
    {r s l : ℕ} (hrsl : r + s = l) :
    ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ s =
      ∑ lam ∈ (Finset.univ : Finset (Fin n)).piAntidiag l,
        ShiftDiffOp.single lam (fun x ↦
          ∑ I ∈ (suppVec lam).powersetCard r,
            ruijsenaarsCoeff f δ κ I x *
              higherCoeff f δ κ (lam - indicatorVec I) (shiftPoint x (indicatorVec I))) := by
  classical
  rw [ruijsenaarsOp_def, higherRuijsenaarsOp_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_product']
  have hterm : ∀ p : Finset (Fin n) × (Fin n → ℕ),
      (ShiftDiffOp.single (indicatorVec p.1) (ruijsenaarsCoeff f δ κ p.1) : DiffOp f n δ) *
        ShiftDiffOp.single p.2 (higherCoeff f δ κ p.2) =
      ShiftDiffOp.single (indicatorVec p.1 + p.2)
        (fun x ↦ ruijsenaarsCoeff f δ κ p.1 x *
          higherCoeff f δ κ p.2 (shiftPoint x (indicatorVec p.1))) := fun p ↦ by
    rw [ShiftDiffOp.single_mul_single (k := ℂ) (act := Complex.shiftAct f n δ)]
    congr 1; ext x; simp [shiftPoint_def]
  simp_rw [hterm]
  let Dom := (Finset.univ : Finset (Fin n)).powersetCard r ×ˢ
    (Finset.univ : Finset (Fin n)).piAntidiag s
  let Cod := (Finset.univ : Finset (Fin n)).piAntidiag l
  have hmaps : ∀ p ∈ Dom, indicatorVec p.1 + p.2 ∈ Cod := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hI, hμ⟩
    rw [Finset.mem_powersetCard] at hI
    rw [Finset.mem_piAntidiag] at hμ ⊢
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    change ∑ i : Fin n, (indicatorVec p.1 i + p.2 i) = l
    have hμ_sum : ∑ i : Fin n, p.2 i = s := hμ.1
    rw [Finset.sum_add_distrib, sum_indicatorVec, hI.2, hμ_sum, hrsl]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hlamsum : ∑ i : Fin n, lam i = l := (Finset.mem_piAntidiag.mp hlam).1
  have hcongr :
      (∑ p ∈ Dom.filter (fun p ↦ indicatorVec p.1 + p.2 = lam),
        (ShiftDiffOp.single (indicatorVec p.1 + p.2)
          (fun x ↦ ruijsenaarsCoeff f δ κ p.1 x *
            higherCoeff f δ κ p.2 (shiftPoint x (indicatorVec p.1))) : DiffOp f n δ)) =
      ∑ p ∈ Dom.filter (fun p ↦ indicatorVec p.1 + p.2 = lam),
        ShiftDiffOp.single lam
          (fun x ↦ ruijsenaarsCoeff f δ κ p.1 x *
            higherCoeff f δ κ p.2 (shiftPoint x (indicatorVec p.1))) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, sum_single_finset_aux]
  congr 1; ext x
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpD, hp_eq⟩
    rcases Finset.mem_product.mp hpD with ⟨hI, _⟩
    rw [Finset.mem_powersetCard] at hI ⊢
    refine ⟨fun i hi ↦ mem_suppVec_iff.mpr ?_, hI.2⟩
    have hi_eq := congrFun hp_eq i
    simp only [Pi.add_apply, indicatorVec_apply, hi, ↓reduceIte] at hi_eq
    omega
  · intro p₁ hp₁ p₂ hp₂ hI_eq
    have heq₁ := (Finset.mem_filter.mp hp₁).2
    have heq₂ := (Finset.mem_filter.mp hp₂).2
    refine Prod.ext hI_eq (funext fun i ↦ ?_)
    have h1 := congrFun heq₁ i
    have h2 := congrFun heq₂ i
    rw [hI_eq] at h1
    simp only [Pi.add_apply] at h1 h2
    omega
  · intro I hI
    rw [Finset.mem_powersetCard] at hI
    rcases hI with ⟨hI_sub, hI_card⟩
    let μ : Fin n → ℕ := lam - indicatorVec I
    have hle : ∀ i : Fin n, indicatorVec I i ≤ lam i := fun i ↦ by
      by_cases hi : i ∈ I
      · simp only [indicatorVec_apply, hi, ↓reduceIte]
        exact Nat.succ_le_of_lt (mem_suppVec_iff.mp (hI_sub hi))
      · simp [indicatorVec_apply, hi]
    have hadd : indicatorVec I + μ = lam := by
      ext i; simp only [μ, Pi.add_apply, Pi.sub_apply]; exact Nat.add_sub_of_le (hle i)
    have hμ_mem : μ ∈ (Finset.univ : Finset (Fin n)).piAntidiag s := by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hsum_add : ∑ i : Fin n, (indicatorVec I i + μ i) = ∑ i : Fin n, lam i :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hadd i
      rw [Finset.sum_add_distrib, sum_indicatorVec, hI_card, hlamsum] at hsum_add
      change ∑ i : Fin n, μ i = s
      omega
    refine ⟨(I, μ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩, hμ_mem⟩, hadd⟩, rfl⟩
  · intro p hp
    have heq := (Finset.mem_filter.mp hp).2
    have hsub : p.2 = lam - indicatorVec p.1 := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      omega
    rw [hsub]

/-! ### 2. Explicit coefficient factorization (2.7)--(2.9) and vanishing of (2.6) -/

private lemma ruijsenaarsCoeff_mul_diffProd_div {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (lam : Fin n → ℕ) (I : Finset (Fin n))
    (x : Complex.RegularShiftLocus f n δ) :
    ruijsenaarsCoeff f δ κ I x *
        (diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ) /
          diffProd f (shiftPoint x (indicatorVec I)).1) =
      (diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ) / diffProd f x.1) *
        ∏ i ∈ Finset.univ \ I, ∏ j ∈ I, f (x.1 j - x.1 i + κ) / f (x.1 j - x.1 i + δ) := by
  have hy_coe : (shiftPoint x (indicatorVec I)).1 =
      fun i ↦ x.1 i + (indicatorVec I i : ℂ) * δ := by
    ext i; exact coe_shiftPoint_apply x (indicatorVec I) i
  have hdx_ne : diffProd f x.1 ≠ 0 := by
    rw [diffProd_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      simpa using x.2 i j (ne_of_lt (Finset.mem_Ioi.mp hj)) 0
  have hdy_ne : diffProd f (fun i ↦ x.1 i + (indicatorVec I i : ℂ) * δ) ≠ 0 := by
    rw [← hy_coe, diffProd_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      simpa using (shiftPoint x (indicatorVec I)).2 i j (ne_of_lt (Finset.mem_Ioi.mp hj)) 0
  rw [hy_coe]
  have hdy_ratio :
      diffProd f (fun i ↦ x.1 i + (indicatorVec I i : ℂ) * δ) / diffProd f x.1 =
        ∏ j ∈ I, ∏ i ∈ Finset.univ \ I, f (x.1 j - x.1 i + δ) / f (x.1 j - x.1 i) :=
    diffProd_shift_indicatorVec_div hf.map_neg
      (fun i j hij ↦ by simpa using x.2 i j hij 0) I δ
  have hdiv_eq :
      diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ) /
          diffProd f (fun i ↦ x.1 i + (indicatorVec I i : ℂ) * δ) =
        (diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ) / diffProd f x.1) /
          (diffProd f (fun i ↦ x.1 i + (indicatorVec I i : ℂ) * δ) / diffProd f x.1) := by
    set Dlam := diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ)
    set Dx := diffProd f x.1
    set Dy := diffProd f (fun i ↦ x.1 i + (indicatorVec I i : ℂ) * δ)
    field_simp [hdx_ne, hdy_ne]
  rw [hdiv_eq, hdy_ratio, ruijsenaarsCoeff_apply, mul_div_left_comm]
  congr 1
  rw [← Finset.prod_div_distrib]
  have hcomb :
      (∏ j ∈ I,
        (∏ i ∈ Finset.univ \ I, f (x.1 j - x.1 i + κ) / f (x.1 j - x.1 i)) /
          (∏ i ∈ Finset.univ \ I, f (x.1 j - x.1 i + δ) / f (x.1 j - x.1 i))) =
      ∏ j ∈ I, ∏ i ∈ Finset.univ \ I, f (x.1 j - x.1 i + κ) / f (x.1 j - x.1 i + δ) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hji : j ≠ i := fun h ↦ (Finset.mem_sdiff.mp hi).2 (h ▸ hj)
    have h0 : f (x.1 j - x.1 i) ≠ 0 := by simpa using x.2 j i hji 0
    have h1 : f (x.1 j - x.1 i + δ) ≠ 0 := by simpa using x.2 j i hji 1
    field_simp [h0, h1]
  rw [hcomb, Finset.prod_comm]

private lemma prod_notMem_thetaShiftFac_shift {f : ℂ → ℂ} {n : ℕ} {δ κ : ℂ}
    {lam : Fin n → ℕ} {I : Finset (Fin n)} (hIL : I ⊆ suppVec lam)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ ∑ k, lam k → f ((m : ℂ) * δ) ≠ 0)
    (x : Complex.RegularShiftLocus f n δ) :
    (∏ i ∈ Finset.univ \ I, ∏ j ∈ I, f (x.1 j - x.1 i + κ) / f (x.1 j - x.1 i + δ)) *
      (∏ i ∈ Finset.univ \ I, ∏ j ∈ suppVec lam,
        thetaShiftFac f ((shiftPoint x (indicatorVec I)).1 j - x.1 i + κ) δ
          ((lam - indicatorVec I) j) /
          thetaShiftFac f ((shiftPoint x (indicatorVec I)).1 j - x.1 i + δ) δ
            ((lam - indicatorVec I) j)) =
      ∏ i ∈ Finset.univ \ I, ∏ j ∈ suppVec lam,
        thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
          thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j) := by
  classical
  set L := suppVec lam
  set μ := lam - indicatorVec I
  let y := shiftPoint x (indicatorVec I)
  have hL_split : L = I ∪ (L \ I) := (Finset.union_sdiff_of_subset hIL).symm
  have hL_disj : Disjoint I (L \ I) := disjoint_sdiff_self_right
  have hlam_le : ∀ j : Fin n, lam j ≤ ∑ k, lam k := fun j ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hden_δ_ne : ∀ (i j : Fin n), ∀ m < lam j, f (x.1 j - x.1 i + δ + (m : ℂ) * δ) ≠ 0 := by
    intro i j m hm
    by_cases hji : j = i
    · subst hji
      rw [sub_self, zero_add, show δ + (m : ℂ) * δ = (((m + 1 : ℕ) : ℂ)) * δ by push_cast; ring]
      exact hδ (m + 1) (Nat.succ_pos m) (by have := hlam_le j; omega)
    · have heq : x.1 j - x.1 i + δ + (m : ℂ) * δ =
          x.1 j - x.1 i + (((m + 1 : ℕ) : ℤ) : ℂ) * δ := by push_cast; ring
      rw [heq]; exact x.2 j i hji (m + 1 : ℕ)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [hL_split]
  conv_rhs => rw [hL_split]
  rw [Finset.prod_union hL_disj, Finset.prod_union hL_disj, ← mul_assoc]
  congr 1
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_pos : 0 < lam j := mem_suppVec_iff.mp (hIL hj)
    obtain ⟨k, hk⟩ : ∃ k, lam j = k + 1 := ⟨lam j - 1, by omega⟩
    have hμj : μ j = k := by simp [μ, indicatorVec_apply, hj, hk]
    have hyj : y.1 j = x.1 j + δ := by simp [y, indicatorVec_apply, hj]
    change (f (x.1 j - x.1 i + κ) / f (x.1 j - x.1 i + δ)) *
        (thetaShiftFac f (y.1 j - x.1 i + κ) δ (μ j) /
          thetaShiftFac f (y.1 j - x.1 i + δ) δ (μ j)) = _
    rw [hyj, hμj, hk, thetaShiftFac_succ', thetaShiftFac_succ']
    have hf1 : f (x.1 j - x.1 i + δ) ≠ 0 := by simpa using hden_δ_ne i j 0 hj_pos
    have ht1 : thetaShiftFac f (x.1 j - x.1 i + δ + δ) δ k ≠ 0 := by
      rw [thetaShiftFac_ne_zero_iff]
      intro m hm
      have heq : x.1 j - x.1 i + δ + δ + (m : ℂ) * δ =
          x.1 j - x.1 i + δ + (((m + 1 : ℕ) : ℂ)) * δ := by push_cast; ring
      rw [heq]; exact hden_δ_ne i j (m + 1) (by omega)
    rw [show x.1 j + δ - x.1 i + κ = x.1 j - x.1 i + κ + δ by ring,
      show x.1 j + δ - x.1 i + δ = x.1 j - x.1 i + δ + δ by ring]
    field_simp [hf1, ht1]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_not : j ∉ I := (Finset.mem_sdiff.mp hj).2
    have hμj : μ j = lam j := by simp [μ, indicatorVec_apply, hj_not]
    have hyj : y.1 j = x.1 j := by simp [y, indicatorVec_apply, hj_not]
    change thetaShiftFac f (y.1 j - x.1 i + κ) δ (μ j) /
        thetaShiftFac f (y.1 j - x.1 i + δ) δ (μ j) = _
    rw [hyj, hμj]

private lemma prod_mem_thetaShiftFac_shift {f : ℂ → ℂ} {n : ℕ} {δ κ : ℂ}
    {lam : Fin n → ℕ} {I : Finset (Fin n)} (hIL : I ⊆ suppVec lam)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ ∑ k, lam k → f ((m : ℂ) * δ) ≠ 0)
    (x : Complex.RegularShiftLocus f n δ)
    (hκ : ∀ i : Fin n, ∀ j ∈ suppVec lam, ∀ m < lam j,
      f (x.1 j - x.1 i + κ + (m : ℂ) * δ) ≠ 0) :
    (∏ i ∈ I, ∏ j ∈ suppVec lam,
      thetaShiftFac f ((shiftPoint x (indicatorVec I)).1 j -
          (shiftPoint x (indicatorVec I)).1 i + κ) δ ((lam - indicatorVec I) j) /
        thetaShiftFac f ((shiftPoint x (indicatorVec I)).1 j -
          (shiftPoint x (indicatorVec I)).1 i + δ) δ ((lam - indicatorVec I) j)) =
      (∏ i ∈ I, ∏ j ∈ suppVec lam,
        thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
          thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) *
      (∏ i ∈ I, ∏ j ∈ suppVec lam \ I, f (x.1 j - x.1 i + κ - δ) / f (x.1 j - x.1 i)) *
      (∏ i ∈ I, ∏ j ∈ suppVec lam,
        f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
          f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) := by
  classical
  set L := suppVec lam
  set μ := lam - indicatorVec I
  let y := shiftPoint x (indicatorVec I)
  have hL_split : L = I ∪ (L \ I) := (Finset.union_sdiff_of_subset hIL).symm
  have hL_disj : Disjoint I (L \ I) := disjoint_sdiff_self_right
  have hlam_le : ∀ j : Fin n, lam j ≤ ∑ k, lam k := fun j ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hden_δ_ne : ∀ (i j : Fin n), ∀ m < lam j, f (x.1 j - x.1 i + δ + (m : ℂ) * δ) ≠ 0 := by
    intro i j m hm
    by_cases hji : j = i
    · subst hji
      rw [sub_self, zero_add, show δ + (m : ℂ) * δ = (((m + 1 : ℕ) : ℂ)) * δ by push_cast; ring]
      exact hδ (m + 1) (Nat.succ_pos m) (by have := hlam_le j; omega)
    · have heq : x.1 j - x.1 i + δ + (m : ℂ) * δ =
          x.1 j - x.1 i + (((m + 1 : ℕ) : ℤ) : ℂ) * δ := by push_cast; ring
      rw [heq]; exact x.2 j i hji (m + 1 : ℕ)
  have h_each_i : ∀ i ∈ I,
      (∏ j ∈ L,
        thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
          thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)) =
      (∏ j ∈ L,
        thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
          thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) *
      (∏ j ∈ L \ I, f (x.1 j - x.1 i + κ - δ) / f (x.1 j - x.1 i)) *
      (∏ j ∈ L,
        f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
          f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) := by
    intro i hi
    have hyi : y.1 i = x.1 i + δ := by simp [y, indicatorVec_apply, hi]
    conv_lhs => rw [hL_split]
    rw [Finset.prod_union hL_disj]
    have h_II :
        (∏ j ∈ I,
          thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
            thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)) =
        (∏ j ∈ I,
          thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) *
        (∏ j ∈ I,
          f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
            f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjL : j ∈ L := hIL hj
      have hj_pos : 0 < lam j := mem_suppVec_iff.mp hjL
      obtain ⟨k, hk⟩ : ∃ k, lam j = k + 1 := ⟨lam j - 1, by omega⟩
      have hμj : μ j = k := by simp [μ, indicatorVec_apply, hj, hk]
      have hyj : y.1 j = x.1 j + δ := by simp [y, indicatorVec_apply, hj]
      rw [hyj, hyi, hμj, hk, show x.1 j + δ - (x.1 i + δ) = x.1 j - x.1 i by ring,
        Nat.add_sub_cancel, thetaShiftFac_succ, thetaShiftFac_succ,
        show x.1 j - x.1 i + (((k + 1 : ℕ) : ℂ)) * δ =
          x.1 j - x.1 i + δ + (k : ℂ) * δ by push_cast; ring]
      have ht_den : thetaShiftFac f (x.1 j - x.1 i + δ) δ k ≠ 0 := by
        rw [thetaShiftFac_ne_zero_iff]; exact fun m hm ↦ hden_δ_ne i j m (by omega)
      have hf_den : f (x.1 j - x.1 i + δ + (k : ℂ) * δ) ≠ 0 := hden_δ_ne i j k (by omega)
      have hf_κ : f (x.1 j - x.1 i + κ + (k : ℂ) * δ) ≠ 0 := hκ i j hjL k (by omega)
      set A := thetaShiftFac f (x.1 j - x.1 i + κ) δ k
      set B := f (x.1 j - x.1 i + κ + (k : ℂ) * δ)
      set C := thetaShiftFac f (x.1 j - x.1 i + δ) δ k
      set D := f (x.1 j - x.1 i + δ + (k : ℂ) * δ)
      field_simp [ht_den, hf_den, hf_κ]
    have h_LI :
        (∏ j ∈ L \ I,
          thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
            thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)) =
        (∏ j ∈ L \ I,
          thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) *
        (∏ j ∈ L \ I, f (x.1 j - x.1 i + κ - δ) / f (x.1 j - x.1 i)) *
        (∏ j ∈ L \ I,
          f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
            f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_sdiff.mp hj with ⟨hjL, hj_not⟩
      have hj_pos : 0 < lam j := mem_suppVec_iff.mp hjL
      obtain ⟨k, hk⟩ : ∃ k, lam j = k + 1 := ⟨lam j - 1, by omega⟩
      have hμj : μ j = k + 1 := by simp [μ, indicatorVec_apply, hj_not, hk]
      have hyj : y.1 j = x.1 j := by simp [y, indicatorVec_apply, hj_not]
      have hji : j ≠ i := fun h ↦ hj_not (h ▸ hi)
      rw [hyj, hyi, hμj, hk, Nat.add_sub_cancel,
        show x.1 j - (x.1 i + δ) + κ = x.1 j - x.1 i + κ - δ by ring,
        show x.1 j - (x.1 i + δ) + δ = x.1 j - x.1 i by ring,
        thetaShiftFac_succ' f (x.1 j - x.1 i + κ - δ),
        thetaShiftFac_succ' f (x.1 j - x.1 i),
        show x.1 j - x.1 i + κ - δ + δ = x.1 j - x.1 i + κ by ring,
        thetaShiftFac_succ f (x.1 j - x.1 i + κ),
        thetaShiftFac_succ f (x.1 j - x.1 i + δ),
        show x.1 j - x.1 i + (((k + 1 : ℕ) : ℂ)) * δ =
          x.1 j - x.1 i + δ + (k : ℂ) * δ by push_cast; ring]
      have hf0 : f (x.1 j - x.1 i) ≠ 0 := by simpa using x.2 j i hji 0
      have ht_den : thetaShiftFac f (x.1 j - x.1 i + δ) δ k ≠ 0 := by
        rw [thetaShiftFac_ne_zero_iff]; exact fun m hm ↦ hden_δ_ne i j m (by omega)
      have hf_den : f (x.1 j - x.1 i + δ + (k : ℂ) * δ) ≠ 0 := hden_δ_ne i j k (by omega)
      have hf_κ : f (x.1 j - x.1 i + κ + (k : ℂ) * δ) ≠ 0 := hκ i j hjL k (by omega)
      set A := f (x.1 j - x.1 i + κ - δ)
      set B := thetaShiftFac f (x.1 j - x.1 i + κ) δ k
      set C := f (x.1 j - x.1 i + κ + (k : ℂ) * δ)
      set D := f (x.1 j - x.1 i)
      set E := thetaShiftFac f (x.1 j - x.1 i + δ) δ k
      set F := f (x.1 j - x.1 i + δ + (k : ℂ) * δ)
      field_simp [hf0, ht_den, hf_den, hf_κ]
    rw [h_II, h_LI]
    have hsplit1 :
        (∏ j ∈ L,
          thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) =
        (∏ j ∈ I,
          thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) *
        (∏ j ∈ L \ I,
          thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) := by
      conv_lhs => rw [hL_split]; exact Finset.prod_union hL_disj
    have hsplit2 :
        (∏ j ∈ L,
          f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
            f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) =
        (∏ j ∈ I,
          f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
            f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) *
        (∏ j ∈ L \ I,
          f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
            f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) := by
      conv_lhs => rw [hL_split]; exact Finset.prod_union hL_disj
    rw [hsplit1, hsplit2]; ring
  change (∏ i ∈ I, ∏ j ∈ L,
      thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
        thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)) = _
  rw [Finset.prod_congr rfl h_each_i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- **Explicit factorization of $A_I(x) H_{\lambda - \epsilon_I}(x + \epsilon_I \delta)$**
(Section 2, equation (2.9)): for $I \subseteq L = \mathrm{supp}(\lambda)$, under nonvanishing of
$[m\delta]$ ($1 \le m \le |\lambda|$) and $[x_j - x_i + \kappa + m\delta]$ ($0 \le m < \lambda_j$),
$$A_I(x) H_{\lambda - \epsilon_I}(x + \epsilon_I \delta)
  = \frac{\Delta(x + \lambda\delta)}{\Delta(x)}
    \left(\prod_{i=1}^n \prod_{j \in L}
      \frac{[x_j - x_i + \kappa]_{\lambda_j}}{[x_j - x_i + \delta]_{\lambda_j}}\right)
    \left(\prod_{i \in I, j \in L \setminus I}
      \frac{[x_j - x_i + \kappa - \delta]}{[x_j - x_i]}\right)
    \left(\prod_{i \in I, j \in L}
      \frac{[x_j - x_i + \lambda_j \delta]}{[x_j - x_i + \kappa + (\lambda_j - 1)\delta]}\right).$$
-/
theorem ruijsenaarsCoeff_mul_higherCoeff_shift {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} {δ κ : ℂ} {lam : Fin n → ℕ} {I : Finset (Fin n)}
    (hIL : I ⊆ suppVec lam)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ ∑ k, lam k → f ((m : ℂ) * δ) ≠ 0)
    (x : Complex.RegularShiftLocus f n δ)
    (hκ : ∀ i : Fin n, ∀ j ∈ suppVec lam, ∀ m < lam j,
      f (x.1 j - x.1 i + κ + (m : ℂ) * δ) ≠ 0) :
    ruijsenaarsCoeff f δ κ I x *
        higherCoeff f δ κ (lam - indicatorVec I) (shiftPoint x (indicatorVec I)) =
      (diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ) / diffProd f x.1) *
        (∏ i : Fin n, ∏ j ∈ suppVec lam,
          thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)) *
        (∏ i ∈ I, ∏ j ∈ suppVec lam \ I,
          f (x.1 j - x.1 i + κ - δ) / f (x.1 j - x.1 i)) *
        (∏ i ∈ I, ∏ j ∈ suppVec lam,
          f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
            f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)) := by
  classical
  set L := suppVec lam
  set μ := lam - indicatorVec I
  let y := shiftPoint x (indicatorVec I)
  have hle_lam : ∀ j : Fin n, indicatorVec I j ≤ lam j := fun j ↦ by
    by_cases hj : j ∈ I
    · simp only [indicatorVec_apply, hj, ↓reduceIte]
      exact Nat.succ_le_of_lt (mem_suppVec_iff.mp (hIL hj))
    · simp [indicatorVec_apply, hj]
  have hy_shift : (fun j ↦ y.1 j + (μ j : ℂ) * δ) = fun j ↦ x.1 j + (lam j : ℂ) * δ := by
    ext j
    have hnat : indicatorVec I j + μ j = lam j := Nat.add_sub_of_le (hle_lam j)
    have hcast : ((indicatorVec I j : ℂ) + (μ j : ℂ)) = (lam j : ℂ) := by exact_mod_cast hnat
    simp only [y, coe_shiftPoint_apply]
    linear_combination δ * hcast
  rw [higherCoeff_eq_swap, hy_shift, ← mul_assoc,
    ruijsenaarsCoeff_mul_diffProd_div hf δ κ lam I x]
  have hprod_L :
      (∏ i : Fin n, ∏ j : Fin n,
        thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
          thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)) =
      ∏ i : Fin n, ∏ j ∈ L,
        thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
          thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j) := by
    refine Finset.prod_congr rfl fun i _ ↦ (Finset.prod_subset (Finset.subset_univ L) ?_).symm
    intro j _ hjnot
    have hlam0 : lam j = 0 := Nat.eq_zero_of_not_pos (mt mem_suppVec_iff.mpr hjnot)
    have hμ0 : μ j = 0 := by simp [μ, hlam0]
    simp [hμ0, thetaShiftFac_zero]
  rw [hprod_L]
  have huniv_split : (Finset.univ : Finset (Fin n)) = (Finset.univ \ I) ∪ I :=
    (Finset.sdiff_union_of_subset (Finset.subset_univ I)).symm
  have huniv_disj : Disjoint (Finset.univ \ I) I := Finset.sdiff_disjoint
  have hyi_split :
      (∏ i : Fin n, ∏ j ∈ L,
        thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
          thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)) =
      (∏ i ∈ Finset.univ \ I, ∏ j ∈ L,
        thetaShiftFac f (y.1 j - x.1 i + κ) δ (μ j) /
          thetaShiftFac f (y.1 j - x.1 i + δ) δ (μ j)) *
      (∏ i ∈ I, ∏ j ∈ L,
        thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
          thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)) := by
    conv_lhs => rw [huniv_split]
    rw [Finset.prod_union huniv_disj]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hi_not : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hyi : y.1 i = x.1 i := by simp [y, indicatorVec_apply, hi_not]
    rw [hyi]
  rw [hyi_split]
  let P0 := diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ) / diffProd f x.1
  let P_pre := ∏ i ∈ Finset.univ \ I, ∏ j ∈ I, f (x.1 j - x.1 i + κ) / f (x.1 j - x.1 i + δ)
  let Q_notI := ∏ i ∈ Finset.univ \ I, ∏ j ∈ L,
    thetaShiftFac f (y.1 j - x.1 i + κ) δ (μ j) /
      thetaShiftFac f (y.1 j - x.1 i + δ) δ (μ j)
  let Q_I := ∏ i ∈ I, ∏ j ∈ L,
    thetaShiftFac f (y.1 j - y.1 i + κ) δ (μ j) /
      thetaShiftFac f (y.1 j - y.1 i + δ) δ (μ j)
  let R_notI := ∏ i ∈ Finset.univ \ I, ∏ j ∈ L,
    thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
      thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)
  let R_I := ∏ i ∈ I, ∏ j ∈ L,
    thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
      thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)
  let R_all := ∏ i : Fin n, ∏ j ∈ L,
    thetaShiftFac f (x.1 j - x.1 i + κ) δ (lam j) /
      thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j)
  let T1 := ∏ i ∈ I, ∏ j ∈ L \ I, f (x.1 j - x.1 i + κ - δ) / f (x.1 j - x.1 i)
  let T2 := ∏ i ∈ I, ∏ j ∈ L,
    f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
      f (x.1 j - x.1 i + κ + ((lam j - 1 : ℕ) : ℂ) * δ)
  have h1 : P_pre * Q_notI = R_notI := prod_notMem_thetaShiftFac_shift hIL hδ x
  have h2 : Q_I = R_I * T1 * T2 := prod_mem_thetaShiftFac_shift hIL hδ x hκ
  have h3 : R_notI * R_I = R_all := by
    dsimp only [R_notI, R_I, R_all]
    conv_rhs => rw [huniv_split]
    exact (Finset.prod_union huniv_disj).symm
  change P0 * P_pre * (Q_notI * Q_I) = P0 * R_all * T1 * T2
  calc
    P0 * P_pre * (Q_notI * Q_I) = P0 * (P_pre * Q_notI) * Q_I := by ring
    _ = P0 * R_notI * (R_I * T1 * T2) := by rw [h1, h2]
    _ = P0 * (R_notI * R_I) * T1 * T2 := by ring
    _ = P0 * R_all * T1 * T2 := by rw [h3]

/-- **Equation (2.6)** of Noumi--Sano (`arXiv:2012.03135`): for any multi-index
$\lambda \in \mathbb{N}^n$ with $|\lambda| > 0$, any $\delta, \kappa \in \mathbb{C}$ with
$f(m\delta) \ne 0$ ($1 \le m \le |\lambda|$), and any
$x \in \mathrm{RegularShiftLocus}\,f\,n\,\delta$,
$$\sum_{I \subseteq \mathrm{supp}(\lambda)}
  (-1)^{|I|} \bigl[|I|\kappa + (|\lambda| - |I|)\delta\bigr]
  A_I(x) H_{\lambda - \epsilon_I}(x + \epsilon_I \delta) = 0.$$ -/
theorem sum_subset_ruijsenaarsCoeff_mul_higherCoeff_eq_zero {f : ℂ → ℂ}
    (hf : Complex.IsHirotaEntire f) {n : ℕ} (δ κ : ℂ) {lam : Fin n → ℕ}
    (hlam_pos : 0 < ∑ i : Fin n, lam i)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ ∑ i : Fin n, lam i → f ((m : ℂ) * δ) ≠ 0)
    (x : Complex.RegularShiftLocus f n δ) :
    ∑ I ∈ (suppVec lam).powerset,
      (-1 : ℂ) ^ I.card *
        f ((I.card : ℂ) * κ + (((∑ i, lam i) - I.card : ℕ) : ℂ) * δ) *
        (ruijsenaarsCoeff f δ κ I x *
          higherCoeff f δ κ (lam - indicatorVec I) (shiftPoint x (indicatorVec I))) = 0 := by
  classical
  set L := suppVec lam
  have hL_ne : L.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ i : Fin n, lam i = 0 := fun i ↦ by
      by_contra hne
      have hi : i ∈ L := mem_suppVec_iff.mpr (Nat.pos_of_ne_zero hne)
      rw [hemp] at hi; exact Finset.notMem_empty i hi
    simp [hzero] at hlam_pos
  have hsum_L : ∑ j ∈ L, lam j = ∑ j : Fin n, lam j :=
    Finset.sum_subset (Finset.subset_univ L) fun j _ hj ↦
      Nat.eq_zero_of_not_pos (mt mem_suppVec_iff.mpr hj)
  let G : ℂ → ℂ := fun κ' ↦
    ∑ I ∈ L.powerset,
      (-1 : ℂ) ^ I.card *
        f ((I.card : ℂ) * κ' + (((∑ i, lam i) - I.card : ℕ) : ℂ) * δ) *
        (ruijsenaarsCoeff f δ κ' I x *
          higherCoeff f δ κ' (lam - indicatorVec I) (shiftPoint x (indicatorVec I)))
  change G κ = 0
  have hG_cont : ContinuousAt G κ := by
    refine tendsto_finsetSum _ fun I _ ↦
      ((tendsto_const_nhds.mul ?_).mul (ContinuousAt.mul ?_ ?_))
    · exact hf.differentiable.continuous.continuousAt.comp
        (((continuous_id.const_mul _).add continuous_const).continuousAt)
    · simp only [ruijsenaarsCoeff_apply]
      refine tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ ?_
      exact (hf.differentiable.continuous.continuousAt.comp
        ((continuous_const.add continuous_id).continuousAt)).div_const _
    · simp only [higherCoeff_apply]
      refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ ↦
        tendsto_finsetProd _ fun j _ ↦ ?_)
      simp only [thetaShiftFac_def]
      refine (tendsto_finsetProd _ fun m _ ↦ ?_).div_const _
      exact hf.differentiable.continuous.continuousAt.comp
        (((continuous_const.add continuous_id).add continuous_const).continuousAt)
  have hev_κ : ∀ᶠ κ' in nhdsWithin κ {κ}ᶜ,
      ∀ i : Fin n, ∀ j ∈ L, ∀ m < lam j, f (x.1 j - x.1 i + κ' + (m : ℂ) * δ) ≠ 0 := by
    rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    intro j _
    have hall_m : ∀ m ∈ Finset.range (lam j),
        ∀ᶠ κ' in nhdsWithin κ {κ}ᶜ, f (x.1 j - x.1 i + κ' + (m : ℂ) * δ) ≠ 0 := by
      intro m _
      let h : ℂ → ℂ := fun κ' ↦ f (x.1 j - x.1 i + κ' + (m : ℂ) * δ)
      have han : AnalyticAt ℂ h κ :=
        (hf.differentiable.analyticAt _).comp
          ((analyticAt_const.add analyticAt_id).add analyticAt_const)
      rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · exfalso
        have han_on : AnalyticOnNhd ℂ h Set.univ := fun t _ ↦
          (hf.differentiable.analyticAt _).comp
            ((analyticAt_const.add analyticAt_id).add analyticAt_const)
        have hall := han_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ κ) hzero
        obtain ⟨z₀, hz₀⟩ := hf.exists_ne_zero
        have ht := hall (Set.mem_univ (z₀ - (x.1 j - x.1 i) - (m : ℂ) * δ))
        dsimp only [h] at ht
        rw [show x.1 j - x.1 i + (z₀ - (x.1 j - x.1 i) - (m : ℂ) * δ) + (m : ℂ) * δ = z₀ by ring]
          at ht
        exact hz₀ ht
      · exact hne
    have hev_range : ∀ᶠ κ' in nhdsWithin κ {κ}ᶜ,
        ∀ m ∈ Finset.range (lam j), f (x.1 j - x.1 i + κ' + (m : ℂ) * δ) ≠ 0 :=
      (eventually_all_finset (Finset.range (lam j))).mpr hall_m
    filter_upwards [hev_range] with κ' hκ'
    exact fun m hm ↦ hκ' m (Finset.mem_range.mpr hm)
  have hev_G : ∀ᶠ κ' in nhdsWithin κ {κ}ᶜ, G κ' = 0 := by
    filter_upwards [hev_κ] with κ' hκ'
    dsimp only [G]
    let C_lam : ℂ :=
      (diffProd f (fun i ↦ x.1 i + (lam i : ℂ) * δ) / diffProd f x.1) *
        (∏ i : Fin n, ∏ j ∈ L,
          thetaShiftFac f (x.1 j - x.1 i + κ') δ (lam j) /
            thetaShiftFac f (x.1 j - x.1 i + δ) δ (lam j))
    let z : Fin n → ℂ := x.1
    let w : Fin n → ℂ := fun j ↦ x.1 j + (lam j : ℂ) * δ
    let a : ℂ := κ' - δ
    have hsum_wz : ∑ k ∈ L, w k - ∑ i ∈ L, z i = ((∑ i : Fin n, lam i : ℕ) : ℂ) * δ := by
      dsimp only [z, w]
      rw [Finset.sum_add_distrib, add_sub_cancel_left, ← Finset.sum_mul, ← Nat.cast_sum, hsum_L]
    have hterm_eq : ∀ I ∈ L.powerset,
        (-1 : ℂ) ^ I.card *
          f ((I.card : ℂ) * κ' + (((∑ i, lam i) - I.card : ℕ) : ℂ) * δ) *
          (ruijsenaarsCoeff f δ κ' I x *
            higherCoeff f δ κ' (lam - indicatorVec I) (shiftPoint x (indicatorVec I))) =
        C_lam *
          ((-1 : ℂ) ^ I.card *
            f ((∑ k ∈ L, w k - ∑ i ∈ L, z i) + (I.card : ℂ) * a) *
            (∏ i ∈ I, ∏ j ∈ L \ I, f (z j - z i + a) / f (z j - z i)) *
            (∏ i ∈ I, ∏ k ∈ L, f (w k - z i) / f (w k - z i + a))) := by
      intro I hI
      have hIL : I ⊆ L := Finset.mem_powerset.mp hI
      have hcard_le : I.card ≤ ∑ i : Fin n, lam i :=
        (Finset.card_le_card hIL).trans (card_suppVec_le_sum lam)
      rw [ruijsenaarsCoeff_mul_higherCoeff_shift hf hIL hδ x hκ']
      have harg : (I.card : ℂ) * κ' + (((∑ i, lam i) - I.card : ℕ) : ℂ) * δ =
          (∑ k ∈ L, w k - ∑ i ∈ L, z i) + (I.card : ℂ) * a := by
        rw [hsum_wz, Nat.cast_sub hcard_le]
        dsimp only [a]; ring
      have hp1 :
          (∏ i ∈ I, ∏ j ∈ L \ I, f (x.1 j - x.1 i + κ' - δ) / f (x.1 j - x.1 i)) =
            ∏ i ∈ I, ∏ j ∈ L \ I, f (z j - z i + a) / f (z j - z i) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
          dsimp only [z, a]; congr 2; ring
      have hp2 :
          (∏ i ∈ I, ∏ j ∈ L,
            f (x.1 j - x.1 i + (lam j : ℂ) * δ) /
              f (x.1 j - x.1 i + κ' + ((lam j - 1 : ℕ) : ℂ) * δ)) =
            ∏ i ∈ I, ∏ k ∈ L, f (w k - z i) / f (w k - z i + a) :=
        Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k hk ↦ by
          have hk_pos : 1 ≤ lam k := Nat.succ_le_of_lt (mem_suppVec_iff.mp hk)
          dsimp only [z, w, a]
          rw [Nat.cast_sub hk_pos]
          congr 2 <;> ring
      rw [harg, hp1, hp2]
      dsimp only [C_lam]; ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    have hkey := hirota_key_identity_subset_cleared hf hL_ne (z := z) (w := w) (a := a)
      (fun i _ j _ hij ↦ by simpa [z] using x.2 j i hij.symm 0)
      (fun i _ k hk ↦ by
        have hk_pos : 1 ≤ lam k := Nat.succ_le_of_lt (mem_suppVec_iff.mp hk)
        have heq : w k - z i + a = x.1 k - x.1 i + κ' + ((lam k - 1 : ℕ) : ℂ) * δ := by
          dsimp only [z, w, a]; rw [Nat.cast_sub hk_pos]; ring
        rw [heq]
        exact hκ' i k hk (lam k - 1) (by omega))
    rw [hkey, mul_zero]
  exact tendsto_nhds_unique (hG_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev_G.mono fun _ h ↦ h.symm))

end Papers.arxiv_2012_03135
