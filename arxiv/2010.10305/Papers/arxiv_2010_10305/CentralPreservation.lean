module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Abundance of Matrices
   In Gaussian Integers", arXiv:2010.10305 (v1), https://arxiv.org/abs/2010.10305v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import Papers.arxiv_2010_10305.Defs
public import Papers.arxiv_2010_10305.StoneCechKernel

import PaperLib.Combinatorics.Ramsey.EchelonSkeleton
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central-Set Preservation and Thick Preimages for Image Partition Regular Matrices

This module proves Rado's columns condition necessity over `ℚ[i]`, first-entries echelon
factorization for image partition regular matrices over `ℚ[i]`, central-set preservation and
minimal-idempotent lifting via Hales-Jewett and Hindman's finite-sums theorem, and additive
thickness of coordinatewise preimages under image partition regular `ℤ[i]`-matrices under
standard Lean axioms for Aninda Chakraborty's *"Abundance of Matrices In Gaussian Integers"*
(`arXiv:2010.10305v1`).

## Main declarations

1. **Columns condition necessity over `ℚ[i]`**
   (`satisfiesColumnsCondition_of_kernelPartitionRegularGaussian`), via Gaussian primes
   `p ≡ 3 (mod 4)` and `p`-adic Rado colorings.
2. **First-entries echelon factorization** (`exists_firstEntries_factorization_of_isIPRGaussian`),
   factoring `A (C t) = B t` with uniform positive natural leading entry `d` in every row of `B`.
3. **Minimal-idempotent lifting and central preservation**: Hales-Jewett and Hindman `FS` lifting
   (`diag_mem_range_tildePhi_of_firstEntries`), IPR lifting
   (`exists_minimalIdempotent_lift_isIPRGaussian`), central-set preservation with arbitrarily
   large coordinate norms (`isIPRGaussian_preserves_central`), and the `3 × 2` Schur witness
   (`isImagePartitionRegularGaussian_schur`).
4. **Thick preimages under image partition regular matrices** (`thick_preimage_of_isIPRGaussian`)
   and its non-degenerate Schur witness (`thick_preimage_schur_witness`).

## Source correspondence

- `main.tex` (`arXiv:2010.10305v1`):
  - Cited De-Jana prerequisites (`main.tex:542-545`, `[DJ]` Lemma 2.3 and Theorem 3.1(h)):
    `satisfiesColumnsCondition_of_kernelPartitionRegularGaussian`,
    `exists_firstEntries_factorization_of_isIPRGaussian`,
    `diag_mem_range_tildePhi_of_firstEntries`, `exists_minimalIdempotent_lift_isIPRGaussian`,
    `isIPRGaussian_preserves_central`
  - Cited Hindman-Strauss prerequisite (`main.tex:539-540`, `[HS]` Corollary 2.6): minimal
    idempotent selection in minimal left ideals
  - Theorem 2.10 (unlabeled third `\begin{thm}`, `main.tex:530-550`):
    `thick_preimage_of_isIPRGaussian`, `isImagePartitionRegularGaussian_schur`,
    `thick_preimage_schur_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_10305

open Filter Set Topology Matrix
open scoped PaperLib.UltrafilterSemigroup

local instance instT2SpaceMultiplicativeCentral {X : Type*} [TopologicalSpace X] [T2Space X] :
    T2Space (Multiplicative X) :=
  (Homeomorph.ofAdd (X := X)).symm.isEmbedding.t2Space

/-! ### 1. Rado's Columns Condition Necessity Over `ℚ[i]` -/

private lemma exists_pow_mul_not_dvd_gaussianInt {p : ℕ} (hp : 2 ≤ p) :
    ∀ z : GaussianInt, z ≠ 0 →
      ∃ (e : ℕ) (w : GaussianInt), z = (p : GaussianInt) ^ e * w ∧ ¬ ((p : GaussianInt) ∣ w) := by
  have hp_norm : 4 ≤ ((p : GaussianInt)).norm := by
    have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    have hnorm : ((p : GaussianInt)).norm = (p : ℤ) * (p : ℤ) := by simp [Zsqrtd.norm]
    nlinarith
  suffices h : ∀ n : ℕ, ∀ z : GaussianInt, z ≠ 0 → z.norm.natAbs = n →
      ∃ (e : ℕ) (w : GaussianInt), z = (p : GaussianInt) ^ e * w ∧ ¬ ((p : GaussianInt) ∣ w) from
    fun z hz ↦ h z.norm.natAbs z hz rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hzn
    by_cases hdvd : (p : GaussianInt) ∣ z
    · obtain ⟨z', rfl⟩ := hdvd
      have hz' : z' ≠ 0 := right_ne_zero_of_mul hz
      have hnorm_pos : 0 < z'.norm := GaussianInt.norm_pos.mpr hz'
      have hnorm_mul : ((p : GaussianInt) * z').norm = ((p : GaussianInt)).norm * z'.norm :=
        Zsqrtd.norm_mul _ _
      have hlt_int : z'.norm < ((p : GaussianInt) * z').norm := by nlinarith
      obtain ⟨e, w, hw_eq, hw_ndvd⟩ := ih z'.norm.natAbs (by omega) z' hz' rfl
      exact ⟨e + 1, w, by rw [pow_succ', mul_assoc, hw_eq], hw_ndvd⟩
    · exact ⟨0, z, by simp, hdvd⟩

private lemma exists_annihilating_functional_gaussianInt {k u : ℕ}
    (K' : Matrix (Fin k) (Fin u) GaussianInt) (A_set C_set : Finset (Fin u))
    (hnot : (∑ a ∈ C_set, (K'.map (algebraMap GaussianInt (FractionRing GaussianInt))).col a) ∉
      Submodule.span (FractionRing GaussianInt) ((K'.map
        (algebraMap GaussianInt (FractionRing GaussianInt))).col '' (A_set : Set (Fin u)))) :
    ∃ α : Fin k → GaussianInt,
      (∀ a ∈ A_set, ∑ i : Fin k, α i * K' i a = 0) ∧
      (∑ i : Fin k, α i * ∑ a ∈ C_set, K' i a) ≠ 0 := by
  let F := FractionRing GaussianInt
  let KF : Matrix (Fin k) (Fin u) F := K'.map (algebraMap GaussianInt F)
  let P : Submodule F (Fin k → F) := Submodule.span F (KF.col '' (A_set : Set (Fin u)))
  let v₀ : Fin k → F := ∑ a ∈ C_set, KF.col a
  obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
  let π : (Fin k → F) →ₗ[F] (Fin k → F) := Q.projection P hPQ.symm
  have hπ_ne : π v₀ ≠ 0 := fun h0 ↦ hnot ((Submodule.projection_apply_eq_zero_iff hPQ.symm).mp h0)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, π v₀ i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hπ_ne (funext hall)
  let f : (Fin k → F) →ₗ[F] F := (LinearMap.proj i₀).comp π
  have hf_A : ∀ a ∈ A_set, f (KF.col a) = 0 := fun a ha ↦ by
    change π (KF.col a) i₀ = 0
    rw [(Submodule.projection_apply_eq_zero_iff hPQ.symm).mpr
      (Submodule.subset_span ⟨a, ha, rfl⟩)]; rfl
  have hf_rep : ∀ w : Fin k → F, f w = ∑ i : Fin k, f (Pi.single i 1) * w i := fun w ↦ by
    conv_lhs => rw [show w = ∑ i : Fin k, w i • Pi.single i (1 : F) by
      ext j; simp [Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨d, Mα, hd_pos, hdα⟩ := exists_pos_nat_smul_entries_gaussianInt
    (Matrix.of fun (_ : Fin 1) (i : Fin k) ↦ f (Pi.single i 1))
  refine ⟨fun i ↦ Mα 0 i, fun a ha ↦ ?_, fun hzero ↦ ?_⟩
  · apply IsFractionRing.injective GaussianInt F
    rw [map_zero, map_sum, show (∑ i : Fin k, algebraMap GaussianInt F (Mα 0 i * K' i a)) =
        (d : F) * f (KF.col a) from by
      rw [hf_rep (KF.col a), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, ← hdα 0 i]; simp [KF, mul_assoc],
      hf_A a ha, mul_zero]
  · have hcast0 : algebraMap GaussianInt F (∑ i : Fin k, Mα 0 i * ∑ a ∈ C_set, K' i a) =
        (d : F) * f v₀ := by
      rw [hf_rep v₀, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, ← hdα 0 i]; simp [Matrix.of_apply, v₀, KF, mul_assoc]
    rw [hzero, map_zero] at hcast0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') hi₀ hcast0.symm

/-- If every finite coloring of `GaussianInt` admits a coordinatewise nonzero monochromatic
kernel vector of `K : Matrix (Fin k) (Fin u) (FractionRing GaussianInt)`, then `K` satisfies
Rado's columns condition over `FractionRing GaussianInt`. -/
theorem satisfiesColumnsCondition_of_kernelPartitionRegularGaussian {k u : ℕ}
    {K : Matrix (Fin k) (Fin u) (FractionRing GaussianInt)}
    (hK : ∀ (r : ℕ), 0 < r → ∀ c : GaussianInt → Fin r,
      ∃ (j : Fin r) (y : Fin u → GaussianInt),
        (∀ a : Fin u, y a ≠ 0 ∧ c (y a) = j) ∧
        K.mulVec (fun a ↦ algebraMap GaussianInt (FractionRing GaussianInt) (y a)) = 0) :
    K.SatisfiesColumnsCondition := by
  classical
  let F := FractionRing GaussianInt
  obtain ⟨d, K', hd_pos, hdK⟩ := exists_pos_nat_smul_entries_gaussianInt K
  let KF : Matrix (Fin k) (Fin u) F := K'.map (algebraMap GaussianInt F)
  have hKF_eq : KF = (d : F) • K := by ext i a; simpa [KF, F] using (hdK i a).symm
  rw [← Matrix.satisfiesColumnsCondition_smul_iff (a := (d : F))
    (Nat.cast_ne_zero.mpr hd_pos.ne') K, ← hKF_eq]
  by_contra hnot_cc
  have hwit : ∀ pair : Finset (Fin u) × Finset (Fin u),
      ∃ (α : Fin k → GaussianInt) (m : GaussianInt), m ≠ 0 ∧
        ((∑ a ∈ pair.2, KF.col a) ∉ Submodule.span F (KF.col '' (pair.1 : Set (Fin u))) →
          (∀ a ∈ pair.1, ∑ i : Fin k, α i * K' i a = 0) ∧
          m = ∑ i : Fin k, α i * ∑ a ∈ pair.2, K' i a) := fun pair ↦
    if hmem : (∑ a ∈ pair.2, KF.col a) ∈ Submodule.span F (KF.col '' (pair.1 : Set (Fin u))) then
      ⟨0, 1, one_ne_zero, fun h ↦ absurd hmem h⟩
    else let ⟨α, hαA, hαC⟩ := exists_annihilating_functional_gaussianInt K' pair.1 pair.2 hmem
      ⟨α, ∑ i : Fin k, α i * ∑ a ∈ pair.2, K' i a, hαC, fun _ ↦ ⟨hαA, rfl⟩⟩
  choose α_wit m_wit hm_ne hm_spec using hwit
  let M : ℕ := Finset.univ.sup fun pair : Finset (Fin u) × Finset (Fin u) ↦
    (m_wit pair).norm.natAbs
  obtain ⟨p, hpM, hp_prime, hp_mod4⟩ := exists_prime_mod_four_eq_three (M + 1)
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_gauss : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp_mod4
  have hp_ne : (p : GaussianInt) ≠ 0 := hp_gauss.ne_zero
  have hfact : ∀ z : GaussianInt, ∃ (e : ℕ) (w : GaussianInt),
      z ≠ 0 → z = (p : GaussianInt) ^ e * w ∧ ¬ ((p : GaussianInt) ∣ w) := fun z ↦
    if hz : z = 0 then ⟨0, 1, fun h ↦ absurd hz h⟩
    else let ⟨e, w, h1, h2⟩ := exists_pow_mul_not_dvd_gaussianInt hp_prime.two_le z hz
      ⟨e, w, fun _ ↦ ⟨h1, h2⟩⟩
  choose vp up hvp_up using hfact
  let Qp := GaussianInt ⧸ Ideal.span {(p : GaussianInt)}
  let _ : Finite Qp := finite_quotient_span_singleton (p : GaussianInt) hp_ne
  obtain ⟨r, ⟨eQ⟩⟩ := Finite.exists_equiv_fin Qp
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; exact Fin.elim0 (eQ 0)
  obtain ⟨j₀, y, hy, hy_ker⟩ := hK r hr_pos
    (fun z ↦ eQ (Ideal.Quotient.mk (Ideal.span {(p : GaussianInt)}) (up z)))
  have hK'y : K'.mulVec y = 0 := by
    funext i; apply IsFractionRing.injective GaussianInt F
    have hi := congrFun hy_ker i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero] at hi ⊢
    rw [show ∑ a : Fin u, algebraMap GaussianInt F (K' i a) * algebraMap GaussianInt F (y a) =
        (d : F) * ∑ a : Fin u, K i a * algebraMap GaussianInt F (y a) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [F]; rw [← hdK i a, mul_assoc],
      hi, mul_zero]
  let S : Finset ℕ := Finset.univ.image (fun a : Fin u ↦ vp (y a))
  let q : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let B : Fin S.card → Finset (Fin u) := fun s ↦ Finset.univ.filter (fun a ↦ vp (y a) = q s)
  have hB_ne : ∀ s : Fin S.card, (B s).Nonempty := fun s ↦
    let ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl s)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hB_disj : ∀ s₁ s₂ : Fin S.card, s₁ ≠ s₂ → ∀ a ∈ B s₁, a ∉ B s₂ := fun s₁ s₂ hne a ha₁ ha₂ ↦
    hne (q.injective ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2))
  have hB_cov : ∀ a : Fin u, ∃ s : Fin S.card, a ∈ B s := fun a ↦ by
    obtain ⟨s, hs⟩ : vp (y a) ∈ Set.range q := by
      rw [Finset.range_orderEmbOfFin S rfl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hs.symm⟩⟩
  obtain ⟨s, hs_fail⟩ : ∃ s : Fin S.card, (∑ a ∈ B s, KF.col a) ∉
      Submodule.span F {v | ∃ u_idx < s, ∃ a ∈ B u_idx, KF.col a = v} := by
    by_contra hall; push Not at hall
    exact hnot_cc (Matrix.satisfiesColumnsCondition_iff.mpr ⟨S.card, B, hB_ne, hB_disj, hB_cov,
      hall⟩)
  let A_lt : Finset (Fin u) := Finset.univ.filter (fun a : Fin u ↦ vp (y a) < q s)
  let G_gt : Finset (Fin u) := Finset.univ.filter (fun a : Fin u ↦ q s < vp (y a))
  have hspan_eq : {v : Fin k → F | ∃ u_idx < s, ∃ a ∈ B u_idx, KF.col a = v} =
      KF.col '' (A_lt : Set (Fin u)) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, A_lt, B,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨u_idx, hu_lt, a, ha_eq, hv⟩ ↦ ⟨a, ha_eq ▸ q.lt_iff_lt.mpr hu_lt, hv⟩,
      fun ⟨a, ha_lt, hv⟩ ↦ ?_⟩
    obtain ⟨u_idx, hu_mem⟩ := hB_cov a
    have hu_eq : vp (y a) = q u_idx := (Finset.mem_filter.mp hu_mem).2
    exact ⟨u_idx, q.lt_iff_lt.mp (hu_eq ▸ ha_lt), a, hu_eq, hv⟩
  rw [hspan_eq] at hs_fail
  let pair : Finset (Fin u) × Finset (Fin u) := (A_lt, B s)
  obtain ⟨hα_kill, hm_eq⟩ := hm_spec pair hs_fail
  let α := α_wit pair
  let m₀ := m_wit pair
  have hsum_zero : ∑ a : Fin u, (∑ i : Fin k, α i * K' i a) * y a = 0 := by
    rw [← show ∑ i : Fin k, α i * (K'.mulVec y) i = 0 by simp [hK'y]]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hpart1 : Disjoint A_lt (B s) := Finset.disjoint_left.mpr fun a h1 h2 ↦
    ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpart2 : Disjoint (A_lt ∪ B s) G_gt := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
    have hgt := (Finset.mem_filter.mp h2).2
    exact (Finset.mem_union.mp h1).elim (fun hlt ↦ lt_asymm (Finset.mem_filter.mp hlt).2 hgt)
      (fun heq ↦ ne_of_gt hgt (Finset.mem_filter.mp heq).2)
  have huniv : (A_lt ∪ B s) ∪ G_gt = Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      A_lt, B, G_gt]; omega
  rw [← huniv, Finset.sum_union hpart2, Finset.sum_union hpart1,
    Finset.sum_eq_zero fun a ha ↦ by rw [hα_kill a ha, zero_mul], zero_add] at hsum_zero
  have hdvd_Bsum : (p : GaussianInt) ∣ ∑ a ∈ B s, (∑ i : Fin k, α i * K' i a) * up (y a) := by
    let g_rem := ∑ a ∈ G_gt, (∑ i : Fin k, α i * K' i a) *
      ((p : GaussianInt) ^ (vp (y a) - (q s + 1)) * up (y a))
    have hB_fac : ∑ a ∈ B s, (∑ i : Fin k, α i * K' i a) * y a =
        (p : GaussianInt) ^ (q s) * ∑ a ∈ B s, (∑ i : Fin k, α i * K' i a) * up (y a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hy_eq := (Finset.mem_filter.mp ha).2 ▸ (hvp_up (y a) (hy a).1).1
      (conv_lhs => rw [hy_eq]); ring
    have hG_fac : ∑ a ∈ G_gt, (∑ i : Fin k, α i * K' i a) * y a =
        (p : GaussianInt) ^ (q s) * ((p : GaussianInt) * g_rem) := by
      dsimp only [g_rem]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hexp : vp (y a) = q s + 1 + (vp (y a) - (q s + 1)) := by
        have := (Finset.mem_filter.mp ha).2; omega
      have hy_eq := (hvp_up (y a) (hy a).1).1; rw [hexp, pow_add, pow_succ] at hy_eq
      (conv_lhs => rw [hy_eq]); ring
    rw [hB_fac, hG_fac, ← mul_add] at hsum_zero
    have hc := mul_left_cancel₀ (pow_ne_zero (q s) hp_ne)
      (hsum_zero.trans (mul_zero ((p : GaussianInt) ^ (q s))).symm)
    exact ⟨-g_rem, eq_neg_of_add_eq_zero_left hc ▸ by ring⟩
  obtain ⟨a₀, _⟩ := hB_ne s
  have hdvd_diff : (p : GaussianInt) ∣
      (∑ a ∈ B s, (∑ i : Fin k, α i * K' i a) * up (y a)) -
        (∑ a ∈ B s, (∑ i : Fin k, α i * K' i a) * up (y a₀)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun a _ ↦ mul_sub (∑ i : Fin k, α i * K' i a) _ _ ▸
      dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq.mp <|
        eQ.injective <| (hy a).2.trans (hy a₀).2.symm) _
  have hdvd_prod : (p : GaussianInt) ∣ m₀ * up (y a₀) := by
    have hm₀_sum : m₀ * up (y a₀) = ∑ a ∈ B s, (∑ i : Fin k, α i * K' i a) * up (y a₀) := by
      dsimp only [m₀, α, pair] at hm_eq ⊢
      rw [hm_eq]; simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hm₀_sum]; simpa using dvd_sub hdvd_Bsum hdvd_diff
  rcases hp_gauss.dvd_or_dvd hdvd_prod with ⟨q_m, hq_m⟩ | hdvd_u
  · have hq_pos : 1 ≤ q_m.norm :=
      GaussianInt.norm_pos.mpr fun h0 ↦ hm_ne pair (by simpa [h0] using hq_m)
    have hnorm_eq : m₀.norm = ((p : ℤ) * (p : ℤ)) * q_m.norm := by
      rw [hq_m, Zsqrtd.norm_mul]; simp [Zsqrtd.norm]
    have hm_le_M : m₀.norm.natAbs ≤ M :=
      Finset.le_sup (f := fun pair' : Finset (Fin u) × Finset (Fin u) ↦ (m_wit pair').norm.natAbs)
        (Finset.mem_univ pair)
    have hnorm_pos : 0 < m₀.norm := GaussianInt.norm_pos.mpr (hm_ne pair)
    have hm_int_le : m₀.norm ≤ (M : ℤ) := by omega
    have hp_int : (M : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast hpM
    nlinarith
  · exact (hvp_up (y a₀) (hy a₀).1).2 hdvd_u

/-! ### 2. First-Entries Echelon Factorization for Image Partition Regular Matrices -/

/-- Every image partition regular matrix `A` over `FractionRing GaussianInt` factors on integer
inputs via `A (C t) = B t` for integer matrices `B` (`u × u`) and `C` (`v × u`) such that every
row of `B` has first nonzero entry equal to a uniform positive natural number `d`. -/
theorem exists_firstEntries_factorization_of_isIPRGaussian {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A) :
    ∃ (d : ℕ) (B : Matrix (Fin u) (Fin u) GaussianInt)
      (C : Matrix (Fin v) (Fin u) GaussianInt),
      0 < d ∧
      (∀ t : Fin u → GaussianInt,
        mulVecGaussian A (C.mulVec t) =
          fun i ↦ algebraMap GaussianInt (FractionRing GaussianInt) ((B.mulVec t) i)) ∧
      ∀ i : Fin u, ∃ r : Fin u, B i r = (d : GaussianInt) ∧ ∀ s : Fin u, s < r → B i s = 0 := by
  classical
  let F := FractionRing GaussianInt
  let R : Submodule F (Fin u → F) := LinearMap.range A.mulVecLin
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl R
  let pW : (Fin u → F) →ₗ[F] (Fin u → F) := W.projection R hRW.symm
  let K : Matrix (Fin u) (Fin u) F := LinearMap.toMatrix' pW
  have hK_ker : ∀ w : Fin u → F, K.mulVec w = 0 ↔ w ∈ R := fun w ↦
    (LinearMap.toMatrix'_mulVec pW w).symm ▸ Submodule.projection_apply_eq_zero_iff hRW.symm
  have hK_cc : K.SatisfiesColumnsCondition := by
    refine satisfiesColumnsCondition_of_kernelPartitionRegularGaussian fun r hr c ↦ ?_
    obtain ⟨j, z, y, _, hy⟩ := isImagePartitionRegularGaussian_iff.mp hA r hr c
    refine ⟨j, y, fun a ↦ ⟨(hy a).1, (hy a).2.1⟩,
      (hK_ker _).mpr ⟨fun b ↦ algebraMap _ F (z b), ?_⟩⟩
    funext a; simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, F] using (hy a).2.2
  obtain ⟨y, hy_mem, hy_sol⟩ :=
    Matrix.satisfiesColumnsCondition_iff_exists_sol_in_echelonSkeleton_stdBasis.mp hK_cc
  let E : Matrix (Fin u) (Fin u) F := Matrix.of fun i r ↦ y i r
  have hE_col : ∀ r : Fin u, ∃ c : Fin v → F, A.mulVec c = E.col r := fun r ↦
    (hK_ker (E.col r)).mp
      (by ext i; simpa [Matrix.mulVec, dotProduct, E] using congrFun (hy_sol i) r)
  choose c hc using hE_col
  let C₀ : Matrix (Fin v) (Fin u) F := Matrix.of fun j r ↦ c r j
  have hAC₀ : A * C₀ = E := by
    ext i r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, C₀] using congrFun (hc r) i
  obtain ⟨d₁, C₁, hd₁_pos, hd₁⟩ := exists_pos_nat_smul_entries_gaussianInt C₀
  obtain ⟨d₂, E₂, hd₂_pos, hd₂⟩ := exists_pos_nat_smul_entries_gaussianInt E
  let d : ℕ := d₁ * d₂
  let B : Matrix (Fin u) (Fin u) GaussianInt := (d₁ : GaussianInt) • E₂
  let C : Matrix (Fin v) (Fin u) GaussianInt := (d₂ : GaussianInt) • C₁
  have hC_cast : ∀ j r, algebraMap GaussianInt F (C j r) = (d : F) * C₀ j r := fun j r ↦ by
    simp only [C, d, F, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast, ← hd₁ j r,
      Nat.cast_mul]; ring
  have hB_cast : ∀ i r, algebraMap GaussianInt F (B i r) = (d : F) * E i r := fun i r ↦ by
    simp only [B, d, F, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast, ← hd₂ i r,
      Nat.cast_mul]; ring
  refine ⟨d, B, C, Nat.mul_pos hd₁_pos hd₂_pos, fun t ↦ ?_, fun i ↦ ?_⟩
  · ext i; simp only [mulVecGaussian_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
    have h1 : ∑ j : Fin v, A i j * ∑ r : Fin u,
          algebraMap GaussianInt F (C j r) * algebraMap GaussianInt F (t r) =
        ∑ r : Fin u, ((d : F) * (A * C₀) i r) * algebraMap GaussianInt F (t r) := by
      simp_rw [hC_cast, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hAC₀]; exact Finset.sum_congr rfl fun r _ ↦ by rw [← hB_cast i r]
  · obtain ⟨r, hlead, hyir⟩ :=
      Combinatorics.exists_leadingEntry_of_mem_echelonSkeleton_stdBasis (hy_mem i)
    have hlt_zero := (Combinatorics.leadingEntry_eq_some_iff.mp hlead).2
    refine ⟨r, IsFractionRing.injective GaussianInt F ?_,
      fun s hs ↦ IsFractionRing.injective GaussianInt F ?_⟩
    · rw [hB_cast i r, map_natCast]; change (d : F) * y i r = (d : F); rw [hyir, mul_one]
    · rw [hB_cast i s, map_zero]; change (d : F) * y i s = 0; rw [hlt_zero s hs, mul_zero]

/-! ### 3. Inductive Hales-Jewett and Hindman Lifting Along First-Entries Matrices -/

private lemma exists_ultrafilter_of_forall_mem {u m : ℕ}
    (B : Matrix (Fin u) (Fin m) GaussianInt) (q : Ultrafilter GaussianInt)
    (hcomb : ∀ Q ∈ q, ∃ t : Fin m → GaussianInt, ∀ i : Fin u, (B.mulVec t) i ∈ Q) :
    ∃ r : Ultrafilter (Fin m → GaussianInt),
      ∀ i : Fin u, r.map (fun t ↦ (B.mulVec t) i) = q := by
  let S : Set GaussianInt → Set (Fin m → GaussianInt) :=
    fun Q ↦ {t : Fin m → GaussianInt | ∀ i : Fin u, (B.mulVec t) i ∈ Q}
  let fb : FilterBasis (Fin m → GaussianInt) :=
    { sets := S '' q.sets
      nonempty := ⟨S Set.univ, ⟨Set.univ, Filter.univ_mem, rfl⟩⟩
      inter_sets := by
        rintro _ _ ⟨Q₁, hQ₁, rfl⟩ ⟨Q₂, hQ₂, rfl⟩
        exact ⟨S (Q₁ ∩ Q₂), ⟨Q₁ ∩ Q₂, Filter.inter_mem hQ₁ hQ₂, rfl⟩,
          fun t ht ↦ ⟨fun i ↦ (ht i).1, fun i ↦ (ht i).2⟩⟩ }
  have _ : fb.filter.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hsub⟩ :=
      fb.mem_filter_iff.mp (hbot ▸ Filter.empty_mem_iff_bot.mpr rfl)
    exact let ⟨t, ht⟩ := hcomb Q hQ; hsub ht
  refine ⟨Ultrafilter.of fb.filter, fun i ↦ Ultrafilter.eq_of_le fun Q hQ ↦
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset
      (Ultrafilter.of_le fb.filter (fb.mem_filter_of_mem ⟨Q, hQ, rfl⟩)) fun t ht ↦ ht i)⟩

/-- Every minimal additive idempotent `q` of `Ultrafilter GaussianInt` lifts coordinatewise along
any integer first-entries matrix `B : Matrix (Fin u) (Fin m) GaussianInt` with uniform positive
leading entry `d` to a minimal additive idempotent of `Ultrafilter (Fin m → GaussianInt)`. -/
theorem diag_mem_range_tildePhi_of_firstEntries {u m d : ℕ} (hd : 0 < d)
    {B : Matrix (Fin u) (Fin m) GaussianInt}
    (hB : ∀ i : Fin u, ∃ r : Fin m, B i r = (d : GaussianInt) ∧ ∀ s : Fin m, s < r → B i s = 0)
    {q : Ultrafilter GaussianInt} (hq : AddSemigroup.IsMinimalIdempotentElem q) :
    ∃ p : Ultrafilter (Fin m → GaussianInt),
      AddSemigroup.IsMinimalIdempotentElem p ∧ tildePhi B p = fun _ ↦ q := by
  classical
  have hd_ne : (d : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  obtain ⟨hqK, hq_idem⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq
  induction m generalizing u with
  | zero =>
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · obtain ⟨p, hp⟩ := AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative
        (S := Ultrafilter (Fin 0 → GaussianInt))
      exact ⟨p, hp, funext fun i ↦ Fin.elim0 i⟩
    · exact Fin.elim0 (hB ⟨0, hu⟩).choose
  | succ m ih =>
    have hrow_dichot : ∀ i : Fin u, B i 0 = (d : GaussianInt) ∨ B i 0 = 0 := fun i ↦
      let ⟨r, hr_eq, hr_lt⟩ := hB i
      (Fin.eq_zero_or_eq_succ r).elim (fun h0 ↦ Or.inl (h0 ▸ hr_eq))
        fun ⟨r', hr'⟩ ↦ Or.inr (hr_lt 0 (hr' ▸ Fin.succ_pos r'))
    let eZ : {i : Fin u // B i 0 = 0} ≃ Fin (Fintype.card {i : Fin u // B i 0 = 0}) :=
      Fintype.equivFin _
    let B' : Matrix (Fin (Fintype.card {i : Fin u // B i 0 = 0})) (Fin m) GaussianInt :=
      Matrix.of fun a s ↦ B (eZ.symm a).1 s.succ
    have hB' : ∀ a, ∃ r : Fin m, B' a r = (d : GaussianInt) ∧ ∀ s < r, B' a s = 0 := fun a ↦ by
      obtain ⟨r, hr_eq, hr_lt⟩ := hB (eZ.symm a).1
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · exact absurd ((eZ.symm a).2.symm.trans hr_eq) hd_ne.symm
      · exact ⟨r', hr_eq, fun s hs ↦ hr_lt s.succ (Fin.succ_lt_succ_iff.mpr hs)⟩
    obtain ⟨p', hp', hp'_map⟩ := ih hB'
    have hp'_zero : ∀ (i : Fin u), B i 0 = 0 →
        p'.map (fun x : Fin m → GaussianInt ↦ ∑ s : Fin m, B i s.succ * x s) = q := fun i hi ↦ by
      have ha := congrFun hp'_map (eZ ⟨i, hi⟩)
      rw [tildePhi_apply] at ha; simpa [B', Matrix.mulVec, dotProduct] using ha
    have hcomb : ∀ Q ∈ q, ∃ t : Fin (m + 1) → GaussianInt, ∀ i : Fin u, (B.mulVec t) i ∈ Q := by
      intro Q hQ
      let P : Set GaussianInt := Q ∩ {w : GaussianInt | (d : GaussianInt) ∣ w}
      have hPq : P ∈ q := Filter.inter_mem hQ (dvd_mem_of_isIdempotentElem hd_ne hq_idem)
      obtain ⟨G, hG_ne, hT_thick⟩ := Set.isAddPiecewiseSyndeticSet_iff.mp
        (Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨q, hqK, hPq⟩)
      let U₀ := {i : Fin u // B i 0 = (d : GaussianInt)}
      have _ : Nonempty {g : GaussianInt // g ∈ G} := hG_ne.to_subtype
      obtain ⟨ι, hι_fin, hHJ⟩ :=
        Combinatorics.Line.exists_mono_in_high_dimension (Option U₀) {g : GaussianInt // g ∈ G}
      let _ : Fintype ι := hι_fin
      let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let S_tail : Set (Fin m → GaussianInt) :=
        {x | ∀ i : Fin u, B i 0 = 0 → (∑ s : Fin m, B i s.succ * x s) ∈ Q}
      have hS_tail : S_tail ∈ p' := Filter.mem_of_superset
        ((Filter.biInter_finset_mem (Finset.univ.filter fun i : Fin u ↦ B i 0 = 0)).mpr
          fun i hi ↦ Ultrafilter.mem_map.mp (hp'_zero i (Finset.mem_filter.mp hi).2 ▸ hQ))
        fun x hx i hi ↦ Set.mem_iInter₂.mp hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      obtain ⟨x_seq, hx_fs⟩ := Hindman.exists_FS_of_large p' hp'.add_self S_tail hS_tail
      let x_ι : ι → (Fin m → GaussianInt) := fun k ↦ x_seq.get (eι k).1
      let term : Option U₀ → (Fin m → GaussianInt) → GaussianInt
        | none, _ => 0
        | some i, v => ∑ s : Fin m, B i.1 s.succ * v s
      let ev : (ι → Option U₀) → GaussianInt := fun w ↦ ∑ k : ι, term (w k) (x_ι k)
      obtain ⟨z₀, hz₀⟩ := Set.isAddThickSet_iff.mp hT_thick (Finset.univ.image ev)
      have hcol_ex : ∀ w : ι → Option U₀,
          ∃ g : {g : GaussianInt // g ∈ G}, (g : GaussianInt) + (ev w + z₀) ∈ P := fun w ↦
        let ⟨g, hgG, hgP⟩ := Set.mem_iUnion₂.mp
          (hz₀ (ev w) (Finset.mem_image_of_mem ev (Finset.mem_univ w)))
        ⟨⟨g, hgG⟩, Set.mem_leftAddPreimageSet_iff.mp hgP⟩
      choose C hC using hcol_ex
      obtain ⟨l, g₀, hg₀⟩ := hHJ C
      let W : Finset ι := Finset.univ.filter (fun k : ι ↦ l.idxFun k = none)
      let Wc : Finset ι := Finset.univ.filter (fun k : ι ↦ l.idxFun k ≠ none)
      have hW_ne : W.Nonempty :=
        let ⟨k₀, hk₀⟩ := l.proper; ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
      have hW_disj : Disjoint W Wc := Finset.disjoint_left.mpr fun k h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hW_union : W ∪ Wc = Finset.univ := by
        ext k; by_cases hk : l.idxFun k = none <;> simp [W, Wc, hk]
      have hev_line : ∀ a : Option U₀, ev (l a) =
          (∑ k ∈ W, term a (x_ι k)) + ∑ k ∈ Wc, term (l none k) (x_ι k) := fun a ↦ by
        dsimp only [ev]; rw [← hW_union, Finset.sum_union hW_disj]; congr 1
        · exact Finset.sum_congr rfl fun k hk ↦ by
            rw [l.apply_none a k (Finset.mem_filter.mp hk).2]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          cases hidx : l.idxFun k with
          | none => exact absurd hidx (Finset.mem_filter.mp hk).2
          | some _ => rw [l.apply_some hidx, l.apply_some hidx]
      let fixedSum : GaussianInt :=
        (g₀ : GaussianInt) + ((∑ k ∈ Wc, term (l none k) (x_ι k)) + z₀)
      have hnone_P : fixedSum ∈ P := by
        have h0 := hC (l none); rw [hg₀ none, hev_line none] at h0
        simpa [term, fixedSum] using h0
      obtain ⟨t₀, ht₀⟩ := hnone_P.2
      let t' : Fin m → GaussianInt := ∑ k ∈ W, x_ι k
      have ht'_fs : Hindman.FS x_seq t' :=
        let emb : ι ↪ ℕ := ⟨fun k ↦ (eι k).1, fun k₁ k₂ h ↦ eι.injective (Fin.ext h)⟩
        Hindman.fs_iff_exists_finsetSum.mpr ⟨W.map emb, hW_ne.map, Finset.sum_map W emb x_seq.get⟩
      refine ⟨Fin.cons t₀ t', fun i ↦ ?_⟩
      rw [show (B.mulVec (Fin.cons t₀ t')) i = B i 0 * t₀ + ∑ s : Fin m, B i s.succ * t' s by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]]
      rcases hrow_dichot i with hi_d | hi_0
      · let i₀ : U₀ := ⟨i, hi_d⟩
        have hsome_P := hC (l (some i₀))
        rw [hg₀ (some i₀), hev_line (some i₀)] at hsome_P
        have hterm_sum : ∑ k ∈ W, term (some i₀) (x_ι k) = ∑ s : Fin m, B i s.succ * t' s := by
          dsimp [term, t']; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_apply, Finset.mul_sum]
        rw [hterm_sum, show (g₀ : GaussianInt) +
              (((∑ s : Fin m, B i s.succ * t' s) + ∑ k ∈ Wc, term (l none k) (x_ι k)) + z₀) =
            fixedSum + ∑ s : Fin m, B i s.succ * t' s by dsimp [fixedSum]; ring, ht₀] at hsome_P
        rw [hi_d]; exact hsome_P.1
      · rw [hi_0, zero_mul, zero_add]; exact hx_fs t' ht'_fs i hi_0
    obtain ⟨r₀, hr₀⟩ := exists_ultrafilter_of_forall_mem B q hcomb
    obtain ⟨p, hp, hp_map⟩ := exists_minimalIdempotent_lift_pi ⟨B.mulVec, Matrix.mulVec_add B⟩
      (fun _ ↦ hqK) (fun _ ↦ hq_idem) ⟨r₀, hr₀⟩
    exact ⟨p, hp, funext fun i ↦ (tildePhi_apply B p i).trans (hp_map i)⟩

/-! ### 4. Minimal-Idempotent Lifting and Central Preservation for IPR Matrices -/

/-- Every minimal additive idempotent `q` of `Ultrafilter GaussianInt` lifts along any image
partition regular `ℤ[i]`-matrix `A` to a minimal additive idempotent `p` of
`Ultrafilter (Fin v → GaussianInt)` satisfying `tildePhi A p = fun _ ↦ q`. -/
theorem exists_minimalIdempotent_lift_isIPRGaussian {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hA : IsImagePartitionRegularGaussian
      (A.map (algebraMap GaussianInt (FractionRing GaussianInt))))
    {q : Ultrafilter GaussianInt} (hq : AddSemigroup.IsMinimalIdempotentElem q) :
    ∃ p : Ultrafilter (Fin v → GaussianInt),
      AddSemigroup.IsMinimalIdempotentElem p ∧ tildePhi A p = fun _ ↦ q := by
  obtain ⟨d, B, C, hd, hABC, hB⟩ := exists_firstEntries_factorization_of_isIPRGaussian hA
  have hABC_int : ∀ (t : Fin u → GaussianInt) (i : Fin u),
      (A.mulVec (C.mulVec t)) i = (B.mulVec t) i := fun t i ↦ by
    apply IsFractionRing.injective GaussianInt (FractionRing GaussianInt)
    rw [← congrFun (hABC t) i, mulVecGaussian_apply, Matrix.mulVec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [map_mul]
  obtain ⟨p₀, _, hp₀_map⟩ := diag_mem_range_tildePhi_of_firstEntries hd hB hq
  have hr₀ : ∀ i : Fin u, (p₀.map C.mulVec).map (fun x ↦ (A.mulVec x) i) = q := fun i ↦ by
    have hi := congrFun hp₀_map i; rw [tildePhi_apply] at hi
    rw [Ultrafilter.map_map]; convert hi using 2; funext t; exact hABC_int t i
  obtain ⟨hqK, hq_idem⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq
  obtain ⟨p, hp, hp_map⟩ := exists_minimalIdempotent_lift_pi ⟨A.mulVec, Matrix.mulVec_add A⟩
    (fun _ ↦ hqK) (fun _ ↦ hq_idem) ⟨p₀.map C.mulVec, hr₀⟩
  exact ⟨p, hp, funext fun i ↦ (tildePhi_apply A p i).trans (hp_map i)⟩

private lemma proj_mem_minimalIdeal {v : ℕ} {p : Ultrafilter (Fin v → GaussianInt)}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter (Fin v → GaussianInt))) (j : Fin v) :
    p.map (fun x : Fin v → GaussianInt ↦ x j) ∈
      AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) := by
  let P : Matrix (Fin 1) (Fin v) GaussianInt := Matrix.of fun _ b ↦ if b = j then 1 else 0
  have hP : ∀ x : Fin v → GaussianInt, (P.mulVec x) 0 = x j := by
    simp [P, Matrix.mulVec, dotProduct]
  have hz : ∃ z : Fin v → GaussianInt, ∀ i : Fin 1, (P.mulVec z) i ≠ 0 :=
    ⟨fun _ ↦ 1, fun i ↦ by fin_cases i; simp [hP]⟩
  simpa [tildePhi_apply, hP] using image_minimalIdeal_tildePhi_subset hz ⟨p, hp, rfl⟩ 0

/-- Every image partition regular matrix `A` over `FractionRing GaussianInt` preserves central
sets on `GaussianInt`: for every member `Q` of a minimal additive idempotent ultrafilter `q` and
every norm bound `R`, there exist integer inputs `x` of norm strictly exceeding `R` in every
coordinate whose image under `A` lies in `(Q \ {0})^u`. -/
theorem isIPRGaussian_preserves_central {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A)
    {q : Ultrafilter GaussianInt} (hq : AddSemigroup.IsMinimalIdempotentElem q)
    {Q : Set GaussianInt} (hQ : Q ∈ q) (R : ℕ) :
    ∃ (x : Fin v → GaussianInt) (y : Fin u → GaussianInt),
      (∀ j : Fin v, (R : ℤ) < (x j).norm) ∧
      ∀ i : Fin u, y i ≠ 0 ∧ y i ∈ Q ∧
        mulVecGaussian A x i = algebraMap GaussianInt (FractionRing GaussianInt) (y i) := by
  let F := FractionRing GaussianInt
  obtain ⟨d, AZ, hd_pos, hdA⟩ := exists_pos_nat_smul_entries_gaussianInt A
  have hd_ne : (d : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hAZ_eq : AZ.map (algebraMap GaussianInt F) = (d : F) • A := by
    ext i j; simpa [F] using (hdA i j).symm
  let q' : Ultrafilter GaussianInt := q.map ((d : GaussianInt) * ·)
  have hq' : AddSemigroup.IsMinimalIdempotentElem q' :=
    (map_mul_isMinimalIdempotentElem_iff hd_ne).mpr hq
  obtain ⟨hqK, _⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq
  let Q' : Set GaussianInt := ((d : GaussianInt) * ·) '' (Q ∩ {w : GaussianInt | w ≠ 0})
  have hQ' : Q' ∈ q' := Ultrafilter.mem_map.mpr <| Filter.mem_of_superset
    (Filter.inter_mem hQ (compl_singleton_zero_mem_of_mem_minimalIdeal hqK))
    fun w hw ↦ ⟨w, hw, rfl⟩
  obtain ⟨p, hp, hp_map⟩ :=
    exists_minimalIdempotent_lift_isIPRGaussian (hAZ_eq ▸ hA.smul_pos hd_pos) hq'
  obtain ⟨hpK, _⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp
  have hnorm_mem : {x : Fin v → GaussianInt | ∀ j : Fin v, (R : ℤ) < (x j).norm} ∈ p :=
    Filter.mem_of_superset ((Filter.biInter_finset_mem Finset.univ).mpr fun j _ ↦
      Ultrafilter.mem_map.mp (norm_gt_mem_of_mem_minimalIdeal (proj_mem_minimalIdeal hpK j) R))
      fun x hx j ↦ Set.mem_iInter₂.mp hx j (Finset.mem_univ j)
  have himg_mem : {x : Fin v → GaussianInt | ∀ i : Fin u, (AZ.mulVec x) i ∈ Q'} ∈ p :=
    Filter.mem_of_superset ((Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ by
      have hi := congrFun hp_map i; rw [tildePhi_apply] at hi
      exact Ultrafilter.mem_map.mp (hi.symm ▸ hQ'))
      fun x hx i ↦ Set.mem_iInter₂.mp hx i (Finset.mem_univ i)
  obtain ⟨x, hx_norm, hx_img⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hnorm_mem himg_mem)
  choose y hy_mem hy_eq using fun i : Fin u ↦ hx_img i
  refine ⟨x, y, hx_norm, fun i ↦ ⟨(hy_mem i).2, (hy_mem i).1, ?_⟩⟩
  apply mul_left_cancel₀ (a := (d : F)) (Nat.cast_ne_zero.mpr hd_pos.ne')
  rw [show (d : F) * mulVecGaussian A x i = algebraMap GaussianInt F ((AZ.mulVec x) i) from by
    simp only [mulVecGaussian_apply, Finset.mul_sum, Matrix.mulVec, dotProduct, map_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hdA i j],
    ← hy_eq i, map_mul, map_natCast]

/-! ### 5. Schur Witness and Thick Preimages Under Image Partition Regular Matrices -/

/-- The `3 × 2` Schur matrix `![![1, 0], ![0, 1], ![1, 1]]` over `FractionRing GaussianInt` is
image partition regular on `ℤ[i] \ {0}`. -/
theorem isImagePartitionRegularGaussian_schur :
    IsImagePartitionRegularGaussian
      (Matrix.of ![![(1 : FractionRing GaussianInt), 0], ![0, 1], ![1, 1]]) := by
  rw [isImagePartitionRegularGaussian_iff]; intro k _ c
  let S : Set (Set ℕ+) := Set.range fun j : Fin k ↦ {n : ℕ+ | c (n : GaussianInt) = j}
  have hcov : (⊤ : Set ℕ+) ⊆ ⋃₀ S := fun n _ ↦
    ⟨{m : ℕ+ | c (m : GaussianInt) = c (n : GaussianInt)}, ⟨c (n : GaussianInt), rfl⟩, rfl⟩
  obtain ⟨_, ⟨j, rfl⟩, a, ha⟩ := Hindman.exists_FS_of_finite_cover S (Set.finite_range _) hcov
  let n₀ : ℕ+ := a.head; let n₁ : ℕ+ := a.tail.head
  let z₀ : GaussianInt := (n₀ : ℕ); let z₁ : GaussianInt := (n₁ : ℕ)
  refine ⟨j, ![z₀, z₁], ![z₀, z₁, z₀ + z₁], fun b ↦ ?_, fun i ↦ ?_⟩
  · fin_cases b <;> exact Nat.cast_ne_zero.mpr (PNat.ne_zero _)
  · fin_cases i
    · exact ⟨Nat.cast_ne_zero.mpr n₀.ne_zero, ha n₀ (Hindman.FS.head a),
        by simp [mulVecGaussian_apply, Fin.sum_univ_two, z₀]⟩
    · exact ⟨Nat.cast_ne_zero.mpr n₁.ne_zero,
        ha n₁ (Hindman.FS.of_tail a n₁ (Hindman.FS.head a.tail)),
        by simp [mulVecGaussian_apply, Fin.sum_univ_two, z₁]⟩
    · refine ⟨Nat.cast_ne_zero.mpr (by exact_mod_cast (n₀ + n₁).ne_zero), ?_,
        by simp [mulVecGaussian_apply, Fin.sum_univ_two, z₀, z₁]⟩
      have hcast : z₀ + z₁ = ((n₀ + n₁ : ℕ+) : GaussianInt) := by simp [z₀, z₁, PNat.add_coe]
      exact hcast ▸ ha (n₀ + n₁) (Hindman.FS.cons a n₁ (Hindman.FS.head a.tail))

/-- For every image partition regular matrix `A : Matrix (Fin u) (Fin v) GaussianInt` and every
additively thick subset `C` of `GaussianInt`, the coordinatewise nonzero preimage
`{z : Fin v → GaussianInt | (∀ b, z b ≠ 0) ∧ ∀ a, (A.mulVec z) a ∈ C}` is additively thick in
`Fin v → GaussianInt`. -/
theorem thick_preimage_of_isIPRGaussian {u v : ℕ} {A : Matrix (Fin u) (Fin v) GaussianInt}
    (hA : IsImagePartitionRegularGaussian
      (A.map (algebraMap GaussianInt (FractionRing GaussianInt))))
    {C : Set GaussianInt} (hC : C.IsAddThickSet) :
    {z : Fin v → GaussianInt |
      (∀ b : Fin v, z b ≠ 0) ∧ ∀ a : Fin u, (A.mulVec z) a ∈ C}.IsAddThickSet := by
  obtain ⟨L, hL, hLC⟩ := Set.isAddThickSet_iff_exists_isMinimalLeftIdeal_subset.mp hC
  have hLM := AddSemigroup.isMinimalLeftIdeal_multiplicative_iff.mpr hL
  obtain ⟨eM, heM_L, heM_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hLM
  have hp : AddSemigroup.IsMinimalIdempotentElem eM.toAdd :=
    AddSemigroup.isMinimalIdempotentElem_multiplicative_iff.mp
      (Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hLM heM_L heM_idem)
  obtain ⟨q, hq, hq_map⟩ := exists_minimalIdempotent_lift_isIPRGaussian hA hp
  obtain ⟨hqK, _⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq
  refine isAddThickSet_iff_exists_isLeftIdeal_subset_closure.mpr ⟨Set.range (· + q),
    ⟨⟨q + q, q, rfl⟩, by rintro s _ ⟨r, rfl⟩; exact ⟨s + r, add_assoc s r q⟩⟩, ?_⟩
  rintro _ ⟨r, rfl⟩; rw [mem_closure_pure_image_iff]
  have hcoord : ∀ a : Fin u, {z : Fin v → GaussianInt | (A.mulVec z) a ∈ C} ∈ r + q := fun a ↦ by
    have hmap_eq : (r + q).map (fun z ↦ (A.mulVec z) a) = tildePhi A r a + eM.toAdd := by
      rw [← tildePhi_apply, congrFun (tildePhi_add A r q) a, Pi.add_apply, congrFun hq_map a]
    exact Ultrafilter.mem_map.mp (hmap_eq ▸ hLC (hL.isLeftIdeal.add_mem (tildePhi A r a) heM_L))
  exact Filter.mem_of_superset
    (Filter.inter_mem (nonzero_vec_mem_of_mem_minimalIdeal
        (AddSemigroup.isTwoSidedIdeal_minimalIdeal.add_left r hqK))
      ((Filter.biInter_finset_mem Finset.univ).mpr fun a _ ↦ hcoord a))
    fun z ⟨hz0, hzC⟩ ↦ ⟨hz0, fun a ↦ Set.mem_iInter₂.mp hzC a (Finset.mem_univ a)⟩

/-- Non-degenerate intended-domain witness for `thick_preimage_of_isIPRGaussian` on the `3 × 2`
Schur matrix `![![1, 0], ![0, 1], ![1, 1]]` and the proper thick subset
`{z : GaussianInt | z ≠ 0} ≠ Set.univ`. -/
theorem thick_preimage_schur_witness :
    let A : Matrix (Fin 3) (Fin 2) GaussianInt := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let C : Set GaussianInt := {z : GaussianInt | z ≠ 0}
    IsImagePartitionRegularGaussian (A.map (algebraMap GaussianInt (FractionRing GaussianInt))) ∧
    C.IsAddThickSet ∧ C ≠ Set.univ ∧
    {z : Fin 2 → GaussianInt |
      (∀ b : Fin 2, z b ≠ 0) ∧ ∀ a : Fin 3, (A.mulVec z) a ∈ C}.IsAddThickSet ∧
    {z : Fin 2 → GaussianInt |
      (∀ b : Fin 2, z b ≠ 0) ∧ ∀ a : Fin 3, (A.mulVec z) a ∈ C} ≠ Set.univ := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) GaussianInt := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  have hA_ipr : IsImagePartitionRegularGaussian
      (A.map (algebraMap GaussianInt (FractionRing GaussianInt))) :=
    (show A.map (algebraMap GaussianInt (FractionRing GaussianInt)) =
        Matrix.of ![![(1 : FractionRing GaussianInt), 0], ![0, 1], ![1, 1]] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]) ▸ isImagePartitionRegularGaussian_schur
  have hC_thick : ({z : GaussianInt | z ≠ 0} : Set GaussianInt).IsAddThickSet :=
    Set.isAddThickSet_iff.mpr fun F ↦ by
      let m : ℕ := F.sup (fun w : GaussianInt ↦ w.re.natAbs) + 1
      refine ⟨(m : GaussianInt), fun w hw hzero ↦ ?_⟩
      have := congrArg Zsqrtd.re hzero
      have := Finset.le_sup (f := fun u : GaussianInt ↦ u.re.natAbs) hw; simp at *; omega
  refine ⟨hA_ipr, hC_thick, fun h ↦ (h ▸ Set.mem_univ (0 : GaussianInt)) rfl,
    thick_preimage_of_isIPRGaussian hA_ipr hC_thick,
    fun h ↦ ((h ▸ Set.mem_univ (0 : Fin 2 → GaussianInt)).1 0) rfl⟩

end Papers.arxiv_2010_10305
