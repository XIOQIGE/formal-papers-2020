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

public import Papers.arxiv_2009_02140.EffectiveSimplex
public import Papers.arxiv_2009_02140.SimplexStructure
public import Papers.arxiv_2009_02140.SmallSumsets

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multivariate Cone Generating Series and Two-Dimensional Examples (Section 7)

This module formalizes the character-weighted cone generating series identity for $(d + 2)$-element
decompositions in $\mathbb{Z}^d$ and verifies the two concrete planar examples from Section 7 of
Michael J. Curran and Leo Goldmakher, *Khovanskii's Theorem and Effective Results on Sumset
Structure* (`arXiv:2009.02140`), under standard Lean axioms:

1. The non-simplicial quadrilateral $A = \{(0, 0), (-1, 1), (1, 2), (4, 0)\} \subseteq \mathbb{Z}^2$
   with normalized volume $11$, univariate series $(1 - X)^4 \mathcal{C}_A(X) = 1 - X^{11}$, and
   trivariate structural generating series Eq. (29) with numerator $1 - x^4 y^8 X^{11}$.
2. The non-unimodular $2$-simplex $B = \{(0, 0), (1, 2), (2, 1), (3, 1)\} \subseteq \mathbb{Z}^2$
   with interior lattice point $(2, 1)$, normalized volume $5$, trivariate structural generating
   series Eq. (30) with numerator $1 - x^{10} y^5 X^5$, and joint instantiation of
   Theorems 1.1, 1.2, 1.3, and 1.4.

## Main declarations

- `Papers.arxiv_2009_02140.weightedConeGenSeries`,
  `Papers.arxiv_2009_02140.planarConeGenSeries`,
  `Papers.arxiv_2009_02140.mul_weightedConeGenSeries_insert`: multivariate cone generating series
  and exact rational identity for $(d + 2)$-element decompositions.
- `Papers.arxiv_2009_02140.sec7QuadExample`,
  `Papers.arxiv_2009_02140.sec7QuadExample_props`,
  `Papers.arxiv_2009_02140.planarConeGenSeries_sec7QuadExample`: planar non-simplicial
  quadrilateral example and Eq. (29).
- `Papers.arxiv_2009_02140.sec7SimplexExample`,
  `Papers.arxiv_2009_02140.sec7SimplexExample_props`,
  `Papers.arxiv_2009_02140.planarConeGenSeries_sec7SimplexExample`,
  `Papers.arxiv_2009_02140.sec7SimplexExample_joint_theorems`: planar non-unimodular simplicial
  example, Eq. (30), and joint non-vacuity witness for Theorems 1.1–1.4.

## Source correspondence

- Section 7 and Eq. (29): `weightedConeGenSeries`, `planarConeGenSeries`,
  `mul_weightedConeGenSeries_insert`, `sec7QuadExample`, `sec7QuadExample_props`,
  `planarConeGenSeries_sec7QuadExample`.
- Eq. (30): `sec7SimplexExample`, `sec7SimplexExample_props`,
  `planarConeGenSeries_sec7SimplexExample`, `sec7SimplexExample_joint_theorems`.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise Polynomial

/-! ### 1. Character-Weighted Cone Generating Series for $(d + 2)$-Element Sets -/

/-- The formal power series $\sum_{h \ge 0} \left(\sum_{\bm{p} \in hA} w(\bm{p})\right) X^h$
weighting each lattice point of $hA$ by $w : \mathbb{Z}^d \to R$. -/
def weightedConeGenSeries {d : ℕ} {R : Type*} [CommRing R] (wgt : (Fin d → ℤ) → R)
    (A : Finset (Fin d → ℤ)) : PowerSeries R :=
  PowerSeries.mk fun h ↦ ∑ p ∈ h • A, wgt p

/-- Definitional characterization of `weightedConeGenSeries`. -/
theorem weightedConeGenSeries_def {d : ℕ} {R : Type*} [CommRing R] (wgt : (Fin d → ℤ) → R)
    (A : Finset (Fin d → ℤ)) :
    weightedConeGenSeries wgt A = PowerSeries.mk fun h ↦ ∑ p ∈ h • A, wgt p := by rfl

/-- Coefficient $h$ of `weightedConeGenSeries wgt A`. -/
@[simp] theorem coeff_weightedConeGenSeries {d : ℕ} {R : Type*} [CommRing R]
    (wgt : (Fin d → ℤ) → R) (A : Finset (Fin d → ℤ)) (h : ℕ) :
    PowerSeries.coeff h (weightedConeGenSeries wgt A) = ∑ p ∈ h • A, wgt p :=
  PowerSeries.coeff_mk h _

/-- The planar cone generating series $\mathcal{C}_A(x, y, X) = \sum_{h \ge 0}
\left(\sum_{(a, b) \in hA} x^a y^b\right) X^h$ for units $x, y \in R^\times$. -/
def planarConeGenSeries {R : Type*} [CommRing R] (x y : Rˣ)
    (A : Finset (Fin 2 → ℤ)) : PowerSeries R :=
  weightedConeGenSeries (fun p ↦ ((x ^ p 0 : Rˣ) : R) * ((y ^ p 1 : Rˣ) : R)) A

/-- Definitional characterization of `planarConeGenSeries`. -/
theorem planarConeGenSeries_def {R : Type*} [CommRing R] (x y : Rˣ)
    (A : Finset (Fin 2 → ℤ)) :
    planarConeGenSeries x y A =
      weightedConeGenSeries (fun p ↦ ((x ^ p 0 : Rˣ) : R) * ((y ^ p 1 : Rˣ) : R)) A := by rfl

private lemma one_sub_C_mul_X_mul_geom {R : Type*} [CommRing R] (r : R) :
    (1 - PowerSeries.C r * PowerSeries.X) * PowerSeries.mk (fun n ↦ r ^ n) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ n => simp [PowerSeries.coeff_succ_X_mul, pow_succ']

private def simplexGrid (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun n ↦ ∑ i, n i ≤ k

private lemma mem_simplexGrid {d k : ℕ} {n : Fin d → ℕ} :
    n ∈ simplexGrid d k ↔ ∑ i, n i ≤ k := by
  simp only [simplexGrid, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h), h⟩⟩

private lemma mul_simplexGridSeries_eq_one {d : ℕ} {R : Type*} [CommRing R] (r : Fin d → R) :
    (1 - PowerSeries.X) * (∏ i : Fin d, (1 - PowerSeries.C (r i) * PowerSeries.X)) *
      PowerSeries.mk (fun k ↦ ∑ n ∈ simplexGrid d k, ∏ i : Fin d, r i ^ n i) = 1 := by
  induction d with
  | zero =>
    have hgrid : ∀ k, simplexGrid 0 k = {0} := fun k ↦ by
      ext n; rw [mem_simplexGrid, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim n 0, fun _ ↦ by simp⟩
    have hmk : PowerSeries.mk (fun k ↦ ∑ n ∈ simplexGrid 0 k, ∏ i : Fin 0, r i ^ n i) =
        PowerSeries.mk (fun _ ↦ (1 : R)) := by ext k; simp [hgrid k]
    rw [hmk]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simpa using one_sub_C_mul_X_mul_geom (1 : R)
  | succ d ih =>
    let G0 : PowerSeries R := PowerSeries.mk fun m ↦ r 0 ^ m
    let Ttail : PowerSeries R :=
      PowerSeries.mk fun m ↦ ∑ n ∈ simplexGrid d m, ∏ j : Fin d, r j.succ ^ n j
    have hdecomp : PowerSeries.mk
        (fun k ↦ ∑ n ∈ simplexGrid (d + 1) k, ∏ i : Fin (d + 1), r i ^ n i) = G0 * Ttail := by
      ext k
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [G0, Ttail, PowerSeries.coeff_mk, Finset.mul_sum]
      let lift : ℕ → (Fin d → ℕ) → (Fin (d + 1) → ℕ) := fun m u ↦ Fin.cons m u
      have hpart : simplexGrid (d + 1) k =
          (Finset.range (k + 1)).biUnion fun m ↦ (simplexGrid d (k - m)).image (lift m) := by
        ext n; simp only [mem_simplexGrid, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        refine ⟨fun hn ↦ ?_, ?_⟩
        · rw [Fin.sum_univ_succ] at hn
          refine ⟨n 0, by omega, Fin.tail n, ?_, Fin.cons_self_tail n⟩
          change ∑ j : Fin d, n j.succ ≤ k - n 0; omega
        · rintro ⟨m, hm, u, hu, rfl⟩
          rw [Fin.sum_univ_succ]; simp only [lift, Fin.cons_zero, Fin.cons_succ]; omega
      have hdisj : Set.PairwiseDisjoint ↑(Finset.range (k + 1))
          (fun m ↦ (simplexGrid d (k - m)).image (lift m)) := by
        intro m₁ _ m₂ _ hne
        change Disjoint ((simplexGrid d (k - m₁)).image (lift m₁))
          ((simplexGrid d (k - m₂)).image (lift m₂))
        rw [Finset.disjoint_left]; intro n h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨u₂, _, heq⟩
        exact hne (by simpa [lift] using (congrArg (fun f ↦ f 0) heq).symm)
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_image fun _ _ _ _ heq ↦ Fin.cons_right_injective (α := fun _ ↦ ℕ) m heq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Fin.prod_univ_succ]; rfl
    rw [Fin.prod_univ_succ, hdecomp]
    calc (1 - PowerSeries.X) * ((1 - PowerSeries.C (r 0) * PowerSeries.X) *
          ∏ j : Fin d, (1 - PowerSeries.C (r j.succ) * PowerSeries.X)) * (G0 * Ttail)
        = ((1 - PowerSeries.C (r 0) * PowerSeries.X) * G0) *
            ((1 - PowerSeries.X) *
              (∏ j : Fin d, (1 - PowerSeries.C (r j.succ) * PowerSeries.X)) * Ttail) := by ring
      _ = 1 * 1 := by rw [one_sub_C_mul_X_mul_geom (r 0), ih (fun j ↦ r j.succ)]
      _ = 1 := one_mul 1

private lemma inf'_shiftedTruncatedCone_add_mul_eq {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)))
    {I : Finset ℕ} (hI : I.Nonempty) (j h : ℕ) :
    (I.inf' hI fun a ↦ shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h) =
      ((j + I.min' hI * quotientOrder v₀ B) • v₀ +
        (I.max' hI - I.min' hI) • coneInterGen v₀ B) +ᵥ
        truncatedCone B ((h : ℤ) - ((j + I.min' hI * quotientOrder v₀ B : ℕ) : ℤ) -
          ((I.max' hI - I.min' hI : ℕ) : ℤ) * (phaseTransitionH v₀ B : ℤ)) := by
  set N := quotientOrder v₀ B
  have hN : 0 < N := quotientOrder_pos v₀ hB
  let f : ℕ → ℕ := fun a ↦ j + a * N
  have hf_mono : StrictMono f := fun a₁ a₂ hlt ↦
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt hN) j
  let J : Finset ℕ := I.image f
  have hJ : J.Nonempty := hI.image f
  have hinf_eq : (I.inf' hI fun a ↦ shiftedTruncatedCone v₀ B (f a) h) =
      J.inf' hJ (fun k ↦ shiftedTruncatedCone v₀ B k h) := by ext p; simp [J, Finset.mem_inf']
  have hmod : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≡ k₂ [MOD N] := fun k₁ hk₁ k₂ hk₂ ↦ by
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
    shiftedTruncatedCone_inter_add_mul hB]

private lemma wgt_nsmul {M R : Type*} [AddCommMonoid M] [CommRing R] {wgt : M → R}
    (hw0 : wgt 0 = 1) (hwadd : ∀ p q, wgt (p + q) = wgt p * wgt q) (x : M) (n : ℕ) :
    wgt (n • x) = wgt x ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, hw0]
  | succ n ih => rw [succ_nsmul, hwadd, ih, pow_succ]

/-- Multivariate cone generating-series identity for $(d + 2)$-element decompositions
$A = \{0, \bm{v}_0, \bm{v}_1, \dots, \bm{v}_d\}$: for any multiplicative weight
$w : \mathbb{Z}^d \to R$, $(1 - X)(1 - w(\bm{v}_0) X) \prod_i (1 - w(\bm{v}_i) X)
\mathcal{C}_A(w; X) = 1 - w(\bm{w}) X^H$. -/
theorem mul_weightedConeGenSeries_insert {d : ℕ} {R : Type*} [CommRing R]
    (wgt : (Fin d → ℤ) → R) (hw0 : wgt 0 = 1) (hwadd : ∀ p q, wgt (p + q) = wgt p * wgt q)
    (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C (wgt v₀) * PowerSeries.X) *
      (∏ i : Fin d, (1 - PowerSeries.C (wgt (B i)) * PowerSeries.X)) *
      weightedConeGenSeries wgt (insert 0 (insert v₀ (Finset.univ.image B))) =
      1 - PowerSeries.C (wgt (coneInterGen v₀ B)) * PowerSeries.X ^ phaseTransitionH v₀ B := by
  set N := quotientOrder v₀ B
  set H := phaseTransitionH v₀ B
  set w := coneInterGen v₀ B
  have hN : 0 < N := quotientOrder_pos v₀ hB
  have hNH : N ≤ H := quotientOrder_le_phaseTransitionH v₀ hB
  let T : PowerSeries R := PowerSeries.mk fun k ↦ ∑ p ∈ truncatedCone B (k : ℤ), wgt p
  let G0 : PowerSeries R := PowerSeries.mk fun k ↦ wgt v₀ ^ k
  have hT_eq :
      T = PowerSeries.mk (fun k ↦ ∑ n ∈ simplexGrid d k, ∏ i : Fin d, wgt (B i) ^ n i) := by
    ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have htc : truncatedCone B (k : ℤ) = (simplexGrid d k).image (fun n ↦ ∑ i, n i • B i) := by
      simp [truncatedCone_def, simplexGrid]
    have hinj : Function.Injective (fun n : Fin d → ℕ ↦ ∑ i, n i • B i) := fun n₁ n₂ heq ↦ by
      have hZ := @zsmul_basis_injective d B hB (fun i ↦ (n₁ i : ℤ)) (fun i ↦ (n₂ i : ℤ))
        (by simpa only [natCast_zsmul] using heq)
      ext i; exact_mod_cast congrFun hZ i
    rw [htc, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hprod : ∀ s : Finset (Fin d), wgt (∑ i ∈ s, n i • B i) = ∏ i ∈ s, wgt (B i) ^ n i := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [hw0]
      | insert i s his ih =>
        rw [Finset.sum_insert his, Finset.prod_insert his, hwadd, wgt_nsmul hw0 hwadd, ih]
    exact hprod Finset.univ
  have hT_inv : (1 - PowerSeries.X) *
      (∏ i : Fin d, (1 - PowerSeries.C (wgt (B i)) * PowerSeries.X)) * T = 1 := by
    rw [hT_eq]; exact mul_simplexGridSeries_eq_one (fun i ↦ wgt (B i))
  have hsum_vadd : ∀ (c : Fin d → ℤ) (U : Finset (Fin d → ℤ)),
      (∑ p ∈ c +ᵥ U, wgt p) = wgt c * ∑ p ∈ U, wgt p := fun c U ↦ by
    rw [Finset.vadd_finset_def,
      Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel (by simpa only [vadd_eq_add] using h),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [vadd_eq_add, hwadd]
  have hser_eq : weightedConeGenSeries wgt (insert 0 (insert v₀ (Finset.univ.image B))) =
      (1 - PowerSeries.C (wgt w) * PowerSeries.X ^ H) * (G0 * T) := by
    ext h
    rw [coeff_weightedConeGenSeries, nsmul_insert_eq_biUnion_mod_quotientOrder v₀ hB h,
      Finset.sum_biUnion (pairwiseDisjoint_biUnion_mod_quotientOrder v₀ B h)]
    have hres : ∀ j ∈ Finset.range N,
        (∑ p ∈ (residueQuotients N j h).biUnion
          (fun a ↦ shiftedTruncatedCone v₀ B (j + a * N) h), wgt p) =
        ∑ a ∈ residueQuotients N j h,
          (wgt v₀ ^ (j + a * N) * (∑ p ∈ truncatedCone B ((h : ℤ) - ((j + a * N : ℕ) : ℤ)), wgt p) -
            wgt w * wgt v₀ ^ (j + a * N) *
              ∑ p ∈ truncatedCone B ((h : ℤ) - ((j + a * N : ℕ) : ℤ) - (H : ℤ)), wgt p) := by
      intro j _
      by_cases hlt : h < j
      · have hQ : residueQuotients N j h = ∅ := by simp [residueQuotients_def, hlt]
        simp [hQ]
      · rw [Finset.inclusion_exclusion_sum_biUnion, Finset.univ_eq_attach]
        let q := (h - j) / N
        let L : ℕ := q + 1
        have hQ : residueQuotients N j h = Finset.range L := by
          simp [residueQuotients_def, hlt, L, q]
        let F : ℕ → ℕ → R := fun m M ↦
          wgt ((j + m * N) • v₀ + (M - m) • w) *
            ∑ p ∈ truncatedCone B ((h : ℤ) - ((j + m * N : ℕ) : ℤ) -
              ((M - m : ℕ) : ℤ) * (H : ℤ)), wgt p
        have hterm : (∑ I ∈ ((residueQuotients N j h).powerset.filter Finset.Nonempty).attach,
            (-1 : ℤ) ^ (#I.1 + 1) •
              ∑ p ∈ I.1.inf' (Finset.mem_filter.mp I.2).2
                (fun a ↦ shiftedTruncatedCone v₀ B (j + a * N) h), wgt p) =
            ∑ I ∈ ((Finset.range L).powerset.filter Finset.Nonempty).attach,
              (-1 : ℤ) ^ (#I.1 + 1) •
                F (I.1.min' (Finset.mem_filter.mp I.2).2)
                  (I.1.max' (Finset.mem_filter.mp I.2).2) := by
          rw [hQ]; refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [inf'_shiftedTruncatedCone_add_mul_eq hB (Finset.mem_filter.mp I.2).2 j h, hsum_vadd]
        rw [hterm, alternating_sum_min'_max'_range L F, hQ]
        have htop_zero : F q (q + 1) = 0 := by
          dsimp only [F]
          have hdiv : h - j < N * (q + 1) := Nat.lt_mul_div_succ (h - j) hN
          have hdiv' : h - j < q * N + N := by rw [mul_comm, add_mul, one_mul] at hdiv; exact hdiv
          have hneg : (h : ℤ) - ((j + q * N : ℕ) : ℤ) - (((q + 1 - q : ℕ) : ℤ) * (H : ℤ)) < 0 := by
            rw [show q + 1 - q = 1 by omega, Nat.cast_one, one_mul]; push_cast; omega
          rw [truncatedCone_of_neg B hneg]; simp
        have hL1 : L - 1 = q := Nat.add_sub_cancel q 1
        have hsum_snd : ∑ a ∈ Finset.range q, F a (a + 1) = ∑ a ∈ Finset.range L, F a (a + 1) := by
          dsimp only [L]; rw [Finset.sum_range_succ, htop_zero, add_zero]
        rw [hL1, hsum_snd, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [F]
          rw [Nat.sub_self, zero_smul, add_zero, wgt_nsmul hw0 hwadd, Nat.cast_zero, zero_mul,
            sub_zero]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [F]
          rw [Nat.add_sub_cancel_left, one_smul, hwadd, wgt_nsmul hw0 hwadd, mul_comm (wgt v₀ ^ _),
            Nat.cast_one, one_mul]
    let S : ℕ → Finset ℕ := fun j ↦ (residueQuotients N j h).image (fun a ↦ j + a * N)
    let term : ℕ → R := fun k ↦
      wgt v₀ ^ k * (∑ p ∈ truncatedCone B ((h : ℤ) - (k : ℤ)), wgt p) -
        wgt w * wgt v₀ ^ k * ∑ p ∈ truncatedCone B ((h : ℤ) - (k : ℤ) - (H : ℤ)), wgt p
    have hsum_img : ∀ j ∈ Finset.range N,
        (∑ p ∈ (residueQuotients N j h).biUnion
          (fun a ↦ shiftedTruncatedCone v₀ B (j + a * N) h), wgt p) = ∑ k ∈ S j, term k := by
      intro j hj; rw [hres j hj, Finset.sum_image]
      intro a₁ _ a₂ _ heq; exact Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel heq)
    have hdisj_S : Set.PairwiseDisjoint ↑(Finset.range N) S := by
      intro j₁ hj₁ j₂ hj₂ hne; rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      change Disjoint (S j₁) (S j₂); rw [Finset.disjoint_left]; intro k hk₁ hk₂
      rcases Finset.mem_image.mp hk₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hk₂ with ⟨a₂, _, heq⟩
      have hm1 : (j₁ + a₁ * N) % N = j₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁]
      have hm2 : (j₂ + a₂ * N) % N = j₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₂]
      exact hne (hm1.symm.trans ((congrArg (· % N) heq.symm).trans hm2))
    have hbiU_S : (Finset.range N).biUnion S = Finset.range (h + 1) := by
      ext k; simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        mem_residueQuotients hN]
      refine ⟨by rintro ⟨j, _, a, hja, rfl⟩; omega, fun hk ↦ ?_⟩
      have hdiv : k % N + k / N * N = k := by rw [mul_comm]; exact Nat.mod_add_div k N
      exact ⟨k % N, Nat.mod_lt k hN, k / N, by omega, hdiv⟩
    rw [Finset.sum_congr rfl hsum_img, ← Finset.sum_biUnion hdisj_S, hbiU_S, Finset.sum_sub_distrib]
    have hcauchy : ∀ n : ℕ, PowerSeries.coeff n (G0 * T) =
        ∑ k ∈ Finset.range (n + 1),
          wgt v₀ ^ k * ∑ p ∈ truncatedCone B ((n : ℤ) - (k : ℤ)), wgt p := fun n ↦ by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [G0, T, PowerSeries.coeff_mk]
      rw [show ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega]
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', hcauchy h]
    congr 1
    split_ifs with hHh
    · rw [hcauchy (h - H), Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (by omega : h - H + 1 ≤ h + 1))]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc]
        congr 2
        have : ((h - H : ℕ) : ℤ) - (k : ℤ) = (h : ℤ) - (k : ℤ) - (H : ℤ) := by omega
        rw [this]
      · intro k hk hnot
        rw [Finset.mem_range] at hk hnot
        rw [truncatedCone_of_neg B (by omega)]; simp
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [truncatedCone_of_neg B (by omega)]; simp
  rw [hser_eq]
  calc (1 - PowerSeries.X) * (1 - PowerSeries.C (wgt v₀) * PowerSeries.X) *
        (∏ i : Fin d, (1 - PowerSeries.C (wgt (B i)) * PowerSeries.X)) *
        ((1 - PowerSeries.C (wgt w) * PowerSeries.X ^ H) * (G0 * T))
      = (1 - PowerSeries.C (wgt w) * PowerSeries.X ^ H) *
          ((1 - PowerSeries.C (wgt v₀) * PowerSeries.X) * G0) *
          ((1 - PowerSeries.X) *
            (∏ i : Fin d, (1 - PowerSeries.C (wgt (B i)) * PowerSeries.X)) * T) := by ring
    _ = (1 - PowerSeries.C (wgt w) * PowerSeries.X ^ H) * 1 * 1 := by
        rw [one_sub_C_mul_X_mul_geom (wgt v₀), hT_inv]
    _ = 1 - PowerSeries.C (wgt w) * PowerSeries.X ^ H := by ring

/-! ### 2. Planar Non-Simplicial Quadrilateral Example (Eq. (29)) -/

/-- The non-simplicial planar quadrilateral subset
$A = \{(0, 0), (-1, 1), (1, 2), (4, 0)\} \subseteq \mathbb{Z}^2$. -/
def sec7QuadExample : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![-1, 1], ![1, 2], ![4, 0]}

/-- Definitional characterization of `sec7QuadExample`. -/
theorem sec7QuadExample_def :
    sec7QuadExample = {![0, 0], ![-1, 1], ![1, 2], ![4, 0]} := by rfl

private lemma mem_simplexVertices_of_strict_max {A : Finset (Fin 2 → ℤ)} {a : Fin 2 → ℤ}
    (ha : a ∈ A) (c₀ c₁ : ℝ)
    (hmax : ∀ b ∈ A, b ≠ a → c₀ * (b 0 : ℝ) + c₁ * (b 1 : ℝ) < c₀ * (a 0 : ℝ) + c₁ * (a 1 : ℝ)) :
    a ∈ simplexVertices A := by
  rw [mem_simplexVertices]
  refine ⟨ha, intCast_mem_convexHullA ha, ?_⟩
  intro x hx y hy hopen
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ c₀ * p 0 + c₁ * p 1
      map_add' := fun p q ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r p ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle_hull : ∀ z ∈ convexHullA A, L z ≤ L (LatticePolytope.intCast a) := by
    intro z hz
    rw [convexHullA_def, LatticePolytope.mem_latticePolytope_iff_exists_weights] at hz
    rcases hz with ⟨w, hw0, hwsum, rfl⟩
    rw [map_sum]
    calc ∑ v : A, L (w v • LatticePolytope.intCast v.1)
        = ∑ v : A, w v * L (LatticePolytope.intCast v.1) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ v : A, w v * L (LatticePolytope.intCast a) := by
          refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 v)
          by_cases hva : v.1 = a
          · rw [hva]
          · exact (hmax v.1 v.2 hva).le
      _ = L (LatticePolytope.intCast a) := by rw [← Finset.sum_mul, hwsum, one_mul]
  have hstrict_hull : ∀ z ∈ convexHullA A, z ≠ LatticePolytope.intCast a →
      L z < L (LatticePolytope.intCast a) := by
    intro z hz hne
    rw [convexHullA_def, LatticePolytope.mem_latticePolytope_iff_exists_weights] at hz
    rcases hz with ⟨w, hw0, hwsum, rfl⟩
    have hex_ne : ∃ v : A, w v ≠ 0 ∧ v.1 ≠ a := by
      by_contra hall; push Not at hall; apply hne
      have hwa : ∀ v : A, v ≠ ⟨a, ha⟩ → w v = 0 := fun v hv ↦ by
        by_contra hwv; exact hv (Subtype.ext (hall v hwv))
      have hw_one : w ⟨a, ha⟩ = 1 := by
        rw [← hwsum, Fintype.sum_eq_single ⟨a, ha⟩ hwa]
      rw [Fintype.sum_eq_single ⟨a, ha⟩ (fun v hv ↦ by simp [hwa v hv]), hw_one, one_smul]
    rcases hex_ne with ⟨v₀, hwv₀, hv₀a⟩
    have hpos : 0 < w v₀ := lt_of_le_of_ne (hw0 v₀) (Ne.symm hwv₀)
    rw [map_sum]
    calc ∑ v : A, L (w v • LatticePolytope.intCast v.1)
        = ∑ v : A, w v * L (LatticePolytope.intCast v.1) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, smul_eq_mul]
      _ < ∑ v : A, w v * L (LatticePolytope.intCast a) := by
          refine Finset.sum_lt_sum (fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 v))
            ⟨v₀, Finset.mem_univ v₀, mul_lt_mul_of_pos_left (hmax v₀.1 v₀.2 hv₀a) hpos⟩
          by_cases hva : v.1 = a; · rw [hva]
          · exact (hmax v.1 v.2 hva).le
      _ = L (LatticePolytope.intCast a) := by rw [← Finset.sum_mul, hwsum, one_mul]
  rcases hopen with ⟨s, t, hs, ht, hst, hcomb⟩
  by_contra hxa
  have hLx : L x < L (LatticePolytope.intCast a) := hstrict_hull x hx hxa
  have hLy : L y ≤ L (LatticePolytope.intCast a) := hle_hull y hy
  have hLa : L (s • x + t • y) = L (LatticePolytope.intCast a) := congrArg L hcomb
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hLa
  have : s * L x + t * L y < (s + t) * L (LatticePolytope.intCast a) := by nlinarith
  rw [hst, one_mul] at this
  linarith

private lemma linearIndependent_fin2_int {b₀ b₁ : Fin 2 → ℤ}
    (hdet : b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0 ≠ 0) :
    LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (![b₀, b₁] i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LatticePolytope.intCast_apply] at h0 h1
  have hdetR : (b₀ 0 : ℝ) * (b₁ 1 : ℝ) - (b₀ 1 : ℝ) * (b₁ 0 : ℝ) ≠ 0 := by
    have : ((b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet
    push_cast at this; exact this
  have hc0 : c 0 * ((b₀ 0 : ℝ) * (b₁ 1 : ℝ) - (b₀ 1 : ℝ) * (b₁ 0 : ℝ)) = 0 := by
    linear_combination (b₁ 1 : ℝ) * h0 - (b₁ 0 : ℝ) * h1
  have hc1 : c 1 * ((b₀ 0 : ℝ) * (b₁ 1 : ℝ) - (b₀ 1 : ℝ) * (b₁ 0 : ℝ)) = 0 := by
    linear_combination -(b₀ 1 : ℝ) * h0 + (b₀ 0 : ℝ) * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdetR
  · exact (mul_eq_zero.mp hc1).resolve_right hdetR

private lemma sec7Quad_decomp :
    let v₀ : Fin 2 → ℤ := ![4, 0]
    let B : Fin 2 → Fin 2 → ℤ := ![![-1, 1], ![1, 2]]
    sec7QuadExample = insert 0 (insert v₀ (Finset.univ.image B)) ∧
      LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)) ∧
      quotientOrder v₀ B = 3 ∧
      coneInterGen v₀ B = ![4, 8] ∧
      phaseTransitionH v₀ B = 11 := by
  let v₀ : Fin 2 → ℤ := ![4, 0]
  let B : Fin 2 → Fin 2 → ℤ := ![![-1, 1], ![1, 2]]
  have hA_eq : sec7QuadExample = insert 0 (insert v₀ (Finset.univ.image B)) := by
    ext x
    simp only [sec7QuadExample_def, v₀, B, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · left; ext i; fin_cases i <;> rfl
      · right; right; exact ⟨0, rfl⟩
      · right; right; exact ⟨1, rfl⟩
      · right; left; rfl
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · left; ext j; fin_cases j <;> rfl
      · right; right; right; rfl
      · fin_cases i
        · right; left; rfl
        · right; right; left; rfl
  have hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)) :=
    linearIndependent_fin2_int (by decide)
  have hrel3 : (3 : ℕ) • v₀ = ∑ i : Fin 2, (![-8, 4] : Fin 2 → ℤ) i • B i := by
    ext j; fin_cases j <;> decide
  have hdvd3 : quotientOrder v₀ B ∣ 3 :=
    (nsmul_mem_basisLattice_iff_dvd v₀ B 3).mp (mem_basisLattice_iff.mpr ⟨![-8, 4], hrel3⟩)
  have hnot1 : ¬ (quotientOrder v₀ B ∣ 1) := by
    rw [← nsmul_mem_basisLattice_iff_dvd, one_nsmul, mem_basisLattice_iff]
    rintro ⟨c, hc⟩
    rw [Fin.sum_univ_two] at hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [B, v₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    omega
  have hNpos : 0 < quotientOrder v₀ B := quotientOrder_pos v₀ hB
  have hNle : quotientOrder v₀ B ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
  have hN : quotientOrder v₀ B = 3 := by
    have hne1 : quotientOrder v₀ B ≠ 1 := fun h1 ↦ hnot1 (h1 ▸ dvd_rfl)
    have hne2 : quotientOrder v₀ B ≠ 2 := fun h2 ↦ absurd (h2 ▸ hdvd3 : 2 ∣ 3) (by decide)
    omega
  have hcoeffs : relationCoeffs v₀ B = ![-8, 4] :=
    relationCoeffs_eq_of_sum_eq hB (hN ▸ hrel3)
  have hw : coneInterGen v₀ B = ![4, 8] := by
    rw [coneInterGen_def, hcoeffs, Fin.sum_univ_two]
    ext j; fin_cases j <;> decide
  have hH : phaseTransitionH v₀ B = 11 := by
    rw [phaseTransitionH_eq_max v₀ hB, hN, hcoeffs, Fin.sum_univ_two, Fin.sum_univ_two]
    decide
  exact ⟨hA_eq, hB, hN, hw, hH⟩

/-- Complete structural and enumerative properties of the non-simplicial planar quadrilateral
$A = \{(0, 0), (-1, 1), (1, 2), (4, 0)\} \subseteq \mathbb{Z}^2$: $|A| = 4$, $A - A$ generates
$\mathbb{Z}^2$, $\Delta_A$ is not a simplex, $\mathrm{vol}(\Delta_A) \cdot 2! = 11$,
$\mathrm{vol}(\Delta_A) = 11/2$, and $(1 - X)^4 \mathcal{C}_A(X) = 1 - X^{11}$. -/
theorem sec7QuadExample_props :
    #sec7QuadExample = 4 ∧
      GeneratesIntLattice sec7QuadExample ∧
      ¬ Convex.IsSimplex (convexHullA sec7QuadExample) ∧
      normalizedVolumeNat sec7QuadExample = 11 ∧
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA sec7QuadExample) = 11 / 2 ∧
      (1 - PowerSeries.X : PowerSeries ℚ) ^ 4 * cardGenSeries sec7QuadExample =
        1 - PowerSeries.X ^ 11 := by
  have hcard : #sec7QuadExample = 4 := by decide
  have h0 : (0 : Fin 2 → ℤ) ∈ sec7QuadExample := by
    rw [show (0 : Fin 2 → ℤ) = ![0, 0] by ext i; fin_cases i <;> rfl]
    simp [sec7QuadExample_def]
  have hGen : GeneratesIntLattice sec7QuadExample := by
    rw [generatesIntLattice_iff_closure_eq_top_of_zero_mem h0, eq_top_iff]
    intro z _
    let C := AddSubgroup.closure (sec7QuadExample : Set (Fin 2 → ℤ))
    have hm1 : (![-1, 1] : Fin 2 → ℤ) ∈ C :=
      AddSubgroup.subset_closure (by simp [sec7QuadExample_def])
    have hm2 : (![1, 2] : Fin 2 → ℤ) ∈ C :=
      AddSubgroup.subset_closure (by simp [sec7QuadExample_def])
    have hm3 : (![4, 0] : Fin 2 → ℤ) ∈ C :=
      AddSubgroup.subset_closure (by simp [sec7QuadExample_def])
    have he0 : (![1, 0] : Fin 2 → ℤ) ∈ C := by
      have heq : (![1, 0] : Fin 2 → ℤ) = ![4, 0] - ![1, 2] + (2 : ℤ) • ![-1, 1] := by
        ext i; fin_cases i <;> decide
      rw [heq]; exact add_mem (sub_mem hm3 hm2) (zsmul_mem hm1 2)
    have he1 : (![0, 1] : Fin 2 → ℤ) ∈ C := by
      have heq : (![0, 1] : Fin 2 → ℤ) = ![-1, 1] + ![1, 0] := by
        ext i; fin_cases i <;> decide
      rw [heq]; exact add_mem hm1 he0
    have hz : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hz]; exact add_mem (zsmul_mem he0 (z 0)) (zsmul_mem he1 (z 1))
  have hnotSimp : ¬ Convex.IsSimplex (convexHullA sec7QuadExample) := by
    intro hSimp
    have hv0 : (![0, 0] : Fin 2 → ℤ) ∈ simplexVertices sec7QuadExample :=
      mem_simplexVertices_of_strict_max (by simp [sec7QuadExample_def]) (-1) (-2) <| by
        intro b hb hne
        simp only [sec7QuadExample_def, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · norm_num
        · norm_num
        · norm_num
    have hv1 : (![-1, 1] : Fin 2 → ℤ) ∈ simplexVertices sec7QuadExample :=
      mem_simplexVertices_of_strict_max (by simp [sec7QuadExample_def]) (-2) 1 <| by
        intro b hb hne
        simp only [sec7QuadExample_def, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · norm_num
        · exact absurd rfl hne
        · norm_num
        · norm_num
    have hv2 : (![1, 2] : Fin 2 → ℤ) ∈ simplexVertices sec7QuadExample :=
      mem_simplexVertices_of_strict_max (by simp [sec7QuadExample_def]) 0 1 <| by
        intro b hb hne
        simp only [sec7QuadExample_def, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact absurd rfl hne
        · norm_num
    have hv3 : (![4, 0] : Fin 2 → ℤ) ∈ simplexVertices sec7QuadExample :=
      mem_simplexVertices_of_strict_max (by simp [sec7QuadExample_def]) 1 0 <| by
        intro b hb hne
        simp only [sec7QuadExample_def, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · exact absurd rfl hne
    have hverts : simplexVertices sec7QuadExample = sec7QuadExample :=
      Finset.Subset.antisymm (simplexVertices_subset _) (fun b hb ↦ by
        simp only [sec7QuadExample_def, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> assumption)
    have hc3 := card_simplexVertices_of_isSimplex hSimp
    rw [hverts, hcard] at hc3; omega
  obtain ⟨hA_eq, hB, _, _, hH⟩ := sec7Quad_decomp
  have hvolNat : normalizedVolumeNat sec7QuadExample = 11 := by
    rw [hA_eq, ← phaseTransitionH_eq_normalizedVolumeNat hB (hA_eq ▸ hGen), hH]
  have hvolReal :
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA sec7QuadExample) = 11 / 2 := by
    have hc := cast_normalizedVolumeNat sec7QuadExample
    rw [hvolNat] at hc; norm_num [Nat.factorial] at hc; linarith
  have hser : (1 - PowerSeries.X : PowerSeries ℚ) ^ 4 * cardGenSeries sec7QuadExample =
      1 - PowerSeries.X ^ 11 := by
    simpa [hvolNat] using one_sub_X_pow_mul_cardGenSeries_card_eq_add_two_general hcard hGen
  exact ⟨hcard, hGen, hnotSimp, hvolNat, hvolReal, hser⟩

/-- Trivariate cone generating-series identity for
$A = \{(0, 0), (-1, 1), (1, 2), (4, 0)\} \subseteq \mathbb{Z}^2$:
$(1 - X)(1 - x^4 X)(1 - x^{-1} y X)(1 - x y^2 X) \mathcal{C}_A(x, y, X) = 1 - x^4 y^8 X^{11}$. -/
theorem planarConeGenSeries_sec7QuadExample {R : Type*} [CommRing R] (x y : Rˣ) :
    (1 - PowerSeries.X) *
      (1 - PowerSeries.C ((x ^ (4 : ℤ) : Rˣ) : R) * PowerSeries.X) *
      (1 - PowerSeries.C ((x ^ (-1 : ℤ) * y : Rˣ) : R) * PowerSeries.X) *
      (1 - PowerSeries.C ((x * y ^ (2 : ℤ) : Rˣ) : R) * PowerSeries.X) *
      planarConeGenSeries x y sec7QuadExample =
      1 - PowerSeries.C ((x ^ (4 : ℤ) * y ^ (8 : ℤ) : Rˣ) : R) * PowerSeries.X ^ 11 := by
  let wgt : (Fin 2 → ℤ) → R := fun p ↦ ((x ^ p 0 : Rˣ) : R) * ((y ^ p 1 : Rˣ) : R)
  have hw0 : wgt 0 = 1 := by simp [wgt]
  have hwadd : ∀ p q, wgt (p + q) = wgt p * wgt q := fun p q ↦ by
    simp only [wgt, Pi.add_apply, zpow_add, Units.val_mul]; ring
  obtain ⟨hA_eq, hB, _, hw, hH⟩ := sec7Quad_decomp
  have hgen := mul_weightedConeGenSeries_insert wgt hw0 hwadd ![4, 0] hB
  rw [← hA_eq, hw, hH, Fin.prod_univ_two] at hgen
  have hv0 : wgt ![4, 0] = ((x ^ (4 : ℤ) : Rˣ) : R) := by simp [wgt]
  have hb0 : wgt ![-1, 1] = ((x ^ (-1 : ℤ) * y : Rˣ) : R) := by simp [wgt]
  have hb1 : wgt ![1, 2] = ((x * y ^ (2 : ℤ) : Rˣ) : R) := by simp [wgt]
  have hww : wgt ![4, 8] = ((x ^ (4 : ℤ) * y ^ (8 : ℤ) : Rˣ) : R) := by simp [wgt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hv0, hb0, hb1, hww] at hgen
  rw [planarConeGenSeries_def, ← hgen]; ring

/-! ### 3. Planar Non-Unimodular Simplex Example (Eq. (30)) and Joint Non-Vacuity -/

/-- The non-unimodular planar simplicial subset
$B = \{(0, 0), (1, 2), (2, 1), (3, 1)\} \subseteq \mathbb{Z}^2$. -/
def sec7SimplexExample : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 2], ![2, 1], ![3, 1]}

/-- Definitional characterization of `sec7SimplexExample`. -/
theorem sec7SimplexExample_def :
    sec7SimplexExample = {![0, 0], ![1, 2], ![2, 1], ![3, 1]} := by rfl

private lemma sec7Simplex_decomp :
    let v₀ : Fin 2 → ℤ := ![2, 1]
    let B : Fin 2 → Fin 2 → ℤ := ![![1, 2], ![3, 1]]
    sec7SimplexExample = insert 0 (insert v₀ (Finset.univ.image B)) ∧
      LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)) ∧
      quotientOrder v₀ B = 5 ∧
      coneInterGen v₀ B = ![10, 5] ∧
      phaseTransitionH v₀ B = 5 := by
  let v₀ : Fin 2 → ℤ := ![2, 1]
  let B : Fin 2 → Fin 2 → ℤ := ![![1, 2], ![3, 1]]
  have hA_eq : sec7SimplexExample = insert 0 (insert v₀ (Finset.univ.image B)) := by
    ext x
    simp only [sec7SimplexExample_def, v₀, B, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · left; ext i; fin_cases i <;> rfl
      · right; right; exact ⟨0, rfl⟩
      · right; left; rfl
      · right; right; exact ⟨1, rfl⟩
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · left; ext j; fin_cases j <;> rfl
      · right; right; left; rfl
      · fin_cases i
        · right; left; rfl
        · right; right; right; rfl
  have hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)) :=
    linearIndependent_fin2_int (by decide)
  have hrel5 : (5 : ℕ) • v₀ = ∑ i : Fin 2, (![1, 3] : Fin 2 → ℤ) i • B i := by
    ext j; fin_cases j <;> decide
  have hdvd5 : quotientOrder v₀ B ∣ 5 :=
    (nsmul_mem_basisLattice_iff_dvd v₀ B 5).mp (mem_basisLattice_iff.mpr ⟨![1, 3], hrel5⟩)
  have hnot1 : ¬ (quotientOrder v₀ B ∣ 1) := by
    rw [← nsmul_mem_basisLattice_iff_dvd, one_nsmul, mem_basisLattice_iff]
    rintro ⟨c, hc⟩
    rw [Fin.sum_univ_two] at hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [B, v₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    omega
  have hNpos : 0 < quotientOrder v₀ B := quotientOrder_pos v₀ hB
  have hNle : quotientOrder v₀ B ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
  have hN : quotientOrder v₀ B = 5 := by
    have hne1 : quotientOrder v₀ B ≠ 1 := fun h1 ↦ hnot1 (h1 ▸ dvd_rfl)
    have hne2 : quotientOrder v₀ B ≠ 2 := fun h2 ↦ absurd (h2 ▸ hdvd5 : 2 ∣ 5) (by decide)
    have hne3 : quotientOrder v₀ B ≠ 3 := fun h3 ↦ absurd (h3 ▸ hdvd5 : 3 ∣ 5) (by decide)
    have hne4 : quotientOrder v₀ B ≠ 4 := fun h4 ↦ absurd (h4 ▸ hdvd5 : 4 ∣ 5) (by decide)
    omega
  have hcoeffs : relationCoeffs v₀ B = ![1, 3] :=
    relationCoeffs_eq_of_sum_eq hB (hN ▸ hrel5)
  have hw : coneInterGen v₀ B = ![10, 5] := by
    rw [coneInterGen_def, hcoeffs, Fin.sum_univ_two]
    ext j; fin_cases j <;> decide
  have hH : phaseTransitionH v₀ B = 5 := by
    rw [phaseTransitionH_eq_max v₀ hB, hN, hcoeffs, Fin.sum_univ_two, Fin.sum_univ_two]
    decide
  exact ⟨hA_eq, hB, hN, hw, hH⟩

/-- Complete structural and enumerative properties of the non-unimodular planar simplex
$B = \{(0, 0), (1, 2), (2, 1), (3, 1)\} \subseteq \mathbb{Z}^2$: $|B| = 4$, $B - B$ generates
$\mathbb{Z}^2$, $\Delta_B$ is a $2$-dimensional simplex, $\mathrm{vol}(\Delta_B) \cdot 2! = 5$,
$\mathrm{vol}(\Delta_B) = 5/2$, and $(1 - X)^4 \mathcal{C}_B(X) = 1 - X^5$. -/
theorem sec7SimplexExample_props :
    #sec7SimplexExample = 4 ∧
      GeneratesIntLattice sec7SimplexExample ∧
      Convex.IsSimplex (convexHullA sec7SimplexExample) ∧
      normalizedVolumeNat sec7SimplexExample = 5 ∧
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA sec7SimplexExample) = 5 / 2 ∧
      (1 - PowerSeries.X : PowerSeries ℚ) ^ 4 * cardGenSeries sec7SimplexExample =
        1 - PowerSeries.X ^ 5 := by
  have hcard : #sec7SimplexExample = 4 := by decide
  have h0 : (0 : Fin 2 → ℤ) ∈ sec7SimplexExample := by
    rw [show (0 : Fin 2 → ℤ) = ![0, 0] by ext i; fin_cases i <;> rfl]
    simp [sec7SimplexExample_def]
  have hGen : GeneratesIntLattice sec7SimplexExample := by
    rw [generatesIntLattice_iff_closure_eq_top_of_zero_mem h0, eq_top_iff]
    intro z _
    let C := AddSubgroup.closure (sec7SimplexExample : Set (Fin 2 → ℤ))
    have hm2 : (![2, 1] : Fin 2 → ℤ) ∈ C :=
      AddSubgroup.subset_closure (by simp [sec7SimplexExample_def])
    have hm3 : (![3, 1] : Fin 2 → ℤ) ∈ C :=
      AddSubgroup.subset_closure (by simp [sec7SimplexExample_def])
    have he0 : (![1, 0] : Fin 2 → ℤ) ∈ C := by
      have heq : (![1, 0] : Fin 2 → ℤ) = ![3, 1] - ![2, 1] := by ext i; fin_cases i <;> decide
      rw [heq]; exact sub_mem hm3 hm2
    have he1 : (![0, 1] : Fin 2 → ℤ) ∈ C := by
      have heq : (![0, 1] : Fin 2 → ℤ) = ![2, 1] - (2 : ℤ) • ![1, 0] := by
        ext i; fin_cases i <;> decide
      rw [heq]; exact sub_mem hm2 (zsmul_mem he0 2)
    have hz : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    rw [hz]; exact add_mem (zsmul_mem he0 (z 0)) (zsmul_mem he1 (z 1))
  obtain ⟨hA_eq, hB, _, _, hH⟩ := sec7Simplex_decomp
  have hSimp : Convex.IsSimplex (convexHullA sec7SimplexExample) := by
    rw [Convex.isSimplex_iff]
    let pts : Fin 3 → Fin 2 → ℝ := fun i ↦
      LatticePolytope.intCast (![![0, 0], ![1, 2], ![3, 1]] i)
    let eq3 : Fin (Module.finrank ℝ (Fin 2 → ℝ) + 1) ≃ Fin 3 :=
      finCongr (by rw [Module.finrank_fin_fun])
    have hAff3 : AffineIndependent ℝ pts := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
      intro c hc u
      have h0c := congrFun hc 0; have h1c := congrFun hc 1
      have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        fin_cases j
        · exact False.elim (hj rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [huniv, Finset.sum_pair (by decide)] at h0c h1c
      simp only [pts, vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one, LatticePolytope.intCast_apply] at h0c h1c
      norm_num at h0c h1c
      have hu_mem : u ∈ ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset {j : Fin 3 // j ≠ 0}) :=
        huniv ▸ Finset.mem_univ u
      rcases Finset.mem_insert.mp hu_mem with rfl | hu2
      · linarith
      · rw [Finset.mem_singleton.mp hu2]; linarith
    refine ⟨⟨pts ∘ eq3, hAff3.comp_embedding eq3.toEmbedding⟩, ?_⟩
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ, convexHullA_def, LatticePolytope.latticePolytope_def]
    apply le_antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨v, hv, rfl⟩
      simp only [sec7SimplexExample_def, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · have h12 : (1 / 4 : ℝ) • pts 1 + (3 / 4 : ℝ) • pts 2 ∈ convexHull ℝ (Set.range pts) :=
          convex_convexHull ℝ (Set.range pts)
            (subset_convexHull ℝ _ ⟨1, rfl⟩) (subset_convexHull ℝ _ ⟨2, rfl⟩)
            (by norm_num) (by norm_num) (by norm_num)
        have hbary : LatticePolytope.intCast (![2, 1] : Fin 2 → ℤ) =
            (1 / 5 : ℝ) • pts 0 + (4 / 5 : ℝ) • ((1 / 4 : ℝ) • pts 1 + (3 / 4 : ℝ) • pts 2) := by
          ext j; fin_cases j <;> simp [pts, LatticePolytope.intCast_apply] <;> norm_num
        rw [hbary]
        exact convex_convexHull ℝ (Set.range pts) (subset_convexHull ℝ _ ⟨0, rfl⟩) h12
          (by norm_num) (by norm_num) (by norm_num)
      · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · refine convexHull_mono ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact ⟨_, by simp [sec7SimplexExample_def], rfl⟩
  have hvolNat : normalizedVolumeNat sec7SimplexExample = 5 := by
    rw [hA_eq, ← phaseTransitionH_eq_normalizedVolumeNat hB (hA_eq ▸ hGen), hH]
  have hvolReal :
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA sec7SimplexExample) = 5 / 2 := by
    have hc := cast_normalizedVolumeNat sec7SimplexExample
    rw [hvolNat] at hc; norm_num [Nat.factorial] at hc; linarith
  have hser : (1 - PowerSeries.X : PowerSeries ℚ) ^ 4 * cardGenSeries sec7SimplexExample =
      1 - PowerSeries.X ^ 5 := by
    simpa [hvolNat] using one_sub_X_pow_mul_cardGenSeries_card_eq_add_two_general hcard hGen
  exact ⟨hcard, hGen, hSimp, hvolNat, hvolReal, hser⟩

/-- Trivariate cone generating-series identity for
$B = \{(0, 0), (1, 2), (2, 1), (3, 1)\} \subseteq \mathbb{Z}^2$:
$(1 - X)(1 - x y^2 X)(1 - x^3 y X)(1 - x^2 y X) \mathcal{C}_B(x, y, X) = 1 - x^{10} y^5 X^5$. -/
theorem planarConeGenSeries_sec7SimplexExample {R : Type*} [CommRing R] (x y : Rˣ) :
    (1 - PowerSeries.X) *
      (1 - PowerSeries.C ((x * y ^ (2 : ℤ) : Rˣ) : R) * PowerSeries.X) *
      (1 - PowerSeries.C ((x ^ (3 : ℤ) * y : Rˣ) : R) * PowerSeries.X) *
      (1 - PowerSeries.C ((x ^ (2 : ℤ) * y : Rˣ) : R) * PowerSeries.X) *
      planarConeGenSeries x y sec7SimplexExample =
      1 - PowerSeries.C ((x ^ (10 : ℤ) * y ^ (5 : ℤ) : Rˣ) : R) * PowerSeries.X ^ 5 := by
  let wgt : (Fin 2 → ℤ) → R := fun p ↦ ((x ^ p 0 : Rˣ) : R) * ((y ^ p 1 : Rˣ) : R)
  have hw0 : wgt 0 = 1 := by simp [wgt]
  have hwadd : ∀ p q, wgt (p + q) = wgt p * wgt q := fun p q ↦ by
    simp only [wgt, Pi.add_apply, zpow_add, Units.val_mul]; ring
  obtain ⟨hA_eq, hB, _, hw, hH⟩ := sec7Simplex_decomp
  have hgen := mul_weightedConeGenSeries_insert wgt hw0 hwadd ![2, 1] hB
  rw [← hA_eq, hw, hH, Fin.prod_univ_two] at hgen
  have hv0 : wgt ![2, 1] = ((x ^ (2 : ℤ) * y : Rˣ) : R) := by simp [wgt]
  have hb0 : wgt ![1, 2] = ((x * y ^ (2 : ℤ) : Rˣ) : R) := by simp [wgt]
  have hb1 : wgt ![3, 1] = ((x ^ (3 : ℤ) * y : Rˣ) : R) := by simp [wgt]
  have hww : wgt ![10, 5] = ((x ^ (10 : ℤ) * y ^ (5 : ℤ) : Rˣ) : R) := by simp [wgt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hv0, hb0, hb1, hww] at hgen
  rw [planarConeGenSeries_def, ← hgen]; ring

/-- Joint non-vacuity witness on the $2$-dimensional non-unimodular simplex
$B = \{(0, 0), (1, 2), (2, 1), (3, 1)\} \subseteq \mathbb{Z}^2$: lattice generation, the
$(d + 2)$-element hypothesis, and the $d$-simplex hypothesis hold simultaneously, yielding
explicit set-level tangent-cone decomposition for $h \ge 9$ and degree-$2$ polynomial cardinality
agreement with leading coefficient $5 / 2$ for $h \ge 8$. -/
theorem sec7SimplexExample_joint_theorems :
    (∀ h : ℕ, 9 ≤ h →
      (↑(h • sec7SimplexExample) : Set (Fin 2 → ℤ)) =
        ⋂ v ∈ simplexVertices sec7SimplexExample,
          (h • v) +ᵥ tangentCone sec7SimplexExample v) ∧
    (∃ p : ℚ[X], p.natDegree = 2 ∧
      (p.leadingCoeff : ℝ) = 5 / 2 ∧
      ∀ h : ℕ, 8 ≤ h → ((#(h • sec7SimplexExample) : ℕ) : ℚ) = p.eval (h : ℚ)) := by
  obtain ⟨_, hGen, hSimp, _, hvol, _⟩ := sec7SimplexExample_props
  refine ⟨fun h hh ↦ simplex_sumset_structure hGen hSimp ?_, ?_⟩
  · rw [hvol]; norm_num [Nat.factorial]; exact_mod_cast hh
  · obtain ⟨p, heval⟩ := effectiveKhovanskii_simplex hGen hSimp
    have hq_eq : p = sec7SimplexExample.khovanskiiPoly := by
      refine Finset.eq_khovanskiiPoly_of_eventually_eval ⟨8, fun h hh ↦ heval h ?_⟩
      rw [hvol]; norm_num [Nat.factorial]; exact_mod_cast hh
    refine ⟨p, ?_, ?_, fun h hh ↦
      heval h (by rw [hvol]; norm_num [Nat.factorial]; exact_mod_cast hh)⟩
    · rw [hq_eq]
      simpa using Finset.khovanskiiPoly_natDegree_eq_card_of_closure_sub_eq_top
        (generatesIntLattice_iff.mp hGen)
    · rw [hq_eq, ← hvol, convexHullA_def]
      exact Finset.leadingCoeff_khovanskiiPoly_eq_volume_of_closure_sub_eq_top
        (generatesIntLattice_iff.mp hGen)

end Papers.arxiv_2009_02140
