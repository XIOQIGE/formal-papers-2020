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

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Simplicial $(d + 2)$-Element Sumset Formulas and One-Dimensional Examples

This module formalizes the exact cardinality generating series and piecewise binomial formulas
for simplicial $(d + 2)$-element subsets of $\mathbb{Z}^d$, together with the concrete
one-dimensional examples $\{0, a, b\}$ (including the explicit rational quadratic-to-linear
phase-transition formula) and $\{0, 1, 7, 8\}$ from the Introduction and Section 2 of
Michael J. Curran and Leo Goldmakher, *Khovanskii's Theorem and Effective Results on Sumset
Structure* (`arXiv:2009.02140`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.one_sub_X_pow_mul_cardGenSeries_card_eq_add_two`,
  `Papers.arxiv_2009_02140.card_nsmul_of_card_eq_add_two_lt`,
  `Papers.arxiv_2009_02140.card_nsmul_of_card_eq_add_two_ge`: exact generating series
  $(1 - X)^{d + 2} \mathcal{C}_A(X) = 1 - X^D$ and binomial formulas for simplicial
  $(d + 2)$-element subsets.
- `Papers.arxiv_2009_02140.threeElementExample`,
  `Papers.arxiv_2009_02140.one_sub_X_cube_mul_cardGenSeries_threeElementExample`,
  `Papers.arxiv_2009_02140.card_nsmul_threeElementExample_of_lt`,
  `Papers.arxiv_2009_02140.card_nsmul_threeElementExample_of_ge`,
  `Papers.arxiv_2009_02140.cast_card_nsmul_threeElementExample`: three-element example
  $A = \{0, a, b\} \subseteq \mathbb{Z}^1$ ($0 < a < b$, $\gcd(a, b) = 1$) and its exact rational
  phase-transition formula at $h = b - 2$.
- `Papers.arxiv_2009_02140.fourElementExample`,
  `Papers.arxiv_2009_02140.card_nsmul_fourElementExample_of_le`,
  `Papers.arxiv_2009_02140.card_nsmul_fourElementExample_of_ge`,
  `Papers.arxiv_2009_02140.one_sub_X_sq_mul_cardGenSeries_fourElementExample`: four-element
  example $A = \{0, 1, 7, 8\} \subseteq \mathbb{Z}^1$.

## Source correspondence

- Theorem 1.2 (Section 2 simplicial proof): `one_sub_X_pow_mul_cardGenSeries_card_eq_add_two`,
  `card_nsmul_of_card_eq_add_two_lt`, `card_nsmul_of_card_eq_add_two_ge`.
- Introduction (pp. 2–3) and Section 2, Example 2 (`A = {0, a, b}`):
  `threeElementExample`, `one_sub_X_cube_mul_cardGenSeries_threeElementExample`,
  `card_nsmul_threeElementExample_of_lt`, `card_nsmul_threeElementExample_of_ge`,
  `cast_card_nsmul_threeElementExample`.
- Figure 1 (Section 2, Example 1, `A = {0, 1, 7, 8}`): `fourElementExample`,
  `card_nsmul_fourElementExample_of_le`, `card_nsmul_fourElementExample_of_ge`,
  `one_sub_X_sq_mul_cardGenSeries_fourElementExample`.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise Polynomial

/-! ### 1. Exact Generating Series and Binomial Formulas for Simplicial $(d + 2)$-Element Sets -/

/-- Exact generating-series formula for simplicial $(d + 2)$-element subsets: if $|A| = d + 2$,
$A - A$ generates $\mathbb{Z}^d$, and $\Delta_A$ is a $d$-simplex of normalized lattice volume
$D = \mathrm{vol}(\Delta_A) \cdot d!$, then $(1 - X)^{d + 2} \mathcal{C}_A(X) = 1 - X^D$. -/
theorem one_sub_X_pow_mul_cardGenSeries_card_eq_add_two {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcardA : #A = d + 2) (hGen : GeneratesIntLattice A)
    (hSimp : Convex.IsSimplex (convexHullA A)) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 2) * cardGenSeries A =
      1 - PowerSeries.X ^ (vertexLattice (simplexVertices A)).index := by
  classical
  let V := simplexVertices A
  have hsubV : V ⊆ A := simplexVertices_subset A
  have hcardV : #V = d + 1 := card_simplexVertices_of_isSimplex hSimp
  have hsdiff : #(A \ V) = 1 := by
    have hcV : #(simplexVertices A) = d + 1 := card_simplexVertices_of_isSimplex hSimp
    rw [Finset.card_sdiff_of_subset hsubV, hcardA]; dsimp only [V]; omega
  obtain ⟨u, hu_sdiff⟩ := Finset.card_eq_one.mp hsdiff
  have hA_eq : A = insert u V := by
    ext x; by_cases hxV : x ∈ V
    · simp [hxV, hsubV hxV]
    · have : x ∈ A ↔ x ∈ A \ V := ⟨fun hxA ↦ Finset.mem_sdiff.mpr ⟨hxA, hxV⟩,
        fun hxs ↦ (Finset.mem_sdiff.mp hxs).1⟩
      rw [this, hu_sdiff, Finset.mem_singleton, Finset.mem_insert]; simp [hxV]
  let A' := translateFinset A u
  let V' := simplexVertices A'
  have hSimp' : Convex.IsSimplex (convexHullA A') :=
    (isSimplex_convexHullA_translateFinset A u).mpr hSimp
  have hA'_eq : A' = insert 0 V' := by
    ext x; rw [show V' = translateFinset V u from simplexVertices_translateFinset A u,
      Finset.mem_insert, mem_translateFinset, mem_translateFinset, hA_eq, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by simpa using congrArg (· - u) h1)) Or.inr,
      fun h ↦ h.elim (fun h0 ↦ Or.inl (by simp [h0])) Or.inr⟩
  let D := (vertexLattice V').index
  have hD_eq : D = (vertexLattice V).index := by
    have h1 := cast_index_vertexLattice_eq_volume_mul_factorial hSimp'
    rw [volume_real_convexHullA_translateFinset,
      ← cast_index_vertexLattice_eq_volume_mul_factorial hSimp] at h1
    exact_mod_cast h1
  have hDpos : 0 < D := index_vertexLattice_pos hSimp'
  let Q := ((Fin d → ℤ) × ℤ) ⧸ vertexLattice V'
  have : Finite (fundamentalParallelepiped V') := (finite_fundamentalParallelepiped V').to_subtype
  let eqP := fundamentalParallelepipedEquivQuotient (card_simplexVertices_of_isSimplex hSimp')
    (affineIndependent_simplexVertices_of_isSimplex hSimp')
  have : Finite Q := Finite.of_equiv _ eqP
  let q : ((Fin d → ℤ) × ℤ) →+ Q := QuotientAddGroup.mk' (vertexLattice V')
  let g : Q := q (liftPoint 0)
  have hclV' : AddSubgroup.closure (V' : Set (Fin d → ℤ)) = ⊤ := by
    have hclA' : AddSubgroup.closure (A' : Set (Fin d → ℤ)) = ⊤ :=
      (generatesIntLattice_iff_closure_eq_top_of_zero_mem (by rw [hA'_eq]; simp)).mp
        ((generatesIntLattice_translateFinset A u).mpr hGen)
    have hle : AddSubgroup.closure (A' : Set (Fin d → ℤ)) ≤
        AddSubgroup.closure (V' : Set (Fin d → ℤ)) := by
      rw [AddSubgroup.closure_le, hA'_eq, Finset.coe_insert]
      rintro x (rfl | hx); · exact zero_mem _
      · exact AddSubgroup.subset_closure hx
    exact top_unique (hclA' ▸ hle)
  have hzmult : AddSubgroup.zmultiples g = ⊤ := by
    rw [eq_top_iff]; intro z _; obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hp1 : p.1 ∈ AddSubgroup.closure (V' : Set (Fin d → ℤ)) := by rw [hclV']; trivial
    have hlat : ∃ k : ℤ, p - k • liftPoint 0 ∈ vertexLattice V' := by
      have hp1_ind : ∀ x ∈ AddSubgroup.closure (V' : Set (Fin d → ℤ)),
          ∃ c : ℤ, (x, (0 : ℤ)) - c • liftPoint 0 ∈ vertexLattice V' := fun x hx ↦
        AddSubgroup.closure_induction
          (fun v hv ↦ ⟨-1, by simpa [liftPoint_def] using liftPoint_mem_vertexLattice hv⟩)
          ⟨0, by rw [zero_smul, sub_zero]; exact zero_mem _⟩
          (fun x₁ x₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by
            convert add_mem hc₁ hc₂ using 1
            exact Prod.ext (by simp [liftPoint_def]) (by simp [liftPoint_def]; ring)⟩)
          (fun x₁ _ ⟨c₁, hc₁⟩ ↦ ⟨-c₁, by
            convert neg_mem hc₁ using 1; ext <;> simp [liftPoint_def]⟩) hx
      obtain ⟨c, hc⟩ := hp1_ind p.1 hp1
      refine ⟨c + p.2, ?_⟩
      convert hc using 1; ext <;> simp [liftPoint_def]
    obtain ⟨k, hk⟩ := hlat
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    change QuotientAddGroup.mk (k • liftPoint 0) = QuotientAddGroup.mk p
    exact QuotientAddGroup.eq.mpr (by convert hk using 1; abel)
  have hord : addOrderOf g = D := by
    rw [← Nat.card_zmultiples g, hzmult]
    simp [Q, D, AddSubgroup.index]
  have hDg_zero : D • g = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero g
  have hDg_cone : D • liftPoint (0 : Fin d → ℤ) ∈ vertexCone V' := by
    have hlat : D • liftPoint (0 : Fin d → ℤ) ∈ vertexLattice V' := by
      rw [← QuotientAddGroup.eq_zero_iff]; exact hDg_zero
    exact (mem_vertexLattice_iff_mem_vertexCone_of_mem_coneOver hSimp'
      (nsmul_mem (liftPoint_mem_coneOver (by rw [hA'_eq]; simp)) D)).mp hlat
  have hinj_nat : ∀ a b : ℕ, a < D → b < D → a • g = b • g → a = b := by
    intro a b haD hbD heq
    wlog hlt : a < b generalizing a b
    · rcases lt_trichotomy a b with h1 | h2 | h3
      · exact False.elim (hlt h1)
      · exact h2
      · exact (this b a hbD haD heq.symm h3).symm
    exfalso
    have hsub0 : (b - a) • g = 0 := add_right_cancel
      (by rw [← add_nsmul, Nat.sub_add_cancel hlt.le, zero_add, heq])
    have hdvd : D ∣ b - a := by rw [← hord]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinj_m : Function.Injective (fun m : Fin D ↦ m.1 • g) :=
    fun m₁ m₂ heq ↦ Fin.ext (hinj_nat m₁.1 m₂.1 m₁.2 m₂.2 heq)
  have hbij_m : Function.Bijective (fun m : Fin D ↦ m.1 • g) := by
    refine ⟨hinj_m, fun z ↦ ?_⟩
    have hcard_Q : Nat.card Q = D := by simp [D, Q, AddSubgroup.index]
    let eqQ : Q ≃ Fin D := Finite.equivFinOfCardEq hcard_Q
    have hbij_comp : Function.Bijective (fun m : Fin D ↦ eqQ (m.1 • g)) :=
      Finite.injective_iff_bijective.mp (eqQ.injective.comp hinj_m)
    obtain ⟨m, hm⟩ := hbij_comp.2 (eqQ z)
    exact ⟨m, eqQ.injective hm⟩
  let eFin : Fin D ≃ (finite_fundamentalParallelepiped V').toFinset :=
    ((Equiv.ofBijective _ hbij_m).trans eqP.symm).trans
      { toFun := fun x ↦ ⟨x.1, (finite_fundamentalParallelepiped V').mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, (finite_fundamentalParallelepiped V').mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hconeA'_decomp : ∀ y ∈ coneOver A', ∃ k : ℕ, y - k • liftPoint 0 ∈ vertexCone V' :=
    fun y hy ↦ by
      rw [coneOver_def] at hy
      exact AddSubmonoid.closure_induction
        (by rintro _ ⟨a, ha, rfl⟩
            have ha' : a ∈ A' := ha
            rw [hA'_eq, Finset.mem_insert] at ha'
            rcases ha' with rfl | haV
            · exact ⟨1, by simp⟩
            · exact ⟨0, by simpa [vertexCone_eq_coneOver] using liftPoint_mem_coneOver haV⟩)
        ⟨0, by simp⟩
        (fun x₁ x₂ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by
          convert add_mem hk₁ hk₂ using 1; rw [add_nsmul]; abel⟩) hy
  have hres_m : ∀ m : Fin D,
      (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A' (eFin m).1 =
        PowerSeries.X ^ m.1 := fun m ↦ by
    have hcoset : (eFin m).1 - m.1 • liftPoint 0 ∈ vertexLattice V' := by
      have hqe0 : (QuotientAddGroup.mk (eFin m).1 : Q) = eqP (eqP.symm (m.1 • g)) :=
        (fundamentalParallelepipedEquivQuotient_apply _ _ (eqP.symm (m.1 • g))).symm
      have hqe1 : (QuotientAddGroup.mk (eFin m).1 : Q) = m.1 • g :=
        hqe0.trans (eqP.apply_symm_apply (m.1 • g))
      have hqe2 : m.1 • g = QuotientAddGroup.mk (m.1 • liftPoint 0) :=
        (map_nsmul q m.1 (liftPoint 0)).symm
      have hneg := QuotientAddGroup.eq.mp (hqe1.trans hqe2)
      convert neg_mem hneg using 1; abel
    have hres_eq : residueClass A' (eFin m).1 = residueClass A' (m.1 • liftPoint 0) :=
      residueClass_congr hcoset
    have hgen_eq : residueGenSeries A' (eFin m).1 = residueGenSeries A' (m.1 • liftPoint 0) := by
      ext h; simp [hres_eq]
    rw [hgen_eq]
    have hm_min : IsMinimalInResidue A' (m.1 • liftPoint 0) (m.1 • liftPoint 0) ∧
        ∀ x, IsMinimalInResidue A' (m.1 • liftPoint 0) x → x = m.1 • liftPoint 0 := by
      have hm_res : m.1 • liftPoint 0 ∈ residueClass A' (m.1 • liftPoint 0) :=
        mem_residueClass.mpr
          ⟨nsmul_mem (liftPoint_mem_coneOver (by rw [hA'_eq]; simp)) m.1, by simp⟩
      have hall_above : ∀ y ∈ residueClass A' (m.1 • liftPoint 0),
          y - m.1 • liftPoint 0 ∈ vertexCone V' := fun y hy ↦ by
        obtain ⟨hy_cone, hy_lat⟩ := mem_residueClass.mp hy
        obtain ⟨k, hk⟩ := hconeA'_decomp y hy_cone
        have hqg : (k % D) • g = m.1 • g := by
          have hk_eq : k • g = (k % D) • g := by
            conv_lhs => rw [← Nat.div_add_mod k D]
            rw [add_nsmul, mul_comm D (k / D), mul_nsmul', hDg_zero, nsmul_zero, zero_add]
          have hyk : q y = k • g := by
            have hlat := mem_vertexLattice_of_mem_vertexCone hk
            change QuotientAddGroup.mk y = QuotientAddGroup.mk (k • liftPoint 0)
            exact QuotientAddGroup.eq.mpr (by convert neg_mem hlat using 1; abel)
          have hym : q y = m.1 • g := by
            change QuotientAddGroup.mk y = QuotientAddGroup.mk (m.1 • liftPoint 0)
            exact QuotientAddGroup.eq.mpr (by convert neg_mem hy_lat using 1; abel)
          rw [← hk_eq, ← hyk, hym]
        have hmod : k % D = m.1 := hinj_nat (k % D) m.1 (Nat.mod_lt k hDpos) m.2 hqg
        let q_div : ℕ := k / D
        have hk_div : k = D * q_div + m.1 := by rw [← hmod]; exact (Nat.div_add_mod k D).symm
        have hrewrite : y - m.1 • liftPoint 0 =
            (y - k • liftPoint 0) + q_div • (D • liftPoint 0) := by
          rw [hk_div, add_nsmul, mul_comm D q_div, mul_nsmul']; abel
        rw [hrewrite]; exact add_mem hk (nsmul_mem hDg_cone _)
      have hm_isMin : IsMinimalInResidue A' (m.1 • liftPoint 0) (m.1 • liftPoint 0) := by
        rw [isMinimalInResidue_iff_poset_minimal]
        refine ⟨hm_res, fun y hy hmy ↦ ?_⟩
        have hy_m := hall_above y hy
        have h0 : (y - m.1 • liftPoint 0).2 = 0 := le_antisymm
          (by have h := pointHeight_nonneg_of_mem_coneOver (vertexCone_eq_coneOver _ ▸ hmy)
              simpa using h)
          (pointHeight_nonneg_of_mem_coneOver (vertexCone_eq_coneOver _ ▸ hy_m))
        have hc0 : ((y - m.1 • liftPoint 0).1, (0 : ℤ)) ∈ coneOver V' := by
          rw [← h0, ← vertexCone_eq_coneOver]; exact hy_m
        have h1 : (y - m.1 • liftPoint 0).1 = 0 := by
          simpa using (mem_coneOver_iff_mem_nsmul (h := 0)).mp hc0
        exact sub_eq_zero.mp (Prod.ext h1 h0)
      refine ⟨hm_isMin, fun x hx ↦ ?_⟩
      exact ((isMinimalInResidue_iff_poset_minimal.mp hx).2 _ hm_res
        (hall_above x (isMinimalInResidue_iff.mp hx).1)).symm
    simpa [liftPoint_def] using residueGenSeries_unique_minimal hSimp' hm_min.1 hm_min.2
  have hsum1 : (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * cardGenSeries A =
      ∑ m ∈ Finset.range D, PowerSeries.X ^ m := by
    rw [← cardGenSeries_translateFinset A u, cardGenSeries_eq_sum_residueGenSeries hSimp',
      Finset.mul_sum, ← Finset.sum_coe_sort, ← eFin.sum_comp]
    simp only [hres_m]
    exact Fin.sum_univ_eq_sum_range (fun m ↦ (PowerSeries.X : PowerSeries ℚ) ^ m) D
  have hgeom : (1 - PowerSeries.X : PowerSeries ℚ) * ∑ m ∈ Finset.range D, PowerSeries.X ^ m =
      1 - PowerSeries.X ^ D := by
    rw [mul_comm, geom_sum_mul_neg]
  rw [← hD_eq, pow_succ', mul_assoc, hsum1, hgeom]

/-- For simplicial $(d + 2)$-element subsets, $|hA| = \binom{h + d + 1}{d + 1}$ for all
$h < \mathrm{vol}(\Delta_A) \cdot d! - d - 1$. -/
theorem card_nsmul_of_card_eq_add_two_lt {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcardA : #A = d + 2) (hGen : GeneratesIntLattice A)
    (hSimp : Convex.IsSimplex (convexHullA A)) {h : ℕ}
    (hh : (h : ℝ) <
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) -
        (d : ℝ) - 1) :
    #(h • A) = (h + d + 1).choose (d + 1) := by
  let D := (vertexLattice (simplexVertices A)).index
  have hDreal := cast_index_vertexLattice_eq_volume_mul_factorial hSimp
  have hhD : h < D := by
    have hltR : (h : ℝ) < (D : ℝ) := by linarith
    exact_mod_cast hltR
  have hser : cardGenSeries A =
      (1 - PowerSeries.X ^ D) * (PowerSeries.invOneSubPow ℚ (d + 2)).val := by
    calc cardGenSeries A
        = (PowerSeries.invOneSubPow ℚ (d + 2)).val *
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 2) * cardGenSeries A) := by
          rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ (d + 2),
            Units.val_inv, one_mul]
      _ = (1 - PowerSeries.X ^ D) * (PowerSeries.invOneSubPow ℚ (d + 2)).val := by
          rw [one_sub_X_pow_mul_cardGenSeries_card_eq_add_two hcardA hGen hSimp, mul_comm]
  have hc := congrArg (PowerSeries.coeff h) hser
  rw [coeff_cardGenSeries, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul'] at hc
  split_ifs at hc with hDh
  · omega
  · rw [sub_zero, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + 1 + h = h + d + 1 by omega] at hc
    exact_mod_cast hc

/-- For simplicial $(d + 2)$-element subsets,
$|hA| = \binom{h + d + 1}{d + 1} - \binom{h + d + 1 - D}{d + 1}$ for all
$h \ge \mathrm{vol}(\Delta_A) \cdot d! - d - 1$, where $D = \mathrm{vol}(\Delta_A) \cdot d!$. -/
theorem card_nsmul_of_card_eq_add_two_ge {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcardA : #A = d + 2) (hGen : GeneratesIntLattice A)
    (hSimp : Convex.IsSimplex (convexHullA A)) {h : ℕ}
    (hh : MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) -
      (d : ℝ) - 1 ≤ (h : ℝ)) :
    #(h • A) = (h + d + 1).choose (d + 1) -
      (h + d + 1 - (vertexLattice (simplexVertices A)).index).choose (d + 1) := by
  let D := (vertexLattice (simplexVertices A)).index
  have hDreal := cast_index_vertexLattice_eq_volume_mul_factorial hSimp
  have hle_hd : D ≤ h + d + 1 := by
    have hleR : (D : ℝ) ≤ ((h + d + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hleR
  have hser : cardGenSeries A =
      (1 - PowerSeries.X ^ D) * (PowerSeries.invOneSubPow ℚ (d + 2)).val := by
    calc cardGenSeries A
        = (PowerSeries.invOneSubPow ℚ (d + 2)).val *
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 2) * cardGenSeries A) := by
          rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ (d + 2),
            Units.val_inv, one_mul]
      _ = (1 - PowerSeries.X ^ D) * (PowerSeries.invOneSubPow ℚ (d + 2)).val := by
          rw [one_sub_X_pow_mul_cardGenSeries_card_eq_add_two hcardA hGen hSimp, mul_comm]
  have hc := congrArg (PowerSeries.coeff h) hser
  rw [coeff_cardGenSeries, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
    show d + 1 + h = h + d + 1 by omega] at hc
  split_ifs at hc with hDh
  · rw [PowerSeries.coeff_mk, show d + 1 + (h - D) = h + d + 1 - D by omega] at hc
    have hmono : (h + d + 1 - D).choose (d + 1) ≤ (h + d + 1).choose (d + 1) :=
      Nat.choose_le_choose (d + 1) (Nat.sub_le _ _)
    have hc' : ((#(h • A) : ℕ) : ℚ) =
        (((h + d + 1).choose (d + 1) - (h + d + 1 - D).choose (d + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sub hmono]; exact hc
    exact_mod_cast hc'
  · rw [sub_zero] at hc
    rw [Nat.choose_eq_zero_of_lt (by omega : h + d + 1 - D < d + 1), Nat.sub_zero]
    exact_mod_cast hc

/-! ### 2. One-Dimensional Three-Element and Four-Element Examples -/

/-- The three-element subset $\{0, a, b\} \subseteq \mathbb{Z}^1$. -/
def threeElementExample (a b : ℕ) : Finset (Fin 1 → ℤ) := {![0], ![(a : ℤ)], ![(b : ℤ)]}

/-- Definitional characterization of `threeElementExample`. -/
theorem threeElementExample_def (a b : ℕ) :
    threeElementExample a b = {![0], ![(a : ℤ)], ![(b : ℤ)]} := by rfl

private lemma threeElementExample_setup {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    #(threeElementExample a b) = 3 ∧
      GeneratesIntLattice (threeElementExample a b) ∧
      Convex.IsSimplex (convexHullA (threeElementExample a b)) ∧
      (vertexLattice (simplexVertices (threeElementExample a b))).index = b := by
  let A := threeElementExample a b
  have hcardA : #A = 3 := by
    have h0a : (![0] : Fin 1 → ℤ) ≠ ![(a : ℤ)] := fun h ↦ by
      have := congrFun h 0; simp at this; omega
    have h0b : (![0] : Fin 1 → ℤ) ≠ ![(b : ℤ)] := fun h ↦ by
      have := congrFun h 0; simp at this; omega
    have hab' : (![(a : ℤ)] : Fin 1 → ℤ) ≠ ![(b : ℤ)] := fun h ↦ by
      have := congrFun h 0; simp at this; omega
    simp [A, threeElementExample, h0a, h0b, hab']
  have hGen : GeneratesIntLattice A := by
    rw [generatesIntLattice_iff_closure_eq_top_of_zero_mem
      (by simp [A, threeElementExample, show (0 : Fin 1 → ℤ) = ![0] by ext i; fin_cases i; rfl]),
      eq_top_iff]
    intro x _
    have hbez : (Nat.gcdA a b : ℤ) * (a : ℤ) + (Nat.gcdB a b : ℤ) * (b : ℤ) = 1 := by
      have := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
    have h1_mem : (![1] : Fin 1 → ℤ) ∈ AddSubgroup.closure (A : Set (Fin 1 → ℤ)) := by
      have heq : (![1] : Fin 1 → ℤ) =
          Nat.gcdA a b • ![(a : ℤ)] + Nat.gcdB a b • ![(b : ℤ)] := by
        ext i; fin_cases i; simp [← hbez]
      rw [heq]; exact add_mem
        (zsmul_mem (AddSubgroup.subset_closure (by simp [A, threeElementExample])) _)
        (zsmul_mem (AddSubgroup.subset_closure (by simp [A, threeElementExample])) _)
    rw [show x = x 0 • ![1] by ext i; fin_cases i; simp]; exact zsmul_mem h1_mem (x 0)
  have hb_pos : 0 < b := lt_trans ha hab
  have hbounds : ∀ z ∈ A, 0 ≤ z 0 ∧ z 0 ≤ (b : ℤ) := by
    rintro z hz; simp only [A, threeElementExample, Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simp
    · simp; omega
    · simp
  have hSimp : Convex.IsSimplex (convexHullA A) :=
    isSimplex_convexHullA_fin_one_of_zero_of_max hb_pos (by simp [A, threeElementExample])
      (by simp [A, threeElementExample]) hbounds
  have hV_eq : simplexVertices A = {![0], ![(b : ℤ)]} :=
    simplexVertices_fin_one_of_zero_of_max hb_pos (by simp [A, threeElementExample])
      (by simp [A, threeElementExample]) hbounds
  have hind : (vertexLattice (simplexVertices A)).index = b := by
    rw [hV_eq]
    have : NeZero b := ⟨hb_pos.ne'⟩
    let ψ : ((Fin 1 → ℤ) × ℤ) →+ ZMod b :=
      { toFun := fun p ↦ (p.1 0 : ZMod b)
        map_zero' := by simp
        map_add' := fun p q ↦ by simp }
    have hsurj : Function.Surjective ψ := fun r ↦ ⟨(![(r.val : ℤ)], 0), by simp [ψ]⟩
    have hdvd_lat : ∀ p ∈ vertexLattice ({![0], ![(b : ℤ)]} : Finset (Fin 1 → ℤ)),
        (b : ℤ) ∣ p.1 0 := fun p hp ↦ by
      rw [vertexLattice_def] at hp
      exact AddSubgroup.closure_induction
        (by rintro _ ⟨v, hv, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩)
        ⟨0, by simp⟩
        (fun p₁ p₂ _ _ h₁ h₂ ↦ dvd_add h₁ h₂)
        (fun p₁ _ h₁ ↦ dvd_neg.mpr h₁) hp
    have hker : ψ.ker = vertexLattice {![0], ![(b : ℤ)]} := by
      ext p; rw [AddMonoidHom.mem_ker]
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, hdvd_lat p⟩
      have hcomb : p = (p.2 - m) • liftPoint (![0] : Fin 1 → ℤ) +
          m • liftPoint (![(b : ℤ)] : Fin 1 → ℤ) := by
        ext i
        · rw [Subsingleton.elim i 0]; simp [liftPoint_def, hm, mul_comm]
        · simp [liftPoint_def]
      rw [hcomb]; exact add_mem
        (zsmul_mem (liftPoint_mem_vertexLattice (by simp)) _)
        (zsmul_mem (liftPoint_mem_vertexLattice (by simp)) _)
    rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ hsurj]
    simp
  exact ⟨hcardA, hGen, hSimp, hind⟩

/-- Generating series for $A = \{0, a, b\} \subseteq \mathbb{Z}^1$ ($0 < a < b$,
$\gcd(a, b) = 1$): $(1 - X)^3 \mathcal{C}_A(X) = 1 - X^b$. -/
theorem one_sub_X_cube_mul_cardGenSeries_threeElementExample {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ 3 * cardGenSeries (threeElementExample a b) =
      1 - PowerSeries.X ^ b := by
  obtain ⟨hcardA, hGen, hSimp, hind⟩ := threeElementExample_setup ha hab hcop
  simpa [hind] using one_sub_X_pow_mul_cardGenSeries_card_eq_add_two hcardA hGen hSimp

/-- For $A = \{0, a, b\}$ ($0 < a < b$, $\gcd(a, b) = 1$) and $h + 2 < b$,
$|hA| = \binom{h + 2}{2}$. -/
theorem card_nsmul_threeElementExample_of_lt {a b h : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hh : h + 2 < b) :
    #(h • threeElementExample a b) = (h + 2).choose 2 := by
  obtain ⟨hcardA, hGen, hSimp, hind⟩ := threeElementExample_setup ha hab hcop
  have hvol := cast_index_vertexLattice_eq_volume_mul_factorial hSimp
  rw [hind, Nat.factorial_one, Nat.cast_one, mul_one] at hvol
  have hhR : (h : ℝ) <
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA (threeElementExample a b)) *
        ((1 : ℕ).factorial : ℝ) - ((1 : ℕ) : ℝ) - 1 := by
    rw [Nat.factorial_one, Nat.cast_one, mul_one, ← hvol]
    have : (h : ℝ) + 2 < (b : ℝ) := by exact_mod_cast hh
    linarith
  exact card_nsmul_of_card_eq_add_two_lt hcardA hGen hSimp hhR

/-- For $A = \{0, a, b\}$ ($0 < a < b$, $\gcd(a, b) = 1$) and $b \le h + 2$,
$|hA| = \binom{h + 2}{2} - \binom{h + 2 - b}{2}$. -/
theorem card_nsmul_threeElementExample_of_ge {a b h : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hh : b ≤ h + 2) :
    #(h • threeElementExample a b) = (h + 2).choose 2 - (h + 2 - b).choose 2 := by
  obtain ⟨hcardA, hGen, hSimp, hind⟩ := threeElementExample_setup ha hab hcop
  have hvol := cast_index_vertexLattice_eq_volume_mul_factorial hSimp
  rw [hind, Nat.factorial_one, Nat.cast_one, mul_one] at hvol
  have hhR :
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA (threeElementExample a b)) *
        ((1 : ℕ).factorial : ℝ) - ((1 : ℕ) : ℝ) - 1 ≤ (h : ℝ) := by
    rw [Nat.factorial_one, Nat.cast_one, mul_one, ← hvol]
    have : (b : ℝ) ≤ (h : ℝ) + 2 := by exact_mod_cast hh
    linarith
  simpa [hind] using card_nsmul_of_card_eq_add_two_ge hcardA hGen hSimp hhR

private lemma cast_choose_two_rat (n : ℕ) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Explicit rational phase-transition formula for $A = \{0, a, b\} \subseteq \mathbb{Z}^1$
($0 < a < b$, $\gcd(a, b) = 1$): $|hA|$ equals $\frac{1}{2} h^2 + \frac{3}{2} h + 1$ for
$0 \le h < b - 2$ and $b h - \frac{1}{2} b^2 + \frac{3}{2} b$ for $h \ge b - 2$. -/
theorem cast_card_nsmul_threeElementExample {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (h : ℕ) :
    (#(h • threeElementExample a b) : ℚ) =
      if (h : ℤ) < (b : ℤ) - 2 then
        (1 / 2 : ℚ) * (h : ℚ) ^ 2 + (3 / 2 : ℚ) * (h : ℚ) + 1
      else
        (b : ℚ) * (h : ℚ) - (1 / 2 : ℚ) * (b : ℚ) ^ 2 + (3 / 2 : ℚ) * (b : ℚ) := by
  split_ifs with hlt
  · rw [card_nsmul_threeElementExample_of_lt ha hab hcop (by omega), cast_choose_two_rat]
    push_cast; ring
  · have hge : b ≤ h + 2 := by omega
    have hmono : (h + 2 - b).choose 2 ≤ (h + 2).choose 2 :=
      Nat.choose_le_choose 2 (Nat.sub_le _ _)
    rw [card_nsmul_threeElementExample_of_ge ha hab hcop hge, Nat.cast_sub hmono,
      cast_choose_two_rat, cast_choose_two_rat, Nat.cast_sub hge]
    push_cast; ring

/-- The four-element subset $\{0, 1, 7, 8\} \subseteq \mathbb{Z}^1$. -/
def fourElementExample : Finset (Fin 1 → ℤ) := {![0], ![1], ![7], ![8]}

/-- Definitional characterization of `fourElementExample`. -/
theorem fourElementExample_def : fourElementExample = {![0], ![1], ![7], ![8]} := by rfl

private lemma mem_nsmul_fourElementExample_iff (h : ℕ) (x : Fin 1 → ℤ) :
    x ∈ h • fourElementExample ↔ ∃ q r : ℕ, q ≤ h ∧ r ≤ h ∧ x 0 = 7 * (q : ℤ) + (r : ℤ) := by
  induction h generalizing x with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero, Nat.le_zero]
    refine ⟨fun hx ↦ ⟨0, 0, rfl, rfl, by subst hx; rfl⟩, ?_⟩
    rintro ⟨q, r, rfl, rfl, hx0⟩; ext i; rw [Subsingleton.elim i 0]; simpa using hx0
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨q, r, hqh, hrh, hy0⟩ := ih y |>.mp hy
      simp only [fourElementExample, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨q, r, by omega, by omega, by simp [hy0]⟩
      · exact ⟨q, r + 1, by omega, by omega, by simp [hy0]; ring⟩
      · exact ⟨q + 1, r, by omega, by omega, by simp [hy0]; ring⟩
      · exact ⟨q + 1, r + 1, by omega, by omega, by simp [hy0]; ring⟩
    · rintro ⟨q, r, hq, hr, hx0⟩
      let dq : ℕ := if q = h + 1 then 1 else 0
      let dr : ℕ := if r = h + 1 then 1 else 0
      have hdqh : q - dq ≤ h := by dsimp only [dq]; split_ifs <;> omega
      have hdrh : r - dr ≤ h := by dsimp only [dr]; split_ifs <;> omega
      have hdq : dq ≤ q := by dsimp only [dq]; split_ifs <;> omega
      have hdr : dr ≤ r := by dsimp only [dr]; split_ifs <;> omega
      let y : Fin 1 → ℤ := ![7 * ((q - dq : ℕ) : ℤ) + ((r - dr : ℕ) : ℤ)]
      let z : Fin 1 → ℤ := ![7 * (dq : ℤ) + (dr : ℤ)]
      have hy : y ∈ h • fourElementExample := (ih y).mpr ⟨q - dq, r - dr, hdqh, hdrh, rfl⟩
      have hz : z ∈ fourElementExample := by
        simp only [fourElementExample, Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : q = h + 1 <;> by_cases h2 : r = h + 1 <;> simp [z, dq, dr, h1, h2]
      refine ⟨y, hy, z, hz, ?_⟩
      ext i; rw [Subsingleton.elim i 0]
      simp only [Pi.add_apply, y, z, Matrix.cons_val_zero, hx0, Nat.cast_sub hdq,
        Nat.cast_sub hdr]
      ring

/-- For $0 \le h \le 6$, $|h\{0, 1, 7, 8\}| = (h + 1)^2$. -/
theorem card_nsmul_fourElementExample_of_le {h : ℕ} (hh : h ≤ 6) :
    #(h • fourElementExample) = (h + 1) ^ 2 := by
  let S : Finset (ℕ × ℕ) := Finset.range (h + 1) ×ˢ Finset.range (h + 1)
  let f : ℕ × ℕ → Fin 1 → ℤ := fun qr ↦ ![7 * (qr.1 : ℤ) + (qr.2 : ℤ)]
  have himg : h • fourElementExample = S.image f := by
    ext x; rw [mem_nsmul_fourElementExample_iff, Finset.mem_image]
    simp only [S, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, f]
    refine ⟨fun ⟨q, r, hq, hr, hx0⟩ ↦ ⟨(q, r), ⟨hq, hr⟩, by ext i; fin_cases i; simp [hx0]⟩, ?_⟩
    rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩; exact ⟨q, r, hq, hr, rfl⟩
  have hinj : Set.InjOn f S := by
    rintro ⟨q₁, r₁⟩ h1 ⟨q₂, r₂⟩ h2 heq
    simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_range] at h1 h2
    have h0 := congrFun heq 0; simp only [f, Matrix.cons_val_zero] at h0
    exact Prod.ext (by omega) (by omega)
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, sq]

/-- For all $h \ge 6$, $|h\{0, 1, 7, 8\}| = 8h + 1$. -/
theorem card_nsmul_fourElementExample_of_ge {h : ℕ} (hh : 6 ≤ h) :
    #(h • fourElementExample) = 8 * h + 1 := by
  let I : Finset ℕ := Finset.range (8 * h + 1)
  let g : ℕ → Fin 1 → ℤ := fun k ↦ ![(k : ℤ)]
  have himg : h • fourElementExample = I.image g := by
    ext x; rw [mem_nsmul_fourElementExample_iff, Finset.mem_image]
    simp only [I, Finset.mem_range, Nat.lt_succ_iff, g]
    refine ⟨fun ⟨q, r, hq, hr, hx0⟩ ↦
      ⟨7 * q + r, by omega, by ext i; fin_cases i; simp [hx0]⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    exact ⟨min (k / 7) h, k - 7 * min (k / 7) h, Nat.min_le_right _ _, by omega, by simp; omega⟩
  have hginj : Function.Injective g := fun a b hab ↦ Int.ofNat.inj (congrFun hab 0)
  rw [himg, Finset.card_image_of_injective _ hginj, Finset.card_range]

/-- Generating series for $A = \{0, 1, 7, 8\} \subseteq \mathbb{Z}^1$:
$(1 - X)^2 \mathcal{C}_A(X) = 1 + 2X + 2X^2 + 2X^3 + 2X^4 + 2X^5 + 2X^6 - 5X^7$. -/
theorem one_sub_X_sq_mul_cardGenSeries_fourElementExample :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 * cardGenSeries fourElementExample =
      1 + 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6 -
        5 * PowerSeries.X ^ 7 := by
  have hC2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat (PowerSeries.C (R := ℚ)) 2
  have hC5 : PowerSeries.C (5 : ℚ) = 5 := map_ofNat (PowerSeries.C (R := ℚ)) 5
  have hlhs : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 * cardGenSeries fourElementExample =
      cardGenSeries fourElementExample -
        PowerSeries.C 2 * (PowerSeries.X ^ 1 * cardGenSeries fourElementExample) +
        PowerSeries.X ^ 2 * cardGenSeries fourElementExample := by
    rw [hC2, pow_one]; ring
  have hrhs : (1 + 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
      2 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6 -
      5 * PowerSeries.X ^ 7 : PowerSeries ℚ) =
        1 + PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 +
          PowerSeries.C 2 * PowerSeries.X ^ 3 + PowerSeries.C 2 * PowerSeries.X ^ 4 +
          PowerSeries.C 2 * PowerSeries.X ^ 5 + PowerSeries.C 2 * PowerSeries.X ^ 6 -
          PowerSeries.C 5 * PowerSeries.X ^ 7 := by rw [hC2, hC5, pow_one]
  have hcX : ∀ (c : ℚ) (k n : ℕ),
      PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k) = if n = k then c else 0 :=
    fun c k n ↦ by simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [hlhs, hrhs]; ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, hcX]
  rcases n with _ | _ | m
  · simp
  · simp only [PowerSeries.coeff_X_pow_mul', Nat.le_refl, ↓reduceIte,
      show ¬ (2 ≤ 1) by decide, Nat.sub_self, coeff_cardGenSeries,
      card_nsmul_fourElementExample_of_le (show 1 ≤ 6 by decide),
      card_nsmul_fourElementExample_of_le (show 0 ≤ 6 by decide)]
    norm_num
  · simp only [PowerSeries.coeff_X_pow_mul', show 1 ≤ m + 2 by omega, show 2 ≤ m + 2 by omega,
      ↓reduceIte, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      coeff_cardGenSeries]
    by_cases hm4 : m ≤ 4
    · rw [card_nsmul_fourElementExample_of_le (by omega),
        card_nsmul_fourElementExample_of_le (by omega),
        card_nsmul_fourElementExample_of_le (by omega)]
      interval_cases m <;> norm_num
    · by_cases hm5 : m = 5
      · subst hm5
        rw [card_nsmul_fourElementExample_of_ge (by decide),
          card_nsmul_fourElementExample_of_le (by decide),
          card_nsmul_fourElementExample_of_le (by decide)]
        norm_num
      · have hm6 : 6 ≤ m := by omega
        rw [card_nsmul_fourElementExample_of_ge (by omega),
          card_nsmul_fourElementExample_of_ge (by omega),
          card_nsmul_fourElementExample_of_ge hm6]
        have hne : ∀ k ≤ 7, m + 2 ≠ k := fun k hk ↦ by omega
        simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
          hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), ↓reduceIte]
        push_cast; ring

end Papers.arxiv_2009_02140
