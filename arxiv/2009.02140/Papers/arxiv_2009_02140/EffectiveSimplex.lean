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

public import Papers.arxiv_2009_02140.ResidueMinimal

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue Generating Series Degree Bounds and Effective Simplicial Khovanskii Theorem

This module formalizes the rational generating-series representations of residue classes
$\mathcal{S}_{\bm{\pi}}(t) = P(t) / (1 - t)^{d + 1}$, numerator degree bounds via
inclusion-exclusion over minimal elements, the origin-class edge case, and the effective
Khovanskii polynomiality threshold $h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 1 - 3d$ for
simplicial sumsets in $\mathbb{Z}^d$ from Section 3 and Theorem 1.4 of Michael J. Curran and
Leo Goldmakher, *Khovanskii's Theorem and Effective Results on Sumset Structure*
(`arXiv:2009.02140`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.residueGenSeries_origin`,
  `Papers.arxiv_2009_02140.residueGenSeries_unique_minimal`: exact rational generating series
  for the origin residue class and for any residue class with a unique minimal element.
- `Papers.arxiv_2009_02140.residueGenSeries_degBound_of_notMem_vertexLattice`,
  `Papers.arxiv_2009_02140.residueGenSeries_degBound`,
  `Papers.arxiv_2009_02140.residueGenSeries_origin_counterexample`: numerator degree bound
  $\deg P \le (d + 1) \max_i H_i - d$ on non-origin classes, $\max((d + 1) \max_i H_i - d, 0)$
  across all classes, and concrete $d = 1$ origin-class witness.
- `Papers.arxiv_2009_02140.effectiveKhovanskii_simplex_natDegree_le`,
  `Papers.arxiv_2009_02140.effectiveKhovanskii_simplex`: polynomial stabilization of $|hA|$
  for $h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 1 - 3d$.

## Source correspondence

- Lemma 3.2 and $n = 1$ remark: `residueGenSeries_origin`, `residueGenSeries_unique_minimal`,
  `residueGenSeries_degBound_of_notMem_vertexLattice`, `residueGenSeries_degBound`,
  `residueGenSeries_origin_counterexample`.
- Theorem 1.4: `effectiveKhovanskii_simplex_natDegree_le`, `effectiveKhovanskii_simplex`.

## Formalization notes

- In Lemma 3.2 (`arXiv:2009.02140`, *Discrete Analysis* 2021:27), on the origin residue
  class $\bm{\pi} = \bm{0} \in \Pi$ (set aside in the proof since $(\bm{0}, 0)$ is the unique
  minimal element of $\mathcal{S}_{\bm{0}}$), $\max_i H_i = 0$ and $\mathcal{S}_{\bm{0}}(t) =
  1 / (1 - t)^{d+1}$ has numerator $P(t) = 1$ of degree $0$, whereas
  $(d + 1) \max_i H_i - d = -d < 0$ for $d \ge 1$ (`residueGenSeries_origin_counterexample`). On
  every non-origin residue class, $\deg P \le (d + 1) \max_i H_i - d$ holds verbatim
  (`residueGenSeries_degBound_of_notMem_vertexLattice`), and across all classes
  $\deg P \le \max((d + 1) \max_i H_i - d, 0)$ (`residueGenSeries_degBound`). Theorem 1.4 is
  unaffected and holds unconditionally for all $d \ge 0$.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise Polynomial

/-! ### 1. Shifted Vertex-Cone Series and Inclusion-Exclusion Degree Bounds -/

private lemma mk_card_antidiagonalTuple_eq_invOneSubPow_rat (k : ℕ) :
    PowerSeries.mk (fun m ↦ ((Finset.Nat.antidiagonalTuple k m).card : ℚ)) =
      (PowerSeries.invOneSubPow ℚ k).val := by
  induction k with
  | zero =>
    ext m; cases m <;> simp [Finset.Nat.antidiagonalTuple_zero_zero,
      Finset.Nat.antidiagonalTuple_zero_succ, PowerSeries.invOneSubPow_zero]
  | succ k ih =>
    have h1 : (PowerSeries.invOneSubPow ℚ 1).val = PowerSeries.mk (fun _ ↦ (1 : ℚ)) := by
      rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; ext m; simp
    have hcard : ∀ m : ℕ, (Finset.Nat.antidiagonalTuple (k + 1) m).card =
        ∑ uv ∈ Finset.antidiagonal m, (Finset.Nat.antidiagonalTuple k uv.2).card := fun m ↦ by
      let f : (Σ uv : Finset.antidiagonal m, Finset.Nat.antidiagonalTuple k uv.1.2) ≃
          Finset.Nat.antidiagonalTuple (k + 1) m :=
        { toFun := fun ⟨⟨uv, huv⟩, ⟨t, ht⟩⟩ ↦ ⟨Fin.cons uv.1 t,
            Finset.Nat.mem_antidiagonalTuple.mpr <| by
              rw [Fin.sum_cons, Finset.Nat.mem_antidiagonalTuple.mp ht,
                Finset.mem_antidiagonal.mp huv]⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨(x 0, ∑ i : Fin k, x i.succ),
              Finset.mem_antidiagonal.mpr <| by
                simpa [Fin.sum_univ_succ] using Finset.Nat.mem_antidiagonalTuple.mp hx⟩,
            ⟨Fin.tail x, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
          left_inv := fun ⟨⟨⟨u, v⟩, _⟩, ⟨t, ht⟩⟩ ↦ Sigma.subtype_ext
            (Subtype.ext (Prod.ext (by simp)
              (by simp [Finset.Nat.mem_antidiagonalTuple.mp ht])))
            (by ext i; simp)
          right_inv := fun ⟨x, _⟩ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
      rw [← Fintype.card_coe, ← Fintype.card_congr f, Fintype.card_sigma,
        Finset.sum_coe_sort (Finset.antidiagonal m)
          (fun uv ↦ Fintype.card (Finset.Nat.antidiagonalTuple k uv.2))]
      exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_coe _
    rw [show (PowerSeries.invOneSubPow ℚ (k + 1)).val =
        (PowerSeries.invOneSubPow ℚ 1).val * (PowerSeries.invOneSubPow ℚ k).val by
        rw [Nat.add_comm k 1, PowerSeries.invOneSubPow_add, Units.val_mul], ← ih, h1]; ext m
    rw [PowerSeries.coeff_mk, hcard m, Nat.cast_sum, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma coneTranslate_genSeries {d : ℕ} {V : Finset (Fin d → ℤ)} (hcard : #V = d + 1)
    (hAff : AffineIndependent ℝ (fun v : V ↦ LatticePolytope.intCast v.1))
    {x : (Fin d → ℤ) × ℤ} (hx0 : 0 ≤ x.2) :
    PowerSeries.mk (fun h ↦
        ({y : (Fin d → ℤ) × ℤ | y - x ∈ vertexCone V ∧ y.2 = (h : ℤ)}.ncard : ℚ)) =
      PowerSeries.X ^ x.2.toNat * (PowerSeries.invOneSubPow ℚ (d + 1)).val := by
  let e : V ≃ Fin (d + 1) :=
    (Fintype.equivFin V).trans (finCongr (by rw [Fintype.card_coe, hcard]))
  rw [← mk_card_antidiagonalTuple_eq_invOneSubPow_rat (d + 1)]; ext h
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_mk]
    let g : (Fin (d + 1) → ℕ) → (Fin d → ℤ) × ℤ := fun f ↦ x + ∑ v : V, f (e v) • liftPoint v.1
    have hginj : Function.Injective g := fun f₁ f₂ heq ↦ by
      have hfeq := zsmul_liftPoint_eq_iff hAff
        (by simpa [g, natCast_zsmul] using add_left_cancel heq :
          ∑ v : V, (f₁ (e v) : ℤ) • liftPoint v.1 = ∑ v : V, (f₂ (e v) : ℤ) • liftPoint v.1)
      funext i; have hi := congrFun hfeq (e.symm i)
      simp only [Equiv.apply_symm_apply] at hi; exact_mod_cast hi
    have hset : {y : (Fin d → ℤ) × ℤ | y - x ∈ vertexCone V ∧ y.2 = (h : ℤ)} =
        g '' (Finset.Nat.antidiagonalTuple (d + 1) (h - x.2.toNat) :
          Set (Fin (d + 1) → ℕ)) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
        Finset.Nat.mem_antidiagonalTuple]
      refine ⟨fun ⟨hyx, hy2⟩ ↦ ?_, ?_⟩
      · rw [vertexCone_eq_coneOver] at hyx; obtain ⟨n, hn⟩ := mem_coneOver_iff_exists_nsmul.mp hyx
        refine ⟨n ∘ e.symm, ?_, ?_⟩
        · have hsum_e : ∑ i : Fin (d + 1), (n ∘ e.symm) i = ∑ v : V, n v := e.symm.sum_comp n
          have hyx2 : (y - x).2 = (∑ v : V, n v : ℤ) := by rw [hn]; simp [Prod.snd_sum]
          have h1 : (∑ v : V, n v : ℤ) = ((h - x.2.toNat : ℕ) : ℤ) := by
            rw [← hyx2, Prod.snd_sub, hy2, Nat.cast_sub hle, Int.toNat_of_nonneg hx0]
          rw [hsum_e]; exact_mod_cast h1
        · simp only [g, Function.comp_apply, Equiv.symm_apply_apply, ← hn, add_sub_cancel]
      · rintro ⟨f, hfsum, rfl⟩
        have hsum_v : ∑ v : V, f (e v) = h - x.2.toNat := (e.sum_comp f).trans hfsum
        refine ⟨by simp only [g, add_sub_cancel_left, vertexCone_eq_coneOver]
                   exact sum_mem fun v _ ↦ nsmul_mem (liftPoint_mem_coneOver v.2) _, ?_⟩
        have hsnd : (g f).2 = x.2 + ((∑ v : V, f (e v) : ℕ) : ℤ) := by simp [g, Prod.snd_sum]
        rw [hsnd, hsum_v, Nat.cast_sub hle, Int.toNat_of_nonneg hx0, add_sub_cancel]
    rw [hset, Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset]
  · have hemp : {y : (Fin d → ℤ) × ℤ | y - x ∈ vertexCone V ∧ y.2 = (h : ℤ)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyx, hy2⟩
      have h0 := pointHeight_nonneg_of_mem_coneOver (vertexCone_eq_coneOver V ▸ hyx)
      have hx2 : x.2 = (x.2.toNat : ℤ) := (Int.toNat_of_nonneg hx0).symm
      rw [Prod.snd_sub, hy2, hx2] at h0; omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero]

/-- On the origin residue class ($\bm{\pi} \in \Lambda$),
$(1 - X)^{d + 1} \mathcal{S}_{\bm{\pi}}(X) = 1$. -/
theorem residueGenSeries_origin {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π : (Fin d → ℤ) × ℤ}
    (hπ : π ∈ vertexLattice (simplexVertices A)) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A π = 1 := by
  have hser : residueGenSeries A π = (PowerSeries.invOneSubPow ℚ (d + 1)).val := by
    simpa [residueGenSeries_def, residueClass_eq_vertexCone_of_mem_vertexLattice hSimp hπ] using
      coneTranslate_genSeries (card_simplexVertices_of_isSimplex hSimp)
        (affineIndependent_simplexVertices_of_isSimplex hSimp) (x := 0) le_rfl
  rw [hser, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ (d + 1), Units.inv_val]

/-- When $\mathcal{S}_{\bm{\pi}}$ has a unique minimal element $x_0$,
$(1 - X)^{d + 1} \mathcal{S}_{\bm{\pi}}(X) = X^{\mathrm{height}(x_0)}$. -/
theorem residueGenSeries_unique_minimal {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hSimp : Convex.IsSimplex (convexHullA A)) {π x₀ : (Fin d → ℤ) × ℤ}
    (hx₀ : IsMinimalInResidue A π x₀) (huniq : ∀ x, IsMinimalInResidue A π x → x = x₀) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A π =
      ((Polynomial.X ^ x₀.2.toNat : ℚ[X]) : PowerSeries ℚ) := by
  have hres : residueClass A π = {y | y - x₀ ∈ vertexCone (simplexVertices A)} := by
    ext y; rw [mem_residueClass_iff_exists_minimal]
    exact ⟨fun ⟨x, hx, hyx⟩ ↦ huniq x hx ▸ hyx, fun hy ↦ ⟨x₀, hx₀, hy⟩⟩
  have hx₀_cone : x₀ ∈ coneOver A :=
    (mem_residueClass.mp (isMinimalInResidue_iff.mp hx₀).1).1
  have hser : residueGenSeries A π =
      PowerSeries.X ^ x₀.2.toNat * (PowerSeries.invOneSubPow ℚ (d + 1)).val := by
    simpa [residueGenSeries_def, hres] using
      coneTranslate_genSeries (card_simplexVertices_of_isSimplex hSimp)
        (affineIndependent_simplexVertices_of_isSimplex hSimp)
        (pointHeight_nonneg_of_mem_coneOver hx₀_cone)
  rw [hser, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1)), mul_assoc,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ (d + 1), Units.inv_val, mul_one,
    Polynomial.coe_pow, Polynomial.coe_X]

private lemma residueGenSeries_inclusion_exclusion {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A))
    (π : (Fin d → ℤ) × ℤ) :
    ∃ P : ℚ[X],
      (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A π =
        (P : PowerSeries ℚ) ∧
      (π ∉ vertexLattice (simplexVertices A) →
        (P.natDegree : ℤ) ≤
          (d + 1 : ℤ) * ((finite_isMinimalInResidue hSimp (π := π)).toFinset.sup'
            (by obtain ⟨x, hx⟩ := minimalInResidue_nonempty hGen hSimp π
                exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx⟩) Prod.snd) -
            (d : ℤ)) ∧
      (P.natDegree : ℤ) ≤
        max ((d + 1 : ℤ) * ((finite_isMinimalInResidue hSimp (π := π)).toFinset.sup'
            (by obtain ⟨x, hx⟩ := minimalInResidue_nonempty hGen hSimp π
                exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx⟩) Prod.snd) -
            (d : ℤ)) 0 := by
  classical
  let V := simplexVertices A
  by_cases hπ_lat : π ∈ vertexLattice V
  · refine ⟨1, ?_, fun hnot ↦ False.elim (hnot hπ_lat), by simp⟩
    simpa using residueGenSeries_origin hSimp hπ_lat
  · let Mfin := (finite_isMinimalInResidue hSimp (π := π)).toFinset
    have hMne : Mfin.Nonempty := by
      obtain ⟨x, hx⟩ := minimalInResidue_nonempty hGen hSimp π
      exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx⟩
    let Powne := Mfin.powerset.filter Finset.Nonempty
    have hex_xt : ∀ t : Powne, ∃ x_t ∈ residueClass A π,
        (∀ y, (∀ x ∈ t.1, y - x ∈ vertexCone V) ↔ y - x_t ∈ vertexCone V) ∧
        x_t.2 ≤ (d + 1 : ℤ) * Mfin.sup' hMne Prod.snd - (d : ℤ) := fun t ↦ by
      have ht_sub : t.1 ⊆ Mfin := Finset.mem_powerset.mp (Finset.mem_filter.mp t.2).1
      obtain ⟨x_t, hx1, hx2, hx3⟩ := cone_intersection_and_height_bound hSimp
        (Finset.mem_filter.mp t.2).2
        (fun x hx ↦ (isMinimalInResidue_iff.mp
          ((finite_isMinimalInResidue hSimp).mem_toFinset.mp (ht_sub hx))).1)
      have hsup : t.1.sup' (Finset.mem_filter.mp t.2).2 Prod.snd ≤ Mfin.sup' hMne Prod.snd :=
        Finset.sup'_le _ _ fun x hx ↦ Finset.le_sup' Prod.snd (ht_sub hx)
      have hd1 : (0 : ℤ) ≤ (d + 1 : ℤ) := by omega
      exact ⟨x_t, hx1, hx2, by linarith [hx3 hπ_lat, mul_le_mul_of_nonneg_left hsup hd1]⟩
    let xtOf : Powne → (Fin d → ℤ) × ℤ := fun t ↦ (hex_xt t).choose
    have hxt_res : ∀ t, xtOf t ∈ residueClass A π := fun t ↦ (hex_xt t).choose_spec.1
    have hxt_iff : ∀ t y, (∀ x ∈ t.1, y - x ∈ vertexCone V) ↔ y - xtOf t ∈ vertexCone V :=
      fun t ↦ (hex_xt t).choose_spec.2.1
    let P : ℚ[X] := ∑ t : Powne, (-1 : ℚ[X]) ^ (#t.1 + 1) * Polynomial.X ^ (xtOf t).2.toNat
    have hser : residueGenSeries A π =
        (P : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (d + 1)).val := by
      have hPcoe : (P : PowerSeries ℚ) = ∑ t : Powne,
          PowerSeries.C ((-1 : ℚ) ^ (#t.1 + 1)) * PowerSeries.X ^ (xtOf t).2.toNat := by
        let φ : ℚ[X] →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
        change φ P = _; rw [map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hc : (-1 : ℚ[X]) ^ (#t.1 + 1) = Polynomial.C ((-1 : ℚ) ^ (#t.1 + 1)) := by simp
        change (((-1 : ℚ[X]) ^ (#t.1 + 1) * Polynomial.X ^ (xtOf t).2.toNat : ℚ[X]) :
          PowerSeries ℚ) = _
        rw [hc, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      rw [hPcoe, Finset.sum_mul]; ext h; rw [coeff_residueGenSeries, map_sum]
      let Sh := (finite_coneOver_height A h).toFinset
      let C : ((Fin d → ℤ) × ℤ) → Finset ((Fin d → ℤ) × ℤ) := fun x ↦
        Sh.filter (fun y ↦ y - x ∈ vertexCone V)
      have hbi : {y ∈ residueClass A π | y.2 = (h : ℤ)} = (Mfin.biUnion C : Set _) := by
        ext y; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, C,
          Finset.mem_filter, Sh, Set.Finite.mem_toFinset]
        exact ⟨fun ⟨hy, hy2⟩ ↦ by
            obtain ⟨x, hx, hyx⟩ := mem_residueClass_iff_exists_minimal.mp hy
            exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx,
              ⟨(mem_residueClass.mp hy).1, hy2⟩, hyx⟩,
          fun ⟨x, hx, ⟨_, hy2⟩, hyx⟩ ↦ ⟨mem_residueClass_iff_exists_minimal.mpr
            ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mp hx, hyx⟩, hy2⟩⟩
      have hinf : ∀ t : Powne,
          ((t.1.inf' (Finset.mem_filter.mp t.2).2 C : Finset _) : Set _) =
            {y : (Fin d → ℤ) × ℤ | y - xtOf t ∈ vertexCone V ∧ y.2 = (h : ℤ)} := fun t ↦ by
        ext y; rw [Finset.mem_coe, Finset.mem_inf']; simp only [C, Finset.mem_filter, Sh,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨fun hy ↦ ?_, fun ⟨hyxt, hy2⟩ x hxt ↦ ?_⟩
        · rcases (Finset.mem_filter.mp t.2).2 with ⟨x₁, hx₁⟩
          exact ⟨(hxt_iff t y).mp fun x hxt ↦ (hy x hxt).2, (hy x₁ hx₁).1.2⟩
        · have hcone : vertexCone V ≤ coneOver A := by
            rw [vertexCone_eq_coneOver]; exact coneOver_mono (simplexVertices_subset A)
          have hxt_cone : xtOf t ∈ coneOver A := (mem_residueClass.mp (hxt_res t)).1
          exact ⟨⟨by simpa using add_mem hxt_cone (hcone hyxt), hy2⟩,
            (hxt_iff t y).mpr hyxt x hxt⟩
      have hieQ : ((Mfin.biUnion C).card : ℚ) = ∑ t : Powne,
          (-1 : ℚ) ^ (#t.1 + 1) * ((t.1.inf' (Finset.mem_filter.mp t.2).2 C).card : ℚ) := by
        exact_mod_cast Finset.inclusion_exclusion_card_biUnion Mfin C
      rw [hbi, Set.ncard_coe_finset, hieQ]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hxt_cone : xtOf t ∈ coneOver A := (mem_residueClass.mp (hxt_res t)).1
      have hgen_t := congrArg (PowerSeries.coeff h)
        (coneTranslate_genSeries (card_simplexVertices_of_isSimplex hSimp)
          (affineIndependent_simplexVertices_of_isSimplex hSimp)
          (pointHeight_nonneg_of_mem_coneOver hxt_cone))
      rw [PowerSeries.coeff_mk] at hgen_t
      rw [mul_assoc, PowerSeries.coeff_C_mul, ← hgen_t, ← hinf t, Set.ncard_coe_finset]
    have hmul : (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A π =
        (P : PowerSeries ℚ) := by
      rw [hser, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1)), mul_assoc,
        ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ (d + 1), Units.inv_val, mul_one]
    have hHpos : 1 ≤ Mfin.sup' hMne Prod.snd := by
      rcases hMne with ⟨x₁, hx₁⟩
      obtain ⟨hx₁_cone, hx₁_lat⟩ := mem_residueClass.mp
        (isMinimalInResidue_iff.mp ((finite_isMinimalInResidue hSimp).mem_toFinset.mp hx₁)).1
      have hx₁0 := pointHeight_nonneg_of_mem_coneOver hx₁_cone
      have hx₁_ne0 : x₁.2 ≠ 0 := fun h0 ↦ by
        have hx₁_c0 : (x₁.1, (0 : ℤ)) ∈ coneOver A := by rw [← h0]; exact hx₁_cone
        have hx₁_1 : x₁.1 = 0 := by
          simpa using (mem_coneOver_iff_mem_nsmul (h := 0)).mp hx₁_c0
        exact hπ_lat (by simpa [show x₁ = 0 by ext <;> simp [hx₁_1, h0]] using neg_mem hx₁_lat)
      exact (by omega : 1 ≤ x₁.2).trans (Finset.le_sup' Prod.snd hx₁)
    have hbound_nn : 0 ≤ (d + 1 : ℤ) * Mfin.sup' hMne Prod.snd - (d : ℤ) := by nlinarith
    have hdeg : (P.natDegree : ℤ) ≤ (d + 1 : ℤ) * Mfin.sup' hMne Prod.snd - (d : ℤ) := by
      have hdeg_nat : P.natDegree ≤ ((d + 1 : ℤ) * Mfin.sup' hMne Prod.snd - (d : ℤ)).toNat :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦ by
          have h1 : ((-1 : ℚ[X]) ^ (#t.1 + 1) * Polynomial.X ^ (xtOf t).2.toNat).natDegree ≤
              (xtOf t).2.toNat := by
            refine (Polynomial.natDegree_mul_le ..).trans ?_
            rw [show (-1 : ℚ[X]) ^ (#t.1 + 1) = Polynomial.C ((-1 : ℚ) ^ (#t.1 + 1)) by simp,
              Polynomial.natDegree_C, zero_add]
            exact Polynomial.natDegree_X_pow_le _
          exact h1.trans (Int.toNat_le_toNat (hex_xt t).choose_spec.2.2)
      have hcast : (P.natDegree : ℤ) ≤
          (((d + 1 : ℤ) * Mfin.sup' hMne Prod.snd - (d : ℤ)).toNat : ℤ) := by
        exact_mod_cast hdeg_nat
      rwa [Int.toNat_of_nonneg hbound_nn] at hcast
    exact ⟨P, hmul, fun _ ↦ hdeg, le_max_of_le_left hdeg⟩

/-- Rationality and degree bound on non-origin residue classes: when $A - A$ generates
$\mathbb{Z}^d$, $\Delta_A$ is a $d$-simplex, and $\bm{\pi} \notin \Lambda$,
$\mathcal{S}_{\bm{\pi}}(t) = P(t) / (1 - t)^{d + 1}$ with $\deg P \le (d + 1) \max_i H_i - d$. -/
theorem residueGenSeries_degBound_of_notMem_vertexLattice {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A))
    {π : (Fin d → ℤ) × ℤ} (hπ : π ∉ vertexLattice (simplexVertices A)) :
    ∃ P : ℚ[X],
      (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A π =
        (P : PowerSeries ℚ) ∧
      (P.natDegree : ℤ) ≤
        (d + 1 : ℤ) * ((finite_isMinimalInResidue hSimp (π := π)).toFinset.sup'
          (by obtain ⟨x, hx⟩ := minimalInResidue_nonempty hGen hSimp π
              exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx⟩) Prod.snd) -
          (d : ℤ) := by
  obtain ⟨P, h1, h2, _⟩ := residueGenSeries_inclusion_exclusion hGen hSimp π
  exact ⟨P, h1, h2 hπ⟩

/-- Sharp rationality and degree bound across all residue classes $\bm{\pi}$:
$\mathcal{S}_{\bm{\pi}}(t) = P(t) / (1 - t)^{d + 1}$ with
$\deg P \le \max((d + 1) \max_i H_i - d, 0)$. -/
theorem residueGenSeries_degBound {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A))
    (π : (Fin d → ℤ) × ℤ) :
    ∃ P : ℚ[X],
      (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A π =
        (P : PowerSeries ℚ) ∧
      (P.natDegree : ℤ) ≤
        max ((d + 1 : ℤ) * ((finite_isMinimalInResidue hSimp (π := π)).toFinset.sup'
          (by obtain ⟨x, hx⟩ := minimalInResidue_nonempty hGen hSimp π
              exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx⟩) Prod.snd) -
          (d : ℤ)) 0 := by
  obtain ⟨P, h1, _, h3⟩ := residueGenSeries_inclusion_exclusion hGen hSimp π
  exact ⟨P, h1, h3⟩

/-- Counterexample witnessing the origin-class edge case in $(d + 1) \max_i H_i - d$: for
$A = \{0, 1\} \subseteq \mathbb{Z}^1$ and $\bm{\pi} = (0, 0) \in \Pi$, $A - A$ generates
$\mathbb{Z}^1$, $\Delta_A$ is a $1$-simplex, $(0, 0)$ is the unique minimal element of
$\mathcal{S}_{(0, 0)}$ ($\max_i H_i = 0$), and $(1 - X)^2 \mathcal{S}_{(0, 0)}(X) = P$ forces
$P = 1$ with $\mathrm{natDegree}(P) = 0 > -1 = (1 + 1) \cdot 0 - 1$. -/
theorem residueGenSeries_origin_counterexample :
    let A : Finset (Fin 1 → ℤ) := {![0], ![1]}
    GeneratesIntLattice A ∧
      Convex.IsSimplex (convexHullA A) ∧
      (0 : (Fin 1 → ℤ) × ℤ) ∈ fundamentalParallelepiped (simplexVertices A) ∧
      {x | IsMinimalInResidue A 0 x} = {0} ∧
      ∀ P : ℚ[X],
        (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 * residueGenSeries A 0 = (P : PowerSeries ℚ) →
          P = 1 ∧ ¬ ((P.natDegree : ℤ) ≤ (1 + 1 : ℤ) * (0 : ℤ) - 1) := by
  intro A
  have hGen : GeneratesIntLattice A := by
    rw [generatesIntLattice_iff_closure_eq_top_of_zero_mem
      (by simp [A, show (0 : Fin 1 → ℤ) = ![0] by ext i; fin_cases i; rfl]), eq_top_iff]
    intro x _; rw [show x = x 0 • ![1] by ext i; fin_cases i; simp]
    exact zsmul_mem (AddSubgroup.subset_closure (by simp [A])) (x 0)
  have hSimp : Convex.IsSimplex (convexHullA A) :=
    isSimplex_convexHullA_fin_one_of_zero_of_max (b := 1) Nat.one_pos (by simp [A]) (by simp [A])
      (by rintro z hz; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp)
  refine ⟨hGen, hSimp, zero_mem_fundamentalParallelepiped _, ?_, fun P hP ↦ ?_⟩
  · ext x; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact isMinimalInResidue_iff_eq_zero_of_mem_vertexLattice hSimp (zero_mem _)
  · have horig := residueGenSeries_origin hSimp (zero_mem (vertexLattice (simplexVertices A)))
    have heq1 : P = 1 := Polynomial.coe_inj.mp (by simpa using hP.symm.trans horig)
    exact ⟨heq1, by rw [heq1, Polynomial.natDegree_one]; omega⟩

/-! ### 2. Effective Khovanskii Polynomiality for Simplicial Sumsets -/

/-- Effective Khovanskii polynomiality with degree bound: when $A - A$ generates $\mathbb{Z}^d$
and $\Delta_A$ is a $d$-dimensional simplex, there exists $p \in \mathbb{Q}[X]$ of degree at most
$d$ such that $|hA| = p(h)$ for all $h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 1 - 3d$. -/
theorem effectiveKhovanskii_simplex_natDegree_le {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A)) :
    ∃ p : ℚ[X], p.natDegree ≤ d ∧
      ∀ h : ℕ, MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
          ((d + 1).factorial : ℝ) - 1 - 3 * (d : ℝ) ≤ (h : ℝ) →
        (#(h • A) : ℚ) = p.eval (h : ℚ) := by
  classical
  let V := simplexVertices A; let D : ℕ := (vertexLattice V).index
  have hDreal : (D : ℝ) =
      MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) * (d.factorial : ℝ) :=
    cast_index_vertexLattice_eq_volume_mul_factorial hSimp
  let Pfin := (finite_fundamentalParallelepiped V).toFinset
  have hexP : ∀ π ∈ Pfin, ∃ P : ℚ[X],
      (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * residueGenSeries A π =
        (P : PowerSeries ℚ) ∧
      (P.natDegree : ℤ) ≤ max ((D : ℤ) * (d + 1 : ℤ) - 1 - 2 * (d : ℤ)) 0 := fun π _ ↦ by
    obtain ⟨P, h1, h2⟩ := residueGenSeries_degBound hGen hSimp π
    refine ⟨P, h1, h2.trans (max_le_max ?_ le_rfl)⟩
    have hMne : (finite_isMinimalInResidue hSimp (π := π)).toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := minimalInResidue_nonempty hGen hSimp π
      exact ⟨x, (finite_isMinimalInResidue hSimp).mem_toFinset.mpr hx⟩
    have hsup : (finite_isMinimalInResidue hSimp (π := π)).toFinset.sup' hMne Prod.snd ≤
        (D : ℤ) - 1 := Finset.sup'_le _ _ fun x hx ↦
      pointHeight_le_index_sub_one_of_isMinimalInResidue hSimp
        ((finite_isMinimalInResidue hSimp).mem_toFinset.mp hx)
    nlinarith
  let Ptot : ℚ[X] := ∑ π ∈ Pfin.attach, (hexP π.1 π.2).choose
  have hPtot_ser : (1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * cardGenSeries A =
      (Ptot : PowerSeries ℚ) := by
    let φ : ℚ[X] →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
    change _ = φ Ptot
    rw [cardGenSeries_eq_sum_residueGenSeries hSimp, Finset.mul_sum, ← Finset.sum_attach Pfin,
      map_sum]
    exact Finset.sum_congr rfl fun π _ ↦ (hexP π.1 π.2).choose_spec.1
  have hcard_ser : cardGenSeries A =
      (Ptot : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (d + 1)).val := by
    calc cardGenSeries A
        = (PowerSeries.invOneSubPow ℚ (d + 1)).val *
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ (d + 1) * cardGenSeries A) := by
          rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ (d + 1),
            Units.val_inv, one_mul]
      _ = (Ptot : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (d + 1)).val := by
          rw [hPtot_ser, mul_comm]
  have hPtot_deg : (Ptot.natDegree : ℤ) ≤ max ((D : ℤ) * (d + 1 : ℤ) - 1 - 2 * (d : ℤ)) 0 := by
    have hmax0 : 0 ≤ max ((D : ℤ) * (d + 1 : ℤ) - 1 - 2 * (d : ℤ)) 0 := le_max_right _ _
    have hnat : Ptot.natDegree ≤ (max ((D : ℤ) * (d + 1 : ℤ) - 1 - 2 * (d : ℤ)) 0).toNat :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun π _ ↦ by
        have hπ := (hexP π.1 π.2).choose_spec.2
        have hm := Int.toNat_of_nonneg hmax0
        omega
    have hcast : (Ptot.natDegree : ℤ) ≤
        ((max ((D : ℤ) * (d + 1 : ℤ) - 1 - 2 * (d : ℤ)) 0).toNat : ℤ) := by
      exact_mod_cast hnat
    rwa [Int.toNat_of_nonneg hmax0] at hcast
  let p : ℚ[X] := Polynomial.hilbertPoly Ptot (d + 1)
  have hp_deg : p.natDegree ≤ d := by
    change (∑ k ∈ Ptot.support, Ptot.coeff k • Polynomial.preHilbertPoly ℚ d k).natDegree ≤ d
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_preHilbertPoly ℚ d k).le
  refine ⟨p, hp_deg, fun h hh ↦ ?_⟩
  have hhZ : (D : ℤ) * (d + 1 : ℤ) - 1 - 3 * (d : ℤ) ≤ (h : ℤ) := by
    have hfac : ((d + 1).factorial : ℝ) = (d.factorial : ℝ) * (d + 1 : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hreal : (D : ℝ) * (d + 1 : ℝ) - 1 - 3 * (d : ℝ) ≤ (h : ℝ) := by
      linarith [hh, show MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
        ((d + 1).factorial : ℝ) = (D : ℝ) * (d + 1 : ℝ) by rw [hfac, ← mul_assoc, hDreal]]
    exact_mod_cast hreal
  have hdeg_le_hd : Ptot.natDegree ≤ h + d := by
    have h1 : (Ptot.natDegree : ℤ) ≤ (h : ℤ) + (d : ℤ) := by omega
    exact_mod_cast h1
  have hcoeff := congrArg (PowerSeries.coeff h) hcard_ser
  rw [coeff_cardGenSeries] at hcoeff; rw [hcoeff]
  change _ = (∑ k ∈ Ptot.support, Ptot.coeff k • Polynomial.preHilbertPoly ℚ d k).eval (h : ℚ)
  rw [Polynomial.eval_finsetSum]; simp only [Polynomial.eval_smul, smul_eq_mul]
  have hPsum : (Ptot : PowerSeries ℚ) =
      ∑ k ∈ Ptot.support, PowerSeries.C (Ptot.coeff k) * PowerSeries.X ^ k := by
    ext m; rw [Polynomial.coeff_coe, map_sum]
    by_cases hm : m ∈ Ptot.support
    · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm.symm])
        (fun hnot ↦ False.elim (hnot hm))]; simp
    · rw [Polynomial.notMem_support_iff.mp hm]
      exact (Finset.sum_eq_zero fun k hk ↦ by simp [show m ≠ k from fun e ↦ hm (e ▸ hk)]).symm
  rw [hPsum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ h + d := (Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg_le_hd
  rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d hk_le, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hkh
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + (h - k) = h + d - k by omega]
  · simp [Nat.choose_eq_zero_of_lt (by omega : h + d - k < d)]

/-- Effective Khovanskii theorem for simplicial sumsets: if $A \subseteq \mathbb{Z}^d$ is a
finite set such that $A - A$ generates $\mathbb{Z}^d$ additively and $\Delta_A$ is a
$d$-dimensional simplex, then there exists a polynomial $p \in \mathbb{Q}[X]$ such that
$|hA| = p(h)$ for all nonnegative integers $h \ge \mathrm{vol}(\Delta_A) \cdot (d + 1)! - 1 -
3d$. -/
theorem effectiveKhovanskii_simplex {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hGen : GeneratesIntLattice A) (hSimp : Convex.IsSimplex (convexHullA A)) :
    ∃ p : ℚ[X],
      ∀ h : ℕ, MeasureTheory.Measure.real MeasureTheory.volume (convexHullA A) *
          ((d + 1).factorial : ℝ) - 1 - 3 * (d : ℝ) ≤ (h : ℝ) →
        (#(h • A) : ℚ) = p.eval (h : ℚ) := by
  obtain ⟨p, _, hp⟩ := effectiveKhovanskii_simplex_natDegree_le hGen hSimp; exact ⟨p, hp⟩

end Papers.arxiv_2009_02140
