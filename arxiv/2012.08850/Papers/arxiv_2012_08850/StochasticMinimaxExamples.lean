module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850 (v1), https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08850.StochasticMinimax

/-!
# Counterexample and Non-Vacuity Witness for Stochastic Min-Max Equality

This module formalizes a concrete counterexample showing the necessity of convexity for the
Shapiro--Kleywegt stochastic min-max equality together with a two-dimensional non-vacuity
witness on a non-singleton probability segment, anchored to the Appendix of Cherukuri and Hota,
*Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets* (`arXiv:2012.08850v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08850.stochastic_minimax_counterexample_without_convexity`: concrete
  disproof of the un-repaired statement on $\Xi = \mathbb{R}$, $n = 1$, and the non-convex
  two-point weakly compact family $\mathcal{M} = \{\delta_0, \delta_1\}$, exhibiting a strict
  gap $0 \ne -1/4$.
* `Papers.arxiv_2012_08850.stochastic_minimax_segment_witness`: two-dimensional non-vacuity
  witness on `EuclideanSpace ℝ (Fin 2)` and the non-singleton convex compact probability segment
  `Papers.arxiv_2012_08850.probSegment` joining $\delta_0$ and $\delta_1$, simultaneously
  instantiating `Papers.arxiv_2012_08850.stochastic_minimax_ereal` and
  `Papers.arxiv_2012_08850.stochastic_minimax_real`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Appendix:

*  (lines 547--553):
  `Papers.arxiv_2012_08850.stochastic_minimax_counterexample_without_convexity` and
  `Papers.arxiv_2012_08850.stochastic_minimax_segment_witness`.

## Formalization Notes

* In `arXiv:2012.08850v1`, Appendix  (citing Shapiro and Kleywegt,
  2002) states $\mathcal{M}$ as a nonempty and weakly compact set of probability measures on
  $(\Xi, \mathcal{B}(\Xi))$ without stating convexity of $\mathcal{M}$. Without convexity, the
  two-point set $\mathcal{M} = \{\delta_0, \delta_1\}$ on $\Xi = \mathbb{R}$ with
  $T = V = \mathbb{R}$ and $g(t, \xi) = \cos(\pi \xi)\, t + t^2$ is nonempty and weakly compact
  and satisfies every stated hypothesis at $\bar{t} = 0$, yet has minimax value $0$ and maximin
  value $-1/4$ (`Papers.arxiv_2012_08850.stochastic_minimax_counterexample_without_convexity`).
  Adding `Papers.arxiv_2012_08850.IsConvexProbSet M` restores the Shapiro--Kleywegt min-max
  equality (`Papers.arxiv_2012_08850.stochastic_minimax_ereal`,
  `Papers.arxiv_2012_08850.stochastic_minimax_real`), instantiated on a non-singleton convex
  compact segment in `Papers.arxiv_2012_08850.stochastic_minimax_segment_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private lemma ereal_coe_sSup_image {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (f '' s)) :
    ((sSup (f '' s) : ℝ) : EReal) = sSup ((fun x ↦ (f x : EReal)) '' s) := by
  refine le_antisymm ?_ ?_
  · generalize hS : sSup ((fun x ↦ (f x : EReal)) '' s) = S
    induction S using EReal.rec with
    | bot =>
      obtain ⟨x₀, hx₀⟩ := hs
      have hle : (f x₀ : EReal) ≤ ⊥ := hS ▸ le_sSup ⟨x₀, hx₀, rfl⟩
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp hle))
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr (csSup_le (hs.image f) ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hle : (f x : EReal) ≤ (r : EReal) := hS ▸ le_sSup ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
    | top => exact le_top
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)

private lemma ereal_coe_sInf_image {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (f '' s)) :
    ((sInf (f '' s) : ℝ) : EReal) = sInf ((fun x ↦ (f x : EReal)) '' s) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
  · generalize hI : sInf ((fun x ↦ (f x : EReal)) '' s) = I
    induction I using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr (le_csInf (hs.image f) ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hle : (r : EReal) ≤ (f x : EReal) := hI ▸ sInf_le ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
    | top =>
      obtain ⟨x₀, hx₀⟩ := hs
      have hle : ⊤ ≤ (f x₀ : EReal) := hI ▸ sInf_le ⟨x₀, hx₀, rfl⟩
      exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp hle))

private lemma dirac_zero_ne_dirac_one :
    (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) ≠
      ⟨Measure.dirac (1 : ℝ), inferInstance⟩ := by
  intro h
  have h0 :
      ((⟨Measure.dirac (0 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) {(0 : ℝ)} =
        ((⟨Measure.dirac (1 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) {(0 : ℝ)} :=
    congr_arg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ) {(0 : ℝ)}) h
  simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] at h0

private lemma isBounded_range_cos_mul_add (c d : ℝ) (hd : 0 ≤ d) :
    Bornology.IsBounded (Set.range fun ξ : ℝ ↦ Real.cos (Real.pi * ξ) * c + d) := by
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
  refine ⟨|c| + d, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hcos : |Real.cos (Real.pi * ξ) * c| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  exact (abs_add_le _ _).trans (by linarith [abs_of_nonneg hd])

private lemma sInf_linear_add_sq_univ (c : ℝ) :
    sInf ((fun t : EuclideanSpace ℝ (Fin 1) ↦ c * t 0 + (t 0) ^ 2) '' Set.univ) =
      -c ^ 2 / 4 := by
  let tOpt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ -c / 2
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-c ^ 2 / 4, ?_⟩ ⟨tOpt, Set.mem_univ _, ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      nlinarith [sq_nonneg (t 0 + c / 2)]
    · dsimp only [tOpt]
      ring
  · refine le_csInf ⟨_, ⟨0, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    nlinarith [sq_nonneg (t 0 + c / 2)]

private lemma toNNReal_add_toNNReal_eq_one {a b : ℝ≥0∞} (hab : a + b = 1) :
    (a.toNNReal : ℝ) + (b.toNNReal : ℝ) = 1 := by
  have ha_top : a ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_top : b ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hab_nn : a.toNNReal + b.toNNReal = 1 :=
    ENNReal.coe_injective (by simp [ENNReal.coe_toNNReal ha_top, ENNReal.coe_toNNReal hb_top, hab])
  exact_mod_cast hab_nn

private lemma integral_convexComb_dirac_zero_one
    (t : EuclideanSpace ℝ (Fin 2)) {a b : ℝ≥0∞} (hab : a + b = 1) :
    ∫ ξ, (Real.cos (Real.pi * ξ) * t 0 + (t 0) ^ 2 + (t 1) ^ 2) ∂
      (ProbabilityMeasure.convexComb hab
        ⟨Measure.dirac (0 : ℝ), inferInstance⟩
        ⟨Measure.dirac (1 : ℝ), inferInstance⟩ : Measure ℝ) =
      ((a.toNNReal : ℝ) - (b.toNNReal : ℝ)) * t 0 + (t 0) ^ 2 + (t 1) ^ 2 := by
  let P₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let P₁ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
  let h : ℝ → ℝ := fun ξ ↦ Real.cos (Real.pi * ξ) * t 0 + (t 0) ^ 2 + (t 1) ^ 2
  have ha_top : a ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_top : b ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hInt0 : Integrable h (P₀ : Measure ℝ) := integrable_dirac (by simp [h])
  have hInt1 : Integrable h (P₁ : Measure ℝ) := integrable_dirac (by simp [h])
  have h0 : ∫ ξ, h ξ ∂(P₀ : Measure ℝ) = t 0 + (t 0) ^ 2 + (t 1) ^ 2 := by simp [P₀, h]
  have h1 : ∫ ξ, h ξ ∂(P₁ : Measure ℝ) = -t 0 + (t 0) ^ 2 + (t 1) ^ 2 := by simp [P₁, h]
  change ∫ ξ, h ξ ∂(ProbabilityMeasure.convexComb hab P₀ P₁ : Measure ℝ) = _
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hInt0.smul_measure ha_top) (hInt1.smul_measure hb_top),
    ← ENNReal.coe_toNNReal ha_top, ← ENNReal.coe_toNNReal hb_top,
    Measure.coe_nnreal_smul, Measure.coe_nnreal_smul,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, h0, h1]
  simp only [ENNReal.toNNReal_coe, NNReal.smul_def, smul_eq_mul]
  have hab_real := toNNReal_add_toNNReal_eq_one hab
  nlinarith

end Helpers

/-! ### Counterexample without convexity and intended-domain segment witness -/

section CounterexampleAndWitness

/-- **Counterexample to stochastic min-max equality without convexity of $\mathcal{M}$**: on
$\Xi = \mathbb{R}$, $n = 1$ (`EuclideanSpace ℝ (Fin 1)`), $T = V = \mathbb{R}^1$, the two-point
family $\mathcal{M} = \{\delta_0, \delta_1\}$ is nonempty and weakly compact, is not convex
(`¬ Papers.arxiv_2012_08850.IsConvexProbSet M`), and together with
$g(t, \xi) = \cos(\pi \xi)\, t_0 + t_0^2$ and $\bar{t} = 0$ satisfies every stated hypothesis of
the un-repaired appendix min-max statement (including boundedness and continuity of $g(t, \cdot)$
for every $t$), yet the minimax value is $0$ while the maximin value is $-1 / 4$ in both `ℝ` and
`EReal`. -/
theorem stochastic_minimax_counterexample_without_convexity :
    let P₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    let P₁ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
    let M : Set (ProbabilityMeasure ℝ) := {P₀, P₁}
    let T : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let V : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
      fun p ↦ Real.cos (Real.pi * p.2) * p.1 0 + (p.1 0) ^ 2
    let tBar : EuclideanSpace ℝ (Fin 1) := 0
    M.Nonempty ∧ IsCompact M ∧ ¬ IsConvexProbSet M ∧
      IsClosed T ∧ Convex ℝ T ∧ Convex ℝ V ∧ T ⊆ interior V ∧
      (∀ t ∈ V, Measurable (fun ξ ↦ g (t, ξ))) ∧
      (∀ t ∈ V, ∀ P ∈ M, Integrable (fun ξ ↦ g (t, ξ)) (P : Measure ℝ)) ∧
      (∀ t ∈ V,
        BddAbove ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) ∧
      (∀ ξ : ℝ, ConvexOn ℝ V (fun t ↦ g (t, ξ))) ∧
      tBar ∈ T ∧
      IsMinOn
        (fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M))
        T tBar ∧
      (∀ t : EuclideanSpace ℝ (Fin 1),
        Bornology.IsBounded (Set.range fun ξ ↦ g (t, ξ)) ∧
          Continuous (fun ξ ↦ g (t, ξ)) ∧
          UpperSemicontinuous (fun ξ ↦ g (t, ξ))) ∧
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) '' T) = 0 ∧
      sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T)) '' M) = -1 / 4 ∧
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' M)) '' T) = 0 ∧
      sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
          ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' T)) '' M) = (-1 / 4 : EReal) ∧
      (0 : EReal) ≠ (-1 / 4 : EReal) := by
  intro P₀ P₁ M T V g tBar
  have hM_ne : M.Nonempty := ⟨P₀, by simp [M]⟩
  have hM_fin : M.Finite := (Set.finite_singleton P₁).insert P₀
  have hM_comp : IsCompact M := hM_fin.isCompact
  have hM_not_conv : ¬ IsConvexProbSet M :=
    not_isConvexProbSet_pair dirac_zero_ne_dirac_one
  have hg_cont : ∀ t : EuclideanSpace ℝ (Fin 1), Continuous (fun ξ : ℝ ↦ g (t, ξ)) := fun t ↦ by
    dsimp only [g]; fun_prop
  have hg_bdd : ∀ t : EuclideanSpace ℝ (Fin 1),
      Bornology.IsBounded (Set.range fun ξ : ℝ ↦ g (t, ξ)) :=
    fun t ↦ isBounded_range_cos_mul_add (t 0) ((t 0) ^ 2) (sq_nonneg _)
  have hint_P0 : ∀ t : EuclideanSpace ℝ (Fin 1),
      ∫ ξ, g (t, ξ) ∂(P₀ : Measure ℝ) = t 0 + (t 0) ^ 2 := fun t ↦ by simp [P₀, g, integral_dirac]
  have hint_P1 : ∀ t : EuclideanSpace ℝ (Fin 1),
      ∫ ξ, g (t, ξ) ∂(P₁ : Measure ℝ) = -t 0 + (t 0) ^ 2 := fun t ↦ by simp [P₁, g, integral_dirac]
  have hconv : ∀ ξ : ℝ, ConvexOn ℝ V (fun t ↦ g (t, ξ)) := fun ξ ↦ by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [g]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith [mul_nonneg ha hb, sq_nonneg (t₁ 0 - t₂ 0)]
  have hsup_eq : ∀ t : EuclideanSpace ℝ (Fin 1),
      sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M) =
        max (t 0 + (t 0) ^ 2) (-t 0 + (t 0) ^ 2) := fun t ↦ by
    have himg : (fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M =
        {t 0 + (t 0) ^ 2, -t 0 + (t 0) ^ 2} := by simp [M, hint_P0, hint_P1]
    rw [himg, csSup_pair]
  have hsup_nonneg : ∀ t : EuclideanSpace ℝ (Fin 1),
      0 ≤ max (t 0 + (t 0) ^ 2) (-t 0 + (t 0) ^ 2) := fun t ↦ by
    rcases le_total 0 (t 0) with ht0 | ht0
    · exact le_trans (by nlinarith [sq_nonneg (t 0)]) (le_max_left _ _)
    · exact le_trans (by nlinarith [sq_nonneg (t 0)]) (le_max_right _ _)
  have htBar_val :
      sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (tBar, ξ) ∂(P : Measure ℝ)) '' M) = 0 := by
    rw [hsup_eq]; simp [tBar]
  have htBar_min : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M))
      T tBar := fun t _ ↦ by
    change sSup _ ≤ sSup _; rw [htBar_val, hsup_eq]; exact hsup_nonneg t
  have hminimax_real :
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) '' T) = 0 := by
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; dsimp only; rw [hsup_eq]; exact hsup_nonneg t⟩
        ⟨tBar, Set.mem_univ _, htBar_val⟩)
      (le_csInf ⟨_, ⟨tBar, Set.mem_univ _, rfl⟩⟩
        (by rintro _ ⟨t, -, rfl⟩; dsimp only; rw [hsup_eq]; exact hsup_nonneg t))
  have hinf_P0 : sInf ((fun t ↦ ∫ ξ, g (t, ξ) ∂(P₀ : Measure ℝ)) '' T) = -1 / 4 := by
    have hfun : (fun t ↦ ∫ ξ, g (t, ξ) ∂(P₀ : Measure ℝ)) = fun t ↦ 1 * t 0 + (t 0) ^ 2 := by
      ext t; rw [hint_P0, one_mul]
    simpa [hfun, T] using sInf_linear_add_sq_univ 1
  have hinf_P1 : sInf ((fun t ↦ ∫ ξ, g (t, ξ) ∂(P₁ : Measure ℝ)) '' T) = -1 / 4 := by
    have hfun : (fun t ↦ ∫ ξ, g (t, ξ) ∂(P₁ : Measure ℝ)) = fun t ↦ (-1) * t 0 + (t 0) ^ 2 := by
      ext t; rw [hint_P1]; ring
    simpa [hfun, T] using sInf_linear_add_sq_univ (-1)
  have hmaximin_real :
      sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T)) '' M) = -1 / 4 := by
    have himg : (fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
        ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T)) '' M = {-1 / 4} := by
      ext r; simp [M, hinf_P0, hinf_P1]
    rw [himg, csSup_singleton]
  have hminimax_ereal :
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' M)) '' T) = 0 := by
    have hcoe :
        ((sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
            ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) '' T) : ℝ) : EReal) =
          sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
            ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' M)) '' T) := by
      rw [ereal_coe_sInf_image ⟨tBar, Set.mem_univ _⟩ ⟨0, by
        rintro _ ⟨t, -, rfl⟩; dsimp only; rw [hsup_eq]; exact hsup_nonneg t⟩]
      congr 1; ext z; simp only [Set.mem_image]
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
      rw [ereal_coe_sSup_image hM_ne (hM_fin.image _).bddAbove]
    rw [← hcoe, hminimax_real]; rfl
  have hneg_quarter_ereal : ((-1 / 4 : ℝ) : EReal) = (-1 / 4 : EReal) := by
    rw [EReal.coe_div, EReal.coe_neg, EReal.coe_one]; rfl
  have hmaximin_ereal :
      sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
          ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' T)) '' M) = (-1 / 4 : EReal) := by
    have hbdd_below : ∀ P ∈ M, BddBelow ((fun t ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T) := by
      rintro P (rfl | rfl)
      · refine ⟨-1 / 4, ?_⟩
        rintro _ ⟨t, -, rfl⟩
        dsimp only
        rw [hint_P0]
        nlinarith [sq_nonneg (t 0 + 1 / 2)]
      · refine ⟨-1 / 4, ?_⟩
        rintro _ ⟨t, -, rfl⟩
        dsimp only
        rw [hint_P1]
        nlinarith [sq_nonneg (t 0 - 1 / 2)]
    have hcoe :
        ((sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
            ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T)) '' M) : ℝ) : EReal) =
          sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
            ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' T)) '' M) := by
      rw [ereal_coe_sSup_image hM_ne (hM_fin.image _).bddAbove]
      congr 1; ext z; simp only [Set.mem_image]
      refine exists_congr fun P ↦ and_congr_right fun hP ↦ ?_
      rw [ereal_coe_sInf_image ⟨tBar, Set.mem_univ _⟩ (hbdd_below P hP)]
    rw [← hcoe, hmaximin_real, hneg_quarter_ereal]
  have hne_ereal : (0 : EReal) ≠ (-1 / 4 : EReal) := by
    rw [← hneg_quarter_ereal]
    intro h
    have hreal : (0 : ℝ) = -1 / 4 := EReal.coe_eq_coe_iff.mp h
    norm_num at hreal
  refine ⟨hM_ne, hM_comp, hM_not_conv, isClosed_univ, convex_univ, convex_univ, by simp [T, V],
    fun t _ ↦ (hg_cont t).measurable, fun t _ P hP ↦ ?_, fun t _ ↦ (hM_fin.image _).bddAbove,
    hconv, Set.mem_univ tBar, htBar_min,
    fun t ↦ ⟨hg_bdd t, hg_cont t, (hg_cont t).upperSemicontinuous⟩,
    hminimax_real, hmaximin_real, hminimax_ereal, hmaximin_ereal, hne_ereal⟩
  rcases hP with rfl | rfl <;> exact integrable_dirac (by simp)

/-- **Two-dimensional non-vacuity witness on a non-singleton probability segment**: on $\Xi =
\mathbb{R}$, $n = 2$ (`EuclideanSpace ℝ (Fin 2)`), noncompact $T = V = \mathbb{R}^2$, and the
non-singleton convex weakly compact segment `Papers.arxiv_2012_08850.probSegment` joining
$\delta_0$ and $\delta_1$, the integrand
$g(t, \xi) = \cos(\pi \xi)\, t_0 + t_0^2 + t_1^2$ at $\bar{t} = 0$ satisfies all hypotheses of
both `Papers.arxiv_2012_08850.stochastic_minimax_ereal` and
`Papers.arxiv_2012_08850.stochastic_minimax_real`, closing the non-convex duality gap to
common minimax/maximin value $0$ in both `EReal` and `ℝ`. -/
theorem stochastic_minimax_segment_witness :
    let P₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    let P₁ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
    let M : Set (ProbabilityMeasure ℝ) := probSegment P₀ P₁
    let T : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let V : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun p ↦ Real.cos (Real.pi * p.2) * p.1 0 + (p.1 0) ^ 2 + (p.1 1) ^ 2
    let tBar : EuclideanSpace ℝ (Fin 2) := 0
    M.Nontrivial ∧ M.Nonempty ∧ IsConvexProbSet M ∧ IsCompact M ∧
      ¬ IsCompact T ∧ IsClosed T ∧ Convex ℝ T ∧ Convex ℝ V ∧ T ⊆ interior V ∧
      (∀ t ∈ V, ∀ P ∈ M, Integrable (fun ξ ↦ g (t, ξ)) (P : Measure ℝ)) ∧
      (∀ t ∈ V,
        BddAbove ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) ∧
      (∀ P ∈ M, BddBelow ((fun t ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T)) ∧
      (∀ ξ : ℝ, ConvexOn ℝ V (fun t ↦ g (t, ξ))) ∧
      tBar ∈ T ∧
      IsMinOn
        (fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M))
        T tBar ∧
      (∀ᶠ t in 𝓝 tBar,
        Bornology.IsBounded (Set.range fun ξ ↦ g (t, ξ)) ∧
          UpperSemicontinuous (fun ξ ↦ g (t, ξ))) ∧
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' M)) '' T) =
        sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
          ((∫ ξ, g (t, ξ) ∂(P : Measure ℝ) : ℝ) : EReal)) '' T)) '' M) ∧
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) '' T) =
        sSup ((fun P : ProbabilityMeasure ℝ ↦ sInf ((fun t ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T)) '' M) ∧
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) '' T) = 0 := by
  intro P₀ P₁ M T V g tBar
  have hM_nt : M.Nontrivial := probSegment_nontrivial dirac_zero_ne_dirac_one
  have hM_ne : M.Nonempty := probSegment_nonempty P₀ P₁
  have hM_conv : IsConvexProbSet M := isConvexProbSet_probSegment P₀ P₁
  have hM_comp : IsCompact M := isCompact_probSegment P₀ P₁
  have hT_not_comp : ¬ IsCompact T := by
    intro hcomp
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin 2)))
      |>.mp hcomp.isBounded
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then max C 0 + 1 else 0
    have hu := hC (Set.mem_univ u)
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    have hu0 : u 0 = max C 0 + 1 := rfl
    rw [hu0, abs_of_nonneg (by linarith [le_max_right C 0])] at h0
    linarith [le_max_left C 0]
  have hg_cont : ∀ t : EuclideanSpace ℝ (Fin 2), Continuous (fun ξ : ℝ ↦ g (t, ξ)) := fun t ↦ by
    dsimp only [g]; fun_prop
  have hg_bdd : ∀ t : EuclideanSpace ℝ (Fin 2),
      Bornology.IsBounded (Set.range fun ξ : ℝ ↦ g (t, ξ)) := fun t ↦ by
    have heq : (fun ξ : ℝ ↦ g (t, ξ)) =
        fun ξ : ℝ ↦ Real.cos (Real.pi * ξ) * t 0 + ((t 0) ^ 2 + (t 1) ^ 2) := by
      ext ξ; dsimp only [g]; ring
    rw [heq]
    exact isBounded_range_cos_mul_add (t 0) ((t 0) ^ 2 + (t 1) ^ 2) (by positivity)
  have hint : ∀ t ∈ V, ∀ P ∈ M, Integrable (fun ξ ↦ g (t, ξ)) (P : Measure ℝ) := fun t _ P _ ↦ by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (hg_bdd t)
    refine Integrable.of_bound (hg_cont t).measurable.aestronglyMeasurable C
      (Eventually.of_forall fun ξ ↦ ?_)
    simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨ξ, rfl⟩
  have hint_P0 : ∀ t : EuclideanSpace ℝ (Fin 2),
      ∫ ξ, g (t, ξ) ∂(P₀ : Measure ℝ) = t 0 + (t 0) ^ 2 + (t 1) ^ 2 := fun t ↦ by simp [P₀, g]
  have hint_P1 : ∀ t : EuclideanSpace ℝ (Fin 2),
      ∫ ξ, g (t, ξ) ∂(P₁ : Measure ℝ) = -t 0 + (t 0) ^ 2 + (t 1) ^ 2 := fun t ↦ by simp [P₁, g]
  have hbdd : ∀ t ∈ V,
      BddAbove ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M) := by
    intro t _
    refine ⟨|t 0| + (t 0) ^ 2 + (t 1) ^ 2, ?_⟩
    rintro _ ⟨P, ⟨a, b, hab, rfl⟩, rfl⟩
    dsimp only [g]
    rw [integral_convexComb_dirac_zero_one t hab]
    have hab_real := toNNReal_add_toNNReal_eq_one hab
    have hcoeff : |(a.toNNReal : ℝ) - (b.toNNReal : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [NNReal.coe_nonneg a.toNNReal],
        by linarith [NNReal.coe_nonneg b.toNNReal]⟩
    have hprod : ((a.toNNReal : ℝ) - (b.toNNReal : ℝ)) * t 0 ≤ |t 0| :=
      (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hcoeff)
    linarith
  have hbdd_below : ∀ P ∈ M, BddBelow ((fun t ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' T) := by
    rintro P ⟨a, b, hab, rfl⟩
    refine ⟨-1 / 4, ?_⟩
    rintro _ ⟨t, -, rfl⟩
    dsimp only [g]
    rw [integral_convexComb_dirac_zero_one t hab]
    have hab_real := toNNReal_add_toNNReal_eq_one hab
    let c : ℝ := (a.toNNReal : ℝ) - (b.toNNReal : ℝ)
    have hc_sq : c ^ 2 ≤ 1 := by
      have hc1 : -1 ≤ c := by dsimp [c]; linarith [NNReal.coe_nonneg a.toNNReal]
      have hc2 : c ≤ 1 := by dsimp [c]; linarith [NNReal.coe_nonneg b.toNNReal]
      nlinarith
    change c * t 0 + (t 0) ^ 2 + (t 1) ^ 2 ≥ -1 / 4
    nlinarith [sq_nonneg (t 0 + c / 2), sq_nonneg (t 1)]
  have hconv : ∀ ξ : ℝ, ConvexOn ℝ V (fun t ↦ g (t, ξ)) := fun ξ ↦ by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [g]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith [mul_nonneg ha hb, sq_nonneg (t₁ 0 - t₂ 0), sq_nonneg (t₁ 1 - t₂ 1)]
  have htBar_val :
      sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (tBar, ξ) ∂(P : Measure ℝ)) '' M) = 0 := by
    refine le_antisymm (csSup_le (hM_ne.image _) ?_)
      (le_csSup (hbdd tBar (Set.mem_univ _))
        ⟨P₀, left_mem_probSegment P₀ P₁, by
          dsimp only; rw [hint_P0]; simp [tBar]⟩)
    rintro _ ⟨P, ⟨a, b, hab, rfl⟩, rfl⟩
    dsimp only [g]
    rw [integral_convexComb_dirac_zero_one tBar hab]
    simp [tBar]
  have hsup_nonneg : ∀ t : EuclideanSpace ℝ (Fin 2),
      0 ≤ sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M) := fun t ↦ by
    rcases le_total 0 (t 0) with ht0 | ht0
    · exact (show 0 ≤ ∫ ξ, g (t, ξ) ∂(P₀ : Measure ℝ) by
          rw [hint_P0]; nlinarith [sq_nonneg (t 0), sq_nonneg (t 1)]).trans
        (le_csSup (hbdd t (Set.mem_univ _))
          ⟨P₀, left_mem_probSegment P₀ P₁, rfl⟩)
    · exact (show 0 ≤ ∫ ξ, g (t, ξ) ∂(P₁ : Measure ℝ) by
          rw [hint_P1]; nlinarith [sq_nonneg (t 0), sq_nonneg (t 1)]).trans
        (le_csSup (hbdd t (Set.mem_univ _))
          ⟨P₁, right_mem_probSegment P₀ P₁, rfl⟩)
  have htBar_min : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦ ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M))
      T tBar := fun t _ ↦ by
    change sSup _ ≤ sSup _; rw [htBar_val]; exact hsup_nonneg t
  have husc : ∀ᶠ t in 𝓝 tBar,
      Bornology.IsBounded (Set.range fun ξ ↦ g (t, ξ)) ∧
        UpperSemicontinuous (fun ξ ↦ g (t, ξ)) :=
    Eventually.of_forall fun t ↦ ⟨hg_bdd t, (hg_cont t).upperSemicontinuous⟩
  have hEq_ereal := stochastic_minimax_ereal hM_ne hM_conv hM_comp isClosed_univ convex_univ
    convex_univ (by simp) hint hbdd hconv (Set.mem_univ tBar) htBar_min husc
  have hEq_real := stochastic_minimax_real hM_ne hM_conv hM_comp isClosed_univ convex_univ
    convex_univ (by simp) hint hbdd hbdd_below hconv (Set.mem_univ tBar) htBar_min husc
  have hval_zero :
      sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure ℝ ↦
          ∫ ξ, g (t, ξ) ∂(P : Measure ℝ)) '' M)) '' T) = 0 :=
    le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact hsup_nonneg t⟩
        ⟨tBar, Set.mem_univ _, htBar_val⟩)
      (le_csInf ⟨_, ⟨tBar, Set.mem_univ _, rfl⟩⟩ (by rintro _ ⟨t, -, rfl⟩; exact hsup_nonneg t))
  exact ⟨hM_nt, hM_ne, hM_conv, hM_comp, hT_not_comp, isClosed_univ, convex_univ, convex_univ,
    by simp [T, V], hint, hbdd, hbdd_below, hconv, Set.mem_univ tBar, htBar_min, husc,
    hEq_ereal, hEq_real, hval_zero⟩

end CounterexampleAndWitness

end Papers.arxiv_2012_08850
