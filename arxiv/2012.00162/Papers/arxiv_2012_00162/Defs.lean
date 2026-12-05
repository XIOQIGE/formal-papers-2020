module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Hruška, "A note on directional Lipschitz continuity in the Euclidean plane",
arXiv:2012.00162 (v1), https://arxiv.org/abs/2012.00162 (Real Anal. Exchange 46(2): 441-450, 2021,
DOI 10.14321/realanalexch.46.2.0441). Original paper copyright (c) 2020 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Preliminaries for Directional Lipschitz Continuity in the Euclidean Plane

This module formalizes the definitions of $\sigma$-porosity, directional Lipschitz continuity,
directional differentiability, relative Lipschitz continuity, and open circular sectors on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), together with the elementary unit-vector inequality
and basic API lemmas used throughout the formalization of Hruška's note on directional Lipschitz
continuity in the Euclidean plane (`arXiv:2012.00162v1`).

## Main declarations

- `Papers.arxiv_2012_00162.IsPorousAt`, `Papers.arxiv_2012_00162.IsPorous`,
  `Papers.arxiv_2012_00162.IsSigmaPorous`:
  pointwise porosity, porosity, and $\sigma$-porosity in $\mathbb{R}^d$, with `_def` / `_iff`
  characterizations and monotonicity/countable-union lemmas.
- `Papers.arxiv_2012_00162.IsDirectionalLipschitzAt`,
  `Papers.arxiv_2012_00162.IsResidualDirectionalLipschitzAt`,
  `IsAEDirectionalLipschitzAt`: one-sided directional Lipschitz continuity at a
  point in a unit direction, in residual many directions, and in $\mathcal{H}^{d-1}$-almost every
  direction on the unit sphere $\mathbb{S}^{d-1}$.
- `Papers.arxiv_2012_00162.IsDirectionalDifferentiableAt`,
  `IsAEDirectionalDifferentiableAt`: one-sided directional differentiability at a
  point and in $\mathcal{H}^{d-1}$-almost every direction on $\mathbb{S}^{d-1}$.
- `IsLipschitzAtRel`: Lipschitz continuity of a function at a point relative to a
  subset $M \subseteq \mathbb{R}^d$, with sequential and boundedness characterizations.
- `circularSector`: open circular sector $C(x, u, \delta, r)$ in $\mathbb{R}^d$
  with vertex $x$, axis $u \in \mathbb{S}^{d-1}$, opening parameter $\delta > 0$, and radius
  $r > 0$.
- `Papers.arxiv_2012_00162.norm_div_norm_sub_div_norm_le`: Massera--Schäffer elementary unit-vector
  inequality $\lVert u/\|u\| - v/\|v\| \rVert \le (2/\|v\|)\|u - v\|$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2012.00162v1`):
  - Definition (`$\sigma$-porosity in $\R^d$`): `Papers.arxiv_2012_00162.IsPorousAt`,
    `Papers.arxiv_2012_00162.IsPorous`, `Papers.arxiv_2012_00162.IsSigmaPorous`.
  - Definition `\label{dir_lip}`: `Papers.arxiv_2012_00162.IsDirectionalLipschitzAt`,
    `Papers.arxiv_2012_00162.IsResidualDirectionalLipschitzAt`,
    `Papers.arxiv_2012_00162.IsAEDirectionalLipschitzAt`,
    `Papers.arxiv_2012_00162.IsDirectionalDifferentiableAt`,
    `Papers.arxiv_2012_00162.IsAEDirectionalDifferentiableAt`,
    `Papers.arxiv_2012_00162.IsLipschitzAtRel`.
  - Definition `\label{kuzel}`: `Papers.arxiv_2012_00162.circularSector`.
  - Proposition `\label{triangle}`: `Papers.arxiv_2012_00162.norm_div_norm_sub_div_norm_le`.
-/

public section

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2012_00162

section Porosity

variable {d : ℕ}

/-- A subset `A` of `EuclideanSpace ℝ (Fin d)` is *porous at* `x` if there exists `0 < p < 1`
such that for every `ε > 0` there is `y ∈ Metric.ball x ε` with `y ≠ x` and
`Metric.ball y (p * ‖x - y‖) ∩ A = ∅`. -/
def IsPorousAt (A : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ ball x ε, x ≠ y ∧ ball y (p * ‖x - y‖) ∩ A = ∅

/-- Defining formula for `Papers.arxiv_2012_00162.IsPorousAt`. -/
theorem isPorousAt_def (A : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    IsPorousAt A x = (∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ ball x ε, x ≠ y ∧ ball y (p * ‖x - y‖) ∩ A = ∅) :=
  (rfl)

/-- Unpacking equivalence for `Papers.arxiv_2012_00162.IsPorousAt`. -/
@[grind =]
theorem isPorousAt_iff {A : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    IsPorousAt A x ↔ ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ ball x ε, x ≠ y ∧ ball y (p * ‖x - y‖) ∩ A = ∅ :=
  (Iff.rfl)

/-- A subset `A` of `EuclideanSpace ℝ (Fin d)` is *porous* if it is porous at every `x ∈ A`. -/
def IsPorous (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ A, IsPorousAt A x

/-- Defining formula for `Papers.arxiv_2012_00162.IsPorous`. -/
theorem isPorous_def (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsPorous A = ∀ x ∈ A, IsPorousAt A x :=
  (rfl)

/-- Unpacking equivalence for `Papers.arxiv_2012_00162.IsPorous`. -/
@[grind =]
theorem isPorous_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsPorous A ↔ ∀ x ∈ A, IsPorousAt A x :=
  (Iff.rfl)

/-- A subset `A` of `EuclideanSpace ℝ (Fin d)` is *$\sigma$-porous* if it is a countable union of
porous subsets. -/
def IsSigmaPorous (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ S : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ n, IsPorous (S n)) ∧ A = ⋃ n, S n

/-- Defining formula for `Papers.arxiv_2012_00162.IsSigmaPorous`. -/
theorem isSigmaPorous_def (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsSigmaPorous A =
      (∃ S : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ n, IsPorous (S n)) ∧ A = ⋃ n, S n) :=
  (rfl)

/-- Unpacking equivalence for `Papers.arxiv_2012_00162.IsSigmaPorous`. -/
@[grind =]
theorem isSigmaPorous_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsSigmaPorous A ↔
      ∃ S : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ n, IsPorous (S n)) ∧ A = ⋃ n, S n :=
  (Iff.rfl)

/-- Monotonicity of `IsPorousAt` under subset inclusion. -/
theorem IsPorousAt.subset {A B : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hB : IsPorousAt B x) (hAB : A ⊆ B) :
    IsPorousAt A x := by
  rcases hB with ⟨p, hp0, hp1, h⟩
  refine ⟨p, hp0, hp1, fun ε hε ↦ ?_⟩
  rcases h ε hε with ⟨y, hyb, hxy, hdisj⟩
  refine ⟨y, hyb, hxy, eq_empty_of_subset_empty ?_⟩
  rw [← hdisj]
  exact inter_subset_inter_right _ hAB

/-- Monotonicity of `IsPorous` under subset inclusion. -/
theorem IsPorous.subset {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsPorous B) (hAB : A ⊆ B) : IsPorous A :=
  fun x hx ↦ (hB x (hAB hx)).subset hAB

/-- The empty set is porous. -/
@[simp]
theorem isPorous_empty : IsPorous (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun _ hx ↦ hx.elim

/-- The empty set is $\sigma$-porous. -/
@[simp]
theorem isSigmaPorous_empty : IsSigmaPorous (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨fun _ ↦ ∅, fun _ ↦ isPorous_empty, by simp⟩

/-- Every porous set is $\sigma$-porous. -/
theorem IsPorous.isSigmaPorous {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsPorous A) :
    IsSigmaPorous A :=
  ⟨fun _ ↦ A, fun _ ↦ hA, (iUnion_const A).symm⟩

/-- Any subset of a $\sigma$-porous set is $\sigma$-porous. -/
theorem IsSigmaPorous.subset {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsSigmaPorous B) (hAB : A ⊆ B) : IsSigmaPorous A := by
  rcases hB with ⟨S, hS, rfl⟩
  refine ⟨fun n ↦ A ∩ S n, fun n ↦ (hS n).subset inter_subset_right, ?_⟩
  ext x
  simp only [mem_iUnion, mem_inter_iff]
  exact ⟨fun hx ↦ let ⟨n, hn⟩ := mem_iUnion.1 (hAB hx); ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩

/-- A countable union of porous sets indexed by any countable type is $\sigma$-porous. -/
theorem isSigmaPorous_iUnion_of_countable {ι : Type*} [Countable ι]
    {S : ι → Set (EuclideanSpace ℝ (Fin d))} (hS : ∀ i, IsPorous (S i)) :
    IsSigmaPorous (⋃ i, S i) := by
  by_cases hne : Nonempty ι
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    refine ⟨fun n ↦ S (f n), fun n ↦ hS (f n), ?_⟩
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ let ⟨n, hn⟩ := hf i; ⟨n, hn.symm ▸ hi⟩, fun ⟨n, hn⟩ ↦ ⟨f n, hn⟩⟩
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    simp [iUnion_of_empty]

end Porosity

section DirectionalRegularity

variable {d : ℕ}

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is *Lipschitz at `x` in direction `u`* if the
upper limit of `|f (x + h • u) - f x| / h` as `h → 0⁺` is finite. -/
def IsDirectionalLipschitzAt (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  limsup (fun h : ℝ ↦ ENNReal.ofReal (|f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x| / h))
    (𝓝[>] (0 : ℝ)) < ∞

/-- Defining formula for `Papers.arxiv_2012_00162.IsDirectionalLipschitzAt`. -/
theorem isDirectionalLipschitzAt_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsDirectionalLipschitzAt f x u =
      (limsup (fun h : ℝ ↦
        ENNReal.ofReal (|f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x| / h))
        (𝓝[>] (0 : ℝ)) < ∞) :=
  (rfl)

/-- Characterization of directional Lipschitz continuity at `x` in direction `u` via an explicit
uniform bound `C > 0` on a positive interval `(0, δ)`. -/
theorem isDirectionalLipschitzAt_iff_exists_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    IsDirectionalLipschitzAt f x u ↔
      ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ →
        |f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x| / h < C := by
  rw [isDirectionalLipschitzAt_def]
  constructor
  · intro hlt
    set L := limsup (fun h : ℝ ↦
      ENNReal.ofReal (|f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x| / h))
      (𝓝[>] (0 : ℝ))
    have hL_ne : L ≠ ∞ := hlt.ne
    set C : ℝ := L.toReal + 1
    have hC_pos : 0 < C := by linarith [ENNReal.toReal_nonneg (a := L)]
    have hL_lt : L < ENNReal.ofReal C := by
      calc
        L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL_ne).symm
        _ < ENNReal.ofReal C := (ENNReal.ofReal_lt_ofReal_iff hC_pos).2 (by dsimp [C]; linarith)
    have hev := eventually_lt_of_limsup_lt hL_lt
    rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at hev
    rcases hev with ⟨δ, hδ, hsub⟩
    refine ⟨C, hC_pos, δ, hδ, fun h hh0 hhδ ↦ ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).1 (hsub ⟨hh0, hhδ⟩)
  · rintro ⟨C, hC, δ, hδ, hbd⟩
    refine lt_of_le_of_lt (limsup_le_of_le (a := ENNReal.ofReal C) (h := ?_)) ENNReal.ofReal_lt_top
    filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩
    exact ENNReal.ofReal_le_ofReal (hbd h hh0 hhδ).le

/-- Characterization of directional Lipschitz continuity via integer bounds `n ≥ 1`. -/
theorem isDirectionalLipschitzAt_iff_exists_nat {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    IsDirectionalLipschitzAt f x u ↔
      ∃ n : ℕ, 0 < n ∧ ∀ h : ℝ, 0 < h → h < (1 : ℝ) / n →
        |f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x| / h < n := by
  rw [isDirectionalLipschitzAt_iff_exists_bound]
  constructor
  · rintro ⟨C, hC, δ, hδ, hbd⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt C
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / δ)
    let n : ℕ := max (max n₁ n₂) 1
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hn_cast_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hCn : C < n := hn₁.trans_le (by exact_mod_cast (le_max_left n₁ n₂).trans (le_max_left _ 1))
    have hδn : (1 : ℝ) / n < δ := by
      have h1 : 1 / δ < n :=
        hn₂.trans_le (by exact_mod_cast (le_max_right n₁ n₂).trans (le_max_left _ 1))
      exact (div_lt_iff₀ hn_cast_pos).2 <| by
        have := (div_lt_iff₀ hδ).1 h1
        linarith
    exact ⟨n, hn_pos, fun h hh0 hhn ↦ (hbd h hh0 (hhn.trans hδn)).trans hCn⟩
  · rintro ⟨n, hn, hbd⟩
    exact ⟨n, Nat.cast_pos.2 hn, 1 / n, by positivity, hbd⟩

/-- If `f` is Lipschitz at `x` in direction `u`, then `h ↦ f (x + h • u)` tends to `f x` as
`h → 0⁺`. -/
theorem IsDirectionalLipschitzAt.tendsto_nhdsGT {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hf : IsDirectionalLipschitzAt f x u) :
    Tendsto (fun h : ℝ ↦ f (x + h • (u : EuclideanSpace ℝ (Fin d)))) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [isDirectionalLipschitzAt_iff_exists_bound] at hf
  rcases hf with ⟨C, hC, δ, hδ, hbd⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (div_pos hε hC))] with h ⟨hh0, hhm⟩
  rw [Real.dist_eq]
  have hhδ : h < δ := lt_of_lt_of_le hhm (min_le_left _ _)
  have hhC : h < ε / C := lt_of_lt_of_le hhm (min_le_right _ _)
  have h1 := (div_lt_iff₀ hh0).1 (hbd h hh0 hhδ)
  have h2 : C * h < ε := by
    have := (lt_div_iff₀ hC).1 hhC
    linarith
  exact h1.trans h2

/-- A function `f` is *Lipschitz at `x` in residual many directions* if the set of unit directions
where it fails to be Lipschitz at `x` is meagre in the unit sphere $\mathbb{S}^{d-1}$. -/
def IsResidualDirectionalLipschitzAt (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMeagre {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ¬ IsDirectionalLipschitzAt f x u}

/-- Defining formula for `Papers.arxiv_2012_00162.IsResidualDirectionalLipschitzAt`. -/
theorem isResidualDirectionalLipschitzAt_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsResidualDirectionalLipschitzAt f x =
      IsMeagre {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ¬ IsDirectionalLipschitzAt f x u} :=
  (rfl)

/-- Unpacking equivalence for `Papers.arxiv_2012_00162.IsResidualDirectionalLipschitzAt`. -/
@[simp, grind =]
theorem isResidualDirectionalLipschitzAt_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsResidualDirectionalLipschitzAt f x ↔
      IsMeagre {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ¬ IsDirectionalLipschitzAt f x u} :=
  (Iff.rfl)

/-- A function `f` is *Lipschitz at `x` in almost every direction* if the set of unit directions
where it fails to be Lipschitz at `x` has zero `(d - 1)`-dimensional Hausdorff measure in the
unit sphere $\mathbb{S}^{d-1}$. -/
def IsAEDirectionalLipschitzAt (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
    (Subtype.val ''
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ¬ IsDirectionalLipschitzAt f x u}) = 0

/-- Defining formula for `Papers.arxiv_2012_00162.IsAEDirectionalLipschitzAt`. -/
theorem isAEDirectionalLipschitzAt_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsAEDirectionalLipschitzAt f x =
      (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
        (Subtype.val ''
          {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ¬ IsDirectionalLipschitzAt f x u}) = 0) :=
  (rfl)

/-- Unpacking equivalence for `Papers.arxiv_2012_00162.IsAEDirectionalLipschitzAt`. -/
@[simp, grind =]
theorem isAEDirectionalLipschitzAt_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsAEDirectionalLipschitzAt f x ↔
      Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
        (Subtype.val ''
          {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ¬ IsDirectionalLipschitzAt f x u}) = 0 :=
  (Iff.rfl)

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is *differentiable at `x` in direction `u`*
if the one-sided directional derivative `lim_{h → 0⁺} (f (x + h • u) - f x) / h` exists in `ℝ`. -/
def IsDirectionalDifferentiableAt (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  ∃ L : ℝ, Tendsto (fun h : ℝ ↦ (f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x) / h)
    (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- Defining formula for `Papers.arxiv_2012_00162.IsDirectionalDifferentiableAt`. -/
theorem isDirectionalDifferentiableAt_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsDirectionalDifferentiableAt f x u =
      (∃ L : ℝ, Tendsto (fun h : ℝ ↦ (f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 L)) :=
  (rfl)

/-- Unpacking equivalence for `Papers.arxiv_2012_00162.IsDirectionalDifferentiableAt`. -/
@[simp, grind =]
theorem isDirectionalDifferentiableAt_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    IsDirectionalDifferentiableAt f x u ↔
      ∃ L : ℝ, Tendsto (fun h : ℝ ↦ (f (x + h • (u : EuclideanSpace ℝ (Fin d))) - f x) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  (Iff.rfl)

/-- If `f` is constant along the positive ray `{x + h • u : 0 < h < δ}`, then `f` is
differentiable at `x` in direction `u` (with directional derivative `0`). -/
theorem isDirectionalDifferentiableAt_of_eventually_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ h : ℝ, 0 < h → h < δ → f (x + h • (u : EuclideanSpace ℝ (Fin d))) = f x) :
    IsDirectionalDifferentiableAt f x u := by
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩
  simp [hconst h hh0 hhδ]

/-- A function `f` is *differentiable at `x` in almost every direction* if the set of unit
directions where it fails to be differentiable at `x` has zero `(d - 1)`-dimensional Hausdorff
measure in the unit sphere $\mathbb{S}^{d-1}$. -/
def IsAEDirectionalDifferentiableAt (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
    (Subtype.val ''
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ¬ IsDirectionalDifferentiableAt f x u}) = 0

/-- Defining formula for `Papers.arxiv_2012_00162.IsAEDirectionalDifferentiableAt`. -/
theorem isAEDirectionalDifferentiableAt_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsAEDirectionalDifferentiableAt f x =
      (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
        (Subtype.val ''
          {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ¬ IsDirectionalDifferentiableAt f x u}) = 0) :=
  (rfl)

/-- Unpacking equivalence for `Papers.arxiv_2012_00162.IsAEDirectionalDifferentiableAt`. -/
@[simp, grind =]
theorem isAEDirectionalDifferentiableAt_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsAEDirectionalDifferentiableAt f x ↔
      Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)
        (Subtype.val ''
          {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ¬ IsDirectionalDifferentiableAt f x u}) = 0 :=
  (Iff.rfl)

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is *Lipschitz at `x` relative to `M`* if
either `x` is not a limit point of `M` or `limsup_{y → x, y ∈ M \ {x}} |f y - f x| / ‖y - x‖ < ∞`.
Note that in `ℝ≥0∞`, when `𝓝[M \ {x}] x = ⊥` (i.e. `x` is not a limit point of `M`), the `limsup`
is `0 < ∞`, so both cases are unified cleanly. -/
def IsLipschitzAtRel (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  limsup (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (|f y - f x| / ‖y - x‖))
    (𝓝[M \ {x}] x) < ∞

/-- Defining formula for `Papers.arxiv_2012_00162.IsLipschitzAtRel`. -/
theorem isLipschitzAtRel_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    IsLipschitzAtRel f M x =
      (limsup (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (|f y - f x| / ‖y - x‖))
        (𝓝[M \ {x}] x) < ∞) :=
  (rfl)

/-- Explicit `∃ C > 0, ∃ r > 0` characterization of `Papers.arxiv_2012_00162.IsLipschitzAtRel`. -/
theorem isLipschitzAtRel_iff_exists_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    IsLipschitzAtRel f M x ↔
      ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ y ∈ M, y ≠ x → ‖y - x‖ < r →
        |f y - f x| / ‖y - x‖ < C := by
  rw [isLipschitzAtRel_def]
  constructor
  · intro hlt
    set L := limsup (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (|f y - f x| / ‖y - x‖))
      (𝓝[M \ {x}] x)
    have hL_ne : L ≠ ∞ := hlt.ne
    set C : ℝ := L.toReal + 1
    have hCpos : 0 < C := by linarith [ENNReal.toReal_nonneg (a := L)]
    have hL_lt : L < ENNReal.ofReal C := by
      calc
        L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL_ne).symm
        _ < ENNReal.ofReal C := (ENNReal.ofReal_lt_ofReal_iff hCpos).2 (by dsimp [C]; linarith)
    have hev := eventually_lt_of_limsup_lt hL_lt
    rw [(Metric.nhdsWithin_basis_ball (x := x) (s := M \ {x})).eventually_iff] at hev
    rcases hev with ⟨r, hr, hsub⟩
    refine ⟨C, hCpos, r, hr, fun y hyM hyx hyr ↦ ?_⟩
    have hyb : y ∈ ball x r := by rwa [mem_ball, dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hCpos).1 (hsub ⟨hyb, hyM, hyx⟩)
  · rintro ⟨C, hC, r, hr, hbd⟩
    refine lt_of_le_of_lt (limsup_le_of_le (a := ENNReal.ofReal C) (h := ?_)) ENNReal.ofReal_lt_top
    rw [(Metric.nhdsWithin_basis_ball (x := x) (s := M \ {x})).eventually_iff]
    refine ⟨r, hr, fun y ⟨hyb, hyM, hyx⟩ ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hyb
    exact ENNReal.ofReal_le_ofReal (hbd y hyM hyx hyb).le

/-- If `f` is not Lipschitz at `x` relative to `M`, then for any threshold `K : ℝ` there exists a
sequence `y : ℕ → EuclideanSpace ℝ (Fin d)` converging to `x` with `y i ∈ M`, `y i ≠ x`, and
`|f (y i) - f x| / ‖y i - x‖ > K` for all `i`. -/
theorem exists_seq_of_not_isLipschitzAtRel {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hnot : ¬ IsLipschitzAtRel f M x) (K : ℝ) :
    ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
      Tendsto y atTop (𝓝 x) ∧ ∀ i, y i ∈ M ∧ y i ≠ x ∧ K < |f (y i) - f x| / ‖y i - x‖ := by
  rw [isLipschitzAtRel_iff_exists_bound] at hnot
  push Not at hnot
  have hstep : ∀ i : ℕ, ∃ z ∈ M, z ≠ x ∧ ‖z - x‖ < (1 : ℝ) / (i + 1) ∧
      K < |f z - f x| / ‖z - x‖ := by
    intro i
    obtain ⟨z, hzM, hzx, hzr, hzbd⟩ :=
      hnot (max K 0 + 1) (by positivity) (1 / (i + 1)) (by positivity)
    exact ⟨z, hzM, hzx, hzr, lt_of_lt_of_le (by linarith [le_max_left K 0]) hzbd⟩
  choose y hyM hyx hyr hybd using hstep
  refine ⟨y, ?_, fun i ↦ ⟨hyM i, hyx i, hybd i⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun i hi ↦ ?_⟩
  rw [dist_eq_norm]
  calc
    ‖y i - x‖ < 1 / ((i : ℝ) + 1) := hyr i
    _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
    _ < ε := hN

/-- If `f` is Lipschitz at `x` relative to `M`, then `f` is continuous at `x` within `M`. -/
theorem IsLipschitzAtRel.continuousWithinAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hf : IsLipschitzAtRel f M x) : ContinuousWithinAt f M x := by
  rw [isLipschitzAtRel_iff_exists_bound] at hf
  rcases hf with ⟨C, hC, r, hr, hbd⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), fun y hyM hyx ↦ ?_⟩
  rw [Real.dist_eq]
  by_cases h : y = x
  · subst h; simpa using hε
  · rw [dist_eq_norm] at hyx
    have hyr : ‖y - x‖ < r := lt_of_lt_of_le hyx (min_le_left _ _)
    have hyC : ‖y - x‖ < ε / C := lt_of_lt_of_le hyx (min_le_right _ _)
    have hnorm : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have h1 := (div_lt_iff₀ hnorm).1 (hbd y hyM h hyr)
    have h2 : C * ‖y - x‖ < ε := by
      have := (lt_div_iff₀ hC).1 hyC
      linarith
    exact h1.trans h2

/-- If `f` is not continuous at `x` within `M`, then `f` is not Lipschitz at `x` relative to `M`. -/
theorem not_isLipschitzAtRel_of_not_continuousWithinAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (h : ¬ ContinuousWithinAt f M x) : ¬ IsLipschitzAtRel f M x :=
  fun hf ↦ h hf.continuousWithinAt

/-- Open circular sector $C(x, u, \delta, r)$ in $\mathbb{R}^d$ with vertex `x`, axis
`u ∈ sphere 0 1`, opening parameter `δ`, and radius `r`. -/
def circularSector (x : EuclideanSpace ℝ (Fin d))
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (δ r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | y ≠ x ∧ ‖‖y - x‖⁻¹ • (y - x) - (u : EuclideanSpace ℝ (Fin d))‖ < δ} ∩ ball x r

/-- Defining formula for `Papers.arxiv_2012_00162.circularSector`. -/
theorem circularSector_def (x : EuclideanSpace ℝ (Fin d))
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (δ r : ℝ) :
    circularSector x u δ r =
      {y | y ≠ x ∧ ‖‖y - x‖⁻¹ • (y - x) - (u : EuclideanSpace ℝ (Fin d))‖ < δ} ∩ ball x r :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2012_00162.circularSector`. -/
@[simp, grind =]
theorem mem_circularSector_iff {x y : EuclideanSpace ℝ (Fin d)}
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {δ r : ℝ} :
    y ∈ circularSector x u δ r ↔
      y ≠ x ∧ ‖‖y - x‖⁻¹ • (y - x) - (u : EuclideanSpace ℝ (Fin d))‖ < δ ∧ ‖y - x‖ < r := by
  simp only [circularSector_def, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_eq_norm, and_assoc]

/-- The open circular sector $C(x, u, \delta, r)$ is open in $\mathbb{R}^d$. -/
theorem isOpen_circularSector (x : EuclideanSpace ℝ (Fin d))
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (δ r : ℝ) :
    IsOpen (circularSector x u δ r) := by
  rw [circularSector_def]
  refine IsOpen.inter ?_ isOpen_ball
  rw [isOpen_iff_mem_nhds]
  intro y ⟨hyx, hyang⟩
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.2 hyx
  have hcont : ContinuousAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖‖z - x‖⁻¹ • (z - x) - (u : EuclideanSpace ℝ (Fin d))‖) y := by
    have h1 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x) y :=
      continuousAt_id.sub continuousAt_const
    have h2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x‖⁻¹) y :=
      (continuous_norm.continuousAt.comp h1).inv₀ (norm_ne_zero_iff.2 hsub_ne)
    exact continuous_norm.continuousAt.comp ((h2.smul h1).sub continuousAt_const)
  have hopen1 : {z : EuclideanSpace ℝ (Fin d) | z ≠ x} ∈ 𝓝 y :=
    isOpen_ne.mem_nhds hyx
  have hopen2 : {z : EuclideanSpace ℝ (Fin d) |
      ‖‖z - x‖⁻¹ • (z - x) - (u : EuclideanSpace ℝ (Fin d))‖ < δ} ∈ 𝓝 y :=
    hcont.preimage_mem_nhds (Iio_mem_nhds hyang)
  exact Filter.inter_mem hopen1 hopen2

/-- Massera--Schäffer unit-vector inequality: for nonzero vectors `u, v ∈ ℝ^d`,
$$\left\lVert \frac{u}{\|u\|} - \frac{v}{\|v\|} \right\rVert \le \frac{2}{\|v\|}\|u - v\|.$$ -/
theorem norm_div_norm_sub_div_norm_le {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 / ‖v‖) * ‖u - v‖ := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  have htri := norm_add_le (‖v‖⁻¹ • (u - v)) ((‖u‖⁻¹ - ‖v‖⁻¹) • u)
  have h1 : ‖‖v‖⁻¹ • (u - v)‖ = ‖u - v‖ / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnv), inv_mul_eq_div]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hnu.ne' hnv.ne', abs_div,
      abs_mul, abs_of_pos hnu, abs_of_pos hnv]
    field_simp [hnu.ne', hnv.ne']
  have h3 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  calc
    ‖‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u‖
      ≤ ‖‖v‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ := htri
    _ = ‖u - v‖ / ‖v‖ + |‖v‖ - ‖u‖| / ‖v‖ := by rw [h1, h2]
    _ ≤ ‖u - v‖ / ‖v‖ + ‖u - v‖ / ‖v‖ := by gcongr
    _ = (2 / ‖v‖) * ‖u - v‖ := by ring

end DirectionalRegularity

end Papers.arxiv_2012_00162

end
end
