module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Separating Bohr denseness
from measurable recurrence", arXiv:2002.06994 (published in Discrete Analysis, 2021:9, 20pp,
DOI: 10.19086/da.26859), https://arxiv.org/abs/2002.06994. Original paper copyright (c) 2020-2021
John T. Griesmer, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Dynamics.Torus.KroneckerApprox
public import PaperLib.Topology.Algebra.Group.BohrTopology

/-!
# Bohr Neighborhoods, Quantitative Bohr Denseness, and Bohr-Hamming Balls

This module develops the concrete torus-preimage theory of Bohr neighborhoods in $\mathbb{Z}$,
quantitative approximations to Bohr recurrence and Bohr denseness, compactness principles for
finite sub-approximations, and proper Bohr-Hamming balls on finite-dimensional unit tori
`UnitAddTorus (Fin d)`, bridging them with the intrinsic Bohr group topology `Bohr ℤ` and
simultaneous Kronecker approximation.

## Main declarations

* `unitAddCircleRep`, `coe_unitAddCircleRep`,
  `norm_unitAddCircle_eq_min`, `exists_int_norm_unitAddCircle_eq`,
  `norm_unitAddTorus_lt_iff`, `norm_unitAddTorus_le_iff`,
  `norm_unitAddTorus_eq_sup'`, `norm_unitAddTorus_eq_ciSup`: canonical
  representative $\tilde{x} \in [0, 1)$ of $x \in \mathbb{R}/\mathbb{Z}$ and identification of the
  quotient norm on `UnitAddCircle` and sup-norm on `UnitAddTorus (Fin d)` with distances to
  $\mathbb{Z}$ and coordinatewise maxima.
* `bohrNhd`, `basicBohrNhdZero`, `IsRankBohrNhd`,
  `IsBohrNhdAtMostRank`, `IsBohrNhd`, `IsBohrNhdOf`,
  `IsRankBohrNhdOf`: torus-preimage Bohr neighborhoods $B(\bm{\alpha}; U)$ of rank $d$ and
  basic Bohr neighborhoods $\mathrm{Bohr}_0(\bm{\alpha}, \varepsilon)$ of $0$.
* `isOpen_toBohr_image_bohrNhd`,
  `exists_basicBohrNhdZero_add_subset_of_mem_nhds_bohr`, `bohr_mem_nhds_iff`:
  equivalence between torus-preimage Bohr neighborhoods and neighborhoods in the group Bohr topology
  `Bohr ℤ`.
* `odd_eq_bohrNhd`, `isRankBohrNhd_odd`: realization of the odd integers
  $2\mathbb{Z} + 1$ as a Bohr neighborhood of rank $1$.
* `bohrNhd_sub_singleton`,
  `exists_basicBohrNhdZero_add_subset_of_isBohrNhdAtMostRank`: shift reduction of arbitrary
  nonempty Bohr neighborhoods to translates of basic Bohr neighborhoods of $0$.
* `IsBohrRecurrent`, `IsRankBohrRecurrent`, `IsApproxBohrRecurrent`,
  `IsBohrDense`, `IsRankBohrDense`, `isBohrDense_iff_dense_toBohr`,
  `isRankBohrDense_iff_sub_isRankBohrRecurrent`: Bohr recurrence, $(d, \varepsilon)$-Bohr
  recurrence, $d$-Bohr denseness, and topological density in `Bohr ℤ`.
* `isApproxBohrRecurrent_iff`,
  `isBohrDense_iff_forall_sub_isApproxBohrRecurrent`: fixed-rank characterization of
  $(d, \varepsilon)$-Bohr recurrence and quantitative characterization of Bohr denseness.
* `exists_finite_subset_isApproxBohrRecurrent`,
  `exists_finite_subset_sub_isApproxBohrRecurrent`,
  `exists_finite_seq_iUnion_isBohrDense`: compactness of $(d, \varepsilon)$-Bohr
  recurrence on finite subsets and diagonal selection of Bohr dense unions.
* `IsIndependentElem`, `isIndependentElem_iff_topologicalClosure_eq_top`,
  `isIndependentElem_torus_iff_isNonResonantModZ_rep`,
  `isIndependentElem_torus_iff_linearIndependent_rep`, `torusCoordWeight`,
  `bohrHammingBall`, `IsProperBohrHammingBall`: independent group/torus elements,
  Kronecker's $\mathbb{Q}$-linear independence criterion, coordinate weights $w_\varepsilon$, and
  proper Bohr-Hamming balls $BH(\bm{\alpha}; k, \varepsilon)$.

## Source correspondence

In `griesmer2021.tex` (`arXiv:2002.06994v3`, published in
*Discrete Analysis*, 2021:9, 20pp):

* §1.1 (lines 125–128) & `\label{sec:BohrNhoods}` (§3, lines 244–260): `unitAddCircleRep`,
  `norm_unitAddCircle_eq_min`, `exists_int_norm_unitAddCircle_eq`, `norm_unitAddTorus_lt_iff`,
  `norm_unitAddTorus_eq_sup'`, `norm_unitAddTorus_eq_ciSup`, `bohrNhd`, `basicBohrNhdZero`,
  `IsRankBohrNhd`, `IsBohrNhdAtMostRank`, `IsBohrNhd`, `IsBohrNhdOf`, `IsRankBohrNhdOf`,
  `bohr_mem_nhds_iff`.
* `\label{ex:Odd}` (Example 3.1, lines 263–265): `odd_eq_bohrNhd`, `isRankBohrNhd_odd`.
* `\label{obs:Basic}` (Observation 3.2, lines 268–270): `bohrNhd_sub_singleton`,
  `exists_basicBohrNhdZero_add_subset_of_isBohrNhdAtMostRank`.
* `\label{def:BohrDenseness}` (Definition 3.3, lines 273–287): `IsBohrRecurrent`,
  `IsRankBohrRecurrent`, `IsApproxBohrRecurrent`, `IsBohrDense`, `IsRankBohrDense`,
  `isBohrDense_iff_dense_toBohr`, `isRankBohrDense_iff_sub_isRankBohrRecurrent`.
* `\label{obs:Easy}` (Observation 3.4, lines 290–297): `isApproxBohrRecurrent_iff`,
  `isBohrDense_iff_forall_sub_isApproxBohrRecurrent`.
* `\label{lem:BohrIntersectiveCompactness}` (Lemma 3.5, lines 307–310):
  `exists_finite_subset_isApproxBohrRecurrent`,
  `exists_finite_subset_sub_isApproxBohrRecurrent`.
* `\label{lem:BohrSelective}` (Lemma 3.6, lines 328–331): `exists_finite_seq_iUnion_isBohrDense`.
* `\label{def:BH}` (§4.1, Definition 4.1, lines 340–351) & `\label{sec:Independence}` (§8,
  lines 706–707): `IsIndependentElem`, `isIndependentElem_iff_topologicalClosure_eq_top`,
  `isIndependentElem_torus_iff_isNonResonantModZ_rep`,
  `isIndependentElem_torus_iff_linearIndependent_rep`, `torusCoordWeight`, `bohrHammingBall`,
  `IsProperBohrHammingBall`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise

namespace Papers.arxiv_2002_06994

open Dynamics

private lemma mem_add_singleton_iff {G : Type*} [AddGroup G] {A : Set G} {m x : G} :
    x ∈ A + {m} ↔ x - m ∈ A := by
  simp only [Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, rfl, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨x - m, hx, m, rfl, sub_add_cancel x m⟩

private lemma mem_sub_singleton_iff {G : Type*} [AddGroup G] {A : Set G} {m x : G} :
    x ∈ A - {m} ↔ x + m ∈ A := by
  simp only [Set.mem_sub, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, rfl, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨x + m, hx, m, rfl, add_sub_cancel_right x m⟩

/-! ### Canonical Representative on `UnitAddCircle` and Torus Norm Bridges -/

section TorusNorm

/-- Canonical representative $\tilde{x} \in [0, 1)$ of $x \in \mathbb{R}/\mathbb{Z}$
(`UnitAddCircle`) such that $(\tilde{x} : \mathrm{UnitAddCircle}) = x$. -/
noncomputable def unitAddCircleRep (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)

/-- Definitional formula for `unitAddCircleRep`. -/
theorem unitAddCircleRep_def (x : UnitAddCircle) :
    unitAddCircleRep x = (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) :=
  rfl

/-- Projecting `unitAddCircleRep x` back to `UnitAddCircle` recovers `x`. -/
@[simp, grind =]
theorem coe_unitAddCircleRep (x : UnitAddCircle) :
    (unitAddCircleRep x : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

/-- `unitAddCircleRep x` is nonnegative for every `x : UnitAddCircle`. -/
theorem unitAddCircleRep_nonneg (x : UnitAddCircle) : 0 ≤ unitAddCircleRep x :=
  (AddCircle.equivIco (1 : ℝ) 0 x).2.1

/-- `unitAddCircleRep x` is strictly less than `1` for every `x : UnitAddCircle`. -/
theorem unitAddCircleRep_lt_one (x : UnitAddCircle) : unitAddCircleRep x < 1 := by
  have h : unitAddCircleRep x < 0 + 1 := (AddCircle.equivIco (1 : ℝ) 0 x).2.2
  linarith

/-- `unitAddCircleRep x` belongs to the half-open unit interval `[0, 1)`. -/
theorem unitAddCircleRep_mem_Ico (x : UnitAddCircle) :
    unitAddCircleRep x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨unitAddCircleRep_nonneg x, unitAddCircleRep_lt_one x⟩

/-- On `[0, 1)`, `unitAddCircleRep` is a left inverse to the quotient coercion `ℝ → UnitAddCircle`.
-/
theorem unitAddCircleRep_coe_of_mem_Ico {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    unitAddCircleRep (r : UnitAddCircle) = r := by
  have hr' : r ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hr.1, by linarith [hr.2]⟩
  exact AddCircle.equivIco_coe_of_mem hr'

/-- The canonical representative of `0 : UnitAddCircle` in `[0, 1)` is `0`. -/
@[simp, grind =]
theorem unitAddCircleRep_zero : unitAddCircleRep 0 = 0 := by
  rw [← QuotientAddGroup.mk_zero]
  exact unitAddCircleRep_coe_of_mem_Ico ⟨le_rfl, zero_lt_one⟩

/-- `unitAddCircleRep` is injective on `UnitAddCircle`. -/
theorem unitAddCircleRep_injective : Injective unitAddCircleRep := fun x y hxy ↦ by
  rw [← coe_unitAddCircleRep x, ← coe_unitAddCircleRep y, hxy]

/-- Uniqueness characterization of `unitAddCircleRep x` as the sole element of `[0, 1)` projecting
to `x` in `UnitAddCircle`. -/
theorem eq_unitAddCircleRep_iff {x : UnitAddCircle} {r : ℝ} :
    r = unitAddCircleRep x ↔ r ∈ Set.Ico (0 : ℝ) 1 ∧ (r : UnitAddCircle) = x :=
  ⟨fun hr ↦ ⟨hr ▸ unitAddCircleRep_mem_Ico x, hr ▸ coe_unitAddCircleRep x⟩,
    fun ⟨hr, hrx⟩ ↦ by rw [← hrx, unitAddCircleRep_coe_of_mem_Ico hr]⟩

/-- The quotient norm on `UnitAddCircle` equals $\min(\tilde{x}, 1 - \tilde{x})$, where
$\tilde{x} = \mathrm{unitAddCircleRep}(x) \in [0, 1)$. -/
theorem norm_unitAddCircle_eq_min (x : UnitAddCircle) :
    ‖x‖ = min (unitAddCircleRep x) (1 - unitAddCircleRep x) := by
  conv_lhs => rw [← coe_unitAddCircleRep x]
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  have hfract : Int.fract (unitAddCircleRep x) = unitAddCircleRep x :=
    Int.fract_eq_self.mpr ⟨unitAddCircleRep_nonneg x, unitAddCircleRep_lt_one x⟩
  rw [hfract]

/-- The quotient norm on `UnitAddCircle` equals $\min_{n \in \mathbb{Z}} |\tilde{x} - n|$ for the
canonical representative $\tilde{x} = \mathrm{unitAddCircleRep}(x) \in [0, 1)$. -/
theorem exists_int_norm_unitAddCircle_eq (x : UnitAddCircle) :
    ∃ n : ℤ, ‖x‖ = |unitAddCircleRep x - n| ∧ ∀ m : ℤ, ‖x‖ ≤ |unitAddCircleRep x - m| := by
  refine ⟨round (unitAddCircleRep x), ?_, fun m ↦ ?_⟩
  · conv_lhs => rw [← coe_unitAddCircleRep x]
    exact UnitAddCircle.norm_eq
  · conv_lhs => rw [← coe_unitAddCircleRep x]
    rw [UnitAddCircle.norm_eq]
    exact round_le (unitAddCircleRep x) m

/-- Coordinatewise strict bound characterization of the sup-norm on `UnitAddTorus (Fin d)` for
positive radius `ε > 0`. -/
theorem norm_unitAddTorus_lt_iff {d : ℕ} {x : UnitAddTorus (Fin d)} {ε : ℝ} (hε : 0 < ε) :
    ‖x‖ < ε ↔ ∀ j : Fin d, ‖x j‖ < ε :=
  pi_norm_lt_iff hε

/-- Coordinatewise non-strict bound characterization of the sup-norm on `UnitAddTorus (Fin d)` for
nonnegative bound `0 ≤ ε`. -/
theorem norm_unitAddTorus_le_iff {d : ℕ} {x : UnitAddTorus (Fin d)} {ε : ℝ} (hε : 0 ≤ ε) :
    ‖x‖ ≤ ε ↔ ∀ j : Fin d, ‖x j‖ ≤ ε :=
  pi_norm_le_iff_of_nonneg hε

/-- For positive dimension `0 < d`, the sup-norm on `UnitAddTorus (Fin d)` equals the indexed
supremum `⨆ j : Fin d, ‖x j‖`. -/
theorem norm_unitAddTorus_eq_ciSup {d : ℕ} (hd : 0 < d) (x : UnitAddTorus (Fin d)) :
    ‖x‖ = ⨆ j : Fin d, ‖x j‖ := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  change ‖x‖ = sSup (Set.range fun j : Fin d ↦ ‖x j‖)
  exact ((IsGreatest.pi_norm x).isLUB.csSup_eq (Set.range_nonempty _)).symm

/-- For positive dimension `0 < d`, the sup-norm on `UnitAddTorus (Fin d)` equals the maximum
`Finset.sup'` of the coordinate norms `‖x j‖`. -/
theorem norm_unitAddTorus_eq_sup' {d : ℕ} (hd : 0 < d) (x : UnitAddTorus (Fin d)) :
    ‖x‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun j ↦ ‖x j‖) := by
  rw [norm_unitAddTorus_eq_ciSup hd x, Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ,
    iSup]

end TorusNorm

/-! ### Bohr Neighborhoods and Equivalence with `Bohr ℤ` -/

section BohrNeighborhoods

/-- The Bohr neighborhood $B(\bm{\alpha}; U) = \{n \in \mathbb{Z} \mid n\bm{\alpha} \in U\}$
determined by $\bm{\alpha} \in \mathbb{T}^d$ and $U \subseteq \mathbb{T}^d$. -/
def bohrNhd {d : ℕ} (α : UnitAddTorus (Fin d)) (U : Set (UnitAddTorus (Fin d))) : Set ℤ :=
  {n : ℤ | n • α ∈ U}

/-- Definitional formula for `bohrNhd`. -/
theorem bohrNhd_def {d : ℕ} (α : UnitAddTorus (Fin d)) (U : Set (UnitAddTorus (Fin d))) :
    bohrNhd α U = {n : ℤ | n • α ∈ U} :=
  rfl

/-- Membership characterization for `bohrNhd`. -/
@[simp, grind =]
theorem mem_bohrNhd_iff {d : ℕ} {α : UnitAddTorus (Fin d)} {U : Set (UnitAddTorus (Fin d))}
    {n : ℤ} :
    n ∈ bohrNhd α U ↔ n • α ∈ U :=
  Iff.rfl

/-- `0` lies in `bohrNhd α U` if and only if `0 ∈ U`. -/
@[grind =]
theorem zero_mem_bohrNhd_iff {d : ℕ} {α : UnitAddTorus (Fin d)}
    {U : Set (UnitAddTorus (Fin d))} :
    (0 : ℤ) ∈ bohrNhd α U ↔ (0 : UnitAddTorus (Fin d)) ∈ U := by
  simp

/-- Monotonicity of `bohrNhd α U` in the target set `U`. -/
theorem bohrNhd_mono {d : ℕ} (α : UnitAddTorus (Fin d)) {U V : Set (UnitAddTorus (Fin d))}
    (hUV : U ⊆ V) : bohrNhd α U ⊆ bohrNhd α V :=
  fun _ hn ↦ hUV hn

/-- The basic Bohr neighborhood of `0` of rank `d` and radius `ε`, defined by
$\mathrm{Bohr}_0(\bm{\alpha}, \varepsilon) = \{n \in \mathbb{Z} \mid \|n\bm{\alpha}\| <
\varepsilon\}$. -/
def basicBohrNhdZero {d : ℕ} (α : UnitAddTorus (Fin d)) (ε : ℝ) : Set ℤ :=
  {n : ℤ | ‖n • α‖ < ε}

/-- Definitional formula for `basicBohrNhdZero`. -/
theorem basicBohrNhdZero_def {d : ℕ} (α : UnitAddTorus (Fin d)) (ε : ℝ) :
    basicBohrNhdZero α ε = {n : ℤ | ‖n • α‖ < ε} :=
  rfl

/-- Membership characterization for `basicBohrNhdZero`. -/
@[simp, grind =]
theorem mem_basicBohrNhdZero_iff {d : ℕ} {α : UnitAddTorus (Fin d)} {ε : ℝ} {n : ℤ} :
    n ∈ basicBohrNhdZero α ε ↔ ‖n • α‖ < ε :=
  Iff.rfl

/-- `0` belongs to every basic Bohr neighborhood of `0` of positive radius `0 < ε`. -/
theorem zero_mem_basicBohrNhdZero {d : ℕ} (α : UnitAddTorus (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    (0 : ℤ) ∈ basicBohrNhdZero α ε := by
  simpa using hε

/-- Symmetry of `basicBohrNhdZero α ε` under integer negation. -/
@[grind =]
theorem neg_mem_basicBohrNhdZero_iff {d : ℕ} {α : UnitAddTorus (Fin d)} {ε : ℝ} {n : ℤ} :
    -n ∈ basicBohrNhdZero α ε ↔ n ∈ basicBohrNhdZero α ε := by
  simp

/-- Monotonicity of `basicBohrNhdZero α ε` with respect to the radius `ε`. -/
theorem basicBohrNhdZero_mono {d : ℕ} (α : UnitAddTorus (Fin d)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    basicBohrNhdZero α ε₁ ⊆ basicBohrNhdZero α ε₂ :=
  fun _ hn ↦ lt_of_lt_of_le hn hε

/-- `basicBohrNhdZero α ε` is `bohrNhd α (Metric.ball 0 ε)`. -/
theorem basicBohrNhdZero_eq_bohrNhd_ball {d : ℕ} (α : UnitAddTorus (Fin d)) (ε : ℝ) :
    basicBohrNhdZero α ε = bohrNhd α (Metric.ball 0 ε) := by
  ext n
  simp [dist_eq_norm]

/-- Translate of `basicBohrNhdZero α ε` by `m : ℤ` expressed as `bohrNhd α (Metric.ball (m • α) ε)`.
-/
theorem basicBohrNhdZero_add_singleton_eq_bohrNhd_ball {d : ℕ} (α : UnitAddTorus (Fin d))
    (ε : ℝ) (m : ℤ) :
    basicBohrNhdZero α ε + {m} = bohrNhd α (Metric.ball (m • α) ε) := by
  ext n
  rw [mem_add_singleton_iff, mem_basicBohrNhdZero_iff, mem_bohrNhd_iff, Metric.mem_ball,
    dist_eq_norm, sub_zsmul, ← sub_eq_add_neg]

/-- A set $B \subseteq \mathbb{Z}$ is a Bohr neighborhood of rank $d$ if $B = B(\bm{\alpha}; U)$
for some $\bm{\alpha} \in \mathbb{T}^d$ and nonempty open $U \subseteq \mathbb{T}^d$. -/
def IsRankBohrNhd (d : ℕ) (B : Set ℤ) : Prop :=
  ∃ (α : UnitAddTorus (Fin d)) (U : Set (UnitAddTorus (Fin d))),
    IsOpen U ∧ U.Nonempty ∧ B = bohrNhd α U

/-- Definitional formula for `IsRankBohrNhd`. -/
theorem isRankBohrNhd_def (d : ℕ) (B : Set ℤ) :
    IsRankBohrNhd d B =
      ∃ (α : UnitAddTorus (Fin d)) (U : Set (UnitAddTorus (Fin d))),
        IsOpen U ∧ U.Nonempty ∧ B = bohrNhd α U :=
  rfl

/-- Logical unfolding lemma for `IsRankBohrNhd`. -/
theorem isRankBohrNhd_iff {d : ℕ} {B : Set ℤ} :
    IsRankBohrNhd d B ↔
      ∃ (α : UnitAddTorus (Fin d)) (U : Set (UnitAddTorus (Fin d))),
        IsOpen U ∧ U.Nonempty ∧ B = bohrNhd α U :=
  Iff.rfl

/-- A set $B \subseteq \mathbb{Z}$ is a Bohr neighborhood of rank at most $d$ if it is a Bohr
neighborhood of rank $d'$ for some $d' \le d$. -/
def IsBohrNhdAtMostRank (d : ℕ) (B : Set ℤ) : Prop :=
  ∃ d' ≤ d, IsRankBohrNhd d' B

/-- Definitional formula for `IsBohrNhdAtMostRank`. -/
theorem isBohrNhdAtMostRank_def (d : ℕ) (B : Set ℤ) :
    IsBohrNhdAtMostRank d B = ∃ d' ≤ d, IsRankBohrNhd d' B :=
  rfl

/-- Logical unfolding lemma for `IsBohrNhdAtMostRank`. -/
theorem isBohrNhdAtMostRank_iff {d : ℕ} {B : Set ℤ} :
    IsBohrNhdAtMostRank d B ↔ ∃ d' ≤ d, IsRankBohrNhd d' B :=
  Iff.rfl

/-- A set $B \subseteq \mathbb{Z}$ is a Bohr neighborhood if it is a Bohr neighborhood of rank $d$
for some $d \in \mathbb{N}$. -/
def IsBohrNhd (B : Set ℤ) : Prop :=
  ∃ d, IsRankBohrNhd d B

/-- Definitional formula for `IsBohrNhd`. -/
theorem isBohrNhd_def (B : Set ℤ) : IsBohrNhd B = ∃ d, IsRankBohrNhd d B :=
  rfl

/-- Logical unfolding lemma for `IsBohrNhd`. -/
theorem isBohrNhd_iff {B : Set ℤ} : IsBohrNhd B ↔ ∃ d, IsRankBohrNhd d B :=
  Iff.rfl

/-- A set $B \subseteq \mathbb{Z}$ is a Bohr neighborhood of $m \in \mathbb{Z}$ if $B$ is a Bohr
neighborhood and $m \in B$. -/
def IsBohrNhdOf (m : ℤ) (B : Set ℤ) : Prop :=
  IsBohrNhd B ∧ m ∈ B

/-- Definitional formula for `IsBohrNhdOf`. -/
theorem isBohrNhdOf_def (m : ℤ) (B : Set ℤ) : IsBohrNhdOf m B = (IsBohrNhd B ∧ m ∈ B) :=
  rfl

/-- Logical unfolding lemma for `IsBohrNhdOf`. -/
theorem isBohrNhdOf_iff {m : ℤ} {B : Set ℤ} : IsBohrNhdOf m B ↔ IsBohrNhd B ∧ m ∈ B :=
  Iff.rfl

/-- A set $B \subseteq \mathbb{Z}$ is a Bohr neighborhood of $m \in \mathbb{Z}$ of rank at most $d$
if $B$ has rank at most $d$ and $m \in B$. -/
def IsRankBohrNhdOf (d : ℕ) (m : ℤ) (B : Set ℤ) : Prop :=
  IsBohrNhdAtMostRank d B ∧ m ∈ B

/-- Definitional formula for `IsRankBohrNhdOf`. -/
theorem isRankBohrNhdOf_def (d : ℕ) (m : ℤ) (B : Set ℤ) :
    IsRankBohrNhdOf d m B = (IsBohrNhdAtMostRank d B ∧ m ∈ B) :=
  rfl

/-- Logical unfolding lemma for `IsRankBohrNhdOf`. -/
theorem isRankBohrNhdOf_iff {d : ℕ} {m : ℤ} {B : Set ℤ} :
    IsRankBohrNhdOf d m B ↔ IsBohrNhdAtMostRank d B ∧ m ∈ B :=
  Iff.rfl

/-- Every basic Bohr neighborhood `basicBohrNhdZero α ε` with `0 < ε` is a Bohr neighborhood of
rank `d`. -/
theorem isRankBohrNhd_basicBohrNhdZero {d : ℕ} (α : UnitAddTorus (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    IsRankBohrNhd d (basicBohrNhdZero α ε) :=
  ⟨α, Metric.ball 0 ε, Metric.isOpen_ball, Metric.nonempty_ball.mpr hε,
    basicBohrNhdZero_eq_bohrNhd_ball α ε⟩

/-- Every basic Bohr neighborhood `basicBohrNhdZero α ε` with `0 < ε` is a Bohr neighborhood of
`0` of rank at most `d`. -/
theorem isRankBohrNhdOf_zero_basicBohrNhdZero {d : ℕ} (α : UnitAddTorus (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    IsRankBohrNhdOf d 0 (basicBohrNhdZero α ε) :=
  ⟨⟨d, le_rfl, isRankBohrNhd_basicBohrNhdZero α hε⟩, zero_mem_basicBohrNhdZero α hε⟩

/-- Every translate `basicBohrNhdZero α ε + {m}` with `0 < ε` is a Bohr neighborhood of `m` of
rank `d`. -/
theorem isRankBohrNhd_basicBohrNhdZero_add_singleton {d : ℕ} (α : UnitAddTorus (Fin d)) {ε : ℝ}
    (hε : 0 < ε) (m : ℤ) :
    IsRankBohrNhd d (basicBohrNhdZero α ε + {m}) :=
  ⟨α, Metric.ball (m • α) ε, Metric.isOpen_ball, Metric.nonempty_ball.mpr hε,
    basicBohrNhdZero_add_singleton_eq_bohrNhd_ball α ε m⟩

/-- Every translate `basicBohrNhdZero α ε + {m}` with `0 < ε` is a Bohr neighborhood of `m`. -/
theorem isBohrNhdOf_basicBohrNhdZero_add_singleton {d : ℕ} (α : UnitAddTorus (Fin d)) {ε : ℝ}
    (hε : 0 < ε) (m : ℤ) :
    IsBohrNhdOf m (basicBohrNhdZero α ε + {m}) :=
  ⟨⟨d, isRankBohrNhd_basicBohrNhdZero_add_singleton α hε m⟩, by
    rw [mem_add_singleton_iff, sub_self]
    exact zero_mem_basicBohrNhdZero α hε⟩

/-- Rank monotonicity for `IsBohrNhdAtMostRank`. -/
theorem IsBohrNhdAtMostRank.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {B : Set ℤ}
    (hB : IsBohrNhdAtMostRank d₁ B) : IsBohrNhdAtMostRank d₂ B := by
  rcases hB with ⟨d', hd', hB'⟩
  exact ⟨d', hd'.trans hd, hB'⟩

/-- Every Bohr neighborhood of rank `d` has rank at most `d`. -/
theorem IsRankBohrNhd.isBohrNhdAtMostRank {d : ℕ} {B : Set ℤ} (hB : IsRankBohrNhd d B) :
    IsBohrNhdAtMostRank d B :=
  ⟨d, le_rfl, hB⟩

/-- Every Bohr neighborhood of rank at most `d` is a Bohr neighborhood. -/
theorem IsBohrNhdAtMostRank.isBohrNhd {d : ℕ} {B : Set ℤ} (hB : IsBohrNhdAtMostRank d B) :
    IsBohrNhd B := by
  rcases hB with ⟨d', -, hB'⟩
  exact ⟨d', hB'⟩

/-- Every Bohr neighborhood of `m` of rank at most `d` is a Bohr neighborhood of `m`. -/
theorem IsRankBohrNhdOf.isBohrNhdOf {d : ℕ} {m : ℤ} {B : Set ℤ} (hB : IsRankBohrNhdOf d m B) :
    IsBohrNhdOf m B :=
  ⟨hB.1.isBohrNhd, hB.2⟩

/-- For any open set $U \subseteq \mathbb{T}^d$ and $\bm{\alpha} \in \mathbb{T}^d$, the image of
`bohrNhd α U` under `Bohr.toBohr` is open in `Bohr ℤ`. -/
theorem isOpen_toBohr_image_bohrNhd {d : ℕ} (α : UnitAddTorus (Fin d))
    {U : Set (UnitAddTorus (Fin d))} (hU : IsOpen U) :
    IsOpen (Bohr.toBohr '' bohrNhd α U) := by
  let ψ : Bohr ℤ → UnitAddTorus (Fin d) := fun x ↦ Bohr.ofBohr x • α
  have hψ_cont : Continuous ψ :=
    continuous_pi fun j ↦ by
      simpa [ψ] using Bohr.continuous_character (zmultiplesHom UnitAddCircle (α j))
  have hEq : Bohr.toBohr '' bohrNhd α U = ψ ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      simpa [ψ] using hn
    · intro hx
      exact ⟨Bohr.ofBohr x, hx, Bohr.toBohr_ofBohr x⟩
  rw [hEq]
  exact hU.preimage hψ_cont

/-- Every Bohr neighborhood `B` maps to an open set `Bohr.toBohr '' B` in `Bohr ℤ`. -/
theorem IsBohrNhd.isOpen_toBohr_image {B : Set ℤ} (hB : IsBohrNhd B) :
    IsOpen (Bohr.toBohr '' B) := by
  rcases hB with ⟨d, α, U, hU, -, rfl⟩
  exact isOpen_toBohr_image_bohrNhd α hU

/-- Every Bohr neighborhood of `m` maps under `Bohr.toBohr` to a neighborhood of `Bohr.toBohr m`
in `Bohr ℤ`. -/
theorem IsBohrNhdOf.toBohr_image_mem_nhds {m : ℤ} {B : Set ℤ} (hB : IsBohrNhdOf m B) :
    Bohr.toBohr '' B ∈ 𝓝 (Bohr.toBohr m) :=
  hB.1.isOpen_toBohr_image.mem_nhds ⟨m, hB.2, rfl⟩

/-- Every neighborhood `W ∈ 𝓝 (Bohr.toBohr m)` in `Bohr ℤ` contains the image of a translated
basic Bohr neighborhood `basicBohrNhdZero α ε + {m}` with `0 < ε`. -/
theorem exists_basicBohrNhdZero_add_subset_of_mem_nhds_bohr {m : ℤ} {W : Set (Bohr ℤ)}
    (hW : W ∈ 𝓝 (Bohr.toBohr m)) :
    ∃ (d : ℕ) (α : UnitAddTorus (Fin d)) (ε : ℝ),
      0 < ε ∧ Bohr.toBohr '' (basicBohrNhdZero α ε + {m}) ⊆ W := by
  classical
  rw [(Bohr.isInducing_evalChar (G := ℤ)).nhds_eq_comap] at hW
  rcases Filter.mem_comap.mp hW with ⟨V, hV, hVW⟩
  rw [nhds_pi, Filter.mem_pi'] at hV
  rcases hV with ⟨I, t, ht, hIt⟩
  let d : ℕ := I.card
  let e : Fin d ≃ I := I.equivFin.symm
  let α : UnitAddTorus (Fin d) := fun j ↦ (e j).1 1
  have hrad : ∀ j : Fin d, ∃ r : ℝ, 0 < r ∧ Metric.ball ((e j).1 m) r ⊆ t (e j).1 :=
    fun j ↦ Metric.mem_nhds_iff.mp (by simpa using ht (e j).1)
  choose rad hrad_pos hrad_sub using hrad
  let ε : ℝ := if hd : 0 < d then Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ rad else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hd
    · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ hrad_pos j
    · exact zero_lt_one
  have hε_le : ∀ j : Fin d, ε ≤ rad j := fun j ↦ by
    have hd : 0 < d := Nat.zero_lt_of_lt j.2
    simpa only [ε, hd, ↓reduceDIte] using Finset.inf'_le rad (Finset.mem_univ j)
  refine ⟨d, α, ε, hε_pos, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [mem_add_singleton_iff, mem_basicBohrNhdZero_iff] at hn
  apply hVW
  apply hIt
  intro χ hχ
  let j : Fin d := e.symm ⟨χ, hχ⟩
  have hej : (e j).1 = χ := congrArg Subtype.val (e.apply_symm_apply ⟨χ, hχ⟩)
  have hball : χ n ∈ Metric.ball (χ m) (rad j) := by
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    have hχk : χ (n - m) = ((n - m) • α) j := by
      have h1 : χ ((n - m) • (1 : ℤ)) = (n - m) • χ 1 := map_zsmul χ (n - m) 1
      simpa [α, hej] using h1
    rw [hχk]
    exact lt_of_le_of_lt (norm_le_pi_norm ((n - m) • α) j) (lt_of_lt_of_le hn (hε_le j))
  exact (hej ▸ hrad_sub j) hball

/-- Characterization of the neighborhood filter in `Bohr ℤ` at `Bohr.toBohr m` in terms of
torus-preimage Bohr neighborhoods `IsBohrNhdOf m B`. -/
theorem bohr_mem_nhds_iff (m : ℤ) (W : Set (Bohr ℤ)) :
    W ∈ 𝓝 (Bohr.toBohr m) ↔ ∃ B, IsBohrNhdOf m B ∧ Bohr.toBohr '' B ⊆ W := by
  constructor
  · intro hW
    obtain ⟨d, α, ε, hε, hsub⟩ := exists_basicBohrNhdZero_add_subset_of_mem_nhds_bohr hW
    exact ⟨basicBohrNhdZero α ε + {m}, isBohrNhdOf_basicBohrNhdZero_add_singleton α hε m, hsub⟩
  · rintro ⟨B, hB, hBW⟩
    exact Filter.mem_of_superset hB.toBohr_image_mem_nhds hBW

end BohrNeighborhoods

/-! ### Odd Integers as a Rank-1 Bohr Neighborhood -/

section OddExample

/-- The set of odd integers `{n : ℤ | Odd n}` equals the rank-`1` Bohr neighborhood determined by
$\alpha = \frac{1}{2} \in \mathbb{R}/\mathbb{Z}$ and $U = (\mathbb{R}/\mathbb{Z}) \setminus \{0\}$.
-/
theorem odd_eq_bohrNhd :
    {n : ℤ | Odd n} = bohrNhd (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) : UnitAddCircle)) ({0}ᶜ) := by
  ext n
  change Odd n ↔ n ∈ bohrNhd (fun _ : Fin 1 ↦ ((1 / 2 : ℝ) : UnitAddCircle)) ({0}ᶜ)
  simp only [mem_bohrNhd_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [← Int.not_even_iff_odd]
  refine not_congr ?_
  constructor
  · rintro ⟨k, rfl⟩
    ext i
    have hcast : (((k + k : ℤ) : ℝ) * (1 / 2 : ℝ)) = k • (1 : ℝ) := by
      simp only [zsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [Pi.smul_apply, Pi.zero_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, hcast,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  · intro hz
    have hz0 : n • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := congr_fun hz 0
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hz0
    rcases hz0 with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hn2k : n = 2 * k := by
      exact_mod_cast (by linarith : (n : ℝ) = (2 * k : ℝ))
    exact ⟨k, by omega⟩

/-- The set of odd integers `{n : ℤ | Odd n}` is a Bohr neighborhood of rank `1`. -/
theorem isRankBohrNhd_odd : IsRankBohrNhd 1 {n : ℤ | Odd n} := by
  let α : UnitAddTorus (Fin 1) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have h1 : (1 : ℤ) ∈ bohrNhd α ({0}ᶜ) := by
    rw [← odd_eq_bohrNhd]
    exact odd_one
  refine ⟨α, {0}ᶜ, isClosed_singleton.isOpen_compl, ⟨1 • α, h1⟩, odd_eq_bohrNhd⟩

end OddExample

/-! ### Translation Reduction of Bohr Neighborhoods to Basic Neighborhoods of `0` -/

section BasicReduction

/-- Subtracting a singleton `{m}` shifts `bohrNhd α U` to `bohrNhd α ((· + m • α) ⁻¹' U)`. -/
theorem bohrNhd_sub_singleton_eq {d : ℕ} (α : UnitAddTorus (Fin d))
    (U : Set (UnitAddTorus (Fin d))) (m : ℤ) :
    bohrNhd α U - {m} = bohrNhd α ((fun x ↦ x + m • α) ⁻¹' U) := by
  ext n
  rw [mem_sub_singleton_iff, mem_bohrNhd_iff, mem_bohrNhd_iff, Set.mem_preimage, add_zsmul]

/-- Adding a singleton `{m}` shifts `bohrNhd α U` to `bohrNhd α ((· - m • α) ⁻¹' U)`. -/
theorem bohrNhd_add_singleton_eq {d : ℕ} (α : UnitAddTorus (Fin d))
    (U : Set (UnitAddTorus (Fin d))) (m : ℤ) :
    bohrNhd α U + {m} = bohrNhd α ((fun x ↦ x - m • α) ⁻¹' U) := by
  ext n
  rw [mem_add_singleton_iff, mem_bohrNhd_iff, mem_bohrNhd_iff, Set.mem_preimage, sub_zsmul,
    ← sub_eq_add_neg]

/-- Translating a rank-`d` Bohr neighborhood by subtracting `{m}` preserves rank `d`. -/
theorem IsRankBohrNhd.sub_singleton {d : ℕ} {B : Set ℤ} (hB : IsRankBohrNhd d B) (m : ℤ) :
    IsRankBohrNhd d (B - {m}) := by
  rcases hB with ⟨α, U, hU_open, ⟨u, hu⟩, rfl⟩
  refine ⟨α, (fun x ↦ x + m • α) ⁻¹' U, hU_open.preimage (continuous_id.add continuous_const),
    ⟨u - m • α, by simpa using hu⟩, bohrNhd_sub_singleton_eq α U m⟩

/-- Translating a rank-`d` Bohr neighborhood by adding `{m}` preserves rank `d`. -/
theorem IsRankBohrNhd.add_singleton {d : ℕ} {B : Set ℤ} (hB : IsRankBohrNhd d B) (m : ℤ) :
    IsRankBohrNhd d (B + {m}) := by
  rcases hB with ⟨α, U, hU_open, ⟨u, hu⟩, rfl⟩
  refine ⟨α, (fun x ↦ x - m • α) ⁻¹' U, hU_open.preimage (continuous_id.sub continuous_const),
    ⟨u + m • α, by simpa using hu⟩, bohrNhd_add_singleton_eq α U m⟩

/-- Translating `IsBohrNhdAtMostRank d B` by subtracting `{m}` preserves rank at most `d`. -/
theorem IsBohrNhdAtMostRank.sub_singleton {d : ℕ} {B : Set ℤ} (hB : IsBohrNhdAtMostRank d B)
    (m : ℤ) : IsBohrNhdAtMostRank d (B - {m}) := by
  rcases hB with ⟨d', hd', hB'⟩
  exact ⟨d', hd', hB'.sub_singleton m⟩

/-- Translating `IsBohrNhdAtMostRank d B` by adding `{m}` preserves rank at most `d`. -/
theorem IsBohrNhdAtMostRank.add_singleton {d : ℕ} {B : Set ℤ} (hB : IsBohrNhdAtMostRank d B)
    (m : ℤ) : IsBohrNhdAtMostRank d (B + {m}) := by
  rcases hB with ⟨d', hd', hB'⟩
  exact ⟨d', hd', hB'.add_singleton m⟩

/-- Translating a Bohr neighborhood by subtracting `{m}` yields a Bohr neighborhood. -/
theorem IsBohrNhd.sub_singleton {B : Set ℤ} (hB : IsBohrNhd B) (m : ℤ) :
    IsBohrNhd (B - {m}) := by
  rcases hB with ⟨d, hBd⟩
  exact ⟨d, hBd.sub_singleton m⟩

/-- Translating a Bohr neighborhood by adding `{m}` yields a Bohr neighborhood. -/
theorem IsBohrNhd.add_singleton {B : Set ℤ} (hB : IsBohrNhd B) (m : ℤ) :
    IsBohrNhd (B + {m}) := by
  rcases hB with ⟨d, hBd⟩
  exact ⟨d, hBd.add_singleton m⟩

/-- If `m ∈ bohrNhd α U` with `U` open, then `bohrNhd α U - {m}` is a rank-`d` Bohr neighborhood
containing `0` and contains `basicBohrNhdZero α ε` for some `0 < ε`. -/
theorem bohrNhd_sub_singleton {d : ℕ} {α : UnitAddTorus (Fin d)}
    {U : Set (UnitAddTorus (Fin d))} (hU : IsOpen U) {m : ℤ} (hm : m ∈ bohrNhd α U) :
    IsRankBohrNhd d (bohrNhd α U - {m}) ∧ (0 : ℤ) ∈ bohrNhd α U - {m} ∧
      ∃ ε : ℝ, 0 < ε ∧ basicBohrNhdZero α ε ⊆ bohrNhd α U - {m} := by
  have hrank : IsRankBohrNhd d (bohrNhd α U) := ⟨α, U, hU, ⟨m • α, hm⟩, rfl⟩
  have h0 : (0 : ℤ) ∈ bohrNhd α U - {m} := by
    rw [mem_sub_singleton_iff, zero_add]
    exact hm
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU (m • α) hm
  refine ⟨hrank.sub_singleton m, h0, ε, hε_pos, fun n hn ↦ ?_⟩
  rw [mem_sub_singleton_iff, mem_bohrNhd_iff]
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_zsmul, add_sub_cancel_right]
  exact hn

/-- Every nonempty Bohr neighborhood `B` having rank at most `d` contains a translate
`basicBohrNhdZero α ε + {m}` of a basic Bohr neighborhood of `0` of rank `d' ≤ d` and positive
radius `0 < ε`. -/
theorem exists_basicBohrNhdZero_add_subset_of_isBohrNhdAtMostRank {d : ℕ} {B : Set ℤ}
    (hB : IsBohrNhdAtMostRank d B) (hne : B.Nonempty) :
    ∃ d' ≤ d, ∃ (α : UnitAddTorus (Fin d')) (ε : ℝ) (m : ℤ),
      0 < ε ∧ basicBohrNhdZero α ε + {m} ⊆ B := by
  rcases hB with ⟨d', hd', α, U, hU, -, rfl⟩
  rcases hne with ⟨m, hm⟩
  obtain ⟨-, -, ε, hε_pos, hsub⟩ := bohrNhd_sub_singleton hU hm
  refine ⟨d', hd', α, ε, m, hε_pos, fun n hn ↦ ?_⟩
  rw [mem_add_singleton_iff] at hn
  have hmem := hsub hn
  rwa [mem_sub_singleton_iff, sub_add_cancel] at hmem

/-- Every Bohr neighborhood of `0` having rank at most `d` contains `basicBohrNhdZero α ε` for
some `d' ≤ d`, `α : UnitAddTorus (Fin d')`, and `0 < ε`. -/
theorem exists_basicBohrNhdZero_subset_of_isRankBohrNhdOf_zero {d : ℕ} {B : Set ℤ}
    (hB : IsRankBohrNhdOf d 0 B) :
    ∃ d' ≤ d, ∃ (α : UnitAddTorus (Fin d')) (ε : ℝ),
      0 < ε ∧ basicBohrNhdZero α ε ⊆ B := by
  rcases hB with ⟨⟨d', hd', α, U, hU, -, rfl⟩, h0⟩
  obtain ⟨-, -, ε, hε_pos, hsub⟩ := bohrNhd_sub_singleton hU h0
  refine ⟨d', hd', α, ε, hε_pos, fun n hn ↦ ?_⟩
  have hmem := hsub hn
  rwa [mem_sub_singleton_iff, add_zero] at hmem

end BasicReduction

/-! ### Bohr Recurrence, Quantitative Approximations, and Bohr Denseness -/

section BohrDenseness

/-- A set $S \subseteq \mathbb{Z}$ is *Bohr recurrent* if $S \cap B \neq \varnothing$ for every
Bohr neighborhood $B$ of $0$. -/
def IsBohrRecurrent (S : Set ℤ) : Prop :=
  ∀ B, IsBohrNhdOf 0 B → (S ∩ B).Nonempty

/-- Definitional formula for `IsBohrRecurrent`. -/
theorem isBohrRecurrent_def (S : Set ℤ) :
    IsBohrRecurrent S = ∀ B, IsBohrNhdOf 0 B → (S ∩ B).Nonempty :=
  rfl

/-- Logical unfolding lemma for `IsBohrRecurrent`. -/
theorem isBohrRecurrent_iff {S : Set ℤ} :
    IsBohrRecurrent S ↔ ∀ B, IsBohrNhdOf 0 B → (S ∩ B).Nonempty :=
  Iff.rfl

/-- A set $S \subseteq \mathbb{Z}$ is *$d$-Bohr recurrent* if $S \cap B \neq \varnothing$ for every
Bohr neighborhood $B$ of $0$ having rank at most $d$. -/
def IsRankBohrRecurrent (d : ℕ) (S : Set ℤ) : Prop :=
  ∀ B, IsRankBohrNhdOf d 0 B → (S ∩ B).Nonempty

/-- Definitional formula for `IsRankBohrRecurrent`. -/
theorem isRankBohrRecurrent_def (d : ℕ) (S : Set ℤ) :
    IsRankBohrRecurrent d S = ∀ B, IsRankBohrNhdOf d 0 B → (S ∩ B).Nonempty :=
  rfl

/-- Logical unfolding lemma for `IsRankBohrRecurrent`. -/
theorem isRankBohrRecurrent_iff {d : ℕ} {S : Set ℤ} :
    IsRankBohrRecurrent d S ↔ ∀ B, IsRankBohrNhdOf d 0 B → (S ∩ B).Nonempty :=
  Iff.rfl

/-- A set $S \subseteq \mathbb{Z}$ is *$(d, \varepsilon)$-Bohr recurrent* if
$S \cap \mathrm{Bohr}_0(\bm{\alpha}, \varepsilon') \neq \varnothing$ for every rank $d' \le d$,
$\bm{\alpha} \in \mathbb{T}^{d'}$, and radius $\varepsilon' > 0$ with
$\varepsilon \le \varepsilon'$. -/
def IsApproxBohrRecurrent (d : ℕ) (ε : ℝ) (S : Set ℤ) : Prop :=
  ∀ d' ≤ d, ∀ (α : UnitAddTorus (Fin d')) {ε' : ℝ},
    0 < ε' → ε ≤ ε' → (S ∩ basicBohrNhdZero α ε').Nonempty

/-- Definitional formula for `IsApproxBohrRecurrent`. -/
theorem isApproxBohrRecurrent_def (d : ℕ) (ε : ℝ) (S : Set ℤ) :
    IsApproxBohrRecurrent d ε S =
      ∀ d' ≤ d, ∀ (α : UnitAddTorus (Fin d')) {ε' : ℝ},
        0 < ε' → ε ≤ ε' → (S ∩ basicBohrNhdZero α ε').Nonempty :=
  rfl

/-- Logical unfolding lemma for `IsApproxBohrRecurrent`. -/
theorem isApproxBohrRecurrent_iff_forall {d : ℕ} {ε : ℝ} {S : Set ℤ} :
    IsApproxBohrRecurrent d ε S ↔
      ∀ d' ≤ d, ∀ (α : UnitAddTorus (Fin d')) {ε' : ℝ},
        0 < ε' → ε ≤ ε' → (S ∩ basicBohrNhdZero α ε').Nonempty :=
  Iff.rfl

/-- A set $S \subseteq \mathbb{Z}$ is *Bohr dense* if $S \cap B \neq \varnothing$ for every
nonempty Bohr neighborhood $B$. -/
def IsBohrDense (S : Set ℤ) : Prop :=
  ∀ B, IsBohrNhd B → B.Nonempty → (S ∩ B).Nonempty

/-- Definitional formula for `IsBohrDense`. -/
theorem isBohrDense_def (S : Set ℤ) :
    IsBohrDense S = ∀ B, IsBohrNhd B → B.Nonempty → (S ∩ B).Nonempty :=
  rfl

/-- Logical unfolding lemma for `IsBohrDense`. -/
theorem isBohrDense_iff {S : Set ℤ} :
    IsBohrDense S ↔ ∀ B, IsBohrNhd B → B.Nonempty → (S ∩ B).Nonempty :=
  Iff.rfl

/-- A set $S \subseteq \mathbb{Z}$ is *$d$-Bohr dense* if $S \cap B \neq \varnothing$ for every
nonempty Bohr neighborhood $B$ having rank at most $d$. -/
def IsRankBohrDense (d : ℕ) (S : Set ℤ) : Prop :=
  ∀ B, IsBohrNhdAtMostRank d B → B.Nonempty → (S ∩ B).Nonempty

/-- Definitional formula for `IsRankBohrDense`. -/
theorem isRankBohrDense_def (d : ℕ) (S : Set ℤ) :
    IsRankBohrDense d S = ∀ B, IsBohrNhdAtMostRank d B → B.Nonempty → (S ∩ B).Nonempty :=
  rfl

/-- Logical unfolding lemma for `IsRankBohrDense`. -/
theorem isRankBohrDense_iff {d : ℕ} {S : Set ℤ} :
    IsRankBohrDense d S ↔ ∀ B, IsBohrNhdAtMostRank d B → B.Nonempty → (S ∩ B).Nonempty :=
  Iff.rfl

/-- Set-inclusion monotonicity of `IsBohrRecurrent`. -/
theorem IsBohrRecurrent.mono {S₁ S₂ : Set ℤ} (h : S₁ ⊆ S₂) (hS₁ : IsBohrRecurrent S₁) :
    IsBohrRecurrent S₂ :=
  fun B hB ↦ (hS₁ B hB).mono (Set.inter_subset_inter_left B h)

/-- Set-inclusion monotonicity of `IsRankBohrRecurrent`. -/
theorem IsRankBohrRecurrent.mono {d : ℕ} {S₁ S₂ : Set ℤ} (h : S₁ ⊆ S₂)
    (hS₁ : IsRankBohrRecurrent d S₁) : IsRankBohrRecurrent d S₂ :=
  fun B hB ↦ (hS₁ B hB).mono (Set.inter_subset_inter_left B h)

/-- Set-inclusion monotonicity of `IsApproxBohrRecurrent`. -/
theorem IsApproxBohrRecurrent.mono {d : ℕ} {ε : ℝ} {S₁ S₂ : Set ℤ} (h : S₁ ⊆ S₂)
    (hS₁ : IsApproxBohrRecurrent d ε S₁) : IsApproxBohrRecurrent d ε S₂ :=
  fun d' hd' α _ hε' hle ↦ (hS₁ d' hd' α hε' hle).mono (Set.inter_subset_inter_left _ h)

/-- Set-inclusion monotonicity of `IsBohrDense`. -/
theorem IsBohrDense.mono {S₁ S₂ : Set ℤ} (h : S₁ ⊆ S₂) (hS₁ : IsBohrDense S₁) :
    IsBohrDense S₂ :=
  fun B hB hne ↦ (hS₁ B hB hne).mono (Set.inter_subset_inter_left B h)

/-- Set-inclusion monotonicity of `IsRankBohrDense`. -/
theorem IsRankBohrDense.mono {d : ℕ} {S₁ S₂ : Set ℤ} (h : S₁ ⊆ S₂)
    (hS₁ : IsRankBohrDense d S₁) : IsRankBohrDense d S₂ :=
  fun B hB hne ↦ (hS₁ B hB hne).mono (Set.inter_subset_inter_left B h)

/-- Rank monotonicity (downward) of `IsRankBohrRecurrent`: if `d₁ ≤ d₂`, then `d₂`-Bohr recurrence
implies `d₁`-Bohr recurrence. -/
theorem IsRankBohrRecurrent.of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {S : Set ℤ}
    (hS : IsRankBohrRecurrent d₂ S) : IsRankBohrRecurrent d₁ S :=
  fun B ⟨hB, h0⟩ ↦ hS B ⟨hB.mono hd, h0⟩

/-- Rank monotonicity (downward) of `IsApproxBohrRecurrent`: if `d₁ ≤ d₂`, then
`(d₂, ε)`-Bohr recurrence implies `(d₁, ε)`-Bohr recurrence. -/
theorem IsApproxBohrRecurrent.of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {ε : ℝ} {S : Set ℤ}
    (hS : IsApproxBohrRecurrent d₂ ε S) : IsApproxBohrRecurrent d₁ ε S :=
  fun d' hd' α _ hε' hle ↦ hS d' (hd'.trans hd) α hε' hle

/-- Radius monotonicity (upward) of `IsApproxBohrRecurrent`: if `ε₁ ≤ ε₂`, then
`(d, ε₁)`-Bohr recurrence implies `(d, ε₂)`-Bohr recurrence. -/
theorem IsApproxBohrRecurrent.of_le_radius {d : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {S : Set ℤ}
    (hS : IsApproxBohrRecurrent d ε₁ S) : IsApproxBohrRecurrent d ε₂ S :=
  fun d' hd' α _ hε' hle ↦ hS d' hd' α hε' (hε.trans hle)

/-- Rank monotonicity (downward) of `IsRankBohrDense`: if `d₁ ≤ d₂`, then `d₂`-Bohr denseness
implies `d₁`-Bohr denseness. -/
theorem IsRankBohrDense.of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {S : Set ℤ}
    (hS : IsRankBohrDense d₂ S) : IsRankBohrDense d₁ S :=
  fun B hB hne ↦ hS B (hB.mono hd) hne

/-- `IsBohrDense S` holds if and only if `S` is `d`-Bohr dense for every `d : ℕ`. -/
theorem isBohrDense_iff_forall_isRankBohrDense {S : Set ℤ} :
    IsBohrDense S ↔ ∀ d : ℕ, IsRankBohrDense d S := by
  refine ⟨fun hS d B hB hne ↦ hS B hB.isBohrNhd hne, fun h B ⟨d, hBd⟩ hne ↦ ?_⟩
  exact h d B hBd.isBohrNhdAtMostRank hne

/-- Every Bohr dense set is `d`-Bohr dense for every `d : ℕ`. -/
theorem IsBohrDense.isRankBohrDense {S : Set ℤ} (hS : IsBohrDense S) (d : ℕ) :
    IsRankBohrDense d S :=
  isBohrDense_iff_forall_isRankBohrDense.mp hS d

/-- Every `d`-Bohr recurrent set is `(d, ε)`-Bohr recurrent for every `ε : ℝ`. -/
theorem IsRankBohrRecurrent.isApproxBohrRecurrent {d : ℕ} {S : Set ℤ}
    (hS : IsRankBohrRecurrent d S) (ε : ℝ) : IsApproxBohrRecurrent d ε S :=
  fun d' hd' α ε' hε' _ ↦
    hS (basicBohrNhdZero α ε') ⟨⟨d', hd', isRankBohrNhd_basicBohrNhdZero α hε'⟩,
      zero_mem_basicBohrNhdZero α hε'⟩

/-- A subset $S \subseteq \mathbb{Z}$ is Bohr dense (`IsBohrDense S`) if and only if its image
`Bohr.toBohr '' S` is topologically dense in `Bohr ℤ`. -/
theorem isBohrDense_iff_dense_toBohr (S : Set ℤ) :
    IsBohrDense S ↔ Dense (Bohr.toBohr '' S) := by
  constructor
  · intro hS x
    rw [mem_closure_iff_nhds]
    intro W hW
    have hWm : W ∈ 𝓝 (Bohr.toBohr (Bohr.ofBohr x)) := by simpa using hW
    obtain ⟨B, hB, hBW⟩ := (bohr_mem_nhds_iff (Bohr.ofBohr x) W).mp hWm
    obtain ⟨s, hsS, hsB⟩ := hS B hB.1 ⟨Bohr.ofBohr x, hB.2⟩
    exact ⟨Bohr.toBohr s, hBW ⟨s, hsB, rfl⟩, s, hsS, rfl⟩
  · intro hdense B hB ⟨m, hm⟩
    obtain ⟨y, hyB, s, hsS, rfl⟩ :=
      mem_closure_iff_nhds.mp (hdense (Bohr.toBohr m)) (Bohr.toBohr '' B)
        (IsBohrNhdOf.toBohr_image_mem_nhds ⟨hB, hm⟩)
    rcases hyB with ⟨b, hbB, hsb⟩
    exact ⟨s, hsS, Bohr.toBohr.injective hsb.symm ▸ hbB⟩

/-- Translation invariance of `IsRankBohrDense` under adding `{m}`. -/
theorem IsRankBohrDense.add_singleton {d : ℕ} {S : Set ℤ} (hS : IsRankBohrDense d S) (m : ℤ) :
    IsRankBohrDense d (S + {m}) := by
  intro B hB ⟨b, hb⟩
  have hBm : IsBohrNhdAtMostRank d (B - {m}) := hB.sub_singleton m
  have hne : (B - {m}).Nonempty := ⟨b - m, by rwa [mem_sub_singleton_iff, sub_add_cancel]⟩
  obtain ⟨s, hsS, hsm⟩ := hS (B - {m}) hBm hne
  rw [mem_sub_singleton_iff] at hsm
  exact ⟨s + m, by rwa [mem_add_singleton_iff, add_sub_cancel_right], hsm⟩

/-- Translation invariance of `IsRankBohrDense` under subtracting `{m}`. -/
theorem IsRankBohrDense.sub_singleton {d : ℕ} {S : Set ℤ} (hS : IsRankBohrDense d S) (m : ℤ) :
    IsRankBohrDense d (S - {m}) := by
  have heq : S - {m} = S + {-m} := by
    ext x
    rw [mem_sub_singleton_iff, mem_add_singleton_iff, sub_neg_eq_add]
  rw [heq]
  exact hS.add_singleton (-m)

/-- Translation invariance of `IsBohrDense` under adding `{m}`. -/
theorem IsBohrDense.add_singleton {S : Set ℤ} (hS : IsBohrDense S) (m : ℤ) :
    IsBohrDense (S + {m}) :=
  isBohrDense_iff_forall_isRankBohrDense.mpr fun d ↦ (hS.isRankBohrDense d).add_singleton m

/-- Translation invariance of `IsBohrDense` under subtracting `{m}`. -/
theorem IsBohrDense.sub_singleton {S : Set ℤ} (hS : IsBohrDense S) (m : ℤ) :
    IsBohrDense (S - {m}) :=
  isBohrDense_iff_forall_isRankBohrDense.mpr fun d ↦ (hS.isRankBohrDense d).sub_singleton m

/-- A set $S \subseteq \mathbb{Z}$ is $d$-Bohr dense if and only if every translate $S - \{m\}$ is
$d$-Bohr recurrent. -/
theorem isRankBohrDense_iff_sub_isRankBohrRecurrent (d : ℕ) (S : Set ℤ) :
    IsRankBohrDense d S ↔ ∀ m : ℤ, IsRankBohrRecurrent d (S - {m}) := by
  constructor
  · intro hS m B ⟨hB, h0⟩
    have hBm : IsBohrNhdAtMostRank d (B + {m}) := hB.add_singleton m
    have hne : (B + {m}).Nonempty := ⟨m, by rwa [mem_add_singleton_iff, sub_self]⟩
    obtain ⟨s, hsS, hsm⟩ := hS (B + {m}) hBm hne
    rw [mem_add_singleton_iff] at hsm
    exact ⟨s - m, by rwa [mem_sub_singleton_iff, sub_add_cancel], hsm⟩
  · intro h B hB ⟨m, hm⟩
    have hBm : IsRankBohrNhdOf d 0 (B - {m}) :=
      ⟨hB.sub_singleton m, by rwa [mem_sub_singleton_iff, zero_add]⟩
    obtain ⟨x, hxS, hxB⟩ := h m (B - {m}) hBm
    rw [mem_sub_singleton_iff] at hxS hxB
    exact ⟨x + m, hxS, hxB⟩

end BohrDenseness

/-! ### Quantitative Characterizations of $(d, \varepsilon)$-Bohr Recurrence and Bohr Denseness -/

section EasyObservations

/-- For `0 < ε`, a set `S ⊆ ℤ` is `(d, ε)`-Bohr recurrent if and only if for every
`α : UnitAddTorus (Fin d)` there exists `s ∈ S` such that `‖s • α‖ < ε`. -/
theorem isApproxBohrRecurrent_iff {d : ℕ} {ε : ℝ} (hε : 0 < ε) {S : Set ℤ} :
    IsApproxBohrRecurrent d ε S ↔ ∀ α : UnitAddTorus (Fin d), ∃ s ∈ S, ‖s • α‖ < ε := by
  constructor
  · intro hS α
    obtain ⟨s, hsS, hsα⟩ := hS d le_rfl α hε le_rfl
    exact ⟨s, hsS, hsα⟩
  · intro h d' hd' α' ε' hε' hle
    let α : UnitAddTorus (Fin d) := fun j ↦ if hj : j.1 < d' then α' ⟨j.1, hj⟩ else 0
    obtain ⟨s, hsS, hsα⟩ := h α
    refine ⟨s, hsS, ?_⟩
    rw [mem_basicBohrNhdZero_iff, norm_unitAddTorus_lt_iff hε']
    intro i
    let j : Fin d := Fin.castLE hd' i
    have hcoord : (s • α') i = (s • α) j := by
      simp [α, j]
    rw [hcoord]
    exact lt_of_lt_of_le ((norm_unitAddTorus_lt_iff hε).mp hsα j) hle

/-- A set `S ⊆ ℤ` is `d`-Bohr recurrent if and only if it is `(d, ε)`-Bohr recurrent for every
`0 < ε`. -/
theorem isRankBohrRecurrent_iff_forall_isApproxBohrRecurrent {d : ℕ} {S : Set ℤ} :
    IsRankBohrRecurrent d S ↔ ∀ {ε : ℝ}, 0 < ε → IsApproxBohrRecurrent d ε S := by
  refine ⟨fun hS _ _ ↦ hS.isApproxBohrRecurrent _, fun h B hB ↦ ?_⟩
  obtain ⟨d', hd', α, ε, hε, hsub⟩ := exists_basicBohrNhdZero_subset_of_isRankBohrNhdOf_zero hB
  exact (h hε d' hd' α hε le_rfl).mono (Set.inter_subset_inter_right S hsub)

/-- A set `S ⊆ ℤ` is Bohr dense if and only if for every `d : ℕ`, `0 < ε`, and `m : ℤ`, the
translate `S - {m}` is `(d, ε)`-Bohr recurrent. -/
theorem isBohrDense_iff_forall_sub_isApproxBohrRecurrent {S : Set ℤ} :
    IsBohrDense S ↔
      ∀ (d : ℕ) {ε : ℝ}, 0 < ε → ∀ m : ℤ, IsApproxBohrRecurrent d ε (S - {m}) := by
  rw [isBohrDense_iff_forall_isRankBohrDense]
  constructor
  · intro hS d ε hε m
    exact ((isRankBohrDense_iff_sub_isRankBohrRecurrent d S).mp (hS d) m).isApproxBohrRecurrent ε
  · intro h d
    rw [isRankBohrDense_iff_sub_isRankBohrRecurrent]
    intro m
    rw [isRankBohrRecurrent_iff_forall_isApproxBohrRecurrent]
    exact fun hε ↦ h d hε m

end EasyObservations

/-! ### Compactness of Finite Sub-Approximations and Diagonal Selection -/

section CompactnessAndSelection

/-- If `S ⊆ ℤ` is `d`-Bohr recurrent and `0 < ε`, then there exists a finite subset `S' ⊆ S`
that is `(d, ε)`-Bohr recurrent. -/
theorem exists_finite_subset_isApproxBohrRecurrent {d : ℕ} {S : Set ℤ}
    (hS : IsRankBohrRecurrent d S) {ε : ℝ} (hε : 0 < ε) :
    ∃ S' ⊆ S, S'.Finite ∧ IsApproxBohrRecurrent d ε S' := by
  let U : S → Set (UnitAddTorus (Fin d)) := fun s ↦ {α | ‖(s : ℤ) • α‖ < ε}
  have hU_open : ∀ s : S, IsOpen (U s) := fun s ↦
    isOpen_lt (continuous_zsmul (s : ℤ)).norm continuous_const
  have hcover : (Set.univ : Set (UnitAddTorus (Fin d))) ⊆ ⋃ s : S, U s := by
    intro α _
    obtain ⟨s, hsS, hsα⟩ :=
      (isApproxBohrRecurrent_iff hε).mp (hS.isApproxBohrRecurrent ε) α
    exact Set.mem_iUnion.mpr ⟨⟨s, hsS⟩, hsα⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  refine ⟨Subtype.val '' (t : Set S), Subtype.coe_image_subset S t,
    t.finite_toSet.image Subtype.val, (isApproxBohrRecurrent_iff hε).mpr fun α ↦ ?_⟩
  obtain ⟨s, hst, hsα⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ α))
  exact ⟨(s : ℤ), ⟨s, hst, rfl⟩, hsα⟩

/-- If `S ⊆ ℤ` is `d`-Bohr dense, then for every `M : ℕ` and `0 < ε` there exists a finite subset
`S' ⊆ S` such that `S' - {m}` is `(d, ε)`-Bohr recurrent for every `m : ℤ` with `|m| ≤ M`. -/
theorem exists_finite_subset_sub_isApproxBohrRecurrent {d : ℕ} {S : Set ℤ}
    (hS : IsRankBohrDense d S) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S' ⊆ S, S'.Finite ∧ ∀ m : ℤ, |m| ≤ M → IsApproxBohrRecurrent d ε (S' - {m}) := by
  have hrec : ∀ m : ℤ,
      ∃ T ⊆ S - {m}, T.Finite ∧ IsApproxBohrRecurrent d ε T := fun m ↦
    exists_finite_subset_isApproxBohrRecurrent
      ((isRankBohrDense_iff_sub_isRankBohrRecurrent d S).mp hS m) hε
  choose T hT_sub hT_fin hT_rec using hrec
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S' : Set ℤ := ⋃ m ∈ I, T m + {m}
  have hsub_m : ∀ m : ℤ, T m + {m} ⊆ S := by
    intro m x hx
    rw [mem_add_singleton_iff] at hx
    have hxS := hT_sub m hx
    rwa [mem_sub_singleton_iff, sub_add_cancel] at hxS
  refine ⟨S', Set.iUnion₂_subset fun m _ ↦ hsub_m m,
    I.finite_toSet.biUnion fun m _ ↦ (hT_fin m).add (Set.finite_singleton m), fun m hm ↦ ?_⟩
  have hmI : m ∈ I := Finset.mem_Icc.mpr (abs_le.mp hm)
  refine (hT_rec m).mono fun t ht ↦ ?_
  rw [mem_sub_singleton_iff]
  exact Set.mem_biUnion hmI (by rwa [mem_add_singleton_iff, add_sub_cancel_right])

/-- Given a sequence `S : ℕ → Set ℤ` of Bohr dense sets, there exists a sequence of finite subsets
`R n ⊆ S n` whose union `⋃ n, R n` is Bohr dense. -/
theorem exists_finite_seq_iUnion_isBohrDense {S : ℕ → Set ℤ} (hS : ∀ n, IsBohrDense (S n)) :
    ∃ R : ℕ → Set ℤ, (∀ n, R n ⊆ S n ∧ (R n).Finite) ∧ IsBohrDense (⋃ n, R n) := by
  have hex : ∀ n : ℕ, ∃ Rn ⊆ S n, Rn.Finite ∧
      ∀ m : ℤ, |m| ≤ (n : ℤ) →
        IsApproxBohrRecurrent n (1 / ((n : ℝ) + 1)) (Rn - {m}) := fun n ↦
    exists_finite_subset_sub_isApproxBohrRecurrent ((hS n).isRankBohrDense n) n
      (by positivity)
  choose R hR_sub hR_fin hR_rec using hex
  refine ⟨R, fun n ↦ ⟨hR_sub n, hR_fin n⟩,
    isBohrDense_iff_forall_sub_isApproxBohrRecurrent.mpr fun d ε hε m ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  let N : ℕ := max d (max m.natAbs K)
  have hdN : d ≤ N := le_max_left _ _
  have hmN : |m| ≤ (N : ℤ) := by
    have hma : m.natAbs ≤ N := (le_max_left m.natAbs K).trans (le_max_right d _)
    exact (Int.natCast_natAbs m).symm.trans_le (Nat.cast_le.mpr hma)
  have hεN : 1 / ((N : ℝ) + 1) ≤ ε := by
    have hKN : (K : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr ((le_max_right m.natAbs K).trans (le_max_right d _))
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlt : 1 < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (by linarith)
    exact (div_le_iff₀ hN1_pos).mpr (by linarith)
  have hRN : IsApproxBohrRecurrent d ε (R N - {m}) :=
    ((hR_rec N m hmN).of_le hdN).of_le_radius hεN
  refine hRN.mono fun x hx ↦ ?_
  rw [mem_sub_singleton_iff] at hx ⊢
  exact Set.mem_iUnion.mpr ⟨N, hx⟩

end CompactnessAndSelection

/-! ### Independent Elements and Bohr-Hamming Balls -/

section BohrHammingBalls

/-- An element $\alpha$ of an additive topological group $K$ is *independent* if its cyclic orbit
$\{n \cdot \alpha \mid n \in \mathbb{Z}\}$ is dense in $K$. -/
def IsIndependentElem {K : Type*} [AddCommGroup K] [TopologicalSpace K] (α : K) : Prop :=
  DenseRange (fun n : ℤ ↦ n • α)

/-- Definitional formula for `IsIndependentElem`. -/
theorem isIndependentElem_def {K : Type*} [AddCommGroup K] [TopologicalSpace K] (α : K) :
    IsIndependentElem α = DenseRange (fun n : ℤ ↦ n • α) :=
  rfl

/-- Unfolding `IsIndependentElem` as `DenseRange (fun n : ℤ ↦ n • α)`. -/
theorem isIndependentElem_iff_denseRange {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    {α : K} :
    IsIndependentElem α ↔ DenseRange (fun n : ℤ ↦ n • α) :=
  Iff.rfl

/-- In a topological additive group $K$, $\alpha$ is independent if and only if the topological
closure of the cyclic subgroup $\mathbb{Z}\alpha$ equals $\top$. -/
@[simp, grind =]
theorem isIndependentElem_iff_topologicalClosure_eq_top {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] {α : K} :
    IsIndependentElem α ↔ (AddSubgroup.zmultiples α).topologicalClosure = ⊤ := by
  rw [isIndependentElem_def, denseRange_iff_closure_range]
  have htop :
      ((AddSubgroup.zmultiples α).topologicalClosure = ⊤) ↔
        ((AddSubgroup.zmultiples α).topologicalClosure : Set K) = (⊤ : AddSubgroup K) :=
    SetLike.ext'_iff
  rw [htop, AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_top]
  have hrange : Set.range (fun n : ℤ ↦ n • α) = (AddSubgroup.zmultiples α : Set K) := by
    ext x
    simp [AddSubgroup.mem_zmultiples_iff]
  rw [hrange]

/-- An element $\bm{\alpha} \in \mathbb{T}^d$ is independent if and only if the vector of its
canonical representatives $(\widetilde{\alpha_1}, \dots, \widetilde{\alpha_d}) \in [0, 1)^d$ is
non-resonant modulo $\mathbb{Z}^d$. -/
theorem isIndependentElem_torus_iff_isNonResonantModZ_rep {d : ℕ} {α : UnitAddTorus (Fin d)} :
    IsIndependentElem α ↔
      UnitAddTorus.IsNonResonantModZ (fun j : Fin d ↦ unitAddCircleRep (α j)) := by
  set θ : Fin d → ℝ := fun j ↦ unitAddCircleRep (α j)
  have hmk : UnitAddTorus.torusMk θ = α := by
    ext j
    simp [θ, UnitAddTorus.torusMk_apply]
  constructor
  · intro hα
    rw [UnitAddTorus.isNonResonantModZ_iff_forall_exists_int_abs_mul_sub_sub_lt]
    intro β ε hε
    let V : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ j : Fin d, |y j - β j| < ε}
    have hV_open : IsOpen V := by
      have hV_eq : V = ⋂ j : Fin d, {y : Fin d → ℝ | |y j - β j| < ε} := by
        ext y
        simp [V]
      rw [hV_eq]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_lt ((continuous_apply j).sub continuous_const).abs continuous_const
    have hU_open : IsOpen (UnitAddTorus.torusMk '' V) :=
      UnitAddTorus.isOpenQuotientMap_torusMk.isOpenMap V hV_open
    have hU_ne : (UnitAddTorus.torusMk '' V).Nonempty :=
      ⟨UnitAddTorus.torusMk β, β, fun j ↦ by simpa using hε, rfl⟩
    obtain ⟨q, y, hyV, hq⟩ := hα.exists_mem_open hU_open hU_ne
    have htorus : UnitAddTorus.torusMk y = UnitAddTorus.torusMk (q • θ) := by
      rw [UnitAddTorus.torusMk_zsmul, hmk, hq]
    obtain ⟨p, hp⟩ := UnitAddTorus.torusMk_eq_iff.mp htorus
    refine ⟨q, p, fun j ↦ ?_⟩
    have hpj : (q : ℝ) * θ j = y j + (p j : ℝ) := by
      simpa [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] using congr_fun hp j
    have hdiff : (q : ℝ) * θ j - (p j : ℝ) - β j = y j - β j := by linarith
    rw [hdiff]
    exact hyV j
  · intro hθ
    have hnat := UnitAddTorus.denseRange_nsmul_torusMk_of_isNonResonantModZ hθ
    rw [hmk] at hnat
    refine hnat.mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨(m : ℤ), natCast_zsmul α m⟩

/-- **Kronecker's criterion for independent torus elements**: $\bm{\alpha} \in \mathbb{T}^d$ is
independent if and only if $1$ together with the canonical representatives
$\widetilde{\alpha_1}, \dots, \widetilde{\alpha_d} \in [0, 1)$ is $\mathbb{Q}$-linearly
independent (`Option.elim' (1 : ℝ) (fun j ↦ unitAddCircleRep (α j))`). -/
theorem isIndependentElem_torus_iff_linearIndependent_rep {d : ℕ} {α : UnitAddTorus (Fin d)} :
    IsIndependentElem α ↔
      LinearIndependent ℚ (Option.elim' (1 : ℝ) (fun j : Fin d ↦ unitAddCircleRep (α j))) :=
  isIndependentElem_torus_iff_isNonResonantModZ_rep.trans
    UnitAddTorus.isNonResonantModZ_iff_linearIndependent_option

/-- Coordinate weight $w_\varepsilon(\mathbf{x}) = |\{j \in \mathrm{Fin}\,d \mid \|x_j\| \ge
\varepsilon\}|$, counting how many coordinates of $\mathbf{x} \in \mathbb{T}^d$ differ from $0$ by
at least $\varepsilon$. -/
noncomputable def torusCoordWeight {d : ℕ} (ε : ℝ) (x : UnitAddTorus (Fin d)) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin d ↦ ε ≤ ‖x j‖).card

/-- Definitional formula for `torusCoordWeight`. -/
theorem torusCoordWeight_def {d : ℕ} (ε : ℝ) (x : UnitAddTorus (Fin d)) :
    torusCoordWeight ε x =
      (@Finset.filter (Fin d) (fun j ↦ ε ≤ ‖x j‖) (fun _ ↦ Classical.propDecidable _)
        Finset.univ).card :=
  rfl

/-- Evaluation of `torusCoordWeight` under any decidability instance on
`fun j ↦ ε ≤ ‖x j‖`. -/
theorem torusCoordWeight_eq_card_filter {d : ℕ} (ε : ℝ) (x : UnitAddTorus (Fin d))
    [DecidablePred fun j : Fin d ↦ ε ≤ ‖x j‖] :
    torusCoordWeight ε x = (Finset.univ.filter fun j : Fin d ↦ ε ≤ ‖x j‖).card := by
  rw [torusCoordWeight_def]
  congr 1
  exact Finset.filter_congr_decidable Finset.univ (fun j : Fin d ↦ ε ≤ ‖x j‖) _

/-- For `0 < ε`, the coordinate weight of `0 : UnitAddTorus (Fin d)` is `0`. -/
theorem torusCoordWeight_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    torusCoordWeight ε (0 : UnitAddTorus (Fin d)) = 0 := by
  classical
  rw [torusCoordWeight_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  simpa using hε

/-- The coordinate weight `torusCoordWeight ε x` never exceeds the ambient dimension `d`. -/
theorem torusCoordWeight_le_card {d : ℕ} (ε : ℝ) (x : UnitAddTorus (Fin d)) :
    torusCoordWeight ε x ≤ d := by
  classical
  rw [torusCoordWeight_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `torusCoordWeight ε` is invariant under negation on `UnitAddTorus (Fin d)`. -/
@[simp, grind =]
theorem torusCoordWeight_neg {d : ℕ} (ε : ℝ) (x : UnitAddTorus (Fin d)) :
    torusCoordWeight ε (-x) = torusCoordWeight ε x := by
  classical
  simp only [torusCoordWeight_eq_card_filter, Pi.neg_apply, norm_neg]

/-- Antitonicity of `torusCoordWeight ε x` in the threshold `ε`. -/
theorem torusCoordWeight_anti {d : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : UnitAddTorus (Fin d)) :
    torusCoordWeight ε₂ x ≤ torusCoordWeight ε₁ x := by
  classical
  rw [torusCoordWeight_eq_card_filter, torusCoordWeight_eq_card_filter]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hε.trans hj

/-- For `0 < ε`, `torusCoordWeight ε x = 0` if and only if `‖x‖ < ε`. -/
theorem torusCoordWeight_eq_zero_iff {d : ℕ} {ε : ℝ} (hε : 0 < ε) {x : UnitAddTorus (Fin d)} :
    torusCoordWeight ε x = 0 ↔ ‖x‖ < ε := by
  classical
  rw [torusCoordWeight_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    norm_unitAddTorus_lt_iff hε]
  simp

/-- The Bohr-Hamming ball $BH(\bm{\alpha}; k, \varepsilon) = \{n \in \mathbb{Z} \mid
w_\varepsilon(n\bm{\alpha}) \le k\}$ of rank $d$ and radius $(k, \varepsilon)$ around $0$
determined by $\bm{\alpha} \in \mathbb{T}^d$. -/
def bohrHammingBall {d : ℕ} (α : UnitAddTorus (Fin d)) (k : ℕ) (ε : ℝ) : Set ℤ :=
  {n : ℤ | torusCoordWeight ε (n • α) ≤ k}

/-- Definitional formula for `bohrHammingBall`. -/
theorem bohrHammingBall_def {d : ℕ} (α : UnitAddTorus (Fin d)) (k : ℕ) (ε : ℝ) :
    bohrHammingBall α k ε = {n : ℤ | torusCoordWeight ε (n • α) ≤ k} :=
  rfl

/-- Membership characterization for `bohrHammingBall`. -/
@[simp, grind =]
theorem mem_bohrHammingBall_iff {d : ℕ} {α : UnitAddTorus (Fin d)} {k : ℕ} {ε : ℝ} {n : ℤ} :
    n ∈ bohrHammingBall α k ε ↔ torusCoordWeight ε (n • α) ≤ k :=
  Iff.rfl

/-- `0` belongs to `bohrHammingBall α k ε` whenever `0 < ε`. -/
theorem zero_mem_bohrHammingBall {d : ℕ} (α : UnitAddTorus (Fin d)) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    (0 : ℤ) ∈ bohrHammingBall α k ε := by
  simp [torusCoordWeight_zero hε]

/-- Symmetry of `bohrHammingBall α k ε` under integer negation. -/
@[grind =]
theorem neg_mem_bohrHammingBall_iff {d : ℕ} {α : UnitAddTorus (Fin d)} {k : ℕ} {ε : ℝ} {n : ℤ} :
    -n ∈ bohrHammingBall α k ε ↔ n ∈ bohrHammingBall α k ε := by
  simp

/-- For `0 < ε`, a Bohr-Hamming ball with Hamming parameter `k = 0` coincides with
`basicBohrNhdZero α ε`. -/
theorem bohrHammingBall_zero_eq_basicBohrNhdZero {d : ℕ} (α : UnitAddTorus (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    bohrHammingBall α 0 ε = basicBohrNhdZero α ε := by
  ext n
  simp [torusCoordWeight_eq_zero_iff hε]

/-- A set $BH \subseteq \mathbb{Z}$ is a *proper Bohr-Hamming ball* of rank $d$ and radius
$(k, \varepsilon)$ if $k < d$, $\varepsilon > 0$, and $BH = BH(\bm{\alpha}; k, \varepsilon)$ for
some independent element $\bm{\alpha} \in \mathbb{T}^d$. -/
def IsProperBohrHammingBall (d k : ℕ) (ε : ℝ) (BH : Set ℤ) : Prop :=
  k < d ∧ 0 < ε ∧ ∃ α : UnitAddTorus (Fin d), IsIndependentElem α ∧ BH = bohrHammingBall α k ε

/-- Definitional formula for `IsProperBohrHammingBall`. -/
theorem isProperBohrHammingBall_def (d k : ℕ) (ε : ℝ) (BH : Set ℤ) :
    IsProperBohrHammingBall d k ε BH =
      (k < d ∧ 0 < ε ∧
        ∃ α : UnitAddTorus (Fin d), IsIndependentElem α ∧ BH = bohrHammingBall α k ε) :=
  rfl

/-- Logical unfolding lemma for `IsProperBohrHammingBall`. -/
theorem isProperBohrHammingBall_iff {d k : ℕ} {ε : ℝ} {BH : Set ℤ} :
    IsProperBohrHammingBall d k ε BH ↔
      k < d ∧ 0 < ε ∧
        ∃ α : UnitAddTorus (Fin d), IsIndependentElem α ∧ BH = bohrHammingBall α k ε :=
  Iff.rfl

/-- `0` belongs to every proper Bohr-Hamming ball. -/
theorem IsProperBohrHammingBall.zero_mem {d k : ℕ} {ε : ℝ} {BH : Set ℤ}
    (hBH : IsProperBohrHammingBall d k ε BH) : (0 : ℤ) ∈ BH := by
  rcases hBH with ⟨-, hε, α, -, rfl⟩
  exact zero_mem_bohrHammingBall α k hε

/-- Every proper Bohr-Hamming ball is nonempty. -/
theorem IsProperBohrHammingBall.nonempty {d k : ℕ} {ε : ℝ} {BH : Set ℤ}
    (hBH : IsProperBohrHammingBall d k ε BH) : BH.Nonempty :=
  ⟨0, hBH.zero_mem⟩

/-- Concrete witness of an independent element on `UnitAddTorus (Fin 1)` generated by `√2`. -/
theorem isIndependentElem_torusMk_sqrt_two_fin_one :
    IsIndependentElem (UnitAddTorus.torusMk (fun _ : Fin 1 ↦ √2)) := by
  have hnat :=
    UnitAddTorus.denseRange_nsmul_torusMk_of_isNonResonantModZ
      UnitAddTorus.isNonResonantModZ_const_sqrt_two_fin_one
  refine hnat.mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨(m : ℤ), natCast_zsmul _ m⟩

/-- Concrete non-vacuity witness for `IsProperBohrHammingBall` at rank `1`, Hamming parameter `0`,
and radius `1 / 4`. -/
theorem exists_isProperBohrHammingBall_fin_one :
    ∃ BH : Set ℤ, IsProperBohrHammingBall 1 0 (1 / 4) BH :=
  ⟨bohrHammingBall (UnitAddTorus.torusMk (fun _ : Fin 1 ↦ √2)) 0 (1 / 4),
    Nat.zero_lt_one, by norm_num, UnitAddTorus.torusMk (fun _ : Fin 1 ↦ √2),
    isIndependentElem_torusMk_sqrt_two_fin_one, rfl⟩

end BohrHammingBalls

end Papers.arxiv_2002_06994
