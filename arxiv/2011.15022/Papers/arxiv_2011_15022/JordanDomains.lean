module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Normed.Field.Inversion

/-!
# Finitely Connected Planar Jordan Domains and Boundary Localization Homeomorphism

This module formalizes $l$-connected and finitely connected bounded planar Jordan domains, their
canonical outer-curve and disjoint-hole decomposition, inversion of inner boundary curves to the
outer boundary, $l$-connected domains in the upper half-plane $\mathbb{H}$ with outer boundary
$\mathbb{R}$, the boundary localization homeomorphism onto $\overline{H} \cup \{\infty\}$ in the
Riemann sphere, and the rational biholomorphism from an upper half-disk onto $\mathbb{H}$, under
standard Lean axioms, for Amar Deep Sarkar, *Boundary behaviour of the Span metric and its
higher-order curvatures* (`arXiv:2011.15022v1`).

## Main declarations

- `IsLConnectedJordanDomain`, `IsFinitelyConnectedJordanDomain`: bounded connected open subsets of
  $\mathbb{C}$ whose frontier is a union of $l$ pairwise disjoint Jordan curves.
- `isLConnectedJordanDomain_one_iff`, `isLConnectedJordanDomain_ball`,
  `isLConnectedJordanDomain_annulus`, `not_isSimplyConnected_annulus`: `l = 1` and `l = 2` models.
- `IsLConnectedJordanDomain.exists_unique_outer_curve`, `invMap`,
  `isLConnectedJordanDomain_image_invMap`: outer-curve / hole decomposition and hole inversion.
- `IsUpperHalfPlaneLConnectedDomain`, `upperHalfClosureInfty`, `exists_localizationHomeomorphism`:
  upper half-plane $l$-connected model domains and boundary localization homeomorphism.
- `halfDiskToUpperHalfPlane`: rational biholomorphism $z \mapsto \left(\frac{r + z}{r - z}\right)^2$
  from $B(0, r) \cap \mathbb{H}$ onto $\mathbb{H}$.

## Source correspondence

- Section 1 (`main.tex`, lines 185, 284) and Section 3 (`main.tex`, lines 406–411):
  `IsLConnectedJordanDomain`, `IsFinitelyConnectedJordanDomain`,
  `IsLConnectedJordanDomain.exists_unique_outer_curve`, `invMap`,
  `isLConnectedJordanDomain_image_invMap`.
- Lemma 3.1 (, `main.tex`, lines 427–429):
  `IsUpperHalfPlaneLConnectedDomain`, `upperHalfClosureInfty`, `exists_localizationHomeomorphism`.
- Proposition 3.2 (, `main.tex`, lines 433, 493–496):
  `IsLConnectedJordanDomain.exists_isOpen_mem_isSimplyConnected_inter`.
- Lemma 3.3 (, `main.tex`, lines 440–470):
  `IsUpperHalfPlaneLConnectedDomain.exists_ball_inter_eq_upperHalfPlane`,
  `halfDiskToUpperHalfPlane`, `bijOn_halfDiskToUpperHalfPlane`,
  `deriv_halfDiskToUpperHalfPlane`, `im_halfDiskToUpperHalfPlane`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_15022

open Bornology Complex Filter Function Metric Set Topology
open scoped OnePoint

/-! ### 1. $l$-Connected and Finitely Connected Planar Jordan Domains -/

/-- A planar subset $D \subseteq \mathbb{C}$ is an **$l$-connected Jordan domain** if $D$ is open,
connected, and bounded, and $\partial D$ is the union of $l$ pairwise disjoint Jordan curves. -/
def IsLConnectedJordanDomain (l : ℕ) (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ IsBounded D ∧
    ∃ C : Fin l → Set ℂ, (∀ i, TauCeti.IsJordanCurve (C i)) ∧
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧ frontier D = ⋃ i, C i

/-- Explicit unfolding of `IsLConnectedJordanDomain`. -/
theorem isLConnectedJordanDomain_def (l : ℕ) (D : Set ℂ) :
    IsLConnectedJordanDomain l D ↔ IsOpen D ∧ IsConnected D ∧ IsBounded D ∧
      ∃ C : Fin l → Set ℂ, (∀ i, TauCeti.IsJordanCurve (C i)) ∧
        Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧ frontier D = ⋃ i, C i := by rfl

/-- Characterization of `IsLConnectedJordanDomain`. -/
@[simp, grind =]
theorem isLConnectedJordanDomain_iff {l : ℕ} {D : Set ℂ} :
    IsLConnectedJordanDomain l D ↔ IsOpen D ∧ IsConnected D ∧ IsBounded D ∧
      ∃ C : Fin l → Set ℂ, (∀ i, TauCeti.IsJordanCurve (C i)) ∧
        Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧ frontier D = ⋃ i, C i := by rfl

/-- An $l$-connected Jordan domain is open. -/
theorem IsLConnectedJordanDomain.isOpen {l : ℕ} {D : Set ℂ} (h : IsLConnectedJordanDomain l D) :
    IsOpen D := h.1

/-- An $l$-connected Jordan domain is connected. -/
theorem IsLConnectedJordanDomain.isConnected {l : ℕ} {D : Set ℂ}
    (h : IsLConnectedJordanDomain l D) : IsConnected D := h.2.1

/-- An $l$-connected Jordan domain is bounded. -/
theorem IsLConnectedJordanDomain.isBounded {l : ℕ} {D : Set ℂ} (h : IsLConnectedJordanDomain l D) :
    IsBounded D := h.2.2.1

/-- An $l$-connected Jordan domain is nonempty. -/
theorem IsLConnectedJordanDomain.nonempty {l : ℕ} {D : Set ℂ} (h : IsLConnectedJordanDomain l D) :
    D.Nonempty := h.isConnected.nonempty

/-- Every nonempty bounded open subset of $\mathbb{C}$ has nonempty frontier. -/
private lemma nonempty_frontier_of_isOpen_of_isBounded {U : Set ℂ}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUb : IsBounded U) : (frontier U).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, hUo.frontier_eq, Set.sdiff_eq_empty] at hempty
  exact NormedSpace.unbounded_univ ℝ ℂ
    (IsClopen.eq_univ ⟨isClosed_of_closure_subset hempty, hUo⟩ hUne ▸ hUb)

/-- The frontier of an $l$-connected Jordan domain is nonempty. -/
theorem IsLConnectedJordanDomain.frontier_nonempty {l : ℕ} {D : Set ℂ}
    (h : IsLConnectedJordanDomain l D) : (frontier D).Nonempty :=
  nonempty_frontier_of_isOpen_of_isBounded h.isOpen h.nonempty h.isBounded

/-- Every $l$-connected Jordan domain has connectivity $l \ge 1$. -/
theorem IsLConnectedJordanDomain.one_le {l : ℕ} {D : Set ℂ} (h : IsLConnectedJordanDomain l D) :
    1 ≤ l := by
  by_contra hlt; obtain ⟨z, hz⟩ := h.frontier_nonempty; obtain ⟨_, _, _, C, _, _, hfr⟩ := h
  have hl0 : l = 0 := by omega
  subst hl0; rw [hfr, mem_iUnion] at hz; exact Fin.elim0 hz.choose

/-- A planar subset $D \subseteq \mathbb{C}$ is a **finitely connected Jordan domain** if it is an
$l$-connected Jordan domain for some $l \in \mathbb{N}$. -/
def IsFinitelyConnectedJordanDomain (D : Set ℂ) : Prop := ∃ l : ℕ, IsLConnectedJordanDomain l D

/-- Explicit unfolding of `IsFinitelyConnectedJordanDomain`. -/
theorem isFinitelyConnectedJordanDomain_def (D : Set ℂ) :
    IsFinitelyConnectedJordanDomain D ↔ ∃ l : ℕ, IsLConnectedJordanDomain l D := by rfl

/-- Characterization of `IsFinitelyConnectedJordanDomain`. -/
@[simp, grind =]
theorem isFinitelyConnectedJordanDomain_iff {D : Set ℂ} :
    IsFinitelyConnectedJordanDomain D ↔ ∃ l : ℕ, IsLConnectedJordanDomain l D := by rfl

/-- Every $l$-connected Jordan domain is finitely connected. -/
theorem IsLConnectedJordanDomain.isFinitelyConnectedJordanDomain {l : ℕ} {D : Set ℂ}
    (h : IsLConnectedJordanDomain l D) : IsFinitelyConnectedJordanDomain D := ⟨l, h⟩

/-- A finitely connected Jordan domain is open. -/
theorem IsFinitelyConnectedJordanDomain.isOpen {D : Set ℂ} (h : IsFinitelyConnectedJordanDomain D) :
    IsOpen D := let ⟨_, hl⟩ := h; hl.isOpen

/-- A finitely connected Jordan domain is connected. -/
theorem IsFinitelyConnectedJordanDomain.isConnected {D : Set ℂ}
    (h : IsFinitelyConnectedJordanDomain D) : IsConnected D := let ⟨_, hl⟩ := h; hl.isConnected

/-- A finitely connected Jordan domain is bounded. -/
theorem IsFinitelyConnectedJordanDomain.isBounded {D : Set ℂ}
    (h : IsFinitelyConnectedJordanDomain D) : IsBounded D := let ⟨_, hl⟩ := h; hl.isBounded

/-- A finitely connected Jordan domain is nonempty. -/
theorem IsFinitelyConnectedJordanDomain.nonempty {D : Set ℂ}
    (h : IsFinitelyConnectedJordanDomain D) : D.Nonempty := let ⟨_, hl⟩ := h; hl.nonempty

/-- The frontier of a finitely connected Jordan domain is nonempty. -/
theorem IsFinitelyConnectedJordanDomain.frontier_nonempty {D : Set ℂ}
    (h : IsFinitelyConnectedJordanDomain D) : (frontier D).Nonempty :=
  let ⟨_, hl⟩ := h; hl.frontier_nonempty

/-- A $1$-connected Jordan domain is precisely a `TauCeti.IsJordanDomain`. -/
theorem isLConnectedJordanDomain_one_iff {D : Set ℂ} :
    IsLConnectedJordanDomain 1 D ↔ TauCeti.IsJordanDomain D := by
  refine ⟨fun ⟨ho, hc, hb, C, hC, _, hfr⟩ ↦ ⟨ho, hc, hb,
    (by rw [hfr]; ext z; simp : frontier D = C 0) ▸ hC 0⟩, fun h ↦ ?_⟩
  refine ⟨h.isOpen, h.isConnected, h.isBounded, fun _ ↦ frontier D,
    fun _ ↦ h.isJordanCurve_frontier, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩
  ext z; simp

/-- Every Euclidean open disk $B(c, r)$ ($r > 0$) is a $1$-connected Jordan domain. -/
theorem isLConnectedJordanDomain_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsLConnectedJordanDomain 1 (ball c r) :=
  isLConnectedJordanDomain_one_iff.mpr (TauCeti.isJordanDomain_ball c hr)

/-- Every nested Jordan annulus $\mathrm{Ann}(C_1, C_2)$ is a $2$-connected Jordan domain. -/
theorem isLConnectedJordanDomain_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : TauCeti.IsJordanCurve C₁) (h₂ : TauCeti.IsJordanCurve C₂)
    (h : TauCeti.JordanStrictlyEncloses C₁ C₂) :
    IsLConnectedJordanDomain 2 (TauCeti.jordanAnnulus C₁ C₂) := by
  refine ⟨h₁.isOpen_jordanAnnulus h₂, h.isConnected_jordanAnnulus h₁ h₂,
    h₂.isBounded_jordanAnnulus C₁, ![C₁, C₂], Fin.forall_fin_two.mpr ⟨h₁, h₂⟩, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, h.disjoint, h.disjoint.symm, (hij rfl).elim]
  · rw [h.frontier_jordanAnnulus h₁ h₂]; ext z; simp [Fin.exists_fin_two]

/-- Every concentric Euclidean annulus $B(c, R) \setminus \overline{B}(c, r)$ ($0 < r < R$) is a
$2$-connected Jordan domain. -/
theorem isLConnectedJordanDomain_annulus (c : ℂ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsLConnectedJordanDomain 2 (ball c R \ closedBall c r) := by
  have hR_pos : 0 < R := hr.trans hR
  have henc : TauCeti.JordanStrictlyEncloses (sphere c r) (sphere c R) := by
    rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere c hR_pos.le]
    exact fun z hz ↦ mem_ball.mpr ((mem_sphere.mp hz).trans_lt hR)
  exact TauCeti.jordanAnnulus_sphere c hr.le hR_pos.le ▸ isLConnectedJordanDomain_jordanAnnulus
    (TauCeti.isJordanCurve_sphere c hr) (TauCeti.isJordanCurve_sphere c hR_pos) henc

/-- Every concentric Euclidean annulus $B(c, R) \setminus \overline{B}(c, r)$ ($0 < r < R$) is a
finitely connected Jordan domain. -/
theorem isFinitelyConnectedJordanDomain_annulus (c : ℂ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsFinitelyConnectedJordanDomain (ball c R \ closedBall c r) :=
  (isLConnectedJordanDomain_annulus c hr hR).isFinitelyConnectedJordanDomain

/-- A concentric Euclidean annulus $B(c, R) \setminus \overline{B}(c, r)$ ($0 < r < R$) is not
simply connected. -/
theorem not_isSimplyConnected_annulus (c : ℂ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ¬ IsSimplyConnected (ball c R \ closedBall c r) := by
  intro hsc; have hsub := hsc.filledHull_subset (isOpen_ball.sdiff isClosed_closedBall)
  let s : ℝ := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs_pos : 0 < s := hr.trans hrs
  have hsph : sphere c s ⊆ ball c R \ closedBall c r := fun z hz ↦ by
    rw [Set.mem_sdiff, mem_ball, mem_closedBall, mem_sphere.mp hz]; exact ⟨hsR, not_le.mpr hrs⟩
  have hc_mem : c ∈ TauCeti.filledHull (sphere c s) :=
    (TauCeti.filledHull_sphere c hs_pos.le).symm ▸ mem_closedBall_self hs_pos.le
  exact (hsub (TauCeti.filledHull_mono hsph hc_mem)).2 (mem_closedBall_self hr.le)

/-! ### 2. Canonical Outer-Curve & Disjoint-Hole Structure Theorem and Inversion -/

/-- Local two-sided Schoenflies neighborhood lemma: at every point $z$ on a planar Jordan curve
$\Gamma \subseteq \mathbb{C}$ inside an open set $W \ni z$, there exists an open neighborhood
$B \subseteq W$ of $z$ whose intersections with both $\mathrm{Int}(\Gamma)$ and
$\mathrm{Ext}(\Gamma)$ are connected and simply connected. -/
private lemma exists_open_nhds_two_sides_of_isJordanCurve {Γ W : Set ℂ}
    (hΓ : TauCeti.IsJordanCurve Γ) (hWo : IsOpen W) {z : ℂ} (hzΓ : z ∈ Γ) (hzW : z ∈ W) :
    ∃ B : Set ℂ, IsOpen B ∧ z ∈ B ∧ B ⊆ W ∧
      IsConnected (B ∩ TauCeti.jordanInside Γ) ∧
      IsSimplyConnected (B ∩ TauCeti.jordanInside Γ) ∧
      IsConnected (B ∩ TauCeti.jordanOutside Γ) ∧
      IsSimplyConnected (B ∩ TauCeti.jordanOutside Γ) := by
  obtain ⟨e, heS, heI, heF⟩ := hΓ.exists_homeomorph_image_sphere
  have heO : e '' (closedBall (0 : ℂ) 1)ᶜ = TauCeti.jordanOutside Γ := by
    rw [Set.image_compl_eq e.bijective, heF, TauCeti.jordanOutside_def]
  set ζ : ℂ := e.symm z
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp
    ((e.injective.mem_set_image).mp (by simpa [ζ] using (heS.symm ▸ hzΓ : z ∈ e '' sphere 0 1)))
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm ▸ one_ne_zero)
  let φ : ℂ → ℂ := fun w ↦ ζ * Complex.exp w
  have hφ_diff : Differentiable ℂ φ := (differentiable_id.cexp).const_mul ζ
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp
    ((hWo.preimage e.continuous).preimage hφ_diff.continuous) 0 (by simp [φ, ζ, hzW])
  let δ : ℝ := min 1 (r₀ / 3)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  set Q : Set ℂ := {w : ℂ | |w.re| < δ ∧ |w.im| < δ}
  have hQo : IsOpen Q := (isOpen_lt (continuous_abs.comp Complex.continuous_re)
    continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hQ_ball : Q ⊆ ball 0 r₀ := fun w hw ↦ mem_ball_zero_iff.mpr (by
    have := Complex.norm_le_abs_re_add_abs_im w
    have := lt_of_lt_of_le hw.1 (min_le_right 1 (r₀ / 3))
    have := lt_of_lt_of_le hw.2 (min_le_right 1 (r₀ / 3)); linarith)
  have hφ_inj : InjOn φ Q := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hζ_ne heq)
    have him : w₁.im - w₂.im = (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn; simp [Complex.add_im, Complex.mul_im] at h; linarith
    have hdiff_lt : |w₁.im - w₂.im| < 2 :=
      (abs_sub _ _).trans_lt ((add_lt_add hw₁.2 hw₂.2).trans_le (by linarith))
    have hn0 : n = 0 := by_contra fun hne ↦ by
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have : |w₁.im - w₂.im| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [him, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith
    simpa [hn0] using hn
  set B : Set ℂ := e '' (φ '' Q)
  have hBo : IsOpen B := e.isOpenMap _
    (TauCeti.isOpen_image_of_differentiableOn_of_injOn hQo hφ_diff.differentiableOn hφ_inj)
  have hzB : z ∈ B := ⟨ζ, ⟨0, by simp [Q, hδ_pos], by simp [φ]⟩, by simp [ζ]⟩
  have hBW : B ⊆ W := by rintro _ ⟨_, ⟨w, hwQ, rfl⟩, rfl⟩; exact hball_sub (hQ_ball hwQ)
  have hconv_im : Convex ℝ {w : ℂ | |w.im| < δ} :=
    (by ext w; simp [abs_lt] : {w : ℂ | |w.im| < δ} = {w | -δ < w.im} ∩ {w | w.im < δ}) ▸
      (convex_halfSpace_im_gt (-δ)).inter (convex_halfSpace_im_lt δ)
  have hrect : ∀ a b : ℝ, a < b → -δ ≤ a → b ≤ δ →
      IsConnected (e '' (φ '' {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im| < δ})) ∧
      IsSimplyConnected (e '' (φ '' {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im| < δ})) := by
    intro a b hab ha hb
    set R : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im| < δ}
    have hR_sub : R ⊆ Q := fun _ hw ↦ ⟨abs_lt.mpr ⟨ha.trans_lt hw.1, hw.2.1.trans_le hb⟩, hw.2.2⟩
    have hR_open : IsOpen R := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hR_ne : R.Nonempty := ⟨(((a + b) / 2 : ℝ) : ℂ), by
      simp only [R, mem_ofPred_eq, ofReal_re, ofReal_im, abs_zero]
      exact ⟨by linarith, by linarith, hδ_pos⟩⟩
    have hR_conv : Convex ℝ R :=
      (convex_halfSpace_re_gt a).inter ((convex_halfSpace_re_lt b).inter hconv_im)
    exact ⟨((hR_conv.isConnected hR_ne).image φ hφ_diff.continuous.continuousOn).image
        e e.continuous.continuousOn,
      e.isSimplyConnected_image.mpr (TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
        hR_open (hR_conv.isSimplyConnected hR_ne) hφ_diff.differentiableOn (hφ_inj.mono hR_sub))⟩
  have hB_in : B ∩ TauCeti.jordanInside Γ =
      e '' (φ '' {w : ℂ | -δ < w.re ∧ w.re < 0 ∧ |w.im| < δ}) := by
    rw [TauCeti.jordanInside_def, ← heI, ← image_inter e.injective]; congr 1; ext u; constructor
    · rintro ⟨⟨w, hwQ, rfl⟩, hu_b⟩
      rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul, Complex.norm_exp,
        Real.exp_lt_one_iff] at hu_b
      exact ⟨w, ⟨(abs_lt.mp hwQ.1).1, hu_b, hwQ.2⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩; refine ⟨⟨w, ⟨abs_lt.mpr ⟨hw.1, hw.2.1.trans hδ_pos⟩, hw.2.2⟩, rfl⟩, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]
      exact hw.2.1
  have hB_out : B ∩ TauCeti.jordanOutside Γ =
      e '' (φ '' {w : ℂ | 0 < w.re ∧ w.re < δ ∧ |w.im| < δ}) := by
    rw [← heO, ← image_inter e.injective]; congr 1; ext u; constructor
    · rintro ⟨⟨w, hwQ, rfl⟩, hu_o⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, hζ_norm, one_mul,
        Complex.norm_exp, Real.one_lt_exp_iff] at hu_o
      exact ⟨w, ⟨hu_o, (abs_lt.mp hwQ.1).2, hwQ.2⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, ⟨abs_lt.mpr ⟨(neg_lt_zero.mpr hδ_pos).trans hw.1, hw.2.1⟩, hw.2.2⟩, rfl⟩, ?_⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, hζ_norm, one_mul,
        Complex.norm_exp, Real.one_lt_exp_iff]
      exact hw.1
  obtain ⟨hc_neg, hsc_neg⟩ := hrect (-δ) 0 (neg_lt_zero.mpr hδ_pos) le_rfl hδ_pos.le
  obtain ⟨hc_pos, hsc_pos⟩ := hrect 0 δ hδ_pos (neg_nonpos.mpr hδ_pos.le) le_rfl
  exact ⟨B, hBo, hzB, hBW, hB_in ▸ hc_neg, hB_in ▸ hsc_neg, hB_out ▸ hc_pos, hB_out ▸ hsc_pos⟩

/-- **Canonical outer-curve and disjoint-hole structure theorem** for $l$-connected planar Jordan
domains: there exists a unique outer index $i_0 : \mathrm{Fin}\, l$ such that $C_{i_0}$ strictly
encloses $C_j$ ($j \ne i_0$), the filled hulls $\widehat{C_j}$ ($j \ne i_0$) are pairwise disjoint,
and $D = \mathrm{Int}(C_{i_0}) \setminus \bigcup_{j \ne i_0} \widehat{C_j}$. -/
theorem IsLConnectedJordanDomain.exists_unique_outer_curve {l : ℕ} {D : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {C : Fin l → Set ℂ}
    (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (hfr : frontier D = ⋃ i, C i) :
    ∃! i₀ : Fin l, (∀ j, j ≠ i₀ → TauCeti.JordanStrictlyEncloses (C j) (C i₀)) ∧
      (∀ j k, j ≠ i₀ → k ≠ i₀ → j ≠ k →
        Disjoint (TauCeti.filledHull (C j)) (TauCeti.filledHull (C k))) ∧
      D = TauCeti.jordanInside (C i₀) \
        ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.filledHull (C j.1) := by
  classical
  have hC_sub_cl : ∀ i, C i ⊆ closure D := fun i ↦
    (subset_iUnion C i).trans (hfr ▸ frontier_subset_closure)
  have hD_disj_fr : Disjoint D (frontier D) := (disjoint_frontier_iff_isOpen.mpr hD.isOpen).symm
  have hD_side : ∀ i, D ⊆ TauCeti.jordanInside (C i) ∨ D ⊆ TauCeti.jordanOutside (C i) :=
    fun i ↦ (hC i).subset_jordanInside_or_jordanOutside hD.isConnected.isPreconnected
      (hD_disj_fr.mono_right (hfr ▸ subset_iUnion C i))
  obtain ⟨z_max, hz_max_cl, hz_max_ge⟩ := hD.isBounded.isCompact_closure.exists_isMaxOn
    hD.nonempty.closure Complex.continuous_re.continuousOn
  have hz_max_re : ∀ w ∈ closure D, w.re ≤ z_max.re := isMaxOn_iff.mp hz_max_ge
  have hz_max_notD : z_max ∉ D := fun hzD ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen z_max hzD
    have hw_D : z_max + ((ε / 2 : ℝ) : ℂ) ∈ D := hball (by
      rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
    have hle := hz_max_re _ (subset_closure hw_D)
    simp only [Complex.add_re, Complex.ofReal_re] at hle; linarith
  have hz_max_fr : z_max ∈ ⋃ i, C i := hfr ▸ hD.isOpen.frontier_eq ▸ ⟨hz_max_cl, hz_max_notD⟩
  obtain ⟨i₀, hz_i₀⟩ := mem_iUnion.mp hz_max_fr
  have hD_in_i₀ : D ⊆ TauCeti.jordanInside (C i₀) := by
    rcases hD_side i₀ with hin | hout
    · exact hin
    exfalso
    set W : Set ℂ := (⋃ (j : {j : Fin l // j ≠ i₀}), C j.1)ᶜ
    have hWo : IsOpen W :=
      (isClosed_iUnion_of_finite fun j : {j : Fin l // j ≠ i₀} ↦ (hC j.1).isClosed).isOpen_compl
    have hzW : z_max ∈ W := by
      simp only [W, mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj ↦ disjoint_left.mp (hdisj j.2.symm) hz_i₀ hj
    obtain ⟨B, hBo, hzB, hBW, -, -, hSout_conn, -⟩ :=
      exists_open_nhds_two_sides_of_isJordanCurve (hC i₀) hWo hz_i₀ hzW
    set S_out : Set ℂ := B ∩ TauCeti.jordanOutside (C i₀)
    have hSout_disj_fr : Disjoint S_out (frontier D) := by
      rw [hfr, disjoint_iUnion_right]; intro k; by_cases hk : k = i₀
      · subst hk
        exact (TauCeti.disjoint_self_jordanOutside (C k)).symm.mono_left inter_subset_right
      · exact disjoint_left.mpr fun w hwB hwk ↦ hBW hwB.1 (mem_iUnion.mpr ⟨⟨k, hk⟩, hwk⟩)
    obtain ⟨w₀, hw₀B, hw₀D⟩ := _root_.mem_closure_iff.mp hz_max_cl B hBo hzB
    have hSout_cov : S_out ⊆ D ∪ (closure D)ᶜ := fun w hw ↦ if hwcl : w ∈ closure D then
      Or.inl (by_contra fun hwD ↦
        disjoint_left.mp hSout_disj_fr hw (hD.isOpen.frontier_eq ▸ ⟨hwcl, hwD⟩)) else Or.inr hwcl
    have hSout_sub_D : S_out ⊆ D :=
      (IsPreconnected.subset_or_subset hD.isOpen isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) hSout_cov
          hSout_conn.isPreconnected).resolve_right fun h ↦ h ⟨hw₀B, hout hw₀D⟩ (subset_closure hw₀D)
    obtain ⟨δ, hδ, hballB⟩ := Metric.isOpen_iff.mp hBo z_max hzB
    let ε : ℝ := δ / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hw_B : z_max + (ε : ℂ) ∈ B := hballB (by
      rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg hε.le]
      dsimp [ε]; linarith)
    have hray_compl : (fun t : ℝ ↦ z_max + (t : ℂ)) '' Ici ε ⊆ (C i₀)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hwC; have hle := hz_max_re _ (hC_sub_cl i₀ hwC)
      simp only [Complex.add_re, Complex.ofReal_re] at hle; have : ε ≤ t := ht; linarith
    have hray_sub_comp : (fun t : ℝ ↦ z_max + (t : ℂ)) '' Ici ε ⊆
        connectedComponentIn (C i₀)ᶜ (z_max + (ε : ℂ)) :=
      ((convex_Ici ε).isPreconnected.image _ (by fun_prop)).subset_connectedComponentIn
        ⟨ε, (le_rfl : ε ∈ Ici ε), rfl⟩ hray_compl
    have hray_unbdd : ¬ IsBounded ((fun t : ℝ ↦ z_max + (t : ℂ)) '' Ici ε) := by
      rw [isBounded_iff_forall_norm_le]; rintro ⟨M, hM⟩
      let t₀ : ℝ := max ε (M + ‖z_max‖ + 1)
      have hle : ‖z_max + (t₀ : ℂ)‖ ≤ M := hM _ ⟨t₀, le_max_left _ _, rfl⟩
      have ht₀_pos : 0 ≤ t₀ := hε.le.trans (le_max_left _ _)
      have htri : t₀ - ‖z_max‖ ≤ ‖z_max + (t₀ : ℂ)‖ := by
        calc t₀ - ‖z_max‖ = ‖(t₀ : ℂ)‖ - ‖-z_max‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg ht₀_pos, norm_neg]
          _ ≤ ‖(t₀ : ℂ) - (-z_max)‖ := norm_sub_norm_le _ _
          _ = ‖z_max + (t₀ : ℂ)‖ := by rw [sub_neg_eq_add, add_comm]
      have : M + ‖z_max‖ + 1 ≤ t₀ := le_max_right _ _; linarith
    have hw_out : z_max + (ε : ℂ) ∈ TauCeti.jordanOutside (C i₀) := by
      rw [TauCeti.mem_jordanOutside_iff, TauCeti.mem_filledHull_iff]
      exact fun hbdd ↦ hray_unbdd (hbdd.subset hray_sub_comp)
    have hle := hz_max_re _ (subset_closure (hSout_sub_D ⟨hw_B, hw_out⟩))
    simp only [Complex.add_re, Complex.ofReal_re] at hle; linarith
  have hcl_sub : closure D ⊆ TauCeti.filledHull (C i₀) :=
    (closure_mono hD_in_i₀).trans (le_of_eq (hC i₀).closure_jordanInside)
  have henc : ∀ j, j ≠ i₀ → TauCeti.JordanStrictlyEncloses (C j) (C i₀) := fun j hj ↦
    TauCeti.jordanStrictlyEncloses_iff_jordanEncloses_and_disjoint.mpr
      ⟨TauCeti.jordanEncloses_iff.mpr ((hC_sub_cl j).trans hcl_sub), hdisj hj⟩
  have hD_out : ∀ j, j ≠ i₀ → D ⊆ TauCeti.jordanOutside (C j) := fun j hj ↦
    (hD_side j).resolve_left fun hin ↦ by
      have hsub_i₀ := (hC_sub_cl i₀).trans (((closure_mono hin).trans
        (le_of_eq (hC j).closure_jordanInside)).trans
          ((henc j hj).filledHull_subset_jordanInside (hC j) (hC i₀)))
      obtain ⟨w, hw⟩ := (hC i₀).nonempty; exact (TauCeti.mem_jordanInside_iff.mp (hsub_i₀ hw)).2 hw
  have hdisj_holes : ∀ j k, j ≠ i₀ → k ≠ i₀ → j ≠ k →
      Disjoint (TauCeti.filledHull (C j)) (TauCeti.filledHull (C k)) := by
    have hsub_out : ∀ a b, b ≠ i₀ → a ≠ b → C a ⊆ TauCeti.jordanOutside (C b) := by
      intro a b hb hab z hz; rw [TauCeti.mem_jordanOutside_iff]; intro hzFb
      rcases (TauCeti.jordanInside_union_self (C b)).symm ▸ hzFb with hzIb | hzCb
      · exact ((closure_mono (hD_out b hb)).trans
          (le_of_eq (hC b).closure_jordanOutside)) (hC_sub_cl a hz) hzIb
      · exact disjoint_left.mp (hdisj hab) hz hzCb
    exact fun j k hj hk hjk ↦ ((hC j).disjoint_filledHull_iff_subset_jordanOutside (hC k)).mpr
      ⟨hsub_out j k hk hjk, hsub_out k j hj hjk.symm⟩
  set D_tilde : Set ℂ :=
    TauCeti.jordanInside (C i₀) \ ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.filledHull (C j.1)
  have hD_sub_tilde : D ⊆ D_tilde := subset_sdiff.mpr ⟨hD_in_i₀, disjoint_iUnion_right.mpr
    fun ⟨j, hj⟩ ↦ disjoint_left.mpr fun _ hzD hzF ↦
      TauCeti.mem_jordanOutside_iff.mp (hD_out j hj hzD) hzF⟩
  have hD_eq_tilde : D = D_tilde := by
    refine Subset.antisymm hD_sub_tilde ?_; by_contra hnot_sub
    set V : Set ℂ := D_tilde \ D
    have hVne : V.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun heq ↦ hnot_sub (Set.sdiff_eq_empty.mp heq)
    have hDtilde_open : IsOpen D_tilde := (hC i₀).isOpen_jordanInside.sdiff
      (isClosed_iUnion_of_finite fun j : {j : Fin l // j ≠ i₀} ↦
        (hC j.1).isClosed.isClosed_filledHull)
    have hDtilde_disj_fr : Disjoint D_tilde (frontier D) := by
      rw [hfr, disjoint_iUnion_right]; intro m; by_cases hm : m = i₀
      · subst hm; exact (TauCeti.disjoint_jordanInside_self (C m)).mono_left sdiff_subset
      · exact disjoint_left.mpr fun _ hz hzm ↦
          hz.2 (mem_iUnion.mpr ⟨⟨m, hm⟩, TauCeti.subset_filledHull hzm⟩)
    have hV_eq_cl : V = D_tilde \ closure D := by
      ext z; simp only [V, Set.mem_sdiff]
      exact ⟨fun ⟨hzT, hzD⟩ ↦ ⟨hzT, fun hzcl ↦
          disjoint_left.mp hDtilde_disj_fr hzT (hD.isOpen.frontier_eq ▸ ⟨hzcl, hzD⟩)⟩,
        fun ⟨hzT, hzcl⟩ ↦ ⟨hzT, fun hzD ↦ hzcl (subset_closure hzD)⟩⟩
    have hVo : IsOpen V := hV_eq_cl ▸ hDtilde_open.sdiff isClosed_closure
    obtain ⟨z₁, hz₁_fr⟩ := nonempty_frontier_of_isOpen_of_isBounded hVo hVne
      (((hC i₀).isBounded_jordanInside.subset sdiff_subset).subset sdiff_subset)
    have hz₁_clV : z₁ ∈ closure V := frontier_subset_closure hz₁_fr
    have hz₁_notD : z₁ ∉ D := fun hzD ↦
      disjoint_left.mp (disjoint_sdiff_self_left.closure_left hD.isOpen) hz₁_clV hzD
    have hz₁_notT : z₁ ∉ D_tilde := fun hzT ↦ (hVo.frontier_eq ▸ hz₁_fr).2 ⟨hzT, hz₁_notD⟩
    have hz₁_Fi₀ : z₁ ∈ TauCeti.filledHull (C i₀) :=
      (closure_mono (sdiff_subset.trans sdiff_subset)).trans
        (le_of_eq (hC i₀).closure_jordanInside) hz₁_clV
    obtain ⟨m, hz₁_Cm⟩ : ∃ m : Fin l, z₁ ∈ C m := by
      by_cases hz₁_Ci₀ : z₁ ∈ C i₀
      · exact ⟨i₀, hz₁_Ci₀⟩
      · have hz₁_Ii₀ := TauCeti.mem_jordanInside_iff.mpr ⟨hz₁_Fi₀, hz₁_Ci₀⟩
        obtain ⟨⟨j, hj⟩, hz₁_Fj⟩ : ∃ j : {j : Fin l // j ≠ i₀}, z₁ ∈ TauCeti.filledHull (C j.1) :=
          by_contra fun hno ↦ by
            push Not at hno; exact hz₁_notT ⟨hz₁_Ii₀, by simpa [mem_iUnion] using hno⟩
        have hV_disj_Ij : Disjoint V (TauCeti.jordanInside (C j)) := disjoint_left.mpr
          fun _ hwV hwIj ↦ hwV.1.2
            (mem_iUnion.mpr ⟨⟨j, hj⟩, TauCeti.jordanInside_subset_filledHull (C j) hwIj⟩)
        have hz₁_notIj :=
          disjoint_left.mp (hV_disj_Ij.closure_left (hC j).isOpen_jordanInside) hz₁_clV
        exact ⟨j, by_contra fun hz₁_notCj ↦
          hz₁_notIj (TauCeti.mem_jordanInside_iff.mpr ⟨hz₁_Fj, hz₁_notCj⟩)⟩
    have hDV_union : D ∪ V = D_tilde := union_sdiff_cancel hD_sub_tilde
    have hDV_disj : Disjoint D V := disjoint_sdiff_self_right
    by_cases hm : m = i₀
    · subst hm
      set W : Set ℂ := (⋃ (j : {j : Fin l // j ≠ m}), TauCeti.filledHull (C j.1))ᶜ
      have hWo : IsOpen W := (isClosed_iUnion_of_finite fun j : {j : Fin l // j ≠ m} ↦
        (hC j.1).isClosed.isClosed_filledHull).isOpen_compl
      have hz₁W : z₁ ∈ W := by
        simp only [W, mem_compl_iff, mem_iUnion, not_exists]
        exact fun ⟨j, hj⟩ hF ↦ (TauCeti.mem_jordanInside_iff.mp
          ((henc j hj).filledHull_subset_jordanInside (hC j) (hC m) hF)).2 hz₁_Cm
      obtain ⟨B, hBo, hz₁B, hBW, hSin_conn, -, -, -⟩ :=
        exists_open_nhds_two_sides_of_isJordanCurve (hC m) hWo hz₁_Cm hz₁W
      have hS_sub : B ∩ TauCeti.jordanInside (C m) ⊆ D ∪ V :=
        hDV_union.symm ▸ fun _ ⟨hwB, hwI⟩ ↦ ⟨hwI, hBW hwB⟩
      obtain ⟨wD, hwDB, hwDD⟩ := _root_.mem_closure_iff.mp (hC_sub_cl m hz₁_Cm) B hBo hz₁B
      obtain ⟨wV, hwVB, hwVV⟩ := _root_.mem_closure_iff.mp hz₁_clV B hBo hz₁B
      rcases IsPreconnected.subset_or_subset hD.isOpen hVo hDV_disj hS_sub
        hSin_conn.isPreconnected with hSD | hSV
      exacts [disjoint_left.mp hDV_disj (hSD ⟨hwVB, hwVV.1.1⟩) hwVV,
        disjoint_left.mp hDV_disj hwDD (hSV ⟨hwDB, hD_in_i₀ hwDD⟩)]
    · set W : Set ℂ := TauCeti.jordanInside (C i₀) \
          ⋃ (k : {k : Fin l // k ≠ i₀ ∧ k ≠ m}), TauCeti.filledHull (C k.1)
      have hWo : IsOpen W := (hC i₀).isOpen_jordanInside.sdiff
        (isClosed_iUnion_of_finite fun k : {k : Fin l // k ≠ i₀ ∧ k ≠ m} ↦
          (hC k.1).isClosed.isClosed_filledHull)
      have hz₁W : z₁ ∈ W := ⟨TauCeti.jordanStrictlyEncloses_iff.mp (henc m hm) hz₁_Cm, by
        simp only [mem_iUnion, not_exists]
        exact fun ⟨k, hk_i₀, hk_m⟩ hFk ↦ disjoint_left.mp
          (hdisj_holes m k hm hk_i₀ hk_m.symm) (TauCeti.subset_filledHull hz₁_Cm) hFk⟩
      obtain ⟨B, hBo, hz₁B, hBW, -, -, hSout_conn, -⟩ :=
        exists_open_nhds_two_sides_of_isJordanCurve (hC m) hWo hz₁_Cm hz₁W
      have hS_sub : B ∩ TauCeti.jordanOutside (C m) ⊆ D ∪ V := by
        rw [hDV_union]; rintro w ⟨hwB, hwOut⟩
        refine ⟨(hBW hwB).1, ?_⟩; simp only [mem_iUnion, not_exists]
        exact fun ⟨j, hj⟩ hwFj ↦ if hjm : j = m then
          TauCeti.mem_jordanOutside_iff.mp hwOut (hjm ▸ hwFj)
        else (hBW hwB).2 (mem_iUnion.mpr ⟨⟨j, hj, hjm⟩, hwFj⟩)
      obtain ⟨wD, hwDB, hwDD⟩ := _root_.mem_closure_iff.mp (hC_sub_cl m hz₁_Cm) B hBo hz₁B
      obtain ⟨wV, hwVB, hwVV⟩ := _root_.mem_closure_iff.mp hz₁_clV B hBo hz₁B
      have hwVS : wV ∈ B ∩ TauCeti.jordanOutside (C m) :=
        ⟨hwVB, TauCeti.mem_jordanOutside_iff.mpr fun hwFm ↦
          hwVV.1.2 (mem_iUnion.mpr ⟨⟨m, hm⟩, hwFm⟩)⟩
      rcases IsPreconnected.subset_or_subset hD.isOpen hVo hDV_disj hS_sub
        hSout_conn.isPreconnected with hSD | hSV
      exacts [disjoint_left.mp hDV_disj (hSD hwVS) hwVV,
        disjoint_left.mp hDV_disj hwDD (hSV ⟨hwDB, hD_out m hm hwDD⟩)]
  exact ⟨i₀, ⟨henc, hdisj_holes, hD_eq_tilde⟩, fun i₁ ⟨henc₁, _, _⟩ ↦ by_contra fun hne ↦
    (henc i₁ hne).asymm (hC i₁) (hC i₀) (henc₁ i₀ (Ne.symm hne))⟩

/-- Filling the $l - 1$ inner holes $\widehat{C_j}$ ($j \ne i_0$) of $D$ recovers
$\mathrm{Int}(C_{i_0})$. -/
theorem union_filledHull_eq_jordanInside {l : ℕ} {D : Set ℂ} {C : Fin l → Set ℂ} {i₀ : Fin l}
    (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (henc : ∀ j, j ≠ i₀ → TauCeti.JordanStrictlyEncloses (C j) (C i₀))
    (hD_eq : D = TauCeti.jordanInside (C i₀) \
      ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.filledHull (C j.1)) :
    D ∪ ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.filledHull (C j.1) =
      TauCeti.jordanInside (C i₀) :=
  hD_eq ▸ sdiff_union_of_subset
    (iUnion_subset fun j ↦ (henc j.1 j.2).filledHull_subset_jordanInside (hC j.1) (hC i₀))

/-- Closure formula $\overline{D} = \widehat{C_{i_0}} \setminus \bigcup_{j \ne i_0}
\mathrm{Int}(C_j)$ for an $l$-connected planar Jordan domain. -/
theorem closure_eq_filledHull_sdiff_iUnion_jordanInside {l : ℕ} {D : Set ℂ}
    {C : Fin l → Set ℂ} {i₀ : Fin l}
    (hC : ∀ i, TauCeti.IsJordanCurve (C i)) (hfr : frontier D = ⋃ i, C i)
    (hD_eq : D = TauCeti.jordanInside (C i₀) \
      ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.filledHull (C j.1)) :
    closure D = TauCeti.filledHull (C i₀) \
      ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.jordanInside (C j.1) := by
  refine Subset.antisymm (subset_sdiff.mpr ⟨(closure_mono (hD_eq ▸ sdiff_subset)).trans
      (le_of_eq (hC i₀).closure_jordanInside), disjoint_iUnion_right.mpr fun ⟨j, hj⟩ ↦
        (hD_eq ▸ disjoint_sdiff_self_left.mono_right ((TauCeti.jordanInside_subset_filledHull
          (C j)).trans (subset_iUnion (fun k : {k : Fin l // k ≠ i₀} ↦
            TauCeti.filledHull (C k.1)) ⟨j, hj⟩))).closure_left (hC j).isOpen_jordanInside⟩)
    fun z ⟨hzFi₀, hznI⟩ ↦ ?_
  by_cases hz_someC : ∃ j : Fin l, z ∈ C j
  · obtain ⟨j, hzj⟩ := hz_someC; exact frontier_subset_closure (hfr ▸ mem_iUnion.mpr ⟨j, hzj⟩)
  · push Not at hz_someC
    refine subset_closure (hD_eq ▸ ⟨TauCeti.mem_jordanInside_iff.mpr ⟨hzFi₀, hz_someC i₀⟩, ?_⟩)
    simp only [mem_iUnion, not_exists] at hznI ⊢
    exact fun ⟨j, hj⟩ hzFj ↦ hznI ⟨j, hj⟩ (TauCeti.mem_jordanInside_iff.mpr ⟨hzFj, hz_someC j⟩)

/-- Planar inversion $T_a(z) = (z - a)^{-1}$ centered at $a \in \mathbb{C}$. -/
noncomputable def invMap (a : ℂ) (z : ℂ) : ℂ := (z - a)⁻¹

/-- Explicit unfolding of `invMap`. -/
theorem invMap_def (a z : ℂ) : invMap a z = (z - a)⁻¹ := by rfl

/-- Pointwise evaluation of `invMap`. -/
@[simp, grind =]
theorem invMap_apply (a z : ℂ) : invMap a z = (z - a)⁻¹ := by rfl

/-- Global injectivity of `invMap a` on $\mathbb{C}$. -/
private lemma invMap_injective (a : ℂ) : Injective (invMap a) := fun _ _ h ↦ by
  rw [invMap_apply, invMap_apply] at h; exact sub_left_injective (inv_injective h)

/-- Holomorphy of `invMap a` away from its pole $a$. -/
theorem differentiableOn_invMap (a : ℂ) : DifferentiableOn ℂ (invMap a) {z : ℂ | z ≠ a} :=
  (differentiableOn_id.sub (differentiableOn_const a)).inv fun _ hz ↦ sub_ne_zero.mpr hz

/-- **Inversion reduction for inner boundary curves**: for $m \ne i_0$ and
$a \in \mathrm{Int}(C_m)$, $T_a(z) = (z - a)^{-1}$ maps $D$ biholomorphically onto an $l$-connected
Jordan domain $T_a(D)$ whose unique outer boundary curve is $T_a(C_m)$. -/
theorem isLConnectedJordanDomain_image_invMap {l : ℕ} {D : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {C : Fin l → Set ℂ} {i₀ m : Fin l}
    (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (hfr : frontier D = ⋃ i, C i)
    (hD_eq : D = TauCeti.jordanInside (C i₀) \
      ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.filledHull (C j.1))
    (hm : m ≠ i₀) {a : ℂ} (ha : a ∈ TauCeti.jordanInside (C m)) :
    a ∉ closure D ∧ DifferentiableOn ℂ (invMap a) (closure D) ∧
      BijOn (invMap a) D (invMap a '' D) ∧
      BijOn (invMap a) (closure D) (closure (invMap a '' D)) ∧
      IsLConnectedJordanDomain l (invMap a '' D) ∧
      (∀ i, TauCeti.IsJordanCurve (invMap a '' C i)) ∧
      Pairwise (fun i j ↦ Disjoint (invMap a '' C i) (invMap a '' C j)) ∧
      frontier (invMap a '' D) = ⋃ i, invMap a '' C i ∧
      (∀ j, j ≠ m → TauCeti.JordanStrictlyEncloses (invMap a '' C j) (invMap a '' C m)) ∧
      invMap a '' D ⊆ TauCeti.jordanInside (invMap a '' C m) := by
  have ha_not_cl : a ∉ closure D := by
    rw [closure_eq_filledHull_sdiff_iUnion_jordanInside hC hfr hD_eq]
    exact fun hmem ↦ hmem.2 (mem_iUnion.mpr ⟨⟨m, hm⟩, ha⟩)
  have hdiff_cl : DifferentiableOn ℂ (invMap a) (closure D) :=
    (differentiableOn_invMap a).mono fun _ hz hza ↦ ha_not_cl (hza ▸ hz)
  have hdiff_D : DifferentiableOn ℂ (invMap a) D := hdiff_cl.mono subset_closure
  have hinj_cl : InjOn (invMap a) (closure D) := (invMap_injective a).injOn
  have hinj_D : InjOn (invMap a) D := hinj_cl.mono subset_closure
  have hbij_cl : BijOn (invMap a) (closure D) (closure (invMap a '' D)) :=
    TauCeti.bijOn_closure_closure_image hD.isBounded hdiff_cl.continuousOn (fun _ _ ↦ rfl) hinj_cl
  have hfun : (fun z : ℂ ↦ (z - a)⁻¹) = invMap a := (funext (invMap_apply a)).symm
  have hfr_inv : frontier (invMap a '' D) = ⋃ i, invMap a '' C i := by
    rw [← TauCeti.image_frontier_eq_frontier_image hD.isOpen hD.isBounded hdiff_D hinj_D
      hdiff_cl.continuousOn (fun _ _ ↦ rfl), hfr, image_iUnion]
  have hCinv : ∀ i, TauCeti.IsJordanCurve (invMap a '' C i) := fun i ↦ by
    have hCi_cl : C i ⊆ closure D := (subset_iUnion C i).trans (hfr ▸ frontier_subset_closure)
    exact (hC i).image (hdiff_cl.continuousOn.mono hCi_cl) (hinj_cl.mono hCi_cl)
  have hdisj_inv : Pairwise (fun i j ↦ Disjoint (invMap a '' C i) (invMap a '' C j)) :=
    fun _ _ hij ↦ disjoint_image_of_injective (invMap_injective a) (hdisj hij)
  have hL_inv : IsLConnectedJordanDomain l (invMap a '' D) :=
    ⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn hD.isOpen hdiff_D hinj_D,
      hD.isConnected.image (invMap a) hdiff_D.continuousOn,
      hfun ▸ TauCeti.isBounded_image_inv_sub ha_not_cl,
      fun i ↦ invMap a '' C i, hCinv, hdisj_inv, hfr_inv⟩
  have ha_sdiff : a ∈ TauCeti.filledHull (C m) \ C m := TauCeti.jordanInside_def (C m) ▸ ha
  have hUm_JD : TauCeti.IsJordanDomain (insert 0 (invMap a '' (TauCeti.filledHull (C m))ᶜ)) :=
    hfun ▸ (hC m).isJordanDomain_insert_zero_image_inv_sub_compl_filledHull ha_sdiff
  have hUm_fr : frontier (insert 0 (invMap a '' (TauCeti.filledHull (C m))ᶜ)) = invMap a '' C m :=
    hfun ▸ (hC m).frontier_insert_zero_image_inv_sub_compl_filledHull ha_sdiff
  have hInside_Cm : TauCeti.jordanInside (invMap a '' C m) =
      insert 0 (invMap a '' (TauCeti.filledHull (C m))ᶜ) := hUm_fr ▸ hUm_JD.jordanInside_frontier
  have hDinv_sub_in : invMap a '' D ⊆ TauCeti.jordanInside (invMap a '' C m) :=
    hInside_Cm ▸ (image_mono (hD_eq ▸ fun _ hz hzm ↦ hz.2 (mem_iUnion.mpr ⟨⟨m, hm⟩, hzm⟩))).trans
      (subset_insert 0 _)
  obtain ⟨m₀, ⟨henc_m₀, -, -⟩, -⟩ := hL_inv.exists_unique_outer_curve hCinv hdisj_inv hfr_inv
  have hm_eq_m₀ : m = m₀ := by_contra fun hne ↦ by
    have hsub_self := ((subset_iUnion (fun i ↦ invMap a '' C i) m₀).trans
      (hfr_inv ▸ frontier_subset_closure)).trans (((closure_mono hDinv_sub_in).trans
        (le_of_eq (hCinv m).closure_jordanInside)).trans
          ((henc_m₀ m hne).filledHull_subset_jordanInside (hCinv m) (hCinv m₀)))
    obtain ⟨w, hw⟩ := (hCinv m₀).nonempty
    exact (TauCeti.mem_jordanInside_iff.mp (hsub_self hw)).2 hw
  exact ⟨ha_not_cl, hdiff_cl, hinj_D.bijOn_image, hbij_cl, hL_inv, hCinv, hdisj_inv, hfr_inv,
    hm_eq_m₀ ▸ henc_m₀, hDinv_sub_in⟩

/-! ### 3. $l$-Connected Domains in $\mathbb{H}$ and Boundary Localization Homeomorphism -/

/-- A subset $H \subseteq \mathbb{C}$ is an **$l$-connected domain in $\mathbb{H}$ with outer
boundary $\mathbb{R}$** if $l \ge 1$, $H$ is open and connected, and
$H = \mathbb{H} \setminus \bigcup_{q = 1}^{l - 1} \widehat{\Gamma_q}$ for $l - 1$ Jordan curves
$\Gamma_q$ with pairwise disjoint filled hulls in $\mathbb{H}$. -/
def IsUpperHalfPlaneLConnectedDomain (l : ℕ) (H : Set ℂ) : Prop :=
  1 ≤ l ∧ IsOpen H ∧ IsConnected H ∧ H ⊆ UpperHalfPlane.upperHalfPlaneSet ∧
    ∃ Γ : Fin (l - 1) → Set ℂ, (∀ q, TauCeti.IsJordanCurve (Γ q)) ∧
      (∀ q, TauCeti.filledHull (Γ q) ⊆ UpperHalfPlane.upperHalfPlaneSet) ∧
      Pairwise (fun q₁ q₂ ↦ Disjoint (TauCeti.filledHull (Γ q₁)) (TauCeti.filledHull (Γ q₂))) ∧
      H = UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q)

/-- Explicit unfolding of `IsUpperHalfPlaneLConnectedDomain`. -/
theorem isUpperHalfPlaneLConnectedDomain_def (l : ℕ) (H : Set ℂ) :
    IsUpperHalfPlaneLConnectedDomain l H ↔
      1 ≤ l ∧ IsOpen H ∧ IsConnected H ∧ H ⊆ UpperHalfPlane.upperHalfPlaneSet ∧
        ∃ Γ : Fin (l - 1) → Set ℂ, (∀ q, TauCeti.IsJordanCurve (Γ q)) ∧
          (∀ q, TauCeti.filledHull (Γ q) ⊆ UpperHalfPlane.upperHalfPlaneSet) ∧
          Pairwise (fun q₁ q₂ ↦
            Disjoint (TauCeti.filledHull (Γ q₁)) (TauCeti.filledHull (Γ q₂))) ∧
          H = UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q) := by rfl

/-- Characterization of `IsUpperHalfPlaneLConnectedDomain`. -/
@[simp, grind =]
theorem isUpperHalfPlaneLConnectedDomain_iff {l : ℕ} {H : Set ℂ} :
    IsUpperHalfPlaneLConnectedDomain l H ↔
      1 ≤ l ∧ IsOpen H ∧ IsConnected H ∧ H ⊆ UpperHalfPlane.upperHalfPlaneSet ∧
        ∃ Γ : Fin (l - 1) → Set ℂ, (∀ q, TauCeti.IsJordanCurve (Γ q)) ∧
          (∀ q, TauCeti.filledHull (Γ q) ⊆ UpperHalfPlane.upperHalfPlaneSet) ∧
          Pairwise (fun q₁ q₂ ↦
            Disjoint (TauCeti.filledHull (Γ q₁)) (TauCeti.filledHull (Γ q₂))) ∧
          H = UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q) := by rfl

/-- Connectivity lower bound $1 \le l$ for `IsUpperHalfPlaneLConnectedDomain`. -/
theorem IsUpperHalfPlaneLConnectedDomain.one_le {l : ℕ} {H : Set ℂ}
    (h : IsUpperHalfPlaneLConnectedDomain l H) : 1 ≤ l := h.1

/-- An upper half-plane $l$-connected domain is open. -/
theorem IsUpperHalfPlaneLConnectedDomain.isOpen {l : ℕ} {H : Set ℂ}
    (h : IsUpperHalfPlaneLConnectedDomain l H) : IsOpen H := h.2.1

/-- An upper half-plane $l$-connected domain is connected. -/
theorem IsUpperHalfPlaneLConnectedDomain.isConnected {l : ℕ} {H : Set ℂ}
    (h : IsUpperHalfPlaneLConnectedDomain l H) : IsConnected H := h.2.2.1

/-- An upper half-plane $l$-connected domain is contained in $\mathbb{H}$. -/
theorem IsUpperHalfPlaneLConnectedDomain.subset_upperHalfPlaneSet {l : ℕ} {H : Set ℂ}
    (h : IsUpperHalfPlaneLConnectedDomain l H) : H ⊆ UpperHalfPlane.upperHalfPlaneSet := h.2.2.2.1

/-- An upper half-plane $l$-connected domain is nonempty. -/
theorem IsUpperHalfPlaneLConnectedDomain.nonempty {l : ℕ} {H : Set ℂ}
    (h : IsUpperHalfPlaneLConnectedDomain l H) : H.Nonempty := h.isConnected.nonempty

/-- The open upper half-plane $\mathbb{H}$ itself is a $1$-connected upper half-plane domain. -/
theorem isUpperHalfPlaneLConnectedDomain_upperHalfPlaneSet :
    IsUpperHalfPlaneLConnectedDomain 1 UpperHalfPlane.upperHalfPlaneSet :=
  ⟨le_rfl, UpperHalfPlane.isOpen_upperHalfPlaneSet,
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩, subset_rfl,
    Fin.elim0, fun q ↦ Fin.elim0 q, fun q ↦ Fin.elim0 q, fun q ↦ Fin.elim0 q, by simp⟩

/-- Closure of the open upper half-plane $\mathbb{H}$ in $\mathbb{C}$. -/
private lemma closure_upperHalfPlaneSet :
    closure UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | 0 ≤ z.im} := by
  refine Subset.antisymm (closure_minimal (fun _ hz ↦ mem_ofPred_eq.mpr (le_of_lt hz))
    (isClosed_le continuous_const Complex.continuous_im)) fun z hz ↦
      Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨z + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · have hz0 : 0 ≤ z.im := mem_ofPred_eq.mp hz
    simp only [mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith
  · rw [dist_comm, dist_self_add_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith

/-- Closure of $\mathbb{H} \setminus \bigcup_q \widehat{\Gamma_q}$ in $\mathbb{C}$. -/
theorem closure_upperHalfPlane_sdiff_iUnion_filledHull {ι : Type*} [Finite ι]
    {Γ : ι → Set ℂ} (hΓ : ∀ q, TauCeti.IsJordanCurve (Γ q))
    (hΓ_sub : ∀ q, TauCeti.filledHull (Γ q) ⊆ UpperHalfPlane.upperHalfPlaneSet)
    (hΓ_disj : Pairwise (fun q₁ q₂ ↦
      Disjoint (TauCeti.filledHull (Γ q₁)) (TauCeti.filledHull (Γ q₂)))) :
    closure (UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q)) =
      {z : ℂ | 0 ≤ z.im} \ ⋃ q, TauCeti.jordanInside (Γ q) := by
  classical
  set H : Set ℂ := UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q)
  refine Subset.antisymm (subset_sdiff.mpr ⟨(closure_mono sdiff_subset).trans
      (le_of_eq closure_upperHalfPlaneSet), disjoint_iUnion_right.mpr fun q ↦
        (disjoint_sdiff_self_left.mono_right ((TauCeti.jordanInside_subset_filledHull (Γ q)).trans
          (subset_iUnion (fun q' ↦ TauCeti.filledHull (Γ q')) q))).closure_left
            (hΓ q).isOpen_jordanInside⟩) fun z ⟨hz_nonneg, hznI⟩ ↦ ?_
  rcases eq_or_lt_of_le (mem_ofPred_eq.mp hz_nonneg) with hzim0 | hz_pos
  · set L : Set ℂ := ⋃ q, TauCeti.filledHull (Γ q)
    have hLc_open : IsOpen Lᶜ :=
      (isClosed_iUnion_of_finite fun q ↦ (hΓ q).isClosed.isClosed_filledHull).isOpen_compl
    have hz_Lc : z ∈ Lᶜ := by
      simp only [L, mem_compl_iff, mem_iUnion, not_exists]
      intro q hzq; have hpos : 0 < z.im := hΓ_sub q hzq; linarith
    have hmem := hLc_open.inter_closure ⟨hz_Lc, closure_upperHalfPlaneSet.symm ▸ hz_nonneg⟩
    rwa [show Lᶜ ∩ UpperHalfPlane.upperHalfPlaneSet = H by ext w; simp [H, L, and_comm]] at hmem
  · by_cases hzL : z ∈ ⋃ q, TauCeti.filledHull (Γ q)
    · obtain ⟨q, hzq⟩ := mem_iUnion.mp hzL
      simp only [mem_iUnion, not_exists] at hznI
      have hzΓq : z ∈ Γ q :=
        by_contra fun hznΓ ↦ hznI q (TauCeti.mem_jordanInside_iff.mpr ⟨hzq, hznΓ⟩)
      set W : Set ℂ := UpperHalfPlane.upperHalfPlaneSet \
        ⋃ (q' : {q' : ι // q' ≠ q}), TauCeti.filledHull (Γ q'.1)
      have hWo : IsOpen W := UpperHalfPlane.isOpen_upperHalfPlaneSet.sdiff
        (isClosed_iUnion_of_finite fun q' : {q' : ι // q' ≠ q} ↦
          (hΓ q'.1).isClosed.isClosed_filledHull)
      have hzW : z ∈ W := ⟨hz_pos, by
        simp only [mem_iUnion, not_exists]
        exact fun ⟨q', hq'⟩ hzq' ↦ disjoint_left.mp (hΓ_disj (Ne.symm hq')) hzq hzq'⟩
      have hmem := hWo.inter_closure
        ⟨hzW, frontier_subset_closure ((hΓ q).frontier_jordanOutside.symm ▸ hzΓq)⟩
      have heq : W ∩ TauCeti.jordanOutside (Γ q) = H := by
        ext w; simp only [W, H, Set.mem_inter_iff, Set.mem_sdiff, mem_iUnion, not_exists,
          TauCeti.mem_jordanOutside_iff]
        exact ⟨fun ⟨⟨hwH, hw_ne⟩, hw_q⟩ ↦ ⟨hwH, fun q' hwq' ↦
            if hqq' : q' = q then hw_q (hqq' ▸ hwq') else hw_ne ⟨q', hqq'⟩ hwq'⟩,
          fun ⟨hwH, hw_all⟩ ↦ ⟨⟨hwH, fun q' ↦ hw_all q'.1⟩, hw_all q⟩⟩
      rwa [heq] at hmem
    · exact subset_closure ⟨hz_pos, hzL⟩

/-- Frontier of $\mathbb{H} \setminus \bigcup_q \widehat{\Gamma_q}$ in $\mathbb{C}$. -/
theorem frontier_upperHalfPlane_sdiff_iUnion_filledHull {ι : Type*} [Finite ι]
    {Γ : ι → Set ℂ} (hΓ : ∀ q, TauCeti.IsJordanCurve (Γ q))
    (hΓ_sub : ∀ q, TauCeti.filledHull (Γ q) ⊆ UpperHalfPlane.upperHalfPlaneSet)
    (hΓ_disj : Pairwise (fun q₁ q₂ ↦
      Disjoint (TauCeti.filledHull (Γ q₁)) (TauCeti.filledHull (Γ q₂)))) :
    frontier (UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q)) =
      {z : ℂ | z.im = 0} ∪ ⋃ q, Γ q := by
  have hHo : IsOpen (UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q)) :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.sdiff
      (isClosed_iUnion_of_finite fun q ↦ (hΓ q).isClosed.isClosed_filledHull)
  rw [hHo.frontier_eq, closure_upperHalfPlane_sdiff_iUnion_filledHull hΓ hΓ_sub hΓ_disj]
  ext z; constructor
  · rintro ⟨⟨hz_nonneg, hznI⟩, hznH⟩
    rcases eq_or_lt_of_le (mem_ofPred_eq.mp hz_nonneg) with hzim0 | hz_pos
    · exact Or.inl (mem_ofPred_eq.mpr hzim0.symm)
    · obtain ⟨q, hzq⟩ := mem_iUnion.mp (by_contra fun hznL ↦ hznH ⟨hz_pos, hznL⟩)
      simp only [mem_iUnion, not_exists] at hznI
      exact Or.inr (mem_iUnion.mpr ⟨q, by_contra fun hznΓ ↦
        hznI q (TauCeti.mem_jordanInside_iff.mpr ⟨hzq, hznΓ⟩)⟩)
  · rintro (hzim0 | hzΓ)
    · have hz0 : z.im = 0 := mem_ofPred_eq.mp hzim0
      refine ⟨⟨mem_ofPred_eq.mpr hz0.symm.le, ?_⟩,
        fun hzH ↦ by have := hzH.1; dsimp at this; linarith⟩
      simp only [mem_iUnion, not_exists]; intro q hzq
      have hpos : 0 < z.im := hΓ_sub q (TauCeti.jordanInside_subset_filledHull (Γ q) hzq); linarith
    · obtain ⟨q, hzq⟩ := mem_iUnion.mp hzΓ
      have hzq_F : z ∈ TauCeti.filledHull (Γ q) := TauCeti.subset_filledHull hzq
      refine ⟨⟨mem_ofPred_eq.mpr (hΓ_sub q hzq_F).le, ?_⟩,
        fun hzH ↦ hzH.2 (mem_iUnion.mpr ⟨q, hzq_F⟩)⟩
      simp only [mem_iUnion, not_exists]; intro q' hzq'; by_cases hqq' : q' = q
      · subst hqq'; exact (TauCeti.mem_jordanInside_iff.mp hzq').2 hzq
      · exact disjoint_left.mp (hΓ_disj (Ne.symm hqq')) hzq_F
          (TauCeti.jordanInside_subset_filledHull (Γ q') hzq')

/-- For every upper half-plane $l$-connected domain $H$, $B(0, r) \cap H = B(0, r) \cap \mathbb{H}$
for some $r > 0$. -/
theorem IsUpperHalfPlaneLConnectedDomain.exists_ball_inter_eq_upperHalfPlane {l : ℕ} {H : Set ℂ}
    (hH : IsUpperHalfPlaneLConnectedDomain l H) :
    ∃ r > 0, ball (0 : ℂ) r ∩ H = ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet := by
  obtain ⟨-, -, -, -, Γ, hΓ, hΓ_sub, -, hH_eq⟩ := hH
  set L : Set ℂ := ⋃ q, TauCeti.filledHull (Γ q)
  have hLc_open : IsOpen Lᶜ :=
    (isClosed_iUnion_of_finite fun q ↦ (hΓ q).isClosed.isClosed_filledHull).isOpen_compl
  have h0_Lc : (0 : ℂ) ∈ Lᶜ := by
    simp only [L, mem_compl_iff, mem_iUnion, not_exists]
    intro q h0q; have hpos : 0 < (0 : ℂ).im := hΓ_sub q h0q; simp at hpos
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hLc_open 0 h0_Lc
  refine ⟨r, hr, ?_⟩; rw [hH_eq]; ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff]
  exact ⟨fun ⟨hzb, hzH, _⟩ ↦ ⟨hzb, hzH⟩, fun ⟨hzb, hzH⟩ ↦ ⟨hzb, hzH, hball hzb⟩⟩

/-- Compactified closure $\overline{H} \cup \{\infty\} \subseteq \widehat{\mathbb{C}}$ in
`OnePoint ℂ`. -/
noncomputable def upperHalfClosureInfty (H : Set ℂ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' closure H ∪ {(∞ : OnePoint ℂ)}

/-- Explicit unfolding of `upperHalfClosureInfty`. -/
theorem upperHalfClosureInfty_def (H : Set ℂ) :
    upperHalfClosureInfty H = ((↑) : ℂ → OnePoint ℂ) '' closure H ∪ {(∞ : OnePoint ℂ)} := by rfl

/-- Membership characterization for `upperHalfClosureInfty`. -/
@[simp, grind =]
theorem mem_upperHalfClosureInfty_iff {H : Set ℂ} {x : OnePoint ℂ} :
    x ∈ upperHalfClosureInfty H ↔
      x ∈ ((↑) : ℂ → OnePoint ℂ) '' closure H ∨ x = (∞ : OnePoint ℂ) := by
  simp only [upperHalfClosureInfty, mem_union, mem_singleton_iff]

/-- `upperHalfClosureInfty H` is closed in `OnePoint ℂ`. -/
theorem isClosed_upperHalfClosureInfty (H : Set ℂ) : IsClosed (upperHalfClosureInfty H) := by
  rw [OnePoint.isClosed_iff_of_mem (Or.inr rfl)]
  exact (by ext z; simp [upperHalfClosureInfty] :
    ((↑) : ℂ → OnePoint ℂ) ⁻¹' upperHalfClosureInfty H = closure H) ▸ isClosed_closure

/-- `upperHalfClosureInfty H` is compact. -/
theorem isCompact_upperHalfClosureInfty (H : Set ℂ) : IsCompact (upperHalfClosureInfty H) :=
  (isClosed_upperHalfClosureInfty H).isCompact

/-- Canonical equivalence $\mathrm{Fin}(l - 1) \simeq \{j : \mathrm{Fin}\, l \mid j \ne i_0\}$
when $1 \le l$. -/
private noncomputable def finPredEquivSubtypeNe {l : ℕ} (hl : 1 ≤ l) (i₀ : Fin l) :
    Fin (l - 1) ≃ {j : Fin l // j ≠ i₀} := by
  let eL : Fin l ≃ Fin ((l - 1) + 1) := finCongr (Nat.sub_add_cancel hl).symm
  let j₀ : Fin ((l - 1) + 1) := eL i₀
  refine Equiv.ofBijective
    (fun q ↦ ⟨eL.symm (j₀.succAbove q), fun heq ↦ ?_⟩) ⟨fun q₁ q₂ h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · have h' := congrArg eL heq; simp [j₀] at h'
  · have h' := congrArg (fun x : {j : Fin l // j ≠ i₀} ↦ eL x.1) h
    simp only [Equiv.apply_symm_apply] at h'; exact Fin.succAbove_right_injective h'
  · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (fun h : eL j = j₀ ↦ hj (eL.injective h))
    exact ⟨q, Subtype.ext (by simp [hq])⟩

/-- Outer-curve case of the boundary localization homeomorphism when $p \in C_{i_0}$. -/
private lemma exists_localizationHomeomorphism_of_mem_outer {l : ℕ} {D : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {C : Fin l → Set ℂ} {i₀ : Fin l}
    (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (henc : ∀ j, j ≠ i₀ → TauCeti.JordanStrictlyEncloses (C j) (C i₀))
    (hdisj_holes : ∀ j k, j ≠ i₀ → k ≠ i₀ → j ≠ k →
      Disjoint (TauCeti.filledHull (C j)) (TauCeti.filledHull (C k)))
    (hfr : frontier D = ⋃ i, C i)
    (hD_eq : D = TauCeti.jordanInside (C i₀) \
      ⋃ (j : {j : Fin l // j ≠ i₀}), TauCeti.filledHull (C j.1)) {p : ℂ} (hp₀ : p ∈ C i₀) :
    ∃ (H : Set ℂ) (f : ℂ → ℂ) (F : closure D ≃ₜ upperHalfClosureInfty H) (pInf : ℂ)
      (hpInf : pInf ∈ frontier D \ {p}),
      IsUpperHalfPlaneLConnectedDomain l H ∧ DifferentiableOn ℂ f D ∧ BijOn f D H ∧ f p = 0 ∧
      F ⟨p, frontier_subset_closure (hfr ▸ mem_iUnion.mpr ⟨i₀, hp₀⟩)⟩ = ((0 : ℂ) : OnePoint ℂ) ∧
      F ⟨pInf, frontier_subset_closure hpInf.1⟩ = (∞ : OnePoint ℂ) ∧
      ∀ z (hz : z ∈ closure D), z ≠ pInf → F ⟨z, hz⟩ = (f z : OnePoint ℂ) := by
  set D' : Set ℂ := TauCeti.jordanInside (C i₀)
  have hD' : TauCeti.IsJordanDomain D' := (hC i₀).isJordanDomain_jordanInside
  have hD'_fr : frontier D' = C i₀ := (hC i₀).frontier_jordanInside
  have hD'_cl : closure D' = TauCeti.filledHull (C i₀) := (hC i₀).closure_jordanInside
  have hDD' : D ⊆ D' := hD_eq ▸ sdiff_subset
  have hp_frD : p ∈ frontier D := hfr ▸ mem_iUnion.mpr ⟨i₀, hp₀⟩
  obtain ⟨pInf, hpInf_Ci₀, hpInf_ne⟩ : ∃ pInf ∈ C i₀, pInf ≠ p := by_contra fun hall ↦ by
    push Not at hall
    exact (hC i₀).not_subsingleton fun x hx y hy ↦ (hall x hx).trans (hall y hy).symm
  have hpInf_frD : pInf ∈ frontier D \ {p} := ⟨hfr ▸ mem_iUnion.mpr ⟨i₀, hpInf_Ci₀⟩, hpInf_ne⟩
  have hpInf_frD' : pInf ∈ frontier D' := hD'_fr.symm ▸ hpInf_Ci₀
  obtain ⟨g₀, hg₀_cont, hg₀_diff, hg₀_H, hg₀_cl, hg₀_R, hg₀_lim⟩ :=
    TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier
      hD'.isOpen hD'.isConnected hD'.isBounded hD'.isJordanCurve_frontier hpInf_frD'
  obtain ⟨x₀, hx₀_im, hg₀_x₀⟩ := hg₀_R.surjOn ⟨hD'_fr.symm ▸ hp₀, hpInf_ne.symm⟩
  have hx₀_zero : x₀.im = 0 := mem_ofPred_eq.mp hx₀_im
  set H_cl : Set ℂ := {w : ℂ | 0 ≤ w.im}
  let g : ℂ → ℂ := fun w ↦ g₀ (w + x₀)
  have hg0 : g 0 = p := by simp [g, hg₀_x₀]
  have hshift_H : BijOn (· + x₀) UpperHalfPlane.upperHalfPlaneSet
      UpperHalfPlane.upperHalfPlaneSet := ⟨fun w hw ↦ by simpa [Complex.add_im, hx₀_zero] using hw,
    (add_left_injective x₀).injOn, fun w hw ↦
      ⟨w - x₀, by simpa [Complex.sub_im, hx₀_zero] using hw, sub_add_cancel w x₀⟩⟩
  have hshift_cl : BijOn (· + x₀) H_cl H_cl :=
    ⟨fun w hw ↦ by simpa [H_cl, Complex.add_im, hx₀_zero] using hw, (add_left_injective x₀).injOn,
      fun w hw ↦ ⟨w - x₀, by simpa [H_cl, Complex.sub_im, hx₀_zero] using hw, sub_add_cancel w x₀⟩⟩
  have hg_cont : ContinuousOn g H_cl :=
    hg₀_cont.comp (continuous_id.add continuous_const).continuousOn hshift_cl.mapsTo
  have hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet :=
    hg₀_diff.comp (differentiable_id.add (differentiable_const x₀)).differentiableOn hshift_H.mapsTo
  have hg_H : BijOn g UpperHalfPlane.upperHalfPlaneSet D' := hg₀_H.comp hshift_H
  have hg_cl : BijOn g H_cl (closure D' \ {pInf}) := hg₀_cl.comp hshift_cl
  have hg_lim : Tendsto g (cobounded ℂ ⊓ 𝓟 H_cl) (𝓝 pInf) :=
    hg₀_lim.comp (tendsto_inf.mpr ⟨(tendsto_add_const_cobounded x₀).mono_left inf_le_left,
      tendsto_principal.mpr (eventually_inf_principal.mpr
        (Eventually.of_forall fun _ hw ↦ hshift_cl.mapsTo hw))⟩)
  set S_inf : Set (OnePoint ℂ) := upperHalfClosureInfty UpperHalfPlane.upperHalfPlaneSet
    with hS_inf_def
  have hS_inf_eq : S_inf = ((↑) : ℂ → OnePoint ℂ) '' H_cl ∪ {(∞ : OnePoint ℂ)} := by
    rw [hS_inf_def, upperHalfClosureInfty_def, closure_upperHalfPlaneSet]
  let G₀ : OnePoint ℂ → ℂ := fun y ↦ OnePoint.elim y pInf g
  have hG₀_bij : BijOn G₀ S_inf (closure D') := by
    refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hS_inf_eq ▸ hy with ⟨w, hw, rfl⟩ | rfl
      exacts [(hg_cl.mapsTo hw).1, frontier_subset_closure hpInf_frD']
    · rcases hS_inf_eq ▸ hy₁ with ⟨w₁, hw₁, rfl⟩ | rfl <;>
        rcases hS_inf_eq ▸ hy₂ with ⟨w₂, hw₂, rfl⟩ | rfl
      exacts [congrArg ((↑) : ℂ → OnePoint ℂ) (hg_cl.injOn hw₁ hw₂ heq),
        ((hg_cl.mapsTo hw₁).2 heq).elim, ((hg_cl.mapsTo hw₂).2 heq.symm).elim, rfl]
    · by_cases hzp : z = pInf
      · exact hzp ▸ ⟨∞, hS_inf_eq ▸ Or.inr rfl, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hg_cl.surjOn ⟨hz, hzp⟩
        exact ⟨w, hS_inf_eq ▸ Or.inl ⟨w, hw, rfl⟩, rfl⟩
  have hG₀_cont : ContinuousOn G₀ S_inf := by
    intro y hy; rcases hS_inf_eq ▸ hy with ⟨w, hw, rfl⟩ | rfl
    · rw [ContinuousWithinAt, OnePoint.nhdsWithin_coe]
      have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' S_inf = H_cl := by rw [hS_inf_eq]; ext u; simp
      rw [hpre, Filter.tendsto_map'_iff]; exact hg_cont w hw
    · rw [ContinuousWithinAt]; intro V hV; rw [Filter.mem_map]
      obtain ⟨R, hR⟩ := (Bornology.isBounded_compl_iff.mpr (Bornology.isCobounded_def.mpr
        (Filter.mem_inf_principal.mp (hg_lim hV)))).subset_closedBall 0
      have hU_nhds : ((↑) : ℂ → OnePoint ℂ) '' (closedBall (0 : ℂ) R)ᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint ℂ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩
      filter_upwards [nhdsWithin_le_nhds hU_nhds, self_mem_nhdsWithin] with q hqU hqS
      rcases hS_inf_eq ▸ hqS with ⟨w, hw_cl, rfl⟩ | rfl
      · rcases hqU with ⟨u, huK, huw⟩ | hq_inf
        · have hwu : u = w := OnePoint.coe_injective huw; subst hwu
          exact not_not.mp (fun hn : u ∈ {x : ℂ | x ∈ H_cl → g x ∈ V}ᶜ ↦ huK (hR hn)) hw_cl
        · exact (OnePoint.coe_ne_infty w hq_inf).elim
      · change G₀ ∞ ∈ V; exact mem_of_mem_nhds hV
  have : CompactSpace S_inf := isCompact_iff_compactSpace.mp (isCompact_upperHalfClosureInfty _)
  let Φ' : S_inf ≃ₜ closure D' := Continuous.homeoOfEquivCompactToT2 (f := hG₀_bij.equiv G₀)
    (hG₀_cont.mapsToRestrict hG₀_bij.mapsTo)
  let f : ℂ → ℂ := Function.invFunOn g H_cl
  have hf_left : ∀ w ∈ H_cl, f (g w) = w := fun _ hw ↦ hg_cl.injOn.leftInvOn_invFunOn hw
  have hf_bij_cl : BijOn f (closure D' \ {pInf}) H_cl :=
    ⟨fun _ hz ↦ Function.invFunOn_mem (hg_cl.surjOn hz),
      fun z₁ hz₁ z₂ hz₂ heq ↦ (Function.invFunOn_eq (hg_cl.surjOn hz₁)).symm.trans
        ((congrArg g heq).trans (Function.invFunOn_eq (hg_cl.surjOn hz₂))),
      fun w hw ↦ ⟨g w, hg_cl.mapsTo hw, hf_left w hw⟩⟩
  have hfp : f p = 0 := hg0 ▸ hf_left 0 (by simp [H_cl])
  have hD'_sub_cl_ne : D' ⊆ closure D' \ {pInf} := fun z hz ↦
    ⟨subset_closure hz, fun hzp ↦ (hD'.isOpen.frontier_eq ▸ hpInf_frD').2 (hzp ▸ hz)⟩
  have hf_eq_invH : EqOn f (Function.invFunOn g UpperHalfPlane.upperHalfPlaneSet) D' := fun z hz ↦
    let ⟨w, hw, hwz⟩ := hg_H.surjOn hz; hwz ▸ (hf_left w (mem_ofPred_eq.mpr (le_of_lt hw))).trans
      (hg_H.injOn.leftInvOn_invFunOn hw).symm
  have hf_diff_D' : DifferentiableOn ℂ f D' :=
    hg_H.image_eq ▸ (DifferentiableOn.invFunOn hg_diff UpperHalfPlane.isOpen_upperHalfPlaneSet
      hg_H.injOn).congr (fun _ hz ↦ hf_eq_invH (hg_H.image_eq ▸ hz))
  have hf_bij_D' : BijOn f D' UpperHalfPlane.upperHalfPlaneSet :=
    ⟨fun z hz ↦ by
        obtain ⟨w, hw, rfl⟩ := hg_H.surjOn hz; rwa [hf_left w (mem_ofPred_eq.mpr (le_of_lt hw))],
      hf_bij_cl.injOn.mono hD'_sub_cl_ne,
      fun w hw ↦ ⟨g w, hg_H.mapsTo hw, hf_left w (mem_ofPred_eq.mpr (le_of_lt hw))⟩⟩
  have hΦ'_symm_coe : ∀ z (hz : z ∈ closure D'), z ≠ pInf →
      (Φ'.symm ⟨z, hz⟩ : OnePoint ℂ) = (f z : OnePoint ℂ) := fun z hz hzne ↦
    congrArg Subtype.val (Φ'.symm_apply_eq.mpr (Subtype.ext
      (Function.invFunOn_eq (hg_cl.surjOn ⟨hz, hzne⟩)) :
        Φ' ⟨(f z : OnePoint ℂ), hS_inf_eq ▸ Or.inl ⟨f z, hf_bij_cl.mapsTo ⟨hz, hzne⟩, rfl⟩⟩ =
          ⟨z, hz⟩).symm)
  have hΦ'_symm_inf : (Φ'.symm ⟨pInf, frontier_subset_closure hpInf_frD'⟩ : OnePoint ℂ) = ∞ :=
    congrArg Subtype.val (Φ'.symm_apply_eq.mpr
      (Subtype.ext (rfl : (Φ' ⟨∞, hS_inf_eq ▸ Or.inr rfl⟩ : ℂ) = pInf)).symm)
  have hCj_sub_D' : ∀ j : {j : Fin l // j ≠ i₀}, TauCeti.filledHull (C j.1) ⊆ D' :=
    fun j ↦ (henc j.1 j.2).filledHull_subset_jordanInside (hC j.1) (hC i₀)
  have hΓ_curve : ∀ j : {j : Fin l // j ≠ i₀}, TauCeti.IsJordanCurve (f '' C j.1) := fun j ↦
    (hC j.1).image (hf_diff_D'.continuousOn.mono (TauCeti.subset_filledHull.trans (hCj_sub_D' j)))
      (hf_bij_D'.injOn.mono (TauCeti.subset_filledHull.trans (hCj_sub_D' j)))
  have hΓ_inside : ∀ j : {j : Fin l // j ≠ i₀},
      f '' TauCeti.jordanInside (C j.1) = TauCeti.jordanInside (f '' C j.1) := by
    intro j; set I_j : Set ℂ := TauCeti.jordanInside (C j.1)
    have hIj_cl_D' : closure I_j ⊆ D' := (hC j.1).closure_jordanInside ▸ hCj_sub_D' j
    have hIj_D' : I_j ⊆ D' := subset_closure.trans hIj_cl_D'
    have hf_Ij_fr : frontier (f '' I_j) = f '' C j.1 := by
      rw [← TauCeti.image_frontier_eq_frontier_image (hC j.1).isOpen_jordanInside
        (hC j.1).isBounded_jordanInside (hf_diff_D'.mono hIj_D') (hf_bij_D'.injOn.mono hIj_D')
        (hf_diff_D'.continuousOn.mono hIj_cl_D') (fun _ _ ↦ rfl), (hC j.1).frontier_jordanInside]
    have hJD_j : TauCeti.IsJordanDomain (f '' I_j) :=
      ⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn (hC j.1).isOpen_jordanInside
        (hf_diff_D'.mono hIj_D') (hf_bij_D'.injOn.mono hIj_D'),
        (hC j.1).isConnected_jordanInside.image f (hf_diff_D'.continuousOn.mono hIj_D'),
        (((hC j.1).isCompact_filledHull.image_of_continuousOn
          (hf_diff_D'.continuousOn.mono (hCj_sub_D' j))).isBounded).subset
            (image_mono (TauCeti.jordanInside_subset_filledHull (C j.1))), hf_Ij_fr ▸ hΓ_curve j⟩
    exact (hf_Ij_fr ▸ hJD_j.jordanInside_frontier).symm
  have hΓ_filled : ∀ j : {j : Fin l // j ≠ i₀},
      f '' TauCeti.filledHull (C j.1) = TauCeti.filledHull (f '' C j.1) := fun j ↦ by
    rw [← TauCeti.jordanInside_union_self (C j.1), image_union, hΓ_inside j,
      TauCeti.jordanInside_union_self]
  set H : Set ℂ := f '' D
  have hf_diff_D : DifferentiableOn ℂ f D := hf_diff_D'.mono hDD'
  have hf_bij_D : BijOn f D H := (hf_bij_D'.injOn.mono hDD').bijOn_image
  let eHole : Fin (l - 1) ≃ {j : Fin l // j ≠ i₀} := finPredEquivSubtypeNe hD.one_le i₀
  let Γ : Fin (l - 1) → Set ℂ := fun q ↦ f '' C (eHole q).1
  have hΓ_isJC : ∀ q, TauCeti.IsJordanCurve (Γ q) := fun q ↦ hΓ_curve (eHole q)
  have hΓ_sub_uhp : ∀ q, TauCeti.filledHull (Γ q) ⊆ UpperHalfPlane.upperHalfPlaneSet := fun q ↦ by
    change TauCeti.filledHull (f '' C (eHole q).1) ⊆ UpperHalfPlane.upperHalfPlaneSet
    rw [← hΓ_filled (eHole q), ← hf_bij_D'.image_eq]; exact image_mono (hCj_sub_D' (eHole q))
  have hΓ_pairwise : Pairwise (fun q₁ q₂ ↦
      Disjoint (TauCeti.filledHull (Γ q₁)) (TauCeti.filledHull (Γ q₂))) := fun q₁ q₂ hne ↦ by
    change Disjoint (TauCeti.filledHull (f '' C (eHole q₁).1))
      (TauCeti.filledHull (f '' C (eHole q₂).1))
    rw [← hΓ_filled (eHole q₁), ← hΓ_filled (eHole q₂)]
    refine disjoint_left.mpr ?_; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hz12 := hf_bij_D'.injOn (hCj_sub_D' (eHole q₁) hz₁) (hCj_sub_D' (eHole q₂) hz₂) heq.symm
    subst hz12
    exact disjoint_left.mp (hdisj_holes (eHole q₁).1 (eHole q₂).1 (eHole q₁).2 (eHole q₂).2
      fun h ↦ hne (eHole.injective (Subtype.ext h))) hz₁ hz₂
  have hH_sdiff : H = UpperHalfPlane.upperHalfPlaneSet \ ⋃ q, TauCeti.filledHull (Γ q) := by
    ext w; constructor
    · rintro ⟨z, hzD, rfl⟩
      refine ⟨hf_bij_D'.mapsTo (hDD' hzD), ?_⟩; simp only [mem_iUnion, not_exists]; intro q hwq
      rw [show Γ q = f '' C (eHole q).1 from rfl, ← hΓ_filled (eHole q)] at hwq
      obtain ⟨z', hz', heq⟩ := hwq
      have hzz' : z = z' := hf_bij_D'.injOn (hDD' hzD) (hCj_sub_D' (eHole q) hz') heq.symm
      subst hzz'; rw [hD_eq] at hzD; exact hzD.2 (mem_iUnion.mpr ⟨eHole q, hz'⟩)
    · rintro ⟨hw_uhp, hwnL⟩; obtain ⟨z, hzD', rfl⟩ := hf_bij_D'.surjOn hw_uhp
      refine ⟨z, hD_eq ▸ ⟨hzD', ?_⟩, rfl⟩; simp only [mem_iUnion, not_exists]; intro j hzj
      obtain ⟨q, rfl⟩ := eHole.surjective j
      exact hwnL (mem_iUnion.mpr ⟨q, hΓ_filled (eHole q) ▸ ⟨z, hzj, rfl⟩⟩)
  have hH_uhp : IsUpperHalfPlaneLConnectedDomain l H := ⟨hD.one_le,
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hD.isOpen hf_diff_D hf_bij_D.injOn,
    hD.isConnected.image f hf_diff_D.continuousOn, hf_bij_D'.image_eq ▸ image_mono hDD',
    Γ, hΓ_isJC, hΓ_sub_uhp, hΓ_pairwise, hH_sdiff⟩
  have hclD_eq := closure_eq_filledHull_sdiff_iUnion_jordanInside hC hfr hD_eq
  have hclD_sub_clD' : closure D ⊆ closure D' := by rw [hclD_eq, hD'_cl]; exact sdiff_subset
  have hclH_eq : closure H = H_cl \ ⋃ q, TauCeti.jordanInside (Γ q) :=
    hH_sdiff ▸ closure_upperHalfPlane_sdiff_iUnion_filledHull hΓ_isJC hΓ_sub_uhp hΓ_pairwise
  let F₀ : closure D → OnePoint ℂ := fun x ↦ (Φ'.symm ⟨x.1, hclD_sub_clD' x.2⟩).1
  have hF₀_cont : Continuous F₀ := continuous_subtype_val.comp (Φ'.symm.continuous.comp
    (continuous_subtype_val.subtype_mk fun x ↦ hclD_sub_clD' x.2))
  have hF₀_inj : Injective F₀ := fun x₁ x₂ heq ↦ Subtype.ext
    (congrArg (Subtype.val : closure D' → ℂ) (Φ'.symm.injective (Subtype.ext heq)))
  have hF₀_maps : ∀ x : closure D, F₀ x ∈ upperHalfClosureInfty H := by
    intro ⟨z, hz⟩; by_cases hzp : z = pInf
    · subst hzp; change (Φ'.symm _ : OnePoint ℂ) ∈ _; rw [hΦ'_symm_inf]; exact Or.inr rfl
    · change (Φ'.symm _ : OnePoint ℂ) ∈ _; rw [hΦ'_symm_coe z (hclD_sub_clD' hz) hzp]
      refine Or.inl ⟨f z, hclH_eq ▸ ⟨hf_bij_cl.mapsTo ⟨hclD_sub_clD' hz, hzp⟩, ?_⟩, rfl⟩
      simp only [mem_iUnion, not_exists]; intro q hfz_Iq
      rw [show Γ q = f '' C (eHole q).1 from rfl, ← hΓ_inside (eHole q)] at hfz_Iq
      obtain ⟨z', hz', heq⟩ := hfz_Iq
      have hz'_D' := hCj_sub_D' (eHole q) (TauCeti.jordanInside_subset_filledHull _ hz')
      have hzz' : z = z' :=
        hf_bij_cl.injOn ⟨hclD_sub_clD' hz, hzp⟩ (hD'_sub_cl_ne hz'_D') heq.symm
      subst hzz'; rw [hclD_eq] at hz; exact hz.2 (mem_iUnion.mpr ⟨eHole q, hz'⟩)
  have hF₀_surj : ∀ y ∈ upperHalfClosureInfty H, ∃ x : closure D, F₀ x = y := by
    rintro _ (⟨w, hw_clH, rfl⟩ | rfl)
    · rw [hclH_eq] at hw_clH; obtain ⟨z, ⟨hz_clD', hzne⟩, hfz⟩ := hf_bij_cl.surjOn hw_clH.1
      have hz_clD : z ∈ closure D := by
        rw [hclD_eq, ← hD'_cl]; refine ⟨hz_clD', ?_⟩; simp only [mem_iUnion, not_exists]
        intro j hzj; obtain ⟨q, rfl⟩ := eHole.surjective j
        exact hw_clH.2 (mem_iUnion.mpr ⟨q, hΓ_inside (eHole q) ▸ hfz ▸ ⟨z, hzj, rfl⟩⟩)
      refine ⟨⟨z, hz_clD⟩, ?_⟩; change (Φ'.symm _ : OnePoint ℂ) = (w : OnePoint ℂ)
      rw [hΦ'_symm_coe z (hclD_sub_clD' hz_clD) hzne, hfz]
    · exact ⟨⟨pInf, frontier_subset_closure hpInf_frD.1⟩, hΦ'_symm_inf⟩
  let F_fun : closure D → upperHalfClosureInfty H := fun x ↦ ⟨F₀ x, hF₀_maps x⟩
  have hF_bij : Bijective F_fun :=
    ⟨fun x₁ x₂ h ↦ hF₀_inj (congrArg (Subtype.val : upperHalfClosureInfty H → OnePoint ℂ) h),
      fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hF₀_surj y hy; ⟨x, Subtype.ext hx⟩⟩
  have : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD.isBounded.isCompact_closure
  let F : closure D ≃ₜ upperHalfClosureInfty H := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F_fun hF_bij) (hF₀_cont.subtype_mk hF₀_maps)
  refine ⟨H, f, F, pInf, hpInf_frD, hH_uhp, hf_diff_D, hf_bij_D, hfp, ?_, hΦ'_symm_inf,
    fun z hz hzne ↦ hΦ'_symm_coe z (hclD_sub_clD' hz) hzne⟩
  change (Φ'.symm _ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
  rw [hΦ'_symm_coe p (hclD_sub_clD' (frontier_subset_closure hp_frD)) hpInf_ne.symm, hfp]

/-- **Boundary localization homeomorphism** for $l$-connected planar Jordan domains. -/
theorem exists_localizationHomeomorphism {l : ℕ} {D : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : p ∈ frontier D) :
    ∃ (H : Set ℂ) (f : ℂ → ℂ) (F : closure D ≃ₜ upperHalfClosureInfty H),
      IsUpperHalfPlaneLConnectedDomain l H ∧ DifferentiableOn ℂ f D ∧ BijOn f D H ∧ f p = 0 ∧
      F ⟨p, frontier_subset_closure hp⟩ = ((0 : ℂ) : OnePoint ℂ) ∧
      (∀ z (hz : z ∈ D), F ⟨z, subset_closure hz⟩ = (f z : OnePoint ℂ)) ∧
      (∃ pInf, ∃ hpInf : pInf ∈ frontier D \ {p},
        F ⟨pInf, frontier_subset_closure hpInf.1⟩ = (∞ : OnePoint ℂ) ∧
        ∀ z (hz : z ∈ closure D), z ≠ pInf → F ⟨z, hz⟩ = (f z : OnePoint ℂ)) := by
  obtain ⟨C, hC, hdisj, hfr⟩ := hD.2.2.2
  obtain ⟨i₀, ⟨henc, hdisj_holes, hD_eq⟩, -⟩ := hD.exists_unique_outer_curve hC hdisj hfr
  obtain ⟨m, hpm⟩ := mem_iUnion.mp (hfr ▸ hp); by_cases hm : m = i₀
  · subst hm
    obtain ⟨H, f, F, pInf, hpInf, hH, hf_diff, hf_bij, hfp, hFp, hFinf, hF_coe⟩ :=
      exists_localizationHomeomorphism_of_mem_outer hD hC henc hdisj_holes hfr hD_eq hpm
    exact ⟨H, f, F, hH, hf_diff, hf_bij, hfp, hFp, fun z hz ↦ hF_coe z (subset_closure hz)
      fun heq ↦ (hD.isOpen.frontier_eq ▸ hpInf.1).2 (heq ▸ hz), ⟨pInf, hpInf, hFinf, hF_coe⟩⟩
  · obtain ⟨a, ha⟩ := (hC m).jordanInside_nonempty
    obtain ⟨-, hinv_diff_cl, hinv_bij_D, hinv_bij_cl, hL_inv, hCinv, hdisj_inv,
      hfr_inv, henc_inv, -⟩ := isLConnectedJordanDomain_image_invMap hD hC hdisj hfr hD_eq hm ha
    obtain ⟨m₀, ⟨henc_m₀, hdisj_holes_inv, hDinv_eq⟩, -⟩ :=
      hL_inv.exists_unique_outer_curve hCinv hdisj_inv hfr_inv
    have hm_eq_m₀ : m = m₀ := by_contra fun hne ↦
      (henc_m₀ m hne).asymm (hCinv m) (hCinv m₀) (henc_inv m₀ (Ne.symm hne))
    subst hm_eq_m₀
    obtain ⟨H, f₁, F₁, qInf, hqInf, hH, hf₁_diff, hf₁_bij, hf₁p, -, hF₁inf, hF₁_coe⟩ :=
      exists_localizationHomeomorphism_of_mem_outer hL_inv hCinv henc_m₀ hdisj_holes_inv
        hfr_inv hDinv_eq ⟨p, hpm, rfl⟩
    let Φ_inv : closure D ≃ₜ closure (invMap a '' D) := TauCeti.closureHomeomorph hD.isBounded
      hinv_diff_cl.continuousOn (fun _ _ ↦ rfl) (invMap_injective a).injOn
    let f : ℂ → ℂ := f₁ ∘ invMap a
    let F : closure D ≃ₜ upperHalfClosureInfty H := Φ_inv.trans F₁
    have hfr_img_eq : invMap a '' frontier D = frontier (invMap a '' D) := by
      rw [hfr, hfr_inv, image_iUnion]
    obtain ⟨pInf, hpInf_fr, hpInf_eq⟩ : ∃ pInf ∈ frontier D, invMap a pInf = qInf :=
      hfr_img_eq.symm.subset hqInf.1
    have hpInf_ne : pInf ≠ p := fun heq ↦ hqInf.2 (hpInf_eq.symm.trans (congrArg (invMap a) heq))
    have hpInf : pInf ∈ frontier D \ {p} := ⟨hpInf_fr, hpInf_ne⟩
    have hΦ_eq : ∀ z (hz : z ∈ closure D),
        Φ_inv ⟨z, hz⟩ = ⟨invMap a z, hinv_bij_cl.mapsTo hz⟩ := fun z hz ↦
      Subtype.ext (TauCeti.coe_closureHomeomorph_apply hD.isBounded hinv_diff_cl.continuousOn
        (fun _ _ ↦ rfl) (invMap_injective a).injOn ⟨z, hz⟩)
    have hF_coe : ∀ z (hz : z ∈ closure D), z ≠ pInf → F ⟨z, hz⟩ = (f z : OnePoint ℂ) := by
      intro z hz hzne; change (F₁ (Φ_inv ⟨z, hz⟩) : OnePoint ℂ) = (f₁ (invMap a z) : OnePoint ℂ)
      rw [hΦ_eq z hz]
      exact hF₁_coe (invMap a z) (hinv_bij_cl.mapsTo hz)
        (hpInf_eq ▸ fun h ↦ hzne (invMap_injective a h))
    refine ⟨H, f, F, hH, hf₁_diff.comp (hinv_diff_cl.mono subset_closure) hinv_bij_D.mapsTo,
      hf₁_bij.comp hinv_bij_D, hf₁p, ?_, fun z hz ↦ hF_coe z (subset_closure hz)
        fun heq ↦ (hD.isOpen.frontier_eq ▸ hpInf_fr).2 (heq ▸ hz), ⟨pInf, hpInf, ?_, hF_coe⟩⟩
    · rw [hF_coe p (frontier_subset_closure hp) hpInf_ne.symm]
      change ((f₁ (invMap a p) : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ); rw [hf₁p]
    · have hΦ_inf : Φ_inv ⟨pInf, frontier_subset_closure hpInf.1⟩ =
          ⟨qInf, frontier_subset_closure hqInf.1⟩ := Subtype.ext
        ((TauCeti.coe_closureHomeomorph_apply hD.isBounded hinv_diff_cl.continuousOn
          (fun _ _ ↦ rfl) (invMap_injective a).injOn
            ⟨pInf, frontier_subset_closure hpInf.1⟩).trans hpInf_eq)
      change (F₁ (Φ_inv _) : OnePoint ℂ) = ∞; rw [hΦ_inf]; exact hF₁inf

/-! ### 4. Explicit Half-Disk Rational Biholomorphism and Local Simply Connected Neighborhoods -/

/-- Rational map $z \mapsto \left(\frac{r + z}{r - z}\right)^2$ carrying $B(0, r) \cap \mathbb{H}$
biholomorphically onto $\mathbb{H}$ ($r > 0$). -/
noncomputable def halfDiskToUpperHalfPlane (r : ℝ) (z : ℂ) : ℂ := ((r + z) / (r - z)) ^ 2

/-- Explicit unfolding of `halfDiskToUpperHalfPlane`. -/
theorem halfDiskToUpperHalfPlane_def (r : ℝ) (z : ℂ) :
    halfDiskToUpperHalfPlane r z = ((r + z) / (r - z)) ^ 2 := by rfl

/-- Pointwise evaluation of `halfDiskToUpperHalfPlane`. -/
@[simp, grind =]
theorem halfDiskToUpperHalfPlane_apply (r : ℝ) (z : ℂ) :
    halfDiskToUpperHalfPlane r z = ((r + z) / (r - z)) ^ 2 := by rfl

/-- $B(0, r) \cap \mathbb{H}$ is open. -/
theorem isOpen_ball_inter_upperHalfPlaneSet (r : ℝ) :
    IsOpen (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :=
  isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- For $r > 0$, $B(0, r) \cap \mathbb{H}$ is connected. -/
theorem isConnected_ball_inter_upperHalfPlaneSet {r : ℝ} (hr : 0 < r) :
    IsConnected (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) := by
  refine ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isConnected
    ⟨((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith
  · simp only [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith

/-- For $r > 0$, $B(0, r) \cap \mathbb{H}$ is simply connected. -/
theorem isSimplyConnected_ball_inter_upperHalfPlaneSet {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :=
  ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isSimplyConnected
    (isConnected_ball_inter_upperHalfPlaneSet hr).nonempty

/-- Local simply connected neighborhood at $p \in \partial D$ inside any open $W \ni p$. -/
theorem IsLConnectedJordanDomain.exists_isOpen_mem_isSimplyConnected_inter {l : ℕ} {D W : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : p ∈ frontier D)
    (hWo : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      IsConnected (U ∩ D) ∧ IsSimplyConnected (U ∩ D) := by
  classical
  obtain ⟨C, hC, hdisj, hfr⟩ := hD.2.2.2
  obtain ⟨i₀, ⟨henc, hdisj_holes, hD_eq⟩, -⟩ := hD.exists_unique_outer_curve hC hdisj hfr
  obtain ⟨m, hpm⟩ := mem_iUnion.mp (hfr ▸ hp); by_cases hm : m = i₀
  · subst hm
    set W' : Set ℂ := W ∩ (⋃ (j : {j : Fin l // j ≠ m}), TauCeti.filledHull (C j.1))ᶜ
    have hW'o : IsOpen W' := hWo.inter ((isClosed_iUnion_of_finite fun j : {j : Fin l // j ≠ m} ↦
      (hC j.1).isClosed.isClosed_filledHull).isOpen_compl)
    have hpW' : p ∈ W' := ⟨hpW, by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun ⟨j, hj⟩ hpFj ↦ (TauCeti.mem_jordanInside_iff.mp
        ((henc j hj).filledHull_subset_jordanInside (hC j) (hC m) hpFj)).2 hpm⟩
    obtain ⟨U, hUo, hpU, hUW', hU_conn, hU_sc, -, -⟩ :=
      exists_open_nhds_two_sides_of_isJordanCurve (hC m) hW'o hpm hpW'
    have hUD_eq : U ∩ D = U ∩ TauCeti.jordanInside (C m) := by
      rw [hD_eq]; ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hzU, hzI, _⟩ ↦ ⟨hzU, hzI⟩, fun ⟨hzU, hzI⟩ ↦ ⟨hzU, hzI, (hUW' hzU).2⟩⟩
    exact ⟨U, hUo, hpU, hUW'.trans inter_subset_left, hUD_eq ▸ hU_conn, hUD_eq ▸ hU_sc⟩
  · set W' : Set ℂ := W ∩ (TauCeti.jordanInside (C i₀) \
        ⋃ (k : {k : Fin l // k ≠ i₀ ∧ k ≠ m}), TauCeti.filledHull (C k.1))
    have hW'o : IsOpen W' := hWo.inter ((hC i₀).isOpen_jordanInside.sdiff
      (isClosed_iUnion_of_finite fun k : {k : Fin l // k ≠ i₀ ∧ k ≠ m} ↦
        (hC k.1).isClosed.isClosed_filledHull))
    have hpW' : p ∈ W' := ⟨hpW, TauCeti.jordanStrictlyEncloses_iff.mp (henc m hm) hpm, by
      simp only [mem_iUnion, not_exists]
      exact fun ⟨k, hk_i₀, hk_m⟩ hpFk ↦ disjoint_left.mp
        (hdisj_holes m k hm hk_i₀ hk_m.symm) (TauCeti.subset_filledHull hpm) hpFk⟩
    obtain ⟨U, hUo, hpU, hUW', -, -, hU_conn, hU_sc⟩ :=
      exists_open_nhds_two_sides_of_isJordanCurve (hC m) hW'o hpm hpW'
    have hUD_eq : U ∩ D = U ∩ TauCeti.jordanOutside (C m) := by
      rw [hD_eq]; ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_iUnion, not_exists,
        TauCeti.mem_jordanOutside_iff]
      exact ⟨fun ⟨hzU, _, hz_no⟩ ↦ ⟨hzU, hz_no ⟨m, hm⟩⟩, fun ⟨hzU, hz_nm⟩ ↦
        ⟨hzU, (hUW' hzU).2.1, fun ⟨j, hj⟩ hzj ↦ if hjm : j = m then hz_nm (hjm ▸ hzj)
          else (hUW' hzU).2.2 (mem_iUnion.mpr ⟨⟨j, hj, hjm⟩, hzj⟩)⟩⟩
    exact ⟨U, hUo, hpU, hUW'.trans inter_subset_left, hUD_eq ▸ hU_conn, hUD_eq ▸ hU_sc⟩

/-- Denominator $(r : \mathbb{C}) - z$ is nonzero on $B(0, r)$ for $r > 0$. -/
private lemma sub_ne_zero_of_mem_ball {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    (r : ℂ) - z ≠ 0 := fun heq ↦ lt_irrefl r (by
  rwa [(sub_eq_zero.mp heq).symm, mem_ball_zero_iff, Complex.norm_real,
    Real.norm_of_nonneg hr.le] at hz)

/-- Exact derivative `HasDerivAt` for `halfDiskToUpperHalfPlane r` away from $z = r$. -/
theorem hasDerivAt_halfDiskToUpperHalfPlane {r : ℝ} {z : ℂ} (hz : (r : ℂ) - z ≠ 0) :
    HasDerivAt (halfDiskToUpperHalfPlane r) (4 * r * (r + z) / (r - z) ^ 3) z := by
  have hquot : HasDerivAt (fun w : ℂ ↦ ((r : ℂ) + w) / ((r : ℂ) - w))
      ((1 * ((r : ℂ) - z) - ((r : ℂ) + z) * (-1)) / ((r : ℂ) - z) ^ 2) z :=
    ((hasDerivAt_id z).const_add (r : ℂ)).div ((hasDerivAt_id z).const_sub (r : ℂ)) hz
  refine ((hquot.pow 2).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (halfDiskToUpperHalfPlane_apply r w).symm)).congr_deriv ?_
  norm_num; field_simp [hz]; ring

/-- `halfDiskToUpperHalfPlane r` is holomorphic on $B(0, r) \cap \mathbb{H}$ ($r > 0$). -/
theorem differentiableOn_halfDiskToUpperHalfPlane {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (halfDiskToUpperHalfPlane r)
      (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :=
  fun _ hz ↦ (hasDerivAt_halfDiskToUpperHalfPlane (sub_ne_zero_of_mem_ball hr hz.1))
    |>.differentiableAt.differentiableWithinAt

/-- Complex derivative of `halfDiskToUpperHalfPlane r` on $B(0, r) \cap \mathbb{H}$. -/
theorem deriv_halfDiskToUpperHalfPlane {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (halfDiskToUpperHalfPlane r) z = 4 * r * (r + z) / (r - z) ^ 3 :=
  (hasDerivAt_halfDiskToUpperHalfPlane (sub_ne_zero_of_mem_ball hr hz.1)).deriv

/-- Real and imaginary parts of $u(z) = \frac{r + z}{r - z}$. -/
private lemma re_im_add_div_sub {r : ℝ} {z : ℂ} (hz : (r : ℂ) - z ≠ 0) :
    (((r : ℂ) + z) / ((r : ℂ) - z)).re = (r ^ 2 - ‖z‖ ^ 2) / ‖(r : ℂ) - z‖ ^ 2 ∧
      (((r : ℂ) + z) / ((r : ℂ) - z)).im = 2 * r * z.im / ‖(r : ℂ) - z‖ ^ 2 := by
  have hns_pos : 0 < Complex.normSq ((r : ℂ) - z) := Complex.normSq_pos.mpr hz
  have hns_eq : Complex.normSq ((r : ℂ) - z) = ‖(r : ℂ) - z‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hnorm_z : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  refine ⟨by rw [Complex.div_re, hns_eq, hnorm_z]; simp only [Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
             field_simp [hns_eq ▸ hns_pos.ne']; ring,
    by rw [Complex.div_im, hns_eq]; simp only [Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
       field_simp [hns_eq ▸ hns_pos.ne']; ring⟩

/-- Imaginary-part formula for `halfDiskToUpperHalfPlane r` on $B(0, r) \cap \mathbb{H}$. -/
theorem im_halfDiskToUpperHalfPlane {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :
    (halfDiskToUpperHalfPlane r z).im = 4 * r * (r ^ 2 - ‖z‖ ^ 2) * z.im / ‖(r : ℂ) - z‖ ^ 4 := by
  have hzne : (r : ℂ) - z ≠ 0 := sub_ne_zero_of_mem_ball hr hz.1
  obtain ⟨hre, him⟩ := re_im_add_div_sub hzne
  rw [halfDiskToUpperHalfPlane_apply, sq, Complex.mul_im, hre, him]
  field_simp [norm_ne_zero_iff.mpr hzne]; ring

/-- `halfDiskToUpperHalfPlane r` maps $B(0, r) \cap \mathbb{H}$ bijectively onto $\mathbb{H}$. -/
theorem bijOn_halfDiskToUpperHalfPlane {r : ℝ} (hr : 0 < r) :
    BijOn (halfDiskToUpperHalfPlane r) (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)
      UpperHalfPlane.upperHalfPlaneSet := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let u : ℂ → ℂ := fun z ↦ ((r : ℂ) + z) / ((r : ℂ) - z)
  let v : ℂ → ℂ := fun w ↦ (r : ℂ) * (w - 1) / (w + 1)
  have hu_bij : BijOn u (ball 0 r ∩ UpperHalfPlane.upperHalfPlaneSet)
      {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
    · have hzne : (r : ℂ) - z ≠ 0 := sub_ne_zero_of_mem_ball hr hz.1
      obtain ⟨hre, him⟩ := re_im_add_div_sub hzne
      have hsq_lt := (sq_lt_sq₀ (norm_nonneg z) hr.le).mpr (mem_ball_zero_iff.mp hz.1)
      have hden_pos : 0 < ‖(r : ℂ) - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzne)
      have hzim_pos : 0 < z.im := hz.2
      exact ⟨hre ▸ div_pos (by linarith) hden_pos, him ▸ div_pos (by positivity) hden_pos⟩
    · dsimp [u] at heq; rw [div_eq_div_iff (sub_ne_zero_of_mem_ball hr hz₁.1)
        (sub_ne_zero_of_mem_ball hr hz₂.1)] at heq
      have hlin : (2 : ℂ) * r * (z₁ - z₂) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (mul_ne_zero two_ne_zero hr_ne))
    · have hw1_ne : w + 1 ≠ 0 := fun h0 ↦ by
        have hre0 := congrArg Complex.re h0; simp at hre0; linarith [hw.1]
      have hvw_ne : (r : ℂ) - v w ≠ 0 :=
        (by dsimp [v]; field_simp [hw1_ne]; ring : (r : ℂ) - v w = 2 * (r : ℂ) / (w + 1)) ▸
          div_ne_zero (mul_ne_zero two_ne_zero hr_ne) hw1_ne
      have huv : u (v w) = w := by dsimp [u, v]; field_simp [hw1_ne, hvw_ne]; ring
      refine ⟨v w, ⟨?_, ?_⟩, huv⟩
      · rw [mem_ball_zero_iff]; dsimp [v]; rw [norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, div_lt_iff₀ (norm_pos_iff.mpr hw1_ne)]
        have hlt_norm : ‖w - 1‖ < ‖w + 1‖ := by
          rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
            Complex.add_re, Complex.add_im]; linarith [hw.1]
        nlinarith [hw.1]
      · have him_w : 0 < (u (v w)).im := huv.symm ▸ hw.2; rw [(re_im_add_div_sub hvw_ne).2] at him_w
        have := (div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hvw_ne))).mp him_w
        change 0 < (v w).im; nlinarith
  have hsq_bij : BijOn (fun w : ℂ ↦ w ^ 2) {w : ℂ | 0 < w.re ∧ 0 < w.im}
      UpperHalfPlane.upperHalfPlaneSet := by
    refine ⟨fun w hw ↦ by simp only [mem_ofPred_eq, sq, Complex.mul_im]; nlinarith [hw.1, hw.2],
      fun w₁ hw₁ w₂ hw₂ heq ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_right fun hneg ↦ by
        have hre := congrArg Complex.re hneg; simp at hre; linarith [hw₁.1, hw₂.1], fun ζ hζ ↦ ?_⟩
    have hζ_im : 0 < ζ.im := hζ
    have hnorm_gt_abs : |ζ.re| < ‖ζ‖ := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    have hplus : 0 < (‖ζ‖ + ζ.re) / 2 := by linarith [(abs_lt.mp hnorm_gt_abs).1]
    have hminus : 0 < (‖ζ‖ - ζ.re) / 2 := by linarith [(abs_lt.mp hnorm_gt_abs).2]
    let x : ℝ := Real.sqrt ((‖ζ‖ + ζ.re) / 2); let y : ℝ := Real.sqrt ((‖ζ‖ - ζ.re) / 2)
    refine ⟨⟨x, y⟩, ⟨Real.sqrt_pos.mpr hplus, Real.sqrt_pos.mpr hminus⟩, Complex.ext ?_ ?_⟩
    · simp only [sq, Complex.mul_re]
      linarith [Real.mul_self_sqrt hplus.le, Real.mul_self_sqrt hminus.le]
    · simp only [sq, Complex.mul_im]
      rw [show x * y + y * x = 2 * (x * y) by ring, ← Real.sqrt_mul hplus.le]
      have hnorm2 : ‖ζ‖ ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im :=
        (Complex.normSq_eq_norm_sq ζ).symm.trans (Complex.normSq_apply ζ)
      rw [show ((‖ζ‖ + ζ.re) / 2) * ((‖ζ‖ - ζ.re) / 2) = (ζ.im / 2) ^ 2 by
        linear_combination hnorm2 / 4, Real.sqrt_sq (by linarith)]; ring
  exact (hsq_bij.comp hu_bij).congr fun z _ ↦ (halfDiskToUpperHalfPlane_apply r z).symm

end Papers.arxiv_2011_15022
