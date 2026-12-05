module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2008_09107.EpsilonLemma
public import Papers.arxiv_2008_09107.FlameGreedoid

import Mathlib.Order.Zorn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.OrderClosed

/-!
# Polygreedoids and Continuous Curve Accessibility

Formalization of the polygreedoid results and continuous curve accessibility in Section 5 of
Attila Joó's paper *Greedoids from flames* (`arXiv:2008.09107v1`):
* `IsPolygreedoid.isClosed`, `IsPolygreedoid.sum_nonneg`, `IsPolygreedoid.sum_pos_of_ne_zero`:
  basic topological and `ℓ₁`-sum properties of polygreedoids.
* `isPolygreedoid_fractionalFlameSet` and `isPolygreedoid_rootZeroFractionalFlameSet`:
  fractional `r`-flames (and root-zero fractional `r`-flames) bounded above by a nonnegative
  capacity vector `c` form a polygreedoid.
* `IsPolygreedoid.exists_strictMono_curve_norm`: every vector `x ∈ P` in a polygreedoid `P` is
  joined from `0` to `x` by an `ℓ₁`-parameterized continuous strictly increasing curve
  `g : C(Set.Icc 0 (∑ e, x e), E → ℝ)` inside `P`.
* `IsPolygreedoid.exists_strictMono_curve` and `IsPolygreedoid.exists_monotone_curve`:
  rescaled `[0, 1]` continuous accessibility curves (strictly increasing for `x ≠ 0`, monotone
  for all `x ∈ P`).
* `not_exists_strictMono_curve_zero_fractionalFlameSet` and
  `exists_strictMono_curve_fractionalFlameSet_witness`: concrete multigraph witnesses on
  `ThreeMultiHom` verifying the `x = 0` boundary counterexample on `[0, 1]` and non-vacuous
  positive curve accessibility for `x ≠ 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.09107v1`), Section 5:
* Definition of polygreedoid (`[PG1]`, `[PG2]`, lines 477–484): `IsPolygreedoid` (`Defs.lean`)
  and `IsPolygreedoid.isClosed`, `IsPolygreedoid.sum_nonneg`,
  `IsPolygreedoid.sum_pos_of_ne_zero`.
* Fractional flames under a bounding vector form a polygreedoid (line 486):
  `isPolygreedoid_fractionalFlameSet`, `isPolygreedoid_rootZeroFractionalFlameSet`.
* Continuous strictly increasing curve accessibility (lines 491–495 and Footnote 4):
  `IsPolygreedoid.exists_strictMono_curve_norm`, `IsPolygreedoid.exists_strictMono_curve`,
  `IsPolygreedoid.exists_monotone_curve`.

## Formalization Notes

In `arXiv:2008.09107v1`, Section 5 (lines 491–495 and Footnote 4) states that for every
`x ∈ P` there is a continuous coordinate-wise strictly increasing function `g : [0, 1] → P`
with `g(0) = 0` and `g(1) = x`. At the boundary element `x = 0 ∈ P` (required by `[PG1]`), any
function `g : [0, 1] → P` satisfying `g(0) = 0 = g(1)` has `g(0) = g(1)` despite `0 < 1`, so
it cannot be strictly increasing on `[0, 1]`; see
`not_exists_strictMono_curve_zero_fractionalFlameSet`. On `[0, ‖x‖₁]` the statement holds
unconditionally for all `x ∈ P` (`IsPolygreedoid.exists_strictMono_curve_norm`), and on
`[0, 1]` strict monotonicity holds for all `x ∈ P` with `x ≠ 0`
(`IsPolygreedoid.exists_strictMono_curve`), while monotone curve accessibility holds for all
`x ∈ P` (`IsPolygreedoid.exists_monotone_curve`).
-/

public section

namespace Papers.arxiv_2008_09107

open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Basic Polygreedoid Properties -/

section PolygreedoidAPI

/-- Every polygreedoid is a closed subset of `E → ℝ`. -/
theorem IsPolygreedoid.isClosed {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) : IsClosed P :=
  hP.isCompact.isClosed

/-- Every vector in a polygreedoid has nonnegative coordinate sum. -/
theorem IsPolygreedoid.sum_nonneg {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) {x : E → ℝ} (hx : x ∈ P) : 0 ≤ ∑ e : E, x e :=
  Finset.sum_nonneg fun e _ ↦ hP.nonneg hx e

/-- Every nonzero vector in a polygreedoid has strictly positive coordinate sum. -/
theorem IsPolygreedoid.sum_pos_of_ne_zero {E : Type*} [Fintype E] [DecidableEq E]
    {P : Set (E → ℝ)} (hP : IsPolygreedoid P) {x : E → ℝ} (hx : x ∈ P) (hx0 : x ≠ 0) :
    0 < ∑ e : E, x e := by
  have hle : 0 ≤ ∑ e : E, x e := hP.sum_nonneg hx
  refine lt_of_le_of_ne hle fun heq ↦ hx0 ?_
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hP.nonneg hx e).mp heq.symm
  funext e
  exact hzero e (mem_univ e)

end PolygreedoidAPI

/-! ### 2. Fractional Flames Form a Polygreedoid -/

section FractionalFlamePolygreedoid

private lemma isCompact_Icc_pi {E : Type*} (a b : E → ℝ) :
    IsCompact (Set.Icc a b) := by
  have heq : Set.Icc a b = Set.univ.pi fun e ↦ Set.Icc (a e) (b e) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma continuous_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (mem_cons_self a s)).add (ih fun i hi ↦ hf i (mem_cons_of_mem hi))

private lemma continuous_inSum_symm {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (v : V) :
    Continuous (fun x : (Σ u v : V, Q u v) → ℝ ↦
      inSum ((assignmentEquivFun Q ℝ).symm x) v) := by
  have heq : (fun x : (Σ u v : V, Q u v) → ℝ ↦ inSum ((assignmentEquivFun Q ℝ).symm x) v) =
      fun x ↦ ∑ w : V, ∑ e : Q w v, x ⟨w, v, e⟩ := by
    funext x
    simp [inSum_def]
  rw [heq]
  exact continuous_sum_real univ fun w _ ↦
    continuous_sum_real univ fun e _ ↦ continuous_apply (⟨w, v, e⟩ : Σ a b : V, Q a b)

private lemma continuous_cutInSum_symm {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (W : Finset V) :
    Continuous (fun x : (Σ u v : V, Q u v) → ℝ ↦
      cutInSum ((assignmentEquivFun Q ℝ).symm x) W) := by
  have heq : (fun x : (Σ u v : V, Q u v) → ℝ ↦ cutInSum ((assignmentEquivFun Q ℝ).symm x) W) =
      fun x ↦ ∑ u ∈ Wᶜ, ∑ v ∈ W, ∑ e : Q u v, x ⟨u, v, e⟩ := by
    funext x
    simp [cutInSum_def, arrowSum_def]
  rw [heq]
  exact continuous_sum_real Wᶜ fun u _ ↦
    continuous_sum_real W fun v _ ↦
      continuous_sum_real univ fun e _ ↦ continuous_apply (⟨u, v, e⟩ : Σ a b : V, Q a b)

private lemma mem_fractionalFlameSet_iff_cut_le {V : Type*} {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] {c : Assignment Q ℝ} {r : V}
    {x : (Σ u v : V, Q u v) → ℝ} :
    x ∈ fractionalFlameSet c r ↔
      (0 : (Σ u v : V, Q u v) → ℝ) ≤ x ∧ x ≤ assignmentEquivFun Q ℝ c ∧
        ∀ v : V, v ≠ r → ∀ W : Finset V, v ∈ W → r ∉ W →
          inSum ((assignmentEquivFun Q ℝ).symm x) v ≤
            cutInSum ((assignmentEquivFun Q ℝ).symm x) W := by
  let fx := (assignmentEquivFun Q ℝ).symm x
  have hnonneg_iff : (0 : (Σ u v : V, Q u v) → ℝ) ≤ x ↔ 0 ≤ fx := by
    rw [← assignmentEquivFun_zero (Q := Q) (K := ℝ),
      ← (assignmentEquivFun Q ℝ).apply_symm_apply x, assignmentEquivFun_le_iff]
  rw [mem_fractionalFlameSet_iff]
  constructor
  · rintro ⟨hxc, hfl⟩
    have hfx0 : 0 ≤ fx := (isFractionalFlame_iff.mp hfl).1
    have hconn := (isFractionalFlame_iff_flowConn_eq_inSum hfx0).mp hfl
    refine ⟨hnonneg_iff.mpr hfx0, hxc, fun v hv W hvW hrW ↦ ?_⟩
    rw [← hconn v hv]
    exact flowConn_le_cutInSum fx hvW hrW
  · rintro ⟨hx0, hxc, hcuts⟩
    have hfx0 : 0 ≤ fx := hnonneg_iff.mp hx0
    refine ⟨hxc, (isFractionalFlame_iff_flowConn_eq_inSum hfx0).mpr fun v hv ↦ ?_⟩
    refine le_antisymm (flowConn_le_inSum hfx0 r v) ?_
    obtain ⟨W, hvW, hrW, hW⟩ := exists_cutInSum_eq_flowConn fx hv
    exact hW ▸ hcuts v hv W hvW hrW

private lemma isCompact_fractionalFlameSet {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (c : Assignment Q ℝ) (r : V) :
    IsCompact (fractionalFlameSet c r) := by
  classical
  let S : Set ((Σ u v : V, Q u v) → ℝ) :=
    ⋂ (v : V) (_ : v ≠ r) (W : Finset V) (_ : v ∈ W) (_ : r ∉ W),
      {x | inSum ((assignmentEquivFun Q ℝ).symm x) v ≤
        cutInSum ((assignmentEquivFun Q ℝ).symm x) W}
  have hS_closed : IsClosed S :=
    isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun W ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_inSum_symm v) (continuous_cutInSum_symm W)
  have heq : fractionalFlameSet c r = Set.Icc 0 (assignmentEquivFun Q ℝ c) ∩ S := by
    ext x
    rw [mem_fractionalFlameSet_iff_cut_le]
    simp [S, Set.mem_Icc, and_assoc]
  rw [heq]
  exact (isCompact_Icc_pi 0 (assignmentEquivFun Q ℝ c)).inter_right hS_closed

private lemma sum_fractionalFlame_eq {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {r : V} {x : (Σ u v : V, Q u v) → ℝ}
    (hfl : IsFractionalFlame r ((assignmentEquivFun Q ℝ).symm x)) :
    (∑ a : Σ u v : V, Q u v, x a) =
      inSum ((assignmentEquivFun Q ℝ).symm x) r +
        ∑ v ∈ (univ : Finset V).erase r, flowConn ((assignmentEquivFun Q ℝ).symm x) r v := by
  let fx := (assignmentEquivFun Q ℝ).symm x
  have hfx0 : 0 ≤ fx := (isFractionalFlame_iff.mp hfl).1
  have hconn := (isFractionalFlame_iff_flowConn_eq_inSum hfx0).mp hfl
  have hsum : (∑ a : Σ u v : V, Q u v, x a) = ∑ v : V, inSum fx v := by
    rw [Fintype.sum_sigma]
    have h1 : (∑ u : V, ∑ p : Σ v : V, Q u v, x ⟨u, p.1, p.2⟩) =
        ∑ u : V, ∑ v : V, ∑ e : Q u v, fx e :=
      sum_congr rfl fun u _ ↦ by
        rw [Fintype.sum_sigma]
        rfl
    rw [h1, Finset.sum_comm]
    exact sum_congr rfl fun v _ ↦ (inSum_def fx v).symm
  rw [hsum, ← add_sum_erase univ (inSum fx) (mem_univ r)]
  congr 1
  exact sum_congr rfl fun v hv ↦ (hconn v (mem_erase.mp hv).1).symm

private lemma add_single_bounds {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    [∀ u v, DecidableEq (Q u v)] {c : Assignment Q ℝ}
    {x y : (Σ u v : V, Q u v) → ℝ} (hxc : x ≤ assignmentEquivFun Q ℝ c)
    (hyc : y ≤ assignmentEquivFun Q ℝ c) {w v : V} (e : Q w v) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_le : x ⟨w, v, e⟩ + ε ≤ y ⟨w, v, e⟩) :
    x + Pi.single ⟨w, v, e⟩ ε ≤ assignmentEquivFun Q ℝ c ∧
      (assignmentEquivFun Q ℝ).symm x ≤
        (assignmentEquivFun Q ℝ).symm x + Assignment.single e ε := by
  have hsingle0 : (0 : (Σ a b : V, Q a b) → ℝ) ≤ Pi.single ⟨w, v, e⟩ ε := fun a ↦ by
    by_cases ha : a = ⟨w, v, e⟩
    · subst ha; simp [hε0]
    · simp [Pi.single_eq_of_ne ha]
  refine ⟨fun a ↦ ?_, ?_⟩
  · by_cases ha : a = ⟨w, v, e⟩
    · subst ha
      simp only [Pi.add_apply, Pi.single_eq_same]
      exact hε_le.trans (hyc ⟨w, v, e⟩)
    · simp only [Pi.add_apply, Pi.single_eq_of_ne ha, add_zero]
      exact hxc a
  · rw [← assignmentEquivFun_le_iff, assignmentEquivFun_add, assignmentEquivFun_single,
      (assignmentEquivFun Q ℝ).apply_symm_apply]
    exact le_add_of_nonneg_right hsingle0

private lemma augment_of_flowConn_lt {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {c : Assignment Q ℝ} {r u : V} {x y : (Σ u v : V, Q u v) → ℝ}
    (hx : x ∈ fractionalFlameSet c r) (hy : y ∈ fractionalFlameSet c r)
    (hu : u ≠ r)
    (hlt : flowConn ((assignmentEquivFun Q ℝ).symm x) r u <
      flowConn ((assignmentEquivFun Q ℝ).symm y) r u) :
    ∃ a : Σ w v : V, Q w v, x a < y a ∧
      ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        x + Pi.single a ε ∈ fractionalFlameSet c r ∧
          inSum ((assignmentEquivFun Q ℝ).symm (x + Pi.single a ε)) r =
            inSum ((assignmentEquivFun Q ℝ).symm x) r := by
  let fx := (assignmentEquivFun Q ℝ).symm x
  let fy := (assignmentEquivFun Q ℝ).symm y
  obtain ⟨hxc, hfx⟩ := mem_fractionalFlameSet_iff.mp hx
  obtain ⟨hyc, -⟩ := mem_fractionalFlameSet_iff.mp hy
  obtain ⟨hfx0, hfx_poly⟩ := isFractionalFlame_iff.mp hfx
  obtain ⟨w, v, e, δ, hvr, hδ_pos, hδ_le, hunif⟩ :=
    epsilon_lemma_forall_le (x := fy) (y := fx) hfx0 hu hlt
  have hxy_lt : x ⟨w, v, e⟩ < y ⟨w, v, e⟩ := by change fx e < fy e; linarith
  refine ⟨⟨w, v, e⟩, hxy_lt, δ, hδ_pos, fun ε hε0 hεδ ↦ ?_⟩
  obtain ⟨hx'_le_c, hfx_le_fx'⟩ :=
    add_single_bounds hxc hyc e hε0.le (by change fx e + ε ≤ fy e; linarith)
  let fx' := fx + Assignment.single e ε
  have hsymm_eq : (assignmentEquivFun Q ℝ).symm (x + Pi.single ⟨w, v, e⟩ ε) = fx' := by
    rw [assignmentEquivFun_symm_add, assignmentEquivFun_symm_single]
  have hfl' : IsFractionalFlame r fx' := by
    refine isFractionalFlame_iff.mpr ⟨hfx0.trans hfx_le_fx', fun u' hu'r ↦ ?_⟩
    by_cases hu'v : u' = v
    · subst hu'v
      rw [inRestriction_add, inRestriction_single, hunif ε hε0.le hεδ]
      exact ⟨inRestriction u' fx, hfx_poly u' hu'r, ε, hε0.le, le_rfl, rfl⟩
    · rw [inRestriction_add, inRestriction_single_of_ne e ε (Ne.symm hu'v), add_zero]
      exact polygammoid_mono hfx_le_fx' r u' (hfx_poly u' hu'r)
  have hin_r : inSum fx' r = inSum fx r := by
    rw [← sum_inRestriction r fx', ← sum_inRestriction r fx,
      inRestriction_add, inRestriction_single_of_ne e ε hvr, add_zero]
  exact ⟨mem_fractionalFlameSet_iff.mpr ⟨hx'_le_c, hsymm_eq ▸ hfl'⟩, hsymm_eq ▸ hin_r⟩

/-- For every nonnegative capacity assignment `c` and root `r`, the set `fractionalFlameSet c r`
of fractional `r`-flames bounded above by `c` is a polygreedoid. -/
theorem isPolygreedoid_fractionalFlameSet
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {c : Assignment Q ℝ} (hc : 0 ≤ c) (r : V) :
    IsPolygreedoid (fractionalFlameSet c r) := by
  rw [isPolygreedoid_iff]
  refine ⟨isCompact_fractionalFlameSet c r,
    fun x hx ↦ (mem_fractionalFlameSet_iff_cut_le.mp hx).1, ?_, ?_⟩
  · refine mem_fractionalFlameSet_iff.mpr ⟨fun ⟨u, v, e⟩ ↦ hc u v e, ?_⟩
    rw [assignmentEquivFun_symm_zero]
    exact isFractionalFlame_zero r
  · intro x y hx hy hlt
    let fx := (assignmentEquivFun Q ℝ).symm x
    let fy := (assignmentEquivFun Q ℝ).symm y
    obtain ⟨hxc, hfx⟩ := mem_fractionalFlameSet_iff.mp hx
    obtain ⟨hyc, hfy⟩ := mem_fractionalFlameSet_iff.mp hy
    by_cases hconn : ∃ u : V, u ≠ r ∧ flowConn fx r u < flowConn fy r u
    · obtain ⟨u, hur, hconn_lt⟩ := hconn
      obtain ⟨a, hxy_a, δ, hδ, haug⟩ := augment_of_flowConn_lt hx hy hur hconn_lt
      exact ⟨a, hxy_a, δ, hδ, fun ε hε0 hεδ ↦ (haug ε hε0 hεδ).1⟩
    · push Not at hconn
      have hsum_le :
          (∑ v ∈ (univ : Finset V).erase r, flowConn fy r v) ≤
            ∑ v ∈ (univ : Finset V).erase r, flowConn fx r v :=
        Finset.sum_le_sum fun v hv ↦ hconn v (mem_erase.mp hv).1
      rw [sum_fractionalFlame_eq hfx, sum_fractionalFlame_eq hfy] at hlt
      have hin_lt : inSum fx r < inSum fy r := by linarith
      obtain ⟨w, e, hfxy⟩ : ∃ (w : V) (e : Q w r), fx e < fy e := by
        by_contra! hle
        have hin_le : inSum fy r ≤ inSum fx r := by
          rw [inSum_def, inSum_def]
          exact Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun e _ ↦ hle w e
        exact not_le_of_gt hin_lt hin_le
      refine ⟨⟨w, r, e⟩, hfxy, fy e - fx e, sub_pos.mpr hfxy, fun ε hε0 hεδ ↦ ?_⟩
      obtain ⟨hx'_le_c, hle_fx'⟩ :=
        add_single_bounds hxc hyc e hε0.le (by change fx e + ε ≤ fy e; linarith)
      obtain ⟨hfx0, hfx_poly⟩ := isFractionalFlame_iff.mp hfx
      refine mem_fractionalFlameSet_iff.mpr ⟨hx'_le_c, ?_⟩
      rw [assignmentEquivFun_symm_add, assignmentEquivFun_symm_single]
      refine isFractionalFlame_iff.mpr ⟨hfx0.trans hle_fx', fun u' hu'r ↦ ?_⟩
      rw [inRestriction_add, inRestriction_single_of_ne e ε (Ne.symm hu'r), add_zero]
      exact polygammoid_mono hle_fx' r u' (hfx_poly u' hu'r)

/-- For every nonnegative capacity assignment `c` and root `r`, the set
`rootZeroFractionalFlameSet c r` of fractional `r`-flames `x ≤ c` with zero root in-sum is a
polygreedoid. -/
theorem isPolygreedoid_rootZeroFractionalFlameSet
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {c : Assignment Q ℝ} (hc : 0 ≤ c) (r : V) :
    IsPolygreedoid (rootZeroFractionalFlameSet c r) := by
  rw [isPolygreedoid_iff]
  have hclosed_r : IsClosed {x : (Σ u v : V, Q u v) → ℝ |
      inSum ((assignmentEquivFun Q ℝ).symm x) r = 0} :=
    isClosed_eq (continuous_inSum_symm r) continuous_const
  have hcomp : IsCompact (rootZeroFractionalFlameSet c r) := by
    rw [rootZeroFractionalFlameSet_def]
    exact (isCompact_fractionalFlameSet c r).inter_right hclosed_r
  refine ⟨hcomp,
    fun x hx ↦ (mem_fractionalFlameSet_iff_cut_le.mp
      (mem_rootZeroFractionalFlameSet_iff.mp hx).1).1, ?_, ?_⟩
  · refine mem_rootZeroFractionalFlameSet_iff.mpr ⟨?_, ?_⟩
    · refine mem_fractionalFlameSet_iff.mpr ⟨fun ⟨u, v, e⟩ ↦ hc u v e, ?_⟩
      rw [assignmentEquivFun_symm_zero]
      exact isFractionalFlame_zero r
    · simp
  · intro x y hx hy hlt
    obtain ⟨hx_ff, hxr⟩ := mem_rootZeroFractionalFlameSet_iff.mp hx
    obtain ⟨hy_ff, hyr⟩ := mem_rootZeroFractionalFlameSet_iff.mp hy
    obtain ⟨_, hfx⟩ := mem_fractionalFlameSet_iff.mp hx_ff
    obtain ⟨_, hfy⟩ := mem_fractionalFlameSet_iff.mp hy_ff
    have hconn : ∃ u : V, u ≠ r ∧
        flowConn ((assignmentEquivFun Q ℝ).symm x) r u <
          flowConn ((assignmentEquivFun Q ℝ).symm y) r u := by
      by_contra! hle
      have hsum_le :
          (∑ v ∈ (univ : Finset V).erase r, flowConn ((assignmentEquivFun Q ℝ).symm y) r v) ≤
            ∑ v ∈ (univ : Finset V).erase r, flowConn ((assignmentEquivFun Q ℝ).symm x) r v :=
        Finset.sum_le_sum fun v hv ↦ hle v (mem_erase.mp hv).1
      rw [sum_fractionalFlame_eq hfx, sum_fractionalFlame_eq hfy, hxr, hyr, zero_add,
        zero_add] at hlt
      exact not_le_of_gt hlt hsum_le
    obtain ⟨u, hur, hconn_lt⟩ := hconn
    obtain ⟨a, hxy_a, δ, hδ, haug⟩ := augment_of_flowConn_lt hx_ff hy_ff hur hconn_lt
    refine ⟨a, hxy_a, δ, hδ, fun ε hε0 hεδ ↦ ?_⟩
    obtain ⟨hmem, hin_eq⟩ := haug ε hε0 hεδ
    exact mem_rootZeroFractionalFlameSet_iff.mpr ⟨hmem, hin_eq.trans hxr⟩

end FractionalFlamePolygreedoid

/-! ### 3. Continuous Curve Accessibility for Polygreedoids -/

section CurveAccessibility

private lemma isClosed_Iic_pi {E : Type*} (a : E → ℝ) :
    IsClosed (Set.Iic a) := by
  have heq : Set.Iic a = ⋂ e : E, {z : E → ℝ | z e ≤ a e} := by
    ext z
    simp [Pi.le_def]
  rw [heq]
  exact isClosed_iInter fun e ↦ isClosed_le (continuous_apply e) continuous_const

private lemma isClosed_Ici_pi {E : Type*} (a : E → ℝ) :
    IsClosed (Set.Ici a) := by
  have heq : Set.Ici a = ⋂ e : E, {z : E → ℝ | a e ≤ z e} := by
    ext z
    simp [Pi.le_def]
  rw [heq]
  exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)

private lemma isChain_closure_pi {E : Type*} {C : Set (E → ℝ)} (hC : IsChain (· ≤ ·) C) :
    IsChain (· ≤ ·) (closure C) := by
  have hstep1 : ∀ a ∈ C, closure C ⊆ Set.Ici a ∪ Set.Iic a := fun a ha ↦
    closure_minimal
      (fun y hy ↦ by
        by_cases hay : a = y
        · exact Or.inl (Set.mem_Ici.mpr hay.le)
        · exact (hC ha hy hay).imp Set.mem_Ici.mpr Set.mem_Iic.mpr)
      ((isClosed_Ici_pi a).union (isClosed_Iic_pi a))
  have hstep2 : ∀ b ∈ closure C, closure C ⊆ Set.Iic b ∪ Set.Ici b := fun b hb ↦
    closure_minimal
      (fun a ha ↦ (hstep1 a ha hb).imp
        (fun h ↦ Set.mem_Iic.mpr (Set.mem_Ici.mp h))
        (fun h ↦ Set.mem_Ici.mpr (Set.mem_Iic.mp h)))
      ((isClosed_Iic_pi b).union (isClosed_Ici_pi b))
  intro a ha b hb _
  exact (hstep2 b hb ha).imp Set.mem_Iic.mp Set.mem_Ici.mp

private lemma sum_eq_and_lt_of_le {E : Type*} [Fintype E] {z₁ z₂ : E → ℝ} (hle : z₁ ≤ z₂)
    (heq : (∑ e : E, z₁ e) = ∑ e : E, z₂ e) : z₁ = z₂ := by
  have h := (Finset.sum_eq_sum_iff_of_le fun e _ ↦ hle e).mp heq
  funext e
  exact h e (mem_univ e)

private lemma sum_lt_of_lt {E : Type*} [Fintype E] {z₁ z₂ : E → ℝ} (hlt : z₁ < z₂) :
    (∑ e : E, z₁ e) < ∑ e : E, z₂ e :=
  lt_of_le_of_ne (Finset.sum_le_sum fun e _ ↦ hlt.le e) fun heq ↦
    hlt.ne (sum_eq_and_lt_of_le hlt.le heq)

private lemma isChain_sum_props {E : Type*} [Fintype E] {C : Set (E → ℝ)}
    (hC_chain : IsChain (· ≤ ·) C) :
    let σ : (E → ℝ) → ℝ := fun z ↦ ∑ e : E, z e
    Set.InjOn σ C ∧
      (∀ ⦃z₁ z₂ : E → ℝ⦄, z₁ ∈ C → z₂ ∈ C → (z₁ ≤ z₂ ↔ σ z₁ ≤ σ z₂)) ∧
      (∀ ⦃z₁ z₂ : E → ℝ⦄, z₁ ∈ C → z₂ ∈ C → (z₁ < z₂ ↔ σ z₁ < σ z₂)) := by
  intro σ
  have hinj : Set.InjOn σ C := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    by_cases hz12 : z₁ = z₂
    · exact hz12
    · rcases hC_chain hz₁ hz₂ hz12 with hle | hle
      · exact sum_eq_and_lt_of_le hle heq
      · exact (sum_eq_and_lt_of_le hle heq.symm).symm
  have hle_iff : ∀ ⦃z₁ z₂ : E → ℝ⦄, z₁ ∈ C → z₂ ∈ C → (z₁ ≤ z₂ ↔ σ z₁ ≤ σ z₂) := by
    intro z₁ z₂ hz₁ hz₂
    refine ⟨fun hle ↦ Finset.sum_le_sum fun e _ ↦ hle e, fun hσle ↦ ?_⟩
    by_cases hz12 : z₁ = z₂
    · exact hz12.le
    · rcases hC_chain hz₁ hz₂ hz12 with hle | hle
      · exact hle
      · exact (hz12 (sum_eq_and_lt_of_le hle (le_antisymm
          (Finset.sum_le_sum fun e _ ↦ hle e) hσle)).symm).elim
  refine ⟨hinj, hle_iff, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  refine ⟨sum_lt_of_lt, fun hlt ↦ lt_of_le_of_ne ((hle_iff hz₁ hz₂).mpr hlt.le) ?_⟩
  intro heq
  exact hlt.ne (congrArg σ heq)

private lemma exists_maximal_compact_chain
    {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) {x : E → ℝ} (hx : x ∈ P) :
    ∃ C ⊆ P, (0 : E → ℝ) ∈ C ∧ x ∈ C ∧ IsCompact C ∧ IsChain (· ≤ ·) C ∧
      (fun z : E → ℝ ↦ ∑ e : E, z e) '' C = Set.Icc 0 (∑ e : E, x e) := by
  let L : ℝ := ∑ e : E, x e
  let P_le : Set (E → ℝ) := P ∩ Set.Iic x
  have hPle_compact : IsCompact P_le := hP.isCompact.inter_right (isClosed_Iic_pi x)
  have h0_Ple : (0 : E → ℝ) ∈ P_le := ⟨hP.zero_mem, Set.mem_Iic.mpr (hP.nonneg hx)⟩
  have hx_Ple : x ∈ P_le := ⟨hx, Set.mem_Iic.mpr le_rfl⟩
  let 𝒞 : Set (Set (E → ℝ)) :=
    {S | S ⊆ P_le ∧ (0 : E → ℝ) ∈ S ∧ x ∈ S ∧ IsChain (· ≤ ·) S}
  have hpair_mem : ({0, x} : Set (E → ℝ)) ∈ 𝒞 := by
    refine ⟨Set.insert_subset h0_Ple (Set.singleton_subset_iff.mpr hx_Ple),
      Set.mem_insert 0 {x}, Set.mem_insert_of_mem 0 (Set.mem_singleton x), ?_⟩
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · rw [Set.mem_singleton_iff.mp hb']; exact Or.inl (hP.nonneg hx)
    · rw [Set.mem_singleton_iff.mp ha']; exact Or.inr (hP.nonneg hx)
    · rw [Set.mem_singleton_iff.mp ha', Set.mem_singleton_iff.mp hb'] at hab
      exact (hab rfl).elim
  obtain ⟨C, -, hC_max⟩ := zorn_subset_nonempty 𝒞
    (fun K hK hK_chain ⟨S₀, hS₀⟩ ↦
      ⟨⋃₀ K, ⟨Set.sUnion_subset fun S hS ↦ (hK hS).1,
        Set.mem_sUnion.mpr ⟨S₀, hS₀, (hK hS₀).2.1⟩,
        Set.mem_sUnion.mpr ⟨S₀, hS₀, (hK hS₀).2.2.1⟩,
        fun a ⟨S₁, hS₁, ha₁⟩ b ⟨S₂, hS₂, hb₂⟩ hab ↦ by
          by_cases hS12 : S₁ = S₂
          · subst hS12; exact (hK hS₁).2.2.2 ha₁ hb₂ hab
          · rcases hK_chain hS₁ hS₂ hS12 with hsub | hsub
            · exact (hK hS₂).2.2.2 (hsub ha₁) hb₂ hab
            · exact (hK hS₁).2.2.2 ha₁ (hsub hb₂) hab⟩,
        fun S hS ↦ Set.subset_sUnion_of_mem hS⟩)
    {0, x} hpair_mem
  obtain ⟨hC_sub, hC0, hCx, hC_chain⟩ := hC_max.prop
  have hcl_mem : closure C ∈ 𝒞 :=
    ⟨closure_minimal hC_sub hPle_compact.isClosed, subset_closure hC0, subset_closure hCx,
      isChain_closure_pi hC_chain⟩
  have hC_closed : IsClosed C := closure_eq_iff_isClosed.mp
    (le_antisymm (hC_max.le_of_ge hcl_mem subset_closure) subset_closure)
  have hC_compact : IsCompact C := hPle_compact.of_isClosed_subset hC_closed hC_sub
  let σ : (E → ℝ) → ℝ := fun z ↦ ∑ e : E, z e
  have hσ_cont : Continuous σ := continuous_sum_real univ fun e _ ↦ continuous_apply e
  obtain ⟨-, hC_le_iff, hC_lt_iff⟩ := isChain_sum_props hC_chain
  refine ⟨C, fun z hz ↦ (hC_sub hz).1, hC0, hCx, hC_compact, hC_chain,
    Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzP, hzx⟩ := hC_sub hz
    exact ⟨hP.sum_nonneg hzP, Finset.sum_le_sum fun e _ ↦ hzx e⟩
  · intro t ht
    by_contra ht_not
    let A : Set (E → ℝ) := C ∩ {z | σ z ≤ t}
    let B : Set (E → ℝ) := C ∩ {z | t ≤ σ z}
    have hA_ne : A.Nonempty := ⟨0, hC0, Finset.sum_const_zero.trans_le ht.1⟩
    have hB_ne : B.Nonempty := ⟨x, hCx, ht.2⟩
    have hA_comp : IsCompact A :=
      hC_compact.inter_right (isClosed_le hσ_cont continuous_const)
    have hB_comp : IsCompact B :=
      hC_compact.inter_right (isClosed_le continuous_const hσ_cont)
    obtain ⟨z_lo, ⟨hz_lo_C, hz_lo_le⟩, hz_lo_max⟩ :=
      hA_comp.exists_isMaxOn hA_ne hσ_cont.continuousOn
    obtain ⟨z_hi, ⟨hz_hi_C, hz_hi_ge⟩, hz_hi_min⟩ :=
      hB_comp.exists_isMinOn hB_ne hσ_cont.continuousOn
    have hσ_lo_lt : σ z_lo < t :=
      lt_of_le_of_ne hz_lo_le fun heq ↦ ht_not ⟨z_lo, hz_lo_C, heq⟩
    have hσ_hi_gt : t < σ z_hi :=
      lt_of_le_of_ne hz_hi_ge fun heq ↦ ht_not ⟨z_hi, hz_hi_C, heq.symm⟩
    have hσ_lt : σ z_lo < σ z_hi := hσ_lo_lt.trans hσ_hi_gt
    have hz_lt : z_lo < z_hi := (hC_lt_iff hz_lo_C hz_hi_C).mpr hσ_lt
    obtain ⟨e, he_lt, δ, hδ_pos, haug⟩ :=
      hP.augment (hC_sub hz_lo_C).1 (hC_sub hz_hi_C).1 hσ_lt
    let ε : ℝ := min δ ((z_hi e - z_lo e) / 2)
    have hε_pos : 0 < ε := lt_min hδ_pos (half_pos (sub_pos.mpr he_lt))
    let z_mid : E → ℝ := z_lo + Pi.single e ε
    have hz_mid_P : z_mid ∈ P := haug ε hε_pos (min_le_left _ _)
    have hlo_lt_mid : z_lo < z_mid := by
      refine lt_of_le_of_ne (fun a ↦ ?_) fun heq ↦ ?_
      · by_cases ha : a = e
        · subst ha; simp [z_mid, hε_pos.le]
        · simp [z_mid, Pi.single_eq_of_ne ha]
      · have h := congrFun heq e
        simp only [z_mid, Pi.add_apply, Pi.single_eq_same] at h
        linarith
    have hmid_lt_hi : z_mid < z_hi := by
      have hε_lt : ε < z_hi e - z_lo e :=
        (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr he_lt))
      refine lt_of_le_of_ne (fun a ↦ ?_) fun heq ↦ ?_
      · by_cases ha : a = e
        · subst ha; simp only [z_mid, Pi.add_apply, Pi.single_eq_same]; linarith
        · simp only [z_mid, Pi.add_apply, Pi.single_eq_of_ne ha, add_zero]
          exact hz_lt.le a
      · have h := congrFun heq e
        simp only [z_mid, Pi.add_apply, Pi.single_eq_same] at h
        linarith
    have hz_mid_Ple : z_mid ∈ P_le := ⟨hz_mid_P, hmid_lt_hi.le.trans (hC_sub hz_hi_C).2⟩
    have hz_mid_notMem : z_mid ∉ C := fun hmem ↦ by
      rcases le_total (σ z_mid) t with hle_t | hge_t
      · exact not_le_of_gt (sum_lt_of_lt hlo_lt_mid) (hz_lo_max ⟨hmem, hle_t⟩)
      · exact not_le_of_gt (sum_lt_of_lt hmid_lt_hi) (hz_hi_min ⟨hmem, hge_t⟩)
    have hins_chain : IsChain (· ≤ ·) (insert z_mid C) :=
      hC_chain.insert fun w hw _ ↦ by
        rcases le_total (σ w) t with hle_t | hge_t
        · have hw_le : w ≤ z_lo := (hC_le_iff hw hz_lo_C).mpr (hz_lo_max ⟨hw, hle_t⟩)
          exact Or.inr (hw_le.trans hlo_lt_mid.le)
        · have hhi_le : z_hi ≤ w := (hC_le_iff hz_hi_C hw).mpr (hz_hi_min ⟨hw, hge_t⟩)
          exact Or.inl (hmid_lt_hi.le.trans hhi_le)
    have hins_mem : insert z_mid C ∈ 𝒞 :=
      ⟨Set.insert_subset hz_mid_Ple hC_sub, Set.mem_insert_of_mem _ hC0,
        Set.mem_insert_of_mem _ hCx, hins_chain⟩
    exact hz_mid_notMem
      (hC_max.le_of_ge hins_mem (Set.subset_insert z_mid C) (Set.mem_insert z_mid C))

/-- Every element `x` of a polygreedoid `P` is connected from `0` to `x` by a continuous
coordinate-wise strictly increasing curve `g : C(Set.Icc 0 (∑ e, x e), E → ℝ)` in `P`
parameterized by `ℓ₁` sum `(∑ e, g t e) = t`. -/
theorem IsPolygreedoid.exists_strictMono_curve_norm
    {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) {x : E → ℝ} (hx : x ∈ P) :
    ∃ g : C(Set.Icc (0 : ℝ) (∑ e : E, x e), E → ℝ),
      (∀ t, g t ∈ P) ∧
      StrictMono g ∧
      (∀ t, (∑ e : E, g t e) = (t : ℝ)) ∧
      g ⟨0, Set.left_mem_Icc.mpr (hP.sum_nonneg hx)⟩ = 0 ∧
      g ⟨∑ e : E, x e, Set.right_mem_Icc.mpr (hP.sum_nonneg hx)⟩ = x := by
  let L : ℝ := ∑ e : E, x e
  obtain ⟨C, hC_P, hC0, hCx, hC_compact, hC_chain, hC_img⟩ :=
    exists_maximal_compact_chain hP hx
  let σ : (E → ℝ) → ℝ := fun z ↦ ∑ e : E, z e
  have hσ_cont : Continuous σ := continuous_sum_real univ fun e _ ↦ continuous_apply e
  obtain ⟨hC_inj, -, hC_lt_iff⟩ := isChain_sum_props hC_chain
  let σ_C : C → Set.Icc (0 : ℝ) L := fun z ↦
    ⟨σ z.1, hC_img ▸ Set.mem_image_of_mem σ z.2⟩
  have hσC_cont : Continuous σ_C := (hσ_cont.comp continuous_subtype_val).subtype_mk _
  have hσC_bij : Function.Bijective σ_C := by
    refine ⟨fun z₁ z₂ heq ↦
      Subtype.ext (hC_inj z₁.2 z₂.2 (congrArg Subtype.val heq)), fun t ↦ ?_⟩
    have ht_mem : (t : ℝ) ∈ σ '' C := by
      rw [hC_img]
      exact t.2
    obtain ⟨z, hzC, hzt⟩ := ht_mem
    exact ⟨⟨z, hzC⟩, Subtype.ext hzt⟩
  let e_C : C ≃ Set.Icc (0 : ℝ) L := Equiv.ofBijective σ_C hσC_bij
  have hC_cs : CompactSpace C := isCompact_iff_compactSpace.mp hC_compact
  let h : C ≃ₜ Set.Icc (0 : ℝ) L := Continuous.homeoOfEquivCompactToT2 (f := e_C) hσC_cont
  let g : C(Set.Icc (0 : ℝ) L, E → ℝ) :=
    ⟨fun t ↦ (h.symm t).1, continuous_subtype_val.comp h.symm.continuous⟩
  have hg_mem_C : ∀ t, g t ∈ C := fun t ↦ (h.symm t).2
  have hg_sum : ∀ t : Set.Icc (0 : ℝ) L, σ (g t) = (t : ℝ) := fun t ↦
    congrArg Subtype.val (h.apply_symm_apply t)
  refine ⟨g, fun t ↦ hC_P (hg_mem_C t), ?_, hg_sum, ?_, ?_⟩
  · intro t₁ t₂ hlt
    refine (hC_lt_iff (hg_mem_C t₁) (hg_mem_C t₂)).mpr ?_
    change σ (g t₁) < σ (g t₂)
    rw [hg_sum t₁, hg_sum t₂]
    exact hlt
  · exact hC_inj (hg_mem_C _) hC0 ((hg_sum _).trans Finset.sum_const_zero.symm)
  · exact hC_inj (hg_mem_C _) hCx (hg_sum _)

/-- Every nonzero element `x ≠ 0` of a polygreedoid `P` is connected from `0` to `x` by a
continuous coordinate-wise strictly increasing curve `g : C(Set.Icc (0 : ℝ) 1, E → ℝ)` inside
`P`. -/
theorem IsPolygreedoid.exists_strictMono_curve
    {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) {x : E → ℝ} (hx : x ∈ P) (hx_ne : x ≠ 0) :
    ∃ g : C(Set.Icc (0 : ℝ) 1, E → ℝ),
      (∀ t, g t ∈ P) ∧
      StrictMono g ∧
      g ⟨0, by norm_num⟩ = 0 ∧
      g ⟨1, by norm_num⟩ = x := by
  let L : ℝ := ∑ e : E, x e
  have hL_pos : 0 < L := hP.sum_pos_of_ne_zero hx hx_ne
  obtain ⟨g₀, hg₀_P, hg₀_strict, -, hg₀_0, hg₀_L⟩ := hP.exists_strictMono_curve_norm hx
  let φ : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) L) :=
    ⟨fun t ↦ ⟨L * (t : ℝ), ⟨mul_nonneg hL_pos.le t.2.1,
      mul_le_of_le_one_right hL_pos.le t.2.2⟩⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  refine ⟨g₀.comp φ, fun t ↦ hg₀_P (φ t), ?_, ?_, ?_⟩
  · intro t₁ t₂ hlt
    apply hg₀_strict
    change L * (t₁ : ℝ) < L * (t₂ : ℝ)
    exact mul_lt_mul_of_pos_left hlt hL_pos
  · change g₀ (φ ⟨0, _⟩) = 0
    have hφ0 : φ ⟨0, by norm_num⟩ = ⟨0, Set.left_mem_Icc.mpr (hP.sum_nonneg hx)⟩ :=
      Subtype.ext (mul_zero L)
    rw [hφ0, hg₀_0]
  · change g₀ (φ ⟨1, _⟩) = x
    have hφ1 : φ ⟨1, by norm_num⟩ = ⟨L, Set.right_mem_Icc.mpr (hP.sum_nonneg hx)⟩ :=
      Subtype.ext (mul_one L)
    rw [hφ1, hg₀_L]

/-- Every element `x` of a polygreedoid `P` (including `x = 0`) is connected from `0` to `x` by a
continuous coordinate-wise monotone curve `g : C(Set.Icc (0 : ℝ) 1, E → ℝ)` inside `P` that is
strictly increasing whenever `x ≠ 0`. -/
theorem IsPolygreedoid.exists_monotone_curve
    {E : Type*} [Fintype E] [DecidableEq E] {P : Set (E → ℝ)}
    (hP : IsPolygreedoid P) {x : E → ℝ} (hx : x ∈ P) :
    ∃ g : C(Set.Icc (0 : ℝ) 1, E → ℝ),
      (∀ t, g t ∈ P) ∧
      Monotone g ∧
      (x ≠ 0 → StrictMono g) ∧
      g ⟨0, by norm_num⟩ = 0 ∧
      g ⟨1, by norm_num⟩ = x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨ContinuousMap.const _ 0, fun _ ↦ hP.zero_mem, monotone_const,
      fun h ↦ (h rfl).elim, rfl, rfl⟩
  · obtain ⟨g, hgP, hg_strict, hg0, hg1⟩ := hP.exists_strictMono_curve hx hx0
    exact ⟨g, hgP, hg_strict.monotone, fun _ ↦ hg_strict, hg0, hg1⟩

end CurveAccessibility

/-! ### 4. Multigraph Polygreedoid Witnesses and Boundary Counterexample -/

section MultigraphWitnesses

/-- Unit capacity assignment on the three-vertex multigraph `ThreeMultiHom`. -/
def threeMultiCap : Assignment ThreeMultiHom ℝ := fun _ _ _ ↦ 1

theorem threeMultiCap_def :
    threeMultiCap = fun (_ _ : Fin 3) (_ : ThreeMultiHom _ _) ↦ (1 : ℝ) := by
  unfold threeMultiCap; rfl

@[simp]
theorem threeMultiCap_apply {u v : Fin 3} (e : ThreeMultiHom u v) : threeMultiCap e = 1 := by
  unfold threeMultiCap; rfl

private lemma threeMultiCap_nonneg : (0 : Assignment ThreeMultiHom ℝ) ≤ threeMultiCap :=
  fun _ _ _ ↦ by simp

private lemma single_a0_mem_fractionalFlameSet :
    Pi.single (⟨0, 1, ThreeMultiHom.a0⟩ : Σ u v : Fin 3, ThreeMultiHom u v) (1 : ℝ) ∈
      fractionalFlameSet threeMultiCap (0 : Fin 3) := by
  let y : (Σ u v : Fin 3, ThreeMultiHom u v) → ℝ := Pi.single ⟨0, 1, ThreeMultiHom.a0⟩ 1
  have hy_le : y ≤ assignmentEquivFun ThreeMultiHom ℝ threeMultiCap := fun a ↦ by
    by_cases ha : a = ⟨0, 1, ThreeMultiHom.a0⟩
    · subst ha; simp [y]
    · simp [y, Pi.single_eq_of_ne ha]
  let f : Assignment ThreeMultiHom ℝ := Assignment.single ThreeMultiHom.a0 1
  have hf0 : 0 ≤ f := fun a b e ↦ by
    by_cases h : (⟨a, b, e⟩ : Σ u v : Fin 3, ThreeMultiHom u v) = ⟨0, 1, ThreeMultiHom.a0⟩
    · cases h; simp [f]
    · simp [f, Assignment.single_apply_of_ne _ _ h]
  have hin0 : ∀ {v : Fin 3}, (1 : Fin 3) ≠ v → inSum f v = 0 := fun h1v ↦ by
    rw [← sum_inRestriction, inRestriction_single_of_ne ThreeMultiHom.a0 1 h1v]; simp
  have hout0 : ∀ {u : Fin 3}, u ≠ 0 → outSum f u = 0 := fun hu0 ↦ by
    rw [outSum_def]
    exact sum_eq_zero fun w _ ↦ sum_eq_zero fun e _ ↦
      Assignment.single_apply_of_ne _ _ fun h ↦ hu0 (congrArg Sigma.fst h)
  have hf_flow : IsDirectedFlow (0 : Fin 3) 1 f :=
    isDirectedFlow_iff.mpr ⟨hf0,
      fun u hu0 hu1 ↦ (hin0 (Ne.symm hu1)).trans (hout0 hu0).symm,
      hin0 (by decide), hout0 (by decide)⟩
  refine mem_fractionalFlameSet_iff.mpr ⟨hy_le, ?_⟩
  rw [assignmentEquivFun_symm_single]
  refine isFractionalFlame_iff.mpr ⟨hf0, fun v hv0 ↦ ?_⟩
  have hv_cases : v = 1 ∨ v = 2 := by omega
  rcases hv_cases with rfl | rfl
  · exact mem_polygammoid_iff.mpr ⟨f, hf_flow, le_rfl, rfl⟩
  · change inRestriction 2 f ∈ polygammoid f 0 2
    rw [inRestriction_single_of_ne ThreeMultiHom.a0 1 (by decide : (1 : Fin 3) ≠ 2)]
    exact mem_polygammoid_iff.mpr ⟨0, isDirectedFlow_zero 0 2, hf0, inRestriction_zero 2⟩

/-- On the non-degenerate fractional-flame polygreedoid `fractionalFlameSet threeMultiCap 0`,
the boundary element `0 ∈ fractionalFlameSet threeMultiCap 0` admits no coordinate-wise strictly
increasing curve on `[0, 1]` starting and ending at `0`. -/
theorem not_exists_strictMono_curve_zero_fractionalFlameSet :
    IsPolygreedoid (fractionalFlameSet threeMultiCap (0 : Fin 3)) ∧
      (∃ y ∈ fractionalFlameSet threeMultiCap (0 : Fin 3), y ≠ 0) ∧
      (0 : (Σ u v : Fin 3, ThreeMultiHom u v) → ℝ) ∈
        fractionalFlameSet threeMultiCap (0 : Fin 3) ∧
      ¬ ∃ g : Set.Icc (0 : ℝ) 1 → (Σ u v : Fin 3, ThreeMultiHom u v) → ℝ,
        (∀ t, g t ∈ fractionalFlameSet threeMultiCap (0 : Fin 3)) ∧
          StrictMono g ∧
          g ⟨0, by norm_num⟩ = 0 ∧
          g ⟨1, by norm_num⟩ = 0 := by
  have hP := isPolygreedoid_fractionalFlameSet threeMultiCap_nonneg (0 : Fin 3)
  let y : (Σ u v : Fin 3, ThreeMultiHom u v) → ℝ :=
    Pi.single ⟨0, 1, ThreeMultiHom.a0⟩ 1
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h1 := congrFun h ⟨0, 1, ThreeMultiHom.a0⟩
    simp [y] at h1
  refine ⟨hP, ⟨y, single_a0_mem_fractionalFlameSet, hy_ne⟩, hP.zero_mem, ?_⟩
  rintro ⟨g, -, hg_strict, hg0, hg1⟩
  have ht : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) < ⟨1, by norm_num⟩ := by
    change (0 : ℝ) < 1
    norm_num
  have hlt := hg_strict ht
  rw [hg0, hg1] at hlt
  exact lt_irrefl 0 hlt

/-- Non-vacuous joint witness for `IsPolygreedoid.exists_strictMono_curve` on
`fractionalFlameSet threeMultiCap 0`: there exists a nonzero fractional flame connected from `0`
by a continuous coordinate-wise strictly increasing curve on `[0, 1]`. -/
theorem exists_strictMono_curve_fractionalFlameSet_witness :
    ∃ x ∈ fractionalFlameSet threeMultiCap (0 : Fin 3),
      x ≠ 0 ∧
      ∃ g : C(Set.Icc (0 : ℝ) 1, (Σ u v : Fin 3, ThreeMultiHom u v) → ℝ),
        (∀ t, g t ∈ fractionalFlameSet threeMultiCap (0 : Fin 3)) ∧
          StrictMono g ∧
          g ⟨0, by norm_num⟩ = 0 ∧
          g ⟨1, by norm_num⟩ = x := by
  have hP := isPolygreedoid_fractionalFlameSet threeMultiCap_nonneg (0 : Fin 3)
  let x : (Σ u v : Fin 3, ThreeMultiHom u v) → ℝ :=
    Pi.single ⟨0, 1, ThreeMultiHom.a0⟩ 1
  have hx_mem : x ∈ fractionalFlameSet threeMultiCap (0 : Fin 3) :=
    single_a0_mem_fractionalFlameSet
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h1 := congrFun h ⟨0, 1, ThreeMultiHom.a0⟩
    simp [x] at h1
  exact ⟨x, hx_mem, hx_ne, hP.exists_strictMono_curve hx_mem hx_ne⟩

end MultigraphWitnesses

end Papers.arxiv_2008_09107
