module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Papers.arxiv_2008_09107.FractionalFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polygammoids and Polymatroid Representation

Formalization of the Section 4 polygammoid properties and polymatroid representation of Attila Joó's
paper *Greedoids from flames* (`arXiv:2008.09107v1`):
* Downward closure and capacity monotonicity of polygammoids (`polygammoid_down_closed`,
  `polygammoid_mono`).
* Single-arrow capacity increment decomposition (`mem_polygammoid_add_single_imp`).
* Submodular rank function and polymatroid representation (`polygammoidRank`,
  `isPolymatroidFn_polygammoidRank`, `polygammoid_eq_polymatroid`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.09107v1`), Section 4
(lines 339–345 and lines 368–369).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2008_09107

open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Polygammoid Downward-Closure and Scaling Helpers -/

section PolygammoidClosure

variable {V : Type*} {Q : V → V → Type*}

/-- The final incoming arrow `(u, e)` of a walk from `s` to `t ≠ s`. -/
private def lastInArrow {s : V} : ∀ {t : V}, s ≠ t → ArrowWalk Q s t → Σ u : V, Q u t
  | _, hst, @Quiver.Path.nil _ .(_) _ => (hst rfl).elim
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ _ e => ⟨_, e⟩

private lemma lastInArrow_cons {s u t : V} (hst : s ≠ t) (p : ArrowWalk Q s u) (e : Q u t) :
    lastInArrow hst (p.cons e) = ⟨u, e⟩ := rfl

private lemma mem_arrows_target_eq_iff_lastInArrow {s t : V} (hst : s ≠ t)
    {p : ArrowWalk Q s t} (hp : p.IsPath) {u : V} (e : Q u t) :
    ⟨u, t, e⟩ ∈ p.arrows ↔ lastInArrow hst p = ⟨u, e⟩ := by
  cases p with
  | nil => exact (hst rfl).elim
  | @cons w _ q e' =>
    rw [lastInArrow_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    constructor
    · rintro (hq | he)
      · exfalso
        apply hp.target_notMem_vertices_of_cons
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨u, t, e⟩, hq, rfl⟩)
      · obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
        obtain ⟨_, he⟩ := Sigma.mk.inj_iff.mp (eq_of_heq he)
        obtain rfl := eq_of_heq he
        rfl
    · intro heq
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp heq
      obtain rfl := eq_of_heq he
      exact Or.inr rfl

private lemma inRestriction_weightedWalk_eq {r v : V} (hvr : v ≠ r) {p : WeightedWalk Q ℝ}
    (hp : p.walk.IsPath) (hsrc : p.source = r) (htar : p.target = v)
    (a : Σ u : V, Q u v) :
    inRestriction v p.assignment a =
      @ite ℝ (lastInArrow hvr.symm (hsrc ▸ htar ▸ p.walk) = a) (Classical.propDecidable _)
        p.weight 0 := by
  rcases p with ⟨s, t, w, q⟩
  dsimp only at hsrc htar hp
  subst s t
  rw [inRestriction_apply, WeightedWalk.assignment_def]
  split_ifs with hlast
  · have hmem : ⟨a.1, v, a.2⟩ ∈ w.arrows :=
      (mem_arrows_target_eq_iff_lastInArrow hvr.symm hp a.2).mpr hlast
    exact walkAssignment_eq_of_mem hp.nodup_arrows q hmem
  · have hnot : ⟨a.1, v, a.2⟩ ∉ w.arrows := fun hmem ↦
      hlast ((mem_arrows_target_eq_iff_lastInArrow hvr.symm hp a.2).mp hmem)
    exact walkAssignment_eq_zero_of_notMem w q hnot

private noncomputable def scaleWeightedWalk {r v : V} (hvr : v ≠ r)
    (α : (Σ u : V, Q u v) → ℝ) (p : WeightedWalk Q ℝ) : WeightedWalk Q ℝ :=
  @dite _ (p.source = r ∧ p.target = v) (Classical.propDecidable _)
    (fun h ↦ ⟨r, v, h.1 ▸ h.2 ▸ p.walk, α (lastInArrow hvr.symm (h.1 ▸ h.2 ▸ p.walk)) * p.weight⟩)
    (fun _ ↦ p)

private lemma scaleWeightedWalk_eq {r v : V} (hvr : v ≠ r) (α : (Σ u : V, Q u v) → ℝ)
    (w : ArrowWalk Q r v) (wt : ℝ) :
    scaleWeightedWalk hvr α ⟨r, v, w, wt⟩ = ⟨r, v, w, α (lastInArrow hvr.symm w) * wt⟩ := by
  dsimp only [scaleWeightedWalk]
  split_ifs with h
  · rfl
  · exact (h ⟨rfl, rfl⟩).elim

private lemma scale_paths_helper [Fintype V] [∀ u w, Fintype (Q u w)]
    {r v : V} (hvr : v ≠ r) {L : List (WeightedWalk Q ℝ)}
    (hpath : ∀ p ∈ L, p.walk.IsPath) (hw : ∀ p ∈ L, 0 ≤ p.weight)
    (hsrc : ∀ p ∈ L, p.source = r) (htar : ∀ p ∈ L, p.target = v)
    {α : (Σ u : V, Q u v) → ℝ} (hα0 : ∀ a, 0 ≤ α a) (hα1 : ∀ a, α a ≤ 1) :
    let L' := L.map (scaleWeightedWalk hvr α)
    let x' := (L'.map WeightedWalk.assignment).sum
    let x := (L.map WeightedWalk.assignment).sum
    IsDirectedFlow r v x' ∧ x' ≤ x ∧
      ∀ a : Σ u : V, Q u v, inRestriction v x' a = α a * inRestriction v x a := by
  classical
  intro L' x' x
  have hflow : IsDirectedFlow r v x' := by
    refine isDirectedFlow_sum_weightedWalk L' ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hsr := hsrc p hp
      have htr := htar p hp
      have hpw := hpath p hp
      rcases p with ⟨s, t, w, wt⟩
      dsimp only at hsr htr hpw
      subst s t
      rw [scaleWeightedWalk_eq]
      exact hpw
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hsr := hsrc p hp
      have htr := htar p hp
      have hwp := hw p hp
      rcases p with ⟨s, t, w, wt⟩
      dsimp only at hsr htr hwp
      subst s t
      rw [scaleWeightedWalk_eq]
      exact mul_nonneg (hα0 _) hwp
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hsr := hsrc p hp
      have htr := htar p hp
      rcases p with ⟨s, t, w, wt⟩
      dsimp only at hsr htr
      subst s t
      rw [scaleWeightedWalk_eq]
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hsr := hsrc p hp
      have htr := htar p hp
      rcases p with ⟨s, t, w, wt⟩
      dsimp only at hsr htr
      subst s t
      rw [scaleWeightedWalk_eq]
  have hle : x' ≤ x := by
    intro a b e
    simp only [x', x, L', Pi.list_sum_apply, List.map_map, Function.comp_def,
      WeightedWalk.assignment_def]
    refine List.sum_le_sum fun p hp ↦ ?_
    have hs := hsrc p hp
    have ht := htar p hp
    have hwp := hw p hp
    rcases p with ⟨s, t, w, wt⟩
    dsimp only at hs ht hwp
    subst s t
    rw [scaleWeightedWalk_eq]
    simp only [walkAssignment_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hwp (hα1 _)) (Nat.cast_nonneg _)
  have hres : ∀ a : Σ u : V, Q u v, inRestriction v x' a = α a * inRestriction v x a := by
    intro a
    clear hflow hle
    induction L with
    | nil => simp [x', x, L']
    | cons p ps ih =>
      have hpath_p : p.walk.IsPath := hpath p (List.mem_cons_self)
      have hsrc_p : p.source = r := hsrc p (List.mem_cons_self)
      have htar_p : p.target = v := htar p (List.mem_cons_self)
      have ih' := ih (fun q hq ↦ hpath q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hsrc q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ htar q (List.mem_cons_of_mem _ hq))
      dsimp only [x', x, L'] at ih' ⊢
      simp only [List.map_cons, List.sum_cons, inRestriction_add, Pi.add_apply]
      rw [ih', mul_add]
      congr 1
      have hin_p := inRestriction_weightedWalk_eq hvr hpath_p hsrc_p htar_p a
      rcases p with ⟨s, t, w, wt⟩
      dsimp only at hsrc_p htar_p hpath_p hin_p
      subst s t
      rw [scaleWeightedWalk_eq]
      have hin_scaled := inRestriction_weightedWalk_eq hvr
        (p := ⟨r, v, w, α (lastInArrow hvr.symm w) * wt⟩) hpath_p rfl rfl a
      rw [hin_scaled, hin_p]
      split_ifs with hlast
      · rw [hlast]
      · simp
  exact ⟨hflow, hle, hres⟩

/-- Polygammoids are downward closed on `ℝ_+^{in_D(v)}`: if `s ∈ polygammoid c r v` and
`0 ≤ s' ≤ s`, then `s' ∈ polygammoid c r v`. -/
theorem polygammoid_down_closed [Fintype V] [∀ u w, Fintype (Q u w)]
    {c : Assignment Q ℝ} {r v : V} {s s' : (Σ u : V, Q u v) → ℝ}
    (hs : s ∈ polygammoid c r v) (hs'0 : 0 ≤ s') (hs's : s' ≤ s) :
    s' ∈ polygammoid c r v := by
  obtain ⟨x, hx, hxc, hxs⟩ := mem_polygammoid_iff.mp hs
  rcases eq_or_ne v r with rfl | hvr
  · have hx0 : ∀ a : Σ u : V, Q u v, x a.2 = 0 := fun a ↦ by
      have hin := hx.inSum_root
      rw [inSum_def] at hin
      have h1 := (sum_eq_zero_iff_of_nonneg fun u _ ↦
        sum_nonneg fun e _ ↦ hx.nonneg u v e).mp hin a.1 (mem_univ a.1)
      exact (sum_eq_zero_iff_of_nonneg fun e _ ↦ hx.nonneg a.1 v e).mp h1 a.2 (mem_univ a.2)
    have hs0 : s = 0 := funext fun a ↦ by rw [← hxs, inRestriction_apply, hx0 a]; rfl
    have hs'eq : s' = 0 := le_antisymm (hs0 ▸ hs's) hs'0
    exact mem_polygammoid_iff.mpr ⟨0, isDirectedFlow_zero v v, hx.nonneg.trans hxc,
      by simp [hs'eq]⟩
  · obtain ⟨D, _, hDx, -, hDin⟩ := hx.pathDecomposition
    let α : (Σ u : V, Q u v) → ℝ := fun a ↦ if s a = 0 then 0 else s' a / s a
    have hα0 : ∀ a, 0 ≤ α a := fun a ↦ by
      dsimp only [α]
      split_ifs with h0
      · exact le_rfl
      · exact div_nonneg (hs'0 a) ((hs'0 a).trans (hs's a))
    have hα1 : ∀ a, α a ≤ 1 := fun a ↦ by
      dsimp only [α]
      split_ifs with h0
      · exact zero_le_one
      · have hspos : 0 < s a := lt_of_le_of_ne ((hs'0 a).trans (hs's a)) (Ne.symm h0)
        exact (div_le_one hspos).mpr (hs's a)
    obtain ⟨hflow', hle', hres'⟩ := scale_paths_helper hvr D.isPath_walk
      (fun p hp ↦ (D.weight_pos_of_mem_paths p hp).le)
      (fun p hp ↦ hx.source_eq_of_mem_paths D hp)
      (fun p hp ↦ hx.target_eq_of_mem_paths D hp) hα0 hα1
    rw [← D.pathAssignment_def] at hle' hres'
    refine mem_polygammoid_iff.mpr ⟨_, hflow', hle'.trans (hDx.trans hxc), funext fun a ↦ ?_⟩
    rw [hres' a, hDin, hxs]
    dsimp only [α]
    split_ifs with h0
    · rw [h0, mul_zero]
      exact (le_antisymm ((hs's a).trans_eq h0) (hs'0 a)).symm
    · exact div_mul_cancel₀ (s' a) h0

/-- Polygammoids are monotone in the capacity vector. -/
theorem polygammoid_mono [Fintype V] [∀ u w, Fintype (Q u w)]
    {c₁ c₂ : Assignment Q ℝ} (h : c₁ ≤ c₂) (r v : V) :
    polygammoid c₁ r v ⊆ polygammoid c₂ r v := fun _ hs ↦ by
  obtain ⟨x, hx, hle, rfl⟩ := mem_polygammoid_iff.mp hs
  exact mem_polygammoid_iff.mpr ⟨x, hx, hle.trans h, rfl⟩

/-- Every element of `polygammoid (y + Assignment.single e ε) r v` (`v ≠ r`, `0 ≤ y`, `0 ≤ ε`,
`e : Q w v`) decomposes as `s + Pi.single ⟨w, e⟩ δ` with `s ∈ polygammoid y r v` and `0 ≤ δ ≤ ε`. -/
theorem mem_polygammoid_add_single_imp [Fintype V] [DecidableEq V] [∀ u x, Fintype (Q u x)]
    [∀ u x, DecidableEq (Q u x)] {y : Assignment Q ℝ} (hy : 0 ≤ y) {r w v : V} (hvr : v ≠ r)
    (e : Q w v) {ε : ℝ} (hε : 0 ≤ ε) {t : (Σ u : V, Q u v) → ℝ}
    (ht : t ∈ polygammoid (y + Assignment.single e ε) r v) :
    ∃ s ∈ polygammoid y r v, ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ ε ∧ t = s + Pi.single ⟨w, e⟩ δ := by
  obtain ⟨z, hz, hzyε, hzt⟩ := mem_polygammoid_iff.mp ht
  obtain ⟨D, hDflow, hDz, -, hDin⟩ := hz.pathDecomposition
  let zp := D.pathAssignment
  have hzp_le : zp ≤ y + Assignment.single e ε := hDz.trans hzyε
  by_cases hle_ye : zp e ≤ y e
  · have hzp_y : zp ≤ y := fun a b f ↦ by
      by_cases heq : (⟨a, b, f⟩ : Σ u x, Q u x) = ⟨w, v, e⟩
      · cases heq; exact hle_ye
      · have h := hzp_le a b f
        simpa [Assignment.single_apply_of_ne e ε heq] using h
    refine ⟨t, mem_polygammoid_iff.mpr ⟨zp, hDflow, hzp_y, hDin.trans hzt⟩, 0, le_rfl, hε, ?_⟩
    simp
  · push Not at hle_ye
    have hy0 : 0 ≤ y e := hy w v e
    have hzp_pos : 0 < zp e := hy0.trans_lt hle_ye
    let α : (Σ u : V, Q u v) → ℝ := fun a ↦ if a = ⟨w, e⟩ then y e / zp e else 1
    have hα0 : ∀ a, 0 ≤ α a := fun a ↦ by
      dsimp only [α]
      split_ifs
      · exact div_nonneg hy0 hzp_pos.le
      · exact zero_le_one
    have hα1 : ∀ a, α a ≤ 1 := fun a ↦ by
      dsimp only [α]
      split_ifs
      · exact (div_le_one hzp_pos).mpr hle_ye.le
      · exact le_rfl
    obtain ⟨hflow', hle', hres'⟩ := scale_paths_helper hvr D.isPath_walk
      (fun p hp ↦ (D.weight_pos_of_mem_paths p hp).le)
      (fun p hp ↦ hz.source_eq_of_mem_paths D hp)
      (fun p hp ↦ hz.target_eq_of_mem_paths D hp) hα0 hα1
    rw [← D.pathAssignment_def] at hle' hres'
    let z' := ((D.paths.map (scaleWeightedWalk hvr α)).map WeightedWalk.assignment).sum
    have hz'_y : z' ≤ y := fun a b f ↦ by
      by_cases heq : (⟨a, b, f⟩ : Σ u x, Q u x) = ⟨w, v, e⟩
      · cases heq
        have hr := hres' ⟨w, e⟩
        rw [inRestriction_apply, inRestriction_apply] at hr
        dsimp only [α] at hr
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hr
        exact (hr.trans (div_mul_cancel₀ (y e) hzp_pos.ne')).le
      · exact (hle' a b f).trans (by
          have h := hzp_le a b f
          simpa [Assignment.single_apply_of_ne e ε heq] using h)
    let δ : ℝ := zp e - y e
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hle_ye.le
    have hδε : δ ≤ ε := by
      have h := hzp_le w v e
      simp only [Pi.add_apply, Assignment.single_apply_self] at h
      linarith
    refine ⟨inRestriction v z', mem_polygammoid_iff.mpr ⟨z', hflow', hz'_y, rfl⟩,
      δ, hδ0, hδε, funext fun a ↦ ?_⟩
    have hta : t a = zp a.2 := by
      rw [← hzt, ← hDin, inRestriction_apply]
    rw [hta, Pi.add_apply, hres' a, inRestriction_apply]
    by_cases ha : a = ⟨w, e⟩
    · subst ha
      dsimp only [α, δ]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Pi.single_eq_same,
        div_mul_cancel₀ (y e) hzp_pos.ne']
      ring
    · dsimp only [α, zp]
      rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim, one_mul, Pi.single_eq_of_ne ha, add_zero]

end PolygammoidClosure

/-! ### 2. Polygammoids as Polymatroids -/

section PolygammoidPolymatroid

private def liftInVec {V : Type*} {Q : V → V → Type*} [DecidableEq V] (v : V)
    (g : (Σ u : V, Q u v) → ℝ) : Assignment Q ℝ :=
  fun a b e ↦ if h : b = v then g ⟨a, h ▸ e⟩ else 0

private lemma liftInVec_apply_self {V : Type*} {Q : V → V → Type*} [DecidableEq V] (v : V)
    (g : (Σ u : V, Q u v) → ℝ) {a : V} (e : Q a v) :
    liftInVec v g e = g ⟨a, e⟩ := by
  simp [liftInVec]

private lemma liftInVec_apply_of_ne {V : Type*} {Q : V → V → Type*} [DecidableEq V] (v : V)
    (g : (Σ u : V, Q u v) → ℝ) {a b : V} (hb : b ≠ v) (e : Q a b) :
    liftInVec v g e = 0 := by
  simp [liftInVec, hb]

private lemma liftInVec_nonneg {V : Type*} {Q : V → V → Type*} [DecidableEq V] {v : V}
    {g : (Σ u : V, Q u v) → ℝ} (hg : 0 ≤ g) :
    0 ≤ liftInVec v g := fun a b e ↦ by
  dsimp only [liftInVec]
  split_ifs with h
  · exact hg ⟨a, h ▸ e⟩
  · exact le_rfl

private lemma cutInSum_liftInVec {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u w, Fintype (Q u w)] {v : V} (g : (Σ u : V, Q u v) → ℝ) {W : Finset V} (hvW : v ∈ W) :
    cutInSum (liftInVec v g) W = ∑ a : Σ u : V, Q u v, if a.1 ∉ W then g a else 0 := by
  rw [cutInSum_def, arrowSum_eq_sum_ite, Fintype.sum_sigma]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_eq_single v fun b hbv ↦ sum_eq_zero fun e _ ↦ by
    simp [liftInVec_apply_of_ne v g hbv e]]
  refine sum_congr rfl fun e _ ↦ ?_
  simp [liftInVec_apply_self, hvW]

private def maskInArcs {V : Type*} {Q : V → V → Type*} [DecidableEq V] [∀ u w, DecidableEq (Q u w)]
    (c : Assignment Q ℝ) (v : V) (S : Finset (Σ u : V, Q u v)) : Assignment Q ℝ :=
  trimInArcs c 0 v + liftInVec v (fun a ↦ if a ∈ S then c a.2 else 0)

private lemma maskInArcs_nonneg {V : Type*} {Q : V → V → Type*} [DecidableEq V]
    [∀ u w, DecidableEq (Q u w)] {c : Assignment Q ℝ} (hc : 0 ≤ c) (v : V)
    (S : Finset (Σ u : V, Q u v)) : 0 ≤ maskInArcs c v S :=
  add_nonneg (trimInArcs_nonneg hc le_rfl v)
    (liftInVec_nonneg fun a ↦ by dsimp only; split_ifs; exacts [hc a.1 v a.2, le_rfl])

private lemma cutInSum_maskInArcs {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u w, Fintype (Q u w)] [∀ u w, DecidableEq (Q u w)] (c : Assignment Q ℝ) {v : V}
    (S : Finset (Σ u : V, Q u v)) {W : Finset V} (hvW : v ∈ W) :
    cutInSum (maskInArcs c v S) W =
      cutInSum (trimInArcs c 0 v) W +
        ∑ a : Σ u : V, Q u v, if a.1 ∉ W ∧ a ∈ S then c a.2 else 0 := by
  rw [maskInArcs, cutInSum_add, cutInSum_liftInVec _ hvW]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h1 : a.1 ∉ W <;> by_cases h2 : a ∈ S <;> simp [h1, h2]

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u w, Fintype (Q u w)] [∀ u w, DecidableEq (Q u w)]

/-- Submodular rank function `S ↦ λ_{c|S}(r, v)` on `Finset (Σ u : V, Q u v)` defining the
polygammoid `polygammoid c r v`. -/
noncomputable def polygammoidRank (c : Assignment Q ℝ) (r v : V)
    (S : Finset (Σ u : V, Q u v)) : ℝ :=
  if v = r then 0 else flowConn (maskInArcs c v S) r v

private lemma polygammoidRank_self (c : Assignment Q ℝ) (r : V) (S : Finset (Σ u : V, Q u r)) :
    polygammoidRank c r r S = 0 := by
  unfold polygammoidRank
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma polygammoidRank_of_ne (c : Assignment Q ℝ) {r v : V} (hvr : v ≠ r)
    (S : Finset (Σ u : V, Q u v)) :
    polygammoidRank c r v S = flowConn (maskInArcs c v S) r v := by
  unfold polygammoidRank
  exact ite_eq_right_iff.mpr fun h ↦ (hvr h).elim

/-- For every nonnegative capacity assignment `c`, `polygammoidRank c r v` is a normalized,
monotone, submodular polymatroid rank function (`IsPolymatroidFn`). -/
theorem isPolymatroidFn_polygammoidRank {c : Assignment Q ℝ} (hc : 0 ≤ c) (r v : V) :
    IsPolymatroidFn (polygammoidRank c r v) := by
  rw [isPolymatroidFn_iff]
  by_cases hvr : v = r
  · subst hvr
    refine ⟨polygammoidRank_self c v ∅, fun _ _ _ ↦ by simp [polygammoidRank_self], ?_⟩
    rw [isSubmodular_def]
    intro S T
    simp [polygammoidRank_self]
  · refine ⟨?_, ?_, ?_⟩
    · rw [polygammoidRank_of_ne c hvr]
      refine le_antisymm ?_ (flowConn_nonneg (maskInArcs_nonneg hc v ∅) r v)
      have hin0 : inSum (maskInArcs c v ∅) v = 0 := by
        simp [maskInArcs, inSum_def, liftInVec_apply_self]
      exact (flowConn_le_inSum (maskInArcs_nonneg hc v ∅) r v).trans_eq hin0
    · intro S T hST
      rw [polygammoidRank_of_ne c hvr, polygammoidRank_of_ne c hvr]
      refine flowConn_mono (fun a b e ↦ ?_) r v
      dsimp only [maskInArcs, Pi.add_apply]
      refine add_le_add le_rfl ?_
      dsimp only [liftInVec]
      split_ifs with hb haS haT
      · exact le_rfl
      · exact absurd (hST haS) haT
      · exact hc a v (hb ▸ e)
      · exact le_rfl
      · exact le_rfl
    · rw [isSubmodular_def]
      intro S T
      simp only [polygammoidRank_of_ne c hvr]
      obtain ⟨W₁, hvW₁, hrW₁, hW₁⟩ := exists_cutInSum_eq_flowConn (maskInArcs c v S) hvr
      obtain ⟨W₂, hvW₂, hrW₂, hW₂⟩ := exists_cutInSum_eq_flowConn (maskInArcs c v T) hvr
      have hv_union : v ∈ W₁ ∪ W₂ := mem_union_left W₂ hvW₁
      have hr_union : r ∉ W₁ ∪ W₂ := by simp [hrW₁, hrW₂]
      have hv_inter : v ∈ W₁ ∩ W₂ := mem_inter.mpr ⟨hvW₁, hvW₂⟩
      have hr_inter : r ∉ W₁ ∩ W₂ := fun h ↦ hrW₁ (mem_inter.mp h).1
      calc flowConn (maskInArcs c v (S ∪ T)) r v + flowConn (maskInArcs c v (S ∩ T)) r v
          ≤ cutInSum (maskInArcs c v (S ∪ T)) (W₁ ∪ W₂) +
              cutInSum (maskInArcs c v (S ∩ T)) (W₁ ∩ W₂) :=
            add_le_add (flowConn_le_cutInSum _ hv_union hr_union)
              (flowConn_le_cutInSum _ hv_inter hr_inter)
        _ ≤ cutInSum (maskInArcs c v S) W₁ + cutInSum (maskInArcs c v T) W₂ := by
            rw [cutInSum_maskInArcs c (S ∪ T) hv_union,
              cutInSum_maskInArcs c (S ∩ T) hv_inter,
              cutInSum_maskInArcs c S hvW₁, cutInSum_maskInArcs c T hvW₂]
            have hsub := (isSubmodular_cutInSum (trimInArcs_nonneg hc le_rfl v)).apply W₁ W₂
            have hsum :
                (∑ a : Σ u : V, Q u v, if a.1 ∉ W₁ ∪ W₂ ∧ a ∈ S ∪ T then c a.2 else 0) +
                (∑ a : Σ u : V, Q u v, if a.1 ∉ W₁ ∩ W₂ ∧ a ∈ S ∩ T then c a.2 else 0) ≤
                (∑ a : Σ u : V, Q u v, if a.1 ∉ W₁ ∧ a ∈ S then c a.2 else 0) +
                (∑ a : Σ u : V, Q u v, if a.1 ∉ W₂ ∧ a ∈ T then c a.2 else 0) := by
              rw [← sum_add_distrib, ← sum_add_distrib]
              refine sum_le_sum fun a _ ↦ ?_
              have hca : 0 ≤ c a.2 := hc a.1 v a.2
              by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;>
                by_cases h1 : a.1 ∈ W₁ <;> by_cases h2 : a.1 ∈ W₂ <;>
                simp_all
            linarith
        _ = flowConn (maskInArcs c v S) r v + flowConn (maskInArcs c v T) r v := by
            rw [hW₁, hW₂]

/-- Every polygammoid `polygammoid c r v` (`0 ≤ c`) equals the polymatroid
`polymatroid (polygammoidRank c r v)`. -/
theorem polygammoid_eq_polymatroid {c : Assignment Q ℝ} (hc : 0 ≤ c) (r v : V) :
    polygammoid c r v = polymatroid (polygammoidRank c r v) := by
  ext s
  rw [mem_polymatroid_iff, mem_extendedPolymatroid_iff]
  by_cases hvr : v = r
  · subst hvr
    constructor
    · intro hs
      obtain ⟨x, hx, -, rfl⟩ := mem_polygammoid_iff.mp hs
      refine ⟨fun a ↦ by rw [inRestriction_apply]; exact hx.nonneg a.1 v a.2, fun S ↦ ?_⟩
      rw [polygammoidRank_self]
      have hle : ∑ e ∈ S, inRestriction v x e ≤ ∑ e : Σ u : V, Q u v, inRestriction v x e :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun a _ _ ↦ by
          rw [inRestriction_apply]; exact hx.nonneg a.1 v a.2
      rw [sum_inRestriction, hx.inSum_root] at hle
      exact hle
    · rintro ⟨hs0, hs_ub⟩
      have hs_eq : s = 0 := funext fun a ↦ le_antisymm (by
        have h := hs_ub {a}
        simpa [polygammoidRank_self] using h) (hs0 a)
      exact mem_polygammoid_iff.mpr ⟨0, isDirectedFlow_zero v v, hc, by simp [hs_eq]⟩
  · constructor
    · intro hs
      obtain ⟨x₀, hx₀, hx₀c, rfl⟩ := mem_polygammoid_iff.mp hs
      refine ⟨fun a ↦ by rw [inRestriction_apply]; exact hx₀.nonneg a.1 v a.2, fun S ↦ ?_⟩
      rw [polygammoidRank_of_ne c hvr]
      let sS : (Σ u : V, Q u v) → ℝ := fun a ↦ if a ∈ S then inRestriction v x₀ a else 0
      have hsS_mem : sS ∈ polygammoid c r v := polygammoid_down_closed hs
        (fun a ↦ by
          dsimp [sS]
          split_ifs
          · rw [inRestriction_apply]; exact hx₀.nonneg a.1 v a.2
          · exact le_rfl)
        (fun a ↦ by
          dsimp [sS]
          split_ifs
          · exact le_rfl
          · rw [inRestriction_apply]; exact hx₀.nonneg a.1 v a.2)
      obtain ⟨x, hx, hxc, hxs⟩ := mem_polygammoid_iff.mp hsS_mem
      have hx_mask : x ≤ maskInArcs c v S := fun a b e ↦ by
        dsimp only [maskInArcs, Pi.add_apply]
        by_cases hbv : b = v
        · subst hbv
          rw [trimInArcs_apply_self, liftInVec_apply_self]
          change x e ≤ 0 + if (⟨a, e⟩ : Σ u : V, Q u b) ∈ S then c e else 0
          rw [zero_add]
          have hxe : x e = sS ⟨a, e⟩ := by
            have h := congrFun hxs ⟨a, e⟩
            simpa using h
          rw [hxe]
          dsimp only [sS]
          split_ifs with haS
          · rw [inRestriction_apply]; exact hx₀c a b e
          · exact le_rfl
        · rw [trimInArcs_apply_of_ne c 0 hbv, liftInVec_apply_of_ne v _ hbv, add_zero]
          exact hxc a b e
      have hsum_eq : ∑ e ∈ S, inRestriction v x₀ e = inSum x v := by
        rw [← sum_inRestriction, hxs]
        dsimp only [sS]
        rw [← sum_filter]
        exact sum_congr (by ext a; simp) fun _ _ ↦ rfl
      calc ∑ e ∈ S, inRestriction v x₀ e = inSum x v := hsum_eq
        _ = flowAmount x r := inSum_eq_flowAmount_of_isDirectedFlow hx
        _ ≤ flowConn (maskInArcs c v S) r v := hx.flowAmount_le_flowConn hx_mask
    · rintro ⟨hs0, hs_ub⟩
      let cs : Assignment Q ℝ := trimInArcs c 0 v + liftInVec v s
      have hcs0 : 0 ≤ cs := add_nonneg (trimInArcs_nonneg hc le_rfl v) (liftInVec_nonneg hs0)
      have hcut0_v : cutInSum (trimInArcs c 0 v) ({v} : Finset V) = 0 := by
        rw [cutInSum_def, arrowSum_eq_sum_ite]
        refine sum_eq_zero fun u _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun e _ ↦ ?_
        split_ifs with hb
        · obtain rfl : b = v := mem_singleton.mp hb.2
          simp
        · rfl
      have hcs_le : cs ≤ c := fun a b e ↦ by
        dsimp only [cs, Pi.add_apply]
        by_cases hbv : b = v
        · subst hbv
          rw [trimInArcs_apply_self, liftInVec_apply_self]
          change 0 + s ⟨a, e⟩ ≤ c e
          rw [zero_add]
          have h1 : s ⟨a, e⟩ ≤ polygammoidRank c r b {⟨a, e⟩} := by simpa using hs_ub {⟨a, e⟩}
          rw [polygammoidRank_of_ne c hvr] at h1
          have h2 := flowConn_le_cutInSum (maskInArcs c b {⟨a, e⟩})
            (W := {b}) (mem_singleton_self b) (fun h ↦ hvr (mem_singleton.mp h).symm)
          rw [cutInSum_maskInArcs c {⟨a, e⟩} (mem_singleton_self b), hcut0_v, zero_add,
            Fintype.sum_eq_single ⟨a, e⟩ (fun x hx ↦ by simp [hx])] at h2
          refine (h1.trans h2).trans ?_
          split_ifs
          · exact le_rfl
          · exact hc a b e
        · rw [trimInArcs_apply_of_ne c 0 hbv, liftInVec_apply_of_ne v s hbv, add_zero]
      have hin_cs : inRestriction v cs = s := by
        funext ⟨a, e⟩
        simp only [inRestriction_apply, cs, Pi.add_apply, trimInArcs_apply_self,
          liftInVec_apply_self]
        exact zero_add (s ⟨a, e⟩)
      have hsum_le_fc : (∑ a : Σ u : V, Q u v, s a) ≤ flowConn cs r v := by
        obtain ⟨W, hvW, hrW, hW⟩ := exists_cutInSum_eq_flowConn cs hvr
        rw [← hW]
        let S₂ : Finset (Σ u : V, Q u v) := univ.filter fun a ↦ a.1 ∈ W
        have hS₂ : ∑ a ∈ S₂, s a ≤ cutInSum (trimInArcs c 0 v) W := by
          have h1 := hs_ub S₂
          rw [polygammoidRank_of_ne c hvr] at h1
          have h2 := flowConn_le_cutInSum (maskInArcs c v S₂) hvW hrW
          rw [cutInSum_maskInArcs c S₂ hvW] at h2
          have hzero : (∑ a : Σ u : V, Q u v, if a.1 ∉ W ∧ a ∈ S₂ then c a.2 else 0) = 0 :=
            sum_eq_zero fun a _ ↦ by simp [S₂]
          rw [hzero, add_zero] at h2
          exact h1.trans h2
        have hcut_cs : cutInSum cs W =
            cutInSum (trimInArcs c 0 v) W + ∑ a ∈ S₂ᶜ, s a := by
          rw [cutInSum_add, cutInSum_liftInVec s hvW]
          congr 1
          rw [← sum_filter]
          refine sum_congr (by ext a; simp [S₂]) fun _ _ ↦ rfl
        rw [hcut_cs, ← sum_add_sum_compl S₂ s]
        linarith
      obtain ⟨x, hx, hxcs, hamt⟩ := exists_isDirectedFlow_eq_flowConn hcs0 r v
      have hin_eq : inSum x v = inSum cs v := by
        refine le_antisymm (inSum_mono hxcs v) ?_
        rw [inSum_eq_flowAmount_of_isDirectedFlow hx, hamt, ← sum_inRestriction v cs, hin_cs]
        exact hsum_le_fc
      rw [inSum_def, inSum_def] at hin_eq
      have hterm : ∀ u ∈ (univ : Finset V), ∑ e : Q u v, x e = ∑ e : Q u v, cs e :=
        (sum_eq_sum_iff_of_le fun u _ ↦ sum_le_sum fun e _ ↦ hxcs u v e).mp hin_eq
      have hcoord : ∀ u (e : Q u v), x e = cs e := fun u e ↦
        (sum_eq_sum_iff_of_le fun e' _ ↦ hxcs u v e').mp (hterm u (mem_univ u)) e (mem_univ e)
      refine mem_polygammoid_iff.mpr ⟨x, hx, hxcs.trans hcs_le, ?_⟩
      rw [← hin_cs]
      funext ⟨u, e⟩
      simp [hcoord u e]

end PolygammoidPolymatroid

end Papers.arxiv_2008_09107
