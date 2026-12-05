module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Robert J. McCann, "On the
   cardinality of sets in ${\bf R}^d$ obeying a slightly obtuse angle bound", arXiv:2007.13871v4,
   https://arxiv.org/abs/2007.13871v4. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_13871.AppendixCore
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Finite-Size Erdős–Füredi Bounds (Appendix A)

This module formalizes the combinatorial, geometric, and quantitative finite-size Erdős–Füredi
results from Appendix A of Lim and McCann (`arXiv:2007.13871v4`) under standard Lean axioms,
building on `Papers.arxiv_2007_13871.AppendixCore`: Szekeres's monochromatic odd-cycle lemma, the
stretched-hypercube iterative construction, the finite-size Erdős–Füredi covering and packing
bounds, the explicit line-covering and line-packing profile witnesses on
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^d)$, unconditional finiteness for strictly sub-$\pi$ angle
bounds, and the $n = 3$ boundary counterexample.

## Main declarations

* `Papers.arxiv_2007_13871.exists_monochromatic_odd_cycle`: Szekeres's lemma on $m$-edge-colored
  complete graphs on $2^m + 1$ vertices, and `exists_triple_angle_gt_of_line_cover`.
* `Papers.arxiv_2007_13871.pi_sub_le_minimaxAngle_of_line_cover`,
  `Papers.arxiv_2007_13871.minimaxAngle_two_pow_le_of_line_packing`: lower and upper bounds on
  $\alpha_d(n)$ from finite line coverings and line packings.
* `Papers.arxiv_2007_13871.finite_size_erdos_furedi_covering`,
  `Papers.arxiv_2007_13871.finite_size_erdos_furedi_packing`: sharp finite-size Erdős–Füredi
  bounds for $\pi - \alpha_d(n)$, plus two-sided bounds on $N_d(\theta)$
  (`maxCardAngle_lt_of_isLineCoveringProfile`, `lt_maxCardAngle_of_isLinePackingProfile`).
* `Papers.arxiv_2007_13871.exists_isLineCoveringProfile`,
  `Papers.arxiv_2007_13871.exists_isLinePackingProfile`: explicit genuine profile witnesses in
  every dimension $d \ge 2$, yielding unconditional finiteness `finite_of_angleBound_lt_pi`.
* `Papers.arxiv_2007_13871.covering_bound_counterexample_three`: counterexample at $n = 3$ to the
  unguarded covering bound in Appendix A.

## Source correspondence

* Appendix A, Szekeres's odd-cycle lemma and triangle angle consequence:
  `exists_monochromatic_odd_cycle`, `exists_triple_angle_gt_of_line_cover`,
  `pi_sub_le_minimaxAngle_of_line_cover`.
* Stretched-hypercube construction (`2^m` points from `m` separated lines):
  `minimaxAngle_two_pow_le_of_line_packing`.
* Theorem A.1, Equation (A.2), and Equation (A.3): `finite_size_erdos_furedi_covering`,
  `finite_size_erdos_furedi_covering_of_two_pi_div_three_le`, `finite_size_erdos_furedi_packing`,
  `finite_size_erdos_furedi_packing_of_logb`, `maxCardAngle_lt_of_isLineCoveringProfile`,
  `lt_maxCardAngle_of_isLinePackingProfile`, `finite_of_angleBound_lt_pi`,
  `covering_bound_counterexample_three`.

## Formalization notes

* In Theorem A.1, the covering bound is stated for $n \ge 3$ and $0 < \bar\rho <
  \pi$, but at $n = 3$ the denominator $(-1 + \log_2 |n - 1|)^{1/(d-1)} = (-1 + \log_2 2)^{1/(d-1)}$
  equals $0$ (`covering_bound_counterexample_three`). For $n \ge 4$, choosing $\rho \in (0,
  \bar\rho)$ so that $(C_d(\bar\rho)/\rho)^{d-1} \le \lfloor \log_2(n - 1) \rfloor + 1$ additionally
  requires $(C_d(\bar\rho)/\bar\rho)^{d-1} < \lfloor \log_2(n - 1) \rfloor + 1$ (which holds for all
  $n \ge 4$ whenever $\bar\rho \ge 2\pi/3$); see `finite_size_erdos_furedi_covering` and
  `finite_size_erdos_furedi_covering_of_two_pi_div_three_le`.
* In the packing half of Theorem A.1, choosing $\rho \in (0, \bar\rho)$ and
  $m = \lceil \log_2 n \rceil$ with $m > (c_d(\bar\rho)/\rho)^{d-1}$ requires
  $(c_d(\bar\rho)/\bar\rho)^{d-1} < \lceil \log_2 n \rceil$ (implied when
  $(d - 1)\log_2(c_d(\bar\rho)/\bar\rho) < \log_2(\log_2 n)$) rather than
  $n > (d - 1)\log_2(c_d(\bar\rho)/\bar\rho)$; see `finite_size_erdos_furedi_packing` and
  `finite_size_erdos_furedi_packing_of_logb`.
-/

public section

noncomputable section

namespace Papers.arxiv_2007_13871

open scoped RealInnerProductSpace

/-! ### Szekeres's monochromatic odd-cycle lemma and covering step -/

private theorem exists_odd_closed_walk_of_not_colorable_two {V : Type*} {G : SimpleGraph V}
    (hnc : ¬ G.Colorable 2) : ∃ (u : V) (w : G.Walk u u), Odd w.length := by
  classical
  let col : V → Fin 2 := fun x ↦
    if ∃ p : G.Walk (G.connectedComponentMk x).out x, Even p.length then 0 else 1
  have hbad : ¬ (∀ ⦃x y : V⦄, G.Adj x y → col x ≠ col y) :=
    fun hvalid ↦ hnc ⟨⟨col, fun {_ _} hadj ↦ hvalid hadj⟩⟩
  push Not at hbad
  obtain ⟨x, y, hadj, heq⟩ := hbad
  have hcc : G.connectedComponentMk x = G.connectedComponentMk y :=
    SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
  let u : V := (G.connectedComponentMk x).out
  have hux : G.Reachable u x :=
    SimpleGraph.ConnectedComponent.eq.mp (Quot.out_eq (G.connectedComponentMk x))
  have huy : G.Reachable u y :=
    SimpleGraph.ConnectedComponent.eq.mp (hcc ▸ Quot.out_eq (G.connectedComponentMk x))
  by_cases hx : ∃ p : G.Walk u x, Even p.length
  · have hy : ∃ q : G.Walk u y, Even q.length := by
      by_contra hny
      have hcx : col x = 0 := by simp [col, u, hx]
      have hcy : col y = 1 := by dsimp [col]; rw [← hcc]; simp [u, hny]
      exact Fin.zero_ne_one (hcx ▸ heq.trans hcy)
    obtain ⟨px, a, ha⟩ := hx; obtain ⟨qy, b, hb⟩ := hy
    refine ⟨u, (px.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).append qy.reverse,
      a + b, ?_⟩
    simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, ha, hb]; ring
  · have hy : ¬ ∃ q : G.Walk u y, Even q.length := fun hy ↦ by
      have hcx : col x = 1 := by simp [col, u, hx]
      have hcy : col y = 0 := by dsimp [col]; rw [← hcc]; simp [u, hy]
      exact Fin.zero_ne_one (hcy ▸ heq.symm.trans hcx)
    obtain ⟨px⟩ := hux; obtain ⟨qy⟩ := huy
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp fun he ↦ hx ⟨px, he⟩
    obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp fun he ↦ hy ⟨qy, he⟩
    refine ⟨u, (px.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).append qy.reverse,
      a + b + 1, ?_⟩
    simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, ha, hb]; ring

/-- Szekeres's monochromatic odd-cycle lemma: any symmetric $m$-coloring of the pairs of a
$(2^m + 1)$-element set contains a monochromatic closed odd walk of length $2r + 1 \ge 3$ whose
consecutive vertices are distinct. -/
theorem exists_monochromatic_odd_cycle :
    ∀ (m : ℕ) (c : Fin (2 ^ m + 1) → Fin (2 ^ m + 1) → Fin m),
      (∀ i j, c i j = c j i) →
      ∃ (k : Fin m) (r : ℕ) (_ : 1 ≤ r) (v : Fin (2 * r + 1) → Fin (2 ^ m + 1)),
        ∀ t : Fin (2 * r + 1),
          let t' : Fin (2 * r + 1) := ⟨(t.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩
          v t ≠ v t' ∧ c (v t) (v t') = k := by
  intro m
  induction m with
  | zero => intro c _; exact Fin.elim0 (c 0 0)
  | succ m ih =>
    classical
    intro c hsymm
    let G : SimpleGraph (Fin (2 ^ (m + 1) + 1)) :=
      { Adj := fun x y ↦ x ≠ y ∧ c x y = Fin.last m
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hsymm _ _ ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    by_cases hcol : G.Colorable 2
    · obtain ⟨col⟩ := hcol
      let S₀ : Finset (Fin (2 ^ (m + 1) + 1)) := Finset.univ.filter fun x ↦ col x = 0
      let S₁ : Finset (Fin (2 ^ (m + 1) + 1)) := Finset.univ.filter fun x ↦ col x = 1
      have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦
        Fin.zero_ne_one (h0.symm.trans h1)
      have hunion : S₀ ∪ S₁ = Finset.univ := by
        ext x
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases col x with ⟨_ | _ | k, hk⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      have hsum : S₀.card + S₁.card = 2 ^ (m + 1) + 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      have hexS : ∃ (b : Fin 2) (S : Finset (Fin (2 ^ (m + 1) + 1))),
          (∀ x ∈ S, col x = b) ∧ 2 ^ m + 1 ≤ S.card := by
        by_cases h0 : 2 ^ m + 1 ≤ S₀.card
        · exact ⟨0, S₀, fun _ hx ↦ (Finset.mem_filter.mp hx).2, h0⟩
        · refine ⟨1, S₁, fun _ hx ↦ (Finset.mem_filter.mp hx).2, ?_⟩
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          omega
      obtain ⟨b, S, hbS, hScard⟩ := hexS
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
      let emb : Fin (2 ^ m + 1) ≃ T := (T.equivFin.trans (Equiv.cast (congr_arg Fin hTcard))).symm
      have hemb_not_last : ∀ i j : Fin (2 ^ m + 1), i ≠ j →
          c (emb i).1 (emb j).1 ≠ Fin.last m := fun i j hij hlast ↦
        col.valid ⟨fun h ↦ hij (emb.injective (Subtype.ext h)), hlast⟩
          ((hbS _ (hTS (emb i).2)).trans (hbS _ (hTS (emb j).2)).symm)
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have h01 : (0 : Fin (2 ^ 0 + 1)) ≠ 1 := by decide
        have heq0 : c (emb 0).1 (emb 1).1 = Fin.last 0 := by
          ext; have h := (c (emb 0).1 (emb 1).1).2; simp [Fin.last]
        exact absurd heq0 (hemb_not_last 0 1 h01)
      · let c' : Fin (2 ^ m + 1) → Fin (2 ^ m + 1) → Fin m := fun i j ↦
          if h : i = j then ⟨0, hmpos⟩
          else ⟨(c (emb i).1 (emb j).1).val,
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (c (emb i).1 (emb j).1).2)
              fun hv ↦ hemb_not_last i j h (Fin.ext hv)⟩
        have hc'_symm : ∀ i j, c' i j = c' j i := fun i j ↦ by
          by_cases hij : i = j
          · subst hij; rfl
          · simp [c', hij, Ne.symm hij, hsymm (emb i).1 (emb j).1]
        obtain ⟨k, r, hr, v, hv⟩ := ih c' hc'_symm
        refine ⟨k.castSucc, r, hr, fun t ↦ (emb (v t)).1, fun t ↦ ?_⟩
        obtain ⟨hne, hck⟩ := hv t
        simp only [c', hne, ↓reduceDIte] at hck
        exact ⟨fun h ↦ hne (emb.injective (Subtype.ext h)),
          Fin.ext (by simpa [Fin.castSucc] using congr_arg Fin.val hck)⟩
    · obtain ⟨u, w, r, hrlen⟩ := exists_odd_closed_walk_of_not_colorable_two hcol
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · exfalso
          cases w with
          | nil => simp at hrlen
          | @cons _ _ _ hadj w' =>
            have h0 : w'.length = 0 := by simpa using hrlen
            cases w' with
            | nil => exact absurd hadj (G.loopless.irrefl u)
            | cons _ _ => simp at h0
        · exact hpos
      refine ⟨Fin.last m, r, hr1, fun t ↦ w.getVert t.val, fun t ↦ ?_⟩
      have hadj : G.Adj (w.getVert t.val) (w.getVert (t.val + 1)) :=
        w.adj_getVert_succ (hrlen.symm ▸ t.2)
      have hwrap : w.getVert ((t.val + 1) % (2 * r + 1)) = w.getVert (t.val + 1) := by
        by_cases hlast : t.val + 1 = 2 * r + 1
        · rw [hlast, Nat.mod_self, w.getVert_zero, ← hrlen, w.getVert_length]
        · rw [Nat.mod_eq_of_lt (by omega)]
      change G.Adj (w.getVert t.val) (w.getVert ((t.val + 1) % (2 * r + 1)))
      rwa [hwrap]

private theorem exists_consecutive_eq_bool_cycle {r : ℕ} (s : Fin (2 * r + 1) → Bool) :
    ∃ t : Fin (2 * r + 1),
      s t = s ⟨(t.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ := by
  by_contra h; push Not at h
  have halt : ∀ t : Fin (2 * r + 1),
      s ⟨(t.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ = !s t := fun t ↦ by
    have hne := h t
    cases hs : s t <;>
      cases hs' : s ⟨(t.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩ <;> simp_all
  have hparity : ∀ k : ℕ, (hk : k < 2 * r + 1) →
      s ⟨k, hk⟩ = if k % 2 = 0 then s 0 else !s 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hstep := halt ⟨k, by omega⟩
      simp only [Nat.mod_eq_of_lt hk] at hstep
      rw [hstep, ih (by omega)]
      split_ifs with he ho he'
      · omega
      · simp
      · simp
      · omega
  have hend := halt ⟨2 * r, by omega⟩
  simp only [Nat.mod_self] at hend
  rw [hparity (2 * r) (by omega), ite_eq_left_iff.mpr fun hmod ↦ absurd (by omega) hmod] at hend
  cases s 0 <;> simp at hend

/-- If $L$ covers all undirected lines in $\mathbb{R}^d$ within angle $< \rho / 2$ ($\rho < \pi$),
then every finite subset $P \subset \mathbb{R}^d$ of cardinality $|P| \ge 2^{|L|} + 1$ contains
three distinct points $x, y, z \in P$ with $\angle xyz > \pi - \rho$. -/
theorem exists_triple_angle_gt_of_line_cover {d : ℕ} {ρ : ℝ} (hρπ : ρ < Real.pi)
    {L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d)))}
    (hcover : ∀ l : Projectivization ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ l₀ ∈ L, Projectivization.quantumAngle l l₀ < ρ / 2)
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : 2 ^ L.card + 1 ≤ P.card) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ≠ y ∧ z ≠ y ∧ x ≠ z ∧
      Real.pi - ρ < InnerProductGeometry.angle (x - y) (z - y) := by
  classical
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hP
  let m : ℕ := L.card
  let pEmb : Fin (2 ^ m + 1) ≃ Q := (Q.equivFin.trans (Equiv.cast (congr_arg Fin hQcard))).symm
  let lEmb : Fin m ≃ L := L.equivFin.symm
  have hm_pos : 0 < m := by
    have h1lt : 1 < 2 ^ m + 1 := Nat.succ_lt_succ Nat.one_le_two_pow
    have h01 : (0 : Fin (2 ^ m + 1)) ≠ ⟨1, h1lt⟩ := by simp [Fin.ext_iff]
    have hne : (pEmb 0 : EuclideanSpace ℝ (Fin d)) ≠ (pEmb ⟨1, h1lt⟩).1 :=
      fun h ↦ h01 (pEmb.injective (Subtype.ext h))
    obtain ⟨l₀, hl₀, -⟩ :=
      hcover (Projectivization.mk ℝ ((pEmb 0).1 - (pEmb ⟨1, h1lt⟩).1) (sub_ne_zero.mpr hne))
    exact Finset.card_pos.mpr ⟨l₀, hl₀⟩
  have hpair_color : ∀ i j : Fin (2 ^ m + 1), (hij : i ≠ j) →
      ∃ k : Fin m,
        Projectivization.quantumAngle
          (Projectivization.mk ℝ ((pEmb j).1 - (pEmb i).1)
            (sub_ne_zero.mpr fun h ↦ hij (pEmb.injective (Subtype.ext h.symm))))
          (lEmb k).1 < ρ / 2 := by
    intro i j hij
    obtain ⟨l₀, hl₀, hlt⟩ := hcover (Projectivization.mk ℝ ((pEmb j).1 - (pEmb i).1)
      (sub_ne_zero.mpr fun h ↦ hij (pEmb.injective (Subtype.ext h.symm))))
    exact ⟨lEmb.symm ⟨l₀, hl₀⟩, by simpa using hlt⟩
  let rawColor : ∀ i j : Fin (2 ^ m + 1), i < j → Fin m :=
    fun i j hij ↦ Classical.choose (hpair_color i j hij.ne)
  let c : Fin (2 ^ m + 1) → Fin (2 ^ m + 1) → Fin m := fun i j ↦
    if hij : i < j then rawColor i j hij
    else if hji : j < i then rawColor j i hji
    else ⟨0, hm_pos⟩
  have hc_symm : ∀ i j, c i j = c j i := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [c, hij, asymm hij]
    · simp [c]
    · simp [c, hji, asymm hji]
  have hc_angle : ∀ i j : Fin (2 ^ m + 1), (hij : i ≠ j) →
      Projectivization.quantumAngle
        (Projectivization.mk ℝ ((pEmb j).1 - (pEmb i).1)
          (sub_ne_zero.mpr fun h ↦ hij (pEmb.injective (Subtype.ext h.symm))))
        (lEmb (c i j)).1 < ρ / 2 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simpa [c, hlt] using Classical.choose_spec (hpair_color i j hlt.ne)
    · have hmk_eq : Projectivization.mk ℝ ((pEmb j).1 - (pEmb i).1)
          (sub_ne_zero.mpr fun h ↦ hij (pEmb.injective (Subtype.ext h.symm))) =
          Projectivization.mk ℝ ((pEmb i).1 - (pEmb j).1)
            (sub_ne_zero.mpr fun h ↦ hij.symm (pEmb.injective (Subtype.ext h.symm))) :=
        (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨-1, by simp⟩
      rw [hmk_eq]
      simpa [c, asymm hgt, hgt] using Classical.choose_spec (hpair_color j i hgt.ne)
  obtain ⟨k, r, _, v, hv⟩ := exists_monochromatic_odd_cycle m c hc_symm
  let l₀ : Projectivization ℝ (EuclideanSpace ℝ (Fin d)) := (lEmb k).1
  let u₀ : EuclideanSpace ℝ (Fin d) := ‖l₀.rep‖⁻¹ • l₀.rep
  have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm l₀.rep_ne_zero
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hl₀_mk : l₀ = Projectivization.mk ℝ u₀ hu₀_ne := by
    conv_lhs => rw [← l₀.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
      ⟨‖l₀.rep‖, smul_inv_smul₀ (norm_ne_zero_iff.mpr l₀.rep_ne_zero) _⟩
  let q : Fin (2 * r + 1) → EuclideanSpace ℝ (Fin d) := fun t ↦ (pEmb (v t)).1
  let nxt : Fin (2 * r + 1) → Fin (2 * r + 1) :=
    fun t ↦ ⟨(t.val + 1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩
  have hstep_angle : ∀ t : Fin (2 * r + 1), q t ≠ q (nxt t) ∧
      min (InnerProductGeometry.angle (q (nxt t) - q t) u₀)
        (InnerProductGeometry.angle (q (nxt t) - q t) (-u₀)) < ρ / 2 := fun t ↦ by
    obtain ⟨hvne, hvc⟩ := hv t
    refine ⟨fun h ↦ hvne (pEmb.injective (Subtype.ext h)), ?_⟩
    have hang := hc_angle (v t) (v (nxt t)) hvne
    rw [hvc] at hang; change Projectivization.quantumAngle _ l₀ < ρ / 2 at hang
    rwa [hl₀_mk, quantumAngle_mk_eq_min_angle] at hang
  have hinner_ne : ∀ t : Fin (2 * r + 1), ⟪q (nxt t) - q t, u₀⟫ ≠ 0 := fun t h0 ↦ by
    have hang := (hstep_angle t).2
    rw [InnerProductGeometry.angle_neg_right,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp h0,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, min_self] at hang
    linarith
  let posSign : Fin (2 * r + 1) → Bool := fun t ↦ decide (0 < ⟪q (nxt t) - q t, u₀⟫)
  obtain ⟨t, htsign⟩ := exists_consecutive_eq_bool_cycle posSign
  let x := q t; let y := q (nxt t); let z := q (nxt (nxt t))
  have hxP : x ∈ P := hQP (pEmb (v t)).2
  have hyP : y ∈ P := hQP (pEmb (v (nxt t))).2
  have hzP : z ∈ P := hQP (pEmb (v (nxt (nxt t)))).2
  have hxy : x ≠ y := (hstep_angle t).1
  have hyz : y ≠ z := (hstep_angle (nxt t)).1
  have hangle_dir : ∀ w : EuclideanSpace ℝ (Fin d),
      min (InnerProductGeometry.angle w u₀) (InnerProductGeometry.angle w (-u₀)) < ρ / 2 →
      0 < ⟪w, u₀⟫ → InnerProductGeometry.angle w u₀ < ρ / 2 := fun w hmin hwpos ↦ by
    have hle : InnerProductGeometry.angle w u₀ ≤ Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      linarith [InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mpr hgt]
    rwa [InnerProductGeometry.angle_neg_right, min_eq_left (by linarith)] at hmin
  by_cases hs : posSign t = true
  · have h1pos : 0 < ⟪y - x, u₀⟫ := of_decide_eq_true hs
    have h2pos : 0 < ⟪z - y, u₀⟫ := of_decide_eq_true (htsign.symm.trans hs)
    have hxz : x ≠ z := fun hxz_eq ↦ by
      have hsum : 0 < ⟪(y - x) + (z - y), u₀⟫ := by rw [inner_add_left]; linarith
      rw [show (y - x) + (z - y) = z - x by abel, hxz_eq, sub_self, inner_zero_left] at hsum
      exact lt_irrefl 0 hsum
    have ha1 := hangle_dir (y - x) (hstep_angle t).2 h1pos
    have ha2 := hangle_dir (z - y) (hstep_angle (nxt t)).2 h2pos
    have htri := InnerProductGeometry.angle_le_angle_add_angle (y - x) u₀ (z - y)
    rw [InnerProductGeometry.angle_comm u₀ (z - y)] at htri
    have hsupp : InnerProductGeometry.angle (x - y) (z - y) =
        Real.pi - InnerProductGeometry.angle (y - x) (z - y) := by
      rw [show x - y = -(y - x) by abel, InnerProductGeometry.angle_neg_left]
    exact ⟨x, hxP, y, hyP, z, hzP, hxy, hyz.symm, hxz, by linarith⟩
  · have hs_f : posSign t = false := Bool.eq_false_iff.mpr hs
    have h1neg : ⟪y - x, u₀⟫ < 0 :=
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hs_f)) (hinner_ne t)
    have h2neg : ⟪z - y, u₀⟫ < 0 :=
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (htsign.symm.trans hs_f))) (hinner_ne (nxt t))
    have hxz : x ≠ z := fun hxz_eq ↦ by
      have hsum : ⟪(y - x) + (z - y), u₀⟫ < 0 := by rw [inner_add_left]; linarith
      rw [show (y - x) + (z - y) = z - x by abel, hxz_eq, sub_self, inner_zero_left] at hsum
      exact lt_irrefl 0 hsum
    have hmin_flip : ∀ w : EuclideanSpace ℝ (Fin d),
        min (InnerProductGeometry.angle (-w) u₀) (InnerProductGeometry.angle (-w) (-u₀)) < ρ / 2 →
        min (InnerProductGeometry.angle w u₀) (InnerProductGeometry.angle w (-u₀)) < ρ / 2 := by
      intro w hw
      have h1 : InnerProductGeometry.angle (-w) u₀ = InnerProductGeometry.angle w (-u₀) := by
        rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_right]
      have h2 : InnerProductGeometry.angle (-w) (-u₀) = InnerProductGeometry.angle w u₀ :=
        InnerProductGeometry.angle_neg_neg w u₀
      rwa [h1, h2, min_comm] at hw
    have ha1 := hangle_dir (x - y) (hmin_flip (x - y) (by simpa [x, y] using (hstep_angle t).2))
      (by rw [show x - y = -(y - x) by abel, inner_neg_left]; linarith)
    have ha2 := hangle_dir (y - z)
      (hmin_flip (y - z) (by simpa [y, z] using (hstep_angle (nxt t)).2))
      (by rw [show y - z = -(z - y) by abel, inner_neg_left]; linarith)
    have htri := InnerProductGeometry.angle_le_angle_add_angle (x - y) u₀ (y - z)
    rw [InnerProductGeometry.angle_comm u₀ (y - z)] at htri
    have hsupp : InnerProductGeometry.angle (x - y) (z - y) =
        Real.pi - InnerProductGeometry.angle (x - y) (y - z) := by
      rw [show z - y = -(y - z) by abel, InnerProductGeometry.angle_neg_right]
    exact ⟨x, hxP, y, hyP, z, hzP, hxy, hyz.symm, hxz, by linarith⟩

/-- Minimax-angle lower bound from a line covering: if $L$ covers $\mathbb{P}_{\mathbb{R}}
(\mathbb{R}^d)$ ($d \ge 1$) within angle $< \rho / 2$ ($\rho < \pi$), then $\pi - \rho \le
\alpha_d(n)$ for all $n \ge 2^{|L|} + 1$. -/
theorem pi_sub_le_minimaxAngle_of_line_cover {d n : ℕ} (hd : 1 ≤ d) {ρ : ℝ}
    (hρπ : ρ < Real.pi)
    {L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d)))}
    (hcover : ∀ l : Projectivization ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ l₀ ∈ L, Projectivization.quantumAngle l l₀ < ρ / 2)
    (hn : 2 ^ L.card + 1 ≤ n) :
    Real.pi - ρ ≤ minimaxAngle d n := by
  let i₀ : Fin d := ⟨0, hd⟩
  let P₀ : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.range n).image fun k : ℕ ↦ EuclideanSpace.single i₀ (k : ℝ)
  have hP₀ : P₀.card = n := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simpa [PiLp.single_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hab
  rw [minimaxAngle_def]
  refine le_csInf ⟨angleBound (P₀ : Set (EuclideanSpace ℝ (Fin d))), ⟨P₀, hP₀, rfl⟩⟩ ?_
  rintro _ ⟨P, hPcard, rfl⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzy, -, hang⟩ :=
    exists_triple_angle_gt_of_line_cover hρπ hcover (hPcard ▸ hn)
  exact hang.le.trans (angle_le_angleBound hx hy hz hxy hzy)

/-! ### Stretched-hypercube construction and packing step -/

private theorem geom_sum_lt_pow_div {R : ℝ} (hR : 1 < R) (k : ℕ) :
    ∑ j ∈ Finset.range k, R ^ j ≤ R ^ k / (R - 1) := by
  rw [le_div_iff₀ (sub_pos.mpr hR)]
  linarith [geom_sum_mul R k]

private theorem norm_normalize_perturbation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w e : V} {ε : ℝ} (hw : ‖w‖ = 1) (he : ‖e‖ ≤ ε) (hε : ε ≤ 1 / 2) :
    ‖(‖w + e‖)⁻¹ • (w + e) - w‖ ≤ 4 * ε := by
  have hnorm_ge : 1 - ε ≤ ‖w + e‖ := by
    have h := norm_sub_norm_le w (-e); rw [norm_neg, sub_neg_eq_add, hw] at h; linarith
  have hpos : 0 < ‖w + e‖ := by linarith
  have hdiff : (‖w + e‖)⁻¹ • (w + e) - w = (‖w + e‖)⁻¹ • (e + (1 - ‖w + e‖) • w) := by
    rw [smul_add, smul_add, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hpos.ne', sub_smul,
      one_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  have htri : ‖e + (1 - ‖w + e‖) • w‖ ≤ ‖e‖ + |1 - ‖w + e‖| :=
    (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, hw, mul_one])
  have habs : |1 - ‖w + e‖| ≤ ‖e‖ := by
    rw [abs_sub_comm, ← hw]; exact (abs_norm_sub_norm_le (w + e) w).trans_eq (by simp)
  have h4 : 2 * ε ≤ 4 * ε * ‖w + e‖ := by
    nlinarith [show 0 ≤ ε from (norm_nonneg e).trans he]
  linarith

/-- Given $m$ undirected lines in $\mathbb{R}^d$ whose pairwise angles all exceed $\rho \in (0,
\pi / 2)$, the stretched-hypercube construction yields $\alpha_d(2^m) \le \pi - \rho$. -/
theorem minimaxAngle_two_pow_le_of_line_packing {d m : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ < Real.pi / 2)
    {L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d)))}
    (hpack : ∀ ⦃l₁ l₂⦄, l₁ ∈ L → l₂ ∈ L → l₁ ≠ l₂ → ρ < Projectivization.quantumAngle l₁ l₂)
    (hm : m ≤ L.card) :
    minimaxAngle d (2 ^ m) ≤ Real.pi - ρ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [pow_zero, minimaxAngle_eq_zero_of_le_two d (by decide)]; linarith [Real.pi_pos]
  obtain ⟨M, hML, hMcard⟩ := Finset.exists_subset_card_eq hm
  let lEmb : Fin m ≃ M := (M.equivFin.trans (Equiv.cast (congr_arg Fin hMcard))).symm
  let u : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ ‖(lEmb j).1.rep‖⁻¹ • (lEmb j).1.rep
  have hu_norm : ∀ j : Fin m, ‖u j‖ = 1 := fun j ↦ norm_smul_inv_norm (lEmb j).1.rep_ne_zero
  have hu_inner : ∀ i k : Fin m, i ≠ k → |⟪u i, u k⟫| < Real.cos ρ := by
    intro i k hik
    have hang := hpack (hML (lEmb i).2) (hML (lEmb k).2)
      fun h ↦ hik (lEmb.injective (Subtype.ext h))
    have hmk : ∀ j : Fin m, (lEmb j).1 = Projectivization.mk ℝ (u j)
        (fun h ↦ by have := hu_norm j; rw [h, norm_zero] at this; norm_num at this) := fun j ↦ by
      conv_lhs => rw [← (lEmb j).1.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
        ⟨‖(lEmb j).1.rep‖, smul_inv_smul₀ (norm_ne_zero_iff.mpr (lEmb j).1.rep_ne_zero) _⟩
    rw [hmk i, hmk k, Projectivization.quantumAngle_mk, Real.norm_eq_abs, hu_norm i,
      hu_norm k, mul_one, div_one] at hang
    by_contra hge; push Not at hge
    have harccos := Real.arccos_le_arccos hge
    rw [Real.arccos_cos hρ0.le (by linarith)] at harccos; linarith
  let z₀ : Fin m := ⟨0, hmpos⟩
  let pairFn : Fin m × Fin m → ℝ := fun p ↦ if p.1 = p.2 then 0 else |⟪u p.1, u p.2⟫|
  have huniv_ne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨(z₀, z₀), Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.sup' huniv_ne pairFn
  have hc₀_nonneg : 0 ≤ c₀ := by
    simpa [pairFn] using Finset.le_sup' pairFn (Finset.mem_univ (z₀, z₀))
  have hc₀_lt : c₀ < Real.cos ρ := by
    rw [Finset.sup'_lt_iff]; rintro ⟨i, k⟩ _; dsimp [pairFn]
    split_ifs with hik
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hρ2⟩
    · exact hu_inner i k hik
  have hc₀_ge : ∀ i k : Fin m, i ≠ k → |⟪u i, u k⟫| ≤ c₀ := fun i k hik ↦ by
    simpa [pairFn, hik] using Finset.le_sup' pairFn (Finset.mem_univ (i, k))
  let δ : ℝ := Real.cos ρ - c₀
  have hδ : 0 < δ := sub_pos.mpr hc₀_lt
  let R : ℝ := 3 + 16 / δ
  have hR1 : 1 < R := by dsimp [R]; linarith [show 0 < 16 / δ by positivity]
  let ε : ℝ := 1 / (R - 1)
  have hε_half : ε ≤ 1 / 2 := by
    dsimp [ε, R]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (0 : ℝ) ≤ 16 / δ by positivity]
  have hε_δ : 8 * ε ≤ δ := by
    dsimp [ε, R]; rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hmul : (2 + 16 / δ) * δ = 2 * δ + 16 := by field_simp
    nlinarith
  let pts : (Fin m → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun b ↦ ∑ j : Fin m, (if b j then R ^ (j : ℕ) else 0) • u j
  have hdecomp : ∀ b₁ b₂ : Fin m → Bool, b₁ ≠ b₂ →
      ∃ (j₀ : Fin m) (s : ℝ) (e : EuclideanSpace ℝ (Fin d)),
        (b₁ j₀ ≠ b₂ j₀) ∧ (∀ j : Fin m, j₀ < j → b₁ j = b₂ j) ∧
        s = (if b₁ j₀ then 1 else -1) ∧ |s| = 1 ∧ ‖e‖ ≤ ε ∧
        pts b₁ - pts b₂ = R ^ (j₀ : ℕ) • (s • u j₀ + e) := by
    intro b₁ b₂ hne
    let D : Finset (Fin m) := Finset.univ.filter fun j ↦ b₁ j ≠ b₂ j
    have hDne : D.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hne; funext j
      by_contra hbj
      have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩
      rw [hemp] at hjD; exact Finset.notMem_empty j hjD
    let j₀ : Fin m := D.max' hDne
    have hj₀_diff : b₁ j₀ ≠ b₂ j₀ := (Finset.mem_filter.mp (Finset.max'_mem D hDne)).2
    have hj₀_max : ∀ j : Fin m, j₀ < j → b₁ j = b₂ j := fun j hj ↦ by
      by_contra hdiff
      exact not_le_of_gt hj (Finset.le_max' D j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdiff⟩))
    let s : ℝ := if b₁ j₀ then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    let coef : Fin m → ℝ := fun j ↦ (if b₁ j then 1 else 0) - (if b₂ j then 1 else 0)
    have hcoef_j₀ : coef j₀ = s := by
      dsimp [coef, s]; cases hb₁ : b₁ j₀ <;> cases hb₂ : b₂ j₀ <;> simp_all
    let Slt : Finset (Fin m) := Finset.univ.filter fun j ↦ j < j₀
    let e : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Slt, (coef j * R ^ (j : ℕ) / R ^ (j₀ : ℕ)) • u j
    refine ⟨j₀, s, e, hj₀_diff, hj₀_max, rfl, hs_abs, ?_, ?_⟩
    · have hR0 : 0 < R := zero_lt_one.trans hR1
      have hpow_pos : 0 < R ^ (j₀ : ℕ) := pow_pos hR0 _
      calc ‖e‖
        _ ≤ ∑ j ∈ Slt, ‖(coef j * R ^ (j : ℕ) / R ^ (j₀ : ℕ)) • u j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Slt, R ^ (j : ℕ) / R ^ (j₀ : ℕ) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, hu_norm j, mul_one, abs_div, abs_mul,
            abs_of_pos (pow_pos hR0 _), abs_of_pos hpow_pos]
          have hc_le : |coef j| ≤ 1 := by dsimp [coef]; cases b₁ j <;> cases b₂ j <;> norm_num
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hc_le) hpow_pos.le
        _ = (∑ t ∈ Slt.image Fin.val, R ^ t) / R ^ (j₀ : ℕ) := by
          rw [Finset.sum_div, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h]
        _ ≤ (∑ t ∈ Finset.range (j₀ : ℕ), R ^ t) / R ^ (j₀ : ℕ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht ↦ by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            fun _ _ _ ↦ pow_nonneg hR0.le _) hpow_pos.le
        _ ≤ (R ^ (j₀ : ℕ) / (R - 1)) / R ^ (j₀ : ℕ) :=
          div_le_div_of_nonneg_right (geom_sum_lt_pow_div hR1 j₀) hpow_pos.le
        _ = ε := by dsimp [ε]; rw [div_right_comm, div_self hpow_pos.ne']
    · have hpow_ne : R ^ (j₀ : ℕ) ≠ 0 := (pow_pos (zero_lt_one.trans hR1) _).ne'
      calc pts b₁ - pts b₂
        _ = ∑ j : Fin m, (coef j * R ^ (j : ℕ)) • u j := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sub_smul]; congr 1; dsimp [coef]; cases b₁ j <;> cases b₂ j <;> simp
        _ = ∑ j ∈ insert j₀ Slt, (coef j * R ^ (j : ℕ)) • u j := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_insert, Slt, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or] at hj
          have hbe : b₁ j = b₂ j := by
            by_contra hdiff
            have hlt : j < j₀ :=
              (Finset.le_max' D j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdiff⟩)).lt_of_ne hj.1
            exact hj.2 hlt
          simp [coef, hbe]
        _ = (coef j₀ * R ^ (j₀ : ℕ)) • u j₀ + ∑ j ∈ Slt, (coef j * R ^ (j : ℕ)) • u j :=
          Finset.sum_insert (by simp [Slt])
        _ = R ^ (j₀ : ℕ) • (s • u j₀ + e) := by
          have ht1 : (coef j₀ * R ^ (j₀ : ℕ)) • u j₀ = R ^ (j₀ : ℕ) • (s • u j₀) := by
            rw [hcoef_j₀, mul_comm, mul_smul]
          have ht2 : ∑ j ∈ Slt, (coef j * R ^ (j : ℕ)) • u j = R ^ (j₀ : ℕ) • e := by
            symm
            change R ^ (j₀ : ℕ) • ∑ j ∈ Slt, (coef j * R ^ (j : ℕ) / R ^ (j₀ : ℕ)) • u j = _
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_smul, mul_div_cancel₀ _ hpow_ne]
          rw [ht1, ht2, ← smul_add]
  have hinj_pts : Function.Injective pts := fun b₁ b₂ heq ↦ by
    by_contra hne
    obtain ⟨j₀, s, e, -, -, -, hs_abs, he_le, hsub⟩ := hdecomp b₁ b₂ hne
    rw [heq, sub_self] at hsub
    have h0 : s • u j₀ + e = 0 := (smul_eq_zero.mp hsub.symm).resolve_left
      (pow_pos (by linarith) _).ne'
    have hnorm_su : ‖s • u j₀‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hs_abs, hu_norm, mul_one]
    have hge : 1 - ε ≤ ‖s • u j₀ + e‖ := by
      have h := norm_sub_norm_le (s • u j₀) (-e)
      rw [norm_neg, sub_neg_eq_add, hnorm_su] at h; linarith
    rw [h0, norm_zero] at hge; linarith
  let P : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image pts
  have hPcard : P.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hinj_pts, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  refine (minimaxAngle_le_angleBound hPcard).trans
    ((angleBound_le_iff_cos ⟨by linarith, by linarith⟩).mpr ?_)
  intro x hx y hy z hz hxy hzy
  obtain ⟨bx, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨by_, -, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨bz, -, rfl⟩ := Finset.mem_image.mp hz
  have hbxy : bx ≠ by_ := fun h ↦ hxy (congr_arg pts h)
  have hbzy : bz ≠ by_ := fun h ↦ hzy (congr_arg pts h)
  obtain ⟨j₁, s₁, e₁, hdiff₁, hmax₁, hs₁_def, hs₁_abs, he₁_le, hsub₁⟩ := hdecomp bx by_ hbxy
  obtain ⟨j₂, s₂, e₂, hdiff₂, hmax₂, hs₂_def, hs₂_abs, he₂_le, hsub₂⟩ := hdecomp bz by_ hbzy
  let w₁ := s₁ • u j₁; let w₂ := s₂ • u j₂
  have hw₁ : ‖w₁‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hs₁_abs, hu_norm, mul_one]
  have hw₂ : ‖w₂‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hs₂_abs, hu_norm, mul_one]
  have hnorm_unit : ∀ (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) (dvec : EuclideanSpace ℝ (Fin d)),
      dvec = R ^ (j : ℕ) • v → (‖dvec‖)⁻¹ • dvec = (‖v‖)⁻¹ • v := by
    intro j v dvec hdvec
    have hRpow : 0 < R ^ (j : ℕ) := pow_pos (by linarith) _
    rw [hdvec, norm_smul, Real.norm_eq_abs, abs_of_pos hRpow, mul_inv, smul_smul]
    congr 1
    field_simp [hRpow.ne']
  have hv₁_pos : 0 < ‖w₁ + e₁‖ := by
    have h := norm_sub_norm_le w₁ (-e₁); rw [norm_neg, sub_neg_eq_add, hw₁] at h; linarith
  have hv₂_pos : 0 < ‖w₂ + e₂‖ := by
    have h := norm_sub_norm_le w₂ (-e₂); rw [norm_neg, sub_neg_eq_add, hw₂] at h; linarith
  have hn₁ : (‖pts bx - pts by_‖)⁻¹ • (pts bx - pts by_) = (‖w₁ + e₁‖)⁻¹ • (w₁ + e₁) :=
    hnorm_unit j₁ (w₁ + e₁) (pts bx - pts by_) hsub₁
  have hn₂ : (‖pts bz - pts by_‖)⁻¹ • (pts bz - pts by_) = (‖w₂ + e₂‖)⁻¹ • (w₂ + e₂) :=
    hnorm_unit j₂ (w₂ + e₂) (pts bz - pts by_) hsub₂
  let a₁ := (‖w₁ + e₁‖)⁻¹ • (w₁ + e₁); let a₂ := (‖w₂ + e₂‖)⁻¹ • (w₂ + e₂)
  have ha₁_norm : ‖a₁‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hv₁_pos)
  have ha₂_norm : ‖a₂‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hv₂_pos)
  have hp₁ : ‖a₁ - w₁‖ ≤ 4 * ε := norm_normalize_perturbation hw₁ he₁_le hε_half
  have hp₂ : ‖a₂ - w₂‖ ≤ 4 * ε := norm_normalize_perturbation hw₂ he₂_le hε_half
  have hinner_diff : ⟪w₁, w₂⟫ - 8 * ε ≤ ⟪a₁, a₂⟫ := by
    have hsplit : ⟪a₁, a₂⟫ - ⟪w₁, w₂⟫ = ⟪a₁ - w₁, a₂⟫ + ⟪w₁, a₂ - w₂⟫ := by
      rw [inner_sub_left, inner_sub_right]; ring
    have hb₁ : |⟪a₁ - w₁, a₂⟫| ≤ 4 * ε :=
      (abs_real_inner_le_norm _ _).trans (by rw [ha₂_norm, mul_one]; exact hp₁)
    have hb₂ : |⟪w₁, a₂ - w₂⟫| ≤ 4 * ε :=
      (abs_real_inner_le_norm _ _).trans (by rw [hw₁, one_mul]; exact hp₂)
    linarith [(abs_le.mp hb₁).1, (abs_le.mp hb₂).1]
  have hw₁₂ : -c₀ ≤ ⟪w₁, w₂⟫ := by
    by_cases hj : j₁ = j₂
    · subst hj
      have hbxz : bx j₁ = bz j₁ := by
        cases hbx : bx j₁ <;> cases hby : by_ j₁ <;> cases hbz : bz j₁ <;> simp_all
      have hs_eq : s₁ = s₂ := by rw [hs₁_def, hs₂_def, hbxz]
      have h1 : ⟪w₁, w₂⟫ = 1 := by
        dsimp [w₁, w₂]; rw [← hs_eq, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, ← sq, ← sq_abs, hs₁_abs, one_pow]
      linarith
    · have habs : |⟪w₁, w₂⟫| ≤ c₀ := by
        dsimp [w₁, w₂]; rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
          hs₁_abs, hs₂_abs, one_mul, one_mul]
        exact hc₀_ge j₁ j₂ hj
      linarith [(abs_le.mp habs).1]
  rw [hn₁, hn₂, Real.cos_pi_sub]
  change -Real.cos ρ ≤ ⟪a₁, a₂⟫
  linarith

/-! ### Finite-size Erdős–Füredi bounds, profiles, and boundary counterexample -/

/-- **Finite-size Erdős–Füredi covering bound**: for $d \ge 2$, $n \ge 4$, and a line-covering
profile $C$ at $\bar\rho \in (0, \pi)$ satisfying $(C(\bar\rho) / \bar\rho)^{d-1} <
\lfloor \log_2(n - 1) \rfloor + 1$, one has
$\pi - \alpha_d(n) < C(\bar\rho) / (-1 + \log_2(n - 1))^{1/(d-1)}$. -/
theorem finite_size_erdos_furedi_covering {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n)
    {C : ℝ → ℝ} {ρbar : ℝ} (hCpos : 0 < C ρbar) (hC : IsLineCoveringProfile d C ρbar)
    (hrange : (C ρbar / ρbar) ^ (d - 1) < (Nat.floor (Real.logb 2 ((n : ℝ) - 1)) : ℝ) + 1) :
    Real.pi - minimaxAngle d n <
      C ρbar / (-1 + Real.logb 2 ((n : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨hρbar0, hρbarπ, hcov⟩ := (isLineCoveringProfile_def d C ρbar).mp hC
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := hd1_pos.ne'
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.logb 2 ((n : ℝ) - 1) := by
    have hgt2 : (2 : ℝ) < (n : ℝ) - 1 := by linarith
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hgt2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  let m : ℕ := Nat.floor (Real.logb 2 ((n : ℝ) - 1))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by norm_num; exact hlog_gt1.le)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have h2m_le : 2 ^ m + 1 ≤ n := by
    have hle : (2 : ℝ) ^ m ≤ (n : ℝ) - 1 := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))).trans_eq
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith))
    have hnat : 2 ^ m ≤ n - 1 := by
      exact_mod_cast (show (2 ^ m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by
        rwa [Nat.cast_sub (by omega), Nat.cast_one])
    omega
  have hm_gt : -1 + Real.logb 2 ((n : ℝ) - 1) < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.logb 2 ((n : ℝ) - 1))]
  let ρ₀ : ℝ := C ρbar / ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
  let ρ₁ : ℝ := C ρbar / (m : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
  have hρ₀_pos : 0 < ρ₀ := div_pos hCpos (Real.rpow_pos_of_pos (by positivity) _)
  have hρ₀_lt_bar : ρ₀ < ρbar := by
    have hq0 : 0 ≤ C ρbar / ρbar := div_nonneg hCpos.le hρbar0.le
    have h1 : C ρbar / ρbar < ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
      calc C ρbar / ρbar
        _ = ((C ρbar / ρbar) ^ (d - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, mul_inv_cancel₀ hd1_ne, Real.rpow_one]
        _ < ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (pow_nonneg hq0 _) hrange (inv_pos.mpr hd1_pos)
    rw [div_lt_iff₀ hρbar0] at h1
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr (by simpa [mul_comm] using h1)
  have hρ₀_lt_ρ₁ : ρ₀ < ρ₁ := div_lt_div_of_pos_left hCpos (Real.rpow_pos_of_pos hm_pos _)
    (Real.rpow_lt_rpow hm_pos.le (by linarith) (inv_pos.mpr hd1_pos))
  let ρ : ℝ := (ρ₀ + min ρbar ρ₁) / 2
  have hρ_gt_ρ₀ : ρ₀ < ρ := by dsimp [ρ]; linarith [lt_min hρ₀_lt_bar hρ₀_lt_ρ₁]
  have hρ_lt_min : ρ < min ρbar ρ₁ := by dsimp [ρ]; linarith [lt_min hρ₀_lt_bar hρ₀_lt_ρ₁]
  have hρ_gt0 : 0 < ρ := hρ₀_pos.trans hρ_gt_ρ₀
  have hρ_lt_bar : ρ < ρbar := hρ_lt_min.trans_le (min_le_left _ _)
  have hρ_lt_ρ₁ : ρ < ρ₁ := hρ_lt_min.trans_le (min_le_right _ _)
  obtain ⟨L, hLcard, hLcov⟩ := hcov ρ hρ_gt0 hρ_lt_bar
  have hpow_le : (C ρbar / ρ) ^ (d - 1) < (m : ℝ) + 1 := by
    have hdiv_lt : C ρbar / ρ < ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
      have h := (div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hρ_gt_ρ₀
      exact (div_lt_iff₀ hρ_gt0).mpr (by simpa [mul_comm] using h)
    calc (C ρbar / ρ) ^ (d - 1)
      _ = (C ρbar / ρ) ^ ((d - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ < (((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ^ ((d - 1 : ℕ) : ℝ) :=
        Real.rpow_lt_rpow (div_nonneg hCpos.le hρ_gt0.le) hdiv_lt hd1_pos
      _ = (m : ℝ) + 1 := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd1_ne, Real.rpow_one]
  have hLm : L.card ≤ m := by
    have hnat : L.card < m + 1 := by exact_mod_cast (hLcard.trans hpow_le)
    omega
  have hmin_ge := pi_sub_le_minimaxAngle_of_line_cover (by omega) (hρ_lt_bar.trans hρbarπ)
    hLcov ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hLm) 1).trans h2m_le)
  have hρ₁_lt_rhs : ρ₁ <
      C ρbar / (-1 + Real.logb 2 ((n : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
    div_lt_div_of_pos_left hCpos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_lt_rpow (by linarith) hm_gt (inv_pos.mpr hd1_pos))
  linarith

/-- Unconditional form of the finite-size Erdős–Füredi covering bound for all $n \ge 4$ whenever
$2\pi / 3 \le \bar\rho < \pi$. -/
theorem finite_size_erdos_furedi_covering_of_two_pi_div_three_le {d n : ℕ} (hd : 2 ≤ d)
    (hn : 4 ≤ n) {C : ℝ → ℝ} {ρbar : ℝ} (hCpos : 0 < C ρbar)
    (hρbar_ge : 2 * Real.pi / 3 ≤ ρbar) (hC : IsLineCoveringProfile d C ρbar) :
    Real.pi - minimaxAngle d n <
      C ρbar / (-1 + Real.logb 2 ((n : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
  by_cases hrange : (C ρbar / ρbar) ^ (d - 1) < (Nat.floor (Real.logb 2 ((n : ℝ) - 1)) : ℝ) + 1
  · exact finite_size_erdos_furedi_covering hd hn hCpos hC hrange
  · push Not at hrange
    obtain ⟨hρbar0, -, -⟩ := (isLineCoveringProfile_def d C ρbar).mp hC
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := hd1_pos.ne'
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_gt1 : 1 < Real.logb 2 ((n : ℝ) - 1) := by
      have hgt2 : (2 : ℝ) < (n : ℝ) - 1 := by linarith
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hgt2
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    let m : ℕ := Nat.floor (Real.logb 2 ((n : ℝ) - 1))
    have hdenom_lt : -1 + Real.logb 2 ((n : ℝ) - 1) < (m : ℝ) + 1 := by
      linarith [Nat.lt_floor_add_one (Real.logb 2 ((n : ℝ) - 1))]
    have hq0 : 0 ≤ C ρbar / ρbar := div_nonneg hCpos.le hρbar0.le
    have hq_ge : ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) ≤ C ρbar / ρbar := by
      calc ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
        _ ≤ ((C ρbar / ρbar) ^ (d - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hrange (inv_nonneg.mpr hd1_pos.le)
        _ = C ρbar / ρbar := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, mul_inv_cancel₀ hd1_ne, Real.rpow_one]
    have hC_ge : ρbar * ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) ≤ C ρbar := by
      linarith [(le_div_iff₀ hρbar0).mp hq_ge]
    have hrhs_gt : ρbar <
        C ρbar / (-1 + Real.logb 2 ((n : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have hrpow_lt : (-1 + Real.logb 2 ((n : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) <
          ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by linarith) hdenom_lt (inv_pos.mpr hd1_pos)
      have hmul : ρbar * (-1 + Real.logb 2 ((n : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) <
          ρbar * ((m : ℝ) + 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
        mul_lt_mul_of_pos_left hrpow_lt hρbar0
      linarith
    linarith [pi_div_three_le_minimaxAngle (d := d) (n := n) (by omega) (by omega)]

/-- **Finite-size Erdős–Füredi packing bound**: for $d \ge 2$, $n \ge 3$, and a line-packing
profile $c$ at $\bar\rho \in (0, \pi / 2)$ with $0 < c(\bar\rho)$ and
$(c(\bar\rho) / \bar\rho)^{d-1} < \lceil \log_2 n \rceil$, one has
$c(\bar\rho) / (1 + \log_2 n)^{1/(d-1)} < \pi - \alpha_d(n)$. -/
theorem finite_size_erdos_furedi_packing {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    {c : ℝ → ℝ} {ρbar : ℝ} (hcpos : 0 < c ρbar) (hc : IsLinePackingProfile d c ρbar)
    (hrange : (c ρbar / ρbar) ^ (d - 1) < (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ)) :
    c ρbar / (1 + Real.logb 2 (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) <
      Real.pi - minimaxAngle d n := by
  obtain ⟨hρbar0, hρbar2, hpack⟩ := (isLinePackingProfile_def d c ρbar).mp hc
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := hd1_pos.ne'
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.logb 2 (n : ℝ) := by
    have hgt2 : (2 : ℝ) < (n : ℝ) := by linarith
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hgt2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  let m : ℕ := Nat.ceil (Real.logb 2 (n : ℝ))
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt2
    have hm_le1 : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    linarith [Nat.le_ceil (Real.logb 2 (n : ℝ))]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    linarith
  have hn_le_2m : n ≤ 2 ^ m := by
    have hle : (n : ℝ) ≤ (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    exact_mod_cast hle
  have hm_lt : (m : ℝ) < 1 + Real.logb 2 (n : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.logb 2 (n : ℝ))]
  let ρ₀ : ℝ := c ρbar / (m : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
  let ρ₁ : ℝ := c ρbar / ((m : ℝ) - 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
  have hρ₀_pos : 0 < ρ₀ := div_pos hcpos (Real.rpow_pos_of_pos hm_pos _)
  have hρ₀_lt_bar : ρ₀ < ρbar := by
    have hq0 : 0 ≤ c ρbar / ρbar := div_nonneg hcpos.le hρbar0.le
    have h1 : c ρbar / ρbar < (m : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
      calc c ρbar / ρbar
        _ = ((c ρbar / ρbar) ^ (d - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, mul_inv_cancel₀ hd1_ne, Real.rpow_one]
        _ < (m : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (pow_nonneg hq0 _) hrange (inv_pos.mpr hd1_pos)
    rw [div_lt_iff₀ hρbar0] at h1
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)).mpr (by simpa [mul_comm] using h1)
  have hρ₀_lt_ρ₁ : ρ₀ < ρ₁ := div_lt_div_of_pos_left hcpos (Real.rpow_pos_of_pos hm1_pos _)
    (Real.rpow_lt_rpow hm1_pos.le (by linarith) (inv_pos.mpr hd1_pos))
  let ρ : ℝ := (ρ₀ + min ρbar ρ₁) / 2
  have hρ_gt_ρ₀ : ρ₀ < ρ := by dsimp [ρ]; linarith [lt_min hρ₀_lt_bar hρ₀_lt_ρ₁]
  have hρ_lt_min : ρ < min ρbar ρ₁ := by dsimp [ρ]; linarith [lt_min hρ₀_lt_bar hρ₀_lt_ρ₁]
  have hρ_pos : 0 < ρ := hρ₀_pos.trans hρ_gt_ρ₀
  have hρ_lt_bar : ρ < ρbar := hρ_lt_min.trans_le (min_le_left _ _)
  have hρ_lt_ρ₁ : ρ < ρ₁ := hρ_lt_min.trans_le (min_le_right _ _)
  obtain ⟨L, hLcard, hLpack⟩ := hpack ρ hρ_pos hρ_lt_bar
  have hpow_gt : (m : ℝ) - 1 < (c ρbar / ρ) ^ (d - 1) := by
    have hdiv_gt : ((m : ℝ) - 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹) < c ρbar / ρ := by
      have h := (lt_div_iff₀ (Real.rpow_pos_of_pos hm1_pos _)).mp hρ_lt_ρ₁
      exact (lt_div_iff₀ hρ_pos).mpr (by simpa [mul_comm] using h)
    calc (m : ℝ) - 1
      _ = (((m : ℝ) - 1) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ^ ((d - 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_mul hm1_pos.le, inv_mul_cancel₀ hd1_ne, Real.rpow_one]
      _ < (c ρbar / ρ) ^ ((d - 1 : ℕ) : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hdiv_gt hd1_pos
      _ = (c ρbar / ρ) ^ (d - 1) := Real.rpow_natCast _ _
  have hmL : m ≤ L.card := by
    have hgt : ((m - 1 : ℕ) : ℝ) < (L.card : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact hpow_gt.trans hLcard
    have hnat : m - 1 < L.card := by exact_mod_cast hgt
    omega
  have hmin_le : minimaxAngle d n ≤ Real.pi - ρ :=
    (minimaxAngle_mono (by omega) hn_le_2m).trans
      (minimaxAngle_two_pow_le_of_line_packing hρ_pos (hρ_lt_bar.trans hρbar2) hLpack hmL)
  have hlhs_lt_ρ₀ : c ρbar / (1 + Real.logb 2 (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) < ρ₀ :=
    div_lt_div_of_pos_left hcpos (Real.rpow_pos_of_pos hm_pos _)
      (Real.rpow_lt_rpow hm_pos.le hm_lt (inv_pos.mpr hd1_pos))
  linarith

/-- Logarithmic threshold version of `finite_size_erdos_furedi_packing`: if $(d - 1) \log_2
(c(\bar\rho) / \bar\rho) < \log_2(\log_2 n)$, then $c(\bar\rho) / (1 + \log_2 n)^{1/(d-1)} <
\pi - \alpha_d(n)$. -/
theorem finite_size_erdos_furedi_packing_of_logb {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    {c : ℝ → ℝ} {ρbar : ℝ} (hcpos : 0 < c ρbar) (hc : IsLinePackingProfile d c ρbar)
    (hlog : ((d - 1 : ℕ) : ℝ) * Real.logb 2 (c ρbar / ρbar) <
      Real.logb 2 (Real.logb 2 (n : ℝ))) :
    c ρbar / (1 + Real.logb 2 (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) <
      Real.pi - minimaxAngle d n := by
  refine finite_size_erdos_furedi_packing hd hn hcpos hc ?_
  obtain ⟨hρbar0, -, -⟩ := (isLinePackingProfile_def d c ρbar).mp hc
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hq_pos : 0 < c ρbar / ρbar := div_pos hcpos hρbar0
  have hrpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog
  rw [Real.rpow_logb (by norm_num) (by norm_num) hlogn_pos] at hrpow
  have hlhs : (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * Real.logb 2 (c ρbar / ρbar)) =
      (c ρbar / ρbar) ^ (d - 1) := by
    rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hq_pos, Real.rpow_natCast]
  rw [hlhs] at hrpow
  exact hrpow.trans_le (Nat.le_ceil _)

/-- Exponential upper bound on $N_d(\theta)$ from a line-covering profile: if $\pi - \bar\rho <
\theta < \pi$, then $N_d(\theta)$ is finite and satisfies
$(N_d(\theta).toNat : ℝ) < 1 + 2^{(C(\bar\rho)/(\pi - \theta))^{d-1} + 1}$. -/
theorem maxCardAngle_lt_of_isLineCoveringProfile {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ → ℝ} {ρbar θ : ℝ} (hCpos : 0 < C ρbar) (hC : IsLineCoveringProfile d C ρbar)
    (hθ0 : 0 ≤ θ) (hθ_gt : Real.pi - ρbar < θ) (hθ_lt : θ < Real.pi) :
    ∃ N : ℕ, maxCardAngle d θ = (N : ℕ∞) ∧
      (N : ℝ) < 1 + (2 : ℝ) ^ ((C ρbar / (Real.pi - θ)) ^ (d - 1) + 1) := by
  obtain ⟨hρbar0, hρbarπ, hcov⟩ := (isLineCoveringProfile_def d C ρbar).mp hC
  have hsub_pos : 0 < Real.pi - θ := sub_pos.mpr hθ_lt
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := hd1_pos.ne'
  let ρ : ℝ := (Real.pi - θ) / 2
  have hρ_pos : 0 < ρ := half_pos hsub_pos
  have hρ_lt : ρ < ρbar := (half_lt_self hsub_pos).trans (by linarith)
  obtain ⟨L, -, hLcov⟩ := hcov ρ hρ_pos hρ_lt
  have hnot_le : ¬ ((2 ^ L.card + 1 : ℕ) : ℕ∞) ≤ maxCardAngle d θ := by
    rw [le_maxCardAngle_iff (by omega) hθ0]
    have hge := pi_sub_le_minimaxAngle_of_line_cover (by omega) (hρ_lt.trans hρbarπ)
      hLcov le_rfl
    have hgt_θ : θ < Real.pi - ρ := by dsimp [ρ]; linarith
    linarith
  have hne_top : maxCardAngle d θ ≠ ⊤ := fun htop ↦ hnot_le (htop ▸ le_top)
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hne_top
  refine ⟨N, hN.symm, ?_⟩
  rcases le_or_gt N 3 with hN3 | hN4
  · have hN_le : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
    have hexp : (1 : ℝ) < (C ρbar / (Real.pi - θ)) ^ (d - 1) + 1 := by
      linarith [pow_pos (div_pos hCpos hsub_pos) (d - 1)]
    have hpow_gt2 : (2 : ℝ) < (2 : ℝ) ^ ((C ρbar / (Real.pi - θ)) ^ (d - 1) + 1) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
    linarith
  · have hmin_le : minimaxAngle d N ≤ θ :=
      (le_maxCardAngle_iff (by omega) hθ0).mp (hN ▸ le_rfl)
    have hn4 : 4 ≤ N := by omega
    have hn4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn4
    have hlog_gt1 : 1 < Real.logb 2 ((N : ℝ) - 1) := by
      have hgt2 : (2 : ℝ) < (N : ℝ) - 1 := by linarith
      have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hgt2
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    by_cases hrange : (C ρbar / ρbar) ^ (d - 1) < (Nat.floor (Real.logb 2 ((N : ℝ) - 1)) : ℝ) + 1
    · have hcov_bd := finite_size_erdos_furedi_covering hd hn4 hCpos hC hrange
      have hlt_div : Real.pi - θ <
          C ρbar / (-1 + Real.logb 2 ((N : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
        (sub_le_sub_left hmin_le Real.pi).trans_lt hcov_bd
      have hd_pos : 0 < (-1 + Real.logb 2 ((N : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (by linarith) _
      have hrpow_lt : (-1 + Real.logb 2 ((N : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) <
          C ρbar / (Real.pi - θ) := by
        have h := (lt_div_iff₀ hd_pos).mp hlt_div
        exact (lt_div_iff₀ hsub_pos).mpr (by simpa [mul_comm] using h)
      have hexp_lt : -1 + Real.logb 2 ((N : ℝ) - 1) < (C ρbar / (Real.pi - θ)) ^ (d - 1) := by
        calc -1 + Real.logb 2 ((N : ℝ) - 1)
          _ = ((-1 + Real.logb 2 ((N : ℝ) - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ^ ((d - 1 : ℕ) : ℝ) := by
            rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hd1_ne, Real.rpow_one]
          _ < (C ρbar / (Real.pi - θ)) ^ ((d - 1 : ℕ) : ℝ) :=
            Real.rpow_lt_rpow hd_pos.le hrpow_lt hd1_pos
          _ = (C ρbar / (Real.pi - θ)) ^ (d - 1) := Real.rpow_natCast _ _
      have h2pow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (show Real.logb 2 ((N : ℝ) - 1) < (C ρbar / (Real.pi - θ)) ^ (d - 1) + 1 by linarith)
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2pow
      linarith
    · push Not at hrange
      have hfloor_lt : Real.logb 2 ((N : ℝ) - 1) <
          (Nat.floor (Real.logb 2 ((N : ℝ) - 1)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq_lt : C ρbar / ρbar < C ρbar / (Real.pi - θ) :=
        div_lt_div_of_pos_left hCpos hsub_pos (by linarith)
      have hpow_lt : (C ρbar / ρbar) ^ (d - 1) < (C ρbar / (Real.pi - θ)) ^ (d - 1) :=
        pow_lt_pow_left₀ hq_lt (div_nonneg hCpos.le hρbar0.le) (by omega)
      have h2pow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (show Real.logb 2 ((N : ℝ) - 1) < (C ρbar / (Real.pi - θ)) ^ (d - 1) + 1 by linarith)
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2pow
      linarith

/-- Exponential lower bound on $N_d(\theta)$ from a line-packing profile: if $\pi - \bar\rho <
\theta < \pi$, then there exists $n \le N_d(\theta)$ with
$2^{(c(\bar\rho)/(\pi - \theta))^{d-1} - 1} < n$. -/
theorem lt_maxCardAngle_of_isLinePackingProfile {d : ℕ} (hd : 2 ≤ d)
    {c : ℝ → ℝ} {ρbar θ : ℝ} (hcpos : 0 < c ρbar) (hc : IsLinePackingProfile d c ρbar)
    (hθ_gt : Real.pi - ρbar < θ) (hθ_lt : θ < Real.pi) :
    ∃ n : ℕ, ((n : ℕ∞) ≤ maxCardAngle d θ) ∧
      (2 : ℝ) ^ ((c ρbar / (Real.pi - θ)) ^ (d - 1) - 1) < (n : ℝ) := by
  obtain ⟨-, hρbar2, hpack⟩ := (isLinePackingProfile_def d c ρbar).mp hc
  have hθ0 : 0 ≤ θ := by linarith [Real.pi_pos]
  have hsub_pos : 0 < Real.pi - θ := sub_pos.mpr hθ_lt
  have hsub_lt : Real.pi - θ < ρbar := by linarith
  let m : ℕ := Nat.floor ((c ρbar / (Real.pi - θ)) ^ (d - 1))
  obtain ⟨L, hLcard, hLpack⟩ := hpack (Real.pi - θ) hsub_pos hsub_lt
  have hm_le : (m : ℝ) ≤ (c ρbar / (Real.pi - θ)) ^ (d - 1) :=
    Nat.floor_le (pow_nonneg (div_nonneg hcpos.le hsub_pos.le) _)
  have hmL : m ≤ L.card := Nat.le_of_lt (by exact_mod_cast hm_le.trans_lt hLcard)
  refine ⟨2 ^ m, ?_, ?_⟩
  · rw [le_maxCardAngle_iff (by omega) hθ0]
    have h := minimaxAngle_two_pow_le_of_line_packing hsub_pos (hsub_lt.trans hρbar2) hLpack hmL
    linarith
  · have hexp_lt : (c ρbar / (Real.pi - θ)) ^ (d - 1) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((c ρbar / (Real.pi - θ)) ^ (d - 1))]
    simpa [Real.rpow_natCast] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt

/-- Explicit construction of a genuine line-covering profile on $\mathbb{P}_{\mathbb{R}}
(\mathbb{R}^d)$ for every $d \ge 2$ and every $\bar\rho \in (0, \pi)$, obtained by discretizing the
$\ell^\infty$ unit sphere $[-1, 1]^d \setminus (-1, 1)^d$ into cubes of side length $< \rho /
(2\pi\sqrt{d})$. -/
theorem exists_isLineCoveringProfile {d : ℕ} (hd : 2 ≤ d) {ρbar : ℝ}
    (hρbar0 : 0 < ρbar) (hρbarπ : ρbar < Real.pi) :
    IsLineCoveringProfile d (fun r ↦ (d : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) *
      (8 * Real.pi * Real.sqrt d + 2 * r)) ρbar := by
  classical
  rw [isLineCoveringProfile_def]
  refine ⟨hρbar0, hρbarπ, fun ρ hρ0 hρbar ↦ ?_⟩
  let N : ℕ := Nat.floor (4 * Real.pi * Real.sqrt d / ρ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 4 * Real.pi * Real.sqrt d / ρ < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hN_le : (N : ℝ) ≤ 4 * Real.pi * Real.sqrt d / ρ + 1 := by
    dsimp [N]; push_cast
    linarith [Nat.floor_le (show 0 ≤ 4 * Real.pi * Real.sqrt d / ρ by positivity)]
  let gridVal : Fin N → ℝ := fun k ↦ -1 + (2 * (k : ℝ) + 1) / (N : ℝ)
  let mkPt : Fin d → (Fin d → Fin N) → EuclideanSpace ℝ (Fin d) := fun i₀ g ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ if j = i₀ then 1 else gridVal (g j))
  have hmkPt_ne : ∀ (i₀ : Fin d) (g : Fin d → Fin N), mkPt i₀ g ≠ 0 := fun i₀ g h ↦ by
    simpa [mkPt] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) h
  let S : Finset (Fin d × (Fin d → Fin N)) := Finset.univ.filter fun p ↦ p.2 p.1 = ⟨0, hN_pos⟩
  let L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d))) :=
    S.image fun p ↦ Projectivization.mk ℝ (mkPt p.1 p.2) (hmkPt_ne p.1 p.2)
  have hS_card : S.card = d * N ^ (d - 1) := by
    let eqv : {p : Fin d × (Fin d → Fin N) // p.2 p.1 = ⟨0, hN_pos⟩} ≃
        Σ i₀ : Fin d, ({j : Fin d // j ≠ i₀} → Fin N) :=
      { toFun := fun ⟨⟨i₀, g⟩, _⟩ ↦ ⟨i₀, fun j ↦ g j.1⟩
        invFun := fun ⟨i₀, f⟩ ↦
          ⟨⟨i₀, fun j ↦ if hj : j = i₀ then ⟨0, hN_pos⟩ else f ⟨j, hj⟩⟩, by simp⟩
        left_inv := by
          rintro ⟨⟨i₀, g⟩, hg⟩; ext1; ext1
          · rfl
          · funext j; dsimp; split_ifs with hj
            · subst hj; exact hg.symm
            · rfl
        right_inv := by
          rintro ⟨i₀, f⟩; ext1
          · rfl
          · refine Function.hfunext rfl fun a b hab ↦ ?_
            subst hab; simp [a.2] }
    have hcard_S' : Fintype.card {p : Fin d × (Fin d → Fin N) // p.2 p.1 = ⟨0, hN_pos⟩} =
        S.card := by
      rw [← Fintype.card_coe S]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦
        ⟨fun hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩,
          fun hp ↦ (Finset.mem_filter.mp hp).2⟩)
    rw [← hcard_S', Fintype.card_congr eqv, Fintype.card_sigma]
    have hterm : ∀ i₀ : Fin d, Fintype.card ({j : Fin d // j ≠ i₀} → Fin N) = N ^ (d - 1) :=
      fun _ ↦ by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]
    simp [hterm]
  refine ⟨L, ?_, ?_⟩
  · have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hL_le_S : (L.card : ℝ) ≤ (d : ℝ) * (N : ℝ) ^ (d - 1) := by
      have : L.card ≤ S.card := Finset.card_image_le
      rw [hS_card] at this; exact_mod_cast this
    have h2N_lt : 2 * (N : ℝ) < (8 * Real.pi * Real.sqrt d + 2 * ρbar) / ρ := by
      rw [lt_div_iff₀ hρ0]
      have hmul := mul_le_mul_of_nonneg_right hN_le hρ0.le
      rw [add_mul, div_mul_cancel₀ _ hρ0.ne', one_mul] at hmul
      linarith
    have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ (d - 1) :=
      pow_pos (by exact_mod_cast hN_pos) _
    have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (d - 1) := by
      have : 1 < 2 ^ (d - 1) := Nat.one_lt_two_pow (by omega)
      exact_mod_cast this
    calc (L.card : ℝ)
      _ ≤ (d : ℝ) * (N : ℝ) ^ (d - 1) := hL_le_S
      _ < (d : ℝ) * (2 * (N : ℝ)) ^ (d - 1) := by
        rw [mul_pow]
        exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hN_pow_pos h2pow_gt1)
          (by exact_mod_cast (show 0 < d by omega))
      _ < (d : ℝ) * ((8 * Real.pi * Real.sqrt d + 2 * ρbar) / ρ) ^ (d - 1) :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2N_lt (by positivity) (by omega))
          (by exact_mod_cast (show 0 < d by omega))
      _ = ((d : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) *
          (8 * Real.pi * Real.sqrt d + 2 * ρbar) / ρ) ^ (d - 1) := by
        rw [mul_div_assoc, mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hd1_pos.ne', Real.rpow_one]
  · intro l
    let v : EuclideanSpace ℝ (Fin d) := l.rep
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty)
      (fun j : Fin d ↦ |v j|)
    have hvi₀_pos : 0 < |v i₀| := by
      by_contra hle; push Not at hle; apply l.rep_ne_zero; ext j
      exact abs_nonpos_iff.mp ((hi₀_max ▸ Finset.le_sup' (fun k : Fin d ↦ |v k|)
        (Finset.mem_univ j)).trans hle)
    let w : EuclideanSpace ℝ (Fin d) := (v i₀)⁻¹ • v
    have hw_i₀ : w i₀ = 1 := inv_mul_cancel₀ (abs_pos.mp hvi₀_pos)
    have hw_le1 : ∀ j : Fin d, |w j| ≤ 1 := fun j ↦ by
      change |(v i₀)⁻¹ * v j| ≤ 1; rw [abs_mul, abs_inv, inv_mul_le_iff₀ hvi₀_pos, mul_one]
      exact hi₀_max ▸ Finset.le_sup' (fun k : Fin d ↦ |v k|) (Finset.mem_univ j)
    have hw_norm_ge1 : 1 ≤ ‖w‖ := by
      have hsq : 1 ≤ ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simpa [hw_i₀] using Finset.single_le_sum (f := fun j : Fin d ↦ ‖w j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      nlinarith [norm_nonneg w]
    let idxOf : ℝ → Fin N := fun t ↦ ⟨min (N - 1) (Nat.floor ((t + 1) * (N : ℝ) / 2)), by omega⟩
    have hgrid_dist : ∀ t : ℝ, |t| ≤ 1 → |t - gridVal (idxOf t)| ≤ 1 / (N : ℝ) := by
      intro t ht; obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have ht1 : 0 ≤ t + 1 := by linarith
      let x : ℝ := (t + 1) * (N : ℝ) / 2
      have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
      have hx_le_N : x ≤ (N : ℝ) := by dsimp [x]; nlinarith
      let k : ℕ := min (N - 1) (Nat.floor x)
      have hk_le_x : (k : ℝ) ≤ x := by
        dsimp [k]; rcases le_total (N - 1) (Nat.floor x) with hmin | hmin
        · rw [min_eq_left hmin]
          exact (show ((N - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) by exact_mod_cast hmin).trans
            (Nat.floor_le hx_nonneg)
        · rw [min_eq_right hmin]; exact Nat.floor_le hx_nonneg
      have hx_le_k1 : x ≤ (k : ℝ) + 1 := by
        dsimp [k]; rcases le_total (N - 1) (Nat.floor x) with hmin | hmin
        · rw [min_eq_left hmin, Nat.cast_sub hN_pos, Nat.cast_one]; linarith
        · rw [min_eq_right hmin]; exact (Nat.lt_floor_add_one x).le
      have hgv : t - gridVal (idxOf t) = (2 * x - (2 * (k : ℝ) + 1)) / (N : ℝ) := by
        dsimp [gridVal, idxOf, k, x]; field_simp; ring
      rw [hgv, abs_div, abs_of_pos hN_r]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hN_r.le
    let g : Fin d → Fin N := fun j ↦ if j = i₀ then ⟨0, hN_pos⟩ else idxOf (w j)
    let p := mkPt i₀ g
    have hgS : (i₀, g) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g]⟩
    refine ⟨Projectivization.mk ℝ p (hmkPt_ne i₀ g),
      Finset.mem_image.mpr ⟨(i₀, g), hgS, rfl⟩, ?_⟩
    have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm_ge1; linarith
    have hl_eq : l = Projectivization.mk ℝ w hw_ne := by
      conv_lhs => rw [← l.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
        ⟨v i₀, smul_inv_smul₀ (abs_pos.mp hvi₀_pos) v⟩
    rw [hl_eq, quantumAngle_mk_eq_min_angle]
    refine (min_le_left _ _).trans_lt ?_
    have hwp_dist : ‖w - p‖ ≤ Real.sqrt d / (N : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ j : Fin d, ‖(w - p) j‖ ^ 2
        _ ≤ ∑ _ : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hcomp : ‖(w - p) j‖ ≤ 1 / (N : ℝ) := by
            have hpj : p j = if j = i₀ then 1 else gridVal (g j) := rfl
            change |w j - p j| ≤ 1 / (N : ℝ)
            rw [hpj]
            split_ifs with hj
            · subst hj; rw [hw_i₀, sub_self, abs_zero]; positivity
            · simp only [g, hj, ↓reduceIte]
              exact hgrid_dist (w j) (hw_le1 j)
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)])
        _ = (d : ℝ) / (N : ℝ) ^ 2 := by simp; ring
    have hwp_lt : ‖w - p‖ < ρ / (4 * Real.pi) := by
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have h := (div_lt_iff₀ hρ0).mp hN_gt
      refine hwp_dist.trans_lt ((div_lt_div_iff₀ hN_r (by positivity)).mpr ?_)
      linarith
    let uw : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    let up : EuclideanSpace ℝ (Fin d) := ‖p‖⁻¹ • p
    have hw_pos : 0 < ‖w‖ := by linarith
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (hmkPt_ne i₀ g)
    have huw_norm : ‖uw‖ = 1 := norm_smul_inv_norm hw_ne
    have hup_norm : ‖up‖ = 1 := norm_smul_inv_norm (hmkPt_ne i₀ g)
    have hu_diff : ‖uw - up‖ ≤ 2 * ‖w - p‖ := by
      have hsplit : uw - up = ‖w‖⁻¹ • (w - p) + (‖w‖⁻¹ - ‖p‖⁻¹) • p := by
        dsimp [uw, up]; rw [smul_sub, sub_smul]; abel
      have h1 : ‖‖w‖⁻¹ • (w - p)‖ ≤ ‖w - p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hw_norm_ge1)
      have h2 : ‖(‖w‖⁻¹ - ‖p‖⁻¹) • p‖ ≤ ‖w - p‖ := by
        have hsimpl : |‖w‖⁻¹ - ‖p‖⁻¹| * ‖p‖ = |‖w‖ - ‖p‖| / ‖w‖ := by
          rw [inv_sub_inv hw_pos.ne' hp_pos.ne', abs_div, abs_mul, abs_of_pos hw_pos,
            abs_of_pos hp_pos, abs_sub_comm]
          field_simp [hw_pos.ne', hp_pos.ne']
        rw [norm_smul, Real.norm_eq_abs, hsimpl]
        exact (div_le_self (abs_nonneg _) hw_norm_ge1).trans (abs_norm_sub_norm_le w p)
      exact (hsplit ▸ norm_add_le _ _).trans (by linarith)
    have hu_lt : ‖uw - up‖ < ρ / (2 * Real.pi) := by
      have : 2 * (ρ / (4 * Real.pi)) = ρ / (2 * Real.pi) := by ring
      linarith
    have hang_eq : InnerProductGeometry.angle w p = InnerProductGeometry.angle uw up := by
      dsimp [uw, up]
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hw_pos),
        InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hp_pos)]
    rw [hang_eq]
    have hlaw : ‖uw - up‖ ^ 2 = 2 - 2 * Real.cos (InnerProductGeometry.angle uw up) := by
      have hc := InnerProductGeometry.cos_angle uw up
      rw [huw_norm, hup_norm, mul_one, div_one] at hc
      rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, ← hc,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, huw_norm, hup_norm]
      ring
    let α := InnerProductGeometry.angle uw up
    have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg _ _
    have hαπ : α ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have hsin_sq : 4 * Real.sin (α / 2) ^ 2 = ‖uw - up‖ ^ 2 := by
      have hhalf : Real.sin (α / 2) ^ 2 = (1 - Real.cos α) / 2 := by
        have hcos2 := Real.cos_two_mul (α / 2)
        have hpyth := Real.sin_sq_add_cos_sq (α / 2)
        rw [show 2 * (α / 2) = α by ring] at hcos2; linarith
      rw [hhalf, sq]; linarith
    have hsin_eq : 2 * Real.sin (α / 2) = ‖uw - up‖ := by
      have hsin0 : 0 ≤ Real.sin (α / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      nlinarith [norm_nonneg (uw - up)]
    have hjordan : 2 / Real.pi * (α / 2) ≤ Real.sin (α / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hα_div : α / Real.pi < ρ / (2 * Real.pi) := by
      have hle : α / Real.pi ≤ ‖uw - up‖ / 2 := by
        have := mul_le_mul_of_nonneg_left hjordan (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (2 / Real.pi * (α / 2)) = 2 * (α / Real.pi) by ring]
      have : ‖uw - up‖ / 2 ≤ ‖uw - up‖ := half_le_self (norm_nonneg _)
      linarith
    have hmul := mul_lt_mul_of_pos_right hα_div Real.pi_pos
    rw [div_mul_cancel₀ _ Real.pi_pos.ne', show ρ / (2 * Real.pi) * Real.pi = ρ / 2 by
      field_simp] at hmul
    exact hmul

/-- Explicit construction of a genuine line-packing profile on $\mathbb{P}_{\mathbb{R}}
(\mathbb{R}^d)$ for every $d \ge 2$ and every $\bar\rho \in (0, \pi / 2)$, obtained by placing a
$(d - 1)$-dimensional grid on the affine hyperplane $\{x \in \mathbb{R}^d \mid x_0 = 1\}$. -/
theorem exists_isLinePackingProfile {d : ℕ} (hd : 2 ≤ d) {ρbar : ℝ}
    (hρbar0 : 0 < ρbar) (hρbar2 : ρbar < Real.pi / 2) :
    IsLinePackingProfile d (fun _ ↦ 1 / (8 * Real.sqrt d)) ρbar := by
  classical
  rw [isLinePackingProfile_def]
  refine ⟨hρbar0, hρbar2, fun ρ hρ0 hρbar ↦ ?_⟩
  let q : ℝ := 1 / (8 * Real.sqrt d * ρ)
  have hq_eq : (1 / (8 * Real.sqrt d)) / ρ = q := by dsimp [q]; ring
  rw [hq_eq]
  rcases lt_or_ge q 1 with hq1 | hq1
  · let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have hnorm : ‖e₀‖ = 1 := horth.1 i₀
      rw [h, norm_zero] at hnorm; norm_num at hnorm
    have he₁_ne : e₁ ≠ 0 := fun h ↦ by
      have hnorm : ‖e₁‖ = 1 := horth.1 i₁
      rw [h, norm_zero] at hnorm; norm_num at hnorm
    let l₀ := Projectivization.mk ℝ e₀ he₀_ne
    let l₁ := Projectivization.mk ℝ e₁ he₁_ne
    have hl₀₁ : l₀ ≠ l₁ := fun h ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp h
      have h0 : (1 : ℝ) = 0 := by
        simpa [e₀, e₁, PiLp.single_apply, hi₀₁] using
          congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hc.symm
      norm_num at h0
    have hang₀₁ : Projectivization.quantumAngle l₀ l₁ = Real.pi / 2 := by
      rw [Projectivization.quantumAngle_mk, horth.2 hi₀₁, norm_zero, zero_div, Real.arccos_zero]
    refine ⟨{l₀, l₁}, ?_, ?_⟩
    · rw [Finset.card_pair hl₀₁]; push_cast
      have : q ^ (d - 1) ≤ 1 ^ (d - 1) := pow_le_pow_left₀ (by dsimp [q]; positivity) hq1.le _
      linarith [show (1 : ℝ) ^ (d - 1) = 1 from one_pow _]
    · intro a b ha hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rw [hang₀₁]; exact hρbar.trans hρbar2
      · rw [Projectivization.quantumAngle_comm, hang₀₁]; exact hρbar.trans hρbar2
      · exact absurd rfl hab
  · let M : ℕ := Nat.floor q + 1
    have hM_ge2 : 2 ≤ M := by have : 1 ≤ Nat.floor q := Nat.le_floor (by norm_num; exact hq1); omega
    have hM_gt : q < (M : ℝ) := by dsimp [M]; push_cast; exact Nat.lt_floor_add_one q
    have hM_le : (M : ℝ) - 1 ≤ q := by
      dsimp [M]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ q)]
    let i₀ : Fin d := ⟨0, by omega⟩
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      linarith
    let step : ℝ := 1 / (Real.sqrt d * ((M : ℝ) - 1))
    have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
    have hstep_pos : 0 < step := div_pos one_pos (mul_pos hsd_pos hM1_pos)
    have hstep_gt : 2 * ρ < step := by
      dsimp [step]
      rw [lt_div_iff₀ (mul_pos hsd_pos hM1_pos)]
      have hmul : 2 * ρ * (Real.sqrt d * ((M : ℝ) - 1)) ≤ 2 * ρ * (Real.sqrt d * q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le hsd_pos.le) (by positivity)
      have hsimp : 2 * ρ * (Real.sqrt d * q) = 1 / 4 := by
        dsimp [q]; field_simp [hsd_pos.ne']; ring
      linarith
    let mkVec : ({j : Fin d // j ≠ i₀} → Fin M) → EuclideanSpace ℝ (Fin d) := fun f ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        (fun j ↦ if hj : j = i₀ then 1 else (f ⟨j, hj⟩ : ℝ) * step)
    have hmkVec_ne : ∀ f, mkVec f ≠ 0 := fun f h ↦ by
      simpa [mkVec] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) h
    let mkLine : ({j : Fin d // j ≠ i₀} → Fin M) →
        Projectivization ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun f ↦ Projectivization.mk ℝ (mkVec f) (hmkVec_ne f)
    have hinj : Function.Injective mkLine := fun f₁ f₂ heq ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp heq
      have hc1 : c = 1 := by
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hc
        simpa [mkVec] using this
      subst hc1; rw [one_smul] at hc
      funext ⟨j, hj⟩
      have hj_eq := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hc
      simp only [mkVec, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, hj,
        ↓reduceDIte] at hj_eq
      exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hstep_pos.ne' hj_eq.symm)
    let L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d))) := Finset.univ.image mkLine
    refine ⟨L, ?_, ?_⟩
    · have hcard : L.card = M ^ (d - 1) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcard]; push_cast
      exact pow_lt_pow_left₀ hM_gt (by dsimp [q]; positivity) (by omega)
    · intro l₁ l₂ hl₁ hl₂ hne
      obtain ⟨f₁, -, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨f₂, -, rfl⟩ := Finset.mem_image.mp hl₂
      have hf₁₂ : f₁ ≠ f₂ := fun h ↦ hne (congr_arg mkLine h)
      have hex_j : ∃ j : {j : Fin d // j ≠ i₀}, f₁ j ≠ f₂ j := by
        by_contra hall; push Not at hall; exact hf₁₂ (funext hall)
      obtain ⟨⟨j₁, hj₁⟩, hfj₁⟩ := hex_j
      let x := mkVec f₁; let y := mkVec f₂
      have hcoord_le : ∀ (f : {j : Fin d // j ≠ i₀} → Fin M) (j : Fin d), j ≠ i₀ →
          0 ≤ mkVec f j ∧ mkVec f j ≤ 1 / Real.sqrt d := fun f j hj ↦ by
        simp only [mkVec, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, hj,
          ↓reduceDIte]
        refine ⟨by positivity, ?_⟩
        have hfk : (f ⟨j, hj⟩ : ℝ) ≤ (M : ℝ) - 1 := by
          have : (f ⟨j, hj⟩ : ℕ) + 1 ≤ M := (f ⟨j, hj⟩).2
          have hr : ((f ⟨j, hj⟩ : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        dsimp [step]
        calc (f ⟨j, hj⟩ : ℝ) * (1 / (Real.sqrt d * ((M : ℝ) - 1)))
          _ ≤ ((M : ℝ) - 1) * (1 / (Real.sqrt d * ((M : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hfk hstep_pos.le
          _ = 1 / Real.sqrt d := by field_simp [hM1_pos.ne']
      have hnorm_sq_le2 : ∀ f, ‖mkVec f‖ ^ 2 ≤ 2 := fun f ↦ by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
          (fun j ↦ ‖mkVec f j‖ ^ 2) (Finset.mem_univ i₀)
        rw [← hsplit]
        have hi₀_val : ‖mkVec f i₀‖ ^ 2 = 1 := by simp [mkVec]
        have herase_le : ∑ j ∈ Finset.univ.erase i₀, ‖mkVec f j‖ ^ 2 ≤ 1 := by
          calc ∑ j ∈ Finset.univ.erase i₀, ‖mkVec f j‖ ^ 2
            _ ≤ ∑ _ ∈ Finset.univ.erase i₀, (1 / Real.sqrt d) ^ 2 :=
              Finset.sum_le_sum fun j hj ↦ by
                obtain ⟨h0, hhi⟩ := hcoord_le f j (Finset.ne_of_mem_erase hj)
                rw [Real.norm_eq_abs, abs_of_nonneg h0]
                exact sq_le_sq' (by linarith) hhi
            _ ≤ (d : ℝ) * (1 / Real.sqrt d) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d))
                (by positivity)
            _ = 1 := by
              rw [one_div_pow, Real.sq_sqrt (Nat.cast_nonneg d),
                mul_one_div_cancel (by exact_mod_cast (show d ≠ 0 by omega))]
        linarith
      have hinner_ge1 : 1 ≤ ⟪x, y⟫ := by
        rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_xy : ⟪x i₀, y i₀⟫ = 1 := by simp [x, y, mkVec]
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, ⟪x j, y j⟫ :=
          Finset.sum_nonneg fun j hj ↦ mul_nonneg
            (hcoord_le f₂ j (Finset.ne_of_mem_erase hj)).1
            (hcoord_le f₁ j (Finset.ne_of_mem_erase hj)).1
        linarith
      have hang_le_pi2 : InnerProductGeometry.angle x y ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        linarith [InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mpr hgt]
      have hline_eq : Projectivization.quantumAngle (mkLine f₁) (mkLine f₂) =
          InnerProductGeometry.angle x y := by
        dsimp [mkLine, x, y]
        rw [quantumAngle_mk_eq_min_angle, InnerProductGeometry.angle_neg_right,
          min_eq_left (by linarith)]
      rw [hline_eq]
      have hxy_diff_sq : step ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hle := Finset.single_le_sum (f := fun j : Fin d ↦ ‖(x - y) j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₁)
        have hdiff_ge : step ≤ |(x - y) j₁| := by
          change step ≤ |mkVec f₁ j₁ - mkVec f₂ j₁|
          simp only [mkVec, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, hj₁,
            ↓reduceDIte, ← sub_mul, abs_mul, abs_of_pos hstep_pos]
          have h1 : (1 : ℝ) ≤ |(f₁ ⟨j₁, hj₁⟩ : ℝ) - (f₂ ⟨j₁, hj₁⟩ : ℝ)| := by
            have hne_nat : (f₁ ⟨j₁, hj₁⟩ : ℕ) ≠ (f₂ ⟨j₁, hj₁⟩ : ℕ) := fun h ↦ hfj₁ (Fin.ext h)
            rcases lt_or_gt_of_ne hne_nat with hlt | hgt
            · have : ((f₁ ⟨j₁, hj₁⟩ : ℕ) : ℝ) + 1 ≤ ((f₂ ⟨j₁, hj₁⟩ : ℕ) : ℝ) := by
                exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have : ((f₂ ⟨j₁, hj₁⟩ : ℕ) : ℝ) + 1 ≤ ((f₁ ⟨j₁, hj₁⟩ : ℕ) : ℝ) := by
                exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          nlinarith
        exact (sq_le_sq' (by linarith) hdiff_ge).trans (by simpa [Real.norm_eq_abs] using hle)
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
      let a : EuclideanSpace ℝ (Fin d) := x - e₀; let b : EuclideanSpace ℝ (Fin d) := y - e₀
      have ha_i₀ : a i₀ = 0 := by simp [a, e₀, x, mkVec]
      have hb_i₀ : b i₀ = 0 := by simp [b, e₀, y, mkVec]
      have hab_sub : a - b = x - y := by dsimp [a, b]; abel
      have h_add_inner : ∀ u v : EuclideanSpace ℝ (Fin d), u i₀ = 0 → v i₀ = 0 →
          ⟪e₀ + u, e₀ + v⟫ = 1 + ⟪u, v⟫ := fun u v hu0 hv0 ↦ by
        have hu_orth : ⟪u, e₀⟫ = 0 := by
          rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp [hu0]
        have hv_orth : ⟪e₀, v⟫ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [hv0]
        have h1 : ⟪e₀, e₀⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq,
            (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i₀, one_pow]
        rw [inner_add_left, inner_add_right, inner_add_right, hu_orth, hv_orth, h1]; ring
      have hx_norm_sq : ⟪x, x⟫ = 1 + ⟪a, a⟫ := by simpa [a] using h_add_inner a a ha_i₀ ha_i₀
      have hy_norm_sq : ⟪y, y⟫ = 1 + ⟪b, b⟫ := by simpa [b] using h_add_inner b b hb_i₀ hb_i₀
      have hxy_inner : ⟪x, y⟫ = 1 + ⟪a, b⟫ := by simpa [a, b] using h_add_inner a b ha_i₀ hb_i₀
      have hgram : ‖x - y‖ ^ 2 ≤ ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪x, y⟫ := by
        have hcs : ⟪a, b⟫ * ⟪a, b⟫ ≤ ⟪a, a⟫ * ⟪b, b⟫ := real_inner_mul_inner_self_le a b
        have hsub_sq : ‖x - y‖ ^ 2 = ⟪a, a⟫ + ⟪b, b⟫ - 2 * ⟪a, b⟫ := by
          rw [← hab_sub, ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]; ring
        rw [hx_norm_sq, hy_norm_sq, hxy_inner, hsub_sq]; linarith
      have hsin_ge : step / 2 ≤ Real.sin (InnerProductGeometry.angle x y) := by
        rw [InnerProductGeometry.sin_angle (hmkVec_ne f₁) (hmkVec_ne f₂)]
        have hnum : step ≤ Real.sqrt (⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪x, y⟫) :=
          (Real.sqrt_sq hstep_pos.le).symm ▸ Real.sqrt_le_sqrt (hxy_diff_sq.trans hgram)
        have hden : ‖x‖ * ‖y‖ ≤ 2 := le_of_sq_le_sq (by
          rw [mul_pow]; nlinarith [hnorm_sq_le2 f₁, hnorm_sq_le2 f₂, sq_nonneg ‖x‖, sq_nonneg ‖y‖])
          (by norm_num)
        have hden_pos : 0 < ‖x‖ * ‖y‖ :=
          mul_pos (norm_pos_iff.mpr (hmkVec_ne f₁)) (norm_pos_iff.mpr (hmkVec_ne f₂))
        exact (div_le_div_of_nonneg_left hstep_pos.le hden_pos hden).trans
          (div_le_div_of_nonneg_right hnum hden_pos.le)
      linarith [Real.sin_le (InnerProductGeometry.angle_nonneg x y)]

/-- Every subset $A \subseteq \mathbb{R}^d$ satisfying a strictly sub-$\pi$ angle bound
$\angle A \le \theta < \pi$ is finite. -/
theorem finite_of_angleBound_lt_pi {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ}
    (hA : angleBound A ≤ θ) (hθ : θ < Real.pi) : A.Finite := by
  have hθ0 : 0 ≤ θ := (angleBound_nonneg A).trans hA
  rcases d with _ | _ | d'
  · exact Set.toFinite A
  · by_contra hinf
    obtain ⟨P, hPA, hPcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    rw [Finset.card_eq_three] at hPcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hPcard
    have hab0 : a 0 ≠ b 0 := fun h ↦ hab (by ext i; fin_cases i; exact h)
    have hac0 : a 0 ≠ c 0 := fun h ↦ hac (by ext i; fin_cases i; exact h)
    have hbc0 : b 0 ≠ c 0 := fun h ↦ hbc (by ext i; fin_cases i; exact h)
    have hex_pi : ∃ x ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 1))),
        ∃ y ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 1))),
        ∃ z ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 1))),
        x ≠ y ∧ z ≠ y ∧ InnerProductGeometry.angle (x - y) (z - y) = Real.pi := by
      have hmid : ∀ x y z : EuclideanSpace ℝ (Fin 1), x 0 < y 0 → y 0 < z 0 →
          InnerProductGeometry.angle (x - y) (z - y) = Real.pi := by
        intro x y z hxy0 hyz0
        have hrel : z - y = ((z 0 - y 0) / (x 0 - y 0)) • (x - y) := by
          ext i; fin_cases i; simp [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy0.ne)]
        have hneg : (z 0 - y 0) / (x 0 - y 0) < 0 :=
          div_neg_of_pos_of_neg (by linarith) (by linarith)
        have hx_ne : x ≠ y := fun h ↦ hxy0.ne (congr_arg (fun v ↦ v 0) h)
        rw [hrel, InnerProductGeometry.angle_smul_right_of_neg _ _ hneg,
          InnerProductGeometry.angle_self_neg_of_ne_zero (sub_ne_zero.mpr hx_ne)]
      rcases lt_or_gt_of_ne hab0 with hab_lt | hab_gt <;>
        rcases lt_or_gt_of_ne hac0 with hac_lt | hac_gt <;>
        rcases lt_or_gt_of_ne hbc0 with hbc_lt | hbc_gt
      · exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc.symm, hmid a b c hab_lt hbc_lt⟩
      · exact ⟨a, by simp, c, by simp, b, by simp, hac, hbc, hmid a c b hac_lt hbc_gt⟩
      · linarith
      · exact ⟨c, by simp, a, by simp, b, by simp, hac.symm, hab.symm, hmid c a b hac_gt hab_lt⟩
      · exact ⟨b, by simp, a, by simp, c, by simp, hab.symm, hac.symm, hmid b a c hab_gt hac_lt⟩
      · linarith
      · exact ⟨b, by simp, c, by simp, a, by simp, hbc, hac, hmid b c a hbc_lt hac_gt⟩
      · exact ⟨c, by simp, b, by simp, a, by simp, hbc.symm, hab, hmid c b a hbc_gt hab_gt⟩
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzy, hpi⟩ := hex_pi
    have hle := (angle_le_angleBound (hPA hx) (hPA hy) (hPA hz) hxy hzy).trans hA
    linarith
  · have hd2 : 2 ≤ d' + 2 := by omega
    let θ' : ℝ := max θ (Real.pi / 2)
    have hθ'_lt : θ' < Real.pi := max_lt hθ (by linarith [Real.pi_pos])
    have hθ'_ge : Real.pi / 2 ≤ θ' := le_max_right _ _
    have hA' : angleBound A ≤ θ' := hA.trans (le_max_left _ _)
    have hθ'0 : 0 ≤ θ' := hθ0.trans (le_max_left _ _)
    let ρbar : ℝ := (Real.pi - θ' + Real.pi) / 2
    have hρbar0 : 0 < ρbar := by dsimp [ρbar]; linarith [Real.pi_pos]
    have hρbarπ : ρbar < Real.pi := by dsimp [ρbar]; linarith
    have hgt : Real.pi - ρbar < θ' := by dsimp [ρbar]; linarith
    let C : ℝ → ℝ := fun r ↦ ((d' + 2 : ℕ) : ℝ) ^ (1 / (((d' + 2) - 1 : ℕ) : ℝ)) *
      (8 * Real.pi * Real.sqrt (d' + 2 : ℕ) + 2 * r)
    have hC : IsLineCoveringProfile (d' + 2) C ρbar :=
      exists_isLineCoveringProfile hd2 hρbar0 hρbarπ
    have hCpos : 0 < C ρbar := by dsimp [C]; positivity
    obtain ⟨N, hN, -⟩ := maxCardAngle_lt_of_isLineCoveringProfile hd2 hCpos hC hθ'0 hgt hθ'_lt
    have henc : A.encard ≤ (N : ℕ∞) := hN ▸ encard_le_maxCardAngle (by omega) hθ'0 hA'
    exact Set.encard_lt_top_iff.mp (henc.trans_lt (ENat.natCast_lt_top N))

/-- Counterexample at $n = 3$ to the unguarded Erdős–Füredi covering inequality: for every
$d \ge 2$, there exists a positive $C : \mathbb{R} \to \mathbb{R}$ (`∀ r ≥ 0, 0 < C r`) satisfying
`IsLineCoveringProfile d C ρbar` on $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^d)$ for all
$\bar\rho \in (0, \pi)$, yet at $\bar\rho = \pi / 2$ and $n = 3$ the denominator vanishes while
$\pi - \alpha_d(3) = 2\pi / 3 > 0$. -/
theorem covering_bound_counterexample_three {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ → ℝ, (∀ r, 0 ≤ r → 0 < C r) ∧
      (∀ ρbar ∈ Set.Ioo (0 : ℝ) Real.pi, IsLineCoveringProfile d C ρbar) ∧
      (-1 + Real.logb 2 |(3 : ℝ) - 1|) ^ (((d - 1 : ℕ) : ℝ)⁻¹) = 0 ∧
      ¬ (Real.pi - minimaxAngle d 3 <
        C (Real.pi / 2) / (-1 + Real.logb 2 |(3 : ℝ) - 1|) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) := by
  let C : ℝ → ℝ := fun r ↦ (d : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) *
    (8 * Real.pi * Real.sqrt d + 2 * max r 0)
  have hCpos : ∀ r, 0 ≤ r → 0 < C r := fun r _ ↦ by
    dsimp [C]; have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hcov : ∀ ρbar ∈ Set.Ioo (0 : ℝ) Real.pi, IsLineCoveringProfile d C ρbar := by
    intro ρbar hρbar
    have hcov_orig := (isLineCoveringProfile_def d _ ρbar).mp
      (exists_isLineCoveringProfile hd hρbar.1 hρbar.2)
    rw [isLineCoveringProfile_def]; refine ⟨hcov_orig.1, hcov_orig.2.1, fun ρ hρ0 hρlt ↦ ?_⟩
    simpa [C, max_eq_left hρbar.1.le] using hcov_orig.2.2 ρ hρ0 hρlt
  have hden : (-1 + Real.logb 2 |(3 : ℝ) - 1|) ^ (((d - 1 : ℕ) : ℝ)⁻¹) = 0 := by
    have habs : |(3 : ℝ) - 1| = 2 := by norm_num
    rw [habs, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), neg_add_cancel]
    have hd1_ne : (((d - 1 : ℕ) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (show d - 1 ≠ 0 by omega))
    exact Real.zero_rpow hd1_ne
  refine ⟨C, hCpos, hcov, hden, ?_⟩
  rw [hden, div_zero, minimaxAngle_three hd, not_lt]
  linarith [Real.pi_pos]

end Papers.arxiv_2007_13871
