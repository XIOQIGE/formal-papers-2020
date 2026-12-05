module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Georg Osang, "A
   Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes", arXiv:2011.03617,
   https://arxiv.org/abs/2011.03617. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_03617.Combinatorial

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.Connected.Clopen

/-!
# The Higher-Order Vertex Theorem (`thm:orderk-vertices`)

This module completes Section 3 (`main.tex:642-665`) of Herbert Edelsbrunner and Georg Osang,
*"A Simple Algorithm for Higher-order Delaunay Mosaics and Alpha Shapes"* (`arXiv:2011.03617`),
establishing the `d`-cell form of **Theorem 5 (`thm:orderk-vertices`)** via the Minkowski gauge
and pointed recession-cone connectedness of `∂dom(Q)`, together with explicit counterexamples for
the `d = 1` and `k = #A` boundary cases documented in `README.md` (`## Formalization Notes`).

## Main results

* `thm_orderk_vertices_dCell` (**Theorem 5**, `thm:orderk-vertices`, `main.tex:642-665`): for
  `d ≥ 2`, locally finite `A ⊆ ℝ^d` in general position with `#A ≥ d + 1`, and `k ≥ 2`, every
  vertex `Q` of `Del_k(A)` with `A \ Q` nonempty is a vertex of some `d`-cell of `Del_k(A)` of
  generation `2 ≤ g ≤ d`.
* `counterexample_orderk_vertices_dim_one`: explicit `d = 1` counterexample (`A = {0, 1, 2}`,
  `k = 2`) where `{0, 1}` is a vertex of `Del_2(A)` with no `1`-cell of generation `g ≥ 2`.
* `counterexample_orderk_vertices_eq_card`: explicit `k = #A` counterexample in `ℝ²`
  (`A = crescentWitness3`, `k = 3`) where `A` is a vertex of `Del_3(A)` with no `2`-cells.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2011_03617

section VertexTheorem

variable {d : ℕ}

/-- Pointed-cone path-connectedness helper: if `K ⊆ ℝ^d` (`d ≥ 2`) is a convex cone satisfying
`K ∩ (-K) ⊆ {0}` and `u₁, u₂ ∉ K`, then there is a continuous path `γ : [0, 1] → ℝ^d` from `u₁`
to `u₂` staying disjoint from `K`. -/
private lemma exists_path_avoiding_pointed_cone {K : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 2 ≤ d) (hK0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K) (hKconv : Convex ℝ K)
    (hKcone : ∀ ⦃c : ℝ⦄ ⦃u : EuclideanSpace ℝ (Fin d)⦄, 0 < c → u ∈ K → c • u ∈ K)
    (hKpointed : ∀ u : EuclideanSpace ℝ (Fin d), u ∈ K → -u ∈ K → u = 0)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu₁ : u₁ ∉ K) (hu₂ : u₂ ∉ K) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), Continuous γ ∧ γ 0 = u₁ ∧ γ 1 = u₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ K := by
  -- First handle any linearly independent pair `(w₁, w₂)` avoiding `K`
  have hlinIndep : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      w₁ ∉ K → w₂ ∉ K → (∀ a b : ℝ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0) →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), Continuous γ ∧ γ 0 = w₁ ∧ γ 1 = w₂ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ K := by
    intro w₁ w₂ hw₁ hw₂ hind
    by_cases hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • w₁ + t • w₂ ∉ K
    · refine ⟨fun t ↦ (1 - t) • w₁ + t • w₂, by fun_prop, by simp, by simp, hseg⟩
    · push Not at hseg
      obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, hv₁⟩ := hseg
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀0 fun h ↦ hw₁ (by simpa [← h] using hv₁)
      have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀1 fun h ↦ hw₂ (by simpa [h] using hv₁)
      -- Use the 2-segment piecewise-linear path `w₁ → -(w₁ + w₂) → w₂`
      let a : ℝ := 1 - t₀
      let b : ℝ := t₀
      have ha : 0 < a := sub_pos.mpr ht₀_lt
      have hb : 0 < b := ht₀_pos
      have hv₁' : a • w₁ + b • w₂ ∈ K := hv₁
      have hcone_add : ∀ {α β : ℝ} {x y : EuclideanSpace ℝ (Fin d)},
          0 < α → 0 < β → x ∈ K → y ∈ K → α • x + β • y ∈ K := by
        intro α β x y hα hβ hx hy
        have hpos : 0 < α + β := by linarith
        have hmem := hKconv hx hy (div_nonneg hα.le hpos.le) (div_nonneg hβ.le hpos.le)
          (by field_simp [hpos.ne'])
        have hscaled := hKcone hpos hmem
        convert hscaled using 1
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
      have hcone_unscale : ∀ {α : ℝ} {x : EuclideanSpace ℝ (Fin d)},
          0 < α → α • x ∈ K → x ∈ K := by
        intro α x hα hx
        have h := hKcone (inv_pos.mpr hα) hx
        rwa [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at h
      have hquad : ∀ c e : ℝ, ¬ (0 ≤ c ∧ 0 ≤ e) → c • w₁ + e • w₂ ∉ K := by
        intro c e hnot hv₂
        by_cases hc : 0 < c
        · have he : e < 0 := by
            by_contra hge; rw [not_lt] at hge; exact hnot ⟨hc.le, hge⟩
          have hcomb : (-e) • (a • w₁ + b • w₂) + b • (c • w₁ + e • w₂) ∈ K :=
            hcone_add (by linarith) hb hv₁' hv₂
          have hsimp : (-e) • (a • w₁ + b • w₂) + b • (c • w₁ + e • w₂) =
            (-e * a + b * c) • w₁ := by
            module
          rw [hsimp] at hcomb
          exact hw₁ (hcone_unscale (by nlinarith) hcomb)
        · by_cases he : 0 < e
          · have hc' : c < 0 := by
              by_contra hge; rw [not_lt] at hge; exact hnot ⟨hge, he.le⟩
            have hcomb : a • (c • w₁ + e • w₂) + (-c) • (a • w₁ + b • w₂) ∈ K :=
              hcone_add ha (by linarith) hv₂ hv₁'
            have hsimp : a • (c • w₁ + e • w₂) + (-c) • (a • w₁ + b • w₂) =
              (a * e + -c * b) • w₂ := by
              module
            rw [hsimp] at hcomb
            exact hw₂ (hcone_unscale (by nlinarith) hcomb)
          · rw [not_lt] at hc he
            have hne0 : c < 0 ∨ e < 0 := by
              rcases lt_or_eq_of_le hc with h | rfl
              · exact Or.inl h
              · rcases lt_or_eq_of_le he with h | rfl
                · exact Or.inr h
                · exact absurd ⟨le_refl 0, le_refl 0⟩ hnot
            rcases lt_trichotomy (a * (-e)) (b * (-c)) with hlt | heq | hgt
            · -- `b * (-c) > a * (-e)` yields a positive multiple of `w₂` in `K`
              have hc_neg : c < 0 := by nlinarith
              have hcomb : (-c) • (a • w₁ + b • w₂) + a • (c • w₁ + e • w₂) ∈ K :=
                hcone_add (by linarith) ha hv₁' hv₂
              have hsimp : (-c) • (a • w₁ + b • w₂) + a • (c • w₁ + e • w₂) =
                  (-c * b + a * e) • w₂ := by module
              rw [hsimp] at hcomb
              exact hw₂ (hcone_unscale (by linarith) hcomb)
            · -- `a * (-e) = b * (-c)` ⇒ `v₂` is a negative multiple of `v₁`, impossible
              have hratio : 0 < (-c) / a ∨ 0 < (-e) / b := by
                rcases hne0 with h | h
                · exact Or.inl (div_pos (by linarith) ha)
                · exact Or.inr (div_pos (by linarith) hb)
              have hr_pos : 0 < (-c) / a := by
                rcases hratio with h | h
                · exact h
                · have : (-c) / a = (-e) / b := by field_simp [ha.ne', hb.ne']; linarith
                  linarith
              have hc_ne : c ≠ 0 := by
                intro h0; simp [h0] at hr_pos
              have hneg_v1 : -(a • w₁ + b • w₂) ∈ K := by
                have hscaled := hKcone (inv_pos.mpr hr_pos) hv₂
                have hmul : ((-c) / a)⁻¹ • (c • w₁ + e • w₂) = -(a • w₁ + b • w₂) := by
                  have hc_eq : ((-c) / a)⁻¹ * c = -a := by
                    field_simp [ha.ne', hc_ne]
                  have he_eq : ((-c) / a)⁻¹ * e = -b := by
                    field_simp [ha.ne', hc_ne]; linarith
                  rw [smul_add, smul_smul, smul_smul, hc_eq, he_eq, neg_add, neg_smul, neg_smul]
                rwa [hmul] at hscaled
              have hzero := hKpointed _ hv₁' hneg_v1
              exact absurd (hind a b hzero).1 ha.ne'
            · have he_neg : e < 0 := by nlinarith
              have hcomb : (-e) • (a • w₁ + b • w₂) + b • (c • w₁ + e • w₂) ∈ K :=
                hcone_add (by linarith) hb hv₁' hv₂
              have hsimp : (-e) • (a • w₁ + b • w₂) + b • (c • w₁ + e • w₂) =
                  (-e * a + b * c) • w₁ := by module
              rw [hsimp] at hcomb
              exact hw₁ (hcone_unscale (by linarith) hcomb)
      let mid : EuclideanSpace ℝ (Fin d) := -(w₁ + w₂)
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
        if t ≤ 1 / 2 then (1 - 2 * t) • w₁ + (2 * t) • mid
        else (2 - 2 * t) • mid + (2 * t - 1) • w₂
      have hcont : Continuous γ := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
        intro t ht
        rw [ht]
        norm_num
      refine ⟨γ, hcont, by simp [γ], ?_, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
      · dsimp only [γ]
        rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
        module
      · dsimp only [γ]
        split_ifs with hle
        · by_cases ht_eq0 : t = 0
          · subst ht_eq0; simpa using hw₁
          · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
            have hrew : (1 - 2 * t) • w₁ + (2 * t) • mid = (1 - 4 * t) • w₁ + (-2 * t) • w₂ := by
              dsimp only [mid]; module
            rw [hrew]
            exact hquad (1 - 4 * t) (-2 * t) (by intro h; linarith)
        · rw [not_le] at hle
          by_cases ht_eq1 : t = 1
          · subst ht_eq1
            have : (2 - 2 * (1 : ℝ)) • mid + (2 * (1 : ℝ) - 1) • w₂ = w₂ := by module
            rw [this]
            exact hw₂
          · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq1
            have hrew : (2 - 2 * t) • mid + (2 * t - 1) • w₂ =
                (2 * t - 2) • w₁ + (4 * t - 3) • w₂ := by
              dsimp only [mid]; module
            rw [hrew]
            exact hquad (2 * t - 2) (4 * t - 3) (by intro h; linarith)
  by_cases hind : ∀ a b : ℝ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0
  · exact hlinIndep u₁ u₂ hu₁ hu₂ hind
  · have hu₁_ne : u₁ ≠ 0 := fun h ↦ hu₁ (h ▸ hK0)
    have hu₂_ne : u₂ ≠ 0 := fun h ↦ hu₂ (h ▸ hK0)
    push Not at hind
    obtain ⟨a, b, hab, hne⟩ := hind
    have hb_ne : b ≠ 0 := by
      intro hb0
      have ha0 : a = 0 := by
        have h' : a = 0 ∨ u₁ = 0 := by simpa [hb0] using hab
        exact h'.resolve_right hu₁_ne
      exact hne ha0 hb0
    let c : ℝ := -(a / b)
    have hu₂_eq : u₂ = c • u₁ := by
      have h1 : b • u₂ = (-a) • u₁ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hab
      calc u₂ = b⁻¹ • (b • u₂) := by rw [smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
        _ = b⁻¹ • ((-a) • u₁) := by rw [h1]
        _ = c • u₁ := by rw [smul_smul]; congr 1; dsimp only [c]; ring
    have hc_ne : c ≠ 0 := fun hc0 ↦ hu₂_ne (by simpa [hc0] using hu₂_eq)
    by_cases hc_pos : 0 < c
    · refine ⟨fun t ↦ (1 - t) • u₁ + t • u₂, by fun_prop, by simp, by simp, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
      dsimp only
      have hrew : (1 - t) • u₁ + t • u₂ = ((1 - t) + t * c) • u₁ := by rw [hu₂_eq]; module
      rw [hrew]
      have hpos : 0 < (1 - t) + t * c := by
        by_cases ht0' : t = 0
        · subst ht0'; norm_num
        · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
          nlinarith
      intro hmem
      have h := hKcone (inv_pos.mpr hpos) hmem
      rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h
      exact hu₁ h
    · -- `c < 0`: pick `w ∉ span {u₁}` (`d ≥ 2`), choose `u₃ = ±w ∉ K`, concatenate two paths
      have hspan_ne_top : (ℝ ∙ u₁) ≠ ⊤ := by
        intro htop
        have hfr1 : Module.finrank ℝ (ℝ ∙ u₁) = 1 := finrank_span_singleton hu₁_ne
        have hfr2 : Module.finrank ℝ (ℝ ∙ u₁) = d := by
          rw [htop, finrank_top, finrank_euclideanSpace_fin]
        omega
      have hex_w : ∃ w : EuclideanSpace ℝ (Fin d), w ∉ (ℝ ∙ u₁) := by
        by_contra h
        push Not at h
        exact hspan_ne_top (eq_top_iff.mpr fun x _ ↦ h x)
      obtain ⟨w, hw⟩ := hex_w
      have hw_ne : w ≠ 0 := fun h0 ↦ hw (h0 ▸ Submodule.zero_mem _)
      obtain ⟨u₃, hu₃_notK, hu₃_notSpan⟩ :
          ∃ u₃ : EuclideanSpace ℝ (Fin d), u₃ ∉ K ∧ u₃ ∉ (ℝ ∙ u₁) := by
        by_cases hwK : w ∈ K
        · refine ⟨-w, fun hneg ↦ hw_ne (hKpointed w hwK hneg),
            fun hmem ↦ hw (by simpa using Submodule.neg_mem _ hmem)⟩
        · exact ⟨w, hwK, hw⟩
      have hind13 : ∀ r s : ℝ, r • u₁ + s • u₃ = 0 → r = 0 ∧ s = 0 := by
        intro r s hrs
        have hs0 : s = 0 := by
          by_contra hsne
          apply hu₃_notSpan
          have heq : u₃ = (-(r / s)) • u₁ := by
            have h1 : s • u₃ = (-r) • u₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrs
            calc u₃ = s⁻¹ • (s • u₃) := by rw [smul_smul, inv_mul_cancel₀ hsne, one_smul]
              _ = s⁻¹ • ((-r) • u₁) := by rw [h1]
              _ = (-(r / s)) • u₁ := by rw [smul_smul]; congr 1; ring
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₁)
        have hr0 : r = 0 := by
          have h' : r = 0 ∨ u₁ = 0 := by simpa [hs0] using hrs
          exact h'.resolve_right hu₁_ne
        exact ⟨hr0, hs0⟩
      have hind32 : ∀ r s : ℝ, r • u₃ + s • u₂ = 0 → r = 0 ∧ s = 0 := by
        intro r s hrs
        have h1 : (s * c) • u₁ + r • u₃ = 0 := by
          have : (s * c) • u₁ + r • u₃ = r • u₃ + s • u₂ := by rw [hu₂_eq]; module
          rw [this, hrs]
        have ⟨hsc, hr0⟩ := hind13 (s * c) r h1
        exact ⟨hr0, (mul_eq_zero.mp hsc).resolve_right hc_ne⟩
      obtain ⟨γ₁, hγ₁c, hγ₁0, hγ₁1, hγ₁K⟩ := hlinIndep u₁ u₃ hu₁ hu₃_notK hind13
      obtain ⟨γ₂, hγ₂c, hγ₂0, hγ₂1, hγ₂K⟩ := hlinIndep u₃ u₂ hu₃_notK hu₂ hind32
      let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
        fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
      have hcont : Continuous γ := by
        refine Continuous.if_le (hγ₁c.comp (by fun_prop)) (hγ₂c.comp (by fun_prop))
          continuous_id continuous_const ?_
        intro t ht
        rw [ht]
        norm_num [hγ₁1, hγ₂0]
      refine ⟨γ, hcont, by simp [γ, hγ₁0], by norm_num [γ, hγ₂1], fun t ⟨ht0, ht1⟩ ↦ ?_⟩
      dsimp only [γ]
      split_ifs with hle
      · exact hγ₁K (2 * t) ⟨by linarith, by linarith⟩
      · exact hγ₂K (2 * t - 1) ⟨by linarith, by linarith⟩

/-- If `(x, z)` lies in the open chamber `arrOpenCell A Q ∅` of a locally finite set `A`, then
`x` lies in the topological interior of `orderVoronoiDomain A Q`. -/
private lemma mem_interior_orderVoronoiDomain_of_arrOpenCell
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinite A)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : p ∈ arrOpenCell A Q ∅) :
    p.1 ∈ interior (orderVoronoiDomain A Q) := by
  classical
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  have hopen := mem_arrOpenCell_iff.mp hp
  let M : ℝ := (‖p.1‖ + 1) ^ 2 + |p.2| + 1
  have hM : 0 ≤ M := by positivity
  let R : ℝ := 1 + Real.sqrt M + 1
  have hfin : (A ∩ Metric.closedBall p.1 R).Finite := hA.finite_of_subset_closedBall p.1 R
  let near : Finset (EuclideanSpace ℝ (Fin d)) := Q ∪ hfin.toFinset.filter (· ∉ Q)
  let gap : EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦
    |tangentAffine a p.1 - p.2| / (2 * (2 * ‖a‖ + 1))
  have hgap_pos : ∀ a ∈ near, 0 < gap a := by
    intro a ha
    have hne : tangentAffine a p.1 - p.2 ≠ 0 := by
      rcases Finset.mem_union.mp ha with haQ | haOut
      · linarith [hopen.1 a haQ]
      · have hf := Finset.mem_filter.mp haOut
        linarith [hopen.2.2 a ((hfin.mem_toFinset).mp hf.1).1 hf.2 (Finset.notMem_empty _)]
    exact div_pos (abs_pos.mpr hne) (by positivity)
  let δ : ℝ := if h : near.Nonempty then min 1 (near.inf' h gap) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · exact lt_min one_pos ((Finset.lt_inf'_iff h).mpr hgap_pos)
    · exact one_pos
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]; split_ifs; exacts [min_le_left _ _, le_refl 1]
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  have hstep : ‖y - p.1‖ < δ := by rwa [← dist_eq_norm]
  have hp_y : (y, p.2) ∈ arrCell A Q ∅ := by
    rw [mem_arrCell_iff]
    refine ⟨fun q hq ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _), fun b hbA hbQ _ ↦ ?_⟩
    · have hqNear : q ∈ near := Finset.mem_union_left _ hq
      have hδ_le : δ ≤ gap q := by
        dsimp only [δ]; rw [dite_eq_left ⟨q, hqNear⟩]
        exact le_trans (min_le_right _ _) (Finset.inf'_le gap hqNear)
      have h0 : 0 < tangentAffine q p.1 - p.2 := sub_pos.mpr (hopen.1 q hq)
      have hdiff : |tangentAffine q y - tangentAffine q p.1| ≤ 2 * ‖y - p.1‖ * ‖q‖ := by
        have : tangentAffine q y - tangentAffine q p.1 = 2 * ⟪y - p.1, q⟫ := by
          rw [tangentAffine_apply, tangentAffine_apply, inner_sub_left]; ring
        rw [this, abs_mul, abs_of_pos two_pos]
        nlinarith [abs_real_inner_le_norm (y - p.1) q]
      have hlt : 2 * ‖y - p.1‖ * ‖q‖ < tangentAffine q p.1 - p.2 := by
        have h1 : ‖y - p.1‖ < gap q := lt_of_lt_of_le hstep hδ_le
        dsimp only [gap] at h1; rw [abs_of_pos h0] at h1
        have h2 := (lt_div_iff₀ (show 0 < 2 * (2 * ‖q‖ + 1) by positivity)).mp h1
        nlinarith [norm_nonneg (y - p.1), norm_nonneg q]
      linarith [(abs_le.mp hdiff).1]
    · by_cases hball : b ∈ Metric.closedBall p.1 R
      · have hbNear : b ∈ near :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hbA, hball⟩, hbQ⟩)
        have hδ_le : δ ≤ gap b := by
          dsimp only [δ]; rw [dite_eq_left ⟨b, hbNear⟩]
          exact le_trans (min_le_right _ _) (Finset.inf'_le gap hbNear)
        have h0 : tangentAffine b p.1 - p.2 < 0 :=
          sub_neg.mpr (hopen.2.2 b hbA hbQ (Finset.notMem_empty _))
        have hdiff : |tangentAffine b y - tangentAffine b p.1| ≤ 2 * ‖y - p.1‖ * ‖b‖ := by
          have : tangentAffine b y - tangentAffine b p.1 = 2 * ⟪y - p.1, b⟫ := by
            rw [tangentAffine_apply, tangentAffine_apply, inner_sub_left]; ring
          rw [this, abs_mul, abs_of_pos two_pos]
          nlinarith [abs_real_inner_le_norm (y - p.1) b]
        have hlt : 2 * ‖y - p.1‖ * ‖b‖ < -(tangentAffine b p.1 - p.2) := by
          have h1 : ‖y - p.1‖ < gap b := lt_of_lt_of_le hstep hδ_le
          dsimp only [gap] at h1; rw [abs_of_neg h0] at h1
          have h2 := (lt_div_iff₀ (show 0 < 2 * (2 * ‖b‖ + 1) by positivity)).mp h1
          nlinarith [norm_nonneg (y - p.1), norm_nonneg b]
        linarith [(abs_le.mp hdiff).2]
      · rw [Metric.mem_closedBall, not_le] at hball
        have htri : dist b p.1 ≤ dist b y + dist y p.1 := dist_triangle b y p.1
        have hgt : Real.sqrt M < dist y b := by
          rw [dist_comm]; dsimp only [R] at hball; linarith
        have hsq : M < dist y b ^ 2 := by
          have h1 := sq_lt_sq'
            (by linarith [Real.sqrt_nonneg M, dist_nonneg (x := y) (y := b)]) hgt
          rwa [Real.sq_sqrt hM] at h1
        have hyn : ‖y‖ ≤ ‖p.1‖ + 1 := by
          have : ‖y‖ ≤ ‖p.1‖ + ‖y - p.1‖ := by
            calc ‖y‖ = ‖p.1 + (y - p.1)‖ := by congr 1; abel
              _ ≤ ‖p.1‖ + ‖y - p.1‖ := norm_add_le _ _
          linarith
        have hyn_sq : ‖y‖ ^ 2 ≤ (‖p.1‖ + 1) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg y, norm_nonneg p.1]) hyn
        rw [tangentAffine_eq_norm_sq_sub_dist_sq]
        have hp2 : -p.2 ≤ |p.2| := neg_le_abs p.2
        dsimp only [M] at hsq
        linarith
  rw [← fst_image_arrCell_chamber_eq_orderVoronoiDomain]
  exact ⟨(y, p.2), hp_y, rfl⟩

/-- **Theorem 5 (`thm:orderk-vertices`, `d`-cell form, `main.tex:642-665`)**:
For `d ≥ 2`, locally finite `A ⊆ ℝ^d` in general position with `#A ≥ d + 1`, and `k ≥ 2`, every
vertex `Q` of `Del_k(A)` with `A \ Q` nonempty (i.e. `k < #A` when `A` is finite) is a vertex of
some `d`-cell of `Del_k(A)` of generation `2 ≤ g ≤ d`. -/
theorem thm_orderk_vertices_dCell {A : Set (EuclideanSpace ℝ (Fin d))} (hd : 2 ≤ d)
    (hA : IsLocallyFinite A) (hgp : InGeneralPosition A)
    (hAcard : (d + 1 : ℕ∞) ≤ A.encard) {k : ℕ} (hk : 2 ≤ k)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} (hQ : IsOrderKVertex A k Q)
    (hOut : (A \ (Q : Set _)).Nonempty) :
    ∃ (g : ℕ) (V : Finset (Finset (EuclideanSpace ℝ (Fin d)))),
      2 ≤ g ∧ IsOrderKDCellOfGen A k g V ∧ Q ∈ V := by
  classical
  have ⟨hQcard, hch⟩ := (isOrderKVertex_iff_isChamber (by omega)).mp hQ
  have hQA : (Q : Set _) ⊆ A := (isChamber_iff.mp hch).1
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₁, q₂, hqne, huf₁, huf₂⟩ := exists_two_upperFacets_of_depth_ge_two hA hch (by omega)
  obtain ⟨b₀, hb₀A, hb₀NotQ⟩ := hOut
  -- Step 1: Center `dom(Q)` around an interior point `x₀` so `0 ∈ interior C`
  obtain ⟨p₀, hp₀⟩ := (isChamber_iff.mp hch).2
  let x₀ : EuclideanSpace ℝ (Fin d) := p₀.1
  let D : Set (EuclideanSpace ℝ (Fin d)) := orderVoronoiDomain A Q
  have hDclosed : IsClosed D := isClosed_orderVoronoiDomain A Q
  have hDconv : Convex ℝ D := convex_orderVoronoiDomain A Q
  have hx₀_int : x₀ ∈ interior D := mem_interior_orderVoronoiDomain_of_arrOpenCell hA hp₀
  -- Step 2: Shift `C = {u | x₀ + u ∈ D}` and verify its recession cone `K = {u | gauge C u = 0}` is
  -- pointed
  let C : Set (EuclideanSpace ℝ (Fin d)) := (fun u ↦ x₀ + u) ⁻¹' D
  have hCclosed : IsClosed C := hDclosed.preimage (continuous_const.add continuous_id)
  have hCconv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    change x₀ + (a • u + b • v) ∈ D
    have heq : x₀ + (a • u + b • v) = a • (x₀ + u) + b • (x₀ + v) := by
      have h1 : a • (x₀ + u) + b • (x₀ + v) = (a + b) • x₀ + (a • u + b • v) := by module
      rw [h1, hab, one_smul]
    rw [heq]
    exact hDconv hu hv ha hb hab
  have hCnhds : C ∈ nhds (0 : EuclideanSpace ℝ (Fin d)) := by
    have h0int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior C := by
      have heq : interior C = (fun u ↦ x₀ + u) ⁻¹' interior D :=
        ((Homeomorph.addLeft x₀).preimage_interior D).symm
      rw [heq]
      simpa using hx₀_int
    exact mem_interior_iff_mem_nhds.mp h0int
  have hC0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C := mem_of_mem_nhds hCnhds
  have hCabs : Absorbent ℝ C := absorbent_nhds_zero hCnhds
  let K : Set (EuclideanSpace ℝ (Fin d)) := {u | gauge C u = 0}
  have hK_iff : ∀ u, u ∈ K ↔ ∀ t : ℝ, 0 ≤ t → t • u ∈ C := by
    intro u
    change gauge C u = 0 ↔ ∀ t : ℝ, 0 ≤ t → t • u ∈ C
    constructor
    · intro h0 t ht
      have hgt : gauge C (t • u) = 0 := by rw [gauge_smul_of_nonneg ht, h0, smul_zero]
      have hle : gauge C (t • u) ≤ 1 := by linarith
      rw [← hCclosed.closure_eq]
      exact (gauge_le_one_iff_mem_closure hCconv hCnhds).mp hle
    · intro hall
      apply le_antisymm _ (gauge_nonneg u)
      by_contra hpos
      rw [not_le] at hpos
      let t : ℝ := 2 / gauge C u
      have ht0 : 0 ≤ t := div_nonneg (by norm_num) hpos.le
      have hmem : t • u ∈ C := hall t ht0
      have hle1 : gauge C (t • u) ≤ 1 := gauge_le_one_of_mem hmem
      rw [gauge_smul_of_nonneg ht0, smul_eq_mul] at hle1
      have h2 : t * gauge C u = 2 := by dsimp only [t]; field_simp [hpos.ne']
      linarith
  have hKpointed : ∀ u, u ∈ K → -u ∈ K → u = 0 := by
    intro u hu hnu
    have hslope : ∀ q ∈ Q, ∀ b ∈ A, b ∉ Q → ⟪u, q - b⟫ = 0 := by
      intro q hq b hbA hbQ
      have h1 : ∀ t : ℝ, 0 ≤ t → dist (x₀ + t • u) q ^ 2 ≤ dist (x₀ + t • u) b ^ 2 := by
        intro t ht
        have hmem : x₀ + t • u ∈ D := (hK_iff u).mp hu t ht
        have hle := mem_orderVoronoiDomain_iff.mp hmem q hq b hbA hbQ
        exact pow_le_pow_left₀ dist_nonneg hle 2
      have h2 : ∀ t : ℝ, 0 ≤ t → dist (x₀ + t • (-u)) q ^ 2 ≤ dist (x₀ + t • (-u)) b ^ 2 := by
        intro t ht
        have hmem : x₀ + t • (-u) ∈ D := (hK_iff (-u)).mp hnu t ht
        have hle := mem_orderVoronoiDomain_iff.mp hmem q hq b hbA hbQ
        exact pow_le_pow_left₀ dist_nonneg hle 2
      have hge0 : 0 ≤ ⟪u, q - b⟫ := by
        by_contra hlt; rw [not_le] at hlt
        let c0 : ℝ := dist x₀ b ^ 2 - dist x₀ q ^ 2
        let t : ℝ := (|c0| + 1) / (2 * (-(⟪u, q - b⟫)))
        have ht0 : 0 ≤ t := div_nonneg (by positivity) (by linarith)
        have hexp := h1 t ht0
        have hid : dist (x₀ + t • u) b ^ 2 - dist (x₀ + t • u) q ^ 2 =
            c0 + 2 * t * ⟪u, q - b⟫ := by
          dsimp only [c0]
          simp only [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
            real_inner_smul_left, inner_sub_right]
          ring
        have hval : 2 * t * ⟪u, q - b⟫ = -(|c0| + 1) := by
          dsimp only [t]; field_simp [(show ⟪u, q - b⟫ ≠ 0 by linarith)]
        have hle_abs : c0 ≤ |c0| := le_abs_self c0
        linarith
      have hle0 : ⟪u, q - b⟫ ≤ 0 := by
        by_contra hgt; rw [not_le] at hgt
        let c0 : ℝ := dist x₀ b ^ 2 - dist x₀ q ^ 2
        let t : ℝ := (|c0| + 1) / (2 * ⟪u, q - b⟫)
        have ht0 : 0 ≤ t := div_nonneg (by positivity) (by linarith)
        have hexp := h2 t ht0
        have hid : dist (x₀ + t • (-u)) b ^ 2 - dist (x₀ + t • (-u)) q ^ 2 =
            c0 - 2 * t * ⟪u, q - b⟫ := by
          dsimp only [c0]
          simp only [smul_neg, dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
            inner_neg_left, real_inner_smul_left, inner_sub_right]
          ring
        have hval : 2 * t * ⟪u, q - b⟫ = |c0| + 1 := by
          dsimp only [t]; field_simp [hgt.ne']
        have hle_abs : c0 ≤ |c0| := le_abs_self c0
        linarith
      linarith
    -- Every `a ∈ A` has `⟪u, a - b₀⟫ = 0`: for `a ∈ Q`, direct; for `a ∈ A \ Q`, via `q₁ ∈ Q`!
    have hall_orth : ∀ a ∈ A, ⟪u, a - b₀⟫ = 0 := by
      intro a haA
      by_cases haQ : a ∈ Q
      · exact hslope a haQ b₀ hb₀A hb₀NotQ
      · have hq₁Q : q₁ ∈ Q := (isUpperFacet_iff.mp huf₁).1
        have h1 := hslope q₁ hq₁Q b₀ hb₀A hb₀NotQ
        have h2 := hslope q₁ hq₁Q a haA haQ
        have hdiff : a - b₀ = (q₁ - b₀) - (q₁ - a) := by abel
        rw [hdiff, inner_sub_right, h1, h2, sub_self]
    -- Since `#A ≥ d + 1` and `InGeneralPosition A`, `A` cannot lie in a hyperplane `⟪u, · - b₀⟫ =
    -- 0`
    by_contra hu_ne
    have hA_fin : ∃ T : Finset (EuclideanSpace ℝ (Fin d)), (T : Set _) ⊆ A ∧ T.card = d + 1 := by
      by_cases hfin : A.Finite
      · have hle : d + 1 ≤ hfin.toFinset.card := by
          rw [← ENat.natCast_le_natCast, ← Set.encard_coe_eq_coe_finsetCard,
            Set.Finite.coe_toFinset]
          exact hAcard
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
        exact ⟨T, fun x hx ↦ hfin.mem_toFinset.mp (hTsub hx), hTcard⟩
      · exact Set.Infinite.exists_subset_card_eq hfin (d + 1)
    obtain ⟨T, hTA, hTcard⟩ := hA_fin
    have hhyper := (EuclideanSpace.inAffineGeneralPosition_iff_forall_inner A).mp hgp.affine
      u hu_ne ⟪u, b₀⟫ T hTA (fun x hx ↦ by
        have h0 := hall_orth x (hTA hx)
        rw [inner_sub_right] at h0
        linarith)
    omega
  -- Step 3: Show at least two distinct `D_q` meet `frontier D`
  let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Q.inf' hQne fun q ↦ tangentAffine q x
  let Dface : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ {x ∈ frontier D | ∀ q' ∈ Q, tangentAffine q x ≤ tangentAffine q' x}
  -- Helper: from any `x_start ∈ interior D` with `f_{q_a}(x_start) < f_{q_b}(x_start)`, a ray exits
  -- `D` keeping `f_{q_a} < f_{q_b}`!
  have hexit : ∀ {qa qb : EuclideanSpace ℝ (Fin d)},
      qa ∈ Q → qb ∈ Q → qa ≠ qb →
      (∃ x ∈ interior D, tangentAffine qa x < tangentAffine qb x) →
      ∃ y ∈ frontier D, tangentAffine qa y < tangentAffine qb y := by
    intro qa qb hqaQ hqbQ hqab ⟨xs, hxs_int, hxs_lt⟩
    -- Non-collinearity of `{qa, qb, b₀}` under `d ≥ 2` and `InGeneralPosition A`
    let B₃ : Finset (EuclideanSpace ℝ (Fin d)) := {qa, qb, b₀}
    have hqa_b₀ : qa ≠ b₀ := fun h ↦ hb₀NotQ (h ▸ hqaQ)
    have hqb_b₀ : qb ≠ b₀ := fun h ↦ hb₀NotQ (h ▸ hqbQ)
    have hB₃card : B₃.card = 3 := by
      dsimp only [B₃]
      rw [Finset.card_insert_of_notMem (by simp [hqab, hqa_b₀]), Finset.card_pair hqb_b₀]
    have hB₃ind : AffineIndependent ℝ ((↑) : B₃ → EuclideanSpace ℝ (Fin d)) :=
      hgp.affineIndependent (by
        intro z hz; simp only [B₃, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exacts [hQA hqaQ, hQA hqbQ, hb₀A]) (by omega)
    let w1 : EuclideanSpace ℝ (Fin d) := qb - qa
    let w2 : EuclideanSpace ℝ (Fin d) := b₀ - qa
    have hw1_ne : w1 ≠ 0 := sub_ne_zero.mpr hqab.symm
    have hnot_dep : ∀ c : ℝ, w2 ≠ c • w1 := by
      intro c hc
      let f : B₃ → ℝ := fun z ↦
        if z.1 = b₀ then 1 else if z.1 = qb then -c else c - 1
      have hsum : ∑ z : B₃, f z = 0 := by
        have huniv : (Finset.univ : Finset B₃) =
            {⟨b₀, by simp [B₃]⟩, ⟨qb, by simp [B₃]⟩, ⟨qa, by simp [B₃]⟩} := by
          ext ⟨z, hz⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
            true_iff]
          simp only [B₃, Finset.mem_insert, Finset.mem_singleton] at hz
          tauto
        rw [huniv, Finset.sum_insert (by simp [hqb_b₀.symm, hqa_b₀.symm]),
          Finset.sum_pair (by intro h; exact hqab.symm (congrArg Subtype.val h))]
        simp [f, hqb_b₀, hqa_b₀, hqab]
        ring
      have hvec : Finset.univ.weightedVSub (fun z : B₃ ↦ z.1) f = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum qa]
        simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub]
        have huniv : (Finset.univ : Finset B₃) =
            {⟨b₀, by simp [B₃]⟩, ⟨qb, by simp [B₃]⟩, ⟨qa, by simp [B₃]⟩} := by
          ext ⟨z, hz⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
            true_iff]
          simp only [B₃, Finset.mem_insert, Finset.mem_singleton] at hz
          tauto
        rw [huniv, Finset.sum_insert (by simp [hqb_b₀.symm, hqa_b₀.symm]),
          Finset.sum_pair (by intro h; exact hqab.symm (congrArg Subtype.val h))]
        simp only [f, ite_true, ite_eq_right hqb_b₀, ite_eq_right hqa_b₀, ite_eq_right hqab,
          one_smul, sub_self, smul_zero, add_zero]
        change w2 + (-c) • w1 = 0
        rw [hc]; module
      have hf0 := hB₃ind Finset.univ f hsum hvec ⟨b₀, by simp [B₃]⟩ (Finset.mem_univ _)
      simp [f] at hf0
    -- Choose `v` with `⟪v, qb - qa⟫ ≥ 0` and `⟪v, b₀ - qa⟫ > 0`
    let α : ℝ := min 0 (⟪w2, w1⟫ / ‖w1‖ ^ 2)
    let v : EuclideanSpace ℝ (Fin d) := w2 - α • w1
    have hv1 : 0 ≤ ⟪v, w1⟫ := by
      dsimp only [v, α]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hw1_pos : 0 < ‖w1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw1_ne)
      rcases min_cases 0 (⟪w2, w1⟫ / ‖w1‖ ^ 2) with ⟨h0, hle⟩ | ⟨h1, hle⟩
      · rw [h0, zero_mul, sub_zero]
        exact (div_nonneg_iff.mp hle).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      · rw [h1, div_mul_cancel₀ _ hw1_pos.ne', sub_self]
    have hv2 : 0 < ⟪v, w2⟫ := by
      dsimp only [v, α]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hcomm : ⟪w1, w2⟫ = ⟪w2, w1⟫ := real_inner_comm w2 w1
      rw [hcomm]
      have hw1_pos : 0 < ‖w1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw1_ne)
      rcases min_cases 0 (⟪w2, w1⟫ / ‖w1‖ ^ 2) with ⟨h0, _⟩ | ⟨h1, _⟩
      · rw [h0, zero_mul, sub_zero]
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqa_b₀.symm))
      · rw [h1]
        have hnorm_pos : 0 < ‖w2 - (⟪w2, w1⟫ / ‖w1‖ ^ 2) • w1‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hnot_dep _)))
        have hexp : ‖w2 - (⟪w2, w1⟫ / ‖w1‖ ^ 2) • w1‖ ^ 2 =
            ‖w2‖ ^ 2 - (⟪w2, w1⟫ / ‖w1‖ ^ 2) * ⟪w2, w1⟫ := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right]
          field_simp [hw1_pos.ne']
          ring
        linarith
    -- Along ray `xs + t • v`, `f_{qa} < f_{qb}` persists for all `t ≥ 0`, while `f_{b₀} > f_{qa}`
    -- for large `t`
    have hpers : ∀ t : ℝ, 0 ≤ t →
      tangentAffine qa (xs + t • v) < tangentAffine qb (xs + t • v) := by
      intro t ht
      rw [tangentAffine_add_smul, tangentAffine_add_smul]
      have : 2 * t * ⟪v, qb⟫ - 2 * t * ⟪v, qa⟫ = 2 * t * ⟪v, w1⟫ := by
        dsimp only [w1]; rw [inner_sub_right]; ring
      nlinarith
    have hexit_ray : ∃ t : ℝ, 0 < t ∧ xs + t • v ∉ D := by
      let c0 : ℝ := tangentAffine qa xs - tangentAffine b₀ xs
      let t : ℝ := (|c0| + 1) / (2 * ⟪v, w2⟫)
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      refine ⟨t, ht_pos, fun hmem ↦ ?_⟩
      have hle := mem_orderVoronoiDomain_iff.mp hmem qa hqaQ b₀ hb₀A hb₀NotQ
      have haff : tangentAffine b₀ (xs + t • v) - tangentAffine qa (xs + t • v) =
          -c0 + 2 * t * ⟪v, w2⟫ := by
        dsimp only [c0, w2]
        rw [tangentAffine_add_smul, tangentAffine_add_smul, inner_sub_right]
        ring
      have hval : 2 * t * ⟪v, w2⟫ = |c0| + 1 := by
        dsimp only [t]; field_simp [hv2.ne']
      have hgt : tangentAffine qa (xs + t • v) < tangentAffine b₀ (xs + t • v) := by
        have := le_abs_self c0; linarith
      rw [tangentAffine_eq_norm_sq_sub_dist_sq, tangentAffine_eq_norm_sq_sub_dist_sq] at hgt
      have hsq : dist (xs + t • v) qa ^ 2 ≤ dist (xs + t • v) b₀ ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hle 2
      linarith
    obtain ⟨t₁, ht₁_pos, ht₁_out⟩ := hexit_ray
    let S_t : Set ℝ := {t : ℝ | 0 ≤ t ∧ xs + t • v ∈ D}
    have hSt_ne : S_t.Nonempty := ⟨0, le_refl 0, by simpa using interior_subset hxs_int⟩
    have hSt_bdd : BddAbove S_t := by
      refine ⟨t₁, fun t ⟨ht0, htD⟩ ↦ ?_⟩
      by_contra hgt
      rw [not_le] at hgt
      have hconv_pt : xs + t₁ • v ∈ D := by
        have hfrac0 : 0 ≤ t₁ / t := div_nonneg ht₁_pos.le ht0
        have hfrac1 : 0 ≤ 1 - t₁ / t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hgt.le)
        have hcomb : (1 - t₁ / t) • xs + (t₁ / t) • (xs + t • v) = xs + t₁ • v := by
          rw [smul_add, smul_smul, div_mul_cancel₀ _ (by linarith), ← add_assoc, ← add_smul,
            sub_add_cancel, one_smul]
        rw [← hcomb]
        exact hDconv (interior_subset hxs_int) htD hfrac1 hfrac0 (by ring)
      exact ht₁_out hconv_pt
    let tStar : ℝ := sSup S_t
    have htStar0 : 0 ≤ tStar := le_csSup hSt_bdd ⟨le_refl 0, by simpa using interior_subset hxs_int⟩
    have hy_mem : xs + tStar • v ∈ D := by
      rw [← hDclosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      by_cases hv0 : ‖v‖ = 0
      · exact ⟨xs, interior_subset hxs_int, by
          have hvz : v = 0 := norm_eq_zero.mp hv0
          simp [hvz, hε]⟩
      · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
        obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup hSt_ne
          (show tStar - ε / (2 * ‖v‖) < tStar by
            linarith [div_pos hε (by positivity : 0 < 2 * ‖v‖)])
        refine ⟨xs + t • v, htS.2, ?_⟩
        rw [dist_eq_norm, show xs + tStar • v - (xs + t • v) = (tStar - t) • v by module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_csSup hSt_bdd htS))]
        have : (tStar - t) * ‖v‖ < ε / (2 * ‖v‖) * ‖v‖ :=
          mul_lt_mul_of_pos_right (by linarith) hv_pos
        have h2 : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv0]
        linarith
    have hy_not_int : xs + tStar • v ∉ interior D := by
      intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨δ, hδ, hball⟩ := hint
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hv2; exact lt_irrefl 0 hv2
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let ε : ℝ := δ / (2 * ‖v‖)
      have hε_pos : 0 < ε := div_pos hδ (by positivity)
      have hmem_ball : xs + (tStar + ε) • v ∈ Metric.ball (xs + tStar • v) δ := by
        rw [Metric.mem_ball, dist_eq_norm,
          show xs + (tStar + ε) • v - (xs + tStar • v) = ε • v by module,
          norm_smul, Real.norm_of_nonneg hε_pos.le]
        have : ε * ‖v‖ = δ / 2 := by dsimp only [ε]; field_simp [hv_pos.ne']
        linarith
      have hle_sup : tStar + ε ≤ tStar :=
        le_csSup hSt_bdd ⟨by linarith, hball hmem_ball⟩
      linarith
    exact ⟨xs + tStar • v, ⟨subset_closure hy_mem, hy_not_int⟩, hpers tStar htStar0⟩
  -- Produce `y₁, y₂ ∈ frontier D` with `y₁ ∈ Dface qa` and `y₂ ∉ Dface qa`
  have hxs_from_uf : ∀ {q : EuclideanSpace ℝ (Fin d)}, IsUpperFacet A Q q →
      ∃ x ∈ interior D, ∀ q' ∈ Q, q' ≠ q → tangentAffine q x < tangentAffine q' x := by
    intro q huf
    obtain ⟨hqQ, p, hp⟩ := isUpperFacet_iff.mp huf
    obtain ⟨ε₀, hε₀, hpres⟩ := exists_pos_preserve_arrOpenCell_strict hA hp (v := (0, -1))
    have hpOpen := mem_arrOpenCell_iff.mp hp
    have hpr := hpres ε₀ hε₀ (le_refl ε₀)
    -- At `p + ε₀ • (0, -1) = (p.1, p.2 - ε₀)`, it lies in `arrOpenCell A Q ∅`!
    have hp_ch : (p.1, p.2 - ε₀) ∈ arrOpenCell A Q ∅ := by
      rw [mem_arrOpenCell_iff]
      refine ⟨fun q' hq' ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _), fun b hbA hbQ _ ↦ ?_⟩
      · by_cases hEq : q' = q
        · subst hEq; linarith [hpOpen.2.1 q' (Finset.mem_singleton_self q')]
        · have h1 := hpr.1 q' (Finset.mem_erase.mpr ⟨hEq, hq'⟩)
          simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero,
            add_zero, smul_eq_mul, mul_neg, mul_one] at h1
          linarith
      · have h1 := hpr.2 b hbA (fun h ↦ hbQ (Finset.mem_of_mem_erase h))
          (fun h ↦ hbQ (Finset.mem_singleton.mp h ▸ hqQ))
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero,
          add_zero, smul_eq_mul, mul_neg, mul_one] at h1
        linarith
    have hp1_int : p.1 ∈ interior D :=
      mem_interior_orderVoronoiDomain_of_arrOpenCell hA (p := (p.1, p.2 - ε₀)) hp_ch
    refine ⟨p.1, hp1_int, fun q' hq' hq'ne ↦ ?_⟩
    have h1 := hpOpen.1 q' (Finset.mem_erase.mpr ⟨hq'ne, hq'⟩)
    have h2 := hpOpen.2.1 q (Finset.mem_singleton_self q)
    linarith
  obtain ⟨x₁, hx₁_int, hx₁_min⟩ := hxs_from_uf huf₁
  obtain ⟨x₂, hx₂_int, hx₂_min⟩ := hxs_from_uf huf₂
  have hq₁Q : q₁ ∈ Q := (isUpperFacet_iff.mp huf₁).1
  have hq₂Q : q₂ ∈ Q := (isUpperFacet_iff.mp huf₂).1
  obtain ⟨y₁, hy₁_fr, hy₁_lt⟩ := hexit hq₁Q hq₂Q hqne ⟨x₁, hx₁_int, hx₁_min q₂ hq₂Q hqne.symm⟩
  obtain ⟨qa, hqaQ, hqa_min⟩ := Finset.exists_min_image Q (fun q ↦ tangentAffine q y₁) hQne
  have hy₁_Dface : y₁ ∈ Dface qa := ⟨hy₁_fr, hqa_min⟩
  have hqa_ne_q₂ : qa ≠ q₂ := fun h ↦ by
    have := hqa_min q₁ hq₁Q; rw [h] at this; linarith
  obtain ⟨y₂, hy₂_fr, hy₂_lt⟩ :=
    hexit hq₂Q hqaQ hqa_ne_q₂.symm ⟨x₂, hx₂_int, hx₂_min qa hqaQ hqa_ne_q₂⟩
  -- Step 4: Connect `y₁` and `y₂` by a continuous path `φ : [0, 1] → frontier D` using `gauge C`
  have hu₁_gauge : gauge C (y₁ - x₀) = 1 := by
    rw [gauge_eq_one_iff_mem_frontier hCconv hCnhds]
    have hfr : frontier C = (fun u ↦ x₀ + u) ⁻¹' frontier D :=
      ((Homeomorph.addLeft x₀).preimage_frontier D).symm
    rw [hfr]
    simpa [add_sub_cancel] using hy₁_fr
  have hu₂_gauge : gauge C (y₂ - x₀) = 1 := by
    rw [gauge_eq_one_iff_mem_frontier hCconv hCnhds]
    have hfr : frontier C = (fun u ↦ x₀ + u) ⁻¹' frontier D :=
      ((Homeomorph.addLeft x₀).preimage_frontier D).symm
    rw [hfr]
    simpa [add_sub_cancel] using hy₂_fr
  have hKconv : Convex ℝ K := by
    intro u hu v hv a b ha hb _
    change gauge C (a • u + b • v) = 0
    apply le_antisymm _ (gauge_nonneg _)
    calc gauge C (a • u + b • v) ≤ gauge C (a • u) + gauge C (b • v) :=
      gauge_add_le hCconv hCabs _ _
      _ = a * gauge C u + b * gauge C v := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]; simp
      _ = 0 := by rw [show gauge C u = 0 from hu, show gauge C v = 0 from hv]; ring
  have hKcone : ∀ ⦃c : ℝ⦄ ⦃u : EuclideanSpace ℝ (Fin d)⦄, 0 < c → u ∈ K → c • u ∈ K := by
    intro c u hc hu
    change gauge C (c • u) = 0
    rw [gauge_smul_of_nonneg hc.le, smul_eq_mul, hu, mul_zero]
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγK⟩ := exists_path_avoiding_pointed_cone hd
    (show (0 : EuclideanSpace ℝ (Fin d)) ∈ K from gauge_zero) hKconv hKcone hKpointed
    (show y₁ - x₀ ∉ K by change gauge C (y₁ - x₀) ≠ 0; linarith)
    (show y₂ - x₀ ∉ K by change gauge C (y₂ - x₀) ≠ 0; linarith)
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + (gauge C (γ t))⁻¹ • γ t
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t ↦ (gauge C (γ t))⁻¹) (Set.Icc (0 : ℝ) 1) :=
      ContinuousOn.inv₀ ((continuous_gauge hCconv hCnhds).comp hγ_cont).continuousOn
        (fun t ht ↦ hγK t ht)
    exact continuousOn_const.add (hinv.smul hγ_cont.continuousOn)
  have hφ_fr : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ∈ frontier D := by
    intro t ht
    have hpos : 0 < gauge C (γ t) := lt_of_le_of_ne (gauge_nonneg _) (Ne.symm (hγK t ht))
    have h1 : gauge C ((gauge C (γ t))⁻¹ • γ t) = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    have hmemC : (gauge C (γ t))⁻¹ • γ t ∈ frontier C :=
      (gauge_eq_one_iff_mem_frontier hCconv hCnhds).mp h1
    have hfr : frontier C = (fun u ↦ x₀ + u) ⁻¹' frontier D :=
      ((Homeomorph.addLeft x₀).preimage_frontier D).symm
    rw [hfr] at hmemC
    exact hmemC
  have hφ0 : φ 0 = y₁ := by simp [φ, hγ0, hu₁_gauge]
  have hφ1 : φ 1 = y₂ := by simp [φ, hγ1, hu₂_gauge]
  -- Step 5: Connectedness of `[0, 1]` yields `t* ∈ [0, 1]` with `φ t* ∈ Dface qa ∩ Dface qb` (`qb ≠
  -- qa`)
  let U₁ : Set ℝ := Set.Icc 0 1 ∩ {t | ∀ q' ∈ Q, tangentAffine qa (φ t) ≤ tangentAffine q' (φ t)}
  let U₂ : Set ℝ := Set.Icc 0 1 ∩
    ⋃ q ∈ Q.erase qa, {t | ∀ q' ∈ Q, tangentAffine q (φ t) ≤ tangentAffine q' (φ t)}
  have hcont_aff : ∀ q : EuclideanSpace ℝ (Fin d), Continuous (fun x ↦ tangentAffine q x) :=
    fun q ↦ by
    have : (fun x ↦ tangentAffine q x) = fun x ↦ 2 * ⟪x, q⟫ - ‖q‖ ^ 2 :=
      funext fun x ↦ tangentAffine_apply q x
    rw [this]; fun_prop
  have hclosed_one : ∀ q : EuclideanSpace ℝ (Fin d),
      IsClosed (Set.Icc (0 : ℝ) 1 ∩ {t | ∀ q' ∈ Q, tangentAffine q (φ t) ≤
        tangentAffine q' (φ t)}) := by
    intro q
    have heq : Set.Icc (0 : ℝ) 1 ∩ {t | ∀ q' ∈ Q, tangentAffine q (φ t) ≤ tangentAffine q' (φ t)} =
        ⋂ q' ∈ Q, Set.Icc (0 : ℝ) 1 ∩ {t | tangentAffine q (φ t) ≤ tangentAffine q' (φ t)} := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun ⟨ht, h⟩ q' hq' ↦ ⟨ht, h q' hq'⟩,
        fun h ↦ ⟨(h qa hqaQ).1, fun q' hq' ↦ (h q' hq').2⟩⟩
    rw [heq]
    refine isClosed_biInter fun q' _ ↦ ?_
    have hcont_diff : ContinuousOn (fun t ↦ tangentAffine q' (φ t) - tangentAffine q (φ t))
        (Set.Icc (0 : ℝ) 1) :=
      ((hcont_aff q').comp_continuousOn hφ_cont).sub ((hcont_aff q).comp_continuousOn hφ_cont)
    have hpre : Set.Icc (0 : ℝ) 1 ∩ {t | tangentAffine q (φ t) ≤ tangentAffine q' (φ t)} =
        Set.Icc (0 : ℝ) 1 ∩
          (fun t ↦ tangentAffine q' (φ t) - tangentAffine q (φ t)) ⁻¹' Set.Ici 0 := by
      ext t; simp [sub_nonneg]
    rw [hpre]
    exact hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hU₁_closed : IsClosed U₁ := hclosed_one qa
  have hU₂_closed : IsClosed U₂ := by
    have heq : U₂ = ⋃ q ∈ Q.erase qa,
        (Set.Icc (0 : ℝ) 1 ∩ {t | ∀ q' ∈ Q, tangentAffine q (φ t) ≤ tangentAffine q' (φ t)}) := by
      ext t; simp [U₂]
    rw [heq]
    exact (Q.erase qa).finite_toSet.isClosed_biUnion fun q _ ↦ hclosed_one q
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro t ht
    obtain ⟨q, hqQ, hqmin⟩ := Finset.exists_min_image Q (fun q ↦ tangentAffine q (φ t)) hQne
    by_cases hqa : q = qa
    · left; exact ⟨ht, hqa ▸ hqmin⟩
    · right; exact ⟨ht, Set.mem_biUnion (Finset.mem_erase.mpr ⟨hqa, hqQ⟩) hqmin⟩
  have hmeet : (Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub := (isPreconnected_iff_subset_of_disjoint_closed.mp
      (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected)
      U₁ U₂ hU₁_closed hU₂_closed hcover hemp
    rcases hsub with hsub1 | hsub2
    · have h1 := (hsub1 ⟨by norm_num, le_refl 1⟩).2 q₂ hq₂Q
      rw [hφ1] at h1
      linarith
    · have h0 := (hsub2 ⟨le_refl 0, by norm_num⟩).2
      rw [Set.mem_iUnion₂] at h0
      obtain ⟨q, hqE, hqmin⟩ := h0
      have hmin1 := hqmin qa hqaQ
      rw [hφ0] at hmin1
      have hmin2 := hqa_min q (Finset.mem_of_mem_erase hqE)
      -- Wait: if `f_q(y₁) = f_{qa}(y₁)` then `y₁` itself ALREADY achieves the intersection `U₁ ∩
      -- U₂`!
      have h0_U₁ : (0 : ℝ) ∈ U₁ :=
        ⟨⟨le_refl 0, by norm_num⟩, fun q' hq' ↦ by rw [hφ0]; exact hqa_min q' hq'⟩
      have h0_U₂ : (0 : ℝ) ∈ U₂ := ⟨⟨le_refl 0, by norm_num⟩, Set.mem_biUnion hqE hqmin⟩
      have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) :=
        ⟨⟨le_refl 0, by norm_num⟩, h0_U₁, h0_U₂⟩
      rw [hemp] at hmem
      exact hmem
  obtain ⟨tStar, htStar, htU₁, htU₂⟩ := hmeet
  obtain ⟨qb, hqbE, hqb_min⟩ := Set.mem_iUnion₂.mp htU₂.2
  have hqb_ne : qb ≠ qa := (Finset.mem_erase.mp hqbE).1
  have hqbQ : qb ∈ Q := (Finset.mem_erase.mp hqbE).2
  let xStar : EuclideanSpace ℝ (Fin d) := φ tStar
  have hxStar_fr : xStar ∈ frontier D := hφ_fr tStar htStar
  have hxStar_D : xStar ∈ D := hDclosed.closure_eq ▸ hxStar_fr.1
  let zStar : ℝ := tangentAffine qa xStar
  have hz_eq_qb : zStar = tangentAffine qb xStar :=
    le_antisymm (htU₁.2 qb hqbQ) (hqb_min qa hqaQ)
  have hz_le_Q : ∀ q ∈ Q, zStar ≤ tangentAffine q xStar := htU₁.2
  have hz_ge_Out : ∀ b ∈ A, b ∉ Q → tangentAffine b xStar ≤ zStar := by
    intro b hbA hbQ
    have hle := mem_orderVoronoiDomain_iff.mp hxStar_D qa hqaQ b hbA hbQ
    have hsq : dist xStar qa ^ 2 ≤ dist xStar b ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
    dsimp only [zStar]
    rw [tangentAffine_eq_norm_sq_sub_dist_sq, tangentAffine_eq_norm_sq_sub_dist_sq]
    linarith
  -- Since `xStar ∈ frontier D`, some `bStar ∈ A \ Q` must attain `tangentAffine bStar xStar =
  -- zStar`!
  have hex_bStar : ∃ bStar ∈ A, bStar ∉ Q ∧ tangentAffine bStar xStar = zStar := by
    by_contra hno
    push Not at hno
    -- If every `b ∈ A \ Q` had strict `<`, then `(xStar, zStar - ε)` would lie in `arrOpenCell A Q
    -- ∅`, placing `xStar ∈ interior D`!
    have hstrict_out : ∀ b ∈ A, b ∉ Q → tangentAffine b xStar < zStar :=
      fun b hbA hbQ ↦ lt_of_le_of_ne (hz_ge_Out b hbA hbQ) (hno b hbA hbQ)
    -- Bound all `b ∈ A \ Q` with `tangentAffine b xStar ≥ zStar - 1` inside a finite closed ball
    let M : ℝ := ‖xStar‖ ^ 2 - (zStar - 1)
    let R : ℝ := Real.sqrt (max M 0) + 1
    have hfin : (A ∩ Metric.closedBall xStar R).Finite := hA.finite_of_subset_closedBall xStar R
    let outNear : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset.filter (· ∉ Q)
    let ε : ℝ := if h : outNear.Nonempty then
      min (1 / 2) ((outNear.inf' h fun b ↦ zStar - tangentAffine b xStar) / 2) else 1 / 2
    have hε_pos : 0 < ε := by
      dsimp only [ε]; split_ifs with h
      · refine lt_min (by norm_num) (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb ↦ ?_) two_pos)
        have hf := Finset.mem_filter.mp hb
        exact sub_pos.mpr (hstrict_out b ((hfin.mem_toFinset).mp hf.1).1 hf.2)
      · norm_num
    have hε_le : ε ≤ 1 / 2 := by dsimp only [ε]; split_ifs; exacts [min_le_left _ _, le_refl _]
    have hp_open : (xStar, zStar - ε) ∈ arrOpenCell A Q ∅ := by
      rw [mem_arrOpenCell_iff]
      refine ⟨fun q hq ↦ by linarith [hz_le_Q q hq],
        fun _ h ↦ absurd h (Finset.notMem_empty _), fun b hbA hbQ _ ↦ ?_⟩
      by_cases hball : b ∈ Metric.closedBall xStar R
      · have hbNear : b ∈ outNear :=
          Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hbA, hball⟩, hbQ⟩
        have hle : ε ≤ (zStar - tangentAffine b xStar) / 2 := by
          dsimp only [ε]; rw [dite_eq_left ⟨b, hbNear⟩]
          exact le_trans (min_le_right _ _)
            (div_le_div_of_nonneg_right (Finset.inf'_le _ hbNear) (by norm_num))
        have hpos : 0 < zStar - tangentAffine b xStar := sub_pos.mpr (hstrict_out b hbA hbQ)
        linarith
      · rw [Metric.mem_closedBall, not_le] at hball
        have hgt : Real.sqrt (max M 0) < dist xStar b := by
          rw [dist_comm]; dsimp only [R] at hball; linarith
        have hsq : max M 0 < dist xStar b ^ 2 := by
          have h1 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg (max M 0)) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (le_max_right M 0)] at h1
        rw [tangentAffine_eq_norm_sq_sub_dist_sq]
        have hM_le : M ≤ max M 0 := le_max_left M 0
        dsimp only [M] at hM_le
        linarith
    exact hxStar_fr.2 (mem_interior_orderVoronoiDomain_of_arrOpenCell hA hp_open)
  -- Step 6: Build the rhomboid `ρ₀` realized by `(xStar, zStar)` and extend it to a `(d +
  -- 1)`-rhomboid!
  obtain ⟨bStar, hbStarA, hbStarNotQ, hbStarHit⟩ := hex_bStar
  have hr_nonneg : 0 ≤ ‖xStar‖ ^ 2 - zStar := sub_nonneg.mpr (tangentAffine_le_norm_sq qa xStar)
  let rStar : ℝ := Real.sqrt (‖xStar‖ ^ 2 - zStar)
  have hfin_ball : (A ∩ Metric.closedBall xStar rStar).Finite :=
    hA.finite_of_subset_closedBall xStar rStar
  let aIn₀ : Finset (EuclideanSpace ℝ (Fin d)) :=
    hfin_ball.toFinset.filter fun a ↦ zStar < tangentAffine a xStar
  let aOn₀ : Finset (EuclideanSpace ℝ (Fin d)) :=
    hfin_ball.toFinset.filter fun a ↦ zStar = tangentAffine a xStar
  have hmem_ball_of_le : ∀ a ∈ A, zStar ≤ tangentAffine a xStar →
    a ∈ Metric.closedBall xStar rStar := by
    intro a haA hle
    rw [Metric.mem_closedBall, dist_comm]
    rw [tangentAffine_eq_norm_sq_sub_dist_sq] at hle
    have hsq : dist xStar a ^ 2 ≤ rStar ^ 2 := by rw [Real.sq_sqrt hr_nonneg]; linarith
    nlinarith [dist_nonneg (x := xStar) (y := a), Real.sqrt_nonneg (‖xStar‖ ^ 2 - zStar)]
  have hp₀_open : (xStar, zStar) ∈ arrOpenCell A aIn₀ aOn₀ := by
    rw [mem_arrOpenCell_iff]
    refine ⟨fun a ha ↦ (Finset.mem_filter.mp ha).2,
      fun a ha ↦ (Finset.mem_filter.mp ha).2, fun a haA ha1 ha2 ↦ ?_⟩
    by_contra hle
    rw [not_lt] at hle
    have hball : a ∈ Metric.closedBall xStar rStar := hmem_ball_of_le a haA hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ha1 (Finset.mem_filter.mpr ⟨hfin_ball.mem_toFinset.mpr ⟨haA, hball⟩, hlt⟩)
    · exact ha2 (Finset.mem_filter.mpr ⟨hfin_ball.mem_toFinset.mpr ⟨haA, hball⟩, heq⟩)
  have haIn₀_A : (aIn₀ : Set _) ⊆ A := fun a ha ↦
    (hfin_ball.mem_toFinset.mp (Finset.mem_filter.mp ha).1).1
  have haOn₀_A : (aOn₀ : Set _) ⊆ A := fun a ha ↦
    (hfin_ball.mem_toFinset.mp (Finset.mem_filter.mp ha).1).1
  have hdisj₀ : Disjoint aIn₀ aOn₀ := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hqa_On₀ : qa ∈ aOn₀ :=
    Finset.mem_filter.mpr ⟨hfin_ball.mem_toFinset.mpr ⟨hQA hqaQ,
      hmem_ball_of_le qa (hQA hqaQ) (le_refl _)⟩, rfl⟩
  have hqb_On₀ : qb ∈ aOn₀ :=
    Finset.mem_filter.mpr ⟨hfin_ball.mem_toFinset.mpr ⟨hQA hqbQ,
      hmem_ball_of_le qb (hQA hqbQ) (le_of_eq hz_eq_qb)⟩, hz_eq_qb⟩
  have hbStar_On₀ : bStar ∈ aOn₀ :=
    Finset.mem_filter.mpr ⟨hfin_ball.mem_toFinset.mpr ⟨hbStarA,
      hmem_ball_of_le bStar hbStarA (le_of_eq hbStarHit.symm)⟩, hbStarHit.symm⟩
  have hreal₀ : IsRealizedBySphere A aIn₀ aOn₀ :=
    (isRealizedBySphere_iff_arrOpenCell_nonempty_of_nonempty haIn₀_A haOn₀_A
      (Or.inr ⟨qa, hqa_On₀⟩)).mpr ⟨(xStar, zStar), hp₀_open⟩
  let ρ₀ : Rhomboid A := ⟨aIn₀, aOn₀, haIn₀_A, haOn₀_A, hdisj₀, hreal₀⟩
  obtain ⟨ρTop, hface, hdimTop⟩ := ρ₀.exists_topRhomboid_isFace hA hgp hAcard
  have hface' := Rhomboid.isFace_iff.mp hface
  -- Check `Q ∈ ρTop.sliceVertices k` and `2 ≤ ρTop.generation k ≤ d`
  have haIn₀_sub_Q : aIn₀ ⊆ Q := by
    intro a ha
    have haA : a ∈ A := haIn₀_A ha
    have hlt : zStar < tangentAffine a xStar := (Finset.mem_filter.mp ha).2
    by_contra haNotQ
    linarith [hz_ge_Out a haA haNotQ]
  have hQ_sub_U₀ : Q ⊆ aIn₀ ∪ aOn₀ := by
    intro q hq
    have hle := hz_le_Q q hq
    have hball := hmem_ball_of_le q (hQA hq) hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfin_ball.mem_toFinset.mpr ⟨hQA hq,
      hball⟩, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfin_ball.mem_toFinset.mpr ⟨hQA hq,
      hball⟩, heq⟩)
  have hInTop_sub_Q : ρTop.aIn ⊆ Q := hface'.1.trans haIn₀_sub_Q
  have hQ_sub_UTop : Q ⊆ ρTop.aIn ∪ ρTop.aOn := hQ_sub_U₀.trans hface'.2
  have hQ_slice : Q ∈ ρTop.sliceVertices k :=
    Rhomboid.mem_sliceVertices_iff.mpr ⟨hInTop_sub_Q, hQ_sub_UTop, hQcard⟩
  -- Lower bound `g ≥ 2`: `qa, qb ∈ Q \ ρTop.aIn`
  have hqa_not_InTop : qa ∉ ρTop.aIn := fun h ↦
    Finset.disjoint_left.mp hdisj₀ (hface'.1 h) hqa_On₀
  have hqb_not_InTop : qb ∉ ρTop.aIn := fun h ↦
    Finset.disjoint_left.mp hdisj₀ (hface'.1 h) hqb_On₀
  have hpair_sub : ({qa, qb} : Finset _) ⊆ Q \ ρTop.aIn :=
    Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hqaQ, hqa_not_InTop⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hqbQ, hqb_not_InTop⟩))
  have hg_ge2 : 2 ≤ (Q \ ρTop.aIn).card := by
    calc 2 = ({qa, qb} : Finset _).card := (Finset.card_pair hqb_ne.symm).symm
      _ ≤ (Q \ ρTop.aIn).card := Finset.card_le_card hpair_sub
  -- Upper bound `g ≤ d`: `bStar ∈ ρTop.aOn \ Q`, so `Q \ ρTop.aIn ⊆ ρTop.aOn.erase bStar`
  have hbStar_OnTop : bStar ∈ ρTop.aOn := by
    have hmemU : bStar ∈ ρTop.aIn ∪ ρTop.aOn := hface'.2 (Finset.mem_union_right _ hbStar_On₀)
    exact (Finset.mem_union.mp hmemU).resolve_left fun h ↦ hbStarNotQ (hInTop_sub_Q h)
  have hdiff_sub : Q \ ρTop.aIn ⊆ ρTop.aOn.erase bStar := by
    intro q hq
    have hq' := Finset.mem_sdiff.mp hq
    have hqOn : q ∈ ρTop.aOn := (Finset.mem_union.mp (hQ_sub_UTop hq'.1)).resolve_left hq'.2
    exact Finset.mem_erase.mpr ⟨fun h ↦ hbStarNotQ (h ▸ hq'.1), hqOn⟩
  have hg_le_d : (Q \ ρTop.aIn).card ≤ d := by
    have h1 := Finset.card_le_card hdiff_sub
    rw [Finset.card_erase_of_mem hbStar_OnTop] at h1
    rw [Rhomboid.dim_eq] at hdimTop
    omega
  let g : ℕ := (Q \ ρTop.aIn).card
  have hsum : ρTop.aIn.card + g = k := by
    dsimp only [g]
    rw [Finset.card_sdiff_of_subset hInTop_sub_Q, hQcard]
    have hle := Finset.card_le_card hInTop_sub_Q
    omega
  refine ⟨g, ρTop.sliceVertices k, hg_ge2, ?_, hQ_slice⟩
  rw [isOrderKDCellOfGen_iff]
  exact ⟨ρTop, hdimTop, by omega, hg_le_d, hsum, rfl⟩

/-- Counterexample to the unrestricted literal wording of Theorem 5 (`thm:orderk-vertices`,
`main.tex:642-645`) in dimension `d = 1`: for `A = {0, 1, 2} ⊂ ℝ¹` (locally finite, in general
position, `#A = 3`) and `k = 2`, `{0, 1}` is a vertex of `Del_2(A)`, yet no `1`-cell of
generation `g ≥ 2` exists in `Del_2(A)`. -/
theorem counterexample_orderk_vertices_dim_one :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (Q : Finset (EuclideanSpace ℝ (Fin 1))),
      IsLocallyFinite A ∧ InGeneralPosition A ∧ IsOrderKVertex A 2 Q ∧
      ¬ ∃ (g : ℕ) (V : Finset (Finset (EuclideanSpace ℝ (Fin 1)))),
          2 ≤ g ∧ IsOrderKDCellOfGen A 2 g V ∧ Q ∈ V := by
  classical
  let a0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 0
  let a1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a2 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have h01 : a0 ≠ a1 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [a0, a1] at this
  have h02 : a0 ≠ a2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [a0, a2] at this
  have h12 : a1 ≠ a2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [a1, a2] at this
  let Af : Finset (EuclideanSpace ℝ (Fin 1)) := {a0, a1, a2}
  let A : Set (EuclideanSpace ℝ (Fin 1)) := Af
  let Q : Finset (EuclideanSpace ℝ (Fin 1)) := {a0, a1}
  have hgp : InGeneralPosition A := by
    rw [inGeneralPosition_iff]
    refine ⟨fun B hBA hBcard ↦ ?_,
      EuclideanSpace.inSphericalGeneralPosition_iff.mpr fun T hTA hTc ↦ ?_⟩
    · by_cases h1 : B.card ≤ 1
      · have : Subsingleton B :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe]; exact h1)
        exact affineIndependent_of_subsingleton ℝ _
      · have hB2 : B.card = 2 := by omega
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB2
        rw [affineIndependent_iff_of_fintype]
        intro w hwsum hwvsub
        have huniv : (Finset.univ : Finset ({x, y} : Finset _)) =
            {⟨x, Finset.mem_insert_self _ _⟩, ⟨y,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩} := by
          ext ⟨z, hz⟩; simp [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        have hpair_ne : (⟨x, Finset.mem_insert_self _ _⟩ : ({x, y} : Finset _)) ≠
            ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
          fun h ↦ hxy (congrArg Subtype.val h)
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum 0] at hwvsub
        simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] at hwvsub
        rw [huniv, Finset.sum_pair hpair_ne] at hwsum hwvsub
        have h0 : w ⟨x, Finset.mem_insert_self _ _⟩ • (x - y) = 0 := by
          have : w ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
              -w ⟨x, Finset.mem_insert_self _ _⟩ := by linarith
          rw [this, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hwvsub
          exact hwvsub
        have hwx : w ⟨x, Finset.mem_insert_self _ _⟩ = 0 :=
          (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hxy)
        intro ⟨z, hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> linarith
    · -- In `ℝ¹`, every sphere has at most `2` points!
      obtain ⟨c, r, hcr⟩ := hTc
      have hsub : T ⊆ {c + EuclideanSpace.single 0 r, c - EuclideanSpace.single 0 r} := by
        intro x hx
        have hd := hcr x hx
        rw [EuclideanSpace.dist_eq] at hd
        simp only [Fin.sum_univ_one, Real.dist_eq, sq_abs] at hd
        have habs : |x 0 - c 0| = r := by
          have hsq : Real.sqrt ((x 0 - c 0) ^ 2) = |x 0 - c 0| := Real.sqrt_sq_eq_abs _
          rwa [hsq] at hd
        rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
        · have heq : x = c + EuclideanSpace.single 0 r := by
            ext i; fin_cases i; simp; linarith
          rw [heq]; exact Finset.mem_insert_self _ _
        · have heq : x = c - EuclideanSpace.single 0 r := by
            ext i; fin_cases i; simp; linarith
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hQ_vtx : IsOrderKVertex A 2 Q := by
    rw [isOrderKVertex_iff]
    refine ⟨by intro x hx; simp [A, Af, Q] at hx ⊢; tauto, Finset.card_pair h01, ?_⟩
    rw [isRealizedBySphere_iff]
    refine ⟨⟨EuclideanSpace.single 0 (1 / 2), 1⟩,
      isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x = a0 ∨ x = a1 ∨ x = a2 := by simpa [A, Af] using hx
    rcases hx' with rfl | rfl | rfl
    · have hd : dist a0 (EuclideanSpace.single 0 (1 / 2)) = 1 / 2 := by
        rw [EuclideanSpace.dist_eq]; simp [a0, Real.dist_eq]
      simp only [Q, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, true_or]
      rw [hd]; norm_num
    · have hd : dist a1 (EuclideanSpace.single 0 (1 / 2)) = 1 / 2 := by
        rw [EuclideanSpace.dist_eq]; simp [a1, Real.dist_eq, Real.sqrt_sq_eq_abs]; norm_num
      simp only [Q, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_true]
      rw [hd]; norm_num
    · have hd : dist a2 (EuclideanSpace.single 0 (1 / 2)) = 3 / 2 := by
        rw [EuclideanSpace.dist_eq]; simp [a2, Real.dist_eq, Real.sqrt_sq_eq_abs]; norm_num
      simp only [Q, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, h02.symm,
        h12.symm, or_self]
      rw [hd]; norm_num
  refine ⟨A, Q, isLocallyFinite_finset Af, hgp, hQ_vtx, ?_⟩
  rintro ⟨g, V, hg2, hcell, _⟩
  obtain ⟨_, _, _, hgd, _, _⟩ := isOrderKDCellOfGen_iff.mp hcell
  omega

/-- Counterexample to the unrestricted literal wording of Theorem 5 (`thm:orderk-vertices`,
`main.tex:642-645`) when `k = #A` in dimension `d = 2`: on the `3`-point triangle
`crescentWitness3 = {(0, 0), (2, 0), (1, 2)} ⊂ ℝ²`, `A` itself is a vertex of `Del_3(A)`, yet
`Del_3(A)` has no `2`-cells at all (so no `2`-cell of generation `g ≥ 2` contains `A`). -/
theorem counterexample_orderk_vertices_eq_card :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (Q : Finset (EuclideanSpace ℝ (Fin 2))),
      IsLocallyFinite A ∧ InGeneralPosition A ∧ IsOrderKVertex A 3 Q ∧
      ¬ ∃ (g : ℕ) (V : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
          2 ≤ g ∧ IsOrderKDCellOfGen A 3 g V ∧ Q ∈ V := by
  classical
  let Af : Finset (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.crescentWitness3
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Af
  have hcard : Af.card = 3 := EuclideanSpace.card_crescentWitness3
  have hCgp : EuclideanSpace.InCrescentGeneralPosition A :=
    (EuclideanSpace.isCrescentConfig_iff.mp EuclideanSpace.isCrescentConfig_crescentWitness3).1
  have hAenc : (2 + 1 : ℕ∞) ≤ A.encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
    norm_num
  have hgp : InGeneralPosition A :=
    (inGeneralPosition_iff_inCrescentGeneralPosition hAenc).mpr hCgp
  have hQ_vtx : IsOrderKVertex A 3 Af := by
    rw [isOrderKVertex_iff]
    refine ⟨Set.Subset.rfl, hcard, ?_⟩
    rw [isRealizedBySphere_iff]
    refine ⟨⟨0, 10⟩, isRealizingSphere_iff.mpr ⟨by norm_num, fun x hx ↦ ?_⟩⟩
    have hx' : x ∈ Af := Finset.mem_coe.mp hx
    have hlt : dist x 0 < 10 := by
      have hx'' : x ∈ EuclideanSpace.crescentWitness3 := hx'
      rw [EuclideanSpace.crescentWitness3_def] at hx''
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx''
      rcases hx'' with rfl | rfl | rfl <;>
      · rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        norm_num
    exact ⟨⟨fun _ ↦ hx', fun _ ↦ hlt⟩,
      ⟨fun h ↦ absurd h hlt.ne, fun h ↦ absurd h (Finset.notMem_empty _)⟩⟩
  refine ⟨A, Af, isLocallyFinite_finset Af, hgp, hQ_vtx, ?_⟩
  rintro ⟨g, V, hg2, hcell, _⟩
  obtain ⟨ρ, hdim, _, hgd, hk, _⟩ := isOrderKDCellOfGen_iff.mp hcell
  rw [Rhomboid.dim_eq] at hdim
  have hsub : ρ.aIn ∪ ρ.aOn ⊆ Af := fun x hx ↦
    Finset.mem_coe.mp ((Finset.mem_union.mp hx).elim (fun h ↦ ρ.aIn_subset h)
      (fun h ↦ ρ.aOn_subset h))
  have hle : (ρ.aIn ∪ ρ.aOn).card ≤ Af.card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint ρ.disjoint_in_on, hdim, hcard] at hle
  omega

end VertexTheorem

end Papers.arxiv_2011_03617

