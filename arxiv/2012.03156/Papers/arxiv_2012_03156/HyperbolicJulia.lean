module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Hayes, "Quadratic Dynamics Over
   Hyperbolic Numbers", arXiv:2012.03156, https://arxiv.org/abs/2012.03156. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03156.RealJulia

import Mathlib.Topology.Constructions
import Mathlib.Topology.Connected.Basic

/-!
# Hyperbolic Filled Julia Sets and Topological Classification

Formalization of the hyperbolic filled Julia set $\mathbf{K}_{\mathbf{H}}(f_c)$, Lemma 1
($T(\mathbf{K}_{\mathbf{H}}(f_c)) = \mathbf{K}_{\mathbf{R}}(f_{c_1}) +
j \mathbf{K}_{\mathbf{R}}(f_{c_2})$), Theorem 2 (the four topological regimes of
$\mathbf{K}_{\mathbf{H}}(f_c)$: connected filled rectangle, Cantor set / totally disconnected,
disconnected but not totally disconnected, and empty), and explicit parameter witnesses from
Sandra Hayes, *Quadratic Dynamics Over Hyperbolic Numbers* (`arXiv:2012.03156`).

## Main declarations

- `Papers.arxiv_2012_03156.hyperbolicFilledJuliaSet`: the hyperbolic filled Julia set
  $\mathbf{K}_{\mathbf{H}}(f_c)$ of $f_c(z) = z^2 + c$.
- `Papers.arxiv_2012_03156.mem_hyperbolicFilledJuliaSet_iff_real`,
  `Papers.arxiv_2012_03156.image_charCoordEquiv_hyperbolicFilledJuliaSet`,
  `Papers.arxiv_2012_03156.image_charCoord_prod_hyperbolicFilledJuliaSet`:
  **Lemma 1** expressing $\mathbf{K}_{\mathbf{H}}(f_c)$ under $T$ as the product of real filled
  Julia sets $\mathbf{K}_{\mathbf{R}}(f_{c_1}) \times \mathbf{K}_{\mathbf{R}}(f_{c_2})$.
- `Papers.arxiv_2012_03156.hyperbolicFilledJuliaSet_connected_of_mem_square`,
  `Papers.arxiv_2012_03156.hyperbolicFilledJuliaSet_cantor_of_lt_neg_two`,
  `Papers.arxiv_2012_03156.hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt`,
  `Papers.arxiv_2012_03156.hyperbolicFilledJuliaSet_empty_of_gt_quarter`,
  `Papers.arxiv_2012_03156.hyperbolicFilledJuliaSet_classification`: **Theorem 2 (i)–(iv)**
  covering all four topological regimes of $\mathbf{K}_{\mathbf{H}}(f_c)$.
- `Papers.arxiv_2012_03156.hyperbolicMandelbrotSet_witnesses`,
  `Papers.arxiv_2012_03156.hyperbolicFilledJuliaSet_witnesses`: intended-domain parameter
  witnesses across every regime of Theorem 1, modulus boundedness, and Theorem 2 (i)–(iv).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2012_03156

/-! ### 1. Hyperbolic filled Julia set and Lemma 1 -/

/-- The hyperbolic filled Julia set $\mathbf{K}_{\mathbf{H}}(f_c)$ of $f_c(z) = z^2 + c$: the set
of hyperbolic numbers $z$ whose forward orbit $(f_c^n(z))_{n \in \mathbb{N}}$ is hyperbolic-bounded.
-/
def hyperbolicFilledJuliaSet (c : SplitComplex ℝ) : Set (SplitComplex ℝ) :=
  {z : SplitComplex ℝ | IsHyperbolicBounded (fun n ↦ (hyperbolicQuadMap c)^[n] z)}

/-- Definitional unfolding of `hyperbolicFilledJuliaSet`. -/
lemma hyperbolicFilledJuliaSet_def (c : SplitComplex ℝ) :
    hyperbolicFilledJuliaSet c =
      {z : SplitComplex ℝ |
        IsHyperbolicBounded (fun n ↦ (hyperbolicQuadMap c)^[n] z)} := rfl

@[simp, grind =]
lemma mem_hyperbolicFilledJuliaSet_iff (c z : SplitComplex ℝ) :
    z ∈ hyperbolicFilledJuliaSet c ↔
      IsHyperbolicBounded (fun n ↦ (hyperbolicQuadMap c)^[n] z) := Iff.rfl

/-- **Lemma 1 (coordinate form)**: $z = x + j y \in \mathbf{K}_{\mathbf{H}}(f_c)$ if and only if
$X = x - y \in \mathbf{K}_{\mathbf{R}}(f_{c_1})$ and
$Y = x + y \in \mathbf{K}_{\mathbf{R}}(f_{c_2})$ for $c_1 = a - b$ and $c_2 = a + b$. -/
theorem mem_hyperbolicFilledJuliaSet_iff_real (c z : SplitComplex ℝ) :
    z ∈ hyperbolicFilledJuliaSet c ↔
      z.re - z.im ∈ realFilledJuliaSet (c.re - c.im) ∧
        z.re + z.im ∈ realFilledJuliaSet (c.re + c.im) := by
  rw [mem_hyperbolicFilledJuliaSet_iff, ← isHyperbolicBounded_charCoordEquiv_iff]
  have hiter : (fun n ↦ charCoordEquiv ((hyperbolicQuadMap c)^[n] z)) =
      fun n ↦ ⟨(realQuadMap (c.re - c.im))^[n] (z.re - z.im),
        (realQuadMap (c.re + c.im))^[n] (z.re + z.im)⟩ := by
    funext n
    exact charCoordEquiv_iterate_hyperbolicQuadMap c z n
  rw [hiter, isHyperbolicBounded_iff]
  rfl

/-- **Lemma 1 (image under `T`)**:
$T(\mathbf{K}_{\mathbf{H}}(f_c)) = \mathbf{K}_{\mathbf{R}}(f_{c_1}) +
j \mathbf{K}_{\mathbf{R}}(f_{c_2})$. -/
theorem image_charCoordEquiv_hyperbolicFilledJuliaSet (c : SplitComplex ℝ) :
    charCoordEquiv '' hyperbolicFilledJuliaSet c =
      {w : SplitComplex ℝ | w.re ∈ realFilledJuliaSet (c.re - c.im) ∧
        w.im ∈ realFilledJuliaSet (c.re + c.im)} := by
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_hyperbolicFilledJuliaSet_iff_real] at hz
    simpa [charCoordEquiv_apply] using hz
  · rintro ⟨hw1, hw2⟩
    refine ⟨charCoordEquiv.symm w, ?_, charCoordEquiv.apply_symm_apply w⟩
    rw [mem_hyperbolicFilledJuliaSet_iff_real]
    have hre : (charCoordEquiv.symm w).re - (charCoordEquiv.symm w).im = w.re := by
      simp [charCoordEquiv_symm_apply]; ring
    have him : (charCoordEquiv.symm w).re + (charCoordEquiv.symm w).im = w.im := by
      simp [charCoordEquiv_symm_apply]; ring
    rw [hre, him]
    exact ⟨hw1, hw2⟩

/-- **Lemma 1 (homeomorphism-product form)**: under `charCoordHomeomorph.trans equivProdHomeomorph`,
$\mathbf{K}_{\mathbf{H}}(f_c)$ corresponds to the Cartesian product
$\mathbf{K}_{\mathbf{R}}(f_{c_1}) \times \mathbf{K}_{\mathbf{R}}(f_{c_2}) \subseteq
\mathbb{R} \times \mathbb{R}$. -/
theorem image_charCoord_prod_hyperbolicFilledJuliaSet (c : SplitComplex ℝ) :
    (charCoordHomeomorph.trans equivProdHomeomorph) '' hyperbolicFilledJuliaSet c =
      realFilledJuliaSet (c.re - c.im) ×ˢ realFilledJuliaSet (c.re + c.im) := by
  have hcomp : (⇑(charCoordHomeomorph.trans equivProdHomeomorph)) ''
      hyperbolicFilledJuliaSet c =
      equivProdHomeomorph '' (charCoordEquiv '' hyperbolicFilledJuliaSet c) := by
    rw [← Set.image_comp]
    rfl
  rw [hcomp, image_charCoordEquiv_hyperbolicFilledJuliaSet]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod]
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨hw1, hw2⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨equivProdHomeomorph.symm p, ⟨hp1, hp2⟩, equivProdHomeomorph.apply_symm_apply p⟩

/-! ### 2. Product-topology lemmas for Cantor sets and mixed products -/

/-- A product of two Cantor sets is a Cantor set. -/
private lemma isCantorSet_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : Descriptive.IsCantorSet s) (ht : Descriptive.IsCantorSet t) :
    Descriptive.IsCantorSet (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, hs.isCompact.prod ht.isCompact, ?_, ?_⟩
  · refine ⟨hs.isClosed.prod ht.isClosed, ?_⟩
    rw [preperfect_iff_nhds]
    rintro ⟨x, y⟩ ⟨hx, hy⟩ W hW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    obtain ⟨U, hU, V, hV, hUV⟩ := hW
    obtain ⟨x', ⟨hx'U, hx's⟩, hx'ne⟩ := preperfect_iff_nhds.mp hs.preperfect x hx U hU
    refine ⟨(x', y), ⟨hUV ⟨hx'U, mem_of_mem_nhds hV⟩, hx's, hy⟩, fun h ↦ ?_⟩
    exact hx'ne (congrArg Prod.fst h)
  · rw [← totallyDisconnectedSpace_subtype_iff]
    have _ : TotallyDisconnectedSpace s :=
      totallyDisconnectedSpace_subtype_iff.mpr hs.isTotallyDisconnected
    have _ : TotallyDisconnectedSpace t :=
      totallyDisconnectedSpace_subtype_iff.mpr ht.isTotallyDisconnected
    exact (Homeomorph.Set.prod s t).symm.totallyDisconnectedSpace

/-- Product with a non-preconnected left factor (and nonempty right factor) is not connected. -/
private lemma prod_not_isConnected_of_left {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : ¬ IsPreconnected s) (ht : t.Nonempty) :
    ¬ IsConnected (s ×ˢ t) := fun hconn ↦ by
  have himg : IsConnected (Prod.fst '' (s ×ˢ t)) :=
    hconn.image Prod.fst continuous_fst.continuousOn
  rw [Set.fst_image_prod s ht] at himg
  exact hs himg.isPreconnected

/-- Product with a non-preconnected right factor (and nonempty left factor) is not connected. -/
private lemma prod_not_isConnected_of_right {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : s.Nonempty) (ht : ¬ IsPreconnected t) :
    ¬ IsConnected (s ×ˢ t) := fun hconn ↦ by
  have himg : IsConnected (Prod.snd '' (s ×ˢ t)) :=
    hconn.image Prod.snd continuous_snd.continuousOn
  rw [Set.snd_image_prod hs t] at himg
  exact ht himg.isPreconnected

/-- If `t` contains a preconnected subset with at least two distinct points and `s` is nonempty,
then `s ×ˢ t` is not totally disconnected. -/
private lemma prod_not_isTotallyDisconnected_of_right {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {t : Set Y} (hs : s.Nonempty)
    {u : Set Y} (hut : u ⊆ t) (huconn : IsPreconnected u)
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ u) (hy₂ : y₂ ∈ u) (hne : y₁ ≠ y₂) :
    ¬ IsTotallyDisconnected (s ×ˢ t) := fun htot ↦ by
  obtain ⟨x, hx⟩ := hs
  let slice : Set (X × Y) := (fun y : Y ↦ (x, y)) '' u
  have hsub : slice ⊆ s ×ˢ t := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hx, hut hy⟩
  have hconn : IsPreconnected slice :=
    huconn.image _ (continuous_const.prodMk continuous_id).continuousOn
  have heq := htot slice hsub hconn ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
  exact hne (congrArg Prod.snd heq)

/-- If `s` contains a preconnected subset with at least two distinct points and `t` is nonempty,
then `s ×ˢ t` is not totally disconnected. -/
private lemma prod_not_isTotallyDisconnected_of_left {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {t : Set Y} (ht : t.Nonempty)
    {u : Set X} (hus : u ⊆ s) (huconn : IsPreconnected u)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ u) (hx₂ : x₂ ∈ u) (hne : x₁ ≠ x₂) :
    ¬ IsTotallyDisconnected (s ×ˢ t) := fun htot ↦ by
  obtain ⟨y, hy⟩ := ht
  let slice : Set (X × Y) := (fun x : X ↦ (x, y)) '' u
  have hsub : slice ⊆ s ×ˢ t := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hus hx, hy⟩
  have hconn : IsPreconnected slice :=
    huconn.image _ (continuous_id.prodMk continuous_const).continuousOn
  have heq := htot slice hsub hconn ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
  exact hne (congrArg Prod.fst heq)

private lemma realFilledJuliaSet_not_isPreconnected_of_lt_neg_two {d : ℝ} (hd : d < -2) :
    ¬ IsPreconnected (realFilledJuliaSet d) := fun hconn ↦ by
  have hd_le : d ≤ 1 / 4 := by linarith
  have hcantor := isCantorSet_realFilledJuliaSet_of_lt_neg_two hd
  have hp_mem := quadFixedPtPlus_mem_realFilledJuliaSet hd_le
  have hnp_mem := neg_quadFixedPtPlus_mem_realFilledJuliaSet hd_le
  have hp_gt2 : 2 < quadFixedPtPlus d := two_lt_quadFixedPtPlus hd
  have heq := hcantor.isTotallyDisconnected _ Subset.rfl hconn hp_mem hnp_mem
  linarith

/-! ### 3. Theorem 2: Topological classification of hyperbolic filled Julia sets -/

/-- **Theorem 2 (i)**: If $c \in S$ (i.e. $c_1, c_2 \in [-2, 1/4]$), then
$\mathbf{K}_{\mathbf{H}}(f_c)$ is connected, and under
`charCoordHomeomorph.trans equivProdHomeomorph` it is the filled rectangle
$[-p_+^1, p_+^1] \times [-p_+^2, p_+^2]$. -/
theorem hyperbolicFilledJuliaSet_connected_of_mem_square {c : SplitComplex ℝ}
    (hc : c ∈ hyperbolicMandelbrotSquare) :
    IsConnected (hyperbolicFilledJuliaSet c) ∧
      (charCoordHomeomorph.trans equivProdHomeomorph) '' hyperbolicFilledJuliaSet c =
        Set.Icc (-quadFixedPtPlus (c.re - c.im)) (quadFixedPtPlus (c.re - c.im)) ×ˢ
          Set.Icc (-quadFixedPtPlus (c.re + c.im)) (quadFixedPtPlus (c.re + c.im)) := by
  rw [mem_hyperbolicMandelbrotSquare_iff] at hc
  let e : SplitComplex ℝ ≃ₜ ℝ × ℝ := charCoordHomeomorph.trans equivProdHomeomorph
  have himg : e '' hyperbolicFilledJuliaSet c =
      Set.Icc (-quadFixedPtPlus (c.re - c.im)) (quadFixedPtPlus (c.re - c.im)) ×ˢ
        Set.Icc (-quadFixedPtPlus (c.re + c.im)) (quadFixedPtPlus (c.re + c.im)) := by
    rw [image_charCoord_prod_hyperbolicFilledJuliaSet,
      realFilledJuliaSet_eq_Icc_of_mem_Icc hc.1,
      realFilledJuliaSet_eq_Icc_of_mem_Icc hc.2]
  have hp1 : -quadFixedPtPlus (c.re - c.im) ≤ quadFixedPtPlus (c.re - c.im) := by
    linarith [quadFixedPtPlus_ge_half (c.re - c.im)]
  have hp2 : -quadFixedPtPlus (c.re + c.im) ≤ quadFixedPtPlus (c.re + c.im) := by
    linarith [quadFixedPtPlus_ge_half (c.re + c.im)]
  have hprod_conn : IsConnected (e '' hyperbolicFilledJuliaSet c) := by
    rw [himg]
    exact (isConnected_Icc hp1).prod (isConnected_Icc hp2)
  have hpre : e.symm '' (e '' hyperbolicFilledJuliaSet c) = hyperbolicFilledJuliaSet c := by
    ext z
    simp [Set.mem_image]
  refine ⟨?_, himg⟩
  rw [← hpre]
  exact hprod_conn.image e.symm e.symm.continuous.continuousOn

/-- **Theorem 2 (ii)**: If $c_1 < -2$ and $c_2 < -2$, then $\mathbf{K}_{\mathbf{H}}(f_c)$ is a
Cantor set and thus totally disconnected. -/
theorem hyperbolicFilledJuliaSet_cantor_of_lt_neg_two {c : SplitComplex ℝ}
    (hc1 : c.re - c.im < -2) (hc2 : c.re + c.im < -2) :
    Descriptive.IsCantorSet (hyperbolicFilledJuliaSet c) ∧
      IsTotallyDisconnected (hyperbolicFilledJuliaSet c) := by
  let e : SplitComplex ℝ ≃ₜ ℝ × ℝ := charCoordHomeomorph.trans equivProdHomeomorph
  have hcantor_prod : Descriptive.IsCantorSet (e '' hyperbolicFilledJuliaSet c) := by
    rw [image_charCoord_prod_hyperbolicFilledJuliaSet]
    exact isCantorSet_prod (isCantorSet_realFilledJuliaSet_of_lt_neg_two hc1)
      (isCantorSet_realFilledJuliaSet_of_lt_neg_two hc2)
  have hcantor : Descriptive.IsCantorSet (hyperbolicFilledJuliaSet c) :=
    (e.isCantorSet_image_iff).mp hcantor_prod
  exact ⟨hcantor, hcantor.isTotallyDisconnected⟩

/-- **Theorem 2 (iii)**: If one of $c_1, c_2$ lies in $[-2, 1/4]$ and the other is $< -2$, then
$\mathbf{K}_{\mathbf{H}}(f_c)$ is disconnected (not connected and not preconnected), not totally
disconnected, and nonempty. -/
theorem hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt {c : SplitComplex ℝ}
    (hmix : (c.re - c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) ∧ c.re + c.im < -2) ∨
      (c.re + c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) ∧ c.re - c.im < -2)) :
    ¬ IsConnected (hyperbolicFilledJuliaSet c) ∧
      ¬ IsPreconnected (hyperbolicFilledJuliaSet c) ∧
      ¬ IsTotallyDisconnected (hyperbolicFilledJuliaSet c) ∧
      (hyperbolicFilledJuliaSet c).Nonempty := by
  let e : SplitComplex ℝ ≃ₜ ℝ × ℝ := charCoordHomeomorph.trans equivProdHomeomorph
  have himg := image_charCoord_prod_hyperbolicFilledJuliaSet c
  have hprod_mixed : ¬ IsConnected (e '' hyperbolicFilledJuliaSet c) ∧
      ¬ IsTotallyDisconnected (e '' hyperbolicFilledJuliaSet c) ∧
      (e '' hyperbolicFilledJuliaSet c).Nonempty := by
    rw [himg]
    rcases hmix with ⟨hc1, hc2⟩ | ⟨hc2, hc1⟩
    · have hc2_le : c.re + c.im ≤ 1 / 4 := by linarith
      have hK1 : realFilledJuliaSet (c.re - c.im) =
          Set.Icc (-quadFixedPtPlus (c.re - c.im)) (quadFixedPtPlus (c.re - c.im)) :=
        realFilledJuliaSet_eq_Icc_of_mem_Icc hc1
      have hp1 : 1 / 2 ≤ quadFixedPtPlus (c.re - c.im) := quadFixedPtPlus_ge_half _
      have hne1 : (realFilledJuliaSet (c.re - c.im)).Nonempty :=
        ⟨quadFixedPtPlus (c.re - c.im), quadFixedPtPlus_mem_realFilledJuliaSet hc1.2⟩
      have hne2 : (realFilledJuliaSet (c.re + c.im)).Nonempty :=
        ⟨quadFixedPtPlus (c.re + c.im), quadFixedPtPlus_mem_realFilledJuliaSet hc2_le⟩
      have hnot_pre2 := realFilledJuliaSet_not_isPreconnected_of_lt_neg_two hc2
      have hnot_conn : ¬ IsConnected
          (realFilledJuliaSet (c.re - c.im) ×ˢ realFilledJuliaSet (c.re + c.im)) :=
        prod_not_isConnected_of_right hne1 hnot_pre2
      have hnot_tot : ¬ IsTotallyDisconnected
          (realFilledJuliaSet (c.re - c.im) ×ˢ realFilledJuliaSet (c.re + c.im)) := by
        rw [hK1]
        exact prod_not_isTotallyDisconnected_of_left hne2 Subset.rfl isPreconnected_Icc
          (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
          (by linarith)
      exact ⟨hnot_conn, hnot_tot, hne1.prod hne2⟩
    · have hc1_le : c.re - c.im ≤ 1 / 4 := by linarith
      have hK2 : realFilledJuliaSet (c.re + c.im) =
          Set.Icc (-quadFixedPtPlus (c.re + c.im)) (quadFixedPtPlus (c.re + c.im)) :=
        realFilledJuliaSet_eq_Icc_of_mem_Icc hc2
      have hp2 : 1 / 2 ≤ quadFixedPtPlus (c.re + c.im) := quadFixedPtPlus_ge_half _
      have hne1 : (realFilledJuliaSet (c.re - c.im)).Nonempty :=
        ⟨quadFixedPtPlus (c.re - c.im), quadFixedPtPlus_mem_realFilledJuliaSet hc1_le⟩
      have hne2 : (realFilledJuliaSet (c.re + c.im)).Nonempty :=
        ⟨quadFixedPtPlus (c.re + c.im), quadFixedPtPlus_mem_realFilledJuliaSet hc2.2⟩
      have hnot_pre1 := realFilledJuliaSet_not_isPreconnected_of_lt_neg_two hc1
      have hnot_conn : ¬ IsConnected
          (realFilledJuliaSet (c.re - c.im) ×ˢ realFilledJuliaSet (c.re + c.im)) :=
        prod_not_isConnected_of_left hnot_pre1 hne2
      have hnot_tot : ¬ IsTotallyDisconnected
          (realFilledJuliaSet (c.re - c.im) ×ˢ realFilledJuliaSet (c.re + c.im)) := by
        rw [hK2]
        exact prod_not_isTotallyDisconnected_of_right hne1 Subset.rfl isPreconnected_Icc
          (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
          (by linarith)
      exact ⟨hnot_conn, hnot_tot, hne1.prod hne2⟩
  obtain ⟨hnot_conn_img, hnot_tot_img, ⟨y, hy_mem⟩⟩ := hprod_mixed
  obtain ⟨z0, hz0_mem, _⟩ := hy_mem
  have hne : (hyperbolicFilledJuliaSet c).Nonempty := ⟨z0, hz0_mem⟩
  have hnot_conn : ¬ IsConnected (hyperbolicFilledJuliaSet c) := fun h ↦
    hnot_conn_img (h.image e e.continuous.continuousOn)
  have hnot_pre : ¬ IsPreconnected (hyperbolicFilledJuliaSet c) := fun h ↦
    hnot_conn ⟨hne, h⟩
  have hnot_tot : ¬ IsTotallyDisconnected (hyperbolicFilledJuliaSet c) := fun h ↦
    hnot_tot_img (e.isEmbedding.isTotallyDisconnected_image.mpr h)
  exact ⟨hnot_conn, hnot_pre, hnot_tot, hne⟩

/-- **Theorem 2 (iv)**: If $c_1 > 1/4$ or $c_2 > 1/4$, then
$\mathbf{K}_{\mathbf{H}}(f_c) = \emptyset$. -/
theorem hyperbolicFilledJuliaSet_empty_of_gt_quarter {c : SplitComplex ℝ}
    (hc : 1 / 4 < c.re - c.im ∨ 1 / 4 < c.re + c.im) :
    hyperbolicFilledJuliaSet c = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_hyperbolicFilledJuliaSet_iff_real]
  rintro ⟨hz1, hz2⟩
  rcases hc with h1 | h2
  · rw [realFilledJuliaSet_eq_empty_of_gt_quarter h1] at hz1
    exact hz1
  · rw [realFilledJuliaSet_eq_empty_of_gt_quarter h2] at hz2
    exact hz2

/-- **Theorem 2 (complete trichotomy/quadrichotomy summary)**: For every $c \in \mathbf{H}$,
$\mathbf{K}_{\mathbf{H}}(f_c)$ falls into one of the four regimes:
(i) $c \in S$ (connected filled rectangle), or $c \notin S$ and one of:
(ii) $c_1, c_2 < -2$ (Cantor set, totally disconnected),
(iii) one of $c_1, c_2$ lies in $[-2, 1/4]$ and the other is $< -2$ (disconnected, not totally
disconnected, nonempty),
(iv) $c_1 > 1/4$ or $c_2 > 1/4$ (empty). -/
theorem hyperbolicFilledJuliaSet_classification (c : SplitComplex ℝ) :
    (c ∈ hyperbolicMandelbrotSquare ∧ IsConnected (hyperbolicFilledJuliaSet c) ∧
      (charCoordHomeomorph.trans equivProdHomeomorph) '' hyperbolicFilledJuliaSet c =
        Set.Icc (-quadFixedPtPlus (c.re - c.im)) (quadFixedPtPlus (c.re - c.im)) ×ˢ
          Set.Icc (-quadFixedPtPlus (c.re + c.im)) (quadFixedPtPlus (c.re + c.im))) ∨
      (c ∉ hyperbolicMandelbrotSquare ∧ c.re - c.im < -2 ∧ c.re + c.im < -2 ∧
        Descriptive.IsCantorSet (hyperbolicFilledJuliaSet c) ∧
        IsTotallyDisconnected (hyperbolicFilledJuliaSet c)) ∨
      (c ∉ hyperbolicMandelbrotSquare ∧
        ((c.re - c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) ∧ c.re + c.im < -2) ∨
          (c.re + c.im ∈ Set.Icc (-2 : ℝ) (1 / 4) ∧ c.re - c.im < -2)) ∧
        ¬ IsConnected (hyperbolicFilledJuliaSet c) ∧
        ¬ IsPreconnected (hyperbolicFilledJuliaSet c) ∧
        ¬ IsTotallyDisconnected (hyperbolicFilledJuliaSet c) ∧
        (hyperbolicFilledJuliaSet c).Nonempty) ∨
      (c ∉ hyperbolicMandelbrotSquare ∧ (1 / 4 < c.re - c.im ∨ 1 / 4 < c.re + c.im) ∧
        hyperbolicFilledJuliaSet c = ∅) := by
  by_cases hcS : c ∈ hyperbolicMandelbrotSquare
  · exact Or.inl ⟨hcS, hyperbolicFilledJuliaSet_connected_of_mem_square hcS⟩
  · right
    have hcS' := hcS
    rw [mem_hyperbolicMandelbrotSquare_iff, not_and_or] at hcS'
    have hgt_or : (1 / 4 < c.re - c.im ∨ 1 / 4 < c.re + c.im) ∨
        (c.re - c.im ≤ 1 / 4 ∧ c.re + c.im ≤ 1 / 4) := by
      rcases le_or_gt (c.re - c.im) (1 / 4) with h1 | h1
      · rcases le_or_gt (c.re + c.im) (1 / 4) with h2 | h2
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    rcases hgt_or with hgt | ⟨h1le, h2le⟩
    · exact Or.inr (Or.inr ⟨hcS, hgt, hyperbolicFilledJuliaSet_empty_of_gt_quarter hgt⟩)
    · have hlt_or : c.re - c.im < -2 ∨ c.re + c.im < -2 := by
        rcases hcS' with h1 | h2
        · rw [Set.mem_Icc, not_and_or] at h1
          exact Or.inl (lt_of_not_ge (h1.resolve_right (not_not.mpr h1le)))
        · rw [Set.mem_Icc, not_and_or] at h2
          exact Or.inr (lt_of_not_ge (h2.resolve_right (not_not.mpr h2le)))
      rcases lt_or_ge (c.re - c.im) (-2) with h1lt | h1ge <;>
        rcases lt_or_ge (c.re + c.im) (-2) with h2lt | h2ge
      · exact Or.inl ⟨hcS, h1lt, h2lt, hyperbolicFilledJuliaSet_cantor_of_lt_neg_two h1lt h2lt⟩
      · refine Or.inr (Or.inl ⟨hcS, Or.inr ⟨⟨h2ge, h2le⟩, h1lt⟩, ?_⟩)
        exact hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt (Or.inr ⟨⟨h2ge, h2le⟩, h1lt⟩)
      · refine Or.inr (Or.inl ⟨hcS, Or.inl ⟨⟨h1ge, h1le⟩, h2lt⟩, ?_⟩)
        exact hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt (Or.inl ⟨⟨h1ge, h1le⟩, h2lt⟩)
      · exfalso
        exact hcS ⟨⟨h1ge, h1le⟩, ⟨h2ge, h2le⟩⟩

/-! ### 4. Intended-domain parameter witnesses -/

/-- Concrete intended-domain witnesses distinguishing `hyperbolicMandelbrotSet` from
`modulusHyperbolicMandelbrotSet`: `c = ⟨-1, 0⟩` belongs to `hyperbolicMandelbrotSet` (and off the
diagonals), whereas `c = 1 + hyperbolicUnit` lies in `modulusHyperbolicMandelbrotSet \
hyperbolicMandelbrotSet` and `c = ⟨2, 0⟩` lies outside both. -/
theorem hyperbolicMandelbrotSet_witnesses :
    (⟨-1, 0⟩ : SplitComplex ℝ) ∈ hyperbolicMandelbrotSet ∧
      (⟨-1, 0⟩ : SplitComplex ℝ) ∉ hyperbolicDiagonals ∧
      (1 + hyperbolicUnit : SplitComplex ℝ) ∈ modulusHyperbolicMandelbrotSet ∧
      (1 + hyperbolicUnit : SplitComplex ℝ) ∉ hyperbolicMandelbrotSet ∧
      (⟨2, 0⟩ : SplitComplex ℝ) ∉ modulusHyperbolicMandelbrotSet := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hyperbolicMandelbrotSet_eq_square, mem_hyperbolicMandelbrotSquare_iff]
    norm_num
  · rw [mem_hyperbolicDiagonals_iff]
    norm_num
  · rw [modulusHyperbolicMandelbrotSet_eq, Set.mem_union, mem_hyperbolicDiagonals_iff]
    right; left
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, re_hyperbolicUnit, im_hyperbolicUnit, add_zero, zero_add]
  · rw [hyperbolicMandelbrotSet_eq_square, mem_hyperbolicMandelbrotSquare_iff]
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, re_hyperbolicUnit, im_hyperbolicUnit]
    norm_num
  · rw [modulusHyperbolicMandelbrotSet_eq, Set.mem_union, mem_hyperbolicMandelbrotSquare_iff,
      mem_hyperbolicDiagonals_iff]
    norm_num

/-- Concrete intended-domain parameter witnesses for all four regimes of Theorem 2:
- `c = ⟨-1, 0⟩`: connected rectangle (`c ∈ S`);
- `c = ⟨-3, 0⟩`: Cantor set / totally disconnected (`c₁, c₂ < -2`);
- `c = ⟨-3/2, 3/2⟩`: mixed disconnected, not totally disconnected, nonempty (`c₁ = -3`, `c₂ = 0`);
- `c = ⟨1, 0⟩`: empty (`c₁, c₂ > 1/4`). -/
theorem hyperbolicFilledJuliaSet_witnesses :
    IsConnected (hyperbolicFilledJuliaSet ⟨-1, 0⟩) ∧
      Descriptive.IsCantorSet (hyperbolicFilledJuliaSet ⟨-3, 0⟩) ∧
      IsTotallyDisconnected (hyperbolicFilledJuliaSet ⟨-3, 0⟩) ∧
      ¬ IsConnected (hyperbolicFilledJuliaSet ⟨-3 / 2, 3 / 2⟩) ∧
      ¬ IsTotallyDisconnected (hyperbolicFilledJuliaSet ⟨-3 / 2, 3 / 2⟩) ∧
      (hyperbolicFilledJuliaSet ⟨-3 / 2, 3 / 2⟩).Nonempty ∧
      hyperbolicFilledJuliaSet ⟨1, 0⟩ = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hyperbolicFilledJuliaSet_connected_of_mem_square ?_).1
    rw [mem_hyperbolicMandelbrotSquare_iff]
    norm_num
  · exact (hyperbolicFilledJuliaSet_cantor_of_lt_neg_two (c := ⟨-3, 0⟩)
      (by norm_num) (by norm_num)).1
  · exact (hyperbolicFilledJuliaSet_cantor_of_lt_neg_two (c := ⟨-3, 0⟩)
      (by norm_num) (by norm_num)).2
  · refine (hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt (c := ⟨-3 / 2, 3 / 2⟩)
      (Or.inr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩)).1
  · refine (hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt (c := ⟨-3 / 2, 3 / 2⟩)
      (Or.inr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩)).2.2.1
  · refine (hyperbolicFilledJuliaSet_mixed_of_mem_Icc_and_lt (c := ⟨-3 / 2, 3 / 2⟩)
      (Or.inr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩)).2.2.2
  · exact hyperbolicFilledJuliaSet_empty_of_gt_quarter (c := ⟨1, 0⟩) (Or.inl (by norm_num))

end Papers.arxiv_2012_03156
