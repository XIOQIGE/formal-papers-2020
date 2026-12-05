module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2002_04282.Descent

/-!
# Generalized Sections, Free-Coordinate Fibers, and Proposition 6.5

Generalized sections and rational generalized sections $X_{s, a}$, free-coordinate fibers
`fiberOn` and their singular-point bijection, and the singular-point characterization of
$\langle \mathbb{R}, +, <, 1 \rangle$-definability via rational generalized sections
(Proposition 6.5), from the first part of Section 6.2 of Alexis Bès and Christian Choffrut,
*"Theories of real addition with and without a predicate for integers"* (`arXiv:2002.04282v1`),
under standard Lean axioms.

## Main declarations

- `genSection`, `IsRatGenSection`, `isRatGenSection_iff_exists_finset`: generalized sections
  $X_{s, a}$ (`\label{eq:s-a}`) and rational generalized sections.
- `mergeCoords`, `fiberOn`, `bijOn_mergeCoords_singularPoints`, `isLargeDefinable_fiberOn_rat`:
  coordinate assembly from free and frozen coordinates, free-coordinate fibers, and the bijection
  between singular points of a fiber and of the corresponding generalized section.
- `isSmallDefinable_iff_ratGenSections_finite_singularPoints`: Proposition 6.5 (`\label{pr:CNS1}`).

## Source correspondence

- Section 6.2 (`\label{ss:decidability}`):
  - Generalized sections (`\label{eq:s-a}`, lines 1500–1508) $\leftrightarrow$ `genSection`,
    `IsRatGenSection`, `mergeCoords`, `fiberOn`, `bijOn_mergeCoords_singularPoints`
  - Proposition 6.5 (`\label{pr:CNS1}`, lines 1512–1552) $\leftrightarrow$
    `isSmallDefinable_iff_ratGenSections_finite_singularPoints`
-/

public section

namespace Papers.arxiv_2002_04282

open Set

/-! ### Section 6.2.1: Generalized Sections, Free-Coordinate Fibers, and Proposition 6.5 -/

/-- Generalized section $X_{s, a} = \{x \in X \mid \forall k,\, x_{s_k} = a_k\}$ obtained by
freezing coordinates $s_1, \dots, s_r$ of $X \subseteq \mathbb{R}^n$ to $a_1, \dots, a_r$
(`\label{eq:s-a}`, lines 1502–1507). When $r = 0$, `genSection X s a = X`. -/
def genSection {n r : ℕ} (X : Set (Fin n → ℝ)) (s : Fin r → Fin n) (a : Fin r → ℝ) :
    Set (Fin n → ℝ) :=
  X ∩ {x | ∀ k : Fin r, x (s k) = a k}

lemma genSection_def {n r : ℕ} (X : Set (Fin n → ℝ)) (s : Fin r → Fin n) (a : Fin r → ℝ) :
    genSection X s a = X ∩ {x | ∀ k : Fin r, x (s k) = a k} := by rfl

@[simp, grind =]
lemma mem_genSection_iff {n r : ℕ} {X : Set (Fin n → ℝ)} {s : Fin r → Fin n} {a : Fin r → ℝ}
    {x : Fin n → ℝ} :
    x ∈ genSection X s a ↔ x ∈ X ∧ ∀ k : Fin r, x (s k) = a k := by rfl

@[simp]
lemma genSection_zero {n : ℕ} (X : Set (Fin n → ℝ)) (s : Fin 0 → Fin n) (a : Fin 0 → ℝ) :
    genSection X s a = X := by
  ext x; simp [mem_genSection_iff]

/-- A subset $Y \subseteq \mathbb{R}^n$ is a rational generalized section of $X \subseteq
\mathbb{R}^n$ if $Y = X_{s, q}$ for some strictly increasing coordinate sequence
$s : \mathrm{Fin}\ r \to \mathrm{Fin}\ n$ and rational tuple $q \in \mathbb{Q}^r$ (lines 1506–1507).
-/
def IsRatGenSection {n : ℕ} (X Y : Set (Fin n → ℝ)) : Prop :=
  ∃ (r : ℕ) (s : Fin r → Fin n) (q : Fin r → ℚ),
    StrictMono s ∧ Y = genSection X s (fun k ↦ (q k : ℝ))

lemma isRatGenSection_def {n : ℕ} (X Y : Set (Fin n → ℝ)) :
    IsRatGenSection X Y =
      (∃ (r : ℕ) (s : Fin r → Fin n) (q : Fin r → ℚ),
        StrictMono s ∧ Y = genSection X s (fun k ↦ (q k : ℝ))) := by rfl

@[grind =]
lemma isRatGenSection_iff {n : ℕ} {X Y : Set (Fin n → ℝ)} :
    IsRatGenSection X Y ↔
      ∃ (r : ℕ) (s : Fin r → Fin n) (q : Fin r → ℚ),
        StrictMono s ∧ Y = genSection X s (fun k ↦ (q k : ℝ)) := by rfl

lemma isRatGenSection_self {n : ℕ} (X : Set (Fin n → ℝ)) : IsRatGenSection X X :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, (genSection_zero X _ _).symm⟩

/-- Characterization of `IsRatGenSection` via freezing an arbitrary `Finset` of coordinates $S$ to
values of a rational vector $q : \mathrm{Fin}\ n \to \mathbb{Q}$. -/
lemma isRatGenSection_iff_exists_finset {n : ℕ} {X Y : Set (Fin n → ℝ)} :
    IsRatGenSection X Y ↔
      ∃ (S : Finset (Fin n)) (q : Fin n → ℚ), Y = X ∩ {x | ∀ j ∈ S, x j = (q j : ℝ)} := by
  classical
  constructor
  · rintro ⟨r, s, q₀, hs, rfl⟩
    let S : Finset (Fin n) := Finset.univ.image s
    let q : Fin n → ℚ := fun j ↦
      if h : ∃ k : Fin r, s k = j then q₀ (Classical.choose h) else 0
    have hqs (k : Fin r) : q (s k) = q₀ k := by
      have hex : ∃ k' : Fin r, s k' = s k := ⟨k, rfl⟩
      simp only [q, hex, ↓reduceDIte]
      exact congrArg q₀ (hs.injective (Classical.choose_spec hex))
    refine ⟨S, q, ?_⟩
    ext x; simp only [mem_genSection_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, S,
      Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      hqs]
  · rintro ⟨S, q, rfl⟩
    let emb := S.orderEmbOfFin rfl
    refine ⟨S.card, fun k ↦ emb k, fun k ↦ q (emb k), emb.strictMono, ?_⟩
    ext x; simp only [mem_genSection_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right' ⟨fun h k ↦ h (emb k) (S.orderEmbOfFin_mem rfl k), fun h j hj ↦ ?_⟩
    have hj_range : j ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    rcases hj_range with ⟨k, rfl⟩
    exact h k

lemma orderIsoOfFin_symm_val {n : ℕ} (I : Finset (Fin n)) {i : Fin n} (hi : i ∈ I) :
    ((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)).1 = i :=
  congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

lemma orderIsoOfFin_val_symm {n : ℕ} (I : Finset (Fin n)) (k : Fin I.card)
    (h : (I.orderIsoOfFin rfl k).1 ∈ I) :
    (I.orderIsoOfFin rfl).symm ⟨(I.orderIsoOfFin rfl k).1, h⟩ = k := by
  have hsub : (⟨(I.orderIsoOfFin rfl k).1, h⟩ : ↥I) = I.orderIsoOfFin rfl k := rfl
  rw [hsub]
  exact (I.orderIsoOfFin rfl).symm_apply_apply k

/-- Assembles a point of $\mathbb{R}^n$ from free coordinates $u \in \mathbb{R}^{|I|}$ (in
increasing coordinate order along `I.orderIsoOfFin rfl`) and frozen coordinates
$y : \{j : \mathrm{Fin}\ n // j \notin I\} \to \mathbb{R}$. -/
noncomputable def mergeCoords {n : ℕ} (I : Finset (Fin n)) (u : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : i ∈ I then u ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) else y ⟨i, hi⟩

lemma mergeCoords_def {n : ℕ} (I : Finset (Fin n)) (u : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) :
    mergeCoords I u y =
      fun i ↦ if hi : i ∈ I then u ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) else y ⟨i, hi⟩ := by rfl

@[simp]
lemma mergeCoords_apply_mem {n : ℕ} (I : Finset (Fin n)) (u : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) {i : Fin n} (hi : i ∈ I) :
    mergeCoords I u y i = u ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
  simp [mergeCoords, hi]

@[simp]
lemma mergeCoords_apply_not_mem {n : ℕ} (I : Finset (Fin n)) (u : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) {i : Fin n} (hi : i ∉ I) :
    mergeCoords I u y i = y ⟨i, hi⟩ := by
  simp [mergeCoords, hi]

lemma mergeCoords_orderIsoOfFin {n : ℕ} (I : Finset (Fin n)) (u : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) (k : Fin I.card) :
    mergeCoords I u y (I.orderIsoOfFin rfl k).1 = u k := by
  rw [mergeCoords_apply_mem I u y (I.orderIsoOfFin rfl k).2, orderIsoOfFin_val_symm]

lemma mergeCoords_orderEmbOfFin {n : ℕ} (I : Finset (Fin n)) (u : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) (k : Fin I.card) :
    mergeCoords I u y (I.orderEmbOfFin rfl k) = u k :=
  mergeCoords_orderIsoOfFin I u y k

/-- The free-coordinate fiber $\{u \in \mathbb{R}^{|I|} \mid \mathrm{mergeCoords}\ I\ u\ y \in X\}$
of $X \subseteq \mathbb{R}^n$ obtained by freezing the coordinates outside $I$ to $y$. -/
noncomputable def fiberOn {n : ℕ} (X : Set (Fin n → ℝ)) (I : Finset (Fin n))
    (y : {j : Fin n // j ∉ I} → ℝ) : Set (Fin I.card → ℝ) :=
  {u | mergeCoords I u y ∈ X}

lemma fiberOn_def {n : ℕ} (X : Set (Fin n → ℝ)) (I : Finset (Fin n))
    (y : {j : Fin n // j ∉ I} → ℝ) :
    fiberOn X I y = {u | mergeCoords I u y ∈ X} := by rfl

@[simp, grind =]
lemma mem_fiberOn_iff {n : ℕ} {X : Set (Fin n → ℝ)} {I : Finset (Fin n)}
    {y : {j : Fin n // j ∉ I} → ℝ} {u : Fin I.card → ℝ} :
    u ∈ fiberOn X I y ↔ mergeCoords I u y ∈ X := by rfl

lemma res_mergeCoords {n : ℕ} (I : Finset (Fin n)) (u : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) :
    (fun k ↦ mergeCoords I u y (I.orderIsoOfFin rfl k).1) = u := by
  ext k; exact mergeCoords_orderIsoOfFin I u y k

private lemma mergeCoords_res_eq {n : ℕ} (I : Finset (Fin n)) {x : Fin n → ℝ}
    {y : {j : Fin n // j ∉ I} → ℝ} (hx : ∀ j : {j : Fin n // j ∉ I}, x j.1 = y j) :
    mergeCoords I (fun k ↦ x (I.orderIsoOfFin rfl k).1) y = x := by
  ext i
  by_cases hi : i ∈ I
  · rw [mergeCoords_apply_mem I _ y hi, orderIsoOfFin_symm_val I hi]
  · rw [mergeCoords_apply_not_mem I _ y hi, hx ⟨i, hi⟩]

private lemma norm_mergeCoords_zero {n : ℕ} (I : Finset (Fin n)) (v : Fin I.card → ℝ) :
    ‖mergeCoords I v 0‖ = ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ ?_
    by_cases hi : i ∈ I
    · rw [mergeCoords_apply_mem I v 0 hi]
      exact norm_le_pi_norm v _
    · rw [mergeCoords_apply_not_mem I v 0 hi]
      simp [norm_nonneg v]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (mergeCoords I v 0))).mpr fun k ↦ ?_
    rw [← mergeCoords_orderIsoOfFin I v 0 k]
    exact norm_le_pi_norm (mergeCoords I v 0) _

private lemma norm_res_le {n : ℕ} (I : Finset (Fin n)) (w : Fin n → ℝ) :
    ‖fun k : Fin I.card ↦ w (I.orderIsoOfFin rfl k).1‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun k ↦
    norm_le_pi_norm w (I.orderIsoOfFin rfl k).1

private lemma mergeCoords_add_zero {n : ℕ} (I : Finset (Fin n)) (u v : Fin I.card → ℝ)
    (y : {j : Fin n // j ∉ I} → ℝ) :
    mergeCoords I (u + v) y = mergeCoords I u y + mergeCoords I v 0 := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

private lemma mergeCoords_smul_zero {n : ℕ} (I : Finset (Fin n)) (α : ℝ) (v : Fin I.card → ℝ) :
    mergeCoords I (α • v) 0 = α • mergeCoords I v 0 := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- When $I$ is nonempty, `u ↦ mergeCoords I u y` maps the singular points of the free-coordinate
fiber `fiberOn X I y` in $\mathbb{R}^{|I|}$ bijectively onto the singular points in $\mathbb{R}^n$
of the generalized section freezing $[n] \setminus I$ to $y$. -/
theorem bijOn_mergeCoords_singularPoints {n : ℕ} (X : Set (Fin n → ℝ)) {I : Finset (Fin n)}
    (hI : I.Nonempty) (y : {j : Fin n // j ∉ I} → ℝ) :
    Set.BijOn (fun u ↦ mergeCoords I u y)
      (singularPoints (fiberOn X I y))
      (singularPoints (X ∩ {x : Fin n → ℝ | ∀ j : {j : Fin n // j ∉ I}, x j.1 = y j})) := by
  set F := fiberOn X I y
  set Y := X ∩ {x : Fin n → ℝ | ∀ j : {j : Fin n // j ∉ I}, x j.1 = y j}
  let res (x : Fin n → ℝ) : Fin I.card → ℝ := fun k ↦ x (I.orderIsoOfFin rfl k).1
  have hInj : Function.Injective (fun u ↦ mergeCoords I u y) := fun u₁ u₂ h ↦ by
    dsimp only at h
    rw [← res_mergeCoords I u₁ y, ← res_mergeCoords I u₂ y, h]
  have hLiftStr {u v : Fin I.card → ℝ} (hv : v ∈ strataSubspace F u) :
      mergeCoords I v 0 ∈ strataSubspace Y (mergeCoords I u y) := by
    rcases isStratumAt_iff.mp (mem_strataSubspace_iff.mp hv) with ⟨r, hr, hsat⟩
    have hline := ball_inter_lineHull_subset_iff.mp hsat
    rw [mem_strataSubspace_iff, isStratumAt_iff]
    refine ⟨r, hr, ball_inter_lineHull_subset_iff.mpr fun z hzB α hzαB ↦ ?_⟩
    have hiff_dir {p q : Fin n → ℝ} (hpB : p ∈ Metric.ball (mergeCoords I u y) r)
        (hpY : p ∈ Y) (hqB : q ∈ Metric.ball (mergeCoords I u y) r)
        (hq_eq : ∃ β : ℝ, q = p + β • mergeCoords I v 0) : q ∈ Y := by
      rcases hq_eq with ⟨β, rfl⟩
      have hp_eq : mergeCoords I (res p) y = p := mergeCoords_res_eq I hpY.2
      have hres_pB : res p ∈ Metric.ball u r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : res p - u = res (p - mergeCoords I u y) := by
          ext k; dsimp [res]; rw [mergeCoords_orderEmbOfFin]
        rw [hdiff]
        exact lt_of_le_of_lt (norm_res_le I _) (by simpa [Metric.mem_ball, dist_eq_norm] using hpB)
      have hpβ_eq : p + β • mergeCoords I v 0 = mergeCoords I (res p + β • v) y := by
        rw [← mergeCoords_smul_zero, ← hp_eq, ← mergeCoords_add_zero, hp_eq]
      have hres_pβB : res p + β • v ∈ Metric.ball u r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : res p + β • v - u = res ((p + β • mergeCoords I v 0) - mergeCoords I u y) := by
          rw [hpβ_eq]; ext k; dsimp [res]
          rw [mergeCoords_orderEmbOfFin, mergeCoords_orderEmbOfFin]
          rfl
        rw [hdiff]
        exact lt_of_le_of_lt (norm_res_le I _) (by simpa [Metric.mem_ball, dist_eq_norm] using hqB)
      have hmemF : res p ∈ F := by rw [mem_fiberOn_iff, hp_eq]; exact hpY.1
      have hmemF' : res p + β • v ∈ F := (hline (res p) hres_pB β hres_pβB).mp hmemF
      rw [hpβ_eq]
      exact ⟨mem_fiberOn_iff.mp hmemF', fun j ↦ mergeCoords_apply_not_mem I _ y j.2⟩
    exact ⟨fun hzY ↦ hiff_dir hzB hzY hzαB ⟨α, rfl⟩,
      fun hzαY ↦ hiff_dir hzαB hzαY hzB ⟨-α, by rw [neg_smul]; abel⟩⟩
  have hSingIff (u : Fin I.card → ℝ) :
      u ∈ singularPoints F ↔ mergeCoords I u y ∈ singularPoints Y := by
    rw [mem_singularPoints_iff, mem_singularPoints_iff, isSingularPoint_iff, isSingularPoint_iff]
    constructor
    · intro hbotF
      have hne_ball : ∀ r : ℝ, 0 < r → (F ∩ Metric.ball u r).Nonempty := by
        intro r hr
        by_contra hemp
        let k₀ : Fin I.card := ⟨0, Finset.card_pos.mpr hI⟩
        have hmem : Pi.single k₀ (1 : ℝ) ∈ strataSubspace F u := by
          rw [mem_strataSubspace_iff, isStratumAt_iff]
          exact ⟨r, hr, ball_inter_lineHull_subset_iff.mpr fun z hzB _ hzαB ↦
            ⟨fun hzF ↦ (hemp ⟨z, hzF, hzB⟩).elim, fun hzαF ↦ (hemp ⟨_, hzαF, hzαB⟩).elim⟩⟩
        rw [hbotF, Submodule.mem_bot] at hmem
        have h1 : (1 : ℝ) = 0 := by simpa using congr_fun hmem k₀
        norm_num at h1
      rw [Submodule.eq_bot_iff]
      intro w hw
      rcases isStratumAt_iff.mp (mem_strataSubspace_iff.mp hw) with ⟨r, hr, hsatY⟩
      have hlineY := ball_inter_lineHull_subset_iff.mp hsatY
      have hw_out : ∀ j : {j : Fin n // j ∉ I}, w j.1 = 0 := by
        intro j
        rcases hne_ball (r / 2) (half_pos hr) with ⟨u₀, hu₀F, hu₀B⟩
        let z₀ := mergeCoords I u₀ y
        have hz₀Y : z₀ ∈ Y := ⟨mem_fiberOn_iff.mp hu₀F,
          fun j' ↦ mergeCoords_apply_not_mem I u₀ y j'.2⟩
        have hz₀B : z₀ ∈ Metric.ball (mergeCoords I u y) r := by
          rw [Metric.mem_ball, dist_eq_norm, show z₀ - mergeCoords I u y =
            mergeCoords I (u₀ - u) 0 by ext i; by_cases hi : i ∈ I <;> simp [z₀, hi],
            norm_mergeCoords_zero]
          have hd : ‖u₀ - u‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₀B
          linarith
        let α : ℝ := r / (4 * (‖w‖ + 1))
        have hα : 0 < α := div_pos hr (by positivity)
        have hαw : ‖α • w‖ < r / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
          calc
            α * ‖w‖ < r / (4 * (‖w‖ + 1)) * (2 * (‖w‖ + 1)) := by
              refine mul_lt_mul_of_pos_left ?_ (div_pos hr (by positivity))
              linarith [norm_nonneg w]
            _ = r / 2 := by
              have hne : ‖w‖ + 1 ≠ 0 := by positivity
              field_simp [hne]; ring
        have hz₀αB : z₀ + α • w ∈ Metric.ball (mergeCoords I u y) r := by
          rw [Metric.mem_ball, dist_eq_norm, show z₀ + α • w - mergeCoords I u y =
            (z₀ - mergeCoords I u y) + α • w by abel]
          have hd : ‖u₀ - u‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₀B
          have hd' : ‖z₀ - mergeCoords I u y‖ = ‖u₀ - u‖ := by
            rw [show z₀ - mergeCoords I u y = mergeCoords I (u₀ - u) 0 by
              ext i; by_cases hi : i ∈ I <;> simp [z₀, hi], norm_mergeCoords_zero]
          linarith [norm_add_le (z₀ - mergeCoords I u y) (α • w)]
        have hz₀αY : z₀ + α • w ∈ Y := (hlineY z₀ hz₀B α hz₀αB).mp hz₀Y
        have h1 : z₀ j.1 = y j := hz₀Y.2 j
        have h2 : z₀ j.1 + α * w j.1 = y j := hz₀αY.2 j
        exact (mul_eq_zero.mp (by linarith : α * w j.1 = 0)).resolve_left (ne_of_gt hα)
      have hw_eq : mergeCoords I (res w) 0 = w := mergeCoords_res_eq I hw_out
      have hres_str : res w ∈ strataSubspace F u := by
        rw [mem_strataSubspace_iff, isStratumAt_iff]
        refine ⟨r, hr, ball_inter_lineHull_subset_iff.mpr fun u₁ hu₁B α hu₁αB ↦ ?_⟩
        let z₁ := mergeCoords I u₁ y
        have hz₁B : z₁ ∈ Metric.ball (mergeCoords I u y) r := by
          rw [Metric.mem_ball, dist_eq_norm, show z₁ - mergeCoords I u y =
            mergeCoords I (u₁ - u) 0 by ext i; by_cases hi : i ∈ I <;> simp [z₁, hi],
            norm_mergeCoords_zero]
          simpa [Metric.mem_ball, dist_eq_norm] using hu₁B
        have hz₁α_eq : z₁ + α • w = mergeCoords I (u₁ + α • res w) y :=
          calc
            z₁ + α • w = mergeCoords I u₁ y + α • mergeCoords I (res w) 0 := by rw [hw_eq]
            _ = mergeCoords I (u₁ + α • res w) y := by
              rw [← mergeCoords_smul_zero, ← mergeCoords_add_zero]
        have hz₁αB : z₁ + α • w ∈ Metric.ball (mergeCoords I u y) r := by
          rw [hz₁α_eq, Metric.mem_ball, dist_eq_norm, show mergeCoords I (u₁ + α • res w) y -
            mergeCoords I u y = mergeCoords I (u₁ + α • res w - u) 0 by
              ext i; by_cases hi : i ∈ I <;> simp [hi], norm_mergeCoords_zero]
          simpa [Metric.mem_ball, dist_eq_norm] using hu₁αB
        have hiffY := hlineY z₁ hz₁B α hz₁αB
        rw [hz₁α_eq] at hiffY
        exact ⟨fun hu₁F ↦ ((hiffY.mp ⟨mem_fiberOn_iff.mp hu₁F,
          fun j ↦ mergeCoords_apply_not_mem I _ y j.2⟩).1),
          fun hu₁αF ↦ ((hiffY.mpr ⟨mem_fiberOn_iff.mp hu₁αF,
            fun j ↦ mergeCoords_apply_not_mem I _ y j.2⟩).1)⟩
      rw [hbotF, Submodule.mem_bot] at hres_str
      rw [← hw_eq, hres_str]
      ext i; by_cases hi : i ∈ I <;> simp [hi]
    · intro hbotY
      rw [Submodule.eq_bot_iff]
      intro v hv
      have h0 : mergeCoords I v 0 = 0 := (Submodule.mem_bot ℝ).mp (hbotY ▸ hLiftStr hv)
      rw [← res_mergeCoords I v 0, h0]
      rfl
  refine ⟨fun u hu ↦ (hSingIff u).mp hu, hInj.injOn, fun x hx ↦ ?_⟩
  have hx_on : ∀ j : {j : Fin n // j ∉ I}, x j.1 = y j := by
    intro j
    by_contra hne
    let r : ℝ := |x j.1 - y j|
    have hr : 0 < r := abs_sub_pos.mpr hne
    have hdisj : ∀ z ∈ Metric.ball x r, z ∉ Y := by
      rintro z hzB ⟨_, hz_eq⟩
      have hlt : |z j.1 - x j.1| < r := by
        rw [← Real.norm_eq_abs]
        exact lt_of_le_of_lt (norm_le_pi_norm (z - x) j.1)
          (by simpa [Metric.mem_ball, dist_eq_norm] using hzB)
      rw [hz_eq j, abs_sub_comm] at hlt
      exact lt_irrefl r hlt
    rcases hI with ⟨i₀, _⟩
    have hmem : Pi.single i₀ (1 : ℝ) ∈ strataSubspace Y x := by
      rw [mem_strataSubspace_iff, isStratumAt_iff]
      exact ⟨r, hr, ball_inter_lineHull_subset_iff.mpr fun z hzB _ hzαB ↦
        ⟨fun hzY ↦ (hdisj z hzB hzY).elim, fun hzαY ↦ (hdisj _ hzαB hzαY).elim⟩⟩
    rw [isSingularPoint_iff.mp (mem_singularPoints_iff.mp hx), Submodule.mem_bot] at hmem
    have h1 : (1 : ℝ) = 0 := by simpa using congr_fun hmem i₀
    norm_num at h1
  have hx_eq : mergeCoords I (res x) y = x := mergeCoords_res_eq I hx_on
  exact ⟨res x, (hSingIff (res x)).mpr (hx_eq.symm ▸ hx), hx_eq⟩

private lemma fiberOn_eq_image_comp {n : ℕ} (X : Set (Fin n → ℝ)) (I : Finset (Fin n))
    (y : {j : Fin n // j ∉ I} → ℝ) :
    fiberOn X I y =
      (fun x : Fin n → ℝ ↦ x ∘ fun k ↦ (I.orderIsoOfFin rfl k).1) ''
        (X ∩ ⋂ j : {j : Fin n // j ∉ I}, {x : Fin n → ℝ | x j.1 = y j}) := by
  ext u
  simp only [mem_fiberOn_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hu
    refine ⟨mergeCoords I u y, ⟨hu, fun j ↦ mergeCoords_apply_not_mem I u y j.2⟩, ?_⟩
    ext k; exact mergeCoords_orderIsoOfFin I u y k
  · rintro ⟨x, ⟨hxX, hx_on⟩, rfl⟩
    have hx_eq : mergeCoords I (fun k ↦ x (I.orderIsoOfFin rfl k).1) y = x :=
      mergeCoords_res_eq I hx_on
    change mergeCoords I (fun k ↦ x (I.orderIsoOfFin rfl k).1) y ∈ X
    rwa [hx_eq]

/-- Every free-coordinate fiber of an $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable
relation frozen at rational coordinates is $\langle \mathbb{R}, +, <, \mathbb{Z}
\rangle$-definable. -/
lemma isLargeDefinable_fiberOn_rat {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X)
    (I : Finset (Fin n)) (q : Fin n → ℚ) :
    IsLargeDefinable (fiberOn X I (fun j ↦ (q j.1 : ℝ))) := by
  rw [fiberOn_eq_image_comp]
  exact (hX.inter (isLargeDefinable_iInter_of_finite fun j : {j : Fin n // j ∉ I} ↦
    (isSmallDefinable_coordEq_rat j.1 (q j.1)).isLargeDefinable)).image_comp _

/-- Proposition 6.5 (`\label{pr:CNS1}`): for any $n \in \mathbb{N}$ and any
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, $X$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable if and only if every rational generalized section of
$X$ has finitely many singular points. -/
theorem isSmallDefinable_iff_ratGenSections_finite_singularPoints {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) :
    IsSmallDefinable X ↔
      ∀ Y : Set (Fin n → ℝ), IsRatGenSection X Y → (singularPoints Y).Finite := by
  constructor
  · intro hSmall Y hY
    rcases isRatGenSection_iff_exists_finset.mp hY with ⟨S, q, rfl⟩
    have hYS : IsSmallDefinable (X ∩ {x | ∀ j ∈ S, x j = (q j : ℝ)}) := by
      have hEq : {x : Fin n → ℝ | ∀ j ∈ S, x j = (q j : ℝ)} =
          ⋂ j ∈ S, {x : Fin n → ℝ | x j = (q j : ℝ)} := by
        ext x; simp
      rw [hEq]
      exact hSmall.inter (isSmallDefinable_biInter_finset
        (fun j ↦ isSmallDefinable_coordEq_rat j (q j)) S)
    exact hYS.finite_singularPoints
  · intro hFin
    classical
    have hFiber : ∀ k : ℕ, ∀ I : Finset (Fin n), I.card = k → ∀ q : Fin n → ℚ,
        IsSmallDefinable (fiberOn X I (fun j ↦ (q j.1 : ℝ))) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro I hk q
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hsub : Subsingleton (Fin I.card → ℝ) :=
            ⟨fun u v ↦ funext fun l ↦ absurd l.2 (by omega)⟩
          by_cases hne : (fiberOn X I (fun j ↦ (q j.1 : ℝ))).Nonempty
          · rcases hne with ⟨u₀, hu₀⟩
            have hUniv : fiberOn X I (fun j ↦ (q j.1 : ℝ)) = Set.univ := by
              ext u; simp [Subsingleton.elim u u₀, hu₀]
            rw [hUniv]
            exact isSmallDefinable_univ
          · rw [Set.not_nonempty_iff_eq_empty.mp hne]
            exact isSmallDefinable_empty
        · have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
          let F := fiberOn X I (fun j ↦ (q j.1 : ℝ))
          have hFLarge : IsLargeDefinable F := isLargeDefinable_fiberOn_rat hX I q
          refine (isSmallDefinable_iff_finite_singularPoints_and_ratSections hFLarge).mpr
            ⟨?_, fun l c ↦ ?_⟩
          · have hBij := bijOn_mergeCoords_singularPoints X hIne (fun j ↦ (q j.1 : ℝ))
            let Y := X ∩ {x : Fin n → ℝ | ∀ j : {j : Fin n // j ∉ I}, x j.1 = (q j.1 : ℝ)}
            have hY_gen : IsRatGenSection X Y := by
              refine isRatGenSection_iff_exists_finset.mpr ⟨Finset.univ \ I, q, ?_⟩
              ext x; simp [Y]
            exact hBij.finite_iff_finite.mpr (hFin Y hY_gen)
          · let i₀ : Fin n := (I.orderIsoOfFin rfl l).1
            have hi₀ : i₀ ∈ I := (I.orderIsoOfFin rfl l).2
            let I' : Finset (Fin n) := I.erase i₀
            let q' : Fin n → ℚ := Function.update q i₀ c
            have hcard_lt : I'.card < k := hk ▸ Finset.card_erase_lt_of_mem hi₀
            have hF'_small : IsSmallDefinable (fiberOn X I' (fun j ↦ (q' j.1 : ℝ))) :=
              ih I'.card hcard_lt I' rfl q'
            let idx : Fin I'.card → Fin I.card := fun k' ↦
              (I.orderIsoOfFin rfl).symm
                ⟨(I'.orderIsoOfFin rfl k').1,
                  Finset.erase_subset i₀ I (I'.orderIsoOfFin rfl k').2⟩
            have hEq : ratSection F l c =
                ((fun u : Fin I.card → ℝ ↦ u ∘ idx) ⁻¹'
                  fiberOn X I' (fun j ↦ (q' j.1 : ℝ))) ∩
                {u : Fin I.card → ℝ | u l = (c : ℝ)} := by
              ext u
              simp only [mem_ratSection_iff, Set.mem_inter_iff, Set.mem_preimage,
                mem_fiberOn_iff, Set.mem_ofPred_eq]
              refine and_congr_left fun hul ↦ ?_
              suffices hmerge : mergeCoords I u (fun j ↦ (q j.1 : ℝ)) =
                  mergeCoords I' (u ∘ idx) (fun j ↦ (q' j.1 : ℝ)) by
                dsimp only [F]; rw [mem_fiberOn_iff, hmerge]
              ext i
              by_cases hi' : i ∈ I'
              · have hiI : i ∈ I := Finset.erase_subset i₀ I hi'
                rw [mergeCoords_apply_mem I u _ hiI, mergeCoords_apply_mem I' _ _ hi']
                dsimp [idx]
                congr 2
                exact Subtype.ext (orderIsoOfFin_symm_val I' hi').symm
              · rw [mergeCoords_apply_not_mem I' _ _ hi']
                by_cases hiI : i ∈ I
                · have hii₀ : i = i₀ := by_contra fun hne ↦
                    hi' (Finset.mem_erase.mpr ⟨hne, hiI⟩)
                  subst hii₀
                  rw [mergeCoords_apply_mem I u _ hiI]
                  have hsymm : (I.orderIsoOfFin rfl).symm ⟨i₀, hiI⟩ = l :=
                    orderIsoOfFin_val_symm I l hiI
                  rw [hsymm, hul]
                  simp [q']
                · have hne : i ≠ i₀ := fun h ↦ hiI (h ▸ hi₀)
                  rw [mergeCoords_apply_not_mem I u _ hiI]
                  simp [q', hne]
            rw [hEq]
            exact (hF'_small.preimage_comp idx).inter (isSmallDefinable_coordEq_rat l c)
    refine (isSmallDefinable_iff_finite_singularPoints_and_ratSections hX).mpr
      ⟨hFin X (isRatGenSection_self X), fun i c ↦ ?_⟩
    let I : Finset (Fin n) := Finset.univ.erase i
    let q : Fin n → ℚ := Function.update 0 i c
    have hFS := hFiber I.card I rfl q
    have hEq : ratSection X i c =
        ((fun x : Fin n → ℝ ↦ x ∘ fun k ↦ (I.orderIsoOfFin rfl k).1) ⁻¹'
          fiberOn X I (fun j ↦ (q j.1 : ℝ))) ∩
        {x : Fin n → ℝ | x i = (c : ℝ)} := by
      ext x
      simp only [mem_ratSection_iff, Set.mem_inter_iff, Set.mem_preimage, mem_fiberOn_iff,
        Set.mem_ofPred_eq]
      refine and_congr_left fun hxi ↦ ?_
      have hx_on : ∀ j : {j : Fin n // j ∉ I}, x j.1 = (q j.1 : ℝ) := by
        rintro ⟨j, hj⟩
        have hji : j = i := by_contra fun hne ↦
          hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst hji; simp [q, hxi]
      change x ∈ X ↔ mergeCoords I (fun k ↦ x (I.orderIsoOfFin rfl k).1) (fun j ↦ (q j.1 : ℝ)) ∈ X
      rw [mergeCoords_res_eq I hx_on]
    rw [hEq]
    exact (hFS.preimage_comp _).inter (isSmallDefinable_coordEq_rat i c)

end Papers.arxiv_2002_04282
