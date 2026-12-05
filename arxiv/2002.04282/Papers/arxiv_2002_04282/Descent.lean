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

public import Papers.arxiv_2002_04282.CanonicalSubspaces

/-!
# Cell-Height Descent and Characterization of $\langle \mathbb{R}, +, <, 1 \rangle$-Definability

Cell-height partial order on partitioned neighborhood classes $E^{(I)} = E \cap Q'_I$, genuine
counterexamples to the two literal typos in Lemma 6.4 and $\chi(x)$, the sharp repaired descent
equivalence (Lemma 6.4), the characterization of $\langle \mathbb{R}, +, <, 1 \rangle$-definable
relations among $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relations (Theorem 6.1),
and the two sharpness examples, from Section 6.1 of Alexis Bès and Christian Choffrut, *"Theories
of real addition with and without a predicate for integers"* (`arXiv:2002.04282v1`), under standard
Lean axioms.

## Main declarations

- `cellHeight`, `CellHeightLt`: height pair $h(E^{(I)}) = (\dim(\mathrm{Str}_X(E) \cap Q_I),
  n - |I|)$ and its strict partial order.
- `not_descent_literal_sign_example`, `not_chi_without_subspace_filter_example`: compiling
  counterexamples on genuine carriers for the two source discrepancies in Section 6.1.
- `mem_inter_canonicalOpenCell_iff_descent`: repaired Lemma 6.4 (`\label{le:descente}`).
- `isSmallDefinable_iff_finite_singularPoints_and_ratSections`: Theorem 6.1 (`\label{th:CNS}`).
- `realTimesIntSet`, `diagIntSet`: sharpness examples showing that neither condition (1) nor
  condition (2) of Theorem 6.1 can be dropped.

## Source correspondence

- Section 6.1 (`\label{sec:caract-effectif}`):
  - Cell height and partial order (lines 1361–1380) $\leftrightarrow$ `cellHeight`, `CellHeightLt`
  - Lemma 6.4 (`\label{le:descente}`, lines 1397–1459) $\leftrightarrow$
    `mem_inter_canonicalOpenCell_iff_descent`
  - Theorem 6.1 (`\label{th:CNS}`, lines 1259–1270, 1380–1490) $\leftrightarrow$
    `isSmallDefinable_iff_finite_singularPoints_and_ratSections`
  - Sharpness examples (lines 1272–1275) $\leftrightarrow$ `realTimesIntSet`, `diagIntSet`
-/

public section

namespace Papers.arxiv_2002_04282

open Set

/-! ### Section 6.1.1: Cell Height and Source Erratum Counterexamples -/

/-- The height pair $h(E^{(I)}) = (\dim(\mathrm{Str}_X(E) \cap Q_I),\, n - |I|)$ assigned to a
partitioned neighborhood cell $E^{(I)} = E \cap Q'_I$. -/
noncomputable def cellHeight {n : ℕ} (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ))
    (I : Finset (Fin n)) : ℕ × ℕ :=
  (Module.finrank ℝ ↥(classStrataSubspace X E ⊓ canonicalSubspace I), n - I.card)

lemma cellHeight_def {n : ℕ} (X : Set (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (I : Finset (Fin n)) :
    cellHeight X E I =
      (Module.finrank ℝ ↥(classStrataSubspace X E ⊓ canonicalSubspace I), n - I.card) := by rfl

/-- Componentwise strict partial order on cell heights: $(a', b') < (a, b)$ iff
$(a' < a \land b' \le b) \lor (a' \le a \land b' < b)$. -/
def CellHeightLt (h₁ h₂ : ℕ × ℕ) : Prop :=
  (h₁.1 < h₂.1 ∧ h₁.2 ≤ h₂.2) ∨ (h₁.1 ≤ h₂.1 ∧ h₁.2 < h₂.2)

lemma cellHeightLt_def (h₁ h₂ : ℕ × ℕ) :
    CellHeightLt h₁ h₂ = ((h₁.1 < h₂.1 ∧ h₁.2 ≤ h₂.2) ∨ (h₁.1 ≤ h₂.1 ∧ h₁.2 < h₂.2)) := by rfl

@[grind =]
lemma cellHeightLt_iff {h₁ h₂ : ℕ × ℕ} :
    CellHeightLt h₁ h₂ ↔ (h₁.1 < h₂.1 ∧ h₁.2 ≤ h₂.2) ∨ (h₁.1 ≤ h₂.1 ∧ h₁.2 < h₂.2) := by rfl

lemma cellHeightLt_sum_lt {h₁ h₂ : ℕ × ℕ} (h : CellHeightLt h₁ h₂) :
    h₁.1 + h₁.2 < h₂.1 + h₂.2 := by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

lemma not_cellHeightLt_self (h : ℕ × ℕ) : ¬ CellHeightLt h h :=
  fun hlt ↦ Nat.lt_irrefl _ (cellHeightLt_sum_lt hlt)

/-- Counterexample to the literal sign $y - x = \alpha v$ ($\alpha > 0$) in `arXiv:2002.04282v1`
Lemma 6.4 (`\label{le:descente}`, line 1404) on $n = 1$, $X = (1, +\infty)$, $I = \emptyset$,
$E = X$, and $V = \{(1)\}$:
(1) necessity fails at $x = (2) \in E \cap Q'_\emptyset$;
(2) sufficiency fails at $x = (1/2) \in Q'_\emptyset \setminus E$ (witnessed by $y = (1)$,
$z = (1/4)$, $F = \{(1)\}$, $J = \emptyset$). -/
theorem not_descent_literal_sign_example :
    let X : Set (Fin 1 → ℝ) := {x | 1 < x 0}
    let E : Set (Fin 1 → ℝ) := neighborhoodClass X ![2]
    let V : Finset (Fin 1 → ℚ) := {fun _ ↦ 1}
    let literalCond (x : Fin 1 → ℝ) : Prop :=
      ∃ v ∈ V, (fun i ↦ (v i : ℝ)) ∈ strataSubspace X x ⊓ canonicalSubspace ∅ ∧
      ∃ (y z : Fin 1 → ℝ) (F : Set (Fin 1 → ℝ)) (J : Finset (Fin 1)),
        IsNeighborhoodClass X F ∧ (∅ : Finset (Fin 1)) ⊆ J ∧
        (x ∈ openSegment ℝ y z ∧ ∃ α : ℝ, 0 < α ∧ y - x = α • (fun i ↦ (v i : ℝ))) ∧
        (∀ G K, IsNeighborhoodClass X G →
          CellHeightLt (cellHeight X G K) (cellHeight X E ∅) →
          Disjoint (openSegment ℝ y z) (G ∩ canonicalOpenCell K)) ∧
        ((y ∈ F ∩ canonicalOpenCell J ∧ CellHeightLt (cellHeight X F J) (cellHeight X E ∅) ∧
            IsClassDirAdjacent F E (fun i ↦ (v i : ℝ))) ∨
         (z ∈ F ∩ canonicalOpenCell J ∧ CellHeightLt (cellHeight X F J) (cellHeight X E ∅) ∧
            IsClassDirAdjacent F E (-(fun i ↦ (v i : ℝ)))))
    IsSmallDefinable X ∧ IsPrincipalDirections X V ∧
      (0 < (cellHeight X E ∅).1 ∧ 0 < (cellHeight X E ∅).2) ∧
      (![2] ∈ E ∩ canonicalOpenCell ∅ ∧ ¬ literalCond ![2]) ∧
      (![1 / 2] ∈ canonicalOpenCell ∅ ∧ ![1 / 2] ∉ E ∩ canonicalOpenCell ∅ ∧
        literalCond ![1 / 2]) := by
  intro X E V literalCond
  have hX_small : IsSmallDefinable X := by
    convert isSmallDefinable_ratStrictHalfSpace (fun _ : Fin 1 ↦ (-1 : ℚ)) (-1) using 1
    ext x; simp [X, evalRatLinear_def]
  have hball_in : ∀ u : Fin 1 → ℝ, 1 < u 0 → Metric.ball u (u 0 - 1) ⊆ X := fun u hu w hw ↦ by
    have hw0 := (abs_lt.mp (by
      simpa [Real.dist_eq] using (dist_pi_lt_iff (sub_pos.mpr hu)).mp (Metric.mem_ball.mp hw) 0)).1
    change 1 < w 0; linarith
  have hball_out : ∀ u : Fin 1 → ℝ, u 0 < 1 → Metric.ball u (1 - u 0) ⊆ Xᶜ :=
    fun u hu w hw hwX ↦ by
      have hw0 := (abs_lt.mp (by simpa [Real.dist_eq] using
        (dist_pi_lt_iff (sub_pos.mpr hu)).mp (Metric.mem_ball.mp hw) 0)).2
      change 1 < w 0 at hwX; linarith
  have hE_eq : neighborhoodClass X ![2] = X := by
    ext u; simp only [mem_neighborhoodClass_iff, X, Set.mem_ofPred_eq]
    exact ⟨fun hsim ↦ hsim.mem_iff.mp (by norm_num : (1 : ℝ) < (![2] : Fin 1 → ℝ) 0),
      fun hu ↦ sameNeighborhood_of_ball_subset (by norm_num : (0 : ℝ) < 2 - 1) (sub_pos.mpr hu)
        (hball_in ![2] (by norm_num)) (hball_in u hu)⟩
  have hStr_gt (u : Fin 1 → ℝ) (hu : 1 < u 0) : strataSubspace X u = ⊤ :=
    strataSubspace_eq_top_of_ball_subset (sub_pos.mpr hu) (hball_in u hu)
  have hStr_lt (u : Fin 1 → ℝ) (hu : u 0 < 1) : strataSubspace X u = ⊤ :=
    strataSubspace_eq_top_of_ball_subset_compl (sub_pos.mpr hu) (hball_out u hu)
  have hStr_one : strataSubspace X ![1] = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; by_contra hw0
    have hw0' : w 0 ≠ 0 := fun h0 ↦ hw0 (by ext i; rw [Subsingleton.elim i 0, h0]; rfl)
    rcases isStratumAt_iff.mp (mem_strataSubspace_iff.mp hw) with ⟨r, hr, hsat⟩
    let p : Fin 1 → ℝ := ![1 + r / 2]
    have hpB : p ∈ Metric.ball (![1] : Fin 1 → ℝ) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; rw [Subsingleton.elim i 0]
      change |(1 + r / 2) - 1| < r; rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have h1X : (![1] : Fin 1 → ℝ) ∈ X := hsat ⟨Metric.mem_ball_self hr,
      mem_lineHull_iff.mpr ⟨p, ⟨by change 1 < (1 : ℝ) + r / 2; linarith, hpB⟩, -(r / 2) / w 0,
        by ext i; rw [Subsingleton.elim i 0]; simp [p, div_mul_cancel₀ _ hw0']⟩⟩
    change (1 : ℝ) < 1 at h1X; linarith
  have hHeightE : cellHeight X E ∅ = (1, 1) := by
    dsimp [E]; rw [cellHeight_def, classStrataSubspace_neighborhoodClass,
      hStr_gt ![2] (by norm_num), top_inf_eq, finrank_canonicalSubspace]; simp
  have hPrinc : IsPrincipalDirections X V := isPrincipalDirections_iff.mpr fun u hns I ↦ by
    rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · refine ⟨V, Subset.rfl, ?_⟩
      have hu1 : u ≠ ![1] := fun h ↦ (isNonsingularPoint_iff.mp hns) (h ▸ hStr_one)
      have hu_top : strataSubspace X u = ⊤ := (lt_trichotomy (u 0) 1).elim (hStr_lt u)
        (fun h ↦ h.elim (fun heq ↦
          (hu1 (by ext i; rw [Subsingleton.elim i 0]; simpa using heq)).elim) (hStr_gt u))
      rw [hu_top, canonicalSubspace_empty, top_inf_eq, eq_top_iff]; intro w _
      rw [show w = (w 0) • (fun _ : Fin 1 ↦ ((1 : ℚ) : ℝ)) by
        ext i; rw [Subsingleton.elim i 0]; simp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ ↦ 1, by simp [V], rfl⟩)
    · rw [show I = Finset.univ by
          ext j; rw [Subsingleton.elim j i₀]; exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ hi₀⟩,
        canonicalSubspace_univ, inf_bot_eq]
      exact ⟨∅, Finset.empty_subset V, by simp⟩
  have hcell_ne0 (c : ℝ) (hc : c ≠ 0) : (![c] : Fin 1 → ℝ) ∈ canonicalOpenCell ∅ :=
    mem_canonicalOpenCell_iff.mpr ⟨by simp, fun i _ ↦ by rw [Subsingleton.elim i 0]; simpa using hc⟩
  refine ⟨hX_small, hPrinc, by rw [hHeightE]; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
    ⟨⟨by dsimp [E]; rw [hE_eq]; change (1 : ℝ) < 2; norm_num, hcell_ne0 2 (by norm_num)⟩, ?_⟩,
    hcell_ne0 (1 / 2) (by norm_num),
    fun h ↦ by dsimp [E] at h; rw [hE_eq] at h; have h1 : (1 : ℝ) < 1 / 2 := h.1; linarith, ?_⟩
  · rintro ⟨v, hvV, _, y, z, F, J, hF, _, ⟨_, α, hα, hyx⟩, _, h3⟩
    rw [Finset.mem_singleton] at hvV; subst hvV
    have hy0 : y 0 = 2 + α := by have h0 := congr_fun hyx 0; simp at h0; linarith
    have hgt1_absurd (u : Fin 1 → ℝ) (hu1 : 1 < u 0) (huFJ : u ∈ F ∩ canonicalOpenCell J)
        (hlt : CellHeightLt (cellHeight X F J) (cellHeight X E ∅)) : False := by
      have huE : u ∈ E := by dsimp [E]; rwa [hE_eq]
      have hFE : F = E := (hF.eq_neighborhoodClass_of_mem huFJ.1).trans
        ((isNeighborhoodClass_neighborhoodClass X ![2]).eq_neighborhoodClass_of_mem huE).symm
      have hJ : J = ∅ := by
        ext i; refine ⟨fun hi ↦ ?_, by simp⟩
        have := (mem_canonicalOpenCell_iff.mp huFJ.2).1 i hi
        rw [Subsingleton.elim i 0] at this; linarith
      rw [hFE, hJ] at hlt; exact not_cellHeightLt_self _ hlt
    rcases h3 with ⟨hyFJ, hlt, _⟩ | ⟨hzFJ, hlt, hAdj⟩
    · exact hgt1_absurd y (by linarith) hyFJ hlt
    · rcases isPointDirAdjacent_iff.mp (isPointDirAdjacent_of_mem_of_isClassDirAdjacent hF
        (isNeighborhoodClass_neighborhoodClass X ![2]) hAdj hzFJ.1) with ⟨ε, hε, hshift⟩
      have hz_mem : z + (ε / 2) • (-(fun _ : Fin 1 ↦ ((1 : ℚ) : ℝ))) ∈ X := by
        have := hshift (ε / 2) (half_pos hε) (half_le_self (le_of_lt hε))
        dsimp [E] at this; rwa [hE_eq] at this
      simp only [X, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Rat.cast_one] at hz_mem
      exact hgt1_absurd z (by linarith) hzFJ hlt
  · refine ⟨fun _ ↦ 1, Finset.mem_singleton_self _,
      by rw [hStr_lt ![1 / 2] (by norm_num), canonicalSubspace_empty]; trivial,
      ![1], ![1 / 4], neighborhoodClass X ![1], ∅,
      isNeighborhoodClass_neighborhoodClass X ![1], Subset.rfl,
      ⟨⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num,
        by ext i; rw [Subsingleton.elim i 0]; simp; norm_num⟩,
       1 / 2, by norm_num, by ext i; rw [Subsingleton.elim i 0]; simp; norm_num⟩,
      ?_, Or.inl ⟨⟨self_mem_neighborhoodClass X ![1], hcell_ne0 1 one_ne_zero⟩, ?_, ?_⟩⟩
    · intro G K hG hlt; rw [Set.disjoint_left]
      rintro w ⟨a, b, ha, hb, hab, rfl⟩ ⟨hwG, hwK⟩
      let w₀ : Fin 1 → ℝ := a • ![1] + b • ![1 / 4]
      have hw0_pos : 1 / 4 < w₀ 0 := by change 1 / 4 < a * 1 + b * (1 / 4); nlinarith
      have hw0_lt1 : w₀ 0 < 1 := by change a * 1 + b * (1 / 4) < 1; nlinarith
      have hK : K = ∅ := by
        ext i; refine ⟨fun hi ↦ ?_, by simp⟩
        have := (mem_canonicalOpenCell_iff.mp hwK).1 i hi
        rw [Subsingleton.elim i 0] at this; linarith
      have hHG : cellHeight X G K = (1, 1) := by
        rw [cellHeight_def, hK, hG.classStrataSubspace_eq hwG, hStr_lt w₀ hw0_lt1,
          top_inf_eq, finrank_canonicalSubspace]; simp
      rw [hHG, hHeightE] at hlt; exact not_cellHeightLt_self _ hlt
    · rw [hHeightE, cellHeight_def, classStrataSubspace_neighborhoodClass, hStr_one,
        bot_inf_eq, finrank_bot]; exact Or.inl ⟨Nat.zero_lt_one, by simp⟩
    · refine isClassDirAdjacent_iff.mpr ⟨![1], self_mem_neighborhoodClass X ![1],
        isPointDirAdjacent_iff.mpr ⟨1, zero_lt_one, fun t ht _ ↦ ?_⟩⟩
      dsimp [E]; rw [hE_eq]; simp only [X, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Rat.cast_one]; linarith

/-- Counterexample showing that in `arXiv:2002.04282v1` page 23, line 1469, omitting the filter
$v \in Q_I$ from $V'$ in $\chi(x)$ produces false positives: for $n = 2$,
$X = \{w \in \mathbb{R}^2 \mid 0 < w_1 < 1\}$, $I = \{1\}$, $E = X$ ($E \cap Q'_I = \emptyset$),
and $v = (1, -1) \notin Q_I$, the formula $\chi_v(x)$ holds at $x = (1, 0) \in Q'_I \setminus E$. -/
theorem not_chi_without_subspace_filter_example :
    let X : Set (Fin 2 → ℝ) := {w | 0 < w 1 ∧ w 1 < 1}
    let I : Finset (Fin 2) := {1}
    let E : Set (Fin 2 → ℝ) := neighborhoodClass X ![0, 1 / 2]
    let v : Fin 2 → ℚ := ![1, -1]
    IsSmallDefinable X ∧
      E ∩ canonicalOpenCell I = ∅ ∧
      (0 < (cellHeight X E I).1 ∧ 0 < (cellHeight X E I).2) ∧
      (fun i ↦ (v i : ℝ)) ∈ classStrataSubspace X E ∧
      (fun i ↦ (v i : ℝ)) ∉ canonicalSubspace I ∧
      ![1, 0] ∈ canonicalOpenCell I ∧ ![1, 0] ∉ E ∧
      ∃ (α β : ℝ) (F : Set (Fin 2 → ℝ)) (J : Finset (Fin 2)),
        α < 0 ∧ 0 < β ∧ IsNeighborhoodClass X F ∧
        (∀ γ : ℝ, α < γ ∧ γ < β → ∀ G K, IsNeighborhoodClass X G →
          CellHeightLt (cellHeight X G K) (cellHeight X E I) →
          ![1, 0] + γ • (fun i ↦ (v i : ℝ)) ∉ G ∩ canonicalOpenCell K) ∧
        ![1, 0] + α • (fun i ↦ (v i : ℝ)) ∈ F ∩ canonicalOpenCell J ∧
        CellHeightLt (cellHeight X F J) (cellHeight X E I) ∧
        IsClassDirAdjacent F E (fun i ↦ (v i : ℝ)) := by
  intro X I E v
  have hX_small : IsSmallDefinable X := by
    convert (isSmallDefinable_ratStrictHalfSpace ![0, -1] 0).inter
      (isSmallDefinable_ratStrictHalfSpace ![0, 1] 1) using 1
    ext w; simp [X, evalRatLinear_def, Fin.sum_univ_two]
  have hball_in (w : Fin 2 → ℝ) (hw0 : 0 < w 1) (hw1 : w 1 < 1) :
      Metric.ball w (min (w 1) (1 - w 1)) ⊆ X := fun u hu ↦ by
    rcases abs_lt.mp ((mem_ball_fin2_iff (lt_min hw0 (sub_pos.mpr hw1))).mp hu).2 with ⟨_, _⟩
    exact ⟨by linarith [min_le_left (w 1) (1 - w 1)], by linarith [min_le_right (w 1) (1 - w 1)]⟩
  have hball_out_neg (w : Fin 2 → ℝ) (hw : w 1 < 0) : Metric.ball w (-w 1) ⊆ Xᶜ :=
    fun u hu huX ↦ by
      linarith [(abs_lt.mp ((mem_ball_fin2_iff (neg_pos.mpr hw)).mp hu).2).2, huX.1]
  have hE_eq : neighborhoodClass X ![0, 1 / 2] = X := by
    ext w; simp only [mem_neighborhoodClass_iff, X, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.mem_iff.mp ⟨by norm_num, by norm_num⟩, fun ⟨hw0, hw1⟩ ↦
      sameNeighborhood_of_ball_subset (by norm_num) (lt_min hw0 (sub_pos.mpr hw1))
        (hball_in ![0, 1 / 2] (by norm_num) (by norm_num)) (hball_in w hw0 hw1)⟩
  have hStr_in (w : Fin 2 → ℝ) (hw0 : 0 < w 1) (hw1 : w 1 < 1) : strataSubspace X w = ⊤ :=
    strataSubspace_eq_top_of_ball_subset (lt_min hw0 (sub_pos.mpr hw1)) (hball_in w hw0 hw1)
  have hStr_neg (w : Fin 2 → ℝ) (hw : w 1 < 0) : strataSubspace X w = ⊤ :=
    strataSubspace_eq_top_of_ball_subset_compl (neg_pos.mpr hw) (hball_out_neg w hw)
  have hHoriz (w : Fin 2 → ℝ) : canonicalSubspace {1} ≤ strataSubspace X w := fun u hu ↦ by
    have hu1 : u 1 = 0 := (mem_canonicalSubspace_iff.mp hu) 1 (Finset.mem_singleton_self 1)
    exact mem_strataSubspace_iff.mpr (isStratumAt_iff.mpr ⟨1, zero_lt_one, fun z ⟨_, hzhull⟩ ↦ by
      rcases mem_lineHull_iff.mp hzhull with ⟨q, ⟨hqX, _⟩, t, rfl⟩; simpa [X, hu1] using hqX⟩)
  have hNotVert01 : (![0, 1] : Fin 2 → ℝ) ∉ strataSubspace X ![0, 1] := fun hv ↦ by
    rcases (mem_strataSubspace_iff.mp hv).mem_iff_add_smul_mem with ⟨r, hr, hα⟩
    let s := min (r / 4) (1 / 2)
    have hs : 0 < s := lt_min (by positivity) (by norm_num)
    have h1 : ‖(![0, 1] : Fin 2 → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
    have hnorm : ‖(-s) • (![0, 1] : Fin 2 → ℝ)‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs]
      nlinarith [min_le_left (r / 4) (1 / 2), norm_nonneg (![0, 1] : Fin 2 → ℝ)]
    have h01 := (hα (-s) hnorm).mpr
      ⟨by simp; linarith [min_le_right (r / 4) (1 / 2)], by simp; linarith⟩
    simp [X] at h01
  have hHeightE : cellHeight X E I = (1, 1) := by
    dsimp [E, I]; rw [cellHeight_def, classStrataSubspace_neighborhoodClass,
      hStr_in ![0, 1 / 2] (by norm_num) (by norm_num), top_inf_eq, finrank_canonicalSubspace]; simp
  refine ⟨hX_small, ?_, by rw [hHeightE]; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
    ?_, ?_, ?_, ?_, -1, 1 / 2, neighborhoodClass X ![0, 1], {0},
    by norm_num, by norm_num, isNeighborhoodClass_neighborhoodClass X ![0, 1], ?_, ?_, ?_, ?_⟩
  · ext w; dsimp [E]; rw [hE_eq]
    simp only [Set.mem_inter_iff, X, Set.mem_ofPred_eq, mem_canonicalOpenCell_iff,
      I, Finset.mem_singleton, forall_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hw0, _⟩, hw_zero, _⟩; linarith
  · dsimp [E]; rw [classStrataSubspace_neighborhoodClass,
      hStr_in ![0, 1 / 2] (by norm_num) (by norm_num)]; trivial
  · rw [mem_canonicalSubspace_iff]; intro h; have := h 1 (by simp [I]); simp [v] at this
  · rw [mem_canonicalOpenCell_iff_eq_zeroFinset]; ext i; fin_cases i <;> simp [I]
  · dsimp [E]; rw [hE_eq]; intro h; simp [X] at h
  · intro γ ⟨hγ1, hγ2⟩ G K hG hlt ⟨hpG, hpK⟩
    set p : Fin 2 → ℝ := ![1, 0] + γ • (fun i ↦ (v i : ℝ))
    have hp0 : p 0 = 1 + γ := by change (1 : ℝ) + γ * ((![1, -1] : Fin 2 → ℚ) 0 : ℝ) = _; norm_num
    have hp1 : p 1 = -γ := by change (0 : ℝ) + γ * ((![1, -1] : Fin 2 → ℚ) 1 : ℝ) = _; norm_num
    have hK_empty_of_ne (hne : γ ≠ 0) : K = ∅ := by
      rw [mem_canonicalOpenCell_iff_eq_zeroFinset.mp hpK]; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases i
      · change p 0 ≠ 0; linarith
      · change p 1 ≠ 0; intro h0; apply hne; linarith
    rcases lt_trichotomy γ 0 with hneg | rfl | hpos
    · have hHG : cellHeight X G K = (2, 2) := by
        rw [cellHeight_def, hG.classStrataSubspace_eq hpG, hStr_in p (by linarith) (by linarith),
          hK_empty_of_ne (ne_of_lt hneg), top_inf_eq, finrank_canonicalSubspace]; simp
      rw [hHG, hHeightE] at hlt; have := cellHeightLt_sum_lt hlt; omega
    · have hp_eq : p = ![1, 0] := fin2_ext (by simp [hp0]) (by simp [hp1])
      have hK : K = I := by
        rw [mem_canonicalOpenCell_iff_eq_zeroFinset.mp hpK, hp_eq]; ext i; fin_cases i <;> simp [I]
      have ha_ge : 1 ≤ (cellHeight X G K).1 := by
        dsimp [cellHeight]; rw [hG.classStrataSubspace_eq hpG, hK]; dsimp [I]
        have hle := Submodule.finrank_mono (le_inf (hHoriz p) le_rfl)
        rwa [finrank_canonicalSubspace] at hle
      have hb_eq : (cellHeight X G K).2 = 1 := by simp [cellHeight, hK, I]
      rw [hHeightE] at hlt; rcases hlt with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hHG : cellHeight X G K = (2, 2) := by
        rw [cellHeight_def, hG.classStrataSubspace_eq hpG, hStr_neg p (by linarith),
          hK_empty_of_ne (ne_of_gt hpos), top_inf_eq, finrank_canonicalSubspace]; simp
      rw [hHG, hHeightE] at hlt; have := cellHeightLt_sum_lt hlt; omega
  · rw [show (![1, 0] : Fin 2 → ℝ) + (-1 : ℝ) • (fun i ↦ (v i : ℝ)) = ![0, 1] by
      ext i; fin_cases i <;> simp [v]]
    refine ⟨self_mem_neighborhoodClass X ![0, 1], mem_canonicalOpenCell_iff_eq_zeroFinset.mpr ?_⟩
    ext i; fin_cases i <;> simp
  · rw [hHeightE]
    have hInf : classStrataSubspace X (neighborhoodClass X ![0, 1]) ⊓
        canonicalSubspace {0} = ⊥ := by
      rw [classStrataSubspace_neighborhoodClass, Submodule.eq_bot_iff]; intro u ⟨huS, hu0⟩
      have hu0' : u 0 = 0 := (mem_canonicalSubspace_iff.mp hu0) 0 (Finset.mem_singleton_self 0)
      by_contra hu_ne; have hu1 : u 1 ≠ 0 := fun h1 ↦ hu_ne (fin2_ext hu0' h1)
      have hscale : (u 1)⁻¹ • u = ![0, 1] :=
        fin2_ext (by simp [hu0']) (by simp [inv_mul_cancel₀ hu1])
      exact hNotVert01 (hscale ▸ (strataSubspace X ![0, 1]).smul_mem (u 1)⁻¹ huS)
    rw [cellHeight_def, hInf, finrank_bot]; exact Or.inl ⟨Nat.zero_lt_one, by simp⟩
  · refine isClassDirAdjacent_iff.mpr ⟨![0, 1], self_mem_neighborhoodClass X ![0, 1],
      isPointDirAdjacent_iff.mpr ⟨1 / 2, by norm_num, fun t ht0 htle ↦ ?_⟩⟩
    dsimp [E]; rw [hE_eq]; exact ⟨by simp [v]; linarith, by simp [v]; linarith⟩

/-! ### Section 6.1.2: Repaired Descent Lemma (`\label{le:descente}`) -/

private lemma openSegment_param_of_sub_eq_smul {n : ℕ} {x y z w : Fin n → ℝ} {α : ℝ}
    (hx : x ∈ openSegment ℝ y z) (hα : 0 < α) (hxy : x - y = α • w) :
    ∃ β > 0, z = x + β • w ∧
      ∀ t : ℝ, 0 < t → t < α + β → y + t • w ∈ openSegment ℝ y z := by
  rcases hx with ⟨a, b, ha, hb, hab, hx_eq⟩
  let β : ℝ := (a / b) * α
  have hβ : 0 < β := mul_pos (div_pos ha hb) hα
  have h1 : b • (z - x) = a • (x - y) := by
    calc
      b • (z - x) = a • y + b • z - (a + b) • x + a • (x - y) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = a • (x - y) := by rw [hx_eq, hab, one_smul, sub_self, zero_add]
  have h2 : z - x = β • w := by
    calc
      z - x = b⁻¹ • (b • (z - x)) := (inv_smul_smul₀ (ne_of_gt hb) _).symm
      _ = b⁻¹ • (a • (α • w)) := by rw [h1, hxy]
      _ = β • w := by rw [smul_smul, smul_smul]; dsimp [β]; ring_nf
  have hz_eq : z = x + β • w := by rw [add_comm]; exact eq_add_of_sub_eq h2
  refine ⟨β, hβ, hz_eq, fun t ht0 htab ↦ ?_⟩
  rw [show y = x - α • w by rw [← hxy]; abel, hz_eq,
    show x - α • w + t • w = x + (t - α) • w by rw [sub_smul]; abel]
  exact mem_openSegment_lineDir (by linarith) (by linarith)

private lemma cellHeightLt_of_boundary {n : ℕ} {X E G : Set (Fin n → ℝ)}
    {I K : Finset (Fin n)} {w p : Fin n → ℝ}
    (hE : IsNeighborhoodClass X E) (hG : IsNeighborhoodClass X G)
    (hwE : w ∈ classStrataSubspace X E) (hwI : w ∈ canonicalSubspace I)
    (hpG : p ∈ G) (hpcl : p ∈ closure (lineDir w p ∩ E))
    (hIK : I ⊆ K) (hImp : I = K → G ≠ E) :
    CellHeightLt (cellHeight X G K) (cellHeight X E I) := by
  have hSub_le : classStrataSubspace X G ⊓ canonicalSubspace K ≤
      classStrataSubspace X E ⊓ canonicalSubspace I :=
    inf_le_inf (classStrataSubspace_le_of_mem_closure hE hG hpG hpcl)
      (canonicalSubspace_antitone hIK)
  have ha_le : (cellHeight X G K).1 ≤ (cellHeight X E I).1 := by
    dsimp [cellHeight]; exact Submodule.finrank_mono hSub_le
  by_cases hEq : I = K
  · subst hEq
    have hnot := not_mem_classStrataSubspace_of_mem_closure_of_ne hE hG hpG hpcl (hImp rfl).symm
    have hw_inf : w ∈ classStrataSubspace X E ⊓ canonicalSubspace I := ⟨hwE, hwI⟩
    have hlt_sub := lt_of_le_of_ne hSub_le fun h ↦ hnot (h ▸ hw_inf).1
    exact Or.inl ⟨by dsimp [cellHeight]; exact Submodule.finrank_lt_finrank_of_lt hlt_sub, le_rfl⟩
  · have hcard_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIK, hEq⟩)
    have hK_le : K.card ≤ n := by simpa using K.card_le_univ
    exact Or.inr ⟨ha_le, by dsimp [cellHeight]; omega⟩

private lemma descent_sufficiency_ray {n : ℕ} {X E F : Set (Fin n → ℝ)}
    {I J : Finset (Fin n)} {x y z w : Fin n → ℝ} {α : ℝ}
    (hX : IsLargeDefinable X) (hE : IsNeighborhoodClass X E) (hF : IsNeighborhoodClass X F)
    (hxI : x ∈ canonicalOpenCell I) (hwI : w ∈ canonicalSubspace I) (hw0 : w ≠ 0)
    (hxseg : x ∈ openSegment ℝ y z) (hα : 0 < α) (hxy : x - y = α • w)
    (hdisj : ∀ G K, IsNeighborhoodClass X G →
      CellHeightLt (cellHeight X G K) (cellHeight X E I) →
      Disjoint (openSegment ℝ y z) (G ∩ canonicalOpenCell K))
    (hyF : y ∈ F ∩ canonicalOpenCell J) (hAdj : IsClassDirAdjacent F E w) :
    x ∈ E ∩ canonicalOpenCell I := by
  have hyAdj := isPointDirAdjacent_of_mem_of_isClassDirAdjacent hF hE hAdj hyF.1
  have hwE := mem_classStrataSubspace_of_isPointDirAdjacent hX hE hyAdj
  rcases openSegment_param_of_sub_eq_smul hxseg hα hxy with ⟨β, hβ, _, hmem_seg⟩
  rcases isPointDirAdjacent_iff.mp hyAdj with ⟨ε₀, hε₀, hε₀_mem⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ ∀ s : ℝ, 0 < s → s ≤ t → y + s • w ∈ E}
  by_cases hαS : α ∈ S
  · exact ⟨(show x = y + α • w by rw [← hxy]; abel) ▸ hαS.2 α hα le_rfl, hxI⟩
  · exfalso
    have hminS : min ε₀ α ∈ S := ⟨lt_min hε₀ hα, fun s hs0 hsle ↦
      hε₀_mem s hs0 (le_trans hsle (min_le_left _ _))⟩
    have hupper : ∀ t ∈ S, t ≤ α := fun t ht ↦ le_of_not_gt fun hgt ↦
      hαS ⟨hα, fun s hs0 hsle ↦ ht.2 s hs0 (le_trans hsle (le_of_lt hgt))⟩
    have hbdd : BddAbove S := ⟨α, hupper⟩
    let γ' : ℝ := sSup S
    have hγ'_pos : 0 < γ' := lt_of_lt_of_le hminS.1 (le_csSup hbdd hminS)
    have hγ'_le : γ' ≤ α := csSup_le ⟨min ε₀ α, hminS⟩ hupper
    have hγ'_Ioo (s : ℝ) (hs0 : 0 < s) (hslt : s < γ') : y + s • w ∈ E := by
      rcases (lt_csSup_iff hbdd ⟨min ε₀ α, hminS⟩).mp hslt with ⟨t, htS, hst⟩
      exact htS.2 s hs0 (le_of_lt hst)
    let p : Fin n → ℝ := y + γ' • w
    have hp_notE : p ∉ E := fun hpE ↦ by
      rcases exists_openSegment_in_lineDir_inter_class hE hwE hw0
        ⟨self_mem_lineDir w p, hpE⟩ with ⟨δ₁, hδ₁, δ₂, hδ₂, _, hsub⟩
      let δ := min (γ' / 2) (min (δ₁ / 2) (δ₂ / 2))
      have hδ : 0 < δ := lt_min (half_pos hγ'_pos) (lt_min (half_pos hδ₁) (half_pos hδ₂))
      have hδ_le1 : δ ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_le2 : δ ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hplusS : γ' + δ ∈ S := ⟨by linarith, fun s hs0 hsle ↦ by
        by_cases hlt : s < γ'
        · exact hγ'_Ioo s hs0 hlt
        · rw [show y + s • w = p + (s - γ') • w by dsimp [p]; rw [sub_smul]; abel]
          exact (hsub (mem_openSegment_lineDir (by linarith) (by linarith))).2⟩
      exact not_lt_of_ge (le_csSup hbdd hplusS) (by linarith)
    let mid : Fin n → ℝ := y + (γ' / 2) • w
    have hmid_sub : mid - (γ' / 2) • w = y := by dsimp [mid]; abel
    have hmid_add : mid + (γ' / 2) • w = p := by dsimp [mid, p]; rw [add_assoc, ← add_smul]; ring_nf
    have hsegE : openSegment ℝ (mid - (γ' / 2) • w) (mid + (γ' / 2) • w) ⊆ E := by
      rintro u ⟨a, b, ha, hb, hab, rfl⟩
      rw [hmid_sub, hmid_add, show a • y + b • (y + γ' • w) = y + (b * γ') • w by
        calc
          a • y + b • (y + γ' • w) = (a + b) • y + (b * γ') • w := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          _ = y + (b * γ') • w := by rw [hab, one_smul]]
      exact hγ'_Ioo (b * γ') (mul_pos hb hγ'_pos) (by nlinarith)
    have hbnd := openSegment_boundary_right_adjacent hE hwE (half_pos hγ'_pos) (half_pos hγ'_pos)
      hsegE (hmid_add ▸ hp_notE)
    rw [hmid_add] at hbnd
    have hp_line : p ∈ lineDir w x := by
      dsimp [p]; rw [show y = x - α • w by rw [← hxy]; abel]
      exact mem_lineDir_iff.mpr ⟨γ' - α, by rw [sub_smul]; abel⟩
    rcases exists_canonicalOpenCell_of_mem_lineDir hxI hwI hp_line with ⟨K, hIK, hpK⟩
    have hpcl : p ∈ closure (lineDir w p ∩ E) := by
      simpa [lineDir_neg] using (isPointDirAdjacent_of_mem_of_isClassDirAdjacent
        (isNeighborhoodClass_neighborhoodClass X p) hE hbnd.2.1
        (self_mem_neighborhoodClass X p)).mem_closure_lineDir_inter
    have hlt_GK := cellHeightLt_of_boundary hE (isNeighborhoodClass_neighborhoodClass X p)
      hwE hwI (self_mem_neighborhoodClass X p) hpcl hIK (fun _ ↦ hbnd.1)
    exact Set.disjoint_left.mp
      (hdisj (neighborhoodClass X p) K (isNeighborhoodClass_neighborhoodClass X p) hlt_GK)
      (hmem_seg γ' hγ'_pos (by linarith)) ⟨self_mem_neighborhoodClass X p, hpK⟩

private lemma exists_descent_ray_extremity {n : ℕ} {X E : Set (Fin n → ℝ)}
    {I : Finset (Fin n)} {x w : Fin n → ℝ} {t₀ : ℝ}
    (hE : IsNeighborhoodClass X E) (hxE : x ∈ E) (hxI : x ∈ canonicalOpenCell I)
    (hwE : w ∈ classStrataSubspace X E) (hwI : w ∈ canonicalSubspace I) (hw0 : w ≠ 0)
    (ht₀ : 0 ≤ t₀) (hnot_hit : x - t₀ • w ∉ E ∩ canonicalOpenCell I) :
    ∃ (α ε : ℝ) (F : Set (Fin n → ℝ)) (J : Finset (Fin n)),
      0 < α ∧ 0 < ε ∧ IsNeighborhoodClass X F ∧ I ⊆ J ∧
      openSegment ℝ (x - α • w) (x + ε • w) ⊆ E ∩ canonicalOpenCell I ∧
      x - α • w ∈ F ∩ canonicalOpenCell J ∧
      CellHeightLt (cellHeight X F J) (cellHeight X E I) ∧ IsClassDirAdjacent F E w := by
  have open_in_EI : ∀ u ∈ lineDir w x, u ∈ E ∩ canonicalOpenCell I →
      ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → u + t • w ∈ E ∩ canonicalOpenCell I := by
    intro u hu_line ⟨huE, huI⟩
    rcases exists_openSegment_in_lineDir_inter_class hE hwE hw0 ⟨hu_line, huE⟩ with
      ⟨δ₁, hδ₁, δ₂, hδ₂, _, hsubE⟩
    rcases exists_open_ball_canonicalOpenCell huI with ⟨ε, hε, hballI⟩
    let δ := min (min (δ₁ / 2) (δ₂ / 2)) (ε / (2 * ‖w‖))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
      (div_pos hε (mul_pos zero_lt_two (norm_pos_iff.mpr hw0)))
    have hδ_le1 : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    refine ⟨δ, hδ, fun t ht ↦ ⟨?_, hballI (t • w) ((canonicalSubspace I).smul_mem t hwI) ?_⟩⟩
    · rcases abs_le.mp ht with ⟨_, _⟩
      exact (hsubE (mem_openSegment_lineDir (by linarith) (by linarith))).2
    · rw [norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖w‖ ≤ ε / (2 * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (le_trans ht (min_le_right _ _)) (norm_nonneg _)
        _ = ε / 2 := by field_simp [ne_of_gt (norm_pos_iff.mpr hw0)]
        _ < ε := half_lt_self hε
  rcases open_in_EI x (self_mem_lineDir w x) ⟨hxE, hxI⟩ with ⟨ε₀, hε₀, hx_open⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → x - s • w ∈ E ∩ canonicalOpenCell I}
  have hε₀S : ε₀ ∈ S := ⟨hε₀, fun s hs0 hs ↦ by
    rw [show x - s • w = x + (-s) • w by rw [neg_smul, sub_eq_add_neg]]
    exact hx_open (-s) (by rwa [abs_neg, abs_of_nonneg hs0])⟩
  have hbdd : BddAbove S := ⟨t₀ + 1, fun t ht ↦ by
    by_contra hlt; exact hnot_hit (ht.2 t₀ ht₀ (by linarith))⟩
  let α : ℝ := sSup S
  have hα_pos : 0 < α := lt_of_lt_of_le hε₀ (le_csSup hbdd hε₀S)
  let y : Fin n → ℝ := x - α • w
  have hseg_sub : openSegment ℝ y (x + ε₀ • w) ⊆ E ∩ canonicalOpenCell I := by
    rintro u ⟨a, b, ha, hb, hab, rfl⟩
    rw [show a • y + b • (x + ε₀ • w) = x + (b * ε₀ - a * α) • w by
      dsimp [y]; calc
        a • (x - α • w) + b • (x + ε₀ • w) = (a + b) • x + (b * ε₀ - a * α) • w := by
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        _ = x + (b * ε₀ - a * α) • w := by rw [hab, one_smul]]
    rcases lt_or_ge (b * ε₀ - a * α) 0 with hneg | hnonneg
    · rcases (lt_csSup_iff hbdd ⟨ε₀, hε₀S⟩).mp (show a * α - b * ε₀ < α by nlinarith) with
        ⟨t, htS, hst⟩
      rw [show x + (b * ε₀ - a * α) • w = x - (a * α - b * ε₀) • w by rw [sub_smul, sub_smul]; abel]
      exact htS.2 (a * α - b * ε₀) (by linarith) (le_of_lt hst)
    · exact hx_open (b * ε₀ - a * α) (by rw [abs_of_nonneg hnonneg]; nlinarith)
  have hy_line : y ∈ lineDir w x :=
    mem_lineDir_iff.mpr ⟨-α, by dsimp [y]; rw [neg_smul, sub_eq_add_neg]⟩
  have hy_not : y ∉ E ∩ canonicalOpenCell I := fun hy_in ↦ by
    rcases open_in_EI y hy_line hy_in with ⟨δ, hδ, hy_open⟩
    have hplus : α + δ ∈ S := ⟨by linarith, fun s hs0 hsle ↦ by
      by_cases hlt : s < α
      · rcases (lt_csSup_iff hbdd ⟨ε₀, hε₀S⟩).mp hlt with ⟨t, htS, hst⟩
        exact htS.2 s hs0 (le_of_lt hst)
      · rw [show x - s • w = y + (α - s) • w by dsimp [y]; rw [sub_smul]; abel]
        exact hy_open (α - s) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    exact not_lt_of_ge (le_csSup hbdd hplus) (by linarith)
  rcases exists_canonicalOpenCell_of_mem_lineDir hxI hwI hy_line with ⟨J, hIJ, hyJ⟩
  have hyAdj : IsPointDirAdjacent E w y :=
    isPointDirAdjacent_iff.mpr ⟨α / 2, half_pos hα_pos, fun t ht0 htle ↦ (hseg_sub (by
      rw [show y + t • w = x + (t - α) • w by dsimp [y]; rw [sub_smul]; abel]
      exact mem_openSegment_lineDir (by linarith) (by linarith))).1⟩
  have hlt_FJ := cellHeightLt_of_boundary hE (isNeighborhoodClass_neighborhoodClass X y) hwE hwI
    (self_mem_neighborhoodClass X y) hyAdj.mem_closure_lineDir_inter hIJ
    (fun hEq hFE ↦ hy_not ⟨hFE ▸ self_mem_neighborhoodClass X y, hEq ▸ hyJ⟩)
  exact ⟨α, ε₀, neighborhoodClass X y, J, hα_pos, hε₀, isNeighborhoodClass_neighborhoodClass X y,
    hIJ, hseg_sub, ⟨self_mem_neighborhoodClass X y, hyJ⟩, hlt_FJ,
    isClassDirAdjacent_iff.mpr ⟨y, self_mem_neighborhoodClass X y, hyAdj⟩⟩

/-- Repaired Lemma 6.4 (`\label{le:descente}`): let $X \subseteq \mathbb{R}^n$ be
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable with principal directions $V$, let $E$ be
a $\sim_X$-class and $I \subseteq \{1, \dots, n\}$ satisfy $h(E^{(I)}) = (a, b)$ with $a > 0$
(which implies $b \ge a > 0$), and let $x \in Q'_I$. Then $x \in E \cap Q'_I$ if and only if there
exist $v \in V$ with $v \ne 0$ and $v \in \mathrm{Str}_X(x) \cap Q_I$, points
$y, z \in \mathbb{R}^n$, a $\sim_X$-class $F$, and $J \supseteq I$ such that:
(1) $x \in (y, z)$ and $x - y = \alpha v$ for some $\alpha > 0$,
(2) $(y, z)$ is disjoint from every $G \cap Q'_K$ with $h(G^{(K)}) < h(E^{(I)})$, and
(3) either $y \in F \cap Q'_J$ with $h(F^{(J)}) < h(E^{(I)})$ and $F$ $v$-adjacent to $E$, or
$z \in F \cap Q'_J$ with $h(F^{(J)}) < h(E^{(I)})$ and $F$ $(-v)$-adjacent to $E$. -/
theorem mem_inter_canonicalOpenCell_iff_descent {n : ℕ} {X E : Set (Fin n → ℝ)}
    {V : Finset (Fin n → ℚ)} {I : Finset (Fin n)} {x : Fin n → ℝ}
    (hX : IsLargeDefinable X) (hV : IsPrincipalDirections X V) (hE : IsNeighborhoodClass X E)
    (ha : 0 < (cellHeight X E I).1) (hx : x ∈ canonicalOpenCell I) :
    x ∈ E ∩ canonicalOpenCell I ↔
      ∃ v ∈ V, v ≠ 0 ∧ (fun i ↦ (v i : ℝ)) ∈ strataSubspace X x ⊓ canonicalSubspace I ∧
      ∃ (y z : Fin n → ℝ) (F : Set (Fin n → ℝ)) (J : Finset (Fin n)),
        IsNeighborhoodClass X F ∧ I ⊆ J ∧
        (x ∈ openSegment ℝ y z ∧ ∃ α : ℝ, 0 < α ∧ x - y = α • (fun i ↦ (v i : ℝ))) ∧
        (∀ G K, IsNeighborhoodClass X G →
          CellHeightLt (cellHeight X G K) (cellHeight X E I) →
          Disjoint (openSegment ℝ y z) (G ∩ canonicalOpenCell K)) ∧
        ((y ∈ F ∩ canonicalOpenCell J ∧ CellHeightLt (cellHeight X F J) (cellHeight X E I) ∧
            IsClassDirAdjacent F E (fun i ↦ (v i : ℝ))) ∨
         (z ∈ F ∩ canonicalOpenCell J ∧ CellHeightLt (cellHeight X F J) (cellHeight X E I) ∧
            IsClassDirAdjacent F E (-(fun i ↦ (v i : ℝ))))) := by
  have hcast_ne0 : ∀ {v : Fin n → ℚ}, v ≠ 0 → (fun i ↦ (v i : ℝ)) ≠ 0 := fun {v} hv0 h0 ↦
    hv0 (funext fun i ↦ Rat.cast_eq_zero.mp (congr_fun h0 i))
  constructor
  · rintro ⟨hxE, _⟩
    have hStrEq := (hE.classStrataSubspace_eq hxE).symm
    have hns : IsNonsingularPoint X x := by
      rw [isNonsingularPoint_iff, hStrEq]; intro hbot
      rw [cellHeight, hbot, bot_inf_eq, finrank_bot] at ha; exact Nat.lt_irrefl 0 ha
    rcases isPrincipalDirections_iff.mp hV x hns I with ⟨V', hV'sub, hspan⟩
    have hex_v : ∃ v ∈ V', v ≠ 0 := by
      by_contra hall0; push Not at hall0
      have hbot : Submodule.span ℝ ((fun q i ↦ (q i : ℝ)) '' (V' : Set (Fin n → ℚ))) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨q, hq, rfl⟩
        rw [hall0 q (Finset.mem_coe.mp hq)]; ext i; simp
      rw [hStrEq] at hspan; rw [cellHeight, ← hspan, hbot, finrank_bot] at ha
      exact Nat.lt_irrefl 0 ha
    rcases hex_v with ⟨v, hvV', hv0⟩
    let w : Fin n → ℝ := fun i ↦ (v i : ℝ)
    have hw0 : w ≠ 0 := hcast_ne0 hv0
    have hw_mem : w ∈ strataSubspace X x ⊓ canonicalSubspace I := by
      rw [← hspan]; exact Submodule.subset_span ⟨v, Finset.mem_coe.mpr hvV', rfl⟩
    have hwE : w ∈ classStrataSubspace X E := hStrEq ▸ hw_mem.1
    have hwI : w ∈ canonicalSubspace I := hw_mem.2
    have hex_out : ∃ j ∉ I, w j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw0 (funext fun j ↦
        if hj : j ∈ I then (mem_canonicalSubspace_iff.mp hwI) j hj else hall j hj)
    rcases hex_out with ⟨j₀, hj₀, hwj₀⟩
    let t_hit : ℝ := -x j₀ / w j₀
    have hnot_hit : x + t_hit • w ∉ E ∩ canonicalOpenCell I := fun ⟨_, hI_hit⟩ ↦
      (mem_canonicalOpenCell_iff.mp hI_hit).2 j₀ hj₀ (by simp [t_hit, div_mul_cancel₀ _ hwj₀])
    have hdisj_of_sub : ∀ {y z : Fin n → ℝ}, openSegment ℝ y z ⊆ E ∩ canonicalOpenCell I →
        ∀ G K, IsNeighborhoodClass X G →
          CellHeightLt (cellHeight X G K) (cellHeight X E I) →
          Disjoint (openSegment ℝ y z) (G ∩ canonicalOpenCell K) :=
      fun hsub G K hG hlt ↦ Set.disjoint_left.mpr fun u hu ⟨huG, huK⟩ ↦ by
        rcases hsub hu with ⟨huE, huI⟩
        have hGE := (hG.eq_neighborhoodClass_of_mem huG).trans
          (hE.eq_neighborhoodClass_of_mem huE).symm
        have hKI : K = I := by_contra fun hne ↦
          Set.disjoint_left.mp (pairwise_disjoint_canonicalOpenCell hne) huK huI
        rw [hGE, hKI] at hlt; exact not_cellHeightLt_self _ hlt
    refine ⟨v, hV'sub hvV', hv0, hw_mem, ?_⟩
    rcases le_or_gt t_hit 0 with hle | hgt
    · rcases exists_descent_ray_extremity hE hxE hx hwE hwI hw0 (neg_nonneg.mpr hle)
        (by simpa [neg_smul, sub_neg_eq_add] using hnot_hit) with
        ⟨α, ε, F, J, hα, hε, hF, hIJ, hseg, hyFJ, hlt, hAdj⟩
      exact ⟨x - α • w, x + ε • w, F, J, hF, hIJ,
        ⟨by simpa using mem_openSegment_lineDir (y := x) (v := w) (t := 0) (neg_lt_zero.mpr hα) hε,
         α, hα, by abel⟩, hdisj_of_sub hseg, Or.inl ⟨hyFJ, hlt, hAdj⟩⟩
    · rcases exists_descent_ray_extremity hE hxE hx
        ((classStrataSubspace X E).neg_mem hwE) ((canonicalSubspace I).neg_mem hwI)
        (neg_ne_zero.mpr hw0) (le_of_lt hgt)
        (by simpa [smul_neg, sub_neg_eq_add] using hnot_hit) with
        ⟨β, ε, F, J, hβ, hε, hF, hIJ, hseg, hzFJ, hlt, hAdj⟩
      have hseg' : openSegment ℝ (x - ε • w) (x + β • w) ⊆ E ∩ canonicalOpenCell I := by
        rw [openSegment_symm]; simpa [smul_neg, sub_neg_eq_add, sub_eq_add_neg] using hseg
      exact ⟨x - ε • w, x + β • w, F, J, hF, hIJ,
        ⟨by simpa using mem_openSegment_lineDir (y := x) (v := w) (t := 0) (neg_lt_zero.mpr hε) hβ,
         ε, hε, by abel⟩, hdisj_of_sub hseg',
        Or.inr ⟨by simpa [smul_neg, sub_neg_eq_add] using hzFJ, hlt, hAdj⟩⟩
  · rintro ⟨v, _, hv0, hw_mem, y, z, F, J, hF, _, ⟨hxseg, α, hα, hxy⟩, hdisj, h3⟩
    have hw0 : (fun i ↦ (v i : ℝ)) ≠ 0 := hcast_ne0 hv0
    rcases h3 with ⟨hyFJ, _, hAdj⟩ | ⟨hzFJ, _, hAdj⟩
    · exact descent_sufficiency_ray hX hE hF hx hw_mem.2 hw0 hxseg hα hxy hdisj hyFJ hAdj
    · rcases openSegment_param_of_sub_eq_smul hxseg hα hxy with ⟨β, hβ, hz_eq, _⟩
      exact descent_sufficiency_ray hX hE hF hx ((canonicalSubspace I).neg_mem hw_mem.2)
        (neg_ne_zero.mpr hw0) (openSegment_symm ℝ y z ▸ hxseg) hβ
        (show x - z = β • (-(fun i ↦ (v i : ℝ))) by rw [hz_eq, smul_neg]; abel)
        (fun G K hG hlt ↦ openSegment_symm ℝ y z ▸ hdisj G K hG hlt) hzFJ hAdj

/-! ### Section 6.1.3: Theorem 6.1 (`\label{th:CNS}`) and Sharpness Examples -/

/-- Theorem 6.1 (`\label{th:CNS}`): for any $n \in \mathbb{N}$ and any
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$, $X$
is $\langle \mathbb{R}, +, <, 1 \rangle$-definable if and only if $X$ has finitely many singular
points and every rational section of $X$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem isSmallDefinable_iff_finite_singularPoints_and_ratSections {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) :
    IsSmallDefinable X ↔
      (singularPoints X).Finite ∧ ∀ (i : Fin n) (c : ℚ), IsSmallDefinable (ratSection X i c) := by
  refine ⟨fun hSmall ↦ ⟨hSmall.finite_singularPoints, hSmall.ratSection⟩, ?_⟩
  rintro ⟨hSing, hSec⟩; classical
  rcases hX.exists_isPrincipalDirections with ⟨V, hV⟩
  let 𝒞 : Finset (Set (Fin n → ℝ)) := hX.finite_neighborhoodClasses.toFinset
  have hmem𝒞 {G : Set (Fin n → ℝ)} : G ∈ 𝒞 ↔ IsNeighborhoodClass X G :=
    hX.finite_neighborhoodClasses.mem_toFinset
  have hCellSmall : ∀ m : ℕ, ∀ E : Set (Fin n → ℝ), IsNeighborhoodClass X E →
      ∀ I : Finset (Fin n), (cellHeight X E I).1 + (cellHeight X E I).2 = m →
      IsSmallDefinable (E ∩ canonicalOpenCell I) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro E hE I hm
      by_cases ha0 : (cellHeight X E I).1 = 0
      · have hfin_rat := finite_and_rat_of_strataSubspace_inf_eq_bot hX hSing hSec I
        have hsub : E ∩ canonicalOpenCell I ⊆
            {x | x ∈ canonicalSubspace I ∧ strataSubspace X x ⊓ canonicalSubspace I = ⊥} :=
          fun x ⟨hxE, hxI⟩ ↦ ⟨canonicalOpenCell_subset_canonicalSubspace I hxI,
            (hE.classStrataSubspace_eq hxE).symm ▸ Submodule.finrank_eq_zero.mp ha0⟩
        exact isSmallDefinable_of_finite_rat (hfin_rat.1.subset hsub)
          (fun x hx ↦ hfin_rat.2 x (hsub hx))
      · by_cases hb0 : (cellHeight X E I).2 = 0
        · have hle : I.card ≤ n := by simpa using I.card_le_univ
          rw [Finset.eq_univ_of_card I (by dsimp [cellHeight] at hb0; simp; omega),
            canonicalOpenCell_univ]
          by_cases h0 : (0 : Fin n → ℝ) ∈ E
          · rw [show E ∩ {(0 : Fin n → ℝ)} = {(fun _ ↦ ((0 : ℚ) : ℝ))} by
              ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Rat.cast_zero]
              exact ⟨And.right, fun hx ↦ ⟨hx ▸ h0, hx⟩⟩]
            exact isSmallDefinable_singleton_rat 0
          · rw [show E ∩ {(0 : Fin n → ℝ)} = ∅ by
              ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
                iff_false]; rintro ⟨hxE, rfl⟩; exact h0 hxE]
            exact isSmallDefinable_empty
        · have ha_pos := Nat.pos_of_ne_zero ha0
          let Zset := (𝒞 ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
            fun p ↦ CellHeightLt (cellHeight X p.1 p.2) (cellHeight X E I)
          let Aset (v : Fin n → ℚ) :=
            Zset.filter fun p ↦ IsClassDirAdjacent p.1 E (fun i ↦ (v i : ℝ))
          let Bset (v : Fin n → ℚ) :=
            Zset.filter fun p ↦ IsClassDirAdjacent p.1 E (-(fun i ↦ (v i : ℝ)))
          let V' := V.filter fun v ↦ v ≠ 0 ∧ (fun i ↦ (v i : ℝ)) ∈ canonicalSubspace I
          have hZ_small (p : ↥Zset) : IsSmallDefinable (p.1.1 ∩ canonicalOpenCell p.1.2) := by
            rcases Finset.mem_filter.mp p.2 with ⟨hpP, hlt⟩
            exact ih _ (hm ▸ cellHeightLt_sum_lt hlt) p.1.1
              (hmem𝒞.mp (Finset.mem_product.mp hpP).1) p.1.2 rfl
          let chiFor (v : Fin n → ℚ) : Set (Fin n → ℝ) :=
            {x | ∃ α : ℝ, ∃ β : ℝ, α < 0 ∧ 0 < β ∧
              (∀ γ : ℝ, α < γ ∧ γ < β →
                ∀ p : ↥Zset, x + γ • (fun i ↦ (v i : ℝ)) ∉ p.1.1 ∩ canonicalOpenCell p.1.2) ∧
              ((∃ p : ↥(Aset v), x + α • (fun i ↦ (v i : ℝ)) ∈ p.1.1 ∩ canonicalOpenCell p.1.2) ∨
               (∃ p : ↥(Bset v), x + β • (fun i ↦ (v i : ℝ)) ∈ p.1.1 ∩ canonicalOpenCell p.1.2))}
          have hchi_small (v : Fin n → ℚ) : IsSmallDefinable (chiFor v) :=
            isSmallDefinable_chiDir v
              (fun p : ↥Zset ↦ p.1.1 ∩ canonicalOpenCell p.1.2)
              (fun p : ↥(Aset v) ↦ p.1.1 ∩ canonicalOpenCell p.1.2)
              (fun p : ↥(Bset v) ↦ p.1.1 ∩ canonicalOpenCell p.1.2) hZ_small
              (fun p ↦ hZ_small ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
              (fun p ↦ hZ_small ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
          have hEq : E ∩ canonicalOpenCell I = canonicalOpenCell I ∩ ⋃ v ∈ V', chiFor v := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]; constructor
            · intro hxEI; refine ⟨hxEI.2, ?_⟩
              rcases (mem_inter_canonicalOpenCell_iff_descent hX hV hE ha_pos hxEI.2).mp
                hxEI with ⟨v, hvV, hv0, hw_mem, y, z, F, J, hF, _, ⟨hxseg, α₀, hα₀, hxy⟩, hdisj, h3⟩
              rcases openSegment_param_of_sub_eq_smul hxseg hα₀ hxy with ⟨β₀, hβ₀, hz_eq, hparam⟩
              refine ⟨v, Finset.mem_filter.mpr ⟨hvV, hv0, hw_mem.2⟩,
                -α₀, β₀, neg_neg_of_pos hα₀, hβ₀, ?_, ?_⟩
              · intro γ ⟨hγ1, hγ2⟩ p hp_in
                rcases Finset.mem_filter.mp p.2 with ⟨hpP, hlt⟩
                have hy_eq : x + γ • (fun i ↦ (v i : ℝ)) =
                    y + (γ + α₀) • (fun i ↦ (v i : ℝ)) := by
                  rw [show y = x - α₀ • (fun i ↦ (v i : ℝ)) by rw [← hxy]; abel, add_smul]; abel
                exact Set.disjoint_left.mp
                  (hdisj p.1.1 p.1.2 (hmem𝒞.mp (Finset.mem_product.mp hpP).1) hlt)
                  (hy_eq ▸ hparam (γ + α₀) (by linarith) (by linarith)) hp_in
              · have hy_eq : x + (-α₀) • (fun i ↦ (v i : ℝ)) = y := by
                  rw [neg_smul, ← sub_eq_add_neg, ← hxy]; abel
                rcases h3 with ⟨hyFJ, hlt, hAdj⟩ | ⟨hzFJ, hlt, hAdj⟩
                · exact Or.inl ⟨⟨(F, J), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hmem𝒞.mpr hF, Finset.mem_univ J⟩, hlt⟩, hAdj⟩⟩,
                    hy_eq ▸ hyFJ⟩
                · exact Or.inr ⟨⟨(F, J), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hmem𝒞.mpr hF, Finset.mem_univ J⟩, hlt⟩, hAdj⟩⟩,
                    hz_eq ▸ hzFJ⟩
            · rintro ⟨hxI, v, hvV', α, β, hα, hβ, hnoZ, hAB⟩
              rcases Finset.mem_filter.mp hvV' with ⟨_, hv0, hwI⟩
              let w : Fin n → ℝ := fun i ↦ (v i : ℝ)
              have hw0 : w ≠ 0 := fun h0 ↦ hv0 (funext fun i ↦ Rat.cast_eq_zero.mp (congr_fun h0 i))
              let y : Fin n → ℝ := x + α • w
              let z : Fin n → ℝ := x + β • w
              have hxseg : x ∈ openSegment ℝ y z := by
                have hy' : y = x - (-α) • w := by dsimp [y]; rw [neg_smul, sub_neg_eq_add]
                have hneg : -(-α) < 0 := by linarith
                rw [hy']; simpa using mem_openSegment_lineDir (y := x) (v := w) (t := 0) hneg hβ
              have hdisj : ∀ G K, IsNeighborhoodClass X G →
                  CellHeightLt (cellHeight X G K) (cellHeight X E I) →
                  Disjoint (openSegment ℝ y z) (G ∩ canonicalOpenCell K) := by
                intro G K hG hlt; rw [Set.disjoint_left]; rintro u ⟨a, b, ha, hb, hab, rfl⟩ huGK
                rw [show a • y + b • z = x + (a * α + b * β) • w by
                  dsimp [y, z]; calc
                    a • (x + α • w) + b • (x + β • w) = (a + b) • x + (a * α + b * β) • w := by
                      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
                    _ = x + (a * α + b * β) • w := by rw [hab, one_smul]] at huGK
                exact hnoZ (a * α + b * β) ⟨by nlinarith, by nlinarith⟩
                  ⟨(G, K), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hmem𝒞.mpr hG, Finset.mem_univ K⟩, hlt⟩⟩ huGK
              rcases hAB with ⟨p, hy_p⟩ | ⟨p, hz_p⟩
              · rcases Finset.mem_filter.mp p.2 with ⟨hpZ, hAdj⟩
                exact descent_sufficiency_ray hX hE
                  (hmem𝒞.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpZ).1).1)
                  hxI hwI hw0 hxseg (neg_pos.mpr hα)
                  (show x - y = (-α) • w by dsimp [y]; rw [neg_smul]; abel) hdisj hy_p hAdj
              · rcases Finset.mem_filter.mp p.2 with ⟨hpZ, hAdj⟩
                exact descent_sufficiency_ray hX hE
                  (hmem𝒞.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpZ).1).1)
                  hxI ((canonicalSubspace I).neg_mem hwI)
                  (neg_ne_zero.mpr hw0) (openSegment_symm ℝ y z ▸ hxseg) hβ
                  (show x - z = β • (-w) by dsimp [z]; rw [smul_neg]; abel)
                  (fun G K hG hlt ↦ openSegment_symm ℝ y z ▸ hdisj G K hG hlt) hz_p hAdj
          rw [hEq]
          exact (isSmallDefinable_canonicalOpenCell I).inter
            (isSmallDefinable_biUnion_finset hchi_small V')
  rcases hX.exists_finset_neighborhoodClasses_eq_biUnion with ⟨ℰ, hℰ, hX_eq⟩
  rw [hX_eq]; have : Finite ↥ℰ := ℰ.finite_toSet.to_subtype
  rw [show (⋃ E ∈ ℰ, E) = ⋃ E : ↥ℰ, E.1 by ext x; simp]
  refine isSmallDefinable_iUnion_of_finite fun E ↦ ?_
  rw [show E.1 = ⋃ I : Finset (Fin n), E.1 ∩ canonicalOpenCell I by
    rw [← Set.inter_iUnion, iUnion_canonicalOpenCell, Set.inter_univ]]
  exact isSmallDefinable_iUnion_of_finite fun I ↦ hCellSmall _ E.1 (hℰ E.1 E.2).1 I rfl

/-- Sharpness example 1 for Theorem 6.1 (line 1272): $\mathbb{R} \times \mathbb{Z} \subseteq
\mathbb{R}^2$. -/
def realTimesIntSet : Set (Fin 2 → ℝ) := {x | ∃ z : ℤ, x 1 = (z : ℝ)}

lemma realTimesIntSet_def : realTimesIntSet = {x : Fin 2 → ℝ | ∃ z : ℤ, x 1 = (z : ℝ)} := by rfl

@[simp, grind =]
lemma mem_realTimesIntSet_iff {x : Fin 2 → ℝ} :
    x ∈ realTimesIntSet ↔ ∃ z : ℤ, x 1 = (z : ℝ) := by rfl

/-- `realTimesIntSet` is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable, has no singular
points (so condition (1) of Theorem 6.1 holds), but its rational section at $x_0 = 0$ is not
$\langle \mathbb{R}, +, <, 1 \rangle$-definable (so condition (2) fails and `realTimesIntSet` is
not $\langle \mathbb{R}, +, <, 1 \rangle$-definable). -/
theorem realTimesIntSet_properties :
    IsLargeDefinable realTimesIntSet ∧ singularPoints realTimesIntSet = ∅ ∧
      ¬ IsSmallDefinable (ratSection realTimesIntSet 0 0) ∧
      ¬ IsSmallDefinable realTimesIntSet := by
  have hLarge : IsLargeDefinable realTimesIntSet := by
    convert isLargeDefinable_intRealSet.preimage_comp (fun _ : Fin 1 ↦ (1 : Fin 2)) using 1
    ext x; simp [realTimesIntSet]
  have hSing : singularPoints realTimesIntSet = ∅ := by
    ext x; simp only [mem_singularPoints_iff, Set.mem_empty_iff_false, iff_false,
      not_isSingularPoint_iff, isNonsingularPoint_iff_exists_ne_zero]
    refine ⟨![1, 0], mem_strataSubspace_iff.mpr (isStratumAt_iff.mpr
      ⟨1, zero_lt_one, fun z ⟨_, hzhull⟩ ↦ ?_⟩), fun h ↦ by
      have := congr_fun h 0; norm_num at this⟩
    rcases mem_lineHull_iff.mp hzhull with ⟨y, ⟨hyX, _⟩, α, rfl⟩
    rcases mem_realTimesIntSet_iff.mp hyX with ⟨m, hm⟩
    exact mem_realTimesIntSet_iff.mpr ⟨m, by simp [hm]⟩
  have hNotSec : ¬ IsSmallDefinable (ratSection realTimesIntSet 0 0) := by
    rw [isSmallDefinable_ratSection_iff_ratSlice]
    rw [show ratSlice realTimesIntSet 0 0 = intRealSet by
      ext y; simp [mem_ratSlice_iff, mem_realTimesIntSet_iff, mem_intRealSet_iff]]
    exact not_isSmallDefinable_intRealSet
  exact ⟨hLarge, hSing, hNotSec, fun hS ↦ hNotSec (hS.ratSection 0 0)⟩

/-- Sharpness example 2 for Theorem 6.1 (line 1274): $\{(z, z) \mid z \in \mathbb{Z}\} \subseteq
\mathbb{R}^2$. -/
def diagIntSet : Set (Fin 2 → ℝ) := {x | ∃ z : ℤ, x 0 = (z : ℝ) ∧ x 1 = (z : ℝ)}

lemma diagIntSet_def :
    diagIntSet = {x : Fin 2 → ℝ | ∃ z : ℤ, x 0 = (z : ℝ) ∧ x 1 = (z : ℝ)} := by rfl

@[simp, grind =]
lemma mem_diagIntSet_iff {x : Fin 2 → ℝ} :
    x ∈ diagIntSet ↔ ∃ z : ℤ, x 0 = (z : ℝ) ∧ x 1 = (z : ℝ) := by rfl

/-- `diagIntSet` is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and every rational
section of `diagIntSet` is $\langle \mathbb{R}, +, <, 1 \rangle$-definable (condition (2) holds),
but `diagIntSet` has infinitely many singular points (condition (1) fails, so `diagIntSet` is not
$\langle \mathbb{R}, +, <, 1 \rangle$-definable). -/
theorem diagIntSet_properties :
    IsLargeDefinable diagIntSet ∧ (singularPoints diagIntSet).Infinite ∧
      (∀ (i : Fin 2) (c : ℚ), IsSmallDefinable (ratSection diagIntSet i c)) ∧
      ¬ IsSmallDefinable diagIntSet := by
  have hLarge : IsLargeDefinable diagIntSet := by
    have h1 : IsLargeDefinable ((fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ x 0) ⁻¹' intRealSet) :=
      isLargeDefinable_intRealSet.preimage_comp _
    have h2 : IsSmallDefinable {x : Fin 2 → ℝ | x 0 = x 1} := by
      convert (isSmallDefinable_ratWeakHalfSpace ![1, -1] 0).inter
        (isSmallDefinable_ratWeakHalfSpace ![-1, 1] 0) using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ratWeakHalfSpace_iff,
        evalRatLinear_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ by linarith⟩
    convert h1.inter h2.isLargeDefinable using 1
    ext x; simp only [diagIntSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      mem_intRealSet_iff]
    exact ⟨fun ⟨z, h0, h1⟩ ↦ ⟨⟨z, h0⟩, h0.trans h1.symm⟩,
      fun ⟨⟨z, h0⟩, heq⟩ ↦ ⟨z, h0, heq.symm.trans h0⟩⟩
  have hInf : (singularPoints diagIntSet).Infinite := by
    let f (z : ℤ) : Fin 2 → ℝ := ![(z : ℝ), (z : ℝ)]
    have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ by
      exact_mod_cast (show (z₁ : ℝ) = (z₂ : ℝ) from congr_fun h 0)
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨z, rfl⟩; rw [mem_singularPoints_iff, isSingularPoint_iff, Submodule.eq_bot_iff]
    intro v hv; by_contra hv0
    rcases (mem_strataSubspace_iff.mp hv).mem_iff_add_smul_mem with ⟨r, hr, hα⟩
    let s := min r 1 / (2 * (‖v‖ + 1))
    have hs : 0 < s := div_pos (lt_min hr zero_lt_one) (by positivity)
    have hsv : ‖s • v‖ < min r 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      calc
        s * ‖v‖ < min r 1 / (2 * (‖v‖ + 1)) * (2 * (‖v‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) (by positivity)
        _ = min r 1 := div_mul_cancel₀ _ (by positivity)
    have hmem : f z + s • v ∈ diagIntSet :=
      (hα s (lt_of_lt_of_le hsv (min_le_left _ _))).mp ⟨z, rfl, rfl⟩
    rcases mem_diagIntSet_iff.mp hmem with ⟨z', hz'0, hz'1⟩
    have hv_zero (j : Fin 2) : v j = 0 := by
      have hj_eq : (z : ℝ) + s * v j = (z' : ℝ) := by
        fin_cases j
        · simpa [f] using hz'0
        · simpa [f] using hz'1
      have habs : |(z' : ℝ) - (z : ℝ)| < 1 := by
        rw [show (z' : ℝ) - (z : ℝ) = s * v j by linarith]
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (s • v) j)
          (lt_of_lt_of_le hsv (min_le_right _ _))
      rcases abs_lt.mp habs with ⟨hlo, hhi⟩
      have h1 : (-1 : ℤ) < z' - z := by
        exact_mod_cast (by push_cast; linarith : ((-1 : ℤ) : ℝ) < ((z' - z : ℤ) : ℝ))
      have h2 : z' - z < (1 : ℤ) := by
        exact_mod_cast (by push_cast; linarith : ((z' - z : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
      have hzz : z' = z := by omega
      subst hzz; exact (mul_eq_zero.mp (by linarith : s * v j = 0)).resolve_left (ne_of_gt hs)
    exact hv0 (fin2_ext (hv_zero 0) (hv_zero 1))
  have hSec (i : Fin 2) (c : ℚ) : IsSmallDefinable (ratSection diagIntSet i c) := by
    by_cases hz : ∃ z : ℤ, (c : ℝ) = (z : ℝ)
    · rcases hz with ⟨z, hcz⟩
      rw [show ratSection diagIntSet i c = {(fun _ : Fin 2 ↦ (c : ℝ))} by
        ext x; simp only [mem_ratSection_iff, mem_diagIntSet_iff, Set.mem_singleton_iff, funext_iff]
        refine ⟨fun ⟨⟨z', h0, h1⟩, hxi⟩ ↦ ?_,
          fun hx ↦ ⟨⟨z, by rw [hx 0, hcz], by rw [hx 1, hcz]⟩, hx i⟩⟩
        have hzz : (z' : ℝ) = (c : ℝ) := by
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith
        exact fun j ↦ by rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> linarith]
      exact isSmallDefinable_singleton_rat (fun _ : Fin 2 ↦ c)
    · rw [show ratSection diagIntSet i c = ∅ by
        ext x; simp only [mem_ratSection_iff, mem_diagIntSet_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨z, h0, h1⟩, hxi⟩
        exact hz ⟨z, by rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith⟩]
      exact isSmallDefinable_empty
  exact ⟨hLarge, hInf, hSec, fun hS ↦ hInf hS.finite_singularPoints⟩

end Papers.arxiv_2002_04282
