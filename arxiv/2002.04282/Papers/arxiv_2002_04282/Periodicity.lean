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

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2002_04282.QuantifierElimination
public import Papers.arxiv_2002_04282.Semilinear

/-!
# Periodicity and Ultimate Periodicity in $\mathbb{R}$

Periodicity, right and left ultimate periodicity, minimal ultimate periods, additive period
subgroups of $\mathbb{R}$, rational periodic tilings $p\mathbb{Z} + B$, transfer of ultimate
periodicity along periodic tails, discreteness and rationality of periods of nontrivial rational
tilings, and characterization of integer multiples of a minimal ultimate period for Alexis Bès and
Christian Choffrut, *"Theories of real addition with and without a predicate for integers"*
(`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `IsRealPeriodic`, `IsUltimatelyRightPeriodic`, `IsUltimatelyLeftPeriodic`,
  `HasMinimalUltimateRightPeriod`, `HasMinimalUltimateLeftPeriod`, `periodSubgroup`,
  `ultRightPeriodSubgroup`, `ultLeftPeriodSubgroup`, `addSubgroup_eq_zmultiples_of_isLeast_pos`,
  `exists_isLeast_pos_of_bddBelow_addSubgroup`: periodicity and cyclic period subgroups.
- `ratTiledSet`, `isRealPeriodic_ratTiledSet`, `footnoteOneSet`,
  `hasMinimalUltimateRightPeriod_footnoteOneSet`, `hasMinimalUltimateLeftPeriod_footnoteOneSet`:
  rational tilings $p\mathbb{Z} + B$ and Footnote 1 example $-2\mathbb{N} \cup 3\mathbb{N}$.
- `isUltimatelyRightPeriodic_iff_isRealPeriodic_of_inter_Ici_eq`,
  `isUltimatelyLeftPeriodic_iff_isRealPeriodic_of_inter_Iic_eq`:
  Lemma `\label{le:transfer-period}`.
- `exists_minimal_rat_period_ratTiledSet`: Lemma `\label{le:minimal-period}`.
- `dvd_sub_of_eventually_add_mem_iff`, `exists_eventually_add_mem_iff_of_zmultiples`,
  `dvd_sub_of_eventually_sub_mem_iff`, `exists_eventually_sub_mem_iff_of_zmultiples`: Lemma
  `\label{le:multiples-of-period}` and its left-period counterpart.

## Source correspondence

- Section 7.1 (`\label{sec:no-intermediate-structure}`): periodicity definitions, Proposition
  `\label{pr:special-ultimately-periodic-sets}(1)` converse & Footnote 1, and Lemmas
  `\label{le:transfer-period}`, `\label{le:minimal-period}`, and `\label{le:multiples-of-period}`.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Periodicity, Ultimate Periodicity, and Period Subgroups in $\mathbb{R}$ -/

/-- A subset $A \subseteq \mathbb{R}$ is $p$-periodic if $p \ne 0$ and $\forall x,\ x \in A
\leftrightarrow x + p \in A$. -/
def IsRealPeriodic (A : Set ℝ) (p : ℝ) : Prop := p ≠ 0 ∧ ∀ x : ℝ, x ∈ A ↔ x + p ∈ A

/-- Right ultimate $p$-periodicity: $p \ne 0$ and $\exists m,\ \forall x \ge m,\ x \in A
\leftrightarrow x + p \in A$. -/
def IsUltimatelyRightPeriodic (A : Set ℝ) (p : ℝ) : Prop :=
  p ≠ 0 ∧ ∃ m : ℝ, ∀ x ≥ m, x ∈ A ↔ x + p ∈ A

/-- Left ultimate $p$-periodicity: $p \ne 0$ and $\exists m,\ \forall x \le m,\ x \in A
\leftrightarrow x + p \in A$. -/
def IsUltimatelyLeftPeriodic (A : Set ℝ) (p : ℝ) : Prop :=
  p ≠ 0 ∧ ∃ m : ℝ, ∀ x ≤ m, x ∈ A ↔ x + p ∈ A

/-- Minimal positive ultimate right period $p > 0$ of $A \subseteq \mathbb{R}$. -/
def HasMinimalUltimateRightPeriod (A : Set ℝ) (p : ℝ) : Prop :=
  0 < p ∧ IsUltimatelyRightPeriodic A p ∧ ∀ q : ℝ, 0 < q → IsUltimatelyRightPeriodic A q → p ≤ q

/-- Minimal positive ultimate left period $p > 0$ of $A \subseteq \mathbb{R}$. -/
def HasMinimalUltimateLeftPeriod (A : Set ℝ) (p : ℝ) : Prop :=
  0 < p ∧ IsUltimatelyLeftPeriodic A p ∧ ∀ q : ℝ, 0 < q → IsUltimatelyLeftPeriodic A q → p ≤ q

lemma isRealPeriodic_def (A : Set ℝ) (p : ℝ) :
    IsRealPeriodic A p = (p ≠ 0 ∧ ∀ x : ℝ, x ∈ A ↔ x + p ∈ A) := by rfl

lemma isUltimatelyRightPeriodic_def (A : Set ℝ) (p : ℝ) :
    IsUltimatelyRightPeriodic A p = (p ≠ 0 ∧ ∃ m : ℝ, ∀ x ≥ m, x ∈ A ↔ x + p ∈ A) := by rfl

lemma isUltimatelyLeftPeriodic_def (A : Set ℝ) (p : ℝ) :
    IsUltimatelyLeftPeriodic A p = (p ≠ 0 ∧ ∃ m : ℝ, ∀ x ≤ m, x ∈ A ↔ x + p ∈ A) := by rfl

lemma hasMinimalUltimateRightPeriod_def (A : Set ℝ) (p : ℝ) :
    HasMinimalUltimateRightPeriod A p = (0 < p ∧ IsUltimatelyRightPeriodic A p ∧
      ∀ q : ℝ, 0 < q → IsUltimatelyRightPeriodic A q → p ≤ q) := by rfl

lemma hasMinimalUltimateLeftPeriod_def (A : Set ℝ) (p : ℝ) :
    HasMinimalUltimateLeftPeriod A p = (0 < p ∧ IsUltimatelyLeftPeriodic A p ∧
      ∀ q : ℝ, 0 < q → IsUltimatelyLeftPeriodic A q → p ≤ q) := by rfl

@[grind =] lemma isRealPeriodic_iff {A : Set ℝ} {p : ℝ} :
    IsRealPeriodic A p ↔ p ≠ 0 ∧ ∀ x : ℝ, x ∈ A ↔ x + p ∈ A := by rfl

@[grind =] lemma isUltimatelyRightPeriodic_iff {A : Set ℝ} {p : ℝ} :
    IsUltimatelyRightPeriodic A p ↔ p ≠ 0 ∧ ∃ m : ℝ, ∀ x ≥ m, x ∈ A ↔ x + p ∈ A := by rfl

@[grind =] lemma isUltimatelyLeftPeriodic_iff {A : Set ℝ} {p : ℝ} :
    IsUltimatelyLeftPeriodic A p ↔ p ≠ 0 ∧ ∃ m : ℝ, ∀ x ≤ m, x ∈ A ↔ x + p ∈ A := by rfl

@[grind =] lemma hasMinimalUltimateRightPeriod_iff {A : Set ℝ} {p : ℝ} :
    HasMinimalUltimateRightPeriod A p ↔ 0 < p ∧ IsUltimatelyRightPeriodic A p ∧
      ∀ q : ℝ, 0 < q → IsUltimatelyRightPeriodic A q → p ≤ q := by rfl

@[grind =] lemma hasMinimalUltimateLeftPeriod_iff {A : Set ℝ} {p : ℝ} :
    HasMinimalUltimateLeftPeriod A p ↔ 0 < p ∧ IsUltimatelyLeftPeriodic A p ∧
      ∀ q : ℝ, 0 < q → IsUltimatelyLeftPeriodic A q → p ≤ q := by rfl

lemma isRealPeriodic_empty {p : ℝ} (hp : p ≠ 0) : IsRealPeriodic (∅ : Set ℝ) p :=
  ⟨hp, fun _ ↦ by simp⟩

lemma isUltimatelyRightPeriodic_empty {p : ℝ} (hp : p ≠ 0) :
    IsUltimatelyRightPeriodic (∅ : Set ℝ) p := ⟨hp, 0, fun _ _ ↦ by simp⟩

lemma isUltimatelyLeftPeriodic_empty {p : ℝ} (hp : p ≠ 0) :
    IsUltimatelyLeftPeriodic (∅ : Set ℝ) p := ⟨hp, 0, fun _ _ ↦ by simp⟩

lemma IsRealPeriodic.isUltimatelyRightPeriodic {A : Set ℝ} {p : ℝ} (hp : IsRealPeriodic A p) :
    IsUltimatelyRightPeriodic A p := ⟨hp.1, 0, fun x _ ↦ hp.2 x⟩

lemma IsRealPeriodic.isUltimatelyLeftPeriodic {A : Set ℝ} {p : ℝ} (hp : IsRealPeriodic A p) :
    IsUltimatelyLeftPeriodic A p := ⟨hp.1, 0, fun x _ ↦ hp.2 x⟩

@[simp] lemma isRealPeriodic_compl_iff {A : Set ℝ} {p : ℝ} :
    IsRealPeriodic Aᶜ p ↔ IsRealPeriodic A p :=
  and_congr Iff.rfl (forall_congr' fun _ ↦ not_iff_not)

@[simp] lemma isUltimatelyRightPeriodic_compl_iff {A : Set ℝ} {p : ℝ} :
    IsUltimatelyRightPeriodic Aᶜ p ↔ IsUltimatelyRightPeriodic A p :=
  and_congr Iff.rfl
    (exists_congr fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ not_iff_not)

@[simp] lemma isUltimatelyLeftPeriodic_compl_iff {A : Set ℝ} {p : ℝ} :
    IsUltimatelyLeftPeriodic Aᶜ p ↔ IsUltimatelyLeftPeriodic A p :=
  and_congr Iff.rfl
    (exists_congr fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ not_iff_not)

@[simp] lemma hasMinimalUltimateRightPeriod_compl_iff {A : Set ℝ} {p : ℝ} :
    HasMinimalUltimateRightPeriod Aᶜ p ↔ HasMinimalUltimateRightPeriod A p := by
  simp [hasMinimalUltimateRightPeriod_iff]

@[simp] lemma hasMinimalUltimateLeftPeriod_compl_iff {A : Set ℝ} {p : ℝ} :
    HasMinimalUltimateLeftPeriod Aᶜ p ↔ HasMinimalUltimateLeftPeriod A p := by
  simp [hasMinimalUltimateLeftPeriod_iff]

lemma IsRealPeriodic.neg {A : Set ℝ} {p : ℝ} (hp : IsRealPeriodic A p) : IsRealPeriodic A (-p) :=
  ⟨neg_ne_zero.mpr hp.1, fun x ↦ by
    have h := hp.2 (x - p); rw [sub_add_cancel] at h; exact (sub_eq_add_neg x p ▸ h).symm⟩

private lemma isRealPeriodic_preimage_neg {A : Set ℝ} {p : ℝ} (hp : IsRealPeriodic A p) :
    IsRealPeriodic ((fun x : ℝ ↦ -x) ⁻¹' A) p :=
  ⟨hp.1, fun x ↦ by
    have hx := hp.2 (-x - p)
    rw [show -x - p + p = -x by ring, show -x - p = -(x + p) by ring] at hx; exact hx.symm⟩

lemma isRealPeriodic_preimage_neg_iff {A : Set ℝ} {p : ℝ} :
    IsRealPeriodic ((fun x : ℝ ↦ -x) ⁻¹' A) p ↔ IsRealPeriodic A p :=
  ⟨fun h ↦ by
    have h' := isRealPeriodic_preimage_neg h
    rwa [show (fun x : ℝ ↦ -x) ⁻¹' ((fun x : ℝ ↦ -x) ⁻¹' A) = A by ext; simp] at h',
   isRealPeriodic_preimage_neg⟩

lemma isUltimatelyRightPeriodic_preimage_neg_iff {A : Set ℝ} {p : ℝ} :
    IsUltimatelyRightPeriodic ((fun x : ℝ ↦ -x) ⁻¹' A) p ↔ IsUltimatelyLeftPeriodic A p := by
  refine ⟨fun ⟨hp, m, hm⟩ ↦ ⟨hp, -m - p, fun x hx ↦ ?_⟩,
    fun ⟨hp, m, hm⟩ ↦ ⟨hp, -m - p, fun x hx ↦ ?_⟩⟩
  · have h := hm (-x - p) (by linarith)
    simp only [Set.mem_preimage, show -(-x - p) = x + p by ring,
      show -(-x - p + p) = x by ring] at h
    exact h.symm
  · have h := hm (-x - p) (by linarith)
    rw [show -x - p + p = -x by ring, show -x - p = -(x + p) by ring] at h; exact h.symm

lemma isUltimatelyLeftPeriodic_preimage_neg_iff {A : Set ℝ} {p : ℝ} :
    IsUltimatelyLeftPeriodic ((fun x : ℝ ↦ -x) ⁻¹' A) p ↔ IsUltimatelyRightPeriodic A p := by
  rw [← isUltimatelyRightPeriodic_preimage_neg_iff]
  rw [show (fun x : ℝ ↦ -x) ⁻¹' ((fun x : ℝ ↦ -x) ⁻¹' A) = A by ext; simp]

lemma hasMinimalUltimateRightPeriod_preimage_neg_iff {A : Set ℝ} {p : ℝ} :
    HasMinimalUltimateRightPeriod ((fun x : ℝ ↦ -x) ⁻¹' A) p ↔
      HasMinimalUltimateLeftPeriod A p := by
  simp only [hasMinimalUltimateRightPeriod_iff, hasMinimalUltimateLeftPeriod_iff,
    isUltimatelyRightPeriodic_preimage_neg_iff]

lemma hasMinimalUltimateLeftPeriod_preimage_neg_iff {A : Set ℝ} {p : ℝ} :
    HasMinimalUltimateLeftPeriod ((fun x : ℝ ↦ -x) ⁻¹' A) p ↔
      HasMinimalUltimateRightPeriod A p := by
  simp only [hasMinimalUltimateRightPeriod_iff, hasMinimalUltimateLeftPeriod_iff,
    isUltimatelyLeftPeriodic_preimage_neg_iff]

lemma HasMinimalUltimateRightPeriod.unique {A : Set ℝ} {p₁ p₂ : ℝ}
    (h₁ : HasMinimalUltimateRightPeriod A p₁) (h₂ : HasMinimalUltimateRightPeriod A p₂) :
    p₁ = p₂ := le_antisymm (h₁.2.2 p₂ h₂.1 h₂.2.1) (h₂.2.2 p₁ h₁.1 h₁.2.1)

lemma HasMinimalUltimateLeftPeriod.unique {A : Set ℝ} {p₁ p₂ : ℝ}
    (h₁ : HasMinimalUltimateLeftPeriod A p₁) (h₂ : HasMinimalUltimateLeftPeriod A p₂) :
    p₁ = p₂ := le_antisymm (h₁.2.2 p₂ h₂.1 h₂.2.1) (h₂.2.2 p₁ h₁.1 h₁.2.1)

/-- The additive subgroup of $\mathbb{R}$ consisting of $0$ together with all periods of $A$. -/
def periodSubgroup (A : Set ℝ) : AddSubgroup ℝ where
  carrier := {q : ℝ | q = 0 ∨ IsRealPeriodic A q}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro q₁ q₂ (rfl | h₁) (rfl | h₂)
    · simp
    · simpa using Or.inr h₂
    · simpa using Or.inr h₁
    · exact if hsum : q₁ + q₂ = 0 then Or.inl hsum
        else Or.inr ⟨hsum, fun x ↦ by rw [h₁.2 x, h₂.2 (x + q₁), add_assoc]⟩
  neg_mem' {q} := fun hq ↦ hq.elim (fun h0 ↦ by simp [h0]) (fun h ↦ Or.inr h.neg)

/-- Additive subgroup of $\mathbb{R}$ consisting of $0$ and all right ultimate periods of $A$. -/
def ultRightPeriodSubgroup (A : Set ℝ) : AddSubgroup ℝ where
  carrier := {q : ℝ | q = 0 ∨ IsUltimatelyRightPeriodic A q}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro q₁ q₂ (rfl | h₁) (rfl | h₂)
    · simp
    · simpa using Or.inr h₂
    · simpa using Or.inr h₁
    · rcases h₁ with ⟨_, m₁, hm₁⟩; rcases h₂ with ⟨_, m₂, hm₂⟩
      exact if hsum : q₁ + q₂ = 0 then Or.inl hsum
        else Or.inr ⟨hsum, max m₁ (m₂ - q₁), fun x hx ↦ by
          rw [hm₁ x (le_of_max_le_left hx),
            hm₂ (x + q₁) (by linarith [le_of_max_le_right hx]), add_assoc]⟩
  neg_mem' := by
    rintro q (rfl | ⟨hq, m, hm⟩)
    · simp
    · refine Or.inr ⟨neg_ne_zero.mpr hq, m + q, fun x hx ↦ ?_⟩
      have h := hm (x - q) (by linarith); rw [sub_add_cancel] at h
      exact (sub_eq_add_neg x q ▸ h).symm

/-- Additive subgroup of $\mathbb{R}$ consisting of $0$ and all left ultimate periods of $A$. -/
def ultLeftPeriodSubgroup (A : Set ℝ) : AddSubgroup ℝ :=
  (ultRightPeriodSubgroup ((fun x : ℝ ↦ -x) ⁻¹' A)).copy
    {q : ℝ | q = 0 ∨ IsUltimatelyLeftPeriodic A q}
    (Set.ext fun _ ↦ or_congr_right isUltimatelyRightPeriodic_preimage_neg_iff.symm)

@[simp, grind =] lemma mem_periodSubgroup_iff {A : Set ℝ} {q : ℝ} :
    q ∈ periodSubgroup A ↔ q = 0 ∨ IsRealPeriodic A q := by rfl

@[simp, grind =] lemma mem_ultRightPeriodSubgroup_iff {A : Set ℝ} {q : ℝ} :
    q ∈ ultRightPeriodSubgroup A ↔ q = 0 ∨ IsUltimatelyRightPeriodic A q := by rfl

@[simp, grind =] lemma mem_ultLeftPeriodSubgroup_iff {A : Set ℝ} {q : ℝ} :
    q ∈ ultLeftPeriodSubgroup A ↔ q = 0 ∨ IsUltimatelyLeftPeriodic A q := by rfl

/-- Any additive subgroup $G \le \mathbb{R}$ possessing a least positive element $p_0 > 0$ is the
infinite cyclic subgroup $\mathbb{Z} p_0$. -/
theorem addSubgroup_eq_zmultiples_of_isLeast_pos {G : AddSubgroup ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hmem : p₀ ∈ G) (hmin : ∀ q ∈ G, 0 < q → p₀ ≤ q) :
    G = AddSubgroup.zmultiples p₀ := by
  refine le_antisymm (fun q hq ↦ ?_) fun x hx ↦ ?_
  · let k : ℤ := ⌊q / p₀⌋
    let r : ℝ := q - k • p₀
    have hp₀_ne : p₀ ≠ 0 := ne_of_gt hp₀
    have hmul_le : (k : ℝ) * p₀ ≤ q := by
      simpa [div_mul_cancel₀ q hp₀_ne] using
        mul_le_mul_of_nonneg_right (Int.floor_le (q / p₀)) (le_of_lt hp₀)
    have hlt_mul : q < ((k : ℝ) + 1) * p₀ := by
      simpa [div_mul_cancel₀ q hp₀_ne] using
        mul_lt_mul_of_pos_right (Int.lt_floor_add_one (q / p₀)) hp₀
    have hr_nonneg : 0 ≤ r := by dsimp [r]; rw [zsmul_eq_mul]; linarith
    have hr_lt : r < p₀ := by dsimp [r]; rw [zsmul_eq_mul]; linarith
    have hr_zero : r = 0 := by
      by_contra hr_ne
      linarith [hmin r (G.sub_mem hq (G.zsmul_mem hmem k))
        (lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne))]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by dsimp [r] at hr_zero; linarith⟩
  · rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩
    exact G.zsmul_mem hmem k

/-- If an additive subgroup $G \le \mathbb{R}$ contains a positive element and its positive
elements are bounded below by $\delta > 0$, then $\inf \{q \in G \mid q > 0\}$ generates $G$. -/
theorem exists_isLeast_pos_of_bddBelow_addSubgroup {G : AddSubgroup ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hpos : ∃ q ∈ G, 0 < q) (hlb : ∀ q ∈ G, 0 < q → δ ≤ q) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ∈ G ∧ (∀ q ∈ G, 0 < q → p₀ ≤ q) ∧ G = AddSubgroup.zmultiples p₀ := by
  let S : Set ℝ := {q : ℝ | q ∈ G ∧ 0 < q}
  rcases hpos with ⟨q_ex, hq_exG, hq_ex_pos⟩
  have hSne : S.Nonempty := ⟨q_ex, hq_exG, hq_ex_pos⟩
  have hSbdd : BddBelow S := ⟨δ, fun q hq ↦ hlb q hq.1 hq.2⟩
  let p₀ : ℝ := sInf S
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le hδ (le_csInf hSne fun q hq ↦ hlb q hq.1 hq.2)
  have hp₀_min : ∀ q ∈ G, 0 < q → p₀ ≤ q := fun q hqG hq_pos ↦ csInf_le hSbdd ⟨hqG, hq_pos⟩
  have hp₀_mem : p₀ ∈ G := by
    by_contra hp₀_not
    rcases exists_lt_of_csInf_lt hSne (by change p₀ < p₀ + p₀ / 2; linarith) with
      ⟨q₁, hq₁S, hq₁_ub⟩
    have hne1 : sInf S ≠ q₁ := fun heq ↦ hp₀_not (by convert hq₁S.1)
    rcases exists_lt_of_csInf_lt hSne (lt_of_le_of_ne (csInf_le hSbdd hq₁S) hne1) with
      ⟨q₂, hq₂S, hq₂_lt⟩
    linarith [csInf_le hSbdd hq₂S,
      csInf_le hSbdd ⟨G.sub_mem hq₁S.1 hq₂S.1, sub_pos.mpr hq₂_lt⟩]
  exact ⟨p₀, hp₀_pos, hp₀_mem, hp₀_min,
    addSubgroup_eq_zmultiples_of_isLeast_pos hp₀_pos hp₀_mem hp₀_min⟩

theorem ultRightPeriodSubgroup_eq_zmultiples {A : Set ℝ} {p : ℝ}
    (hp : HasMinimalUltimateRightPeriod A p) :
    ultRightPeriodSubgroup A = AddSubgroup.zmultiples p :=
  addSubgroup_eq_zmultiples_of_isLeast_pos hp.1 (Or.inr hp.2.1) fun q hq hq_pos ↦
    hq.elim (fun h0 ↦ (lt_irrefl 0 (h0 ▸ hq_pos)).elim) (hp.2.2 q hq_pos)

theorem ultLeftPeriodSubgroup_eq_zmultiples {A : Set ℝ} {p : ℝ}
    (hp : HasMinimalUltimateLeftPeriod A p) :
    ultLeftPeriodSubgroup A = AddSubgroup.zmultiples p :=
  addSubgroup_eq_zmultiples_of_isLeast_pos hp.1 (Or.inr hp.2.1) fun q hq hq_pos ↦
    hq.elim (fun h0 ↦ (lt_irrefl 0 (h0 ▸ hq_pos)).elim) (hp.2.2 q hq_pos)

/-! ### Rational Periodic Tilings and Footnote 1 Example -/

/-- The periodic tiling $p\mathbb{Z} + B = \{p z + b \mid z \in \mathbb{Z}, b \in B\}$. -/
def ratTiledSet (p : ℚ) (B : Set ℝ) : Set ℝ :=
  {x : ℝ | ∃ z : ℤ, ∃ b ∈ B, x = (p : ℝ) * (z : ℝ) + b}

lemma ratTiledSet_def (p : ℚ) (B : Set ℝ) :
    ratTiledSet p B = {x : ℝ | ∃ z : ℤ, ∃ b ∈ B, x = (p : ℝ) * (z : ℝ) + b} := by rfl

@[grind =] lemma mem_ratTiledSet_iff {p : ℚ} {B : Set ℝ} {x : ℝ} :
    x ∈ ratTiledSet p B ↔ ∃ z : ℤ, ∃ b ∈ B, x = (p : ℝ) * (z : ℝ) + b := by rfl

/-- Converse of Proposition 7.3(1) (`\label{pr:special-ultimately-periodic-sets}`): for any
nonzero $p \in \mathbb{Q}$ and $B \subseteq \mathbb{R}$, $p\mathbb{Z} + B$ is $p$-periodic. -/
theorem isRealPeriodic_ratTiledSet {p : ℚ} (hp : p ≠ 0) (B : Set ℝ) :
    IsRealPeriodic (ratTiledSet p B) (p : ℝ) :=
  ⟨Rat.cast_ne_zero.mpr hp, fun _ ↦
    ⟨fun ⟨z, b, hb, hx⟩ ↦ ⟨z + 1, b, hb, by rw [hx]; push_cast; ring⟩,
     fun ⟨z, b, hb, hx⟩ ↦ ⟨z - 1, b, hb, by push_cast; linarith⟩⟩⟩

lemma ratTiledSet_inter_Ico_eq {p : ℚ} (hp : 0 < p) {B : Set ℝ} (hB : B ⊆ Set.Ico 0 (p : ℝ)) :
    ratTiledSet p B ∩ Set.Ico 0 (p : ℝ) = B := by
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  ext x; simp only [Set.mem_inter_iff, mem_ratTiledSet_iff, Set.mem_Ico]
  refine ⟨?_, fun hx ↦ ⟨⟨0, x, hx, by simp⟩, hB hx⟩⟩
  rintro ⟨⟨z, b, hb, rfl⟩, hx0, hxp⟩
  rcases hB hb with ⟨hb0, hbp⟩
  have hz_gt : (-1 : ℤ) < z := by
    by_contra hle; push Not at hle; nlinarith [show (z : ℝ) ≤ -1 by exact_mod_cast hle]
  have hz_lt : z < (1 : ℤ) := by
    by_contra hge; push Not at hge; nlinarith [show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast hge]
  simpa [show z = 0 by omega] using hb

/-- Subset $-2\mathbb{N} \cup 3\mathbb{N} \subseteq \mathbb{R}$ from Footnote 1 (line 1685). -/
def footnoteOneSet : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = -2 * (n : ℝ)} ∪ {x : ℝ | ∃ n : ℕ, x = 3 * (n : ℝ)}

lemma footnoteOneSet_def : footnoteOneSet =
    {x : ℝ | ∃ n : ℕ, x = -2 * (n : ℝ)} ∪ {x : ℝ | ∃ n : ℕ, x = 3 * (n : ℝ)} := by rfl

private lemma hasMinimalUltimateRightPeriod_of_nonneg_iff_natMul {E : Set ℝ} {c : ℝ}
    (hc : 0 < c) (heq : ∀ x ≥ 0, x ∈ E ↔ ∃ n : ℕ, x = c * (n : ℝ)) :
    HasMinimalUltimateRightPeriod E c := by
  refine ⟨hc, ⟨ne_of_gt hc, 0, fun x hx ↦ ?_⟩, fun q hq_pos ⟨_, m, hm⟩ ↦ ?_⟩
  · rw [heq x hx, heq (x + c) (by linarith)]
    refine ⟨fun ⟨n, h⟩ ↦ ⟨n + 1, by rw [h]; push_cast; ring⟩, ?_⟩
    rintro ⟨_ | k, hk⟩
    · simp at hk; linarith
    · exact ⟨k, by push_cast at hk; linarith⟩
  · by_contra hlt; push Not at hlt
    rcases exists_nat_gt (m / c) with ⟨N, hN⟩
    have hmN : m ≤ c * (N : ℝ) := le_of_lt (by linarith [(div_lt_iff₀ hc).mp hN])
    have hx0 : 0 ≤ c * (N : ℝ) := mul_nonneg (le_of_lt hc) (Nat.cast_nonneg N)
    rcases (heq _ (by linarith)).mp
      ((hm (c * (N : ℝ)) hmN).mp ((heq _ hx0).mpr ⟨N, rfl⟩)) with ⟨k, hk⟩
    have hgt : N < k := by
      exact_mod_cast lt_of_mul_lt_mul_left (by linarith : c * (N : ℝ) < c * (k : ℝ)) (le_of_lt hc)
    have hlt' : k < N + 1 := by
      have h1 : c * (k : ℝ) < c * ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast lt_of_mul_lt_mul_left h1 (le_of_lt hc)
    omega

/-- Footnote 1 (Section 7.1, line 1685): $-2\mathbb{N} \cup 3\mathbb{N}$ has minimal ultimate
right period $3$. -/
theorem hasMinimalUltimateRightPeriod_footnoteOneSet :
    HasMinimalUltimateRightPeriod footnoteOneSet 3 := by
  refine hasMinimalUltimateRightPeriod_of_nonneg_iff_natMul (by norm_num) fun x hx ↦ ?_
  simp only [footnoteOneSet, Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨?_, Or.inr⟩
  rintro (⟨n, rfl⟩ | h)
  · have hn : n = 0 := by
      exact_mod_cast le_antisymm (by linarith : (n : ℝ) ≤ 0) (Nat.cast_nonneg n)
    exact ⟨0, by simp [hn]⟩
  · exact h

/-- Footnote 1 (Section 7.1, line 1685): $-2\mathbb{N} \cup 3\mathbb{N}$ has minimal ultimate left
period $2$. -/
theorem hasMinimalUltimateLeftPeriod_footnoteOneSet :
    HasMinimalUltimateLeftPeriod footnoteOneSet 2 := by
  rw [← hasMinimalUltimateRightPeriod_preimage_neg_iff]
  refine hasMinimalUltimateRightPeriod_of_nonneg_iff_natMul (by norm_num) fun x hx ↦ ?_
  simp only [Set.mem_preimage, footnoteOneSet, Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨n, h⟩ ↦ Or.inl ⟨n, by rw [h]; ring⟩⟩
  rintro (⟨n, hn⟩ | ⟨n, hn⟩)
  · exact ⟨n, by linarith⟩
  · have hn0 : n = 0 := by
      exact_mod_cast le_antisymm (by linarith : (n : ℝ) ≤ 0) (Nat.cast_nonneg n)
    exact ⟨0, by simp [hn0] at hn ⊢; linarith⟩

/-! ### Lemma 7.4: Transfer of Ultimate Periodicity along Periodic Tails -/

private lemma isRealPeriodic_add_nsmul_mem_iff {A₁ : Set ℝ} {p₁ : ℝ}
    (hp₁ : IsRealPeriodic A₁ p₁) (x : ℝ) (n : ℕ) :
    x ∈ A₁ ↔ x + (n : ℝ) * p₁ ∈ A₁ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, show x + ((n + 1 : ℕ) : ℝ) * p₁ = (x + (n : ℝ) * p₁) + p₁ by push_cast; ring]
    exact hp₁.2 (x + (n : ℝ) * p₁)

/-- Lemma 7.4 (`\label{le:transfer-period}`, right case): if $A_1 \subseteq \mathbb{R}$ is
periodic and $A \cap [m_1, \infty) = A_1 \cap [m_1, \infty)$, then $q$ is an ultimate right period
of $A$ if and only if $q$ is a period of $A_1$. -/
theorem isUltimatelyRightPeriodic_iff_isRealPeriodic_of_inter_Ici_eq {A A₁ : Set ℝ}
    {p₀ m₁ : ℝ} (hp₀ : IsRealPeriodic A₁ p₀) (heq : A ∩ Set.Ici m₁ = A₁ ∩ Set.Ici m₁)
    (q : ℝ) : IsUltimatelyRightPeriodic A q ↔ IsRealPeriodic A₁ q := by
  have hmem_eq : ∀ y ≥ m₁, y ∈ A ↔ y ∈ A₁ := fun y hy ↦ by
    simpa [Set.mem_inter_iff, Set.mem_Ici, hy] using Set.ext_iff.mp heq y
  refine ⟨fun ⟨hq_ne, m, hm⟩ ↦ ⟨hq_ne, fun x ↦ ?_⟩, fun ⟨hq_ne, hq⟩ ↦ ?_⟩
  · let p₁ : ℝ := |p₀|
    have hp₁_pos : 0 < p₁ := abs_pos.mpr hp₀.1
    have hp₁_per : IsRealPeriodic A₁ p₁ := by
      rcases lt_or_gt_of_ne hp₀.1 with hneg | hpos
      · simpa [p₁, abs_of_neg hneg] using hp₀.neg
      · simpa [p₁, abs_of_pos hpos] using hp₀
    let M : ℝ := max m (max m₁ (m₁ - q))
    rcases exists_nat_gt ((M - x) / p₁) with ⟨n, hn⟩
    let y : ℝ := x + (n : ℝ) * p₁
    have hx_shift : M ≤ y := by linarith [(div_lt_iff₀ hp₁_pos).mp hn]
    have hy_m₁ : y ≥ m₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx_shift
    have hyq_m₁ : y + q ≥ m₁ := by
      linarith [le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx_shift]
    have hy_iff : y ∈ A₁ ↔ y + q ∈ A₁ := by
      rw [← hmem_eq y hy_m₁, hm y (le_trans (le_max_left _ _) hx_shift), hmem_eq (y + q) hyq_m₁]
    have hxq_yq : x + q ∈ A₁ ↔ y + q ∈ A₁ := by
      simpa [y, add_right_comm] using isRealPeriodic_add_nsmul_mem_iff hp₁_per (x + q) n
    exact (isRealPeriodic_add_nsmul_mem_iff hp₁_per x n).trans (hy_iff.trans hxq_yq.symm)
  · refine ⟨hq_ne, max m₁ (m₁ - q), fun y hy ↦ ?_⟩
    rw [hmem_eq y (le_of_max_le_left hy), hq y,
      ← hmem_eq (y + q) (by linarith [le_of_max_le_right hy])]

/-- Lemma 7.4 (`\label{le:transfer-period}`, left case): if $A_2 \subseteq \mathbb{R}$ is periodic
and $A \cap (-\infty, m_2] = A_2 \cap (-\infty, m_2]$, then $q$ is an ultimate left period of $A$
if and only if $q$ is a period of $A_2$. -/
theorem isUltimatelyLeftPeriodic_iff_isRealPeriodic_of_inter_Iic_eq {A A₂ : Set ℝ}
    {p₀ m₂ : ℝ} (hp₀ : IsRealPeriodic A₂ p₀) (heq : A ∩ Set.Iic m₂ = A₂ ∩ Set.Iic m₂)
    (q : ℝ) : IsUltimatelyLeftPeriodic A q ↔ IsRealPeriodic A₂ q := by
  let f : ℝ → ℝ := fun x ↦ -x
  have hpre : (f ⁻¹' A) ∩ Set.Ici (-m₂) = (f ⁻¹' A₂) ∩ Set.Ici (-m₂) := by
    ext x; have h := Set.ext_iff.mp heq (-x)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, f] at h ⊢
    exact ⟨fun ⟨hxA, hxm⟩ ↦ ⟨(h.mp ⟨hxA, by linarith⟩).1, hxm⟩,
      fun ⟨hxA₂, hxm⟩ ↦ ⟨(h.mpr ⟨hxA₂, by linarith⟩).1, hxm⟩⟩
  rw [← isUltimatelyRightPeriodic_preimage_neg_iff, ← isRealPeriodic_preimage_neg_iff (A := A₂)]
  exact isUltimatelyRightPeriodic_iff_isRealPeriodic_of_inter_Ici_eq
    (isRealPeriodic_preimage_neg_iff.mpr hp₀) hpre q

/-! ### Lemma 7.5: Discreteness and Rationality of Periods of Nontrivial Rational Tilings -/

private def LocallyConstRight (S : Set ℝ) (x₀ : ℝ) : Prop :=
  ∃ δ > 0, Set.Ioo x₀ (x₀ + δ) ⊆ S ∨ Set.Ioo x₀ (x₀ + δ) ⊆ Sᶜ

private lemma LocallyConstRight.compl {S : Set ℝ} {x₀ : ℝ} (h : LocallyConstRight S x₀) :
    LocallyConstRight Sᶜ x₀ :=
  let ⟨δ, hδ, hc⟩ := h; ⟨δ, hδ, hc.elim (fun h1 ↦ Or.inr (by simpa using h1)) Or.inl⟩

private lemma LocallyConstRight.union {S₁ S₂ : Set ℝ} {x₀ : ℝ}
    (h₁ : LocallyConstRight S₁ x₀) (h₂ : LocallyConstRight S₂ x₀) :
    LocallyConstRight (S₁ ∪ S₂) x₀ := by
  rcases h₁ with ⟨δ₁, hδ₁, hc₁⟩; rcases h₂ with ⟨δ₂, hδ₂, hc₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  have hs₁ : Set.Ioo x₀ (x₀ + min δ₁ δ₂) ⊆ Set.Ioo x₀ (x₀ + δ₁) :=
    fun y ⟨hy1, hy2⟩ ↦ ⟨hy1, by linarith [min_le_left δ₁ δ₂]⟩
  have hs₂ : Set.Ioo x₀ (x₀ + min δ₁ δ₂) ⊆ Set.Ioo x₀ (x₀ + δ₂) :=
    fun y ⟨hy1, hy2⟩ ↦ ⟨hy1, by linarith [min_le_right δ₁ δ₂]⟩
  rcases hc₁ with hS₁ | hS₁c
  · exact Or.inl (hs₁.trans (hS₁.trans Set.subset_union_left))
  · exact hc₂.elim (fun hS₂ ↦ Or.inl (hs₂.trans (hS₂.trans Set.subset_union_right)))
      fun hS₂c ↦ Or.inr fun y hy ↦ Set.compl_union _ _ ▸ ⟨hS₁c (hs₁ hy), hS₂c (hs₂ hy)⟩

private lemma LocallyConstRight.inter {S₁ S₂ : Set ℝ} {x₀ : ℝ}
    (h₁ : LocallyConstRight S₁ x₀) (h₂ : LocallyConstRight S₂ x₀) :
    LocallyConstRight (S₁ ∩ S₂) x₀ := by
  have h := (h₁.compl.union h₂.compl).compl; rwa [← Set.compl_inter, compl_compl] at h

private lemma locallyConstRight_Iio (c x₀ : ℝ) : LocallyConstRight (Set.Iio c) x₀ :=
  (lt_or_ge x₀ c).elim
    (fun h ↦ ⟨c - x₀, sub_pos.mpr h, Or.inl fun _ ⟨_, hy2⟩ ↦ Set.mem_Iio.mpr (by linarith)⟩)
    (fun h ↦ ⟨1, zero_lt_one, Or.inr fun _ ⟨hy1, _⟩ hyc ↦ by linarith [Set.mem_Iio.mp hyc]⟩)

private lemma locallyConstRight_Ioi (c x₀ : ℝ) : LocallyConstRight (Set.Ioi c) x₀ :=
  (lt_or_ge x₀ c).elim
    (fun h ↦ ⟨c - x₀, sub_pos.mpr h,
      Or.inr fun _ ⟨_, hy2⟩ hyc ↦ by linarith [Set.mem_Ioi.mp hyc]⟩)
    (fun h ↦ ⟨1, zero_lt_one, Or.inl fun _ ⟨hy1, _⟩ ↦ Set.mem_Ioi.mpr (lt_of_le_of_lt h hy1)⟩)

private lemma locallyConstRight_of_isRatInterval {I : Set ℝ} (hI : IsRatInterval I) (x₀ : ℝ) :
    LocallyConstRight I x₀ := by
  have hIic (b : ℝ) : LocallyConstRight (Set.Iic b) x₀ :=
    Set.compl_Ioi (a := b) ▸ (locallyConstRight_Ioi b x₀).compl
  have hIci (a : ℝ) : LocallyConstRight (Set.Ici a) x₀ :=
    Set.compl_Iio (a := a) ▸ (locallyConstRight_Iio a x₀).compl
  rw [isRatInterval_def] at hI
  rcases hI with rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, rfl | rfl | rfl | rfl⟩
  · exact ⟨1, zero_lt_one, Or.inl (Set.subset_univ _)⟩
  · exact locallyConstRight_Iio b x₀
  · exact hIic b
  · exact locallyConstRight_Ioi a x₀
  · exact hIci a
  · exact (locallyConstRight_Ioi a x₀).inter (locallyConstRight_Iio b x₀)
  · exact (hIci a).inter (locallyConstRight_Iio b x₀)
  · exact (locallyConstRight_Ioi a x₀).inter (hIic b)
  · exact (hIci a).inter (hIic b)

private lemma locallyConstRight_of_isFiniteUnionRatIntervals {B : Set ℝ}
    (hB : IsFiniteUnionRatIntervals B) (x₀ : ℝ) : LocallyConstRight B x₀ := by
  classical
  rw [isFiniteUnionRatIntervals_def] at hB; rcases hB with ⟨k, I, hI, rfl⟩
  have hfin (s : Finset (Fin k)) : LocallyConstRight (⋃ j ∈ s, I j) x₀ := by
    induction s using Finset.induction with
    | empty => exact ⟨1, zero_lt_one, Or.inr (by simp)⟩
    | insert j s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (locallyConstRight_of_isRatInterval (hI j) x₀).union ih
  simpa using hfin Finset.univ

private lemma mod_pos_mem_Ico {p : ℝ} (hp : 0 < p) (y : ℝ) :
    y - p * (⌊y / p⌋ : ℝ) ∈ Set.Ico 0 p := by
  have hle := mul_le_mul_of_nonneg_left (Int.floor_le (y / p)) (le_of_lt hp)
  have hlt := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / p)) hp
  rw [mul_div_cancel₀ y (ne_of_gt hp)] at hle hlt
  exact ⟨by linarith, by linarith⟩

private lemma ratTiledSet_sub_mul_int_mem_iff {p : ℚ} (hp : p ≠ 0) (B : Set ℝ) (y : ℝ) (z : ℤ) :
    y ∈ ratTiledSet p B ↔ y - (p : ℝ) * (z : ℝ) ∈ ratTiledSet p B := by
  have hmul : (p : ℝ) * (z : ℝ) = z • (p : ℝ) := by rw [zsmul_eq_mul, mul_comm]
  have hz : (p : ℝ) * (z : ℝ) ∈ periodSubgroup (ratTiledSet p B) :=
    hmul ▸ (periodSubgroup (ratTiledSet p B)).zsmul_mem
      (Or.inr (isRealPeriodic_ratTiledSet hp B)) z
  rcases hz with h0 | hz_per
  · simp [h0]
  · have h := hz_per.2 (y - (p : ℝ) * (z : ℝ)); rw [sub_add_cancel] at h; exact h.symm

private lemma locallyConstRight_ratTiledSet {p : ℚ} (hp : 0 < p) {B : Set ℝ}
    (hB_sub : B ⊆ Set.Ico 0 (p : ℝ)) (hB_int : IsFiniteUnionRatIntervals B) (x₀ : ℝ) :
    LocallyConstRight (ratTiledSet p B) x₀ := by
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let z₀ : ℤ := ⌊x₀ / (p : ℝ)⌋
  let r₀ : ℝ := x₀ - (p : ℝ) * (z₀ : ℝ)
  rcases mod_pos_mem_Ico hp_real x₀ with ⟨hr₀_0, hr₀_p⟩
  rcases locallyConstRight_of_isFiniteUnionRatIntervals hB_int r₀ with ⟨δ', hδ', hc⟩
  let δ : ℝ := min δ' ((p : ℝ) - r₀)
  refine ⟨δ, lt_min hδ' (sub_pos.mpr hr₀_p), ?_⟩
  have hmem (y : ℝ) (hy : y ∈ Set.Ioo x₀ (x₀ + δ)) :
      (y ∈ ratTiledSet p B ↔ y - (p : ℝ) * (z₀ : ℝ) ∈ B) ∧
        y - (p : ℝ) * (z₀ : ℝ) ∈ Set.Ioo r₀ (r₀ + δ') := by
    have htIco : y - (p : ℝ) * (z₀ : ℝ) ∈ Set.Ico 0 (p : ℝ) :=
      ⟨by linarith [hy.1], by linarith [hy.2, min_le_right δ' ((p : ℝ) - r₀)]⟩
    have htB : y - (p : ℝ) * (z₀ : ℝ) ∈ ratTiledSet p B ↔ y - (p : ℝ) * (z₀ : ℝ) ∈ B := by
      have h := Set.ext_iff.mp (ratTiledSet_inter_Ico_eq hp hB_sub) (y - (p : ℝ) * (z₀ : ℝ))
      simpa [Set.mem_inter_iff, htIco] using h
    exact ⟨(ratTiledSet_sub_mul_int_mem_iff (ne_of_gt hp) B y z₀).trans htB,
      by dsimp [r₀]; linarith [hy.1],
      by dsimp [r₀]; linarith [hy.2, min_le_left δ' ((p : ℝ) - r₀)]⟩
  exact hc.elim (fun hB1 ↦ Or.inl fun y hy ↦ (hmem y hy).1.mpr (hB1 (hmem y hy).2))
    fun hB2 ↦ Or.inr fun y hy hyA ↦ hB2 (hmem y hy).2 ((hmem y hy).1.mp hyA)

private lemma exists_pos_lower_bound_period_ratTiledSet {p : ℚ} (hp : 0 < p) {B : Set ℝ}
    (hB_sub : B ⊆ Set.Ico 0 (p : ℝ)) (hB_int : IsFiniteUnionRatIntervals B)
    (hB_ne : B.Nonempty) (hB_ne_Ico : B ≠ Set.Ico 0 (p : ℝ)) :
    ∃ δ > 0, ∀ q : ℝ, 0 < q → IsRealPeriodic (ratTiledSet p B) q → δ ≤ q := by
  let A : Set ℝ := ratTiledSet p B
  have hp_per : IsRealPeriodic A (p : ℝ) := isRealPeriodic_ratTiledSet (ne_of_gt hp) B
  rcases hB_ne with ⟨a, haB⟩
  have haA : a ∈ A := ⟨0, a, haB, by simp⟩
  have hdiff_ne : (Set.Ico 0 (p : ℝ) \ B).Nonempty := by
    by_contra hemp; apply hB_ne_Ico
    exact Set.Subset.antisymm hB_sub fun y hy ↦ by by_contra hyB; exact hemp ⟨y, hy, hyB⟩
  rcases hdiff_ne with ⟨b₀, hb₀Ico, hb₀_notB⟩
  have hb₀_notA : b₀ ∉ A := fun hb₀A ↦
    hb₀_notB (ratTiledSet_inter_Ico_eq hp hB_sub ▸ ⟨hb₀A, hb₀Ico⟩)
  let T : Set ℝ := {y : ℝ | y ∈ Aᶜ ∧ a ≤ y}
  have hT_ne : T.Nonempty := ⟨b₀ + (p : ℝ),
    fun hbA ↦ hb₀_notA ((hp_per.2 b₀).mpr hbA), by linarith [(hB_sub haB).2, hb₀Ico.1]⟩
  have hT_bdd : BddBelow T := ⟨a, fun y hy ↦ hy.2⟩
  let xstar : ℝ := sInf T
  have ha_le : a ≤ xstar := le_csInf hT_ne fun y hy ↦ hy.2
  rcases locallyConstRight_ratTiledSet hp hB_sub hB_int xstar with ⟨δ₀, hδ₀, hright⟩
  by_cases hxA : xstar ∈ A
  · have hright_compl : Set.Ioo xstar (xstar + δ₀) ⊆ Aᶜ := hright.resolve_left fun hsubA ↦ by
      rcases exists_lt_of_csInf_lt hT_ne (by change xstar < xstar + δ₀; linarith) with
        ⟨y, hyT, hy_lt⟩
      have hne_xy : sInf T ≠ y := fun heq ↦ hyT.1 (by convert hxA; exact heq.symm)
      exact hyT.1 (hsubA ⟨lt_of_le_of_ne (csInf_le hT_bdd hyT) hne_xy, hy_lt⟩)
    refine ⟨δ₀, hδ₀, fun q hq_pos hq_per ↦ ?_⟩
    by_contra hlt; exact hright_compl ⟨by linarith, by linarith⟩ ((hq_per.2 xstar).mp hxA)
  · rcases hright with hsubA | hsubAc
    · refine ⟨δ₀, hδ₀, fun q hq_pos hq_per ↦ ?_⟩
      by_contra hlt; exact hxA ((hq_per.2 xstar).mpr (hsubA ⟨by linarith, by linarith⟩))
    · have ha_lt : a < xstar := lt_of_le_of_ne ha_le (fun heq ↦ hxA (heq ▸ haA))
      refine ⟨min δ₀ (xstar - a), lt_min hδ₀ (sub_pos.mpr ha_lt), fun q hq_pos hq_per ↦ ?_⟩
      by_contra hlt; push Not at hlt
      have hq_δ₀ : q < δ₀ := lt_of_lt_of_le hlt (min_le_left _ _)
      have hq_xa : q < xstar - a := lt_of_lt_of_le hlt (min_le_right _ _)
      let y : ℝ := xstar - q / 2
      have hyA : y ∈ A := by
        by_contra hy_notA
        have hle : xstar ≤ y := csInf_le hT_bdd ⟨hy_notA, by dsimp [y]; linarith⟩
        dsimp [y] at hle; linarith
      exact hsubAc ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩ ((hq_per.2 y).mp hyA)

private lemma isRealPeriodic_ratTiledSet_iff_on_Ico {p : ℚ} (hp : 0 < p) {B : Set ℝ}
    (hB_sub : B ⊆ Set.Ico 0 (p : ℝ)) {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ (p : ℝ)) :
    IsRealPeriodic (ratTiledSet p B) u ↔
      ∀ x : ℝ, (0 ≤ x ∧ x < (p : ℝ)) →
        (x ∈ B ↔ ((x + u < (p : ℝ) ∧ x + u ∈ B) ∨
          (¬(x + u < (p : ℝ)) ∧ x + u - (p : ℝ) ∈ B))) := by
  let A : Set ℝ := ratTiledSet p B
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_per : IsRealPeriodic A (p : ℝ) := isRealPeriodic_ratTiledSet (ne_of_gt hp) B
  have hmem_Ico (y : ℝ) (hy0 : 0 ≤ y) (hyp : y < (p : ℝ)) : y ∈ A ↔ y ∈ B := by
    simpa [Set.mem_inter_iff, Set.mem_Ico, hy0, hyp] using
      Set.ext_iff.mp (ratTiledSet_inter_Ico_eq hp hB_sub) y
  have hrhs_iff (x : ℝ) (hx0 : 0 ≤ x) (hxp : x < (p : ℝ)) :
      (((x + u < (p : ℝ) ∧ x + u ∈ B) ∨ (¬(x + u < (p : ℝ)) ∧ x + u - (p : ℝ) ∈ B)) ↔
        x + u ∈ A) := by
    by_cases hlt : x + u < (p : ℝ)
    · simp only [hlt, true_and, not_true_eq_false, false_and, or_false]
      exact (hmem_Ico (x + u) (by linarith) hlt).symm
    · simp only [hlt, false_and, not_false_eq_true, true_and, false_or]
      rw [← hmem_Ico (x + u - (p : ℝ)) (by linarith) (by linarith)]
      have hper := hp_per.2 (x + u - (p : ℝ)); rwa [sub_add_cancel] at hper
  refine ⟨fun hu_per x ⟨hx0, hxp⟩ ↦ ?_, fun hall ↦ ⟨ne_of_gt hu_pos, fun y ↦ ?_⟩⟩
  · rw [hrhs_iff x hx0 hxp, ← hmem_Ico x hx0 hxp]; exact hu_per.2 x
  · let z : ℤ := ⌊y / (p : ℝ)⌋
    let x : ℝ := y - (p : ℝ) * (z : ℝ)
    rcases mod_pos_mem_Ico hp_real y with ⟨hx0, hxp⟩
    have hyux : y + u ∈ A ↔ x + u ∈ A := by
      simpa [x, add_sub_right_comm] using
        ratTiledSet_sub_mul_int_mem_iff (ne_of_gt hp) B (y + u) z
    rw [ratTiledSet_sub_mul_int_mem_iff (ne_of_gt hp) B y z, hyux, hmem_Ico x hx0 hxp,
      ← hrhs_iff x hx0 hxp]
    exact hall x ⟨hx0, hxp⟩

private lemma snoc_fin1_zero (u : Fin 1 → ℝ) (x : ℝ) : (Fin.snoc u x : Fin 2 → ℝ) 0 = u 0 :=
  @Fin.snoc_castSucc 1 (fun _ ↦ ℝ) x u 0

private lemma snoc_fin1_one (u : Fin 1 → ℝ) (x : ℝ) : (Fin.snoc u x : Fin 2 → ℝ) 1 = x :=
  @Fin.snoc_last 1 (fun _ ↦ ℝ) x u

private lemma isSmallDefinable_linearLt2 (a₀ a₁ c : ℚ) :
    IsSmallDefinable {w : Fin 2 → ℝ | (a₀ : ℝ) * w 0 + (a₁ : ℝ) * w 1 < (c : ℝ)} := by
  convert isSmallDefinable_ratStrictHalfSpace ![a₀, a₁] c using 1
  ext w; simp [evalRatLinear_def, Fin.sum_univ_two]

private lemma isSmallDefinable_affineMem2 {B : Set ℝ}
    (hB' : IsSmallDefinable {v : Fin 1 → ℝ | v 0 ∈ B}) (a₀ a₁ c : ℚ) :
    IsSmallDefinable {w : Fin 2 → ℝ | (a₀ : ℝ) * w 0 + (a₁ : ℝ) * w 1 + (c : ℝ) ∈ B} := by
  convert hB'.preimage_ratAffine (fun _ ↦ ![a₀, a₁]) (fun _ ↦ c) using 1
  ext w; simp [evalRatLinear_def, Fin.sum_univ_two]

private lemma isSmallDefinable_posBoundedPeriods {p : ℚ} (hp : 0 < p) {B : Set ℝ}
    (hB_sub : B ⊆ Set.Ico 0 (p : ℝ)) (hB_int : IsFiniteUnionRatIntervals B) :
    IsSmallDefinable
      {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 ≤ (p : ℝ) ∧ IsRealPeriodic (ratTiledSet p B) (u 0)} := by
  have hB' : IsSmallDefinable {v : Fin 1 → ℝ | v 0 ∈ B} :=
    isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mpr (by simpa using hB_int)
  have hB_x : IsSmallDefinable {w : Fin 2 → ℝ | w 1 ∈ B} := by
    simpa using isSmallDefinable_affineMem2 hB' 0 1 0
  have h_xu_lt_p : IsSmallDefinable {w : Fin 2 → ℝ | w 1 + w 0 < (p : ℝ)} := by
    simpa [add_comm] using isSmallDefinable_linearLt2 1 1 p
  let R_rhs : Set (Fin 2 → ℝ) :=
    ({w | w 1 + w 0 < (p : ℝ)} ∩ {w | w 1 + w 0 ∈ B}) ∪
      ({w | w 1 + w 0 < (p : ℝ)}ᶜ ∩ {w | w 1 + w 0 - (p : ℝ) ∈ B})
  have hR_rhs : IsSmallDefinable R_rhs :=
    (h_xu_lt_p.inter (by simpa [add_comm] using isSmallDefinable_affineMem2 hB' 1 1 0)).union
      (h_xu_lt_p.compl.inter
        (by simpa [sub_eq_add_neg, add_comm] using isSmallDefinable_affineMem2 hB' 1 1 (-p)))
  have h_x_nonneg : IsSmallDefinable {w : Fin 2 → ℝ | 0 ≤ w 1} := by
    convert (isSmallDefinable_linearLt2 0 1 0).compl using 1; ext w; simp
  let R_iff : Set (Fin 2 → ℝ) := ({w | w 1 ∈ B}ᶜ ∪ R_rhs) ∩ (R_rhsᶜ ∪ {w | w 1 ∈ B})
  let Y : Set (Fin 2 → ℝ) := ({w | 0 ≤ w 1} ∩ {w | w 1 < (p : ℝ)})ᶜ ∪ R_iff
  have hY : IsSmallDefinable Y :=
    (h_x_nonneg.inter (by simpa using isSmallDefinable_linearLt2 0 1 p)).compl.union
      ((hB_x.compl.union hR_rhs).inter (hR_rhs.compl.union hB_x))
  have h_u_pos : IsSmallDefinable {u : Fin 1 → ℝ | 0 < u 0} := by
    convert isSmallDefinable_ratStrictHalfSpace (fun _ ↦ (-1 : ℚ)) 0 using 1
    ext u; simp [evalRatLinear_def]
  have h_u_le_p : IsSmallDefinable {u : Fin 1 → ℝ | u 0 ≤ (p : ℝ)} := by
    convert isSmallDefinable_ratWeakHalfSpace (fun _ ↦ (1 : ℚ)) p using 1
    ext u; simp [evalRatLinear_def]
  convert (h_u_pos.inter h_u_le_p).inter hY.compl.projLast.compl using 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists,
    Classical.not_not]
  refine ⟨fun ⟨hu_pos, hu_le, hu_per⟩ ↦ ⟨⟨hu_pos, hu_le⟩, fun x ↦ ?_⟩,
    fun ⟨⟨hu_pos, hu_le⟩, hall⟩ ↦ ⟨hu_pos, hu_le, ?_⟩⟩
  · have hiff := (isRealPeriodic_ratTiledSet_iff_on_Ico hp hB_sub hu_pos hu_le).mp hu_per x
    simp only [Y, R_iff, R_rhs, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, snoc_fin1_zero, snoc_fin1_one]
    by_cases hx : 0 ≤ x ∧ x < (p : ℝ)
    · have h := hiff hx; exact Or.inr ⟨by tauto, by tauto⟩
    · exact Or.inl hx
  · refine (isRealPeriodic_ratTiledSet_iff_on_Ico hp hB_sub hu_pos hu_le).mpr fun x hx ↦ ?_
    have h := hall x
    simp only [Y, R_iff, R_rhs, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, snoc_fin1_zero, snoc_fin1_one] at h
    rcases h with hnot | ⟨h1, h2⟩
    · exact (hnot hx).elim
    · tauto

/-- Lemma 7.5 (`\label{le:minimal-period}`): for $p \in \mathbb{Q}$ with $p > 0$ and a finite
union of rational-endpoint intervals $B \subseteq [0, p)$ with $\emptyset \subsetneq B \subsetneq
[0, p)$, the periods of $A = p\mathbb{Z} + B$ (`ratTiledSet p B`) form an infinite cyclic subgroup
of $\mathbb{R}$ generated by a minimal positive rational period $q_0 \in \mathbb{Q}$. -/
theorem exists_minimal_rat_period_ratTiledSet {p : ℚ} (hp : 0 < p) {B : Set ℝ}
    (hB_sub : B ⊆ Set.Ico 0 (p : ℝ)) (hB_int : IsFiniteUnionRatIntervals B)
    (hB_ne : B.Nonempty) (hB_ne_Ico : B ≠ Set.Ico 0 (p : ℝ)) :
    ∃ q₀ : ℚ, 0 < q₀ ∧ IsRealPeriodic (ratTiledSet p B) (q₀ : ℝ) ∧
      (∀ q : ℝ, 0 < q → IsRealPeriodic (ratTiledSet p B) q → (q₀ : ℝ) ≤ q) ∧
      periodSubgroup (ratTiledSet p B) = AddSubgroup.zmultiples (q₀ : ℝ) ∧
      ∀ q : ℝ, IsRealPeriodic (ratTiledSet p B) q → ∃ r : ℚ, q = (r : ℝ) := by
  let A : Set ℝ := ratTiledSet p B
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_per : IsRealPeriodic A (p : ℝ) := isRealPeriodic_ratTiledSet (ne_of_gt hp) B
  rcases exists_pos_lower_bound_period_ratTiledSet hp hB_sub hB_int hB_ne hB_ne_Ico with
    ⟨δ, hδ, hlb⟩
  rcases exists_isLeast_pos_of_bddBelow_addSubgroup (G := periodSubgroup A) hδ
      ⟨(p : ℝ), Or.inr hp_per, hp_real⟩
      (fun q hq hq_pos ↦ hq.elim (fun h0 ↦ (lt_irrefl 0 (h0 ▸ hq_pos)).elim) (hlb q hq_pos)) with
    ⟨p₀, hp₀_pos, hp₀_memG, hp₀_minG, hG_eq⟩
  have hp₀_per : IsRealPeriodic A p₀ := hp₀_memG.resolve_left (ne_of_gt hp₀_pos)
  have hp₀_le_p : p₀ ≤ (p : ℝ) := hp₀_minG (p : ℝ) (Or.inr hp_per) hp_real
  let S₁ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 ≤ (p : ℝ) ∧ IsRealPeriodic A (u 0)}
  have hS₁ : IsSmallDefinable S₁ := isSmallDefinable_posBoundedPeriods hp hB_sub hB_int
  have hlt_vu : IsSmallDefinable {w : Fin 2 → ℝ | w 1 < w 0} := by
    convert isSmallDefinable_linearLt2 (-1) 1 0 using 1; ext w; simp [neg_add_lt_iff_lt_add]
  let S_notMin : Set (Fin 1 → ℝ) :=
    {u | ∃ v : ℝ, Fin.snoc u v ∈ {w : Fin 2 → ℝ | (fun _ : Fin 1 ↦ w 1) ∈ S₁} ∩
      {w : Fin 2 → ℝ | w 1 < w 0}}
  have hS_min : IsSmallDefinable (S₁ \ S_notMin) :=
    hS₁.sdiff ((hS₁.preimage_comp (fun _ : Fin 1 ↦ (1 : Fin 2))).inter hlt_vu).projLast
  have hp₀_in_min : (fun _ : Fin 1 ↦ p₀) ∈ S₁ \ S_notMin := by
    refine ⟨⟨hp₀_pos, hp₀_le_p, hp₀_per⟩, fun ⟨v, hvS₁, hv_lt⟩ ↦ ?_⟩
    change (fun _ : Fin 1 ↦ (Fin.snoc (fun _ ↦ p₀) v : Fin 2 → ℝ) 1) ∈ S₁ at hvS₁
    change (Fin.snoc (fun _ ↦ p₀) v : Fin 2 → ℝ) 1 <
      (Fin.snoc (fun _ ↦ p₀) v : Fin 2 → ℝ) 0 at hv_lt
    rw [snoc_fin1_zero, snoc_fin1_one] at hv_lt; rw [snoc_fin1_one] at hvS₁
    linarith [hp₀_minG v (Or.inr hvS₁.2.2) hvS₁.1]
  rcases hS_min.exists_rat_mem ⟨fun _ ↦ p₀, hp₀_in_min⟩ with ⟨q_vec, hq_vec⟩
  let q₀ : ℚ := q_vec 0
  have hp₀_eq_q₀ : p₀ = (q₀ : ℝ) := by
    apply le_antisymm (hp₀_minG (q₀ : ℝ) (Or.inr hq_vec.1.2.2) hq_vec.1.1)
    by_contra hlt; push Not at hlt; apply hq_vec.2
    refine ⟨p₀, ?_, ?_⟩
    · change (fun _ : Fin 1 ↦ (Fin.snoc (fun i ↦ (q_vec i : ℝ)) p₀ : Fin 2 → ℝ) 1) ∈ S₁
      rw [snoc_fin1_one]; exact ⟨hp₀_pos, hp₀_le_p, hp₀_per⟩
    · change (Fin.snoc (fun i ↦ (q_vec i : ℝ)) p₀ : Fin 2 → ℝ) 1 <
        (Fin.snoc (fun i ↦ (q_vec i : ℝ)) p₀ : Fin 2 → ℝ) 0
      rw [snoc_fin1_zero, snoc_fin1_one]; exact hlt
  subst hp₀_eq_q₀
  refine ⟨q₀, by exact_mod_cast hp₀_pos, hp₀_per,
    fun q hq_pos hq_per ↦ hp₀_minG q (Or.inr hq_per) hq_pos, hG_eq, fun q hq_per ↦ ?_⟩
  have hqG : q ∈ periodSubgroup A := Or.inr hq_per
  rw [hG_eq, AddSubgroup.mem_zmultiples_iff] at hqG; rcases hqG with ⟨k, rfl⟩
  exact ⟨k * q₀, by rw [zsmul_eq_mul]; push_cast; rfl⟩

/-! ### Lemma 7.7: First-Order Characterization of Multiples of a Minimal Ultimate Period -/

/-- Lemma 7.7(1) (`\label{le:multiples-of-period}`, right case): if $A \subseteq \mathbb{R}$ has
minimal ultimate right period $p > 0$ and $\forall u \ge 0,\ (x + u \in A \leftrightarrow
y + u \in A)$, then $x - y \in \mathbb{Z} p$. -/
theorem dvd_sub_of_eventually_add_mem_iff {A : Set ℝ} {p : ℝ}
    (hp : HasMinimalUltimateRightPeriod A p) {x y : ℝ}
    (hxy : ∀ u : ℝ, 0 ≤ u → (x + u ∈ A ↔ y + u ∈ A)) :
    ∃ k : ℤ, x - y = k • p := by
  have hmem : x - y ∈ ultRightPeriodSubgroup A :=
    if h0 : x - y = 0 then Or.inl h0
    else Or.inr ⟨h0, y, fun v hv ↦ by
      have h := hxy (v - y) (sub_nonneg.mpr hv)
      rw [show x + (v - y) = v + (x - y) by ring, show y + (v - y) = v by ring] at h
      exact h.symm⟩
  rw [ultRightPeriodSubgroup_eq_zmultiples hp, AddSubgroup.mem_zmultiples_iff] at hmem
  exact hmem.imp fun _ hk ↦ hk.symm

/-- Lemma 7.7(2) (`\label{le:multiples-of-period}`, right case): if $A \subseteq \mathbb{R}$ has
minimal ultimate right period $p > 0$, then for every $k \in \mathbb{Z}$ there exist
$x, y \in \mathbb{R}$ with $\forall u \ge 0,\ (x + u \in A \leftrightarrow y + u \in A)$ and
$x - y = k \cdot p$. -/
theorem exists_eventually_add_mem_iff_of_zmultiples {A : Set ℝ} {p : ℝ}
    (hp : HasMinimalUltimateRightPeriod A p) (k : ℤ) :
    ∃ x y : ℝ, (∀ u : ℝ, 0 ≤ u → (x + u ∈ A ↔ y + u ∈ A)) ∧ x - y = k • p := by
  rcases (ultRightPeriodSubgroup A).zsmul_mem (Or.inr hp.2.1) k with h0 | ⟨_, m, hm⟩
  · exact ⟨0, 0, fun _ _ ↦ Iff.rfl, by simp [h0]⟩
  · refine ⟨m + k • p, m, fun u hu ↦ ?_, by ring⟩
    have h := hm (m + u) (by linarith)
    rw [show m + u + k • p = m + k • p + u by ring] at h; exact h.symm

/-- Symmetric left-period counterpart of Lemma 7.7(1) (`\label{le:multiples-of-period}`). -/
theorem dvd_sub_of_eventually_sub_mem_iff {A : Set ℝ} {p : ℝ}
    (hp : HasMinimalUltimateLeftPeriod A p) {x y : ℝ}
    (hxy : ∀ u : ℝ, 0 ≤ u → (x - u ∈ A ↔ y - u ∈ A)) :
    ∃ k : ℤ, x - y = k • p := by
  have hp' := hasMinimalUltimateRightPeriod_preimage_neg_iff.mpr hp
  have hxy' : ∀ u : ℝ, 0 ≤ u →
      ((-y) + u ∈ (fun t : ℝ ↦ -t) ⁻¹' A ↔ (-x) + u ∈ (fun t : ℝ ↦ -t) ⁻¹' A) := fun u hu ↦ by
    simp only [Set.mem_preimage, show -(-y + u) = y - u by ring, show -(-x + u) = x - u by ring]
    exact (hxy u hu).symm
  exact (dvd_sub_of_eventually_add_mem_iff hp' hxy').imp fun _ hk ↦ by linarith

/-- Symmetric left-period counterpart of Lemma 7.7(2) (`\label{le:multiples-of-period}`). -/
theorem exists_eventually_sub_mem_iff_of_zmultiples {A : Set ℝ} {p : ℝ}
    (hp : HasMinimalUltimateLeftPeriod A p) (k : ℤ) :
    ∃ x y : ℝ, (∀ u : ℝ, 0 ≤ u → (x - u ∈ A ↔ y - u ∈ A)) ∧ x - y = k • p := by
  rcases exists_eventually_add_mem_iff_of_zmultiples
      (hasMinimalUltimateRightPeriod_preimage_neg_iff.mpr hp) k with ⟨x', y', hiff, hdiff⟩
  refine ⟨-y', -x', fun u hu ↦ ?_, by linarith⟩
  have h := hiff u hu
  simp only [Set.mem_preimage, show -(x' + u) = -x' - u by ring,
    show -(y' + u) = -y' - u by ring] at h
  exact h.symm

end Papers.arxiv_2002_04282
