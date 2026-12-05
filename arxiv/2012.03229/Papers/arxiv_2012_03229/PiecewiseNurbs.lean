module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.DtaExtraction

/-!
# Multi-Segment Domains, Piecewise NURBS Bases, and Explicit Extraction Matrices

Formalizes the multi-segment setup of Section 2.2 (`eq:phi`, `eq:mdbC1Extraction`) of
`arXiv:2012.03229` on top of `Papers.arxiv-2012.03229.DtaExtraction`:

1. **Cumulative counts & domain maps**: `cumDim`, `totalDim`, `eta`, `etaTotal`, `mdbDim`,
   `globalCol`, `segLeft`, `segRight`, `segPhi`, `composedEnd`, `composedDomain`.
2. **Piecewise NURBS basis & extraction matrices**: `piecewiseBasis`, `segAlpha`, `segBeta`,
   `segBetaPer`, `extractInterior`, `extractMat`, `extractMatPer`, together with index-ordering,
   partition-of-unity, nonnegativity, and linear independence properties of `piecewiseBasis`.

## Source correspondence (`arXiv:2012.03229v2`)

* Section 2.2 (`conics_2d.tex:78-218`): `cumDim`, `eta`, `segPhi`,
  `composedDomain`, `piecewiseBasis`, `segAlpha`, `segBeta`, `segBetaPer`, `extractInterior`,
  `extractMat`, `extractMatPer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-- Cumulative local NURBS dimension `n̄_k = ∑_{l < k} n_l` (`conics_2d.tex:137`). -/
def cumDim {m : ℕ} (seg : Fin m → NurbsSegment) (k : ℕ) : ℕ :=
  ∑ l : Fin m, if (l : ℕ) < k then (seg l).dim else 0

theorem cumDim_def {m : ℕ} (seg : Fin m → NurbsSegment) (k : ℕ) :
    cumDim seg k = ∑ l : Fin m, if (l : ℕ) < k then (seg l).dim else 0 := by rfl

/-- Total local NURBS dimension `n̄_m` (`conics_2d.tex:137`). -/
def totalDim {m : ℕ} (seg : Fin m → NurbsSegment) : ℕ :=
  cumDim seg m

theorem totalDim_def {m : ℕ} (seg : Fin m → NurbsSegment) :
    totalDim seg = cumDim seg m := by rfl

/-- Cumulative smooth interior counter `η_k = ∑_{l < k} (n_l - 2)` (`conics_2d.tex:167`). -/
def eta {m : ℕ} (seg : Fin m → NurbsSegment) (k : ℕ) : ℕ :=
  ∑ l : Fin m, if (l : ℕ) < k then (seg l).dim - 2 else 0

theorem eta_def {m : ℕ} (seg : Fin m → NurbsSegment) (k : ℕ) :
    eta seg k = ∑ l : Fin m, if (l : ℕ) < k then (seg l).dim - 2 else 0 := by rfl

/-- Total periodic dimension `n^{per} = η_m` (`conics_2d.tex:218`). -/
def etaTotal {m : ℕ} (seg : Fin m → NurbsSegment) : ℕ :=
  eta seg m

theorem etaTotal_def {m : ℕ} (seg : Fin m → NurbsSegment) :
    etaTotal seg = eta seg m := by rfl

/-- Non-periodic multi-degree spline dimension `n = η_m + 2` (`conics_2d.tex:218`). -/
def mdbDim {m : ℕ} (seg : Fin m → NurbsSegment) : ℕ :=
  etaTotal seg + 2

theorem mdbDim_def {m : ℕ} (seg : Fin m → NurbsSegment) :
    mdbDim seg = etaTotal seg + 2 := by rfl

@[simp]
theorem cumDim_zero {m : ℕ} (seg : Fin m → NurbsSegment) : cumDim seg 0 = 0 := by
  simp [cumDim_def]

@[simp]
theorem eta_zero {m : ℕ} (seg : Fin m → NurbsSegment) : eta seg 0 = 0 := by
  simp [eta_def]

theorem cumDim_succ {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) :
    cumDim seg (i.1 + 1) = cumDim seg i.1 + (seg i).dim := by
  simp only [cumDim_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left (Nat.lt_succ_self _), add_comm]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl _), zero_add]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : l.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
  simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]

theorem eta_succ {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) :
    eta seg (i.1 + 1) = eta seg i.1 + ((seg i).dim - 2) := by
  simp only [eta_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left (Nat.lt_succ_self _), add_comm]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl _), zero_add]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : l.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
  simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]

theorem cumDim_monotone {m : ℕ} (seg : Fin m → NurbsSegment) : Monotone (cumDim seg) := by
  intro a b hab
  rw [cumDim_def, cumDim_def]
  exact Finset.sum_le_sum fun l _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

theorem eta_monotone {m : ℕ} (seg : Fin m → NurbsSegment) : Monotone (eta seg) := by
  intro a b hab
  rw [eta_def, eta_def]
  exact Finset.sum_le_sum fun l _ ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

theorem cumDim_le_totalDim {m : ℕ} (seg : Fin m → NurbsSegment) (k : ℕ) :
    cumDim seg k ≤ totalDim seg := by
  rw [totalDim_def, cumDim_def, cumDim_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

theorem eta_le_etaTotal {m : ℕ} (seg : Fin m → NurbsSegment) (k : ℕ) :
    eta seg k ≤ etaTotal seg := by
  rw [etaTotal_def, eta_def, eta_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

theorem cumDim_m_eq_sum {m : ℕ} (seg : Fin m → NurbsSegment) :
    totalDim seg = ∑ l : Fin m, (seg l).dim := by
  simp [totalDim_def, cumDim_def]

theorem etaTotal_eq_sum {m : ℕ} (seg : Fin m → NurbsSegment) :
    etaTotal seg = ∑ l : Fin m, ((seg l).dim - 2) := by
  simp [etaTotal_def, eta_def]

theorem two_le_totalDim {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : 2 ≤ totalDim seg := by
  rw [cumDim_m_eq_sum]
  have h1 : (seg ⟨0, hm⟩).dim ≤ ∑ l : Fin m, (seg l).dim :=
    Finset.single_le_sum (f := fun l ↦ (seg l).dim) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m))
  have h2 := (hseg ⟨0, hm⟩).three_le_dim
  omega

theorem etaTotal_add_two_mul {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1) :
    etaTotal seg + 2 * m = totalDim seg := by
  rw [etaTotal_eq_sum, cumDim_m_eq_sum]
  calc
    (∑ l : Fin m, ((seg l).dim - 2)) + 2 * m
        = ∑ l : Fin m, (((seg l).dim - 2) + 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
    _ = ∑ l : Fin m, (seg l).dim := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have := (hseg l).three_le_dim; omega

/-- Global column index `cumDim seg i + j` inside `Fin (totalDim seg)`. -/
def globalCol {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) (j : Fin (seg i).dim) :
    Fin (totalDim seg) :=
  ⟨cumDim seg i.1 + j.1, by
    have h1 := cumDim_le_totalDim seg (i.1 + 1)
    rw [cumDim_succ] at h1
    omega⟩

@[simp]
theorem globalCol_val {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) (j : Fin (seg i).dim) :
    (globalCol seg i j : ℕ) = cumDim seg i.1 + j.1 := by rfl

theorem globalCol_inj {m : ℕ} (seg : Fin m → NurbsSegment) {i₁ i₂ : Fin m}
    {j₁ : Fin (seg i₁).dim} {j₂ : Fin (seg i₂).dim}
    (h : globalCol seg i₁ j₁ = globalCol seg i₂ j₂) :
    i₁ = i₂ ∧ (j₁ : ℕ) = (j₂ : ℕ) := by
  have hv : cumDim seg i₁.1 + j₁.1 = cumDim seg i₂.1 + j₂.1 := by
    simpa only [globalCol_val] using congrArg Fin.val h
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have hle : cumDim seg (i₁.1 + 1) ≤ cumDim seg i₂.1 := cumDim_monotone seg hlt
    rw [cumDim_succ] at hle; omega
  · have hi : i₁ = i₂ := Fin.ext heq
    subst hi; exact ⟨rfl, by omega⟩
  · have hle : cumDim seg (i₂.1 + 1) ≤ cumDim seg i₁.1 := cumDim_monotone seg hgt
    rw [cumDim_succ] at hle; omega

theorem exists_globalCol_eq {m : ℕ} (seg : Fin m → NurbsSegment) (K : Fin (totalDim seg)) :
    ∃ i : Fin m, ∃ j : Fin (seg i).dim, globalCol seg i j = K := by
  have hK : K.1 < cumDim seg m := by simpa only [totalDim_def] using K.2
  have hpos : ∃ i : Fin m, cumDim seg i.1 ≤ K.1 ∧ K.1 < cumDim seg (i.1 + 1) := by
    suffices ∀ k ≤ m, K.1 < cumDim seg k →
        ∃ i : Fin m, cumDim seg i.1 ≤ K.1 ∧ K.1 < cumDim seg (i.1 + 1) from
      this m le_rfl hK
    intro k hk hck
    induction k with
    | zero => simp at hck
    | succ k ih =>
      by_cases hlt : K.1 < cumDim seg k
      · exact ih (Nat.le_of_lt hk) hlt
      · exact ⟨⟨k, hk⟩, le_of_not_gt hlt, hck⟩
  obtain ⟨i, hi_lo, hi_hi⟩ := hpos
  rw [cumDim_succ] at hi_hi
  refine ⟨i, ⟨K.1 - cumDim seg i.1, by omega⟩, Fin.ext (by simp; omega)⟩

theorem sum_globalCol {α : Type*} [AddCommMonoid α] {m : ℕ} (seg : Fin m → NurbsSegment)
    (f : Fin (totalDim seg) → α) :
    ∑ K : Fin (totalDim seg), f K = ∑ i : Fin m, ∑ j : Fin (seg i).dim, f (globalCol seg i j) := by
  symm
  rw [← Fintype.sum_sigma']
  refine Finset.sum_nbij (fun p : (Σ i : Fin m, Fin (seg i).dim) ↦ globalCol seg p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by
      obtain ⟨rfl, hj⟩ := globalCol_inj seg h
      congr 1; exact Fin.ext hj)
    (fun K _ ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨i, j, rfl⟩ := exists_globalCol_eq seg K
  exact ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩

/-- Left endpoint `t_1^{(i)}` of composed segment `i` (`eq:phi`). -/
def segLeft {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) : ℝ :=
  origin + ∑ l : Fin m, if l < i then (seg l).b - (seg l).a else 0

theorem segLeft_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) :
    segLeft seg origin i =
      origin + ∑ l : Fin m, if l < i then (seg l).b - (seg l).a else 0 := by rfl

/-- Right endpoint `t_2^{(i)}` of composed segment `i` (`eq:phi`). -/
def segRight {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) : ℝ :=
  segLeft seg origin i + ((seg i).b - (seg i).a)

theorem segRight_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) :
    segRight seg origin i = segLeft seg origin i + ((seg i).b - (seg i).a) := by rfl

/-- Affine segment coordinate map `φ^{(i)}(ξ) = ξ - u_1^{(i)} + t_1^{(i)}` (`eq:phi`). -/
def segPhi {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) (u : ℝ) : ℝ :=
  u - (seg i).a + segLeft seg origin i

theorem segPhi_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) :
    segPhi seg origin i = fun u ↦ u - (seg i).a + segLeft seg origin i := by rfl

@[simp, grind =]
theorem segPhi_apply {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) (u : ℝ) :
    segPhi seg origin i u = u - (seg i).a + segLeft seg origin i := by rfl

/-- Right endpoint `t_2` of the composed interval `Ω = [t_1, t_2]`. -/
def composedEnd {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) : ℝ :=
  origin + ∑ l : Fin m, ((seg l).b - (seg l).a)

theorem composedEnd_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) :
    composedEnd seg origin = origin + ∑ l : Fin m, ((seg l).b - (seg l).a) := by rfl

/-- Composed parameter domain `Ω = [t_1, t_2]` (`conics_2d.tex:88`). -/
def composedDomain {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) : Set ℝ :=
  Set.Icc origin (composedEnd seg origin)

theorem composedDomain_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) :
    composedDomain seg origin = Set.Icc origin (composedEnd seg origin) := by rfl

@[simp, grind =]
theorem mem_composedDomain_iff {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (x : ℝ) :
    x ∈ composedDomain seg origin ↔ origin ≤ x ∧ x ≤ composedEnd seg origin := by
  exact Iff.rfl

theorem segPhi_left {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) :
    segPhi seg origin i (seg i).a = segLeft seg origin i := by
  simp [segPhi_apply]

theorem segPhi_right {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (i : Fin m) :
    segPhi seg origin i (seg i).b = segRight seg origin i := by
  simp [segPhi_apply, segRight_def]; ring

theorem segLeft_zero {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m) :
    segLeft seg origin ⟨0, hm⟩ = origin := by
  simp [segLeft_def, Fin.lt_def]

theorem segRight_last {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m) :
    segRight seg origin ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = composedEnd seg origin := by
  simp only [segRight_def, segLeft_def, composedEnd_def, add_assoc]
  congr 1
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast), ite_eq_right (lt_irrefl _), zero_add]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast), add_comm ((seg iLast).b - (seg iLast).a)]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : l ≠ iLast := (Finset.mem_erase.mp hl).1
  have hlt : l < iLast := by
    rw [Fin.lt_def]; exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt l.2) (fun h ↦ hne (Fin.ext h))
  rw [ite_eq_left hlt]

theorem segRight_eq_segLeft_succ {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) {i : Fin m}
    (hi : i.1 + 1 < m) :
    segRight seg origin i = segLeft seg origin ⟨i.1 + 1, hi⟩ := by
  simp only [segRight_def, segLeft_def, add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl i), zero_add]
  symm
  have hlt : i < ⟨i.1 + 1, hi⟩ := by simp [Fin.lt_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left hlt,
    add_comm ((seg i).b - (seg i).a)]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : l.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
  have hiff : l < i ↔ l < ⟨i.1 + 1, hi⟩ := by
    simp only [Fin.lt_def]; constructor <;> intro h <;> omega
  by_cases h : l < i
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h'))]

theorem segLeft_lt_segRight {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) (i : Fin m) :
    segLeft seg origin i < segRight seg origin i := by
  rw [segRight_def, lt_add_iff_pos_right]; exact sub_pos.mpr (hseg i).lt_endpoints

theorem origin_le_segLeft {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) (i : Fin m) :
    origin ≤ segLeft seg origin i := by
  rw [segLeft_def, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  split_ifs
  · exact sub_nonneg.mpr (hseg l).lt_endpoints.le
  · exact le_rfl

theorem segRight_le_composedEnd {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) (i : Fin m) :
    segRight seg origin i ≤ composedEnd seg origin := by
  simp only [segRight_def, segLeft_def, composedEnd_def, add_assoc]
  gcongr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl i), zero_add,
    add_comm _ ((seg i).b - (seg i).a)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  gcongr with l _
  split_ifs
  · exact le_rfl
  · exact sub_nonneg.mpr (hseg l).lt_endpoints.le

theorem origin_lt_composedEnd {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : origin < composedEnd seg origin :=
  (origin_le_segLeft seg origin hseg ⟨0, hm⟩).trans_lt
    ((segLeft_lt_segRight seg origin hseg ⟨0, hm⟩).trans_le
      (segRight_le_composedEnd seg origin hseg ⟨0, hm⟩))

/-- Global piecewise NURBS basis functions `b_K` on `Ω` (`conics_2d.tex:141-148`). -/
noncomputable def piecewiseBasis {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (K : Fin (totalDim seg)) (x : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin (seg i).dim,
    if cumDim seg i.1 + j.1 = K.1 then
      if (segLeft seg origin i ≤ x ∧ x < segRight seg origin i) ∨
          (i.1 + 1 = m ∧ x = segRight seg origin i) then
        (seg i).basisFun j (x - segLeft seg origin i + (seg i).a)
      else 0
    else 0

theorem piecewiseBasis_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (K : Fin (totalDim seg)) (x : ℝ) :
    piecewiseBasis seg origin K x =
      ∑ i : Fin m, ∑ j : Fin (seg i).dim,
        if cumDim seg i.1 + j.1 = K.1 then
          if (segLeft seg origin i ≤ x ∧ x < segRight seg origin i) ∨
              (i.1 + 1 = m ∧ x = segRight seg origin i) then
            (seg i).basisFun j (x - segLeft seg origin i + (seg i).a)
          else 0
        else 0 := by rfl

theorem piecewiseBasis_globalCol {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (i : Fin m) (j : Fin (seg i).dim) (x : ℝ) :
    piecewiseBasis seg origin (globalCol seg i j) x =
      if (segLeft seg origin i ≤ x ∧ x < segRight seg origin i) ∨
          (i.1 + 1 = m ∧ x = segRight seg origin i) then
        (seg i).basisFun j (x - segLeft seg origin i + (seg i).a)
      else 0 := by
  rw [piecewiseBasis_def]
  rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
  · rw [Finset.sum_eq_single j _ (fun h ↦ absurd (Finset.mem_univ j) h)]
    · simp
    · intro j' _ hne
      have hne' : cumDim seg i.1 + j'.1 ≠ (globalCol seg i j).1 := by
        simp only [globalCol_val]; intro h; apply hne; exact Fin.ext (by omega)
      rw [ite_eq_right hne']
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne' : cumDim seg i'.1 + j'.1 ≠ (globalCol seg i j).1 := by
      intro h
      have h' := globalCol_inj seg (Fin.ext h : globalCol seg i' j' = globalCol seg i j)
      exact hne h'.1
    rw [ite_eq_right hne']

theorem segLeft_lt_segLeft_of_lt {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) {i l : Fin m} (hil : i < l) :
    segRight seg origin i ≤ segLeft seg origin l := by
  simp only [segRight_def, segLeft_def, add_assoc]
  gcongr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (lt_irrefl i), zero_add,
    add_comm _ ((seg i).b - (seg i).a)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left hil]
  gcongr with k _
  split_ifs with hki hkl
  · exact le_rfl
  · exact absurd (hki.trans hil) hkl
  · exact sub_nonneg.mpr (hseg k).lt_endpoints.le
  · exact le_rfl

theorem exists_unique_segment_of_mem_composedDomain {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1)
    {x : ℝ} (hx : x ∈ composedDomain seg origin) :
    ∃! i : Fin m, (segLeft seg origin i ≤ x ∧ x < segRight seg origin i) ∨
      (i.1 + 1 = m ∧ x = segRight seg origin i) := by
  rw [mem_composedDomain_iff] at hx
  have hx0 : origin ≤ x := hx.1
  have hx1 : x ≤ composedEnd seg origin := hx.2
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    refine ⟨iLast, Or.inr ⟨Nat.sub_add_cancel hm, (segRight_last seg origin hm).symm⟩, ?_⟩
    intro i hi
    rcases hi with h | h
    · have hle := segRight_le_composedEnd seg origin hseg i
      linarith [h.2]
    · exact Fin.ext (by dsimp [iLast]; omega)
  · suffices ∀ k : ℕ, k ≤ m → 0 < k →
        x < (if hk : k < m then segLeft seg origin ⟨k, hk⟩ else composedEnd seg origin) →
        ∃ i : Fin m, i.1 < k ∧ segLeft seg origin i ≤ x ∧ x < segRight seg origin i by
      obtain ⟨i, _, hi⟩ := this m le_rfl hm (by simpa using hx_lt)
      refine ⟨i, Or.inl hi, fun i' hi' ↦ ?_⟩
      rcases hi' with hi' | hi'
      · rcases lt_trichotomy i i' with hlt | rfl | hgt
        · linarith [segLeft_lt_segLeft_of_lt seg origin hseg hlt, hi.2, hi'.1]
        · rfl
        · linarith [segLeft_lt_segLeft_of_lt seg origin hseg hgt, hi'.2, hi.1]
      · have hrt := segRight_last seg origin hm
        have heq : i' = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hrt] at hi'
        linarith [hi'.2]
    intro k hk hpos hxk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with hk0 | hkpos
      · have hk0' : k = 0 := hk0.symm
        subst hk0'
        have hlt : x < segRight seg origin ⟨0, hm⟩ := by
          by_cases hm1 : 1 < m
          · rw [dite_eq_left hm1] at hxk
            rwa [segRight_eq_segLeft_succ seg origin (i := ⟨0, hm⟩) hm1]
          · have hm_eq : m = 1 := by omega
            subst hm_eq
            rw [dite_eq_right (lt_irrefl 1)] at hxk
            have h0 : (⟨0, hm⟩ : Fin 1) = ⟨1 - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := rfl
            rw [h0, segRight_last seg origin hm]
            exact hxk
        exact ⟨⟨0, hm⟩, Nat.zero_lt_one, by simpa [segLeft_zero seg origin hm] using hx0, hlt⟩
      · by_cases hleft : x < segLeft seg origin ⟨k, by omega⟩
        · obtain ⟨i, hik, hi⟩ :=
            ih (Nat.le_of_lt hk) hkpos (by rw [dite_eq_left (by omega)]; exact hleft)
          exact ⟨i, Nat.lt_succ_of_lt hik, hi⟩
        · have hge : segLeft seg origin ⟨k, by omega⟩ ≤ x := le_of_not_gt hleft
          have hrt : x < segRight seg origin ⟨k, by omega⟩ := by
            by_cases hk1 : k + 1 < m
            · rw [dite_eq_left hk1] at hxk
              rwa [segRight_eq_segLeft_succ seg origin (i := ⟨k, by omega⟩) hk1]
            · have hkm : k + 1 = m := by omega
              rw [dite_eq_right (by omega)] at hxk
              have hlast : (⟨k, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hlast, segRight_last seg origin hm]
              exact hxk
          exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, hge, hrt⟩

theorem piecewiseBasis_nonneg {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) (K : Fin (totalDim seg)) (x : ℝ) :
    0 ≤ piecewiseBasis seg origin K x := by
  rw [piecewiseBasis_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with hK hx
  · rcases hx with hx | hx
    · exact (hseg i).basisFun_nonneg j
        ⟨by linarith [hx.1], by linarith [hx.2, segRight_def seg origin i]⟩
    · rw [hx.2, show segRight seg origin i - segLeft seg origin i + (seg i).a = (seg i).b by
        rw [segRight_def]; ring]
      exact (hseg i).basisFun_nonneg j ⟨(hseg i).lt_endpoints.le, le_rfl⟩
  · exact le_rfl
  · exact le_rfl

theorem sum_piecewiseBasis_eq_one {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) {x : ℝ} (hx : x ∈ composedDomain seg origin) :
    ∑ K : Fin (totalDim seg), piecewiseBasis seg origin K x = 1 := by
  rw [sum_globalCol]
  simp_rw [piecewiseBasis_globalCol]
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := exists_unique_segment_of_mem_composedDomain seg origin hm hseg hx
  rw [Finset.sum_eq_single i₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp_rw [ite_eq_left hi₀]
    refine (hseg i₀).sum_basisFun_eq_one ?_
    rcases hi₀ with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2, segRight_def seg origin i₀]⟩
    · rw [h.2, show segRight seg origin i₀ - segLeft seg origin i₀ + (seg i₀).a = (seg i₀).b by
        rw [segRight_def]; ring]
      exact ⟨(hseg i₀).lt_endpoints.le, le_rfl⟩
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hi (hi₀_uniq i h))]

theorem linearIndependent_piecewiseBasis {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) :
    LinearIndependent ℝ (fun K : Fin (totalDim seg) ↦
      Set.domRestrict (composedDomain seg origin) (piecewiseBasis seg origin K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc K
  have hlin : ∀ i : Fin m, ∀ j : Fin (seg i).dim, c (globalCol seg i j) = 0 := by
    intro i j
    have hli := (hseg i).linearIndependent_basisFun
    rw [Fintype.linearIndependent_iff] at hli
    refine hli (fun j' ↦ c (globalCol seg i j')) ?_ j
    have hIco : ∀ u ∈ Set.Ico (seg i).a (seg i).b,
        ∑ j' : Fin (seg i).dim, c (globalCol seg i j') * (seg i).basisFun j' u = 0 := by
      intro u hu
      have hx : segPhi seg origin i u ∈ composedDomain seg origin := by
        rw [mem_composedDomain_iff]
        refine ⟨(origin_le_segLeft seg origin hseg i).trans ?_, ?_⟩
        · rw [segPhi_apply]; linarith [hu.1]
        · refine (le_trans ?_ (segRight_le_composedEnd seg origin hseg i))
          rw [segPhi_apply, segRight_def]; linarith [hu.2]
      have hcx := congr_fun hc ⟨segPhi seg origin i u, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
        Pi.zero_apply] at hcx
      rw [sum_globalCol] at hcx
      rw [← hcx, Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [piecewiseBasis_globalCol]
        have hmem : (segLeft seg origin i ≤ segPhi seg origin i u ∧
            segPhi seg origin i u < segRight seg origin i) ∨
            (i.1 + 1 = m ∧ segPhi seg origin i u = segRight seg origin i) := by
          left; rw [segPhi_apply, segRight_def]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [ite_eq_left hmem, segPhi_apply]
        congr 2; ring
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hnot : ¬ ((segLeft seg origin i' ≤ segPhi seg origin i u ∧
            segPhi seg origin i u < segRight seg origin i') ∨
            (i'.1 + 1 = m ∧ segPhi seg origin i u = segRight seg origin i')) := by
          rintro (h | h)
          · rcases lt_or_gt_of_ne hi' with hlt | hgt
            · have := segLeft_lt_segLeft_of_lt seg origin hseg hlt
              have : segLeft seg origin i ≤ segPhi seg origin i u := by
                rw [segPhi_apply]; linarith [hu.1]
              linarith [h.2]
            · have := segLeft_lt_segLeft_of_lt seg origin hseg hgt
              have : segPhi seg origin i u < segRight seg origin i := by
                rw [segPhi_apply, segRight_def]; linarith [hu.2]
              linarith [h.1]
          · have hlt_r : segPhi seg origin i u < segRight seg origin i := by
              rw [segPhi_apply, segRight_def]; linarith [hu.2]
            have hle_last : segRight seg origin i ≤ composedEnd seg origin :=
              segRight_le_composedEnd seg origin hseg i
            have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact Fin.elim0 i
            have heq_last : i' = ⟨m - 1, Nat.sub_lt hm_pos Nat.zero_lt_one⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq_last, segRight_last seg origin hm_pos] at h
            linarith [h.2]
        rw [piecewiseBasis_globalCol, ite_eq_right hnot, mul_zero]
    ext ⟨u, hu⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
    rcases eq_or_lt_of_le hu.2 with rfl | hub
    · let g : ℝ → ℝ := fun y ↦
        ∑ j' : Fin (seg i).dim, c (globalCol seg i j') * (seg i).basisFun j' y
      have hcont : ContinuousOn g (Set.Icc (seg i).a (seg i).b) :=
        continuousOn_finsetSum _ fun j' _ ↦
          continuousOn_const.mul ((hseg i).contDiffOn_basisFun j').continuousOn
      have hclos : (seg i).b ∈ closure (Set.Ico (seg i).a (seg i).b) := by
        rw [closure_Ico (hseg i).lt_endpoints.ne]
        exact ⟨(hseg i).lt_endpoints.le, le_rfl⟩
      have : (nhdsWithin (seg i).b (Set.Ico (seg i).a (seg i).b)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hclos
      have hlim : Filter.Tendsto g (nhdsWithin (seg i).b (Set.Ico (seg i).a (seg i).b))
          (nhds (g (seg i).b)) :=
        (hcont (seg i).b ⟨(hseg i).lt_endpoints.le, le_rfl⟩).mono Set.Ico_subset_Icc_self
      have hlim0 : Filter.Tendsto g (nhdsWithin (seg i).b (Set.Ico (seg i).a (seg i).b))
          (nhds 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hIco y hy).symm)
      exact tendsto_nhds_unique hlim hlim0
    · exact hIco u ⟨hu.1, hub⟩
  obtain ⟨i, j, rfl⟩ := exists_globalCol_eq seg K
  exact hlin i j

/-- Segment join coefficient `α_i` (`conics_2d.tex:175`). -/
noncomputable def segAlpha {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) : ℝ :=
  (seg i).rightDerivCoeff

theorem segAlpha_def {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) :
    segAlpha seg i = (seg i).rightDerivCoeff := by rfl

/-- Segment join coefficient `β_i` for the non-periodic setting (`conics_2d.tex:176`). -/
noncomputable def segBeta {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) : ℝ :=
  if h : i.1 + 1 < m then (seg ⟨i.1 + 1, h⟩).leftDerivCoeff else 0

theorem segBeta_def {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m) :
    segBeta seg i = if h : i.1 + 1 < m then (seg ⟨i.1 + 1, h⟩).leftDerivCoeff else 0 := by rfl

/-- Segment join coefficient `β_i` for the periodic setting, wrapping `i = m - 1` to `0`
(`conics_2d.tex:179`). -/
noncomputable def segBetaPer {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m) (i : Fin m) : ℝ :=
  if h : i.1 + 1 < m then (seg ⟨i.1 + 1, h⟩).leftDerivCoeff else (seg ⟨0, hm⟩).leftDerivCoeff

theorem segBetaPer_def {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m) (i : Fin m) :
    segBetaPer seg hm i =
      if h : i.1 + 1 < m then (seg ⟨i.1 + 1, h⟩).leftDerivCoeff
      else (seg ⟨0, hm⟩).leftDerivCoeff := by rfl

theorem segAlpha_pos {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1) (i : Fin m) :
    0 < segAlpha seg i := by
  rw [segAlpha_def]; exact (hseg i).rightDerivCoeff_pos

theorem segBeta_pos {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    {i : Fin m} (hi : i.1 + 1 < m) : 0 < segBeta seg i := by
  simp only [segBeta_def, dite_eq_left hi]; exact (hseg ⟨i.1 + 1, hi⟩).leftDerivCoeff_pos

theorem segBetaPer_pos {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (i : Fin m) : 0 < segBetaPer seg hm i := by
  simp only [segBetaPer_def]; split_ifs with h
  · exact (hseg ⟨i.1 + 1, h⟩).leftDerivCoeff_pos
  · exact (hseg ⟨0, hm⟩).leftDerivCoeff_pos

/-- Common sparse interior extraction matrix `H^c` of size `etaTotal seg × (totalDim seg - 2)`
(`eq:mdbC1Extraction:a`, `eq:mdbC1Extraction:b`). -/
noncomputable def extractInterior {m : ℕ} (seg : Fin m → NurbsSegment) :
    Matrix (Fin (etaTotal seg)) (Fin (totalDim seg - 2)) ℝ :=
  Matrix.of fun r c ↦
    (∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
      if r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1 then (1 : ℝ) else 0) +
    ∑ i : Fin m,
      if _ : i.1 + 1 < m then
        let α := segAlpha seg i
        let β := segBeta seg i
        if c.1 + 1 = cumDim seg (i.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (i.1 + 1) then
          if r.1 + 1 = eta seg (i.1 + 1) then α / (α + β)
          else if r.1 = eta seg (i.1 + 1) then β / (α + β)
          else 0
        else 0
      else 0

theorem extractInterior_apply {m : ℕ} (seg : Fin m → NurbsSegment)
    (r : Fin (etaTotal seg)) (c : Fin (totalDim seg - 2)) :
    extractInterior seg r c =
      (∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
        if r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1 then (1 : ℝ) else 0) +
      ∑ i : Fin m,
        if _ : i.1 + 1 < m then
          let α := segAlpha seg i
          let β := segBeta seg i
          if c.1 + 1 = cumDim seg (i.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (i.1 + 1) then
            if r.1 + 1 = eta seg (i.1 + 1) then α / (α + β)
            else if r.1 = eta seg (i.1 + 1) then β / (α + β)
            else 0
          else 0
        else 0 := by rfl

/-- Full non-periodic extraction matrix `H` of size `(etaTotal seg + 2) × totalDim seg`
(`eq:mdbC1Extraction`). -/
noncomputable def extractMat {m : ℕ} (seg : Fin m → NurbsSegment) :
    Matrix (Fin (mdbDim seg)) (Fin (totalDim seg)) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 ∧ c.1 = 0 then 1
    else if r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg then 1
    else if hr : 0 < r.1 ∧ r.1 ≤ etaTotal seg then
      if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
        extractInterior seg ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
      else 0
    else 0

theorem extractMat_apply {m : ℕ} (seg : Fin m → NurbsSegment)
    (r : Fin (mdbDim seg)) (c : Fin (totalDim seg)) :
    extractMat seg r c =
      if r.1 = 0 ∧ c.1 = 0 then 1
      else if r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg then 1
      else if hr : 0 < r.1 ∧ r.1 ≤ etaTotal seg then
        if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
          extractInterior seg ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
        else 0
      else 0 := by rfl

/-- Periodic extraction matrix `H^{per}` of size `etaTotal seg × totalDim seg`
(`eq:mdbC1Extraction`). -/
noncomputable def extractMatPer {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m) :
    Matrix (Fin (etaTotal seg)) (Fin (totalDim seg)) ℝ :=
  Matrix.of fun r c ↦
    if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
      extractInterior seg r ⟨c.1 - 1, by omega⟩
    else
      let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      let α := segAlpha seg iLast
      let β := segBetaPer seg hm iLast
      (if r.1 = 0 then β / (α + β) else 0) +
        (if r.1 + 1 = etaTotal seg then α / (α + β) else 0)

theorem extractMatPer_apply {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (r : Fin (etaTotal seg)) (c : Fin (totalDim seg)) :
    extractMatPer seg hm r c =
      if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
        extractInterior seg r ⟨c.1 - 1, by omega⟩
      else
        let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
        let α := segAlpha seg iLast
        let β := segBetaPer seg hm iLast
        (if r.1 = 0 then β / (α + β) else 0) +
          (if r.1 + 1 = etaTotal seg then α / (α + β) else 0) := by rfl

end Papers.arxiv_2012_03229
