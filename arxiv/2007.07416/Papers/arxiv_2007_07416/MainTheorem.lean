module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Wu, Jingming Zhu, Taras Radul, "On
   metric spaces with given transfinite asymptotic dimensions", arXiv:2007.07416v4,
   https://arxiv.org/abs/2007.07416. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2007_07416.SpaceTau

/-!
# Construction of `X_ξ` and Exact Transfinite Asymptotic Dimensions (`Theorems 3.1–3.3`)

This module formalizes the finitely supported integer sequence space `⨁ ℤ` (`ℕ →₀ ℤ`) equipped
with the `ℓ^∞` sup-metric `ρ`, the isometric embeddings `i_τ : SpaceTau τ → (ℕ →₀ ℤ)`, the
disjoint-union metric spaces `X_ξ := ⨆ τ ∈ shiftedFamilyS ξ, X_τ` (`SpaceXi ξ`), and the three
main theorems of Wu--Zhu--Radul (`arXiv:2007.07416v4`, §3.2):

- **Theorem 3.1**: `(ξ : WithTop Ordinal.{0}) ≤ Metric.trasdim (SpaceXi ξ)` for every
  countable ordinal `ξ < ω₁`.
- **Theorem 3.2**: `Metric.HasCoasdimLE ξ (SpaceXi ξ)` and
  `Metric.coasdim (SpaceXi ξ) ≤ ((ξ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0}))`
  for every `ξ < ω₁`.
- **Theorem 3.3**: for every nonzero countable ordinal `0 < ξ < ω₁`,
  `Metric.coasdim (SpaceXi ξ) = ((ξ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0}))` and
  `Metric.trasdim (SpaceXi ξ) = (ξ : WithTop Ordinal.{0})` (while for `ξ = 0`, `SpaceXi 0` is
  empty, giving `Metric.trasdim (SpaceXi 0) = 0` and `Metric.coasdim (SpaceXi 0) = ⊥`).

## Main declarations

- `Papers.arxiv_2007_07416.finsuppIntDist`,
  `Papers.arxiv_2007_07416.instMetricSpaceFinsuppInt`,
  `Papers.arxiv_2007_07416.embedTau`, `Papers.arxiv_2007_07416.isometry_embedTau`: the `ℓ^∞`
  sup-metric on `ℕ →₀ ℤ` and isometric embeddings `i_τ`.
- `Papers.arxiv_2007_07416.tauSepScale`, `Papers.arxiv_2007_07416.FamilySpace`,
  `Papers.arxiv_2007_07416.familySpaceDist`,
  `Papers.arxiv_2007_07416.instMetricSpaceFamilySpace`,
  `Papers.arxiv_2007_07416.SpaceXi`: disjoint-union metric space `X_ξ`.
- `Papers.arxiv_2007_07416.le_trasdim_spaceXi`: Theorem 3.1.
- `Papers.arxiv_2007_07416.hasCoasdimLE_spaceXi`,
  `Papers.arxiv_2007_07416.coasdim_spaceXi_le`: Theorem 3.2.
- `Papers.arxiv_2007_07416.coasdim_and_trasdim_spaceXi`,
  `Papers.arxiv_2007_07416.trasdim_spaceXi_zero`,
  `Papers.arxiv_2007_07416.coasdim_spaceXi_zero`: Theorem 3.3 and the `ξ = 0` boundary case.

## Source correspondence

- `main.tex` (`arXiv:2007.07416v4`), Section 3.2 (`611–696`).
- Definition of `⨁ ℤ`, `i_τ`, `X_ξ`, `d_ξ`: `Papers.arxiv_2007_07416.finsuppIntDist`,
  `Papers.arxiv_2007_07416.embedTau`, `Papers.arxiv_2007_07416.SpaceXi`.
- Theorem 3.1: `Papers.arxiv_2007_07416.le_trasdim_spaceXi`.
- Theorem 3.2: `Papers.arxiv_2007_07416.hasCoasdimLE_spaceXi`,
  `Papers.arxiv_2007_07416.coasdim_spaceXi_le`.
- Theorem 3.3 (`687–689`): `Papers.arxiv_2007_07416.coasdim_and_trasdim_spaceXi`.

## Formalization notes

- At `ξ = 0`, `S_0 = ∅` (reflecting the paper's `ℕ = {1, 2, …}` convention at line `297` vs.
  `coasdim(∅) = -1` at line `251`), so `SpaceXi 0` is empty (`Metric.coasdim (SpaceXi 0) = ⊥`
  while `Metric.HasCoasdimLE 0 (SpaceXi 0)` and `Metric.trasdim (SpaceXi 0) = 0`); for every
  `0 < ξ < ω₁`, `SpaceXi ξ` is nonempty and both equalities hold verbatim. See `README.md`.
-/

@[expose] public section

open Set Finset Ordinal Order

namespace Papers.arxiv_2007_07416

/-! ### 1. Finitely Supported Sequences `⨁ ℤ` (`ℕ →₀ ℤ`) and Isometric Embeddings `i_τ` -/

/-- The `ℓ^∞` sup-distance `ρ(x, y) = sup_{i ∈ ℕ} |x_i - y_i|` on `ℕ →₀ ℤ`. -/
noncomputable def finsuppIntDist (x y : ℕ →₀ ℤ) : ℝ :=
  (((x - y).support.sup fun i ↦ (x i - y i).natAbs : ℕ) : ℝ)

private lemma natAbs_sub_le_finsuppIntDist (x y : ℕ →₀ ℤ) (i : ℕ) :
    ((x i - y i).natAbs : ℝ) ≤ finsuppIntDist x y := by
  dsimp only [finsuppIntDist]
  exact_mod_cast
    (if hi : i ∈ (x - y).support then
      Finset.le_sup (f := fun j ↦ (x j - y j).natAbs) hi
    else by
      have h0 : x i - y i = 0 := by simpa [Finsupp.mem_support_iff] using hi
      simp [h0])

/-- Scoped `MetricSpace` instance on `ℕ →₀ ℤ` induced by the `ℓ^∞` sup-distance `finsuppIntDist`.
-/
noncomputable scoped instance instMetricSpaceFinsuppInt : MetricSpace (ℕ →₀ ℤ) where
  dist := finsuppIntDist
  dist_self x := by simp [finsuppIntDist]
  dist_comm x y := by
    dsimp only [finsuppIntDist]
    congr 1
    have hsupp : (y - x).support = (x - y).support := by
      rw [← neg_sub x y, Finsupp.support_neg]
    rw [hsupp]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    rw [← Int.natAbs_neg, neg_sub]
  dist_triangle x y z := by
    have hsup : ((x - z).support.sup fun i ↦ (x i - z i).natAbs) ≤
        ((x - y).support.sup fun i ↦ (x i - y i).natAbs) +
          ((y - z).support.sup fun i ↦ (y i - z i).natAbs) := by
      refine Finset.sup_le fun i _ ↦ ?_
      have htri : (x i - z i).natAbs ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (x i - y i) (y i - z i)
      have h1 : ((x i - y i).natAbs : ℝ) ≤ finsuppIntDist x y := natAbs_sub_le_finsuppIntDist x y i
      have h2 : ((y i - z i).natAbs : ℝ) ≤ finsuppIntDist y z := natAbs_sub_le_finsuppIntDist y z i
      have h1n : (x i - y i).natAbs ≤ (x - y).support.sup fun j ↦ (x j - y j).natAbs :=
        Nat.cast_le.mp h1
      have h2n : (y i - z i).natAbs ≤ (y - z).support.sup fun j ↦ (y j - z j).natAbs :=
        Nat.cast_le.mp h2
      exact htri.trans (Nat.add_le_add h1n h2n)
    dsimp only [finsuppIntDist]
    exact_mod_cast hsup
  edist_dist x y := by simp [ENNReal.ofReal_eq_coe_nnreal, finsuppIntDist]
  eq_of_dist_eq_zero {x y} h := by
    ext i
    have hle : ((x i - y i).natAbs : ℝ) ≤ finsuppIntDist x y := natAbs_sub_le_finsuppIntDist x y i
    change finsuppIntDist x y = 0 at h
    rw [h] at hle
    have h0 : ((x i - y i).natAbs : ℝ) ≤ ((0 : ℕ) : ℝ) := by simpa using hle
    have h0n : (x i - y i).natAbs = 0 := le_antisymm (Nat.cast_le.mp h0) (Nat.zero_le _)
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0n)

/-- Canonical coordinate embedding `i_τ : SpaceTau τ → (ℕ →₀ ℤ)` padding coordinates beyond
`τ.card` by `0`. -/
noncomputable def embedTau (τ : Finset ℕ) (x : SpaceTau τ) : ℕ →₀ ℤ :=
  Finsupp.onFinset (Finset.range τ.card)
    (fun i ↦ if hi : i < τ.card then x.1 ⟨i, hi⟩ else 0)
    (fun i hi ↦ by
      simp only [Finset.mem_range]
      by_contra hlt
      simp [hlt] at hi)

@[simp]
theorem embedTau_apply_lt {τ : Finset ℕ} (x : SpaceTau τ) {i : ℕ} (hi : i < τ.card) :
    embedTau τ x i = x.1 ⟨i, hi⟩ := by
  simp [embedTau, hi]

@[simp]
theorem embedTau_apply_ge {τ : Finset ℕ} (x : SpaceTau τ) {i : ℕ} (hi : τ.card ≤ i) :
    embedTau τ x i = 0 := by
  simp [embedTau, not_lt.mpr hi]

/-- `embedTau τ` is an isometry from `SpaceTau τ` to `(ℕ →₀ ℤ)` (`§3.2`, line `613`). -/
theorem isometry_embedTau (τ : Finset ℕ) : Isometry (embedTau τ) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [Subtype.dist_eq]
  change finsuppIntDist (embedTau τ x) (embedTau τ y) = dist x.1 y.1
  refine le_antisymm ?_ ?_
  · dsimp only [finsuppIntDist]
    by_cases hsupp : (embedTau τ x - embedTau τ y).support = ∅
    · simp [hsupp, dist_nonneg]
    · obtain ⟨i, _, hi_eq⟩ :=
        Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hsupp)
          (fun j ↦ (embedTau τ x j - embedTau τ y j).natAbs)
      rw [hi_eq]
      by_cases hi : i < τ.card
      · rw [embedTau_apply_lt x hi, embedTau_apply_lt y hi]
        have hle := dist_le_pi_dist x.1 y.1 ⟨i, hi⟩
        rw [Int.dist_eq] at hle
        rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      · rw [embedTau_apply_ge x (not_lt.mp hi), embedTau_apply_ge y (not_lt.mp hi)]
        simp [dist_nonneg]
  · refine (dist_pi_le_iff (Nat.cast_nonneg _)).mpr fun j ↦ ?_
    have hle := natAbs_sub_le_finsuppIntDist (embedTau τ x) (embedTau τ y) j.1
    rw [embedTau_apply_lt x j.2, embedTau_apply_lt y j.2] at hle
    dsimp only [finsuppIntDist] at hle
    rw [Int.dist_eq]
    rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub] at hle

/-! ### 2. Disjoint-Union Metric Spaces `FamilySpace ℱ` and `SpaceXi ξ` -/

/-- Separation scale `s(τ) = 2 ^ (max τ)` associated with `τ : Finset ℕ`. -/
def tauSepScale (τ : Finset ℕ) : ℝ :=
  (2 : ℝ) ^ (τ.sup id)

theorem one_le_tauSepScale (τ : Finset ℕ) : 1 ≤ tauSepScale τ :=
  one_le_pow₀ (by norm_num)

theorem tauSepScale_pos (τ : Finset ℕ) : 0 < tauSepScale τ :=
  lt_of_lt_of_le zero_lt_one (one_le_tauSepScale τ)

/-- Disjoint union `⨆ τ ∈ ℱ, SpaceTau τ` indexed by a family `ℱ : Set (Finset ℕ)`. -/
abbrev FamilySpace (ℱ : Set (Finset ℕ)) : Type :=
  Σ τ : ℱ, SpaceTau τ.1

/-- The metric `d_ξ` on `FamilySpace ℱ` (`§3.2`, lines `624–630`):
`dist x y` within the same piece `X_τ`, and `max {s(τ₁), s(τ₂), ρ(i_{τ₁}(x), i_{τ₂}(y))}`
across distinct pieces `τ₁ ≠ τ₂`. -/
noncomputable def familySpaceDist {ℱ : Set (Finset ℕ)} (a b : FamilySpace ℱ) : ℝ :=
  if h : a.1 = b.1 then dist a.2 (h ▸ b.2)
  else max (max (tauSepScale a.1.1) (tauSepScale b.1.1))
    (dist (embedTau a.1.1 a.2) (embedTau b.1.1 b.2))

private lemma finsuppIntDist_embedTau_le_familySpaceDist {ℱ : Set (Finset ℕ)}
    (a b : FamilySpace ℱ) :
    dist (embedTau a.1.1 a.2) (embedTau b.1.1 b.2) ≤ familySpaceDist a b := by
  dsimp only [familySpaceDist]
  split_ifs with h
  · rcases a with ⟨τ₁, x⟩; rcases b with ⟨τ₂, y⟩
    dsimp only at h; subst h
    rw [(isometry_embedTau τ₁.1).dist_eq]
  · exact le_max_right _ _

private lemma familySpaceDist_nonneg {ℱ : Set (Finset ℕ)} (a b : FamilySpace ℱ) :
    0 ≤ familySpaceDist a b :=
  dist_nonneg.trans (finsuppIntDist_embedTau_le_familySpaceDist a b)

/-- Scoped `MetricSpace` instance on `FamilySpace ℱ` equipped with `familySpaceDist`. -/
noncomputable scoped instance instMetricSpaceFamilySpace (ℱ : Set (Finset ℕ)) :
    MetricSpace (FamilySpace ℱ) where
  dist := familySpaceDist
  dist_self a := by simp [familySpaceDist]
  dist_comm a b := by
    dsimp only [familySpaceDist]
    by_cases h1 : a.1 = b.1
    · rw [dite_eq_left h1, dite_eq_left h1.symm]
      rcases a with ⟨τ₁, x⟩; rcases b with ⟨τ₂, y⟩
      dsimp only at h1; subst h1; exact dist_comm x y
    · rw [dite_eq_right h1, dite_eq_right (Ne.symm h1),
        max_comm (tauSepScale a.1.1) (tauSepScale b.1.1), dist_comm]
  dist_triangle a b c := by
    by_cases hac : a.1 = c.1
    · dsimp only [familySpaceDist]
      rw [dite_eq_left hac]
      have h1 : dist a.2 (hac ▸ c.2) = dist (embedTau a.1.1 a.2) (embedTau c.1.1 c.2) := by
        rcases a with ⟨τ₁, x⟩; rcases c with ⟨τ₃, z⟩
        dsimp only at hac; subst hac
        exact ((isometry_embedTau τ₁.1).dist_eq x z).symm
      rw [h1]
      exact (dist_triangle _ (embedTau b.1.1 b.2) _).trans
        (add_le_add (finsuppIntDist_embedTau_le_familySpaceDist a b)
          (finsuppIntDist_embedTau_le_familySpaceDist b c))
    · have hleft : familySpaceDist a c =
          max (max (tauSepScale a.1.1) (tauSepScale c.1.1))
            (dist (embedTau a.1.1 a.2) (embedTau c.1.1 c.2)) := by
        dsimp only [familySpaceDist]; exact dite_eq_right hac
      rw [hleft]
      refine max_le (max_le ?_ ?_) ?_
      · by_cases hab : a.1 = b.1
        · have hbc : b.1 ≠ c.1 := fun hbc ↦ hac (hab.trans hbc)
          have hstep : tauSepScale a.1.1 ≤ familySpaceDist b c := by
            dsimp only [familySpaceDist]
            rw [dite_eq_right hbc, congrArg (fun τ : ℱ ↦ tauSepScale τ.1) hab]
            exact (le_max_left _ _).trans (le_max_left _ _)
          linarith [familySpaceDist_nonneg a b]
        · have hstep : tauSepScale a.1.1 ≤ familySpaceDist a b := by
            dsimp only [familySpaceDist]
            rw [dite_eq_right hab]
            exact (le_max_left _ _).trans (le_max_left _ _)
          linarith [familySpaceDist_nonneg b c]
      · by_cases hbc : b.1 = c.1
        · have hab : a.1 ≠ b.1 := fun hab ↦ hac (hab.trans hbc)
          have hstep : tauSepScale c.1.1 ≤ familySpaceDist a b := by
            dsimp only [familySpaceDist]
            rw [dite_eq_right hab, congrArg (fun τ : ℱ ↦ tauSepScale τ.1) hbc.symm]
            exact (le_max_right _ _).trans (le_max_left _ _)
          linarith [familySpaceDist_nonneg b c]
        · have hstep : tauSepScale c.1.1 ≤ familySpaceDist b c := by
            dsimp only [familySpaceDist]
            rw [dite_eq_right hbc]
            exact (le_max_right _ _).trans (le_max_left _ _)
          linarith [familySpaceDist_nonneg a b]
      · exact (dist_triangle _ (embedTau b.1.1 b.2) _).trans
          (add_le_add (finsuppIntDist_embedTau_le_familySpaceDist a b)
            (finsuppIntDist_embedTau_le_familySpaceDist b c))
  edist_dist a b := by simp [ENNReal.ofReal_eq_coe_nnreal, familySpaceDist_nonneg]
  eq_of_dist_eq_zero {a b} h := by
    dsimp only [familySpaceDist] at h
    split_ifs at h with hτ
    · rcases a with ⟨τ₁, x⟩; rcases b with ⟨τ₂, y⟩
      dsimp only at hτ; subst hτ
      exact Sigma.ext rfl (heq_of_eq (eq_of_dist_eq_zero h))
    · have hpos : 0 < max (max (tauSepScale a.1.1) (tauSepScale b.1.1))
          (dist (embedTau a.1.1 a.2) (embedTau b.1.1 b.2)) :=
        lt_of_lt_of_le (tauSepScale_pos a.1.1)
          ((le_max_left _ _).trans (le_max_left _ _))
      linarith

/-- The metric space `X_ξ := FamilySpace (shiftedFamilyS ξ)` constructed for every countable
ordinal `ξ` in Wu--Zhu--Radul (`arXiv:2007.07416v4`, §3.2, line `621`). -/
abbrev SpaceXi (ξ : Ordinal.{0}) : Type :=
  FamilySpace (shiftedFamilyS ξ)

/-- Natural inclusion `SpaceTau τ.1 → FamilySpace ℱ` is an isometry. -/
theorem isometry_familySpaceSigma (ℱ : Set (Finset ℕ)) (τ : ℱ) :
    Isometry (fun x : SpaceTau τ.1 ↦ (⟨τ, x⟩ : FamilySpace ℱ)) :=
  Isometry.of_dist_eq fun x y ↦ by
    change familySpaceDist ⟨τ, x⟩ ⟨τ, y⟩ = dist x y
    simp [familySpaceDist]

/-- Monotone inclusion `FamilySpace ℱ₁ → FamilySpace ℱ₂` for `ℱ₁ ⊆ ℱ₂` is an isometry. -/
theorem isometry_familySpaceMap {ℱ₁ ℱ₂ : Set (Finset ℕ)} (h : ℱ₁ ⊆ ℱ₂) :
    Isometry (fun p : FamilySpace ℱ₁ ↦ (⟨⟨p.1.1, h p.1.2⟩, p.2⟩ : FamilySpace ℱ₂)) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  change familySpaceDist ⟨⟨a.1.1, h a.1.2⟩, a.2⟩ ⟨⟨b.1.1, h b.1.2⟩, b.2⟩ = familySpaceDist a b
  dsimp only [familySpaceDist]
  by_cases hτ : a.1 = b.1
  · have hτ' : (⟨a.1.1, h a.1.2⟩ : ℱ₂) = ⟨b.1.1, h b.1.2⟩ :=
      Subtype.ext (congrArg (Subtype.val : ℱ₁ → Finset ℕ) hτ)
    rw [dite_eq_left hτ', dite_eq_left hτ]
    rcases a with ⟨τ₁, x⟩; rcases b with ⟨τ₂, y⟩
    dsimp only at hτ; subst hτ; rfl
  · have hτ' : (⟨a.1.1, h a.1.2⟩ : ℱ₂) ≠ ⟨b.1.1, h b.1.2⟩ :=
      fun heq ↦ hτ (Subtype.ext (congrArg (Subtype.val : ℱ₂ → Finset ℕ) heq))
    rw [dite_eq_right hτ', dite_eq_right hτ]

/-- For every nonzero countable ordinal `0 < ξ < ω₁`, `{3} ∈ shiftedFamilyS ξ`. -/
theorem singleton_three_mem_shiftedFamilyS {ξ : Ordinal.{0}} (hξ0 : 0 < ξ) (hξ : ξ < ω₁) :
    ({3} : Finset ℕ) ∈ shiftedFamilyS ξ := by
  have h1 : ({1} : Finset ℕ+) ∈ familyS ξ := by
    rcases lt_or_ge ξ ω with hfin | hinf
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
      have hn : 1 ≤ n := by exact_mod_cast Order.one_le_iff_pos.mpr hξ0
      exact remarkadd_finite (Finset.singleton_nonempty 1) (by simpa using hn)
    · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
        (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
      have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ := Ordinal.limitPart_add_natPart ξ
      have hξ' : Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0}) < ω₁ := by
        simpa [hdecomp] using hξ
      have hmem := remarkadd_infinite hlim hξ' (Finset.singleton_nonempty 1) (by simp)
      simpa [hdecomp] using hmem
  exact ⟨{1}, h1, by decide⟩

/-- `SpaceXi ξ` is nonempty for every `0 < ξ < ω₁`. -/
theorem nonempty_spaceXi {ξ : Ordinal.{0}} (hξ0 : 0 < ξ) (hξ : ξ < ω₁) :
    Nonempty (SpaceXi ξ) :=
  ⟨⟨⟨{3}, singleton_three_mem_shiftedFamilyS hξ0 hξ⟩, zeroSpaceTau {3}⟩⟩

/-- At `ξ = 0`, `SpaceXi 0` is empty. -/
theorem isEmpty_spaceXi_zero : IsEmpty (SpaceXi 0) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨σ, hσ, _⟩ := p.1.2
  have h0 : (0 : Ordinal.{0}) = ((0 : ℕ) : Ordinal.{0}) := by simp
  rw [h0, mem_familyS_natCast_iff] at hσ
  have hpos := hσ.1.card_pos
  have hle := hσ.2
  omega

/-! ### 3. Lower Bound `trasdim(X_ξ) ≥ ξ` (Theorem 3.1) -/

/-- **Theorem 3.1** (`arXiv:2007.07416v4`, §3.2): for every countable ordinal `ξ < ω₁`,
`ξ ≤ Metric.trasdim (SpaceXi ξ)`. -/
theorem le_trasdim_spaceXi {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    (ξ : WithTop Ordinal.{0}) ≤ Metric.trasdim (SpaceXi ξ) := by
  have hsub : shiftedFamilyS ξ ⊆ Metric.trasdimTwoFamily (SpaceXi ξ) := by
    intro τ hτ
    have hmem := mem_trasdimTwoFamily_spaceTau hτ
    have hiso := isometry_familySpaceSigma (shiftedFamilyS ξ) ⟨τ, hτ⟩
    have himg := hiso.trasdimTwoFamilySet_subset Set.univ
    rw [← Metric.trasdimTwoFamily_def] at himg
    exact Metric.trasdimTwoFamilySet_mono_set (Set.subset_univ _) (himg hmem)
  calc (ξ : WithTop Ordinal.{0})
      = Borst.ord (shiftedFamilyS ξ) := (ord_shiftedFamilyS hξ).symm
    _ ≤ Borst.ord (Metric.trasdimTwoFamily (SpaceXi ξ)) := Borst.ord_mono hsub
    _ = Metric.trasdim (SpaceXi ξ) := (Metric.trasdim_eq_ord_trasdimTwoFamily (SpaceXi ξ)).symm

/-! ### 4. Upper Bound `coasdim(X_ξ) ≤ ξ` (Theorem 3.2) -/

private lemma hasAsymptoticDimLE_spaceTau_of_card_le {n : ℕ} {τ : Finset ℕ} (hcard : τ.card ≤ n) :
    @CoarseSpace.HasAsymptoticDimLE n (SpaceTau τ)
      (CoarseSpace.ofPseudoMetricSpace (SpaceTau τ)) := by
  rcases Nat.eq_zero_or_pos τ.card with h0 | hd
  · have hsub : Subsingleton (SpaceTau τ) := ⟨fun x y ↦ Subtype.ext (funext fun j ↦
      Fin.elim0 (h0 ▸ j))⟩
    rw [CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring]
    intro r _
    refine ⟨0, le_rfl, fun i ↦ if i = 0 then {Set.univ} else ∅, ?_, ?_, ?_⟩
    · rintro i _ hU x _ y _
      dsimp only at hU
      split_ifs at hU with hi0
      · simp at hU; rw [Subsingleton.elim x y, dist_self]
      · simp at hU
    · rintro i _ hU₁ _ hU₂ hne
      dsimp only at hU₁ hU₂
      split_ifs at hU₁ hU₂ with hi0
      · simp at hU₁ hU₂; exact absurd (hU₁.trans hU₂.symm) hne
      · simp at hU₁
    · rw [Metric.isCoverFamily_iff_univ_subset_iUnion]
      intro x _
      exact Set.mem_iUnion.mpr ⟨⟨Set.univ, Set.mem_iUnion.mpr ⟨0, by simp⟩⟩, Set.mem_univ x⟩
  · let k₀ : ℕ := tauExp τ ⟨0, hd⟩
    let c : ℝ := (2 : ℝ) ^ k₀
    have hc : 0 < c := by positivity
    let φ : SpaceTau τ → (Fin τ.card → ℤ) := fun x j ↦ x.1 j / (2 ^ k₀ : ℤ)
    have hφ_dist : ∀ x y : SpaceTau τ, dist x y = c * dist (φ x) (φ y) := by
      intro x y
      rw [Subtype.dist_eq]
      have hdiv_x : ∀ j, x.1 j = (2 ^ k₀ : ℤ) * φ x j := fun j ↦
        (Int.mul_ediv_cancel' (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd x.2 j)).symm
      have hdiv_y : ∀ j, y.1 j = (2 ^ k₀ : ℤ) * φ y j := fun j ↦
        (Int.mul_ediv_cancel' (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd y.2 j)).symm
      refine le_antisymm ?_ ?_
      · refine (dist_pi_le_iff (mul_nonneg hc.le dist_nonneg)).mpr fun j ↦ ?_
        have hle := dist_le_pi_dist (φ x) (φ y) j
        rw [Int.dist_eq] at hle
        rw [hdiv_x j, hdiv_y j, Int.dist_eq]
        have hsub : |((2 ^ k₀ * φ x j : ℤ) : ℝ) - ((2 ^ k₀ * φ y j : ℤ) : ℝ)| =
            c * |(φ x j : ℝ) - (φ y j : ℝ)| := by
          have heq : ((2 ^ k₀ * φ x j : ℤ) : ℝ) - ((2 ^ k₀ * φ y j : ℤ) : ℝ) =
              c * ((φ x j : ℝ) - (φ y j : ℝ)) := by dsimp only [c]; push_cast; ring
          rw [heq, abs_mul, abs_of_pos hc]
        rw [hsub]
        exact mul_le_mul_of_nonneg_left hle hc.le
      · rw [← le_div_iff₀' hc]
        refine (dist_pi_le_iff (div_nonneg dist_nonneg hc.le)).mpr fun j ↦ ?_
        rw [le_div_iff₀' hc]
        have hj := dist_le_pi_dist x.1 y.1 j
        rw [hdiv_x j, hdiv_y j, Int.dist_eq] at hj
        rw [Int.dist_eq]
        have hsub : |((2 ^ k₀ * φ x j : ℤ) : ℝ) - ((2 ^ k₀ * φ y j : ℤ) : ℝ)| =
            c * |(φ x j : ℝ) - (φ y j : ℝ)| := by
          have heq : ((2 ^ k₀ * φ x j : ℤ) : ℝ) - ((2 ^ k₀ * φ y j : ℤ) : ℝ) =
              c * ((φ x j : ℝ) - (φ y j : ℝ)) := by dsimp only [c]; push_cast; ring
          rw [heq, abs_mul, abs_of_pos hc]
        rwa [hsub] at hj
    have hcoas : Metric.HasCoasdimLE (n : Ordinal.{0}) (Fin τ.card → ℤ) :=
      (Metric.coasdim_le_coe_iff.mp (Metric.coasdim_pi_int τ.card).le).mono (Nat.cast_le.mpr hcard)
    have hpi := Metric.hasCoasdimLE_natCast_iff_hasAsymptoticDimLE.mp hcoas
    rw [CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring] at hpi ⊢
    intro r hr
    obtain ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ := hpi (r / c) (div_pos hr hc)
    refine ⟨c * D, mul_nonneg hc.le hD, fun i ↦ (fun U ↦ φ ⁻¹' U) '' 𝒰 i, ?_, ?_, ?_⟩
    · rintro i _ ⟨U, hU, rfl⟩ x hx y hy
      rw [hφ_dist x y]
      exact mul_le_mul_of_nonneg_left (hBdd i U hU (φ x) hx (φ y) hy) hc.le
    · rintro i _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne x hx y hy
      have hneU : U₁ ≠ U₂ := fun h ↦ hne (congrArg (fun U ↦ φ ⁻¹' U) h)
      rw [hφ_dist x y, ← div_lt_iff₀' hc]
      exact hDisj i hU₁ hU₂ hneU (φ x) hx (φ y) hy
    · rw [Metric.isCoverFamily_iff_univ_subset_iUnion] at hCov ⊢
      intro x _
      obtain ⟨⟨U, hU⟩, hxU⟩ := Set.mem_iUnion.mp (hCov (Set.mem_univ (φ x)))
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
      exact Set.mem_iUnion.mpr ⟨⟨φ ⁻¹' U, Set.mem_iUnion.mpr ⟨i, ⟨U, hi, rfl⟩⟩⟩, hxU⟩

private lemma hasCoasdimLE_spaceXi_nat (n : ℕ) :
    Metric.HasCoasdimLE (n : Ordinal.{0}) (SpaceXi (n : Ordinal.{0})) := by
  rw [Metric.hasCoasdimLE_natCast_iff_hasAsymptoticDimLE]
  let Y : shiftedFamilyS (n : Ordinal.{0}) → Set (SpaceXi (n : Ordinal.{0})) :=
    fun τ ↦ Set.range (fun x : SpaceTau τ.1 ↦ (⟨τ, x⟩ : SpaceXi (n : Ordinal.{0})))
  have hCovY : (⋃ τ, Y τ) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true, Y]
    exact ⟨p.1, p.2, rfl⟩
  have hcard_tau : ∀ τ : shiftedFamilyS (n : Ordinal.{0}), τ.1.card ≤ n := by
    intro τ
    obtain ⟨σ, hσ, hστ⟩ := τ.2
    rw [mem_familyS_natCast_iff] at hσ
    rw [← hστ]
    exact Finset.card_image_le.trans hσ.2
  refine CoarseSpace.hasAsymptoticDimLE_of_separated_union hCovY n fun r hr ↦ ?_
  classical
  let Y₀ : Set (SpaceXi (n : Ordinal.{0})) :=
    ⋃ (τ : shiftedFamilyS (n : Ordinal.{0})) (_ : tauSepScale τ.1 ≤ r), Y τ
  have hY₀ : @CoarseSpace.HasAsymptoticDimLESet (SpaceXi (n : Ordinal.{0}))
      (CoarseSpace.ofPseudoMetricSpace (SpaceXi (n : Ordinal.{0}))) n Y₀ := by
    let F_fin : Finset (Finset ℕ) := (Finset.Iic ⌊r⌋₊).powerset.filter (fun τ ↦ tauSepScale τ ≤ r)
    have hY₀_eq : Y₀ = ⋃ τ ∈ F_fin,
        if hτ : τ ∈ shiftedFamilyS (n : Ordinal.{0}) then Y ⟨τ, hτ⟩ else ∅ := by
      ext p; simp only [Y₀, Set.mem_iUnion, exists_prop, F_fin, Finset.mem_filter,
        Finset.mem_powerset]
      constructor
      · rintro ⟨τ, hle, hp⟩
        refine ⟨τ.1, ⟨fun x hx ↦ ?_, hle⟩, ?_⟩
        · rw [Finset.mem_Iic]
          have hx_sup : x ≤ τ.1.sup id := Finset.le_sup (f := id) hx
          have hpow1 : (x : ℝ) ≤ (2 : ℝ) ^ x := by
            exact_mod_cast (Nat.lt_two_pow_self (n := x)).le
          have hpow2 : (2 : ℝ) ^ x ≤ tauSepScale τ.1 :=
            pow_le_pow_right₀ (by norm_num) hx_sup
          exact Nat.le_floor (hpow1.trans (hpow2.trans hle))
        · simp only [τ.2, ↓reduceDIte]; exact hp
      · rintro ⟨τ, ⟨_, hle⟩, hp⟩
        by_cases hτ : τ ∈ shiftedFamilyS (n : Ordinal.{0})
        · simp only [hτ, ↓reduceDIte] at hp
          exact ⟨⟨τ, hτ⟩, hle, hp⟩
        · simp only [hτ, ↓reduceDIte, Set.mem_empty_iff_false] at hp
    rw [hY₀_eq]
    induction F_fin using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      rw [← Metric.hasCoasdimLESet_natCast_iff_hasAsymptoticDimLESet]
      exact Metric.hasCoasdimLESet_empty _
    | insert τ s hτs ih =>
      rw [Finset.set_biUnion_insert, ← Metric.hasCoasdimLESet_natCast_iff_hasAsymptoticDimLESet,
        ← Metric.coasdimSet_le_coe_iff, Metric.coasdimSet_union, max_le_iff]
      refine ⟨?_, ?_⟩
      · split_ifs with hτ
        · rw [Metric.coasdimSet_le_coe_iff]
          have hY_img : Y ⟨τ, hτ⟩ =
              (fun x : SpaceTau τ ↦ (⟨⟨τ, hτ⟩, x⟩ : SpaceXi (n : Ordinal.{0}))) '' Set.univ :=
            Set.image_univ.symm
          have hiso := isometry_familySpaceSigma (shiftedFamilyS (n : Ordinal.{0})) ⟨τ, hτ⟩
          rw [hY_img, hiso.hasCoasdimLESet_image_iff, Metric.hasCoasdimLESet_univ_iff,
            Metric.hasCoasdimLE_natCast_iff_hasAsymptoticDimLE]
          exact hasAsymptoticDimLE_spaceTau_of_card_le (hcard_tau ⟨τ, hτ⟩)
        · simp
      · rw [Metric.coasdimSet_le_coe_iff, Metric.hasCoasdimLESet_natCast_iff_hasAsymptoticDimLESet]
        exact ih
  have hcol_d : ∀ d : ℕ, d ≤ n → ∃ (D : ℝ) (_ : 0 ≤ D)
      (𝒰 : Fin (n + 1) → Set (Set (Fin d → ℤ))),
      Metric.IsBoundedCover D (⋃ i, 𝒰 i) ∧
      (∀ i, Metric.IsScaleDisjointFamily r (𝒰 i)) ∧
      Metric.IsCoverFamily (⋃ i, 𝒰 i) := by
    intro d hd
    have hcoas : Metric.HasCoasdimLE (n : Ordinal.{0}) (Fin d → ℤ) :=
      (Metric.coasdim_le_coe_iff.mp (Metric.coasdim_pi_int d).le).mono (Nat.cast_le.mpr hd)
    have hle := Metric.hasCoasdimLE_natCast_iff_hasAsymptoticDimLE.mp hcoas
    rw [CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring] at hle
    obtain ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ := hle r hr
    exact ⟨D, hD, 𝒰, fun W hW ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hW; hBdd i W hi, hDisj, hCov⟩
  choose D_d hD_d 𝒰_d hBdd_d hDisj_d hCov_d using hcol_d
  have hIic_ne : (Finset.Iic n).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩
  let D_base : ℝ := (Finset.Iic n).sup' hIic_ne (fun d ↦ if hd : d ≤ n then D_d d hd else 0)
  have hD_base_nonneg : 0 ≤ D_base := by
    have h0 : 0 ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.zero_le n)
    have hle := Finset.le_sup' (f := fun d ↦ if hd : d ≤ n then D_d d hd else 0) h0
    simp only [Nat.zero_le, ↓reduceDIte] at hle
    exact (hD_d 0 (Nat.zero_le n)).trans hle
  let D_unif : ℝ := (2 : ℝ) ^ (⌈r⌉₊ + 1) * D_base
  refine ⟨Y₀, hY₀, D_unif, mul_nonneg (by positivity) hD_base_nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · -- Coloring families `𝒰 τ i`
    intro τ i
    have hd_pos : 0 < τ.1.card := shiftedFamilyS_card_pos τ.2
    let k₀ : ℕ := tauExp τ.1 ⟨0, hd_pos⟩
    by_cases hk_big : r < (2 : ℝ) ^ k₀
    · exact if i = 0 then (fun x : SpaceTau τ.1 ↦ ({(⟨τ, x⟩ : SpaceXi (n : Ordinal.{0}))})) ''
        Set.univ else ∅
    · let φ : SpaceTau τ.1 → (Fin τ.1.card → ℤ) := fun x j ↦ x.1 j / (2 ^ k₀ : ℤ)
      exact (fun U : Set (Fin τ.1.card → ℤ) ↦
        (fun x : SpaceTau τ.1 ↦ (⟨τ, x⟩ : SpaceXi (n : Ordinal.{0}))) '' (φ ⁻¹' U)) ''
          𝒰_d τ.1.card (hcard_tau τ) i
  · -- Diameter bound `D_unif`
    intro τ i W hW
    have hd_pos : 0 < τ.1.card := shiftedFamilyS_card_pos τ.2
    let k₀ : ℕ := tauExp τ.1 ⟨0, hd_pos⟩
    dsimp only at hW
    split_ifs at hW with hk_big hi0
    · simp only [Set.mem_image, Set.mem_univ, true_and] at hW
      obtain ⟨x, rfl⟩ := hW
      intro a ha b hb; rw [ha, hb, dist_self]
      exact mul_nonneg (by positivity) hD_base_nonneg
    · simp at hW
    · have hcard_le : τ.1.card ≤ n := hcard_tau τ
      obtain ⟨U, hU, rfl⟩ := hW
      rintro _ ⟨x, hxU, rfl⟩ _ ⟨y, hyU, rfl⟩
      rw [(isometry_familySpaceSigma (shiftedFamilyS (n : Ordinal.{0})) τ).dist_eq]
      have hdiv_x : ∀ j, x.1 j = (2 ^ k₀ : ℤ) * (x.1 j / (2 ^ k₀ : ℤ)) := fun j ↦
        (Int.mul_ediv_cancel' (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd_pos x.2 j)).symm
      have hdiv_y : ∀ j, y.1 j = (2 ^ k₀ : ℤ) * (y.1 j / (2 ^ k₀ : ℤ)) := fun j ↦
        (Int.mul_ediv_cancel' (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd_pos y.2 j)).symm
      have hdist_xy : dist x y ≤ (2 : ℝ) ^ k₀ * D_d τ.1.card hcard_le := by
        rw [Subtype.dist_eq]
        refine (dist_pi_le_iff (mul_nonneg (by positivity) (hD_d _ hcard_le))).mpr fun j ↦ ?_
        have hle := hBdd_d τ.1.card hcard_le U (Set.mem_iUnion.mpr ⟨i, hU⟩)
          (fun j ↦ x.1 j / (2 ^ k₀ : ℤ)) hxU (fun j ↦ y.1 j / (2 ^ k₀ : ℤ)) hyU
        have hj := (dist_le_pi_dist _ _ j).trans hle
        rw [hdiv_x j, hdiv_y j, Int.dist_eq]
        have hsub : |((2 ^ k₀ * (x.1 j / 2 ^ k₀) : ℤ) : ℝ) -
              ((2 ^ k₀ * (y.1 j / 2 ^ k₀) : ℤ) : ℝ)| =
            (2 : ℝ) ^ k₀ * |((x.1 j / 2 ^ k₀ : ℤ) : ℝ) - ((y.1 j / 2 ^ k₀ : ℤ) : ℝ)| := by
          have heq : ((2 ^ k₀ * (x.1 j / 2 ^ k₀) : ℤ) : ℝ) -
                ((2 ^ k₀ * (y.1 j / 2 ^ k₀) : ℤ) : ℝ) =
              (2 : ℝ) ^ k₀ * (((x.1 j / 2 ^ k₀ : ℤ) : ℝ) - ((y.1 j / 2 ^ k₀ : ℤ) : ℝ)) := by
            push_cast; ring
          rw [heq, abs_mul, abs_of_pos (by positivity)]
        rw [hsub]
        exact mul_le_mul_of_nonneg_left hj (by positivity)
      have hk_le : k₀ ≤ ⌈r⌉₊ + 1 := by
        have hpow_le : (2 : ℝ) ^ k₀ ≤ r := not_lt.mp hk_big
        have hk_real : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k₀)).le
        have hceil : k₀ ≤ ⌈r⌉₊ := by
          simpa [Nat.ceil_natCast] using Nat.ceil_mono (hk_real.trans hpow_le)
        exact hceil.trans (Nat.le_add_right _ 1)
      have hpow_bound : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (⌈r⌉₊ + 1) :=
        pow_le_pow_right₀ (by norm_num) hk_le
      have hD_bound : D_d τ.1.card hcard_le ≤ D_base := by
        have hmem : τ.1.card ∈ Finset.Iic n := Finset.mem_Iic.mpr hcard_le
        have hsup := Finset.le_sup' (f := fun d ↦ if hd : d ≤ n then D_d d hd else 0) hmem
        simpa [hcard_le] using hsup
      exact hdist_xy.trans (mul_le_mul hpow_bound hD_bound (hD_d _ hcard_le) (by positivity))
  · -- `r`-disjointness
    intro τ i W₁ hW₁ W₂ hW₂ hne
    have hd_pos : 0 < τ.1.card := shiftedFamilyS_card_pos τ.2
    let k₀ : ℕ := tauExp τ.1 ⟨0, hd_pos⟩
    dsimp only at hW₁ hW₂
    split_ifs at hW₁ hW₂ with hk_big hi0
    · simp only [Set.mem_image, Set.mem_univ, true_and] at hW₁ hW₂
      obtain ⟨x, rfl⟩ := hW₁; obtain ⟨y, rfl⟩ := hW₂
      have hxy : x ≠ y := fun h ↦ hne (by subst h; rfl)
      rintro _ rfl _ rfl
      rw [(isometry_familySpaceSigma (shiftedFamilyS (n : Ordinal.{0})) τ).dist_eq,
        Subtype.dist_eq]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hxy)
      have hdvd := dvd_sub
        (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd_pos x.2 j)
        (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd_pos y.2 j)
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q ≠ 0 := fun hq0 ↦ hj (sub_eq_zero.mp (by rw [hq, hq0, mul_zero]))
      have h1q : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
      have hq_real : ((x.1 j : ℝ) - (y.1 j : ℝ)) = (2 : ℝ) ^ k₀ * (q : ℝ) := by
        exact_mod_cast hq
      have hdist_j : (2 : ℝ) ^ k₀ ≤ dist (x.1 j) (y.1 j) := by
        rw [Int.dist_eq, hq_real, abs_mul, abs_of_pos (by positivity)]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k₀ by positivity]
      exact hk_big.trans_le (hdist_j.trans (dist_le_pi_dist x.1 y.1 j))
    · simp at hW₁
    · have hcard_le : τ.1.card ≤ n := hcard_tau τ
      obtain ⟨U₁, hU₁, rfl⟩ := hW₁; obtain ⟨U₂, hU₂, rfl⟩ := hW₂
      have hneU : U₁ ≠ U₂ := fun h ↦ hne (by subst h; rfl)
      rintro _ ⟨x, hxU₁, rfl⟩ _ ⟨y, hyU₂, rfl⟩
      rw [(isometry_familySpaceSigma (shiftedFamilyS (n : Ordinal.{0})) τ).dist_eq]
      have hdiv_x : ∀ j, x.1 j = (2 ^ k₀ : ℤ) * (x.1 j / (2 ^ k₀ : ℤ)) := fun j ↦
        (Int.mul_ediv_cancel' (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd_pos x.2 j)).symm
      have hdiv_y : ∀ j, y.1 j = (2 ^ k₀ : ℤ) * (y.1 j / (2 ^ k₀ : ℤ)) := fun j ↦
        (Int.mul_ediv_cancel' (two_pow_tauExp_zero_dvd_of_mem_spaceTauSet hd_pos y.2 j)).symm
      have hdisj := hDisj_d τ.1.card hcard_le i hU₁ hU₂ hneU
        (fun j ↦ x.1 j / (2 ^ k₀ : ℤ)) hxU₁ (fun j ↦ y.1 j / (2 ^ k₀ : ℤ)) hyU₂
      have hscale : dist (fun j ↦ x.1 j / (2 ^ k₀ : ℤ)) (fun j ↦ y.1 j / (2 ^ k₀ : ℤ)) ≤
          dist x y := by
        rw [Subtype.dist_eq]
        refine (dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_
        have hj := dist_le_pi_dist x.1 y.1 j
        rw [hdiv_x j, hdiv_y j, Int.dist_eq] at hj
        rw [Int.dist_eq]
        have hsub : |((2 ^ k₀ * (x.1 j / 2 ^ k₀) : ℤ) : ℝ) -
              ((2 ^ k₀ * (y.1 j / 2 ^ k₀) : ℤ) : ℝ)| =
            (2 : ℝ) ^ k₀ * |((x.1 j / 2 ^ k₀ : ℤ) : ℝ) - ((y.1 j / 2 ^ k₀ : ℤ) : ℝ)| := by
          have heq : ((2 ^ k₀ * (x.1 j / 2 ^ k₀) : ℤ) : ℝ) -
                ((2 ^ k₀ * (y.1 j / 2 ^ k₀) : ℤ) : ℝ) =
              (2 : ℝ) ^ k₀ * (((x.1 j / 2 ^ k₀ : ℤ) : ℝ) - ((y.1 j / 2 ^ k₀ : ℤ) : ℝ)) := by
            push_cast; ring
          rw [heq, abs_mul, abs_of_pos (by positivity)]
        rw [hsub] at hj
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
        have hnonneg : 0 ≤ |((x.1 j / 2 ^ k₀ : ℤ) : ℝ) - ((y.1 j / 2 ^ k₀ : ℤ) : ℝ)| :=
          abs_nonneg _
        nlinarith
      exact hdisj.trans_le hscale
  · -- Covering `Y τ \ Y₀`
    intro τ z ⟨hzY, _⟩
    obtain ⟨x, rfl⟩ := hzY
    have hd_pos : 0 < τ.1.card := shiftedFamilyS_card_pos τ.2
    let k₀ : ℕ := tauExp τ.1 ⟨0, hd_pos⟩
    dsimp only
    split_ifs with hk_big
    · refine Set.mem_iUnion.mpr ⟨0, Set.mem_sUnion.mpr ⟨{(⟨τ, x⟩ : SpaceXi (n : Ordinal.{0}))}, ?_,
        Set.mem_singleton _⟩⟩
      simp only [↓reduceIte, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨x, rfl⟩
    · have hcard_le : τ.1.card ≤ n := hcard_tau τ
      have hcov := hCov_d τ.1.card hcard_le
      rw [Metric.isCoverFamily_iff_univ_subset_iUnion] at hcov
      obtain ⟨⟨U, hU⟩, hxU⟩ :=
        Set.mem_iUnion.mp (hcov (Set.mem_univ (fun j ↦ x.1 j / (2 ^ k₀ : ℤ))))
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_sUnion.mpr
        ⟨(fun u : SpaceTau τ.1 ↦ (⟨τ, u⟩ : SpaceXi (n : Ordinal.{0}))) ''
          ((fun u : SpaceTau τ.1 ↦ fun j ↦ u.1 j / (2 ^ k₀ : ℤ)) ⁻¹' U),
          ⟨U, hi, rfl⟩, ⟨x, hxU, rfl⟩⟩⟩
  · -- Pairwise `r`-separation outside `Y₀`
    rintro τ₁ τ₂ hne _ ⟨⟨x, rfl⟩, ha₀⟩ _ ⟨⟨y, rfl⟩, _⟩
    have hgt : r < tauSepScale τ₁.1 := by
      by_contra hle; push Not at hle
      exact ha₀ (Set.mem_iUnion₂.mpr ⟨τ₁, hle, ⟨x, rfl⟩⟩)
    have hdist : tauSepScale τ₁.1 ≤ dist (⟨τ₁, x⟩ : SpaceXi (n : Ordinal.{0})) ⟨τ₂, y⟩ := by
      change tauSepScale τ₁.1 ≤ familySpaceDist ⟨τ₁, x⟩ ⟨τ₂, y⟩
      dsimp only [familySpaceDist]
      rw [dite_eq_right hne]
      exact (le_max_left _ _).trans (le_max_left _ _)
    exact hgt.trans_le hdist

private abbrev SumFamilySpace {ι : Type} (ℱ : ι → Set (Finset ℕ)) : Type :=
  Σ i : ι, FamilySpace (ℱ i)

private noncomputable def sumFamilySpaceDist {ι : Type} [DecidableEq ι] {ℱ : ι → Set (Finset ℕ)}
    (a b : SumFamilySpace ℱ) : ℝ :=
  if h : a.1 = b.1 then dist a.2 (h ▸ b.2)
  else max (max (tauSepScale a.2.1.1) (tauSepScale b.2.1.1))
    (dist (embedTau a.2.1.1 a.2.2) (embedTau b.2.1.1 b.2.2))

private lemma embed_le_sumFamilySpaceDist {ι : Type} [DecidableEq ι] {ℱ : ι → Set (Finset ℕ)}
    (a b : SumFamilySpace ℱ) :
    dist (embedTau a.2.1.1 a.2.2) (embedTau b.2.1.1 b.2.2) ≤ sumFamilySpaceDist a b := by
  dsimp only [sumFamilySpaceDist]
  split_ifs with h
  · rcases a with ⟨i₁, u⟩; rcases b with ⟨i₂, v⟩
    dsimp only at h; subst h
    exact finsuppIntDist_embedTau_le_familySpaceDist u v
  · exact le_max_right _ _

private lemma sumFamilySpaceDist_nonneg {ι : Type} [DecidableEq ι] {ℱ : ι → Set (Finset ℕ)}
    (a b : SumFamilySpace ℱ) : 0 ≤ sumFamilySpaceDist a b :=
  dist_nonneg.trans (embed_le_sumFamilySpaceDist a b)

private noncomputable scoped instance instMetricSpaceSumFamilySpace {ι : Type} [DecidableEq ι]
    (ℱ : ι → Set (Finset ℕ)) : MetricSpace (SumFamilySpace ℱ) where
  dist := sumFamilySpaceDist
  dist_self a := by simp [sumFamilySpaceDist]
  dist_comm a b := by
    dsimp only [sumFamilySpaceDist]
    by_cases h1 : a.1 = b.1
    · rw [dite_eq_left h1, dite_eq_left h1.symm]
      rcases a with ⟨i₁, u⟩; rcases b with ⟨i₂, v⟩
      dsimp only at h1; subst h1; exact dist_comm u v
    · rw [dite_eq_right h1, dite_eq_right (Ne.symm h1),
        max_comm (tauSepScale a.2.1.1) (tauSepScale b.2.1.1), dist_comm]
  dist_triangle a b c := by
    have hsep_left : ∀ (x y z : SumFamilySpace ℱ), x.1 ≠ z.1 →
        tauSepScale x.2.1.1 ≤ sumFamilySpaceDist x y + sumFamilySpaceDist y z := by
      intro x y z hxz
      by_cases hxy : x.1 = y.1
      · have hyz : y.1 ≠ z.1 := fun hyz ↦ hxz (hxy.trans hyz)
        rcases x with ⟨i₁, u⟩; rcases y with ⟨i₂, v⟩
        dsimp only at hxy; subst hxy
        by_cases huv : u.1 = v.1
        · have htau : tauSepScale u.1.1 = tauSepScale v.1.1 :=
            congrArg (fun τ : ℱ i₁ ↦ tauSepScale τ.1) huv
          have hstep : tauSepScale v.1.1 ≤ sumFamilySpaceDist ⟨i₁, v⟩ z := by
            dsimp only [sumFamilySpaceDist]; rw [dite_eq_right hyz]
            exact (le_max_left (tauSepScale v.1.1) (tauSepScale z.2.1.1)).trans (le_max_left _ _)
          linarith [sumFamilySpaceDist_nonneg ⟨i₁, u⟩ ⟨i₁, v⟩]
        · have hstep : tauSepScale u.1.1 ≤ sumFamilySpaceDist ⟨i₁, u⟩ ⟨i₁, v⟩ := by
            dsimp only [sumFamilySpaceDist]; rw [dite_eq_left rfl]
            change tauSepScale u.1.1 ≤ familySpaceDist u v
            dsimp only [familySpaceDist]; rw [dite_eq_right huv]
            exact (le_max_left (tauSepScale u.1.1) (tauSepScale v.1.1)).trans (le_max_left _ _)
          linarith [sumFamilySpaceDist_nonneg ⟨i₁, v⟩ z]
      · have hstep : tauSepScale x.2.1.1 ≤ sumFamilySpaceDist x y := by
          dsimp only [sumFamilySpaceDist]; rw [dite_eq_right hxy]
          exact (le_max_left (tauSepScale x.2.1.1) (tauSepScale y.2.1.1)).trans (le_max_left _ _)
        linarith [sumFamilySpaceDist_nonneg y z]
    by_cases hac : a.1 = c.1
    · by_cases hab : a.1 = b.1
      · rcases a with ⟨i₁, u⟩; rcases b with ⟨i₂, v⟩; rcases c with ⟨i₃, w⟩
        dsimp only at hac hab; subst hac; subst hab
        simp only [sumFamilySpaceDist, ↓reduceDIte]
        exact dist_triangle u v w
      · have hbc : b.1 ≠ c.1 := fun h ↦ hab (hac.trans h.symm)
        dsimp only [sumFamilySpaceDist]
        rw [dite_eq_left hac, dite_eq_right hab, dite_eq_right hbc]
        rcases a with ⟨i₁, u⟩; rcases c with ⟨i₃, w⟩
        dsimp only at hac; subst hac
        have hstep : familySpaceDist u w ≤
            max (max (tauSepScale u.1.1) (tauSepScale w.1.1))
              (dist (embedTau u.1.1 u.2) (embedTau w.1.1 w.2)) := by
          dsimp only [familySpaceDist]
          by_cases huw : u.1 = w.1
          · rw [dite_eq_left huw]
            rcases u with ⟨τ₁, x⟩; rcases w with ⟨τ₃, z⟩
            dsimp only at huw; subst huw
            rw [((isometry_embedTau τ₁.1).dist_eq x z).symm]
            exact le_max_right _ _
          · rw [dite_eq_right huw]
        have h1 : tauSepScale u.1.1 ≤
            max (max (tauSepScale u.1.1) (tauSepScale b.2.1.1))
              (dist (embedTau u.1.1 u.2) (embedTau b.2.1.1 b.2.2)) :=
          (le_max_left (tauSepScale u.1.1) (tauSepScale b.2.1.1)).trans (le_max_left _ _)
        have h2 : tauSepScale w.1.1 ≤
            max (max (tauSepScale b.2.1.1) (tauSepScale w.1.1))
              (dist (embedTau b.2.1.1 b.2.2) (embedTau w.1.1 w.2)) :=
          (le_max_right (tauSepScale b.2.1.1) (tauSepScale w.1.1)).trans (le_max_left _ _)
        have h3 : dist (embedTau u.1.1 u.2) (embedTau w.1.1 w.2) ≤
            max (max (tauSepScale u.1.1) (tauSepScale b.2.1.1))
              (dist (embedTau u.1.1 u.2) (embedTau b.2.1.1 b.2.2)) +
            max (max (tauSepScale b.2.1.1) (tauSepScale w.1.1))
              (dist (embedTau b.2.1.1 b.2.2) (embedTau w.1.1 w.2)) :=
          (dist_triangle _ (embedTau b.2.1.1 b.2.2) _).trans
            (add_le_add (le_max_right _ _) (le_max_right _ _))
        have hmax_le : max (tauSepScale u.1.1) (tauSepScale w.1.1) ≤
            max (max (tauSepScale u.1.1) (tauSepScale b.2.1.1))
              (dist (embedTau u.1.1 u.2) (embedTau b.2.1.1 b.2.2)) +
            max (max (tauSepScale b.2.1.1) (tauSepScale w.1.1))
              (dist (embedTau b.2.1.1 b.2.2) (embedTau w.1.1 w.2)) := by
          refine max_le ?_ ?_
          · have hbc_eq : sumFamilySpaceDist b ⟨i₁, w⟩ =
                max (max (tauSepScale b.2.1.1) (tauSepScale w.1.1))
                  (dist (embedTau b.2.1.1 b.2.2) (embedTau w.1.1 w.2)) := by
              dsimp only [sumFamilySpaceDist]; exact dite_eq_right hbc
            linarith [sumFamilySpaceDist_nonneg b ⟨i₁, w⟩, hbc_eq]
          · have hab_eq : sumFamilySpaceDist ⟨i₁, u⟩ b =
                max (max (tauSepScale u.1.1) (tauSepScale b.2.1.1))
                  (dist (embedTau u.1.1 u.2) (embedTau b.2.1.1 b.2.2)) := by
              dsimp only [sumFamilySpaceDist]; exact dite_eq_right hab
            linarith [sumFamilySpaceDist_nonneg ⟨i₁, u⟩ b, hab_eq]
        dsimp only
        exact hstep.trans (max_le hmax_le h3)
    · have hleft : sumFamilySpaceDist a c =
          max (max (tauSepScale a.2.1.1) (tauSepScale c.2.1.1))
            (dist (embedTau a.2.1.1 a.2.2) (embedTau c.2.1.1 c.2.2)) := by
        dsimp only [sumFamilySpaceDist]; exact dite_eq_right hac
      rw [hleft]
      refine max_le (max_le (hsep_left a b c hac) ?_) ?_
      · have hcomm : sumFamilySpaceDist c b + sumFamilySpaceDist b a =
            sumFamilySpaceDist a b + sumFamilySpaceDist b c := by
          have h1 : sumFamilySpaceDist c b = sumFamilySpaceDist b c := by
            dsimp only [sumFamilySpaceDist]
            by_cases hcb : c.1 = b.1
            · rw [dite_eq_left hcb, dite_eq_left hcb.symm]
              rcases c with ⟨i₃, w⟩; rcases b with ⟨i₂, v⟩; dsimp only at hcb; subst hcb
              exact dist_comm w v
            · rw [dite_eq_right hcb, dite_eq_right (Ne.symm hcb),
                max_comm (tauSepScale c.2.1.1) (tauSepScale b.2.1.1), dist_comm]
          have h2 : sumFamilySpaceDist b a = sumFamilySpaceDist a b := by
            dsimp only [sumFamilySpaceDist]
            by_cases hba : b.1 = a.1
            · rw [dite_eq_left hba, dite_eq_left hba.symm]
              rcases b with ⟨i₂, v⟩; rcases a with ⟨i₁, u⟩; dsimp only at hba; subst hba
              exact dist_comm v u
            · rw [dite_eq_right hba, dite_eq_right (Ne.symm hba),
                max_comm (tauSepScale b.2.1.1) (tauSepScale a.2.1.1), dist_comm]
          linarith
        exact (hsep_left c b a (Ne.symm hac)).trans_eq hcomm
      · exact (dist_triangle _ (embedTau b.2.1.1 b.2.2) _).trans
          (add_le_add (embed_le_sumFamilySpaceDist a b)
            (embed_le_sumFamilySpaceDist b c))
  edist_dist a b := by simp [ENNReal.ofReal_eq_coe_nnreal, sumFamilySpaceDist_nonneg]
  eq_of_dist_eq_zero {a b} h := by
    dsimp only [sumFamilySpaceDist] at h
    split_ifs at h with hi
    · rcases a with ⟨i₁, u⟩; rcases b with ⟨i₂, v⟩
      dsimp only at hi; subst hi
      exact Sigma.ext rfl (heq_of_eq (eq_of_dist_eq_zero h))
    · have hpos : 0 < max (max (tauSepScale a.2.1.1) (tauSepScale b.2.1.1))
          (dist (embedTau a.2.1.1 a.2.2) (embedTau b.2.1.1 b.2.2)) :=
        lt_of_lt_of_le (tauSepScale_pos a.2.1.1)
          ((le_max_left _ _).trans (le_max_left _ _))
      linarith

private lemma isometry_sumFamilySpaceSigma {ι : Type} [DecidableEq ι]
    (ℱ : ι → Set (Finset ℕ)) (i : ι) :
    Isometry (fun u : FamilySpace (ℱ i) ↦ (⟨i, u⟩ : SumFamilySpace ℱ)) :=
  Isometry.of_dist_eq fun u v ↦ by
    change sumFamilySpaceDist ⟨i, u⟩ ⟨i, v⟩ = dist u v
    simp [sumFamilySpaceDist]

private lemma hasCoasdimLE_sumFamilySpace_fin {m : ℕ} {ℱ : Fin (m + 1) → Set (Finset ℕ)}
    {β : Ordinal.{0}} (h : ∀ j : Fin (m + 1), Metric.HasCoasdimLE β (FamilySpace (ℱ j))) :
    Metric.HasCoasdimLE β (SumFamilySpace ℱ) := by
  rw [Metric.hasCoasdimLE_def]
  have huniv : (Set.univ : Set (SumFamilySpace ℱ)) =
      ⋃ j ∈ (Finset.univ : Finset (Fin (m + 1))),
        Set.range (fun u : FamilySpace (ℱ j) ↦ (⟨j, u⟩ : SumFamilySpace ℱ)) := by
    ext p
    simp only [Finset.mem_univ, Set.mem_iUnion, Set.mem_range, exists_prop, true_and]
    exact ⟨fun _ ↦ ⟨p.1, p.2, rfl⟩, fun _ ↦ Set.mem_univ p⟩
  rw [huniv]
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => simp
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert]
    have hPiece : Metric.HasCoasdimLESet
        (Set.range (fun u : FamilySpace (ℱ j) ↦ (⟨j, u⟩ : SumFamilySpace ℱ))) β := by
      rw [← Set.image_univ]
      exact (isometry_sumFamilySpaceSigma ℱ j).hasCoasdimLESet_image_iff.mpr (h j)
    simpa only [max_self] using hPiece.union ih

/-- **Theorem 3.2** (`arXiv:2007.07416v4`, §3.2): for every countable ordinal `ξ < ω₁`,
`SpaceXi ξ` has complementary-finite asymptotic dimension at most `ξ`. -/
theorem hasCoasdimLE_spaceXi {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    Metric.HasCoasdimLE ξ (SpaceXi ξ) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rcases lt_or_ge ξ ω with hfin | hinf
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
      exact hasCoasdimLE_spaceXi_nat n
    · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
        (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
      have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ := Ordinal.limitPart_add_natPart ξ
      have hγlt : Ordinal.limitPart ξ < ω₁ := (Ordinal.limitPart_le ξ).trans_lt hξ
      let γ := Ordinal.limitPart ξ
      let n := Ordinal.natPart ξ
      have hξ_eq : γ + n = ξ := hdecomp
      rw [← hξ_eq, Metric.hasCoasdimLE_def, Metric.hasCoasdimLESet_def]
      have hnat_γn : Ordinal.natPart (γ + (n : Ordinal.{0})) = n := by
        rw [Ordinal.natPart_add_natCast, (Ordinal.natPart_eq_zero_iff γ).mpr (Or.inr hlim),
          zero_add]
      have hlim_γn : Ordinal.limitPart (γ + (n : Ordinal.{0})) = γ := by
        rw [Ordinal.limitPart_add_natCast]
        have h := Ordinal.limitPart_add_natPart γ
        rwa [(Ordinal.natPart_eq_zero_iff γ).mpr (Or.inr hlim), Nat.cast_zero, add_zero] at h
      intro r hr
      let rNat : ℕ := ⌈r⌉₊ + 1
      have hr_pow : r < (2 : ℝ) ^ rNat := by
        have h1 : r ≤ (rNat : ℝ) :=
          (Nat.le_ceil r).trans (by exact_mod_cast Nat.le_add_right ⌈r⌉₊ 1)
        have h2 : (rNat : ℝ) < (2 : ℝ) ^ rNat := by exact_mod_cast Nat.lt_two_pow_self (n := rNat)
        exact h1.trans_lt h2
      obtain ⟨p, hp_ge, hcol⟩ := Metric.exists_pow_bounded_defect_int_coloring n rNat
      have hr_le_p : rNat ≤ p := (Nat.lt_two_pow_self (n := rNat)).le.trans hp_ge
      have hp_pow : r < (2 : ℝ) ^ p :=
        hr_pow.trans_le (pow_le_pow_right₀ (by norm_num) hr_le_p)
      let T_p : Set (Finset ℕ) :=
        {τ ∈ shiftedFamilyS (γ + n) | n + 2 ≤ τ.card ∧ p + 2 ≤ nthOrMax τ n}
      let K_p : Set (Finset ℕ) := shiftedFamilyS (γ + n) \ T_p
      have hsub_Zp : ∀ (τ : shiftedFamilyS (γ + n)), τ.1 ∈ T_p →
          spaceTauSet τ.1 ⊆
            {x : Fin τ.1.card → ℤ | {j : Fin τ.1.card | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard ≤ n} := by
        intro τ hτT x hx
        have hn_lt : n < τ.1.card := by have := hτT.2.1; omega
        have hnth_eq : nthOrMax τ.1 n = tauElem τ.1 ⟨n, hn_lt⟩ :=
          nthOrMax_eq_orderEmbOfFin (shiftedFamilyS_nonempty τ.2) n hn_lt
        have hp_le_exp : p ≤ tauExp τ.1 ⟨n, hn_lt⟩ := by
          have h1 := hτT.2.2; rw [hnth_eq] at h1; rw [tauExp_def]; omega
        have hdvd_pow : ((2 ^ p : ℤ) ∣ (2 ^ (tauExp τ.1 ⟨n, hn_lt⟩) : ℤ)) :=
          pow_dvd_pow 2 hp_le_exp
        have hsub_bad : {j : Fin τ.1.card | ¬ ((2 ^ p : ℤ) ∣ x j)} ⊆
            (Finset.univ.filter fun j : Fin τ.1.card ↦
              ¬ ((2 ^ (tauExp τ.1 ⟨n, hn_lt⟩) : ℤ) ∣ x j) : Set (Fin τ.1.card)) := by
          intro j hj
          simp only [Set.mem_ofPred_eq] at hj
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ j, fun hmem ↦ hj (hdvd_pow.trans hmem)⟩
        calc {j : Fin τ.1.card | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard
            ≤ (Finset.univ.filter fun j : Fin τ.1.card ↦
                ¬ ((2 ^ (tauExp τ.1 ⟨n, hn_lt⟩) : ℤ) ∣ x j) : Set (Fin τ.1.card)).ncard :=
              Set.ncard_le_ncard hsub_bad (Set.toFinite _)
          _ = (Finset.univ.filter fun j : Fin τ.1.card ↦
                ¬ ((2 ^ (tauExp τ.1 ⟨n, hn_lt⟩) : ℤ) ∣ x j)).card :=
              Set.ncard_coe_finset _
          _ ≤ n := hx ⟨n, hn_lt⟩
      let colOfTau : ∀ τ : shiftedFamilyS (γ + n), τ.1 ∈ T_p →
          Fin (n + 1) → Set (Set (SpaceXi (γ + n))) := fun τ hτT ↦
        let emb : SpaceTau τ.1 →
            ↥{x : Fin τ.1.card → ℤ | {j : Fin τ.1.card | ¬ ((2 ^ p : ℤ) ∣ x j)}.ncard ≤ n} :=
          fun x ↦ ⟨x.1, hsub_Zp τ hτT x.2⟩
        let 𝒰_raw := Classical.choose (hcol τ.1.card)
        fun i ↦ (fun U ↦
          (fun x : SpaceTau τ.1 ↦ (⟨τ, x⟩ : SpaceXi (γ + n))) '' (emb ⁻¹' U)) '' 𝒰_raw i
      rw [hnat_γn]
      let 𝒰 : Fin (n + 1) → Set (Set (SpaceXi (γ + (n : Ordinal.{0})))) := fun i ↦
        ⋃ (τ : shiftedFamilyS (γ + n)) (hτT : τ.1 ∈ T_p), colOfTau τ hτT i
      refine ⟨(2 : ℝ) ^ p, by positivity, 𝒰, fun _ _ _ ↦ Set.subset_univ _, ?_, ?_, ?_⟩
      · intro i W hW
        simp only [𝒰, Set.mem_iUnion] at hW
        obtain ⟨τ, hτT, U, hU, rfl⟩ := hW
        have hraw := (Classical.choose_spec (hcol τ.1.card)).1 i U hU
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [(isometry_familySpaceSigma (shiftedFamilyS (γ + n)) τ).dist_eq, Subtype.dist_eq]
        exact hraw ⟨a.1, _⟩ ha ⟨b.1, _⟩ hb
      · intro i W₁ hW₁ W₂ hW₂ hne
        simp only [𝒰, Set.mem_iUnion] at hW₁ hW₂
        obtain ⟨τ₁, hτ₁T, U₁, hU₁, rfl⟩ := hW₁
        obtain ⟨τ₂, hτ₂T, U₂, hU₂, rfl⟩ := hW₂
        by_cases hτeq : τ₁ = τ₂
        · subst hτeq
          have hneU : U₁ ≠ U₂ := fun h ↦ hne (by subst h; rfl)
          have hraw := (Classical.choose_spec (hcol τ₁.1.card)).2.1 i hU₁ hU₂ hneU
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          rw [(isometry_familySpaceSigma (shiftedFamilyS (γ + n)) τ₁).dist_eq, Subtype.dist_eq]
          exact hr_pow.trans (hraw ⟨a.1, _⟩ ha ⟨b.1, _⟩ hb)
        · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
          have hn_lt : n < τ₁.1.card := by have := hτ₁T.2.1; omega
          have hnth_le : nthOrMax τ₁.1 n ≤ τ₁.1.sup id :=
            Finset.le_sup (f := id) (nthOrMax_mem (shiftedFamilyS_nonempty τ₁.2) n)
          have hp_le_sup : p + 2 ≤ τ₁.1.sup id := hτ₁T.2.2.trans hnth_le
          have hscale_gt : r < tauSepScale τ₁.1 := by
            have h1 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h2 : (2 : ℝ) ^ (p + 2) ≤ tauSepScale τ₁.1 :=
              pow_le_pow_right₀ (by norm_num) hp_le_sup
            exact hp_pow.trans_le (h1.trans h2)
          have hdist_ge : tauSepScale τ₁.1 ≤
              dist (⟨τ₁, a⟩ : SpaceXi (γ + n)) ⟨τ₂, b⟩ := by
            change tauSepScale τ₁.1 ≤ familySpaceDist ⟨τ₁, a⟩ ⟨τ₂, b⟩
            dsimp only [familySpaceDist]
            rw [dite_eq_right hτeq]
            exact (le_max_left _ _).trans (le_max_left _ _)
          exact hscale_gt.trans_le hdist_ge
      · dsimp only
        have hγ_ne : γ ≠ 0 := hlim.ne_bot
        rw [hlim_γn, ite_eq_right hγ_ne]
        let η : Fin (p + 1) → Ordinal.{0} := fun j ↦
          fundamentalSeq γ ⟨j.1 + 1, Nat.succ_pos j.1⟩ +
            ((j.1 + 1 : ℕ) : Ordinal.{0}) + (n : Ordinal.{0}) + 1
        have hη_lt_γ : ∀ j : Fin (p + 1), η j < γ := fun j ↦ by
          dsimp only [η]
          have h1 := IsSuccLimit.add_natCast_lt hlim
            (fundamentalSeq_add_lt hlim hγlt ⟨j.1 + 1, Nat.succ_pos j.1⟩) (n + 1)
          simpa [add_assoc, Nat.cast_add_one] using h1
        let jLast : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
        have hη_mono : Monotone η := fun j₁ j₂ hj ↦ by
          dsimp only [η]
          have h1 := (fundamentalSeq_add_strictMono γ).monotone
            (show (⟨j₁.1 + 1, Nat.succ_pos j₁.1⟩ : ℕ+) ≤ ⟨j₂.1 + 1, Nat.succ_pos j₂.1⟩ from
              Subtype.mk_le_mk.mpr (Nat.add_le_add_right hj 1))
          exact add_le_add_left (add_le_add_left h1 (n : Ordinal.{0})) 1
        refine ⟨η jLast, hlim_γn ▸ hη_lt_γ jLast, ?_⟩
        have hKp_mem : ∀ τ ∈ K_p, ∃ j : Fin (p + 1), τ ∈ shiftedFamilyS (η j) := by
          intro τ ⟨hτS, hτnT⟩
          by_cases hcard : τ.card ≤ n + 1
          · obtain ⟨σ, hσ, rfl⟩ := hτS
            have hσ_ne : σ.Nonempty := familyS_nonempty hσ
            have hσ_card : σ.card ≤ n + 1 := by
              rw [Finset.card_image_of_injective _ (fun a b hab ↦
                PNat.coe_inj.1 (Nat.add_right_cancel hab))] at hcard
              exact hcard
            have hσ_mem : σ ∈ familyS (η ⟨0, Nat.succ_pos p⟩) := by
              have hord : η ⟨0, Nat.succ_pos p⟩ =
                  fundamentalSeq γ 1 + ((n + 2 : ℕ) : Ordinal.{0}) := by
                dsimp only [η]
                have h1p : (⟨0 + 1, Nat.succ_pos 0⟩ : ℕ+) = 1 := rfl
                have h1n : ((0 + 1 : ℕ) : Ordinal.{0}) + ((n : Ordinal.{0}) + 1) =
                    ((n + 2 : ℕ) : Ordinal.{0}) := by norm_cast; omega
                rw [h1p, add_assoc, add_assoc, h1n]; rfl
              rw [hord]
              exact remarkadd_prelimit (isSuccPrelimit_fundamentalSeq γ 1)
                (fundamentalSeq_lt_omega_one hγlt 1) hσ_ne (hσ_card.trans (Nat.le_succ (n + 1)))
            exact ⟨⟨0, Nat.succ_pos p⟩, σ, hσ_mem, rfl⟩
          · have hcard_ge : n + 2 ≤ τ.card := by omega
            have hnth_lt : nthOrMax τ n < p + 2 := by
              by_contra hge; push Not at hge
              exact hτnT ⟨hτS, hcard_ge, hge⟩
            have hξ_lt' : γ + (n : Ordinal.{0}) < ω₁ := by rw [hξ_eq]; exact hξ
            obtain ⟨l, _, hτ_sub⟩ :=
              mem_shiftedFamilyS_fundamentalSeq_of_mem hlim.isSuccPrelimit hlim.pos
                hξ_lt' hτS
            have hl_lt : (l : ℕ) - 1 < p + 1 := by omega
            refine ⟨⟨(l : ℕ) - 1, hl_lt⟩, ?_⟩
            have hl_eq : (⟨(l : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = l :=
              Subtype.ext (Nat.sub_add_cancel l.pos)
            have hsub_add : (l : ℕ) - 1 + 1 = (l : ℕ) := Nat.sub_add_cancel l.pos
            dsimp only [η, γ]
            rw [hl_eq, hsub_add]
            exact hτ_sub
        let Z := SumFamilySpace (fun j : Fin (p + 1) ↦ shiftedFamilyS (η j))
        have hZ : Metric.HasCoasdimLE (η jLast) Z :=
          hasCoasdimLE_sumFamilySpace_fin fun j ↦
            (ih (η j) ((hη_lt_γ j).trans_le (le_self_add.trans_eq hξ_eq))
              ((hη_lt_γ j).trans hγlt)).mono (hη_mono (Fin.le_last j))
        choose jOf hjOf using fun τ : K_p ↦ hKp_mem τ.1 τ.2
        let embKp : FamilySpace K_p → Z :=
          fun q ↦ ⟨jOf q.1, ⟨⟨q.1.1, hjOf q.1⟩, q.2⟩⟩
        have hembKp_iso : Isometry embKp := by
          refine Isometry.of_dist_eq fun a b ↦ ?_
          change sumFamilySpaceDist (embKp a) (embKp b) = familySpaceDist a b
          by_cases hab : a.1 = b.1
          · rcases a with ⟨τ₁, x⟩; rcases b with ⟨τ₂, y⟩
            dsimp only at hab; subst hab
            dsimp only [sumFamilySpaceDist, familySpaceDist, embKp]
            rw [dite_eq_left rfl, dite_eq_left rfl]
            change familySpaceDist ⟨⟨τ₁.1, hjOf τ₁⟩, x⟩ ⟨⟨τ₁.1, hjOf τ₁⟩, y⟩ = dist x y
            dsimp only [familySpaceDist]
            rw [dite_eq_left rfl]
          · rcases a with ⟨τ₁, x⟩; rcases b with ⟨τ₂, y⟩
            dsimp only [embKp] at hab ⊢
            by_cases hj_eq : jOf τ₁ = jOf τ₂
            · have hj1 : τ₁.1 ∈ shiftedFamilyS (η (jOf τ₁)) := hjOf τ₁
              have hj2 : τ₂.1 ∈ shiftedFamilyS (η (jOf τ₂)) := hjOf τ₂
              change sumFamilySpaceDist ⟨jOf τ₁, ⟨⟨τ₁.1, hj1⟩, x⟩⟩
                ⟨jOf τ₂, ⟨⟨τ₂.1, hj2⟩, y⟩⟩ = familySpaceDist ⟨τ₁, x⟩ ⟨τ₂, y⟩
              revert hj1 hj2
              generalize jOf τ₁ = j₁ at hj_eq ⊢
              generalize jOf τ₂ = j₂ at hj_eq ⊢
              subst hj_eq
              intro hj1 hj2
              dsimp only [sumFamilySpaceDist, familySpaceDist]
              rw [dite_eq_left rfl, dite_eq_right hab]
              have hτ_ne : (⟨τ₁.1, hj1⟩ : shiftedFamilyS (η j₁)) ≠ ⟨τ₂.1, hj2⟩ :=
                fun heq ↦ hab (Subtype.ext
                  (congrArg (Subtype.val : shiftedFamilyS (η j₁) → Finset ℕ) heq))
              change familySpaceDist ⟨⟨τ₁.1, hj1⟩, x⟩ ⟨⟨τ₂.1, hj2⟩, y⟩ =
                max (max (tauSepScale τ₁.1) (tauSepScale τ₂.1))
                  (dist (embedTau τ₁.1 x) (embedTau τ₂.1 y))
              dsimp only [familySpaceDist]
              rw [dite_eq_right hτ_ne]
            · dsimp only [sumFamilySpaceDist, familySpaceDist]
              rw [dite_eq_right hj_eq, dite_eq_right hab]
        have hKp_space : Metric.HasCoasdimLE (η jLast) (FamilySpace K_p) := by
          rw [Metric.hasCoasdimLE_def, ← hembKp_iso.hasCoasdimLESet_image_iff]
          exact Metric.hasCoasdimLESet_mono_set hZ (Set.subset_univ _)
        let inclKp : FamilySpace K_p → SpaceXi (γ + n) :=
          fun q ↦ ⟨⟨q.1.1, q.1.2.1⟩, q.2⟩
        have hinclKp_iso : Isometry inclKp := isometry_familySpaceMap Set.sdiff_subset
        have hR_sub : Set.univ \ ⋃ i, ⋃₀ (𝒰 i) ⊆ Set.range inclKp := by
          rintro ⟨τ, x⟩ ⟨_, hnot⟩
          by_cases hτT : τ.1 ∈ T_p
          · exfalso; apply hnot
            have hcov := (Classical.choose_spec (hcol τ.1.card)).2.2
            rw [Metric.isCoverFamily_iff_univ_subset_iUnion] at hcov
            let Z_p := {z : Fin τ.1.card → ℤ | {j : Fin τ.1.card | ¬ ((2 ^ p : ℤ) ∣ z j)}.ncard ≤ n}
            obtain ⟨⟨U, hU⟩, hxU⟩ :=
              Set.mem_iUnion.mp (hcov (Set.mem_univ (⟨x.1, hsub_Zp τ hτT x.2⟩ : Z_p)))
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
            let emb : SpaceTau τ.1 → Z_p := fun z ↦ ⟨z.1, hsub_Zp τ hτT z.2⟩
            refine Set.mem_iUnion.mpr ⟨i, Set.mem_sUnion.mpr
              ⟨(fun z : SpaceTau τ.1 ↦ (⟨τ, z⟩ : SpaceXi (γ + n))) '' (emb ⁻¹' U),
                ?_, ⟨x, hxU, rfl⟩⟩⟩
            simp only [𝒰, Set.mem_iUnion]
            exact ⟨τ, hτT, U, hi, rfl⟩
          · exact ⟨⟨⟨τ.1, ⟨τ.2, hτT⟩⟩, x⟩, rfl⟩
        rw [← Set.image_univ] at hR_sub
        exact Metric.hasCoasdimLESet_mono_set
          (hinclKp_iso.hasCoasdimLESet_image_iff.mpr hKp_space) hR_sub

/-- Corollary of `hasCoasdimLE_spaceXi` (**Theorem 3.2**): `Metric.coasdim (SpaceXi ξ) ≤ ξ` for
every countable ordinal `ξ < ω₁`. -/
theorem coasdim_spaceXi_le {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    Metric.coasdim (SpaceXi ξ) ≤
      ((ξ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) :=
  Metric.coasdim_le_coe_iff.mpr (hasCoasdimLE_spaceXi hξ)

/-! ### 5. Exact Dimension Identities (Theorem 3.3, lines `687–689`) -/

/-- **Theorem 3.3** (`arXiv:2007.07416v4`, §3.2, lines `687–689`): for every nonzero
countable ordinal `0 < ξ < ω₁`, `Metric.coasdim (SpaceXi ξ) = ξ` and
`Metric.trasdim (SpaceXi ξ) = ξ`. -/
theorem coasdim_and_trasdim_spaceXi {ξ : Ordinal.{0}} (hξ0 : 0 < ξ) (hξ : ξ < ω₁) :
    Metric.coasdim (SpaceXi ξ) =
      ((ξ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) ∧
    Metric.trasdim (SpaceXi ξ) = (ξ : WithTop Ordinal.{0}) := by
  have hcoas_le : Metric.coasdim (SpaceXi ξ) ≤
      ((ξ : WithTop Ordinal.{0}) : WithBot (WithTop Ordinal.{0})) := coasdim_spaceXi_le hξ
  have htras_le : Metric.trasdim (SpaceXi ξ) ≤ (ξ : WithTop Ordinal.{0}) :=
    (hasCoasdimLE_spaceXi hξ).trasdim_le
  have htras_eq : Metric.trasdim (SpaceXi ξ) = (ξ : WithTop Ordinal.{0}) :=
    le_antisymm htras_le (le_trasdim_spaceXi hξ)
  have htrans := @Metric.trasdim_le_coasdim (SpaceXi ξ) _ (nonempty_spaceXi hξ0 hξ)
  rw [htras_eq] at htrans
  exact ⟨le_antisymm hcoas_le htrans, htras_eq⟩

/-- At `ξ = 0`, `Metric.trasdim (SpaceXi 0) = 0`. -/
theorem trasdim_spaceXi_zero : Metric.trasdim (SpaceXi 0) = 0 :=
  @Metric.trasdim_of_isEmpty (SpaceXi 0) _ isEmpty_spaceXi_zero

/-- At `ξ = 0`, `Metric.coasdim (SpaceXi 0) = ⊥`. -/
theorem coasdim_spaceXi_zero : Metric.coasdim (SpaceXi 0) = ⊥ :=
  @Metric.coasdim_of_isEmpty (SpaceXi 0) _ isEmpty_spaceXi_zero

end Papers.arxiv_2007_07416
