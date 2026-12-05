module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Gates, Robert Kelvey, "Relator
   Games on Groups", arXiv:2011.08915v2, https://arxiv.org/abs/2011.08915v2, DOI:
   https://doi.org/10.5281/zenodo.10939703. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2011_08915.Games

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Relator Achievement Game for Products of Cyclic Groups

Formalizes Section 5 ($\mathrm{REL}$ for Products of Cyclic Groups) of Zachary Gates and Robert
Kelvey, *Relator Games on Groups* (`arXiv:2011.08915v2`), covering the relator achievement game on
$\mathbb{Z}_n \times \mathbb{Z}_m$ with canonical generating set $\{(1, 0), (0, 1)\}$ (represented
multiplicatively on `Multiplicative (ZMod n) × Multiplicative (ZMod m)`).

## Main declarations

* `Papers.arxiv_2011_08915.cyclicProdGenA`, `Papers.arxiv_2011_08915.cyclicProdGenB`,
  `Papers.arxiv_2011_08915.cyclicProdGenSet`: canonical generators $a = (1, 0)$, $b = (0, 1)$,
  and generating set $\{a, b\}$ of $\mathbb{Z}_n \times \mathbb{Z}_m$.
* `Papers.arxiv_2011_08915.closure_cyclicProdGenSet_eq_top`: verification that
  `cyclicProdGenSet n m` generates the full product group.
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_p1`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_p2`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_p2_of_dvd`: winning strategies for
  Player 1 when $n \equiv \pm 1 \pmod m$ and for Player 2 when $n \equiv 0 \pmod m$ ($n, m \ge 3$).
* `Papers.arxiv_2011_08915.dihedralEquivCyclicProd`,
  `Papers.arxiv_2011_08915.dihedralMulCayleyIsoCyclicProd`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_dihedral_iff_cyclicProd`,
  `Papers.arxiv_2011_08915.cyclicProdTwoTwoEquivZModFour`,
  `Papers.arxiv_2011_08915.cyclicProdTwoTwoMulCayleyIsoZModFour`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_zmod_four_p2`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_two_two_p2`: undirected Cayley graph
  isomorphisms $(D_n, \{r, s\}) \cong (\mathbb{Z}_n \times \mathbb{Z}_2, \{(1, 0), (0, 1)\})$ and
  $(\mathbb{Z}_2 \times \mathbb{Z}_2, \{(1, 0), (0, 1)\}) \cong (\mathbb{Z}_4, \{1\})$, together
  with Player 2's winning strategy on $\mathbb{Z}_2 \times \mathbb{Z}_2$.
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_four_p1`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_four_p2`: complete classification of
  $\mathrm{REL}(\mathbb{Z}_n \times \mathbb{Z}_4, \{(1, 0), (0, 1)\})$ for all $n \ge 3$.

## Source correspondence

* Theorem 5.1 (`RelatorGames.tex:1152-1183`). Note that the preamble inequality
  $n \ge m - 1$ holds automatically whenever $n, m \ge 3$ and $n \equiv 0, \pm 1 \pmod m$, so the
  formalized statements require only `3 ≤ n` and `3 ≤ m`.
* Remark 5.2 (`RelatorGames.tex:1248-1251`).
* Proposition 5.3 (`RelatorGames.tex:1254-1272`).

## Implementation notes

In the proof of Proposition 5.3 at `RelatorGames.tex:1271`, when $n = 4k + 2$ and Player 1 opens
with $b$, maintaining $t - s = 2$ reaches the identity at $a^{4k+2} b^{4k+4}$ on turn $8k + 6$,
or on turn $4$ if Player 1 plays $b$ twice; the proposition statement itself holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Canonical Generating Set for `ℤ_n × ℤ_m` -/

section Generators

/-- First canonical generator `a = (1, 0)` of `ℤ_n × ℤ_m`, written multiplicatively. -/
def cyclicProdGenA (n m : ℕ) : Multiplicative (ZMod n) × Multiplicative (ZMod m) :=
  (Multiplicative.ofAdd 1, 1)

/-- Unfolding lemma for `cyclicProdGenA`. -/
lemma cyclicProdGenA_def (n m : ℕ) :
    cyclicProdGenA n m = (Multiplicative.ofAdd 1, 1) := rfl

/-- Second canonical generator `b = (0, 1)` of `ℤ_n × ℤ_m`, written multiplicatively. -/
def cyclicProdGenB (n m : ℕ) : Multiplicative (ZMod n) × Multiplicative (ZMod m) :=
  (1, Multiplicative.ofAdd 1)

/-- Unfolding lemma for `cyclicProdGenB`. -/
lemma cyclicProdGenB_def (n m : ℕ) :
    cyclicProdGenB n m = (1, Multiplicative.ofAdd 1) := rfl

/-- Canonical generating set `{a, b} = {(1, 0), (0, 1)}` of `ℤ_n × ℤ_m`, written
multiplicatively. -/
def cyclicProdGenSet (n m : ℕ) : Set (Multiplicative (ZMod n) × Multiplicative (ZMod m)) :=
  {cyclicProdGenA n m, cyclicProdGenB n m}

/-- Unfolding lemma for `cyclicProdGenSet`. -/
lemma cyclicProdGenSet_def (n m : ℕ) :
    cyclicProdGenSet n m = {cyclicProdGenA n m, cyclicProdGenB n m} := rfl

/-- Membership characterization for `cyclicProdGenSet`. -/
@[simp, grind =]
lemma mem_cyclicProdGenSet {n m : ℕ}
    {g : Multiplicative (ZMod n) × Multiplicative (ZMod m)} :
    g ∈ cyclicProdGenSet n m ↔ g = cyclicProdGenA n m ∨ g = cyclicProdGenB n m := by
  simp [cyclicProdGenSet]

private lemma zpow_cyclicProdGenA (n m : ℕ) (k : ℤ) :
    (cyclicProdGenA n m) ^ k = (Multiplicative.ofAdd (k : ZMod n), 1) := by
  ext
  · change Multiplicative.ofAdd (k • (1 : ZMod n)) = Multiplicative.ofAdd (k : ZMod n)
    simp
  · simp [cyclicProdGenA]

private lemma zpow_cyclicProdGenB (n m : ℕ) (k : ℤ) :
    (cyclicProdGenB n m) ^ k = (1, Multiplicative.ofAdd (k : ZMod m)) := by
  ext
  · simp [cyclicProdGenB]
  · change Multiplicative.ofAdd (k • (1 : ZMod m)) = Multiplicative.ofAdd (k : ZMod m)
    simp

/-- The canonical pair `{a, b}` generates `Multiplicative (ZMod n) × Multiplicative (ZMod m)` for
every `n` and `m`. -/
theorem closure_cyclicProdGenSet_eq_top (n m : ℕ) :
    Subgroup.closure (cyclicProdGenSet n m) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  obtain ⟨kx, hkx⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  obtain ⟨ky, hky⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
  have hx : (x, (1 : Multiplicative (ZMod m))) ∈ Subgroup.closure (cyclicProdGenSet n m) := by
    have hmem : (cyclicProdGenA n m) ^ kx ∈ Subgroup.closure (cyclicProdGenSet n m) :=
      Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) kx
    rwa [zpow_cyclicProdGenA, hkx, ofAdd_toAdd] at hmem
  have hy : ((1 : Multiplicative (ZMod n)), y) ∈ Subgroup.closure (cyclicProdGenSet n m) := by
    have hmem : (cyclicProdGenB n m) ^ ky ∈ Subgroup.closure (cyclicProdGenSet n m) :=
      Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) ky
    rwa [zpow_cyclicProdGenB, hky, ofAdd_toAdd] at hmem
  simpa using Subgroup.mul_mem _ hx hy

/-- For `n, m ≥ 2`, the identity does not belong to `cyclicProdGenSet n m`. -/
lemma one_notMem_cyclicProdGenSet {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (1 : Multiplicative (ZMod n) × Multiplicative (ZMod m)) ∉ cyclicProdGenSet n m := by
  have hn1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hm1 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  rintro (h | h)
  · exact hn1 (Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).1).symm
  · exact hm1 (Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).2).symm

end Generators

/-! ### 2. Diagonal-Ladder Strategy Infrastructure -/

section Ladder

private lemma zmod_intCast_ne_of_lt {k : ℕ} {a b : ℤ} (hlt : a < b) (hdiff : b - a < (k : ℤ)) :
    (a : ZMod k) ≠ (b : ZMod k) := by
  intro heq
  have hsub : ((b - a : ℤ) : ZMod k) = 0 := by
    rw [Int.cast_sub, heq, sub_self]
  set d : ℕ := (b - a).toNat
  have hd_eq : (d : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hd_pos : 0 < d := by omega
  have hd_lt : d < k := by omega
  have hnat : ((d : ℕ) : ZMod k) = 0 := by
    have : ((d : ℤ) : ZMod k) = 0 := hd_eq.symm ▸ hsub
    simpa using this
  have hdvd : k ∣ d := (ZMod.natCast_eq_zero_iff d k).mp hnat
  have hle : k ≤ d := Nat.le_of_dvd hd_pos hdvd
  omega

private lemma zmod_intCast_ne {k : ℕ} {a b : ℤ} (hne : a ≠ b)
    (h1 : a - b < (k : ℤ)) (h2 : b - a < (k : ℤ)) :
    (a : ZMod k) ≠ (b : ZMod k) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact zmod_intCast_ne_of_lt hlt h2
  · exact (zmod_intCast_ne_of_lt hgt h1).symm

private lemma zmod_intCast_eq_of_dvd_sub {k : ℕ} {a b : ℤ} (hdvd : (k : ℤ) ∣ a - b) :
    (a : ZMod k) = (b : ZMod k) := by
  obtain ⟨q, hq⟩ := hdvd
  have ha : a = b + (k : ℤ) * q := by omega
  rw [ha]
  push_cast
  simp

private def genA' {n : ℕ} (m : ℕ) (ε₁ : ZMod n) :
    Multiplicative (ZMod n) × Multiplicative (ZMod m) :=
  (Multiplicative.ofAdd ε₁, 1)

private def genB' (n : ℕ) {m : ℕ} (ε₂ : ZMod m) :
    Multiplicative (ZMod n) × Multiplicative (ZMod m) :=
  (1, Multiplicative.ofAdd ε₂)

private def gridPt {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) (i j : ℤ) :
    Multiplicative (ZMod n) × Multiplicative (ZMod m) :=
  (Multiplicative.ofAdd ((i : ZMod n) * ε₁), Multiplicative.ofAdd ((j : ZMod m) * ε₂))

private lemma gridPt_zero_zero {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    gridPt ε₁ ε₂ 0 0 = 1 := by
  simp only [gridPt, Int.cast_zero, zero_mul]
  rfl

private lemma genA'_inv_eq {n m : ℕ} (ε₁ : ZMod n) :
    (genA' m ε₁)⁻¹ = genA' m (-ε₁) := by
  ext <;> simp [genA']

private lemma genB'_inv_eq {n m : ℕ} (ε₂ : ZMod m) :
    (genB' n ε₂)⁻¹ = genB' n (-ε₂) := by
  ext <;> simp [genB']

private lemma gridPt_mul_genA' {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) (i j : ℤ) :
    gridPt ε₁ ε₂ i j * genA' m ε₁ = gridPt ε₁ ε₂ (i + 1) j := by
  ext
  · change Multiplicative.ofAdd ((i : ZMod n) * ε₁ + ε₁) =
      Multiplicative.ofAdd (((i + 1 : ℤ) : ZMod n) * ε₁)
    congr 1; push_cast; ring
  · simp [gridPt, genA']

private lemma gridPt_mul_genA'_inv {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) (i j : ℤ) :
    gridPt ε₁ ε₂ i j * (genA' m ε₁)⁻¹ = gridPt ε₁ ε₂ (i - 1) j := by
  rw [genA'_inv_eq]
  ext
  · change Multiplicative.ofAdd ((i : ZMod n) * ε₁ + -ε₁) =
      Multiplicative.ofAdd (((i - 1 : ℤ) : ZMod n) * ε₁)
    congr 1; push_cast; ring
  · simp [gridPt, genA']

private lemma gridPt_mul_genB' {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) (i j : ℤ) :
    gridPt ε₁ ε₂ i j * genB' n ε₂ = gridPt ε₁ ε₂ i (j + 1) := by
  ext
  · simp [gridPt, genB']
  · change Multiplicative.ofAdd ((j : ZMod m) * ε₂ + ε₂) =
      Multiplicative.ofAdd (((j + 1 : ℤ) : ZMod m) * ε₂)
    congr 1; push_cast; ring

private lemma gridPt_mul_genB'_inv {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) (i j : ℤ) :
    gridPt ε₁ ε₂ i j * (genB' n ε₂)⁻¹ = gridPt ε₁ ε₂ i (j - 1) := by
  rw [genB'_inv_eq]
  ext
  · simp [gridPt, genB']
  · change Multiplicative.ofAdd ((j : ZMod m) * ε₂ + -ε₂) =
      Multiplicative.ofAdd (((j - 1 : ℤ) : ZMod m) * ε₂)
    congr 1; push_cast; ring

private lemma mul_unit_sq_eq_one {k : ℕ} {ε : ZMod k} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> ring

private lemma gridPt_eq_iff {n m : ℕ} {ε₁ : ZMod n} {ε₂ : ZMod m}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {i₁ j₁ i₂ j₂ : ℤ} :
    gridPt ε₁ ε₂ i₁ j₁ = gridPt ε₁ ε₂ i₂ j₂ ↔
      (i₁ : ZMod n) = (i₂ : ZMod n) ∧ (j₁ : ZMod m) = (j₂ : ZMod m) := by
  simp only [gridPt, Prod.ext_iff, Multiplicative.ofAdd.injective.eq_iff]
  have h1 := mul_unit_sq_eq_one hε₁
  have h2 := mul_unit_sq_eq_one hε₂
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨?_, ?_⟩
    · calc (i₁ : ZMod n) = (i₁ : ZMod n) * (ε₁ * ε₁) := by rw [h1, mul_one]
        _ = ((i₁ : ZMod n) * ε₁) * ε₁ := (mul_assoc _ _ _).symm
        _ = ((i₂ : ZMod n) * ε₁) * ε₁ := by rw [hi]
        _ = (i₂ : ZMod n) * (ε₁ * ε₁) := mul_assoc _ _ _
        _ = (i₂ : ZMod n) := by rw [h1, mul_one]
    · calc (j₁ : ZMod m) = (j₁ : ZMod m) * (ε₂ * ε₂) := by rw [h2, mul_one]
        _ = ((j₁ : ZMod m) * ε₂) * ε₂ := (mul_assoc _ _ _).symm
        _ = ((j₂ : ZMod m) * ε₂) * ε₂ := by rw [hj]
        _ = (j₂ : ZMod m) * (ε₂ * ε₂) := mul_assoc _ _ _
        _ = (j₂ : ZMod m) := by rw [h2, mul_one]
  · rintro ⟨hi, hj⟩
    exact ⟨by rw [hi], by rw [hj]⟩

private lemma gridPt_ne_of_fst_ne {n m : ℕ} {ε₁ : ZMod n} {ε₂ : ZMod m}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {i₁ j₁ i₂ j₂ : ℤ}
    (hne : i₁ ≠ i₂) (h1 : i₁ - i₂ < (n : ℤ)) (h2 : i₂ - i₁ < (n : ℤ)) :
    gridPt ε₁ ε₂ i₁ j₁ ≠ gridPt ε₁ ε₂ i₂ j₂ := by
  rw [ne_eq, gridPt_eq_iff hε₁ hε₂]; rintro ⟨h, -⟩; exact zmod_intCast_ne hne h1 h2 h

private lemma gridPt_ne_of_snd_ne {n m : ℕ} {ε₁ : ZMod n} {ε₂ : ZMod m}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {i₁ j₁ i₂ j₂ : ℤ}
    (hne : j₁ ≠ j₂) (h1 : j₁ - j₂ < (m : ℤ)) (h2 : j₂ - j₁ < (m : ℤ)) :
    gridPt ε₁ ε₂ i₁ j₁ ≠ gridPt ε₁ ε₂ i₂ j₂ := by
  rw [ne_eq, gridPt_eq_iff hε₁ hε₂]; rintro ⟨-, h⟩; exact zmod_intCast_ne hne h1 h2 h

private lemma mem_symmGenSet_cyclicProdGenSet_iff {n m : ℕ} {ε₁ : ZMod n} {ε₂ : ZMod m}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {g : Multiplicative (ZMod n) × Multiplicative (ZMod m)} :
    g ∈ symmGenSet (cyclicProdGenSet n m) ↔
      g = genA' m ε₁ ∨ g = (genA' m ε₁)⁻¹ ∨ g = genB' n ε₂ ∨ g = (genB' n ε₂)⁻¹ := by
  have hca : cyclicProdGenA n m = genA' m 1 := rfl
  have hcb : cyclicProdGenB n m = genB' n 1 := rfl
  rw [mem_symmGenSet, mem_cyclicProdGenSet, mem_cyclicProdGenSet, inv_eq_iff_eq_inv,
    inv_eq_iff_eq_inv, hca, hcb]
  have ha : (g = genA' m 1 ∨ g = (genA' m 1)⁻¹) ↔ (g = genA' m ε₁ ∨ g = (genA' m ε₁)⁻¹) := by
    rcases hε₁ with rfl | rfl
    · exact Iff.rfl
    · rw [genA'_inv_eq 1, genA'_inv_eq (-1), neg_neg]; exact or_comm
  have hb : (g = genB' n 1 ∨ g = (genB' n 1)⁻¹) ↔ (g = genB' n ε₂ ∨ g = (genB' n ε₂)⁻¹) := by
    rcases hε₂ with rfl | rfl
    · exact Iff.rfl
    · rw [genB'_inv_eq 1, genB'_inv_eq (-1), neg_neg]; exact or_comm
  constructor
  · rintro ((h | h) | (h | h))
    · exact (ha.mp (Or.inl h)).elim Or.inl (fun h' ↦ Or.inr (Or.inl h'))
    · exact (hb.mp (Or.inl h)).elim (fun h' ↦ Or.inr (Or.inr (Or.inl h')))
        (fun h' ↦ Or.inr (Or.inr (Or.inr h')))
    · exact (ha.mp (Or.inr h)).elim Or.inl (fun h' ↦ Or.inr (Or.inl h'))
    · exact (hb.mp (Or.inr h)).elim (fun h' ↦ Or.inr (Or.inr (Or.inl h')))
        (fun h' ↦ Or.inr (Or.inr (Or.inr h')))
  · rintro (h | h | h | h)
    · exact (ha.mpr (Or.inl h)).elim (fun h' ↦ Or.inl (Or.inl h')) (fun h' ↦ Or.inr (Or.inl h'))
    · exact (ha.mpr (Or.inr h)).elim (fun h' ↦ Or.inl (Or.inl h')) (fun h' ↦ Or.inr (Or.inl h'))
    · exact (hb.mpr (Or.inl h)).elim (fun h' ↦ Or.inl (Or.inr h')) (fun h' ↦ Or.inr (Or.inr h'))
    · exact (hb.mpr (Or.inr h)).elim (fun h' ↦ Or.inl (Or.inr h')) (fun h' ↦ Or.inr (Or.inr h'))

private lemma step_init_genA'_word {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    ((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step (genA' m ε₁)).word =
      gridPt ε₁ ε₂ 1 0 := by
  rw [RelatorState.word_step, RelatorState.word_initial, ← gridPt_zero_zero ε₁ ε₂,
    gridPt_mul_genA']; rfl

private lemma step_init_genA'_visited {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    ((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step
      (genA' m ε₁)).visited = [gridPt ε₁ ε₂ 1 0, gridPt ε₁ ε₂ 0 0] := by
  rw [RelatorState.visited_step, RelatorState.visited_initial, RelatorState.word_initial,
    ← gridPt_zero_zero ε₁ ε₂, gridPt_mul_genA']; rfl

private lemma step_init_genB'_word {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    ((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step (genB' n ε₂)).word =
      gridPt ε₁ ε₂ 0 1 := by
  rw [RelatorState.word_step, RelatorState.word_initial, ← gridPt_zero_zero ε₁ ε₂,
    gridPt_mul_genB']; rfl

private lemma step_init_genB'_visited {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    ((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step
      (genB' n ε₂)).visited = [gridPt ε₁ ε₂ 0 1, gridPt ε₁ ε₂ 0 0] := by
  rw [RelatorState.visited_step, RelatorState.visited_initial, RelatorState.word_initial,
    ← gridPt_zero_zero ε₁ ε₂, gridPt_mul_genB']; rfl

private lemma step2_init_genA'_word {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    (((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step
      (genA' m ε₁)).step (genA' m ε₁)).word = gridPt ε₁ ε₂ 2 0 := by
  rw [RelatorState.word_step, step_init_genA'_word ε₁ ε₂, gridPt_mul_genA']; rfl

private lemma step2_init_genA'_visited {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    (((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step
      (genA' m ε₁)).step (genA' m ε₁)).visited =
      [gridPt ε₁ ε₂ 2 0, gridPt ε₁ ε₂ 1 0, gridPt ε₁ ε₂ 0 0] := by
  rw [RelatorState.visited_step, step_init_genA'_word ε₁ ε₂, step_init_genA'_visited ε₁ ε₂,
    gridPt_mul_genA']; rfl

private lemma step2_init_genB'_word {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    (((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step
      (genB' n ε₂)).step (genB' n ε₂)).word = gridPt ε₁ ε₂ 0 2 := by
  rw [RelatorState.word_step, step_init_genB'_word ε₁ ε₂, gridPt_mul_genB']; rfl

private lemma step2_init_genB'_visited {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) :
    (((initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))).step
      (genB' n ε₂)).step (genB' n ε₂)).visited =
      [gridPt ε₁ ε₂ 0 2, gridPt ε₁ ε₂ 0 1, gridPt ε₁ ε₂ 0 0] := by
  rw [RelatorState.visited_step, step_init_genB'_word ε₁ ε₂, step_init_genB'_visited ε₁ ε₂,
    gridPt_mul_genB']; rfl

private lemma unit_ne_zero {k : ℕ} (hk : 2 ≤ k) {ε : ZMod k} (hε : ε = 1 ∨ ε = -1) :
    ε ≠ 0 := by
  have h10 : ((1 : ℤ) : ZMod k) ≠ ((0 : ℤ) : ZMod k) :=
    zmod_intCast_ne (by omega) (by omega) (by omega)
  rcases hε with rfl | rfl
  · simpa using h10
  · rw [neg_ne_zero]
    simpa using h10

private lemma unit_ne_neg {k : ℕ} (hk : 3 ≤ k) {ε : ZMod k} (hε : ε = 1 ∨ ε = -1) :
    ε ≠ -ε := by
  have h1m1 : ((1 : ℤ) : ZMod k) ≠ ((-1 : ℤ) : ZMod k) :=
    zmod_intCast_ne (by omega) (by omega) (by omega)
  rcases hε with rfl | rfl
  · simpa using h1m1
  · simpa using h1m1.symm

private lemma genA'_ne_inv {n m : ℕ} (hn : 3 ≤ n) {ε₁ : ZMod n} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) :
    genA' m ε₁ ≠ (genA' m ε₁)⁻¹ := by
  rw [genA'_inv_eq]
  intro h
  exact unit_ne_neg hn hε₁ (Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).1)

private lemma genB'_ne_inv {n m : ℕ} (hm : 3 ≤ m) {ε₂ : ZMod m} (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    genB' n ε₂ ≠ (genB' n ε₂)⁻¹ := by
  rw [genB'_inv_eq]
  intro h
  exact unit_ne_neg hm hε₂ (Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).2)

private lemma genA'_ne_genB' {n m : ℕ} (hn : 2 ≤ n) {ε₁ : ZMod n} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (ε₂ : ZMod m) : genA' m ε₁ ≠ genB' n ε₂ := by
  intro h
  exact unit_ne_zero hn hε₁ (Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).1)

private lemma genA'_ne_genB'_inv {n m : ℕ} (hn : 2 ≤ n) {ε₁ : ZMod n} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (ε₂ : ZMod m) : genA' m ε₁ ≠ (genB' n ε₂)⁻¹ := by
  rw [genB'_inv_eq]
  exact genA'_ne_genB' hn hε₁ (-ε₂)

private lemma genA'_inv_ne_genB' {n m : ℕ} (hn : 2 ≤ n) {ε₁ : ZMod n} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (ε₂ : ZMod m) : (genA' m ε₁)⁻¹ ≠ genB' n ε₂ := by
  rw [genA'_inv_eq]
  exact genA'_ne_genB' hn (by rcases hε₁ with rfl | rfl <;> simp) ε₂

/-- Invariant describing an opponent-to-move position along the diagonal-ladder strategy at
horizontal coordinate `s` (`1 ≤ s < n`) and vertical offset `d`, so the current word is
`gridPt ε₁ ε₂ s (s + d)` reached via either `(a', b')` or `(b', a')`. -/
private structure LadderState {n m : ℕ} (ε₁ : ZMod n) (ε₂ : ZMod m) (d : ℤ) (s : ℕ)
    (st : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m))) : Prop where
  noRepeat : st.IsNoRepeat
  zeroNegOneNotMem : gridPt ε₁ ε₂ 0 (-1) ∉ st.visited
  prev : ∃ st₀ : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m)),
    st₀.word = gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d - 1) ∧
    (∀ v ∈ st₀.visited, ∃ (i : ℕ) (j : ℤ), i ≤ s - 1 ∧ v = gridPt ε₁ ε₂ i j) ∧
    gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d) ∉ st₀.visited ∧
    (st = (st₀.step (genA' m ε₁)).step (genB' n ε₂) ∨
      st = (st₀.step (genB' n ε₂)).step (genA' m ε₁))

private lemma ladderState_word {n m : ℕ} {ε₁ : ZMod n} {ε₂ : ZMod m} {d : ℤ} {s : ℕ}
    {st : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m))}
    (hlad : LadderState ε₁ ε₂ d s st) :
    st.word = gridPt ε₁ ε₂ s ((s : ℤ) + d) := by
  obtain ⟨st₀, hword, -, -, hstep⟩ := hlad.prev
  rcases hstep with rfl | rfl
  · simp only [RelatorState.word_step, hword, gridPt_mul_genA', gridPt_mul_genB']
    congr 1 <;> omega
  · simp only [RelatorState.word_step, hword, gridPt_mul_genB', gridPt_mul_genA']
    congr 1 <;> omega

private lemma ladderState_visited_bound {n m : ℕ} {ε₁ : ZMod n} {ε₂ : ZMod m} {d : ℤ} {s : ℕ}
    (hs1 : 1 ≤ s) {st : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m))}
    (hlad : LadderState ε₁ ε₂ d s st) :
    ∀ v ∈ st.visited, ∃ (i : ℕ) (j : ℤ), i ≤ s ∧ v = gridPt ε₁ ε₂ i j := by
  obtain ⟨st₀, hword, hvis₀, -, hstep⟩ := hlad.prev
  rcases hstep with rfl | rfl
  · intro v hv
    simp only [RelatorState.visited_step, RelatorState.word_step, hword, gridPt_mul_genA',
      gridPt_mul_genB', List.mem_cons] at hv
    rcases hv with rfl | rfl | hv₀
    · refine ⟨s, (s : ℤ) + d, le_rfl, ?_⟩
      congr 1 <;> omega
    · refine ⟨s, (s : ℤ) + d - 1, le_rfl, ?_⟩
      congr 1; omega
    · obtain ⟨i, j, hi, rfl⟩ := hvis₀ v hv₀
      exact ⟨i, j, by omega, rfl⟩
  · intro v hv
    simp only [RelatorState.visited_step, RelatorState.word_step, hword, gridPt_mul_genB',
      gridPt_mul_genA', List.mem_cons] at hv
    rcases hv with rfl | rfl | hv₀
    · refine ⟨s, (s : ℤ) + d, le_rfl, ?_⟩
      congr 1 <;> omega
    · refine ⟨s - 1, (s : ℤ) + d, by omega, ?_⟩
      congr 1 <;> omega
    · obtain ⟨i, j, hi, rfl⟩ := hvis₀ v hv₀
      exact ⟨i, j, by omega, rfl⟩

private lemma ladderState_next_vert_notMem {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {ε₁ : ZMod n} {ε₂ : ZMod m} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {d : ℤ} {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {st : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m))}
    (hlad : LadderState ε₁ ε₂ d s st) :
    gridPt ε₁ ε₂ s ((s : ℤ) + d + 1) ∉ st.visited := by
  obtain ⟨st₀, hword, hvis₀, -, hstep⟩ := hlad.prev
  have hnot₀ : gridPt ε₁ ε₂ s ((s : ℤ) + d + 1) ∉ st₀.visited := by
    intro hmem
    obtain ⟨i, j, hi, heq⟩ := hvis₀ _ hmem
    exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ)) (i₂ := (i : ℤ))
      (by omega) (by omega) (by omega) heq
  rcases hstep with rfl | rfl
  · simp only [RelatorState.visited_step, RelatorState.word_step, hword, gridPt_mul_genA',
      gridPt_mul_genB', List.mem_cons, not_or]
    refine ⟨?_, ?_, hnot₀⟩
    · intro h
      exact gridPt_ne_of_snd_ne hε₁ hε₂ (j₁ := (s : ℤ) + d + 1) (j₂ := (s : ℤ) + d)
        (by omega) (by omega) (by omega) (by simpa [show (s : ℤ) - 1 + 1 = s by omega,
          show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using h)
    · intro h
      exact gridPt_ne_of_snd_ne hε₁ hε₂ (j₁ := (s : ℤ) + d + 1) (j₂ := (s : ℤ) + d - 1)
        (by omega) (by omega) (by omega) (by simpa [show (s : ℤ) - 1 + 1 = s by omega] using h)
  · simp only [RelatorState.visited_step, RelatorState.word_step, hword, gridPt_mul_genB',
      gridPt_mul_genA', List.mem_cons, not_or]
    refine ⟨?_, ?_, hnot₀⟩
    · intro h
      exact gridPt_ne_of_snd_ne hε₁ hε₂ (j₁ := (s : ℤ) + d + 1) (j₂ := (s : ℤ) + d)
        (by omega) (by omega) (by omega) (by simpa [show (s : ℤ) - 1 + 1 = s by omega,
          show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using h)
    · intro h
      exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ)) (i₂ := (s : ℤ) - 1)
        (by omega) (by omega) (by omega)
        (by simpa [show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using h)

/-- Master inductive lemma: from any opponent-to-move position satisfying `LadderState`, the
opponent has no winning strategy in `REL(ℤ_n × ℤ_m, {a, b})` whenever `m ∣ n + d`. -/
private theorem not_currentWinsREL_of_ladderState {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) {ε₁ : ZMod n} {ε₂ : ZMod m}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {d : ℤ} (hdiv : (m : ℤ) ∣ (n : ℤ) + d) :
    ∀ {s : ℕ} {st : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m))},
      1 ≤ s → s < n → LadderState ε₁ ε₂ d s st →
      ¬ currentWinsREL (cyclicProdGenSet n m) st := by
  intro s st hs1 hsn hlad
  induction hk : n - s using Nat.strong_induction_on generalizing s st with
  | ind k ih =>
    rw [currentWinsREL_iff hlad.noRepeat]
    rintro ⟨y, hy_leg, hy_win⟩
    have hword_st : st.word = gridPt ε₁ ε₂ s ((s : ℤ) + d) := ladderState_word hlad
    have hvis_st := ladderState_visited_bound hs1 hlad
    have hnot_b_vis : gridPt ε₁ ε₂ s ((s : ℤ) + d + 1) ∉ st.visited :=
      ladderState_next_vert_notMem hn hm hε₁ hε₂ hs1 hsn hlad
    have ha_mem : genA' m ε₁ ∈ symmGenSet (cyclicProdGenSet n m) :=
      (mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mpr (Or.inl rfl)
    have hainv_mem : (genA' m ε₁)⁻¹ ∈ symmGenSet (cyclicProdGenSet n m) :=
      (mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mpr (Or.inr (Or.inl rfl))
    have hb_mem : genB' n ε₂ ∈ symmGenSet (cyclicProdGenSet n m) :=
      (mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hbinv_mem : (genB' n ε₂)⁻¹ ∈ symmGenSet (cyclicProdGenSet n m) :=
      (mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mpr (Or.inr (Or.inr (Or.inr rfl)))
    have hy_cases : y = genA' m ε₁ ∨ y = (genA' m ε₁)⁻¹ ∨
        y = genB' n ε₂ ∨ y = (genB' n ε₂)⁻¹ :=
      (mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mp hy_leg.1
    rcases hy_cases with rfl | rfl | rfl | rfl
    · -- Case 1: Opponent plays `a'`
      by_cases hlast : s + 1 = n
      · have hpt_eq : gridPt ε₁ ε₂ ((s : ℤ) + 1) ((s : ℤ) + d) = gridPt ε₁ ε₂ 0 (-1) := by
          rw [gridPt_eq_iff hε₁ hε₂]
          refine ⟨zmod_intCast_eq_of_dvd_sub ⟨1, by omega⟩, ?_⟩
          refine zmod_intCast_eq_of_dvd_sub ?_
          convert hdiv using 1
          omega
        have hnotrel : ¬ st.IsRelatorMove (genA' m ε₁) := by
          rw [RelatorState.isRelatorMove_def, hword_st, gridPt_mul_genA', hpt_eq]
          exact hlad.zeroNegOneNotMem
        have hnotcur : ¬ currentWinsREL (cyclicProdGenSet n m) (st.step (genA' m ε₁)) :=
          hy_win.resolve_left hnotrel
        have hno' : (st.step (genA' m ε₁)).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hlad.noRepeat⟩
        apply hnotcur
        rw [currentWinsREL_iff hno']
        refine ⟨genB' n ε₂, ?_, Or.inl ?_⟩
        · rw [RelatorState.isLegalMove_step_iff]
          exact ⟨hb_mem, (genA'_inv_ne_genB' (by omega) hε₁ ε₂).symm⟩
        · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword_st,
            gridPt_mul_genA', gridPt_mul_genB']
          have h1_eq : gridPt ε₁ ε₂ ((s : ℤ) + 1) ((s : ℤ) + d + 1) = 1 := by
            rw [← gridPt_zero_zero ε₁ ε₂, gridPt_eq_iff hε₁ hε₂]
            refine ⟨zmod_intCast_eq_of_dvd_sub ⟨1, by omega⟩, ?_⟩
            refine zmod_intCast_eq_of_dvd_sub ?_
            convert hdiv using 1
            omega
          rw [h1_eq]
          exact RelatorState.one_mem_visited _
      · have hs1_lt : s + 1 < n := by omega
        have hnot_a_vis : gridPt ε₁ ε₂ ((s : ℤ) + 1) ((s : ℤ) + d) ∉ st.visited := by
          intro hmem
          obtain ⟨i, j, hi, heq⟩ := hvis_st _ hmem
          exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ) + 1) (i₂ := (i : ℤ))
            (by omega) (by omega) (by omega) heq
        have hnotrel : ¬ st.IsRelatorMove (genA' m ε₁) := by
          rw [RelatorState.isRelatorMove_def, hword_st, gridPt_mul_genA']
          exact hnot_a_vis
        have hnotcur : ¬ currentWinsREL (cyclicProdGenSet n m) (st.step (genA' m ε₁)) :=
          hy_win.resolve_left hnotrel
        have hno1 : (st.step (genA' m ε₁)).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hlad.noRepeat⟩
        have hnotrel2 : ¬ (st.step (genA' m ε₁)).IsRelatorMove (genB' n ε₂) := by
          rw [RelatorState.isRelatorMove_def, RelatorState.visited_step, RelatorState.word_step,
            hword_st, gridPt_mul_genA', gridPt_mul_genB', List.mem_cons, not_or]
          refine ⟨gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega), ?_⟩
          intro hmem
          obtain ⟨i, j, hi, heq⟩ := hvis_st _ hmem
          exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ) + 1) (i₂ := (i : ℤ))
            (by omega) (by omega) (by omega) heq
        have hno2 : ((st.step (genA' m ε₁)).step (genB' n ε₂)).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2, hno1⟩
        have hlad' : LadderState ε₁ ε₂ d (s + 1)
            ((st.step (genA' m ε₁)).step (genB' n ε₂)) := by
          refine ⟨hno2, ?_, ⟨st, ?_, ?_, ?_, Or.inl rfl⟩⟩
          · simp only [RelatorState.visited_step, RelatorState.word_step, hword_st,
              gridPt_mul_genA', gridPt_mul_genB', List.mem_cons, not_or]
            refine ⟨gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
              gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
              hlad.zeroNegOneNotMem⟩
          · rw [hword_st]
            congr 1 <;> omega
          · intro v hv
            obtain ⟨i, j, hi, rfl⟩ := hvis_st v hv
            exact ⟨i, j, by omega, rfl⟩
          · have hpt : gridPt ε₁ ε₂ (((s + 1 : ℕ) : ℤ) - 1) (((s + 1 : ℕ) : ℤ) + d) =
                gridPt ε₁ ε₂ s ((s : ℤ) + d + 1) := by congr 1 <;> omega
            rwa [hpt]
        apply hnotcur
        rw [currentWinsREL_iff hno1]
        refine ⟨genB' n ε₂, ?_, Or.inr ?_⟩
        · rw [RelatorState.isLegalMove_step_iff]
          exact ⟨hb_mem, (genA'_inv_ne_genB' (by omega) hε₁ ε₂).symm⟩
        · exact ih (n - (s + 1)) (by omega) (by omega) hs1_lt hlad' rfl
    · -- Case 2: Opponent plays `(a')⁻¹` (commutation relator response `(b')⁻¹`)
      obtain ⟨st₀, hword₀, -, hnot_prev, hstep⟩ := hlad.prev
      rcases hstep with rfl | rfl
      · have hnotrel :
            ¬ ((st₀.step (genA' m ε₁)).step (genB' n ε₂)).IsRelatorMove (genA' m ε₁)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword_st, gridPt_mul_genA'_inv]
          simp only [RelatorState.visited_step, RelatorState.word_step, hword₀,
            gridPt_mul_genA', gridPt_mul_genB', List.mem_cons, not_or]
          refine ⟨?_, ?_, hnot_prev⟩
          · intro h
            exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ) - 1) (i₂ := (s : ℤ))
              (by omega) (by omega) (by omega)
              (by simpa [show (s : ℤ) - 1 + 1 = s by omega,
                show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using h)
          · intro h
            exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ) - 1) (i₂ := (s : ℤ))
              (by omega) (by omega) (by omega)
              (by simpa [show (s : ℤ) - 1 + 1 = s by omega] using h)
        have hnotcur := hy_win.resolve_left hnotrel
        have hno1 : (((st₀.step (genA' m ε₁)).step (genB' n ε₂)).step
            (genA' m ε₁)⁻¹).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hlad.noRepeat⟩
        apply hnotcur
        rw [currentWinsREL_iff hno1]
        refine ⟨(genB' n ε₂)⁻¹, ?_, Or.inl ?_⟩
        · rw [RelatorState.isLegalMove_step_iff, inv_inv]
          exact ⟨hbinv_mem, (genA'_ne_genB'_inv (by omega) hε₁ ε₂).symm⟩
        · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword_st,
            gridPt_mul_genA'_inv, gridPt_mul_genB'_inv]
          have heq₀ : gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d - 1) = st₀.word := hword₀.symm
          rw [heq₀]
          simp only [RelatorState.visited_step, List.mem_cons]
          exact Or.inr (Or.inr (Or.inr (RelatorState.word_mem_visited st₀)))
      · rw [RelatorState.isLegalMove_step_iff] at hy_leg
        exact absurd rfl hy_leg.2
    · -- Case 3: Opponent plays `b'`
      have hnotrel : ¬ st.IsRelatorMove (genB' n ε₂) := by
        rw [RelatorState.isRelatorMove_def, hword_st, gridPt_mul_genB']
        exact hnot_b_vis
      have hnotcur : ¬ currentWinsREL (cyclicProdGenSet n m) (st.step (genB' n ε₂)) :=
        hy_win.resolve_left hnotrel
      have hno1 : (st.step (genB' n ε₂)).IsNoRepeat :=
        RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hlad.noRepeat⟩
      by_cases hlast : s + 1 = n
      · apply hnotcur
        rw [currentWinsREL_iff hno1]
        refine ⟨genA' m ε₁, ?_, Or.inl ?_⟩
        · rw [RelatorState.isLegalMove_step_iff]
          exact ⟨ha_mem, genA'_ne_genB'_inv (by omega) hε₁ ε₂⟩
        · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword_st,
            gridPt_mul_genB', gridPt_mul_genA']
          have h1_eq : gridPt ε₁ ε₂ ((s : ℤ) + 1) ((s : ℤ) + d + 1) = 1 := by
            rw [← gridPt_zero_zero ε₁ ε₂, gridPt_eq_iff hε₁ hε₂]
            refine ⟨zmod_intCast_eq_of_dvd_sub ⟨1, by omega⟩, ?_⟩
            refine zmod_intCast_eq_of_dvd_sub ?_
            convert hdiv using 1
            omega
          rw [h1_eq]
          exact RelatorState.one_mem_visited _
      · have hs1_lt : s + 1 < n := by omega
        have hnotrel2 : ¬ (st.step (genB' n ε₂)).IsRelatorMove (genA' m ε₁) := by
          rw [RelatorState.isRelatorMove_def, RelatorState.visited_step, RelatorState.word_step,
            hword_st, gridPt_mul_genB', gridPt_mul_genA', List.mem_cons, not_or]
          refine ⟨gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega), ?_⟩
          intro hmem
          obtain ⟨i, j, hi, heq⟩ := hvis_st _ hmem
          exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ) + 1) (i₂ := (i : ℤ))
            (by omega) (by omega) (by omega) heq
        have hno2 : ((st.step (genB' n ε₂)).step (genA' m ε₁)).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2, hno1⟩
        have hlad' : LadderState ε₁ ε₂ d (s + 1)
            ((st.step (genB' n ε₂)).step (genA' m ε₁)) := by
          refine ⟨hno2, ?_, ⟨st, ?_, ?_, ?_, Or.inr rfl⟩⟩
          · simp only [RelatorState.visited_step, RelatorState.word_step, hword_st,
              gridPt_mul_genB', gridPt_mul_genA', List.mem_cons, not_or]
            refine ⟨gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
              gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
              hlad.zeroNegOneNotMem⟩
          · rw [hword_st]
            congr 1 <;> omega
          · intro v hv
            obtain ⟨i, j, hi, rfl⟩ := hvis_st v hv
            exact ⟨i, j, by omega, rfl⟩
          · have hpt : gridPt ε₁ ε₂ (((s + 1 : ℕ) : ℤ) - 1) (((s + 1 : ℕ) : ℤ) + d) =
                gridPt ε₁ ε₂ s ((s : ℤ) + d + 1) := by congr 1 <;> omega
            rwa [hpt]
        apply hnotcur
        rw [currentWinsREL_iff hno1]
        refine ⟨genA' m ε₁, ?_, Or.inr ?_⟩
        · rw [RelatorState.isLegalMove_step_iff]
          exact ⟨ha_mem, genA'_ne_genB'_inv (by omega) hε₁ ε₂⟩
        · exact ih (n - (s + 1)) (by omega) (by omega) hs1_lt hlad' rfl
    · -- Case 4: Opponent plays `(b')⁻¹` (commutation relator response `(a')⁻¹`)
      obtain ⟨st₀, hword₀, hvis₀, -, hstep⟩ := hlad.prev
      rcases hstep with rfl | rfl
      · rw [RelatorState.isLegalMove_step_iff] at hy_leg
        exact absurd rfl hy_leg.2
      · have hnot_s_vis₀ : gridPt ε₁ ε₂ s ((s : ℤ) + d - 1) ∉ st₀.visited := by
          intro hmem
          obtain ⟨i, j, hi, heq⟩ := hvis₀ _ hmem
          exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ)) (i₂ := (i : ℤ))
            (by omega) (by omega) (by omega) heq
        have hnotrel :
            ¬ ((st₀.step (genB' n ε₂)).step (genA' m ε₁)).IsRelatorMove (genB' n ε₂)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword_st, gridPt_mul_genB'_inv]
          simp only [RelatorState.visited_step, RelatorState.word_step, hword₀,
            gridPt_mul_genB', gridPt_mul_genA', List.mem_cons, not_or]
          refine ⟨?_, ?_, hnot_s_vis₀⟩
          · intro h
            exact gridPt_ne_of_snd_ne hε₁ hε₂ (j₁ := (s : ℤ) + d - 1) (j₂ := (s : ℤ) + d)
              (by omega) (by omega) (by omega)
              (by simpa [show (s : ℤ) - 1 + 1 = s by omega,
                show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using h)
          · intro h
            exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ)) (i₂ := (s : ℤ) - 1)
              (by omega) (by omega) (by omega)
              (by simpa [show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using h)
        have hnotcur := hy_win.resolve_left hnotrel
        have hno1 : (((st₀.step (genB' n ε₂)).step (genA' m ε₁)).step
            (genB' n ε₂)⁻¹).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hlad.noRepeat⟩
        apply hnotcur
        rw [currentWinsREL_iff hno1]
        refine ⟨(genA' m ε₁)⁻¹, ?_, Or.inl ?_⟩
        · rw [RelatorState.isLegalMove_step_iff, inv_inv]
          exact ⟨hainv_mem, genA'_inv_ne_genB' (by omega) hε₁ ε₂⟩
        · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword_st,
            gridPt_mul_genB'_inv, gridPt_mul_genA'_inv]
          have heq₀ : gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d - 1) = st₀.word := hword₀.symm
          rw [heq₀]
          simp only [RelatorState.visited_step, List.mem_cons]
          exact Or.inr (Or.inr (Or.inr (RelatorState.word_mem_visited st₀)))

/-- Reusable entry helper: from an already-valid base state `stBase` at `gridPt ε₁ ε₂ (s - 1)
(s + d - 1)`, stepping by `(a', b')` or `(b', a')` enters `LadderState ε₁ ε₂ d s` and therefore
wins from the intermediate state once the two stepped points and `gridPt 0 (-1)` avoid
`stBase.visited`. -/
private lemma enter_ladder_ab {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) {ε₁ : ZMod n} {ε₂ : ZMod m}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {d : ℤ} (hdiv : (m : ℤ) ∣ (n : ℤ) + d) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {stBase : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m))}
    (hnoBase : stBase.IsNoRepeat)
    (hwordBase : stBase.word = gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d - 1))
    (hvisBase : ∀ v ∈ stBase.visited, ∃ (i : ℕ) (j : ℤ), i ≤ s - 1 ∧ v = gridPt ε₁ ε₂ i j)
    (hnotPrev : gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d) ∉ stBase.visited)
    (hnotZero : gridPt ε₁ ε₂ 0 (-1) ∉ stBase.visited) :
    ¬ stBase.IsRelatorMove (genA' m ε₁) ∧
      currentWinsREL (cyclicProdGenSet n m) (stBase.step (genA' m ε₁)) := by
  have hnotA_vis : ∀ j : ℤ, gridPt ε₁ ε₂ s j ∉ stBase.visited := by
    intro j hmem
    obtain ⟨i, j', hi, heq⟩ := hvisBase _ hmem
    exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ)) (i₂ := (i : ℤ))
      (by omega) (by omega) (by omega) heq
  have hnotrelA : ¬ stBase.IsRelatorMove (genA' m ε₁) := by
    rw [RelatorState.isRelatorMove_def, hwordBase, gridPt_mul_genA']
    simpa [show (s : ℤ) - 1 + 1 = s by omega] using hnotA_vis ((s : ℤ) + d - 1)
  have hno1 : (stBase.step (genA' m ε₁)).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrelA, hnoBase⟩
  have hnotrelB : ¬ (stBase.step (genA' m ε₁)).IsRelatorMove (genB' n ε₂) := by
    rw [RelatorState.isRelatorMove_def, RelatorState.visited_step, RelatorState.word_step,
      hwordBase, gridPt_mul_genA', gridPt_mul_genB', List.mem_cons, not_or]
    refine ⟨gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega), ?_⟩
    simpa [show (s : ℤ) - 1 + 1 = s by omega] using hnotA_vis ((s : ℤ) + d - 1 + 1)
  have hno2 : ((stBase.step (genA' m ε₁)).step (genB' n ε₂)).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrelB, hno1⟩
  have hlad : LadderState ε₁ ε₂ d s ((stBase.step (genA' m ε₁)).step (genB' n ε₂)) := by
    refine ⟨hno2, ?_, ⟨stBase, hwordBase, hvisBase, hnotPrev, Or.inl rfl⟩⟩
    simp only [RelatorState.visited_step, RelatorState.word_step, hwordBase,
      gridPt_mul_genA', gridPt_mul_genB', List.mem_cons, not_or]
    exact ⟨gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
      gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega), hnotZero⟩
  refine ⟨hnotrelA, ?_⟩
  rw [currentWinsREL_iff hno1]
  refine ⟨genB' n ε₂, ?_, Or.inr ?_⟩
  · rw [RelatorState.isLegalMove_step_iff]
    exact ⟨(mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mpr (Or.inr (Or.inr (Or.inl rfl))),
      (genA'_inv_ne_genB' (by omega) hε₁ ε₂).symm⟩
  · exact not_currentWinsREL_of_ladderState hn hm hε₁ hε₂ hdiv hs1 hsn hlad

private lemma enter_ladder_ba {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) {ε₁ : ZMod n} {ε₂ : ZMod m}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {d : ℤ} (hdiv : (m : ℤ) ∣ (n : ℤ) + d) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {stBase : RelatorState (Multiplicative (ZMod n) × Multiplicative (ZMod m))}
    (hnoBase : stBase.IsNoRepeat)
    (hwordBase : stBase.word = gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d - 1))
    (hvisBase : ∀ v ∈ stBase.visited, ∃ (i : ℕ) (j : ℤ), i ≤ s - 1 ∧ v = gridPt ε₁ ε₂ i j)
    (hnotPrev : gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d) ∉ stBase.visited)
    (hnotZero : gridPt ε₁ ε₂ 0 (-1) ∉ stBase.visited)
    (hnotZeroMid : gridPt ε₁ ε₂ 0 (-1) ≠ gridPt ε₁ ε₂ ((s : ℤ) - 1) ((s : ℤ) + d)) :
    ¬ stBase.IsRelatorMove (genB' n ε₂) ∧
      currentWinsREL (cyclicProdGenSet n m) (stBase.step (genB' n ε₂)) := by
  have hnotA_vis : ∀ j : ℤ, gridPt ε₁ ε₂ s j ∉ stBase.visited := by
    intro j hmem
    obtain ⟨i, j', hi, heq⟩ := hvisBase _ hmem
    exact gridPt_ne_of_fst_ne hε₁ hε₂ (i₁ := (s : ℤ)) (i₂ := (i : ℤ))
      (by omega) (by omega) (by omega) heq
  have hnotrelB : ¬ stBase.IsRelatorMove (genB' n ε₂) := by
    rw [RelatorState.isRelatorMove_def, hwordBase, gridPt_mul_genB']
    simpa [show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using hnotPrev
  have hno1 : (stBase.step (genB' n ε₂)).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrelB, hnoBase⟩
  have hnotrelA : ¬ (stBase.step (genB' n ε₂)).IsRelatorMove (genA' m ε₁) := by
    rw [RelatorState.isRelatorMove_def, RelatorState.visited_step, RelatorState.word_step,
      hwordBase, gridPt_mul_genB', gridPt_mul_genA', List.mem_cons, not_or]
    refine ⟨gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega), ?_⟩
    simpa [show (s : ℤ) - 1 + 1 = s by omega] using hnotA_vis ((s : ℤ) + d - 1 + 1)
  have hno2 : ((stBase.step (genB' n ε₂)).step (genA' m ε₁)).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrelA, hno1⟩
  have hlad : LadderState ε₁ ε₂ d s ((stBase.step (genB' n ε₂)).step (genA' m ε₁)) := by
    refine ⟨hno2, ?_, ⟨stBase, hwordBase, hvisBase, hnotPrev, Or.inr rfl⟩⟩
    simp only [RelatorState.visited_step, RelatorState.word_step, hwordBase,
      gridPt_mul_genB', gridPt_mul_genA', List.mem_cons, not_or]
    refine ⟨gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega), ?_, hnotZero⟩
    simpa [show (s : ℤ) + d - 1 + 1 = (s : ℤ) + d by omega] using hnotZeroMid
  refine ⟨hnotrelB, ?_⟩
  rw [currentWinsREL_iff hno1]
  refine ⟨genA' m ε₁, ?_, Or.inr ?_⟩
  · rw [RelatorState.isLegalMove_step_iff]
    exact ⟨(mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mpr (Or.inl rfl),
      genA'_ne_genB'_inv (by omega) hε₁ ε₂⟩
  · exact not_currentWinsREL_of_ladderState hn hm hε₁ hε₂ hdiv hs1 hsn hlad

end Ladder

/-! ### 3. Winning Strategies for `ℤ_n × ℤ_m` (Theorem 5.1) -/

section MainTheorem

private lemma hasWinningStrategyREL_cyclicProd_p1_of_modEq_one {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hmod : (n : ℤ) ≡ 1 [ZMOD (m : ℤ)]) :
    HasWinningStrategyREL (cyclicProdGenSet n m) 0 := by
  have hdiv : (m : ℤ) ∣ (n : ℤ) + (-1) := by simpa [sub_eq_add_neg] using hmod.symm.dvd
  have hdvd_nat : m ∣ n - 1 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact hmod.symm.dvd
  have hm_le : m ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd_nat
  have hn4 : 4 ≤ n := by omega
  rw [hasWinningStrategyREL_p1_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  have h1 : (1 : ZMod n) = 1 ∨ (1 : ZMod n) = -1 := Or.inl rfl
  let st₀ := initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))
  let st₁ := st₀.step (genA' m 1)
  have hno₁ : st₁.IsNoRepeat := by
    rw [RelatorState.isNoRepeat_step_iff]
    refine ⟨?_, RelatorState.isNoRepeat_initial⟩
    rw [RelatorState.isRelatorMove_def, RelatorState.visited_initial, RelatorState.word_initial,
      ← gridPt_zero_zero (1 : ZMod n) (1 : ZMod m), gridPt_mul_genA', List.mem_singleton]
    exact gridPt_ne_of_fst_ne h1 (Or.inl rfl) (by omega) (by omega) (by omega)
  have hst₁_vis : ∀ (ε₂ : ZMod m), (ε₂ = 1 ∨ ε₂ = -1) →
      (∀ v ∈ st₁.visited, ∃ (i : ℕ) (j : ℤ), i ≤ 1 ∧ v = gridPt 1 ε₂ i j) ∧
      gridPt 1 ε₂ 1 1 ∉ st₁.visited ∧ gridPt 1 ε₂ 0 (-1) ∉ st₁.visited := by
    intro ε₂ hε₂
    rw [step_init_genA'_visited 1 ε₂]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun v hv ↦ by
        rcases hv with rfl | rfl; exacts [⟨1, 0, le_rfl, rfl⟩, ⟨0, 0, by omega, rfl⟩],
      ⟨gridPt_ne_of_snd_ne h1 hε₂ (by omega) (by omega) (by omega),
        gridPt_ne_of_fst_ne h1 hε₂ (by omega) (by omega) (by omega)⟩,
      ⟨gridPt_ne_of_fst_ne h1 hε₂ (by omega) (by omega) (by omega),
        gridPt_ne_of_snd_ne h1 hε₂ (by omega) (by omega) (by omega)⟩⟩
  refine ⟨genA' m 1, ?_, Or.inr ?_⟩
  · rw [RelatorState.isLegalMove_initial_iff]
    exact (mem_symmGenSet_cyclicProdGenSet_iff h1 (Or.inl rfl)).mpr (Or.inl rfl)
  · rw [currentWinsREL_iff hno₁]
    rintro ⟨y, hy_leg, hy_win⟩
    rw [RelatorState.isLegalMove_step_iff] at hy_leg
    rcases (mem_symmGenSet_cyclicProdGenSet_iff h1 (Or.inl rfl)).mp hy_leg.1 with rfl | rfl | hyb
    · obtain ⟨hvis, hnp, hnz⟩ := hst₁_vis 1 (Or.inl rfl)
      obtain ⟨hnotrel, hwin⟩ := enter_ladder_ab hn hm h1 (Or.inl rfl) hdiv (s := 2)
        (by omega) (by omega) hno₁ (step_init_genA'_word 1 1) hvis hnp hnz
      exact (hy_win.resolve_left hnotrel) hwin
    · exact absurd rfl hy_leg.2
    · have hex_ε₂ : ∃ ε₂ : ZMod m, (ε₂ = 1 ∨ ε₂ = -1) ∧ y = genB' n ε₂ := by
        rcases hyb with rfl | rfl
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨-1, Or.inr rfl, genB'_inv_eq 1⟩
      obtain ⟨ε₂, hε₂, rfl⟩ := hex_ε₂
      obtain ⟨hvis, hnp, hnz⟩ := hst₁_vis ε₂ hε₂
      obtain ⟨hnotrel, hwin⟩ := enter_ladder_ba hn hm h1 hε₂ hdiv (s := 2)
        (by omega) (by omega) hno₁ (step_init_genA'_word 1 ε₂) hvis hnp hnz
        (gridPt_ne_of_fst_ne h1 hε₂ (by omega) (by omega) (by omega))
      exact (hy_win.resolve_left hnotrel) hwin

private lemma hasWinningStrategyREL_cyclicProd_p1_of_modEq_neg_one {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hmod : (n : ℤ) ≡ -1 [ZMOD (m : ℤ)]) :
    HasWinningStrategyREL (cyclicProdGenSet n m) 0 := by
  have hdiv : (m : ℤ) ∣ (n : ℤ) + 1 := by simpa [sub_neg_eq_add] using hmod.symm.dvd
  rw [hasWinningStrategyREL_p1_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  have h1m : (1 : ZMod m) = 1 ∨ (1 : ZMod m) = -1 := Or.inl rfl
  let st₀ := initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))
  let st₁ := st₀.step (genB' n 1)
  have hno₁ : st₁.IsNoRepeat := by
    rw [RelatorState.isNoRepeat_step_iff]
    refine ⟨?_, RelatorState.isNoRepeat_initial⟩
    rw [RelatorState.isRelatorMove_def, RelatorState.visited_initial, RelatorState.word_initial,
      ← gridPt_zero_zero (1 : ZMod n) (1 : ZMod m), gridPt_mul_genB', List.mem_singleton]
    exact gridPt_ne_of_snd_ne (Or.inl rfl) h1m (by omega) (by omega) (by omega)
  have hst₁_vis : ∀ (ε₁ : ZMod n), (ε₁ = 1 ∨ ε₁ = -1) →
      (∀ v ∈ st₁.visited, ∃ (i : ℕ) (j : ℤ), i ≤ 0 ∧ v = gridPt ε₁ 1 i j) ∧
      gridPt ε₁ 1 0 2 ∉ st₁.visited ∧ gridPt ε₁ 1 0 (-1) ∉ st₁.visited := by
    intro ε₁ hε₁
    rw [step_init_genB'_visited ε₁ 1]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun v hv ↦ by
        rcases hv with rfl | rfl; exacts [⟨0, 1, le_rfl, rfl⟩, ⟨0, 0, le_rfl, rfl⟩],
      ⟨gridPt_ne_of_snd_ne hε₁ h1m (by omega) (by omega) (by omega),
        gridPt_ne_of_snd_ne hε₁ h1m (by omega) (by omega) (by omega)⟩,
      ⟨gridPt_ne_of_snd_ne hε₁ h1m (by omega) (by omega) (by omega),
        gridPt_ne_of_snd_ne hε₁ h1m (by omega) (by omega) (by omega)⟩⟩
  refine ⟨genB' n 1, ?_, Or.inr ?_⟩
  · rw [RelatorState.isLegalMove_initial_iff]
    exact (mem_symmGenSet_cyclicProdGenSet_iff (Or.inl rfl) h1m).mpr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [currentWinsREL_iff hno₁]
    rintro ⟨y, hy_leg, hy_win⟩
    rw [RelatorState.isLegalMove_step_iff] at hy_leg
    have hy_cases := (mem_symmGenSet_cyclicProdGenSet_iff (Or.inl rfl) h1m).mp hy_leg.1
    have hy_split : (∃ ε₁ : ZMod n, (ε₁ = 1 ∨ ε₁ = -1) ∧ y = genA' m ε₁) ∨
        y = genB' n 1 ∨ y = (genB' n 1)⁻¹ := by
      rcases hy_cases with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨1, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨-1, Or.inr rfl, genA'_inv_eq 1⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hy_split with ⟨ε₁, hε₁, rfl⟩ | rfl | rfl
    · obtain ⟨hvis, hnp, hnz⟩ := hst₁_vis ε₁ hε₁
      obtain ⟨hnotrel, hwin⟩ := enter_ladder_ab hn hm hε₁ h1m hdiv (s := 1)
        (by omega) (by omega) hno₁ (step_init_genB'_word ε₁ 1) hvis hnp hnz
      exact (hy_win.resolve_left hnotrel) hwin
    · have hε₁ : (1 : ZMod n) = 1 ∨ (1 : ZMod n) = -1 := Or.inl rfl
      obtain ⟨hvis, hnp, hnz⟩ := hst₁_vis 1 hε₁
      by_cases hm3 : m = 3
      · have hnotrel₂ : ¬ st₁.IsRelatorMove (genB' n 1) := by
          rw [RelatorState.isRelatorMove_def, step_init_genB'_word 1 1, gridPt_mul_genB']
          exact hnp
        have hno₂ : (st₁.step (genB' n 1)).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel₂, hno₁⟩
        apply hy_win.resolve_left hnotrel₂
        rw [currentWinsREL_iff hno₂]
        refine ⟨genB' n 1, ?_, Or.inl ?_⟩
        · rw [RelatorState.isLegalMove_step_iff]
          exact ⟨(mem_symmGenSet_cyclicProdGenSet_iff hε₁ h1m).mpr (Or.inr (Or.inr (Or.inl rfl))),
            genB'_ne_inv hm h1m⟩
        · rw [RelatorState.isRelatorMove_def, step2_init_genB'_word 1 1, gridPt_mul_genB']
          have h3 : gridPt (1 : ZMod n) (1 : ZMod m) 0 (2 + 1) = 1 := by
            rw [← gridPt_zero_zero (1 : ZMod n) (1 : ZMod m), gridPt_eq_iff hε₁ h1m]
            exact ⟨rfl, zmod_intCast_eq_of_dvd_sub ⟨1, by omega⟩⟩
          rw [h3]
          exact RelatorState.one_mem_visited _
      · have hm4 : 4 ≤ m := by omega
        obtain ⟨hnotrel, hwin⟩ := enter_ladder_ba hn hm hε₁ h1m hdiv (s := 1)
          (by omega) (by omega) hno₁ (step_init_genB'_word 1 1) hvis hnp hnz
          (gridPt_ne_of_snd_ne hε₁ h1m (by omega) (by omega) (by omega))
        exact (hy_win.resolve_left hnotrel) hwin
    · exact absurd rfl hy_leg.2

/-- In `REL(ℤ_n × ℤ_m, {(1, 0), (0, 1)})` with `n, m ≥ 3`, if `n ≡ ±1 (mod m)`, then Player 1 has
a winning strategy. -/
theorem hasWinningStrategyREL_cyclicProd_p1 {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmod : (n : ℤ) ≡ 1 [ZMOD (m : ℤ)] ∨ (n : ℤ) ≡ -1 [ZMOD (m : ℤ)]) :
    HasWinningStrategyREL (cyclicProdGenSet n m) 0 := by
  rcases hmod with h1 | hm1
  · exact hasWinningStrategyREL_cyclicProd_p1_of_modEq_one hn hm h1
  · exact hasWinningStrategyREL_cyclicProd_p1_of_modEq_neg_one hn hm hm1

/-- In `REL(ℤ_n × ℤ_m, {(1, 0), (0, 1)})` with `n, m ≥ 3`, if `m ∣ n`, then Player 2 has a
winning strategy. -/
theorem hasWinningStrategyREL_cyclicProd_p2_of_dvd {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hdvd : m ∣ n) :
    HasWinningStrategyREL (cyclicProdGenSet n m) 1 := by
  have hdiv : (m : ℤ) ∣ (n : ℤ) + 0 := by obtain ⟨k, rfl⟩ := hdvd; exact ⟨k, by push_cast; ring⟩
  rw [hasWinningStrategyREL_p2_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  rintro ⟨y, hy_leg, hy_win⟩
  rw [RelatorState.isLegalMove_initial_iff] at hy_leg
  let st₀ := initialState (Multiplicative (ZMod n) × Multiplicative (ZMod m))
  have hy_cases := (mem_symmGenSet_cyclicProdGenSet_iff (Or.inl rfl) (Or.inl rfl)).mp hy_leg
  have hy_ab : (∃ ε₁ : ZMod n, (ε₁ = 1 ∨ ε₁ = -1) ∧ y = genA' m ε₁) ∨
      (∃ ε₂ : ZMod m, (ε₂ = 1 ∨ ε₂ = -1) ∧ y = genB' n ε₂) := by
    rcases hy_cases with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨1, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨-1, Or.inr rfl, genA'_inv_eq 1⟩
    · exact Or.inr ⟨1, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨-1, Or.inr rfl, genB'_inv_eq 1⟩
  have hst₀_props : ∀ {ε₁ : ZMod n} {ε₂ : ZMod m}, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      (∀ v ∈ st₀.visited, ∃ (i : ℕ) (j : ℤ), i ≤ 0 ∧ v = gridPt ε₁ ε₂ i j) ∧
      gridPt ε₁ ε₂ 0 1 ∉ st₀.visited ∧ gridPt ε₁ ε₂ 0 (-1) ∉ st₀.visited := by
    intro ε₁ ε₂ hε₁ hε₂
    simp only [st₀, RelatorState.visited_initial, ← gridPt_zero_zero ε₁ ε₂, List.mem_singleton]
    exact ⟨fun v hv ↦ hv ▸ ⟨0, 0, le_rfl, rfl⟩,
      gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega),
      gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega)⟩
  rcases hy_ab with ⟨ε₁, hε₁, rfl⟩ | ⟨ε₂, hε₂, rfl⟩
  · obtain ⟨hvis, hnp, hnz⟩ := hst₀_props hε₁ (Or.inl rfl)
    obtain ⟨hnotrel, hwin⟩ := enter_ladder_ab hn hm hε₁ (Or.inl rfl) hdiv (s := 1)
      (by omega) (by omega) RelatorState.isNoRepeat_initial
      (by rw [RelatorState.word_initial, ← gridPt_zero_zero ε₁ 1]; rfl) hvis hnp hnz
    exact (hy_win.resolve_left hnotrel) hwin
  · obtain ⟨hvis, hnp, hnz⟩ := hst₀_props (Or.inl rfl) hε₂
    obtain ⟨hnotrel, hwin⟩ := enter_ladder_ba hn hm (Or.inl rfl) hε₂ hdiv (s := 1)
      (by omega) (by omega) RelatorState.isNoRepeat_initial
      (by rw [RelatorState.word_initial, ← gridPt_zero_zero 1 ε₂]; rfl) hvis hnp hnz
      (gridPt_ne_of_snd_ne (Or.inl rfl) hε₂ (by omega) (by omega) (by omega))
    exact (hy_win.resolve_left hnotrel) hwin

/-- In `REL(ℤ_n × ℤ_m, {(1, 0), (0, 1)})` with `n, m ≥ 3`, if `n ≡ 0 (mod m)`, then Player 2 has a
winning strategy. -/
theorem hasWinningStrategyREL_cyclicProd_p2 {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 3 ≤ n) (hm : 3 ≤ m) (hmod : (n : ℤ) ≡ 0 [ZMOD (m : ℤ)]) :
    HasWinningStrategyREL (cyclicProdGenSet n m) 1 := by
  have hdvd : m ∣ n := Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp hmod)
  exact hasWinningStrategyREL_cyclicProd_p2_of_dvd hn hm hdvd

end MainTheorem

/-! ### 4. Small-Factor Cases `m = 2` and `n = m = 2` (Remark 5.2) -/

section SmallFactors

private lemma zmod_two_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

/-- Underlying vertex bijection between `DihedralGroup n` and
`Multiplicative (ZMod n) × Multiplicative (ZMod 2)` sending `r i ↦ (i, 0)` and `sr i ↦ (-i, 1)`. -/
def dihedralEquivCyclicProd (n : ℕ) :
    DihedralGroup n ≃ Multiplicative (ZMod n) × Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r i => (Multiplicative.ofAdd i, Multiplicative.ofAdd 0)
    | DihedralGroup.sr i => (Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1)
  invFun p :=
    if Multiplicative.toAdd p.2 = 0 then
      DihedralGroup.r (Multiplicative.toAdd p.1)
    else
      DihedralGroup.sr (-Multiplicative.toAdd p.1)
  left_inv x := by
    cases x <;> simp
  right_inv := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · rfl
    · dsimp only
      split_ifs with h
      · exact absurd h (by decide)
      · dsimp only
        rw [toAdd_ofAdd, neg_neg]

private lemma cyclicProd_two_adj_iff (n : ℕ) (x₁ x₂ : ZMod n) (y₁ y₂ : ZMod 2) :
    (SimpleGraph.mulCayley (cyclicProdGenSet n 2)).Adj
        (Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁)
        (Multiplicative.ofAdd x₂, Multiplicative.ofAdd y₂) ↔
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) ∧
        (((x₁ + 1 = x₂ ∨ x₁ = x₂ + 1) ∧ y₁ = y₂) ∨ (x₁ = x₂ ∧ y₁ ≠ y₂)) := by
  rw [SimpleGraph.mulCayley_adj']
  simp only [ne_eq, Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff, not_and_or,
    cyclicProdGenSet, cyclicProdGenA, cyclicProdGenB, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Prod.mk_mul_mk, mul_one, ← ofAdd_add]
  refine and_congr_right fun _ ↦ ?_
  fin_cases y₁ <;> fin_cases y₂ <;> {
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h01_add : (0 : ZMod 2) + 1 = 1 := by decide
    have h11_add : (1 : ZMod 2) + 1 = 0 := by decide
    tauto
  }

/-- Undirected Cayley graph isomorphism between `(DihedralGroup n, {r 1, sr 0})` and
`(ℤ_n × ℤ_2, {(1, 0), (0, 1)})`. -/
def dihedralMulCayleyIsoCyclicProd (n : ℕ) :
    SimpleGraph.Iso
      (SimpleGraph.mulCayley ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup n)))
      (SimpleGraph.mulCayley (cyclicProdGenSet n 2)) where
  toEquiv := dihedralEquivCyclicProd n
  map_rel_iff' := by
    intro u v
    cases u with
    | r i =>
      cases v with
      | r j =>
        change (SimpleGraph.mulCayley (cyclicProdGenSet n 2)).Adj
            (Multiplicative.ofAdd i, Multiplicative.ofAdd 0)
            (Multiplicative.ofAdd j, Multiplicative.ofAdd 0) ↔ _
        rw [cyclicProd_two_adj_iff, SimpleGraph.mulCayley_adj']
        simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr]
      | sr j =>
        change (SimpleGraph.mulCayley (cyclicProdGenSet n 2)).Adj
            (Multiplicative.ofAdd i, Multiplicative.ofAdd 0)
            (Multiplicative.ofAdd (-j), Multiplicative.ofAdd 1) ↔ _
        rw [cyclicProd_two_adj_iff, SimpleGraph.mulCayley_adj']
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        simp only [h01, or_true, true_and, and_true, and_false, false_or, ne_eq, reduceCtorEq,
          not_false_eq_true, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_sr, DihedralGroup.sr.injEq, DihedralGroup.r.injEq, or_self,
          zero_sub]
        exact ⟨fun h ↦ Or.inl (by rw [h, neg_neg]),
          fun h ↦ by rcases h with h | h <;> [rw [← h, neg_neg]; exact h]⟩
    | sr i =>
      cases v with
      | r j =>
        change (SimpleGraph.mulCayley (cyclicProdGenSet n 2)).Adj
            (Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1)
            (Multiplicative.ofAdd j, Multiplicative.ofAdd 0) ↔ _
        rw [cyclicProd_two_adj_iff, SimpleGraph.mulCayley_adj']
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h10, or_true, true_and, and_true, and_false, false_or, ne_eq, reduceCtorEq,
          not_false_eq_true, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_r, DihedralGroup.sr_mul_sr,
          DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq, DihedralGroup.r.injEq, or_self,
          zero_sub]
        exact ⟨fun h ↦ Or.inl h,
          fun h ↦ by rcases h with h | h <;> [exact h; rw [h, neg_neg]]⟩
      | sr j =>
        change (SimpleGraph.mulCayley (cyclicProdGenSet n 2)).Adj
            (Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1)
            (Multiplicative.ofAdd (-j), Multiplicative.ofAdd 1) ↔ _
        rw [cyclicProd_two_adj_iff, SimpleGraph.mulCayley_adj']
        simp only [ne_eq, not_true_eq_false, or_false, and_true, and_false,
          DihedralGroup.sr.injEq, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
          exists_eq_left, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, reduceCtorEq]
        refine ⟨fun ⟨hne, h⟩ ↦ ⟨fun hij ↦ hne (by rw [hij]), ?_⟩,
          fun ⟨hne, h⟩ ↦ ⟨fun hij ↦ hne (neg_inj.mp hij), ?_⟩⟩
        · rcases h with h | h
          · right
            calc i = -(-i + 1) + 1 := by ring
              _ = -(-j) + 1 := by rw [h]
              _ = j + 1 := by ring
          · left
            calc i + 1 = -(-i) + 1 := by ring
              _ = -(-j + 1) + 1 := by rw [h]
              _ = j := by ring
        · rcases h with rfl | rfl
          · right; ring
          · left; ring

/-- For `n ≥ 2`, `player` has a winning strategy in `REL(D_n, {r, s})` iff `player` has a winning
strategy in `REL(ℤ_n × ℤ_2, {(1, 0), (0, 1)})`. -/
theorem hasWinningStrategyREL_dihedral_iff_cyclicProd {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (player : Fin 2) :
    HasWinningStrategyREL ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup n)) player ↔
      HasWinningStrategyREL (cyclicProdGenSet n 2) player := by
  have h1D : (1 : DihedralGroup n) ∉
      ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup n)) := by
    have h10 : (1 : ZMod n) ≠ 0 := by
      intro h
      have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    rintro (h | h)
    · exact h10 (DihedralGroup.r.inj h).symm
    · exact nomatch h
  exact hasWinningStrategyREL_iff_of_mulCayleyIso h1D
    (one_notMem_cyclicProdGenSet hn (by decide)) (dihedralMulCayleyIsoCyclicProd n) player

/-- Gray-code bijection between `ℤ_2 × ℤ_2` and `ℤ_4` (written multiplicatively). -/
def cyclicProdTwoTwoEquivZModFour :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃ Multiplicative (ZMod 4) where
  toFun p :=
    match (Multiplicative.toAdd p.1).val, (Multiplicative.toAdd p.2).val with
    | 0, 0 => Multiplicative.ofAdd 0
    | 1, 0 => Multiplicative.ofAdd 1
    | 1, 1 => Multiplicative.ofAdd 2
    | _, _ => Multiplicative.ofAdd 3
  invFun z :=
    match (Multiplicative.toAdd z).val with
    | 0 => (Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)
    | 1 => (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
    | 2 => (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    | _ => (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
  left_inv := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    fin_cases a <;> fin_cases b <;> decide
  right_inv := by
    intro z
    obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective z
    fin_cases c <;> decide

/-- Gray-code Cayley graph isomorphism between `(ℤ_2 × ℤ_2, {(1, 0), (0, 1)})` and
`(ℤ_4, {1})`. -/
def cyclicProdTwoTwoMulCayleyIsoZModFour :
    SimpleGraph.Iso
      (SimpleGraph.mulCayley (cyclicProdGenSet 2 2))
      (SimpleGraph.mulCayley ({Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4))))
    where
  toEquiv := cyclicProdTwoTwoEquivZModFour
  map_rel_iff' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    obtain ⟨a₁, rfl⟩ := Multiplicative.ofAdd.surjective x₁
    obtain ⟨b₁, rfl⟩ := Multiplicative.ofAdd.surjective y₁
    obtain ⟨a₂, rfl⟩ := Multiplicative.ofAdd.surjective x₂
    obtain ⟨b₂, rfl⟩ := Multiplicative.ofAdd.surjective y₂
    simp only [SimpleGraph.mulCayley_adj', cyclicProdGenSet, cyclicProdGenA, cyclicProdGenB,
      Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide

private lemma zmod_four_mirror_step (g : Multiplicative (ZMod 4))
    (hg : g = Multiplicative.ofAdd 1 ∨ g = Multiplicative.ofAdd 3)
    (hwin : (initialState (Multiplicative (ZMod 4))).IsRelatorMove g ∨
      ¬ currentWinsREL ({Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4)))
        ((initialState (Multiplicative (ZMod 4))).step g)) : False := by
  have hnot1 : ¬ (initialState (Multiplicative (ZMod 4))).IsRelatorMove g := by
    rw [RelatorState.isRelatorMove_def, RelatorState.visited_initial, RelatorState.word_initial]
    rcases hg with rfl | rfl <;> decide
  have hno1 : ((initialState (Multiplicative (ZMod 4))).step g).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, RelatorState.isNoRepeat_initial⟩
  apply hwin.resolve_left hnot1
  rw [currentWinsREL_iff hno1]
  have hnot2 : ¬ ((initialState (Multiplicative (ZMod 4))).step g).IsRelatorMove g := by
    rw [RelatorState.isRelatorMove_def, RelatorState.visited_step, RelatorState.visited_initial,
      RelatorState.word_step, RelatorState.word_initial]
    rcases hg with rfl | rfl <;> decide
  have hno2 : (((initialState (Multiplicative (ZMod 4))).step g).step g).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno1⟩
  refine ⟨g, ?_, Or.inr ?_⟩
  · rw [RelatorState.isLegalMove_step_iff, mem_symmGenSet, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    rcases hg with rfl | rfl <;> decide
  · rw [currentWinsREL_iff hno2]
    rintro ⟨s₃, hs₃_leg, hs₃_win⟩
    rw [RelatorState.isLegalMove_step_iff, mem_symmGenSet, Set.mem_singleton_iff,
      Set.mem_singleton_iff] at hs₃_leg
    have hs₃_eq : s₃ = g := by
      obtain ⟨x₃, rfl⟩ := Multiplicative.ofAdd.surjective s₃
      rcases hg with rfl | rfl <;> fin_cases x₃ <;> revert hs₃_leg <;> decide
    subst s₃
    have hnot3 :
        ¬ (((initialState (Multiplicative (ZMod 4))).step g).step g).IsRelatorMove g := by
      rw [RelatorState.isRelatorMove_def, RelatorState.visited_step, RelatorState.visited_step,
        RelatorState.visited_initial, RelatorState.word_step, RelatorState.word_step,
        RelatorState.word_initial]
      rcases hg with rfl | rfl <;> decide
    have hno3 :
        ((((initialState (Multiplicative (ZMod 4))).step g).step g).step g).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnot3, hno2⟩
    apply hs₃_win.resolve_left hnot3
    rw [currentWinsREL_iff hno3]
    refine ⟨g, ?_, Or.inl ?_⟩
    · rw [RelatorState.isLegalMove_step_iff, mem_symmGenSet, Set.mem_singleton_iff,
        Set.mem_singleton_iff]
      rcases hg with rfl | rfl <;> decide
    · rw [RelatorState.isRelatorMove_def, RelatorState.visited_step, RelatorState.visited_step,
        RelatorState.visited_step, RelatorState.visited_initial, RelatorState.word_step,
        RelatorState.word_step, RelatorState.word_step, RelatorState.word_initial]
      rcases hg with rfl | rfl <;> decide

/-- Player 2 has a winning strategy in `REL(ℤ_4, {1})`. -/
theorem hasWinningStrategyREL_zmod_four_p2 :
    HasWinningStrategyREL
      ({Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4))) 1 := by
  rw [hasWinningStrategyREL_p2_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  rintro ⟨s₁, hs₁_leg, hs₁_win⟩
  rw [RelatorState.isLegalMove_initial_iff, mem_symmGenSet] at hs₁_leg
  have hs₁_cases : s₁ = Multiplicative.ofAdd (1 : ZMod 4) ∨
      s₁ = Multiplicative.ofAdd (3 : ZMod 4) := by
    obtain ⟨x₁, rfl⟩ := Multiplicative.ofAdd.surjective s₁
    fin_cases x₁ <;> revert hs₁_leg <;> decide
  exact zmod_four_mirror_step s₁ hs₁_cases hs₁_win

/-- Player 2 has a winning strategy in `REL(ℤ_2 × ℤ_2, {(1, 0), (0, 1)})`. -/
theorem hasWinningStrategyREL_cyclicProd_two_two_p2 :
    HasWinningStrategyREL (cyclicProdGenSet 2 2) 1 := by
  have h1Z4 : (1 : Multiplicative (ZMod 4)) ∉
      ({Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4))) := by decide
  rw [hasWinningStrategyREL_iff_of_mulCayleyIso
    (one_notMem_cyclicProdGenSet (by decide) (by decide)) h1Z4
    cyclicProdTwoTwoMulCayleyIsoZModFour 1]
  exact hasWinningStrategyREL_zmod_four_p2

end SmallFactors

/-! ### 5. Classification for `ℤ_n × ℤ_4` (Proposition 5.3) -/

section ZModFour

private lemma hasWinningStrategyREL_cyclicProd_four_p2_of_mod_two {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hmod : n % 4 = 2) :
    HasWinningStrategyREL (cyclicProdGenSet n 4) 1 := by
  have hn6 : 6 ≤ n := by omega
  have hdiv_sub : (4 : ℤ) ∣ (n : ℤ) + (-2) := ⟨(n - 2) / 4, by omega⟩
  have hdiv_add : (4 : ℤ) ∣ (n : ℤ) + 2 := ⟨(n + 2) / 4, by omega⟩
  rw [hasWinningStrategyREL_p2_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  rintro ⟨y₁, hy₁_leg, hy₁_win⟩
  rw [RelatorState.isLegalMove_initial_iff] at hy₁_leg
  let st₀ := initialState (Multiplicative (ZMod n) × Multiplicative (ZMod 4))
  have hy₁_cases :=
    (mem_symmGenSet_cyclicProdGenSet_iff (Or.inl rfl) (Or.inl rfl)).mp hy₁_leg
  have hy₁_ab : (∃ ε₁ : ZMod n, (ε₁ = 1 ∨ ε₁ = -1) ∧ y₁ = genA' 4 ε₁) ∨
      (∃ ε₂ : ZMod 4, (ε₂ = 1 ∨ ε₂ = -1) ∧ y₁ = genB' n ε₂) := by
    rcases hy₁_cases with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨1, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨-1, Or.inr rfl, genA'_inv_eq 1⟩
    · exact Or.inr ⟨1, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨-1, Or.inr rfl, genB'_inv_eq 1⟩
  rcases hy₁_ab with ⟨ε₁, hε₁, rfl⟩ | ⟨ε₂, hε₂, rfl⟩
  · -- Subcase A: Player 1 opens with `a' = genA' 4 ε₁`; Player 2 plays `a'` (`s - t = 2`)
    have hnotrel₁ : ¬ st₀.IsRelatorMove (genA' 4 ε₁) := by
      rw [RelatorState.isRelatorMove_def, RelatorState.visited_initial, RelatorState.word_initial,
        ← gridPt_zero_zero ε₁ (1 : ZMod 4), gridPt_mul_genA', List.mem_singleton]
      exact gridPt_ne_of_fst_ne hε₁ (Or.inl rfl) (by omega) (by omega) (by omega)
    have hno₁ : (st₀.step (genA' 4 ε₁)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel₁, RelatorState.isNoRepeat_initial⟩
    apply hy₁_win.resolve_left hnotrel₁
    rw [currentWinsREL_iff hno₁]
    have hnotrel₂ : ¬ (st₀.step (genA' 4 ε₁)).IsRelatorMove (genA' 4 ε₁) := by
      rw [RelatorState.isRelatorMove_def, step_init_genA'_visited ε₁ (1 : ZMod 4),
        step_init_genA'_word ε₁ (1 : ZMod 4), gridPt_mul_genA']
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨gridPt_ne_of_fst_ne hε₁ (Or.inl rfl) (by omega) (by omega) (by omega),
        gridPt_ne_of_fst_ne hε₁ (Or.inl rfl) (by omega) (by omega) (by omega)⟩
    have hno₂ : ((st₀.step (genA' 4 ε₁)).step (genA' 4 ε₁)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel₂, hno₁⟩
    let st₂ := (st₀.step (genA' 4 ε₁)).step (genA' 4 ε₁)
    have hst₂_vis : ∀ (ε₂ : ZMod 4), (ε₂ = 1 ∨ ε₂ = -1) →
        (∀ v ∈ st₂.visited, ∃ (i : ℕ) (j : ℤ), i ≤ 2 ∧ v = gridPt ε₁ ε₂ i j) ∧
        gridPt ε₁ ε₂ 2 1 ∉ st₂.visited ∧ gridPt ε₁ ε₂ 0 (-1) ∉ st₂.visited := by
      intro ε₂ hε₂
      rw [step2_init_genA'_visited ε₁ ε₂]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun v hv ↦ by
          rcases hv with rfl | rfl | rfl
          exacts [⟨2, 0, le_rfl, rfl⟩, ⟨1, 0, by omega, rfl⟩, ⟨0, 0, by omega, rfl⟩],
        ⟨gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega)⟩,
        ⟨gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega)⟩⟩
    refine ⟨genA' 4 ε₁, ?_, Or.inr ?_⟩
    · rw [RelatorState.isLegalMove_step_iff]
      exact ⟨(mem_symmGenSet_cyclicProdGenSet_iff hε₁ (Or.inl rfl)).mpr (Or.inl rfl),
        genA'_ne_inv hn hε₁⟩
    · rw [currentWinsREL_iff hno₂]
      rintro ⟨y₃, hy₃_leg, hy₃_win⟩
      rw [RelatorState.isLegalMove_step_iff] at hy₃_leg
      rcases (mem_symmGenSet_cyclicProdGenSet_iff hε₁ (Or.inl rfl)).mp hy₃_leg.1 with
        rfl | rfl | hy₃_b
      · obtain ⟨hvis, hnp, hnz⟩ := hst₂_vis 1 (Or.inl rfl)
        obtain ⟨hnotrel, hwin⟩ := enter_ladder_ab hn (by decide) hε₁ (Or.inl rfl) hdiv_sub
          (s := 3) (by omega) (by omega) hno₂ (step2_init_genA'_word ε₁ 1) hvis hnp hnz
        exact (hy₃_win.resolve_left hnotrel) hwin
      · exact absurd rfl hy₃_leg.2
      · have hex_ε₂ : ∃ ε₂ : ZMod 4, (ε₂ = 1 ∨ ε₂ = -1) ∧ y₃ = genB' n ε₂ := by
          rcases hy₃_b with rfl | rfl
          · exact ⟨1, Or.inl rfl, rfl⟩
          · exact ⟨-1, Or.inr rfl, genB'_inv_eq 1⟩
        obtain ⟨ε₂, hε₂, rfl⟩ := hex_ε₂
        obtain ⟨hvis, hnp, hnz⟩ := hst₂_vis ε₂ hε₂
        obtain ⟨hnotrel, hwin⟩ := enter_ladder_ba hn (by decide) hε₁ hε₂ hdiv_sub
          (s := 3) (by omega) (by omega) hno₂ (step2_init_genA'_word ε₁ ε₂) hvis hnp hnz
          (gridPt_ne_of_fst_ne hε₁ hε₂ (by omega) (by omega) (by omega))
        exact (hy₃_win.resolve_left hnotrel) hwin
  · -- Subcase B: Player 1 opens with `b' = genB' n ε₂`; Player 2 plays `b'` (`t - s = 2`)
    have hnotrel₁ : ¬ st₀.IsRelatorMove (genB' n ε₂) := by
      rw [RelatorState.isRelatorMove_def, RelatorState.visited_initial, RelatorState.word_initial,
        ← gridPt_zero_zero (1 : ZMod n) ε₂, gridPt_mul_genB', List.mem_singleton]
      exact gridPt_ne_of_snd_ne (Or.inl rfl) hε₂ (by omega) (by omega) (by omega)
    have hno₁ : (st₀.step (genB' n ε₂)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel₁, RelatorState.isNoRepeat_initial⟩
    apply hy₁_win.resolve_left hnotrel₁
    rw [currentWinsREL_iff hno₁]
    have hnotrel₂ : ¬ (st₀.step (genB' n ε₂)).IsRelatorMove (genB' n ε₂) := by
      rw [RelatorState.isRelatorMove_def, step_init_genB'_visited (1 : ZMod n) ε₂,
        step_init_genB'_word (1 : ZMod n) ε₂, gridPt_mul_genB']
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨gridPt_ne_of_snd_ne (Or.inl rfl) hε₂ (by omega) (by omega) (by omega),
        gridPt_ne_of_snd_ne (Or.inl rfl) hε₂ (by omega) (by omega) (by omega)⟩
    have hno₂ : ((st₀.step (genB' n ε₂)).step (genB' n ε₂)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel₂, hno₁⟩
    let st₂ := (st₀.step (genB' n ε₂)).step (genB' n ε₂)
    have hst₂_vis : ∀ (ε₁ : ZMod n), (ε₁ = 1 ∨ ε₁ = -1) →
        (∀ v ∈ st₂.visited, ∃ (i : ℕ) (j : ℤ), i ≤ 0 ∧ v = gridPt ε₁ ε₂ i j) ∧
        gridPt ε₁ ε₂ 0 3 ∉ st₂.visited ∧ gridPt ε₁ ε₂ 0 (-1) ∉ st₂.visited := by
      intro ε₁ hε₁
      rw [step2_init_genB'_visited ε₁ ε₂]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun v hv ↦ by
          rcases hv with rfl | rfl | rfl
          exacts [⟨0, 2, le_rfl, rfl⟩, ⟨0, 1, le_rfl, rfl⟩, ⟨0, 0, le_rfl, rfl⟩],
        ⟨gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega)⟩,
        ⟨gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega),
          gridPt_ne_of_snd_ne hε₁ hε₂ (by omega) (by omega) (by omega)⟩⟩
    refine ⟨genB' n ε₂, ?_, Or.inr ?_⟩
    · rw [RelatorState.isLegalMove_step_iff]
      exact ⟨(mem_symmGenSet_cyclicProdGenSet_iff (Or.inl rfl) hε₂).mpr
        (Or.inr (Or.inr (Or.inl rfl))), genB'_ne_inv (by decide) hε₂⟩
    · rw [currentWinsREL_iff hno₂]
      rintro ⟨y₃, hy₃_leg, hy₃_win⟩
      rw [RelatorState.isLegalMove_step_iff] at hy₃_leg
      have hy₃_cases :=
        (mem_symmGenSet_cyclicProdGenSet_iff (Or.inl rfl) hε₂).mp hy₃_leg.1
      have hy₃_split : (∃ ε₁ : ZMod n, (ε₁ = 1 ∨ ε₁ = -1) ∧ y₃ = genA' 4 ε₁) ∨
          y₃ = genB' n ε₂ ∨ y₃ = (genB' n ε₂)⁻¹ := by
        rcases hy₃_cases with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨1, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨-1, Or.inr rfl, genA'_inv_eq 1⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hy₃_split with ⟨ε₁, hε₁, rfl⟩ | rfl | rfl
      · obtain ⟨hvis, hnp, hnz⟩ := hst₂_vis ε₁ hε₁
        obtain ⟨hnotrel, hwin⟩ := enter_ladder_ab hn (by decide) hε₁ hε₂ hdiv_add
          (s := 1) (by omega) (by omega) hno₂ (step2_init_genB'_word ε₁ ε₂) hvis hnp hnz
        exact (hy₃_win.resolve_left hnotrel) hwin
      · -- Turn 3: Player 1 plays `b'` -> `(0, 3)`; Player 2 plays `b'` -> `(0, 4) = 1` and wins!
        have hε₁ : (1 : ZMod n) = 1 ∨ (1 : ZMod n) = -1 := Or.inl rfl
        obtain ⟨-, hnp, -⟩ := hst₂_vis 1 hε₁
        have hnotrel₃ : ¬ st₂.IsRelatorMove (genB' n ε₂) := by
          rw [RelatorState.isRelatorMove_def, step2_init_genB'_word 1 ε₂, gridPt_mul_genB']
          exact hnp
        have hno₃ : (st₂.step (genB' n ε₂)).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel₃, hno₂⟩
        apply hy₃_win.resolve_left hnotrel₃
        rw [currentWinsREL_iff hno₃]
        refine ⟨genB' n ε₂, ?_, Or.inl ?_⟩
        · rw [RelatorState.isLegalMove_step_iff]
          exact ⟨(mem_symmGenSet_cyclicProdGenSet_iff hε₁ hε₂).mpr
            (Or.inr (Or.inr (Or.inl rfl))), genB'_ne_inv (by decide) hε₂⟩
        · rw [RelatorState.isRelatorMove_def, RelatorState.word_step,
            step2_init_genB'_word 1 ε₂, gridPt_mul_genB', gridPt_mul_genB']
          have h4 : gridPt (1 : ZMod n) ε₂ 0 (2 + 1 + 1) = 1 := by
            rw [← gridPt_zero_zero (1 : ZMod n) ε₂, gridPt_eq_iff hε₁ hε₂]
            exact ⟨rfl, zmod_intCast_eq_of_dvd_sub ⟨1, by omega⟩⟩
          rw [h4]
          exact RelatorState.one_mem_visited _
      · exact absurd rfl hy₃_leg.2

/-- In `REL(ℤ_n × ℤ_4, {(1, 0), (0, 1)})` with `n ≥ 3`, if `n ≡ ±1 (mod 4)`, then Player 1 has a
winning strategy. -/
theorem hasWinningStrategyREL_cyclicProd_four_p1 {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hmod : (n : ℤ) ≡ 1 [ZMOD 4] ∨ (n : ℤ) ≡ -1 [ZMOD 4]) :
    HasWinningStrategyREL (cyclicProdGenSet n 4) 0 :=
  hasWinningStrategyREL_cyclicProd_p1 hn (by decide) hmod

/-- In `REL(ℤ_n × ℤ_4, {(1, 0), (0, 1)})` with `n ≥ 3`, if `n ≡ 0 (mod 4)` or `n ≡ 2 (mod 4)`,
then Player 2 has a winning strategy. -/
theorem hasWinningStrategyREL_cyclicProd_four_p2 {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hmod : (n : ℤ) ≡ 0 [ZMOD 4] ∨ (n : ℤ) ≡ 2 [ZMOD 4]) :
    HasWinningStrategyREL (cyclicProdGenSet n 4) 1 := by
  rcases hmod with h0 | h2
  · exact hasWinningStrategyREL_cyclicProd_p2 hn (by decide) h0
  · have hrem : n % 4 = 2 := by
      have hdvd : (4 : ℤ) ∣ (n : ℤ) - 2 := h2.symm.dvd
      omega
    exact hasWinningStrategyREL_cyclicProd_four_p2_of_mod_two hn hrem

end ZModFour

end Papers.arxiv_2011_08915
