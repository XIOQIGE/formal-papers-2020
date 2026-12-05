module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram S. Dubey, Giorgio Laguzzi, "Equitable
   preference relations on infinite utility streams", arXiv:2012.06481 (v1),
   https://arxiv.org/abs/2012.06481. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Chain.DedekindCut
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2012_06481.ImpossibilityExamples
public import Papers.arxiv_2012_06481.MonotoneInvariance
public import Papers.arxiv_2012_06481.PrefixLexSWR

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Real-Valued Representations for Weak Equity

Formalization of Section 4.3 (`\label{T4}` and `\label{T5}`, together with Footnote 8 and
Remark `\label{R3}`) of Ram S. Dubey and Giorgio Laguzzi, *"Equitable preference relations on
infinite utility streams"* (`arXiv:2012.06481v1`).

## Main declarations

- `Papers.«arxiv-2012.06481».prop4SWF`: minimum-utility social welfare function on a well-ordered
  utility domain `Y ⊆ ℝ`.
- `Papers.«arxiv-2012.06481».prop4SWF_isWESWF`, `prop4SWF_isHESWF`, `prop4SWF_isMonoSWF`,
  `prop4SWF_isANSWF`, `prop4SWF_isWeakParetoSWF`: verification that `prop4SWF` satisfies Weak
  Equity, Hammond Equity, Monotonicity, Finite Anonymity, and Weak Pareto.
- `Papers.«arxiv-2012.06481».theorem4_tfae`, `theorem4_not_wpd`: equivalence between real-valued
  representation for `WE + M + AN`, real-valued representation for `WE + M`, and well-orderedness
  of `Y` (and its failure for WPD on `{2^k : k ∈ ℤ}`).
- `Papers.«arxiv-2012.06481».remark3_contrast`: infinite-domain contrast between Weak Equity and
  Infinite Equity with Anonymity (Remark `\label{R3}`).
- `Papers.«arxiv-2012.06481».prop5SWF`, `prop5SWF_isANSWF`, `prop5SWF_isWESWF`: convex combination
  of infimum and supremum boundary distances, satisfying AN unconditionally and WE when `Y ⊆ [0, 1]`
  contains no subset order-isomorphic to `ℤ` and `0 < ρ < 1`.
- `Papers.«arxiv-2012.06481».theorem5_literal_counterexample`: counterexample `Y = {1, 2}` to the
  unrestricted literal statement of `\label{T5}` where `Y ⊂ [0, 1]` is placed inside clause `(iii)`.
- `Papers.«arxiv-2012.06481».theorem5_tfae`, `theorem5_unrestricted_tfae`: repaired
  characterizations of real-valued representability for `WE + AN` and `WE`, both for `Y ⊆ [0, 1]`
  and for arbitrary `Y ⊆ ℝ` via `Order.realToIooOrderEmbedding`.
- `Papers.«arxiv-2012.06481».footnote2SetBoldY_we_separation`, `theorem45_infinite_witnesses`:
  concrete non-vacuity and separation benchmarks on `wellOrderedIncreasingSeqDomain` and
  `footnote2SetBoldY`.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4.3 (lines 894–908) & Appendix (lines 1336–1361, Footnote 8 at line 1346):
    Theorem `\label{T4}` and Remark `\label{R3}`.
  - Section 4.3 (lines 918–927) & Appendix (lines 1364–1435): Theorem `\label{T5}`.

## Formalization notes

- **Theorem `\label{T5}` (`arXiv:2012.06481v1`, lines 918–925)**: clause `(iii)` places
  `Y ⊂ [0, 1]` inside the third equivalence condition (*"`Y ⊂ [0, 1]` does not contain a subset
  order isomorphic to `ℤ`"*) rather than assuming `Y ⊆ [0, 1]` as a standing hypothesis on `Y`.
  On `Y = {1, 2}`, clauses `(i)` and `(ii)` hold while `(iii)` fails because `Y ⊈ [0, 1]`
  (`theorem5_literal_counterexample`). Restricting to `Y ⊆ [0, 1]` restores the equivalence
  (`theorem5_tfae`), and pulling back along `Order.realToIooOrderEmbedding` extends the
  equivalence to every `Y ⊆ ℝ` (`theorem5_unrestricted_tfae`).
- **Proof of Theorem `\label{T5}`, Case `(ii)(a)` (`arXiv:2012.06481v1`, line 1409)**: the
  inequality `|\overline{Y} - z_s| ≤ \inf_n |\overline{Y} - z_n|` is written in the reverse
  direction. In `prop5SWF_isWESWF`, the contradiction is obtained directly by showing that
  equality of `prop5SWF` values forces the inner stream to attain neither its infimum nor its
  supremum, directly producing a subset of `Y` order-isomorphic to `ℤ`.
- **Proof of Theorem `\label{T4}` (`arXiv:2012.06481v1`, line 1349)**: the roles of `x` and `y` in
  the WE inequality are swapped relative to the definition of WE; `prop4SWF_isWESWF` proves the
  exact WE implication, and `theorem4_not_wpd` shows that the equivalence with well-orderedness
  is specific to WE and fails for WPD.
-/

@[expose] public section

namespace Papers.arxiv_2012_06481

section TheoremFour

/-- Minimum-utility social welfare function on `ℕ → Y` when `Y ⊆ ℝ` is well-ordered under `<`,
returning the least value attained in `Set.range x` (and defaulting to `0` if `Y = ∅`). -/
noncomputable def prop4SWF (Y : Set ℝ) [WellFoundedLT ↥Y] (x : ℕ → Y) : ℝ :=
  @dite ℝ Y.Nonempty (Classical.propDecidable _)
    (fun _ ↦ ((WellFounded.min wellFounded_lt (Set.range x) ⟨x 0, 0, rfl⟩ : ↥Y) : ℝ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `prop4SWF`. -/
theorem prop4SWF_def (Y : Set ℝ) [WellFoundedLT ↥Y] (x : ℕ → Y) :
    prop4SWF Y x =
      @dite ℝ Y.Nonempty (Classical.propDecidable _)
        (fun _ ↦ ((WellFounded.min wellFounded_lt (Set.range x) ⟨x 0, 0, rfl⟩ : ↥Y) : ℝ))
        (fun _ ↦ 0) :=
  rfl

/-- For any stream `x : ℕ → Y`, `prop4SWF Y x` equals the `WellFounded.min` element of
`Set.range x`. -/
theorem prop4SWF_eq_min (Y : Set ℝ) [WellFoundedLT ↥Y] (x : ℕ → Y) :
    prop4SWF Y x = (WellFounded.min wellFounded_lt (Set.range x) ⟨x 0, 0, rfl⟩ : ↥Y) := by
  have hY : Y.Nonempty := ⟨(x 0 : ℝ), (x 0).2⟩
  dsimp only [prop4SWF]
  split_ifs
  rfl

/-- `prop4SWF Y x` is attained at some coordinate `i : ℕ` of `x`. -/
theorem prop4SWF_mem_range (Y : Set ℝ) [WellFoundedLT ↥Y] (x : ℕ → Y) :
    ∃ i : ℕ, (x i : ℝ) = prop4SWF Y x := by
  rw [prop4SWF_eq_min]
  have hmem : WellFounded.min wellFounded_lt (Set.range x) ⟨x 0, 0, rfl⟩ ∈ Set.range x :=
    WellFounded.min_mem _ _ _
  rcases hmem with ⟨i, hi⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- `prop4SWF Y x` is a lower bound for all coordinates of `x`. -/
theorem prop4SWF_le (Y : Set ℝ) [WellFoundedLT ↥Y] (x : ℕ → Y) (n : ℕ) :
    prop4SWF Y x ≤ (x n : ℝ) := by
  rw [prop4SWF_eq_min]
  have hnot : ¬ x n < WellFounded.min wellFounded_lt (Set.range x) ⟨x 0, 0, rfl⟩ :=
    WellFounded.not_lt_min wellFounded_lt (Set.range x) ⟨n, rfl⟩
  exact Subtype.coe_le_coe.mpr (not_lt.mp hnot)

/-- Characterization of lower bounds on `prop4SWF Y x`. -/
theorem le_prop4SWF_iff (Y : Set ℝ) [WellFoundedLT ↥Y] (x : ℕ → Y) (r : ℝ) :
    r ≤ prop4SWF Y x ↔ ∀ n : ℕ, r ≤ (x n : ℝ) := by
  constructor
  · intro hr n
    exact hr.trans (prop4SWF_le Y x n)
  · intro h
    obtain ⟨i, hi⟩ := prop4SWF_mem_range Y x
    exact hi ▸ h i

/-- Characterization of the value of `prop4SWF Y x`. -/
theorem prop4SWF_eq_iff (Y : Set ℝ) [WellFoundedLT ↥Y] (x : ℕ → Y) (r : ℝ) :
    prop4SWF Y x = r ↔ (∃ i : ℕ, (x i : ℝ) = r) ∧ ∀ n : ℕ, r ≤ (x n : ℝ) := by
  constructor
  · rintro rfl
    exact ⟨prop4SWF_mem_range Y x, prop4SWF_le Y x⟩
  · rintro ⟨⟨i, rfl⟩, hle⟩
    exact le_antisymm (prop4SWF_le Y x i) ((le_prop4SWF_iff Y x (x i : ℝ)).mpr hle)

/-- `prop4SWF` evaluates constant streams to their constant value. -/
@[simp]
theorem prop4SWF_const (Y : Set ℝ) [WellFoundedLT ↥Y] (y : Y) :
    prop4SWF Y (fun _ ↦ y) = (y : ℝ) :=
  (prop4SWF_eq_iff Y (fun _ ↦ y) (y : ℝ)).mpr ⟨⟨0, rfl⟩, fun _ ↦ le_rfl⟩

/-- When `Y` is well-ordered, `prop4SWF Y` satisfies Weak Equity (`WE`). -/
theorem prop4SWF_isWESWF (Y : Set ℝ) [WellFoundedLT ↥Y] : IsWESWF (prop4SWF Y) := by
  rintro x y ⟨α, huniv, hpair⟩
  rw [strictPart_swfRel]
  obtain ⟨i, hi⟩ := prop4SWF_mem_range Y x
  have hidom : i ∈ α.Dom := huniv ▸ Set.mem_univ i
  rcases hpair.2.1 i hidom with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
  · exact lt_of_le_of_lt (prop4SWF_le Y y i) (hi ▸ h1)
  · have hlt : (x (α.apply i hidom) : ℝ) < prop4SWF Y x := hi ▸ h2
    exact absurd hlt (not_lt.mpr (prop4SWF_le Y x (α.apply i hidom)))

/-- When `Y` is well-ordered, `prop4SWF Y` satisfies Monotonicity (`M`). -/
theorem prop4SWF_isMonoSWF (Y : Set ℝ) [WellFoundedLT ↥Y] : IsMonoSWF (prop4SWF Y) := by
  intro x y hxy
  rw [swfRel_iff]
  obtain ⟨m, hm⟩ := prop4SWF_mem_range Y x
  exact (prop4SWF_le Y y m).trans ((hxy m).trans hm.le)

/-- When `Y` is well-ordered, `prop4SWF Y` satisfies Finite Anonymity (`AN`). -/
theorem prop4SWF_isANSWF (Y : Set ℝ) [WellFoundedLT ↥Y] : IsANSWF (prop4SWF Y) := by
  change IsAN (swfRel (prop4SWF Y))
  rw [isAN_iff_swap]
  intro x i j
  let y : ℕ → Y := fun k ↦ x (Equiv.swap i j k)
  rw [antisymmRel_swfRel]
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := prop4SWF_mem_range Y y
    exact hm ▸ prop4SWF_le Y x (Equiv.swap i j m)
  · obtain ⟨m, hm⟩ := prop4SWF_mem_range Y x
    have hsw : (y (Equiv.swap i j m) : ℝ) = (x m : ℝ) := by
      simp [y]
    exact hm ▸ hsw ▸ prop4SWF_le Y y (Equiv.swap i j m)

/-- When `Y` is well-ordered, `prop4SWF Y` satisfies Weak Pareto. -/
theorem prop4SWF_isWeakParetoSWF (Y : Set ℝ) [WellFoundedLT ↥Y] :
    IsWeakParetoSWF (prop4SWF Y) := by
  intro x y hxy
  rw [strictPart_swfRel]
  obtain ⟨m, hm⟩ := prop4SWF_mem_range Y x
  exact lt_of_le_of_lt (prop4SWF_le Y y m) (hm ▸ hxy m)

/-- **Footnote 8**: When `Y` is well-ordered, `prop4SWF Y` also satisfies Hammond Equity (`HE`). -/
theorem prop4SWF_isHESWF (Y : Set ℝ) [WellFoundedLT ↥Y] : IsHESWF (prop4SWF Y) := by
  rintro x y ⟨i, j, hij1, hij2, hij3, hrest⟩
  rw [swfRel_iff]
  obtain ⟨m, hm⟩ := prop4SWF_mem_range Y y
  rcases eq_or_ne m i with rfl | hmi
  · have hle : (x m : ℝ) ≤ (y m : ℝ) := hij3.le
    exact (prop4SWF_le Y x m).trans (hm ▸ hle)
  · rcases eq_or_ne m j with rfl | hmj
    · have hle : (x i : ℝ) ≤ (y m : ℝ) := (hij3.trans hij2).le
      exact (prop4SWF_le Y x i).trans (hm ▸ hle)
    · have hmx : (x m : ℝ) = (y m : ℝ) := (congrArg Subtype.val (hrest m hmi hmj)).symm
      exact (prop4SWF_le Y x m).trans (hm ▸ hmx.le)

/-- Characterization of real-valued representability for Weak Equity, Monotonicity, and Finite
Anonymity: for any utility domain `Y ⊆ ℝ`, existence of an SWF satisfying `WE + M + AN`,
existence of an SWF satisfying `WE + M`, and well-orderedness of `↥Y` are equivalent. -/
theorem theorem4_tfae (Y : Set ℝ) :
    [∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsMonoSWF W ∧ IsANSWF W,
      ∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsMonoSWF W,
      WellFoundedLT ↥Y].TFAE := by
  tfae_have 1 → 2 := fun ⟨W, hWE, hM, _⟩ ↦ ⟨W, hWE, hM⟩
  tfae_have 2 → 3 := by
    intro h
    by_contra hnot
    exact no_swf_we_mono_of_not_wellOrdered hnot h
  tfae_have 3 → 1 := fun _ ↦
    ⟨prop4SWF Y, prop4SWF_isWESWF Y, prop4SWF_isMonoSWF Y, prop4SWF_isANSWF Y⟩
  tfae_finish

private lemma pow2_gpd_quad_absurd {a b c d : ℤ}
    (hab : (2 : ℝ) ^ a < (2 : ℝ) ^ b) (hbc : (2 : ℝ) ^ b < (2 : ℝ) ^ c)
    (hcd : (2 : ℝ) ^ c < (2 : ℝ) ^ d)
    (hsum : (2 : ℝ) ^ a + (2 : ℝ) ^ d = (2 : ℝ) ^ b + (2 : ℝ) ^ c) : False := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hab' : a < b := (zpow_lt_zpow_iff_right₀ h12).mp hab
  have hbc' : b < c := (zpow_lt_zpow_iff_right₀ h12).mp hbc
  have hcd' : c < d := (zpow_lt_zpow_iff_right₀ h12).mp hcd
  have hbd : b ≤ d - 2 := by omega
  have hcd1 : c ≤ d - 1 := by omega
  have h2b : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (d - 2) := (zpow_le_zpow_iff_right₀ h12).mpr hbd
  have h2c : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (d - 1) := (zpow_le_zpow_iff_right₀ h12).mpr hcd1
  have hd2 : (2 : ℝ) ^ (d - 2) = (2 : ℝ) ^ d / 4 := by
    rw [show d - 2 = d + (-2 : ℤ) by ring, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hd1 : (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d / 2 := by
    rw [show d - 1 = d + (-1 : ℤ) by ring, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := zpow_pos (by norm_num) a
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := zpow_pos (by norm_num) d
  linarith

/-- The well-orderedness characterization fails when Weak Equity (`WE`) is replaced by Weak
Pigou-Dalton (`WPD`): on `Y = {2^k : k ∈ ℤ}`, `↥Y` is not well-ordered, yet `IsGPDPair` never
occurs, so a constant SWF satisfies `WPD`, `M`, and `AN`. -/
theorem theorem4_not_wpd :
    ∃ Y : Set ℝ, ¬ WellFoundedLT ↥Y ∧
      ∃ W : (ℕ → Y) → ℝ, IsWPDSWF W ∧ IsMonoSWF W ∧ IsANSWF W := by
  let Y : Set ℝ := Set.range (fun k : ℤ ↦ (2 : ℝ) ^ k)
  refine ⟨Y, ?_, fun _ ↦ 0, ?_, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  · rw [Order.wellFoundedLT_iff_not_strictAnti]
    push Not
    refine ⟨fun n ↦ ⟨(2 : ℝ) ^ (-(n : ℤ)), -(n : ℤ), rfl⟩, fun m n hmn ↦ ?_⟩
    change (2 : ℝ) ^ (-(n : ℤ)) < (2 : ℝ) ^ (-(m : ℤ))
    refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr ?_
    omega
  · rintro x y ⟨α, huniv, hpair⟩
    exfalso
    have h0 : 0 ∈ α.Dom := huniv ▸ Set.mem_univ 0
    obtain ⟨ε, hε, hcase⟩ := hpair.2.1 0 h0
    set j := α.apply 0 h0
    rcases (y 0).2 with ⟨a, ha⟩
    rcases (x 0).2 with ⟨b, hb⟩
    rcases (x j).2 with ⟨c, hc⟩
    rcases (y j).2 with ⟨d, hd⟩
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact pow2_gpd_quad_absurd (a := a) (b := b) (c := c) (d := d)
        (by linarith) (by linarith) (by linarith) (by linarith)
    · exact pow2_gpd_quad_absurd (a := d) (b := c) (c := b) (d := a)
        (by linarith) (by linarith) (by linarith) (by linarith)

end TheoremFour

section TheoremFive

/-- Social welfare function `prop5SWF Y ρ x` combining the distance from the stream infimum to
`sInf Y` and from the stream supremum to `sSup Y` with weights `ρ` and `1 - ρ`. -/
noncomputable def prop5SWF (Y : Set ℝ) (ρ : ℝ) (x : ℕ → Y) : ℝ :=
  ρ * |sInf (Set.range fun n ↦ (x n : ℝ)) - sInf Y| +
    (1 - ρ) * |sSup Y - sSup (Set.range fun n ↦ (x n : ℝ))|

/-- Definitional unfolding of `prop5SWF`. -/
theorem prop5SWF_def (Y : Set ℝ) (ρ : ℝ) (x : ℕ → Y) :
    prop5SWF Y ρ x =
      ρ * |sInf (Set.range fun n ↦ (x n : ℝ)) - sInf Y| +
        (1 - ρ) * |sSup Y - sSup (Set.range fun n ↦ (x n : ℝ))| :=
  rfl

/-- Evaluation of `prop5SWF Y ρ` on a constant stream. -/
@[simp]
theorem prop5SWF_const (Y : Set ℝ) (ρ : ℝ) (y : Y) :
    prop5SWF Y ρ (fun _ ↦ y) = ρ * |(y : ℝ) - sInf Y| + (1 - ρ) * |sSup Y - (y : ℝ)| := by
  have hrange : (Set.range fun _ : ℕ ↦ (y : ℝ)) = {(y : ℝ)} := by
    ext u
    simp
  simp [prop5SWF, hrange]

/-- For `Y ⊆ [0, 1]`, the absolute values in `prop5SWF Y ρ x` simplify without signs. -/
theorem prop5SWF_eq_of_subset_Icc {Y : Set ℝ} (hY : Y ⊆ Set.Icc (0 : ℝ) 1) (ρ : ℝ)
    (x : ℕ → Y) :
    prop5SWF Y ρ x =
      ρ * (sInf (Set.range fun n ↦ (x n : ℝ)) - sInf Y) +
        (1 - ρ) * (sSup Y - sSup (Set.range fun n ↦ (x n : ℝ))) := by
  let R : Set ℝ := Set.range (fun n ↦ (x n : ℝ))
  have hRne : R.Nonempty := ⟨(x 0 : ℝ), 0, rfl⟩
  have hRsub : R ⊆ Y := by
    rintro _ ⟨n, rfl⟩
    exact (x n).2
  have hYbddBelow : BddBelow Y := ⟨0, fun u hu ↦ (hY hu).1⟩
  have hYbddAbove : BddAbove Y := ⟨1, fun u hu ↦ (hY hu).2⟩
  have hinf : sInf Y ≤ sInf R := csInf_le_csInf hYbddBelow hRne hRsub
  have hsup : sSup R ≤ sSup Y := csSup_le_csSup hYbddAbove hRne hRsub
  simp only [prop5SWF]
  rw [abs_of_nonneg (sub_nonneg.mpr hinf), abs_of_nonneg (sub_nonneg.mpr hsup)]

/-- `prop5SWF Y ρ` satisfies Finite Anonymity (`AN`) for every `Y : Set ℝ` and `ρ : ℝ`. -/
theorem prop5SWF_isANSWF (Y : Set ℝ) (ρ : ℝ) : IsANSWF (prop5SWF Y ρ) := by
  change IsAN (swfRel (prop5SWF Y ρ))
  rw [isAN_iff_swap]
  intro x i j
  let y : ℕ → Y := fun k ↦ x (Equiv.swap i j k)
  have hrange : (Set.range fun n ↦ (y n : ℝ)) = (Set.range fun n ↦ (x n : ℝ)) := by
    ext u
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨Equiv.swap i j n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Equiv.swap i j n, by simp [y]⟩
  have heq : prop5SWF Y ρ x = prop5SWF Y ρ y := by
    simp only [prop5SWF, hrange]
  exact ⟨le_of_eq heq.symm, le_of_eq heq⟩

private lemma range_coe_subset {Y : Set ℝ} (x : ℕ → Y) :
    Set.range (fun n ↦ (x n : ℝ)) ⊆ Y := by
  rintro _ ⟨n, rfl⟩
  exact (x n).2

private lemma inf_le_inf_of_isGEPair {Y : Set ℝ} (hY : Y ⊆ Set.Icc (0 : ℝ) 1)
    {α : PairingFn} (huniv : α.Dom = Set.univ) {x y : ℕ → Y} (hpair : IsGEPair α x y) :
    sInf (Set.range fun n ↦ (y n : ℝ)) ≤ sInf (Set.range fun n ↦ (x n : ℝ)) := by
  let Rx : Set ℝ := Set.range (fun n ↦ (x n : ℝ))
  let Ry : Set ℝ := Set.range (fun n ↦ (y n : ℝ))
  have hRxne : Rx.Nonempty := ⟨(x 0 : ℝ), 0, rfl⟩
  have hRybdd : BddBelow Ry := ⟨0, fun u hu ↦ (hY (range_coe_subset y hu)).1⟩
  refine le_csInf hRxne ?_
  rintro _ ⟨n, rfl⟩
  have hn : n ∈ α.Dom := huniv ▸ Set.mem_univ n
  rcases hpair.2.1 n hn with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
  · exact (csInf_le hRybdd ⟨n, rfl⟩).trans h1.le
  · exact (csInf_le hRybdd ⟨α.apply n hn, rfl⟩).trans (h1.trans h2).le

private lemma sup_le_sup_of_isGEPair {Y : Set ℝ} (hY : Y ⊆ Set.Icc (0 : ℝ) 1)
    {α : PairingFn} (huniv : α.Dom = Set.univ) {x y : ℕ → Y} (hpair : IsGEPair α x y) :
    sSup (Set.range fun n ↦ (x n : ℝ)) ≤ sSup (Set.range fun n ↦ (y n : ℝ)) := by
  let Rx : Set ℝ := Set.range (fun n ↦ (x n : ℝ))
  let Ry : Set ℝ := Set.range (fun n ↦ (y n : ℝ))
  have hRxne : Rx.Nonempty := ⟨(x 0 : ℝ), 0, rfl⟩
  have hRybdd : BddAbove Ry := ⟨1, fun u hu ↦ (hY (range_coe_subset y hu)).2⟩
  refine csSup_le hRxne ?_
  rintro _ ⟨n, rfl⟩
  have hn : n ∈ α.Dom := huniv ▸ Set.mem_univ n
  rcases hpair.2.1 n hn with ⟨_, h2, h3⟩ | ⟨_, _, h3⟩
  · exact (h2.trans h3).le.trans (le_csSup hRybdd ⟨α.apply n hn, rfl⟩)
  · exact h3.le.trans (le_csSup hRybdd ⟨n, rfl⟩)

private lemma inner_not_attains_inf_of_isGEPair {Y : Set ℝ} (hY : Y ⊆ Set.Icc (0 : ℝ) 1)
    {α : PairingFn} (huniv : α.Dom = Set.univ) {x y : ℕ → Y} (hpair : IsGEPair α x y)
    (hinf : sInf (Set.range fun n ↦ (x n : ℝ)) = sInf (Set.range fun n ↦ (y n : ℝ)))
    (k : ℕ) :
    sInf (Set.range fun n ↦ (x n : ℝ)) < (x k : ℝ) := by
  let Rx : Set ℝ := Set.range (fun n ↦ (x n : ℝ))
  let Ry : Set ℝ := Set.range (fun n ↦ (y n : ℝ))
  have hRxbdd : BddBelow Rx := ⟨0, fun u hu ↦ (hY (range_coe_subset x hu)).1⟩
  have hRybdd : BddBelow Ry := ⟨0, fun u hu ↦ (hY (range_coe_subset y hu)).1⟩
  have hle : sInf Rx ≤ (x k : ℝ) := csInf_le hRxbdd ⟨k, rfl⟩
  by_contra hnot
  push Not at hnot
  have hk : k ∈ α.Dom := huniv ▸ Set.mem_univ k
  rcases hpair.2.1 k hk with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
  · have hyk : sInf Ry ≤ (y k : ℝ) := csInf_le hRybdd ⟨k, rfl⟩
    change sInf Rx = sInf Ry at hinf
    linarith
  · have hyak : sInf Ry ≤ (y (α.apply k hk) : ℝ) := csInf_le hRybdd ⟨α.apply k hk, rfl⟩
    change sInf Rx = sInf Ry at hinf
    linarith

private lemma inner_not_attains_sup_of_isGEPair {Y : Set ℝ} (hY : Y ⊆ Set.Icc (0 : ℝ) 1)
    {α : PairingFn} (huniv : α.Dom = Set.univ) {x y : ℕ → Y} (hpair : IsGEPair α x y)
    (hsup : sSup (Set.range fun n ↦ (x n : ℝ)) = sSup (Set.range fun n ↦ (y n : ℝ)))
    (k : ℕ) :
    (x k : ℝ) < sSup (Set.range fun n ↦ (x n : ℝ)) := by
  let Rx : Set ℝ := Set.range (fun n ↦ (x n : ℝ))
  let Ry : Set ℝ := Set.range (fun n ↦ (y n : ℝ))
  have hRxbdd : BddAbove Rx := ⟨1, fun u hu ↦ (hY (range_coe_subset x hu)).2⟩
  have hRybdd : BddAbove Ry := ⟨1, fun u hu ↦ (hY (range_coe_subset y hu)).2⟩
  have hle : (x k : ℝ) ≤ sSup Rx := le_csSup hRxbdd ⟨k, rfl⟩
  by_contra hnot
  push Not at hnot
  have hk : k ∈ α.Dom := huniv ▸ Set.mem_univ k
  rcases hpair.2.1 k hk with ⟨_, h2, h3⟩ | ⟨_, _, h3⟩
  · have hyak : (y (α.apply k hk) : ℝ) ≤ sSup Ry := le_csSup hRybdd ⟨α.apply k hk, rfl⟩
    change sSup Rx = sSup Ry at hsup
    linarith
  · have hyk : (y k : ℝ) ≤ sSup Ry := le_csSup hRybdd ⟨k, rfl⟩
    change sSup Rx = sSup Ry at hsup
    linarith

private lemma exists_int_suborder_of_unattained_inf_sup {Y : Set ℝ} (x : ℕ → Y)
    (hinf : ∀ k : ℕ, sInf (Set.range fun n ↦ (x n : ℝ)) < (x k : ℝ))
    (hsup : ∀ k : ℕ, (x k : ℝ) < sSup (Set.range fun n ↦ (x n : ℝ))) :
    ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ) := by
  classical
  let R : Set ℝ := Set.range (fun n ↦ (x n : ℝ))
  let a : ℝ := sInf R
  let b : ℝ := sSup R
  have hRne : R.Nonempty := ⟨(x 0 : ℝ), 0, rfl⟩
  have hex_lt : ∀ t : ℝ, a < t → ∃ n : ℕ, (x n : ℝ) < t := by
    intro t hat
    by_contra hnot
    push Not at hnot
    have hle : t ≤ a := le_csInf hRne fun u ⟨n, hn⟩ ↦ hn ▸ hnot n
    linarith
  have hex_gt : ∀ t : ℝ, t < b → ∃ n : ℕ, t < (x n : ℝ) := by
    intro t htb
    by_contra hnot
    push Not at hnot
    have hle : b ≤ t := csSup_le hRne fun u ⟨n, hn⟩ ↦ hn ▸ hnot n
    linarith
  let mNext : ℕ → ℕ → ℕ := fun k prev ↦
    (hex_lt (min (x prev : ℝ) (a + 1 / ((k : ℝ) + 1)))
      (lt_min (hinf prev) (by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith))).choose
  let MNext : ℕ → ℕ → ℕ := fun k prev ↦
    (hex_gt (max (x prev : ℝ) (b - 1 / ((k : ℝ) + 1)))
      (max_lt (hsup prev) (by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith))).choose
  let m : ℕ → ℕ := Nat.rec 0 mNext
  let M : ℕ → ℕ := Nat.rec 0 MNext
  have hm_step : ∀ k : ℕ, (x (m (k + 1)) : ℝ) < (x (m k) : ℝ) := by
    intro k
    have hspec := (hex_lt (min (x (m k) : ℝ) (a + 1 / ((k : ℝ) + 1)))
      (lt_min (hinf (m k)) (by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith))).choose_spec
    exact lt_of_lt_of_le hspec (min_le_left _ _)
  have hM_step : ∀ k : ℕ, (x (M k) : ℝ) < (x (M (k + 1)) : ℝ) := by
    intro k
    have hspec := (hex_gt (max (x (M k) : ℝ) (b - 1 / ((k : ℝ) + 1)))
      (max_lt (hsup (M k)) (by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith))).choose_spec
    exact lt_of_le_of_lt (le_max_left _ _) hspec
  have hm_anti : StrictAnti (fun k ↦ (x (m k) : ℝ)) := strictAnti_nat_of_succ_lt hm_step
  have hM_mono : StrictMono (fun k ↦ (x (M k) : ℝ)) := strictMono_nat_of_lt_succ hM_step
  let idx : ℤ → ℕ
    | Int.ofNat k => M k
    | Int.negSucc k => m (k + 1)
  let e : ℤ → ℝ := fun z ↦ (x (idx z) : ℝ)
  have he_mono : StrictMono e := by
    intro z₁ z₂ hz
    cases z₁ with
    | ofNat p =>
      cases z₂ with
      | ofNat q =>
        exact hM_mono (Int.ofNat_lt.mp hz)
      | negSucc q =>
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hz
        omega
    | negSucc p =>
      cases z₂ with
      | ofNat q =>
        have h1 : (x (m (p + 1)) : ℝ) < (x 0 : ℝ) := hm_anti (Nat.succ_pos p)
        have h2 : (x 0 : ℝ) ≤ (x (M q) : ℝ) := hM_mono.monotone (Nat.zero_le q)
        exact lt_of_lt_of_le h1 h2
      | negSucc q =>
        simp only [Int.negSucc_eq] at hz
        exact hm_anti (by omega : q + 1 < p + 1)
  let S : Set ℝ := Set.range e
  have hSY : S ⊆ Y := by
    rintro _ ⟨z, rfl⟩
    exact (x (idx z)).2
  let iso : ℤ ≃o ↥S :=
    { toEquiv := Equiv.ofBijective (fun z ↦ ⟨e z, z, rfl⟩)
        ⟨fun _ _ h ↦ he_mono.injective (congrArg (Subtype.val : ↥S → ℝ) h),
          fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩
      map_rel_iff' := he_mono.le_iff_le }
  exact ⟨S, hSY, ⟨iso.symm⟩⟩

/-- When `Y ⊆ [0, 1]` contains no subset order-isomorphic to `ℤ` and `0 < ρ < 1`, `prop5SWF Y ρ`
satisfies Weak Equity (`WE`). -/
theorem prop5SWF_isWESWF {Y : Set ℝ} (hY : Y ⊆ Set.Icc (0 : ℝ) 1)
    (hnoZ : ¬ ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsWESWF (prop5SWF Y ρ) := by
  rintro x y ⟨α, huniv, hpair⟩
  rw [strictPart_swfRel]
  by_contra hnot
  push Not at hnot
  have hinf_le : sInf (Set.range fun n ↦ (y n : ℝ)) ≤ sInf (Set.range fun n ↦ (x n : ℝ)) :=
    inf_le_inf_of_isGEPair hY huniv hpair
  have hsup_le : sSup (Set.range fun n ↦ (x n : ℝ)) ≤ sSup (Set.range fun n ↦ (y n : ℝ)) :=
    sup_le_sup_of_isGEPair hY huniv hpair
  rw [prop5SWF_eq_of_subset_Icc hY, prop5SWF_eq_of_subset_Icc hY] at hnot
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hterm1 : ρ * (sInf (Set.range fun n ↦ (y n : ℝ)) - sInf Y) ≤
      ρ * (sInf (Set.range fun n ↦ (x n : ℝ)) - sInf Y) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hinf_le (sInf Y)) hρ0.le
  have hterm2 : (1 - ρ) * (sSup Y - sSup (Set.range fun n ↦ (y n : ℝ))) ≤
      (1 - ρ) * (sSup Y - sSup (Set.range fun n ↦ (x n : ℝ))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hsup_le (sSup Y)) h1ρ.le
  have hterm1_eq : ρ * (sInf (Set.range fun n ↦ (x n : ℝ)) - sInf Y) =
      ρ * (sInf (Set.range fun n ↦ (y n : ℝ)) - sInf Y) := by linarith
  have hterm2_eq : (1 - ρ) * (sSup Y - sSup (Set.range fun n ↦ (x n : ℝ))) =
      (1 - ρ) * (sSup Y - sSup (Set.range fun n ↦ (y n : ℝ))) := by linarith
  have hinf_sub : sInf (Set.range fun n ↦ (x n : ℝ)) - sInf Y =
      sInf (Set.range fun n ↦ (y n : ℝ)) - sInf Y :=
    mul_left_cancel₀ hρ0.ne' hterm1_eq
  have hsup_sub : sSup Y - sSup (Set.range fun n ↦ (x n : ℝ)) =
      sSup Y - sSup (Set.range fun n ↦ (y n : ℝ)) :=
    mul_left_cancel₀ h1ρ.ne' hterm2_eq
  have hinf_eq : sInf (Set.range fun n ↦ (x n : ℝ)) = sInf (Set.range fun n ↦ (y n : ℝ)) := by
    linarith
  have hsup_eq : sSup (Set.range fun n ↦ (x n : ℝ)) = sSup (Set.range fun n ↦ (y n : ℝ)) := by
    linarith
  exact hnoZ (exists_int_suborder_of_unattained_inf_sup x
    (inner_not_attains_inf_of_isGEPair hY huniv hpair hinf_eq)
    (inner_not_attains_sup_of_isGEPair hY huniv hpair hsup_eq))

/-- Counterexample to the unrestricted literal statement of the characterization of `WE` and
`WE + AN`: for `Y = {1, 2}`, social welfare functions satisfying `WE + AN` and `WE` exist, yet
`Y ⊆ [0, 1] ∧ ¬ ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ)` fails because `2 ∉ [0, 1]`. -/
theorem theorem5_literal_counterexample :
    let Y : Set ℝ := {(1 : ℝ), 2}
    (∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsANSWF W) ∧
      (∃ W : (ℕ → Y) → ℝ, IsWESWF W) ∧
      ¬ (Y ⊆ Set.Icc (0 : ℝ) 1 ∧ ¬ ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ)) := by
  let Y : Set ℝ := {(1 : ℝ), 2}
  let W : (ℕ → Y) → ℝ := fun _ ↦ 0
  have hWE : IsWESWF W := by
    rintro x y ⟨α, huniv, hpair⟩
    exfalso
    have h0 : 0 ∈ α.Dom := huniv ▸ Set.mem_univ 0
    have hy0 : (y 0 : ℝ) = 1 ∨ (y 0 : ℝ) = 2 := (y 0).2
    have hx0 : (x 0 : ℝ) = 1 ∨ (x 0 : ℝ) = 2 := (x 0).2
    have hxa : (x (α.apply 0 h0) : ℝ) = 1 ∨ (x (α.apply 0 h0) : ℝ) = 2 :=
      (x (α.apply 0 h0)).2
    have hya : (y (α.apply 0 h0) : ℝ) = 1 ∨ (y (α.apply 0 h0) : ℝ) = 2 :=
      (y (α.apply 0 h0)).2
    rcases hpair.2.1 0 h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases hy0 with h | h <;> rcases hx0 with h' | h' <;>
      rcases hxa with h'' | h'' <;> rcases hya with h''' | h''' <;> linarith
  have hAN : IsANSWF W := fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩
  refine ⟨⟨W, hWE, hAN⟩, ⟨W, hWE⟩, ?_⟩
  rintro ⟨hsub, _⟩
  have h2 : (2 : ℝ) ∈ Y := by simp [Y]
  have h2_le : (2 : ℝ) ≤ 1 := (hsub h2).2
  norm_num at h2_le

/-- Characterization of real-valued representability for Weak Equity and Finite Anonymity on
bounded domains `Y ⊆ [0, 1]`: existence of an SWF satisfying `WE + AN`, existence of an SWF
satisfying `WE`, and absence of a subset `S ⊆ Y` order-isomorphic to `ℤ` are equivalent. -/
theorem theorem5_tfae {Y : Set ℝ} (hY : Y ⊆ Set.Icc (0 : ℝ) 1) :
    [∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsANSWF W,
      ∃ W : (ℕ → Y) → ℝ, IsWESWF W,
      ¬ ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ)].TFAE := by
  tfae_have 1 → 2 := fun ⟨W, hWE, _⟩ ↦ ⟨W, hWE⟩
  tfae_have 2 → 3 := by
    rintro hW ⟨S, hSY, ⟨e⟩⟩
    exact no_swf_we_of_int_suborder S hSY e hW
  tfae_have 3 → 1 := fun hnoZ ↦
    ⟨prop5SWF Y (1 / 2), prop5SWF_isWESWF hY hnoZ (by norm_num) (by norm_num),
      prop5SWF_isANSWF Y (1 / 2)⟩
  tfae_finish

/-- Unrestricted characterization of real-valued representability for Weak Equity and Finite
Anonymity on any utility domain `Y ⊆ ℝ`: existence of an SWF satisfying `WE + AN`, existence of an
SWF satisfying `WE`, and absence of a subset `S ⊆ Y` order-isomorphic to `ℤ` are equivalent. -/
theorem theorem5_unrestricted_tfae (Y : Set ℝ) :
    [∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsANSWF W,
      ∃ W : (ℕ → Y) → ℝ, IsWESWF W,
      ¬ ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ)].TFAE := by
  tfae_have 1 → 2 := fun ⟨W, hWE, _⟩ ↦ ⟨W, hWE⟩
  tfae_have 2 → 3 := by
    rintro hW ⟨S, hSY, ⟨e⟩⟩
    exact no_swf_we_of_int_suborder S hSY e hW
  tfae_have 3 → 1 := by
    intro hnoZ
    let φ := Order.realToIooOrderEmbedding
    let Y' : Set ℝ := {u : ℝ | ∃ y ∈ Y, (φ y : ℝ) = u}
    have hY' : Y' ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨y, _, rfl⟩
      exact Set.Ioo_subset_Icc_self (φ y).2
    have hnoZ' : ¬ ∃ S' ⊆ Y', Nonempty (↥S' ≃o ℤ) := by
      rintro ⟨S', hS'Y', ⟨e'⟩⟩
      let S : Set ℝ := {y ∈ Y | (φ y : ℝ) ∈ S'}
      have hSY : S ⊆ Y := fun _ hy ↦ hy.1
      let toFun : ↥S → ↥S' := fun y ↦ ⟨(φ y.1 : ℝ), y.2.2⟩
      have hstrict : StrictMono toFun := fun _ _ hy ↦ φ.lt_iff_lt.mpr hy
      have hsurj : Function.Surjective toFun := by
        rintro ⟨u, huS'⟩
        rcases hS'Y' huS' with ⟨y, hyY, hyu⟩
        exact ⟨⟨y, hyY, hyu ▸ huS'⟩, Subtype.ext hyu⟩
      let iso : ↥S ≃o ↥S' :=
        { toEquiv := Equiv.ofBijective toFun ⟨hstrict.injective, hsurj⟩
          map_rel_iff' := hstrict.le_iff_le }
      exact hnoZ ⟨S, hSY, ⟨iso.trans e'⟩⟩
    let W' : (ℕ → Y') → ℝ := prop5SWF Y' (1 / 2)
    have hWE' : IsWESWF W' := prop5SWF_isWESWF hY' hnoZ' (by norm_num) (by norm_num)
    have hAN' : IsANSWF W' := prop5SWF_isANSWF Y' (1 / 2)
    let f : Y → Y' := fun y ↦ ⟨(φ y.1 : ℝ), y.1, y.2, rfl⟩
    have hf : StrictMono f := fun _ _ hy ↦ φ.lt_iff_lt.mpr hy
    exact ⟨pullbackSWF W' f, pullbackSWF_isWESWF (Or.inl hf) hWE', pullbackSWF_isANSWF f hAN'⟩
  tfae_finish

end TheoremFive

section BenchmarkExamples

private lemma footnote2SetBoldY_lower_lt {n : ℕ} :
    1 / 2 - 1 / (2 * ((n : ℝ) + 1)) < 1 / 2 := by
  have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  linarith

private lemma footnote2SetBoldY_upper_gt {n : ℕ} :
    (1 / 2 : ℝ) < 1 / 2 + 1 / (2 * ((n : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  linarith

private lemma footnote2SetBoldY_lower_lt_iff {m n : ℕ} :
    1 / 2 - 1 / (2 * ((m : ℝ) + 1)) < 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) ↔ m < n := by
  have hm : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [sub_lt_sub_iff_left, one_div_lt_one_div hn hm]
  constructor
  · intro h
    have hlt : (m : ℝ) < (n : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt
  · intro h
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr h
    linarith

private lemma footnote2SetBoldY_upper_lt_iff {m n : ℕ} :
    1 / 2 + 1 / (2 * ((m : ℝ) + 1)) < 1 / 2 + 1 / (2 * ((n : ℝ) + 1)) ↔ n < m := by
  have hm : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [add_lt_add_iff_left, one_div_lt_one_div hm hn]
  constructor
  · intro h
    have hlt : (n : ℝ) < (m : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt
  · intro h
    have hlt : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h
    linarith

/-- `footnote2SetBoldY` is not well-ordered under `<`, as witnessed by the strictly decreasing
upper branch `1 / 2 + 1 / (2 * (n + 1))`. -/
theorem footnote2SetBoldY_not_wellOrdered : ¬ WellFoundedLT ↥footnote2SetBoldY := by
  rw [Order.wellFoundedLT_iff_not_strictAnti]
  push Not
  refine ⟨fun n ↦ ⟨1 / 2 + 1 / (2 * ((n : ℝ) + 1)), n, Or.inr rfl⟩, fun m n hmn ↦ ?_⟩
  exact footnote2SetBoldY_upper_lt_iff.mpr hmn

/-- `footnote2SetBoldY` contains no subset order-isomorphic to `ℤ`. -/
theorem footnote2SetBoldY_no_int_suborder :
    ¬ ∃ S ⊆ footnote2SetBoldY, Nonempty (↥S ≃o ℤ) := by
  rintro ⟨S, hSY, ⟨e⟩⟩
  let f : ℤ → ℝ := fun z ↦ (e.symm z : ℝ)
  have hf_strict : StrictMono f := fun z₁ z₂ hz ↦ e.symm.strictMono hz
  have hf_mem : ∀ z : ℤ, f z ∈ footnote2SetBoldY := fun z ↦ hSY (e.symm z).2
  rcases hf_mem 0 with ⟨n₀, h0 | h0⟩
  · have h0_lt : f 0 < 1 / 2 := h0 ▸ footnote2SetBoldY_lower_lt
    have hneg_lt : ∀ k : ℕ, f (-(k : ℤ)) < 1 / 2 := fun k ↦
      lt_of_le_of_lt (hf_strict.monotone (by omega)) h0_lt
    have hex : ∀ k : ℕ, ∃ n : ℕ, f (-(k : ℤ)) = 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := by
      intro k
      rcases hf_mem (-(k : ℤ)) with ⟨n, hn | hn⟩
      · exact ⟨n, hn⟩
      · have hgt : (1 / 2 : ℝ) < f (-(k : ℤ)) := hn ▸ footnote2SetBoldY_upper_gt
        linarith [hneg_lt k]
    let seq : ℕ → ℕ := fun k ↦ (hex k).choose
    have hanti : StrictAnti seq := by
      refine strictAnti_nat_of_succ_lt fun k ↦ ?_
      have hlt : f (-((k + 1 : ℕ) : ℤ)) < f (-(k : ℤ)) := hf_strict (by omega)
      rw [(hex (k + 1)).choose_spec, (hex k).choose_spec] at hlt
      exact footnote2SetBoldY_lower_lt_iff.mp hlt
    exact (Order.wellFoundedLT_iff_not_strictAnti (α := ℕ)).mp inferInstance ⟨seq, hanti⟩
  · have h0_gt : (1 / 2 : ℝ) < f 0 := h0 ▸ footnote2SetBoldY_upper_gt
    have hpos_gt : ∀ k : ℕ, (1 / 2 : ℝ) < f (k : ℤ) := fun k ↦
      lt_of_lt_of_le h0_gt (hf_strict.monotone (by omega))
    have hex : ∀ k : ℕ, ∃ n : ℕ, f (k : ℤ) = 1 / 2 + 1 / (2 * ((n : ℝ) + 1)) := by
      intro k
      rcases hf_mem (k : ℤ) with ⟨n, hn | hn⟩
      · have hlt : f (k : ℤ) < 1 / 2 := hn ▸ footnote2SetBoldY_lower_lt
        linarith [hpos_gt k]
      · exact ⟨n, hn⟩
    let seq : ℕ → ℕ := fun k ↦ (hex k).choose
    have hanti : StrictAnti seq := by
      refine strictAnti_nat_of_succ_lt fun k ↦ ?_
      have hlt : f (k : ℤ) < f ((k + 1 : ℕ) : ℤ) := hf_strict (by omega)
      rw [(hex k).choose_spec, (hex (k + 1)).choose_spec] at hlt
      exact footnote2SetBoldY_upper_lt_iff.mp hlt
    exact (Order.wellFoundedLT_iff_not_strictAnti (α := ℕ)).mp inferInstance ⟨seq, hanti⟩

/-- Separation between the monotone and non-monotone Weak Equity representation theorems on
`footnote2SetBoldY`: no SWF on `footnote2SetBoldY` satisfies both `WE` and `M`, whereas
`prop5SWF footnote2SetBoldY (1 / 2)` satisfies both `WE` and `AN`. -/
theorem footnote2SetBoldY_we_separation :
    (¬ ∃ W : (ℕ → footnote2SetBoldY) → ℝ, IsWESWF W ∧ IsMonoSWF W) ∧
      (IsWESWF (prop5SWF footnote2SetBoldY (1 / 2)) ∧
        IsANSWF (prop5SWF footnote2SetBoldY (1 / 2))) := by
  have hnot_wf : ¬ WellFoundedLT ↥footnote2SetBoldY := footnote2SetBoldY_not_wellOrdered
  have hnot_wm : ¬ ∃ W : (ℕ → footnote2SetBoldY) → ℝ, IsWESWF W ∧ IsMonoSWF W := by
    intro h
    exact hnot_wf (((theorem4_tfae footnote2SetBoldY).out 2 3).mp h)
  have hsub : footnote2SetBoldY ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨footnote2SetBoldY_min_max.2.1 x hx, footnote2SetBoldY_min_max.2.2.2 x hx⟩
  exact ⟨hnot_wm,
    prop5SWF_isWESWF hsub footnote2SetBoldY_no_int_suborder (by norm_num) (by norm_num),
    prop5SWF_isANSWF footnote2SetBoldY (1 / 2)⟩

/-- **Remark 3 (`\label{R3}`)**: Combining Finite Anonymity with Weak Equity and Monotonicity (or
Weak Equity alone) remains representable on infinite domains where `Y` is well-ordered (or
contains no subset order-isomorphic to `ℤ`), whereas on domains with at least 4 elements Finite
Anonymity precludes representation even under Infinite Equity alone. -/
theorem remark3_contrast (Y : Set ℝ) :
    ((WellFoundedLT ↥Y →
      ((∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsMonoSWF W ∧ IsANSWF W) ↔
      (∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsMonoSWF W))) ∧
    ((¬ ∃ S ⊆ Y, Nonempty (↥S ≃o ℤ)) →
      ((∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsANSWF W) ↔
      (∃ W : (ℕ → Y) → ℝ, IsWESWF W)))) :=
  ⟨fun _ ↦ (theorem4_tfae Y).out 1 2, fun _ ↦ (theorem5_unrestricted_tfae Y).out 1 2⟩

/-- Joint non-vacuity and separation benchmark on the infinite well-ordered domain
`Y = {n / (n + 1) : n ∈ ℕ} ⊆ [0, 1]`: Theorems 4 and 5 admit anonymous equitable SWFs, whereas
`theorem5_literal_counterexample` shows that `Y ⊆ [0, 1]` is essential in clause `(iii)` of the
literal Theorem 5 formulation. -/
theorem theorem45_infinite_witnesses :
    let Y := wellOrderedIncreasingSeqDomain
    (∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsMonoSWF W ∧ IsANSWF W) ∧
      (∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsANSWF W) := by
  let Y := wellOrderedIncreasingSeqDomain
  have hwf : WellFoundedLT ↥Y := lemma3_infinite_domain_witness.2.2.1
  have h1 : ∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsMonoSWF W ∧ IsANSWF W :=
    ((theorem4_tfae Y).out 3 1).mp hwf
  obtain ⟨W, hWE, hM, hAN⟩ := h1
  exact ⟨⟨W, hWE, hM, hAN⟩, ⟨W, hWE, hAN⟩⟩

end BenchmarkExamples

end Papers.arxiv_2012_06481
