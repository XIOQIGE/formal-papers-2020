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
public import PaperLib.Order.Chain.PairingFn.Basic
public import PaperLib.Order.Extension.PreferenceContour
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WellFounded

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries, Equity Axioms, and Order-Type Results for Infinite Utility Streams

Formalization of Sections 2 and 3.0 of Ram S. Dubey and Giorgio Laguzzi, *"Equitable preference
relations on infinite utility streams"* (`arXiv:2012.06481v1`), together with the motivating
three-stream example of Section 1.2 and Footnotes 8–9.

## Main declarations

- `Papers.«arxiv-2012.06481».PairingFn`: transparent alias for `Order.PairingFn` from
  `PaperLib.Order.Chain.PairingFn.Basic` (`dom(α) = ran(α)`, `α(α(n)) = n`,
  `Order.PairingFn.empty`, `Order.PairingFn.ofInvolution`, `Order.PairingFn.swap`, and
  `Order.PairingFn.IsBounded`).
- `Papers.«arxiv-2012.06481».swfRel`: preference relation induced by a real-valued social welfare
  function `W : (ℕ → Y) → ℝ`, bridged to canonical `Order.StrictPart`, `AntisymmRel`,
  `IsPreorder`, `Order.IsPreferenceRel`, and `Order.RepresentsPreference`.
- `Papers.«arxiv-2012.06481».IsPD`, `IsSE`, `IsHE`, `IsAN`, `IsMono`, `IsPareto`, `IsWeakPareto`,
  `IsGE`, `IsGPD`, `IsIE`, `IsIPD`, `IsAE`, `IsWE`, `IsWPD` (and `*SWF` specializations):
  consequentialist, procedural, and efficiency axioms together with their implication hierarchy.
- `Papers.«arxiv-2012.06481».wellOrdered_iff_no_strictAnti`: characterization of well-ordered
  subsets of `ℝ` via the absence of infinite strictly decreasing sequences.
- `Papers.«arxiv-2012.06481».orderType_sigma_iff_cut`: Sierpiński's characterization of subsets of
  `ℝ` of order type `σ` (`ℤ`) via Dedekind cuts and absence of extrema.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 1.2 (lines 323–339): motivating utility streams `x`, `z`, `z'`.
  - Section 2.2.1 (lines 405–414): pairing functions `Π`.
  - Section 2.2.3 (lines 426–457): `\label{RE1}` and `\label{RE2}`.
  - Section 2.2.4–2.2.5 (lines 461–508): SWR, SWO, SWF, PD, SE, HE, AN, M, `\label{R1}`.
  - Section 3 (lines 512–560) & Section 5 Footnote 9 (lines 988–990): GE, GPD, IE, IPD, AE, WE,
    WPD and implication hierarchy.

## Formalization notes

In `IsGE` and `IsGPD`, nonemptiness of `α.Dom` is made explicit because the empty partial
pairing function `PairingFn.empty` (`Dom = ∅`) otherwise vacuously satisfies the transfer and
off-domain equality clauses for `x = y`, forcing `x ≺ x` (see `unguarded_ge_impossible` and
`unguarded_gpd_impossible` in `ImpossibilityExamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2012_06481

section Pairing

/-- Partial pairing functions on `ℕ` (promoted to `Order.PairingFn` in
`PaperLib.Order.Chain.PairingFn.Basic`). -/
abbrev PairingFn := Order.PairingFn

end Pairing

section RelationsAndAxioms

variable {Y : Set ℝ}

/-- Preference relation induced by a social welfare function `W : (ℕ → Y) → ℝ`. -/
def swfRel (W : (ℕ → Y) → ℝ) (x y : ℕ → Y) : Prop :=
  W y ≤ W x

@[simp, grind =]
theorem swfRel_iff (W : (ℕ → Y) → ℝ) (x y : ℕ → Y) : swfRel W x y ↔ W y ≤ W x :=
  Iff.rfl

theorem strictPart_swfRel (W : (ℕ → Y) → ℝ) (x y : ℕ → Y) :
    Order.StrictPart (swfRel W) x y ↔ W y < W x :=
  Order.strictPart_iff.trans lt_iff_le_not_ge.symm

@[simp, grind =]
theorem antisymmRel_swfRel (W : (ℕ → Y) → ℝ) (x y : ℕ → Y) :
    AntisymmRel (swfRel W) x y ↔ W x = W y :=
  ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨le_of_eq h.symm, le_of_eq h⟩⟩

/-- Every social welfare function induces a social welfare order (`Order.IsPreferenceRel`). -/
theorem swfRel_isPreferenceRel (W : (ℕ → Y) → ℝ) : Order.IsPreferenceRel (swfRel W) :=
  ⟨fun x y ↦ le_total (W y) (W x), fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩

/-- Every social welfare function `W` represents its induced preference relation `swfRel W`. -/
theorem swfRel_representsPreference (W : (ℕ → Y) → ℝ) :
    Order.RepresentsPreference (swfRel W) W :=
  fun _ _ ↦ Iff.rfl

/-- Pigou-Dalton transfer principle (PD): if `y` is obtained from `x` by an equal-magnitude
rank-preserving transfer `ε > 0` from `j` to `i` (`x j - ε = y j > y i = x i + ε`), then
`y ≻ x`. -/
def IsPD (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y,
    (∃ (i j : ℕ) (ε : ℝ), 0 < ε ∧
      (x j : ℝ) - ε = y j ∧ (y j : ℝ) > y i ∧ (y i : ℝ) = x i + ε ∧
      ∀ k, k ≠ i → k ≠ j → y k = x k) →
    Order.StrictPart R y x

/-- Strong Equity (SE): if `y` is obtained from `x` by a rank-preserving inequality-reducing
transfer between two generations `i` and `j` (`x j > y j > y i > x i`), then `y ≻ x`. -/
def IsSE (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y,
    (∃ i j : ℕ, (x j : ℝ) > y j ∧ (y j : ℝ) > y i ∧ (y i : ℝ) > x i ∧
      ∀ k, k ≠ i → k ≠ j → y k = x k) →
    Order.StrictPart R y x

/-- Hammond Equity (HE): if `y` is obtained from `x` by a rank-preserving inequality-reducing
transfer between two generations `i` and `j` (`x j > y j > y i > x i`), then `y ≻sim x`. -/
def IsHE (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y,
    (∃ i j : ℕ, (x j : ℝ) > y j ∧ (y j : ℝ) > y i ∧ (y i : ℝ) > x i ∧
      ∀ k, k ≠ i → k ≠ j → y k = x k) →
    R y x

/-- Finite Anonymity (AN): interchanging the utility levels of any two generations yields social
indifference `x ~ y`. -/
def IsAN (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y,
    (∃ i j : ℕ, x i = y j ∧ x j = y i ∧ ∀ k, k ≠ i → k ≠ j → x k = y k) →
    AntisymmRel R x y

/-- Monotonicity (M): if `x ≥ y` coordinatewise, then `x ≻sim y`. -/
def IsMono (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∀ n : ℕ, (y n : ℝ) ≤ x n) → R x y

/-- Pareto principle: if `x ≥ y` coordinatewise and `x ≠ y`, then `x ≻ y`. -/
def IsPareto (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∀ n : ℕ, (y n : ℝ) ≤ x n) → x ≠ y → Order.StrictPart R x y

/-- Weak Pareto principle: if `x ≫ y` (`∀ n, y n < x n`), then `x ≻ y`. -/
def IsWeakPareto (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∀ n : ℕ, (y n : ℝ) < x n) → Order.StrictPart R x y

/-- Pairing condition for Generalized Equity (GE): `α ∈ Π` has nonempty domain, every
`i ∈ dom(α)` satisfies `y i < x i < x (α i) < y (α i)` or `y (α i) < x (α i) < x i < y i`,
and `x k = y k` for all `k ∉ dom(α)`. -/
def IsGEPair (α : PairingFn) (x y : ℕ → Y) : Prop :=
  α.Dom.Nonempty ∧
    (∀ i (hi : i ∈ α.Dom),
      ((y i : ℝ) < x i ∧ (x i : ℝ) < x (α.apply i hi) ∧
        (x (α.apply i hi) : ℝ) < y (α.apply i hi)) ∨
      ((y (α.apply i hi) : ℝ) < x (α.apply i hi) ∧ (x (α.apply i hi) : ℝ) < x i ∧
        (x i : ℝ) < y i)) ∧
    (∀ k : ℕ, k ∉ α.Dom → x k = y k)

/-- Pairing condition for Generalized Pigou-Dalton (GPD): `α ∈ Π` has nonempty domain, every
`i ∈ dom(α)` undergoes a non-leaky rank-preserving transfer `ε_i > 0`, and `x k = y k` off
`dom(α)`. -/
def IsGPDPair (α : PairingFn) (x y : ℕ → Y) : Prop :=
  α.Dom.Nonempty ∧
    (∀ i (hi : i ∈ α.Dom), ∃ ε : ℝ, 0 < ε ∧
      (((y i : ℝ) + ε = x i ∧ (x i : ℝ) < x (α.apply i hi) ∧
          (x (α.apply i hi) : ℝ) = y (α.apply i hi) - ε) ∨
       ((y (α.apply i hi) : ℝ) + ε = x (α.apply i hi) ∧ (x (α.apply i hi) : ℝ) < x i ∧
          (x i : ℝ) = y i - ε))) ∧
    (∀ k : ℕ, k ∉ α.Dom → x k = y k)

/-- Generalized Equity (GE): `y ≺ x` whenever `IsGEPair α x y` holds for some `α ∈ Π`. -/
def IsGE (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∃ α : PairingFn, IsGEPair α x y) → Order.StrictPart R x y

/-- Generalized Pigou-Dalton transfer principle (GPD): `y ≺ x` whenever `IsGPDPair α x y` holds
for some `α ∈ Π`. -/
def IsGPD (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∃ α : PairingFn, IsGPDPair α x y) → Order.StrictPart R x y

/-- Infinite Equity (IE): `y ≺ x` whenever `IsGEPair α x y` holds for some `α ∈ Π` with
infinite domain. -/
def IsIE (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∃ α : PairingFn, α.Dom.Infinite ∧ IsGEPair α x y) → Order.StrictPart R x y

/-- Infinite Pigou-Dalton transfer principle (IPD): `y ≺ x` whenever `IsGPDPair α x y` holds for
some `α ∈ Π` with infinite domain. -/
def IsIPD (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∃ α : PairingFn, α.Dom.Infinite ∧ IsGPDPair α x y) → Order.StrictPart R x y

/-- Asymptotic Equity (AE): `y ≺ x` whenever `IsGEPair α x y` holds for some `α ∈ Π` whose domain
has positive asymptotic natural density (`d(dom(α)) > 0` via
`ProbabilityTheory.HasAsymptoticDensity`). -/
def IsAE (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y,
    (∃ α : PairingFn,
      (∃ d : ℝ, 0 < d ∧ ProbabilityTheory.HasAsymptoticDensity α.Dom d) ∧
      IsGEPair α x y) →
    Order.StrictPart R x y

/-- Weak Equity (WE): `y ≺ x` whenever `IsGEPair α x y` holds for some total pairing `α ∈ Π`
(`dom(α) = ℕ`). -/
def IsWE (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∃ α : PairingFn, α.Dom = Set.univ ∧ IsGEPair α x y) → Order.StrictPart R x y

/-- Weak Pigou-Dalton transfer principle (WPD): `y ≺ x` whenever `IsGPDPair α x y` holds for
some total pairing `α ∈ Π` (`dom(α) = ℕ`). -/
def IsWPD (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∃ α : PairingFn, α.Dom = Set.univ ∧ IsGPDPair α x y) → Order.StrictPart R x y

/-- SWF satisfaction of Pigou-Dalton (PD). -/
abbrev IsPDSWF (W : (ℕ → Y) → ℝ) : Prop := IsPD (swfRel W)
/-- SWF satisfaction of Strong Equity (SE). -/
abbrev IsSESWF (W : (ℕ → Y) → ℝ) : Prop := IsSE (swfRel W)
/-- SWF satisfaction of Hammond Equity (HE). -/
abbrev IsHESWF (W : (ℕ → Y) → ℝ) : Prop := IsHE (swfRel W)
/-- SWF satisfaction of Finite Anonymity (AN). -/
abbrev IsANSWF (W : (ℕ → Y) → ℝ) : Prop := IsAN (swfRel W)
/-- SWF satisfaction of Monotonicity (M). -/
abbrev IsMonoSWF (W : (ℕ → Y) → ℝ) : Prop := IsMono (swfRel W)
/-- SWF satisfaction of Pareto. -/
abbrev IsParetoSWF (W : (ℕ → Y) → ℝ) : Prop := IsPareto (swfRel W)
/-- SWF satisfaction of Weak Pareto. -/
abbrev IsWeakParetoSWF (W : (ℕ → Y) → ℝ) : Prop := IsWeakPareto (swfRel W)
/-- SWF satisfaction of Generalized Equity (GE). -/
abbrev IsGESWF (W : (ℕ → Y) → ℝ) : Prop := IsGE (swfRel W)
/-- SWF satisfaction of Generalized Pigou-Dalton (GPD). -/
abbrev IsGPDSWF (W : (ℕ → Y) → ℝ) : Prop := IsGPD (swfRel W)
/-- SWF satisfaction of Infinite Equity (IE). -/
abbrev IsIESWF (W : (ℕ → Y) → ℝ) : Prop := IsIE (swfRel W)
/-- SWF satisfaction of Infinite Pigou-Dalton (IPD). -/
abbrev IsIPDSWF (W : (ℕ → Y) → ℝ) : Prop := IsIPD (swfRel W)
/-- SWF satisfaction of Asymptotic Equity (AE). -/
abbrev IsAESWF (W : (ℕ → Y) → ℝ) : Prop := IsAE (swfRel W)
/-- SWF satisfaction of Weak Equity (WE). -/
abbrev IsWESWF (W : (ℕ → Y) → ℝ) : Prop := IsWE (swfRel W)
/-- SWF satisfaction of Weak Pigou-Dalton (WPD). -/
abbrev IsWPDSWF (W : (ℕ → Y) → ℝ) : Prop := IsWPD (swfRel W)

theorem isAN_iff_swap {R : (ℕ → Y) → (ℕ → Y) → Prop} :
    IsAN R ↔ ∀ (x : ℕ → Y) (i j : ℕ), AntisymmRel R x (fun k ↦ x (Equiv.swap i j k)) := by
  constructor
  · intro hAN x i j
    refine hAN x (fun k ↦ x (Equiv.swap i j k)) ⟨i, j, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro k hki hkj
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  · intro hswap x y ⟨i, j, hxy1, hxy2, hxyk⟩
    have hy : y = fun k ↦ x (Equiv.swap i j k) := by
      ext k
      by_cases hki : k = i
      · rw [hki, Equiv.swap_apply_left]; exact congrArg Subtype.val hxy2.symm
      · by_cases hkj : k = j
        · rw [hkj, Equiv.swap_apply_right]; exact congrArg Subtype.val hxy1.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hxyk k hki hkj]
    exact hy ▸ hswap x i j

/-- Finite permutation invariance for transitive, reflexive, anonymous relations via lists of
transpositions. -/
theorem IsAN.foldr_swap {R : (ℕ → Y) → (ℕ → Y) → Prop} (hSWR : IsPreorder (ℕ → Y) R)
    (hAN : IsAN R) (swaps : List (ℕ × ℕ)) (x : ℕ → Y) :
    AntisymmRel R x (swaps.foldr (fun p f k ↦ f (Equiv.swap p.1 p.2 k)) x) := by
  induction swaps with
  | nil => exact ⟨hSWR.refl x, hSWR.refl x⟩
  | cons p ps ih =>
    simp only [List.foldr_cons]
    have hstep := isAN_iff_swap.mp hAN
      (ps.foldr (fun q f k ↦ f (Equiv.swap q.1 q.2 k)) x) p.1 p.2
    exact ⟨hSWR.trans _ _ _ ih.1 hstep.1, hSWR.trans _ _ _ hstep.2 ih.2⟩

theorem IsGEPair.isGPDPair {α : PairingFn} {x y : ℕ → Y} (h : IsGPDPair α x y) :
    IsGEPair α x y := by
  refine ⟨h.1, fun i hi ↦ ?_, h.2.2⟩
  rcases h.2.1 i hi with ⟨ε, hε, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact Or.inl ⟨by linarith, h2, by linarith⟩
  · exact Or.inr ⟨by linarith, h2, by linarith⟩

/-- Generalized Equity implies Infinite Equity (`GE ⇒ IE`). -/
theorem IsGE.isIE {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsGE R) : IsIE R :=
  fun x y ⟨α, _, hpair⟩ ↦ h x y ⟨α, hpair⟩

/-- Infinite Equity implies Asymptotic Equity (`IE ⇒ AE`). -/
theorem IsIE.isAE {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsIE R) : IsAE R :=
  fun x y ⟨α, ⟨_, hd, hdens⟩, hpair⟩ ↦ h x y ⟨α, hdens.infinite_of_pos hd, hpair⟩

/-- Asymptotic Equity implies Weak Equity (`AE ⇒ WE`). -/
theorem IsAE.isWE {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsAE R) : IsWE R :=
  fun x y ⟨α, huniv, hpair⟩ ↦
    h x y ⟨α, ⟨1, one_pos, huniv ▸ ProbabilityTheory.hasAsymptoticDensity_univ⟩, hpair⟩

/-- Infinite Equity implies Weak Equity (`IE ⇒ WE`). -/
theorem IsIE.isWE {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsIE R) : IsWE R :=
  h.isAE.isWE

/-- Generalized Pigou-Dalton implies Infinite Pigou-Dalton (`GPD ⇒ IPD`). -/
theorem IsGPD.isIPD {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsGPD R) : IsIPD R :=
  fun x y ⟨α, _, hpair⟩ ↦ h x y ⟨α, hpair⟩

/-- Infinite Pigou-Dalton implies Weak Pigou-Dalton (`IPD ⇒ WPD`). -/
theorem IsIPD.isWPD {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsIPD R) : IsWPD R :=
  fun x y ⟨α, huniv, hpair⟩ ↦ h x y ⟨α, huniv ▸ Set.infinite_univ, hpair⟩

/-- Generalized Equity implies Generalized Pigou-Dalton (`GE ⇒ GPD`). -/
theorem IsGE.isGPD {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsGE R) : IsGPD R :=
  fun x y ⟨α, hpair⟩ ↦ h x y ⟨α, IsGEPair.isGPDPair hpair⟩

/-- Infinite Equity implies Infinite Pigou-Dalton (`IE ⇒ IPD`). -/
theorem IsIE.isIPD {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsIE R) : IsIPD R :=
  fun x y ⟨α, hinf, hpair⟩ ↦ h x y ⟨α, hinf, IsGEPair.isGPDPair hpair⟩

/-- Weak Equity implies Weak Pigou-Dalton (`WE ⇒ WPD`). -/
theorem IsWE.isWPD {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsWE R) : IsWPD R :=
  fun x y ⟨α, huniv, hpair⟩ ↦ h x y ⟨α, huniv, IsGEPair.isGPDPair hpair⟩

/-- Generalized Equity implies Strong Equity (`GE ⇒ SE`). -/
theorem IsGE.isSE {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsGE R) : IsSE R := by
  intro x y ⟨i, j, hj, hji, hi, hrest⟩
  refine h y x ⟨Order.PairingFn.swap i j, ⟨i, by simp⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · refine Or.inl ⟨hi, ?_, ?_⟩
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_left] using hji
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_left] using hj
    · refine Or.inr ⟨?_, ?_, hj⟩
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_right] using hi
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_right] using hji
  · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
    exact hrest k hk.1 hk.2

/-- Strong Equity implies Hammond Equity (`SE ⇒ HE`). -/
theorem IsSE.isHE {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsSE R) : IsHE R :=
  fun x y hxy ↦ (h x y hxy).1

/-- Generalized Pigou-Dalton implies Pigou-Dalton (`GPD ⇒ PD`). -/
theorem IsGPD.isPD {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsGPD R) : IsPD R := by
  intro x y ⟨i, j, ε, hε, hxj, hyji, hyi, hrest⟩
  refine h y x ⟨Order.PairingFn.swap i j, ⟨i, by simp⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · refine ⟨ε, hε, Or.inl ⟨hyi.symm, ?_, ?_⟩⟩
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_left] using hyji
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_left] using hxj.symm
    · refine ⟨ε, hε, Or.inr ⟨?_, ?_, hxj.symm⟩⟩
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_right] using hyi.symm
      · simpa only [Order.PairingFn.apply_swap, Equiv.swap_apply_right] using hyji
  · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
    exact hrest k hk.1 hk.2

/-- Pareto implies Weak Pareto. -/
theorem IsPareto.isWeakPareto {R : (ℕ → Y) → (ℕ → Y) → Prop} (h : IsPareto R) :
    IsWeakPareto R := by
  intro x y hxy
  refine h x y (fun n ↦ le_of_lt (hxy n)) fun heq ↦ ?_
  have h0 := hxy 0
  rw [heq] at h0
  exact lt_irrefl _ h0

/-- Pareto implies Monotonicity for any social welfare relation (and social welfare order). -/
theorem IsPareto.isMono {R : (ℕ → Y) → (ℕ → Y) → Prop} (hSWR : IsPreorder (ℕ → Y) R)
    (hP : IsPareto R) : IsMono R := by
  intro x y hxy
  by_cases heq : x = y
  · subst heq; exact hSWR.refl x
  · exact (hP x y hxy heq).1

end RelationsAndAxioms

section MotivatingExample

/-- Utility domain `{0, 0.1, 0.25, 0.6, 0.75, 1}` for the motivating example of Section 1.2. -/
def motivatingDomain : Set ℝ :=
  {0, 0.1, 0.25, 0.6, 0.75, 1}

/-- Stream `x = ⟨1, 0, 1, 1, 0, 1, ...⟩` in `motivatingDomain` (period 3). -/
def motivatingStreamX (n : ℕ) : motivatingDomain :=
  if n % 3 = 1 then ⟨0, by simp [motivatingDomain]⟩
  else ⟨1, by simp [motivatingDomain]⟩

/-- Stream `z = ⟨0.75, 0.25, 1, 0.6, 0.1, 1, 1, 0, 1, ...⟩` obtained from `x` by two finite
rank-preserving transfers on indices `(0, 1)` and `(3, 4)`. -/
def motivatingStreamZ (n : ℕ) : motivatingDomain :=
  if n = 0 then ⟨0.75, by simp [motivatingDomain]⟩
  else if n = 1 then ⟨0.25, by simp [motivatingDomain]⟩
  else if n = 3 then ⟨0.6, by simp [motivatingDomain]⟩
  else if n = 4 then ⟨0.1, by simp [motivatingDomain]⟩
  else motivatingStreamX n

/-- Stream `z' = ⟨0.75, 0.25, 1, 0.6, 0.1, 1, 0.6, 0.1, 1, ...⟩` obtained from `z` by infinitely
many rank-preserving transfers on `(3k + 3, 3k + 4)` for `k ≥ 1`. -/
def motivatingStreamZ' (n : ℕ) : motivatingDomain :=
  if n = 0 then ⟨0.75, by simp [motivatingDomain]⟩
  else if n = 1 then ⟨0.25, by simp [motivatingDomain]⟩
  else if n % 3 = 0 then ⟨0.6, by simp [motivatingDomain]⟩
  else if n % 3 = 1 then ⟨0.1, by simp [motivatingDomain]⟩
  else ⟨1, by simp [motivatingDomain]⟩

/-- Every relation satisfying Strong Equity (and transitivity) ranks `motivatingStreamX ≺
motivatingStreamZ`. -/
theorem motivating_x_lt_z {R : (ℕ → motivatingDomain) → (ℕ → motivatingDomain) → Prop}
    (hSWR : IsPreorder (ℕ → motivatingDomain) R) (hSE : IsSE R) :
    Order.StrictPart R motivatingStreamZ motivatingStreamX := by
  let mid : ℕ → motivatingDomain := fun n ↦
    if n = 0 then ⟨0.75, by simp [motivatingDomain]⟩
    else if n = 1 then ⟨0.25, by simp [motivatingDomain]⟩
    else motivatingStreamX n
  have h1 : Order.StrictPart R mid motivatingStreamX := by
    refine hSE motivatingStreamX mid ⟨1, 0, ?_, ?_, ?_, ?_⟩
    · simp [motivatingStreamX, mid]; norm_num
    · simp [mid]; norm_num
    · simp [motivatingStreamX, mid]; norm_num
    · intro k hk1 hk0
      simp [mid, hk0, hk1]
  have h2 : Order.StrictPart R motivatingStreamZ mid := by
    refine hSE mid motivatingStreamZ ⟨4, 3, ?_, ?_, ?_, ?_⟩
    · simp [motivatingStreamZ, mid, motivatingStreamX]; norm_num
    · simp [motivatingStreamZ]; norm_num
    · simp [motivatingStreamZ, mid, motivatingStreamX]; norm_num
    · intro k hk4 hk3
      simp [motivatingStreamZ, mid, hk3, hk4]
  refine ⟨hSWR.trans _ _ _ h2.1 h1.1, fun hxz ↦ h2.2 (hSWR.trans _ _ _ h1.1 hxz)⟩

private lemma motivatingStreamZ_of_ge {n : ℕ} (hn : 5 ≤ n) :
    (motivatingStreamZ n : ℝ) = if n % 3 = 1 then 0 else 1 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp only [motivatingStreamZ, h0, ↓reduceIte, h1, h3, h4, motivatingStreamX]
  split_ifs <;> rfl

private lemma motivatingStreamZ'_of_ge {n : ℕ} (hn : 5 ≤ n) :
    (motivatingStreamZ' n : ℝ) =
      if n % 3 = 0 then 0.6 else if n % 3 = 1 then 0.1 else 1 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp only [motivatingStreamZ', h0, ↓reduceIte, h1]
  split_ifs <;> rfl

/-- Every relation satisfying Generalized Equity ranks `motivatingStreamZ ≺ motivatingStreamZ'`. -/
theorem motivating_z_lt_z' {R : (ℕ → motivatingDomain) → (ℕ → motivatingDomain) → Prop}
    (hGE : IsGE R) :
    Order.StrictPart R motivatingStreamZ' motivatingStreamZ := by
  let S : Set ℕ := {n : ℕ | 5 ≤ n ∧ (n % 3 = 0 ∨ n % 3 = 1)}
  let f : ℕ → ℕ := fun n ↦ if n % 3 = 0 then n + 1 else n - 1
  have hmem : ∀ n ∈ S, f n ∈ S := by
    rintro n ⟨hn5, hn3 | hn3⟩
    · simp only [f, hn3, ↓reduceIte, S, Set.mem_ofPred_eq]
      omega
    · have hne : n % 3 ≠ 0 := by omega
      simp only [f, hne, ↓reduceIte, S, Set.mem_ofPred_eq]
      omega
  have hinv : ∀ n ∈ S, f (f n) = n := by
    rintro n ⟨hn5, hn3 | hn3⟩
    · have hne : (n + 1) % 3 ≠ 0 := by omega
      simp [f, hn3, hne]
    · have hne : n % 3 ≠ 0 := by omega
      have heq : (n - 1) % 3 = 0 := by omega
      simp only [f, hne, ↓reduceIte, heq]
      omega
  let α := Order.PairingFn.ofInvolution S f hmem hinv
  refine hGE motivatingStreamZ' motivatingStreamZ ⟨α, ⟨6, by simp [α, S]⟩, fun i hi ↦ ?_, ?_⟩
  · have hiS : i ∈ S := hi
    rcases hiS with ⟨hi5, hi3 | hi3⟩
    · have hα : α.apply i hi = i + 1 := by
        change f i = i + 1
        simp [f, hi3]
      rw [hα]
      have hi1_ge : 5 ≤ i + 1 := by omega
      have hi1_mod : (i + 1) % 3 = 1 := by omega
      refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [motivatingStreamZ_of_ge hi1_ge, motivatingStreamZ'_of_ge hi1_ge]
        simp [hi1_mod]; norm_num
      · rw [motivatingStreamZ'_of_ge hi1_ge, motivatingStreamZ'_of_ge hi5]
        simp [hi1_mod, hi3]; norm_num
      · rw [motivatingStreamZ'_of_ge hi5, motivatingStreamZ_of_ge hi5]
        simp [hi3]; norm_num
    · have hne0 : i % 3 ≠ 0 := by omega
      have hα : α.apply i hi = i - 1 := by
        change f i = i - 1
        simp [f, hne0]
      rw [hα]
      have hi1_ge : 5 ≤ i - 1 := by omega
      have hi1_mod : (i - 1) % 3 = 0 := by omega
      refine Or.inl ⟨?_, ?_, ?_⟩
      · rw [motivatingStreamZ_of_ge hi5, motivatingStreamZ'_of_ge hi5]
        simp [hi3]; norm_num
      · rw [motivatingStreamZ'_of_ge hi5, motivatingStreamZ'_of_ge hi1_ge]
        simp [hi3, hi1_mod]; norm_num
      · rw [motivatingStreamZ'_of_ge hi1_ge, motivatingStreamZ_of_ge hi1_ge]
        simp [hi1_mod]; norm_num
  · intro k hk
    have hkS : k ∉ S := hk
    rcases k with _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · have hk5 : 5 ≤ k + 5 := by omega
      have hk30 : (k + 5) % 3 ≠ 0 := fun h ↦ hkS ⟨hk5, Or.inl h⟩
      have hk31 : (k + 5) % 3 ≠ 1 := fun h ↦ hkS ⟨hk5, Or.inr h⟩
      ext1
      rw [motivatingStreamZ'_of_ge hk5, motivatingStreamZ_of_ge hk5]
      simp [hk30, hk31]

end MotivatingExample

section OrderTypeResults

/-- **Result 1** (`\label{RE1}`): A subset `S ⊆ ℝ` is well-ordered under `<` if and only if it
contains no infinite strictly decreasing sequence `a_0 > a_1 > a_2 > ...`. -/
theorem wellOrdered_iff_no_strictAnti (S : Set ℝ) :
    WellFoundedLT S ↔ ¬ ∃ f : ℕ → S, StrictAnti f :=
  Order.wellFoundedLT_iff_not_strictAnti

/-- **Result 2** (`\label{RE2}`): A nonempty subset `S ⊆ ℝ` has order type `σ` (is order-isomorphic
to `ℤ`) if and only if `S` has neither a least element nor a greatest element, and for every
Dedekind cut `[S₁, S₂]` of `S`, `S₁` has a greatest element and `S₂` has a least element. -/
theorem orderType_sigma_iff_cut {S : Set ℝ} (hS : S.Nonempty) :
    Nonempty (↥S ≃o ℤ) ↔
      (¬ ∃ m, IsLeast S m) ∧ (¬ ∃ M, IsGreatest S M) ∧
        ∀ S₁ S₂ : Set ℝ, Set.IsOrderCut S S₁ S₂ →
          (∃ m, IsGreatest S₁ m) ∧ (∃ M, IsLeast S₂ M) :=
  Set.nonempty_orderIso_int_iff_isOrderCut hS

end OrderTypeResults

end Papers.arxiv_2012_06481
