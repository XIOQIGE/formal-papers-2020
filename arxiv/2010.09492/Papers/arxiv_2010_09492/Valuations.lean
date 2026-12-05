module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Examples on the sharpness of an
   inequality about multiplicities over hyperfields", arXiv:2010.09492 (v1),
   https://arxiv.org/abs/2010.09492, DOI: https://doi.org/10.13140/RG.2.2.22666.70089. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_09492.Inequality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Krull Valuations, Hyperfield Homomorphisms, and Stringent Hyperfields

This module formalizes Sections 3.2.1–3.2.3 and Section 3.3 of Ziqi Liu's preprint *Examples on
the sharpness of an inequality about multiplicities over hyperfields* (`arXiv:2010.09492v1`), along
with completeness and formalization-note counterexample results for Example 1.1.11 and Proposition
1.2.3, under standard Lean axioms:

1. **Krull valuations and valuative hyperfield homomorphisms (Section 3.2.1–3.2.3)**:
   - `IsAddGroupValuation` and `IsKrullValuation` (Definition 3.2.1), proving that conditions
     (1)–(3) automatically entail `ν 1 = 0`, `ν (-1) = 0`, `ν (-a) = ν a`, ultrametric equality
     `ν (a + b) = max (ν a) (ν b)` when `ν a ≠ ν b`, and equivalence with `NNReal`-valued ring
     valuations (`isKrullValuation_iff_exists_nnreal_valuation`).
   - Example 3.2.2 (`realLogAbs`, `not_isKrullValuation_realLogAbs`) refuting the Archimedean map
     `x ↦ log |x|` at `a = b = 1`, paired with the genuine `p`-adic Krull valuation
     `ratPadicKrullValuation` on `ℚ` (`isKrullValuation_ratPadicKrullValuation`).
   - Proposition 3.2.3 (`isAddGroupValuation_iff_exists_hyperfieldHom`,
     `isKrullValuation_iff_exists_hyperfieldHom`, `isKrullValuation_iff_hyperfieldHom_spec`)
     establishing the exact correspondence between Krull valuations and hyperfield homomorphisms
     into `TropicalHyperfield` (and general `ValuativeHyperfield Γ`).
2. **Stringent hyperfields and hyperoperation completeness (Section 3.3, Ex 1.1.11, Prop 1.2.3)**:
   - Stringency instances for `DiscreteHyper K` and `KrasnerTwo`, and non-stringency of
     `ViroHyperfield` and `PhaseHyperfield` (Definition 3.3.1 & Question 2).
   - Explicit unit-circle arc characterization of `PhaseHyperfield` hyperaddition for non-opposite
     nonzero phases (`PhaseHyperfield.hadd_of_ne_zero_of_ne_neg`, Example 1.1.11).
   - Nonemptiness of polynomial hyperoperations (`HyperPoly.hmul_nonempty`,
     `HyperPoly.hadd_nonempty_of_lt`) and compiling counterexamples to the degree typo `mn` and
     equal-degree cancellation edge case in Proposition 1.2.3.

## Main declarations

- `Papers.arxiv_2010_09492.IsAddGroupValuation`,
  `Papers.arxiv_2010_09492.IsKrullValuation`: valuations into `WithBot Γ` and `WithBot ℝ`
  (Definition 3.2.1).
- `Papers.arxiv_2010_09492.not_isKrullValuation_realLogAbs`,
  `Papers.arxiv_2010_09492.ratPadicKrullValuation`,
  `Papers.arxiv_2010_09492.isKrullValuation_ratPadicKrullValuation`: Example 3.2.2 counterexample
  and `p`-adic witness.
- `Papers.arxiv_2010_09492.isAddGroupValuation_iff_exists_hyperfieldHom`,
  `Papers.arxiv_2010_09492.isKrullValuation_iff_exists_hyperfieldHom`: equivalence between
  valuations and valuative hyperfield homomorphisms (Proposition 3.2.3).
- `Papers.arxiv_2010_09492.DiscreteHyper.instIsStringent`,
  `Papers.arxiv_2010_09492.KrasnerTwo.instIsStringent`,
  `Papers.arxiv_2010_09492.not_isStringent_viroHyperfield`,
  `Papers.arxiv_2010_09492.not_isStringent_phaseHyperfield`: Section 3.3 stringency classification
  benchmarks.

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`):
  - Section 1.1: `PhaseHyperfield.hadd_of_ne_zero_of_ne_neg` (Example 1.1.11).
  - Section 1.2: `HyperPoly.hmul_nonempty`, `HyperPoly.hadd_nonempty_of_lt`,
    `HyperPoly.prop_1_2_3_deg_mul_counterexample`,
    `HyperPoly.prop_1_2_3_hadd_empty_counterexample` (Proposition 1.2.3).
  - Section 3.2: `IsKrullValuation` (Definition 3.2.1), `not_isKrullValuation_realLogAbs` and
    `isKrullValuation_ratPadicKrullValuation` (Example 3.2.2),
    `isKrullValuation_iff_exists_hyperfieldHom` (Proposition 3.2.3).
  - Section 3.3: `DiscreteHyper.instIsStringent`, `KrasnerTwo.instIsStringent`,
    `not_isStringent_viroHyperfield`, `not_isStringent_phaseHyperfield` (Definition 3.3.1 &
    Question 2).

## Formalization notes

- Proposition 1.2.3 (`main.tex`, lines 211–213) prints
  `e_{mn} T^{mn}` instead of `e_{m+n} T^{m+n}` for `p ⊞_mul q`
  (`HyperPoly.prop_1_2_3_deg_mul_counterexample`) and omits that `p ⊞_add q` is empty under
  Definition 1.2.1 (`c_n ≠ 0`) when `deg p = deg q` and `d_n = -c_n`
  (`HyperPoly.prop_1_2_3_hadd_empty_counterexample`).
- Example 3.2.2 (`main.tex`, lines 682–685) prints codomain
  `ℝ ∪ {0}` for `ℝ ∪ {-∞}` and asserts that `x ↦ log |x|` on `ℝ` is a Krull valuation; the
  ultrametric inequality fails at `a = b = 1` (`not_isKrullValuation_realLogAbs`), contrasted with
  the genuine `p`-adic valuation `ratPadicKrullValuation`.
-/

public section

namespace Papers.arxiv_2010_09492

/-! ### 1. Phase Arc Formula and Polynomial Hyperoperation Completeness (Ex 1.1.11 & Prop 1.2.3) -/

/-- Explicit unit-circle normalization formula for `PhaseHyperfield` hyperaddition when `x ≠ 0`,
`y ≠ 0`, and `y ≠ -x`. -/
theorem PhaseHyperfield.hadd_of_ne_zero_of_ne_neg {x y : PhaseHyperfield} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : y ≠ -x) :
    HyperAdd.hadd x y =
      {w : PhaseHyperfield | ∃ (α β : ℝ) (hα : 0 < α) (hβ : 0 < β),
        w = PhaseHyperfield.ofCircle (PhaseHyperfield.unitCircleOfNeZero
          ((α : ℂ) * PhaseHyperfield.toComplex x + (β : ℂ) * PhaseHyperfield.toComplex y)
          (PhaseHyperfield.norm_pos_of_ne_zero_of_ne_neg hx hy hxy hα hβ))} := by
  ext w
  rw [PhaseHyperfield.mem_hadd_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact ⟨α, β, hα, hβ, PhaseHyperfield.ofComplex_of_ne_zero
      (PhaseHyperfield.norm_pos_of_ne_zero_of_ne_neg hx hy hxy hα hβ)⟩
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact ⟨α, β, hα, hβ, (PhaseHyperfield.ofComplex_of_ne_zero
      (PhaseHyperfield.norm_pos_of_ne_zero_of_ne_neg hx hy hxy hα hβ)).symm⟩

namespace HyperPoly

private lemma haddList_top_conv {F : Type*} [KrasnerHyperfield F] (p q : HyperPoly F) :
    haddList ((List.range (p.deg + q.deg + 1)).map
      (fun k ↦ p.coeff k * q.coeff (p.deg + q.deg - k))) =
      {p.coeff p.deg * q.coeff q.deg} := by
  let N := p.deg + q.deg
  let f : ℕ → F := fun k ↦ p.coeff k * q.coeff (N - k)
  have hf_zero : ∀ k ∈ List.range (N + 1), k ≠ p.deg → f k = 0 := by
    intro k hk hne
    rw [List.mem_range] at hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · dsimp [f]; rw [q.coeff_eq_zero_of_gt (by omega), MulZeroClass.mul_zero]
    · dsimp [f]; rw [p.coeff_eq_zero_of_gt hgt, MulZeroClass.zero_mul]
  have hp_mem : p.deg ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
  have hperm_erase : (List.range (N + 1)).Perm
      (p.deg :: (List.range (N + 1)).erase p.deg) := List.perm_cons_erase hp_mem
  have hmap_perm : ((List.range (N + 1)).map f).Perm
      (f p.deg :: ((List.range (N + 1)).erase p.deg).map f) := hperm_erase.map f
  have hrest_zero : (((List.range (N + 1)).erase p.deg).map f) =
      List.replicate N 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, List.length_erase_of_mem hp_mem, List.length_range]; omega, ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hf_zero k (List.mem_of_mem_erase hk) ((List.nodup_range.mem_erase_iff).mp hk).1
  rw [haddList_perm hmap_perm, hrest_zero]
  have hperm2 : (f p.deg :: List.replicate N (0 : F)).Perm
      (List.replicate N (0 : F) ++ [f p.deg]) := by
    simpa using List.perm_append_comm (l₁ := [f p.deg]) (l₂ := List.replicate N (0 : F))
  rw [haddList_perm hperm2, haddList_append, haddList_replicate_zero, haddList_singleton,
    haddSet_singleton_singleton, Polygroup.zero_hadd]
  dsimp [f, N]
  rw [Nat.add_sub_cancel_left]

/-- Polynomial hypermultiplication `p.hmul q` is nonempty for all `p, q : HyperPoly F`. -/
theorem hmul_nonempty {F : Type*} [KrasnerHyperfield F] (p q : HyperPoly F) :
    (p.hmul q).Nonempty := by
  classical
  let N := p.deg + q.deg
  let term : ℕ → List F := fun i ↦ (List.range (i + 1)).map (fun k ↦ p.coeff k * q.coeff (i - k))
  let c : Fin (N + 1) → F := fun j ↦
    if j.1 = N then p.coeff p.deg * q.coeff q.deg else (haddList_nonempty (term j.1)).some
  have hc_top : c (Fin.last N) ≠ 0 := by
    dsimp [c]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact mul_ne_zero p.leading_ne_zero q.leading_ne_zero
  refine ⟨ofFn N c hc_top, (mem_hmul_iff).mpr ⟨rfl, fun i ↦ ?_⟩⟩
  rcases lt_trichotomy i N with hilt | rfl | higt
  · rw [coeff_ofFn_of_le N c hc_top hilt.le]
    dsimp [c]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hilt.ne)]
    exact (haddList_nonempty (term i)).some_mem
  · rw [coeff_ofFn_of_le N c hc_top le_rfl]
    dsimp [c, N]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), haddList_top_conv p q]
    exact Set.mem_singleton _
  · rw [coeff_ofFn_of_gt N c hc_top higt]
    have hzero_list : term i = List.replicate (i + 1) 0 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp [term], ?_⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      by_cases hkp : k ≤ p.deg
      · rw [q.coeff_eq_zero_of_gt (by omega), MulZeroClass.mul_zero]
      · rw [p.coeff_eq_zero_of_gt (by omega), MulZeroClass.zero_mul]
    change (0 : F) ∈ haddList (term i)
    rw [hzero_list, haddList_replicate_zero]
    exact Set.mem_singleton 0

/-- Polynomial hyperaddition `p.hadd q` is nonempty whenever `q.deg < p.deg`. -/
theorem hadd_nonempty_of_lt {F : Type*} [KrasnerHyperfield F] {p q : HyperPoly F}
    (hlt : q.deg < p.deg) : (p.hadd q).Nonempty := by
  classical
  let c : Fin (p.deg + 1) → F := fun j ↦
    if j.1 ≤ q.deg then (Polygroup.hadd_nonempty (p.coeff j.1) (q.coeff j.1)).some
    else p.coeff j.1
  have hc_top : c (Fin.last p.deg) ≠ 0 := by
    dsimp [c]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt))]
    exact p.leading_ne_zero
  refine ⟨ofFn p.deg c hc_top, (mem_hadd_iff_of_ge hlt.le).mpr ⟨rfl, ?_, ?_⟩⟩
  · intro i hi
    rw [coeff_ofFn_of_le p.deg c hc_top (hi.trans hlt.le)]
    dsimp [c]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    exact (Polygroup.hadd_nonempty (p.coeff i) (q.coeff i)).some_mem
  · intro i hgt hle
    rw [coeff_ofFn_of_le p.deg c hc_top hle]
    dsimp [c]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt))

/-- For `p = q = T` over `DiscreteHyper ℝ` (`p.deg = q.deg = 1`), every `r ∈ p.hmul q` has degree
`2 ≠ p.deg * q.deg`. -/
theorem prop_1_2_3_deg_mul_counterexample :
    ∃ p q : HyperPoly (DiscreteHyper ℝ),
      p.deg = 1 ∧ q.deg = 1 ∧ ∀ r ∈ p.hmul q, r.deg ≠ p.deg * q.deg := by
  refine ⟨X_sub_C 0, X_sub_C 0, rfl, rfl, fun r hr ↦ ?_⟩
  have hd := (mem_hmul_iff.mp hr).1
  change r.deg = 1 + 1 at hd
  change r.deg ≠ 1 * 1
  omega

/-- Over `DiscreteHyper ℝ`, there exist equal-degree polynomials `p(T) = T` and `q(T) = -T` whose
polynomial hyperaddition `p.hadd q` is empty because their leading coefficients cancel to zero. -/
theorem prop_1_2_3_hadd_empty_counterexample :
    ∃ p q : HyperPoly (DiscreteHyper ℝ), p.deg = q.deg ∧ p.hadd q = ∅ := by
  let p : HyperPoly (DiscreteHyper ℝ) := X_sub_C 0
  let c : Fin 2 → DiscreteHyper ℝ := ![0, ⟨-1⟩]
  have hc : c (Fin.last 1) ≠ 0 := by
    intro h; have hv := congrArg DiscreteHyper.val h; norm_num [c] at hv
  let q : HyperPoly (DiscreteHyper ℝ) := ofFn 1 c hc
  have hqp : q.deg ≤ p.deg := le_rfl
  refine ⟨p, q, rfl, Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_⟩
  rcases (mem_hadd_iff_of_ge hqp).mp hr with ⟨hrdeg, hrc, _⟩
  have h1 := hrc 1 le_rfl
  have hp1 : p.coeff 1 = ⟨1⟩ := rfl
  have hq1 : q.coeff 1 = ⟨-1⟩ := coeff_ofFn_of_le 1 c hc le_rfl
  rw [hp1, hq1, DiscreteHyper.hadd_def, Set.mem_singleton_iff] at h1
  have hr1_zero : r.coeff r.deg = 0 := by
    rw [hrdeg]
    change r.coeff 1 = 0
    rw [h1]
    apply DiscreteHyper.ext
    change (1 : ℝ) + (-1 : ℝ) = 0
    ring
  exact r.leading_ne_zero hr1_zero

end HyperPoly

/-! ### 2. Krull Valuations and Ordered-Group Valuations (Definition 3.2.1 & Example 3.2.2) -/

/-- Additive Krull valuation `ν : K → WithBot Γ` from a field `K` into an ordered abelian group `Γ`
adjoined with `-∞` (`⊥`), written in the max-ultrametric convention:
(1) `ν a = ⊥ ↔ a = 0`, (2) `ν (a * b) = ν a + ν b`, and (3) `ν (a + b) ≤ max (ν a) (ν b)`. -/
def IsAddGroupValuation {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    (ν : K → WithBot Γ) : Prop :=
  (∀ a : K, ν a = ⊥ ↔ a = 0) ∧
    (∀ a b : K, ν (a * b) = ν a + ν b) ∧
    (∀ a b : K, ν (a + b) ≤ max (ν a) (ν b))

/-- Unfolding of `IsAddGroupValuation`. -/
theorem isAddGroupValuation_def {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    (ν : K → WithBot Γ) :
    IsAddGroupValuation ν =
      ((∀ a : K, ν a = ⊥ ↔ a = 0) ∧
        (∀ a b : K, ν (a * b) = ν a + ν b) ∧
        (∀ a b : K, ν (a + b) ≤ max (ν a) (ν b))) := by rfl

/-- Equivalence characterization of `IsAddGroupValuation`. -/
@[simp, grind =] theorem isAddGroupValuation_iff {K Γ : Type*} [Field K] [AddCommGroup Γ]
    [LinearOrder Γ] {ν : K → WithBot Γ} :
    IsAddGroupValuation ν ↔
      (∀ a : K, ν a = ⊥ ↔ a = 0) ∧
        (∀ a b : K, ν (a * b) = ν a + ν b) ∧
        (∀ a b : K, ν (a + b) ≤ max (ν a) (ν b)) := by rfl

/-- Real-valued Krull valuation `ν : K → WithBot ℝ` (`ℝ ∪ {-∞}`). -/
def IsKrullValuation {K : Type*} [Field K] (ν : K → WithBot ℝ) : Prop :=
  IsAddGroupValuation ν

/-- Unfolding of `IsKrullValuation`. -/
theorem isKrullValuation_def {K : Type*} [Field K] (ν : K → WithBot ℝ) :
    IsKrullValuation ν = IsAddGroupValuation ν := by rfl

/-- Explicit three-axiom characterization of `IsKrullValuation`. -/
@[simp, grind =] theorem isKrullValuation_iff {K : Type*} [Field K] {ν : K → WithBot ℝ} :
    IsKrullValuation ν ↔
      (∀ a : K, ν a = ⊥ ↔ a = 0) ∧
        (∀ a b : K, ν (a * b) = ν a + ν b) ∧
        (∀ a b : K, ν (a + b) ≤ max (ν a) (ν b)) := by rfl

namespace IsAddGroupValuation

section Basic
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] {ν : K → WithBot Γ}

/-- Any valuation sends `0` to `⊥` (`-∞`). -/
theorem map_zero (hν : IsAddGroupValuation ν) : ν 0 = ⊥ :=
  (hν.1 0).mpr rfl

/-- Any valuation sends `1` to `(0 : Γ)` (derived from `ν 1 ≠ ⊥` and `ν (1 * 1) = ν 1 + ν 1`). -/
theorem map_one (hν : IsAddGroupValuation ν) : ν 1 = ((0 : Γ) : WithBot Γ) := by
  have hne : ν 1 ≠ ⊥ := mt (hν.1 1).mp one_ne_zero
  induction h1 : ν 1 using WithBot.recBotCoe with
  | bot => exact absurd h1 hne
  | coe g =>
    have hmul := hν.2.1 1 1
    rw [mul_one, h1, ← WithBot.coe_add, WithBot.coe_inj] at hmul
    have hg : g = 0 := by
      have h := congrArg (· - g) hmul
      simpa using h.symm
    rw [hg]

end Basic

section OrderedGroup
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {ν : K → WithBot Γ}

private lemma eq_zero_of_two_nsmul_eq_zero {g : Γ} (h : g + g = 0) : g = 0 := by
  rcases lt_trichotomy g 0 with hlt | rfl | hgt
  · exact absurd h (add_neg hlt hlt).ne
  · rfl
  · exact absurd h (add_pos hgt hgt).ne'

/-- Any valuation sends `-1` to `(0 : Γ)` by torsion-freeness of `Γ`. -/
theorem map_neg_one (hν : IsAddGroupValuation ν) : ν (-1) = ((0 : Γ) : WithBot Γ) := by
  have hne : ν (-1) ≠ ⊥ := mt (hν.1 (-1)).mp (neg_ne_zero.mpr one_ne_zero)
  induction h1 : ν (-1) using WithBot.recBotCoe with
  | bot => exact absurd h1 hne
  | coe g =>
    have hmul := hν.2.1 (-1) (-1)
    rw [neg_mul_neg, mul_one, hν.map_one, h1, ← WithBot.coe_add, WithBot.coe_inj] at hmul
    rw [eq_zero_of_two_nsmul_eq_zero hmul.symm]

/-- Any valuation is invariant under negation: `ν (-a) = ν a`. -/
theorem map_neg (hν : IsAddGroupValuation ν) (a : K) : ν (-a) = ν a := by
  have h := hν.2.1 (-1) a
  rw [neg_one_mul, hν.map_neg_one] at h
  induction ha : ν a using WithBot.recBotCoe with
  | bot => rw [ha, WithBot.add_bot] at h; exact h
  | coe g => rw [ha, ← WithBot.coe_add, zero_add] at h; exact h

/-- Ultrametric equality: whenever `ν a ≠ ν b`, `ν (a + b) = max (ν a) (ν b)`. -/
theorem map_add_eq_max_of_ne (hν : IsAddGroupValuation ν) {a b : K} (hne : ν a ≠ ν b) :
    ν (a + b) = max (ν a) (ν b) := by
  apply le_antisymm (hν.2.2 a b)
  wlog hlt : ν a < ν b generalizing a b
  · have hgt : ν b < ν a := (lt_or_gt_of_ne hne).resolve_left hlt
    rw [add_comm, max_comm]
    exact this hne.symm hgt
  rw [max_eq_right hlt.le]
  have hsub : b = (a + b) + (-a) := by ring
  have hle := hν.2.2 (a + b) (-a)
  rw [← hsub, hν.map_neg] at hle
  rcases le_total (ν (a + b)) (ν a) with hab | hab
  · rw [max_eq_right hab] at hle
    exact absurd hle (not_le_of_gt hlt)
  · rwa [max_eq_left hab] at hle

end OrderedGroup

end IsAddGroupValuation

private noncomputable def expBot : WithBot ℝ → NNReal :=
  WithBot.recBotCoe 0 (fun r : ℝ ↦ ⟨Real.exp r, (Real.exp_pos r).le⟩)

@[simp] private lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] private lemma expBot_coe (r : ℝ) :
    expBot (r : WithBot ℝ) = ⟨Real.exp r, (Real.exp_pos r).le⟩ := rfl

/-- Equivalence between additive real Krull valuations `ν : K → WithBot ℝ` and multiplicative
`NNReal`-valued Mathlib `Valuation K NNReal` via `Real.exp` / `Real.log`. -/
theorem isKrullValuation_iff_exists_nnreal_valuation {K : Type*} [Field K] (ν : K → WithBot ℝ) :
    IsKrullValuation ν ↔
      ∃ v : Valuation K NNReal, ν 0 = ⊥ ∧
        ∀ a : K, a ≠ 0 → ν a = ((Real.log (v a : ℝ) : ℝ) : WithBot ℝ) := by
  constructor
  · intro hν
    let v : Valuation K NNReal :=
      { toFun := fun a ↦ expBot (ν a)
        map_zero' := by rw [hν.map_zero, expBot_bot]
        map_one' := by
          rw [hν.map_one, expBot_coe]
          exact Subtype.ext Real.exp_zero
        map_mul' := fun a b ↦ by
          by_cases ha : a = 0
          · subst ha; rw [MulZeroClass.zero_mul, hν.map_zero, expBot_bot, MulZeroClass.zero_mul]
          by_cases hb : b = 0
          · subst hb; rw [MulZeroClass.mul_zero, hν.map_zero, expBot_bot, MulZeroClass.mul_zero]
          induction ha_v : ν a using WithBot.recBotCoe with
          | bot => exact absurd ((hν.1 a).mp ha_v) ha
          | coe ra =>
            induction hb_v : ν b using WithBot.recBotCoe with
            | bot => exact absurd ((hν.1 b).mp hb_v) hb
            | coe rb =>
              have hab_v : ν (a * b) = ((ra + rb : ℝ) : WithBot ℝ) := by
                rw [hν.2.1 a b, ha_v, hb_v, ← WithBot.coe_add]
              rw [hab_v, expBot_coe, expBot_coe, expBot_coe]
              exact Subtype.ext (Real.exp_add ra rb)
        map_add_le_max' := fun a b ↦ by
          have hle := hν.2.2 a b
          induction hab_v : ν (a + b) using WithBot.recBotCoe with
          | bot => rw [expBot_bot]; exact bot_le
          | coe rab =>
            rw [hab_v] at hle
            induction ha_v : ν a using WithBot.recBotCoe with
            | bot =>
              induction hb_v : ν b using WithBot.recBotCoe with
              | bot =>
                rw [ha_v, hb_v, max_self] at hle
                exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe rab))
              | coe rb =>
                rw [ha_v, hb_v, max_eq_right bot_le, WithBot.coe_le_coe] at hle
                rw [expBot_coe, expBot_bot, expBot_coe]
                exact le_max_of_le_right (NNReal.coe_le_coe.mp (Real.exp_le_exp.mpr hle))
            | coe ra =>
              induction hb_v : ν b using WithBot.recBotCoe with
              | bot =>
                rw [ha_v, hb_v, max_eq_left bot_le, WithBot.coe_le_coe] at hle
                rw [expBot_coe, expBot_coe, expBot_bot]
                exact le_max_of_le_left (NNReal.coe_le_coe.mp (Real.exp_le_exp.mpr hle))
              | coe rb =>
                rw [ha_v, hb_v, ← WithBot.coe_max, WithBot.coe_le_coe] at hle
                rw [expBot_coe, expBot_coe, expBot_coe]
                rcases le_total ra rb with hr | hr
                · rw [max_eq_right hr] at hle
                  exact le_max_of_le_right (NNReal.coe_le_coe.mp (Real.exp_le_exp.mpr hle))
                · rw [max_eq_left hr] at hle
                  exact le_max_of_le_left (NNReal.coe_le_coe.mp (Real.exp_le_exp.mpr hle)) }
    refine ⟨v, hν.map_zero, fun a ha ↦ ?_⟩
    induction ha_v : ν a using WithBot.recBotCoe with
    | bot => exact absurd ((hν.1 a).mp ha_v) ha
    | coe ra =>
      change ((ra : ℝ) : WithBot ℝ) = ((Real.log (expBot (ν a) : ℝ) : ℝ) : WithBot ℝ)
      rw [ha_v, expBot_coe]
      change ((ra : ℝ) : WithBot ℝ) = ((Real.log (Real.exp ra) : ℝ) : WithBot ℝ)
      rw [Real.log_exp]
  · rintro ⟨v, hv0, hv⟩
    refine ⟨fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · by_cases ha : a = 0
      · subst ha; exact ⟨fun _ ↦ rfl, fun _ ↦ hv0⟩
      · rw [hv a ha]
        exact ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ absurd h ha⟩
    · by_cases ha : a = 0
      · subst ha; rw [MulZeroClass.zero_mul, hv0, WithBot.bot_add]
      by_cases hb : b = 0
      · subst hb; rw [MulZeroClass.mul_zero, hv0, WithBot.add_bot]
      have hab : a * b ≠ 0 := mul_ne_zero ha hb
      rw [hv (a * b) hab, hv a ha, hv b hb, v.map_mul, NNReal.coe_mul, ← WithBot.coe_add,
        WithBot.coe_inj]
      have hva : (v a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (mt v.zero_iff.mp ha)
      have hvb : (v b : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (mt v.zero_iff.mp hb)
      exact Real.log_mul hva hvb
    · by_cases hab : a + b = 0
      · rw [hab, hv0]; exact bot_le
      rw [hv (a + b) hab]
      have hvab_pos : 0 < (v (a + b) : ℝ) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mt v.zero_iff.mp hab))
      have hmax := v.map_add a b
      rcases le_total (v a) (v b) with hle | hle
      · rw [max_eq_right hle] at hmax
        have hb0 : b ≠ 0 := by
          intro hb0; subst hb0
          simp only [v.map_zero, nonpos_iff_eq_zero] at hmax
          exact hab (v.zero_iff.mp hmax)
        have hlog : Real.log (v (a + b) : ℝ) ≤ Real.log (v b : ℝ) :=
          Real.log_le_log hvab_pos (NNReal.coe_le_coe.mpr hmax)
        rw [hv b hb0]
        exact le_max_of_le_right (WithBot.coe_le_coe.mpr hlog)
      · rw [max_eq_left hle] at hmax
        have ha0 : a ≠ 0 := by
          intro ha0; subst ha0
          simp only [v.map_zero, nonpos_iff_eq_zero] at hmax
          exact hab (v.zero_iff.mp hmax)
        have hlog : Real.log (v (a + b) : ℝ) ≤ Real.log (v a : ℝ) :=
          Real.log_le_log hvab_pos (NNReal.coe_le_coe.mpr hmax)
        rw [hv a ha0]
        exact le_max_of_le_left (WithBot.coe_le_coe.mpr hlog)

/-- The Archimedean map `ℝ → WithBot ℝ` sending `0 ↦ ⊥` and `x ≠ 0 ↦ log |x|`. -/
noncomputable def realLogAbs (x : ℝ) : WithBot ℝ :=
  if x = 0 then ⊥ else (Real.log |x| : WithBot ℝ)

/-- The map `x ↦ log |x|` (`realLogAbs`) is **not** a Krull valuation on `ℝ`, since
`realLogAbs (1 + 1) = log 2 > 0 = max (realLogAbs 1) (realLogAbs 1)`. -/
theorem not_isKrullValuation_realLogAbs : ¬ IsKrullValuation realLogAbs := by
  intro hν
  have hle := hν.2.2 1 1
  have h1 : realLogAbs 1 = ((0 : ℝ) : WithBot ℝ) := by
    dsimp [realLogAbs]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), abs_one, Real.log_one]
    rfl
  have h2 : realLogAbs (1 + 1) = (Real.log 2 : WithBot ℝ) := by
    dsimp [realLogAbs]
    have h2ne : (1 : ℝ) + 1 ≠ 0 := by norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2ne)]
    congr 1; norm_num
  rw [h1, h2, max_self, WithBot.coe_le_coe] at hle
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Genuine nontrivial `p`-adic Krull valuation `ℚ → WithBot ℝ` sending `0 ↦ ⊥` and
`q ≠ 0 ↦ log (padicNorm p q)`. -/
noncomputable def ratPadicKrullValuation (p : ℕ) (q : ℚ) : WithBot ℝ :=
  if q = 0 then ⊥ else (Real.log (padicNorm p q : ℝ) : WithBot ℝ)

/-- For every prime `p`, `ratPadicKrullValuation p` is a Krull valuation on `ℚ`. -/
theorem isKrullValuation_ratPadicKrullValuation (p : ℕ) [Fact p.Prime] :
    IsKrullValuation (ratPadicKrullValuation p) := by
  refine ⟨fun q ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · dsimp [ratPadicKrullValuation]
    split_ifs with hq
    · exact ⟨fun _ ↦ hq, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ absurd h hq⟩
  · dsimp [ratPadicKrullValuation]
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte, padicNorm.mul, Rat.cast_mul, ← WithBot.coe_add,
      WithBot.coe_inj]
    have hpa : (padicNorm p a : ℝ) ≠ 0 := by exact_mod_cast padicNorm.ne_zero ha
    have hpb : (padicNorm p b : ℝ) ≠ 0 := by exact_mod_cast padicNorm.ne_zero hb
    exact Real.log_mul hpa hpb
  · dsimp [ratPadicKrullValuation]
    by_cases hab : a + b = 0
    · simp [hab]
    simp only [hab, ↓reduceIte]
    have hpab_pos : 0 < (padicNorm p (a + b) : ℝ) := by
      have hne : padicNorm p (a + b) ≠ 0 := padicNorm.ne_zero hab
      have hnn : 0 ≤ padicNorm p (a + b) := padicNorm.nonneg (a + b)
      exact_mod_cast lt_of_le_of_ne hnn hne.symm
    have hna := padicNorm.nonarchimedean (p := p) (q := a) (r := b)
    rcases le_total (padicNorm p a) (padicNorm p b) with hle | hle
    · rw [max_eq_right hle] at hna
      have hb0 : b ≠ 0 := by
        intro hb0; subst hb0
        rw [padicNorm.zero] at hna
        exact hab (padicNorm.zero_of_padicNorm_eq_zero
          (le_antisymm hna (padicNorm.nonneg (a + 0))))
      have hlog : Real.log (padicNorm p (a + b) : ℝ) ≤ Real.log (padicNorm p b : ℝ) :=
        Real.log_le_log hpab_pos (by exact_mod_cast hna)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
      exact le_max_of_le_right (WithBot.coe_le_coe.mpr hlog)
    · rw [max_eq_left hle] at hna
      have ha0 : a ≠ 0 := by
        intro ha0; subst ha0
        rw [padicNorm.zero] at hna
        exact hab (padicNorm.zero_of_padicNorm_eq_zero
          (le_antisymm hna (padicNorm.nonneg (0 + b))))
      have hlog : Real.log (padicNorm p (a + b) : ℝ) ≤ Real.log (padicNorm p a : ℝ) :=
        Real.log_le_log hpab_pos (by exact_mod_cast hna)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
      exact le_max_of_le_left (WithBot.coe_le_coe.mpr hlog)

/-- Nontriviality witness for `ratPadicKrullValuation`: the `2`-adic valuation of `2 : ℚ` is
`-log 2 ≠ 0`. -/
theorem ratPadicKrullValuation_two_two :
    ratPadicKrullValuation 2 (2 : ℚ) = ((-Real.log 2 : ℝ) : WithBot ℝ) := by
  have hp2 : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
    simpa using padicNorm.padicNorm_p (p := 2)
  dsimp [ratPadicKrullValuation]
  rw [hp2]
  congr 1
  push_cast
  rw [Real.log_inv]

/-! ### 3. Valuations and Valuative Hyperfield Homomorphisms (Proposition 3.2.3) -/

/-- Construct a hyperfield homomorphism `DiscreteHyper K → ValuativeHyperfield Γ` from an
additive-group valuation `ν : K → WithBot Γ`. -/
def ValuativeHyperfield.homOfValuation {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (ν : K → WithBot Γ) (hν : IsAddGroupValuation ν) :
    HyperfieldHom (DiscreteHyper K) (ValuativeHyperfield Γ) where
  toFun x := ⟨ν x.val⟩
  map_zero' := ValuativeHyperfield.ext hν.map_zero
  map_one' := ValuativeHyperfield.ext hν.map_one
  map_mul' x y := ValuativeHyperfield.ext (hν.2.1 x.val y.val)
  image_hadd_subset' x y := by
    rintro _ ⟨z, hz, rfl⟩
    rw [DiscreteHyper.hadd_def, Set.mem_singleton_iff] at hz
    subst hz
    rw [ValuativeHyperfield.mem_hadd_iff]
    by_cases hxy : (⟨ν x.val⟩ : ValuativeHyperfield Γ) = ⟨ν y.val⟩
    · refine .inl ⟨hxy, ?_⟩
      rw [ValuativeHyperfield.le_iff_val_le]
      have hval : ν x.val = ν y.val := congrArg ValuativeHyperfield.val hxy
      simpa [hval] using hν.2.2 x.val y.val
    · refine .inr ⟨hxy, ?_⟩
      have hne : ν x.val ≠ ν y.val := fun h ↦ hxy (ValuativeHyperfield.ext h)
      apply ValuativeHyperfield.ext
      change ν (x.val + y.val) = (max (⟨ν x.val⟩ : ValuativeHyperfield Γ) ⟨ν y.val⟩).val
      have hmax : (max (⟨ν x.val⟩ : ValuativeHyperfield Γ) ⟨ν y.val⟩).val =
          max (ν x.val) (ν y.val) := by
        rcases le_total (ν x.val) (ν y.val) with hle | hle
        · rw [max_eq_right (ValuativeHyperfield.le_iff_val_le.mpr hle), max_eq_right hle]
        · rw [max_eq_left (ValuativeHyperfield.le_iff_val_le.mpr hle), max_eq_left hle]
      rw [hmax]
      exact hν.map_add_eq_max_of_ne hne

/-- Underlying valuation `K → WithBot Γ` of a hyperfield homomorphism
`DiscreteHyper K → ValuativeHyperfield Γ`. -/
def ValuativeHyperfield.valuationOfHom {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (f : HyperfieldHom (DiscreteHyper K) (ValuativeHyperfield Γ)) (a : K) :
    WithBot Γ :=
  (f ⟨a⟩).val

/-- Every hyperfield homomorphism `DiscreteHyper K → ValuativeHyperfield Γ` induces an
additive-group valuation `K → WithBot Γ`. -/
theorem isAddGroupValuation_valuationOfHom {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (f : HyperfieldHom (DiscreteHyper K) (ValuativeHyperfield Γ)) :
    IsAddGroupValuation (ValuativeHyperfield.valuationOfHom f) := by
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · change (f ⟨a⟩).val = (0 : ValuativeHyperfield Γ).val ↔ a = 0
    rw [ValuativeHyperfield.val_injective.eq_iff, f.map_eq_zero_iff]
    exact ⟨fun h ↦ congrArg DiscreteHyper.val h, fun h ↦ DiscreteHyper.ext h⟩
  · change (f ⟨a * b⟩).val = (f ⟨a⟩).val + (f ⟨b⟩).val
    have hm : f (⟨a⟩ * ⟨b⟩) = f ⟨a⟩ * f ⟨b⟩ := f.map_mul ⟨a⟩ ⟨b⟩
    exact congrArg ValuativeHyperfield.val hm
  · have hmem : f ⟨a + b⟩ ∈ HyperAdd.hadd (f ⟨a⟩) (f ⟨b⟩) :=
      f.mem_hadd_map (by rw [DiscreteHyper.hadd_def]; exact Set.mem_singleton _)
    rw [ValuativeHyperfield.mem_hadd_iff] at hmem
    have hle_vf : f ⟨a + b⟩ ≤ max (f ⟨a⟩) (f ⟨b⟩) := by
      rcases hmem with ⟨heq, hle⟩ | ⟨_, heq⟩
      · rw [← heq, max_self]; exact hle
      · rw [heq]
    change (f ⟨a + b⟩).val ≤ max (f ⟨a⟩).val (f ⟨b⟩).val
    rcases le_total (f ⟨a⟩) (f ⟨b⟩) with h | h
    · rw [max_eq_right (ValuativeHyperfield.le_iff_val_le.mp h)]
      rw [max_eq_right h] at hle_vf
      exact ValuativeHyperfield.le_iff_val_le.mp hle_vf
    · rw [max_eq_left (ValuativeHyperfield.le_iff_val_le.mp h)]
      rw [max_eq_left h] at hle_vf
      exact ValuativeHyperfield.le_iff_val_le.mp hle_vf

/-- A map `ν : K → WithBot Γ` is an additive-group valuation if and only if `a ↦ ⟨ν a⟩` defines a
hyperfield homomorphism `DiscreteHyper K → ValuativeHyperfield Γ`. -/
theorem isAddGroupValuation_iff_exists_hyperfieldHom {K Γ : Type*} [Field K] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] (ν : K → WithBot Γ) :
    IsAddGroupValuation ν ↔
      ∃ f : HyperfieldHom (DiscreteHyper K) (ValuativeHyperfield Γ),
        ∀ a : K, (f ⟨a⟩).val = ν a :=
  ⟨fun hν ↦ ⟨ValuativeHyperfield.homOfValuation ν hν, fun _ ↦ rfl⟩,
    fun ⟨f, hf⟩ ↦ by
      have heq : ν = ValuativeHyperfield.valuationOfHom f := funext fun a ↦ (hf a).symm
      rw [heq]; exact isAddGroupValuation_valuationOfHom f⟩

/-- A map `ν : K → WithBot ℝ` is a Krull valuation if and only if `a ↦ ⟨ν a⟩` defines a hyperfield
homomorphism `DiscreteHyper K → TropicalHyperfield`. -/
theorem isKrullValuation_iff_exists_hyperfieldHom {K : Type*} [Field K] (ν : K → WithBot ℝ) :
    IsKrullValuation ν ↔
      ∃ f : HyperfieldHom (DiscreteHyper K) TropicalHyperfield,
        ∀ a : K, (f ⟨a⟩).val = ν a :=
  isAddGroupValuation_iff_exists_hyperfieldHom ν

/-- Direct unbundled hyperfield-homomorphism characterization of `IsKrullValuation`. -/
theorem isKrullValuation_iff_hyperfieldHom_spec {K : Type*} [Field K] (ν : K → WithBot ℝ) :
    IsKrullValuation ν ↔
      (⟨ν 0⟩ : TropicalHyperfield) = 0 ∧
      (⟨ν 1⟩ : TropicalHyperfield) = 1 ∧
      (∀ a b : K, (⟨ν (a * b)⟩ : TropicalHyperfield) = ⟨ν a⟩ * ⟨ν b⟩) ∧
      (∀ a b : K, (⟨ν (a + b)⟩ : TropicalHyperfield) ∈ HyperAdd.hadd ⟨ν a⟩ ⟨ν b⟩) := by
  rw [isKrullValuation_iff_exists_hyperfieldHom]
  constructor
  · rintro ⟨f, hf⟩
    have hfn : ∀ a : K, (⟨ν a⟩ : TropicalHyperfield) = f ⟨a⟩ :=
      fun a ↦ ValuativeHyperfield.ext (hf a).symm
    refine ⟨by rw [hfn 0]; exact f.map_zero, by rw [hfn 1]; exact f.map_one,
      fun a b ↦ by rw [hfn (a * b), hfn a, hfn b]; exact f.map_mul ⟨a⟩ ⟨b⟩,
      fun a b ↦ by
        rw [hfn (a + b), hfn a, hfn b]
        exact f.mem_hadd_map (by rw [DiscreteHyper.hadd_def]; exact Set.mem_singleton _)⟩
  · rintro ⟨h0, h1, hmul, hadd⟩
    refine ⟨{
      toFun := fun x ↦ ⟨ν x.val⟩
      map_zero' := h0
      map_one' := h1
      map_mul' := fun x y ↦ hmul x.val y.val
      image_hadd_subset' := by
        rintro x y _ ⟨z, hz, rfl⟩
        rw [DiscreteHyper.hadd_def, Set.mem_singleton_iff] at hz
        subst hz
        exact hadd x.val y.val }, fun _ ↦ rfl⟩

/-! ### 4. Stringency Benchmarks (Section 3.3, Definition 3.3.1 & Question 2) -/

/-- Every classical field `DiscreteHyper K` is a stringent hyperfield (`a + b = {a + b}` is always
a singleton). -/
instance DiscreteHyper.instIsStringent {K : Type*} [Field K] : IsStringent (DiscreteHyper K) where
  hadd_singleton_of_ne_neg a b _ := ⟨⟨a.val + b.val⟩, DiscreteHyper.hadd_def a b⟩

/-- The Krasner hyperfield `KrasnerTwo` (`𝕂`) is stringent (`1 ≠ -1` is vacuous since `-1 = 1`). -/
instance KrasnerTwo.instIsStringent : IsStringent KrasnerTwo where
  hadd_singleton_of_ne_neg a b hab := by
    cases a <;> cases b
    · exact absurd rfl hab
    · exact ⟨.one, rfl⟩
    · exact ⟨.one, rfl⟩
    · exact absurd rfl hab

/-- The Viro hyperfield `𝕍` is **not** stringent: `1 ≠ -2` (`-2 = 2` in `𝕍`), while
`1 + 2 = [1, 3]` contains both `1` and `3`. -/
theorem not_isStringent_viroHyperfield : ¬ IsStringent ViroHyperfield := by
  intro hstr
  have hne : (1 : ViroHyperfield) ≠ -(⟨2⟩ : ViroHyperfield) := by
    rw [ViroHyperfield.neg_eq_self]
    intro h
    have hv := congrArg (fun x : ViroHyperfield ↦ (x.val : ℝ)) h
    norm_num [ViroHyperfield.val_one] at hv
  obtain ⟨c, hc⟩ := hstr.hadd_singleton_of_ne_neg 1 ⟨2⟩ hne
  have h1 : (1 : ViroHyperfield) ∈ HyperAdd.hadd (1 : ViroHyperfield) ⟨2⟩ := by
    rw [ViroHyperfield.mem_hadd_iff]; norm_num [ViroHyperfield.val_one]
  have h3 : (⟨3⟩ : ViroHyperfield) ∈ HyperAdd.hadd (1 : ViroHyperfield) ⟨2⟩ := by
    rw [ViroHyperfield.mem_hadd_iff]; norm_num [ViroHyperfield.val_one]
  rw [hc, Set.mem_singleton_iff] at h1 h3
  have hv := congrArg (fun x : ViroHyperfield ↦ (x.val : ℝ)) (h1.trans h3.symm)
  norm_num [ViroHyperfield.val_one] at hv

/-- The phase hyperfield `ℙ` is **not** stringent: `1 ≠ -i`, while `1 + i` contains the distinct
phases of `1 + i` and `2 + i`. -/
theorem not_isStringent_phaseHyperfield : ¬ IsStringent PhaseHyperfield := by
  intro hstr
  let ui : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let pi : PhaseHyperfield := PhaseHyperfield.ofCircle ui
  have hpi_c : PhaseHyperfield.toComplex pi = Complex.I := rfl
  have hne : (1 : PhaseHyperfield) ≠ -pi := by
    intro h
    have hv := congrArg PhaseHyperfield.toComplex h
    rw [PhaseHyperfield.toComplex_one, PhaseHyperfield.toComplex_neg, hpi_c] at hv
    have hre := congrArg Complex.re hv
    norm_num at hre
  obtain ⟨c, hc⟩ := hstr.hadd_singleton_of_ne_neg 1 pi hne
  have hw1 : PhaseHyperfield.ofComplex (1 + Complex.I) ∈ HyperAdd.hadd 1 pi := by
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    rw [PhaseHyperfield.toComplex_one, hpi_c]
    congr 1; push_cast; ring
  have hw2 : PhaseHyperfield.ofComplex (2 + Complex.I) ∈ HyperAdd.hadd 1 pi := by
    refine ⟨2, 1, zero_lt_two, zero_lt_one, ?_⟩
    rw [PhaseHyperfield.toComplex_one, hpi_c]
    congr 1; push_cast; ring
  rw [hc, Set.mem_singleton_iff] at hw1 hw2
  have heq := congrArg PhaseHyperfield.toComplex (hw1.trans hw2.symm)
  have hz1 : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; norm_num at hre
  have hz2 : (2 : ℂ) + Complex.I ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; norm_num at hre
  rw [PhaseHyperfield.ofComplex_of_ne_zero hz1, PhaseHyperfield.ofComplex_of_ne_zero hz2,
    PhaseHyperfield.toComplex_ofCircle, PhaseHyperfield.toComplex_ofCircle,
    PhaseHyperfield.coe_unitCircleOfNeZero, PhaseHyperfield.coe_unitCircleOfNeZero] at heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im] at hre him
  norm_num at hre him
  have hn2 : ‖(2 : ℂ) + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hz2
  have hn1 : ‖(1 : ℂ) + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hz1
  have hrel1 : ‖(2 : ℂ) + Complex.I‖ = 2 * ‖(1 : ℂ) + Complex.I‖ := by
    field_simp [hn1, hn2] at hre; linarith
  have hrel2 : ‖(2 : ℂ) + Complex.I‖ = ‖(1 : ℂ) + Complex.I‖ := by
    field_simp [hn1, hn2] at him; linarith
  have hn1_pos : 0 < ‖(1 : ℂ) + Complex.I‖ := norm_pos_iff.mpr hz1
  linarith

end Papers.arxiv_2010_09492
