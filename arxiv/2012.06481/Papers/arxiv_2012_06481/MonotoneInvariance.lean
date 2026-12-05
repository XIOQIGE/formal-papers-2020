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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2012_06481.FiniteRepresentations
public import Papers.arxiv_2012_06481.ImpossibilityExamples

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Monotone Invariance and General Finite-Domain Representations

Formalization of Lemma 1 (`\label{L1}`) of Ram S. Dubey and Giorgio Laguzzi, *"Equitable
preference relations on infinite utility streams"* (`arXiv:2012.06481v1`), together with general
existence theorems for social welfare functions on arbitrary finite utility domains of cardinality
at most 5 or 7 and sharp counterexamples to weak-monotone invariance and GPD invariance.

## Main declarations

- `Papers.«arxiv-2012.06481».pullbackSWR`, `pullbackSWF`: pullback of social welfare relations and
  social welfare functions along maps `f : I → Y`.
- `Papers.«arxiv-2012.06481».lemma1_counterexample_weak_mono`: counterexample showing literal
  weak monotonicity (`Monotone f ∨ Antitone f`) does not preserve Generalized Equity.
- `Papers.«arxiv-2012.06481».pullbackSWR_isPreorder`, `pullbackSWR_isPreferenceRel`,
  `pullbackSWR_represents`, `pullbackSWR_isAN`, `pullbackSWF_isANSWF`, `pullbackSWR_isGE`,
  `pullbackSWF_isGESWF`, `pullbackSWR_isIE`, `pullbackSWF_isIESWF`, `pullbackSWR_isWE`,
  `pullbackSWF_isWESWF`, `pullbackSWR_isMono_of_strictMono`, `pullbackSWF_isMonoSWF_of_strictMono`,
  `lemma1_invariance`, `lemma1_invariance_mono`: pullback invariance under strictly monotone
  (and strictly antitone) transformations.
- `Papers.«arxiv-2012.06481».pullbackSWR_not_isGPD_of_strictMono`, `pullbackSWR_isGPD`,
  `pullbackSWF_isGPDSWF`, `pullbackSWR_isIPD`, `pullbackSWF_isIPDSWF`, `pullbackSWR_isWPD`,
  `pullbackSWF_isWPDSWF`: counterexample to strictly monotone GPD invariance and positive invariance
  under non-degenerate affine maps.
- `Papers.«arxiv-2012.06481».exists_swf_ge_mono_of_card_le_five`,
  `exists_swf_ge_of_card_le_seven`: existence of GE + M (resp. GE) SWFs on all finite utility
  domains `Y ⊆ ℝ` with `Y.ncard ≤ 5` (resp. `Y.ncard ≤ 7`).

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4 (lines 709–721) & Appendix (lines 1005–1067): Lemma `\label{L1}` and affine
    invariance for `GPD`, `IPD`, `WPD`.

## Formalization notes

- **Lemma `\label{L1}` (`arXiv:2012.06481v1`, lines 714–721)**: stated for a "monotone (increasing
  or decreasing)" function `f : I → Y`, whereas the proof uses strict inequality preservation. Under
  literal weak monotonicity (`Monotone f ∨ Antitone f`), constant maps from `ℤ` to `{0}` violate
  the conclusion (`lemma1_counterexample_weak_mono`). Requiring `StrictMono f ∨ StrictAnti f`
  repairs invariance for `GE`, `IE`, `WE`, `AN`, `IsPreorder`, `Order.IsPreferenceRel`, and
  `Order.RepresentsPreference` (and `StrictMono f` preserves `M`). Moreover, `GPD` is not
  invariant under arbitrary `StrictMono f` (`pullbackSWR_not_isGPD_of_strictMono`), holding instead
  under non-degenerate affine maps (`pullbackSWR_isGPD`, `pullbackSWF_isGPDSWF`).
-/

public section

namespace Papers.arxiv_2012_06481

section Lemma1

/-- Pullback of a preference relation `R` on `ℕ → Y` along `f : I → Y`. -/
def pullbackSWR {I Y : Set ℝ} (R : (ℕ → Y) → (ℕ → Y) → Prop) (f : I → Y) (x y : ℕ → I) : Prop :=
  R (f ∘ x) (f ∘ y)

/-- Pullback of a social welfare function `W` on `ℕ → Y` along `f : I → Y`. -/
def pullbackSWF {I Y : Set ℝ} (W : (ℕ → Y) → ℝ) (f : I → Y) (x : ℕ → I) : ℝ :=
  W (f ∘ x)

private def ex1XZ (n : ℕ) : ℤ :=
  match n % 4 with
  | 0 => 4 * (n / 4) + 1
  | 1 => 4 * (n / 4) + 4
  | 2 => -4 * (n / 4) - 1
  | _ => -4 * (n / 4) - 4

private def ex1YZ (n : ℕ) : ℤ :=
  match n % 4 with
  | 0 => 4 * (n / 4) + 2
  | 1 => 4 * (n / 4) + 3
  | 2 => -4 * (n / 4) - 2
  | _ => -4 * (n / 4) - 3

private lemma ex1_alpha_ineq (n : ℕ) :
    let m := if n % 2 = 0 then n + 1 else n - 1
    (ex1XZ n < ex1YZ n ∧ ex1YZ n < ex1YZ m ∧ ex1YZ m < ex1XZ m) ∨
      (ex1XZ m < ex1YZ m ∧ ex1YZ m < ex1YZ n ∧ ex1YZ n < ex1XZ n) := by
  dsimp only
  have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod4 with h | h | h | h
  · have h2 : n % 2 = 0 := by omega
    have h4 : (n + 1) % 4 = 1 := by omega
    refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h2, ↓reduceIte, h, h4] <;> omega
  · have h2 : n % 2 ≠ 0 := by omega
    have h4 : (n - 1) % 4 = 0 := by omega
    refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h2, ↓reduceIte, h, h4] <;> omega
  · have h2 : n % 2 = 0 := by omega
    have h4 : (n + 1) % 4 = 3 := by omega
    refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h2, ↓reduceIte, h, h4] <;> omega
  · have h2 : n % 2 ≠ 0 := by omega
    have h4 : (n - 1) % 4 = 2 := by omega
    refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h2, ↓reduceIte, h, h4] <;> omega

private def ex1BetaFn (n : ℕ) : ℕ :=
  if n = 0 then 2
  else if n = 2 then 0
  else if n % 2 = 1 then n + 3
  else n - 3

private lemma ex1BetaFn_invol (n : ℕ) : ex1BetaFn (ex1BetaFn n) = n := by
  by_cases h0 : n = 0
  · subst h0; decide
  · by_cases h2 : n = 2
    · subst h2; decide
    · by_cases hodd : n % 2 = 1
      · have hm : ex1BetaFn n = n + 3 := by simp [ex1BetaFn, h0, h2, hodd]
        have hm0 : n + 3 ≠ 0 := by omega
        have hm2 : n + 3 ≠ 2 := by omega
        have hmodd : (n + 3) % 2 ≠ 1 := by omega
        rw [hm]
        simp only [ex1BetaFn, hm0, ↓reduceIte, hm2, hmodd]
        omega
      · have hm : ex1BetaFn n = n - 3 := by simp [ex1BetaFn, h0, h2, hodd]
        have hn3 : 4 ≤ n := by omega
        have hm0 : n - 3 ≠ 0 := by omega
        have hm2 : n - 3 ≠ 2 := by omega
        have hmodd : (n - 3) % 2 = 1 := by omega
        rw [hm]
        simp only [ex1BetaFn, hm0, ↓reduceIte, hm2, hmodd]
        omega

private lemma ex1_beta_ineq (n : ℕ) :
    (ex1YZ n < ex1XZ n ∧ ex1XZ n < ex1XZ (ex1BetaFn n) ∧
        ex1XZ (ex1BetaFn n) < ex1YZ (ex1BetaFn n)) ∨
      (ex1YZ (ex1BetaFn n) < ex1XZ (ex1BetaFn n) ∧ ex1XZ (ex1BetaFn n) < ex1XZ n ∧
        ex1XZ n < ex1YZ n) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp [ex1BetaFn, ex1XZ, ex1YZ]
  · by_cases hn2 : n = 2
    · subst hn2
      refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp [ex1BetaFn, ex1XZ, ex1YZ]
    · have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod4 with h | h | h | h
      · have hodd : n % 2 ≠ 1 := by omega
        have hm : ex1BetaFn n = n - 3 := by simp [ex1BetaFn, hn0, hn2, hodd]
        have h4 : (n - 3) % 4 = 1 := by omega
        rw [hm]
        refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h, h4] <;> omega
      · have hodd : n % 2 = 1 := by omega
        have hm : ex1BetaFn n = n + 3 := by simp [ex1BetaFn, hn0, hn2, hodd]
        have h4 : (n + 3) % 4 = 0 := by omega
        rw [hm]
        refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h, h4] <;> omega
      · have hodd : n % 2 ≠ 1 := by omega
        have hm : ex1BetaFn n = n - 3 := by simp [ex1BetaFn, hn0, hn2, hodd]
        have h4 : (n - 3) % 4 = 3 := by omega
        rw [hm]
        refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h, h4] <;> omega
      · have hodd : n % 2 = 1 := by omega
        have hm : ex1BetaFn n = n + 3 := by simp [ex1BetaFn, hn0, hn2, hodd]
        have h4 : (n + 3) % 4 = 2 := by omega
        rw [hm]
        refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp only [ex1XZ, ex1YZ, h, h4] <;> omega

/-- Counterexample to literal weak-monotone domain invariance: a constant function `f` from `ℤ` to
`{0}` is both monotone and antitone, and `{0}` admits a social welfare relation and function
satisfying Generalized Equity, Finite Anonymity, and Monotonicity, yet `ℕ → ℤ` admits no social
welfare relation satisfying Generalized Equity. -/
theorem lemma1_counterexample_weak_mono :
    let I : Set ℝ := Set.range ((↑) : ℤ → ℝ)
    let Y : Set ℝ := {(0 : ℝ)}
    let f : I → Y := fun _ ↦ ⟨0, rfl⟩
    (Monotone f ∧ Antitone f) ∧
      (∃ (R : (ℕ → Y) → (ℕ → Y) → Prop) (W : (ℕ → Y) → ℝ),
        Order.RepresentsPreference R W ∧ IsPreorder (ℕ → Y) R ∧ IsGE R ∧ IsAN R ∧ IsMono R) ∧
      ¬ ∃ R' : (ℕ → I) → (ℕ → I) → Prop, IsPreorder (ℕ → I) R' ∧ IsGE R' := by
  dsimp only
  refine ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩, ?_, ?_⟩
  · let W : (ℕ → ({(0 : ℝ)} : Set ℝ)) → ℝ := fun _ ↦ 0
    refine ⟨swfRel W, W, swfRel_representsPreference W, (swfRel_isPreferenceRel W).isPreorder,
      ?_, ?_, ?_⟩
    · rintro x y ⟨α, ⟨i, hi⟩, hpair, _⟩
      have hxi : (x i : ℝ) = 0 := (x i).2
      have hyi : (y i : ℝ) = 0 := (y i).2
      have hxa : (x (α.apply i hi) : ℝ) = 0 := (x (α.apply i hi)).2
      have hya : (y (α.apply i hi) : ℝ) = 0 := (y (α.apply i hi)).2
      rcases hpair i hi with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    · intro x y _
      exact ⟨le_rfl, le_rfl⟩
    · intro x y _
      exact le_rfl
  · rintro ⟨R', _, hGE⟩
    let x : ℕ → Set.range ((↑) : ℤ → ℝ) := fun n ↦ ⟨(ex1XZ n : ℝ), ex1XZ n, rfl⟩
    let y : ℕ → Set.range ((↑) : ℤ → ℝ) := fun n ↦ ⟨(ex1YZ n : ℝ), ex1YZ n, rfl⟩
    let α : PairingFn := Order.PairingFn.ofInvolution Set.univ
      (fun n ↦ if n % 2 = 0 then n + 1 else n - 1)
      (fun _ _ ↦ Set.mem_univ _)
      (fun n _ ↦ by split_ifs <;> omega)
    let β : PairingFn := Order.PairingFn.ofInvolution Set.univ ex1BetaFn
      (fun _ _ ↦ Set.mem_univ _) (fun n _ ↦ ex1BetaFn_invol n)
    have hpair_yx : IsGEPair α y x := by
      refine ⟨⟨0, Set.mem_univ 0⟩, fun n hn ↦ ?_, fun k hk ↦ absurd (Set.mem_univ k) hk⟩
      simp only [x, y, α]
      rcases ex1_alpha_ineq n with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨Int.cast_lt.mpr h1, Int.cast_lt.mpr h2, Int.cast_lt.mpr h3⟩
      · exact Or.inr ⟨Int.cast_lt.mpr h1, Int.cast_lt.mpr h2, Int.cast_lt.mpr h3⟩
    have hpair_xy : IsGEPair β x y := by
      refine ⟨⟨0, Set.mem_univ 0⟩, fun n hn ↦ ?_, fun k hk ↦ absurd (Set.mem_univ k) hk⟩
      simp only [x, y, β]
      rcases ex1_beta_ineq n with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨Int.cast_lt.mpr h1, Int.cast_lt.mpr h2, Int.cast_lt.mpr h3⟩
      · exact Or.inr ⟨Int.cast_lt.mpr h1, Int.cast_lt.mpr h2, Int.cast_lt.mpr h3⟩
    exact (hGE y x ⟨α, hpair_yx⟩).2 (hGE x y ⟨β, hpair_xy⟩).1

/-- Pullback along any `f : I → Y` preserves social welfare relations (`IsPreorder`). -/
theorem pullbackSWR_isPreorder {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} (f : I → Y)
    (hR : IsPreorder (ℕ → Y) R) : IsPreorder (ℕ → I) (pullbackSWR R f) :=
  @IsPreorder.mk _ _ ⟨fun x ↦ hR.refl (f ∘ x)⟩
    ⟨fun _ _ _ hxy hyz ↦ hR.trans _ _ _ hxy hyz⟩

/-- Pullback along any `f : I → Y` preserves social welfare orders (`Order.IsPreferenceRel`). -/
theorem pullbackSWR_isPreferenceRel {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} (f : I → Y)
    (hR : Order.IsPreferenceRel R) : Order.IsPreferenceRel (pullbackSWR R f) :=
  ⟨fun x y ↦ hR.complete (f ∘ x) (f ∘ y), fun _ _ _ hxy hyz ↦ hR.trans hxy hyz⟩

/-- Pullback along any `f : I → Y` preserves social welfare function representations. -/
theorem pullbackSWR_represents {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {W : (ℕ → Y) → ℝ}
    (f : I → Y) (h : Order.RepresentsPreference R W) :
    Order.RepresentsPreference (pullbackSWR R f) (pullbackSWF W f) :=
  fun x y ↦ h (f ∘ x) (f ∘ y)

/-- Pullback along any `f : I → Y` preserves Finite Anonymity for relations. -/
theorem pullbackSWR_isAN {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} (f : I → Y)
    (hAN : IsAN R) : IsAN (pullbackSWR R f) := by
  rintro x y ⟨i, j, hxy1, hxy2, hxyk⟩
  exact hAN (f ∘ x) (f ∘ y)
    ⟨i, j, congrArg f hxy1, congrArg f hxy2, fun k hki hkj ↦ congrArg f (hxyk k hki hkj)⟩

/-- Pullback along any `f : I → Y` preserves Finite Anonymity for social welfare functions. -/
theorem pullbackSWF_isANSWF {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} (f : I → Y) (hAN : IsANSWF W) :
    IsANSWF (pullbackSWF W f) :=
  pullbackSWR_isAN f hAN

private lemma isGEPair_comp {I Y : Set ℝ} {f : I → Y} (hf : StrictMono f ∨ StrictAnti f)
    {α : PairingFn} {x y : ℕ → I} (h : IsGEPair α x y) : IsGEPair α (f ∘ x) (f ∘ y) := by
  refine ⟨h.1, fun i hi ↦ ?_, fun k hk ↦ congrArg f (h.2.2 k hk)⟩
  rcases hf with hsm | hsa
  · rcases h.2.1 i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨Subtype.coe_lt_coe.mpr (hsm (Subtype.coe_lt_coe.mp h1)),
        Subtype.coe_lt_coe.mpr (hsm (Subtype.coe_lt_coe.mp h2)),
        Subtype.coe_lt_coe.mpr (hsm (Subtype.coe_lt_coe.mp h3))⟩
    · exact Or.inr ⟨Subtype.coe_lt_coe.mpr (hsm (Subtype.coe_lt_coe.mp h1)),
        Subtype.coe_lt_coe.mpr (hsm (Subtype.coe_lt_coe.mp h2)),
        Subtype.coe_lt_coe.mpr (hsm (Subtype.coe_lt_coe.mp h3))⟩
  · rcases h.2.1 i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨Subtype.coe_lt_coe.mpr (hsa (Subtype.coe_lt_coe.mp h3)),
        Subtype.coe_lt_coe.mpr (hsa (Subtype.coe_lt_coe.mp h2)),
        Subtype.coe_lt_coe.mpr (hsa (Subtype.coe_lt_coe.mp h1))⟩
    · exact Or.inl ⟨Subtype.coe_lt_coe.mpr (hsa (Subtype.coe_lt_coe.mp h3)),
        Subtype.coe_lt_coe.mpr (hsa (Subtype.coe_lt_coe.mp h2)),
        Subtype.coe_lt_coe.mpr (hsa (Subtype.coe_lt_coe.mp h1))⟩

/-- Pullback along a strictly monotone or strictly antitone map preserves Generalized Equity for
relations. -/
theorem pullbackSWR_isGE {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {f : I → Y}
    (hf : StrictMono f ∨ StrictAnti f) (hGE : IsGE R) : IsGE (pullbackSWR R f) :=
  fun x y ⟨α, hpair⟩ ↦ hGE (f ∘ x) (f ∘ y) ⟨α, isGEPair_comp hf hpair⟩

/-- Pullback along a strictly monotone or strictly antitone map preserves Generalized Equity for
social welfare functions. -/
theorem pullbackSWF_isGESWF {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} {f : I → Y}
    (hf : StrictMono f ∨ StrictAnti f) (hGE : IsGESWF W) : IsGESWF (pullbackSWF W f) :=
  pullbackSWR_isGE hf hGE

/-- Pullback along a strictly monotone or strictly antitone map preserves Infinite Equity for
relations. -/
theorem pullbackSWR_isIE {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {f : I → Y}
    (hf : StrictMono f ∨ StrictAnti f) (hIE : IsIE R) : IsIE (pullbackSWR R f) :=
  fun x y ⟨α, hinf, hpair⟩ ↦ hIE (f ∘ x) (f ∘ y) ⟨α, hinf, isGEPair_comp hf hpair⟩

/-- Pullback along a strictly monotone or strictly antitone map preserves Infinite Equity for
social welfare functions. -/
theorem pullbackSWF_isIESWF {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} {f : I → Y}
    (hf : StrictMono f ∨ StrictAnti f) (hIE : IsIESWF W) : IsIESWF (pullbackSWF W f) :=
  pullbackSWR_isIE hf hIE

/-- Pullback along a strictly monotone or strictly antitone map preserves Weak Equity for
relations. -/
theorem pullbackSWR_isWE {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {f : I → Y}
    (hf : StrictMono f ∨ StrictAnti f) (hWE : IsWE R) : IsWE (pullbackSWR R f) :=
  fun x y ⟨α, huniv, hpair⟩ ↦ hWE (f ∘ x) (f ∘ y) ⟨α, huniv, isGEPair_comp hf hpair⟩

/-- Pullback along a strictly monotone or strictly antitone map preserves Weak Equity for
social welfare functions. -/
theorem pullbackSWF_isWESWF {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} {f : I → Y}
    (hf : StrictMono f ∨ StrictAnti f) (hWE : IsWESWF W) : IsWESWF (pullbackSWF W f) :=
  pullbackSWR_isWE hf hWE

private lemma fourSet_no_gpd {a b c d ε : ℝ} (ha : a ∈ ({0, 1, 8, 27} : Set ℝ))
    (hb : b ∈ ({0, 1, 8, 27} : Set ℝ)) (hc : c ∈ ({0, 1, 8, 27} : Set ℝ))
    (hd : d ∈ ({0, 1, 8, 27} : Set ℝ)) (hε : 0 < ε) (h1 : a + ε = b) (h2 : b < c)
    (h3 : c = d - ε) : False := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> try linarith
  all_goals
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> linarith

/-- Counterexample showing that Generalized Pigou-Dalton is not invariant under arbitrary strictly
increasing maps `f : I → Y`: `f(t) = t^3` from `{0, 1, 2, 3}` to `{0, 1, 8, 27}` is strictly
monotone, and `{0, 1, 8, 27}` admits an SWF satisfying GPD whose pullback along `f` fails GPD. -/
theorem pullbackSWR_not_isGPD_of_strictMono :
    let I : Set ℝ := {0, 1, 2, 3}
    let Y : Set ℝ := {0, 1, 8, 27}
    let f : I → Y := fun x ↦ ⟨x.1 ^ 3, by
      rcases x with ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl | rfl <;>
        [simp [Y]; simp [Y]; (simp [Y]; norm_num); (simp [Y]; norm_num)]⟩
    StrictMono f ∧
      ∃ (R : (ℕ → Y) → (ℕ → Y) → Prop) (W : (ℕ → Y) → ℝ),
        Order.RepresentsPreference R W ∧ IsPreorder (ℕ → Y) R ∧ IsGPD R ∧ IsGPDSWF W ∧
          ¬ IsGPD (pullbackSWR R f) ∧ ¬ IsGPDSWF (pullbackSWF W f) := by
  classical
  let I : Set ℝ := {0, 1, 2, 3}
  let Y : Set ℝ := {0, 1, 8, 27}
  let f : I → Y := fun x ↦ ⟨x.1 ^ 3, by
    rcases x with ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl | rfl <;>
      [simp [Y]; simp [Y]; (simp [Y]; norm_num); (simp [Y]; norm_num)]⟩
  have hf : StrictMono f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change a < b at hab
    change a ^ 3 < b ^ 3
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      linarith
  let W : (ℕ → Y) → ℝ := fun u ↦ if (u 0 : ℝ) = 0 ∧ (u 1 : ℝ) = 27 then 1 else 0
  have hGPD_W : IsGPDSWF W := by
    rintro u v ⟨α, ⟨i, hi⟩, hpair, _⟩
    rcases hpair i hi with ⟨ε, hε, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact (fourSet_no_gpd (v i).2 (u i).2 (u (α.apply i hi)).2 (v (α.apply i hi)).2
        hε h1 h2 h3).elim
    · exact (fourSet_no_gpd (v (α.apply i hi)).2 (u (α.apply i hi)).2 (u i).2 (v i).2
        hε h1 h2 h3).elim
  have hnot_GPD : ¬ IsGPDSWF (pullbackSWF W f) := by
    intro hGPD
    let x : ℕ → I := fun n ↦ if n = 0 then ⟨1, by simp [I]⟩ else if n = 1 then ⟨2, by simp [I]⟩
      else ⟨0, by simp [I]⟩
    let y : ℕ → I := fun n ↦ if n = 0 then ⟨0, by simp [I]⟩ else if n = 1 then ⟨3, by simp [I]⟩
      else ⟨0, by simp [I]⟩
    have hpair : IsGPDPair (Order.PairingFn.swap 0 1) x y := by
      refine ⟨⟨0, by simp⟩, fun i hi ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with rfl | rfl
        · simp only [Order.PairingFn.apply_swap, Equiv.swap_apply_left]
          refine ⟨1, by norm_num, Or.inl ⟨?_, ?_, ?_⟩⟩
          · simp [x, y]
          · simp [x]
          · simp [x, y]; norm_num
        · simp only [Order.PairingFn.apply_swap, Equiv.swap_apply_right]
          refine ⟨1, by norm_num, Or.inr ⟨?_, ?_, ?_⟩⟩
          · simp [x, y]
          · simp [x]
          · simp [x, y]; norm_num
      · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] at hk
        simp [x, y, hk.1, hk.2]
    have hlt := (strictPart_swfRel _ x y).mp (hGPD x y ⟨Order.PairingFn.swap 0 1, hpair⟩)
    have hWx : pullbackSWF W f x = 0 := by
      change W (f ∘ x) = 0
      simp only [W, Function.comp_apply, f, x]
      norm_num
    have hWy : pullbackSWF W f y = 1 := by
      change W (f ∘ y) = 1
      simp only [W, Function.comp_apply, f, y]
      norm_num
    linarith
  exact ⟨hf, swfRel W, W, swfRel_representsPreference W, (swfRel_isPreferenceRel W).isPreorder,
    hGPD_W, hGPD_W, hnot_GPD, hnot_GPD⟩

private lemma gpd_step_affine {I Y : Set ℝ} {f : I → Y} {a b : ℝ} (ha : a ≠ 0)
    (haff : ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b) {u₁ u₂ v₁ v₂ : I} {ε : ℝ} (hε : 0 < ε)
    (h1 : (v₁ : ℝ) + ε = u₁) (h2 : (u₁ : ℝ) < u₂) (h3 : (u₂ : ℝ) = v₂ - ε) :
    ∃ ε' : ℝ, 0 < ε' ∧
      (((f v₁ : ℝ) + ε' = f u₁ ∧ (f u₁ : ℝ) < f u₂ ∧ (f u₂ : ℝ) = f v₂ - ε') ∨
       ((f v₂ : ℝ) + ε' = f u₂ ∧ (f u₂ : ℝ) < f u₁ ∧ (f u₁ : ℝ) = f v₁ - ε')) := by
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · refine ⟨(-a) * ε, mul_pos (neg_pos.mpr haneg) hε, Or.inr ⟨?_, ?_, ?_⟩⟩
    · calc (f v₂ : ℝ) + (-a) * ε = a * ((v₂ : ℝ) - ε) + b := by rw [haff]; ring
      _ = a * (u₂ : ℝ) + b := by rw [h3]
      _ = f u₂ := (haff _).symm
    · rw [haff, haff]; nlinarith
    · calc (f u₁ : ℝ) = a * ((v₁ : ℝ) + ε) + b := by rw [haff, h1]
      _ = (a * (v₁ : ℝ) + b) - (-a) * ε := by ring
      _ = f v₁ - (-a) * ε := by rw [haff]
  · refine ⟨a * ε, mul_pos hapos hε, Or.inl ⟨?_, ?_, ?_⟩⟩
    · calc (f v₁ : ℝ) + a * ε = a * ((v₁ : ℝ) + ε) + b := by rw [haff]; ring
      _ = a * (u₁ : ℝ) + b := by rw [h1]
      _ = f u₁ := (haff _).symm
    · rw [haff, haff]; nlinarith
    · calc (f u₂ : ℝ) = a * ((v₂ : ℝ) - ε) + b := by rw [haff, h3]
      _ = (a * (v₂ : ℝ) + b) - a * ε := by ring
      _ = f v₂ - a * ε := by rw [haff]

private lemma isGPDPair_comp_affine {I Y : Set ℝ} {f : I → Y}
    (hf : ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b)
    {α : PairingFn} {x y : ℕ → I} (h : IsGPDPair α x y) : IsGPDPair α (f ∘ x) (f ∘ y) := by
  rcases hf with ⟨a, b, ha, haff⟩
  refine ⟨h.1, fun i hi ↦ ?_, fun k hk ↦ congrArg f (h.2.2 k hk)⟩
  rcases h.2.1 i hi with ⟨ε, hε, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact gpd_step_affine ha haff hε h1 h2 h3
  · rcases gpd_step_affine ha haff hε h1 h2 h3 with ⟨ε', hε', h' | h'⟩
    · exact ⟨ε', hε', Or.inr h'⟩
    · exact ⟨ε', hε', Or.inl h'⟩

/-- Pullback along a non-degenerate affine transformation preserves Generalized Pigou-Dalton for
relations. -/
theorem pullbackSWR_isGPD {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {f : I → Y}
    (hf : ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b) (hGPD : IsGPD R) :
    IsGPD (pullbackSWR R f) :=
  fun x y ⟨α, hpair⟩ ↦ hGPD (f ∘ x) (f ∘ y) ⟨α, isGPDPair_comp_affine hf hpair⟩

/-- Pullback along a non-degenerate affine transformation preserves Generalized Pigou-Dalton for
social welfare functions. -/
theorem pullbackSWF_isGPDSWF {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} {f : I → Y}
    (hf : ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b) (hGPD : IsGPDSWF W) :
    IsGPDSWF (pullbackSWF W f) :=
  pullbackSWR_isGPD hf hGPD

/-- Pullback along a non-degenerate affine transformation preserves Infinite Pigou-Dalton for
relations. -/
theorem pullbackSWR_isIPD {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {f : I → Y}
    (hf : ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b) (hIPD : IsIPD R) :
    IsIPD (pullbackSWR R f) :=
  fun x y ⟨α, hinf, hpair⟩ ↦ hIPD (f ∘ x) (f ∘ y) ⟨α, hinf, isGPDPair_comp_affine hf hpair⟩

/-- Pullback along a non-degenerate affine transformation preserves Infinite Pigou-Dalton for
social welfare functions. -/
theorem pullbackSWF_isIPDSWF {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} {f : I → Y}
    (hf : ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b) (hIPD : IsIPDSWF W) :
    IsIPDSWF (pullbackSWF W f) :=
  pullbackSWR_isIPD hf hIPD

/-- Pullback along a non-degenerate affine transformation preserves Weak Pigou-Dalton for
relations. -/
theorem pullbackSWR_isWPD {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {f : I → Y}
    (hf : ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b) (hWPD : IsWPD R) :
    IsWPD (pullbackSWR R f) :=
  fun x y ⟨α, huniv, hpair⟩ ↦ hWPD (f ∘ x) (f ∘ y) ⟨α, huniv, isGPDPair_comp_affine hf hpair⟩

/-- Pullback along a non-degenerate affine transformation preserves Weak Pigou-Dalton for
social welfare functions. -/
theorem pullbackSWF_isWPDSWF {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} {f : I → Y}
    (hf : ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : I, (f x : ℝ) = a * (x : ℝ) + b) (hWPD : IsWPDSWF W) :
    IsWPDSWF (pullbackSWF W f) :=
  pullbackSWR_isWPD hf hWPD

/-- Pullback along a strictly monotone map preserves Monotonicity for relations. -/
theorem pullbackSWR_isMono_of_strictMono {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {f : I → Y}
    (hf : StrictMono f) (hMono : IsMono R) : IsMono (pullbackSWR R f) :=
  fun x y hyx ↦ hMono (f ∘ x) (f ∘ y) fun n ↦
    Subtype.coe_le_coe.mpr (hf.monotone (Subtype.coe_le_coe.mp (hyx n)))

/-- Pullback along a strictly monotone map preserves Monotonicity for social welfare functions. -/
theorem pullbackSWF_isMonoSWF_of_strictMono {I Y : Set ℝ} {W : (ℕ → Y) → ℝ} {f : I → Y}
    (hf : StrictMono f) (hMono : IsMonoSWF W) : IsMonoSWF (pullbackSWF W f) :=
  pullbackSWR_isMono_of_strictMono hf hMono

/-- **Lemma 1 (`\label{L1}`)**: Given an SWR `R` (`IsPreorder`) and an SWF `W` on `ℕ → Y` each
satisfying GE and AN, and a strictly monotone or strictly antitone map `f : I → Y`, the pullback
relation and pullback SWF on `ℕ → I` satisfy `IsPreorder`, `IsGE`, `IsAN`, `IsGESWF`, and
`IsANSWF`. -/
theorem lemma1_invariance {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {W : (ℕ → Y) → ℝ}
    (hSWR : IsPreorder (ℕ → Y) R) (hGE : IsGE R) (hAN : IsAN R)
    (hWGE : IsGESWF W) (hWAN : IsANSWF W)
    {f : I → Y} (hf : StrictMono f ∨ StrictAnti f) :
    ∃ (RJ : (ℕ → I) → (ℕ → I) → Prop) (V : (ℕ → I) → ℝ),
      IsPreorder (ℕ → I) RJ ∧ IsGE RJ ∧ IsAN RJ ∧ IsGESWF V ∧ IsANSWF V :=
  ⟨pullbackSWR R f, pullbackSWF W f, pullbackSWR_isPreorder f hSWR,
    pullbackSWR_isGE hf hGE, pullbackSWR_isAN f hAN,
    pullbackSWF_isGESWF hf hWGE, pullbackSWF_isANSWF f hWAN⟩

/-- **Lemma 1 (Monotone specialization, `\label{L1}`)**: When `f : I → Y` is strictly increasing,
the pullback SWR and pullback SWF also preserve Monotonicity (`IsMono` and `IsMonoSWF`). -/
theorem lemma1_invariance_mono {I Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop} {W : (ℕ → Y) → ℝ}
    (hSWR : IsPreorder (ℕ → Y) R) (hGE : IsGE R) (hAN : IsAN R) (hM : IsMono R)
    (hWGE : IsGESWF W) (hWAN : IsANSWF W) (hWM : IsMonoSWF W)
    {f : I → Y} (hf : StrictMono f) :
    ∃ (RJ : (ℕ → I) → (ℕ → I) → Prop) (V : (ℕ → I) → ℝ),
      IsPreorder (ℕ → I) RJ ∧ IsGE RJ ∧ IsAN RJ ∧ IsMono RJ ∧
        IsGESWF V ∧ IsANSWF V ∧ IsMonoSWF V :=
  ⟨pullbackSWR R f, pullbackSWF W f, pullbackSWR_isPreorder f hSWR,
    pullbackSWR_isGE (Or.inl hf) hGE, pullbackSWR_isAN f hAN,
    pullbackSWR_isMono_of_strictMono hf hM, pullbackSWF_isGESWF (Or.inl hf) hWGE,
    pullbackSWF_isANSWF f hWAN, pullbackSWF_isMonoSWF_of_strictMono hf hWM⟩

end Lemma1

section GeneralFiniteExistence

/-- Existence of a social welfare function satisfying Generalized Equity and Monotonicity on
`ℕ → Y` for any finite utility domain `Y ⊆ ℝ` with `Y.ncard ≤ 5`. -/
theorem exists_swf_ge_mono_of_card_le_five {Y : Set ℝ} (hfin : Y.Finite) (hcard : Y.ncard ≤ 5) :
    ∃ W : (ℕ → Y) → ℝ, IsGESWF W ∧ IsMonoSWF W := by
  let Y₅ : Set ℝ := {0, 1, 2, 3, 4}
  let F : Finset ℝ := hfin.toFinset
  have hFcard : F.card ≤ 5 := by rw [← Set.ncard_eq_toFinset_card Y hfin]; exact hcard
  let e : ↥F ≃o Fin F.card := (F.orderIsoOfFin rfl).symm
  let f : Y → Y₅ := fun y ↦
    ⟨((e ⟨y.1, hfin.mem_toFinset.mpr y.2⟩ : Fin F.card) : ℝ), by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (e ⟨y.1, hfin.mem_toFinset.mpr y.2⟩ : ℕ) = m ∧ m < 5 :=
        ⟨_, rfl, Nat.lt_of_lt_of_le (e ⟨y.1, hfin.mem_toFinset.mpr y.2⟩).isLt hFcard⟩
      rw [hm.1]
      rcases m with _ | _ | _ | _ | _ | m <;> first | (simp [Y₅]; done) | (exfalso; omega)⟩
  have hf : StrictMono f := by
    intro y₁ y₂ hy
    change ((e ⟨y₁.1, hfin.mem_toFinset.mpr y₁.2⟩ : Fin F.card) : ℝ) <
      ((e ⟨y₂.1, hfin.mem_toFinset.mpr y₂.2⟩ : Fin F.card) : ℝ)
    rw [Nat.cast_lt]
    exact Fin.lt_def.mp (e.strictMono hy)
  let W₅ : (ℕ → Y₅) → ℝ := prop1SWF 0 1
  exact ⟨pullbackSWF W₅ f,
    pullbackSWF_isGESWF (Or.inl hf)
      (prop1SWF_isGESWF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
    pullbackSWF_isMonoSWF_of_strictMono hf
      (prop1SWF_isMonoSWF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩

/-- Existence of a social welfare function satisfying Generalized Equity on `ℕ → Y` for any finite
utility domain `Y ⊆ ℝ` with `Y.ncard ≤ 7`. -/
theorem exists_swf_ge_of_card_le_seven {Y : Set ℝ} (hfin : Y.Finite) (hcard : Y.ncard ≤ 7) :
    ∃ W : (ℕ → Y) → ℝ, IsGESWF W := by
  let Y₇ : Set ℝ := {0, 1, 2, 3, 4, 5, 6}
  let F : Finset ℝ := hfin.toFinset
  have hFcard : F.card ≤ 7 := by rw [← Set.ncard_eq_toFinset_card Y hfin]; exact hcard
  let e : ↥F ≃o Fin F.card := (F.orderIsoOfFin rfl).symm
  let f : Y → Y₇ := fun y ↦
    ⟨((e ⟨y.1, hfin.mem_toFinset.mpr y.2⟩ : Fin F.card) : ℝ), by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (e ⟨y.1, hfin.mem_toFinset.mpr y.2⟩ : ℕ) = m ∧ m < 7 :=
        ⟨_, rfl, Nat.lt_of_lt_of_le (e ⟨y.1, hfin.mem_toFinset.mpr y.2⟩).isLt hFcard⟩
      rw [hm.1]
      rcases m with _ | _ | _ | _ | _ | _ | _ | m <;> first | (simp [Y₇]; done) | (exfalso; omega)⟩
  have hf : StrictMono f := by
    intro y₁ y₂ hy
    change ((e ⟨y₁.1, hfin.mem_toFinset.mpr y₁.2⟩ : Fin F.card) : ℝ) <
      ((e ⟨y₂.1, hfin.mem_toFinset.mpr y₂.2⟩ : Fin F.card) : ℝ)
    rw [Nat.cast_lt]
    exact Fin.lt_def.mp (e.strictMono hy)
  let W₇ : (ℕ → Y₇) → ℝ := prop2SWF 0 1 5 6
  exact ⟨pullbackSWF W₇ f,
    pullbackSWF_isGESWF (Or.inl hf)
      (prop2SWF_isGESWF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))⟩

end GeneralFiniteExistence

end Papers.arxiv_2012_06481
