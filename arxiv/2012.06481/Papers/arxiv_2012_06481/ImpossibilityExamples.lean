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

public import Papers.arxiv_2012_06481.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impossibility Examples and Order-Type Obstructions for Equitable Preferences

Formalization of Examples 1 and 2, the Footnote 2 order-type witnesses, Remark 1, and the general
order-theoretic impossibility theorems for generalized equity, generalized Pigou-Dalton, and weak
equity from Ram S. Dubey and Giorgio Laguzzi, *"Equitable preference relations on infinite utility
streams"* (`arXiv:2012.06481v1`).

## Main declarations

- `Papers.«arxiv-2012.06481».unguarded_ge_impossible`, `unguarded_gpd_impossible`: refutation of
  the unguarded Generalized Equity and Generalized Pigou-Dalton axioms when empty pairing domains
  (`PairingFn.empty`) are permitted.
- `Papers.«arxiv-2012.06481».intDomain`, `Papers.«arxiv-2012.06481».negIntDomain`: the integer and
  negative-integer utility domains.
- `Papers.«arxiv-2012.06481».ex1StreamX`, `Papers.«arxiv-2012.06481».ex1StreamY`,
  `Papers.«arxiv-2012.06481».ex1Alpha`, `Papers.«arxiv-2012.06481».ex1Beta`,
  `ex1_alpha_gpd`, `ex1_beta_gpd`: the alternating streams and total pairing functions on `ℤ`
  witnessing `ex1StreamX ≺ ex1StreamY` and `ex1StreamY ≺ ex1StreamX`.
- `no_swr_wpd_int`, `no_swr_ge_int`, `no_swr_we_int`, `no_swr_we_of_orderEmbedding_int`,
  `no_swr_we_of_int_suborder`, `no_swf_we_of_int_suborder`, and
  `exists_swr_wpd_of_orderEmbedding_int`: impossibility of equitable SWRs/SWFs when the utility
  domain embeds `ℤ` (for WE/GE universally, and for WPD on `ℤ`, while showing `IsWPD` does not
  transfer across arbitrary `ℤ`-order-embeddings).
- `footnote2SetY`, `footnote2SetY_not_orderIso_int`, `footnote2SetYPos`,
  `footnote2SetYPos_orderIso_int`, `footnote2SetBoldY`, `footnote2SetBoldY_min_max`,
  `footnote2SetBoldY_not_orderIso_int`, `footnote2SetBoldYExact`,
  `footnote2SetBoldYExact_min_max`, `footnote2SetBoldYExact_not_orderIso_int`: order-type witnesses
  comparing 0-based and 1-based rational sequences isomorphic to `ℤ` against bounded sequences with
  extrema.
- `ex2StreamX`, `ex2StreamY`, `ex2StreamY'`, `ex2_y_le_y'`, `ex2_alpha_gpd`, `ex2_beta_gpd`,
  `no_swr_wpd_mono_negInt`, `no_swr_ge_mono_negInt`, `no_swr_we_mono_of_strictAnti`,
  `no_swr_we_mono_of_not_wellOrdered`, `no_swf_we_mono_of_not_wellOrdered`: impossibility of
  monotone equitable SWRs/SWFs on non-well-ordered utility domains.
- `exists_swf_an_mono`: existence of an anonymous, monotone SWF on any utility domain `Y ⊆ ℝ`.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 1.2, Footnote 2 (lines 350–352): order-type witnesses `Y` and `\textbf{Y}`.
  - Section 2.2.5, Remark 1 (`\label{R1}`, lines 499–508): compatibility of AN and M.
  - Section 3, Definitions (lines 528–534): unguarded empty-domain pairing subtlety for GE/GPD.
  - Section 3.1, Example 1 (`\label{Ex1}`, lines 577–606): impossibility on `ℤ^ℕ`.
  - Section 3.1, Example 2 (`\label{Ex2}`, lines 614–652): impossibility of GE/WE + M on `(ℕ⁻)^ℕ`.
  - Section 4.3 (lines 886–925): general obstructions for non-well-ordered domains and
    `ℤ`-suborders.

## Formalization notes

1. In Section 3 (`arXiv:2012.06481v1`, lines 528–534), Generalized Equity (GE) and Generalized
   Pigou-Dalton (GPD) quantify over all `α ∈ Π` without explicitly requiring `dom(α) ≠ ∅`. Since
   `PairingFn.empty` (`dom(α) = ∅`) vacuously satisfies the transfer condition on `dom(α)` and
   `x_k = y_k` off `dom(α)` for `x = y`, unguarded GE and GPD force `x ≺ x` on every nonempty
   utility domain (`unguarded_ge_impossible`, `unguarded_gpd_impossible`). Requiring
   `α.Dom.Nonempty` repairs both axioms.
2. In Footnote 2 (`arXiv:2012.06481v1`, lines 350–352), under 0-based `ℕ`, `n = 0` yields
   `0 / (0 + 1) = 0` as a least element in `footnote2SetY`, whereas 1-based indexing (`n + 1`,
   formalized as `footnote2SetYPos`) yields an order isomorphism with `ℤ`. Similarly,
   `footnote2SetBoldYExact` formalizes `{1 / 2 - 1 / (n + 2), 1 / 2 + 1 / (n + 2) : n ∈ ℕ}` (the
   1-based `{1 / 2 ± 1 / (n + 1) : n ≥ 1}`), which attains minimum `0` and maximum `1`.
3. `IsGPDPair` requires equal additive transfers `(y i : ℝ) + ε = x i` and
   `(x (α i) : ℝ) = y (α i) - ε`, so `IsWPD` is not invariant under arbitrary order embeddings
   `e : ℤ ↪o Y` (witnessed by `Y = {2^k : k ∈ ℤ}` in `exists_swr_wpd_of_orderEmbedding_int`),
   whereas `IsWE` transfers across every `ℤ`-order-embedding (`no_swr_we_of_orderEmbedding_int`).
-/

@[expose] public section

namespace Papers.arxiv_2012_06481

section UnguardedPairingErratum

/-- Without requiring `α.Dom.Nonempty`, `PairingFn.empty` vacuously satisfies the GE pairing
condition for `x = y`, so no binary relation on `ℕ → Y` (for nonempty `Y`) satisfies unguarded
Generalized Equity. -/
theorem unguarded_ge_impossible {Y : Set ℝ} (hY : Y.Nonempty)
    (R : (ℕ → Y) → (ℕ → Y) → Prop)
    (hGE : ∀ x y : ℕ → Y,
      (∃ α : PairingFn,
        (∀ i (hi : i ∈ α.Dom),
          ((y i : ℝ) < x i ∧ (x i : ℝ) < x (α.apply i hi) ∧
            (x (α.apply i hi) : ℝ) < y (α.apply i hi)) ∨
          ((y (α.apply i hi) : ℝ) < x (α.apply i hi) ∧ (x (α.apply i hi) : ℝ) < x i ∧
            (x i : ℝ) < y i)) ∧
        (∀ k : ℕ, k ∉ α.Dom → x k = y k)) →
      Order.StrictPart R x y) :
    False := by
  obtain ⟨y₀, hy₀⟩ := hY
  let x : ℕ → Y := fun _ ↦ ⟨y₀, hy₀⟩
  have hstrict := hGE x x ⟨Order.PairingFn.empty,
    fun _ hi ↦ (by simp at hi : False).elim, fun _ _ ↦ rfl⟩
  exact hstrict.2 hstrict.1

/-- Without requiring `α.Dom.Nonempty`, `PairingFn.empty` vacuously satisfies the GPD pairing
condition for `x = y`, so no binary relation on `ℕ → Y` (for nonempty `Y`) satisfies unguarded
Generalized Pigou-Dalton. -/
theorem unguarded_gpd_impossible {Y : Set ℝ} (hY : Y.Nonempty)
    (R : (ℕ → Y) → (ℕ → Y) → Prop)
    (hGPD : ∀ x y : ℕ → Y,
      (∃ α : PairingFn,
        (∀ i (hi : i ∈ α.Dom), ∃ ε : ℝ, 0 < ε ∧
          (((y i : ℝ) + ε = x i ∧ (x i : ℝ) < x (α.apply i hi) ∧
              (x (α.apply i hi) : ℝ) = y (α.apply i hi) - ε) ∨
           ((y (α.apply i hi) : ℝ) + ε = x (α.apply i hi) ∧ (x (α.apply i hi) : ℝ) < x i ∧
              (x i : ℝ) = y i - ε))) ∧
        (∀ k : ℕ, k ∉ α.Dom → x k = y k)) →
      Order.StrictPart R x y) :
    False := by
  obtain ⟨y₀, hy₀⟩ := hY
  let x : ℕ → Y := fun _ ↦ ⟨y₀, hy₀⟩
  have hstrict := hGPD x x ⟨Order.PairingFn.empty,
    fun _ hi ↦ (by simp at hi : False).elim, fun _ _ ↦ rfl⟩
  exact hstrict.2 hstrict.1

end UnguardedPairingErratum

section PullbackHelpers

private lemma isGEPair_comp {Y₁ Y₂ : Set ℝ} (φ : Y₁ → Y₂)
    (hφ : ∀ a b : Y₁, (a : ℝ) < b → (φ a : ℝ) < φ b)
    {α : PairingFn} {x y : ℕ → Y₁} (h : IsGEPair α x y) :
    IsGEPair α (fun n ↦ φ (x n)) (fun n ↦ φ (y n)) := by
  refine ⟨h.1, fun i hi ↦ ?_, fun k hk ↦ congrArg φ (h.2.2 k hk)⟩
  rcases h.2.1 i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hφ _ _ h1, hφ _ _ h2, hφ _ _ h3⟩
  · exact Or.inr ⟨hφ _ _ h1, hφ _ _ h2, hφ _ _ h3⟩

private lemma isPreorder_pullback {Y₁ Y₂ : Set ℝ} (φ : Y₁ → Y₂)
    {R : (ℕ → Y₂) → (ℕ → Y₂) → Prop} (hSWR : IsPreorder (ℕ → Y₂) R) :
    IsPreorder (ℕ → Y₁) (fun x y : ℕ → Y₁ ↦ R (fun n ↦ φ (x n)) (fun n ↦ φ (y n))) :=
  @IsPreorder.mk _ _ ⟨fun x ↦ hSWR.refl (fun n ↦ φ (x n))⟩
    ⟨fun _ _ _ h1 h2 ↦ hSWR.trans _ _ _ h1 h2⟩

private lemma isWE_pullback {Y₁ Y₂ : Set ℝ} (φ : Y₁ → Y₂)
    (hφ : ∀ a b : Y₁, (a : ℝ) < b → (φ a : ℝ) < φ b)
    {R : (ℕ → Y₂) → (ℕ → Y₂) → Prop} (hWE : IsWE R) :
    IsWE (fun x y : ℕ → Y₁ ↦ R (fun n ↦ φ (x n)) (fun n ↦ φ (y n))) := by
  rintro x y ⟨α, huniv, hpair⟩
  exact hWE (fun n ↦ φ (x n)) (fun n ↦ φ (y n)) ⟨α, huniv, isGEPair_comp φ hφ hpair⟩

private lemma isMono_pullback {Y₁ Y₂ : Set ℝ} (φ : Y₁ → Y₂)
    (hφ : ∀ a b : Y₁, (a : ℝ) ≤ b → (φ a : ℝ) ≤ φ b)
    {R : (ℕ → Y₂) → (ℕ → Y₂) → Prop} (hMono : IsMono R) :
    IsMono (fun x y : ℕ → Y₁ ↦ R (fun n ↦ φ (x n)) (fun n ↦ φ (y n))) :=
  fun _ _ hxy ↦ hMono _ _ fun n ↦ hφ _ _ (hxy n)

end PullbackHelpers

section ExampleOne

/-- The integer utility domain `ℤ` embedded as a subset of `ℝ`. -/
def intDomain : Set ℝ :=
  Set.range ((↑) : ℤ → ℝ)

/-- The negative-integer utility domain `ℕ⁻ = {-1, -2, -3, ...}` embedded in `ℝ`. -/
def negIntDomain : Set ℝ :=
  {z : ℝ | ∃ n : ℕ, z = -((n + 1 : ℕ) : ℝ)}

/-- First alternating integer stream `x` of period-4 block `(4k+1, 4k+4, -(4k+1), -(4k+4))`. -/
def ex1StreamX (n : ℕ) : intDomain :=
  let k : ℤ := ↑(n / 4)
  let v : ℤ :=
    match n % 4 with
    | 0 => 4 * k + 1
    | 1 => 4 * k + 4
    | 2 => -(4 * k + 1)
    | _ => -(4 * k + 4)
  by exact ⟨(v : ℝ), v, rfl⟩

/-- Second alternating integer stream `y` of period-4 block `(4k+2, 4k+3, -(4k+2), -(4k+3))`. -/
def ex1StreamY (n : ℕ) : intDomain :=
  let k : ℤ := ↑(n / 4)
  let v : ℤ :=
    match n % 4 with
    | 0 => 4 * k + 2
    | 1 => 4 * k + 3
    | 2 => -(4 * k + 2)
    | _ => -(4 * k + 3)
  by exact ⟨(v : ℝ), v, rfl⟩

private lemma ex1StreamX_mod0 {n : ℕ} (h : n % 4 = 0) :
    (ex1StreamX n : ℝ) = (n : ℝ) + 1 := by
  have hZ : (4 * (↑(n / 4) : ℤ) + 1 : ℤ) = ↑n + 1 := by omega
  dsimp only [ex1StreamX]
  rw [h, hZ]
  push_cast
  ring

private lemma ex1StreamX_mod1 {n : ℕ} (h : n % 4 = 1) :
    (ex1StreamX n : ℝ) = (n : ℝ) + 3 := by
  have hZ : (4 * (↑(n / 4) : ℤ) + 4 : ℤ) = ↑n + 3 := by omega
  dsimp only [ex1StreamX]
  rw [h, hZ]
  push_cast
  ring

private lemma ex1StreamX_mod2 {n : ℕ} (h : n % 4 = 2) :
    (ex1StreamX n : ℝ) = 1 - (n : ℝ) := by
  have hZ : -(4 * (↑(n / 4) : ℤ) + 1 : ℤ) = 1 - ↑n := by omega
  dsimp only [ex1StreamX]
  rw [h, hZ]
  push_cast
  ring

private lemma ex1StreamX_mod3 {n : ℕ} (h : n % 4 = 3) :
    (ex1StreamX n : ℝ) = -1 - (n : ℝ) := by
  have hZ : -(4 * (↑(n / 4) : ℤ) + 4 : ℤ) = -1 - ↑n := by omega
  dsimp only [ex1StreamX]
  rw [h, hZ]
  push_cast
  ring

private lemma ex1StreamY_mod0 {n : ℕ} (h : n % 4 = 0) :
    (ex1StreamY n : ℝ) = (n : ℝ) + 2 := by
  have hZ : (4 * (↑(n / 4) : ℤ) + 2 : ℤ) = ↑n + 2 := by omega
  dsimp only [ex1StreamY]
  rw [h, hZ]
  push_cast
  ring

private lemma ex1StreamY_mod1 {n : ℕ} (h : n % 4 = 1) :
    (ex1StreamY n : ℝ) = (n : ℝ) + 2 := by
  have hZ : (4 * (↑(n / 4) : ℤ) + 3 : ℤ) = ↑n + 2 := by omega
  dsimp only [ex1StreamY]
  rw [h, hZ]
  push_cast
  ring

private lemma ex1StreamY_mod2 {n : ℕ} (h : n % 4 = 2) :
    (ex1StreamY n : ℝ) = -(n : ℝ) := by
  have hZ : -(4 * (↑(n / 4) : ℤ) + 2 : ℤ) = -↑n := by omega
  dsimp only [ex1StreamY]
  rw [h, hZ]
  push_cast
  ring

private lemma ex1StreamY_mod3 {n : ℕ} (h : n % 4 = 3) :
    (ex1StreamY n : ℝ) = -(n : ℝ) := by
  have hZ : -(4 * (↑(n / 4) : ℤ) + 3 : ℤ) = -↑n := by omega
  dsimp only [ex1StreamY]
  rw [h, hZ]
  push_cast
  ring

/-- Total pairing function swapping `2m ↔ 2m + 1` on `ℕ`. -/
def ex1Alpha : PairingFn :=
  Order.PairingFn.ofInvolution Set.univ
    (fun n ↦ if n % 2 = 0 then n + 1 else n - 1)
    (fun _ _ ↦ Set.mem_univ _)
    (fun n _ ↦ by split_ifs <;> omega)

@[simp]
theorem ex1Alpha_dom : ex1Alpha.Dom = Set.univ :=
  rfl

@[simp]
theorem ex1Alpha_apply (n : ℕ) (hn : n ∈ ex1Alpha.Dom) :
    ex1Alpha.apply n hn = if n % 2 = 0 then n + 1 else n - 1 :=
  rfl

/-- Total pairing function fixing `{0, 2}` as a 2-cycle and shifting odd `n ↦ n + 3` and even
`n ≥ 4 ↦ n - 3`. -/
def ex1Beta : PairingFn :=
  Order.PairingFn.ofInvolution Set.univ
    (fun n ↦ if n = 0 then 2 else if n = 2 then 0 else if n % 2 = 1 then n + 3 else n - 3)
    (fun _ _ ↦ Set.mem_univ _)
    (fun n _ ↦ by
      by_cases h0 : n = 0
      · subst h0; rfl
      · by_cases h2 : n = 2
        · subst h2; rfl
        · by_cases hodd : n % 2 = 1
          · have hne2 : n + 3 ≠ 2 := by omega
            have heven : (n + 3) % 2 ≠ 1 := by omega
            simp [h0, h2, hodd, hne2, heven]
          · have hne0 : n - 3 ≠ 0 := by omega
            have hne2 : n - 3 ≠ 2 := by omega
            have hodd' : (n - 3) % 2 = 1 := by omega
            simp [h0, h2, hodd, hne0, hne2, hodd']
            omega)

@[simp]
theorem ex1Beta_dom : ex1Beta.Dom = Set.univ :=
  rfl

@[simp]
theorem ex1Beta_apply (n : ℕ) (hn : n ∈ ex1Beta.Dom) :
    ex1Beta.apply n hn =
      if n = 0 then 2 else if n = 2 then 0 else if n % 2 = 1 then n + 3 else n - 3 :=
  rfl

/-- Under `ex1Alpha`, `ex1StreamY` is a GPD improvement over `ex1StreamX` with transfer `ε = 1`. -/
theorem ex1_alpha_gpd : IsGPDPair ex1Alpha ex1StreamY ex1StreamX := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun i hi ↦ ⟨1, one_pos, ?_⟩, fun k hk ↦ (hk (Set.mem_univ k)).elim⟩
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have ha : ex1Alpha.apply i hi = i + 1 := by simp [show i % 2 = 0 by omega]
    have ha_mod : (i + 1) % 4 = 1 := by omega
    rw [ha, ex1StreamX_mod0 h, ex1StreamY_mod0 h, ex1StreamY_mod1 ha_mod, ex1StreamX_mod1 ha_mod]
    push_cast
    exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · have ha : ex1Alpha.apply i hi = i - 1 := by simp [show i % 2 ≠ 0 by omega]
    have ha_mod : (i - 1) % 4 = 0 := by omega
    have hi1 : 1 ≤ i := by omega
    rw [ha, ex1StreamX_mod1 h, ex1StreamY_mod1 h, ex1StreamY_mod0 ha_mod, ex1StreamX_mod0 ha_mod,
      Nat.cast_sub hi1]
    push_cast
    exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · have ha : ex1Alpha.apply i hi = i + 1 := by simp [show i % 2 = 0 by omega]
    have ha_mod : (i + 1) % 4 = 3 := by omega
    rw [ha, ex1StreamX_mod2 h, ex1StreamY_mod2 h, ex1StreamY_mod3 ha_mod, ex1StreamX_mod3 ha_mod]
    push_cast
    exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · have ha : ex1Alpha.apply i hi = i - 1 := by simp [show i % 2 ≠ 0 by omega]
    have ha_mod : (i - 1) % 4 = 2 := by omega
    have hi1 : 1 ≤ i := by omega
    rw [ha, ex1StreamX_mod3 h, ex1StreamY_mod3 h, ex1StreamY_mod2 ha_mod, ex1StreamX_mod2 ha_mod,
      Nat.cast_sub hi1]
    push_cast
    exact Or.inl ⟨by linarith, by linarith, by linarith⟩

/-- Under `ex1Beta`, `ex1StreamX` is a GPD improvement over `ex1StreamY` with transfer `ε = 1`. -/
theorem ex1_beta_gpd : IsGPDPair ex1Beta ex1StreamX ex1StreamY := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun i hi ↦ ⟨1, one_pos, ?_⟩, fun k hk ↦ (hk (Set.mem_univ k)).elim⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hb : ex1Beta.apply 0 hi = 2 := by simp
    rw [hb, ex1StreamY_mod0 (by omega), ex1StreamX_mod0 (by omega),
      ex1StreamX_mod2 (by omega), ex1StreamY_mod2 (by omega)]
    norm_num
  · by_cases hi2 : i = 2
    · subst hi2
      have hb : ex1Beta.apply 2 hi = 0 := by simp
      rw [hb, ex1StreamY_mod2 (by omega), ex1StreamX_mod2 (by omega),
        ex1StreamX_mod0 (by omega), ex1StreamY_mod0 (by omega)]
      norm_num
    · have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have hb : ex1Beta.apply i hi = i - 3 := by simp [hi0, hi2, show i % 2 ≠ 1 by omega]
        have hb_mod : (i - 3) % 4 = 1 := by omega
        have hi3 : 3 ≤ i := by omega
        rw [hb, ex1StreamY_mod0 h, ex1StreamX_mod0 h, ex1StreamX_mod1 hb_mod,
          ex1StreamY_mod1 hb_mod, Nat.cast_sub hi3]
        push_cast
        exact Or.inr ⟨by linarith, by linarith, by linarith⟩
      · have hb : ex1Beta.apply i hi = i + 3 := by simp [hi0, hi2, show i % 2 = 1 by omega]
        have hb_mod : (i + 3) % 4 = 0 := by omega
        rw [hb, ex1StreamY_mod1 h, ex1StreamX_mod1 h, ex1StreamX_mod0 hb_mod,
          ex1StreamY_mod0 hb_mod]
        push_cast
        exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      · have hb : ex1Beta.apply i hi = i - 3 := by simp [hi0, hi2, show i % 2 ≠ 1 by omega]
        have hb_mod : (i - 3) % 4 = 3 := by omega
        have hi3 : 3 ≤ i := by omega
        rw [hb, ex1StreamY_mod2 h, ex1StreamX_mod2 h, ex1StreamX_mod3 hb_mod,
          ex1StreamY_mod3 hb_mod, Nat.cast_sub hi3]
        push_cast
        exact Or.inl ⟨by linarith, by linarith, by linarith⟩
      · have hb : ex1Beta.apply i hi = i + 3 := by simp [hi0, hi2, show i % 2 = 1 by omega]
        have hb_mod : (i + 3) % 4 = 2 := by omega
        rw [hb, ex1StreamY_mod3 h, ex1StreamX_mod3 h, ex1StreamX_mod2 hb_mod,
          ex1StreamY_mod2 hb_mod]
        push_cast
        exact Or.inr ⟨by linarith, by linarith, by linarith⟩

/-- No social welfare relation on `ℕ → intDomain` satisfies Weak Pigou-Dalton. -/
theorem no_swr_wpd_int :
    ∀ R : (ℕ → intDomain) → (ℕ → intDomain) → Prop,
      IsPreorder (ℕ → intDomain) R → IsWPD R → False := by
  intro R hSWR hWPD
  obtain ⟨hYX, _⟩ := hWPD ex1StreamY ex1StreamX ⟨ex1Alpha, ex1Alpha_dom, ex1_alpha_gpd⟩
  obtain ⟨_, hnYX⟩ := hWPD ex1StreamX ex1StreamY ⟨ex1Beta, ex1Beta_dom, ex1_beta_gpd⟩
  exact hnYX (hSWR.trans _ _ _ (hSWR.refl ex1StreamY) hYX)

/-- No social welfare relation on `ℕ → intDomain` satisfies Generalized Equity. -/
theorem no_swr_ge_int :
    ∀ R : (ℕ → intDomain) → (ℕ → intDomain) → Prop,
      IsPreorder (ℕ → intDomain) R → IsGE R → False :=
  fun R hSWR hGE ↦ no_swr_wpd_int R hSWR hGE.isIE.isWE.isWPD

/-- No social welfare relation on `ℕ → intDomain` satisfies Weak Equity. -/
theorem no_swr_we_int :
    ∀ R : (ℕ → intDomain) → (ℕ → intDomain) → Prop,
      IsPreorder (ℕ → intDomain) R → IsWE R → False :=
  fun R hSWR hWE ↦ no_swr_wpd_int R hSWR hWE.isWPD

/-- Any utility domain `Y ⊆ ℝ` admitting an order embedding `ℤ ↪o Y` admits no SWR satisfying
Weak Equity. -/
theorem no_swr_we_of_orderEmbedding_int {Y : Set ℝ} (e : ℤ ↪o Y) :
    ∀ R : (ℕ → Y) → (ℕ → Y) → Prop, IsPreorder (ℕ → Y) R → IsWE R → False := by
  intro R hSWR hWE
  let φ : intDomain → Y := fun z ↦ e z.2.choose
  have hφ_lt : ∀ a b : intDomain, (a : ℝ) < b → (φ a : ℝ) < φ b := by
    intro a b hab
    have ha : (a : ℝ) = (a.2.choose : ℝ) := a.2.choose_spec.symm
    have hb : (b : ℝ) = (b.2.choose : ℝ) := b.2.choose_spec.symm
    have hltZ : a.2.choose < b.2.choose := by exact_mod_cast (ha ▸ hb ▸ hab)
    exact e.strictMono hltZ
  exact no_swr_we_int
    (fun x y : ℕ → intDomain ↦ R (fun n ↦ φ (x n)) (fun n ↦ φ (y n)))
    (isPreorder_pullback φ hSWR)
    (isWE_pullback φ hφ_lt hWE)

private lemma pow2_no_gpd_quad {a b c d : ℤ}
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

/-- Unlike `IsWE`, `IsWPD` does not transfer across arbitrary order embeddings `ℤ ↪o Y`: on
`Y = {2^k : k ∈ ℤ}`, no four elements satisfy `u < w < z < v` with `u + v = w + z`, so equality
is an SWR vacuously satisfying `IsWPD`. -/
theorem exists_swr_wpd_of_orderEmbedding_int :
    ∃ (Y : Set ℝ), Nonempty (ℤ ↪o Y) ∧
      ∃ (R : (ℕ → Y) → (ℕ → Y) → Prop), IsPreorder (ℕ → Y) R ∧ IsWPD R := by
  let Y : Set ℝ := Set.range (fun k : ℤ ↦ (2 : ℝ) ^ k)
  let e : ℤ ↪o Y :=
    { toFun := fun k ↦ ⟨(2 : ℝ) ^ k, k, rfl⟩
      inj' := fun j k hjk ↦
        (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
          (congrArg Subtype.val hjk)
      map_rel_iff' := zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2) }
  let R : (ℕ → Y) → (ℕ → Y) → Prop := fun x y ↦ x = y
  refine ⟨Y, ⟨e⟩, R, @IsPreorder.mk _ _ ⟨fun _ ↦ rfl⟩ ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩, ?_⟩
  rintro x y ⟨α, huniv, hpair⟩
  exfalso
  have h0 : 0 ∈ α.Dom := huniv ▸ Set.mem_univ 0
  obtain ⟨ε, hε, hcase⟩ := hpair.2.1 0 h0
  set j := α.apply 0 h0
  rcases (y 0).2 with ⟨a, ha⟩
  rcases (x 0).2 with ⟨b, hb⟩
  rcases (x j).2 with ⟨c, hc⟩
  rcases (y j).2 with ⟨d, hd⟩
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact pow2_no_gpd_quad (a := a) (b := b) (c := c) (d := d)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact pow2_no_gpd_quad (a := d) (b := c) (c := b) (d := a)
      (by linarith) (by linarith) (by linarith) (by linarith)

/-- Any utility domain `Y ⊆ ℝ` containing a subset `S` order-isomorphic to `ℤ` admits no SWR
satisfying Weak Equity. -/
theorem no_swr_we_of_int_suborder {Y : Set ℝ} (S : Set ℝ) (hSY : S ⊆ Y) (e : ↥S ≃o ℤ) :
    ∀ R : (ℕ → Y) → (ℕ → Y) → Prop, IsPreorder (ℕ → Y) R → IsWE R → False := by
  let emb : ℤ ↪o Y :=
    { toFun := fun k ↦ ⟨(e.symm k : ℝ), hSY (e.symm k).2⟩
      inj' := fun j k hjk ↦
        e.symm.injective (Subtype.ext (congrArg (Subtype.val : Y → ℝ) hjk))
      map_rel_iff' := fun {j k} ↦ e.symm.map_rel_iff }
  exact no_swr_we_of_orderEmbedding_int emb

/-- Any utility domain `Y ⊆ ℝ` containing a subset `S` order-isomorphic to `ℤ` admits no SWF
satisfying Weak Equity. -/
theorem no_swf_we_of_int_suborder {Y : Set ℝ} (S : Set ℝ) (hSY : S ⊆ Y) (e : ↥S ≃o ℤ) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsWESWF W := by
  rintro ⟨W, hW⟩
  exact no_swr_we_of_int_suborder S hSY e (swfRel W) (swfRel_isPreferenceRel W).isPreorder hW

end ExampleOne

section FootnoteTwo

/-- Zero-indexed rational witness `{1 / (n + 2), n / (n + 1) : n ∈ ℕ}`. -/
def footnote2SetY : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = 1 / (n + 2 : ℝ) ∨ x = (n : ℝ) / (n + 1 : ℝ)}

/-- Under 0-based `ℕ`, `n = 0` gives `0 / (0 + 1) = 0` as least element of `footnote2SetY`, so
`↥footnote2SetY` is not order-isomorphic to `ℤ`. -/
theorem footnote2SetY_not_orderIso_int : ¬ Nonempty (↥footnote2SetY ≃o ℤ) := by
  have h0 : (0 : ℝ) ∈ footnote2SetY := ⟨0, Or.inr (by norm_num)⟩
  have hmin : ∀ x ∈ footnote2SetY, (0 : ℝ) ≤ x := by
    rintro x ⟨n, rfl | rfl⟩ <;> positivity
  rw [orderType_sigma_iff_cut ⟨0, h0⟩]
  rintro ⟨hnomin, _⟩
  exact hnomin ⟨0, h0, hmin⟩

/-- One-indexed rational witness `{1 / (n + 3), (n + 1) / (n + 2) : n ∈ ℕ}` (i.e.,
`{1 / (n + 2), n / (n + 1) : n ≥ 1}`). -/
def footnote2SetYPos : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = 1 / (n + 3 : ℝ) ∨ x = (n + 1 : ℝ) / (n + 2 : ℝ)}

/-- `↥footnote2SetYPos` is order-isomorphic to `ℤ` via `-(n + 1) ↦ 1 / (n + 3)` and
`n ↦ (n + 1) / (n + 2)`. -/
theorem footnote2SetYPos_orderIso_int : Nonempty (↥footnote2SetYPos ≃o ℤ) := by
  let toFun : ℤ → ↥footnote2SetYPos
    | Int.ofNat n => ⟨(n + 1 : ℝ) / (n + 2 : ℝ), ⟨n, Or.inr rfl⟩⟩
    | Int.negSucc n => ⟨1 / (n + 3 : ℝ), ⟨n, Or.inl rfl⟩⟩
  have hstrict : StrictMono toFun := by
    intro a b hab
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        have hmn : m < n := Int.ofNat_lt.mp hab
        change (m + 1 : ℝ) / (m + 2 : ℝ) < (n + 1 : ℝ) / (n + 2 : ℝ)
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hlt2 : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
        have hinv : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) := one_div_lt_one_div_of_lt hm2 hlt2
        have hm_eq : (m + 1 : ℝ) / (m + 2 : ℝ) = 1 - 1 / ((m : ℝ) + 2) := by
          field_simp
          ring
        have hn_eq : (n + 1 : ℝ) / (n + 2 : ℝ) = 1 - 1 / ((n : ℝ) + 2) := by
          field_simp
          ring
        linarith
      | negSucc n =>
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hab
        omega
    | negSucc m =>
      cases b with
      | ofNat n =>
        change 1 / (m + 3 : ℝ) < (n + 1 : ℝ) / (n + 2 : ℝ)
        have hm3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        have hle : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) hm3
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hge : (1 / 2 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
          rw [le_div_iff₀ hn2]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        linarith
      | negSucc n =>
        simp only [Int.negSucc_eq] at hab
        have hnm : n < m := by omega
        change 1 / (m + 3 : ℝ) < 1 / (n + 3 : ℝ)
        have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        have hlt3 : (n : ℝ) + 3 < (m : ℝ) + 3 := by exact_mod_cast Nat.add_lt_add_right hnm 3
        exact one_div_lt_one_div_of_lt hn3 hlt3
  have hsurj : Function.Surjective toFun := by
    rintro ⟨x, n, rfl | rfl⟩
    · exact ⟨Int.negSucc n, rfl⟩
    · exact ⟨Int.ofNat n, rfl⟩
  let iso : ℤ ≃o ↥footnote2SetYPos :=
    { toEquiv := Equiv.ofBijective toFun ⟨hstrict.injective, hsurj⟩
      map_rel_iff' := hstrict.le_iff_le }
  exact ⟨iso.symm⟩

/-- Rational witness `{1 / 2 - 1 / (2 * (n + 1)), 1 / 2 + 1 / (2 * (n + 1)) : n ∈ ℕ}`. -/
def footnote2SetBoldY : Set ℝ :=
  {x : ℝ | ∃ n : ℕ,
    x = 1 / 2 - 1 / (2 * (n + 1 : ℝ)) ∨ x = 1 / 2 + 1 / (2 * (n + 1 : ℝ))}

/-- `footnote2SetBoldY` has minimum `0` and maximum `1`. -/
theorem footnote2SetBoldY_min_max :
    (0 : ℝ) ∈ footnote2SetBoldY ∧ (∀ x ∈ footnote2SetBoldY, (0 : ℝ) ≤ x) ∧
      (1 : ℝ) ∈ footnote2SetBoldY ∧ (∀ x ∈ footnote2SetBoldY, x ≤ 1) := by
  have h0 : (0 : ℝ) ∈ footnote2SetBoldY := ⟨0, Or.inl (by norm_num)⟩
  have h1 : (1 : ℝ) ∈ footnote2SetBoldY := ⟨0, Or.inr (by norm_num)⟩
  have hbounds : ∀ x ∈ footnote2SetBoldY, (0 : ℝ) ≤ x ∧ x ≤ 1 := by
    rintro x ⟨n, rfl | rfl⟩
    · have h2 : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hle : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2
      have hpos : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
      exact ⟨by linarith, by linarith⟩
    · have h2 : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hle : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2
      have hpos : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
      exact ⟨by linarith, by linarith⟩
  exact ⟨h0, fun x hx ↦ (hbounds x hx).1, h1, fun x hx ↦ (hbounds x hx).2⟩

/-- `↥footnote2SetBoldY` is not order-isomorphic to `ℤ` because it possesses a minimum (and
maximum) element. -/
theorem footnote2SetBoldY_not_orderIso_int : ¬ Nonempty (↥footnote2SetBoldY ≃o ℤ) := by
  have hne : footnote2SetBoldY.Nonempty := ⟨0, footnote2SetBoldY_min_max.1⟩
  rw [orderType_sigma_iff_cut hne]
  rintro ⟨hnomin, _⟩
  exact hnomin ⟨0, footnote2SetBoldY_min_max.1, footnote2SetBoldY_min_max.2.1⟩

/-- One-indexed Footnote 2 witness `{1 / 2 - 1 / (n + 2), 1 / 2 + 1 / (n + 2) : n ∈ ℕ}`,
corresponding to `{1 / 2 - 1 / (k + 1), 1 / 2 + 1 / (k + 1) : k ≥ 1}`. -/
def footnote2SetBoldYExact : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = 1 / 2 - 1 / (n + 2 : ℝ) ∨ x = 1 / 2 + 1 / (n + 2 : ℝ)}

/-- `footnote2SetBoldYExact` has minimum `0` and maximum `1`. -/
theorem footnote2SetBoldYExact_min_max :
    (0 : ℝ) ∈ footnote2SetBoldYExact ∧ (∀ x ∈ footnote2SetBoldYExact, (0 : ℝ) ≤ x) ∧
      (1 : ℝ) ∈ footnote2SetBoldYExact ∧ (∀ x ∈ footnote2SetBoldYExact, x ≤ 1) := by
  have h0 : (0 : ℝ) ∈ footnote2SetBoldYExact := ⟨0, Or.inl (by norm_num)⟩
  have h1 : (1 : ℝ) ∈ footnote2SetBoldYExact := ⟨0, Or.inr (by norm_num)⟩
  have hbounds : ∀ x ∈ footnote2SetBoldYExact, (0 : ℝ) ≤ x ∧ x ≤ 1 := by
    rintro x ⟨n, rfl | rfl⟩
    · have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    · have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
  exact ⟨h0, fun x hx ↦ (hbounds x hx).1, h1, fun x hx ↦ (hbounds x hx).2⟩

/-- `↥footnote2SetBoldYExact` is not order-isomorphic to `ℤ`. -/
theorem footnote2SetBoldYExact_not_orderIso_int : ¬ Nonempty (↥footnote2SetBoldYExact ≃o ℤ) := by
  have hne : footnote2SetBoldYExact.Nonempty := ⟨0, footnote2SetBoldYExact_min_max.1⟩
  rw [orderType_sigma_iff_cut hne]
  rintro ⟨hnomin, _⟩
  exact hnomin ⟨0, footnote2SetBoldYExact_min_max.1, footnote2SetBoldYExact_min_max.2.1⟩

end FootnoteTwo

section ExampleTwo

/-- First negative-integer stream `x` in `negIntDomain`: `-(2n + 2)` for even `n` and
`-(2n + 3)` for odd `n`. -/
def ex2StreamX (n : ℕ) : negIntDomain :=
  if n % 2 = 0 then
    ⟨-(((2 * n + 1) + 1 : ℕ) : ℝ), ⟨2 * n + 1, rfl⟩⟩
  else
    ⟨-(((2 * n + 2) + 1 : ℕ) : ℝ), ⟨2 * n + 2, rfl⟩⟩

/-- Second negative-integer stream `y` in `negIntDomain`: `-(2n + 3)` for even `n` and
`-(2n + 2)` for odd `n`. -/
def ex2StreamY (n : ℕ) : negIntDomain :=
  if n % 2 = 0 then
    ⟨-(((2 * n + 2) + 1 : ℕ) : ℝ), ⟨2 * n + 2, rfl⟩⟩
  else
    ⟨-(((2 * n + 1) + 1 : ℕ) : ℝ), ⟨2 * n + 1, rfl⟩⟩

/-- Modified negative-integer stream `y'` agreeing with `ex2StreamY` for `n ≥ 1` and equal to
`-1` at `n = 0`. -/
def ex2StreamY' (n : ℕ) : negIntDomain :=
  if n = 0 then
    ⟨-((0 + 1 : ℕ) : ℝ), ⟨0, rfl⟩⟩
  else
    ex2StreamY n

private lemma ex2StreamX_even {n : ℕ} (h : n % 2 = 0) :
    (ex2StreamX n : ℝ) = -(2 * (n : ℝ) + 2) := by
  simp only [ex2StreamX, h, ↓reduceIte]
  push_cast
  ring

private lemma ex2StreamX_odd {n : ℕ} (h : n % 2 ≠ 0) :
    (ex2StreamX n : ℝ) = -(2 * (n : ℝ) + 3) := by
  simp only [ex2StreamX, h, ↓reduceIte]
  push_cast
  ring

private lemma ex2StreamY_even {n : ℕ} (h : n % 2 = 0) :
    (ex2StreamY n : ℝ) = -(2 * (n : ℝ) + 3) := by
  simp only [ex2StreamY, h, ↓reduceIte]
  push_cast
  ring

private lemma ex2StreamY_odd {n : ℕ} (h : n % 2 ≠ 0) :
    (ex2StreamY n : ℝ) = -(2 * (n : ℝ) + 2) := by
  simp only [ex2StreamY, h, ↓reduceIte]
  push_cast
  ring

private lemma ex2StreamY'_zero : (ex2StreamY' 0 : ℝ) = -1 := by
  simp [ex2StreamY']

private lemma ex2StreamY'_ne_zero {n : ℕ} (h : n ≠ 0) :
    (ex2StreamY' n : ℝ) = (ex2StreamY n : ℝ) := by
  simp [ex2StreamY', h]

/-- `ex2StreamY'` dominates `ex2StreamY` coordinatewise. -/
theorem ex2_y_le_y' : ∀ n, (ex2StreamY n : ℝ) ≤ ex2StreamY' n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    rw [ex2StreamY_even (by omega), ex2StreamY'_zero]
    norm_num
  · rw [ex2StreamY'_ne_zero hn0]

/-- Under `ex1Alpha`, `ex2StreamY` is a GPD improvement over `ex2StreamX` with transfer `ε = 1`. -/
theorem ex2_alpha_gpd : IsGPDPair ex1Alpha ex2StreamY ex2StreamX := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun i hi ↦ ⟨1, one_pos, ?_⟩, fun k hk ↦ (hk (Set.mem_univ k)).elim⟩
  by_cases hie : i % 2 = 0
  · have ha : ex1Alpha.apply i hi = i + 1 := by simp [hie]
    have ha_odd : (i + 1) % 2 ≠ 0 := by omega
    rw [ha, ex2StreamX_even hie, ex2StreamY_even hie, ex2StreamY_odd ha_odd, ex2StreamX_odd ha_odd]
    push_cast
    exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · have ha : ex1Alpha.apply i hi = i - 1 := by simp [hie]
    have ha_even : (i - 1) % 2 = 0 := by omega
    have hi1 : 1 ≤ i := by omega
    rw [ha, ex2StreamX_odd hie, ex2StreamY_odd hie, ex2StreamY_even ha_even,
      ex2StreamX_even ha_even, Nat.cast_sub hi1]
    push_cast
    exact Or.inl ⟨by linarith, by linarith, by linarith⟩

/-- Under `ex1Beta`, `ex2StreamX` is a GPD improvement over `ex2StreamY'` with transfer `ε = 1`. -/
theorem ex2_beta_gpd : IsGPDPair ex1Beta ex2StreamX ex2StreamY' := by
  refine ⟨⟨0, Set.mem_univ 0⟩, fun i hi ↦ ⟨1, one_pos, ?_⟩, fun k hk ↦ (hk (Set.mem_univ k)).elim⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hb : ex1Beta.apply 0 hi = 2 := by simp
    rw [hb, ex2StreamY'_zero, ex2StreamX_even (by omega),
      ex2StreamX_even (by omega), ex2StreamY'_ne_zero (by omega), ex2StreamY_even (by omega)]
    norm_num
  · by_cases hi2 : i = 2
    · subst hi2
      have hb : ex1Beta.apply 2 hi = 0 := by simp
      rw [hb, ex2StreamY'_ne_zero (by omega), ex2StreamY_even (by omega),
        ex2StreamX_even (by omega), ex2StreamX_even (by omega), ex2StreamY'_zero]
      norm_num
    · by_cases hio : i % 2 = 1
      · have hb : ex1Beta.apply i hi = i + 3 := by simp [hi0, hi2, hio]
        have hi_odd : i % 2 ≠ 0 := by omega
        have hb_even : (i + 3) % 2 = 0 := by omega
        have hb_ne0 : i + 3 ≠ 0 := by omega
        rw [hb, ex2StreamY'_ne_zero hi0, ex2StreamY_odd hi_odd, ex2StreamX_odd hi_odd,
          ex2StreamX_even hb_even, ex2StreamY'_ne_zero hb_ne0, ex2StreamY_even hb_even]
        push_cast
        exact Or.inr ⟨by linarith, by linarith, by linarith⟩
      · have hb : ex1Beta.apply i hi = i - 3 := by simp [hi0, hi2, hio]
        have hi_even : i % 2 = 0 := by omega
        have hb_odd : (i - 3) % 2 ≠ 0 := by omega
        have hb_ne0 : i - 3 ≠ 0 := by omega
        have hi3 : 3 ≤ i := by omega
        rw [hb, ex2StreamY'_ne_zero hi0, ex2StreamY_even hi_even, ex2StreamX_even hi_even,
          ex2StreamX_odd hb_odd, ex2StreamY'_ne_zero hb_ne0, ex2StreamY_odd hb_odd,
          Nat.cast_sub hi3]
        push_cast
        exact Or.inl ⟨by linarith, by linarith, by linarith⟩

/-- No social welfare relation on `ℕ → negIntDomain` satisfies Weak Pigou-Dalton and
Monotonicity. -/
theorem no_swr_wpd_mono_negInt :
    ∀ R : (ℕ → negIntDomain) → (ℕ → negIntDomain) → Prop,
      IsPreorder (ℕ → negIntDomain) R → IsWPD R → IsMono R → False := by
  intro R hSWR hWPD hMono
  obtain ⟨_, hnXY⟩ := hWPD ex2StreamY ex2StreamX ⟨ex1Alpha, ex1Alpha_dom, ex2_alpha_gpd⟩
  have hY'Y : R ex2StreamY' ex2StreamY := hMono ex2StreamY' ex2StreamY ex2_y_le_y'
  obtain ⟨hXY', _⟩ := hWPD ex2StreamX ex2StreamY' ⟨ex1Beta, ex1Beta_dom, ex2_beta_gpd⟩
  exact hnXY (hSWR.trans _ _ _ hXY' hY'Y)

/-- No social welfare relation on `ℕ → negIntDomain` satisfies Generalized Equity and
Monotonicity. -/
theorem no_swr_ge_mono_negInt :
    ∀ R : (ℕ → negIntDomain) → (ℕ → negIntDomain) → Prop,
      IsPreorder (ℕ → negIntDomain) R → IsGE R → IsMono R → False :=
  fun R hSWR hGE hMono ↦ no_swr_wpd_mono_negInt R hSWR hGE.isIE.isWE.isWPD hMono

/-- Any utility domain `Y ⊆ ℝ` admitting an infinite strictly decreasing sequence `f : ℕ → Y`
admits no SWR satisfying Weak Equity and Monotonicity. -/
theorem no_swr_we_mono_of_strictAnti {Y : Set ℝ} (f : ℕ → Y) (hf : StrictAnti f) :
    ∀ R : (ℕ → Y) → (ℕ → Y) → Prop,
      IsPreorder (ℕ → Y) R → IsWE R → IsMono R → False := by
  intro R hSWR hWE hMono
  let φ : negIntDomain → Y := fun z ↦ f z.2.choose
  have hφ_le : ∀ a b : negIntDomain, (a : ℝ) ≤ b → (φ a : ℝ) ≤ φ b := by
    intro a b hab
    have ha : (a : ℝ) = -((a.2.choose + 1 : ℕ) : ℝ) := a.2.choose_spec
    have hb : (b : ℝ) = -((b.2.choose + 1 : ℕ) : ℝ) := b.2.choose_spec
    have hle : b.2.choose ≤ a.2.choose := by
      have h1 : ((b.2.choose + 1 : ℕ) : ℝ) ≤ ((a.2.choose + 1 : ℕ) : ℝ) := by linarith
      have h2 : b.2.choose + 1 ≤ a.2.choose + 1 := by exact_mod_cast h1
      omega
    exact hf.antitone hle
  have hφ_lt : ∀ a b : negIntDomain, (a : ℝ) < b → (φ a : ℝ) < φ b := by
    intro a b hab
    have ha : (a : ℝ) = -((a.2.choose + 1 : ℕ) : ℝ) := a.2.choose_spec
    have hb : (b : ℝ) = -((b.2.choose + 1 : ℕ) : ℝ) := b.2.choose_spec
    have hlt : b.2.choose < a.2.choose := by
      have h1 : ((b.2.choose + 1 : ℕ) : ℝ) < ((a.2.choose + 1 : ℕ) : ℝ) := by linarith
      have h2 : b.2.choose + 1 < a.2.choose + 1 := by exact_mod_cast h1
      omega
    exact hf hlt
  exact no_swr_wpd_mono_negInt
    (fun x y : ℕ → negIntDomain ↦ R (fun n ↦ φ (x n)) (fun n ↦ φ (y n)))
    (isPreorder_pullback φ hSWR)
    (isWE_pullback φ hφ_lt hWE).isWPD
    (isMono_pullback φ hφ_le hMono)

/-- Any non-well-ordered utility domain `Y ⊆ ℝ` admits no SWR satisfying Weak Equity and
Monotonicity. -/
theorem no_swr_we_mono_of_not_wellOrdered {Y : Set ℝ} (hnot : ¬ WellFoundedLT ↥Y) :
    ∀ R : (ℕ → Y) → (ℕ → Y) → Prop,
      IsPreorder (ℕ → Y) R → IsWE R → IsMono R → False := by
  rw [Order.wellFoundedLT_iff_not_strictAnti] at hnot
  push Not at hnot
  obtain ⟨f, hf⟩ := hnot
  exact no_swr_we_mono_of_strictAnti f hf

/-- Any non-well-ordered utility domain `Y ⊆ ℝ` admits no SWF satisfying Weak Equity and
Monotonicity. -/
theorem no_swf_we_mono_of_not_wellOrdered {Y : Set ℝ} (hnot : ¬ WellFoundedLT ↥Y) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsWESWF W ∧ IsMonoSWF W := by
  rintro ⟨W, hWE, hMono⟩
  exact no_swr_we_mono_of_not_wellOrdered hnot (swfRel W)
    (swfRel_isPreferenceRel W).isPreorder hWE hMono

end ExampleTwo

section RemarkOne

/-- For every utility domain `Y ⊆ ℝ`, there exists a social welfare function satisfying Finite
Anonymity and Monotonicity. -/
theorem exists_swf_an_mono (Y : Set ℝ) :
    ∃ W : (ℕ → Y) → ℝ, IsANSWF W ∧ IsMonoSWF W :=
  ⟨fun _ ↦ 0, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩

end RemarkOne

end Papers.arxiv_2012_06481
