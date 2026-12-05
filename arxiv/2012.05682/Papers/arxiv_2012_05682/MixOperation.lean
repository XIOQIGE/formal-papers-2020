module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Johannes Greiner, Jakub
   Rydval, "Tractable Combinations of Temporal CSPs", arXiv:2012.05682,
   https://arxiv.org/abs/2012.05682, DOI: https://doi.org/10.46298/lmcs-18(2:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05682.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Operation $\mathrm{mix}$ and Its Syntactic Normal Form (`arXiv:2012.05682`, §4)

This module formalizes Section 4 of Bodirsky, Greiner, and Rydval (*Tractable Combinations of
Temporal CSPs*, `arXiv:2012.05682`, `LMCS` 18(2:11), 2022):

* **Definition 4.1 (`def:mix`) & Figure 1 (`fig:mix`)**: explicit normalized endomorphisms
  `mixGamma`, `mixAlpha`, `mixBeta` of $(\mathbb{Q}; <)$ satisfying `γ a < α a < β a < γ (a + ε)`
  for all `a, ε ∈ ℚ` with `ε > 0` and `(γ n, α n, β n) = (3n, 3n+1, 3n+2)` for all `n : ℤ`,
  defining `opMix` and certifying all 16 entries of Figure 1 on `{0, 1, 2, 3}²`.
* **Lemma 4.2 (`thm:mixGeneratesMi`)**:
  `opMi ∈ localClosure (opWithOrderAut opMix) 2`.
* **Relations `relRmi` and `relJn` (`n ≥ 3`), Lemma 4.3 (`thm:JgeneratesLongJ`), Lemma 4.4
  (`lem:mix-jn`)**: inductive pp-definability of `relJn` in $(\mathbb{Q}; <, R^{\mathrm{mix}})$
  and preservation of `relJn` by `opMix`.
* **Theorem 4.5 (`thm:SNF_Mix`)**: complete syntactic normal form characterization of temporal
  relations preserved by `opMix`.
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic PaperLib.ModelTheory PaperLib.UniversalAlgebra
open PaperLib.Temporal PaperLib.CSP

section MixDefinitionAndFigure1

/-- **Definition 4.1 (`def:mix`, `LMCS-Revision.tex:935–944`).**
A triple of strictly monotone endomorphisms `(α, β, γ)` of $(\mathbb{Q}; <)$ satisfying
`γ a < α a < β a < γ (a + ε)` for every `a ∈ ℚ` and `ε > 0`. -/
@[expose] def IsMixTriple (α β γ : ℚ → ℚ) : Prop :=
  StrictMono α ∧ StrictMono β ∧ StrictMono γ ∧
  ∀ a ε : ℚ, 0 < ε → γ a < α a ∧ α a < β a ∧ β a < γ (a + ε)

private def ratLexFin3 (p q : ℚ × Fin 3) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private lemma exists_ratLexFin3_realizer :
    ∃ f : ℚ × Fin 3 → ℚ, ∀ p q, f p ≤ f q ↔ ratLexFin3 p q := by
  have hrefl : ∀ p, ratLexFin3 p p := fun _ => Or.inr ⟨rfl, le_rfl⟩
  have htrans : ∀ {p q r}, ratLexFin3 p q → ratLexFin3 q r → ratLexFin3 p r := by
    intro p q r hpq hqr
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩
  have htotal : ∀ p q, ratLexFin3 p q ∨ ratLexFin3 q p := by
    intro p q
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total p.2 q.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · exact Or.inr (Or.inl h)
  obtain ⟨f, hf, _⟩ := exists_rat_realizer ratLexFin3 hrefl htrans htotal
    (r := 0) Fin.elim0 Fin.elim0 (fun {i} => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact ⟨f, hf⟩

private noncomputable def mixEmb : ℚ × Fin 3 → ℚ :=
  exists_ratLexFin3_realizer.choose

private lemma mixEmb_le_iff (p q : ℚ × Fin 3) : mixEmb p ≤ mixEmb q ↔ ratLexFin3 p q :=
  exists_ratLexFin3_realizer.choose_spec p q

private lemma mixEmb_lt_iff (p q : ℚ × Fin 3) :
    mixEmb p < mixEmb q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rw [lt_iff_le_not_ge, mixEmb_le_iff, mixEmb_le_iff]
  unfold ratLexFin3
  constructor
  · rintro ⟨h1 | ⟨h1, h2⟩, hnot⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, lt_of_le_not_ge h2 fun hge => hnot (Or.inr ⟨h1.symm, hge⟩)⟩
  · rintro (h | ⟨h1, h2⟩)
    · refine ⟨Or.inl h, ?_⟩
      rintro (h' | ⟨h', _⟩)
      · exact lt_asymm h h'
      · exact ne_of_lt h h'.symm
    · refine ⟨Or.inr ⟨h1, le_of_lt h2⟩, ?_⟩
      rintro (h' | ⟨_, h'⟩)
      · exact ne_of_lt h' h1.symm
      · exact not_lt_of_ge h' h2

private def ratSquash (x : ℚ) : ℚ :=
  (1 / 2 : ℚ) + x / (2 * (1 + |x|))

private lemma ratSquash_pos (x : ℚ) : 0 < ratSquash x := by
  have hd : 0 < 2 * (1 + |x|) := by positivity
  have h1 : -(1 + |x|) < x := by
    have := neg_abs_le x; linarith
  unfold ratSquash
  rw [show (0 : ℚ) < 1 / 2 + x / (2 * (1 + |x|)) ↔
    -(1 / 2 : ℚ) < x / (2 * (1 + |x|)) by constructor <;> intro h <;> linarith]
  rw [lt_div_iff₀ hd]
  linarith

private lemma ratSquash_lt_one (x : ℚ) : ratSquash x < 1 := by
  have hd : 0 < 2 * (1 + |x|) := by positivity
  have h1 : x < 1 + |x| := by
    have := le_abs_self x; linarith
  unfold ratSquash
  rw [show (1 / 2 : ℚ) + x / (2 * (1 + |x|)) < 1 ↔
    x / (2 * (1 + |x|)) < 1 / 2 by constructor <;> intro h <;> linarith]
  rw [div_lt_iff₀ hd]
  linarith

private lemma strictMono_ratSquash : StrictMono ratSquash := by
  intro x y hxy
  unfold ratSquash
  have hdx : 0 < 2 * (1 + |x|) := by positivity
  have hdy : 0 < 2 * (1 + |y|) := by positivity
  suffices h : x / (2 * (1 + |x|)) < y / (2 * (1 + |y|)) by linarith
  rw [div_lt_div_iff₀ hdx hdy]
  have hcross : 0 ≤ y * |x| - x * |y| := by
    rcases le_or_gt 0 x with hx | hx
    · have hy : 0 ≤ y := hx.trans hxy.le
      rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
    · rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_neg hx, abs_of_nonneg hy]; nlinarith
      · rw [abs_of_neg hx, abs_of_neg hy]; linarith
  nlinarith

private noncomputable def mixCoord (q : ℚ) (i : Fin 3) : ℚ :=
  if q = (⌊q⌋ : ℚ) then 3 * (⌊q⌋ : ℚ) + (i.1 : ℚ)
  else 3 * (⌊q⌋ : ℚ) + 2 + ratSquash (mixEmb (q, i))

private lemma mixCoord_strictMono {q₁ q₂ : ℚ} {i j : Fin 3}
    (h : q₁ < q₂ ∨ (q₁ = q₂ ∧ i < j)) : mixCoord q₁ i < mixCoord q₂ j := by
  have hfl : ⌊q₁⌋ ≤ ⌊q₂⌋ := by
    rcases h with hlt | ⟨rfl, _⟩
    · exact Int.floor_mono hlt.le
    · exact le_rfl
  by_cases hfl_lt : ⌊q₁⌋ < ⌊q₂⌋
  · have hstep : (⌊q₁⌋ : ℚ) + 1 ≤ (⌊q₂⌋ : ℚ) := by exact_mod_cast Int.add_one_le_iff.mpr hfl_lt
    have hub : mixCoord q₁ i < 3 * (⌊q₁⌋ : ℚ) + 3 := by
      unfold mixCoord
      split_ifs
      · have hi : (i.1 : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
        linarith
      · have hs := ratSquash_lt_one (mixEmb (q₁, i))
        linarith
    have hlb : 3 * (⌊q₂⌋ : ℚ) ≤ mixCoord q₂ j := by
      unfold mixCoord
      split_ifs
      · have hj : (0 : ℚ) ≤ (j.1 : ℚ) := Nat.cast_nonneg _
        linarith
      · have hs := ratSquash_pos (mixEmb (q₂, j))
        linarith
    linarith
  · have hfl_eq : ⌊q₁⌋ = ⌊q₂⌋ := le_antisymm hfl (not_lt.mp hfl_lt)
    rcases h with hlt | ⟨rfl, hij⟩
    · have hq2_ne : q₂ ≠ (⌊q₂⌋ : ℚ) := by
        intro heq
        have hle1 : (⌊q₁⌋ : ℚ) ≤ q₁ := Int.floor_le q₁
        rw [hfl_eq, ← heq] at hle1
        exact not_lt_of_ge hle1 hlt
      unfold mixCoord
      simp only [hq2_ne, ↓reduceIte, hfl_eq]
      split_ifs
      · have hi : (i.1 : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
        have hs := ratSquash_pos (mixEmb (q₂, j))
        linarith
      · have hlt_e : mixEmb (q₁, i) < mixEmb (q₂, j) := (mixEmb_lt_iff _ _).mpr (Or.inl hlt)
        have hs := strictMono_ratSquash hlt_e
        linarith
    · unfold mixCoord
      split_ifs
      · have hij' : (i.1 : ℚ) < (j.1 : ℚ) := by exact_mod_cast hij
        linarith
      · have hlt_e : mixEmb (q₁, i) < mixEmb (q₁, j) :=
          (mixEmb_lt_iff _ _).mpr (Or.inr ⟨rfl, hij⟩)
        have hs := strictMono_ratSquash hlt_e
        linarith

/-- Normalized `γ` endomorphism for Definition 4.1 (`γ(n) = 3n` on integers). -/
noncomputable def mixGamma (q : ℚ) : ℚ := mixCoord q 0

/-- Normalized `α` endomorphism for Definition 4.1 (`α(n) = 3n + 1` on integers). -/
noncomputable def mixAlpha (q : ℚ) : ℚ := mixCoord q 1

/-- Normalized `β` endomorphism for Definition 4.1 (`β(n) = 3n + 2` on integers). -/
noncomputable def mixBeta (q : ℚ) : ℚ := mixCoord q 2

theorem isMixTriple_mix : IsMixTriple mixAlpha mixBeta mixGamma := by
  refine ⟨fun _ _ h => mixCoord_strictMono (Or.inl h),
    fun _ _ h => mixCoord_strictMono (Or.inl h),
    fun _ _ h => mixCoord_strictMono (Or.inl h), fun a ε hε => ⟨?_, ?_, ?_⟩⟩
  · exact mixCoord_strictMono (Or.inr ⟨rfl, by decide⟩)
  · exact mixCoord_strictMono (Or.inr ⟨rfl, by decide⟩)
  · exact mixCoord_strictMono (Or.inl (by linarith))

theorem mixGamma_int (n : ℤ) : mixGamma (n : ℚ) = 3 * (n : ℚ) := by
  simp [mixGamma, mixCoord]

theorem mixAlpha_int (n : ℤ) : mixAlpha (n : ℚ) = 3 * (n : ℚ) + 1 := by
  simp [mixAlpha, mixCoord]

theorem mixBeta_int (n : ℤ) : mixBeta (n : ℚ) = 3 * (n : ℚ) + 2 := by
  simp [mixBeta, mixCoord]

/-- **Definition 4.1 (`def:mix`, `LMCS-Revision.tex:935–944`).**
The binary operation $\mathrm{mix} : \mathbb{Q}^2 \to \mathbb{Q}$ defined by
`mix(x, y) = β(x)` if `x = y`, `α(x)` if `x < y`, and `γ(y)` if `x > y`. -/
noncomputable def opMix (x : Fin 2 → ℚ) : ℚ :=
  if x 0 = x 1 then mixBeta (x 0)
  else if x 0 < x 1 then mixAlpha (x 0)
  else mixGamma (x 1)

theorem opMix_eq_of_eq {a b : ℚ} (h : a = b) : opMix ![a, b] = mixBeta a := by
  simp [opMix, h]

theorem opMix_eq_of_lt {a b : ℚ} (h : a < b) : opMix ![a, b] = mixAlpha a := by
  simp [opMix, ne_of_lt h, h]

theorem opMix_eq_of_gt {a b : ℚ} (h : b < a) : opMix ![a, b] = mixGamma b := by
  simp [opMix, ne_of_gt h, not_lt_of_gt h]

/-- Tag ordering for `opMix`: `(min(a, b), tag)` where `tag = 0` for `a > b`, `1` for `a < b`,
and `2` for `a = b`. -/
private def mixTag (a b : ℚ) : Fin 3 :=
  if a = b then 2 else if a < b then 1 else 0

private lemma opMix_eq_mixCoord (a b : ℚ) : opMix ![a, b] = mixCoord (min a b) (mixTag a b) := by
  unfold opMix mixTag mixBeta mixAlpha mixGamma
  by_cases heq : a = b
  · simp [heq]
  · by_cases hlt : a < b
    · simp [heq, hlt, min_eq_left hlt.le]
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      simp [heq, hlt, min_eq_right hgt.le]

theorem opMix_lt_iff (a b c d : ℚ) :
    opMix ![a, b] < opMix ![c, d] ↔
      min a b < min c d ∨
      (min a b = min c d ∧
        ((b < a ∧ c ≤ d) ∨ (a < b ∧ c = d))) := by
  rw [opMix_eq_mixCoord, opMix_eq_mixCoord]
  have hiff : ∀ (q₁ q₂ : ℚ) (i j : Fin 3),
      mixCoord q₁ i < mixCoord q₂ j ↔ q₁ < q₂ ∨ (q₁ = q₂ ∧ i < j) := by
    intro q₁ q₂ i j
    refine ⟨fun hlt => ?_, mixCoord_strictMono⟩
    rcases lt_trichotomy q₁ q₂ with h | rfl | h
    · exact Or.inl h
    · rcases lt_trichotomy i j with hij | rfl | hij
      · exact Or.inr ⟨rfl, hij⟩
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (mixCoord_strictMono (Or.inr ⟨rfl, hij⟩))) (lt_irrefl _)
    · exact absurd (lt_trans hlt (mixCoord_strictMono (Or.inl h))) (lt_irrefl _)
  rw [hiff]
  refine or_congr_right (and_congr_right fun _ => ?_)
  have ht1 : ∀ u v : ℚ, u < v → mixTag u v = 1 := fun _ _ h => by simp [mixTag, h, h.ne]
  have ht2 : ∀ u : ℚ, mixTag u u = 2 := fun _ => by simp [mixTag]
  have ht0 : ∀ u v : ℚ, v < u → mixTag u v = 0 := fun _ _ h => by simp [mixTag, h.ne', h.not_gt]
  rcases lt_trichotomy a b with hab | rfl | hab <;>
    rcases lt_trichotomy c d with hcd | rfl | hcd
  · rw [ht1 _ _ hab, ht1 _ _ hcd]
    exact iff_of_false (lt_irrefl _) (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith)
  · rw [ht1 _ _ hab, ht2]; exact iff_of_true (by decide) (Or.inr ⟨hab, rfl⟩)
  · rw [ht1 _ _ hab, ht0 _ _ hcd]
    exact iff_of_false (by decide) (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith)
  · rw [ht2, ht1 _ _ hcd]
    exact iff_of_false (by decide) (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith)
  · rw [ht2, ht2]
    exact iff_of_false (lt_irrefl _) (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith)
  · rw [ht2, ht0 _ _ hcd]
    exact iff_of_false (by decide) (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith)
  · rw [ht0 _ _ hab, ht1 _ _ hcd]; exact iff_of_true (by decide) (Or.inl ⟨hab, hcd.le⟩)
  · rw [ht0 _ _ hab, ht2]; exact iff_of_true (by decide) (Or.inl ⟨hab, le_rfl⟩)
  · rw [ht0 _ _ hab, ht0 _ _ hcd]
    exact iff_of_false (lt_irrefl _) (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith)

theorem opMix_le_iff (a b c d : ℚ) :
    opMix ![a, b] ≤ opMix ![c, d] ↔
      min a b < min c d ∨
      (min a b = min c d ∧
        (b < a ∨ (a < b ∧ c ≤ d) ∨ c = d)) := by
  rw [← not_lt, opMix_lt_iff]
  constructor
  · intro hnot
    rcases lt_trichotomy (min a b) (min c d) with h | heq | h
    · exact Or.inl h
    · refine Or.inr ⟨heq, ?_⟩
      rcases lt_trichotomy a b with hab | hab | hab
      · rcases lt_trichotomy c d with hcd | hcd | hcd
        · exact Or.inr (Or.inl ⟨hab, hcd.le⟩)
        · exact Or.inr (Or.inr hcd)
        · exfalso; exact hnot (Or.inr ⟨heq.symm, Or.inl ⟨hcd, hab.le⟩⟩)
      · rcases lt_trichotomy c d with hcd | hcd | hcd
        · exfalso; exact hnot (Or.inr ⟨heq.symm, Or.inr ⟨hcd, hab⟩⟩)
        · exact Or.inr (Or.inr hcd)
        · exfalso; exact hnot (Or.inr ⟨heq.symm, Or.inl ⟨hcd, hab.le⟩⟩)
      · exact Or.inl hab
    · exact absurd (Or.inl h) hnot
  · rintro (h | ⟨heq, hcase⟩) (h' | ⟨_, hcase'⟩)
    · exact lt_asymm h h'
    · linarith
    · linarith
    · rcases hcase with hab | ⟨hab, hcd⟩ | hcd <;>
        rcases hcase' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

theorem isPolymorphism_opMix_relLt : IsPolymorphism opMix relLt := by
  intro ts hts
  have h0 : ts 0 0 < ts 0 1 := hts 0
  have h1 : ts 1 0 < ts 1 1 := hts 1
  change opMix ![ts 0 0, ts 1 0] < opMix ![ts 0 1, ts 1 1]
  rw [opMix_lt_iff]
  exact Or.inl (lt_min (lt_of_le_of_lt (min_le_left _ _) h0) (lt_of_le_of_lt (min_le_right _ _) h1))

/-- **Figure 1 (`fig:mix`, `LMCS-Revision.tex:984–1016`).**
Exact values of normalized `opMix` on `{0, 1, 2, 3}²`. -/
theorem opMix_figure1_values :
    opMix ![0, 0] = 2 ∧ opMix ![1, 0] = 0 ∧ opMix ![2, 0] = 0 ∧ opMix ![3, 0] = 0 ∧
    opMix ![0, 1] = 1 ∧ opMix ![0, 2] = 1 ∧ opMix ![0, 3] = 1 ∧
    opMix ![1, 1] = 5 ∧ opMix ![2, 1] = 3 ∧ opMix ![3, 1] = 3 ∧
    opMix ![1, 2] = 4 ∧ opMix ![1, 3] = 4 ∧
    opMix ![2, 2] = 8 ∧ opMix ![3, 2] = 6 ∧ opMix ![2, 3] = 7 ∧ opMix ![3, 3] = 11 := by
  have hg : ∀ n : ℤ, mixGamma (n : ℚ) = 3 * (n : ℚ) := mixGamma_int
  have ha : ∀ n : ℤ, mixAlpha (n : ℚ) = 3 * (n : ℚ) + 1 := mixAlpha_int
  have hb : ∀ n : ℤ, mixBeta (n : ℚ) = 3 * (n : ℚ) + 2 := mixBeta_int
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [opMix_eq_of_eq rfl]; simpa using hb 0
  · rw [opMix_eq_of_gt (by norm_num)]; simpa using hg 0
  · rw [opMix_eq_of_gt (by norm_num)]; simpa using hg 0
  · rw [opMix_eq_of_gt (by norm_num)]; simpa using hg 0
  · rw [opMix_eq_of_lt (by norm_num)]; simpa using ha 0
  · rw [opMix_eq_of_lt (by norm_num)]; simpa using ha 0
  · rw [opMix_eq_of_lt (by norm_num)]; simpa using ha 0
  · rw [opMix_eq_of_eq rfl]; have := hb 1; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_gt (by norm_num)]; have := hg 1; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_gt (by norm_num)]; have := hg 1; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_lt (by norm_num)]; have := ha 1; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_lt (by norm_num)]; have := ha 1; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_eq rfl]; have := hb 2; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_gt (by norm_num)]; have := hg 2; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_lt (by norm_num)]; have := ha 2; norm_num at this ⊢; exact this
  · rw [opMix_eq_of_eq rfl]; have := hb 3; norm_num at this ⊢; exact this

end MixDefinitionAndFigure1

section MixGeneratesMiAndJn

/-- **Lemma 4.2 (`thm:mixGeneratesMi`, `LMCS-Revision.tex:1018–1024`).**
The locally closed clone generated by `opMix` and `Aut(ℚ; <)` contains `opMi`. -/
theorem opMi_mem_localClosure_opMix :
    opMi ∈ localClosure (opWithOrderAut opMix) 2 := by
  classical
  let mul3 : ℚ ≃o ℚ :=
    { toFun := fun q => 3 * q
      invFun := fun q => q / 3
      left_inv := fun q => by ring
      right_inv := fun q => by ring
      map_rel_iff' := by
        intro a b; change 3 * a ≤ 3 * b ↔ a ≤ b; constructor <;> intro h <;> linarith }
  let f : (Fin 2 → ℚ) → ℚ := fun x => opMix ![opMix x, mul3 (x 1)]
  have hf_clone : f ∈ cloneGenerated (opWithOrderAut opMix) 2 := by
    have hcl := isOpClone_cloneGenerated (opWithOrderAut opMix)
    have hmix : opMix ∈ cloneGenerated (opWithOrderAut opMix) 2 :=
      subset_cloneGenerated (opWithOrderAut opMix) 2 rfl
    have hmul3 : (fun x : Fin 1 → ℚ => mul3 (x 0)) ∈ cloneGenerated (opWithOrderAut opMix) 1 :=
      subset_cloneGenerated (opWithOrderAut opMix) 1 ⟨mul3, fun _ => rfl⟩
    have h3y : (fun x : Fin 2 → ℚ => mul3 (x 1)) ∈ cloneGenerated (opWithOrderAut opMix) 2 :=
      hcl.comp_mem hmul3 (fun _ : Fin 1 => hcl.proj_mem 1)
    have hcomp := hcl.comp_mem hmix (g := ![opMix, fun x : Fin 2 → ℚ => mul3 (x 1)])
      (fun i => by
        fin_cases i
        · exact hmix
        · exact h3y)
    convert hcomp using 1
    ext x; simp only [f]; congr 1; ext i; fin_cases i <;> rfl
  have hf_nat : ∀ a b : ℕ,
      f ![(a : ℚ), (b : ℚ)] =
        ((if a = b then 9 * a
          else if b < a then 9 * b + 2
          else 9 * a + 4 : ℕ) : ℚ) := by
    intro a b
    have hmul : mul3 (b : ℚ) = ((3 * b : ℕ) : ℚ) := by simp [mul3]
    dsimp only [f]
    rw [show (![(a : ℚ), (b : ℚ)] : Fin 2 → ℚ) 1 = (b : ℚ) from rfl, hmul]
    by_cases heq : a = b
    · subst heq
      have h1 : opMix ![(a : ℚ), (a : ℚ)] = ((3 * a + 2 : ℕ) : ℚ) := by
        rw [opMix_eq_of_eq rfl]
        have := mixBeta_int (a : ℤ); push_cast at this ⊢; linarith
      rw [h1, opMix_eq_of_gt (by exact_mod_cast (by omega : 3 * a < 3 * a + 2))]
      have := mixGamma_int ((3 * a : ℕ) : ℤ)
      simp only [↓reduceIte]; push_cast at this ⊢; linarith
    · by_cases hlt : b < a
      · have h1 : opMix ![(a : ℚ), (b : ℚ)] = ((3 * b : ℕ) : ℚ) := by
          rw [opMix_eq_of_gt (by exact_mod_cast hlt)]
          have := mixGamma_int (b : ℤ); push_cast at this ⊢; linarith
        rw [h1, opMix_eq_of_eq rfl]
        have := mixBeta_int ((3 * b : ℕ) : ℤ)
        simp only [heq, hlt, ↓reduceIte]; push_cast at this ⊢; linarith
      · have hgt : a < b := lt_of_le_of_ne (not_lt.mp hlt) heq
        have h1 : opMix ![(a : ℚ), (b : ℚ)] = ((3 * a + 1 : ℕ) : ℚ) := by
          rw [opMix_eq_of_lt (by exact_mod_cast hgt)]
          have := mixAlpha_int (a : ℤ); push_cast at this ⊢; linarith
        rw [h1, opMix_eq_of_lt (by exact_mod_cast (by omega : 3 * a + 1 < 3 * b))]
        have := mixAlpha_int ((3 * a + 1 : ℕ) : ℤ)
        simp only [heq, hlt, ↓reduceIte]; push_cast at this ⊢; linarith
  have hf_le_iff : ∀ a b c d : ℕ,
      f ![(a : ℚ), (b : ℚ)] ≤ f ![(c : ℚ), (d : ℚ)] ↔
        opMi ![(a : ℚ), (b : ℚ)] ≤ opMi ![(c : ℚ), (d : ℚ)] := by
    intro a b c d
    rw [hf_nat a b, hf_nat c d, Nat.cast_le, opMi_le_iff, miPreorder_iff, miRank_eq, miRank_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmin1 : min (a : ℚ) (b : ℚ) = ((min a b : ℕ) : ℚ) := by
      rcases le_total a b with h | h <;> simp [h]
    have hmin2 : min (c : ℚ) (d : ℚ) = ((min c d : ℕ) : ℚ) := by
      rcases le_total c d with h | h <;> simp [h]
    rw [hmin1, hmin2]
    have hq_eq : ∀ u v : ℕ, ((u : ℚ) = (v : ℚ)) ↔ u = v := fun _ _ => Nat.cast_inj
    have hq_lt : ∀ u v : ℕ, ((u : ℚ) < (v : ℚ)) ↔ u < v := fun _ _ => Nat.cast_lt
    simp only [hq_eq, hq_lt]
    have hform : ∀ u v : ℕ,
        (if u = v then 9 * u else if v < u then 9 * v + 2 else 9 * u + 4) =
        9 * min u v + 2 * (if u = v then 0 else if v < u then 1 else 2) := fun u v => by
      split_ifs <;> omega
    rw [hform a b, hform c d]
    set m1 := min a b
    set m2 := min c d
    set r1 := if a = b then 0 else if b < a then 1 else 2
    set r2 := if c = d then 0 else if d < c then 1 else 2
    have hr1 : r1 ≤ 2 := by dsimp [r1]; split_ifs <;> omega
    have hr2 : r2 ≤ 2 := by dsimp [r2]; split_ifs <;> omega
    omega
  intro S
  let src : Fin S.card → ℚ := fun i => S.orderEmbOfFin rfl i
  let dst : Fin S.card → ℚ := fun i => (i.1 : ℚ)
  obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating src dst
    (S.orderEmbOfFin rfl).strictMono (fun _ _ h => Nat.cast_lt.mpr h)
  have hβ_nat : ∀ x ∈ S, ∃ n : ℕ, β x = (n : ℚ) := by
    intro x hx
    have hx' : x ∈ (S : Set ℚ) := hx
    rw [← Finset.range_orderEmbOfFin S rfl] at hx'
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i.1, by rw [← hi]; exact hβ i⟩
  have hord : ∀ x y z w : ℚ, x ∈ S → y ∈ S → z ∈ S → w ∈ S →
      (f ![β x, β y] ≤ f ![β z, β w] ↔ opMi ![x, y] ≤ opMi ![z, w]) := by
    intro x y z w hx hy hz hw
    obtain ⟨nx, hnx⟩ := hβ_nat x hx
    obtain ⟨ny, hny⟩ := hβ_nat y hy
    obtain ⟨nz, hnz⟩ := hβ_nat z hz
    obtain ⟨nw, hnw⟩ := hβ_nat w hw
    rw [hnx, hny, hnz, hnw, hf_le_iff, ← hnx, ← hny, ← hnz, ← hnw]
    simp only [opMi_le_iff, miPreorder_iff, miRank_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmin_β : ∀ p q : ℚ, min (β p) (β q) = β (min p q) := fun p q => by
      rcases le_total p q with h | h
      · rw [min_eq_left h, min_eq_left (β.monotone h)]
      · rw [min_eq_right h, min_eq_right (β.monotone h)]
    simp only [hmin_β, β.lt_iff_lt, β.injective.eq_iff]
    exact Iff.rfl
  let P := S ×ˢ S
  let imgF : Finset ℚ := P.image fun p => f ![β p.1, β p.2]
  let src2 : Fin imgF.card → ℚ := fun i => imgF.orderEmbOfFin rfl i
  have hpick : ∀ i : Fin imgF.card, ∃ p ∈ P, f ![β p.1, β p.2] = src2 i := fun i =>
    Finset.mem_image.mp (imgF.orderEmbOfFin_mem rfl i)
  let dst2 : Fin imgF.card → ℚ := fun i => opMi ![(hpick i).choose.1, (hpick i).choose.2]
  have hdst2 : StrictMono dst2 := by
    intro i j hij
    have hp := (hpick i).choose_spec; have hq := (hpick j).choose_spec
    have hpS := Finset.mem_product.mp hp.1; have hqS := Finset.mem_product.mp hq.1
    have hlt_f : f ![β (hpick i).choose.1, β (hpick i).choose.2] <
        f ![β (hpick j).choose.1, β (hpick j).choose.2] := by
      rw [hp.2, hq.2]; exact (imgF.orderEmbOfFin rfl).strictMono hij
    rw [lt_iff_le_not_ge] at hlt_f ⊢
    exact ⟨(hord _ _ _ _ hpS.1 hpS.2 hqS.1 hqS.2).mp hlt_f.1,
      fun h => hlt_f.2 ((hord _ _ _ _ hqS.1 hqS.2 hpS.1 hpS.2).mpr h)⟩
  obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating src2 dst2
    (imgF.orderEmbOfFin rfl).strictMono hdst2
  let g : (Fin 2 → ℚ) → ℚ := fun x => α (f ![β (x 0), β (x 1)])
  have hg_clone : g ∈ cloneGenerated (opWithOrderAut opMix) 2 := by
    have hcl := isOpClone_cloneGenerated (opWithOrderAut opMix)
    have hα_c : (fun x : Fin 1 → ℚ => α (x 0)) ∈ cloneGenerated (opWithOrderAut opMix) 1 :=
      subset_cloneGenerated (opWithOrderAut opMix) 1 ⟨α, fun _ => rfl⟩
    have hβ_c : (fun x : Fin 1 → ℚ => β (x 0)) ∈ cloneGenerated (opWithOrderAut opMix) 1 :=
      subset_cloneGenerated (opWithOrderAut opMix) 1 ⟨β, fun _ => rfl⟩
    have hβ0 : (fun x : Fin 2 → ℚ => β (x 0)) ∈ cloneGenerated (opWithOrderAut opMix) 2 :=
      hcl.comp_mem hβ_c (fun _ : Fin 1 => hcl.proj_mem 0)
    have hβ1 : (fun x : Fin 2 → ℚ => β (x 1)) ∈ cloneGenerated (opWithOrderAut opMix) 2 :=
      hcl.comp_mem hβ_c (fun _ : Fin 1 => hcl.proj_mem 1)
    have hfβ : (fun x : Fin 2 → ℚ => f ![β (x 0), β (x 1)]) ∈
        cloneGenerated (opWithOrderAut opMix) 2 := by
      have h := hcl.comp_mem hf_clone
        (g := ![fun x : Fin 2 → ℚ => β (x 0), fun x : Fin 2 → ℚ => β (x 1)])
        (fun i => by
          fin_cases i
          · exact hβ0
          · exact hβ1)
      convert h using 1; ext x; congr 1; ext i; fin_cases i <;> rfl
    exact hcl.comp_mem hα_c (fun _ : Fin 1 => hfβ)
  refine ⟨g, hg_clone, fun x hx => ?_⟩
  have hmem : f ![β (x 0), β (x 1)] ∈ (imgF : Set ℚ) :=
    Finset.mem_image.mpr ⟨(x 0, x 1), Finset.mem_product.mpr ⟨hx 0, hx 1⟩, rfl⟩
  rw [← Finset.range_orderEmbOfFin imgF rfl] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hpi := (hpick i).choose_spec; have hpiS := Finset.mem_product.mp hpi.1
  have heqf : f ![β (hpick i).choose.1, β (hpick i).choose.2] = f ![β (x 0), β (x 1)] :=
    hpi.2.trans hi
  have heq_mi : dst2 i = opMi x := by
    have hle1 := (hord _ _ _ _ hpiS.1 hpiS.2 (hx 0) (hx 1)).mp heqf.le
    have hle2 := (hord _ _ _ _ (hx 0) (hx 1) hpiS.1 hpiS.2).mp heqf.symm.le
    have hxvec : ![x 0, x 1] = x := by ext j; fin_cases j <;> rfl
    rw [hxvec] at hle1 hle2; exact le_antisymm hle1 hle2
  dsimp only [g]
  rw [show f ![β (x 0), β (x 1)] = src2 i from hi.symm, hα i, heq_mi]

/-- The ternary relation $R^{\mathrm{mi}} = \{(a, b, c) \mid a \ge b \lor a > c\}$
(`LMCS-Revision.tex:1038`). -/
@[expose] def relRmi : Set (Fin 3 → ℚ) :=
  {x | x 1 ≤ x 0 ∨ x 2 < x 0}

theorem mem_relRmi_iff {x : Fin 3 → ℚ} : x ∈ relRmi ↔ x 1 ≤ x 0 ∨ x 2 < x 0 := Iff.rfl

theorem isTemporalRelation_relRmi : IsTemporalRelation relRmi := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact (isTemporalRelation_varLe (V := Fin 3) 1 0).union
    (isTemporalRelation_varLt (V := Fin 3) 2 0)

theorem relJ_iff_relRmi (x : Fin 3 → ℚ) :
    x ∈ relJ ↔ x ∈ relRmi ∧ ![x 1, x 0, x 2] ∈ relRmi := by
  rw [relJ_eq_clauses]
  simp [relRmi]

/-- The $n$-ary generalization $R^{\mathrm{mix}}_n$ (`eq:Jn-def`, `LMCS-Revision.tex:1029–1035`)
for `n ≥ 3`. -/
@[expose] def relJn (n : ℕ) (hn : 3 ≤ n) : Set (Fin n → ℚ) :=
  {x | x ⟨0, by omega⟩ = x ⟨1, by omega⟩ ∨
    ∃ i : Fin n, 2 ≤ i.1 ∧ x i < x ⟨0, by omega⟩ ∧ x i < x ⟨1, by omega⟩}

theorem relJn_eq_min_form (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℚ) :
    x ∈ relJn n hn ↔
      ((∀ i : Fin n, 2 ≤ i.1 → min (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) ≤ x i) →
        x ⟨0, by omega⟩ = x ⟨1, by omega⟩) := by
  simp only [relJn, Set.mem_ofPred_eq]
  constructor
  · rintro (heq | ⟨i, hi, hlt0, hlt1⟩) hall
    · exact heq
    · have hle := hall i hi
      rcases le_total (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) with h | h
      · rw [min_eq_left h] at hle; linarith
      · rw [min_eq_right h] at hle; linarith
  · intro himp
    by_cases h : ∀ i : Fin n, 2 ≤ i.1 → min (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) ≤ x i
    · exact Or.inl (himp h)
    · push Not at h
      obtain ⟨i, hi, hlt⟩ := h
      exact Or.inr ⟨i, hi, (lt_min_iff.mp hlt).1, (lt_min_iff.mp hlt).2⟩

theorem relJn_eq_cnf (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℚ) :
    x ∈ relJn n hn ↔
      (x ⟨1, by omega⟩ ≤ x ⟨0, by omega⟩ ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ x i < x ⟨0, by omega⟩) ∧
      (x ⟨0, by omega⟩ ≤ x ⟨1, by omega⟩ ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ x i < x ⟨1, by omega⟩) := by
  simp only [relJn, Set.mem_ofPred_eq]
  constructor
  · rintro (heq | ⟨i, hi, h0, h1⟩)
    · exact ⟨Or.inl heq.symm.le, Or.inl heq.le⟩
    · exact ⟨Or.inr ⟨i, hi, h0⟩, Or.inr ⟨i, hi, h1⟩⟩
  · rintro ⟨h1 | ⟨i, hi, hlt⟩, h2 | ⟨j, hj, hlt'⟩⟩
    · exact Or.inl (le_antisymm h2 h1)
    · exact Or.inr ⟨j, hj, lt_of_lt_of_le hlt' h1, hlt'⟩
    · exact Or.inr ⟨i, hi, hlt, lt_of_lt_of_le hlt h2⟩
    · rcases le_total (x i) (x j) with hle | hle
      · exact Or.inr ⟨i, hi, hlt, lt_of_le_of_lt hle hlt'⟩
      · exact Or.inr ⟨j, hj, lt_of_le_of_lt hle hlt, hlt'⟩

theorem relJn_three_eq_relJ : relJn 3 (by omega) = relJ := by
  ext x
  simp only [relJn, mem_relJ_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi, h0, h1⟩
    have hi2 : i = 2 := by ext; omega
    subst hi2; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨2, by decide, h0, h1⟩

/-- Relation symbols for $(\mathbb{Q}; <, R^{\mathrm{mix}})$. -/
inductive RatLtJRel : ℕ → Type where
  | lt : RatLtJRel 2
  | relJ : RatLtJRel 3
  deriving DecidableEq

/-- Signature of $(\mathbb{Q}; <, R^{\mathrm{mix}})$. -/
@[expose] def RatLtJLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := RatLtJRel

instance : RatLtJLang.IsRelational := fun _ => Empty.instIsEmpty

instance : Finite (AtomSym RatLtJLang) := by
  let f : AtomSym RatLtJLang → Fin 4
    | .falsum => 0 | .eq => 1 | .rel _ .lt => 2 | .rel _ .relJ => 3
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel _ r => cases r <;> simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel _ r => cases r <;> simp [f] at hab
  | rel _ r1 =>
    cases r1 <;> cases b with
    | falsum => simp [f] at hab | eq => simp [f] at hab
    | rel _ r2 => cases r2 <;> simp [f] at hab; rfl

/-- Canonical structure $(\mathbb{Q}; <, R^{\mathrm{mix}})$. -/
instance ratLtJStructure : RatLtJLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => x 0 < x 1
    | .relJ, x => x ∈ relJ

theorem isTemporalStructure_ratLtJ : IsTemporalStructure RatLtJLang :=
  ⟨fun {k} r => by
    cases r with
    | lt => exact isTemporalRelation_relLt
    | relJ => exact isTemporalRelation_relJ⟩

theorem isFOExpansionOfRatLt_ratLtJ : IsFOExpansionOfRatLt RatLtJLang :=
  ⟨isTemporalStructure_ratLtJ, ⟨.lt, fun _ => Iff.rfl⟩⟩

/-- **Lemma 4.3 (`thm:JgeneratesLongJ`, `LMCS-Revision.tex:1054–1072`).**
For every `n ≥ 3`, the relation `relJn n hn` has a primitive positive definition in
$(\mathbb{Q}; <, R^{\mathrm{mix}})$. -/
theorem isPPDefinable_relJn_in_ratLtJ (n : ℕ) (hn : 3 ≤ n) :
    IsPPDefinable RatLtJLang ℚ (relJn n hn) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    refine ⟨⟨0, [.rel RatLtJRel.relJ ![Sum.inl 0, Sum.inl 1, Sum.inl 2] ]⟩, ?_⟩
    ext x
    rw [relJn_three_eq_relJ]
    simp only [Set.mem_ofPred_eq, PPFormula.realize_iff, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq]
    constructor
    · intro hx
      refine ⟨Fin.elim0, ?_⟩
      change (Sum.elim x Fin.elim0 ∘ ![Sum.inl 0, Sum.inl 1, Sum.inl 2]) ∈ relJ
      convert hx using 1; ext i; fin_cases i <;> rfl
    · rintro ⟨w, h⟩
      change (Sum.elim x w ∘ ![Sum.inl 0, Sum.inl 1, Sum.inl 2]) ∈ relJ at h
      convert h using 1; ext i; fin_cases i <;> rfl
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih (by omega)
    let m := φ.numQuant
    let embedVar : Fin (3 + k) ⊕ Fin m → Fin (3 + (k + 1)) ⊕ Fin (m + 1)
      | Sum.inl i =>
        if i.1 = 1 then Sum.inr ⟨m, Nat.lt_succ_self m⟩
        else Sum.inl ⟨i.1, by omega⟩
      | Sum.inr j => Sum.inr ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let lastAtom : PPAtom RatLtJLang (Fin (3 + (k + 1)) ⊕ Fin (m + 1)) :=
      .rel RatLtJRel.relJ
        ![Sum.inr ⟨m, Nat.lt_succ_self m⟩, Sum.inl ⟨1, by omega⟩, Sum.inl ⟨3 + k, by omega⟩]
    let ψ : PPFormula RatLtJLang (Fin (3 + (k + 1))) :=
      ⟨m + 1, lastAtom :: φ.atoms.map (PPAtom.relabel embedVar)⟩
    refine ⟨ψ, ?_⟩
    ext x
    have hstep : x ∈ relJn (3 + (k + 1)) (by omega) ↔
        ∃ h : ℚ,
          (fun i : Fin (3 + k) => if i.1 = 1 then h else x ⟨i.1, by omega⟩) ∈
            relJn (3 + k) (by omega) ∧
          ![h, x ⟨1, by omega⟩, x ⟨3 + k, by omega⟩] ∈ relJ := by
      constructor
      · intro hx
        simp only [relJn, Set.mem_ofPred_eq] at hx
        rcases hx with heq | ⟨i, hi, h0, h1⟩
        · refine ⟨x ⟨0, by omega⟩, Or.inl (by simp), Or.inl (by simpa using heq)⟩
        · by_cases hilast : i.1 = 3 + k
          · have hi_eq : i = ⟨3 + k, by omega⟩ := Fin.ext hilast
            exact ⟨x ⟨0, by omega⟩, Or.inl (by simp), Or.inr ⟨hi_eq ▸ h0, hi_eq ▸ h1⟩⟩
          · refine ⟨x ⟨1, by omega⟩, Or.inr ⟨⟨i.1, by omega⟩, hi, ?_, ?_⟩, Or.inl rfl⟩
            · simpa [show i.1 ≠ 1 by omega] using h0
            · simpa [show i.1 ≠ 1 by omega] using h1
      · rintro ⟨h, hprev, hlast⟩
        simp only [relJn, Set.mem_ofPred_eq] at hprev ⊢
        simp only [mem_relJ_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hlast
        have h0_eq : (if (0 : ℕ) = 1 then h else x ⟨0, by omega⟩) = x ⟨0, by omega⟩ := rfl
        have h1_eq : (if (1 : ℕ) = 1 then h else x ⟨1, by omega⟩) = h := rfl
        rcases hprev with hxh | ⟨i, hi, hi0, hi1⟩
        · change (if (0 : ℕ) = 1 then h else x ⟨0, by omega⟩) =
              (if (1 : ℕ) = 1 then h else x ⟨1, by omega⟩) at hxh
          rw [h0_eq, h1_eq] at hxh
          rcases hlast with hhy | ⟨hl0, hl1⟩
          · exact Or.inl (hxh.trans hhy)
          · exact Or.inr ⟨⟨3 + k, by omega⟩, show 2 ≤ 3 + k by omega, hxh.symm ▸ hl0, hl1⟩
        · have hi_ne1 : i.1 ≠ 1 := by omega
          simp only [h0_eq, hi_ne1, ↓reduceIte] at hi0 hi1
          rcases hlast with hhy | ⟨hl0, hl1⟩
          · exact Or.inr ⟨⟨i.1, by omega⟩, hi, hi0, hhy ▸ hi1⟩
          · rcases le_total (x ⟨i.1, by omega⟩) (x ⟨3 + k, by omega⟩) with hle | hle
            · exact Or.inr ⟨⟨i.1, by omega⟩, hi, hi0, lt_of_le_of_lt hle hl1⟩
            · exact Or.inr ⟨⟨3 + k, by omega⟩, show 2 ≤ 3 + k by omega,
                lt_of_le_of_lt hle hi0, hl1⟩
    rw [hstep]
    constructor
    · rintro ⟨h, hprev, hlast⟩
      rw [hφ] at hprev
      obtain ⟨ys, hys⟩ := hprev
      let ys' : Fin (m + 1) → ℚ := fun j =>
        if hj : j.1 < m then ys ⟨j.1, hj⟩ else h
      refine ⟨ys', fun at_ hat => ?_⟩
      simp only [ψ, List.mem_cons, List.mem_map] at hat
      rcases hat with rfl | ⟨a0, ha0, rfl⟩
      · have hvec : (fun t : Fin 3 => Sum.elim x ys'
            ((![Sum.inr ⟨m, Nat.lt_succ_self m⟩, Sum.inl ⟨1, by omega⟩,
              Sum.inl ⟨3 + k, by omega⟩] : Fin 3 → _) t)) =
            ![h, x ⟨1, by omega⟩, x ⟨3 + k, by omega⟩] := by
          ext t; fin_cases t <;> simp [ys']
        change (fun t : Fin 3 => Sum.elim x ys' _) ∈ relJ
        rw [hvec]; exact hlast
      · rw [PPAtom.realize_relabel]
        have hcomp : Sum.elim x ys' ∘ embedVar =
            Sum.elim (fun i : Fin (3 + k) => if i.1 = 1 then h else x ⟨i.1, by omega⟩) ys := by
          ext v; rcases v with i | j
          · dsimp only [Function.comp_apply, embedVar]
            split_ifs with hi1 <;> simp [ys', hi1]
          · simp [embedVar, ys', j.2]
        rw [hcomp]; exact hys a0 ha0
    · rintro ⟨ys', hys'⟩
      let h : ℚ := ys' ⟨m, Nat.lt_succ_self m⟩
      let ys : Fin m → ℚ := fun j => ys' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      refine ⟨h, ?_, ?_⟩
      · rw [hφ]
        refine ⟨ys, fun a0 ha0 => ?_⟩
        have hmem : PPAtom.relabel embedVar a0 ∈ ψ.atoms :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a0, ha0, rfl⟩)
        have ha := (PPAtom.realize_relabel embedVar a0 (Sum.elim x ys')).mp (hys' _ hmem)
        have hcomp : Sum.elim x ys' ∘ embedVar =
            Sum.elim (fun i : Fin (3 + k) => if i.1 = 1 then h else x ⟨i.1, by omega⟩) ys := by
          ext v; rcases v with i | j
          · dsimp only [Function.comp_apply, embedVar]
            split_ifs with hi1 <;> simp [h, hi1]
          · simp [embedVar, ys]
        rwa [hcomp] at ha
      · have hlast := hys' lastAtom List.mem_cons_self
        have hvec : (fun t : Fin 3 => Sum.elim x ys'
            ((![Sum.inr ⟨m, Nat.lt_succ_self m⟩, Sum.inl ⟨1, by omega⟩,
              Sum.inl ⟨3 + k, by omega⟩] : Fin 3 → _) t)) =
            ![h, x ⟨1, by omega⟩, x ⟨3 + k, by omega⟩] := by
          ext t; fin_cases t <;> simp [h]
        change (fun t : Fin 3 => Sum.elim x ys' _) ∈ relJ at hlast
        rwa [hvec] at hlast

/-- Direct preservation of `relJ` by `opMix` (`LMCS-Revision.tex:1078–1088`). -/
theorem isPolymorphism_opMix_relJ : IsPolymorphism opMix relJ := by
  intro ts hts
  have ht0 := hts 0
  have ht1 := hts 1
  rw [mem_relJ_iff] at ht0 ht1 ⊢
  by_contra hnot
  push Not at hnot
  obtain ⟨hne, hge⟩ := hnot
  let x3 := opMix (fun j => ts j 0)
  let y3 := opMix (fun j => ts j 1)
  let z3 := opMix (fun j => ts j 2)
  have hx3 : x3 = opMix ![ts 0 0, ts 1 0] := congrArg opMix (by ext j; fin_cases j <;> rfl)
  have hy3 : y3 = opMix ![ts 0 1, ts 1 1] := congrArg opMix (by ext j; fin_cases j <;> rfl)
  have hz3 : z3 = opMix ![ts 0 2, ts 1 2] := congrArg opMix (by ext j; fin_cases j <;> rfl)
  have hmain : ∀ (a b : Fin 3 → ℚ), a ∈ relJ → b ∈ relJ →
      opMix ![a 0, b 0] < opMix ![a 1, b 1] →
      opMix ![a 0, b 0] ≤ opMix ![a 2, b 2] → False := by
    intro a b ha hb hlt hle
    have hmin_le : min (a 0) (b 0) ≤ min (a 1) (b 1) := by
      rcases (opMix_lt_iff _ _ _ _).mp hlt with h | ⟨h, _⟩ <;> linarith
    have hmin_le_z : min (a 0) (b 0) ≤ min (a 2) (b 2) := by
      rcases (opMix_le_iff _ _ _ _).mp hle with h | ⟨h, _⟩ <;> linarith
    rcases le_total (a 0) (b 0) with hab0 | hab0
    · rw [min_eq_left hab0] at hmin_le hmin_le_z
      have ha1 : a 0 ≤ a 1 := hmin_le.trans (min_le_left _ _)
      have ha2 : a 0 ≤ a 2 := hmin_le_z.trans (min_le_left _ _)
      have ha_eq : a 0 = a 1 := by
        rcases ha with heq | ⟨h0, _⟩
        · exact heq
        · linarith
      rcases hb with hb_eq | ⟨hb0, hb1⟩
      · rw [ha_eq, hb_eq] at hlt; exact lt_irrefl _ hlt
      · have hle_z : a 0 ≤ b 2 := hmin_le_z.trans (min_le_right _ _)
        have hlt_b0 : a 0 < b 0 := lt_of_le_of_lt hle_z hb0
        have hlt_b1 : a 1 < b 1 := by rw [← ha_eq]; exact lt_of_le_of_lt hle_z hb1
        rw [opMix_eq_of_lt hlt_b0, opMix_eq_of_lt hlt_b1, ha_eq] at hlt
        exact lt_irrefl _ hlt
    · rw [min_eq_right hab0] at hmin_le hmin_le_z
      have hb1 : b 0 ≤ b 1 := hmin_le.trans (min_le_right _ _)
      have hb2 : b 0 ≤ b 2 := hmin_le_z.trans (min_le_right _ _)
      have hb_eq : b 0 = b 1 := by
        rcases hb with heq | ⟨h0, _⟩
        · exact heq
        · linarith
      rcases ha with ha_eq | ⟨ha0, ha1⟩
      · rw [ha_eq, hb_eq] at hlt; exact lt_irrefl _ hlt
      · have hle_z : b 0 ≤ a 2 := hmin_le_z.trans (min_le_left _ _)
        have hlt_a0 : b 0 < a 0 := lt_of_le_of_lt hle_z ha0
        have hlt_a1 : b 1 < a 1 := by rw [← hb_eq]; exact lt_of_le_of_lt hle_z ha1
        rw [opMix_eq_of_gt hlt_a0, opMix_eq_of_gt hlt_a1, hb_eq] at hlt
        exact lt_irrefl _ hlt
  change x3 ≠ y3 at hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hxz : x3 ≤ z3 := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt (lt_trans hlt hxy) (hge hlt)
    rw [hx3, hy3] at hxy; rw [hx3, hz3] at hxz
    exact hmain (ts 0) (ts 1) ht0 ht1 hxy hxz
  · have hyz : y3 ≤ z3 := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt hlt (hge (lt_trans hlt hyx))
    have hswap : ∀ t : Fin 3 → ℚ, t ∈ relJ → ![t 1, t 0, t 2] ∈ relJ := fun t ht => by
      rcases ht with heq | ⟨h0, h1⟩
      · exact Or.inl heq.symm
      · exact Or.inr ⟨h1, h0⟩
    rw [hx3, hy3] at hyx; rw [hy3, hz3] at hyz
    exact hmain ![ts 0 1, ts 0 0, ts 0 2] ![ts 1 1, ts 1 0, ts 1 2]
      (hswap (ts 0) ht0) (hswap (ts 1) ht1) hyx hyz

/-- **Lemma 4.4 (`lem:mix-jn`, `LMCS-Revision.tex:1074–1088`).**
For every `n ≥ 3`, the operation `opMix` preserves `relJn n hn`. -/
theorem isPolymorphism_opMix_relJn (n : ℕ) (hn : 3 ≤ n) :
    IsPolymorphism opMix (relJn n hn) := by
  have hpol : IsStructurePolymorphism RatLtJLang opMix := by
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r
    cases r with
    | lt => exact isPolymorphism_opMix_relLt
    | relJ => exact isPolymorphism_opMix_relJ
  exact (isPPDefinable_relJn_in_ratLtJ n hn).isPolymorphism (by decide : 1 ≤ 2) hpol

end MixGeneratesMiAndJn

section MixNormalForm

/-- Clauses in the syntactic normal form of Theorem 4.5 (`thm:SNF_Mix`,
`LMCS-Revision.tex:1091–1098`): either `(4.3)` `⋁ x ≠ z_i ∨ ⋁ x > y_i`, or `(4.4)`
`φ^{mix}_{2 + 1 + |zRest|}(x, y, z0, zRest...)` of arity `≥ 3`. -/
inductive MixClause (n : ℕ) : Type where
  /-- Clause `(4.3)`: `⋁_{z ∈ neVars} x ≠ z ∨ ⋁_{y ∈ gtVars} x > y`. -/
  | neGt (head : Fin n) (neVars : List (Fin n)) (gtVars : List (Fin n)) : MixClause n
  /-- Clause `(4.4)`: `φ^{mix}(x, y, z0, zRest...)` of arity `≥ 3`. -/
  | jClause (x y z0 : Fin n) (zRest : List (Fin n)) : MixClause n

/-- Semantics of a `MixClause` on a tuple `a : Fin n → ℚ`. -/
@[expose] def MixClause.Eval {n : ℕ} : MixClause n → (Fin n → ℚ) → Prop
  | .neGt x zs ys, a => (∃ z ∈ zs, a x ≠ a z) ∨ (∃ y ∈ ys, a y < a x)
  | .jClause x y z0 zs, a =>
      (a y ≤ a x ∨ ∃ z ∈ z0 :: zs, a z < a x) ∧
      (a x ≤ a y ∨ ∃ z ∈ z0 :: zs, a z < a y)

theorem MixClause.eval_neGt_iff {n : ℕ} {x : Fin n} {zs ys : List (Fin n)} {a : Fin n → ℚ} :
    (MixClause.neGt x zs ys).Eval a ↔ (∃ z ∈ zs, a x ≠ a z) ∨ (∃ y ∈ ys, a y < a x) := Iff.rfl

theorem MixClause.eval_jClause_iff {n : ℕ} {x y z0 : Fin n} {zs : List (Fin n)} {a : Fin n → ℚ} :
    (MixClause.jClause x y z0 zs).Eval a ↔
      (a y ≤ a x ∨ ∃ z ∈ z0 :: zs, a z < a x) ∧ (a x ≤ a y ∨ ∃ z ∈ z0 :: zs, a z < a y) := Iff.rfl

theorem MixClause.isTemporalRelation {n : ℕ} (c : MixClause n) :
    IsTemporalRelation {a : Fin n → ℚ | c.Eval a} := by
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hprof ha
  cases c with
  | neGt x zs ys =>
    rcases ha with ⟨z, hz, hne⟩ | ⟨y, hy, hlt⟩
    · exact Or.inl ⟨z, hz, fun h => hne ((hprof.eq_iff_eq x z).mpr h)⟩
    · exact Or.inr ⟨y, hy, (hprof.lt_iff_lt y x).mp hlt⟩
  | jClause x y z0 zs =>
    refine ⟨?_, ?_⟩
    · rcases ha.1 with hle | ⟨z, hz, hlt⟩
      · exact Or.inl ((hprof y x).mp hle)
      · exact Or.inr ⟨z, hz, (hprof.lt_iff_lt z x).mp hlt⟩
    · rcases ha.2 with hle | ⟨z, hz, hlt⟩
      · exact Or.inl ((hprof x y).mp hle)
      · exact Or.inr ⟨z, hz, (hprof.lt_iff_lt z y).mp hlt⟩

theorem MixClause.isPolymorphism_opMix {n : ℕ} (c : MixClause n) :
    IsPolymorphism opMix {a : Fin n → ℚ | c.Eval a} := by
  cases c with
  | neGt x zs ys =>
    intro ts hts
    change (∃ z ∈ zs, opMix (fun j => ts j x) ≠ opMix (fun j => ts j z)) ∨
      (∃ y ∈ ys, opMix (fun j => ts j y) < opMix (fun j => ts j x))
    by_contra hnot
    push Not at hnot
    obtain ⟨heq_z, hle_y⟩ := hnot
    have heq_z' : ∀ z ∈ zs, opMix ![ts 0 x, ts 1 x] = opMix ![ts 0 z, ts 1 z] := fun z hz => by
      have h := heq_z z hz
      convert h using 1 <;> (congr 1; ext j; fin_cases j <;> rfl)
    have hle_y' : ∀ y ∈ ys, opMix ![ts 0 x, ts 1 x] ≤ opMix ![ts 0 y, ts 1 y] := fun y hy => by
      have h := hle_y y hy
      convert h using 1 <;> (congr 1; ext j; fin_cases j <;> rfl)
    let a := ts 0
    let b := ts 1
    have ha : (∃ z ∈ zs, a x ≠ a z) ∨ (∃ y ∈ ys, a y < a x) := hts 0
    have hb : (∃ z ∈ zs, b x ≠ b z) ∨ (∃ y ∈ ys, b y < b x) := hts 1
    rcases le_total (a x) (b x) with h01 | h10
    · have hminx : min (a x) (b x) = a x := min_eq_left h01
      have haz_eq : ∀ z ∈ zs, a z = a x := by
        intro z hz
        have h := heq_z' z hz
        have hle1 := (opMix_le_iff _ _ _ _).mp h.le
        have hle2 := (opMix_le_iff _ _ _ _).mp h.symm.le
        have hmin_eq : min (a x) (b x) = min (a z) (b z) := by
          rcases hle1 with h1 | ⟨h1, _⟩ <;> rcases hle2 with h2 | ⟨h2, _⟩ <;> linarith
        have hmin_ax : a x = min (a z) (b z) := hminx ▸ hmin_eq
        rcases lt_or_eq_of_le h01 with hlt | heq
        · have hle_tag : b z ≥ a z := by
            by_contra hlt'; push Not at hlt'
            have := (opMix_lt_iff (a z) (b z) (a x) (b x)).mpr
              (Or.inr ⟨hmin_eq.symm, Or.inl ⟨hlt', hlt.le⟩⟩)
            linarith
          have hne_tag : a z ≠ b z := by
            intro heq'
            have := (opMix_lt_iff (a x) (b x) (a z) (b z)).mpr
              (Or.inr ⟨hmin_eq, Or.inr ⟨hlt, heq'⟩⟩)
            linarith
          have hltz : a z < b z := lt_of_le_of_ne hle_tag hne_tag
          rw [min_eq_left hltz.le] at hmin_ax; exact hmin_ax.symm
        · have heqz' : a z = b z := by
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt' | hgt'
            · have := (opMix_lt_iff (a z) (b z) (a x) (b x)).mpr
                (Or.inr ⟨hmin_eq.symm, Or.inr ⟨hlt', heq⟩⟩)
              linarith
            · have := (opMix_lt_iff (a z) (b z) (a x) (b x)).mpr
                (Or.inr ⟨hmin_eq.symm, Or.inl ⟨hgt', heq.le⟩⟩)
              linarith
          rw [heqz', min_self] at hmin_ax; exact heqz'.trans hmin_ax.symm
      rcases ha with ⟨z, hz, hne⟩ | ⟨y, hy, hay⟩
      · exact hne (haz_eq z hz).symm
      · have hmin_le : min (a x) (b x) ≤ min (a y) (b y) := by
          rcases (opMix_le_iff _ _ _ _).mp (hle_y' y hy) with h | ⟨h, _⟩ <;> linarith
        rw [hminx] at hmin_le
        linarith [hmin_le.trans (min_le_left _ _)]
    · have hminx : min (a x) (b x) = b x := min_eq_right h10
      have hbz_eq : ∀ z ∈ zs, b z = b x := by
        intro z hz
        have h := heq_z' z hz
        have hle1 := (opMix_le_iff _ _ _ _).mp h.le
        have hle2 := (opMix_le_iff _ _ _ _).mp h.symm.le
        have hmin_eq : min (a x) (b x) = min (a z) (b z) := by
          rcases hle1 with h1 | ⟨h1, _⟩ <;> rcases hle2 with h2 | ⟨h2, _⟩ <;> linarith
        have hmin_bx : b x = min (a z) (b z) := hminx ▸ hmin_eq
        rcases lt_or_eq_of_le h10 with hgt | heq
        · have hgtz : b z < a z := by
            by_contra hle'; push Not at hle'
            have := (opMix_lt_iff (a x) (b x) (a z) (b z)).mpr
              (Or.inr ⟨hmin_eq, Or.inl ⟨hgt, hle'⟩⟩)
            linarith
          rw [min_eq_right hgtz.le] at hmin_bx; exact hmin_bx.symm
        · have heqz' : a z = b z := by
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt' | hgt'
            · have := (opMix_lt_iff (a z) (b z) (a x) (b x)).mpr
                (Or.inr ⟨hmin_eq.symm, Or.inr ⟨hlt', heq.symm⟩⟩)
              linarith
            · have := (opMix_lt_iff (a z) (b z) (a x) (b x)).mpr
                (Or.inr ⟨hmin_eq.symm, Or.inl ⟨hgt', heq.symm.le⟩⟩)
              linarith
          rw [heqz', min_self] at hmin_bx; exact hmin_bx.symm
      rcases hb with ⟨z, hz, hne⟩ | ⟨y, hy, hby⟩
      · exact hne (hbz_eq z hz).symm
      · have hmin_le : min (a x) (b x) ≤ min (a y) (b y) := by
          rcases (opMix_le_iff _ _ _ _).mp (hle_y' y hy) with h | ⟨h, _⟩ <;> linarith
        rw [hminx] at hmin_le
        linarith [hmin_le.trans (min_le_right _ _)]
  | jClause x y z0 zs =>
    intro ts hts
    let k := 3 + zs.length
    have hk : 3 ≤ k := by omega
    let idx : Fin k → Fin n := fun i =>
      if h0 : i.1 = 0 then x
      else if h1 : i.1 = 1 then y
      else if h2 : i.1 = 2 then z0
      else zs.getD (i.1 - 3) z0
    have hts' : ∀ j : Fin 2, (fun i : Fin k => ts j (idx i)) ∈ relJn k hk := by
      intro j
      rw [relJn_eq_cnf k hk]
      have hj := hts j
      change (ts j y ≤ ts j x ∨ ∃ z ∈ z0 :: zs, ts j z < ts j x) ∧
        (ts j x ≤ ts j y ∨ ∃ z ∈ z0 :: zs, ts j z < ts j y) at hj
      have hidx0 : idx ⟨0, by omega⟩ = x := by simp [idx]
      have hidx1 : idx ⟨1, by omega⟩ = y := by simp [idx]
      rw [hidx0, hidx1]
      have hlift : ∀ z ∈ z0 :: zs, ∃ i : Fin k, 2 ≤ i.1 ∧ idx i = z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact ⟨⟨2, by omega⟩, le_rfl, by simp [idx]⟩
        · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hmem
          refine ⟨⟨3 + m, by omega⟩, show 2 ≤ 3 + m by omega, ?_⟩
          have h0 : 3 + m ≠ 0 := by omega
          have h1 : 3 + m ≠ 1 := by omega
          have h2 : 3 + m ≠ 2 := by omega
          simp only [idx, h0, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      refine ⟨?_, ?_⟩
      · rcases hj.1 with h | ⟨z, hz, hlt⟩
        · exact Or.inl h
        · obtain ⟨i, hi, rfl⟩ := hlift z hz
          exact Or.inr ⟨i, hi, hlt⟩
      · rcases hj.2 with h | ⟨z, hz, hlt⟩
        · exact Or.inl h
        · obtain ⟨i, hi, rfl⟩ := hlift z hz
          exact Or.inr ⟨i, hi, hlt⟩
    have hres := isPolymorphism_opMix_relJn k hk (fun j i => ts j (idx i)) hts'
    rw [relJn_eq_cnf k hk] at hres
    have hidx0 : idx ⟨0, by omega⟩ = x := by simp [idx]
    have hidx1 : idx ⟨1, by omega⟩ = y := by simp [idx]
    simp only [hidx0, hidx1] at hres
    have hproj : ∀ i : Fin k, 2 ≤ i.1 → idx i ∈ z0 :: zs := by
      intro i hi
      dsimp only [idx]
      have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      simp only [h0, h1, ↓reduceDIte]
      split_ifs with h2
      · exact List.mem_cons_self
      · have hlt : i.1 - 3 < zs.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.getElem_mem hlt)
    refine ⟨?_, ?_⟩
    · rcases hres.1 with h | ⟨i, hi, hlt⟩
      · exact Or.inl h
      · exact Or.inr ⟨idx i, hproj i hi, hlt⟩
    · rcases hres.2 with h | ⟨i, hi, hlt⟩
      · exact Or.inl h
      · exact Or.inr ⟨idx i, hproj i hi, hlt⟩

private lemma shift_mem_of_temporal {n : ℕ} {R : Set (Fin n → ℚ)} (hR : IsTemporalRelation R)
    {t : Fin n → ℚ} (ht : t ∈ R) (c : ℚ) : (fun i => t i - c) ∈ R := by
  let α : ℚ ≃o ℚ :=
    { toFun := fun q => q - c
      invFun := fun q => q + c
      left_inv := fun q => by ring
      right_inv := fun q => by ring
      map_rel_iff' := by
        intro a b; change a - c ≤ b - c ↔ a ≤ b; constructor <;> intro h <;> linarith }
  exact hR.map_orderIso α ht

private lemma opMix_apply_mem {n : ℕ} {R : Set (Fin n → ℚ)} (hR : IsPolymorphism opMix R)
    {a b : Fin n → ℚ} (ha : a ∈ R) (hb : b ∈ R) : (fun i => opMix ![a i, b i]) ∈ R := by
  have h := hR ![a, b] (fun j => by
    fin_cases j
    · exact ha
    · exact hb)
  convert h using 1
  ext i; congr 1; ext j; fin_cases j <;> rfl

/-- **Theorem 4.5 (`thm:SNF_Mix`, `LMCS-Revision.tex:1091–1210`).**
A temporal relation `R ⊆ ℚⁿ` (`n ≥ 1`) is preserved by `opMix` if and only if it is definable by
a conjunction of `MixClause`s of the form `(4.3)` and `(4.4)`. -/
theorem isPolymorphism_opMix_iff_mixClauses {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opMix R) ↔
      ∃ cs : List (MixClause n), R = {a | ∀ c ∈ cs, c.Eval a} := by
  constructor
  · rintro ⟨hR_temp, hR_mix⟩
    have hR_mi : IsPolymorphism opMi R :=
      hR_temp.isPolymorphism_of_mem_localClosure hR_mix opMi_mem_localClosure_opMix
    obtain ⟨miCs, hmiCs⟩ := (isPolymorphism_opMi_iff_miClauses R).mp ⟨hR_temp, hR_mi⟩
    -- Partition `miCs` into `(mixAcc, rem)` where `rem` holds only `geVar = some y` clauses
    let splitInit : List (MixClause n) × List (MiClause n) :=
      (miCs.filterMap fun c => match c.geVar with
        | none => some (MixClause.neGt c.head c.neVars c.gtVars)
        | some _ => none,
       miCs.filter fun c => c.geVar.isSome)
    have hinit_eq : R = {a | (∀ c ∈ splitInit.1, c.Eval a) ∧ (∀ c ∈ splitInit.2, c.Eval a)} := by
      rw [hmiCs]; ext a
      simp only [Set.mem_ofPred_eq, splitInit, List.mem_filterMap, List.mem_filter]
      constructor
      · intro h
        refine ⟨?_, fun c hc => h c hc.1⟩
        rintro mc ⟨c, hc, hmc⟩
        cases hge : c.geVar with
        | none =>
          simp only [hge, Option.some.injEq] at hmc; subst hmc
          have := h c hc; simpa [MiClause.eval_iff, hge, MixClause.Eval] using this
        | some _ => simp [hge] at hmc
      · rintro ⟨h1, h2⟩ c hc
        cases hge : c.geVar with
        | none =>
          have := h1 (.neGt c.head c.neVars c.gtVars) ⟨c, hc, by simp [hge]⟩
          simpa [MiClause.eval_iff, hge, MixClause.Eval] using this
        | some y => exact h2 c ⟨hc, by simp [hge]⟩
    have hinit_some : ∀ c ∈ splitInit.2, c.geVar.isSome := fun c hc => (List.mem_filter.mp hc).2
    -- Eliminate all remaining `geVar = some y` clauses by strong induction on `rem.length`
    suffices helim : ∀ (k : ℕ) (rem : List (MiClause n)) (acc : List (MixClause n)),
        rem.length = k →
        (∀ c ∈ rem, c.geVar.isSome) →
        R = {a | (∀ c ∈ acc, c.Eval a) ∧ (∀ c ∈ rem, c.Eval a)} →
        ∃ cs : List (MixClause n), R = {a | ∀ c ∈ cs, c.Eval a} by
      exact helim splitInit.2.length splitInit.2 splitInit.1 rfl hinit_some hinit_eq
    intro k
    induction k with
    | zero =>
      intro rem acc hlen _ hEq
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact ⟨acc, by simpa using hEq⟩
    | succ k ih =>
      -- Inner induction on `neVars.length` of the head clause `c`
      intro rem acc hlen hsome hEq
      cases rem with
      | nil => simp at hlen
      | cons c rest =>
        have hlen_rest : rest.length = k := by simpa using hlen
        have hsome_c : c.geVar.isSome := hsome c List.mem_cons_self
        have hsome_rest : ∀ d ∈ rest, d.geVar.isSome :=
          fun d hd => hsome d (List.mem_cons_of_mem c hd)
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome_c
        suffices hinner : ∀ (m : ℕ) (zs ys : List (Fin n)),
            zs.length = m →
            R = {a | (∀ d ∈ acc, d.Eval a) ∧
              (MiClause.mk c.head (some y) zs ys).Eval a ∧
              (∀ d ∈ rest, d.Eval a)} →
            ∃ cs : List (MixClause n), R = {a | ∀ d ∈ cs, d.Eval a} by
          apply hinner c.neVars.length c.neVars c.gtVars rfl
          rw [hEq]; ext a; simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
          cases c with
          | mk hd gv nv gv' =>
            dsimp only at hy; subst hy; tauto
        intro m
        induction m with
        | zero =>
          intro zs ys hzm hEq'
          have hznil : zs = [] := List.eq_nil_of_length_eq_zero hzm
          subst hznil
          let x := c.head
          -- Try replacing `C` by `(4.6)` `neGt x [] (y :: ys)`
          by_cases h1 : ∀ a ∈ R, (MixClause.neGt x [] (y :: ys)).Eval a
          · refine ih rest (.neGt x [] (y :: ys) :: acc) hlen_rest hsome_rest ?_
            ext a; rw [hEq']; simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
            constructor
            · rintro ⟨ha, hc_a, hr⟩
              refine ⟨⟨h1 a (by rw [hEq']; exact ⟨ha, hc_a, hr⟩), ha⟩, hr⟩
            · rintro ⟨⟨hnew, ha⟩, hr⟩
              refine ⟨ha, ?_, hr⟩
              rcases hnew with ⟨_, hno, _⟩ | ⟨w, hw, hlt⟩
              · exact nomatch hno
              · rcases List.mem_cons.mp hw with rfl | hwy
                · exact Or.inl ⟨w, rfl, le_of_lt hlt⟩
                · exact Or.inr (Or.inr ⟨w, hwy, hlt⟩)
          · -- Try replacing `C` by `(4.8)` `jClause x y x ys`
            by_cases h3 : ∀ a ∈ R, (MixClause.jClause x y x ys).Eval a
            · refine ih rest (.jClause x y x ys :: acc) hlen_rest hsome_rest ?_
              ext a; rw [hEq']; simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
              constructor
              · rintro ⟨ha, hc_a, hr⟩
                refine ⟨⟨h3 a (by rw [hEq']; exact ⟨ha, hc_a, hr⟩), ha⟩, hr⟩
              · rintro ⟨⟨hnew, ha⟩, hr⟩
                refine ⟨ha, ?_, hr⟩
                rcases hnew.1 with hle | ⟨z, hz, hlt⟩
                · exact Or.inl ⟨y, rfl, hle⟩
                · rcases List.mem_cons.mp hz with rfl | hzy
                  · exact absurd hlt (lt_irrefl _)
                  · exact Or.inr (Or.inr ⟨z, hzy, hlt⟩)
            · -- Table 1 contradiction!
              push Not at h1 h3
              obtain ⟨t1, ht1R, ht1_bad⟩ := h1
              obtain ⟨t3, ht3R, ht3_bad⟩ := h3
              have ht1_c : (MiClause.mk x (some y) [] ys).Eval t1 := by
                rw [hEq'] at ht1R; exact ht1R.2.1
              have ht3_c : (MiClause.mk x (some y) [] ys).Eval t3 := by
                rw [hEq'] at ht3R; exact ht3R.2.1
              simp only [MixClause.Eval, List.not_mem_nil, false_and, exists_false, false_or,
                List.mem_cons, exists_eq_or_imp, not_or, not_lt, not_exists, not_and] at ht1_bad
              obtain ⟨ht1_le_y, ht1_le_ys⟩ := ht1_bad
              have ht1_xy : t1 x = t1 y := by
                rcases ht1_c with ⟨w, hw, hle⟩ | ⟨_, hno, _⟩ | ⟨w, hw, hlt⟩
                · cases Option.some.inj hw; exact le_antisymm ht1_le_y hle
                · exact nomatch hno
                · exact absurd hlt (not_lt_of_ge (ht1_le_ys w hw))
              simp only [MixClause.Eval, List.mem_cons, exists_eq_or_imp, lt_self_iff_false,
                false_or] at ht3_bad
              have ht3_first : t3 y ≤ t3 x ∨ ∃ w ∈ ys, t3 w < t3 x := by
                rcases ht3_c with ⟨w, hw, hle⟩ | ⟨_, hno, _⟩ | ⟨w, hw, hlt⟩
                · cases Option.some.inj hw; exact Or.inl hle
                · exact nomatch hno
                · exact Or.inr ⟨w, hw, hlt⟩
              have ht3_not_second : ¬(t3 x ≤ t3 y ∨ ∃ w ∈ ys, t3 w < t3 y) :=
                fun h => ht3_bad ⟨ht3_first, h.imp_right Or.inr⟩
              push Not at ht3_not_second
              obtain ⟨ht3_yx, ht3_le_ys⟩ := ht3_not_second
              let t3' : Fin n → ℚ := fun i => t3 i - t3 y
              let t1' : Fin n → ℚ := fun i => t1 i - t1 x
              have ht3'_R : t3' ∈ R := shift_mem_of_temporal hR_temp ht3R (t3 y)
              have ht1'_R : t1' ∈ R := shift_mem_of_temporal hR_temp ht1R (t1 x)
              let t : Fin n → ℚ := fun i => opMix ![t3' i, t1' i]
              have ht_R : t ∈ R := opMix_apply_mem hR_mix ht3'_R ht1'_R
              have ht_c : (MiClause.mk x (some y) [] ys).Eval t := by
                rw [hEq'] at ht_R; exact ht_R.2.1
              have htx : t x = mixGamma 0 := by
                dsimp only [t, t3', t1']
                rw [sub_self, opMix_eq_of_gt (by linarith)]
              have hty : t y = mixBeta 0 := by
                dsimp only [t, t3', t1']
                rw [sub_self, ← ht1_xy, sub_self, opMix_eq_of_eq rfl]
              have htx_lt_ty : t x < t y := by
                rw [htx, hty]
                have htr := isMixTriple_mix.2.2.2 0 1 (by norm_num)
                exact lt_trans htr.1 htr.2.1
              have htx_le_ys : ∀ w ∈ ys, t x ≤ t w := by
                intro w hw
                rw [htx]
                have h3w : 0 ≤ t3' w := by dsimp [t3']; linarith [ht3_le_ys w hw]
                have h1w : 0 ≤ t1' w := by dsimp [t1']; linarith [ht1_le_ys w hw]
                have hmin_ge : 0 ≤ min (t3' w) (t1' w) := le_min h3w h1w
                change mixGamma 0 ≤ opMix ![t3' w, t1' w]
                rw [← opMix_eq_of_gt (show (0 : ℚ) < 1 by norm_num)]
                rw [opMix_le_iff]
                rcases lt_or_eq_of_le hmin_ge with hlt | heq
                · exact Or.inl (by simpa [min_eq_right (show (0 : ℚ) ≤ 1 by norm_num)] using hlt)
                · exact Or.inr ⟨by simpa [min_eq_right (show (0 : ℚ) ≤ 1 by norm_num)] using heq,
                    Or.inl (by norm_num)⟩
              exfalso
              rcases ht_c with ⟨w, hw, hle⟩ | ⟨_, hno, _⟩ | ⟨w, hw, hlt⟩
              · cases Option.some.inj hw; exact not_le_of_gt htx_lt_ty hle
              · exact nomatch hno
              · exact not_lt_of_ge (htx_le_ys w hw) hlt
        | succ m ih_m =>
          intro zs ys hzm hEq'
          cases zs with
          | nil => simp at hzm
          | cons z1 zRest =>
            have hzRest_len : zRest.length = m := by simpa using hzm
            let x := c.head
            -- Try `(4.6)` replacing `x ≥ y` by `x > y`
            by_cases h1 : ∀ a ∈ R, (MixClause.neGt x (z1 :: zRest) (y :: ys)).Eval a
            · refine ih rest (.neGt x (z1 :: zRest) (y :: ys) :: acc) hlen_rest hsome_rest ?_
              ext a; rw [hEq']; simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
              constructor
              · rintro ⟨ha, hc_a, hr⟩
                exact ⟨⟨h1 a (by rw [hEq']; exact ⟨ha, hc_a, hr⟩), ha⟩, hr⟩
              · rintro ⟨⟨hnew, ha⟩, hr⟩
                refine ⟨ha, ?_, hr⟩
                rcases hnew with ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                · exact Or.inr (Or.inl ⟨z, hz, hne⟩)
                · rcases List.mem_cons.mp hw with rfl | hwy
                  · exact Or.inl ⟨w, rfl, le_of_lt hlt⟩
                  · exact Or.inr (Or.inr ⟨w, hwy, hlt⟩)
            · -- Try `(4.7)` replacing `x ≠ z1` by `x > z1`
              by_cases h2 : ∀ a ∈ R, (MiClause.mk x (some y) zRest (z1 :: ys)).Eval a
              · refine ih_m zRest (z1 :: ys) hzRest_len ?_
                ext a; rw [hEq']; simp only [Set.mem_ofPred_eq]
                constructor
                · rintro ⟨ha, hc_a, hr⟩
                  exact ⟨ha, h2 a (by rw [hEq']; exact ⟨ha, hc_a, hr⟩), hr⟩
                · rintro ⟨ha, hnew, hr⟩
                  refine ⟨ha, ?_, hr⟩
                  rcases hnew with ⟨w, hw, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                  · cases Option.some.inj hw; exact Or.inl ⟨y, rfl, hle⟩
                  · exact Or.inr (Or.inl ⟨z, List.mem_cons_of_mem z1 hz, hne⟩)
                  · rcases List.mem_cons.mp hw with rfl | hwy
                    · exact Or.inr (Or.inl ⟨w, List.mem_cons_self, ne_of_gt hlt⟩)
                    · exact Or.inr (Or.inr ⟨w, hwy, hlt⟩)
              · -- Try `(4.9)` for `i = 1`: `jClause z1 y x (zRest ++ ys)`
                by_cases h4 : ∀ a ∈ R, (MixClause.jClause z1 y x (zRest ++ ys)).Eval a
                · refine ih rest (.jClause z1 y x (zRest ++ ys) :: acc) hlen_rest hsome_rest ?_
                  ext a; rw [hEq']; simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
                  constructor
                  · rintro ⟨ha, hc_a, hr⟩
                    exact ⟨⟨h4 a (by rw [hEq']; exact ⟨ha, hc_a, hr⟩), ha⟩, hr⟩
                  · rintro ⟨⟨hnew, ha⟩, hr⟩
                    refine ⟨ha, ?_, hr⟩
                    by_cases hxz1 : a x = a z1
                    · rcases hnew.1 with hle | ⟨w, hw, hlt⟩
                      · exact Or.inl ⟨y, rfl, hxz1.symm ▸ hle⟩
                      · rcases List.mem_cons.mp hw with rfl | hw'
                        · exact absurd (hxz1 ▸ hlt) (lt_irrefl _)
                        · rcases List.mem_append.mp hw' with hwz | hwy
                          · exact Or.inr (Or.inl ⟨w, List.mem_cons_of_mem z1 hwz,
                              ne_of_gt (hxz1.symm ▸ hlt)⟩)
                          · exact Or.inr (Or.inr ⟨w, hwy, hxz1.symm ▸ hlt⟩)
                    · exact Or.inr (Or.inl ⟨z1, List.mem_cons_self, hxz1⟩)
                · -- Table 2 contradiction!
                  push Not at h1 h2 h4
                  obtain ⟨t1, ht1R, ht1_bad⟩ := h1
                  obtain ⟨t2, ht2R, ht2_bad⟩ := h2
                  obtain ⟨t4, ht4R, ht4_bad⟩ := h4
                  have ht1_c : (MiClause.mk x (some y) (z1 :: zRest) ys).Eval t1 := by
                    rw [hEq'] at ht1R; exact ht1R.2.1
                  have ht2_c : (MiClause.mk x (some y) (z1 :: zRest) ys).Eval t2 := by
                    rw [hEq'] at ht2R; exact ht2R.2.1
                  simp only [MixClause.Eval, List.mem_cons, exists_eq_or_imp, not_or, not_ne_iff,
                    not_exists, not_and, not_lt] at ht1_bad
                  obtain ⟨⟨ht1_xz1, ht1_xzRest⟩, ht1_xy_le, ht1_ys⟩ := ht1_bad
                  have ht1_xy : t1 x = t1 y := by
                    rcases ht1_c with ⟨w, hw, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                    · cases Option.some.inj hw; exact le_antisymm ht1_xy_le hle
                    · rcases List.mem_cons.mp hz with rfl | hzr
                      · exact absurd ht1_xz1 hne
                      · exact absurd (ht1_xzRest z hzr) hne
                    · exact absurd hlt (not_lt_of_ge (ht1_ys w hw))
                  simp only [MiClause.eval_iff, Option.mem_def, Option.some.injEq, forall_eq',
                    List.mem_cons, exists_eq_or_imp, not_or, not_le, not_exists, not_and,
                    not_ne_iff, not_lt] at ht2_bad
                  obtain ⟨ht2_xy, ht2_xzRest, ht2_xz1_le, ht2_ys⟩ := ht2_bad
                  have ht2_xz1 : t2 x < t2 z1 := by
                    rcases ht2_c with ⟨w, hw, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                    · cases Option.some.inj hw; exact absurd hle (not_le_of_gt ht2_xy)
                    · rcases List.mem_cons.mp hz with rfl | hzr
                      · exact lt_of_le_of_ne ht2_xz1_le hne
                      · exact absurd (ht2_xzRest z hzr) hne
                    · exact absurd hlt (not_lt_of_ge (ht2_ys w hw))
                  -- Shifted `t1'` and `t2'`
                  let t1' : Fin n → ℚ := fun i => t1 i - t1 x
                  let t2' : Fin n → ℚ := fun i => t2 i - t2 x
                  have ht1'_R : t1' ∈ R := shift_mem_of_temporal hR_temp ht1R (t1 x)
                  have ht2'_R : t2' ∈ R := shift_mem_of_temporal hR_temp ht2R (t2 x)
                  have ht1'_x : t1' x = 0 := sub_self _
                  have ht1'_y : t1' y = 0 := by dsimp [t1']; linarith
                  have ht1'_z1 : t1' z1 = 0 := by dsimp [t1']; linarith
                  have ht1'_zR : ∀ z ∈ zRest, t1' z = 0 := fun z hz => by
                    dsimp [t1']; linarith [ht1_xzRest z hz]
                  have ht1'_ys : ∀ w ∈ ys, 0 ≤ t1' w := fun w hw => by
                    dsimp [t1']; linarith [ht1_ys w hw]
                  have ht2'_x : t2' x = 0 := sub_self _
                  have ht2'_y : 0 < t2' y := by dsimp [t2']; linarith
                  have ht2'_z1 : 0 < t2' z1 := by dsimp [t2']; linarith
                  have ht2'_zR : ∀ z ∈ zRest, t2' z = 0 := fun z hz => by
                    dsimp [t2']; linarith [ht2_xzRest z hz]
                  have ht2'_ys : ∀ w ∈ ys, 0 ≤ t2' w := fun w hw => by
                    dsimp [t2']; linarith [ht2_ys w hw]
                  have h01 : min (1 : ℚ) 0 = 0 := min_eq_right (by norm_num)
                  have hop_ge_g0 : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b → mixGamma 0 ≤ opMix ![a, b] := by
                    intro a b ha hb
                    rw [← opMix_eq_of_gt (show (0 : ℚ) < 1 by norm_num), opMix_le_iff]
                    rcases lt_or_eq_of_le (le_min ha hb) with hlt | heq
                    · exact Or.inl (by simpa [h01] using hlt)
                    · exact Or.inr ⟨by simpa [h01] using heq, Or.inl (by norm_num)⟩
                  have hop_gt_g0_of_pos : ∀ a b : ℚ, 0 ≤ a → 0 < b →
                      mixGamma 0 < opMix ![a, b] := by
                    intro a b ha hb
                    rw [← opMix_eq_of_gt (show (0 : ℚ) < 1 by norm_num), opMix_lt_iff]
                    rcases lt_or_eq_of_le ha with hpos | rfl
                    · exact Or.inl (by simpa [h01] using lt_min hpos hb)
                    · exact Or.inr ⟨by simp [min_eq_left hb.le],
                        Or.inl ⟨by norm_num, hb.le⟩⟩
                  have htr0 := isMixTriple_mix.2.2.2 0 1 (by norm_num)
                  let tyz1_raw : Fin n → ℚ := fun i => opMix ![t2' i, t1' i]
                  have htyz1_raw_R : tyz1_raw ∈ R := opMix_apply_mem hR_mix ht2'_R ht1'_R
                  let tyz1 : Fin n → ℚ := fun i => tyz1_raw i - mixGamma 0
                  have htyz1_R : tyz1 ∈ R := shift_mem_of_temporal hR_temp htyz1_raw_R (mixGamma 0)
                  have htyz1_x : 0 < tyz1 x := by
                    dsimp only [tyz1, tyz1_raw]; rw [ht2'_x, ht1'_x, opMix_eq_of_eq rfl]; linarith
                  have htyz1_y : tyz1 y = 0 := by
                    dsimp only [tyz1, tyz1_raw]; rw [ht1'_y, opMix_eq_of_gt ht2'_y, sub_self]
                  have htyz1_z1 : tyz1 z1 = 0 := by
                    dsimp only [tyz1, tyz1_raw]; rw [ht1'_z1, opMix_eq_of_gt ht2'_z1, sub_self]
                  have htyz1_zR : ∀ z ∈ zRest, 0 < tyz1 z := fun z hz => by
                    dsimp only [tyz1, tyz1_raw]
                    rw [ht2'_zR z hz, ht1'_zR z hz, opMix_eq_of_eq rfl]; linarith
                  have htyz1_ys : ∀ w ∈ ys, 0 ≤ tyz1 w := fun w hw => by
                    dsimp only [tyz1, tyz1_raw]
                    linarith [hop_ge_g0 (t2' w) (t1' w) (ht2'_ys w hw) (ht1'_ys w hw)]
                  -- Strict Case (3) (`y < x, y < z1, zRest > y, ys ≥ y`) yields False
                  have hstrict3 : ∀ u ∈ R, u y < u x → u y < u z1 →
                      (∀ z ∈ zRest, u y < u z) → (∀ w ∈ ys, u y ≤ u w) → False := by
                    intro u huR hux huz1 huzR huys
                    let u' : Fin n → ℚ := fun i => u i - u y
                    have hu'_R : u' ∈ R := shift_mem_of_temporal hR_temp huR (u y)
                    let tstar : Fin n → ℚ := fun i => opMix ![u' i, t1' i]
                    have htstar_R : tstar ∈ R := opMix_apply_mem hR_mix hu'_R ht1'_R
                    have htstar_c : (MiClause.mk x (some y) (z1 :: zRest) ys).Eval tstar := by
                      rw [hEq'] at htstar_R; exact htstar_R.2.1
                    have hsx : tstar x = mixGamma 0 := by
                      dsimp only [tstar, u']; rw [ht1'_x, opMix_eq_of_gt (by linarith)]
                    have hsy : tstar y = mixBeta 0 := by
                      dsimp only [tstar, u']; rw [sub_self, ht1'_y, opMix_eq_of_eq rfl]
                    have hsz1 : tstar z1 = mixGamma 0 := by
                      dsimp only [tstar, u']; rw [ht1'_z1, opMix_eq_of_gt (by linarith)]
                    have hszR : ∀ z ∈ zRest, tstar z = mixGamma 0 := fun z hz => by
                      dsimp only [tstar, u']
                      rw [ht1'_zR z hz, opMix_eq_of_gt (by linarith [huzR z hz])]
                    have hsys : ∀ w ∈ ys, mixGamma 0 ≤ tstar w := fun w hw =>
                      hop_ge_g0 (u' w) (t1' w) (by dsimp [u']; linarith [huys w hw]) (ht1'_ys w hw)
                    rcases htstar_c with ⟨w, hw, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                    · cases Option.some.inj hw; rw [hsx, hsy] at hle; linarith
                    · rcases List.mem_cons.mp hz with rfl | hzr
                      · exact hne (hsx.trans hsz1.symm)
                      · exact hne (hsx.trans (hszR z hzr).symm)
                    · rw [hsx] at hlt; linarith [hsys w hw]
                  -- Cases (1)–(2) (`z1 < y, z1 ≤ x, zRest ≥ z1, ys ≥ z1`) yield False
                  have hcase12 : ∀ u ∈ R, u z1 < u y → u z1 ≤ u x →
                      (∀ z ∈ zRest, u z1 ≤ u z) → (∀ w ∈ ys, u z1 ≤ u w) → False := by
                    intro u huR huy hux huzR huys
                    let u' : Fin n → ℚ := fun i => u i - u z1
                    have hu'_R : u' ∈ R := shift_mem_of_temporal hR_temp huR (u z1)
                    let v : Fin n → ℚ := fun i => opMix ![u' i, tyz1 i]
                    have hv_R : v ∈ R := opMix_apply_mem hR_mix hu'_R htyz1_R
                    have hvy : v y = mixGamma 0 := by
                      dsimp only [v, u']; rw [htyz1_y, opMix_eq_of_gt (by linarith)]
                    have hvx : mixGamma 0 < v x :=
                      hop_gt_g0_of_pos (u' x) (tyz1 x) (by dsimp [u']; linarith) htyz1_x
                    have hvz1 : mixGamma 0 < v z1 := by
                      dsimp only [v, u']; rw [sub_self, htyz1_z1, opMix_eq_of_eq rfl]; linarith
                    have hvzR : ∀ z ∈ zRest, mixGamma 0 < v z := fun z hz =>
                      hop_gt_g0_of_pos (u' z) (tyz1 z) (by dsimp [u']; linarith [huzR z hz])
                        (htyz1_zR z hz)
                    have hvys : ∀ w ∈ ys, mixGamma 0 ≤ v w := fun w hw =>
                      hop_ge_g0 (u' w) (tyz1 w) (by dsimp [u']; linarith [huys w hw])
                        (htyz1_ys w hw)
                    exact hstrict3 v hv_R (hvy ▸ hvx) (hvy ▸ hvz1)
                      (fun z hz => hvy ▸ hvzR z hz) (fun w hw => hvy ▸ hvys w hw)
                  -- Cases (3)–(4) (`y < z1, y ≤ x, zRest ≥ y, ys ≥ y`) route to `hcase12`
                  have hcase3 : ∀ u ∈ R, u y < u z1 → u y < u x →
                      (∀ z ∈ zRest, u y ≤ u z) → (∀ w ∈ ys, u y ≤ u w) → False := by
                    intro u huR huz1 hux huzR huys
                    let u' : Fin n → ℚ := fun i => u i - u y
                    have hu'_R : u' ∈ R := shift_mem_of_temporal hR_temp huR (u y)
                    let v : Fin n → ℚ := fun i => opMix ![u' i, tyz1 i]
                    have hv_R : v ∈ R := opMix_apply_mem hR_mix hu'_R htyz1_R
                    have hvz1 : v z1 = mixGamma 0 := by
                      dsimp only [v, u']; rw [htyz1_z1, opMix_eq_of_gt (by linarith)]
                    have hvy : mixGamma 0 < v y := by
                      dsimp only [v, u']; rw [sub_self, htyz1_y, opMix_eq_of_eq rfl]; linarith
                    have hvx : mixGamma 0 < v x :=
                      hop_gt_g0_of_pos (u' x) (tyz1 x) (by dsimp [u']; linarith) htyz1_x
                    have hvzR : ∀ z ∈ zRest, mixGamma 0 ≤ v z := fun z hz =>
                      hop_ge_g0 (u' z) (tyz1 z) (by dsimp [u']; linarith [huzR z hz])
                        (htyz1_zR z hz).le
                    have hvys : ∀ w ∈ ys, mixGamma 0 ≤ v w := fun w hw =>
                      hop_ge_g0 (u' w) (tyz1 w) (by dsimp [u']; linarith [huys w hw])
                        (htyz1_ys w hw)
                    exact hcase12 v hv_R (hvz1 ▸ hvy) (hvz1 ▸ hvx).le
                      (fun z hz => hvz1 ▸ hvzR z hz) (fun w hw => hvz1 ▸ hvys w hw)
                  have hcase4 : ∀ u ∈ R, u y < u z1 → u x = u y →
                      (∀ z ∈ zRest, u y ≤ u z) → (∀ w ∈ ys, u y ≤ u w) → False := by
                    intro u huR huz1 hux huzR huys
                    let u' : Fin n → ℚ := fun i => u i - u y
                    have hu'_R : u' ∈ R := shift_mem_of_temporal hR_temp huR (u y)
                    let v : Fin n → ℚ := fun i => opMix ![u' i, t1' i]
                    have hv_R : v ∈ R := opMix_apply_mem hR_mix hu'_R ht1'_R
                    have hvz1 : v z1 = mixGamma 0 := by
                      dsimp only [v, u']; rw [ht1'_z1, opMix_eq_of_gt (by linarith)]
                    have hvy : mixGamma 0 < v y := by
                      dsimp only [v, u']; rw [sub_self, ht1'_y, opMix_eq_of_eq rfl]; linarith
                    have hvx : mixGamma 0 < v x := by
                      dsimp only [v, u']; rw [hux, sub_self, ht1'_x, opMix_eq_of_eq rfl]; linarith
                    have hvzR : ∀ z ∈ zRest, mixGamma 0 ≤ v z := fun z hz =>
                      hop_ge_g0 (u' z) (t1' z) (by dsimp [u']; linarith [huzR z hz])
                        (by rw [ht1'_zR z hz])
                    have hvys : ∀ w ∈ ys, mixGamma 0 ≤ v w := fun w hw =>
                      hop_ge_g0 (u' w) (t1' w) (by dsimp [u']; linarith [huys w hw]) (ht1'_ys w hw)
                    exact hcase12 v hv_R (hvz1 ▸ hvy) (hvz1 ▸ hvx).le
                      (fun z hz => hvz1 ▸ hvzR z hz) (fun w hw => hvz1 ▸ hvys w hw)
                  rw [MixClause.Eval, not_and_or] at ht4_bad
                  simp only [List.mem_cons, List.mem_append, not_or, not_le, not_exists, not_and,
                    not_lt] at ht4_bad
                  exfalso
                  rcases ht4_bad with ⟨ht4_lt, ht4_ge⟩ | ⟨ht4_lt, ht4_ge⟩
                  · exact hcase12 t4 ht4R ht4_lt (ht4_ge x (Or.inl rfl))
                      (fun z hz => ht4_ge z (Or.inr (Or.inl hz)))
                      (fun w hw => ht4_ge w (Or.inr (Or.inr hw)))
                  · rcases lt_or_eq_of_le (ht4_ge x (Or.inl rfl)) with hlt | heq
                    · exact hcase3 t4 ht4R ht4_lt hlt
                        (fun z hz => ht4_ge z (Or.inr (Or.inl hz)))
                        (fun w hw => ht4_ge w (Or.inr (Or.inr hw)))
                    · exact hcase4 t4 ht4R ht4_lt heq.symm
                        (fun z hz => ht4_ge z (Or.inr (Or.inl hz)))
                        (fun w hw => ht4_ge w (Or.inr (Or.inr hw)))
  · rintro ⟨cs, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isTemporalRelation_iff_orderInvariant]
      intro a b hprof ha c hc
      exact (isTemporalRelation_iff_orderInvariant _).mp c.isTemporalRelation hprof (ha c hc)
    · intro ts hts c hc
      exact c.isPolymorphism_opMix ts (fun j => hts j c hc)

end MixNormalForm

end Papers.arxiv_2012_05682
