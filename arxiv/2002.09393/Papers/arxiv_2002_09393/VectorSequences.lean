module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2002_09393.UnbCountBetween
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Nth

/-!
# Asymptotic Independence and Enhanced Covering for Sequences of Labeled Rows

This module develops the combinatorial engine underlying both the undecidability of `MSO+langU`
(Theorem 1.4) and the Bojańczyk–Parys–Toruńczyk encoding of recursively enumerable loop languages
(used in Theorem 5.1).

Given an infinite sequence of frames containing bounded-length upper and lower labeled rows
`(U n, D n)` together with block-length annotations `(eU n, eD n)`, if `eD` is asymptotically
independent across distinct columns and `(U, eU)` is covered by `(D, eD)` with adjacent-column
consistency (`EnhancedCoversOn`), then at least one frame satisfies both the pointwise predicate
`Q` and the `2 × 2` transition predicate `P` across the entire row. Conversely, any constant-width
sequence of valid row pairs with linearly growing inter-cell padding admits asymptotically
independent covering block sets `EU, ED`.

## Main definitions

* `Papers.arxiv_2002_09393.UnbOn`, `Papers.arxiv_2002_09393.AsympDomOn`,
  `Papers.arxiv_2002_09393.AsympEqOn`: asymptotic domination and equivalence on an infinite index
  set `K`.
* `Papers.arxiv_2002_09393.IsAsympIndepOn`, `Papers.arxiv_2002_09393.EnhancedCoversOn`:
  asymptotic independence and `2 × 2`-enhanced covering for sequences of labeled rows.
* `Papers.arxiv_2002_09393.afterInSet`, `Papers.arxiv_2002_09393.IsSelectorInFrames`,
  `Papers.arxiv_2002_09393.AsympEqSetSem`, `Papers.arxiv_2002_09393.RowMatchSem`:
  position-set semantics directly expressible in `MSO+langU`.

## Main results

* `Papers.arxiv_2002_09393.exists_surj_bounded`: existence of a bounded surjection
  `T : ℕ → Fin d → ℕ` with `T r j ≤ r`.
* `Papers.arxiv_2002_09393.isAsympIndepOn_of_surj`: surjectivity implies asymptotic
  independence.
* `Papers.arxiv_2002_09393.exists_good_of_enhancedCoversOn`: soundness of `EnhancedCoversOn`
  under asymptotic independence.
* `Papers.arxiv_2002_09393.hasUnbCountBetween_afterInSet_iff`: exact equivalence between
  `HasUnbCountBetween (afterInSet E M A) M` and unboundedness of gap sizes after `A`.
* `Papers.arxiv_2002_09393.exists_frame_match_of_rowMatchSem`: soundness of `RowMatchSem`.
* `Papers.arxiv_2002_09393.rowMatchSem_of_padded_frames`: completeness of `RowMatchSem` on
  padded constant-width valid frames.
-/

public section

namespace Papers.arxiv_2002_09393

/-! ### Asymptotic domination, equivalence, and independence -/

/-- `a : ℕ → ℕ` is unbounded on `K : Set ℕ`. -/
def UnbOn (K : Set ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ n ∈ K, m ≤ a n

/-- Unfolding lemma for `UnbOn`. -/
theorem unbOn_iff (K : Set ℕ) (a : ℕ → ℕ) :
    UnbOn K a ↔ ∀ m : ℕ, ∃ n ∈ K, m ≤ a n :=
  Iff.rfl

/-- If `a` is unbounded on `K`, then `K` is infinite. -/
theorem infinite_of_unbOn {K : Set ℕ} {a : ℕ → ℕ} (h : UnbOn K a) : K.Infinite := by
  intro hfin
  let M := hfin.toFinset.sup a + 1
  obtain ⟨n, hnK, hMn⟩ := h M
  have hle : a n ≤ hfin.toFinset.sup a := Finset.le_sup (hfin.mem_toFinset.2 hnK)
  omega

/-- If `a` is unbounded on `K` and `K ⊆ K'`, then `a` is unbounded on `K'`. -/
theorem UnbOn.mono {K K' : Set ℕ} {a : ℕ → ℕ} (hsub : K ⊆ K') (h : UnbOn K a) : UnbOn K' a :=
  fun m ↦ let ⟨n, hn, hm⟩ := h m; ⟨n, hsub hn, hm⟩

/-- If `a` is unbounded on `S` and `S` is covered by finitely many sets `P j` (`j : Fin M`), then
`a` is unbounded on some `P j`. -/
theorem exists_unbOn_of_cover_fin {S : Set ℕ} {M : ℕ} {P : Fin M → Set ℕ} {a : ℕ → ℕ}
    (hcov : ∀ n ∈ S, ∃ j : Fin M, n ∈ P j) (hunb : UnbOn S a) :
    ∃ j : Fin M, UnbOn (S ∩ P j) a := by
  by_contra hall
  push Not at hall
  have hbd : ∀ j : Fin M, ∃ B : ℕ, ∀ n ∈ S ∩ P j, a n ≤ B := fun j ↦ by
    have hj := hall j
    rw [UnbOn] at hj
    push Not at hj
    obtain ⟨m, hm⟩ := hj
    exact ⟨m, fun n hn ↦ le_of_lt (hm n hn)⟩
  choose B hB using hbd
  let Bmax := Finset.univ.sup B + 1
  obtain ⟨n, hnS, hle⟩ := hunb Bmax
  obtain ⟨j, hnj⟩ := hcov n hnS
  have h1 : a n ≤ B j := hB j n ⟨hnS, hnj⟩
  have h2 : B j ≤ Finset.univ.sup B := Finset.le_sup (Finset.mem_univ j)
  omega

/-- Asymptotic domination on `K`: on every infinite subset `S ⊆ K`, unboundedness of `a` implies
unboundedness of `b`. -/
def AsympDomOn (K : Set ℕ) (a b : ℕ → ℕ) : Prop :=
  ∀ S ⊆ K, S.Infinite → UnbOn S a → UnbOn S b

/-- Unfolding lemma for `AsympDomOn`. -/
theorem asympDomOn_iff (K : Set ℕ) (a b : ℕ → ℕ) :
    AsympDomOn K a b ↔ ∀ S ⊆ K, S.Infinite → UnbOn S a → UnbOn S b :=
  Iff.rfl

/-- `AsympDomOn K a b` holds iff boundedness of `b` on a subset of `K` forces boundedness of `a`. -/
theorem asympDomOn_iff_exists_bound {K : Set ℕ} {a b : ℕ → ℕ} :
    AsympDomOn K a b ↔ ∀ B : ℕ, ∃ C : ℕ, ∀ n ∈ K, b n ≤ B → a n ≤ C := by
  constructor
  · intro hdom B
    by_contra hno
    push Not at hno
    let S : Set ℕ := {n ∈ K | b n ≤ B}
    have hSa : UnbOn S a := fun m ↦ by
      obtain ⟨n, hnK, hbn, han⟩ := hno m
      exact ⟨n, ⟨hnK, hbn⟩, by omega⟩
    have hSb : UnbOn S b := hdom S (fun _ hn ↦ hn.1) (infinite_of_unbOn hSa) hSa
    obtain ⟨n, hnS, hgt⟩ := hSb (B + 1)
    have : b n ≤ B := hnS.2
    omega
  · intro hbd S hSK _ hSa
    by_contra hnotb
    obtain ⟨B, hB⟩ := by
      simp only [UnbOn, not_forall, not_exists] at hnotb
      exact hnotb
    obtain ⟨C, hC⟩ := hbd B
    obtain ⟨n, hnS, han⟩ := hSa (C + 1)
    have hbn : b n ≤ B := by
      by_contra hgt
      exact hB n ⟨hnS, by omega⟩
    have := hC n (hSK hnS) hbn
    omega

/-- Asymptotic equivalence on `K`: mutual asymptotic domination. -/
def AsympEqOn (K : Set ℕ) (a b : ℕ → ℕ) : Prop :=
  AsympDomOn K a b ∧ AsympDomOn K b a

/-- Unfolding lemma for `AsympEqOn`. -/
theorem asympEqOn_iff (K : Set ℕ) (a b : ℕ → ℕ) :
    AsympEqOn K a b ↔ AsympDomOn K a b ∧ AsympDomOn K b a :=
  Iff.rfl

/-- Reflexivity of `AsympEqOn`. -/
theorem AsympEqOn.refl (K : Set ℕ) (a : ℕ → ℕ) : AsympEqOn K a a :=
  ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩

/-- Symmetry of `AsympEqOn`. -/
theorem AsympEqOn.symm {K : Set ℕ} {a b : ℕ → ℕ} (h : AsympEqOn K a b) : AsympEqOn K b a :=
  ⟨h.2, h.1⟩

/-- Transitivity of `AsympEqOn`. -/
theorem AsympEqOn.trans {K : Set ℕ} {a b c : ℕ → ℕ}
    (hab : AsympEqOn K a b) (hbc : AsympEqOn K b c) : AsympEqOn K a c :=
  ⟨fun S hS hinf ha ↦ hbc.1 S hS hinf (hab.1 S hS hinf ha),
   fun S hS hinf hc ↦ hab.2 S hS hinf (hbc.2 S hS hinf hc)⟩

/-- Restriction of `AsympEqOn` to a subset `K' ⊆ K`. -/
theorem AsympEqOn.mono {K K' : Set ℕ} {a b : ℕ → ℕ} (hsub : K' ⊆ K) (h : AsympEqOn K a b) :
    AsympEqOn K' a b :=
  ⟨fun S hS hinf ha ↦ h.1 S (hS.trans hsub) hinf ha,
   fun S hS hinf hb ↦ h.2 S (hS.trans hsub) hinf hb⟩

/-- Congruence of `AsympEqOn` under functions agreeing on `K`. -/
theorem AsympEqOn.congr {K : Set ℕ} {a₁ a₂ b₁ b₂ : ℕ → ℕ}
    (ha : ∀ n ∈ K, a₁ n = a₂ n) (hb : ∀ n ∈ K, b₁ n = b₂ n) (h : AsympEqOn K a₁ b₁) :
    AsympEqOn K a₂ b₂ := by
  have hunb_eq : ∀ {S : Set ℕ} {f g : ℕ → ℕ}, (∀ n ∈ S, f n = g n) → (UnbOn S f ↔ UnbOn S g) :=
    fun hfg ↦ ⟨fun hf m ↦ let ⟨n, hn, hm⟩ := hf m; ⟨n, hn, hfg n hn ▸ hm⟩,
      fun hg m ↦ let ⟨n, hn, hm⟩ := hg m; ⟨n, hn, (hfg n hn).symm ▸ hm⟩⟩
  refine ⟨fun S hS hinf ha₂ ↦ ?_, fun S hS hinf hb₂ ↦ ?_⟩
  · exact (hunb_eq fun n hn ↦ hb n (hS hn)).1
      (h.1 S hS hinf ((hunb_eq fun n hn ↦ ha n (hS hn)).2 ha₂))
  · exact (hunb_eq fun n hn ↦ ha n (hS hn)).1
      (h.2 S hS hinf ((hunb_eq fun n hn ↦ hb n (hS hn)).2 hb₂))

/-- Asymptotic independence of coordinate lengths `E n j` (`j < L n`) on `K`: no two everywhere-
distinct column selectors `c₁, c₂` produce asymptotically equivalent sequences on `K`. -/
def IsAsympIndepOn (K : Set ℕ) (L : ℕ → ℕ) (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ c₁ c₂ : ℕ → ℕ,
    (∀ n ∈ K, c₁ n < L n ∧ c₂ n < L n ∧ c₁ n ≠ c₂ n) →
    ¬ AsympEqOn K (fun n ↦ E n (c₁ n)) (fun n ↦ E n (c₂ n))

/-- Unfolding lemma for `IsAsympIndepOn`. -/
theorem isAsympIndepOn_iff (K : Set ℕ) (L : ℕ → ℕ) (E : ℕ → ℕ → ℕ) :
    IsAsympIndepOn K L E ↔
      ∀ c₁ c₂ : ℕ → ℕ,
        (∀ n ∈ K, c₁ n < L n ∧ c₂ n < L n ∧ c₁ n ≠ c₂ n) →
        ¬ AsympEqOn K (fun n ↦ E n (c₁ n)) (fun n ↦ E n (c₂ n)) :=
  Iff.rfl

/-- For every dimension `d : ℕ`, there exists a surjection `T : ℕ → Fin d → ℕ` satisfying
`T r j ≤ r` for all `r : ℕ` and `j : Fin d`. -/
theorem exists_surj_bounded (d : ℕ) :
    ∃ T : ℕ → Fin d → ℕ, Function.Surjective T ∧ ∀ r j, T r j ≤ r := by
  classical
  obtain ⟨u, hu⟩ := exists_surjective_nat (Fin d → ℕ)
  let pos : ℕ → ℕ := Nat.rec (Finset.univ.sup (u 0))
    fun m prev ↦ max (prev + 1) (Finset.univ.sup (u (m + 1)))
  have hpos_strict : StrictMono pos := strictMono_nat_of_lt_succ fun m ↦ by
    change pos m < max (pos m + 1) _
    omega
  have hpos_ge : ∀ m j, u m j ≤ pos m := by
    intro m j
    cases m with
    | zero => exact Finset.le_sup (Finset.mem_univ j)
    | succ m =>
      change u (m + 1) j ≤ max (pos m + 1) (Finset.univ.sup (u (m + 1)))
      exact le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)
  let T : ℕ → Fin d → ℕ := fun r ↦
    @dite _ (∃ m : ℕ, pos m = r) (Classical.propDecidable _)
      (fun h ↦ u (Classical.choose h)) (fun _ _ ↦ 0)
  refine ⟨T, ?_, ?_⟩
  · intro v
    obtain ⟨m, hm⟩ := hu v
    refine ⟨pos m, ?_⟩
    have hex : ∃ m', pos m' = pos m := ⟨m, rfl⟩
    simp only [T, hex, ↓reduceDIte]
    have hmeq : Classical.choose hex = m := hpos_strict.injective (Classical.choose_spec hex)
    rw [hmeq, hm]
  · intro r j
    dsimp only [T]
    rcases Classical.em (∃ m : ℕ, pos m = r) with hex | hex
    · simp only [hex, ↓reduceDIte]
      exact le_of_le_of_eq (hpos_ge (Classical.choose hex) j) (Classical.choose_spec hex)
    · simp only [hex, ↓reduceDIte]
      exact Nat.zero_le r

/-- If `E` restricted to an infinite set `K` of constant width `d` hits every vector in `Fin d → ℕ`,
then `E` is asymptotically independent on `K`. -/
theorem isAsympIndepOn_of_surj {K : Set ℕ} {d : ℕ} {L : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (hL : ∀ n ∈ K, L n = d)
    (hsurj : ∀ v : Fin d → ℕ, ∃ n ∈ K, ∀ j : Fin d, E n j.1 = v j) :
    IsAsympIndepOn K L E := by
  intro c₁ c₂ hc heq
  obtain ⟨f, hf⟩ := Classical.axiom_of_choice (asympDomOn_iff_exists_bound.1 heq.1)
  obtain ⟨g, hg⟩ := Classical.axiom_of_choice (asympDomOn_iff_exists_bound.1 heq.2)
  let H : ℕ → ℕ := fun x ↦ max (f x) (g x)
  let a : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) ((Finset.range (prev + 1)).sup H + 1)
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun i ↦ by
    change a i < max (a i + 1) ((Finset.range (a i + 1)).sup H + 1)
    omega
  have ha_dom : ∀ {i j : ℕ}, i < j → H (a i) < a j := by
    intro i j hij
    have hle : a i ≤ a (j - 1) := ha_strict.monotone (by omega)
    have hmem : a i ∈ Finset.range (a (j - 1) + 1) := Finset.mem_range.2 (by omega)
    have hsup : H (a i) ≤ (Finset.range (a (j - 1) + 1)).sup H := Finset.le_sup hmem
    have hstep : a j = max (a (j - 1) + 1) ((Finset.range (a (j - 1) + 1)).sup H + 1) := by
      have hj : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj]
    omega
  obtain ⟨n, hnK, hEn⟩ := hsurj fun j : Fin d ↦ a j.1
  obtain ⟨hc1, hc2, hne⟩ := hc n hnK
  rw [hL n hnK] at hc1 hc2
  have he1 : E n (c₁ n) = a (c₁ n) := hEn ⟨c₁ n, hc1⟩
  have he2 : E n (c₂ n) = a (c₂ n) := hEn ⟨c₂ n, hc2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbound := hg (a (c₁ n)) n hnK (le_of_eq he1)
    have hltH : g (a (c₁ n)) < a (c₂ n) := lt_of_le_of_lt (le_max_right _ _) (ha_dom hlt)
    omega
  · have hbound := hf (a (c₂ n)) n hnK (le_of_eq he2)
    have hltH : f (a (c₂ n)) < a (c₁ n) := lt_of_le_of_lt (le_max_left _ _) (ha_dom hgt)
    omega

/-! ### Enhanced covering and soundness -/

/-- `2 × 2`-enhanced covering of upper rows `(U, eU)` by lower rows `(D, eD)` on `K`. -/
def EnhancedCoversOn {Γ : Type} (K : Set ℕ) (LU LD : ℕ → ℕ)
    (U D : ℕ → ℕ → Γ) (eU eD : ℕ → ℕ → ℕ)
    (Q : Γ → Γ → Prop) (P : Γ → Γ → Γ → Γ → Prop) : Prop :=
  ∀ s : ℕ → ℕ, (∀ n ∈ K, s n < LU n) →
    ∃ s' : ℕ → ℕ, (∀ n ∈ K, s' n < LD n) ∧
      AsympEqOn K (fun n ↦ eU n (s n)) (fun n ↦ eD n (s' n)) ∧
      (∀ n ∈ K, Q (U n (s n)) (D n (s' n))) ∧
      (∀ n ∈ K, (s n = 0 ↔ s' n = 0) ∧ (s n + 1 = LU n ↔ s' n + 1 = LD n)) ∧
      AsympEqOn {n ∈ K | s n + 1 < LU n}
        (fun n ↦ eU n (s n + 1)) (fun n ↦ eD n (s' n + 1)) ∧
      (∀ n ∈ K, s n + 1 < LU n → P (U n (s n)) (U n (s n + 1)) (D n (s' n)) (D n (s' n + 1)))

/-- Unfolding lemma for `EnhancedCoversOn`. -/
theorem enhancedCoversOn_iff {Γ : Type} (K : Set ℕ) (LU LD : ℕ → ℕ)
    (U D : ℕ → ℕ → Γ) (eU eD : ℕ → ℕ → ℕ)
    (Q : Γ → Γ → Prop) (P : Γ → Γ → Γ → Γ → Prop) :
    EnhancedCoversOn K LU LD U D eU eD Q P ↔
      ∀ s : ℕ → ℕ, (∀ n ∈ K, s n < LU n) →
        ∃ s' : ℕ → ℕ, (∀ n ∈ K, s' n < LD n) ∧
          AsympEqOn K (fun n ↦ eU n (s n)) (fun n ↦ eD n (s' n)) ∧
          (∀ n ∈ K, Q (U n (s n)) (D n (s' n))) ∧
          (∀ n ∈ K, (s n = 0 ↔ s' n = 0) ∧ (s n + 1 = LU n ↔ s' n + 1 = LD n)) ∧
          AsympEqOn {n ∈ K | s n + 1 < LU n}
            (fun n ↦ eU n (s n + 1)) (fun n ↦ eD n (s' n + 1)) ∧
          (∀ n ∈ K, s n + 1 < LU n →
            P (U n (s n)) (U n (s n + 1)) (D n (s' n)) (D n (s' n + 1))) :=
  Iff.rfl

/-- **Soundness of `EnhancedCoversOn`**: under uniform row-length bounds and asymptotic
independence of `eD` on `K`, at least one frame `n ∈ K` has matching upper/lower row lengths and
satisfies both `Q` pointwise and `P` on every adjacent `2 × 2` window. -/
theorem exists_good_of_enhancedCoversOn {Γ : Type} {K : Set ℕ} {M : ℕ} {LU LD : ℕ → ℕ}
    {U D : ℕ → ℕ → Γ} {eU eD : ℕ → ℕ → ℕ} {Q : Γ → Γ → Prop} {P : Γ → Γ → Γ → Γ → Prop}
    (hK : K.Infinite)
    (hLU : ∀ n ∈ K, 1 ≤ LU n ∧ LU n ≤ M)
    (_hLD : ∀ n ∈ K, 1 ≤ LD n ∧ LD n ≤ M)
    (hIndep : IsAsympIndepOn K LD eD)
    (hCov : EnhancedCoversOn K LU LD U D eU eD Q P) :
    ∃ n ∈ K, LU n = LD n ∧
      (∀ j < LU n, Q (U n j) (D n j)) ∧
      (∀ j, j + 1 < LU n → P (U n j) (U n (j + 1)) (D n j) (D n (j + 1))) := by
  by_contra hno
  push Not at hno
  have hMpos : 1 ≤ M := by
    obtain ⟨n₀, hn₀⟩ := hK.nonempty
    have := hLU n₀ hn₀
    omega
  let s : Fin M → ℕ → ℕ := fun j n ↦ min j.1 (LU n - 1)
  have hs_lt : ∀ j : Fin M, ∀ n ∈ K, s j n < LU n := fun j n hn ↦ by
    have := (hLU n hn).1; dsimp only [s]; omega
  have hex : ∀ j : Fin M, ∃ s' : ℕ → ℕ, (∀ n ∈ K, s' n < LD n) ∧
      AsympEqOn K (fun n ↦ eU n (s j n)) (fun n ↦ eD n (s' n)) ∧
      (∀ n ∈ K, Q (U n (s j n)) (D n (s' n))) ∧
      (∀ n ∈ K, (s j n = 0 ↔ s' n = 0) ∧ (s j n + 1 = LU n ↔ s' n + 1 = LD n)) ∧
      AsympEqOn {n ∈ K | s j n + 1 < LU n}
        (fun n ↦ eU n (s j n + 1)) (fun n ↦ eD n (s' n + 1)) ∧
      (∀ n ∈ K, s j n + 1 < LU n →
        P (U n (s j n)) (U n (s j n + 1)) (D n (s' n)) (D n (s' n + 1))) :=
    fun j ↦ hCov (s j) (hs_lt j)
  choose s' hs'_lt hs'_eq hs'_Q hs'_end hs'_nextEq hs'_P using hex
  have hbad : ∀ n (hn : n ∈ K), ∃ j : Fin M, ∃ _ : j.1 + 1 < LU n,
      s' ⟨j.1 + 1, by have := (hLU n hn).2; omega⟩ n ≠ s' j n + 1 := by
    intro n hn
    by_contra hgood
    push Not at hgood
    have hs'_id : ∀ j : ℕ, (hj : j < LU n) → s' ⟨j, by have := (hLU n hn).2; omega⟩ n = j := by
      intro j hj
      induction j with
      | zero =>
        have h0 : s ⟨0, by omega⟩ n = 0 := by simp [s]
        exact (hs'_end ⟨0, by omega⟩ n hn).1.1 h0
      | succ j ih =>
        have hlt : j + 1 < LU n := hj
        have hstep := hgood ⟨j, by have := (hLU n hn).2; omega⟩ hlt
        rw [hstep, ih (by omega)]
    have hLU_eq_LD : LU n = LD n := by
      have hlast : LU n - 1 < M := by have := (hLU n hn).2; omega
      have hs_last : s ⟨LU n - 1, hlast⟩ n + 1 = LU n := by
        have := (hLU n hn).1; simp [s]; omega
      have h1 := (hs'_end ⟨LU n - 1, hlast⟩ n hn).2.1 hs_last
      have h2 := hs'_id (LU n - 1) (by have := (hLU n hn).1; omega)
      have := (hLU n hn).1
      omega
    have hQall : ∀ j < LU n, Q (U n j) (D n j) := by
      intro j hj
      have hjM : j < M := by have := (hLU n hn).2; omega
      have hq := hs'_Q ⟨j, hjM⟩ n hn
      have hsj : s ⟨j, hjM⟩ n = j := by simp [s]; omega
      rw [hsj, hs'_id j hj] at hq
      exact hq
    have hPall : ∀ j, j + 1 < LU n → P (U n j) (U n (j + 1)) (D n j) (D n (j + 1)) := by
      intro j hj
      have hjM : j < M := by have := (hLU n hn).2; omega
      have hsj : s ⟨j, hjM⟩ n = j := by simp [s]; omega
      have hp := hs'_P ⟨j, hjM⟩ n hn (by omega)
      rw [hsj, hs'_id j (by omega)] at hp
      exact hp
    obtain ⟨j, hj, hnotP⟩ := hno n hn hLU_eq_LD hQall
    exact hnotP (hPall j hj)
  have hbad_all : ∀ n : ℕ, ∃ j : Fin M,
      ∀ hn : n ∈ K, ∃ _ : j.1 + 1 < LU n,
        s' ⟨j.1 + 1, by have := (hLU n hn).2; omega⟩ n ≠ s' j n + 1 := by
    intro n
    by_cases hn : n ∈ K
    · obtain ⟨j, hj1, hj2⟩ := hbad n hn
      exact ⟨j, fun _ ↦ ⟨hj1, hj2⟩⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ absurd h hn⟩
  choose jb hjb using hbad_all
  let c₁ : ℕ → ℕ := fun n ↦ s' (jb n) n + 1
  let c₂ : ℕ → ℕ := fun n ↦
    if h : (jb n).1 + 1 < M then s' ⟨(jb n).1 + 1, h⟩ n else 0
  have hc_valid : ∀ n ∈ K, c₁ n < LD n ∧ c₂ n < LD n ∧ c₁ n ≠ c₂ n := by
    intro n hn
    obtain ⟨hjb_lt, hjb_ne⟩ := hjb n hn
    have hM1 : (jb n).1 + 1 < M := by have := (hLU n hn).2; omega
    have hsj : s (jb n) n = (jb n).1 := by simp [s]; omega
    have hne_end : s' (jb n) n + 1 ≠ LD n := by
      intro heq
      have := (hs'_end (jb n) n hn).2.2 heq
      omega
    have hlt1 : s' (jb n) n < LD n := hs'_lt (jb n) n hn
    have hc1_lt : c₁ n < LD n := by dsimp only [c₁]; omega
    have hc2_eq : c₂ n = s' ⟨(jb n).1 + 1, hM1⟩ n := by simp [c₂, hM1]
    have hc2_lt : c₂ n < LD n := by rw [hc2_eq]; exact hs'_lt _ n hn
    have hne12 : c₁ n ≠ c₂ n := by rw [hc2_eq]; exact hjb_ne.symm
    exact ⟨hc1_lt, hc2_lt, hne12⟩
  refine hIndep c₁ c₂ hc_valid ?_
  refine ⟨fun S hSK _ hS1 ↦ ?_, fun S hSK _ hS2 ↦ ?_⟩
  · obtain ⟨j, hSj⟩ := exists_unbOn_of_cover_fin (P := fun j : Fin M ↦ {n | jb n = j})
      (fun n _ ↦ ⟨jb n, rfl⟩) hS1
    have hSj_inf : (S ∩ {n | jb n = j}).Infinite := infinite_of_unbOn hSj
    obtain ⟨n₀, hn₀S, hn₀j⟩ := hSj_inf.nonempty
    have hM1 : j.1 + 1 < M := by
      have h1 := (hjb n₀ (hSK hn₀S)).1
      have h2 := (hLU n₀ (hSK hn₀S)).2
      have hj' : jb n₀ = j := hn₀j
      rw [hj'] at h1; omega
    have hsub_next : S ∩ {n | jb n = j} ⊆ {n ∈ K | s j n + 1 < LU n} := by
      rintro n ⟨hnS, hnj⟩
      have hnK := hSK hnS
      have h1 := (hjb n hnK).1
      have hj' : jb n = j := hnj
      rw [hj'] at h1
      have hsj : s j n = j.1 := by simp [s]; omega
      exact ⟨hnK, by omega⟩
    have hUnb_s'1 : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eD n (s' j n + 1)) := by
      intro m
      obtain ⟨n, ⟨hnS, hnj⟩, hle⟩ := hSj m
      have hj' : jb n = j := hnj
      exact ⟨n, ⟨hnS, hnj⟩, by simpa [c₁, hj'] using hle⟩
    have hUnb_u : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eU n (s j n + 1)) :=
      (hs'_nextEq j).2 _ hsub_next hSj_inf hUnb_s'1
    have hUnb_u' : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eU n (s ⟨j.1 + 1, hM1⟩ n)) := by
      intro m
      obtain ⟨n, hn, hle⟩ := hUnb_u m
      have h1 : s j n = j.1 := by
        have := (hjb n (hSK hn.1)).1
        have hj' : jb n = j := hn.2
        rw [hj'] at this; simp [s]; omega
      have h2 : s ⟨j.1 + 1, hM1⟩ n = j.1 + 1 := by
        have := (hjb n (hSK hn.1)).1
        have hj' : jb n = j := hn.2
        rw [hj'] at this; simp [s]; omega
      refine ⟨n, hn, ?_⟩
      dsimp only at hle ⊢
      rwa [h2, ← h1]
    have hUnb_s'2 : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eD n (s' ⟨j.1 + 1, hM1⟩ n)) :=
      (hs'_eq ⟨j.1 + 1, hM1⟩).1 _ (fun n hn ↦ hSK hn.1) hSj_inf hUnb_u'
    intro m
    obtain ⟨n, ⟨hnS, hnj⟩, hle⟩ := hUnb_s'2 m
    have hj' : jb n = j := hnj
    refine ⟨n, hnS, ?_⟩
    have hc2_eq : c₂ n = s' ⟨j.1 + 1, hM1⟩ n := by simp [c₂, hj', hM1]
    dsimp only at hle ⊢
    rwa [hc2_eq]
  · obtain ⟨j, hSj⟩ := exists_unbOn_of_cover_fin (P := fun j : Fin M ↦ {n | jb n = j})
      (fun n _ ↦ ⟨jb n, rfl⟩) hS2
    have hSj_inf : (S ∩ {n | jb n = j}).Infinite := infinite_of_unbOn hSj
    obtain ⟨n₀, hn₀S, hn₀j⟩ := hSj_inf.nonempty
    have hM1 : j.1 + 1 < M := by
      have h1 := (hjb n₀ (hSK hn₀S)).1
      have h2 := (hLU n₀ (hSK hn₀S)).2
      have hj' : jb n₀ = j := hn₀j
      rw [hj'] at h1; omega
    have hsub_next : S ∩ {n | jb n = j} ⊆ {n ∈ K | s j n + 1 < LU n} := by
      rintro n ⟨hnS, hnj⟩
      have hnK := hSK hnS
      have h1 := (hjb n hnK).1
      have hj' : jb n = j := hnj
      rw [hj'] at h1
      have hsj : s j n = j.1 := by simp [s]; omega
      exact ⟨hnK, by omega⟩
    have hUnb_s'2 : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eD n (s' ⟨j.1 + 1, hM1⟩ n)) := by
      intro m
      obtain ⟨n, ⟨hnS, hnj⟩, hle⟩ := hSj m
      have hj' : jb n = j := hnj
      have hc2_eq : c₂ n = s' ⟨j.1 + 1, hM1⟩ n := by simp [c₂, hj', hM1]
      refine ⟨n, ⟨hnS, hnj⟩, ?_⟩
      dsimp only at hle ⊢
      rwa [← hc2_eq]
    have hUnb_u' : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eU n (s ⟨j.1 + 1, hM1⟩ n)) :=
      (hs'_eq ⟨j.1 + 1, hM1⟩).2 _ (fun n hn ↦ hSK hn.1) hSj_inf hUnb_s'2
    have hUnb_u : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eU n (s j n + 1)) := by
      intro m
      obtain ⟨n, hn, hle⟩ := hUnb_u' m
      have h1 : s j n = j.1 := by
        have := (hjb n (hSK hn.1)).1
        have hj' : jb n = j := hn.2
        rw [hj'] at this; simp [s]; omega
      have h2 : s ⟨j.1 + 1, hM1⟩ n = j.1 + 1 := by
        have := (hjb n (hSK hn.1)).1
        have hj' : jb n = j := hn.2
        rw [hj'] at this; simp [s]; omega
      refine ⟨n, hn, ?_⟩
      dsimp only at hle ⊢
      rwa [h1, ← h2]
    have hUnb_s'1 : UnbOn (S ∩ {n | jb n = j}) (fun n ↦ eD n (s' j n + 1)) :=
      (hs'_nextEq j).1 _ hsub_next hSj_inf hUnb_u
    intro m
    obtain ⟨n, ⟨hnS, hnj⟩, hle⟩ := hUnb_s'1 m
    have hj' : jb n = j := hnj
    exact ⟨n, hnS, by simpa [c₁, hj'] using hle⟩

/-- **Completeness of `EnhancedCoversOn`**: if upper and lower rows on `K` have identical lengths,
identical block lengths, and satisfy `Q` and `P` everywhere on `K`, then `EnhancedCoversOn` holds
via the identity selector. -/
theorem enhancedCoversOn_of_eq {Γ : Type} {K : Set ℕ} {LU LD : ℕ → ℕ}
    {U D : ℕ → ℕ → Γ} {eU eD : ℕ → ℕ → ℕ} {Q : Γ → Γ → Prop} {P : Γ → Γ → Γ → Γ → Prop}
    (hLen : ∀ n ∈ K, LU n = LD n)
    (heEq : ∀ n ∈ K, ∀ j < LU n, eU n j = eD n j)
    (hQ : ∀ n ∈ K, ∀ j < LU n, Q (U n j) (D n j))
    (hP : ∀ n ∈ K, ∀ j, j + 1 < LU n → P (U n j) (U n (j + 1)) (D n j) (D n (j + 1))) :
    EnhancedCoversOn K LU LD U D eU eD Q P := by
  intro s hs
  refine ⟨s, fun n hn ↦ hLen n hn ▸ hs n hn, ?_, fun n hn ↦ hQ n hn (s n) (hs n hn),
    fun n hn ↦ ⟨Iff.rfl, by rw [hLen n hn]⟩, ?_, fun n hn hlt ↦ hP n hn (s n) hlt⟩
  · exact (AsympEqOn.refl K (fun n ↦ eU n (s n))).congr
      (fun _ _ ↦ rfl) (fun n hn ↦ heEq n hn (s n) (hs n hn))
  · exact (AsympEqOn.refl {n ∈ K | s n + 1 < LU n} (fun n ↦ eU n (s n + 1))).congr
      (fun _ _ ↦ rfl) (fun n hn ↦ heEq n hn.1 (s n + 1) hn.2)

/-! ### Position-set bridge to `HasUnbCountBetween` and `RowMatchSem` -/

/-- Elements of `E` whose immediately preceding marker in `M` belongs to `A`. -/
def afterInSet (E M A : Set ℕ) : Set ℕ :=
  {z | z ∈ E ∧ ∃ x ∈ A, x < z ∧ ∀ w ∈ M, x < w → z < w}

/-- Unfolding lemma for `afterInSet`. -/
theorem mem_afterInSet_iff {E M A : Set ℕ} {z : ℕ} :
    z ∈ afterInSet E M A ↔ z ∈ E ∧ ∃ x ∈ A, x < z ∧ ∀ w ∈ M, x < w → z < w :=
  Iff.rfl

/-- Exact characterization of `HasUnbCountBetween (afterInSet E M A) M` when `M` is infinite and
`A ⊆ M`: it holds iff the counts `|(x, y) ∩ E|` for consecutive `M`-pairs `(x, y)` with `x ∈ A`
are unbounded. -/
theorem hasUnbCountBetween_afterInSet_iff {E M A : Set ℕ}
    (hM : M.Infinite) (hAM : A ⊆ M) :
    HasUnbCountBetween (afterInSet E M A) M ↔
      ∀ m : ℕ, ∃ x ∈ A, ∃ y, ConsecIn M x y ∧
        m ≤ ((Finset.Ioo x y).filter
          (fun z ↦ @decide (z ∈ E) (Classical.propDecidable _))).card := by
  have hfilter_in : ∀ x y, ConsecIn M x y → x ∈ A →
      (Finset.Ioo x y).filter
        (fun z ↦ @decide (z ∈ afterInSet E M A) (Classical.propDecidable _)) =
      (Finset.Ioo x y).filter
        (fun z ↦ @decide (z ∈ E) (Classical.propDecidable _)) := by
    intro x y hxy hxA
    have hxy' := (consecIn_iff M x y).1 hxy
    ext z
    simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq, mem_afterInSet_iff]
    constructor
    · rintro ⟨hz, hzE, _⟩; exact ⟨hz, hzE⟩
    · rintro ⟨⟨hxz, hzy⟩, hzE⟩
      refine ⟨⟨hxz, hzy⟩, hzE, x, hxA, hxz, fun w hwM hxw ↦ ?_⟩
      by_contra hle
      have hwy : w < y ∨ y ≤ w := lt_or_ge w y
      rcases hwy with hlt | hge
      · exact hxy'.2.2.2 w hxw hlt hwM
      · omega
  have hfilter_out : ∀ x y, ConsecIn M x y → x ∉ A →
      (Finset.Ioo x y).filter
        (fun z ↦ @decide (z ∈ afterInSet E M A) (Classical.propDecidable _)) = ∅ := by
    intro x y hxy hxA
    have hxy' := (consecIn_iff M x y).1 hxy
    ext z
    simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq, mem_afterInSet_iff,
      Finset.notMem_empty, iff_false, not_and, not_exists]
    rintro ⟨hxz, hzy⟩ _ x' hx'A hx'z hno
    rcases lt_trichotomy x' x with hlt | rfl | hgt
    · have := hno x hxy'.1 hlt
      omega
    · exact hxA hx'A
    · have hlt_y : x' < y := lt_trans hx'z hzy
      exact hxy'.2.2.2 x' hgt hlt_y (hAM hx'A)
  rw [hasUnbCountBetween_iff]
  constructor
  · rintro ⟨_, hunb⟩ m
    obtain ⟨x, y, hxy, hcard⟩ := hunb (m + 1)
    by_cases hxA : x ∈ A
    · rw [hfilter_in x y hxy hxA] at hcard
      exact ⟨x, hxA, y, hxy, by omega⟩
    · rw [hfilter_out x y hxy hxA, Finset.card_empty] at hcard
      omega
  · intro hunb
    refine ⟨hM, fun m ↦ ?_⟩
    obtain ⟨x, hxA, y, hxy, hcard⟩ := hunb m
    refine ⟨x, y, hxy, ?_⟩
    rwa [hfilter_in x y hxy hxA]

/-- `S` selects exactly one element of `C` inside every consecutive frame `[f₁, f₂)` of `F`, and
contains no elements outside frames of `F`. -/
def IsSelectorInFrames (F C S : Set ℕ) : Prop :=
  S ⊆ C ∧
    (∀ z ∈ S, ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ z ∧ z < f₂) ∧
    (∀ f₁ f₂, ConsecIn F f₁ f₂ → ∃! z, f₁ ≤ z ∧ z < f₂ ∧ z ∈ S)

/-- Unfolding lemma for `IsSelectorInFrames`. -/
theorem isSelectorInFrames_iff (F C S : Set ℕ) :
    IsSelectorInFrames F C S ↔
      S ⊆ C ∧
        (∀ z ∈ S, ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ z ∧ z < f₂) ∧
        (∀ f₁ f₂, ConsecIn F f₁ f₂ → ∃! z, f₁ ≤ z ∧ z < f₂ ∧ z ∈ S) :=
  Iff.rfl

/-- `x` is the first element of `C` in its `F`-frame. -/
def IsFirstInFrame (F C : Set ℕ) (x : ℕ) : Prop :=
  ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ x ∧ x < f₂ ∧ x ∈ C ∧ ∀ z ∈ C, f₁ ≤ z → x ≤ z

/-- Unfolding lemma for `IsFirstInFrame`. -/
theorem isFirstInFrame_iff (F C : Set ℕ) (x : ℕ) :
    IsFirstInFrame F C x ↔
      ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ x ∧ x < f₂ ∧ x ∈ C ∧ ∀ z ∈ C, f₁ ≤ z → x ≤ z :=
  Iff.rfl

/-- `x` is the last element of `C` in its `F`-frame. -/
def IsLastInFrame (F C : Set ℕ) (x : ℕ) : Prop :=
  ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ x ∧ x < f₂ ∧ x ∈ C ∧ ∀ z ∈ C, z < f₂ → z ≤ x

/-- Unfolding lemma for `IsLastInFrame`. -/
theorem isLastInFrame_iff (F C : Set ℕ) (x : ℕ) :
    IsLastInFrame F C x ↔
      ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ x ∧ x < f₂ ∧ x ∈ C ∧ ∀ z ∈ C, z < f₂ → z ≤ x :=
  Iff.rfl

/-- `x'` is the immediate next element of `C` after `x` within the same `F`-frame. -/
def NextInFrame (F C : Set ℕ) (x x' : ℕ) : Prop :=
  ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ x ∧ x' < f₂ ∧ ConsecIn C x x'

/-- Unfolding lemma for `NextInFrame`. -/
theorem nextInFrame_iff (F C : Set ℕ) (x x' : ℕ) :
    NextInFrame F C x x' ↔
      ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ≤ x ∧ x' < f₂ ∧ ConsecIn C x x' :=
  Iff.rfl

/-- Restrict a selector `S` to frames starting in `F'`. -/
def restrictToFrames (F F' S : Set ℕ) : Set ℕ :=
  {z | z ∈ S ∧ ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ∈ F' ∧ f₁ ≤ z ∧ z < f₂}

/-- Unfolding lemma for `restrictToFrames`. -/
theorem mem_restrictToFrames_iff {F F' S : Set ℕ} {z : ℕ} :
    z ∈ restrictToFrames F F' S ↔
      z ∈ S ∧ ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧ f₁ ∈ F' ∧ f₁ ≤ z ∧ z < f₂ :=
  Iff.rfl

/-- Set-level asymptotic equivalence between the `MU`-gap sizes of `EU` after `S` and the `MD`-gap
sizes of `ED` after `S'` across all infinite frame subcollections `F' ⊆ F`. -/
def AsympEqSetSem (F MU EU S MD ED S' : Set ℕ) : Prop :=
  ∀ F' ⊆ F, F'.Infinite →
    (HasUnbCountBetween (afterInSet EU MU (restrictToFrames F F' S)) MU ↔
      HasUnbCountBetween (afterInSet ED MD (restrictToFrames F F' S')) MD)

/-- Unfolding lemma for `AsympEqSetSem`. -/
theorem asympEqSetSem_iff (F MU EU S MD ED S' : Set ℕ) :
    AsympEqSetSem F MU EU S MD ED S' ↔
      ∀ F' ⊆ F, F'.Infinite →
        (HasUnbCountBetween (afterInSet EU MU (restrictToFrames F F' S)) MU ↔
          HasUnbCountBetween (afterInSet ED MD (restrictToFrames F F' S')) MD) :=
  Iff.rfl

/-- Complete set-level `RowMatchSem` predicate directly translatable to `MSO+langU`. -/
def RowMatchSem {Γ : Type} (F CU CD MU MD EU ED : Set ℕ) (lblU lblD : Γ → Set ℕ)
    (Q : Γ → Γ → Prop) (P : Γ → Γ → Γ → Γ → Prop) : Prop :=
  (∀ S₁ S₂, IsSelectorInFrames F CD S₁ → IsSelectorInFrames F CD S₂ →
    (∀ z, ¬ (z ∈ S₁ ∧ z ∈ S₂)) → ¬ AsympEqSetSem F MD ED S₁ MD ED S₂) ∧
  (∀ S, IsSelectorInFrames F CU S →
    ∃ S', IsSelectorInFrames F CD S' ∧
      AsympEqSetSem F MU EU S MD ED S' ∧
      (∀ f₁ f₂, ConsecIn F f₁ f₂ →
        ∀ x ∈ S, f₁ ≤ x → x < f₂ → ∀ y ∈ S', f₁ ≤ y → y < f₂ →
          (∃ a b, x ∈ lblU a ∧ y ∈ lblD b ∧ Q a b) ∧
          (IsFirstInFrame F CU x ↔ IsFirstInFrame F CD y) ∧
          (IsLastInFrame F CU x ↔ IsLastInFrame F CD y)) ∧
      (∀ S_next S'_next,
        (∀ z, z ∈ S_next ↔ ∃ x ∈ S, NextInFrame F CU x z) →
        (∀ z, z ∈ S'_next ↔ ∃ y ∈ S', NextInFrame F CD y z) →
        AsympEqSetSem F MU EU S_next MD ED S'_next ∧
        (∀ f₁ f₂, ConsecIn F f₁ f₂ →
          ∀ x ∈ S, f₁ ≤ x → x < f₂ → ∀ x' ∈ S_next, NextInFrame F CU x x' →
          ∀ y ∈ S', f₁ ≤ y → y < f₂ → ∀ y' ∈ S'_next, NextInFrame F CD y y' →
            ∃ a₁ a₂ b₁ b₂,
              x ∈ lblU a₁ ∧ x' ∈ lblU a₂ ∧ y ∈ lblD b₁ ∧ y' ∈ lblD b₂ ∧ P a₁ a₂ b₁ b₂)))

/-- Unfolding lemma for `RowMatchSem`. -/
theorem rowMatchSem_iff {Γ : Type} (F CU CD MU MD EU ED : Set ℕ) (lblU lblD : Γ → Set ℕ)
    (Q : Γ → Γ → Prop) (P : Γ → Γ → Γ → Γ → Prop) :
    RowMatchSem F CU CD MU MD EU ED lblU lblD Q P ↔
      (∀ S₁ S₂, IsSelectorInFrames F CD S₁ → IsSelectorInFrames F CD S₂ →
        (∀ z, ¬ (z ∈ S₁ ∧ z ∈ S₂)) → ¬ AsympEqSetSem F MD ED S₁ MD ED S₂) ∧
      (∀ S, IsSelectorInFrames F CU S →
        ∃ S', IsSelectorInFrames F CD S' ∧
          AsympEqSetSem F MU EU S MD ED S' ∧
          (∀ f₁ f₂, ConsecIn F f₁ f₂ →
            ∀ x ∈ S, f₁ ≤ x → x < f₂ → ∀ y ∈ S', f₁ ≤ y → y < f₂ →
              (∃ a b, x ∈ lblU a ∧ y ∈ lblD b ∧ Q a b) ∧
              (IsFirstInFrame F CU x ↔ IsFirstInFrame F CD y) ∧
              (IsLastInFrame F CU x ↔ IsLastInFrame F CD y)) ∧
          (∀ S_next S'_next,
            (∀ z, z ∈ S_next ↔ ∃ x ∈ S, NextInFrame F CU x z) →
            (∀ z, z ∈ S'_next ↔ ∃ y ∈ S', NextInFrame F CD y z) →
            AsympEqSetSem F MU EU S_next MD ED S'_next ∧
            (∀ f₁ f₂, ConsecIn F f₁ f₂ →
              ∀ x ∈ S, f₁ ≤ x → x < f₂ → ∀ x' ∈ S_next, NextInFrame F CU x x' →
              ∀ y ∈ S', f₁ ≤ y → y < f₂ → ∀ y' ∈ S'_next, NextInFrame F CD y y' →
                ∃ a₁ a₂ b₁ b₂,
                  x ∈ lblU a₁ ∧ x' ∈ lblU a₂ ∧ y ∈ lblD b₁ ∧ y' ∈ lblD b₂ ∧ P a₁ a₂ b₁ b₂))) :=
  Iff.rfl

/-! ### Helper lemmas for frame enumeration and ordered cell slices -/

/-- The `n`-th element of an infinite set `F : Set ℕ` in strictly increasing order. -/
noncomputable def nthElem (F : Set ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ F) n

/-- `nthElem F` is strictly increasing when `F` is infinite. -/
theorem strictMono_nthElem {F : Set ℕ} (hF : F.Infinite) : StrictMono (nthElem F) :=
  Nat.nth_strictMono hF

/-- `nthElem F n ∈ F` when `F` is infinite. -/
theorem nthElem_mem {F : Set ℕ} (hF : F.Infinite) (n : ℕ) : nthElem F n ∈ F :=
  Nat.nth_mem_of_infinite hF n

/-- Every `x ∈ F` is equal to `nthElem F n` for some `n : ℕ` when `F` is infinite. -/
theorem exists_nthElem_eq {F : Set ℕ} (_hF : F.Infinite) {x : ℕ} (hx : x ∈ F) :
    ∃ n : ℕ, nthElem F n = x := by
  classical
  exact ⟨Nat.count (· ∈ F) x, Nat.nth_count hx⟩

/-- Consecutive elements of `F` are precisely `(nthElem F n, nthElem F (n + 1))`. -/
theorem consecIn_iff_nthElem {F : Set ℕ} (hF : F.Infinite) (x y : ℕ) :
    ConsecIn F x y ↔ ∃ n : ℕ, x = nthElem F n ∧ y = nthElem F (n + 1) := by
  constructor
  · intro hxy
    have hxy' := (consecIn_iff F x y).1 hxy
    obtain ⟨n, rfl⟩ := exists_nthElem_eq hF hxy'.1
    obtain ⟨m, rfl⟩ := exists_nthElem_eq hF hxy'.2.1
    have hlt : n < m := (strictMono_nthElem hF).lt_iff_lt.1 hxy'.2.2.1
    have hmeq : m = n + 1 := by
      by_contra hne
      exact hxy'.2.2.2 (nthElem F (n + 1))
        (strictMono_nthElem hF (Nat.lt_succ_self n))
        (strictMono_nthElem hF (show n + 1 < m by omega))
        (nthElem_mem hF (n + 1))
    exact ⟨n, rfl, by rw [hmeq]⟩
  · rintro ⟨n, rfl, rfl⟩
    rw [consecIn_iff]
    refine ⟨nthElem_mem hF n, nthElem_mem hF (n + 1),
      strictMono_nthElem hF (Nat.lt_succ_self n), fun z h1 h2 hz ↦ ?_⟩
    obtain ⟨k, rfl⟩ := exists_nthElem_eq hF hz
    have hk1 : n < k := (strictMono_nthElem hF).lt_iff_lt.1 h1
    have hk2 : k < n + 1 := (strictMono_nthElem hF).lt_iff_lt.1 h2
    omega

/-- The unique immediate successor of `x ∈ M` in an infinite set `M`. -/
noncomputable def nextInInf {M : Set ℕ} (hM : M.Infinite) (x : ℕ) : ℕ :=
  @Nat.find (fun n ↦ n ∈ M ∧ x < n) (fun _ ↦ Classical.propDecidable _) (hM.exists_gt x)

/-- `(x, nextInInf hM x)` is a consecutive pair in `M` when `x ∈ M`. -/
theorem consecIn_nextInInf {M : Set ℕ} (hM : M.Infinite) {x : ℕ} (hx : x ∈ M) :
    ConsecIn M x (nextInInf hM x) := by
  dsimp only [nextInInf]
  have hspec :=
    @Nat.find_spec (fun n ↦ n ∈ M ∧ x < n) (fun _ ↦ Classical.propDecidable _) (hM.exists_gt x)
  rw [consecIn_iff]
  exact ⟨hx, hspec.1, hspec.2, fun z hxz hzy hzM ↦
    @Nat.find_min (fun n ↦ n ∈ M ∧ x < n) (fun _ ↦ Classical.propDecidable _) (hM.exists_gt x) z
      hzy ⟨hzM, hxz⟩⟩

/-- Uniqueness of the immediate successor in `M`: `ConsecIn M x y → y = nextInInf hM x`. -/
theorem nextInInf_eq_of_consecIn {M : Set ℕ} (hM : M.Infinite) {x y : ℕ}
    (hxy : ConsecIn M x y) : y = nextInInf hM x := by
  have h1 := (consecIn_iff M x y).1 hxy
  have h2 := (consecIn_iff M x (nextInInf hM x)).1 (consecIn_nextInInf hM h1.1)
  rcases lt_trichotomy y (nextInInf hM x) with hlt | heq | hgt
  · exact absurd h1.2.1 (h2.2.2.2 y h1.2.2.1 hlt)
  · exact heq
  · exact absurd h2.2.1 (h1.2.2.2 (nextInInf hM x) h2.2.2.1 hgt)

/-- The finite slice `C ∩ [f₁, f₂)` as a `Finset ℕ`. -/
noncomputable def sliceFinset (C : Set ℕ) (f₁ f₂ : ℕ) : Finset ℕ :=
  (Finset.Ico f₁ f₂).filter (fun z ↦ @decide (z ∈ C) (Classical.propDecidable _))

/-- Membership in `sliceFinset`. -/
theorem mem_sliceFinset_iff {C : Set ℕ} {f₁ f₂ z : ℕ} :
    z ∈ sliceFinset C f₁ f₂ ↔ f₁ ≤ z ∧ z < f₂ ∧ z ∈ C := by
  simp [sliceFinset, Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq, and_assoc]

/-- Adjacent indices in the ordered enumeration of `sliceFinset C f₁ f₂` are consecutive in `C`. -/
theorem consecIn_orderEmbOfFin {C : Set ℕ} {f₁ f₂ : ℕ} {j : ℕ}
    (hj : j + 1 < (sliceFinset C f₁ f₂).card) :
    ConsecIn C ((sliceFinset C f₁ f₂).orderEmbOfFin rfl ⟨j, by omega⟩)
      ((sliceFinset C f₁ f₂).orderEmbOfFin rfl ⟨j + 1, hj⟩) := by
  set S := sliceFinset C f₁ f₂
  let e := S.orderEmbOfFin rfl
  have hmem1 := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem rfl ⟨j, by omega⟩)
  have hmem2 := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem rfl ⟨j + 1, hj⟩)
  rw [consecIn_iff]
  refine ⟨hmem1.2.2, hmem2.2.2, e.strictMono (show (⟨j, by omega⟩ : Fin S.card) < ⟨j + 1, hj⟩ from
    Nat.lt_succ_self j), fun z hz1 hz2 hzC ↦ ?_⟩
  have hzS : z ∈ S :=
    mem_sliceFinset_iff.2 ⟨le_trans hmem1.1 (le_of_lt hz1), lt_trans hz2 hmem2.2.1, hzC⟩
  have hrange := S.range_orderEmbOfFin rfl
  have hzrange : z ∈ Set.range e := by rw [hrange]; exact hzS
  obtain ⟨k, rfl⟩ := hzrange
  have hk1 : j < k.1 := e.strictMono.lt_iff_lt.1 hz1
  have hk2 : k.1 < j + 1 := e.strictMono.lt_iff_lt.1 hz2
  omega

/-- Boundedness of `sliceFinset C f₁ f₂` across all consecutive `F`-frames when
`¬ HasUnbCountBetween C F`. -/
theorem card_sliceFinset_bounded_of_not_unb {F C : Set ℕ} (hF : F.Infinite)
    (hnot : ¬ HasUnbCountBetween C F) :
    ∃ M : ℕ, ∀ f₁ f₂, ConsecIn F f₁ f₂ → (sliceFinset C f₁ f₂).card ≤ M := by
  rw [hasUnbCountBetween_iff] at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot hF
  refine ⟨B + 1, fun f₁ f₂ hcon ↦ ?_⟩
  have hlt := hB f₁ f₂ hcon
  have hsub : sliceFinset C f₁ f₂ ⊆
      insert f₁ ((Finset.Ioo f₁ f₂).filter
        (fun z ↦ @decide (z ∈ C) (Classical.propDecidable _))) := by
    intro z hz
    rw [mem_sliceFinset_iff] at hz
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq]
    by_cases heq : z = f₁
    · exact Or.inl heq
    · exact Or.inr ⟨⟨by omega, hz.2.1⟩, hz.2.2⟩
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  omega

end Papers.arxiv_2002_09393
