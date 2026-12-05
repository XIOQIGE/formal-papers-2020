module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2002_04282.GeneralizedSections

/-!
# Muchnik Self-Definability and Decidability of $\langle \mathbb{R}, +, <, 1 \rangle$-Definability

Counterexample on genuine carriers to literal equation `(6.4)` (`\label{eq:I-singular}`),
computable construction of the Muchnik self-definability sentence $\psi_n$ in
$\{+, <, 1, \mathcal{X}_n\}$ and its soundness and completeness (Proposition 6.6), and the
computable decision procedure for testing whether an
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable (Theorem 6.7), from Section 6.2 of Alexis Bès and
Christian Choffrut, *"Theories of real addition with and without a predicate for integers"*
(`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `literal_eq_I_singular_always_false`: compiling counterexample on genuine carriers to literal
  equation `(6.4)` (`\label{eq:I-singular}`).
- `muchnikSelfDefSentence`, `realize_muchnikSelfDefSentence_iff_isSmallDefinable`: computable
  Muchnik sentence $\psi_n$ and Proposition 6.6 (`\label{prop:autodef}`).
- `decideIsSmallDefinableOfLargeFormula`, `decideIsSmallDefinableOfLargeFormula_eq_true_iff`,
  `decidableIsSmallDefinableOfLargeFormula`, `decideIsSmallDefinableOfPureLargeFormula`,
  `decideIsSmallDefinableOfPureLargeFormula_eq_true_iff`,
  `decidableIsSmallDefinableOfPureLargeFormula`: computable decision procedures and Theorem 6.7
  (`\label{th:eff}`) for both `{+, <, 1, Z}` and literal `{+, <, Z}` formulas.

## Source correspondence

- Section 6.2 (`\label{ss:decidability}`):
  - Proposition 6.6 (`\label{prop:autodef}`, lines 1564–1614) $\leftrightarrow$
    `muchnikSelfDefSentence`, `realize_muchnikSelfDefSentence_iff_isSmallDefinable`
  - Theorem 6.7 (`\label{th:eff}`, lines 1616–1624) $\leftrightarrow$
    `decideIsSmallDefinableOfLargeFormula`, `decideIsSmallDefinableOfLargeFormula_eq_true_iff`,
    `decidableIsSmallDefinableOfLargeFormula`, `decideIsSmallDefinableOfPureLargeFormula`,
    `decideIsSmallDefinableOfPureLargeFormula_eq_true_iff`,
    `decidableIsSmallDefinableOfPureLargeFormula`
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Section 6.2.2: Counterexample for Equation `(6.4)` and Computable Sentence $\psi_n$ -/

/-- Counterexample to literal equation `(6.4)` (`\label{eq:I-singular}`, line 1582) in
`arXiv:2002.04282v1`:
(1) unguarded $\forall r \in \mathbb{R}\, \exists s \in (0, r)$ is false at $r = 0$;
(2) even after guarding $\forall r > 0$, unguarded $\forall q \in \mathbb{R}^I,\, |q| < s \to \dots$
without $q \ne 0$ is false at $q = 0$ ($y + z \in X \leftrightarrow y + z \notin X$);
(3) consequently, on $n = 1$ and $X = \mathbb{Z}$ (`intRealSet`), `intRealSet` is
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and not
$\langle \mathbb{R}, +, <, 1 \rangle$-definable, yet $\psi_1$ evaluated with literal `(6.4)` holds
on `intRealSet`. -/
theorem literal_eq_I_singular_always_false :
    (∀ {n : ℕ} (X : Set (Fin n → ℝ)) (I : Finset (Fin n)) (u : Fin I.card → ℝ)
        (y : {j : Fin n // j ∉ I} → ℝ),
      ¬ (∀ r : ℝ, ∃ s : ℝ, (0 < s ∧ s < r) ∧ ∀ q : Fin I.card → ℝ, ‖q‖ < s →
          ∃ z : Fin I.card → ℝ, z ∈ Metric.ball u r ∧ z + q ∈ Metric.ball u r ∧
            (mergeCoords I z y ∈ X ↔ mergeCoords I (z + q) y ∉ X))) ∧
    (∀ {n : ℕ} (X : Set (Fin n → ℝ)) (I : Finset (Fin n)) (u : Fin I.card → ℝ)
        (y : {j : Fin n // j ∉ I} → ℝ),
      ¬ (∀ r : ℝ, 0 < r → ∃ s : ℝ, (0 < s ∧ s < r) ∧ ∀ q : Fin I.card → ℝ, ‖q‖ < s →
          ∃ z : Fin I.card → ℝ, z ∈ Metric.ball u r ∧ z + q ∈ Metric.ball u r ∧
            (mergeCoords I z y ∈ X ↔ mergeCoords I (z + q) y ∉ X))) ∧
    (IsLargeDefinable intRealSet ∧ ¬ IsSmallDefinable intRealSet ∧
      ∀ I : Finset (Fin 1), ∀ y : {j : Fin 1 // j ∉ I} → ℝ,
        let litSing (u : Fin I.card → ℝ) : Prop :=
          ∀ r : ℝ, 0 < r → ∃ s : ℝ, (0 < s ∧ s < r) ∧ ∀ q : Fin I.card → ℝ, ‖q‖ < s →
            ∃ z : Fin I.card → ℝ, z ∈ Metric.ball u r ∧ z + q ∈ Metric.ball u r ∧
              (mergeCoords I z y ∈ intRealSet ↔ mergeCoords I (z + q) y ∉ intRealSet)
        (∃ M : ℝ, 0 < M ∧ ∀ u : Fin I.card → ℝ, litSing u → ‖u‖ < M) ∧
          (∃ m : ℝ, 0 < m ∧ ∀ u u' : Fin I.card → ℝ,
            u ≠ u' ∧ litSing u ∧ litSing u' → m < ‖u - u'‖)) := by
  have h1 : ∀ {n : ℕ} (X : Set (Fin n → ℝ)) (I : Finset (Fin n)) (u : Fin I.card → ℝ)
      (y : {j : Fin n // j ∉ I} → ℝ),
      ¬ (∀ r : ℝ, ∃ s : ℝ, (0 < s ∧ s < r) ∧ ∀ q : Fin I.card → ℝ, ‖q‖ < s →
          ∃ z : Fin I.card → ℝ, z ∈ Metric.ball u r ∧ z + q ∈ Metric.ball u r ∧
            (mergeCoords I z y ∈ X ↔ mergeCoords I (z + q) y ∉ X)) := by
    intro n X I u y h
    rcases h 0 with ⟨s, ⟨hs0, hsr⟩, _⟩
    linarith
  have h2 : ∀ {n : ℕ} (X : Set (Fin n → ℝ)) (I : Finset (Fin n)) (u : Fin I.card → ℝ)
      (y : {j : Fin n // j ∉ I} → ℝ),
      ¬ (∀ r : ℝ, 0 < r → ∃ s : ℝ, (0 < s ∧ s < r) ∧ ∀ q : Fin I.card → ℝ, ‖q‖ < s →
          ∃ z : Fin I.card → ℝ, z ∈ Metric.ball u r ∧ z + q ∈ Metric.ball u r ∧
            (mergeCoords I z y ∈ X ↔ mergeCoords I (z + q) y ∉ X)) := by
    intro n X I u y h
    rcases h 1 zero_lt_one with ⟨s, ⟨hs0, _⟩, hq⟩
    rcases hq 0 (by simpa using hs0) with ⟨z, _, _, hiff⟩
    rw [add_zero] at hiff
    tauto
  refine ⟨h1, h2, isLargeDefinable_intRealSet, not_isSmallDefinable_intRealSet, fun I y ↦ ?_⟩
  exact ⟨⟨1, zero_lt_one, fun u hu ↦ (h2 intRealSet I u y hu).elim⟩,
    ⟨1, zero_lt_one, fun u _ ⟨_, hu, _⟩ ↦ (h2 intRealSet I u y hu).elim⟩⟩

private lemma finite_iff_bounded_and_separated {k : ℕ} {S : Set (Fin k → ℝ)} :
    S.Finite ↔
      (∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ‖u‖ < M) ∧
        (∃ m : ℝ, 0 < m ∧ ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → m < ‖u - u'‖) := by
  classical
  constructor
  · intro hfin
    let F : Finset (Fin k → ℝ) := hfin.toFinset
    have hBdd : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ S, ‖u‖ < M := by
      refine ⟨1 + ∑ u ∈ F, ‖u‖,
        lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ norm_nonneg u)),
        fun u hu ↦ ?_⟩
      have hle : ‖u‖ ≤ ∑ v ∈ F, ‖v‖ :=
        Finset.single_le_sum (fun v _ ↦ norm_nonneg v) (hfin.mem_toFinset.mpr hu)
      linarith
    have hSep : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → m < ‖u - u'‖ := by
      let D := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
      rcases D.eq_empty_or_nonempty with hD_emp | hD_ne
      · refine ⟨1, zero_lt_one, fun u hu u' hu' hne ↦ ?_⟩
        have hmem : (u, u') ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hu, hfin.mem_toFinset.mpr hu'⟩, hne⟩
        rw [hD_emp] at hmem; cases hmem
      · let d : ℝ := D.inf' hD_ne (fun p ↦ ‖p.1 - p.2‖)
        have hd_pos : 0 < d := (Finset.lt_inf'_iff hD_ne).mpr fun p hp ↦
          norm_sub_pos_iff.mpr (Finset.mem_filter.mp hp).2
        refine ⟨d / 2, half_pos hd_pos, fun u hu u' hu' hne ↦ ?_⟩
        have hmem : (u, u') ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hu, hfin.mem_toFinset.mpr hu'⟩, hne⟩
        have hle : d ≤ ‖u - u'‖ := Finset.inf'_le (fun p ↦ ‖p.1 - p.2‖) hmem
        linarith
    exact ⟨hBdd, hSep⟩
  · rintro ⟨⟨M, _hM, hBdd⟩, ⟨m, hm, hSep⟩⟩
    let B : ℤ := ⌊M / m⌋ + 1
    let box : Set ℤ := Set.Icc (-B) B
    have : Finite ↥box := (Set.finite_Icc (-B) B).to_subtype
    let φ : ↥S → Fin k → ↥box := fun x i ↦
      ⟨⌊x.1 i / m⌋, by
        have hxi : |x.1 i| < M :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x.1 i) (hBdd x.1 x.2)
        rcases abs_lt.mp hxi with ⟨hx1, hx2⟩
        have hdiv1 : -(M / m) < x.1 i / m := by
          rw [← neg_div]; exact div_lt_div_of_pos_right hx1 hm
        have hdiv2 : x.1 i / m < M / m := div_lt_div_of_pos_right hx2 hm
        have hBr : (M / m : ℝ) < (B : ℝ) := by
          dsimp [B]; push_cast; exact Int.lt_floor_add_one (M / m)
        have hlo : -B ≤ ⌊x.1 i / m⌋ := Int.le_floor.mpr (by push_cast; linarith)
        have hhi : ⌊x.1 i / m⌋ ≤ B := le_of_lt <| Int.cast_lt.mp <|
          lt_trans (lt_of_le_of_lt (Int.floor_le _) hdiv2) hBr
        exact ⟨hlo, hhi⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro x x' hEq
      by_contra hne
      have hne_val : x.1 ≠ x'.1 := fun h ↦ hne (Subtype.ext h)
      have hgt : m < ‖x.1 - x'.1‖ := hSep x.1 x.2 x'.1 x'.2 hne_val
      have hex_i : ∃ i : Fin k, m < |x.1 i - x'.1 i| := by
        by_contra hall; push Not at hall
        have hle : ‖x.1 - x'.1‖ ≤ m := (pi_norm_le_iff_of_nonneg (le_of_lt hm)).mpr fun i ↦ by
          simpa [Real.norm_eq_abs] using hall i
        linarith
      rcases hex_i with ⟨i, hi_gt⟩
      have hfl_eq : ⌊x.1 i / m⌋ = ⌊x'.1 i / m⌋ := congrArg Subtype.val (congr_fun hEq i)
      have h1 := Int.floor_le (x.1 i / m)
      have h2 := Int.lt_floor_add_one (x.1 i / m)
      have h3 := Int.floor_le (x'.1 i / m)
      have h4 := Int.lt_floor_add_one (x'.1 i / m)
      rw [hfl_eq] at h1 h2
      have hdiff_lt : |(x.1 i - x'.1 i) / m| < 1 := by
        rw [sub_div, abs_lt]
        exact ⟨by linarith, by linarith⟩
      rw [abs_div, abs_of_pos hm, div_lt_one hm] at hdiff_lt
      linarith
    have : Finite ↥S := Finite.of_injective φ hφ_inj
    exact Set.toFinite S

private def allBoolVecs : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allBoolVecs n).flatMap fun m ↦ [Fin.cons false m, Fin.cons true m]

private lemma mem_allBoolVecs : ∀ {n : ℕ} (m : Fin n → Bool), m ∈ allBoolVecs n
  | 0, m => by
      rw [Subsingleton.elim m Fin.elim0]
      exact List.mem_singleton_self _
  | n + 1, m => by
      rw [allBoolVecs, List.mem_flatMap]
      refine ⟨Fin.tail m, mem_allBoolVecs (Fin.tail m), ?_⟩
      cases hb : m 0 <;> simp [← hb, Fin.cons_self_tail]

private def forallFin {L : FirstOrder.Language} {α : Type*} {k : ℕ}
    (ψ : L.Formula (α ⊕ Fin k)) : L.Formula α :=
  (BoundedFormula.relabel id ψ).alls

private def existsFin {L : FirstOrder.Language} {α : Type*} {k : ℕ}
    (ψ : L.Formula (α ⊕ Fin k)) : L.Formula α :=
  (BoundedFormula.relabel id ψ).exs

private lemma realize_forallFin {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (ψ : L.Formula (α ⊕ Fin k)) (v : α → M) :
    (forallFin ψ).Realize v ↔ ∀ xs : Fin k → M, ψ.Realize (Sum.elim v xs) := by
  rw [forallFin, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_relabel, Function.comp_id,
    Formula.boundedFormula_realize_eq_realize]
  let e : Fin (k + 0) ≃ Fin k := (Fin.castOrderIso (Nat.add_zero k)).toEquiv
  refine ⟨fun h xs ↦ ?_, fun h xs ↦ ?_⟩
  · convert h (xs ∘ e) using 2
    ext x; rcases x with a | j
    · rfl
    · simp [e, Fin.castAdd]
  · convert h (xs ∘ Fin.castAdd 0)

private lemma realize_existsFin {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (ψ : L.Formula (α ⊕ Fin k)) (v : α → M) :
    (existsFin ψ).Realize v ↔ ∃ xs : Fin k → M, ψ.Realize (Sum.elim v xs) := by
  rw [existsFin, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_relabel, Function.comp_id,
    Formula.boundedFormula_realize_eq_realize]
  let e : Fin (k + 0) ≃ Fin k := (Fin.castOrderIso (Nat.add_zero k)).toEquiv
  refine ⟨fun ⟨xs, h⟩ ↦ ⟨xs ∘ Fin.castAdd 0, h⟩, fun ⟨xs, h⟩ ↦ ⟨xs ∘ e, ?_⟩⟩
  convert h using 2
  ext x; rcases x with a | j
  · rfl
  · simp [e, Fin.castAdd]

private def fListAnd {L : FirstOrder.Language} {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: rest => φ ⊓ fListAnd rest

private def fListOr {L : FirstOrder.Language} {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊥
  | φ :: rest => φ ⊔ fListOr rest

private lemma realize_fListAnd {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} (fs : List (L.Formula α)) (v : α → M) :
    (fListAnd fs).Realize v ↔ ∀ φ ∈ fs, φ.Realize v := by
  induction fs with
  | nil => simp [fListAnd]
  | cons φ rest ih => simp [fListAnd, ih]

private lemma realize_fListOr {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} (fs : List (L.Formula α)) (v : α → M) :
    (fListOr fs).Realize v ↔ ∃ φ ∈ fs, φ.Realize v := by
  induction fs with
  | nil => simp [fListOr]
  | cons φ rest ih => simp [fListOr, ih]

private lemma realize_fListAnd_map {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α β : Type*} (l : List β) (g : β → L.Formula α) (v : α → M) :
    (fListAnd (l.map g)).Realize v ↔ ∀ b ∈ l, (g b).Realize v := by
  rw [realize_fListAnd, List.forall_mem_map]

private lemma realize_fListOr_map {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α β : Type*} (l : List β) (g : β → L.Formula α) (v : α → M) :
    (fListOr (l.map g)).Realize v ↔ ∃ b ∈ l, (g b).Realize v := by
  simp [realize_fListOr]

private lemma orderEmbOfFin_symm {n : ℕ} (I : Finset (Fin n)) {i : Fin n} (hi : i ∈ I) :
    I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i :=
  orderIsoOfFin_symm_val I hi

private def tAdd {n : ℕ} {α : Type*} (t₁ t₂ : (relExpansionLang n).Term α) :
    (relExpansionLang n).Term α :=
  Functions.apply₂ (L := relExpansionLang n) SmallLangFunc.add t₁ t₂

private def fLt {n : ℕ} {α : Type*} (t₁ t₂ : (relExpansionLang n).Term α) :
    (relExpansionLang n).Formula α :=
  Relations.formula₂ (L := relExpansionLang n) (RelExpansionRel.lt (n := n)) t₁ t₂

private def fPos {n : ℕ} {α : Type*} (t : (relExpansionLang n).Term α) :
    (relExpansionLang n).Formula α := fLt t (tAdd t t)

private def fNeZero {n : ℕ} {α : Type*} (t : (relExpansionLang n).Term α) :
    (relExpansionLang n).Formula α := ∼(Term.equal (tAdd t t) t)

private def fAbsLt {n : ℕ} {α : Type*} (t r : (relExpansionLang n).Term α) :
    (relExpansionLang n).Formula α := fPos (tAdd t r) ⊓ fLt t r

private def fDistLt {n : ℕ} {α : Type*} (t₁ t₂ r : (relExpansionLang n).Term α) :
    (relExpansionLang n).Formula α := fLt t₂ (tAdd t₁ r) ⊓ fLt t₁ (tAdd t₂ r)

private def fDistGt {n : ℕ} {α : Type*} (t₁ t₂ r : (relExpansionLang n).Term α) :
    (relExpansionLang n).Formula α := fLt (tAdd t₂ r) t₁ ⊔ fLt (tAdd t₁ r) t₂

private lemma realize_tAdd {n : ℕ} (X : Set (Fin n → ℝ)) {α : Type*}
    (t₁ t₂ : (relExpansionLang n).Term α) (v : α → ℝ) :
    @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v (tAdd t₁ t₂) =
      @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₁ +
        @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₂ := rfl

private lemma realize_fLt {n : ℕ} (X : Set (Fin n → ℝ)) {α : Type*}
    (t₁ t₂ : (relExpansionLang n).Term α) (v : α → ℝ) :
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) α (fLt t₁ t₂) v ↔
      @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₁ <
        @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₂ := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [fLt, Formula.realize_rel₂]; rfl

private lemma realize_fPos {n : ℕ} (X : Set (Fin n → ℝ)) {α : Type*}
    (t : (relExpansionLang n).Term α) (v : α → ℝ) :
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) α (fPos t) v ↔
      0 < @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t := by
  rw [fPos, realize_fLt, realize_tAdd]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma realize_fNeZero {n : ℕ} (X : Set (Fin n → ℝ)) {α : Type*}
    (t : (relExpansionLang n).Term α) (v : α → ℝ) :
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) α (fNeZero t) v ↔
      @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t ≠ 0 := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [fNeZero, Formula.realize_not, Formula.realize_equal, realize_tAdd]
  exact ⟨fun h h0 ↦ h (by linarith), fun h heq ↦ h (by linarith)⟩

private lemma realize_fAbsLt {n : ℕ} (X : Set (Fin n → ℝ)) {α : Type*}
    (t r : (relExpansionLang n).Term α) (v : α → ℝ) :
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) α (fAbsLt t r) v ↔
      |@Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t| <
        @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v r := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [fAbsLt, Formula.realize_inf, realize_fPos, realize_tAdd, realize_fLt, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

private lemma realize_fDistLt {n : ℕ} (X : Set (Fin n → ℝ)) {α : Type*}
    (t₁ t₂ r : (relExpansionLang n).Term α) (v : α → ℝ) :
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) α (fDistLt t₁ t₂ r) v ↔
      |@Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₁ -
          @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₂| <
        @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v r := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [fDistLt, Formula.realize_inf, realize_fLt, realize_fLt, realize_tAdd, realize_tAdd, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma realize_fDistGt {n : ℕ} (X : Set (Fin n → ℝ)) {α : Type*}
    (t₁ t₂ r : (relExpansionLang n).Term α) (v : α → ℝ) :
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) α (fDistGt t₁ t₂ r) v ↔
      @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v r <
        |@Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₁ -
          @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) α v t₂| := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [fDistGt, Formula.realize_sup, realize_fLt, realize_fLt, realize_tAdd, realize_tAdd, lt_abs]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)⟩

/-- Repaired first-order formula $\mathrm{sing}_{n, I}(x, y, \mathcal{X}_n)$ (equation `(6.4)` with
guards $r > 0$ and $q \ne 0$) over free variables `Fin n ⊕ Fin n` representing `(x, y)`. -/
private def singMaskFormula {n : ℕ} (m : Fin n → Bool) :
    (relExpansionLang n).Formula (Fin n ⊕ Fin n) :=
  let idxI : List (Fin n) := (List.finRange n).filter fun i ↦ m i
  let Vz := (((((Fin n ⊕ Fin n) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin n) ⊕ Fin n)
  let tx_z (i : Fin n) : (relExpansionLang n).Term Vz :=
    .var (.inl (.inl (.inl (.inl (.inl i)))))
  let ty_z (i : Fin n) : (relExpansionLang n).Term Vz :=
    .var (.inl (.inl (.inl (.inl (.inr i)))))
  let tr_z : (relExpansionLang n).Term Vz := .var (.inl (.inl (.inl (.inr 0))))
  let tq_z (i : Fin n) : (relExpansionLang n).Term Vz := .var (.inl (.inr i))
  let tz_z (i : Fin n) : (relExpansionLang n).Term Vz := .var (.inr i)
  let inBallZ : (relExpansionLang n).Formula Vz :=
    fListAnd (idxI.map fun i ↦ fDistLt (tz_z i) (tx_z i) tr_z)
  let inBallZQ : (relExpansionLang n).Formula Vz :=
    fListAnd (idxI.map fun i ↦ fDistLt (tAdd (tz_z i) (tq_z i)) (tx_z i) tr_z)
  let memYZ : (relExpansionLang n).Formula Vz :=
    Relations.formula (L := relExpansionLang n) (RelExpansionRel.relX (n := n))
      (fun i ↦ if m i then tz_z i else ty_z i)
  let memYZQ : (relExpansionLang n).Formula Vz :=
    Relations.formula (L := relExpansionLang n) (RelExpansionRel.relX (n := n))
      (fun i ↦ if m i then tAdd (tz_z i) (tq_z i) else ty_z i)
  let bodyZ : (relExpansionLang n).Formula Vz :=
    inBallZ ⊓ (inBallZQ ⊓ (memYZ ⇔ ∼memYZQ))
  let Vq := ((((Fin n ⊕ Fin n) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin n)
  let ts_q : (relExpansionLang n).Term Vq := .var (.inl (.inr 0))
  let tq_q (i : Fin n) : (relExpansionLang n).Term Vq := .var (.inr i)
  let qNeZero : (relExpansionLang n).Formula Vq :=
    fListOr (idxI.map fun i ↦ fNeZero (tq_q i))
  let qNormLt : (relExpansionLang n).Formula Vq :=
    fListAnd (idxI.map fun i ↦ fAbsLt (tq_q i) ts_q)
  let bodyQ : (relExpansionLang n).Formula Vq :=
    (qNeZero ⊓ qNormLt) ⟹ existsFin bodyZ
  let Vs := (((Fin n ⊕ Fin n) ⊕ Fin 1) ⊕ Fin 1)
  let tr_s : (relExpansionLang n).Term Vs := .var (.inl (.inr 0))
  let ts_s : (relExpansionLang n).Term Vs := .var (.inr 0)
  let bodyS : (relExpansionLang n).Formula Vs :=
    (fPos ts_s ⊓ fLt ts_s tr_s) ⊓ forallFin bodyQ
  let Vr := ((Fin n ⊕ Fin n) ⊕ Fin 1)
  let tr_r : (relExpansionLang n).Term Vr := .var (.inr 0)
  forallFin (fPos tr_r ⟹ existsFin bodyS)

/-- Formula $\varphi_{n, I}(y)$ (equation `(6.5)`, `\label{eq:finitesing}`) expressing boundedness
and uniform separation of the $I$-singular points of the fiber frozen at $y$. -/
private def phiMaskFormula {n : ℕ} (m : Fin n → Bool) :
    (relExpansionLang n).Formula (Fin n) :=
  let idxI : List (Fin n) := (List.finRange n).filter fun i ↦ m i
  -- Conjunct 1: `∃ M > 0, ∀ x, sing(x, y) → ∀ i ∈ I, |x_i| < M`
  let V1x := (Fin n ⊕ Fin 1) ⊕ Fin n
  let tM_x : (relExpansionLang n).Term V1x := .var (.inl (.inr 0))
  let tx_1 (i : Fin n) : (relExpansionLang n).Term V1x := .var (.inr i)
  let sing_xy : (relExpansionLang n).Formula V1x :=
    (singMaskFormula m).relabel (Sum.elim Sum.inr (fun i ↦ .inl (.inl i)))
  let bddBodyX : (relExpansionLang n).Formula V1x :=
    sing_xy ⟹ fListAnd (idxI.map fun i ↦ fAbsLt (tx_1 i) tM_x)
  let V1M := Fin n ⊕ Fin 1
  let tM_1 : (relExpansionLang n).Term V1M := .var (.inr 0)
  let bddConj : (relExpansionLang n).Formula (Fin n) :=
    existsFin (fPos tM_1 ⊓ forallFin bddBodyX)
  -- Conjunct 2: uniform separation `∃ δ > 0` on distinct $I$-singular points
  let V2xx := ((Fin n ⊕ Fin 1) ⊕ Fin n) ⊕ Fin n
  let tδ_xx : (relExpansionLang n).Term V2xx := .var (.inl (.inl (.inr 0)))
  let tx_2 (i : Fin n) : (relExpansionLang n).Term V2xx := .var (.inl (.inr i))
  let tx'_2 (i : Fin n) : (relExpansionLang n).Term V2xx := .var (.inr i)
  let sing_x : (relExpansionLang n).Formula V2xx :=
    (singMaskFormula m).relabel (Sum.elim (fun i ↦ .inl (.inr i)) (fun i ↦ .inl (.inl (.inl i))))
  let sing_x' : (relExpansionLang n).Formula V2xx :=
    (singMaskFormula m).relabel (Sum.elim Sum.inr (fun i ↦ .inl (.inl (.inl i))))
  let neOnI : (relExpansionLang n).Formula V2xx :=
    fListOr (idxI.map fun i ↦ ∼(Term.equal (tx_2 i) (tx'_2 i)))
  let gtOnI : (relExpansionLang n).Formula V2xx :=
    fListOr (idxI.map fun i ↦ fDistGt (tx_2 i) (tx'_2 i) tδ_xx)
  let sepBodyXX : (relExpansionLang n).Formula V2xx :=
    (neOnI ⊓ (sing_x ⊓ sing_x')) ⟹ gtOnI
  let V2δ := Fin n ⊕ Fin 1
  let tδ_2 : (relExpansionLang n).Term V2δ := .var (.inr 0)
  let sepConj : (relExpansionLang n).Formula (Fin n) :=
    existsFin (fPos tδ_2 ⊓ forallFin (forallFin sepBodyXX))
  bddConj ⊓ sepConj

/-- The computable Muchnik self-definability sentence $\psi_n$ in `{+, <, 1, \mathcal{X}_n}`
(`(relExpansionLang n).Sentence`, Proposition 6.6 `\label{prop:autodef}`). -/
def muchnikSelfDefSentence (n : ℕ) : (relExpansionLang n).Sentence :=
  fListAnd ((allBoolVecs n).map fun m ↦
    forallFin ((phiMaskFormula m).relabel Sum.inr))

private lemma realize_singMaskFormula_iff {n : ℕ} (X : Set (Fin n → ℝ)) (m : Fin n → Bool)
    (x y : Fin n → ℝ) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ m i = true
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) _
      (singMaskFormula m) (Sum.elim x y) ↔
      IsUniformSmallShiftSingular
        (fiberOn X I (fun j ↦ y j.1))
        (fun k ↦ x (I.orderIsoOfFin rfl k).1) := by
  intro I
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  let e := I.orderIsoOfFin rfl
  let resI (v : Fin n → ℝ) : Fin I.card → ℝ := fun k ↦ v (e k).1
  let liftI (u : Fin I.card → ℝ) : Fin n → ℝ := mergeCoords I u 0
  have hres_lift (u : Fin I.card → ℝ) : resI (liftI u) = u := res_mergeCoords I u 0
  have hmemI (i : Fin n) : i ∈ (List.finRange n).filter (fun i ↦ m i) ↔ i ∈ I := by
    simp [I]
  have hmerge_eq (v : Fin n → ℝ) :
      (fun i : Fin n ↦ if m i then v i else y i) =
        mergeCoords I (resI v) (fun j ↦ y j.1) := by
    ext i
    by_cases hi : i ∈ I
    · have hmi : m i = true := (Finset.mem_filter.mp hi).2
      simp only [hmi, ↓reduceIte, mergeCoords_apply_mem I _ _ hi]
      exact (congrArg v (orderIsoOfFin_symm_val I hi)).symm
    · have hmi : m i = false := Bool.eq_false_iff.mpr fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [hmi, hi]
  have hne_iff (q : Fin n → ℝ) :
      (∃ i : Fin n, m i = true ∧ q i ≠ 0) ↔ resI q ≠ 0 := by
    rw [ne_eq, funext_iff, not_forall]
    constructor
    · rintro ⟨i, hmi, hqi⟩
      have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩
      refine ⟨e.symm ⟨i, hi⟩, ?_⟩
      dsimp [resI, e]
      rwa [orderEmbOfFin_symm I hi]
    · rintro ⟨k, hk⟩
      exact ⟨(e k).1, (Finset.mem_filter.mp (e k).2).2, hk⟩
  have hnorm_lt_iff {s : ℝ} (hs : 0 < s) (q : Fin n → ℝ) :
      (∀ i : Fin n, m i = true → |q i| < s) ↔ ‖resI q‖ < s := by
    rw [pi_norm_lt_iff hs]
    constructor
    · intro h k
      rw [Real.norm_eq_abs]
      exact h (e k).1 (Finset.mem_filter.mp (e k).2).2
    · intro h i hmi
      have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩
      have hk := h (e.symm ⟨i, hi⟩)
      rw [Real.norm_eq_abs] at hk
      dsimp [resI, e] at hk
      rwa [orderEmbOfFin_symm I hi] at hk
  have hball_iff {r : ℝ} (hr : 0 < r) (w : Fin n → ℝ) :
      (∀ i : Fin n, m i = true → |w i - x i| < r) ↔ resI w ∈ Metric.ball (resI x) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hnorm_lt_iff hr (w - x)
  dsimp only [singMaskFormula]
  simp only [realize_forallFin, Formula.realize_imp, realize_fPos, realize_existsFin,
    Formula.realize_inf, realize_fLt, realize_fListAnd_map, realize_fListOr_map,
    hmemI, realize_fNeZero, realize_fAbsLt, realize_fDistLt, Formula.realize_iff,
    Formula.realize_not, Formula.realize_rel, apply_ite (Term.realize _), realize_tAdd,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  change (∀ r : Fin 1 → ℝ, 0 < r 0 → ∃ s : Fin 1 → ℝ, (0 < s 0 ∧ s 0 < r 0) ∧
    ∀ q : Fin n → ℝ, (∃ i ∈ I, q i ≠ 0) ∧ (∀ i ∈ I, |q i| < s 0) →
      ∃ z : Fin n → ℝ, (∀ i ∈ I, |z i - x i| < r 0) ∧
        (∀ i ∈ I, |z i + q i - x i| < r 0) ∧
        ((fun i ↦ if m i = true then z i else y i) ∈ X ↔
          (fun i ↦ if m i = true then z i + q i else y i) ∉ X)) ↔ _
  rw [isUniformSmallShiftSingular_iff]
  constructor
  · intro h r hr
    rcases h (fun _ ↦ r) hr with ⟨s, ⟨hs0, _⟩, hq⟩
    refine ⟨s 0, hs0, fun v hv_ne hv_lt ↦ ?_⟩
    have hq_ne : ∃ i ∈ I, liftI v i ≠ 0 := by
      rcases (hne_iff (liftI v)).mpr (by rwa [hres_lift]) with ⟨i, hmi, hne⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩, hne⟩
    have hq_lt : ∀ i ∈ I, |liftI v i| < s 0 := fun i hi ↦
      (hnorm_lt_iff hs0 (liftI v)).mpr (by rwa [hres_lift]) i (Finset.mem_filter.mp hi).2
    rcases hq (liftI v) ⟨hq_ne, hq_lt⟩ with ⟨z, hz1, hz2, hsep⟩
    have hz_ball : resI z ∈ Metric.ball (resI x) r :=
      (hball_iff hr z).mp fun i hmi ↦ hz1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩)
    have hzq_ball : resI z + v ∈ Metric.ball (resI x) r := by
      have hzq : resI (z + liftI v) = resI z + v := by
        change resI z + resI (liftI v) = resI z + v
        rw [hres_lift]
      rw [← hzq]
      exact (hball_iff hr (z + liftI v)).mp fun i hmi ↦
        hz2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩)
    rw [hmerge_eq z] at hsep
    have hmerge2 : (fun i ↦ if m i = true then z i + liftI v i else y i) =
        mergeCoords I (resI z + v) (fun j ↦ y j.1) := by
      convert hmerge_eq (z + liftI v) using 2
      change resI z + v = resI z + resI (liftI v)
      rw [hres_lift]
    rw [hmerge2] at hsep
    refine ⟨resI z + v, hzq_ball, resI z, hz_ball, rfl, ?_⟩
    simp only [mem_fiberOn_iff]
    tauto
  · intro h r hr
    rcases h (r 0) hr with ⟨s₀, hs₀, hv⟩
    let s : ℝ := min s₀ (r 0 / 2)
    have hs_pos : 0 < s := lt_min hs₀ (half_pos hr)
    have hs_lt : s < r 0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    refine ⟨fun _ ↦ s, ⟨hs_pos, hs_lt⟩, fun q ⟨hq_ne, hq_lt⟩ ↦ ?_⟩
    have hv_ne : resI q ≠ 0 := by
      rcases hq_ne with ⟨i, hi, hne⟩
      exact (hne_iff q).mp ⟨i, (Finset.mem_filter.mp hi).2, hne⟩
    have hv_lt : ‖resI q‖ < s₀ := lt_of_lt_of_le
      ((hnorm_lt_iff hs_pos q).mp fun i hmi ↦
        hq_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩))
      (min_le_left _ _)
    rcases hv (resI q) hv_ne hv_lt with ⟨_, hz'_ball, u₀, hu₀_ball, rfl, hsep⟩
    let z := liftI u₀
    have hres_z : resI z = u₀ := hres_lift u₀
    refine ⟨z, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · exact (hball_iff hr z).mpr (hres_z.symm ▸ hu₀_ball) i (Finset.mem_filter.mp hi).2
    · have hzq : resI (z + q) = u₀ + resI q := by
        change resI z + resI q = u₀ + resI q
        rw [hres_z]
      exact (hball_iff hr (z + q)).mpr (hzq.symm ▸ hz'_ball) i (Finset.mem_filter.mp hi).2
    · rw [hmerge_eq z]
      have hmerge2 : (fun i ↦ if m i = true then z i + q i else y i) =
          mergeCoords I (u₀ + resI q) (fun j ↦ y j.1) := by
        convert hmerge_eq (z + q) using 2
        change u₀ + resI q = resI z + resI q
        rw [hres_z]
      rw [hmerge2, hres_z]
      simp only [mem_fiberOn_iff] at hsep
      tauto

private lemma realize_phiMaskFormula_iff {n : ℕ} (X : Set (Fin n → ℝ)) (m : Fin n → Bool)
    (y : Fin n → ℝ) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ m i = true
    @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) _ (phiMaskFormula m) y ↔
      {u : Fin I.card → ℝ |
        IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ y j.1)) u}.Finite := by
  intro I
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  let e := I.orderIsoOfFin rfl
  let resI (v : Fin n → ℝ) : Fin I.card → ℝ := fun k ↦ v (e k).1
  let liftI (u : Fin I.card → ℝ) : Fin n → ℝ := mergeCoords I u 0
  have hres_lift (u : Fin I.card → ℝ) : resI (liftI u) = u := res_mergeCoords I u 0
  have hmemI (i : Fin n) : i ∈ (List.finRange n).filter (fun i ↦ m i) ↔ i ∈ I := by
    simp [I]
  have hnorm_lt_iff {M : ℝ} (hM : 0 < M) (x : Fin n → ℝ) :
      (∀ i ∈ I, |x i| < M) ↔ ‖resI x‖ < M := by
    rw [pi_norm_lt_iff hM]
    refine ⟨fun h k ↦ by rw [Real.norm_eq_abs]; exact h (e k).1 (e k).2, fun h i hi ↦ ?_⟩
    have hk := h (e.symm ⟨i, hi⟩)
    rw [Real.norm_eq_abs] at hk
    dsimp [resI, e] at hk
    rwa [orderEmbOfFin_symm I hi] at hk
  have hne_iff (x x' : Fin n → ℝ) :
      (∃ i ∈ I, x i ≠ x' i) ↔ resI x ≠ resI x' := by
    rw [ne_eq, funext_iff, not_forall]
    refine ⟨fun ⟨i, hi, hne⟩ ↦ ⟨e.symm ⟨i, hi⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨(e k).1, (e k).2, hk⟩⟩
    dsimp [resI, e]
    rwa [orderEmbOfFin_symm I hi]
  have hgt_iff {δ : ℝ} (hδ : 0 < δ) (x x' : Fin n → ℝ) :
      (∃ i ∈ I, δ < |x i - x' i|) ↔ δ < ‖resI x - resI x'‖ := by
    constructor
    · rintro ⟨i, hi, hlt⟩
      have hk := norm_le_pi_norm (resI x - resI x') (e.symm ⟨i, hi⟩)
      rw [Pi.sub_apply, Real.norm_eq_abs] at hk
      dsimp [resI, e] at hk
      rw [orderEmbOfFin_symm I hi] at hk
      exact lt_of_lt_of_le hlt hk
    · intro hlt
      by_contra hall; push Not at hall
      have hle : ‖resI x - resI x'‖ ≤ δ :=
        (pi_norm_le_iff_of_nonneg (le_of_lt hδ)).mpr fun k ↦ by
          simpa [Real.norm_eq_abs, resI] using hall (e k).1 (e k).2
      linarith
  rw [finite_iff_bounded_and_separated]
  dsimp only [phiMaskFormula]
  simp only [Formula.realize_inf, realize_existsFin, realize_fPos, realize_forallFin,
    Formula.realize_imp, Formula.realize_relabel, realize_fListAnd_map, realize_fListOr_map,
    hmemI, realize_fAbsLt, Formula.realize_not, Formula.realize_equal,
    realize_fDistGt, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have hrel1 (M : Fin 1 → ℝ) (x : Fin n → ℝ) :
      (Sum.elim (Sum.elim y M) x ∘ Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inl i))) =
        Sum.elim x y := by
    ext u; rcases u with i | i <;> rfl
  have hrel2 (δ : Fin 1 → ℝ) (x x' : Fin n → ℝ) :
      (Sum.elim (Sum.elim (Sum.elim y δ) x) x' ∘
        Sum.elim (fun i ↦ Sum.inl (Sum.inr i)) (fun i ↦ Sum.inl (Sum.inl (Sum.inl i)))) =
        Sum.elim x y := by
    ext u; rcases u with i | i <;> rfl
  have hrel3 (δ : Fin 1 → ℝ) (x x' : Fin n → ℝ) :
      (Sum.elim (Sum.elim (Sum.elim y δ) x) x' ∘
        Sum.elim Sum.inr (fun i ↦ Sum.inl (Sum.inl (Sum.inl i)))) =
        Sum.elim x' y := by
    ext u; rcases u with i | i <;> rfl
  simp only [hrel1, hrel2, hrel3, realize_singMaskFormula_iff X m]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨M, hM, hall⟩
      refine ⟨M 0, hM, fun u hu ↦ ?_⟩
      have hsing_u : IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ y j.1))
          (fun k ↦ liftI u (I.orderIsoOfFin rfl k).1) := by
        change IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ y j.1)) (resI (liftI u))
        rwa [hres_lift]
      have h := (hnorm_lt_iff hM (liftI u)).mp (hall (liftI u) hsing_u)
      rwa [hres_lift] at h
    · rintro ⟨M, hM, hall⟩
      exact ⟨fun _ ↦ M, hM, fun x hx ↦ (hnorm_lt_iff hM x).mpr (hall (resI x) hx)⟩
  · constructor
    · rintro ⟨δ, hδ, hall⟩
      refine ⟨δ 0, hδ, fun u hu u' hu' hne ↦ ?_⟩
      have hne' : ∃ i ∈ I, liftI u i ≠ liftI u' i :=
        (hne_iff (liftI u) (liftI u')).mpr (by rwa [hres_lift, hres_lift])
      have hsing_u : IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ y j.1))
          (fun k ↦ liftI u (I.orderIsoOfFin rfl k).1) := by
        change IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ y j.1)) (resI (liftI u))
        rwa [hres_lift]
      have hsing_u' : IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ y j.1))
          (fun k ↦ liftI u' (I.orderIsoOfFin rfl k).1) := by
        change IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ y j.1)) (resI (liftI u'))
        rwa [hres_lift]
      have hgt := (hgt_iff hδ (liftI u) (liftI u')).mp
        (hall (liftI u) (liftI u') ⟨hne', hsing_u, hsing_u'⟩)
      rwa [hres_lift, hres_lift] at hgt
    · rintro ⟨δ, hδ, hall⟩
      refine ⟨fun _ ↦ δ, hδ, fun x x' ⟨hne, hx, hx'⟩ ↦ ?_⟩
      exact (hgt_iff hδ x x').mpr (hall (resI x) hx (resI x') hx' ((hne_iff x x').mp hne))

/-- Proposition 6.6 (`\label{prop:autodef}`): for every $n \in \mathbb{N}$ and every
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq \mathbb{R}^n$,
$\langle \mathbb{R}, +, <, 1, X \rangle \models \psi_n$ if and only if $X$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem realize_muchnikSelfDefSentence_iff_isSmallDefinable {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) :
    @FirstOrder.Language.Sentence.Realize (relExpansionLang n) ℝ (relExpansionStructure X)
      (muchnikSelfDefSentence n) ↔ IsSmallDefinable X := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  have hSent : @Sentence.Realize (relExpansionLang n) ℝ (relExpansionStructure X)
      (muchnikSelfDefSentence n) ↔
      ∀ m : Fin n → Bool, ∀ y : Fin n → ℝ,
        @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) _
          (phiMaskFormula m) y := by
    rw [Sentence.Realize, muchnikSelfDefSentence, realize_fListAnd]
    have hr (v₀ : Empty → ℝ) (y : Fin n → ℝ) : (Sum.elim v₀ y ∘ Sum.inr) = y := by ext i; rfl
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      realize_forallFin, Formula.realize_relabel, hr]
    exact ⟨fun h m y ↦ h m (mem_allBoolVecs m) y, fun h m _ y ↦ h m y⟩
  rw [hSent]
  constructor
  · intro hAll
    refine (isSmallDefinable_iff_ratGenSections_finite_singularPoints hX).mpr fun Y hY ↦ ?_
    classical
    rcases isRatGenSection_iff_exists_finset.mp hY with ⟨S, q, rfl⟩
    let I : Finset (Fin n) := Finset.univ \ S
    rcases I.eq_empty_or_nonempty with hI_emp | hI_ne
    · have hS_univ : S = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hni
        have : i ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩
        rw [hI_emp] at this; exact Finset.notMem_empty i this
      have hSub : X ∩ {x : Fin n → ℝ | ∀ j ∈ S, x j = (q j : ℝ)} ⊆ {(fun j ↦ (q j : ℝ))} := by
        rintro x ⟨_, hx⟩
        rw [Set.mem_singleton_iff]; ext j; exact hx j (hS_univ ▸ Finset.mem_univ j)
      have hSmallY : IsSmallDefinable (X ∩ {x : Fin n → ℝ | ∀ j ∈ S, x j = (q j : ℝ)}) :=
        isSmallDefinable_of_finite_rat ((Set.finite_singleton _).subset hSub)
          fun x hx ↦ ⟨q, Set.mem_singleton_iff.mp (hSub hx)⟩
      exact hSmallY.finite_singularPoints
    · let m : Fin n → Bool := fun i ↦ decide (i ∈ I)
      have hI_eq : (Finset.univ.filter fun i ↦ m i = true) = I := by ext i; simp [m]
      have hPhi := (realize_phiMaskFormula_iff X m (fun i ↦ (q i : ℝ))).mp
        (hAll m (fun i ↦ (q i : ℝ)))
      have hFLarge : IsLargeDefinable
          (fiberOn X (Finset.univ.filter fun i ↦ m i = true) (fun j ↦ (q j.1 : ℝ))) :=
        isLargeDefinable_fiberOn_rat hX _ q
      have hSingEq : {u | IsUniformSmallShiftSingular
          (fiberOn X (Finset.univ.filter fun i ↦ m i = true) (fun j ↦ (q j.1 : ℝ))) u} =
          singularPoints
            (fiberOn X (Finset.univ.filter fun i ↦ m i = true) (fun j ↦ (q j.1 : ℝ))) := by
        ext u
        simp [mem_singularPoints_iff, hFLarge.isSingularPoint_iff_isUniformSmallShiftSingular]
      rw [hSingEq] at hPhi
      have hIm_ne : (Finset.univ.filter fun i ↦ m i = true).Nonempty := hI_eq.symm ▸ hI_ne
      have hBij := bijOn_mergeCoords_singularPoints X hIm_ne (fun j ↦ (q j.1 : ℝ))
      have hFinSec := hBij.finite_iff_finite.mp hPhi
      have hSetEq : X ∩ {x : Fin n → ℝ | ∀ j ∈ S, x j = (q j : ℝ)} =
          X ∩ {x : Fin n → ℝ |
            ∀ j : {j : Fin n // j ∉ Finset.univ.filter fun i ↦ m i = true},
              x j.1 = (q j.1 : ℝ)} := by
        ext x; simp [hI_eq, I]
      rwa [hSetEq]
  · intro hSmall
    by_contra hNotAll
    push Not at hNotAll
    rcases hNotAll with ⟨m, y₀, hy₀⟩
    let W : Set (Fin n → ℝ) :=
      {y | ¬ @Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) _
        (phiMaskFormula m) y}
    have hW_rel : IsRelExpansionDefinable X W :=
      isRelExpansionDefinable_iff.mpr ⟨∼(phiMaskFormula m), rfl⟩
    have hW_small : IsSmallDefinable W := hW_rel.isSmallDefinable hSmall
    rcases hW_small.exists_rat_mem ⟨y₀, hy₀⟩ with ⟨q, hqW⟩
    have hNotFin : ¬ {u | IsUniformSmallShiftSingular
        (fiberOn X (Finset.univ.filter fun i ↦ m i = true) (fun j ↦ (q j.1 : ℝ))) u}.Finite :=
      fun hfin ↦ hqW ((realize_phiMaskFormula_iff X m (fun i ↦ (q i : ℝ))).mpr hfin)
    set I := Finset.univ.filter fun i ↦ m i = true
    rcases I.eq_empty_or_nonempty with hI_emp | hI_ne
    · have hsub : Subsingleton (Fin I.card → ℝ) :=
        ⟨fun u v ↦ funext fun l ↦ absurd l.2 (by simp [hI_emp])⟩
      exact hNotFin (Set.toFinite _)
    · have hFLarge : IsLargeDefinable (fiberOn X I (fun j ↦ (q j.1 : ℝ))) :=
        isLargeDefinable_fiberOn_rat hX I q
      have hSingEq : {u | IsUniformSmallShiftSingular (fiberOn X I (fun j ↦ (q j.1 : ℝ))) u} =
          singularPoints (fiberOn X I (fun j ↦ (q j.1 : ℝ))) := by
        ext u
        simp [mem_singularPoints_iff, hFLarge.isSingularPoint_iff_isUniformSmallShiftSingular]
      rw [hSingEq] at hNotFin
      have hBij := bijOn_mergeCoords_singularPoints X hI_ne (fun j ↦ (q j.1 : ℝ))
      let Y := X ∩ {x : Fin n → ℝ | ∀ j : {j : Fin n // j ∉ I}, x j.1 = (q j.1 : ℝ)}
      have hY_gen : IsRatGenSection X Y := by
        refine isRatGenSection_iff_exists_finset.mpr ⟨Finset.univ \ I, q, ?_⟩
        ext x; simp [Y]
      have hY_fin : (singularPoints Y).Finite :=
        (isSmallDefinable_iff_ratGenSections_finite_singularPoints hX).mp hSmall Y hY_gen
      exact hNotFin (hBij.finite_iff_finite.mpr hY_fin)

/-! ### Section 6.2.3: Effective Decision Procedure (Theorem 6.7) -/

/-- Computable Boolean decision procedure testing whether the relation
$\{x \in \mathbb{R}^n \mid \varphi(x)\}$ defined by a `largeLang` formula $\varphi$ is definable in
$\langle \mathbb{R}, +, <, 1 \rangle$ (Theorem 6.7 `\label{th:eff}`). -/
def decideIsSmallDefinableOfLargeFormula {n : ℕ} (φ : largeLang.Formula (Fin n)) : Bool :=
  decideLargeSentence (substRelXSentenceToLarge φ (muchnikSelfDefSentence n))

/-- Theorem 6.7 (`\label{th:eff}`): `decideIsSmallDefinableOfLargeFormula φ = true` if and only if
the $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation
$\{x \in \mathbb{R}^n \mid \varphi(x)\}$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem decideIsSmallDefinableOfLargeFormula_eq_true_iff {n : ℕ}
    (φ : largeLang.Formula (Fin n)) :
    decideIsSmallDefinableOfLargeFormula φ = true ↔
      IsSmallDefinable (Set.ofPred (φ.Realize (M := ℝ))) := by
  have hLarge : IsLargeDefinable (Set.ofPred (φ.Realize (M := ℝ))) :=
    isLargeDefinable_iff.mpr ⟨φ, rfl⟩
  rw [decideIsSmallDefinableOfLargeFormula, decideLargeSentence_eq_true_iff,
    realize_substRelXSentenceToLarge, realize_muchnikSelfDefSentence_iff_isSmallDefinable hLarge]

/-- Computable `Decidable` instance for testing whether the relation defined by a `largeLang`
formula $\varphi$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable (Theorem 6.7 `\label{th:eff}`).
-/
def decidableIsSmallDefinableOfLargeFormula {n : ℕ} (φ : largeLang.Formula (Fin n)) :
    Decidable (IsSmallDefinable (Set.ofPred (φ.Realize (M := ℝ)))) :=
  decidable_of_iff (decideIsSmallDefinableOfLargeFormula φ = true)
    (decideIsSmallDefinableOfLargeFormula_eq_true_iff φ)

/-- Computable Boolean decision procedure for formulas in the literal signature
$\{+, <, \mathbb{Z}\}$ (`pureLargeLang`, without constant $1$) testing whether
$\{x \in \mathbb{R}^n \mid \varphi(x)\}$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable
(Theorem 6.7 `\label{th:eff}`). -/
def decideIsSmallDefinableOfPureLargeFormula {n : ℕ} (φ : pureLargeLang.Formula (Fin n)) : Bool :=
  decideIsSmallDefinableOfLargeFormula (pureLargeToLargeLHom.onFormula φ)

/-- Theorem 6.7 (`\label{th:eff}`) for the literal signature $\{+, <, \mathbb{Z}\}$
(`pureLargeLang`): `decideIsSmallDefinableOfPureLargeFormula φ = true` if and only if
$\{x \in \mathbb{R}^n \mid \varphi(x)\}$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem decideIsSmallDefinableOfPureLargeFormula_eq_true_iff {n : ℕ}
    (φ : pureLargeLang.Formula (Fin n)) :
    decideIsSmallDefinableOfPureLargeFormula φ = true ↔
      IsSmallDefinable (Set.ofPred (φ.Realize (M := ℝ))) := by
  rw [decideIsSmallDefinableOfPureLargeFormula, decideIsSmallDefinableOfLargeFormula_eq_true_iff]
  have hEq : Set.ofPred ((pureLargeToLargeLHom.onFormula φ).Realize (M := ℝ)) =
      Set.ofPred (φ.Realize (M := ℝ)) := by
    ext v
    exact LHom.realize_onFormula pureLargeToLargeLHom φ
  rw [hEq]

/-- Computable `Decidable` instance for testing whether the relation defined by a `pureLargeLang`
formula $\varphi$ in $\{+, <, \mathbb{Z}\}$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable
(Theorem 6.7 `\label{th:eff}`). -/
def decidableIsSmallDefinableOfPureLargeFormula {n : ℕ} (φ : pureLargeLang.Formula (Fin n)) :
    Decidable (IsSmallDefinable (Set.ofPred (φ.Realize (M := ℝ)))) :=
  decidable_of_iff (decideIsSmallDefinableOfPureLargeFormula φ = true)
    (decideIsSmallDefinableOfPureLargeFormula_eq_true_iff φ)

end Papers.arxiv_2002_04282
