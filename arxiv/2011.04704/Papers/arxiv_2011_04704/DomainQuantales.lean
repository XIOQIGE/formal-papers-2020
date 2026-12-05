module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johansen, Georg
   Struth, Krzysztof Ziemiánski, "Domain Semirings United", arXiv:2011.04704,
   https://arxiv.org/abs/2011.04704. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04704.Coincidence

import Mathlib.Order.GaloisConnection.Basic

/-!
# Domain Quantales (Section 5 of "Domain Semirings United")

This module formalizes Section 5 (*Domain Quantales*) of Uli Fahrenberg, Christian Johansen,
Georg Struth, and Krzysztof Ziemiánski, *Domain Semirings United* (`arXiv:2011.04704`).

## Main definitions and results

* `Papers.arxiv_2011_04704.IsDomainQuantale.domSetCompleteLattice` and
  `Papers.arxiv_2011_04704.IsDomainQuantale.domSetFrame`: in every domain quantale `(Q, d)`,
  the domain algebra `Q_d` is a complete distributive lattice (in fact a frame)
  (`main.tex:644-649`).
* `Papers.arxiv_2011_04704.IsDomainQuantale.dom_sSup_domSet`:
  $d(\bigvee_Q X) = \bigvee_{Q_d} d(X)$ (Lemma 5.2(1)).
* `Papers.arxiv_2011_04704.IsDomainQuantale.dom_sInf_le`:
  $d(\bigwedge X) \le \bigwedge d(X)$ (Lemma 5.2(2)).
* `Papers.arxiv_2011_04704.IsDomainQuantale.dom_mul_sInf`:
  $d(x)(\bigwedge Y) = \bigwedge d(x)Y$ for all nonempty $Y \subseteq Q$
  (Lemma 5.2(3)).
* `Papers.arxiv_2011_04704.BooleanQuantale.adjPredomain`,
  `Papers.arxiv_2011_04704.BooleanQuantale.adjPredomain_dAdj`, and
  `Papers.arxiv_2011_04704.BooleanQuantale.adjPredomain_isTestDioidWithPredomain`:
  $d(x) = \bigwedge \{p \in Q_1 \mid x \le p\top\}$ explicitly defines the unique predomain
  operation on every boolean quantale (`main.tex:650-657`).
-/

public section

namespace Papers.arxiv_2011_04704

universe u

section DomainQuantales

variable {Q : Type u} [UnitalQuantale Q] {d : Q → Q}

/-- In a domain quantale, `1 ⊓ sInf (Subtype.val '' S)` belongs to `Q_d` for every subset
`S ⊆ Q_d`. -/
theorem IsDomainQuantale.one_inf_sInf_mem_domSet (hd : IsDomainQuantale d) (S : Set (domSet d)) :
    1 ⊓ sInf (Subtype.val '' S) ∈ domSet d := by
  set y : Q := 1 ⊓ sInf (Subtype.val '' S)
  rw [mem_domSet]
  apply le_antisymm
  · refine le_inf (hd.dom_le_one y) (le_sInf ?_)
    rintro _ ⟨p, hpS, rfl⟩
    calc d y ≤ d p.1 := hd.dom_mono (inf_le_right.trans (sInf_le ⟨p, hpS, rfl⟩))
      _ = p.1 := mem_domSet.mp p.2
  · calc y ≤ d y * y := hd.le_dom_mul y
      _ ≤ d y * 1 := mul_le_mul' le_rfl inf_le_left
      _ = d y := mul_one (d y)

/-- In a domain quantale, the domain algebra `Q_d` is a `CompleteLattice` with
`sSup_{Q_d} S = d (sSup_Q S)` and `sInf_{Q_d} S = 1 ⊓ sInf_Q S` (`main.tex:611-613, 644-649`). -/
@[expose, instance_reducible]
def IsDomainQuantale.domSetCompleteLattice (hd : IsDomainQuantale d) :
    CompleteLattice (domSet d) where
  le p q := p.1 ≤ q.1
  lt p q := p.1 < q.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup p q := ⟨p.1 + q.1, hd.add_mem_domSet p.2 q.2⟩
  le_sup_left _ _ := le_self_add
  le_sup_right _ _ := le_add_self
  sup_le _ _ _ := add_le
  inf p q := ⟨p.1 * q.1, hd.mul_mem_domSet p.2 q.2⟩
  inf_le_left p q := by
    change p.1 * q.1 ≤ p.1
    calc p.1 * q.1 ≤ p.1 * 1 :=
          mul_le_mul' le_rfl (mem_subidentities.mp (hd.domSet_subset_subidentities q.2))
      _ = p.1 := mul_one p.1
  inf_le_right p q := by
    change p.1 * q.1 ≤ q.1
    calc p.1 * q.1 ≤ 1 * q.1 :=
          mul_le_mul' (mem_subidentities.mp (hd.domSet_subset_subidentities p.2)) le_rfl
      _ = q.1 := one_mul q.1
  le_inf r p q hrp hrq := by
    change r.1 ≤ p.1 * q.1
    calc r.1 = r.1 * r.1 := (hd.mul_self_of_mem_domSet r.2).symm
      _ ≤ p.1 * q.1 := mul_le_mul' hrp hrq
  top := ⟨1, hd.one_mem_domSet⟩
  le_top p := mem_subidentities.mp (hd.domSet_subset_subidentities p.2)
  bot := ⟨0, hd.zero_mem_domSet⟩
  bot_le p := zero_le' p.1
  sSup S := ⟨d (sSup (Subtype.val '' S)), hd.dom_mem_domSet _⟩
  isLUB_sSup S := by
    refine ⟨?_, ?_⟩
    · intro p hp
      change p.1 ≤ d (sSup (Subtype.val '' S))
      calc p.1 = d p.1 := (mem_domSet.mp p.2).symm
        _ ≤ d (sSup (Subtype.val '' S)) := hd.dom_mono (le_sSup ⟨p, hp, rfl⟩)
    · intro q hq
      change d (sSup (Subtype.val '' S)) ≤ q.1
      calc d (sSup (Subtype.val '' S)) ≤ d q.1 :=
            hd.dom_mono (sSup_le fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hq hp)
        _ = q.1 := mem_domSet.mp q.2
  sInf S := ⟨1 ⊓ sInf (Subtype.val '' S), hd.one_inf_sInf_mem_domSet S⟩
  isGLB_sInf S := by
    refine ⟨?_, ?_⟩
    · intro p hp
      change 1 ⊓ sInf (Subtype.val '' S) ≤ p.1
      exact inf_le_right.trans (sInf_le ⟨p, hp, rfl⟩)
    · intro q hq
      change q.1 ≤ 1 ⊓ sInf (Subtype.val '' S)
      exact le_inf (mem_subidentities.mp (hd.domSet_subset_subidentities q.2))
        (le_sInf fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hq hp)

/-- The domain map viewed as a function `Q → domSet d`. -/
def IsDomainQuantale.domToDomSet (hd : IsDomainQuantale d) (x : Q) : domSet d :=
  ⟨d x, hd.dom_mem_domSet x⟩

/-- Underlying value of `domToDomSet`. -/
@[simp]
theorem IsDomainQuantale.domToDomSet_val (hd : IsDomainQuantale d) (x : Q) :
    (hd.domToDomSet x).1 = d x := by
  rfl

/-- Lemma 5.2(1) (`\label{P:d-props-quantale}`, `main.tex:603, 611-613`):
in every domain quantale, `d (⨆ X) = ⨆_{Q_d} d(X)`, where sups over `X` are taken in `Q`
and sups over `d(X)` are taken in `Q_d`. -/
theorem IsDomainQuantale.dom_sSup_domSet (hd : IsDomainQuantale d) (X : Set Q) :
    let _ : CompleteLattice (domSet d) := hd.domSetCompleteLattice
    hd.domToDomSet (sSup X) = sSup (hd.domToDomSet '' X) := by
  let _ : CompleteLattice (domSet d) := hd.domSetCompleteLattice
  exact hd.galoisConnection.l_sSup_eq_sSup_image

/-- Ambient-value form of Lemma 5.2(1): in every domain quantale,
`d (sSup X) = d (sSup (d '' X))`. -/
theorem IsDomainQuantale.dom_sSup_eq_dom_sSup_image (hd : IsDomainQuantale d) (X : Set Q) :
    d (sSup X) = d (sSup (d '' X)) := by
  have h := congrArg Subtype.val (hd.dom_sSup_domSet X)
  have himg : Subtype.val '' (hd.domToDomSet '' X) = d '' X := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hd.domToDomSet x, ⟨x, hx, rfl⟩, hd.domToDomSet_val x⟩
  change d (sSup X) = d (sSup (Subtype.val '' (hd.domToDomSet '' X))) at h
  rwa [himg] at h

/-- In a full domain quantale (e.g. a boolean domain quantale), `d` preserves suprema directly
in the ambient quantale `Q`: `d (sSup X) = sSup (d '' X)`. -/
theorem IsDomainQuantale.dom_sSup_of_full (hd : IsDomainQuantale d) (hfull : IsFullDioid Q)
    (X : Set Q) : d (sSup X) = sSup (d '' X) := by
  have hEq : domSet d = subidentities Q := (hd.isFullDioid_iff.mp hfull).2
  have hle1 : sSup (d '' X) ≤ 1 := sSup_le fun _ ⟨x, _, hx⟩ ↦ hx ▸ hd.dom_le_one x
  have hmem : sSup (d '' X) ∈ domSet d := hEq.symm ▸ mem_subidentities.mpr hle1
  rw [hd.dom_sSup_eq_dom_sSup_image X, mem_domSet.mp hmem]

/-- In every domain quantale, `Q_d` is an `Order.Frame`, hence a complete distributive lattice
(`main.tex:644-649`). -/
@[instance_reducible]
def IsDomainQuantale.domSetFrame (hd : IsDomainQuantale d) : Order.Frame (domSet d) :=
  let _ : CompleteLattice (domSet d) := hd.domSetCompleteLattice
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a S ↦ by
        change a.1 * d (sSup (Subtype.val '' S)) ≤ (⨆ b ∈ S, a ⊓ b).1
        rw [← hd.dom_mul_of_mem_domSet a.2, mul_sSup_distrib]
        have hle : (⨆ y ∈ Subtype.val '' S, a.1 * y) ≤ (⨆ b ∈ S, a ⊓ b).1 := by
          refine iSup₂_le ?_
          rintro _ ⟨b, hb, rfl⟩
          exact le_iSup₂_of_le (f := fun b (_ : b ∈ S) ↦ a ⊓ b) b hb le_rfl
        calc d (⨆ y ∈ Subtype.val '' S, a.1 * y)
            ≤ d (⨆ b ∈ S, a ⊓ b).1 := hd.dom_mono hle
          _ = (⨆ b ∈ S, a ⊓ b).1 := mem_domSet.mp (⨆ b ∈ S, a ⊓ b).2 }

/-- Lemma 5.2(2) (`\label{P:d-props-quantale}`, `main.tex:604, 614-616`):
in every domain quantale, `d (sInf X) ≤ sInf (d '' X)`. -/
theorem IsDomainQuantale.dom_sInf_le (hd : IsDomainQuantale d) (X : Set Q) :
    d (sInf X) ≤ sInf (d '' X) := by
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hd.dom_mono (sInf_le hx)

/-- Lemma 5.2(2) in `Q_d`: `d (sInf_Q X) ≤ sInf_{Q_d} (d '' X)`. -/
theorem IsDomainQuantale.dom_sInf_le_domSet (hd : IsDomainQuantale d) (X : Set Q) :
    let _ : CompleteLattice (domSet d) := hd.domSetCompleteLattice
    hd.domToDomSet (sInf X) ≤ sInf (hd.domToDomSet '' X) := by
  let _ : CompleteLattice (domSet d) := hd.domSetCompleteLattice
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hd.dom_mono (sInf_le hx)

/-- Lemma 5.2(3) (`\label{P:d-props-quantale}`, `main.tex:606, 617-628`):
in every domain quantale, `d x * sInf Y = sInf ((d x * ·) '' Y)` for every nonempty `Y ⊆ Q`. -/
theorem IsDomainQuantale.dom_mul_sInf (hd : IsDomainQuantale d) (x : Q) {Y : Set Q}
    (hY : Y.Nonempty) :
    d x * sInf Y = sInf ((fun y : Q ↦ d x * y) '' Y) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul' le_rfl (sInf_le hy)
  · obtain ⟨y₀, hy₀⟩ := hY
    set z : Q := sInf ((fun y : Q ↦ d x * y) '' Y)
    have hdz : d z ≤ d x := by
      calc d z ≤ d (d x * y₀) := hd.dom_mono (sInf_le ⟨y₀, hy₀, rfl⟩)
        _ = d x * d y₀ := hd.dom_mul_of_mem_domSet (hd.dom_mem_domSet x) y₀
        _ ≤ d x * 1 := mul_le_mul' le_rfl (hd.dom_le_one y₀)
        _ = d x := mul_one (d x)
    have hzY : z ≤ sInf Y := by
      refine le_sInf ?_
      intro y hy
      calc z ≤ d x * y := sInf_le ⟨y, hy, rfl⟩
        _ ≤ 1 * y := mul_le_mul' (hd.dom_le_one x) le_rfl
        _ = y := one_mul y
    calc z = d z * z := (hd.dom_mul_self z).symm
      _ ≤ d x * z := mul_le_mul' hdz le_rfl
      _ ≤ d x * sInf Y := mul_le_mul' le_rfl hzY

end DomainQuantales

section BooleanQuantalePredomain

variable {Q : Type u} [BooleanQuantale Q]

/-- The explicit adjunction-defined predomain on any boolean quantale (`main.tex:650-657`):
`d(x) = ⨅ {p ∈ Q₁ | x ≤ p * ⊤}`. -/
def BooleanQuantale.adjPredomain (x : Q) : Q :=
  sInf {p : Q | p ≤ 1 ∧ x ≤ p * ⊤}

/-- `adjPredomain x` is a subidentity for every `x : Q`. -/
theorem BooleanQuantale.adjPredomain_le_one (x : Q) :
    BooleanQuantale.adjPredomain x ≤ 1 :=
  sInf_le ⟨le_rfl, by rw [one_mul]; exact le_top⟩

/-- `adjPredomain` satisfies the domain adjunction `\eqref{eq:d-adj}` on `Q₁`
(`main.tex:650-657`). -/
theorem BooleanQuantale.adjPredomain_dAdj :
    SatisfiesDAdj (subidentities Q) (BooleanQuantale.adjPredomain (Q := Q)) := by
  rw [satisfiesDAdj_iff]
  intro x p hp
  have hp1 : p ≤ 1 := mem_subidentities.mp hp
  constructor
  · intro hle
    set S : Set Q := {q : Q | q ≤ 1 ∧ x ≤ q * ⊤}
    set p₀ : Q := sInf S
    have hp₀1 : p₀ ≤ 1 := BooleanQuantale.adjPredomain_le_one x
    have hS1 := isFullDioid_iff_isTestAlgebra_subidentities.mp (BooleanMonoid.isFullDioid Q)
    have hcompl_mul : ∀ q ∈ S, (1 ⊓ qᶜ) * x = 0 := by
      intro q hq
      have hqB : q ∈ subidentities Q := mem_subidentities.mpr hq.1
      have hxqx : x ≤ q * x := (testAlgebra_le_mul_iff_le_mul_top hS1 x hqB).mpr hq.2
      have h0 : testCompl hS1 q * x = 0 :=
        (testAlgebra_le_mul_iff_compl_mul_eq_zero hS1 x hqB).mp hxqx
      rwa [BooleanMonoid.testCompl_eq_one_inf_compl hqB] at h0
    have hsup_compl : 1 ⊓ p₀ᶜ = ⨆ q ∈ S, 1 ⊓ qᶜ := by
      change 1 ⊓ (sInf S)ᶜ = ⨆ q ∈ S, 1 ⊓ qᶜ
      rw [compl_sInf, inf_iSup₂_eq]
    have hp₀_zero : (1 ⊓ p₀ᶜ) * x = 0 := by
      classical
      rw [hsup_compl, Quantale.iSup_mul_distrib]
      apply le_zero_iff'.mp
      rw [zero_eq_bot]
      refine iSup_le fun q ↦ ?_
      by_cases hq : q ∈ S
      · rw [iSup_pos hq, hcompl_mul q hq, zero_eq_bot]
      · rw [iSup_neg hq, Quantale.bot_mul]
    have hp₀B : p₀ ∈ subidentities Q := mem_subidentities.mpr hp₀1
    have hxp₀ : x ≤ p₀ * ⊤ := by
      rw [← testAlgebra_le_mul_iff_le_mul_top hS1 x hp₀B,
        testAlgebra_le_mul_iff_compl_mul_eq_zero hS1 x hp₀B,
        BooleanMonoid.testCompl_eq_one_inf_compl hp₀B]
      exact hp₀_zero
    exact hxp₀.trans (mul_le_mul' hle le_rfl)
  · intro hx
    exact sInf_le ⟨hp1, hx⟩

/-- Explicit adjunction formula (`main.tex:652-657`): in every boolean quantale `Q`,
`adjPredomain` defines a test dioid with predomain `(Q, Q₁, adjPredomain)` and
`Q_{adjPredomain} = Q₁`. -/
theorem BooleanQuantale.adjPredomain_isTestDioidWithPredomain :
    IsTestDioidWithPredomain (subidentities Q) (BooleanQuantale.adjPredomain (Q := Q)) ∧
      domSet (BooleanQuantale.adjPredomain (Q := Q)) = subidentities Q := by
  have hS1 := isFullDioid_iff_isTestAlgebra_subidentities.mp (BooleanMonoid.isFullDioid Q)
  have hmem : ∀ x : Q, BooleanQuantale.adjPredomain x ∈ subidentities Q :=
    fun x ↦ mem_subidentities.mpr (BooleanQuantale.adjPredomain_le_one x)
  have hpre : IsTestDioidWithPredomain (subidentities Q) (BooleanQuantale.adjPredomain (Q := Q)) :=
    (testDioidWithPredomain_iff_dAdj hS1 hmem).mpr BooleanQuantale.adjPredomain_dAdj
  exact ⟨hpre, hpre.testAlgebra_eq_domSet_eq_range.1.symm⟩

/-- Uniqueness of predomain on a boolean quantale (`main.tex:650-655`): any map `d : Q → Q`
making `(Q, Q₁, d)` a test dioid with predomain (or satisfying `\eqref{eq:d-adj}` on `Q₁`) must
equal `adjPredomain`. -/
theorem BooleanQuantale.eq_adjPredomain_of_dAdj {d : Q → Q}
    (hadj : SatisfiesDAdj (subidentities Q) d) (x : Q) :
    d x = BooleanQuantale.adjPredomain x := by
  have h1 := satisfiesDAdj_iff.mp hadj
  have h2 := satisfiesDAdj_iff.mp (BooleanQuantale.adjPredomain_dAdj (Q := Q))
  have hdx1 : d x ∈ subidentities Q :=
    mem_subidentities.mpr ((h1 x 1 one_mem_subidentities).mpr (by rw [one_mul]; exact le_top))
  have hadj1 : BooleanQuantale.adjPredomain x ∈ subidentities Q :=
    mem_subidentities.mpr (BooleanQuantale.adjPredomain_le_one x)
  apply le_antisymm
  · rw [h1 x _ hadj1, ← h2 x _ hadj1]
  · rw [h2 x _ hdx1, ← h1 x _ hdx1]

end BooleanQuantalePredomain

end Papers.arxiv_2011_04704
