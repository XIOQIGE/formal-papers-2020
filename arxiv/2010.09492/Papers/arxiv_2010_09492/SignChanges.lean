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
public import Mathlib.Data.Set.Card

/-!
# Coefficient Sign Changes and Root Multiplicities over the Sign Hyperfield

This module formalizes the first half of Section 3.1 (Definition 3.1.1, Example 3.1.2, Lemma 3.1.3,
and Remark 3.1.4) of Ziqi Liu's preprint *Examples on the sharpness of an inequality about
multiplicities over hyperfields* (`arXiv:2010.09492v1`) under standard Lean axioms:

1. **Coefficient sign changes (`HyperPoly.IsSignChangeAt`, `HyperPoly.signChanges`)**: exact count
   of sign changes `σ(p)` in the coefficient sequence `c_n, ..., c_0` of a polynomial over
   `SignHyperfield`, its unbounded `Set.ncard` characterization (`signChanges_eq_ncard`), and
   evaluation on `T^7 - T^5 - T^4 + T^2 - 1` (`example_3_1_2`).
2. **Descartes identity over `𝕊` (`HyperPoly.mult_one_eq_signChanges`)**: proof that `mult 1 p =
   p.signChanges` for every polynomial `p` over `SignHyperfield` (Lemma 3.1.3).
3. **Scalar scaling and variable negation (`HyperPoly.smulPoly`, `HyperPoly.negVar`)**: invariance
   of root multiplicities under nonzero scalar multiplication (`mult_smulPoly`) and reduction of
   negative-root multiplicity `mult (-a) p` to `mult a (p(-T))` (`mult_neg_eq_mult_negVar`,
   `mult_negOne_eq_signChanges_negVar`, Remark 3.1.4).

## Main declarations

- `Papers.arxiv_2010_09492.HyperPoly.IsSignChangeAt`,
  `Papers.arxiv_2010_09492.HyperPoly.signChanges`,
  `Papers.arxiv_2010_09492.HyperPoly.signChanges_eq_ncard`: coefficient sign-change predicate and
  total sign-change count `σ(p)` (Definition 3.1.1).
- `Papers.arxiv_2010_09492.HyperPoly.example_3_1_2`: sign-change calculation `σ(p) = 3` (and
  `σ(p) ≠ 2`) for `p(T) = T^7 - T^5 - T^4 + T^2 - 1` (Example 3.1.2).
- `Papers.arxiv_2010_09492.HyperPoly.mult_one_eq_signChanges`: `mult 1 p = p.signChanges` over
  `SignHyperfield` (Lemma 3.1.3).
- `Papers.arxiv_2010_09492.HyperPoly.smulPoly`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_smulPoly`,
  `Papers.arxiv_2010_09492.HyperPoly.negVar`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_neg_eq_mult_negVar`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_negOne_eq_signChanges_negVar`: scalar scaling, variable
  negation `p(-T)`, and `mult (-1) p = p.negVar.signChanges` (Remark 3.1.4).

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`), Section 3.1:
  - `HyperPoly.signChanges`, `HyperPoly.signChanges_eq_ncard` (Definition 3.1.1).
  - `HyperPoly.example_3_1_2` (Example 3.1.2).
  - `HyperPoly.mult_one_eq_signChanges` (Lemma 3.1.3).
  - `HyperPoly.negVar`, `HyperPoly.mult_negOne_eq_signChanges_negVar` (Remark 3.1.4).

## Formalization notes

- Example 3.1.2 (`main.tex`, line 643) prints `σ(p) = 2` for
  `p(T) = T^7 - T^5 - T^4 + T^2 - 1`, missing one of the three sign changes at `k = 0, 2, 5`;
  `HyperPoly.example_3_1_2` proves `p.signChanges = 3` and `p.signChanges ≠ 2`.
-/

public section

namespace Papers.arxiv_2010_09492

namespace HyperPoly

/-! ### 1. Sign Changes and Multiplicity over `𝕊` (Def 3.1.1, Ex 3.1.2 & Lemma 3.1.3) -/

/-- Index `k` starts a coefficient sign change in `p : HyperPoly SignHyperfield` when `p.coeff k`
and the next nonzero higher coefficient `p.coeff (k + l + 1)` have opposite nonzero signs. -/
def IsSignChangeAt (p : HyperPoly SignHyperfield) (k : ℕ) : Prop :=
  ∃ l : ℕ, k + l + 1 ≤ p.deg ∧ p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
    ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0

/-- Characterization of `HyperPoly.IsSignChangeAt`. -/
@[simp, grind =] theorem isSignChangeAt_iff {p : HyperPoly SignHyperfield} {k : ℕ} :
    IsSignChangeAt p k ↔
      ∃ l : ℕ, k + l + 1 ≤ p.deg ∧ p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
        ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0 := by rfl

/-- Number of sign changes in the coefficients `c_n, ..., c_0` of a polynomial over
`SignHyperfield`. -/
noncomputable def signChanges (p : HyperPoly SignHyperfield) : ℕ := by
  classical
  exact ((Finset.range p.deg).filter fun k ↦
    ∃ l : ℕ, k + l + 1 ≤ p.deg ∧ p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
      ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0).card

/-- Filtered-finset unfolding of `HyperPoly.signChanges`. -/
theorem signChanges_def (p : HyperPoly SignHyperfield) :
    p.signChanges = by
      classical
      exact ((Finset.range p.deg).filter fun k ↦
        ∃ l : ℕ, k + l + 1 ≤ p.deg ∧ p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
          ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0).card := by rfl

/-- Filtered-finset expression for `HyperPoly.signChanges` in terms of `IsSignChangeAt`. -/
theorem signChanges_eq_card_filter (p : HyperPoly SignHyperfield)
    [DecidablePred (IsSignChangeAt p)] :
    p.signChanges = ((Finset.range p.deg).filter (IsSignChangeAt p)).card := by
  rw [signChanges_def]
  congr 1
  ext k
  simp [IsSignChangeAt]

/-- Unbounded set-cardinality formulation of `HyperPoly.signChanges`. -/
theorem signChanges_eq_ncard (p : HyperPoly SignHyperfield) :
    p.signChanges = Set.ncard {k : ℕ |
      ∃ l : ℕ, p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
        ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0} := by
  classical
  let S := (Finset.range p.deg).filter fun k ↦
    ∃ l : ℕ, k + l + 1 ≤ p.deg ∧ p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
      ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0
  have hset : {k : ℕ | ∃ l : ℕ, p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
      ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0} = (S : Set ℕ) := by
    ext k
    simp only [S, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨l, heq, hne, hz⟩ ↦ ?_, fun ⟨_, l, _, heq, hne, hz⟩ ↦ ⟨l, heq, hne, hz⟩⟩
    have hle : k + l + 1 ≤ p.deg := by
      by_contra hgt; rw [p.coeff_eq_zero_of_gt (i := k + l + 1) (by omega)] at heq
      exact hne (heq.trans rfl)
    exact ⟨by omega, l, hle, heq, hne, hz⟩
  rw [hset, Set.ncard_coe_finset]; rfl

/-- For `p(T) = T^7 - T^5 - T^4 + T^2 - 1` over `SignHyperfield`, the sign-change indices are
`k = 0, 2, 5`, so `p.signChanges = 3` (and `p.signChanges ≠ 2`). -/
theorem example_3_1_2 :
    let c : Fin 8 → SignHyperfield := ![-1, 0, 1, 0, -1, -1, 0, 1]
    have hc : c (Fin.last 7) ≠ 0 := by decide
    let p : HyperPoly SignHyperfield := ofFn 7 c hc
    p.deg = 7 ∧ p.coeff 7 = 1 ∧ p.coeff 6 = 0 ∧ p.coeff 5 = -1 ∧ p.coeff 4 = -1 ∧
      p.coeff 3 = 0 ∧ p.coeff 2 = 1 ∧ p.coeff 1 = 0 ∧ p.coeff 0 = -1 ∧
      p.signChanges = 3 ∧ p.signChanges ≠ 2 := by
  classical
  intro c hc p
  have h0 : p.coeff 0 = -1 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have h1 : p.coeff 1 = 0 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have h2 : p.coeff 2 = 1 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have h3 : p.coeff 3 = 0 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have h4 : p.coeff 4 = -1 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have h5 : p.coeff 5 = -1 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have h6 : p.coeff 6 = 0 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have h7 : p.coeff 7 = 1 := by dsimp [p]; rw [coeff_ofFn_of_le 7 c hc (by omega)]; rfl
  have hpdeg : p.deg = 7 := rfl
  have hS : ((Finset.range p.deg).filter fun k ↦
      ∃ l : ℕ, k + l + 1 ≤ p.deg ∧ p.coeff k = -p.coeff (k + l + 1) ∧ p.coeff k ≠ 0 ∧
        ∀ j : ℕ, k < j → j ≤ k + l → p.coeff j = 0) = ({0, 2, 5} : Finset ℕ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, hpdeg]
    constructor
    · rintro ⟨hk, l, hl, heq, hne, hz⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd h1 hne
      · exact .inr (.inl rfl)
      · exact absurd h3 hne
      · rcases eq_or_ne l 0 with rfl | hl0
        · rw [h4, h5] at heq; exact absurd heq (by decide)
        · have hz5 := hz 5 (by omega) (by omega); rw [h5] at hz5; exact absurd hz5 (by decide)
      · exact .inr (.inr rfl)
      · exact absurd h6 hne
    · rintro (rfl | rfl | rfl)
      · refine ⟨by omega, 1, by omega, by rw [h0, h2], by rw [h0]; decide, fun j hj1 hj2 ↦ ?_⟩
        obtain rfl : j = 1 := by omega
        exact h1
      · refine ⟨by omega, 1, by omega, by rw [h2, h4]; rfl, by rw [h2]; decide, fun j hj1 hj2 ↦ ?_⟩
        obtain rfl : j = 3 := by omega
        exact h3
      · refine ⟨by omega, 1, by omega, by rw [h5, h7], by rw [h5]; decide, fun j hj1 hj2 ↦ ?_⟩
        obtain rfl : j = 6 := by omega
        exact h6
  have hsc : p.signChanges = 3 := by
    change ((Finset.range p.deg).filter _).card = 3; rw [hS]; decide
  exact ⟨rfl, h7, h6, h5, h4, h3, h2, h1, h0, hsc, by omega⟩

private lemma sign_neg_zero : -(0 : SignHyperfield) = 0 := rfl

private lemma sign_neg_ne_self {x : SignHyperfield} (hx : x ≠ 0) : -x ≠ x := by
  cases x <;> first | exact absurd rfl hx | decide

private lemma sign_eq_neg_of_ne {x y : SignHyperfield} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    x = -y := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
    first | exact absurd rfl hx | exact absurd rfl hy | exact absurd rfl hne | rfl

private lemma sign_mem_hadd_right_of_ne_zero (x : SignHyperfield) {y : SignHyperfield}
    (hy : y ≠ 0) : y ∈ HyperAdd.hadd x y := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _
  · change (-1 : SignHyperfield) ∈ HyperAdd.hadd (-1) (-1); simp
  · exact absurd rfl hy
  · change (1 : SignHyperfield) ∈ HyperAdd.hadd (-1) 1; simp
  · change (-1 : SignHyperfield) ∈ HyperAdd.hadd 0 (-1); rw [Polygroup.zero_hadd]; rfl
  · exact absurd rfl hy
  · change (1 : SignHyperfield) ∈ HyperAdd.hadd 0 1; rw [Polygroup.zero_hadd]; rfl
  · change (-1 : SignHyperfield) ∈ HyperAdd.hadd 1 (-1); simp
  · exact absurd rfl hy
  · change (1 : SignHyperfield) ∈ HyperAdd.hadd 1 1; simp

private lemma sign_mem_hadd_neg_of_ne_zero {c : SignHyperfield} (hc : c ≠ 0) (z : SignHyperfield) :
    z ∈ HyperAdd.hadd c (-c) := by
  rcases c with _ | _ | _
  · change z ∈ HyperAdd.hadd (-1 : SignHyperfield) 1
    rw [SignHyperfield.hadd_negOne_one]; rcases z with _ | _ | _ <;> decide
  · exact absurd rfl hc
  · change z ∈ HyperAdd.hadd (1 : SignHyperfield) (-1)
    rw [SignHyperfield.hadd_one_negOne]; rcases z with _ | _ | _ <;> decide

private lemma sign_hadd_self (x : SignHyperfield) : HyperAdd.hadd x x = {x} := by
  rcases x with _ | _ | _
  · exact SignHyperfield.hadd_negOne_negOne
  · exact Polygroup.zero_hadd 0
  · exact SignHyperfield.hadd_one_one

private lemma exists_signChange_of_ne {p : HyperPoly SignHyperfield} {a b : ℕ}
    (hab : a < b) (hb : b ≤ p.deg) (ha0 : p.coeff a ≠ 0) (hb0 : p.coeff b ≠ 0)
    (hne : p.coeff a ≠ p.coeff b) :
    ∃ k : ℕ, a ≤ k ∧ k < b ∧ IsSignChangeAt p k := by
  classical
  suffices ∀ d a b : ℕ, b - a ≤ d → a < b → b ≤ p.deg →
      p.coeff a ≠ 0 → p.coeff b ≠ 0 → p.coeff a ≠ p.coeff b →
      ∃ k : ℕ, a ≤ k ∧ k < b ∧ IsSignChangeAt p k from
    this (b - a) a b le_rfl hab hb ha0 hb0 hne
  intro d; induction d with
  | zero => intro a b hd hab; omega
  | succ d ih =>
    intro a b hd hab hb ha0 hb0 hne
    have hex : ∃ m : ℕ, a < m ∧ m ≤ b ∧ p.coeff m ≠ 0 := ⟨b, hab, le_rfl, hb0⟩
    let m := Nat.find hex
    obtain ⟨ham, hmb, hm0⟩ := Nat.find_spec hex
    have hmin : ∀ j : ℕ, a < j → j < m → p.coeff j = 0 := fun j hj1 hj2 ↦ by
      by_contra hj0; exact Nat.find_min hex hj2 ⟨hj1, by omega, hj0⟩
    by_cases heq : p.coeff a = p.coeff m
    · obtain ⟨k, hmk, hkb, hksc⟩ := ih m b (by omega)
        (lt_of_le_of_ne hmb (fun h ↦ hne (h ▸ heq))) hb hm0 hb0 (heq ▸ hne)
      exact ⟨k, by omega, hkb, hksc⟩
    · refine ⟨a, le_rfl, hab, m - a - 1, by omega, ?_, ha0, fun j hj1 hj2 ↦ hmin j hj1 (by omega)⟩
      rw [show a + (m - a - 1) + 1 = m by omega]; exact sign_eq_neg_of_ne ha0 hm0 heq

private lemma coeff_eq_of_no_signChange {p : HyperPoly SignHyperfield} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.deg) (ha0 : p.coeff a ≠ 0) (hb0 : p.coeff b ≠ 0)
    (hno : ∀ k : ℕ, a ≤ k → k < b → ¬ IsSignChangeAt p k) :
    p.coeff a = p.coeff b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · by_contra hne
    obtain ⟨k, hak, hkb, hk⟩ := exists_signChange_of_ne hlt hb ha0 hb0 hne
    exact hno k hak hkb hk

/-- Smallest index `m > u` at which `p : HyperPoly SignHyperfield` has a nonzero coefficient. -/
noncomputable def nextNZ (p : HyperPoly SignHyperfield) (u : ℕ) (hu : u < p.deg) : ℕ := by
  classical
  exact Nat.find (⟨p.deg, hu, le_rfl, p.leading_ne_zero⟩ :
    ∃ m : ℕ, u < m ∧ m ≤ p.deg ∧ p.coeff m ≠ 0)

/-- Specification of `HyperPoly.nextNZ`: `u < nextNZ p u hu ≤ p.deg`, `p.coeff (nextNZ p u hu) ≠ 0`,
and all strictly intermediate coefficients vanish. -/
theorem nextNZ_spec (p : HyperPoly SignHyperfield) {u : ℕ} (hu : u < p.deg) :
    u < nextNZ p u hu ∧ nextNZ p u hu ≤ p.deg ∧ p.coeff (nextNZ p u hu) ≠ 0 ∧
      ∀ j : ℕ, u < j → j < nextNZ p u hu → p.coeff j = 0 := by
  classical
  have hex : ∃ m : ℕ, u < m ∧ m ≤ p.deg ∧ p.coeff m ≠ 0 := ⟨p.deg, hu, le_rfl, p.leading_ne_zero⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨h1, h2, h3, fun j hj1 hj2 ↦ ?_⟩
  by_contra hj0; change j < Nat.find hex at hj2; exact Nat.find_min hex hj2 ⟨hj1, by omega, hj0⟩

/-- If `IsSignChangeAt p u` holds (`u < p.deg`), then `p.coeff u ≠ 0` and
`p.coeff (nextNZ p u hu) = -p.coeff u`. -/
theorem coeff_nextNZ_of_signChange {p : HyperPoly SignHyperfield} {u : ℕ}
    (hu : u < p.deg) (hsc : IsSignChangeAt p u) :
    p.coeff u ≠ 0 ∧ p.coeff (nextNZ p u hu) = -p.coeff u := by
  obtain ⟨l, hl, heq, hne, hz⟩ := hsc
  obtain ⟨h1, _, h3, hmin⟩ := nextNZ_spec p hu
  have hveq : nextNZ p u hu = u + l + 1 := by
    rcases lt_trichotomy (nextNZ p u hu) (u + l + 1) with hlt | heq' | hgt
    · exact absurd (hz (nextNZ p u hu) h1 (by omega)) h3
    · exact heq'
    · have hv0 : p.coeff (u + l + 1) ≠ 0 := fun h0 ↦ hne (by rw [heq, h0, sign_neg_zero])
      exact absurd (hmin (u + l + 1) (by omega) hgt) hv0
  exact ⟨hne, by rw [hveq, heq, neg_neg]⟩

/-- Minimality of `HyperPoly.nextNZ`: any index `w > u` with `p.coeff w ≠ 0` satisfies
`nextNZ p u hu ≤ w`. -/
theorem nextNZ_le_of_lt_ne_zero {p : HyperPoly SignHyperfield} {u w : ℕ}
    (hu : u < p.deg) (huw : u < w) (hw0 : p.coeff w ≠ 0) : nextNZ p u hu ≤ w := by
  obtain ⟨_, _, _, hmin⟩ := nextNZ_spec p hu
  by_contra hgt; exact hw0 (hmin w huw (by omega))

private lemma signChanges_divX {p : HyperPoly SignHyperfield} (hdeg : 1 ≤ p.deg)
    (hc0 : p.coeff 0 = 0) : (p.divX hdeg).signChanges = p.signChanges := by
  classical
  have hd_div : (p.divX hdeg).deg = p.deg - 1 := by simp
  change ((Finset.range (p.divX hdeg).deg).filter (fun k ↦ IsSignChangeAt (p.divX hdeg) k)).card =
    ((Finset.range p.deg).filter (fun k ↦ IsSignChangeAt p k)).card
  refine Finset.card_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range, deg_divX] at hk
    rcases hk with ⟨hk_lt, l, hl, heq, hne, hz⟩
    rw [deg_divX] at hl; rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, l, by omega, ?_, by simpa [coeff_divX] using hne, fun j hj1 hj2 ↦ ?_⟩
    · simpa [coeff_divX, Nat.add_right_comm, Nat.add_assoc] using heq
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      simpa [coeff_divX] using hz j' (by omega) (by omega)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hk_lt, l, hl, heq, hne, hz⟩
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hne (hk0 ▸ hc0)
    refine ⟨k - 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, l, by rw [hd_div]; omega, ?_, ?_, fun j hj1 hj2 ↦ ?_⟩
    · rw [coeff_divX, coeff_divX, show k - 1 + 1 = k by omega,
        show k - 1 + l + 1 + 1 = k + l + 1 by omega]; exact heq
    · rwa [coeff_divX, show k - 1 + 1 = k by omega]
    · rw [coeff_divX]; exact hz (j + 1) (by omega) (by omega)

private lemma succ_signChanges_le_of_hmul {p q : HyperPoly SignHyperfield} (hc0 : p.coeff 0 ≠ 0)
    (hm : p ∈ (X_sub_C (1 : SignHyperfield)).hmul q) :
    1 + q.signChanges ≤ p.signChanges := by
  classical
  rcases (mem_hmul_X_sub_C_iff (1 : SignHyperfield) p q).mp hm with ⟨hpdeg, h0, hmid, htop⟩
  have hneg1 : ∀ x : SignHyperfield, -(1 : SignHyperfield) * x = -x :=
    KrasnerHyperring.neg_one_mul
  rw [hneg1] at h0
  have hq0_ne : q.coeff 0 ≠ 0 := fun h ↦ hc0 (by rw [h0, h, sign_neg_zero])
  let Sq := (Finset.range q.deg).filter (fun k ↦ IsSignChangeAt q k)
  let Sp := (Finset.range p.deg).filter (fun k ↦ IsSignChangeAt p k)
  change 1 + Sq.card ≤ Sp.card
  have hp_at_next : ∀ u ∈ Sq, ∀ hu : u < q.deg, p.coeff (nextNZ q u hu) = q.coeff u := by
    intro u huSq hu
    obtain ⟨_, hqv⟩ := coeff_nextNZ_of_signChange hu (Finset.mem_filter.mp huSq).2
    obtain ⟨huv, hvdeg, _, hmin⟩ := nextNZ_spec q hu
    have hm_v := hmid (nextNZ q u hu) (by omega) hvdeg
    rw [hneg1, hqv, neg_neg] at hm_v
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt huv) with hv1 | hvgt
    · rw [← hv1] at hm_v ⊢
      rwa [Nat.succ_sub_one, sign_hadd_self, Set.mem_singleton_iff] at hm_v
    · rwa [hmin (nextNZ q u hu - 1) (by omega) (by omega), Polygroup.hadd_zero,
        Set.mem_singleton_iff] at hm_v
  by_cases hSq : Sq.Nonempty
  · let umin := Sq.min' hSq
    have humin_mem : umin ∈ Sq := Finset.min'_mem Sq hSq
    have humin_lt : umin < q.deg := Finset.mem_range.mp (Finset.mem_filter.mp humin_mem).1
    obtain ⟨hqumin0, _⟩ := coeff_nextNZ_of_signChange humin_lt (Finset.mem_filter.mp humin_mem).2
    have hq0_eq_umin : q.coeff 0 = q.coeff umin :=
      coeff_eq_of_no_signChange (Nat.zero_le umin) (by omega) hq0_ne hqumin0 fun k _ hku hsc ↦
        not_lt_of_ge (Finset.min'_le Sq k (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hsc⟩)) hku
    have hp_umin : p.coeff (nextNZ q umin humin_lt) = q.coeff umin :=
      hp_at_next umin humin_mem humin_lt
    obtain ⟨h0_lt_vmin, hvmin_le, _, _⟩ := nextNZ_spec q humin_lt
    have hk0_ex : ∃ k : ℕ, 0 ≤ k ∧ k < nextNZ q umin humin_lt ∧ IsSignChangeAt p k :=
      exists_signChange_of_ne (by omega) (by omega) hc0 (hp_umin ▸ hqumin0)
        (by rw [h0, hq0_eq_umin, hp_umin]; exact sign_neg_ne_self hqumin0)
    let k0 := Classical.choose hk0_ex
    obtain ⟨_, hk0_lt, hk0_sc⟩ := Classical.choose_spec hk0_ex
    have hk0_mem : k0 ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk0_sc⟩
    have hphi_ex : ∀ u : ℕ, u ∈ Sq → ∃ k : ℕ, k ∈ Sp ∧
        (∀ hu : u < q.deg, nextNZ q u hu ≤ k) ∧
        (∀ w ∈ Sq, u < w → ∀ hw : w < q.deg, k < nextNZ q w hw) := by
      intro u huSq
      have hu : u < q.deg := Finset.mem_range.mp (Finset.mem_filter.mp huSq).1
      obtain ⟨hqu0, hqv_eq⟩ := coeff_nextNZ_of_signChange hu (Finset.mem_filter.mp huSq).2
      obtain ⟨huv, hv_le, hqv0, _⟩ := nextNZ_spec q hu
      have hpv : p.coeff (nextNZ q u hu) = q.coeff u := hp_at_next u huSq hu
      by_cases hgt : (Sq.filter (u < ·)).Nonempty
      · let u' := (Sq.filter (u < ·)).min' hgt
        have hu'_filt : u' ∈ Sq.filter (u < ·) := Finset.min'_mem _ hgt
        have hu'_Sq : u' ∈ Sq := (Finset.mem_filter.mp hu'_filt).1
        have huu' : u < u' := (Finset.mem_filter.mp hu'_filt).2
        have hu'_lt : u' < q.deg := Finset.mem_range.mp (Finset.mem_filter.mp hu'_Sq).1
        obtain ⟨hqu'0, _⟩ := coeff_nextNZ_of_signChange hu'_lt (Finset.mem_filter.mp hu'_Sq).2
        have hvu' : nextNZ q u hu ≤ u' := nextNZ_le_of_lt_ne_zero hu huu' hqu'0
        obtain ⟨hu'v', hv'_le, _, _⟩ := nextNZ_spec q hu'_lt
        have hqv_eq_u' : q.coeff (nextNZ q u hu) = q.coeff u' :=
          coeff_eq_of_no_signChange hvu' (by omega) hqv0 hqu'0 fun k hvk hku' hsc ↦
            not_lt_of_ge (Finset.min'_le _ k (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsc⟩, by omega⟩)) hku'
        have hpv' : p.coeff (nextNZ q u' hu'_lt) = q.coeff u' := hp_at_next u' hu'_Sq hu'_lt
        obtain ⟨k, hvk, hkv', hksc⟩ := exists_signChange_of_ne
          (by omega : nextNZ q u hu < nextNZ q u' hu'_lt) (by omega) (hpv ▸ hqu0) (hpv' ▸ hqu'0)
          (by rw [hpv, hpv', ← hqv_eq_u', hqv_eq]; exact (sign_neg_ne_self hqu0).symm)
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hksc⟩,
          fun _ ↦ hvk, fun w hwSq huw hw ↦ ?_⟩
        have hu'w : u' ≤ w := Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwSq, huw⟩)
        rcases eq_or_lt_of_le hu'w with heqw | hlt'
        · have hnw : nextNZ q u' hu'_lt = nextNZ q w hw := by congr 1
          rwa [← hnw]
        · obtain ⟨hqw0, _⟩ := coeff_nextNZ_of_signChange hw (Finset.mem_filter.mp hwSq).2
          have hv'w := nextNZ_le_of_lt_ne_zero hu'_lt hlt' hqw0
          have hwvw := (nextNZ_spec q hw).1; omega
      · have hno_gt : ∀ w ∈ Sq, ¬ u < w := fun w hw huw ↦
          hgt ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩⟩
        have hqv_top : q.coeff (nextNZ q u hu) = q.coeff q.deg :=
          coeff_eq_of_no_signChange hv_le le_rfl hqv0 q.leading_ne_zero fun k hvk hkdeg hsc ↦
            hno_gt k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkdeg, hsc⟩) (by omega)
        obtain ⟨k, hvk, hktop, hksc⟩ := exists_signChange_of_ne
          (by omega : nextNZ q u hu < q.deg + 1) (by omega) (hpv ▸ hqu0)
          (htop.symm ▸ q.leading_ne_zero)
          (by rw [hpv, htop, ← hqv_top, hqv_eq]; exact (sign_neg_ne_self hqu0).symm)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hksc⟩,
          fun _ ↦ hvk, fun w hwSq huw _ ↦ absurd huw (hno_gt w hwSq)⟩
    let phi : ℕ → ℕ := fun u ↦ if hu : u ∈ Sq then Classical.choose (hphi_ex u hu) else 0
    have hphi_spec : ∀ u (hu : u ∈ Sq), phi u ∈ Sp ∧
        (∀ hlt : u < q.deg, nextNZ q u hlt ≤ phi u) ∧
        (∀ w ∈ Sq, u < w → ∀ hw : w < q.deg, phi u < nextNZ q w hw) := fun u hu ↦ by
      simp only [phi, hu, ↓reduceDIte]; exact Classical.choose_spec (hphi_ex u hu)
    have hinj : Set.InjOn phi Sq := by
      intro u₁ hu₁ u₂ hu₂ heq
      rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
      · have hu₂' := Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1
        have := (hphi_spec u₁ hu₁).2.2 u₂ hu₂ hlt hu₂'; have := (hphi_spec u₂ hu₂).2.1 hu₂'; omega
      · rfl
      · have hu₁' := Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1
        have := (hphi_spec u₂ hu₂).2.2 u₁ hu₁ hgt hu₁'; have := (hphi_spec u₁ hu₁).2.1 hu₁'; omega
    have hk0_not_img : k0 ∉ Sq.image phi := by
      rw [Finset.mem_image]; rintro ⟨u, huSq, heq⟩
      have hu_lt : u < q.deg := Finset.mem_range.mp (Finset.mem_filter.mp huSq).1
      have h2 := (hphi_spec u huSq).2.1 hu_lt
      have hk0_lt' : k0 < nextNZ q umin humin_lt := hk0_lt
      have humin_le : umin ≤ u := Finset.min'_le Sq u huSq
      rcases eq_or_lt_of_le humin_le with hequ | hlt
      · have hnu : nextNZ q umin humin_lt = nextNZ q u hu_lt := by congr 1
        omega
      · obtain ⟨hqu0, _⟩ := coeff_nextNZ_of_signChange hu_lt (Finset.mem_filter.mp huSq).2
        have := nextNZ_le_of_lt_ne_zero humin_lt hlt hqu0; have := (nextNZ_spec q hu_lt).1; omega
    have hsub : insert k0 (Sq.image phi) ⊆ Sp := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · exact hk0_mem
      · rcases Finset.mem_image.mp hx_img with ⟨u, huSq, rfl⟩; exact (hphi_spec u huSq).1
    have hcard_ins : (insert k0 (Sq.image phi)).card = 1 + Sq.card := by
      rw [Finset.card_insert_of_notMem hk0_not_img, Finset.card_image_of_injOn hinj, add_comm]
    exact hcard_ins ▸ Finset.card_le_card hsub
  · have hSq_empty : Sq = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSq
    rw [hSq_empty, Finset.card_empty, add_zero]
    have hq_const : q.coeff 0 = q.coeff q.deg :=
      coeff_eq_of_no_signChange (Nat.zero_le _) le_rfl hq0_ne q.leading_ne_zero fun k _ hk hsc ↦
        (Finset.notMem_empty k) (hSq_empty ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk, hsc⟩)
    obtain ⟨k, _, hkp, hksc⟩ := exists_signChange_of_ne (by omega : 0 < q.deg + 1) (by omega) hc0
      (htop.symm ▸ q.leading_ne_zero) (by rw [h0, htop, ← hq_const]; exact sign_neg_ne_self hq0_ne)
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hksc⟩⟩

private lemma exists_hmul_signChanges_le {p : HyperPoly SignHyperfield} (hdeg : 1 ≤ p.deg)
    (hc0 : p.coeff 0 ≠ 0) (hsc_pos : 1 ≤ p.signChanges) :
    ∃ q : HyperPoly SignHyperfield,
      p ∈ (X_sub_C (1 : SignHyperfield)).hmul q ∧ p.signChanges ≤ 1 + q.signChanges := by
  classical
  obtain ⟨n, hpdeg⟩ : ∃ n, p.deg = n + 1 := ⟨p.deg - 1, (Nat.sub_add_cancel hdeg).symm⟩
  let Sp := (Finset.range p.deg).filter (fun k ↦ IsSignChangeAt p k)
  have hSp_ne : Sp.Nonempty := Finset.card_pos.mp hsc_pos
  let k0 := Sp.min' hSp_ne
  have hk0_mem : k0 ∈ Sp := Finset.min'_mem Sp hSp_ne
  have hk0_lt : k0 < p.deg := Finset.mem_range.mp (Finset.mem_filter.mp hk0_mem).1
  obtain ⟨hpk0_ne, hpk1_eq⟩ := coeff_nextNZ_of_signChange hk0_lt (Finset.mem_filter.mp hk0_mem).2
  let k1 := nextNZ p k0 hk0_lt
  obtain ⟨hk0_lt_k1, hk1_le, hpk1_ne, _⟩ := nextNZ_spec p hk0_lt
  have hpk0_eq_p0 : p.coeff 0 = p.coeff k0 :=
    coeff_eq_of_no_signChange (Nat.zero_le k0) (by omega) hc0 hpk0_ne fun k _ hkk0 hsc ↦
      not_lt_of_ge (Finset.min'_le Sp k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hsc⟩)) hkk0
  have hpk1_neg0 : p.coeff k1 = -p.coeff 0 := by
    change p.coeff (nextNZ p k0 hk0_lt) = -p.coeff 0; rw [hpk1_eq, hpk0_eq_p0]
  have hex_ge : ∀ i : ℕ, i ≤ n → ∃ m : ℕ, i + 1 ≤ m ∧ m ≤ n + 1 ∧ p.coeff m ≠ 0 :=
    fun i hi ↦ ⟨n + 1, by omega, le_rfl, hpdeg ▸ p.leading_ne_zero⟩
  let d : Fin (n + 1) → SignHyperfield := fun j ↦
    if j.1 < k1 then -p.coeff 0 else p.coeff (Nat.find (hex_ge j.1 (Nat.lt_succ_iff.mp j.2)))
  have hd_last_eq : d (Fin.last n) = p.coeff (n + 1) := by
    dsimp [d]; split_ifs with hlt
    · rw [← (by omega : k1 = n + 1), hpk1_neg0]
    · obtain ⟨h1, h2, _⟩ := Nat.find_spec (hex_ge n le_rfl)
      rw [show Nat.find (hex_ge n le_rfl) = n + 1 by omega]
  have hd_last : d (Fin.last n) ≠ 0 := by rw [hd_last_eq, ← hpdeg]; exact p.leading_ne_zero
  let q := ofFn n d hd_last
  have hq_coeff : ∀ i : ℕ, (hi : i ≤ n) → q.coeff i =
      if i < k1 then -p.coeff 0 else p.coeff (Nat.find (hex_ge i hi)) :=
    fun i hi ↦ coeff_ofFn_of_le n d hd_last hi
  have hq_mem : p ∈ (X_sub_C (1 : SignHyperfield)).hmul q := by
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨by simp [q, hpdeg], ?_, ?_, ?_⟩
    · rw [hq_coeff 0 (Nat.zero_le n), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        KrasnerHyperring.neg_one_mul, neg_neg]
    · intro i hi1 hi2
      rw [deg_ofFn] at hi2; rw [KrasnerHyperring.neg_one_mul]
      rcases lt_trichotomy i k1 with hilt | rfl | higt
      · rw [hq_coeff i hi2, hq_coeff (i - 1) (by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hilt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), neg_neg]
        exact sign_mem_hadd_neg_of_ne_zero hc0 (p.coeff i)
      · rw [hq_coeff (k1 - 1) (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
          ← hpk1_neg0]
        exact sign_mem_hadd_right_of_ne_zero (-q.coeff k1) hpk1_ne
      · rw [hq_coeff i hi2, hq_coeff (i - 1) (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        by_cases hpi : p.coeff i = 0
        · have hfeq : Nat.find (hex_ge (i - 1) (by omega)) = Nat.find (hex_ge i hi2) := by
            apply le_antisymm
            · obtain ⟨h1, h2, h3⟩ := Nat.find_spec (hex_ge i hi2)
              exact Nat.find_min' _ ⟨by omega, h2, h3⟩
            · obtain ⟨h1, h2, h3⟩ := Nat.find_spec (hex_ge (i - 1) (by omega))
              have hne_i : Nat.find (hex_ge (i - 1) (by omega)) ≠ i :=
                fun heq ↦ h3 (by rwa [heq])
              exact Nat.find_min' _ ⟨by omega, h2, h3⟩
          rw [hfeq, hpi]; exact Polygroup.zero_mem_neg_hadd _
        · have hfeq : Nat.find (hex_ge (i - 1) (by omega)) = i :=
            le_antisymm (Nat.find_min' _ ⟨by omega, by omega, hpi⟩)
              (by have := (Nat.find_spec (hex_ge (i - 1) (by omega))).1; omega)
          rw [hfeq]; exact sign_mem_hadd_right_of_ne_zero _ hpi
    · rw [deg_ofFn, coeff_ofFn_of_le n d hd_last le_rfl]; exact hd_last_eq.symm
  refine ⟨q, hq_mem, ?_⟩
  let Sq := (Finset.range q.deg).filter (fun k ↦ IsSignChangeAt q k)
  change Sp.card ≤ 1 + Sq.card
  have herase : (Sp.erase k0).card + 1 = Sp.card := Finset.card_erase_add_one hk0_mem
  suffices (Sp.erase k0).card ≤ Sq.card by omega
  have hinj : Set.InjOn (fun k : ℕ ↦ k - 1) (Sp.erase k0) := by
    intro a₁ ha₁ a₂ ha₂ heq; dsimp at heq
    obtain ⟨hne₁, hSp₁⟩ := Finset.mem_erase.mp ha₁
    obtain ⟨hne₂, hSp₂⟩ := Finset.mem_erase.mp ha₂
    have := lt_of_le_of_ne (Finset.min'_le Sp a₁ hSp₁) hne₁.symm
    have := lt_of_le_of_ne (Finset.min'_le Sp a₂ hSp₂) hne₂.symm
    omega
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  obtain ⟨hk_ne_k0, hkSp⟩ := Finset.mem_erase.mp hk
  have hk_lt : k < p.deg := Finset.mem_range.mp (Finset.mem_filter.mp hkSp).1
  obtain ⟨hpk_ne, hpv_eq⟩ := coeff_nextNZ_of_signChange hk_lt (Finset.mem_filter.mp hkSp).2
  have hk0_lt_k : k0 < k := lt_of_le_of_ne (Finset.min'_le Sp k hkSp) hk_ne_k0.symm
  have hk1_le_k : k1 ≤ k := nextNZ_le_of_lt_ne_zero hk0_lt hk0_lt_k hpk_ne
  have hk_le_n : k ≤ n := by omega
  have hq_deg : q.deg = n := by simp [q]
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, 0, by omega, ?_, ?_, fun j hj1 hj2 ↦ by omega⟩
  · rw [show k - 1 + 0 + 1 = k by omega]
    have hqk : q.coeff k = -p.coeff k := by
      rw [hq_coeff k hk_le_n, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      obtain ⟨_, _, hpv_ne, hk_v_zero⟩ := nextNZ_spec p hk_lt
      have hfk : Nat.find (hex_ge k hk_le_n) = nextNZ p k hk_lt := by
        refine le_antisymm (Nat.find_min' _ ⟨by omega, by omega, hpv_ne⟩) ?_
        obtain ⟨_, _, h3⟩ := Nat.find_spec (hex_ge k hk_le_n)
        by_contra hlt; exact h3 (hk_v_zero _ (by omega) (by omega))
      rw [hfk, hpv_eq]
    have hqk1 : q.coeff (k - 1) = p.coeff k := by
      rw [hq_coeff (k - 1) (by omega)]
      rcases eq_or_lt_of_le hk1_le_k with rfl | hk1_lt
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), hpk1_neg0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        have hfk1 : Nat.find (hex_ge (k - 1) (by omega)) = k :=
          le_antisymm (Nat.find_min' _ ⟨by omega, by omega, hpk_ne⟩)
            (by have := (Nat.find_spec (hex_ge (k - 1) (by omega))).1; omega)
        rw [hfk1]
    rw [hqk1, hqk, neg_neg]
  · rcases eq_or_lt_of_le hk1_le_k with rfl | hk1_lt
    · rw [hq_coeff (k1 - 1) (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      exact fun h ↦ hc0 (by have := congrArg Neg.neg h; simpa using this)
    · rw [hq_coeff (k - 1) (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact (Nat.find_spec (hex_ge (k - 1) (by omega))).2.2

/-- Over the hyperfield of signs `𝕊`, the multiplicity of `1` as a root of `p` equals the number
of sign changes `p.signChanges`. -/
theorem mult_one_eq_signChanges (p : HyperPoly SignHyperfield) :
    mult (1 : SignHyperfield) p = p.signChanges := by
  induction hn : p.deg generalizing p with
  | zero =>
    have hm := mult_le_deg (1 : SignHyperfield) p
    have hs : p.signChanges = 0 := by rw [signChanges_def, hn]; simp
    omega
  | succ n ih =>
    have hdeg : 1 ≤ p.deg := by omega
    by_cases hc0 : p.coeff 0 = 0
    · rw [mult_divX_eq_of_ne_zero hdeg hc0 (by decide), ih (p.divX hdeg) (by simp [hn]),
        signChanges_divX hdeg hc0]
    · apply le_antisymm
      · by_cases hroot : (0 : SignHyperfield) ∈ p.eval 1
        · obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq hroot
          have hd := ((mem_hmul_X_sub_C_iff 1 p q).mp hq).1
          rw [hmq, ih q (by omega)]
          exact succ_signChanges_le_of_hmul hc0 hq
        · rw [mult_eq_zero_of_not_mem_eval hroot]; exact Nat.zero_le _
      · by_cases hsc : 1 ≤ p.signChanges
        · obtain ⟨q, hq, hsc_le⟩ := exists_hmul_signChanges_le hdeg hc0 hsc
          have hd := ((mem_hmul_X_sub_C_iff 1 p q).mp hq).1
          have hm_ge := succ_mult_le_of_hmul hq
          rw [ih q (by omega)] at hm_ge; omega
        · omega

/-! ### 2. Scalar Scaling and Variable Negation `p(-T)` (Remark 3.1.4) -/

/-- Scale every coefficient of `p` by a nonzero scalar `c ≠ 0`. -/
def smulPoly {F : Type*} [KrasnerHyperfield F] (c : F) (hc : c ≠ 0) (p : HyperPoly F) :
    HyperPoly F where
  deg := p.deg
  coeff i := c * p.coeff i
  coeff_eq_zero_of_gt hi := by rw [p.coeff_eq_zero_of_gt hi, MulZeroClass.mul_zero]
  leading_ne_zero := mul_ne_zero hc p.leading_ne_zero

/-- Degree of `smulPoly c hc p`. -/
@[simp, grind =] theorem deg_smulPoly {F : Type*} [KrasnerHyperfield F] (c : F) (hc : c ≠ 0)
    (p : HyperPoly F) : (smulPoly c hc p).deg = p.deg := by rfl

/-- Coefficients of `smulPoly c hc p`. -/
@[simp, grind =] theorem coeff_smulPoly {F : Type*} [KrasnerHyperfield F] (c : F) (hc : c ≠ 0)
    (p : HyperPoly F) (i : ℕ) : (smulPoly c hc p).coeff i = c * p.coeff i := by rfl

private lemma mem_hmul_X_sub_C_smulPoly_iff {F : Type*} [KrasnerHyperfield F] {c : F}
    (hc : c ≠ 0) (a : F) (p q : HyperPoly F) :
    smulPoly c hc p ∈ (X_sub_C a).hmul (smulPoly c hc q) ↔ p ∈ (X_sub_C a).hmul q := by
  rw [mem_hmul_X_sub_C_iff, mem_hmul_X_sub_C_iff]
  simp only [deg_smulPoly, coeff_smulPoly]
  constructor
  · rintro ⟨hd, h0, hmid, htop⟩
    refine ⟨hd, mul_left_cancel₀ hc (by rw [h0, mul_left_comm]), fun i hi1 hi2 ↦ ?_,
      mul_left_cancel₀ hc htop⟩
    have hm : c * p.coeff i ∈ (c * ·) '' HyperAdd.hadd (-a * q.coeff i) (q.coeff (i - 1)) := by
      rw [NonUnitalKrasnerHyperring.mul_hadd, mul_left_comm]; exact hmid i hi1 hi2
    rcases hm with ⟨w, hw, hweq⟩; rwa [mul_left_cancel₀ hc hweq.symm]
  · rintro ⟨hd, h0, hmid, htop⟩
    refine ⟨hd, by rw [h0, mul_left_comm], fun i hi1 hi2 ↦ ?_, by rw [htop]⟩
    rw [← mul_left_comm, ← NonUnitalKrasnerHyperring.mul_hadd]
    exact ⟨p.coeff i, hmid i hi1 hi2, rfl⟩

/-- Nonzero scalar multiplication preserves root multiplicities. -/
@[simp] theorem mult_smulPoly {F : Type*} [KrasnerHyperfield F] (c : F) (hc : c ≠ 0)
    (a : F) (p : HyperPoly F) : mult a (smulPoly c hc p) = mult a p := by
  have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hinv_cancel : ∀ q : HyperPoly F, smulPoly c hc (smulPoly c⁻¹ hc_inv q) = q := fun q ↦ by
    ext i
    · simp
    · simp [mul_inv_cancel_left₀ hc]
  induction hn : p.deg generalizing p with
  | zero =>
    have h1 := mult_le_deg a (smulPoly c hc p); have h2 := mult_le_deg a p
    simp only [deg_smulPoly, hn] at h1 h2; omega
  | succ n ih =>
    have hroot_iff : (0 : F) ∈ (smulPoly c hc p).eval a ↔ (0 : F) ∈ p.eval a := by
      rw [zero_mem_eval_iff_exists_hmul, zero_mem_eval_iff_exists_hmul]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨smulPoly c⁻¹ hc_inv q, (mem_hmul_X_sub_C_smulPoly_iff hc a p _).mp
        (by rwa [hinv_cancel])⟩, fun ⟨q, hq⟩ ↦ ⟨smulPoly c hc q,
        (mem_hmul_X_sub_C_smulPoly_iff hc a p q).mpr hq⟩⟩
    by_cases hr : (0 : F) ∈ p.eval a
    · rw [mult_eq_one_add_sSup (hroot_iff.mpr hr), mult_eq_one_add_sSup hr]
      congr 2; ext m; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' := (mem_hmul_X_sub_C_smulPoly_iff hc a p _).mp (by rwa [hinv_cancel])
        have hd := ((mem_hmul_X_sub_C_iff a p _).mp hq').1
        have hih := ih (smulPoly c⁻¹ hc_inv q) (by omega)
        rw [hinv_cancel] at hih; exact ⟨smulPoly c⁻¹ hc_inv q, hq', hih.symm⟩
      · rintro ⟨q, hq, rfl⟩
        have hd := ((mem_hmul_X_sub_C_iff a p q).mp hq).1
        exact ⟨smulPoly c hc q, (mem_hmul_X_sub_C_smulPoly_iff hc a p q).mpr hq, ih q (by omega)⟩
    · rw [mult_eq_zero_of_not_mem_eval (mt hroot_iff.mp hr), mult_eq_zero_of_not_mem_eval hr]

/-- Variable negation `p(-T)` of a hyperfield polynomial `p(T)`, with `i`-th coefficient
`(-1)^i * p.coeff i`. -/
def negVar {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) : HyperPoly F where
  deg := p.deg
  coeff i := (-1 : F) ^ i * p.coeff i
  coeff_eq_zero_of_gt hi := by rw [p.coeff_eq_zero_of_gt hi, MulZeroClass.mul_zero]
  leading_ne_zero := by
    have hneg1 : (-1 : F) ≠ 0 := fun h ↦ (one_ne_zero (α := F)) (by
      have hm := congrArg (· * (-1 : F)) h; simpa using hm.symm)
    exact mul_ne_zero (pow_ne_zero _ hneg1) p.leading_ne_zero

/-- Degree of `p.negVar`. -/
@[simp, grind =] theorem deg_negVar {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) :
    p.negVar.deg = p.deg := by rfl

/-- Coefficients of `p.negVar`. -/
@[simp, grind =] theorem coeff_negVar {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F)
    (i : ℕ) : p.negVar.coeff i = (-1 : F) ^ i * p.coeff i := by rfl

/-- `negVar` is an involution. -/
@[simp] theorem negVar_negVar {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) :
    p.negVar.negVar = p := by ext i <;> simp [← mul_assoc, ← mul_pow]

private lemma mem_hmul_negVar_iff {F : Type*} [KrasnerHyperfield F] (a : F) (p q : HyperPoly F)
    (hneg1 : (-1 : F) ≠ 0) :
    p.negVar ∈ (X_sub_C a).hmul (smulPoly (-1) hneg1 q.negVar) ↔ p ∈ (X_sub_C (-a)).hmul q := by
  rw [mem_hmul_X_sub_C_iff, mem_hmul_X_sub_C_iff]
  simp only [deg_negVar, deg_smulPoly, coeff_negVar, coeff_smulPoly]
  have hcancel : ∀ k : ℕ, ∀ x y : F, (-1 : F) ^ k * x = (-1 : F) ^ k * y ↔ x = y :=
    fun k _ _ ↦ mul_right_inj' (pow_ne_zero k hneg1)
  have h2_eq : ∀ i : ℕ, 1 ≤ i → (-1 : F) * ((-1 : F) ^ (i - 1) * q.coeff (i - 1)) =
      (-1 : F) ^ i * q.coeff (i - 1) := fun i hi1 ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm ((-1 : F) ^ j) (-1), mul_assoc]
  have h1_eq : ∀ i : ℕ, -a * (-1 * ((-1 : F) ^ i * q.coeff i)) = (-1 : F) ^ i * (a * q.coeff i) :=
    fun i ↦ by rw [KrasnerHyperring.neg_one_mul, NonUnitalKrasnerHyperring.mul_neg,
      NonUnitalKrasnerHyperring.neg_mul, neg_neg, mul_left_comm]
  constructor
  · rintro ⟨hd, h0, hmid, htop⟩
    refine ⟨hd, by simpa [KrasnerHyperring.neg_one_mul] using h0, fun i hi1 hi2 ↦ ?_, ?_⟩
    · have hm := hmid i hi1 hi2
      rw [h1_eq i, h2_eq i hi1, ← NonUnitalKrasnerHyperring.mul_hadd] at hm
      rcases hm with ⟨w, hw, hweq⟩; rwa [(hcancel i _ _).mp hweq.symm, neg_neg]
    · exact (hcancel (q.deg + 1) _ _).mp
        (by rw [htop, pow_succ, mul_comm ((-1 : F) ^ q.deg) (-1), mul_assoc])
  · rintro ⟨hd, h0, hmid, htop⟩
    refine ⟨hd, by simp [h0], fun i hi1 hi2 ↦ ?_,
      by rw [htop, pow_succ, mul_comm ((-1 : F) ^ q.deg) (-1), mul_assoc]⟩
    have hm := hmid i hi1 hi2; rw [neg_neg] at hm
    rw [h1_eq i, h2_eq i hi1, ← NonUnitalKrasnerHyperring.mul_hadd]
    exact ⟨p.coeff i, hm, rfl⟩

/-- Root multiplicity of `-a` in `p` equals the root multiplicity of `a` in `p.negVar`. -/
theorem mult_neg_eq_mult_negVar {F : Type*} [KrasnerHyperfield F] (a : F) (p : HyperPoly F) :
    mult (-a) p = mult a p.negVar := by
  have hneg1 : (-1 : F) ≠ 0 := fun h ↦ (one_ne_zero (α := F)) (by
    have hm := congrArg (· * (-1 : F)) h; simpa using hm.symm)
  have hbij : ∀ r : HyperPoly F, (smulPoly (-1) hneg1 r).negVar =
      smulPoly (-1) hneg1 r.negVar := fun r ↦ by ext i <;> simp
  have hinv : ∀ r : HyperPoly F, smulPoly (-1) hneg1 (smulPoly (-1) hneg1 r) = r :=
    fun r ↦ by ext i <;> simp
  induction hn : p.deg generalizing p with
  | zero =>
    have h1 := mult_le_deg (-a) p; have h2 := mult_le_deg a p.negVar
    simp only [deg_negVar, hn] at h1 h2; omega
  | succ n ih =>
    have hroot_iff : (0 : F) ∈ p.eval (-a) ↔ (0 : F) ∈ p.negVar.eval a := by
      rw [zero_mem_eval_iff_exists_hmul, zero_mem_eval_iff_exists_hmul]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨smulPoly (-1) hneg1 q.negVar,
        (mem_hmul_negVar_iff a p q hneg1).mpr hq⟩, fun ⟨q', hq'⟩ ↦ ?_⟩
      let q := (smulPoly (-1) hneg1 q').negVar
      have hq'_eq : smulPoly (-1) hneg1 q.negVar = q' := by simp [q, hbij, negVar_negVar, hinv]
      exact ⟨q, (mem_hmul_negVar_iff a p q hneg1).mp (hq'_eq.symm ▸ hq')⟩
    by_cases hr : (0 : F) ∈ p.eval (-a)
    · rw [mult_eq_one_add_sSup hr, mult_eq_one_add_sSup (hroot_iff.mp hr)]
      congr 2; ext m; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hd := ((mem_hmul_X_sub_C_iff (-a) p q).mp hq).1
        refine ⟨smulPoly (-1) hneg1 q.negVar, (mem_hmul_negVar_iff a p q hneg1).mpr hq, ?_⟩
        rw [mult_smulPoly, ← ih q (by omega)]
      · rintro ⟨q', hq', rfl⟩
        let q := (smulPoly (-1) hneg1 q').negVar
        have hq'_eq : smulPoly (-1) hneg1 q.negVar = q' := by simp [q, hbij, negVar_negVar, hinv]
        have hqm := (mem_hmul_negVar_iff a p q hneg1).mp (hq'_eq.symm ▸ hq')
        have hd := ((mem_hmul_X_sub_C_iff (-a) p q).mp hqm).1
        refine ⟨q, hqm, ?_⟩
        rw [ih q (by omega), ← mult_smulPoly (-1) hneg1 a q.negVar, hq'_eq]
    · rw [mult_eq_zero_of_not_mem_eval hr, mult_eq_zero_of_not_mem_eval (mt hroot_iff.mpr hr)]

/-- Over `SignHyperfield`, the multiplicity of `-1` as a root of `p` equals the number of sign
changes of `p(-T)`. -/
theorem mult_negOne_eq_signChanges_negVar (p : HyperPoly SignHyperfield) :
    mult (-1 : SignHyperfield) p = p.negVar.signChanges := by
  rw [mult_neg_eq_mult_negVar, mult_one_eq_signChanges]

end HyperPoly
end Papers.arxiv_2010_09492
