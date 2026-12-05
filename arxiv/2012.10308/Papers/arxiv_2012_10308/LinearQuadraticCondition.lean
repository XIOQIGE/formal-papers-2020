module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin
   Sheu, "On Separation of level sets for a pair of quadratic functions", arXiv:2012.10308,
   https://arxiv.org/abs/2012.10308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10308.HyperplaneReduction

/-!
# Linear-Quadratic Separation Characterization

Formalizes Lemma  (including `(i)–(iii)`, `(i)'–(iii)'`, and
its final equivalence between separating `{f = 0}` and separating `{f ≤ 0}` or `{-f ≤ 0}`) from
Section 2 of H.-Q. Nguyen, Y.-C. Chu, and R.-L. Sheu, "On Separation of level sets for a pair of
quadratic functions" (`arXiv:2012.10308`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_10308.SepLQCond`: canonical linear-quadratic separation condition
  `(i)–(iii)` for `(f, h)`.
- `Papers.arxiv_2012_10308.sepLQCond_of_separates`: necessity of
  `SepLQCond f h ∨ SepLQCond (-f) h` when `{h = 0}` separates `{f = 0}`.
- `Papers.arxiv_2012_10308.separation_LQ_condition_iff`: Lemma
   `(i)–(iii)` / `(i)'–(iii)'`.
- `Papers.arxiv_2012_10308.separates_zeroSet_iff_separates_le_or_neg_le`: Lemma
   (last sentence) — an affine `{h = 0}` separates `{f = 0}`
  if and only if it separates `{f ≤ 0}` or `{-f ≤ 0}`.

## Source correspondence

- `Sep-level_20210105.tex` (`arXiv:2012.10308`):
  - Lemma  (lines 539–594): `SepLQCond`,
    `sepLQCond_of_separates`, `separation_LQ_condition_iff`,
    `separates_zeroSet_iff_separates_le_or_neg_le`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2012_10308

section LinearQuadraticCondition

/-- Canonical linear-quadratic separation conditions `(i)–(iii)` for `(f, h)`. -/
def SepLQCond {n : ℕ} (f h : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (m : ℕ) (δ α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (c' : Fin n → ℝ) (c₀' : ℝ)
    (hn : 0 < n), 1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧ 0 < α ∧
    c' ⟨0, hn⟩ ≠ 0 ∧
    (∀ y : Fin n → ℝ, f (T y) = α * canonicalForm1 n 1 m δ 1 y) ∧
    (∀ y : Fin n → ℝ, h (T y) = c' ⟨0, hn⟩ * y ⟨0, hn⟩ +
      δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) + c₀') ∧
    (∀ y : Fin n → ℝ, -(δ * (∑ i : Fin n,
        if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' ⟨0, hn⟩) * y i else 0) +
        c₀' / c' ⟨0, hn⟩) ^ 2 +
      δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + 1 > 0)

/-- Definitional expansion of `SepLQCond`. -/
lemma sepLQCond_def {n : ℕ} (f h : (Fin n → ℝ) → ℝ) :
    SepLQCond f h =
      (∃ (m : ℕ) (δ α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (c' : Fin n → ℝ) (c₀' : ℝ)
        (hn : 0 < n), 1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧ 0 < α ∧
        c' ⟨0, hn⟩ ≠ 0 ∧
        (∀ y : Fin n → ℝ, f (T y) = α * canonicalForm1 n 1 m δ 1 y) ∧
        (∀ y : Fin n → ℝ, h (T y) = c' ⟨0, hn⟩ * y ⟨0, hn⟩ +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) + c₀') ∧
        (∀ y : Fin n → ℝ, -(δ * (∑ i : Fin n,
            if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' ⟨0, hn⟩) * y i else 0) +
            c₀' / c' ⟨0, hn⟩) ^ 2 +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + 1 > 0)) := by
  rfl

/-- Characterization lemma for `SepLQCond`. -/
@[simp, grind =]
lemma sepLQCond_iff {n : ℕ} (f h : (Fin n → ℝ) → ℝ) :
    SepLQCond f h ↔
      ∃ (m : ℕ) (δ α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (c' : Fin n → ℝ) (c₀' : ℝ)
        (hn : 0 < n), 1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧ 0 < α ∧
        c' ⟨0, hn⟩ ≠ 0 ∧
        (∀ y : Fin n → ℝ, f (T y) = α * canonicalForm1 n 1 m δ 1 y) ∧
        (∀ y : Fin n → ℝ, h (T y) = c' ⟨0, hn⟩ * y ⟨0, hn⟩ +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) + c₀') ∧
        (∀ y : Fin n → ℝ, -(δ * (∑ i : Fin n,
            if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' ⟨0, hn⟩) * y i else 0) +
            c₀' / c' ⟨0, hn⟩) ^ 2 +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + 1 > 0) := by
  rfl

private lemma sepLQCond_canonical {n m : ℕ} {δ : ℝ} {hn : 0 < n}
    {c' : Fin n → ℝ} {c₀' : ℝ} (hc0 : c' ⟨0, hn⟩ ≠ 0)
    (hpos : ∀ y : Fin n → ℝ, -(δ * (∑ i : Fin n,
        if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' ⟨0, hn⟩) * y i else 0) +
        c₀' / c' ⟨0, hn⟩) ^ 2 +
      δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + 1 > 0) :
    let hT : (Fin n → ℝ) → ℝ := fun y ↦ c' ⟨0, hn⟩ * y ⟨0, hn⟩ +
      δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) + c₀'
    (∀ y : Fin n → ℝ, hT y = 0 → 0 < canonicalForm1 n 1 m δ 1 y) ∧
      Separates {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0} hT ∧
      Separates {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0} hT := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  intro hT
  have hgt : ∀ y : Fin n → ℝ, hT y = 0 → 0 < canonicalForm1 n 1 m δ 1 y := by
    intro y hy
    have hsum : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' i₀) * y i else 0) =
        (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) / c' i₀ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> [ring; simp]
    have hy0 : y i₀ = -(δ * (∑ i : Fin n,
        if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' i₀) * y i else 0) + c₀' / c' i₀) := by
      rw [hsum]
      dsimp [hT] at hy
      change c' i₀ * y i₀ + δ * _ + c₀' = 0 at hy
      apply mul_left_cancel₀ hc0
      have hid : c' i₀ * -(δ * ((∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then
          c' i * y i else 0) / c' i₀) + c₀' / c' i₀) =
          -(δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) + c₀') := by
        rw [mul_neg, mul_add, mul_div_cancel₀ _ hc0, mul_left_comm, mul_div_cancel₀ _ hc0]
      change c' i₀ * y i₀ = _
      rw [hid]
      linarith
    have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) = y i₀ ^ 2 :=
      sum_ite_lt_one hn (fun i ↦ y i ^ 2)
    rw [canonicalForm1_apply, hs0, hy0, neg_sq]
    simpa [i₀] using hpos y
  let up : Fin n → ℝ := (1 : ℝ) • Pi.single i₀ 1
  let um : Fin n → ℝ := (-1 : ℝ) • Pi.single i₀ 1
  have hup_eq : canonicalForm1 n 1 m δ 1 up = 0 :=
    canonicalForm1_single_i0_eq_zero hn δ 1 (Or.inl rfl)
  have hum_eq : canonicalForm1 n 1 m δ 1 um = 0 :=
    canonicalForm1_single_i0_eq_zero hn δ (-1) (Or.inr rfl)
  have hzero_pos : 0 < -(c₀' / c' i₀) ^ 2 + 1 := by simpa using hpos 0
  have hsum_single (s : ℝ) : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then
      c' i * ((s • Pi.single i₀ (1 : ℝ)) i) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
      · have hii0 : i ≠ i₀ := fun h ↦ by
          have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
        simp [hi, hii0]
      · simp [hi]
  have hprod : hT up * hT um < 0 := by
    have hup_val : hT up = c' i₀ + c₀' := by
      dsimp only [hT]
      change c' i₀ * up i₀ + δ * _ + c₀' = c' i₀ + c₀'
      rw [hsum_single 1]; simp [up, i₀]
    have hum_val : hT um = -c' i₀ + c₀' := by
      dsimp only [hT]
      change c' i₀ * um i₀ + δ * _ + c₀' = -c' i₀ + c₀'
      rw [hsum_single (-1)]; simp [um, i₀]
    have hfact : (c' i₀ + c₀') * (-c' i₀ + c₀') = c' i₀ ^ 2 * ((c₀' / c' i₀) ^ 2 - 1) := by
      rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc0)]; ring
    rw [hup_val, hum_val, hfact]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc0) (by linarith)
  have hsep_eq : Separates {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0} hT := by
    rw [separates_zeroSet_iff]
    refine ⟨?_, up, hup_eq, um, hum_eq, hprod⟩
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hfy hy
    exact (hgt y hy).ne' hfy
  refine ⟨hgt, hsep_eq, ?_⟩
  rw [separates_iff]
  let L₁ : Set (Fin n → ℝ) := {y | canonicalForm1 n 1 m δ 1 y ≤ 0 ∧ hT y < 0}
  let L₂ : Set (Fin n → ℝ) := {y | canonicalForm1 n 1 m δ 1 y ≤ 0 ∧ 0 < hT y}
  have hL₁ : L₁.Nonempty := by
    rcases mul_neg_iff.mp hprod with ⟨_, hum⟩ | ⟨hup, _⟩
    · exact ⟨um, hum_eq.le, hum⟩
    · exact ⟨up, hup_eq.le, hup⟩
  have hL₂ : L₂.Nonempty := by
    rcases mul_neg_iff.mp hprod with ⟨hup, _⟩ | ⟨_, hum⟩
    · exact ⟨up, hup_eq.le, hup⟩
    · exact ⟨um, hum_eq.le, hum⟩
  refine ⟨L₁, L₂, hL₁, hL₂, ?_, fun u hu v hv ↦ mul_neg_of_neg_of_pos hu.2 hv.2⟩
  ext y
  simp only [L₁, L₂, mem_union, mem_ofPred_eq]
  constructor
  · intro hle
    rcases lt_or_gt_of_ne (fun hy ↦ not_le_of_gt (hgt y hy) hle) with hlt | hgt'
    · exact Or.inl ⟨hle, hlt⟩
    · exact Or.inr ⟨hle, hgt'⟩
  · rintro (⟨hle, _⟩ | ⟨hle, _⟩) <;> exact hle

/-- Either `(f, h)` or `(-f, h)` satisfies `SepLQCond` whenever the hyperplane `{h = 0}` separates
`{f = 0}`. -/
lemma sepLQCond_of_separates {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {a : Fin n → ℝ} (a₀ : ℝ) {c : Fin n → ℝ} (c₀ : ℝ)
    (hsep : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}
      (fun x ↦ c ⬝ᵥ x + c₀)) :
    SepLQCond (Matrix.inhomogQuad A a a₀) (fun x ↦ c ⬝ᵥ x + c₀) ∨
      SepLQCond (-Matrix.inhomogQuad A a a₀) (fun x ↦ c ⬝ᵥ x + c₀) := by
  classical
  let f := Matrix.inhomogQuad A a a₀
  let h : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
  have hh_cont : Continuous h := by simp only [h, dotProduct]; fun_prop
  have hne := hsep.isNonConstantQuad_of_zeroSet hh_cont
  have hdis := hsep.not_isPreconnected hh_cont.continuousOn
  obtain ⟨m, δ, α, s, T, hn, hm1, hmn, hδ, hδ0, hα, hs, hT, _⟩ :=
    exists_two_components_eq_of_not_isPreconnected hA hne a₀ hdis
  let i₀ : Fin n := ⟨0, hn⟩
  let x₀ := T 0
  let L := T.linear
  let c' : Fin n → ℝ := fun i ↦ c ⬝ᵥ L (Pi.single i 1)
  let c₀' : ℝ := h x₀
  have hTy (y : Fin n → ℝ) : T y = L y + x₀ := by simpa [L, x₀] using T.map_vadd 0 y
  have hhT (y : Fin n → ℝ) : h (T y) = c' ⬝ᵥ y + c₀' := by
    have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hdot : c ⬝ᵥ L y = c' ⬝ᵥ y := by
      calc c ⬝ᵥ L y
          = c ⬝ᵥ L (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) := by nth_rw 1 [hy]
        _ = ∑ i : Fin n, y i * c' i := by
            simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, c']
        _ = c' ⬝ᵥ y := by simp only [dotProduct, mul_comm]
    simp only [h, hTy y, dotProduct_add, hdot, c₀']; ring
  have hsep_std : Separates {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0}
      (fun y ↦ c' ⬝ᵥ y + c₀') := by
    have hsep_sf : Separates {x : Fin n → ℝ | (s * f x) = 0} h := by
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have heq : {x : Fin n → ℝ | s * f x = 0} = {x : Fin n → ℝ | f x = 0} := by
        ext x; simp [mul_eq_zero, hs0]
      rwa [heq]
    simpa [hhT] using (HasAffineScaledForm.separates_eq_iff hα hT (h := h)).mp hsep_sf
  have hdisj_std := hsep_std.disjoint_zeroSet
  have hC₁ := isConnected_canonicalForm1_eq_neg n m δ hn hδ
  have hC₂ := isConnected_canonicalForm1_eq_pos n m δ hn hδ
  have hunion := union_canonicalForm1_eq_neg_pos n m δ hn hδ
  have hh_cont_std : Continuous (fun y : Fin n → ℝ ↦ c' ⬝ᵥ y + c₀') := by
    simp only [dotProduct]; fun_prop
  have hsign := hsep_std.sign_components hh_cont_std.continuousOn hC₁ hC₂ hunion.symm
  have hc0 : c' i₀ ≠ 0 := by
    intro hc0z
    have hne_c' : ∃ i : Fin n, c' i ≠ 0 := by
      by_contra! hz
      obtain ⟨⟨u, _, hupos⟩, ⟨v, _, hvneg⟩⟩ := hsep_std.twoSidedSlater
      have hu0 : c' ⬝ᵥ u + c₀' = c₀' := by simp [dotProduct, hz]
      have hv0 : c' ⬝ᵥ v + c₀' = c₀' := by simp [dotProduct, hz]
      linarith
    obtain ⟨i, hi⟩ := hne_c'
    have hii0 : i ≠ i₀ := fun h ↦ by subst h; exact hi hc0z
    let e0 : Fin n → ℝ := Pi.single i₀ 1
    let ei : Fin n → ℝ := Pi.single i 1
    have hkill : ∀ y₀ : ℝ, c' ⬝ᵥ (y₀ • e0 + (-c₀' / c' i) • ei) + c₀' = 0 := fun y₀ ↦ by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, e0, ei, dotProduct_single, mul_one,
        hc0z, mul_zero, zero_add]
      field_simp [hi]; ring
    by_cases him : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m ∧ δ = 1
    · let r := Real.sqrt (1 + (c₀' / c' i) ^ 2)
      let sp : Fin n → ℝ := r • e0 + (-c₀' / c' i) • ei
      have hsp_eq : canonicalForm1 n 1 m δ 1 sp = 0 := by
        have hs0 : (∑ j : Fin n, if (j : ℕ) < 1 then sp j ^ 2 else 0) = r ^ 2 := by
          rw [sum_ite_lt_one hn]; change sp i₀ ^ 2 = r ^ 2
          simp [sp, e0, ei, hii0.symm]
        have hs1 : (∑ j : Fin n, if 1 ≤ (j : ℕ) ∧ (j : ℕ) < m then sp j ^ 2 else 0) =
            (c₀' / c' i) ^ 2 := by
          rw [Finset.sum_eq_single i]
          · simp only [him.1, him.2, and_self, ↓reduceIte, sp, e0, ei, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hii0, Pi.single_eq_same, mul_zero,
              zero_add, mul_one, neg_div, even_two, Even.neg_pow]
          · intro j _ hji
            by_cases hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < m
            · have hj0 : j ≠ i₀ := fun h ↦ by
                have := congrArg Fin.val h; change (j : ℕ) = 0 at this; omega
              simp [hj, sp, e0, ei, hj0, hji]
            · simp [hj]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        rw [canonicalForm1_apply, hs0, hs1, him.2.2, one_mul, Real.sq_sqrt (by positivity)]; ring
      have hmem : sp ∈ {y | canonicalForm1 n 1 m δ 1 y = 0} ∩ {y | c' ⬝ᵥ y + c₀' = 0} :=
        ⟨hsp_eq, hkill r⟩
      rw [hdisj_std] at hmem; exact hmem
    · let sp : Fin n → ℝ := (1 : ℝ) • e0 + (-c₀' / c' i) • ei
      have hsp_eq : canonicalForm1 n 1 m δ 1 sp = 0 := by
        have hs0 : (∑ j : Fin n, if (j : ℕ) < 1 then sp j ^ 2 else 0) = 1 := by
          rw [sum_ite_lt_one hn]; change sp i₀ ^ 2 = 1
          simp [sp, e0, ei, hii0.symm]
        have hs1 : δ * (∑ j : Fin n, if 1 ≤ (j : ℕ) ∧ (j : ℕ) < m then sp j ^ 2 else 0) = 0 := by
          rcases hδ with rfl | rfl
          · simp
          · have hnot : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) < m) := fun h ↦ him ⟨h.1, h.2, rfl⟩
            have h0 : (∑ j : Fin n,
                if 1 ≤ (j : ℕ) ∧ (j : ℕ) < m then sp j ^ 2 else 0) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                by_cases hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) < m
                · have hj0 : j ≠ i₀ := fun h ↦ by
                    have := congrArg Fin.val h; change (j : ℕ) = 0 at this; omega
                  have hji : j ≠ i := fun h ↦ by subst h; exact hnot hj
                  simp [hj, sp, e0, ei, hj0, hji]
                · simp [hj]
            rw [h0, mul_zero]
        rw [canonicalForm1_apply, hs0, hs1, add_zero, neg_add_cancel]
      have hmem : sp ∈ {y | canonicalForm1 n 1 m δ 1 y = 0} ∩ {y | c' ⬝ᵥ y + c₀' = 0} :=
        ⟨hsp_eq, hkill 1⟩
      rw [hdisj_std] at hmem; exact hmem
  have htail_c' : ∀ j : Fin n, m ≤ (j : ℕ) → c' j = 0 := by
    intro j hj
    by_contra hcj
    have hj0 : j ≠ i₀ := fun h ↦ by
      have := congrArg Fin.val h; change (j : ℕ) = 0 at this; omega
    let wp : Fin n → ℝ := Pi.single i₀ 1 + (-c' i₀ / c' j) • Pi.single j 1
    let wm : Fin n → ℝ := -wp
    have hu_zero : ∀ k : Fin n, (k : ℕ) < m → ((-c' i₀ / c' j) • Pi.single j (1 : ℝ)) k = 0 :=
      fun k hk ↦ by
        have hkj : k ≠ j := fun h ↦ by subst h; omega
        simp [hkj]
    have hwp_eq : canonicalForm1 n 1 m δ 1 wp = 0 := by
      simpa [wp] using canonicalForm1_add_tail_eq_zero hn hm1 δ hu_zero 1 1 (Or.inl rfl)
    have hwm_eq : canonicalForm1 n 1 m δ 1 wm = 0 := by
      have hcan_neg : canonicalForm1 n 1 m δ 1 (-wp) = canonicalForm1 n 1 m δ 1 wp := by
        simp [canonicalForm1_apply]
      simpa [wm, hcan_neg] using hwp_eq
    have hwp_pos : 0 < wp i₀ := by simp [wp, i₀, hj0.symm]
    have hwm_neg : wm i₀ < 0 := by simp [wm, i₀, hwp_pos]
    have hwp_val : c' ⬝ᵥ wp + c₀' = c₀' := by
      simp only [wp, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
      field_simp [hcj]; ring
    have hwm_val : c' ⬝ᵥ wm + c₀' = c₀' := by
      simp only [wm, wp, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_single, mul_one]
      field_simp [hcj]; ring
    have hprod_lt : (c' ⬝ᵥ wm + c₀') * (c' ⬝ᵥ wp + c₀') < 0 := by
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mul_neg_of_neg_of_pos (h1 wm ⟨hwm_eq, hwm_neg⟩) (h2 wp ⟨hwp_eq, hwp_pos⟩)
      · exact mul_neg_of_pos_of_neg (h1 wm ⟨hwm_eq, hwm_neg⟩) (h2 wp ⟨hwp_eq, hwp_pos⟩)
    rw [hwm_val, hwp_val] at hprod_lt
    nlinarith [sq_nonneg c₀']
  have hhT_red (y : Fin n → ℝ) :
      h (T y) = c' i₀ * y i₀ +
        δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) + c₀' := by
    rw [hhT y]
    have hdot_eq : c' ⬝ᵥ y = c' i₀ * y i₀ +
        δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) := by
      have hi0_eq : c' i₀ * y i₀ = ∑ i : Fin n, if i = i₀ then c' i * y i else 0 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro hi'; exact absurd (Finset.mem_univ i₀) hi'
      rw [hi0_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hii0 : i = i₀
      · subst hii0; dsimp only [i₀]; simp
      · have hi1 : 1 ≤ (i : ℕ) := by
          by_contra! hlt; exact hii0 (Fin.ext (by change (i : ℕ) = 0; omega))
        by_cases him : (i : ℕ) < m
        · rcases hδ with rfl | rfl
          · have := hδ0 rfl; omega
          · simp [hii0, hi1, him]
        · simp [hii0, him, htail_c' i (by omega)]
    rw [hdot_eq]
  have hpos_iii : ∀ y : Fin n → ℝ, -(δ * (∑ i : Fin n,
      if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' i₀) * y i else 0) + c₀' / c' i₀) ^ 2 +
      δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + 1 > 0 := by
    let F : (Fin n → ℝ) → ℝ := fun y ↦ -(δ * (∑ i : Fin n,
      if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' i₀) * y i else 0) + c₀' / c' i₀) ^ 2 +
      δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + 1
    have hF_cont : Continuous F := by
      have heq : F = fun y ↦ -((∑ i : Fin n, (if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then
          δ * (c' i / c' i₀) else 0) * y i) + c₀' / c' i₀) ^ 2 +
          δ * (∑ i : Fin n, (if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (1 : ℝ) else 0) * y i ^ 2) + 1 := by
        ext y
        have hS₁ : δ * (∑ i : Fin n,
            if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' i₀) * y i else 0) =
            ∑ i : Fin n, (if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then δ * (c' i / c' i₀) else 0) * y i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        have hS₂ : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) =
            ∑ i : Fin n, (if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (1 : ℝ) else 0) * y i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
        simp only [F, hS₁, hS₂]
      rw [heq]; fun_prop
    have hF_ne0 : ∀ y : Fin n → ℝ, F y ≠ 0 := fun y hy ↦ by
      let y' : Fin n → ℝ := Function.update y i₀ (-(δ * (∑ i : Fin n,
        if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (c' i / c' i₀) * y i else 0) + c₀' / c' i₀))
      have hFy' : canonicalForm1 n 1 m δ 1 y' = F y := by
        have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then y' i ^ 2 else 0) = y' i₀ ^ 2 :=
          sum_ite_lt_one hn (fun i ↦ y' i ^ 2)
        have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y' i ^ 2 else 0) =
            (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
            · have hii0 : i ≠ i₀ := fun h ↦ by
                have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
              simp [hi, y', hii0]
            · simp [hi]
        rw [canonicalForm1_apply, hs0, hs1]
        dsimp only [y', F]; rw [Function.update_self]; ring
      have hcy' : c' ⬝ᵥ y' + c₀' = 0 := by
        have hdot := (hhT y').symm.trans (hhT_red y')
        have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y' i else 0) =
            (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
            · have hii0 : i ≠ i₀ := fun h ↦ by
                have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
              simp [hi, y', hii0]
            · simp [hi]
        rw [hdot, hs1]; simp only [y', Function.update_self]
        have hs2 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then
            (c' i / c' i₀) * y i else 0) =
            (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * y i else 0) / c' i₀ := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> [ring; simp]
        rw [hs2]; field_simp [hc0]; ring
      have hmem : y' ∈ {z | canonicalForm1 n 1 m δ 1 z = 0} ∩ {z | c' ⬝ᵥ z + c₀' = 0} :=
        ⟨hFy'.trans hy, hcy'⟩
      rw [hdisj_std] at hmem; exact hmem
    have hF0_pos : 0 < F 0 := by
      let up : Fin n → ℝ := (1 : ℝ) • Pi.single i₀ 1
      let um : Fin n → ℝ := (-1 : ℝ) • Pi.single i₀ 1
      have hup_eq := canonicalForm1_single_i0_eq_zero (m := m) hn δ 1 (Or.inl rfl)
      have hum_eq := canonicalForm1_single_i0_eq_zero (m := m) hn δ (-1) (Or.inr rfl)
      have hup_pos : 0 < up i₀ := by simp [up, i₀]
      have hum_neg : um i₀ < 0 := by simp [um, i₀]
      have hprod : (c' ⬝ᵥ um + c₀') * (c' ⬝ᵥ up + c₀') < 0 := by
        rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_neg_of_neg_of_pos (h1 um ⟨hum_eq, hum_neg⟩) (h2 up ⟨hup_eq, hup_pos⟩)
        · exact mul_neg_of_pos_of_neg (h1 um ⟨hum_eq, hum_neg⟩) (h2 up ⟨hup_eq, hup_pos⟩)
      have hum_val : c' ⬝ᵥ um + c₀' = -c' i₀ + c₀' := by simp [um, dotProduct_single, i₀]
      have hup_val : c' ⬝ᵥ up + c₀' = c' i₀ + c₀' := by simp [up, dotProduct_single, i₀]
      rw [hum_val, hup_val] at hprod
      have hF0 : F 0 = -(c₀' / c' i₀) ^ 2 + 1 := by simp [F]
      rw [hF0]
      have hfact : (-c' i₀ + c₀') * (c' i₀ + c₀') = c' i₀ ^ 2 * ((c₀' / c' i₀) ^ 2 - 1) := by
        rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc0)]; ring
      rw [hfact] at hprod
      have hlt : (c₀' / c' i₀) ^ 2 - 1 < 0 := neg_of_mul_neg_right hprod (sq_nonneg _)
      linarith
    have hdisjF : (Set.univ : Set (Fin n → ℝ)) ∩ {y | F y = 0} = ∅ := by
      ext y; simp [hF_ne0 y]
    intro y
    have hpos := ivt_sign_of_isPreconnected isPreconnected_univ hF_cont.continuousOn 0 hdisjF
      y trivial 0 trivial
    simp only [sub_zero] at hpos
    exact pos_of_mul_pos_left hpos hF0_pos.le
  rcases hs with rfl | rfl
  · refine Or.inl ⟨m, δ, α, T, c', c₀', hn, hm1, hmn, hδ, hδ0, hα, hc0, ?_, hhT_red, hpos_iii⟩
    simpa using hT
  · refine Or.inr ⟨m, δ, α, T, c', c₀', hn, hm1, hmn, hδ, hδ0, hα, hc0, ?_, hhT_red, hpos_iii⟩
    intro y
    simpa [Pi.neg_apply, neg_one_mul] using hT y

/-- Characterization of linear-quadratic separation: an affine hyperplane `{h = 0}`
(`h x = c ⬝ᵥ x + c₀`) separates `{f = 0}` for a symmetric quadratic `f` if and only if
either `(f, h)` or `(-f, h)` satisfies `SepLQCond`. -/
theorem separation_LQ_condition_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a : Fin n → ℝ) (a₀ : ℝ) (c : Fin n → ℝ) (c₀ : ℝ) :
    let f := Matrix.inhomogQuad A a a₀
    let h : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
    Separates {x : Fin n → ℝ | f x = 0} h ↔ SepLQCond f h ∨ SepLQCond (-f) h := by
  intro f h
  refine ⟨sepLQCond_of_separates hA a₀ c₀, ?_⟩
  rintro (⟨m, δ, α, T, c', c₀', hn, hm1, hmn, hδ, hδ0, hα, hc0, hfT, hhT, hpos⟩ |
      ⟨m, δ, α, T, c', c₀', hn, hm1, hmn, hδ, hδ0, hα, hc0, hfT, hhT, hpos⟩)
  · have hstd := (sepLQCond_canonical hc0 hpos).2.1
    rw [HasAffineScaledForm.separates_eq_iff hα hfT]
    simpa [hhT] using hstd
  · have hstd := (sepLQCond_canonical hc0 hpos).2.1
    have heq : {x : Fin n → ℝ | f x = 0} = {x : Fin n → ℝ | (-f) x = 0} := by ext x; simp
    rw [heq, HasAffineScaledForm.separates_eq_iff hα hfT]
    simpa [hhT] using hstd

private lemma separates_zeroSet_of_separates_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ) (c : Fin n → ℝ) (c₀ : ℝ)
    (hsep_le : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0}
      (fun x ↦ c ⬝ᵥ x + c₀)) :
    Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} (fun x ↦ c ⬝ᵥ x + c₀) := by
  let f := Matrix.inhomogQuad A a a₀
  let h : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
  have hh_cont : Continuous h := by simp only [h, dotProduct]; fun_prop
  have hdis : ¬ IsPreconnected {x : Fin n → ℝ | f x ≤ 0} :=
    hsep_le.not_isPreconnected hh_cont.continuousOn
  have hne : IsNonConstantQuad A a := by
    by_contra hcon
    simp only [isNonConstantQuad_iff, not_or, not_ne_iff] at hcon
    have hset : {x : Fin n → ℝ | f x ≤ 0} = {x : Fin n → ℝ | a₀ ≤ 0} := by
      ext x; simp [f, Matrix.inhomogQuad_apply, hcon.1, hcon.2]
    rw [hset] at hdis
    by_cases ha₀ : a₀ ≤ 0
    · simp only [ha₀, ofPred_true] at hdis; exact hdis isPreconnected_univ
    · simp only [ha₀, ofPred_false] at hdis; exact hdis isPreconnected_empty
  obtain ⟨m, δ, α, T, hn, _, _, hδ, _, _, hT, hC₁, hC₂, _, hunion, _⟩ :=
    exists_two_components_le_of_not_isPreconnected hA hne a₀ hdis
  have hsign := hsep_le.sign_components hh_cont.continuousOn hC₁ hC₂ hunion.symm
  let i₀ : Fin n := ⟨0, hn⟩
  let up : Fin n → ℝ := T ((1 : ℝ) • Pi.single i₀ 1)
  let um : Fin n → ℝ := T ((-1 : ℝ) • Pi.single i₀ 1)
  have hcan1 := canonicalForm1_single_i0_eq_zero (m := m) hn δ 1 (Or.inl rfl)
  have hcan2 := canonicalForm1_single_i0_eq_zero (m := m) hn δ (-1) (Or.inr rfl)
  have hup_eq : f up = 0 := by dsimp only [f, up, i₀]; rw [hT, hcan1, mul_zero]
  have hum_eq : f um = 0 := by dsimp only [f, um, i₀]; rw [hT, hcan2, mul_zero]
  have hupC2 : up ∈ {x : Fin n → ℝ | f x ≤ 0 ∧ 0 < T.symm x i₀} :=
    ⟨hup_eq.le, by simp [up, i₀]⟩
  have humC1 : um ∈ {x : Fin n → ℝ | f x ≤ 0 ∧ T.symm x i₀ < 0} :=
    ⟨hum_eq.le, by simp [um, i₀]⟩
  have hprod : h um * h up < 0 := by
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_neg_of_pos (h1 um humC1) (h2 up hupC2)
    · exact mul_neg_of_pos_of_neg (h1 um humC1) (h2 up hupC2)
  rw [separates_zeroSet_iff]
  refine ⟨?_, um, hum_eq, up, hup_eq, hprod⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hfx hx
  have hmem : x ∈ {y | f y ≤ 0} ∩ {y | h y = 0} := ⟨hfx.le, hx⟩
  rw [hsep_le.disjoint_zeroSet] at hmem
  exact hmem

/-- Sublevel equivalence for hyperplane separation: an affine hyperplane `{h = 0}`
(`h x = c ⬝ᵥ x + c₀`) separates `{f = 0}` if and only if `{h = 0}` separates `{f ≤ 0}` or
`{h = 0}` separates `{-f ≤ 0}`. -/
theorem separates_zeroSet_iff_separates_le_or_neg_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ) (c : Fin n → ℝ) (c₀ : ℝ) :
    let f := Matrix.inhomogQuad A a a₀
    let h : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
    Separates {x : Fin n → ℝ | f x = 0} h ↔
      Separates {x : Fin n → ℝ | f x ≤ 0} h ∨ Separates {x : Fin n → ℝ | (-f) x ≤ 0} h := by
  intro f h
  constructor
  · intro hsep
    rcases sepLQCond_of_separates hA a₀ c₀ hsep with
        ⟨m, δ, α, T, c', c₀', hn, _, _, hδ, _, hα, hc0, hfT, hhT, hpos⟩ |
        ⟨m, δ, α, T, c', c₀', hn, _, _, hδ, _, hα, hc0, hfT, hhT, hpos⟩
    · refine Or.inl ?_
      have hstd := (sepLQCond_canonical hc0 hpos).2.2
      rw [HasAffineScaledForm.separates_le_iff hα hfT]
      simpa [h, hhT] using hstd
    · refine Or.inr ?_
      have hstd := (sepLQCond_canonical hc0 hpos).2.2
      rw [HasAffineScaledForm.separates_le_iff hα hfT]
      simpa [h, hhT] using hstd
  · rintro (hsep_le | hsep_ge)
    · exact separates_zeroSet_of_separates_le hA a a₀ c c₀ hsep_le
    · have hneg_eq : (-f) = Matrix.inhomogQuad (-A) (-a) (-a₀) :=
        funext fun x ↦ (Matrix.inhomogQuad_neg A a a₀ x).symm
      rw [hneg_eq] at hsep_ge
      have hres := separates_zeroSet_of_separates_le hA.neg (-a) (-a₀) c c₀ hsep_ge
      have heq : {x : Fin n → ℝ | Matrix.inhomogQuad (-A) (-a) (-a₀) x = 0} =
          {x : Fin n → ℝ | f x = 0} := by
        ext x; rw [← hneg_eq]; simp
      rwa [heq] at hres

end LinearQuadraticCondition

end Papers.arxiv_2012_10308
