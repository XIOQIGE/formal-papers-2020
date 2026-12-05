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
public import Papers.arxiv_2002_04282.UltimatePeriodicity

/-!
# Rational Lines and Finiteness of Singular Points Along Rational Lines

Rational lines in $\mathbb{R}^n$, equivalence between hyperplane-intersection and rational
point-direction descriptions, one-dimensional parameterization of intersections with rational lines,
and finiteness of singular points for $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable
relations whose intersections with all rational lines are $\langle \mathbb{R}, +, <, 1
\rangle$-definable (Section 8 core) for Alexis Bès and Christian Choffrut, *"Theories of real
addition with and without a predicate for integers"* (`arXiv:2002.04282v1`), under standard Lean
axioms.

## Main declarations

- `IsRationalLine`, `isRationalLine_iff_exists_rat_point_dir`, `IsRationalLine.isSmallDefinable`,
  `isSmallDefinable_inter_lineDir_rat_iff`: rational lines in $\mathbb{R}^n$, definability in
  $\langle \mathbb{R}, +, <, 1 \rangle$, and 1D rational-line parameterization.
- `IsLargeDefinable.finite_singularPoints_of_inter_rationalLines_isSmallDefinable`: Lemma 8.2
  (`\label{le:}`).

## Source correspondence

- Section 8 (`\label{sec:combinatorial-characterization}`): rational lines (lines 1888–1889) and
  Lemma `\label{le:}` (lines 1906–1989).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

/-! ### Rational Lines in $\mathbb{R}^n$ -/

private lemma isSmallDefinable_ratLinearEq {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    IsSmallDefinable {x : Fin n → ℝ | evalRatLinear a x = (b : ℝ)} := by
  have h : {x : Fin n → ℝ | evalRatLinear a x = (b : ℝ)} =
      ratWeakHalfSpace a b ∩ ratWeakHalfSpace (-a) (-b) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ratWeakHalfSpace_iff, evalRatLinear_neg,
      Rat.cast_neg]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [h]
  exact (isSmallDefinable_ratWeakHalfSpace a b).inter (isSmallDefinable_ratWeakHalfSpace (-a) (-b))

/-- A subset $\ell \subseteq \mathbb{R}^n$ is a rational line if it is a line (`lineDir v x₀` with
$v \ne 0$) and is the intersection of finitely many hyperplanes with rational coefficients
(Section 8, lines 1888–1889). -/
def IsRationalLine {n : ℕ} (ℓ : Set (Fin n → ℝ)) : Prop :=
  (∃ x₀ v : Fin n → ℝ, v ≠ 0 ∧ ℓ = lineDir v x₀) ∧
    ∃ H : Finset ((Fin n → ℚ) × ℚ), ℓ = ⋂ p ∈ H, {x | evalRatLinear p.1 x = (p.2 : ℝ)}

lemma isRationalLine_def {n : ℕ} (ℓ : Set (Fin n → ℝ)) :
    IsRationalLine ℓ =
      ((∃ x₀ v : Fin n → ℝ, v ≠ 0 ∧ ℓ = lineDir v x₀) ∧
        ∃ H : Finset ((Fin n → ℚ) × ℚ), ℓ = ⋂ p ∈ H, {x | evalRatLinear p.1 x = (p.2 : ℝ)}) := by
  rfl

@[grind =]
lemma isRationalLine_iff {n : ℕ} {ℓ : Set (Fin n → ℝ)} :
    IsRationalLine ℓ ↔
      (∃ x₀ v : Fin n → ℝ, v ≠ 0 ∧ ℓ = lineDir v x₀) ∧
        ∃ H : Finset ((Fin n → ℚ) × ℚ), ℓ = ⋂ p ∈ H, {x | evalRatLinear p.1 x = (p.2 : ℝ)} := by
  rfl

/-- Every rational line is definable in $\langle \mathbb{R}, +, <, 1 \rangle$ (Section 8, line
1889). -/
theorem IsRationalLine.isSmallDefinable {n : ℕ} {ℓ : Set (Fin n → ℝ)} (hℓ : IsRationalLine ℓ) :
    IsSmallDefinable ℓ := by
  rcases hℓ.2 with ⟨H, rfl⟩
  exact isSmallDefinable_biInter_finset (fun p ↦ isSmallDefinable_ratLinearEq p.1 p.2) H

/-- Characterization of rational lines in $\mathbb{R}^n$: $\ell$ is a rational line if and only if
$\ell = L_{q_1}(q_0)$ for a rational basepoint $q_0 \in \mathbb{Q}^n$ and a nonzero rational
direction $q_1 \in \mathbb{Q}^n \setminus \{0\}$. -/
theorem isRationalLine_iff_exists_rat_point_dir {n : ℕ} {ℓ : Set (Fin n → ℝ)} :
    IsRationalLine ℓ ↔
      ∃ (q₀ q₁ : Fin n → ℚ), q₁ ≠ 0 ∧
        ℓ = lineDir (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₀ i : ℝ)) := by
  constructor
  · intro hℓ
    have hℓ_small : IsSmallDefinable ℓ := hℓ.isSmallDefinable
    rcases hℓ.1 with ⟨x₀, v, hv_ne, rfl⟩
    have hℓ_ne : (lineDir v x₀).Nonempty := ⟨x₀, self_mem_lineDir v x₀⟩
    rcases hℓ_small.exists_rat_mem hℓ_ne with ⟨q₀, hq₀_mem⟩
    let y₀ : Fin n → ℝ := fun i ↦ (q₀ i : ℝ)
    have hℓ_y₀ : lineDir v x₀ = lineDir v y₀ := (lineDir_eq_of_mem hq₀_mem).symm
    let L₀ : Set (Fin n → ℝ) :=
      {w | (fun j ↦ evalRatLinear (Pi.single j 1) w + (q₀ j : ℝ)) ∈ lineDir v x₀} \ {0}
    have hL₀_small : IsSmallDefinable L₀ :=
      (hℓ_small.preimage_ratAffine (fun j ↦ Pi.single j 1) q₀).sdiff
        IsHomogRatConeAtOrigin.singleton_origin.isSmallDefinable
    have hv_in : v ∈ L₀ := by
      refine ⟨?_, Set.mem_singleton_iff.not.mpr hv_ne⟩
      change (fun j ↦ evalRatLinear (Pi.single j 1) v + (q₀ j : ℝ)) ∈ lineDir v x₀
      have hsum : (fun j ↦ evalRatLinear (Pi.single j 1) v + (q₀ j : ℝ)) = y₀ + (1 : ℝ) • v := by
        ext j; simp [y₀]; ring
      rw [hsum, hℓ_y₀]
      exact add_smul_mem_lineDir v y₀ 1
    rcases hL₀_small.exists_rat_mem ⟨v, hv_in⟩ with ⟨q₁, hq₁_mem, hq₁_neR⟩
    let y₁ : Fin n → ℝ := fun i ↦ (q₁ i : ℝ)
    have hy₁_ne : y₁ ≠ 0 := Set.mem_singleton_iff.not.mp hq₁_neR
    have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hy₁_ne (by ext i; simp [y₁, h0])
    have hy₀_y₁ : y₀ + y₁ ∈ lineDir v y₀ := by
      rw [← hℓ_y₀]
      have hsum1 : (fun j ↦ evalRatLinear (Pi.single j 1) y₁ + (q₀ j : ℝ)) = y₀ + y₁ := by
        ext j; simp [y₀, y₁]; ring
      exact hsum1 ▸ hq₁_mem
    rcases mem_lineDir_iff.mp hy₀_y₁ with ⟨c, hc⟩
    have hy₁_eq : y₁ = c • v := by
      ext j; have hj := congr_fun hc j; simp only [Pi.add_apply] at hj; linarith
    have hc_ne : c ≠ 0 := fun h0 ↦ hy₁_ne (by rw [hy₁_eq, h0, zero_smul])
    refine ⟨q₀, q₁, hq₁_ne, hℓ_y₀.trans ?_⟩
    ext z
    simp only [mem_lineDir_iff]
    change (∃ α : ℝ, z = y₀ + α • v) ↔ ∃ α : ℝ, z = y₀ + α • y₁
    rw [hy₁_eq]
    exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β / c, by rw [hβ, smul_smul, div_mul_cancel₀ _ hc_ne]⟩,
      fun ⟨β, hβ⟩ ↦ ⟨β * c, by rw [hβ, mul_smul]⟩⟩
  · rintro ⟨q₀, q₁, hq₁_ne, rfl⟩
    classical
    rcases Function.ne_iff.mp hq₁_ne with ⟨i₀, hi₀⟩
    let y₀ : Fin n → ℝ := fun i ↦ (q₀ i : ℝ)
    let y₁ : Fin n → ℝ := fun i ↦ (q₁ i : ℝ)
    have hy₁_i₀ : y₁ i₀ ≠ 0 := by dsimp [y₁]; exact_mod_cast hi₀
    have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ hy₁_i₀ (by simp [h0])
    let rowA (i : Fin n) : Fin n → ℚ := q₁ i₀ • Pi.single i 1 - q₁ i • Pi.single i₀ 1
    let rowB (i : Fin n) : ℚ := q₁ i₀ * q₀ i - q₁ i * q₀ i₀
    let H : Finset ((Fin n → ℚ) × ℚ) := (Finset.univ.erase i₀).image fun i ↦ (rowA i, rowB i)
    refine ⟨⟨y₀, y₁, hy₁_ne, rfl⟩, H, ?_⟩
    ext x
    simp only [mem_lineDir_iff, Set.mem_iInter, Set.mem_ofPred_eq, H, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    have hrow (i : Fin n) :
        evalRatLinear (rowA i) x = (q₁ i₀ : ℝ) * x i - (q₁ i : ℝ) * x i₀ := by
      simp [rowA, evalRatLinear_sub, evalRatLinear_smul, evalRatLinear_single]
    constructor
    · rintro ⟨α, rfl⟩ i _
      rw [hrow i]
      dsimp only [y₀, y₁, rowB]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · intro hH
      refine ⟨(x i₀ - (q₀ i₀ : ℝ)) / (q₁ i₀ : ℝ), ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hii₀ : i = i₀
      · subst hii₀
        rw [div_mul_cancel₀ _ hy₁_i₀]; ring
      · have hi_eq := hH i hii₀
        rw [hrow i] at hi_eq
        have hb_cast : (rowB i : ℝ) = (q₁ i₀ : ℝ) * (q₀ i : ℝ) - (q₁ i : ℝ) * (q₀ i₀ : ℝ) := by
          dsimp [rowB]; push_cast; rfl
        rw [hb_cast] at hi_eq
        have hmul :
            (q₁ i₀ : ℝ) * ((q₀ i : ℝ) + (x i₀ - (q₀ i₀ : ℝ)) / (q₁ i₀ : ℝ) * (q₁ i : ℝ)) =
              (q₁ i₀ : ℝ) * x i := by
          calc
            (q₁ i₀ : ℝ) * ((q₀ i : ℝ) + (x i₀ - (q₀ i₀ : ℝ)) / (q₁ i₀ : ℝ) * (q₁ i : ℝ))
              = (q₁ i₀ : ℝ) * (q₀ i : ℝ) +
                  ((q₁ i₀ : ℝ) * ((x i₀ - (q₀ i₀ : ℝ)) / (q₁ i₀ : ℝ))) * (q₁ i : ℝ) := by ring
            _ = (q₁ i₀ : ℝ) * (q₀ i : ℝ) + (x i₀ - (q₀ i₀ : ℝ)) * (q₁ i : ℝ) := by
                rw [mul_div_cancel₀ _ hy₁_i₀]
            _ = (q₁ i₀ : ℝ) * x i := by linarith
        exact mul_left_cancel₀ hy₁_i₀ hmul.symm

/-- One-dimensional rational parameterization of $X \cap \ell$: for $q_0, q_1 \in \mathbb{Q}^n$
with $q_1 \ne 0$ and $\ell = L_{q_1}(q_0)$, $X \cap \ell$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable if and only if
$\{u \in \mathbb{R}^1 \mid q_0 + u_0 q_1 \in X\}$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem isSmallDefinable_inter_lineDir_rat_iff {n : ℕ} {X ℓ : Set (Fin n → ℝ)}
    {q₀ q₁ : Fin n → ℚ} (hq₁ : q₁ ≠ 0)
    (hℓ : ℓ = lineDir (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₀ i : ℝ))) :
    IsSmallDefinable (X ∩ ℓ) ↔
      IsSmallDefinable {u : Fin 1 → ℝ | (fun i ↦ (q₀ i : ℝ) + u 0 * (q₁ i : ℝ)) ∈ X} := by
  constructor
  · intro hXℓ
    convert hXℓ.preimage_ratAffine (fun i _ ↦ q₁ i) q₀ using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, evalRatLinear_def, Fin.sum_univ_one]
    have hmem_ℓ : (fun i ↦ (q₁ i : ℝ) * u 0 + (q₀ i : ℝ)) ∈ ℓ := by
      rw [hℓ, mem_lineDir_iff]
      refine ⟨u 0, ?_⟩
      ext i; simp [mul_comm, add_comm]
    have hfun : (fun i ↦ (q₀ i : ℝ) + u 0 * (q₁ i : ℝ)) =
        fun i ↦ (q₁ i : ℝ) * u 0 + (q₀ i : ℝ) := by
      ext i; ring
    rw [hfun]
    exact ⟨fun hx ↦ ⟨hx, hmem_ℓ⟩, fun ⟨hx, _⟩ ↦ hx⟩
  · intro h1D
    rcases Function.ne_iff.mp hq₁ with ⟨i₀, hi₀⟩
    have hi₀_real : (q₁ i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
    have hℓ_small : IsSmallDefinable ℓ :=
      (isRationalLine_iff_exists_rat_point_dir.mpr ⟨q₀, q₁, hq₁, hℓ⟩).isSmallDefinable
    let pull : Set (Fin n → ℝ) :=
      {x | (fun _ : Fin 1 ↦ evalRatLinear (Pi.single i₀ (q₁ i₀)⁻¹) x +
        ((-(q₀ i₀ / q₁ i₀) : ℚ) : ℝ)) ∈
          {u : Fin 1 → ℝ | (fun i ↦ (q₀ i : ℝ) + u 0 * (q₁ i : ℝ)) ∈ X}}
    have hpull : IsSmallDefinable pull :=
      h1D.preimage_ratAffine (fun _ ↦ Pi.single i₀ (q₁ i₀)⁻¹) (fun _ ↦ -(q₀ i₀ / q₁ i₀))
    convert hpull.inter hℓ_small using 1
    ext x
    simp only [Set.mem_inter_iff, pull, Set.mem_ofPred_eq, evalRatLinear_single, Rat.cast_inv,
      Rat.cast_neg, Rat.cast_div]
    refine and_congr_left fun hxℓ ↦ ?_
    rw [hℓ, mem_lineDir_iff] at hxℓ
    rcases hxℓ with ⟨α, rfl⟩
    have hα : ((q₁ i₀ : ℝ)⁻¹ * ((q₀ i₀ : ℝ) + α * (q₁ i₀ : ℝ)) + -((q₀ i₀ : ℝ) / (q₁ i₀ : ℝ))) =
        α := by
      field_simp [hi₀_real]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα]
    exact iff_of_eq (congrArg (· ∈ X) (by ext i; simp))

/-! ### Lemma 8.2: Finiteness of Singular Points -/

private lemma addMonoid_fg_fin_int (m : ℕ) : AddMonoid.FG (Fin m → ℤ) := by
  let f : (Fin m ⊕ Fin m → ℕ) →+ (Fin m → ℤ) :=
    { toFun := fun w i ↦ (w (.inl i) : ℤ) - (w (.inr i) : ℤ)
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply]; push_cast; ring }
  refine AddMonoid.fg_of_surjective f fun z ↦ ?_
  refine ⟨Sum.elim (fun i ↦ (z i).toNat) (fun i ↦ (-z i).toNat), ?_⟩
  ext i; dsimp [f]; omega

private lemma isRatInterval_ordConnected {I : Set ℝ} (hI : IsRatInterval I) :
    I.OrdConnected := by
  rw [isRatInterval_def] at hI
  rcases hI with rfl | ⟨q, rfl | rfl⟩ | ⟨p, rfl | rfl⟩ | ⟨p, q, rfl | rfl | rfl | rfl⟩ <;>
    infer_instance

private lemma not_isFiniteUnionRatIntervals_of_alternating {S : Set ℝ} {α₀ β₀ : ℝ}
    (hα : |α₀| < 1 / 2) (hβ : |β₀| < 1 / 2)
    (hin : ∀ k : ℕ, (k : ℝ) + α₀ ∈ S) (hout : ∀ k : ℕ, (k : ℝ) + β₀ ∉ S) :
    ¬ IsFiniteUnionRatIntervals S := by
  intro hS
  rw [isFiniteUnionRatIntervals_def] at hS
  rcases hS with ⟨m, I, hI, hEq⟩
  rcases abs_lt.mp hα with ⟨hα1, hα2⟩
  rcases abs_lt.mp hβ with ⟨hβ1, hβ2⟩
  have hmem : ∀ l : Fin (m + 1), ∃ j : Fin m, ((2 * l.1 : ℕ) : ℝ) + α₀ ∈ I j := by
    intro l
    have hl := hin (2 * l.1)
    rw [hEq] at hl
    exact Set.mem_iUnion.mp hl
  choose idx hidx using hmem
  have hnot_inj : ¬ Function.Injective idx := fun hinj ↦ by
    have hcard := Fintype.card_le_of_injective idx hinj
    simp at hcard
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨l₁, l₂, hsame, hne⟩
  let a : Fin (m + 1) := min l₁ l₂
  let b : Fin (m + 1) := max l₁ l₂
  have hab_fin : a < b := min_lt_max.mpr hne
  have hab : a.1 < b.1 := hab_fin
  let j₀ : Fin m := idx l₁
  have haI : ((2 * a.1 : ℕ) : ℝ) + α₀ ∈ I j₀ := by
    rcases min_choice l₁ l₂ with heq | heq
    · dsimp only [a]; rw [heq]; exact hidx l₁
    · dsimp only [a, j₀]; rw [heq, hsame]; exact hidx l₂
  have hbI : ((2 * b.1 : ℕ) : ℝ) + α₀ ∈ I j₀ := by
    rcases max_choice l₁ l₂ with heq | heq
    · dsimp only [b]; rw [heq]; exact hidx l₁
    · dsimp only [b, j₀]; rw [heq, hsame]; exact hidx l₂
  have hmid_le : (2 * a.1 + 1 : ℕ) + 1 ≤ 2 * b.1 := by omega
  have hmid_cast : ((2 * a.1 + 1 : ℕ) : ℝ) + 1 ≤ ((2 * b.1 : ℕ) : ℝ) := by exact_mod_cast hmid_le
  have hlo : ((2 * a.1 : ℕ) : ℝ) + α₀ ≤ ((2 * a.1 + 1 : ℕ) : ℝ) + β₀ := by push_cast; linarith
  have hhi : ((2 * a.1 + 1 : ℕ) : ℝ) + β₀ ≤ ((2 * b.1 : ℕ) : ℝ) + α₀ := by linarith
  have hmidI : ((2 * a.1 + 1 : ℕ) : ℝ) + β₀ ∈ I j₀ :=
    (isRatInterval_ordConnected (hI j₀)).out haI hbI ⟨hlo, hhi⟩
  exact hout (2 * a.1 + 1) (hEq ▸ Set.mem_iUnion.mpr ⟨j₀, hmidI⟩)

private lemma strataSubspace_eq_of_local_eq_ball {n : ℕ} {X Y : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc : ∀ t : Fin n → ℝ, ‖t‖ < r₀ → (x + t ∈ X ↔ x + t ∈ Y)) :
    strataSubspace X x = strataSubspace Y x := by
  have h0 : strataSubspace X x = strataSubspace {t | x + t ∈ X} 0 :=
    strataSubspace_eq_strataSubspace_zero_of_local_eq hr₀ fun _ _ ↦ Iff.rfl
  have h1 : strataSubspace Y x = strataSubspace {t | x + t ∈ X} 0 :=
    strataSubspace_eq_strataSubspace_zero_of_local_eq hr₀ fun t ht ↦ (hloc t ht).symm
  exact h0.trans h1.symm

private lemma unbounded_singularPoints_of_infinite {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (hinf : (singularPoints X).Infinite) (M : ℚ) :
    ∃ x ∈ singularPoints X, (M : ℝ) ≤ ‖x‖ := by
  by_contra hbdd; push Not at hbdd
  let X' : Set (Fin n → ℝ) := X ∩ ratClosedBox (fun _ ↦ -M) (fun _ ↦ M)
  have hX'_fin : (singularPoints X').Finite :=
    (hX.inter_ratClosedBox_isSmallDefinable _ _).finite_singularPoints
  have hsub : singularPoints X ⊆ singularPoints X' := by
    intro x hx
    have hxM : ‖x‖ < (M : ℝ) := hbdd x hx
    have hloc : ∀ t : Fin n → ℝ, ‖t‖ < (M : ℝ) - ‖x‖ → (x + t ∈ X ↔ x + t ∈ X') := by
      intro t ht
      have hxt_norm : ‖x + t‖ < (M : ℝ) := lt_of_le_of_lt (norm_add_le x t) (by linarith)
      have hbox : x + t ∈ ratClosedBox (fun _ ↦ -M) (fun _ ↦ M) := by
        rw [mem_ratClosedBox_iff]
        intro i
        have hi : |(x + t) i| < (M : ℝ) := lt_of_le_of_lt (norm_le_pi_norm (x + t) i) hxt_norm
        rw [abs_lt] at hi
        simpa [Rat.cast_neg] using ⟨le_of_lt hi.1, le_of_lt hi.2⟩
      exact ⟨fun h ↦ ⟨h, hbox⟩, fun h ↦ h.1⟩
    rw [mem_singularPoints_iff, isSingularPoint_iff,
      ← strataSubspace_eq_of_local_eq_ball (sub_pos.mpr hxM) hloc]
    exact isSingularPoint_iff.mp (mem_singularPoints_iff.mp hx)
  exact hinf (hX'_fin.subset hsub)

private lemma isSmallDefinable_perturbationSet {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (q_w : Fin n → ℚ) (v : Fin n → ℤ) (r : ℚ) (hr : 0 < r) :
    IsSmallDefinable
      {t : Fin n → ℝ | ‖t‖ < (r : ℝ) ∧
        (∃ α : ℝ, ‖t + α • intCastVec v‖ < (r : ℝ) ∧
          (fun i ↦ (q_w i : ℝ)) + t + α • intCastVec v ∈ X) ∧
        (∃ β : ℝ, ‖t + β • intCastVec v‖ < (r : ℝ) ∧
          (fun i ↦ (q_w i : ℝ)) + t + β • intCastVec v ∉ X)} := by
  have hr_real : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  let ballR : Set (Fin n → ℝ) :=
    ⋂ i : Fin n, ratStrictHalfSpace (-Pi.single i 1) r ∩ ratStrictHalfSpace (Pi.single i 1) r
  have hballR_def : IsSmallDefinable ballR :=
    isSmallDefinable_iInter_of_finite fun i ↦
      (isSmallDefinable_ratStrictHalfSpace _ _).inter (isSmallDefinable_ratStrictHalfSpace _ _)
  have hballR_mem (u : Fin n → ℝ) : u ∈ ballR ↔ ‖u‖ < (r : ℝ) := by
    rw [pi_norm_lt_iff hr_real]
    simp only [ballR, Set.mem_iInter, Set.mem_inter_iff, mem_ratStrictHalfSpace_iff,
      evalRatLinear_neg, evalRatLinear_single, Rat.cast_one, one_mul, Real.norm_eq_abs, abs_lt]
    exact forall_congr' fun i ↦ and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ Iff.rfl
  let shiftBall : Set (Fin (n + 1) → ℝ) :=
    {w | (fun i ↦ evalRatLinear (Fin.append (Pi.single i 1) (fun _ : Fin 1 ↦ (v i : ℚ))) w +
      ((0 : ℚ) : ℝ)) ∈ ballR}
  have hshiftBall_small : IsSmallDefinable shiftBall :=
    hballR_def.preimage_ratAffine
      (fun i ↦ Fin.append (Pi.single i 1) (fun _ : Fin 1 ↦ (v i : ℚ))) 0
  have hshift_eval (i : Fin n) (t : Fin n → ℝ) (α : Fin 1 → ℝ) :
      evalRatLinear (Fin.append (Pi.single i 1) (fun _ : Fin 1 ↦ (v i : ℚ))) (Fin.append t α) =
        t i + α 0 * (v i : ℝ) := by
    classical
    simp only [evalRatLinear_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Fin.sum_univ_one]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp [mul_comm]
  let hitSet (Y : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
    {t : Fin n → ℝ | ∃ α : Fin 1 → ℝ, Fin.append t α ∈
      shiftBall ∩ {w : Fin (n + 1) → ℝ |
        (fun i ↦ evalRatLinear
          (Fin.append (Pi.single i 1) (fun _ : Fin 1 ↦ (v i : ℚ))) w + (q_w i : ℝ)) ∈ Y}}
  have hhit_large {Y : Set (Fin n → ℝ)} (hY : IsLargeDefinable Y) :
      IsLargeDefinable (hitSet Y) := by
    have hpull : IsRelExpansionDefinable Y
        {w : Fin (n + 1) → ℝ | (fun i ↦ evalRatLinear
          (Fin.append (Pi.single i 1) (fun _ : Fin 1 ↦ (v i : ℚ))) w + (q_w i : ℝ)) ∈ Y} :=
      (isRelExpansionDefinable_self Y).preimage_ratAffine
        (fun i ↦ Fin.append (Pi.single i 1) (fun _ : Fin 1 ↦ (v i : ℚ))) q_w
    exact (((hshiftBall_small.isRelExpansionDefinable Y).inter hpull).existsFin
      (m := n) (k := 1)).isLargeDefinable hY
  have hYr_eq :
      {t : Fin n → ℝ | ‖t‖ < (r : ℝ) ∧
        (∃ α : ℝ, ‖t + α • intCastVec v‖ < (r : ℝ) ∧
          (fun i ↦ (q_w i : ℝ)) + t + α • intCastVec v ∈ X) ∧
        (∃ β : ℝ, ‖t + β • intCastVec v‖ < (r : ℝ) ∧
          (fun i ↦ (q_w i : ℝ)) + t + β • intCastVec v ∉ X)} =
      (hitSet X ∩ hitSet Xᶜ) ∩ ballR := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hballR_mem]
    have hhit_iff (Y : Set (Fin n → ℝ)) :
        t ∈ hitSet Y ↔ ∃ α : ℝ, ‖t + α • intCastVec v‖ < (r : ℝ) ∧
          (fun i ↦ (q_w i : ℝ)) + t + α • intCastVec v ∈ Y := by
      simp only [hitSet, Set.mem_ofPred_eq, Set.mem_inter_iff, shiftBall, hshift_eval,
        Rat.cast_zero, add_zero, hballR_mem]
      have hvec (α : ℝ) : (fun i ↦ t i + α * (v i : ℝ)) = t + α • intCastVec v := by
        ext i; simp [intCastVec_apply]
      have hvec_w (α : ℝ) :
          (fun i ↦ t i + α * (v i : ℝ) + (q_w i : ℝ)) =
            (fun i ↦ (q_w i : ℝ)) + t + α • intCastVec v := by
        ext i; simp [intCastVec_apply]; ring
      refine ⟨fun ⟨α_vec, h1, h2⟩ ↦ ⟨α_vec 0, hvec (α_vec 0) ▸ h1, hvec_w (α_vec 0) ▸ h2⟩,
        fun ⟨α, h1, h2⟩ ↦ ⟨fun _ ↦ α, (hvec α).symm ▸ h1, (hvec_w α).symm ▸ h2⟩⟩
    rw [hhit_iff X, hhit_iff Xᶜ]
    exact ⟨fun ⟨ht, hα, hβ⟩ ↦ ⟨⟨hα, hβ⟩, ht⟩, fun ⟨⟨hα, hβ⟩, ht⟩ ↦ ⟨ht, hα, hβ⟩⟩
  rw [hYr_eq]
  exact ((hhit_large hX).inter (hhit_large hX.compl)).inter_bounded_isSmallDefinable hballR_def
    ⟨r, fun t ht ↦ le_of_lt ((hballR_mem t).mp ht)⟩

/-- Lemma 8.2 (`\label{le:}`): if $X \subseteq \mathbb{R}^n$ is
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and $X \cap \ell$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable for every rational line $\ell \subseteq
\mathbb{R}^n$, then $X$ has finitely many singular points. -/
theorem IsLargeDefinable.finite_singularPoints_of_inter_rationalLines_isSmallDefinable
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X)
    (hlines : ∀ ℓ : Set (Fin n → ℝ), IsRationalLine ℓ → IsSmallDefinable (X ∩ ℓ)) :
    (singularPoints X).Finite := by
  classical
  by_contra hinf
  rcases hX.exists_partition_int_frac_decomp with
    ⟨K, XI, XF, hdisj, huniv, _, hXI_def, _, hXF_sub, hXF_def, hX_eq⟩
  have hex_idx : ∀ a : Fin n → ℤ, ∃ k : Fin K, a ∈ XI k :=
    fun a ↦ Set.mem_iUnion.mp (huniv ▸ Set.mem_univ a)
  choose idxOf hidxOf using hex_idx
  have hmem_XI_iff (a : Fin n → ℤ) (k : Fin K) : a ∈ XI k ↔ idxOf a = k := by
    refine ⟨fun ha ↦ ?_, fun hk ↦ hk ▸ hidxOf a⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hidxOf a) ha
  let offset (σ : Fin n → Fin 3) : Fin n → ℤ := fun i ↦ ((σ i : ℕ) : ℤ) - 1
  have hoffset_inj : Function.Injective offset := by
    intro σ₁ σ₂ h
    ext i
    have hi := congr_fun h i
    dsimp [offset] at hi
    omega
  let Pat := (Fin n → Fin 3) → Fin K
  let pat (a : Fin n → ℤ) : Pat := fun σ ↦ idxOf (a + offset σ)
  let L_pat (ι : Pat) : Set (Fin n → ℝ) :=
    ⋃ σ : Fin n → Fin 3, intRealSum {offset σ} (XF (ι σ))
  have hL_small (ι : Pat) : IsSmallDefinable (L_pat ι) :=
    isSmallDefinable_iUnion_of_finite fun σ ↦ by
      convert (hXF_def (ι σ)).preimage_ratAffine (fun j ↦ Pi.single j 1)
        (fun j ↦ -(offset σ j : ℚ)) using 1
      ext v
      simp only [mem_intRealSum_iff, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq,
        evalRatLinear_single, Rat.cast_one, one_mul, Rat.cast_neg, Rat.cast_intCast]
      refine ⟨fun ⟨f, hf, hv⟩ ↦ ?_, fun hv ↦ ⟨fun j ↦ v j + -(offset σ j : ℝ), hv, ?_⟩⟩
      · convert hf using 1; ext j; simp [hv]
      · ext j; simp
  have hlocal_pat {a : Fin n → ℤ} {ι : Pat} (hpat : pat a = ι)
      {z : Fin n → ℝ} (hz : z ∈ unitHalfOpenCube n) {t : Fin n → ℝ} (ht : ‖t‖ < 1) :
      (intCastVec a + z) + t ∈ X ↔ z + t ∈ L_pat ι := by
    let v : Fin n → ℝ := z + t
    have hv_bounds (i : Fin n) : -1 ≤ v i ∧ v i < 2 := by
      have hti : |t i| < 1 := lt_of_le_of_lt (norm_le_pi_norm t i) ht
      rcases abs_lt.mp hti with ⟨ht1, ht2⟩
      rcases mem_unitHalfOpenCube_iff.mp hz i with ⟨hz1, hz2⟩
      exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
    have hσ_lt (i : Fin n) : (⌊v i⌋ + 1).toNat < 3 := by
      have hlo : (-1 : ℤ) ≤ ⌊v i⌋ := Int.le_floor.mpr (by norm_num [(hv_bounds i).1])
      have hhi : ⌊v i⌋ < 2 :=
        Int.cast_lt.mp (lt_of_le_of_lt (Int.floor_le (v i)) (by norm_num [(hv_bounds i).2]))
      omega
    let σ₀ : Fin n → Fin 3 := fun i ↦ ⟨(⌊v i⌋ + 1).toNat, hσ_lt i⟩
    have hoffset_σ₀ : offset σ₀ = fun i ↦ ⌊v i⌋ := by
      ext i
      have hlo : (-1 : ℤ) ≤ ⌊v i⌋ := Int.le_floor.mpr (by norm_num [(hv_bounds i).1])
      dsimp [offset, σ₀]; omega
    let fv : Fin n → ℝ := fun i ↦ Int.fract (v i)
    have hfv_cube : fv ∈ unitHalfOpenCube n :=
      mem_unitHalfOpenCube_iff.mpr fun i ↦ ⟨Int.fract_nonneg (v i), Int.fract_lt_one (v i)⟩
    have hv_decomp : v = intCastVec (offset σ₀) + fv := by
      ext i; simp [hoffset_σ₀, fv, Int.floor_add_fract]
    have hsum_assoc : (intCastVec a + z) + t = intCastVec (a + offset σ₀) + fv := by
      have h1 : (intCastVec a + z) + t = intCastVec a + v := by dsimp [v]; abel
      rw [h1, hv_decomp]
      ext i; simp [Pi.add_apply, intCastVec_apply]; ring
    have ha_mem : a + offset σ₀ ∈ XI (ι σ₀) :=
      (hmem_XI_iff _ _).mpr (by rw [← hpat])
    have hlhs : (intCastVec a + z) + t ∈ X ↔ fv ∈ XF (ι σ₀) := by
      rw [hsum_assoc, hX_eq, Set.mem_iUnion]
      refine ⟨fun ⟨k, hmem⟩ ↦ ?_,
        fun hfv ↦ ⟨ι σ₀, mem_intRealSum_iff.mpr ⟨a + offset σ₀, ha_mem, fv, hfv, rfl⟩⟩⟩
      rcases mem_intRealSum_iff.mp hmem with ⟨z', hz', f', hf', heq⟩
      obtain ⟨hz1, hf1⟩ := eq_floor_and_fract_of_mem_unitHalfOpenCube hfv_cube
        (rfl : intCastVec (a + offset σ₀) + fv = _)
      obtain ⟨hz2, hf2⟩ := eq_floor_and_fract_of_mem_unitHalfOpenCube (hXF_sub k hf') heq
      have hzz : a + offset σ₀ = z' := hz1.trans hz2.symm
      have hff : fv = f' := hf1.trans hf2.symm
      subst hzz hff
      have hk : k = ι σ₀ := by
        rw [← (hmem_XI_iff _ _).mp ha_mem, (hmem_XI_iff _ _).mp hz']
      exact hk ▸ hf'
    have hrhs : v ∈ L_pat ι ↔ fv ∈ XF (ι σ₀) := by
      simp only [L_pat, Set.mem_iUnion, mem_intRealSum_iff, Set.mem_singleton_iff, exists_eq_left]
      refine ⟨fun ⟨σ, f', hf', heq⟩ ↦ ?_, fun hfv ↦ ⟨σ₀, fv, hfv, hv_decomp⟩⟩
      obtain ⟨hz1, hf1⟩ := eq_floor_and_fract_of_mem_unitHalfOpenCube hfv_cube hv_decomp
      obtain ⟨hz2, hf2⟩ := eq_floor_and_fract_of_mem_unitHalfOpenCube (hXF_sub (ι σ) hf') heq
      have hσσ : σ = σ₀ := hoffset_inj (hz2.trans hz1.symm)
      have hff : fv = f' := hf1.trans hf2.symm
      subst hσσ hff
      exact hf'
    exact hlhs.trans hrhs.symm
  have hsing_pat {a : Fin n → ℤ} {ι : Pat} (hpat : pat a = ι)
      {z : Fin n → ℝ} (hz : z ∈ unitHalfOpenCube n) :
      intCastVec a + z ∈ singularPoints X ↔ z ∈ singularPoints (L_pat ι) := by
    have hstrX : strataSubspace X (intCastVec a + z) =
        strataSubspace {t | (intCastVec a + z) + t ∈ X} 0 :=
      strataSubspace_eq_strataSubspace_zero_of_local_eq zero_lt_one fun _ _ ↦ Iff.rfl
    have hstrL : strataSubspace (L_pat ι) z =
        strataSubspace {t | (intCastVec a + z) + t ∈ X} 0 :=
      strataSubspace_eq_strataSubspace_zero_of_local_eq zero_lt_one
        fun t ht ↦ (hlocal_pat hpat hz ht).symm
    rw [mem_singularPoints_iff, mem_singularPoints_iff, isSingularPoint_iff, isSingularPoint_iff,
      hstrX, hstrL]
  let A_sing : Set (Fin n → ℤ) :=
    {a | ∃ z ∈ unitHalfOpenCube n, intCastVec a + z ∈ singularPoints X}
  have hA_sing_inf : A_sing.Infinite := by
    intro hA_fin
    let rowSup (a : Fin n → ℤ) : ℕ := (Finset.univ : Finset (Fin n)).sup fun i ↦ (a i).natAbs
    let S_nat : ℕ := hA_fin.toFinset.sup rowSup
    let M_nat : ℕ := S_nat + 2
    rcases unbounded_singularPoints_of_infinite hX hinf (M_nat : ℚ) with ⟨x, hx_sing, hx_norm⟩
    let a : Fin n → ℤ := fun i ↦ ⌊x i⌋
    let f : Fin n → ℝ := fun i ↦ Int.fract (x i)
    have hf_cube : f ∈ unitHalfOpenCube n :=
      mem_unitHalfOpenCube_iff.mpr fun i ↦ ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
    have hx_eq : x = intCastVec a + f := by ext i; simp [a, f, Int.floor_add_fract]
    have ha_mem : a ∈ hA_fin.toFinset :=
      hA_fin.mem_toFinset.mpr ⟨f, hf_cube, hx_eq ▸ hx_sing⟩
    have hx_lt : ‖x‖ < (M_nat : ℝ) := by
      rw [pi_norm_lt_iff (by exact_mod_cast Nat.succ_pos _ : (0 : ℝ) < (M_nat : ℝ))]
      intro i
      rw [Real.norm_eq_abs, hx_eq, Pi.add_apply, intCastVec_apply]
      have hnat_le : (a i).natAbs ≤ S_nat :=
        le_trans (Finset.le_sup (f := fun j ↦ (a j).natAbs) (Finset.mem_univ i))
          (Finset.le_sup (f := rowSup) ha_mem)
      have habs_a : |(a i : ℝ)| ≤ (S_nat : ℝ) := by
        have hcast : |(a i : ℝ)| = ((a i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast]; exact_mod_cast hnat_le
      rcases abs_le.mp habs_a with ⟨ha1, ha2⟩
      rcases mem_unitHalfOpenCube_iff.mp hf_cube i with ⟨hf1, hf2⟩
      have hM_eq : (M_nat : ℝ) = (S_nat : ℝ) + 2 := by
        dsimp [M_nat]; push_cast; rfl
      rw [hM_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    linarith [show ((M_nat : ℚ) : ℝ) = (M_nat : ℝ) from Rat.cast_natCast M_nat]
  have hex_pat : ∃ ι : Pat, {a ∈ A_sing | pat a = ι}.Infinite := by
    by_contra hno; push Not at hno
    have hsub : A_sing ⊆ ⋃ ι : Pat, {a ∈ A_sing | pat a = ι} :=
      fun a ha ↦ Set.mem_iUnion.mpr ⟨pat a, ha, rfl⟩
    exact hA_sing_inf ((Set.finite_iUnion hno).subset hsub)
  rcases hex_pat with ⟨ι, hA_ι_inf⟩
  rcases hA_ι_inf.nonempty with ⟨a₀, ⟨z, hzcube, ha₀z_sing⟩, hpat_a₀⟩
  have hz_sing : z ∈ singularPoints (L_pat ι) := (hsing_pat hpat_a₀ hzcube).mp ha₀z_sing
  rcases (hL_small ι).rat_of_mem_singularPoints hz_sing with ⟨q_z, rfl⟩
  let S_ι : Set (Fin n → ℤ) := {a | pat a = ι}
  have hS_ι_inf : S_ι.Infinite := hA_ι_inf.mono (by rintro _ ⟨_, hpat⟩; exact hpat)
  have : AddMonoid.FG (Fin n → ℤ) := addMonoid_fg_fin_int n
  have hS_ι_semi : IsSemilinearSet S_ι := by
    have hEq : S_ι = ⋂ σ : Fin n → Fin 3, ({-offset σ} + XI (ι σ)) := by
      ext a
      dsimp only [S_ι, pat]
      rw [Set.mem_ofPred_eq, funext_iff, Set.mem_iInter]
      refine forall_congr' fun σ ↦ ?_
      rw [← hmem_XI_iff, Set.mem_add]
      refine ⟨fun ha ↦ ⟨-offset σ, Set.mem_singleton _, a + offset σ, ha, by abel⟩, ?_⟩
      rintro ⟨x, hx, b, hb, hba⟩
      rw [Set.mem_singleton_iff.mp hx] at hba
      have hab_eq : a + offset σ = b := by rw [← hba]; abel
      rwa [hab_eq]
    rw [hEq]
    exact IsSemilinearSet.iInter fun σ ↦
      (IsSemilinearSet.singleton (-offset σ)).add
        (isIntOrderDefinable_iff_isSemilinearSet.mp (hXI_def (ι σ)))
  rcases IsSemilinearSet.exists_ray_of_infinite hS_ι_semi hS_ι_inf with ⟨u, v, hv_ne, hray⟩
  have hpat_u : pat u = ι := by simpa [S_ι] using hray 0
  let q_w : Fin n → ℚ := fun i ↦ (u i : ℚ) + q_z i
  let w' : Fin n → ℝ := fun i ↦ (q_w i : ℝ)
  have hw'_eq : w' = intCastVec u + fun i ↦ (q_z i : ℝ) := by
    ext i; simp [w', q_w, intCastVec_apply]
  have hw'_sing : w' ∈ singularPoints X := by
    rw [hw'_eq, hsing_pat hpat_u hzcube]
    exact hz_sing
  rcases Function.ne_iff.mp hv_ne with ⟨i_v, hi_v⟩
  have hi_v0 : v i_v ≠ 0 := by simpa using hi_v
  have hv_norm_ge_one : (1 : ℝ) ≤ ‖intCastVec v‖ := by
    have h1 : (1 : ℤ) ≤ |v i_v| := Int.one_le_abs hi_v0
    have h1r : (1 : ℝ) ≤ |(v i_v : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hpi : |(v i_v : ℝ)| ≤ ‖intCastVec v‖ := by
      simpa [intCastVec_apply, Real.norm_eq_abs] using norm_le_pi_norm (intCastVec v) i_v
    exact le_trans h1r hpi
  have hv_not_str : ¬ IsStratumAt X w' (intCastVec v) := by
    rw [← mem_strataSubspace_iff, isSingularPoint_iff.mp (mem_singularPoints_iff.mp hw'_sing),
      Submodule.mem_bot]
    intro hv0
    have hv0i := congr_fun hv0 i_v
    simp only [intCastVec_apply, Pi.zero_apply, Int.cast_eq_zero] at hv0i
    exact hi_v0 hv0i
  let r : ℚ := 1 / 4
  have hr_pos : (0 : ℚ) < r := by norm_num [r]
  have hr_real_eq : (r : ℝ) = 1 / 4 := by norm_num [r]
  have hnot_sub :
      ¬ (Metric.ball w' (r : ℝ) ∩ lineHull (intCastVec v) (X ∩ Metric.ball w' (r : ℝ)) ⊆ X) :=
    fun hsub ↦ hv_not_str (isStratumAt_iff.mpr ⟨(r : ℝ), by rw [hr_real_eq]; norm_num, hsub⟩)
  rcases Set.not_subset.mp hnot_sub with ⟨z_out, ⟨hz_ball, hz_hull⟩, hz_notX⟩
  rcases mem_lineHull_iff.mp hz_hull with ⟨y_in, ⟨hy_X, hy_ball⟩, β_wit, rfl⟩
  let Y_r : Set (Fin n → ℝ) :=
    {t : Fin n → ℝ | ‖t‖ < (r : ℝ) ∧
      (∃ α : ℝ, ‖t + α • intCastVec v‖ < (r : ℝ) ∧ w' + t + α • intCastVec v ∈ X) ∧
      (∃ β : ℝ, ‖t + β • intCastVec v‖ < (r : ℝ) ∧ w' + t + β • intCastVec v ∉ X)}
  have hYr_ne : Y_r.Nonempty := by
    refine ⟨y_in - w', ?_, ⟨0, ?_, ?_⟩, ⟨β_wit, ?_, ?_⟩⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    · simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    · have heq1 : w' + (y_in - w') + (0 : ℝ) • intCastVec v = y_in := by rw [zero_smul]; abel
      rwa [heq1]
    · have heq : y_in - w' + β_wit • intCastVec v = y_in + β_wit • intCastVec v - w' := by abel
      rw [heq]; simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    · have heq2 : w' + (y_in - w') + β_wit • intCastVec v = y_in + β_wit • intCastVec v := by abel
      rwa [heq2]
  have hYr_small : IsSmallDefinable Y_r := isSmallDefinable_perturbationSet hX q_w v r hr_pos
  rcases hYr_small.exists_rat_mem hYr_ne with
    ⟨q_t, ht₀_norm, ⟨α₀, hα₀_norm, hα₀_in⟩, ⟨β₀, hβ₀_norm, hβ₀_out⟩⟩
  let t₀ : Fin n → ℝ := fun i ↦ (q_t i : ℝ)
  have hbound_param {γ : ℝ} (hγ : ‖t₀ + γ • intCastVec v‖ < (r : ℝ)) : |γ| < 1 / 2 := by
    have hdiff : ‖γ • intCastVec v‖ < 1 / 2 := by
      calc
        ‖γ • intCastVec v‖ = ‖(t₀ + γ • intCastVec v) - t₀‖ := by congr 1; abel
        _ ≤ ‖t₀ + γ • intCastVec v‖ + ‖t₀‖ := norm_sub_le _ _
        _ < (r : ℝ) + (r : ℝ) := add_lt_add hγ ht₀_norm
        _ = 1 / 2 := by rw [hr_real_eq]; norm_num
    rw [norm_smul, Real.norm_eq_abs] at hdiff
    nlinarith [abs_nonneg γ, hv_norm_ge_one]
  have hα₀_lt : |α₀| < 1 / 2 := hbound_param hα₀_norm
  have hβ₀_lt : |β₀| < 1 / 2 := hbound_param hβ₀_norm
  let q_base : Fin n → ℚ := q_w + q_t
  let q_dir : Fin n → ℚ := fun i ↦ (v i : ℚ)
  have hq_dir_ne : q_dir ≠ 0 := fun h0 ↦
    hi_v0 (Int.cast_eq_zero.mp (congr_fun h0 i_v : (v i_v : ℚ) = 0))
  let ℓ : Set (Fin n → ℝ) := lineDir (fun i ↦ (q_dir i : ℝ)) (fun i ↦ (q_base i : ℝ))
  have hℓ_rat : IsRationalLine ℓ :=
    isRationalLine_iff_exists_rat_point_dir.mpr ⟨q_base, q_dir, hq_dir_ne, rfl⟩
  have h1D_small :
      IsSmallDefinable {s : Fin 1 → ℝ | (fun i ↦ (q_base i : ℝ) + s 0 * (q_dir i : ℝ)) ∈ X} :=
    (isSmallDefinable_inter_lineDir_rat_iff hq_dir_ne rfl).mp (hlines ℓ hℓ_rat)
  have hS_line_int :
      IsFiniteUnionRatIntervals {s : ℝ | w' + t₀ + s • intCastVec v ∈ X} := by
    convert isSmallDefinable_fin1_iff_isFiniteUnionRatIntervals.mp h1D_small using 1
    ext s
    simp only [Set.mem_ofPred_eq]
    refine iff_of_eq (congr rfl (funext fun i ↦ ?_))
    simp only [q_base, q_dir, w', t₀, intCastVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Rat.cast_add, Rat.cast_intCast]
  have hshift_k (k : ℕ) {γ : ℝ} (hγ : ‖t₀ + γ • intCastVec v‖ < (r : ℝ)) :
      w' + t₀ + ((k : ℝ) + γ) • intCastVec v ∈ X ↔ w' + t₀ + γ • intCastVec v ∈ X := by
    have hγ1 : ‖t₀ + γ • intCastVec v‖ < 1 := lt_trans hγ (by rw [hr_real_eq]; norm_num)
    have hwk_eq :
        w' + t₀ + ((k : ℝ) + γ) • intCastVec v =
          (intCastVec (u + k • v) + fun i ↦ (q_z i : ℝ)) + (t₀ + γ • intCastVec v) := by
      rw [hw'_eq]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, intCastVec_apply]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hw0_eq :
        w' + t₀ + γ • intCastVec v =
          (intCastVec u + fun i ↦ (q_z i : ℝ)) + (t₀ + γ • intCastVec v) := by
      rw [hw'_eq]; abel
    rw [hwk_eq, hw0_eq, hlocal_pat (hray k) hzcube hγ1, hlocal_pat hpat_u hzcube hγ1]
  exact not_isFiniteUnionRatIntervals_of_alternating hα₀_lt hβ₀_lt
    (fun k ↦ (hshift_k k hα₀_norm).mpr hα₀_in)
    (fun k ↦ mt (hshift_k k hβ₀_norm).mp hβ₀_out)
    hS_line_int

end Papers.arxiv_2002_04282
