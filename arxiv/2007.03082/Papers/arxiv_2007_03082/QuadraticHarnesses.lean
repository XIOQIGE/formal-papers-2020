module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03082.QuadraticHarnessDNA
public import Papers.arxiv_2007_03082.QuadraticHarnessScale
public import Papers.arxiv_2007_03082.QuadraticHarnessShift

/-!
# Classification of Conditional Variances for Standard Quadratic Harnesses

Formalization of Theorem 4.4, Remark 4.5, and Remark 4.6
(`main.tex` lines 1411--1450 and 1608--1733) in Section 4.3 of
Bryc--Wesołowski--Zięba (*Flows in near algebras with applications to harnesses*,
`arXiv:2007.03082v3`), building on the positive-time `QHDNA` flow reduction and Lemma 4.7
in `QuadraticHarnessShift`:

1. **Shift-invariance & Cases A--D (Eqs. (4.34)--(4.38), `main.tex:1608-1733`)**:
   recovering the six normalized parameters from the quadratic basis expansion and eliminating
   the shift `p > 0` across all four exhaustive cases to prove Theorem `quadratic_harness_variance`
   (Theorem 4.4).
2. **Global regression-coefficient formulas & remarks (Remarks 4.5--4.6)**:
   `quadratic_harness_coeffs_of_condVar` (Eqs. (4.27)--(4.32) at `p = 0`),
   `quadratic_harness_chi_dichotomy` (Remark 4.5: dichotomy of `χ ∈ {0, 1}` via `F_{sru}` and
   the three-branch `χ = 0` normalization `(τ' = 1) ∨ (τ' = 0 ∧ σ' = 1) ∨ (τ' = 0 ∧ σ' = 0 ∧
   γ' = -1)`), and `quadratic_harness_unbounded_near_zero` (Remark 4.6: unboundedness of
   `r ↦ A_{sru}` and `r ↦ (s - r) (u - s) / c_{τ,σ,γ,χ}(r, u)` on `Set.Ioc 0 s`).

## Main declarations

- `quadratic_harness_variance`
- `quadratic_harness_coeffs_of_condVar`
- `quadratic_harness_chi_dichotomy`
- `quadratic_harness_unbounded_near_zero`

## Source correspondence

- `main.tex` (Section 4.3, lines 1411--1450, 1608--1733):
  - Eq. (4.22), Lemma 4.7, Eqs. (4.24)--(4.33):
    imported from `QuadraticHarnessShift`
  - Theorem 4.4, Eqs. (4.23a)--(4.23c), Eqs. (4.34)--(4.38):
    `quadratic_harness_variance`, `quadratic_harness_coeffs_of_condVar`
  - Remark 4.5 (`main.tex:1435-1446`): `quadratic_harness_chi_dichotomy`
  - Remark 4.6 (`main.tex:1447-1450`): `quadratic_harness_unbounded_near_zero`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### 1. Global classification (Theorem 4.4), Remark 4.5, and Remark 4.6 -/

section Classification

private lemma qhQuadForm_basis_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {r u : ℝ} (hru : r < u)
    (hlin : AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
      fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {θ₁ η₁ τ₁ σ₁ γ₁ χ₁ d₁ θ₂ η₂ τ₂ σ₂ γ₂ χ₂ d₂ : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (heq : (fun ω ↦ d₁⁻¹ * qhQuadForm θ₁ η₁ τ₁ σ₁ (γ₁ - χ₁) χ₁
        ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r))) =ᵐ[P]
      fun ω ↦ d₂⁻¹ * qhQuadForm θ₂ η₂ τ₂ σ₂ (γ₂ - χ₂) χ₂
        ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r))) :
    let k := d₁ / d₂
    σ₁ = k * σ₂ ∧ τ₁ = k * τ₂ ∧ γ₁ = k * γ₂ ∧ η₁ = k * η₂ ∧ θ₁ = k * θ₂ ∧ χ₁ = k * χ₂ := by
  have hur : u - r ≠ 0 := (sub_pos.mpr hru).ne'
  obtain ⟨h4, h3, h5, h1, h2, h0⟩ := qhQuadPoly_coeff_eq hlin
    (A₁ := (τ₁ + σ₁ * u ^ 2 - (γ₁ - χ₁) * u) / (d₁ * (u - r) ^ 2))
    (B₁ := (-2 * τ₁ - 2 * σ₁ * r * u + (γ₁ - χ₁) * (r + u)) / (d₁ * (u - r) ^ 2))
    (C₁ := (τ₁ + σ₁ * r ^ 2 - (γ₁ - χ₁) * r) / (d₁ * (u - r) ^ 2))
    (D₁ := (η₁ * u - θ₁) / (d₁ * (u - r))) (E₁ := (θ₁ - η₁ * r) / (d₁ * (u - r))) (F₁ := χ₁ / d₁)
    (A₂ := (τ₂ + σ₂ * u ^ 2 - (γ₂ - χ₂) * u) / (d₂ * (u - r) ^ 2))
    (B₂ := (-2 * τ₂ - 2 * σ₂ * r * u + (γ₂ - χ₂) * (r + u)) / (d₂ * (u - r) ^ 2))
    (C₂ := (τ₂ + σ₂ * r ^ 2 - (γ₂ - χ₂) * r) / (d₂ * (u - r) ^ 2))
    (D₂ := (η₂ * u - θ₂) / (d₂ * (u - r))) (E₂ := (θ₂ - η₂ * r) / (d₂ * (u - r)))
    (F₂ := χ₂ / d₂) <| by
      filter_upwards [heq] with ω hω
      have hl : d₁⁻¹ * qhQuadForm θ₁ η₁ τ₁ σ₁ (γ₁ - χ₁) χ₁
          ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) =
          ((τ₁ + σ₁ * u ^ 2 - (γ₁ - χ₁) * u) / (d₁ * (u - r) ^ 2)) * X r ω ^ 2 +
            ((-2 * τ₁ - 2 * σ₁ * r * u + (γ₁ - χ₁) * (r + u)) / (d₁ * (u - r) ^ 2)) *
              (X r ω * X u ω) +
            ((τ₁ + σ₁ * r ^ 2 - (γ₁ - χ₁) * r) / (d₁ * (u - r) ^ 2)) * X u ω ^ 2 +
            ((η₁ * u - θ₁) / (d₁ * (u - r))) * X r ω +
            ((θ₁ - η₁ * r) / (d₁ * (u - r))) * X u ω + χ₁ / d₁ := by
        simp only [qhQuadForm_def]; field_simp [hd₁, hur]; ring
      have hr' : d₂⁻¹ * qhQuadForm θ₂ η₂ τ₂ σ₂ (γ₂ - χ₂) χ₂
          ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) =
          ((τ₂ + σ₂ * u ^ 2 - (γ₂ - χ₂) * u) / (d₂ * (u - r) ^ 2)) * X r ω ^ 2 +
            ((-2 * τ₂ - 2 * σ₂ * r * u + (γ₂ - χ₂) * (r + u)) / (d₂ * (u - r) ^ 2)) *
              (X r ω * X u ω) +
            ((τ₂ + σ₂ * r ^ 2 - (γ₂ - χ₂) * r) / (d₂ * (u - r) ^ 2)) * X u ω ^ 2 +
            ((η₂ * u - θ₂) / (d₂ * (u - r))) * X r ω +
            ((θ₂ - η₂ * r) / (d₂ * (u - r))) * X u ω + χ₂ / d₂ := by
        simp only [qhQuadForm_def]; field_simp [hd₂, hur]; ring
      rw [← hl, ← hr']; exact hω
  have hσ : σ₁ / d₁ = σ₂ / d₂ := by
    calc σ₁ / d₁ = (τ₁ + σ₁ * u ^ 2 - (γ₁ - χ₁) * u) / (d₁ * (u - r) ^ 2) +
          (-2 * τ₁ - 2 * σ₁ * r * u + (γ₁ - χ₁) * (r + u)) / (d₁ * (u - r) ^ 2) +
          (τ₁ + σ₁ * r ^ 2 - (γ₁ - χ₁) * r) / (d₁ * (u - r) ^ 2) := by field_simp [hd₁, hur]; ring
      _ = σ₂ / d₂ := by rw [h4, h3, h5]; field_simp [hd₂, hur]; ring
  have hτ : τ₁ / d₁ = τ₂ / d₂ := by
    calc τ₁ / d₁ = r ^ 2 * ((τ₁ + σ₁ * u ^ 2 - (γ₁ - χ₁) * u) / (d₁ * (u - r) ^ 2)) +
          r * u * ((-2 * τ₁ - 2 * σ₁ * r * u + (γ₁ - χ₁) * (r + u)) / (d₁ * (u - r) ^ 2)) +
          u ^ 2 * ((τ₁ + σ₁ * r ^ 2 - (γ₁ - χ₁) * r) / (d₁ * (u - r) ^ 2)) := by
            field_simp [hd₁, hur]; ring
      _ = τ₂ / d₂ := by rw [h4, h3, h5]; field_simp [hd₂, hur]; ring
  have hγ : γ₁ / d₁ = γ₂ / d₂ := by
    calc γ₁ / d₁ = 2 * r * ((τ₁ + σ₁ * u ^ 2 - (γ₁ - χ₁) * u) / (d₁ * (u - r) ^ 2)) +
          (r + u) * ((-2 * τ₁ - 2 * σ₁ * r * u + (γ₁ - χ₁) * (r + u)) / (d₁ * (u - r) ^ 2)) +
          2 * u * ((τ₁ + σ₁ * r ^ 2 - (γ₁ - χ₁) * r) / (d₁ * (u - r) ^ 2)) + χ₁ / d₁ := by
            field_simp [hd₁, hur]; ring
      _ = γ₂ / d₂ := by rw [h4, h3, h5, h0]; field_simp [hd₂, hur]; ring
  have hη : η₁ / d₁ = η₂ / d₂ := by
    calc η₁ / d₁ = (η₁ * u - θ₁) / (d₁ * (u - r)) + (θ₁ - η₁ * r) / (d₁ * (u - r)) := by
          field_simp [hd₁, hur]; ring
      _ = η₂ / d₂ := by rw [h1, h2]; field_simp [hd₂, hur]; ring
  have hθ : θ₁ / d₁ = θ₂ / d₂ := by
    calc θ₁ / d₁ = r * ((η₁ * u - θ₁) / (d₁ * (u - r))) +
          u * ((θ₁ - η₁ * r) / (d₁ * (u - r))) := by field_simp [hd₁, hur]; ring
      _ = θ₂ / d₂ := by rw [h1, h2]; field_simp [hd₂, hur]; ring
  have to_mul : ∀ {x y : ℝ}, x / d₁ = y / d₂ → x = (d₁ / d₂) * y := fun h ↦ by
    rw [div_eq_iff hd₁] at h; rw [h]; ring
  exact ⟨to_mul hσ, to_mul hτ, to_mul hγ, to_mul hη, to_mul hθ, to_mul h0⟩

private lemma nonneg_of_quad_pos {a b c : ℝ}
    (h : ∀ p : ℝ, 0 < p → 0 ≤ a + b * p + c * p ^ 2) : 0 ≤ a := by
  by_contra hlt
  have ha : 0 < -a := by linarith
  have hM : 0 < 2 * (|b| + |c| + 1) := by positivity
  let p : ℝ := min 1 ((-a) / (2 * (|b| + |c| + 1)))
  have hp_pos : 0 < p := lt_min zero_lt_one (div_pos ha hM)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have hbp : b * p ≤ |b| * p := mul_le_mul_of_nonneg_right (le_abs_self b) hp_pos.le
  have hcp : c * p ^ 2 ≤ |c| * p :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg p)).trans
      (mul_le_mul_of_nonneg_left hp2 (abs_nonneg c))
  have hle : p * (2 * (|b| + |c| + 1)) ≤ -a := (le_div_iff₀ hM).mp (min_le_right _ _)
  linarith [h p hp_pos]

private lemma elim_shift_params
    (ηp γp χp σp τp τs χs γs θs : ∀ p : ℝ, 0 < p → ℝ)
    (hτs : ∀ (p : ℝ) (hp : 0 < p), τs p hp = τp p hp + p * (γp p hp - χp p hp) + p ^ 2 * σp p hp)
    (hχs : ∀ (p : ℝ) (hp : 0 < p), χs p hp = χp p hp - p * σp p hp)
    (hγs : ∀ (p : ℝ) (hp : 0 < p), γs p hp = γp p hp + p * σp p hp)
    (hlem : ∀ (p : ℝ) (hp : 0 < p),
      (χp p hp = 0 ∨ χp p hp = 1) ∧ 0 ≤ σp p hp ∧ 0 ≤ τp p hp ∧
      (χp p hp = 0 → τp p hp = 1) ∧ γp p hp ≤ χp p hp + 2 * √(σp p hp * τp p hp))
    (hprop : ∀ (p : ℝ) (hp : 0 < p),
      ∃ k : ℝ, 0 < k ∧
        σp p hp = k * σp 1 zero_lt_one ∧ τs p hp = k * τs 1 zero_lt_one ∧
        γs p hp = k * γs 1 zero_lt_one ∧ ηp p hp = k * ηp 1 zero_lt_one ∧
        θs p hp = k * θs 1 zero_lt_one ∧ χs p hp = k * χs 1 zero_lt_one) :
    ∃ χ σ τ γ η θ : ℝ,
      (χ = 0 ∨ χ = 1) ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ γ ≤ χ + 2 * √(σ * τ) ∧
      ¬ (γ = 0 ∧ σ = 0 ∧ τ = 0 ∧ χ = 0) ∧
      ∀ (p : ℝ) (hp : 0 < p), ∃ lam : ℝ, 0 < lam ∧
        σp p hp = lam * σ ∧ τs p hp = lam * τ ∧ γs p hp = lam * γ ∧
        ηp p hp = lam * η ∧ θs p hp = lam * θ ∧ χs p hp = lam * χ := by
  rcases ne_or_eq (χs 1 zero_lt_one) 0 with hχ1 | hχ1
  · -- Case A: `χ_p* ≠ 0` for all `p > 0` (Eq. (4.35)).
    let c1 := χs 1 zero_lt_one
    let σ := σp 1 zero_lt_one / c1; let τ := τs 1 zero_lt_one / c1
    let γ := γs 1 zero_lt_one / c1; let η := ηp 1 zero_lt_one / c1
    let θ := θs 1 zero_lt_one / c1
    have hrel : ∀ (p : ℝ) (hp : 0 < p), χs p hp ≠ 0 ∧
        σp p hp = χs p hp * σ ∧ τs p hp = χs p hp * τ ∧ γs p hp = χs p hp * γ ∧
        ηp p hp = χs p hp * η ∧ θs p hp = χs p hp * θ := by
      intro p hp
      obtain ⟨k, hk, hs1, hs2, hs3, hs4, hs5, hs6⟩ := hprop p hp
      exact ⟨hs6 ▸ mul_ne_zero hk.ne' hχ1,
        by rw [hs1, hs6]; dsimp [σ, c1]; field_simp [hχ1],
        by rw [hs2, hs6]; dsimp [τ, c1]; field_simp [hχ1],
        by rw [hs3, hs6]; dsimp [γ, c1]; field_simp [hχ1],
        by rw [hs4, hs6]; dsimp [η, c1]; field_simp [hχ1],
        by rw [hs5, hs6]; dsimp [θ, c1]; field_simp [hχ1]⟩
    have hχp_one : ∀ (p : ℝ) (hp : 0 < p), χp p hp = 1 ∧ χs p hp * (1 + p * σ) = 1 := by
      intro p hp
      obtain ⟨hc_ne, hs_eq, _, _, _, _⟩ := hrel p hp
      have hprod : χs p hp * (1 + p * σ) = χp p hp := by
        have hdef := hχs p hp; rw [hs_eq] at hdef; linarith
      rcases (hlem p hp).1 with h0 | h1
      · exfalso
        have hp_neg : 1 + p * σ = 0 := (mul_eq_zero.mp (hprod.trans h0)).resolve_left hc_ne
        have hcs_def := hχs p hp
        have hcs_le : χs p hp ≤ 0 := by
          rw [hcs_def, h0, zero_sub]
          nlinarith [(hlem p hp).2.1]
        have hcs_neg : χs p hp < 0 := hcs_le.lt_of_ne hc_ne
        obtain ⟨kp, hkp, _, _, _, _, _, hkp_eq⟩ := hprop p hp
        have hc1_neg : χs 1 zero_lt_one < 0 := by nlinarith [hkp, hkp_eq, hcs_neg]
        let q : ℝ := p / 2
        have hq : 0 < q := half_pos hp
        obtain ⟨kq, hkq, _, _, _, _, _, hkq_eq⟩ := hprop q hq
        have hcs_q_neg : χs q hq < 0 := by nlinarith [hkq, hkq_eq, hc1_neg]
        have hprod_q : χs q hq * (1 + q * σ) = χp q hq := by
          have hdef := hχs q hq; rw [(hrel q hq).2.1] at hdef; linarith
        have h1q : 1 + q * σ = 1 / 2 := by dsimp [q]; linarith
        have hχq_neg : χp q hq < 0 := by rw [← hprod_q, h1q]; linarith
        rcases (hlem q hq).1 with hq0 | hq1 <;> linarith
      · exact ⟨h1, hprod.trans h1⟩
    have hσ_nonneg : 0 ≤ σ := by
      by_contra hlt
      have hp : 0 < (-σ)⁻¹ := inv_pos.mpr (by linarith)
      have h1 := (hχp_one (-σ)⁻¹ hp).2
      rw [show 1 + (-σ)⁻¹ * σ = 0 by field_simp [(show σ ≠ 0 by linarith)]; ring, mul_zero] at h1
      exact zero_ne_one h1
    have hχs_pos : ∀ (p : ℝ) (hp : 0 < p), 0 < χs p hp := fun p hp ↦ by
      have h1 := (hχp_one p hp).2
      exact pos_of_mul_pos_left (h1 ▸ zero_lt_one) (by nlinarith)
    have hτ_quad : ∀ (p : ℝ) (hp : 0 < p), 0 ≤ τ + (1 - γ) * p + σ * p ^ 2 := by
      intro p hp
      obtain ⟨_, hs_eq, ht_eq, hg_eq, _, _⟩ := hrel p hp
      obtain ⟨hχ1_p, hprod⟩ := hχp_one p hp
      have hτp := (hlem p hp).2.2.1
      have hγp : γp p hp = χs p hp * (γ - p * σ) := by
        have hdef := hγs p hp; rw [hg_eq, hs_eq] at hdef; linarith
      have hid : χs p hp * (τ + (1 - γ) * p + σ * p ^ 2) = τp p hp := by
        have hts : τs p hp = τp p hp + p * (γp p hp - 1) + p ^ 2 * σp p hp := by
          rw [hτs p hp, hχ1_p]
        rw [ht_eq, hγp, hs_eq] at hts
        linear_combination hts + p * hprod
      exact nonneg_of_mul_nonneg_right (hid ▸ hτp) (hχs_pos p hp)
    have hτ_nonneg : 0 ≤ τ := nonneg_of_quad_pos hτ_quad
    have hγ_le : γ ≤ 1 + 2 * √(σ * τ) := by
      by_contra hlt
      have hgt : 2 * √(σ * τ) < γ - 1 := by linarith
      have hg1_pos : 0 < γ - 1 := lt_of_le_of_lt (by positivity) hgt
      let p : ℝ := if σ = 0 then 1 else (γ - 1) / (4 * σ)
      have hp : 0 < p := by
        dsimp [p]; split_ifs with h0
        · exact zero_lt_one
        · exact div_pos hg1_pos (by linarith [hσ_nonneg.lt_of_ne' h0])
      have hlhs_pos : 0 < γ - 1 - 2 * p * σ := by
        dsimp [p]; split_ifs with h0
        · simp [h0, hg1_pos]
        · field_simp [h0]; linarith
      obtain ⟨_, hs_eq, ht_eq, hg_eq, _, _⟩ := hrel p hp
      obtain ⟨hχ1_p, hprod⟩ := hχp_one p hp
      have hc_pos := hχs_pos p hp
      have hγp : γp p hp = χs p hp * (γ - p * σ) := by
        have hdef := hγs p hp; rw [hg_eq, hs_eq] at hdef; linarith
      have hτp : τp p hp = χs p hp * (τ + (1 - γ) * p + σ * p ^ 2) := by
        have hts : τs p hp = τp p hp + p * (γp p hp - 1) + p ^ 2 * σp p hp := by
          rw [hτs p hp, hχ1_p]
        rw [ht_eq, hγp, hs_eq] at hts
        linear_combination -hts - p * hprod
      have hineq := (hlem p hp).2.2.2.2
      rw [hχ1_p, hγp, hs_eq, hτp,
        show χs p hp * σ * (χs p hp * (τ + (1 - γ) * p + σ * p ^ 2)) =
          (χs p hp) ^ 2 * (σ * (τ + (1 - γ) * p + σ * p ^ 2)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le] at hineq
      have hmul_le : γ - 1 - 2 * p * σ ≤ 2 * √(σ * (τ + (1 - γ) * p + σ * p ^ 2)) := by
        have h1 : (χs p hp)⁻¹ * (χs p hp * (γ - p * σ)) ≤
            (χs p hp)⁻¹ * (1 + 2 * (χs p hp * √(σ * (τ + (1 - γ) * p + σ * p ^ 2)))) :=
          mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hc_pos.le)
        have h2 : (χs p hp)⁻¹ = 1 + p * σ :=
          inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left hprod)
        rw [inv_mul_cancel_left₀ hc_pos.ne', mul_add, h2, mul_one, ← h2,
          mul_left_comm, inv_mul_cancel_left₀ hc_pos.ne'] at h1
        linarith
      have hsq1 : (γ - 1 - 2 * p * σ) ^ 2 ≤ 4 * (σ * (τ + (1 - γ) * p + σ * p ^ 2)) := by
        have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (σ * (τ + (1 - γ) * p + σ * p ^ 2))])
          hmul_le
        rwa [mul_pow, Real.sq_sqrt (mul_nonneg hσ_nonneg (hτ_quad p hp)),
          show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      have hsq2 : 4 * (σ * τ) < (γ - 1) ^ 2 := by
        have hsq := mul_lt_mul'' hgt hgt (by positivity) (by positivity)
        rwa [show 2 * √(σ * τ) * (2 * √(σ * τ)) = 4 * (√(σ * τ) ^ 2) by ring,
          Real.sq_sqrt (mul_nonneg hσ_nonneg hτ_nonneg), ← sq] at hsq
      nlinarith
    exact ⟨1, σ, τ, γ, η, θ, Or.inr rfl, hσ_nonneg, hτ_nonneg, hγ_le, by simp,
      fun p hp ↦ ⟨χs p hp, hχs_pos p hp, (hrel p hp).2.1, (hrel p hp).2.2.1,
        (hrel p hp).2.2.2.1, (hrel p hp).2.2.2.2.1, (hrel p hp).2.2.2.2.2, (mul_one _).symm⟩⟩
  · have hχs0 : ∀ (p : ℝ) (hp : 0 < p), χs p hp = 0 := fun p hp ↦ by
      obtain ⟨k, _, _, _, _, _, _, hs6⟩ := hprop p hp; simp [hs6, hχ1]
    rcases ne_or_eq (σp 1 zero_lt_one) 0 with hσ1 | hσ1
    · -- Case B: `χ_p* = 0` and `σ_p > 0` for all `p > 0` (Eq. (4.36)).
      have hσ1_pos : 0 < σp 1 zero_lt_one := ((hlem 1 zero_lt_one).2.1).lt_of_ne' hσ1
      have hσp_inv : ∀ (p : ℝ) (hp : 0 < p), χp p hp = 1 ∧ σp p hp = p⁻¹ := by
        intro p hp
        obtain ⟨k, hk, hs1, _, _, _, _, _⟩ := hprop p hp
        have hsp_pos : 0 < σp p hp := hs1 ▸ mul_pos hk hσ1_pos
        have hc : χp p hp = p * σp p hp := by
          have h0 := (hχs p hp).symm.trans (hχs0 p hp); linarith
        have hc_pos : 0 < χp p hp := hc ▸ mul_pos hp hsp_pos
        have hc1 : χp p hp = 1 := ((hlem p hp).1).resolve_left hc_pos.ne'
        rw [hc1] at hc
        exact ⟨hc1, eq_inv_of_mul_eq_one_right hc.symm⟩
      have hs1_eq : σp 1 zero_lt_one = 1 := by simpa using (hσp_inv 1 zero_lt_one).2
      let τ := τs 1 zero_lt_one; let γ := γs 1 zero_lt_one
      let η := ηp 1 zero_lt_one; let θ := θs 1 zero_lt_one
      have hrel : ∀ (p : ℝ) (hp : 0 < p),
          τs p hp = p⁻¹ * τ ∧ γs p hp = p⁻¹ * γ ∧ ηp p hp = p⁻¹ * η ∧ θs p hp = p⁻¹ * θ := by
        intro p hp
        obtain ⟨k, _, hs1, hs2, hs3, hs4, hs5, _⟩ := hprop p hp
        rw [(hσp_inv p hp).2, hs1_eq, mul_one] at hs1; subst hs1
        exact ⟨hs2, hs3, hs4, hs5⟩
      have hτ_quad : ∀ (p : ℝ) (hp : 0 < p), 0 ≤ τ + (-γ) * p + 1 * p ^ 2 := by
        intro p hp
        obtain ⟨hχ1_p, hsp⟩ := hσp_inv p hp
        obtain ⟨ht_eq, hg_eq, _, _⟩ := hrel p hp
        have hγp : γp p hp = p⁻¹ * γ - 1 := by
          have hg_def := (hγs p hp).symm.trans hg_eq
          rw [hsp, mul_inv_cancel₀ hp.ne'] at hg_def; linarith
        have hid : p⁻¹ * (τ + (-γ) * p + 1 * p ^ 2) = τp p hp := by
          have ht_def := (hτs p hp).symm.trans ht_eq
          rw [hsp, hχ1_p, hγp] at ht_def; field_simp [hp.ne'] at ht_def ⊢; linarith
        exact nonneg_of_mul_nonneg_right (hid ▸ (hlem p hp).2.2.1) (inv_pos.mpr hp)
      have hτ_nonneg : 0 ≤ τ := nonneg_of_quad_pos hτ_quad
      have hγ_le : γ ≤ 0 + 2 * √(1 * τ) := by
        rw [zero_add, one_mul]
        by_contra hlt
        have hgt : 2 * √τ < γ := by linarith
        have hg_pos : 0 < γ := lt_of_le_of_lt (by positivity) hgt
        let p : ℝ := γ / 4
        have hp : 0 < p := by dsimp [p]; linarith
        obtain ⟨hχ1_p, hsp⟩ := hσp_inv p hp
        obtain ⟨ht_eq, hg_eq, _, _⟩ := hrel p hp
        have hγp : γp p hp = p⁻¹ * γ - 1 := by
          have hg_def := (hγs p hp).symm.trans hg_eq
          rw [hsp, mul_inv_cancel₀ hp.ne'] at hg_def; linarith
        have hτp : τp p hp = p⁻¹ * (τ + (-γ) * p + 1 * p ^ 2) := by
          have ht_def := (hτs p hp).symm.trans ht_eq
          rw [hsp, hχ1_p, hγp] at ht_def; field_simp [hp.ne'] at ht_def ⊢; linarith
        have hineq := (hlem p hp).2.2.2.2
        rw [hχ1_p, hγp, hsp, hτp,
          show p⁻¹ * (p⁻¹ * (τ + (-γ) * p + 1 * p ^ 2)) =
            (p⁻¹) ^ 2 * (τ + (-γ) * p + 1 * p ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hp.le)] at hineq
        have hmul_le : γ - 2 * p ≤ 2 * √(τ + (-γ) * p + 1 * p ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hineq hp.le
          rw [mul_sub, mul_one, mul_inv_cancel_left₀ hp.ne', mul_add, mul_one,
            mul_left_comm p 2, mul_inv_cancel_left₀ hp.ne'] at h1
          linarith
        have hlhs_nonneg : 0 ≤ γ - 2 * p := by dsimp [p]; linarith
        have hsq1 : (γ - 2 * p) ^ 2 ≤ 4 * (τ + (-γ) * p + 1 * p ^ 2) := by
          have hsq := mul_self_le_mul_self hlhs_nonneg hmul_le
          have h4 : (2 * √(τ + (-γ) * p + 1 * p ^ 2)) * (2 * √(τ + (-γ) * p + 1 * p ^ 2)) =
              4 * (τ + (-γ) * p + 1 * p ^ 2) := by
            have hsqrt := Real.sq_sqrt (hτ_quad p hp)
            calc (2 * √(τ + (-γ) * p + 1 * p ^ 2)) * (2 * √(τ + (-γ) * p + 1 * p ^ 2))
                = 4 * (√(τ + (-γ) * p + 1 * p ^ 2) ^ 2) := by ring
              _ = 4 * (τ + (-γ) * p + 1 * p ^ 2) := by rw [hsqrt]
          rw [sq]; exact hsq.trans_eq h4
        have hsq2 : 4 * τ < γ ^ 2 := by
          have hsq := mul_lt_mul'' hgt hgt (by positivity) (by positivity)
          rwa [show 2 * √τ * (2 * √τ) = 4 * (√τ ^ 2) by ring, Real.sq_sqrt hτ_nonneg, ← sq] at hsq
        have hp_eq : p = γ / 4 := rfl
        rw [hp_eq] at hsq1
        linarith
      exact ⟨0, 1, τ, γ, η, θ, Or.inl rfl, zero_le_one, hτ_nonneg, hγ_le, by simp,
        fun p hp ↦ ⟨p⁻¹, inv_pos.mpr hp, by rw [(hσp_inv p hp).2, mul_one],
          (hrel p hp).1, (hrel p hp).2.1, (hrel p hp).2.2.1, (hrel p hp).2.2.2,
          by simp [hχs0 p hp]⟩⟩
    · have hσp0 : ∀ (p : ℝ) (hp : 0 < p), σp p hp = 0 ∧ χp p hp = 0 ∧ τp p hp = 1 ∧
          γs p hp = γp p hp ∧ τs p hp = 1 + p * γp p hp := by
        intro p hp
        obtain ⟨k, _, hs1, _, _, _, _, _⟩ := hprop p hp
        have hs0 : σp p hp = 0 := by simp [hs1, hσ1]
        have hc0 : χp p hp = 0 := by
          have h0 := (hχs p hp).symm.trans (hχs0 p hp); rw [hs0] at h0; linarith
        have ht1 : τp p hp = 1 := (hlem p hp).2.2.2.1 hc0
        exact ⟨hs0, hc0, ht1, by rw [hγs p hp, hs0]; ring,
          by rw [hτs p hp, hs0, hc0, ht1]; ring⟩
      by_cases hγ1 : γs 1 zero_lt_one = 0
      · -- Case C: `χ_p* = 0`, `σ_p = 0`, and `γ_p* = 0` for all `p > 0` (Eq. (4.37)).
        refine ⟨0, 0, 1, 0, ηp 1 zero_lt_one, θs 1 zero_lt_one, Or.inl rfl, le_rfl, zero_le_one,
          by simp, by simp, fun p hp ↦ ⟨1, zero_lt_one, ?_⟩⟩
        obtain ⟨k, _, _, hs2, hs3, hs4, hs5, _⟩ := hprop p hp
        obtain ⟨hs0, _, _, hgs, hts⟩ := hσp0 p hp
        obtain ⟨_, _, _, hgs1, hts1⟩ := hσp0 1 zero_lt_one
        have hg0 : γp p hp = 0 := by rw [← hgs, hs3, hγ1, mul_zero]
        have hg10 : γp 1 zero_lt_one = 0 := hgs1.symm.trans hγ1
        have ht_p : τs p hp = 1 := by simp [hts, hg0]
        have ht_1 : τs 1 zero_lt_one = 1 := by simp [hts1, hg10]
        have hk1 : k = 1 := by rw [ht_p, ht_1, mul_one] at hs2; exact hs2.symm
        subst hk1
        exact ⟨by simp [hs0], by simp [ht_p], by simp [hs3, hγ1], by simpa using hs4,
          by simpa using hs5, by simp [hχs0 p hp]⟩
      · -- Case D: `χ_p* = 0`, `σ_p = 0`, and `γ_p* ≠ 0` for all `p > 0` (Eq. (4.38)).
        let g1 := -γs 1 zero_lt_one
        let τ := τs 1 zero_lt_one / g1; let η := ηp 1 zero_lt_one / g1
        let θ := θs 1 zero_lt_one / g1
        have hgp_le_all : ∀ (p : ℝ) (hp : 0 < p), γp p hp ≤ 0 := by
          intro p hp
          obtain ⟨hs0, hc0, _, _, _⟩ := hσp0 p hp
          have hle := (hlem p hp).2.2.2.2
          rw [hc0, hs0, zero_mul, Real.sqrt_zero] at hle
          linarith
        have hrel : ∀ (p : ℝ) (hp : 0 < p), -γp p hp > 0 ∧ (-γp p hp) * (p + τ) = 1 ∧
            τs p hp = (-γp p hp) * τ ∧ ηp p hp = (-γp p hp) * η ∧ θs p hp = (-γp p hp) * θ := by
          intro p hp
          obtain ⟨k, hk, _, hs2, hs3, hs4, hs5, _⟩ := hprop p hp
          obtain ⟨hs0, _, _, hgs, hts⟩ := hσp0 p hp
          have hgp_ne : γp p hp ≠ 0 := by rw [← hgs, hs3]; exact mul_ne_zero hk.ne' hγ1
          have hneg_pos : 0 < -γp p hp := neg_pos.mpr ((hgp_le_all p hp).lt_of_ne hgp_ne)
          have ht_eq : τs p hp = (-γp p hp) * τ := by
            rw [hs2, ← hgs, hs3]; dsimp [τ, g1]; field_simp [hγ1]
          have hprod : (-γp p hp) * (p + τ) = 1 := by linarith [hts, ht_eq]
          exact ⟨hneg_pos, hprod, ht_eq,
            by rw [hs4, ← hgs, hs3]; dsimp [η, g1]; field_simp [hγ1],
            by rw [hs5, ← hgs, hs3]; dsimp [θ, g1]; field_simp [hγ1]⟩
        have hτ_nonneg : 0 ≤ τ := by
          by_contra hlt
          have hp : 0 < -τ := by linarith
          have h1 := (hrel (-τ) hp).2.1
          rw [neg_add_cancel, mul_zero] at h1
          exact zero_ne_one h1
        refine ⟨0, 0, τ, -1, η, θ, Or.inl rfl, le_rfl, hτ_nonneg, by simp, by simp,
          fun p hp ↦ ⟨-γp p hp, (hrel p hp).1, ?_⟩⟩
        obtain ⟨hs0, _, _, hgs, _⟩ := hσp0 p hp
        exact ⟨by simp [hs0], (hrel p hp).2.2.1, by rw [hgs]; ring,
          (hrel p hp).2.2.2.1, (hrel p hp).2.2.2.2, by simp [hχs0 p hp]⟩

/-- Conditional-variance classification for standard quadratic harnesses: if `(X_t)_{t ≥ 0}` is a
standard quadratic harness and `(1, X_r, X_u, X_r X_u, X_r², X_u²)` is `P`-a.e. linearly
independent for all `0 < r < u`, then there exist constants `χ ∈ {0, 1}`, `σ ≥ 0`, `τ ≥ 0`,
`γ ≤ χ + 2 √(σ τ)`, and `η, θ ∈ ℝ` with `(γ, σ, τ, χ) ≠ (0, 0, 0, 0)` such that
`0 < qhDenom τ σ γ χ r u` and the conditional-variance quadratic formula holds for all
`0 < r < s < u`. -/
theorem quadratic_harness_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2]) :
    ∃ χ σ τ γ η θ : ℝ,
      (χ = 0 ∨ χ = 1) ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ γ ≤ χ + 2 * √(σ * τ) ∧
      ¬ (γ = 0 ∧ σ = 0 ∧ τ = 0 ∧ χ = 0) ∧
      (∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom τ σ γ χ r u) ∧
      ∀ r s u : ℝ, 0 < r → r < s → s < u →
        Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
          ((s - r) * (u - s) / qhDenom τ σ γ χ r u) *
            qhQuadForm θ η τ σ (γ - χ) χ ((X u ω - X r ω) / (u - r))
              ((u * X r ω - r * X u ω) / (u - r)) := by
  choose ηp θp γp χp σp τp hlem using fun (p : ℝ) (hp : 0 < p) ↦
    quadratic_harness_lemma_p hQH hlin hp
  let τs : ∀ p : ℝ, 0 < p → ℝ := fun p hp ↦
    τp p hp + p * (γp p hp - χp p hp) + p ^ 2 * σp p hp
  let χs : ∀ p : ℝ, 0 < p → ℝ := fun p hp ↦ χp p hp - p * σp p hp
  let γs : ∀ p : ℝ, 0 < p → ℝ := fun p hp ↦ γp p hp + p * σp p hp
  let θs : ∀ p : ℝ, 0 < p → ℝ := fun p hp ↦ θp p hp + p * ηp p hp
  have hd_lem : ∀ (p : ℝ) (hp : 0 < p) (r u : ℝ), p < r → r < u →
      0 < qhDenom (τs p hp) (σp p hp) (γs p hp) (χs p hp) r u :=
    fun p hp ↦ (hlem p hp).2.2.2.2.2.1
  have hcv_lem : ∀ (p : ℝ) (hp : 0 < p) (r s u : ℝ), p < r → r < s → s < u →
      Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
        ((s - r) * (u - s) / qhDenom (τs p hp) (σp p hp) (γs p hp) (χs p hp) r u) *
          qhQuadForm (θs p hp) (ηp p hp) (τs p hp) (σp p hp) (γs p hp - χs p hp) (χs p hp)
            ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) :=
    fun p hp ↦ (hlem p hp).2.2.2.2.2.2
  have hprop : ∀ (p : ℝ) (hp : 0 < p), ∃ k : ℝ, 0 < k ∧
      σp p hp = k * σp 1 zero_lt_one ∧ τs p hp = k * τs 1 zero_lt_one ∧
      γs p hp = k * γs 1 zero_lt_one ∧ ηp p hp = k * ηp 1 zero_lt_one ∧
      θs p hp = k * θs 1 zero_lt_one ∧ χs p hp = k * χs 1 zero_lt_one := by
    intro p hp
    let r : ℝ := max p 1 + 1; let s : ℝ := max p 1 + 2; let u : ℝ := max p 1 + 3
    have hpr : p < r := lt_of_le_of_lt (le_max_left p 1) (lt_add_one _)
    have h1r : 1 < r := lt_of_le_of_lt (le_max_right p 1) (lt_add_one _)
    have hr0 : 0 < r := zero_lt_one.trans h1r
    have hrs : r < s := by dsimp [r, s]; linarith
    have hsu : s < u := by dsimp [s, u]; linarith
    have hru : r < u := hrs.trans hsu
    have hd_p := hd_lem p hp r u hpr hru
    have hd_1 := hd_lem 1 zero_lt_one r u h1r hru
    have hcv_p := hcv_lem p hp r s u hpr hrs hsu
    have hcv_1 := hcv_lem 1 zero_lt_one r s u h1r hrs hsu
    have hsru_ne : (s - r) * (u - s) ≠ 0 := by dsimp [r, s, u]; norm_num
    have hrew : ∀ d q : ℝ, ((s - r) * (u - s) / d) * q = (s - r) * (u - s) * (d⁻¹ * q) :=
      fun _ _ ↦ by ring
    have hq_eq : (fun ω ↦ (qhDenom (τs p hp) (σp p hp) (γs p hp) (χs p hp) r u)⁻¹ *
        qhQuadForm (θs p hp) (ηp p hp) (τs p hp) (σp p hp) (γs p hp - χs p hp) (χs p hp)
          ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r))) =ᵐ[P]
        fun ω ↦ (qhDenom (τs 1 zero_lt_one) (σp 1 zero_lt_one) (γs 1 zero_lt_one)
          (χs 1 zero_lt_one) r u)⁻¹ *
        qhQuadForm (θs 1 zero_lt_one) (ηp 1 zero_lt_one) (τs 1 zero_lt_one) (σp 1 zero_lt_one)
          (γs 1 zero_lt_one - χs 1 zero_lt_one) (χs 1 zero_lt_one)
          ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) := by
      filter_upwards [hcv_p.symm.trans hcv_1] with ω hω
      change ((s - r) * (u - s) / qhDenom (τs p hp) (σp p hp) (γs p hp) (χs p hp) r u) * _ =
        ((s - r) * (u - s) / qhDenom (τs 1 zero_lt_one) (σp 1 zero_lt_one) (γs 1 zero_lt_one)
          (χs 1 zero_lt_one) r u) * _ at hω
      rw [hrew, hrew] at hω
      exact mul_left_cancel₀ hsru_ne hω
    exact ⟨_, div_pos hd_p hd_1, qhQuadForm_basis_eq hru (hlin r u hr0 hru) hd_p.ne' hd_1.ne' hq_eq⟩
  obtain ⟨χ, σ, τ, γ, η, θ, hχ, hσ, hτ, hγ, hnz, hlam⟩ :=
    elim_shift_params ηp γp χp σp τp τs χs γs θs
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun p hp ↦ ⟨(hlem p hp).1, (hlem p hp).2.1, (hlem p hp).2.2.1,
        (hlem p hp).2.2.2.1, (hlem p hp).2.2.2.2.1⟩) hprop
  have hden_pos : ∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom τ σ γ χ r u := by
    intro r u hr hru
    let p : ℝ := r / 2
    have hp : 0 < p := half_pos hr; have hpr : p < r := half_lt_self hr
    obtain ⟨lam, hlam_pos, hσl, hτl, hγl, _, _, hχl⟩ := hlam p hp
    have hdp := hd_lem p hp r u hpr hru
    rw [hτl, hσl, hγl, hχl, qhDenom_mul_left] at hdp
    exact pos_of_mul_pos_right hdp hlam_pos.le
  refine ⟨χ, σ, τ, γ, η, θ, hχ, hσ, hτ, hγ, hnz, hden_pos, fun r s u hr hrs hsu ↦ ?_⟩
  let p : ℝ := r / 2
  have hp : 0 < p := half_pos hr; have hpr : p < r := half_lt_self hr
  obtain ⟨lam, hlam_pos, hσl, hτl, hγl, hηl, hθl, hχl⟩ := hlam p hp
  have hd_ne := (hden_pos r u hr (hrs.trans hsu)).ne'
  filter_upwards [hcv_lem p hp r s u hpr hrs hsu] with ω hω
  rw [hω, hθl, hηl, hτl, hσl, hγl, hχl, show lam * γ - lam * χ = lam * (γ - χ) by ring,
    qhDenom_mul_left, qhQuadForm_mul_left]
  field_simp [hlam_pos.ne', hd_ne]

/-- Global regression-coefficient formulas: for any tuple `(χ, σ, τ, γ, η, θ)` satisfying the
conditional-variance quadratic formula with `0 < qhDenom τ σ γ χ r u`, the six regression
coefficients are uniquely given by `qhDenom τ σ γ χ` and `(γ, η, θ, χ)`. -/
theorem quadratic_harness_coeffs_of_condVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A B C D E F : ℝ → ℝ → ℝ → ℝ}
    (hreg : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u)
    {χ σ τ γ η θ : ℝ}
    (hden : ∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom τ σ γ χ r u)
    (hcv : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
        ((s - r) * (u - s) / qhDenom τ σ γ χ r u) *
          qhQuadForm θ η τ σ (γ - χ) χ ((X u ω - X r ω) / (u - r))
            ((u * X r ω - r * X u ω) / (u - r)))
    {r s u : ℝ} (hr : 0 < r) (hrs : r < s) (hsu : s < u) :
    A s r u = (u - s) * qhDenom τ σ γ χ s u / ((u - r) * qhDenom τ σ γ χ r u) ∧
    B s r u = (s - r) * (u - s) * (γ + χ) / ((u - r) * qhDenom τ σ γ χ r u) ∧
    C s r u = (s - r) * qhDenom τ σ γ χ r s / ((u - r) * qhDenom τ σ γ χ r u) ∧
    D s r u = (s - r) * (u - s) * (η * u - θ) / ((u - r) * qhDenom τ σ γ χ r u) ∧
    E s r u = (s - r) * (u - s) * (θ - η * r) / ((u - r) * qhDenom τ σ γ χ r u) ∧
    F s r u = (s - r) * (u - s) * χ / qhDenom τ σ γ χ r u := by
  have hs0 : 0 ≤ s := (hr.trans hrs).le; have hu0 : 0 ≤ u := (hr.trans (hrs.trans hsu)).le
  have hru : r < u := hrs.trans hsu
  have hur_ne := (sub_pos.mpr hru).ne'; have hd_ne := (hden r u hr hru).ne'
  have hv_eq := condVar_ae_eq_condExp_sq_sub_sq_condExp
    (pastFutureSigma_le (r := r) hQH.1.1 hu0) (hQH.2.1 s hs0)
  refine qhQuadPoly_coeff_eq (hlin r u hr hru) ?_
  filter_upwards [hreg r s u hr hrs hsu, hv_eq, hcv r s u hr hrs hsu,
    hQH.1.2.2 r s u hr.le hrs hsu] with ω h2 hv hc h1
  have hsub := condVar_formula_of_coeffs (τ := τ) (σ := σ) (γ := γ) (χ := χ) (η := η) (θ := θ)
    (s := s) (xr := X r ω) (xu := X u ω) hur_ne hd_ne
  change Var[X s; P | pastFutureSigma X r u] ω = _ at hv hc
  change P[X s ^ 2 | pastFutureSigma X r u] ω = _ at h2
  rw [Pi.sub_apply, Pi.pow_apply, h2, h1] at hv
  rw [hc] at hv
  linarith

/-- Dichotomy of `χ ∈ {0, 1}` via the constant regression term `F_{sru}`, together with the
canonical three-branch normalization `(τ' = 1) ∨ (τ' = 0 ∧ σ' = 1) ∨ (τ' = 0 ∧ σ' = 0 ∧ γ' = -1)`
when `χ = 0`. -/
theorem quadratic_harness_chi_dichotomy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A B C D E F : ℝ → ℝ → ℝ → ℝ}
    (hreg : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u)
    {χ σ τ γ η θ : ℝ} (hχ : χ = 0 ∨ χ = 1) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hγ : γ ≤ χ + 2 * √(σ * τ)) (hnz : ¬ (γ = 0 ∧ σ = 0 ∧ τ = 0 ∧ χ = 0))
    (hden : ∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom τ σ γ χ r u)
    (hcv : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
        ((s - r) * (u - s) / qhDenom τ σ γ χ r u) *
          qhQuadForm θ η τ σ (γ - χ) χ ((X u ω - X r ω) / (u - r))
            ((u * X r ω - r * X u ω) / (u - r))) :
    ((∃ r s u : ℝ, 0 < r ∧ r < s ∧ s < u ∧ F s r u ≠ 0) →
      χ = 1 ∧ ∀ r s u : ℝ, 0 < r → r < s → s < u → F s r u ≠ 0) ∧
    ((∃ r s u : ℝ, 0 < r ∧ r < s ∧ s < u ∧ F s r u = 0) →
      χ = 0 ∧ (∀ r s u : ℝ, 0 < r → r < s → s < u → F s r u = 0) ∧
      ∃ σ' τ' γ' η' θ' : ℝ,
        0 ≤ σ' ∧ 0 ≤ τ' ∧ γ' ≤ 2 * √(σ' * τ') ∧
        (τ' = 1 ∨ (τ' = 0 ∧ σ' = 1) ∨ (τ' = 0 ∧ σ' = 0 ∧ γ' = -1)) ∧
        (∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom τ' σ' γ' 0 r u) ∧
        ∀ r s u : ℝ, 0 < r → r < s → s < u →
          Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
            ((s - r) * (u - s) / qhDenom τ' σ' γ' 0 r u) *
              qhQuadForm θ' η' τ' σ' γ' 0 ((X u ω - X r ω) / (u - r))
                ((u * X r ω - r * X u ω) / (u - r))) := by
  have hF_eq : ∀ {r s u : ℝ}, 0 < r → r < s → s < u →
      F s r u = (s - r) * (u - s) * χ / qhDenom τ σ γ χ r u := fun hr hrs hsu ↦
    (quadratic_harness_coeffs_of_condVar hQH hlin hreg hden hcv hr hrs hsu).2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rintro ⟨r₀, s₀, u₀, hr₀, hrs₀, hsu₀, hF₀⟩
    have hχ1 : χ = 1 := hχ.resolve_left fun h0 ↦ hF₀ (by simp [hF_eq hr₀ hrs₀ hsu₀, h0])
    refine ⟨hχ1, fun r s u hr hrs hsu ↦ ?_⟩
    have hd := hden r u hr (hrs.trans hsu); rw [hχ1] at hd
    rw [hF_eq hr hrs hsu, hχ1, mul_one]
    exact (div_pos (mul_pos (sub_pos.mpr hrs) (sub_pos.mpr hsu)) hd).ne'
  · rintro ⟨r₀, s₀, u₀, hr₀, hrs₀, hsu₀, hF₀⟩
    have hχ0 : χ = 0 := by
      rcases hχ with h0 | h1
      · exact h0
      · exfalso
        have hd := hden r₀ u₀ hr₀ (hrs₀.trans hsu₀); rw [h1] at hd
        have hpos : 0 < F s₀ r₀ u₀ := by
          rw [hF_eq hr₀ hrs₀ hsu₀, h1, mul_one]
          exact div_pos (mul_pos (sub_pos.mpr hrs₀) (sub_pos.mpr hsu₀)) hd
        exact hpos.ne' hF₀
    refine ⟨hχ0, fun r s u hr hrs hsu ↦ by simp [hF_eq hr hrs hsu, hχ0], ?_⟩
    have hscale : ∀ (c : ℝ), 0 < c →
        0 ≤ c * σ ∧ 0 ≤ c * τ ∧ c * γ ≤ 2 * √((c * σ) * (c * τ)) ∧
        (∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom (c * τ) (c * σ) (c * γ) 0 r u) ∧
        ∀ r s u : ℝ, 0 < r → r < s → s < u →
          Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
            ((s - r) * (u - s) / qhDenom (c * τ) (c * σ) (c * γ) 0 r u) *
              qhQuadForm (c * θ) (c * η) (c * τ) (c * σ) (c * γ) 0
                ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) := by
      intro c hc
      refine ⟨mul_nonneg hc.le hσ, mul_nonneg hc.le hτ, ?_, fun r u hr hru ↦ ?_,
        fun r s u hr hrs hsu ↦ ?_⟩
      · rw [show (c * σ) * (c * τ) = c ^ 2 * (σ * τ) by ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
        rw [hχ0, zero_add] at hγ; nlinarith
      · have hd := hden r u hr hru; rw [hχ0] at hd
        have hdm : qhDenom (c * τ) (c * σ) (c * γ) 0 r u = c * qhDenom τ σ γ 0 r u := by
          simpa using qhDenom_mul_left c τ σ γ 0 r u
        rw [hdm]; exact mul_pos hc hd
      · have hd_ne := (hden r u hr (hrs.trans hsu)).ne'; rw [hχ0] at hd_ne
        filter_upwards [hcv r s u hr hrs hsu] with ω hω
        rw [hω, hχ0, sub_zero]
        have hdm : qhDenom (c * τ) (c * σ) (c * γ) 0 r u = c * qhDenom τ σ γ 0 r u := by
          simpa using qhDenom_mul_left c τ σ γ 0 r u
        have hqm : qhQuadForm (c * θ) (c * η) (c * τ) (c * σ) (c * γ) 0
            ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) =
            c * qhQuadForm θ η τ σ γ 0
              ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r)) := by
          simpa using qhQuadForm_mul_left c θ η τ σ γ 0
            ((X u ω - X r ω) / (u - r)) ((u * X r ω - r * X u ω) / (u - r))
        rw [hdm, hqm]; field_simp [hc.ne', hd_ne]
    rcases hτ.eq_or_lt with hτ0 | hτ_pos
    · rcases hσ.eq_or_lt with hσ0 | hσ_pos
      · have hγ_le0 : γ ≤ 0 := by simpa [hχ0, ← hτ0, ← hσ0] using hγ
        have hγ_ne0 : γ ≠ 0 := fun hg0 ↦ hnz ⟨hg0, hσ0.symm, hτ0.symm, hχ0⟩
        have hγ_neg : 0 < -γ := neg_pos.mpr (hγ_le0.lt_of_ne hγ_ne0)
        obtain ⟨hs', ht', hg', hd', hcv'⟩ := hscale (-γ)⁻¹ (inv_pos.mpr hγ_neg)
        refine ⟨(-γ)⁻¹ * σ, (-γ)⁻¹ * τ, (-γ)⁻¹ * γ, (-γ)⁻¹ * η, (-γ)⁻¹ * θ,
          hs', ht', hg', Or.inr (Or.inr ⟨by simp [← hτ0], by simp [← hσ0], ?_⟩), hd', hcv'⟩
        field_simp [hγ_ne0]
      · obtain ⟨hs', ht', hg', hd', hcv'⟩ := hscale σ⁻¹ (inv_pos.mpr hσ_pos)
        exact ⟨σ⁻¹ * σ, σ⁻¹ * τ, σ⁻¹ * γ, σ⁻¹ * η, σ⁻¹ * θ, hs', ht', hg',
          Or.inr (Or.inl ⟨by simp [← hτ0], inv_mul_cancel₀ hσ_pos.ne'⟩), hd', hcv'⟩
    · obtain ⟨hs', ht', hg', hd', hcv'⟩ := hscale τ⁻¹ (inv_pos.mpr hτ_pos)
      exact ⟨τ⁻¹ * σ, τ⁻¹ * τ, τ⁻¹ * γ, τ⁻¹ * η, τ⁻¹ * θ, hs', ht', hg',
        Or.inl (inv_mul_cancel₀ hτ_pos.ne'), hd', hcv'⟩

private lemma not_isBounded_const_div_Ioc {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {f : ℝ → ℝ} (hf : ∀ r : ℝ, 0 < r → r ≤ s / 2 → c / r ≤ f r) :
    ¬ Bornology.IsBounded (f '' Set.Ioc 0 s) := fun hbdd ↦ by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hM1_pos : 0 < |M| + 1 := by positivity
  let r : ℝ := min (s / 2) (c / (|M| + 1))
  have hr_pos : 0 < r := lt_min (half_pos hs) (div_pos hc hM1_pos)
  have hrs2 : r ≤ s / 2 := min_le_left _ _
  have hrs : r ≤ s := hrs2.trans (half_lt_self hs).le
  have hcr : |M| + 1 ≤ c / r :=
    (le_div_iff₀ hr_pos).mpr
      (by linarith [(le_div_iff₀ hM1_pos).mp (min_le_right (s / 2) (c / (|M| + 1)))])
  have hfr : |M| + 1 ≤ f r := hcr.trans (hf r hr_pos hrs2)
  have hle := hM (f r) ⟨r, ⟨hr_pos, hrs⟩, rfl⟩
  rw [Real.norm_of_nonneg (hM1_pos.le.trans hfr)] at hle
  linarith [le_abs_self M]

/-- Degenerate boundary behavior: when `χ = τ = 0` and either `σ > 0` or `σ = 0 ∧ γ < 0`, for
every `0 < s < u` we have `A_{sru} = s (u - s) / (r (u - r))` on `0 < r < s`, and both
`r ↦ A_{sru}` and the variance prefactor `r ↦ (s - r) (u - s) / qhDenom τ σ γ χ r u` are
unbounded near `r = 0` on `Set.Ioc 0 s`. -/
theorem quadratic_harness_unbounded_near_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hQH : IsStandardQuadraticHarness X P)
    (hlin : ∀ r u : ℝ, 0 < r → r < u →
      AELinearIndep P ![fun _ ↦ 1, X r, X u, fun ω ↦ X r ω * X u ω,
        fun ω ↦ X r ω ^ 2, fun ω ↦ X u ω ^ 2])
    {A B C D E F : ℝ → ℝ → ℝ → ℝ}
    (hreg : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ X s ω ^ 2 | pastFutureSigma X r u] =ᵐ[P]
        fun ω ↦ A s r u * X r ω ^ 2 + B s r u * (X r ω * X u ω) + C s r u * X u ω ^ 2 +
          D s r u * X r ω + E s r u * X u ω + F s r u)
    {χ σ τ γ η θ : ℝ}
    (hdeg : (χ = 0 ∧ τ = 0 ∧ 0 < σ) ∨ (χ = 0 ∧ τ = 0 ∧ σ = 0 ∧ γ < 0))
    (hden : ∀ r u : ℝ, 0 < r → r < u → 0 < qhDenom τ σ γ χ r u)
    (hcv : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      Var[X s; P | pastFutureSigma X r u] =ᵐ[P] fun ω ↦
        ((s - r) * (u - s) / qhDenom τ σ γ χ r u) *
          qhQuadForm θ η τ σ (γ - χ) χ ((X u ω - X r ω) / (u - r))
            ((u * X r ω - r * X u ω) / (u - r)))
    {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    (∀ r : ℝ, 0 < r → r < s → A s r u = s * (u - s) / (r * (u - r))) ∧
    ¬ Bornology.IsBounded ((fun r ↦ A s r u) '' Set.Ioc 0 s) ∧
    ¬ Bornology.IsBounded ((fun r ↦ (s - r) * (u - s) / qhDenom τ σ γ χ r u) '' Set.Ioc 0 s) := by
  have hχ0 : χ = 0 := hdeg.elim And.left And.left
  have hτ0 : τ = 0 := hdeg.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
  have hden_fac : ∀ x y : ℝ, qhDenom τ σ γ χ x y = x * (σ * y - γ) := by
    intro x y; rw [qhDenom_def, hχ0, hτ0]; ring
  have hK_pos : 0 < σ * u - γ := by
    have hd := hden s u hs hsu; rw [hden_fac] at hd; exact pos_of_mul_pos_right hd hs.le
  have hA_eq : ∀ r : ℝ, 0 < r → r < s → A s r u = s * (u - s) / (r * (u - r)) := by
    intro r hr hrs
    have hA := (quadratic_harness_coeffs_of_condVar hQH hlin hreg hden hcv hr hrs hsu).1
    have hKs_ne : u * σ - γ ≠ 0 := by linarith
    have hur_ne := (sub_pos.mpr (hrs.trans hsu)).ne'
    rw [hA, hden_fac s u, hden_fac r u]; field_simp [hr.ne', hur_ne, hK_pos.ne', hKs_ne]
  have hu_pos : 0 < u := hs.trans hsu
  refine ⟨hA_eq,
    not_isBounded_const_div_Ioc (div_pos (mul_pos hs (sub_pos.mpr hsu)) hu_pos) hs ?_,
    not_isBounded_const_div_Ioc (div_pos (mul_pos (half_pos hs) (sub_pos.mpr hsu)) hK_pos) hs ?_⟩
  · intro r hr hrs2
    have hrs : r < s := lt_of_le_of_lt hrs2 (half_lt_self hs)
    have hur_pos : 0 < u - r := by linarith
    rw [hA_eq r hr hrs, div_div, mul_comm u r]
    exact div_le_div_of_nonneg_left (mul_pos hs (sub_pos.mpr hsu)).le (mul_pos hr hur_pos)
      (mul_le_mul_of_nonneg_left (by linarith) hr.le)
  · intro r hr hrs2
    rw [hden_fac r u, div_div, mul_comm (σ * u - γ) r]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hsu).le)
      (mul_pos hr hK_pos).le

end Classification

end Papers.arxiv_2007_03082
