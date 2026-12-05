module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.BiInvariant
public import Papers.arxiv_2012_11054.CenterDimOneModels

/-!
# Table 2 (`[AFV]` Notation) Models, Equivalences, and Remark 3.1 Unimodularity

Formalizes all eight $5$-dimensional metric Lie algebras in Table 2 of
`arXiv:2012.11054` (`g3Lie`, `g2Lie`, `g8Lie`, `g4Lie`, `g5Lie`, `g6Lie`, `g7Lie`, `h5Lie`),
including the non-diagonal positive-definite metric `g6Gram` on `g6Lie`, constructs explicit
isometric Lie equivalences to `Table1Row1` through `Table1Row8`, verifies every strict CKY tensor
and exact Table 2 `2`-form formula in `{e¹, e², e³, e⁴, e⁵}`, and establishes Remark 3.1:
Sasakian specializations at `a₁ = a₂ = 1` / `c = 1` and unimodularity of `g3Lie` and `h5Lie`
versus non-unimodularity of the remaining six families via `LieAlgebra.traceAd`.

## Main declarations

* `Papers.arxiv_2012_11054.g3Lie`, `g2Lie`, `g8Lie`, `g4Lie`, `g5Lie`, `g6Lie`, `g7Lie`,
  `h5Lie` and their canonical bases `g3Basis`..`h5Basis`.
* `Papers.arxiv_2012_11054.g3ToTable1Row1Equiv`..`h5ToTable1Row8Equiv` and their
  `*_isIsometricLieEquiv` proofs.
* `Papers.arxiv_2012_11054.g3CKYEnd`..`h5CKYEnd`, `*_isCKYWith`, and `*_twoForm` verifying every
  Table 2 `2`-form entry verbatim.
* `Papers.arxiv_2012_11054.g3Lie_isSasakianMetricLieAlgebra`..
  `h5Lie_isSasakianMetricLieAlgebra`, `g3Lie_isUnimodular`, `h5Lie_isUnimodular`, and
  `g2Lie_not_isUnimodular`..`g7Lie_not_isUnimodular` (Remark 3.1).

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 3, Table 2 (`\label{NotacionNueva}`, unifying notation with `[AFV]`) and Remark 3.1.

## Formalization Notes

None (note that the row label on line 756 of `main.tex` prints `(\mathfrak{g}_6, \ip_{t,a_1,a_2})`
while the Gram matrix and $2$-form entry use `t, c`, matching `c = a₁ = a₂` from Table 1, Row 6).
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Table 2 Builders, Transport Helpers, and Unimodularity Criteria -/

section Table2Builders

/-- Diagonal `5 × 5` positive-definite matrix helper. -/
theorem diag5_posDef {d₀ d₁ d₂ d₃ d₄ : ℝ} (h₀ : 0 < d₀) (h₁ : 0 < d₁)
    (h₂ : 0 < d₂) (h₃ : 0 < d₃) (h₄ : 0 < d₄) : (Matrix.diagonal ![d₀, d₁, d₂, d₃, d₄]).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption

private lemma centralExt_sum_fst {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ} {r : ℝ} {hr : 0 < r}
    (f : Fin 5 → CentralExtLieAlgebra H μ hμ r hr) :
    (∑ i : Fin 5, f i).toProd.1 = ∑ i : Fin 5, (f i).toProd.1 :=
  map_sum (LinearMap.fst ℝ H ℝ ∘ₗ CentralExtLieAlgebra.toProdEquiv.toLinearMap) f Finset.univ

private lemma centralExt_sum_snd {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {μ : H [⋀^Fin 2]→L[ℝ] ℝ} {hμ : IsClosedForm μ} {r : ℝ} {hr : 0 < r}
    (f : Fin 5 → CentralExtLieAlgebra H μ hμ r hr) :
    (∑ i : Fin 5, f i).toProd.2 = ∑ i : Fin 5, (f i).toProd.2 :=
  map_sum (LinearMap.snd ℝ H ℝ ∘ₗ CentralExtLieAlgebra.toProdEquiv.toLinearMap) f Finset.univ

private lemma metricFinLie_sum_toFun {n : ℕ} {d : FinLieData n} {G : Matrix (Fin n) (Fin n) ℝ}
    {hG : G.PosDef} (f : Fin 5 → MetricFinLie d G hG) (k : Fin n) :
    (∑ i : Fin 5, f i).toLie.toFun k = ∑ i : Fin 5, (f i).toLie.toFun k := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five]; simp

private def mkIsometryOfGram {d : FinLieData 5} {G : Matrix (Fin 5) (Fin 5) ℝ} {hG : G.PosDef}
    {L₂ : Type*} [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₂] (hdim : Module.finrank ℝ L₂ = 5) (v : Fin 5 → L₂)
    (hinner : ∀ i j : Fin 5, ⟪v i, v j⟫ = G i j) :
    MetricFinLie d G hG ≃ₗᵢ[ℝ] L₂ :=
  let b₁ := MetricFinLie.basis (d := d) (G := G) (hG := hG)
  let f : MetricFinLie d G hG →ₗ[ℝ] L₂ := b₁.constr ℝ v
  have hf_inner : ∀ x y : MetricFinLie d G hG, ⟪f x, f y⟫ = ⟪x, y⟫ := fun x y ↦ by
    have hx := (b₁.sum_repr x).symm; have hy := (b₁.sum_repr y).symm
    conv_lhs => rw [hx, hy]
    simp only [map_sum, map_smul, f, Module.Basis.constr_basis, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hinner]
    conv_rhs => rw [hx, hy]
    simp only [b₁, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      MetricFinLie.inner_basis]
  have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hf_inner x x]
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    have hn : ‖x‖ = 0 := by rw [← hf_norm x, hx, norm_zero]
    exact norm_eq_zero.mp hn
  have hf_surj : Function.Surjective f := LinearMap.range_eq_top.mp <|
    Submodule.eq_top_of_finrank_eq <| by
      rw [← (LinearEquiv.ofInjective f hf_inj).finrank_eq, GramLieAlgebra.finrank, hdim]
  LinearIsometryEquiv.mk (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_norm

@[simp] private lemma mkIsometryOfGram_basis {d : FinLieData 5} {G : Matrix (Fin 5) (Fin 5) ℝ}
    {hG : G.PosDef} {L₂ : Type*} [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (hdim : Module.finrank ℝ L₂ = 5) (v : Fin 5 → L₂)
    (hinner : ∀ i j : Fin 5, ⟪v i, v j⟫ = G i j) (i : Fin 5) :
    mkIsometryOfGram (d := d) (G := G) (hG := hG) hdim v hinner (MetricFinLie.basis i) = v i :=
  Module.Basis.constr_basis (MetricFinLie.basis (d := d) (G := G) (hG := hG)) ℝ v i

private lemma mkIsometryOfGram_bracket_basis {d : FinLieData 5} {G : Matrix (Fin 5) (Fin 5) ℝ}
    {hG : G.PosDef} {L₂ : Type*} [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (hdim : Module.finrank ℝ L₂ = 5) (v : Fin 5 → L₂)
    (hinner : ∀ i j : Fin 5, ⟪v i, v j⟫ = G i j) (i j : Fin 5) :
    mkIsometryOfGram (d := d) (G := G) (hG := hG) hdim v hinner
        ⁅MetricFinLie.basis (d := d) (G := G) (hG := hG) i, MetricFinLie.basis j⁆ =
      ∑ m : Fin 5, d.br (Pi.single i 1) (Pi.single j 1) m • v m := by
  let b := MetricFinLie.basis (d := d) (G := G) (hG := hG)
  conv_lhs => rw [← b.sum_repr ⁅b i, b j⁆]
  simp only [map_sum, map_smul, b, MetricFinLie.basis_repr_apply, MetricFinLie.bracket_toFun,
    MetricFinLie.toFun_basis, mkIsometryOfGram_basis]

private lemma isIsometricLieEquiv_of_basis_lt {d : FinLieData 5} {G : Matrix (Fin 5) (Fin 5) ℝ}
    {hG : G.PosDef} {L₂ : Type*} [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂]
    (e : MetricFinLie d G hG ≃ₗᵢ[ℝ] L₂)
    (h : ∀ i j : Fin 5, i < j →
      e ⁅MetricFinLie.basis (d := d) (G := G) (hG := hG) i, MetricFinLie.basis j⁆ =
        ⁅e (MetricFinLie.basis i), e (MetricFinLie.basis j)⁆) :
    IsIsometricLieEquiv e := by
  let b := MetricFinLie.basis (d := d) (G := G) (hG := hG)
  have hall : ∀ i j : Fin 5, e ⁅b i, b j⁆ = ⁅e (b i), e (b j)⁆ := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · simp only [lie_self, map_zero]
    · rw [← lie_skew (b i) (b j), map_neg, h j i hji, lie_skew]
  have hl : ∀ (u : MetricFinLie d G hG) (g : Fin 5 → MetricFinLie d G hG),
      ⁅u, ∑ i, g i⁆ = ∑ i, ⁅u, g i⁆ := fun u g ↦
    map_sum (LieAlgebra.ad ℝ (MetricFinLie d G hG) u) g Finset.univ
  have hr : ∀ (f : Fin 5 → MetricFinLie d G hG) (v : MetricFinLie d G hG),
      ⁅∑ i, f i, v⁆ = ∑ i, ⁅f i, v⁆ := fun f v ↦ by
    rw [← lie_skew, hl, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [lie_skew]
  have hl₂ : ∀ (u : L₂) (g : Fin 5 → L₂), ⁅u, ∑ i, g i⁆ = ∑ i, ⁅u, g i⁆ := fun u g ↦
    map_sum (LieAlgebra.ad ℝ L₂ u) g Finset.univ
  have hr₂ : ∀ (f : Fin 5 → L₂) (v : L₂), ⁅∑ i, f i, v⁆ = ∑ i, ⁅f i, v⁆ := fun f v ↦ by
    rw [← lie_skew, hl₂, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [lie_skew]
  intro x y; conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [hr, hl, hr₂, hl₂, smul_lie, lie_smul, map_sum, map_smul, hall]

private lemma isCKYWith_of_conj_basis4 {d : FinLieData 5} {G : Matrix (Fin 5) (Fin 5) ℝ}
    {hG : G.PosDef} {L₂ : Type*} [TauCeti.NormedLieRing L₂]
    [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    {e : MetricFinLie d G hG ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e)
    {T : L₂ →ₗ[ℝ] L₂} {ξ : L₂} (hT : IsCKYWith T ξ) {c : ℝ}
    (hc : e (c • MetricFinLie.basis 4) = ξ) :
    IsCKYWith (e.symm.toLinearEquiv.conj T) (c • MetricFinLie.basis 4) := by
  have hsymm : e.symm ξ = c • MetricFinLie.basis 4 := by rw [← hc, e.symm_apply_apply]
  simpa only [hsymm] using he.symm.isCKYWith_conj hT

private lemma twoForm_table2_eq {d : FinLieData 5} {G : Matrix (Fin 5) (Fin 5) ℝ} {hG : G.PosDef}
    {L₂ : Type*} [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂]
    (e : MetricFinLie d G hG ≃ₗᵢ[ℝ] L₂) {T : L₂ →ₗ[ℝ] L₂}
    (hT_conj : IsSkewSymmetric (e.symm.toLinearEquiv.conj T))
    {b₀ : Module.Basis (Fin 5) ℝ (MetricFinLie d G hG)} (hb : b₀ = MetricFinLie.basis)
    (p₁ q₁ p₂ q₂ : Fin 5) (hpq₁ : p₁ < q₁) (hpq₂ : p₂ < q₂) (c₁ c₂ : ℝ)
    (heval : ∀ i j : Fin 5, i < j →
      ⟪T (e (MetricFinLie.basis i)), e (MetricFinLie.basis j)⟫ =
        (if i = p₁ ∧ j = q₁ then c₁ else 0) + (if i = p₂ ∧ j = q₂ then c₂ else 0)) :
    twoFormOfEnd (e.symm.toLinearEquiv.conj T) hT_conj =
      c₁ • wedgeOneForms (basisOneForm b₀ p₁) (basisOneForm b₀ q₁) +
        c₂ • wedgeOneForms (basisOneForm b₀ p₂) (basisOneForm b₀ q₂) := by
  subst hb
  refine twoForm_ext_basis MetricFinLie.basis _ _ fun i j hij ↦ ?_
  rw [twoFormOfEnd_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    wedgeOneForms_basisOneForm_apply, wedgeOneForms_basisOneForm_apply, smul_eq_mul, smul_eq_mul]
  change ⟪e.symm (T (e (MetricFinLie.basis i))), MetricFinLie.basis j⟫ = _
  rw [← e.inner_map_map, e.apply_symm_apply, heval i j hij]
  have hterm : ∀ p q : Fin 5, p < q →
      (if p = i then (1 : ℝ) else 0) * (if q = j then 1 else 0) -
        (if p = j then (1 : ℝ) else 0) * (if q = i then 1 else 0) =
        if i = p ∧ j = q then 1 else 0 := fun p q hpq ↦ by
    by_cases h1 : i = p ∧ j = q
    · rcases h1 with ⟨rfl, rfl⟩; simp [hij.ne, hij.ne']
    · rw [ite_eq_right h1]
      have h2 : ¬ (p = j ∧ q = i) := fun ⟨hpj, hqi⟩ ↦ absurd (hpj ▸ hqi ▸ hpq) (lt_asymm hij)
      by_cases hpi : p = i
      · have hqj : q ≠ j := fun h ↦ h1 ⟨hpi.symm, h.symm⟩
        have hqi : q ≠ i := fun h ↦ absurd (hpi ▸ h ▸ hpq) (lt_irrefl _)
        simp [hpi, hqj, hqi]
      · by_cases hpj : p = j
        · have hqi : q ≠ i := fun h ↦ h2 ⟨hpj, h⟩
          have hqj : q ≠ j := fun h ↦ absurd (hpj ▸ h ▸ hpq) (lt_irrefl _)
          simp [hqj, hqi]
        · simp [hpi, hpj]
  rw [hterm p₁ q₁ hpq₁, hterm p₂ q₂ hpq₂]
  by_cases h1 : i = p₁ ∧ j = q₁ <;> by_cases h2 : i = p₂ ∧ j = q₂ <;> simp [h1, h2]

private lemma twoForm_table2_centralExt_eq {d₅ : FinLieData 5} {G₅ : Matrix (Fin 5) (Fin 5) ℝ}
    {hG₅ : G₅.PosDef} {d₄ : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG₄ : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {S : MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄ →ₗ[ℝ]
      MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄}
    {hS_sk : IsSkewSymmetric S} {hS_bij : Function.Bijective S}
    {hμ : IsClosedForm (centralExtTwoForm S hS_sk hS_bij)}
    (e : MetricFinLie d₅ G₅ hG₅ ≃ₗᵢ[ℝ] CentralExtLieAlgebra
      (MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄)
      (centralExtTwoForm S hS_sk hS_bij) hμ 1 zero_lt_one)
    {T : CentralExtLieAlgebra (MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄)
      (centralExtTwoForm S hS_sk hS_bij) hμ 1 zero_lt_one →ₗ[ℝ]
      CentralExtLieAlgebra (MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄)
      (centralExtTwoForm S hS_sk hS_bij) hμ 1 zero_lt_one}
    (hT_conj : IsSkewSymmetric (e.symm.toLinearEquiv.conj T))
    {b₀ : Module.Basis (Fin 5) ℝ (MetricFinLie d₅ G₅ hG₅)} (hb : b₀ = MetricFinLie.basis)
    (hTeq : T = centralExtEnd S) (hS : ∀ u, S u = MetricFinLie.adaptedEnd a₁ a₂ u)
    (p₁ q₁ p₂ q₂ : Fin 5) (hpq₁ : p₁ < q₁) (hpq₂ : p₂ < q₂) (c₁ c₂ : ℝ)
    (vCoords : Fin 5 → Fin 4 → ℝ)
    (hv₁ : ∀ m : Fin 5, ∀ k : Fin 4,
      (e (MetricFinLie.basis m)).toProd.1.toLie.toFun k = vCoords m k)
    (heval : ∀ i j : Fin 5, i < j →
      (t₁ * a₁) * (vCoords i 0 * vCoords j 1 - vCoords i 1 * vCoords j 0) +
        (t₂ * a₂) * (vCoords i 2 * vCoords j 3 - vCoords i 3 * vCoords j 2) =
        (if i = p₁ ∧ j = q₁ then c₁ else 0) + (if i = p₂ ∧ j = q₂ then c₂ else 0)) :
    twoFormOfEnd (e.symm.toLinearEquiv.conj T) hT_conj =
      c₁ • wedgeOneForms (basisOneForm b₀ p₁) (basisOneForm b₀ q₁) +
        c₂ • wedgeOneForms (basisOneForm b₀ p₂) (basisOneForm b₀ q₂) := by
  refine twoForm_table2_eq e hT_conj hb p₁ q₁ p₂ q₂ hpq₁ hpq₂ c₁ c₂ fun i j hij ↦ ?_
  rw [hTeq, CentralExtLieAlgebra.inner_eq, centralExtEnd_fst, centralExtEnd_snd, zero_mul,
    mul_zero, add_zero, hS, MetricFinLie.inner_eq]
  have hv₁' : ∀ m : Fin 5, (e (MetricFinLie.basis m)).toProd.1.toLie.toFun = vCoords m :=
    fun m ↦ funext (hv₁ m)
  simp only [MetricFinLie.adaptedEnd_toFun, hv₁', dotProduct, Matrix.mulVec,
    Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← heval i j hij]; ring

private lemma adapted_centralExtTwoForm_coords {d : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    (S : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG →ₗ[ℝ]
      MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG)
    (hS_sk : IsSkewSymmetric S) (hS_bij : Function.Bijective S)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hS : ∀ u, S u = MetricFinLie.adaptedEnd a₁ a₂ u)
    (x y : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG) :
    centralExtTwoForm S hS_sk hS_bij ![x, y] =
      (2 * t₁ / a₁) * (x.toLie.toFun 0 * y.toLie.toFun 1 - x.toLie.toFun 1 * y.toLie.toFun 0) +
      (2 * t₂ / a₂) * (x.toLie.toFun 2 * y.toLie.toFun 3 - x.toLie.toFun 3 * y.toLie.toFun 2) := by
  let eS := LinearEquiv.ofBijective S hS_bij
  let xInv : MetricFinLie d (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG :=
    GramLieAlgebra.ofLie ⟨![a₁⁻¹ * x.toLie.toFun 1, -(a₁⁻¹ * x.toLie.toFun 0),
      a₂⁻¹ * x.toLie.toFun 3, -(a₂⁻¹ * x.toLie.toFun 2)]⟩
  have hx : eS.symm x = xInv := eS.injective <| by
    rw [eS.apply_symm_apply]; dsimp only [eS, LinearEquiv.ofBijective_apply]
    rw [hS]; apply MetricFinLie.ext_coords; intro k; fin_cases k <;> simp [xInv, ha₁, ha₂]
  rw [centralExtTwoForm_apply]; change -2 * ⟪eS.symm x, y⟫ = _
  rw [hx, MetricFinLie.inner_eq]
  simp only [xInv, MetricFinLie.toFun_ofLie, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [ha₁, ha₂]; ring

private lemma isIsometricLieEquiv_centralExt_mkIsometryOfGram
    {d₅ : FinLieData 5} {G₅ : Matrix (Fin 5) (Fin 5) ℝ} {hG₅ : G₅.PosDef}
    {d₄ : FinLieData 4} {t₁ t₂ a₁ a₂ : ℝ}
    {hG₄ : (Matrix.diagonal ![t₁, t₁, t₂, t₂]).PosDef}
    {S : MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄ →ₗ[ℝ]
      MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄}
    (hS_sk : IsSkewSymmetric S) (hS_bij : Function.Bijective S)
    {hμ : IsClosedForm (centralExtTwoForm S hS_sk hS_bij)}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hS : ∀ u, S u = MetricFinLie.adaptedEnd a₁ a₂ u)
    (hdim : Module.finrank ℝ (CentralExtLieAlgebra
      (MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄)
      (centralExtTwoForm S hS_sk hS_bij) hμ 1 zero_lt_one) = 5)
    (v : Fin 5 → CentralExtLieAlgebra
      (MetricFinLie d₄ (Matrix.diagonal ![t₁, t₁, t₂, t₂]) hG₄)
      (centralExtTwoForm S hS_sk hS_bij) hμ 1 zero_lt_one)
    (hinner : ∀ i j : Fin 5, ⟪v i, v j⟫ = G₅ i j)
    (vCoords : Fin 5 → Fin 4 → ℝ) (vSnd : Fin 5 → ℝ)
    (hv₁ : ∀ m : Fin 5, ∀ k : Fin 4, (v m).toProd.1.toLie.toFun k = vCoords m k)
    (hv₂ : ∀ m : Fin 5, (v m).toProd.2 = vSnd m)
    (hfst : ∀ i j : Fin 5, i < j → ∀ k : Fin 4,
      (∑ m : Fin 5, d₅.br (Pi.single i 1) (Pi.single j 1) m * vCoords m k) =
        d₄.br (vCoords i) (vCoords j) k)
    (hsnd : ∀ i j : Fin 5, i < j →
      (∑ m : Fin 5, d₅.br (Pi.single i 1) (Pi.single j 1) m * vSnd m) =
        (2 * t₁ / a₁) * (vCoords i 0 * vCoords j 1 - vCoords i 1 * vCoords j 0) +
        (2 * t₂ / a₂) * (vCoords i 2 * vCoords j 3 - vCoords i 3 * vCoords j 2)) :
    IsIsometricLieEquiv (mkIsometryOfGram (d := d₅) (G := G₅) (hG := hG₅) hdim v hinner) := by
  have hv₁' : ∀ m : Fin 5, (v m).toProd.1.toLie.toFun = vCoords m := fun m ↦ funext (hv₁ m)
  refine isIsometricLieEquiv_of_basis_lt _ fun i j hij ↦ ?_
  rw [mkIsometryOfGram_bracket_basis, mkIsometryOfGram_basis, mkIsometryOfGram_basis]
  apply CentralExtLieAlgebra.ext
  · apply MetricFinLie.ext_coords; intro k
    rw [centralExt_sum_fst, CentralExtLieAlgebra.bracket_fst, metricFinLie_sum_toFun,
      MetricFinLie.bracket_toFun]
    simp only [CentralExtLieAlgebra.smul_fst, MetricFinLie.toFun_smul, hv₁']
    exact hfst i j hij k
  · rw [centralExt_sum_snd, CentralExtLieAlgebra.bracket_snd,
      adapted_centralExtTwoForm_coords S hS_sk hS_bij ha₁ ha₂ hS]
    simp only [CentralExtLieAlgebra.smul_snd, hv₂, hv₁']
    exact hsnd i j hij

private lemma metricFinLie_isUnimodular_of_trace_zero {d : FinLieData 5}
    {G : Matrix (Fin 5) (Fin 5) ℝ} {hG : G.PosDef}
    (htr : ∀ u : Fin 5 → ℝ, ∑ i : Fin 5, d.br u (Pi.single i 1) i = 0) :
    LieAlgebra.IsUnimodular ℝ (MetricFinLie d G hG) := by
  rw [LieAlgebra.isUnimodular_iff]; intro x
  rw [LinearMap.trace_eq_matrix_trace ℝ MetricFinLie.basis, Matrix.trace]
  have heq : ∑ i : Fin 5, (LinearMap.toMatrix MetricFinLie.basis MetricFinLie.basis
      (LieAlgebra.ad ℝ (MetricFinLie d G hG) x)).diag i =
      ∑ i : Fin 5, d.br x.toLie.toFun (Pi.single i 1) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply,
      MetricFinLie.basis_repr_apply, MetricFinLie.bracket_toFun, MetricFinLie.toFun_basis]
  rw [heq, htr]

private lemma metricFinLie_traceAd_basis {d : FinLieData 5} {G : Matrix (Fin 5) (Fin 5) ℝ}
    {hG : G.PosDef} (p : Fin 5) :
    LieAlgebra.traceAd ℝ (MetricFinLie d G hG) (MetricFinLie.basis p) =
      ∑ i : Fin 5, d.br (Pi.single p 1) (Pi.single i 1) i := by
  rw [LieAlgebra.traceAd_apply, LinearMap.trace_eq_matrix_trace ℝ MetricFinLie.basis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LieAlgebra.ad_apply,
    MetricFinLie.basis_repr_apply, MetricFinLie.bracket_toFun, MetricFinLie.toFun_basis,
    MetricFinLie.toFun_basis]

private lemma metricFinLie_not_isUnimodular_of_basis {d : FinLieData 5}
    {G : Matrix (Fin 5) (Fin 5) ℝ} {hG : G.PosDef} (p : Fin 5)
    (hne : ∑ i : Fin 5, d.br (Pi.single p 1) (Pi.single i 1) i ≠ 0) :
    ¬ LieAlgebra.IsUnimodular ℝ (MetricFinLie d G hG) := fun h ↦
  hne (by
    rw [← metricFinLie_traceAd_basis (d := d) (G := G) (hG := hG) p]
    exact LieAlgebra.trace_ad_eq_zero ℝ _ _)

end Table2Builders

/-! ### 2. Table 2 Row 1: $(\mathfrak{g}_3, \langle\cdot,\cdot\rangle_{t,a_1,a_2})$ -/

section Table2G3

/-- Coordinate Lie bracket data for `g₃` in Table 2. -/
def g3Data : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![0, u 0 * v 2 - u 2 * v 0, -(u 0 * v 1 - u 1 * v 0), 0,
    -(u 0 * v 3 - u 3 * v 0) - (u 1 * v 2 - u 2 * v 1)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Table 2, Row 1**: `(g₃, ⟨·,·⟩_{t,a₁,a₂})` with metric
`diag(t, t, t, a₁² t / a₂², 4 t² / a₂²)`. -/
abbrev g3Lie (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : Type :=
  MetricFinLie g3Data (Matrix.diagonal ![t, t, t, a₁ ^ 2 * t / a₂ ^ 2, 4 * t ^ 2 / a₂ ^ 2])
    (diag5_posDef ht ht ht (div_pos (mul_pos (pow_pos ha₁ 2) ht) (pow_pos ha₂ 2))
      (div_pos (mul_pos (by norm_num) (pow_pos ht 2)) (pow_pos ha₂ 2)))
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `g3Lie t a₁ a₂`. -/
def g3Basis (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Module.Basis (Fin 5) ℝ (g3Lie t a₁ a₂ ht ha₁ ha₂) := MetricFinLie.basis
theorem g3Basis_def (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    g3Basis t a₁ a₂ ht ha₁ ha₂ = MetricFinLie.basis := by unfold g3Basis; rfl

private def g3Targets {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Fin 5 → Table1Row1 t a₁ a₂ ht ha₁ ha₂ :=
  ![CentralExtLieAlgebra.incl (re2Basis t ht 0), CentralExtLieAlgebra.incl (re2Basis t ht 2),
    CentralExtLieAlgebra.incl (re2Basis t ht 3),
    (a₁ / a₂) • CentralExtLieAlgebra.incl (re2Basis t ht 1),
    -(2 * t / a₂) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `g3Lie t a₁ a₂ ≃ₗᵢ[ℝ] Table1Row1 t a₁ a₂`. -/
def g3ToTable1Row1Equiv {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    g3Lie t a₁ a₂ ht ha₁ ha₂ ≃ₗᵢ[ℝ] Table1Row1 t a₁ a₂ ht ha₁ ha₂ :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (g3Targets ht ha₁ ha₂) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [g3Targets, re2Basis_def, CentralExtLieAlgebra.inner_eq,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, real_inner_smul_left, real_inner_smul_right,
        inner_zero_left, inner_zero_right, MetricFinLie.inner_basis, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem g3ToTable1Row1Equiv_isIsometricLieEquiv {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) : IsIsometricLieEquiv (g3ToTable1Row1Equiv ht ha₁ ha₂) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (re2End_props ht ha₁ ha₂).1 (re2End_props ht ha₁ ha₂).2.1 ha₁.ne' ha₂.ne'
    (re2End_apply t ht a₁ a₂) (by simp [GramLieAlgebra.finrank]) (g3Targets ht ha₁ ha₂) _
    ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, a₁ / a₂, 0, 0], ![0, 0, 0, 0]]
    ![0, 0, 0, 0, -(2 * t / a₂)]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [g3Targets, re2Basis_def])
    (fun m ↦ by fin_cases m <;> simp [g3Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [g3Data, re2Data_br, Fin.sum_univ_five]))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [g3Data, Fin.sum_univ_five]
      field_simp [ha₁.ne', ha₂.ne'])

/-- Canonical strict CKY endomorphism on `g3Lie t a₁ a₂`. -/
def g3CKYEnd {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    g3Lie t a₁ a₂ ht ha₁ ha₂ →ₗ[ℝ] g3Lie t a₁ a₂ ht ha₁ ha₂ :=
  (g3ToTable1Row1Equiv ht ha₁ ha₂).symm.toLinearEquiv.conj (table1Row1End ht ha₁ ha₂)

theorem g3CKYEnd_isCKYWith {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCKYWith (g3CKYEnd ht ha₁ ha₂) (-(a₂ / (2 * t)) • g3Basis t a₁ a₂ ht ha₁ ha₂ 4) := by
  rw [g3Basis_def]; refine isCKYWith_of_conj_basis4
    (g3ToTable1Row1Equiv_isIsometricLieEquiv ht ha₁ ha₂) (table1Row1End_isCKYWith ht ha₁ ha₂) ?_
  rw [map_smul, g3ToTable1Row1Equiv, mkIsometryOfGram_basis]
  simp only [g3Targets, Matrix.cons_val, smul_smul, neg_mul, mul_neg, neg_neg]
  field_simp [ht.ne', ha₂.ne']; simp

theorem g3CKYEnd_twoForm {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let B := g3Basis t a₁ a₂ ht ha₁ ha₂
    twoFormOfEnd (g3CKYEnd ht ha₁ ha₂) (g3CKYEnd_isCKYWith ht ha₁ ha₂).1 =
      (a₁ ^ 2 * t / a₂) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 3) +
        (a₂ * t) • wedgeOneForms (basisOneForm B 1) (basisOneForm B 2) := by
  intro B
  refine twoForm_table2_centralExt_eq (g3ToTable1Row1Equiv ht ha₁ ha₂)
    (g3CKYEnd_isCKYWith ht ha₁ ha₂).1 (g3Basis_def t a₁ a₂ ht ha₁ ha₂)
    (table1Row1End_def ht ha₁ ha₂) (re2End_apply t ht a₁ a₂) 0 3 1 2 (by decide) (by decide) _ _
    ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, a₁ / a₂, 0, 0], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [g3ToTable1Row1Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [g3Targets, re2Basis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
      all_goals ring

end Table2G3

/-! ### 3. Table 2 Row 2: $(\mathfrak{g}_2, \langle\cdot,\cdot\rangle_{t,a_1,a_2})$ -/

section Table2G2

/-- Coordinate Lie bracket data for `g₂` in Table 2. -/
def g2Data : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![0, u 0 * v 1 - u 1 * v 0, 0, 0,
    -(u 0 * v 1 - u 1 * v 0) - (u 2 * v 3 - u 3 * v 2)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Table 2, Row 2**: `(g₂, ⟨·,·⟩_{t,a₁,a₂})` with metric
`diag(t, t, a₁² t, t / a₂², 4 t² / a₂²)`. -/
abbrev g2Lie (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : Type :=
  MetricFinLie g2Data (Matrix.diagonal ![t, t, a₁ ^ 2 * t, t / a₂ ^ 2, 4 * t ^ 2 / a₂ ^ 2])
    (diag5_posDef ht ht (mul_pos (pow_pos ha₁ 2) ht) (div_pos ht (pow_pos ha₂ 2))
      (div_pos (mul_pos (by norm_num) (pow_pos ht 2)) (pow_pos ha₂ 2)))
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `g2Lie t a₁ a₂`. -/
def g2Basis (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Module.Basis (Fin 5) ℝ (g2Lie t a₁ a₂ ht ha₁ ha₂) := MetricFinLie.basis
theorem g2Basis_def (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    g2Basis t a₁ a₂ ht ha₁ ha₂ = MetricFinLie.basis := by unfold g2Basis; rfl

private def g2Targets {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Fin 5 → Table1Row2 t a₁ a₂ ht ha₁ ha₂ :=
  ![CentralExtLieAlgebra.incl (r2AffBasis t ht 2), CentralExtLieAlgebra.incl (r2AffBasis t ht 3),
    a₁ • CentralExtLieAlgebra.incl (r2AffBasis t ht 0),
    a₂⁻¹ • CentralExtLieAlgebra.incl (r2AffBasis t ht 1),
    -(2 * t / a₂) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `g2Lie t a₁ a₂ ≃ₗᵢ[ℝ] Table1Row2 t a₁ a₂`. -/
def g2ToTable1Row2Equiv {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    g2Lie t a₁ a₂ ht ha₁ ha₂ ≃ₗᵢ[ℝ] Table1Row2 t a₁ a₂ ht ha₁ ha₂ :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (g2Targets ht ha₁ ha₂) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [g2Targets, r2AffBasis_def, CentralExtLieAlgebra.inner_eq,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, real_inner_smul_left, real_inner_smul_right,
        inner_zero_left, inner_zero_right, MetricFinLie.inner_basis, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem g2ToTable1Row2Equiv_isIsometricLieEquiv {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) : IsIsometricLieEquiv (g2ToTable1Row2Equiv ht ha₁ ha₂) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (r2AffEnd_props ht ha₁ ha₂).1 (r2AffEnd_props ht ha₁ ha₂).2.1 ha₁.ne' ha₂.ne'
    (r2AffEnd_apply t ht a₁ a₂) (by simp [GramLieAlgebra.finrank]) (g2Targets ht ha₁ ha₂) _
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![a₁, 0, 0, 0], ![0, a₂⁻¹, 0, 0], ![0, 0, 0, 0]]
    ![0, 0, 0, 0, -(2 * t / a₂)]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [g2Targets, r2AffBasis_def])
    (fun m ↦ by fin_cases m <;> simp [g2Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [g2Data, r2AffData_br, Fin.sum_univ_five]))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [g2Data, Fin.sum_univ_five]
      field_simp [ha₁.ne', ha₂.ne'])

/-- Canonical strict CKY endomorphism on `g2Lie t a₁ a₂`. -/
def g2CKYEnd {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    g2Lie t a₁ a₂ ht ha₁ ha₂ →ₗ[ℝ] g2Lie t a₁ a₂ ht ha₁ ha₂ :=
  (g2ToTable1Row2Equiv ht ha₁ ha₂).symm.toLinearEquiv.conj (table1Row2End ht ha₁ ha₂)

theorem g2CKYEnd_isCKYWith {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCKYWith (g2CKYEnd ht ha₁ ha₂) (-(a₂ / (2 * t)) • g2Basis t a₁ a₂ ht ha₁ ha₂ 4) := by
  rw [g2Basis_def]; refine isCKYWith_of_conj_basis4
    (g2ToTable1Row2Equiv_isIsometricLieEquiv ht ha₁ ha₂) (table1Row2End_isCKYWith ht ha₁ ha₂) ?_
  rw [map_smul, g2ToTable1Row2Equiv, mkIsometryOfGram_basis]
  simp only [g2Targets, Matrix.cons_val, smul_smul, neg_mul, mul_neg, neg_neg]
  field_simp [ht.ne', ha₂.ne']; simp

theorem g2CKYEnd_twoForm {t a₁ a₂ : ℝ} (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let B := g2Basis t a₁ a₂ ht ha₁ ha₂
    twoFormOfEnd (g2CKYEnd ht ha₁ ha₂) (g2CKYEnd_isCKYWith ht ha₁ ha₂).1 =
      (t * a₂) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (t * a₁ ^ 2 / a₂) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  intro B
  refine twoForm_table2_centralExt_eq (g2ToTable1Row2Equiv ht ha₁ ha₂)
    (g2CKYEnd_isCKYWith ht ha₁ ha₂).1 (g2Basis_def t a₁ a₂ ht ha₁ ha₂)
    (table1Row2End_def ht ha₁ ha₂) (r2AffEnd_apply t ht a₁ a₂) 0 1 2 3 (by decide) (by decide) _ _
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![a₁, 0, 0, 0], ![0, a₂⁻¹, 0, 0], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [g2ToTable1Row2Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [g2Targets, r2AffBasis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
      ring

end Table2G2

/-! ### 4. Table 2 Row 3: $(\mathfrak{g}_8^{1/\lambda}, \langle\cdot,\cdot\rangle_{t,a_1,a_2})$ -/

section Table2G8

/-- Coordinate Lie bracket data for `g₈^{1/λ}` in Table 2. -/
def g8Data (lam : ℝ) : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![-(u 0 * v 3 - u 3 * v 0), -lam⁻¹ * (u 2 * v 3 - u 3 * v 2),
    lam⁻¹ * (u 1 * v 3 - u 3 * v 1), 0, -(u 0 * v 3 - u 3 * v 0) - (u 1 * v 2 - u 2 * v 1)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Table 2, Row 3**: `(g₈^{1/λ}, ⟨·,·⟩_{t,a₁,a₂})` with metric
`diag((a₁ λ / a₂)² t, t, t, t / λ², 4 t² / a₂²)`. -/
abbrev g8Lie (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) : Type :=
  MetricFinLie (g8Data lam)
    (Matrix.diagonal ![(a₁ * lam / a₂) ^ 2 * t, t, t, t / lam ^ 2, 4 * t ^ 2 / a₂ ^ 2])
    (diag5_posDef (mul_pos (sq_pos_of_ne_zero (div_ne_zero (mul_pos ha₁ hlam).ne' ha₂)) ht)
      ht ht (div_pos ht (pow_pos hlam 2))
      (div_pos (mul_pos (by norm_num) (pow_pos ht 2)) (sq_pos_of_ne_zero ha₂)))
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `g8Lie lam t a₁ a₂`. -/
def g8Basis (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) :
    Module.Basis (Fin 5) ℝ (g8Lie lam t a₁ a₂ hlam ht ha₁ ha₂) := MetricFinLie.basis
theorem g8Basis_def (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) : g8Basis lam t a₁ a₂ hlam ht ha₁ ha₂ = MetricFinLie.basis := by
  unfold g8Basis; rfl

private def g8Targets {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) : Fin 5 → Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂ :=
  ![(a₁ * lam / a₂) • CentralExtLieAlgebra.incl (r4LamBasis lam t ht 1),
    CentralExtLieAlgebra.incl (r4LamBasis lam t ht 3),
    CentralExtLieAlgebra.incl (r4LamBasis lam t ht 2),
    lam⁻¹ • CentralExtLieAlgebra.incl (r4LamBasis lam t ht 0),
    (2 * t / a₂) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `g8Lie lam t a₁ a₂ ≃ₗᵢ[ℝ] Table1Row3 lam t a₁ a₂`. -/
def g8ToTable1Row3Equiv {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    g8Lie lam t a₁ a₂ hlam ht ha₁ ha₂ ≃ₗᵢ[ℝ] Table1Row3 lam t a₁ a₂ hlam ht ha₁ ha₂ :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (g8Targets hlam ht ha₁ ha₂) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [g8Targets, r4LamBasis_def, CentralExtLieAlgebra.inner_eq,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, real_inner_smul_left, real_inner_smul_right,
        inner_zero_left, inner_zero_right, MetricFinLie.inner_basis, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem g8ToTable1Row3Equiv_isIsometricLieEquiv {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) : IsIsometricLieEquiv (g8ToTable1Row3Equiv hlam ht ha₁ ha₂) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (r4LamEnd_props hlam ht ha₁ ha₂).1 (r4LamEnd_props hlam ht ha₁ ha₂).2.1 ha₁.ne' ha₂
    (r4LamEnd_apply lam t ht a₁ a₂) (by simp [GramLieAlgebra.finrank])
    (g8Targets hlam ht ha₁ ha₂) _
    ![![0, a₁ * lam / a₂, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![lam⁻¹, 0, 0, 0], ![0, 0, 0, 0]]
    ![0, 0, 0, 0, 2 * t / a₂]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [g8Targets, r4LamBasis_def])
    (fun m ↦ by fin_cases m <;> simp [g8Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [g8Data, r4LamData_br, Fin.sum_univ_five])
      field_simp [hlam.ne'])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [g8Data, Fin.sum_univ_five]
      field_simp [hlam.ne', ha₁.ne', ha₂])

/-- Canonical strict CKY endomorphism on `g8Lie lam t a₁ a₂`. -/
def g8CKYEnd {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) :
    g8Lie lam t a₁ a₂ hlam ht ha₁ ha₂ →ₗ[ℝ] g8Lie lam t a₁ a₂ hlam ht ha₁ ha₂ :=
  (g8ToTable1Row3Equiv hlam ht ha₁ ha₂).symm.toLinearEquiv.conj (table1Row3End hlam ht ha₁ ha₂)

theorem g8CKYEnd_isCKYWith {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    IsCKYWith (g8CKYEnd hlam ht ha₁ ha₂)
      ((a₂ / (2 * t)) • g8Basis lam t a₁ a₂ hlam ht ha₁ ha₂ 4) := by
  rw [g8Basis_def]; refine isCKYWith_of_conj_basis4
    (g8ToTable1Row3Equiv_isIsometricLieEquiv hlam ht ha₁ ha₂)
    (table1Row3End_isCKYWith hlam ht ha₁ ha₂) ?_
  rw [map_smul, g8ToTable1Row3Equiv, mkIsometryOfGram_basis]
  simp only [g8Targets, Matrix.cons_val, smul_smul]
  field_simp [ht.ne', ha₂]; simp

theorem g8CKYEnd_twoForm {lam t a₁ a₂ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : a₂ ≠ 0) :
    let B := g8Basis lam t a₁ a₂ hlam ht ha₁ ha₂
    twoFormOfEnd (g8CKYEnd hlam ht ha₁ ha₂) (g8CKYEnd_isCKYWith hlam ht ha₁ ha₂).1 =
      -(a₁ ^ 2 * t / a₂) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 3) -
        (a₂ * t) • wedgeOneForms (basisOneForm B 1) (basisOneForm B 2) := by
  intro B
  rw [sub_eq_add_neg, ← neg_smul]
  refine twoForm_table2_centralExt_eq (g8ToTable1Row3Equiv hlam ht ha₁ ha₂)
    (g8CKYEnd_isCKYWith hlam ht ha₁ ha₂).1 (g8Basis_def lam t a₁ a₂ hlam ht ha₁ ha₂)
    (table1Row3End_def hlam ht ha₁ ha₂) (r4LamEnd_apply lam t ht a₁ a₂)
    0 3 1 2 (by decide) (by decide) _ _
    ![![0, a₁ * lam / a₂, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![lam⁻¹, 0, 0, 0], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [g8ToTable1Row3Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [g8Targets, r4LamBasis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [mul_comm]
      field_simp [hlam.ne']

end Table2G8

/-! ### 5. Table 2 Row 4: $(\mathfrak{g}_4, \langle\cdot,\cdot\rangle_{s,t,a_1,a_2})$ -/

section Table2G4

/-- Coordinate Lie bracket data for `g₄` in Table 2. -/
def g4Data : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![0, u 0 * v 1 - u 1 * v 0, 0, u 2 * v 3 - u 3 * v 2,
    -(u 0 * v 1 - u 1 * v 0) - (u 2 * v 3 - u 3 * v 2)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Table 2, Row 4**: `(g₄, ⟨·,·⟩_{s,t,a₁,a₂})` with metric
`diag(t, t a₁², t s, t a₂² / s, 4 t²)`. -/
abbrev g4Lie (s t a₁ a₂ : ℝ) (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : Type :=
  MetricFinLie g4Data (Matrix.diagonal ![t, t * a₁ ^ 2, t * s, t * a₂ ^ 2 / s, 4 * t ^ 2])
    (diag5_posDef ht (mul_pos ht (pow_pos ha₁ 2)) (mul_pos ht hs)
      (div_pos (mul_pos ht (pow_pos ha₂ 2)) hs) (mul_pos (by norm_num) (pow_pos ht 2)))
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `g4Lie s t a₁ a₂`. -/
def g4Basis (s t a₁ a₂ : ℝ) (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Module.Basis (Fin 5) ℝ (g4Lie s t a₁ a₂ hs ht ha₁ ha₂) := MetricFinLie.basis
theorem g4Basis_def (s t a₁ a₂ : ℝ) (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    g4Basis s t a₁ a₂ hs ht ha₁ ha₂ = MetricFinLie.basis := by unfold g4Basis; rfl

private def g4Targets {s t a₁ a₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hs1 : s ≤ 1) (htie : s = 1 → a₂ ≤ a₁) :
    Fin 5 → Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie :=
  ![CentralExtLieAlgebra.incl (affAffBasis t s ht hs 0),
    a₁ • CentralExtLieAlgebra.incl (affAffBasis t s ht hs 1),
    CentralExtLieAlgebra.incl (affAffBasis t s ht hs 2),
    (a₂ / s) • CentralExtLieAlgebra.incl (affAffBasis t s ht hs 3),
    -(2 * t) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `g4Lie s t a₁ a₂ ≃ₗᵢ[ℝ] Table1Row4 t s a₁ a₂`. -/
def g4ToTable1Row4Equiv {s t a₁ a₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hs1 : s ≤ 1) (htie : s = 1 → a₂ ≤ a₁) :
    g4Lie s t a₁ a₂ hs ht ha₁ ha₂ ≃ₗᵢ[ℝ] Table1Row4 t s a₁ a₂ ht hs hs1 ha₁ ha₂ htie :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (g4Targets hs ht ha₁ ha₂ hs1 htie)
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [g4Targets, affAffBasis_def, CentralExtLieAlgebra.inner_eq,
          CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
          CentralExtLieAlgebra.xi_snd, real_inner_smul_left, real_inner_smul_right,
          inner_zero_left, inner_zero_right, MetricFinLie.inner_basis, Matrix.diagonal_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp [hs.ne'] <;> ring

theorem g4ToTable1Row4Equiv_isIsometricLieEquiv {s t a₁ a₂ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hs1 : s ≤ 1) (htie : s = 1 → a₂ ≤ a₁) :
    IsIsometricLieEquiv (g4ToTable1Row4Equiv hs ht ha₁ ha₂ hs1 htie) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).1
    (affAffEnd_props ht hs hs1 ha₁ ha₂ htie).2.1 ha₁.ne' ha₂.ne'
    (affAffEnd_apply t s ht hs a₁ a₂) (by simp [GramLieAlgebra.finrank])
    (g4Targets hs ht ha₁ ha₂ hs1 htie) _
    ![![1, 0, 0, 0], ![0, a₁, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, a₂ / s], ![0, 0, 0, 0]]
    ![0, 0, 0, 0, -(2 * t)]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [g4Targets, affAffBasis_def])
    (fun m ↦ by fin_cases m <;> simp [g4Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [g4Data, affAffData_br, Fin.sum_univ_five]))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [g4Data, Fin.sum_univ_five]
      all_goals field_simp [hs.ne', ha₁.ne', ha₂.ne'])

/-- Canonical strict CKY endomorphism on `g4Lie s t a₁ a₂`. -/
def g4CKYEnd {s t a₁ a₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hs1 : s ≤ 1) (htie : s = 1 → a₂ ≤ a₁) :
    g4Lie s t a₁ a₂ hs ht ha₁ ha₂ →ₗ[ℝ] g4Lie s t a₁ a₂ hs ht ha₁ ha₂ :=
  (g4ToTable1Row4Equiv hs ht ha₁ ha₂ hs1 htie).symm.toLinearEquiv.conj
    (table1Row4End ht hs hs1 ha₁ ha₂ htie)

theorem g4CKYEnd_isCKYWith {s t a₁ a₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hs1 : s ≤ 1) (htie : s = 1 → a₂ ≤ a₁) :
    IsCKYWith (g4CKYEnd hs ht ha₁ ha₂ hs1 htie)
      (-(1 / (2 * t)) • g4Basis s t a₁ a₂ hs ht ha₁ ha₂ 4) := by
  rw [g4Basis_def]; refine isCKYWith_of_conj_basis4
    (g4ToTable1Row4Equiv_isIsometricLieEquiv hs ht ha₁ ha₂ hs1 htie)
    (table1Row4End_isCKYWith ht hs hs1 ha₁ ha₂ htie) ?_
  rw [map_smul, g4ToTable1Row4Equiv, mkIsometryOfGram_basis]
  simp only [g4Targets, Matrix.cons_val, smul_smul, neg_mul, mul_neg, neg_neg]
  field_simp [ht.ne']; simp

theorem g4CKYEnd_twoForm {s t a₁ a₂ : ℝ} (hs : 0 < s) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hs1 : s ≤ 1) (htie : s = 1 → a₂ ≤ a₁) :
    let B := g4Basis s t a₁ a₂ hs ht ha₁ ha₂
    twoFormOfEnd (g4CKYEnd hs ht ha₁ ha₂ hs1 htie)
        (g4CKYEnd_isCKYWith hs ht ha₁ ha₂ hs1 htie).1 =
      (t * a₁ ^ 2) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        (t * a₂ ^ 2) • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  intro B
  refine twoForm_table2_centralExt_eq (g4ToTable1Row4Equiv hs ht ha₁ ha₂ hs1 htie)
    (g4CKYEnd_isCKYWith hs ht ha₁ ha₂ hs1 htie).1 (g4Basis_def s t a₁ a₂ hs ht ha₁ ha₂)
    (table1Row4End_def ht hs hs1 ha₁ ha₂ htie) (affAffEnd_apply t s ht hs a₁ a₂)
    0 1 2 3 (by decide) (by decide) _ _
    ![![1, 0, 0, 0], ![0, a₁, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, a₂ / s], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [g4ToTable1Row4Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [g4Targets, affAffBasis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide) | simp [show t * a₁ * a₁ = t * a₁ ^ 2 by ring]
      field_simp [hs.ne']

end Table2G4

/-! ### 6. Table 2 Row 5: $(\mathfrak{g}_5, \langle\cdot,\cdot\rangle_{t,c})$ -/

section Table2G5

/-- Coordinate Lie bracket data for `g₅` in Table 2. -/
def g5Data : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![-(1 / 2 : ℝ) * (u 0 * v 3 - u 3 * v 0), -(1 / 2 : ℝ) * (u 1 * v 3 - u 3 * v 1),
    (u 0 * v 1 - u 1 * v 0) - (u 2 * v 3 - u 3 * v 2), 0,
    -(u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Table 2, Row 5**: `(g₅, ⟨·,·⟩_{t,c})` with metric `diag(t, t, t, t, 4 t² / c²)`. -/
abbrev g5Lie (t c : ℝ) (ht : 0 < t) (hc : 0 < c) : Type :=
  MetricFinLie g5Data (Matrix.diagonal ![t, t, t, t, 4 * t ^ 2 / c ^ 2])
    (diag5_posDef ht ht ht ht (div_pos (mul_pos (by norm_num) (pow_pos ht 2)) (pow_pos hc 2)))
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `g5Lie t c`. -/
def g5Basis (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    Module.Basis (Fin 5) ℝ (g5Lie t c ht hc) := MetricFinLie.basis
theorem g5Basis_def (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    g5Basis t c ht hc = MetricFinLie.basis := by unfold g5Basis; rfl

private def g5Targets {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : Fin 5 → Table1Row5 t c ht hc :=
  ![CentralExtLieAlgebra.incl (d4HalfBasis t ht 2),
    CentralExtLieAlgebra.incl (d4HalfBasis t ht 3),
    CentralExtLieAlgebra.incl (d4HalfBasis t ht 1),
    CentralExtLieAlgebra.incl (d4HalfBasis t ht 0),
    -(2 * t / c) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `g5Lie t c ≃ₗᵢ[ℝ] Table1Row5 t c`. -/
def g5ToTable1Row5Equiv {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    g5Lie t c ht hc ≃ₗᵢ[ℝ] Table1Row5 t c ht hc :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (g5Targets ht hc) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [g5Targets, d4HalfBasis_def, CentralExtLieAlgebra.inner_eq,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, real_inner_smul_left, real_inner_smul_right,
        inner_zero_left, inner_zero_right, MetricFinLie.inner_basis, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem g5ToTable1Row5Equiv_isIsometricLieEquiv {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsIsometricLieEquiv (g5ToTable1Row5Equiv ht hc) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (d4HalfEnd_props ht hc).1 (d4HalfEnd_props ht hc).2.1 hc.ne' hc.ne'
    (d4HalfEnd_apply t ht c) (by simp [GramLieAlgebra.finrank]) (g5Targets ht hc) _
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]
    ![0, 0, 0, 0, -(2 * t / c)]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [g5Targets, d4HalfBasis_def])
    (fun m ↦ by fin_cases m <;> simp [g5Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [g5Data, d4HalfData_br, Fin.sum_univ_five]))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [g5Data, Fin.sum_univ_five])

/-- Canonical strict CKY endomorphism on `g5Lie t c`. -/
def g5CKYEnd {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : g5Lie t c ht hc →ₗ[ℝ] g5Lie t c ht hc :=
  (g5ToTable1Row5Equiv ht hc).symm.toLinearEquiv.conj (table1Row5End ht hc)

theorem g5CKYEnd_isCKYWith {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsCKYWith (g5CKYEnd ht hc) (-(c / (2 * t)) • g5Basis t c ht hc 4) := by
  rw [g5Basis_def]; refine isCKYWith_of_conj_basis4
    (g5ToTable1Row5Equiv_isIsometricLieEquiv ht hc) (table1Row5End_isCKYWith ht hc) ?_
  rw [map_smul, g5ToTable1Row5Equiv, mkIsometryOfGram_basis]
  simp only [g5Targets, Matrix.cons_val, smul_smul, neg_mul, mul_neg, neg_neg]
  field_simp [ht.ne', hc.ne']; simp

theorem g5CKYEnd_twoForm {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    let B := g5Basis t c ht hc
    twoFormOfEnd (g5CKYEnd ht hc) (g5CKYEnd_isCKYWith ht hc).1 =
      (t * c) • (wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) -
        wedgeOneForms (basisOneForm B 2) (basisOneForm B 3)) := by
  intro B
  rw [smul_sub, sub_eq_add_neg, ← neg_smul]
  refine twoForm_table2_centralExt_eq (g5ToTable1Row5Equiv ht hc) (g5CKYEnd_isCKYWith ht hc).1
    (g5Basis_def t c ht hc) (table1Row5End_def ht hc) (d4HalfEnd_apply t ht c)
    0 1 2 3 (by decide) (by decide) _ _
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [g5ToTable1Row5Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [g5Targets, d4HalfBasis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

end Table2G5

/-! ### 7. Table 2 Row 6: $(\mathfrak{g}_6, \langle\cdot,\cdot\rangle_{t,c})$ -/

section Table2G6

/-- Coordinate Lie bracket data for `g₆` in Table 2. -/
def g6Data : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![-2 * (u 0 * v 3 - u 3 * v 0), u 1 * v 3 - u 3 * v 1,
    (u 0 * v 1 - u 1 * v 0) - (u 2 * v 3 - u 3 * v 2), 0, -(u 1 * v 2 - u 2 * v 1)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Non-diagonal Gram matrix of `(g₆, ⟨·,·⟩_{t,c})` in Table 2. -/
def g6Gram (t c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![t + 4 * t ^ 2 / c ^ 2, 0, 0, 0, 4 * t ^ 2 / c ^ 2],
    ![0, t, 0, 0, 0],
    ![0, 0, t, 0, 0],
    ![0, 0, 0, 4 * t, 0],
    ![4 * t ^ 2 / c ^ 2, 0, 0, 0, 4 * t ^ 2 / c ^ 2]]

/-- Positive definiteness of `g6Gram t c` for `t, c > 0`, via the sum-of-squares decomposition
`t x₀² + t x₁² + t x₂² + 4 t x₃² + (4 t² / c²)(x₀ + x₄)²`. -/
theorem g6Gram_posDef {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : (g6Gram t c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [g6Gram]) fun x hx ↦ ?_
  by_contra hle; push Not at hle
  let q := 4 * t ^ 2 / c ^ 2
  have hq : 0 < q := div_pos (mul_pos (by norm_num) (pow_pos ht 2)) (pow_pos hc 2)
  have hquad : star x ⬝ᵥ (g6Gram t c *ᵥ x) =
      t * x 0 ^ 2 + t * x 1 ^ 2 + t * x 2 ^ 2 + 4 * t * x 3 ^ 2 + q * (x 0 + x 4) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, g6Gram,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, q]; ring
  rw [hquad] at hle
  have h0t : 0 ≤ t * x 0 ^ 2 := by positivity
  have h1t : 0 ≤ t * x 1 ^ 2 := by positivity
  have h2t : 0 ≤ t * x 2 ^ 2 := by positivity
  have h3t : 0 ≤ 4 * t * x 3 ^ 2 := by positivity
  have h4t : 0 ≤ q * (x 0 + x 4) ^ 2 := by positivity
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ht.ne')
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ht.ne')
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ht.ne')
  have hx3 : x 3 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith)).resolve_left (mul_pos (by norm_num : (0 : ℝ) < 4) ht).ne')
  have hx4 : x 4 = 0 := by
    have h04 : x 0 + x 4 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hq.ne')
    linarith
  exact hx (by ext k; fin_cases k <;> assumption)

/-- **Table 2, Row 6**: `(g₆, ⟨·,·⟩_{t,c})` with non-diagonal Gram matrix `g6Gram t c`. -/
abbrev g6Lie (t c : ℝ) (ht : 0 < t) (hc : 0 < c) : Type :=
  MetricFinLie g6Data (g6Gram t c) (g6Gram_posDef ht hc)
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `g6Lie t c`. -/
def g6Basis (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    Module.Basis (Fin 5) ℝ (g6Lie t c ht hc) := MetricFinLie.basis
theorem g6Basis_def (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    g6Basis t c ht hc = MetricFinLie.basis := by unfold g6Basis; rfl

private def g6Targets {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : Fin 5 → Table1Row6 t c ht hc :=
  ![CentralExtLieAlgebra.incl (d4TwoBasis t ht 0) - (2 * t / c) • CentralExtLieAlgebra.xi,
    CentralExtLieAlgebra.incl (d4TwoBasis t ht 2),
    CentralExtLieAlgebra.incl (d4TwoBasis t ht 3),
    (2 : ℝ) • CentralExtLieAlgebra.incl (d4TwoBasis t ht 1),
    -(2 * t / c) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `g6Lie t c ≃ₗᵢ[ℝ] Table1Row6 t c`. -/
def g6ToTable1Row6Equiv {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    g6Lie t c ht hc ≃ₗᵢ[ℝ] Table1Row6 t c ht hc :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (g6Targets ht hc) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [g6Targets, g6Gram, d4TwoBasis_def, CentralExtLieAlgebra.inner_eq,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, inner_zero_left, inner_zero_right, MetricFinLie.inner_basis,
        Matrix.diagonal_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> ring

theorem g6ToTable1Row6Equiv_isIsometricLieEquiv {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsIsometricLieEquiv (g6ToTable1Row6Equiv ht hc) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (d4TwoEnd_props ht hc).1 (d4TwoEnd_props ht hc).2.1 hc.ne' hc.ne'
    (d4TwoEnd_apply t ht c) (by simp [GramLieAlgebra.finrank]) (g6Targets ht hc) _
    ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 2, 0, 0], ![0, 0, 0, 0]]
    ![-(2 * t / c), 0, 0, 0, -(2 * t / c)]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [g6Targets, d4TwoBasis_def])
    (fun m ↦ by fin_cases m <;> simp [g6Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [g6Data, d4TwoData_br, Fin.sum_univ_five]))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [g6Data, Fin.sum_univ_five]
      field_simp [hc.ne'])

/-- Canonical strict CKY endomorphism on `g6Lie t c`. -/
def g6CKYEnd {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : g6Lie t c ht hc →ₗ[ℝ] g6Lie t c ht hc :=
  (g6ToTable1Row6Equiv ht hc).symm.toLinearEquiv.conj (table1Row6End ht hc)

theorem g6CKYEnd_isCKYWith {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IsCKYWith (g6CKYEnd ht hc) (-(c / (2 * t)) • g6Basis t c ht hc 4) := by
  rw [g6Basis_def]; refine isCKYWith_of_conj_basis4
    (g6ToTable1Row6Equiv_isIsometricLieEquiv ht hc) (table1Row6End_isCKYWith ht hc) ?_
  rw [map_smul, g6ToTable1Row6Equiv, mkIsometryOfGram_basis]
  simp only [g6Targets, Matrix.cons_val, smul_smul, neg_mul, mul_neg, neg_neg]
  field_simp [ht.ne', hc.ne']; simp

theorem g6CKYEnd_twoForm {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    let B := g6Basis t c ht hc
    twoFormOfEnd (g6CKYEnd ht hc) (g6CKYEnd_isCKYWith ht hc).1 =
      (t * c) • ((2 : ℝ) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 3) +
        wedgeOneForms (basisOneForm B 1) (basisOneForm B 2)) := by
  intro B
  rw [smul_add, smul_smul]
  refine twoForm_table2_centralExt_eq (g6ToTable1Row6Equiv ht hc) (g6CKYEnd_isCKYWith ht hc).1
    (g6Basis_def t c ht hc) (table1Row6End_def ht hc) (d4TwoEnd_apply t ht c)
    0 3 1 2 (by decide) (by decide) _ _
    ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 2, 0, 0], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [g6ToTable1Row6Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [g6Targets, d4TwoBasis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

end Table2G6

/-! ### 8. Table 2 Row 7: $(\mathfrak{g}_7^{\delta}, \langle\cdot,\cdot\rangle_{t,c})$ -/

section Table2G7

/-- Coordinate Lie bracket data for `g₇^δ` in Table 2. -/
def g7Data (delta : ℝ) : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![-(delta / 2) * (u 0 * v 3 - u 3 * v 0) - (u 1 * v 3 - u 3 * v 1),
    (u 0 * v 3 - u 3 * v 0) - (delta / 2) * (u 1 * v 3 - u 3 * v 1),
    (u 0 * v 1 - u 1 * v 0) - delta * (u 2 * v 3 - u 3 * v 2), 0,
    -(u 0 * v 1 - u 1 * v 0) + delta * (u 2 * v 3 - u 3 * v 2)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Table 2, Row 7**: `(g₇^δ, ⟨·,·⟩_{t,c})` with metric
`diag(t, t, t, δ² t, 4 t² / c²)`. -/
abbrev g7Lie (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) : Type :=
  MetricFinLie (g7Data delta) (Matrix.diagonal ![t, t, t, delta ^ 2 * t, 4 * t ^ 2 / c ^ 2])
    (diag5_posDef ht ht ht (mul_pos (pow_pos hdelta 2) ht)
      (div_pos (mul_pos (by norm_num) (pow_pos ht 2)) (sq_pos_of_ne_zero hc)))
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `g7Lie delta t c`. -/
def g7Basis (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    Module.Basis (Fin 5) ℝ (g7Lie delta t c hdelta ht hc) := MetricFinLie.basis
theorem g7Basis_def (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    g7Basis delta t c hdelta ht hc = MetricFinLie.basis := by unfold g7Basis; rfl

private def g7Targets {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    Fin 5 → Table1Row7 delta t c hdelta ht hc :=
  ![CentralExtLieAlgebra.incl (d4PrimeBasis delta t hdelta ht 2),
    CentralExtLieAlgebra.incl (d4PrimeBasis delta t hdelta ht 3),
    CentralExtLieAlgebra.incl (d4PrimeBasis delta t hdelta ht 1),
    delta • CentralExtLieAlgebra.incl (d4PrimeBasis delta t hdelta ht 0),
    -(2 * t / c) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `g7Lie delta t c ≃ₗᵢ[ℝ] Table1Row7 delta t c`. -/
def g7ToTable1Row7Equiv {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    g7Lie delta t c hdelta ht hc ≃ₗᵢ[ℝ] Table1Row7 delta t c hdelta ht hc :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (g7Targets hdelta ht hc) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [g7Targets, d4PrimeBasis_def, CentralExtLieAlgebra.inner_eq,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, real_inner_smul_left, real_inner_smul_right,
        inner_zero_left, inner_zero_right, MetricFinLie.inner_basis, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem g7ToTable1Row7Equiv_isIsometricLieEquiv {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t)
    (hc : c ≠ 0) : IsIsometricLieEquiv (g7ToTable1Row7Equiv hdelta ht hc) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (d4PrimeEnd_props hdelta ht hc).1 (d4PrimeEnd_props hdelta ht hc).2.1 hc hc
    (d4PrimeEnd_apply delta t hdelta ht c) (by simp [GramLieAlgebra.finrank])
    (g7Targets hdelta ht hc) _
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![delta, 0, 0, 0], ![0, 0, 0, 0]]
    ![0, 0, 0, 0, -(2 * t / c)]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [g7Targets, d4PrimeBasis_def])
    (fun m ↦ by fin_cases m <;> simp [g7Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [g7Data, d4PrimeData_br, Fin.sum_univ_five])
      all_goals field_simp [hdelta.ne'])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [g7Data, Fin.sum_univ_five]
      ring)

/-- Canonical strict CKY endomorphism on `g7Lie delta t c`. -/
def g7CKYEnd {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    g7Lie delta t c hdelta ht hc →ₗ[ℝ] g7Lie delta t c hdelta ht hc :=
  (g7ToTable1Row7Equiv hdelta ht hc).symm.toLinearEquiv.conj (table1Row7End hdelta ht hc)

theorem g7CKYEnd_isCKYWith {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    IsCKYWith (g7CKYEnd hdelta ht hc)
      (-(c / (2 * t)) • g7Basis delta t c hdelta ht hc 4) := by
  rw [g7Basis_def]; refine isCKYWith_of_conj_basis4
    (g7ToTable1Row7Equiv_isIsometricLieEquiv hdelta ht hc)
    (table1Row7End_isCKYWith hdelta ht hc) ?_
  rw [map_smul, g7ToTable1Row7Equiv, mkIsometryOfGram_basis]
  simp only [g7Targets, Matrix.cons_val, smul_smul, neg_mul, mul_neg, neg_neg]
  field_simp [ht.ne', hc]; simp

theorem g7CKYEnd_twoForm {delta t c : ℝ} (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    let B := g7Basis delta t c hdelta ht hc
    twoFormOfEnd (g7CKYEnd hdelta ht hc) (g7CKYEnd_isCKYWith hdelta ht hc).1 =
      (t * c) • (wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) -
        delta • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3)) := by
  intro B
  rw [smul_sub, sub_eq_add_neg, smul_smul, ← neg_smul]
  refine twoForm_table2_centralExt_eq (g7ToTable1Row7Equiv hdelta ht hc)
    (g7CKYEnd_isCKYWith hdelta ht hc).1 (g7Basis_def delta t c hdelta ht hc)
    (table1Row7End_def hdelta ht hc) (d4PrimeEnd_apply delta t hdelta ht c)
    0 1 2 3 (by decide) (by decide) _ _
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0], ![delta, 0, 0, 0], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [g7ToTable1Row7Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [g7Targets, d4PrimeBasis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

end Table2G7

/-! ### 9. Table 2 Row 8: $(\mathfrak{h}_5, \langle\cdot,\cdot\rangle_{a_1,a_2})$ -/

section Table2H5

/-- Coordinate Lie bracket data for `h₅` in Table 2. -/
def h5Data : FinLieData 5 := FinLieData.mkFin
  (fun u v ↦ ![0, 0, 0, 0, (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2)])
  fun _ _ _ _ _ k ↦ by
    fin_cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Table 2, Row 8**: `(h₅, ⟨·,·⟩_{a₁,a₂})` with metric
`diag(a₁², 1 / a₂², 1, 1, 4 / a₂²)`. -/
abbrev h5Lie (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) : Type :=
  MetricFinLie h5Data (Matrix.diagonal ![a₁ ^ 2, 1 / a₂ ^ 2, 1, 1, 4 / a₂ ^ 2])
    (diag5_posDef (pow_pos ha₁ 2) (div_pos one_pos (pow_pos ha₂ 2)) zero_lt_one zero_lt_one
      (div_pos (by norm_num) (pow_pos ha₂ 2)))
/-- Canonical `[AFV]` basis `{E₁, E₂, E₃, E₄, E₅}` of `h5Lie a₁ a₂`. -/
def h5Basis (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Module.Basis (Fin 5) ℝ (h5Lie a₁ a₂ ha₁ ha₂) := MetricFinLie.basis
theorem h5Basis_def (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    h5Basis a₁ a₂ ha₁ ha₂ = MetricFinLie.basis := by unfold h5Basis; rfl

private def h5Targets {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Fin 5 → Table1Row8 a₁ a₂ ha₁ ha₂ :=
  ![a₁ • CentralExtLieAlgebra.incl (abelian4Basis 0),
    a₂⁻¹ • CentralExtLieAlgebra.incl (abelian4Basis 1),
    CentralExtLieAlgebra.incl (abelian4Basis 2),
    CentralExtLieAlgebra.incl (abelian4Basis 3),
    (2 / a₂) • CentralExtLieAlgebra.xi]

/-- Explicit isometric equivalence `h5Lie a₁ a₂ ≃ₗᵢ[ℝ] Table1Row8 a₁ a₂`. -/
def h5ToTable1Row8Equiv {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    h5Lie a₁ a₂ ha₁ ha₂ ≃ₗᵢ[ℝ] Table1Row8 a₁ a₂ ha₁ ha₂ :=
  mkIsometryOfGram (by simp [GramLieAlgebra.finrank]) (h5Targets ha₁ ha₂) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [h5Targets, abelian4Basis_def, CentralExtLieAlgebra.inner_eq,
        CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, CentralExtLieAlgebra.xi_fst,
        CentralExtLieAlgebra.xi_snd, real_inner_smul_left, real_inner_smul_right,
        inner_zero_left, inner_zero_right, MetricFinLie.inner_basis, Matrix.diagonal_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem h5ToTable1Row8Equiv_isIsometricLieEquiv {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsIsometricLieEquiv (h5ToTable1Row8Equiv ha₁ ha₂) := by
  refine isIsometricLieEquiv_centralExt_mkIsometryOfGram
    (abelian4End_props ha₁ ha₂).1 (abelian4End_props ha₁ ha₂).2.1 ha₁.ne' ha₂.ne'
    (abelian4End_apply a₁ a₂) (by simp [GramLieAlgebra.finrank]) (h5Targets ha₁ ha₂) _
    ![![a₁, 0, 0, 0], ![0, a₂⁻¹, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]
    ![0, 0, 0, 0, 2 / a₂]
    (fun m k ↦ by fin_cases m <;> fin_cases k <;> simp [h5Targets, abelian4Basis_def])
    (fun m ↦ by fin_cases m <;> simp [h5Targets])
    (fun i j hij k ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (fin_cases k <;> simp [h5Data, abelian4Data_br, Fin.sum_univ_five]))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [h5Data, Fin.sum_univ_five]
      field_simp [ha₁.ne', ha₂.ne'])

/-- Canonical strict CKY endomorphism on `h5Lie a₁ a₂`. -/
def h5CKYEnd {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    h5Lie a₁ a₂ ha₁ ha₂ →ₗ[ℝ] h5Lie a₁ a₂ ha₁ ha₂ :=
  (h5ToTable1Row8Equiv ha₁ ha₂).symm.toLinearEquiv.conj (table1Row8End ha₁ ha₂)

theorem h5CKYEnd_isCKYWith {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsCKYWith (h5CKYEnd ha₁ ha₂) ((a₂ / 2) • h5Basis a₁ a₂ ha₁ ha₂ 4) := by
  rw [h5Basis_def]; refine isCKYWith_of_conj_basis4
    (h5ToTable1Row8Equiv_isIsometricLieEquiv ha₁ ha₂) (table1Row8End_isCKYWith ha₁ ha₂) ?_
  rw [map_smul, h5ToTable1Row8Equiv, mkIsometryOfGram_basis]
  simp only [h5Targets, Matrix.cons_val, smul_smul]
  field_simp [ha₂.ne']; simp

theorem h5CKYEnd_twoForm {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let B := h5Basis a₁ a₂ ha₁ ha₂
    twoFormOfEnd (h5CKYEnd ha₁ ha₂) (h5CKYEnd_isCKYWith ha₁ ha₂).1 =
      (a₁ ^ 2 / a₂) • wedgeOneForms (basisOneForm B 0) (basisOneForm B 1) +
        a₂ • wedgeOneForms (basisOneForm B 2) (basisOneForm B 3) := by
  intro B
  refine twoForm_table2_centralExt_eq (h5ToTable1Row8Equiv ha₁ ha₂) (h5CKYEnd_isCKYWith ha₁ ha₂).1
    (h5Basis_def a₁ a₂ ha₁ ha₂) (table1Row8End_def ha₁ ha₂) (abelian4End_apply a₁ a₂)
    0 1 2 3 (by decide) (by decide) _ _
    ![![a₁, 0, 0, 0], ![0, a₂⁻¹, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]
    (fun m k ↦ by
      rw [h5ToTable1Row8Equiv, mkIsometryOfGram_basis]
      fin_cases m <;> fin_cases k <;> simp [h5Targets, abelian4Basis_def])
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
      ring

end Table2H5

/-! ### 10. Remark 3.1: Sasakian Specializations and Unimodularity on Table 2 -/

section Remark31

theorem g3Lie_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (g3Lie t 1 1 ht zero_lt_one zero_lt_one) :=
  (g3ToTable1Row1Equiv_isIsometricLieEquiv ht zero_lt_one
    zero_lt_one).symm.isSasakianMetricLieAlgebra (table1Row1_isSasakianMetricLieAlgebra ht)

theorem g2Lie_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (g2Lie t 1 1 ht zero_lt_one zero_lt_one) :=
  (g2ToTable1Row2Equiv_isIsometricLieEquiv ht zero_lt_one
    zero_lt_one).symm.isSasakianMetricLieAlgebra (table1Row2_isSasakianMetricLieAlgebra ht)

theorem g8Lie_isSasakianMetricLieAlgebra {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (g8Lie lam t 1 1 hlam ht zero_lt_one one_ne_zero) :=
  (g8ToTable1Row3Equiv_isIsometricLieEquiv hlam ht zero_lt_one
    one_ne_zero).symm.isSasakianMetricLieAlgebra
    (table1Row3_isSasakianMetricLieAlgebra hlam ht)

theorem g4Lie_isSasakianMetricLieAlgebra {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (g4Lie s t 1 1 hs ht zero_lt_one zero_lt_one) :=
  (g4ToTable1Row4Equiv_isIsometricLieEquiv hs ht zero_lt_one zero_lt_one hs1
    (fun _ ↦ le_rfl)).symm.isSasakianMetricLieAlgebra
    (table1Row4_isSasakianMetricLieAlgebra ht hs hs1)

theorem g5Lie_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (g5Lie t 1 ht zero_lt_one) :=
  (g5ToTable1Row5Equiv_isIsometricLieEquiv ht zero_lt_one).symm.isSasakianMetricLieAlgebra
    (table1Row5_isSasakianMetricLieAlgebra ht)

theorem g6Lie_isSasakianMetricLieAlgebra {t : ℝ} (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (g6Lie t 1 ht zero_lt_one) :=
  (g6ToTable1Row6Equiv_isIsometricLieEquiv ht zero_lt_one).symm.isSasakianMetricLieAlgebra
    (table1Row6_isSasakianMetricLieAlgebra ht)

theorem g7Lie_isSasakianMetricLieAlgebra {delta t : ℝ} (hdelta : 0 < delta) (ht : 0 < t) :
    IsSasakianMetricLieAlgebra (g7Lie delta t 1 hdelta ht one_ne_zero) :=
  (g7ToTable1Row7Equiv_isIsometricLieEquiv hdelta ht one_ne_zero).symm.isSasakianMetricLieAlgebra
    (table1Row7_isSasakianMetricLieAlgebra hdelta ht)

theorem h5Lie_isSasakianMetricLieAlgebra :
    IsSasakianMetricLieAlgebra (h5Lie 1 1 zero_lt_one zero_lt_one) :=
  (h5ToTable1Row8Equiv_isIsometricLieEquiv zero_lt_one zero_lt_one).symm.isSasakianMetricLieAlgebra
    table1Row8_isSasakianMetricLieAlgebra

/-- **Remark 3.1**: `g3Lie t a₁ a₂` is unimodular. -/
theorem g3Lie_isUnimodular (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    LieAlgebra.IsUnimodular ℝ (g3Lie t a₁ a₂ ht ha₁ ha₂) :=
  metricFinLie_isUnimodular_of_trace_zero fun u ↦ by
    simp [Fin.sum_univ_five, g3Data, Pi.single_apply]

/-- **Remark 3.1**: `h5Lie a₁ a₂` is unimodular. -/
theorem h5Lie_isUnimodular (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    LieAlgebra.IsUnimodular ℝ (h5Lie a₁ a₂ ha₁ ha₂) :=
  metricFinLie_isUnimodular_of_trace_zero fun u ↦ by
    simp [Fin.sum_univ_five, h5Data, Pi.single_apply]

theorem g2Lie_not_isUnimodular (t a₁ a₂ : ℝ) (ht : 0 < t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ¬ LieAlgebra.IsUnimodular ℝ (g2Lie t a₁ a₂ ht ha₁ ha₂) :=
  metricFinLie_not_isUnimodular_of_basis 0 (by simp [Fin.sum_univ_five, g2Data, Pi.single_apply])

theorem g8Lie_not_isUnimodular (lam t a₁ a₂ : ℝ) (hlam : 0 < lam) (ht : 0 < t)
    (ha₁ : 0 < a₁) (ha₂ : a₂ ≠ 0) :
    ¬ LieAlgebra.IsUnimodular ℝ (g8Lie lam t a₁ a₂ hlam ht ha₁ ha₂) :=
  metricFinLie_not_isUnimodular_of_basis 3 (by simp [Fin.sum_univ_five, g8Data, Pi.single_apply])

theorem g4Lie_not_isUnimodular (s t a₁ a₂ : ℝ) (hs : 0 < s) (ht : 0 < t)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ¬ LieAlgebra.IsUnimodular ℝ (g4Lie s t a₁ a₂ hs ht ha₁ ha₂) :=
  metricFinLie_not_isUnimodular_of_basis 0 (by simp [Fin.sum_univ_five, g4Data, Pi.single_apply])

theorem g5Lie_not_isUnimodular (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    ¬ LieAlgebra.IsUnimodular ℝ (g5Lie t c ht hc) :=
  metricFinLie_not_isUnimodular_of_basis 3 <| by
    have hsum : ∑ i : Fin 5, g5Data.br (Pi.single 3 1) (Pi.single i 1) i = (2 : ℝ) := by
      simp [Fin.sum_univ_five, g5Data, Pi.single_apply]; norm_num
    rw [hsum]; norm_num

theorem g6Lie_not_isUnimodular (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    ¬ LieAlgebra.IsUnimodular ℝ (g6Lie t c ht hc) :=
  metricFinLie_not_isUnimodular_of_basis 3 <| by
    have hsum : ∑ i : Fin 5, g6Data.br (Pi.single 3 1) (Pi.single i 1) i = (2 : ℝ) := by
      simp [Fin.sum_univ_five, g6Data, Pi.single_apply]
    rw [hsum]; norm_num

theorem g7Lie_not_isUnimodular (delta t c : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (hc : c ≠ 0) :
    ¬ LieAlgebra.IsUnimodular ℝ (g7Lie delta t c hdelta ht hc) :=
  metricFinLie_not_isUnimodular_of_basis 3 <| by
    have hsum : ∑ i : Fin 5, (g7Data delta).br (Pi.single 3 1) (Pi.single i 1) i = 2 * delta := by
      simp [Fin.sum_univ_five, g7Data, Pi.single_apply]; ring
    rw [hsum]; exact (mul_pos (by norm_num) hdelta).ne'

end Remark31

end Papers.arxiv_2012_11054

end
