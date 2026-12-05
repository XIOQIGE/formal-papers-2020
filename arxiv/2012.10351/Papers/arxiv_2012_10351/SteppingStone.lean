module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.PrecompositionDefs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Compact

/-!
# Uniform First-Layer Stepping Stone for $(\alpha, N)$-Precompositions

Formalization of `lem:Main-average_stepping_stone` (`UADNNs.tex:1117-1141`, App. B.4
`2265-2671`): for any leaf `ℓ` of a full dropout-tree `Γ`, any `K ≥ 0`, and any tolerance `ρ > 0`,
for sufficiently small `α > 0` and sufficiently large `N : ℕ`, every $(\alpha, N)$-precomposition
`Ξ` satisfies

* `P[sup_{x ∈ closedBall 0 K} ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖ > ρ] < ρ`, and
* `sup_{x ∈ closedBall 0 K} ‖leafAvgFilt Γ ... ℓ x - psiOne ctx x‖ < ρ`.

## Proof repair note (`UADNNs.tex:2465-2511`)

Unlike `UADNNs.tex:2465-2511`—where isolating $(F^i / \mathbb{E}[F] - 1)$ against the alternating
sum $\sum (-1)^i \sigma_0((-1)^i \alpha (I \odot G^i) x)$ fails on alternating filters (witnessed
in `ErrataWitnesses.lean`)—we linearize $\sigma_0(\pm \alpha G_{cc}^i x_c) / \alpha$ first using
`exists_abs_sub_dirLinear_le` and `dirLinear_mul_nonneg`, separate even (`2k`) and odd (`2k + 1`)
indices so each parity applies Khinchin's WLLN (`tendsto_prob_pi_avg`) to the product
$F^{\cdot}_{rc} G^{\cdot}_{cc}$, and cancel the limiting difference via `dirLinear_sub_neg`.

## Main declarations

* `evenOddEquiv`, `measurePreserving_evenOddPair`: parity splitting of `Fin (2 * N)` and
  `MeasurePreserving` projections onto `Measure.pi (Fin N) (μ.prod ν)`.
* `norm_precompZ_sub_le`: uniform-in-`x` deterministic bound on `precompZ - (W₁ x + b₁)`.
* `lem_Main_average_stepping_stone`: uniform convergence in probability (`Ξ.leafEval`) and
  deterministic uniform convergence (`AlphaNPrecomp.leafAvgFilt`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2012_10351

/-! ### Parity Splitting and Product-Measure Projections -/

section ParityMeasureHelpers

/-- Bijection `Fin N ⊕ Fin N ≃ Fin (2 * N)` splitting indices into even (`2k`) and odd
(`2k + 1`) slots. -/
def evenOddEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun
    | Sum.inl k => ⟨2 * k.1, by omega⟩
    | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  invFun i :=
    if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp only [Nat.mul_mod_right, ↓reduceIte, Sum.inl.injEq]
      apply Fin.ext
      dsimp only
      omega
    · have hm : (2 * k.1 + 1) % 2 = 1 := by omega
      simp only [hm, one_ne_zero, ↓reduceIte, Sum.inr.injEq]
      apply Fin.ext
      dsimp only
      omega
  right_inv i := by
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceIte]
      ext
      dsimp only
      omega
    · simp only [h, ↓reduceIte]
      ext
      dsimp only
      omega

@[simp]
theorem evenOddEquiv_inl (N : ℕ) (k : Fin N) :
    (evenOddEquiv N (Sum.inl k)).1 = 2 * k.1 := rfl

@[simp]
theorem evenOddEquiv_inr (N : ℕ) (k : Fin N) :
    (evenOddEquiv N (Sum.inr k)).1 = 2 * k.1 + 1 := rfl

theorem sum_fin_two_mul_eq_even_add_odd {E : Type*} [AddCommMonoid E] (N : ℕ)
    (g : Fin (2 * N) → E) :
    ∑ i : Fin (2 * N), g i =
      ∑ k : Fin N, g ⟨2 * k.1, by omega⟩ + ∑ k : Fin N, g ⟨2 * k.1 + 1, by omega⟩ := by
  have h1 : ∑ i : Fin (2 * N), g i = ∑ x : Fin N ⊕ Fin N, g (evenOddEquiv N x) :=
    (Fintype.sum_equiv (evenOddEquiv N) _ _ fun _ ↦ rfl).symm
  rw [h1, Fintype.sum_sum_type]
  rfl

private lemma measurePreserving_sumInl_pi {α : Type*} [MeasurableSpace α] (N : ℕ)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (ω : Fin N ⊕ Fin N → α) (k : Fin N) ↦ ω (Sum.inl k))
      (Measure.pi fun _ : Fin N ⊕ Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ μ) := by
  have heq : (fun (ω : Fin N ⊕ Fin N → α) (k : Fin N) ↦ ω (Sum.inl k)) =
      Prod.fst ∘ ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin N ⊕ Fin N ↦ α) := rfl
  rw [heq]
  exact measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi fun _ : Fin N ⊕ Fin N ↦ μ)

private lemma measurePreserving_sumInr_pi {α : Type*} [MeasurableSpace α] (N : ℕ)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (ω : Fin N ⊕ Fin N → α) (k : Fin N) ↦ ω (Sum.inr k))
      (Measure.pi fun _ : Fin N ⊕ Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ μ) := by
  have heq : (fun (ω : Fin N ⊕ Fin N → α) (k : Fin N) ↦ ω (Sum.inr k)) =
      Prod.snd ∘ ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin N ⊕ Fin N ↦ α) := rfl
  rw [heq]
  exact measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi fun _ : Fin N ⊕ Fin N ↦ μ)

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ) (υ : Measure δ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite τ] [SigmaFinite υ] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ.prod ν).prod (τ.prod υ)) ((μ.prod τ).prod (ν.prod υ)) := by
  let f₁ : (α × β) × (γ × δ) → α × (β × (γ × δ)) := MeasurableEquiv.prodAssoc
  let f₂ : α × (β × (γ × δ)) → α × ((β × γ) × δ) :=
    Prod.map id MeasurableEquiv.prodAssoc.symm
  let f₃ : α × ((β × γ) × δ) → α × ((γ × β) × δ) :=
    Prod.map id (Prod.map Prod.swap id)
  let f₄ : α × ((γ × β) × δ) → α × (γ × (β × δ)) :=
    Prod.map id MeasurableEquiv.prodAssoc
  let f₅ : α × (γ × (β × δ)) → (α × γ) × (β × δ) := MeasurableEquiv.prodAssoc.symm
  have h₁ : MeasurePreserving f₁ ((μ.prod ν).prod (τ.prod υ)) (μ.prod (ν.prod (τ.prod υ))) :=
    measurePreserving_prodAssoc μ ν (τ.prod υ)
  have h₂ : MeasurePreserving f₂ (μ.prod (ν.prod (τ.prod υ))) (μ.prod ((ν.prod τ).prod υ)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν τ υ).symm
  have h₃ : MeasurePreserving f₃ (μ.prod ((ν.prod τ).prod υ)) (μ.prod ((τ.prod ν).prod υ)) :=
    (MeasurePreserving.id μ).prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := τ)).prod (MeasurePreserving.id υ))
  have h₄ : MeasurePreserving f₄ (μ.prod ((τ.prod ν).prod υ)) (μ.prod (τ.prod (ν.prod υ))) :=
    (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc τ ν υ)
  have h₅ : MeasurePreserving f₅ (μ.prod (τ.prod (ν.prod υ))) ((μ.prod τ).prod (ν.prod υ)) :=
    (measurePreserving_prodAssoc μ τ (ν.prod υ)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private lemma measurePreserving_piProdZip {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] (μ : Measure α₁) (ν : Measure α₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ N : ℕ,
      MeasurePreserving (fun (p : (Fin N → α₁) × (Fin N → α₂)) (k : Fin N) ↦ (p.1 k, p.2 k))
        ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν))
        (Measure.pi fun _ : Fin N ↦ μ.prod ν)
  | 0 => by
    refine ⟨measurable_pi_iff.mpr fun k ↦ Fin.elim0 k, ?_⟩
    refine (Measure.pi_eq (μ := fun _ : Fin 0 ↦ μ.prod ν) fun s _ ↦ ?_).symm
    have hpre : (fun (p : (Fin 0 → α₁) × (Fin 0 → α₂)) (k : Fin 0) ↦ (p.1 k, p.2 k)) ⁻¹'
        Set.univ.pi s = Set.univ := by
      ext p; simp
    rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ Fin.elim0 k)
        (MeasurableSet.univ_pi fun k ↦ Fin.elim0 k), hpre, measure_univ]
    simp
  | N + 1 => by
    have ih := measurePreserving_piProdZip μ ν N
    let e₁ : (Fin (N + 1) → α₁) ≃ᵐ α₁ × (Fin N → α₁) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ α₁) 0
    let e₂ : (Fin (N + 1) → α₂) ≃ᵐ α₂ × (Fin N → α₂) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ α₂) 0
    let e₃ : (Fin (N + 1) → α₁ × α₂) ≃ᵐ (α₁ × α₂) × (Fin N → α₁ × α₂) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ α₁ × α₂) 0
    have he₁ : MeasurePreserving e₁ (Measure.pi fun _ ↦ μ) (μ.prod (Measure.pi fun _ ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ) 0
    have he₂ : MeasurePreserving e₂ (Measure.pi fun _ ↦ ν) (ν.prod (Measure.pi fun _ ↦ ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν) 0
    have he₃ : MeasurePreserving e₃.symm
        ((μ.prod ν).prod (Measure.pi fun _ : Fin N ↦ μ.prod ν))
        (Measure.pi fun _ : Fin (N + 1) ↦ μ.prod ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ.prod ν) 0).symm
    have hcomp := he₃.comp (((MeasurePreserving.id (μ.prod ν)).prod ih).comp
      ((measurePreserving_prodProdProdComm μ (Measure.pi fun _ ↦ μ)
        ν (Measure.pi fun _ ↦ ν)).comp (he₁.prod he₂)))
    have hfun : (fun (p : (Fin (N + 1) → α₁) × (Fin (N + 1) → α₂)) (k : Fin (N + 1)) ↦
        (p.1 k, p.2 k)) =
        e₃.symm ∘ (Prod.map id
          (fun (p : (Fin N → α₁) × (Fin N → α₂)) (k : Fin N) ↦ (p.1 k, p.2 k))) ∘
          (fun p : (α₁ × (Fin N → α₁)) × (α₂ × (Fin N → α₂)) ↦
            ((p.1.1, p.2.1), p.1.2, p.2.2)) ∘ Prod.map e₁ e₂ := by
      refine funext fun ⟨f, g⟩ ↦ funext fun k ↦ ?_
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq, e₁, e₂, e₃]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply]
      refine Fin.cases ?_ ?_ k
      · simp
      · intro j; simp [Fin.tail]
    rw [hfun]
    exact hcomp

/-- On an `AlphaNPrecomp`, the even-indexed pairs `(F^{2k}, G^{2k})` and odd-indexed pairs
`(F^{2k+1}, G^{2k+1})` each push `Ξ.P` forward to `Measure.pi fun _ : Fin N ↦ (μ ℓ).prod (ν ℓ)`.
-/
theorem measurePreserving_evenOddPair {d : ℕ} {ctx : FilteredBaseNet d} {Γ : DropoutTree ctx}
    {σ₀ : ℝ → ℝ} {σ_minus σ_plus α : ℝ} {N : ℕ}
    {μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)}
    {ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)}
    [∀ ℓ, IsProbabilityMeasure (μ ℓ)] [∀ ℓ, IsProbabilityMeasure (ν ℓ)]
    (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν) (ℓ : Γ.leaves) :
    MeasurePreserving
        (fun ω (k : Fin N) ↦ (Ξ.F_seq ℓ ⟨2 * k.1, by omega⟩ ω, Ξ.G_seq ℓ ⟨2 * k.1, by omega⟩ ω))
        Ξ.P (Measure.pi fun _ : Fin N ↦ (μ ℓ).prod (ν ℓ)) ∧
      MeasurePreserving
        (fun ω (k : Fin N) ↦
          (Ξ.F_seq ℓ ⟨2 * k.1 + 1, by omega⟩ ω, Ξ.G_seq ℓ ⟨2 * k.1 + 1, by omega⟩ ω))
        Ξ.P (Measure.pi fun _ : Fin N ↦ (μ ℓ).prod (ν ℓ)) := by
  let hs := Ξ.sample ℓ
  have hmeas_tup : Measurable (fun ω : Ξ.Ω ↦ (fun i ↦ Ξ.F_seq ℓ i ω, fun i ↦ Ξ.G_seq ℓ i ω)) :=
    (measurable_pi_iff.mpr hs.F_meas).prodMk (measurable_pi_iff.mpr hs.G_meas)
  have hmp_base : MeasurePreserving
      (fun ω : Ξ.Ω ↦ (fun i ↦ Ξ.F_seq ℓ i ω, fun i ↦ Ξ.G_seq ℓ i ω)) Ξ.P
      ((Measure.pi fun _ : Fin (2 * N) ↦ μ ℓ).prod (Measure.pi fun _ : Fin (2 * N) ↦ ν ℓ)) :=
    ⟨hmeas_tup, hs.map_prod_eq⟩
  have hmp_congrF : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)
        (evenOddEquiv N)).symm
      (Measure.pi fun _ : Fin (2 * N) ↦ μ ℓ) (Measure.pi fun _ : Fin N ⊕ Fin N ↦ μ ℓ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (2 * N) ↦ μ ℓ) (evenOddEquiv N)).symm
  have hmp_congrG : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Matrix (Fin d) (Fin d) ℝ) (evenOddEquiv N)).symm
      (Measure.pi fun _ : Fin (2 * N) ↦ ν ℓ) (Measure.pi fun _ : Fin N ⊕ Fin N ↦ ν ℓ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (2 * N) ↦ ν ℓ) (evenOddEquiv N)).symm
  have hmp_zip := measurePreserving_piProdZip (μ ℓ) (ν ℓ) N
  refine ⟨?_, ?_⟩
  · exact hmp_zip.comp (((measurePreserving_sumInl_pi N (μ ℓ)).comp hmp_congrF).prod
      ((measurePreserving_sumInl_pi N (ν ℓ)).comp hmp_congrG) |>.comp hmp_base)
  · exact hmp_zip.comp (((measurePreserving_sumInr_pi N (μ ℓ)).comp hmp_congrF).prod
      ((measurePreserving_sumInr_pi N (ν ℓ)).comp hmp_congrG) |>.comp hmp_base)

end ParityMeasureHelpers

/-! ### Uniform Deterministic Approximation Bound for `precompZ` -/

section PrecompZBound

private lemma norm_euclid_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ r : Fin n, |v.ofLp r| := by
  rw [EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ r : Fin n, |v.ofLp r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) hnn,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hgen : ∀ (s : Finset (Fin n)),
      ∑ r ∈ s, ‖v.ofLp r‖ ^ 2 ≤ (∑ r ∈ s, |v.ofLp r|) ^ 2 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Real.norm_eq_abs, sq_abs, add_sq]
      have hprod : 0 ≤ 2 * |v.ofLp a| * ∑ r ∈ s, |v.ofLp r| :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hsq : |v.ofLp a| ^ 2 = v.ofLp a ^ 2 := sq_abs _
      linarith
  exact hgen Finset.univ

private lemma matVecMul_one_hadamard_apply {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin d) :
    (matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G) x).ofLp c = G c c * x.ofLp c := by
  rw [matVecMul_apply]
  refine (Finset.sum_eq_single c (fun j _ hj ↦ ?_) (fun hc ↦ (hc (Finset.mem_univ c)).elim)).trans
    ?_
  · simp [Matrix.hadamard_apply, hj.symm]
  · simp [Matrix.hadamard_apply]

private lemma precompZ_sub_linear_apply {d₁ d : ℕ} (σ₀ : ℝ → ℝ)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ) (EF : Matrix (Fin d₁) (Fin d) ℝ)
    (EG : Matrix (Fin d) (Fin d) ℝ)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin d₁) :
    (precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x -
        (matVecMul W₁ x + b₁)).ofLp r =
      ∑ c : Fin d, ((N : ℝ)⁻¹ * (∑ k : Fin N,
        (precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1, by omega⟩ r c *
          σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) -
         precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
          σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)))) - W₁ r c * x.ofLp c) := by
  rw [PiLp.sub_apply, precompZ_def, PiLp.add_apply, PiLp.add_apply, add_sub_add_right_eq_sub,
    PiLp.smul_apply, smul_eq_mul, matVecMul_apply]
  have hsum_i : (∑ i : Fin (2 * N), ((-1 : ℝ) ^ (i : ℕ)) •
      matVecMul (precompV W₁ σ_minus σ_plus α EF EG ⊙ F_arr i)
        (applyActivation σ₀ (((-1 : ℝ) ^ (i : ℕ) * α) •
          matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr i) x))).ofLp r =
      ∑ i : Fin (2 * N), (-1 : ℝ) ^ (i : ℕ) * ∑ c : Fin d,
        precompV W₁ σ_minus σ_plus α EF EG r c * F_arr i r c *
          σ₀ ((-1 : ℝ) ^ (i : ℕ) * α * G_arr i c c * x.ofLp c) := by
    have hof : ∀ (s : Finset (Fin (2 * N)))
        (g : Fin (2 * N) → EuclideanSpace ℝ (Fin d₁)),
        (∑ i ∈ s, g i).ofLp r = ∑ i ∈ s, (g i).ofLp r := by
      intro s g
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hof]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, matVecMul_apply]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.hadamard_apply, applyActivation_apply, PiLp.smul_apply, smul_eq_mul,
      matVecMul_one_hadamard_apply]
    congr 2
    ring
  rw [hsum_i, sum_fin_two_mul_eq_even_add_odd]
  have heven : ∀ k : Fin N, (-1 : ℝ) ^ (2 * k.1) = 1 := fun k ↦ Even.neg_one_pow ⟨k.1, two_mul _⟩
  have hodd : ∀ k : Fin N, (-1 : ℝ) ^ (2 * k.1 + 1) = -1 := fun k ↦ Odd.neg_one_pow ⟨k.1, rfl⟩
  simp_rw [heven, hodd, one_mul, neg_one_mul]
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hsub_c :
      ∑ k : Fin N,
        ((∑ c : Fin d, precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1, by omega⟩ r c *
            σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c)) -
         ∑ c : Fin d, precompV W₁ σ_minus σ_plus α EF EG r c *
            F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            σ₀ ((-α) * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) =
      ∑ k : Fin N, ∑ c : Fin d,
        (precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1, by omega⟩ r c *
            σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) -
         precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [neg_mul, neg_mul]
  rw [hsub_c, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Uniform-in-`x` bound on `‖precompZ ... x - (matVecMul W₁ x + b₁)‖` on `closedBall 0 K` via the
even/odd empirical averages of `F^{i}_{rc} G^{i}_{cc}` and first-order linearization of `σ₀`. -/
theorem norm_precompZ_sub_le {d₁ d : ℕ} {σ₀ : ℝ → ℝ} {σ_minus σ_plus : ℝ}
    (hsum : σ_minus + σ_plus ≠ 0) (W₁ : Matrix (Fin d₁) (Fin d) ℝ)
    (b₁ : EuclideanSpace ℝ (Fin d₁)) {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {EF : Matrix (Fin d₁) (Fin d) ℝ} {EG : Matrix (Fin d) (Fin d) ℝ}
    (hEF : ∀ r c, EF r c ≠ 0) (hEG : ∀ c, EG c c ≠ 0)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i r c, 0 ≤ F_arr i r c ∧ F_arr i r c ≤ M)
    (hG : ∀ i c, 0 ≤ G_arr i c c ∧ G_arr i c c ≤ M)
    {K η δ₀ δ_prod : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hαMK : α * M * K ≤ δ₀)
    (hlin : ∀ t : ℝ, |t| ≤ δ₀ → |σ₀ t - dirLinear σ_minus σ_plus t| ≤ η * |t|)
    (herr_even : ∀ r c, |(N : ℝ)⁻¹ * (∑ k : Fin N,
      F_arr ⟨2 * k.1, by omega⟩ r c * G_arr ⟨2 * k.1, by omega⟩ c c) - EF r c * EG c c| ≤ δ_prod)
    (herr_odd : ∀ r c, |(N : ℝ)⁻¹ * (∑ k : Fin N,
      F_arr ⟨2 * k.1 + 1, by omega⟩ r c * G_arr ⟨2 * k.1 + 1, by omega⟩ c c) - EF r c * EG c c| ≤
      δ_prod)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 K) :
    ‖precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x -
        (matVecMul W₁ x + b₁)‖ ≤
      (∑ r : Fin d₁, ∑ c : Fin d, |W₁ r c / ((σ_minus + σ_plus) * EF r c * EG c c)|) *
        (2 * M ^ 2 * K * η + 2 * (|σ_minus| + |σ_plus|) * K * δ_prod) := by
  have hx_le : ∀ c : Fin d, |x.ofLp c| ≤ K := fun c ↦ by
    have h1 : |x.ofLp c| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x c
    have h2 : ‖x‖ ≤ K := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact h1.trans h2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (norm_euclid_le_sum_abs _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [precompZ_sub_linear_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  set coeff := W₁ r c / ((σ_minus + σ_plus) * EF r c * EG c c)
  have hV_eq : precompV W₁ σ_minus σ_plus α EF EG r c = coeff / α := by
    rw [precompV_apply]
    simp only [coeff]
    have h1 := hEF r c
    have h2 := hEG c
    field_simp
  have hW_eq : W₁ r c * x.ofLp c = coeff * (EF r c * EG c c) *
      (dirLinear σ_minus σ_plus (x.ofLp c) - dirLinear σ_minus σ_plus (-x.ofLp c)) := by
    rw [dirLinear_sub_neg]
    simp only [coeff]
    have h1 := hEF r c
    have h2 := hEG c
    field_simp
  have hlin_even : ∀ k : Fin N,
      |F_arr ⟨2 * k.1, by omega⟩ r c *
        (σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) / α -
          G_arr ⟨2 * k.1, by omega⟩ c c * dirLinear σ_minus σ_plus (x.ofLp c))| ≤
      M ^ 2 * K * η := fun k ↦ by
    set g := G_arr ⟨2 * k.1, by omega⟩ c c
    have hg0 := (hG ⟨2 * k.1, by omega⟩ c).1
    have hgM := (hG ⟨2 * k.1, by omega⟩ c).2
    have hf0 := (hF ⟨2 * k.1, by omega⟩ r c).1
    have hfM := (hF ⟨2 * k.1, by omega⟩ r c).2
    have harg_le : |α * g * x.ofLp c| ≤ δ₀ := by
      rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hg0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hgM hα.le) (hx_le c) (abs_nonneg _)
        (mul_nonneg hα.le hM)).trans hαMK
    have hdir : dirLinear σ_minus σ_plus (α * g * x.ofLp c) =
        α * g * dirLinear σ_minus σ_plus (x.ofLp c) := by
      rw [dirLinear_mul_nonneg _ _ (mul_nonneg hα.le hg0)]
    have hsub := hlin _ harg_le
    rw [hdir] at hsub
    have hdiv : |σ₀ (α * g * x.ofLp c) / α - g * dirLinear σ_minus σ_plus (x.ofLp c)| ≤
        η * M * K := by
      have heq : σ₀ (α * g * x.ofLp c) / α - g * dirLinear σ_minus σ_plus (x.ofLp c) =
          (σ₀ (α * g * x.ofLp c) - α * g * dirLinear σ_minus σ_plus (x.ofLp c)) / α := by
        field_simp [hα.ne']
      rw [heq, abs_div, abs_of_pos hα, div_le_iff₀ hα]
      have harg_bd : η * |α * g * x.ofLp c| ≤ η * M * K * α := by
        rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hg0]
        calc η * (α * g * |x.ofLp c|)
            = η * g * |x.ofLp c| * α := by ring
          _ ≤ η * M * K * α := mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hgM hη) (hx_le c) (abs_nonneg _)
                (mul_nonneg hη hM)) hα.le
      exact hsub.trans harg_bd
    rw [abs_mul, abs_of_nonneg hf0]
    calc F_arr ⟨2 * k.1, by omega⟩ r c *
          |σ₀ (α * g * x.ofLp c) / α - g * dirLinear σ_minus σ_plus (x.ofLp c)|
        ≤ M * (η * M * K) := mul_le_mul hfM hdiv (abs_nonneg _) hM
      _ = M ^ 2 * K * η := by ring
  have hlin_odd : ∀ k : Fin N,
      |F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
        (σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) / α -
          G_arr ⟨2 * k.1 + 1, by omega⟩ c c * dirLinear σ_minus σ_plus (-x.ofLp c))| ≤
      M ^ 2 * K * η := fun k ↦ by
    set g := G_arr ⟨2 * k.1 + 1, by omega⟩ c c
    have hg0 := (hG ⟨2 * k.1 + 1, by omega⟩ c).1
    have hgM := (hG ⟨2 * k.1 + 1, by omega⟩ c).2
    have hf0 := (hF ⟨2 * k.1 + 1, by omega⟩ r c).1
    have hfM := (hF ⟨2 * k.1 + 1, by omega⟩ r c).2
    have harg_le : |-(α * g * x.ofLp c)| ≤ δ₀ := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hg0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hgM hα.le) (hx_le c) (abs_nonneg _)
        (mul_nonneg hα.le hM)).trans hαMK
    have hdir : dirLinear σ_minus σ_plus (-(α * g * x.ofLp c)) =
        α * g * dirLinear σ_minus σ_plus (-x.ofLp c) := by
      rw [show -(α * g * x.ofLp c) = (α * g) * (-x.ofLp c) from by ring,
        dirLinear_mul_nonneg _ _ (mul_nonneg hα.le hg0)]
    have hsub := hlin _ harg_le
    rw [hdir] at hsub
    have hdiv : |σ₀ (-(α * g * x.ofLp c)) / α - g * dirLinear σ_minus σ_plus (-x.ofLp c)| ≤
        η * M * K := by
      have heq : σ₀ (-(α * g * x.ofLp c)) / α - g * dirLinear σ_minus σ_plus (-x.ofLp c) =
          (σ₀ (-(α * g * x.ofLp c)) - α * g * dirLinear σ_minus σ_plus (-x.ofLp c)) / α := by
        field_simp [hα.ne']
      rw [heq, abs_div, abs_of_pos hα, div_le_iff₀ hα]
      have harg_bd : η * |-(α * g * x.ofLp c)| ≤ η * M * K * α := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hg0]
        calc η * (α * g * |x.ofLp c|)
            = η * g * |x.ofLp c| * α := by ring
          _ ≤ η * M * K * α := mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hgM hη) (hx_le c) (abs_nonneg _)
                (mul_nonneg hη hM)) hα.le
      exact hsub.trans harg_bd
    rw [abs_mul, abs_of_nonneg hf0]
    calc F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
          |σ₀ (-(α * g * x.ofLp c)) / α - g * dirLinear σ_minus σ_plus (-x.ofLp c)|
        ≤ M * (η * M * K) := mul_le_mul hfM hdiv (abs_nonneg _) hM
      _ = M ^ 2 * K * η := by ring
  let dEven : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, F_arr ⟨2 * k.1, by omega⟩ r c *
    (σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) / α -
      G_arr ⟨2 * k.1, by omega⟩ c c * dirLinear σ_minus σ_plus (x.ofLp c))
  let dOdd : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
    (σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) / α -
      G_arr ⟨2 * k.1 + 1, by omega⟩ c c * dirLinear σ_minus σ_plus (-x.ofLp c))
  let wEven : ℝ := (N : ℝ)⁻¹ * (∑ k : Fin N,
    F_arr ⟨2 * k.1, by omega⟩ r c * G_arr ⟨2 * k.1, by omega⟩ c c) - EF r c * EG c c
  let wOdd : ℝ := (N : ℝ)⁻¹ * (∑ k : Fin N,
    F_arr ⟨2 * k.1 + 1, by omega⟩ r c * G_arr ⟨2 * k.1 + 1, by omega⟩ c c) - EF r c * EG c c
  have hsplit : (N : ℝ)⁻¹ * (∑ k : Fin N,
      (precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1, by omega⟩ r c *
        σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) -
       precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
        σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)))) - W₁ r c * x.ofLp c =
      coeff * ((dEven - dOdd) +
        (dirLinear σ_minus σ_plus (x.ofLp c) * wEven -
          dirLinear σ_minus σ_plus (-x.ofLp c) * wOdd)) := by
    have hsum_even :
        (N : ℝ)⁻¹ * ∑ k : Fin N, F_arr ⟨2 * k.1, by omega⟩ r c *
          (σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) / α) =
        dEven + dirLinear σ_minus σ_plus (x.ofLp c) * (wEven + EF r c * EG c c) := by
      dsimp only [dEven, wEven]
      have hpt : ∀ k : Fin N,
          F_arr ⟨2 * k.1, by omega⟩ r c *
            (σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) / α) =
          F_arr ⟨2 * k.1, by omega⟩ r c *
            (σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) / α -
              G_arr ⟨2 * k.1, by omega⟩ c c * dirLinear σ_minus σ_plus (x.ofLp c)) +
          dirLinear σ_minus σ_plus (x.ofLp c) *
            (F_arr ⟨2 * k.1, by omega⟩ r c * G_arr ⟨2 * k.1, by omega⟩ c c) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hsum_odd :
        (N : ℝ)⁻¹ * ∑ k : Fin N, F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
          (σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) / α) =
        dOdd + dirLinear σ_minus σ_plus (-x.ofLp c) * (wOdd + EF r c * EG c c) := by
      dsimp only [dOdd, wOdd]
      have hpt : ∀ k : Fin N,
          F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            (σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) / α) =
          F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            (σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) / α -
              G_arr ⟨2 * k.1 + 1, by omega⟩ c c * dirLinear σ_minus σ_plus (-x.ofLp c)) +
          dirLinear σ_minus σ_plus (-x.ofLp c) *
            (F_arr ⟨2 * k.1 + 1, by omega⟩ r c * G_arr ⟨2 * k.1 + 1, by omega⟩ c c) :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hrew :
        (N : ℝ)⁻¹ * (∑ k : Fin N,
          (precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1, by omega⟩ r c *
            σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) -
           precompV W₁ σ_minus σ_plus α EF EG r c * F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)))) =
        coeff * ((N : ℝ)⁻¹ * ∑ k : Fin N, F_arr ⟨2 * k.1, by omega⟩ r c *
            (σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) / α) -
          (N : ℝ)⁻¹ * ∑ k : Fin N, F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            (σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) / α)) := by
      rw [hV_eq, Finset.sum_sub_distrib]
      have hl₁ : ∀ k : Fin N,
          coeff / α * F_arr ⟨2 * k.1, by omega⟩ r c *
            σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) =
          coeff * (F_arr ⟨2 * k.1, by omega⟩ r c *
            (σ₀ (α * G_arr ⟨2 * k.1, by omega⟩ c c * x.ofLp c) / α)) := fun _ ↦ by ring
      have hl₂ : ∀ k : Fin N,
          coeff / α * F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) =
          coeff * (F_arr ⟨2 * k.1 + 1, by omega⟩ r c *
            (σ₀ (-(α * G_arr ⟨2 * k.1 + 1, by omega⟩ c c * x.ofLp c)) / α)) := fun _ ↦ by ring
      simp_rw [hl₁, hl₂, ← Finset.mul_sum]
      ring
    rw [hrew, hsum_even, hsum_odd, hW_eq]
    ring
  have hdE_le : |dEven| ≤ M ^ 2 * K * η := by
    dsimp only [dEven]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∑ k : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, |F_arr ⟨2 * k.1, by omega⟩ r c * _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (M ^ 2 * K * η) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hlin_even k)
            (inv_nonneg.mpr hNpos.le)
      _ = M ^ 2 * K * η := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]
  have hdO_le : |dOdd| ≤ M ^ 2 * K * η := by
    dsimp only [dOdd]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∑ k : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, |F_arr ⟨2 * k.1 + 1, by omega⟩ r c * _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (M ^ 2 * K * η) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hlin_odd k)
            (inv_nonneg.mpr hNpos.le)
      _ = M ^ 2 * K * η := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]
  have hdl_p : |dirLinear σ_minus σ_plus (x.ofLp c)| ≤ (|σ_minus| + |σ_plus|) * K :=
    (abs_dirLinear_le σ_minus σ_plus (x.ofLp c)).trans
      (mul_le_mul_of_nonneg_left (hx_le c) (by positivity))
  have hdl_n : |dirLinear σ_minus σ_plus (-x.ofLp c)| ≤ (|σ_minus| + |σ_plus|) * K :=
    (abs_dirLinear_le σ_minus σ_plus (-x.ofLp c)).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_neg]; exact hx_le c) (by positivity))
  have hwe : |wEven| ≤ δ_prod := herr_even r c
  have hwo : |wOdd| ≤ δ_prod := herr_odd r c
  have hw_nn : 0 ≤ δ_prod := (abs_nonneg wEven).trans hwe
  rw [hsplit, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg coeff)
  calc |(dEven - dOdd) +
        (dirLinear σ_minus σ_plus (x.ofLp c) * wEven -
          dirLinear σ_minus σ_plus (-x.ofLp c) * wOdd)|
      ≤ (|dEven| + |dOdd|) +
          (|dirLinear σ_minus σ_plus (x.ofLp c)| * |wEven| +
            |dirLinear σ_minus σ_plus (-x.ofLp c)| * |wOdd|) := by
        calc _ ≤ |dEven - dOdd| + |dirLinear σ_minus σ_plus (x.ofLp c) * wEven -
              dirLinear σ_minus σ_plus (-x.ofLp c) * wOdd| := abs_add_le _ _
          _ ≤ (|dEven| + |dOdd|) + (|dirLinear σ_minus σ_plus (x.ofLp c) * wEven| +
              |dirLinear σ_minus σ_plus (-x.ofLp c) * wOdd|) :=
              add_le_add (abs_sub _ _) (abs_sub _ _)
          _ = _ := by simp only [abs_mul]
    _ ≤ (M ^ 2 * K * η + M ^ 2 * K * η) +
          ((|σ_minus| + |σ_plus|) * K * δ_prod + (|σ_minus| + |σ_plus|) * K * δ_prod) := by
        refine add_le_add (add_le_add hdE_le hdO_le)
          (add_le_add (mul_le_mul hdl_p hwe (abs_nonneg _) (by positivity))
            (mul_le_mul hdl_n hwo (abs_nonneg _) (by positivity)))
    _ = 2 * M ^ 2 * K * η + 2 * (|σ_minus| + |σ_plus|) * K * δ_prod := by ring

end PrecompZBound

/-! ### Stepping-Stone Lemma (`lem:Main-average_stepping_stone`) -/

section SteppingStoneLemma

/-- Measurability of the leafwise uniform approximation error over `closedBall 0 K`. -/
theorem measurable_leafSupErr {d : ℕ} {ctx : FilteredBaseNet d} {Γ : DropoutTree ctx}
    {σ₀ : ℝ → ℝ} (hσ₀ : Continuous σ₀) {σ_minus σ_plus α : ℝ} {N : ℕ}
    {μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)}
    {ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν) (ℓ : Γ.leaves) (K : ℝ) :
    Measurable fun ω : Ξ.Ω ↦
      sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) '' Metric.closedBall 0 K) :=
  measurable_sSup_compact_of_continuous (isCompact_closedBall 0 K)
    (fun x _ ↦ ((Ξ.measurable_leafEval hσ₀ ℓ x).sub measurable_const).norm)
    (fun ω ↦ ((Ξ.continuous_leafEval hσ₀ ℓ ω).sub (continuous_psiOne ctx)).norm.continuousOn)

/-- Almost-sure entrywise `[0, M]` bounds transferred from `(μ, ν)` to `(F_seq, G_seq)` on an
`IsAlphaNLeafSample`. -/
theorem ae_bounds_of_sample {d₁ d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (Matrix (Fin d₁) (Fin d) ℝ)} {ν : Measure (Matrix (Fin d) (Fin d) ℝ)}
    {F_seq : Fin (2 * N) → Ω → Matrix (Fin d₁) (Fin d) ℝ}
    {G_seq : Fin (2 * N) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hs : IsAlphaNLeafSample P μ ν F_seq G_seq) {M : ℝ}
    (hμ_bd : ∀ᵐ A ∂μ, ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (hν_bd : ∀ᵐ A ∂ν, ∀ r c, 0 ≤ A r c ∧ A r c ≤ M) :
    ∀ᵐ ω ∂P, (∀ i r c, 0 ≤ F_seq i ω r c ∧ F_seq i ω r c ≤ M) ∧
      (∀ i r c, 0 ≤ G_seq i ω r c ∧ G_seq i ω r c ≤ M) := by
  have hSF : MeasurableSet {A : Matrix (Fin d₁) (Fin d) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} := by
    rw [show {A : Matrix (Fin d₁) (Fin d) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} =
        ⋂ r, ⋂ c, ({A | 0 ≤ A r c} ∩ {A | A r c ≤ M}) by ext; simp]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_le measurable_const Matrix.measurable_apply).inter
        (measurableSet_le Matrix.measurable_apply measurable_const)
  have hSG : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} := by
    rw [show {A : Matrix (Fin d) (Fin d) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} =
        ⋂ r, ⋂ c, ({A | 0 ≤ A r c} ∩ {A | A r c ≤ M}) by ext; simp]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_le measurable_const Matrix.measurable_apply).inter
        (measurableSet_le Matrix.measurable_apply measurable_const)
  have hcomplF :
      {A : Matrix (Fin d₁) (Fin d) ℝ | ¬ ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} =
        {A : Matrix (Fin d₁) (Fin d) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M}ᶜ := rfl
  have hcomplG :
      {A : Matrix (Fin d) (Fin d) ℝ | ¬ ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} =
        {A : Matrix (Fin d) (Fin d) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M}ᶜ := rfl
  have hF_ae : ∀ i, ∀ᵐ ω ∂P, ∀ r c, 0 ≤ F_seq i ω r c ∧ F_seq i ω r c ≤ M := fun i ↦ by
    rw [ae_iff, show {ω | ¬ ∀ r c, 0 ≤ F_seq i ω r c ∧ F_seq i ω r c ≤ M} =
        F_seq i ⁻¹' {A | ¬ ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} from rfl,
      hcomplF, ← Measure.map_apply (hs.F_meas i) hSF.compl, (hs.F_law i).map_eq, ← hcomplF,
      ← ae_iff]
    exact hμ_bd
  have hG_ae : ∀ i, ∀ᵐ ω ∂P, ∀ r c, 0 ≤ G_seq i ω r c ∧ G_seq i ω r c ≤ M := fun i ↦ by
    rw [ae_iff, show {ω | ¬ ∀ r c, 0 ≤ G_seq i ω r c ∧ G_seq i ω r c ≤ M} =
        G_seq i ⁻¹' {A | ¬ ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} from rfl,
      hcomplG, ← Measure.map_apply (hs.G_meas i) hSG.compl, (hs.G_law i).map_eq, ← hcomplG,
      ← ae_iff]
    exact hν_bd
  exact (ae_all_iff.mpr hF_ae).and (ae_all_iff.mpr hG_ae)

/-- Stepping stone `lem:Main-average_stepping_stone` (`UADNNs.tex:1117-1141`): uniform convergence
in probability of `Ξ.leafEval ℓ ω` to `psiOne ctx` and deterministic uniform convergence of
`AlphaNPrecomp.leafAvgFilt` on `closedBall 0 K` as `α ↓ 0` and `N → ∞`. -/
theorem lem_Main_average_stepping_stone {d : ℕ} {ctx : FilteredBaseNet d} {Γ : DropoutTree ctx}
    {σ₀ : ℝ → ℝ} (hσ₀_zero : σ₀ 0 = 0)
    {σ_minus σ_plus : ℝ}
    (h_minus : HasDerivWithinAt σ₀ σ_minus (Iic 0) 0)
    (h_plus : HasDerivWithinAt σ₀ σ_plus (Ici 0) 0)
    (hsum : σ_minus + σ_plus ≠ 0)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    [∀ ℓ, IsProbabilityMeasure (μ ℓ)]
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ))
    [∀ ℓ, IsProbabilityMeasure (ν ℓ)]
    {M : ℝ}
    (hμ_bd : ∀ ℓ, ∀ᵐ A ∂(μ ℓ), ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (hν_bd : ∀ ℓ, ∀ᵐ A ∂(ν ℓ), ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (hEF_pos : ∀ ℓ r c, 0 < matExpect (μ ℓ) r c)
    (hEG_pos : ∀ ℓ c, 0 < matExpect (ν ℓ) c c)
    (ℓ : Γ.leaves) {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) :
    ∃ α₀ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ N : ℕ, N₀ ≤ N →
      (∀ (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν),
        Ξ.P.real {ω | ρ < sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
          Metric.closedBall 0 K)} < ρ) ∧
      sSup ((fun x ↦ ‖AlphaNPrecomp.leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ x -
        psiOne ctx x‖) '' Metric.closedBall 0 K) < ρ := by
  let W₁ := firstLayerW ctx
  let b₁ := firstLayerB ctx
  let d₁ := firstLayerDim ctx
  let EF := matExpect (μ ℓ)
  let EG := matExpect (ν ℓ)
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hμ_bd₀ : ∀ᵐ A ∂(μ ℓ), ∀ r c, 0 ≤ A r c ∧ A r c ≤ M₀ := by
    filter_upwards [hμ_bd ℓ] with A hA r c
    exact ⟨(hA r c).1, (hA r c).2.trans (le_max_left M 0)⟩
  have hν_bd₀ : ∀ᵐ A ∂(ν ℓ), ∀ r c, 0 ≤ A r c ∧ A r c ≤ M₀ := by
    filter_upwards [hν_bd ℓ] with A hA r c
    exact ⟨(hA r c).1, (hA r c).2.trans (le_max_left M 0)⟩
  have hEF_le : ∀ r c, 0 ≤ EF r c ∧ EF r c ≤ M₀ := fun r c ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [EF]
      rw [matExpect_apply]
      exact integral_nonneg_of_ae (by filter_upwards [hμ_bd₀] with A hA; exact (hA r c).1)
    · have hintA : Integrable (fun A : Matrix (Fin d₁) (Fin d) ℝ ↦ A r c) (μ ℓ) :=
        Integrable.of_bound Matrix.measurable_apply.aestronglyMeasurable M₀
          (by
            filter_upwards [hμ_bd₀] with A hA
            rw [Real.norm_eq_abs, abs_of_nonneg (hA r c).1]
            exact (hA r c).2)
      calc EF r c = ∫ A, A r c ∂(μ ℓ) := matExpect_apply _ _ _
        _ ≤ ∫ _ : Matrix (Fin d₁) (Fin d) ℝ, M₀ ∂(μ ℓ) :=
            integral_mono_ae hintA (integrable_const M₀)
              (by filter_upwards [hμ_bd₀] with A hA; exact (hA r c).2)
        _ = M₀ := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hEG_le : ∀ c, 0 ≤ EG c c ∧ EG c c ≤ M₀ := fun c ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [EG]
      rw [matExpect_apply]
      exact integral_nonneg_of_ae (by filter_upwards [hν_bd₀] with A hA; exact (hA c c).1)
    · have hintA : Integrable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A c c) (ν ℓ) :=
        Integrable.of_bound Matrix.measurable_apply.aestronglyMeasurable M₀
          (by
            filter_upwards [hν_bd₀] with A hA
            rw [Real.norm_eq_abs, abs_of_nonneg (hA c c).1]
            exact (hA c c).2)
      calc EG c c = ∫ A, A c c ∂(ν ℓ) := matExpect_apply _ _ _
        _ ≤ ∫ _ : Matrix (Fin d) (Fin d) ℝ, M₀ ∂(ν ℓ) :=
            integral_mono_ae hintA (integrable_const M₀)
              (by filter_upwards [hν_bd₀] with A hA; exact (hA c c).2)
        _ = M₀ := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  let R_pre : ℝ := ‖W₁‖ * K + ‖b₁‖ + 1
  let U_cpt : Set (EuclideanSpace ℝ (Fin d₁)) := Metric.closedBall 0 R_pre
  have hU_uc : UniformContinuousOn (applyActivation (firstLayerAct ctx) (m := d₁)) U_cpt :=
    (isCompact_closedBall 0 R_pre).uniformContinuousOn_of_continuous
      (continuous_applyActivation (continuous_firstLayerAct ctx) d₁).continuousOn
  obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hU_uc (ρ / 2) (half_pos hρ)
  let η_z : ℝ := min η_uc 1
  have hη_z_pos : 0 < η_z := lt_min hη_uc_pos zero_lt_one
  let C_coeff : ℝ := ∑ r : Fin d₁, ∑ c : Fin d, |W₁ r c / ((σ_minus + σ_plus) * EF r c * EG c c)|
  have hC_nn : 0 ≤ C_coeff :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let denom_lin : ℝ := 2 * (C_coeff + 1) * (M₀ + 1) ^ 2 * (K + 1)
  have hdenom_lin_pos : 0 < denom_lin := by positivity
  let η : ℝ := η_z / (4 * denom_lin)
  have hη_pos : 0 < η := div_pos hη_z_pos (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hlin⟩ := exists_abs_sub_dirLinear_le hσ₀_zero h_minus h_plus hη_pos
  let α₀ : ℝ := δ₀ / ((M₀ + 1) * (K + 1))
  have hα₀_pos : 0 < α₀ := div_pos hδ₀_pos (by positivity)
  let denom_wlln : ℝ := 2 * (C_coeff + 1) * (|σ_minus| + |σ_plus| + 1) * (K + 1)
  have hdenom_wlln_pos : 0 < denom_wlln := by positivity
  let δ_prod : ℝ := η_z / (4 * denom_wlln)
  have hδ_prod_pos : 0 < δ_prod := div_pos hη_z_pos (by positivity)
  let Q := (μ ℓ).prod (ν ℓ)
  let _ : IsProbabilityMeasure Q := Measure.prod.instIsProbabilityMeasure (μ ℓ) (ν ℓ)
  let p_tot : ℝ := ρ / (2 * (d₁ * d + 1 : ℕ))
  have hp_tot_pos : 0 < p_tot := div_pos hρ (by positivity)
  have hWLLN : ∀ (r : Fin d₁) (c : Fin d), ∃ N_rc : ℕ, ∀ N : ℕ, N_rc ≤ N →
      (Measure.pi fun _ : Fin N ↦ Q)
        {y : Fin N → Matrix (Fin d₁) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
          δ_prod ≤ |(N : ℝ)⁻¹ * (∑ k : Fin N, (y k).1 r c * (y k).2 c c) - EF r c * EG c c|} <
        ENNReal.ofReal p_tot := fun r c ↦ by
    let f_rc : Matrix (Fin d₁) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun p ↦ p.1 r c * p.2 c c
    have hf_meas : Measurable f_rc :=
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)
    have hf_int : Integrable f_rc Q := by
      have hae_bd : ∀ᵐ p ∂Q, ‖f_rc p‖ ≤ M₀ ^ 2 := by
        have hF_Q : ∀ᵐ p ∂Q, ∀ r' c', 0 ≤ p.1 r' c' ∧ p.1 r' c' ≤ M₀ :=
          (measurePreserving_fst (μ := μ ℓ) (ν := ν ℓ)).quasiMeasurePreserving.ae hμ_bd₀
        have hG_Q : ∀ᵐ p ∂Q, ∀ r' c', 0 ≤ p.2 r' c' ∧ p.2 r' c' ≤ M₀ :=
          (measurePreserving_snd (μ := μ ℓ) (ν := ν ℓ)).quasiMeasurePreserving.ae hν_bd₀
        filter_upwards [hF_Q, hG_Q] with p hp1 hp2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp1 r c).1 (hp2 c c).1), sq]
        exact mul_le_mul (hp1 r c).2 (hp2 c c).2 (hp2 c c).1 hM₀_nn
      exact Integrable.of_bound hf_meas.aestronglyMeasurable (M₀ ^ 2) hae_bd
    have hf_exp : ∫ p, f_rc p ∂Q = EF r c * EG c c := by
      dsimp only [EF, EG, f_rc, Q]
      rw [matExpect_apply, matExpect_apply]
      exact integral_prod_mul (fun A : Matrix (Fin d₁) (Fin d) ℝ ↦ A r c)
        (fun B : Matrix (Fin d) (Fin d) ℝ ↦ B c c)
    have htend := tendsto_prob_pi_avg Q hf_meas hf_int hδ_prod_pos
    simp_rw [smul_eq_mul, Real.norm_eq_abs, hf_exp] at htend
    exact (htend.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp_tot_pos))).exists_forall_of_atTop
  choose N_rc hN_rc using hWLLN
  let N₀ : ℕ := max 1 (Finset.sup (Finset.univ : Finset (Fin d₁ × Fin d)) fun rc ↦ N_rc rc.1 rc.2)
  refine ⟨α₀, hα₀_pos, N₀, le_max_left _ _, fun α hα_pos hα_le N hN_le ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hN_le
  have hαMK : α * M₀ * K ≤ δ₀ := by
    calc α * M₀ * K = α * (M₀ * K) := mul_assoc _ _ _
      _ ≤ α * ((M₀ + 1) * (K + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
          nlinarith
      _ ≤ α₀ * ((M₀ + 1) * (K + 1)) := mul_le_mul_of_nonneg_right hα_le (by positivity)
      _ = δ₀ := div_mul_cancel₀ _ (by positivity)
  have hz_close_of : ∀ (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
      (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ),
      (∀ i r c, 0 ≤ F_arr i r c ∧ F_arr i r c ≤ M₀) →
      (∀ i r c, 0 ≤ G_arr i r c ∧ G_arr i r c ≤ M₀) →
      (∀ r c, |(N : ℝ)⁻¹ * (∑ k : Fin N,
        F_arr ⟨2 * k.1, by omega⟩ r c * G_arr ⟨2 * k.1, by omega⟩ c c) - EF r c * EG c c| ≤
        δ_prod) →
      (∀ r c, |(N : ℝ)⁻¹ * (∑ k : Fin N,
        F_arr ⟨2 * k.1 + 1, by omega⟩ r c * G_arr ⟨2 * k.1 + 1, by omega⟩ c c) - EF r c * EG c c| ≤
        δ_prod) →
      sSup ((fun x ↦ ‖alphaNLeafEval (firstLayerAct ctx) σ₀ W₁ b₁ σ_minus σ_plus α N EF EG
        F_arr G_arr x - psiOne ctx x‖) '' Metric.closedBall 0 K) ≤ ρ / 2 := by
    intro F_arr G_arr hFa hGa heven hodd
    have hkne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K).Nonempty :=
      ⟨0, by simp [Metric.mem_closedBall, hK]⟩
    refine csSup_le (hkne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hbd := norm_precompZ_sub_le hsum W₁ b₁ hα_pos hN_pos
      (fun r c ↦ (hEF_pos ℓ r c).ne') (fun c ↦ (hEG_pos ℓ c).ne')
      F_arr G_arr hM₀_nn hFa (fun i c ↦ hGa i c c) hK hη_pos.le hαMK hlin heven hodd hx
    have hz_lt : ‖precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x -
        (matVecMul W₁ x + b₁)‖ < η_z := by
      have hlin_term : C_coeff * (2 * M₀ ^ 2 * K * η) < η_z / 2 := by
        calc C_coeff * (2 * M₀ ^ 2 * K * η)
            = (C_coeff * (2 * M₀ ^ 2 * K)) * η := by ring
          _ ≤ denom_lin * η := by
              refine mul_le_mul_of_nonneg_right ?_ hη_pos.le
              dsimp only [denom_lin]
              have hle1 : C_coeff ≤ C_coeff + 1 := le_add_of_nonneg_right zero_le_one
              have hle2 : M₀ ^ 2 ≤ (M₀ + 1) ^ 2 :=
                sq_le_sq' (by linarith) (le_add_of_nonneg_right zero_le_one)
              have hle3 : K ≤ K + 1 := le_add_of_nonneg_right zero_le_one
              calc C_coeff * (2 * M₀ ^ 2 * K)
                  = 2 * C_coeff * M₀ ^ 2 * K := by ring
                _ ≤ 2 * (C_coeff + 1) * (M₀ + 1) ^ 2 * (K + 1) := by gcongr
          _ = η_z / 4 := by dsimp only [η]; field_simp [hdenom_lin_pos.ne']
          _ < η_z / 2 := by linarith
      have hwlln_term : C_coeff * (2 * (|σ_minus| + |σ_plus|) * K * δ_prod) < η_z / 2 := by
        calc C_coeff * (2 * (|σ_minus| + |σ_plus|) * K * δ_prod)
            = (C_coeff * (2 * (|σ_minus| + |σ_plus|) * K)) * δ_prod := by ring
          _ ≤ denom_wlln * δ_prod := by
              refine mul_le_mul_of_nonneg_right ?_ hδ_prod_pos.le
              dsimp only [denom_wlln]
              have hle1 : C_coeff ≤ C_coeff + 1 := le_add_of_nonneg_right zero_le_one
              have hle2 : |σ_minus| + |σ_plus| ≤ |σ_minus| + |σ_plus| + 1 :=
                le_add_of_nonneg_right zero_le_one
              have hle3 : K ≤ K + 1 := le_add_of_nonneg_right zero_le_one
              calc C_coeff * (2 * (|σ_minus| + |σ_plus|) * K)
                  = 2 * C_coeff * (|σ_minus| + |σ_plus|) * K := by ring
                _ ≤ 2 * (C_coeff + 1) * (|σ_minus| + |σ_plus| + 1) * (K + 1) := by gcongr
          _ = η_z / 4 := by dsimp only [δ_prod]; field_simp [hdenom_wlln_pos.ne']
          _ < η_z / 2 := by linarith
      rw [mul_add] at hbd
      linarith
    have hx_norm : ‖x‖ ≤ K := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hlin_mem : matVecMul W₁ x + b₁ ∈ U_cpt := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖matVecMul W₁ x + b₁‖
          ≤ ‖matVecMul W₁ x‖ + ‖b₁‖ := norm_add_le _ _
        _ ≤ ‖W₁‖ * ‖x‖ + ‖b₁‖ := add_le_add (norm_matVecMul_le_frobenius W₁ x) le_rfl
        _ ≤ ‖W₁‖ * K + ‖b₁‖ := add_le_add (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)) le_rfl
        _ ≤ R_pre := by linarith
    have hz_mem :
        precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x ∈ U_cpt := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz_le1 : ‖precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x -
          (matVecMul W₁ x + b₁)‖ ≤ 1 := (hz_lt.trans_le (min_le_right _ _)).le
      have hlin_le : ‖matVecMul W₁ x + b₁‖ ≤ ‖W₁‖ * K + ‖b₁‖ := by
        calc ‖matVecMul W₁ x + b₁‖
            ≤ ‖matVecMul W₁ x‖ + ‖b₁‖ := norm_add_le _ _
          _ ≤ ‖W₁‖ * ‖x‖ + ‖b₁‖ := add_le_add (norm_matVecMul_le_frobenius W₁ x) le_rfl
          _ ≤ ‖W₁‖ * K + ‖b₁‖ := add_le_add (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _))
              le_rfl
      calc ‖precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x‖
          = ‖(precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x -
              (matVecMul W₁ x + b₁)) + (matVecMul W₁ x + b₁)‖ := by abel_nf
        _ ≤ ‖precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x -
              (matVecMul W₁ x + b₁)‖ + ‖matVecMul W₁ x + b₁‖ := norm_add_le _ _
        _ ≤ R_pre := by linarith
    dsimp only
    rw [alphaNLeafEval_def, psiOne_def, ← dist_eq_norm]
    exact (hη_uc _ hz_mem _ hlin_mem
      (by rw [dist_eq_norm]; exact hz_lt.trans_le (min_le_left _ _))).le
  refine ⟨fun Ξ ↦ ?_, ?_⟩
  · let E_bd : Set Ξ.Ω := {ω | (∀ i r c, 0 ≤ Ξ.F_seq ℓ i ω r c ∧ Ξ.F_seq ℓ i ω r c ≤ M₀) ∧
      (∀ i r c, 0 ≤ Ξ.G_seq ℓ i ω r c ∧ Ξ.G_seq ℓ i ω r c ≤ M₀)}
    have hE_ae : ∀ᵐ ω ∂Ξ.P, ω ∈ E_bd := ae_bounds_of_sample (Ξ.sample ℓ) hμ_bd₀ hν_bd₀
    have hE_null : Ξ.P.real E_bdᶜ = 0 := by
      rw [measureReal_def, show E_bdᶜ = {ω | ω ∉ E_bd} from rfl, ae_iff.mp hE_ae,
        ENNReal.toReal_zero]
    let pEven (ω : Ξ.Ω) (k : Fin N) :=
      (Ξ.F_seq ℓ ⟨2 * k.1, by omega⟩ ω, Ξ.G_seq ℓ ⟨2 * k.1, by omega⟩ ω)
    let pOdd (ω : Ξ.Ω) (k : Fin N) :=
      (Ξ.F_seq ℓ ⟨2 * k.1 + 1, by omega⟩ ω, Ξ.G_seq ℓ ⟨2 * k.1 + 1, by omega⟩ ω)
    obtain ⟨hmpE, hmpO⟩ := measurePreserving_evenOddPair Ξ ℓ
    let B_E : Fin d₁ × Fin d → Set Ξ.Ω := fun rc ↦ {ω | δ_prod ≤ |(N : ℝ)⁻¹ * (∑ k : Fin N,
      Ξ.F_seq ℓ ⟨2 * k.1, by omega⟩ ω rc.1 rc.2 * Ξ.G_seq ℓ ⟨2 * k.1, by omega⟩ ω rc.2 rc.2) -
      EF rc.1 rc.2 * EG rc.2 rc.2|}
    let B_O : Fin d₁ × Fin d → Set Ξ.Ω := fun rc ↦ {ω | δ_prod ≤ |(N : ℝ)⁻¹ * (∑ k : Fin N,
      Ξ.F_seq ℓ ⟨2 * k.1 + 1, by omega⟩ ω rc.1 rc.2 *
        Ξ.G_seq ℓ ⟨2 * k.1 + 1, by omega⟩ ω rc.2 rc.2) -
      EF rc.1 rc.2 * EG rc.2 rc.2|}
    have hsub : {ω : Ξ.Ω | ρ < sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
        Metric.closedBall 0 K)} ⊆
        E_bdᶜ ∪ ((⋃ rc ∈ (Finset.univ : Finset (Fin d₁ × Fin d)), B_E rc) ∪
          (⋃ rc ∈ (Finset.univ : Finset (Fin d₁ × Fin d)), B_O rc)) := by
      intro ω hω
      by_cases hE : ω ∈ E_bd
      · right
        by_contra hnone
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
          not_or, not_exists] at hnone
        have hsup := hz_close_of (fun i ↦ Ξ.F_seq ℓ i ω) (fun i ↦ Ξ.G_seq ℓ i ω) hE.1 hE.2
          (fun r c ↦ (not_le.mp (hnone.1 (r, c))).le) (fun r c ↦ (not_le.mp (hnone.2 (r, c))).le)
        have hsup' : sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
            Metric.closedBall 0 K) ≤ ρ / 2 := by
          simp_rw [AlphaNPrecomp.leafEval_def]
          exact hsup
        linarith [show ρ < sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
          Metric.closedBall 0 K) from hω]
      · exact Or.inl hE
    have hBE_lt : ∀ rc : Fin d₁ × Fin d, Ξ.P.real (B_E rc) < p_tot := fun rc ↦ by
      let S : Set (Fin N → Matrix (Fin d₁) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
        {y | δ_prod ≤ |(N : ℝ)⁻¹ * (∑ k : Fin N, (y k).1 rc.1 rc.2 * (y k).2 rc.2 rc.2) -
          EF rc.1 rc.2 * EG rc.2 rc.2|}
      have hS_meas : MeasurableSet S := by
        refine measurableSet_le measurable_const ?_
        exact continuous_abs.measurable.comp ((((Finset.measurable_sum Finset.univ fun k _ ↦
          (Matrix.measurable_apply.comp (measurable_fst.comp (measurable_pi_apply k))).mul
            (Matrix.measurable_apply.comp (measurable_snd.comp (measurable_pi_apply k))))
            ).const_smul (N : ℝ)⁻¹).sub measurable_const)
      have hpre : B_E rc = pEven ⁻¹' S := rfl
      rw [hpre, measureReal_def, hmpE.measure_preimage hS_meas.nullMeasurableSet]
      have hlt := hN_rc rc.1 rc.2 N ((Finset.le_sup (Finset.mem_univ rc)).trans
        ((le_max_right _ _).trans hN_le))
      have heq := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      rwa [ENNReal.toReal_ofReal hp_tot_pos.le] at heq
    have hBO_lt : ∀ rc : Fin d₁ × Fin d, Ξ.P.real (B_O rc) < p_tot := fun rc ↦ by
      let S : Set (Fin N → Matrix (Fin d₁) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
        {y | δ_prod ≤ |(N : ℝ)⁻¹ * (∑ k : Fin N, (y k).1 rc.1 rc.2 * (y k).2 rc.2 rc.2) -
          EF rc.1 rc.2 * EG rc.2 rc.2|}
      have hS_meas : MeasurableSet S := by
        refine measurableSet_le measurable_const ?_
        exact continuous_abs.measurable.comp ((((Finset.measurable_sum Finset.univ fun k _ ↦
          (Matrix.measurable_apply.comp (measurable_fst.comp (measurable_pi_apply k))).mul
            (Matrix.measurable_apply.comp (measurable_snd.comp (measurable_pi_apply k))))
            ).const_smul (N : ℝ)⁻¹).sub measurable_const)
      have hpre : B_O rc = pOdd ⁻¹' S := rfl
      rw [hpre, measureReal_def, hmpO.measure_preimage hS_meas.nullMeasurableSet]
      have hlt := hN_rc rc.1 rc.2 N ((Finset.le_sup (Finset.mem_univ rc)).trans
        ((le_max_right _ _).trans hN_le))
      have heq := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
      rwa [ENNReal.toReal_ofReal hp_tot_pos.le] at heq
    have hsum_E : Ξ.P.real (⋃ rc ∈ (Finset.univ : Finset (Fin d₁ × Fin d)), B_E rc) ≤
        ∑ rc : Fin d₁ × Fin d, Ξ.P.real (B_E rc) :=
      measureReal_biUnion_finset_le _ _
    have hsum_O : Ξ.P.real (⋃ rc ∈ (Finset.univ : Finset (Fin d₁ × Fin d)), B_O rc) ≤
        ∑ rc : Fin d₁ × Fin d, Ξ.P.real (B_O rc) :=
      measureReal_biUnion_finset_le _ _
    have hlt_E : ∑ rc : Fin d₁ × Fin d, Ξ.P.real (B_E rc) <
        ((d₁ * d : ℕ) : ℝ) * p_tot + p_tot / 2 := by
      have hle : ∑ rc : Fin d₁ × Fin d, Ξ.P.real (B_E rc) ≤
          ∑ _rc : Fin d₁ × Fin d, p_tot := Finset.sum_le_sum fun rc _ ↦ (hBE_lt rc).le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul] at hle
      linarith
    have hlt_O : ∑ rc : Fin d₁ × Fin d, Ξ.P.real (B_O rc) <
        ((d₁ * d : ℕ) : ℝ) * p_tot + p_tot / 2 := by
      have hle : ∑ rc : Fin d₁ × Fin d, Ξ.P.real (B_O rc) ≤
          ∑ _rc : Fin d₁ × Fin d, p_tot := Finset.sum_le_sum fun rc _ ↦ (hBO_lt rc).le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul] at hle
      linarith
    have htot_eq : 2 * (((d₁ * d : ℕ) : ℝ) * p_tot + p_tot / 2) =
        (2 * (d₁ * d + 1 : ℕ) - 1) * p_tot := by
      push_cast
      ring
    have hptot_bd : (2 * ((d₁ * d : ℕ) : ℝ) + 1) * p_tot ≤ ρ := by
      have h1 : (2 * ((d₁ * d : ℕ) : ℝ) + 1) ≤ (2 * (d₁ * d + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      calc (2 * ((d₁ * d : ℕ) : ℝ) + 1) * p_tot
          ≤ (2 * (d₁ * d + 1 : ℕ) : ℝ) * p_tot := mul_le_mul_of_nonneg_right h1 hp_tot_pos.le
        _ = ρ := mul_div_cancel₀ ρ (by positivity)
    calc Ξ.P.real {ω | ρ < sSup ((fun x ↦ ‖Ξ.leafEval ℓ ω x - psiOne ctx x‖) ''
          Metric.closedBall 0 K)}
        ≤ Ξ.P.real (E_bdᶜ ∪ ((⋃ rc ∈ Finset.univ, B_E rc) ∪ (⋃ rc ∈ Finset.univ, B_O rc))) :=
          measureReal_mono hsub
      _ ≤ Ξ.P.real E_bdᶜ + (Ξ.P.real (⋃ rc ∈ Finset.univ, B_E rc) +
            Ξ.P.real (⋃ rc ∈ Finset.univ, B_O rc)) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
      _ < ρ := by linarith [hE_null, hsum_E, hsum_O, hlt_E, hlt_O, hptot_bd]
  · have hev_det : ∀ r c, |(N : ℝ)⁻¹ * (∑ _k : Fin N, EF r c * EG c c) - EF r c * EG c c| ≤
        δ_prod := fun r c ↦ by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hN_pos).ne', one_mul, sub_self, abs_zero]
      exact hδ_prod_pos.le
    have hsup := hz_close_of (fun _ ↦ EF) (fun _ ↦ EG) (fun _ ↦ hEF_le)
      (fun _ r c ↦ by
        refine ⟨?_, ?_⟩
        · dsimp only [EG]
          rw [matExpect_apply]
          exact integral_nonneg_of_ae (by filter_upwards [hν_bd₀] with A hA; exact (hA r c).1)
        · have hintA : Integrable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A r c) (ν ℓ) :=
            Integrable.of_bound Matrix.measurable_apply.aestronglyMeasurable M₀
              (by
                filter_upwards [hν_bd₀] with A hA
                rw [Real.norm_eq_abs, abs_of_nonneg (hA r c).1]
                exact (hA r c).2)
          calc EG r c = ∫ A, A r c ∂(ν ℓ) := matExpect_apply _ _ _
            _ ≤ ∫ _ : Matrix (Fin d) (Fin d) ℝ, M₀ ∂(ν ℓ) :=
                integral_mono_ae hintA (integrable_const M₀)
                  (by filter_upwards [hν_bd₀] with A hA; exact (hA r c).2)
            _ = M₀ := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
      hev_det hev_det
    have hsup' : sSup ((fun x ↦ ‖AlphaNPrecomp.leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ x -
        psiOne ctx x‖) '' Metric.closedBall 0 K) ≤ ρ / 2 := by
      simp_rw [AlphaNPrecomp.leafAvgFilt_def, alphaNLeafAvgFilt_def]
      exact hsup
    linarith

end SteppingStoneLemma

end Papers.arxiv_2012_10351
