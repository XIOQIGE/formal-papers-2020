module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Immanuel Bomze, Markus Gabl, "Uncertainty Preferences in Robust Mixed-Integer Linear Optimization
with Endogenous Uncertainty", arXiv:2011.14875 (SIOPT 2022, DOI: 10.1137/20m1355422),
https://arxiv.org/abs/2011.14875. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.MixedSlaterDuality

/-!
# Modeling Uncertainty Preferences: Predictability and Best-Case Performance

Formalization of Sections 3.2–3.3 and Appendix C of Bomze and Gabl, *Uncertainty Preferences in
Robust
Mixed-Integer Linear Optimization with Endogenous Uncertainty* (`arXiv:2011.14875`):

1. **Predictability reformulation (Section 3.2 & Appendix C)**:
   - Constraint-by-constraint conic dual equivalences (`thm_predictability_constraints_iff`) over
     compact salient conic unit slices `U = K.unitSlice`.
   - Exact optimal-value equivalence between `(PDA-UPP)` and its mixed-integer conic reformulation
     (`thm_predictability`).
2. **Best-case performance reformulation (Section 3.3.1)**:
   - Exact feasible-set equivalence (`thm_bcReformulation_feasible_iff`) and optimal-value
     equivalence (`thm_bcReformulation`) under column-wise uncertainty via conic perspective
     lifting.
3. **Intended-domain non-vacuity witness**: a concrete `Fin 2` second-order-cone instance
   simultaneously satisfying the hypotheses of Theorem 6 and Theorem 7
   (`exists_predictability_bestCase_nonvacuity_witness`).

## Main declarations

- `Papers.«arxiv-2011.14875».thm_predictability_constraints_iff`,
  `Papers.«arxiv-2011.14875».thm_predictability`.
- `Papers.«arxiv-2011.14875».thm_bcReformulation_feasible_iff`,
  `Papers.«arxiv-2011.14875».thm_bcReformulation`.
- `Papers.«arxiv-2011.14875».exists_predictability_bestCase_nonvacuity_witness`.

## Source correspondence

Corresponds to Sections 3.2–3.3 and Appendix C of
`SIOPT-final-arXiv.tex`:
- Theorem 6 / `(PDA-UPP)` / Appendix C: `thm_predictability_constraints_iff`, `thm_predictability`.
- Theorem 7 / `(BCP-UPP)`: `thm_bcReformulation_feasible_iff`,
  `thm_bcReformulation`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2011_14875

private lemma inner_euclideanSpace_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-! ### Section 3.2 & Appendix C: Predictability and Theorem 6 -/

section Predictability
variable {σ n m q0 q : Type*} [Fintype n] [Fintype q0] [Fintype q]

private lemma affine_obj_eq_add_inner (c0 : n → ℝ) (C : Matrix n q0 ℝ) (x : n → ℝ)
    (u : EuclideanSpace ℝ q0) :
    (c0 + C *ᵥ u.ofLp) ⬝ᵥ x = c0 ⬝ᵥ x + inner ℝ (WithLp.toLp 2 (Cᵀ *ᵥ x)) u := by
  have h : inner ℝ (WithLp.toLp 2 (Cᵀ *ᵥ x)) u = (C *ᵥ u.ofLp) ⬝ᵥ x := by
    rw [inner_euclideanSpace_eq_dotProduct, WithLp.ofLp_toLp, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [add_dotProduct, h]

private lemma affine_row_eq_add_inner (a0 : n → ℝ) (A : Matrix n q ℝ) (b0 : ℝ) (b : q → ℝ)
    (x : n → ℝ) (u : EuclideanSpace ℝ q) :
    (a0 + A *ᵥ u.ofLp) ⬝ᵥ x - (b0 + b ⬝ᵥ u.ofLp) =
      (a0 ⬝ᵥ x - b0) + inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x - b)) u := by
  have h : inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x - b)) u = (A *ᵥ u.ofLp) ⬝ᵥ x - b ⬝ᵥ u.ofLp := by
    rw [inner_euclideanSpace_eq_dotProduct, WithLp.ofLp_toLp, sub_dotProduct,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm x]
  rw [add_dotProduct, h]; ring

private lemma continuous_affine_obj (c0 : n → ℝ) (C : Matrix n q0 ℝ) (x : n → ℝ) :
    Continuous (fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ x) := by
  have heq : (fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ x) =
      fun u ↦ c0 ⬝ᵥ x + inner ℝ (WithLp.toLp 2 (Cᵀ *ᵥ x)) u :=
    funext (affine_obj_eq_add_inner c0 C x)
  rw [heq]; exact continuous_const.add (innerSL ℝ (WithLp.toLp 2 (Cᵀ *ᵥ x))).continuous

private lemma continuous_affine_row (a0 : n → ℝ) (A : Matrix n q ℝ) (b0 : ℝ) (b : q → ℝ)
    (x : n → ℝ) :
    Continuous (fun u : EuclideanSpace ℝ q ↦ (a0 + A *ᵥ u.ofLp) ⬝ᵥ x - (b0 + b ⬝ᵥ u.ofLp)) := by
  have heq : (fun u : EuclideanSpace ℝ q ↦ (a0 + A *ᵥ u.ofLp) ⬝ᵥ x - (b0 + b ⬝ᵥ u.ofLp)) =
      fun u ↦ (a0 ⬝ᵥ x - b0) + inner ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x - b)) u :=
    funext (affine_row_eq_add_inner a0 A b0 b x)
  rw [heq]; exact continuous_const.add (innerSL ℝ (WithLp.toLp 2 (Aᵀ *ᵥ x - b))).continuous

private lemma sSup_affine_unitSlice_le_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) (c : ℝ) (d : E) (ρ : ℝ) :
    sSup ((fun u : E ↦ c + inner ℝ d u) '' K.unitSlice) ≤ c + ρ ↔
      WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) := by
  have hcomp : IsCompact K.unitSlice :=
    (ProperCone.isCompact_unitSlice_iff_hasTrivialZeroSlice hne).mpr hzero
  have hcont : Continuous (fun u : E ↦ c + inner ℝ d u) :=
    continuous_const.add (innerSL ℝ d).continuous
  rw [← ProperCone.forall_mem_unitSlice_inner_le_iff_of_isSalient hsal hzero hne,
    csSup_le_iff (hcomp.image hcont).bddAbove (hne.image _)]
  exact ⟨fun h u hu ↦ by linarith [h _ ⟨u, hu, rfl⟩],
    fun h _ ⟨u, hu, huEq⟩ ↦ by rw [← huEq]; linarith [h u hu]⟩

private lemma le_sInf_affine_unitSlice_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) (c : ℝ) (d : E) (δ : ℝ) :
    c - δ ≤ sInf ((fun u : E ↦ c + inner ℝ d u) '' K.unitSlice) ↔
      WithLp.toLp 2 (δ, d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) := by
  have hcomp : IsCompact K.unitSlice :=
    (ProperCone.isCompact_unitSlice_iff_hasTrivialZeroSlice hne).mpr hzero
  have hcont : Continuous (fun u : E ↦ c + inner ℝ d u) :=
    continuous_const.add (innerSL ℝ d).continuous
  rw [← ProperCone.forall_mem_unitSlice_le_inner_iff_of_isSalient hsal hzero hne,
    le_csInf_iff (hcomp.image hcont).bddBelow (hne.image _)]
  exact ⟨fun h u hu ↦ by linarith [h _ ⟨u, hu, rfl⟩],
    fun h _ ⟨u, hu, huEq⟩ ↦ by rw [← huEq]; linarith [h u hu]⟩

/-- Constraint-by-constraint conic dual equivalences for predictability: over compact salient
conic unit slices `U = K.unitSlice`, the worst-case (`sSup`) and best-case (`sInf`) epigraphical
and hypographical inequalities for the objective and each constraint row are equivalent to
membership in the inner dual cones `K*`. -/
theorem thm_predictability_constraints_iff
    {K0 : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q0))}
    (hsal0 : K0.IsSalient) (hzero0 : K0.HasTrivialZeroSlice) (hne0 : K0.unitSlice.Nonempty)
    {K : m → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    (hsal : ∀ i, (K i).IsSalient) (hzero : ∀ i, (K i).HasTrivialZeroSlice)
    (hne : ∀ i, (K i).unitSlice.Nonempty)
    (c0 : n → ℝ) (C : Matrix n q0 ℝ)
    (a0 : m → n → ℝ) (A : m → Matrix n q ℝ) (b0 : m → ℝ) (b : m → q → ℝ)
    (x : n → ℝ) (ρ0 δ0 : ℝ) (ρ δ : m → ℝ) :
    (sSup ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ x) '' K0.unitSlice) ≤
        c0 ⬝ᵥ x + ρ0 ↔
      WithLp.toLp 2 (ρ0, -WithLp.toLp 2 (Cᵀ *ᵥ x)) ∈
        ProperCone.innerDual (K0 : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q0)))) ∧
    (c0 ⬝ᵥ x - δ0 ≤
        sInf ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ x) '' K0.unitSlice) ↔
      WithLp.toLp 2 (δ0, WithLp.toLp 2 (Cᵀ *ᵥ x)) ∈
        ProperCone.innerDual (K0 : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q0)))) ∧
    (∀ i : m,
      sSup ((fun u : EuclideanSpace ℝ q ↦ (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ x - (b0 i + b i ⬝ᵥ u.ofLp)) ''
          (K i).unitSlice) ≤ a0 i ⬝ᵥ x - b0 i + ρ i ↔
        WithLp.toLp 2 (ρ i, WithLp.toLp 2 (b i - (A i)ᵀ *ᵥ x)) ∈
          ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))) ∧
    (∀ i : m,
      a0 i ⬝ᵥ x - b0 i - δ i ≤
        sInf ((fun u : EuclideanSpace ℝ q ↦ (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ x - (b0 i + b i ⬝ᵥ u.ofLp)) ''
          (K i).unitSlice) ↔
        WithLp.toLp 2 (δ i, WithLp.toLp 2 ((A i)ᵀ *ᵥ x - b i)) ∈
          ProperCone.innerDual (K i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))) := by
  have heq0 : (fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ x) =
      fun u ↦ c0 ⬝ᵥ x + inner ℝ (WithLp.toLp 2 (Cᵀ *ᵥ x)) u :=
    funext (affine_obj_eq_add_inner c0 C x)
  have heqr : ∀ i : m, (fun u : EuclideanSpace ℝ q ↦
      (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ x - (b0 i + b i ⬝ᵥ u.ofLp)) =
      fun u ↦ (a0 i ⬝ᵥ x - b0 i) + inner ℝ (WithLp.toLp 2 ((A i)ᵀ *ᵥ x - b i)) u := fun i ↦
    funext (affine_row_eq_add_inner (a0 i) (A i) (b0 i) (b i) x)
  refine ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [heq0]; exact sSup_affine_unitSlice_le_iff hsal0 hzero0 hne0 _ _ _
  · rw [heq0]; exact le_sInf_affine_unitSlice_iff hsal0 hzero0 hne0 _ _ _
  · have hneg : -WithLp.toLp 2 ((A i)ᵀ *ᵥ x - b i) = WithLp.toLp 2 (b i - (A i)ᵀ *ᵥ x) := by
      ext j; simp
    rw [heqr i, ← hneg]
    exact sSup_affine_unitSlice_le_iff (hsal i) (hzero i) (hne i) _ _ _
  · rw [heqr i]; exact le_sInf_affine_unitSlice_iff (hsal i) (hzero i) (hne i) _ _ _

/-- **Predictability conic reformulation**: when the uncertainty sets are compact
salient conic unit slices, `0 ≤ α`, and the predictability penalty functions `β0, β i` are
non-decreasing in their upper argument and non-increasing in their lower argument on
`qUnder ≤ qBar`, the `(PDA-UPP)` problem and its mixed-integer conic reformulation have identical
optimal values in `EReal`. -/
theorem thm_predictability [Fintype m]
    (K0 : σ → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q0)))
    (hsal0 : ∀ s, (K0 s).IsSalient) (hzero0 : ∀ s, (K0 s).HasTrivialZeroSlice)
    (hne0 : ∀ s, (K0 s).unitSlice.Nonempty)
    (K : σ → m → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (hsal : ∀ s i, (K s i).IsSalient) (hzero : ∀ s i, (K s i).HasTrivialZeroSlice)
    (hne : ∀ s i, (K s i).unitSlice.Nonempty)
    (Ropt : σ → Set (n → ℝ))
    (c0 : n → ℝ) (C : Matrix n q0 ℝ)
    (a0 : m → n → ℝ) (A : m → Matrix n q ℝ) (b0 : m → ℝ) (b : m → q → ℝ)
    (γ : σ → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (β0 : ℝ → ℝ → ℝ) (β : m → ℝ → ℝ → ℝ)
    (hβ0 : ∀ a₁ a₂ b₁ b₂, b₁ ≤ a₁ → a₁ ≤ a₂ → b₂ ≤ b₁ → β0 a₁ b₁ ≤ β0 a₂ b₂)
    (hβ : ∀ i a₁ a₂ b₁ b₂, b₁ ≤ a₁ → a₁ ≤ a₂ → b₂ ≤ b₁ → β i a₁ b₁ ≤ β i a₂ b₂) :
    sInf ((fun p : σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ) ↦
        ((γ p.1 + α * sSup ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ p.2.1) ''
            (K0 p.1).unitSlice) +
          β0 p.2.2.1 p.2.2.2.1 + ∑ i : m, β i (p.2.2.2.2.1 i) (p.2.2.2.2.2 i) : ℝ) : EReal)) ''
      {p | p.2.1 ∈ Ropt p.1 ∧
        sSup ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ p.2.1) '' (K0 p.1).unitSlice) ≤
          p.2.2.1 ∧
        p.2.2.2.1 ≤
          sInf ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ p.2.1) '' (K0 p.1).unitSlice) ∧
        (∀ i : m, sSup ((fun u : EuclideanSpace ℝ q ↦
            (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ p.2.1 - (b0 i + b i ⬝ᵥ u.ofLp)) '' (K p.1 i).unitSlice) ≤
          p.2.2.2.2.1 i) ∧
        (∀ i : m, p.2.2.2.2.2 i ≤ sInf ((fun u : EuclideanSpace ℝ q ↦
            (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ p.2.1 - (b0 i + b i ⬝ᵥ u.ofLp)) '' (K p.1 i).unitSlice))}) =
    sInf ((fun p : σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ) ↦
        ((γ p.1 + α * (c0 ⬝ᵥ p.2.1 + p.2.2.1) +
          β0 (c0 ⬝ᵥ p.2.1 + p.2.2.1) (c0 ⬝ᵥ p.2.1 - p.2.2.2.1) +
          ∑ i : m, β i (a0 i ⬝ᵥ p.2.1 - b0 i + p.2.2.2.2.1 i)
            (a0 i ⬝ᵥ p.2.1 - b0 i - p.2.2.2.2.2 i) : ℝ) : EReal)) ''
      {p | p.2.1 ∈ Ropt p.1 ∧
        WithLp.toLp 2 (p.2.2.1, -WithLp.toLp 2 (Cᵀ *ᵥ p.2.1)) ∈
          ProperCone.innerDual (K0 p.1 : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q0))) ∧
        WithLp.toLp 2 (p.2.2.2.1, WithLp.toLp 2 (Cᵀ *ᵥ p.2.1)) ∈
          ProperCone.innerDual (K0 p.1 : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q0))) ∧
        (∀ i : m, WithLp.toLp 2 (p.2.2.2.2.1 i, WithLp.toLp 2 (b i - (A i)ᵀ *ᵥ p.2.1)) ∈
          ProperCone.innerDual (K p.1 i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))) ∧
        (∀ i : m, WithLp.toLp 2 (p.2.2.2.2.2 i, WithLp.toLp 2 ((A i)ᵀ *ᵥ p.2.1 - b i)) ∈
          ProperCone.innerDual (K p.1 i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q))))}) := by
  set S₁ : Set (σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ)) :=
    {p | p.2.1 ∈ Ropt p.1 ∧
      sSup ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ p.2.1) '' (K0 p.1).unitSlice) ≤
        p.2.2.1 ∧
      p.2.2.2.1 ≤
        sInf ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ p.2.1) '' (K0 p.1).unitSlice) ∧
      (∀ i : m, sSup ((fun u : EuclideanSpace ℝ q ↦
          (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ p.2.1 - (b0 i + b i ⬝ᵥ u.ofLp)) '' (K p.1 i).unitSlice) ≤
        p.2.2.2.2.1 i) ∧
      (∀ i : m, p.2.2.2.2.2 i ≤ sInf ((fun u : EuclideanSpace ℝ q ↦
          (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ p.2.1 - (b0 i + b i ⬝ᵥ u.ofLp)) '' (K p.1 i).unitSlice))}
  set S₂ : Set (σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ)) :=
    {p | p.2.1 ∈ Ropt p.1 ∧
      WithLp.toLp 2 (p.2.2.1, -WithLp.toLp 2 (Cᵀ *ᵥ p.2.1)) ∈
        ProperCone.innerDual (K0 p.1 : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q0))) ∧
      WithLp.toLp 2 (p.2.2.2.1, WithLp.toLp 2 (Cᵀ *ᵥ p.2.1)) ∈
        ProperCone.innerDual (K0 p.1 : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q0))) ∧
      (∀ i : m, WithLp.toLp 2 (p.2.2.2.2.1 i, WithLp.toLp 2 (b i - (A i)ᵀ *ᵥ p.2.1)) ∈
        ProperCone.innerDual (K p.1 i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q)))) ∧
      (∀ i : m, WithLp.toLp 2 (p.2.2.2.2.2 i, WithLp.toLp 2 ((A i)ᵀ *ᵥ p.2.1 - b i)) ∈
        ProperCone.innerDual (K p.1 i : Set (WithLp 2 (ℝ × EuclideanSpace ℝ q))))}
  set f₁ : σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ) → EReal := fun p ↦
    ((γ p.1 + α * sSup ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ p.2.1) ''
        (K0 p.1).unitSlice) +
      β0 p.2.2.1 p.2.2.2.1 + ∑ i : m, β i (p.2.2.2.2.1 i) (p.2.2.2.2.2 i) : ℝ) : EReal)
  set f₂ : σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ) → EReal := fun p ↦
    ((γ p.1 + α * (c0 ⬝ᵥ p.2.1 + p.2.2.1) +
      β0 (c0 ⬝ᵥ p.2.1 + p.2.2.1) (c0 ⬝ᵥ p.2.1 - p.2.2.2.1) +
      ∑ i : m, β i (a0 i ⬝ᵥ p.2.1 - b0 i + p.2.2.2.2.1 i)
        (a0 i ⬝ᵥ p.2.1 - b0 i - p.2.2.2.2.2 i) : ℝ) : EReal)
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]
    rintro _ ⟨⟨s, x, ρ0, δ0, ρ, δ⟩, ⟨hx, hρ0, hδ0, hρ, hδ⟩, rfl⟩
    have hiff := thm_predictability_constraints_iff (hsal0 s) (hzero0 s) (hne0 s)
      (hsal s) (hzero s) (hne s) c0 C a0 A b0 b x ρ0 δ0 ρ δ
    have hsup0 := hiff.1.mpr hρ0
    let p₁ : σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ) :=
      ⟨s, x, c0 ⬝ᵥ x + ρ0, c0 ⬝ᵥ x - δ0,
        fun i ↦ a0 i ⬝ᵥ x - b0 i + ρ i, fun i ↦ a0 i ⬝ᵥ x - b0 i - δ i⟩
    have hp₁ : p₁ ∈ S₁ := ⟨hx, hsup0, hiff.2.1.mpr hδ0,
      fun i ↦ (hiff.2.2.1 i).mpr (hρ i), fun i ↦ (hiff.2.2.2 i).mpr (hδ i)⟩
    have hle₁ : sInf (f₁ '' S₁) ≤ f₁ p₁ := sInf_le ⟨p₁, hp₁, rfl⟩
    refine hle₁.trans (EReal.coe_le_coe_iff.mpr ?_)
    dsimp [f₁, p₁]
    nlinarith [mul_le_mul_of_nonneg_left hsup0 hα]
  · rw [le_sInf_iff]
    rintro _ ⟨⟨s, x, qBar0, qUnder0, qBar, qUnder⟩, ⟨hx, hqBar0, hqUnder0, hqBar, hqUnder⟩, rfl⟩
    let s0 : ℝ := sSup ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ x) '' (K0 s).unitSlice)
    let i0 : ℝ := sInf ((fun u : EuclideanSpace ℝ q0 ↦ (c0 + C *ᵥ u.ofLp) ⬝ᵥ x) '' (K0 s).unitSlice)
    let sr : m → ℝ := fun i ↦ sSup ((fun u : EuclideanSpace ℝ q ↦
        (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ x - (b0 i + b i ⬝ᵥ u.ofLp)) '' (K s i).unitSlice)
    let ir : m → ℝ := fun i ↦ sInf ((fun u : EuclideanSpace ℝ q ↦
        (a0 i + A i *ᵥ u.ofLp) ⬝ᵥ x - (b0 i + b i ⬝ᵥ u.ofLp)) '' (K s i).unitSlice)
    let ρ0 : ℝ := s0 - c0 ⬝ᵥ x
    let δ0 : ℝ := c0 ⬝ᵥ x - i0
    let ρ : m → ℝ := fun i ↦ sr i - (a0 i ⬝ᵥ x - b0 i)
    let δ : m → ℝ := fun i ↦ (a0 i ⬝ᵥ x - b0 i) - ir i
    have hiff := thm_predictability_constraints_iff (hsal0 s) (hzero0 s) (hne0 s)
      (hsal s) (hzero s) (hne s) c0 C a0 A b0 b x ρ0 δ0 ρ δ
    have hi0_le_s0 : i0 ≤ s0 := by
      obtain ⟨u₀, hu₀⟩ := hne0 s
      have hcomp0 : IsCompact (K0 s).unitSlice :=
        (ProperCone.isCompact_unitSlice_iff_hasTrivialZeroSlice (hne0 s)).mpr (hzero0 s)
      have hcont0 := continuous_affine_obj c0 C x
      exact (csInf_le (hcomp0.image hcont0).bddBelow ⟨u₀, hu₀, rfl⟩).trans
        (le_csSup (hcomp0.image hcont0).bddAbove ⟨u₀, hu₀, rfl⟩)
    have hir_le_sr : ∀ i, ir i ≤ sr i := fun i ↦ by
      obtain ⟨u₀, hu₀⟩ := hne s i
      have hcomp : IsCompact (K s i).unitSlice :=
        (ProperCone.isCompact_unitSlice_iff_hasTrivialZeroSlice (hne s i)).mpr (hzero s i)
      have hcont := continuous_affine_row (a0 i) (A i) (b0 i) (b i) x
      exact (csInf_le (hcomp.image hcont).bddBelow ⟨u₀, hu₀, rfl⟩).trans
        (le_csSup (hcomp.image hcont).bddAbove ⟨u₀, hu₀, rfl⟩)
    let p₂ : σ × (n → ℝ) × ℝ × ℝ × (m → ℝ) × (m → ℝ) := ⟨s, x, ρ0, δ0, ρ, δ⟩
    have hp₂ : p₂ ∈ S₂ :=
      ⟨hx, hiff.1.mp (by dsimp [ρ0, s0]; linarith), hiff.2.1.mp (by dsimp [δ0, i0]; linarith),
        fun i ↦ (hiff.2.2.1 i).mp (by dsimp [ρ, sr]; linarith),
        fun i ↦ (hiff.2.2.2 i).mp (by dsimp [δ, ir]; linarith)⟩
    have hle₂ : sInf (f₂ '' S₂) ≤ f₂ p₂ := sInf_le ⟨p₂, hp₂, rfl⟩
    refine hle₂.trans (EReal.coe_le_coe_iff.mpr ?_)
    have h0 : c0 ⬝ᵥ x + ρ0 = s0 := by dsimp [ρ0]; ring
    have h0' : c0 ⬝ᵥ x - δ0 = i0 := by dsimp [δ0]; ring
    have hr : ∀ i, a0 i ⬝ᵥ x - b0 i + ρ i = sr i := fun i ↦ by dsimp [ρ]; ring
    have hr' : ∀ i, a0 i ⬝ᵥ x - b0 i - δ i = ir i := fun i ↦ by dsimp [δ]; ring
    dsimp [f₂, p₂]
    rw [h0, h0']
    have hβ0_le : β0 s0 i0 ≤ β0 qBar0 qUnder0 := hβ0 s0 qBar0 i0 qUnder0 hi0_le_s0 hqBar0 hqUnder0
    have hsum_le : ∑ i : m, β i (a0 i ⬝ᵥ x - b0 i + ρ i) (a0 i ⬝ᵥ x - b0 i - δ i) ≤
        ∑ i : m, β i (qBar i) (qUnder i) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [hr i, hr' i]
        exact hβ i (sr i) (qBar i) (ir i) (qUnder i) (hir_le_sr i) (hqBar i) (hqUnder i)
    linarith

end Predictability

/-! ### Section 3.3.1: Best-case performance and Theorem 7 -/

section BestCase
variable {σ n ι q q_b : Type*} [Fintype n] [Fintype q]

/-- **Best-case column-wise feasible-set equivalence**: under column-wise uncertainty with compact
conic unit slices `(K i).unitSlice` and nonnegative `x ≥ 0`, the bilinear best-case epigraphical
constraint `∃ v_i ∈ U_i, v_rhs ∈ U_rhs, ∑ x_i aBar_i(v_i) - bBar(v_rhs) ≤ qUnder` is equivalent to
the conic perspective constraint `∃ w_i, (x_i, w_i) ∈ K_i, v_rhs ∈ U_rhs,
∑ (x_i aBar0_i + ABar_i w_i) - bBar(v_rhs) ≤ qUnder`. -/
theorem thm_bcReformulation_feasible_iff
    {K : n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q))}
    (hsal : ∀ i, (K i).IsSalient) (hzero : ∀ i, (K i).HasTrivialZeroSlice)
    (hne : ∀ i, (K i).unitSlice.Nonempty)
    (U_rhs : Set (EuclideanSpace ℝ q_b))
    (aBar0 : n → ι → ℝ) (ABar : n → Matrix ι q ℝ) (bBar : EuclideanSpace ℝ q_b → ι → ℝ)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (qUnder : ι → ℝ) :
    (∃ (v : n → EuclideanSpace ℝ q) (v_rhs : EuclideanSpace ℝ q_b),
        (∀ i, v i ∈ (K i).unitSlice) ∧ v_rhs ∈ U_rhs ∧
        ∀ k : ι, (∑ i, x i • (aBar0 i + ABar i *ᵥ (v i).ofLp)) k - bBar v_rhs k ≤ qUnder k) ↔
      (∃ (w : n → EuclideanSpace ℝ q) (v_rhs : EuclideanSpace ℝ q_b),
        (∀ i, WithLp.toLp 2 (x i, w i) ∈ K i) ∧ v_rhs ∈ U_rhs ∧
        ∀ k : ι, (∑ i, (x i • aBar0 i + ABar i *ᵥ (w i).ofLp)) k - bBar v_rhs k ≤ qUnder k) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, v_rhs, hv, hvrhs, hineq⟩
    refine ⟨fun i ↦ x i • v i, v_rhs, fun i ↦ ?_, hvrhs, fun k ↦ ?_⟩
    · exact (ProperCone.mem_iff_exists_unitSlice_of_isSalient_of_hasTrivialZeroSlice
        (hsal i) (hzero i) (hne i)).mpr ⟨x i, v i, hx i, hv i, rfl⟩
    · convert hineq k using 2
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_smul,
        Matrix.mulVec_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rintro ⟨w, v_rhs, hw, hvrhs, hineq⟩
    have hex : ∀ i : n, ∃ v : EuclideanSpace ℝ q, v ∈ (K i).unitSlice ∧ w i = x i • v := fun i ↦ by
      obtain ⟨yi, vi, _, hvi, heq⟩ :=
        (ProperCone.mem_iff_exists_unitSlice_of_isSalient_of_hasTrivialZeroSlice
          (hsal i) (hzero i) (hne i)).mp (hw i)
      have hxy : x i = yi := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ q) ↦ z.fst) heq
      have hws : w i = yi • vi := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ q) ↦ z.snd) heq
      exact ⟨vi, hvi, hxy ▸ hws⟩
    choose v hv hwv using hex
    refine ⟨v, v_rhs, hv, hvrhs, fun k ↦ ?_⟩
    convert hineq k using 2
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hwv i, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- **Best-case conic reformulation**: under column-wise uncertainty with compact
salient conic unit slices and `Ropt s ⊆ ℝ^n_+`, `(BCP-UPP)` and its conic perspective reformulation
have identical optimal values in `EReal` for every objective function `obj s x qUnder`. -/
theorem thm_bcReformulation
    (K : σ → n → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ q)))
    (hsal : ∀ s i, (K s i).IsSalient) (hzero : ∀ s i, (K s i).HasTrivialZeroSlice)
    (hne : ∀ s i, (K s i).unitSlice.Nonempty)
    (U_rhs : σ → Set (EuclideanSpace ℝ q_b))
    (Ropt : σ → Set (n → ℝ)) (hRopt_nn : ∀ s, ∀ x ∈ Ropt s, ∀ i, 0 ≤ x i)
    (aBar0 : n → ι → ℝ) (ABar : n → Matrix ι q ℝ) (bBar : EuclideanSpace ℝ q_b → ι → ℝ)
    (obj : σ → (n → ℝ) → (ι → ℝ) → ℝ) :
    sInf ((fun p : σ × (n → ℝ) × (ι → ℝ) × (n → EuclideanSpace ℝ q) × EuclideanSpace ℝ q_b ↦
        (obj p.1 p.2.1 p.2.2.1 : EReal)) ''
      {p | p.2.1 ∈ Ropt p.1 ∧ (∀ i, p.2.2.2.1 i ∈ (K p.1 i).unitSlice) ∧
        p.2.2.2.2 ∈ U_rhs p.1 ∧
        ∀ k : ι, (∑ i, p.2.1 i • (aBar0 i + ABar i *ᵥ (p.2.2.2.1 i).ofLp)) k -
          bBar p.2.2.2.2 k ≤ p.2.2.1 k}) =
    sInf ((fun p : σ × (n → ℝ) × (ι → ℝ) × (n → EuclideanSpace ℝ q) × EuclideanSpace ℝ q_b ↦
        (obj p.1 p.2.1 p.2.2.1 : EReal)) ''
      {p | p.2.1 ∈ Ropt p.1 ∧ (∀ i, WithLp.toLp 2 (p.2.1 i, p.2.2.2.1 i) ∈ K p.1 i) ∧
        p.2.2.2.2 ∈ U_rhs p.1 ∧
        ∀ k : ι, (∑ i, (p.2.1 i • aBar0 i + ABar i *ᵥ (p.2.2.2.1 i).ofLp)) k -
          bBar p.2.2.2.2 k ≤ p.2.2.1 k}) := by
  congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, x, qUnder, v, v_rhs⟩, ⟨hx, hv, hvrhs, hineq⟩, rfl⟩
    obtain ⟨w, v_rhs', hw, hvrhs', hineq'⟩ :=
      (thm_bcReformulation_feasible_iff (hsal s) (hzero s) (hne s) (U_rhs s) aBar0 ABar bBar
        (hRopt_nn s x hx) qUnder).mp ⟨v, v_rhs, hv, hvrhs, hineq⟩
    exact ⟨⟨s, x, qUnder, w, v_rhs'⟩, ⟨hx, hw, hvrhs', hineq'⟩, rfl⟩
  · rintro ⟨⟨s, x, qUnder, w, v_rhs⟩, ⟨hx, hw, hvrhs, hineq⟩, rfl⟩
    obtain ⟨v, v_rhs', hv, hvrhs', hineq'⟩ :=
      (thm_bcReformulation_feasible_iff (hsal s) (hzero s) (hne s) (U_rhs s) aBar0 ABar bBar
        (hRopt_nn s x hx) qUnder).mpr ⟨w, v_rhs, hw, hvrhs, hineq⟩
    exact ⟨⟨s, x, qUnder, v, v_rhs'⟩, ⟨hx, hv, hvrhs', hineq'⟩, rfl⟩

end BestCase

/-! ### Concrete intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Concrete `Fin 2` second-order-cone witness simultaneously satisfying all hypotheses of
`thm_predictability` and `thm_bcReformulation`. -/
theorem exists_predictability_bestCase_nonvacuity_witness :
    let K : Fin 2 → ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
      fun _ ↦ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))
    let aBar0 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let ABar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x : Fin 2 → ℝ := ![1, 1]
    (∀ i, (K i).IsSalient ∧ (K i).HasTrivialZeroSlice ∧ (K i).unitSlice.Nonempty) ∧
    (∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (v_rhs : EuclideanSpace ℝ (Fin 1)),
      (∀ i, WithLp.toLp 2 (x i, w i) ∈ K i) ∧ v_rhs ∈ Set.univ ∧
      ∀ k : Fin 2, (∑ i, (x i • aBar0 i + ABar i *ᵥ (w i).ofLp)) k - 0 ≤ (1 : ℝ)) := by
  intro K aBar0 ABar x
  refine ⟨fun i ↦ ⟨ProperCone.isSalient_secondOrderCone,
      ProperCone.hasTrivialZeroSlice_secondOrderCone _, ⟨0, by simp [K]⟩⟩, ?_⟩
  refine ⟨fun _ ↦ 0, 0, fun i ↦ ?_, Set.mem_univ _, fun k ↦ ?_⟩
  · rw [ProperCone.mem_secondOrderCone_iff]; fin_cases i <;> simp [x]
  · fin_cases k <;> simp [Fin.sum_univ_two, x, aBar0, ABar]

end NonVacuityWitness

end Papers.arxiv_2011_14875
