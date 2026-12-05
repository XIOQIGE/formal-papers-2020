module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayoung Choi, Seonguk Yoo, "Any multi-index
   sequence has an interpolating measure", arXiv:2012.07258, https://arxiv.org/abs/2012.07258.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_07258.Definitions

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Consistency, Minimal Atomic Support Bounds, and Invertible Moment Matrices

Formalizes Section 2.1 of Hayoung Choi and Seonguk Yoo, *Any multi-index sequence has an
interpolating measure* (`arXiv:2012.07258`), together with repaired finite-support cardinality
bounds and a counterexample to the paper's general-dimension atomicity bound.

## Main declarations

- `Papers.«arxiv-2012.07258».rieszLinear_exists_atomic_iff_isVConsistent`:
  $V$-consistency characterization of linear functionals on polynomials of degree at most $2n$ as
  finite atomic evaluation combinations supported in $V$.
- `Papers.«arxiv-2012.07258».isSeqVConsistent_iff_exists_atomic`:
  truncated-sequence characterization in terms of finitely atomic interpolating signed measures
  supported in $V$.
- `Papers.«arxiv-2012.07258».isVConsistent_univ`,
  `Papers.«arxiv-2012.07258».isSeqVConsistent_univ`,
  `Papers.«arxiv-2012.07258».momentVariety_eq_univ_of_invertible`,
  `Papers.«arxiv-2012.07258».momentVariety_eq_univ_of_det_ne_zero`,
  `Papers.«arxiv-2012.07258».isSeqVConsistent_univ_of_isUnit_momentMatrix`,
  `Papers.«arxiv-2012.07258».exists_atomic_interpolating_of_isUnit_momentMatrix`:
  invertible moment matrices have variety $\mathbb{R}^d$, are consistent, and admit finitely
  atomic interpolating signed measures.
- `Papers.«arxiv-2012.07258».exists_pos_atomic_representing_card_le_choose`,
  `Papers.«arxiv-2012.07258».exists_signedAtomicMeasure_card_le_choose`,
  `Papers.«arxiv-2012.07258».exists_jordan_signedAtomicMeasure_card_le_choose`,
  `Papers.«arxiv-2012.07258».exists_jordan_signedAtomicMeasure_card_le_two_mul_choose`,
  `Papers.«arxiv-2012.07258».exists_signedAtomicMeasure_card_le_dim_two_mul_fin_two`:
  Carathéodory support reduction for nonnegative atomic representing measures and linear-algebraic
  support reduction for signed interpolating measures (dimension $\binom{2n + d}{d}$, specializing
  to $(2n + 1)(n + 1) \le (2n + 1)(2n + 2)$ when $d = 2$).
- `Papers.«arxiv-2012.07258».erratum1Atoms`, `Papers.«arxiv-2012.07258».erratum1Seq`,
  `Papers.«arxiv-2012.07258».erratum1Seq_zero_ne_zero`,
  `Papers.«arxiv-2012.07258».erratum1Seq_momentMatrix_isUnit`,
  `Papers.«arxiv-2012.07258».erratum1Seq_isSeqVConsistent`,
  `Papers.«arxiv-2012.07258».erratum1_no_le_twelve_atomic_interpolating`,
  `Papers.«arxiv-2012.07258».erratum1_no_finite_support_le_twelve_interpolating`:
  $d = 12, n = 1$ counterexample with $\beta_0 = 13 \neq 0$ and invertible $13 \times 13$ moment
  matrix refuting the general-dimension $(2n + 1)(2n + 2)$ atomicity bound.

## Source correspondence

Corresponds to `main.tex` (Section 2.1, lines 359–412):
- Curto–Fialkow–Möller consistency lemma: `rieszLinear_exists_atomic_iff_isVConsistent`,
  `isSeqVConsistent_iff_exists_atomic`.
- Invertible moment matrix variety and consistency: `isVConsistent_univ`,
  `isSeqVConsistent_univ`, `momentVariety_eq_univ_of_invertible`,
  `momentVariety_eq_univ_of_det_ne_zero`, `seqVariety_eq_univ_of_isUnit_momentMatrix`,
  `isSeqVConsistent_seqVariety_of_isUnit_momentMatrix`,
  `isSeqVConsistent_univ_of_isUnit_momentMatrix`,
  `exists_atomic_interpolating_of_isUnit_momentMatrix`,
  `exists_atomic_interpolating_of_det_ne_zero`.
- Minimal atomic cardinality bounds (repaired general-dimension bound and $d = 2$ specialization):
  `exists_pos_atomic_representing_card_le_choose`,
  `exists_signedAtomicMeasure_card_le_choose_of_isInterpolating`,
  `exists_signedAtomicMeasure_card_le_choose`,
  `exists_jordan_signedAtomicMeasure_card_le_choose`,
  `exists_jordan_signedAtomicMeasure_card_le_two_mul_choose`,
  `exists_signedAtomicMeasure_card_le_fin_two`,
  `exists_signedAtomicMeasure_card_le_dim_two_mul_fin_two`.

## Formalization notes

- Section 2.1, Proposition (lines 401–411): states that a minimal interpolating measure for a
  consistent moment matrix $M_d(n)$ is at most $(2n + 1)(2n + 2)$-atomic, writing
  $2(\dim \mathcal{P}_{2n}) = (2n + 1)(2n + 2)$ on line 410. That dimension formula holds only for
  $d = 2$ (where $\dim \mathcal{P}_{2n}^{(2)} = \binom{2n + 2}{2} = (2n + 1)(n + 1)$). For $d = 12$
  and $n = 1$, $(2n + 1)(2n + 2) = 12$, whereas `erratum1Seq` satisfies $\beta_0 = 13 \neq 0$, has
  an invertible moment matrix of rank $13$, is consistent on $\mathcal{V}_\beta = \mathbb{R}^{12}$,
  and admits no interpolating signed measure supported on $\le 12$ atoms.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2012_07258

/-! ### Dimension and linear-map helpers -/

section Helpers

/-- The number of multi-indices of total degree at most `m` in `d` variables is
`Nat.choose (m + d) d`. -/
theorem card_truncatedIndex (d m : ℕ) :
    Fintype.card (TruncatedIndex d m) = Nat.choose (m + d) d := by
  rw [Optimization.SumOfSquares.card_boundedDegreeIndex, Fintype.card_fin]

private noncomputable def vecToPolyLin (d m : ℕ) :
    (TruncatedIndex d m → ℝ) →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun := vecToPoly
  map_add' := vecToPoly_add
  map_smul' := vecToPoly_smul

private lemma vecToPolyLin_apply (d m : ℕ) (v : TruncatedIndex d m → ℝ) :
    vecToPolyLin d m v = vecToPoly v := rfl

private noncomputable def evalDual (d m : ℕ) (x : Fin d → ℝ) :
    Module.Dual ℝ (TruncatedIndex d m → ℝ) where
  toFun v := dotProduct v (pointVec m x)
  map_add' u v := add_dotProduct u v (pointVec m x)
  map_smul' c v := smul_dotProduct c v (pointVec m x)

private lemma evalDual_apply (d m : ℕ) (x : Fin d → ℝ) (v : TruncatedIndex d m → ℝ) :
    evalDual d m x v = MvPolynomial.eval x (vecToPoly v) := by
  change dotProduct v (pointVec m x) = MvPolynomial.eval x (vecToPoly v)
  exact dotProduct_vecToPoly v x

private lemma evalDual_polyToVec {d m : ℕ} (x : Fin d → ℝ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ m) :
    evalDual d m x (polyToVec m p) = MvPolynomial.eval x p := by
  rw [evalDual_apply, vecToPoly_polyToVec_of_totalDegree_le hp]

private lemma rank_sum_smul_vecMulVec_le {α β : Type*} [Fintype β] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (a : ι → α → ℝ) (b : ι → β → ℝ) :
    (∑ k ∈ s, c k • Matrix.vecMulVec (a k) (b k)).rank ≤ s.card := by
  classical
  let P : Matrix α {k // k ∈ s} ℝ := Matrix.of fun i k ↦ c k.1 * a k.1 i
  let Q : Matrix {k // k ∈ s} β ℝ := Matrix.of fun k j ↦ b k.1 j
  have hfac : (∑ k ∈ s, c k • Matrix.vecMulVec (a k) (b k)) = P * Q := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.mul_apply, P, Q, Matrix.of_apply, mul_assoc]
    exact (Finset.sum_coe_sort s fun k ↦ c k * (a k i * b k j)).symm
  rw [hfac]
  exact (Matrix.rank_mul_le_left P Q).trans
    (P.rank_le_card_width.trans_eq (Fintype.card_coe s))

private lemma rank_fintype_sum_smul_vecMulVec_le {α β : Type*} [Fintype β] {ι : Type*}
    [Fintype ι] (c : ι → ℝ) (a : ι → α → ℝ) (b : ι → β → ℝ) :
    (∑ k : ι, c k • Matrix.vecMulVec (a k) (b k)).rank ≤ Fintype.card ι :=
  (rank_sum_smul_vecMulVec_le Finset.univ c a b).trans_eq Finset.card_univ

end Helpers

/-! ### V-consistency characterization (Curto–Fialkow–Möller lemma) -/

section ConsistencyCharacterization

private theorem exists_atomic_le_choose_of_isVConsistent {d n : ℕ}
    {L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ} {V : Set (Fin d → ℝ)} (hcons : IsVConsistent n V L) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
      ℓ ≤ Nat.choose (2 * n + d) d ∧ Function.Injective w ∧
        (∀ k, α k ≠ 0) ∧ (∀ k, w k ∈ V) ∧
        ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 * n →
          L p = ∑ k : Fin ℓ, α k * MvPolynomial.eval (w k) p := by
  classical
  let E := TruncatedIndex d (2 * n) → ℝ
  let K : Module.Dual ℝ E := L.comp (vecToPolyLin d (2 * n))
  let evalFam : ↥V → Module.Dual ℝ E := fun x ↦ evalDual d (2 * n) x.1
  have hker : ⨅ x : ↥V, LinearMap.ker (evalFam x) ≤ LinearMap.ker K := by
    intro v hv
    rw [Submodule.mem_iInf] at hv
    rw [LinearMap.mem_ker]
    refine isVConsistent_iff.mp hcons (vecToPoly v) (vecToPoly_totalDegree_le v) fun x hx ↦ ?_
    have hvx := hv ⟨x, hx⟩
    rw [LinearMap.mem_ker] at hvx
    change evalDual d (2 * n) x v = 0 at hvx
    rwa [evalDual_apply] at hvx
  have hmem : K ∈ Submodule.span ℝ (Set.range evalFam) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker hker
  obtain ⟨c, hc_card, hc_sub, hc_sum⟩ :=
    Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hmem
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range evalFam)) ≤
      Nat.choose (2 * n + d) d := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range evalFam))
        ≤ Module.finrank ℝ (Module.Dual ℝ E) := Submodule.finrank_le _
      _ = Module.finrank ℝ E := Subspace.dual_finrank_eq
      _ = Fintype.card (TruncatedIndex d (2 * n)) := Module.finrank_fintype_fun_eq_card ℝ
      _ = Nat.choose (2 * n + d) d := card_truncatedIndex d (2 * n)
  let ℓ := c.support.card
  let e : Fin ℓ ≃ c.support := (Finset.equivFin c.support).symm
  have hx_exists : ∀ k : Fin ℓ, ∃ x : ↥V, evalFam x = (e k).1 := fun k ↦
    hc_sub (Finset.mem_coe.mpr (e k).2)
  let xPick : Fin ℓ → ↥V := fun k ↦ Classical.choose (hx_exists k)
  have hxPick_spec : ∀ k : Fin ℓ, evalFam (xPick k) = (e k).1 :=
    fun k ↦ Classical.choose_spec (hx_exists k)
  let α : Fin ℓ → ℝ := fun k ↦ c (e k).1
  let w : Fin ℓ → Fin d → ℝ := fun k ↦ (xPick k).1
  refine ⟨ℓ, α, w, hc_card.trans hfin_span, ?_, ?_, fun k ↦ (xPick k).2, fun p hp ↦ ?_⟩
  · intro k₁ k₂ hw
    have hx_eq : xPick k₁ = xPick k₂ := Subtype.ext hw
    have he_eq : (e k₁).1 = (e k₂).1 := by
      rw [← hxPick_spec k₁, ← hxPick_spec k₂, hx_eq]
    exact e.injective (Subtype.ext he_eq)
  · intro k
    exact Finsupp.mem_support_iff.mp (e k).2
  · have hp_rec : L p = K (polyToVec (2 * n) p) := by
      change L p = L (vecToPoly (polyToVec (2 * n) p))
      rw [vecToPoly_polyToVec_of_totalDegree_le hp]
    rw [hp_rec, ← hc_sum, Finsupp.sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort c.support, Fintype.sum_equiv e.symm _
      (fun k ↦ α k * MvPolynomial.eval (w k) p) fun f ↦ ?_]
    have hke : e (e.symm f) = f := e.apply_symm_apply f
    have hfx : (f : Module.Dual ℝ E) = evalFam (xPick (e.symm f)) := by
      rw [hxPick_spec (e.symm f), hke]
    simp only [α, w, hke, hfx, evalFam, evalDual_polyToVec _ hp]

/-- **Consistency Characterization of Linear Functionals**: a linear functional `L` on
`MvPolynomial (Fin d) ℝ` agrees on polynomials of degree at most `2 * n` with a finite linear
combination of point evaluations in `V` if and only if `L` is `V`-consistent at order `2 * n`. -/
theorem rieszLinear_exists_atomic_iff_isVConsistent (d n : ℕ)
    (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (V : Set (Fin d → ℝ)) :
    (∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
      (∀ k, w k ∈ V) ∧
        ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 * n →
          L p = ∑ k : Fin ℓ, α k * MvPolynomial.eval (w k) p) ↔
      IsVConsistent n V L := by
  constructor
  · rintro ⟨ℓ, α, w, hw, hL⟩
    rw [isVConsistent_iff]
    intro p hp hpV
    rw [hL p hp]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hpV (w k) (hw k), mul_zero]
  · intro hcons
    obtain ⟨ℓ, α, w, -, -, -, hw, hL⟩ := exists_atomic_le_choose_of_isVConsistent hcons
    exact ⟨ℓ, α, w, hw, hL⟩

/-- A truncated sequence `β : TruncatedSeq d (2 * n)` is `V`-consistent if and only if it admits
a finitely atomic signed interpolating measure `signedAtomicMeasure α w` supported in `V`. -/
theorem isSeqVConsistent_iff_exists_atomic {d n : ℕ}
    (V : Set (Fin d → ℝ)) (β : TruncatedSeq d (2 * n)) :
    IsSeqVConsistent V β ↔
      ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
        (∀ k, w k ∈ V) ∧ IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  rw [isSeqVConsistent_iff, ← rieszLinear_exists_atomic_iff_isVConsistent d n (rieszFunctional β) V]
  refine exists₃_congr fun ℓ α w ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hL
    rw [isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
    intro i
    have hdeg : (MvPolynomial.monomial i.1 (1 : ℝ)).totalDegree ≤ 2 * n :=
      (MvPolynomial.totalDegree_monomial_le i.1 1).trans i.2
    have hi := (hL (MvPolynomial.monomial i.1 (1 : ℝ)) hdeg).symm
    rw [rieszFunctional_monomial] at hi
    simpa only [← monomialEval_eq_eval_monomial] using hi
  · intro hμ p hp
    rw [(rieszFunctional_eq_integral_of_isInterpolatingMeasure hμ hp).2,
      integral_signedAtomicMeasure]

end ConsistencyCharacterization

/-! ### Invertible moment matrices and universal consistency -/

section InvertibleConsistency

/-- Every linear functional on `MvPolynomial (Fin d) ℝ` is `Set.univ`-consistent at every order
`2 * n`, because only the zero polynomial vanishes on all of `Fin d → ℝ`. -/
theorem isVConsistent_univ (d n : ℕ) (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) :
    IsVConsistent n Set.univ L := by
  rw [isVConsistent_iff]
  intro p _ hp
  have hp0 : p = 0 := MvPolynomial.funext fun x ↦ by
    simpa only [map_zero] using hp x (Set.mem_univ x)
  rw [hp0, map_zero]

/-- Every truncated moment sequence `β : TruncatedSeq d (2 * n)` is `Set.univ`-consistent. -/
theorem isSeqVConsistent_univ (d n : ℕ) (β : TruncatedSeq d (2 * n)) :
    IsSeqVConsistent Set.univ β :=
  isSeqVConsistent_iff.mpr (isVConsistent_univ d n (rieszFunctional β))

/-- If `M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ` has trivial kernel, then
`momentVariety M = Set.univ`. -/
theorem momentVariety_eq_univ_of_ker_eq_bot {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ}
    (hker : LinearMap.ker M.mulVecLin = ⊥) :
    momentVariety M = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ mem_momentVariety_iff_ker.mpr fun v hv ↦ ?_
  rw [hker, Submodule.mem_bot] at hv
  simp [hv]

/-- If `M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ` is invertible (`IsUnit M`), then
its algebraic variety `momentVariety M` is all of `Fin d → ℝ`. -/
theorem momentVariety_eq_univ_of_invertible {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : IsUnit M) :
    momentVariety M = Set.univ := by
  refine momentVariety_eq_univ_of_ker_eq_bot ?_
  rw [Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  exact Matrix.mulVec_injective_of_isUnit hM (hv.trans (Matrix.mulVec_zero M).symm)

/-- If `(M.det : ℝ) ≠ 0`, then `momentVariety M = Set.univ`. -/
theorem momentVariety_eq_univ_of_det_ne_zero {d n : ℕ}
    {M : Matrix (TruncatedIndex d n) (TruncatedIndex d n) ℝ} (hM : M.det ≠ 0) :
    momentVariety M = Set.univ :=
  momentVariety_eq_univ_of_invertible ((Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hM))

/-- If `IsUnit (momentMatrix β)`, then `seqVariety β = Set.univ`. -/
theorem seqVariety_eq_univ_of_isUnit_momentMatrix {d n : ℕ} {β : TruncatedSeq d (2 * n)}
    (hM : IsUnit (momentMatrix β)) : seqVariety β = Set.univ :=
  momentVariety_eq_univ_of_invertible hM

/-- If `IsUnit (momentMatrix β)`, then `β` is `seqVariety β`-consistent. -/
theorem isSeqVConsistent_seqVariety_of_isUnit_momentMatrix {d n : ℕ}
    {β : TruncatedSeq d (2 * n)} (hM : IsUnit (momentMatrix β)) :
    IsSeqVConsistent (seqVariety β) β := by
  rw [seqVariety_eq_univ_of_isUnit_momentMatrix hM]
  exact isSeqVConsistent_univ d n β

/-- If `IsUnit (momentMatrix β)` (equivalently `(momentMatrix β).det ≠ 0`), then
`seqVariety β = Set.univ` and `β` is `Set.univ`-consistent. -/
theorem isSeqVConsistent_univ_of_isUnit_momentMatrix {d n : ℕ}
    {β : TruncatedSeq d (2 * n)} (hM : IsUnit (momentMatrix β)) :
    seqVariety β = Set.univ ∧ IsSeqVConsistent Set.univ β :=
  ⟨seqVariety_eq_univ_of_isUnit_momentMatrix hM, isSeqVConsistent_univ d n β⟩

/-- Any truncated sequence with invertible moment matrix (`IsUnit (momentMatrix β)`) admits a
finitely atomic interpolating signed measure. -/
theorem exists_atomic_interpolating_of_isUnit_momentMatrix {d n : ℕ}
    {β : TruncatedSeq d (2 * n)} (hM : IsUnit (momentMatrix β)) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
      IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  obtain ⟨ℓ, α, w, -, hμ⟩ :=
    (isSeqVConsistent_iff_exists_atomic (seqVariety β) β).mp
      (isSeqVConsistent_seqVariety_of_isUnit_momentMatrix hM)
  exact ⟨ℓ, α, w, hμ⟩

/-- Determinant form: if `(momentMatrix β).det ≠ 0`, then `seqVariety β = Set.univ`, `β` is
`seqVariety β`-consistent, and `β` admits a finitely atomic interpolating signed measure. -/
theorem exists_atomic_interpolating_of_det_ne_zero {d n : ℕ}
    {β : TruncatedSeq d (2 * n)} (hdet : (momentMatrix β).det ≠ 0) :
    seqVariety β = Set.univ ∧ IsSeqVConsistent (seqVariety β) β ∧
      ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
        IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  have hM : IsUnit (momentMatrix β) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  exact ⟨seqVariety_eq_univ_of_isUnit_momentMatrix hM,
    isSeqVConsistent_seqVariety_of_isUnit_momentMatrix hM,
    exists_atomic_interpolating_of_isUnit_momentMatrix hM⟩

end InvertibleConsistency

/-! ### Minimal atomic support bounds (Carathéodory and linear reduction) -/

section SupportBounds

private lemma linearIndependent_of_affineIndependent_of_eval_eq_one
    {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {u : ι → E} (φ : E →ₗ[ℝ] ℝ) (hu_aff : AffineIndependent ℝ u) (hu_one : ∀ j, φ (u j) = 1) :
    LinearIndependent ℝ u := by
  refine linearIndependent_iff'.mpr fun s g hg j hj ↦ ?_
  have hsum : ∑ i ∈ s, g i = 0 := by
    have hφ := congrArg φ hg
    simp only [map_sum, map_smul, smul_eq_mul, hu_one, mul_one, map_zero] at hφ
    exact hφ
  exact hu_aff.eq_zero_of_sum_eq_zero hsum hg j hj

/-- **Carathéodory Support Reduction for Positive Representing Measures**: any finitely atomic
nonnegative `K`-representing measure for `β : TruncatedSeq d (2 * n)` can be reduced to at most
`Nat.choose (2 * n + d) d` distinct atoms in `K` with strictly positive weights. -/
theorem exists_pos_atomic_representing_card_le_choose {d n : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (Fin d → ℝ)} {β : TruncatedSeq d (2 * n)} {c : ι → ℝ} {w : ι → Fin d → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hw : ∀ k, 0 < c k → w k ∈ K)
    (hrep : IsRepresentingMeasure K β (MeasureTheory.weightedDiracSum w c)) :
    ∃ (ℓ : ℕ) (c' : Fin ℓ → ℝ) (w' : Fin ℓ → Fin d → ℝ),
      ℓ ≤ Nat.choose (2 * n + d) d ∧ Function.Injective w' ∧
        (∀ k, 0 < c' k) ∧ (∀ k, w' k ∈ K) ∧
        IsRepresentingMeasure K β (MeasureTheory.weightedDiracSum w' c') := by
  classical
  have hβ_eval : ∀ i : TruncatedIndex d (2 * n),
      ∑ k : ι, c k * monomialEval d (w k) i.1 = β i := by
    intro i
    have hi := (isRepresentingMeasure_iff.mp hrep).2.2 i
    rwa [MeasureTheory.integral_weightedDiracSum_of_nonneg w hc] at hi
  let M : ℝ := ∑ k : ι, c k
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hc k
  by_cases hM0 : M = 0
  · have hc0 : ∀ k, c k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hc j).mp hM0 k (Finset.mem_univ k)
    have hβ0 : β = 0 := by
      ext i
      rw [← hβ_eval i]
      simp [hc0]
    refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, Function.injective_of_subsingleton _,
      fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩
    have hrep0 := isRepresentingMeasure_weightedDiracSum (d := d) (m := 2 * n)
      (K := K) (c := Fin.elim0) (w := Fin.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0)
    have hβ_zero :
        (fun i : TruncatedIndex d (2 * n) ↦
          ∑ k : Fin 0, (Fin.elim0 k : ℝ) * monomialEval d (Fin.elim0 k) i.1) = β := by
      ext i
      simp [hβ0]
    rwa [hβ_zero] at hrep0
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    let fPos : Finset ι := Finset.univ.filter fun k ↦ 0 < c k
    let ιPos := ↥fPos
    let S : Set (TruncatedIndex d (2 * n) → ℝ) :=
      Set.range fun k : ιPos ↦ pointVec (2 * n) (w k.1)
    have hβ_vec : β = ∑ k : ιPos, c k.1 • pointVec (2 * n) (w k.1) := by
      ext i
      rw [← hβ_eval i, Finset.sum_apply]
      have hsub : ∑ k : ι, c k * monomialEval d (w k) i.1 =
          ∑ k ∈ fPos, c k * monomialEval d (w k) i.1 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have hck0 : c k = 0 := le_antisymm (not_lt.mp (by simpa [fPos] using hk)) (hc k)
        simp [hck0]
      rw [hsub, ← Finset.sum_coe_sort fPos fun k ↦ c k * monomialEval d (w k) i.1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [smul_eq_mul]
    have hM_sub : ∑ k : ιPos, M⁻¹ * c k.1 = 1 := by
      rw [← Finset.mul_sum]
      have hsum_pos : ∑ k : ιPos, c k.1 = M := by
        rw [Finset.sum_coe_sort fPos c]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        exact le_antisymm (not_lt.mp (by simpa [fPos] using hk)) (hc k)
      rw [hsum_pos, inv_mul_cancel₀ hM_pos.ne']
    have hhull : M⁻¹ • β ∈ convexHull ℝ S := by
      refine mem_convexHull_of_exists_fintype (fun k : ιPos ↦ M⁻¹ * c k.1)
        (fun k : ιPos ↦ pointVec (2 * n) (w k.1))
        (fun k ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le) (hc k.1))
        hM_sub (fun k ↦ ⟨k, rfl⟩) ?_
      rw [hβ_vec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]
    obtain ⟨ι', hι'_fin, z, lam, hz_sub, hz_aff, hlam_pos, -, hlam_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hhull
    let φ₀ : (TruncatedIndex d (2 * n) → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj ⟨0, Nat.zero_le _⟩
    have hz_one : ∀ j : ι', φ₀ (z j) = 1 := fun j ↦ by
      obtain ⟨k, hk⟩ := hz_sub ⟨j, rfl⟩
      rw [← hk]
      simp [φ₀]
    have hz_li : LinearIndependent ℝ z :=
      linearIndependent_of_affineIndependent_of_eval_eq_one φ₀ hz_aff hz_one
    have hcard_le : Fintype.card ι' ≤ Nat.choose (2 * n + d) d := by
      calc Fintype.card ι'
          ≤ Module.finrank ℝ (TruncatedIndex d (2 * n) → ℝ) := hz_li.fintype_card_le_finrank
        _ = Fintype.card (TruncatedIndex d (2 * n)) := Module.finrank_fintype_fun_eq_card ℝ
        _ = Nat.choose (2 * n + d) d := card_truncatedIndex d (2 * n)
    let e : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
    let kPick : ι' → ιPos := fun j ↦ Classical.choose (hz_sub ⟨j, rfl⟩)
    have hkPick_spec : ∀ j : ι', pointVec (2 * n) (w (kPick j).1) = z j :=
      fun j ↦ Classical.choose_spec (hz_sub ⟨j, rfl⟩)
    let c' : Fin (Fintype.card ι') → ℝ := fun r ↦ M * lam (e r)
    let w' : Fin (Fintype.card ι') → Fin d → ℝ := fun r ↦ w (kPick (e r)).1
    refine ⟨Fintype.card ι', c', w', hcard_le, ?_, ?_, ?_, ?_⟩
    · intro r₁ r₂ hr
      dsimp [w'] at hr
      have hz_eq : z (e r₁) = z (e r₂) := by
        rw [← hkPick_spec (e r₁), ← hkPick_spec (e r₂), hr]
      exact e.injective (hz_li.injective hz_eq)
    · exact fun r ↦ mul_pos hM_pos (hlam_pos (e r))
    · exact fun r ↦ hw (kPick (e r)).1 (Finset.mem_filter.mp (kPick (e r)).2).2
    · have hβ_eq' : (fun i : TruncatedIndex d (2 * n) ↦
          ∑ r : Fin (Fintype.card ι'), c' r * monomialEval d (w' r) i.1) = β := by
        ext i
        have hβ_sum : β = ∑ j : ι', (M * lam j) • z j := by
          calc β = M • (M⁻¹ • β) := by rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
            _ = M • ∑ j : ι', lam j • z j := by rw [hlam_eq]
            _ = ∑ j : ι', (M * lam j) • z j := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ smul_smul M (lam j) (z j)
        conv_rhs => rw [hβ_sum]
        rw [Finset.sum_apply]
        exact Fintype.sum_equiv e (fun r ↦ c' r * monomialEval d (w' r) i.1)
          (fun j ↦ ((M * lam j) • z j) i) fun r ↦ by
            simp only [c', w', Pi.smul_apply, smul_eq_mul, ← hkPick_spec (e r), pointVec_apply]
      rw [← hβ_eq']
      exact isRepresentingMeasure_weightedDiracSum
        (fun r ↦ (mul_pos hM_pos (hlam_pos (e r))).le)
        (fun r _ ↦ hw (kPick (e r)).1 (Finset.mem_filter.mp (kPick (e r)).2).2)

/-- **Signed Atomic Support Reduction**: any finitely atomic signed interpolating measure for
`β : TruncatedSeq d (2 * n)` can be reduced to at most `Nat.choose (2 * n + d) d` distinct atoms
drawn from its support with nonzero weights. -/
theorem exists_signedAtomicMeasure_card_le_choose_of_isInterpolating {d n : ℕ} {ι : Type*}
    [Fintype ι] {β : TruncatedSeq d (2 * n)} {c : ι → ℝ} {w : ι → Fin d → ℝ}
    (hμ : IsInterpolatingMeasure β (signedAtomicMeasure c w)) :
    ∃ (ℓ : ℕ) (c' : Fin ℓ → ℝ) (w' : Fin ℓ → Fin d → ℝ),
      ℓ ≤ Nat.choose (2 * n + d) d ∧ Function.Injective w' ∧
        (∀ k, c' k ≠ 0) ∧ Set.range w' ⊆ Set.range w ∧
        IsInterpolatingMeasure β (signedAtomicMeasure c' w') := by
  classical
  let E := TruncatedIndex d (2 * n) → ℝ
  let ptFam : ι → E := fun k ↦ pointVec (2 * n) (w k)
  have hβ_mem : (β : E) ∈ Submodule.span ℝ (Set.range ptFam) := by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, ?_⟩
    ext i
    rw [Finset.sum_apply]
    simpa only [Pi.smul_apply, smul_eq_mul, ptFam, pointVec_apply] using
      isInterpolatingMeasure_signedAtomicMeasure_iff_eval.mp hμ i
  obtain ⟨a, ha_card, ha_sub, ha_sum⟩ :=
    Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hβ_mem
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range ptFam)) ≤
      Nat.choose (2 * n + d) d := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range ptFam))
        ≤ Module.finrank ℝ E := Submodule.finrank_le _
      _ = Fintype.card (TruncatedIndex d (2 * n)) := Module.finrank_fintype_fun_eq_card ℝ
      _ = Nat.choose (2 * n + d) d := card_truncatedIndex d (2 * n)
  let ℓ := a.support.card
  let e : Fin ℓ ≃ a.support := (Finset.equivFin a.support).symm
  have hk_exists : ∀ r : Fin ℓ, ∃ k : ι, ptFam k = (e r).1 := fun r ↦
    ha_sub (Finset.mem_coe.mpr (e r).2)
  let kPick : Fin ℓ → ι := fun r ↦ Classical.choose (hk_exists r)
  have hkPick_spec : ∀ r : Fin ℓ, ptFam (kPick r) = (e r).1 :=
    fun r ↦ Classical.choose_spec (hk_exists r)
  let c' : Fin ℓ → ℝ := fun r ↦ a (e r).1
  let w' : Fin ℓ → Fin d → ℝ := fun r ↦ w (kPick r)
  refine ⟨ℓ, c', w', ha_card.trans hfin_span, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ hr
    dsimp [w'] at hr
    have he_eq : (e r₁).1 = (e r₂).1 := by
      rw [← hkPick_spec r₁, ← hkPick_spec r₂]
      change pointVec (2 * n) (w (kPick r₁)) = pointVec (2 * n) (w (kPick r₂))
      rw [hr]
    exact e.injective (Subtype.ext he_eq)
  · intro r
    exact Finsupp.mem_support_iff.mp (e r).2
  · rintro _ ⟨r, rfl⟩
    exact ⟨kPick r, rfl⟩
  · rw [isInterpolatingMeasure_signedAtomicMeasure_iff_eval]
    intro i
    have hsum_i := congrFun ha_sum i
    rw [Finsupp.sum, Finset.sum_apply, ← Finset.sum_coe_sort a.support] at hsum_i
    rw [← hsum_i, Fintype.sum_equiv e.symm _ (fun r ↦ c' r * monomialEval d (w' r) i.1) fun v ↦ ?_]
    have hev : e (e.symm v) = v := e.apply_symm_apply v
    simp only [c', w', hev, Pi.smul_apply, smul_eq_mul]
    rw [← pointVec_apply (2 * n) (w (kPick (e.symm v))) i]
    change a v.1 * v.1 i = a v.1 * ptFam (kPick (e.symm v)) i
    rw [hkPick_spec (e.symm v), hev]

/-- **General-Dimension Minimal Atomic Bound**: every `V`-consistent sequence
`β : TruncatedSeq d (2 * n)` admits a finitely atomic interpolating signed measure supported on at
most `Nat.choose (2 * n + d) d` distinct points of `V` with nonzero weights. -/
theorem exists_signedAtomicMeasure_card_le_choose {d n : ℕ} {V : Set (Fin d → ℝ)}
    {β : TruncatedSeq d (2 * n)} (hβ : IsSeqVConsistent V β) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin d → ℝ),
      ℓ ≤ Nat.choose (2 * n + d) d ∧ Function.Injective w ∧
        (∀ k, α k ≠ 0) ∧ (∀ k, w k ∈ V) ∧
        IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  obtain ⟨ℓ₀, α₀, w₀, hw₀, hμ₀⟩ := (isSeqVConsistent_iff_exists_atomic V β).mp hβ
  obtain ⟨ℓ, α, w, hle, hinj, hne, hsub, hμ⟩ :=
    exists_signedAtomicMeasure_card_le_choose_of_isInterpolating hμ₀
  refine ⟨ℓ, α, w, hle, hinj, hne, fun k ↦ ?_, hμ⟩
  obtain ⟨j, hj⟩ := hsub ⟨k, rfl⟩
  rw [← hj]
  exact hw₀ j

private lemma toSignedMeasure_congr {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    μ₁.toSignedMeasure = μ₂.toSignedMeasure := by
  subst h; rfl

/-- **Jordan-Split Minimal Atomic Bound (Sharp Form)**: every `V`-consistent sequence
`β : TruncatedSeq d (2 * n)` admits a Jordan decomposition into positive and negative finitely
atomic measures supported in `V`, with disjoint atom sets of total size at most
`Nat.choose (2 * n + d) d`. -/
theorem exists_jordan_signedAtomicMeasure_card_le_choose {d n : ℕ} {V : Set (Fin d → ℝ)}
    {β : TruncatedSeq d (2 * n)} (hβ : IsSeqVConsistent V β) :
    ∃ (s t : ℕ) (αPos : Fin s → ℝ) (wPos : Fin s → Fin d → ℝ)
      (αNeg : Fin t → ℝ) (wNeg : Fin t → Fin d → ℝ),
      s + t ≤ Nat.choose (2 * n + d) d ∧
        Function.Injective wPos ∧ Function.Injective wNeg ∧
        Disjoint (Set.range wPos) (Set.range wNeg) ∧
        (∀ k, 0 < αPos k) ∧ (∀ k, 0 < αNeg k) ∧
        (∀ k, wPos k ∈ V) ∧ (∀ k, wNeg k ∈ V) ∧
        IsInterpolatingMeasure β
          ((MeasureTheory.weightedDiracSum wPos αPos).toSignedMeasure -
            (MeasureTheory.weightedDiracSum wNeg αNeg).toSignedMeasure) := by
  classical
  obtain ⟨ℓ, α, w, hle, hinj, hne, hwV, hμ⟩ := exists_signedAtomicMeasure_card_le_choose hβ
  let sPos : Finset (Fin ℓ) := Finset.univ.filter fun k ↦ 0 < α k
  let sNeg : Finset (Fin ℓ) := Finset.univ.filter fun k ↦ α k < 0
  have hsPos : ∀ k, k ∈ sPos ↔ 0 < α k := fun k ↦ by simp [sPos]
  have hsNeg : ∀ k, k ∈ sNeg ↔ α k < 0 := fun k ↦ by simp [sNeg]
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_left.mpr fun k h1 h2 ↦
    lt_asymm ((hsPos k).mp h1) ((hsNeg k).mp h2)
  have hunion : sPos ∪ sNeg = Finset.univ := by
    ext k
    simp only [Finset.mem_union, hsPos, hsNeg, Finset.mem_univ, iff_true]
    exact lt_or_gt_of_ne (hne k).symm
  have hcard : sPos.card + sNeg.card = ℓ := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let s := sPos.card
  let t := sNeg.card
  let ePos : Fin s ≃ sPos := (Finset.equivFin sPos).symm
  let eNeg : Fin t ≃ sNeg := (Finset.equivFin sNeg).symm
  let αPos : Fin s → ℝ := fun k ↦ α (ePos k).1
  let wPos : Fin s → Fin d → ℝ := fun k ↦ w (ePos k).1
  let αNeg : Fin t → ℝ := fun k ↦ -α (eNeg k).1
  let wNeg : Fin t → Fin d → ℝ := fun k ↦ w (eNeg k).1
  have hmeas_eq : signedAtomicMeasure α w =
      (MeasureTheory.weightedDiracSum wPos αPos).toSignedMeasure -
        (MeasureTheory.weightedDiracSum wNeg αNeg).toSignedMeasure := by
    rw [signedAtomicMeasure_eq_weightedDiracFinsetSum_sub α w hsPos hsNeg]
    have hpos_eq : MeasureTheory.weightedDiracFinsetSum sPos w α =
        MeasureTheory.weightedDiracSum wPos αPos := by
      rw [MeasureTheory.weightedDiracSum_def, MeasureTheory.weightedDiracFinsetSum_def,
        MeasureTheory.weightedDiracFinsetSum_def, ← Finset.sum_coe_sort sPos,
        Fintype.sum_equiv ePos.symm _ (fun k : Fin s ↦ ENNReal.ofReal (αPos k) •
          Measure.dirac (wPos k)) fun a ↦ by simp [αPos, wPos]]
    have hneg_eq : MeasureTheory.weightedDiracFinsetSum sNeg w (fun k ↦ -α k) =
        MeasureTheory.weightedDiracSum wNeg αNeg := by
      rw [MeasureTheory.weightedDiracSum_def, MeasureTheory.weightedDiracFinsetSum_def,
        MeasureTheory.weightedDiracFinsetSum_def, ← Finset.sum_coe_sort sNeg,
        Fintype.sum_equiv eNeg.symm _ (fun k : Fin t ↦ ENNReal.ofReal (αNeg k) •
          Measure.dirac (wNeg k)) fun a ↦ by simp [αNeg, wNeg]]
    rw [toSignedMeasure_congr hpos_eq, toSignedMeasure_congr hneg_eq]
  refine ⟨s, t, αPos, wPos, αNeg, wNeg, hcard.symm ▸ hle,
    fun k₁ k₂ h ↦ ePos.injective (Subtype.ext (hinj h)),
    fun k₁ k₂ h ↦ eNeg.injective (Subtype.ext (hinj h)),
    Set.disjoint_left.mpr ?_,
    fun k ↦ (hsPos (ePos k).1).mp (ePos k).2,
    fun k ↦ neg_pos.mpr ((hsNeg (eNeg k).1).mp (eNeg k).2),
    fun k ↦ hwV (ePos k).1, fun k ↦ hwV (eNeg k).1,
    hmeas_eq ▸ hμ⟩
  rintro x ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
  have heq : (ePos k₁).1 = (eNeg k₂).1 := hinj hk₂.symm
  exact Finset.disjoint_left.mp hdisj (ePos k₁).2 (heq ▸ (eNeg k₂).2)

/-- **Repaired Jordan-Split Bound (`2 * choose (2n + d) d`)**: every `V`-consistent sequence
`β : TruncatedSeq d (2 * n)` admits a Jordan decomposition into positive and negative finitely
atomic measures supported in `V`, each having at most `Nat.choose (2 * n + d) d` atoms (total
at most `2 * Nat.choose (2 * n + d) d`). -/
theorem exists_jordan_signedAtomicMeasure_card_le_two_mul_choose {d n : ℕ}
    {V : Set (Fin d → ℝ)} {β : TruncatedSeq d (2 * n)} (hβ : IsSeqVConsistent V β) :
    ∃ (s t : ℕ) (αPos : Fin s → ℝ) (wPos : Fin s → Fin d → ℝ)
      (αNeg : Fin t → ℝ) (wNeg : Fin t → Fin d → ℝ),
      s ≤ Nat.choose (2 * n + d) d ∧ t ≤ Nat.choose (2 * n + d) d ∧
        s + t ≤ 2 * Nat.choose (2 * n + d) d ∧
        Function.Injective wPos ∧ Function.Injective wNeg ∧
        Disjoint (Set.range wPos) (Set.range wNeg) ∧
        (∀ k, 0 < αPos k) ∧ (∀ k, 0 < αNeg k) ∧
        (∀ k, wPos k ∈ V) ∧ (∀ k, wNeg k ∈ V) ∧
        IsInterpolatingMeasure β
          ((MeasureTheory.weightedDiracSum wPos αPos).toSignedMeasure -
            (MeasureTheory.weightedDiracSum wNeg αNeg).toSignedMeasure) := by
  obtain ⟨s, t, αPos, wPos, αNeg, wNeg, hst, hinjP, hinjN, hdisj, hpos, hneg, hwP, hwN, hμ⟩ :=
    exists_jordan_signedAtomicMeasure_card_le_choose hβ
  exact ⟨s, t, αPos, wPos, αNeg, wNeg, le_trans (Nat.le_add_right s t) hst,
    le_trans (Nat.le_add_left t s) hst, by omega,
    hinjP, hinjN, hdisj, hpos, hneg, hwP, hwN, hμ⟩

private lemma choose_two_mul_add_two (n : ℕ) :
    Nat.choose (2 * n + 2) 2 = (2 * n + 1) * (n + 1) := by
  rw [Nat.choose_two_right]
  have hmul : (2 * n + 2) * (2 * n + 2 - 1) = 2 * ((2 * n + 1) * (n + 1)) := by
    have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
    rw [hsub]
    ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

private lemma two_mul_choose_two_mul_add_two (n : ℕ) :
    2 * Nat.choose (2 * n + 2) 2 = (2 * n + 1) * (2 * n + 2) := by
  rw [choose_two_mul_add_two]
  ring

/-- **Bivariate Minimal Atomic Bound (Sharp Form)**: when `d = 2`, every `V`-consistent
truncated sequence `β : TruncatedSeq 2 (2 * n)` admits a finitely atomic interpolating measure
supported in `V` with at most `(2 * n + 1) * (n + 1)` distinct atoms. -/
theorem exists_signedAtomicMeasure_card_le_fin_two {n : ℕ} {V : Set (Fin 2 → ℝ)}
    {β : TruncatedSeq 2 (2 * n)} (hβ : IsSeqVConsistent V β) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin 2 → ℝ),
      ℓ ≤ (2 * n + 1) * (n + 1) ∧ Function.Injective w ∧
        (∀ k, α k ≠ 0) ∧ (∀ k, w k ∈ V) ∧
        IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  obtain ⟨ℓ, α, w, hle, hinj, hne, hwV, hμ⟩ := exists_signedAtomicMeasure_card_le_choose hβ
  rw [choose_two_mul_add_two] at hle
  exact ⟨ℓ, α, w, hle, hinj, hne, hwV, hμ⟩

/-- **Bivariate Specialization of the `(2n + 1)(2n + 2)` Bound**: when `d = 2`, every
`V`-consistent sequence `β : TruncatedSeq 2 (2 * n)` admits a finitely atomic interpolating
measure supported in `V` with at most `(2 * n + 1) * (2 * n + 2)` distinct atoms. -/
theorem exists_signedAtomicMeasure_card_le_dim_two_mul_fin_two {n : ℕ} {V : Set (Fin 2 → ℝ)}
    {β : TruncatedSeq 2 (2 * n)} (hβ : IsSeqVConsistent V β) :
    ∃ (ℓ : ℕ) (α : Fin ℓ → ℝ) (w : Fin ℓ → Fin 2 → ℝ),
      ℓ ≤ (2 * n + 1) * (2 * n + 2) ∧ Function.Injective w ∧
        (∀ k, α k ≠ 0) ∧ (∀ k, w k ∈ V) ∧
        IsInterpolatingMeasure β (signedAtomicMeasure α w) := by
  obtain ⟨ℓ, α, w, hle, hinj, hne, hwV, hμ⟩ := exists_signedAtomicMeasure_card_le_choose hβ
  have hle2 : ℓ ≤ (2 * n + 1) * (2 * n + 2) := by
    calc ℓ ≤ Nat.choose (2 * n + 2) 2 := hle
      _ ≤ 2 * Nat.choose (2 * n + 2) 2 := Nat.le_mul_of_pos_left _ (by decide)
      _ = (2 * n + 1) * (2 * n + 2) := two_mul_choose_two_mul_add_two n
  exact ⟨ℓ, α, w, hle2, hinj, hne, hwV, hμ⟩

end SupportBounds

/-! ### Erratum #1 counterexample (`d = 12, n = 1`) -/

section Erratum1Counterexample

/-- Thirteen affinely independent atoms in `ℝ¹²`: the origin `0` together with the `12` standard
coordinate basis vectors `e₀, …, e₁₁`. -/
noncomputable def erratum1Atoms : Fin 13 → Fin 12 → ℝ :=
  Fin.cases (0 : Fin 12 → ℝ) fun k ↦ Pi.single k (1 : ℝ)

/-- Evaluates `erratum1Atoms` at index `0` to `0`. -/
@[simp] theorem erratum1Atoms_zero : erratum1Atoms 0 = 0 := rfl

/-- Evaluates `erratum1Atoms` at index `k.succ` to `Pi.single k 1`. -/
@[simp] theorem erratum1Atoms_succ (k : Fin 12) : erratum1Atoms k.succ = Pi.single k 1 := rfl

/-- Degree-`2` truncated moment sequence in `12` variables generated by unit point masses at the
`13` atoms `erratum1Atoms`. -/
noncomputable def erratum1Seq : TruncatedSeq 12 (2 * 1) :=
  fun i ↦ ∑ k : Fin 13, monomialEval 12 (erratum1Atoms k) i.1

/-- Definitional formula for `erratum1Seq`. -/
theorem erratum1Seq_def (i : TruncatedIndex 12 (2 * 1)) :
    erratum1Seq i = ∑ k : Fin 13, monomialEval 12 (erratum1Atoms k) i.1 := rfl

/-- The zeroth moment of `erratum1Seq` equals `13`, satisfying the standing assumption `β_0 ≠ 0`. -/
theorem erratum1Seq_zero : erratum1Seq ⟨0, Nat.zero_le _⟩ = 13 := by
  simp [erratum1Seq_def]

/-- `erratum1Seq` satisfies `β_0 ≠ 0`. -/
theorem erratum1Seq_zero_ne_zero : erratum1Seq ⟨0, Nat.zero_le _⟩ ≠ 0 := by
  rw [erratum1Seq_zero]
  norm_num

/-- The signed sum of Dirac masses at `erratum1Atoms` interpolates `erratum1Seq`. -/
theorem erratum1Seq_isInterpolating :
    IsInterpolatingMeasure erratum1Seq
      (signedAtomicMeasure (fun _ : Fin 13 ↦ (1 : ℝ)) erratum1Atoms) :=
  isInterpolatingMeasure_signedAtomicMeasure_iff_eval.mpr fun i ↦ by simp [erratum1Seq_def]

/-- The moment matrix of `erratum1Seq` equals
`∑ k : Fin 13, pointEvalMatrixMat 1 (erratum1Atoms k)`. -/
theorem erratum1Seq_momentMatrix_eq :
    momentMatrix erratum1Seq = ∑ k : Fin 13, pointEvalMatrixMat 1 (erratum1Atoms k) := by
  have h :=
    momentMatrix_eq_sum_pointEvalMatrixMat_of_isInterpolatingMeasure erratum1Seq_isInterpolating
  simpa only [one_smul] using h

private lemma truncatedIndex_degree_one_cases {d : ℕ} (i : TruncatedIndex d 1) :
    i.1 = 0 ∨ ∃ r : Fin d, i.1 = Finsupp.single r 1 := by
  have hdeg : i.1.degree = 0 ∨ i.1.degree = 1 := by
    have hi := i.2
    omega
  rcases hdeg with h0 | h1
  · left
    ext r
    have hr_le : i.1 r ≤ ∑ s : Fin d, i.1 s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    rw [← multiIndex_degree_eq_sum, h0] at hr_le
    simp [Nat.eq_zero_of_le_zero hr_le]
  · right
    have hne : i.1 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at h1; omega
    obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp hne
    have hr_pos : 1 ≤ i.1 r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hr)
    have hr_le : i.1 r ≤ ∑ s : Fin d, i.1 s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    rw [← multiIndex_degree_eq_sum, h1] at hr_le
    have hr_eq : i.1 r = 1 := le_antisymm hr_le hr_pos
    refine ⟨r, Finsupp.ext fun s ↦ ?_⟩
    by_cases hrs : r = s
    · subst hrs; simp [hr_eq]
    · have hpair : i.1 r + i.1 s ≤ ∑ t : Fin d, i.1 t :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r) (Finset.mem_univ s) hrs
      rw [← multiIndex_degree_eq_sum, h1, hr_eq] at hpair
      have hs0 : i.1 s = 0 := by omega
      simp [hrs, hs0]

private lemma dotProduct_vecMulVec_self (u v : TruncatedIndex 12 1 → ℝ) :
    dotProduct v ((Matrix.vecMulVec u u).mulVec v) = (dotProduct v u) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  calc ∑ i : TruncatedIndex 12 1, v i * ∑ j : TruncatedIndex 12 1, u i * u j * v j
      = ∑ i : TruncatedIndex 12 1, (v i * u i) * ∑ j : TruncatedIndex 12 1, v j * u j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : TruncatedIndex 12 1, v i * u i) ^ 2 := by
        rw [← Finset.sum_mul, sq]

private lemma monomialEval_zero_truncatedOne (j : TruncatedIndex 12 1) :
    monomialEval 12 (0 : Fin 12 → ℝ) j.1 =
      if j = (⟨0, Nat.zero_le _⟩ : TruncatedIndex 12 1) then 1 else 0 := by
  rcases truncatedIndex_degree_one_cases j with hj0 | ⟨r, hjr⟩
  · have hj_eq : j = (⟨0, Nat.zero_le _⟩ : TruncatedIndex 12 1) := Subtype.ext hj0
    subst hj_eq
    simp
  · have hj_ne : j ≠ (⟨0, Nat.zero_le _⟩ : TruncatedIndex 12 1) := fun h ↦ by
      have h0 : Finsupp.single r 1 = (0 : MultiIndex 12) := hjr.symm.trans (congrArg Subtype.val h)
      have h0r := DFunLike.congr_fun h0 r
      simp at h0r
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), hjr, monomialEval_single, pow_one,
      Pi.zero_apply]

/-- The `13 × 13` moment matrix `momentMatrix erratum1Seq` is invertible (`IsUnit`). -/
theorem erratum1Seq_momentMatrix_isUnit : IsUnit (momentMatrix erratum1Seq) := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff,
    ← Matrix.mulVec_injective_iff]
  intro v w hvw
  have hker : (momentMatrix erratum1Seq).mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  suffices hz : v - w = 0 from sub_eq_zero.mp hz
  set u := v - w
  have hquad : ∑ k : Fin 13, (dotProduct u (pointVec 1 (erratum1Atoms k))) ^ 2 = 0 := by
    have hdot : dotProduct u ((momentMatrix erratum1Seq).mulVec u) = 0 := by
      rw [hker, dotProduct_zero]
    rw [← hdot, erratum1Seq_momentMatrix_eq, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pointEvalMatrixMat_eq_vecMulVec, dotProduct_vecMulVec_self]
  have hdot_zero : ∀ k : Fin 13, dotProduct u (pointVec 1 (erratum1Atoms k)) = 0 := fun k ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hquad k (Finset.mem_univ k))
  have hu0 : u ⟨0, Nat.zero_le _⟩ = 0 := by
    have hk0 := hdot_zero 0
    simp only [erratum1Atoms_zero, dotProduct, pointVec_apply, monomialEval_zero_truncatedOne,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk0
    exact hk0
  have hur : ∀ r : Fin 12, u ⟨Finsupp.single r 1, by simp⟩ = 0 := fun r ↦ by
    have hkr := hdot_zero r.succ
    simp only [erratum1Atoms_succ, dotProduct, pointVec_apply] at hkr
    have hsum : ∑ j : TruncatedIndex 12 1, u j * monomialEval 12 (Pi.single r 1) j.1 =
        u ⟨Finsupp.single r 1, by simp⟩ := by
      have hterm : ∀ j : TruncatedIndex 12 1,
          u j * monomialEval 12 (Pi.single r 1) j.1 =
            if j = (⟨Finsupp.single r 1, by simp⟩ : TruncatedIndex 12 1) then
              u ⟨Finsupp.single r 1, by simp⟩
            else 0 := fun j ↦ by
        rcases truncatedIndex_degree_one_cases j with hj0 | ⟨s, hjs⟩
        · have hj_eq : j = (⟨0, Nat.zero_le _⟩ : TruncatedIndex 12 1) := Subtype.ext hj0
          have hj_ne : j ≠ (⟨Finsupp.single r 1, by simp⟩ : TruncatedIndex 12 1) := fun h ↦ by
            have h0 : (0 : MultiIndex 12) = Finsupp.single r 1 :=
              hj0.symm.trans (congrArg Subtype.val h)
            have h0r := DFunLike.congr_fun h0 r
            simp at h0r
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), hj_eq, hu0, zero_mul]
        · have hj_eq : j = ⟨Finsupp.single s 1, by simp⟩ := Subtype.ext hjs
          rw [hj_eq, monomialEval_single, pow_one, Pi.single_apply]
          by_cases hrs : s = r
          · subst hrs; simp
          · have hj_ne : (⟨Finsupp.single s 1, by simp⟩ : TruncatedIndex 12 1) ≠
                ⟨Finsupp.single r 1, by simp⟩ := fun h ↦ by
              have hs := DFunLike.congr_fun (congrArg Subtype.val h) s
              simp [hrs] at hs
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrs), mul_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne)]
      simp_rw [hterm]
      simp
    rwa [hsum] at hkr
  ext i
  rcases truncatedIndex_degree_one_cases i with hi0 | ⟨r, hir⟩
  · have hi_eq : i = ⟨0, Nat.zero_le _⟩ := Subtype.ext hi0
    rw [hi_eq, hu0, Pi.zero_apply]
  · have hi_eq : i = ⟨Finsupp.single r 1, by simp⟩ := Subtype.ext hir
    rw [hi_eq, hur r, Pi.zero_apply]

/-- The moment matrix of `erratum1Seq` has full rank `13`. -/
theorem erratum1Seq_momentMatrix_rank : (momentMatrix erratum1Seq).rank = 13 := by
  rw [Matrix.rank_of_isUnit _ erratum1Seq_momentMatrix_isUnit, card_truncatedIndex]
  decide

/-- The variety of `erratum1Seq` is all of `ℝ¹²`. -/
theorem erratum1Seq_seqVariety : seqVariety erratum1Seq = Set.univ :=
  seqVariety_eq_univ_of_isUnit_momentMatrix erratum1Seq_momentMatrix_isUnit

/-- `erratum1Seq` is consistent on its variety `seqVariety erratum1Seq`. -/
theorem erratum1Seq_isSeqVConsistent :
    IsSeqVConsistent (seqVariety erratum1Seq) erratum1Seq :=
  isSeqVConsistent_seqVariety_of_isUnit_momentMatrix erratum1Seq_momentMatrix_isUnit

/-- **Erratum #1 (Atomic Signed Measure Form)**: `erratum1Seq` admits no interpolating atomic
signed measure with `ℓ ≤ (2 * 1 + 1) * (2 * 1 + 2) = 12` atoms. -/
theorem erratum1_no_le_twelve_atomic_interpolating {ℓ : ℕ}
    (hℓ : ℓ ≤ (2 * 1 + 1) * (2 * 1 + 2)) (c : Fin ℓ → ℝ) (w : Fin ℓ → Fin 12 → ℝ) :
    ¬ IsInterpolatingMeasure erratum1Seq (signedAtomicMeasure c w) := by
  intro hμ
  have hmat := momentMatrix_eq_sum_pointEvalMatrixMat_of_isInterpolatingMeasure hμ
  have hrank_le : (momentMatrix erratum1Seq).rank ≤ ℓ := by
    rw [hmat]
    simp_rw [pointEvalMatrixMat_eq_vecMulVec]
    simpa only [Fintype.card_fin] using
      rank_fintype_sum_smul_vecMulVec_le c (fun k ↦ pointVec 1 (w k)) (fun k ↦ pointVec 1 (w k))
  have h13 : 13 ≤ (2 * 1 + 1) * (2 * 1 + 2) := by
    rw [← erratum1Seq_momentMatrix_rank]
    exact hrank_le.trans hℓ
  omega

private lemma integral_signedMeasure_eq_finset_sum_of_null_compl {d : ℕ}
    {μ : SignedMeasure (Fin d → ℝ)} {s : Finset (Fin d → ℝ)}
    (hs_null : μ.totalVariation (s : Set (Fin d → ℝ))ᶜ = 0)
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f μ.totalVariation) :
    ∫ᵛ x, f x ∂<•μ = ∑ a ∈ s, μ {a} * f a := by
  have hμ_int : μ.Integrable f := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact hf
  have hcompl_zero : ∫ᵛ x in (s : Set (Fin d → ℝ))ᶜ, f x ∂<•μ = 0 := by
    have hle : |∫ᵛ x in (s : Set (Fin d → ℝ))ᶜ, f x ∂<•μ| ≤
        ∫ x in (s : Set (Fin d → ℝ))ᶜ, |f x| ∂μ.totalVariation :=
      SignedMeasure.abs_setIntegral_le μ
    have hrest : μ.totalVariation.restrict (s : Set (Fin d → ℝ))ᶜ = 0 :=
      Measure.restrict_eq_zero.mpr hs_null
    rw [hrest, integral_zero_measure] at hle
    exact abs_nonpos_iff.mp hle
  rw [← VectorMeasure.setIntegral_add_compl s.measurableSet hμ_int, hcompl_zero, add_zero]
  have hs_union : (s : Set (Fin d → ℝ)) = ⋃ a ∈ s, ({a} : Set (Fin d → ℝ)) := by
    ext x
    simp
  rw [hs_union, VectorMeasure.setIntegral_biUnion_finset s
    (fun a _ ↦ measurableSet_singleton a)
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ hμ_int.integrableOn)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [VectorMeasure.integral_singleton]
  simp [mul_comm]

/-- **Erratum #1 (General Finite-Support Borel Measure Form)**: no signed Borel measure `μ`
supported on a finite set `s` of cardinality `≤ (2 * 1 + 1) * (2 * 1 + 2) = 12` (i.e.,
`μ.totalVariation sᶜ = 0`) can interpolate `erratum1Seq`. -/
theorem erratum1_no_finite_support_le_twelve_interpolating
    {μ : SignedMeasure (Fin 12 → ℝ)} {s : Finset (Fin 12 → ℝ)}
    (hs_card : s.card ≤ (2 * 1 + 1) * (2 * 1 + 2))
    (hs_null : μ.totalVariation (s : Set (Fin 12 → ℝ))ᶜ = 0) :
    ¬ IsInterpolatingMeasure erratum1Seq μ := by
  intro hμ
  rw [isInterpolatingMeasure_iff] at hμ
  have hmat : momentMatrix erratum1Seq = ∑ a ∈ s, (μ {a}) • pointEvalMatrixMat 1 a := by
    ext i j
    rw [momentMatrix_apply]
    have hij_deg : (i.1 + j.1).degree ≤ 2 := by
      rw [map_add]
      have hi := i.2
      have hj := j.2
      omega
    have heq := hμ.2 ⟨i.1 + j.1, hij_deg⟩
    have hint := hμ.1 ⟨i.1 + j.1, hij_deg⟩
    rw [integral_signedMeasure_eq_finset_sum_of_null_compl hs_null hint] at heq
    rw [← heq, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [pointEvalMatrixMat_apply]
  have hrank_le : (momentMatrix erratum1Seq).rank ≤ s.card := by
    rw [hmat]
    simp_rw [pointEvalMatrixMat_eq_vecMulVec]
    exact rank_sum_smul_vecMulVec_le s (fun a ↦ μ {a}) (fun a ↦ pointVec 1 a)
      (fun a ↦ pointVec 1 a)
  have h13 : 13 ≤ (2 * 1 + 1) * (2 * 1 + 2) := by
    rw [← erratum1Seq_momentMatrix_rank]
    exact hrank_le.trans hs_card
  omega

/-- **Erratum #1 (`support.ncard` Form)**: no signed Borel measure `μ` whose total-variation
support is finite with cardinality at most `(2 * 1 + 1) * (2 * 1 + 2) = 12` can interpolate
`erratum1Seq`. -/
theorem erratum1_no_support_ncard_le_twelve_interpolating
    {μ : SignedMeasure (Fin 12 → ℝ)} (hfin : μ.totalVariation.support.Finite)
    (hcard : μ.totalVariation.support.ncard ≤ (2 * 1 + 1) * (2 * 1 + 2)) :
    ¬ IsInterpolatingMeasure erratum1Seq μ := by
  let s : Finset (Fin 12 → ℝ) := hfin.toFinset
  have hs_card : s.card ≤ (2 * 1 + 1) * (2 * 1 + 2) := by
    simpa only [s, Set.ncard_eq_toFinset_card _ hfin] using hcard
  have hs_null : μ.totalVariation (s : Set (Fin 12 → ℝ))ᶜ = 0 := by
    have hcoe : (s : Set (Fin 12 → ℝ)) = μ.totalVariation.support := hfin.coe_toFinset
    rw [hcoe]
    exact Measure.measure_compl_support
  exact erratum1_no_finite_support_le_twelve_interpolating hs_card hs_null

end Erratum1Counterexample

end Papers.arxiv_2012_07258
