module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Chalvidal, Emilie Chouzenoux,
   "Block Distributed Majorize-Minimize Memory Gradient Algorithm and its application to 3D
   image restoration", arXiv:2002.02328 (v1), https://arxiv.org/abs/2002.02328v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02328.QuadraticMajorant

/-!
# Synchronous Block-Parallel `BP3MG` Operator and Monotonic Majorant Descent

This module formalizes the synchronous block-parallel Majorize-Minimize Memory Gradient (`BP3MG`)
baseline compared against `BD3MG` in Section 3.2 of Chalvidal and
Chouzenoux (`arXiv:2002.02328v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2002_02328.bp3mgParallelStep`, `bp3mgParallelStep_def`: simultaneous zero-delay
  3MG subspace update across $C$ worker blocks `blocks : Fin C → Finset (Fin N)`.
- `Papers.arxiv_2002_02328.blockRestrict_bp3mgParallelStep`: under `PairwiseDisjointBlocks`,
  restricting `bp3mgParallelStep` to `blocks c` recovers worker `c`'s local `bd3mgWorkerStep`.
- `Papers.arxiv_2002_02328.bp3mgParallelStep_fin_one`: for $C = 1$, `bp3mgParallelStep` reduces to
  a single zero-delay `blockUpdate` step.
- `Papers.arxiv_2002_02328.f_bp3mgParallelStep_add_le_self`, `f_bp3mgParallelStep_le_self`:
  global majorant sufficient decrease and monotonic descent $f(x^{k+1}) \le f(x^k)$ under parallel
  $C$-scaled block majorants `(C : ℝ) • principalSubmatrix (Afull x) S`.

## Source correspondence

- `Implementation.tex` (§3.2, line 36, ):
  synchronous `BP3MG` ablation method updating worker blocks simultaneously without communication
  delay.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace MatrixOrder Gradient NNReal

namespace Papers.arxiv_2002_02328

section BlockParallel

variable {N C : ℕ}

/-- Synchronous block-parallel `BP3MG` update step: all `C` workers compute their `bd3mgWorkerStep`
simultaneously at the current iterate `x` (zero communication delay) using memory restrictions of
`dPrev`, and apply their zero-padded block increments in parallel. -/
noncomputable def bp3mgParallelStep (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (blocks : Fin C → Finset (Fin N)) (x dPrev : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  x + ∑ c : Fin C, blockEmbed (blocks c)
    (bd3mgWorkerStep f (blocks c) (A (blocks c) x) x (blockRestrict (blocks c) dPrev))

/-- Defining formula for `bp3mgParallelStep`. -/
theorem bp3mgParallelStep_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (blocks : Fin C → Finset (Fin N)) (x dPrev : EuclideanSpace ℝ (Fin N)) :
    bp3mgParallelStep f A blocks x dPrev =
      x + ∑ c : Fin C, blockEmbed (blocks c)
        (bd3mgWorkerStep f (blocks c) (A (blocks c) x) x (blockRestrict (blocks c) dPrev)) := rfl

private lemma blockRestrict_sum_Fin {ι : Type*} (s : Finset ι) (S : Finset (Fin N))
    (g : ι → EuclideanSpace ℝ (Fin N)) :
    blockRestrict S (∑ i ∈ s, g i) = ∑ i ∈ s, blockRestrict S (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, blockRestrict_add, ih, Finset.sum_insert ha]

/-- Under `PairwiseDisjointBlocks blocks`, restricting `bp3mgParallelStep` to `blocks c` recovers
`blockRestrict (blocks c) x + bd3mgWorkerStep ...` on worker `c`'s block. -/
theorem blockRestrict_bp3mgParallelStep (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    {blocks : Fin C → Finset (Fin N)} (hdisj : PairwiseDisjointBlocks blocks)
    (x dPrev : EuclideanSpace ℝ (Fin N)) (c : Fin C) :
    blockRestrict (blocks c) (bp3mgParallelStep f A blocks x dPrev) =
      blockRestrict (blocks c) x +
        bd3mgWorkerStep f (blocks c) (A (blocks c) x) x (blockRestrict (blocks c) dPrev) := by
  rw [bp3mgParallelStep_def, blockRestrict_add, blockRestrict_sum_Fin]
  congr 1
  rw [Finset.sum_eq_single c]
  · exact blockRestrict_blockEmbed (blocks c) _
  · intro c' _ hne
    exact blockRestrict_blockEmbed_of_disjoint (hdisj hne.symm) _
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- For a single worker (`C = 1`), `bp3mgParallelStep` coincides with a single zero-delay
`blockUpdate` step. -/
theorem bp3mgParallelStep_fin_one (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (blocks : Fin 1 → Finset (Fin N)) (x dPrev : EuclideanSpace ℝ (Fin N)) :
    bp3mgParallelStep f A blocks x dPrev =
      blockUpdate (blocks 0) x
        (bd3mgWorkerStep f (blocks 0) (A (blocks 0) x) x (blockRestrict (blocks 0) dPrev)) := by
  rw [bp3mgParallelStep_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    blockUpdate_def]

private lemma energyQuad_sum_le_card_mul_sum {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) (w : Fin C → (Fin N → ℝ)) :
    Matrix.energyQuad M (∑ c : Fin C, w c) ≤
      (C : ℝ) * ∑ c : Fin C, Matrix.energyQuad M (w c) := by
  have hsymm : M.IsSymm := hM.isHermitian.isSymm
  have hpair : ∀ c₁ c₂ : Fin C,
      2 * (w c₁ ⬝ᵥ (M *ᵥ w c₂)) ≤ Matrix.energyQuad M (w c₁) + Matrix.energyQuad M (w c₂) :=
    fun c₁ c₂ ↦ by
      have hnn := hM.energyQuad_nonneg (w c₁ - w c₂)
      rw [Matrix.energyQuad_sub hsymm (w c₁) (w c₂)] at hnn
      linarith
  have hexp : Matrix.energyQuad M (∑ c : Fin C, w c) =
      ∑ c₁ : Fin C, ∑ c₂ : Fin C, w c₁ ⬝ᵥ (M *ᵥ w c₂) := by
    rw [Matrix.energyQuad_apply, Matrix.mulVec_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun c₁ _ ↦ dotProduct_sum _ _ _
  have hsum2 : 2 * Matrix.energyQuad M (∑ c : Fin C, w c) ≤
      ∑ c₁ : Fin C, ∑ c₂ : Fin C, (Matrix.energyQuad M (w c₁) + Matrix.energyQuad M (w c₂)) := by
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_le_sum fun c₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c₂ _ ↦ hpair c₁ c₂
  have hrhs : (∑ c₁ : Fin C, ∑ c₂ : Fin C,
        (Matrix.energyQuad M (w c₁) + Matrix.energyQuad M (w c₂))) =
      2 * ((C : ℝ) * ∑ c : Fin C, Matrix.energyQuad M (w c)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]; ring
  linarith

/-- **Parallel `BP3MG` sufficient decrease**: for any global quadratic majorant `Afull` of `f` and
`0 < C`, scaling each block majorant by `C` guarantees sufficient quadratic energy decrease across
all `C` simultaneously updated blocks. -/
theorem f_bp3mgParallelStep_add_le_self {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {Afull : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hA : IsGlobalQuadraticMajorant f Afull) (hC : 0 < C)
    (blocks : Fin C → Finset (Fin N)) (x dPrev : EuclideanSpace ℝ (Fin N)) :
    let AC : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ :=
      fun S z ↦ (C : ℝ) • principalSubmatrix (Afull z) S
    f (bp3mgParallelStep f AC blocks x dPrev) +
      ((C : ℝ) / 2) * ∑ c : Fin C, Matrix.energyQuad (principalSubmatrix (Afull x) (blocks c))
        (bd3mgWorkerStep f (blocks c) (AC (blocks c) x) x (blockRestrict (blocks c) dPrev)).ofLp ≤
      f x := by
  intro AC
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  let d : ∀ c : Fin C, EuclideanSpace ℝ (blocks c) :=
    fun c ↦ bd3mgWorkerStep f (blocks c) (AC (blocks c) x) x (blockRestrict (blocks c) dPrev)
  let u : Fin C → EuclideanSpace ℝ (Fin N) := fun c ↦ blockEmbed (blocks c) (d c)
  have hstep_sub : bp3mgParallelStep f AC blocks x dPrev - x = ∑ c : Fin C, u c := by
    rw [bp3mgParallelStep_def, add_sub_cancel_left]
  have hmaj := hA.2 x (bp3mgParallelStep f AC blocks x dPrev)
  rw [hstep_sub] at hmaj
  have hofLp_sum : (∑ c : Fin C, u c).ofLp = ∑ c : Fin C, (u c).ofLp := by
    ext j; simp
  have hinner : ⟪gradient f x, ∑ c : Fin C, u c⟫_ℝ =
      -(C : ℝ) * ∑ c : Fin C, Matrix.energyQuad (principalSubmatrix (Afull x) (blocks c))
        (d c).ofLp := by
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hAC_pd : (AC (blocks c) x).PosDef :=
      Matrix.PosDef.smul (posDef_principalSubmatrix (hA.1 x) (blocks c)) hC_pos
    rw [inner_blockEmbed_right, ← blockGrad_def, inner_blockGrad_bd3mgWorkerStep hAC_pd]
    simp only [AC, Matrix.energyQuad_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hquad : Matrix.energyQuad (Afull x) (∑ c : Fin C, u c).ofLp ≤
      (C : ℝ) * ∑ c : Fin C, Matrix.energyQuad (principalSubmatrix (Afull x) (blocks c))
        (d c).ofLp := by
    rw [hofLp_sum]
    refine (energyQuad_sum_le_card_mul_sum (hA.1 x).posSemidef (fun c ↦ (u c).ofLp)).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ energyQuad_blockEmbed (Afull x) (blocks c) (d c)
  linarith

/-- **Synchronous `BP3MG` monotonic objective descent**: under the hypotheses of
`f_bp3mgParallelStep_add_le_self`, `f (bp3mgParallelStep ...) ≤ f x`. -/
theorem f_bp3mgParallelStep_le_self {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {Afull : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hA : IsGlobalQuadraticMajorant f Afull) (hC : 0 < C)
    (blocks : Fin C → Finset (Fin N)) (x dPrev : EuclideanSpace ℝ (Fin N)) :
    let AC : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ :=
      fun S z ↦ (C : ℝ) • principalSubmatrix (Afull z) S
    f (bp3mgParallelStep f AC blocks x dPrev) ≤ f x := by
  intro AC
  have hdec := f_bp3mgParallelStep_add_le_self hA hC blocks x dPrev
  dsimp only at hdec
  have hnn : 0 ≤ ((C : ℝ) / 2) * ∑ c : Fin C,
      Matrix.energyQuad (principalSubmatrix (Afull x) (blocks c))
        (bd3mgWorkerStep f (blocks c) (AC (blocks c) x) x (blockRestrict (blocks c) dPrev)).ofLp :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦
      (posDef_principalSubmatrix (hA.1 x) (blocks c)).posSemidef.energyQuad_nonneg _)
  linarith

end BlockParallel

end Papers.arxiv_2002_02328
