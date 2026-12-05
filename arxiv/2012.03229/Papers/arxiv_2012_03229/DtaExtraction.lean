module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.NurbsSmoothness
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# DTA Extraction Matrices and Clamped $C^1$ NURBS Segments

Formalizes Section 1.1 (`def:dasExtraction`, `eq:basis_expansion`) and Section 2.1
(`eq:knotVector`, `eq:weights`, `eq:C1-end`) of `arXiv:2012.03229`:

1. **DTA extraction matrices**: defines `basisExpansion` and `IsDtaMatrix` (full row rank, unit
   column sums, entrywise nonnegativity, row sparsity) and proves preservation of nonnegativity,
   partition of unity, support locality, and linear independence (`dtaExtraction_properties`).
2. **Clamped $C^1$ NURBS segments**: packages `NurbsSegment` and `NurbsSegment.IsC1` on canonical
   `NURBS.clampedBasisClosed`, proving closed-interval $C^1$ regularity, linear independence,
   and Piegl–Tiller endpoint derivative formulas (`eq:C1-end`).

## Source correspondence (`arXiv:2012.03229v2`)

* Section 1.1 (`introduction.tex:70-96`): `basisExpansion`,
  `IsDtaMatrix`, `dtaExtraction_properties`.
* Section 2.1 (`conics_2d.tex:11-74`):
  `NurbsSegment`, `NurbsSegment.IsC1`, `NurbsSegment.basisFun`,
  `NurbsSegment.IsC1.linearComb_hasDerivWithinAt_left`,
  `NurbsSegment.IsC1.linearComb_hasDerivWithinAt_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Abstract DTA Extraction Matrices -/

/-- Basis expansion `(C * b)_i(x) = ∑ j, C i j * b j x`. -/
def basisExpansion {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) (b : Fin m → ℝ → ℝ)
    (i : Fin d) (x : ℝ) : ℝ :=
  ∑ j : Fin m, C i j * b j x

theorem basisExpansion_def {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) (b : Fin m → ℝ → ℝ)
    (i : Fin d) : basisExpansion C b i = fun x ↦ ∑ j : Fin m, C i j * b j x := by rfl

@[simp, grind =]
theorem basisExpansion_apply {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) (b : Fin m → ℝ → ℝ)
    (i : Fin d) (x : ℝ) : basisExpansion C b i x = ∑ j : Fin m, C i j * b j x := by rfl

/-- Design-through-analysis (DTA) extraction matrix property (`def:dasExtraction`):
(a) full row rank `C.rank = d`, (b) unit column sums, (c) nonnegative entries, and
(d) each row has at most `maxRowNnz` nonzero entries. -/
def IsDtaMatrix {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) (maxRowNnz : ℕ) : Prop :=
  C.rank = d ∧
    (∀ j : Fin m, ∑ i : Fin d, C i j = 1) ∧
    (∀ i : Fin d, ∀ j : Fin m, 0 ≤ C i j) ∧
    (∀ i : Fin d, (Finset.univ.filter fun j : Fin m ↦ C i j ≠ 0).card ≤ maxRowNnz)

theorem isDtaMatrix_iff {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ) (maxRowNnz : ℕ) :
    IsDtaMatrix C maxRowNnz ↔
      C.rank = d ∧
        (∀ j : Fin m, ∑ i : Fin d, C i j = 1) ∧
        (∀ i : Fin d, ∀ j : Fin m, 0 ≤ C i j) ∧
        (∀ i : Fin d, (Finset.univ.filter fun j : Fin m ↦ C i j ≠ 0).card ≤ maxRowNnz) := by
  exact Iff.rfl

/-- Full row rank `C.rank = d` implies injectivity of `Cᵀ *ᵥ ·`. -/
theorem mulVec_transpose_injective_of_rank_eq {d m : ℕ} {C : Matrix (Fin d) (Fin m) ℝ}
    (hC : C.rank = d) : Function.Injective Cᵀ.mulVec := by
  rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, Fintype.card_fin]
  exact hC

/-- A DTA extraction matrix maps any nonnegative, locally supported, linearly independent
partition of unity on `Ω` to a nonnegative, locally supported, linearly independent partition of
unity on `Ω`. -/
theorem dtaExtraction_properties {d m : ℕ} {C : Matrix (Fin d) (Fin m) ℝ} {maxRowNnz : ℕ}
    (hC : IsDtaMatrix C maxRowNnz) {b : Fin m → ℝ → ℝ} {Ω : Set ℝ}
    (hb_nonneg : ∀ j : Fin m, ∀ x ∈ Ω, 0 ≤ b j x)
    (hb_pou : ∀ x ∈ Ω, ∑ j : Fin m, b j x = 1)
    (hb_li : LinearIndependent ℝ (fun j : Fin m ↦ Set.domRestrict Ω (b j))) :
    (∀ i : Fin d, ∀ x ∈ Ω, 0 ≤ basisExpansion C b i x) ∧
      (∀ x ∈ Ω, ∑ i : Fin d, basisExpansion C b i x = 1) ∧
      (∀ i : Fin d, Function.support (basisExpansion C b i) ⊆
        ⋃ j ∈ Finset.univ.filter (fun j : Fin m ↦ C i j ≠ 0), Function.support (b j)) ∧
      LinearIndependent ℝ (fun i : Fin d ↦ Set.domRestrict Ω (basisExpansion C b i)) := by
  rcases hC with ⟨hRank, hColSum, hNonneg, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hx
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hNonneg i j) (hb_nonneg j x hx)
  · intro x hx
    calc
      ∑ i : Fin d, basisExpansion C b i x
          = ∑ i : Fin d, ∑ j : Fin m, C i j * b j x := by simp_rw [basisExpansion_apply]
      _ = ∑ j : Fin m, ∑ i : Fin d, C i j * b j x := Finset.sum_comm
      _ = ∑ j : Fin m, b j x * ∑ i : Fin d, C i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← Finset.sum_mul, mul_comm]
      _ = ∑ j : Fin m, b j x := by simp_rw [hColSum, mul_one]
      _ = 1 := hb_pou x hx
  · intro i x hx
    rw [Function.mem_support, basisExpansion_apply] at hx
    by_contra hnone
    apply hx
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hCij : C i j = 0
    · rw [hCij, zero_mul]
    · have hbj : b j x = 0 := by
        by_contra hne
        exact hnone (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCij⟩, hne⟩)
      rw [hbj, mul_zero]
  · classical
    rw [Fintype.linearIndependent_iff] at hb_li ⊢
    intro c hc
    have hcT : Cᵀ *ᵥ c = 0 := by
      ext j
      refine hb_li (Cᵀ *ᵥ c) ?_ j
      ext ⟨x, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hcx := congr_fun hc ⟨x, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
        basisExpansion_apply, Pi.zero_apply] at hcx
      calc
        ∑ j' : Fin m, (∑ i : Fin d, C i j' * c i) * b j' x
            = ∑ j' : Fin m, ∑ i : Fin d, c i * (C i j' * b j' x) := by
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin d, c i * ∑ j' : Fin m, C i j' * b j' x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 0 := hcx
    have hinj := mulVec_transpose_injective_of_rank_eq hRank
    rw [← Matrix.mulVec_zero Cᵀ] at hcT
    exact fun i ↦ congr_fun (hinj hcT) i

/-! ### 2. Clamped $C^1$ NURBS Segments -/

/-- A clamped univariate NURBS segment (`eq:knotVector`, `eq:weights`) with degree `p`, basis
dimension `dim`, domain `[a, b]`, knot sequence `knots : ℤ → ℝ`, and weights `weights : ℤ → ℝ`. -/
@[ext]
structure NurbsSegment where
  /-- Polynomial degree `p` of the NURBS segment. -/
  degree : ℕ
  /-- Number of clamped basis functions on the segment. -/
  dim : ℕ
  /-- Left endpoint of the segment parameter domain `[a, b]`. -/
  a : ℝ
  /-- Right endpoint of the segment parameter domain `[a, b]`. -/
  b : ℝ
  /-- Integer-indexed clamped knot sequence. -/
  knots : ℤ → ℝ
  /-- Integer-indexed positive rational NURBS weights. -/
  weights : ℤ → ℝ

namespace NurbsSegment

/-- Shifted integer B-spline index `(j : ℤ) + 1 - degree` corresponding to `j : Fin s.dim`. -/
def idx (s : NurbsSegment) (j : Fin s.dim) : ℤ :=
  (j : ℤ) + 1 - (s.degree : ℤ)

theorem idx_def (s : NurbsSegment) (j : Fin s.dim) :
    s.idx j = (j : ℤ) + 1 - (s.degree : ℤ) := by rfl

@[simp, grind =]
theorem idx_apply (s : NurbsSegment) (j : Fin s.dim) :
    s.idx j = (j : ℤ) + 1 - (s.degree : ℤ) := by rfl

/-- Closed-interval clamped NURBS basis function on `[s.a, s.b]` indexed by `j : Fin s.dim`. -/
noncomputable def basisFun (s : NurbsSegment) (j : Fin s.dim) (x : ℝ) : ℝ :=
  NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim (s.idx j) x

theorem basisFun_def (s : NurbsSegment) (j : Fin s.dim) :
    s.basisFun j = fun x ↦
      NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim (s.idx j) x := by rfl

@[simp, grind =]
theorem basisFun_apply (s : NurbsSegment) (j : Fin s.dim) (x : ℝ) :
    s.basisFun j x = NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim (s.idx j) x := by
  rfl

/-- Left-endpoint derivative factor `β` for a segment (`eq:C1-end`). -/
noncomputable def leftDerivCoeff (s : NurbsSegment) : ℝ :=
  ((s.degree : ℝ) / (s.knots 1 - s.a)) *
    (s.weights (2 - (s.degree : ℤ)) / s.weights (1 - (s.degree : ℤ)))

theorem leftDerivCoeff_def (s : NurbsSegment) :
    s.leftDerivCoeff =
      ((s.degree : ℝ) / (s.knots 1 - s.a)) *
        (s.weights (2 - (s.degree : ℤ)) / s.weights (1 - (s.degree : ℤ))) := by rfl

/-- Right-endpoint derivative factor `α` for a segment (`eq:C1-end`). -/
noncomputable def rightDerivCoeff (s : NurbsSegment) : ℝ :=
  ((s.degree : ℝ) / (s.b - s.knots ((s.dim : ℤ) - (s.degree : ℤ) - 1))) *
    (s.weights ((s.dim : ℤ) - (s.degree : ℤ) - 1) / s.weights ((s.dim : ℤ) - (s.degree : ℤ)))

theorem rightDerivCoeff_def (s : NurbsSegment) :
    s.rightDerivCoeff =
      ((s.degree : ℝ) / (s.b - s.knots ((s.dim : ℤ) - (s.degree : ℤ) - 1))) *
        (s.weights ((s.dim : ℤ) - (s.degree : ℤ) - 1) /
          s.weights ((s.dim : ℤ) - (s.degree : ℤ))) := by rfl

/-- A `NurbsSegment` is $C^1$-admissible (`eq:knotVector`, `eq:weights`) if `2 ≤ s.degree`,
`s.knots` is a clamped knot vector on `[s.a, s.b]` with `s.dim` basis functions, interior knot
multiplicities are at most `s.degree - 1`, and all weights on `Finset.Icc (1 - p) (dim - p)` are
strictly positive. -/
def IsC1 (s : NurbsSegment) : Prop :=
  2 ≤ s.degree ∧
    BSpline.IsClampedKnotVector s.knots s.degree s.dim s.a s.b ∧
    (∀ τ ∈ Set.Ioo s.a s.b,
      BSpline.knotMult s.knots 1 ((s.dim : ℤ) - (s.degree : ℤ) - 1) τ ≤ s.degree - 1) ∧
    (∀ j ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)), 0 < s.weights j)

theorem isC1_iff (s : NurbsSegment) :
    s.IsC1 ↔
      2 ≤ s.degree ∧
        BSpline.IsClampedKnotVector s.knots s.degree s.dim s.a s.b ∧
        (∀ τ ∈ Set.Ioo s.a s.b,
          BSpline.knotMult s.knots 1 ((s.dim : ℤ) - (s.degree : ℤ) - 1) τ ≤ s.degree - 1) ∧
        (∀ j ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)),
          0 < s.weights j) := by
  exact Iff.rfl

theorem idx_mem (s : NurbsSegment) (j : Fin s.dim) :
    s.idx j ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)) := by
  rw [idx_apply, Finset.mem_Icc]; omega

private lemma sum_fin_eq_sum_Icc {α : Type*} [AddCommMonoid α] (s : NurbsSegment)
    (f : ℤ → α) :
    ∑ j : Fin s.dim, f (s.idx j) =
      ∑ i ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)), f i := by
  refine Finset.sum_nbij (fun j : Fin s.dim ↦ s.idx j)
    (fun j _ ↦ by rw [Finset.mem_Icc, idx_apply]; omega)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simp only [idx_apply] at h; omega))
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_coe, Finset.mem_Icc] at hi
  refine ⟨⟨(i - 1 + (s.degree : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
  simp only [idx_apply]; omega

section IsC1API

variable {s : NurbsSegment} (hs : s.IsC1)
include hs

theorem IsC1.two_le_degree : 2 ≤ s.degree := hs.1
theorem IsC1.clamped : BSpline.IsClampedKnotVector s.knots s.degree s.dim s.a s.b := hs.2.1
theorem IsC1.mult_le :
    ∀ τ ∈ Set.Ioo s.a s.b,
      BSpline.knotMult s.knots 1 ((s.dim : ℤ) - (s.degree : ℤ) - 1) τ ≤ s.degree - 1 :=
  hs.2.2.1
theorem IsC1.weight_pos :
    ∀ j ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)), 0 < s.weights j :=
  hs.2.2.2

theorem IsC1.three_le_dim : 3 ≤ s.dim := by
  have := hs.two_le_degree; have := hs.clamped.add_one_le; omega

theorem IsC1.lt_endpoints : s.a < s.b := hs.clamped.lt_endpoints

theorem IsC1.support_lt :
    ∀ i ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)),
      s.knots (i - 1) < s.knots (i + (s.degree : ℤ)) := by
  intro i hi
  refine BSpline.lt_support_endpoints_of_knotMult_le hs.clamped.monotone s.degree s.dim
    (fun τ ↦ ?_) hi
  have ht := hs.clamped
  have hpN := ht.add_one_le
  rw [BSpline.knotMult_apply]
  by_cases hτa : τ < s.a
  · have hemp : (Finset.Icc (-(s.degree : ℤ)) (s.dim : ℤ)).filter
        (fun k ↦ s.knots k = τ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      have hle : s.a ≤ s.knots k := by
        rw [Finset.mem_Icc] at hk
        by_cases hk0 : k ≤ 0
        · rw [ht.left_clamped (Finset.mem_Icc.mpr ⟨hk.1, hk0⟩)]
        · rw [← ht.eval_zero]; exact ht.monotone (by omega)
      linarith
    simp [hemp]
  · by_cases hτb : s.b < τ
    · have hemp : (Finset.Icc (-(s.degree : ℤ)) (s.dim : ℤ)).filter
          (fun k ↦ s.knots k = τ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk
        have hle : s.knots k ≤ s.b := by
          rw [← ht.eval_N]; exact ht.monotone (by rw [Finset.mem_Icc] at hk; omega)
        linarith
      simp [hemp]
    · by_cases hτeq_a : τ = s.a
      · subst hτeq_a
        have hsub : (Finset.Icc (-(s.degree : ℤ)) (s.dim : ℤ)).filter
            (fun k ↦ s.knots k = s.a) ⊆ Finset.Icc (-(s.degree : ℤ)) 0 := by
          intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
          refine Finset.mem_Icc.mpr ⟨hk.1.1, ?_⟩
          by_contra hgt
          have : s.knots 1 ≤ s.knots k := ht.monotone (by omega)
          linarith [ht.lt_one]
        exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
      · by_cases hτeq_b : τ = s.b
        · subst hτeq_b
          have hsub : (Finset.Icc (-(s.degree : ℤ)) (s.dim : ℤ)).filter
              (fun k ↦ s.knots k = s.b) ⊆
              Finset.Icc ((s.dim : ℤ) - (s.degree : ℤ)) (s.dim : ℤ) := by
            intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
            refine Finset.mem_Icc.mpr ⟨?_, hk.1.2⟩
            by_contra hlt
            have : s.knots k ≤ s.knots ((s.dim : ℤ) - (s.degree : ℤ) - 1) :=
              ht.monotone (by omega)
            linarith [ht.sub_one_lt]
          exact (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
        · have hτ : τ ∈ Set.Ioo s.a s.b :=
            ⟨lt_of_le_of_ne (not_lt.mp hτa) (Ne.symm hτeq_a),
             lt_of_le_of_ne (not_lt.mp hτb) hτeq_b⟩
          have hsub : (Finset.Icc (-(s.degree : ℤ)) (s.dim : ℤ)).filter
              (fun k ↦ s.knots k = τ) ⊆
              (Finset.Icc 1 ((s.dim : ℤ) - (s.degree : ℤ) - 1)).filter
                (fun k ↦ s.knots k = τ) := by
            intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk.2⟩
            · by_contra hle
              rw [ht.left_clamped (Finset.mem_Icc.mpr ⟨hk.1.1, by omega⟩)] at hk
              linarith [hτ.1]
            · by_contra hgt
              rw [ht.right_clamped (Finset.mem_Icc.mpr ⟨by omega, hk.1.2⟩)] at hk
              linarith [hτ.2]
          have hm := hs.mult_le τ hτ
          rw [BSpline.knotMult_apply] at hm
          exact (Finset.card_le_card hsub).trans
            (hm.trans (by omega : s.degree - 1 ≤ s.degree + 1))

theorem IsC1.basisFun_nonneg (j : Fin s.dim) {x : ℝ} (hx : x ∈ Set.Icc s.a s.b) :
    0 ≤ s.basisFun j x :=
  NURBS.clampedBasisClosed_nonneg hs.clamped hs.weight_pos (s.idx j) hx

theorem IsC1.basisFun_le_one (j : Fin s.dim) {x : ℝ} (hx : x ∈ Set.Icc s.a s.b) :
    s.basisFun j x ≤ 1 :=
  NURBS.clampedBasisClosed_le_one hs.clamped hs.weight_pos (s.idx j) hx

theorem IsC1.sum_basisFun_eq_one {x : ℝ} (hx : x ∈ Set.Icc s.a s.b) :
    ∑ j : Fin s.dim, s.basisFun j x = 1 := by
  simp_rw [basisFun_apply]
  rw [sum_fin_eq_sum_Icc s (fun i ↦ NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim i x)]
  exact NURBS.sum_clampedBasisClosed_eq_one hs.clamped hs.weight_pos hx

theorem IsC1.contDiffOn_basisFun (j : Fin s.dim) :
    ContDiffOn ℝ 1 (s.basisFun j) (Set.Icc s.a s.b) :=
  NURBS.contDiffOn_clampedBasisClosed hs.two_le_degree hs.clamped hs.mult_le hs.weight_pos
    (s.idx j)

theorem IsC1.linearIndependent_basisFun :
    LinearIndependent ℝ (fun j : Fin s.dim ↦ Set.domRestrict (Set.Icc s.a s.b) (s.basisFun j)) := by
  have hli := NURBS.linearIndependent_clampedBasisClosed_on_Icc hs.clamped hs.weight_pos
    hs.support_lt
  let e : Fin s.dim ≃ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)) :=
    { toFun := fun j ↦ ⟨s.idx j, s.idx_mem j⟩
      invFun := fun i ↦ ⟨(i.1 - 1 + (s.degree : ℤ)).toNat, by
        have := Finset.mem_Icc.mp i.2; omega⟩
      left_inv := fun j ↦ Fin.ext (by simp only [idx_apply]; omega)
      right_inv := fun i ↦ Subtype.ext (by
        have := Finset.mem_Icc.mp i.2; simp only [idx_apply]; omega) }
  exact hli.comp e e.injective

theorem IsC1.basisFun_left_eq (j : Fin s.dim) :
    s.basisFun j s.a = if (j : ℕ) = 0 then 1 else 0 := by
  have hw0 : s.weights (1 - (s.degree : ℤ)) ≠ 0 :=
    ne_of_gt (hs.weight_pos _ (Finset.mem_Icc.mpr ⟨le_rfl, by have := hs.three_le_dim; omega⟩))
  rw [basisFun_apply, NURBS.clampedBasisClosed_left_eq hs.clamped hw0, idx_apply]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

theorem IsC1.basisFun_right_eq (j : Fin s.dim) :
    s.basisFun j s.b = if (j : ℕ) + 1 = s.dim then 1 else 0 := by
  have hwN : s.weights ((s.dim : ℤ) - (s.degree : ℤ)) ≠ 0 :=
    ne_of_gt (hs.weight_pos _ (Finset.mem_Icc.mpr ⟨by have := hs.three_le_dim; omega, le_rfl⟩))
  rw [basisFun_apply, NURBS.clampedBasisClosed_right_eq hs.clamped hwN, idx_apply]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

theorem IsC1.leftDerivCoeff_pos : 0 < s.leftDerivCoeff := by
  have hdeg : (0 : ℝ) < s.degree := by
    exact_mod_cast (by have := hs.two_le_degree; omega : 0 < s.degree)
  have h1 : 0 < s.knots 1 - s.a := sub_pos.mpr hs.clamped.lt_one
  have hdim := hs.three_le_dim
  have hw1 : 0 < s.weights (1 - (s.degree : ℤ)) :=
    hs.weight_pos _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hw2 : 0 < s.weights (2 - (s.degree : ℤ)) :=
    hs.weight_pos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [leftDerivCoeff_def]
  exact mul_pos (div_pos hdeg h1) (div_pos hw2 hw1)

theorem IsC1.rightDerivCoeff_pos : 0 < s.rightDerivCoeff := by
  have hdeg : (0 : ℝ) < s.degree := by
    exact_mod_cast (by have := hs.two_le_degree; omega : 0 < s.degree)
  have h1 : 0 < s.b - s.knots ((s.dim : ℤ) - (s.degree : ℤ) - 1) :=
    sub_pos.mpr hs.clamped.sub_one_lt
  have hdim := hs.three_le_dim
  have hw1 : 0 < s.weights ((s.dim : ℤ) - (s.degree : ℤ) - 1) :=
    hs.weight_pos _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hw2 : 0 < s.weights ((s.dim : ℤ) - (s.degree : ℤ)) :=
    hs.weight_pos _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [rightDerivCoeff_def]
  exact mul_pos (div_pos hdeg h1) (div_pos hw1 hw2)

/-- Piegl–Tiller left-endpoint value and derivative formula on `Fin s.dim` (`eq:C1-end`). -/
theorem IsC1.linearComb_hasDerivWithinAt_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : Fin s.dim → E) :
    let f : ℝ → E := fun x ↦ ∑ j : Fin s.dim, s.basisFun j x • c j
    f s.a = c ⟨0, by have := hs.three_le_dim; omega⟩ ∧
      HasDerivWithinAt f
        (s.leftDerivCoeff •
          (c ⟨1, by have := hs.three_le_dim; omega⟩ - c ⟨0, by have := hs.three_le_dim; omega⟩))
        (Set.Icc s.a s.b) s.a := by
  intro f
  have hdim := hs.three_le_dim
  have hdeg := hs.two_le_degree
  let cZ : ℤ → E := fun i ↦
    if hi : i ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)) then
      c ⟨(i - 1 + (s.degree : ℤ)).toNat, by rw [Finset.mem_Icc] at hi; omega⟩
    else 0
  have hf_eq : f = fun x ↦
      ∑ i ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)),
        NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim i x • cZ i := by
    ext x
    dsimp only [f]
    rw [← sum_fin_eq_sum_Icc s (fun i ↦
      NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim i x • cZ i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := s.idx_mem j
    have hcZ : cZ (s.idx j) = c j := by
      dsimp only [cZ]; rw [dite_eq_left hj]
      congr 1; ext; simp only [idx_apply]; omega
    rw [hcZ, basisFun_apply]
  have hc0 : cZ (1 - (s.degree : ℤ)) = c ⟨0, by omega⟩ := by
    have hmem : 1 - (s.degree : ℤ) ∈ Finset.Icc (1 - (s.degree : ℤ))
        ((s.dim : ℤ) - (s.degree : ℤ)) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    dsimp only [cZ]; rw [dite_eq_left hmem]; congr 1; ext; simp
  have hc1 : cZ (2 - (s.degree : ℤ)) = c ⟨1, by omega⟩ := by
    have hmem : 2 - (s.degree : ℤ) ∈ Finset.Icc (1 - (s.degree : ℤ))
        ((s.dim : ℤ) - (s.degree : ℤ)) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    dsimp only [cZ]; rw [dite_eq_left hmem]; congr 1; ext; simp; omega
  rw [hf_eq, leftDerivCoeff_def]
  simpa only [hc0, hc1] using
    NURBS.clampedBasisClosed_linearComb_hasDerivWithinAt_left
      hs.two_le_degree hs.clamped hs.mult_le hs.weight_pos cZ

/-- Piegl–Tiller right-endpoint value and derivative formula on `Fin s.dim` (`eq:C1-end`). -/
theorem IsC1.linearComb_hasDerivWithinAt_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : Fin s.dim → E) :
    let f : ℝ → E := fun x ↦ ∑ j : Fin s.dim, s.basisFun j x • c j
    f s.b = c ⟨s.dim - 1, by have := hs.three_le_dim; omega⟩ ∧
      HasDerivWithinAt f
        (s.rightDerivCoeff •
          (c ⟨s.dim - 1, by have := hs.three_le_dim; omega⟩ -
            c ⟨s.dim - 2, by have := hs.three_le_dim; omega⟩))
        (Set.Icc s.a s.b) s.b := by
  intro f
  have hdim := hs.three_le_dim
  have hdeg := hs.two_le_degree
  let cZ : ℤ → E := fun i ↦
    if hi : i ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)) then
      c ⟨(i - 1 + (s.degree : ℤ)).toNat, by rw [Finset.mem_Icc] at hi; omega⟩
    else 0
  have hf_eq : f = fun x ↦
      ∑ i ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)),
        NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim i x • cZ i := by
    ext x
    dsimp only [f]
    rw [← sum_fin_eq_sum_Icc s (fun i ↦
      NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim i x • cZ i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := s.idx_mem j
    have hcZ : cZ (s.idx j) = c j := by
      dsimp only [cZ]; rw [dite_eq_left hj]
      congr 1; ext; simp only [idx_apply]; omega
    rw [hcZ, basisFun_apply]
  have hcLast : cZ ((s.dim : ℤ) - (s.degree : ℤ)) = c ⟨s.dim - 1, by omega⟩ := by
    have hmem : (s.dim : ℤ) - (s.degree : ℤ) ∈ Finset.Icc (1 - (s.degree : ℤ))
        ((s.dim : ℤ) - (s.degree : ℤ)) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    dsimp only [cZ]; rw [dite_eq_left hmem]; congr 1; ext; simp; omega
  have hcPrev : cZ ((s.dim : ℤ) - (s.degree : ℤ) - 1) = c ⟨s.dim - 2, by omega⟩ := by
    have hmem : (s.dim : ℤ) - (s.degree : ℤ) - 1 ∈ Finset.Icc (1 - (s.degree : ℤ))
        ((s.dim : ℤ) - (s.degree : ℤ)) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    dsimp only [cZ]; rw [dite_eq_left hmem]; congr 1; ext; simp; omega
  rw [hf_eq, rightDerivCoeff_def]
  simpa only [hcLast, hcPrev] using
    NURBS.clampedBasisClosed_linearComb_hasDerivWithinAt_right
      hs.two_le_degree hs.clamped hs.mult_le hs.weight_pos cZ

end IsC1API

end NurbsSegment

end Papers.arxiv_2012_03229
