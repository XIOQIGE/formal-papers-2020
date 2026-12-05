module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salihah Alwadani, Heinz H. Bauschke, Julian
   P. Revalski, Xianfu Wang, "The difference vectors for convex sets and a resolution of the
   geometry conjecture", arXiv:2012.04784, https://arxiv.org/abs/2012.04784. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04784.Defs
public import PaperLib.Optimization.MonotoneOperator.FiniteOrderIsometry

/-!
# Shift Operators and Attouch–Théra Duality for Cycles

Formalization of Section 2 and the auxiliary range identity for $\mathrm{Id} - \mathbf{R}^*$ of
Alwadani, Bauschke, Revalski, and Wang, *The difference vectors for convex sets and a resolution of
the geometry conjecture* (`arXiv:2012.04784`), under standard Lean axioms.

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `isometry_bR`, `pow_bR_eq_one`, `fixSubmodule_bR_eq_bD`, `bR_adjoint_apply`: basic structural
  properties of the circular right-shift operator `bR m X` and its adjoint.
- `mem_fixedSetF_iff_exists_mem_bZ`, `fixedSetF_eq_image_bZ`: coordinate-projection
  characterization $F_i = Q_i(\mathbf{Z})$.
- `mem_bZ_iff_zero_mem_opAdd`, `atDualOp`, `bT_adjoint`, `bT_mem_bD_orthogonal`,
  `opInv_one_sub_bR_eq`, `isSetStronglyMonotone_opInv_one_sub_bR`, `unique_zero_ATdual`,
  `cycletodual`, `dualtocycles`: primal and dual Attouch–Théra formulations, explicit inverse
  formula for $\mathrm{Id} - \mathbf{R}$, uniqueness of the dual zero, and cycle–dual
  correspondence.
- `bP_D_mul_bR`, `bR_mul_bP_D`, `one_sub_bP_D_mul_bR`, `two_smul_bQ_mul_bP_D`,
  `neg_bQ_mul_one_sub_bR`, `half_id_add_bT_eq`, `half_id_add_bT_mul_inv`,
  `inv_mul_half_id_add_bT`, `opInv_half_id_add_bT`,
  `half_id_add_bT_one_sub_of_mem_bD_orthogonal`, `one_sub_half_id_add_bT_of_mem_bD_orthogonal`:
  algebraic identities and inversion formulas for $P_{\mathbf{\Delta}}$, $\mathbf{Q}$, and
  $\mathbf{T}$.
- `range_one_sub_bR_eq_bD_orthogonal`, `range_one_sub_bR_adjoint_eq_bD_orthogonal`: range
  identities $\mathrm{ran}(\mathrm{Id} - \mathbf{R}^*) = \mathrm{ran}(\mathrm{Id} - \mathbf{R})
  = \mathbf{\Delta}^\perp$.

## Source correspondence

- `finalandarxiv.tex`: Section 2 (, lines 752–1026)
  and the shift-range identity in Section 3 (lines 1276–1277, 1288).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2012_04784

open Set
open scoped InnerProductSpace MonotoneOperator

section BasicShiftProperties

variable (m : ℕ) [NeZero m] (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma one_le_m : 1 ≤ m :=
  Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)

/-- The circular right-shift operator `bR m X` is a linear isometry. -/
theorem isometry_bR : Isometry (bR m X) := by
  rw [bR_def]
  exact MonotoneOperator.isometry_circularShiftCLM m X

/-- The circular right-shift operator `bR m X` has order dividing `m`: `bR m X ^ m = 1`. -/
theorem pow_bR_eq_one : bR m X ^ m = 1 := by
  rw [bR_def]
  exact MonotoneOperator.pow_circularShiftCLM_eq_one m X

/-- Coordinatewise action of powers of `bR m X`. -/
@[simp]
theorem pow_bR_apply (k : ℕ) (x : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    (bR m X ^ k) x i = x (i - Fin.ofNat m k) := by
  rw [bR_def, MonotoneOperator.pow_circularShiftCLM_apply, Fin.ofNat_eq_cast]

/-- The fixed-point subspace of `bR m X` equals the diagonal subspace `bD m X`. -/
theorem fixSubmodule_bR_eq_bD : MonotoneOperator.fixSubmodule (bR m X) = bD m X := by
  rw [bR_def, bD_def]
  exact MonotoneOperator.fixSubmodule_circularShiftCLM_eq_diagonalSubmodule m X

/-- The averaging projector `bP_D m X` is idempotent. -/
theorem bP_D_mul_bP_D : bP_D m X * bP_D m X = bP_D m X := by
  rw [bP_D_def]
  exact MonotoneOperator.avgProj_mul_avgProj (one_le_m m) (pow_bR_eq_one m X)

/-- The adjoint of the circular right-shift `bR m X` is the circular left-shift
`(bR m X).adjoint x i = x (i + 1)`. -/
@[simp]
theorem bR_adjoint_apply [CompleteSpace X] (x : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    (bR m X).adjoint x i = x (i + 1) := by
  rw [bR_def]
  exact MonotoneOperator.adjoint_circularShiftCLM_apply m X x i

/-- The averaging projector `bP_D m X` is self-adjoint. -/
theorem bP_D_adjoint [CompleteSpace X] : (bP_D m X).adjoint = bP_D m X := by
  rw [bP_D_def]
  exact MonotoneOperator.adjoint_avgProj (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X)

/-- Pointwise evaluation of `1 - bP_D m X`. -/
@[simp]
theorem one_sub_bP_D_apply (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bP_D m X) x =
      x - bP_D m X x :=
  rfl

/-- On a complete Hilbert space `X`, the nearest-point projection onto `(bD m X)ᗮ` is
`1 - bP_D m X`. -/
@[simp]
theorem nearestPointProj_bD_orthogonal_eq [CompleteSpace X]
    (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    Metric.nearestPointProj ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) x =
      x - bP_D m X x := by
  have hunp : x ∈ Metric.unpSet ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex
      ⟨0, (bD m X)ᗮ.zero_mem⟩ (Submodule.isClosed_orthogonal (bD m X)) (bD m X)ᗮ.convex]
    trivial
  have hmem :
      x - bP_D m X x ∈
        Metric.metricProjSet ((bD m X)ᗮ : Set (PiLp 2 (fun _ : Fin m ↦ X))) x := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero (bD m X)ᗮ.convex]
    have hxP : x - bP_D m X x ∈ (bD m X)ᗮ := by
      rw [← fixSubmodule_bR_eq_bD m X,
        MonotoneOperator.orthogonal_fixSubmodule_eq_ker_avgProj (isometry_bR m X)
          (one_le_m m) (pow_bR_eq_one m X),
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, ← bP_D_def]
      have hidem : bP_D m X (bP_D m X x) = bP_D m X x :=
        congrArg (fun T ↦ T x) (bP_D_mul_bP_D m X)
      rw [hidem, sub_self]
    refine ⟨hxP, fun y hy ↦ ?_⟩
    have hdiff : x - (x - bP_D m X x) = bP_D m X x := sub_sub_cancel x (bP_D m X x)
    have hPx_mem : bP_D m X x ∈ bD m X := by
      rw [← fixSubmodule_bR_eq_bD m X, bP_D_def]
      exact MonotoneOperator.avgProj_apply_mem_fixSubmodule (one_le_m m) (pow_bR_eq_one m X) x
    have hy_sub : y - (x - bP_D m X x) ∈ (bD m X)ᗮ := (bD m X)ᗮ.sub_mem hy hxP
    rw [hdiff]
    exact le_of_eq ((Submodule.mem_orthogonal (bD m X) _).mp hy_sub (bP_D m X x) hPx_mem)
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem).symm

/-- Range identity `ran(1 - bR) = bD⊥`. -/
theorem range_one_sub_bR_eq_bD_orthogonal :
    (LinearMap.range
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          bR m X).toLinearMap : Set (PiLp 2 (fun _ : Fin m ↦ X))) =
      ((bD m X)ᗮ : Set _) := by
  rw [← fixSubmodule_bR_eq_bD m X]
  exact MonotoneOperator.range_one_sub_eq_orthogonal_fixSubmodule
    (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X)

/-- Submodule range identity `ran(1 - bR) = bD⊥`. -/
theorem linearMap_range_one_sub_bR_eq_bD_orthogonal :
    LinearMap.range
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          bR m X).toLinearMap =
      (bD m X)ᗮ :=
  SetLike.coe_injective (range_one_sub_bR_eq_bD_orthogonal m X)

/-- Range identity `ran(1 - bR^*) = bD⊥`. -/
theorem range_one_sub_bR_adjoint_eq_bD_orthogonal [CompleteSpace X] :
    (LinearMap.range
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          (bR m X).adjoint).toLinearMap : Set (PiLp 2 (fun _ : Fin m ↦ X))) =
      ((bD m X)ᗮ : Set _) := by
  rw [← fixSubmodule_bR_eq_bD m X]
  exact MonotoneOperator.range_one_sub_adjoint_eq_orthogonal_fixSubmodule
    (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X)

/-- Submodule range identity `ran(1 - bR^*) = bD⊥`. -/
theorem linearMap_range_one_sub_bR_adjoint_eq_bD_orthogonal [CompleteSpace X] :
    LinearMap.range
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
          (bR m X).adjoint).toLinearMap =
      (bD m X)ᗮ :=
  SetLike.coe_injective (range_one_sub_bR_adjoint_eq_bD_orthogonal m X)

end BasicShiftProperties

section CycleProjections

variable {m : ℕ} {X : Type*}

private lemma fin_ofNat_val_eq_self [NeZero m] (a : Fin m) : Fin.ofNat m a.val = a := by
  ext
  exact Nat.mod_eq_of_lt a.isLt

private lemma fin_ofNat_succ [NeZero m] (k : ℕ) :
    Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod]

private lemma fin_sub_one_val_succ [NeZero m] {d : Fin m} (hd : d ≠ 0) :
    (d - 1).val + 1 = d.val := by
  have hm : 1 < m := by
    by_contra hle
    have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hm1 : m = 1 := by omega
    subst hm1
    exact hd (Subsingleton.elim d 0)
  have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt hm
  have hlt : (d - 1).val + 1 < m := by
    by_contra hge
    have hle : (d - 1).val + 1 ≤ m := (d - 1).isLt
    have heq : (d - 1).val + 1 = m := le_antisymm hle (not_lt.mp hge)
    have hzero : (d - 1) + 1 = 0 := by
      ext
      rw [Fin.val_add, h1, heq, Nat.mod_self, Fin.val_zero]
    rw [sub_add_cancel] at hzero
    exact hd hzero
  have hval : ((d - 1) + 1).val = (d - 1).val + 1 := by
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
  simpa [sub_add_cancel] using hval.symm

private lemma fin_neg_one_val_succ [NeZero m] : ((-1 : Fin m).val) + 1 = m := by
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hm : m = 1
  · subst hm
    simp
  · have hm1 : 1 < m := Nat.lt_of_le_of_ne hpos (Ne.symm hm)
    have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt hm1
    have h10 : (1 : Fin m) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [h1, Fin.val_zero] at hv
      exact Nat.one_ne_zero hv
    rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ False.elim (h10 h)), h1]
    omega

/-- Stepping `cyclicStep C (i + 1) k` from the `i`-th coordinate of a cycle `z ∈ bZ C` recovers
`z (i + Fin.ofNat m k)`. -/
theorem cyclicStep_apply_of_mem_bZ [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {z : PiLp 2 (fun _ : Fin m ↦ X)} (hz : z ∈ bZ C) (i : Fin m) (k : ℕ) :
    cyclicStep C (i + 1) k (z i) = z (i + Fin.ofNat m k) := by
  have hcoord := (mem_bZ_iff_coord hC).mp hz
  induction k with
  | zero =>
      rw [cyclicStep_zero]
      have hz0 : Fin.ofNat m 0 = 0 := rfl
      rw [hz0, add_zero]
  | succ k ih =>
      rw [cyclicStep_succ, ih]
      have hidx1 : (i + 1) + Fin.ofNat m k = i + Fin.ofNat m (k + 1) := by
        rw [fin_ofNat_succ]
        abel
      have hidx2 : i + Fin.ofNat m k = (i + Fin.ofNat m (k + 1)) - 1 := by
        rw [fin_ofNat_succ]
        abel
      rw [hidx1, hidx2, ← hcoord (i + Fin.ofNat m (k + 1))]

/-- Membership in `fixedSetF C i` is equivalent to being the `i`-th coordinate of a cycle
`z ∈ bZ C`. -/
theorem mem_fixedSetF_iff_exists_mem_bZ [NeZero m] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {i : Fin m} {x : X} :
    x ∈ fixedSetF C i ↔ ∃ z ∈ bZ C, z i = x := by
  constructor
  · intro hx
    rw [mem_fixedSetF_iff, cyclicProj_apply] at hx
    let z : PiLp 2 (fun _ : Fin m ↦ X) :=
      WithLp.toLp 2 (fun j : Fin m ↦ cyclicStep C (i + 1) (j - i).val x)
    refine ⟨z, (mem_bZ_iff_coord hC).mpr fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        have hm_eq : ((-1 : Fin m).val) + 1 = m := fin_neg_one_val_succ
        have hm_succ : cyclicStep C (j + 1) m x =
            cyclicStep C (j + 1) ((-1 : Fin m).val + 1) x :=
          congrArg (fun n ↦ cyclicStep C (j + 1) n x) hm_eq.symm
        have hidx : (j + 1) + Fin.ofNat m (-1 : Fin m).val = j := by
          rw [fin_ofNat_val_eq_self]
          abel
        have hprev : ((j - 1) - j : Fin m) = (-1 : Fin m) := by abel
        change cyclicStep C (j + 1) (j - j).val x =
          Metric.nearestPointProj (C j) (cyclicStep C (j + 1) ((j - 1) - j).val x)
        rw [sub_self, Fin.val_zero, cyclicStep_zero, hprev]
        conv_lhs => rw [← hx, hm_succ, cyclicStep_succ, hidx]
      · have hne : j - i ≠ 0 := sub_ne_zero.mpr hj
        have hk : ((j - i) - 1).val + 1 = (j - i).val := fin_sub_one_val_succ hne
        have hprev : ((j - 1) - i : Fin m) = (j - i) - 1 := by abel
        have hidx : (i + 1) + Fin.ofNat m ((j - 1) - i).val = j := by
          rw [fin_ofNat_val_eq_self]
          abel
        change cyclicStep C (i + 1) (j - i).val x =
          Metric.nearestPointProj (C j) (cyclicStep C (i + 1) ((j - 1) - i).val x)
        rw [← hk, ← hprev, cyclicStep_succ, hidx]
    · change cyclicStep C (i + 1) (i - i).val x = x
      rw [sub_self, Fin.val_zero, cyclicStep_zero]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_fixedSetF_iff, cyclicProj_apply, cyclicStep_apply_of_mem_bZ hC hz]
    have hmm : Fin.ofNat m m = 0 := by
      ext
      simp
    rw [hmm, add_zero]

/-- Each fixed-point set `fixedSetF C i` is the `i`-th coordinate projection of `bZ C`. -/
theorem fixedSetF_eq_image_bZ [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C) (i : Fin m) :
    fixedSetF C i = (fun z : PiLp 2 (fun _ : Fin m ↦ X) ↦ z i) '' bZ C := by
  ext x
  exact mem_fixedSetF_iff_exists_mem_bZ hC

end CycleProjections

section SkewDisplacementProperties

variable (m : ℕ) [NeZero m] (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The skew-symmetric displacement operator `bT m X` satisfies `(bT m X).adjoint = -bT m X`. -/
theorem bT_adjoint [CompleteSpace X] : (bT m X).adjoint = -bT m X := by
  rw [bT_def]
  exact MonotoneOperator.adjoint_skewDispOp (isometry_bR m X) (pow_bR_eq_one m X)

/-- `bT m X` defines a maximally monotone single-valued operator. -/
theorem isMaximalMonotone_bT :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun ⇑(bT m X)) := by
  rw [bT_def]
  exact MonotoneOperator.isMaximalMonotone_skewDispOp (isometry_bR m X) (pow_bR_eq_one m X)

/-- Range inclusion `ran(bT) ⊆ bD⊥` as a submodule inequality. -/
theorem range_bT_le_bD_orthogonal :
    LinearMap.range (bT m X).toLinearMap ≤ (bD m X)ᗮ := by
  rintro _ ⟨x, rfl⟩
  rw [← SetLike.mem_coe, bT_def, ← fixSubmodule_bR_eq_bD m X]
  exact MonotoneOperator.skewDispOp_mem_orthogonal_fixSubmodule
    (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X) x

/-- Explicit formula for the inverse of `1 - bR`:
`(1 - bR)⁻¹ = (1/2) • 1 + bT + N_{bD⊥}`. -/
theorem opInv_one_sub_bR_eq :
    MonotoneOperator.opInv
        (MonotoneOperator.ofFun
          ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)) =
      MonotoneOperator.opAdd
        (MonotoneOperator.ofFun
          ⇑((1 / 2 : ℝ) •
              (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
            bT m X))
        (VariationalAnalysis.convexNormalCone
          (((bD m X)ᗮ : Submodule ℝ (PiLp 2 (fun _ : Fin m ↦ X))) : Set _)) := by
  rw [bT_def, ← fixSubmodule_bR_eq_bD m X]
  exact MonotoneOperator.opInv_one_sub_eq_opAdd_convexNormalCone
    (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X)

/-- `(1 - bR)⁻¹` is `(1/2)`-strongly monotone. -/
theorem isSetStronglyMonotone_opInv_one_sub_bR :
    MonotoneOperator.IsSetStronglyMonotone (1 / 2 : ℝ)
      (MonotoneOperator.opInv
        (MonotoneOperator.ofFun
          ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
            bR m X))) :=
  MonotoneOperator.isSetStronglyMonotone_opInv_one_sub (isometry_bR m X)

end SkewDisplacementProperties

section AttouchTheraDuality

variable {m : ℕ} [NeZero m] {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Every value of `bT m X` is orthogonal to itself: `⟪x, bT m X x⟫_ℝ = 0`. -/
theorem inner_bT_self (x : PiLp 2 (fun _ : Fin m ↦ X)) : ⟪x, bT m X x⟫_ℝ = 0 := by
  rw [bT_def]
  exact MonotoneOperator.inner_skewDispOp_self (isometry_bR m X) (pow_bR_eq_one m X) x

/-- Range inclusion `ran(bT) ⊆ bD⊥` in element form. -/
theorem bT_mem_bD_orthogonal (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    bT m X x ∈ ((bD m X : Submodule ℝ _)ᗮ : Set _) := by
  rw [bT_def, ← fixSubmodule_bR_eq_bD m X]
  exact MonotoneOperator.skewDispOp_mem_orthogonal_fixSubmodule
    (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X) x

/-- Primal Attouch–Théra reformulation of cycle membership:
`z ∈ bZ C ↔ 0 ∈ N_{bC}(z) + (1 - bR)(z)`. -/
theorem mem_bZ_iff_zero_mem_opAdd [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {z : PiLp 2 (fun _ : Fin m ↦ X)} :
    z ∈ bZ C ↔
      (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈
        MonotoneOperator.opAdd (VariationalAnalysis.convexNormalCone (bC C))
          (MonotoneOperator.ofFun
            ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
              bR m X)) z := by
  obtain ⟨hCb_ne, hCb_cl, hCb_cv⟩ := hC.bC_props
  rw [mem_bZ_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · intro hz
    have hnc : bR m X z - z ∈ VariationalAnalysis.convexNormalCone (bC C) z := by
      have hsub := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        hCb_ne hCb_cl hCb_cv (bR m X z)
      simpa [hz] using hsub
    refine ⟨bR m X z - z, hnc,
      ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) z,
      rfl, ?_⟩
    simp
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv
    have hu_eq : u = bR m X z - z := by
      rw [hv] at huv
      change u + (z - bR m X z) = 0 at huv
      rw [eq_neg_of_add_eq_zero_left huv, neg_sub]
    have hz_mem : z ∈ bC C := (VariationalAnalysis.mem_convexNormalCone_iff.mp hu).1
    rw [hu_eq] at hu
    have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq
      hCb_ne hCb_cl hCb_cv hz_mem).mp hu
    simpa [add_sub_cancel] using hproj

/-- Attouch–Théra dual operator `N_{bC}⁻¹ + (1 - bR)⁻¹`. -/
noncomputable def atDualOp (C : Fin m → Set X) :
    PiLp 2 (fun _ : Fin m ↦ X) → Set (PiLp 2 (fun _ : Fin m ↦ X)) :=
  MonotoneOperator.opAdd
    (MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)))
    (MonotoneOperator.opInv
      (MonotoneOperator.ofFun
        ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)))

/-- Definitional unfolding of `atDualOp`. -/
theorem atDualOp_def (C : Fin m → Set X) :
    atDualOp C =
      MonotoneOperator.opAdd
        (MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)))
        (MonotoneOperator.opInv
          (MonotoneOperator.ofFun
            ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
              bR m X))) := by
  rfl

/-- Evaluation of `atDualOp`. -/
theorem atDualOp_apply (C : Fin m → Set X) (y : PiLp 2 (fun _ : Fin m ↦ X)) :
    atDualOp C y =
      MonotoneOperator.opAdd
        (MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)))
        (MonotoneOperator.opInv
          (MonotoneOperator.ofFun
            ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
              bR m X))) y := by
  rfl

/-- Characterization of zeros of the Attouch–Théra dual problem. -/
theorem zero_mem_atDualOp_iff {C : Fin m → Set X} {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ atDualOp C y ↔
      (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)))
          (MonotoneOperator.opInv
            (MonotoneOperator.ofFun
              ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
                bR m X))) y :=
  Iff.rfl

/-- The Attouch–Théra dual problem has at most one solution. -/
theorem unique_zero_ATdual {C : Fin m → Set X}
    {y₁ y₂ : PiLp 2 (fun _ : Fin m ↦ X)}
    (hy₁ : (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ atDualOp C y₁)
    (hy₂ : (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ atDualOp C y₂) :
    y₁ = y₂ := by
  rw [zero_mem_atDualOp_iff, MonotoneOperator.mem_opAdd_iff] at hy₁ hy₂
  rcases hy₁ with ⟨u₁, hu₁, v₁, hv₁, huv₁⟩
  rcases hy₂ with ⟨u₂, hu₂, v₂, hv₂, huv₂⟩
  have hmono :
      MonotoneOperator.IsSetMonotone
        (MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C))) :=
    MonotoneOperator.isSetMonotone_opInv (MonotoneOperator.isSetMonotone_convexNormalCone (bC C))
  have h1 : 0 ≤ ⟪y₁ - y₂, u₁ - u₂⟫_ℝ := hmono hu₁ hu₂
  have h2 : (1 / 2 : ℝ) * ‖y₁ - y₂‖ ^ 2 ≤ ⟪y₁ - y₂, v₁ - v₂⟫_ℝ :=
    (MonotoneOperator.isSetStronglyMonotone_iff.mp
      (isSetStronglyMonotone_opInv_one_sub_bR m X)) hv₁ hv₂
  have hsum_zero : (u₁ - u₂) + (v₁ - v₂) = 0 := by
    calc
      (u₁ - u₂) + (v₁ - v₂) = (u₁ + v₁) - (u₂ + v₂) := by abel
      _ = 0 - 0 := by rw [huv₁, huv₂]
      _ = 0 := sub_zero 0
  have hle : (1 / 2 : ℝ) * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by
    calc
      (1 / 2 : ℝ) * ‖y₁ - y₂‖ ^ 2 ≤ ⟪y₁ - y₂, u₁ - u₂⟫_ℝ + ⟪y₁ - y₂, v₁ - v₂⟫_ℝ := by
        linarith
      _ = ⟪y₁ - y₂, (u₁ - u₂) + (v₁ - v₂)⟫_ℝ := (inner_add_right _ _ _).symm
      _ = 0 := by rw [hsum_zero, inner_zero_right]
  have hnorm_sq : ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith
  have hnorm : ‖y₁ - y₂‖ = 0 := by
    nlinarith [norm_nonneg (y₁ - y₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- If `z ∈ bZ C`, then `bR m X z - z` is the unique solution of the Attouch–Théra dual
problem. -/
theorem cycletodual [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {z : PiLp 2 (fun _ : Fin m ↦ X)} (hz : z ∈ bZ C) :
    (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ atDualOp C (bR m X z - z) ∧
      ∀ y : PiLp 2 (fun _ : Fin m ↦ X),
        (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ atDualOp C y → y = bR m X z - z := by
  have hz_primal := (mem_bZ_iff_zero_mem_opAdd hC).mp hz
  rw [MonotoneOperator.mem_opAdd_iff] at hz_primal
  rcases hz_primal with ⟨u, hu, v, hv, huv⟩
  rw [MonotoneOperator.mem_ofFun_iff] at hv
  have hu_eq : u = bR m X z - z := by
    rw [hv] at huv
    change u + (z - bR m X z) = 0 at huv
    rw [eq_neg_of_add_eq_zero_left huv, neg_sub]
  rw [hu_eq] at hu
  have h_sol : (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ atDualOp C (bR m X z - z) := by
    rw [zero_mem_atDualOp_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨z, MonotoneOperator.mem_opInv_iff.mpr hu, -z, ?_, add_neg_cancel z⟩
    rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, map_neg]
    change bR m X z - z = -(z - bR m X z)
    rw [neg_sub]
  exact ⟨h_sol, fun y hy ↦ unique_zero_ATdual hy h_sol⟩

/-- If `y` solves the Attouch–Théra dual problem, then `bZ C` is nonempty and equals
`N_{bC}⁻¹(y) ∩ -(1 - bR)⁻¹(y)`. -/
theorem dualtocycles [CompleteSpace X] {C : Fin m → Set X} (hC : IsConvexSetFamily C)
    {y : PiLp 2 (fun _ : Fin m ↦ X)}
    (hy : (0 : PiLp 2 (fun _ : Fin m ↦ X)) ∈ atDualOp C y) :
    (bZ C).Nonempty ∧
      bZ C =
        MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)) y ∩
          (fun z ↦ -z) ''
            MonotoneOperator.opInv
              (MonotoneOperator.ofFun
                ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
                  bR m X)) y := by
  have hsub :
      MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)) y ∩
          (fun z ↦ -z) ''
            MonotoneOperator.opInv
              (MonotoneOperator.ofFun
                ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
                  bR m X)) y ⊆
        bZ C := by
    rintro z ⟨hz_nc, w, hw_inv, rfl⟩
    rw [MonotoneOperator.mem_opInv_iff] at hz_nc hw_inv
    rw [MonotoneOperator.mem_ofFun_iff] at hw_inv
    rw [mem_bZ_iff_zero_mem_opAdd hC, MonotoneOperator.mem_opAdd_iff]
    refine ⟨y, hz_nc,
      ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) (-w),
      rfl, ?_⟩
    rw [map_neg, hw_inv, add_neg_cancel]
  have hne_inter :
      (MonotoneOperator.opInv (VariationalAnalysis.convexNormalCone (bC C)) y ∩
          (fun z ↦ -z) ''
            MonotoneOperator.opInv
              (MonotoneOperator.ofFun
                ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) -
                  bR m X)) y).Nonempty := by
    have hy' := hy
    rw [zero_mem_atDualOp_iff, MonotoneOperator.mem_opAdd_iff] at hy'
    rcases hy' with ⟨u, hu, v, hv, huv⟩
    have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
    refine ⟨u, hu, -u, ?_, neg_neg u⟩
    rwa [← hv_eq]
  rcases hne_inter with ⟨z₀, hz₀⟩
  have hne : (bZ C).Nonempty := ⟨z₀, hsub hz₀⟩
  refine ⟨hne, subset_antisymm ?_ hsub⟩
  intro z hz
  have hy_eq : y = bR m X z - z := (cycletodual hC hz).2 y hy
  have hz_primal := (mem_bZ_iff_zero_mem_opAdd hC).mp hz
  rw [MonotoneOperator.mem_opAdd_iff] at hz_primal
  rcases hz_primal with ⟨u, hu, v, hv, huv⟩
  rw [MonotoneOperator.mem_ofFun_iff] at hv
  have hu_eq : u = y := by
    rw [hv] at huv
    change u + (z - bR m X z) = 0 at huv
    rw [hy_eq, eq_neg_of_add_eq_zero_left huv, neg_sub]
  rw [hu_eq] at hu
  refine ⟨MonotoneOperator.mem_opInv_iff.mpr hu, -z, ?_, neg_neg z⟩
  rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff, map_neg]
  change y = -(z - bR m X z)
  rw [neg_sub, hy_eq]

end AttouchTheraDuality

section ShiftIdentities

variable (m : ℕ) [NeZero m] (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- `bP_D * bR = bP_D`. -/
theorem bP_D_mul_bR : bP_D m X * bR m X = bP_D m X := by
  rw [bP_D_def]
  exact MonotoneOperator.avgProj_comp_eq_self (one_le_m m) (pow_bR_eq_one m X)

/-- `bR * bP_D = bP_D`. -/
theorem bR_mul_bP_D : bR m X * bP_D m X = bP_D m X := by
  rw [bP_D_def]
  exact MonotoneOperator.comp_avgProj_eq_self (one_le_m m) (pow_bR_eq_one m X)

/-- `(1 - bP_D) * bR = bR - bP_D`. -/
theorem one_sub_bP_D_mul_bR :
    ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bP_D m X) * bR m X =
      bR m X - bP_D m X := by
  rw [sub_mul, one_mul, bP_D_mul_bR]

/-- `bQ` commutes with `bR`. -/
theorem commute_bQ_bR : Commute (bQ m X) (bR m X) := by
  rw [bQ_def]
  exact MonotoneOperator.commute_weightShiftOp_self (bR m X) m

/-- `bQ` commutes with `bP_D`. -/
theorem commute_bQ_bP_D : Commute (bQ m X) (bP_D m X) := by
  rw [bQ_def, bP_D_def]
  change MonotoneOperator.weightShiftOp (bR m X) m * MonotoneOperator.avgProj (bR m X) m =
    MonotoneOperator.avgProj (bR m X) m * MonotoneOperator.weightShiftOp (bR m X) m
  rw [MonotoneOperator.avgProj_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (MonotoneOperator.commute_weightShiftOp_self (bR m X) m).pow_right k

/-- `2 • bQ * bP_D = (m - 1) • bP_D`. -/
theorem two_smul_bQ_mul_bP_D :
    (2 : ℝ) • bQ m X * bP_D m X = ((m : ℝ) - 1) • bP_D m X := by
  rw [bQ_def, bP_D_def]
  exact MonotoneOperator.two_smul_weightShiftOp_comp_avgProj (one_le_m m) (pow_bR_eq_one m X)

/-- `-(bQ * (1 - bR)) = 1 - bP_D`. -/
theorem neg_bQ_mul_one_sub_bR :
    -(bQ m X * ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)) =
      1 - bP_D m X := by
  rw [bQ_def, bP_D_def]
  exact MonotoneOperator.neg_weightShiftOp_comp_one_sub (one_le_m m) (pow_bR_eq_one m X)

/-- `-((1 - bR) * bQ) = 1 - bP_D`. -/
theorem neg_one_sub_mul_bQ :
    -(((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) * bQ m X) =
      1 - bP_D m X := by
  rw [bQ_def, bP_D_def]
  exact MonotoneOperator.neg_one_sub_comp_weightShiftOp (one_le_m m) (pow_bR_eq_one m X)

/-- `(1/2) • 1 + bT = (m / 2) • bP_D - bQ`. -/
theorem half_id_add_bT_eq :
    (1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X =
      ((m : ℝ) / 2) • bP_D m X - bQ m X := by
  rw [bT_def, bP_D_def, bQ_def]
  exact MonotoneOperator.skewDispOp_eq_sub_weightShiftOp (bR m X) (one_le_m m)

/-- Right inverse identity `((1/2) • 1 + bT) * (1 - bR + 2 • bP_D) = 1`. -/
theorem half_id_add_bT_mul_inv :
    ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X) *
        ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X +
          (2 : ℝ) • bP_D m X) =
      1 := by
  rw [bT_def, bP_D_def]
  exact MonotoneOperator.half_id_add_skewDispOp_mul_inv (one_le_m m) (pow_bR_eq_one m X)

/-- Left inverse identity `(1 - bR + 2 • bP_D) * ((1/2) • 1 + bT) = 1`. -/
theorem inv_mul_half_id_add_bT :
    ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X +
          (2 : ℝ) • bP_D m X) *
        ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          bT m X) =
      1 := by
  rw [bT_def, bP_D_def]
  exact MonotoneOperator.inv_mul_half_id_add_skewDispOp (one_le_m m) (pow_bR_eq_one m X)

/-- Operator inverse formula `opInv (ofFun ((1/2) • 1 + bT)) = ofFun (1 - bR + 2 • bP_D)`. -/
theorem opInv_half_id_add_bT :
    MonotoneOperator.opInv
        (MonotoneOperator.ofFun
          ⇑((1 / 2 : ℝ) •
              (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
            bT m X)) =
      MonotoneOperator.ofFun
        ⇑((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X +
          (2 : ℝ) • bP_D m X) := by
  rw [bT_def, bP_D_def]
  exact MonotoneOperator.opInv_half_id_add_skewDispOp (one_le_m m) (pow_bR_eq_one m X)

/-- Pointwise inverse formula: `((1/2) • 1 + bT) ((1 - bR + 2 • bP_D) x) = x`. -/
theorem half_id_add_bT_comp_inv_apply (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X)
        (((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X +
          (2 : ℝ) • bP_D m X) x) = x := by
  exact congrArg (fun T ↦ T x) (half_id_add_bT_mul_inv m X)

/-- Pointwise inverse formula: `(1 - bR + 2 • bP_D) (((1/2) • 1 + bT) x) = x`. -/
theorem inv_comp_half_id_add_bT_apply (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X +
          (2 : ℝ) • bP_D m X)
        (((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          bT m X) x) = x := by
  exact congrArg (fun T ↦ T x) (inv_mul_half_id_add_bT m X)

/-- Restriction to `bD⊥`: `((1/2) • 1 + bT) ((1 - bR) y) = y` for `y ∈ (bD m X)ᗮ`. -/
theorem half_id_add_bT_one_sub_of_mem_bD_orthogonal
    {y : PiLp 2 (fun _ : Fin m ↦ X)} (hy : y ∈ (bD m X)ᗮ) :
    ((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) + bT m X)
        (((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X) y) =
      y := by
  rw [bT_def]
  rw [← fixSubmodule_bR_eq_bD m X] at hy
  exact MonotoneOperator.half_id_add_skewDispOp_one_sub_apply_of_mem_orthogonal
    (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X) hy

/-- Restriction to `bD⊥`: `(1 - bR) (((1/2) • 1 + bT) y) = y` for `y ∈ (bD m X)ᗮ`. -/
theorem one_sub_half_id_add_bT_of_mem_bD_orthogonal
    {y : PiLp 2 (fun _ : Fin m ↦ X)} (hy : y ∈ (bD m X)ᗮ) :
    ((1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) - bR m X)
        (((1 / 2 : ℝ) • (1 : PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X)) +
          bT m X) y) = y := by
  rw [bT_def]
  rw [← fixSubmodule_bR_eq_bD m X] at hy
  exact MonotoneOperator.one_sub_half_id_add_skewDispOp_apply_of_mem_orthogonal
    (isometry_bR m X) (one_le_m m) (pow_bR_eq_one m X) hy

end ShiftIdentities

end Papers.arxiv_2012_04784
