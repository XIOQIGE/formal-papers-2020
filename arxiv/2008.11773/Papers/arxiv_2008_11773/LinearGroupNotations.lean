module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularGroup
public import Papers.arxiv_2008_11773.ElementaryRelations
public import Papers.arxiv_2008_11773.WordCommutatorLength

/-!
# Triangular, Diagonal, and Bounded Subgroups and Commutator Widths

Sections 2.2–2.3 and adjacent unitriangular kernels `U_k`, `V_k` from Section 3 of Pavel
Gvozdevsky, *Commutator lengths in general linear group over a skew-field* (`arXiv:2008.11773v3`):
`upperTriangularSubgroup` ($B$), `lowerTriangularSubgroup` ($B^-$), normalizers, intersections,
`transvectionUnit_mem_upperUnitriangularGroup`, `transvectionUnit_mem_lowerUnitriangularGroup` and
$U, V \le E(n, R)$, $U_k$, $V_k$, $H_{\le \kappa}$, and commutator widths $c, C, C'$ with `+ 1`
central bounds.

## Source correspondence
Anchored to `main.tex` (`arXiv:2008.11773v3`, lines 267–303 and 325–329).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2008_11773

/-! ### Triangular subgroups `B`, `B⁻` over a division ring -/
section TriangularSubgroups

private lemma blockTriangular_inv_of_injective {m α D : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] [DivisionRing D] {b : m → α} (hb : Function.Injective b)
    {M N : Matrix m m D} (hM : M.BlockTriangular b) (hNM : N * M = 1) : N.BlockTriangular b := by
  have hmain : ∀ c : ℕ, ∀ i j : m,
      (Finset.univ.filter (fun k : m ↦ b k < b j)).card ≤ c → b j < b i → N i j = 0 := by
    intro c; induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro i j hcard hij
      have hprod : ∀ p : m, b j ≤ b p → (N * M) p j = N p j * M j j := fun p hjp ↦ by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
        rcases lt_trichotomy (b k) (b j) with h1 | h2 | h3
        · have hsub : (Finset.univ.filter (fun x : m ↦ b x < b k)).card < c := lt_of_lt_of_le
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_trans (Finset.mem_filter.mp hx).2 h1⟩,
              fun heq ↦ by
                have hk : k ∈ Finset.univ.filter (fun x : m ↦ b x < b j) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩
                rw [← heq] at hk; exact lt_irrefl (b k) (Finset.mem_filter.mp hk).2⟩)) hcard
          rw [ih _ hsub p k le_rfl (lt_of_lt_of_le h1 hjp), zero_mul]
        · exact absurd (hb h2) hkj
        · rw [hM h3, mul_zero]
      exact (mul_eq_zero.mp (by
        have h2 := hprod i hij.le; rw [hNM, Matrix.one_apply_ne (fun h ↦ hij.ne
          (congrArg b h.symm))] at h2; exact h2.symm)).resolve_right (right_ne_zero_of_mul_eq_one
        (by have h1 := hprod j le_rfl; rw [hNM, Matrix.one_apply_eq] at h1; exact h1.symm))
  exact fun i j hij ↦ hmain _ i j le_rfl hij

private lemma blockTriangular_mul_diag {m α R : Type*} [Fintype m] [LinearOrder α] [Ring R]
    {b : m → α} (hb : Function.Injective b) {A B : Matrix m m R}
    (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) (i : m) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rcases lt_trichotomy (b k) (b i) with hlt | heq | hgt
  · rw [hA hlt, zero_mul]
  · exact absurd (hb heq) hki
  · rw [hB hgt, mul_zero]

private lemma blockTriangular_diag_mul_inv {m α D : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] [DivisionRing D] {b : m → α} (hb : Function.Injective b) {g : GL m D}
    (hg : (g : Matrix m m D).BlockTriangular b)
    (hginv : ((g⁻¹ : GL m D) : Matrix m m D).BlockTriangular b) (i : m) :
    (g : Matrix m m D) i i * ((g⁻¹ : GL m D) : Matrix m m D) i i = 1 ∧
      ((g⁻¹ : GL m D) : Matrix m m D) i i * (g : Matrix m m D) i i = 1 :=
  ⟨by rw [← blockTriangular_mul_diag hb hg hginv i, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.one_apply_eq],
   by rw [← blockTriangular_mul_diag hb hginv hg i, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.one_apply_eq]⟩

private def blockTriangularSubgroup (m : Type*) {α : Type*} (D : Type*) [Fintype m]
    [DecidableEq m] [LinearOrder α] [DivisionRing D] (b : m → α) (hb : Function.Injective b) :
    Subgroup (GL m D) where
  carrier := {g : GL m D | (g : Matrix m m D).BlockTriangular b}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' {a b'} ha hb' := by
    change ((a * b' : GL m D) : Matrix m m D).BlockTriangular b
    rw [Units.val_mul]; exact Matrix.BlockTriangular.mul ha hb'
  inv_mem' {a} ha := blockTriangular_inv_of_injective hb ha
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

/-- The subgroup `B ≤ GL m D` of upper triangular matrices over a division ring `D`. -/
def upperTriangularSubgroup (m D : Type*) [Fintype m] [LinearOrder m] [DivisionRing D] :
    Subgroup (GL m D) := blockTriangularSubgroup m D id Function.injective_id
/-- Definitional characterization of `upperTriangularSubgroup`. -/
theorem upperTriangularSubgroup_def (m D : Type*) [Fintype m] [LinearOrder m] [DivisionRing D] :
    (upperTriangularSubgroup m D : Set (GL m D)) =
      {g : GL m D | (g : Matrix m m D).IsUpperTriangular} := by rfl
@[simp, grind =] theorem mem_upperTriangularSubgroup_iff {m D : Type*} [Fintype m] [LinearOrder m]
    [DivisionRing D] {g : GL m D} :
    g ∈ upperTriangularSubgroup m D ↔ (g : Matrix m m D).IsUpperTriangular := Iff.rfl
/-- The subgroup `B⁻ ≤ GL m D` of lower triangular matrices over a division ring `D`. -/
def lowerTriangularSubgroup (m D : Type*) [Fintype m] [LinearOrder m] [DivisionRing D] :
    Subgroup (GL m D) := blockTriangularSubgroup m D OrderDual.toDual OrderDual.toDual.injective
/-- Definitional characterization of `lowerTriangularSubgroup`. -/
theorem lowerTriangularSubgroup_def (m D : Type*) [Fintype m] [LinearOrder m] [DivisionRing D] :
    (lowerTriangularSubgroup m D : Set (GL m D)) =
      {g : GL m D | (g : Matrix m m D).IsLowerTriangular} := by rfl
@[simp, grind =] theorem mem_lowerTriangularSubgroup_iff {m D : Type*} [Fintype m] [LinearOrder m]
    [DivisionRing D] {g : GL m D} :
    g ∈ lowerTriangularSubgroup m D ↔ (g : Matrix m m D).IsLowerTriangular := Iff.rfl

theorem diag_ne_zero_of_mem_upperTriangularSubgroup {m D : Type*} [Fintype m] [LinearOrder m]
    [DivisionRing D] {g : GL m D} (hg : g ∈ upperTriangularSubgroup m D) (i : m) :
    (g : Matrix m m D) i i ≠ 0 := left_ne_zero_of_mul_eq_one (blockTriangular_diag_mul_inv
  Function.injective_id hg ((upperTriangularSubgroup m D).inv_mem hg) i).1
theorem diag_ne_zero_of_mem_lowerTriangularSubgroup {m D : Type*} [Fintype m] [LinearOrder m]
    [DivisionRing D] {g : GL m D} (hg : g ∈ lowerTriangularSubgroup m D) (i : m) :
    (g : Matrix m m D) i i ≠ 0 := left_ne_zero_of_mul_eq_one (blockTriangular_diag_mul_inv
  OrderDual.toDual.injective hg ((lowerTriangularSubgroup m D).inv_mem hg) i).1
theorem upperUnitriangularGroup_le_upperTriangularSubgroup (m D : Type*) [Fintype m]
    [LinearOrder m] [DivisionRing D] : TauCeti.upperUnitriangularGroup m D ≤
      upperTriangularSubgroup m D :=
  fun _ hg ↦ (TauCeti.UpperUnitriangularGroup.mem_iff.mp hg).isUpperTriangular
theorem lowerUnitriangularGroup_le_lowerTriangularSubgroup (m D : Type*) [Fintype m]
    [LinearOrder m] [DivisionRing D] : Matrix.lowerUnitriangularGroup m D ≤
      lowerTriangularSubgroup m D :=
  fun _ hg ↦ (Matrix.LowerUnitriangularGroup.mem_iff.mp hg).isLowerTriangular
theorem diagonalSubgroup_le_upperTriangularSubgroup (m D : Type*) [Fintype m] [LinearOrder m]
    [DivisionRing D] : TauCeti.diagonalSubgroup m D ≤ upperTriangularSubgroup m D :=
  fun _ hg _ _ hij ↦ (TauCeti.mem_diagonalSubgroup_iff.mp hg) hij.ne'
theorem diagonalSubgroup_le_lowerTriangularSubgroup (m D : Type*) [Fintype m] [LinearOrder m]
    [DivisionRing D] : TauCeti.diagonalSubgroup m D ≤ lowerTriangularSubgroup m D :=
  fun _ hg _ _ hij ↦ (TauCeti.mem_diagonalSubgroup_iff.mp hg) (OrderDual.toDual_lt_toDual.mp hij).ne

private lemma transvectionUnit_blockTri_of_lt {m α R : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] [Ring R] {b : m → α} {i j : m} (hij : i ≠ j) (hb : b i < b j) (ξ : R) :
    (TauCeti.transvectionUnit hij ξ : Matrix m m R).BlockTriangular b ∧
      ∀ p, (TauCeti.transvectionUnit hij ξ : Matrix m m R) p p = 1 :=
  ⟨fun _ _ hqp ↦ by rw [transvectionUnit_apply,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hqp.ne' (congrArg b h))),
    ite_eq_right_iff.mpr (fun ⟨hp, hq⟩ ↦ False.elim (hqp.asymm (hp ▸ hq ▸ hb))), zero_add],
   fun _ ↦ by rw [transvectionUnit_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun ⟨hp, hq⟩ ↦ False.elim (hij (hp.symm.trans hq))), add_zero]⟩
theorem transvectionUnit_mem_upperUnitriangularGroup {m R : Type*} [Fintype m] [LinearOrder m]
    [Ring R] {i j : m} (hij : i < j) (ξ : R) :
    TauCeti.transvectionUnit hij.ne ξ ∈ TauCeti.upperUnitriangularGroup m R :=
  TauCeti.UpperUnitriangularGroup.mem_iff.mpr
    ((Matrix.isUpperUnitriangular_def _).mpr (transvectionUnit_blockTri_of_lt hij.ne hij ξ))
theorem transvectionUnit_mem_lowerUnitriangularGroup {m R : Type*} [Fintype m] [LinearOrder m]
    [Ring R] {i j : m} (hij : j < i) (ξ : R) :
    TauCeti.transvectionUnit hij.ne' ξ ∈ Matrix.lowerUnitriangularGroup m R :=
  Matrix.LowerUnitriangularGroup.mem_iff.mpr ((Matrix.isLowerUnitriangular_def _).mpr
    (transvectionUnit_blockTri_of_lt hij.ne' (OrderDual.toDual_lt_toDual.mpr hij) ξ))

private lemma exists_diagGL_mul_of_blockTri {m α D : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] [DivisionRing D] {b : m → α} (hb : Function.Injective b) {g : GL m D}
    (hg : (g : Matrix m m D).BlockTriangular b)
    (hginv : ((g⁻¹ : GL m D) : Matrix m m D).BlockTriangular b) :
    ∃ (d : m → Dˣ) (w : GL m D), (w : Matrix m m D).BlockTriangular b ∧
      (∀ i, (w : Matrix m m D) i i = 1) ∧ g = TauCeti.diagGL d * w := by
  have hdiag := fun i ↦ blockTriangular_diag_mul_inv hb hg hginv i
  let d : m → Dˣ := fun i ↦ ⟨_, _, (hdiag i).1, (hdiag i).2⟩
  have hd_tri : (((TauCeti.diagGL d)⁻¹ : GL m D) : Matrix m m D).BlockTriangular b :=
    fun _ _ h ↦ by rw [← map_inv, TauCeti.diagGL_apply,
      ite_eq_right_iff.mpr (fun e ↦ absurd (congrArg b e.symm) h.ne)]
  refine ⟨d, (TauCeti.diagGL d)⁻¹ * g,
    by rw [Units.val_mul]; exact Matrix.BlockTriangular.mul hd_tri hg, fun i ↦ ?_, by simp⟩
  rw [Units.val_mul, blockTriangular_mul_diag hb hd_tri hg i, ← map_inv, TauCeti.diagGL_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Pi.inv_apply]
  change (↑(d i)⁻¹ : D) * (d i : D) = 1; rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
private lemma mem_iff_exists_diag_mul {m D : Type*} [Fintype m] [DecidableEq m] [DivisionRing D]
    {B U : Subgroup (GL m D)} (hH : TauCeti.diagonalSubgroup m D ≤ B) (hU : U ≤ B)
    (hex : ∀ g ∈ B, ∃ (d : m → Dˣ) (u : GL m D), u ∈ U ∧ g = TauCeti.diagGL d * u)
    {g : GL m D} : g ∈ B ↔ ∃ h ∈ TauCeti.diagonalSubgroup m D, ∃ u ∈ U, g = h * u :=
  ⟨fun hg ↦ let ⟨d, u, hu, h⟩ := hex g hg
     ⟨TauCeti.diagGL d, TauCeti.diagGL_mem_diagonalSubgroup d, u, hu, h⟩,
   fun ⟨_, hh, _, hu, h⟩ ↦ h ▸ B.mul_mem (hH hh) (hU hu)⟩

theorem exists_diagGL_mul_mem_upperUnitriangularGroup {m D : Type*} [Fintype m] [LinearOrder m]
    [DivisionRing D] {g : GL m D} (hg : g ∈ upperTriangularSubgroup m D) : ∃ (d : m → Dˣ)
      (u : GL m D), u ∈ TauCeti.upperUnitriangularGroup m D ∧ g = TauCeti.diagGL d * u :=
  let ⟨d, u, htri, h1, h⟩ := exists_diagGL_mul_of_blockTri Function.injective_id hg
    ((upperTriangularSubgroup m D).inv_mem hg)
  ⟨d, u, TauCeti.UpperUnitriangularGroup.mem_iff.mpr
    ((Matrix.isUpperUnitriangular_def _).mpr ⟨htri, h1⟩), h⟩
theorem mem_upperTriangularSubgroup_iff_exists_diagonal_mul_upperUnitriangular {m D : Type*}
    [Fintype m] [LinearOrder m] [DivisionRing D] {g : GL m D} :
    g ∈ upperTriangularSubgroup m D ↔
      ∃ h ∈ TauCeti.diagonalSubgroup m D, ∃ u ∈ TauCeti.upperUnitriangularGroup m D, g = h * u :=
  mem_iff_exists_diag_mul (diagonalSubgroup_le_upperTriangularSubgroup m D)
    (upperUnitriangularGroup_le_upperTriangularSubgroup m D)
    (fun _ ↦ exists_diagGL_mul_mem_upperUnitriangularGroup)
theorem exists_diagGL_mul_mem_lowerUnitriangularGroup {m D : Type*} [Fintype m] [LinearOrder m]
    [DivisionRing D] {g : GL m D} (hg : g ∈ lowerTriangularSubgroup m D) : ∃ (d : m → Dˣ)
      (v : GL m D), v ∈ Matrix.lowerUnitriangularGroup m D ∧ g = TauCeti.diagGL d * v :=
  let ⟨d, v, htri, h1, h⟩ := exists_diagGL_mul_of_blockTri OrderDual.toDual.injective hg
    ((lowerTriangularSubgroup m D).inv_mem hg)
  ⟨d, v, Matrix.LowerUnitriangularGroup.mem_iff.mpr
    ((Matrix.isLowerUnitriangular_def _).mpr ⟨htri, h1⟩), h⟩
theorem mem_lowerTriangularSubgroup_iff_exists_diagonal_mul_lowerUnitriangular {m D : Type*}
    [Fintype m] [LinearOrder m] [DivisionRing D] {g : GL m D} :
    g ∈ lowerTriangularSubgroup m D ↔
      ∃ h ∈ TauCeti.diagonalSubgroup m D, ∃ v ∈ Matrix.lowerUnitriangularGroup m D, g = h * v :=
  mem_iff_exists_diag_mul (diagonalSubgroup_le_lowerTriangularSubgroup m D)
    (lowerUnitriangularGroup_le_lowerTriangularSubgroup m D)
    (fun _ ↦ exists_diagGL_mul_mem_lowerUnitriangularGroup)
end TriangularSubgroups

/-! ### Normalizers, intersections, and elementary inclusions `U, V ≤ E(n, R)` -/
section NormalizersAndIntersections

private lemma diagGL_conj_apply {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]
    (d : m → Rˣ) (g : GL m R) (p q : m) :
    ((TauCeti.diagGL d * g * (TauCeti.diagGL d)⁻¹ : GL m R) : Matrix m m R) p q =
      (d p : R) * (g : Matrix m m R) p q * (↑(d q)⁻¹ : R) := by
  rw [Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
    Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [Pi.inv_apply]
private lemma diagGL_conj_blockTri {m α R : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    [Ring R] {b : m → α} (d : m → Rˣ) {g : GL m R}
    (htri : (g : Matrix m m R).BlockTriangular b) (hdiag : ∀ p, (g : Matrix m m R) p p = 1) :
    ((TauCeti.diagGL d * g * (TauCeti.diagGL d)⁻¹ : GL m R) : Matrix m m R).BlockTriangular b ∧
      ∀ p, ((TauCeti.diagGL d * g * (TauCeti.diagGL d)⁻¹ : GL m R) : Matrix m m R) p p = 1 :=
  ⟨fun _ _ h ↦ by rw [diagGL_conj_apply, htri h, mul_zero, zero_mul],
   fun p ↦ by rw [diagGL_conj_apply, hdiag p, mul_one, Units.mul_inv]⟩
theorem diagGL_conj_mem_upperUnitriangularGroup {m R : Type*} [Fintype m] [LinearOrder m]
    [Ring R] (d : m → Rˣ) {u : GL m R} (hu : u ∈ TauCeti.upperUnitriangularGroup m R) :
    TauCeti.diagGL d * u * (TauCeti.diagGL d)⁻¹ ∈ TauCeti.upperUnitriangularGroup m R :=
  let h := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  TauCeti.UpperUnitriangularGroup.mem_iff.mpr ((Matrix.isUpperUnitriangular_def _).mpr
    (diagGL_conj_blockTri d h.isUpperTriangular h.apply_diag))
theorem diagGL_conj_mem_lowerUnitriangularGroup {m R : Type*} [Fintype m] [LinearOrder m]
    [Ring R] (d : m → Rˣ) {v : GL m R} (hv : v ∈ Matrix.lowerUnitriangularGroup m R) :
    TauCeti.diagGL d * v * (TauCeti.diagGL d)⁻¹ ∈ Matrix.lowerUnitriangularGroup m R :=
  let h := Matrix.LowerUnitriangularGroup.mem_iff.mp hv
  Matrix.LowerUnitriangularGroup.mem_iff.mpr ((Matrix.isLowerUnitriangular_def _).mpr
    (diagGL_conj_blockTri d h.isLowerTriangular h.apply_diag))

private lemma diagonalSubgroup_le_normalizer_of_conj {m R : Type*} [Fintype m] [DecidableEq m]
    [Ring R] (S : Subgroup (GL m R)) (hconj : ∀ (d : m → Rˣ) {x : GL m R},
      x ∈ S → TauCeti.diagGL d * x * (TauCeti.diagGL d)⁻¹ ∈ S) :
    TauCeti.diagonalSubgroup m R ≤ Subgroup.normalizer (S : Set (GL m R)) := by
  intro _ hh; obtain ⟨d, rfl⟩ := TauCeti.mem_diagonalSubgroup_iff_exists_diagGL.mp hh
  rw [Subgroup.mem_normalizer_iff]; exact fun x ↦ ⟨hconj d, fun hc ↦ by
    simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
      hconj d⁻¹ hc⟩
theorem diagonalSubgroup_le_normalizer_upperUnitriangularGroup (m R : Type*) [Fintype m]
    [LinearOrder m] [Ring R] : TauCeti.diagonalSubgroup m R ≤
      Subgroup.normalizer (TauCeti.upperUnitriangularGroup m R : Set (GL m R)) :=
  diagonalSubgroup_le_normalizer_of_conj _ diagGL_conj_mem_upperUnitriangularGroup
theorem diagonalSubgroup_le_normalizer_lowerUnitriangularGroup (m R : Type*) [Fintype m]
    [LinearOrder m] [Ring R] : TauCeti.diagonalSubgroup m R ≤
      Subgroup.normalizer (Matrix.lowerUnitriangularGroup m R : Set (GL m R)) :=
  diagonalSubgroup_le_normalizer_of_conj _ diagGL_conj_mem_lowerUnitriangularGroup

private lemma eq_one_of_upper_lower_diag {m R : Type*} [Fintype m] [LinearOrder m] [Ring R]
    {g : GL m R} (hU : (g : Matrix m m R).IsUpperTriangular)
    (hL : (g : Matrix m m R).IsLowerTriangular) (hD : ∀ i, (g : Matrix m m R) i i = 1) :
    g = 1 := by
  apply Units.ext; ext p q; rw [Units.val_one, Matrix.one_apply]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simp [hpq.ne, hL hpq]
  · simp [hD p]
  · simp [hqp.ne', hU hqp]
theorem lowerUnitriangularGroup_inf_upperTriangularSubgroup (m D : Type*) [Fintype m]
    [LinearOrder m] [DivisionRing D] :
    Matrix.lowerUnitriangularGroup m D ⊓ upperTriangularSubgroup m D = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hgV, hgB⟩ ↦ let h := Matrix.LowerUnitriangularGroup.mem_iff.mp hgV
    eq_one_of_upper_lower_diag hgB h.isLowerTriangular h.apply_diag
theorem upperUnitriangularGroup_inf_lowerTriangularSubgroup (m D : Type*) [Fintype m]
    [LinearOrder m] [DivisionRing D] :
    TauCeti.upperUnitriangularGroup m D ⊓ lowerTriangularSubgroup m D = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hgU, hgBm⟩ ↦ let h := TauCeti.UpperUnitriangularGroup.mem_iff.mp hgU
    eq_one_of_upper_lower_diag h.isUpperTriangular hgBm h.apply_diag
theorem upperUnitriangularGroup_inf_diagonalSubgroup (m R : Type*) [Fintype m] [LinearOrder m]
    [Ring R] : TauCeti.upperUnitriangularGroup m R ⊓ TauCeti.diagonalSubgroup m R = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hgU, hgH⟩ ↦ let h := TauCeti.UpperUnitriangularGroup.mem_iff.mp hgU
    eq_one_of_upper_lower_diag h.isUpperTriangular (fun _ _ hlt ↦
      (TauCeti.mem_diagonalSubgroup_iff.mp hgH) (OrderDual.toDual_lt_toDual.mp hlt).ne) h.apply_diag
theorem lowerUnitriangularGroup_inf_diagonalSubgroup (m R : Type*) [Fintype m] [LinearOrder m]
    [Ring R] : Matrix.lowerUnitriangularGroup m R ⊓ TauCeti.diagonalSubgroup m R = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hgV, hgH⟩ ↦ let h := Matrix.LowerUnitriangularGroup.mem_iff.mp hgV
    eq_one_of_upper_lower_diag (fun _ _ hlt ↦
      (TauCeti.mem_diagonalSubgroup_iff.mp hgH) (LT.lt.ne' hlt)) h.isLowerTriangular h.apply_diag
theorem upperTriangularSubgroup_inf_lowerTriangularSubgroup (m D : Type*) [Fintype m]
    [LinearOrder m] [DivisionRing D] :
    upperTriangularSubgroup m D ⊓ lowerTriangularSubgroup m D = TauCeti.diagonalSubgroup m D := by
  refine le_antisymm ?_ (le_inf (diagonalSubgroup_le_upperTriangularSubgroup m D)
    (diagonalSubgroup_le_lowerTriangularSubgroup m D))
  rintro g ⟨hgB, hgBm⟩; rw [TauCeti.mem_diagonalSubgroup_iff]; intro p q hpq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact mem_lowerTriangularSubgroup_iff.mp hgBm hlt
  · exact mem_upperTriangularSubgroup_iff.mp hgB hgt

private lemma mem_elementary_finSucc {n : ℕ} {R : Type*} [Ring R] (g : GL (Fin (n + 1)) R)
    {prodSum : GL (Fin n ⊕ Fin 1) R}
    (hprod : prodSum ∈ TauCeti.elementarySubgroup (Fin n ⊕ Fin 1) R)
    (heq : ∀ p q, (prodSum : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R) p q =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (finSumFinEquiv p) (finSumFinEquiv q)) :
    g ∈ TauCeti.elementarySubgroup (Fin (n + 1)) R := by
  have h1 : prodSum = finSumFinEquiv.symm.reindexGL R g := Units.ext (Matrix.ext fun p q ↦ by
    rw [heq, Equiv.coe_reindexGL, Equiv.symm_symm, Matrix.submatrix_apply])
  have h2 : (finSumFinEquiv.reindexGL R) prodSum ∈ TauCeti.elementarySubgroup (Fin (n + 1)) R := by
    rw [← Equiv.map_reindexGL_elementarySubgroup (A := R) finSumFinEquiv]; exact ⟨_, hprod, rfl⟩
  rwa [h1, Equiv.reindexGL_apply_symm_reindexGL] at h2
theorem upperUnitriangularGroup_le_elementarySubgroup (n : ℕ) (R : Type*) [Ring R] :
    TauCeti.upperUnitriangularGroup (Fin n) R ≤ TauCeti.elementarySubgroup (Fin n) R := by
  induction n with
  | zero => intro u _; rw [Subsingleton.elim u 1]; exact Subgroup.one_mem _
  | succ n ih =>
    intro u hu; rw [TauCeti.UpperUnitriangularGroup.mem_iff] at hu
    have hA : ((u : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix
        Fin.castSucc Fin.castSucc).IsUpperUnitriangular := hu.submatrix Fin.strictMono_castSucc
    let X : Matrix (Fin n) (Fin 1) R :=
      fun i _ ↦ (u : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.castAdd 1 i) (Fin.natAdd n 0)
    refine mem_elementary_finSucc u (mul_mem (Matrix.upperBlockGL_mem_elementarySubgroup X)
      (TauCeti.map_elementarySubgroup_le_elementarySubgroup ⟨hA.toGL, ih
        (TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hA), rfl⟩)) fun a b ↦ ?_
    simp only [Units.val_mul, Matrix.coe_upperBlockGL, MonoidHom.comp_apply, MonoidHom.inl_apply,
      TauCeti.coe_fromBlocksGL, Units.val_one, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rcases a with i | i <;> rcases b with j | j
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.IsUpperUnitriangular.coe_toGL]; rfl
    · fin_cases j; rw [Matrix.fromBlocks_apply₁₂]; rfl
    · fin_cases i; rw [Matrix.fromBlocks_apply₂₁]
      exact (hu.isUpperTriangular (by simp [Fin.lt_def] : Fin.castAdd 1 j < Fin.natAdd n 0)).symm
    · fin_cases i; fin_cases j; rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
      exact (hu.apply_diag _).symm
theorem lowerUnitriangularGroup_le_elementarySubgroup (n : ℕ) (R : Type*) [Ring R] :
    Matrix.lowerUnitriangularGroup (Fin n) R ≤ TauCeti.elementarySubgroup (Fin n) R := by
  induction n with
  | zero => intro v _; rw [Subsingleton.elim v 1]; exact Subgroup.one_mem _
  | succ n ih =>
    intro v hv; rw [Matrix.LowerUnitriangularGroup.mem_iff] at hv
    have hA : ((v : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix
        Fin.castSucc Fin.castSucc).IsLowerUnitriangular := (Matrix.isLowerUnitriangular_def _).mpr
      ⟨fun _ _ hij ↦ hv.isLowerTriangular (Fin.castSucc_lt_castSucc_iff.mpr hij),
        fun i ↦ hv.apply_diag (Fin.castSucc i)⟩
    let Y : Matrix (Fin 1) (Fin n) R :=
      fun _ j ↦ (v : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.natAdd n 0) (Fin.castAdd 1 j)
    refine mem_elementary_finSucc v (mul_mem (TauCeti.map_elementarySubgroup_le_elementarySubgroup
      ⟨hA.toGL, ih (Matrix.LowerUnitriangularGroup.toGL_mem_lowerUnitriangularGroup hA), rfl⟩)
      (Matrix.lowerBlockGL_mem_elementarySubgroup Y)) fun a b ↦ ?_
    simp only [Units.val_mul, MonoidHom.comp_apply, MonoidHom.inl_apply, TauCeti.coe_fromBlocksGL,
      Matrix.coe_lowerBlockGL, Units.val_one, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rcases a with i | i <;> rcases b with j | j
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.IsLowerUnitriangular.coe_toGL]; rfl
    · fin_cases j; rw [Matrix.fromBlocks_apply₁₂]
      exact (hv.isLowerTriangular (by simp [Fin.lt_def] : Fin.castAdd 1 i < Fin.natAdd n 0)).symm
    · fin_cases i; rw [Matrix.fromBlocks_apply₂₁]; rfl
    · fin_cases i; fin_cases j; rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
      exact (hv.apply_diag _).symm
end NormalizersAndIntersections

/-! ### Adjacent unitriangular kernels `U_k`, `V_k` and semidirect stability -/
section AdjacentUnitriangularKernels

private lemma blockTri_mul_adj_eq {n : ℕ} {α R : Type*} [LinearOrder α] [Ring R]
    {b : Fin n → α} (hb : Function.Injective b) {i j : Fin n} (hij : i ≠ j)
    (hadj : ∀ p : Fin n, b p ≤ b i ∨ b j ≤ b p) {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) (hAi : A i i = 1) (hBj : B j j = 1) :
    (A * B) i j = B i j + A i j := by
  rw [Matrix.mul_apply]
  have heq : ∀ p : Fin n, A i p * B p j =
      (if p = i then B i j else 0) + (if p = j then A i j else 0) := fun p ↦ by
    by_cases h1 : p = i; · subst h1; simp [hij, hAi]
    · by_cases h2 : p = j; · subst h2; simp [h1, hBj]
      · simp only [h1, h2, ↓reduceIte, add_zero]; rcases hadj p with hpi | hjp
        · rw [hA (lt_of_le_of_ne hpi (hb.ne h1)), zero_mul]
        · rw [hB (lt_of_le_of_ne hjp (hb.ne (Ne.symm h2))), mul_zero]
  simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private def adjZeroSubgroup {n : ℕ} {α : Type*} (R : Type*) [LinearOrder α] [Ring R]
    {b : Fin n → α} (hb : Function.Injective b) (S : Subgroup (GL (Fin n) R))
    (hS : ∀ g ∈ S, (g : Matrix (Fin n) (Fin n) R).BlockTriangular b ∧
      ∀ p, (g : Matrix (Fin n) (Fin n) R) p p = 1)
    (i j : Fin n) (hij : i ≠ j) (hadj : ∀ p : Fin n, b p ≤ b i ∨ b j ≤ b p) :
    Subgroup (GL (Fin n) R) where
  carrier := {g | g ∈ S ∧ (g : Matrix (Fin n) (Fin n) R) i j = 0}
  one_mem' := ⟨S.one_mem, by rw [Units.val_one, Matrix.one_apply_ne hij]⟩
  mul_mem' {a b'} ha hb' := ⟨S.mul_mem ha.1 hb'.1, by
    rw [Units.val_mul, blockTri_mul_adj_eq hb hij hadj (hS a ha.1).1 (hS b' hb'.1).1
      ((hS a ha.1).2 i) ((hS b' hb'.1).2 j), ha.2, hb'.2, add_zero]⟩
  inv_mem' {a} ha := ⟨S.inv_mem ha.1, by
    have h0 := blockTri_mul_adj_eq hb hij hadj (hS a ha.1).1 (hS a⁻¹ (S.inv_mem ha.1)).1
      ((hS a ha.1).2 i) ((hS a⁻¹ (S.inv_mem ha.1)).2 j)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_ne hij, ha.2, add_zero]
      at h0; exact h0.symm⟩

/-- The subgroup `U_k = {u ∈ U | u_{k, k+1} = 0} ≤ GL (Fin n) R`. -/
def upperAdjZeroSubgroup {n : ℕ} (R : Type*) [Ring R] (k : Fin (n - 1)) : Subgroup (GL (Fin n) R) :=
  adjZeroSubgroup R Function.injective_id (TauCeti.upperUnitriangularGroup (Fin n) R)
    (fun _ h ↦ let h' := TauCeti.UpperUnitriangularGroup.mem_iff.mp h
      ⟨h'.isUpperTriangular, h'.apply_diag⟩) (adjLeft k) (adjRight k) (adjLeft_ne_adjRight k)
    (fun _ ↦ by simp only [id_eq, Fin.le_def, adjLeft_val, adjRight_val]; omega)
/-- Definitional characterization of `upperAdjZeroSubgroup`. -/
theorem upperAdjZeroSubgroup_def {n : ℕ} (R : Type*) [Ring R] (k : Fin (n - 1)) :
    (upperAdjZeroSubgroup R k : Set (GL (Fin n) R)) = {u | u ∈ TauCeti.upperUnitriangularGroup
      (Fin n) R ∧ (u : Matrix (Fin n) (Fin n) R) (adjLeft k) (adjRight k) = 0} := by rfl
@[simp, grind =] theorem mem_upperAdjZeroSubgroup_iff {n : ℕ} {R : Type*} [Ring R]
    {k : Fin (n - 1)} {u : GL (Fin n) R} : u ∈ upperAdjZeroSubgroup R k ↔
      u ∈ TauCeti.upperUnitriangularGroup (Fin n) R ∧
        (u : Matrix (Fin n) (Fin n) R) (adjLeft k) (adjRight k) = 0 := Iff.rfl
theorem upperAdjZeroSubgroup_le_upperUnitriangularGroup {n : ℕ} (R : Type*) [Ring R]
    (k : Fin (n - 1)) : upperAdjZeroSubgroup R k ≤
      TauCeti.upperUnitriangularGroup (Fin n) R := fun _ h ↦ h.1
/-- The subgroup `V_k = {v ∈ V | v_{k+1, k} = 0} ≤ GL (Fin n) R`. -/
def lowerAdjZeroSubgroup {n : ℕ} (R : Type*) [Ring R] (k : Fin (n - 1)) : Subgroup (GL (Fin n) R) :=
  adjZeroSubgroup R OrderDual.toDual.injective (Matrix.lowerUnitriangularGroup (Fin n) R)
    (fun _ h ↦ let h' := Matrix.LowerUnitriangularGroup.mem_iff.mp h
      ⟨h'.isLowerTriangular, h'.apply_diag⟩) (adjRight k) (adjLeft k) (adjRight_ne_adjLeft k)
    (fun p ↦ by change adjRight k ≤ p ∨ p ≤ adjLeft k; simp only [Fin.le_def, adjLeft_val,
      adjRight_val]; omega)
/-- Definitional characterization of `lowerAdjZeroSubgroup`. -/
theorem lowerAdjZeroSubgroup_def {n : ℕ} (R : Type*) [Ring R] (k : Fin (n - 1)) :
    (lowerAdjZeroSubgroup R k : Set (GL (Fin n) R)) = {v | v ∈ Matrix.lowerUnitriangularGroup
      (Fin n) R ∧ (v : Matrix (Fin n) (Fin n) R) (adjRight k) (adjLeft k) = 0} := by rfl
@[simp, grind =] theorem mem_lowerAdjZeroSubgroup_iff {n : ℕ} {R : Type*} [Ring R]
    {k : Fin (n - 1)} {v : GL (Fin n) R} : v ∈ lowerAdjZeroSubgroup R k ↔
      v ∈ Matrix.lowerUnitriangularGroup (Fin n) R ∧
        (v : Matrix (Fin n) (Fin n) R) (adjRight k) (adjLeft k) = 0 := Iff.rfl
theorem lowerAdjZeroSubgroup_le_lowerUnitriangularGroup {n : ℕ} (R : Type*) [Ring R]
    (k : Fin (n - 1)) : lowerAdjZeroSubgroup R k ≤
      Matrix.lowerUnitriangularGroup (Fin n) R := fun _ h ↦ h.1

private lemma exists_adjZero_mul_transvection {n : ℕ} {α R : Type*} [LinearOrder α] [Ring R]
    {b : Fin n → α} (hb : Function.Injective b) {S : Subgroup (GL (Fin n) R)}
    {hS : ∀ g ∈ S, (g : Matrix (Fin n) (Fin n) R).BlockTriangular b ∧
      ∀ p, (g : Matrix (Fin n) (Fin n) R) p p = 1}
    {i j : Fin n} (hij : i ≠ j) (hadj : ∀ p : Fin n, b p ≤ b i ∨ b j ≤ b p)
    (ht : ∀ c : R, TauCeti.transvectionUnit hij c ∈ S) {g : GL (Fin n) R} (hg : g ∈ S) :
    ∃ g' ∈ adjZeroSubgroup R hb S hS i j hij hadj,
      ∃ c : R, g = g' * TauCeti.transvectionUnit hij c :=
  let c := (g : Matrix (Fin n) (Fin n) R) i j
  ⟨g * TauCeti.transvectionUnit hij (-c), ⟨S.mul_mem hg (ht (-c)), by
    rw [Units.val_mul, matrix_mul_transvectionUnit_apply, (hS g hg).2 i]; simp [c]⟩, c,
    by rw [mul_assoc, transvectionUnit_mul_same, neg_add_cancel,
      TauCeti.transvectionUnit_zero, mul_one]⟩
theorem exists_upperAdjZero_mul_transvectionUnit {n : ℕ} {R : Type*} [Ring R]
    (k : Fin (n - 1)) {u : GL (Fin n) R} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) R) :
    ∃ u' ∈ upperAdjZeroSubgroup R k, ∃ ζ : R,
      u = u' * TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ :=
  exists_adjZero_mul_transvection Function.injective_id (adjLeft_ne_adjRight k) _
    (fun _ ↦ transvectionUnit_mem_upperUnitriangularGroup (adjLeft_lt_adjRight k) _) hu
theorem exists_lowerAdjZero_mul_transvectionUnit {n : ℕ} {R : Type*} [Ring R]
    (k : Fin (n - 1)) {v : GL (Fin n) R} (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) R) :
    ∃ v' ∈ lowerAdjZeroSubgroup R k, ∃ η : R,
      v = v' * TauCeti.transvectionUnit (adjRight_ne_adjLeft k) η :=
  exists_adjZero_mul_transvection OrderDual.toDual.injective (adjRight_ne_adjLeft k) _
    (fun _ ↦ transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight k) _) hv

private lemma transvection_conj_apply {n : ℕ} {R : Type*} [Ring R] {i j : Fin n} (hij : i ≠ j)
    (θ : R) (g : GL (Fin n) R) (p q : Fin n) : ((TauCeti.transvectionUnit hij θ * g *
      (TauCeti.transvectionUnit hij θ)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q =
    ((g : Matrix (Fin n) (Fin n) R) p q + (if p = i then θ * (g : Matrix (Fin n) (Fin n) R) j q
      else 0)) + (if q = j then ((g : Matrix (Fin n) (Fin n) R) p i +
        (if p = i then θ * (g : Matrix (Fin n) (Fin n) R) j i else 0)) * (-θ) else 0) := by
  rw [TauCeti.transvectionUnit_inv, Units.val_mul, Units.val_mul, matrix_mul_transvectionUnit_apply,
    transvectionUnit_mul_matrix_apply, transvectionUnit_mul_matrix_apply]
private lemma transvection_conj_blockTri {n : ℕ} {α R : Type*} [LinearOrder α] [Ring R]
    {b : Fin n → α} (hb : Function.Injective b) {i j : Fin n} (hij : i ≠ j) (hji : b j < b i)
    (hadj : ∀ p : Fin n, b p ≤ b j ∨ b i ≤ b p) (θ : R) {g : GL (Fin n) R}
    (hgtri : (g : Matrix (Fin n) (Fin n) R).BlockTriangular b)
    (hgdiag : ∀ p, (g : Matrix (Fin n) (Fin n) R) p p = 1)
    (hgzero : (g : Matrix (Fin n) (Fin n) R) j i = 0) :
    ((TauCeti.transvectionUnit hij θ * g * (TauCeti.transvectionUnit hij θ)⁻¹ : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R).BlockTriangular b ∧ ∀ p, ((TauCeti.transvectionUnit hij θ * g *
          (TauCeti.transvectionUnit hij θ)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p p = 1 :=
  ⟨fun p q hqp ↦ by
    rw [transvection_conj_apply]; by_cases hpi : p = i <;> by_cases hqj : q = j
    · simp [hpi, hqj, hgtri hji, hgzero, hgdiag i, hgdiag j]
    · simp [hpi, hqj, hgtri (hpi ▸ hqp), hgtri (lt_of_le_of_ne
        ((hadj q).resolve_right (not_le_of_gt (hpi ▸ hqp))) (hb.ne hqj))]
    · simp [hpi, hqj, hgtri (hqj ▸ hqp), hgtri (lt_of_le_of_ne
        ((hadj p).resolve_left (not_le_of_gt (hqj ▸ hqp))) (hb.ne (Ne.symm hpi)))]
    · simp [hpi, hqj, hgtri hqp],
   fun p ↦ by
    rw [transvection_conj_apply]; by_cases hpi : p = i; · simp [hpi, hij, hgzero, hgdiag i]
    · by_cases hpj : p = j; · simp [hpj, hij.symm, hgzero, hgdiag j]
      · simp [hpi, hpj, hgdiag p]⟩
private lemma transvection_conj_adjZero {n : ℕ} {α R : Type*} [LinearOrder α] [Ring R]
    {b : Fin n → α} (hb : Function.Injective b) {S : Subgroup (GL (Fin n) R)}
    {hS : ∀ g ∈ S, (g : Matrix (Fin n) (Fin n) R).BlockTriangular b ∧
      ∀ p, (g : Matrix (Fin n) (Fin n) R) p p = 1}
    {i j : Fin n} (hij : i ≠ j) (hbij : b i < b j)
    (hadj : ∀ p : Fin n, b p ≤ b i ∨ b j ≤ b p) (ht : ∀ c : R, TauCeti.transvectionUnit hij c ∈ S)
    {g : GL (Fin n) R} (hg : g ∈ adjZeroSubgroup R hb S hS i j hij hadj) (ζ : R) :
    TauCeti.transvectionUnit hij ζ * g * (TauCeti.transvectionUnit hij ζ)⁻¹ ∈
      adjZeroSubgroup R hb S hS i j hij hadj := by
  refine ⟨S.mul_mem (S.mul_mem (ht ζ) hg.1) (S.inv_mem (ht ζ)), ?_⟩
  rw [transvection_conj_apply]; simp [hg.2, (hS g hg.1).1 hbij, (hS g hg.1).2 i, (hS g hg.1).2 j]

theorem conj_upperAdjZero_transvectionUnit_lower {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    {u : GL (Fin n) R} (hu : u ∈ upperAdjZeroSubgroup R k) (θ : R) : TauCeti.transvectionUnit
      (adjRight_ne_adjLeft k) θ * u * (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) θ)⁻¹ ∈
      TauCeti.upperUnitriangularGroup (Fin n) R :=
  let h := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu.1
  TauCeti.UpperUnitriangularGroup.mem_iff.mpr ((Matrix.isUpperUnitriangular_def _).mpr
    (transvection_conj_blockTri Function.injective_id (adjRight_ne_adjLeft k)
      (adjLeft_lt_adjRight k)
      (fun _ ↦ by simp only [id_eq, Fin.le_def, adjLeft_val, adjRight_val]; omega)
      θ h.isUpperTriangular h.apply_diag hu.2))
theorem conj_inv_upperAdjZero_transvectionUnit_lower {n : ℕ} {R : Type*} [Ring R]
    (k : Fin (n - 1)) {u : GL (Fin n) R} (hu : u ∈ upperAdjZeroSubgroup R k) (θ : R) :
    (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) θ)⁻¹ * u * TauCeti.transvectionUnit
      (adjRight_ne_adjLeft k) θ ∈ TauCeti.upperUnitriangularGroup (Fin n) R := by
  simpa [TauCeti.transvectionUnit_inv] using conj_upperAdjZero_transvectionUnit_lower k hu (-θ)
theorem conj_upperAdjZero_transvectionUnit_upper {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    {u : GL (Fin n) R} (hu : u ∈ upperAdjZeroSubgroup R k) (ζ : R) : TauCeti.transvectionUnit
      (adjLeft_ne_adjRight k) ζ * u * (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ)⁻¹ ∈
      upperAdjZeroSubgroup R k :=
  transvection_conj_adjZero Function.injective_id (adjLeft_ne_adjRight k) (adjLeft_lt_adjRight k)
    _ (fun _ ↦ transvectionUnit_mem_upperUnitriangularGroup (adjLeft_lt_adjRight k) _) hu ζ
theorem conj_inv_upperAdjZero_transvectionUnit_upper {n : ℕ} {R : Type*} [Ring R]
    (k : Fin (n - 1)) {u : GL (Fin n) R} (hu : u ∈ upperAdjZeroSubgroup R k) (ζ : R) :
    (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ)⁻¹ * u *
      TauCeti.transvectionUnit (adjLeft_ne_adjRight k) ζ ∈ upperAdjZeroSubgroup R k := by
  simpa [TauCeti.transvectionUnit_inv] using conj_upperAdjZero_transvectionUnit_upper k hu (-ζ)
theorem conj_lowerAdjZero_transvectionUnit_upper {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    {v : GL (Fin n) R} (hv : v ∈ lowerAdjZeroSubgroup R k) (θ : R) : TauCeti.transvectionUnit
      (adjLeft_ne_adjRight k) θ * v * (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) θ)⁻¹ ∈
      Matrix.lowerUnitriangularGroup (Fin n) R :=
  let h := Matrix.LowerUnitriangularGroup.mem_iff.mp hv.1
  Matrix.LowerUnitriangularGroup.mem_iff.mpr ((Matrix.isLowerUnitriangular_def _).mpr
    (transvection_conj_blockTri OrderDual.toDual.injective (adjLeft_ne_adjRight k)
      (OrderDual.toDual_lt_toDual.mpr (adjLeft_lt_adjRight k)) (fun p ↦ by
        change adjRight k ≤ p ∨ p ≤ adjLeft k; simp only [Fin.le_def, adjLeft_val, adjRight_val]
        omega) θ h.isLowerTriangular h.apply_diag hv.2))
theorem conj_inv_lowerAdjZero_transvectionUnit_upper {n : ℕ} {R : Type*} [Ring R]
    (k : Fin (n - 1)) {v : GL (Fin n) R} (hv : v ∈ lowerAdjZeroSubgroup R k) (θ : R) :
    (TauCeti.transvectionUnit (adjLeft_ne_adjRight k) θ)⁻¹ * v * TauCeti.transvectionUnit
      (adjLeft_ne_adjRight k) θ ∈ Matrix.lowerUnitriangularGroup (Fin n) R := by
  simpa [TauCeti.transvectionUnit_inv] using conj_lowerAdjZero_transvectionUnit_upper k hv (-θ)
theorem conj_lowerAdjZero_transvectionUnit_lower {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    {v : GL (Fin n) R} (hv : v ∈ lowerAdjZeroSubgroup R k) (ζ : R) : TauCeti.transvectionUnit
      (adjRight_ne_adjLeft k) ζ * v * (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ζ)⁻¹ ∈
      lowerAdjZeroSubgroup R k :=
  transvection_conj_adjZero OrderDual.toDual.injective (adjRight_ne_adjLeft k)
    (OrderDual.toDual_lt_toDual.mpr (adjLeft_lt_adjRight k)) _
    (fun _ ↦ transvectionUnit_mem_lowerUnitriangularGroup (adjLeft_lt_adjRight k) _) hv ζ
theorem conj_inv_lowerAdjZero_transvectionUnit_lower {n : ℕ} {R : Type*} [Ring R]
    (k : Fin (n - 1)) {v : GL (Fin n) R} (hv : v ∈ lowerAdjZeroSubgroup R k) (ζ : R) :
    (TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ζ)⁻¹ * v *
      TauCeti.transvectionUnit (adjRight_ne_adjLeft k) ζ ∈ lowerAdjZeroSubgroup R k := by
  simpa [TauCeti.transvectionUnit_inv] using conj_lowerAdjZero_transvectionUnit_lower k hv (-ζ)

theorem diagGL_conj_mem_upperAdjZeroSubgroup {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    (d : Fin n → Rˣ) {u : GL (Fin n) R} (hu : u ∈ upperAdjZeroSubgroup R k) :
    TauCeti.diagGL d * u * (TauCeti.diagGL d)⁻¹ ∈ upperAdjZeroSubgroup R k :=
  ⟨diagGL_conj_mem_upperUnitriangularGroup d hu.1, by rw [diagGL_conj_apply, hu.2, mul_zero,
    zero_mul]⟩
theorem diagGL_conj_mem_lowerAdjZeroSubgroup {n : ℕ} {R : Type*} [Ring R] (k : Fin (n - 1))
    (d : Fin n → Rˣ) {v : GL (Fin n) R} (hv : v ∈ lowerAdjZeroSubgroup R k) :
    TauCeti.diagGL d * v * (TauCeti.diagGL d)⁻¹ ∈ lowerAdjZeroSubgroup R k :=
  ⟨diagGL_conj_mem_lowerUnitriangularGroup d hv.1, by rw [diagGL_conj_apply, hv.2, mul_zero,
    zero_mul]⟩
end AdjacentUnitriangularKernels

/-! ### Bounded diagonal products `H_{≤ κ}` -/
section HBoundedSet

/-- The set `H_{≤ κ}` of products of `h_{i, i+1}(ε)` with at most `κ i` factors of index `i`. -/
def hBoundedSet (n : ℕ) (R : Type*) [Ring R] (κ : Fin (n - 1) → ℕ) : Set (GL (Fin n) R) :=
  {g | ∃ l : List (Fin (n - 1) × Rˣ), (∀ i : Fin (n - 1), l.countP (fun p ↦ p.1 == i) ≤ κ i) ∧
    (l.map (fun p ↦ hAdj p.1 p.2)).prod = g}
/-- Definitional unfolding of `hBoundedSet`. -/
theorem hBoundedSet_def (n : ℕ) (R : Type*) [Ring R] (κ : Fin (n - 1) → ℕ) :
    hBoundedSet n R κ = {g | ∃ l : List (Fin (n - 1) × Rˣ), (∀ i : Fin (n - 1),
      l.countP (fun p ↦ p.1 == i) ≤ κ i) ∧ (l.map (fun p ↦ hAdj p.1 p.2)).prod = g} := by rfl
@[simp] theorem mem_hBoundedSet_iff {n : ℕ} {R : Type*} [Ring R] {κ : Fin (n - 1) → ℕ}
    {g : GL (Fin n) R} : g ∈ hBoundedSet n R κ ↔ ∃ l : List (Fin (n - 1) × Rˣ),
      (∀ i : Fin (n - 1), l.countP (fun p ↦ p.1 == i) ≤ κ i) ∧
      (l.map (fun p ↦ hAdj p.1 p.2)).prod = g := Iff.rfl
theorem one_mem_hBoundedSet (n : ℕ) (R : Type*) [Ring R] (κ : Fin (n - 1) → ℕ) :
    (1 : GL (Fin n) R) ∈ hBoundedSet n R κ := ⟨[], fun _ ↦ Nat.zero_le _, rfl⟩
theorem hAdj_mem_hBoundedSet {n : ℕ} {R : Type*} [Ring R] {κ : Fin (n - 1) → ℕ}
    {k : Fin (n - 1)} (hk : 1 ≤ κ k) (ε : Rˣ) : hAdj k ε ∈ hBoundedSet n R κ :=
  ⟨[(k, ε)], fun i ↦ by by_cases hki : k = i; · subst hki; simpa using hk
                        · simp [beq_iff_eq, hki], by simp⟩
theorem mul_mem_hBoundedSet {n : ℕ} {R : Type*} [Ring R] {κ₁ κ₂ : Fin (n - 1) → ℕ}
    {g₁ g₂ : GL (Fin n) R} (h₁ : g₁ ∈ hBoundedSet n R κ₁) (h₂ : g₂ ∈ hBoundedSet n R κ₂) :
    g₁ * g₂ ∈ hBoundedSet n R (κ₁ + κ₂) :=
  let ⟨l₁, hl₁, e₁⟩ := h₁; let ⟨l₂, hl₂, e₂⟩ := h₂
  ⟨l₁ ++ l₂, fun i ↦ by rw [List.countP_append]; exact Nat.add_le_add (hl₁ i) (hl₂ i),
    by simp [List.map_append, List.prod_append, e₁, e₂]⟩
private lemma prod_map_hAdj_inv {n : ℕ} {R : Type*} [Ring R] (l : List (Fin (n - 1) × Rˣ)) :
    ((l.reverse.map (fun p ↦ (p.1, p.2⁻¹))).map (fun p ↦ hAdj p.1 p.2)).prod =
      (l.map (fun p ↦ hAdj p.1 p.2)).prod⁻¹ := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, hAdj_inv, ih]
theorem inv_mem_hBoundedSet {n : ℕ} {R : Type*} [Ring R] {κ : Fin (n - 1) → ℕ}
    {g : GL (Fin n) R} (hg : g ∈ hBoundedSet n R κ) : g⁻¹ ∈ hBoundedSet n R κ :=
  let ⟨l, hl, e⟩ := hg
  ⟨l.reverse.map (fun p ↦ (p.1, p.2⁻¹)),
    fun i ↦ by rw [List.countP_map, List.countP_reverse]; exact hl i, e ▸ prod_map_hAdj_inv l⟩
theorem hBoundedSet_mono {n : ℕ} {R : Type*} [Ring R] {κ₁ κ₂ : Fin (n - 1) → ℕ}
    (hle : ∀ i, κ₁ i ≤ κ₂ i) : hBoundedSet n R κ₁ ⊆ hBoundedSet n R κ₂ :=
  fun _ ⟨l, hl, hg⟩ ↦ ⟨l, fun i ↦ le_trans (hl i) (hle i), hg⟩
private lemma hBoundedSet_subset_of_hAdj_mem {n : ℕ} {R : Type*} [Ring R]
    (S : Subgroup (GL (Fin n) R)) (hmem : ∀ k ε, hAdj k ε ∈ S) (κ : Fin (n - 1) → ℕ) :
    hBoundedSet n R κ ⊆ (S : Set (GL (Fin n) R)) := fun _ ⟨_, _, e⟩ ↦
  e ▸ S.list_prod_mem fun _ hx ↦ let ⟨p, _, ep⟩ := List.mem_map.mp hx; ep ▸ hmem p.1 p.2
theorem hBoundedSet_subset_diagonalSubgroup {n : ℕ} {R : Type*} [Ring R] (κ : Fin (n - 1) → ℕ) :
    hBoundedSet n R κ ⊆ (TauCeti.diagonalSubgroup (Fin n) R : Set (GL (Fin n) R)) :=
  hBoundedSet_subset_of_hAdj_mem _ hAdj_mem_diagonalSubgroup κ
theorem hBoundedSet_subset_elementarySubgroup {n : ℕ} {R : Type*} [Ring R] (κ : Fin (n - 1) → ℕ) :
    hBoundedSet n R κ ⊆ (TauCeti.elementarySubgroup (Fin n) R : Set (GL (Fin n) R)) :=
  hBoundedSet_subset_of_hAdj_mem _ hAdj_mem_elementarySubgroup κ
end HBoundedSet

/-! ### Commutator widths `c`, `C`, `C'` and central `+ 1` bounds -/
section CommutatorWidthsAndCenter

/-- Commutator width `c = sup {l_{D*}(ξ) | ξ ∈ [D*, D*]}` of `Dˣ`. -/
noncomputable def divUnitsCommutatorWidth (D : Type*) [DivisionRing D] : ℕ∞ :=
  Group.commutatorWidth Dˣ
/-- Definitional unfolding of `divUnitsCommutatorWidth`. -/
theorem divUnitsCommutatorWidth_def (D : Type*) [DivisionRing D] :
    divUnitsCommutatorWidth D = Group.commutatorWidth Dˣ := by rfl
theorem le_divUnitsCommutatorWidth {D : Type*} [DivisionRing D] (ξ : ↥(_root_.commutator Dˣ)) :
    (Group.commutatorLength ξ : ℕ∞) ≤ divUnitsCommutatorWidth D := Group.le_commutatorWidth ξ
theorem divUnitsCommutatorWidth_le_iff {D : Type*} [DivisionRing D] {k : ℕ∞} :
    divUnitsCommutatorWidth D ≤ k ↔
      ∀ ξ : ↥(_root_.commutator Dˣ), (Group.commutatorLength ξ : ℕ∞) ≤ k :=
  Group.commutatorWidth_le_iff

/-- Supremum `C = sup {l_{GL(n, D)}(g) | g ∈ E(n, D) \ Z(E(n, D))}` over `[GL(n, D), GL(n, D)]`. -/
noncomputable def nonCentralElemGLWidth (n : ℕ) (D : Type*) [DivisionRing D] : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ (g : ↥(_root_.commutator (GL (Fin n) D)))
    (hgE : (g : GL (Fin n) D) ∈ TauCeti.elementarySubgroup (Fin n) D),
      (⟨(g : GL (Fin n) D), hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center
        (TauCeti.elementarySubgroup (Fin n) D) ∧ (Group.commutatorLength g : ℕ∞) = k}
/-- Definitional unfolding of `nonCentralElemGLWidth`. -/
theorem nonCentralElemGLWidth_def (n : ℕ) (D : Type*) [DivisionRing D] :
    nonCentralElemGLWidth n D = sSup {k : ℕ∞ | ∃ (g : ↥(_root_.commutator (GL (Fin n) D)))
      (hgE : (g : GL (Fin n) D) ∈ TauCeti.elementarySubgroup (Fin n) D),
        (⟨(g : GL (Fin n) D), hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center
          (TauCeti.elementarySubgroup (Fin n) D) ∧ (Group.commutatorLength g : ℕ∞) = k} := by rfl
theorem le_nonCentralElemGLWidth {n : ℕ} {D : Type*} [DivisionRing D]
    {g : ↥(_root_.commutator (GL (Fin n) D))} (hgE : (g : GL (Fin n) D) ∈
      TauCeti.elementarySubgroup (Fin n) D) (hnc : (⟨(g : GL (Fin n) D), hgE⟩ :
        TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center (TauCeti.elementarySubgroup
          (Fin n) D)) : (Group.commutatorLength g : ℕ∞) ≤ nonCentralElemGLWidth n D :=
  le_sSup ⟨g, hgE, hnc, rfl⟩
theorem nonCentralElemGLWidth_le_iff {n : ℕ} {D : Type*} [DivisionRing D] {k : ℕ∞} :
    nonCentralElemGLWidth n D ≤ k ↔ ∀ (g : ↥(_root_.commutator (GL (Fin n) D)))
      (hgE : (g : GL (Fin n) D) ∈ TauCeti.elementarySubgroup (Fin n) D),
        (⟨(g : GL (Fin n) D), hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center
          (TauCeti.elementarySubgroup (Fin n) D) → (Group.commutatorLength g : ℕ∞) ≤ k := by
  rw [nonCentralElemGLWidth_def, sSup_le_iff]
  exact ⟨fun h g hgE hnc ↦ h _ ⟨g, hgE, hnc, rfl⟩, fun h _ ⟨g, hgE, hnc, e⟩ ↦ e ▸ h g hgE hnc⟩

/-- Supremum `C' = sup {l_{E(n, D)}(g) | g ∈ E(n, D) \ Z(E(n, D))}` over `[E(n, D), E(n, D)]`. -/
noncomputable def nonCentralElemWidth (n : ℕ) (D : Type*) [DivisionRing D] : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ g : ↥(_root_.commutator (TauCeti.elementarySubgroup (Fin n) D)),
    (g : TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center (TauCeti.elementarySubgroup
      (Fin n) D) ∧ (Group.commutatorLength g : ℕ∞) = k}
/-- Definitional unfolding of `nonCentralElemWidth`. -/
theorem nonCentralElemWidth_def (n : ℕ) (D : Type*) [DivisionRing D] :
    nonCentralElemWidth n D = sSup {k : ℕ∞ | ∃ g : ↥(_root_.commutator (TauCeti.elementarySubgroup
      (Fin n) D)), (g : TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center
        (TauCeti.elementarySubgroup (Fin n) D) ∧ (Group.commutatorLength g : ℕ∞) = k} := by rfl
theorem le_nonCentralElemWidth {n : ℕ} {D : Type*} [DivisionRing D]
    {g : ↥(_root_.commutator (TauCeti.elementarySubgroup (Fin n) D))} (hnc :
      (g : TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center (TauCeti.elementarySubgroup
        (Fin n) D)) : (Group.commutatorLength g : ℕ∞) ≤ nonCentralElemWidth n D :=
  le_sSup ⟨g, hnc, rfl⟩
theorem nonCentralElemWidth_le_iff {n : ℕ} {D : Type*} [DivisionRing D] {k : ℕ∞} :
    nonCentralElemWidth n D ≤ k ↔ ∀ g : ↥(_root_.commutator (TauCeti.elementarySubgroup (Fin n) D)),
      (g : TauCeti.elementarySubgroup (Fin n) D) ∉ Subgroup.center (TauCeti.elementarySubgroup
        (Fin n) D) → (Group.commutatorLength g : ℕ∞) ≤ k := by
  rw [nonCentralElemWidth_def, sSup_le_iff]
  exact ⟨fun h g hnc ↦ h _ ⟨g, hnc, rfl⟩, fun h _ ⟨g, hnc, e⟩ ↦ e ▸ h g hnc⟩

private lemma commutatorLength_le_of_mul_inv_bound {G : Type*} [Group G]
    (g g2 : ↥(_root_.commutator G)) (W : ℕ∞) (hg2 : Group.commutatorLength g2 ≤ 1)
    (hbound : (Group.commutatorLength (g * g2⁻¹) : ℕ∞) ≤ W) :
    (Group.commutatorLength g : ℕ∞) ≤ W + 1 := by
  have hmul := Group.commutatorLength_mul_le (g * g2⁻¹) g2; rw [inv_mul_cancel_right] at hmul
  exact le_trans (Nat.cast_le.mpr hmul)
    (by rw [Nat.cast_add]; exact add_le_add hbound (Nat.cast_le.mpr hg2))
private lemma notMem_center_mul_inv {G : Type*} [Group G] {g g2 : G}
    (hgZ : g ∈ Subgroup.center G) (hg2Z : g2 ∉ Subgroup.center G) :
    g * g2⁻¹ ∉ Subgroup.center G := fun h ↦ hg2Z (by
  have heq : g2 = (g * g2⁻¹)⁻¹ * g := by simp
  rw [heq]; exact (Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem h) hgZ)
private lemma nonCentral_commutator_elem_pair {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n) :
    let h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    let g2 := ⁅TauCeti.transvectionUnit h01 (1 : D), TauCeti.transvectionUnit h01.symm (1 : D)⁆
    ∃ hg2E : g2 ∈ TauCeti.elementarySubgroup (Fin n) D,
      g2 ∈ _root_.commutator (GL (Fin n) D) ∧
        (⟨g2, hg2E⟩ : TauCeti.elementarySubgroup (Fin n) D) ∈
          _root_.commutator (TauCeti.elementarySubgroup (Fin n) D) ∧
        (⟨g2, hg2E⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
          Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) := by
  intro h01 g2; obtain ⟨hg2E, hg2C, hg2EC, hg2_notZ⟩ :=
    commutatorElement_transvectionUnit_notMem_center (n := n) (R := D) hn
  exact ⟨hg2E, hg2C, hg2EC hg2E, fun h ↦ hg2_notZ ((center_elementarySubgroup_eq hn _).mp h)⟩

theorem commutatorLength_le_nonCentralElemGLWidth_add_one {n : ℕ} {D : Type*} [DivisionRing D]
    (hn : 2 ≤ n) {g : ↥(_root_.commutator (GL (Fin n) D))}
    (hgE : (g : GL (Fin n) D) ∈ TauCeti.elementarySubgroup (Fin n) D) :
    (Group.commutatorLength g : ℕ∞) ≤ nonCentralElemGLWidth n D + 1 := by
  by_cases hZ : (⟨(g : GL (Fin n) D), hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∈
      Subgroup.center (TauCeti.elementarySubgroup (Fin n) D)
  · obtain ⟨hg2E, hg2C, _, hg2_notZ⟩ := nonCentral_commutator_elem_pair (n := n) (D := D) hn
    have hg1E : ((g * ⟨_, hg2C⟩⁻¹ : ↥(_root_.commutator (GL (Fin n) D))) : GL (Fin n) D) ∈
        TauCeti.elementarySubgroup (Fin n) D :=
      (TauCeti.elementarySubgroup (Fin n) D).mul_mem hgE
        ((TauCeti.elementarySubgroup (Fin n) D).inv_mem hg2E)
    exact commutatorLength_le_of_mul_inv_bound g ⟨_, hg2C⟩ (nonCentralElemGLWidth n D)
      (Group.commutatorLength_commutatorElement_le_one _ _) (le_nonCentralElemGLWidth hg1E
        fun hg1Z ↦ (notMem_center_mul_inv hZ hg2_notZ) (by convert hg1Z using 1))
  · exact le_trans (le_nonCentralElemGLWidth hgE hZ) le_self_add

theorem commutatorLength_le_nonCentralElemWidth_add_one {n : ℕ} {D : Type*} [DivisionRing D]
    (hn : 3 ≤ n) (g : TauCeti.elementarySubgroup (Fin n) D) :
    ∃ hgC : g ∈ _root_.commutator (TauCeti.elementarySubgroup (Fin n) D),
      (Group.commutatorLength ⟨g, hgC⟩ : ℕ∞) ≤ nonCentralElemWidth n D + 1 := by
  have hgC : g ∈ _root_.commutator (TauCeti.elementarySubgroup (Fin n) D) := by
    have hx : (g : GL (Fin n) D) ∈ ⁅TauCeti.elementarySubgroup (Fin n) D,
        TauCeti.elementarySubgroup (Fin n) D⁆ := by
      rw [TauCeti.commutator_elementarySubgroup_self (n := Fin n) (by simpa using hn)]; exact g.2
    have hmap : (_root_.commutator (TauCeti.elementarySubgroup (Fin n) D)).map
        (TauCeti.elementarySubgroup (Fin n) D).subtype = ⁅TauCeti.elementarySubgroup (Fin n) D,
          TauCeti.elementarySubgroup (Fin n) D⁆ := by
      change Subgroup.map _ ⁅(⊤ : Subgroup _), ⊤⁆ = _
      rw [Subgroup.map_commutator]; congr 1 <;> ext x <;> simp
    rw [← hmap, Subgroup.mem_map] at hx; obtain ⟨y, hy, hyx⟩ := hx
    exact (Subtype.ext hyx : y = g) ▸ hy
  refine ⟨hgC, ?_⟩
  by_cases hZ : g ∈ Subgroup.center (TauCeti.elementarySubgroup (Fin n) D)
  · obtain ⟨hg2E, _, hg2EC, hg2_notZ⟩ :=
      nonCentral_commutator_elem_pair (n := n) (D := D) (by omega)
    have hlen : Group.commutatorLength (⟨⟨_, hg2E⟩, hg2EC⟩ :
        ↥(_root_.commutator (TauCeti.elementarySubgroup (Fin n) D))) ≤ 1 := by
      rw [show (⟨⟨_, hg2E⟩, hg2EC⟩ : ↥(_root_.commutator (TauCeti.elementarySubgroup (Fin n) D))) =
        ⟨⁅⟨_, TauCeti.transvectionUnit_mem_elementarySubgroup _ 1⟩,
          ⟨_, TauCeti.transvectionUnit_mem_elementarySubgroup _ 1⟩⁆,
         Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ from
        Subtype.ext (Subtype.ext rfl)]; exact Group.commutatorLength_commutatorElement_le_one _ _
    exact commutatorLength_le_of_mul_inv_bound ⟨g, hgC⟩ ⟨_, hg2EC⟩ (nonCentralElemWidth n D)
      hlen (le_nonCentralElemWidth (notMem_center_mul_inv hZ hg2_notZ))
  · exact le_trans (le_nonCentralElemWidth hZ) le_self_add
end CommutatorWidthsAndCenter

/-! ### Non-vacuity witness on `GL (Fin 2) ℚ` and `GL (Fin 3) ℚ` -/
section Witness

theorem notations_witness_finTwo_finThree_rat :
    (TauCeti.upperUnitriangularGroup (Fin 2) ℚ ⊓ lowerTriangularSubgroup (Fin 2) ℚ = ⊥) ∧
    (upperTriangularSubgroup (Fin 2) ℚ ⊓ lowerTriangularSubgroup (Fin 2) ℚ =
      TauCeti.diagonalSubgroup (Fin 2) ℚ) ∧
    (∀ g : TauCeti.elementarySubgroup (Fin 3) ℚ,
      ∃ hgC : g ∈ _root_.commutator (TauCeti.elementarySubgroup (Fin 3) ℚ),
        (Group.commutatorLength ⟨g, hgC⟩ : ℕ∞) ≤ nonCentralElemWidth 3 ℚ + 1) :=
  ⟨upperUnitriangularGroup_inf_lowerTriangularSubgroup (Fin 2) ℚ,
    upperTriangularSubgroup_inf_lowerTriangularSubgroup (Fin 2) ℚ,
    commutatorLength_le_nonCentralElemWidth_add_one (n := 3) (D := ℚ) (by decide)⟩

end Witness

end Papers.arxiv_2008_11773
