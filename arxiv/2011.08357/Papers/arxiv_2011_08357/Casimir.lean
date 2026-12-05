module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dene Lepine, "Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
\frak{osp}(1|2n)", arXiv:2011.08357v1, https://arxiv.org/abs/2011.08357.
Original paper copyright (c) 2020 Dene Lepine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_08357.Superalgebra
public import Papers.arxiv_2011_08357.Matrices

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Supercenter of `𝔘(𝔤𝔬𝔰𝔭(1|2n))`, Casimir Centrality, and Highest-Weight Eigenvalues

Formalizes the supercenter `𝒵(𝔤)` of `SuperUEA n` with respect to the canonical `ZMod 2`-grading
`LieSuperalgebra.envelopingGrading ℂ (gospGrading n)`, the canonical algebra homomorphism
`𝒵(𝔤) → 𝒫𝒟(ℂ^{1|2n})^𝔤` (Eq. (2.1), §2), the centrality of `zUEA n` and `casimirUEA n`,
and the highest-weight eigenvalue action of `casimirOp n` and `C^{μ.2} Z^{μ.1 - μ.2}` (Remark 3.7)
from Dene Lepine, *Explicit formulas for Eigenvalues of Capelli operators for the Lie superalgebra
`\frak{osp}(1|2n)`* (`arXiv:2011.08357v1`).
-/

public section

namespace Papers.arxiv_2011_08357

open Superalgebra LieSuperalgebra

/-! ### Supercenter `𝒵(𝔤)` via canonical `envelopingGrading` -/

private lemma ueaProj_mul (n : ℕ) (u v : SuperUEA n) :
    let U := envelopingGrading ℂ (gospGrading n)
    proj U 0 (u * v) = proj U 0 u * proj U 0 v + proj U 1 u * proj U 1 v ∧
    proj U 1 (u * v) = proj U 0 u * proj U 1 v + proj U 1 u * proj U 0 v := by
  intro U
  have h0 : proj U 0 u * proj U 0 v + proj U 1 u * proj U 1 v ∈ U 0 :=
    add_mem (SetLike.mul_mem_graded (proj_mem U 0 u) (proj_mem U 0 v))
      ((show (1 : ZMod 2) + 1 = 0 by decide) ▸
        SetLike.mul_mem_graded (proj_mem U 1 u) (proj_mem U 1 v))
  have h1 : proj U 0 u * proj U 1 v + proj U 1 u * proj U 0 v ∈ U 1 :=
    add_mem ((zero_add (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (proj_mem U 0 u) (proj_mem U 1 v))
      ((add_zero (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (proj_mem U 1 u) (proj_mem U 0 v))
  have hexp : u * v = (proj U 0 u * proj U 0 v + proj U 1 u * proj U 1 v) +
      (proj U 0 u * proj U 1 v + proj U 1 u * proj U 0 v) := by
    conv_lhs => rw [← proj_zero_add_proj_one U u, ← proj_zero_add_proj_one U v]
    simp only [add_mul, mul_add]; abel
  refine ⟨?_, ?_⟩ <;> rw [hexp, map_add]
  · rw [proj_of_mem_same U h0, proj_of_mem_ne U h1 (by decide), add_zero]
  · rw [proj_of_mem_ne U h0 (by decide), proj_of_mem_same U h1, zero_add]

/-- `ueaToPolyDiff n` intertwines the canonical `ZMod 2`-projections of `envelopingGrading` with
the homogeneous parts in `Module.End ℂ (SuperPoly n)`. -/
theorem ueaToPolyDiff_proj_envelopingGrading (n : ℕ) (i : ZMod 2) (u : SuperUEA n) :
    (ueaToPolyDiff n (proj (envelopingGrading ℂ (gospGrading n)) i u) :
        Module.End ℂ (SuperPoly n)) =
      homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) i
        (ueaToPolyDiff n u : Module.End ℂ (SuperPoly n)) := by
  let U := envelopingGrading ℂ (gospGrading n)
  have h0 := ueaToPolyDiff_mem_homogeneous (proj_mem U 0 u)
  have h1 := ueaToPolyDiff_mem_homogeneous (proj_mem U 1 u)
  have hsum : (ueaToPolyDiff n u : Module.End ℂ (SuperPoly n)) =
      (ueaToPolyDiff n (proj U 0 u) : Module.End ℂ (SuperPoly n)) +
        (ueaToPolyDiff n (proj U 1 u) : Module.End ℂ (SuperPoly n)) := by
    rw [← Subalgebra.coe_add, ← map_add, proj_zero_add_proj_one]
  rw [hsum]
  have hadd (k : ZMod 2) (f g : Module.End ℂ (SuperPoly n)) :
      homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) k (f + g) =
        homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) k f +
          homogeneousPart (superPolyParityGrading n) (superPolyParityGrading n) k g := by
    simp only [← proj_homogeneousSubmodule_apply (superPolyParityGrading n)
      (superPolyParityGrading n), map_add]
  rw [hadd]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [homogeneousPart_of_isHomogeneous _ _ h0,
      homogeneousPart_eq_zero_of_isHomogeneous_ne _ _ h1 (by decide), add_zero]
  · rw [homogeneousPart_eq_zero_of_isHomogeneous_ne _ _ h0 (by decide),
      homogeneousPart_of_isHomogeneous _ _ h1, zero_add]

/-- Supercenter `𝒵(𝔤)` of `SuperUEA n`: elements whose even and odd parts with respect to
`envelopingGrading ℂ (gospGrading n)` supercommute with `𝔤`. -/
noncomputable def superCenterUEA (n : ℕ) : Subalgebra ℂ (SuperUEA n) where
  carrier := {u | ∀ (d : ZMod 2) (x : Gosp n), x ∈ gospGrading n d →
    proj (envelopingGrading ℂ (gospGrading n)) 0 u * ueaIota n x =
      ueaIota n x * proj (envelopingGrading ℂ (gospGrading n)) 0 u ∧
    proj (envelopingGrading ℂ (gospGrading n)) 1 u * ueaIota n x =
      koszulSign 1 d • (ueaIota n x * proj (envelopingGrading ℂ (gospGrading n)) 1 u)}
  one_mem' _ _ _ := by
    have h1 : (1 : SuperUEA n) ∈ envelopingGrading ℂ (gospGrading n) 0 := SetLike.one_mem_graded _
    rw [proj_of_mem_same _ h1, proj_of_mem_ne _ h1 (by decide)]; simp
  zero_mem' _ _ _ := by simp
  add_mem' {u v} hu hv d x hx := by
    rw [map_add, map_add]
    exact ⟨by rw [add_mul, mul_add, (hu d x hx).1, (hv d x hx).1],
      by rw [add_mul, mul_add, smul_add, (hu d x hx).2, (hv d x hx).2]⟩
  mul_mem' {u v} hu hv d x hx := by
    obtain ⟨hE, hO⟩ := ueaProj_mul n u v; obtain ⟨huE, huO⟩ := hu d x hx
    obtain ⟨hvE, hvO⟩ := hv d x hx
    have hm {a b : SuperUEA n} {sa sb : Units ℤ} (ha : a * ueaIota n x = sa • (ueaIota n x * a))
        (hb : b * ueaIota n x = sb • (ueaIota n x * b)) :
        a * b * ueaIota n x = (sa * sb) • (ueaIota n x * (a * b)) := by
      rw [mul_assoc, hb, mul_smul_comm, ← mul_assoc, ha, smul_mul_assoc, smul_smul,
        mul_comm sb sa, mul_assoc]
    rw [hE, hO, add_mul, add_mul, mul_add, mul_add, smul_add,
      hm (sa := 1) (sb := 1) (by simpa using huE) (by simpa using hvE), hm huO hvO,
      hm (sa := 1) (by simpa using huE) hvO, hm (sb := 1) huO (by simpa using hvE)]
    simp only [koszulSign_mul_self, one_mul, mul_one, one_smul, and_self]
  algebraMap_mem' c _ x _ := by
    have hc : algebraMap ℂ (SuperUEA n) c ∈ envelopingGrading ℂ (gospGrading n) 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)
    rw [proj_of_mem_same _ hc, proj_of_mem_ne _ hc (by decide)]
    exact ⟨Algebra.commutes c (ueaIota n x), by simp⟩

@[simp, grind =] theorem mem_superCenterUEA_iff {n : ℕ} {u : SuperUEA n} :
    u ∈ superCenterUEA n ↔ ∀ (d : ZMod 2) (x : Gosp n), x ∈ gospGrading n d →
      proj (envelopingGrading ℂ (gospGrading n)) 0 u * ueaIota n x =
        ueaIota n x * proj (envelopingGrading ℂ (gospGrading n)) 0 u ∧
      proj (envelopingGrading ℂ (gospGrading n)) 1 u * ueaIota n x =
        koszulSign 1 d • (ueaIota n x * proj (envelopingGrading ℂ (gospGrading n)) 1 u) :=
  Iff.rfl

/-- An even element of the ordinary center of `SuperUEA n` lies in the supercenter `𝒵(𝔤)`. -/
theorem mem_superCenterUEA_of_even_mem_center {n : ℕ} {u : SuperUEA n}
    (heven : u ∈ envelopingGrading ℂ (gospGrading n) 0)
    (hcen : u ∈ Subalgebra.center ℂ (SuperUEA n)) :
    u ∈ superCenterUEA n := fun _ x _ ↦ by
  rw [proj_of_mem_same _ heven, proj_of_mem_ne _ heven (by decide)]
  exact ⟨(Subalgebra.mem_center_iff.mp hcen (ueaIota n x)).symm, by simp⟩

/-- The representation `ueaToPolyDiff n` maps `superCenterUEA n` into `polyDiffInvariant n`. -/
theorem ueaToPolyDiff_mem_polyDiffInvariant_of_mem_superCenter {n : ℕ} {u : SuperUEA n}
    (hu : u ∈ superCenterUEA n) : ueaToPolyDiff n u ∈ polyDiffInvariant n := by
  let ψ : SuperUEA n →ₐ[ℂ] Module.End ℂ (SuperPoly n) := (PolyDiffOp n).val.comp (ueaToPolyDiff n)
  rw [mem_polyDiffInvariant_iff]; intro d x hx
  obtain ⟨hE, hO⟩ := (mem_superCenterUEA_iff.mp hu) d x hx
  rw [← ueaToPolyDiff_proj_envelopingGrading n 0 u, ← ueaToPolyDiff_proj_envelopingGrading n 1 u,
    ← coe_ueaToPolyDiff_ueaIota n x]
  change supercommutator 0 d
      (ψ (proj (envelopingGrading ℂ (gospGrading n)) 0 u)) (ψ (ueaIota n x)) = 0 ∧
    supercommutator 1 d
      (ψ (proj (envelopingGrading ℂ (gospGrading n)) 1 u)) (ψ (ueaIota n x)) = 0
  refine ⟨by rw [supercommutator_zero_left, ← map_mul, hE, map_mul, sub_self], ?_⟩
  rw [supercommutator_def, ← map_mul, hO, koszulSign_smul_eq_ite, koszulSign_smul_eq_ite]
  split_ifs <;> simp [map_neg, map_mul]

/-- Canonical algebra homomorphism `𝒵(𝔤) →ₐ[ℂ] 𝒫𝒟(ℂ^{1|2n})^𝔤` (Eq. (2.1)). -/
noncomputable def centerToPolyDiffInvariant (n : ℕ) :
    superCenterUEA n →ₐ[ℂ] polyDiffInvariant n where
  toFun u := ⟨ueaToPolyDiff n u.1, ueaToPolyDiff_mem_polyDiffInvariant_of_mem_superCenter u.2⟩
  map_one' := Subtype.ext (map_one _); map_mul' u v := Subtype.ext (map_mul _ u.1 v.1)
  map_zero' := Subtype.ext (map_zero _); map_add' u v := Subtype.ext (map_add _ u.1 v.1)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)

@[simp] theorem coe_centerToPolyDiffInvariant (n : ℕ) (u : superCenterUEA n) :
    ((centerToPolyDiffInvariant n u : PolyDiffOp n) : Module.End ℂ (SuperPoly n)) =
      (ueaToPolyDiff n u.1 : Module.End ℂ (SuperPoly n)) := by rfl

/-- `zUEA n` lies in the even part of `envelopingGrading ℂ (gospGrading n)`. -/
theorem zUEA_mem_envelopingGrading_zero (n : ℕ) :
    zUEA n ∈ envelopingGrading ℂ (gospGrading n) 0 :=
  ι_mem_envelopingGrading (gospZ_mem_gospGrading_zero n)

/-- `zUEA n` belongs to the supercenter `superCenterUEA n`. -/
theorem zUEA_mem_superCenter (n : ℕ) : zUEA n ∈ superCenterUEA n :=
  mem_superCenterUEA_of_even_mem_center (zUEA_mem_envelopingGrading_zero n) (zUEA_mem_center n)

/-! ### Matrix superbrackets in `Osp n` and centrality of `casimirUEA n` -/

private lemma oddIdx_facts (n : ℕ) :
    (∀ i j : Fin n, oddIdx₁ i = oddIdx₁ j ↔ i = j) ∧
    (∀ i j : Fin n, oddIdx₂ i = oddIdx₂ j ↔ i = j) ∧
    (∀ i j : Fin n, oddIdx₁ i ≠ oddIdx₂ j) ∧ (∀ i j : Fin n, oddIdx₂ i ≠ oddIdx₁ j) ∧
    (∀ i : Fin n, oddIdx₁ i ≠ 0) ∧ (∀ i : Fin n, (0 : Fin (2 * n + 1)) ≠ oddIdx₁ i) ∧
    (∀ i : Fin n, oddIdx₂ i ≠ 0) ∧ (∀ i : Fin n, (0 : Fin (2 * n + 1)) ≠ oddIdx₂ i) := by
  refine ⟨fun _ _ ↦ by simp [Fin.ext_iff], fun _ _ ↦ by simp [Fin.ext_iff],
    fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩
  all_goals rw [Fin.ext_iff] at h; simp at h
  all_goals omega
private lemma mat_single_mul {n : ℕ} (a b c d : Fin (2 * n + 1)) :
    Matrix.single a b (1 : ℂ) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := by by_cases h : b = c <;> simp [h]
private noncomputable def ueaOsp (n : ℕ) := (ueaIota n).comp (LinearMap.inr ℂ ℂ (Osp n))
private lemma ueaOsp_apply (n : ℕ) (X : Osp n) : ueaOsp n X = ueaIota n (0, X) := rfl
private lemma osp_br_eq {n : ℕ} {d₁ d₂ : ZMod 2} {X Y Z : Osp n} (hX : X ∈ ospGrading n d₁)
    (hY : Y ∈ ospGrading n d₂) (h : supercommutator d₁ d₂ X.1 Y.1 = Z.1) :
    bracket (ospGrading n) X Y = Z :=
  Subtype.ext <| (coe_subalgebra_bracket _ _ _ X Y).trans <|
    (ofGradedAlgebra_bracket_apply_of_mem (glGrading n) (mem_subGrading_iff.mp hX)
      (mem_subGrading_iff.mp hY)).trans h
private lemma ospA_self {n : ℕ} (i : Fin n) : ospA n i i = cartanH n i :=
  Subtype.ext (by rw [ospA_val, cartanH_val])

/-- Odd-odd superbracket `{P_i, P_j} = B_{i,j}` in `Osp n`. -/
theorem bracket_ospP_ospP {n : ℕ} (i j : Fin n) :
    bracket (ospGrading n) (ospP n i) (ospP n j) = ospB n i j :=
  osp_br_eq (ospP_mem_ospGrading n i) (ospP_mem_ospGrading n j) <| by
    simp [supercommutator_one_one, ospP_val, ospB_val, oddIdx_facts n, add_mul, mul_add]
/-- Odd-odd superbracket `{Q_i, Q_j} = -C_{i,j}` in `Osp n`. -/
theorem bracket_ospQ_ospQ {n : ℕ} (i j : Fin n) :
    bracket (ospGrading n) (ospQ n i) (ospQ n j) = -ospC n i j :=
  osp_br_eq (ospQ_mem_ospGrading n i) (ospQ_mem_ospGrading n j) <| by
    simp [supercommutator_one_one, ospQ_val, ospC_val, oddIdx_facts n, sub_mul, mul_sub]; abel
/-- Odd-odd superbracket `{P_i, Q_j} = -A_{i,j}` in `Osp n`. -/
theorem bracket_ospP_ospQ {n : ℕ} (i j : Fin n) :
    bracket (ospGrading n) (ospP n i) (ospQ n j) = -ospA n i j :=
  osp_br_eq (ospP_mem_ospGrading n i) (ospQ_mem_ospGrading n j) <| by
    simp only [supercommutator_one_one, ospP_val, ospQ_val, Submodule.coe_neg, ospA_val, add_mul,
      mul_add, sub_mul, mul_sub, mat_single_mul, oddIdx_facts n, ↓reduceIte]
    split_ifs <;> (subst_vars; solve | abel | simp_all)
private lemma bracket_ospQ_ospP {n : ℕ} (k i : Fin n) :
    bracket (ospGrading n) (ospQ n k) (ospP n i) = -ospA n i k := by
  rw [bracket_skew (ospQ_mem_ospGrading n k) (ospP_mem_ospGrading n i)]
  simp only [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, bracket_ospP_ospQ]
private lemma bracket_ospP_ospA {n : ℕ} (k i j : Fin n) :
    bracket (ospGrading n) (ospP n k) (ospA n i j) = -(if k = j then ospP n i else 0) :=
  osp_br_eq (ospP_mem_ospGrading n k) (ospA_mem_ospGrading n i j) <| by
    simp only [supercommutator_zero_right, ospP_val, ospA_val, Submodule.coe_neg,
      apply_ite Subtype.val, Submodule.coe_zero, add_mul, mul_add, sub_mul, mul_sub,
      mat_single_mul, oddIdx_facts n, ↓reduceIte]
    split_ifs <;> (subst_vars; solve | abel | simp_all)
private lemma bracket_ospP_ospB {n : ℕ} (k i j : Fin n) :
    bracket (ospGrading n) (ospP n k) (ospB n i j) = 0 :=
  osp_br_eq (ospP_mem_ospGrading n k) (ospB_mem_ospGrading n i j) <| by
    simp [supercommutator_zero_right, ospP_val, ospB_val, oddIdx_facts n, add_mul, mul_add]
private lemma bracket_ospP_ospC {n : ℕ} (k i j : Fin n) :
    bracket (ospGrading n) (ospP n k) (ospC n i j) =
      -(if k = i then ospQ n j else 0) - (if k = j then ospQ n i else 0) :=
  osp_br_eq (ospP_mem_ospGrading n k) (ospC_mem_ospGrading n i j) <| by
    simp only [supercommutator_zero_right, ospP_val, ospC_val, Submodule.coe_sub,
      Submodule.coe_neg, apply_ite Subtype.val, Submodule.coe_zero, ospQ_val, add_mul, mul_add,
      mat_single_mul, oddIdx_facts n, ↓reduceIte]
    split_ifs <;> (subst_vars; solve | abel | simp_all)
private lemma bracket_ospQ_ospA {n : ℕ} (k i j : Fin n) :
    bracket (ospGrading n) (ospQ n k) (ospA n i j) = if k = i then ospQ n j else 0 :=
  osp_br_eq (ospQ_mem_ospGrading n k) (ospA_mem_ospGrading n i j) <| by
    simp only [supercommutator_zero_right, ospQ_val, ospA_val, apply_ite Subtype.val,
      Submodule.coe_zero, sub_mul, mul_sub, mat_single_mul, oddIdx_facts n, ↓reduceIte]
    split_ifs <;> (subst_vars; solve | abel | simp_all)
private lemma bracket_ospQ_ospB {n : ℕ} (k i j : Fin n) :
    bracket (ospGrading n) (ospQ n k) (ospB n i j) =
      -(if k = i then ospP n j else 0) - (if k = j then ospP n i else 0) :=
  osp_br_eq (ospQ_mem_ospGrading n k) (ospB_mem_ospGrading n i j) <| by
    simp only [supercommutator_zero_right, ospQ_val, ospB_val, Submodule.coe_sub,
      Submodule.coe_neg, apply_ite Subtype.val, Submodule.coe_zero, ospP_val, add_mul, mul_add,
      sub_mul, mul_sub, mat_single_mul, oddIdx_facts n, ↓reduceIte]
    split_ifs <;> (subst_vars; solve | abel | simp_all)
private lemma bracket_ospQ_ospC {n : ℕ} (k i j : Fin n) :
    bracket (ospGrading n) (ospQ n k) (ospC n i j) = 0 :=
  osp_br_eq (ospQ_mem_ospGrading n k) (ospC_mem_ospGrading n i j) <| by
    simp [supercommutator_zero_right, ospQ_val, ospC_val, oddIdx_facts n,
      add_mul, mul_add, sub_mul, mul_sub]
private lemma ueaOsp_comm_odd_even {n : ℕ} {X Y : Osp n} (_hX : X ∈ ospGrading n 1)
    (hY : Y ∈ ospGrading n 0) :
    ueaOsp n X * ueaOsp n Y - ueaOsp n Y * ueaOsp n X = ueaOsp n (bracket (ospGrading n) X Y) :=
  commutator_ι_of_mem_zero_right (gospGrading n) (0, X)
    (mem_gospGrading_zero_iff (x := (0, Y)).mpr hY)
private lemma ueaOsp_anticomm_odd_odd {n : ℕ} {X Y : Osp n} (hX : X ∈ ospGrading n 1)
    (hY : Y ∈ ospGrading n 1) :
    ueaOsp n X * ueaOsp n Y + ueaOsp n Y * ueaOsp n X = ueaOsp n (bracket (ospGrading n) X Y) :=
  anticommutator_ι_of_mem_one (gospGrading n) (mem_gospGrading_one_iff (x := (0, X)).mpr ⟨rfl, hX⟩)
    (mem_gospGrading_one_iff (x := (0, Y)).mpr ⟨rfl, hY⟩)

private def ad {R : Type*} [Ring R] (x y : R) : R := x * y - y * x
private lemma ad_mul {R : Type*} [Ring R] (x u v : R) :
    ad x (u * v) = ad x u * v + u * ad x v := by simp only [ad, sub_mul, mul_sub, mul_assoc]; abel
private lemma ad_add {R : Type*} [Ring R] (x u v : R) : ad x (u + v) = ad x u + ad x v := by
  simp only [ad, mul_add, add_mul]; abel
private lemma ad_sum {R ι : Type*} [Ring R] (s : Finset ι) (x : R) (f : ι → R) :
    ad x (∑ i ∈ s, f i) = ∑ i ∈ s, ad x (f i) := by
  simp only [ad, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
private lemma sum2_ite_fst {α : Type*} [AddCommMonoid α] {n : ℕ} (k : Fin n)
    (f : Fin n → Fin n → α) : (∑ i, ∑ j, if k = i then f i j else 0) = ∑ j, f k j := by
  rw [Finset.sum_comm]; simp
private lemma sum2_ite_snd {α : Type*} [AddCommMonoid α] {n : ℕ} (k : Fin n)
    (f : Fin n → Fin n → α) : (∑ i, ∑ j, if k = j then f i j else 0) = ∑ i, f i k := by simp
private lemma comm_sym_double_sum {n : ℕ} (k : Fin n) (x : SuperUEA n)
    (u v : Fin n → Fin n → SuperUEA n) (w : Fin n → SuperUEA n) (hu : ∀ i j, ad x (u i j) = 0)
    (hv : ∀ i j, ad x (v i j) = -(if k = i then w j else 0) - (if k = j then w i else 0))
    (hsym : ∀ i j, u i j = u j i) :
    ad x (∑ i, ∑ j, (1 / 2 : ℂ) • (u i j * v i j + v i j * u i j)) =
      ∑ i, -(u k i * w i + w i * u k i) := by
  have had_smul (c : ℂ) (y : SuperUEA n) : ad x (c • y) = c • ad x y := by
    simp only [ad, mul_smul_comm, smul_mul_assoc, smul_sub]
  simp_rw [ad_sum, had_smul, ad_add, ad_mul, hu, hv, zero_mul, mul_zero, zero_add, add_zero,
    ← Finset.smul_sum, show ∀ r s t : SuperUEA n, r * (-s - t) + (-s - t) * r =
      -(r * s + s * r) + -(r * t + t * r) from fun _ _ _ ↦ by
        simp only [mul_sub, sub_mul, mul_neg, neg_mul]; abel,
    mul_ite, ite_mul, mul_zero, zero_mul, ← ite_add_zero, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [sum2_ite_fst, sum2_ite_snd, show (∑ i, (u i k * w i + w i * u i k)) =
      ∑ i, (u k i * w i + w i * u k i) from Finset.sum_congr rfl fun i _ ↦ by rw [hsym i k],
    ← neg_add, ← two_smul ℂ, smul_neg, smul_smul]; norm_num
private lemma comm_pq_sum {n : ℕ} (x : SuperUEA n) (p q u v : Fin n → SuperUEA n)
    (hp : ∀ i, x * p i + p i * x = u i) (hq : ∀ i, x * q i + q i * x = v i) :
    ad x (∑ i, (p i * q i - q i * p i)) =
      ∑ i, (u i * q i - p i * v i - v i * p i + q i * u i) := by
  rw [ad_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ad, mul_sub, sub_mul, mul_assoc, ← hp i, ← hq i, add_mul, mul_add]; abel
private lemma comm_casimir_of_parts {n : ℕ} (x : SuperUEA n) (f₁ f₂ f₃ : Fin n → SuperUEA n)
    (h1 : ad x (∑ i, ∑ j, ueaOsp n (ospA n i j) * ueaOsp n (ospA n j i)) = ∑ i, f₁ i)
    (h2 : ad x (∑ i, ∑ j, (1 / 2 : ℂ) • (ueaOsp n (ospB n i j) * ueaOsp n (ospC n i j) +
      ueaOsp n (ospC n i j) * ueaOsp n (ospB n i j))) = ∑ i, f₂ i)
    (h3 : ad x (∑ i, (ueaOsp n (ospP n i) * ueaOsp n (ospQ n i) -
      ueaOsp n (ospQ n i) * ueaOsp n (ospP n i))) = ∑ i, f₃ i)
    (hsum : ∀ i, f₁ i + f₂ i + f₃ i = 0) : x * casimirUEA n = casimirUEA n * x := by
  apply sub_eq_zero.mp; change ad x (casimirUEA n) = 0
  rw [casimirUEA_def]; simp_rw [← ueaOsp_apply]
  rw [ad_add, ad_add, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ hsum i

/-- Every odd generator `P_k` commutes with `casimirUEA n` in `SuperUEA n`. -/
theorem comm_ospP_casimirUEA {n : ℕ} (k : Fin n) :
    ueaIota n (0, ospP n k) * casimirUEA n = casimirUEA n * ueaIota n (0, ospP n k) := by
  let p i := ueaOsp n (ospP n i); let q i := ueaOsp n (ospQ n i)
  let a i j := ueaOsp n (ospA n i j); let b i j := ueaOsp n (ospB n i j)
  let c i j := ueaOsp n (ospC n i j)
  have hc {Y} := ueaOsp_comm_odd_even (ospP_mem_ospGrading n k) (Y := Y)
  have ha {Y} := ueaOsp_anticomm_odd_odd (ospP_mem_ospGrading n k) (Y := Y)
  refine comm_casimir_of_parts (p k) (fun i ↦ -(p i * a k i + a k i * p i))
    (fun i ↦ -(b k i * q i + q i * b k i))
    (fun i ↦ b k i * q i - p i * (-a k i) - (-a k i) * p i + q i * b k i) ?_ ?_ ?_
    (fun i ↦ by simp only [mul_neg, neg_mul, sub_neg_eq_add]; abel)
  · have hPA i j : ad (p k) (ueaOsp n (ospA n i j)) = -(if k = j then p i else 0) := by
      simpa [ad, p, bracket_ospP_ospA, apply_ite (ueaOsp n)] using (hc (ospA_mem_ospGrading n i j))
    simp_rw [ad_sum, ad_mul, hPA, Finset.sum_add_distrib, neg_mul, mul_neg, Finset.sum_neg_distrib,
      ite_mul, mul_ite, zero_mul, mul_zero]
    rw [sum2_ite_fst, sum2_ite_snd, ← neg_add, ← Finset.sum_add_distrib]
  · exact comm_sym_double_sum k (p k) b c q
      (fun i j ↦ by simpa [ad, p, b, bracket_ospP_ospB] using (hc (ospB_mem_ospGrading n i j)))
      (fun i j ↦ by simpa [ad, p, c, q, bracket_ospP_ospC, apply_ite (ueaOsp n)] using
        (hc (ospC_mem_ospGrading n i j))) (fun i j ↦ congrArg (ueaOsp n) <| Subtype.ext (by
          rw [ospB_val, ospB_val, add_comm (Matrix.single (oddIdx₁ i) (oddIdx₂ j) 1)]))
  · exact comm_pq_sum (p k) p q (fun i ↦ b k i) (fun i ↦ -a k i)
      (fun i ↦ by simpa [p, b, bracket_ospP_ospP] using (ha (ospP_mem_ospGrading n i)))
      (fun i ↦ by simpa [p, q, a, bracket_ospP_ospQ] using (ha (ospQ_mem_ospGrading n i)))
/-- Every odd generator `Q_k` commutes with `casimirUEA n` in `SuperUEA n`. -/
theorem comm_ospQ_casimirUEA {n : ℕ} (k : Fin n) :
    ueaIota n (0, ospQ n k) * casimirUEA n = casimirUEA n * ueaIota n (0, ospQ n k) := by
  let p i := ueaOsp n (ospP n i); let q i := ueaOsp n (ospQ n i)
  let a i j := ueaOsp n (ospA n i j); let b i j := ueaOsp n (ospB n i j)
  let c i j := ueaOsp n (ospC n i j)
  have hc {Y} := ueaOsp_comm_odd_even (ospQ_mem_ospGrading n k) (Y := Y)
  have ha {Y} := ueaOsp_anticomm_odd_odd (ospQ_mem_ospGrading n k) (Y := Y)
  refine comm_casimir_of_parts (q k) (fun i ↦ q i * a i k + a i k * q i)
    (fun i ↦ -(c k i * p i + p i * c k i))
    (fun i ↦ (-a i k) * q i - p i * (-c k i) - (-c k i) * p i + q i * (-a i k)) ?_ ?_ ?_
    (fun i ↦ by simp only [mul_neg, neg_mul, sub_neg_eq_add]; abel)
  · have hQA i j : ad (q k) (ueaOsp n (ospA n i j)) = if k = i then q j else 0 := by
      simpa [ad, q, bracket_ospQ_ospA, apply_ite (ueaOsp n)] using (hc (ospA_mem_ospGrading n i j))
    simp_rw [ad_sum, ad_mul, hQA, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [sum2_ite_fst, sum2_ite_snd, ← Finset.sum_add_distrib]
  · rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [add_comm (b i j * c i j)]]
    exact comm_sym_double_sum k (q k) c b p
      (fun i j ↦ by simpa [ad, q, c, bracket_ospQ_ospC] using (hc (ospC_mem_ospGrading n i j)))
      (fun i j ↦ by simpa [ad, q, b, p, bracket_ospQ_ospB, apply_ite (ueaOsp n)] using
        (hc (ospB_mem_ospGrading n i j))) (fun i j ↦ congrArg (ueaOsp n) <| Subtype.ext (by
          rw [ospC_val, ospC_val, add_comm (Matrix.single (oddIdx₂ i) (oddIdx₁ j) 1)]))
  · exact comm_pq_sum (q k) p q (fun i ↦ -a i k) (fun i ↦ -c k i)
      (fun i ↦ by simpa [q, p, a, bracket_ospQ_ospP] using (ha (ospP_mem_ospGrading n i)))
      (fun i ↦ by simpa [q, c, bracket_ospQ_ospQ] using (ha (ospQ_mem_ospGrading n i)))

/-- `casimirUEA n` lies in the even part of `envelopingGrading ℂ (gospGrading n)`. -/
theorem casimirUEA_mem_envelopingGrading_zero (n : ℕ) :
    casimirUEA n ∈ envelopingGrading ℂ (gospGrading n) 0 := by
  have hev {X : Osp n} (hX : X ∈ ospGrading n 0) :
      ueaIota n (0, X) ∈ envelopingGrading ℂ (gospGrading n) 0 :=
    ι_mem_envelopingGrading (mem_gospGrading_zero_iff (x := (0, X)).mpr hX)
  have hod {X : Osp n} (hX : X ∈ ospGrading n 1) :
      ueaIota n (0, X) ∈ envelopingGrading ℂ (gospGrading n) 1 :=
    ι_mem_envelopingGrading (mem_gospGrading_one_iff (x := (0, X)).mpr ⟨rfl, hX⟩)
  have hmul0 {u v : SuperUEA n} (hu : u ∈ envelopingGrading ℂ (gospGrading n) 0)
      (hv : v ∈ envelopingGrading ℂ (gospGrading n) 0) :
      u * v ∈ envelopingGrading ℂ (gospGrading n) 0 := by
    simpa using SetLike.mul_mem_graded hu hv
  have hmul1 {u v : SuperUEA n} (hu : u ∈ envelopingGrading ℂ (gospGrading n) 1)
      (hv : v ∈ envelopingGrading ℂ (gospGrading n) 1) :
      u * v ∈ envelopingGrading ℂ (gospGrading n) 0 :=
    (show (1 : ZMod 2) + 1 = 0 by decide) ▸ SetLike.mul_mem_graded hu hv
  rw [casimirUEA_def]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      hmul0 (hev (ospA_mem_ospGrading n i j)) (hev (ospA_mem_ospGrading n j i))
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (add_mem
        (hmul0 (hev (ospB_mem_ospGrading n i j)) (hev (ospC_mem_ospGrading n i j)))
        (hmul0 (hev (ospC_mem_ospGrading n i j)) (hev (ospB_mem_ospGrading n i j))))
  · exact Submodule.sum_mem _ fun i _ ↦ sub_mem
      (hmul1 (hod (ospP_mem_ospGrading n i)) (hod (ospQ_mem_ospGrading n i)))
      (hmul1 (hod (ospQ_mem_ospGrading n i)) (hod (ospP_mem_ospGrading n i)))

/-- `casimirUEA n` belongs to the center of `SuperUEA n`. -/
theorem casimirUEA_mem_center (n : ℕ) : casimirUEA n ∈ Subalgebra.center ℂ (SuperUEA n) := by
  let C := casimirUEA n
  let T : Submodule ℂ (Osp n) :=
    { carrier := {X | ueaOsp n X * C = C * ueaOsp n X}, zero_mem' := by dsimp; simp
      add_mem' := fun hX hY ↦ by dsimp at *; rw [map_add, add_mul, mul_add, hX, hY]
      smul_mem' := fun _ _ hX ↦ by dsimp at *; rw [map_smul, smul_mul_assoc, mul_smul_comm, hX] }
  have hbr {X Y : Osp n} (hX : X ∈ ospGrading n 1) (hY : Y ∈ ospGrading n 1)
      (hcX : X ∈ T) (hcY : Y ∈ T) : bracket (ospGrading n) X Y ∈ T := by
    change ueaOsp n (bracket (ospGrading n) X Y) * C = C * ueaOsp n (bracket (ospGrading n) X Y)
    rw [← ueaOsp_anticomm_odd_odd hX hY, add_mul, mul_add]
    exact congrArg₂ (· + ·) (by rw [mul_assoc, hcY, ← mul_assoc, hcX, mul_assoc])
      (by rw [mul_assoc, hcX, ← mul_assoc, hcY, mul_assoc])
  let gP := ospP_mem_ospGrading n; let gQ := ospQ_mem_ospGrading n
  have hP i : ospP n i ∈ T := comm_ospP_casimirUEA i
  have hQ i : ospQ n i ∈ T := comm_ospQ_casimirUEA i
  have hn {X : Osp n} (h : -X ∈ T) : X ∈ T := neg_neg X ▸ T.neg_mem h
  have hB i j : ospB n i j ∈ T := bracket_ospP_ospP i j ▸ hbr (gP i) (gP j) (hP i) (hP j)
  have hC i j : ospC n i j ∈ T := hn (bracket_ospQ_ospQ i j ▸ hbr (gQ i) (gQ j) (hQ i) (hQ j))
  have hA i j : ospA n i j ∈ T := hn (bracket_ospP_ospQ i j ▸ hbr (gP i) (gQ j) (hP i) (hQ j))
  have hhalf {X Y : Osp n} (hXY : Y.1 = (2 : ℂ) • X.1) (hY : Y ∈ T) : X ∈ T := by
    rw [show Y = (2 : ℂ) • X from Subtype.ext hXY] at hY
    simpa [smul_smul] using T.smul_mem (1 / 2 : ℂ) hY
  have hs {f : Fin n → Osp n} (hf : ∀ i, f i ∈ T) : (∑ i, f i) ∈ T :=
    Submodule.sum_mem _ fun i _ ↦ hf i
  have hite {p : Prop} [Decidable p] {X : Osp n} (hX : X ∈ T) : (if p then X else 0) ∈ T := by
    by_cases h : p <;> simp [h, hX]
  have hOsp (M : Osp n) : M ∈ T := by
    rw [osp_eq_linearCombination M]
    exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (hs fun i ↦ T.smul_mem _ (ospA_self i ▸ hA i i))
      (hs fun i ↦ hs fun j ↦ hite (T.smul_mem _ (hA i j))))
      (hs fun i ↦ T.smul_mem _ (hhalf (by rw [ospB_val, ospBDiag_val, two_smul]) (hB i i))))
      (hs fun i ↦ hs fun j ↦ hite (T.smul_mem _ (hB i j))))
      (hs fun i ↦ T.smul_mem _ (hhalf (by rw [ospC_val, ospCDiag_val, two_smul]) (hC i i))))
      (hs fun i ↦ hs fun j ↦ hite (T.smul_mem _ (hC i j))))
      (hs fun i ↦ T.smul_mem _ (hP i))) (hs fun i ↦ T.smul_mem _ (hQ i))
  rw [mem_center_iff_forall_comm_ι]
  intro x
  have hx : x = x.1 • gospZ n + (0, x.2) :=
    Prod.ext (by change x.1 = x.1 * 1 + 0; ring) (by change x.2 = x.1 • (0 : Osp n) + x.2; simp)
  rw [hx, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    show ι (gospGrading n) (gospZ n) = zUEA n from rfl,
    show ι (gospGrading n) (0, x.2) = ueaOsp n x.2 from rfl,
    (Subalgebra.mem_center_iff.mp (zUEA_mem_center n) C).symm, hOsp x.2]
/-- `casimirUEA n` belongs to the supercenter `superCenterUEA n`. -/
theorem casimirUEA_mem_superCenter (n : ℕ) : casimirUEA n ∈ superCenterUEA n :=
  mem_superCenterUEA_of_even_mem_center (casimirUEA_mem_envelopingGrading_zero n)
    (casimirUEA_mem_center n)
/-- The Casimir differential operator on `SuperPoly n` induced by `casimirUEA n`. -/
noncomputable def casimirOp (n : ℕ) : Module.End ℂ (SuperPoly n) :=
  (ueaToPolyDiff n (casimirUEA n) : Module.End ℂ (SuperPoly n))
theorem casimirOp_def (n : ℕ) :
    casimirOp n = (ueaToPolyDiff n (casimirUEA n) : Module.End ℂ (SuperPoly n)) := by rfl
/-- The image of `casimirUEA n` in `PolyDiffOp n` lies in `polyDiffInvariant n`. -/
theorem casimirOp_mem_polyDiffInvariant (n : ℕ) :
    ueaToPolyDiff n (casimirUEA n) ∈ polyDiffInvariant n :=
  ueaToPolyDiff_mem_polyDiffInvariant_of_mem_superCenter (casimirUEA_mem_superCenter n)
/-- `casimirOp n` commutes with the action of every element of `Osp n`. -/
theorem casimirOp_comm_osp (n : ℕ) (X : Osp n) :
    casimirOp n * glAction n X.1 = glAction n X.1 * casimirOp n := by
  simpa only [map_mul, Subalgebra.coe_mul, coe_ueaToPolyDiff_ueaIota, gospAction_apply, zero_smul,
    zero_add, ← casimirOp_def] using
    congrArg (fun u ↦ (ueaToPolyDiff n u : Module.End ℂ (SuperPoly n)))
      (Subalgebra.mem_center_iff.mp (casimirUEA_mem_center n) (ueaIota n (0, X))).symm
/-- `casimirOp n` commutes with the Euler operator `eulerOp n`. -/
theorem casimirOp_comm_euler (n : ℕ) : casimirOp n * eulerOp n = eulerOp n * casimirOp n := by
  simpa only [map_mul, Subalgebra.coe_mul, coe_ueaToPolyDiff_zUEA, ← casimirOp_def] using
    congrArg (fun u ↦ (ueaToPolyDiff n u : Module.End ℂ (SuperPoly n)))
      (Subalgebra.mem_center_iff.mp (casimirUEA_mem_center n) (zUEA n)).symm
/-- `casimirOp n` is an even (`0`-homogeneous) endomorphism of `SuperPoly n`. -/
theorem casimirOp_isHomogeneous_zero (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (casimirOp n)
      (superPolyParityGrading n) (superPolyParityGrading n) 0 :=
  ueaToPolyDiff_mem_homogeneous (casimirUEA_mem_envelopingGrading_zero n)

/-! ### Highest-weight eigenvalues of `casimirOp n` and `basisElemUEA n μ` -/

/-- Central basis element `C^{μ.2} Z^{μ.1 - μ.2}` in `SuperUEA n` (Remark 3.7). -/
noncomputable def basisElemUEA (n : ℕ) (μ : ℕ × ℕ) : SuperUEA n :=
  casimirUEA n ^ μ.2 * zUEA n ^ (μ.1 - μ.2)
theorem basisElemUEA_def (n : ℕ) (μ : ℕ × ℕ) :
    basisElemUEA n μ = casimirUEA n ^ μ.2 * zUEA n ^ (μ.1 - μ.2) := by rfl
/-- `basisElemUEA n μ` lies in the supercenter `superCenterUEA n`. -/
theorem basisElemUEA_mem_superCenter (n : ℕ) (μ : ℕ × ℕ) :
    basisElemUEA n μ ∈ superCenterUEA n :=
  mul_mem (pow_mem (casimirUEA_mem_superCenter n) _) (pow_mem (zUEA_mem_superCenter n) _)
private lemma bracket_ospA_ospA_swap {n : ℕ} (i j : Fin n) :
    bracket (ospGrading n) (ospA n i j) (ospA n j i) = cartanH n i - cartanH n j :=
  osp_br_eq (ospA_mem_ospGrading n i j) (ospA_mem_ospGrading n j i) <| by
    simp [ospA_val, cartanH_val, oddIdx_facts n, sub_mul, mul_sub]; abel
private lemma bracket_ospB_ospC_same {n : ℕ} (i j : Fin n) :
    bracket (ospGrading n) (ospB n i j) (ospC n i j) =
      cartanH n i + cartanH n j + (if i = j then (2 : ℂ) • cartanH n i else 0) :=
  osp_br_eq (ospB_mem_ospGrading n i j) (ospC_mem_ospGrading n i j) <| by
    simp only [supercommutator_zero_left, ospB_val, ospC_val, Submodule.coe_add,
      apply_ite Subtype.val, Submodule.coe_zero, cartanH_val, add_mul, mul_add,
      mat_single_mul, oddIdx_facts n, ↓reduceIte, two_smul]
    split_ifs <;> (subst_vars; solve | abel | simp_all)
private lemma glAction_supercomm {n : ℕ} {d₁ d₂ : ZMod 2} {X Y : Osp n} (hX : X ∈ ospGrading n d₁)
    (hY : Y ∈ ospGrading n d₂) :
    supercommutator d₁ d₂ (glAction n X.1) (glAction n Y.1) =
      glAction n (bracket (ospGrading n) X Y).1 := by
  rw [← glAction_bracket n (mem_subGrading_iff.mp hX) (mem_subGrading_iff.mp hY),
    coe_subalgebra_bracket _ (isGradedSubmodule_ospSubmodule n) (bracket_mem_ospSubmodule n) X Y]

/-- Action of `casimirOp n` on any `osp(1|2n)` highest-weight vector of weight `w`. -/
theorem casimirOp_apply_of_highestWeight {n : ℕ} {v : SuperPoly n} {w : Fin n → ℂ}
    (hH : ∀ i : Fin n, glAction n (cartanH n i).1 v = w i • v)
    (hA : ∀ i j : Fin n, i < j → glAction n (ospA n i j).1 v = 0)
    (hB : ∀ i j : Fin n, glAction n (ospB n i j).1 v = 0)
    (hP : ∀ i : Fin n, glAction n (ospP n i).1 v = 0) :
    casimirOp n v = ((∑ i : Fin n, w i ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then w i - w j else 0) +
      (n : ℂ) * (∑ i : Fin n, w i)) • v := by
  let ψ : SuperUEA n →ₐ[ℂ] Module.End ℂ (SuperPoly n) := (PolyDiffOp n).val.comp (ueaToPolyDiff n)
  let act (X : Osp n) := glAction n X.1
  have hψ X : ψ (ueaIota n (0, X)) = act X := by
    simp [ψ, act, coe_ueaToPolyDiff_ueaIota, gospAction_apply]
  have hcomm {X Y : Osp n} (hX : X ∈ ospGrading n 0) (hY : Y ∈ ospGrading n 0) :
      act X (act Y v) = act Y (act X v) + act (bracket (ospGrading n) X Y) v :=
    eq_add_of_sub_eq' <| by
      simpa [act, mul_apply_eq_comp] using LinearMap.congr_fun (glAction_supercomm hX hY) v
  have hT1 : (∑ i, ∑ j, act (ospA n i j) (act (ospA n j i) v)) =
      ((∑ i, w i ^ 2) + (∑ i, ∑ j, if i < j then w i - w j else 0)) • v := by
    have hterm i j : act (ospA n i j) (act (ospA n j i) v) =
        (if i = j then w i ^ 2 else 0) • v + (if i < j then w i - w j else 0) • v := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [hcomm (ospA_mem_ospGrading n i j) (ospA_mem_ospGrading n j i), hA i j hij, map_zero,
          zero_add, bracket_ospA_ospA_swap]; simp [act, hH i, hH j, hij, hij.ne, sub_smul]
      · rw [ospA_self, hH i, map_smul, hH i, smul_smul, ← sq]; simp
      · rw [hA j i hji, map_zero]; simp [hji.ne', not_lt.mpr hji.le]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, add_smul]
  have hT2 : (∑ i, ∑ j, (1 / 2 : ℂ) • (act (ospB n i j) (act (ospC n i j) v) +
      act (ospC n i j) (act (ospB n i j) v))) = (((n : ℂ) + 1) * ∑ i, w i) • v := by
    have hterm i j : (1 / 2 : ℂ) • (act (ospB n i j) (act (ospC n i j) v) +
        act (ospC n i j) (act (ospB n i j) v)) =
        ((1 / 2 : ℂ) * (w i + w j + if i = j then 2 * w i else 0)) • v := by
      rw [hB i j, map_zero, add_zero,
        hcomm (ospB_mem_ospGrading n i j) (ospC_mem_ospGrading n i j), hB i j, map_zero, zero_add,
        bracket_ospB_ospC_same]
      by_cases hij : i = j <;> simp [act, hH, hij, smul_smul, ← add_smul]
    simp_rw [hterm, ← Finset.sum_smul]; congr 1
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]; ring
  have hT3 : (∑ i, (act (ospP n i) (act (ospQ n i) v) - act (ospQ n i) (act (ospP n i) v))) =
      (-(∑ i, w i)) • v := by
    have hterm i : act (ospP n i) (act (ospQ n i) v) - act (ospQ n i) (act (ospP n i) v) =
        (-w i) • v := by
      rw [hP i, map_zero, sub_zero]
      simpa [supercommutator_one_one, act, mul_apply_eq_comp, hP i, bracket_ospP_ospQ,
        ospA_self, hH i] using LinearMap.congr_fun
          (glAction_supercomm (ospP_mem_ospGrading n i) (ospQ_mem_ospGrading n i)) v
    simp_rw [hterm, ← Finset.sum_smul, Finset.sum_neg_distrib]
  rw [casimirOp_def]; change ψ (casimirUEA n) v = _; rw [casimirUEA_def]
  simp only [map_add, map_sum, map_smul, map_sub, map_mul, hψ, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  rw [hT1, hT2, hT3, ← add_smul, ← add_smul]; congr 1; ring
/-- Action of `casimirOp n` on a fundamental highest-weight vector (`w_i = 1_{i < ℓ}`, Rmk 3.7). -/
theorem casimirOp_apply_of_fundamentalWeight {n ℓ : ℕ} (hℓ : ℓ ≤ n) {v : SuperPoly n}
    (hH : ∀ i : Fin n, glAction n (cartanH n i).1 v = (if i.val < ℓ then (1 : ℂ) else 0) • v)
    (hA : ∀ i j : Fin n, i < j → glAction n (ospA n i j).1 v = 0)
    (hB : ∀ i j : Fin n, glAction n (ospB n i j).1 v = 0)
    (hP : ∀ i : Fin n, glAction n (ospP n i).1 v = 0) :
    casimirOp n v = ((2 * (n : ℂ) + 1) * (ℓ : ℂ) - (ℓ : ℂ) ^ 2) • v := by
  let w : Fin n → ℂ := fun i ↦ if i.val < ℓ then 1 else 0
  have hsum : (∑ i : Fin n, w i) = (ℓ : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < ℓ then (1 : ℂ) else 0) n, Finset.sum_boole,
      show (Finset.range n).filter (· < ℓ) = Finset.range ℓ from
        Finset.ext fun k ↦ by simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.card_range]
  have hsum_not : (∑ i : Fin n, if ℓ ≤ i.val then (1 : ℂ) else 0) = (n : ℂ) - (ℓ : ℂ) := by
    refine eq_sub_of_add_eq' ?_; rw [← hsum, ← Finset.sum_add_distrib]
    simp [show ∀ i : Fin n, w i + (if ℓ ≤ i.val then (1 : ℂ) else 0) = 1 from
      fun i ↦ by simp only [w]; split_ifs <;> solve | ring | omega]
  have hsq : (∑ i : Fin n, w i ^ 2) = (ℓ : ℂ) := by
    simpa [show ∀ i : Fin n, w i ^ 2 = w i from fun i ↦ by simp only [w]; split_ifs <;> ring]
      using hsum
  have hlt : (∑ i : Fin n, ∑ j : Fin n, if i < j then w i - w j else 0) =
      (ℓ : ℂ) * ((n : ℂ) - (ℓ : ℂ)) := by
    have hfac i j : (if i < j then w i - w j else 0) =
        w i * (if ℓ ≤ j.val then (1 : ℂ) else 0) := by
      by_cases hij : i < j <;> simp only [w, hij, ↓reduceIte] <;>
        (have := Fin.lt_def (a := i) (b := j); split_ifs <;> solve | ring | omega)
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, hsum, hsum_not]
  rw [casimirOp_apply_of_highestWeight (w := w) hH hA hB hP, hsq, hlt, hsum]; congr 1; ring
private lemma end_pow_apply_of_eigenvector {n : ℕ} {T : Module.End ℂ (SuperPoly n)} {c : ℂ}
    {v : SuperPoly n} (h : T v = c • v) (k : ℕ) : (T ^ k) v = c ^ k • v :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, mul_comm c, pow_succ]) k
/-- Action of `C^{μ.2} Z^{μ.1 - μ.2}` on a joint eigenvector gives `λ_{μ, ν}(n)` (Remark 3.7). -/
theorem basisElemUEA_apply_of_eigenvector {n : ℕ} (μ ν : ℕ × ℕ) {v : SuperPoly n}
    (hC : casimirOp n v =
      ((2 * (n : ℂ) + 1) * (ellCoeff n ν : ℂ) - (ellCoeff n ν : ℂ) ^ 2) • v)
    (hE : eulerOp n v = ((ν.1 + ν.2 : ℕ) : ℂ) • v) :
    (ueaToPolyDiff n (basisElemUEA n μ) : Module.End ℂ (SuperPoly n)) v =
      Polynomial.aeval (n : ℂ) (lambdaEntryPoly n μ ν) • v := by
  rw [basisElemUEA_def, map_mul, map_pow, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
    Subalgebra.coe_pow, ← casimirOp_def, coe_ueaToPolyDiff_zUEA, mul_apply_eq_comp,
    end_pow_apply_of_eigenvector hE, map_smul, end_pow_apply_of_eigenvector hC, smul_smul,
    aeval_lambdaEntryPoly]
  congr 1; rw [Nat.cast_add, mul_comm]

end Papers.arxiv_2011_08357
