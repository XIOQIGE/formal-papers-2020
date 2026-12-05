module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Projective Line Geometry, Equiangular Lines, and Gerzon's Bound

Formalizes the foundational real projective line geometry used in Section 2 of Benjamin Nasmith's
*An Exceptional Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933`):
scale-invariant absolute cosines and orthogonality on `ℙ ℝ E`, equiangular line sets, Gerzon's
absolute bound `d * (d + 1) / 2`, and the regular hexagon in `ℝ²` saturating Gerzon's bound, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace Matrix
open Projectivization (mk submodule_mk)
open Finset
open Submodule (mem_span_singleton mem_span_singleton_self smul_mem)

variable {E : Type*} [NormedAddCommGroup E]
private lemma norm1_sq {v : E} (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
private lemma nz_norm1 {v : E} (h : ‖v‖ = 1) : v ≠ 0 := norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)
variable [InnerProductSpace ℝ E]

/-! ### 1. Scale-Invariant Real Projective Geometry -/

/-- The 1-dimensional subspace of `E` corresponding to a projective line `l : ℙ ℝ E`. -/
noncomputable def lineSubmodule (l : ℙ ℝ E) : Submodule ℝ E := l.submodule
theorem lineSubmodule_def : (lineSubmodule : ℙ ℝ E → Submodule ℝ E) = (·.submodule) := by rfl
@[simp] theorem lineSubmodule_apply (l : ℙ ℝ E) : lineSubmodule l = l.submodule := by rfl

private lemma vecCosine_smul (u a b : {x : E // x ≠ 0}) (t : ℝ) (ht : a = t • (b : E)) :
    |⟪(u : E), (a : E)⟫_ℝ| / (‖(u : E)‖ * ‖(a : E)‖) =
      |⟪(u : E), (b : E)⟫_ℝ| / (‖(u : E)‖ * ‖(b : E)‖) := by
  have ht0 : t ≠ 0 := fun h0 ↦ a.2 (by rw [ht, h0, zero_smul])
  rw [ht, real_inner_smul_right, abs_mul, norm_smul, Real.norm_eq_abs]
  have : |t| ≠ 0 := abs_ne_zero.mpr ht0; field_simp

/-- The absolute cosine `|cos θ|` between two real projective lines in `ℙ ℝ E`. -/
noncomputable def lineCosine (l₁ l₂ : ℙ ℝ E) : ℝ :=
  Projectivization.lift (fun u ↦ Projectivization.lift
    (fun v ↦ |⟪(u : E), (v : E)⟫_ℝ| / (‖(u : E)‖ * ‖(v : E)‖)) (vecCosine_smul u) l₂)
    (fun a b t h ↦ by
      induction l₂ using Projectivization.ind with | h v hv =>
      simpa [real_inner_comm, mul_comm] using vecCosine_smul ⟨v, hv⟩ a b t h) l₁
@[simp] theorem lineCosine_mk (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    lineCosine (mk ℝ u hu) (mk ℝ v hv) = |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) := by rfl
theorem lineCosine_def (l₁ l₂ : ℙ ℝ E) :
    lineCosine l₁ l₂ = |⟪l₁.rep, l₂.rep⟫_ℝ| / (‖l₁.rep‖ * ‖l₂.rep‖) := by
  conv_lhs => rw [← l₁.mk_rep, ← l₂.mk_rep, lineCosine_mk]
@[simp] theorem lineCosine_self (l : ℙ ℝ E) : lineCosine l l = 1 := by
  induction l using Projectivization.ind with | h u hu =>
  have h := norm_ne_zero_iff.mpr hu
  rw [lineCosine_mk, real_inner_self_eq_norm_mul_norm, abs_of_nonneg (mul_self_nonneg _),
    div_self (mul_ne_zero h h)]
theorem lineCosine_comm (l₁ l₂ : ℙ ℝ E) : lineCosine l₁ l₂ = lineCosine l₂ l₁ := by
  induction l₁ using Projectivization.ind with | h u _ =>
  induction l₂ using Projectivization.ind with | h v _ =>
  rw [lineCosine_mk, lineCosine_mk, real_inner_comm, mul_comm ‖u‖]
theorem lineCosine_nonneg (l₁ l₂ : ℙ ℝ E) : 0 ≤ lineCosine l₁ l₂ := by
  induction l₁ using Projectivization.ind with | h u _ =>
  induction l₂ using Projectivization.ind with | h v _ => rw [lineCosine_mk]; positivity
theorem lineCosine_le_one (l₁ l₂ : ℙ ℝ E) : lineCosine l₁ l₂ ≤ 1 := by
  induction l₁ using Projectivization.ind with | h u _ =>
  induction l₂ using Projectivization.ind with | h v _ =>
  simpa [abs_div, abs_mul, abs_norm] using abs_real_inner_div_norm_mul_norm_le_one u v
theorem lineCosine_eq_one_iff (l₁ l₂ : ℙ ℝ E) : lineCosine l₁ l₂ = 1 ↔ l₁ = l₂ := by
  induction l₁ using Projectivization.ind with | h u hu =>
  induction l₂ using Projectivization.ind with | h v hv =>
  have h1 := abs_real_inner_div_norm_mul_norm_eq_one_iff u v
  rw [abs_div, abs_mul, abs_norm, abs_norm, ← lineCosine_mk u v hu hv] at h1
  rw [h1, Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨_, r, hr, h⟩ ↦ ⟨r⁻¹, by rw [h, inv_smul_smul₀ hr]⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hu (by rw [← ha, h0, zero_smul])
  exact ⟨hu, a⁻¹, inv_ne_zero ha0, by rw [← ha, inv_smul_smul₀ ha0]⟩
theorem lineCosine_lt_one_of_ne {l₁ l₂ : ℙ ℝ E} (h : l₁ ≠ l₂) : lineCosine l₁ l₂ < 1 :=
  lt_of_le_of_ne (lineCosine_le_one l₁ l₂) fun e ↦ h ((lineCosine_eq_one_iff l₁ l₂).mp e)
theorem lineCosine_eq_abs_inner_of_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) : lineCosine (mk ℝ u hu₀) (mk ℝ v hv₀) = |⟪u, v⟫_ℝ| := by
  rw [lineCosine_mk, hu, hv, mul_one, div_one]
theorem mk_eq_iff_mem_submodule {u : E} (hu : u ≠ 0) (l : ℙ ℝ E) :
    mk ℝ u hu = l ↔ u ∈ l.submodule := by
  induction l using Projectivization.ind with | h v hv =>
  rw [Projectivization.mk_eq_mk_iff', submodule_mk, mem_span_singleton]
theorem exists_unitRep (l : ℙ ℝ E) : ∃ (u : E) (hu : u ≠ 0), ‖u‖ = 1 ∧ mk ℝ u hu = l := by
  have hn : ‖‖l.rep‖⁻¹ • l.rep‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr l.rep_ne_zero)]
  exact ⟨_, nz_norm1 hn, hn, (mk_eq_iff_mem_submodule _ l).mpr
    (by rw [Projectivization.submodule_eq]; exact smul_mem _ _ (mem_span_singleton_self _))⟩
theorem eq_or_eq_neg_of_unit_mem_submodule {u v : E} {l : ℙ ℝ E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hul : u ∈ l.submodule) (hvl : v ∈ l.submodule) : v = u ∨ v = -u := by
  rw [← (mk_eq_iff_mem_submodule (nz_norm1 hu) l).mpr hul, submodule_mk] at hvl
  rcases mem_span_singleton.mp hvl with ⟨r, rfl⟩
  rcases (abs_eq (zero_le_one' ℝ)).mp
    (by rwa [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv : |r| = 1) with rfl | rfl <;> simp

/-- Orthogonality of two real projective lines in `ℙ ℝ E`. -/
def LineOrthogonal (l₁ l₂ : ℙ ℝ E) : Prop := lineCosine l₁ l₂ = 0
theorem lineOrthogonal_def :
    (LineOrthogonal : ℙ ℝ E → ℙ ℝ E → Prop) = fun l₁ l₂ ↦ lineCosine l₁ l₂ = 0 := by rfl
theorem lineOrthogonal_iff (l₁ l₂ : ℙ ℝ E) : LineOrthogonal l₁ l₂ ↔ lineCosine l₁ l₂ = 0 := by
  rfl
theorem lineOrthogonal_comm {l₁ l₂ : ℙ ℝ E} : LineOrthogonal l₁ l₂ ↔ LineOrthogonal l₂ l₁ := by
  simp only [lineOrthogonal_iff, lineCosine_comm]
@[simp] theorem not_lineOrthogonal_self (l : ℙ ℝ E) : ¬ LineOrthogonal l l := by
  simp [lineOrthogonal_iff]
@[simp] theorem lineOrthogonal_mk (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    LineOrthogonal (mk ℝ u hu) (mk ℝ v hv) ↔ ⟪u, v⟫_ℝ = 0 := by
  rw [lineOrthogonal_iff, lineCosine_mk, div_eq_zero_iff, abs_eq_zero]
  exact or_iff_left (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv))
theorem lineOrthogonal_iff_forall_mem_submodule (l₁ l₂ : ℙ ℝ E) :
    LineOrthogonal l₁ l₂ ↔ ∀ u ∈ l₁.submodule, ∀ v ∈ l₂.submodule, ⟪u, v⟫_ℝ = 0 := by
  induction l₁ using Projectivization.ind with | h u hu =>
  induction l₂ using Projectivization.ind with | h v hv =>
  rw [lineOrthogonal_mk, submodule_mk, submodule_mk]
  refine ⟨fun huv x hx y hy ↦ ?_, fun h ↦ h u (mem_span_singleton_self _) v
    (mem_span_singleton_self _)⟩
  rcases mem_span_singleton.mp hx with ⟨_, rfl⟩; rcases mem_span_singleton.mp hy with ⟨_, rfl⟩
  simp [real_inner_smul_left, real_inner_smul_right, huv]

/-! ### 2. Equiangular Lines, Gerzon's Absolute Bound, and Regular Hexagon -/

/-- A finite set of lines `S` is equiangular with common cosine `c ≥ 0`. -/
def IsEquiangularWith (S : Finset (ℙ ℝ E)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → lineCosine l₁ l₂ = c
theorem isEquiangularWith_def : (IsEquiangularWith : Finset (ℙ ℝ E) → ℝ → Prop) =
    fun S c ↦ 0 ≤ c ∧ ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → lineCosine l₁ l₂ = c := by rfl
theorem isEquiangularWith_iff (S : Finset (ℙ ℝ E)) (c : ℝ) :
    IsEquiangularWith S c ↔ 0 ≤ c ∧ ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → lineCosine l₁ l₂ = c := by
  rfl
theorem IsEquiangularWith.nonneg {S : Finset (ℙ ℝ E)} {c : ℝ} (hS : IsEquiangularWith S c) :
    0 ≤ c := ((isEquiangularWith_iff S c).mp hS).1
theorem IsEquiangularWith.lineCosine_eq {S : Finset (ℙ ℝ E)} {c : ℝ}
    (hS : IsEquiangularWith S c) {l₁ l₂ : ℙ ℝ E} (hl₁ : l₁ ∈ S) (hl₂ : l₂ ∈ S) (hne : l₁ ≠ l₂) :
    lineCosine l₁ l₂ = c :=
  ((isEquiangularWith_iff S c).mp hS).2 l₁ hl₁ l₂ hl₂ hne
/-- A finite set of lines `S` is equiangular if it is equiangular with some cosine `c ≥ 0`. -/
def IsEquiangular (S : Finset (ℙ ℝ E)) : Prop := ∃ c : ℝ, IsEquiangularWith S c
theorem isEquiangular_def :
    (IsEquiangular : Finset (ℙ ℝ E) → Prop) = fun S ↦ ∃ c : ℝ, IsEquiangularWith S c := by rfl
theorem isEquiangular_iff (S : Finset (ℙ ℝ E)) :
    IsEquiangular S ↔ ∃ c : ℝ, IsEquiangularWith S c := by rfl

private lemma card_upperTri (d : ℕ) :
    Fintype.card (Σ j : Fin d, Fin (j.1 + 1)) = d * (d + 1) / 2 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (· + 1)]
  rw [sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, mul_one]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd,
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd]
  cases d with | zero => simp | succ n => simp; ring

/-- Gerzon's absolute bound: an equiangular set of lines in `E` has cardinality at most
`d * (d + 1) / 2`, where `d = Module.finrank ℝ E`. -/
theorem card_le_gerzon_of_isEquiangularWith [FiniteDimensional ℝ E]
    {S : Finset (ℙ ℝ E)} {c : ℝ} (hS : IsEquiangularWith S c) :
    S.card ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 := by
  classical
  by_cases hcard : S.card ≤ 1
  · rcases Nat.eq_zero_or_pos S.card with h0 | _; · omega
    obtain ⟨l, _⟩ := card_eq_one.mp (by omega : S.card = 1)
    have : Nontrivial E := ⟨⟨l.rep, 0, l.rep_ne_zero⟩⟩
    have := Module.finrank_pos (R := ℝ) (M := E)
    exact (by omega : S.card ≤ 1).trans ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith))
  obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
  have hc1 : 0 < 1 - c ^ 2 := by
    have := hS.1; have := (hS.2 l₁ hl₁ l₂ hl₂ hne) ▸ lineCosine_lt_one_of_ne hne; nlinarith
  let d := Module.finrank ℝ E; let b := stdOrthonormalBasis ℝ E
  let u : S → E := fun l ↦ (exists_unitRep l.1).choose
  have hu_n (l : S) : ‖u l‖ = 1 := (exists_unitRep l.1).choose_spec.2.1
  have hu_sq (x y : S) : ⟪u x, u y⟫_ℝ ^ 2 = if x = y then 1 else c ^ 2 := by
    by_cases hxy : x = y
    · subst hxy; simp [hu_n]
    · have hcos := hS.2 x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h))
      rw [← (exists_unitRep x.1).choose_spec.2.2, ← (exists_unitRep y.1).choose_spec.2.2,
        lineCosine_eq_abs_inner_of_unit (hu_n x) (hu_n y)] at hcos
      simp only [hxy, ↓reduceIte, ← sq_abs ⟪u x, u y⟫_ℝ, hcos]
  have hli : LinearIndependent ℝ (fun (l : S) (p : Σ j : Fin d, Fin (j.1 + 1)) ↦
      b.repr (u l) ⟨p.2.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp p.2.2) p.1.2⟩ *
        b.repr (u l) p.1) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hent (i j : Fin d) : ∑ l : S, a l * (b.repr (u l) i * b.repr (u l) j) = 0 := by
      rcases le_total i j with hij | hji
      · simpa [sum_apply, smul_eq_mul] using congrFun ha ⟨j, ⟨i.1, Nat.lt_succ_of_le hij⟩⟩
      · simpa [sum_apply, smul_eq_mul, mul_comm (b.repr _ j)] using
          congrFun ha ⟨i, ⟨j.1, Nat.lt_succ_of_le hji⟩⟩
    have hAx (x : S) : (1 - c ^ 2) * a x + c ^ 2 * ∑ y : S, a y = 0 := by
      have hc (y : S) : ∑ i, b.repr (u x) i * b.repr (u y) i = ⟪u x, u y⟫_ℝ := by
        rw [← b.repr.inner_map_map (u x) (u y), EuclideanSpace.inner_eq_star_dotProduct]
        exact sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      have h1 : ∑ y : S, a y * ⟪u x, u y⟫_ℝ ^ 2 = 0 := by
        have h2 (y : S) : a y * ⟪u x, u y⟫_ℝ ^ 2 = ∑ i, ∑ j,
            b.repr (u x) i * b.repr (u x) j * (a y * (b.repr (u y) i * b.repr (u y) j)) := by
          rw [← hc y, sq, sum_mul_sum, mul_sum]; simp_rw [mul_sum]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        simp_rw [h2]; rw [sum_comm]; refine sum_eq_zero fun i _ ↦ ?_; rw [sum_comm]
        exact sum_eq_zero fun j _ ↦ by simp_rw [← mul_sum, hent i j, mul_zero]
      have hsp (y : S) : a y * (if x = y then (1 : ℝ) else c ^ 2) =
          (if x = y then (1 - c ^ 2) * a x else 0) + c ^ 2 * a y := by
        by_cases hxy : x = y <;> [subst hxy; skip] <;> simp [*, mul_comm]; ring
      simp_rw [hu_sq, hsp, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum] at h1
      exact h1
    have hK : ∑ y : S, a y = 0 := by
      have hsum := sum_eq_zero (s := univ) fun (x : S) _ ↦ hAx x
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
      have := hS.1; have : (0 : ℝ) < (1 - c ^ 2) + (Fintype.card S : ℝ) * c ^ 2 := by positivity
      nlinarith
    intro x; have := hAx x; rw [hK, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hc1.ne'
  have hle := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_pi, card_upperTri d] at hle

theorem card_le_gerzon_of_isEquiangular [FiniteDimensional ℝ E] {S : Finset (ℙ ℝ E)}
    (hS : IsEquiangular S) : S.card ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 :=
  let ⟨_, hc⟩ := hS; card_le_gerzon_of_isEquiangularWith hc
theorem card_le_choose_of_isEquiangular [FiniteDimensional ℝ E] {S : Finset (ℙ ℝ E)}
    (hS : IsEquiangular S) : S.card ≤ Nat.choose (Module.finrank ℝ E + 1) 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (Module.finrank ℝ E + 1)]
  exact card_le_gerzon_of_isEquiangular hS

/-- Unit vectors along the three axes of a regular hexagon in `ℝ²`. -/
noncomputable def hexagonVec (i : Fin 3) : EuclideanSpace ℝ (Fin 2) := match i with
  | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]
theorem hexagonVec_def : hexagonVec = fun i : Fin 3 ↦ match i with
    | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]
    | 2 => WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)] := by rfl
theorem hexagonVec_norm (i : Fin 3) : ‖hexagonVec i‖ = 1 := norm1_sq <| by
  rw [EuclideanSpace.real_norm_sq_eq]; fin_cases i <;> simp [hexagonVec, Fin.sum_univ_two] <;>
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
theorem hexagonVec_ne_zero (i : Fin 3) : hexagonVec i ≠ 0 := nz_norm1 (hexagonVec_norm i)
theorem hexagonVec_inner {i j : Fin 3} (hij : i ≠ j) :
    ⟪hexagonVec i, hexagonVec j⟫_ℝ = -(1 / 2) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  all_goals simp only [hexagonVec, star_trivial, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith
theorem hexagonVec_sum : hexagonVec 0 + hexagonVec 1 + hexagonVec 2 = 0 := by
  ext k; fin_cases k <;> simp [hexagonVec]; ring

/-- The three equiangular axes of a regular hexagon in `ℝ²` (`card = 3 = Nat.choose 3 2`). -/
noncomputable def hexagonLines : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :=
  let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))
  {mk ℝ (hexagonVec 0) (hexagonVec_ne_zero 0), mk ℝ (hexagonVec 1) (hexagonVec_ne_zero 1),
   mk ℝ (hexagonVec 2) (hexagonVec_ne_zero 2)}
@[simp] theorem mem_hexagonLines_iff (l : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    l ∈ hexagonLines ↔ l = mk ℝ (hexagonVec 0) (hexagonVec_ne_zero 0) ∨
      l = mk ℝ (hexagonVec 1) (hexagonVec_ne_zero 1) ∨
      l = mk ℝ (hexagonVec 2) (hexagonVec_ne_zero 2) := by
  dsimp [hexagonLines]; simp only [mem_insert, mem_singleton]
theorem hexagonLines_def :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))
    hexagonLines = {mk ℝ (hexagonVec 0) (hexagonVec_ne_zero 0),
      mk ℝ (hexagonVec 1) (hexagonVec_ne_zero 1),
      mk ℝ (hexagonVec 2) (hexagonVec_ne_zero 2)} := by rfl
theorem hexagonLines_card : hexagonLines.card = 3 := by
  classical
  have hne (i j : Fin 3) (hij : i ≠ j) : mk ℝ (hexagonVec i) (hexagonVec_ne_zero i) ≠
      mk ℝ (hexagonVec j) (hexagonVec_ne_zero j) := fun heq ↦ by
    have hcos := (lineCosine_eq_one_iff _ _).mpr heq
    rw [lineCosine_eq_abs_inner_of_unit (hexagonVec_norm i) (hexagonVec_norm j),
      hexagonVec_inner hij] at hcos; norm_num at hcos
  have hset : hexagonLines = {mk ℝ (hexagonVec 0) (hexagonVec_ne_zero 0),
      mk ℝ (hexagonVec 1) (hexagonVec_ne_zero 1),
      mk ℝ (hexagonVec 2) (hexagonVec_ne_zero 2)} := by
    ext l; simp only [mem_hexagonLines_iff, mem_insert, mem_singleton]
  rw [hset, card_eq_three]
  exact ⟨_, _, _, hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide), rfl⟩
theorem hexagonLines_isEquiangularWith : IsEquiangularWith hexagonLines (1 / 2) := by
  refine ⟨by norm_num, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  rw [mem_hexagonLines_iff] at hl₁ hl₂
  rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl <;> try exact absurd rfl hne
  all_goals rw [lineCosine_eq_abs_inner_of_unit (hexagonVec_norm _) (hexagonVec_norm _),
    hexagonVec_inner (by decide)]; norm_num
theorem hexagonLines_hits_gerzon :
    hexagonLines.card = Nat.choose (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) 2 := by
  rw [hexagonLines_card, finrank_euclideanSpace_fin]; decide

end Papers.arxiv_2012_03933
