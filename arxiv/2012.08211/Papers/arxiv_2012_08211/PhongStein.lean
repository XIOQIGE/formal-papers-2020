module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.Basic
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Phong-Stein Root-Cluster Functional and Reduction Bounds

Root-cluster quantities over `PadicAlgCl p` and both reduction steps for the discrete `p`-adic
Phong-Stein and Loxton-Vaughan bounds in `arXiv:2012.08211v1` (Sections 1 & 7), proved under
standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_08211
open Polynomial Finset
open scoped NNReal
/-- Scoped classical decidable equality on `PadicAlgCl p` for `Finset` root-cluster operations. -/
scoped instance instDecidableEqPadicAlgCl (p : ℕ) [Fact p.Prime] : DecidableEq (PadicAlgCl p) :=
    Classical.decEq _
variable {p : ℕ} [Fact p.Prime]
private abbrev derivAlg (P : ℚ_[p][X]) : (PadicAlgCl p)[X] := P.derivative.map (algebraMap ℚ_[p]
    (PadicAlgCl p))
private abbrev leadAlg (P : ℚ_[p][X]) : PadicAlgCl p := (P.derivative.leadingCoeff : PadicAlgCl p)
/-- Distinct roots in `PadicAlgCl p` of the derivative `P'` of `P : ℚ_[p][X]`. -/
def derivRootsFinset (P : ℚ_[p][X]) : Finset (PadicAlgCl p) := (P.derivative.map (algebraMap ℚ_[p]
    (PadicAlgCl p))).roots.toFinset
theorem derivRootsFinset_def (P : ℚ_[p][X]) : derivRootsFinset P = (P.derivative.map (algebraMap
    ℚ_[p] (PadicAlgCl p))).roots.toFinset := by rfl
/-- Multiplicity of `ξ : PadicAlgCl p` as a root of `P'`. -/
def derivRootMult (P : ℚ_[p][X]) (ξ : PadicAlgCl p) : ℕ := (P.derivative.map (algebraMap ℚ_[p]
    (PadicAlgCl p))).rootMultiplicity ξ
theorem derivRootMult_def (P : ℚ_[p][X]) (ξ : PadicAlgCl p) : derivRootMult P ξ =
    (P.derivative.map (algebraMap ℚ_[p] (PadicAlgCl p))).rootMultiplicity ξ := by rfl
/-- Total multiplicity `∑_{η ∈ C} e_η` of a subset `C` of derivative roots. -/
def clusterMult (P : ℚ_[p][X]) (C : Finset (PadicAlgCl p)) : ℕ := ∑ η ∈ C, derivRootMult P η
theorem clusterMult_def (P : ℚ_[p][X]) (C : Finset (PadicAlgCl p)) : clusterMult P C = ∑ η ∈ C,
    derivRootMult P η := by rfl
/-- Root-cluster scale `|a ∏_{η ∉ C} (ξ - η)^{e_η}|^{1 / (S(C) + 1)}` for `P'`. -/
def phongSteinClusterVal (P : ℚ_[p][X]) (ξ : PadicAlgCl p) (C : Finset (PadicAlgCl p)) : ℝ :=
    (‖(P.derivative.leadingCoeff : PadicAlgCl p) * ∏ η ∈ derivRootsFinset P \ C, (ξ - η) ^
    derivRootMult P η‖) ^ (((clusterMult P C + 1 : ℕ) : ℝ)⁻¹)
theorem phongSteinClusterVal_def (P : ℚ_[p][X]) (ξ : PadicAlgCl p) (C : Finset (PadicAlgCl p)) :
    phongSteinClusterVal P ξ C = (‖(P.derivative.leadingCoeff : PadicAlgCl p) * ∏ η ∈
    derivRootsFinset P \ C, (ξ - η) ^ derivRootMult P η‖) ^ (((clusterMult P C + 1 : ℕ) : ℝ)⁻¹) :=
    by rfl
/-- The Phong-Stein bound `max_ξ min_{C ∋ ξ} (phongSteinClusterVal P ξ C)⁻¹` (`0` if no roots). -/
def phongSteinBound (P : ℚ_[p][X]) : ℝ := if h : (derivRootsFinset P).Nonempty then
    (derivRootsFinset P).sup' h fun ξ ↦ if hC : ((derivRootsFinset P).powerset.filter (ξ ∈
    ·)).Nonempty then ((derivRootsFinset P).powerset.filter (ξ ∈ ·)).inf' hC fun C ↦
    (phongSteinClusterVal P ξ C)⁻¹ else 0 else 0
theorem phongSteinBound_def (P : ℚ_[p][X]) : phongSteinBound P = if h : (derivRootsFinset
    P).Nonempty then (derivRootsFinset P).sup' h fun ξ ↦ if hC : ((derivRootsFinset
    P).powerset.filter (ξ ∈ ·)).Nonempty then ((derivRootsFinset P).powerset.filter (ξ ∈ ·)).inf'
    hC fun C ↦ (phongSteinClusterVal P ξ C)⁻¹ else 0 else 0 := by rfl
private abbrev clusterProdNorm (P : ℚ_[p][X]) (ξ : PadicAlgCl p) (C : Finset (PadicAlgCl p)) : ℝ
    := ‖leadAlg P * ∏ η ∈ derivRootsFinset P \ C, (ξ - η) ^ derivRootMult P η‖
private lemma derivAlg_natDegree (P : ℚ_[p][X]) : (derivAlg P).natDegree = P.natDegree - 1 := by
  rw [derivAlg, natDegree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective,
    natDegree_derivative]
private lemma derivAlg_leadingCoeff (P : ℚ_[p][X]) : (derivAlg P).leadingCoeff = leadAlg P :=
    leadingCoeff_map_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective P.derivative
private lemma deriv_leadingCoeff_ne_zero {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) : leadAlg P ≠ 0
    := by
  rw [← derivAlg_leadingCoeff, leadingCoeff_ne_zero]; intro h0; have hnd := derivAlg_natDegree P;
    rw [h0, natDegree_zero] at hnd; omega
@[simp, grind =] theorem mem_derivRootsFinset_iff {P : ℚ_[p][X]} {ξ : PadicAlgCl p} : ξ ∈
    derivRootsFinset P ↔ P.derivative ≠ 0 ∧ aeval ξ P.derivative = 0 := by
  rw [derivRootsFinset_def, Multiset.mem_toFinset, mem_roots', Polynomial.map_ne_zero_iff
    (algebraMap ℚ_[p] (PadicAlgCl p)).injective, IsRoot.def, eval_map, ← aeval_def]
theorem nonempty_derivRootsFinset {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) : (derivRootsFinset
    P).Nonempty := by
  rw [derivRootsFinset_def, Multiset.toFinset_nonempty, ← Multiset.card_pos,
    IsAlgClosed.card_roots_eq_natDegree, derivAlg_natDegree]; omega
@[simp, grind =] theorem derivRootsFinset_eq_empty_of_natDegree_le_one {P : ℚ_[p][X]} (hdeg :
    P.natDegree ≤ 1) : derivRootsFinset P = ∅ := by
  rw [derivRootsFinset_def, Multiset.toFinset_eq_empty, ← Multiset.card_eq_zero,
    IsAlgClosed.card_roots_eq_natDegree, derivAlg_natDegree]; omega
@[simp, grind =] theorem derivRootMult_pos_iff {P : ℚ_[p][X]} {ξ : PadicAlgCl p} : 0 <
    derivRootMult P ξ ↔ ξ ∈ derivRootsFinset P := by
  rw [derivRootMult_def, derivRootsFinset_def, Multiset.mem_toFinset]
  by_cases h0 : derivAlg P = 0
  · simp [derivAlg] at h0; simp [h0]
  · rw [rootMultiplicity_pos h0, mem_roots h0]
@[simp, grind =] theorem derivRootMult_eq_zero_iff {P : ℚ_[p][X]} {ξ : PadicAlgCl p} :
    derivRootMult P ξ = 0 ↔ ξ ∉ derivRootsFinset P := by rw [← derivRootMult_pos_iff]; omega
@[simp, grind =] theorem sum_derivRootMult_eq (P : ℚ_[p][X]) : ∑ ξ ∈ derivRootsFinset P,
    derivRootMult P ξ = P.natDegree - 1 := by
  rw [derivRootsFinset_def]; simp_rw [show ∀ ξ, derivRootMult P ξ = (derivAlg P).roots.count ξ
      from fun _ ↦ by rw [derivRootMult_def, count_roots]]
  change ∑ ξ ∈ (derivAlg P).roots.toFinset, (derivAlg P).roots.count ξ = P.natDegree - 1; rw
    [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, derivAlg_natDegree]
@[simp, grind =] theorem clusterMult_empty (P : ℚ_[p][X]) : clusterMult P ∅ = 0 := by
  simp [clusterMult_def]
@[simp, grind =] theorem clusterMult_singleton (P : ℚ_[p][X]) (ξ : PadicAlgCl p) : clusterMult P
    {ξ} = derivRootMult P ξ := by simp [clusterMult_def]
@[simp, grind =] theorem clusterMult_derivRootsFinset (P : ℚ_[p][X]) : clusterMult P
    (derivRootsFinset P) = P.natDegree - 1 := by rw [clusterMult_def, sum_derivRootMult_eq]
theorem clusterMult_pos {P : ℚ_[p][X]} {C : Finset (PadicAlgCl p)} {ξ : PadicAlgCl p} (hξP : ξ ∈
    derivRootsFinset P) (hξC : ξ ∈ C) : 0 < clusterMult P C := lt_of_lt_of_le
    (derivRootMult_pos_iff.mpr hξP) (clusterMult_def P C ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _)
    hξC)
private lemma clusterProdNorm_pos {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) {ξ : PadicAlgCl p} {C :
    Finset (PadicAlgCl p)} (hξ : ξ ∈ C) : 0 < clusterProdNorm P ξ C := norm_pos_iff.mpr
    (mul_ne_zero (deriv_leadingCoeff_ne_zero hdeg) (prod_ne_zero_iff.mpr fun _ hη ↦ pow_ne_zero _
    (sub_ne_zero.mpr fun hx ↦ (mem_sdiff.mp hη).2 (hx ▸ hξ))))
theorem phongSteinClusterVal_nonneg (P : ℚ_[p][X]) (ξ : PadicAlgCl p) (C : Finset (PadicAlgCl p))
    : 0 ≤ phongSteinClusterVal P ξ C := Real.rpow_nonneg (norm_nonneg _) _
theorem phongSteinClusterVal_pos {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) {ξ : PadicAlgCl p} {C :
    Finset (PadicAlgCl p)} (hξ : ξ ∈ C) : 0 < phongSteinClusterVal P ξ C :=
    phongSteinClusterVal_def P ξ C ▸ Real.rpow_pos_of_pos (clusterProdNorm_pos hdeg hξ) _
private lemma clusters_nonempty {P : ℚ_[p][X]} {ξ : PadicAlgCl p} (hξ : ξ ∈ derivRootsFinset P) :
    ((derivRootsFinset P).powerset.filter (ξ ∈ ·)).Nonempty := ⟨{ξ}, mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hξ), mem_singleton_self ξ⟩⟩
@[simp, grind =] theorem phongSteinBound_of_natDegree_le_one {P : ℚ_[p][X]} (hdeg : P.natDegree ≤
    1) : phongSteinBound P = 0 := by
  rw [phongSteinBound_def, derivRootsFinset_eq_empty_of_natDegree_le_one hdeg]; simp
theorem phongSteinBound_nonneg (P : ℚ_[p][X]) : 0 ≤ phongSteinBound P := by
  rw [phongSteinBound_def]; split_ifs with h
  · obtain ⟨ξ, hξ⟩ := h; refine le_trans ?_ (le_sup' _ hξ); split_ifs with hC
    · rw [le_inf'_iff]; exact fun C _ ↦ inv_nonneg.mpr (phongSteinClusterVal_nonneg P ξ C)
    · exact le_rfl
  · exact le_rfl
theorem le_phongSteinBound_iff {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) {M : ℝ} : M ≤
    phongSteinBound P ↔ ∃ ξ ∈ derivRootsFinset P, ∀ C ⊆ derivRootsFinset P, ξ ∈ C → M ≤
    (phongSteinClusterVal P ξ C)⁻¹ := by
  rw [phongSteinBound_def, dite_eq_left_of_eq_true (eq_true (nonempty_derivRootsFinset hdeg)),
    le_sup'_iff]; refine exists_congr fun ξ ↦ and_congr_right fun hξ ↦ ?_; rw
    [dite_eq_left_of_eq_true (eq_true (clusters_nonempty hξ)), le_inf'_iff]; exact ⟨fun h C hCP
    hξC ↦ h C (mem_filter.mpr ⟨mem_powerset.mpr hCP, hξC⟩), fun h C hC ↦ h C (mem_powerset.mp
    (mem_filter.mp hC).1) (mem_filter.mp hC).2⟩
theorem phongSteinBound_le_iff {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) {M : ℝ} : phongSteinBound P
    ≤ M ↔ ∀ ξ ∈ derivRootsFinset P, ∃ C ⊆ derivRootsFinset P, ξ ∈ C ∧ (phongSteinClusterVal P ξ
    C)⁻¹ ≤ M := by
  rw [phongSteinBound_def, dite_eq_left_of_eq_true (eq_true (nonempty_derivRootsFinset hdeg)),
    sup'_le_iff]; refine forall₂_congr fun ξ hξ ↦ ?_; rw [dite_eq_left_of_eq_true (eq_true
    (clusters_nonempty hξ)), inf'_le_iff]; exact ⟨fun ⟨C, hC, hle⟩ ↦ ⟨C, mem_powerset.mp
    (mem_filter.mp hC).1, (mem_filter.mp hC).2, hle⟩, fun ⟨C, hCP, hξC, hle⟩ ↦ ⟨C, mem_filter.mpr
    ⟨mem_powerset.mpr hCP, hξC⟩, hle⟩⟩
theorem inv_le_phongSteinBound_of_exists_root {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) {M : ℝ} (h :
    ∃ ξ ∈ derivRootsFinset P, ∀ C ⊆ derivRootsFinset P, ξ ∈ C → phongSteinClusterVal P ξ C ≤ M) :
    M⁻¹ ≤ phongSteinBound P := let ⟨ξ, hξ, hC⟩ := h; (le_phongSteinBound_iff hdeg).mpr ⟨ξ, hξ, fun
    C hCP hξC ↦ inv_anti₀ (phongSteinClusterVal_pos hdeg hξC) (hC C hCP hξC)⟩
private lemma norm_natCast_padicAlgCl_le_one (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  rw [show (n : PadicAlgCl p) = (((n : ℤ) : ℚ_[p]) : PadicAlgCl p) by push_cast; rfl,
    PadicAlgCl.norm_extends]; exact Padic.norm_int_le_one n
private lemma norm_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p) {B : ℝ} (hB : 0
    ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using cons_induction with
  | empty => simpa using hB
  | cons a s _ ih =>
    rw [sum_cons]; exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le (hf a (mem_cons_self a
      s)) (ih fun i hi ↦ hf i (mem_cons_of_mem hi)))
private lemma norm_sum_lt_of_lt {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p) {B : ℝ} (hB : 0
    < B) (hf : ∀ i ∈ s, ‖f i‖ < B) : ‖∑ i ∈ s, f i‖ < B := by
  induction s using cons_induction with
  | empty => simpa using hB
  | cons a s _ ih =>
    rw [sum_cons]; exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt (hf a (mem_cons_self
      a s)) (ih fun i hi ↦ hf i (mem_cons_of_mem hi)))
private lemma norm_add_eq_left_of_lt {x y : PadicAlgCl p} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((PadicAlgCl.isNonarchimedean p x y).trans (max_le le_rfl h.le)) ?_;
    by_contra hlt; push Not at hlt; have hx := (congrArg norm (by ring : x = (x + y) +
    -y)).trans_le (PadicAlgCl.isNonarchimedean p (x + y) (-y)); rw [norm_neg] at hx; exact
    (hx.trans_lt (max_lt hlt h)).false
private lemma norm_ξ_sub_le_norm_z_sub {z₀ ξ η : PadicAlgCl p} (hmin : ‖z₀ - ξ‖ ≤ ‖z₀ - η‖) : ‖ξ -
    η‖ ≤ ‖z₀ - η‖ := by
  rw [show ξ - η = (z₀ - η) + -(z₀ - ξ) by ring]; exact (PadicAlgCl.isNonarchimedean p _ _).trans
    (max_le le_rfl (by rwa [norm_neg]))
private lemma coeff_mul_eq_sum_range {R : Type*} [Semiring R] (f g : R[X]) (n : ℕ) : (f * g).coeff
    n = ∑ k ∈ range (n + 1), f.coeff k * g.coeff (n - k) := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map, sum_map]; rfl
private lemma coeff_mul_eq_sum_range' {R : Type*} [Semiring R] (f g : R[X]) (n : ℕ) : (f *
    g).coeff n = ∑ j ∈ range (n + 1), f.coeff (n - j) * g.coeff j := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map', sum_map]; rfl
private lemma derivAlg_eq_C_mul_prod (P : ℚ_[p][X]) : derivAlg P = C (leadAlg P) * ∏ ξ ∈
    derivRootsFinset P, (X - C ξ) ^ derivRootMult P ξ := by
  classical
  refine (C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := derivAlg P) IsAlgClosed.card_roots_eq_natDegree).symm.trans ?_
  rw [derivAlg_leadingCoeff, prod_multiset_map_count]; congr 1
  exact prod_congr rfl fun _ _ ↦ by rw [count_roots]; rfl
private lemma taylor_derivAlg_eq (P : ℚ_[p][X]) (z₀ : PadicAlgCl p) : taylor z₀ (derivAlg P) = C
    (leadAlg P) * ∏ ξ ∈ derivRootsFinset P, (X + C (z₀ - ξ)) ^ derivRootMult P ξ := by
  have h := congrArg (taylorAlgHom z₀) (derivAlg_eq_C_mul_prod P); rw [map_mul, map_prod] at h;
    simp only [taylorAlgHom_apply] at h; rw [h, taylor_C]; congr 1; refine prod_congr rfl fun ξ _
    ↦ ?_; rw [← taylorAlgHom_apply, map_pow]; congr 1; rw [taylorAlgHom_apply, taylor_apply,
    sub_comp, X_comp, C_comp, sub_eq_add_neg, add_assoc, ← map_neg C, ← map_add C, ←
    sub_eq_add_neg]
private lemma derivAlg_hasseDeriv_eval (P : ℚ_[p][X]) (m : ℕ) (z : ℚ_[p]) : ((derivAlg
    P).hasseDeriv m).eval (z : PadicAlgCl p) = (((m + 1 : ℕ) : ℚ_[p]) * (P.hasseDeriv (m +
    1)).eval z : ℚ_[p]) := by
  have hc := LinearMap.congr_fun (hasseDeriv_comp (R := ℚ_[p]) m 1) P; rw [LinearMap.comp_apply,
    hasseDeriv_one', LinearMap.smul_apply, Nat.choose_succ_self_right] at hc; rw [derivAlg,
    hasseDeriv_map, hc, eval_map, eval₂_at_apply, eval_smul, nsmul_eq_mul]
private lemma norm_derivAlg_hasseDeriv_le_univarH_pow (P : ℚ_[p][X]) (m : ℕ) (z : ℚ_[p]) :
    ‖((derivAlg P).hasseDeriv m).eval (z : PadicAlgCl p)‖ ≤ (univarH P z) ^ (1 + m) := by
  rw [derivAlg_hasseDeriv_eval, PadicAlgCl.norm_extends, norm_mul]
  have hm1 : ‖((m + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (m + 1)
  have hpow : ‖(P.hasseDeriv (m + 1)).eval z‖ ≤ (univarH P z) ^ (m + 1) := by
    have hh := hasseDeriv_rpow_le_univarH P z (k := m + 1) (by omega); refine (?_ : ‖(P.hasseDeriv
      (m + 1)).eval z‖ = _).trans_le (pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hh (m
      + 1)); rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hm1).trans (by simpa [add_comm] using hpow)
private lemma natDegree_prod_shifted (S : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℕ) (z₀ :
    PadicAlgCl p) : (∏ η ∈ S, (X + C (z₀ - η)) ^ e η).natDegree = ∑ η ∈ S, e η :=
    (natDegree_prod_of_monic S _ fun η _ ↦ (monic_X_add_C (z₀ - η)).pow (e η)).trans (sum_congr
    rfl fun _ _ ↦ by rw [natDegree_pow, natDegree_X_add_C, mul_one])
private lemma norm_coeff_prod_inner_le (S : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℕ) (z₀ :
    PadicAlgCl p) {B : ℝ} (hB : 0 ≤ B) (hS : ∀ η ∈ S, ‖z₀ - η‖ ≤ B) : ∀ i, ‖(∏ η ∈ S, (X + C (z₀ -
    η)) ^ e η).coeff i‖ ≤ B ^ ((∑ η ∈ S, e η) - i) := by
  induction S using cons_induction with
  | empty => intro i; rcases i with _ | i <;> simp [coeff_one]
  | cons η S _ ih =>
    intro i; rw [prod_cons, sum_cons, coeff_mul_eq_sum_range]; refine norm_sum_le_of_le _ _
      (pow_nonneg hB _) fun k hk ↦ ?_; have hk_le : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases h1 : e η < k
    · rw [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, mul_zero, zero_mul,
        norm_zero]; exact pow_nonneg hB _
    · by_cases h2 : (∑ ζ ∈ S, e ζ) < i - k
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_prod_shifted S e z₀).trans_lt h2), mul_zero,
          norm_zero]; exact pow_nonneg hB _
      · rw [norm_mul, coeff_X_add_C_pow, norm_mul, norm_pow]; have hc1 : ‖z₀ - η‖ ^ (e η - k) *
          ‖((e η).choose k : PadicAlgCl p)‖ ≤ B ^ (e η - k) := (mul_le_of_le_one_right (by
          positivity) (norm_natCast_padicAlgCl_le_one _)).trans (pow_le_pow_left₀ (norm_nonneg _)
          (hS η (mem_cons_self η S)) _); exact (mul_le_mul hc1 (ih (fun ζ hζ ↦ hS ζ
          (mem_cons_of_mem hζ)) (i - k)) (norm_nonneg _) (pow_nonneg hB _)).trans_eq
          (by rw [← pow_add]; congr 1; omega)
private lemma norm_coeff_prod_outer_le (S : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℕ) (z₀ :
    PadicAlgCl p) {L : ℝ} (hL : 0 < L) (hS : ∀ η ∈ S, L ≤ ‖z₀ - η‖) : ∀ j, ‖(∏ η ∈ S, (X + C (z₀ -
    η)) ^ e η).coeff j‖ ≤ ‖∏ η ∈ S, (z₀ - η) ^ e η‖ * L⁻¹ ^ j := by
  induction S using cons_induction with
  | empty =>
    intro j; rw [prod_empty, prod_empty, norm_one, one_mul]; rcases j with _ | j; · simp
    rw [coeff_one, ite_eq_right_iff.mpr (by omega), norm_zero]; positivity
  | cons η S _ ih =>
    intro j; rw [prod_cons, prod_cons, norm_mul, coeff_mul_eq_sum_range]; refine norm_sum_le_of_le
      _ _ (by positivity) fun k hk ↦ ?_; have hk_le : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp
      hk)
    have hc1 : ‖((X + C (z₀ - η)) ^ e η).coeff k‖ ≤ ‖(z₀ - η) ^ e η‖ * L⁻¹ ^ k := by
      rw [coeff_X_add_C_pow]; by_cases hk' : k ≤ e η
      · rw [norm_mul, norm_pow, norm_pow, inv_pow]; refine (mul_le_of_le_one_right (by positivity)
          (norm_natCast_padicAlgCl_le_one _)).trans ?_; rw [le_mul_inv_iff₀ (pow_pos hL k)]; exact
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (hS η (mem_cons_self η S)) k) (by
          positivity)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hk'])
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk'), Nat.cast_zero, mul_zero, norm_zero];
          positivity
    rw [norm_mul]; exact (mul_le_mul hc1 (ih (fun ζ hζ ↦ hS ζ (mem_cons_of_mem hζ)) (j - k))
      (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_mul_mul_comm, ← pow_add,
      Nat.add_sub_of_le hk_le])
private lemma norm_hasseDeriv_eq_outer_prod (P : ℚ_[p][X]) (z : ℚ_[p]) {U : Finset (PadicAlgCl p)}
    (hU : U ⊆ derivRootsFinset P) {B L : ℝ} (hB : 0 ≤ B) (hBL : B < L) (hin : ∀ η ∈ U, ‖(z :
    PadicAlgCl p) - η‖ ≤ B) (hout : ∀ η ∈ derivRootsFinset P \ U, L ≤ ‖(z : PadicAlgCl p) - η‖) :
    ‖((derivAlg P).hasseDeriv (clusterMult P U)).eval (z : PadicAlgCl p)‖ = clusterProdNorm P (z :
    PadicAlgCl p) U := by
  let z₀ : PadicAlgCl p := (z : PadicAlgCl p); let R₀ := derivRootsFinset P; let Q₁ : (PadicAlgCl
    p)[X] := ∏ η ∈ U, (X + C (z₀ - η)) ^ derivRootMult P η; let Q₂ : (PadicAlgCl p)[X] := ∏ η ∈ R₀
    \ U, (X + C (z₀ - η)) ^ derivRootMult P η; let F₀ : PadicAlgCl p := ∏ η ∈ R₀ \ U, (z₀ - η) ^
    derivRootMult P η; have hL : 0 < L := lt_of_le_of_lt hB hBL; have hF₀_pos : 0 < ‖F₀‖ :=
    norm_pos_iff.mpr (prod_ne_zero_iff.mpr fun η hη ↦ pow_ne_zero _ (norm_pos_iff.mp
    (lt_of_lt_of_le hL (hout η hη))))
  have hQ₁_top : Q₁.coeff (clusterMult P U) = 1 := by
    have hm : Q₁.Monic := monic_prod_of_monic U _ fun η _ ↦ (monic_X_add_C (z₀ - η)).pow _; rwa
      [Monic, leadingCoeff, natDegree_prod_shifted, ← clusterMult_def] at hm
  have hQ₂_zero : Q₂.coeff 0 = F₀ := (coeff_zero_eq_eval_zero Q₂).trans ((eval_prod _ _ _).trans
      (prod_congr rfl fun _ _ ↦ by simp))
  rw [← taylor_coeff, taylor_derivAlg_eq P z₀, ← prod_sdiff hU, mul_comm Q₂ Q₁, coeff_C_mul,
    clusterProdNorm, norm_mul, norm_mul]; congr 1; rw [coeff_mul_eq_sum_range', sum_range_succ',
    Nat.sub_zero, hQ₁_top, hQ₂_zero, one_mul, add_comm]; refine norm_add_eq_left_of_lt ?_; have
    hrat0 : 0 ≤ B * L⁻¹ := mul_nonneg hB (inv_nonneg.mpr hL.le)
  have hrat1 : B * L⁻¹ < 1 := by rw [← div_eq_mul_inv]; exact (div_lt_one hL).mpr hBL
  refine lt_of_le_of_lt (norm_sum_le_of_le _ _ (mul_nonneg hrat0 hF₀_pos.le) fun j hj ↦ ?_)
    (mul_lt_of_lt_one_left hF₀_pos hrat1); have hj_lt : j < clusterMult P U := mem_range.mp hj; rw
    [norm_mul]; have hprod_le := mul_le_mul (norm_coeff_prod_inner_le U (derivRootMult P) z₀ hB
    hin (clusterMult P U - (j + 1))) (norm_coeff_prod_outer_le (R₀ \ U) (derivRootMult P) z₀ hL
    hout (j + 1)) (norm_nonneg _) (by positivity); rw [← clusterMult_def, show clusterMult P U -
    (clusterMult P U - (j + 1)) = j + 1 by omega] at hprod_le
  have heq : B ^ (j + 1) * (‖∏ η ∈ R₀ \ U, (z₀ - η) ^ derivRootMult P η‖ * L⁻¹ ^ (j + 1)) = (B *
      L⁻¹) ^ (j + 1) * ‖F₀‖ := by dsimp [F₀]; rw [mul_pow]; ring
  exact (hprod_le.trans_eq heq).trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hrat0 hrat1.le
    (Nat.succ_ne_zero j)) hF₀_pos.le)
private lemma clusterProdNorm_empty (P : ℚ_[p][X]) (z : ℚ_[p]) : clusterProdNorm P (z : PadicAlgCl
    p) ∅ = ‖P.derivative.eval z‖ := by
  have h1 : ((P.derivative.eval z : ℚ_[p]) : PadicAlgCl p) = (derivAlg P).eval (z : PadicAlgCl p)
      := by symm; rw [derivAlg, eval_map, eval₂_at_apply]
  rw [← PadicAlgCl.norm_extends p (P.derivative.eval z), h1, derivAlg_eq_C_mul_prod P, eval_mul,
    eval_C, eval_prod, clusterProdNorm, sdiff_empty]
  congr 2; exact prod_congr rfl fun _ _ ↦ by simp
private lemma clusterProdNorm_bounds {P : ℚ_[p][X]} {z₀ ξ : PadicAlgCl p} (hmin : ∀ η ∈
    derivRootsFinset P, ‖z₀ - ξ‖ ≤ ‖z₀ - η‖) {U C : Finset (PadicAlgCl p)} (hU : U ⊆
    derivRootsFinset P) (hC : C ⊆ derivRootsFinset P) {R : ℝ} (hR : 0 < R) (hin : ∀ η ∈ U, ‖z₀ -
    η‖ ≤ R) (hout : ∀ η ∈ derivRootsFinset P \ U, R ≤ ‖z₀ - η‖) : (clusterMult P U ≤ clusterMult P
    C → R ^ (clusterMult P C - clusterMult P U) * clusterProdNorm P ξ C ≤ clusterProdNorm P z₀ U)
    ∧ (clusterMult P C ≤ clusterMult P U → clusterProdNorm P ξ C ≤ R ^ (clusterMult P U -
    clusterMult P C) * clusterProdNorm P z₀ U) := by
  let R₀ := derivRootsFinset P; let e := derivRootMult P
  have hident : ∀ S : Finset (PadicAlgCl p), S ⊆ R₀ → ∀ x : PadicAlgCl p, R ^ clusterMult P S *
      clusterProdNorm P x S = ‖leadAlg P‖ * ∏ η ∈ R₀, (if η ∈ S then R else ‖x - η‖) ^ e η := fun
      S hS x ↦ by
    have h1 : (∏ η ∈ R₀ \ S, ‖(x - η) ^ e η‖) = ∏ η ∈ R₀ \ S, (if η ∈ S then R else ‖x - η‖) ^ e η
      := prod_congr rfl fun η hη ↦
      (by rw [ite_eq_right_iff.mpr fun h ↦ ((mem_sdiff.mp hη).2 h).elim, norm_pow])
    have h2 : R ^ clusterMult P S = ∏ η ∈ S, (if η ∈ S then R else ‖x - η‖) ^ e η := by
      rw [clusterMult_def, ← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun η hη ↦ by rw [ite_eq_left_iff.mpr fun h ↦ (h hη).elim]
    dsimp only [R₀, e] at h1 h2 hS ⊢; rw [clusterProdNorm, norm_mul, norm_prod, h1, h2, ←
      prod_sdiff hS]; ring
  have hmain : R ^ clusterMult P C * clusterProdNorm P ξ C ≤ R ^ clusterMult P U * clusterProdNorm
      P z₀ U := by
    rw [hident C hC ξ, hident U hU z₀]; refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦
        by split_ifs <;> positivity) fun η hη ↦ pow_le_pow_left₀ (by split_ifs <;> positivity) ?_
        _) (norm_nonneg _)
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact hout η (mem_sdiff.mpr ⟨hη, h2⟩)
    · exact (norm_ξ_sub_le_norm_z_sub (hmin η hη)).trans (hin η h3)
    · exact norm_ξ_sub_le_norm_z_sub (hmin η hη)
  refine ⟨fun hUC ↦ le_of_mul_le_mul_left ?_ (pow_pos hR (clusterMult P U)), fun hCU ↦
      le_of_mul_le_mul_left ?_ (pow_pos hR (clusterMult P C))⟩
  · rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le hUC]
  · rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le hCU]
private lemma pow_clusterMult_mul_le_norm_deriv (P : ℚ_[p][X]) (z : ℚ_[p]) {ξ : PadicAlgCl p}
    (hpos : 0 < ‖(z : PadicAlgCl p) - ξ‖) (hmin : ∀ η ∈ derivRootsFinset P, ‖(z : PadicAlgCl p) -
    ξ‖ ≤ ‖(z : PadicAlgCl p) - η‖) {C : Finset (PadicAlgCl p)} (hCP : C ⊆ derivRootsFinset P) :
    ‖(z : PadicAlgCl p) - ξ‖ ^ clusterMult P C * clusterProdNorm P ξ C ≤ ‖P.derivative.eval z‖ :=
    by
  classical
  have hb := (clusterProdNorm_bounds hmin (empty_subset _) hCP hpos (fun _ h ↦ (notMem_empty _
    h).elim) (fun η hη ↦ hmin η (mem_sdiff.mp hη).1)).1 (by simp); rwa [clusterMult_empty,
    Nat.sub_zero, clusterProdNorm_empty] at hb
private lemma two_sided_cluster_ineq {Q A H : ℝ} {ρ₁ ρ₂ S : ℕ} (hQ : 0 < Q) (hA : 0 ≤ A) (hH : 0 ≤
    H) (h1S : ρ₁ ≤ S) (hS2 : S ≤ ρ₂) (hb1 : A ^ (S - ρ₁) * Q ≤ H ^ (1 + ρ₁)) (hb2 : Q ≤ A ^ (ρ₂ -
    S) * H ^ (1 + ρ₂)) : Q ^ (((S + 1 : ℕ) : ℝ)⁻¹) ≤ H := by
  suffices hpow : Q ≤ H ^ (S + 1) from (Real.rpow_le_rpow hQ.le hpow (inv_nonneg.mpr
      (Nat.cast_nonneg _))).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by
        omega)), Real.rpow_one])
  by_cases hcase : 1 ≤ A ^ (S + 1) * Q
  · refine (pow_le_pow_iff_left₀ hQ.le (pow_nonneg hH _) (show 1 + ρ₁ ≠ 0 by omega)).mp ?_; have
      h1 : Q ^ (1 + ρ₁) ≤ (A ^ (S - ρ₁) * Q) ^ (S + 1) := ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (one_le_pow₀ hcase) (by positivity))).trans_eq (by rw [mul_pow,
      mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, show S - ρ₁ + (1 + ρ₁) = S + 1 by
      omega, mul_comm (S + 1) (S - ρ₁)]); exact h1.trans ((pow_le_pow_left₀ (by positivity) hb1 (S
      + 1)).trans_eq (by rw [← pow_mul, ← pow_mul, mul_comm]))
  · push Not at hcase; refine (pow_le_pow_iff_left₀ hQ.le (pow_nonneg hH _) (show 1 + ρ₂ ≠ 0 by
      omega)).mp ?_; have h1 : Q ^ (1 + ρ₂) ≤ (A ^ (S + 1) * Q) ^ (ρ₂ - S) * (H ^ (S + 1)) ^ (1 +
      ρ₂) := ((by rw [← pow_add, show S + 1 + (ρ₂ - S) = 1 + ρ₂ by omega] : Q ^ (1 + ρ₂) = Q ^ (S
      + 1) * Q ^ (ρ₂ - S)).trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ.le hb2 (S +
      1)) (by positivity))).trans_eq (by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ←
      pow_mul, mul_comm (ρ₂ - S) (S + 1), mul_comm (1 + ρ₂) (S + 1)]; ring); exact h1.trans
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hcase.le) (by
      positivity)).trans_eq (one_mul _))
/-- First reduction step for the discrete Phong-Stein bound (`2 ≤ P.natDegree`). -/
theorem phongStein_first_step (P : ℚ_[p][X]) (hdeg : 2 ≤ P.natDegree) (z : ℚ_[p]) : ∃ ξ ∈
    derivRootsFinset P, ∀ C ⊆ derivRootsFinset P, ξ ∈ C → phongSteinClusterVal P ξ C ≤ univarH P z
    := by
  classical
  let z₀ : PadicAlgCl p := (z : PadicAlgCl p); let R₀ := derivRootsFinset P; let D : Finset ℝ :=
    R₀.image fun η ↦ ‖z₀ - η‖; let t : ℕ := D.card; have ht : 0 < t := card_pos.mpr
    ((nonempty_derivRootsFinset hdeg).image _); let A : Fin t ↪o ℝ := D.orderEmbOfFin rfl; have
    hA_nonneg : ∀ k : Fin t, 0 ≤ A k := fun k ↦ let ⟨_, _, hη⟩ := mem_image.mp (orderEmbOfFin_mem
    D rfl k); hη ▸ norm_nonneg _; have hη_idx : ∀ η ∈ R₀, ∃ j : Fin t, ‖z₀ - η‖ = A j := fun η hη
    ↦ let ⟨j, hj⟩ := (range_orderEmbOfFin D rfl).symm ▸ mem_coe.mpr (mem_image_of_mem _ hη); ⟨j,
    hj.symm⟩; obtain ⟨ξ, hξR₀, hξ_eq⟩ := mem_image.mp (orderEmbOfFin_mem D rfl ⟨0, ht⟩); have hmin
    : ∀ η ∈ R₀, ‖z₀ - ξ‖ ≤ ‖z₀ - η‖ := fun η hη ↦ let ⟨j, hj⟩ := hη_idx η hη; hξ_eq.symm ▸ hj.symm
    ▸ A.le_iff_le.mpr (Fin.le_def.mpr (Nat.zero_le _)); refine ⟨ξ, hξR₀, fun C hCP hξC ↦ ?_⟩; let
    U_lt : Fin t → Finset (PadicAlgCl p) := fun k ↦ R₀.filter fun η ↦ ‖z₀ - η‖ < A k; let U_le :
    Fin t → Finset (PadicAlgCl p) := fun k ↦ R₀.filter fun η ↦ ‖z₀ - η‖ ≤ A k
  have hU_top : U_le ⟨t - 1, by omega⟩ = R₀ := by
    ext η; simp only [U_le, mem_filter, and_iff_left_iff_imp]; intro hη; obtain ⟨j, hj⟩ := hη_idx
      η hη; rw [hj, A.le_iff_le, Fin.le_def]; dsimp only; have := j.2; omega
  let S_ok : Finset (Fin t) := univ.filter fun k ↦ clusterMult P C ≤ clusterMult P (U_le k)
  have hS_ne : S_ok.Nonempty := ⟨⟨t - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
    rw [hU_top, clusterMult_def, clusterMult_def]; exact sum_le_sum_of_subset hCP⟩⟩
  let k : Fin t := S_ok.min' hS_ne; have hk0_empty : k.1 = 0 → U_lt k = ∅ := fun hm0 ↦
    filter_eq_empty_iff.mpr fun η hη ↦ (Fin.ext hm0 : k = ⟨0, ht⟩) ▸ hξ_eq ▸ not_lt.mpr (hmin η
    hη); have hk_le : clusterMult P C ≤ clusterMult P (U_le k) := (mem_filter.mp (min'_mem S_ok
    hS_ne)).2
  have hk_lt : clusterMult P (U_lt k) < clusterMult P C := by
    by_cases hm0 : k.1 = 0
    · rw [hk0_empty hm0, clusterMult_empty]; exact clusterMult_pos hξR₀ hξC
    · let k' : Fin t := ⟨k.1 - 1, by omega⟩
      have hU_eq' : U_lt k = U_le k' := by
        ext η; simp only [U_lt, U_le, mem_filter]; refine and_congr_right fun hη ↦ ?_; obtain ⟨j,
          hj⟩ := hη_idx η hη; rw [hj, A.lt_iff_lt, A.le_iff_le, Fin.lt_def, Fin.le_def]; dsimp
          [k']; omega
      have hnot : k' ∉ S_ok := fun hk' ↦ not_lt_of_ge (Fin.le_def.mp (min'_le S_ok k' hk')) (by
        dsimp [k']; omega); rw [hU_eq']; exact not_le.mp fun hle ↦ hnot (mem_filter.mpr ⟨mem_univ
        _, hle⟩)
  have hU_le_sub : U_le k ⊆ R₀ := filter_subset _ _; have hin_le : ∀ η ∈ U_le k, ‖z₀ - η‖ ≤ A k :=
    fun _ hη ↦ (mem_filter.mp hη).2
  have hU_le_bd : clusterProdNorm P z₀ (U_le k) ≤ (univarH P z) ^ (1 + clusterMult P (U_le k)) :=
      by
    by_cases hm1 : k.1 + 1 < t
    · let k₁ : Fin t := ⟨k.1 + 1, hm1⟩; have hkk₁ : A k < A k₁ := A.lt_iff_lt.mpr (Fin.lt_def.mpr
        (by dsimp [k₁]; omega))
      have hout₁ : ∀ η ∈ R₀ \ U_le k, A k₁ ≤ ‖z₀ - η‖ := fun η hη ↦ by
        rcases mem_sdiff.mp hη with ⟨hηR, hnot⟩
        have h1 : A k < ‖z₀ - η‖ := not_le.mp fun hc ↦ hnot (mem_filter.mpr ⟨hηR, hc⟩); obtain ⟨j,
          hj⟩ := hη_idx η hηR; rw [hj] at h1 ⊢; have hjgt : k.1 < j.1 := Fin.lt_def.mp
          (A.lt_iff_lt.mp h1); exact A.le_iff_le.mpr (Fin.le_def.mpr (by dsimp [k₁]; omega))
      rw [← norm_hasseDeriv_eq_outer_prod P z hU_le_sub (hA_nonneg k) hkk₁ hin_le hout₁]; exact
        norm_derivAlg_hasseDeriv_le_univarH_pow P _ z
    · have hk_top : k = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; have := k.2; omega); rw
        [clusterProdNorm, hk_top, hU_top, sdiff_self, bot_eq_empty, prod_empty, mul_one,
        clusterMult_derivRootsFinset, ← derivAlg_natDegree, ← derivAlg_leadingCoeff, ←
        coeff_taylor_natDegree z₀ (derivAlg P), taylor_coeff, derivAlg_natDegree, ←
        clusterMult_derivRootsFinset]; exact norm_derivAlg_hasseDeriv_le_univarH_pow P _ z
  by_cases hAk0 : A k = 0
  · have hξz : ξ = z₀ := (sub_eq_zero.mp (norm_le_zero_iff.mp (hξ_eq.trans_le (hAk0 ▸
      A.le_iff_le.mpr (Fin.le_def.mpr (Nat.zero_le _)))))).symm; have hU_sub_C : U_le k ⊆ C := fun
      η hη ↦ (sub_eq_zero.mp (norm_le_zero_iff.mp (hAk0 ▸ (mem_filter.mp hη).2))).symm ▸ hξz ▸ hξC
    have hCU_eq : C = U_le k := by
      refine Subset.antisymm (fun η hη ↦ ?_) hU_sub_C; by_contra hnot; have hsd := sum_sdiff
        hU_sub_C (f := derivRootMult P); have hkl : ∑ x ∈ C, derivRootMult P x ≤ ∑ x ∈ U_le k,
        derivRootMult P x := (by rwa [← clusterMult_def, ← clusterMult_def])
      have he0 : derivRootMult P η = 0 := by
        have hle := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_sdiff.mpr ⟨hη, hnot⟩) (f :=
          derivRootMult P); omega
      exact (derivRootMult_eq_zero_iff.mp he0) (hCP hη)
    refine two_sided_cluster_ineq (clusterProdNorm_pos hdeg hξC) (hA_nonneg k) (univarH_nonneg P
        z) hk_lt.le hk_le ?_ ?_
    · rw [hAk0, zero_pow (by omega), zero_mul]; exact pow_nonneg (univarH_nonneg P z) _
    · rw [hCU_eq, Nat.sub_self, pow_zero, one_mul, hξz]; exact hU_le_bd
  · have hAk_pos : 0 < A k := lt_of_le_of_ne (hA_nonneg k) (Ne.symm hAk0); have hU_sub : U_lt k ⊆
      R₀ := filter_subset _ _; have hout' : ∀ η ∈ R₀ \ U_lt k, A k ≤ ‖z₀ - η‖ := fun _ hη ↦
      not_lt.mp fun hc ↦ (mem_sdiff.mp hη).2 (mem_filter.mpr ⟨(mem_sdiff.mp hη).1, hc⟩)
    have hb1 : (A k) ^ (clusterMult P C - clusterMult P (U_lt k)) * clusterProdNorm P ξ C ≤
        (univarH P z) ^ (1 + clusterMult P (U_lt k)) := by
      refine ((clusterProdNorm_bounds hmin hU_sub hCP hAk_pos (fun _ hη ↦ (mem_filter.mp hη).2.le)
        hout').1 hk_lt.le).trans ?_
      by_cases hm0 : k.1 = 0
      · rw [hk0_empty hm0, clusterMult_empty, Nat.add_zero, pow_one, clusterProdNorm_empty]; simpa
          [hasseDeriv_one'] using hasseDeriv_rpow_le_univarH P z le_rfl
      · let k' : Fin t := ⟨k.1 - 1, by omega⟩; have hkk' : A k' < A k := A.lt_iff_lt.mpr
          (Fin.lt_def.mpr (by dsimp [k']; omega))
        have hin' : ∀ η ∈ U_lt k, ‖z₀ - η‖ ≤ A k' := fun η hη ↦ by
          rcases mem_filter.mp hη with ⟨hηR, hlt⟩; obtain ⟨j, hj⟩ := hη_idx η hηR
          rw [hj] at hlt ⊢; have hjlt : j.1 < k.1 := Fin.lt_def.mp (A.lt_iff_lt.mp hlt); exact
            A.le_iff_le.mpr (Fin.le_def.mpr (by dsimp [k']; omega))
        rw [← norm_hasseDeriv_eq_outer_prod P z hU_sub (hA_nonneg k') hkk' hin' hout']; exact
          norm_derivAlg_hasseDeriv_le_univarH_pow P _ z
    have hout_le : ∀ η ∈ R₀ \ U_le k, A k ≤ ‖z₀ - η‖ := fun _ hη ↦ (not_le.mp fun hc ↦
      (mem_sdiff.mp hη).2 (mem_filter.mpr ⟨(mem_sdiff.mp hη).1, hc⟩)).le; have hb2 :=
      ((clusterProdNorm_bounds hmin hU_le_sub hCP hAk_pos hin_le hout_le).2 hk_le).trans
      (mul_le_mul_of_nonneg_left hU_le_bd (pow_nonneg (hA_nonneg k) _)); exact
      two_sided_cluster_ineq (clusterProdNorm_pos hdeg hξC) (hA_nonneg k) (univarH_nonneg P z)
      hk_lt.le hk_le hb1 hb2
theorem univarH_pos {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) (z : ℚ_[p]) : 0 < univarH P z :=
  let ⟨ξ, hξ, hC⟩ := phongStein_first_step P hdeg z
  (phongSteinClusterVal_pos hdeg (mem_singleton_self ξ)).trans_le
    (hC {ξ} (singleton_subset_iff.mpr hξ) (mem_singleton_self ξ))
theorem univarHInf_pos {P : ℚ_[p][X]} (hdeg : 2 ≤ P.natDegree) : 0 < univarHInf P :=
  let ⟨z, _, hz⟩ := exists_mem_padicIntSet_univarH_eq_univarHInf P; hz ▸ univarH_pos hdeg z
/-- First-step consequence: `(univarHInf P)⁻¹ ≤ phongSteinBound P` when `2 ≤ P.natDegree`. -/
theorem inv_univarHInf_le_phongSteinBound (P : ℚ_[p][X]) (hdeg : 2 ≤ P.natDegree) : (univarHInf
    P)⁻¹ ≤ phongSteinBound P := let ⟨z, _, hz⟩ := exists_mem_padicIntSet_univarH_eq_univarHInf P;
    hz ▸ inv_le_phongSteinBound_of_exists_root hdeg (phongStein_first_step P hdeg z)
private lemma norm_natCast_eq_one_of_lt {k : ℕ} (hk0 : 0 < k) (hkp : k < p) : ‖(k : ℚ_[p])‖ = 1 :=
    by
  have hnot_lt : ¬ ‖(k : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]; rintro ⟨u, hu⟩; have h0 := congrArg PadicInt.toZMod hu; rw
      [map_natCast, map_mul, map_natCast, CharP.cast_eq_zero (ZMod p) p, zero_mul,
      ZMod.natCast_eq_zero_iff] at h0; exact Nat.not_dvd_of_pos_of_lt hk0 hkp h0
  simpa [PadicInt.norm_def] using le_antisymm (PadicInt.norm_le_one (k : ℤ_[p])) (not_lt.mp
    hnot_lt)
private lemma prod_shifted_coeff_one (S : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℕ) (z₀ :
    PadicAlgCl p) (hne : ∀ η ∈ S, z₀ - η ≠ 0) : (∏ η ∈ S, (X + C (z₀ - η)) ^ e η).coeff 1 = (∏ η ∈
    S, (X + C (z₀ - η)) ^ e η).coeff 0 * ∑ η ∈ S, (e η : PadicAlgCl p) * (z₀ - η)⁻¹ := by
  induction S using cons_induction with
  | empty => simp [coeff_one]
  | cons η S _ ih =>
    have hc : z₀ - η ≠ 0 := hne η (mem_cons_self η S); have hf0 : ((X + C (z₀ - η)) ^ e η).coeff 0
      = (z₀ - η) ^ e η :=
      (by rw [coeff_X_add_C_pow, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one])
    have hf1 : ((X + C (z₀ - η)) ^ e η).coeff 1 = (z₀ - η) ^ e η * ((e η : PadicAlgCl p) * (z₀ -
        η)⁻¹) := by
      rcases eq_zero_or_pos (e η) with h0 | hpos
      · simp [h0, coeff_one]
      · rw [coeff_X_add_C_pow, Nat.choose_one_right, show (z₀ - η) ^ e η = (z₀ - η) ^ (e η - 1) *
          (z₀ - η) by rw [← pow_succ, Nat.sub_add_cancel hpos]]; field_simp [hc]
    rw [prod_cons, sum_cons, mul_coeff_zero, coeff_mul_eq_sum_range _ _ 1, sum_range_succ,
      sum_range_one, hf0, hf1, ih fun ζ hζ ↦ hne ζ (mem_cons_of_mem hζ)]; ring
private lemma coeff_one_eq_coeff_zero_mul_sum_inv {P : ℚ_[p][X]} (z₀ : PadicAlgCl p) (hne : ∀ η ∈
    derivRootsFinset P, z₀ - η ≠ 0) : (taylor z₀ (derivAlg P)).coeff 1 = (taylor z₀ (derivAlg
    P)).coeff 0 * ∑ η ∈ derivRootsFinset P, (derivRootMult P η : PadicAlgCl p) * (z₀ - η)⁻¹ := by
  rw [taylor_derivAlg_eq P z₀, coeff_C_mul, coeff_C_mul, prod_shifted_coeff_one _ _ z₀ hne,
    mul_assoc]
/-- Second reduction step for the discrete Phong-Stein bound (`P.natDegree < p`). -/
theorem phongStein_second_step (P : ℚ_[p][X]) (hdeg : 2 ≤ P.natDegree) (hp : P.natDegree < p) (z₀
    : ℚ_[p]) (s : ℤ) (h1 : ‖P.derivative.eval z₀‖ = (p : ℝ) ^ s) (h2 : ‖(P.hasseDeriv 2).eval z₀‖
    = (p : ℝ) ^ (2 * s - 1)) (hk : ∀ k, 1 ≤ k → k ≤ P.natDegree → ‖(P.hasseDeriv k).eval z₀‖ ≤ (p
    : ℝ) ^ (k * s - (k - 1 : ℤ))) : ∃ ξ ∈ derivRootsFinset P, ∀ C ⊆ derivRootsFinset P, ξ ∈ C →
    phongSteinClusterVal P ξ C ≤ (p : ℝ) ^ ((s : ℝ) - 1 / 2) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_gt1; let z_alg : PadicAlgCl p := (z₀ :
    PadicAlgCl p); let R₀ := derivRootsFinset P; let g : (PadicAlgCl p)[X] := taylor z_alg
    (derivAlg P); have hg_coeff : ∀ i : ℕ, ‖g.coeff i‖ = ‖((i + 1 : ℕ) : ℚ_[p])‖ * ‖(P.hasseDeriv
    (i + 1)).eval z₀‖ := fun i ↦
    (by rw [taylor_coeff, derivAlg_hasseDeriv_eval, PadicAlgCl.norm_extends, norm_mul]); have hg0
    : ‖g.coeff 0‖ = (p : ℝ) ^ s :=
    (by rw [hg_coeff 0, Nat.zero_add, Nat.cast_one, norm_one, one_mul, hasseDeriv_one', h1]); have
    hg1 : ‖g.coeff 1‖ = (p : ℝ) ^ (2 * s - 1) :=
    (by rw [hg_coeff 1, norm_natCast_eq_one_of_lt (by omega) (by omega), one_mul, h2])
  have hgi : ∀ i : ℕ, 1 ≤ i → ‖g.coeff i‖ ≤ (p : ℝ) ^ (((i + 1 : ℕ) : ℤ) * s - (i : ℤ)) := fun i
      hi ↦ by
    rw [hg_coeff i]; have hnat : ‖((i + 1 : ℕ) : ℚ_[p])‖ ≤ 1 :=
      (by simpa using Padic.norm_int_le_one (p := p) (i + 1))
    by_cases hle : i + 1 ≤ P.natDegree
    · exact (mul_le_of_le_one_left (norm_nonneg _) hnat).trans
        (by simpa using hk (i + 1) (Nat.le_add_left 1 i) hle)
    · rw [hasseDeriv_eq_zero_of_lt_natDegree P (i + 1) (Nat.lt_of_not_ge hle), eval_zero,
        norm_zero, mul_zero]; exact (zpow_pos hp_pos _).le
  have hroot_lb : ∀ η ∈ R₀, (p : ℝ) ^ (-s + 1) ≤ ‖z_alg - η‖ := fun η hη ↦ by
    by_contra hlt; push Not at hlt; let w : PadicAlgCl p := η - z_alg
    have hw_eval : g.eval w = 0 := by
      rw [show g = (derivAlg P).comp (X + C z_alg) from rfl, eval_comp, eval_add, eval_X, eval_C,
        sub_add_cancel, derivAlg, eval_map, ← aeval_def, (mem_derivRootsFinset_iff.mp hη).2]
    rw [eval_eq_sum_range, sum_range_succ', pow_zero, mul_one] at hw_eval; have hneg : -g.coeff 0
      = ∑ j ∈ range g.natDegree, g.coeff (j + 1) * w ^ (j + 1) := (by linear_combination -hw_eval)
    have hsum_lt : ‖∑ j ∈ range g.natDegree, g.coeff (j + 1) * w ^ (j + 1)‖ < (p : ℝ) ^ s :=
        norm_sum_lt_of_lt _ _ (zpow_pos hp_pos s) fun j _ ↦ by
      let m : ℕ := j + 1; rw [norm_mul, norm_pow]; by_cases hc0 : g.coeff m = 0
      · rw [hc0, norm_zero, zero_mul]; exact zpow_pos hp_pos s
      · refine ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (norm_sub_rev η z_alg ▸ hlt)
            (norm_nonneg w) (by omega)) (norm_pos_iff.mpr hc0)).trans_le
            (mul_le_mul_of_nonneg_right (hgi m (by omega)) (by positivity))).trans_eq ?_
        rw [← zpow_natCast ((p : ℝ) ^ (-s + 1)) m, ← zpow_mul, ← zpow_add₀ hp_pos.ne']
        congr 1; push_cast; ring
    exact lt_irrefl ((p : ℝ) ^ s) ((norm_neg (g.coeff 0) ▸ hg0).symm.trans_lt (hneg ▸ hsum_lt))
  obtain ⟨ξ, hξR₀, hmin⟩ :=
    R₀.exists_min_image (fun η ↦ ‖z_alg - η‖) (nonempty_derivRootsFinset hdeg)
  let A₁ : ℝ := ‖z_alg - ξ‖
  have hA₁_lb : (p : ℝ) ^ (-s + 1) ≤ A₁ := hroot_lb ξ hξR₀
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le (zpow_pos hp_pos _) hA₁_lb
  have hne : ∀ η ∈ R₀, z_alg - η ≠ 0 := by
    intro η hη h0
    exact not_le_of_gt (zpow_pos hp_pos (-s + 1)) (by simpa [h0] using hroot_lb η hη)
  have hA₁_ub : A₁ ≤ (p : ℝ) ^ (-s + 1) := by
    have hvieta := coeff_one_eq_coeff_zero_mul_sum_inv (P := P) z_alg hne
    have hsum_inv : ‖∑ η ∈ R₀, (derivRootMult P η : PadicAlgCl p) * (z_alg - η)⁻¹‖ ≤ A₁⁻¹ :=
      norm_sum_le_of_le _ _ (inv_nonneg.mpr hA₁_pos.le) fun η hη ↦ by
        rw [norm_mul, norm_inv]
        exact (mul_le_of_le_one_left (by positivity)
          (norm_natCast_padicAlgCl_le_one _)).trans (inv_anti₀ hA₁_pos (hmin η hη))
    have hnorm_vieta : (p : ℝ) ^ (2 * s - 1) ≤ (p : ℝ) ^ s * A₁⁻¹ := by
      rw [← hg1, hvieta, norm_mul, hg0]
      exact mul_le_mul_of_nonneg_left hsum_inv (zpow_pos hp_pos s).le
    have hmul : A₁ * (p : ℝ) ^ (2 * s - 1) ≤ (p : ℝ) ^ s :=
      (mul_le_mul_of_nonneg_left hnorm_vieta hA₁_pos.le).trans_eq (by field_simp [hA₁_pos.ne'])
    exact ((le_div_iff₀ (zpow_pos hp_pos (2 * s - 1))).mpr hmul).trans_eq
      (by rw [← zpow_sub₀ hp_pos.ne']; congr 1; omega)
  have hA₁_eq : A₁ = (p : ℝ) ^ (-s + 1) := le_antisymm hA₁_ub hA₁_lb
  refine ⟨ξ, hξR₀, fun C hCP hξC ↦ ?_⟩
  rw [phongSteinClusterVal_def]
  set S : ℕ := clusterMult P C
  have hS_pos : 1 ≤ S := clusterMult_pos hξR₀ hξC
  have hH1 : ((p : ℝ) ^ (-s + 1)) ^ S * clusterProdNorm P ξ C ≤ (p : ℝ) ^ s :=
    hA₁_eq ▸ h1 ▸ pow_clusterMult_mul_le_norm_deriv P z₀ hA₁_pos hmin hCP
  have hQ_le : clusterProdNorm P ξ C ≤ (p : ℝ) ^ (((S + 1 : ℕ) : ℝ) * (s : ℝ) - (S : ℝ)) := by
    rw [← zpow_natCast ((p : ℝ) ^ (-s + 1)) S, ← zpow_mul] at hH1
    refine ((le_div_iff₀' (zpow_pos hp_pos _)).mpr hH1).trans_eq ?_
    rw [← zpow_sub₀ hp_pos.ne', ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have h1S : (1 : ℝ) ≤ S := Nat.one_le_cast.mpr hS_pos
  have hexp_le : (s : ℝ) - (S : ℝ) / ((S + 1 : ℕ) : ℝ) ≤ (s : ℝ) - 1 / 2 := by
    rw [sub_le_sub_iff_left, div_le_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
  have hS1_ne : ((S + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow_eq :
      ((p : ℝ) ^ (((S + 1 : ℕ) : ℝ) * (s : ℝ) - (S : ℝ))) ^ (((S + 1 : ℕ) : ℝ)⁻¹) =
        (p : ℝ) ^ ((s : ℝ) - (S : ℝ) / ((S + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_mul hp_pos.le]; congr 1; field_simp [hS1_ne]
  exact ((Real.rpow_le_rpow (norm_nonneg _) hQ_le
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq hrpow_eq).trans
    (Real.rpow_le_rpow_of_exponent_le hp_gt1.le hexp_le)
/-- Second-step consequence: `(p : ℝ) ^ (-(s : ℝ) + 1 / 2) ≤ phongSteinBound P`. -/
theorem zpow_neg_add_half_le_phongSteinBound (P : ℚ_[p][X]) (hdeg : 2 ≤ P.natDegree) (hp :
    P.natDegree < p) (z₀ : ℚ_[p]) (s : ℤ) (h1 : ‖P.derivative.eval z₀‖ = (p : ℝ) ^ s) (h2 :
    ‖(P.hasseDeriv 2).eval z₀‖ = (p : ℝ) ^ (2 * s - 1)) (hk : ∀ k, 1 ≤ k → k ≤ P.natDegree →
    ‖(P.hasseDeriv k).eval z₀‖ ≤ (p : ℝ) ^ (k * s - (k - 1 : ℤ))) : (p : ℝ) ^ (-(s : ℝ) + 1 / 2) ≤
    phongSteinBound P := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hstep := inv_le_phongSteinBound_of_exists_root hdeg (phongStein_second_step P hdeg hp z₀ s
    h1 h2 hk); rwa [← Real.rpow_neg hp_pos.le, show -((s : ℝ) - 1 / 2) = -(s : ℝ) + 1 / 2 by ring]
    at hstep
/-- Singleton-cluster specialization of `phongSteinBound` to the Loxton-Vaughan maximum. -/
theorem phongSteinBound_le_loxtonVaughan (P : ℚ_[p][X]) (hdeg : 2 ≤ P.natDegree) : phongSteinBound
    P ≤ (derivRootsFinset P).sup' (nonempty_derivRootsFinset hdeg) fun ξ ↦ (phongSteinClusterVal P
    ξ {ξ})⁻¹ := (phongSteinBound_le_iff hdeg).mpr fun ξ hξ ↦ ⟨{ξ}, singleton_subset_iff.mpr hξ,
    mem_singleton_self ξ, le_sup' (fun η ↦ (phongSteinClusterVal P η {η})⁻¹) hξ⟩
@[simp, grind =] theorem derivRootsFinset_smul {c : ℚ_[p]} (hc : c ≠ 0) (P : ℚ_[p][X]) :
    derivRootsFinset (c • P) = derivRootsFinset P := by
  ext ξ; rw [mem_derivRootsFinset_iff, mem_derivRootsFinset_iff, derivative_smul,
    smul_ne_zero_iff, map_smul, Algebra.smul_def, mul_eq_zero]; have hc' := (map_ne_zero_iff _
    (algebraMap ℚ_[p] (PadicAlgCl p)).injective).mpr hc; tauto
@[simp, grind =] theorem derivRootMult_smul {c : ℚ_[p]} (hc : c ≠ 0) (P : ℚ_[p][X]) (ξ :
    PadicAlgCl p) : derivRootMult (c • P) ξ = derivRootMult P ξ := by
  rw [derivRootMult_def, derivRootMult_def, derivative_smul, smul_eq_C_mul, Polynomial.map_mul,
    Polynomial.map_C, rootMultiplicity_C_mul ((map_ne_zero_iff _ (algebraMap ℚ_[p] (PadicAlgCl
    p)).injective).mpr hc)]
@[simp, grind =] theorem clusterMult_smul {c : ℚ_[p]} (hc : c ≠ 0) (P : ℚ_[p][X]) (C : Finset
    (PadicAlgCl p)) : clusterMult (c • P) C = clusterMult P C := by
  simp [clusterMult_def, derivRootMult_smul hc]
/-- Inverse singleton-cluster identity for `p^{-m} • f` (`f : ℤ[X]`). -/
theorem inv_phongSteinClusterVal_zpow_neg_smul_singleton (f : ℤ[X]) (m : ℕ) (ξ : PadicAlgCl p) :
    (phongSteinClusterVal (((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])) ξ {ξ})⁻¹ =
    ((p : ℝ) ^ (-(m : ℤ)) / ‖(f.derivative.leadingCoeff : PadicAlgCl p) * ∏ η ∈ derivRootsFinset
    (f.map (Int.castRingHom ℚ_[p])) \ {ξ}, (ξ - η) ^ derivRootMult (f.map (Int.castRingHom ℚ_[p]))
    η‖) ^ (((derivRootMult (f.map (Int.castRingHom ℚ_[p])) ξ + 1 : ℕ) : ℝ)⁻¹) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let P₀ : ℚ_[p][X] := f.map (Int.castRingHom ℚ_[p]); let c : ℚ_[p] := (p : ℚ_[p]) ^ (-(m : ℤ));
    have hc : c ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero); have
    hnorm_c : ‖(c : PadicAlgCl p)‖ = (p : ℝ) ^ (m : ℤ) :=
    (by rw [PadicAlgCl.norm_extends, norm_zpow, Padic.norm_p, inv_zpow, zpow_neg, inv_inv])
  have hlead : (((c • P₀).derivative.leadingCoeff : ℚ_[p]) : PadicAlgCl p) = (c : PadicAlgCl p) *
      (f.derivative.leadingCoeff : PadicAlgCl p) := by
    rw [derivative_smul, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, derivative_map,
      leadingCoeff_map_of_injective Int.cast_injective]; change (algebraMap ℚ_[p] (PadicAlgCl p))
      (c * (Int.castRingHom ℚ_[p]) _) = _; rw [map_mul, Int.coe_castRingHom, map_intCast]
  have hprod : (∏ η ∈ derivRootsFinset P₀ \ {ξ}, (ξ - η) ^ derivRootMult (c • P₀) η) = ∏ η ∈
      derivRootsFinset P₀ \ {ξ}, (ξ - η) ^ derivRootMult P₀ η := prod_congr rfl fun _ _ ↦ by rw
      [derivRootMult_smul hc]
  rw [phongSteinClusterVal_def, derivRootsFinset_smul hc, clusterMult_singleton,
    derivRootMult_smul hc, hlead, hprod, mul_assoc, norm_mul, hnorm_c, ← Real.inv_rpow (mul_nonneg
    (zpow_pos hp_pos _).le (norm_nonneg _)), mul_inv, ← zpow_neg, div_eq_mul_inv]
/-- Combined Loxton-Vaughan upper bound on `phongSteinBound (p^{-m} • f)` (`2 ≤ f.natDegree`). -/
theorem phongSteinBound_zpow_neg_smul_le_loxtonVaughan (f : ℤ[X]) (hf : 2 ≤ f.natDegree) (m : ℕ) :
    phongSteinBound (((p : ℚ_[p]) ^ (-(m : ℤ))) • f.map (Int.castRingHom ℚ_[p])) ≤
    (derivRootsFinset (f.map (Int.castRingHom ℚ_[p]))).sup'
      (nonempty_derivRootsFinset (by rwa [natDegree_map_eq_of_injective Int.cast_injective]))
      fun ξ ↦ ((p : ℝ) ^ (-(m : ℤ)) /
        ‖(f.derivative.leadingCoeff : PadicAlgCl p) * ∏ η ∈ derivRootsFinset (f.map
          (Int.castRingHom ℚ_[p])) \ {ξ}, (ξ - η) ^ derivRootMult (f.map (Int.castRingHom ℚ_[p]))
          η‖) ^ (((derivRootMult (f.map (Int.castRingHom ℚ_[p])) ξ + 1 : ℕ) : ℝ)⁻¹) := by
  let P₀ : ℚ_[p][X] := f.map (Int.castRingHom ℚ_[p])
  let c : ℚ_[p] := (p : ℚ_[p]) ^ (-(m : ℤ))
  have hc : c ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hdeg : 2 ≤ (c • P₀).natDegree := by
    rwa [smul_eq_C_mul, natDegree_C_mul hc, natDegree_map_eq_of_injective Int.cast_injective]
  let G : PadicAlgCl p → ℝ := fun η ↦ ((p : ℝ) ^ (-(m : ℤ)) /
    ‖(f.derivative.leadingCoeff : PadicAlgCl p) * ∏ ζ ∈ derivRootsFinset P₀ \ {η},
      (η - ζ) ^ derivRootMult P₀ ζ‖) ^ (((derivRootMult P₀ η + 1 : ℕ) : ℝ)⁻¹)
  refine (phongSteinBound_le_loxtonVaughan _ hdeg).trans (sup'_le _ _ fun ξ hξ ↦ ?_)
  rw [derivRootsFinset_smul hc] at hξ
  rw [inv_phongSteinClusterVal_zpow_neg_smul_singleton]
  exact le_sup' G hξ
end Papers.arxiv_2012_08211
end
