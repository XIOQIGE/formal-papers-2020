module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.LeftInvariantForm
public import Papers.arxiv_2012_11054.CKYTensors
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction

/-!
# Hodge Star Duality, Manifold Bridge, General Structure of CKY Tensors, and Sasakian Bound

Establishes Hodge star duality for CKY/KY/$*$-KY $p$-forms, the manifold bridge to left-invariant
structures on smooth Lie groups (Section 2.1), the general structure theorems for left-invariant
CKY tensors (Section 2.2: Proposition `\label{xi_unique}`, Theorem `\label{ad1}`, Remark
`\label{rescaling}`, Lemma `\label{xiperpgg}`), and the center dimension bound
$\dim \mathfrak{z} \le 1$ for Sasakian metric Lie algebras (Section 4 opening).

## Main declarations

* `Papers.arxiv_2012_11054.covariantDerivForm_formHodgeStar`,
  `Papers.arxiv_2012_11054.codiffSucc_formHodgeStar`,
  `Papers.arxiv_2012_11054.extDerivForm_formHodgeStar`,
  `Papers.arxiv_2012_11054.isCKYForm_formHodgeStar_iff`,
  `Papers.arxiv_2012_11054.ckyFormHodgeStarEquiv`,
  `Papers.arxiv_2012_11054.kyFormHodgeStarEquiv`,
  `Papers.arxiv_2012_11054.starKyFormHodgeStarEquiv`: Hodge star duality on CKY, KY, and
  $*$-KY forms.
* `Papers.arxiv_2012_11054.leftInvariantMetricOfInner`,
  `Papers.arxiv_2012_11054.leftInvariantTwoFormOfEnd`: manifold-level bridge to smooth Lie
  groups with left-invariant Riemannian metrics and left-invariant $2$-forms.
* `Papers.arxiv_2012_11054.IsCKYWith.apply_eq_zero`,
  `Papers.arxiv_2012_11054.IsCKYWith.ker_eq_span`,
  `Papers.arxiv_2012_11054.IsCKYWith.restrictOrthogonalEquiv`,
  `Papers.arxiv_2012_11054.IsCKYWith.odd_finrank`,
  `Papers.arxiv_2012_11054.IsCKYWith.covariantDerivEnd_self_self`,
  `Papers.arxiv_2012_11054.IsCKYWith.metricLeviCivita_self`,
  `Papers.arxiv_2012_11054.IsCKYWith.lie_mem_orthogonal`: kernel, odd-dimension rigidity, and
  $\mathrm{ad}_\xi$-invariance of $\xi^\perp$.
* `Papers.arxiv_2012_11054.IsStrictCKY.unitRescale`,
  `Papers.arxiv_2012_11054.IsStrictCKY.exists_mem_commutator_inner_ne_zero`: rescaling to
  unit associated vector and non-orthogonality of $\xi$ to the derived ideal $\mathfrak{g}'$.
* `Papers.arxiv_2012_11054.IsSasakianStructure`,
  `Papers.arxiv_2012_11054.IsSasakianMetricLieAlgebra`,
  `Papers.arxiv_2012_11054.IsSasakianMetricLieAlgebra.finrank_center_le_one`: Sasakian metric
  Lie algebras and the bound $\dim \mathfrak{z} \le 1$.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 1 & Section 6: `ckyFormHodgeStarEquiv`,
  `kyFormHodgeStarEquiv`, `starKyFormHodgeStarEquiv`.
* Section 2.1: `leftInvariantMetricOfInner`, `leftInvariantTwoFormOfEnd`.
* `\label{xi_unique}`: `IsCKYWith.apply_eq_zero`, `IsCKY.apply_ckyVector_eq_zero`.
* `\label{ad1}`: `IsCKYWith.ker_eq_span`, `IsCKYWith.restrictOrthogonalEquiv`,
  `IsCKYWith.odd_finrank`, `IsCKYWith.covariantDerivEnd_self_self`,
  `IsCKYWith.metricLeviCivita_self`, `IsCKYWith.inner_lie_self_eq_zero`,
  `IsCKYWith.lie_mem_orthogonal`.
* `\label{rescaling}`: `IsCKYWith.smul`, `ckyVector_smul`, `IsStrictCKY.smul`,
  `IsStrictCKY.unitRescale`.
* `\label{xiperpgg}`: `IsStrictCKY.inner_self_eq_neg_sum`,
  `IsStrictCKY.exists_mem_commutator_inner_ne_zero`,
  `IsStrictCKY.not_forall_mem_commutator_inner_eq_zero`.
* Section 4 opening (before `\label{centro}`): `IsSasakianStructure`,
  `IsSasakianMetricLieAlgebra`, `IsSasakianStructure.isCKYWith`,
  `IsSasakianMetricLieAlgebra.finrank_center_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti Bundle Manifold
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

/-! ### 1. Hodge Star Duality for Left-Invariant CKY, KY, and $*-$KY $p$-Forms -/

section HodgeDuality

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {n : ℕ} [Fact (Module.finrank ℝ L = n)] (o : Orientation ℝ L (Fin n))

/-- The Hodge star commutes with covariant differentiation `∇_x` on `p`-forms. -/
theorem covariantDerivForm_formHodgeStar {k l : ℕ} (hkl : k + l = Module.finrank ℝ L)
    (x : L) (η : L [⋀^Fin k]→L[ℝ] ℝ) :
    o.formHodgeStar hkl (covariantDerivForm x η) =
      covariantDerivForm x (o.formHodgeStar hkl η) := by
  obtain ⟨a, rfl⟩ := (TauCeti.alternatingFormEquiv L k).surjective η
  simp only [covariantDerivForm_def, LinearEquiv.symm_apply_apply,
    Orientation.formHodgeStar_alternatingFormEquiv]
  rw [o.hodgeStar_lieMap hkl (inner_metricLeviCivitaEnd_skew x) a]

/-- Interior product with `x` on `⋆η` corresponds to `(-1)^k ⋆(x* ∧ η)`. -/
theorem curryLeft_formHodgeStar {k l : ℕ} (hkl : k + (l + 1) = Module.finrank ℝ L)
    (hkl' : k + 1 + l = Module.finrank ℝ L) (x : L) (η : L [⋀^Fin k]→L[ℝ] ℝ) :
    (o.formHodgeStar hkl η).curryLeft x =
      (-1 : ℝ) ^ k • o.formHodgeStar hkl' (wedgeLeftForm x η) := by
  obtain ⟨a, rfl⟩ := (TauCeti.alternatingFormEquiv L k).surjective η
  rw [Orientation.formHodgeStar_alternatingFormEquiv,
    ← TauCeti.alternatingFormEquiv_koszulDifferential,
    o.koszulDifferential_hodgeStar x hkl hkl' a, map_smul,
    ← Orientation.formHodgeStar_alternatingFormEquiv]
  simp only [wedgeLeftForm_def, LinearEquiv.symm_apply_apply]

/-- Hodge star of interior product `⋆(ι_x η)` equals `(-1)^k x* ∧ ⋆η`. -/
theorem formHodgeStar_curryLeft {k l : ℕ} (hkl : k + (l + 1) = Module.finrank ℝ L)
    (hkl' : k + 1 + l = Module.finrank ℝ L) (x : L) (η : L [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    o.formHodgeStar hkl (η.curryLeft x) =
      (-1 : ℝ) ^ k • wedgeLeftForm x (o.formHodgeStar hkl' η) := by
  obtain ⟨a, rfl⟩ := (TauCeti.alternatingFormEquiv L (k + 1)).surjective η
  rw [← TauCeti.alternatingFormEquiv_koszulDifferential,
    Orientation.formHodgeStar_alternatingFormEquiv,
    o.hodgeStar_koszulDifferential x hkl hkl' a, map_smul]
  simp only [wedgeLeftForm_def, Orientation.formHodgeStar_alternatingFormEquiv,
    LinearEquiv.symm_apply_apply]

/-- Hodge star intertwines `extDerivForm` and `codiffSucc`: `d*(⋆η) = (-1)^(p+1) ⋆(dη)`. -/
theorem codiffSucc_formHodgeStar {p q : ℕ} (hpq : p + (q + 1) = Module.finrank ℝ L)
    (hpq' : p + 1 + q = Module.finrank ℝ L) (η : L [⋀^Fin p]→L[ℝ] ℝ) :
    codiffSucc q (o.formHodgeStar hpq η) =
      (-1 : ℝ) ^ (p + 1) • o.formHodgeStar hpq' (extDerivForm p η) := by
  let b := stdOrthonormalBasis ℝ L
  rw [codiffSucc_eq_neg_sum b q, extDerivForm_eq_sum b p, map_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← covariantDerivForm_formHodgeStar o hpq (b i) η,
    curryLeft_formHodgeStar o hpq hpq' (b i), pow_succ, mul_neg_one, neg_smul]

/-- Hodge star intertwines `codiffSucc` and `extDerivForm`: `d(⋆η) = (-1)^(p+1) ⋆(d*η)`. -/
theorem extDerivForm_formHodgeStar {p q : ℕ} (hpq : p + 1 + q = Module.finrank ℝ L)
    (hpq' : p + (q + 1) = Module.finrank ℝ L) (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    extDerivForm q (o.formHodgeStar hpq η) =
      (-1 : ℝ) ^ (p + 1) • o.formHodgeStar hpq' (codiffSucc p η) := by
  let b := stdOrthonormalBasis ℝ L
  rw [extDerivForm_eq_sum b q, codiffSucc_eq_neg_sum b p, map_neg, map_sum, smul_neg,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [formHodgeStar_curryLeft o hpq' hpq (b i), covariantDerivForm_formHodgeStar o hpq (b i) η,
    pow_succ, mul_neg_one, neg_smul, neg_neg, smul_smul, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The Hodge star preserves the CKY equation: `⋆η` is CKY iff `η` is CKY. -/
theorem isCKYForm_formHodgeStar_iff {p q : ℕ} (h : (p + 1) + (q + 1) = Module.finrank ℝ L)
    (η : L [⋀^Fin (p + 1)]→L[ℝ] ℝ) :
    IsCKYForm (o.formHodgeStar h η) ↔ IsCKYForm η := by
  have hpq1 : (p + 1) + 1 + q = Module.finrank ℝ L := by omega
  have hpq2 : p + ((q + 1) + 1) = Module.finrank ℝ L := by omega
  have hdim_p : ((Module.finrank ℝ L : ℝ) - (p : ℝ)) = (q + 2 : ℝ) := by
    have : (Module.finrank ℝ L : ℝ) = (p + 1 : ℝ) + (q + 1 : ℝ) := by exact_mod_cast h.symm
    linarith
  have hdim_q : ((Module.finrank ℝ L : ℝ) - (q : ℝ)) = (p + 2 : ℝ) := by
    have : (Module.finrank ℝ L : ℝ) = (p + 1 : ℝ) + (q + 1 : ℝ) := by exact_mod_cast h.symm
    linarith
  have hforward : ∀ {a b : ℕ} (hab : (a + 1) + (b + 1) = Module.finrank ℝ L)
      (α : L [⋀^Fin (a + 1)]→L[ℝ] ℝ), IsCKYForm α → IsCKYForm (o.formHodgeStar hab α) := by
    intro a b hab α hα x
    have hab1 : (a + 1) + 1 + b = Module.finrank ℝ L := by omega
    have hab2 : a + ((b + 1) + 1) = Module.finrank ℝ L := by omega
    have ha_dim : ((Module.finrank ℝ L : ℝ) - (a : ℝ)) = (b + 2 : ℝ) := by
      have : (Module.finrank ℝ L : ℝ) = (a + 1 : ℝ) + (b + 1 : ℝ) := by exact_mod_cast hab.symm
      linarith
    have hb_dim : ((Module.finrank ℝ L : ℝ) - (b : ℝ)) = (a + 2 : ℝ) := by
      have : (Module.finrank ℝ L : ℝ) = (a + 1 : ℝ) + (b + 1 : ℝ) := by exact_mod_cast hab.symm
      linarith
    have hcurry_smul : ∀ (c : ℝ) (β : L [⋀^Fin (b + 1 + 1)]→L[ℝ] ℝ),
        (c • β).curryLeft x = c • β.curryLeft x := fun c β ↦ by ext v; simp
    rw [← covariantDerivForm_formHodgeStar o hab x α, hα x, map_sub, map_smul, map_smul,
      formHodgeStar_curryLeft o hab hab1 x,
      codiffSucc_formHodgeStar o hab hab1 α,
      extDerivForm_formHodgeStar o hab hab2 α,
      hcurry_smul, curryLeft_formHodgeStar o hab2 hab x (codiffSucc a α)]
    have hpow1 : (-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ (a + 1 + 1) = -1 := by
      rw [← pow_add, show a + 1 + (a + 1 + 1) = 2 * (a + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hpow2 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a + 1) = -1 := by
      rw [← pow_add, show a + (a + 1) = 2 * a + 1 by omega, pow_succ, pow_mul]
      norm_num
    ext v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      wedgeLeftForm_smul_right, smul_eq_mul, ha_dim, hb_dim]
    calc
      (↑a + 2)⁻¹ * ((-1) ^ (a + 1) *
          wedgeLeftForm x (o.formHodgeStar hab1 (extDerivForm (a + 1) α)) v) -
        (↑b + 2)⁻¹ * (o.formHodgeStar hab (wedgeLeftForm x (codiffSucc a α)) v)
        = (↑a + 2)⁻¹ * ((-1) ^ (a + 1) *
            wedgeLeftForm x (o.formHodgeStar hab1 (extDerivForm (a + 1) α)) v) -
          (↑b + 2)⁻¹ * ((-1) ^ a * (-1) ^ a *
            o.formHodgeStar hab (wedgeLeftForm x (codiffSucc a α)) v) := by
            have : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            rw [this, one_mul]
      _ = (↑b + 2)⁻¹ * ((-1) ^ (a + 1) *
            ((-1) ^ a * o.formHodgeStar hab (wedgeLeftForm x (codiffSucc a α)) v)) -
          (↑a + 2)⁻¹ * ((-1) ^ (a + 1 + 1) *
            wedgeLeftForm x (o.formHodgeStar hab1 (extDerivForm (a + 1) α)) v) := by
            have h1 : (-1 : ℝ) ^ (a + 1 + 1) = -((-1 : ℝ) ^ (a + 1)) := by
              rw [pow_succ]; ring
            have h2 : (-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ a = -1 := by
              rw [mul_comm]; exact hpow2
            have h3 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            rw [h1, ← mul_assoc ((-1 : ℝ) ^ (a + 1)), h2, h3]; ring
  refine ⟨fun hstar ↦ ?_, hforward h η⟩
  have hrev : (q + 1) + (p + 1) = Module.finrank ℝ L := by omega
  have h2 := hforward hrev (o.formHodgeStar h η) hstar
  rw [o.formHodgeStar_formHodgeStar h hrev η] at h2
  have hsign : (-1 : ℝ) ^ ((p + 1) * (q + 1)) * (-1 : ℝ) ^ ((p + 1) * (q + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsmul := (ckyFormSubmodule L p).smul_mem ((-1 : ℝ) ^ ((p + 1) * (q + 1))) h2
  rwa [mem_ckyFormSubmodule_iff, smul_smul, hsign, one_smul] at hsmul

/-- Hodge star linear equivalence `𝒞𝒦𝒴^{p+1}(L) ≃ₗ[ℝ] 𝒞𝒦𝒴^{q+1}(L)` when `(p+1)+(q+1) = dim L`. -/
def ckyFormHodgeStarEquiv {p q : ℕ} (h : (p + 1) + (q + 1) = Module.finrank ℝ L) :
    ckyFormSubmodule L p ≃ₗ[ℝ] ckyFormSubmodule L q :=
  LinearEquiv.ofSubmodules (o.formHodgeStar h) (ckyFormSubmodule L p) (ckyFormSubmodule L q) (by
    ext ω
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_ckyFormSubmodule_iff]
    refine ⟨by rintro ⟨η, hη, rfl⟩; exact (isCKYForm_formHodgeStar_iff o h η).mpr hη, fun hω ↦ ?_⟩
    exact ⟨(o.formHodgeStar h).symm ω,
      (isCKYForm_formHodgeStar_iff o h _).mp (by simpa using hω),
      (o.formHodgeStar h).apply_symm_apply ω⟩)

/-- Hodge star linear equivalence `𝒦𝒴^{p+1}(L) ≃ₗ[ℝ] *𝒦𝒴^{q+1}(L)` interchanging co-closed and
closed CKY forms. -/
def kyFormHodgeStarEquiv {p q : ℕ} (h : (p + 1) + (q + 1) = Module.finrank ℝ L) :
    kyFormSubmodule L p ≃ₗ[ℝ] starKyFormSubmodule L q :=
  have hpq' : p + ((q + 1) + 1) = Module.finrank ℝ L := by omega
  LinearEquiv.ofSubmodules (o.formHodgeStar h) (kyFormSubmodule L p) (starKyFormSubmodule L q) (by
    ext ω
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_kyFormSubmodule_iff,
      mem_starKyFormSubmodule_iff, isKYForm_iff, isStarKYForm_iff]
    have hcl : ∀ η, IsClosedForm (o.formHodgeStar h η) ↔ IsCoclosedForm η := fun η ↦ by
      rw [isClosedForm_iff, isCoclosedForm_iff, extDerivForm_formHodgeStar o h hpq' η,
        smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num)),
        map_eq_zero_iff _ (o.formHodgeStar hpq').injective]
    refine ⟨by rintro ⟨η, ⟨h1, h2⟩, rfl⟩
               exact ⟨(isCKYForm_formHodgeStar_iff o h η).mpr h1, (hcl η).mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(o.formHodgeStar h).symm ω,
        ⟨(isCKYForm_formHodgeStar_iff o h _).mp (by simpa using h1),
         (hcl _).mp (by simpa using h2)⟩,
        (o.formHodgeStar h).apply_symm_apply ω⟩⟩)

/-- Hodge star linear equivalence `*𝒦𝒴^{p+1}(L) ≃ₗ[ℝ] 𝒦𝒴^{q+1}(L)`. -/
def starKyFormHodgeStarEquiv {p q : ℕ} (h : (p + 1) + (q + 1) = Module.finrank ℝ L) :
    starKyFormSubmodule L p ≃ₗ[ℝ] kyFormSubmodule L q :=
  have hpq' : (p + 1) + 1 + q = Module.finrank ℝ L := by omega
  LinearEquiv.ofSubmodules (o.formHodgeStar h) (starKyFormSubmodule L p) (kyFormSubmodule L q) (by
    ext ω
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_kyFormSubmodule_iff,
      mem_starKyFormSubmodule_iff, isKYForm_iff, isStarKYForm_iff]
    have hcocl : ∀ η, IsCoclosedForm (o.formHodgeStar h η) ↔ IsClosedForm η := fun η ↦ by
      rw [isCoclosedForm_iff, isClosedForm_iff, codiffSucc_formHodgeStar o h hpq' η,
        smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num)),
        map_eq_zero_iff _ (o.formHodgeStar hpq').injective]
    refine ⟨by rintro ⟨η, ⟨h1, h2⟩, rfl⟩
               exact ⟨(isCKYForm_formHodgeStar_iff o h η).mpr h1, (hcocl η).mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(o.formHodgeStar h).symm ω,
        ⟨(isCKYForm_formHodgeStar_iff o h _).mp (by simpa using h1),
         (hcocl _).mp (by simpa using h2)⟩,
        (o.formHodgeStar h).apply_symm_apply ω⟩⟩)

end HodgeDuality

/-! ### 2. Manifold Bridge to Left-Invariant Structures on Smooth Lie Groups (Section 2.1) -/

section ManifoldBridge

open scoped ContDiff Manifold

variable {E H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Smooth left-invariant Riemannian metric on a smooth Lie group `G` determined by a symmetric
positive-definite bilinear form `b` on `T₁G`. -/
def leftInvariantMetricOfInner
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v) :
    ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x) :=
  TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp) b hsymm hpos

/-- Left-invariant smooth `2`-form on `G` associated to a skew-symmetric endomorphism `T` of the
model space `E = T₁G = GroupLieAlgebra I G`. -/
def leftInvariantTwoFormOfEnd (T : E →ₗ[ℝ] E) (hT : IsSkewSymmetric T) : SmoothTwoForm I G :=
  let ωE : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y : E ↦ ⟪T x, y⟫)
    (fun _ _ _ ↦ by simp [inner_add_left])
    (fun _ _ _ ↦ by simp [real_inner_smul_left])
    (fun _ _ _ ↦ by simp [inner_add_right])
    (fun _ _ _ ↦ by simp [real_inner_smul_right])
  TauCeti.leftInvariantTwoForm ωE (fun x ↦ hT.inner_self x)

theorem leftInvariantTwoFormOfEnd_isLeftInvariant (T : E →ₗ[ℝ] E) (hT : IsSkewSymmetric T) :
    (leftInvariantTwoFormOfEnd (I := I) (G := G) T hT).IsLeftInvariant :=
  TauCeti.isLeftInvariant_leftInvariantTwoForm _ _

theorem leftInvariantTwoFormOfEnd_eval₂_mulInvariantVectorField
    (T : E →ₗ[ℝ] E) (hT : IsSkewSymmetric T) (g : G) (X Y : GroupLieAlgebra I G) :
    (leftInvariantTwoFormOfEnd (I := I) (G := G) T hT).eval₂ g
        (mulInvariantVectorField X g) (mulInvariantVectorField Y g) = ⟪T X, Y⟫ :=
  TauCeti.leftInvariantTwoForm_mulInvariantVectorField _ _ g X Y

end ManifoldBridge

/-! ### 3. General Structure Theorems for CKY Tensors (Section 2.2) -/

section GeneralStructure

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Proposition 2.1**: if `T` is a CKY tensor with associated vector `ξ`,
then `T ξ = 0`. -/
theorem IsCKYWith.apply_eq_zero {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) : T ξ = 0 := by
  have hT := h.1
  have hsym : (T.comp T).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.comp_apply]
    rw [hT (T x) y, hT x (T y), neg_neg]
  let n := Module.finrank ℝ L
  let eb := hsym.eigenvectorBasis (n := n) rfl
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_zero_left]
  have hw : w = ∑ i, ⟪eb i, w⟫ • eb i := (eb.sum_repr' w).symm
  rw [hw, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [real_inner_smul_right]
  have heig : T (T (eb i)) = hsym.eigenvalues rfl i • eb i := hsym.apply_eigenvectorBasis rfl i
  have hcky := h.2 (eb i) (eb i) (T (eb i))
  have hbi : ⟪eb i, eb i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
  have hself : ⟪eb i, T (eb i)⟫ = 0 := by
    rw [real_inner_comm]; exact hT.inner_self (eb i)
  have hcov : ⟪covariantDerivEnd (eb i) T (eb i), T (eb i)⟫ = 0 := by
    rw [inner_covariantDerivEnd (eb i) hT, heig, real_inner_smul_right]
    have h1 : ⟪LieAlgebra.metricLeviCivita (eb i) (T (eb i)), T (eb i)⟫ = 0 := by
      have hm := LieAlgebra.inner_metricLeviCivita_add (eb i) (T (eb i)) (T (eb i))
      rw [real_inner_comm (LieAlgebra.metricLeviCivita (eb i) (T (eb i))) (T (eb i))] at hm
      linarith
    have h2 : ⟪LieAlgebra.metricLeviCivita (eb i) (eb i), eb i⟫ = 0 := by
      have hm := LieAlgebra.inner_metricLeviCivita_add (eb i) (eb i) (eb i)
      rw [real_inner_comm (LieAlgebra.metricLeviCivita (eb i) (eb i)) (eb i)] at hm
      linarith
    rw [h1, h2]; ring
  have hinner : ⟪T ξ, eb i⟫ = 0 := by
    have hskew : ⟪ξ, T (eb i)⟫ = -⟪T ξ, eb i⟫ := by
      rw [real_inner_comm, hT (eb i) ξ, real_inner_comm]
    rw [hcov, hbi, hself, hskew] at hcky
    linarith
  rw [hinner, mul_zero]

/-- Corollary of Proposition 2.1: any CKY tensor annihilates its canonical `ckyVector`. -/
theorem IsCKY.apply_ckyVector_eq_zero (hdim : 2 ≤ Module.finrank ℝ L) {T : L →ₗ[ℝ] L}
    (h : IsCKY T) : T (ckyVector T) = 0 := by
  obtain ⟨ξ, hξ⟩ := h
  rw [← hξ.eq_ckyVector hdim]
  exact hξ.apply_eq_zero

/-- **Theorem 2.2 (part 1)**: if `T` is a strict CKY tensor with nonzero associated
vector `ξ`, then `ker T = ℝ ∙ ξ`. -/
theorem IsCKYWith.ker_eq_span {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    LinearMap.ker T = ℝ ∙ ξ := by
  refine le_antisymm (fun u hu ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hu
    let c : ℝ := ⟪u, ξ⟫ / ⟪ξ, ξ⟫
    let v : L := u - c • ξ
    have hv_ker : T v = 0 := by simp [v, hu, h.apply_eq_zero]
    have hv_perp : ⟪v, ξ⟫ = 0 := by
      have hne : ⟪ξ, ξ⟫ ≠ 0 := inner_self_ne_zero.mpr hξ
      simp only [v, c, inner_sub_left, real_inner_smul_left]
      field_simp [hne]; ring
    have hcky := h.2 v v ξ
    have hcov : ⟪covariantDerivEnd v T v, ξ⟫ = 0 := by
      rw [inner_covariantDerivEnd v h.1, hv_ker, h.apply_eq_zero,
        LieAlgebra.metricLeviCivita_zero_right, inner_zero_left, inner_zero_right, add_zero]
    rw [hcov, hv_perp] at hcky
    have hzero : ⟪v, v⟫ * ⟪ξ, ξ⟫ = 0 := by linarith
    have hv0 : v = 0 :=
      inner_self_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (inner_self_ne_zero.mpr hξ))
    have hu_eq : u = c • ξ := sub_eq_zero.mp hv0
    rw [hu_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact h.apply_eq_zero

/-- `T` preserves the orthogonal complement `(ℝ ∙ ξ)ᗮ`. -/
theorem IsCKYWith.mapsTo_orthogonal {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) :
    ∀ x ∈ (ℝ ∙ ξ)ᗮ, T x ∈ (ℝ ∙ ξ)ᗮ := fun x _ ↦ by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, h.1, h.apply_eq_zero,
    inner_zero_right, neg_zero]

/-- **Theorem 2.2 (part 2)**: for `ξ ≠ 0`, `T` restricts to a linear isomorphism
on `ξᗮ`. -/
def IsCKYWith.restrictOrthogonalEquiv {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    (ℝ ∙ ξ)ᗮ ≃ₗ[ℝ] (ℝ ∙ ξ)ᗮ :=
  LinearEquiv.ofInjectiveEndo (T.restrict h.mapsTo_orthogonal) (by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    have hker : x - y ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    rw [h.ker_eq_span hξ, Submodule.mem_span_singleton] at hker
    obtain ⟨c, hc⟩ := hker
    have hperp : ⟪x - y, ξ⟫ = 0 := by
      rw [inner_sub_left,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hx,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy, sub_self]
    rw [← hc, real_inner_smul_left] at hperp
    have hc0 : c = 0 := (mul_eq_zero.mp hperp).resolve_right (inner_self_ne_zero.mpr hξ)
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc.symm)

/-- An invertible skew-symmetric endomorphism on a finite-dimensional real inner product space
forces the dimension to be even. -/
theorem even_finrank_of_isSkewSymmetric_bijective {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hA : IsSkewSymmetric A) (hbij : Function.Bijective A) : Even (Module.finrank ℝ V) := by
  let b := stdOrthonormalBasis ℝ V
  let M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis A
  have hMskew : Mᵀ = -M := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, M, LinearMap.toMatrix_apply,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
    rw [real_inner_comm (A (b i)) (b j), hA (b i) (b j)]
  have hdet_ne : M.det ≠ 0 := by
    let eA := LinearEquiv.ofBijective A hbij
    let N := LinearMap.toMatrix b.toBasis b.toBasis eA.symm.toLinearMap
    have hcomp : A.comp eA.symm.toLinearMap = LinearMap.id := by
      ext x; exact eA.apply_symm_apply x
    have hmul : M * N = 1 := by
      rw [← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, hcomp,
        LinearMap.toMatrix_id]
    have hdet1 : M.det * N.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hdet1
  have hdet_eq : M.det = (-1 : ℝ) ^ Module.finrank ℝ V * M.det := by
    calc M.det = Mᵀ.det := (Matrix.det_transpose M).symm
      _ = (-M).det := by rw [hMskew]
      _ = (-1 : ℝ) ^ Fintype.card (Fin (Module.finrank ℝ V)) * M.det := Matrix.det_neg M
      _ = (-1 : ℝ) ^ Module.finrank ℝ V * M.det := by rw [Fintype.card_fin]
  have hpow : (-1 : ℝ) ^ Module.finrank ℝ V = 1 := by
    have h1 : ((-1 : ℝ) ^ Module.finrank ℝ V - 1) * M.det = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_right hdet_ne]
  rcases Nat.even_or_odd (Module.finrank ℝ V) with he | ho
  · exact he
  · exfalso
    rw [ho.neg_one_pow] at hpow
    norm_num at hpow

/-- **Theorem 2.2 (part 3)**: a metric Lie algebra admitting a strict CKY tensor
has odd dimension. -/
theorem IsCKYWith.odd_finrank {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    Odd (Module.finrank ℝ L) := by
  have hskew : IsSkewSymmetric (T.restrict h.mapsTo_orthogonal) := fun ⟨x, _⟩ ⟨y, _⟩ ↦ h.1 x y
  have heven : Even (Module.finrank ℝ (ℝ ∙ ξ)ᗮ) :=
    even_finrank_of_isSkewSymmetric_bijective hskew (h.restrictOrthogonalEquiv hξ).bijective
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
  have hspan : Module.finrank ℝ (ℝ ∙ ξ) = 1 := finrank_span_singleton hξ
  rw [hspan] at hadd
  obtain ⟨k, hk⟩ := heven
  exact ⟨k, by omega⟩

/-- **Theorem 2.2 (part 4)**: `(∇_ξ T) ξ = 0`. -/
theorem IsCKYWith.covariantDerivEnd_self_self {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) :
    covariantDerivEnd ξ T ξ = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_zero_left]
  have hcky := h.2 ξ ξ z
  linarith

/-- **Theorem 2.2 (part 5)**: for `ξ ≠ 0`, `∇_ξ ξ = 0`. -/
theorem IsCKYWith.metricLeviCivita_self {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) : LieAlgebra.metricLeviCivita ξ ξ = 0 := by
  have hker : LieAlgebra.metricLeviCivita ξ ξ ∈ LinearMap.ker T := by
    have h0 := h.covariantDerivEnd_self_self
    rw [covariantDerivEnd_apply, h.apply_eq_zero, LieAlgebra.metricLeviCivita_zero_right,
      zero_sub, neg_eq_zero] at h0
    exact h0
  rw [h.ker_eq_span hξ, Submodule.mem_span_singleton] at hker
  obtain ⟨c, hc⟩ := hker
  have hperp : ⟪LieAlgebra.metricLeviCivita ξ ξ, ξ⟫ = 0 := by
    have hm := LieAlgebra.inner_metricLeviCivita_add ξ ξ ξ
    rw [real_inner_comm (LieAlgebra.metricLeviCivita ξ ξ) ξ] at hm; linarith
  rw [← hc, real_inner_smul_left] at hperp
  have hc0 : c = 0 := (mul_eq_zero.mp hperp).resolve_right (inner_self_ne_zero.mpr hξ)
  rw [← hc, hc0, zero_smul]

/-- **Theorem 2.2 (part 6)**: `⟪⁅ξ, x⁆, ξ⟫ = 0` for all `x ∈ L`. -/
theorem IsCKYWith.inner_lie_self_eq_zero {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ)
    (hξ : ξ ≠ 0) (x : L) : ⟪⁅ξ, x⁆, ξ⟫ = 0 := by
  have he := LieAlgebra.inner_eulerArnoldDrift ξ x
  rw [LieAlgebra.eulerArnoldDrift_def, h.metricLeviCivita_self hξ, inner_zero_left] at he
  rw [← lie_skew ξ x, inner_neg_left]
  linarith

/-- **Theorem 2.2 (part 7)**: `ξᗮ` is invariant under `ad_ξ`. -/
theorem IsCKYWith.lie_mem_orthogonal {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (x : L) : ⁅ξ, x⁆ ∈ (ℝ ∙ ξ)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact h.inner_lie_self_eq_zero hξ x

/-- **Remark 2.1**: scaling a CKY tensor scales its associated vector. -/
theorem IsCKYWith.smul {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) (c : ℝ) :
    IsCKYWith (c • T) (c • ξ) := by
  refine ⟨h.1.smul c, fun x y z ↦ ?_⟩
  have hcov : ∀ u v : L, covariantDerivEnd u (c • T) v = c • covariantDerivEnd u T v := fun u v ↦ by
    simp [covariantDerivEnd_apply, smul_sub]
  rw [hcov x y, hcov y x, real_inner_smul_left, real_inner_smul_left, ← mul_add, h.2 x y z]
  simp only [real_inner_smul_left]; ring

theorem IsCKYWith.add {T₁ T₂ : L →ₗ[ℝ] L} {ξ₁ ξ₂ : L}
    (h₁ : IsCKYWith T₁ ξ₁) (h₂ : IsCKYWith T₂ ξ₂) : IsCKYWith (T₁ + T₂) (ξ₁ + ξ₂) := by
  refine ⟨h₁.1.add h₂.1, fun x y z ↦ ?_⟩
  have hcov : ∀ u v : L, covariantDerivEnd u (T₁ + T₂) v =
      covariantDerivEnd u T₁ v + covariantDerivEnd u T₂ v := fun u v ↦ by
    simp only [covariantDerivEnd_apply, LinearMap.add_apply, LieAlgebra.metricLeviCivita_add_right]
    abel
  rw [hcov x y, hcov y x, inner_add_left, inner_add_left]
  simp only [inner_add_left]
  linarith [h₁.2 x y z, h₂.2 x y z]

theorem ckyVector_smul (c : ℝ) (T : L →ₗ[ℝ] L) : ckyVector (c • T) = c • ckyVector T := by
  simp only [ckyVector_def, codiffVector_def]
  have hcov : ∀ u v : L, covariantDerivEnd u (c • T) v = c • covariantDerivEnd u T v := fun u v ↦ by
    simp [covariantDerivEnd_apply, smul_sub]
  simp_rw [hcov, ← Finset.smul_sum, smul_neg, smul_comm c]

theorem IsStrictCKY.smul {T : L →ₗ[ℝ] L} (h : IsStrictCKY T) {c : ℝ} (hc : c ≠ 0) :
    IsStrictCKY (c • T) :=
  let ⟨ξ, hξ, hcky⟩ := h; ⟨c • ξ, smul_ne_zero hc hξ, hcky.smul c⟩

/-- **Remark 2.1**: every strict CKY tensor can be rescaled so that its
associated vector `ξ` has unit norm `‖ξ‖ = 1`. -/
theorem IsStrictCKY.unitRescale {T : L →ₗ[ℝ] L} (h : IsStrictCKY T) :
    ∃ (c : ℝ) (ξ : L), c ≠ 0 ∧ ‖ξ‖ = 1 ∧ IsCKYWith (c • T) ξ := by
  obtain ⟨ξ₀, hξ₀, hcky⟩ := h
  have hn : ‖ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hξ₀
  refine ⟨‖ξ₀‖⁻¹, ‖ξ₀‖⁻¹ • ξ₀, inv_ne_zero hn, ?_, hcky.smul ‖ξ₀‖⁻¹⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

/-- **Lemma 2.3 (explicit formula)**: for a strict CKY tensor `T` with
associated vector `ξ` and any orthonormal basis `e`,
`‖ξ‖² = -(1 / (2 (dim L - 1))) ∑_i ⟪[T e_i, e_i], ξ⟫`. -/
theorem IsCKYWith.inner_self_eq_neg_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ L)
    (hdim : 2 ≤ Module.finrank ℝ L) {T : L →ₗ[ℝ] L} {ξ : L} (h : IsCKYWith T ξ) :
    ⟪ξ, ξ⟫ = -(((2 * ((Module.finrank ℝ L : ℝ) - 1))⁻¹) * ∑ i, ⟪⁅T (e i), e i⁆, ξ⟫) := by
  have h1 : ⟪ξ, ξ⟫ = (((Module.finrank ℝ L : ℝ) - 1)⁻¹) *
      ∑ i, ⟪covariantDerivEnd (e i) T (e i), ξ⟫ := by
    rw [← inner_ckyVector_eq_sum e T h.1 ξ, ← h.eq_ckyVector hdim]
  have hterm : ∀ i, ⟪covariantDerivEnd (e i) T (e i), ξ⟫ =
      -(1 / 2 : ℝ) * (⟪⁅e i, ξ⁆, T (e i)⟫ - ⟪⁅ξ, T (e i)⁆, e i⟫ + ⟪⁅T (e i), e i⁆, ξ⟫) := by
    intro i
    rw [covariantDerivEnd_apply, inner_sub_left, h.1, h.apply_eq_zero, inner_zero_right, neg_zero,
      sub_zero]
    have hm := LieAlgebra.inner_metricLeviCivita_add (e i) (T (e i)) ξ
    rw [real_inner_comm (LieAlgebra.metricLeviCivita (e i) ξ) (T (e i)),
      LieAlgebra.inner_metricLeviCivita (e i) ξ (T (e i))] at hm
    linarith
  have hcomm_sum : ∑ i, (⟪⁅e i, ξ⁆, T (e i)⟫ - ⟪⁅ξ, T (e i)⁆, e i⟫) = 0 := by
    classical
    let A : L →ₗ[ℝ] L := LieAlgebra.ad ℝ L ξ
    have htr : LinearMap.trace ℝ L (T.comp A) = LinearMap.trace ℝ L (A.comp T) :=
      LinearMap.trace_mul_comm ℝ T A
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis (T.comp A),
      LinearMap.trace_eq_matrix_trace ℝ e.toBasis (A.comp T)] at htr
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, e.coe_toBasis, LinearMap.comp_apply] at htr
    have hre : ∀ i, ⟪⁅e i, ξ⁆, T (e i)⟫ - ⟪⁅ξ, T (e i)⁆, e i⟫ =
        ⟪e i, T (A (e i))⟫ - ⟪e i, A (T (e i))⟫ := fun i ↦ by
      have ha1 : A (e i) = ⁅ξ, e i⁆ := rfl
      have ha2 : A (T (e i)) = ⁅ξ, T (e i)⁆ := rfl
      rw [ha1, ha2, ← lie_skew ξ (e i), map_neg, inner_neg_right,
        real_inner_comm (T (e i)) ⁅e i, ξ⁆, h.1 (e i) ⁅e i, ξ⁆,
        real_inner_comm (e i) ⁅ξ, T (e i)⁆]
    simp_rw [hre, Finset.sum_sub_distrib]
    linarith
  rw [h1]
  have hsum_eq : ∑ i, ⟪covariantDerivEnd (e i) T (e i), ξ⟫ =
      -(1 / 2 : ℝ) * ∑ i, ⟪⁅T (e i), e i⁆, ξ⟫ := by
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, hcomm_sum, zero_add]
  have hne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ L : ℝ) := by exact_mod_cast hdim
    linarith
  rw [hsum_eq]
  field_simp [hne]

/-- **Lemma 2.3**: if `T` is a strict CKY tensor with associated vector `ξ`
on a metric Lie algebra of dimension `≥ 2`, then `⟪ξ, 𝔤'⟫ ≠ 0`, i.e., there exists `w ∈ 𝔤'` with
`⟪ξ, w⟫ ≠ 0`. -/
theorem IsCKYWith.exists_mem_commutator_inner_ne_zero {T : L →ₗ[ℝ] L} {ξ : L}
    (h : IsCKYWith T ξ) (hξ : ξ ≠ 0) (hdim : 2 ≤ Module.finrank ℝ L) :
    ∃ w ∈ LieAlgebra.derivedSeries ℝ L 1, ⟪ξ, w⟫ ≠ 0 := by
  by_contra hall
  push Not at hall
  let e := stdOrthonormalBasis ℝ L
  have hsum0 : ∑ i, ⟪⁅T (e i), e i⁆, ξ⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [real_inner_comm]
      exact hall ⁅T (e i), e i⁆ (LieSubmodule.lie_mem_lie (by trivial) (by trivial))
  have hnorm := h.inner_self_eq_neg_sum e hdim
  rw [hsum0, mul_zero, neg_zero] at hnorm
  exact hξ (inner_self_eq_zero.mp hnorm)

/-- **Lemma 2.3**, nonzero-tensor form: if `T ≠ 0` is a strict CKY tensor
with associated vector `ξ`, then automatically `2 ≤ dim L` and `⟪ξ, 𝔤'⟫ ≠ 0`. -/
theorem IsCKYWith.exists_mem_commutator_inner_ne_zero_of_ne_zero {T : L →ₗ[ℝ] L} {ξ : L}
    (h : IsCKYWith T ξ) (hξ : ξ ≠ 0) (hT : T ≠ 0) :
    ∃ w ∈ LieAlgebra.derivedSeries ℝ L 1, ⟪ξ, w⟫ ≠ 0 := by
  have hdim : 2 ≤ Module.finrank ℝ L := by
    by_contra hlt
    push Not at hlt
    have hdim1 : Module.finrank ℝ L = 1 := by
      have ⟨k, hk⟩ := h.odd_finrank hξ
      omega
    have hspan : (ℝ ∙ ξ) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hξ, hdim1])
    apply hT
    ext x
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : x ∈ _)
    simp [h.apply_eq_zero]
  exact h.exists_mem_commutator_inner_ne_zero hξ hdim

/-- **Lemma 2.3**, `2`-form version: if `ω` is a strict CKY `2`-form
(`d*ω ≠ 0`), then `⟪ξ_ω, 𝔤'⟫ ≠ 0` where `ξ_ω = ckyVector (endOfTwoForm ω)`. -/
theorem exists_mem_commutator_inner_ne_zero_of_codiffSucc_ne_zero (ω : L [⋀^Fin 2]→L[ℝ] ℝ)
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0) :
    ∃ w ∈ LieAlgebra.derivedSeries ℝ L 1, ⟪ckyVector (endOfTwoForm ω), w⟫ ≠ 0 := by
  have hdim : 2 ≤ Module.finrank ℝ L := by
    by_contra hlt
    push Not at hlt
    have hω0 : ω = 0 := by
      ext v
      have hdep : ¬LinearIndependent ℝ v := fun hli ↦ by
        have hle := hli.fintype_card_le_finrank
        rw [Fintype.card_fin] at hle; omega
      exact ω.toAlternatingMap.map_linearDependent v hdep
    exact hne (by rw [hω0, codiffSucc_zero])
  have hT := isSkewSymmetric_endOfTwoForm ω
  have hckyT : IsCKY (endOfTwoForm ω) := by
    rw [isCKY_iff_mem_ckyFormSubmodule hdim (endOfTwoForm ω) hT, twoFormOfEnd_endOfTwoForm]
    exact hcky
  have hwith : IsCKYWith (endOfTwoForm ω) (ckyVector (endOfTwoForm ω)) :=
    (isCKYWith_iff_eq_ckyVector hdim).mpr ⟨hckyT, rfl⟩
  have hξ : ckyVector (endOfTwoForm ω) ≠ 0 := by
    intro h0
    apply hne
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]
    change codiffSucc 1 ω ![v 0] = 0
    have heq := inner_codiffVector_eq_codiffSucc (endOfTwoForm ω) hT (v 0)
    rw [twoFormOfEnd_endOfTwoForm] at heq
    rw [← heq]
    have h1 : ⟪ckyVector (endOfTwoForm ω), v 0⟫ = 0 := by rw [h0, inner_zero_left]
    rw [ckyVector_def, real_inner_smul_left] at h1
    have hdim_ne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ L : ℝ) := by exact_mod_cast hdim
      linarith
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (inv_ne_zero hdim_ne))
  exact hwith.exists_mem_commutator_inner_ne_zero hξ hdim

end GeneralStructure

/-! ### 4. Sasakian Metric Lie Algebras and Center Dimension Bound (Section 4) -/

/-- A left-invariant *Sasakian structure* `(φ, ξ)` on a finite-dimensional real metric Lie algebra
`L`: `ξ` is a unit vector, `φ` is skew-symmetric with `φ ξ = 0`, `φ² = -id + ⟪ξ, ·⟫ ξ`, and
`(∇_x φ) y = ⟪x, y⟫ ξ - ⟪ξ, y⟫ x`. -/
def IsSasakianStructure {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (φ : L →ₗ[ℝ] L) (ξ : L) : Prop :=
  ‖ξ‖ = 1 ∧ IsSkewSymmetric φ ∧ φ ξ = 0 ∧
    (∀ x : L, φ (φ x) = -x + ⟪ξ, x⟫ • ξ) ∧
    (∀ x y : L, covariantDerivEnd x φ y = ⟪x, y⟫ • ξ - ⟪ξ, y⟫ • x)

/-- A metric Lie algebra admits a Sasakian structure if there exist `(φ, ξ)` satisfying
`IsSasakianStructure φ ξ`. -/
def IsSasakianMetricLieAlgebra (L : Type*) [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L] : Prop :=
  ∃ (φ : L →ₗ[ℝ] L) (ξ : L), IsSasakianStructure φ ξ

section Sasakian

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The canonical endomorphism `φ` of a Sasakian metric Lie algebra is a strict CKY tensor with
associated vector `ξ`. -/
theorem IsSasakianStructure.isCKYWith {φ : L →ₗ[ℝ] L} {ξ : L} (h : IsSasakianStructure φ ξ) :
    IsCKYWith φ ξ := by
  refine ⟨h.2.1, fun x y z ↦ ?_⟩
  rw [h.2.2.2.2 x y, h.2.2.2.2 y x]
  simp only [inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm y x]
  ring

theorem IsSasakianStructure.xi_ne_zero {φ : L →ₗ[ℝ] L} {ξ : L} (h : IsSasakianStructure φ ξ) :
    ξ ≠ 0 := fun h0 ↦ by have := h.1; simp [h0] at this

/-- On a Sasakian metric Lie algebra, `∇_x ξ = -φ x`. -/
theorem IsSasakianStructure.metricLeviCivita_xi {φ : L →ₗ[ℝ] L} {ξ : L}
    (h : IsSasakianStructure φ ξ) (x : L) : LieAlgebra.metricLeviCivita x ξ = -φ x := by
  have h1 := h.2.2.2.2 x ξ
  rw [covariantDerivEnd_apply, h.2.2.1, LieAlgebra.metricLeviCivita_zero_right, zero_sub,
    real_inner_self_eq_norm_sq, h.1, one_pow, one_smul] at h1
  have h2 := congrArg φ h1
  rw [map_neg, h.2.2.2.1, map_sub, map_smul, h.2.2.1, smul_zero, zero_sub] at h2
  have hperp : ⟪ξ, LieAlgebra.metricLeviCivita x ξ⟫ = 0 := by
    have hm := LieAlgebra.inner_metricLeviCivita_add x ξ ξ
    rw [real_inner_comm ξ (LieAlgebra.metricLeviCivita x ξ)] at hm; linarith
  rw [hperp, zero_smul, add_zero, neg_neg] at h2
  exact h2

/-- Contact condition of a Sasakian metric Lie algebra: `⟪ξ, [x, y]⟫ = 2⟪φ x, y⟫`. -/
theorem IsSasakianStructure.inner_xi_lie {φ : L →ₗ[ℝ] L} {ξ : L}
    (h : IsSasakianStructure φ ξ) (x y : L) : ⟪ξ, ⁅x, y⁆⟫ = 2 * ⟪φ x, y⟫ := by
  rw [← LieAlgebra.metricLeviCivita_sub_swap x y, inner_sub_right]
  have hx := LieAlgebra.inner_metricLeviCivita_add x ξ y
  have hy := LieAlgebra.inner_metricLeviCivita_add y ξ x
  rw [h.metricLeviCivita_xi x, inner_neg_left] at hx
  rw [h.metricLeviCivita_xi y, inner_neg_left] at hy
  have hskew := h.2.1 x y
  rw [real_inner_comm (φ y) x] at hskew
  linarith

/-- The center of a Sasakian metric Lie algebra is contained in `ℝ ∙ ξ`. -/
theorem IsSasakianStructure.center_le_span_xi {φ : L →ₗ[ℝ] L} {ξ : L}
    (h : IsSasakianStructure φ ξ) : (LieAlgebra.center ℝ L).toSubmodule ≤ ℝ ∙ ξ := by
  intro z hz
  have hφz : φ z = 0 := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_zero_left]
    have hlie : ⁅z, y⁆ = 0 := by
      have hz' : ∀ x : L, ⁅x, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz
      rw [← lie_skew z y, hz' y, neg_zero]
    have hcon := h.inner_xi_lie z y
    rw [hlie, inner_zero_right] at hcon
    linarith
  have hsq := h.2.2.2.1 z
  rw [hφz, map_zero] at hsq
  have hz_eq : z = ⟪ξ, z⟫ • ξ := by
    have hsub : z - ⟪ξ, z⟫ • ξ = 0 := by
      rw [← neg_eq_zero]
      simpa [sub_eq_add_neg, add_comm] using hsq.symm
    exact sub_eq_zero.mp hsub
  rw [hz_eq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)

/-- Every Sasakian metric Lie algebra has center of dimension at most `1` (Section 4 opening). -/
theorem IsSasakianMetricLieAlgebra.finrank_center_le_one
    (h : IsSasakianMetricLieAlgebra L) : Module.finrank ℝ (LieAlgebra.center ℝ L) ≤ 1 := by
  obtain ⟨φ, ξ, hS⟩ := h
  calc Module.finrank ℝ (LieAlgebra.center ℝ L)
      = Module.finrank ℝ (LieAlgebra.center ℝ L).toSubmodule := rfl
    _ ≤ Module.finrank ℝ (ℝ ∙ ξ) := Submodule.finrank_mono hS.center_le_span_xi
    _ = 1 := finrank_span_singleton hS.xi_ne_zero

/-- Forward transport of `IsSasakianMetricLieAlgebra` along an isometric Lie equivalence. -/
theorem IsIsometricLieEquiv.isSasakianMetricLieAlgebra {L₁ L₂ : Type*}
    [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    {e : L₁ ≃ₗᵢ[ℝ] L₂} (he : IsIsometricLieEquiv e) (h : IsSasakianMetricLieAlgebra L₁) :
    IsSasakianMetricLieAlgebra L₂ := by
  obtain ⟨φ, ξ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨e.toLinearEquiv.conj φ, e ξ, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [e.norm_map]
  · intro x y
    change ⟪e (φ (e.symm x)), y⟫ = -⟪x, e (φ (e.symm y))⟫
    rw [← e.apply_symm_apply y, e.inner_map_map, h2, ← e.inner_map_map, e.apply_symm_apply]
    simp [e.apply_symm_apply]
  · change e (φ (e.symm (e ξ))) = 0
    rw [e.symm_apply_apply, h3, map_zero]
  · intro x
    change e (φ (e.symm (e (φ (e.symm x))))) = -x + ⟪e ξ, x⟫ • e ξ
    rw [e.symm_apply_apply, h4, map_add, map_neg, map_smul, e.apply_symm_apply,
      ← e.apply_symm_apply x, e.inner_map_map, e.apply_symm_apply]
  · intro x y
    obtain ⟨x₁, rfl⟩ := e.surjective x
    obtain ⟨y₁, rfl⟩ := e.surjective y
    have hcov : covariantDerivEnd (e x₁) (e.toLinearEquiv.conj φ) (e y₁) =
        e (covariantDerivEnd x₁ φ y₁) := by
      simp only [covariantDerivEnd_apply]
      change LieAlgebra.metricLeviCivita (e x₁) (e (φ (e.symm (e y₁)))) -
          e (φ (e.symm (LieAlgebra.metricLeviCivita (e x₁) (e y₁)))) =
        e (LieAlgebra.metricLeviCivita x₁ (φ y₁) - φ (LieAlgebra.metricLeviCivita x₁ y₁))
      rw [e.symm_apply_apply, ← he.map_metricLeviCivita, ← he.map_metricLeviCivita,
        e.symm_apply_apply, map_sub]
    rw [hcov, h5 x₁ y₁, map_sub, map_smul, map_smul, e.inner_map_map, e.inner_map_map]

/-- `IsSasakianMetricLieAlgebra` is preserved by isometric Lie isomorphism. -/
theorem IsIsometricLieIsomorphic.isSasakianMetricLieAlgebra_iff {L₁ L₂ : Type*}
    [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    (hiso : IsIsometricLieIsomorphic L₁ L₂) :
    IsSasakianMetricLieAlgebra L₁ ↔ IsSasakianMetricLieAlgebra L₂ := by
  obtain ⟨e, he⟩ := hiso
  exact ⟨he.isSasakianMetricLieAlgebra, he.symm.isSasakianMetricLieAlgebra⟩

end Sasakian

end Papers.arxiv_2012_11054
