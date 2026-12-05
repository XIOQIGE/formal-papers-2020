module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Papers.arxiv_2011_06199.CoveringEngine
public import Papers.arxiv_2011_06199.OmegaKappaOne

/-!
# Homographic $\mathrm{SL}(2,\mathbb{R})$ Reduction for Negative Deformation Parameters

Canonical $\mathrm{SL}(2,\mathbb{R})$ Möbius conjugacy reducing negative deformation parameters
$\kappa < 0$ to $\kappa' = -\kappa > 0$ and $\gamma' = \gamma - 1/\kappa$ for Hideto Nakashima and
Piotr Graczyk, *Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`).

## Main declarations

* `Papers.arxiv_2011_06199.negKappaSL2`, `Papers.arxiv_2011_06199.negKappaMap`,
  `Papers.arxiv_2011_06199.coe_negKappaSL2_smul`,
  `Papers.arxiv_2011_06199.bijective_negKappaSL2_smul`: $\mathrm{SL}(2,\mathbb{R})$ action.
* `Papers.arxiv_2011_06199.mem_domainF_negKappa_iff`,
  `Papers.arxiv_2011_06199.tsallisExp_negKappa`,
  `Papers.arxiv_2011_06199.tsallisFun_negKappa`: analytic conjugacy on $\mathcal{D}(f)$.
* `Papers.arxiv_2011_06199.implicitFOffAxis_negKappa_eq`,
  `Papers.arxiv_2011_06199.omegaDomain_negKappa_eq`,
  `Papers.arxiv_2011_06199.cutSetS_negKappa_eq`,
  `Papers.arxiv_2011_06199.slitComplement_negKappa_eq`: $F$, $\Omega$, and cut correspondence.
* `Papers.arxiv_2011_06199.bijOn_omegaUpper_negKappa_iff`,
  `Papers.arxiv_2011_06199.isMainBranchOn_negKappa_push`,
  `Papers.arxiv_2011_06199.isMainBranchOn_negKappa_pull`,
  `Papers.arxiv_2011_06199.hasMainBranch_negKappa_iff`: main-branch and parameter equivalences.

## Source correspondence

* Section 5 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 2306–2383).
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped MatrixGroups Topology ComplexConjugate UpperHalfPlane

/-! ### Canonical $\mathrm{SL}(2,\mathbb{R})$ Matrix and Fractional Linear Conjugacy -/

/-- Lower-triangular element $\begin{pmatrix} 1 & 0 \\ 1/\kappa & 1 \end{pmatrix}$ of
$\mathrm{SL}(2,\mathbb{R})$ implementing the Möbius conjugacy on the upper half-plane. -/
noncomputable def negKappaSL2 (k : ℝ) (_ : k ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 0], ![1 / k, 1]], by simp [Matrix.det_fin_two]⟩
/-- Underlying $2 \times 2$ real matrix of `negKappaSL2 k hk`. -/
@[simp] theorem coe_negKappaSL2 (k : ℝ) (hk : k ≠ 0) :
    (negKappaSL2 k hk : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![1 / k, 1]] := rfl
/-- In $\mathrm{SL}(2,\mathbb{R})$, the inverse of `negKappaSL2 k hk` is `negKappaSL2 (-k) _`. -/
@[simp] theorem negKappaSL2_inv (k : ℝ) (hk : k ≠ 0) :
    (negKappaSL2 k hk)⁻¹ = negKappaSL2 (-k) (neg_ne_zero.mpr hk) := by
  refine inv_eq_of_mul_eq_one_right ?_; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_negKappaSL2, coe_negKappaSL2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
/-- Explicit $2 \times 2$ matrix entries of `(negKappaSL2 k hk)⁻¹`. -/
theorem coe_negKappaSL2_inv (k : ℝ) (hk : k ≠ 0) :
    (((negKappaSL2 k hk)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1, 0], ![-1 / k, 1]] := by
  rw [negKappaSL2_inv k hk, coe_negKappaSL2, div_neg, neg_div]

/-- Fractional linear map $z \mapsto \frac{z}{1 + z/\kappa}$ conjugating parameter
$(\kappa, \gamma)$ to $(-\kappa, \gamma - 1/\kappa)$. -/
noncomputable def negKappaMap (k : ℝ) (z : ℂ) : ℂ := z / (1 + z / (k : ℂ))
/-- Explicit formula for `negKappaMap k z`. -/
theorem negKappaMap_def (k : ℝ) (z : ℂ) : negKappaMap k z = z / (1 + z / (k : ℂ)) := rfl
/-- `negKappaMap k` fixes the origin. -/
@[simp] theorem negKappaMap_zero (k : ℝ) : negKappaMap k 0 = 0 := by simp [negKappaMap]
/-- On $\mathbb{H}$, the canonical $\mathrm{SL}(2,\mathbb{R})$ action of `negKappaSL2 k hk` agrees
with `negKappaMap k`. -/
theorem coe_negKappaSL2_smul (k : ℝ) (hk : k ≠ 0) (τ : ℍ) :
    ((negKappaSL2 k hk • τ : ℍ) : ℂ) = negKappaMap k (τ : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, negKappaMap_def]
  simp [coe_negKappaSL2]; congr 1; ring
/-- The Möbius action of `negKappaSL2 k hk` on $\mathbb{H}$ is bijective. -/
theorem bijective_negKappaSL2_smul (k : ℝ) (hk : k ≠ 0) :
    Function.Bijective (fun τ : ℍ ↦ negKappaSL2 k hk • τ) := MulAction.bijective (negKappaSL2 k hk)

private lemma sub_div_ne_zero_iff {k : ℝ} (hk : k ≠ 0) (z' : ℂ) :
    (1 + z' / ((-k : ℝ) : ℂ) ≠ 0 ↔ 1 - z' / (k : ℂ) ≠ 0) ∧
      (1 - z' / (k : ℂ) ≠ 0 ↔ z' ≠ (k : ℂ)) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  exact ⟨by rw [Complex.ofReal_neg, div_neg, ← sub_eq_add_neg],
    not_iff_not.mpr ⟨fun h0 ↦ (div_eq_one_iff_eq hkC).mp (sub_eq_zero.mp h0).symm,
      fun h ↦ by rw [h, div_self hkC, sub_self]⟩⟩

/-- For $\kappa \neq 0$ and $1 + z/\kappa \neq 0$, the transformed base satisfies
$1 + \frac{\mathrm{negKappaMap}(k,z)}{-k} = (1 + z/\kappa)^{-1}$ and avoids $\kappa$. -/
theorem one_add_negKappaMap_div {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hw : 1 + z / (k : ℂ) ≠ 0) :
    1 + negKappaMap k z / ((-k : ℝ) : ℂ) = (1 + z / (k : ℂ))⁻¹ ∧ negKappaMap k z ≠ (k : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkz : (k : ℂ) + z ≠ 0 := fun h0 ↦ hw (by
    rw [show 1 + z / (k : ℂ) = ((k : ℂ) + z) / (k : ℂ) by field_simp [hkC], h0, zero_div])
  have hid : 1 + negKappaMap k z / ((-k : ℝ) : ℂ) = (1 + z / (k : ℂ))⁻¹ := by
    rw [negKappaMap_def, Complex.ofReal_neg]; field_simp [hkC, hkz]; ring
  exact ⟨hid, (sub_div_ne_zero_iff hk _).2.mp ((sub_div_ne_zero_iff hk _).1.mp
    (hid ▸ inv_ne_zero hw))⟩
/-- Left-inverse identity `negKappaMap (-k) (negKappaMap k z) = z` for $1 + z/\kappa \neq 0$. -/
theorem negKappaMap_inv_left {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hw : 1 + z / (k : ℂ) ≠ 0) :
    negKappaMap (-k) (negKappaMap k z) = z := by
  rw [negKappaMap_def (-k), (one_add_negKappaMap_div hk hw).1, negKappaMap_def, div_inv_eq_mul,
    div_mul_cancel₀ _ hw]
/-- Right-inverse identity `negKappaMap k (negKappaMap (-k) z') = z'` away from $z' = \kappa$. -/
theorem negKappaMap_inv_right {k : ℝ} (hk : k ≠ 0) {z' : ℂ} (hw' : 1 - z' / (k : ℂ) ≠ 0) :
    negKappaMap k (negKappaMap (-k) z') = z' := by
  simpa [neg_neg] using negKappaMap_inv_left (neg_ne_zero.mpr hk)
    ((sub_div_ne_zero_iff hk z').1.mpr hw')

private lemma add_mul_negKappaMap {k γ : ℝ} (hk : k ≠ 0) {z : ℂ} (hw : 1 + z / (k : ℂ) ≠ 0) :
    1 + ((γ - 1 / k : ℝ) : ℂ) * negKappaMap k z = (1 + (γ : ℂ) * z) / (1 + z / (k : ℂ)) ∧
      negKappaMap k z / (1 + ((γ - 1 / k : ℝ) : ℂ) * negKappaMap k z) =
        z / (1 + (γ : ℂ) * z) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkz : (k : ℂ) + z ≠ 0 := fun h0 ↦ hw (by
    rw [show 1 + z / (k : ℂ) = ((k : ℂ) + z) / (k : ℂ) by field_simp [hkC], h0, zero_div])
  have hden : 1 + ((γ - 1 / k : ℝ) : ℂ) * negKappaMap k z =
      (1 + (γ : ℂ) * z) / (1 + z / (k : ℂ)) := by
    rw [negKappaMap_def]; push_cast; field_simp [hkC, hkz]; ring
  exact ⟨hden, by rw [hden, negKappaMap_def, div_div_div_cancel_right₀ hw]⟩
private lemma inv_mem_slitPlane_iff (w : ℂ) :
    w⁻¹ ∈ Complex.slitPlane ↔ w ∈ Complex.slitPlane := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im]
  exact or_congr (div_pos_iff_of_pos_right hns)
    ⟨fun h h0 ↦ h (by simp [h0]), fun h ↦ div_ne_zero (neg_ne_zero.mpr h) hns.ne'⟩

/-- Domain conjugacy for $\kappa < 0$: $z \in \mathcal{D}(f_{\kappa,\gamma})$ iff
$1 + z/\kappa \neq 0$ and $\mathrm{negKappaMap}(\kappa,z) \in
\mathcal{D}(f_{-\kappa, \gamma - 1/\kappa})$. -/
theorem mem_domainF_negKappa_iff {k : ℝ} (hk : k < 0) (γ : ℝ) (z : ℂ) :
    z ∈ domainF (k : WithTop ℝ) γ ↔
      1 + z / (k : ℂ) ≠ 0 ∧ negKappaMap k z ∈ domainF ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  have hk' : 0 < -k := neg_pos.mpr hk
  have hint_iff : (∃ n : ℤ, k = n) ↔ (∃ m : ℤ, -k = m) :=
    ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩, fun ⟨m, hm⟩ ↦ ⟨-m, by push_cast; linarith⟩⟩
  by_cases hint : ∃ n : ℤ, k = n
  · rw [domainF_of_neg_int hk hint γ, domainF_of_pos_int hk' (hint_iff.mp hint) (γ - 1 / k)]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hγz, hw⟩ ↦ ⟨hw, (add_mul_negKappaMap hk.ne hw).1 ▸ div_ne_zero hγz hw⟩,
      fun ⟨hw, hγz'⟩ ↦ ⟨fun h0 ↦ hγz' (by rw [(add_mul_negKappaMap hk.ne hw).1, h0, zero_div]),
        hw⟩⟩
  · rw [domainF_of_not_int hk.ne hint γ,
      domainF_of_not_int hk'.ne' (mt hint_iff.mpr hint) (γ - 1 / k)]
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hγz, hslit⟩ ↦ ?_, fun ⟨hw, hγz', hslit'⟩ ↦ ?_⟩
    · have hw : 1 + z / (k : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
      exact ⟨hw, (add_mul_negKappaMap hk.ne hw).1 ▸ div_ne_zero hγz hw,
        ((one_add_negKappaMap_div hk.ne hw).1.symm ▸ (inv_mem_slitPlane_iff _).mpr hslit)⟩
    · refine ⟨fun h0 ↦ hγz' (by rw [(add_mul_negKappaMap hk.ne hw).1, h0, zero_div]), ?_⟩
      rwa [← inv_mem_slitPlane_iff, ← (one_add_negKappaMap_div hk.ne hw).1]
/-- Inverse domain conjugacy for $\kappa < 0$ away from $z' = \kappa$. -/
theorem mem_domainF_negKappa_symm_iff {k : ℝ} (hk : k < 0) (γ : ℝ) (z' : ℂ) :
    (z' ∈ domainF ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) ∧ 1 - z' / (k : ℂ) ≠ 0) ↔
      (1 - z' / (k : ℂ) ≠ 0 ∧ negKappaMap (-k) z' ∈ domainF (k : WithTop ℝ) γ) := by
  refine ⟨fun ⟨hz', hw'⟩ ↦ ⟨hw', ?_⟩, fun ⟨hw', hz⟩ ↦ ⟨?_, hw'⟩⟩
  · have hw'' := (sub_div_ne_zero_iff hk.ne z').1.mpr hw'
    have hw_inv : 1 + negKappaMap (-k) z' / (k : ℂ) ≠ 0 := by
      have h := (one_add_negKappaMap_div (neg_ne_zero.mpr hk.ne) hw'').1
      rw [neg_neg] at h; exact h ▸ inv_ne_zero hw''
    rw [mem_domainF_negKappa_iff hk γ, negKappaMap_inv_right hk.ne hw']; exact ⟨hw_inv, hz'⟩
  · rw [← negKappaMap_inv_right hk.ne hw']; exact ((mem_domainF_negKappa_iff hk γ _).mp hz).2

/-- Deformed exponential conjugacy on $\mathcal{D}(f_{\kappa,\gamma})$ for $\kappa < 0$. -/
theorem tsallisExp_negKappa {k : ℝ} (hk : k < 0) {γ : ℝ} {z : ℂ}
    (hz : z ∈ domainF (k : WithTop ℝ) γ) :
    tsallisExp (k : WithTop ℝ) z = tsallisExp ((-k : ℝ) : WithTop ℝ) (negKappaMap k z) := by
  have hw : 1 + z / (k : ℂ) ≠ 0 := ((mem_domainF_negKappa_iff hk γ z).mp hz).1
  rw [tsallisExp_coe, tsallisExp_coe, (one_add_negKappaMap_div hk.ne hw).1]
  by_cases hint : ∃ n : ℤ, k = n
  · obtain ⟨n, rfl⟩ := hint
    rw [Complex.ofReal_intCast, Complex.cpow_intCast,
      show ((-(n : ℝ) : ℝ) : ℂ) = ((-n : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_intCast, zpow_neg, inv_zpow, inv_inv]
  · rw [domainF_of_not_int hk.ne hint γ] at hz
    rw [Complex.cpow_def_of_ne_zero hw, Complex.cpow_def_of_ne_zero (inv_ne_zero hw),
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hz.2), Complex.ofReal_neg, neg_mul_neg]
/-- Generalized Tsallis function conjugacy on $\mathcal{D}(f_{\kappa,\gamma})$ for $\kappa < 0$. -/
theorem tsallisFun_negKappa {k : ℝ} (hk : k < 0) {γ : ℝ} {z : ℂ}
    (hz : z ∈ domainF (k : WithTop ℝ) γ) :
    tsallisFun (k : WithTop ℝ) γ z =
      tsallisFun ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) (negKappaMap k z) := by
  have hw : 1 + z / (k : ℂ) ≠ 0 := ((mem_domainF_negKappa_iff hk γ z).mp hz).1
  rw [tsallisFun_def, tsallisFun_def, (add_mul_negKappaMap hk.ne hw).2, tsallisExp_negKappa hk hz]

/-! ### Transformation of $F$, $\Omega_{\kappa,\gamma}$, $\mathcal{S}$, and Slit Complement -/

private lemma negKappaMap_re_im_normSq {k : ℝ} {z : ℂ} (hw : 1 + z / (k : ℂ) ≠ 0) :
    let N := Complex.normSq (1 + z / (k : ℂ))
    (negKappaMap k z).re = (z.re + Complex.normSq z / k) / N ∧ (negKappaMap k z).im = z.im / N ∧
      Complex.normSq (negKappaMap k z) = Complex.normSq z / N := by
  intro N
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hw).ne'
  have hmul : (1 + z / (k : ℂ)) * (1 + conj z / (k : ℂ)) = (N : ℂ) := by
    rw [show 1 + conj z / (k : ℂ) = conj (1 + z / (k : ℂ)) by simp, Complex.mul_conj]
  have hz' : negKappaMap k z = (z + (Complex.normSq z : ℂ) / (k : ℂ)) / (N : ℂ) := by
    rw [negKappaMap_def, div_eq_div_iff hw hNC, ← hmul]
    linear_combination (1 / (k : ℂ)) * Complex.mul_conj z * (1 + z / (k : ℂ))
  exact ⟨by rw [hz', Complex.div_ofReal_re, Complex.add_re, Complex.div_ofReal_re,
      Complex.ofReal_re],
    by rw [hz', Complex.div_ofReal_im, Complex.add_im, Complex.div_ofReal_im, Complex.ofReal_im,
      zero_div, add_zero],
    by rw [negKappaMap_def, map_div₀]⟩
private lemma mul_argShift_negKappa_offAxis {k : ℝ} (hk : k ≠ 0) {z : ℂ} (him : z.im ≠ 0) :
    (-k) * argShift (-k) (negKappaMap k z).re (negKappaMap k z).im =
      k * argShift k z.re z.im := by
  let w : ℂ := 1 + z / (k : ℂ)
  have hw_im : w.im ≠ 0 := (show w.im = z.im / k by simp [w, Complex.div_ofReal_im]) ▸
    div_ne_zero him hk
  have hw : w ≠ 0 := fun h0 ↦ hw_im (by simp [h0])
  have hw_eq : 1 + ((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (k : ℂ) = w := by
    simp [w, Complex.re_add_im]
  have hw'_eq : 1 + (((negKappaMap k z).re : ℂ) + ((negKappaMap k z).im : ℂ) * Complex.I) /
      ((-k : ℝ) : ℂ) = w⁻¹ := Complex.re_add_im _ ▸ (one_add_negKappaMap_div hk hw).1
  rw [argShift_def, argShift_def, hw_eq, hw'_eq, Complex.arg_inv]
  simp [Complex.slitPlane_arg_ne_pi (Or.inr hw_im)]
/-- Off the real axis ($\mathrm{Im}\,z \neq 0$) for $\kappa \neq 0$, nonvanishing of the sine
denominator in $F$ is preserved by `negKappaMap k`. -/
theorem implicitFAngleValid_negKappa_iff {k : ℝ} (hk : k ≠ 0) {z : ℂ} (him : z.im ≠ 0) :
    implicitFAngleValid (k : WithTop ℝ) z.re z.im ↔
      implicitFAngleValid ((-k : ℝ) : WithTop ℝ) (negKappaMap k z).re (negKappaMap k z).im := by
  rw [implicitFAngleValid_coe, implicitFAngleValid_coe, mul_argShift_negKappa_offAxis hk him]

/-- Off the real axis ($\mathrm{Im}\,z \neq 0$) for $\kappa \neq 0$, the implicit boundary
function satisfies $F_{\kappa,\gamma}(x,y) = \|1 + z/\kappa\|^2
F_{-\kappa, \gamma - 1/\kappa}(x', y')$. -/
theorem implicitFOffAxis_negKappa_eq {k : ℝ} (hk : k ≠ 0) (γ : ℝ) {z : ℂ} (him : z.im ≠ 0) :
    implicitFOffAxis (k : WithTop ℝ) γ z.re z.im =
      ‖1 + z / (k : ℂ)‖ ^ 2 * implicitFOffAxis ((-k : ℝ) : WithTop ℝ) (γ - 1 / k)
        (negKappaMap k z).re (negKappaMap k z).im := by
  have hw_im : (1 + z / (k : ℂ)).im ≠ 0 := by
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.div_ofReal_im]; exact div_ne_zero him hk
  have hw : 1 + z / (k : ℂ) ≠ 0 := fun h0 ↦ hw_im (by simp [h0])
  obtain ⟨hre', him', hns'⟩ := negKappaMap_re_im_normSq hw
  let N := Complex.normSq (1 + z / (k : ℂ))
  have hN : N ≠ 0 := (Complex.normSq_pos.mpr hw).ne'
  have hN_eq : Complex.normSq (1 + z / (k : ℂ)) = N := rfl
  have hsq : ∀ u : ℂ, u.re ^ 2 + u.im ^ 2 = Complex.normSq u := fun u ↦ by
    rw [Complex.normSq_apply]; ring
  rw [Complex.sq_norm, implicitFOffAxis_coe, implicitFOffAxis_coe,
    mul_argShift_negKappa_offAxis hk him,
    show z.re + γ * z.re ^ 2 + γ * z.im ^ 2 = z.re + γ * Complex.normSq z by rw [← hsq]; ring,
    show (negKappaMap k z).re + (γ - 1 / k) * (negKappaMap k z).re ^ 2 +
        (γ - 1 / k) * (negKappaMap k z).im ^ 2 =
        (negKappaMap k z).re + (γ - 1 / k) * Complex.normSq (negKappaMap k z) by rw [← hsq]; ring,
    hre', him', hns', hN_eq]
  field_simp [hN, hk]; ring

private lemma hasPositiveF_ofReal_int_iff {n : ℤ} (hn : n ≠ 0) (γ x : ℝ)
    (hx : 1 + x / (n : ℝ) ≠ 0) :
    HasPositiveF ((n : ℝ) : WithTop ℝ) γ (x : ℂ) ↔
      0 < γ * x ^ 2 + (1 + 1 / (n : ℝ)) * x + 1 := by
  have hk : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · let x' : ℝ := -2 * (n : ℝ) - x
    have hx' : 0 < 1 + x' / (n : ℝ) := by
      have hid : 1 + x' / (n : ℝ) = -(1 + x / (n : ℝ)) := by dsimp [x']; field_simp [hk]; ring
      linarith
    have hcot_eq : ∀ y : ℝ, y ≠ 0 →
        (implicitFAngleValid ((n : ℝ) : WithTop ℝ) x y ↔
          implicitFAngleValid ((n : ℝ) : WithTop ℝ) x' y) ∧
        implicitFOffAxis ((n : ℝ) : WithTop ℝ) γ x y =
          (x + γ * x ^ 2 + γ * y ^ 2) + (x' + γ * x' ^ 2 + γ * y ^ 2) -
            implicitFOffAxis ((n : ℝ) : WithTop ℝ) γ x' y := by
      intro y hy
      let w : ℂ := 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / ((n : ℝ) : ℂ)
      let w' : ℂ := 1 + ((x' : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) / ((n : ℝ) : ℂ)
      have hw_eq : w = -w' := by
        dsimp [w, w', x']; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk]; ring
      have hw'_im : w'.im ≠ 0 := (show w'.im = -y / (n : ℝ) by simp [w']) ▸
        div_ne_zero (neg_ne_zero.mpr hy) hk
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℝ) * w.arg = (n : ℝ) * w'.arg + (m : ℝ) * Real.pi := by
        rcases lt_or_gt_of_ne hw'_im with him_neg | him_pos
        · exact ⟨n, by rw [hw_eq, Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg]; ring⟩
        · exact ⟨-n, by
            rw [hw_eq, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos]; push_cast; ring⟩
      have hsign : ((-1 : ℝ) ^ m) ≠ 0 := zpow_ne_zero m (by norm_num)
      have hvalid : implicitFAngleValid ((n : ℝ) : WithTop ℝ) x y ↔
          implicitFAngleValid ((n : ℝ) : WithTop ℝ) x' (-y) := by
        rw [implicitFAngleValid_coe, implicitFAngleValid_coe, argShift_def, argShift_def,
          show 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / _ = w from rfl,
          show 1 + ((x' : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) / _ = w' from rfl, hm,
          Real.sin_add_int_mul_pi]
        exact ⟨right_ne_zero_of_mul, mul_ne_zero hsign⟩
      rw [implicitFAngleValid_neg_y] at hvalid
      have hcot : Real.cos ((n : ℝ) * argShift (n : ℝ) x y) /
          Real.sin ((n : ℝ) * argShift (n : ℝ) x y) =
          Real.cos ((n : ℝ) * argShift (n : ℝ) x' (-y)) /
            Real.sin ((n : ℝ) * argShift (n : ℝ) x' (-y)) := by
        rw [argShift_def, argShift_def,
          show 1 + ((x : ℂ) + (y : ℂ) * Complex.I) / _ = w from rfl,
          show 1 + ((x' : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) / _ = w' from rfl, hm,
          Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
        exact mul_div_mul_left _ _ hsign
      exact ⟨hvalid, by
        rw [← implicitFOffAxis_neg_y ((n : ℝ) : WithTop ℝ) γ x' y, implicitFOffAxis_coe,
          implicitFOffAxis_coe, hcot]; ring⟩
    have hpos₀ : HasPositiveF ((n : ℝ) : WithTop ℝ) ((1 + 1 / (n : ℝ)) ^ 2 + 1) (x' : ℂ) :=
      (hasPositiveF_ofReal_coe_iff hk hx').mpr
        (by nlinarith [sq_nonneg ((1 + 1 / (n : ℝ)) * x' + 1 / 2), sq_nonneg x'])
    have hang : ∀ᶠ y in 𝓝[≠] (0 : ℝ), implicitFAngleValid ((n : ℝ) : WithTop ℝ) x y := by
      have hang' := ((hasPositiveF_def _ _ _).mp hpos₀).elim
        (fun ⟨him, _⟩ ↦ absurd (Complex.ofReal_im x') him) (fun ⟨_, ha, _⟩ ↦ ha)
      filter_upwards [eventually_mem_nhdsWithin, hang'] with y hy ha using (hcot_eq y hy).1.mpr ha
    have hpoly : Tendsto
        (fun y : ℝ ↦ (x + γ * x ^ 2 + γ * y ^ 2) + (x' + γ * x' ^ 2 + γ * y ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((x + γ * x ^ 2) + (x' + γ * x' ^ 2))) := by
      have hc : Continuous
          fun y : ℝ ↦ (x + γ * x ^ 2 + γ * y ^ 2) + (x' + γ * x' ^ 2 + γ * y ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun y : ℝ ↦ implicitFOffAxis ((n : ℝ) : WithTop ℝ) γ x y)
        (𝓝[≠] (0 : ℝ)) (𝓝 (γ * x ^ 2 + (1 + 1 / (n : ℝ)) * x + 1)) := by
      have hsub := hpoly.sub (tendsto_implicitFOffAxis_coe (γ := γ) hk hx')
      rw [show ((x + γ * x ^ 2) + (x' + γ * x' ^ 2)) -
          (γ * x' ^ 2 + (1 + 1 / (n : ℝ)) * x' + 1) =
          γ * x ^ 2 + (1 + 1 / (n : ℝ)) * x + 1 by dsimp [x']; field_simp [hk]; ring] at hsub
      exact hsub.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ ((hcot_eq y hy).2).symm)
    rw [hasPositiveF_def]
    refine ⟨fun h ↦ h.elim (fun ⟨him, _⟩ ↦ absurd (Complex.ofReal_im x) him)
      fun ⟨_, _, _, hL, hL_tend⟩ ↦ tendsto_nhds_unique hL_tend htend ▸ hL,
      fun hpos_lim ↦ Or.inr ⟨Complex.ofReal_im x, hang, _, hpos_lim, htend⟩⟩
  · exact hasPositiveF_ofReal_coe_iff hk hpos

/-- Positivity $F(x,y) > 0$ at $z \in \mathcal{D}(f_{\kappa,\gamma})$ for $\kappa < 0$ is
equivalent to positivity at $\mathrm{negKappaMap}(\kappa,z)$. -/
theorem hasPositiveF_negKappa_iff {k : ℝ} (hk : k < 0) {γ : ℝ} {z : ℂ}
    (hz : z ∈ domainF (k : WithTop ℝ) γ) :
    HasPositiveF (k : WithTop ℝ) γ z ↔
      HasPositiveF ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) (negKappaMap k z) := by
  have hw : 1 + z / (k : ℂ) ≠ 0 := ((mem_domainF_negKappa_iff hk γ z).mp hz).1
  by_cases him : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = (x : ℂ) :=
      ⟨z.re, (Complex.re_add_im z).symm.trans (by simp [him])⟩
    have hwx : 1 + x / k ≠ 0 := fun h0 ↦ hw (by exact_mod_cast h0)
    have hkx : k + x ≠ 0 := fun h0 ↦ hwx (by
      rw [show 1 + x / k = (k + x) / k by field_simp [hk.ne], h0, zero_div])
    let x' : ℝ := x / (1 + x / k)
    have hz'_eq : negKappaMap k (x : ℂ) = (x' : ℂ) := by
      rw [negKappaMap_def]; dsimp [x']; push_cast; rfl
    have hwx' : 1 + x' / (-k) = (1 + x / k)⁻¹ := by dsimp [x']; field_simp [hk.ne, hkx]; ring
    have hquad_iff : 0 < γ * x ^ 2 + (1 + 1 / k) * x + 1 ↔
        0 < (γ - 1 / k) * x' ^ 2 + (1 + 1 / (-k)) * x' + 1 := by
      have hid : γ * x ^ 2 + (1 + 1 / k) * x + 1 =
          (1 + x / k) ^ 2 * ((γ - 1 / k) * x' ^ 2 + (1 + 1 / (-k)) * x' + 1) := by
        dsimp [x']; field_simp [hk.ne, hkx]; ring
      exact hid ▸ mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hwx)
    rw [hz'_eq]
    by_cases hint : ∃ n : ℤ, k = n
    · obtain ⟨n, rfl⟩ := hint
      have hn : n ≠ 0 := by exact_mod_cast hk.ne
      have hneg_cast : ((-n : ℤ) : ℝ) = -(n : ℝ) := Int.cast_neg n
      rw [hasPositiveF_ofReal_int_iff hn γ x hwx, ← hneg_cast,
        hasPositiveF_ofReal_int_iff (neg_ne_zero.mpr hn) (γ - 1 / (n : ℝ)) x'
          (by rw [hneg_cast, hwx']; exact inv_ne_zero hwx), hneg_cast]
      exact hquad_iff
    · rw [domainF_of_not_int hk.ne hint γ] at hz
      have hwxC : 1 + (x : ℂ) / (k : ℂ) = ((1 + x / k : ℝ) : ℂ) := by push_cast; rfl
      have hpos_x : 0 < 1 + x / k := by
        rcases Complex.mem_slitPlane_iff.mp (hwxC ▸ hz.2) with hre | him0
        · simpa using hre
        · simp at him0
      rw [hasPositiveF_ofReal_coe_iff hk.ne hpos_x,
        hasPositiveF_ofReal_coe_iff (neg_ne_zero.mpr hk.ne) (hwx' ▸ inv_pos.mpr hpos_x)]
      exact hquad_iff
  · have him' : (negKappaMap k z).im ≠ 0 := (negKappaMap_re_im_normSq hw).2.1 ▸
      div_ne_zero him (Complex.normSq_pos.mpr hw).ne'
    have hnorm_pos : 0 < ‖1 + z / (k : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [hasPositiveF_def, hasPositiveF_def]
    simp only [him, him', false_and, or_false, implicitFAngleValid_negKappa_iff hk.ne him,
      implicitFOffAxis_negKappa_eq hk.ne γ him, mul_pos_iff_of_pos_left hnorm_pos]
    exact ⟨fun h ↦ ⟨him', h.2⟩, fun h ↦ ⟨him, h.2⟩⟩
private lemma continuousAt_negKappaMap {k : ℝ} {z : ℂ} (hw : 1 + z / (k : ℂ) ≠ 0) :
    ContinuousAt (negKappaMap k) z :=
  continuousAt_id.div (continuousAt_const.add (continuousAt_id.div_const _)) hw
/-- Open-positivity conjugacy for $\kappa < 0$ on `omegaPosSet`. -/
theorem mem_omegaPosSet_negKappa_iff {k : ℝ} (hk : k < 0) (γ : ℝ) (z : ℂ) :
    z ∈ omegaPosSet (k : WithTop ℝ) γ ↔
      1 + z / (k : ℂ) ≠ 0 ∧ negKappaMap k z ∈ omegaPosSet ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  have hU₁ : IsOpen {w : ℂ | 1 + w / (k : ℂ) ≠ 0} :=
    isOpen_ne_fun (continuous_const.add (continuous_id.div_const _)) continuous_const
  have hU₂ : IsOpen {w' : ℂ | 1 - w' / (k : ℂ) ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_id.div_const _)) continuous_const
  rw [omegaPosSet_def, omegaPosSet_def, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
  refine ⟨fun hA₁ ↦ ?_, fun ⟨hw, hA₂⟩ ↦ ?_⟩
  · have hzA₁ := mem_of_mem_nhds hA₁
    have hw : 1 + z / (k : ℂ) ≠ 0 := ((mem_domainF_negKappa_iff hk γ z).mp hzA₁.1).1
    have hw'' : 1 + negKappaMap k z / ((-k : ℝ) : ℂ) ≠ 0 :=
      (one_add_negKappaMap_div hk.ne hw).1 ▸ inv_ne_zero hw
    have hw' : 1 - negKappaMap k z / (k : ℂ) ≠ 0 := (sub_div_ne_zero_iff hk.ne _).1.mp hw''
    have htend : Tendsto (negKappaMap (-k)) (𝓝 (negKappaMap k z)) (𝓝 z) := by
      simpa [negKappaMap_inv_left hk.ne hw] using (continuousAt_negKappaMap hw'').tendsto
    refine ⟨hw, ?_⟩
    filter_upwards [hU₂.mem_nhds hw', htend.eventually hA₁] with w' hw'U hw'A
    refine ⟨((mem_domainF_negKappa_symm_iff hk γ w').mpr ⟨hw'U, hw'A.1⟩).1, ?_⟩
    have hpos := (hasPositiveF_negKappa_iff hk hw'A.1).mp hw'A.2
    rwa [negKappaMap_inv_right hk.ne hw'U] at hpos
  · filter_upwards [hU₁.mem_nhds hw, (continuousAt_negKappaMap hw).tendsto.eventually hA₂]
      with w hwU hwA₂
    have hdom := (mem_domainF_negKappa_iff hk γ w).mpr ⟨hwU, hwA₂.1⟩
    exact ⟨hdom, (hasPositiveF_negKappa_iff hk hdom).mpr hwA₂.2⟩

private lemma isConnected_punctured_ball (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball p r \ {p}) := by
  let ψ : ℝ × ℝ → ℂ := fun q ↦ p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)
  have hcont : Continuous ψ := by fun_prop
  have himg : ψ '' (Ioo 0 r ×ˢ Set.univ) = Metric.ball p r \ {p} := by
    ext z
    simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, Set.mem_sdiff, Metric.mem_ball,
      mem_singleton_iff, dist_eq_norm]
    refine ⟨fun ⟨⟨t, θ⟩, ⟨ht0, htr⟩, hz⟩ ↦ ?_, fun ⟨hzr, hzp⟩ ↦ ?_⟩
    · rw [← hz]
      have hnorm : ‖p + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - p‖ = t := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by dsimp [ψ]; rw [hnorm]; exact htr,
        fun h0 ↦ ht0.ne' (by dsimp [ψ] at h0; rw [← hnorm, h0, sub_self, norm_zero])⟩
    · exact ⟨⟨‖z - p‖, (z - p).arg⟩, ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hzp), hzr⟩,
        by simp [ψ, Complex.norm_mul_exp_arg_mul_I]⟩
  exact himg ▸ ((isConnected_Ioo hr).prod isConnected_univ).image ψ hcont.continuousOn
private lemma isPreconnected_sdiff_singleton_of_isOpen {U : Set ℂ} (hU : IsOpen U)
    (hpre : IsPreconnected U) (p : ℂ) : IsPreconnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
    let B := Metric.ball p r \ {p}
    have hB_conn : IsConnected B := isConnected_punctured_ball p hr
    have hB_sub : B ⊆ U \ {p} := sdiff_subset_sdiff_left hball
    have haux : ∀ {a b : Set ℂ}, IsOpen a → IsOpen b → U \ {p} ⊆ a ∪ b →
        U \ {p} ∩ (a ∩ b) = ∅ → B ⊆ a → U \ {p} ⊆ a := by
      intro a b ha hb hcov hdisj hBa
      have hp_not_b : p ∉ b := fun hpb ↦ by
        obtain ⟨δ, hδ, hb_ball⟩ := Metric.isOpen_iff.mp hb p hpb
        let ε := min (r / 2) (δ / 2)
        have hε : 0 < ε := lt_min (half_pos hr) (half_pos hδ)
        let w : ℂ := p + (ε : ℂ)
        have hnorm : ‖w - p‖ = ε := by simp [w, Complex.norm_real, Real.norm_of_nonneg hε.le]
        have hw_r : ε < r := lt_of_le_of_lt (min_le_left (r / 2) (δ / 2)) (half_lt_self hr)
        have hw_d : ε < δ := lt_of_le_of_lt (min_le_right (r / 2) (δ / 2)) (half_lt_self hδ)
        have hwB : w ∈ B := ⟨by rw [Metric.mem_ball, dist_eq_norm, hnorm]; exact hw_r,
          fun h0 ↦ hε.ne' (by rw [← hnorm, h0, sub_self, norm_zero])⟩
        have hwb : w ∈ b := hb_ball (by rw [Metric.mem_ball, dist_eq_norm, hnorm]; exact hw_d)
        exact (eq_empty_iff_forall_notMem.mp hdisj) w ⟨hB_sub hwB, hBa hwB, hwb⟩
      have hcov' : U ⊆ (a ∪ Metric.ball p r) ∪ b := fun z hz ↦
        (eq_or_ne z p).elim (fun h ↦ h ▸ Or.inl (Or.inr (Metric.mem_ball_self hr)))
          fun hzp ↦ (hcov ⟨hz, hzp⟩).imp Or.inl id
      have hdisj' : U ∩ ((a ∪ Metric.ball p r) ∩ b) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z ⟨hzU, hzab, hzb⟩ ↦
          (eq_or_ne z p).elim (fun h ↦ hp_not_b (h ▸ hzb)) fun hzp ↦
            hzab.elim (fun hza ↦ (eq_empty_iff_forall_notMem.mp hdisj) z ⟨⟨hzU, hzp⟩, hza, hzb⟩)
              fun hzball ↦
                (eq_empty_iff_forall_notMem.mp hdisj) z ⟨⟨hzU, hzp⟩, hBa ⟨hzball, hzp⟩, hzb⟩
      exact (isPreconnected_iff_subset_of_disjoint.mp hpre _ _ (ha.union Metric.isOpen_ball) hb
        hcov' hdisj').elim
        (fun hUa' z hz ↦ (hUa' hz.1).elim id fun hzball ↦ hBa ⟨hzball, hz.2⟩)
        fun hUb ↦ absurd (hUb hp) hp_not_b
    rw [isPreconnected_iff_subset_of_disjoint]; intro u v hu hv hcov hdisj
    exact (isPreconnected_iff_subset_of_disjoint.mp hB_conn.isPreconnected u v hu hv
      (hB_sub.trans hcov)
      (subset_empty_iff.mp ((inter_subset_inter_left _ hB_sub).trans hdisj.subset))).imp
      (haux hu hv hcov hdisj)
      fun hBv ↦ haux hv hu (union_comm u v ▸ hcov) (inter_comm u v ▸ hdisj) hBv
  · rwa [sdiff_eq_left.mpr (disjoint_singleton_right.mpr hp)]
private lemma connectedComponentIn_sdiff_singleton {V : Set ℂ} (hV : IsOpen V) {p : ℂ}
    (hp0 : p ≠ 0) : connectedComponentIn (V \ {p}) 0 = connectedComponentIn V 0 \ {p} := by
  by_cases h0 : (0 : ℂ) ∈ V
  · have h0p : (0 : ℂ) ∈ V \ {p} := ⟨h0, hp0.symm⟩
    have h0c : (0 : ℂ) ∈ connectedComponentIn V 0 \ {p} := ⟨mem_connectedComponentIn h0, hp0.symm⟩
    exact Subset.antisymm
      (fun z hz ↦ ⟨isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn h0p) ((connectedComponentIn_subset _ _).trans sdiff_subset) hz,
        ((connectedComponentIn_subset _ _) hz).2⟩)
      ((isPreconnected_sdiff_singleton_of_isOpen hV.connectedComponentIn
        isPreconnected_connectedComponentIn p).subset_connectedComponentIn h0c
        (sdiff_subset_sdiff_left (connectedComponentIn_subset V 0)))
  · have h0p : (0 : ℂ) ∉ V \ {p} := fun h ↦ h0 h.1
    rw [connectedComponentIn_eq_empty h0, connectedComponentIn_eq_empty h0p, empty_sdiff]

/-- For $\kappa < 0$, `negKappaMap k` maps $\Omega_{\kappa,\gamma}$ onto
$\Omega_{-\kappa, \gamma - 1/\kappa} \setminus \{\kappa\}$. -/
theorem omegaDomain_negKappa_eq {k : ℝ} (hk : k < 0) (γ : ℝ) :
    negKappaMap k '' omegaDomain (k : WithTop ℝ) γ =
      omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) \ {(k : ℂ)} := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne
  have hopen_pos' : IsOpen (omegaPosSet ((-k : ℝ) : WithTop ℝ) (γ - 1 / k)) :=
    omegaPosSet_def ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) ▸ isOpen_interior
  rw [omegaDomain_def, omegaDomain_def, ← connectedComponentIn_sdiff_singleton hopen_pos' hkC]
  have h0_pos : (0 : ℂ) ∈ omegaPosSet (k : WithTop ℝ) γ :=
    zero_mem_omegaPosSet (WithTop.coe_ne_zero.mpr hk.ne) γ
  have h0_pos' : (0 : ℂ) ∈ omegaPosSet ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) \ {(k : ℂ)} :=
    ⟨zero_mem_omegaPosSet (WithTop.coe_ne_zero.mpr (neg_ne_zero.mpr hk.ne)) _, hkC.symm⟩
  apply Subset.antisymm
  · have hcont : ContinuousOn (negKappaMap k)
        (connectedComponentIn (omegaPosSet (k : WithTop ℝ) γ) 0) :=
      fun z hz ↦ (continuousAt_negKappaMap (((mem_omegaPosSet_negKappa_iff hk γ z).mp
        (connectedComponentIn_subset _ _ hz)).1)).continuousWithinAt
    refine (isPreconnected_connectedComponentIn.image _ hcont).subset_connectedComponentIn
      ⟨0, mem_connectedComponentIn h0_pos, negKappaMap_zero k⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hw, hz'⟩ :=
      (mem_omegaPosSet_negKappa_iff hk γ z).mp (connectedComponentIn_subset _ _ hz)
    exact ⟨hz', (one_add_negKappaMap_div hk.ne hw).2⟩
  · let C' := connectedComponentIn (omegaPosSet ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) \ {(k : ℂ)}) 0
    have hw'_ne : ∀ z' ∈ C', 1 - z' / (k : ℂ) ≠ 0 := fun z' hz' ↦
      (sub_div_ne_zero_iff hk.ne z').2.mpr ((connectedComponentIn_subset _ _) hz').2
    have hcont' : ContinuousOn (negKappaMap (-k)) C' := fun z' hz' ↦
      (continuousAt_negKappaMap
        ((sub_div_ne_zero_iff hk.ne z').1.mpr (hw'_ne z' hz'))).continuousWithinAt
    have hsub' : negKappaMap (-k) '' C' ⊆ omegaPosSet (k : WithTop ℝ) γ := by
      rintro _ ⟨z', hz', rfl⟩
      have hw'' := (sub_div_ne_zero_iff hk.ne z').1.mpr (hw'_ne z' hz')
      have hw_inv : 1 + negKappaMap (-k) z' / (k : ℂ) ≠ 0 := by
        have h := (one_add_negKappaMap_div (neg_ne_zero.mpr hk.ne) hw'').1
        rw [neg_neg] at h; exact h ▸ inv_ne_zero hw''
      rw [mem_omegaPosSet_negKappa_iff hk γ, negKappaMap_inv_right hk.ne (hw'_ne z' hz')]
      exact ⟨hw_inv, (connectedComponentIn_subset _ _ hz').1⟩
    have hC'_sub :=
      (isPreconnected_connectedComponentIn.image _ hcont').subset_connectedComponentIn
        ⟨0, mem_connectedComponentIn h0_pos', negKappaMap_zero (-k)⟩ hsub'
    exact fun z' hz' ↦ ⟨negKappaMap (-k) z', hC'_sub ⟨z', hz', rfl⟩,
      negKappaMap_inv_right hk.ne (hw'_ne z' hz')⟩
/-- Pointwise conjugacy of $\Omega_{\kappa,\gamma}$ for $\kappa < 0$. -/
theorem mem_omegaDomain_negKappa_iff {k : ℝ} (hk : k < 0) (γ : ℝ) (z : ℂ) :
    z ∈ omegaDomain (k : WithTop ℝ) γ ↔
      1 + z / (k : ℂ) ≠ 0 ∧ negKappaMap k z ∈ omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  refine ⟨fun hz ↦ ?_, fun ⟨hw, hz'⟩ ↦ ?_⟩
  · have hw := ((mem_domainF_negKappa_iff hk γ z).mp (omegaDomain_subset_domainF _ _ hz)).1
    have hmem : negKappaMap k z ∈ negKappaMap k '' omegaDomain (k : WithTop ℝ) γ := ⟨z, hz, rfl⟩
    rw [omegaDomain_negKappa_eq hk γ] at hmem; exact ⟨hw, hmem.1⟩
  · have hmem : negKappaMap k z ∈ omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) \ {(k : ℂ)} :=
      ⟨hz', (one_add_negKappaMap_div hk.ne hw).2⟩
    rw [← omegaDomain_negKappa_eq hk γ] at hmem; obtain ⟨w, hw_dom, hwz⟩ := hmem
    have hw_ne := ((mem_domainF_negKappa_iff hk γ w).mp (omegaDomain_subset_domainF _ _ hw_dom)).1
    exact ((negKappaMap_inv_left hk.ne hw_ne).symm.trans
      ((congr_arg (negKappaMap (-k)) hwz).trans (negKappaMap_inv_left hk.ne hw))) ▸ hw_dom
/-- For $\kappa < 0$, the real branch cut $\mathcal{S}$ of $(\kappa,\gamma)$ coincides identically
with that of $(-\kappa, \gamma - 1/\kappa)$. -/
theorem cutSetS_negKappa_eq {k : ℝ} (hk : k < 0) (γ : ℝ) :
    cutSetS (k : WithTop ℝ) γ = cutSetS ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  ext y; rw [mem_cutSetS_iff, mem_cutSetS_iff]
  refine not_iff_not.mpr ⟨fun ⟨x, hx, hfx⟩ ↦ ?_, fun ⟨x', hx', hfx'⟩ ↦ ?_⟩
  · obtain ⟨_, hx'⟩ := (mem_omegaDomain_negKappa_iff hk γ (x : ℂ)).mp hx
    let x' : ℝ := x / (1 + x / k)
    have hcast : ((x' : ℝ) : ℂ) = negKappaMap k (x : ℂ) := by
      rw [negKappaMap_def]; dsimp [x']; push_cast; rfl
    exact ⟨x', hcast ▸ hx', by
      rw [hcast, ← tsallisFun_negKappa hk (omegaDomain_subset_domainF _ _ hx), hfx]⟩
  · rcases eq_or_ne x' k with hxk | hne
    · rw [hxk] at hfx'
      have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne
      have hk'_ne : ((-k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hk.ne)
      have hbase : 1 + (k : ℂ) / ((-k : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_neg, div_neg, div_self hkC, add_neg_cancel]
      have hy0 : (y : ℂ) = 0 := hfx'.symm.trans
        (by rw [tsallisFun_coe, hbase, Complex.zero_cpow hk'_ne, mul_zero])
      exact ⟨0, by simpa using zero_mem_omegaDomain (WithTop.coe_ne_zero.mpr hk.ne) γ,
        by simp [hy0]⟩
    · have hw'C : 1 - (x' : ℂ) / (k : ℂ) ≠ 0 :=
        (sub_div_ne_zero_iff hk.ne (x' : ℂ)).2.mpr (by exact_mod_cast hne)
      have hw' : 1 - x' / k ≠ 0 := fun h0 ↦ hw'C (by exact_mod_cast h0)
      have hkx' : k - x' ≠ 0 := fun h0 ↦ hw' (by
        rw [show 1 - x' / k = (k - x') / k by field_simp [hk.ne], h0, zero_div])
      let x : ℝ := x' / (1 - x' / k)
      have hcast : ((x : ℝ) : ℂ) = negKappaMap (-k) (x' : ℂ) := by
        rw [negKappaMap_def]; dsimp [x]; push_cast; ring
      have hw_inv : 1 + (x : ℂ) / (k : ℂ) ≠ 0 := by
        have hwx : 1 + x / k = (1 - x' / k)⁻¹ := by dsimp [x]; field_simp [hk.ne, hkx']; ring
        exact_mod_cast (hwx ▸ inv_ne_zero hw')
      have hx_dom : (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ :=
        (mem_omegaDomain_negKappa_iff hk γ _).mpr
          ⟨hw_inv, by rwa [hcast, negKappaMap_inv_right hk.ne hw'C]⟩
      exact ⟨x, hx_dom, by
        rw [tsallisFun_negKappa hk (omegaDomain_subset_domainF _ _ hx_dom), hcast,
          negKappaMap_inv_right hk.ne hw'C, hfx']⟩
/-- For $\kappa < 0$, the slit complement $\mathbb{C} \setminus \overline{\mathcal{S}}$ agrees for
$(\kappa,\gamma)$ and $(-\kappa, \gamma - 1/\kappa)$. -/
theorem slitComplement_negKappa_eq {k : ℝ} (hk : k < 0) (γ : ℝ) :
    slitComplement (k : WithTop ℝ) γ = slitComplement ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  rw [slitComplement_def, slitComplement_def, cutSetS_negKappa_eq hk γ]

/-! ### Equivalence of Upper-Half-Plane Bijectivity, Main Branch, and Parameter Bounds -/

/-- For $\kappa < 0$, `negKappaMap k` maps $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ bijectively
onto $\Omega_{-\kappa, \gamma - 1/\kappa} \cap \mathbb{C}^+$. -/
theorem bijOn_negKappaMap_omegaUpper {k : ℝ} (hk : k < 0) (γ : ℝ) :
    Set.BijOn (negKappaMap k) (omegaUpper (k : WithTop ℝ) γ)
      (omegaUpper ((-k : ℝ) : WithTop ℝ) (γ - 1 / k)) := by
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ h12 ↦ ?_, fun z' hz' ↦ ?_⟩
  · obtain ⟨hw, hdom'⟩ := (mem_omegaDomain_negKappa_iff hk γ z).mp hz.1
    exact ⟨hdom', (negKappaMap_re_im_normSq hw).2.1 ▸ div_pos hz.2 (Complex.normSq_pos.mpr hw)⟩
  · have hw₁ := ((mem_omegaDomain_negKappa_iff hk γ z₁).mp hz₁.1).1
    have hw₂ := ((mem_omegaDomain_negKappa_iff hk γ z₂).mp hz₂.1).1
    exact (negKappaMap_inv_left hk.ne hw₁).symm.trans
      ((congr_arg (negKappaMap (-k)) h12).trans (negKappaMap_inv_left hk.ne hw₂))
  · have hw' : 1 - z' / (k : ℂ) ≠ 0 :=
      (sub_div_ne_zero_iff hk.ne z').2.mpr fun hzk ↦ hz'.2.ne' (by simp [hzk])
    have hw'' := (sub_div_ne_zero_iff hk.ne z').1.mpr hw'
    let z := negKappaMap (-k) z'
    have hw_z : 1 + z / (k : ℂ) ≠ 0 := by
      have h := (one_add_negKappaMap_div (neg_ne_zero.mpr hk.ne) hw'').1
      rw [neg_neg] at h; exact h ▸ inv_ne_zero hw''
    have hz_im : 0 < z.im := (negKappaMap_re_im_normSq hw'').2.1 ▸
      div_pos hz'.2 (Complex.normSq_pos.mpr hw'')
    exact ⟨z, ⟨(mem_omegaDomain_negKappa_iff hk γ z).mpr
      ⟨hw_z, (negKappaMap_inv_right hk.ne hw').symm ▸ hz'.1⟩, hz_im⟩,
      negKappaMap_inv_right hk.ne hw'⟩

/-- Upper-half-plane bijectivity equivalence between $(\kappa,\gamma)$ and
$(-\kappa, \gamma - 1/\kappa)$ for $\kappa < 0$. -/
theorem bijOn_omegaUpper_negKappa_iff {k : ℝ} (hk : k < 0) (γ : ℝ) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ) {w : ℂ | 0 < w.im} ↔
      Set.BijOn (tsallisFun ((-k : ℝ) : WithTop ℝ) (γ - 1 / k))
        (omegaUpper ((-k : ℝ) : WithTop ℝ) (γ - 1 / k)) {w : ℂ | 0 < w.im} := by
  have hbij_map := bijOn_negKappaMap_omegaUpper hk γ
  have heq : Set.EqOn (tsallisFun (k : WithTop ℝ) γ)
      (tsallisFun ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) ∘ negKappaMap k)
      (omegaUpper (k : WithTop ℝ) γ) :=
    fun z hz ↦ tsallisFun_negKappa hk (omegaUpper_subset_domainF _ _ hz)
  rw [heq.bijOn_iff]
  exact ⟨fun hcomp ↦ ⟨fun z' hz' ↦ by
      obtain ⟨z, hz, rfl⟩ := hbij_map.surjOn hz'; exact hcomp.mapsTo hz,
    fun z₁' hz₁' z₂' hz₂' h12 ↦ by
      obtain ⟨z₁, hz₁, rfl⟩ := hbij_map.surjOn hz₁'
      obtain ⟨z₂, hz₂, rfl⟩ := hbij_map.surjOn hz₂'
      exact congr_arg (negKappaMap k) (hcomp.injOn hz₁ hz₂ h12),
    fun w hw ↦ by
      obtain ⟨z, hz, hfz⟩ := hcomp.surjOn hw; exact ⟨negKappaMap k z, hbij_map.mapsTo hz, hfz⟩⟩,
    fun h' ↦ h'.comp hbij_map⟩

/-- Near $0$, the local inverse branches satisfy
$\mathrm{negKappaMap}(\kappa) \circ w_{\kappa,\gamma} = w_{-\kappa, \gamma - 1/\kappa}$ for
$\kappa < 0$. -/
theorem localBranchW_negKappa {k : ℝ} (hk : k < 0) (γ : ℝ) :
    (negKappaMap k ∘ localBranchW (k : WithTop ℝ) γ) =ᶠ[𝓝 (0 : ℂ)]
      localBranchW ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  have hκ₁ : (k : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr hk.ne
  have hκ₂ : ((-k : ℝ) : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr (neg_ne_zero.mpr hk.ne)
  have htend₁ : Tendsto (localBranchW (k : WithTop ℝ) γ) (𝓝 0) (𝓝 0) := by
    simpa [localBranchW_zero] using
      (hasStrictDerivAt_localBranchW_zero hκ₁ γ).hasDerivAt.continuousAt.tendsto
  have htend_comp : Tendsto (negKappaMap k ∘ localBranchW (k : WithTop ℝ) γ) (𝓝 0) (𝓝 0) := by
    simpa [negKappaMap_zero] using
      (continuousAt_negKappaMap (by simp : 1 + (0 : ℂ) / (k : ℂ) ≠ 0)).tendsto.comp htend₁
  filter_upwards [htend₁.eventually ((isOpen_domainF _ _).mem_nhds (zero_mem_domainF hκ₁ γ)),
    eventually_right_inv_localBranchW hκ₁ γ,
    htend_comp.eventually (eventually_left_inv_localBranchW hκ₂ (γ - 1 / k))]
    with w hw_dom hw_right hw_left
  dsimp only [Function.comp_apply] at hw_left ⊢
  rw [← hw_left, ← tsallisFun_negKappa hk hw_dom, hw_right]

private lemma differentiableOn_negKappaMap (k : ℝ) :
    DifferentiableOn ℂ (negKappaMap k) {z : ℂ | 1 + z / (k : ℂ) ≠ 0} :=
  differentiableOn_id.div
    ((differentiableOn_const 1).add (differentiableOn_id.div_const (k : ℂ))) fun _ hz ↦ hz

/-- Forward push of any main branch under `negKappaMap k` for $\kappa < 0$. -/
theorem isMainBranchOn_negKappa_push {k : ℝ} (hk : k < 0) {γ : ℝ} {W : ℂ → ℂ}
    (hW : IsMainBranchOn (k : WithTop ℝ) γ W) :
    IsMainBranchOn ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) (negKappaMap k ∘ W) := by
  obtain ⟨hW_diff, hW_maps, hW_ev⟩ := (isMainBranchOn_def _ _ _).mp hW
  rw [isMainBranchOn_def, ← slitComplement_negKappa_eq hk γ]
  exact ⟨(differentiableOn_negKappaMap k).comp hW_diff
      fun w hw ↦ ((mem_domainF_negKappa_iff hk γ (W w)).mp (hW_maps hw)).1,
    fun w hw ↦ ((mem_domainF_negKappa_iff hk γ (W w)).mp (hW_maps hw)).2,
    (hW_ev.fun_comp (negKappaMap k)).trans (localBranchW_negKappa hk γ)⟩

/-- Backward pull of any main branch: for $\kappa < 0$, any main branch $W'$ of
$(-\kappa, \gamma - 1/\kappa)$ avoids $\kappa$ on $\mathbb{C} \setminus \overline{\mathcal{S}}$,
and $\mathrm{negKappaMap}(-\kappa) \circ W'$ is a main branch of $(\kappa,\gamma)$ preserving
$\Omega$. -/
theorem isMainBranchOn_negKappa_pull {k : ℝ} (hk : k < 0) {γ : ℝ} {W' : ℂ → ℂ}
    (hW' : IsMainBranchOn ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) W') :
    (∀ w ∈ slitComplement ((-k : ℝ) : WithTop ℝ) (γ - 1 / k), W' w ≠ (k : ℂ)) ∧
      IsMainBranchOn (k : WithTop ℝ) γ (negKappaMap (-k) ∘ W') ∧
      (Set.MapsTo W' (slitComplement ((-k : ℝ) : WithTop ℝ) (γ - 1 / k))
          (omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k)) →
        Set.MapsTo (negKappaMap (-k) ∘ W') (slitComplement (k : WithTop ℝ) γ)
          (omegaDomain (k : WithTop ℝ) γ)) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne
  have hκ₂ : ((-k : ℝ) : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr (neg_ne_zero.mpr hk.ne)
  obtain ⟨hright, _⟩ := tsallisFun_comp_isMainBranchOn hκ₂ hW'
  obtain ⟨hW'_diff, hW'_maps, hW'_ev⟩ := (isMainBranchOn_def _ _ _).mp hW'
  have havoid : ∀ w ∈ slitComplement ((-k : ℝ) : WithTop ℝ) (γ - 1 / k), W' w ≠ (k : ℂ) := by
    intro w hw hWk
    have hbase : 1 + (k : ℂ) / ((-k : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_neg, div_neg, div_self hkC, add_neg_cancel]
    have hw0 : w = 0 := by
      have hfw := hright w hw
      rw [hWk, tsallisFun_coe, hbase,
        Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hk.ne)), mul_zero] at hfw
      exact hfw.symm
    exact hkC (by rw [← hWk, hw0, hW'_ev.self_of_nhds.trans (localBranchW_zero _ _)])
  have hw'_sub : ∀ w ∈ slitComplement ((-k : ℝ) : WithTop ℝ) (γ - 1 / k),
      1 - W' w / (k : ℂ) ≠ 0 :=
    fun w hw ↦ (sub_div_ne_zero_iff hk.ne (W' w)).2.mpr (havoid w hw)
  have hw'_ne : ∀ w ∈ slitComplement ((-k : ℝ) : WithTop ℝ) (γ - 1 / k),
      1 + W' w / ((-k : ℝ) : ℂ) ≠ 0 :=
    fun w hw ↦ (sub_div_ne_zero_iff hk.ne (W' w)).1.mpr (hw'_sub w hw)
  have hev : (negKappaMap (-k) ∘ W') =ᶠ[𝓝 (0 : ℂ)] localBranchW (k : WithTop ℝ) γ := by
    have hκ₁ : (k : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr hk.ne
    have htend₁ : Tendsto (localBranchW (k : WithTop ℝ) γ) (𝓝 0) (𝓝 0) := by
      simpa [localBranchW_zero] using
        (hasStrictDerivAt_localBranchW_zero hκ₁ γ).hasDerivAt.continuousAt.tendsto
    have hopen₁ : IsOpen {z : ℂ | 1 + z / (k : ℂ) ≠ 0} :=
      isOpen_ne_fun (continuous_const.add (continuous_id.div_const _)) continuous_const
    filter_upwards [hW'_ev, (localBranchW_negKappa hk γ).symm,
      htend₁.eventually (hopen₁.mem_nhds (by simp : 1 + (0 : ℂ) / (k : ℂ) ≠ 0))]
      with w hw₁ hw₂ hw₃
    dsimp only [Function.comp_apply] at hw₂ ⊢
    rw [hw₁, hw₂, negKappaMap_inv_left hk.ne hw₃]
  refine ⟨havoid, ?_, fun hW'_omega w hw ↦ ?_⟩
  · rw [isMainBranchOn_def, slitComplement_negKappa_eq hk γ]
    exact ⟨(differentiableOn_negKappaMap (-k)).comp hW'_diff hw'_ne,
      fun w hw ↦ ((mem_domainF_negKappa_symm_iff hk γ (W' w)).mp ⟨hW'_maps hw, hw'_sub w hw⟩).2,
      hev⟩
  · rw [slitComplement_negKappa_eq hk γ] at hw
    have h1 : 1 + negKappaMap (-k) (W' w) / (k : ℂ) ≠ 0 := by
      have h := (one_add_negKappaMap_div (neg_ne_zero.mpr hk.ne) (hw'_ne w hw)).1
      rw [neg_neg] at h; exact h ▸ inv_ne_zero (hw'_ne w hw)
    rw [Function.comp_apply, mem_omegaDomain_negKappa_iff hk γ,
      negKappaMap_inv_right hk.ne (hw'_sub w hw)]
    exact ⟨h1, hW'_omega hw⟩

/-- Main-branch existence equivalence between $(\kappa,\gamma)$ and $(-\kappa, \gamma - 1/\kappa)$
for $\kappa < 0$. -/
theorem hasMainBranch_negKappa_iff {k : ℝ} (hk : k < 0) (γ : ℝ) :
    HasMainBranch (k : WithTop ℝ) γ ↔ HasMainBranch ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  have hκ₁ : (k : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr hk.ne
  have hκ₂ : ((-k : ℝ) : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr (neg_ne_zero.mpr hk.ne)
  rw [hasMainBranch_def, hasMainBranch_def]
  refine ⟨fun ⟨W, hW, _⟩ ↦ ⟨negKappaMap k ∘ W, isMainBranchOn_negKappa_push hk hW,
      fun W' hW' ↦ eqOn_of_isMainBranchOn hκ₂ hW' (isMainBranchOn_negKappa_push hk hW)⟩,
    fun ⟨W', hW', _⟩ ↦ ?_⟩
  have hpull := (isMainBranchOn_negKappa_pull hk hW').2.1
  exact ⟨negKappaMap (-k) ∘ W', hpull, fun W hW ↦ eqOn_of_isMainBranchOn hκ₁ hW hpull⟩

/-- At unit deformation parameter $\kappa' = 1$ with $\gamma' \le 1$, the point $-1$ lies outside
$\Omega_{1,\gamma'}$. -/
theorem neg_one_notMem_omegaDomain_one_of_le_one {γ' : ℝ} (hγ' : γ' ≤ 1) :
    (-1 : ℂ) ∉ omegaDomain (1 : WithTop ℝ) γ' := by
  rcases lt_trichotomy γ' 0 with hneg | rfl | hpos
  · rw [omegaDomain_one_of_neg hneg]; rintro ⟨_, hlt⟩
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at hlt
    have hsq : (-1 + 1 / γ') ^ 2 + (-0 : ℝ) ^ 2 = (1 - γ') ^ 2 / γ' ^ 2 := by
      field_simp [hneg.ne]; ring
    rw [hsq, div_lt_div_iff_of_pos_right (sq_pos_of_ne_zero hneg.ne)] at hlt; nlinarith
  · rw [omegaDomain_one_zero]; rintro ⟨_, hlt⟩; norm_num at hlt
  · rw [omegaDomain_one_of_pos_le_one hpos hγ']; rintro ⟨_, hlt⟩
    simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at hlt
    have hsq : (-1 + 1 / γ') ^ 2 + (-0 : ℝ) ^ 2 = (1 - γ') ^ 2 / γ' ^ 2 := by
      field_simp [hpos.ne']; ring
    rw [hsq, div_lt_div_iff_of_pos_right (sq_pos_of_pos hpos)] at hlt; nlinarith

/-- Parameter equivalence for $-1 < \kappa < 0$: the shifted positive-parameter condition
$0 < -\kappa < 1$ and $\gamma - 1/\kappa \le 0$ is equivalent to $\gamma \le 1/\kappa$. -/
theorem negKappa_cond_between_neg_one_zero_iff {k γ : ℝ} (hk1 : -1 < k) (hk0 : k < 0) :
    (0 < -k ∧ -k < 1 ∧ γ - 1 / k ≤ 0) ↔ γ ≤ 1 / k :=
  ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Parameter equivalence for $\kappa \le -1$: the shifted positive-parameter discriminant bound
$1 \le -\kappa$ and $\gamma - 1/\kappa \le \frac{1}{4}(1 + 1/(-\kappa))^2$ is equivalent to
$\gamma \le \frac{1}{4}(1 + 1/\kappa)^2$. -/
theorem negKappa_cond_le_neg_one_iff {k γ : ℝ} (hk : k ≤ -1) :
    (1 ≤ -k ∧ γ - 1 / k ≤ 1 / 4 * (1 + 1 / (-k)) ^ 2) ↔ γ ≤ 1 / 4 * (1 + 1 / k) ^ 2 := by
  have hid : 1 / 4 * (1 + 1 / (-k)) ^ 2 + 1 / k = 1 / 4 * (1 + 1 / k) ^ 2 := by
    field_simp [show k ≠ 0 by linarith]; ring
  exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2011_06199
