module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09543.WhithamOperators
public import Papers.arxiv_2011_09543.MainTheorem

/-!
# Solitary and Travelling Waves in the ASMP and HP Models (Sections 5.2–5.3)

This module formalizes Sections 5.2 and 5.3 of Evgueni Dinvay, *Travelling waves in the
Boussinesq type systems* (`arXiv:2011.09543v2`, `draft_03.tex:1711-1812`), verifying
Assumptions 1 and 2 and proving solitary and coupled travelling-wave existence, local uniqueness,
and `O_{H^s}(|ε|^{3/2})` KdV approximation via Theorem 1 for:

- **ASMP model** (Section 5.2, Aceves–Sánchez–Minzoni–Panayotaros):
  `K_a = K`, `K_b = K_c = K_d = 1`, with `sₕ = 0`, `sₜ = 0`.
- **HP model** (Section 5.3, Hur–Pandey):
  `K_c = K`, `K_a = K_b = K_d = 1`, with `sₕ = 1`, `sₜ = 1`, using the KdV soliton lift
  `σ ∈ H_e^{s + 1}(ℝ)` to establish a uniform `O(1)` bound on `T_ε(σ, σ, σ)`.

Note on the sign of `T` (see `README.md#formalization-notes`): as in Section 1
(`draft_03.tex:309`), the cubic formulas displayed in Sections 5.2–5.3 (`+fgh/2` at
`draft_03.tex:1749` and `+K(f K⁻¹(gh))/2` at `draft_03.tex:1785`) have the opposite sign from
eliminating `η` in Eq. (1.2); `asmp_pos_sign_mismatch` verifies explicitly that nontrivial
positive-sign solutions leave residual `-v^3 ≠ 0` in the first equation of the ASMP system. Both
sections prove coupled Eq. (1.2) existence (with the negative cubic term) and Eq. (1.3) existence
for the literal positive cubic term.

## Main declarations

- `Papers.arxiv_2011_09543.asmpF`, `asmpG`, `asmpH`, `asmpT`, `asmpT_pos`, `asmpEta`,
  `SolvesAsmpTravellingSys`, `solvesAsmpTravellingSys_iff_solvesSolitaryEq`,
  `asmp_pos_sign_mismatch`, `asmp_travelling_wave_existence`, `asmp_solitary_existence_pos`.
- `Papers.arxiv_2011_09543.hpF`, `hpG`, `hpH`, `hpT`, `hpT_pos`, `hpEta`,
  `SolvesHpTravellingSys`, `solvesHpTravellingSys_iff_solvesSolitaryEq`,
  `hp_travelling_wave_existence`, `hp_solitary_existence_pos`.

## Source correspondence

- Section 5.2 (`ASMP model`, Eq. (1.2), `draft_03.tex:1711-1767`):
  `SolvesAsmpTravellingSys`, `asmp_travelling_wave_existence`, `asmp_solitary_existence_pos`
- Section 5.3 (`HP model`, Eq. (1.2), `draft_03.tex:1768-1812`):
  `SolvesHpTravellingSys`, `hp_travelling_wave_existence`, `hp_solitary_existence_pos`
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

/-! ### Subsection 5.2: ASMP model -/

section AsmpModel

/-- Quadratic multiplier symbol `F(ξ) = 1 / 2` for the ASMP model. -/
@[expose] def asmpF (_ : ℝ) : ℝ := 1 / 2

/-- Multiplier symbol `G(ξ) = 1` for the ASMP model. -/
@[expose] def asmpG (_ : ℝ) : ℝ := 1

/-- Multiplier symbol `H(ξ) = 1` for the ASMP model. -/
@[expose] def asmpH (_ : ℝ) : ℝ := 1

@[simp] theorem asmp_gamma_eq : gamma whithamM asmpF asmpG asmpH = 9 / 2 := by
  rw [gamma_def, asmpF, asmpG, asmpH, iteratedDeriv_two_whithamM_zero]; norm_num

private lemma deriv_asmpF_eq (ξ : ℝ) : deriv asmpF ξ = 0 := by
  rw [show asmpF = fun _ ↦ (1 / 2 : ℝ) from rfl, deriv_const']

private lemma deriv_asmpG_eq (ξ : ℝ) : deriv asmpG ξ = 0 := by
  rw [show asmpG = fun _ ↦ (1 : ℝ) from rfl, deriv_const']

private lemma deriv_asmpH_eq (ξ : ℝ) : deriv asmpH ξ = 0 := by
  rw [show asmpH = fun _ ↦ (1 : ℝ) from rfl, deriv_const']

/-- Verification of Assumption 1 for the ASMP model (`β = 0, sₕ = 0`). -/
theorem exists_isAdmissibleSymbolQuadruple_asmp :
    ∃ ξ₁ > 0, IsAdmissibleSymbolQuadruple whithamM asmpF asmpG asmpH ξ₁ 0 0 :=
  isAdmissibleSymbolQuadruple_whitham le_rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    contDiff_const contDiff_const contDiff_const
    ⟨1 / 2, by norm_num, fun _ ↦ by simp [asmpF]⟩
    ⟨1, zero_le_one, fun _ ↦ by simp [asmpG]⟩
    ⟨1, zero_le_one, fun _ ↦ by simp [asmpH]⟩
    ⟨0, le_rfl, fun ξ ↦ by simp [deriv_asmpF_eq ξ]⟩
    ⟨0, le_rfl, fun ξ ↦ by simp [deriv_asmpG_eq ξ]⟩
    ⟨0, le_rfl, fun ξ ↦ by simp [deriv_asmpH_eq ξ]⟩
    (by norm_num [asmpF, asmpG, asmpH])

/-- Source-displayed cubic operator `T(f, g, h) = f g h / 2` (`draft_03.tex:1749`) for ASMP. -/
def asmpT_pos {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  cubicAlgMul hs

/-- Sign-corrected cubic operator `T(f, g, h) = -f g h / 2` matching Eq. (1.2) for ASMP. -/
def asmpT {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  -(cubicAlgMul hs)

@[simp] theorem asmpT_pos_apply {s : ℝ} (hs : (1 / 2 : ℝ) < s) (f g h : EvenRealBesselSpace s) :
    asmpT_pos hs f g h = (1 / 2 : ℝ) • evenRealAlgMul hs (evenRealAlgMul hs f g) h := by
  rw [asmpT_pos, cubicAlgMul_apply]

@[simp] theorem asmpT_apply {s : ℝ} (hs : (1 / 2 : ℝ) < s) (f g h : EvenRealBesselSpace s) :
    asmpT hs f g h = -(1 / 2 : ℝ) • evenRealAlgMul hs (evenRealAlgMul hs f g) h := by
  simp only [asmpT, neg_apply, cubicAlgMul_apply, neg_smul]

theorem isAdmissibleTrilinearOp_asmpT_pos {s : ℝ} (hs : (1 / 2 : ℝ) < s) (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 0 (asmpT_pos hs) :=
  isAdmissibleTrilinearOp_cubicAlgMul hs γ

private lemma rescaleTrilinear_asmpT_apply {s : ℝ} (hs : (1 / 2 : ℝ) < s) {ε : ℝ} (hε : ε ≠ 0)
    (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear (asmpT hs) hε f g h = -(cubicAlgMul hs f g h) := by
  have h1 := DFunLike.congr_fun
    (DFunLike.congr_fun (DFunLike.congr_fun (rescaleTrilinear_cubicAlgMul hs hε) f) g) h
  rw [rescaleTrilinear_apply] at h1 ⊢
  simp only [asmpT, neg_apply, map_neg]
  exact congrArg Neg.neg h1

theorem isAdmissibleTrilinearOp_asmpT {s : ℝ} (hs : (1 / 2 : ℝ) < s) (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 0 (asmpT hs) := by
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨by norm_num, ⟨‖cubicAlgMul hs‖, norm_nonneg (cubicAlgMul hs), fun ε hε _ ↦ ?_⟩, ?_⟩
  · simp only [neg_zero, Real.rpow_zero, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (cubicAlgMul hs)) fun f ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [rescaleTrilinear_asmpT_apply hs hε, norm_neg]
    calc ‖cubicAlgMul hs f g h‖ ≤ ‖cubicAlgMul hs f g‖ * ‖h‖ := (cubicAlgMul hs f g).le_opNorm h
      _ ≤ (‖cubicAlgMul hs f‖ * ‖g‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right ((cubicAlgMul hs f).le_opNorm g) (norm_nonneg h)
      _ ≤ ((‖cubicAlgMul hs‖ * ‖f‖) * ‖g‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((cubicAlgMul hs).le_opNorm f) (norm_nonneg g))
            (norm_nonneg h)
  · have h0 : Tendsto (fun ε : ℝ ↦
        |ε| * ‖cubicAlgMul hs (kdvSoliton γ s) (kdvSoliton γ s) (kdvSoliton γ s)‖)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const _
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp only [dite_eq_left hε, rescaleTrilinear_asmpT_apply hs hε, norm_neg]

/-- Surface elevation `η = ω v - v^2 / 2` reconstructed from `v` in the ASMP system. -/
def asmpEta {s : ℝ} (hs : (1 / 2 : ℝ) < s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    EvenRealBesselSpace s :=
  ω • v - (1 / 2 : ℝ) • evenRealAlgMul hs v v

/-- The coupled ASMP travelling-wave system Eq. (1.2) in `H_e^s(ℝ)`:
`-ω η + K v + η v = 0` and `-ω v + η + v^2 / 2 = 0`. -/
def SolvesAsmpTravellingSys {s : ℝ} (hs : (1 / 2 : ℝ) < s) (ω : ℝ)
    (η v : EvenRealBesselSpace s) : Prop :=
  (-(ω) • η + whithamKOp s v + evenRealAlgMul hs η v = 0) ∧
    (-(ω) • v + η + (1 / 2 : ℝ) • evenRealAlgMul hs v v = 0)

private lemma asmp_module_helper {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (a b c d : E) :
    -(ω) • (ω • a - (1 / 2 : ℝ) • b) + c + (ω • b - (1 / 2 : ℝ) • d) =
      -(((ω ^ 2) • a - c) - (ω • ((1 / 2 : ℝ) • b) + ω • b + -(1 / 2 : ℝ) • d)) := by
  have h1 : ω • ((1 / 2 : ℝ) • b) = ((1 / 2 : ℝ) * ω) • b := by
    rw [smul_smul]; ring_nf
  have h2 : -(ω) • (ω • a - (1 / 2 : ℝ) • b) =
      -((ω ^ 2) • a) + ((1 / 2 : ℝ) * ω) • b := by
    rw [neg_smul, smul_sub, smul_smul, smul_smul, ← pow_two]
    have hcomm : ω * (1 / 2 : ℝ) = (1 / 2 : ℝ) * ω := mul_comm _ _
    rw [hcomm]; abel
  have h3 : -(1 / 2 : ℝ) • d = -((1 / 2 : ℝ) • d) := neg_smul (1 / 2 : ℝ) d
  rw [h1, h2, h3]
  abel

private lemma asmp_eq1_id {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM asmpF asmpG asmpH ξ₁ β sₕ)
    {s : ℝ} (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    let η := asmpEta hs ω v;
    -(ω) • η + whithamKOp s v + evenRealAlgMul hs η v =
      -(((ω ^ 2) • v - opM hA s (opM hA s v)) -
        (ω • opF hA s (evenRealAlgMul hs v v) + ω • bilinearGH hA hs hs_sh v v +
          asmpT hs v v v)) := by
  have hopF : opF hA s (evenRealAlgMul hs v v) = (1 / 2 : ℝ) • evenRealAlgMul hs v v := by
    apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opF hA s (evenRealAlgMul hs v v),
      coe_wf_smul s (1 / 2 : ℝ) (evenRealAlgMul hs v v)] with ξ h1 h2
    simp only [weightedFourierEquiv_apply] at h1 h2 ⊢
    rw [h1, h2]; norm_num [asmpF]
  have hbilin : bilinearGH hA hs hs_sh v v = evenRealAlgMul hs v v := by
    apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    have hH : opH hA s v = evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) v := by
      apply Subtype.ext; apply (weightedFourierEquiv (s - sₕ)).injective; refine Lp.ext ?_
      filter_upwards [weightedFourierEquiv_opH hA s v,
        weightedFourierEquiv_evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) v]
        with ξ a1 a2
      simp only [weightedFourierEquiv_apply] at a1 a2 ⊢
      rw [a1, a2, show (s - sₕ - s) / 2 = -sₕ / 2 by ring]; simp [asmpH]
    have hm : evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
        v (opH hA s v) =
        evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) (evenRealAlgMul hs v v) := by
      rw [hH, evenRealMul_evenRealInclusion_right, evenRealAlgMul_def,
        evenRealInclusion_evenRealMul]
    rw [bilinearGH_apply, hm]
    filter_upwards [weightedFourierEquiv_opG hA s
        (evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) (evenRealAlgMul hs v v)),
      weightedFourierEquiv_evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s)
        (evenRealAlgMul hs v v)] with ξ a1 a2
    simp only [weightedFourierEquiv_apply] at a1 a2 ⊢
    rw [a1, a2, ← mul_assoc, ← Complex.ofReal_mul]
    have hpow : (1 + ξ ^ 2) ^ (-(-sₕ) / 2) * (1 + ξ ^ 2) ^ ((s - sₕ - s) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
        show -(-sₕ) / 2 + (s - sₕ - s) / 2 = 0 by ring, Real.rpow_zero]
    dsimp only [asmpG]
    rw [mul_one, hpow, Complex.ofReal_one, one_mul]
  have hηv : evenRealAlgMul hs (asmpEta hs ω v) v =
      ω • evenRealAlgMul hs v v - (1 / 2 : ℝ) • evenRealAlgMul hs (evenRealAlgMul hs v v) v := by
    simp only [asmpEta, map_sub, sub_apply, map_smul, smul_apply]
  change -(ω) • asmpEta hs ω v + whithamKOp s v + evenRealAlgMul hs (asmpEta hs ω v) v = _
  rw [hopF, hbilin, opM_opM_eq_whithamKOp hA s v, hηv, asmpT_apply]
  dsimp only [asmpEta]
  exact asmp_module_helper ω v (evenRealAlgMul hs v v) (whithamKOp s v)
    (evenRealAlgMul hs (evenRealAlgMul hs v v) v)

/-- Exact equivalence between the coupled ASMP system Eq. (1.2) and Eq. (1.3) with
sign-corrected `asmpT`. -/
theorem solvesAsmpTravellingSys_iff_solvesSolitaryEq {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM asmpF asmpG asmpH ξ₁ β sₕ)
    {s : ℝ} (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) (ω : ℝ)
    (η v : EvenRealBesselSpace s) :
    SolvesAsmpTravellingSys hs ω η v ↔
      η = asmpEta hs ω v ∧ SolvesSolitaryEq hA hs hs_sh (asmpT hs) ω v := by
  have heq2 : -(ω) • v + η + (1 / 2 : ℝ) • evenRealAlgMul hs v v = 0 ↔ η = asmpEta hs ω v := by
    constructor
    · intro h2
      rw [neg_smul] at h2
      dsimp only [asmpEta]
      apply eq_of_sub_eq_zero
      exact (by abel :
        η - (ω • v - (1 / 2 : ℝ) • evenRealAlgMul hs v v) =
          -(ω • v) + η + (1 / 2 : ℝ) • evenRealAlgMul hs v v).trans h2
    · rintro rfl; rw [neg_smul]; dsimp only [asmpEta]; abel
  rw [SolvesAsmpTravellingSys, heq2]
  refine ⟨fun ⟨h1, hη⟩ ↦ ⟨hη, ?_⟩, fun ⟨hη, hsol⟩ ↦ ⟨?_, hη⟩⟩
  · subst hη; rw [solvesSolitaryEq_iff, ← sub_eq_zero, ← neg_eq_zero, ← asmp_eq1_id hA hs hs_sh]
    exact h1
  · subst hη; rw [asmp_eq1_id hA hs hs_sh, neg_eq_zero, sub_eq_zero]
    exact (solvesSolitaryEq_iff ..).mp hsol

/-- Explicit sign-mismatch witness: if `v ≠ 0` solves Eq. (1.3) for the ASMP symbols with the
literal positive cubic term `asmpT_pos` (`draft_03.tex:1749`), then `(asmpEta ω v, v)` fails the
first equation of Eq. (1.2) by `-v^3 ≠ 0`. -/
theorem asmp_pos_sign_mismatch {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM asmpF asmpG asmpH ξ₁ β sₕ)
    {s : ℝ} (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) (ω : ℝ) {v : EvenRealBesselSpace s}
    (hv : v ≠ 0) (hsol : SolvesSolitaryEq hA hs hs_sh (asmpT_pos hs) ω v) :
    let η := asmpEta hs ω v;
    -(ω) • η + whithamKOp s v + evenRealAlgMul hs η v =
      -(evenRealAlgMul hs (evenRealAlgMul hs v v) v) ∧
    -(ω) • η + whithamKOp s v + evenRealAlgMul hs η v ≠ 0 := by
  have hdiff : -(ω) • asmpEta hs ω v + whithamKOp s v + evenRealAlgMul hs (asmpEta hs ω v) v =
      -(evenRealAlgMul hs (evenRealAlgMul hs v v) v) := by
    have hid := asmp_eq1_id hA hs hs_sh ω v
    have hs' := (solvesSolitaryEq_iff ..).mp hsol
    rw [hs', asmpT_pos_apply, asmpT_apply, neg_smul] at hid
    rw [hid]
    set A := ω • opF hA s (evenRealAlgMul hs v v) + ω • bilinearGH hA hs hs_sh v v
    set e3 := evenRealAlgMul hs (evenRealAlgMul hs v v) v
    have hhalf : (1 / 2 : ℝ) • e3 + (1 / 2 : ℝ) • e3 = e3 := by
      rw [← add_smul]; norm_num
    calc -((A + (1 / 2 : ℝ) • e3) - (A + -((1 / 2 : ℝ) • e3)))
        = -((1 / 2 : ℝ) • e3 + (1 / 2 : ℝ) • e3) := by abel
      _ = -e3 := by rw [hhalf]
  have hv3_ne : -(evenRealAlgMul hs (evenRealAlgMul hs v v) v) ≠ 0 := by
    intro h0
    have h0' : evenRealAlgMul hs (evenRealAlgMul hs v v) v = 0 := neg_eq_zero.mp h0
    apply hv; apply (evenRealToC0_injective hs); ext x
    have hx := congrArg (fun u : EvenRealBesselSpace s ↦ evenRealToC0 hs u x) h0'
    simp only [evenRealToC0_evenRealAlgMul, map_zero, zero_apply] at hx
    simp only [map_zero, zero_apply]
    have hx' : evenRealToC0 hs v x * evenRealToC0 hs v x * evenRealToC0 hs v x = 0 := by
      simpa using hx
    rcases mul_eq_zero.mp hx' with h2 | h1
    · exact mul_self_eq_zero.mp h2
    · exact h1
  exact ⟨hdiff, hdiff ▸ hv3_ne⟩

/-- Existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation of solitary and
coupled travelling waves for the ASMP system Eq. (1.2) for any `s ≥ 1`. -/
theorem asmp_travelling_wave_existence {s : ℝ} (hs1 : 1 ≤ s) :
    let γ : ℝ := 9 / 2
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton γ s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        let v := (ε ^ 2) • evenRealDilation s hε (V ε)
        let η := asmpEta (by linarith) (waveSpeed whithamM ε) v
        SolvesAsmpTravellingSys (by linarith) (waveSpeed whithamM ε) η v ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton γ s) r, ∀ η' : EvenRealBesselSpace s,
          SolvesAsmpTravellingSys (by linarith) (waveSpeed whithamM ε) η'
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε ∧ η' = η) ∧
        ‖V ε - kdvSoliton γ s‖ ≤ C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, _hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_asmp
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hT := isAdmissibleTrilinearOp_asmpT hs12 (gamma whithamM asmpF asmpG asmpH)
  set σ := kdvSoliton (gamma whithamM asmpF asmpG asmpH) s
  have hT_sol : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (asmpT hs12) hε σ σ σ‖ ≤ C :=
    ⟨‖cubicAlgMul hs12 σ σ σ‖, norm_nonneg _, fun ε hε _ ↦ by
      rw [rescaleTrilinear_asmpT_apply hs12 hε, norm_neg]⟩
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, ?_, hVcont, fun ε hε_mem hε ↦ ?_⟩
  · simpa only [asmp_gamma_eq] using hV0
  · obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
    have hsol' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
      (asmpT hs12) (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε (V ε))).mp hsol
    refine ⟨?_, ?_, ?_⟩
    · exact (solvesAsmpTravellingSys_iff_solvesSolitaryEq hA hs12 (by linarith)
        (waveSpeed whithamM ε) _ _).mpr ⟨rfl, hsol'⟩
    · intro V' hV' η' hsys'
      rw [asmp_gamma_eq] at huniq
      have ⟨hη', hsol''⟩ := (solvesAsmpTravellingSys_iff_solvesSolitaryEq hA hs12 (by linarith)
        (waveSpeed whithamM ε) η' ((ε ^ 2) • evenRealDilation s hε V')).mp hsys'
      have hsolG'' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
        (asmpT hs12) (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε V')).mpr hsol''
      have hVeq : V' = V ε := huniq V' hV' hsolG''
      exact ⟨hVeq, hη'.trans (congrArg (fun u ↦ asmpEta hs12 (waveSpeed whithamM ε)
        ((ε ^ 2) • evenRealDilation s hε u)) hVeq)⟩
    · simpa only [asmp_gamma_eq, show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using
        hrate

/-- Solitary-wave existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation for
Eq. (1.3) with the literal ASMP cubic term `asmpT_pos` (`draft_03.tex:1749`). -/
theorem asmp_solitary_existence_pos {s : ℝ} (hs1 : 1 ≤ s) :
    ∃ ξ₁ > 0, ∃ hA : IsAdmissibleSymbolQuadruple whithamM asmpF asmpG asmpH ξ₁ 0 0,
      ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
        0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
        V 0 = kdvSoliton (9 / 2) s ∧ ContinuousAt V 0 ∧
        (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
          SolvesSolitaryEq hA (by linarith) (by linarith) (asmpT_pos (by linarith))
            (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
          (∀ V' ∈ Metric.closedBall (kdvSoliton (9 / 2) s) r,
            SolvesSolitaryEq hA (by linarith) (by linarith) (asmpT_pos (by linarith))
              (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
          ‖V ε - kdvSoliton (9 / 2) s‖ ≤ C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_asmp
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hT := isAdmissibleTrilinearOp_asmpT_pos hs12 (gamma whithamM asmpF asmpG asmpH)
  set σ := kdvSoliton (gamma whithamM asmpF asmpG asmpH) s
  have hT_sol : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (asmpT_pos hs12) hε σ σ σ‖ ≤ C :=
    ⟨‖cubicAlgMul hs12 σ σ σ‖, norm_nonneg _, fun ε hε _ ↦ by
      rw [asmpT_pos, rescaleTrilinear_cubicAlgMul hs12 hε]⟩
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ξ₁, hξ₁, hA, ε₀, r, V, C, hε₀, hε₁, hr, hC, ?_, hVcont, fun ε hε_mem hε ↦ ?_⟩
  · simpa only [asmp_gamma_eq] using hV0
  · obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
    rw [asmp_gamma_eq] at huniq hrate
    exact ⟨(solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mp hsol,
      fun V' hV' hsol' ↦ huniq V' hV'
        ((solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mpr hsol'),
      by simpa only [show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using hrate⟩

end AsmpModel

/-! ### Subsection 5.3: HP (Hur–Pandey) model -/

section HpModel

/-- Quadratic multiplier symbol `F(ξ) = 1 / 2` for the HP model. -/
@[expose] def hpF (_ : ℝ) : ℝ := 1 / 2

/-- Smoothing multiplier symbol `G(ξ) = K(ξ)` for the HP model. -/
@[expose] def hpG (ξ : ℝ) : ℝ := whithamK ξ

/-- Inverse multiplier symbol `H(ξ) = K(ξ)⁻¹` for the HP model. -/
@[expose] def hpH (ξ : ℝ) : ℝ := (whithamK ξ)⁻¹

@[simp] theorem hp_gamma_eq : gamma whithamM hpF hpG hpH = 9 / 2 := by
  rw [gamma_def, hpF, hpG, hpH, whithamK_zero, iteratedDeriv_two_whithamM_zero]; norm_num

private lemma deriv_hpF_eq (ξ : ℝ) : deriv hpF ξ = 0 := by
  rw [show hpF = fun _ ↦ (1 / 2 : ℝ) from rfl, deriv_const']

/-- Verification of Assumption 1 for the HP model (`β = 0, sₕ = 1`). -/
theorem exists_isAdmissibleSymbolQuadruple_hp :
    ∃ ξ₁ > 0, IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ 0 1 :=
  isAdmissibleSymbolQuadruple_whitham zero_le_one
    (fun _ ↦ rfl) whithamK_even (fun ξ ↦ by simp [hpH, whithamK_even ξ])
    contDiff_const contDiff_whithamK contDiff_whithamK_inv
    ⟨1 / 2, by norm_num, fun _ ↦ by simp [hpF]⟩
    ⟨exists_whithamK_le_rpow.choose, exists_whithamK_le_rpow.choose_spec.1.le, fun ξ ↦ by
      rw [hpG, abs_of_pos (whithamK_pos ξ)]
      exact exists_whithamK_le_rpow.choose_spec.2 ξ⟩
    ⟨exists_whithamK_inv_le_rpow.choose, exists_whithamK_inv_le_rpow.choose_spec.1.le, fun ξ ↦ by
      rw [hpH, abs_of_pos (inv_pos.mpr (whithamK_pos ξ))]
      exact exists_whithamK_inv_le_rpow.choose_spec.2 ξ⟩
    ⟨0, le_rfl, fun ξ ↦ by simp [deriv_hpF_eq ξ]⟩
    ⟨exists_abs_deriv_whithamK_le.choose, exists_abs_deriv_whithamK_le.choose_spec.1.le,
      exists_abs_deriv_whithamK_le.choose_spec.2⟩
    ⟨exists_abs_deriv_whithamK_inv_le.choose, exists_abs_deriv_whithamK_inv_le.choose_spec.1.le,
      exists_abs_deriv_whithamK_inv_le.choose_spec.2⟩
    (by norm_num [hpF, hpG, hpH])

/-- Source-displayed cubic operator `T(f, g, h) = (1 / 2) K(f K⁻¹(g h))`
(`draft_03.tex:1785`) for the HP model on `H_e^s(ℝ)` (`s ≥ 1`). -/
def hpT_pos {ξ₁ β : ℝ} (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  let hs12 : (1 / 2 : ℝ) < s := by linarith
  let Mmul : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 1) →L[ℝ]
      EvenRealBesselSpace (s - 1) :=
    evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
      (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
  let ghH : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace (s - 1) :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
      (EvenRealBesselSpace (s - 1)) (opH hA s)).comp (evenRealAlgMul hs12)
  let leftMul : EvenRealBesselSpace s →L[ℝ]
      (EvenRealBesselSpace (s - 1) →L[ℝ] EvenRealBesselSpace s) :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace (s - 1)) (EvenRealBesselSpace (s - 1))
      (EvenRealBesselSpace s) (opG hA s)).comp Mmul
  let wrap : (EvenRealBesselSpace (s - 1) →L[ℝ] EvenRealBesselSpace s) →L[ℝ]
      (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :=
    ((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s)
        (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 1))
        (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)).flip ghH).comp
      (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s)
        (EvenRealBesselSpace (s - 1)) (EvenRealBesselSpace s))
  (1 / 2 : ℝ) • (wrap.comp leftMul)

/-- Sign-corrected cubic operator `T(f, g, h) = -(1 / 2) K(f K⁻¹(g h))` matching Eq. (1.2) for
the HP model. -/
def hpT {ξ₁ β : ℝ} (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  -(hpT_pos hA hs1)

@[simp] theorem hpT_pos_apply {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ} (hs1 : 1 ≤ s)
    (f g h : EvenRealBesselSpace s) :
    hpT_pos hA hs1 f g h = (1 / 2 : ℝ) • opG hA s (evenRealMul (by linarith : s - 1 ≤ s) le_rfl
      (by linarith : 0 ≤ s + (s - 1)) (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
      f (opH hA s (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) g h))) := by rfl

@[simp] theorem hpT_apply {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ} (hs1 : 1 ≤ s)
    (f g h : EvenRealBesselSpace s) :
    hpT hA hs1 f g h = -(1 / 2 : ℝ) • opG hA s (evenRealMul (by linarith : s - 1 ≤ s) le_rfl
      (by linarith : 0 ≤ s + (s - 1)) (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
      f (opH hA s (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) g h))) := by
  simp only [hpT, neg_apply, hpT_pos_apply, neg_smul]

theorem rescaleTrilinear_hpT_pos {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ} (hs1 : 1 ≤ s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear (hpT_pos hA hs1) hε0 f g h = (1 / 2 : ℝ) • opGEps hA s hε0 hε1
      (evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
        (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
        f (opHEps hA s hε1 (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) g h))) := by
  rw [rescaleTrilinear_apply, hpT_pos_apply, map_smul,
    ← evenRealAlgMul_evenRealDilation (by linarith) hε0 g h,
    ← evenRealDilation_opHEps hA s hε0 hε1,
    ← evenRealMul_evenRealDilation (by linarith : s - 1 ≤ s) le_rfl
      (by linarith : 0 ≤ s + (s - 1)) (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1)) hε0,
    ← evenRealDilation_opGEps hA s hε0 hε1,
    ← evenRealDilation_symm s hε0, ContinuousLinearEquiv.symm_apply_apply]

private lemma rescaleTrilinear_hpT_apply {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ} (hs1 : 1 ≤ s)
    {ε : ℝ} (hε0 : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear (hpT hA hs1) hε0 f g h = -(rescaleTrilinear (hpT_pos hA hs1) hε0 f g h) := by
  simp only [hpT, rescaleTrilinear_apply, neg_apply, map_neg]

private theorem exists_norm_hpT_pos_soliton_le {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ} (hs1 : 1 ≤ s)
    (γ : ℝ) :
    ∃ C_T ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (hpT_pos hA hs1) hε0
        (kdvSoliton γ s) (kdvSoliton γ s) (kdvSoliton γ s)‖ ≤ C_T := by
  obtain ⟨C_G, hC_G, hG⟩ := exists_norm_opGEps0_le hA s
  obtain ⟨C_H, hC_H, hH⟩ := exists_norm_opHEps_le hA (s + 1)
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hs1_12 : (1 / 2 : ℝ) < s + 1 := by linarith
  set σ := kdvSoliton γ s
  set σ₁ := kdvSoliton γ (s + 1)
  set K_alg := selbergTesfahunConst s s (-s)
  have hK_alg := selbergTesfahunConst_nonneg s s (-s)
  refine ⟨(1 / 2 : ℝ) * C_G * K_alg * ‖σ‖ * C_H * ‖evenRealAlgMul hs1_12 σ₁ σ₁‖,
    by positivity, fun ε hε0 hε1 ↦ ?_⟩
  rw [rescaleTrilinear_hpT_pos hA hs1 hε0 hε1 σ σ σ]
  set σsq₁ := evenRealAlgMul hs1_12 σ₁ σ₁
  set w₁ : EvenRealBesselSpace s :=
    evenRealCopy (by ring : (s + 1) - 1 = s) (opHEps hA (s + 1) hε1 σsq₁)
  have hσ_eq : evenRealInclusion (by linarith : s ≤ s + 1) σ₁ = σ :=
    evenRealInclusion_kdvSoliton (by linarith : s ≤ s + 1)
  have hsq_eq : evenRealAlgMul hs12 σ σ =
      evenRealInclusion (by linarith : s ≤ s + 1) σsq₁ := by
    rw [← hσ_eq, ← evenRealInclusion_evenRealAlgMul hs12 (by linarith : s ≤ s + 1) σ₁ σ₁]
  have hH_eq : opHEps hA s hε1 (evenRealAlgMul hs12 σ σ) =
      evenRealInclusion (by linarith : s - 1 ≤ s) w₁ := by
    rw [hsq_eq]
    apply Subtype.ext; apply (weightedFourierEquiv (s - 1)).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opHEps hA s hε1
        (evenRealInclusion (by linarith : s ≤ s + 1) σsq₁),
      weightedFourierEquiv_evenRealInclusion (by linarith : s ≤ s + 1) σsq₁,
      weightedFourierEquiv_evenRealInclusion (by linarith : s - 1 ≤ s) w₁,
      Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ))
        (wf_copy (by ring : (s + 1) - 1 = s) (opHEps hA (s + 1) hε1 σsq₁))),
      weightedFourierEquiv_opHEps hA (s + 1) hε1 σsq₁] with ξ a1 a2 b1 b2 b3
    simp only [weightedFourierEquiv_apply] at a1 a2 b1 b2 b3 ⊢
    rw [a1, a2, b1]
    have bw : 𝓕 ((w₁ : H^{s}(ℝ)).toLp) ξ =
        𝓕 ((opHEps hA (s + 1) hε1 σsq₁ : H^{(s + 1) - 1}(ℝ)).toLp) ξ := by
      dsimp only [w₁]; exact b2
    rw [bw, b3, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; rw [Complex.ofReal_inj]
    have hpow : (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) * (1 + ξ ^ 2) ^ ((s - (s + 1)) / 2) =
        (1 + ξ ^ 2) ^ ((s - 1 - s) / 2) * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      congr 1; ring
    linear_combination rescaleSymbol hpH ε (2 * Real.pi * ξ) * hpow
  have hmul_eq : evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
        (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
        σ (opHEps hA s hε1 (evenRealAlgMul hs12 σ σ)) =
      evenRealInclusion (by linarith : s - 1 ≤ s) (evenRealAlgMul hs12 σ w₁) := by
    rw [hH_eq, evenRealMul_evenRealInclusion_right, evenRealAlgMul_def,
      evenRealInclusion_evenRealMul]
  rw [hmul_eq, opGEps_comp_evenRealInclusion, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := (opGEps0 hA s ε).le_of_opNorm_le (hG ε) (evenRealAlgMul hs12 σ w₁)
  have h2 := norm_evenRealAlgMul_le hs12 σ w₁
  have h3 : ‖w₁‖ ≤ C_H * ‖σsq₁‖ := by
    dsimp only [w₁]; rw [LinearIsometryEquiv.norm_map]
    exact (opHEps hA (s + 1) hε1).le_of_opNorm_le (hH ε hε1) σsq₁
  calc (1 / 2 : ℝ) * ‖opGEps0 hA s ε (evenRealAlgMul hs12 σ w₁)‖
      ≤ (1 / 2 : ℝ) * (C_G * ‖evenRealAlgMul hs12 σ w₁‖) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * ‖σ‖ * ‖w₁‖)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * ‖σ‖ * (C_H * ‖σsq₁‖))) := by gcongr
    _ = _ := by ring

theorem isAdmissibleTrilinearOp_hpT_pos {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ} (hs1 : 1 ≤ s)
    (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 1 (hpT_pos hA hs1) := by
  obtain ⟨C_G, hC_G, hG⟩ := exists_norm_opGEps_le hA s
  obtain ⟨C_H, hC_H, hH⟩ := exists_norm_opHEps_le hA s
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  set K_mul := selbergTesfahunConst s (s - 1) (-(s - 1))
  set K_alg := selbergTesfahunConst s s (-s)
  have hK_mul := selbergTesfahunConst_nonneg s (s - 1) (-(s - 1))
  have hK_alg := selbergTesfahunConst_nonneg s s (-s)
  obtain ⟨C_T, hC_T, hT_sol⟩ := exists_norm_hpT_pos_soliton_le hA hs1 γ
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨by norm_num, ⟨(1 / 2 : ℝ) * C_G * K_mul * C_H * K_alg, by positivity,
    fun ε hε0 hε1 ↦ ?_⟩, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [rescaleTrilinear_hpT_pos hA hs1 hε0 hε1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    let prodVec := evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
      (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
      f (opHEps hA s hε1 (evenRealAlgMul hs12 g h))
    have h1 := (opGEps hA s hε0 hε1).le_of_opNorm_le (hG ε hε0 hε1) prodVec
    have h2 := norm_evenRealMul_le (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
      (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
      f (opHEps hA s hε1 (evenRealAlgMul hs12 g h))
    have h3 := (opHEps hA s hε1).le_of_opNorm_le (hH ε hε1) (evenRealAlgMul hs12 g h)
    have h4 := norm_evenRealAlgMul_le hs12 g h
    calc (1 / 2 : ℝ) * ‖opGEps hA s hε0 hε1 prodVec‖
        ≤ (1 / 2 : ℝ) * (C_G * |ε| ^ (-(1 : ℝ)) * ‖prodVec‖) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (C_G * |ε| ^ (-(1 : ℝ)) *
            (K_mul * ‖f‖ * ‖opHEps hA s hε1 (evenRealAlgMul hs12 g h)‖)) := by
          dsimp only [prodVec]; gcongr
      _ ≤ (1 / 2 : ℝ) * (C_G * |ε| ^ (-(1 : ℝ)) * (K_mul * ‖f‖ * (C_H * ‖evenRealAlgMul hs12 g h‖)))
          := by gcongr
      _ ≤ (1 / 2 : ℝ) * (C_G * |ε| ^ (-(1 : ℝ)) * (K_mul * ‖f‖ * (C_H * (K_alg * ‖g‖ * ‖h‖))))
          := by gcongr
      _ = _ := by ring
  · have hlim : Tendsto (fun ε : ℝ ↦ |ε| * C_T) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const C_T
    refine squeeze_zero' (Eventually.of_forall fun ε ↦ by split_ifs <;> positivity) ?_ hlim
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0
      zero_lt_one))] with ε hε
    rcases hε with ⟨hε0, hball⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    simp only [dite_eq_left hε0]
    exact mul_le_mul_of_nonneg_left (hT_sol ε hε0 hball.le) (abs_nonneg ε)

theorem isAdmissibleTrilinearOp_hpT {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ} (hs1 : 1 ≤ s)
    (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 1 (hpT hA hs1) := by
  have hpos := isAdmissibleTrilinearOp_hpT_pos hA hs1 γ
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨hpos.st_lt_two, ?_, ?_⟩
  · obtain ⟨C, hC, hb⟩ := hpos.exists_opNorm_bound
    refine ⟨C, hC, fun ε hε h1 ↦ ?_⟩
    have hbn := hb ε hε h1
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [rescaleTrilinear_hpT_apply hA hs1 hε, norm_neg]
    exact (norm_rescaleTrilinear_le (hpT_pos hA hs1) hε f g h).trans (by gcongr)
  · refine hpos.tendsto_soliton.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp only [dite_eq_left hε, rescaleTrilinear_hpT_apply hA hs1 hε, norm_neg]

/-- Surface elevation `η = K⁻¹(ω v - v^2 / 2) ∈ H_e^{s - 1}(ℝ)` in the HP system. -/
def hpEta {s : ℝ} (hs1 : 1 ≤ s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    EvenRealBesselSpace (s - 1) :=
  let _ := hs1
  whithamKInvOp s (ω • v - (1 / 2 : ℝ) • evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v)

/-- The coupled Hur–Pandey (HP) travelling-wave system Eq. (1.2) (`K_c = K`,
`K_a = K_b = K_d = 1`) for `s ≥ 1`:
`-ω η + v + η v = 0` in `H_e^{s - 1}(ℝ)` and `-ω v + K η + v^2 / 2 = 0` in `H_e^s(ℝ)`. -/
def SolvesHpTravellingSys {s : ℝ} (hs1 : 1 ≤ s) (ω : ℝ)
    (η : EvenRealBesselSpace (s - 1)) (v : EvenRealBesselSpace s) : Prop :=
  (-(ω) • η + evenRealInclusion (by linarith : s - 1 ≤ s) v +
      evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
        (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1))
        η v = 0) ∧
    (-(ω) • v + whithamKSmoothOp s η +
      (1 / 2 : ℝ) • evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v = 0)

private lemma hp_smooth_eq_opG {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) (s : ℝ)
    (z : EvenRealBesselSpace (s - 1)) :
    whithamKSmoothOp s z = opG hA s z := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_whithamKSmoothOp s z,
    weightedFourierEquiv_opG hA s z] with ξ h1 h2
  simp only [weightedFourierEquiv_apply] at h1 h2 ⊢
  rw [h1, h2]; norm_num [hpG]

private lemma hp_Kinv_eq_opH {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) (s : ℝ)
    (u : EvenRealBesselSpace s) :
    whithamKInvOp s u = opH hA s u := by
  apply Subtype.ext; apply (weightedFourierEquiv (s - 1)).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_whithamKInvOp s u,
    weightedFourierEquiv_opH hA s u] with ξ h1 h2
  simp only [weightedFourierEquiv_apply] at h1 h2 ⊢
  rw [h1, h2]; rfl

private lemma hp_opF_eq {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1) {s : ℝ}
    (hs12 : (1 / 2 : ℝ) < s) (v : EvenRealBesselSpace s) :
    opF hA s (evenRealAlgMul hs12 v v) = (1 / 2 : ℝ) • evenRealAlgMul hs12 v v := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_opF hA s (evenRealAlgMul hs12 v v),
    coe_wf_smul s (1 / 2 : ℝ) (evenRealAlgMul hs12 v v)] with ξ h1 h2
  simp only [weightedFourierEquiv_apply] at h1 h2 ⊢
  rw [h1, h2]; norm_num [hpF]

private lemma hp_evenRealMul_eta_comm {s : ℝ} (hs1 : 1 ≤ s)
    (η : EvenRealBesselSpace (s - 1)) (v : EvenRealBesselSpace s) :
    evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
        (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1)) η v =
      evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
        (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1)) v η :=
  evenRealMul_comm _ _ _ _ η v

private lemma hp_module_helper {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (a b c d e : E) :
    -(ω) • (ω • a - (1 / 2 : ℝ) • c) + b + (ω • d - e) =
      -(((ω ^ 2) • a - b) - (ω • ((1 / 2 : ℝ) • c) + ω • d + -e)) := by
  have h1 : ω • ((1 / 2 : ℝ) • c) = ((1 / 2 : ℝ) * ω) • c := by
    rw [smul_smul]; ring_nf
  have h2 : -(ω) • (ω • a - (1 / 2 : ℝ) • c) =
      -((ω ^ 2) • a) + ((1 / 2 : ℝ) * ω) • c := by
    rw [neg_smul, smul_sub, smul_smul, smul_smul, ← pow_two]
    have hcomm : ω * (1 / 2 : ℝ) = (1 / 2 : ℝ) * ω := mul_comm _ _
    rw [hcomm]; abel
  rw [h1, h2]
  abel

private lemma hpT_eq_neg_smul {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) (hs12 : (1 / 2 : ℝ) < s) (v : EvenRealBesselSpace s) :
    -((1 / 2 : ℝ) • opG hA s (evenRealMul (by linarith : s - 1 ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - 1)) (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
        v (opH hA s (evenRealAlgMul hs12 v v)))) =
      hpT hA hs1 v v v := by
  simp only [hpT, neg_apply, hpT_pos_apply]

private lemma hp_travelling_eq1_id {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) (hs12 : (1 / 2 : ℝ) < s) (hs_sh : (1 : ℝ) / 2 ≤ s)
    (ω : ℝ) (v : EvenRealBesselSpace s) :
    whithamKSmoothOp s (-(ω) • hpEta hs1 ω v +
        evenRealInclusion (by linarith : s - 1 ≤ s) v +
        evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
          (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1))
          (hpEta hs1 ω v) v) =
      -(((ω ^ 2) • v - opM hA s (opM hA s v)) -
        (ω • opF hA s (evenRealAlgMul hs12 v v) + ω • bilinearGH hA hs12 hs_sh v v +
          hpT hA hs1 v v v)) := by
  have h_lin :
      whithamKSmoothOp s (-(ω) • hpEta hs1 ω v) =
        -(ω) • (ω • v - (1 / 2 : ℝ) • evenRealAlgMul hs12 v v) := by
    rw [map_smul, hpEta, whithamKSmoothOp_whithamKInvOp]
  have h_v :
      whithamKSmoothOp s (evenRealInclusion (by linarith : s - 1 ≤ s) v) =
        whithamKOp s v :=
    whithamKSmoothOp_evenRealInclusion s v
  have h_nl :
      whithamKSmoothOp s (evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
          (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1))
          (hpEta hs1 ω v) v) =
        ω • bilinearGH hA hs12 hs_sh v v -
          (1 / 2 : ℝ) • opG hA s (evenRealMul (by linarith : s - 1 ≤ s) le_rfl
            (by linarith : 0 ≤ s + (s - 1)) (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
            v (opH hA s (evenRealAlgMul hs12 v v))) := by
    have hη_split : hpEta hs1 ω v =
        ω • opH hA s v - (1 / 2 : ℝ) • opH hA s (evenRealAlgMul hs12 v v) := by
      rw [hpEta, map_sub, map_smul, map_smul, hp_Kinv_eq_opH hA s, hp_Kinv_eq_opH hA s]
    rw [hp_evenRealMul_eta_comm hs1, hp_smooth_eq_opG hA s, hη_split, map_sub, map_smul, map_smul,
      map_sub, map_smul, map_smul, (bilinearGH_apply hA hs12 hs_sh v v).symm]
  rw [map_add, map_add, h_lin, h_v, h_nl, opM_opM_eq_whithamKOp hA s v, hp_opF_eq hA hs12 v,
    ← hpT_eq_neg_smul hA hs1 hs12 v]
  exact hp_module_helper ω v (whithamKOp s v) (evenRealAlgMul hs12 v v)
    (bilinearGH hA hs12 hs_sh v v)
    ((1 / 2 : ℝ) • opG hA s (evenRealMul (by linarith : s - 1 ≤ s) le_rfl
      (by linarith : 0 ≤ s + (s - 1)) (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1))
      v (opH hA s (evenRealAlgMul hs12 v v))))

/-- Exact equivalence between the coupled HP system Eq. (1.2) and Eq. (1.3) with sign-corrected
`hpT`. -/
theorem solvesHpTravellingSys_iff_solvesSolitaryEq {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) (ω : ℝ)
    (η : EvenRealBesselSpace (s - 1)) (v : EvenRealBesselSpace s) :
    SolvesHpTravellingSys hs1 ω η v ↔
      η = hpEta hs1 ω v ∧
        SolvesSolitaryEq hA (by linarith : (1 / 2 : ℝ) < s) (by linarith : (1 : ℝ) / 2 ≤ s)
          (hpT hA hs1) ω v := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hs_sh : (1 : ℝ) / 2 ≤ s := by linarith
  have heq2 : (-(ω) • v + whithamKSmoothOp s η +
        (1 / 2 : ℝ) • evenRealAlgMul hs12 v v = 0) ↔ η = hpEta hs1 ω v := by
    constructor
    · intro h2
      rw [neg_smul] at h2
      apply whithamKSmoothOp_injective s
      rw [hpEta, whithamKSmoothOp_whithamKInvOp]
      apply eq_of_sub_eq_zero
      exact (by abel :
        whithamKSmoothOp s η - (ω • v - (1 / 2 : ℝ) • evenRealAlgMul hs12 v v) =
          -(ω • v) + whithamKSmoothOp s η + (1 / 2 : ℝ) • evenRealAlgMul hs12 v v).trans h2
    · rintro rfl; rw [neg_smul, hpEta, whithamKSmoothOp_whithamKInvOp]; abel
  rw [SolvesHpTravellingSys, heq2]
  refine ⟨fun ⟨h1, hη⟩ ↦ ⟨hη, ?_⟩, fun ⟨hη, hsol⟩ ↦ ⟨?_, hη⟩⟩
  · subst hη
    have h1' := congrArg (whithamKSmoothOp s) h1
    rw [map_zero, hp_travelling_eq1_id hA hs1 hs12 hs_sh ω v, neg_eq_zero, sub_eq_zero] at h1'
    exact (solvesSolitaryEq_iff ..).mpr h1'
  · subst hη
    apply whithamKSmoothOp_injective s
    rw [map_zero, hp_travelling_eq1_id hA hs1 hs12 hs_sh ω v, neg_eq_zero, sub_eq_zero]
    exact (solvesSolitaryEq_iff ..).mp hsol

/-- Existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation of solitary and
coupled travelling waves for the Hur–Pandey (HP) system Eq. (1.2) for `s ≥ 1`. -/
theorem hp_travelling_wave_existence {s : ℝ} (hs1 : 1 ≤ s) :
    let γ : ℝ := 9 / 2
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton γ s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        let v := (ε ^ 2) • evenRealDilation s hε (V ε)
        let η := hpEta hs1 (waveSpeed whithamM ε) v
        SolvesHpTravellingSys hs1 (waveSpeed whithamM ε) η v ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton γ s) r, ∀ η' : EvenRealBesselSpace (s - 1),
          SolvesHpTravellingSys hs1 (waveSpeed whithamM ε) η'
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε ∧ η' = η) ∧
        ‖V ε - kdvSoliton γ s‖ ≤ C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, _hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_hp
  have hT := isAdmissibleTrilinearOp_hpT hA hs1 (gamma whithamM hpF hpG hpH)
  obtain ⟨C_T, hC_T, hTbd⟩ :=
    exists_norm_hpT_pos_soliton_le hA hs1 (gamma whithamM hpF hpG hpH)
  have hT_sol : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (hpT hA hs1) hε (kdvSoliton (gamma whithamM hpF hpG hpH) s)
        (kdvSoliton (gamma whithamM hpF hpG hpH) s)
        (kdvSoliton (gamma whithamM hpF hpG hpH) s)‖ ≤ C :=
    ⟨C_T, hC_T, fun ε hε h1 ↦ by
      rw [rescaleTrilinear_hpT_apply hA hs1 hε, norm_neg]
      exact hTbd ε hε h1⟩
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, ?_, hVcont, fun ε hε_mem hε ↦ ?_⟩
  · simpa only [hp_gamma_eq] using hV0
  · obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
    have hsol' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
      (hpT hA hs1) (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε (V ε))).mp hsol
    refine ⟨?_, ?_, ?_⟩
    · exact (solvesHpTravellingSys_iff_solvesSolitaryEq hA hs1
        (waveSpeed whithamM ε) _ _).mpr ⟨rfl, hsol'⟩
    · intro V' hV' η' hsys'
      rw [hp_gamma_eq] at huniq
      have ⟨hη', hsol''⟩ := (solvesHpTravellingSys_iff_solvesSolitaryEq hA hs1
        (waveSpeed whithamM ε) η' ((ε ^ 2) • evenRealDilation s hε V')).mp hsys'
      have hsolG'' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
        (hpT hA hs1) (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε V')).mpr hsol''
      have hVeq : V' = V ε := huniq V' hV' hsolG''
      exact ⟨hVeq, hη'.trans (congrArg (fun u ↦ hpEta hs1 (waveSpeed whithamM ε)
        ((ε ^ 2) • evenRealDilation s hε u)) hVeq)⟩
    · simpa only [hp_gamma_eq, show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using
        hrate

/-- Solitary-wave existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation for
Eq. (1.3) with the literal HP cubic term `hpT_pos` (`draft_03.tex:1785`). -/
theorem hp_solitary_existence_pos {s : ℝ} (hs1 : 1 ≤ s) :
    ∃ ξ₁ > 0, ∃ hA : IsAdmissibleSymbolQuadruple whithamM hpF hpG hpH ξ₁ 0 1,
      ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
        0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
        V 0 = kdvSoliton (9 / 2) s ∧ ContinuousAt V 0 ∧
        (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
          SolvesSolitaryEq hA (by linarith) (by linarith) (hpT_pos hA hs1)
            (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
          (∀ V' ∈ Metric.closedBall (kdvSoliton (9 / 2) s) r,
            SolvesSolitaryEq hA (by linarith) (by linarith) (hpT_pos hA hs1)
              (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
          ‖V ε - kdvSoliton (9 / 2) s‖ ≤ C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_hp
  have hT := isAdmissibleTrilinearOp_hpT_pos hA hs1 (gamma whithamM hpF hpG hpH)
  have hT_sol := exists_norm_hpT_pos_soliton_le hA hs1 (gamma whithamM hpF hpG hpH)
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ξ₁, hξ₁, hA, ε₀, r, V, C, hε₀, hε₁, hr, hC, ?_, hVcont, fun ε hε_mem hε ↦ ?_⟩
  · simpa only [hp_gamma_eq] using hV0
  · obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
    rw [hp_gamma_eq] at huniq hrate
    exact ⟨(solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mp hsol,
      fun V' hV' hsol' ↦ huniq V' hV'
        ((solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mpr hsol'),
      by simpa only [show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using hrate⟩

end HpModel

end Papers.arxiv_2011_09543

end
