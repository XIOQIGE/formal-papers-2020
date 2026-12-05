/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Schiela, Matthias Stöcklein, Martin
   Weiser, "A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning",
   arXiv:2012.01848, https://arxiv.org/abs/2012.01848, DOI: https://doi.org/10.1137/20m1380739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01848.GeneralPDP

/-!
# General PDP Quotient-Space Bridge and Infinite-Dimensional `lp 2` Witness

Bridges Section 3 (`Papers.arxiv_2012_01848.GeneralPDP`) of Schiela, Stöcklein, and Weiser,
*A primal dual projection algorithm for efficient constraint preconditioning* (`arXiv:2012.01848`),
to the quotient-space surrogate form `Optimization.quotientSurrogateForm` and minimal coset
representative `Optimization.quotientRep` on `X ⧸ ker P` (`QuotientGradient`), together with a
genuine infinite-dimensional `lp 2` PDP iteration witness:

1. **Quotient-space bridge**: proves `mkQ (δx) = mkQ (δy)`, identifies `pdpSurrogateDir` with
   `quotientRep (ker P) Vt bt`, expresses `pdpPrimalDir` as `P (quotientRep ...)`, and equates both
   the variational pairing `quotientSurrogateForm [δy] [z] = -((ℓ₀ + b x) (P z))` and the exact
   line-search step `pdpLineStep = quotientSurrogateForm [δx] [δx] / b δx δx`.
2. **Infinite-dimensional `lp 2` witness**: constructs an oblique (non-orthogonal) idempotent
   projection `P`, closed surrogate `Vt ≠ range P` with `ker P ⊓ Vt ≠ ⊥` and `range P ≤ ker P ⊔ Vt`,
   and nondiagonal coercive forms `b ≠ bt` on `lp (fun _ : ℕ ↦ ℝ) 2`, certifying strict energy
   error decrease and Energy Pythagoras after one PDP step.

## Main declarations

- `Papers.arxiv_2012_01848.mkQ_pdpPrimalDir`
- `Papers.arxiv_2012_01848.pdpSurrogateDir_eq_quotientRep`
- `Papers.arxiv_2012_01848.pdpPrimalDir_eq_P_quotientRep`
- `Papers.arxiv_2012_01848.apply_quotientSurrogateForm_mkQ_pdpSurrogateDir`
- `Papers.arxiv_2012_01848.pdpLineStep_eq_quotientSurrogateForm_div`
- `Papers.arxiv_2012_01848.exists_pdpSeq_lp_two_witness`

## Source correspondence

Read against `paper_arxiv.tex`, Sections 3–4
(lines 534–572, 591–692):
- Quotient-space bridge for `\label{alg:PDP}`, and
  `\label{eq:preconditioner}`: `Papers.arxiv_2012_01848.mkQ_pdpPrimalDir`,
  `Papers.arxiv_2012_01848.pdpSurrogateDir_eq_quotientRep`,
  `Papers.arxiv_2012_01848.pdpPrimalDir_eq_P_quotientRep`,
  `Papers.arxiv_2012_01848.apply_quotientSurrogateForm_mkQ_pdpSurrogateDir`,
  `Papers.arxiv_2012_01848.pdpLineStep_eq_quotientSurrogateForm_div`.
- Non-finite-dimensional domain witness for Section 3: `exists_pdpSeq_lp_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization

/-! ### Bridge to Quotient Surrogate Form and Minimal Coset Representatives -/

section QuotientBridge

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Under `P.comp P = P`, `pdpPrimalDir` and `pdpSurrogateDir` represent the exact same coset in
`X ⧸ ker P`. -/
theorem mkQ_pdpPrimalDir {P : X →L[ℝ] X} (hP : P.comp P = P) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    (LinearMap.ker P.toLinearMap).mkQ (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) =
      (LinearMap.ker P.toLinearMap).mkQ (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) := by
  set W := LinearMap.ker P.toLinearMap
  set dy := pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x
  have hker : P dy - dy ∈ W := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      ← ContinuousLinearMap.comp_apply, hP, sub_self]
  have h0 : W.mkQ (P dy - dy) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hker
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- Under `P.comp P = P` and `range P ≤ ker P ⊔ Vt`, `pdpSurrogateDir` is the canonical
`bt`-minimal coset representative `quotientRep` of `[pdpSurrogateDir]` in `X ⧸ ker P`. -/
theorem pdpSurrogateDir_eq_quotientRep {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x =
      quotientRep (LinearMap.ker P.toLinearMap) Vt bt
        (ContinuousLinearMap.isClosed_ker P) hVt (sup_eq_top_of_range_proj_le hP hsub) hbt
        ((LinearMap.ker P.toLinearMap).mkQ (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x)) := by
  refine eq_quotientRep_of_orth (LinearMap.ker P.toLinearMap) Vt
    (ContinuousLinearMap.isClosed_ker P) hVt (sup_eq_top_of_range_proj_le hP hsub) hbt
    (pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x) rfl fun u hu ↦ ?_
  rcases hu with ⟨huW, huVt⟩
  have hPu : P u = 0 := huW
  rw [apply_bt_pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x huVt, hPu, map_zero, neg_zero]

/-- Bridge identity expressing `pdpPrimalDir` as `P` applied to `quotientRep` on `X ⧸ ker P`. -/
theorem pdpPrimalDir_eq_P_quotientRep {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x =
      P (quotientRep (LinearMap.ker P.toLinearMap) Vt bt
        (ContinuousLinearMap.isClosed_ker P) hVt (sup_eq_top_of_range_proj_le hP hsub) hbt
        ((LinearMap.ker P.toLinearMap).mkQ (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x))) := by
  rw [pdpPrimalDir_def, ← pdpSurrogateDir_eq_quotientRep hP hVt hsub ℓ₀ b bt hbt x]

/-- Quotient variational characterization: the `quotientSurrogateForm` pairing with
`[pdpSurrogateDir]` equals the negative reduced gradient `-((ℓ₀ + b x) (P z))`. -/
theorem apply_quotientSurrogateForm_mkQ_pdpSurrogateDir {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x z : X) :
    quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt bt
      (ContinuousLinearMap.isClosed_ker P) hVt (sup_eq_top_of_range_proj_le hP hsub) hbt
      ((LinearMap.ker P.toLinearMap).mkQ (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x))
      ((LinearMap.ker P.toLinearMap).mkQ z) = -((ℓ₀ + b x) (P z)) := by
  set W := LinearMap.ker P.toLinearMap
  have hW : IsClosed (W : Set X) := ContinuousLinearMap.isClosed_ker P
  have hspan : W ⊔ Vt = ⊤ := sup_eq_top_of_range_proj_le hP hsub
  rw [quotientSurrogateForm_apply, ← pdpSurrogateDir_eq_quotientRep hP hVt hsub ℓ₀ b bt hbt x]
  set r := quotientRep W Vt bt hW hVt hspan hbt (W.mkQ z)
  have hr_mem : r ∈ Vt := quotientRep_mem W Vt bt hW hVt hspan hbt (W.mkQ z)
  have hr_mk : W.mkQ r = W.mkQ z := mkQ_quotientRep W Vt bt hW hVt hspan hbt (W.mkQ z)
  have hdiff_ker : r - z ∈ W :=
    (Submodule.Quotient.mk_eq_zero W).mp (by rw [← W.mkQ_apply, map_sub, hr_mk, sub_self])
  have hPr : P r = P z := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hdiff_ker
    exact hdiff_ker
  rw [apply_bt_pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x hr_mem, hPr]

/-- Quotient representation of `pdpLineStep` when `b` is coercive on `range P` and `δx(x) ≠ 0`:
`pdpLineStep` equals `quotientSurrogateForm [δx] [δx] / b δx δx`. -/
theorem pdpLineStep_eq_quotientSurrogateForm_div {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {x : X}
    (hdx : pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x ≠ 0) :
    let W := LinearMap.ker P.toLinearMap
    let dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
    pdpLineStep P Vt ℓ₀ b bt hVt hbt x =
      quotientSurrogateForm W Vt bt (ContinuousLinearMap.isClosed_ker P) hVt
        (sup_eq_top_of_range_proj_le hP hsub) hbt (W.mkQ dx) (W.mkQ dx) / b dx dx := by
  dsimp only
  rw [pdpLineStep_eq_div P Vt ℓ₀ hbV bt hVt hbt hdx,
    mkQ_pdpPrimalDir hP Vt ℓ₀ b bt hVt hbt x,
    quotientSurrogateForm_apply,
    ← pdpSurrogateDir_eq_quotientRep hP hVt hsub ℓ₀ b bt hbt x,
    grad_pdpPrimalDir_eq_neg_surrogate, neg_neg]

end QuotientBridge

/-! ### Genuine Infinite-Dimensional `lp 2` Witness -/

section InfiniteDimWitness

private abbrev LpTwo := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def lpBasis (n : ℕ) : LpTwo := lp.single 2 n (1 : ℝ)

private lemma inner_lpBasis_left (n : ℕ) (x : LpTwo) :
    ⟪lpBasis n, x⟫_ℝ = x n := by
  rw [lp.inner_eq_tsum]
  refine HasSum.tsum_eq ?_
  have heq : (fun k : ℕ ↦ ⟪(lpBasis n k : ℝ), x k⟫_ℝ) = fun k : ℕ ↦ if k = n then x n else 0 :=
    funext fun k ↦ by by_cases hk : k = n <;> simp [lpBasis, hk]
  rw [heq]
  exact hasSum_ite_eq n (x n)

private lemma inner_lpBasis_self (n m : ℕ) :
    ⟪lpBasis n, lpBasis m⟫_ℝ = if n = m then 1 else 0 := by
  rw [inner_lpBasis_left]
  by_cases h : n = m <;> simp [lpBasis, h]

private noncomputable def lpWitnessProj : LpTwo →L[ℝ] LpTwo :=
  ContinuousLinearMap.id ℝ LpTwo -
    (innerSL ℝ (lpBasis 0)).smulRight (lpBasis 0 + lpBasis 1) -
    (innerSL ℝ (lpBasis 2)).smulRight (lpBasis 2)

private lemma lpWitnessProj_apply (u : LpTwo) :
    lpWitnessProj u =
      u - ⟪lpBasis 0, u⟫_ℝ • (lpBasis 0 + lpBasis 1) - ⟪lpBasis 2, u⟫_ℝ • lpBasis 2 := rfl

private noncomputable def lpWitnessVt : Submodule ℝ LpTwo :=
  LinearMap.ker (innerSL ℝ (lpBasis 0 - lpBasis 3)).toLinearMap

private noncomputable def lpInnerForm : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ := innerSL ℝ

private noncomputable def lpWitnessB : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ :=
  lpInnerForm +
    (2 : ℝ) • ((innerSL ℝ (lpBasis 1)).smulRight (innerSL ℝ (lpBasis 1)))

private lemma lpWitnessB_apply (u v : LpTwo) :
    lpWitnessB u v = ⟪u, v⟫_ℝ + 2 * (⟪lpBasis 1, u⟫_ℝ * ⟪lpBasis 1, v⟫_ℝ) := by
  dsimp only [lpWitnessB, lpInnerForm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  rfl

private noncomputable def lpWitnessBt : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ :=
  (2 : ℝ) • lpInnerForm +
    (innerSL ℝ (lpBasis 1)).smulRight (innerSL ℝ (lpBasis 3)) +
    (innerSL ℝ (lpBasis 3)).smulRight (innerSL ℝ (lpBasis 1))

private lemma lpWitnessBt_apply (u v : LpTwo) :
    lpWitnessBt u v =
      2 * ⟪u, v⟫_ℝ + ⟪lpBasis 1, u⟫_ℝ * ⟪lpBasis 3, v⟫_ℝ +
        ⟪lpBasis 3, u⟫_ℝ * ⟪lpBasis 1, v⟫_ℝ := by
  dsimp only [lpWitnessBt, lpInnerForm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  rfl

private lemma lpWitnessProj_props :
    let V := LinearMap.range lpWitnessProj.toLinearMap
    let W := LinearMap.ker lpWitnessProj.toLinearMap
    ¬ FiniteDimensional ℝ LpTwo ∧
      lpWitnessProj.comp lpWitnessProj = lpWitnessProj ∧
      IsClosed (lpWitnessVt : Set LpTwo) ∧
      lpBasis 1 ∈ V ∧
      (∃ v ∈ V, ∃ w ∈ W, ⟪v, w⟫_ℝ ≠ 0) ∧
      lpWitnessVt ≠ V ∧ (W ⊓ lpWitnessVt) ≠ ⊥ ∧ V ≤ W ⊔ lpWitnessVt := by
  dsimp only
  let e₀ := lpBasis 0; let e₁ := lpBasis 1; let e₂ := lpBasis 2; let e₃ := lpBasis 3
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := inner_lpBasis_self 0 0
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := inner_lpBasis_self 0 1
  have h02 : ⟪e₀, e₂⟫_ℝ = 0 := inner_lpBasis_self 0 2
  have h03 : ⟪e₀, e₃⟫_ℝ = 0 := inner_lpBasis_self 0 3
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := inner_lpBasis_self 1 0
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := inner_lpBasis_self 1 1
  have h20 : ⟪e₂, e₀⟫_ℝ = 0 := inner_lpBasis_self 2 0
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := inner_lpBasis_self 2 1
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := inner_lpBasis_self 2 2
  have h23 : ⟪e₂, e₃⟫_ℝ = 0 := inner_lpBasis_self 2 3
  have h30 : ⟪e₃, e₀⟫_ℝ = 0 := inner_lpBasis_self 3 0
  have h31 : ⟪e₃, e₁⟫_ℝ = 0 := inner_lpBasis_self 3 1
  have h32 : ⟪e₃, e₂⟫_ℝ = 0 := inner_lpBasis_self 3 2
  have h33 : ⟪e₃, e₃⟫_ℝ = 1 := inner_lpBasis_self 3 3
  have hinf : ¬ FiniteDimensional ℝ LpTwo := fun hfd ↦ by
    have horth : Orthonormal ℝ lpBasis := by rw [orthonormal_iff_ite]; exact inner_lpBasis_self
    have hle : Cardinal.aleph0 ≤ Module.rank ℝ LpTwo := by
      simpa using horth.linearIndependent.cardinal_le_rank
    exact not_lt_of_ge hle (Module.rank_lt_aleph0 ℝ LpTwo)
  have hP : lpWitnessProj.comp lpWitnessProj = lpWitnessProj := ContinuousLinearMap.ext fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, lpWitnessProj_apply, lpWitnessProj_apply]
    dsimp only [e₀, e₁, e₂] at h00 h01 h02 h20 h21 h22
    simp only [inner_sub_right, inner_add_right, inner_smul_right, h00, h01, h02, h20, h21, h22]
    module
  have hVt : IsClosed (lpWitnessVt : Set LpTwo) :=
    ContinuousLinearMap.isClosed_ker (innerSL ℝ (e₀ - e₃))
  have he₁_V : e₁ ∈ LinearMap.range lpWitnessProj.toLinearMap :=
    ⟨e₁, by rw [ContinuousLinearMap.coe_coe, lpWitnessProj_apply, h01, h21]; simp⟩
  have he₃_V : e₃ ∈ LinearMap.range lpWitnessProj.toLinearMap :=
    ⟨e₃, by rw [ContinuousLinearMap.coe_coe, lpWitnessProj_apply, h03, h23]; simp⟩
  have he₀₁_W : e₀ + e₁ ∈ LinearMap.ker lpWitnessProj.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lpWitnessProj_apply,
      inner_add_right, inner_add_right, h00, h01, h20, h21]
    module
  have he₂_W : e₂ ∈ LinearMap.ker lpWitnessProj.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lpWitnessProj_apply, h02, h22]
    module
  refine ⟨hinf, hP, hVt, he₁_V, ⟨e₁, he₁_V, e₀ + e₁, he₀₁_W, ?_⟩, ?_, ?_, ?_⟩
  · rw [inner_add_right, h10, h11]; norm_num
  · intro heq
    have he₃_Vt : e₃ ∈ lpWitnessVt := heq.symm ▸ he₃_V
    rw [lpWitnessVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_sub_left, h03, h33] at he₃_Vt
    norm_num at he₃_Vt
  · intro hbot
    have he₂_Vt : e₂ ∈ lpWitnessVt := by
      rw [lpWitnessVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_left, h02, h32]
      norm_num
    have hmem : e₂ ∈ (⊥ : Submodule ℝ LpTwo) := hbot ▸ ⟨he₂_W, he₂_Vt⟩
    rw [Submodule.mem_bot] at hmem
    have hval := congr_arg (fun w : LpTwo ↦ w 2) hmem
    simp [e₂, lpBasis] at hval
  · have htop : LinearMap.ker lpWitnessProj.toLinearMap ⊔ lpWitnessVt = ⊤ := by
      rw [eq_top_iff]
      intro u _
      let α : ℝ := ⟪e₀ - e₃, u⟫_ℝ
      have hpair : ⟪e₀ - e₃, e₀ + e₁⟫_ℝ = 1 := by
        rw [inner_sub_left, inner_add_right, inner_add_right, h00, h01, h30, h31]; ring
      have hrem : u - α • (e₀ + e₁) ∈ lpWitnessVt := by
        rw [lpWitnessVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_right, inner_smul_right, hpair, mul_one, sub_self]
      rw [← add_sub_cancel (α • (e₀ + e₁)) u]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ α he₀₁_W))
        (Submodule.mem_sup_right hrem)
    exact le_top.trans_eq htop.symm

private lemma lpWitnessB_coercive (u : LpTwo) : 1 * ‖u‖ * ‖u‖ ≤ lpWitnessB u u := by
  rw [lpWitnessB_apply, one_mul, ← sq, ← real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ⟪lpBasis 1, u⟫_ℝ]

private lemma lpWitnessBt_coercive (u : LpTwo) : 1 * ‖u‖ * ‖u‖ ≤ lpWitnessBt u u := by
  let e₁ := lpBasis 1; let e₃ := lpBasis 3
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := inner_lpBasis_self 1 1
  have h13 : ⟪e₁, e₃⟫_ℝ = 0 := inner_lpBasis_self 1 3
  have h31 : ⟪e₃, e₁⟫_ℝ = 0 := inner_lpBasis_self 3 1
  have h33 : ⟪e₃, e₃⟫_ℝ = 1 := inner_lpBasis_self 3 3
  have hbessel : ⟪e₁, u⟫_ℝ ^ 2 + ⟪e₃, u⟫_ℝ ^ 2 ≤ ⟪u, u⟫_ℝ := by
    have hnn : 0 ≤ ⟪u - ⟪e₁, u⟫_ℝ • e₁ - ⟪e₃, u⟫_ℝ • e₃,
        u - ⟪e₁, u⟫_ℝ • e₁ - ⟪e₃, u⟫_ℝ • e₃⟫_ℝ := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm e₁ u, real_inner_comm e₃ u, h11, h13, h31, h33] at hnn
    nlinarith
  rw [lpWitnessBt_apply, one_mul, ← sq, ← real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (⟪e₁, u⟫_ℝ + ⟪e₃, u⟫_ℝ)]

private lemma lpWitness_primalDir (hVt : IsClosed (lpWitnessVt : Set LpTwo))
    (hbt : IsCoercive (lpWitnessBt.bilinearComp lpWitnessVt.subtypeL lpWitnessVt.subtypeL)) :
    pdpPrimalDir lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt (lpBasis 1) =
      (-24 / 7 : ℝ) • lpBasis 1 + (9 / 7 : ℝ) • lpBasis 3 := by
  let e₀ := lpBasis 0; let e₁ := lpBasis 1; let e₂ := lpBasis 2; let e₃ := lpBasis 3
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := inner_lpBasis_self 0 0
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := inner_lpBasis_self 0 1
  have h03 : ⟪e₀, e₃⟫_ℝ = 0 := inner_lpBasis_self 0 3
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := inner_lpBasis_self 1 0
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := inner_lpBasis_self 1 1
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := inner_lpBasis_self 1 2
  have h13 : ⟪e₁, e₃⟫_ℝ = 0 := inner_lpBasis_self 1 3
  have h20 : ⟪e₂, e₀⟫_ℝ = 0 := inner_lpBasis_self 2 0
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := inner_lpBasis_self 2 1
  have h23 : ⟪e₂, e₃⟫_ℝ = 0 := inner_lpBasis_self 2 3
  have h30 : ⟪e₃, e₀⟫_ℝ = 0 := inner_lpBasis_self 3 0
  have h31 : ⟪e₃, e₁⟫_ℝ = 0 := inner_lpBasis_self 3 1
  have h33 : ⟪e₃, e₃⟫_ℝ = 1 := inner_lpBasis_self 3 3
  have hbt_symm : ∀ u v : LpTwo, lpWitnessBt u v = lpWitnessBt v u := fun u v ↦ by
    rw [lpWitnessBt_apply, lpWitnessBt_apply, real_inner_comm v u]; ring
  have hdy₀ : pdpSurrogateDir lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt e₁ =
      (-15 / 7 : ℝ) • e₁ + (9 / 7 : ℝ) • (e₀ + e₃) := by
    symm
    refine (eq_pdpSurrogateDir_iff lpWitnessProj lpWitnessVt 0 lpWitnessB hbt_symm hVt hbt e₁ _).mp
      ?_
    have hmem : (-15 / 7 : ℝ) • e₁ + (9 / 7 : ℝ) • (e₀ + e₃) ∈ lpWitnessVt := by
      rw [lpWitnessVt, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        h01, h00, h03, h31, h30, h33]
      ring
    refine ⟨hmem, ?_⟩
    have hpsd : ∀ w ∈ lpWitnessVt, 0 ≤ lpWitnessBt w w := fun w hw ↦ by
      simpa [ContinuousLinearMap.bilinearComp_apply] using hbt.apply_self_nonneg ⟨w, hw⟩
    have hset : (lpWitnessVt : Set LpTwo) = {w : LpTwo | w - 0 ∈ lpWitnessVt} := by ext w; simp
    have hfn : pdpSurrogateObj 0 lpWitnessB lpWitnessBt e₁
        (pdpMultiplier lpWitnessProj 0 lpWitnessB e₁) =
        bilinQuadratic 0
          (0 + lpWitnessB e₁ + pdpMultiplier lpWitnessProj 0 lpWitnessB e₁) lpWitnessBt :=
      funext (pdpSurrogateObj_def 0 lpWitnessB lpWitnessBt e₁
        (pdpMultiplier lpWitnessProj 0 lpWitnessB e₁))
    rw [hset, hfn]
    refine (isMinOn_bilinQuadratic_affine_iff 0
      (0 + lpWitnessB e₁ + pdpMultiplier lpWitnessProj 0 lpWitnessB e₁)
      hbt_symm hpsd (by simpa using hmem)).mpr fun v hv ↦ ?_
    have hv_eq : ⟪e₀, v⟫_ℝ = ⟪e₃, v⟫_ℝ := by
      have hv0 : ⟪e₀ - e₃, v⟫_ℝ = 0 := hv
      rwa [inner_sub_left, sub_eq_zero] at hv0
    rw [grad_add_pdpMultiplier_eq_precomp, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, zero_add, lpWitnessB_apply, lpWitnessBt_apply,
      lpWitnessProj_apply]
    dsimp only [e₀, e₁, e₂, e₃] at h11 h10 h12 h13 h31 h30 h33 hv_eq ⊢
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h11, h10, h12, h13, h31, h30, h33, hv_eq]
    ring
  rw [pdpPrimalDir_def, hdy₀, map_add, map_smul, map_smul, map_add,
    lpWitnessProj_apply, lpWitnessProj_apply, lpWitnessProj_apply]
  dsimp only [e₀, e₁, e₂, e₃] at h01 h00 h03 h21 h20 h23 ⊢
  simp only [h01, h00, h03, h21, h20, h23]
  module

/-- **Genuine infinite-dimensional Hilbert-space witness** on `lp (fun _ : ℕ ↦ ℝ) 2`:
constructs an explicit oblique (non-orthogonal) idempotent projection `P`, a closed surrogate
subspace `Vt ≠ range P` with `ker P ⊓ Vt ≠ ⊥` and `range P ≤ ker P ⊔ Vt`, symmetric coercive `b`,
non-diagonal symmetric coercive `bt ≠ b`, and initial iterate `x₀` such that the first PDP iterate
`x₁` strictly decreases the optimal `b`-energy error (while remaining strictly positive) and
satisfies exact Energy Pythagoras equality. -/
theorem exists_pdpSeq_lp_two_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (P : H →L[ℝ] H) (Vt : Submodule ℝ H) (ℓ₀ : StrongDual ℝ H) (b bt : H →L[ℝ] H →L[ℝ] ℝ)
      (hP : P.comp P = P) (hVt : IsClosed (Vt : Set H))
      (hbV : IsCoercive (b.bilinearComp
        (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
      (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : H),
      let V := LinearMap.range P.toLinearMap
      let W := LinearMap.ker P.toLinearMap
      let xStar := pdpOpt V ℓ₀ b (isClosed_range_of_proj hP) hbV x₀
      let x₁ := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ 1
      ¬ FiniteDimensional ℝ H ∧
      (∃ v ∈ V, ∃ w ∈ W, ⟪v, w⟫_ℝ ≠ 0) ∧
      Vt ≠ V ∧ (W ⊓ Vt) ≠ ⊥ ∧ V ≤ W ⊔ Vt ∧
      (∀ u v, b u v = b v u) ∧ (∀ u v, bt u v = bt v u) ∧
      bt ≠ b ∧ bt (lp.single 2 1 1) (lp.single 2 3 1) ≠ 0 ∧
      x₁ - x₀ ∈ (W ⊔ Vt) ⊓ V ∧
      0 < b (x₁ - xStar) (x₁ - xStar) ∧
      b (x₁ - xStar) (x₁ - xStar) < b (x₀ - xStar) (x₀ - xStar) ∧
      b (xStar - x₀) (xStar - x₀) =
        b (xStar - x₁) (xStar - x₁) + b (x₁ - x₀) (x₁ - x₀) := by
  dsimp only
  obtain ⟨hinf, hP, hVt, he₁_V, hobliq, hVt_ne, hinf_ne, hsub⟩ := lpWitnessProj_props
  let e₁ := lpBasis 1; let e₃ := lpBasis 3
  have hb_symm : ∀ u v : LpTwo, lpWitnessB u v = lpWitnessB v u := fun u v ↦ by
    rw [lpWitnessB_apply, lpWitnessB_apply, real_inner_comm v u]; ring
  have hbt_symm : ∀ u v : LpTwo, lpWitnessBt u v = lpWitnessBt v u := fun u v ↦ by
    rw [lpWitnessBt_apply, lpWitnessBt_apply, real_inner_comm v u]; ring
  have hbV : IsCoercive (lpWitnessB.bilinearComp
      (LinearMap.range lpWitnessProj.toLinearMap).subtypeL
      (LinearMap.range lpWitnessProj.toLinearMap).subtypeL) :=
    ⟨1, one_pos, fun u ↦ lpWitnessB_coercive u⟩
  have hbt : IsCoercive
      (lpWitnessBt.bilinearComp lpWitnessVt.subtypeL lpWitnessVt.subtypeL) :=
    ⟨1, one_pos, fun u ↦ lpWitnessBt_coercive u⟩
  let x₀ : LpTwo := e₁
  let xStar : LpTwo := pdpOpt (LinearMap.range lpWitnessProj.toLinearMap) 0 lpWitnessB
    (isClosed_range_of_proj hP) hbV x₀
  have hxStar_zero : xStar = 0 := by
    symm
    refine (eq_pdpOpt_iff 0 0 hb_symm (isClosed_range_of_proj hP) hbV x₀ 0).mp ⟨?_, ?_⟩
    · simpa using Submodule.neg_mem _ he₁_V
    · intro z _
      change bilinQuadratic 0 0 lpWitnessB 0 ≤ bilinQuadratic 0 0 lpWitnessB z
      rw [bilinQuadratic_zero, bilinQuadratic_def, zero_add, zero_apply, zero_add]
      exact mul_nonneg (by positivity)
        ((by positivity : 0 ≤ 1 * ‖z‖ * ‖z‖).trans (lpWitnessB_coercive z))
  have hdx₀ := lpWitness_primalDir hVt hbt
  have h31 : ⟪e₃, e₁⟫_ℝ = 0 := inner_lpBasis_self 3 1
  have h33 : ⟪e₃, e₃⟫_ℝ = 1 := inner_lpBasis_self 3 3
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := inner_lpBasis_self 1 1
  have h13 : ⟪e₁, e₃⟫_ℝ = 0 := inner_lpBasis_self 1 3
  have hdx₀_ne : pdpPrimalDir lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt x₀ ≠ 0 :=
    fun h0 ↦ by
      have hval : ⟪e₃,
          pdpPrimalDir lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt x₀⟫_ℝ = 0 := by
        rw [h0, inner_zero_right]
      rw [hdx₀, inner_add_right, inner_smul_right, inner_smul_right, h31, h33] at hval
      norm_num at hval
  have hω₀_pos : 0 < pdpLineStep lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt x₀ :=
    pdpLineStep_pos lpWitnessProj lpWitnessVt 0 hbV lpWitnessBt hVt hbt hdx₀_ne
  let x₁ := pdpSeq lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt x₀ 1
  have hx₁_ne_zero : x₁ ≠ 0 := fun h0 ↦ by
    have hval : ⟪e₃, x₁⟫_ℝ = 0 := by rw [h0, inner_zero_right]
    have hx₁_eq : x₁ = e₁ +
        pdpLineStep lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt x₀ •
        ((-24 / 7 : ℝ) • e₁ + (9 / 7 : ℝ) • e₃) := by
      rw [show x₁ = pdpStep lpWitnessProj lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt x₀ from rfl,
        pdpStep_def, hdx₀]
    rw [hx₁_eq, inner_add_right, inner_smul_right, inner_add_right, inner_smul_right,
      inner_smul_right, h31, h33] at hval
    linarith
  have hbt_e1_e3 : lpWitnessBt e₁ e₃ = 1 := by
    rw [lpWitnessBt_apply, h13, h11, h33, h31]; norm_num
  have hb_e1_e3 : lpWitnessB e₁ e₃ = 0 := by
    rw [lpWitnessB_apply, h13, h11]; norm_num
  refine ⟨lpWitnessProj, lpWitnessVt, 0, lpWitnessB, lpWitnessBt, hP, hVt, hbV, hbt, x₀,
    hinf, hobliq, hVt_ne, hinf_ne, hsub, hb_symm, hbt_symm, ?_, ?_,
    pdpSeq_sub_mem_ker_sup_Vt_inf_range hP lpWitnessVt 0 lpWitnessB lpWitnessBt hVt hbt x₀ 1,
    ?_, ?_, ?_⟩
  · intro hbt_eq_b
    have h := congr_arg (fun F : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ ↦ F e₁ e₃) hbt_eq_b
    change lpWitnessBt e₁ e₃ = lpWitnessB e₁ e₃ at h
    rw [hbt_e1_e3, hb_e1_e3] at h
    norm_num at h
  · change lpWitnessBt e₁ e₃ ≠ 0
    rw [hbt_e1_e3]
    exact one_ne_zero
  · change 0 < lpWitnessB (x₁ - xStar) (x₁ - xStar)
    rw [hxStar_zero, sub_zero]
    have hx₁_norm : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁_ne_zero
    exact lt_of_lt_of_le (by positivity) (lpWitnessB_coercive x₁)
  · have hx₀_ne : x₀ ≠ xStar := by
      rw [hxStar_zero]
      intro h0
      have hval := congr_arg (fun w : LpTwo ↦ w 1) h0
      simp [x₀, e₁, lpBasis] at hval
    exact bilin_pdpStep_sub_opt_lt hP hVt hsub 0 0 hb_symm hbV lpWitnessBt hbt
      (pdpOpt_sub_mem _ 0 lpWitnessB (isClosed_range_of_proj hP) hbV x₀)
      (isMinOn_pdpOpt 0 0 hb_symm (isClosed_range_of_proj hP) hbV x₀)
      (by simp) hx₀_ne
  · exact bilin_pythagoras_pdpSeq lpWitnessProj lpWitnessVt 0 0 hb_symm hbV lpWitnessBt hVt hbt
      (pdpOpt_sub_mem _ 0 lpWitnessB (isClosed_range_of_proj hP) hbV x₀)
      (isMinOn_pdpOpt 0 0 hb_symm (isClosed_range_of_proj hP) hbV x₀) 0

end InfiniteDimWitness

end Papers.arxiv_2012_01848
