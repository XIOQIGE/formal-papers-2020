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

public import Papers.arxiv_2012_03229.MdbContinuity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tensor-Product Rational Spline Bases and Boundary Normal Derivatives

Formalizes the tensor-product piecewise-NURBS / MDB setup of Section 3.1 (`sec:polar_map`,
`conics_3d.tex:31-44`) of `arXiv:2012.03229`:

1. **Tensor-product spline bases on `[0, s₂] × [0, t₂]`**: `tpDomain`, `tpPairToFin`, `tpBasis`,
   nonnegativity, partition of unity, `ContDiffOn ℝ 1`, and `LinearIndependent ℝ`.
2. **Endpoint values & normal derivatives**: `mdbSplineBasis_endpoint_derivWithin`,
   `mdbSplineBasis_bottom_top_disjoint` (bottom/top ring decoupling for `4 ≤ mdbDim segT`),
   `tpComb_bottom_eval`, `tpComb_top_eval`, `tpComb_bottom_hasDerivWithinAt`, and
   `tpComb_top_hasDerivWithinAt`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.1 (`conics_3d.tex:31-44`): `tpDomain`, `tpPairToFin`, `tpBasis`,
  `mdbSplineBasis_bottom_top_disjoint`, `tpComb_bottom_hasDerivWithinAt`,
  `tpComb_top_hasDerivWithinAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Tensor-Product Spline Basis on `Ω^s × Ω^t` -/

/-- Rectangular parameter domain `Ω = Ω^s × Ω^t` with `s₁ = t₁ = 0` (`conics_3d.tex:33-34`). -/
def tpDomain {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) :
    Set (ℝ × ℝ) :=
  composedDomain segS 0 ×ˢ composedDomain segT 0

theorem tpDomain_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) :
    tpDomain segS segT = composedDomain segS 0 ×ˢ composedDomain segT 0 := by rfl

@[simp, grind =]
theorem mem_tpDomain_iff {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (st : ℝ × ℝ) :
    st ∈ tpDomain segS segT ↔
      st.1 ∈ composedDomain segS 0 ∧ st.2 ∈ composedDomain segT 0 := by rfl

/-- Column-major linearization `Fin nS × Fin nT ≃ Fin (nS * nT)` matching `i + (j - 1) n^s`
(`conics_3d.tex:173`). -/
def tpPairToFin (nS nT : ℕ) : Fin nS × Fin nT ≃ Fin (nS * nT) where
  toFun p := ⟨p.1.1 + p.2.1 * nS, by
    calc
      p.1.1 + p.2.1 * nS < nS + p.2.1 * nS := Nat.add_lt_add_right p.1.2 _
      _ = (p.2.1 + 1) * nS := by ring
      _ ≤ nT * nS := Nat.mul_le_mul_right nS p.2.2
      _ = nS * nT := Nat.mul_comm nT nS⟩
  invFun k :=
    (⟨k.1 % nS, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
      have hk := k.2; simp [h] at hk)⟩,
     ⟨k.1 / nS, Nat.div_lt_of_lt_mul k.2⟩)
  left_inv p := by
    ext
    · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    · dsimp; rw [Nat.add_mul_div_right _ _ (Fin.pos p.1), Nat.div_eq_of_lt p.1.2, zero_add]
  right_inv k := by
    ext; dsimp; rw [add_comm, Nat.div_add_mod']

@[simp]
theorem tpPairToFin_apply (nS nT : ℕ) (p : Fin nS × Fin nT) :
    (tpPairToFin nS nT p : ℕ) = p.1.1 + p.2.1 * nS := by rfl

/-- Tensor-product basis function `b_{ij}(s, t) = N_i^s(s) N_j^t(t)` (`conics_3d.tex:37`). -/
noncomputable def tpBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (p : Fin (etaTotal segS) × Fin (mdbDim segT)) (st : ℝ × ℝ) : ℝ :=
  mdbPeriodicBasis segS 0 hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2

theorem tpBasis_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (p : Fin (etaTotal segS) × Fin (mdbDim segT)) :
    tpBasis segS segT hms p = fun st ↦
      mdbPeriodicBasis segS 0 hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2 := by rfl

@[simp, grind =]
theorem tpBasis_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (p : Fin (etaTotal segS) × Fin (mdbDim segT)) (st : ℝ × ℝ) :
    tpBasis segS segT hms p st =
      mdbPeriodicBasis segS 0 hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2 := by rfl

theorem tpBasis_nonneg {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1)
    (hsegT : ∀ j, (segT j).IsC1) (p : Fin (etaTotal segS) × Fin (mdbDim segT))
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    0 ≤ tpBasis segS segT hms p st := by
  have hS := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.1 p.1 st.1 hst.1
  have hT := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.1 p.2 st.2 hst.2
  exact mul_nonneg hS hT

theorem sum_tpBasis_eq_one {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    {st : ℝ × ℝ} (hst : st ∈ tpDomain segS segT) :
    ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT), tpBasis segS segT hms p st = 1 := by
  have hS := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1 st.1 hst.1
  have hT := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.2.1 st.2 hst.2
  rw [Fintype.sum_prod_type]
  simp_rw [tpBasis_apply, ← Finset.mul_sum, hT, mul_one, hS]

theorem contDiffOn_tpBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (p : Fin (etaTotal segS) × Fin (mdbDim segT)) :
    ContDiffOn ℝ 1 (tpBasis segS segT hms p) (tpDomain segS segT) := by
  have hS := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.1 p.1
  have hT := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.1 p.2
  have hS' : ContDiffOn ℝ 1 (fun st : ℝ × ℝ ↦ mdbPeriodicBasis segS 0 hms p.1 st.1)
      (tpDomain segS segT) :=
    hS.comp contDiff_fst.contDiffOn fun _ hst ↦ hst.1
  have hT' : ContDiffOn ℝ 1 (fun st : ℝ × ℝ ↦ mdbSplineBasis segT 0 p.2 st.2)
      (tpDomain segS segT) :=
    hT.comp contDiff_snd.contDiffOn fun _ hst ↦ hst.2
  exact hS'.mul hT'

theorem linearIndependent_tpBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1) :
    LinearIndependent ℝ (fun p : Fin (etaTotal segS) × Fin (mdbDim segT) ↦
      Set.domRestrict (tpDomain segS segT) (tpBasis segS segT hms p)) := by
  classical
  have hliS := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.2.2.1
  have hliT := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.2.2.2.1
  rw [Fintype.linearIndependent_iff] at hliS hliT ⊢
  intro c hc ⟨i₀, j₀⟩
  have hcoeff : ∀ j : Fin (mdbDim segT), ∀ s ∈ composedDomain segS 0,
      (∑ i : Fin (etaTotal segS), c (i, j) * mdbPeriodicBasis segS 0 hms i s) = 0 := by
    intro j s hs
    refine hliT (fun j' ↦ ∑ i : Fin (etaTotal segS), c (i, j') * mdbPeriodicBasis segS 0 hms i s)
      ?_ j
    ext ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
    have hst := congr_fun hc ⟨(s, t), ⟨hs, ht⟩⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      tpBasis_apply, Pi.zero_apply, Fintype.sum_prod_type] at hst
    calc
      ∑ x : Fin (mdbDim segT),
          (∑ i : Fin (etaTotal segS), c (i, x) * mdbPeriodicBasis segS 0 hms i s) *
            mdbSplineBasis segT 0 x t
          = ∑ x : Fin (mdbDim segT), ∑ i : Fin (etaTotal segS),
              c (i, x) * (mdbPeriodicBasis segS 0 hms i s * mdbSplineBasis segT 0 x t) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin (etaTotal segS), ∑ x : Fin (mdbDim segT),
              c (i, x) * (mdbPeriodicBasis segS 0 hms i s * mdbSplineBasis segT 0 x t) :=
        Finset.sum_comm
      _ = 0 := hst
  refine hliS (fun i ↦ c (i, j₀)) ?_ i₀
  ext ⟨s, hs⟩
  simpa [smul_eq_mul] using hcoeff j₀ s hs

/-! ### 2. Boundary Values and Normal Derivatives of `mdbSplineBasis` and Tensor Combinations -/

private lemma extractMat_col_zero {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (j : Fin (mdbDim seg)) :
    extractMat seg j ⟨0, by have := three_le_totalDim seg hm hseg; omega⟩ =
      if j.1 = 0 then 1 else 0 := by
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  rw [extractMat_apply]
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · have h2 : ¬ (j.1 = etaTotal seg + 1 ∧ (0 : ℕ) + 1 = totalDim seg) := by omega
    rw [ite_eq_right (fun h ↦ hj0 h.1), ite_eq_right h2]
    split_ifs with hmid hc
    · exfalso; dsimp at hc; omega
    · rfl
    · rfl

private lemma mdbDim_bounds {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (j : Fin (mdbDim seg)) :
    3 ≤ totalDim seg ∧ 0 < etaTotal seg ∧ mdbDim seg = etaTotal seg + 2 ∧
      j.1 < etaTotal seg + 2 := by
  have hm_eq : mdbDim seg = etaTotal seg + 2 := mdbDim_def seg
  exact ⟨three_le_totalDim seg hm hseg, etaTotal_pos seg hm hseg, hm_eq, hm_eq ▸ j.2⟩

private lemma extractMat_col_one {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (j : Fin (mdbDim seg)) :
    extractMat seg j ⟨1, by have := three_le_totalDim seg hm hseg; omega⟩ =
      if j.1 = 1 then 1 else 0 := by
  obtain ⟨h3, heta, hm_eq, hj_lt⟩ := mdbDim_bounds seg hm hseg j
  rw [extractMat_apply]
  have h1 : ¬ (j.1 = 0 ∧ (1 : ℕ) = 0) := by omega
  have h2 : ¬ (j.1 = etaTotal seg + 1 ∧ (1 : ℕ) + 1 = totalDim seg) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  by_cases hjMid : 0 < j.1 ∧ j.1 ≤ etaTotal seg
  · have hcMid : 0 < (1 : ℕ) ∧ (1 : ℕ) + 1 < totalDim seg := by omega
    rw [dite_eq_left hjMid, dite_eq_left hcMid]
    have h0 := (hseg ⟨0, hm⟩).three_le_dim
    let j0 : Fin ((seg ⟨0, hm⟩).dim - 2) := ⟨0, by omega⟩
    have hc0 : (⟨(1 : ℕ) - 1, by omega⟩ : Fin (totalDim seg - 2)).1 =
        cumDim seg (⟨0, hm⟩ : Fin m).1 + j0.1 := by
      dsimp [j0]; rw [cumDim_zero]
    rw [extractInterior_col_interior seg hseg _ ⟨0, hm⟩ j0 _ hc0]
    by_cases hj1 : j.1 = 1
    · rw [ite_eq_left (by simp [j0, hj1]), ite_eq_left hj1]
    · rw [ite_eq_right (by dsimp [j0]; rw [eta_zero]; omega), ite_eq_right hj1]
  · rw [dite_eq_right hjMid, ite_eq_right (by omega)]

private lemma extractMat_col_last {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (j : Fin (mdbDim seg)) :
    extractMat seg j ⟨totalDim seg - 1, by have := three_le_totalDim seg hm hseg; omega⟩ =
      if j.1 + 1 = mdbDim seg then 1 else 0 := by
  obtain ⟨h3, heta, hm_eq, hj_lt⟩ := mdbDim_bounds seg hm hseg j
  rw [extractMat_apply]
  have h1 : ¬ (j.1 = 0 ∧ totalDim seg - 1 = 0) := by omega
  rw [ite_eq_right h1]
  by_cases hjL : j.1 + 1 = mdbDim seg
  · have h2 : j.1 = etaTotal seg + 1 ∧ totalDim seg - 1 + 1 = totalDim seg := by omega
    rw [ite_eq_left h2, ite_eq_left hjL]
  · have h2 : ¬ (j.1 = etaTotal seg + 1 ∧ totalDim seg - 1 + 1 = totalDim seg) := by omega
    rw [ite_eq_right h2, ite_eq_right hjL]
    split_ifs with hmid hc
    · exfalso; dsimp at hc; omega
    · rfl
    · rfl

private lemma extractMat_col_penult {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (j : Fin (mdbDim seg)) :
    extractMat seg j ⟨totalDim seg - 2, by have := three_le_totalDim seg hm hseg; omega⟩ =
      if j.1 + 2 = mdbDim seg then 1 else 0 := by
  obtain ⟨h3, heta, hm_eq, hj_lt⟩ := mdbDim_bounds seg hm hseg j
  rw [extractMat_apply]
  have h1 : ¬ (j.1 = 0 ∧ totalDim seg - 2 = 0) := by omega
  have h2 : ¬ (j.1 = etaTotal seg + 1 ∧ totalDim seg - 2 + 1 = totalDim seg) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  by_cases hjMid : 0 < j.1 ∧ j.1 ≤ etaTotal seg
  · have hcMid : 0 < totalDim seg - 2 ∧ totalDim seg - 2 + 1 < totalDim seg := by omega
    rw [dite_eq_left hjMid, dite_eq_left hcMid]
    let iL : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hiL := (hseg iL).three_le_dim
    let jL : Fin ((seg iL).dim - 2) := ⟨(seg iL).dim - 3, by omega⟩
    have hcum : cumDim seg iL.1 + (seg iL).dim = totalDim seg := by
      have hsucc := cumDim_succ seg iL
      rw [show iL.1 + 1 = m by dsimp [iL]; omega] at hsucc
      rw [totalDim_def]; exact hsucc.symm
    have heta_s : eta seg iL.1 + ((seg iL).dim - 2) = etaTotal seg := by
      have hsucc := eta_succ seg iL
      rw [show iL.1 + 1 = m by dsimp [iL]; omega] at hsucc
      rw [etaTotal_def]; exact hsucc.symm
    have hcL : (⟨totalDim seg - 2 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 =
        cumDim seg iL.1 + jL.1 := by dsimp [jL]; omega
    rw [extractInterior_col_interior seg hseg _ iL jL _ hcL]
    by_cases hj2 : j.1 + 2 = mdbDim seg
    · rw [ite_eq_left (by dsimp [jL]; omega), ite_eq_left hj2]
    · rw [ite_eq_right (by dsimp [jL]; omega), ite_eq_right hj2]
  · rw [dite_eq_right hjMid, ite_eq_right (by omega)]

theorem mdbSplineBasis_endpoint_derivWithin {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (j : Fin (mdbDim seg)) :
    mdbSplineBasis seg 0 j 0 = (if j.1 = 0 then 1 else 0) ∧
      mdbSplineBasis seg 0 j (composedEnd seg 0) = (if j.1 + 1 = mdbDim seg then 1 else 0) ∧
      derivWithin (mdbSplineBasis seg 0 j) (composedDomain seg 0) 0 =
        (seg ⟨0, hm⟩).leftDerivCoeff *
          ((if j.1 = 1 then 1 else 0) - (if j.1 = 0 then 1 else 0)) ∧
      derivWithin (mdbSplineBasis seg 0 j) (composedDomain seg 0) (composedEnd seg 0) =
        (seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).rightDerivCoeff *
          ((if j.1 + 1 = mdbDim seg then 1 else 0) -
            (if j.1 + 2 = mdbDim seg then 1 else 0)) := by
  let a : Fin (mdbDim seg) → ℝ := fun k ↦ if k = j then 1 else 0
  have hfun : mdbSplineBasis seg 0 j =
      fun x ↦ ∑ K : Fin (totalDim seg), ((extractMat seg)ᵀ *ᵥ a) K * piecewiseBasis seg 0 K x := by
    ext x
    rw [← basisExpansion_eq_sum_transpose (extractMat seg) (piecewiseBasis seg 0) a x]
    rw [Finset.sum_eq_single j]
    · simp [a, mdbSplineBasis_apply]
    · intro k _ hne; simp [a, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfun_at (x : ℝ) : mdbSplineBasis seg 0 j x =
      ∑ K : Fin (totalDim seg), ((extractMat seg)ᵀ *ᵥ a) K * piecewiseBasis seg 0 K x :=
    congrFun hfun x
  have hc1 := isC1JoinCoeffs_extractMat_transpose seg hm hseg a
  have hend := piecewiseComb_endpoint_derivWithin seg 0 hm hseg hc1
  dsimp only at hend
  have hcol : ∀ K : Fin (totalDim seg), ((extractMat seg)ᵀ *ᵥ a) K = extractMat seg j K := by
    intro K
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [a, Matrix.transpose_apply]
    · intro k _ hne; simp [a, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 := three_le_totalDim seg hm hseg
  have h0_eq : globalCol seg ⟨0, hm⟩ ⟨0, by have := (hseg ⟨0, hm⟩).three_le_dim; omega⟩ =
      ⟨0, by omega⟩ := Fin.ext (by simp [globalCol_val, cumDim_zero])
  have h1_eq : globalCol seg ⟨0, hm⟩ ⟨1, by have := (hseg ⟨0, hm⟩).three_le_dim; omega⟩ =
      ⟨1, by omega⟩ := Fin.ext (by simp [globalCol_val, cumDim_zero])
  let iL : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hcum : cumDim seg iL.1 + (seg iL).dim = totalDim seg := by
    have hsucc := cumDim_succ seg iL
    rw [show iL.1 + 1 = m by dsimp [iL]; omega] at hsucc
    rw [totalDim_def]; exact hsucc.symm
  have hL1_eq : globalCol seg iL ⟨(seg iL).dim - 1, by
        have := (hseg iL).three_le_dim; omega⟩ =
      ⟨totalDim seg - 1, by omega⟩ := by
    ext; rw [globalCol_val]; dsimp; have := (hseg iL).three_le_dim; omega
  have hL2_eq : globalCol seg iL ⟨(seg iL).dim - 2, by
        have := (hseg iL).three_le_dim; omega⟩ =
      ⟨totalDim seg - 2, by omega⟩ := by
    ext; rw [globalCol_val]; dsimp; have := (hseg iL).three_le_dim; omega
  rcases hend with ⟨he1, he2, he3, he4⟩
  rw [← hfun_at 0, h0_eq, hcol, extractMat_col_zero seg hm hseg j] at he1
  rw [← hfun_at (composedEnd seg 0), hL1_eq, hcol, extractMat_col_last seg hm hseg j] at he2
  rw [← hfun, h0_eq, h1_eq] at he3
  rw [← hfun, hL1_eq, hL2_eq] at he4
  simp_rw [hcol, extractMat_col_zero seg hm hseg j, extractMat_col_one seg hm hseg j,
    extractMat_col_last seg hm hseg j, extractMat_col_penult seg hm hseg j] at he3 he4
  exact ⟨he1, he2, he3, he4⟩

/-- When `4 ≤ mdbDim segT`, basis functions with nonzero value or derivative at `t = 0` (`j < 2`)
and those with nonzero value or derivative at `t = composedEnd` (`nT - 2 ≤ j`) are disjoint
(`conics_3d.tex:42-43`). -/
theorem mdbSplineBasis_bottom_top_disjoint {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (h4 : 4 ≤ mdbDim seg) (j : Fin (mdbDim seg)) :
    (j.1 < 2 → mdbSplineBasis seg 0 j (composedEnd seg 0) = 0 ∧
        derivWithin (mdbSplineBasis seg 0 j) (composedDomain seg 0) (composedEnd seg 0) = 0) ∧
      (mdbDim seg - 2 ≤ j.1 → mdbSplineBasis seg 0 j 0 = 0 ∧
        derivWithin (mdbSplineBasis seg 0 j) (composedDomain seg 0) 0 = 0) := by
  have he := mdbSplineBasis_endpoint_derivWithin seg hm hseg j
  constructor
  · intro hj
    refine ⟨?_, ?_⟩
    · rw [he.2.1, ite_eq_right (by omega)]
    · rw [he.2.2.2, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · intro hj
    refine ⟨?_, ?_⟩
    · rw [he.1, ite_eq_right (by omega)]
    · rw [he.2.2.1, ite_eq_right (by omega), ite_eq_right (by omega)]; ring

theorem uniqueDiffWithinAt_composedDomain_zero {m : ℕ} (seg : Fin m → NurbsSegment)
    (hm : 0 < m) (hseg : ∀ j, (seg j).IsC1) :
    UniqueDiffWithinAt ℝ (composedDomain seg 0) 0 := by
  rw [composedDomain_def]
  exact uniqueDiffOn_Icc (origin_lt_composedEnd seg 0 hm hseg) 0
    ⟨le_rfl, (origin_lt_composedEnd seg 0 hm hseg).le⟩

theorem uniqueDiffWithinAt_composedDomain_end {m : ℕ} (seg : Fin m → NurbsSegment)
    (hm : 0 < m) (hseg : ∀ j, (seg j).IsC1) :
    UniqueDiffWithinAt ℝ (composedDomain seg 0) (composedEnd seg 0) := by
  rw [composedDomain_def]
  exact uniqueDiffOn_Icc (origin_lt_composedEnd seg 0 hm hseg) (composedEnd seg 0)
    ⟨(origin_lt_composedEnd seg 0 hm hseg).le, le_rfl⟩

private lemma hasDerivWithinAt_mdbSplineBasis_zero {m : ℕ} (seg : Fin m → NurbsSegment)
    (hm : 0 < m) (hseg : ∀ j, (seg j).IsC1) (j : Fin (mdbDim seg)) :
    HasDerivWithinAt (mdbSplineBasis seg 0 j)
      (derivWithin (mdbSplineBasis seg 0 j) (composedDomain seg 0) 0)
      (composedDomain seg 0) 0 := by
  have hcd := (thm_univariate_dta_compatibility seg 0 hm hseg).2.1 j
  have h0 : (0 : ℝ) ∈ composedDomain seg 0 :=
    (mem_composedDomain_iff seg 0 0).mpr ⟨le_rfl, (origin_lt_composedEnd seg 0 hm hseg).le⟩
  exact (hcd.differentiableOn one_ne_zero 0 h0).hasDerivWithinAt

private lemma hasDerivWithinAt_mdbSplineBasis_end {m : ℕ} (seg : Fin m → NurbsSegment)
    (hm : 0 < m) (hseg : ∀ j, (seg j).IsC1) (j : Fin (mdbDim seg)) :
    HasDerivWithinAt (mdbSplineBasis seg 0 j)
      (derivWithin (mdbSplineBasis seg 0 j) (composedDomain seg 0) (composedEnd seg 0))
      (composedDomain seg 0) (composedEnd seg 0) := by
  have hcd := (thm_univariate_dta_compatibility seg 0 hm hseg).2.1 j
  have he : composedEnd seg 0 ∈ composedDomain seg 0 :=
    (mem_composedDomain_iff seg 0 _).mpr ⟨(origin_lt_composedEnd seg 0 hm hseg).le, le_rfl⟩
  exact (hcd.differentiableOn one_ne_zero (composedEnd seg 0) he).hasDerivWithinAt

theorem tpComb_bottom_eval {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (s : ℝ)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p (s, 0) • f p) =
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s •
        f (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) := by
  have hmT : 0 < mdbDim segT := by
    have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega
  let j0 : Fin (mdbDim segT) := ⟨0, hmT⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j0]
  · have hT0 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j0).1
    rw [tpBasis_apply, hT0, ite_eq_left rfl, mul_one]
  · intro j _ hne
    have hTj := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j).1
    have hj0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    rw [tpBasis_apply, hTj, ite_eq_right hj0, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tpComb_top_eval {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (s : ℝ)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p (s, composedEnd segT 0) • f p) =
      ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s •
        f (i, ⟨mdbDim segT - 1, by
          have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) := by
  have hmT : 0 < mdbDim segT := by
    have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega
  let jLast : Fin (mdbDim segT) := ⟨mdbDim segT - 1, by omega⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single jLast]
  · have hTL := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT jLast).2.1
    have hlast : jLast.1 + 1 = mdbDim segT := by dsimp [jLast]; omega
    rw [tpBasis_apply, hTL, ite_eq_left hlast, mul_one]
  · intro j _ hne
    have hTj := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j).2.1
    have hjL : j.1 + 1 ≠ mdbDim segT := fun h ↦ hne (Fin.ext (by dsimp [jLast]; omega))
    rw [tpBasis_apply, hTj, ite_eq_right hjL, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tpComb_bottom_hasDerivWithinAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (s : ℝ)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    HasDerivWithinAt
      (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p (s, t) • f p)
      ((segT ⟨0, hmt⟩).leftDerivCoeff • ∑ i : Fin (etaTotal segS),
        mdbPeriodicBasis segS 0 hms i s •
          (f (i, ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) -
            f (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)))
      (composedDomain segT 0) 0 := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  let j0 : Fin (mdbDim segT) := ⟨0, by omega⟩
  let j1 : Fin (mdbDim segT) := ⟨1, hmT⟩
  have hsum := HasDerivWithinAt.sum fun p (_ : p ∈ Finset.univ) ↦
    ((hasDerivWithinAt_mdbSplineBasis_zero segT hmt hsegT p.2).const_mul
      (mdbPeriodicBasis segS 0 hms p.1 s)).smul_const (f p)
  have hfun :
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          fun t ↦ (mdbPeriodicBasis segS 0 hms p.1 s * mdbSplineBasis segT 0 p.2 t) • f p) =
        fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, t) • f p := by
    ext t; simp [Finset.sum_apply, tpBasis_apply]
  have heq_deriv :
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          (mdbPeriodicBasis segS 0 hms p.1 s *
            derivWithin (mdbSplineBasis segT 0 p.2) (composedDomain segT 0) 0) • f p) =
        (segT ⟨0, hmt⟩).leftDerivCoeff • ∑ i : Fin (etaTotal segS),
          mdbPeriodicBasis segS 0 hms i s • (f (i, j1) - f (i, j0)) := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hj01 : j1 ≠ j0 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
    have hsplit : ∑ j : Fin (mdbDim segT),
        (mdbPeriodicBasis segS 0 hms i s *
          derivWithin (mdbSplineBasis segT 0 j) (composedDomain segT 0) 0) • f (i, j) =
        (mdbPeriodicBasis segS 0 hms i s *
          derivWithin (mdbSplineBasis segT 0 j0) (composedDomain segT 0) 0) • f (i, j0) +
        (mdbPeriodicBasis segS 0 hms i s *
          derivWithin (mdbSplineBasis segT 0 j1) (composedDomain segT 0) 0) • f (i, j1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hj1mem : j1 ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j1⟩
      rw [← Finset.add_sum_erase _ _ hj1mem]
      have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
          (mdbPeriodicBasis segS 0 hms i s *
            derivWithin (mdbSplineBasis segT 0 j) (composedDomain segT 0) 0) • f (i, j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
        have hne0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj_ge2 : j.1 ≠ 0 ∧ j.1 ≠ 1 :=
          ⟨fun h ↦ hne0 (Fin.ext h), fun h ↦ hne1 (Fin.ext h)⟩
        have hd := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j).2.2.1
        rw [hd, ite_eq_right hj_ge2.2, ite_eq_right hj_ge2.1, sub_self, mul_zero, mul_zero,
          zero_smul]
      rw [hrest, add_zero]
    rw [hsplit]
    have hd0 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j0).2.2.1
    have hd1 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j1).2.2.1
    rw [hd0, hd1, ite_eq_right (by dsimp [j0]; omega), ite_eq_left (by dsimp [j0]),
      ite_eq_left (by dsimp [j1]), ite_eq_right (by dsimp [j1]; omega)]
    simp only [zero_sub, sub_zero, mul_neg, mul_one, neg_smul, smul_smul, smul_sub]
    rw [mul_comm (segT ⟨0, hmt⟩).leftDerivCoeff (mdbPeriodicBasis segS 0 hms i s)]
    abel
  rw [hfun, heq_deriv] at hsum
  exact hsum

theorem tpComb_top_hasDerivWithinAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) (s : ℝ)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    HasDerivWithinAt
      (fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p (s, t) • f p)
      ((segT ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩).rightDerivCoeff •
        ∑ i : Fin (etaTotal segS), mdbPeriodicBasis segS 0 hms i s •
          (f (i, ⟨mdbDim segT - 1, by
            have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) -
           f (i, ⟨mdbDim segT - 2, by
            have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩)))
      (composedDomain segT 0) (composedEnd segT 0) := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  let jL1 : Fin (mdbDim segT) := ⟨mdbDim segT - 1, by omega⟩
  let jL2 : Fin (mdbDim segT) := ⟨mdbDim segT - 2, by omega⟩
  have hsum := HasDerivWithinAt.sum fun p (_ : p ∈ Finset.univ) ↦
    ((hasDerivWithinAt_mdbSplineBasis_end segT hmt hsegT p.2).const_mul
      (mdbPeriodicBasis segS 0 hms p.1 s)).smul_const (f p)
  have hfun :
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          fun t ↦ (mdbPeriodicBasis segS 0 hms p.1 s * mdbSplineBasis segT 0 p.2 t) • f p) =
        fun t ↦ ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p (s, t) • f p := by
    ext t; simp [Finset.sum_apply, tpBasis_apply]
  have heq_deriv :
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          (mdbPeriodicBasis segS 0 hms p.1 s *
            derivWithin (mdbSplineBasis segT 0 p.2) (composedDomain segT 0)
              (composedEnd segT 0)) • f p) =
        (segT ⟨mt - 1, Nat.sub_lt hmt Nat.zero_lt_one⟩).rightDerivCoeff •
          ∑ i : Fin (etaTotal segS),
            mdbPeriodicBasis segS 0 hms i s • (f (i, jL1) - f (i, jL2)) := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hj12 : jL2 ≠ jL1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [jL1, jL2] at this; omega
    have hsplit : ∑ j : Fin (mdbDim segT),
        (mdbPeriodicBasis segS 0 hms i s *
          derivWithin (mdbSplineBasis segT 0 j) (composedDomain segT 0)
            (composedEnd segT 0)) • f (i, j) =
        (mdbPeriodicBasis segS 0 hms i s *
          derivWithin (mdbSplineBasis segT 0 jL1) (composedDomain segT 0)
            (composedEnd segT 0)) • f (i, jL1) +
        (mdbPeriodicBasis segS 0 hms i s *
          derivWithin (mdbSplineBasis segT 0 jL2) (composedDomain segT 0)
            (composedEnd segT 0)) • f (i, jL2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jL1)]
      have hjL2mem : jL2 ∈ Finset.univ.erase jL1 := Finset.mem_erase.mpr ⟨hj12, Finset.mem_univ jL2⟩
      rw [← Finset.add_sum_erase _ _ hjL2mem]
      have hrest : ∑ j ∈ (Finset.univ.erase jL1).erase jL2,
          (mdbPeriodicBasis segS 0 hms i s *
            derivWithin (mdbSplineBasis segT 0 j) (composedDomain segT 0)
              (composedEnd segT 0)) • f (i, j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne2 : j ≠ jL2 := (Finset.mem_erase.mp hj).1
        have hne1 : j ≠ jL1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hj_not : j.1 + 1 ≠ mdbDim segT ∧ j.1 + 2 ≠ mdbDim segT :=
          ⟨fun h ↦ hne1 (Fin.ext (by dsimp [jL1]; omega)),
           fun h ↦ hne2 (Fin.ext (by dsimp [jL2]; omega))⟩
        have hd := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT j).2.2.2
        rw [hd, ite_eq_right hj_not.1, ite_eq_right hj_not.2, sub_self, mul_zero, mul_zero,
          zero_smul]
      rw [hrest, add_zero]
    rw [hsplit]
    have hd1 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT jL1).2.2.2
    have hd2 := (mdbSplineBasis_endpoint_derivWithin segT hmt hsegT jL2).2.2.2
    have h1a : jL1.1 + 1 = mdbDim segT := by dsimp [jL1]; omega
    have h1b : jL1.1 + 2 ≠ mdbDim segT := by dsimp [jL1]; omega
    have h2a : jL2.1 + 1 ≠ mdbDim segT := by dsimp [jL2]; omega
    have h2b : jL2.1 + 2 = mdbDim segT := by dsimp [jL2]; omega
    rw [hd1, hd2, ite_eq_left h1a, ite_eq_right h1b, ite_eq_right h2a, ite_eq_left h2b]
    simp only [sub_zero, zero_sub, mul_one, mul_neg, neg_smul, smul_smul, smul_sub]
    rw [mul_comm (segT ⟨mt - 1, _⟩).rightDerivCoeff (mdbPeriodicBasis segS 0 hms i s)]
    abel
  rw [hfun, heq_deriv] at hsum
  exact hsum

end Papers.arxiv_2012_03229
