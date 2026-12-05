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

public import Papers.arxiv_2012_08211.MvBasic
public import Papers.arxiv_2012_08211.SublevelMeasure
public import Papers.arxiv_2012_08211.HomogeneousPoly

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Polynomial Congruence Bounds in One and Several Variables

Formalizes Sections 4 and 9 and Proposition 1.6 (eqs. (10), (11), and Section 9's sublevel
measure bound) of `arXiv:2012.08211v1` under standard Lean axioms.

## Main declarations

* `exists_mvSublevel_bound`: multivariate $p$-adic sublevel measure upper bound
  (Section 9) via directional Hasse-derivative decomposition, $\mathrm{SL}_n(\mathbb{Z})$
  change of variables, and univariate Fubini slicing.
* `padicBoxBall_subset_congruence_sublevel`, `exists_int_sublevel_eq_eval`: Taylor inclusion on
  $B_{H_P^{-1}}(z_0) \cap \mathbb{Z}_p^n$ and $\mathbb{Z}$-density for congruence sublevel sets.
* `congruence_n1_lower_bound`, `congruence_n1_lower_bound_intVal`: univariate lower bounds
  (eq. (11)) and the integer-valuation sharpening.
* `congruence_bound_several`, `congruence_bound_univar`: Proposition 1.6.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set
open scoped NNReal ENNReal

section UpperBound

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma padicProdMeasure_real_sublevel_le_one [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {S : Set (Fin n → ℚ_[p])} (hS : S ⊆ padicIntBox p n) :
    (padicProdMeasure p n).real S ≤ 1 := by
  simpa [padicProdMeasure_real_padicIntBox] using
    measureReal_mono (μ := padicProdMeasure p n) hS (by simp [padicProdMeasure_padicIntBox])

private lemma norm_finset_sum_padic_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma slice0_update_eq {R : Type*} [CommSemiring R] (hn : 0 < n)
    (Q : MvPolynomial (Fin n) R) (y : Fin n → R) (t : R) :
    slice0 hn Q (Function.update y ⟨0, hn⟩ t) = slice0 hn Q y := by
  rw [slice0_def, slice0_def]
  refine congrArg (fun f ↦ MvPolynomial.aeval f Q) (funext fun i ↦ ?_)
  by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]

private lemma preimage_unitVecMatInv_mem_padicIntBox (hn : 0 < n) {u : Fin n → ℤ}
    (hu0 : u ⟨0, hn⟩ = 1) (y : Fin n → ℚ_[p]) :
    ((unitVecMatInv hn u).map (Int.castRingHom ℚ_[p])).mulVec y ∈ padicIntBox p n ↔
      y ∈ padicIntBox p n := by
  let M : Matrix (Fin n) (Fin n) ℤ := unitVecMat hn u
  let Mi : Matrix (Fin n) (Fin n) ℤ := unitVecMatInv hn u
  have h1 : (M.map (Int.castRingHom ℚ_[p])) * (Mi.map (Int.castRingHom ℚ_[p])) = 1 := by
    rw [← Matrix.map_mul, unitVecMat_mul_inv hn hu0, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hmem : (M.map (Int.castRingHom ℚ_[p])).mulVec
        ((Mi.map (Int.castRingHom ℚ_[p])).mulVec y) ∈ padicIntBox p n :=
      image_intMatrix_padicIntBox (p := p) M (det_unitVecMat hn u) ▸ mem_image_of_mem _ hy
    rwa [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hmem
  · exact image_intMatrix_padicIntBox (p := p) Mi (det_unitVecMatInv hn hu0) ▸
      mem_image_of_mem _ hy

private lemma continuous_finset_sum_padic {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℚ_[p]} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_hasseDeriv_lineRestrict_eval_zero (P : MvPolynomial (Fin n) ℚ_[p])
    (u : Fin n → ℚ_[p]) (k : ℕ) :
    Continuous fun z : Fin n → ℚ_[p] ↦ ((lineRestrict P z u).hasseDeriv k).eval 0 := by
  simp_rw [hasseDeriv_lineRestrict_eval_zero]
  exact continuous_finset_sum_padic _ fun α _ ↦
    (MvPolynomial.continuous_eval (p := MvPolynomial.hasseDeriv α P)).mul continuous_const

private lemma continuous_mulVec_padic (A : Matrix (Fin n) (Fin n) ℚ_[p]) :
    Continuous fun y : Fin n → ℚ_[p] ↦ A.mulVec y :=
  continuous_pi fun _ ↦ continuous_finset_sum_padic Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)

private lemma measureReal_slice_piece_le [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hn : 0 < n) {d k : ℕ} (hk1 : 1 ≤ k) {A H : ℝ} (hA : 1 ≤ A) (hH : 0 < H)
    (P : MvPolynomial (Fin n) ℚ_[p]) (hdeg : P.totalDegree ≤ d)
    {u : Fin n → ℤ} (hu0 : u ⟨0, hn⟩ = 1) :
    (padicProdMeasure p n).real {z ∈ padicIntBox p n | ‖P.eval z‖ ≤ 1 ∧
        A⁻¹ * H ^ k ≤ ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖} ≤
      sublevelConst d * A * H⁻¹ := by
  let Mi : Matrix (Fin n) (Fin n) ℤ := unitVecMatInv hn u
  let Mip : Matrix (Fin n) (Fin n) ℚ_[p] := Mi.map (Int.castRingHom ℚ_[p])
  let S : Set (Fin n → ℚ_[p]) := {z ∈ padicIntBox p n | ‖P.eval z‖ ≤ 1 ∧
    A⁻¹ * H ^ k ≤ ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖}
  let T : Set (Fin n → ℚ_[p]) := Mip.mulVec ⁻¹' S
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = padicIntBox p n ∩
        (((fun z ↦ ‖P.eval z‖) ⁻¹' Iic 1) ∩
          ((fun z ↦ ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖) ⁻¹'
            Ici (A⁻¹ * H ^ k))) := by
      ext z
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, mem_Ici]
    rw [hS_eq]
    exact (measurableSet_padicIntBox n).inter
      ((isClosed_Iic.preimage (continuous_norm.comp
        (MvPolynomial.continuous_eval (p := P)))).measurableSet.inter
      (isClosed_Ici.preimage (continuous_norm.comp
        (continuous_hasseDeriv_lineRestrict_eval_zero P
          (fun i ↦ (u i : ℚ_[p])) k))).measurableSet)
  have hT_meas : MeasurableSet T := hS_meas.preimage (continuous_mulVec_padic Mip).measurable
  have hT_sub : T ⊆ padicIntBox p n := fun y hy ↦
    (preimage_unitVecMatInv_mem_padicIntBox hn hu0 y).mp hy.1
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hC_nonneg : 0 ≤ sublevelConst d * A * H⁻¹ := by
    exact mul_nonneg (mul_nonneg (sublevelConst_pos d).le hA_pos.le) (inv_nonneg.mpr hH.le)
  rw [← padicProdMeasure_real_preimage_intMatrix_det_one Mi (det_unitVecMatInv hn hu0) S]
  refine padicProdMeasure_real_le_of_slice_le hn hT_meas hT_sub hC_nonneg fun y hy ↦ ?_
  let Q : MvPolynomial (Fin n) ℚ_[p] := mvCompMat Mip P
  let q : ℚ_[p][X] := slice0 hn Q y
  have hset : {t : ℚ_[p] | Function.update y ⟨0, hn⟩ t ∈ T} =
      {t : ℚ_[p] | ‖t‖ ≤ 1 ∧ ‖q.eval t‖ ≤ 1 ∧ A⁻¹ * H ^ k ≤ ‖(q.hasseDeriv k).eval t‖} := by
    ext t
    simp only [mem_ofPred_eq, T, S, mem_preimage]
    have hbox : Mip.mulVec (Function.update y ⟨0, hn⟩ t) ∈ padicIntBox p n ↔ ‖t‖ ≤ 1 := by
      rw [show Mip.mulVec (Function.update y ⟨0, hn⟩ t) ∈ padicIntBox p n ↔
            Function.update y ⟨0, hn⟩ t ∈ padicIntBox p n from
          preimage_unitVecMatInv_mem_padicIntBox hn hu0 _]
      refine ⟨fun h ↦ by simpa using mem_padicIntBox_iff.mp h ⟨0, hn⟩, fun ht ↦
        mem_padicIntBox_iff.mpr fun i ↦ ?_⟩
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simpa using ht
      · simpa [hi] using mem_padicIntBox_iff.mp hy i
    have hev : P.eval (Mip.mulVec (Function.update y ⟨0, hn⟩ t)) = q.eval t :=
      (eval_slice0_mvCompMat_unitVecMatInv hn u P y t).symm
    have hhd : ((lineRestrict P (Mip.mulVec (Function.update y ⟨0, hn⟩ t))
          (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0 = (q.hasseDeriv k).eval t := by
      rw [← slice0_mvCompMat_unitVecMatInv hn u P (Function.update y ⟨0, hn⟩ t) k]
      simp [q, Q, Mip, Mi, slice0_update_eq]
    rw [hbox, hev, hhd]
  rw [hset]
  have hdeg_q : q.natDegree ≤ d :=
    (natDegree_slice0_mvCompMat_unitVecMatInv_le hn u P y).trans hdeg
  have hthresh : 0 < A⁻¹ * H ^ k := mul_pos (inv_pos.mpr hA_pos) (pow_pos hH k)
  refine (measure_sublevel_real_thresholds hk1 q hdeg_q hthresh one_pos).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sublevelConst_pos d).le
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : 1 / (A⁻¹ * H ^ k) = A * (H⁻¹) ^ k := by
    rw [one_div, mul_inv, inv_inv, inv_pow]
  rw [hdiv, Real.mul_rpow hA_pos.le (pow_nonneg (inv_nonneg.mpr hH.le) k),
    ← Real.rpow_natCast (H⁻¹) k, ← Real.rpow_mul (inv_nonneg.mpr hH.le),
    mul_inv_cancel₀ hk_ne, Real.rpow_one]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hH.le)
  calc A ^ ((k : ℝ)⁻¹) ≤ A ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hA (inv_le_one_of_one_le₀ (by exact_mod_cast hk1))
    _ = A := Real.rpow_one A

private lemma totalDegree_sub_C_le {R : Type*} [CommRing R] (P : MvPolynomial (Fin n) R) (a : R) :
    (P - MvPolynomial.C a).totalDegree ≤ P.totalDegree := by
  refine (MvPolynomial.totalDegree_sub P (MvPolynomial.C a)).trans ?_
  simp

private lemma mvHInf_eq_zero_of_totalDegree_zero (P : MvPolynomial (Fin n) ℚ_[p])
    (h0 : P.totalDegree = 0) : mvHInf P = 0 := by
  have hH0 : ∀ z, mvH P z = 0 := fun z ↦ le_antisymm
    ((mvH_le_iff le_rfl).mpr fun α hα ↦ by
      have := mem_mvIndexSetPos_iff.mp hα; omega) (mvH_nonneg P z)
  obtain ⟨z, _, hz⟩ := exists_mem_padicIntBox_mvH_eq_mvHInf P
  rw [← hz, hH0]

/-- Upper bound from Section 9 of `arXiv:2012.08211v1`: there exists
$C_{d,n} > 0$ depending only on $(d, n)$ such that for every prime $p$, every $P \in
\mathbb{Q}_p[X_1, \dots, X_n]$ of total degree $\le d$, and every $a \in \mathbb{Q}_p$,
$\mu_{\mathbb{Q}_p^n}(\{z \in \mathbb{Z}_p^n : |P(z) - a|_p \le 1\}) \le
C_{d,n} \min(1, H_P^{-1})$. -/
theorem exists_mvSublevel_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
      (P : MvPolynomial (Fin n) ℚ_[p]), P.totalDegree ≤ d → ∀ a : ℚ_[p],
        (padicProdMeasure p n).real {z ∈ padicIntBox p n | ‖P.eval z - a‖ ≤ 1} ≤
          C * (max 1 (mvHInf P))⁻¹ := by
  by_cases hn : 0 < n
  · obtain ⟨U, hU_ne, _, A, hU_one, hA1, hdecomp⟩ := exists_universal_dir_hasseDeriv_decomp hn d
    let K : ℕ := ∑ α ∈ mvIndexSetPos n d, (U (α.sum fun _ e ↦ e)).card
    let C : ℝ := max 1 ((K : ℝ) * (sublevelConst d * A))
    refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun p _ _ _ P hdeg a ↦ ?_⟩
    by_cases hH1 : mvHInf P ≤ 1
    · rw [max_eq_left hH1, inv_one, mul_one]
      refine le_trans ?_ (le_max_left _ _)
      exact padicProdMeasure_real_sublevel_le_one fun _ hz ↦ hz.1
    · push Not at hH1
      have hHpos : 0 < mvHInf P := zero_lt_one.trans hH1
      rw [max_eq_right hH1.le]
      let P₀ : MvPolynomial (Fin n) ℚ_[p] := P - MvPolynomial.C a
      have hdeg₀ : P₀.totalDegree ≤ d := (totalDegree_sub_C_le P a).trans hdeg
      have hH₀ : mvHInf P₀ = mvHInf P := mvHInf_sub_C P a
      have hset_eq : {z ∈ padicIntBox p n | ‖P.eval z - a‖ ≤ 1} =
          {z ∈ padicIntBox p n | ‖P₀.eval z‖ ≤ 1} := by
        ext z; simp [P₀]
      rw [hset_eq, ← hH₀]
      set H : ℝ := mvHInf P₀
      have hH_pos : 0 < H := hH₀.symm ▸ hHpos
      let piece : (Fin n →₀ ℕ) → (Fin n → ℤ) → Set (Fin n → ℚ_[p]) := fun α u ↦
        let k := α.sum fun _ e ↦ e
        {z ∈ padicIntBox p n | ‖P₀.eval z‖ ≤ 1 ∧
          A⁻¹ * H ^ k ≤ ‖((lineRestrict P₀ z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖}
      have hcov : {z ∈ padicIntBox p n | ‖P₀.eval z‖ ≤ 1} ⊆
          ⋃ α ∈ mvIndexSetPos n d, ⋃ u ∈ U (α.sum fun _ e ↦ e), piece α u := by
        intro z ⟨hz_box, hz_val⟩
        have hHz : H ≤ mvH P₀ z := mvHInf_le hz_box
        obtain ⟨α, hα_mem, hα_eq⟩ := exists_alpha_mvH_eq (hH_pos.trans_le hHz)
        have hα1 : 1 ≤ α.sum (fun _ e ↦ e) := (mem_mvIndexSetPos_iff.mp hα_mem).1
        have hαd : α.sum (fun _ e ↦ e) ≤ d := (mem_mvIndexSetPos_iff.mp hα_mem).2.trans hdeg₀
        set k := α.sum (fun _ e ↦ e)
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow_le : H ^ k ≤ ‖(MvPolynomial.hasseDeriv α P₀).eval z‖ := by
          have hk_cast : (α.sum fun _ e ↦ (e : ℝ)) = (k : ℝ) := by
            simp [k, Finsupp.sum]
          rw [hk_cast] at hα_eq
          have h1 : (‖(MvPolynomial.hasseDeriv α P₀).eval z‖ ^ ((k : ℝ)⁻¹)) ^ (k : ℝ) =
              (mvH P₀ z) ^ (k : ℝ) := congrArg (· ^ (k : ℝ)) hα_eq
          rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hk_ne, Real.rpow_one,
            Real.rpow_natCast] at h1
          exact (pow_le_pow_left₀ hH_pos.le hHz k).trans_eq h1.symm
        have hsup := (hdecomp p P₀ z α hαd).2.2
        obtain ⟨u, hu_mem, hu_eq⟩ := Finset.exists_mem_eq_sup' (hU_ne k)
          (fun u ↦ ‖((lineRestrict P₀ z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖)
        rw [hu_eq] at hsup
        refine mem_iUnion₂.mpr ⟨α, mem_mvIndexSetPos_iff.mpr ⟨hα1, hαd⟩,
          mem_iUnion₂.mpr ⟨u, hu_mem, hz_box, hz_val, ?_⟩⟩
        exact (inv_mul_le_iff₀ (zero_lt_one.trans_le hA1)).mpr (hpow_le.trans hsup)
      have hμ_le : (padicProdMeasure p n).real {z ∈ padicIntBox p n | ‖P₀.eval z‖ ≤ 1} ≤
          ∑ α ∈ mvIndexSetPos n d, ∑ u ∈ U (α.sum fun _ e ↦ e),
            (padicProdMeasure p n).real (piece α u) := by
        calc (padicProdMeasure p n).real {z ∈ padicIntBox p n | ‖P₀.eval z‖ ≤ 1}
            ≤ (padicProdMeasure p n).real
                (⋃ α ∈ mvIndexSetPos n d, ⋃ u ∈ U (α.sum fun _ e ↦ e), piece α u) :=
              measureReal_mono hcov (ne_top_of_le_ne_top (by simp [padicProdMeasure_padicIntBox])
                (measure_mono (iUnion₂_subset fun _ _ ↦ iUnion₂_subset fun _ _ _ hz ↦ hz.1)))
          _ ≤ ∑ α ∈ mvIndexSetPos n d,
                (padicProdMeasure p n).real (⋃ u ∈ U (α.sum fun _ e ↦ e), piece α u) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ α ∈ mvIndexSetPos n d, ∑ u ∈ U (α.sum fun _ e ↦ e),
                (padicProdMeasure p n).real (piece α u) :=
              Finset.sum_le_sum fun α _ ↦ measureReal_biUnion_finset_le _ _
      refine hμ_le.trans <| (Finset.sum_le_sum fun α hα ↦
        Finset.sum_le_sum fun u hu ↦ measureReal_slice_piece_le hn
          (mem_mvIndexSetPos_iff.mp hα).1 hA1 hH_pos P₀ hdeg₀ (hU_one _ u hu)).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum]
      calc (K : ℝ) * (sublevelConst d * A * H⁻¹)
          = (K : ℝ) * (sublevelConst d * A) * H⁻¹ := by ring
        _ ≤ C * H⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hH_pos.le)
  · refine ⟨1, zero_lt_one, fun p _ _ _ P _ a ↦ ?_⟩
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hdeg0 : P.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun α _ ↦ by simp [Subsingleton.elim α 0])
    rw [mvHInf_eq_zero_of_totalDegree_zero P hdeg0, max_eq_left zero_le_one, inv_one, one_mul]
    exact padicProdMeasure_real_sublevel_le_one fun _ hz ↦ hz.1

end UpperBound

section LowerBound

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma norm_eval_intPoly_le_one (Q : MvPolynomial (Fin n) ℤ) {z : Fin n → ℚ_[p]}
    (hz : z ∈ padicIntBox p n) :
    ‖(Q.map (Int.castRingHom ℚ_[p])).eval z‖ ≤ 1 := by
  let w : Fin n → ℤ_[p] := fun i ↦ Padic.lift (z i) (mem_padicIntBox_iff.mp hz i)
  have hw : (algebraMap ℤ_[p] ℚ_[p] ∘ w) = z :=
    funext fun i ↦ PadicInt.coe_lift (mem_padicIntBox_iff.mp hz i)
  have h1 := MvPolynomial.map_eval (algebraMap ℤ_[p] ℚ_[p]) w (Q.map (Int.castRingHom ℤ_[p]))
  have hc : (algebraMap ℤ_[p] ℚ_[p]).comp (Int.castRingHom ℤ_[p]) = Int.castRingHom ℚ_[p] :=
    RingHom.ext_int _ _
  rw [MvPolynomial.map_map, hc, hw] at h1
  rw [← h1]
  exact PadicInt.norm_le_one _

/-- Taylor inclusion (Section 4 of `arXiv:2012.08211v1`): at a minimizer $z_0$ of $H_P$ with
$H_P > 0$, the ball $B_{H_P^{-1}}(z_0) \cap \mathbb{Z}_p^n$ is contained in
$\{z \in \mathbb{Z}_p^n : |P(z) - P(z_0)|_p \le 1\}$. -/
theorem padicBoxBall_subset_congruence_sublevel (P : MvPolynomial (Fin n) ℚ_[p])
    {z₀ : Fin n → ℚ_[p]} (hmin : mvH P z₀ = mvHInf P) (hpos : 0 < mvHInf P) :
    padicBoxBall p z₀ (mvHInf P)⁻¹ ∩ padicIntBox p n ⊆
      {z ∈ padicIntBox p n | ‖P.eval z - P.eval z₀‖ ≤ 1} := by
  intro z ⟨hz_ball, hz_box⟩
  refine ⟨hz_box, ?_⟩
  let h : Fin n → ℚ_[p] := fun i ↦ z i - z₀ i
  have hzh : z = z₀ + h := funext fun i ↦ by simp [h]
  rw [hzh, mvPolynomial_taylor_eval P z₀ h]
  have h0_mem : (0 : Fin n →₀ ℕ) ∈ mvIndexSet n P.totalDegree := by simp
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have h0_term : (MvPolynomial.hasseDeriv (0 : Fin n →₀ ℕ) P).eval z₀ *
      ∏ i : Fin n, h i ^ (0 : Fin n →₀ ℕ) i = P.eval z₀ := by
    simp
  rw [h0_term, add_sub_cancel_left]
  refine norm_finset_sum_padic_le _ _ zero_le_one fun α hα ↦ ?_
  have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
  have hα_pos : 1 ≤ α.sum (fun _ e ↦ e) := by
    by_contra! hlt
    have hsum0 : ∑ i : Fin n, α i = 0 := by
      have : α.sum (fun _ e ↦ e) = 0 := by omega
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
    exact hα_ne (Finsupp.ext fun i ↦ (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i))
  rw [norm_mul, norm_prod]
  have hhd : ‖(MvPolynomial.hasseDeriv α P).eval z₀‖ ≤ (mvHInf P) ^ (α.sum fun _ e ↦ e) :=
    hmin ▸ hasseDeriv_norm_le_mvH_pow P z₀ hα_pos
  have hprod : ∏ i : Fin n, ‖h i ^ α i‖ ≤ ((mvHInf P)⁻¹) ^ (α.sum fun _ e ↦ e) := by
    calc ∏ i : Fin n, ‖h i ^ α i‖
        = ∏ i : Fin n, ‖h i‖ ^ α i := Finset.prod_congr rfl fun i _ ↦ norm_pow _ _
      _ ≤ ∏ i : Fin n, ((mvHInf P)⁻¹) ^ α i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (mem_padicBoxBall_iff.mp hz_ball i) _
      _ = ((mvHInf P)⁻¹) ^ (∑ i : Fin n, α i) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = ((mvHInf P)⁻¹) ^ (α.sum fun _ e ↦ e) := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  calc ‖(MvPolynomial.hasseDeriv α P).eval z₀‖ * ∏ i : Fin n, ‖h i ^ α i‖
      ≤ (mvHInf P) ^ (α.sum fun _ e ↦ e) * ((mvHInf P)⁻¹) ^ (α.sum fun _ e ↦ e) :=
        mul_le_mul hhd hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (pow_nonneg hpos.le _)
    _ = (mvHInf P * (mvHInf P)⁻¹) ^ (α.sum fun _ e ↦ e) := by rw [← mul_pow]
    _ = 1 := by rw [mul_inv_cancel₀ hpos.ne', one_pow]

private lemma eval_eq_of_mvH_eq_zero (P : MvPolynomial (Fin n) ℚ_[p])
    {z₀ : Fin n → ℚ_[p]} (h0 : mvH P z₀ = 0) (z : Fin n → ℚ_[p]) :
    P.eval z = P.eval z₀ := by
  let h : Fin n → ℚ_[p] := fun i ↦ z i - z₀ i
  have hzh : z = z₀ + h := funext fun i ↦ by simp [h]
  rw [hzh, mvPolynomial_taylor_eval P z₀ h]
  have h0_mem : (0 : Fin n →₀ ℕ) ∈ mvIndexSet n P.totalDegree := by simp
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have h0_term : (MvPolynomial.hasseDeriv (0 : Fin n →₀ ℕ) P).eval z₀ *
      ∏ i : Fin n, h i ^ (0 : Fin n →₀ ℕ) i = P.eval z₀ := by simp
  rw [h0_term, Finset.sum_eq_zero, add_zero]
  intro α hα
  have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
  have hα_pos : 1 ≤ α.sum (fun _ e ↦ e) := by
    by_contra! hlt
    have hsum0 : ∑ i : Fin n, α i = 0 := by
      have : α.sum (fun _ e ↦ e) = 0 := by omega
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
    exact hα_ne (Finsupp.ext fun i ↦ (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i))
  have hle := hasseDeriv_norm_le_mvH_pow P z₀ hα_pos
  rw [h0, zero_pow (by omega : α.sum (fun _ e ↦ e) ≠ 0)] at hle
  have hze : (MvPolynomial.hasseDeriv α P).eval z₀ = 0 :=
    norm_le_zero_iff.mp hle
  simp [hze]

/-- $\mathbb{Z}$-density equality (Section 4 of `arXiv:2012.08211v1`): for $Q \in
\mathbb{Z}[X_1, \dots, X_n]$ and $z_0 \in \mathbb{Z}_p^n$, approximating $Q(z_0) \in \mathbb{Z}_p$
modulo $p^\alpha$ by an integer $a_0 \in \mathbb{Z}$ yields the same congruence sublevel set. -/
theorem exists_int_sublevel_eq_eval (α : ℕ) (Q : MvPolynomial (Fin n) ℤ)
    {z₀ : Fin n → ℚ_[p]} (hz₀ : z₀ ∈ padicIntBox p n) :
    ∃ a₀ : ℤ,
      {z ∈ padicIntBox p n |
        ‖(Q.map (Int.castRingHom ℚ_[p])).eval z - (a₀ : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(α : ℤ))} =
      {z ∈ padicIntBox p n |
        ‖(Q.map (Int.castRingHom ℚ_[p])).eval z -
          (Q.map (Int.castRingHom ℚ_[p])).eval z₀‖ ≤ (p : ℝ) ^ (-(α : ℤ))} := by
  let w₀ : ℚ_[p] := (Q.map (Int.castRingHom ℚ_[p])).eval z₀
  have hw₀ : ‖w₀‖ ≤ 1 := norm_eval_intPoly_le_one Q hz₀
  let u₀ : ℤ_[p] := Padic.lift w₀ hw₀
  refine ⟨(u₀.appr α : ℤ), Set.ext fun z ↦ and_congr_right fun _ ↦ ?_⟩
  have happr : ‖w₀ - ((u₀.appr α : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(α : ℤ)) := by
    have h := PadicInt.norm_sub_appr_le u₀ α
    simpa [u₀, PadicInt.norm_def] using h
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hsplit : (Q.map (Int.castRingHom ℚ_[p])).eval z - w₀ =
        ((Q.map (Int.castRingHom ℚ_[p])).eval z - ((u₀.appr α : ℤ) : ℚ_[p])) +
          (-(w₀ - ((u₀.appr α : ℤ) : ℚ_[p]))) := by ring
    rw [hsplit]
    exact (Padic.nonarchimedean _ _).trans (max_le h1 (by rwa [norm_neg]))
  · have hsplit : (Q.map (Int.castRingHom ℚ_[p])).eval z - ((u₀.appr α : ℤ) : ℚ_[p]) =
        ((Q.map (Int.castRingHom ℚ_[p])).eval z - w₀) + (w₀ - ((u₀.appr α : ℤ) : ℚ_[p])) := by
      ring
    rw [hsplit]
    exact (Padic.nonarchimedean _ _).trans (max_le h2 happr)

private lemma norm_smul_p_zpow_sub_le_one_iff (α : ℕ) (x y : ℚ_[p]) :
    ‖(p : ℚ_[p]) ^ (-(α : ℤ)) * x - (p : ℚ_[p]) ^ (-(α : ℤ)) * y‖ ≤ 1 ↔
      ‖x - y‖ ≤ (p : ℝ) ^ (-(α : ℤ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnorm : ‖(p : ℚ_[p]) ^ (-(α : ℤ))‖ = (p : ℝ) ^ (α : ℤ) := by
    rw [norm_zpow, Padic.norm_p, inv_zpow, zpow_neg, inv_inv]
  rw [← mul_sub, norm_mul, hnorm, zpow_neg, ← le_inv_mul_iff₀ (zpow_pos hp_pos (α : ℤ)), mul_one]

private lemma toMvPolynomial_smul_map (α : ℕ) (Q : ℤ[X]) :
    (((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])).toMvPolynomial (0 : Fin 1) =
      ((p : ℚ_[p]) ^ (-(α : ℤ))) • (Q.toMvPolynomial (0 : Fin 1)).map (Int.castRingHom ℚ_[p]) := by
  have hmap : (Q.map (Int.castRingHom ℚ_[p])).toMvPolynomial (0 : Fin 1) =
      (Q.toMvPolynomial (0 : Fin 1)).map (Int.castRingHom ℚ_[p]) := by
    induction Q using Polynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | monomial k c =>
      rw [Polynomial.map_monomial, Polynomial.toMvPolynomial_monomial,
        Polynomial.toMvPolynomial_monomial, MvPolynomial.map_monomial]
  rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.toMvPolynomial_C, ← MvPolynomial.smul_eq_C_mul,
    hmap]

private lemma bddAbove_congruenceCount_range (α : ℕ) (Q : MvPolynomial (Fin n) ℤ) :
    BddAbove (Set.range fun a : ℤ ↦
      (p : ℝ) ^ (-(n * α : ℤ)) * (congruenceCount p α Q a : ℝ)) := by
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [congruenceCount_normalized_eq_measure]
  exact padicProdMeasure_real_sublevel_le_one fun _ hz ↦ hz.1

private lemma padicProdMeasure_fin1_eq_localAddHaar [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {A : Set ℚ_[p]} (hA : MeasurableSet A) :
    (padicProdMeasure p 1).real {w : Fin 1 → ℚ_[p] | w 0 ∈ A} =
      (TauCeti.localAddHaar ℚ_[p]).real A := by
  let e := (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℚ_[p])).symm
  have hmp : MeasurePreserving e (TauCeti.localAddHaar ℚ_[p]) (padicProdMeasure p 1) := by
    simpa [padicProdMeasure_def, e] using
      (measurePreserving_piUnique (fun _ : Fin 1 ↦ TauCeti.localAddHaar ℚ_[p])).symm
  have hmeas : MeasurableSet {w : Fin 1 → ℚ_[p] | w 0 ∈ A} :=
    hA.preimage (measurable_pi_apply 0)
  have hpre : e ⁻¹' {w : Fin 1 → ℚ_[p] | w 0 ∈ A} = A := by ext z; rfl
  rw [Measure.real, Measure.real, ← hmp.measure_preimage hmeas.nullMeasurableSet, hpre]

private lemma min_one_inv_eq_inv_max_one {x : ℝ} (hx : 0 < x) :
    min 1 x⁻¹ = (max 1 x)⁻¹ := by
  by_cases h : x ≤ 1
  · rw [max_eq_left h, inv_one, min_eq_left ((one_le_inv₀ hx).mpr h)]
  · push Not at h
    rw [max_eq_right h.le, min_eq_right ((inv_le_one₀ hx).mpr h.le)]

private lemma congruence_n1_lower_core [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (α : ℕ) (Q : ℤ[X]) :
    let Pα : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])
    ∃ a₀ : ℤ, ∃ z₀ ∈ padicIntSet p, univarH Pα z₀ = univarHInf Pα ∧
      (univarHInf Pα = 0 →
        (p : ℝ) ^ (-(α : ℤ)) *
          (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a₀ : ℝ) = 1) ∧
      (0 < univarHInf Pα →
        (TauCeti.localAddHaar ℚ_[p]).real (padicBall p z₀ (univarHInf Pα)⁻¹ ∩ padicIntSet p) ≤
          (p : ℝ) ^ (-(α : ℤ)) *
            (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a₀ : ℝ)) := by
  intro Pα
  let Pmv : MvPolynomial (Fin 1) ℚ_[p] := Pα.toMvPolynomial (0 : Fin 1)
  have hPmv_eq : Pmv =
      ((p : ℚ_[p]) ^ (-(α : ℤ))) • (Q.toMvPolynomial (0 : Fin 1)).map (Int.castRingHom ℚ_[p]) :=
    toMvPolynomial_smul_map α Q
  obtain ⟨z₀, hz₀, hz₀_min⟩ := exists_mem_padicIntSet_univarH_eq_univarHInf Pα
  let w₀ : Fin 1 → ℚ_[p] := fun _ ↦ z₀
  have hw₀ : w₀ ∈ padicIntBox p 1 := mem_padicIntBox_iff.mpr fun _ ↦ mem_padicIntSet_iff.mp hz₀
  obtain ⟨a₀, ha₀⟩ := exists_int_sublevel_eq_eval α (Q.toMvPolynomial (0 : Fin 1)) hw₀
  have hcount :
      (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a₀ : ℝ) =
      (padicProdMeasure p 1).real {z ∈ padicIntBox p 1 | ‖Pmv.eval z - Pmv.eval w₀‖ ≤ 1} := by
    have hm := congruenceCount_normalized_eq_measure (p := p) α (Q.toMvPolynomial (0 : Fin 1)) a₀
    simp only [Nat.cast_one, one_mul] at hm
    rw [hm, ha₀]
    congr 1; ext z
    simp only [mem_ofPred_eq, hPmv_eq, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    exact and_congr_right fun _ ↦ (norm_smul_p_zpow_sub_le_one_iff α _ _).symm
  refine ⟨a₀, z₀, hz₀, hz₀_min, fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · have hmv0 : mvH Pmv w₀ = 0 := by rw [mvH_toMvPolynomial, hz₀_min, h0]
    rw [hcount, show {z ∈ padicIntBox p 1 | ‖Pmv.eval z - Pmv.eval w₀‖ ≤ 1} = padicIntBox p 1 by
      ext z; simp [eval_eq_of_mvH_eq_zero Pmv hmv0 z], padicProdMeasure_real_padicIntBox]
  · have hmv_min : mvH Pmv w₀ = mvHInf Pmv := by
      rw [mvH_toMvPolynomial, mvHInf_toMvPolynomial, hz₀_min]
    have hmv_pos : 0 < mvHInf Pmv := by rwa [mvHInf_toMvPolynomial]
    have hsub := padicBoxBall_subset_congruence_sublevel Pmv hmv_min hmv_pos
    rw [mvHInf_toMvPolynomial] at hsub
    have hball_eq : padicBoxBall p w₀ (univarHInf Pα)⁻¹ ∩ padicIntBox p 1 =
        {w : Fin 1 → ℚ_[p] | w 0 ∈ padicBall p z₀ (univarHInf Pα)⁻¹ ∩ padicIntSet p} := by
      ext w
      simp only [mem_inter_iff, mem_padicBoxBall_iff, mem_padicIntBox_iff, mem_ofPred_eq,
        mem_padicBall_iff, mem_padicIntSet_iff, w₀]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2 0⟩, fun ⟨h1, h2⟩ ↦
        ⟨fun i ↦ by fin_cases i; exact h1, fun i ↦ by fin_cases i; exact h2⟩⟩
    rw [hcount, ← padicProdMeasure_fin1_eq_localAddHaar
      ((measurableSet_padicBall _ _).inter measurableSet_padicIntSet), ← hball_eq]
    exact measureReal_mono hsub (ne_top_of_le_ne_top (by simp [padicProdMeasure_padicIntBox])
      (measure_mono fun _ h ↦ h.1))

/-- Univariate lower bound in eq. (11) (Section 4 of `arXiv:2012.08211v1`):
$p^{-1} \min(1, \mathcal{H}_\alpha^{-1}) < \sup_{a \in \mathbb{Z}} p^{-\alpha} N_{a,\alpha}$. -/
theorem congruence_n1_lower_bound (α : ℕ) (Q : ℤ[X]) :
    let Pα : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])
    (p : ℝ)⁻¹ * (max 1 (univarHInf Pα))⁻¹ <
      sSup (Set.range fun a : ℤ ↦
        (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a : ℝ)) := by
  intro Pα
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  obtain ⟨a₀, z₀, hz₀, _, hzero, hpos_bound⟩ := congruence_n1_lower_core (p := p) α Q
  have hbdd : BddAbove (Set.range fun a : ℤ ↦
      (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a : ℝ)) := by
    simpa using bddAbove_congruenceCount_range (p := p) (n := 1) α (Q.toMvPolynomial (0 : Fin 1))
  have hle_sup :
      (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a₀ : ℝ) ≤
      sSup (Set.range fun a : ℤ ↦
        (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a : ℝ)) :=
    le_csSup hbdd ⟨a₀, rfl⟩
  rcases eq_or_lt_of_le (univarHInf_nonneg Pα) with h0 | hpos
  · have h0' : univarHInf Pα = 0 := h0.symm
    have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [h0', max_eq_left zero_le_one, inv_one, mul_one]
    exact (inv_lt_one_of_one_lt₀ hp_gt).trans_le ((hzero h0').symm.le.trans hle_sup)
  · calc (p : ℝ)⁻¹ * (max 1 (univarHInf Pα))⁻¹
        = (p : ℝ)⁻¹ * min 1 (univarHInf Pα)⁻¹ := by rw [min_one_inv_eq_inv_max_one hpos]
      _ < (TauCeti.localAddHaar ℚ_[p]).real
            (padicBall p z₀ (univarHInf Pα)⁻¹ ∩ padicIntSet p) :=
          localAddHaar_real_padicBall_inter_padicIntSet_gt hz₀ (inv_pos.mpr hpos)
      _ ≤ (p : ℝ) ^ (-(α : ℤ)) *
            (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a₀ : ℝ) :=
          hpos_bound hpos
      _ ≤ _ := hle_sup

/-- Integer-valuation sharpening of eq. (11) (Section 4 of `arXiv:2012.08211v1`):
when $\mathcal{H}_\alpha = p^m$ for some $m \in \mathbb{Z}$,
$\min(1, \mathcal{H}_\alpha^{-1}) \le \sup_{a \in \mathbb{Z}} p^{-\alpha} N_{a,\alpha}$. -/
theorem congruence_n1_lower_bound_intVal (α : ℕ) (Q : ℤ[X]) :
    let Pα : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])
    (∃ m : ℤ, univarHInf Pα = (p : ℝ) ^ m) →
      (max 1 (univarHInf Pα))⁻¹ ≤
        sSup (Set.range fun a : ℤ ↦
          (p : ℝ) ^ (-(α : ℤ)) *
            (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a : ℝ)) := by
  intro Pα ⟨m, hm⟩
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  obtain ⟨a₀, z₀, hz₀, _, _, hpos_bound⟩ := congruence_n1_lower_core (p := p) α Q
  have hbdd : BddAbove (Set.range fun a : ℤ ↦
      (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a : ℝ)) := by
    simpa using bddAbove_congruenceCount_range (p := p) (n := 1) α (Q.toMvPolynomial (0 : Fin 1))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpos : 0 < univarHInf Pα := hm ▸ zpow_pos hp_pos m
  have hinv : (univarHInf Pα)⁻¹ = (p : ℝ) ^ (-m) := by rw [hm, zpow_neg]
  calc (max 1 (univarHInf Pα))⁻¹
      = min 1 ((p : ℝ) ^ (-m)) := by rw [← min_one_inv_eq_inv_max_one hpos, hinv]
    _ = (TauCeti.localAddHaar ℚ_[p]).real (padicBall p z₀ ((p : ℝ) ^ (-m)) ∩ padicIntSet p) :=
        (localAddHaar_real_padicBall_inter_padicIntSet_zpow hz₀ m).symm
    _ = (TauCeti.localAddHaar ℚ_[p]).real
          (padicBall p z₀ (univarHInf Pα)⁻¹ ∩ padicIntSet p) := by rw [hinv]
    _ ≤ (p : ℝ) ^ (-(α : ℤ)) *
          (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a₀ : ℝ) :=
        hpos_bound hpos
    _ ≤ _ := le_csSup hbdd ⟨a₀, rfl⟩

end LowerBound

section PropositionCongruenceBound

private lemma totalDegree_smul_map_le {p : ℕ} [Fact p.Prime] {n : ℕ} (c : ℚ_[p])
    (Q : MvPolynomial (Fin n) ℤ) :
    (c • Q.map (Int.castRingHom ℚ_[p])).totalDegree ≤ Q.totalDegree := by
  refine (MvPolynomial.totalDegree_smul_le c _).trans ?_
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hs
  exact MvPolynomial.mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, map_zero])

private lemma coeff_toMvPolynomial_single (Q : ℤ[X]) (k : ℕ) :
    (Q.toMvPolynomial (0 : Fin 1)).coeff (Finsupp.single 0 k) = Q.coeff k := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = n
    · subst h; simp
    · have hne : Finsupp.single (0 : Fin 1) n ≠ Finsupp.single 0 k := fun heq ↦
        h (by simpa using (congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq).symm)
      simp [h, hne]

/-- Proposition 1.6 (eq. (10) of `arXiv:2012.08211v1`): for every $d, n \in \mathbb{N}$ there
exists $C_{d,n} > 0$ such that
$\sup_{a \in \mathbb{Z}} p^{-n\alpha} N_{a,\alpha} \le C_{d,n} \min(1, \mathcal{H}_\alpha^{-1})$
for all primes $p$, $\alpha \in \mathbb{N}$, and $Q \in \mathbb{Z}[X_1, \dots, X_n]$ of total
degree $\le d$. -/
theorem congruence_bound_several (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (α : ℕ) (Q : MvPolynomial (Fin n) ℤ),
      Q.totalDegree ≤ d →
      let Pα : MvPolynomial (Fin n) ℚ_[p] :=
        ((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])
      sSup (Set.range fun a : ℤ ↦
          (p : ℝ) ^ (-(n * α : ℤ)) * (congruenceCount p α Q a : ℝ)) ≤
        C * (max 1 (mvHInf Pα))⁻¹ := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_mvSublevel_bound d n
  refine ⟨C, hC_pos, fun p _ α Q hdeg ↦ ?_⟩
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  let Pα : MvPolynomial (Fin n) ℚ_[p] :=
    ((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [congruenceCount_normalized_eq_measure]
  have hset : {z ∈ padicIntBox p n |
      ‖(Q.map (Int.castRingHom ℚ_[p])).eval z - (a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(α : ℤ))} =
      {z ∈ padicIntBox p n |
        ‖Pα.eval z - (p : ℚ_[p]) ^ (-(α : ℤ)) * (a : ℚ_[p])‖ ≤ 1} := by
    ext z
    simp only [mem_ofPred_eq, Pα, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    exact and_congr_right fun _ ↦ (norm_smul_p_zpow_sub_le_one_iff α _ _).symm
  rw [hset]
  exact hbound p Pα ((totalDegree_smul_map_le _ Q).trans hdeg) _

/-- Proposition 1.6 (eq. (11) of `arXiv:2012.08211v1`):
univariate two-sided congruence bound with the integer-valuation sharpening. -/
theorem congruence_bound_univar (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (α : ℕ) (Q : ℤ[X]),
      Q.natDegree ≤ d →
      let Pα : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])
      let S : ℝ := sSup (Set.range fun a : ℤ ↦
        (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a : ℝ))
      (p : ℝ)⁻¹ * (max 1 (univarHInf Pα))⁻¹ < S ∧
        S ≤ C * (max 1 (univarHInf Pα))⁻¹ ∧
        ((∃ m : ℤ, univarHInf Pα = (p : ℝ) ^ m) →
          (max 1 (univarHInf Pα))⁻¹ ≤ S ∧ S ≤ C * (univarHInf Pα)⁻¹) := by
  obtain ⟨C, hC_pos, hsev⟩ := congruence_bound_several d 1
  refine ⟨C, hC_pos, fun p _ α Q hdeg ↦ ?_⟩
  let Pα : ℚ_[p][X] := ((p : ℚ_[p]) ^ (-(α : ℤ))) • Q.map (Int.castRingHom ℚ_[p])
  let S : ℝ := sSup (Set.range fun a : ℤ ↦
    (p : ℝ) ^ (-(α : ℤ)) * (congruenceCount p α (Q.toMvPolynomial (0 : Fin 1)) a : ℝ))
  have hlow : (p : ℝ)⁻¹ * (max 1 (univarHInf Pα))⁻¹ < S := congruence_n1_lower_bound α Q
  have hup : S ≤ C * (max 1 (univarHInf Pα))⁻¹ := by
    have hdeg_mv : (Q.toMvPolynomial (0 : Fin 1)).totalDegree ≤ d := by
      have hle : (Q.toMvPolynomial (0 : Fin 1)).totalDegree ≤ Q.natDegree := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun β hβ ↦ ?_
        have hnz : (Q.toMvPolynomial (0 : Fin 1)).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
        have hβ_eq : β = Finsupp.single 0 (β 0) :=
          Finsupp.ext fun i ↦ by fin_cases i; simp
        rw [hβ_eq] at hnz ⊢
        rw [Finsupp.sum_single_index rfl]
        exact Polynomial.le_natDegree_of_ne_zero (by
          rwa [coeff_toMvPolynomial_single] at hnz)
      exact hle.trans hdeg
    have h := hsev p α (Q.toMvPolynomial (0 : Fin 1)) hdeg_mv
    simp only [Nat.cast_one, one_mul] at h
    rwa [← toMvPolynomial_smul_map α Q, mvHInf_toMvPolynomial] at h
  refine ⟨hlow, hup, fun hm ↦ ⟨congruence_n1_lower_bound_intVal α Q hm, ?_⟩⟩
  obtain ⟨m, hm_eq⟩ := hm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpos : 0 < univarHInf Pα := hm_eq ▸ zpow_pos hp_pos m
  exact hup.trans <| mul_le_mul_of_nonneg_left
    (inv_anti₀ hpos (le_max_right 1 (univarHInf Pα))) hC_pos.le

end PropositionCongruenceBound

end Papers.arxiv_2012_08211
end
