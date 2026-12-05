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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.MeasureTheory.Group.LocalFieldScaling

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Lattice
import TauCeti.Algebra.Group.AddChar
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Multivariate p-adic Product Measure, Taylor Expansion, and H/J Functionals

Multivariate definitions and foundational lemmas for `arXiv:2012.08211v1` (Sections 1, 2, 4, 9,
and 10): `padicProdMeasure`, `padicIntBox`, `padicBoxBall`, character orthogonality, `SL_n(ℤ)`
measure invariance, Fubini slicing, Hasse-derivative Taylor expansions, `mvH`, `mvJ`,
`mvGradNorm`, `mvHInf`, `mvJInf`, `mvOscInt`, `mvOscIntFull`, `congruenceCount`, and `Fin 1`
bridges, proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set ValuativeRel
open scoped NNReal ENNReal Pointwise

section MultivariateMeasure
/-- Product additive Haar measure on `ℚ_p^n = Fin n → ℚ_[p]`, normalized on `ℤ_p^n`. -/
def padicProdMeasure (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (n : ℕ) :
    Measure (Fin n → ℚ_[p]) := Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar ℚ_[p]
theorem padicProdMeasure_def (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (n : ℕ) : padicProdMeasure p n = Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar ℚ_[p] := by
  rfl
instance instSigmaFinitePadicProdMeasure (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (n : ℕ) : SigmaFinite (padicProdMeasure p n) := by
  rw [padicProdMeasure_def]; infer_instance
instance instIsAddHaarMeasurePadicProdMeasure (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (n : ℕ) : (padicProdMeasure p n).IsAddHaarMeasure := by
  rw [padicProdMeasure_def]; infer_instance
/-- The `n`-dimensional `p`-adic integer box `ℤ_p^n = {z : Fin n → ℚ_p | ∀ i, ‖z i‖ ≤ 1}`. -/
def padicIntBox (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (Fin n → ℚ_[p]) := {z | ∀ i, ‖z i‖ ≤ 1}
theorem padicIntBox_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicIntBox p n = {z | ∀ i, ‖z i‖ ≤ 1} := by rfl
/-- Closed `p`-adic `ℓ^∞` ball `B_r(z₀) = {z : Fin n → ℚ_p | ∀ i, ‖z i - z₀ i‖ ≤ r}`. -/
def padicBoxBall (p : ℕ) [Fact p.Prime] {n : ℕ} (z₀ : Fin n → ℚ_[p]) (r : ℝ) :
    Set (Fin n → ℚ_[p]) := {z | ∀ i, ‖z i - z₀ i‖ ≤ r}
theorem padicBoxBall_def (p : ℕ) [Fact p.Prime] {n : ℕ} (z₀ : Fin n → ℚ_[p]) (r : ℝ) :
    padicBoxBall p z₀ r = {z | ∀ i, ‖z i - z₀ i‖ ≤ r} := by rfl

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
private lemma p_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
private lemma one_lt_p_real : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma neZero_p_pow' (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
private lemma toReal_p_zpow_pow (m : ℤ) (n : ℕ) :
    (((p : ℝ≥0∞) ^ (-m)) ^ n).toReal = (p : ℝ) ^ (-(n * m : ℤ)) := by
  have hp0 : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← ENNReal.coe_natCast p, ← ENNReal.coe_zpow hp0, ← ENNReal.coe_pow, ENNReal.coe_toReal,
    NNReal.coe_pow, NNReal.coe_zpow, NNReal.coe_natCast, ← zpow_natCast, ← zpow_mul]
  congr 1; ring
@[simp, grind =] theorem mem_padicIntBox_iff {z : Fin n → ℚ_[p]} :
    z ∈ padicIntBox p n ↔ ∀ i, ‖z i‖ ≤ 1 := by rfl
theorem padicIntBox_eq_univ_pi (n : ℕ) :
    padicIntBox p n = Set.univ.pi fun _ : Fin n ↦ padicIntSet p := by ext z; simp
theorem padicIntBox_eq_integerBox (n : ℕ) :
    padicIntBox p n = TauCeti.integerBox ℚ_[p] (Fin n) := by
  rw [padicIntBox_eq_univ_pi, TauCeti.integerBox_def, padicIntSet_eq_integerRing]
theorem isCompact_padicIntBox (n : ℕ) : IsCompact (padicIntBox p n) :=
  padicIntBox_eq_univ_pi (p := p) n ▸ isCompact_univ_pi fun _ ↦ isCompact_padicIntSet
theorem isOpen_padicIntBox (n : ℕ) : IsOpen (padicIntBox p n) :=
  padicIntBox_eq_univ_pi (p := p) n ▸ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_padicIntSet
@[simp, grind =] theorem mem_padicBoxBall_iff {z₀ z : Fin n → ℚ_[p]} {r : ℝ} :
    z ∈ padicBoxBall p z₀ r ↔ ∀ i, ‖z i - z₀ i‖ ≤ r := by rfl
theorem padicBoxBall_eq_univ_pi (z₀ : Fin n → ℚ_[p]) (r : ℝ) :
    padicBoxBall p z₀ r = Set.univ.pi fun i : Fin n ↦ padicBall p (z₀ i) r := by ext z; simp
private lemma closed_boxBall (z₀ : Fin n → ℚ_[p]) (r : ℝ) : IsClosed (padicBoxBall p z₀ r) :=
  padicBoxBall_eq_univ_pi (p := p) z₀ r ▸ isClosed_set_pi fun i _ ↦ isClosed_padicBall (z₀ i) r
theorem padicBoxBall_eq_of_mem {z₀ z₁ : Fin n → ℚ_[p]} {r : ℝ} (h : z₁ ∈ padicBoxBall p z₀ r) :
    padicBoxBall p z₀ r = padicBoxBall p z₁ r := by
  rw [padicBoxBall_eq_univ_pi, padicBoxBall_eq_univ_pi]
  exact Set.pi_congr rfl fun i _ ↦
    padicBall_eq_of_mem (mem_padicBall_iff.mpr (mem_padicBoxBall_iff.mp h i))
theorem padicBoxBall_subset_padicIntBox {z₀ : Fin n → ℚ_[p]} (hz₀ : z₀ ∈ padicIntBox p n)
    {r : ℝ} (hr : r ≤ 1) : padicBoxBall p z₀ r ⊆ padicIntBox p n := fun z hz i ↦
  sub_add_cancel (z i) (z₀ i) ▸ (Padic.nonarchimedean _ _).trans
    (max_le ((mem_padicBoxBall_iff.mp hz i).trans hr) (mem_padicIntBox_iff.mp hz₀ i))
theorem padicIntBox_eq_iUnion_padicBoxBall (m : ℕ) : padicIntBox p n = ⋃ x : Fin n → Fin (p ^ m),
    padicBoxBall p (fun i ↦ ((x i : ℕ) : ℚ_[p])) ((p : ℝ) ^ (-(m : ℤ))) := by
  ext z; simp only [mem_padicIntBox_iff, mem_iUnion, mem_padicBoxBall_iff]
  refine ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ padicBoxBall_subset_padicIntBox
    (fun i ↦ Int.cast_natCast (R := ℚ_[p]) (x i : ℕ) ▸ Padic.norm_int_le_one ((x i : ℕ) : ℤ))
    (zpow_le_one_of_nonpos₀ (one_lt_p_real (p := p)).le (by omega)) hx⟩
  have hc : ∀ i : Fin n, ∃ y : Fin (p ^ m), ‖z i - ((y : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    fun i ↦ by
      have hm : z i ∈ padicIntSet p := mem_padicIntSet_iff.mpr (hz i)
      rw [padicIntSet_eq_biUnion_padicBall m, mem_iUnion₂] at hm
      obtain ⟨y, hy, hzy⟩ := hm; exact ⟨⟨y, Finset.mem_range.mp hy⟩, mem_padicBall_iff.mp hzy⟩
  choose x hx using hc; exact ⟨x, hx⟩
theorem pairwiseDisjoint_padicBoxBall_fin (m : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n → Fin (p ^ m)))
      fun x ↦ padicBoxBall p (fun i ↦ ((x i : ℕ) : ℚ_[p])) ((p : ℝ) ^ (-(m : ℤ))) := by
  intro x _ y _ hxy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hd := pairwiseDisjoint_padicBall_range (p := p) m
    (Finset.mem_range.mpr (x i).isLt) (Finset.mem_range.mpr (y i).isLt) (Fin.val_ne_of_ne hi)
  rw [Function.onFun, Set.disjoint_left] at hd ⊢
  exact fun z hzx hzy ↦ hd (mem_padicBall_iff.mpr (mem_padicBoxBall_iff.mp hzx i))
    (mem_padicBall_iff.mpr (mem_padicBoxBall_iff.mp hzy i))
private lemma preimage_intMatrix_eq_image_inv (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det = 1)
    (S : Set (Fin n → ℚ_[p])) : (A.map (Int.castRingHom ℚ_[p])).mulVec ⁻¹' S =
      ((A⁻¹).map (Int.castRingHom ℚ_[p])).mulVec '' S := by
  have hu : IsUnit A.det := hdet ▸ isUnit_one
  have hm1 : (A.map (Int.castRingHom ℚ_[p])) * ((A⁻¹).map (Int.castRingHom ℚ_[p])) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have hm2 : ((A⁻¹).map (Int.castRingHom ℚ_[p])) * (A.map (Int.castRingHom ℚ_[p])) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hu, Matrix.map_one _ (map_zero _) (map_one _)]
  ext z; simp only [mem_preimage, mem_image]
  exact ⟨fun hz ↦ ⟨_, hz, by rw [Matrix.mulVec_mulVec, hm2, Matrix.one_mulVec]⟩,
    fun ⟨_, hw, hzw⟩ ↦ by rwa [← hzw, Matrix.mulVec_mulVec, hm1, Matrix.one_mulVec]⟩
private lemma image_intMatrix_subset_box (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.castRingHom ℚ_[p])).mulVec '' padicIntBox p n ⊆ padicIntBox p n := by
  classical
  rintro _ ⟨z, hz, rfl⟩; rw [mem_padicIntBox_iff]; intro i; rw [Matrix.mulVec, dotProduct]
  refine Finset.univ.induction_on (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Matrix.map_apply]
  exact (Padic.nonarchimedean _ _).trans (max_le ((norm_mul _ _).trans_le ((mul_le_mul
    (Padic.norm_int_le_one (A i a)) (mem_padicIntBox_iff.mp hz a) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1))) ih)
theorem image_intMatrix_padicIntBox (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det = 1) :
    (A.map (Int.castRingHom ℚ_[p])).mulVec '' padicIntBox p n = padicIntBox p n := by
  refine Subset.antisymm (image_intMatrix_subset_box A) fun z hz ↦
    ⟨_, image_intMatrix_subset_box A⁻¹ ⟨z, hz, rfl⟩, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_nonsing_inv A (hdet ▸ isUnit_one),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

section WithMeasurableSpace
variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
theorem measurableSet_padicIntBox (n : ℕ) : MeasurableSet (padicIntBox p n) :=
  (isOpen_padicIntBox n).measurableSet
theorem measurableSet_padicBoxBall (z₀ : Fin n → ℚ_[p]) (r : ℝ) :
    MeasurableSet (padicBoxBall p z₀ r) := (closed_boxBall z₀ r).measurableSet
theorem padicProdMeasure_padicIntBox (n : ℕ) : padicProdMeasure p n (padicIntBox p n) = 1 := by
  rw [padicProdMeasure_def, padicIntBox_eq_univ_pi, Measure.pi_pi]
  simp [localAddHaar_padicIntSet]
theorem padicProdMeasure_real_padicIntBox (n : ℕ) :
    (padicProdMeasure p n).real (padicIntBox p n) = 1 := by
  simp [Measure.real, padicProdMeasure_padicIntBox]
theorem padicProdMeasure_padicBoxBall_zpow (z₀ : Fin n → ℚ_[p]) (m : ℤ) :
    padicProdMeasure p n (padicBoxBall p z₀ ((p : ℝ) ^ (-m))) = ((p : ℝ≥0∞) ^ (-m)) ^ n := by
  rw [padicProdMeasure_def, padicBoxBall_eq_univ_pi, Measure.pi_pi]
  simp only [localAddHaar_padicBall_zpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem padicProdMeasure_real_padicBoxBall_zpow (z₀ : Fin n → ℚ_[p]) (m : ℤ) :
    (padicProdMeasure p n).real (padicBoxBall p z₀ ((p : ℝ) ^ (-m))) =
      (p : ℝ) ^ (-(n * m : ℤ)) := by
  rw [Measure.real, padicProdMeasure_padicBoxBall_zpow, toReal_p_zpow_pow]
theorem setIntegral_padicIntBox_eq_sum_padicBoxBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) {F : (Fin n → ℚ_[p]) → E}
    (hF : IntegrableOn F (padicIntBox p n) (padicProdMeasure p n)) :
    ∫ z in padicIntBox p n, F z ∂(padicProdMeasure p n) = ∑ x : Fin n → Fin (p ^ m),
      ∫ z in padicBoxBall p (fun i ↦ ((x i : ℕ) : ℚ_[p])) ((p : ℝ) ^ (-(m : ℤ))),
        F z ∂(padicProdMeasure p n) := by
  let B := fun x : Fin n → Fin (p ^ m) ↦
    padicBoxBall p (fun i ↦ ((x i : ℕ) : ℚ_[p])) ((p : ℝ) ^ (-(m : ℤ)))
  have hu : padicIntBox p n = ⋃ x ∈ (Finset.univ : Finset (Fin n → Fin (p ^ m))), B x := by
    rw [padicIntBox_eq_iUnion_padicBoxBall (p := p) (n := n) m]; ext z; simp [B]
  conv_lhs => rw [hu]
  exact MeasureTheory.integral_biUnion_finset Finset.univ
    (fun _ _ ↦ measurableSet_padicBoxBall _ _)
    (by rw [Finset.coe_univ]; exact pairwiseDisjoint_padicBoxBall_fin m)
    fun x hx ↦ hF.mono_set (hu ▸ Set.subset_biUnion_of_mem (u := B) hx)
theorem setIntegral_padicBoxBall_zpow_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : Fin n → ℚ_[p]) (m : ℤ) (F : (Fin n → ℚ_[p]) → E) :
    ∫ z in padicBoxBall p z₀ ((p : ℝ) ^ (-m)), F z ∂(padicProdMeasure p n) =
      ((p : ℝ) ^ (-(n * m : ℤ))) •
        ∫ w in padicIntBox p n, F (z₀ + (p : ℚ_[p]) ^ m • w) ∂(padicProdMeasure p n) := by
  let c : ℚ_[p] := (p : ℚ_[p]) ^ m; have hc : c ≠ 0 := zpow_ne_zero m p_ne_zero
  let φ : Fin n → (ℚ_[p] ≃ₜ ℚ_[p]) := fun i ↦
    (Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addLeft (z₀ i))
  let Φ := Homeomorph.piCongrRight φ
  have hcoord : ∀ (i : Fin n) (t : Set ℚ_[p]), ((p : ℝ≥0∞) ^ (-m)) *
      TauCeti.localAddHaar ℚ_[p] ((φ i) ⁻¹' t) = TauCeti.localAddHaar ℚ_[p] t := fun i t ↦ by
    have hpre : (φ i) ⁻¹' t = c⁻¹ • ((-z₀ i) +ᵥ t) := Set.ext fun u ↦
      ⟨fun hu ↦ ⟨-z₀ i + φ i u, ⟨_, hu, rfl⟩, by simp [φ, inv_mul_cancel_left₀ hc]⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by simpa [← h, φ, mul_inv_cancel_left₀ hc] using hy⟩
    have hnn : (‖c⁻¹‖₊ : ℝ≥0∞) = (p : ℝ≥0∞) ^ m := by
      rw [show ‖c⁻¹‖₊ = (p : ℝ≥0) ^ m from NNReal.eq (by
          rw [coe_nnNorm, norm_inv, norm_zpow, Padic.norm_p, inv_zpow, inv_inv]; push_cast; rfl),
        ENNReal.coe_zpow (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), ENNReal.coe_natCast]
    rw [hpre, TauCeti.addHaar_smul_of_isNonarchimedeanLocalField (TauCeti.localAddHaar ℚ_[p]),
      measure_vadd, ← ENNReal.coe_nnratCast, Padic.normalizedAbsoluteValue_eq_nnnorm p, hnn,
      ← mul_assoc, ← ENNReal.zpow_add (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (ENNReal.natCast_ne_top p), neg_add_cancel, zpow_zero, one_mul]
  have hmap : padicProdMeasure p n =
      (((p : ℝ≥0∞) ^ (-m)) ^ n) • Measure.map Φ.toMeasurableEquiv (padicProdMeasure p n) :=
    (padicProdMeasure_def p n).trans <| Measure.pi_eq fun s hs ↦ by
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply Φ.toMeasurableEquiv.measurable (MeasurableSet.univ_pi hs),
        show Φ.toMeasurableEquiv ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ (φ i) ⁻¹' s i from rfl,
        padicProdMeasure_def, Measure.pi_pi (fun _ : Fin n ↦ TauCeti.localAddHaar ℚ_[p]),
        show ((p : ℝ≥0∞) ^ (-m)) ^ n = ∏ _ : Fin n, (p : ℝ≥0∞) ^ (-m) by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hcoord i (s i)
  rw [← integral_indicator (measurableSet_padicBoxBall z₀ _)]; conv_lhs => rw [hmap]
  rw [integral_smul_measure, toReal_p_zpow_pow,
    Φ.toMeasurableEquiv.measurableEmbedding.integral_map]
  congr 1; rw [← integral_indicator (measurableSet_padicIntBox n)]; congr 1; ext w
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-m) := zpow_pos (zero_lt_one.trans one_lt_p_real) _
  have hm : Φ.toMeasurableEquiv w ∈ padicBoxBall p z₀ ((p : ℝ) ^ (-m)) ↔ w ∈ padicIntBox p n :=
    forall_congr' fun i ↦ by
      change ‖z₀ i + c * w i - z₀ i‖ ≤ (p : ℝ) ^ (-m) ↔ ‖w i‖ ≤ 1
      rw [add_sub_cancel_left, norm_mul, show ‖c‖ = (p : ℝ) ^ (-m) by
        rw [norm_zpow, Padic.norm_p, inv_zpow, zpow_neg]]
      exact ⟨fun h ↦ le_of_mul_le_mul_left (by simpa using h) hpos,
        fun h ↦ mul_le_of_le_one_right hpos.le h⟩
  by_cases hw : w ∈ padicIntBox p n
  · rw [indicator_of_mem (hm.mpr hw), indicator_of_mem hw]
    exact congrArg F (funext fun i ↦ by simp [Φ, φ, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  · rw [indicator_of_notMem (mt hm.mp hw), indicator_of_notMem hw]
theorem setIntegral_padicBoxBall_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : Fin n → ℚ_[p]) (m : ℕ) (F : (Fin n → ℚ_[p]) → E) :
    ∫ z in padicBoxBall p z₀ ((p : ℝ) ^ (-(m : ℤ))), F z ∂(padicProdMeasure p n) =
      ((p : ℝ) ^ (-(n * m : ℤ))) •
        ∫ w in padicIntBox p n, F (z₀ + (p : ℚ_[p]) ^ m • w) ∂(padicProdMeasure p n) := by
  simpa [zpow_natCast] using setIntegral_padicBoxBall_zpow_int (p := p) z₀ (m : ℤ) F
theorem integral_padicAddChar_dotProduct_padicIntBox (a : Fin n → ℚ_[p]) :
    ∫ z in padicIntBox p n, padicAddChar p (∑ i : Fin n, a i * z i) ∂(padicProdMeasure p n) =
      if ∀ i, ‖a i‖ ≤ 1 then 1 else 0 := by
  rw [padicProdMeasure_def, padicIntBox_eq_univ_pi, Measure.restrict_pi_pi]
  simp_rw [AddChar.map_sum_eq_prod]
  rw [integral_fintype_prod_eq_prod (f := fun i z ↦ padicAddChar p (a i * z))]
  simp_rw [integral_padicAddChar_mul_padicIntSet]; split_ifs with h
  · simp [h]
  · push Not at h; obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun hle ↦ absurd hle hi.not_ge)
section SLnInvariance
variable (A : Matrix (Fin n) (Fin n) ℤ)
theorem padicProdMeasure_image_intMatrix_det_one (hdet : A.det = 1) (S : Set (Fin n → ℚ_[p])) :
    padicProdMeasure p n ((A.map (Int.castRingHom ℚ_[p])).mulVec '' S) =
      padicProdMeasure p n S := by
  let A₀ : Matrix (Fin n) (Fin n) 𝒪[ℚ_[p]] := (Int.castRingHom 𝒪[ℚ_[p]]).mapMatrix A
  have hmap : A₀.map (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) = A.map (Int.castRingHom ℚ_[p]) := by
    ext i j; simp [A₀]
  simpa [hmap] using MeasureTheory.Measure.addHaar_image_mulVec (padicProdMeasure p n)
    (TauCeti.Padic.irreducible_natCast_self (p := p)) (k := 0) (A := A₀)
    (by rw [pow_zero, show A₀.det = 1 by rw [← RingHom.map_det, hdet, map_one]]) S
theorem padicProdMeasure_real_image_intMatrix_det_one (hdet : A.det = 1)
    (S : Set (Fin n → ℚ_[p])) :
    (padicProdMeasure p n).real ((A.map (Int.castRingHom ℚ_[p])).mulVec '' S) =
      (padicProdMeasure p n).real S := by
  rw [Measure.real, Measure.real, padicProdMeasure_image_intMatrix_det_one A hdet S]
theorem padicProdMeasure_preimage_intMatrix_det_one (hdet : A.det = 1)
    (S : Set (Fin n → ℚ_[p])) :
    padicProdMeasure p n ((A.map (Int.castRingHom ℚ_[p])).mulVec ⁻¹' S) =
      padicProdMeasure p n S := by
  rw [preimage_intMatrix_eq_image_inv A hdet S, padicProdMeasure_image_intMatrix_det_one A⁻¹
    (by rw [Matrix.det_nonsing_inv, hdet, Ring.inverse_one]) S]
theorem padicProdMeasure_real_preimage_intMatrix_det_one (hdet : A.det = 1)
    (S : Set (Fin n → ℚ_[p])) :
    (padicProdMeasure p n).real ((A.map (Int.castRingHom ℚ_[p])).mulVec ⁻¹' S) =
      (padicProdMeasure p n).real S := by
  rw [Measure.real, Measure.real, padicProdMeasure_preimage_intMatrix_det_one A hdet S]
end SLnInvariance
theorem padicProdMeasure_real_le_of_slice_le (hn : 0 < n) {S : Set (Fin n → ℚ_[p])}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ padicIntBox p n) {C : ℝ} (hC : 0 ≤ C)
    (hslice : ∀ y : Fin n → ℚ_[p], y ∈ padicIntBox p n →
      (TauCeti.localAddHaar ℚ_[p]).real {t : ℚ_[p] | Function.update y ⟨0, hn⟩ t ∈ S} ≤ C) :
    (padicProdMeasure p n).real S ≤ C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let μ := TauCeti.localAddHaar ℚ_[p]; let ν := padicProdMeasure p m
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℚ_[p]) 0).symm
  have hmp : MeasurePreserving e (μ.prod ν) (padicProdMeasure p (m + 1)) := by
    simpa [padicProdMeasure_def, μ, ν, e] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
  have hmeq : padicProdMeasure p (m + 1) S =
      ∫⁻ w : Fin m → ℚ_[p], μ {t : ℚ_[p] | Fin.cons t w ∈ S} ∂ν := by
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply_symm (e.measurable hS_meas)]
    exact lintegral_congr fun w ↦ congrArg μ (Set.ext fun t ↦ by simp [e])
  have hind : ∀ w : Fin m → ℚ_[p], μ {t : ℚ_[p] | Fin.cons t w ∈ S} ≤
      (padicIntBox p m).indicator (fun _ ↦ ENNReal.ofReal C) w := fun w ↦ by
    by_cases hw : w ∈ padicIntBox p m
    · rw [indicator_of_mem hw]; let y : Fin (m + 1) → ℚ_[p] := Fin.cons 0 w
      have hy : y ∈ padicIntBox p (m + 1) :=
        mem_padicIntBox_iff.mpr (Fin.forall_fin_succ.mpr ⟨by simp [y], mem_padicIntBox_iff.mp hw⟩)
      have hfin : μ {t : ℚ_[p] | Function.update y 0 t ∈ S} ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [μ, localAddHaar_padicIntSet])
          (measure_mono fun t ht ↦ mem_padicIntSet_iff.mpr
            (by simpa [y] using mem_padicIntBox_iff.mp (hS_sub ht) 0))
      rw [show {t : ℚ_[p] | Fin.cons t w ∈ S} = {t : ℚ_[p] | Function.update y 0 t ∈ S} by
        ext t; simp [y], ← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (hslice y hy)
    · have hempty : {t : ℚ_[p] | Fin.cons t w ∈ S} = ∅ := Set.ext fun t ↦
        ⟨fun ht ↦ absurd (mem_padicIntBox_iff.mpr fun j ↦
          by simpa using mem_padicIntBox_iff.mp (hS_sub ht) j.succ) hw, False.elim⟩
      rw [indicator_of_notMem hw, hempty, measure_empty]
  rw [Measure.real, ← ENNReal.toReal_ofReal hC]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hmeq ▸ lintegral_mono hind).trans ?_)
  simp [lintegral_indicator_const (measurableSet_padicIntBox m), ν, padicProdMeasure_padicIntBox]
end WithMeasurableSpace
end MultivariateMeasure

section MultivariateTaylor
/-- Multi-indices `α : Fin n →₀ ℕ` of total degree `|α| ≤ d`. -/
def mvIndexSet (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α ↦ α.sum (fun _ e ↦ e) ≤ d
theorem mvIndexSet_def (n d : ℕ) : mvIndexSet n d =
    ((Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α ↦ α.sum (fun _ e ↦ e) ≤ d := by rfl
/-- Multi-indices `α : Fin n →₀ ℕ` with `1 ≤ |α| ≤ d`. -/
def mvIndexSetPos (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (mvIndexSet n d).filter fun α ↦ 1 ≤ α.sum (fun _ e ↦ e)
theorem mvIndexSetPos_def (n d : ℕ) :
    mvIndexSetPos n d = (mvIndexSet n d).filter fun α ↦ 1 ≤ α.sum (fun _ e ↦ e) := by rfl
/-- Multi-indices `α : Fin n →₀ ℕ` with `2 ≤ |α| ≤ d`. -/
def mvIndexSetGeTwo (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (mvIndexSet n d).filter fun α ↦ 2 ≤ α.sum (fun _ e ↦ e)
theorem mvIndexSetGeTwo_def (n d : ℕ) :
    mvIndexSetGeTwo n d = (mvIndexSet n d).filter fun α ↦ 2 ≤ α.sum (fun _ e ↦ e) := by rfl
private lemma finsupp_sum_eq_sum_univ {n : ℕ} (α : Fin n →₀ ℕ) :
    α.sum (fun _ e ↦ e) = ∑ i : Fin n, α i := Finsupp.sum_fintype _ _ fun _ ↦ rfl
private lemma finsupp_sum_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    (α + β).sum (fun _ e ↦ e) = α.sum (fun _ e ↦ e) + β.sum (fun _ e ↦ e) := by
  simp [finsupp_sum_eq_sum_univ, Finset.sum_add_distrib]
theorem finsupp_eq_single_one_of_sum_eq_one {n : ℕ} {α : Fin n →₀ ℕ}
    (h : α.sum (fun _ e ↦ e) = 1) : ∃ i : Fin n, α = Finsupp.single i 1 := by
  rw [finsupp_sum_eq_sum_univ] at h
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra! hall; simp [hall] at h
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩; rcases eq_or_ne j i with rfl | hji
  · have := Finset.single_le_sum (f := fun k ↦ α k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp; omega
  · have : α i + α j ≤ ∑ k : Fin n, α k := by
      simpa [Finset.sum_pair hji.symm] using Finset.sum_le_sum_of_subset
        (f := fun k ↦ α k) (Finset.subset_univ {i, j})
    simp only [Finsupp.single_eq_of_ne hji]; omega
@[simp, grind =] theorem mem_mvIndexSet_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ mvIndexSet n d ↔ α.sum (fun _ e ↦ e) ≤ d := by
  rw [mvIndexSet_def, Finset.mem_filter, and_iff_right_iff_imp]; intro hle; rw [Finset.mem_map]
  refine ⟨Finsupp.equivFunOnFinite α, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_,
    by simp⟩
  have := Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [finsupp_sum_eq_sum_univ] at hle; change α i < d + 1; omega
@[simp, grind =] theorem mem_mvIndexSetPos_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ mvIndexSetPos n d ↔ 1 ≤ α.sum (fun _ e ↦ e) ∧ α.sum (fun _ e ↦ e) ≤ d := by
  rw [mvIndexSetPos_def, Finset.mem_filter, mem_mvIndexSet_iff, and_comm]
@[simp, grind =] theorem mem_mvIndexSetGeTwo_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ mvIndexSetGeTwo n d ↔ 2 ≤ α.sum (fun _ e ↦ e) ∧ α.sum (fun _ e ↦ e) ≤ d := by
  rw [mvIndexSetGeTwo_def, Finset.mem_filter, mem_mvIndexSet_iff, and_comm]
variable {R : Type*} [CommSemiring R] {n : ℕ}
theorem hasseDeriv_single_one (i : Fin n) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.hasseDeriv (Finsupp.single i 1) P = MvPolynomial.pderiv i P := by
  simpa using MvPolynomial.factorial_smul_hasseDeriv_single i 1 P
theorem hasseDeriv_eq_zero_of_totalDegree_lt {P : MvPolynomial (Fin n) R} {α : Fin n →₀ ℕ}
    (h : P.totalDegree < α.sum (fun _ e ↦ e)) : MvPolynomial.hasseDeriv α P = 0 := by
  ext m; change (MvPolynomial.hasseDeriv α P).coeff m = 0; rw [MvPolynomial.hasseDeriv_coeff]
  by_cases hm : P.coeff (m + α) = 0
  · simp [hm]
  · have hdeg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)
    rw [finsupp_sum_add] at hdeg; omega
theorem totalDegree_hasseDeriv_le (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    (MvPolynomial.hasseDeriv α P).totalDegree ≤ P.totalDegree - α.sum (fun _ e ↦ e) := by
  rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.hasseDeriv_coeff] at hm
  have hd := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  rw [finsupp_sum_add] at hd; omega
theorem mvPolynomial_taylor_eval_of_le {d : ℕ} {P : MvPolynomial (Fin n) R}
    (hd : P.totalDegree ≤ d) (w h : Fin n → R) : P.eval (w + h) =
      ∑ α ∈ mvIndexSet n d, (MvPolynomial.hasseDeriv α P).eval w * ∏ i : Fin n, h i ^ α i := by
  rw [MvPolynomial.eval_add_eq_finsum_hasseDeriv P w h,
    finsum_eq_sum_of_support_subset (s := mvIndexSet n d)]
  · exact Finset.sum_congr rfl fun α _ ↦ by rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  · intro α hα; rw [Function.mem_support] at hα; rw [Finset.mem_coe, mem_mvIndexSet_iff]
    by_contra! hlt; exact hα (by simp [hasseDeriv_eq_zero_of_totalDegree_lt (hd.trans_lt hlt)])
theorem mvPolynomial_taylor_eval (P : MvPolynomial (Fin n) R) (w h : Fin n → R) : P.eval (w + h) =
    ∑ α ∈ mvIndexSet n P.totalDegree,
      (MvPolynomial.hasseDeriv α P).eval w * ∏ i : Fin n, h i ^ α i :=
  mvPolynomial_taylor_eval_of_le le_rfl w h
theorem mvPolynomial_taylor_hasseDeriv_eval (P : MvPolynomial (Fin n) R) (β : Fin n →₀ ℕ)
    (w h : Fin n → R) : (MvPolynomial.hasseDeriv β P).eval (w + h) =
      ∑ γ ∈ mvIndexSet n P.totalDegree, ((β.prod fun i k ↦ (k + γ i).choose k : ℕ) : R) *
        (MvPolynomial.hasseDeriv (β + γ) P).eval w * ∏ i : Fin n, h i ^ γ i := by
  rw [mvPolynomial_taylor_eval_of_le ((totalDegree_hasseDeriv_le β P).trans (Nat.sub_le _ _)) w h]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hc := LinearMap.congr_fun (MvPolynomial.hasseDeriv_comp (R := R) γ β) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
  have hp : (γ.prod fun i k ↦ (k + β i).choose k) = (β.prod fun i k ↦ (k + γ i).choose k) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [add_comm (γ i) (β i), ← Nat.choose_symm_add]
  rw [hc, hp, add_comm γ β, nsmul_eq_mul, map_mul, map_natCast]
end MultivariateTaylor

section MultivariateFunctionals
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
private lemma cast_finsupp_sum (α : Fin n →₀ ℕ) :
    (α.sum fun _ e ↦ (e : ℝ)) = ((α.sum fun _ e ↦ e : ℕ) : ℝ) := by simp [Finsupp.sum]
private def mvSup (k₀ : ℕ) (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) : ℝ :=
  ((((mvIndexSet n P.totalDegree).filter fun α ↦ k₀ ≤ α.sum (fun _ e ↦ e)).sup fun α ↦
    ‖(MvPolynomial.hasseDeriv α P).eval z‖₊ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) : ℝ≥0) : ℝ)
/-- Local multivariate `H` functional `H_P(z) = max_{|α| ≥ 1} |∂^α P(z) / α!|^{1/|α|}`. -/
def mvH (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) : ℝ := mvSup 1 P z
theorem mvH_def (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) : mvH P z =
    (((mvIndexSetPos n P.totalDegree).sup fun α ↦
      ‖(MvPolynomial.hasseDeriv α P).eval z‖₊ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) : ℝ≥0) : ℝ) := by
  rfl
/-- Local multivariate `J` functional `J_P(z) = max_{|α| ≥ 2} |∂^α P(z) / α!|^{1/|α|}`. -/
def mvJ (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) : ℝ := mvSup 2 P z
theorem mvJ_def (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) : mvJ P z =
    (((mvIndexSetGeTwo n P.totalDegree).sup fun α ↦
      ‖(MvPolynomial.hasseDeriv α P).eval z‖₊ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) : ℝ≥0) : ℝ) := by
  rfl
/-- Gradient `ℓ^∞` norm `|∇P(z)| = max_i |∂_{z_i} P(z)|` (`0` when `n = 0`). -/
def mvGradNorm (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) : ℝ :=
  (((Finset.univ : Finset (Fin n)).sup fun i ↦ ‖(MvPolynomial.pderiv i P).eval z‖₊ : ℝ≥0) : ℝ)
theorem mvGradNorm_def (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) : mvGradNorm P z =
    (((Finset.univ : Finset (Fin n)).sup fun i ↦
      ‖(MvPolynomial.pderiv i P).eval z‖₊ : ℝ≥0) : ℝ) := by rfl
/-- Infimal multivariate `H` functional `H_P = inf_{z ∈ ℤ_p^n} H_P(z)`. -/
def mvHInf (P : MvPolynomial (Fin n) ℚ_[p]) : ℝ := sInf (mvH P '' padicIntBox p n)
theorem mvHInf_def (P : MvPolynomial (Fin n) ℚ_[p]) :
    mvHInf P = sInf (mvH P '' padicIntBox p n) := by rfl
/-- Infimal multivariate `J` functional `J_P = inf_{z ∈ ℤ_p^n} J_P(z)`. -/
def mvJInf (P : MvPolynomial (Fin n) ℚ_[p]) : ℝ := sInf (mvJ P '' padicIntBox p n)
theorem mvJInf_def (P : MvPolynomial (Fin n) ℚ_[p]) :
    mvJInf P = sInf (mvJ P '' padicIntBox p n) := by rfl
private lemma mvSup_le {k₀ : ℕ} {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]}
    {M : ℝ} (hM : 0 ≤ M) : mvSup k₀ P z ≤ M ↔
      ∀ α ∈ (mvIndexSet n P.totalDegree).filter (fun α ↦ k₀ ≤ α.sum (fun _ e ↦ e)),
        ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) ≤ M := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  rw [mvSup, show M = (Mnn : ℝ) from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact forall₂_congr fun α _ ↦ by rw [← NNReal.coe_le_coe, NNReal.coe_rpow, coe_nnNorm]
private lemma le_mvSup {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (P : MvPolynomial (Fin n) ℚ_[p])
    (z : Fin n → ℚ_[p]) {α : Fin n →₀ ℕ} (hα : k₀ ≤ α.sum (fun _ e ↦ e)) :
    ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) ≤ mvSup k₀ P z := by
  by_cases hdeg : α.sum (fun _ e ↦ e) ≤ P.totalDegree
  · simpa [mvSup, NNReal.coe_rpow] using NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun β ↦ ‖(MvPolynomial.hasseDeriv β P).eval z‖₊ ^ ((β.sum (fun _ e ↦ e) : ℝ)⁻¹))
      (Finset.mem_filter.mpr ⟨mem_mvIndexSet_iff.mpr hdeg, hα⟩))
  · have hne : α.sum (fun _ e ↦ e) ≠ 0 := (zero_lt_one.trans_le (hk₀.trans hα)).ne'
    rw [hasseDeriv_eq_zero_of_totalDegree_lt (Nat.lt_of_not_ge hdeg), map_zero, norm_zero,
      cast_finsupp_sum, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hne))]
    exact NNReal.coe_nonneg _
private lemma norm_le_mvSup_pow {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (P : MvPolynomial (Fin n) ℚ_[p])
    (z : Fin n → ℚ_[p]) {α : Fin n →₀ ℕ} (hα : k₀ ≤ α.sum (fun _ e ↦ e)) :
    ‖(MvPolynomial.hasseDeriv α P).eval z‖ ≤ (mvSup k₀ P z) ^ (α.sum (fun _ e ↦ e)) := by
  have hne : α.sum (fun _ e ↦ e) ≠ 0 := (zero_lt_one.trans_le (hk₀.trans hα)).ne'
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (le_mvSup hk₀ P z hα) (Nat.cast_nonneg (α.sum (fun _ e ↦ e)))
  rwa [← Real.rpow_mul (norm_nonneg _), cast_finsupp_sum,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne), Real.rpow_one, Real.rpow_natCast] at h
private lemma cont_mvSup (k₀ : ℕ) (P : MvPolynomial (Fin n) ℚ_[p]) : Continuous (mvSup k₀ P) :=
  NNReal.continuous_coe.comp <| Continuous.finset_sup_apply fun α _ ↦
    (NNReal.continuous_rpow_const (cast_finsupp_sum α ▸ inv_nonneg.mpr (Nat.cast_nonneg _))).comp
      (continuous_nnNorm.comp (MvPolynomial.continuous_eval (p := MvPolynomial.hasseDeriv α P)))
private lemma exists_sInf_box {g : (Fin n → ℚ_[p]) → ℝ} (hg : Continuous g) :
    ∃ z ∈ padicIntBox p n, g z = sInf (g '' padicIntBox p n) := by
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_padicIntBox n).exists_isMinOn ⟨0, fun _ ↦ by simp⟩ hg.continuousOn
  exact ⟨z, hz, (IsLeast.csInf_eq (s := g '' padicIntBox p n) (a := g z)
    ⟨⟨z, hz, rfl⟩, fun _ ⟨_, hw, h⟩ ↦ h ▸ hmin hw⟩).symm⟩
private lemma mvSup_congr {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {P Q : MvPolynomial (Fin n) ℚ_[p]}
    {z : Fin n → ℚ_[p]} (h : ∀ α, k₀ ≤ α.sum (fun _ e ↦ e) →
      MvPolynomial.hasseDeriv α P = MvPolynomial.hasseDeriv α Q) :
    mvSup k₀ P z = mvSup k₀ Q z :=
  le_antisymm ((mvSup_le (NNReal.coe_nonneg _)).mpr fun α hα ↦
      h α (Finset.mem_filter.mp hα).2 ▸ le_mvSup hk₀ Q z (Finset.mem_filter.mp hα).2)
    ((mvSup_le (NNReal.coe_nonneg _)).mpr fun α hα ↦
      (h α (Finset.mem_filter.mp hα).2).symm ▸ le_mvSup hk₀ P z (Finset.mem_filter.mp hα).2)
private lemma exists_alpha_mvSup_eq {k₀ : ℕ} {P : MvPolynomial (Fin n) ℚ_[p]}
    {z : Fin n → ℚ_[p]} (hpos : 0 < mvSup k₀ P z) :
    ∃ α ∈ (mvIndexSet n P.totalDegree).filter (fun α ↦ k₀ ≤ α.sum (fun _ e ↦ e)),
      ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) = mvSup k₀ P z := by
  let S := (mvIndexSet n P.totalDegree).filter fun α ↦ k₀ ≤ α.sum (fun _ e ↦ e)
  have hne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [mvSup, S, h] at hpos
  obtain ⟨α, hα, hs⟩ := Finset.exists_mem_eq_sup S hne
    fun β ↦ ‖(MvPolynomial.hasseDeriv β P).eval z‖₊ ^ ((β.sum (fun _ e ↦ e) : ℝ)⁻¹)
  exact ⟨α, hα, by rw [mvSup, hs, NNReal.coe_rpow, coe_nnNorm]⟩

theorem mvH_le_iff {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]} {M : ℝ} (hM : 0 ≤ M) :
    mvH P z ≤ M ↔ ∀ α ∈ mvIndexSetPos n P.totalDegree,
      ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) ≤ M := mvSup_le hM
theorem mvJ_le_iff {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]} {M : ℝ} (hM : 0 ≤ M) :
    mvJ P z ≤ M ↔ ∀ α ∈ mvIndexSetGeTwo n P.totalDegree,
      ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) ≤ M := mvSup_le hM
theorem mvGradNorm_eq_norm_grad (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p]) :
    mvGradNorm P z = ‖fun i : Fin n ↦ (MvPolynomial.pderiv i P).eval z‖ := by
  rw [mvGradNorm_def, Pi.norm_def]
theorem mvGradNorm_le_iff {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]} {M : ℝ}
    (hM : 0 ≤ M) : mvGradNorm P z ≤ M ↔ ∀ i : Fin n, ‖(MvPolynomial.pderiv i P).eval z‖ ≤ M := by
  rw [mvGradNorm_eq_norm_grad, pi_norm_le_iff_of_nonneg hM]
theorem exists_fin_mvGradNorm_eq {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]}
    (hpos : 0 < mvGradNorm P z) :
    ∃ i : Fin n, ‖(MvPolynomial.pderiv i P).eval z‖ = mvGradNorm P z := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [mvGradNorm_def, h] at hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    fun j : Fin n ↦ ‖(MvPolynomial.pderiv j P).eval z‖₊
  exact ⟨i, by rw [mvGradNorm_def, hi, coe_nnNorm]⟩
theorem exists_alpha_mvH_eq {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]}
    (hpos : 0 < mvH P z) : ∃ α ∈ mvIndexSetPos n P.totalDegree,
      ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) = mvH P z :=
  exists_alpha_mvSup_eq hpos
theorem exists_alpha_mvJ_eq {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]}
    (hpos : 0 < mvJ P z) : ∃ α ∈ mvIndexSetGeTwo n P.totalDegree,
      ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) = mvJ P z :=
  exists_alpha_mvSup_eq hpos
theorem mvHInf_le {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]}
    (hz : z ∈ padicIntBox p n) : mvHInf P ≤ mvH P z :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ NNReal.coe_nonneg _⟩ ⟨z, hz, rfl⟩
theorem mvJInf_le {P : MvPolynomial (Fin n) ℚ_[p]} {z : Fin n → ℚ_[p]}
    (hz : z ∈ padicIntBox p n) : mvJInf P ≤ mvJ P z :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ NNReal.coe_nonneg _⟩ ⟨z, hz, rfl⟩

section ExplicitPoly
variable (P : MvPolynomial (Fin n) ℚ_[p])
theorem mvH_nonneg (z : Fin n → ℚ_[p]) : 0 ≤ mvH P z := NNReal.coe_nonneg _
theorem mvJ_nonneg (z : Fin n → ℚ_[p]) : 0 ≤ mvJ P z := NNReal.coe_nonneg _
theorem mvGradNorm_nonneg (z : Fin n → ℚ_[p]) : 0 ≤ mvGradNorm P z := NNReal.coe_nonneg _
theorem mvHInf_nonneg : 0 ≤ mvHInf P := Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ mvH_nonneg P z
theorem mvJInf_nonneg : 0 ≤ mvJInf P := Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ mvJ_nonneg P z
theorem pderiv_norm_le_mvGradNorm (z : Fin n → ℚ_[p]) (i : Fin n) :
    ‖(MvPolynomial.pderiv i P).eval z‖ ≤ mvGradNorm P z := by
  simpa [mvGradNorm_def] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j ↦ ‖(MvPolynomial.pderiv j P).eval z‖₊) (Finset.mem_univ i))
theorem mvGradNorm_eq_sup' (hn : 0 < n) (z : Fin n → ℚ_[p]) :
    mvGradNorm P z = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i ↦ ‖(MvPolynomial.pderiv i P).eval z‖ :=
  le_antisymm ((mvGradNorm_le_iff (le_trans (norm_nonneg _)
    (Finset.le_sup' (fun i : Fin n ↦ ‖(MvPolynomial.pderiv i P).eval z‖)
      (Finset.mem_univ ⟨0, hn⟩)))).mpr fun i ↦
        Finset.le_sup' (fun j : Fin n ↦ ‖(MvPolynomial.pderiv j P).eval z‖) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ pderiv_norm_le_mvGradNorm P z i)
theorem hasseDeriv_rpow_le_mvH (z : Fin n → ℚ_[p]) {α : Fin n →₀ ℕ}
    (hα : 1 ≤ α.sum (fun _ e ↦ e)) :
    ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) ≤ mvH P z :=
  le_mvSup le_rfl P z hα
theorem hasseDeriv_norm_le_mvH_pow (z : Fin n → ℚ_[p]) {α : Fin n →₀ ℕ}
    (hα : 1 ≤ α.sum (fun _ e ↦ e)) :
    ‖(MvPolynomial.hasseDeriv α P).eval z‖ ≤ (mvH P z) ^ (α.sum (fun _ e ↦ e)) :=
  norm_le_mvSup_pow le_rfl P z hα
theorem hasseDeriv_rpow_le_mvJ (z : Fin n → ℚ_[p]) {α : Fin n →₀ ℕ}
    (hα : 2 ≤ α.sum (fun _ e ↦ e)) :
    ‖(MvPolynomial.hasseDeriv α P).eval z‖ ^ ((α.sum (fun _ e ↦ e) : ℝ)⁻¹) ≤ mvJ P z :=
  le_mvSup (by omega) P z hα
theorem hasseDeriv_norm_le_mvJ_pow (z : Fin n → ℚ_[p]) {α : Fin n →₀ ℕ}
    (hα : 2 ≤ α.sum (fun _ e ↦ e)) :
    ‖(MvPolynomial.hasseDeriv α P).eval z‖ ≤ (mvJ P z) ^ (α.sum (fun _ e ↦ e)) :=
  norm_le_mvSup_pow (by omega) P z hα
theorem mvJ_le_mvH (z : Fin n → ℚ_[p]) : mvJ P z ≤ mvH P z :=
  (mvJ_le_iff (mvH_nonneg P z)).mpr fun _ hα ↦
    hasseDeriv_rpow_le_mvH P z (by have := (mem_mvIndexSetGeTwo_iff.mp hα).1; omega)
theorem mvGradNorm_le_mvH (z : Fin n → ℚ_[p]) : mvGradNorm P z ≤ mvH P z :=
  (mvGradNorm_le_iff (mvH_nonneg P z)).mpr fun i ↦ by
    have hs : (Finsupp.single i 1).sum (fun _ e ↦ e) = 1 := Finsupp.sum_single_index rfl
    have h := hasseDeriv_rpow_le_mvH P z (α := Finsupp.single i 1) hs.ge
    rwa [cast_finsupp_sum, hs, Nat.cast_one, inv_one, Real.rpow_one, hasseDeriv_single_one] at h
theorem mvH_eq_max_grad_mvJ (z : Fin n → ℚ_[p]) : mvH P z = max (mvGradNorm P z) (mvJ P z) := by
  refine le_antisymm ((mvH_le_iff (le_max_of_le_left (mvGradNorm_nonneg P z))).mpr fun α hα ↦ ?_)
    (max_le (mvGradNorm_le_mvH P z) (mvJ_le_mvH P z))
  rcases eq_or_lt_of_le (mem_mvIndexSetPos_iff.mp hα).1 with h1 | hk2
  · obtain ⟨i, hα_eq⟩ := finsupp_eq_single_one_of_sum_eq_one h1.symm
    rw [cast_finsupp_sum, ← h1, Nat.cast_one, inv_one, Real.rpow_one, hα_eq,
      hasseDeriv_single_one]
    exact le_max_of_le_left (pderiv_norm_le_mvGradNorm P z i)
  · exact le_max_of_le_right (hasseDeriv_rpow_le_mvJ P z hk2)
theorem continuous_mvH : Continuous (mvH P) := cont_mvSup 1 P
theorem continuous_mvJ : Continuous (mvJ P) := cont_mvSup 2 P
theorem continuous_mvGradNorm : Continuous (mvGradNorm P) := by
  rw [funext (mvGradNorm_eq_norm_grad P)]
  exact continuous_norm.comp (continuous_pi fun i ↦
    MvPolynomial.continuous_eval (p := MvPolynomial.pderiv i P))
theorem exists_mem_padicIntBox_mvH_eq_mvHInf : ∃ z ∈ padicIntBox p n, mvH P z = mvHInf P :=
  exists_sInf_box (continuous_mvH P)
theorem exists_mem_padicIntBox_mvJ_eq_mvJInf : ∃ z ∈ padicIntBox p n, mvJ P z = mvJInf P :=
  exists_sInf_box (continuous_mvJ P)
theorem mvJInf_le_mvHInf : mvJInf P ≤ mvHInf P := by
  obtain ⟨z, hz, h⟩ := exists_mem_padicIntBox_mvH_eq_mvHInf P
  exact h ▸ (mvJInf_le hz).trans (mvJ_le_mvH P z)
private lemma hasseDeriv_C_pos {α : Fin n →₀ ℕ} (hα : 1 ≤ α.sum (fun _ e ↦ e)) (c : ℚ_[p]) :
    MvPolynomial.hasseDeriv α (MvPolynomial.C c) = 0 :=
  MvPolynomial.hasseDeriv_C (by rintro rfl; rw [Finsupp.sum_zero_index] at hα; omega) c
theorem mvH_sub_C (c : ℚ_[p]) (z : Fin n → ℚ_[p]) : mvH (P - MvPolynomial.C c) z = mvH P z :=
  mvSup_congr le_rfl fun _ hα ↦ by rw [map_sub, hasseDeriv_C_pos hα, sub_zero]
theorem mvHInf_sub_C (c : ℚ_[p]) : mvHInf (P - MvPolynomial.C c) = mvHInf P := by
  rw [mvHInf_def, mvHInf_def, funext (mvH_sub_C P c)]
theorem mvJ_sub_C (c : ℚ_[p]) (z : Fin n → ℚ_[p]) : mvJ (P - MvPolynomial.C c) z = mvJ P z :=
  mvSup_congr (by omega) fun _ _ ↦ by rw [map_sub, hasseDeriv_C_pos (by omega), sub_zero]
theorem mvJInf_sub_C (c : ℚ_[p]) : mvJInf (P - MvPolynomial.C c) = mvJInf P := by
  rw [mvJInf_def, mvJInf_def, funext (mvJ_sub_C P c)]
end ExplicitPoly

/-- Number of solutions `x ∈ (ℤ / p^α ℤ)^n` to the polynomial congruence `Q(x) ≡ a (mod p^α)`. -/
def congruenceCount (p α : ℕ) {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) (a : ℤ) : ℕ :=
  Nat.card {x : Fin n → ZMod (p ^ α) //
    (Q.map (Int.castRingHom (ZMod (p ^ α)))).eval x = (a : ZMod (p ^ α))}
theorem congruenceCount_def (p α : ℕ) {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) (a : ℤ) :
    congruenceCount p α Q a = Nat.card {x : Fin n → ZMod (p ^ α) //
      (Q.map (Int.castRingHom (ZMod (p ^ α)))).eval x = (a : ZMod (p ^ α))} := by rfl
theorem congruenceCount_eq_card_filter (p α : ℕ) [NeZero (p ^ α)] {n : ℕ}
    (Q : MvPolynomial (Fin n) ℤ) (a : ℤ) :
    congruenceCount p α Q a = (Finset.univ.filter fun x : Fin n → ZMod (p ^ α) ↦
      (Q.map (Int.castRingHom (ZMod (p ^ α)))).eval x = (a : ZMod (p ^ α))).card := by
  classical rw [congruenceCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

section OscillatoryAndCongruences
variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
/-- Local multivariate `p`-adic oscillatory integral `I_P(H)`. -/
def mvOscInt (P : MvPolynomial (Fin n) ℚ_[p]) (H : ℝ) : ℂ :=
  ∫ z in {z ∈ padicIntBox p n | H ≤ mvH P z}, padicAddChar p (P.eval z) ∂(padicProdMeasure p n)
theorem mvOscInt_def (P : MvPolynomial (Fin n) ℚ_[p]) (H : ℝ) : mvOscInt P H =
    ∫ z in {z ∈ padicIntBox p n | H ≤ mvH P z},
      padicAddChar p (P.eval z) ∂(padicProdMeasure p n) := by rfl
/-- Full multivariate `p`-adic oscillatory integral `I_P = ∫_{ℤ_p^n} e(P(z)) dz`. -/
def mvOscIntFull (P : MvPolynomial (Fin n) ℚ_[p]) : ℂ :=
  ∫ z in padicIntBox p n, padicAddChar p (P.eval z) ∂(padicProdMeasure p n)
theorem mvOscIntFull_def (P : MvPolynomial (Fin n) ℚ_[p]) : mvOscIntFull P =
    ∫ z in padicIntBox p n, padicAddChar p (P.eval z) ∂(padicProdMeasure p n) := by rfl
theorem mvOscInt_mvHInf (P : MvPolynomial (Fin n) ℚ_[p]) :
    mvOscInt P (mvHInf P) = mvOscIntFull P := by
  rw [mvOscInt_def, mvOscIntFull_def,
    show {z ∈ padicIntBox p n | mvHInf P ≤ mvH P z} = padicIntBox p n from
      Set.ext fun _ ↦ ⟨(·.1), fun h ↦ ⟨h, mvHInf_le h⟩⟩]
theorem norm_mvOscInt_le_one (P : MvPolynomial (Fin n) ℚ_[p]) (H : ℝ) : ‖mvOscInt P H‖ ≤ 1 := by
  rw [mvOscInt_def]; refine (norm_integral_le_integral_norm _).trans ?_
  simpa [padicProdMeasure_real_padicIntBox] using measureReal_mono (μ := padicProdMeasure p n)
    (s₁ := {z ∈ padicIntBox p n | H ≤ mvH P z}) (s₂ := padicIntBox p n)
    (fun _ h ↦ h.1) (by simp [padicProdMeasure_padicIntBox])
theorem norm_mvOscIntFull_le_one (P : MvPolynomial (Fin n) ℚ_[p]) : ‖mvOscIntFull P‖ ≤ 1 :=
  mvOscInt_mvHInf P ▸ norm_mvOscInt_le_one P _
theorem mvOscInt_sub_C (P : MvPolynomial (Fin n) ℚ_[p]) (c : ℚ_[p]) (H : ℝ) :
    mvOscInt (P - MvPolynomial.C c) H = padicAddChar p (-c) * mvOscInt P H := by
  rw [mvOscInt_def, mvOscInt_def]
  simp_rw [mvH_sub_C, map_sub, MvPolynomial.eval_C, sub_eq_add_neg,
    AddChar.map_add_eq_mul, mul_comm _ (padicAddChar p (-c))]
  exact integral_const_mul _ _
theorem norm_mvOscInt_sub_C (P : MvPolynomial (Fin n) ℚ_[p]) (c : ℚ_[p]) (H : ℝ) :
    ‖mvOscInt (P - MvPolynomial.C c) H‖ = ‖mvOscInt P H‖ := by
  rw [mvOscInt_sub_C, norm_mul, norm_padicAddChar, one_mul]
theorem congruenceCount_normalized_eq_measure (α : ℕ) (Q : MvPolynomial (Fin n) ℤ) (a : ℤ) :
    ((p : ℝ) ^ (-(n * α : ℤ))) * (congruenceCount p α Q a : ℝ) =
      (padicProdMeasure p n).real {z ∈ padicIntBox p n |
        ‖(Q.map (Int.castRingHom ℚ_[p])).eval z - (a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(α : ℤ))} := by
  have := neZero_p_pow' (p := p) α; classical
  let B := fun x : Fin n → Fin (p ^ α) ↦
    padicBoxBall p (fun i ↦ ((x i : ℕ) : ℚ_[p])) ((p : ℝ) ^ (-(α : ℤ)))
  let P_ok := fun x : Fin n → Fin (p ^ α) ↦
    (Q.map (Int.castRingHom (ZMod (p ^ α)))).eval (fun i ↦ ((x i : ℕ) : ZMod (p ^ α))) =
      (a : ZMod (p ^ α))
  have hnorm : ∀ u : ℤ_[p], ‖(u : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(α : ℤ)) ↔ PadicInt.toZModPow α u = 0 :=
    fun u ↦ by rw [← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  have hev : ∀ {R : Type} [CommRing R] (φ : ℤ_[p] →+* R) (w : Fin n → ℤ_[p]),
      (Q.map (Int.castRingHom R)).eval (φ ∘ w) = φ ((Q.map (Int.castRingHom ℤ_[p])).eval w) :=
    fun φ w ↦ by
      have h1 := MvPolynomial.map_eval φ w (Q.map (Int.castRingHom ℤ_[p]))
      have hc : φ.comp (Int.castRingHom ℤ_[p]) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [MvPolynomial.map_map, hc] at h1; exact h1.symm
  have hball : ∀ (x) {z}, z ∈ B x → (‖(Q.map (Int.castRingHom ℚ_[p])).eval z - (a : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(α : ℤ)) ↔ P_ok x) := fun x {z} hzx ↦ by
    have hz : z ∈ padicIntBox p n :=
      padicIntBox_eq_iUnion_padicBoxBall (p := p) (n := n) α ▸ mem_iUnion.mpr ⟨x, hzx⟩
    let w : Fin n → ℤ_[p] := fun i ↦ Padic.lift (z i) (mem_padicIntBox_iff.mp hz i)
    have hw : (algebraMap ℤ_[p] ℚ_[p] ∘ w) = z :=
      funext fun i ↦ PadicInt.coe_lift (mem_padicIntBox_iff.mp hz i)
    have hmw : (PadicInt.toZModPow α ∘ w) = fun i ↦ ((x i : ℕ) : ZMod (p ^ α)) := by
      ext i; rw [Function.comp_apply, ← sub_eq_zero, ← map_natCast (PadicInt.toZModPow α),
        ← map_sub, ← hnorm]; simpa [w] using mem_padicBoxBall_iff.mp hzx i
    rw [← hw, hev (R := ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p]) w,
      ← map_intCast (algebraMap ℤ_[p] ℚ_[p]) a, ← map_sub,
      show (algebraMap ℤ_[p] ℚ_[p]) _ = ((_ : ℤ_[p]) : ℚ_[p]) from rfl, hnorm, map_sub,
      map_intCast, ← hev (R := ZMod (p ^ α)) (PadicInt.toZModPow α) w, hmw, sub_eq_zero]
  let S := {z ∈ padicIntBox p n |
    ‖(Q.map (Int.castRingHom ℚ_[p])).eval z - (a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(α : ℤ))}
  have hS : S = ⋃ x ∈ Finset.univ.filter P_ok, B x := Set.ext fun z ↦ by
    simp only [S, mem_ofPred, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hz, hle⟩ ↦ ?_, fun ⟨x, hx, hzx⟩ ↦
      ⟨padicIntBox_eq_iUnion_padicBoxBall (p := p) (n := n) α ▸ mem_iUnion.mpr ⟨x, hzx⟩,
        (hball x hzx).mpr hx⟩⟩
    obtain ⟨x, hzx⟩ := mem_iUnion.mp (padicIntBox_eq_iUnion_padicBoxBall (p := p) (n := n) α ▸ hz)
    exact ⟨x, (hball x hzx).mp hle, hzx⟩
  have hcard : (Finset.univ.filter P_ok).card = congruenceCount p α Q a := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, congruenceCount_def]
    let eqv := Equiv.piCongrRight fun _ : Fin n ↦ (ZMod.finEquiv (p ^ α)).toEquiv
    exact Nat.card_congr (eqv.subtypeEquiv fun x ↦ by
      rw [show eqv x = fun i ↦ ((x i : ℕ) : ZMod (p ^ α)) from
        funext fun i ↦ ZMod.finEquiv_apply (x i)])
  have hmeas : padicProdMeasure p n S =
      (Finset.univ.filter P_ok).card * ((p : ℝ≥0∞) ^ (-(α : ℤ))) ^ n := by
    rw [hS, measure_biUnion_finset
      ((pairwiseDisjoint_padicBoxBall_fin (p := p) (n := n) α).subset (Set.subset_univ _))
      fun _ _ ↦ measurableSet_padicBoxBall _ _]
    simp only [padicProdMeasure_padicBoxBall_zpow, Finset.sum_const, nsmul_eq_mul]
  rw [show (padicProdMeasure p n).real _ = (padicProdMeasure p n).real S from rfl,
    Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_p_zpow_pow, hcard,
    mul_comm]
end OscillatoryAndCongruences
end MultivariateFunctionals

section UnivarToMvBridges
variable {p : ℕ} [Fact p.Prime] (P : ℚ_[p][X])
private lemma fin1_eq (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp
private lemma sum_fin1 (k : ℕ) : (Finsupp.single (0 : Fin 1) k).sum (fun _ e ↦ e) = k :=
  Finsupp.sum_single_index rfl
private lemma eval_fin1 (k : ℕ) (z : ℚ_[p]) :
    (MvPolynomial.hasseDeriv (Finsupp.single (0 : Fin 1) k)
      (P.toMvPolynomial 0)).eval (fun _ ↦ z) = (P.hasseDeriv k).eval z := by
  rw [MvPolynomial.hasseDeriv_single_toMvPolynomial, MvPolynomial.eval_toMvPolynomial]
theorem mvH_toMvPolynomial (z : ℚ_[p]) :
    mvH (P.toMvPolynomial (0 : Fin 1)) (fun _ ↦ z) = univarH P z := by
  refine le_antisymm ((mvH_le_iff (univarH_nonneg P z)).mpr fun α hα ↦ ?_)
    ((univarH_le_iff (mvH_nonneg _ _)).mpr fun k hk ↦ ?_)
  · have h1 := (mem_mvIndexSetPos_iff.mp hα).1
    rw [fin1_eq α] at h1 ⊢; rw [sum_fin1] at h1
    rw [cast_finsupp_sum, sum_fin1, eval_fin1]; exact hasseDeriv_rpow_le_univarH P z h1
  · have h := hasseDeriv_rpow_le_mvH (P.toMvPolynomial (0 : Fin 1)) (fun _ ↦ z)
      (α := Finsupp.single 0 k) ((sum_fin1 k).symm ▸ (Finset.mem_Icc.mp hk).1)
    rwa [cast_finsupp_sum, sum_fin1, eval_fin1] at h
theorem mvJ_toMvPolynomial (z : ℚ_[p]) :
    mvJ (P.toMvPolynomial (0 : Fin 1)) (fun _ ↦ z) = univarJ P z := by
  refine le_antisymm ((mvJ_le_iff (univarJ_nonneg P z)).mpr fun α hα ↦ ?_)
    ((univarJ_le_iff (mvJ_nonneg _ _)).mpr fun k hk ↦ ?_)
  · have h2 := (mem_mvIndexSetGeTwo_iff.mp hα).1
    rw [fin1_eq α] at h2 ⊢; rw [sum_fin1] at h2
    rw [cast_finsupp_sum, sum_fin1, eval_fin1]; exact hasseDeriv_rpow_le_univarJ P z h2
  · have h := hasseDeriv_rpow_le_mvJ (P.toMvPolynomial (0 : Fin 1)) (fun _ ↦ z)
      (α := Finsupp.single 0 k) ((sum_fin1 k).symm ▸ (Finset.mem_Icc.mp hk).1)
    rwa [cast_finsupp_sum, sum_fin1, eval_fin1] at h
theorem mvGradNorm_toMvPolynomial (z : ℚ_[p]) :
    mvGradNorm (P.toMvPolynomial (0 : Fin 1)) (fun _ ↦ z) = ‖P.derivative.eval z‖ :=
  le_antisymm ((mvGradNorm_le_iff (norm_nonneg _)).mpr fun i ↦ by
      rw [Subsingleton.elim i 0, ← hasseDeriv_single_one, eval_fin1, Polynomial.hasseDeriv_one'])
    (by simpa [← hasseDeriv_single_one, eval_fin1, Polynomial.hasseDeriv_one'] using
      pderiv_norm_le_mvGradNorm (P.toMvPolynomial (0 : Fin 1)) (fun _ ↦ z) 0)
private lemma image_fin1 {α : Type*} (g : (Fin 1 → ℚ_[p]) → α) :
    g '' padicIntBox p 1 = (fun z : ℚ_[p] ↦ g (fun _ ↦ z)) '' padicIntSet p := by
  ext y; simp only [mem_image, mem_padicIntBox_iff, mem_padicIntSet_iff]
  refine ⟨fun ⟨w, hw, hy⟩ ↦ ⟨w 0, hw 0, ?_⟩, fun ⟨z, hz, hy⟩ ↦ ⟨fun _ ↦ z, fun _ ↦ hz, hy⟩⟩
  rwa [show (fun _ : Fin 1 ↦ w 0) = w from funext fun i ↦ by fin_cases i; rfl]
theorem mvHInf_toMvPolynomial : mvHInf (P.toMvPolynomial (0 : Fin 1)) = univarHInf P := by
  rw [mvHInf_def, univarHInf_def, image_fin1]; simp_rw [mvH_toMvPolynomial]
theorem mvJInf_toMvPolynomial : mvJInf (P.toMvPolynomial (0 : Fin 1)) = univarJInf P := by
  rw [mvJInf_def, univarJInf_def, image_fin1]; simp_rw [mvJ_toMvPolynomial]
theorem mvOscInt_toMvPolynomial [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (H : ℝ) :
    mvOscInt (P.toMvPolynomial (0 : Fin 1)) H = univarOscInt P H := by
  let e := (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℚ_[p])).symm
  have hmp : MeasurePreserving e (TauCeti.localAddHaar ℚ_[p]) (padicProdMeasure p 1) := by
    simpa [padicProdMeasure_def, e] using
      (measurePreserving_piUnique (fun _ : Fin 1 ↦ TauCeti.localAddHaar ℚ_[p])).symm
  have hmv : MeasurableSet {w ∈ padicIntBox p 1 | H ≤ mvH (P.toMvPolynomial 0) w} :=
    (measurableSet_padicIntBox 1).inter (isClosed_Ici.preimage (continuous_mvH _)).measurableSet
  have hu : MeasurableSet {z ∈ padicIntSet p | H ≤ univarH P z} :=
    measurableSet_padicIntSet.inter (isClosed_Ici.preimage (continuous_univarH P)).measurableSet
  rw [mvOscInt_def, univarOscInt_def, ← integral_indicator hmv,
    ← hmp.integral_comp e.measurableEmbedding, ← integral_indicator hu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
  have he : e z = fun _ : Fin 1 ↦ z := rfl
  have hm : e z ∈ {w ∈ padicIntBox p 1 | H ≤ mvH (P.toMvPolynomial 0) w} ↔
      z ∈ {u ∈ padicIntSet p | H ≤ univarH P u} := by
    simp [he, mvH_toMvPolynomial, mem_padicIntSet_iff]
  by_cases hz : z ∈ {u ∈ padicIntSet p | H ≤ univarH P u}
  · rw [indicator_of_mem (hm.mpr hz), indicator_of_mem hz, he, MvPolynomial.eval_toMvPolynomial]
  · rw [indicator_of_notMem (mt hm.mp hz), indicator_of_notMem hz]
theorem mvOscIntFull_toMvPolynomial [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    mvOscIntFull (P.toMvPolynomial (0 : Fin 1)) = univarOscIntFull P := by
  rw [← mvOscInt_mvHInf, mvHInf_toMvPolynomial, mvOscInt_toMvPolynomial, univarOscInt_univarHInf]
end UnivarToMvBridges
end Papers.arxiv_2012_08211
end
