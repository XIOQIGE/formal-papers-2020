module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Ball, Elette Boyle, Akshay Degwekar,
   Apoorvaa Deshpande, Alon Rosen, Vinod Vaikuntanathan, and Prashant Nalini Vasudevan,
   "Cryptography from information loss", lipics-itcs-2020-81, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2020.81. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2020_81.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Distributional One-Way Functions: Finite Core and Single-Trial Analysis

This file proves the finite Cauchy–Schwarz bound relating distinguishing advantage to squared total
variation distance and distributional inversion error, generic first-hit lemmas on independent
product spaces, and the single-trial collision and hitting bounds for the Impagliazzo–Luby
distributional inverter.

## Main results

* `distinguish_adv_ge_tvDist_sq_sub_two_distInv`: finite Cauchy–Schwarz lower bound relating
  distinguishing advantage to squared total variation distance and distributional inversion error.
* `il_single_trial_bounds`: collision, unique-hit upper, and total-hit lower bounds for a single
  Impagliazzo–Luby hashing trial.
-/

open Filter Topology
open scoped ENNReal NNReal BigOperators
open Cslib Cslib.Probability Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Total variation distance helpers on finite supports -/

/-- Real probabilities of a PMF sum to `1` over any finite superset of its support. -/
theorem sum_pmf_toReal_eq_one {α : Type*} {μ : PMF α} {S : Finset α}
    (hμ : ∀ a, μ a ≠ 0 → a ∈ S) : ∑ a ∈ S, (μ a).toReal = 1 := by
  have h1 : ∑ a ∈ S, μ a = 1 := by
    rw [← μ.tsum_coe, tsum_eq_sum (s := S)]
    intro a ha
    by_contra h
    exact ha (hμ a h)
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), ENNReal.toReal_one] at h2
  exact h2

/-- Total variation distance equals the sum of positive probability excesses over a finite
superset of the first distribution's support. -/
theorem tvDist_eq_sum_pos_diff {α : Type*} {μ ν : PMF α} {S : Finset α}
    (hμ : ∀ a, μ a ≠ 0 → a ∈ S) :
    tvDist μ ν = ∑ a ∈ S, max ((μ a).toReal - (ν a).toReal) 0 := by
  rw [tvDist_eq_tsum]
  rw [tsum_eq_sum (s := S)]
  · rw [ENNReal.toReal_sum (fun a _ => ENNReal.sub_ne_top (μ.apply_ne_top a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hle : ν a ≤ μ a
    · rw [ENNReal.toReal_sub_of_le hle (μ.apply_ne_top a), max_eq_left]
      exact sub_nonneg.mpr (ENNReal.toReal_mono (μ.apply_ne_top a) hle)
    · push Not at hle
      rw [tsub_eq_zero_of_le hle.le, ENNReal.toReal_zero, max_eq_right]
      exact sub_nonpos.mpr (ENNReal.toReal_mono (ν.apply_ne_top a) hle.le)
  · intro a ha
    have h0 : μ a = 0 := by_contra fun h => ha (hμ a h)
    simp [h0]

/-- Total variation distance on a finite superset `S` of both supports equals half the L1 sum. -/
theorem tvDist_eq_half_sum_abs {α : Type*} {μ ν : PMF α} {S : Finset α}
    (hμ : ∀ a, μ a ≠ 0 → a ∈ S) (hν : ∀ a, ν a ≠ 0 → a ∈ S) :
    tvDist μ ν = (1 / 2 : ℝ) * ∑ a ∈ S, |(μ a).toReal - (ν a).toReal| := by
  rw [tvDist_eq_sum_pos_diff hμ]
  have hzero : ∑ a ∈ S, ((μ a).toReal - (ν a).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_pmf_toReal_eq_one hμ, sum_pmf_toReal_eq_one hν, sub_self]
  have hpt : ∀ a, max ((μ a).toReal - (ν a).toReal) 0 =
      (1 / 2 : ℝ) * (|(μ a).toReal - (ν a).toReal| + ((μ a).toReal - (ν a).toReal)) := by
    intro a
    by_cases h : 0 ≤ (μ a).toReal - (ν a).toReal
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · push Not at h
      rw [max_eq_right h.le, abs_of_neg h]; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, hzero, add_zero]

/-- Total variation distance of two paired conditionals with shared marginal equals the expected
conditional total variation distance. -/
theorem tvDist_bind_pair_eq_sum {α β : Type*} {p : PMF α} {q₁ q₂ : α → PMF β}
    {S : Finset α} {T : α → Finset β}
    (hp : ∀ a, p a ≠ 0 → a ∈ S)
    (hq₁ : ∀ a ∈ S, ∀ b, q₁ a b ≠ 0 → b ∈ T a)
    (hq₂ : ∀ a ∈ S, ∀ b, q₂ a b ≠ 0 → b ∈ T a) :
    tvDist (p.bind fun a => (q₁ a).map (a, ·)) (p.bind fun a => (q₂ a).map (a, ·)) =
      ∑ a ∈ S, (p a).toReal * tvDist (q₁ a) (q₂ a) := by
  classical
  let ST : Finset (α × β) := S.biUnion fun a => (T a).image (a, ·)
  have hval : ∀ (q : α → PMF β) (a : α) (b : β),
      (p.bind fun a' => (q a').map (a', ·)) (a, b) = p a * q a b := by
    intro q a b
    rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single b]
      · simp
      · intro b' hb'; simp [hb'.symm]
    · intro a' ha'
      have h0 : ((q a').map (a', ·)) (a, b) = 0 := by
        rw [PMF.map_apply]
        simp [ha'.symm]
      simp [h0]
  have hsupp : ∀ (q : α → PMF β), (∀ a ∈ S, ∀ b, q a b ≠ 0 → b ∈ T a) →
      ∀ ab, (p.bind fun a => (q a).map (a, ·)) ab ≠ 0 → ab ∈ ST := by
    rintro q hq ⟨a, b⟩ hab
    rw [hval] at hab
    have ha : a ∈ S := hp a (left_ne_zero_of_mul hab)
    have hb : b ∈ T a := hq a ha b (right_ne_zero_of_mul hab)
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  rw [tvDist_eq_half_sum_abs (hsupp q₁ hq₁) (hsupp q₂ hq₂)]
  rw [Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
      tvDist_eq_half_sum_abs (hq₁ a ha) (hq₂ a ha)]
    have hpt : ∀ b ∈ T a,
        |((p.bind fun a' => (q₁ a').map (a', ·)) (a, b)).toReal -
          ((p.bind fun a' => (q₂ a').map (a', ·)) (a, b)).toReal| =
        (p a).toReal * |(q₁ a b).toReal - (q₂ a b).toReal| := by
      intro b _
      rw [hval, hval, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    ring
  · intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm

/-! ### Finite Cauchy–Schwarz bound: statistically far samplers yield distributional OWFs -/

/-- Finite Cauchy–Schwarz reduction from distinguishing two sampled distributions `D₀, D₁`
(on `rLen`-bit seeds) to distributionally inverting the selector function
`f (b :: r) = if b then s₁ r else s₀ r`. -/
theorem distinguish_adv_ge_tvDist_sq_sub_two_distInv (rLen : ℕ) (s₀ s₁ : List Bool → List Bool)
    (A : List Bool → PMF (List Bool)) :
    let D₀ : PMF (List Bool) := (BitString.uniformList rLen).map s₀
    let D₁ : PMF (List Bool) := (BitString.uniformList rLen).map s₁
    let f : List Bool → List Bool := fun x =>
      match x with
      | b :: r => if b then s₁ r else s₀ r
      | [] => []
    let fJoint : PMF (List Bool × List Bool) :=
      (BitString.uniformList (1 + rLen)).map fun x => (f x, x)
    let AJoint : PMF (List Bool × List Bool) :=
      (BitString.uniformList (1 + rLen)).bind fun x => (A (f x)).map fun x' => (f x, x')
    let T : List Bool → PMF Bool := fun y => (A y).map fun x' => x'.headD false
    tvDist D₀ D₁ ^ 2 - 2 * tvDist fJoint AJoint ≤
      ((D₁.bind T) true).toReal - ((D₀.bind T) true).toReal := by
  classical
  intro D₀ D₁ f fJoint AJoint T
  -- Finite support `S_y` of `D₀` and `D₁`, plus `S_x` of `uniformList (1 + rLen)`.
  let U : Finset (List Bool) := (Finset.univ : Finset (BitString rLen)).image List.ofFn
  let Sy : Finset (List Bool) := U.image s₀ ∪ U.image s₁
  have hU_mem : ∀ r, BitString.uniformList rLen r ≠ 0 → r ∈ U := by
    intro r hr
    have hlen : r.length = rLen := BitString.length_of_mem_support_uniformList hr
    exact Finset.mem_image.mpr ⟨BitString.ofList rLen r, Finset.mem_univ _,
      BitString.ofFn_ofList hlen⟩
  have hD₀_supp : ∀ y, D₀ y ≠ 0 → y ∈ Sy := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem s₀ (hU_mem r hr))
  have hD₁_supp : ∀ y, D₁ y ≠ 0 → y ∈ Sy := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem s₁ (hU_mem r hr))
  -- Project both joint distributions by `(y, x) ↦ (y, x.headD false)` and use DPI of `tvDist`.
  let proj : List Bool × List Bool → List Bool × Bool := fun p => (p.1, p.2.headD false)
  -- First compute `fJoint.map proj` and `AJoint.map proj` explicitly at `(y, b)`.
  have hsplit : BitString.uniformList (1 + rLen) =
      (PMF.uniformOfFintype Bool).bind fun b => (BitString.uniformList rLen).map (List.cons b) := by
    rw [Nat.add_comm]; exact BitString.uniformList_succ rLen
  have hfJoint_proj : ∀ y b, ((fJoint.map proj) (y, b)).toReal =
      if b then (1 / 2 : ℝ) * (D₁ y).toReal else (1 / 2 : ℝ) * (D₀ y).toReal := by
    intro y b
    have hmap : fJoint.map proj =
        (PMF.uniformOfFintype Bool).bind fun b' =>
          (if b' then D₁ else D₀).map (·, b') := by
      simp only [fJoint, hsplit, PMF.map_comp, Function.comp_def, proj, f]
      rw [PMF.map_bind]
      congr 1; funext b'
      cases b' <;> simp [D₀, D₁, PMF.map_comp, Function.comp_def]
    rw [hmap, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    cases b
    · have h0 : ((D₁.map (·, true)) (y, false)) = 0 := by rw [PMF.map_apply]; simp
      have h1 : ((D₀.map (·, false)) (y, false)) = D₀ y := by
        rw [PMF.map_apply, tsum_eq_single y]
        · simp
        · intro z hz; simp [hz.symm]
      simp [h0, h1, PMF.uniformOfFintype_apply, ENNReal.toReal_mul]
    · have h0 : ((D₀.map (·, false)) (y, true)) = 0 := by rw [PMF.map_apply]; simp
      have h1 : ((D₁.map (·, true)) (y, true)) = D₁ y := by
        rw [PMF.map_apply, tsum_eq_single y]
        · simp
        · intro z hz; simp [hz.symm]
      simp [h0, h1, PMF.uniformOfFintype_apply, ENNReal.toReal_mul]
  have hAJoint_proj : ∀ y b, ((AJoint.map proj) (y, b)).toReal =
      (1 / 2 : ℝ) * ((D₀ y).toReal + (D₁ y).toReal) * (T y b).toReal := by
    intro y b
    have hmap : AJoint.map proj =
        ((BitString.uniformList (1 + rLen)).map f).bind fun y' => (T y').map (y', ·) := by
      simp only [AJoint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, proj, T]
    have hmarg : ((BitString.uniformList (1 + rLen)).map f) y =
        (1 / 2 : ENNReal) * D₀ y + (1 / 2 : ENNReal) * D₁ y := by
      rw [hsplit, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp [f, D₀, D₁, PMF.map_comp, Function.comp_def, PMF.uniformOfFintype_apply, add_comm]
    rw [hmap, PMF.bind_apply, tsum_eq_single y]
    · have h2 : ((T y).map (y, ·)) (y, b) = T y b := by
        rw [PMF.map_apply, tsum_eq_single b]
        · simp
        · intro b' hb'; simp [hb'.symm]
      rw [h2, hmarg, ENNReal.toReal_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top (by simp) (D₀.apply_ne_top y))
        (ENNReal.mul_ne_top (by simp) (D₁.apply_ne_top y)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      ring
    · intro y' hy'
      have h0 : ((T y').map (y', ·)) (y, b) = 0 := by rw [PMF.map_apply]; simp [hy'.symm]
      simp [h0]
  -- Apply data processing `tvDist (fJoint.map proj) (AJoint.map proj) ≤ tvDist fJoint AJoint`.
  have hdpi_proj : ∑ y ∈ Sy,
      |(1 / 2 : ℝ) * (D₁ y).toReal -
        (1 / 2 : ℝ) * ((D₀ y).toReal + (D₁ y).toReal) * (T y true).toReal| ≤
      tvDist fJoint AJoint := by
    let SyB : Finset (List Bool × Bool) := Sy ×ˢ Finset.univ
    have hf_supp : ∀ yb, (fJoint.map proj) yb ≠ 0 → yb ∈ SyB := by
      rintro ⟨y, b⟩ hyb
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      have hne : ((fJoint.map proj) (y, b)).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hyb, (fJoint.map proj).apply_ne_top _⟩
      rw [hfJoint_proj] at hne
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hne
      · exact hD₀_supp y (fun h0 => hne (by simp [h0]))
      · exact hD₁_supp y (fun h1 => hne (by simp [h1]))
    have hA_supp : ∀ yb, (AJoint.map proj) yb ≠ 0 → yb ∈ SyB := by
      rintro ⟨y, b⟩ hyb
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      have hne : ((AJoint.map proj) (y, b)).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hyb, (AJoint.map proj).apply_ne_top _⟩
      rw [hAJoint_proj] at hne
      by_contra hnot
      have h0 : D₀ y = 0 := by_contra fun h => hnot (hD₀_supp y h)
      have h1 : D₁ y = 0 := by_contra fun h => hnot (hD₁_supp y h)
      exact hne (by simp [h0, h1])
    have htv_eq : tvDist (fJoint.map proj) (AJoint.map proj) =
        ∑ y ∈ Sy, |(1 / 2 : ℝ) * (D₁ y).toReal -
          (1 / 2 : ℝ) * ((D₀ y).toReal + (D₁ y).toReal) * (T y true).toReal| := by
      rw [tvDist_eq_half_sum_abs hf_supp hA_supp, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool, hfJoint_proj y true, hAJoint_proj y true,
        hfJoint_proj y false, hAJoint_proj y false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hT_sum : (T y true).toReal + (T y false).toReal = 1 := by
        have h1 := congrArg ENNReal.toReal (PMF.tsum_coe (T y))
        rw [tsum_fintype, Fintype.sum_bool,
          ENNReal.toReal_add ((T y).apply_ne_top _) ((T y).apply_ne_top _),
          ENNReal.toReal_one] at h1
        exact h1
      have hfalse_eq :
          |(1 / 2 : ℝ) * (D₀ y).toReal -
            (1 / 2 : ℝ) * ((D₀ y).toReal + (D₁ y).toReal) * (T y false).toReal| =
          |(1 / 2 : ℝ) * (D₁ y).toReal -
            (1 / 2 : ℝ) * ((D₀ y).toReal + (D₁ y).toReal) * (T y true).toReal| := by
        have hneg : (1 / 2 : ℝ) * (D₀ y).toReal -
            (1 / 2 : ℝ) * ((D₀ y).toReal + (D₁ y).toReal) * (T y false).toReal =
          -((1 / 2 : ℝ) * (D₁ y).toReal -
            (1 / 2 : ℝ) * ((D₀ y).toReal + (D₁ y).toReal) * (T y true).toReal) := by
          have : (T y false).toReal = 1 - (T y true).toReal := by linarith
          rw [this]; ring
        rw [hneg, abs_neg]
      rw [hfalse_eq]; ring
    rw [← htv_eq]
    exact tvDist_map_le fJoint AJoint proj
  -- Compute `(D₁.bind T true).toReal - (D₀.bind T true).toReal` on `Sy`.
  have hbind_sum : ∀ (D : PMF (List Bool)), (∀ y, D y ≠ 0 → y ∈ Sy) →
      ((D.bind T) true).toReal = ∑ y ∈ Sy, (D y).toReal * (T y true).toReal := by
    intro D hD
    rw [PMF.bind_apply, tsum_eq_sum (s := Sy)]
    · rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top
        ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
        ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne]
      refine Finset.sum_congr rfl fun y _ => ENNReal.toReal_mul
    · intro y hy
      have h0 : D y = 0 := by_contra fun h => hy (hD y h)
      simp [h0]
  rw [hbind_sum D₁ hD₁_supp, hbind_sum D₀ hD₀_supp, ← Finset.sum_sub_distrib]
  -- Now apply the pointwise identity + Cauchy–Schwarz on `Sy`!
  let p₀ (y : List Bool) : ℝ := (D₀ y).toReal
  let p₁ (y : List Bool) : ℝ := (D₁ y).toReal
  let a (y : List Bool) : ℝ := (T y true).toReal
  let q (y : List Bool) : ℝ := if p₀ y + p₁ y = 0 then 0 else p₁ y / (p₀ y + p₁ y)
  have hstep1 : ∀ y ∈ Sy,
      (p₁ y - p₀ y) * a y ≥ (p₁ y - p₀ y) * q y -
        2 * |(1 / 2 : ℝ) * p₁ y - (1 / 2 : ℝ) * (p₀ y + p₁ y) * a y| := by
    intro y _
    have hp0 : 0 ≤ p₀ y := ENNReal.toReal_nonneg
    have hp1 : 0 ≤ p₁ y := ENNReal.toReal_nonneg
    by_cases hsum : p₀ y + p₁ y = 0
    · have h0 : p₀ y = 0 := by linarith
      have h1 : p₁ y = 0 := by linarith
      simp [h0, h1]
    · have hpos : 0 < p₀ y + p₁ y := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
      have hq : q y = p₁ y / (p₀ y + p₁ y) := ite_eq_right hsum
      have hdiff : (p₁ y - p₀ y) * (a y - q y) ≥
          -2 * |(1 / 2 : ℝ) * p₁ y - (1 / 2 : ℝ) * (p₀ y + p₁ y) * a y| := by
        have hfac : |(1 / 2 : ℝ) * p₁ y - (1 / 2 : ℝ) * (p₀ y + p₁ y) * a y| =
            (1 / 2 : ℝ) * (p₀ y + p₁ y) * |a y - q y| := by
          rw [hq]
          have heq : (1 / 2 : ℝ) * p₁ y - (1 / 2 : ℝ) * (p₀ y + p₁ y) * a y =
              -((1 / 2 : ℝ) * (p₀ y + p₁ y) * (a y - p₁ y / (p₀ y + p₁ y))) := by
            field_simp [hpos.ne']; ring
          rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
        rw [hfac]
        have habs_le : |p₁ y - p₀ y| ≤ p₀ y + p₁ y := by
          rw [abs_le]; constructor <;> linarith
        have h1 : |(p₁ y - p₀ y) * (a y - q y)| ≤ (p₀ y + p₁ y) * |a y - q y| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
        have h2 := neg_abs_le ((p₁ y - p₀ y) * (a y - q y))
        linarith
      linarith
  have hsum_step1 :
      ∑ y ∈ Sy, (p₁ y - p₀ y) * q y - 2 * tvDist fJoint AJoint ≤
        ∑ y ∈ Sy, (p₁ y * a y - p₀ y * a y) := by
    have h1 := Finset.sum_le_sum hstep1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have heq : ∀ y ∈ Sy, (p₁ y - p₀ y) * a y = p₁ y * a y - p₀ y * a y := fun _ _ => by ring
    rw [Finset.sum_congr rfl heq] at h1
    linarith
  -- Now show `tvDist D₀ D₁ ^ 2 ≤ ∑ y ∈ Sy, (p₁ y - p₀ y) * q y` by Cauchy–Schwarz!
  have hfirst_eq : ∑ y ∈ Sy, (p₁ y - p₀ y) * q y =
      (1 / 2 : ℝ) * ∑ y ∈ Sy,
        if p₀ y + p₁ y = 0 then 0 else (p₁ y - p₀ y) ^ 2 / (p₀ y + p₁ y) := by
    have hzero : ∑ y ∈ Sy, (p₁ y - p₀ y) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_pmf_toReal_eq_one hD₁_supp,
        sum_pmf_toReal_eq_one hD₀_supp]
      ring
    have hpt : ∀ y ∈ Sy, (p₁ y - p₀ y) * q y - (p₁ y - p₀ y) * (1 / 2 : ℝ) =
        (1 / 2 : ℝ) * (if p₀ y + p₁ y = 0 then 0 else (p₁ y - p₀ y) ^ 2 / (p₀ y + p₁ y)) := by
      intro y _
      have hp0 : 0 ≤ p₀ y := ENNReal.toReal_nonneg
      have hp1 : 0 ≤ p₁ y := ENNReal.toReal_nonneg
      by_cases hsum : p₀ y + p₁ y = 0
      · have h0 : p₀ y = 0 := by linarith
        have h1 : p₁ y = 0 := by linarith
        simp [q, h0, h1]
      · simp only [q, hsum, ↓reduceIte]
        field_simp [hsum]; ring
    calc ∑ y ∈ Sy, (p₁ y - p₀ y) * q y
        = ∑ y ∈ Sy, ((p₁ y - p₀ y) * q y - (p₁ y - p₀ y) * (1 / 2 : ℝ)) := by
          rw [Finset.sum_sub_distrib, hzero, sub_zero]
      _ = ∑ y ∈ Sy, (1 / 2 : ℝ) *
            (if p₀ y + p₁ y = 0 then 0 else (p₁ y - p₀ y) ^ 2 / (p₀ y + p₁ y)) :=
          Finset.sum_congr rfl hpt
      _ = _ := by rw [← Finset.mul_sum]
  have hcs : tvDist D₀ D₁ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ y ∈ Sy,
        if p₀ y + p₁ y = 0 then 0 else (p₁ y - p₀ y) ^ 2 / (p₀ y + p₁ y) := by
    let u (y : List Bool) : ℝ := Real.sqrt (p₀ y + p₁ y)
    let v (y : List Bool) : ℝ :=
      if p₀ y + p₁ y = 0 then 0 else |p₁ y - p₀ y| / Real.sqrt (p₀ y + p₁ y)
    have hmul : ∀ y ∈ Sy, u y * v y = |p₀ y - p₁ y| := by
      intro y _
      have hp0 : 0 ≤ p₀ y := ENNReal.toReal_nonneg
      have hp1 : 0 ≤ p₁ y := ENNReal.toReal_nonneg
      by_cases hsum : p₀ y + p₁ y = 0
      · have h0 : p₀ y = 0 := by linarith
        have h1 : p₁ y = 0 := by linarith
        simp [u, v, h0, h1]
      · have hpos : 0 < p₀ y + p₁ y := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
        simp only [u, v, hsum, ↓reduceIte]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne', abs_sub_comm]
    have husq : ∑ y ∈ Sy, u y ^ 2 = 2 := by
      have hpt : ∀ y ∈ Sy, u y ^ 2 = p₀ y + p₁ y := fun y _ =>
        Real.sq_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
        sum_pmf_toReal_eq_one hD₀_supp, sum_pmf_toReal_eq_one hD₁_supp]
      norm_num
    have hvsq : ∀ y ∈ Sy, v y ^ 2 =
        if p₀ y + p₁ y = 0 then 0 else (p₁ y - p₀ y) ^ 2 / (p₀ y + p₁ y) := by
      intro y _
      by_cases hsum : p₀ y + p₁ y = 0
      · simp [v, hsum]
      · simp only [v, hsum, ↓reduceIte, div_pow, sq_abs]
        rw [Real.sq_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq Sy u v
    rw [Finset.sum_congr rfl hmul, husq, Finset.sum_congr rfl hvsq] at hcs_raw
    have htv : ∑ y ∈ Sy, |p₀ y - p₁ y| = 2 * tvDist D₀ D₁ := by
      rw [tvDist_eq_half_sum_abs hD₀_supp hD₁_supp]; ring
    rw [htv] at hcs_raw
    nlinarith
  linarith

/-! ### High-order binary encoding and poly-time primitives for Impagliazzo–Luby -/

/-- High-order `width`-bit binary representation of `value` (MSB first). -/
def highBits (width value : ℕ) : List Bool :=
  (List.range width).map fun j => value.testBit (width - 1 - j)

/-- `highBits width value` has length `width`. -/
theorem length_highBits (width value : ℕ) : (highBits width value).length = width := by
  simp [highBits]

private theorem highBits_eq_reverse_lowBits (width value : ℕ) :
    highBits width value = (BitString.lowBits width value).reverse := by
  apply List.ext_getElem (by simp [highBits])
  intro j hj _
  simp only [highBits, BitString.lowBits, List.getElem_map, List.getElem_range,
    List.getElem_reverse, List.length_map, List.length_range]

/-- Binary value of `highBits width value` recovers `value` whenever `value < 2 ^ width`. -/
theorem binaryValue_highBits {width value : ℕ} (hv : value < 2 ^ width) :
    BitString.binaryValue (highBits width value) = value := by
  rw [highBits_eq_reverse_lowBits, ← ofBits_reverse, List.reverse_reverse, ofBits_lowBits hv]

/-- `highBits` is computable in polynomial time from unary `width` and `value`. -/
theorem computable_highBits {α : Type} {input : α ↪ List Bool}
    {width value : α → ℕ} (hwidth : ComputableInPolyTime width input encUnary)
    (hvalue : ComputableInPolyTime value input encUnary) :
    ComputableInPolyTime (fun a => highBits (width a) (value a)) input encBits := by
  unfold highBits
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp hwidth)
  have hval_nat : ComputableInPolyTime (fun p : α × ℕ => value p.1)
      (encPair input encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hvalue.comp (.fst _ _))
  have hidx : ComputableInPolyTime (fun p : α × ℕ => width p.1 - 1 - p.2)
      (encPair input encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' (hwidth.comp (.fst _ _)) (.const 1))
      (.snd _ _)
  exact by fun_prop

/-- Binary bit-length `Nat.size` is computable in polynomial time on unary naturals. -/
theorem computable_size_unary {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => (f a).size) input encUnary := by
  have hbin : ComputableInPolyTime (fun a => encNat (f a)) input encBits :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.unary_to_binary.comp hf) (fun _ => rfl)
  have hlen : ComputableInPolyTime (fun a => (encNat (f a)).length) input encUnary :=
    (ComputableInPolyTime.length encBool).comp hbin
  have heq : (fun a => (f a).size) = (fun a => (encNat (f a)).length) := by
    funext a; simp [encNat_apply, Nat.size_eq_bits_len]
  rwa [heq]

/-- Upper bound `2 ^ k.size ≤ 2 * (k + 1)`. -/
theorem two_pow_size_le (k : ℕ) : 2 ^ k.size ≤ 2 * (k + 1) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hlog : k.size = Nat.log2 k + 1 := by
      have h1 := Nat.log2_eq_size_sub_one k
      have h2 : 0 < k.size := Nat.size_pos.mpr hpos
      omega
    rw [hlog]
    exact Nat.two_pow_log2_succ_le k

/-! ### Generic first-hit scanning on `N` independent trials -/

/-- First-hit scanner returning the output of the first trial in `Fin N` where `valid` holds, or
`default` if no trial succeeds. -/
@[expose] def firstHitFin {Seed α : Type*} {N : ℕ} (valid : Fin N → Seed → Bool)
    (out : Fin N → Seed → α) (default : α) (seeds : Fin N → Seed) : α :=
  (((List.finRange N).filter fun k => valid k (seeds k)).map fun k => out k (seeds k)).headD default

/-- Characterization of `firstHitFin` via filtering `List.finRange N`. -/
theorem firstHitFin_eq_headD {Seed α : Type*} {N : ℕ} (valid : Fin N → Seed → Bool)
    (out : Fin N → Seed → α) (default : α) (seeds : Fin N → Seed) :
    firstHitFin valid out default seeds =
      (((List.finRange N).filter fun k => valid k (seeds k)).map
        fun k => out k (seeds k)).headD default := rfl

/-- If `k` is the first valid coordinate, `firstHitFin` returns `out k (seeds k)`. -/
theorem firstHitFin_eq_of_first {Seed α : Type*} {N : ℕ} {valid : Fin N → Seed → Bool}
    {out : Fin N → Seed → α} {default : α} {seeds : Fin N → Seed} {k : Fin N}
    (hbefore : ∀ j : Fin N, j < k → valid j (seeds j) = false)
    (hvalid : valid k (seeds k) = true) :
    firstHitFin valid out default seeds = out k (seeds k) := by
  unfold firstHitFin
  set filt := (List.finRange N).filter fun i => valid i (seeds i)
  have hk_mem : k ∈ filt := List.mem_filter.mpr ⟨List.mem_finRange k, hvalid⟩
  cases hf : filt with
  | nil => simp [hf] at hk_mem
  | cons k₀ rest =>
    simp only [List.map_cons, List.headD_cons]
    have hk₀_mem : k₀ ∈ filt := hf ▸ List.mem_cons_self
    have hk₀_val : valid k₀ (seeds k₀) = true := (List.mem_filter.mp hk₀_mem).2
    have hnot_lt : ¬ k₀ < k := fun hlt => Bool.false_ne_true ((hbefore k₀ hlt).symm.trans hk₀_val)
    have hnodup_sort : filt.Pairwise (· < ·) :=
      (List.pairwise_lt_finRange N).filter _
    rw [hf, List.pairwise_cons] at hnodup_sort
    have hle : k₀ ≤ k := by
      rcases List.mem_cons.mp (hf ▸ hk_mem) with rfl | hrest
      · exact le_rfl
      · exact (hnodup_sort.1 k hrest).le
    have heq : k₀ = k := le_antisymm hle (not_lt.mp hnot_lt)
    rw [heq]

/-- If any trial in the prefix `0..K-1` is valid, there is a unique first valid trial in `Fin K`
and `firstHitFin` outputs its result. -/
theorem firstHitFin_exists_first_of_any {Seed α : Type*} {N : ℕ}
    {valid : Fin N → Seed → Bool} {out : Fin N → Seed → α} {default : α}
    {seeds : Fin N → Seed} {K : ℕ} (hKN : K ≤ N)
    (hany : ∃ k : Fin K, valid (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = true) :
    ∃ k : Fin K,
      (∀ j : Fin K, j < k → valid (Fin.castLE hKN j) (seeds (Fin.castLE hKN j)) = false) ∧
      valid (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = true ∧
      firstHitFin valid out default seeds = out (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) := by
  classical
  let S : Finset (Fin K) := Finset.univ.filter fun k =>
    valid (Fin.castLE hKN k) (seeds (Fin.castLE hKN k)) = true
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hany
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k₀ := S.min' hS
  have hk₀_mem : k₀ ∈ S := S.min'_mem hS
  have hk₀_val : valid (Fin.castLE hKN k₀) (seeds (Fin.castLE hKN k₀)) = true :=
    (Finset.mem_filter.mp hk₀_mem).2
  have hbefore_K : ∀ j : Fin K, j < k₀ →
      valid (Fin.castLE hKN j) (seeds (Fin.castLE hKN j)) = false := by
    intro j hj
    by_contra h
    have ht : valid (Fin.castLE hKN j) (seeds (Fin.castLE hKN j)) = true :=
      Bool.eq_true_of_not_eq_false h
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    exact not_lt_of_ge (S.min'_le j hj_mem) hj
  have hbefore_N : ∀ j : Fin N, j < Fin.castLE hKN k₀ → valid j (seeds j) = false := by
    intro j hj
    have hj_lt : j.val < K := lt_trans hj k₀.isLt
    exact hbefore_K ⟨j.val, hj_lt⟩ hj
  exact ⟨k₀, hbefore_K, hk₀_val, firstHitFin_eq_of_first hbefore_N hk₀_val⟩

/-- Probability of an independent coordinate-product event under
`PMF.uniformOfFintype (Fin N → Seed)`. -/
theorem prob_uniformPi_all_eq_prod {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {N : ℕ} (P : Fin N → Seed → Prop) [∀ k, DecidablePred (P k)] :
    ((PMF.uniformOfFintype (Fin N → Seed)).map
      (fun seeds => decide (∀ k : Fin N, P k (seeds k))) true).toReal =
    ∏ k : Fin N, ((PMF.uniformOfFintype Seed).map (fun s => decide (P k s)) true).toReal := by
  have hcard : ∀ (k : Fin N),
      ((PMF.uniformOfFintype Seed).map (fun s => decide (P k s)) true).toReal =
        ((Finset.univ.filter (P k)).card : ℝ) / (Fintype.card Seed : ℝ) := by
    intro k
    have hsum : ((PMF.uniformOfFintype Seed).map (fun s => decide (P k s)) true) =
        ((Finset.univ.filter (P k)).card : ENNReal) * (Fintype.card Seed : ENNReal)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), decide_eq_true_eq]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
  have hlhs :
      ((PMF.uniformOfFintype (Fin N → Seed)).map
        (fun seeds => decide (∀ k : Fin N, P k (seeds k))) true).toReal =
      ((Finset.univ.filter (fun seeds : Fin N → Seed => ∀ k, P k (seeds k))).card : ℝ) /
        ((Fintype.card Seed : ℝ) ^ N) := by
    have hsum : ((PMF.uniformOfFintype (Fin N → Seed)).map
          (fun seeds => decide (∀ k : Fin N, P k (seeds k))) true) =
        ((Finset.univ.filter (fun seeds : Fin N → Seed => ∀ k, P k (seeds k))).card : ENNReal) *
          ((Fintype.card Seed : ENNReal) ^ N)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), decide_eq_true_eq,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [hlhs]
  simp_rw [hcard, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hpi : Finset.univ.filter (fun seeds : Fin N → Seed => ∀ k, P k (seeds k)) =
      Fintype.piFinset fun k => Finset.univ.filter (P k) := by
    ext seeds; simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, Nat.cast_prod]

/-- Probability that coordinate `k` is the first hit and satisfies `good k`. -/
theorem prob_firstHit_at {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {N K : ℕ} (hKN : K ≤ N) (valid : Fin N → Seed → Bool) (good : Fin K → Seed → Bool)
    (k : Fin K) :
    ((PMF.uniformOfFintype (Fin N → Seed)).map
      (fun seeds => decide ((∀ j : Fin K, j < k →
          valid (Fin.castLE hKN j) (seeds (Fin.castLE hKN j)) = false) ∧
        good k (seeds (Fin.castLE hKN k)) = true)) true).toReal =
    (∏ j ∈ Finset.univ.filter (· < k),
      ((PMF.uniformOfFintype Seed).map (fun s => !valid (Fin.castLE hKN j) s) true).toReal) *
    ((PMF.uniformOfFintype Seed).map (fun s => good k s) true).toReal := by
  classical
  let P (i : Fin N) (s : Seed) : Prop :=
    if h : i.val < k.val then valid i s = false
    else if i.val = k.val then good k s = true
    else True
  have heq : (fun seeds : Fin N → Seed => decide ((∀ j : Fin K, j < k →
        valid (Fin.castLE hKN j) (seeds (Fin.castLE hKN j)) = false) ∧
      good k (seeds (Fin.castLE hKN k)) = true)) =
      (fun seeds : Fin N → Seed => decide (∀ i : Fin N, P i (seeds i))) := by
    funext seeds
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ i
      dsimp only [P]
      by_cases hlt : i.val < k.val
      · simp only [hlt, ↓reduceDIte]
        exact h1 ⟨i.val, lt_trans hlt k.isLt⟩ hlt
      · simp only [hlt, ↓reduceDIte]
        by_cases heq_i : i.val = k.val
        · simp only [heq_i, ↓reduceIte]
          have hi : i = Fin.castLE hKN k := Fin.ext heq_i
          rwa [hi]
        · simp only [heq_i, ↓reduceIte]
    · intro hall
      refine ⟨fun j hj => ?_, ?_⟩
      · have hi := hall (Fin.castLE hKN j)
        have hlt : (Fin.castLE hKN j).val < k.val := hj
        simpa only [P, hlt, ↓reduceDIte] using hi
      · have hi := hall (Fin.castLE hKN k)
        simpa only [P, Fin.val_castLE, lt_irrefl, ↓reduceDIte, ↓reduceIte] using hi
  rw [heq]
  have hpi := prob_uniformPi_all_eq_prod P
  rw [show ((PMF.uniformOfFintype (Fin N → Seed)).map
        (fun seeds => decide (∀ i : Fin N, P i (seeds i))) true).toReal =
      ∏ i : Fin N, ((PMF.uniformOfFintype Seed).map (fun s => decide (P i s)) true).toReal from hpi]
  have htrue : ((PMF.uniformOfFintype Seed).map (fun _ : Seed => decide True) true).toReal = 1 := by
    simp
  let Slt : Finset (Fin N) := Finset.univ.filter fun i => i.val < k.val
  let ik : Fin N := Fin.castLE hKN k
  have hik_not_mem : ik ∉ Slt := by simp [Slt, ik]
  have hprod_split :
      (∏ i : Fin N, ((PMF.uniformOfFintype Seed).map (fun s => decide (P i s)) true).toReal) =
      (∏ i ∈ insert ik Slt,
        ((PMF.uniformOfFintype Seed).map (fun s => decide (P i s)) true).toReal) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hnotlt : ¬ i.val < k.val := fun h => hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩))
    have hne : i.val ≠ k.val := fun h => hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hPi : (fun s => decide (P i s)) = (fun _ => decide True) := by
      funext s; simp [P, hnotlt, hne]
    rw [hPi, htrue]
  rw [hprod_split, Finset.prod_insert hik_not_mem, mul_comm]
  congr 1
  · refine Finset.prod_bij (fun (i : Fin N) (hi : i ∈ Slt) =>
        (⟨i.val, lt_trans (Finset.mem_filter.mp hi).2 k.isLt⟩ : Fin K))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j hj => ⟨Fin.castLE hKN j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
      fun i hi => ?_
    have hlt : i.val < k.val := (Finset.mem_filter.mp hi).2
    have hcast : Fin.castLE hKN ⟨i.val, lt_trans hlt k.isLt⟩ = i := Fin.ext rfl
    have hfun : (fun s => decide (P i s)) = (fun s => !valid i s) := by
      funext s; simp [P, hlt]
    rw [hfun, hcast]
  · have hfun : (fun s => decide (P ik s)) = (fun s => good k s) := by
      funext s; simp [P, ik]
    rw [hfun]

/-! ### Finite Impagliazzo–Luby construction and single-trial analysis -/

/-- The Impagliazzo–Luby augmented function `ilEval m s f X`:
parses `X` of length `m + (m + s).size + (m + s) * m` as `(x, u, h)` and outputs
`(f x, u, h, wordHash (boundedBinaryValue (m + s) u) h x)`. -/
@[expose] def ilEval (m s : ℕ) (f : List Bool → List Bool) (X : List Bool) : List Bool :=
  let b := (m + s).size
  let x := X.take m
  let u := (X.drop m).take b
  let h := X.drop (m + b)
  let i := BitString.boundedBinaryValue (m + s) u
  encPair encBits (encPair encBits (encPair encBits encBits))
    (f x, (u, (h, BitString.LinearHash.wordHash i h x)))

/-- Evaluation formula for `ilEval`. -/
theorem ilEval_eq (m s : ℕ) (f : List Bool → List Bool) (X : List Bool) :
    ilEval m s f X =
      let b := (m + s).size
      let x := X.take m
      let u := (X.drop m).take b
      let h := X.drop (m + b)
      let i := BitString.boundedBinaryValue (m + s) u
      encPair encBits (encPair encBits (encPair encBits encBits))
        (f x, (u, (h, BitString.LinearHash.wordHash i h x))) := rfl

/-- Ordered schedule of `(level, seedRow)` pairs scanned by the Impagliazzo–Luby inverter,
from level `m + s` down to `0`, with `R` trials per level. -/
@[expose] def ilTrialList (m s R : ℕ) : List (ℕ × ℕ) :=
  (List.range (m + s + 1)).flatMap fun d => (List.range R).map fun r => (m + s - d, d * R + r)

/-- Explicit expansion of `ilTrialList`. -/
theorem ilTrialList_eq_flatMap (m s R : ℕ) :
    ilTrialList m s R =
      (List.range (m + s + 1)).flatMap fun d =>
        (List.range R).map fun r => (m + s - d, d * R + r) := rfl

/-- Length of `ilTrialList m s R`. -/
theorem length_ilTrialList (m s R : ℕ) :
    (ilTrialList m s R).length = (m + s + 1) * R := by
  simp [ilTrialList, List.length_flatMap, List.sum_replicate, smul_eq_mul]

/-- The `k`-th entry of `ilTrialList m s R` is `(m + s - k / R, k)`. -/
theorem getElem_ilTrialList {m s R k : ℕ} (hR : 0 < R) (hk : k < (m + s + 1) * R) :
    (ilTrialList m s R)[k]'(by rw [length_ilTrialList]; exact hk) = (m + s - k / R, k) := by
  have hgen : ∀ n, k < n * R →
      (((List.range n).flatMap fun d =>
        (List.range R).map fun r => (m + s - d, d * R + r))[k]?) = some (m + s - k / R, k) := by
    intro n
    induction n with
    | zero => intro h; simp at h
    | succ n ih =>
      intro hlt
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen_l : ((List.range n).flatMap fun d =>
          (List.range R).map fun r => (m + s - d, d * R + r)).length = n * R := by
        simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]
      by_cases hkn : k < n * R
      · rw [List.getElem?_append_left (by omega)]
        exact ih hkn
      · rw [List.getElem?_append_right (by omega), hlen_l]
        have hd : k / R = n := by
          have h1 : n * R ≤ k := not_lt.mp hkn
          have h2 : k < (n + 1) * R := hlt
          have hdiv1 : n ≤ k / R := (Nat.le_div_iff_mul_le hR).mpr h1
          have hdiv2 : k / R < n + 1 := Nat.div_lt_of_lt_mul (by linarith)
          omega
        have hr : k - n * R < R := by
          have h1 : n * R ≤ k := not_lt.mp hkn
          have h2 : k < n * R + R := by linarith
          omega
        rw [List.getElem?_map, List.getElem?_range hr, Option.map_some, hd]
        congr 2; omega
  have hopt : (ilTrialList m s R)[k]? = some (m + s - k / R, k) := hgen (m + s + 1) hk
  rw [List.getElem?_eq_getElem (by rw [length_ilTrialList]; exact hk)] at hopt
  exact Option.some.inj hopt

/-- Candidate preimage produced by a single Impagliazzo–Luby trial at level `i`. -/
@[expose] def ilTrialOut (m s i : ℕ) (evalA : List Bool → List Bool → List Bool)
    (y seed : List Bool) : List Bool :=
  let hLen := (m + s) * m
  let h := seed.take hLen
  let z := ((seed.drop hLen).take (m + s)).take i
  let coins := seed.drop (hLen + (m + s))
  let u := highBits (m + s).size i
  let Y := encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z)))
  (evalA Y coins).take m

/-- Evaluation formula for `ilTrialOut`. -/
theorem ilTrialOut_eq (m s i : ℕ) (evalA : List Bool → List Bool → List Bool)
    (y seed : List Bool) :
    ilTrialOut m s i evalA y seed =
      let hLen := (m + s) * m
      let h := seed.take hLen
      let z := ((seed.drop hLen).take (m + s)).take i
      let coins := seed.drop (hLen + (m + s))
      let u := highBits (m + s).size i
      let Y := encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z)))
      (evalA Y coins).take m := rfl

/-- Acceptance test for a single Impagliazzo–Luby trial at level `i`. -/
@[expose] def ilTrialValid (m s i : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y seed : List Bool) : Bool :=
  let hLen := (m + s) * m
  let h := seed.take hLen
  let z := ((seed.drop hLen).take (m + s)).take i
  let x' := ilTrialOut m s i evalA y seed
  (x'.length == m) && (f x' == y) && (BitString.LinearHash.wordHash i h x' == z)

/-- Evaluation formula for `ilTrialValid`. -/
theorem ilTrialValid_eq (m s i : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y seed : List Bool) :
    ilTrialValid m s i f evalA y seed =
      let hLen := (m + s) * m
      let h := seed.take hLen
      let z := ((seed.drop hLen).take (m + s)).take i
      let x' := ilTrialOut m s i evalA y seed
      (x'.length == m) && (f x' == y) && (BitString.LinearHash.wordHash i h x' == z) := rfl

/-- The Impagliazzo–Luby distributional inverter using `R` independent trials at each level
`i = m + s, ..., 0`, each consuming `(m + s) * m + (m + s) + B` random bits. -/
@[expose] def ilDistInverter (m s R B : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y allSeeds : List Bool) : List Bool :=
  let trialLen := (m + s) * m + (m + s) + B
  (((ilTrialList m s R).filter fun p =>
      ilTrialValid m s p.1 f evalA y (BitString.listRow trialLen p.2 allSeeds)).map fun p =>
    ilTrialOut m s p.1 evalA y (BitString.listRow trialLen p.2 allSeeds)).headD []

/-- Evaluation formula for `ilDistInverter`. -/
theorem ilDistInverter_eq (m s R B : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y allSeeds : List Bool) :
    ilDistInverter m s R B f evalA y allSeeds =
      let trialLen := (m + s) * m + (m + s) + B
      (((ilTrialList m s R).filter fun p =>
          ilTrialValid m s p.1 f evalA y (BitString.listRow trialLen p.2 allSeeds)).map fun p =>
        ilTrialOut m s p.1 evalA y (BitString.listRow trialLen p.2 allSeeds)).headD [] := rfl

/-- Two-universal property of `wordHash i h` when `h` is a uniform `BitString ((m + s) * m)` and
`i ≤ m + s`. -/
theorem isTwoUniversal_wordHash_prefix {m s i : ℕ} (hi : i ≤ m + s) :
    IsTwoUniversal (PMF.uniformOfFintype (BitString ((m + s) * m)))
      (fun (h : BitString ((m + s) * m)) (x : BitString m) =>
        BitString.ofList i (BitString.LinearHash.wordHash i (List.ofFn h) (List.ofFn x))) := by
  have hfn : (fun (h : BitString ((m + s) * m)) (x : BitString m) =>
      BitString.ofList i (BitString.LinearHash.wordHash i (List.ofFn h) (List.ofFn x))) =
      (fun h x => BitString.LinearHash.hash
        ((BitString.blocksEquiv (m := m + s) (k := m) h) ∘ Fin.castLE hi) x) := by
    funext h x
    rw [BitString.LinearHash.wordHash_eq_ofFn, BitString.ofList_ofFn]
    congr 1
    funext row col
    simp only [BitString.blocksEquiv_apply, Function.comp_def, BitString.block, BitString.ofList,
      List.getD_eq_getElem?_getD]
    have hlt1 : row.val * m + col.val < i * m := by
      have h1 : row.val * m + col.val < (row.val + 1) * m := by ring_nf; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m row.isLt)
    have hlt2 : row.val * m + col.val < (m + s) * m :=
      lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right m hi)
    have hlt2' : col.val + m * row.val < (m + s) * m := by linarith
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_castLE, List.getElem?_ofFn, hlt2',
      ↓reduceDIte, Option.getD_some]
  rw [hfn]
  have h1 := BitString.LinearHash.isTwoUniversal_prefix (n := m) (m := i) (count := m + s) hi
  exact IsUniversalHash.precompose_seed (seed := PMF.uniformOfFintype (BitString ((m + s) * m)))
    (prepare := BitString.blocksEquiv (m := m + s) (k := m))
    (by simpa only [PMF.uniformOfFintype_map_equiv] using h1)

private theorem uniformOfFintype_prod_eq_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·) := by
  classical
  ext ⟨a, b⟩
  simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, Fintype.card_prod,
    Nat.cast_mul]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp only [↓reduceIte]
      rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    simp [Prod.mk.injEq, ha'.symm]

/-- `BitString.uniformList n` is the pushforward of `PMF.uniformOfFintype (BitString n)` by
`List.ofFn`. -/
theorem uniformList_eq_map_ofFn (n : ℕ) :
    BitString.uniformList n = (PMF.uniformOfFintype (BitString n)).map List.ofFn := by
  rw [← BitString.uniformList_ofList n, PMF.map_comp]
  conv_lhs => rw [← PMF.map_id (BitString.uniformList n)]
  apply PMF.map_congr_on_support
  intro w hw
  exact (BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hw)).symm

private theorem uniformOfFintype_bitString_append (a b : ℕ) :
    (PMF.uniformOfFintype (BitString a × BitString b)).map
      (fun p => List.ofFn p.1 ++ List.ofFn p.2) = BitString.uniformList (a + b) := by
  rw [uniformOfFintype_prod_eq_bind, PMF.map_bind, BitString.uniformList_add,
    uniformList_eq_map_ofFn a, uniformList_eq_map_ofFn b, PMF.bind_map]
  congr 1; funext x; simp [PMF.map_comp, Function.comp_def]

/-- Single-trial analysis at fixed `y`, level `i ≤ m + s`:
relates `valid`, `unique-hit`, and `collision` probabilities to `|S_y| / 2^i` and `A`'s error
`errAt x` on `(y, u_i, h, wordHash i h x)`. -/
theorem il_single_trial_bounds {m s i B : ℕ} (hi : i ≤ m + s)
    (f : List Bool → List Bool) (evalA : List Bool → List Bool → List Bool)
    (y : List Bool) :
    let Sy : Finset (BitString m) := Finset.univ.filter fun x => f (List.ofFn x) = y
    let trialLen := (m + s) * m + (m + s) + B
    let Seed := BitString trialLen
    let μ := PMF.uniformOfFintype Seed
    let valid (sd : Seed) : Bool := ilTrialValid m s i f evalA y (List.ofFn sd)
    let out (sd : Seed) : List Bool := ilTrialOut m s i evalA y (List.ofFn sd)
    let col (sd : Seed) : Bool :=
      let h := (List.ofFn sd).take ((m + s) * m)
      let z := (((List.ofFn sd).drop ((m + s) * m)).take (m + s)).take i
      decide (∃ x₁ ∈ Sy, ∃ x₂ ∈ Sy, x₁ ≠ x₂ ∧
        BitString.LinearHash.wordHash i h (List.ofFn x₁) = z ∧
        BitString.LinearHash.wordHash i h (List.ofFn x₂) = z)
    let errAt (x : BitString m) : ℝ :=
      (((PMF.uniformOfFintype (BitString ((m + s) * m) × BitString B)).map fun hc =>
        let h := List.ofFn hc.1
        let coins := List.ofFn hc.2
        let u := highBits (m + s).size i
        let z := BitString.LinearHash.wordHash i h (List.ofFn x)
        let Y := encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z)))
        let x' := (evalA Y coins).take m
        decide (¬(x'.length = m ∧ f x' = y ∧
          BitString.LinearHash.wordHash i h x' = z))) true).toReal
    (μ.map col true).toReal ≤ ((Sy.card : ℝ) / (2 : ℝ) ^ i) ^ 2 ∧
    (∀ x ∈ Sy,
      (μ.map (fun sd => valid sd && !col sd && (out sd == List.ofFn x)) true).toReal ≤
        ((2 : ℝ) ^ i)⁻¹) ∧
    (Sy.card : ℝ) / (2 : ℝ) ^ i * (1 - (Sy.card : ℝ) / (2 : ℝ) ^ i) -
      (∑ x ∈ Sy, errAt x) / (2 : ℝ) ^ i ≤ (μ.map valid true).toReal := by
  classical
  intro Sy trialLen Seed μ valid out col errAt
  let hLen := (m + s) * m
  let rem := (m + s) - i
  let Q := (BitString hLen × BitString B) × BitString i
  let hashFn (h : BitString hLen) (x : BitString m) : BitString i :=
    BitString.ofList i (BitString.LinearHash.wordHash i (List.ofFn h) (List.ofFn x))
  have hword_eq_hash : ∀ (h : BitString hLen) (x : BitString m) (z : BitString i),
      BitString.LinearHash.wordHash i (List.ofFn h) (List.ofFn x) = List.ofFn z ↔
        hashFn h x = z := by
    intro h x z
    constructor
    · intro heq
      dsimp only [hashFn]
      rw [heq, BitString.ofList_ofFn]
    · intro heq
      rw [← heq]
      exact (BitString.ofFn_ofList (BitString.LinearHash.length_wordHash i _ _)).symm
  -- Pushforward `μ.map List.ofFn` onto `(h, z, zPad, coins)` and project onto `Q`.
  have hpush_slice :
      (μ.map fun sd =>
        let w := List.ofFn sd
        ((BitString.ofList hLen (w.take hLen), BitString.ofList B (w.drop (hLen + (m + s)))),
          BitString.ofList i (((w.drop hLen).take (m + s)).take i))) =
      PMF.uniformOfFintype Q := by
    have hsplit_len : trialLen = hLen + (i + rem) + B := by dsimp only [trialLen, hLen, rem]; omega
    let mkWord : ((BitString hLen × (BitString i × BitString rem)) × BitString B) → List Bool :=
      fun p => List.ofFn p.1.1 ++ (List.ofFn p.1.2.1 ++ List.ofFn p.1.2.2) ++ List.ofFn p.2
    have hmk_dist :
        (PMF.uniformOfFintype
          ((BitString hLen × (BitString i × BitString rem)) × BitString B)).map mkWord =
        μ.map List.ofFn := by
      rw [← uniformList_eq_map_ofFn trialLen, hsplit_len,
        BitString.uniformList_add, BitString.uniformList_add, BitString.uniformList_add,
        uniformList_eq_map_ofFn hLen, uniformList_eq_map_ofFn i, uniformList_eq_map_ofFn rem,
        uniformList_eq_map_ofFn B]
      simp only [uniformOfFintype_prod_eq_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
        PMF.map_comp, Function.comp_def, mkWord]
    have hcomp_slice :
        (μ.map fun sd =>
          let w := List.ofFn sd
          ((BitString.ofList hLen (w.take hLen), BitString.ofList B (w.drop (hLen + (m + s)))),
            BitString.ofList i (((w.drop hLen).take (m + s)).take i))) =
        (PMF.uniformOfFintype
          ((BitString hLen × (BitString i × BitString rem)) × BitString B)).map
          (fun p => ((p.1.1, p.2), p.1.2.1)) := by
      have hlhs :
          (μ.map fun sd =>
            let w := List.ofFn sd
            ((BitString.ofList hLen (w.take hLen), BitString.ofList B (w.drop (hLen + (m + s)))),
              BitString.ofList i (((w.drop hLen).take (m + s)).take i))) =
          (μ.map List.ofFn).map (fun w =>
            ((BitString.ofList hLen (w.take hLen), BitString.ofList B (w.drop (hLen + (m + s)))),
              BitString.ofList i (((w.drop hLen).take (m + s)).take i))) := by
        rw [PMF.map_comp]; rfl
      rw [hlhs, ← hmk_dist, PMF.map_comp]
      congr 1; funext ⟨⟨h, z, zp⟩, c⟩
      dsimp only [Function.comp_def, mkWord]
      have hlen1 : (List.ofFn h).length = hLen := List.length_ofFn
      have hlen2 : (List.ofFn z ++ List.ofFn zp).length = m + s := by
        simp [rem]; omega
      have hlen3 : (List.ofFn z).length = i := List.length_ofFn
      have ht1 : (List.ofFn h ++ (List.ofFn z ++ List.ofFn zp) ++ List.ofFn c).take hLen =
          List.ofFn h := by
        rw [List.append_assoc, List.take_left' hlen1]
      have hd1 :
          (List.ofFn h ++ (List.ofFn z ++ List.ofFn zp) ++ List.ofFn c).drop (hLen + (m + s)) =
          List.ofFn c := by
        have hlen12 : (List.ofFn h ++ (List.ofFn z ++ List.ofFn zp)).length = hLen + (m + s) := by
          rw [List.length_append, hlen1, hlen2]
        rw [List.drop_left' hlen12]
      have hd2 : (((List.ofFn h ++ (List.ofFn z ++ List.ofFn zp) ++ List.ofFn c).drop hLen).take
          (m + s)).take i = List.ofFn z := by
        rw [List.append_assoc, List.drop_left' hlen1, List.take_left' hlen2, List.take_left' hlen3]
      rw [ht1, hd1, hd2, BitString.ofList_ofFn, BitString.ofList_ofFn, BitString.ofList_ofFn]
    rw [hcomp_slice]
    let permEquiv :
        ((BitString hLen × (BitString i × BitString rem)) × BitString B) ≃ Q × BitString rem :=
      { toFun := fun p => (((p.1.1, p.2), p.1.2.1), p.1.2.2)
        invFun := fun q => ((q.1.1.1, (q.1.2, q.2)), q.1.1.2)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
    have hcomp_eq : (fun p : (BitString hLen × (BitString i × BitString rem)) × BitString B =>
        ((p.1.1, p.2), p.1.2.1)) = Prod.fst ∘ permEquiv := rfl
    rw [hcomp_eq, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv, uniformOfFintype_prod_eq_bind,
      PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    have hconst : (fun a : Q => (PMF.uniformOfFintype (BitString rem)).map (fun _ => a)) =
        fun a : Q => PMF.pure a := by
      funext a; exact PMF.map_const _ _
    rw [hconst, PMF.bind_pure]
  -- Express `col`, `valid`, and `out` as functions of the projected tuple `q : Q`.
  let colQ (q : Q) : Bool :=
    decide (∃ x₁ ∈ Sy, ∃ x₂ ∈ Sy, x₁ ≠ x₂ ∧ hashFn q.1.1 x₁ = q.2 ∧ hashFn q.1.1 x₂ = q.2)
  let outQ (q : Q) : List Bool :=
    let h := List.ofFn q.1.1
    let coins := List.ofFn q.1.2
    let z := List.ofFn q.2
    let u := highBits (m + s).size i
    let Y := encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z)))
    (evalA Y coins).take m
  let validQ (q : Q) : Bool :=
    let h := List.ofFn q.1.1
    let z := List.ofFn q.2
    let x' := outQ q
    (x'.length == m) && (f x' == y) && (BitString.LinearHash.wordHash i h x' == z)
  have hslice_eq : ∀ sd : Seed,
      let w := List.ofFn sd
      let q : Q :=
        ((BitString.ofList hLen (w.take hLen), BitString.ofList B (w.drop (hLen + (m + s)))),
          BitString.ofList i (((w.drop hLen).take (m + s)).take i))
      col sd = colQ q ∧ out sd = outQ q ∧ valid sd = validQ q := by
    intro sd
    set w := List.ofFn sd
    have hlen_w : w.length = trialLen := List.length_ofFn
    have htake_h : List.ofFn (BitString.ofList hLen (w.take hLen)) = w.take hLen :=
      BitString.ofFn_ofList (by rw [List.length_take, hlen_w]; dsimp only [trialLen, hLen]; omega)
    have hdrop_c : List.ofFn (BitString.ofList B (w.drop (hLen + (m + s)))) =
        w.drop (hLen + (m + s)) :=
      BitString.ofFn_ofList (by rw [List.length_drop, hlen_w]; dsimp only [trialLen, hLen]; omega)
    have htake_z : List.ofFn (BitString.ofList i (((w.drop hLen).take (m + s)).take i)) =
        ((w.drop hLen).take (m + s)).take i :=
      BitString.ofFn_ofList (by
        rw [List.length_take, List.length_take, List.length_drop, hlen_w]
        dsimp only [trialLen, hLen]; omega)
    refine ⟨?_, ?_, ?_⟩
    · simp only [col, colQ, w]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨x₁, hx₁, x₂, hx₂, hne, h1, h2⟩
        refine ⟨x₁, hx₁, x₂, hx₂, hne, ?_, ?_⟩
        · exact (hword_eq_hash _ _ _).mp (by rwa [htake_h, htake_z])
        · exact (hword_eq_hash _ _ _).mp (by rwa [htake_h, htake_z])
      · rintro ⟨x₁, hx₁, x₂, hx₂, hne, h1, h2⟩
        refine ⟨x₁, hx₁, x₂, hx₂, hne, ?_, ?_⟩
        · have := (hword_eq_hash _ _ _).mpr h1; rwa [htake_h, htake_z] at this
        · have := (hword_eq_hash _ _ _).mpr h2; rwa [htake_h, htake_z] at this
    · simp only [out, ilTrialOut, outQ, w, hLen, htake_h, hdrop_c, htake_z]
    · simp only [valid, ilTrialValid, ilTrialOut, validQ, outQ, w, hLen, htake_h, hdrop_c, htake_z]
  have hmap_Q : ∀ (F : Seed → Bool) (FQ : Q → Bool),
      (∀ sd : Seed, F sd = FQ
        ((BitString.ofList hLen ((List.ofFn sd).take hLen),
          BitString.ofList B ((List.ofFn sd).drop (hLen + (m + s)))),
          BitString.ofList i ((((List.ofFn sd).drop hLen).take (m + s)).take i))) →
      μ.map F = (PMF.uniformOfFintype Q).map FQ := by
    intro F FQ hF
    rw [← hpush_slice, PMF.map_comp]
    congr 1; funext sd; exact hF sd
  have hcol_map : μ.map col = (PMF.uniformOfFintype Q).map colQ :=
    hmap_Q col colQ fun sd => (hslice_eq sd).1
  have hval_map : μ.map valid = (PMF.uniformOfFintype Q).map validQ :=
    hmap_Q valid validQ fun sd => (hslice_eq sd).2.2
  have huniq_map : ∀ x : BitString m,
      μ.map (fun sd => valid sd && !col sd && (out sd == List.ofFn x)) =
      (PMF.uniformOfFintype Q).map (fun q => validQ q && !colQ q && (outQ q == List.ofFn x)) := by
    intro x
    refine hmap_Q _ _ fun sd => ?_
    obtain ⟨h1, h2, h3⟩ := hslice_eq sd
    rw [h1, h2, h3]
  -- Helper: probability of a Boolean predicate on `Q` as a double average over `hc` and `z`.
  have hprob_Q : ∀ (P : Q → Bool),
      ((PMF.uniformOfFintype Q).map P true).toReal =
        ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
          ∑ hc : BitString hLen × BitString B,
            ∑ z : BitString i, (if P (hc, z) then (1 : ℝ) else 0) := by
    intro P
    rw [PMF.map_apply, tsum_fintype]
    have hcard_Q : (Fintype.card Q : ℝ) =
        (Fintype.card (BitString hLen × BitString B) : ℝ) * (2 : ℝ) ^ i := by
      simp [Q, BitString, Fintype.card_prod]
    rw [ENNReal.toReal_sum (fun q _ => by
        split_ifs
        · exact (PMF.uniformOfFintype Q).apply_ne_top q
        · exact ENNReal.zero_ne_top),
      Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun hc _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases hP : P (hc, z)
    · simp
    · simp only [↓reduceIte, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, hcard_Q, mul_inv_rev, mul_one]
      ring
  have h2u : IsTwoUniversal (PMF.uniformOfFintype (BitString hLen)) hashFn :=
    isTwoUniversal_wordHash_prefix hi
  have hcard_Bi : (Fintype.card (BitString i) : ℝ) = (2 : ℝ) ^ i := by simp [BitString]
  have hcard_pos : (0 : ℝ) < (Fintype.card (BitString hLen × BitString B) : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Collision bound: `Pr[col] ≤ (|Sy| / 2^i)^2`.
    rw [hcol_map, hprob_Q]
    have hinner : ∀ (hc : BitString hLen × BitString B),
        (∑ z : BitString i, (if colQ (hc, z) then (1 : ℝ) else 0)) ≤
          ∑ x₁ ∈ Sy,
            (if ∃ x₂ ∈ Sy, x₂ ≠ x₁ ∧ hashFn hc.1 x₂ = hashFn hc.1 x₁ then (1 : ℝ) else 0) := by
      intro hc
      let colZ : Finset (BitString i) := Finset.univ.filter fun z => colQ (hc, z) = true
      let colX : Finset (BitString m) :=
        Sy.filter fun x₁ => ∃ x₂ ∈ Sy, x₂ ≠ x₁ ∧ hashFn hc.1 x₂ = hashFn hc.1 x₁
      have hsub : colZ ⊆ colX.image (hashFn hc.1) := by
        intro z hz
        have hcz := (Finset.mem_filter.mp hz).2
        simp only [colQ, decide_eq_true_eq] at hcz
        obtain ⟨x₁, hx₁, x₂, hx₂, hne, h1, h2⟩ := hcz
        exact Finset.mem_image.mpr ⟨x₁, Finset.mem_filter.mpr
          ⟨hx₁, ⟨x₂, hx₂, hne.symm, h2.trans h1.symm⟩⟩, h1⟩
      have hcard_le : (colZ.card : ℝ) ≤ (colX.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa only [colZ, colX, Finset.sum_boole] using hcard_le
    calc ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
            ∑ hc : BitString hLen × BitString B,
              ∑ z : BitString i, (if colQ (hc, z) then (1 : ℝ) else 0)
        ≤ ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
            ∑ hc : BitString hLen × BitString B,
              ∑ x₁ ∈ Sy,
                (if ∃ x₂ ∈ Sy, x₂ ≠ x₁ ∧ hashFn hc.1 x₂ = hashFn hc.1 x₁ then (1 : ℝ) else 0) := by
          gcongr with hc _
          exact hinner hc
      _ = ((2 : ℝ) ^ i)⁻¹ * ∑ x₁ ∈ Sy,
            ∑ h : BitString hLen,
              (if ∃ x₂ ∈ Sy, x₂ ≠ x₁ ∧ hashFn h x₂ = hashFn h x₁ then
                (PMF.uniformOfFintype (BitString hLen) h).toReal else 0) := by
          rw [Finset.sum_comm, mul_comm ((Fintype.card _ : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hcond : ∃ x₂ ∈ Sy, x₂ ≠ x₁ ∧ hashFn h x₂ = hashFn h x₁
          · simp only [hcond, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_one, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              Fintype.card_prod, Nat.cast_mul]
            field_simp
          · simp only [hcond, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      _ ≤ ((2 : ℝ) ^ i)⁻¹ * ∑ x₁ ∈ Sy, ((Sy.erase x₁).card : ℝ) / (2 : ℝ) ^ i := by
          gcongr with x₁ _
          rw [← hcard_Bi]
          convert h2u.collision_with_set_le Sy x₁
      _ ≤ ((2 : ℝ) ^ i)⁻¹ * ∑ _x₁ ∈ Sy, (Sy.card : ℝ) / (2 : ℝ) ^ i := by
          gcongr with x₁ _
          exact Finset.erase_subset _ _
      _ = ((Sy.card : ℝ) / (2 : ℝ) ^ i) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  · -- (2) Unique-hit upper bound for each `x ∈ Sy`: `≤ 2^{-i}`.
    intro x _
    rw [huniq_map x, hprob_Q]
    have hinner : ∀ (hc : BitString hLen × BitString B),
        (∑ z : BitString i,
          (if validQ (hc, z) && !colQ (hc, z) && (outQ (hc, z) == List.ofFn x)
            then (1 : ℝ) else 0)) ≤
        1 := by
      intro hc
      calc (∑ z : BitString i,
            (if validQ (hc, z) && !colQ (hc, z) && (outQ (hc, z) == List.ofFn x)
              then (1 : ℝ) else 0))
          ≤ ∑ z : BitString i, (if z = hashFn hc.1 x then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun z _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              simp only [Bool.and_eq_true, beq_iff_eq, validQ] at h1
              have hwh : BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x) =
                  List.ofFn z := by
                rw [← h1.2]; exact h1.1.1.2
              exact h2 ((hword_eq_hash hc.1 x z).mp hwh).symm
            · exact zero_le_one
            · exact le_rfl
        _ = 1 := by simp
    calc ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
            ∑ hc : BitString hLen × BitString B, ∑ z : BitString i,
              (if validQ (hc, z) && !colQ (hc, z) && (outQ (hc, z) == List.ofFn x)
                then (1 : ℝ) else 0)
        ≤ ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
            ∑ _hc : BitString hLen × BitString B, (1 : ℝ) := by
          gcongr with hc _; exact hinner hc
      _ = ((2 : ℝ) ^ i)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          field_simp [hcard_pos.ne']
  · -- (3) Total valid-hit lower bound via pairwise-disjoint unique-hit events `Hit_x`.
    rw [hval_map, hprob_Q]
    let hitX (x : BitString m) (q : Q) : Bool :=
      decide (hashFn q.1.1 x = q.2 ∧ (∀ x' ∈ Sy, x' ≠ x → hashFn q.1.1 x' ≠ q.2)) && validQ q
    have hsum_le_val : ∀ q : Q,
        (∑ x ∈ Sy, (if hitX x q then (1 : ℝ) else 0)) ≤ (if validQ q then (1 : ℝ) else 0) := by
      intro q
      by_cases hv : validQ q = true
      · simp only [hv, ↓reduceIte]
        have hcard_le : (Sy.filter fun x => hitX x q = true).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x₁ hx₁ x₂ hx₂
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          simp only [hitX, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          by_contra hne
          exact h1.1.2 x₂ (Finset.mem_filter.mp hx₂).1 (Ne.symm hne) h2.1.1
        simpa only [Finset.sum_boole] using
          (show ((Sy.filter fun x => hitX x q = true).card : ℝ) ≤ 1 by exact_mod_cast hcard_le)
      · have hvf : validQ q = false := Bool.eq_false_iff.mpr hv
        simp [hitX, hvf]
    have hstep1 :
        ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
          ∑ x ∈ Sy, ∑ hc : BitString hLen × BitString B,
            (if (∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x) ∧
                validQ (hc, hashFn hc.1 x) = true then (1 : ℝ) else 0) ≤
        ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
          ∑ hc : BitString hLen × BitString B, ∑ z : BitString i,
            (if validQ (hc, z) then (1 : ℝ) else 0) := by
      gcongr
      calc ∑ x ∈ Sy, ∑ hc : BitString hLen × BitString B,
            (if (∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x) ∧
                validQ (hc, hashFn hc.1 x) = true then (1 : ℝ) else 0)
          = ∑ hc : BitString hLen × BitString B, ∑ x ∈ Sy, ∑ z : BitString i,
              (if hitX x (hc, z) then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun hc _ => Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (hashFn hc.1 x)]
            · simp [hitX]
            · intro z _ hz
              have hf : hitX x (hc, z) = false := by
                simp only [hitX, Bool.and_eq_false_imp]
                intro h; exact False.elim (hz (of_decide_eq_true h).1.symm)
              simp [hf]
            · intro habs; exact False.elim (habs (Finset.mem_univ _))
        _ = ∑ hc : BitString hLen × BitString B, ∑ z : BitString i, ∑ x ∈ Sy,
              (if hitX x (hc, z) then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun hc _ => Finset.sum_comm
        _ ≤ ∑ hc : BitString hLen × BitString B, ∑ z : BitString i,
              (if validQ (hc, z) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun hc _ => Finset.sum_le_sum fun z _ => hsum_le_val (hc, z)
    have hinner_x : ∀ x ∈ Sy,
        1 - (Sy.card : ℝ) / (2 : ℝ) ^ i - errAt x ≤
          (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ *
            ∑ hc : BitString hLen × BitString B,
              (if (∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x) ∧
                  validQ (hc, hashFn hc.1 x) = true then (1 : ℝ) else 0) := by
      intro x _
      have hpt : ∀ hc : BitString hLen × BitString B,
          (1 : ℝ) - (if ∃ x' ∈ Sy, x' ≠ x ∧ hashFn hc.1 x' = hashFn hc.1 x then (1 : ℝ) else 0) -
            (if validQ (hc, hashFn hc.1 x) = false then (1 : ℝ) else 0) ≤
          (if (∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x) ∧
              validQ (hc, hashFn hc.1 x) = true then (1 : ℝ) else 0) := by
        intro hc
        by_cases hcol : ∃ x' ∈ Sy, x' ≠ x ∧ hashFn hc.1 x' = hashFn hc.1 x
        · have hnot : ¬ ∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x := by
            push Not; exact hcol
          cases hval : validQ (hc, hashFn hc.1 x)
          · simp [hcol, hnot]
          · simp [hcol, hnot]
        · have huniq : ∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x := by
            intro x' hx' hne heq; exact hcol ⟨x', hx', hne, heq⟩
          cases hval : validQ (hc, hashFn hc.1 x)
          · simp [hcol]
          · rw [ite_eq_right hcol, ite_eq_right (by simp), ite_eq_left ⟨huniq, rfl⟩]
            norm_num
      have hsum_le := Finset.sum_le_sum fun hc (_ : hc ∈ Finset.univ) => hpt hc
      have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_sub, mul_sub] at hmul_le
      have hterm1 : (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ *
          ∑ _hc : BitString hLen × BitString B, (1 : ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hcard_pos.ne']
      have hterm2 : (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ *
          ∑ hc : BitString hLen × BitString B,
            (if ∃ x' ∈ Sy, x' ≠ x ∧ hashFn hc.1 x' = hashFn hc.1 x then (1 : ℝ) else 0) ≤
          (Sy.card : ℝ) / (2 : ℝ) ^ i := by
        have heq : (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ *
            ∑ hc : BitString hLen × BitString B,
              (if ∃ x' ∈ Sy, x' ≠ x ∧ hashFn hc.1 x' = hashFn hc.1 x then (1 : ℝ) else 0) =
            ∑ h : BitString hLen,
              (if ∃ x' ∈ Sy, x' ≠ x ∧ hashFn h x' = hashFn h x then
                (PMF.uniformOfFintype (BitString hLen) h).toReal else 0) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hcond : ∃ x' ∈ Sy, x' ≠ x ∧ hashFn h x' = hashFn h x
          · simp only [hcond, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_one, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              Fintype.card_prod, Nat.cast_mul]
            field_simp
          · simp only [hcond, ↓reduceIte, Finset.sum_const_zero, mul_zero]
        rw [heq]
        calc ∑ h : BitString hLen,
              (if ∃ x' ∈ Sy, x' ≠ x ∧ hashFn h x' = hashFn h x then
                (PMF.uniformOfFintype (BitString hLen) h).toReal else 0)
            ≤ ((Sy.erase x).card : ℝ) / (2 : ℝ) ^ i := by
              rw [← hcard_Bi]
              convert h2u.collision_with_set_le Sy x
          _ ≤ (Sy.card : ℝ) / (2 : ℝ) ^ i := by gcongr; exact Finset.erase_subset _ _
      have hterm3 : (Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ *
          ∑ hc : BitString hLen × BitString B,
            (if validQ (hc, hashFn hc.1 x) = false then (1 : ℝ) else 0) = errAt x := by
        dsimp only [errAt]
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun hc _ => by
            split_ifs
            · exact ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
            · exact ENNReal.zero_ne_top]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun hc _ => ?_
        have hz : List.ofFn (hashFn hc.1 x) =
            BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x) :=
          BitString.ofFn_ofList (BitString.LinearHash.length_wordHash i _ _)
        let x' := (evalA (encPair encBits (encPair encBits (encPair encBits encBits))
            (y, (highBits (m + s).size i, (List.ofFn hc.1,
              BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x)))))
            (List.ofFn hc.2)).take m
        have hiff : validQ (hc, hashFn hc.1 x) = false ↔
            ¬(x'.length = m ∧ f x' = y ∧
              BitString.LinearHash.wordHash i (List.ofFn hc.1) x' =
                BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x)) := by
          dsimp only [validQ, outQ, x']
          rw [hz, Bool.eq_false_iff, not_iff_not, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
            beq_iff_eq, beq_iff_eq, and_assoc]
        by_cases hvf : validQ (hc, hashFn hc.1 x) = false
        · have hnot := hiff.mp hvf
          simp only [hvf, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply]
          rw [show decide (¬(x'.length = m ∧ f x' = y ∧
              BitString.LinearHash.wordHash i (List.ofFn hc.1) x' =
                BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x))) = true from
            decide_eq_true hnot]
          simp [hLen]
        · have hpos' : ¬ ¬(x'.length = m ∧ f x' = y ∧
              BitString.LinearHash.wordHash i (List.ofFn hc.1) x' =
                BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x)) :=
            fun hn => hvf (hiff.mpr hn)
          rw [ite_eq_right hvf, mul_zero]
          rw [show decide (¬(x'.length = m ∧ f x' = y ∧
              BitString.LinearHash.wordHash i (List.ofFn hc.1) x' =
                BitString.LinearHash.wordHash i (List.ofFn hc.1) (List.ofFn x))) = false from
            decide_eq_false hpos']
          simp
      linarith
    have hsum_x := Finset.sum_le_sum hinner_x
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_x
    have hmul_inv := mul_le_mul_of_nonneg_left hsum_x (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ i)⁻¹)
    have hrearr :
        ((2 : ℝ) ^ i)⁻¹ * ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ *
          ∑ x ∈ Sy, ∑ hc : BitString hLen × BitString B,
            if (∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x) ∧
                validQ (hc, hashFn hc.1 x) = true then (1 : ℝ) else 0) =
        ((Fintype.card (BitString hLen × BitString B) : ℝ)⁻¹ * ((2 : ℝ) ^ i)⁻¹) *
          ∑ x ∈ Sy, ∑ hc : BitString hLen × BitString B,
            if (∀ x' ∈ Sy, x' ≠ x → hashFn hc.1 x' ≠ hashFn hc.1 x) ∧
                validQ (hc, hashFn hc.1 x) = true then (1 : ℝ) else 0 := by ring
    have hlhs_eq :
        (Sy.card : ℝ) / (2 : ℝ) ^ i * (1 - (Sy.card : ℝ) / (2 : ℝ) ^ i) -
          (∑ x ∈ Sy, errAt x) / (2 : ℝ) ^ i =
        ((2 : ℝ) ^ i)⁻¹ * ((Sy.card : ℝ) * (1 - (Sy.card : ℝ) / (2 : ℝ) ^ i) -
          ∑ x ∈ Sy, errAt x) := by ring
    rw [hlhs_eq]
    exact hmul_inv.trans (by rw [hrearr]; exact hstep1)

end Papers.lipics_itcs_2020_81
