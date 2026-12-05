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
public import Papers.lipics_itcs_2020_81.InfoTheory
import Papers.lipics_itcs_2020_81.CollisionResistance
import Papers.lipics_itcs_2020_81.LossyReductions
import Papers.lipics_itcs_2020_81.LossyReductionsMaj
import Papers.lipics_itcs_2020_81.MainTheorems
import Papers.lipics_itcs_2020_81.SZKComplement
import Papers.lipics_itcs_2020_81.SZKReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.MutualInformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate witnesses on intended-domain objects (strictly
avoiding empty sets, `Fin 0`, `Fin 1`, or `Subsingleton` degeneracies) inhabiting the core promise
problems, lossy/compressing `OR_m`- and `MAJ_m`-reductions, average-case Karp reductions, `SZK`,
`SRE`, and distributional stability predicates of the formalization.

## Main definitions

* `allSameBitProblem`: The non-degenerate promise problem distinguishing all-`true` bit-strings
  from all-`false` bit-strings of length `≥ 1`.
* `orWitnessAlg`: Deterministic 1-bit polynomial-time `OR_m`-self-reduction on `allSameBitProblem`.
* `majWitnessAlg`: Deterministic 1-bit polynomial-time `MAJ_m`-self-reduction on
  `allSameBitProblem`.

## Main results

* `witness_or_reduction`: Joint non-degenerate witness inhabiting the hypotheses of **Lemma 22**,
  **Lemma 23**, **Lemma 34**, and the compressing-reduction hypotheses of **Theorem 32** for
  `m n = 2 * n + 101`.
* `witness_maj_reduction`: Joint non-degenerate witness inhabiting the hypotheses of **Lemma 24**,
  **Lemma 35**, and the compressing-reduction hypotheses of **Corollary 33(1)** for
  `m n = 2 * n + 101`.
* `witness_avgCase_and_szk`: Concrete non-degenerate witness inhabiting
  `HasOneSidedAverageCaseReduction`, `HasWeakOneSidedAverageCaseReductionPerfect`,
  `HasTwoSidedAverageCaseReduction`, `InSZK`, `InSZK Lᶜ`, and `InSRE`.
* `witness_distStable`: Concrete non-degenerate witness inhabiting `IsDistStable` for `k = 1`
  (`m = 3`) on `BitString 2` (`4` elements) and a 1-bit channel.
-/

open Filter
open scoped BigOperators ENNReal NNReal
open Cslib Cslib.Complexity Cslib.Probability Cslib.ProbComp Cslib.BitString
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Concrete non-degenerate promise problem and 1-bit self-reductions -/

/-- The concrete non-degenerate promise problem separating nonempty all-`true` bit-strings from
nonempty all-`false` bit-strings. Both slices are nonempty for every `n ≥ 1`. -/
def allSameBitProblem : BitPromiseProblem where
  yes := {x : List Bool | 1 ≤ x.length ∧ ∀ b ∈ x, b = true}
  no := {x : List Bool | 1 ≤ x.length ∧ ∀ b ∈ x, b = false}
  disjoint := Set.disjoint_left.mpr fun x ⟨hlen, hy⟩ ⟨_, hn⟩ => by
    cases x with
    | nil => simp at hlen
    | cons b tl =>
      have h1 : b = true := hy b (by simp)
      have h2 : b = false := hn b (by simp)
      exact Bool.false_ne_true (h2.symm.trans h1)

/-- Both `yesSlice` and `noSlice` of `allSameBitProblem` are nonempty for every `n ≥ 1`. -/
theorem allSameBitProblem_slices_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (yesSlice allSameBitProblem n).Nonempty ∧ (noSlice allSameBitProblem n).Nonempty := by
  refine ⟨⟨List.replicate n true, ⟨by simp [hn], fun b hb => (List.mem_replicate.mp hb).2⟩,
      by simp⟩,
    ⟨List.replicate n false, ⟨by simp [hn], fun b hb => (List.mem_replicate.mp hb).2⟩, by simp⟩⟩

private theorem computable_boolToSingleton :
    ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
  ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool) (encOut := encBits)
    fun b => by cases b <;> rfl

/-- Deterministic 1-bit polynomial-time algorithm mapping a bit-string `w` to `[w.any id]`. -/
noncomputable def orWitnessAlg : NonuniformAlgorithm where
  prog p := pure [p.2.any id]
  advice _ := []
  ppt := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hw : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hany : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.any id)
        e0 encBool :=
      ComputableInPolyTime.bitsAnyWithInput hw (ComputableInPolyTime.snd e0 encBool)
    exact (computable_boolToSingleton.comp hany).isPPTOn
  advicePoly := PolynomiallyBounded.const 0

/-- Deterministic 1-bit polynomial-time algorithm mapping `w` to
`[decide (w.length < 2 * w.count true)]`. -/
noncomputable def majWitnessAlg : NonuniformAlgorithm where
  prog p := pure [decide (p.2.length < 2 * p.2.count true)]
  advice _ := []
  ppt := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hw : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hlen : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.length)
        e0 encUnary :=
      (ComputableInPolyTime.length_list encBool).comp
        (ComputableInPolyTime.bitsToList.comp hw)
    have hcnt : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.count true)
        e0 encUnary :=
      ComputableInPolyTime.bitsCountWithInput hw (ComputableInPolyTime.const true)
    have h2cnt : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => 2 * p.2.count true)
        e0 encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hcnt)
    have hlt : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => decide (p.2.length < 2 * p.2.count true))
        e0 encBool :=
      ComputableInPolyTime.unary_lt.comp (hlen.prod h2cnt)
    exact (computable_boolToSingleton.comp hlt).isPPTOn
  advicePoly := PolynomiallyBounded.const 0

private theorem isLossyAlg_of_pure_bool {C : NonuniformAlgorithm} {n N : ℕ}
    (f : List Bool → Bool) (hC : ∀ w, C.dist n w = PMF.pure [f w]) :
    IsLossyAlg C n N 1 := by
  intro X
  let g : BitString N → Bool := fun x => f (List.ofFn x)
  let jointB : PMF (BitString N × Bool) := X.bind fun x => (PMF.pure (g x)).map (x, ·)
  have hmap : jointB.map (Prod.map id (fun b : Bool => [b])) =
      X.bind fun x => (C.dist n (List.ofFn x)).map (x, ·) := by
    dsimp only [jointB]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind X) (funext fun x => ?_)
    rw [hC (List.ofFn x), PMF.map_comp, PMF.pure_map, PMF.pure_map]
    rfl
  rw [← hmap, pmfMutualInfo_map_inj _ Function.injective_id (fun _ _ h => (List.cons.inj h).1),
    pmfMutualInfo_eq_mutualInfo]
  calc PMF.mutualInfo jointB
      ≤ PMF.entropy (jointB.map Prod.snd) := PMF.mutualInfo_le_entropy_map_snd jointB
    _ ≤ Real.logb 2 (Fintype.card Bool) := PMF.entropy_le_log_card _
    _ = 1 := by simp

/-! ### Joint-hypothesis witnesses -/

/-- Joint non-degenerate witness inhabiting the hypotheses of **Lemma 22**, **Lemma 23**,
**Lemma 34**, and the compressing-reduction hypotheses of **Theorem 32** for `m n = 2 * n + 101`
on `allSameBitProblem`. -/
theorem witness_or_reduction :
    let m : ℕ → ℕ := fun n => 2 * n + 101
    PolynomiallyBounded m ∧
    (∀ᶠ n in atTop, 100 < m n) ∧
    IsPerfectFReduction orWitnessAlg m (orFamily m) allSameBitProblem allSameBitProblem ∧
    IsFReduction orWitnessAlg m (orFamily m) allSameBitProblem allSameBitProblem ∧
    IsLossyFReduction orWitnessAlg m (fun n => (m n : ℝ) / 100) ∧
    IsLossyFReduction orWitnessAlg m (fun _ => 1) ∧
    IsCompressingFReduction orWitnessAlg m (fun _ => 1) ∧
    (∀ᶠ n in atTop, (noSlice allSameBitProblem n).Nonempty) := by
  intro m
  have hm_poly : PolynomiallyBounded m :=
    ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 101)
  have hm_gt : ∀ᶠ n in atTop, 100 < m n := Eventually.of_forall fun n => by dsimp only [m]; omega
  have hdist : ∀ n w, orWitnessAlg.dist n w = PMF.pure [w.any id] := fun _ _ => rfl
  have hperf : IsPerfectFReduction orWitnessAlg m (orFamily m)
      allSameBitProblem allSameBitProblem := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    constructor
    · intro xs ⟨b, hmem, hor⟩
      rw [orFamily_eq_some_true] at hor
      obtain ⟨i₀, hi₀⟩ := hor
      have hi₀_yes : List.ofFn (xs i₀) ∈ allSameBitProblem.yes := by
        simpa [hi₀] using hmem i₀
      have htrue_mem : true ∈ flattenTuple xs := by
        rw [flattenTuple_eq_flatMap]
        rw [List.mem_flatMap]
        refine ⟨xs i₀, List.mem_ofFn.mpr ⟨i₀, rfl⟩, ?_⟩
        have hhead : (List.ofFn (xs i₀)).headD false ∈ List.ofFn (xs i₀) := by
          cases h : List.ofFn (xs i₀) with
          | nil => have := hi₀_yes.1; simp [h] at this
          | cons c tl => simp
        have htrue_eq := hi₀_yes.2 _ hhead
        rw [htrue_eq] at hhead
        exact hhead
      have hany : (flattenTuple xs).any id = true :=
        List.any_eq_true.mpr ⟨true, htrue_mem, rfl⟩
      rw [hdist, hany, PMF.toOuterMeasure_pure_apply]
      have hmemY : [true] ∈ allSameBitProblem.yes := ⟨by simp, fun c hc => by simpa using hc⟩
      simp [hmemY]
    · intro xs ⟨b, hmem, hor⟩
      rw [orFamily_eq_some_false] at hor
      have hall_false : ∀ c ∈ flattenTuple xs, c = false := by
        intro c hc
        rw [flattenTuple_eq_flatMap] at hc
        rw [List.mem_flatMap] at hc
        rcases hc with ⟨w, hw, hcw⟩
        rw [List.mem_ofFn] at hw
        rcases hw with ⟨i, rfl⟩
        have hbi : b i = false := by
          cases h : b i
          · rfl
          · exact absurd h (hor i)
        have hi_no : List.ofFn (xs i) ∈ allSameBitProblem.no := by simpa [hbi] using hmem i
        exact hi_no.2 c hcw
      have hany : (flattenTuple xs).any id = false := by
        cases h : (flattenTuple xs).any id
        · rfl
        · rcases List.any_eq_true.mp h with ⟨c, hcm, hc⟩
          have := hall_false c hcm
          simp [this] at hc
      rw [hdist, hany, PMF.toOuterMeasure_pure_apply]
      have hmemN : [false] ∈ allSameBitProblem.no := ⟨by simp, fun c hc => by simpa using hc⟩
      simp [hmemN]
  have hred : IsFReduction orWitnessAlg m (orFamily m) allSameBitProblem allSameBitProblem := by
    filter_upwards [hperf] with n ⟨hy, hn⟩
    exact ⟨fun xs hxs => (hy xs hxs).trans (by norm_num),
      fun xs hxs => (hn xs hxs).trans (by norm_num)⟩
  have hloss1 : IsLossyFReduction orWitnessAlg m (fun _ => 1) := fun n =>
    isLossyAlg_of_pure_bool (fun w => w.any id) (hdist n)
  have hloss100 : IsLossyFReduction orWitnessAlg m (fun n => (m n : ℝ) / 100) := fun n X =>
    (hloss1 n X).trans (by
      have hm101 : (101 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 101 ≤ m n)
      linarith)
  have hcomp : IsCompressingFReduction orWitnessAlg m (fun _ => 1) := fun n x y hy => by
    rw [hdist, PMF.mem_support_pure_iff] at hy
    subst hy
    simp
  have hno : ∀ᶠ n in atTop, (noSlice allSameBitProblem n).Nonempty := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (allSameBitProblem_slices_nonempty hn).2
  exact ⟨hm_poly, hm_gt, hperf, hred, hloss100, hloss1, hcomp, hno⟩

/-- Joint non-degenerate witness inhabiting the hypotheses of **Lemma 24**, **Lemma 35**, and the
compressing-reduction hypotheses of **Corollary 33(1)** for `m n = 2 * n + 101` on
`allSameBitProblem`. -/
theorem witness_maj_reduction :
    let m : ℕ → ℕ := fun n => 2 * n + 101
    PolynomiallyBounded m ∧
    (∀ᶠ n in atTop, 100 < m n) ∧
    (∀ᶠ n in atTop, Odd (m n)) ∧
    IsPerfectFReduction majWitnessAlg m (majFamily m) allSameBitProblem allSameBitProblem ∧
    IsFReduction majWitnessAlg m (majFamily m) allSameBitProblem allSameBitProblem ∧
    IsLossyFReduction majWitnessAlg m (fun n => (m n : ℝ) / 100) ∧
    IsCompressingFReduction majWitnessAlg m (fun _ => 1) ∧
    (∀ᶠ n in atTop, (noSlice allSameBitProblem n).Nonempty) ∧
    (∀ᶠ n in atTop, (yesSlice allSameBitProblem n).Nonempty) := by
  intro m
  have hm_poly : PolynomiallyBounded m :=
    ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 101)
  have hm_gt : ∀ᶠ n in atTop, 100 < m n := Eventually.of_forall fun n => by dsimp only [m]; omega
  have hm_odd : ∀ᶠ n in atTop, Odd (m n) :=
    Eventually.of_forall fun n => ⟨n + 50, by dsimp only [m]; omega⟩
  have hdist : ∀ n w, majWitnessAlg.dist n w =
      PMF.pure [decide (w.length < 2 * w.count true)] := fun _ _ => rfl
  have hcount_flat : ∀ {n : ℕ} (xs : Fin (m n) → BitString n) (b : Fin (m n) → Bool),
      (∀ i, if b i then List.ofFn (xs i) ∈ allSameBitProblem.yes
        else List.ofFn (xs i) ∈ allSameBitProblem.no) →
      (flattenTuple xs).count true =
        n * (Finset.univ.filter fun i : Fin (m n) => b i = true).card := fun {n} xs b hmem => by
    have hflat_cnt : ∀ {α : Type} (l : List α) (f : α → List Bool),
        (l.flatMap f).count true = (l.map fun a => (f a).count true).sum := fun l f => by
      induction l with
      | nil => simp
      | cons a tl ih => simp [List.count_append, ih]
    rw [flattenTuple_eq_flatMap]
    rw [hflat_cnt, List.map_ofFn, List.sum_ofFn]
    have hterm : ∀ i : Fin (m n), (List.ofFn (xs i)).count true = if b i = true then n else 0 :=
      fun i => by
        specialize hmem i
        cases hb : b i
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
          rw [List.count_eq_zero]
          intro ht
          exact Bool.false_ne_true (hmem.2 true ht).symm
        · simp only [hb, ↓reduceIte] at hmem ⊢
          have hall : ∀ c ∈ List.ofFn (xs i), c = true := hmem.2
          have hlen : (List.ofFn (xs i)).length = n := List.length_ofFn
          have heq : List.ofFn (xs i) = List.replicate n true := by
            refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
            simp only [List.getElem_replicate]
            exact hall _ (List.getElem_mem hj1)
          rw [heq, List.count_replicate]
          simp
    simp only [Function.comp_apply, hterm, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
      mul_comm, zero_mul, add_zero]
  have hperf : IsPerfectFReduction majWitnessAlg m (majFamily m)
      allSameBitProblem allSameBitProblem := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    constructor
    · intro xs ⟨b, hmem, hmaj⟩
      rw [majFamily_eq_some_true] at hmaj
      have hcnt := hcount_flat xs b hmem
      have hdec : decide ((flattenTuple xs).length < 2 * (flattenTuple xs).count true) = true := by
        rw [decide_eq_true_eq, length_flattenTuple, hcnt]
        nlinarith
      rw [hdist, hdec, PMF.toOuterMeasure_pure_apply]
      have hmemY : [true] ∈ allSameBitProblem.yes := ⟨by simp, fun c hc => by simpa using hc⟩
      simp [hmemY]
    · intro xs ⟨b, hmem, hmaj⟩
      rw [majFamily_eq_some_false] at hmaj
      have hcnt := hcount_flat xs b hmem
      have hdec : decide ((flattenTuple xs).length < 2 * (flattenTuple xs).count true) = false := by
        rw [decide_eq_false_iff_not, not_lt, length_flattenTuple, hcnt]
        nlinarith
      rw [hdist, hdec, PMF.toOuterMeasure_pure_apply]
      have hmemN : [false] ∈ allSameBitProblem.no := ⟨by simp, fun c hc => by simpa using hc⟩
      simp [hmemN]
  have hred : IsFReduction majWitnessAlg m (majFamily m) allSameBitProblem allSameBitProblem := by
    filter_upwards [hperf] with n ⟨hy, hn⟩
    exact ⟨fun xs hxs => (hy xs hxs).trans (by norm_num),
      fun xs hxs => (hn xs hxs).trans (by norm_num)⟩
  have hloss100 : IsLossyFReduction majWitnessAlg m (fun n => (m n : ℝ) / 100) := fun n X =>
    (isLossyAlg_of_pure_bool (fun w => decide (w.length < 2 * w.count true)) (hdist n) X).trans (by
      have hm101 : (101 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : 101 ≤ m n)
      linarith)
  have hcomp : IsCompressingFReduction majWitnessAlg m (fun _ => 1) := fun n x y hy => by
    rw [hdist, PMF.mem_support_pure_iff] at hy
    subst hy
    simp
  have hno : ∀ᶠ n in atTop, (noSlice allSameBitProblem n).Nonempty := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (allSameBitProblem_slices_nonempty hn).2
  have hyes : ∀ᶠ n in atTop, (yesSlice allSameBitProblem n).Nonempty := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (allSameBitProblem_slices_nonempty hn).1
  exact ⟨hm_poly, hm_gt, hm_odd, hperf, hred, hloss100, hcomp, hno, hyes⟩

/-- Non-degenerate witness inhabiting average-case Karp reductions, `InSZK`, `InSZK Lᶜ`, and
`InSRE` on `allSameBitProblem`, exercised directly through `lemma22`, `lemma23`, `lemma24`,
`lemma16`, `theorem14_szk_closed_under_complement`, and `lemma18`. -/
theorem witness_avgCase_and_szk :
    HasOneSidedAverageCaseReduction allSameBitProblem allSameBitProblem ∧
    HasWeakOneSidedAverageCaseReductionPerfect allSameBitProblem allSameBitProblem ∧
    HasTwoSidedAverageCaseReduction allSameBitProblem allSameBitProblem ∧
    InSZK allSameBitProblem ∧
    InSZK allSameBitProblemᶜ ∧
    InSRE allSameBitProblem := by
  obtain ⟨hm_poly, hm_gt, hperf_or, hred_or, hloss100_or, hloss1_or, _, hno⟩ :=
    witness_or_reduction
  obtain ⟨hm_poly', hm_gt', _, _, hred_maj, hloss100_maj, _, hno', hyes'⟩ := witness_maj_reduction
  have h1 : HasOneSidedAverageCaseReduction allSameBitProblem allSameBitProblem :=
    lemma22 hm_poly hm_gt hred_or hloss100_or hno
  have hweak : HasWeakOneSidedAverageCaseReductionPerfect allSameBitProblem allSameBitProblem :=
    lemma23 hm_poly (hm_gt.mono fun _ h => by omega) hperf_or hloss1_or
      ⟨1, by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
        have hm1 : (1 : ℝ) ≤ ((2 * n + 101 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * n + 101)
        nlinarith⟩ hno
  have h2 : HasTwoSidedAverageCaseReduction allSameBitProblem allSameBitProblem :=
    lemma24 hm_poly' hm_gt' hred_maj hloss100_maj hno' hyes'
  have hszk : InSZK allSameBitProblem := lemma16 h1
  have hszk_c : InSZK allSameBitProblemᶜ := theorem14_szk_closed_under_complement hszk
  have hsre : InSRE allSameBitProblem := lemma18 h2
  exact ⟨h1, hweak, h2, hszk, hszk_c, hsre⟩

/-- Non-degenerate witness inhabiting `IsDistStable` (Definition 36 / Proposition 37) on `k = 1`
(`m = 3`), `BitString 2` (`4` elements), and a non-constant 1-bit channel `F`. -/
theorem witness_distStable :
    let F : (Fin (2 * 1 + 1) → BitString 2) → PMF Bool :=
      fun xs => PMF.pure (xs 0 0)
    IsDistStable F (PMF.uniformOfFintype (BitString 2)) (PMF.uniformOfFintype (BitString 2))
      (min (Real.sqrt (1 * Real.log 2 / ((2 * (1 : ℕ) + 1 : ℝ) + 1)))
        (1 - (2 : ℝ) ^ (-(2 * 1 / ((2 * (1 : ℕ) + 1 : ℝ) + 1)) - 1))) := by
  intro F
  refine proposition37_sharp F (t := 1) ?_ _ _
  intro X
  calc PMF.mutualInfo (X.bind fun xs => (F xs).map (xs, ·))
      ≤ PMF.entropy ((X.bind fun xs => (F xs).map (xs, ·)).map Prod.snd) :=
        PMF.mutualInfo_le_entropy_map_snd _
    _ ≤ Real.logb 2 (Fintype.card Bool) := PMF.entropy_le_log_card _
    _ = 1 := by simp

end Papers.lipics_itcs_2020_81
