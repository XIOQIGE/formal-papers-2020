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
import Papers.lipics_itcs_2020_81.Hardness
import Papers.lipics_itcs_2020_81.LossyReductions
import Papers.lipics_itcs_2020_81.LossyReductionsMaj
import Papers.lipics_itcs_2020_81.SZK
import Papers.lipics_itcs_2020_81.SZKReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lossy Reductions and One-Way Functions (Section 4)

This module proves **Lemmas 22–24**, **Theorems 25–27**, and **Corollaries 28–29** of Section 4:
showing that lossy `OR_m`- and `MAJ_m`-reductions yield one-sided and two-sided average-case Karp
reductions (via `lemma34_sharp` and `lemma35_sharp`), and that combining them with worst-case
hardness of `L` yields non-uniform one-way functions (`OWFExists`).

## Main results

* `lemma22`: **Lemma 22** — `(m / 100)`-lossy `OR_m`-reduction (`m(n) > 100`) implies a one-sided
  average-case Karp reduction.
* `lemma23`: **Lemma 23** — perfect `O(m log n)`-lossy `OR_m`-reduction implies a weak one-sided
  average-case Karp reduction with perfect sampling.
* `lemma24`: **Lemma 24** — `(m / 100)`-lossy `MAJ_m`-reduction (`m(n) > 100`, even or odd `m`)
  implies a two-sided average-case Karp reduction.
* `theorem25`: **Theorem 25** — worst-case hard `L` with `(m / 100)`-lossy self-`OR_m`-reduction
  implies `OWFExists`.
* `theorem26`: **Theorem 26** — worst-case hard `L` with `(m / 100)`-lossy `MAJ_m`-reduction to
  any `L'` implies `OWFExists`.
* `theorem27`: **Theorem 27** — worst-case hard `L` with perfect `O(m log n)`-lossy
  `OR_m`-reduction to any `L'` implies `OWFExists`.
* `corollary28`: **Corollary 28** — worst-case hard `L` with perfect `O(log n)`-lossy reduction
  to any `L'` implies `OWFExists`.
* `corollary29`: **Corollary 29** — worst-case hard `L` with perfect `O(m log n)`-lossy
  `MAJ_m`-reduction to any `L'` implies `OWFExists`.
-/

open Filter
open scoped BigOperators ENNReal NNReal
open Cslib Cslib.Probability Cslib.BitString
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Helper bounds on `Real.log 2` and prefix-fixing lossiness preservation -/

private theorem log_two_lt_four_fifths : Real.log 2 < 4 / 5 := by
  have h1 : (2 : ℝ) < Real.exp (4 / 5 : ℝ) := by
    have hstep : (29 / 25 : ℝ) ≤ Real.exp (4 / 25 : ℝ) := by
      linarith [Real.add_one_le_exp (4 / 25 : ℝ)]
    have hpow : (29 / 25 : ℝ) ^ 5 ≤ (Real.exp (4 / 25 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hstep 5
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h1
  rwa [Real.log_exp] at hlog

private theorem isLossyAlg_of_prepend {R R' : NonuniformAlgorithm} {n k N : ℕ} {t : ℝ}
    (pref : List Bool) (hpref_len : pref.length = k)
    (hdist : ∀ w : List Bool, w.length = N → R'.dist n w = R.dist n (pref ++ w))
    (hloss : IsLossyAlg R n (k + N) t) :
    IsLossyAlg R' n N t := by
  intro X
  let emb : BitString N → BitString (k + N) := fun w i =>
    if h : i.val < k then pref.getD i.val false else w ⟨i.val - k, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro w₁ w₂ heq
    funext j
    have h1 := congrFun heq ⟨k + j.val, by omega⟩
    have hnot : ¬ k + j.val < k := by omega
    simp only [emb, hnot, ↓reduceDIte] at h1
    simpa [show k + j.val - k = j.val by omega] using h1
  have hemb_ofFn : ∀ w : BitString N, List.ofFn (emb w) = pref ++ List.ofFn w := fun w => by
    refine List.ext_getElem (by simp [hpref_len]) fun i hi1 hi2 => ?_
    rw [List.getElem_ofFn]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by omega)]
      simp only [emb, hlt, ↓reduceDIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem_append_right (by omega)]
      simp only [emb, hlt, ↓reduceDIte, hpref_len, List.getElem_ofFn]
  have hmap :
      ((X.bind fun x => (R'.dist n (List.ofFn x)).map (x, ·)).map (Prod.map emb id)) =
      ((X.map emb).bind fun y => (R.dist n (List.ofFn y)).map (y, ·)) := by
    rw [PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind X) (funext fun x => ?_)
    rw [PMF.map_comp, hdist (List.ofFn x) (by simp), ← hemb_ofFn x]
    rfl
  rw [← pmfMutualInfo_map_inj _ hemb_inj Function.injective_id, hmap]
  exact hloss (X.map emb)

/-! ### Lemma 22: Lossy `OR_m`-reduction → one-sided average-case Karp reduction -/

/-- **Lemma 22**: If there is an `(m / 100)`-lossy `OR_m`-reduction from `L` to `L'` (with `m`
polynomially bounded, `m(n) > 100` eventually, and `noSlice L n` nonempty eventually), then there
is a one-sided average-case Karp reduction from `L` to `L'`. -/
theorem lemma22 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_gt : ∀ᶠ n in atTop, 100 < m n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReduction R m (orFamily m) L L')
    (hR_loss : IsLossyFReduction R m (fun n => (m n : ℝ) / 100))
    (hno_ne : ∀ᶠ n in atTop, (noSlice L n).Nonempty) :
    HasOneSidedAverageCaseReduction L L' := by
  obtain ⟨A, B, hAB⟩ := lemma34_sharp hm_poly (hm_gt.mono fun _ h => by omega)
    (Eventually.of_forall fun _ => by norm_num) hR_red hR_loss hno_ne 1
  refine ⟨B, A, ?_⟩
  filter_upwards [hAB, hm_gt, eventually_ge_atTop 100] with n ⟨hA, htv, hB⟩ hmn hn100
  refine ⟨hA, fun x hx => ?_, hB⟩
  rw [tvDist_comm]
  refine (htv x hx).trans ?_
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (by omega : 0 < m n)
  have hsqrt : Real.sqrt (Real.log 2 / 2 * (((m n : ℝ) / 100) / (m n : ℝ))) ≤ 9 / 100 := by
    have hsimp : Real.log 2 / 2 * (((m n : ℝ) / 100) / (m n : ℝ)) = Real.log 2 / 200 := by
      field_simp; ring
    rw [hsimp]
    calc Real.sqrt (Real.log 2 / 200)
        ≤ Real.sqrt ((9 / 100 : ℝ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have := log_two_lt_four_fifths
          linarith
      _ = 9 / 100 := Real.sqrt_sq (by norm_num)
  have h1n : 1 / (n : ℝ) ^ 1 ≤ 1 / 100 := by
    rw [pow_one]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn100)
  have hmin : min (Real.sqrt (Real.log 2 / 2 * (((m n : ℝ) / 100) / (m n : ℝ))))
      (1 - (2 : ℝ) ^ (-(((m n : ℝ) / 100) / (m n : ℝ)) - 1)) ≤ 9 / 100 :=
    (min_le_left _ _).trans hsqrt
  linarith

/-! ### Lemma 23: Perfect `O(m log n)`-lossy `OR_m`-reduction → weak one-sided perfect reduction -/

/-- **Lemma 23**: If there is a perfect `O(m log n)`-lossy `OR_m`-reduction from `L` to `L'`
(with `m` polynomially bounded, `1 ≤ m n` eventually, and `noSlice L n` nonempty eventually),
then there is a weak one-sided average-case Karp reduction with perfect sampling from `L` to `L'`.
-/
theorem lemma23 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n)
    {t : ℕ → ℝ} {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectFReduction R m (orFamily m) L L')
    (hR_loss : IsLossyFReduction R m t)
    (ht_bigO : ∃ C : ℝ, ∀ᶠ n in atTop, t n ≤ C * (m n : ℝ) * Real.logb 2 (n : ℝ))
    (hno_ne : ∀ᶠ n in atTop, (noSlice L n).Nonempty) :
    HasWeakOneSidedAverageCaseReductionPerfect L L' := by
  obtain ⟨C, hC_ev⟩ := ht_bigO
  let c' : ℕ := Nat.ceil (max C 0)
  have hC_le : C ≤ (c' : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
  obtain ⟨A, B, hAB⟩ := lemma34_sharp hm_poly hm_pos (Eventually.of_forall fun _ => le_rfl)
    hR_perf hR_loss hno_ne (c' + 2)
  refine ⟨B, A, c' + 1, ?_⟩
  filter_upwards [hAB, hm_pos, hC_ev, eventually_ge_atTop 4] with n ⟨hA, htv, hB⟩ hm1 hCt hn4
  refine ⟨le_antisymm hA ENNReal.toReal_nonneg, fun x hx => ?_,
    fun x hx => le_antisymm (hB x hx) ENNReal.toReal_nonneg⟩
  rw [tvDist_comm]
  refine (htv x hx).trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos_r : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (by omega : 0 < m n)
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hdiv_le : t n / (m n : ℝ) ≤ (c' : ℝ) * Real.logb 2 (n : ℝ) := by
    rw [div_le_iff₀ hm_pos_r]
    calc t n ≤ C * (m n : ℝ) * Real.logb 2 (n : ℝ) := hCt
      _ ≤ (c' : ℝ) * (m n : ℝ) * Real.logb 2 (n : ℝ) := by
          have : 0 ≤ (m n : ℝ) * Real.logb 2 (n : ℝ) := mul_nonneg hm_pos_r.le hlog_nn
          nlinarith
      _ = (c' : ℝ) * Real.logb 2 (n : ℝ) * (m n : ℝ) := by ring
  have hrpow_ge : 1 / (2 * (n : ℝ) ^ c') ≤ (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 1) := by
    have hstep1 : (2 : ℝ) ^ (-((c' : ℝ) * Real.logb 2 (n : ℝ)) - 1) ≤
        (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hstep2 : (2 : ℝ) ^ (-((c' : ℝ) * Real.logb 2 (n : ℝ)) - 1) = 1 / (2 * (n : ℝ) ^ c') := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_neg (by norm_num),
        mul_comm (c' : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos, Real.rpow_natCast]
      ring
    linarith
  have hmin_le : min (Real.sqrt (Real.log 2 / 2 * (t n / (m n : ℝ))))
      (1 - (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 1)) ≤ 1 - 1 / (2 * (n : ℝ) ^ c') :=
    (min_le_right _ _).trans (by linarith)
  have herr_le : 1 / (n : ℝ) ^ (c' + 2) ≤ 1 / (4 * (n : ℝ) ^ c') := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hpow2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hpow2 (pow_nonneg hn_pos.le c') |>.trans_eq (mul_comm _ _)
  have htail_le : 1 / (n : ℝ) ^ (c' + 1) ≤ 1 / (4 * (n : ℝ) ^ c') := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    rw [pow_succ]
    nlinarith [pow_pos hn_pos c']
  have hcomb : 1 / (4 * (n : ℝ) ^ c') + 1 / (4 * (n : ℝ) ^ c') = 1 / (2 * (n : ℝ) ^ c') := by
    field_simp; ring
  linarith

/-! ### Lemma 24: Lossy `MAJ_m`-reduction → two-sided average-case Karp reduction -/

/-- **Lemma 24**: If there is an `(m / 100)`-lossy `MAJ_m`-reduction from `L` to `L'` (with `m`
polynomially bounded, `m(n) > 100` eventually, and both slices `noSlice L n` and `yesSlice L n`
nonempty eventually), then there is a two-sided average-case Karp reduction from `L` to `L'`.
Handles both odd and even `m(n)` seamlessly. -/
theorem lemma24 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_gt : ∀ᶠ n in atTop, 100 < m n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReduction R m (majFamily m) L L')
    (hR_loss : IsLossyFReduction R m (fun n => (m n : ℝ) / 100))
    (hno_ne : ∀ᶠ n in atTop, (noSlice L n).Nonempty)
    (hyes_ne : ∀ᶠ n in atTop, (yesSlice L n).Nonempty) :
    HasTwoSidedAverageCaseReduction L L' := by
  classical
  -- Reduce to odd arity `m' n = if Odd (m n) then m n else m n - 1` by fixing one YES instance
  -- `y₀ n` whenever `m n` is even.
  let m' (n : ℕ) : ℕ := if Odd (m n) then m n else m n - 1
  have hm'_poly : PolynomiallyBounded m' :=
    hm_poly.mono_of_le fun n => by dsimp only [m']; split_ifs <;> omega
  have hm'_odd : ∀ᶠ n in atTop, Odd (m' n) := by
    filter_upwards [hm_gt] with n hmn
    dsimp only [m']
    by_cases ho : Odd (m n)
    · simp [ho]
    · simp only [ho, ↓reduceIte]
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
      exact ⟨k - 1, by omega⟩
  let y₀ (n : ℕ) : List Bool :=
    if h : (yesSlice L n).Nonempty then Classical.choose h else List.replicate n false
  have hy₀_len : ∀ n, (y₀ n).length = n := fun n => by
    dsimp only [y₀]; split_ifs with h
    · exact (Classical.choose_spec h).2
    · simp
  have hy₀_yes : ∀ᶠ n in atTop, y₀ n ∈ yesSlice L n := by
    filter_upwards [hyes_ne] with n h
    simp only [y₀, h, ↓reduceDIte]
    exact Classical.choose_spec h
  let decAdv := Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.bits)
  let r'Prog : (ℕ × List Bool) × List Bool → ProbComp (List Bool) := fun p =>
    let dec := decAdv.decode p.1.2
    R.prog ((p.1.1, dec.2.2), if dec.1 then dec.2.1 ++ p.2 else p.2)
  have hr'_ppt : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits r'Prog := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hdec : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => decAdv.decode p.1.2)
        e0 (encPair encBool (encPair encBits encBits)) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
    have hflag := (ComputableInPolyTime.fst _ _).comp hdec
    have hy0 := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hadvR := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hinp := ComputableInPolyTime.ite' hflag (ComputableInPolyTime.bitsAppend hy0 hx) hx
    exact R.ppt.preprocess ((hn.prod hadvR).prod hinp)
  let r'Adv (n : ℕ) : List Bool :=
    encPair encBool (encPair encBits encBits) (decide (¬ Odd (m n)), (y₀ n, R.advice n))
  have hr'Adv_poly : PolynomiallyBounded (fun n => (r'Adv n).length) := by
    have hlen : (fun n => (r'Adv n).length) = fun n => 3 + (2 * n + 1 + (R.advice n).length) := by
      funext n
      simp only [r'Adv, length_encPair, encBits_apply, hy₀_len n]
      have hb : (encBool (decide (¬ Odd (m n)))).length = 1 := by
        cases decide (¬ Odd (m n)) <;> rfl
      omega
    rw [hlen]
    exact (PolynomiallyBounded.const 3).add
      ((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 1)).add R.advicePoly)
  let R' : NonuniformAlgorithm := ⟨r'Prog, r'Adv, hr'_ppt, hr'Adv_poly⟩
  have hR'_odd : ∀ n, Odd (m n) → ∀ w, R'.dist n w = R.dist n w := fun n ho w => by
    simp only [R', NonuniformPPT.dist_eq_eval, r'Prog, r'Adv, decAdv.decode_enc,
      ho, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hR'_even : ∀ n, ¬ Odd (m n) → ∀ w, R'.dist n w = R.dist n (y₀ n ++ w) := fun n he w => by
    simp only [R', NonuniformPPT.dist_eq_eval, r'Prog, r'Adv, decAdv.decode_enc,
      he, not_false_eq_true, decide_true, ↓reduceIte]
  have hR'_red : IsFReduction R' m' (majFamily m') L L' := by
    filter_upwards [hR_red, hy₀_yes, hm_gt] with n ⟨hRy, hRn⟩ hy₀ hmn
    by_cases ho : Odd (m n)
    · have hm'_eq : m' n = m n := by simp only [m', ho, ↓reduceIte]
      have htrans : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
          (hy : ∀ xs : Fin k₂ → BitString n, (∃ b : Fin k₂ → Bool,
            (∀ i, if b i then List.ofFn (xs i) ∈ L.yes else List.ofFn (xs i) ∈ L.no) ∧
            majFamily (fun _ => k₂) n b = some true) →
            ((R.dist n (flattenTuple xs)).toOuterMeasure L'.yesᶜ).toReal ≤ 1 / 10)
          (hn : ∀ xs : Fin k₂ → BitString n, (∃ b : Fin k₂ → Bool,
            (∀ i, if b i then List.ofFn (xs i) ∈ L.yes else List.ofFn (xs i) ∈ L.no) ∧
            majFamily (fun _ => k₂) n b = some false) →
            ((R.dist n (flattenTuple xs)).toOuterMeasure L'.noᶜ).toReal ≤ 1 / 10),
          (∀ xs : Fin k₁ → BitString n, (∃ b : Fin k₁ → Bool,
            (∀ i, if b i then List.ofFn (xs i) ∈ L.yes else List.ofFn (xs i) ∈ L.no) ∧
            majFamily (fun _ => k₁) n b = some true) →
            ((R'.dist n (flattenTuple xs)).toOuterMeasure L'.yesᶜ).toReal ≤ 1 / 10) ∧
          (∀ xs : Fin k₁ → BitString n, (∃ b : Fin k₁ → Bool,
            (∀ i, if b i then List.ofFn (xs i) ∈ L.yes else List.ofFn (xs i) ∈ L.no) ∧
            majFamily (fun _ => k₁) n b = some false) →
            ((R'.dist n (flattenTuple xs)).toOuterMeasure L'.noᶜ).toReal ≤ 1 / 10) := by
        intro k₁ k₂ hk hy hn; subst hk
        exact ⟨fun xs hxs => by rw [hR'_odd n ho]; exact hy xs hxs,
          fun xs hxs => by rw [hR'_odd n ho]; exact hn xs hxs⟩
      exact htrans hm'_eq hRy hRn
    · have hm'_eq : m' n = m n - 1 := by simp only [m', ho, ↓reduceIte]
      have hm_eq : m' n + 1 = m n := by omega
      let embed (xs : Fin (m' n) → BitString n) : Fin (m n) → BitString n := fun i =>
        if h : i.val = 0 then BitString.ofList n (y₀ n) else xs ⟨i.val - 1, by omega⟩
      have hflat : ∀ xs : Fin (m' n) → BitString n,
          y₀ n ++ flattenTuple xs = flattenTuple (embed xs) := fun xs => by
        simp_rw [flattenTuple_eq_flatMap]
        have hlist : List.ofFn (embed xs) = BitString.ofList n (y₀ n) :: List.ofFn xs := by
          refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
          rw [List.getElem_ofFn]
          cases j with
          | zero => simp [embed]
          | succ j' => simp [embed]
        rw [hlist, List.flatMap_cons, BitString.ofFn_ofList (hy₀_len n)]
      have hcard_cons : ∀ (b : Fin (m' n) → Bool),
          (Finset.univ.filter fun i : Fin (m n) =>
            (if h : i.val = 0 then true else b ⟨i.val - 1, by omega⟩) = true).card =
            (Finset.univ.filter fun j : Fin (m' n) => b j = true).card + 1 := fun b => by
        let S : Finset (Fin (m n)) := Finset.univ.filter fun i : Fin (m n) =>
          (if h : i.val = 0 then true else b ⟨i.val - 1, by omega⟩) = true
        have h0_mem : (⟨0, by omega⟩ : Fin (m n)) ∈ S := by simp [S]
        rw [← Finset.card_erase_add_one h0_mem]
        congr 1
        refine Finset.card_bij (fun i hi => (⟨i.val - 1, by omega⟩ : Fin (m' n)))
          (fun i hi => by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
            have hne0 : i.val ≠ 0 := fun h0 => hi.1 (Fin.ext h0)
            simpa [hne0] using hi.2)
          (fun a ha b' hb' heq => by
            simp only [Finset.mem_erase] at ha hb'
            have ha0 : a.val ≠ 0 := fun h0 => ha.1 (Fin.ext h0)
            have hb0 : b'.val ≠ 0 := fun h0 => hb'.1 (Fin.ext h0)
            have hv := congrArg Fin.val heq
            exact Fin.ext (by dsimp at hv; omega))
          (fun j hj => ⟨⟨j.val + 1, by omega⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S]
            exact ⟨fun h => by have := congrArg Fin.val h; simp at this, by simpa using hj⟩,
            Fin.ext (by simp)⟩)
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
      constructor
      · intro xs ⟨b, hmem, hmaj⟩
        rw [hR'_even n ho, hflat xs]
        refine hRy (embed xs) ⟨fun i => if h : i.val = 0 then true else b ⟨i.val - 1, by omega⟩,
          fun i => ?_, ?_⟩
        · by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceDIte, ↓reduceIte, embed, BitString.ofFn_ofList (hy₀_len n)]
            exact hy₀.1
          · simp only [h0, ↓reduceDIte, embed]
            exact hmem ⟨i.val - 1, by omega⟩
        · rw [majFamily_eq_some_true] at hmaj ⊢
          rw [hcard_cons b]
          omega
      · intro xs ⟨b, hmem, hmaj⟩
        rw [hR'_even n ho, hflat xs]
        refine hRn (embed xs) ⟨fun i => if h : i.val = 0 then true else b ⟨i.val - 1, by omega⟩,
          fun i => ?_, ?_⟩
        · by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceDIte, ↓reduceIte, embed, BitString.ofFn_ofList (hy₀_len n)]
            exact hy₀.1
          · simp only [h0, ↓reduceDIte, embed]
            exact hmem ⟨i.val - 1, by omega⟩
        · rw [majFamily_eq_some_false] at hmaj ⊢
          rw [hcard_cons b]
          omega
  have hR'_loss : IsLossyFReduction R' m' (fun n => (m n : ℝ) / 100) := by
    intro n
    by_cases ho : Odd (m n)
    · have hm'_eq : m' n = m n := by simp only [m', ho, ↓reduceIte]
      rw [hm'_eq]
      intro X
      have hsame : (X.bind fun x => (R'.dist n (List.ofFn x)).map (x, ·)) =
          (X.bind fun x => (R.dist n (List.ofFn x)).map (x, ·)) := by
        refine congrArg (PMF.bind X) (funext fun x => ?_)
        rw [hR'_odd n ho]
      rw [hsame]
      exact hR_loss n X
    · have hm'_eq : m' n = m n - 1 := by simp only [m', ho, ↓reduceIte]
      by_cases hm0 : m n = 0
      · have h0 : m' n = 0 := by omega
        rw [h0, zero_mul]
        intro X
        have htriv : pmfMutualInfo (X.bind fun x => (R'.dist n (List.ofFn x)).map (x, ·)) = 0 := by
          let z0 : BitString 0 := Fin.elim0
          have hX : X = PMF.pure z0 := by
            ext w
            have hw : w = z0 := Subsingleton.elim w z0
            subst hw
            have h1 : X z0 = ∑' y : BitString 0, X y := by
              rw [tsum_eq_single z0]
              intro y hy
              exact absurd (Subsingleton.elim y z0) hy
            rw [h1, X.tsum_coe, PMF.pure_apply_self]
          rw [hX, PMF.pure_bind]
          rw [pmfMutualInfo_eq_tsum]
          rw [show (fun p : BitString 0 × List Bool => _) = fun _ => (0 : ℝ) from
            funext fun p => ?_, tsum_zero]
          by_cases hp : ((R'.dist n (List.ofFn z0)).map (z0, ·)) p = 0
          · rw [hp]; simp
          · have hfst : p.1 = z0 := Subsingleton.elim p.1 z0
            rcases p with ⟨a, b⟩
            dsimp only at hfst; subst hfst
            have h1 : (((R'.dist n (List.ofFn z0)).map (z0, ·)).map Prod.fst) z0 = 1 := by
              rw [PMF.map_comp]
              have hc : (Prod.fst ∘ fun y : List Bool => (z0, y)) = Function.const _ z0 := rfl
              rw [hc, PMF.map_const, PMF.pure_apply_self]
            have h2 : (((R'.dist n (List.ofFn z0)).map (z0, ·)).map Prod.snd) b =
                R'.dist n (List.ofFn z0) b := by
              rw [PMF.map_comp]; exact congrFun (congrArg DFunLike.coe (PMF.map_id _)) b
            have h3 : ((R'.dist n (List.ofFn z0)).map (z0, ·)) (z0, b) =
                R'.dist n (List.ofFn z0) b :=
              pmf_map_apply_inj (R'.dist n (List.ofFn z0)) (fun _ _ h => (Prod.mk.inj h).2) b
            rw [h1, h2, h3, ENNReal.toReal_one, one_mul,
              div_self (ENNReal.toReal_pos (by simpa [h3] using hp) (PMF.apply_ne_top _ _)).ne',
              Real.logb_one, mul_zero]
        rw [htriv]
        positivity
      · have hmul : n + m' n * n = m n * n := by
          have : m' n + 1 = m n := by omega
          calc n + m' n * n = (m' n + 1) * n := by ring
            _ = m n * n := by rw [this]
        have hloss_n : IsLossyAlg R n (n + m' n * n) ((m n : ℝ) / 100) := by
          rw [hmul]; exact hR_loss n
        exact isLossyAlg_of_prepend (y₀ n) (hy₀_len n) (fun w _ => hR'_even n ho w) hloss_n
  -- Apply `lemma35_sharp` to `R'` with `c = 1`.
  obtain ⟨Y, N, R_out, hspec⟩ := lemma35_sharp hm'_poly hm'_odd
    (Eventually.of_forall fun _ => by norm_num) hR'_red hR'_loss hno_ne hyes_ne 1
  refine ⟨R_out, Y, N, ?_⟩
  filter_upwards [hspec, hm_gt, eventually_ge_atTop 100] with n ⟨hN, hY, htvN, htvY⟩ hmn hn100
  have hm_le : (m n : ℝ) ≤ (m' n : ℝ) + 1 := by
    have : m n ≤ m' n + 1 := by dsimp only [m']; split_ifs <;> omega
    exact_mod_cast this
  have hsqrt : Real.sqrt (((m n : ℝ) / 100) * Real.log 2 / ((m' n : ℝ) + 1)) ≤ 9 / 100 := by
    have hlog2 := log_two_lt_four_fifths
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : ((m n : ℝ) / 100) * Real.log 2 / ((m' n : ℝ) + 1) ≤ (9 / 100 : ℝ) ^ 2 := by
      have h1 : ((m n : ℝ) / 100) / ((m' n : ℝ) + 1) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc ((m n : ℝ) / 100) * Real.log 2 / ((m' n : ℝ) + 1)
          = (((m n : ℝ) / 100) / ((m' n : ℝ) + 1)) * Real.log 2 := by ring
        _ ≤ (1 / 100) * Real.log 2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
        _ ≤ (9 / 100 : ℝ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))
  have h1n : 1 / (n : ℝ) ^ 1 ≤ 1 / 100 := by
    rw [pow_one]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn100)
  have hbound : min (Real.sqrt (((m n : ℝ) / 100) * Real.log 2 / ((m' n : ℝ) + 1)))
      (1 - (2 : ℝ) ^ (-(2 * ((m n : ℝ) / 100) / ((m' n : ℝ) + 1)) - 1)) +
      1 / (n : ℝ) ^ 1 ≤ 1 / 10 := by
    have hmin : min (Real.sqrt (((m n : ℝ) / 100) * Real.log 2 / ((m' n : ℝ) + 1)))
        (1 - (2 : ℝ) ^ (-(2 * ((m n : ℝ) / 100) / ((m' n : ℝ) + 1)) - 1)) ≤ 9 / 100 :=
      (min_le_left _ _).trans hsqrt
    linarith
  refine ⟨hY, hN, fun x hx => ?_, fun x hx => ?_⟩
  · rw [tvDist_comm]; exact (htvN x hx).trans hbound
  · rw [tvDist_comm]; exact (htvY x hx).trans hbound

/-! ### Main Theorems 25–27 and Corollaries 28–29 (Section 4.1) -/

/-- **Theorem 25**: Suppose, for a polynomially bounded `m` (`m(n) > 100` eventually) and a
worst-case hard promise problem `L`, there is an `(m / 100)`-lossy `OR_m`-self-reduction from
`OR_m ∘ L` to `L`. Then One-Way Functions exist. -/
theorem theorem25 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_gt : ∀ᶠ n in atTop, 100 < m n)
    {L : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReduction R m (orFamily m) L L)
    (hR_loss : IsLossyFReduction R m (fun n => (m n : ℝ) / 100))
    (hL : WorstCaseHard L) :
    OWFExists := by
  have hred := lemma22 hm_poly hm_gt hR_red hR_loss hL.eventually_nonempty_slices.2
  have hszk := lemma16 hred
  have hone := lemma11 hred hL
  exact theorem15 hszk hone

/-- **Theorem 26**: Suppose, for a polynomially bounded `m` (`m(n) > 100` eventually) and a
worst-case hard promise problem `L`, there is an `(m / 100)`-lossy `MAJ_m`-reduction from
`MAJ_m ∘ L` to some problem `L'`. Then One-Way Functions exist. -/
theorem theorem26 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_gt : ∀ᶠ n in atTop, 100 < m n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReduction R m (majFamily m) L L')
    (hR_loss : IsLossyFReduction R m (fun n => (m n : ℝ) / 100))
    (hL : WorstCaseHard L) :
    OWFExists := by
  have hred := lemma24 hm_poly hm_gt hR_red hR_loss hL.eventually_nonempty_slices.2
    hL.eventually_nonempty_slices.1
  have htwo := lemma9 hred hL
  exact lemma4.mp ⟨L', htwo⟩

/-- **Theorem 27**: Suppose, for a polynomially bounded `m` (`1 ≤ m n` eventually) and a
worst-case hard promise problem `L`, there is a perfect `O(m log n)`-lossy `OR_m`-reduction from
`OR_m ∘ L` to some problem `L'`. Then One-Way Functions exist. -/
theorem theorem27 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n)
    {t : ℕ → ℝ} {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectFReduction R m (orFamily m) L L')
    (hR_loss : IsLossyFReduction R m t)
    (ht_bigO : ∃ C : ℝ, ∀ᶠ n in atTop, t n ≤ C * (m n : ℝ) * Real.logb 2 (n : ℝ))
    (hL : WorstCaseHard L) :
    OWFExists := by
  have hred := lemma23 hm_poly hm_pos hR_perf hR_loss ht_bigO hL.eventually_nonempty_slices.2
  have hweak := lemma11_weakPerfect hred hL
  exact lemma6 ⟨L', hweak⟩

/-- **Corollary 28**: Suppose there is a perfect `O(log n)`-lossy Karp reduction from a worst-case
hard promise problem `L` to another problem `L'`. Then One-Way Functions exist. -/
theorem corollary28 {t : ℕ → ℝ} {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectKarpReduction R L L')
    (hR_loss : IsLossyReduction R t)
    (ht_bigO : ∃ C : ℝ, ∀ᶠ n in atTop, t n ≤ C * Real.logb 2 (n : ℝ))
    (hL : WorstCaseHard L) :
    OWFExists := by
  have hR_or : IsPerfectFReduction R (fun _ => 1) (orFamily (fun _ => 1)) L L' := by
    filter_upwards [hR_perf] with n ⟨hRy, hRn⟩
    have hflat1 : ∀ xs : Fin 1 → BitString n, flattenTuple xs = List.ofFn (xs 0) := fun xs => by
      simp [flattenTuple_eq_flatMap]
    constructor
    · intro xs ⟨b, hmem, hor⟩
      rw [hflat1 xs]
      rw [orFamily_eq_some_true] at hor
      obtain ⟨i, hi⟩ := hor
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have h0 := hmem 0
      simp only [hi, ↓reduceIte] at h0
      exact hRy (List.ofFn (xs 0)) ⟨h0, by simp⟩
    · intro xs ⟨b, hmem, hor⟩
      rw [hflat1 xs]
      rw [orFamily_eq_some_false] at hor
      have hb0 : b 0 = false := by
        cases h : b 0
        · rfl
        · exact absurd h (hor 0)
      have h0 := hmem 0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h0
      exact hRn (List.ofFn (xs 0)) ⟨h0, by simp⟩
  have hR_loss' : IsLossyFReduction R (fun _ => 1) t := fun n => by
    simpa only [one_mul] using hR_loss n
  have ht_bigO' : ∃ C : ℝ, ∀ᶠ n in atTop,
      t n ≤ C * ((1 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := by
    rcases ht_bigO with ⟨C, hC⟩
    exact ⟨C, hC.mono fun n hn => by simpa using hn⟩
  exact theorem27 (PolynomiallyBounded.const 1) (Eventually.of_forall fun _ => le_rfl)
    hR_or hR_loss' ht_bigO' hL

/-- **Corollary 29**: Suppose, for a polynomially bounded `m` (`1 ≤ m n` eventually) and a
worst-case hard promise problem `L`, there is a perfect `O(m log n)`-lossy `MAJ_m`-reduction from
`MAJ_m ∘ L` to some problem `L'`. Then One-Way Functions exist. -/
theorem corollary29 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n)
    {t : ℕ → ℝ} {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_perf : IsPerfectFReduction R m (majFamily m) L L')
    (hR_loss : IsLossyFReduction R m t)
    (ht_bigO : ∃ C : ℝ, ∀ᶠ n in atTop, t n ≤ C * (m n : ℝ) * Real.logb 2 (n : ℝ))
    (hL : WorstCaseHard L) :
    OWFExists := by
  classical
  have hyes_ne := hL.eventually_nonempty_slices.1
  let m' (n : ℕ) : ℕ := m n - m n / 2
  let y₀ (n : ℕ) : List Bool :=
    if h : (yesSlice L n).Nonempty then Classical.choose h else List.replicate n false
  have hy₀_len : ∀ n, (y₀ n).length = n := fun n => by
    dsimp only [y₀]; split_ifs with h
    · exact (Classical.choose_spec h).2
    · simp
  have hy₀_yes : ∀ᶠ n in atTop, y₀ n ∈ yesSlice L n := by
    filter_upwards [hyes_ne] with n h
    simp only [y₀, h, ↓reduceDIte]
    exact Classical.choose_spec h
  let prefixYes (n : ℕ) : List Bool := (List.replicate (m n / 2) (y₀ n)).flatten
  have hprefix_len : ∀ n, (prefixYes n).length = (m n / 2) * n := fun n => by
    simp [prefixYes, List.length_flatten, List.map_replicate, List.sum_replicate, hy₀_len n]
  let decAdv := Decoder.pair Decoder.bits Decoder.bits
  let r'Prog : (ℕ × List Bool) × List Bool → ProbComp (List Bool) := fun p =>
    let dec := decAdv.decode p.1.2
    R.prog ((p.1.1, dec.1), dec.2 ++ p.2)
  have hr'_ppt : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits r'Prog := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hdec : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => decAdv.decode p.1.2)
        e0 (encPair encBits encBits) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
    have hadvR := (ComputableInPolyTime.fst _ _).comp hdec
    have hpref := (ComputableInPolyTime.snd _ _).comp hdec
    exact R.ppt.preprocess ((hn.prod hadvR).prod (ComputableInPolyTime.bitsAppend hpref hx))
  let r'Adv (n : ℕ) : List Bool := encPair encBits encBits (R.advice n, prefixYes n)
  have hr'Adv_poly : PolynomiallyBounded (fun n => (r'Adv n).length) := by
    have hpref_poly : PolynomiallyBounded (fun n => (prefixYes n).length) := by
      have hlen : (fun n => (prefixYes n).length) = fun n => (m n / 2) * n := funext hprefix_len
      rw [hlen]
      exact (hm_poly.mono_of_le fun n => Nat.div_le_self (m n) 2).mul PolynomiallyBounded.id
    exact polynomiallyBounded_encPair_advice R.advicePoly hpref_poly
  let R' : NonuniformAlgorithm := ⟨r'Prog, r'Adv, hr'_ppt, hr'Adv_poly⟩
  have hR'_dist : ∀ n w, R'.dist n w = R.dist n (prefixYes n ++ w) := fun n w => by
    simp only [R', NonuniformPPT.dist_eq_eval, r'Prog, r'Adv, decAdv.decode_enc]
  let embed (n : ℕ) (xs : Fin (m' n) → BitString n) : Fin (m n) → BitString n :=
    fun i => if h : i.val < m n / 2 then BitString.ofList n (y₀ n)
      else xs ⟨i.val - m n / 2, by dsimp only [m']; omega⟩
  have hflat_embed : ∀ n (xs : Fin (m' n) → BitString n),
      prefixYes n ++ flattenTuple xs = flattenTuple (embed n xs) := fun n xs => by
    have hsplit : (List.ofFn (embed n xs)) =
        List.replicate (m n / 2) (BitString.ofList n (y₀ n)) ++ List.ofFn xs := by
      refine List.ext_getElem (by simp [m']; omega) fun j hj1 hj2 => ?_
      rw [List.getElem_ofFn]
      by_cases hlt : j < m n / 2
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        simp [embed, hlt]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_ofFn, embed, hlt, ↓reduceDIte]
    simp_rw [flattenTuple_eq_flatMap]; dsimp only [prefixYes]
    rw [hsplit, List.flatMap_append, List.flatMap_replicate, BitString.ofFn_ofList (hy₀_len n)]
  have hR'_perf : IsPerfectFReduction R' m' (orFamily m') L L' := by
    filter_upwards [hR_perf, hy₀_yes, hm_pos] with n ⟨hRy, hRn⟩ hy₀ hm1
    have hcard_pref : (Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2).card =
        m n / 2 := by
      refine (Finset.card_bij (fun (j : Fin (m n)) hj =>
          (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (m n / 2)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
          Fin.ext rfl⟩)).trans (Fintype.card_fin _)
    constructor
    · intro xs ⟨b, hmem, hor⟩
      rw [hR'_dist, hflat_embed]
      refine hRy (embed n xs) ?_
      rw [orFamily_eq_some_true] at hor
      obtain ⟨i₀, hi₀⟩ := hor
      have hi₀_lt : i₀.val < m n - m n / 2 := i₀.isLt
      let b' : Fin (m n) → Bool := fun j =>
        if h : j.val < m n / 2 then true else b ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      refine ⟨b', fun j => ?_, ?_⟩
      · by_cases h : j.val < m n / 2
        · simp only [b', embed, h, ↓reduceDIte, ↓reduceIte, BitString.ofFn_ofList (hy₀_len n)]
          exact hy₀.1
        · simp only [b', embed, h, ↓reduceDIte]
          exact hmem ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      · rw [majFamily_eq_some_true]
        let S : Finset (Fin (m n)) :=
          (Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2) ∪
            {⟨m n / 2 + i₀.val, by omega⟩}
        have hS_sub : S ⊆ Finset.univ.filter fun j : Fin (m n) => b' j = true := by
          intro j hj
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, S] at hj ⊢
          rcases hj with hlt | rfl
          · simp [b', hlt]
          · simp only [b', show ¬ (m n / 2 + i₀.val < m n / 2) by omega, ↓reduceDIte]
            simpa [show m n / 2 + i₀.val - m n / 2 = i₀.val by omega] using hi₀
        have hnotmem : (⟨m n / 2 + i₀.val, by omega⟩ : Fin (m n)) ∉
            Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
        have hS_card : S.card = m n / 2 + 1 := by
          rw [show S = insert ⟨m n / 2 + i₀.val, by omega⟩
            (Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2) from by
              simp only [S, Finset.union_singleton]]
          rw [Finset.card_insert_of_notMem hnotmem, hcard_pref]
        have hle := Finset.card_le_card hS_sub
        rw [hS_card] at hle
        omega
    · intro xs ⟨b, hmem, hor⟩
      rw [hR'_dist, hflat_embed]
      refine hRn (embed n xs) ?_
      rw [orFamily_eq_some_false] at hor
      let b' : Fin (m n) → Bool := fun j =>
        if h : j.val < m n / 2 then true else b ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      refine ⟨b', fun j => ?_, ?_⟩
      · by_cases h : j.val < m n / 2
        · simp only [b', embed, h, ↓reduceDIte, ↓reduceIte, BitString.ofFn_ofList (hy₀_len n)]
          exact hy₀.1
        · simp only [b', embed, h, ↓reduceDIte]
          exact hmem ⟨j.val - m n / 2, by dsimp only [m']; omega⟩
      · rw [majFamily_eq_some_false]
        have hsub : (Finset.univ.filter fun j : Fin (m n) => b' j = true) ⊆
            Finset.univ.filter fun j : Fin (m n) => j.val < m n / 2 := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, b'] at hj ⊢
          by_contra hnot
          simp only [hnot, ↓reduceDIte] at hj
          exact hor ⟨j.val - m n / 2, by dsimp only [m']; omega⟩ hj
        have hle := Finset.card_le_card hsub
        rw [hcard_pref] at hle
        omega
  have hR'_loss : IsLossyFReduction R' m' t := fun n => by
    have hmul : (m n / 2) * n + m' n * n = m n * n := by
      have : m n / 2 + m' n = m n := by dsimp only [m']; omega
      calc (m n / 2) * n + m' n * n = (m n / 2 + m' n) * n := by ring
        _ = m n * n := by rw [this]
    have hloss_n : IsLossyAlg R n ((m n / 2) * n + m' n * n) (t n) := by
      rw [hmul]; exact hR_loss n
    exact isLossyAlg_of_prepend (prefixYes n) (hprefix_len n) (fun w _ => hR'_dist n w) hloss_n
  have ht_bigO' : ∃ C : ℝ, ∀ᶠ n in atTop, t n ≤ C * (m' n : ℝ) * Real.logb 2 (n : ℝ) := by
    rcases ht_bigO with ⟨C, hC⟩
    refine ⟨2 * max C 0, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with n hCn hn1
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
    have hm_le : (m n : ℝ) ≤ 2 * (m' n : ℝ) := by
      have : m n ≤ 2 * m' n := by dsimp only [m']; omega
      exact_mod_cast this
    have hC_nn : 0 ≤ max C 0 := le_max_right C 0
    have hC_le : C ≤ max C 0 := le_max_left C 0
    calc t n ≤ C * (m n : ℝ) * Real.logb 2 (n : ℝ) := hCn
      _ ≤ (max C 0) * (m n : ℝ) * Real.logb 2 (n : ℝ) := by
          have : 0 ≤ (m n : ℝ) * Real.logb 2 (n : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlog_nn
          nlinarith
      _ ≤ (max C 0) * (2 * (m' n : ℝ)) * Real.logb 2 (n : ℝ) := by
          have : 0 ≤ max C 0 * Real.logb 2 (n : ℝ) := mul_nonneg hC_nn hlog_nn
          nlinarith
      _ = (2 * max C 0) * (m' n : ℝ) * Real.logb 2 (n : ℝ) := by ring
  exact theorem27 (hm_poly.mono_of_le fun n => Nat.sub_le (m n) (m n / 2))
    (hm_pos.mono fun n h => by omega) hR'_perf hR'_loss ht_bigO' hL

end Papers.lipics_itcs_2020_81
