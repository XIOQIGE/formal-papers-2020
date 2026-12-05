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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Uniform and Auxiliary-Input Yao OWF Hardness Amplification

This module proves Yao's weak-to-strong one-way function hardness amplification in the
non-uniform and auxiliary-input settings, generalized to arbitrary polynomial-time input-length
schedules `inLen n` and variable output lengths (encoded injectively via `encList encBits`).

## Main results

* `owfExists_of_familyWeakOWF`: any schedule-indexed non-uniform weak OWF yields a strong
  non-uniform OWF (`OWFExists`).
* `owfExists_of_weakOWF`: every `NonuniformWeakOWF` yields `OWFExists`.
* `auxInputOWFExists_of_familyWeakAuxInput`: any schedule-indexed auxiliary-input weak OWF family
  yields `AuxInputOWFExists`.
-/

public section

namespace Papers.lipics_itcs_2020_81

open Cslib Cslib.Crypto Cslib.Probability Filter Turing.MultiTapeTM
open scoped NNReal ENNReal BigOperators

/-! ### Geometric inequalities and negligible helper -/

private theorem yao_inv_two_mul_le_one {m : ℕ} (hm : 0 < m) : 1 / (2 * (m : ℝ)) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private theorem yao_pow_one_sub_inv_two_mul_le {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (1 - 1 / (2 * (q : ℝ))) ^ (2 * q * r) ≤ (1 / 2 : ℝ) ^ r := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα1 : 1 / (2 * (q : ℝ)) ≤ 1 := yao_inv_two_mul_le_one hq
  have hbase : (1 - 1 / (2 * (q : ℝ))) ^ (2 * q) ≤ 1 / 2 :=
    one_sub_pow_le_half (by positivity) hα1 (by push_cast; field_simp; rfl)
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hα1) _) hbase r

private theorem yao_pow_one_sub_le_inv_two_mul {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (1 - 1 / (2 * (m : ℝ))) ^ (4 * q * m) ≤ 1 / (2 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Real.one_sub_pow_le_one_div_one_add_mul (by positivity)
    (yao_inv_two_mul_le_one hm) (4 * q * m)
  have hmul : ((4 * q * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 2 * (q : ℝ) := by
    push_cast; field_simp; ring
  rw [hmul] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one))

/-- Core real-number bound for Yao amplification at a fixed security parameter `n`. -/
private theorem yao_amplification_real_bound {n q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    {famProb invProb gProb : ENNReal} (hinv_top : invProb ≠ ⊤) (hg_top : gProb ≠ ⊤)
    (hpar : famProb ≤ gProb ^ (2 * q * (n + 1)) +
      (2 * q * (n + 1) : ℕ) * ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ))))
    (hgood : gProb ≤ invProb +
      (1 - ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ)))) ^
        (4 * q * (2 * q * (n + 1) * p)))
    (hweak : invProb.toReal ≤ 1 - 1 / (q : ℝ))
    (hgeom : ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p : ℝ)) :
    famProb.toReal ≤ 1 / (p : ℝ) := by
  let k : ℕ := 2 * q * (n + 1)
  let m_np : ℕ := k * p
  have hk_pos : 0 < k := Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.succ_pos n)
  have hm_pos : 0 < m_np := Nat.mul_pos hk_pos hp
  let θ : ℝ := 1 / (2 * (m_np : ℝ))
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le_one : θ ≤ 1 := yao_inv_two_mul_le_one hm_pos
  let c : ENNReal := ENNReal.ofReal θ
  have h1mc_top : (1 - c) ^ (4 * q * m_np) ≠ ⊤ :=
    ENNReal.pow_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hgood_real : gProb.toReal ≤ invProb.toReal + (1 - θ) ^ (4 * q * m_np) := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinv_top, h1mc_top⟩) hgood
    rwa [ENNReal.toReal_add hinv_top h1mc_top, ENNReal.toReal_pow, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hθ_nonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_le_one)] at hle
  have ht_pow : (1 - θ) ^ (4 * q * m_np) ≤ 1 / (2 * (q : ℝ)) :=
    yao_pow_one_sub_le_inv_two_mul hq hm_pos
  have hgood_lt : gProb.toReal ≤ 1 - 1 / (2 * (q : ℝ)) :=
    hgood_real.trans ((add_le_add hweak ht_pow).trans_eq (by ring))
  have hgood_pow_le : gProb.toReal ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hgood_lt k).trans
      (yao_pow_one_sub_inv_two_mul_le hq (n + 1))
  have hk_top : (k : ENNReal) * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top
  have hg_pow_top : gProb ^ k ≠ ⊤ := ENNReal.pow_ne_top hg_top
  have hpar_real : famProb.toReal ≤ gProb.toReal ^ k + (k : ℝ) * θ := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_pow_top, hk_top⟩) hpar
    rwa [ENNReal.toReal_add hg_pow_top hk_top, ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hθ_nonneg] at hle
  have hk_θ : (k : ℝ) * θ = 1 / (2 * (p : ℝ)) := by
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    dsimp [θ, m_np]; push_cast; field_simp
  have hgeom_w : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / (2 * (p : ℝ)) := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hgeom) (by norm_num)).trans_eq (by ring)
  exact hpar_real.trans ((add_le_add (hgood_pow_le.trans hgeom_w) hk_θ.le).trans_eq (by ring))

/-- Standard characterization: if `ε n ≤ 1 / (n + 1)^(deg + 1)` eventually for every `deg`,
then `ε` is negligible. -/
theorem negligible_of_eventually_le_inv_pow {ε : ℕ → ℝ≥0}
    (h : ∀ deg : ℕ, ∀ᶠ n in atTop, (ε n : ℝ) ≤ 1 / (((n + 1) ^ (deg + 1) : ℕ) : ℝ)) :
    Negligible ε := by
  apply negligible_iff_coe.mpr fun deg => ?_
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hzero
  filter_upwards [h deg] with n hn
  have h1 : (n : ℝ) ^ deg ≤ ((n + 1 : ℕ) : ℝ) ^ deg := by gcongr; exact_mod_cast Nat.le_succ n
  refine (mul_le_mul h1 hn (by positivity) (by positivity)).trans_eq ?_
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; rw [pow_succ]; field_simp

/-! ### Finite Yao parallel direct-product core (variable output length via `encList`) -/

/-- Evaluate `f` in parallel on `k` blocks of width `w` from `X`, encoding the resulting list
injectively via `encList encBits`. -/
private def parEval (k w : ℕ) (f : List Bool → List Bool) (X : List Bool) : List Bool :=
  encList encBits ((List.range k).map fun j => f (BitString.listRow w j X))

/-- Construct the `k`-block encoded image with `y` planted in slot `j` and the remaining slots
filled from `Z`. -/
private def plantedEval (k w : ℕ) (f : List Bool → List Bool) (j : ℕ) (y Z : List Bool) :
    List Bool :=
  encList encBits ((List.range k).map fun i => if i = j then y else f (BitString.listRow w i Z))

private theorem parEval_eq_imp_row_eq {k w : ℕ} {f : List Bool → List Bool} {X X' : List Bool}
    (heq : parEval k w f X' = parEval k w f X) {j : ℕ} (hj : j < k) :
    f (BitString.listRow w j X') = f (BitString.listRow w j X) := by
  have hlist := (encList encBits).injective heq
  have hget := congrArg (fun l : List (List Bool) => l[j]?) hlist
  simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
  exact hget

private theorem parEval_take (k w : ℕ) (f : List Bool → List Bool) (X : List Bool) :
    parEval k w f (X.take (k * w)) = parEval k w f X := by
  unfold parEval
  congr 1
  refine List.map_congr_left fun j hj => congrArg f ?_
  have hj_lt : j < k := List.mem_range.mp hj
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [BitString.length_listRow] at hi
  rw [BitString.getElem_listRow hi, BitString.getElem_listRow hi]
  have hlt : j * w + i < k * w := by
    have hstep : j * w + i < (j + 1) * w := by ring_nf; omega
    exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right w hj_lt)
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]

private theorem parEval_replaceRow (k w : ℕ) (f : List Bool → List Bool) (j : ℕ)
    {x : List Bool} (hx : x.length = w) (Z : List Bool) :
    parEval k w f (BitString.replaceRow w k j x Z) = plantedEval k w f j (f x) Z := by
  unfold parEval plantedEval
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [BitString.listRow_replaceRow hx Z (List.mem_range.mp hi)]
  split_ifs <;> rfl

/-- Pick a candidate of exact length `w` inverting `y` under `f`. -/
private def pickPreimageLen (w : ℕ) (f : List Bool → List Bool) (y : List Bool)
    (cands : List (List Bool)) : List Bool :=
  (cands.filter fun z => (z.length == w) && (f z == y)).headD []

private theorem valid_pickPreimageLen {w : ℕ} {f : List Bool → List Bool} {y : List Bool}
    {cands : List (List Bool)} {x' : List Bool} (hx' : x' ∈ cands)
    (hlen : x'.length = w) (heq : f x' = y) :
    (pickPreimageLen w f y cands).length = w ∧ f (pickPreimageLen w f y cands) = y := by
  have hmem : x' ∈ cands.filter (fun z => (z.length == w) && (f z == y)) :=
    List.mem_filter.mpr ⟨hx', Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr hlen, beq_iff_eq.mpr heq⟩⟩
  unfold pickPreimageLen
  cases h : cands.filter (fun z => (z.length == w) && (f z == y)) with
  | nil => simp [h] at hmem
  | cons a l =>
    have ha : a ∈ cands.filter (fun z => (z.length == w) && (f z == y)) := h ▸ List.mem_cons_self
    have hp := (List.mem_filter.mp ha).2
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hp
    simpa [List.headD] using hp

/-- Single planted-slot candidate for fixed `f`, `k`, `w`, and seeded adversary `evalA`. -/
private def slotCandFin (k w : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y seed : List Bool) (j : ℕ) : List Bool :=
  BitString.listRow w j (evalA (plantedEval k w f j y (seed.take (k * w))) (seed.drop (k * w)))

private def megaTrialFin (k w : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y seed : List Bool) : List Bool :=
  pickPreimageLen w f y ((List.range k).map (slotCandFin k w f evalA y seed))

private def runTrialsFin (k w t seedLen : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y allSeeds : List Bool) : List Bool :=
  pickPreimageLen w f y
    ((List.range t).map fun r =>
      megaTrialFin k w f evalA y (BitString.listRow seedLen r allSeeds))

private theorem slotCandFin_length (k w : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (y seed : List Bool) (j : ℕ) :
    (slotCandFin k w f evalA y seed j).length = w :=
  BitString.length_listRow ..

private theorem valid_megaTrialFin_of_slot {k w : ℕ} {f : List Bool → List Bool}
    {evalA : List Bool → List Bool → List Bool} {y seed : List Bool} {j : ℕ} (hj : j < k)
    (h : f (slotCandFin k w f evalA y seed j) = y) :
    (megaTrialFin k w f evalA y seed).length = w ∧ f (megaTrialFin k w f evalA y seed) = y :=
  valid_pickPreimageLen (List.mem_map_of_mem (List.mem_range.mpr hj))
    (slotCandFin_length ..) h

private theorem runTrialsFin_fail_imp_all_fail {k w t seedLen : ℕ} {f : List Bool → List Bool}
    {evalA : List Bool → List Bool → List Bool} {y allSeeds : List Bool}
    (hfail : (((runTrialsFin k w t seedLen f evalA y allSeeds).length == w) &&
      (f (runTrialsFin k w t seedLen f evalA y allSeeds) == y)) = false) :
    ((List.range t).all fun r =>
      !(((megaTrialFin k w f evalA y (BitString.listRow seedLen r allSeeds)).length == w) &&
        (f (megaTrialFin k w f evalA y (BitString.listRow seedLen r allSeeds)) == y))) = true := by
  rw [List.all_eq_true]
  intro r hr
  rw [Bool.not_eq_true']
  by_cases h : ((megaTrialFin k w f evalA y (BitString.listRow seedLen r allSeeds)).length == w) &&
      (f (megaTrialFin k w f evalA y (BitString.listRow seedLen r allSeeds)) == y)
  · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    have hmem : megaTrialFin k w f evalA y (BitString.listRow seedLen r allSeeds) ∈
        (List.range t).map (fun r' =>
          megaTrialFin k w f evalA y (BitString.listRow seedLen r' allSeeds)) :=
      List.mem_map.mpr ⟨r, hr, rfl⟩
    have hrun := valid_pickPreimageLen hmem h.1 h.2
    have htrue : (((runTrialsFin k w t seedLen f evalA y allSeeds).length == w) &&
        (f (runTrialsFin k w t seedLen f evalA y allSeeds) == y)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact hrun
    exact False.elim (Bool.false_ne_true (hfail.symm.trans htrue))
  · exact Bool.eq_false_iff.mpr h

private theorem slot_event_eq_planted_fin {k w B : ℕ} {f : List Bool → List Bool}
    {evalA : List Bool → List Bool → List Bool} (good : List Bool → Bool) {j : ℕ} (hj : j < k) :
    (((BitString.uniformList (k * w)).bind fun X =>
      (BitString.uniformList B).map fun coins =>
        !good (BitString.listRow w j X) &&
          (f (BitString.listRow w j (evalA (parEval k w f X) coins)) ==
            f (BitString.listRow w j X))) true) =
    (((BitString.uniformList w).bind fun x =>
      (BitString.uniformList (k * w + B)).map fun seed =>
        !good x && (f (slotCandFin k w f evalA (f x) seed j) == f x)) true) := by
  congr 1
  conv_lhs =>
    rw [← BitString.uniformList_replaceRow w k ⟨j, hj⟩, PMF.bind_bind]
  apply PMF.bind_congr_on_support
  intro x hx
  have hx_len : x.length = w := BitString.length_of_mem_support_uniformList hx
  rw [PMF.bind_map]
  simp only [Function.comp_def, PMF.map]
  rw [← BitString.uniformList_bind_split (k * w) B]
  simp only [BitString.listRow_replaceRow hx_len _ hj, ↓reduceIte,
    parEval_replaceRow k w f j hx_len, slotCandFin]

private noncomputable def goodInputFin (k w seedLen : ℕ) (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (c : ENNReal) (x : List Bool) : Bool := by
  classical
  exact decide (∃ j < k, c ≤
    ((BitString.uniformList seedLen).map fun seed =>
      f (slotCandFin k w f evalA (f x) seed j) == f x) true)

/-- Finite Yao bound part 1: parallel inversion probability is at most `Pr[good]^k + k * c`. -/
private theorem parEval_inversion_le_fin {k w B : ℕ} (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (c : ENNReal) :
    let good := goodInputFin k w (k * w + B) f evalA c
    (((BitString.uniformList (k * w)).bind fun X =>
      (BitString.uniformList B).map fun coins =>
        parEval k w f (evalA (parEval k w f X) coins) == parEval k w f X) true) ≤
      (((BitString.uniformList w).map good) true) ^ k + (k : ENNReal) * c := by
  classical
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList (k * w)).bind fun X =>
      (BitString.uniformList B).map fun coins => (X, coins)
  let E (p : List Bool × List Bool) : Bool :=
    parEval k w f (evalA (parEval k w f p.1) p.2) == parEval k w f p.1
  let E₀ (p : List Bool × List Bool) : Bool :=
    (List.range k).all fun j => good (BitString.listRow w j p.1)
  let F (j : ℕ) (p : List Bool × List Bool) : Bool :=
    !good (BitString.listRow w j p.1) &&
      (f (BitString.listRow w j (evalA (parEval k w f p.1) p.2)) == f (BitString.listRow w j p.1))
  have hjoint_map (G : List Bool × List Bool → Bool) :
      (joint.map G) true =
        ((BitString.uniformList (k * w)).bind fun X =>
          (BitString.uniformList B).map fun coins => G (X, coins)) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ p ∈ joint.support, E p = true →
      E₀ p = true ∨ ((List.range k).any fun j => F j p) = true := by
    rintro ⟨X, coins⟩ _ hE
    by_cases h0 : E₀ (X, coins) = true
    · exact Or.inl h0
    · right
      obtain ⟨j, hj_mem, hj_bad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr h0)
      rw [List.any_eq_true]
      refine ⟨j, hj_mem, ?_⟩
      have hrow_eq := parEval_eq_imp_row_eq (beq_iff_eq.mp hE) (List.mem_range.mp hj_mem)
      simp [F, Bool.eq_false_iff.mpr hj_bad, hrow_eq]
  have hle1 : (joint.map E) true ≤
      (joint.map E₀) true + ∑ j ∈ Finset.range k, (joint.map (F j)) true :=
    (PMF.map_true_le_add joint hsplit).trans
      (add_le_add_right (PMF.map_any_range_true_le_sum joint k F) _)
  have hE0_eq : (joint.map E₀) true = (((BitString.uniformList w).map good) true) ^ k := by
    rw [hjoint_map E₀]
    have hbind : ((BitString.uniformList (k * w)).bind fun X =>
        (BitString.uniformList B).map fun coins => E₀ (X, coins)) =
      (BitString.uniformList (k * w)).map fun X =>
        (List.range k).all fun j => good (BitString.listRow w j X) := by
      simp only [E₀, PMF.map, Function.comp_def, PMF.bind_const]
    rw [hbind, BitString.uniformList_all_listRow_true]
  have hF_le : ∀ j ∈ Finset.range k, (joint.map (F j)) true ≤ c := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    rw [hjoint_map (F j), slot_event_eq_planted_fin good hj_lt]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · simp [hgx]
    · have hgf : good x = false := Bool.eq_false_iff.mpr hgx
      simpa [hgf] using le_of_not_ge fun hlt =>
        decide_eq_false_iff_not.mp hgf ⟨j, hj_lt, hlt⟩
  have hsum_le : ∑ j ∈ Finset.range k, (joint.map (F j)) true ≤ (k : ENNReal) * c := by
    simpa using Finset.sum_le_sum hF_le
  rw [← hjoint_map E]
  exact hle1.trans (by rw [hE0_eq]; exact add_le_add_right hsum_le _)

/-- Finite Yao bound part 2: `Pr[good]` is bounded by the `t`-trial inverter plus `(1 - c)^t`. -/
private theorem good_prob_le_runTrials_fin {k w t seedLen : ℕ} (f : List Bool → List Bool)
    (evalA : List Bool → List Bool → List Bool) (c : ENNReal) :
    let good := goodInputFin k w seedLen f evalA c
    (((BitString.uniformList w).map good) true) ≤
      (((BitString.uniformList w).bind fun x =>
        (BitString.uniformList (t * seedLen)).map fun allSeeds =>
          ((runTrialsFin k w t seedLen f evalA (f x) allSeeds).length == w) &&
            (f (runTrialsFin k w t seedLen f evalA (f x) allSeeds) == f x)) true) +
        (1 - c) ^ t := by
  classical
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList w).bind fun x =>
      (BitString.uniformList (t * seedLen)).map fun allSeeds => (x, allSeeds)
  let G (p : List Bool × List Bool) : Bool := good p.1
  let S (p : List Bool × List Bool) : Bool :=
    ((runTrialsFin k w t seedLen f evalA (f p.1) p.2).length == w) &&
      (f (runTrialsFin k w t seedLen f evalA (f p.1) p.2) == f p.1)
  let R (p : List Bool × List Bool) : Bool := good p.1 && !(S p)
  have hjoint_map (H : List Bool × List Bool → Bool) :
      (joint.map H) true =
        ((BitString.uniformList w).bind fun x =>
          (BitString.uniformList (t * seedLen)).map fun allSeeds => H (x, allSeeds)) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ p ∈ joint.support, G p = true → S p = true ∨ R p = true := by
    rintro ⟨x, allSeeds⟩ _ hG
    by_cases hS : S (x, allSeeds) = true
    · exact Or.inl hS
    · right
      dsimp only [G, R] at hG ⊢
      rw [hG, Bool.eq_false_iff.mpr hS]
      rfl
  have hG_eq : (joint.map G) true = ((BitString.uniformList w).map good) true := by
    rw [hjoint_map G]
    simp only [G, PMF.map, Function.comp_def, PMF.bind_const]
  have hR_le : (joint.map R) true ≤ (1 - c) ^ t := by
    rw [hjoint_map R]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · obtain ⟨j, hj_lt, hj_c⟩ := of_decide_eq_true hgx
      let succSeed (seed : List Bool) : Bool :=
        ((megaTrialFin k w f evalA (f x) seed).length == w) &&
          (f (megaTrialFin k w f evalA (f x) seed) == f x)
      let failSeed (seed : List Bool) : Bool := !succSeed seed
      have hle_all :
          ((BitString.uniformList (t * seedLen)).map fun allSeeds => R (x, allSeeds)) true ≤
            ((BitString.uniformList (t * seedLen)).map fun allSeeds =>
              (List.range t).all fun r =>
                failSeed (BitString.listRow seedLen r allSeeds)) true := by
        refine PMF.map_true_mono _ fun allSeeds _ hR_true => ?_
        dsimp [R, S] at hR_true
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hR_true
        exact runTrialsFin_fail_imp_all_fail hR_true.2
      rw [BitString.uniformList_all_listRow_true] at hle_all
      refine hle_all.trans (pow_le_pow_left' ?_ t)
      have hsucc_ge : c ≤ ((BitString.uniformList seedLen).map succSeed) true := by
        refine hj_c.trans (PMF.map_true_mono _ fun seed _ hs => ?_)
        have hv := valid_megaTrialFin_of_slot hj_lt (beq_iff_eq.mp hs)
        dsimp only [succSeed]
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact hv
      rw [show failSeed = fun seed => !succSeed seed from rfl, PMF.map_not_true]
      exact tsub_le_tsub_left hsucc_ge 1
    · simp [R, Bool.eq_false_iff.mpr hgx]
  have h1 := PMF.map_true_le_add joint hsplit
  rw [hG_eq, hjoint_map S] at h1
  exact h1.trans (add_le_add_right hR_le _)

/-! ### Polynomial-time certificates for parameterized Yao combinators -/

private theorem computable_parEval {α : Type} {input : α ↪ List Bool}
    {k w : α → ℕ} {f : α → List Bool → List Bool} {X : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hX : ComputableInPolyTime X input encBits) :
    ComputableInPolyTime (fun a => parEval (k a) (w a) (f a) (X a)) input encBits := by
  have hlist : ComputableInPolyTime
      (fun a => (List.range (k a)).map fun j => f a (BitString.listRow (w a) j (X a)))
      input (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary) (ComputableInPolyTime.range.comp hk)
    have hfst := ComputableInPolyTime.fst input encUnary
    have hsnd := ComputableInPolyTime.snd input encUnary
    have hrow := ComputableInPolyTime.bitsRowWithInput (hw.comp hfst) hsnd (hX.comp hfst)
    exact hf.comp (hfst.prod hrow)
  exact hlist.of_enc_eq fun a => by simp [parEval, encBits_apply]

private theorem computable_plantedEval {α : Type} {input : α ↪ List Bool}
    {k w j : α → ℕ} {f : α → List Bool → List Bool} {y Z : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hZ : ComputableInPolyTime Z input encBits) :
    ComputableInPolyTime (fun a => plantedEval (k a) (w a) (f a) (j a) (y a) (Z a))
      input encBits := by
  have hlist : ComputableInPolyTime
      (fun a => (List.range (k a)).map fun i =>
        if i = j a then y a else f a (BitString.listRow (w a) i (Z a)))
      input (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary) (ComputableInPolyTime.range.comp hk)
    have hfst := ComputableInPolyTime.fst input encUnary
    have hsnd := ComputableInPolyTime.snd input encUnary
    have hrow := ComputableInPolyTime.bitsRowWithInput (hw.comp hfst) hsnd (hZ.comp hfst)
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_beq' hsnd (hj.comp hfst))
      (hy.comp hfst) (hf.comp (hfst.prod hrow))
  exact hlist.of_enc_eq fun a => by simp [plantedEval, encBits_apply]

private theorem computable_pickPreimageLen {α : Type} {input : α ↪ List Bool}
    {w : α → ℕ} {f : α → List Bool → List Bool} {y : α → List Bool}
    {cands : α → List (List Bool)}
    (hw : ComputableInPolyTime w input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hcands : ComputableInPolyTime cands input (encList encBits)) :
    ComputableInPolyTime (fun a => pickPreimageLen (w a) (f a) (y a) (cands a)) input encBits := by
  unfold pickPreimageLen
  have hfilt : ComputableInPolyTime
      (fun a => (cands a).filter fun z => (z.length == w a) && (f a z == y a))
      input (encList encBits) := by
    apply ComputableInPolyTime.filterWithInput hcands
    have hfst := ComputableInPolyTime.fst input encBits
    have hsnd := ComputableInPolyTime.snd input encBits
    have hlen : ComputableInPolyTime (fun p : α × List Bool => p.2.length == w p.1)
        (encPair input encBits) encBool :=
      ComputableInPolyTime.unary_beq'
        ((ComputableInPolyTime.length encBool).comp hsnd) (hw.comp hfst)
    have hval : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2 == y p.1)
        (encPair input encBits) encBool :=
      ComputableInPolyTime.beq hf (hy.comp hfst)
    exact (ComputableInPolyTime.bool_and).comp (hlen.prod hval)
  exact (ComputableInPolyTime.headD (encA := encBits) []).comp hfilt

private theorem computable_slotCandFin {α : Type} {input : α ↪ List Bool}
    {k w j : α → ℕ} {f : α → List Bool → List Bool}
    {evalA : α → List Bool → List Bool → List Bool} {y seed : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hevalA : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => evalA p.1.1 p.1.2 p.2)
      (encPair (encPair input encBits) encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => slotCandFin (k a) (w a) (f a) (evalA a) (y a) (seed a) (j a))
      input encBits := by
  unfold slotCandFin
  have hkw : ComputableInPolyTime (fun a => k a * w a) input encUnary :=
    ComputableInPolyTime.unary_mul' hk hw
  have hZ := ComputableInPolyTime.bitsTakeWithInput hseed hkw
  have hcoins := ComputableInPolyTime.bitsDropWithInput hseed hkw
  have hplant := computable_plantedEval hk hw hj hf hy hZ
  have hout := hevalA.comp ((ComputableInPolyTime.id'.prod hplant).prod hcoins)
  exact ComputableInPolyTime.bitsRowWithInput hw hj hout

private theorem computable_megaTrialFin {α : Type} {input : α ↪ List Bool}
    {k w : α → ℕ} {f : α → List Bool → List Bool}
    {evalA : α → List Bool → List Bool → List Bool} {y seed : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hevalA : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => evalA p.1.1 p.1.2 p.2)
      (encPair (encPair input encBits) encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => megaTrialFin (k a) (w a) (f a) (evalA a) (y a) (seed a))
      input encBits := by
  unfold megaTrialFin
  apply computable_pickPreimageLen hw hf hy
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (ComputableInPolyTime.range.comp hk)
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  have hf' : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => f p.1.1 p.2)
      (encPair (encPair input encUnary) encBits) encBits :=
    hf.comp ((hfst.comp (.fst _ _)).prod (.snd _ _))
  have hevalA' : ComputableInPolyTime
      (fun p : ((α × ℕ) × List Bool) × List Bool => evalA p.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair input encUnary) encBits) encBits) encBits :=
    hevalA.comp (((hfst.comp (.fst _ _)).comp (.fst _ _) |>.prod
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _))).prod (.snd _ _))
  exact computable_slotCandFin (hk.comp hfst) (hw.comp hfst) hsnd hf' hevalA'
    (hy.comp hfst) (hseed.comp hfst)

private theorem computable_runTrialsFin {α : Type} {input : α ↪ List Bool}
    {k w t seedLen : α → ℕ} {f : α → List Bool → List Bool}
    {evalA : α → List Bool → List Bool → List Bool} {y allSeeds : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hseedLen : ComputableInPolyTime seedLen input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hevalA : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => evalA p.1.1 p.1.2 p.2)
      (encPair (encPair input encBits) encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hallSeeds : ComputableInPolyTime allSeeds input encBits) :
    ComputableInPolyTime
      (fun a => runTrialsFin (k a) (w a) (t a) (seedLen a) (f a) (evalA a) (y a) (allSeeds a))
      input encBits := by
  unfold runTrialsFin
  apply computable_pickPreimageLen hw hf hy
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (ComputableInPolyTime.range.comp ht)
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  have hf' : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => f p.1.1 p.2)
      (encPair (encPair input encUnary) encBits) encBits :=
    hf.comp ((hfst.comp (.fst _ _)).prod (.snd _ _))
  have hevalA' : ComputableInPolyTime
      (fun p : ((α × ℕ) × List Bool) × List Bool => evalA p.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair input encUnary) encBits) encBits) encBits :=
    hevalA.comp (((hfst.comp (.fst _ _)).comp (.fst _ _) |>.prod
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _))).prod (.snd _ _))
  have hrow := ComputableInPolyTime.bitsRowWithInput (hseedLen.comp hfst) hsnd (hallSeeds.comp hfst)
  exact computable_megaTrialFin (hk.comp hfst) (hw.comp hfst) hf' hevalA' (hy.comp hfst) hrow

/-! ### Strictly increasing polynomial schedule helper -/

/-- Strictly increasing polynomial schedule `polySched C D n = C * (n + 1) ^ D + n + 1`. -/
private def polySched (C D n : ℕ) : ℕ :=
  C * (n + 1) ^ D + n + 1

private theorem polySched_ge_succ (C D n : ℕ) : n + 1 ≤ polySched C D n := by
  dsimp only [polySched]; omega

private theorem polySched_strictMono (C D : ℕ) : StrictMono (polySched C D) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  dsimp only [polySched]
  have hpow : (n + 1) ^ D ≤ (n + 1 + 1) ^ D := Nat.pow_le_pow_left (by omega) D
  have hmul : C * (n + 1) ^ D ≤ C * (n + 1 + 1) ^ D := Nat.mul_le_mul_left C hpow
  omega

private theorem computable_polySched (C D : ℕ) :
    ComputableInPolyTime (polySched C D) encUnary encUnary := by
  unfold polySched; polytime

private theorem polynomiallyBounded_of_le {f g : ℕ → ℕ}
    (hg : PolynomiallyBounded g) (hle : ∀ n, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp hg
  exact polynomiallyBounded_iff_le.mpr ⟨C, D, fun n => (hle n).trans (hC n)⟩

/-- Prefix projection from `uniformList m` to `uniformList r` when `r ≤ m`. -/
private theorem uniformList_map_take {r m : ℕ} (hrm : r ≤ m) :
    (BitString.uniformList m).map (List.take r) = BitString.uniformList r := by
  have hm : m = r + (m - r) := by omega
  conv_lhs => rw [hm]
  have h := BitString.uniformList_bind_split r (m - r) (fun front _ => PMF.pure front)
  simpa only [PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure] using h

/-- For a padded function `X ↦ parEval k w f (X.take (k * w))` on `m ≥ k * w` bits, any inverter
`A` at length `m` yields a seeded inverter for `parEval k w f` on `k * w` bits with at least as
large inversion probability. -/
private theorem invProb_padded_le_parEval {m k w B : ℕ} (hm : k * w ≤ m)
    (f : List Bool → List Bool) (evalA : List Bool → List Bool → List Bool)
    (Adist : List Bool → PMF (List Bool))
    (hrealize : ∀ Y, (∃ X : List Bool, X.length = k * w ∧ Y = parEval k w f X) →
      Adist Y = (BitString.uniformList B).map (evalA Y)) :
    (((BitString.uniformList m).bind fun X =>
      (Adist (parEval k w f (X.take (k * w)))).map fun X' =>
        decide (X'.length = m ∧
          parEval k w f (X'.take (k * w)) = parEval k w f (X.take (k * w)))) true) ≤
    (((BitString.uniformList (k * w)).bind fun X =>
      (BitString.uniformList B).map fun coins =>
        parEval k w f ((evalA (parEval k w f X) coins).take (k * w)) == parEval k w f X) true) := by
  have h1 : ((BitString.uniformList m).bind fun X =>
        (Adist (parEval k w f (X.take (k * w)))).map fun X' =>
          decide (X'.length = m ∧
            parEval k w f (X'.take (k * w)) = parEval k w f (X.take (k * w)))) true ≤
      ((BitString.uniformList m).bind fun X =>
        (Adist (parEval k w f (X.take (k * w)))).map fun X' =>
          parEval k w f (X'.take (k * w)) == parEval k w f (X.take (k * w))) true := by
    refine PMF.bind_apply_mono_on_support _ true fun X _ => ?_
    refine PMF.map_true_mono _ fun X' _ h => ?_
    rw [decide_eq_true_eq] at h
    exact beq_iff_eq.mpr h.2
  refine h1.trans_eq ?_
  have hproj : ((BitString.uniformList m).bind fun X =>
        (Adist (parEval k w f (X.take (k * w)))).map fun X' =>
          parEval k w f (X'.take (k * w)) == parEval k w f (X.take (k * w))) =
      ((BitString.uniformList (k * w)).bind fun X =>
        (Adist (parEval k w f X)).map fun X' =>
          parEval k w f (X'.take (k * w)) == parEval k w f X) := by
    rw [← uniformList_map_take hm, PMF.bind_map]
    rfl
  rw [hproj]
  congr 1
  apply PMF.bind_congr_on_support
  intro X hX
  have hlenX : X.length = k * w := BitString.length_of_mem_support_uniformList hX
  rw [hrealize (parEval k w f X) ⟨X, hlenX, rfl⟩, PMF.map_comp]
  rfl

/-! ### Theorem 1: Non-uniform Yao amplification on arbitrary polynomial schedules -/

/-- **Non-uniform Yao Amplification (schedule-indexed)**: any non-uniform weak OWF family on
a polynomial-time input-length schedule `inLen n` with polynomial-time failure denominator `q n`
implies the existence of a strong non-uniform OWF (`OWFExists`). -/
theorem owfExists_of_familyWeakOWF {inLen q : ℕ → ℕ}
    (hInLen : ComputableInPolyTime inLen encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hq_pos : ∀ n, 0 < q n)
    (fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits)
    (hweak : ∀ A : NonuniformAlgorithm, ∀ᶠ n in atTop,
      (((BitString.uniformList (inLen n)).bind fun x =>
        (A.dist n (fn.run n x)).map fun x' =>
          decide (x'.length = inLen n ∧ fn.run n x' = fn.run n x)) true).toReal ≤
        1 - 1 / (q n : ℝ)) :
    OWFExists := by
  classical
  let k : ℕ → ℕ := fun n => 2 * q n * (n + 1)
  have hk_poly : ComputableInPolyTime k encUnary encUnary := by
    dsimp only [k]; polytime
  obtain ⟨Ck, Dk, hCk⟩ := polynomiallyBounded_iff_le.mp
    (ComputableInPolyTime.unary_mul' hk_poly hInLen).polynomiallyBounded
  let sched : ℕ → ℕ := polySched Ck Dk
  have hsched_poly : ComputableInPolyTime sched encUnary encUnary := computable_polySched Ck Dk
  have hsched_ge : ∀ n, k n * inLen n ≤ sched n := fun n =>
    (hCk n).trans (by dsimp only [sched, polySched]; omega)
  have hsched_succ : ∀ n, n + 1 ≤ sched n := polySched_ge_succ Ck Dk
  -- Parameter recovery `n(m) = GeneratorReindex.parameter sched m`.
  let param : ℕ → ℕ := GeneratorReindex.parameter sched
  have hparam_poly : ComputableInPolyTime param encUnary encUnary :=
    GeneratorReindex.isPolyTime_parameter hsched_poly .id'
  have hparam_le : ∀ m, param m ≤ m := GeneratorReindex.parameter_le sched
  have hparam_tendsto : Tendsto param atTop atTop := GeneratorReindex.parameter_tendsto sched
  -- Construct the amplified non-uniform OWF `F`:
  -- At length `m`, advice is `fn.advice (param m)` and evaluation computes `parEval` on the prefix.
  let F_eval : (ℕ × List Bool) × List Bool → List Bool := fun ((m, adv), X) =>
    let n := param m
    parEval (k n) (inLen n) (fun x => fn.eval ((n, adv), x)) (X.take (k n * inLen n))
  have hF_poly : ComputableInPolyTime F_eval
      (encPair (encPair encUnary encBits) encBits) encBits := by
    dsimp only [F_eval]
    have hfst := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hm : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp hfst
    have hadv : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2)
        (encPair (encPair encUnary encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp hfst
    have hn := hparam_poly.comp hm
    have hfn_step : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
          fn.eval ((param p.1.1.1, p.1.1.2), p.2))
        (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits :=
      fn.polyTime.comp
        (((hn.comp (.fst _ _)).prod (hadv.comp (.fst _ _))).prod (.snd _ _))
    have hkw := ComputableInPolyTime.unary_mul' (hk_poly.comp hn) (hInLen.comp hn)
    have htake := ComputableInPolyTime.bitsTakeWithInput hsnd hkw
    exact computable_parEval (hk_poly.comp hn) (hInLen.comp hn) hfn_step htake
  have hF_advPoly : PolynomiallyBounded (fun m => (fn.advice (param m)).length) := by
    obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp fn.advicePoly
    refine polynomiallyBounded_iff_le.mpr ⟨C, D, fun m => ?_⟩
    exact (hC (param m)).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hparam_le m) 1) D))
  let F_fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits :=
    ⟨F_eval, fun m => fn.advice (param m), hF_poly, hF_advPoly⟩
  -- Prove `F_fn` is a strong non-uniform OWF!
  refine ⟨⟨F_fn, fun A => ?_⟩⟩
  refine negligible_of_eventually_le_inv_pow fun deg => ?_
  -- Bounding polynomials for coin budgets and `m` in terms of `n = param m`.
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := A.ppt.exists_total_seeded_evaluator
  obtain ⟨cFn, dFn, hFn_len⟩ := fn.polyTime.polyBounded_length.exists_le
  obtain ⟨Ca, Da, hCa⟩ := polynomiallyBounded_iff_le.mp fn.advicePoly
  obtain ⟨Caa, Daa, hCaa⟩ := polynomiallyBounded_iff_le.mp A.advicePoly
  obtain ⟨Cs, Ds, hCs⟩ := polynomiallyBounded_iff_le.mp hsched_poly.polynomiallyBounded
  -- For `m` with `param m = n`, we have `m < sched (n + 1) ≤ mMax n`.
  let mMax : ℕ → ℕ := fun n => Cs * (n + 2) ^ Ds
  have hm_lt_mMax : ∀ m, m < mMax (param m) := fun m => by
    have h1 : m < sched (param m + 1) := GeneratorReindex.lt_length_succ_parameter hsched_succ m
    have h2 : sched (param m + 1) ≤ Cs * (param m + 2) ^ Ds := hCs (param m + 1)
    exact lt_of_lt_of_le h1 h2
  -- Target inverse polynomial in `n`: `p_n := (mMax n + 1) ^ (deg + 1)` dominates
  -- `(m + 1) ^ (deg + 1)`.
  let pN : ℕ → ℕ := fun n => (mMax n + 1) ^ (deg + 1)
  have hpN_pos : ∀ n, 0 < pN n := fun n => by dsimp only [pN]; positivity
  -- Output-length upper bound for `parEval (k n) (inLen n) (fn.run n) X`.
  let yBound : ℕ → ℕ := fun n =>
    k n * (2 * (cFn * (2 * (2 * n + 1 + Ca * (n + 1) ^ Da) + 1 + inLen n + 1) ^ dFn) + 1)
  have hyBound_le : ∀ n (X : List Bool),
      (parEval (k n) (inLen n) (fn.run n) X).length ≤ yBound n := by
    intro n X
    unfold parEval
    have hlen_each : ∀ y ∈ (List.range (k n)).map
          (fun j => fn.run n (BitString.listRow (inLen n) j X)),
        (encBits y).length ≤
          cFn * (2 * (2 * n + 1 + Ca * (n + 1) ^ Da) + 1 + inLen n + 1) ^ dFn := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      have h1 := hFn_len ((n, fn.advice n), BitString.listRow (inLen n) j X)
      simp only [encBits_apply, length_encPair, encUnary_apply, List.length_replicate,
        BitString.length_listRow] at h1 ⊢
      have ha := hCa n
      exact h1.trans (Nat.mul_le_mul_left cFn (Nat.pow_le_pow_left (by omega) dFn))
    have h2 := length_encList_le encBits
      ((List.range (k n)).map fun j => fn.run n (BitString.listRow (inLen n) j X)) hlen_each
    simpa only [List.length_map, List.length_range, yBound] using h2
  -- Coin budget `B n` valid for `A` on ALL `m < mMax n` and ALL `parEval` images at `n`.
  let B : ℕ → ℕ := fun n =>
    cA * (2 * (2 * mMax n + 1 + Caa * (mMax n + 1) ^ Daa) + 1 + yBound n + 1) ^ dA
  have hB_ge : ∀ m (X : List Bool),
      cA * ((encPair (encPair encUnary encBits) encBits
        ((m, A.advice m),
          parEval (k (param m)) (inLen (param m)) (fn.run (param m)) X)).length + 1) ^ dA ≤
      B (param m) := by
    intro m X
    dsimp only [B]
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have hm_le : m ≤ mMax (param m) := (hm_lt_mMax m).le
    have haA : (A.advice m).length ≤ Caa * (mMax (param m) + 1) ^ Daa :=
      (hCaa m).trans (Nat.mul_le_mul_left Caa (Nat.pow_le_pow_left (by omega) Daa))
    have hy := hyBound_le (param m) X
    exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA)
  -- For each `n`, pick the worst-case `m_star n ∈ Fin (mMax n)` (with `param m = n` if any exists,
  -- maximizing `A`'s inversion probability on `F_fn`!).
  let famProbAt (m : ℕ) : ℝ :=
    (((BitString.uniformList m).bind fun X =>
      (A.dist m (F_fn.run m X)).map fun X' =>
        decide (X'.length = m ∧ F_fn.run m X' = F_fn.run m X)) true).toReal
  let mStar' (n : ℕ) : ℕ :=
    let S := (Finset.range (mMax n)).filter fun m' => sched 0 ≤ m' ∧ param m' = n
    if hS : S.Nonempty then (Finset.exists_max_image S famProbAt hS).choose else sched n
  have hmStar'_spec : ∀ m, sched 0 ≤ m →
      famProbAt m ≤ famProbAt (mStar' (param m)) ∧
      param (mStar' (param m)) = param m ∧
      sched (param m) ≤ mStar' (param m) ∧
      mStar' (param m) < mMax (param m) := by
    intro m hm0
    set n := param m
    let S := (Finset.range (mMax n)).filter fun m' => sched 0 ≤ m' ∧ param m' = n
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hm_lt_mMax m), hm0, rfl⟩
    have hS : S.Nonempty := ⟨m, hm_mem⟩
    have hms_eq : mStar' n = (Finset.exists_max_image S famProbAt hS).choose := by
      dsimp only [mStar']
      exact dite_eq_left hS
    have hspec := (Finset.exists_max_image S famProbAt hS).choose_spec
    rw [← hms_eq] at hspec
    have hmem := Finset.mem_filter.mp hspec.1
    refine ⟨hspec.2 m hm_mem, hmem.2.2, ?_, Finset.mem_range.mp hmem.1⟩
    have hfit : sched (param (mStar' n)) ≤ mStar' n := GeneratorReindex.parameter_fits hmem.2.1
    rwa [hmem.2.2] at hfit
  have hmStar'_lt : ∀ n, mStar' n < mMax n := by
    intro n
    dsimp only [mStar']
    split_ifs with hS
    · exact Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.exists_max_image _ famProbAt hS).choose_spec.1).1
    · have hp : param (sched n) = n :=
        GeneratorReindex.parameter_apply_of_strictMono (polySched_strictMono Ck Dk) n
      simpa only [hp] using hm_lt_mMax (sched n)
  -- Build the non-uniform PPT inverter `B_inv` for `fn` at parameter `n`!
  let seedLen : ℕ → ℕ := fun n => k n * inLen n + B n
  let t : ℕ → ℕ := fun n => 4 * q n * (k n * pN n)
  -- Advice for `B_inv` at parameter `n`: `(fn.advice n, (mStar' n, A.advice (mStar' n)))`.
  let encBAdv : (List Bool × (ℕ × List Bool)) ↪ List Bool :=
    encPair encBits (encPair encUnary encBits)
  let bAdv (n : ℕ) : List Bool := encBAdv (fn.advice n, (mStar' n, A.advice (mStar' n)))
  have hbAdv_poly : PolynomiallyBounded (fun n => (bAdv n).length) := by
    have h1 : ∀ n, (bAdv n).length ≤
        2 * (Ca * (n + 1) ^ Da) + 1 + (2 * mMax n + 1 + Caa * (mMax n + 1) ^ Daa) := by
      intro n
      simp only [bAdv, encBAdv, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply]
      have ha1 := hCa n
      have hm1 := (hmStar'_lt n).le
      have ha2 : (A.advice (mStar' n)).length ≤ Caa * (mMax n + 1) ^ Daa :=
        (hCaa (mStar' n)).trans (Nat.mul_le_mul_left Caa (Nat.pow_le_pow_left (by omega) Daa))
      omega
    have hmMax_poly : PolynomiallyBounded mMax := by
      dsimp only [mMax]
      exact (PolynomiallyBounded.const Cs).mul ((PolynomiallyBounded.id.add (.const 2)).pow Ds)
    have hrhs_poly : PolynomiallyBounded (fun n =>
        2 * (Ca * (n + 1) ^ Da) + 1 + (2 * mMax n + 1 + Caa * (mMax n + 1) ^ Daa)) :=
      (((PolynomiallyBounded.const 2).mul ((PolynomiallyBounded.const Ca).mul
        ((PolynomiallyBounded.id.add (.const 1)).pow Da))).add (.const 1)).add
        ((((PolynomiallyBounded.const 2).mul hmMax_poly).add (.const 1)).add
          ((PolynomiallyBounded.const Caa).mul ((hmMax_poly.add (.const 1)).pow Daa)))
    exact polynomiallyBounded_of_le hrhs_poly h1
  -- Decode `bAdv` via a `Decoder` (or define `B_inv` via `Decoder.decode`!).
  -- Even simpler: `encBAdv` has a polynomial-time decoder via `Decoder.ofPair`!
  let decBAdv : Decoder encBAdv :=
    Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bits)
  let evalB_core (inp : ((ℕ × List Bool) × List Bool)) (allSeeds : List Bool) : List Bool :=
    let n := inp.1.1
    let dec := decBAdv.decode inp.1.2
    let fnAdv := dec.1
    let mA := dec.2.1
    let aAdv := dec.2.2
    let y := inp.2
    runTrialsFin (k n) (inLen n) (t n) (seedLen n)
      (fun x => fn.eval ((n, fnAdv), x))
      (fun Y coins => (evalA ((mA, aAdv), Y) coins).take (k n * inLen n))
      y allSeeds
  have hmMax_comp : ComputableInPolyTime mMax encUnary encUnary := by dsimp only [mMax]; polytime
  have hpN_comp : ComputableInPolyTime pN encUnary encUnary := by dsimp only [pN]; polytime
  have hyBound_comp : ComputableInPolyTime yBound encUnary encUnary := by
    dsimp only [yBound]; polytime
  have hB_comp : ComputableInPolyTime B encUnary encUnary := by dsimp only [B]; polytime
  have hseedLen_comp : ComputableInPolyTime seedLen encUnary encUnary := by
    dsimp only [seedLen]; polytime
  have ht_comp : ComputableInPolyTime t encUnary encUnary := by dsimp only [t]; polytime
  have hevalB_comp : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      evalB_core p.1 p.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits := by
    dsimp only [evalB_core]
    let encIn := encPair (encPair (encPair encUnary encBits) encBits) encBits
    have hfst := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encBits) encBits
    have hn : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.1.1)
        encIn encUnary :=
      ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)).comp hfst
    have hdec : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => decBAdv.decode p.1.1.2)
        encIn encBAdv :=
      decBAdv.computableInPolyTime.comp
        (((ComputableInPolyTime.snd encUnary encBits).comp (.fst _ _)).comp hfst)
    have hfnAdv : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => (decBAdv.decode p.1.1.2).1)
        encIn encBits := (ComputableInPolyTime.fst _ _).comp hdec
    have hmA : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => (decBAdv.decode p.1.1.2).2.1)
        encIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have haAdv : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => (decBAdv.decode p.1.1.2).2.2)
        encIn encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hy : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.2)
        encIn encBits := (ComputableInPolyTime.snd _ _).comp hfst
    have hf_step : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          fn.eval ((q.1.1.1.1, (decBAdv.decode q.1.1.1.2).1), q.2))
        (encPair encIn encBits) encBits :=
      fn.polyTime.comp (((hn.comp (.fst _ _)).prod (hfnAdv.comp (.fst _ _))).prod (.snd _ _))
    have hevalA_step : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
          (evalA (((decBAdv.decode q.1.1.1.1.2).2.1, (decBAdv.decode q.1.1.1.1.2).2.2), q.1.2)
            q.2).take (k q.1.1.1.1.1 * inLen q.1.1.1.1.1))
        (encPair (encPair encIn encBits) encBits) encBits := by
      have houter := ComputableInPolyTime.fst (encPair encIn encBits) encBits
      have hq1 := (ComputableInPolyTime.fst encIn encBits).comp houter
      have hqY := (ComputableInPolyTime.snd encIn encBits).comp houter
      have hqC := ComputableInPolyTime.snd (encPair encIn encBits) encBits
      have hcall := hevalA.comp ((((hmA.comp hq1).prod (haAdv.comp hq1)).prod hqY).prod hqC)
      have hkw := ComputableInPolyTime.unary_mul' ((hk_poly.comp hn).comp hq1)
        ((hInLen.comp hn).comp hq1)
      exact ComputableInPolyTime.bitsTakeWithInput hcall hkw
    exact computable_runTrialsFin (hk_poly.comp hn) (hInLen.comp hn) (ht_comp.comp hn)
      (hseedLen_comp.comp hn) hf_step hevalA_step hy hsnd
  let B_alg : NonuniformAlgorithm :=
    { prog := fun inp => evalB_core inp <$> BitString.sampleList (t inp.1.1 * seedLen inp.1.1)
      advice := bAdv
      ppt := by
        have hlen : ComputableInPolyTime
            (fun inp : (ℕ × List Bool) × List Bool => t inp.1.1 * seedLen inp.1.1)
            (encPair (encPair encUnary encBits) encBits) encUnary :=
          ComputableInPolyTime.unary_mul'
            (ht_comp.comp ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)))
            (hseedLen_comp.comp ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)))
        exact IsPPTOn.map_with hlen.sampleList hevalB_comp
      advicePoly := hbAdv_poly }
  -- Apply weak OWF hardness to `B_alg`, plus geometric decay `(1/2)^n ≤ 1 / pN n`.
  have hB_weak := hweak B_alg
  have hgeom : ∀ᶠ n in atTop, ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (pN n : ℝ) := by
    have hpN_poly : PolynomiallyBounded pN := by
      dsimp only [pN, mMax]
      exact (((PolynomiallyBounded.const Cs).mul
        ((PolynomiallyBounded.id.add (.const 2)).pow Ds)).add (.const 1)).pow (deg + 1)
    exact (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).eventually_le_inv_polynomial
      hpN_poly hpN_pos
  have hcomb : ∀ᶠ n in atTop,
      (((BitString.uniformList (inLen n)).bind fun x =>
        (B_alg.dist n (fn.run n x)).map fun x' =>
          decide (x'.length = inLen n ∧ fn.run n x' = fn.run n x)) true).toReal ≤
        1 - 1 / (q n : ℝ) ∧
      ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (pN n : ℝ) :=
    hB_weak.and hgeom
  filter_upwards [hparam_tendsto.eventually hcomb, eventually_ge_atTop (sched 0)] with m hnm hm0
  set n := param m
  obtain ⟨hweak_n, hgeom_n⟩ := hnm
  obtain ⟨hfam_le, hparam_ms, hsched_ms, hms_lt⟩ := hmStar'_spec m hm0
  set ms := mStar' n
  -- Bound `famProbAt ms ≤ 1 / pN n ≤ 1 / (m + 1)^(deg + 1)`.
  let evalA_n (Y coins : List Bool) : List Bool :=
    (evalA ((ms, A.advice ms), Y) coins).take (k n * inLen n)
  have hrealize_ms : ∀ Y,
      (∃ X : List Bool, X.length = k n * inLen n ∧ Y = parEval (k n) (inLen n) (fn.run n) X) →
      A.dist ms Y = (BitString.uniformList (B n)).map (evalA ((ms, A.advice ms), Y)) := by
    rintro Y ⟨X, _, rfl⟩
    rw [NonuniformPPT.dist_eq_eval]
    have hbudget := hB_ge ms X
    rw [hparam_ms] at hbudget
    exact hlawA ((ms, A.advice ms), parEval (k n) (inLen n) (fn.run n) X) (B n) hbudget
  have hfam_ms_le :
      (((BitString.uniformList ms).bind fun X =>
        (A.dist ms (F_fn.run ms X)).map fun X' =>
          decide (X'.length = ms ∧ F_fn.run ms X' = F_fn.run ms X)) true) ≤
      (((BitString.uniformList (k n * inLen n)).bind fun X =>
        (BitString.uniformList (B n)).map fun coins =>
          parEval (k n) (inLen n) (fn.run n)
              (evalA_n (parEval (k n) (inLen n) (fn.run n) X) coins) ==
            parEval (k n) (inLen n) (fn.run n) X) true) := by
    have hF_run_ms : ∀ X : List Bool,
        F_fn.run ms X = parEval (k n) (inLen n) (fn.run n) (X.take (k n * inLen n)) := by
      intro X
      simp only [F_fn, NonuniformPolyTime.run_eq_eval, F_eval, hparam_ms]
      rfl
    simp_rw [hF_run_ms]
    exact invProb_padded_le_parEval ((hsched_ge n).trans hsched_ms) (fn.run n)
      (fun Y coins => evalA ((ms, A.advice ms), Y) coins) (A.dist ms) hrealize_ms
  let c : ENNReal := ENNReal.ofReal (1 / (2 * ((k n * pN n : ℕ) : ℝ)))
  have hpar_le := parEval_inversion_le_fin (k := k n) (w := inLen n) (B := B n) (fn.run n) evalA_n c
  have hgood_le := good_prob_le_runTrials_fin (k := k n) (w := inLen n) (t := t n)
    (seedLen := seedLen n) (fn.run n) evalA_n c
  have hB_dist_eq :
      (((BitString.uniformList (inLen n)).bind fun x =>
        (B_alg.dist n (fn.run n x)).map fun x' =>
          decide (x'.length = inLen n ∧ fn.run n x' = fn.run n x)) true) =
      (((BitString.uniformList (inLen n)).bind fun x =>
        (BitString.uniformList (t n * seedLen n)).map fun allSeeds =>
          ((runTrialsFin (k n) (inLen n) (t n) (seedLen n)
              (fn.run n) evalA_n (fn.run n x) allSeeds).length == inLen n) &&
            (fn.run n (runTrialsFin (k n) (inLen n) (t n) (seedLen n)
              (fn.run n) evalA_n (fn.run n x) allSeeds) == fn.run n x)) true) := by
    congr 1
    apply PMF.bind_congr_on_support
    intro x _
    simp only [B_alg, NonuniformPPT.dist_eq_eval, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.map_comp, Function.comp_def, evalB_core, bAdv,
      decBAdv.decode_enc, evalA_n, ms]
    congr 1
    funext allSeeds
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    rfl
  rw [← hB_dist_eq] at hgood_le
  have hbound_ms := yao_amplification_real_bound (n := n) (q := q n) (p := pN n)
    (hq_pos n) (hpN_pos n)
    ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    (hfam_ms_le.trans hpar_le) hgood_le hweak_n hgeom_n
  have hpN_le : 1 / (pN n : ℝ) ≤ 1 / (((m + 1) ^ (deg + 1) : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hmlt : m < mMax n := hm_lt_mMax m
    exact_mod_cast Nat.pow_le_pow_left (by omega) (deg + 1)
  have hm_eq : (((BitString.uniformList m).bind fun X =>
        (A.dist m (F_fn.run m X)).map fun X' =>
          decide (X'.length = m ∧ F_fn.run m X' = F_fn.run m X)) true |>.toNNReal : ℝ) =
      famProbAt m := rfl
  rw [hm_eq]
  exact hfam_le.trans (hbound_ms.trans hpN_le)

/-- **Non-uniform Yao Amplification**: every `NonuniformWeakOWF` implies `OWFExists`. -/
theorem owfExists_of_weakOWF (W : NonuniformWeakOWF) : OWFExists :=
  owfExists_of_familyWeakOWF
    (inLen := id) (q := fun n => W.poly.eval n)
    .id' (ComputableInPolyTime.unary_eval W.poly) W.poly_pos W.fn W.weakHard

/-! ### Theorem 2: Auxiliary-input Yao amplification -/

/-- **Auxiliary-Input Yao Amplification (schedule-indexed)**: given a uniform polynomial-time
indexed family `eval ((n, z), x)` on input length `inLen n` and a family of valid auxiliary-input
sets `S n` (nonempty for large `n`, lengths `≤ auxBound n`) such that no non-uniform PPT inverter
succeeds with probability `> 1 - 1 / q n` uniformly across all `z ∈ S n` for infinitely many `n`,
there exists a strong auxiliary-input OWF (`AuxInputOWFExists`). -/
theorem auxInputOWFExists_of_familyWeakAuxInput {inLen q auxBound : ℕ → ℕ}
    (hInLen : ComputableInPolyTime inLen encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hq_pos : ∀ n, 0 < q n)
    (hAuxBound : ComputableInPolyTime auxBound encUnary encUnary)
    {eval : (ℕ × List Bool) × List Bool → List Bool}
    (heval : ComputableInPolyTime eval (encPair (encPair encUnary encBits) encBits) encBits)
    (S : ℕ → Set (List Bool))
    (hS_len : ∀ n, ∀ z ∈ S n, z.length ≤ auxBound n)
    (hS_nonempty : ∀ᶠ n in atTop, (S n).Nonempty)
    (hweak : ∀ B : NonuniformPPT (List Bool × List Bool) (List Bool)
        (encPair encBits encBits) encBits,
      ∀ᶠ n in atTop, ∃ z ∈ S n,
        (((BitString.uniformList (inLen n)).bind fun x =>
          (B.dist n (z, eval ((n, z), x))).map fun x' =>
            decide (x'.length = inLen n ∧ eval ((n, z), x') = eval ((n, z), x))) true).toReal ≤
          1 - 1 / (q n : ℝ)) :
    AuxInputOWFExists := by
  classical
  let k : ℕ → ℕ := fun n => 2 * q n * (n + 1)
  have hk_poly : ComputableInPolyTime k encUnary encUnary := by dsimp only [k]; polytime
  obtain ⟨Ck, Dk, hCk⟩ := polynomiallyBounded_iff_le.mp
    (ComputableInPolyTime.unary_mul' hk_poly hInLen).polynomiallyBounded
  let sched : ℕ → ℕ := polySched Ck Dk
  have hsched_poly : ComputableInPolyTime sched encUnary encUnary := computable_polySched Ck Dk
  have hsched_ge : ∀ n, k n * inLen n ≤ sched n := fun n =>
    (hCk n).trans (by dsimp only [sched, polySched]; omega)
  have hsched_succ : ∀ n, n + 1 ≤ sched n := polySched_ge_succ Ck Dk
  let param : ℕ → ℕ := GeneratorReindex.parameter sched
  have hparam_poly : ComputableInPolyTime param encUnary encUnary :=
    GeneratorReindex.isPolyTime_parameter hsched_poly .id'
  have hparam_le : ∀ m, param m ≤ m := GeneratorReindex.parameter_le sched
  have hparam_tendsto : Tendsto param atTop atTop := GeneratorReindex.parameter_tendsto sched
  -- Amplified auxiliary-input evaluator: at length `m` and auxiliary input `z`, sets `n = param m`
  -- and evaluates `parEval (k n) (inLen n) (eval ((n, z), ·))` on the prefix of `X`.
  let F_eval : (ℕ × List Bool) × List Bool → List Bool := fun ((m, z), X) =>
    let n := param m
    parEval (k n) (inLen n) (fun x => eval ((n, z), x)) (X.take (k n * inLen n))
  have hF_poly : ComputableInPolyTime F_eval
      (encPair (encPair encUnary encBits) encBits) encBits := by
    dsimp only [F_eval]
    have hfst := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hm : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
        (encPair (encPair encUnary encBits) encBits) encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp hfst
    have hz : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2)
        (encPair (encPair encUnary encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp hfst
    have hn := hparam_poly.comp hm
    have heval_step : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => eval ((param p.1.1.1, p.1.1.2), p.2))
        (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits :=
      heval.comp (((hn.comp (.fst _ _)).prod (hz.comp (.fst _ _))).prod (.snd _ _))
    have hkw := ComputableInPolyTime.unary_mul' (hk_poly.comp hn) (hInLen.comp hn)
    have htake := ComputableInPolyTime.bitsTakeWithInput hsnd hkw
    exact computable_parEval (hk_poly.comp hn) (hInLen.comp hn) heval_step htake
  have hauxBound_m_poly : PolynomiallyBounded (fun m => auxBound (param m)) := by
    obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp hAuxBound.polynomiallyBounded
    refine polynomiallyBounded_iff_le.mpr ⟨C, D, fun m => ?_⟩
    exact (hC (param m)).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hparam_le m) 1) D))
  refine ⟨⟨fun m => auxBound (param m), hauxBound_m_poly, F_eval, hF_poly, fun A => ?_⟩⟩
  -- For any adversary `A`, define `invProb A m z` and pick `zMin m ∈ S (param m)` minimizing it!
  let invProbA (m : ℕ) (z : List Bool) : ℝ :=
    (((BitString.uniformList m).bind fun X =>
      (A.dist m (z, F_eval ((m, z), X))).map fun X' =>
        decide (X'.length = m ∧ F_eval ((m, z), X') = F_eval ((m, z), X))) true).toReal
  -- Finite set of all bitstrings of length `≤ L`.
  let bitsLe (L : ℕ) : Finset (List Bool) :=
    (Finset.range (L + 1)).biUnion fun len =>
      (Finset.univ : Finset (BitString len)).image List.ofFn
  have hmem_bitsLe : ∀ {L : ℕ} {w : List Bool}, w.length ≤ L → w ∈ bitsLe L := by
    intro L w hw
    rw [Finset.mem_biUnion]
    refine ⟨w.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
    refine ⟨fun i => w[i.val], Finset.mem_univ _, List.ext_getElem (by simp) fun i hi _ => by simp⟩
  let Sfin (n : ℕ) : Finset (List Bool) := (bitsLe (auxBound n)).filter (· ∈ S n)
  have hmem_Sfin : ∀ {n : ℕ} {z : List Bool}, z ∈ Sfin n ↔ z ∈ S n := fun {n} {z} => by
    simp only [Sfin, Finset.mem_filter]
    exact ⟨fun h => h.2, fun hz => ⟨hmem_bitsLe (hS_len n z hz), hz⟩⟩
  let zMin (m : ℕ) : List Bool :=
    if hne : (Sfin (param m)).Nonempty then
      (Finset.exists_min_image (Sfin (param m)) (invProbA m) hne).choose
    else []
  have hzMin_len : ∀ m, (zMin m).length ≤ auxBound (param m) := by
    intro m
    dsimp only [zMin]
    split_ifs with hne
    · exact hS_len (param m) _ (hmem_Sfin.mp
        (Finset.exists_min_image (Sfin (param m)) (invProbA m) hne).choose_spec.1)
    · simp
  have hzMin_le : ∀ m, (S (param m)).Nonempty →
      ∀ z ∈ S (param m), invProbA m (zMin m) ≤ invProbA m z := by
    intro m ⟨z₀, hz₀⟩ z hz
    have hne : (Sfin (param m)).Nonempty := ⟨z₀, hmem_Sfin.mpr hz₀⟩
    have hdef : zMin m = (Finset.exists_min_image (Sfin (param m)) (invProbA m) hne).choose := by
      dsimp only [zMin]
      exact dite_eq_left hne
    rw [hdef]
    exact (Finset.exists_min_image (Sfin (param m)) (invProbA m) hne).choose_spec.2 z
      (hmem_Sfin.mpr hz)
  refine ⟨zMin, hzMin_len, negligible_of_eventually_le_inv_pow fun deg => ?_⟩
  -- Now prove `∀ᶠ m, invProbA m (zMin m) ≤ 1 / (m + 1)^(deg + 1)` by reducing to `hweak`!
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := A.ppt.exists_total_seeded_evaluator
  obtain ⟨cEv, dEv, hEv_len⟩ := heval.polyBounded_length.exists_le
  obtain ⟨Cz, Dz, hCz⟩ := polynomiallyBounded_iff_le.mp hAuxBound.polynomiallyBounded
  obtain ⟨Caa, Daa, hCaa⟩ := polynomiallyBounded_iff_le.mp A.advicePoly
  obtain ⟨Cs, Ds, hCs⟩ := polynomiallyBounded_iff_le.mp hsched_poly.polynomiallyBounded
  let mMax : ℕ → ℕ := fun n => Cs * (n + 2) ^ Ds
  have hm_lt_mMax : ∀ m, m < mMax (param m) := fun m => by
    have h1 : m < sched (param m + 1) := GeneratorReindex.lt_length_succ_parameter hsched_succ m
    have h2 : sched (param m + 1) ≤ Cs * (param m + 2) ^ Ds := hCs (param m + 1)
    exact lt_of_lt_of_le h1 h2
  let pN : ℕ → ℕ := fun n => (mMax n + 1) ^ (deg + 1)
  have hpN_pos : ∀ n, 0 < pN n := fun n => by dsimp only [pN]; positivity
  let yBound : ℕ → ℕ := fun n =>
    k n * (2 * (cEv * (2 * (2 * n + 1 + Cz * (n + 1) ^ Dz) + 1 + inLen n + 1) ^ dEv) + 1)
  have hyBound_le : ∀ n z (X : List Bool), z.length ≤ auxBound n →
      (parEval (k n) (inLen n) (fun x => eval ((n, z), x)) X).length ≤ yBound n := by
    intro n z X hzlen
    unfold parEval
    have hlen_each : ∀ y ∈ (List.range (k n)).map
          (fun j => eval ((n, z), BitString.listRow (inLen n) j X)),
        (encBits y).length ≤
          cEv * (2 * (2 * n + 1 + Cz * (n + 1) ^ Dz) + 1 + inLen n + 1) ^ dEv := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      have h1 := hEv_len ((n, z), BitString.listRow (inLen n) j X)
      simp only [encBits_apply, length_encPair, encUnary_apply, List.length_replicate,
        BitString.length_listRow] at h1 ⊢
      have hz' := hzlen.trans (hCz n)
      exact h1.trans (Nat.mul_le_mul_left cEv (Nat.pow_le_pow_left (by omega) dEv))
    have h2 := length_encList_le encBits _ hlen_each
    simpa only [List.length_map, List.length_range, yBound] using h2
  let B : ℕ → ℕ := fun n =>
    cA * (2 * (2 * mMax n + 1 + Caa * (mMax n + 1) ^ Daa) + 1 +
      (2 * (Cz * (n + 1) ^ Dz) + 1 + yBound n) + 1) ^ dA
  have hB_ge : ∀ m z (X : List Bool), z.length ≤ auxBound (param m) →
      cA * ((encPair (encPair encUnary encBits) (encPair encBits encBits)
        ((m, A.advice m), (z, parEval (k (param m)) (inLen (param m))
          (fun x => eval ((param m, z), x)) X))).length + 1) ^ dA ≤ B (param m) := by
    intro m z X hzlen
    dsimp only [B]
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have hm_le : m ≤ mMax (param m) := (hm_lt_mMax m).le
    have haA : (A.advice m).length ≤ Caa * (mMax (param m) + 1) ^ Daa :=
      (hCaa m).trans (Nat.mul_le_mul_left Caa (Nat.pow_le_pow_left (by omega) Daa))
    have hz' := hzlen.trans (hCz (param m))
    have hy := hyBound_le (param m) z X hzlen
    exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA)
  -- For each `n`, pick `mStar n ∈ [sched 0, mMax n)` with `param m = n` maximizing
  -- `invProbA m (zMin m)`.
  let minProbAt (m : ℕ) : ℝ := invProbA m (zMin m)
  let mStar (n : ℕ) : ℕ :=
    let S_m := (Finset.range (mMax n)).filter fun m' => sched 0 ≤ m' ∧ param m' = n
    if hS : S_m.Nonempty then (Finset.exists_max_image S_m minProbAt hS).choose else sched n
  have hmStar_spec : ∀ m, sched 0 ≤ m →
      minProbAt m ≤ minProbAt (mStar (param m)) ∧
      param (mStar (param m)) = param m ∧
      sched (param m) ≤ mStar (param m) ∧
      mStar (param m) < mMax (param m) := by
    intro m hm0
    set n := param m
    let S_m := (Finset.range (mMax n)).filter fun m' => sched 0 ≤ m' ∧ param m' = n
    have hm_mem : m ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hm_lt_mMax m), hm0, rfl⟩
    have hS : S_m.Nonempty := ⟨m, hm_mem⟩
    have hms_eq : mStar n = (Finset.exists_max_image S_m minProbAt hS).choose := by
      dsimp only [mStar]
      exact dite_eq_left hS
    have hspec := (Finset.exists_max_image S_m minProbAt hS).choose_spec
    rw [← hms_eq] at hspec
    have hmem := Finset.mem_filter.mp hspec.1
    refine ⟨hspec.2 m hm_mem, hmem.2.2, ?_, Finset.mem_range.mp hmem.1⟩
    have hfit : sched (param (mStar n)) ≤ mStar n := GeneratorReindex.parameter_fits hmem.2.1
    rwa [hmem.2.2] at hfit
  have hmStar_lt : ∀ n, mStar n < mMax n := by
    intro n
    dsimp only [mStar]
    split_ifs with hS
    · exact Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.exists_max_image _ minProbAt hS).choose_spec.1).1
    · have hp : param (sched n) = n :=
        GeneratorReindex.parameter_apply_of_strictMono (polySched_strictMono Ck Dk) n
      simpa only [hp] using hm_lt_mMax (sched n)
  let seedLen : ℕ → ℕ := fun n => k n * inLen n + B n
  let t : ℕ → ℕ := fun n => 4 * q n * (k n * pN n)
  let encBAdv : (ℕ × List Bool) ↪ List Bool := encPair encUnary encBits
  let bAdv (n : ℕ) : List Bool := encBAdv (mStar n, A.advice (mStar n))
  have hbAdv_poly : PolynomiallyBounded (fun n => (bAdv n).length) := by
    have h1 : ∀ n, (bAdv n).length ≤ 2 * mMax n + 1 + Caa * (mMax n + 1) ^ Daa := by
      intro n
      simp only [bAdv, encBAdv, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply]
      have hm1 := (hmStar_lt n).le
      have ha2 : (A.advice (mStar n)).length ≤ Caa * (mMax n + 1) ^ Daa :=
        (hCaa (mStar n)).trans (Nat.mul_le_mul_left Caa (Nat.pow_le_pow_left (by omega) Daa))
      omega
    have hmMax_poly : PolynomiallyBounded mMax := by
      dsimp only [mMax]
      exact (PolynomiallyBounded.const Cs).mul ((PolynomiallyBounded.id.add (.const 2)).pow Ds)
    have hrhs_poly : PolynomiallyBounded (fun n => 2 * mMax n + 1 + Caa * (mMax n + 1) ^ Daa) :=
      (((PolynomiallyBounded.const 2).mul hmMax_poly).add (.const 1)).add
        ((PolynomiallyBounded.const Caa).mul ((hmMax_poly.add (.const 1)).pow Daa))
    exact polynomiallyBounded_of_le hrhs_poly h1
  let decBAdv : Decoder encBAdv := Decoder.pair Decoder.unary Decoder.bits
  let evalB_core (inp : ((ℕ × List Bool) × (List Bool × List Bool))) (allSeeds : List Bool) :
      List Bool :=
    let n := inp.1.1
    let dec := decBAdv.decode inp.1.2
    let mA := dec.1
    let aAdv := dec.2
    let z := inp.2.1
    let y := inp.2.2
    runTrialsFin (k n) (inLen n) (t n) (seedLen n)
      (fun x => eval ((n, z), x))
      (fun Y coins => (evalA ((mA, aAdv), (z, Y)) coins).take (k n * inLen n))
      y allSeeds
  have hmMax_comp : ComputableInPolyTime mMax encUnary encUnary := by dsimp only [mMax]; polytime
  have hpN_comp : ComputableInPolyTime pN encUnary encUnary := by dsimp only [pN]; polytime
  have hyBound_comp : ComputableInPolyTime yBound encUnary encUnary := by
    dsimp only [yBound]; polytime
  have hB_comp : ComputableInPolyTime B encUnary encUnary := by dsimp only [B]; polytime
  have hseedLen_comp : ComputableInPolyTime seedLen encUnary encUnary := by
    dsimp only [seedLen]; polytime
  have ht_comp : ComputableInPolyTime t encUnary encUnary := by dsimp only [t]; polytime
  have hevalB_comp : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => evalB_core p.1 p.2)
      (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits) encBits := by
    dsimp only [evalB_core]
    let encIn := encPair (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits
    have hfst := ComputableInPolyTime.fst
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits
    have hsnd := ComputableInPolyTime.snd
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.1.1)
        encIn encUnary :=
      ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)).comp hfst
    have hdec : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => decBAdv.decode p.1.1.2)
        encIn encBAdv :=
      decBAdv.computableInPolyTime.comp
        (((ComputableInPolyTime.snd encUnary encBits).comp (.fst _ _)).comp hfst)
    have hmA : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool =>
          (decBAdv.decode p.1.1.2).1) encIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp hdec
    have haAdv : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool =>
          (decBAdv.decode p.1.1.2).2) encIn encBits :=
      (ComputableInPolyTime.snd _ _).comp hdec
    have hz : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.2.1)
        encIn encBits :=
      ((ComputableInPolyTime.fst encBits encBits).comp (.snd _ _)).comp hfst
    have hy : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.2.2)
        encIn encBits :=
      ((ComputableInPolyTime.snd encBits encBits).comp (.snd _ _)).comp hfst
    have hf_step : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
          eval ((q.1.1.1.1, q.1.1.2.1), q.2))
        (encPair encIn encBits) encBits :=
      heval.comp (((hn.comp (.fst _ _)).prod (hz.comp (.fst _ _))).prod (.snd _ _))
    have hevalA_step : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × (List Bool × List Bool)) × List Bool) × List Bool) ×
            List Bool =>
          (evalA (((decBAdv.decode q.1.1.1.1.2).1, (decBAdv.decode q.1.1.1.1.2).2),
            (q.1.1.1.2.1, q.1.2)) q.2).take (k q.1.1.1.1.1 * inLen q.1.1.1.1.1))
        (encPair (encPair encIn encBits) encBits) encBits := by
      have houter := ComputableInPolyTime.fst (encPair encIn encBits) encBits
      have hq1 := (ComputableInPolyTime.fst encIn encBits).comp houter
      have hqY := (ComputableInPolyTime.snd encIn encBits).comp houter
      have hqC := ComputableInPolyTime.snd (encPair encIn encBits) encBits
      have hcall := hevalA.comp
        ((((hmA.comp hq1).prod (haAdv.comp hq1)).prod ((hz.comp hq1).prod hqY)).prod hqC)
      have hkw := ComputableInPolyTime.unary_mul' ((hk_poly.comp hn).comp hq1)
        ((hInLen.comp hn).comp hq1)
      exact ComputableInPolyTime.bitsTakeWithInput hcall hkw
    exact computable_runTrialsFin (hk_poly.comp hn) (hInLen.comp hn) (ht_comp.comp hn)
      (hseedLen_comp.comp hn) hf_step hevalA_step hy hsnd
  let B_alg : NonuniformPPT (List Bool × List Bool) (List Bool) (encPair encBits encBits) encBits :=
    { prog := fun inp => evalB_core inp <$> BitString.sampleList (t inp.1.1 * seedLen inp.1.1)
      advice := bAdv
      ppt := by
        have hlen : ComputableInPolyTime
            (fun inp : (ℕ × List Bool) × (List Bool × List Bool) => t inp.1.1 * seedLen inp.1.1)
            (encPair (encPair encUnary encBits) (encPair encBits encBits)) encUnary :=
          ComputableInPolyTime.unary_mul'
            (ht_comp.comp ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)))
            (hseedLen_comp.comp ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)))
        exact IsPPTOn.map_with hlen.sampleList hevalB_comp
      advicePoly := hbAdv_poly }
  have hB_weak := hweak B_alg
  have hgeom : ∀ᶠ n in atTop, ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (pN n : ℝ) := by
    have hpN_poly : PolynomiallyBounded pN := by
      dsimp only [pN, mMax]
      exact (((PolynomiallyBounded.const Cs).mul
        ((PolynomiallyBounded.id.add (.const 2)).pow Ds)).add (.const 1)).pow (deg + 1)
    exact (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).eventually_le_inv_polynomial
      hpN_poly hpN_pos
  have hcomb := (hB_weak.and hgeom).and hS_nonempty
  filter_upwards [hparam_tendsto.eventually hcomb, eventually_ge_atTop (sched 0)] with m hnm hm0
  set n := param m
  obtain ⟨⟨⟨z, hzS, hweak_z⟩, hgeom_n⟩, hS_ne⟩ := hnm
  obtain ⟨hmin_le, hparam_ms, hsched_ms, _⟩ := hmStar_spec m hm0
  set ms := mStar n
  have hz_len : z.length ≤ auxBound n := hS_len n z hzS
  let f_z : List Bool → List Bool := fun x => eval ((n, z), x)
  let evalA_z (Y coins : List Bool) : List Bool :=
    (evalA ((ms, A.advice ms), (z, Y)) coins).take (k n * inLen n)
  have hrealize_z : ∀ Y,
      (∃ X : List Bool, X.length = k n * inLen n ∧ Y = parEval (k n) (inLen n) f_z X) →
      A.dist ms (z, Y) = (BitString.uniformList (B n)).map (evalA ((ms, A.advice ms), (z, Y))) := by
    rintro Y ⟨X, _, rfl⟩
    rw [NonuniformPPT.dist_eq_eval]
    have hbudget := hB_ge ms z X (by rwa [hparam_ms])
    rw [hparam_ms] at hbudget
    exact hlawA ((ms, A.advice ms), (z, parEval (k n) (inLen n) f_z X)) (B n) hbudget
  have hfam_ms_le :
      (((BitString.uniformList ms).bind fun X =>
        (A.dist ms (z, F_eval ((ms, z), X))).map fun X' =>
          decide (X'.length = ms ∧ F_eval ((ms, z), X') = F_eval ((ms, z), X))) true) ≤
      (((BitString.uniformList (k n * inLen n)).bind fun X =>
        (BitString.uniformList (B n)).map fun coins =>
          parEval (k n) (inLen n) f_z (evalA_z (parEval (k n) (inLen n) f_z X) coins) ==
            parEval (k n) (inLen n) f_z X) true) := by
    have hF_ms : ∀ X : List Bool,
        F_eval ((ms, z), X) = parEval (k n) (inLen n) f_z (X.take (k n * inLen n)) := by
      intro X; simp only [F_eval, hparam_ms, f_z]; rfl
    simp_rw [hF_ms]
    exact invProb_padded_le_parEval ((hsched_ge n).trans hsched_ms) f_z
      (fun Y coins => evalA ((ms, A.advice ms), (z, Y)) coins) (fun Y => A.dist ms (z, Y))
      hrealize_z
  let c : ENNReal := ENNReal.ofReal (1 / (2 * ((k n * pN n : ℕ) : ℝ)))
  have hpar_le := parEval_inversion_le_fin (k := k n) (w := inLen n) (B := B n) f_z evalA_z c
  have hgood_le := good_prob_le_runTrials_fin (k := k n) (w := inLen n) (t := t n)
    (seedLen := seedLen n) f_z evalA_z c
  have hB_dist_eq :
      (((BitString.uniformList (inLen n)).bind fun x =>
        (B_alg.dist n (z, f_z x)).map fun x' =>
          decide (x'.length = inLen n ∧ f_z x' = f_z x)) true) =
      (((BitString.uniformList (inLen n)).bind fun x =>
        (BitString.uniformList (t n * seedLen n)).map fun allSeeds =>
          ((runTrialsFin (k n) (inLen n) (t n) (seedLen n) f_z evalA_z (f_z x) allSeeds).length ==
              inLen n) &&
            (f_z (runTrialsFin (k n) (inLen n) (t n) (seedLen n) f_z evalA_z (f_z x) allSeeds) ==
              f_z x)) true) := by
    congr 1
    apply PMF.bind_congr_on_support
    intro x _
    simp only [B_alg, NonuniformPPT.dist_eq_eval, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.map_comp, Function.comp_def, evalB_core, bAdv,
      decBAdv.decode_enc, evalA_z, f_z, ms]
    congr 1
    funext allSeeds
    rw [Bool.eq_iff_iff]
    simp [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  rw [← hB_dist_eq] at hgood_le
  have hbound_z := yao_amplification_real_bound (n := n) (q := q n) (p := pN n)
    (hq_pos n) (hpN_pos n)
    ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    (hfam_ms_le.trans hpar_le) hgood_le hweak_z hgeom_n
  have hpN_le : 1 / (pN n : ℝ) ≤ 1 / (((m + 1) ^ (deg + 1) : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hmlt : m < mMax n := hm_lt_mMax m
    exact_mod_cast Nat.pow_le_pow_left (by omega) (deg + 1)
  have hmin_ms_le_z : minProbAt ms ≤ invProbA ms z :=
    hzMin_le ms (by rwa [hparam_ms]) z (by rwa [hparam_ms])
  have hm_eq : (((BitString.uniformList m).bind fun X =>
        (A.dist m (zMin m, F_eval ((m, zMin m), X))).map fun X' =>
          decide (X'.length = m ∧ F_eval ((m, zMin m), X') = F_eval ((m, zMin m), X))) true
        |>.toNNReal : ℝ) = minProbAt m := rfl
  rw [hm_eq]
  exact hmin_le.trans (hmin_ms_le_z.trans (hbound_z.trans hpN_le))

end Papers.lipics_itcs_2020_81
