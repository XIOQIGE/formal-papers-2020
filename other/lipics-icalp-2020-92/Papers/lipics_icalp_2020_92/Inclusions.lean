module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Thomas
   Watson, "Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity",
   lipics-icalp-2020-92, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_92.Hierarchy
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `RP → NP` Conversions and Figure 1 Hierarchy Inclusions

Proves the quantitative and asymptotic hierarchy inclusions of `lipics-icalp-2020-92`:

* `NP^dt ≤ RP^dt` and `NP^cc ≤ RP^cc + O(log n)` via greedy rectangle covering.
* Sequential composition `seqDetRPcc` of deterministic and `RP^cc` protocols.
* Quantitative and polylogarithmic Figure 1 inclusions
  `C(q) ⊆ P_‖^{C[q]} ⊆ C(q+1) ∩ coC(q+1)` and `RP ⊆ NP` across all levels of the total
  and partial communication and query hierarchies.
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Logic.PL Cslib.Probability Finset
open scoped ENNReal

/-! ### `RP → NP` conversions (§2) and Figure 1 hierarchy inclusions -/

/-- `NP^dt(f) ≤ RP^dt(f)` on finite domains (Section 2). -/
theorem npDtComplexity_le_rpDtComplexity {ι : Type*} [Finite ι]
    (f : PartialQueryFun ι) :
    npDtComplexity f ≤ rpDtComplexity f := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  refine le_rpDtComplexity_iff.mpr fun μ hμ => ?_
  by_cases htop : RPdt.cost μ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hcost : ∀ t ∈ μ.support, t.depth ≤ k := fun t ht => by
      have := (RPdt.cost_le_iff.mp hk.symm.le) t ht
      exact_mod_cast this
    have hex : ∀ z : ι → Bool, f z = some true →
        ∃ t : Term ι, t.length ≤ k ∧ t.eval z = true ∧
          ∀ z', f z' = some false → t.eval z' = false := by
      intro z hz
      have hpos : (0 : ℝ) < RPdt.acceptProb μ z := lt_of_lt_of_le (by norm_num) (hμ z true hz)
      have hex_tree : ∃ dt ∈ μ.support, dt.eval z = true := by
        by_contra hall
        push Not at hall
        have hzero : μ.toOuterMeasure {dt | dt.eval z = true} = 0 := by
          rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
          intro dt
          by_cases hdt : dt ∈ μ.support
          · simp [Set.indicator, hall dt hdt]
          · simp [Set.indicator, (μ.apply_eq_zero_iff dt).mpr hdt]
        simp [RPdt.acceptProb_eq_toReal, hzero] at hpos
      obtain ⟨dt, hdt, hdtz⟩ := hex_tree
      have hdnf : dt.toDNF.eval z = true := by simpa using hdtz
      obtain ⟨term, hterm, htermz⟩ := (DNF.eval_eq_true_iff z _).mp hdnf
      refine ⟨term, (DecisionTree.length_le_depth_of_mem_toDNF hterm).trans (hcost dt hdt),
        htermz, fun z' hz' => ?_⟩
      have hdtf : dt.eval z' = false := hμ z' false hz' dt hdt
      by_contra hne
      have htermz' : term.eval z' = true := Bool.eq_true_of_not_eq_false hne
      have hdnfz' : dt.toDNF.eval z' = true :=
        (DNF.eval_eq_true_iff z' _).mpr ⟨term, hterm, htermz'⟩
      rw [DecisionTree.eval_toDNF] at hdnfz'
      exact Bool.false_ne_true.symm (hdnfz'.symm.trans hdtf)
    classical
    let ones : Finset (ι → Bool) := Finset.univ.filter fun z => f z = some true
    let Φ : DNF ι := ones.toList.map fun z =>
      if hz : f z = some true then (hex z hz).choose else []
    have hcomp : DNFComputes Φ f := by
      intro z b hf
      cases b
      · rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨term, hterm, htermz⟩ := (DNF.eval_eq_true_iff z _).mp htrue
        obtain ⟨z₀, _, rfl⟩ := List.mem_map.mp hterm
        split_ifs at htermz with hz₀
        · have hspec := (hex z₀ hz₀).choose_spec.2.2 z hf
          exact Bool.false_ne_true.symm (htermz.symm.trans hspec)
        · simp [Term.eval] at htermz
          -- unreachable since `z₀ ∈ ones`
          rename_i hz0_mem
          have hz0_in : f z₀ = some true := by
            have := Finset.mem_filter.mp (Finset.mem_toList.mp hz0_mem)
            exact this.2
          exact hz₀ hz0_in
      · rw [DNF.eval_eq_true_iff]
        have hz_ones : z ∈ ones.toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
        refine ⟨(hex z hf).choose, ?_, (hex z hf).choose_spec.2.1⟩
        exact List.mem_map.mpr ⟨z, hz_ones, by simp [hf]⟩
    have hw : dnfWidth Φ ≤ k := by
      rw [dnfWidth_le_iff]
      intro term hterm
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hterm
      split_ifs with hz
      · exact (hex z hz).choose_spec.1
      · simp
    refine (npDtComplexity_le_of_computes hcomp).trans ?_
    rw [← hk]; exact_mod_cast hw

/-- Greedy averaging cover: given an `RP^cc` protocol `μ` of depth `≤ k` on finite `X × Y`
satisfying `ValidAt` on `S ⊆ X × Y` (for `true`) and on `T ⊆ X × Y` (for `false`), there exists
an `NP^cc` rectangle list `R` covering all of `S`, disjoint from `T`, with
`R.length ≤ Nat.clog 2 (S.card + 1) * 2 ^ k`. -/
theorem exists_npCc_cover_of_rpCc {X Y : Type*} [Finite X] [Finite Y]
    {μ : RPcc X Y} {k : ℕ} (hdepth : PublicCoin.depth μ ≤ k)
    (S T : Finset (X × Y))
    (hS : ∀ q ∈ S, RPcc.ValidAt μ q.1 q.2 true)
    (hT : ∀ q ∈ T, RPcc.ValidAt μ q.1 q.2 false) :
    ∃ R : NPcc X Y,
      (∀ q ∈ S, NPcc.Accepts R q.1 q.2) ∧
      (∀ q ∈ T, ¬NPcc.Accepts R q.1 q.2) ∧
      R.length ≤ Nat.clog 2 (S.card + 1) * 2 ^ k := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  classical
  -- Step 1: prove one-step halving from `PublicCoin.Solves.exists_distributionalError_le`
  have hstep : ∀ U : Finset (X × Y), U ⊆ S → U.Nonempty →
      ∃ p ∈ μ.support, 2 * #(U.filter fun q => p.run q.1 q.2 = false) ≤ #U := by
    intro U hUS hUne
    let ν : PMF (X × Y) := PMF.uniformOfFinset U hUne
    have hsolves : μ.Solves (1 / 2) (fun x y b => (x, y) ∈ U → b = true) Set.univ Set.univ := by
      intro x _ y _
      by_cases hxy : (x, y) ∈ U
      · have hvalid := hS (x, y) (hUS hxy)
        have hcompl : ({p : Protocol X Y Bool | p.run x y = true})ᶜ =
            {p : Protocol X Y Bool | ¬((x, y) ∈ U → p.run x y = true)} := by
          ext p; simp [hxy]
        have hadd := PMF.toOuterMeasure_toReal_add_compl μ {p | p.run x y = true}
        rw [hcompl] at hadd
        have herr_eq : μ.errorProb (fun x y b => (x, y) ∈ U → b = true) x y =
            (μ.toOuterMeasure {p | ¬((x, y) ∈ U → p.run x y = true)}).toReal := rfl
        rw [herr_eq]
        linarith [show (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {p | p.run x y = true}).toReal from hvalid]
      · have herr_eq : μ.errorProb (fun x y b => (x, y) ∈ U → b = true) x y = 0 := by
          simp [PublicCoin.errorProb, PMF.errorProb, hxy]
        rw [herr_eq]; norm_num
    obtain ⟨p, hp, hdist⟩ := hsolves.exists_distributionalError_le ν (fun _ _ => ⟨trivial, trivial⟩)
    refine ⟨p, hp, ?_⟩
    have hdist_eq : p.distributionalError ν (fun x y b => (x, y) ∈ U → b = true) =
        (#(U.filter fun q => p.run q.1 q.2 = false) : ℝ) / (#U : ℝ) := by
      rw [Protocol.distributionalError, PMF.errorProb, PMF.toOuterMeasure_apply_toReal]
      trans ∑ _q ∈ U.filter (fun q => p.run q.1 q.2 = false), (1 : ℝ) / (#U : ℝ)
      · rw [← Finset.sum_subset (Finset.subset_univ (U.filter fun q => p.run q.1 q.2 = false))]
        · refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨hqU, hqf⟩ := Finset.mem_filter.mp hq
          have hmem : q ∈ {a : X × Y | ¬((a.1, a.2) ∈ U → p.run a.1 a.2 = true)} := by
            simp [hqU, hqf]
          split_ifs
          simp [ν, PMF.uniformOfFinset_apply, hqU]
        · intro q _ hq
          simp only [Finset.mem_filter, not_and, Bool.not_eq_false] at hq
          have hnot : q ∉ {a : X × Y | ¬((a.1, a.2) ∈ U → p.run a.1 a.2 = true)} := by
            simp only [Set.mem_ofPred_eq, not_not]
            exact fun hqU => hq hqU
          split_ifs
          rfl
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hdist_eq] at hdist
    have hUpos : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast Finset.card_pos.mpr hUne
    rw [div_le_iff₀ hUpos] at hdist
    have hreal : (2 : ℝ) * #(U.filter fun q => p.run q.1 q.2 = false) ≤ #U := by linarith
    exact_mod_cast hreal
  -- Step 2: iterate `t` times to cover any `U ⊆ S` with `#U < 2 ^ t`
  suffices hrec : ∀ t : ℕ, ∀ U : Finset (X × Y), U ⊆ S → #U < 2 ^ t →
      ∃ R : NPcc X Y,
        (∀ q ∈ U, NPcc.Accepts R q.1 q.2) ∧
        (∀ q ∈ T, ¬NPcc.Accepts R q.1 q.2) ∧
        R.length ≤ t * 2 ^ k by
    exact hrec (Nat.clog 2 (S.card + 1)) S subset_rfl
      (Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) (S.card + 1)))
  intro t
  induction t with
  | zero =>
    intro U _ hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨[], by simp [hU0], (fun _ _ ⟨_, hr, _⟩ => by cases hr), by simp⟩
  | succ t ih =>
    intro U hUS hU
    by_cases hUne : U.Nonempty
    · obtain ⟨p, hp, hhalf⟩ := hstep U hUS hUne
      let U' := U.filter fun q => p.run q.1 q.2 = false
      have hU'lt : #U' < 2 ^ t := by
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
        dsimp only [U']
        omega
      obtain ⟨R', hR'U', hR'T, hR'len⟩ := ih U' ((Finset.filter_subset _ _).trans hUS) hU'lt
      let R_p : NPcc X Y :=
        ((List.finRange p.leafCount).filter fun i => p.leafOutput i == true).map
          fun i => (p.leafAlice i, p.leafBob i)
      refine ⟨R_p ++ R', ?_, ?_, ?_⟩
      · intro q hqU
        cases hpq : p.run q.1 q.2
        · obtain ⟨r, hr, hxr, hyr⟩ := hR'U' q (Finset.mem_filter.mpr ⟨hqU, hpq⟩)
          exact ⟨r, List.mem_append_right _ hr, hxr, hyr⟩
        · refine ⟨(p.leafAlice (p.leaf q.1 q.2), p.leafBob (p.leaf q.1 q.2)),
            List.mem_append_left _ ?_, Protocol.mem_leafAlice_leaf, Protocol.mem_leafBob_leaf⟩
          refine List.mem_map.mpr ⟨p.leaf q.1 q.2, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩,
            rfl⟩
          rw [← Protocol.run_eq_leafOutput_leaf, hpq]; rfl
      · intro q hqT ⟨r, hr, hxr, hyr⟩
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          have hout : p.leafOutput i = true := by simpa using (List.mem_filter.mp hi).2
          have hrun : p.run q.1 q.2 = true := (Protocol.run_eq_leafOutput hxr hyr).trans hout
          exact Bool.false_ne_true.symm (hrun.symm.trans (hT q hqT p hp))
        · exact hR'T q hqT ⟨r, hr, hxr, hyr⟩
      · have hRp_len : R_p.length ≤ 2 ^ k := by
          have hpdep : p.depth ≤ k := by exact_mod_cast (PublicCoin.depth_le_depth hp).trans hdepth
          calc R_p.length
              ≤ p.leafCount := by
                simp only [R_p, List.length_map]
                exact (List.length_filter_le _ _).trans (by simp)
            _ ≤ 2 ^ p.depth := p.leafCount_le_two_pow_depth
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hpdep
        simp only [List.length_append, Nat.succ_mul]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      exact ⟨[], by simp [hUne], (fun _ _ ⟨_, hr, _⟩ => by cases hr), by simp⟩

/-- Public-coin `RP^cc` to `NP^cc` conversion (Section 2):
`NP^cc(F) ≤ RP^cc(F) + ⌈log₂(⌈log₂(|X|·|Y| + 1)⌉ + 1)⌉`. -/
theorem npCcComplexity_le_rpCcComplexity_add {X Y : Type*} [Fintype X] [Fintype Y]
    (F : PartialCommFun X Y) :
    npCcComplexity F ≤
      rpCcComplexity F + Nat.clog 2 (Nat.clog 2 (Fintype.card X * Fintype.card Y + 1) + 1) := by
  refine le_rpCcComplexity_add fun μ hμ => ?_
  by_cases htop : PublicCoin.depth μ = ⊤
  · rw [htop, top_add]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    classical
    let S : Finset (X × Y) := Finset.univ.filter fun q => F q.1 q.2 = some true
    let T : Finset (X × Y) := Finset.univ.filter fun q => F q.1 q.2 = some false
    obtain ⟨R, hRS, hRT, hRlen⟩ := exists_npCc_cover_of_rpCc (k := k) hk.symm.le S T
      (fun q hq => hμ q.1 q.2 true (Finset.mem_filter.mp hq).2)
      (fun q hq => hμ q.1 q.2 false (Finset.mem_filter.mp hq).2)
    have hcomp : NPcc.Computes R F := by
      intro x y b hF
      cases b
      · exact (NPcc.eval_eq_false_iff R x y).mpr
          (hRT (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩))
      · exact (NPcc.eval_eq_true_iff R x y).mpr
          (hRS (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩))
    refine (npCcComplexity_le_of_computes hcomp).trans ?_
    rw [← hk]
    set t := Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)
    have hScard : S.card ≤ Fintype.card X * Fintype.card Y := by
      simpa [Fintype.card_prod] using Finset.card_le_univ S
    have ht_le : Nat.clog 2 (S.card + 1) ≤ t :=
      Nat.clog_mono_right 2 (Nat.add_le_add_right hScard 1)
    have hlen : R.length + 1 ≤ 2 ^ (k + Nat.clog 2 (t + 1)) := by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc R.length + 1
          ≤ Nat.clog 2 (S.card + 1) * 2 ^ k + 2 ^ k := by omega
        _ = (Nat.clog 2 (S.card + 1) + 1) * 2 ^ k := by ring
        _ ≤ (t + 1) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.add_le_add_right ht_le 1)
        _ ≤ 2 ^ Nat.clog 2 (t + 1) * 2 ^ k :=
            Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (t + 1))
        _ = 2 ^ (k + Nat.clog 2 (t + 1)) := by rw [pow_add, mul_comm]
    exact_mod_cast (NPcc.cost_le_iff.mpr hlen)

/-- `RP^cc` to `NP^cc` conversion at every Boolean-hierarchy level `q`. -/
theorem npqCcComplexity_le_rpqCcComplexity_add {q : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (F : PartialCommFun X Y) :
    npqCcComplexity q F ≤
      rpqCcComplexity q F +
        q * Nat.clog 2 (Nat.clog 2 (Fintype.card X * Fintype.card Y + 1) + 1) := by
  refine le_rpqCcComplexity_add fun P hP => ?_
  by_cases htop : RPqCc.cost P = ⊤
  · rw [htop, top_add]; exact le_top
  · have hfin : ∀ i : Fin q, PublicCoin.depth (P i) ≠ ⊤ := fun i h => by
      have hle : PublicCoin.depth (P i) ≤ RPqCc.cost P :=
        Finset.single_le_sum (f := fun j : Fin q => PublicCoin.depth (P j))
          (fun _ _ => bot_le) (Finset.mem_univ i)
      exact htop (top_le_iff.mp (h ▸ hle))
    choose k hk using fun i => ENat.ne_top_iff_exists.mp (hfin i)
    classical
    set t := Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)
    have hcomp_i : ∀ i : Fin q, ∃ R : NPcc X Y,
        (∀ x y, RPcc.ValidAt (P i) x y true → NPcc.Accepts R x y) ∧
        (∀ x y, RPcc.ValidAt (P i) x y false → ¬NPcc.Accepts R x y) ∧
        NPcc.cost R ≤ k i + Nat.clog 2 (t + 1) := by
      intro i
      let S : Finset (X × Y) := Finset.univ.filter fun p => RPcc.ValidAt (P i) p.1 p.2 true
      let T : Finset (X × Y) := Finset.univ.filter fun p => RPcc.ValidAt (P i) p.1 p.2 false
      obtain ⟨R, hRS, hRT, hRlen⟩ := exists_npCc_cover_of_rpCc (k := k i) (hk i).symm.le S T
        (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => (Finset.mem_filter.mp hp).2)
      refine ⟨R, fun x y h => hRS (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
        fun x y h => hRT (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), ?_⟩
      rw [NPcc.cost_le_iff]
      have hScard : S.card ≤ Fintype.card X * Fintype.card Y := by
        simpa [Fintype.card_prod] using Finset.card_le_univ S
      have ht_le : Nat.clog 2 (S.card + 1) ≤ t :=
        Nat.clog_mono_right 2 (Nat.add_le_add_right hScard 1)
      have hpow : 1 ≤ 2 ^ k i := Nat.one_le_two_pow
      calc R.length + 1
          ≤ Nat.clog 2 (S.card + 1) * 2 ^ k i + 2 ^ k i := by omega
        _ = (Nat.clog 2 (S.card + 1) + 1) * 2 ^ k i := by ring
        _ ≤ (t + 1) * 2 ^ k i := Nat.mul_le_mul_right _ (Nat.add_le_add_right ht_le 1)
        _ ≤ 2 ^ Nat.clog 2 (t + 1) * 2 ^ k i :=
            Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (t + 1))
        _ = 2 ^ (k i + Nat.clog 2 (t + 1)) := by rw [pow_add, mul_comm]
    choose R hRT hRF hRcost using hcomp_i
    have hRcomp : NPqCc.Computes R F := by
      intro x y b hF
      obtain ⟨v, hv, hvb⟩ := hP x y b hF
      have heq : (fun i => NPcc.eval (R i) x y) = v := by
        funext i
        cases hvi : v i
        · exact (NPcc.eval_eq_false_iff _ _ _).mpr (hRF i x y (hvi ▸ hv i))
        · exact (NPcc.eval_eq_true_iff _ _ _).mpr (hRT i x y (hvi ▸ hv i))
      simp only [NPqCc.eval_eq_delta, heq, hvb]
    refine (npqCcComplexity_le_of_computes hRcomp).trans ?_
    have hcost_sum : NPqCc.cost R ≤ (∑ i : Fin q, k i) + q * Nat.clog 2 (t + 1) := by
      calc ∑ i : Fin q, NPcc.cost (R i)
          ≤ ∑ i : Fin q, (k i + Nat.clog 2 (t + 1)) := Finset.sum_le_sum fun i _ => hRcost i
        _ = (∑ i : Fin q, k i) + q * Nat.clog 2 (t + 1) := by simp [Finset.sum_add_distrib]
    have hRP_eq : RPqCc.cost P = (∑ i : Fin q, k i : ℕ) := by
      simp only [RPqCc.cost_eq_sum, ← hk, Nat.cast_sum]
    rw [hRP_eq]
    exact_mod_cast hcost_sum

/-- Parallel-query `RP` to `NP` conversion on finite domains. -/
theorem pParNpCcComplexity_le_pParRpCcComplexity_add {q : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (F : PartialCommFun X Y) :
    pParNpCcComplexity q F ≤
      pParRpCcComplexity q F +
        q * Nat.clog 2 (Nat.clog 2 (Fintype.card X * Fintype.card Y + 1) + 1) := by
  refine le_pParRpCcComplexity_add fun P hP => ?_
  by_cases htop : PParRPcc.cost P = ⊤
  · rw [htop, top_add]; exact le_top
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
    classical
    set t := Nat.clog 2 (Fintype.card X * Fintype.card Y + 1)
    have hleaf_fin : ∀ l : PParRPccLeaf q X Y,
        (∃ x y, Protocol.run P x y = l) →
        ∃ R : NPqCc q X Y,
          (∀ i x y, RPcc.ValidAt (l.queries i) x y true → NPcc.Accepts (R i) x y) ∧
          (∀ i x y, RPcc.ValidAt (l.queries i) x y false → ¬NPcc.Accepts (R i) x y) ∧
          (NPqCc.cost R : ℕ∞) ≤ RPqCc.cost l.queries + q * Nat.clog 2 (t + 1) := by
      intro l ⟨x₀, y₀, hxy₀⟩
      have hcost_l : RPqCc.cost l.queries ≠ ⊤ := by
        have hle : RPqCc.cost l.queries ≤ PParRPcc.cost P := by
          refine le_trans ?_ le_add_self
          rw [← hxy₀]
          exact le_iSup_of_le x₀
            (le_iSup (fun y' : Y => RPqCc.cost (Protocol.run P x₀ y').queries) y₀)
        exact ne_top_of_le_ne_top htop hle
      have hfin_i : ∀ i : Fin q, PublicCoin.depth (l.queries i) ≠ ⊤ := fun i h => by
        have hle : PublicCoin.depth (l.queries i) ≤ RPqCc.cost l.queries :=
          Finset.single_le_sum (f := fun j : Fin q => PublicCoin.depth (l.queries j))
            (fun _ _ => bot_le) (Finset.mem_univ i)
        exact hcost_l (top_le_iff.mp (h ▸ hle))
      choose k hk using fun i => ENat.ne_top_iff_exists.mp (hfin_i i)
      have hex_i : ∀ i : Fin q, ∃ R : NPcc X Y,
          (∀ x y, RPcc.ValidAt (l.queries i) x y true → NPcc.Accepts R x y) ∧
          (∀ x y, RPcc.ValidAt (l.queries i) x y false → ¬NPcc.Accepts R x y) ∧
          NPcc.cost R ≤ k i + Nat.clog 2 (t + 1) := by
        intro i
        let S : Finset (X × Y) :=
          Finset.univ.filter fun p => RPcc.ValidAt (l.queries i) p.1 p.2 true
        let T : Finset (X × Y) :=
          Finset.univ.filter fun p => RPcc.ValidAt (l.queries i) p.1 p.2 false
        obtain ⟨R, hRS, hRT, hRlen⟩ := exists_npCc_cover_of_rpCc (k := k i) (hk i).symm.le S T
          (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => (Finset.mem_filter.mp hp).2)
        refine ⟨R, fun x y h => hRS (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
          fun x y h => hRT (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), ?_⟩
        rw [NPcc.cost_le_iff]
        have hScard : S.card ≤ Fintype.card X * Fintype.card Y := by
          simpa [Fintype.card_prod] using Finset.card_le_univ S
        have ht_le : Nat.clog 2 (S.card + 1) ≤ t :=
          Nat.clog_mono_right 2 (Nat.add_le_add_right hScard 1)
        have hpow : 1 ≤ 2 ^ k i := Nat.one_le_two_pow
        calc R.length + 1
            ≤ Nat.clog 2 (S.card + 1) * 2 ^ k i + 2 ^ k i := by omega
          _ = (Nat.clog 2 (S.card + 1) + 1) * 2 ^ k i := by ring
          _ ≤ (t + 1) * 2 ^ k i := Nat.mul_le_mul_right _ (Nat.add_le_add_right ht_le 1)
          _ ≤ 2 ^ Nat.clog 2 (t + 1) * 2 ^ k i :=
              Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (t + 1))
          _ = 2 ^ (k i + Nat.clog 2 (t + 1)) := by rw [pow_add, mul_comm]
      choose R hRT hRF hRcost using hex_i
      refine ⟨R, hRT, hRF, ?_⟩
      have hsum : NPqCc.cost R ≤ (∑ i : Fin q, k i) + q * Nat.clog 2 (t + 1) := by
        calc ∑ i : Fin q, NPcc.cost (R i)
            ≤ ∑ i : Fin q, (k i + Nat.clog 2 (t + 1)) := Finset.sum_le_sum fun i _ => hRcost i
          _ = (∑ i : Fin q, k i) + q * Nat.clog 2 (t + 1) := by simp [Finset.sum_add_distrib]
      have hRP_eq : RPqCc.cost l.queries = (∑ i : Fin q, k i : ℕ) := by
        simp only [RPqCc.cost_eq_sum, ← hk, Nat.cast_sum]
      rw [hRP_eq]
      exact_mod_cast hsum
    let mapLeaf (l : PParRPccLeaf q X Y) : PParNPccLeaf q X Y :=
      if h : ∃ x y, Protocol.run P x y = l then
        ⟨l.out, (hleaf_fin l h).choose⟩
      else
        ⟨l.out, fun _ => []⟩
    let P' : PParNPcc q X Y := P.map mapLeaf
    have hcomp : PParNPcc.Computes P' F := by
      intro x y b hF
      obtain ⟨v, hv, hvb⟩ := hP x y b hF
      have hex : ∃ x' y', Protocol.run P x' y' = Protocol.run P x y := ⟨x, y, rfl⟩
      have hspec := (hleaf_fin (Protocol.run P x y) hex).choose_spec
      have heq : (fun i => NPcc.eval ((Protocol.run P' x y).queries i) x y) = v := by
        funext i
        simp only [P', Protocol.run_map, mapLeaf, dite_true, hex]
        cases hvi : v i
        · exact (NPcc.eval_eq_false_iff _ _ _).mpr (hspec.2.1 i x y (hvi ▸ hv i))
        · exact (NPcc.eval_eq_true_iff _ _ _).mpr (hspec.1 i x y (hvi ▸ hv i))
      simp only [PParNPcc.eval_eq_run, heq]
      simpa [P', Protocol.run_map, mapLeaf, hex] using hvb
    refine (pParNpCcComplexity_le_of_computes hcomp).trans ?_
    have hsup : (⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P' x y).queries : ℕ∞)) ≤
        (⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).queries) + q * Nat.clog 2 (t + 1) := by
      refine iSup_le fun x => iSup_le fun y => ?_
      have hex : ∃ x' y', Protocol.run P x' y' = Protocol.run P x y := ⟨x, y, rfl⟩
      have hspec := (hleaf_fin (Protocol.run P x y) hex).choose_spec.2.2
      simp only [P', Protocol.run_map, mapLeaf, dite_true, hex]
      exact hspec.trans (add_le_add_left
        (le_iSup_of_le x (le_iSup (fun y' : Y => RPqCc.cost (Protocol.run P x y').queries) y)) _)
    calc PParNPcc.cost P'
        = (P.depth : ℕ∞) + ⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P' x y).queries : ℕ∞) := by
          simp [PParNPcc.cost_eq_add_iSup, P']
      _ ≤ (P.depth : ℕ∞) +
            ((⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).queries) +
              q * Nat.clog 2 (t + 1)) := add_le_add_right hsup _
      _ = PParRPcc.cost P + q * Nat.clog 2 (t + 1) := by rw [← add_assoc]; rfl

/-! ### Quantitative Figure 1 inclusions: `C(q) ≤ P_‖^{C[q]} ≤ C(q+1) ∩ coC(q+1)` -/

/-- `P_‖^{NP[q]cc}` complexity is invariant under complementation. -/
theorem pParNpCcComplexity_neg (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    pParNpCcComplexity q (negPartialComm F) = pParNpCcComplexity q F := by
  have hle : ∀ G : PartialCommFun X Y,
      pParNpCcComplexity q (negPartialComm G) ≤ pParNpCcComplexity q G := by
    intro G
    refine le_pParNpCcComplexity_iff.mpr fun P hP => ?_
    let P' : PParNPcc q X Y := P.map fun l => ⟨fun v => !l.out v, l.queries⟩
    have hcomp : PParNPcc.Computes P' (negPartialComm G) := by
      intro x y b hG
      simp only [negPartialComm_eq_map, Option.map_eq_some_iff] at hG
      obtain ⟨b₀, hGb₀, rfl⟩ := hG
      simpa [PParNPcc.eval_eq_run, P'] using congrArg (!·) (hP x y b₀ hGb₀)
    refine (pParNpCcComplexity_le_of_computes hcomp).trans ?_
    simp [PParNPcc.cost_eq_add_iSup, P']
  exact le_antisymm (hle F) (by simpa using hle (negPartialComm F))

/-- `P_‖^{RP[q]cc}` complexity is invariant under complementation. -/
theorem pParRpCcComplexity_neg (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    pParRpCcComplexity q (negPartialComm F) = pParRpCcComplexity q F := by
  have hle : ∀ G : PartialCommFun X Y,
      pParRpCcComplexity q (negPartialComm G) ≤ pParRpCcComplexity q G := by
    intro G
    refine le_pParRpCcComplexity_iff.mpr fun P hP => ?_
    let P' : PParRPcc q X Y := P.map fun l => ⟨fun v => !l.out v, l.queries⟩
    have hcomp : PParRPcc.Computes P' (negPartialComm G) := by
      intro x y b hG
      simp only [negPartialComm_eq_map, Option.map_eq_some_iff] at hG
      obtain ⟨b₀, hGb₀, rfl⟩ := hG
      obtain ⟨v, hv, hvb⟩ := hP x y b₀ hGb₀
      exact ⟨v, by simpa [P'] using hv, by simpa [P'] using congrArg (!·) hvb⟩
    refine (pParRpCcComplexity_le_of_computes hcomp).trans ?_
    simp [PParRPcc.cost_eq_add_iSup, P']
  exact le_antisymm (hle F) (by simpa using hle (negPartialComm F))

/-- `P_‖^{NP[q]cc}(F) ≤ NP(q)^cc(F)`. -/
theorem pParNpCcComplexity_le_npqCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    pParNpCcComplexity q F ≤ npqCcComplexity q F := by
  refine le_npqCcComplexity_iff.mpr fun P hP => ?_
  let Q : PParNPcc q X Y := .output ⟨delta q, P⟩
  have hcomp : PParNPcc.Computes Q F := fun x y b hF => hP x y b hF
  refine (pParNpCcComplexity_le_of_computes hcomp).trans ?_
  simp only [PParNPcc.cost_eq_add_iSup, Q, Protocol.depth_output, Nat.cast_zero, zero_add,
    Protocol.run_output]
  exact iSup_le fun _ => iSup_le fun _ => le_rfl

/-- `P_‖^{RP[q]cc}(F) ≤ RP(q)^cc(F)`. -/
theorem pParRpCcComplexity_le_rpqCcComplexity (q : ℕ) {X Y : Type*} (F : PartialCommFun X Y) :
    pParRpCcComplexity q F ≤ rpqCcComplexity q F := by
  refine le_rpqCcComplexity_iff.mpr fun P hP => ?_
  let Q : PParRPcc q X Y := .output ⟨delta q, P⟩
  have hcomp : PParRPcc.Computes Q F := fun x y b hF => hP x y b hF
  refine (pParRpCcComplexity_le_of_computes hcomp).trans ?_
  simp only [PParRPcc.cost_eq_add_iSup, Q, Protocol.depth_output, Nat.cast_zero, zero_add,
    Protocol.run_output]
  exact iSup_le fun _ => iSup_le fun _ => le_rfl

/-- `NP(q+1)^cc(F) ≤ (q + 1) · (P^{NP(q)[1]cc}(F) + 1)`. -/
theorem npqCcComplexity_succ_le_pOneNpqCcComplexity (q : ℕ) {X Y : Type*}
    (F : PartialCommFun X Y) :
    npqCcComplexity (q + 1) F ≤ (q + 1 : ℕ) * (pOneNpqCcComplexity q F + 1) := by
  refine le_natCast_mul_pOneNpqCcComplexity_add (by omega) fun P hP => ?_
  by_cases htop : POneNPqCc.cost P = ⊤
  · rw [htop, top_add, ENat.mul_top (by simp)]; exact le_top
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
    let leafRec (i : Fin P.leafCount) (j : Fin (q + 1)) : NPcc X Y :=
      let l := P.leafOutput i
      let L : Set X × Set Y := (P.leafAlice i, P.leafBob i)
      let base : NPcc X Y :=
        if l.negate = false then
          if h : (j : ℕ) < q then l.query ⟨j, h⟩ else []
        else
          if h : (j : ℕ) = 0 then [(Set.univ, Set.univ)] else l.query ⟨(j : ℕ) - 1, by omega⟩
      base.map fun r => (L.1 ∩ r.1, L.2 ∩ r.2)
    let Q : NPqCc (q + 1) X Y := fun j =>
      (List.finRange P.leafCount).flatMap fun i => leafRec i j
    have hacc_Q : ∀ j x y, NPcc.Accepts (Q j) x y ↔
        let l := Protocol.run P x y
        if l.negate = false then
          if h : (j : ℕ) < q then NPcc.Accepts (l.query ⟨j, h⟩) x y else False
        else
          if h : (j : ℕ) = 0 then True else NPcc.Accepts (l.query ⟨(j : ℕ) - 1, by omega⟩) x y := by
      intro j x y
      simp only [NPcc.accepts_iff, Q, List.mem_flatMap, List.mem_finRange, true_and, leafRec,
        List.mem_map]
      constructor
      · rintro ⟨_, ⟨i, r, hr, rfl⟩, ⟨hxL, hxr⟩, ⟨hyL, hyr⟩⟩
        have hli : Protocol.run P x y = P.leafOutput i := Protocol.run_eq_leafOutput hxL hyL
        rw [hli]
        cases hneg : (P.leafOutput i).negate
        · simp only [hneg, ↓reduceIte] at hr ⊢
          by_cases h0 : (j : ℕ) < q
          · simp only [h0, ↓reduceDIte] at hr ⊢
            exact ⟨r, hr, hxr, hyr⟩
          · simp only [h0, ↓reduceDIte] at hr
            cases hr
        · simp only [hneg, Bool.true_eq_false, ↓reduceIte] at hr ⊢
          by_cases h1 : (j : ℕ) = 0
          · simp only [h1, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte] at hr ⊢
            exact ⟨r, hr, hxr, hyr⟩
      · intro h
        set i := P.leaf x y
        have hli : Protocol.run P x y = P.leafOutput i := Protocol.run_eq_leafOutput_leaf P x y
        rw [hli] at h
        cases hneg : (P.leafOutput i).negate
        · simp only [hneg, ↓reduceIte] at h
          by_cases h0 : (j : ℕ) < q
          · simp only [h0, ↓reduceDIte] at h
            obtain ⟨r, hr, hxr, hyr⟩ := h
            exact ⟨(P.leafAlice i ∩ r.1, P.leafBob i ∩ r.2),
              ⟨i, r, by simp [hneg, h0, hr], rfl⟩,
              ⟨Protocol.mem_leafAlice_leaf, hxr⟩, ⟨Protocol.mem_leafBob_leaf, hyr⟩⟩
          · simp only [h0, ↓reduceDIte] at h
        · simp only [hneg, Bool.true_eq_false, ↓reduceIte] at h
          by_cases h1 : (j : ℕ) = 0
          · exact ⟨(P.leafAlice i ∩ Set.univ, P.leafBob i ∩ Set.univ),
              ⟨i, (Set.univ, Set.univ), by simp [hneg, h1], rfl⟩,
              ⟨Protocol.mem_leafAlice_leaf, trivial⟩, ⟨Protocol.mem_leafBob_leaf, trivial⟩⟩
          · simp only [h1, ↓reduceDIte] at h
            obtain ⟨r, hr, hxr, hyr⟩ := h
            exact ⟨(P.leafAlice i ∩ r.1, P.leafBob i ∩ r.2),
              ⟨i, r, by simp [hneg, h1, hr], rfl⟩,
              ⟨Protocol.mem_leafAlice_leaf, hxr⟩, ⟨Protocol.mem_leafBob_leaf, hyr⟩⟩
    have hcomp : NPqCc.Computes Q F := by
      intro x y b hF
      have heval : NPqCc.eval Q x y = POneNPqCc.eval P x y := by
        simp only [NPqCc.eval_eq_delta, POneNPqCc.eval_eq_xor]
        cases hneg : (Protocol.run P x y).negate
        · have hvec : (fun j : Fin (q + 1) => NPcc.eval (Q j) x y) =
              Fin.snoc (fun i : Fin q => NPcc.eval ((Protocol.run P x y).query i) x y) false := by
            funext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · rw [Fin.snoc_last, NPcc.eval_eq_false_iff, hacc_Q]
              simp [hneg]
            · rw [Fin.snoc_castSucc, Bool.eq_iff_iff, NPcc.eval_eq_true_iff, hacc_Q,
                NPcc.eval_eq_true_iff]
              simp [hneg, i.isLt]
          rw [hvec, delta_snoc_false, Bool.false_xor]
        · have hvec : (fun j : Fin (q + 1) => NPcc.eval (Q j) x y) =
              Fin.cons true (fun i : Fin q => NPcc.eval ((Protocol.run P x y).query i) x y) := by
            funext j
            refine Fin.cases ?_ (fun i => ?_) j
            · rw [Fin.cons_zero, NPcc.eval_eq_true_iff, hacc_Q]
              simp [hneg]
            · rw [Fin.cons_succ, Bool.eq_iff_iff, NPcc.eval_eq_true_iff, hacc_Q,
                NPcc.eval_eq_true_iff]
              simp [hneg]
          rw [hvec, delta_cons_true, Bool.true_xor]
      rw [heval]
      exact hP x y b hF
    -- Prune unreachable leaves so each remaining leaf's query cost is bounded by `c - P.depth`.
    let isReach (i : Fin P.leafCount) : Prop := (P.leafAlice i).Nonempty ∧ (P.leafBob i).Nonempty
    classical
    let Q' : NPqCc (q + 1) X Y := fun j =>
      ((List.finRange P.leafCount).filter fun i => decide (isReach i)).flatMap fun i => leafRec i j
    have hQ'eq : ∀ j x y, NPcc.Accepts (Q' j) x y ↔ NPcc.Accepts (Q j) x y := by
      intro j x y
      simp only [NPcc.accepts_iff, Q', Q, List.mem_flatMap, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨r, ⟨i, _, hr⟩, hxr, hyr⟩
        exact ⟨r, ⟨i, hr⟩, hxr, hyr⟩
      · rintro ⟨r, ⟨i, hr⟩, hxr, hyr⟩
        have hreach : isReach i := by
          simp only [leafRec, List.mem_map] at hr
          obtain ⟨_, _, rfl⟩ := hr
          exact ⟨⟨x, hxr.1⟩, ⟨y, hyr.1⟩⟩
        exact ⟨r, ⟨i, hreach, hr⟩, hxr, hyr⟩
    have hcomp' : NPqCc.Computes Q' F := by
      intro x y b hF
      have hev : NPqCc.eval Q' x y = NPqCc.eval Q x y := by
        simp only [NPqCc.eval_eq_delta]
        congr 1
        funext j
        rw [Bool.eq_iff_iff, NPcc.eval_eq_true_iff, NPcc.eval_eq_true_iff, hQ'eq]
      rw [hev]
      exact hcomp x y b hF
    refine (npqCcComplexity_le_of_computes hcomp').trans ?_
    have hcost_Q' : ∀ j : Fin (q + 1), NPcc.cost (Q' j) ≤ c + 1 := by
      intro j
      rw [NPcc.cost_le_iff]
      have hleaf_len : ∀ i : Fin P.leafCount, isReach i →
          (leafRec i j).length ≤ 2 ^ (c - P.depth) := by
        intro i ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have hrun : Protocol.run P x y = P.leafOutput i := Protocol.run_eq_leafOutput hx hy
        have hle_c : P.depth + NPqCc.cost (P.leafOutput i).query ≤ c := by
          have h1 : (P.depth : ℕ∞) + (NPqCc.cost (Protocol.run P x y).query : ℕ∞) ≤
              POneNPqCc.cost P :=
            add_le_add_right (le_iSup_of_le x (le_iSup (fun y' : Y =>
              (NPqCc.cost (Protocol.run P x y').query : ℕ∞)) y)) _
          rw [hrun, ← hc] at h1
          exact_mod_cast h1
        have hbase_len : (leafRec i j).length ≤ 2 ^ NPqCc.cost (P.leafOutput i).query := by
          simp only [leafRec, List.length_map]
          split_ifs with hneg h0
          · have h1 := NPcc.length_add_one_le_two_pow_cost ((P.leafOutput i).query ⟨j, h0⟩)
            have h2 : NPcc.cost ((P.leafOutput i).query ⟨j, h0⟩) ≤
                NPqCc.cost (P.leafOutput i).query :=
              Finset.single_le_sum (f := fun k : Fin q => NPcc.cost ((P.leafOutput i).query k))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            exact (Nat.le_succ _).trans (h1.trans (Nat.pow_le_pow_right (by norm_num) h2))
          · simp
          · simp [Nat.one_le_two_pow]
          · have h1 := NPcc.length_add_one_le_two_pow_cost
              ((P.leafOutput i).query ⟨(j : ℕ) - 1, by omega⟩)
            have h2 : NPcc.cost ((P.leafOutput i).query ⟨(j : ℕ) - 1, by omega⟩) ≤
                NPqCc.cost (P.leafOutput i).query :=
              Finset.single_le_sum (f := fun k : Fin q => NPcc.cost ((P.leafOutput i).query k))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            exact (Nat.le_succ _).trans (h1.trans (Nat.pow_le_pow_right (by norm_num) h2))
        exact hbase_len.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hlen : (Q' j).length ≤ 2 ^ c := by
        have hdep_le : P.depth ≤ c := by
          have h1 : (P.depth : ℕ∞) ≤ POneNPqCc.cost P := le_self_add
          rw [← hc] at h1; exact_mod_cast h1
        simp only [Q', List.length_flatMap]
        calc (((List.finRange P.leafCount).filter fun i => decide (isReach i)).map
                fun i => (leafRec i j).length).sum
            ≤ (((List.finRange P.leafCount).filter fun i => decide (isReach i)).map
                fun _ => 2 ^ (c - P.depth)).sum := by
              exact List.sum_le_sum fun i hi =>
                hleaf_len i (of_decide_eq_true (List.mem_filter.mp hi).2)
          _ = ((List.finRange P.leafCount).filter fun i => decide (isReach i)).length *
                2 ^ (c - P.depth) := by simp
          _ ≤ P.leafCount * 2 ^ (c - P.depth) :=
              Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp))
          _ ≤ 2 ^ P.depth * 2 ^ (c - P.depth) :=
              Nat.mul_le_mul_right _ P.leafCount_le_two_pow_depth
          _ = 2 ^ c := by rw [← pow_add, Nat.add_sub_cancel' hdep_le]
      have hpow : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [pow_succ]; ring
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      omega
    have htot : NPqCc.cost Q' ≤ (q + 1) * (c + 1) := by
      calc ∑ j : Fin (q + 1), NPcc.cost (Q' j)
          ≤ ∑ _j : Fin (q + 1), (c + 1) := Finset.sum_le_sum fun j _ => hcost_Q' j
        _ = (q + 1) * (c + 1) := by simp
    rw [← hc]
    exact_mod_cast htot

/-- Sequence a deterministic protocol `P` with leaf-dependent public-coin protocols `f`. -/
noncomputable def seqDetRPcc {X Y Z : Type*} :
    Protocol X Y Z → (Z → RPcc X Y) → RPcc X Y
  | .output z, f => f z
  | .alice send p₀ p₁, f =>
    (seqDetRPcc p₀ f).bind fun q₀ => (seqDetRPcc p₁ f).map fun q₁ => .alice send q₀ q₁
  | .bob send p₀ p₁, f =>
    (seqDetRPcc p₀ f).bind fun q₀ => (seqDetRPcc p₁ f).map fun q₁ => .bob send q₀ q₁

private theorem seqDetRPcc_support_false {X Y Z : Type*} (P : Protocol X Y Z) (f : Z → RPcc X Y)
    {x : X} {y : Y} (h : RPcc.ValidAt (f (P.run x y)) x y false) :
    ∀ p ∈ (seqDetRPcc P f).support, p.run x y = false := by
  induction P with
  | output z => exact h
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro p hp
    simp only [seqDetRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨q₀, hq₀, q₁, hq₁, rfl⟩ := hp
    cases hx : send x
    · simp only [Protocol.run_alice, hx, Bool.cond_false]
      exact ih₀ (by simpa [Protocol.run_alice, hx] using h) q₀ hq₀
    · simp only [Protocol.run_alice, hx, Bool.cond_true]
      exact ih₁ (by simpa [Protocol.run_alice, hx] using h) q₁ hq₁
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro p hp
    simp only [seqDetRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨q₀, hq₀, q₁, hq₁, rfl⟩ := hp
    cases hy : send y
    · simp only [Protocol.run_bob, hy, Bool.cond_false]
      exact ih₀ (by simpa [Protocol.run_bob, hy] using h) q₀ hq₀
    · simp only [Protocol.run_bob, hy, Bool.cond_true]
      exact ih₁ (by simpa [Protocol.run_bob, hy] using h) q₁ hq₁

private theorem seqDetRPcc_acceptProb {X Y Z : Type*} (P : Protocol X Y Z) (f : Z → RPcc X Y)
    (x : X) (y : Y) :
    (seqDetRPcc P f).toOuterMeasure {p | p.run x y = true} =
      (f (P.run x y)).toOuterMeasure {p | p.run x y = true} := by
  induction P with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [seqDetRPcc, PMF.toOuterMeasure_bind_apply]
    cases hx : send x
    · simp only [Protocol.run_alice, hx, Bool.cond_false]
      have hconst : ∀ q₀, ((seqDetRPcc p₁ f).map fun q₁ => Protocol.alice send q₀ q₁).toOuterMeasure
            {p | p.run x y = true} =
          if q₀.run x y = true then 1 else 0 := by
        intro q₀
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hq₀ : q₀.run x y = true
        · have hpre :
              (fun q₁ => Protocol.alice send q₀ q₁) ⁻¹' {p | p.run x y = true} = Set.univ := by
            ext q₁; simp [Protocol.run_alice, hx, hq₀]
          rw [hpre]; simp [PMF.toOuterMeasure_apply, hq₀]
        · have hpre : (fun q₁ => Protocol.alice send q₀ q₁) ⁻¹' {p | p.run x y = true} = ∅ := by
            ext q₁; simp [Protocol.run_alice, hx, hq₀]
          rw [hpre]; simp [hq₀]
      simp_rw [hconst]
      rw [← ih₀, PMF.toOuterMeasure_apply]
      refine tsum_congr fun q₀ => ?_
      by_cases hq₀ : q₀.run x y = true <;> simp [Set.indicator, hq₀]
    · simp only [Protocol.run_alice, hx, Bool.cond_true]
      have hconst : ∀ q₀, ((seqDetRPcc p₁ f).map fun q₁ => Protocol.alice send q₀ q₁).toOuterMeasure
            {p | p.run x y = true} =
          (seqDetRPcc p₁ f).toOuterMeasure {p | p.run x y = true} := by
        intro q₀
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
        ext q₁; simp [Protocol.run_alice, hx]
      simp_rw [hconst, ENNReal.tsum_mul_right, (seqDetRPcc p₀ f).tsum_coe, one_mul]
      exact ih₁
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [seqDetRPcc, PMF.toOuterMeasure_bind_apply]
    cases hy : send y
    · simp only [Protocol.run_bob, hy, Bool.cond_false]
      have hconst : ∀ q₀, ((seqDetRPcc p₁ f).map fun q₁ => Protocol.bob send q₀ q₁).toOuterMeasure
            {p | p.run x y = true} =
          if q₀.run x y = true then 1 else 0 := by
        intro q₀
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hq₀ : q₀.run x y = true
        · have hpre :
              (fun q₁ => Protocol.bob send q₀ q₁) ⁻¹' {p | p.run x y = true} = Set.univ := by
            ext q₁; simp [Protocol.run_bob, hy, hq₀]
          rw [hpre]; simp [PMF.toOuterMeasure_apply, hq₀]
        · have hpre : (fun q₁ => Protocol.bob send q₀ q₁) ⁻¹' {p | p.run x y = true} = ∅ := by
            ext q₁; simp [Protocol.run_bob, hy, hq₀]
          rw [hpre]; simp [hq₀]
      simp_rw [hconst]
      rw [← ih₀, PMF.toOuterMeasure_apply]
      refine tsum_congr fun q₀ => ?_
      by_cases hq₀ : q₀.run x y = true <;> simp [Set.indicator, hq₀]
    · simp only [Protocol.run_bob, hy, Bool.cond_true]
      have hconst : ∀ q₀, ((seqDetRPcc p₁ f).map fun q₁ => Protocol.bob send q₀ q₁).toOuterMeasure
            {p | p.run x y = true} =
          (seqDetRPcc p₁ f).toOuterMeasure {p | p.run x y = true} := by
        intro q₀
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
        ext q₁; simp [Protocol.run_bob, hy]
      simp_rw [hconst, ENNReal.tsum_mul_right, (seqDetRPcc p₀ f).tsum_coe, one_mul]
      exact ih₁

private theorem depth_seqDetRPcc_le {X Y Z : Type*} (P : Protocol X Y Z) (f : Z → RPcc X Y)
    {d : ℕ∞} (hf : ∀ z, PublicCoin.depth (f z) ≤ d) :
    PublicCoin.depth (seqDetRPcc P f) ≤ P.depth + d := by
  induction P with
  | output z => simpa [seqDetRPcc] using hf z
  | alice send p₀ p₁ ih₀ ih₁ =>
    rw [PublicCoin.depth_le_iff]
    intro p hp
    simp only [seqDetRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨q₀, hq₀, q₁, hq₁, rfl⟩ := hp
    have hd0 : (q₀.depth : ℕ∞) ≤ p₀.depth + d := (PublicCoin.depth_le_depth hq₀).trans ih₀
    have hd1 : (q₁.depth : ℕ∞) ≤ p₁.depth + d := (PublicCoin.depth_le_depth hq₁).trans ih₁
    have hmax : (max q₀.depth q₁.depth : ℕ∞) ≤ (max p₀.depth p₁.depth : ℕ∞) + d := by
      exact max_le (hd0.trans (add_le_add_left (by exact_mod_cast le_max_left _ _) _))
        (hd1.trans (add_le_add_left (by exact_mod_cast le_max_right _ _) _))
    simp only [Protocol.depth_alice, Nat.cast_add, Nat.cast_one]
    calc (max q₀.depth q₁.depth : ℕ∞) + 1
        ≤ ((max p₀.depth p₁.depth : ℕ∞) + d) + 1 := add_le_add_left hmax 1
      _ = ((max p₀.depth p₁.depth : ℕ∞) + 1) + d := by rw [add_right_comm]
  | bob send p₀ p₁ ih₀ ih₁ =>
    rw [PublicCoin.depth_le_iff]
    intro p hp
    simp only [seqDetRPcc, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨q₀, hq₀, q₁, hq₁, rfl⟩ := hp
    have hd0 : (q₀.depth : ℕ∞) ≤ p₀.depth + d := (PublicCoin.depth_le_depth hq₀).trans ih₀
    have hd1 : (q₁.depth : ℕ∞) ≤ p₁.depth + d := (PublicCoin.depth_le_depth hq₁).trans ih₁
    have hmax : (max q₀.depth q₁.depth : ℕ∞) ≤ (max p₀.depth p₁.depth : ℕ∞) + d := by
      exact max_le (hd0.trans (add_le_add_left (by exact_mod_cast le_max_left _ _) _))
        (hd1.trans (add_le_add_left (by exact_mod_cast le_max_right _ _) _))
    simp only [Protocol.depth_bob, Nat.cast_add, Nat.cast_one]
    calc (max q₀.depth q₁.depth : ℕ∞) + 1
        ≤ ((max p₀.depth p₁.depth : ℕ∞) + d) + 1 := add_le_add_left hmax 1
      _ = ((max p₀.depth p₁.depth : ℕ∞) + 1) + d := by rw [add_right_comm]

/-- `RP(q+1)^cc(F) ≤ (q + 1) · P^{RP(q)[1]cc}(F)`. -/
theorem rpqCcComplexity_succ_le_pOneRpqCcComplexity (q : ℕ) {X Y : Type*}
    (F : PartialCommFun X Y) :
    rpqCcComplexity (q + 1) F ≤ (q + 1 : ℕ) * pOneRpqCcComplexity q F := by
  refine le_natCast_mul_pOneRpqCcComplexity (by omega) fun P hP => ?_
  by_cases htop : POneRPqCc.cost P = ⊤
  · rw [htop, ENat.mul_top (by simp)]; exact le_top
  · classical
    set d : ℕ∞ := ⨆ x : X, ⨆ y : Y, RPqCc.cost (Protocol.run P x y).query
    let leafProto (l : POneRPqCcLeaf q X Y) (j : Fin (q + 1)) : RPcc X Y :=
      if _ : ∃ x y, Protocol.run P x y = l then
        if l.negate = false then
          if h : (j : ℕ) < q then l.query ⟨j, h⟩ else PMF.pure (.output false)
        else
          if h : (j : ℕ) = 0 then PMF.pure (.output true) else l.query ⟨(j : ℕ) - 1, by omega⟩
      else
        PMF.pure (.output false)
    let Q : RPqCc (q + 1) X Y := fun j => seqDetRPcc P (fun l => leafProto l j)
    have hcomp : RPqCc.Computes Q F := by
      intro x y b hF
      obtain ⟨v, hv, hvb⟩ := hP x y b hF
      have hex : ∃ x' y', Protocol.run P x' y' = Protocol.run P x y := ⟨x, y, rfl⟩
      cases hneg : (Protocol.run P x y).negate
      · refine ⟨Fin.snoc v false, fun j => ?_, by simpa [hneg] using hvb⟩
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]
          refine seqDetRPcc_support_false P _ ?_
          simp [leafProto, hex, hneg, RPcc.validAt_false_iff]
        · rw [Fin.snoc_castSucc]
          have hlp : leafProto (Protocol.run P x y) i.castSucc =
              (Protocol.run P x y).query i := by
            simp [leafProto, hex, hneg, i.isLt]
          cases hvi : v i
          · exact seqDetRPcc_support_false P _ (hlp.symm ▸ (hvi ▸ hv i))
          · change (1 / 2 : ℝ) ≤
              ((seqDetRPcc P _).toOuterMeasure {p | p.run x y = true}).toReal
            rw [seqDetRPcc_acceptProb, hlp]
            have hv' := hv i
            rw [hvi] at hv'
            exact hv'
      · refine ⟨Fin.cons true v, fun j => ?_, by simpa [hneg] using hvb⟩
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [Fin.cons_zero]
          change (1 / 2 : ℝ) ≤
            ((seqDetRPcc P _).toOuterMeasure {p | p.run x y = true}).toReal
          rw [seqDetRPcc_acceptProb]
          simp [leafProto, hex, hneg]
          norm_num
        · rw [Fin.cons_succ]
          have hlp : leafProto (Protocol.run P x y) i.succ =
              (Protocol.run P x y).query i := by
            simp [leafProto, hex, hneg]
          cases hvi : v i
          · exact seqDetRPcc_support_false P _ (hlp.symm ▸ (hvi ▸ hv i))
          · change (1 / 2 : ℝ) ≤
              ((seqDetRPcc P _).toOuterMeasure {p | p.run x y = true}).toReal
            rw [seqDetRPcc_acceptProb, hlp]
            have hv' := hv i
            rw [hvi] at hv'
            exact hv'
    refine (rpqCcComplexity_le_of_computes hcomp).trans ?_
    have hdepth_j : ∀ j : Fin (q + 1), PublicCoin.depth (Q j) ≤ POneRPqCc.cost P := by
      intro j
      refine depth_seqDetRPcc_le P (fun l => leafProto l j) fun l => ?_
      simp only [leafProto]
      split_ifs with hex hneg h0
      · obtain ⟨x, y, hxy⟩ := hex
        have hle : PublicCoin.depth (l.query ⟨j, h0⟩) ≤ RPqCc.cost l.query :=
          Finset.single_le_sum (f := fun k : Fin q => PublicCoin.depth (l.query k))
            (fun _ _ => bot_le) (Finset.mem_univ _)
        have hsup : RPqCc.cost (Protocol.run P x y).query ≤ d :=
          le_iSup_of_le x (le_iSup (fun y' : Y => RPqCc.cost (Protocol.run P x y').query) y)
        exact hle.trans (hxy ▸ hsup)
      · simp
      · simp
      · obtain ⟨x, y, hxy⟩ := hex
        have hle : PublicCoin.depth (l.query ⟨(j : ℕ) - 1, by omega⟩) ≤ RPqCc.cost l.query :=
          Finset.single_le_sum (f := fun k : Fin q => PublicCoin.depth (l.query k))
            (fun _ _ => bot_le) (Finset.mem_univ _)
        have hsup : RPqCc.cost (Protocol.run P x y).query ≤ d :=
          le_iSup_of_le x (le_iSup (fun y' : Y => RPqCc.cost (Protocol.run P x y').query) y)
        exact hle.trans (hxy ▸ hsup)
      · simp
    calc ∑ j : Fin (q + 1), PublicCoin.depth (Q j)
        ≤ ∑ _j : Fin (q + 1), POneRPqCc.cost P := Finset.sum_le_sum fun j _ => hdepth_j j
      _ = (q + 1 : ℕ) * POneRPqCc.cost P := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Complexity-class inclusions (Figure 1, total and partial) -/

private theorem isPolyLog_clog_card_prod :
    IsPolyLog fun n =>
      (Nat.clog 2 (Nat.clog 2 (Fintype.card (BitString n) * Fintype.card (BitString n) + 1) + 1) :
        ℕ∞) := by
  refine ⟨2, 1, fun n => ?_⟩
  have hcard : Fintype.card (BitString n) * Fintype.card (BitString n) + 1 ≤ 2 ^ (2 * n + 1) := by
    simp only [BitString.card]
    have : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    rw [this, pow_succ]
    have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
    omega
  have h1 : Nat.clog 2 (Fintype.card (BitString n) * Fintype.card (BitString n) + 1) ≤ 2 * n + 1 :=
    Nat.clog_le_of_le_pow hcard
  have h2 : Nat.clog 2 (2 * n + 2) ≤ 2 * Nat.log 2 (n + 2) := by
    have hpow : 2 * n + 2 ≤ 2 ^ (2 * Nat.log 2 (n + 2)) := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
      have hpos : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
      have h1' : Nat.log 2 (n + 2) + 1 ≤ 2 * Nat.log 2 (n + 2) := by omega
      have h2' : 2 * (n + 2) ≤ 2 ^ (Nat.log 2 (n + 2) + 2) := by
        rw [pow_succ']
        have : n + 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := hlt.le
        omega
      -- Use tighter direct bound: `2 * n + 2 ≤ 2 ^ (2 * log₂ (n + 2))`
      by_cases hlog : Nat.log 2 (n + 2) = 1
      · have hn : n + 2 < 2 ^ 2 := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
          rwa [hlog] at this
        rw [hlog]; omega
      · have hlog2 : 2 ≤ Nat.log 2 (n + 2) := by omega
        have hexp : Nat.log 2 (n + 2) + 2 ≤ 2 * Nat.log 2 (n + 2) := by omega
        have h3 := h2'.trans (Nat.pow_le_pow_right (by norm_num) hexp)
        omega
    exact Nat.clog_le_of_le_pow hpow
  have h3 :
      Nat.clog 2 (Nat.clog 2 (Fintype.card (BitString n) * Fintype.card (BitString n) + 1) + 1) ≤
      2 * Nat.log 2 (n + 2) :=
    (Nat.clog_mono_right 2 (Nat.add_le_add_right h1 1)).trans h2
  simpa using (Nat.cast_le (α := ℕ∞)).mpr h3

/-- `NP(q)^cc ⊆ P_‖^{NP[q]cc}` for partial functions. -/
theorem NP_cc_partial_subset_PPar (q : ℕ) : NP_cc_partial q ⊆ PPar_NP_cc_partial q :=
  fun _ hF => hF.mono fun _ => pParNpCcComplexity_le_npqCcComplexity q _

/-- `coNP(q)^cc ⊆ P_‖^{NP[q]cc}` for partial functions. -/
theorem coNP_cc_partial_subset_PPar (q : ℕ) : coNP_cc_partial q ⊆ PPar_NP_cc_partial q := by
  intro F hF
  exact (NP_cc_partial_subset_PPar q hF).mono fun n => by
    rw [← pParNpCcComplexity_neg q (F n)]
    rfl

/-- `P_‖^{NP[q]cc} ⊆ NP(q+1)^cc` for partial functions. -/
theorem PPar_NP_cc_partial_subset_NP_succ (q : ℕ) :
    PPar_NP_cc_partial q ⊆ NP_cc_partial (q + 1) := by
  intro F hF
  have h1 : IsPolyLog fun n => pOneNpqCcComplexity q (F n) :=
    (hF.const_mul (max 1 (q * (q + 2)))).mono fun n => (lemma11_npCc q (F n)).2
  exact ((h1.add (isPolyLog_const 1)).const_mul (q + 1)).mono fun n =>
    npqCcComplexity_succ_le_pOneNpqCcComplexity q (F n)

/-- `P_‖^{NP[q]cc} ⊆ coNP(q+1)^cc` for partial functions. -/
theorem PPar_NP_cc_partial_subset_coNP_succ (q : ℕ) :
    PPar_NP_cc_partial q ⊆ coNP_cc_partial (q + 1) := by
  intro F hF
  refine PPar_NP_cc_partial_subset_NP_succ q ?_
  exact hF.mono fun n => by
    change pParNpCcComplexity q (negPartialComm (F n)) ≤ pParNpCcComplexity q (F n)
    rw [pParNpCcComplexity_neg]

/-- `RP(q)^cc ⊆ P_‖^{RP[q]cc}` for partial functions. -/
theorem RP_cc_partial_subset_PPar (q : ℕ) : RP_cc_partial q ⊆ PPar_RP_cc_partial q :=
  fun _ hF => hF.mono fun _ => pParRpCcComplexity_le_rpqCcComplexity q _

/-- `coRP(q)^cc ⊆ P_‖^{RP[q]cc}` for partial functions. -/
theorem coRP_cc_partial_subset_PPar (q : ℕ) : coRP_cc_partial q ⊆ PPar_RP_cc_partial q := by
  intro F hF
  exact (RP_cc_partial_subset_PPar q hF).mono fun n => by
    rw [← pParRpCcComplexity_neg q (F n)]
    rfl

/-- `P_‖^{RP[q]cc} ⊆ RP(q+1)^cc` for partial functions. -/
theorem PPar_RP_cc_partial_subset_RP_succ (q : ℕ) :
    PPar_RP_cc_partial q ⊆ RP_cc_partial (q + 1) := by
  intro F hF
  have h1 : IsPolyLog fun n => pOneRpqCcComplexity q (F n) :=
    (hF.const_mul (max 1 (q * max 1 q))).mono fun n => (lemma11_rpCc q (F n)).2
  exact (h1.const_mul (q + 1)).mono fun n =>
    rpqCcComplexity_succ_le_pOneRpqCcComplexity q (F n)

/-- `P_‖^{RP[q]cc} ⊆ coRP(q+1)^cc` for partial functions. -/
theorem PPar_RP_cc_partial_subset_coRP_succ (q : ℕ) :
    PPar_RP_cc_partial q ⊆ coRP_cc_partial (q + 1) := by
  intro F hF
  refine PPar_RP_cc_partial_subset_RP_succ q ?_
  exact hF.mono fun n => by
    change pParRpCcComplexity q (negPartialComm (F n)) ≤ pParRpCcComplexity q (F n)
    rw [pParRpCcComplexity_neg]

/-- `RP(q)^cc ⊆ NP(q)^cc` for partial functions. -/
theorem RP_cc_partial_subset_NP_cc_partial (q : ℕ) : RP_cc_partial q ⊆ NP_cc_partial q := by
  intro F hF
  exact (hF.add (isPolyLog_clog_card_prod.const_mul q)).mono fun n =>
    npqCcComplexity_le_rpqCcComplexity_add (F n)

/-- `coRP(q)^cc ⊆ coNP(q)^cc` for partial functions. -/
theorem coRP_cc_partial_subset_coNP_cc_partial (q : ℕ) : coRP_cc_partial q ⊆ coNP_cc_partial q :=
  fun _ hF => RP_cc_partial_subset_NP_cc_partial q hF

/-- `P_‖^{RP[q]cc} ⊆ P_‖^{NP[q]cc}` for partial functions. -/
theorem PPar_RP_cc_partial_subset_PPar_NP_cc_partial (q : ℕ) :
    PPar_RP_cc_partial q ⊆ PPar_NP_cc_partial q := by
  intro F hF
  exact (hF.add (isPolyLog_clog_card_prod.const_mul q)).mono fun n =>
    pParNpCcComplexity_le_pParRpCcComplexity_add (F n)

/-- `NP(q)^cc ⊆ P_‖^{NP[q]cc}` for total functions. -/
theorem NP_cc_total_subset_PPar (q : ℕ) : NP_cc_total q ⊆ PPar_NP_cc_total q :=
  fun _ hF => NP_cc_partial_subset_PPar q hF

/-- `coNP(q)^cc ⊆ P_‖^{NP[q]cc}` for total functions. -/
theorem coNP_cc_total_subset_PPar (q : ℕ) : coNP_cc_total q ⊆ PPar_NP_cc_total q :=
  fun _ hF => coNP_cc_partial_subset_PPar q hF

/-- `P_‖^{NP[q]cc} ⊆ NP(q+1)^cc` for total functions. -/
theorem PPar_NP_cc_total_subset_NP_succ (q : ℕ) : PPar_NP_cc_total q ⊆ NP_cc_total (q + 1) :=
  fun _ hF => PPar_NP_cc_partial_subset_NP_succ q hF

/-- `P_‖^{NP[q]cc} ⊆ coNP(q+1)^cc` for total functions. -/
theorem PPar_NP_cc_total_subset_coNP_succ (q : ℕ) : PPar_NP_cc_total q ⊆ coNP_cc_total (q + 1) :=
  fun _ hF => PPar_NP_cc_partial_subset_coNP_succ q hF

/-- `RP(q)^cc ⊆ P_‖^{RP[q]cc}` for total functions. -/
theorem RP_cc_total_subset_PPar (q : ℕ) : RP_cc_total q ⊆ PPar_RP_cc_total q :=
  fun _ hF => RP_cc_partial_subset_PPar q hF

/-- `coRP(q)^cc ⊆ P_‖^{RP[q]cc}` for total functions. -/
theorem coRP_cc_total_subset_PPar (q : ℕ) : coRP_cc_total q ⊆ PPar_RP_cc_total q :=
  fun _ hF => coRP_cc_partial_subset_PPar q hF

/-- `P_‖^{RP[q]cc} ⊆ RP(q+1)^cc` for total functions. -/
theorem PPar_RP_cc_total_subset_RP_succ (q : ℕ) : PPar_RP_cc_total q ⊆ RP_cc_total (q + 1) :=
  fun _ hF => PPar_RP_cc_partial_subset_RP_succ q hF

/-- `P_‖^{RP[q]cc} ⊆ coRP(q+1)^cc` for total functions. -/
theorem PPar_RP_cc_total_subset_coRP_succ (q : ℕ) : PPar_RP_cc_total q ⊆ coRP_cc_total (q + 1) :=
  fun _ hF => PPar_RP_cc_partial_subset_coRP_succ q hF

/-- `RP(q)^cc ⊆ NP(q)^cc` for total functions. -/
theorem RP_cc_total_subset_NP_cc_total (q : ℕ) : RP_cc_total q ⊆ NP_cc_total q :=
  fun _ hF => RP_cc_partial_subset_NP_cc_partial q hF

/-- `coRP(q)^cc ⊆ coNP(q)^cc` for total functions. -/
theorem coRP_cc_total_subset_coNP_cc_total (q : ℕ) : coRP_cc_total q ⊆ coNP_cc_total q :=
  fun F hF => coRP_cc_partial_subset_coNP_cc_partial q (a := ofTotalFamily F) hF

/-- `P_‖^{RP[q]cc} ⊆ P_‖^{NP[q]cc}` for total functions. -/
theorem PPar_RP_cc_total_subset_PPar_NP_cc_total (q : ℕ) :
    PPar_RP_cc_total q ⊆ PPar_NP_cc_total q :=
  fun _ hF => PPar_RP_cc_partial_subset_PPar_NP_cc_partial q hF

end Papers.lipics_icalp_2020_92
