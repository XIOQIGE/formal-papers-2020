module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.GraphPHP
public import Papers.toc_v016a013.NullstellensatzLifting
public import Papers.toc_v016a013.ProofSystems
public import Papers.toc_v016a013.Translations
public import Papers.toc_v016a013.TriangleLifting
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary 3.5: Exponential Separation of Nullstellensatz from Cutting Planes (`paper.md:142-145`)

This module proves **Corollary 3.5** (`paper.md:144`): explicit `N`-variable, `N^{O(1)}`-clause
CNF contradictions refutable by Nullstellensatz (over any commutative ring, hence any field) in
degree `O(log N)`, yet requiring Cutting Planes refutations of length `2^{N^{Ω(1)}}`.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-- Transport `CNF.RefutableInWidth` along a variable bijection `e : V₁ ≃ V₂`. -/
private theorem refutableInWidth_of_rename {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (e : V₁ ≃ V₂) {F : CNF V₁} {w : ℕ}
    (h : (F.relabel e).RefutableInWidth w) :
    F.RefutableInWidth w := by
  classical
  obtain ⟨ls, hproof, hnil, hw⟩ := h
  have hfilt (c : Clause V₁) (u : V₁) (b : Bool) :
      Clause.relabel e (c.filter fun x => decide (x ≠ (u, b))) =
        (c.relabel e).filter fun x => decide (x ≠ (e u, b)) := by
    induction c with
    | nil => rfl
    | cons a tl ih =>
      simp only [Clause.relabel, List.filter_cons, List.map_cons]
      have hiff : (a ≠ (u, b)) ↔ (Prod.map e id a ≠ (e u, b)) := by
        rcases a with ⟨v, b'⟩
        simp [Prod.map, e.injective.eq_iff]
      by_cases h1 : a ≠ (u, b)
      · have h2 : Prod.map e id a ≠ (e u, b) := hiff.mp h1
        simpa [Clause.relabel, h1, h2] using ih
      · have h2 : ¬ Prod.map e id a ≠ (e u, b) := mt hiff.mpr h1
        simpa [Clause.relabel, h1, h2] using ih
  have hres (c₁ c₂ : Clause V₁) (u : V₁) :
      (c₁.resolvent c₂ u).relabel e = (c₁.relabel e).resolvent (c₂.relabel e) (e u) := by
    simp only [Clause.resolvent, Clause.relabel, List.map_append]
    exact congrArg₂ (· ++ ·) (hfilt c₁ u true) (hfilt c₂ u false)
  have hex : ∃ ls', F.IsProof ls' ∧ ls'.map (Clause.relabel e) = ls := by
    clear hnil hw
    induction hproof with
    | nil => exact ⟨[], .nil, rfl⟩
    | mem _ hc ih =>
      obtain ⟨ls', h', rfl⟩ := ih
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact ⟨c' :: ls', h'.mem hc', rfl⟩
    | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
      obtain ⟨ls', h', rfl⟩ := ih
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp h₂
      obtain ⟨⟨u, b⟩, hu₁, hub⟩ := List.mem_map.mp hv₁
      obtain ⟨⟨u', b'⟩, hu₂, hub'⟩ := List.mem_map.mp hv₂
      simp only [Prod.map, id, Prod.mk.injEq] at hub hub'
      obtain ⟨rfl, rfl⟩ := hub
      obtain ⟨hu', rfl⟩ := hub'
      obtain rfl : u = u' := (e.injective hu').symm
      exact ⟨_ :: ls', h'.resolvent u hc₁ hc₂ hu₁ hu₂, by rw [List.map_cons, hres]⟩
  obtain ⟨ls', h', rfl⟩ := hex
  obtain ⟨c₀, hc₀, hc₀_nil⟩ := List.mem_map.mp hnil
  obtain rfl : c₀ = [] := List.map_eq_nil_iff.mp hc₀_nil
  refine ⟨ls', h', hc₀, fun c hc => ?_⟩
  have hwid : c.width ≤ (c.relabel e).width := by
    refine Finset.card_le_card_of_injOn (Prod.map e id) ?_ ?_
    · intro l hl
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hl))
    · intro a _ b _ hab
      simp only [Prod.map, id, Prod.mk.injEq] at hab
      exact Prod.ext (e.injective hab.1) hab.2
  exact hwid.trans (hw (c.relabel e) (List.mem_map_of_mem hc))

/-- **Corollary 3.5** (`paper.md:144`, `[18, §4.2]`): there exist constants `C_cl, C_deg : ℕ` and
`c > 0` such that for arbitrarily large `N`, there is an unsatisfiable `N`-variable CNF `F` with
at most `N ^ C_cl` clauses that:
1. is refutable by Nullstellensatz over **every** commutative ring `R` (in particular, every field
   of every characteristic) in degree at most `C_deg * Nat.clog 2 N + C_deg = O(log N)`, and
2. requires Cutting Planes refutations of length at least `2 ^ (N ^ c)`. -/
theorem corollary_3_5.{u} :
    ∃ (C_cl C_deg : ℕ) (c : ℝ), 0 < c ∧
      ∀ n₀ : ℕ, ∃ (N : ℕ) (F : CNF (Fin N)),
        n₀ ≤ N ∧
        F.length ≤ N ^ C_cl ∧
        ¬ F.Satisfiable ∧
        (∀ (R : Type u) [CommRing R],
          NS.RefutableInDegree (F.toBoolPolys R ++ boolAxioms (Fin N) R)
            (C_deg * Nat.clog 2 N + C_deg)) ∧
        (∀ s : ℕ, CuttingPlanes.RefutableInSize F.toIneqs s →
          (2 : ℝ) ^ ((N : ℝ) ^ c) ≤ (s : ℝ)) := by
  classical
  let ten10 : ℕ := 10 ^ 10
  let ten1250 : ℕ := ten10 ^ 125
  let ten7500 : ℕ := ten1250 ^ 6
  have hten10_le : ten10 ≤ ten7500 := by
    have h1 : ten10 ≤ ten1250 := Nat.le_self_pow (by decide) ten10
    exact h1.trans (Nat.le_self_pow (by decide) ten1250)
  refine ⟨123, 250, 1 / 722, by norm_num, fun n₀ => ?_⟩
  let n : ℕ := max n₀ ten7500
  have hn_ge : ten7500 ≤ n := le_max_right _ _
  have hn_n₀ : n₀ ≤ n := le_max_left _ _
  have hn_ten10 : 10 ^ 10 ≤ n := hten10_le.trans hn_ge
  have hn12 : 12 ≤ n := (by norm_num : 12 ≤ 10 ^ 10).trans hn_ten10
  obtain ⟨G, hE_lb, hE_ub, hL, hR, hpath, hexp⟩ := exists_expander_bipartitePHP n (by omega)
  let nE : ℕ := G.edges.card
  have hnE_lb : n ≤ nE := hE_lb
  have hnE_ub : nE ≤ 122 * n := hE_ub
  have hnE_32768 : 32768 ≤ nE :=
    ((by norm_num : 32768 ≤ 10 ^ 10).trans hn_ten10).trans hnE_lb
  let eE : {e : Fin (n + 1) × Fin n // e ∈ G.edges} ≃ Fin nE :=
    Fintype.equivOfCardEq (by simp [nE])
  let F₀ : CNF (Fin nE) := G.formula.relabel eE
  have hF₀_var_nodup : ∀ c ∈ F₀, (c.map Prod.fst).Nodup := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hnd := G.formula_var_nodup c₀ hc₀
    have hmap : (c₀.relabel eE).map Prod.fst = (c₀.map Prod.fst).map eE := by
      simp [Clause.relabel, List.map_map]
    rw [hmap]
    exact hnd.map eE.injective
  have hF₀_len_clause : ∀ c ∈ F₀, c.length ≤ 122 := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    simpa [Clause.length_relabel] using (G.formula_nodup_and_length (by decide) hL hR c₀ hc₀).2
  let m : ℕ := nE ^ 720
  have hm1 : 1 ≤ m := by dsimp only [m]; exact one_le_pow₀ (by omega)
  let N : ℕ := 3 * m * nE
  have hN_eq : N = 3 * nE ^ 721 := by
    simp only [N, m]; rw [show (721 : ℕ) = 720 + 1 by decide, pow_add, pow_one]; ring
  have hcard_lifted : Fintype.card (LiftedVar nE m) = N := card_liftedVar nE m
  let eVar : LiftedVar nE m ≃ Fin N := Fintype.equivOfCardEq (by simp [hcard_lifted])
  let F : CNF (Fin N) := (unaryLiftedCNF m F₀).relabel eVar
  have hN_ge_n₀ : n₀ ≤ N := by
    have h1 : nE ≤ m * nE := Nat.le_mul_of_pos_left nE (by omega)
    have h2 : m * nE ≤ 3 * (m * nE) := Nat.le_mul_of_pos_left _ (by decide)
    have : N = 3 * (m * nE) := by dsimp only [N]; ring
    omega
  have hF_len : F.length ≤ N ^ 123 := by
    have hflat_bound : (F₀.flatMap (liftClausesOf (m := m))).length ≤ F₀.length * m ^ 122 := by
      have hgen : ∀ (L : CNF (Fin nE)), (∀ c ∈ L, c.length ≤ 122) →
          (L.flatMap (liftClausesOf (m := m))).length ≤ L.length * m ^ 122 := by
        intro L hLlen
        induction L with
        | nil => simp
        | cons c tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
          have hc1 : (liftClausesOf (m := m) c).length ≤ m ^ 122 := by
            rw [liftClausesOf_length]
            have hded : c.dedup.length ≤ 122 :=
              (List.Sublist.length_le (List.dedup_sublist c)).trans (hLlen c List.mem_cons_self)
            exact Nat.pow_le_pow_right hm1 hded
          have htl := ih fun c' hc' => hLlen c' (List.mem_cons_of_mem _ hc')
          omega
      exact hgen F₀ hF₀_len_clause
    have hF₀_len : F₀.length ≤ 45000 * nE := by
      have h1 : F₀.length = G.formula.length := List.length_map _
      have h2 := G.formula_length_le hL hR
      omega
    have htotal : F.length ≤ nE * m + 45000 * nE * m ^ 122 := by
      have h1 : F.length = (unaryLiftedCNF m F₀).length := List.length_map _
      rw [h1, unaryLiftedCNF_length]
      have h2 := hflat_bound.trans (Nat.mul_le_mul_right (m ^ 122) hF₀_len)
      omega
    have h45001 : 45001 ≤ nE :=
      ((by norm_num : 45001 ≤ 10 ^ 10).trans hn_ten10).trans hnE_lb
    have h1_le_m121 : m ≤ m ^ 122 := Nat.le_self_pow (by decide) m
    have hnE_le_m : nE ≤ m := by
      dsimp only [m]
      exact le_self_pow₀ (by omega) (by decide)
    have h1_le_nE122 : 1 ≤ nE ^ 122 := Nat.one_le_pow 122 nE (by omega)
    calc F.length ≤ nE * m + 45000 * nE * m ^ 122 := htotal
      _ ≤ nE * m ^ 122 + 45000 * nE * m ^ 122 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left nE h1_le_m121) _
      _ = 45001 * nE * m ^ 122 := by ring
      _ ≤ (nE * nE) * m ^ 122 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right nE h45001)
      _ ≤ (m * nE) * (m ^ 122 * nE ^ 122) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right nE hnE_le_m)
            (Nat.le_mul_of_pos_right _ h1_le_nE122)
      _ = (m * nE) ^ 123 := by rw [← mul_pow, ← pow_succ']
      _ ≤ (3 * (m * nE)) ^ 123 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) 123
      _ = N ^ 123 := by dsimp only [N]; ring_nf
  have hNS : ∀ (R : Type u) [CommRing R],
      NS.RefutableInDegree (F.toBoolPolys R ++ boolAxioms (Fin N) R)
        (250 * Nat.clog 2 N + 250) := by
    intro R _
    have hbase : NS.RefutableInDegree (G.formula.toBoolPolys R) 122 :=
      ns_refutableInDegree_ontoFuncGraphPHP (R := R) (by decide) G hL hR
    have hF₀_ns : NS.RefutableInDegree (F₀.toBoolPolys R) 122 :=
      ns_refutableInDegree_rename (R := R) eE hbase
    have hlifted_ns : NS.RefutableInDegree ((unaryLiftedCNF m F₀).toBoolPolys R)
        (122 * (Nat.clog 2 m + 2)) :=
      ns_refutableInDegree_unaryLifted (R := R) hm1 hF₀_var_nodup hF₀_ns
    have hF_ns : NS.RefutableInDegree (F.toBoolPolys R) (122 * (Nat.clog 2 m + 2)) :=
      ns_refutableInDegree_rename (R := R) eVar hlifted_ns
    have hm_le_N : m ≤ N := by
      have : m ≤ 3 * m := Nat.le_mul_of_pos_left m (by decide)
      exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hclog : Nat.clog 2 m ≤ Nat.clog 2 N := Nat.clog_mono_right 2 hm_le_N
    exact hF_ns.mono (fun _ h => List.mem_append_left _ h) (by omega)
  have hF_unsat : ¬ F.Satisfiable := by
    have hnsZ := hNS (ULift.{u} ℤ)
    obtain ⟨P, hP, _⟩ := hnsZ
    exact CNF.not_satisfiable_of_ns hP
  have hCP : ∀ s : ℕ, CuttingPlanes.RefutableInSize F.toIneqs s →
      (2 : ℝ) ^ ((N : ℝ) ^ (1 / 722 : ℝ)) ≤ (s : ℝ) := by
    intro s hs
    let k : ℕ := n / 2160001
    have hten10_sq : 2160001 * 2160001 ≤ ten10 ^ 2 := by
      have : 2160001 ≤ ten10 := by dsimp only [ten10]; norm_num
      rw [sq]
      exact Nat.mul_le_mul this this
    have hten10_sq_le_n : ten10 ^ 2 ≤ n := by
      have h1 : ten10 ^ 2 ≤ ten1250 :=
        Nat.pow_le_pow_right (by dsimp only [ten10]; norm_num) (by decide : 2 ≤ 125)
      exact (h1.trans (Nat.le_self_pow (by decide) ten1250)).trans hn_ge
    have hk_lt : (k : ℝ) + 1 < (n : ℝ) / (120 * 18000) := by
      have hk_mul : k * 2160001 ≤ n := Nat.div_mul_le_self n 2160001
      have hk_big : 2160000 < k := by
        have h2 : 2160001 * 2160001 ≤ n := hten10_sq.trans hten10_sq_le_n
        have h3 : 2160001 ≤ k := (Nat.le_div_iff_mul_le (by decide)).mpr h2
        omega
      have hk_r : (k : ℝ) * 2160001 ≤ (n : ℝ) := by exact_mod_cast hk_mul
      have hk_big_r : (2160000 : ℝ) < (k : ℝ) := by exact_mod_cast hk_big
      linarith
    have hdup : CNF.DuplicatorStrategy G.formula k :=
      duplicatorStrategy_ontoFuncGraphPHP hn12 G hpath hexp hk_lt
    have hk_pos : 1 ≤ k := by
      have h1 : 2160001 ≤ 10 ^ 10 := by norm_num
      have h2 : 2160001 ≤ n := h1.trans hn_ten10
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hnot_w : ¬ G.formula.RefutableInWidth (k - 1) := by
      have hdup' : CNF.DuplicatorStrategy G.formula (k - 1 + 1) :=
        (Nat.sub_add_cancel hk_pos).symm ▸ hdup
      exact hdup'.not_refutableInWidth
    have hF₀_unsat : ¬ F₀.Satisfiable := by
      have hnsZ := ns_refutableInDegree_rename (R := ℤ) eE
        (ns_refutableInDegree_ontoFuncGraphPHP (R := ℤ) (by decide) G hL hR)
      obtain ⟨P, hP, _⟩ := hnsZ.mono (fun _ h => List.mem_append_left _ h) le_rfl
      exact CNF.not_satisfiable_of_ns hP
    let w := conjWidth (cnfSearch F₀)
    have hw_ge_k : k ≤ w := by
      by_contra hlt
      push Not at hlt
      obtain ⟨D⟩ := exists_conjDAG_of_conjWidth (isTotal_cnfSearch hF₀_unsat)
      have hrefF₀ : F₀.RefutableInWidth w := refutableInWidth_iff_exists_conjDAG.mpr ⟨D⟩
      have hrefG : G.formula.RefutableInWidth w := refutableInWidth_of_rename eE hrefF₀
      obtain ⟨ls, hp, hnil, hwl⟩ := hrefG
      exact hnot_w ⟨ls, hp, hnil, fun c hc => (hwl c hc).trans (by omega)⟩
    let evA : Fin (2 * m * nE) ≃ (Fin nE × Fin m) ⊕ (Fin nE × Fin m) :=
      Fintype.equivOfCardEq (by simp; ring)
    let evB : Fin (m * nE) ≃ Fin nE × Fin m :=
      Fintype.equivOfCardEq (by simp; ring)
    let ePart : Fin (2 * m * nE) ⊕ Fin (m * nE) ≃ Fin N :=
      (Equiv.sumCongr evA evB).trans eVar
    have htri1 : (nE : ℝ) ^ ((w : ℝ) / 4) ≤ (triDAG (composeInd m (cnfSearch F₀)) : ℝ) :=
      (theorem_3_3 hnE_32768 (isTotal_cnfSearch hF₀_unsat)).1
    have htri2 : triDAG (composeInd m (cnfSearch F₀)) ≤
        triDAG (bipartitionSearch ePart (cnfSearch F)) := by
      have hev_eq : (Equiv.sumCongr evA.symm evB.symm).trans ePart = eVar := by
        ext x; cases x <;> simp [ePart]
      have hF_eq2 : F = (unaryLiftedCNF m F₀).relabel
          ((Equiv.sumCongr evA.symm evB.symm).trans ePart) := by
        rw [hev_eq]
      rw [hF_eq2]
      exact triDAG_composeInd_le_unaryLifted hm1 hF₀_unsat ePart evA evB
    have htri3 : triDAG (bipartitionSearch ePart (cnfSearch F)) ≤ s :=
      triDAG_bipartition_le_of_cuttingPlanes ePart hs
    have hcomb : (nE : ℝ) ^ ((w : ℝ) / 4) ≤ (s : ℝ) :=
      htri1.trans (Nat.cast_le.mpr (htri2.trans htri3))
    have h2_10 : (2 : ℝ) ^ (10 : ℝ) ≤ (nE : ℝ) := by
      have : (2 : ℝ) ^ (10 : ℕ) = 1024 := by norm_num
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, this]
      exact_mod_cast (by omega : 1024 ≤ nE)
    have hN_pow_bound : (N : ℝ) ≤ ((n : ℝ) / (10 ^ 7 : ℝ)) ^ (722 : ℕ) := by
      let B : ℕ := 10 ^ 3
      have hN_ub : N ≤ B ^ 722 * n ^ 721 := by
        have h1 : nE ≤ B * n := hnE_ub.trans (Nat.mul_le_mul_right n (by dsimp only [B]; decide))
        have h2 : nE ^ 721 ≤ (B * n) ^ 721 := pow_le_pow_left₀ (Nat.zero_le _) h1 721
        have h3 : 3 ≤ B := by dsimp only [B]; decide
        calc N = 3 * nE ^ 721 := hN_eq
          _ ≤ B * (B * n) ^ 721 := Nat.mul_le_mul h3 h2
          _ = (B * B ^ 721) * n ^ 721 := by rw [mul_pow, ← mul_assoc]
          _ = B ^ 722 * n ^ 721 := by rw [← pow_succ']
      have hconst_nat : B ^ 722 * (10 ^ 7) ^ 722 ≤ n := by
        have hB10 : B * 10 ^ 7 = ten10 := by dsimp only [B, ten10]; norm_num
        have hpow_le : ∀ t : ℕ, 1 ≤ t → t ^ 722 ≤ (t ^ 125) ^ 6 := by
          intro t ht
          have h722 : (722 : ℕ) = 120 * 6 + 2 := by decide
          have h125 : (125 : ℕ) = 120 + 5 := by decide
          have ht2 : t ^ 2 ≤ (t ^ 5) ^ 6 :=
            (Nat.pow_le_pow_right ht (by decide : 2 ≤ 5)).trans (Nat.le_self_pow (by decide) _)
          calc t ^ 722 = t ^ (120 * 6 + 2) := by rw [h722]
            _ = (t ^ 120) ^ 6 * t ^ 2 := by rw [pow_add, pow_mul]
            _ ≤ (t ^ 120) ^ 6 * (t ^ 5) ^ 6 := Nat.mul_le_mul_left _ ht2
            _ = (t ^ 120 * t ^ 5) ^ 6 := (mul_pow _ _ 6).symm
            _ = (t ^ 125) ^ 6 := by rw [← pow_add, ← h125]
        calc B ^ 722 * (10 ^ 7) ^ 722 = (B * 10 ^ 7) ^ 722 := (mul_pow _ _ 722).symm
          _ = ten10 ^ 722 := by rw [hB10]
          _ ≤ ten7500 := hpow_le ten10 (by dsimp only [ten10]; norm_num)
          _ ≤ n := hn_ge
      have hN_r : (N : ℝ) ≤ (B : ℝ) ^ 722 * (n : ℝ) ^ 721 := by exact_mod_cast hN_ub
      have hc_r : (B : ℝ) ^ 722 * ((10 ^ 7 : ℝ) ^ 722) ≤ (n : ℝ) := by exact_mod_cast hconst_nat
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc (N : ℝ) * (10 ^ 7 : ℝ) ^ 722
          ≤ ((B : ℝ) ^ 722 * (n : ℝ) ^ 721) * (10 ^ 7 : ℝ) ^ 722 := by gcongr
        _ = ((B : ℝ) ^ 722 * (10 ^ 7 : ℝ) ^ 722) * (n : ℝ) ^ 721 := by rw [mul_right_comm]
        _ ≤ (n : ℝ) * (n : ℝ) ^ 721 := by gcongr
        _ = (n : ℝ) ^ 722 := (pow_succ' (n : ℝ) 721).symm
    have hN_root : (N : ℝ) ^ (1 / 722 : ℝ) ≤ (n : ℝ) / (10 ^ 7 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_pow_bound (by norm_num : (0 : ℝ) ≤
        1 / 722)
      rw [← Real.rpow_natCast ((n : ℝ) / (10 ^ 7 : ℝ)) 722, ← Real.rpow_mul (by positivity)] at h1
      have h722 : ((722 : ℕ) : ℝ) * (1 / 722 : ℝ) = 1 := by norm_num
      rwa [h722, Real.rpow_one] at h1
    have hw_exp : (n : ℝ) / (10 ^ 7 : ℝ) ≤ 10 * ((w : ℝ) / 4) := by
      have hk_ge : (n : ℝ) / 2160001 - 1 ≤ (k : ℝ) := by
        have hlt : n < (k + 1) * 2160001 := by
          have h := Nat.lt_div_mul_add (a := n) (b := 2160001) (by decide)
          change n < k * 2160001 + 2160001 at h
          omega
        have hlt_r : (n : ℝ) < ((k : ℝ) + 1) * 2160001 := by exact_mod_cast hlt
        linarith
      have hwk : (k : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge_k
      have hn_big : (10 ^ 7 : ℝ) ≤ (n : ℝ) := by
        have : 10 ^ 7 ≤ n := (by norm_num : 10 ^ 7 ≤ 10 ^ 10).trans hn_ten10
        exact_mod_cast this
      linarith
    have hpow_le : (2 : ℝ) ^ ((N : ℝ) ^ (1 / 722 : ℝ)) ≤ (nE : ℝ) ^ ((w : ℝ) / 4) := by
      calc (2 : ℝ) ^ ((N : ℝ) ^ (1 / 722 : ℝ))
          ≤ (2 : ℝ) ^ (10 * ((w : ℝ) / 4)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (hN_root.trans hw_exp)
        _ = ((2 : ℝ) ^ (10 : ℝ)) ^ ((w : ℝ) / 4) := by rw [Real.rpow_mul (by norm_num)]
        _ ≤ (nE : ℝ) ^ ((w : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h2_10 (by positivity)
    exact hpow_le.trans hcomb
  exact ⟨N, F, hN_ge_n₀, hF_len, hF_unsat, hNS, hCP⟩

end Papers.toc_v016a013
