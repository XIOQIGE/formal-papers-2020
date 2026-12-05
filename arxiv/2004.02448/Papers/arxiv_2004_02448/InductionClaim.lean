module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "A limitation on the KPT
   interpolation", arXiv:2004.02448, https://arxiv.org/abs/2004.02448, DOI:
   https://doi.org/10.23638/lmcs-16(3:9)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_02448.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Claim 1 and Semantic Disjunct Analysis for the KPT Induction Formula

Formalizes the semantic evaluation of `kptInductionDisjuncts` on hybrid block inputs
`w : Fin m → Fin n → Bool` (showing unique tautology membership on `hybridSet U Vset n m i` and
local coordinate-dependent falsification witnesses) together with Claim 1
(`limitation-lmcs.tex`, lines 216–219) via `ContainsLK32` and its Remark (3)
modus-ponens variant via `ContainsCutFreeLK` and `HasPolyModusPonens`.
-/

public section

namespace Papers.arxiv_2004_02448

open BooleanCircuit BooleanCircuit.Formula Computability ProofComplexity

/-! ## Semantic Evaluation and Local Falsification on `kptInductionDisjuncts` -/

private lemma getElem_ofFn_flattenCoords {m n : ℕ} (w : Fin m → Fin n → Bool)
    (i : Fin m) (j : Fin n) (hidx : i.val * n + j.val < (List.ofFn (flattenCoords w)).length) :
    (List.ofFn (flattenCoords w))[i.val * n + j.val] = w i j := by
  have hlt : i.val * n + j.val < m * n := by simpa using hidx
  have heq : (⟨i.val * n + j.val, hlt⟩ : Fin (m * n)) = finProdFinEquiv (i, j) := by
    ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring
  rw [List.getElem_ofFn, heq, flattenCoords_finProdFinEquiv]

/-- Auxiliary assignment embedding `y : Fin (W_U.auxCount n) → Bool` into the block-`i`
`U`-variables `[m * n + i * (aU + aV), m * n + i * (aU + aV) + aU)`. -/
def uWitnessEnv (n m aU aV i : ℕ) (y : Fin aU → Bool) (v : ℕ) : Bool :=
  if h : m * n + i * (aU + aV) ≤ v ∧ v < m * n + i * (aU + aV) + aU then
    y ⟨v - (m * n + i * (aU + aV)), by omega⟩
  else false

/-- Auxiliary assignment embedding `z : Fin aV → Bool` into the block-`i` `V`-variables
`[m * n + i * (aU + aV) + aU, m * n + (i + 1) * (aU + aV))`. -/
def vWitnessEnv (n m aU aV i : ℕ) (z : Fin aV → Bool) (v : ℕ) : Bool :=
  if h : m * n + i * (aU + aV) + aU ≤ v ∧ v < m * n + (i + 1) * (aU + aV) then
    z ⟨v - (m * n + i * (aU + aV) + aU), by rw [Nat.add_one_mul] at h; omega⟩
  else false

/-- Evaluating `(kptUFormula W_U W_V n m i.val).substPrefix (List.ofFn (flattenCoords w))`
reduces directly to `W_U.formula n` evaluated at `tseitinEnv (w i) y`. -/
theorem eval_kptUFormula_substPrefix {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m : ℕ}
    (w : Fin m → Fin n → Bool) (i : Fin m) (σ : ℕ → Bool) :
    ((kptUFormula W_U W_V n m i.val).substPrefix (List.ofFn (flattenCoords w))).eval σ =
      (W_U.formula n).eval
        (tseitinEnv (w i) fun r : Fin (W_U.auxCount n) ↦
          σ (m * n + i.val * (W_U.auxCount n + W_V.auxCount n) + r.val)) := by
  rw [eval_substPrefix, kptUFormula_def, eval_mapInput]
  refine eval_congr_vars _ fun v hv ↦ ?_
  have hvlt := W_U.vars_formula_lt n hv
  by_cases hvn : v < n
  · have hlt : i.val * n + v < m * n := by
      calc i.val * n + v < i.val * n + n := Nat.add_lt_add_left hvn _
        _ = (i.val + 1) * n := by rw [Nat.add_one_mul]
        _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
    simp only [Function.comp_apply, varU_of_lt hvn]
    split_ifs with hltA
    · rw [getElem_ofFn_flattenCoords w i ⟨v, hvn⟩ hltA]
      exact (tseitinEnv_left (w i) _ ⟨v, hvn⟩).symm
    · exact absurd (by simpa using hlt) hltA
  · have hge : n ≤ v := Nat.not_lt.mp hvn
    have haux : v - n < W_U.auxCount n := by omega
    simp only [Function.comp_apply, varU_of_le hge]
    split_ifs with hltA
    · simp only [List.length_ofFn] at hltA; omega
    · simpa [show n + (v - n) = v by omega] using
        (tseitinEnv_right (w i) (fun r : Fin (W_U.auxCount n) ↦
          σ (m * n + i.val * (W_U.auxCount n + W_V.auxCount n) + r.val)) ⟨v - n, haux⟩).symm

/-- Evaluating `(kptVFormula W_U W_V n m i.val).substPrefix (List.ofFn (flattenCoords w))`
reduces directly to `W_V.formula n` evaluated at `tseitinEnv (w i) z`. -/
theorem eval_kptVFormula_substPrefix {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m : ℕ}
    (w : Fin m → Fin n → Bool) (i : Fin m) (σ : ℕ → Bool) :
    ((kptVFormula W_U W_V n m i.val).substPrefix (List.ofFn (flattenCoords w))).eval σ =
      (W_V.formula n).eval
        (tseitinEnv (w i) fun r : Fin (W_V.auxCount n) ↦
          σ (m * n + i.val * (W_U.auxCount n + W_V.auxCount n) + W_U.auxCount n + r.val)) := by
  rw [eval_substPrefix, kptVFormula_def, eval_mapInput]
  refine eval_congr_vars _ fun v hv ↦ ?_
  have hvlt := W_V.vars_formula_lt n hv
  by_cases hvn : v < n
  · have hlt : i.val * n + v < m * n := by
      calc i.val * n + v < i.val * n + n := Nat.add_lt_add_left hvn _
        _ = (i.val + 1) * n := by rw [Nat.add_one_mul]
        _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
    simp only [Function.comp_apply, varV_of_lt hvn]
    split_ifs with hltA
    · rw [getElem_ofFn_flattenCoords w i ⟨v, hvn⟩ hltA]
      exact (tseitinEnv_left (w i) _ ⟨v, hvn⟩).symm
    · exact absurd (by simpa using hlt) hltA
  · have hge : n ≤ v := Nat.not_lt.mp hvn
    have haux : v - n < W_V.auxCount n := by omega
    simp only [Function.comp_apply, varV_of_le hge]
    split_ifs with hltA
    · simp only [List.length_ofFn] at hltA; omega
    · simpa [show n + (v - n) = v by omega] using
        (tseitinEnv_right (w i) (fun r : Fin (W_V.auxCount n) ↦
          σ (m * n + i.val * (W_U.auxCount n + W_V.auxCount n) + W_U.auxCount n + r.val))
          ⟨v - n, haux⟩).symm

/-- On `uWitnessEnv`, `kptUFormula.substPrefix` recovers `(W_U.formula n).eval` at
`tseitinEnv (w i) y`. -/
lemma eval_kptUFormula_substPrefix_uWitnessEnv {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m : ℕ}
    (w : Fin m → Fin n → Bool) (i : Fin m) (y : Fin (W_U.auxCount n) → Bool) :
    ((kptUFormula W_U W_V n m i.val).substPrefix (List.ofFn (flattenCoords w))).eval
        (uWitnessEnv n m (W_U.auxCount n) (W_V.auxCount n) i.val y) =
      (W_U.formula n).eval (tseitinEnv (w i) y) := by
  rw [eval_kptUFormula_substPrefix]
  congr 1; congr 1; ext r
  simp [uWitnessEnv, r.isLt]

/-- On `vWitnessEnv`, `kptVFormula.substPrefix` recovers `(W_V.formula n).eval` at
`tseitinEnv (w i) z`. -/
lemma eval_kptVFormula_substPrefix_vWitnessEnv {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m : ℕ}
    (w : Fin m → Fin n → Bool) (i : Fin m) (z : Fin (W_V.auxCount n) → Bool) :
    ((kptVFormula W_U W_V n m i.val).substPrefix (List.ofFn (flattenCoords w))).eval
        (vWitnessEnv n m (W_U.auxCount n) (W_V.auxCount n) i.val z) =
      (W_V.formula n).eval (tseitinEnv (w i) z) := by
  rw [eval_kptVFormula_substPrefix]
  congr 1; congr 1; ext r
  have hr : m * n + i.val * (W_U.auxCount n + W_V.auxCount n) + W_U.auxCount n + r.val <
      m * n + (i.val + 1) * (W_U.auxCount n + W_V.auxCount n) := by
    rw [Nat.add_one_mul]; have := r.isLt; omega
  simp [vWitnessEnv, hr]

private lemma eval_substPrefix_map_env {φ : Formula ℕ} {a : List Bool} {σ : ℕ → Bool} :
    (φ.substPrefix a).eval (envOfList (yVarsList a.length φ) ((yVarsList a.length φ).map σ)) =
      (φ.substPrefix a).eval σ :=
  eval_congr_vars _ fun _ hv ↦ envOfList_map_eq _ σ (mem_yVarsList.mpr (mem_vars_substPrefix.mp hv))

/-- Any string `x ∈ U_n` induces a fixed counterexample list `b` (depending only on `x` and `j`)
falsifying disjunct `j` whenever `j = 0` (at block `0`) or `1 ≤ j < m` (at block `j`). -/
theorem exists_falsify_kptDisj_of_mem_U {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m j : ℕ} (hjm : j < m)
    {x : Fin n → Bool} (hx : List.ofFn x ∈ U) :
    ∃ b : List Bool,
      b.length = (yVarsList (m * n) ((kptInductionDisjuncts W_U W_V n m)[j]'(by
        rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega))).length ∧
      ∀ w : Fin m → Fin n → Bool, w ⟨j, hjm⟩ = x →
        (((kptInductionDisjuncts W_U W_V n m)[j]'(by
            rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega)).substPrefix
          (List.ofFn (flattenCoords w))).eval (envOfList (yVarsList (m * n)
            ((kptInductionDisjuncts W_U W_V n m)[j]'(by
              rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega))) b) = false := by
  obtain ⟨y, hy⟩ := (W_U.exists_eval_formula_iff n x).mpr hx
  let Ds := kptInductionDisjuncts W_U W_V n m
  have hjlen : j < Ds.length := by rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega
  let σ := uWitnessEnv n m (W_U.auxCount n) (W_V.auxCount n) j y
  refine ⟨(yVarsList (m * n) Ds[j]).map σ, by simp [Ds], fun w hw ↦ ?_⟩
  have hmap := eval_substPrefix_map_env (φ := Ds[j]) (a := List.ofFn (flattenCoords w)) (σ := σ)
  simp only [List.length_ofFn, Ds] at hmap
  rw [hmap]
  have hUfalse : (((kptUFormula W_U W_V n m j).compl).substPrefix
      (List.ofFn (flattenCoords w))).eval σ = false := by
    rw [substPrefix_def, substBool_def]
    simp only [← substPrefix_def, eval_compl]
    have hev := eval_kptUFormula_substPrefix_uWitnessEnv W_U W_V w ⟨j, hjm⟩ y
    dsimp only at hev; rw [hw] at hev
    simp [σ, hev, hy]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa [Ds, getElem_kptInductionDisjuncts_zero] using hUfalse
  · rw [getElem_kptInductionDisjuncts_mid W_U W_V n m j hjpos hjm (hjlen := hjlen),
      substPrefix_def, substBool_def]
    simp only [← substPrefix_def, eval_inf, hUfalse]
    simp

/-- Any string `x ∈ V_n` induces a fixed counterexample list `b` (depending only on `x` and `i`)
falsifying disjunct `i + 1` whenever `i < m` (`1 ≤ i + 1 ≤ m`). -/
theorem exists_falsify_kptDisj_of_mem_V {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) {n m i : ℕ} (him : i < m)
    {x : Fin n → Bool} (hx : List.ofFn x ∈ Vset) :
    ∃ b : List Bool,
      b.length = (yVarsList (m * n) ((kptInductionDisjuncts W_U W_V n m)[i + 1]'(by
        rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega))).length ∧
      ∀ w : Fin m → Fin n → Bool, w ⟨i, him⟩ = x →
        (((kptInductionDisjuncts W_U W_V n m)[i + 1]'(by
            rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega)).substPrefix
          (List.ofFn (flattenCoords w))).eval (envOfList (yVarsList (m * n)
            ((kptInductionDisjuncts W_U W_V n m)[i + 1]'(by
              rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega))) b) = false := by
  obtain ⟨z, hz⟩ := (W_V.exists_eval_formula_iff n x).mpr hx
  let Ds := kptInductionDisjuncts W_U W_V n m
  have hjlen : i + 1 < Ds.length := by rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; omega
  let σ := vWitnessEnv n m (W_U.auxCount n) (W_V.auxCount n) i z
  refine ⟨(yVarsList (m * n) Ds[i + 1]).map σ, by simp [Ds], fun w hw ↦ ?_⟩
  have hmap := eval_substPrefix_map_env (φ := Ds[i + 1]) (a := List.ofFn (flattenCoords w))
    (σ := σ)
  simp only [List.length_ofFn, Ds] at hmap
  rw [hmap]
  have hVfalse : (((kptVFormula W_U W_V n m i).compl).substPrefix
      (List.ofFn (flattenCoords w))).eval σ = false := by
    rw [substPrefix_def, substBool_def]
    simp only [← substPrefix_def, eval_compl]
    have hev := eval_kptVFormula_substPrefix_vWitnessEnv W_U W_V w ⟨i, him⟩ z
    dsimp only at hev; rw [hw] at hev
    simp [σ, hev, hz]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt him) with hi1 | hi1
  · rw [getElem_kptInductionDisjuncts_mid W_U W_V n m (i + 1) (by omega) hi1 (hjlen := hjlen),
      substPrefix_def, substBool_def]
    simp only [← substPrefix_def, eval_inf, Nat.add_sub_cancel, hVfalse]
    simp
  · subst hi1
    rw [getElem_kptInductionDisjuncts_last W_U W_V n (i + 1) (by omega) (hmlen := hjlen),
      Nat.add_sub_cancel]
    exact hVfalse

/-- On any `w ∈ hybridSet U Vset n m i` (`1 ≤ i < m`), `i` is the unique disjunct of
`kptInductionDisjuncts W_U W_V n m` whose `substPrefix` specialization is a tautology. -/
theorem isTautology_kptInductionDisjunct_iff_of_hybridSet {U Vset : Set (List Bool)}
    (hUV : Disjoint U Vset) (W_U : NPWitness U) (W_V : NPWitness Vset)
    {n m i j : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hjm : j < m + 1)
    {w : Fin m → Fin n → Bool} (hw : w ∈ hybridSet U Vset n m i) :
    (((kptInductionDisjuncts W_U W_V n m)[j]'(by
        rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; exact hjm)).substPrefix
      (List.ofFn (flattenCoords w))).IsTautology ↔ j = i := by
  let Ds := kptInductionDisjuncts W_U W_V n m
  have hjlen : j < Ds.length := by rw [length_kptInductionDisjuncts _ _ _ _ (by omega)]; exact hjm
  have hw' := mem_hybridSet_iff.mp hw
  constructor
  · intro htaut
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨b, _, hb⟩ := exists_falsify_kptDisj_of_mem_U W_U W_V (n := n) (m := m) (j := j)
        (by omega) (hw'.1 ⟨j, by omega⟩ hlt)
      have hev := hb w rfl
      rw [isTautology_iff.mp htaut _] at hev
      exact Bool.false_ne_true hev.symm
    · have hij1 : i ≤ j - 1 := by omega
      have hjm1 : j - 1 < m := by omega
      obtain ⟨b, _, hb⟩ := exists_falsify_kptDisj_of_mem_V W_U W_V (n := n) (m := m) (i := j - 1)
        hjm1 (hw'.2 ⟨j - 1, hjm1⟩ hij1)
      have hjEq : j - 1 + 1 = j := by omega
      have hev := hb w rfl
      simp only [hjEq] at hev
      rw [isTautology_iff.mp htaut _] at hev
      exact Bool.false_ne_true hev.symm
  · intro hji
    subst j
    rw [getElem_kptInductionDisjuncts_mid W_U W_V n m i hi1 him (hjlen := hjlen),
      substPrefix_def, substBool_def]
    simp only [← substPrefix_def]
    rw [isTautology_iff]; intro σ
    have hVnot : List.ofFn (w ⟨i - 1, by omega⟩) ∉ Vset :=
      Set.disjoint_left.mp hUV (hw'.1 ⟨i - 1, by omega⟩ (Nat.sub_lt hi1 zero_lt_one))
    have hUnot : List.ofFn (w ⟨i, him⟩) ∉ U :=
      Set.disjoint_right.mp hUV (hw'.2 ⟨i, him⟩ le_rfl)
    have hVf : ((kptVFormula W_U W_V n m (i - 1)).substPrefix
        (List.ofFn (flattenCoords w))).eval σ = false := by
      rw [show i - 1 = (⟨i - 1, by omega⟩ : Fin m).val from rfl, eval_kptVFormula_substPrefix]
      by_contra hne
      have ht : (W_V.formula n).eval _ = true := Bool.eq_true_of_not_eq_false hne
      exact hVnot ((W_V.exists_eval_formula_iff n _).mp ⟨_, ht⟩)
    have hUf : ((kptUFormula W_U W_V n m i).substPrefix
        (List.ofFn (flattenCoords w))).eval σ = false := by
      rw [show i = (⟨i, him⟩ : Fin m).val from rfl, eval_kptUFormula_substPrefix]
      by_contra hne
      have ht : (W_U.formula n).eval _ = true := Bool.eq_true_of_not_eq_false hne
      exact hUnot ((W_U.exists_eval_formula_iff n _).mp ⟨_, ht⟩)
    have hVc : (((kptVFormula W_U W_V n m (i - 1)).compl).substPrefix
        (List.ofFn (flattenCoords w))).eval σ = true := by
      rw [substPrefix_def, substBool_def]
      simp only [← substPrefix_def, eval_compl, hVf]; decide
    have hUc : (((kptUFormula W_U W_V n m i).compl).substPrefix
        (List.ofFn (flattenCoords w))).eval σ = true := by
      rw [substPrefix_def, substBool_def]
      simp only [← substPrefix_def, eval_compl, hUf]; decide
    rw [eval_inf, hVc, hUc]; decide

/-! ## Claim 1 via Bounded-Depth Sequent Calculus (`ContainsLK32`) -/

private noncomputable def kptPrem {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) : Formula ℕ :=
  (kptUFormula W_U W_V n m i).compl.sup (kptVFormula W_U W_V n m i).compl

private noncomputable def kptImplTree {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) : SeqLKTree ℕ :=
  let ui := kptUFormula W_U W_V n m i
  let vi := kptVFormula W_U W_V n m i
  .cut (kptPrem W_U W_V n m i) (.premise (kptPrem W_U W_V n m i))
    (.supL (.weakR vi.compl (.complL (.init ui)))
      (.focusL 1 (.weakL ui (.init vi.compl))))

private lemma isCut32DerivFrom_kptImplTree {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (Γ₀ : Set (Formula ℕ))
    (hPrem : kptPrem W_U W_V n m i ∈ Γ₀) :
    (kptImplTree W_U W_V n m i).IsCut32DerivFrom Γ₀
      [kptUFormula W_U W_V n m i] [(kptVFormula W_U W_V n m i).compl] := by
  let ui := kptUFormula W_U W_V n m i
  let vi := kptVFormula W_U W_V n m i
  let pi := kptPrem W_U W_V n m i
  have hpi32 : pi.IsDepth32 :=
    ((IsSigmaDepthOne.compl_pi (isPiDepthOne_kptUFormula W_U W_V n m i)).sup
      (IsSigmaDepthOne.compl_pi (isPiDepthOne_kptVFormula W_U W_V n m i))).isDepth32
  rw [SeqLKTree.isCut32DerivFrom_iff]
  change (SeqLKTree.cut pi (.premise pi) (.supL (.weakR vi.compl (.complL (.init ui)))
    (.focusL 1 (.weakL ui (.init vi.compl))))).IsDerivFrom Γ₀ Formula.IsDepth32
      (fun _ ↦ True) ([] ++ [ui]) ([] ++ [vi.compl])
  refine .cut hpi32 trivial (.premise hPrem trivial) ?_
  refine .supL trivial (.weakR trivial (.complL trivial (.init trivial))) ?_
  refine .focusL (by simp) ?_
  rw [moveFront_def]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Order.lt_two_iff,
    Std.le_refl, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_nil, List.append_nil]
  exact .weakL trivial (.init trivial)

private noncomputable def kptRemDisjList {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) : List (Formula ℕ) :=
  ((List.range (m - 1 - i)).map fun t ↦
    (kptVFormula W_U W_V n m (i + t)).compl.inf
      (kptUFormula W_U W_V n m (i + t + 1)).compl) ++
    [(kptVFormula W_U W_V n m (m - 1)).compl]

private lemma kptRemDisjList_last {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (_hm : 1 ≤ m) :
    kptRemDisjList W_U W_V n m (m - 1) = [(kptVFormula W_U W_V n m (m - 1)).compl] := by
  simp [kptRemDisjList]

private lemma kptRemDisjList_step {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (hi : i + 1 < m) :
    kptRemDisjList W_U W_V n m i =
      ((kptVFormula W_U W_V n m i).compl.inf (kptUFormula W_U W_V n m (i + 1)).compl) ::
        kptRemDisjList W_U W_V n m (i + 1) := by
  have hsub : m - 1 - i = (m - 1 - (i + 1)) + 1 := by omega
  rw [kptRemDisjList, kptRemDisjList, hsub, List.range_succ_eq_map, List.map_cons]
  simp only [Nat.add_zero, List.map_map, List.cons_append]
  congr 2; ext t
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private lemma kptRemDisjList_zero {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) :
    (kptUFormula W_U W_V n m 0).compl :: kptRemDisjList W_U W_V n m 0 =
      kptInductionDisjuncts W_U W_V n m := by
  simp [kptRemDisjList, kptInductionDisjuncts_def, List.cons_append]

private noncomputable def kptStepTreeFrom {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) : ℕ → SeqLKTree ℕ → SeqLKTree ℕ
  | i, tNext =>
    let ui := kptUFormula W_U W_V n m i
    let phi := disjList (kptRemDisjList W_U W_V n m (i + 1))
    .supR (.infR (.focusR 1 (.weakR phi (kptImplTree W_U W_V n m i)))
      (.weakL ui (.complR tNext)))

private noncomputable def kptSuffixTree {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) : ℕ → SeqLKTree ℕ
  | 0 => .supR (.focusR 1 (.weakR .bot (kptImplTree W_U W_V n m (m - 1))))
  | r + 1 => kptStepTreeFrom W_U W_V n m (m - 1 - (r + 1)) (kptSuffixTree W_U W_V n m r)

private lemma isCut32DerivFrom_kptSuffixTree {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m r : ℕ) (hrm : r < m)
    (Γ₀ : Set (Formula ℕ)) (hPrem : ∀ i < m, kptPrem W_U W_V n m i ∈ Γ₀) :
    (kptSuffixTree W_U W_V n m r).IsCut32DerivFrom Γ₀
      [kptUFormula W_U W_V n m (m - 1 - r)]
      [disjList (kptRemDisjList W_U W_V n m (m - 1 - r))] := by
  induction r with
  | zero =>
    have hm : 1 ≤ m := by omega
    rw [Nat.sub_zero, kptRemDisjList_last W_U W_V n m hm, disjList_cons, disjList_nil,
      kptSuffixTree, SeqLKTree.isCut32DerivFrom_iff]
    refine .supR trivial (.focusR (by simp) ?_)
    rw [moveFront_def]; simp only [List.length_cons, List.length_nil, show (1 : ℕ) < 2 by decide,
      ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
    refine .weakR trivial ?_
    exact (SeqLKTree.isCut32DerivFrom_iff.mp
      (isCut32DerivFrom_kptImplTree W_U W_V n m (m - 1) Γ₀ (hPrem (m - 1) (by omega))))
  | succ r ih =>
    have hrm' : r < m := by omega
    have ih' := ih hrm'
    let i := m - 1 - (r + 1)
    have hi1 : i + 1 = m - 1 - r := by omega
    have hi_lt : i + 1 < m := by omega
    rw [kptSuffixTree, kptStepTreeFrom, kptRemDisjList_step W_U W_V n m i hi_lt, disjList_cons,
      SeqLKTree.isCut32DerivFrom_iff]
    refine .supR trivial (.infR trivial ?_ ?_)
    · refine .focusR (by simp) ?_
      rw [moveFront_def]; simp only [List.length_cons, List.length_nil, show (1 : ℕ) < 2 by decide,
        ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
      refine .weakR trivial ?_
      exact SeqLKTree.isCut32DerivFrom_iff.mp
        (isCut32DerivFrom_kptImplTree W_U W_V n m i Γ₀ (hPrem i (by omega)))
    · refine .weakL trivial (.complR trivial ?_)
      simpa only [hi1] using SeqLKTree.isCut32DerivFrom_iff.mp ih'

/-- Explicit `SeqLKTree ℕ` deriving `[] ⊢ [kptInductionFormula W_U W_V n m]` using only
$\mathrm{Depth}_{3/2}$ cuts from the `m` block-renamed disjointness premises. -/
noncomputable def kptInductionTree {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) : SeqLKTree ℕ :=
  .supR (.complR (kptSuffixTree W_U W_V n m (m - 1)))

/-- `kptInductionTree` is a valid `IsCut32DerivFrom` derivation of `kptInductionFormula` from
the renamed disjointness formulas `disjointnessFormula.mapInput (varDisj ...)`. -/
theorem isCut32DerivFrom_kptInductionTree {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (hm : 1 ≤ m) :
    (kptInductionTree W_U W_V n m).IsCut32DerivFrom
      {γ | ∃ i < m, γ = (disjointnessFormula W_U W_V n).mapInput
        (varDisj n m (W_U.auxCount n) (W_V.auxCount n) i)}
      [] [kptInductionFormula W_U W_V n m] := by
  have hPrem : ∀ i < m, kptPrem W_U W_V n m i ∈
      {γ | ∃ i < m, γ = (disjointnessFormula W_U W_V n).mapInput
        (varDisj n m (W_U.auxCount n) (W_V.auxCount n) i)} := by
    intro i hi
    exact ⟨i, hi, (mapInput_varDisj_disjointnessFormula W_U W_V n m i).symm⟩
  have hSuf := isCut32DerivFrom_kptSuffixTree W_U W_V n m (m - 1) (by omega) _ hPrem
  rw [Nat.sub_self] at hSuf
  rw [kptInductionTree, kptInductionFormula_def, ← kptRemDisjList_zero W_U W_V n m, disjList_cons,
    SeqLKTree.isCut32DerivFrom_iff]
  exact .supR trivial (.complR trivial (SeqLKTree.isCut32DerivFrom_iff.mp hSuf))

private lemma leafSize_le_gateSize_add_one {α : Type*} (φ : Formula α) :
    φ.leafSize ≤ φ.gateSize + 1 := by
  induction φ <;> simp <;> omega

private lemma gateSize_mapInput {α β : Type*} (f : α → β) (φ : Formula α) :
    (φ.mapInput f).gateSize = φ.gateSize := by
  induction φ <;> simp [*]

private lemma leafSize_mapInput {α β : Type*} (f : α → β) (φ : Formula α) :
    (φ.mapInput f).leafSize = φ.leafSize := by
  induction φ <;> simp [*]

private lemma vars_kptUFormula_lt {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) {v : ℕ}
    (hv : v ∈ (kptUFormula W_U W_V n m i).vars) :
    v < m * n + m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) + 1 := by
  rw [kptUFormula_def, vars_mapInput, Finset.mem_image] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hlt := W_U.vars_formula_lt n hu
  have haU := W_U.auxCount_le n
  have haV := W_V.auxCount_le n
  have hmn : i * n + n ≤ m * n := by
    rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right n him
  rw [varU_def]
  split_ifs with hun
  · omega
  · have hmul : (i + 1) * (W_U.auxCount n + W_V.auxCount n) ≤
        m * (W_U.auxCount n + W_V.auxCount n) := Nat.mul_le_mul_right _ him
    have hmul' : m * (W_U.auxCount n + W_V.auxCount n) ≤
        m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add haU haV)
    rw [Nat.add_one_mul] at hmul
    omega

private lemma vars_kptVFormula_lt {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) {v : ℕ}
    (hv : v ∈ (kptVFormula W_U W_V n m i).vars) :
    v < m * n + m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) + 1 := by
  rw [kptVFormula_def, vars_mapInput, Finset.mem_image] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hlt := W_V.vars_formula_lt n hu
  have haU := W_U.auxCount_le n
  have haV := W_V.auxCount_le n
  have hmn : i * n + n ≤ m * n := by
    rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right n him
  rw [varV_def]
  split_ifs with hun
  · omega
  · have hmul : (i + 1) * (W_U.auxCount n + W_V.auxCount n) ≤
        m * (W_U.auxCount n + W_V.auxCount n) := Nat.mul_le_mul_right _ him
    have hmul' : m * (W_U.auxCount n + W_V.auxCount n) ≤
        m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add haU haV)
    rw [Nat.add_one_mul] at hmul
    omega

private noncomputable def blockFormulaBitBound {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) : ℕ :=
  let B := m * n + m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) + 1
  let G := W_U.sizePoly.eval n + W_V.sizePoly.eval n
  4 * G + (8 + 4 * B) * (G + 1)

private lemma length_encodeFormula_kptUFormula_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) :
    (encodeFormula (kptUFormula W_U W_V n m i)).length ≤ blockFormulaBitBound W_U W_V n m := by
  refine (length_encodeFormula_le _ fun v hv ↦
    (length_natToBitsLSB_le v).trans
      (Nat.le_of_lt (vars_kptUFormula_lt W_U W_V n m i him hv))).trans ?_
  have hg : (kptUFormula W_U W_V n m i).gateSize ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n := by
    rw [kptUFormula_def, gateSize_mapInput]
    exact (W_U.gateSize_formula_le n).trans (Nat.le_add_right _ _)
  have hl : (kptUFormula W_U W_V n m i).leafSize ≤
      W_U.sizePoly.eval n + W_V.sizePoly.eval n + 1 :=
    (leafSize_le_gateSize_add_one _).trans (Nat.add_le_add_right hg 1)
  dsimp only [blockFormulaBitBound]
  exact Nat.add_le_add (Nat.mul_le_mul_left 4 hg) (Nat.mul_le_mul_left _ hl)

private lemma length_encodeFormula_kptVFormula_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) :
    (encodeFormula (kptVFormula W_U W_V n m i)).length ≤ blockFormulaBitBound W_U W_V n m := by
  refine (length_encodeFormula_le _ fun v hv ↦
    (length_natToBitsLSB_le v).trans
      (Nat.le_of_lt (vars_kptVFormula_lt W_U W_V n m i him hv))).trans ?_
  have hg : (kptVFormula W_U W_V n m i).gateSize ≤ W_U.sizePoly.eval n + W_V.sizePoly.eval n := by
    rw [kptVFormula_def, gateSize_mapInput]
    exact (W_V.gateSize_formula_le n).trans (Nat.le_add_left _ _)
  have hl : (kptVFormula W_U W_V n m i).leafSize ≤
      W_U.sizePoly.eval n + W_V.auxPoly.eval n + (W_V.sizePoly.eval n + 1) := by
    have := (leafSize_le_gateSize_add_one (kptVFormula W_U W_V n m i)).trans
      (Nat.add_le_add_right hg 1)
    omega
  have hl' : (kptVFormula W_U W_V n m i).leafSize ≤
      W_U.sizePoly.eval n + W_V.sizePoly.eval n + 1 :=
    (leafSize_le_gateSize_add_one _).trans (Nat.add_le_add_right hg 1)
  dsimp only [blockFormulaBitBound]
  exact Nat.add_le_add (Nat.mul_le_mul_left 4 hg) (Nat.mul_le_mul_left _ hl')

private lemma length_encodeFormula_kptPrem_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) :
    (encodeFormula (kptPrem W_U W_V n m i)).length ≤ 2 * blockFormulaBitBound W_U W_V n m + 12 := by
  rw [kptPrem, encodeFormula_sup, encodeFormula_compl, encodeFormula_compl]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hU := length_encodeFormula_kptUFormula_le W_U W_V n m i him
  have hV := length_encodeFormula_kptVFormula_le W_U W_V n m i him
  omega

private lemma length_encodeFormula_disjList_le {L : List (Formula ℕ)} {E : ℕ}
    (hL : ∀ φ ∈ L, (encodeFormula φ).length ≤ E) :
    (encodeFormula (disjList L)).length ≤ L.length * (E + 4) + 4 := by
  induction L with
  | nil => simp [encodeFormula_bot]
  | cons φ L ih =>
    rw [disjList_cons, encodeFormula_sup, List.length_append, List.length_append]
    have h1 := hL φ List.mem_cons_self
    have h2 := ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem _ hψ)
    simp only [List.length_cons, List.length_nil]
    rw [Nat.add_one_mul]
    omega

private lemma length_encodeFormula_kptRemDisjList_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (hm : 1 ≤ m) :
    (encodeFormula (disjList (kptRemDisjList W_U W_V n m i))).length ≤
      m * (2 * blockFormulaBitBound W_U W_V n m + 16) + 4 := by
  let E := blockFormulaBitBound W_U W_V n m
  have hmem : ∀ φ ∈ kptRemDisjList W_U W_V n m i, (encodeFormula φ).length ≤ 2 * E + 12 := by
    intro φ hφ
    rw [kptRemDisjList, List.mem_append, List.mem_map, List.mem_singleton] at hφ
    rcases hφ with ⟨t, ht, rfl⟩ | rfl
    · rw [List.mem_range] at ht
      have h1 := length_encodeFormula_kptVFormula_le W_U W_V n m (i + t) (by omega)
      have h2 := length_encodeFormula_kptUFormula_le W_U W_V n m (i + t + 1) (by omega)
      rw [encodeFormula_inf, encodeFormula_compl, encodeFormula_compl]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have h1 := length_encodeFormula_kptVFormula_le W_U W_V n m (m - 1) (by omega)
      rw [encodeFormula_compl]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  have hlen : (kptRemDisjList W_U W_V n m i).length ≤ m := by
    simp only [kptRemDisjList, List.length_append, List.length_map, List.length_range,
      List.length_singleton]
    omega
  exact (length_encodeFormula_disjList_le hmem).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 4)

private lemma formulaBitSum_kptImplTree_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) :
    (kptImplTree W_U W_V n m i).formulaBitSum ≤ 9 * blockFormulaBitBound W_U W_V n m + 42 := by
  let E := blockFormulaBitBound W_U W_V n m
  have hU := length_encodeFormula_kptUFormula_le W_U W_V n m i him
  have hV := length_encodeFormula_kptVFormula_le W_U W_V n m i him
  have hP := length_encodeFormula_kptPrem_le W_U W_V n m i him
  rw [kptImplTree]
  simp only [SeqLKTree.formulaBitSum_cut, SeqLKTree.formulaBitSum_premise,
    SeqLKTree.formulaBitSum_supL, SeqLKTree.formulaBitSum_weakR,
    SeqLKTree.formulaBitSum_complL, SeqLKTree.formulaBitSum_init,
    SeqLKTree.formulaBitSum_focusL, SeqLKTree.formulaBitSum_weakL,
    encodeFormula_compl, List.length_append, List.length_cons, List.length_nil]
  omega

private lemma formulaBitSum_kptSuffixTree_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m r : ℕ) (hrm : r < m) :
    (kptSuffixTree W_U W_V n m r).formulaBitSum ≤
      (r + 1) * (m * (2 * blockFormulaBitBound W_U W_V n m + 16) +
        11 * blockFormulaBitBound W_U W_V n m + 60) := by
  let E := blockFormulaBitBound W_U W_V n m
  induction r with
  | zero =>
    have hm : 1 ≤ m := by omega
    rw [kptSuffixTree]
    simp only [SeqLKTree.formulaBitSum_supR, SeqLKTree.formulaBitSum_focusR,
      SeqLKTree.formulaBitSum_weakR, encodeFormula_bot, List.length_cons, List.length_nil]
    have hImpl := formulaBitSum_kptImplTree_le W_U W_V n m (m - 1) (by omega)
    omega
  | succ r ih =>
    have ih' := ih (by omega)
    let i := m - 1 - (r + 1)
    have hImpl := formulaBitSum_kptImplTree_le W_U W_V n m i (by omega)
    have hU := length_encodeFormula_kptUFormula_le W_U W_V n m i (by omega)
    have hPhi := length_encodeFormula_kptRemDisjList_le W_U W_V n m (i + 1) (by omega)
    rw [kptSuffixTree, kptStepTreeFrom]
    simp only [SeqLKTree.formulaBitSum_supR, SeqLKTree.formulaBitSum_infR,
      SeqLKTree.formulaBitSum_focusR, SeqLKTree.formulaBitSum_weakR,
      SeqLKTree.formulaBitSum_weakL, SeqLKTree.formulaBitSum_complR]
    dsimp only [i] at hImpl hU hPhi
    rw [Nat.add_one_mul (r + 1)]
    omega

private lemma formulaBitSum_kptInductionTree_le {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (hm : 1 ≤ m) :
    (kptInductionTree W_U W_V n m).formulaBitSum ≤
      m * (m * (2 * blockFormulaBitBound W_U W_V n m + 16) +
        11 * blockFormulaBitBound W_U W_V n m + 60) + 2 := by
  have hsuf := formulaBitSum_kptSuffixTree_le W_U W_V n m (m - 1) (by omega)
  rw [Nat.sub_add_cancel hm] at hsuf
  rw [kptInductionTree]
  simp only [SeqLKTree.formulaBitSum_supR, SeqLKTree.formulaBitSum_complR]
  omega

private lemma blockFormulaBitBound_le_poly {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) :
    ∃ qE : Polynomial ℕ, ∀ n m : ℕ, 1 ≤ m →
      blockFormulaBitBound W_U W_V n m ≤ qE.eval (m * (n + 1)) := by
  let S := Polynomial.X + W_U.auxPoly + W_V.auxPoly + W_U.sizePoly + W_V.sizePoly + Polynomial.C 1
  refine ⟨Polynomial.C 4 * S + (Polynomial.C 8 + Polynomial.C 4 *
      (Polynomial.X * S + Polynomial.C 1)) * (S + Polynomial.C 1), fun n m hm ↦ ?_⟩
  let N := m * (n + 1)
  have hnN : n ≤ N := le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left (n + 1) hm)
  have hmN : m ≤ N := Nat.le_mul_of_pos_right m (Nat.succ_pos n)
  have haU := W_U.auxPoly.monotone_eval_nat hnN
  have haV := W_V.auxPoly.monotone_eval_nat hnN
  have hsU := W_U.sizePoly.monotone_eval_nat hnN
  have hsV := W_V.sizePoly.monotone_eval_nat hnN
  dsimp only at haU haV hsU hsV
  have hS : W_U.auxPoly.eval n + W_V.auxPoly.eval n ≤ S.eval N ∧
      W_U.sizePoly.eval n + W_V.sizePoly.eval n ≤ S.eval N ∧ n ≤ S.eval N := by
    simp only [S, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hB' : m * n + m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) + 1 ≤
      (Polynomial.X * S + Polynomial.C 1).eval N := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have hmul : m * (n + (W_U.auxPoly.eval n + W_V.auxPoly.eval n)) ≤ N * S.eval N := by
      refine Nat.mul_le_mul hmN ?_
      simp only [S, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    linarith [show m * n + m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) =
      m * (n + (W_U.auxPoly.eval n + W_V.auxPoly.eval n)) by ring]
  dsimp only [blockFormulaBitBound]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hmul1 : 4 * (W_U.sizePoly.eval n + W_V.sizePoly.eval n) ≤ 4 * S.eval N :=
    Nat.mul_le_mul_left 4 hS.2.1
  have hmul2 : (8 + 4 * (m * n + m * (W_U.auxPoly.eval n + W_V.auxPoly.eval n) + 1)) *
      (W_U.sizePoly.eval n + W_V.sizePoly.eval n + 1) ≤
      (8 + 4 * (N * S.eval N + 1)) * (S.eval N + 1) :=
    Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (by
      have := hB'; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] at this; exact this)) 8) (Nat.add_le_add_right hS.2.1 1)
  dsimp only [N] at hS hmul1 hmul2
  omega

/-- Claim 1 (`limitation-lmcs.tex`, lines 216–219): if `V` contains $\mathrm{LK}_{3/2}$
and proves disjointness formulas `(disjointnessFormula W_U W_V n).mapInput f` in polynomial size,
then `kptInductionFormula W_U W_V n m` has `V`-proofs of size polynomial in `m * (n + 1)`. -/
theorem claim_first_kptInductionFormula {V : List Bool × List Bool → Bool}
    {U Vset : Set (List Bool)} (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hLK : IsPropProofVerifier.ContainsLK32 V)
    (hShort : HasShortDisjointnessProofs V W_U W_V) :
    ∃ q : Polynomial ℕ, ∀ n m : ℕ, 1 ≤ m →
      ∃ π : List Bool,
        π.length ≤ q.eval (m * (n + 1)) ∧ Proves V (kptInductionFormula W_U W_V n m) π := by
  obtain ⟨qLK, hqLK⟩ := IsPropProofVerifier.ContainsLK32.of_premises hLK
  obtain ⟨qD, hqD⟩ := hasShortDisjointnessProofs_iff.mp hShort
  obtain ⟨qE, hqE⟩ := blockFormulaBitBound_le_poly W_U W_V
  let qPrem : Polynomial ℕ := qD.comp (Polynomial.C 2 * qE + Polynomial.C 12)
  let qTree : Polynomial ℕ :=
    Polynomial.X * (Polynomial.X * (Polynomial.C 2 * qE + Polynomial.C 16) +
      Polynomial.C 11 * qE + Polynomial.C 60) + Polynomial.C 2
  refine ⟨qLK.comp (qTree + Polynomial.X * qPrem), fun n m hm ↦ ?_⟩
  let N := m * (n + 1)
  have hmN : m ≤ N := Nat.le_mul_of_pos_right m (Nat.succ_pos n)
  let t := kptInductionTree W_U W_V n m
  have hd := isCut32DerivFrom_kptInductionTree W_U W_V n m hm
  have hEx : ∀ i : Fin m, ∃ π : List Bool,
      π.length ≤ qD.eval (encodeFormula (kptPrem W_U W_V n m i.val)).length ∧
      Proves V (kptPrem W_U W_V n m i.val) π := by
    intro i
    have hInj := injOn_varDisj (n := n) (m := m)
      (aU := W_U.auxCount n) (aV := W_V.auxCount n) i.isLt
    obtain ⟨π, hlen, hp⟩ := hqD n _ hInj
    rw [mapInput_varDisj_disjointnessFormula] at hlen hp
    exact ⟨π, hlen, hp⟩
  let P : Formula ℕ → List Bool := fun γ ↦
    if h : ∃ i : Fin m, γ = kptPrem W_U W_V n m i.val then Classical.choose (hEx h.choose) else []
  have hP : ∀ γ ∈ t.premises, Proves V γ (P γ) := by
    intro γ hγ
    have hmem := SeqLKTree.IsDerivFrom.mem_premises
      (SeqLKTree.isCut32DerivFrom_iff.mp hd) hγ
    rcases hmem with ⟨i, hi, rfl⟩
    have hmap : (disjointnessFormula W_U W_V n).mapInput
        (varDisj n m (W_U.auxCount n) (W_V.auxCount n) i) = kptPrem W_U W_V n m i :=
      mapInput_varDisj_disjointnessFormula W_U W_V n m i
    rw [hmap]
    dsimp only [P]
    split_ifs with hex
    · exact Eq.mp (congrArg (fun γ ↦ Proves V γ (Classical.choose (hEx hex.choose)))
        hex.choose_spec.symm) (Classical.choose_spec (hEx hex.choose)).2
    · exact absurd ⟨⟨i, hi⟩, rfl⟩ hex
  obtain ⟨π, hπlen, hπP⟩ := hqLK _ t _ P hd hP
  have hE := hqE n m hm
  have hTree : t.formulaBitSum ≤ qTree.eval N := by
    refine (formulaBitSum_kptInductionTree_le W_U W_V n m hm).trans ?_
    simp only [qTree, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hmul : m * (m * (2 * blockFormulaBitBound W_U W_V n m + 16) +
        11 * blockFormulaBitBound W_U W_V n m + 60) ≤
        N * (N * (2 * qE.eval N + 16) + 11 * qE.eval N + 60) :=
      Nat.mul_le_mul hmN (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hmN
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hE) 16)) (Nat.mul_le_mul_left 11 hE)) le_rfl)
    omega
  have hPremsLen : t.premises.length = m := by
    have hImpl : ∀ i, (kptImplTree W_U W_V n m i).premises.length = 1 := fun i ↦ by
      simp [kptImplTree]
    have hSuf : ∀ r, (kptSuffixTree W_U W_V n m r).premises.length = r + 1 := by
      intro r
      induction r with
      | zero => simp [kptSuffixTree, hImpl]
      | succ r ih => simp [kptSuffixTree, kptStepTreeFrom, hImpl, ih]; omega
    simp only [t, kptInductionTree, SeqLKTree.premises_supR, SeqLKTree.premises_complR, hSuf]
    omega
  have hPremEach : ∀ γ ∈ t.premises, (P γ).length ≤ qPrem.eval N := by
    intro γ hγ
    have hmem := SeqLKTree.IsDerivFrom.mem_premises
      (SeqLKTree.isCut32DerivFrom_iff.mp hd) hγ
    rcases hmem with ⟨i, hi, rfl⟩
    rw [mapInput_varDisj_disjointnessFormula]
    change (P (kptPrem W_U W_V n m i)).length ≤ qPrem.eval N
    dsimp only [P]
    split_ifs with hex
    · refine (Classical.choose_spec (hEx hex.choose)).1.trans ?_
      rw [← hex.choose_spec]
      have hLen := (length_encodeFormula_kptPrem_le W_U W_V n m i hi).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hE) 12)
      exact (qD.monotone_eval_nat hLen).trans_eq (by
        simp [qPrem, N, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul])
    · exact absurd ⟨⟨i, hi⟩, rfl⟩ hex
  have hSum : (t.premises.map fun γ ↦ (P γ).length).sum ≤ (Polynomial.X * qPrem).eval N := by
    have hlist : (t.premises.map fun γ ↦ (P γ).length).sum ≤ t.premises.length * qPrem.eval N := by
      clear hP hπlen hπP
      generalize t.premises = L at hPremEach ⊢
      induction L with
      | nil => simp
      | cons γ gs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hPremEach γ List.mem_cons_self
        have h2 := ih fun η hη ↦ hPremEach η (List.mem_cons_of_mem _ hη)
        rw [Nat.add_one_mul]
        omega
    refine hlist.trans ?_
    rw [hPremsLen, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ hmN
  refine ⟨π, hπlen.trans ?_, hπP⟩
  rw [Polynomial.eval_comp, Polynomial.eval_add]
  exact qLK.monotone_eval_nat (Nat.add_le_add hTree hSum)

/-- Fixed-`m` specialization of Claim 1 (`limitation-lmcs.tex`, line 243). -/
theorem claim_first_kptInductionFormula_fixed_m {V : List Bool × List Bool → Bool}
    {U Vset : Set (List Bool)} (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hLK : IsPropProofVerifier.ContainsLK32 V)
    (hShort : HasShortDisjointnessProofs V W_U W_V) (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : Polynomial ℕ, ∀ n : ℕ,
      ∃ π : List Bool, π.length ≤ q.eval n ∧ Proves V (kptInductionFormula W_U W_V n m) π := by
  obtain ⟨q, hq⟩ := claim_first_kptInductionFormula W_U W_V hLK hShort
  refine ⟨q.comp (Polynomial.C m * (Polynomial.X + Polynomial.C 1)), fun n ↦ ?_⟩
  obtain ⟨π, hlen, hp⟩ := hq n m hm
  refine ⟨π, hlen.trans_eq ?_, hp⟩
  simp [Polynomial.eval_comp]

/-! ## Remark (3): Claim 1 via Cut-Free `LK` and Modus Ponens -/

private noncomputable def kptBaseMPTree (u v : Formula ℕ) : SeqLKTree ℕ :=
  .supR (.complR (.supL
    (.supR (.focusR 1 (.weakR (v.compl.sup .bot) (.init u.compl))))
    (.supR (.weakR u.compl (.supR (.focusR 1 (.weakR .bot (.init v.compl))))))))

private lemma isCutFree_kptBaseMPTree (u v : Formula ℕ) :
    (kptBaseMPTree u v).IsCutFreeDeriv [] [(u.compl.sup v.compl).compl.sup
      (u.compl.sup (v.compl.sup .bot))] := by
  rw [kptBaseMPTree, SeqLKTree.isCutFreeDeriv_iff]
  refine .supR trivial (.complR trivial (.supL trivial ?_ ?_))
  · refine .supR trivial (.focusR (by simp) ?_)
    rw [moveFront_def]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Order.lt_two_iff,
      Std.le_refl, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_nil, List.append_nil]
    exact .weakR trivial (.init trivial)
  · refine .supR trivial (.weakR trivial (.supR trivial (.focusR (by simp) ?_)))
    rw [moveFront_def]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Order.lt_two_iff,
      Std.le_refl, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_nil, List.append_nil]
    exact .weakR trivial (.init trivial)

private noncomputable def kptStepMPTree (ui vi uNext phiNext : Formula ℕ) : SeqLKTree ℕ :=
  let P := ui.compl.sup vi.compl
  .supR (.complR (.supR (.complR (.supR (.focusR 1 (.supR (.supL
    (.focusL 1 (.supL
      (.weakR (vi.compl.inf uNext.compl) (.weakR phiNext
        (.focusL 1 (.weakL uNext.compl (.init ui.compl)))))
      (.focusR 1 (.weakR phiNext (.focusR 1 (.weakR ui.compl (.infR
        (.focusL 1 (.weakL uNext.compl (.init vi.compl)))
        (.weakL vi.compl (.init uNext.compl)))))))))
    (.weakR (vi.compl.inf uNext.compl) (.focusR 1 (.weakR ui.compl
      (.focusL 1 (.weakL P (.init phiNext)))))))))))))

private lemma isCutFree_kptStepMPTree (ui vi uNext phiNext : Formula ℕ) :
    (kptStepMPTree ui vi uNext phiNext).IsCutFreeDeriv []
      [(ui.compl.sup vi.compl).compl.sup
        ((uNext.compl.sup phiNext).compl.sup
          (ui.compl.sup ((vi.compl.inf uNext.compl).sup phiNext)))] := by
  rw [kptStepMPTree, SeqLKTree.isCutFreeDeriv_iff]
  refine .supR trivial (.complR trivial (.supR trivial (.complR trivial
    (.supR trivial (.focusR (by simp) ?_)))))
  rw [moveFront_def]; simp only [List.length_cons, List.length_nil, show (1 : ℕ) < 2 by decide,
    ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  refine .supR trivial (.supL trivial ?_ ?_)
  · refine .focusL (by simp) ?_
    rw [moveFront_def]; simp only [List.length_cons, List.length_nil, show (1 : ℕ) < 2 by decide,
      ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
    refine .supL trivial ?_ ?_
    · refine .weakR trivial (.weakR trivial (.focusL (by simp) ?_))
      rw [moveFront_def]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Order.lt_two_iff,
        Std.le_refl, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_nil, List.append_nil]
      exact .weakL trivial (.init trivial)
    · refine .focusR (by simp) ?_
      rw [moveFront_def]; simp only [List.length_cons, List.length_nil,
        show (1 : ℕ) < 3 by decide, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.nil_append]
      refine .weakR trivial (.focusR (by simp) ?_)
      rw [moveFront_def]; simp only [List.length_cons, List.length_nil,
        show (1 : ℕ) < 2 by decide, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.nil_append]
      refine .weakR trivial (.infR trivial ?_ (.weakL trivial (.init trivial)))
      refine .focusL (by simp) ?_
      rw [moveFront_def]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Order.lt_two_iff,
        Std.le_refl, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_nil, List.append_nil]
      exact .weakL trivial (.init trivial)
  · refine .weakR trivial (.focusR (by simp) ?_)
    rw [moveFront_def]; simp only [List.length_cons, List.length_nil, show (1 : ℕ) < 2 by decide,
      ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
    refine .weakR trivial (.focusL (by simp) ?_)
    rw [moveFront_def]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Order.lt_two_iff,
      Std.le_refl, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_nil, List.append_nil]
    exact .weakL trivial (.init trivial)

private lemma formulaBitSum_kptBaseMPTree_le (u v : Formula ℕ) :
    (kptBaseMPTree u v).formulaBitSum ≤
      3 * (encodeFormula u).length + 3 * (encodeFormula v).length + 50 := by
  rw [kptBaseMPTree]
  simp only [SeqLKTree.formulaBitSum_supR, SeqLKTree.formulaBitSum_complR,
    SeqLKTree.formulaBitSum_supL, SeqLKTree.formulaBitSum_focusR,
    SeqLKTree.formulaBitSum_weakR, SeqLKTree.formulaBitSum_init,
    encodeFormula_compl, encodeFormula_sup, encodeFormula_bot,
    List.length_append, List.length_cons, List.length_nil]
  omega

private lemma formulaBitSum_kptStepMPTree_le (ui vi uNext phiNext : Formula ℕ) :
    (kptStepMPTree ui vi uNext phiNext).formulaBitSum ≤
      6 * (encodeFormula ui).length + 6 * (encodeFormula vi).length +
        6 * (encodeFormula uNext).length + 5 * (encodeFormula phiNext).length + 140 := by
  rw [kptStepMPTree]
  simp only [SeqLKTree.formulaBitSum_supR, SeqLKTree.formulaBitSum_complR,
    SeqLKTree.formulaBitSum_focusL, SeqLKTree.formulaBitSum_supL,
    SeqLKTree.formulaBitSum_focusR, SeqLKTree.formulaBitSum_weakR,
    SeqLKTree.formulaBitSum_weakL, SeqLKTree.formulaBitSum_init,
    SeqLKTree.formulaBitSum_infR, encodeFormula_compl, encodeFormula_sup, encodeFormula_inf,
    List.length_append, List.length_cons, List.length_nil]
  omega

/-- Remark (3) (`limitation-lmcs.tex`, lines 166–170): for any fixed `m ≥ 1`, Claim 1 already
holds whenever `V` simulates cut-free `LK` and polynomial-size modus ponens. -/
theorem claim_first_kptInductionFormula_of_modusPonens {V : List Bool × List Bool → Bool}
    {U Vset : Set (List Bool)} (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hCF : ContainsCutFreeLK V) (hMP : HasPolyModusPonens V)
    (hShort : HasShortDisjointnessProofs V W_U W_V) (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : Polynomial ℕ, ∀ n : ℕ,
      ∃ π : List Bool, π.length ≤ q.eval n ∧ Proves V (kptInductionFormula W_U W_V n m) π := by
  rw [containsCutFreeLK_def] at hCF
  rw [hasPolyModusPonens_def] at hMP
  obtain ⟨qCF, hqCF⟩ := hCF
  obtain ⟨qMP, hqMP⟩ := hMP
  obtain ⟨qD, hqD⟩ := hasShortDisjointnessProofs_iff.mp hShort
  obtain ⟨qE, hqE⟩ := blockFormulaBitBound_le_poly W_U W_V
  let qEn : Polynomial ℕ := qE.comp (Polynomial.C m * (Polynomial.X + Polynomial.C 1))
  let qPrem : Polynomial ℕ := qD.comp (Polynomial.C 2 * qEn + Polynomial.C 12)
  have hSuf : ∀ r : ℕ, r < m → ∃ q : Polynomial ℕ, ∀ n : ℕ,
      ∃ π : List Bool, π.length ≤ q.eval n ∧
        Proves V ((kptUFormula W_U W_V n m (m - 1 - r)).compl.sup
          (disjList (kptRemDisjList W_U W_V n m (m - 1 - r)))) π := by
    intro r
    induction r with
    | zero =>
      intro _
      let qTree : Polynomial ℕ := Polynomial.C 6 * qEn + Polynomial.C 50
      let qImpl : Polynomial ℕ := Polynomial.C 4 * qEn + Polynomial.C 40
      refine ⟨qMP.comp (qPrem + qCF.comp qTree + qImpl), fun n ↦ ?_⟩
      let u := kptUFormula W_U W_V n m (m - 1)
      let v := kptVFormula W_U W_V n m (m - 1)
      let P := kptPrem W_U W_V n m (m - 1)
      let B := u.compl.sup (v.compl.sup .bot)
      obtain ⟨πP, hπP_len, hπP⟩ := hqD n _ (injOn_varDisj (n := n) (m := m)
        (aU := W_U.auxCount n) (aV := W_V.auxCount n) (i := m - 1) (by omega))
      rw [mapInput_varDisj_disjointnessFormula] at hπP_len hπP
      change Proves V P πP at hπP
      obtain ⟨πT, hπT_len, hπT⟩ := hqCF (kptBaseMPTree u v) (P.compl.sup B)
        (isCutFree_kptBaseMPTree u v)
      obtain ⟨πB, hπB_len, hπB⟩ := hqMP P B πP πT hπP hπT
      have hE : blockFormulaBitBound W_U W_V n m ≤ qEn.eval n := by
        simpa [qEn, Polynomial.eval_comp] using hqE n m hm
      have hu : (encodeFormula u).length ≤ qEn.eval n :=
        (length_encodeFormula_kptUFormula_le W_U W_V n m (m - 1) (by omega)).trans hE
      have hv : (encodeFormula v).length ≤ qEn.eval n :=
        (length_encodeFormula_kptVFormula_le W_U W_V n m (m - 1) (by omega)).trans hE
      have hPlen : (encodeFormula P).length ≤ 2 * qEn.eval n + 12 :=
        (length_encodeFormula_kptPrem_le W_U W_V n m (m - 1) (by omega)).trans (by omega)
      have hBlen : (encodeFormula B).length ≤ 2 * qEn.eval n + 20 := by
        simp only [B, encodeFormula_sup, encodeFormula_compl, encodeFormula_bot,
          List.length_append, List.length_cons, List.length_nil]
        omega
      have hπP' : πP.length ≤ qPrem.eval n := hπP_len.trans (by
        rw [show qPrem.eval n = qD.eval (2 * qEn.eval n + 12) by
          simp [qPrem, Polynomial.eval_comp]]
        exact qD.monotone_eval_nat hPlen)
      have hπT' : πT.length ≤ (qCF.comp qTree).eval n := hπT_len.trans (by
        rw [Polynomial.eval_comp]
        exact qCF.monotone_eval_nat ((formulaBitSum_kptBaseMPTree_le u v).trans (by
          simp [qTree]; omega)))
      refine ⟨πB, hπB_len.trans ?_, ?_⟩
      · rw [Polynomial.eval_comp]
        exact qMP.monotone_eval_nat (by
          simp only [Polynomial.eval_add, qImpl, Polynomial.eval_mul, Polynomial.eval_C]
          omega)
      · rw [Nat.sub_zero, kptRemDisjList_last W_U W_V n m hm, disjList_cons, disjList_nil]
        exact hπB
    | succ r ih =>
      intro hr
      obtain ⟨qNext, hqNext⟩ := ih (by omega)
      let qPhi : Polynomial ℕ := Polynomial.C m * (Polynomial.C 2 * qEn + Polynomial.C 16) +
        Polynomial.C 4
      let qTree : Polynomial ℕ := Polynomial.C 18 * qEn + Polynomial.C 5 * qPhi + Polynomial.C 140
      let qMid : Polynomial ℕ := qMP.comp (qPrem + qCF.comp qTree + (Polynomial.C 6 * qEn +
        Polynomial.C 2 * qPhi + Polynomial.C 60))
      let qOut : Polynomial ℕ := qMP.comp (qNext + qMid + (Polynomial.C 4 * qEn +
        Polynomial.C 2 * qPhi + Polynomial.C 40))
      refine ⟨qOut, fun n ↦ ?_⟩
      let i := m - 1 - (r + 1)
      have hi1 : i + 1 = m - 1 - r := by omega
      have hilt : i + 1 < m := by omega
      let ui := kptUFormula W_U W_V n m i
      let vi := kptVFormula W_U W_V n m i
      let uNext := kptUFormula W_U W_V n m (i + 1)
      let phiNext := disjList (kptRemDisjList W_U W_V n m (i + 1))
      let P := kptPrem W_U W_V n m i
      let BNext := uNext.compl.sup phiNext
      let B := ui.compl.sup ((vi.compl.inf uNext.compl).sup phiNext)
      obtain ⟨πP, hπP_len, hπP⟩ := hqD n _ (injOn_varDisj (n := n) (m := m)
        (aU := W_U.auxCount n) (aV := W_V.auxCount n) (i := i) (by omega))
      rw [mapInput_varDisj_disjointnessFormula] at hπP_len hπP
      change Proves V P πP at hπP
      obtain ⟨πNext, hπNext_len, hπNext⟩ := hqNext n
      rw [← hi1] at hπNext
      change Proves V BNext πNext at hπNext
      obtain ⟨πS, hπS_len, hπS⟩ := hqCF (kptStepMPTree ui vi uNext phiNext)
        (P.compl.sup (BNext.compl.sup B)) (isCutFree_kptStepMPTree ui vi uNext phiNext)
      obtain ⟨πMid, hπMid_len, hπMid⟩ := hqMP P (BNext.compl.sup B) πP πS hπP hπS
      obtain ⟨πB, hπB_len, hπB⟩ := hqMP BNext B πNext πMid hπNext hπMid
      have hE : blockFormulaBitBound W_U W_V n m ≤ qEn.eval n := by
        simpa [qEn, Polynomial.eval_comp] using hqE n m hm
      have hui : (encodeFormula ui).length ≤ qEn.eval n :=
        (length_encodeFormula_kptUFormula_le W_U W_V n m i (by omega)).trans hE
      have hvi : (encodeFormula vi).length ≤ qEn.eval n :=
        (length_encodeFormula_kptVFormula_le W_U W_V n m i (by omega)).trans hE
      have huN : (encodeFormula uNext).length ≤ qEn.eval n :=
        (length_encodeFormula_kptUFormula_le W_U W_V n m (i + 1) hilt).trans hE
      have hphi : (encodeFormula phiNext).length ≤ qPhi.eval n := by
        refine (length_encodeFormula_kptRemDisjList_le W_U W_V n m (i + 1) hm).trans ?_
        have hmul := Nat.mul_le_mul_left m (by omega :
          2 * blockFormulaBitBound W_U W_V n m + 16 ≤ 2 * qEn.eval n + 16)
        simp only [qPhi, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      have hPlen : (encodeFormula P).length ≤ 2 * qEn.eval n + 12 :=
        (length_encodeFormula_kptPrem_le W_U W_V n m i (by omega)).trans (by omega)
      have hBNlen : (encodeFormula BNext).length ≤ qEn.eval n + qPhi.eval n + 8 := by
        simp only [BNext, encodeFormula_sup, encodeFormula_compl, List.length_append,
          List.length_cons, List.length_nil]
        omega
      have hBlen : (encodeFormula B).length ≤ 3 * qEn.eval n + qPhi.eval n + 24 := by
        simp only [B, encodeFormula_sup, encodeFormula_inf, encodeFormula_compl,
          List.length_append, List.length_cons, List.length_nil]
        omega
      have hπP' : πP.length ≤ qPrem.eval n := hπP_len.trans (by
        rw [show qPrem.eval n = qD.eval (2 * qEn.eval n + 12) by
          simp [qPrem, Polynomial.eval_comp]]
        exact qD.monotone_eval_nat hPlen)
      have hπS' : πS.length ≤ (qCF.comp qTree).eval n := hπS_len.trans (by
        rw [Polynomial.eval_comp]
        exact qCF.monotone_eval_nat ((formulaBitSum_kptStepMPTree_le ui vi uNext phiNext).trans
          (by simp [qTree]; omega)))
      have hπMid' : πMid.length ≤ qMid.eval n := hπMid_len.trans (by
        rw [Polynomial.eval_comp]
        have hBlen2 : (encodeFormula (BNext.compl.sup B)).length =
            (encodeFormula BNext).length + (encodeFormula B).length + 8 := by
          simp [encodeFormula_sup, encodeFormula_compl, List.length_append]
        exact qMP.monotone_eval_nat (by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          omega))
      refine ⟨πB, hπB_len.trans ?_, ?_⟩
      · simp only [qOut, Polynomial.eval_comp]
        exact qMP.monotone_eval_nat (by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          omega)
      · rw [kptRemDisjList_step W_U W_V n m i hilt, disjList_cons]
        exact hπB
  obtain ⟨q, hq⟩ := hSuf (m - 1) (by omega)
  refine ⟨q, fun n ↦ ?_⟩
  obtain ⟨π, hlen, hp⟩ := hq n
  rw [Nat.sub_self] at hp
  rw [kptInductionFormula_def, ← kptRemDisjList_zero W_U W_V n m, disjList_cons]
  exact ⟨π, hlen, hp⟩

end Papers.arxiv_2004_02448
