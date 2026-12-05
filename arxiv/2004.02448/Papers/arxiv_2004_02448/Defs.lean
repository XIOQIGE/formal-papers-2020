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

public import PaperLib.Logic.ProofTheory.BoundedDepthLK
public import PaperLib.Logic.ProofTheory.CookReckhow
public import PaperLib.Logic.ProofTheory.SequentVerifier
public import PaperLib.Logic.ProofTheory.SequentSimulation
public import Papers.arxiv_2004_02448.HybridFrequency

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for KPT Interpolation, Short Disjointness Proofs, and the Induction Disjunction

Core definitions from Jan Krajíček, *"A limitation on the KPT interpolation"* (`arXiv:2004.02448`,
LMCS 16(3:9)2020), built on canonical `PaperLib` carriers:
- Disjoint auxiliary-variable condition `DisjointYVars` and interactive Student-Teacher predicate
  `KPTWinAt` (`limitation-lmcs.tex`, Definition 1);
- `HasKPTInterpolation` for polynomial-time proof verifiers `IsPropProofVerifier`,
  `HasKPTInterpolationCR` for Cook–Reckhow systems `IsCookReckhow`, equivalence
  `hasKPTInterpolationCR_iff`, and positive benchmark `exists_kpt_m_eq_two_benchmark` (`m = 2`,
  `k = 2`, line 120);
- Uniform propositional disjointness formula `disjointnessFormula`, short disjointness proofs
  `HasShortDisjointnessProofs`, and block variable maps `varU`, `varV`, `varDisj` yielding the
  `(m + 1)`-disjunct induction formula `kptInductionFormula` (Equation `(5)`);
- Cut-free/modus-ponens simulation interfaces (`ContainsCutFreeLK`, `HasPolyModusPonens`).
-/

public section

namespace Papers.arxiv_2004_02448

open BooleanCircuit BooleanCircuit.Formula Computability ProofComplexity

/-! ## KPT Interpolation Definition and $m = 2$ Benchmark -/

/-- Pairwise disjointness of the auxiliary (`y`-variable, index `≥ n`) tuples across all
disjuncts of `Ds` (`limitation-lmcs.tex`, line 99). -/
def DisjointYVars (n : ℕ) (Ds : List (Formula ℕ)) : Prop :=
  ∀ i j : Fin Ds.length, i ≠ j → ∀ v ∈ yVarsList n Ds[i], v ∉ yVarsList n Ds[j]

/-- Definitional unfolding of `DisjointYVars`. -/
lemma disjointYVars_def (n : ℕ) (Ds : List (Formula ℕ)) :
    DisjointYVars n Ds =
      (∀ i j : Fin Ds.length, i ≠ j → ∀ v ∈ yVarsList n Ds[i], v ∉ yVarsList n Ds[j]) := by
  rfl

/-- Equivalence characterization of `DisjointYVars`. -/
@[simp, grind =] lemma disjointYVars_iff {n : ℕ} {Ds : List (Formula ℕ)} :
    DisjointYVars n Ds ↔
      ∀ i j : Fin Ds.length, i ≠ j → ∀ v ∈ yVarsList n Ds[i], v ∉ yVarsList n Ds[j] :=
  Iff.rfl

/-- `DisjointYVars` follows whenever each disjunct's `≥ n` variables lie in pairwise disjoint
coordinate sets `S i`. -/
lemma disjointYVars_of_vars_subset {n : ℕ} {Ds : List (Formula ℕ)} (S : Fin Ds.length → Set ℕ)
    (hsub : ∀ i : Fin Ds.length, ∀ v ∈ Ds[i].vars, n ≤ v → v ∈ S i)
    (hdisj : ∀ i j : Fin Ds.length, i ≠ j → Disjoint (S i) (S j)) :
    DisjointYVars n Ds := fun i j hij v hvi hvj ↦
  let h1 := mem_yVarsList.mp hvi
  let h2 := mem_yVarsList.mp hvj
  Set.disjoint_left.mp (hdisj i j hij) (hsub i v h1.1 h1.2) (hsub j v h2.1 h2.2)

/-- Recursive `k`-round Student–Teacher winning condition from round `r` with counterexample
history `hist` (`limitation-lmcs.tex`, lines 101–110): at round `r < k`, Student selects
`idx = f ⟨r, hr⟩ (a, π, hist)` (`< Ds.length`), and either `Ds[idx](a, y_idx)` is a tautology
or (when `r + 1 < k`) whenever `b idx` falsifies `Ds[idx](a, ·)` the game continues at `r + 1`
with `hist ++ [b idx]`. -/
def KPTWinAt (Ds : List (Formula ℕ)) (k : ℕ)
    (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ)
    (a π : List Bool) (b : Fin Ds.length → List Bool)
    (r : ℕ) (hist : List (List Bool)) : Prop :=
  if hr : r < k then
    let idx := f ⟨r, hr⟩ (a, π, hist)
    ∃ hidx : idx < Ds.length,
      if _ : r + 1 < k then
        (Ds[idx].substPrefix a).IsTautology ∨
          ((Ds[idx].substPrefix a).eval (envOfList (yVarsList a.length Ds[idx]) (b ⟨idx, hidx⟩))
            = false → KPTWinAt Ds k f a π b (r + 1) (hist ++ [b ⟨idx, hidx⟩]))
      else (Ds[idx].substPrefix a).IsTautology
  else False
termination_by k - r
decreasing_by omega

/-- Unfolding lemma for `KPTWinAt` at an active round `r < k`. -/
lemma kptWinAt_of_lt {Ds : List (Formula ℕ)} {k : ℕ}
    {f : Fin k → List Bool × List Bool × List (List Bool) → ℕ}
    {a π : List Bool} {b : Fin Ds.length → List Bool} {r : ℕ} {hist : List (List Bool)}
    (hr : r < k) :
    KPTWinAt Ds k f a π b r hist ↔
      ∃ hidx : f ⟨r, hr⟩ (a, π, hist) < Ds.length,
        let idx := f ⟨r, hr⟩ (a, π, hist)
        if _ : r + 1 < k then
          (Ds[idx].substPrefix a).IsTautology ∨
            ((Ds[idx].substPrefix a).eval
              (envOfList (yVarsList a.length Ds[idx]) (b ⟨idx, hidx⟩)) = false →
              KPTWinAt Ds k f a π b (r + 1) (hist ++ [b ⟨idx, hidx⟩]))
        else (Ds[idx].substPrefix a).IsTautology := by
  rw [KPTWinAt]; simp [hr]

/-- Round-advance extraction from `KPTWinAt`: if `r + 1 < k` and `b ⟨idx, _⟩` falsifies
`Ds[idx].substPrefix a`, then `KPTWinAt` advances to `r + 1` with `hist ++ [b ⟨idx, _⟩]`. -/
lemma kptWinAt_step_of_eval_false {Ds : List (Formula ℕ)} {k : ℕ}
    {f : Fin k → List Bool × List Bool × List (List Bool) → ℕ}
    {a π : List Bool} {b : Fin Ds.length → List Bool} {r : ℕ} {hist : List (List Bool)}
    (hr1 : r + 1 < k) (hwin : KPTWinAt Ds k f a π b r hist)
    {idx : ℕ} (hf : f ⟨r, Nat.lt_of_succ_lt hr1⟩ (a, π, hist) = idx) (hidx : idx < Ds.length)
    (heval : (Ds[idx].substPrefix a).eval
      (envOfList (yVarsList a.length Ds[idx]) (b ⟨idx, hidx⟩)) = false) :
    KPTWinAt Ds k f a π b (r + 1) (hist ++ [b ⟨idx, hidx⟩]) := by
  have hr : r < k := Nat.lt_of_succ_lt hr1
  obtain ⟨hidx', hbranch⟩ := (kptWinAt_of_lt hr).mp hwin
  simp only [hr1, ↓reduceDIte] at hbranch
  rcases hbranch with htaut | himp
  · have htrue : (Ds[idx].substPrefix a).eval
        (envOfList (yVarsList a.length Ds[idx]) (b ⟨idx, hidx⟩)) = true := by
      simpa [hf] using isTautology_iff.mp htaut _
    exact absurd (heval.symm.trans htrue) Bool.false_ne_true
  · have hcond : (Ds[f ⟨r, hr⟩ (a, π, hist)].substPrefix a).eval
        (envOfList (yVarsList a.length Ds[f ⟨r, hr⟩ (a, π, hist)]) (b ⟨_, hidx'⟩)) = false := by
      simpa [hf] using heval
    simpa [hf] using himp hcond

/-- Last-round consequence of `KPTWinAt` when `r + 1 = k`. -/
lemma kptWinAt_last {Ds : List (Formula ℕ)} {k : ℕ}
    {f : Fin k → List Bool × List Bool × List (List Bool) → ℕ}
    {a π : List Bool} {b : Fin Ds.length → List Bool} {r : ℕ} {hist : List (List Bool)}
    (hr : r < k) (hlast : ¬ r + 1 < k) (hwin : KPTWinAt Ds k f a π b r hist) :
    ∃ hidx : f ⟨r, hr⟩ (a, π, hist) < Ds.length,
      (Ds[f ⟨r, hr⟩ (a, π, hist)].substPrefix a).IsTautology := by
  obtain ⟨hidx, hbranch⟩ := (kptWinAt_of_lt hr).mp hwin
  simp only [hlast, ↓reduceDIte] at hbranch
  exact ⟨hidx, hbranch⟩

/-- KPT interpolation for a propositional proof verifier `V` (`limitation-lmcs.tex`,
Definition 1): there exist a constant `k ≥ 1` and `k` polynomial-time Student functions
`f_0, ..., f_{k-1}` solving the interactive tautology-selection game for every `V`-proved
disjunction with disjoint auxiliary variables. -/
def HasKPTInterpolation (V : List Bool × List Bool → Bool) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ),
    (∀ r : Fin k, ComputableInPolyTime
      (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) ∧
    ∀ (Ds : List (Formula ℕ)) (π a : List Bool),
      Proves V (disjList Ds) π → DisjointYVars a.length Ds →
      ∀ b : Fin Ds.length → List Bool,
        (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
        KPTWinAt Ds k f a π b 0 []

/-- Definitional unfolding of `HasKPTInterpolation`. -/
lemma hasKPTInterpolation_def (V : List Bool × List Bool → Bool) :
    HasKPTInterpolation V =
      (∃ (k : ℕ) (_ : 1 ≤ k) (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ),
        (∀ r : Fin k, ComputableInPolyTime
          (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) ∧
        ∀ (Ds : List (Formula ℕ)) (π a : List Bool),
          Proves V (disjList Ds) π → DisjointYVars a.length Ds →
          ∀ b : Fin Ds.length → List Bool,
            (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
            KPTWinAt Ds k f a π b 0 []) := by rfl

/-- Equivalence characterization of `HasKPTInterpolation`. -/
@[simp, grind =] lemma hasKPTInterpolation_iff {V : List Bool × List Bool → Bool} :
    HasKPTInterpolation V ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ),
        (∀ r : Fin k, ComputableInPolyTime
          (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) ∧
        ∀ (Ds : List (Formula ℕ)) (π a : List Bool),
          Proves V (disjList Ds) π → DisjointYVars a.length Ds →
          ∀ b : Fin Ds.length → List Bool,
            (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
            KPTWinAt Ds k f a π b 0 [] := Iff.rfl

/-- KPT interpolation for a Cook–Reckhow propositional proof system `P : List Bool → List Bool`. -/
def HasKPTInterpolationCR (P : List Bool → List Bool) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ),
    (∀ r : Fin k, ComputableInPolyTime
      (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) ∧
    ∀ (Ds : List (Formula ℕ)) (π a : List Bool),
      P π = encodeFormula (disjList Ds) → DisjointYVars a.length Ds →
      ∀ b : Fin Ds.length → List Bool,
        (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
        KPTWinAt Ds k f a π b 0 []

/-- Definitional unfolding of `HasKPTInterpolationCR`. -/
lemma hasKPTInterpolationCR_def (P : List Bool → List Bool) :
    HasKPTInterpolationCR P =
      (∃ (k : ℕ) (_ : 1 ≤ k) (f : Fin k → List Bool × List Bool × List (List Bool) → ℕ),
        (∀ r : Fin k, ComputableInPolyTime
          (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) ∧
        ∀ (Ds : List (Formula ℕ)) (π a : List Bool),
          P π = encodeFormula (disjList Ds) → DisjointYVars a.length Ds →
          ∀ b : Fin Ds.length → List Bool,
            (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
            KPTWinAt Ds k f a π b 0 []) := by rfl

/-- `HasKPTInterpolationCR P` coincides with `HasKPTInterpolation (verifierOfCookReckhow P)`. -/
@[simp, grind =] theorem hasKPTInterpolationCR_iff (P : List Bool → List Bool) :
    HasKPTInterpolationCR P ↔ HasKPTInterpolation (verifierOfCookReckhow P) := by
  simp only [HasKPTInterpolationCR, HasKPTInterpolation, proves_iff, verifierOfCookReckhow_def,
    listBeq_iff]

/-- Every sound proof verifier admits `2`-round (`k = 2`) KPT interpolation when restricted to
two-disjunct disjunctions `m = 2` (`limitation-lmcs.tex`, lines 120–121). -/
theorem exists_kpt_m_eq_two_benchmark {V : List Bool × List Bool → Bool}
    [hV : IsPropProofVerifier V] :
    ∃ (f : Fin 2 → List Bool × List Bool × List (List Bool) → ℕ),
      (∀ r : Fin 2, ComputableInPolyTime
        (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) ∧
      ∀ (Ds : List (Formula ℕ)) (_hlen : Ds.length = 2) (π a : List Bool),
        Proves V (disjList Ds) π → DisjointYVars a.length Ds →
        ∀ b : Fin Ds.length → List Bool,
          (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
          KPTWinAt Ds 2 f a π b 0 [] := by
  let f : Fin 2 → List Bool × List Bool × List (List Bool) → ℕ := fun r _ ↦ r.val
  refine ⟨f, fun r ↦ computableInPolyTime_const _ natToBitsLSB r.val,
    fun Ds hlen π a hPr hDisj b _ ↦ ?_⟩
  have hTaut : (disjList Ds).IsTautology := hV.sound hPr
  rw [kptWinAt_of_lt (by decide : 0 < 2)]
  refine ⟨by change 0 < Ds.length; omega, ?_⟩
  simp only [show (0 : ℕ) + 1 < 2 by decide, ↓reduceDIte]
  right; intro heval0
  rw [kptWinAt_of_lt (by decide : 1 < 2)]
  refine ⟨by change 1 < Ds.length; omega, ?_⟩
  simp only [show ¬ ((1 : ℕ) + 1 < 2) by decide, ↓reduceDIte]
  rw [isTautology_iff]; intro v
  let i₀ : Fin Ds.length := ⟨0, by omega⟩
  let i₁ : Fin Ds.length := ⟨1, by omega⟩
  let y₀ := envOfList (yVarsList a.length Ds[0]) (b i₀)
  let w : ℕ → Bool := fun x ↦ if x ∈ yVarsList a.length Ds[0] then y₀ x else v x
  have hev₀ : (Ds[0].substPrefix a).eval w = false := by
    rw [← heval0]
    refine eval_congr_vars _ fun x hx ↦ ?_
    have hmem := mem_vars_substPrefix.mp hx
    have hx₀ : x ∈ yVarsList a.length Ds[0] := mem_yVarsList.mpr hmem
    dsimp only [w, y₀, i₀, f, Fin.val_zero]
    simp only [hx₀, ↓reduceIte]
  have hev₁ : (Ds[1].substPrefix a).eval w = (Ds[1].substPrefix a).eval v := by
    refine eval_congr_vars _ fun x hx ↦ ?_
    have hmem := mem_vars_substPrefix.mp hx
    have hnot : x ∉ yVarsList a.length Ds[0] := fun h0 ↦
      hDisj i₁ i₀ (Fin.ne_of_val_ne Nat.one_ne_zero) x (mem_yVarsList.mpr hmem) h0
    dsimp only [w]
    simp only [hnot, ↓reduceIte]
  rw [← hev₁]
  let w' : ℕ → Bool := fun x ↦ if h : x < a.length then a[x] else w x
  have hdisjT : (disjList Ds).eval w' = true := isTautology_iff.mp hTaut w'
  rcases (eval_disjList_bool Ds w').mp hdisjT with ⟨ψ, hψ, hψt⟩
  have hidx : ∃ j : Fin Ds.length, Ds[j] = ψ := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hψ
    exact ⟨⟨j, hj⟩, rfl⟩
  rcases hidx with ⟨⟨j, hj⟩, rfl⟩
  have hj2 : j = 0 ∨ j = 1 := by omega
  rcases hj2 with rfl | rfl
  · have : (Ds[0].substPrefix a).eval w = true := by rwa [eval_substPrefix]
    exact absurd (hev₀.symm.trans this) Bool.false_ne_true
  · simpa [eval_substPrefix] using hψt

/-- Benchmark instantiation: `truthTableVerify` satisfies `2`-round KPT interpolation for
`m = 2`. -/
theorem exists_kpt_m_eq_two_truthTable :
    ∃ (f : Fin 2 → List Bool × List Bool × List (List Bool) → ℕ),
      (∀ r : Fin 2, ComputableInPolyTime
        (encodeProdList id (encodeProdList id encodeBoolListList)) natToBitsLSB (f r)) ∧
      ∀ (Ds : List (Formula ℕ)) (_hlen : Ds.length = 2) (π a : List Bool),
        Proves truthTableVerify (disjList Ds) π → DisjointYVars a.length Ds →
        ∀ b : Fin Ds.length → List Bool,
          (∀ j : Fin Ds.length, (b j).length = (yVarsList a.length Ds[j]).length) →
          KPTWinAt Ds 2 f a π b 0 [] :=
  exists_kpt_m_eq_two_benchmark (V := truthTableVerify)

/-! ## Propositional Disjointness Formula, Short Disjointness Proofs, and Block Renaming -/

/-- Shifts auxiliary variables `≥ n` of `V`'s NP formula by `aU` so `U` and `V` share primary
input variables `0, ..., n - 1` while keeping auxiliary witnesses disjoint. -/
def shiftV (n aU v : ℕ) : ℕ := if v < n then v else v + aU

/-- Definitional unfolding of `shiftV`. -/
lemma shiftV_def (n aU v : ℕ) : shiftV n aU v = if v < n then v else v + aU := by rfl

@[simp, grind =] lemma shiftV_of_lt {n aU v : ℕ} (hv : v < n) : shiftV n aU v = v := by
  simp [shiftV_def, hv]

@[simp, grind =] lemma shiftV_of_le {n aU v : ℕ} (hv : n ≤ v) : shiftV n aU v = v + aU := by
  simp [shiftV_def, Nat.not_lt_of_ge hv]

/-- Uniform propositional formula `¬U(x, y) ∨ ¬V(x, z)` asserting `U_n ∩ V_n = ∅` on primary
atoms `0, ..., n - 1` and disjoint auxiliary atoms `[n, n + aU)` and `[n + aU, n + aU + aV)`
(`limitation-lmcs.tex`, lines 135, 225–226). -/
noncomputable def disjointnessFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n : ℕ) : Formula ℕ :=
  (W_U.formula n).compl.sup ((W_V.formula n).mapInput (shiftV n (W_U.auxCount n))).compl

/-- Definitional unfolding of `disjointnessFormula`. -/
lemma disjointnessFormula_def {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n : ℕ) :
    disjointnessFormula W_U W_V n =
      (W_U.formula n).compl.sup ((W_V.formula n).mapInput (shiftV n (W_U.auxCount n))).compl := by
  rfl

/-- `disjointnessFormula W_U W_V n` is a $\Sigma$-depth-$1$ formula. -/
theorem isSigmaDepthOne_disjointnessFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n : ℕ) :
    (disjointnessFormula W_U W_V n).IsSigmaDepthOne :=
  (IsSigmaDepthOne.compl_pi (W_U.isPiDepthOne_formula n)).sup
    (IsSigmaDepthOne.compl_pi ((W_V.isPiDepthOne_formula n).mapInput _))

/-- `disjointnessFormula W_U W_V n` belongs to `Formula.IsDepth32`. -/
theorem isDepth32_disjointnessFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n : ℕ) :
    (disjointnessFormula W_U W_V n).IsDepth32 :=
  (isSigmaDepthOne_disjointnessFormula W_U W_V n).isDepth32

/-- Every variable in `disjointnessFormula W_U W_V n` is strictly below
`n + W_U.auxCount n + W_V.auxCount n`. -/
theorem vars_disjointnessFormula_lt {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n : ℕ) {v : ℕ}
    (hv : v ∈ (disjointnessFormula W_U W_V n).vars) :
    v < n + W_U.auxCount n + W_V.auxCount n := by
  rw [disjointnessFormula_def, vars_sup, vars_compl, vars_compl, vars_mapInput,
    Finset.mem_union] at hv
  rcases hv with hU | hV
  · exact Nat.lt_of_lt_of_le (W_U.vars_formula_lt n hU) (Nat.le_add_right _ _)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hV
    have hlt := W_V.vars_formula_lt n hw
    by_cases hwn : w < n <;> simp [shiftV, hwn] <;> omega

/-- Whenever `U` and `Vset` are disjoint, `disjointnessFormula W_U W_V n` is a tautology. -/
theorem isTautology_disjointnessFormula {U Vset : Set (List Bool)} (hUV : Disjoint U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n : ℕ) :
    (disjointnessFormula W_U W_V n).IsTautology := by
  rw [isTautology_iff]; intro σ
  by_contra hfalse
  have hbot : (disjointnessFormula W_U W_V n).eval σ = false := Bool.eq_false_iff.mpr hfalse
  rw [disjointnessFormula_def, eval_sup, eval_compl, eval_compl] at hbot
  have hbot' : (W_U.formula n).eval σ = true ∧
      ((W_V.formula n).mapInput (shiftV n (W_U.auxCount n))).eval σ = true := by
    cases h1 : (W_U.formula n).eval σ <;>
      cases h2 : ((W_V.formula n).mapInput (shiftV n (W_U.auxCount n))).eval σ <;>
      simp_all
  let x : Fin n → Bool := fun j ↦ σ j.val
  let y : Fin (W_U.auxCount n) → Bool := fun k ↦ σ (n + k.val)
  let z : Fin (W_V.auxCount n) → Bool := fun k ↦ σ (n + W_U.auxCount n + k.val)
  have hxU : List.ofFn x ∈ U := by
    rw [← W_U.exists_eval_formula_iff n x]
    refine ⟨y, (eval_congr_vars _ fun v hv ↦ ?_).trans hbot'.1⟩
    have hlt := W_U.vars_formula_lt n hv
    by_cases hvn : v < n
    · simpa [x] using tseitinEnv_left x y ⟨v, hvn⟩
    · have hlt' : v - n < W_U.auxCount n := by omega
      have := tseitinEnv_right x y ⟨v - n, hlt'⟩
      simpa [y, show n + (v - n) = v by omega] using this
  have hxV : List.ofFn x ∈ Vset := by
    rw [← W_V.exists_eval_formula_iff n x]
    refine ⟨z, (eval_congr_vars _ fun v hv ↦ ?_).trans (by
      simpa [eval_mapInput] using hbot'.2)⟩
    have hlt := W_V.vars_formula_lt n hv
    by_cases hvn : v < n
    · simp only [Function.comp_apply, shiftV_of_lt hvn]
      simpa [x] using tseitinEnv_left x z ⟨v, hvn⟩
    · have hvn' : n ≤ v := Nat.not_lt.mp hvn
      have hlt' : v - n < W_V.auxCount n := by omega
      simp only [Function.comp_apply, shiftV_of_le hvn']
      have := tseitinEnv_right x z ⟨v - n, hlt'⟩
      rw [show n + (v - n) = v by omega] at this
      simpa [z, show n + W_U.auxCount n + (v - n) = v + W_U.auxCount n by omega] using this
  exact Set.disjoint_left.mp hUV hxU hxV

/-- Hypothesis (1) of Theorem 2 (`limitation-lmcs.tex`, line 135): the propositional
disjointness formulas `disjointnessFormula W_U W_V n` (under arbitrary injective variable
renamings on `[0, n + aU + aV)`) admit polynomial-size `V`-proofs. -/
def HasShortDisjointnessProofs (V : List Bool × List Bool → Bool)
    {U Vset : Set (List Bool)} (W_U : NPWitness U) (W_V : NPWitness Vset) : Prop :=
  ∃ q : Polynomial ℕ, ∀ (n : ℕ) (f : ℕ → ℕ),
    Set.InjOn f (Set.Iio (n + W_U.auxCount n + W_V.auxCount n)) →
    ∃ π : List Bool,
      π.length ≤ q.eval (encodeFormula ((disjointnessFormula W_U W_V n).mapInput f)).length ∧
      Proves V ((disjointnessFormula W_U W_V n).mapInput f) π

/-- Definitional unfolding of `HasShortDisjointnessProofs`. -/
lemma hasShortDisjointnessProofs_def (V : List Bool × List Bool → Bool)
    {U Vset : Set (List Bool)} (W_U : NPWitness U) (W_V : NPWitness Vset) :
    HasShortDisjointnessProofs V W_U W_V =
      (∃ q : Polynomial ℕ, ∀ (n : ℕ) (f : ℕ → ℕ),
        Set.InjOn f (Set.Iio (n + W_U.auxCount n + W_V.auxCount n)) →
        ∃ π : List Bool,
          π.length ≤
            q.eval (encodeFormula ((disjointnessFormula W_U W_V n).mapInput f)).length ∧
          Proves V ((disjointnessFormula W_U W_V n).mapInput f) π) := by rfl

/-- Equivalence characterization of `HasShortDisjointnessProofs`. -/
@[simp, grind =] lemma hasShortDisjointnessProofs_iff {V : List Bool × List Bool → Bool}
    {U Vset : Set (List Bool)} {W_U : NPWitness U} {W_V : NPWitness Vset} :
    HasShortDisjointnessProofs V W_U W_V ↔
      ∃ q : Polynomial ℕ, ∀ (n : ℕ) (f : ℕ → ℕ),
        Set.InjOn f (Set.Iio (n + W_U.auxCount n + W_V.auxCount n)) →
        ∃ π : List Bool,
          π.length ≤
            q.eval (encodeFormula ((disjointnessFormula W_U W_V n).mapInput f)).length ∧
          Proves V ((disjointnessFormula W_U W_V n).mapInput f) π := Iff.rfl

/-- Cut-free `LK` p-simulation predicate (`limitation-lmcs.tex`, Remark (3)). -/
def ContainsCutFreeLK (V : List Bool × List Bool → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ (t : SeqLKTree ℕ) (φ : Formula ℕ),
    t.IsCutFreeDeriv [] [φ] → ∃ π : List Bool, π.length ≤ q.eval t.formulaBitSum ∧ Proves V φ π

/-- Definitional unfolding of `ContainsCutFreeLK`. -/
lemma containsCutFreeLK_def (V : List Bool × List Bool → Bool) :
    ContainsCutFreeLK V =
      (∃ q : Polynomial ℕ, ∀ (t : SeqLKTree ℕ) (φ : Formula ℕ),
        t.IsCutFreeDeriv [] [φ] →
        ∃ π : List Bool, π.length ≤ q.eval t.formulaBitSum ∧ Proves V φ π) := by rfl

/-- Polynomial-size modus ponens simulation predicate (`limitation-lmcs.tex`, Remark (3)). -/
def HasPolyModusPonens (V : List Bool × List Bool → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ (φ ψ : Formula ℕ) (π₁ π₂ : List Bool),
    Proves V φ π₁ → Proves V (φ.compl.sup ψ) π₂ →
    ∃ π₃ : List Bool,
      π₃.length ≤ q.eval (π₁.length + π₂.length + (encodeFormula φ).length +
        (encodeFormula ψ).length) ∧ Proves V ψ π₃

/-- Definitional unfolding of `HasPolyModusPonens`. -/
lemma hasPolyModusPonens_def (V : List Bool × List Bool → Bool) :
    HasPolyModusPonens V =
      (∃ q : Polynomial ℕ, ∀ (φ ψ : Formula ℕ) (π₁ π₂ : List Bool),
        Proves V φ π₁ → Proves V (φ.compl.sup ψ) π₂ →
        ∃ π₃ : List Bool,
          π₃.length ≤ q.eval (π₁.length + π₂.length + (encodeFormula φ).length +
            (encodeFormula ψ).length) ∧ Proves V ψ π₃) := by rfl

/-- Every proof verifier satisfying `ContainsLK32` contains cut-free `LK`. -/
theorem IsPropProofVerifier.ContainsLK32.to_containsCutFreeLK {V : List Bool × List Bool → Bool}
    (hLK : IsPropProofVerifier.ContainsLK32 V) : ContainsCutFreeLK V := by
  obtain ⟨q, hq⟩ := isPropProofVerifier_containsLK32_iff.mp hLK
  refine ⟨q, fun t φ hcf ↦ ?_⟩
  have h0 : t.IsCut32DerivFrom ∅ [] [φ] := hcf.isCut32DerivFrom ∅
  have hsem : t.premises = [] := by
    by_contra hne
    obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil t.premises hne
    exact (SeqLKTree.isCutFreeDeriv_iff.mp hcf).mem_premises hγ
  obtain ⟨π, hlen, hP⟩ := hq ∅ t φ (fun _ ↦ []) h0 (fun _ h ↦ h.elim)
  refine ⟨π, ?_, hP⟩
  simpa [hsem] using hlen

/-- Block variable map for `U(x_i, y_i)` in the `m`-block induction disjunction. -/
def varU (n m aU aV i v : ℕ) : ℕ :=
  if v < n then i * n + v else m * n + i * (aU + aV) + (v - n)

/-- Definitional unfolding of `varU`. -/
lemma varU_def (n m aU aV i v : ℕ) :
    varU n m aU aV i v = if v < n then i * n + v else m * n + i * (aU + aV) + (v - n) := by rfl

@[simp, grind =] lemma varU_of_lt {n m aU aV i v : ℕ} (hv : v < n) :
    varU n m aU aV i v = i * n + v := by simp [varU_def, hv]

@[simp, grind =] lemma varU_of_le {n m aU aV i v : ℕ} (hv : n ≤ v) :
    varU n m aU aV i v = m * n + i * (aU + aV) + (v - n) := by
  simp [varU_def, Nat.not_lt_of_ge hv]

/-- Block variable map for `V(x_i, z_i)` in the `m`-block induction disjunction. -/
def varV (n m aU aV i v : ℕ) : ℕ :=
  if v < n then i * n + v else m * n + i * (aU + aV) + aU + (v - n)

/-- Definitional unfolding of `varV`. -/
lemma varV_def (n m aU aV i v : ℕ) :
    varV n m aU aV i v = if v < n then i * n + v else m * n + i * (aU + aV) + aU + (v - n) := by
  rfl

@[simp, grind =] lemma varV_of_lt {n m aU aV i v : ℕ} (hv : v < n) :
    varV n m aU aV i v = i * n + v := by simp [varV_def, hv]

@[simp, grind =] lemma varV_of_le {n m aU aV i v : ℕ} (hv : n ≤ v) :
    varV n m aU aV i v = m * n + i * (aU + aV) + aU + (v - n) := by
  simp [varV_def, Nat.not_lt_of_ge hv]

/-- Block variable map for `disjointnessFormula W_U W_V n` at block `i`. -/
def varDisj (n m aU aV i v : ℕ) : ℕ :=
  if v < n then i * n + v
  else if v < n + aU then m * n + i * (aU + aV) + (v - n)
  else m * n + i * (aU + aV) + aU + (v - (n + aU))

/-- Definitional unfolding of `varDisj`. -/
lemma varDisj_def (n m aU aV i v : ℕ) :
    varDisj n m aU aV i v =
      if v < n then i * n + v
      else if v < n + aU then m * n + i * (aU + aV) + (v - n)
      else m * n + i * (aU + aV) + aU + (v - (n + aU)) := by rfl

/-- `varDisj` agrees with `varU` below `n + aU`. -/
lemma varDisj_of_lt_add {n m aU aV i v : ℕ} (hv : v < n + aU) :
    varDisj n m aU aV i v = varU n m aU aV i v := by
  rw [varDisj_def, varU_def]; split_ifs with h1 <;> simp

/-- `varDisj` composed with `shiftV n aU` equals `varV` everywhere. -/
lemma varDisj_shiftV {n m aU aV i v : ℕ} :
    varDisj n m aU aV i (shiftV n aU v) = varV n m aU aV i v := by
  rw [shiftV_def, varDisj_def, varV_def]
  by_cases hvn : v < n
  · simp [hvn]
  · simp only [hvn, ↓reduceIte]
    have h1 : ¬ (v + aU < n) := by omega
    have h2 : ¬ (v + aU < n + aU) := by omega
    simp only [h1, ↓reduceIte, h2]
    omega

/-- `varDisj n m aU aV i` is injective on `Set.Iio (n + aU + aV)` whenever `i < m`. -/
theorem injOn_varDisj {n m aU aV i : ℕ} (hi : i < m) :
    Set.InjOn (varDisj n m aU aV i) (Set.Iio (n + aU + aV)) := by
  intro v₁ hv₁ v₂ hv₂ heq
  simp only [Set.mem_Iio] at hv₁ hv₂
  have hmn : i * n + n ≤ m * n := by
    rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right n hi
  rw [varDisj_def, varDisj_def] at heq
  split_ifs at heq with h1 h2 h3 h4 <;> omega

/-- Block `i` translation `U(x_i, y_i)` of `W_U.formula n`. -/
noncomputable def kptUFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) : Formula ℕ :=
  (W_U.formula n).mapInput (varU n m (W_U.auxCount n) (W_V.auxCount n) i)

/-- Definitional unfolding of `kptUFormula`. -/
lemma kptUFormula_def {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) :
    kptUFormula W_U W_V n m i =
      (W_U.formula n).mapInput (varU n m (W_U.auxCount n) (W_V.auxCount n) i) := by rfl

/-- Block `i` translation `V(x_i, z_i)` of `W_V.formula n`. -/
noncomputable def kptVFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) : Formula ℕ :=
  (W_V.formula n).mapInput (varV n m (W_U.auxCount n) (W_V.auxCount n) i)

/-- Definitional unfolding of `kptVFormula`. -/
lemma kptVFormula_def {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) :
    kptVFormula W_U W_V n m i =
      (W_V.formula n).mapInput (varV n m (W_U.auxCount n) (W_V.auxCount n) i) := by rfl

private lemma mapInput_congr_vars {α β : Type*} [DecidableEq α] {f g : α → β} {φ : Formula α}
    (h : ∀ v ∈ φ.vars, f v = g v) : φ.mapInput f = φ.mapInput g := by
  induction φ with
  | bot => rfl
  | top => rfl
  | var x => exact congrArg Formula.var (h x (by simp))
  | compl φ ih => exact congrArg Formula.compl (ih fun v hv ↦ h v (by simpa using hv))
  | inf φ₁ φ₂ ih₁ ih₂ =>
    exact congrArg₂ Formula.inf
      (ih₁ fun v hv ↦ h v (by simp [hv])) (ih₂ fun v hv ↦ h v (by simp [hv]))
  | sup φ₁ φ₂ ih₁ ih₂ =>
    exact congrArg₂ Formula.sup
      (ih₁ fun v hv ↦ h v (by simp [hv])) (ih₂ fun v hv ↦ h v (by simp [hv]))

/-- Renaming `disjointnessFormula W_U W_V n` by `varDisj n m aU aV i` yields
`¬U(x_i, y_i) ∨ ¬V(x_i, z_i)`. -/
theorem mapInput_varDisj_disjointnessFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) :
    (disjointnessFormula W_U W_V n).mapInput (varDisj n m (W_U.auxCount n) (W_V.auxCount n) i) =
      (kptUFormula W_U W_V n m i).compl.sup (kptVFormula W_U W_V n m i).compl := by
  rw [disjointnessFormula_def, mapInput_sup, mapInput_compl, mapInput_compl, mapInput_comp,
    kptUFormula_def, kptVFormula_def]
  congr 2
  · exact mapInput_congr_vars fun v hv ↦
      varDisj_of_lt_add (W_U.vars_formula_lt n hv)
  · exact mapInput_congr_vars fun v _ ↦ varDisj_shiftV

/-- Both `kptUFormula` and `kptVFormula` are $\Pi$-depth-$1$, and their complements are
$\Sigma$-depth-$1$. -/
theorem isPiDepthOne_kptUFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) :
    (kptUFormula W_U W_V n m i).IsPiDepthOne :=
  (W_U.isPiDepthOne_formula n).mapInput _

/-- `kptVFormula` is $\Pi$-depth-$1$. -/
theorem isPiDepthOne_kptVFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) :
    (kptVFormula W_U W_V n m i).IsPiDepthOne :=
  (W_V.isPiDepthOne_formula n).mapInput _

/-- `(m + 1)`-element list of disjuncts for Equation `(5)` (`limitation-lmcs.tex`, line 210):
`¬U_0`, `¬V_{j-1} ∧ ¬U_j` for `1 ≤ j < m`, and `¬V_{m-1}`. -/
noncomputable def kptInductionDisjuncts {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) : List (Formula ℕ) :=
  [(kptUFormula W_U W_V n m 0).compl] ++
    ((List.range (m - 1)).map fun i ↦
      (kptVFormula W_U W_V n m i).compl.inf (kptUFormula W_U W_V n m (i + 1)).compl) ++
    [(kptVFormula W_U W_V n m (m - 1)).compl]

/-- Definitional unfolding of `kptInductionDisjuncts`. -/
lemma kptInductionDisjuncts_def {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) :
    kptInductionDisjuncts W_U W_V n m =
      [(kptUFormula W_U W_V n m 0).compl] ++
        ((List.range (m - 1)).map fun i ↦
          (kptVFormula W_U W_V n m i).compl.inf (kptUFormula W_U W_V n m (i + 1)).compl) ++
        [(kptVFormula W_U W_V n m (m - 1)).compl] := by rfl

/-- Exact length `m + 1` of `kptInductionDisjuncts` when `1 ≤ m`. -/
@[simp, grind =] lemma length_kptInductionDisjuncts {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (hm : 1 ≤ m) :
    (kptInductionDisjuncts W_U W_V n m).length = m + 1 := by
  rw [kptInductionDisjuncts_def]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
  omega

/-- Formula of the `0`-th disjunct (`¬U_0`). -/
lemma getElem_kptInductionDisjuncts_zero {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ)
    {h0 : 0 < (kptInductionDisjuncts W_U W_V n m).length} :
    (kptInductionDisjuncts W_U W_V n m)[0] = (kptUFormula W_U W_V n m 0).compl := by
  simp [kptInductionDisjuncts_def]

/-- Formula of the `j`-th interior disjunct `¬V_{j-1} ∧ ¬U_j` (`1 ≤ j < m`). -/
lemma getElem_kptInductionDisjuncts_mid {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m)
    {hjlen : j < (kptInductionDisjuncts W_U W_V n m).length} :
    (kptInductionDisjuncts W_U W_V n m)[j] =
      (kptVFormula W_U W_V n m (j - 1)).compl.inf (kptUFormula W_U W_V n m j).compl := by
  dsimp only [kptInductionDisjuncts]
  simp only [List.cons_append, List.nil_append]
  rcases Nat.exists_eq_add_of_le' hj1 with ⟨k, rfl⟩
  have hsub : k < m - 1 := by omega
  simp only [Nat.add_sub_cancel_right, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hsub])]
  simp

/-- Formula of the last disjunct `¬V_{m-1}` (`1 ≤ m`). -/
lemma getElem_kptInductionDisjuncts_last {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (hm : 1 ≤ m)
    {hmlen : m < (kptInductionDisjuncts W_U W_V n m).length} :
    (kptInductionDisjuncts W_U W_V n m)[m] = (kptVFormula W_U W_V n m (m - 1)).compl := by
  dsimp only [kptInductionDisjuncts]
  simp only [List.cons_append, List.nil_append]
  rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
  simp only [Nat.add_comm 1 k, List.getElem_cons_succ, Nat.add_sub_cancel]
  rw [List.getElem_append_right (by simp)]
  simp

/-- The `(m + 1)`-disjunct induction formula, Equation `(5)` (`limitation-lmcs.tex`, line 210). -/
noncomputable def kptInductionFormula {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) : Formula ℕ :=
  disjList (kptInductionDisjuncts W_U W_V n m)

/-- Definitional unfolding of `kptInductionFormula`. -/
lemma kptInductionFormula_def {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) :
    kptInductionFormula W_U W_V n m = disjList (kptInductionDisjuncts W_U W_V n m) := by rfl

private lemma vars_kptUFormula_ge_subset {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) {v : ℕ}
    (hv : v ∈ (kptUFormula W_U W_V n m i).vars) (hge : m * n ≤ v) :
    m * n + i * (W_U.auxCount n + W_V.auxCount n) ≤ v ∧
      v < m * n + i * (W_U.auxCount n + W_V.auxCount n) + W_U.auxCount n := by
  rw [kptUFormula_def, vars_mapInput, Finset.mem_image] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hlt := W_U.vars_formula_lt n hu
  have hmn : i * n + n ≤ m * n := by
    rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right n him
  rw [varU_def] at hge ⊢
  split_ifs at hge ⊢ with hun <;> omega

private lemma vars_kptVFormula_ge_subset {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m i : ℕ) (him : i < m) {v : ℕ}
    (hv : v ∈ (kptVFormula W_U W_V n m i).vars) (hge : m * n ≤ v) :
    m * n + i * (W_U.auxCount n + W_V.auxCount n) + W_U.auxCount n ≤ v ∧
      v < m * n + (i + 1) * (W_U.auxCount n + W_V.auxCount n) := by
  rw [kptVFormula_def, vars_mapInput, Finset.mem_image] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hlt := W_V.vars_formula_lt n hu
  have hmn : i * n + n ≤ m * n := by
    rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right n him
  rw [varV_def] at hge ⊢
  split_ifs at hge ⊢ with hun
  · omega
  · rw [Nat.add_one_mul]
    omega

private def kptDisjBound (n m aU aV k : ℕ) : ℕ :=
  if k = 0 then m * n
  else if k ≤ m then m * n + (k - 1) * (aU + aV) + aU
  else m * n + m * (aU + aV)

private lemma kptDisjBound_mono {n m aU aV : ℕ} (hm : 1 ≤ m) {a b : ℕ} (hab : a ≤ b) :
    kptDisjBound n m aU aV a ≤ kptDisjBound n m aU aV b := by
  have hstep : ∀ k : ℕ, kptDisjBound n m aU aV k ≤ kptDisjBound n m aU aV (k + 1) := by
    intro k
    rw [kptDisjBound, kptDisjBound]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hm]
    · simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rcases lt_trichotomy k m with hlt | hkm | hgt
      · have hle : k ≤ m := hlt.le
        have hle1 : k + 1 ≤ m := hlt
        simp only [hle, hle1, ↓reduceIte, Nat.add_sub_cancel]
        have hmul := Nat.mul_le_mul_right (aU + aV) (by omega : k - 1 ≤ k)
        omega
      · rw [hkm]
        have hne : ¬ (m + 1 ≤ m) := by omega
        simp only [le_rfl, ↓reduceIte, hne]
        have hmul : (m - 1) * (aU + aV) + (aU + aV) = m * (aU + aV) := by
          conv_rhs => rw [← Nat.sub_add_cancel hm, Nat.add_one_mul]
        omega
      · have h1 : ¬ (k ≤ m) := by omega
        have h2 : ¬ (k + 1 ≤ m) := by omega
        simp [h1, h2]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (by rw [← Nat.add_assoc]; exact hstep (a + d))

/-- All `y`-variables (`≥ m * n`) in distinct disjuncts of `kptInductionDisjuncts` are pairwise
disjoint (`limitation-lmcs.tex`, line 214). -/
theorem disjointYVars_kptInductionDisjuncts {U Vset : Set (List Bool)}
    (W_U : NPWitness U) (W_V : NPWitness Vset) (n m : ℕ) (hm : 1 ≤ m) :
    DisjointYVars (m * n) (kptInductionDisjuncts W_U W_V n m) := by
  let aU := W_U.auxCount n
  let aV := W_V.auxCount n
  let Ds := kptInductionDisjuncts W_U W_V n m
  let S : Fin Ds.length → Set ℕ :=
    fun j ↦ Set.Ico (kptDisjBound n m aU aV j.val) (kptDisjBound n m aU aV (j.val + 1))
  have hlen : (kptInductionDisjuncts W_U W_V n m).length = m + 1 :=
    length_kptInductionDisjuncts W_U W_V n m hm
  refine disjointYVars_of_vars_subset S (fun j v hv hge ↦ ?_) (fun j₁ j₂ hj ↦ ?_)
  · have hjle : j.val ≤ m := by
      have hjlt : j.val < m + 1 := hlen ▸ j.isLt
      omega
    simp only [S, Set.mem_Ico]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hjEq : Ds[j] = (kptUFormula W_U W_V n m 0).compl := by
        simpa [Ds, hj0] using getElem_kptInductionDisjuncts_zero W_U W_V n m
          (h0 := by rw [hlen]; omega)
      rw [hjEq, vars_compl] at hv
      have hsub := vars_kptUFormula_ge_subset W_U W_V n m 0 hm hv hge
      have hbd1 : kptDisjBound n m aU aV j.val = m * n := by simp [kptDisjBound, hj0]
      have hbd2 : kptDisjBound n m aU aV (j.val + 1) = m * n + aU := by
        simp [kptDisjBound, hj0, hm]
      rw [hbd1, hbd2]
      simpa [aU] using hsub
    · rcases Nat.lt_or_eq_of_le hjle with hjm | hjm
      · have hjEq : Ds[j] =
            (kptVFormula W_U W_V n m (j.val - 1)).compl.inf
              (kptUFormula W_U W_V n m j.val).compl := by
          simpa [Ds] using getElem_kptInductionDisjuncts_mid W_U W_V n m j.val hjpos hjm
            (hjlen := j.isLt)
        rw [hjEq, vars_inf, vars_compl, vars_compl, Finset.mem_union] at hv
        have hbd1 : kptDisjBound n m aU aV j.val =
            m * n + (j.val - 1) * (aU + aV) + aU := by
          simp [kptDisjBound, show j.val ≠ 0 by omega, hjle]
        have hbd2 : kptDisjBound n m aU aV (j.val + 1) =
            m * n + j.val * (aU + aV) + aU := by
          simp [kptDisjBound, show j.val + 1 ≤ m by omega]
        rw [hbd1, hbd2]
        rcases hv with hvV | hvU
        · have hsub := vars_kptVFormula_ge_subset W_U W_V n m (j.val - 1) (by omega) hvV hge
          have hsub1 : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hjpos
          rw [hsub1] at hsub
          exact ⟨hsub.1, lt_of_lt_of_le hsub.2 (Nat.le_add_right _ _)⟩
        · have hsub := vars_kptUFormula_ge_subset W_U W_V n m j.val hjm hvU hge
          have hmul : (j.val - 1) * (aU + aV) + (aU + aV) = j.val * (aU + aV) := by
            conv_rhs => rw [← Nat.sub_add_cancel hjpos, Nat.add_one_mul]
          exact ⟨by dsimp only [aU, aV] at hmul ⊢; omega, hsub.2⟩
      · have hjEq : Ds[j] = (kptVFormula W_U W_V n m (m - 1)).compl := by
          simpa [Ds, hjm] using getElem_kptInductionDisjuncts_last W_U W_V n m hm
            (hmlen := by rw [hlen]; omega)
        rw [hjEq, vars_compl] at hv
        have hsub := vars_kptVFormula_ge_subset W_U W_V n m (m - 1) (by omega) hv hge
        have hsub1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [hsub1] at hsub
        have hbd1 : kptDisjBound n m aU aV j.val =
            m * n + (m - 1) * (aU + aV) + aU := by
          simp [kptDisjBound, hjm, show m ≠ 0 by omega]
        have hbd2 : kptDisjBound n m aU aV (j.val + 1) = m * n + m * (aU + aV) := by
          simp [kptDisjBound, hjm]
        rw [hbd1, hbd2]
        exact hsub
  · wlog hlt : j₁.val < j₂.val generalizing j₁ j₂ with H
    · have hlt' : j₂.val < j₁.val :=
        lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hj (Fin.ext h).symm)
      exact (H j₂ j₁ hj.symm hlt').symm
    have hmono := kptDisjBound_mono (n := n) (m := m) (aU := aU) (aV := aV) hm
      (show j₁.val + 1 ≤ j₂.val from Nat.succ_le_of_lt hlt)
    exact Set.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [S, Set.mem_Ico] at hv1 hv2
      omega

end Papers.arxiv_2004_02448
