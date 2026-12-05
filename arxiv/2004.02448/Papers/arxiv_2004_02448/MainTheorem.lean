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

public import Papers.arxiv_2004_02448.AdviceReduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Limitation Theorem and Remarks on One-Way Permutations and Modus Ponens

Finalizes Jan Krajíček's *"A limitation on the KPT interpolation"* (`arXiv:2004.02448`,
LMCS 16(3:9)2020, `limitation-lmcs.tex`, lines 130–170 and 230–326):
- Asymptotic polynomial dominance `exists_eval_le_pow_of_le`;
- Core contradiction `no_kptInterpolation_of_inductionProofs` combining `exists_kpt_sepCircuit`,
  the balance lemma, and `IsHardSliceDist`;
- Theorem 2 (`no_kptInterpolation_of_containsLK32`, `no_kptInterpolation_of_hardDisjointNPPair`,
  `no_kptInterpolationCR_of_containsLK32`, and `no_kptInterpolation_lk32CutVerify`);
- Remark (3) (`no_kptInterpolation_of_modusPonens`): extension to systems representing NP formulas
  and simulating cut-free `LK` plus polynomial-size modus ponens;
- Remark (1) (`owfImageBitSet`, `disjoint_owfImageBitSet`, `inNP_owfImageBitSet`, `uniformFinPMF`,
  `owfSliceMap`, `map_owfSliceMap_uniformFinPMF`, `circuitSepProb_map_owf_eq`,
  `isHardSliceDist_of_injOWF_hardCore`, `isHardDisjointNPPair_of_oneWayPerm_hardCore`):
  construction of disjoint hard NP pairs from injective one-way functions and one-way permutations
  with hard-core bits.
- Remark (2) (`limitation-lmcs.tex`, lines 162–164): the hypotheses apply to standard systems such
  as `EF`, `F`, `TC⁰-F`, and (under stronger hardness hypotheses) `AC⁰-F` above small depth.
-/

public section

namespace Papers.arxiv_2004_02448

open BooleanCircuit BooleanCircuit.Formula Computability ProofComplexity ProbabilityTheory
open scoped BigOperators

/-! ## Asymptotic Polynomial Dominance and Core Contradiction -/

/-- Every univariate polynomial `p : Polynomial ℕ` is bounded by `n ^ d` for all `n ≥ N` for some
constants `1 ≤ d` and `2 ≤ N`. -/
lemma exists_eval_le_pow_of_le (p : Polynomial ℕ) :
    ∃ d N : ℕ, 1 ≤ d ∧ 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → p.eval n ≤ n ^ d := by
  let S : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  refine ⟨p.natDegree + 1, max 2 S, Nat.le_add_left 1 _, le_max_left 2 S, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) (le_trans (le_max_left 2 S) hn)
  have hnS : S ≤ n := le_trans (le_max_right 2 S) hn
  rw [Polynomial.eval_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i) ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ p.natDegree := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiDeg : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left (p.coeff i) (Nat.pow_le_pow_right hn1 hiDeg)
  calc (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i)
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ p.natDegree := hsum
    _ = S * n ^ p.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ n * n ^ p.natDegree := Nat.mul_le_mul_right _ hnS
    _ = n ^ (p.natDegree + 1) := (pow_succ' n p.natDegree).symm

/-- Core contradiction (`limitation-lmcs.tex`, lines 230–326): if `(U, Vset)` is an
`IsHardDisjointNPPair` witnessed by `(W_U, W_V)` and `V` admits polynomial-size proofs of
`kptInductionFormula W_U W_V n m` for every fixed `m ≥ 1`, then `V` does not admit KPT
interpolation. -/
theorem no_kptInterpolation_of_inductionProofs {V : List Bool × List Bool → Bool}
    {U Vset : Set (List Bool)} (hHard : IsHardDisjointNPPair U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hInd : ∀ m : ℕ, 1 ≤ m → ∃ qπ : Polynomial ℕ, ∀ n : ℕ,
      ∃ π : List Bool, π.length ≤ qπ.eval n ∧ Proves V (kptInductionFormula W_U W_V n m) π) :
    ¬ HasKPTInterpolation V := by
  intro hKPT
  obtain ⟨k, hk, f, hf, hWin⟩ := hasKPTInterpolation_iff.mp hKPT
  let m : ℕ := 3 * 2 ^ (k - 1)
  have hm3 : 3 ≤ m := by
    have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    dsimp only [m]
    omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_, _, hUV, hSlice⟩ := isHardDisjointNPPair_iff.mp hHard
  obtain ⟨qπ, hqπ⟩ := hInd m hm1
  obtain ⟨pC, hpC⟩ := exists_kpt_sepCircuit hk f hf hWin hUV W_U W_V qπ hqπ
  obtain ⟨c₁, N₁, hc₁, hN₁, hpC_pow⟩ := exists_eval_le_pow_of_le pC
  let c : ℕ := max c₁ 1
  have hc : 1 ≤ c := le_max_right c₁ 1
  obtain ⟨N₂, hN₂⟩ := hSlice c hc
  let A : ℕ := (m + 1) ^ (k - 1)
  have hApos : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  let K : ℕ := 3 + 8 * m * k
  let n : ℕ := max (max N₁ N₂) (2 * K * A)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_max_left _ _)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_max_left _ _)
  have hn2KA : 2 * K * A ≤ n := le_max_right _ _
  have hn2 : 2 ≤ n := le_trans hN₁ hnN₁
  have hn1 : 1 ≤ n := by omega
  obtain ⟨D, hD⟩ := hN₂ n hnN₂
  have hpC_le : pC.eval n ≤ n ^ c :=
    (hpC_pow n hnN₁).trans (Nat.pow_le_pow_right hn1 (le_max_left c₁ 1))
  obtain ⟨C_U, hCsz, hDV0, hDU_lb⟩ := hpC c n D hn2 hc hD hpC_le
  obtain ⟨hUpos, hVpos⟩ := pmfProb_langSlice_pos_of_two_le hn2 hc hUV hD
  have hbal := abs_pmfProb_langSlice_sub_half_lt hn1 hc hUV hD
  rw [abs_lt, abs_lt] at hbal
  let ε : ℝ := (n : ℝ)⁻¹ ^ c
  have hε_nonneg : 0 ≤ ε := by positivity
  have hinv_half : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hn2)
  have hε_half : ε ≤ 1 / 2 :=
    (pow_le_pow_left₀ (by positivity) hinv_half c).trans
      (by simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hc)
  have hpU_prob : pmfProb D (langSlice U n ∩ {x | C_U.eval x = true}) =
      pmfProb D (langSlice U n) * pmfProb (condPMF D (langSlice U n)) {x | C_U.eval x = true} := by
    rw [pmfProb_condPMF D (langSlice U n) {x | C_U.eval x = true} hUpos,
      Set.inter_comm (langSlice U n), mul_div_cancel₀ _ hUpos.ne']
  have hCfalse_eq : {x : Fin n → Bool | C_U.eval x = false} = {x | C_U.eval x = true}ᶜ := by
    ext x
    cases C_U.eval x <;> simp
  have hpV_prob : pmfProb D (langSlice Vset n ∩ {x | C_U.eval x = false}) =
      pmfProb D (langSlice Vset n) := by
    rw [hCfalse_eq]
    have hcm := pmfProb_compl (condPMF D (langSlice Vset n)) {x | C_U.eval x = true}
    rw [hDV0, sub_zero] at hcm
    have hc2 := pmfProb_condPMF D (langSlice Vset n) {x | C_U.eval x = true}ᶜ hVpos
    rw [hcm, Set.inter_comm] at hc2
    exact (div_eq_one_iff_eq hVpos.ne').mp hc2.symm
  let pU : ℝ := pmfProb (condPMF D (langSlice U n)) {x | C_U.eval x = true}
  have hpU_nonneg : 0 ≤ pU := pmfProb_nonneg _ _
  let α : ℝ := (A : ℝ)⁻¹
  have hα_le_one : α ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hApos)
  have hA_cast : (A : ℝ) = (3 * 2 ^ (k - 1) + 1 : ℝ) ^ (k - 1) := by
    dsimp only [A, m]
    push_cast
    rfl
  have hDU_lb' : α - 16 * (m : ℝ) * (k : ℝ) * ε ≤ pU := by
    dsimp only [α, ε, pU, m]
    rw [hA_cast]
    exact hDU_lb
  have hmul1 : (1 / 2 - ε) * (α - 16 * (m : ℝ) * (k : ℝ) * ε) ≤ (1 / 2 - ε) * pU :=
    mul_le_mul_of_nonneg_left hDU_lb' (by linarith)
  have hmul2 : (1 / 2 - ε) * pU ≤ pmfProb D (langSlice U n) * pU :=
    mul_le_mul_of_nonneg_right (by linarith [hbal.1]) hpU_nonneg
  have hsep_lb : (1 / 2 - ε) * (α - 16 * (m : ℝ) * (k : ℝ) * ε) + (1 / 2 - ε) ≤
      circuitSepProb U Vset n D C_U := by
    rw [circuitSepProb_eq_add, hpU_prob, hpV_prob]
    change pmfProb D (langSlice U n) * pU + pmfProb D (langSlice Vset n) ≥ _
    linarith [hmul1, hmul2, hbal.2]
  have halg : 1 / 2 + α / 2 - (2 + 8 * (m : ℝ) * (k : ℝ)) * ε ≤
      (1 / 2 - ε) * (α - 16 * (m : ℝ) * (k : ℝ) * ε) + (1 / 2 - ε) := by
    have hαε : α * ε ≤ ε := mul_le_of_le_one_left hε_nonneg hα_le_one
    have hsq : 0 ≤ 16 * (m : ℝ) * (k : ℝ) * ε ^ 2 := by positivity
    have hid : (1 / 2 - ε) * (α - 16 * (m : ℝ) * (k : ℝ) * ε) + (1 / 2 - ε) =
        1 / 2 + α / 2 - (2 + 8 * (m : ℝ) * (k : ℝ)) * ε + (ε - α * ε) +
          16 * (m : ℝ) * (k : ℝ) * ε ^ 2 := by
      ring
    linarith
  have hnPow : (2 : ℝ) * (K : ℝ) * (A : ℝ) ≤ (n : ℝ) ^ c := by
    exact_mod_cast hn2KA.trans (Nat.le_self_pow (by omega) n)
  have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := by positivity
  have h2A_pos : (0 : ℝ) < 2 * (A : ℝ) := by
    have : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
    positivity
  have hε_bound : (K : ℝ) * ε ≤ α / 2 := by
    dsimp only [ε, α]
    rw [inv_pow, inv_eq_one_div (A : ℝ), ← div_eq_mul_inv, div_div, mul_comm (A : ℝ) 2,
      div_le_div_iff₀ hnc_pos h2A_pos]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hnPow
  have hK_cast : (K : ℝ) = (3 : ℝ) + 8 * (m : ℝ) * (k : ℝ) := by
    dsimp only [K]
    push_cast
    ring
  rw [hK_cast] at hε_bound
  have hcontra := (isHardSliceDist_iff.mp hD).2 C_U (hCsz.trans hpC_le)
  dsimp only [ε] at halg hsep_lb hε_bound
  linarith

/-! ## Theorem 2 and Remark (3) Instantiations -/

/-- Theorem 2 (`limitation-lmcs.tex`, lines 130–150): any propositional proof verifier map `V`
containing `LK_{3/2}` for which `(U, Vset)` is an `IsHardDisjointNPPair` witnessed by `(W_U, W_V)`
with short `V`-proofs of disjointness (`HasShortDisjointnessProofs V W_U W_V`) does not admit KPT
interpolation. -/
theorem no_kptInterpolation_of_containsLK32 {V : List Bool × List Bool → Bool}
    (hLK : IsPropProofVerifier.ContainsLK32 V)
    {U Vset : Set (List Bool)} (hHard : IsHardDisjointNPPair U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hShort : HasShortDisjointnessProofs V W_U W_V) :
    ¬ HasKPTInterpolation V :=
  no_kptInterpolation_of_inductionProofs hHard W_U W_V
    fun m hm ↦ claim_first_kptInductionFormula_fixed_m W_U W_V hLK hShort m hm

/-- Existential-witness formulation of Theorem 2 (`limitation-lmcs.tex`, lines 130–150). -/
theorem no_kptInterpolation_of_hardDisjointNPPair {V : List Bool × List Bool → Bool}
    (hLK : IsPropProofVerifier.ContainsLK32 V)
    {U Vset : Set (List Bool)} (hHard : IsHardDisjointNPPair U Vset)
    (hShort : ∃ (W_U : NPWitness U) (W_V : NPWitness Vset), HasShortDisjointnessProofs V W_U W_V) :
    ¬ HasKPTInterpolation V := by
  obtain ⟨W_U, W_V, hS⟩ := hShort
  exact no_kptInterpolation_of_containsLK32 hLK hHard W_U W_V hS

/-- Cook–Reckhow formulation of Theorem 2 (`limitation-lmcs.tex`, lines 130–150). -/
theorem no_kptInterpolationCR_of_containsLK32 {P : List Bool → List Bool}
    (hLK : IsPropProofVerifier.ContainsLK32 (verifierOfCookReckhow P))
    {U Vset : Set (List Bool)} (hHard : IsHardDisjointNPPair U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hShort : HasShortDisjointnessProofs (verifierOfCookReckhow P) W_U W_V) :
    ¬ HasKPTInterpolationCR P := by
  rw [hasKPTInterpolationCR_iff]
  exact no_kptInterpolation_of_containsLK32 hLK hHard W_U W_V hShort

/-- Concrete instantiation of Theorem 2 for `ProofComplexity.lk32CutVerify`. -/
theorem no_kptInterpolation_lk32CutVerify {U Vset : Set (List Bool)}
    (hHard : IsHardDisjointNPPair U Vset) (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hShort : HasShortDisjointnessProofs lk32CutVerify W_U W_V) :
    ¬ HasKPTInterpolation lk32CutVerify :=
  no_kptInterpolation_of_containsLK32 containsLK32_lk32CutVerify hHard W_U W_V hShort

/-- Remark (3) (`limitation-lmcs.tex`, lines 166–170): the `ContainsLK32 V` hypothesis may be
weakened to cut-free `LK` simulation (`ContainsCutFreeLK V`) together with polynomial-size
modus ponens (`HasPolyModusPonens V`). -/
theorem no_kptInterpolation_of_modusPonens {V : List Bool × List Bool → Bool}
    (hCF : ContainsCutFreeLK V) (hMP : HasPolyModusPonens V)
    {U Vset : Set (List Bool)} (hHard : IsHardDisjointNPPair U Vset)
    (W_U : NPWitness U) (W_V : NPWitness Vset)
    (hShort : HasShortDisjointnessProofs V W_U W_V) :
    ¬ HasKPTInterpolation V :=
  no_kptInterpolation_of_inductionProofs hHard W_U W_V
    fun m hm ↦ claim_first_kptInductionFormula_of_modusPonens W_U W_V hCF hMP hShort m hm

/-! ## Remark (1): Injective One-Way Functions, One-Way Permutations, and Hard Bits -/

/-- Set of outputs `g s` of an injective one-way function `g` whose hard-core bit `b s` equals
`target` (`limitation-lmcs.tex`, Remark (1), lines 155–160). -/
def owfImageBitSet (g : List Bool → List Bool) (b : List Bool → Bool) (target : Bool) :
    Set (List Bool) :=
  {x | ∃ s : List Bool, g s = x ∧ b s = target}

/-- Definitional unfolding of `owfImageBitSet`. -/
lemma owfImageBitSet_def (g : List Bool → List Bool) (b : List Bool → Bool) (target : Bool) :
    owfImageBitSet g b target = {x | ∃ s : List Bool, g s = x ∧ b s = target} := by rfl

/-- Membership characterization for `owfImageBitSet`. -/
@[simp, grind =] lemma mem_owfImageBitSet_iff {g : List Bool → List Bool} {b : List Bool → Bool}
    {target : Bool} {x : List Bool} :
    x ∈ owfImageBitSet g b target ↔ ∃ s : List Bool, g s = x ∧ b s = target := by rfl

/-- Whenever `g` is injective, the hard-bit `true` and `false` image sets are disjoint. -/
theorem disjoint_owfImageBitSet {g : List Bool → List Bool} (hg : Function.Injective g)
    (b : List Bool → Bool) :
    Disjoint (owfImageBitSet g b true) (owfImageBitSet g b false) :=
  Set.disjoint_left.mpr fun _ ⟨s₁, hs₁, hb₁⟩ ⟨s₂, hs₂, hb₂⟩ ↦ by
    obtain rfl := hg (hs₁.trans hs₂.symm)
    exact Bool.false_ne_true (hb₂.symm.trans hb₁)

/-- For any polynomial-time injective map `g` whose seed length is polynomially bounded by output
length and any polynomial-time hard bit `b`, each set `owfImageBitSet g b target` lies in `NP`. -/
theorem inNP_owfImageBitSet {g : List Bool → List Bool} {b : List Bool → Bool}
    (hgPoly : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g)
    (hbPoly : ComputableInPolyTime (id : List Bool → List Bool) encodeBool b)
    (qSeed : Polynomial ℕ) (hSeed : ∀ s : List Bool, s.length ≤ qSeed.eval (g s).length)
    (target : Bool) :
    InNP (id : List Bool → List Bool) (owfImageBitSet g b target) := by
  let idB : List Bool → List Bool := id
  let enc := encodeProdList idB idB
  let V : List Bool × List Bool → Bool := fun p ↦ listBeq (g p.2) p.1 && (b p.2 == target)
  have hfst : ComputableInPolyTime enc idB Prod.fst := computableInPolyTime_fst idB idB
  have hsnd : ComputableInPolyTime enc idB Prod.snd := computableInPolyTime_snd idB idB
  have hbeq : ComputableInPolyTime enc encodeBool (fun p ↦ listBeq (g p.2) p.1) :=
    ((hsnd.comp hgPoly).prodMk hfst).comp computableInPolyTime_listBeq
  have hbit : ComputableInPolyTime enc encodeBool (fun p ↦ b p.2 == target) :=
    (hsnd.comp hbPoly).beq_bool (computableInPolyTime_const enc encodeBool target)
  refine inNP_iff.mpr ⟨qSeed, V, hbeq.and hbit, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨s, rfl, hb⟩
    exact ⟨s, hSeed s, by simp [V, hb]⟩
  · rintro ⟨s, _, hs⟩
    simp only [V, Bool.and_eq_true, listBeq_iff, beq_iff_eq] at hs
    exact ⟨s, hs⟩

/-- Uniform probability weights on `Fin m → Bool`. -/
lemma isProbDist_uniformFin (m : ℕ) :
    IsProbDist (fun _ : Fin m → Bool ↦ ((2 ^ m : ℕ) : ℝ)⁻¹) :=
  isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)⟩

/-- Uniform probability mass function on `Fin m → Bool`. -/
noncomputable def uniformFinPMF (m : ℕ) : PMF (Fin m → Bool) :=
  (isProbDist_uniformFin m).toPMF

/-- Definitional unfolding of `uniformFinPMF`. -/
lemma uniformFinPMF_def (m : ℕ) : uniformFinPMF m = (isProbDist_uniformFin m).toPMF := by rfl

/-- Real mass of `uniformFinPMF m` at every `s : Fin m → Bool`. -/
@[simp, grind =] lemma uniformFinPMF_apply_toReal (m : ℕ) (s : Fin m → Bool) :
    (uniformFinPMF m s).toReal = ((2 ^ m : ℕ) : ℝ)⁻¹ :=
  IsProbDist.toReal_toPMF_apply _ s

/-- Finite-slice restriction of an output-length-determined map `g` from `Fin m → Bool` to
`Fin n → Bool`. -/
def owfSliceMap {m n : ℕ} (g : List Bool → List Bool)
    (hgLen : ∀ s : Fin m → Bool, (g (List.ofFn s)).length = n) (s : Fin m → Bool) :
    Fin n → Bool :=
  fun i ↦ (g (List.ofFn s))[i.val]'(by rw [hgLen s]; exact i.isLt)

/-- Definitional unfolding of `owfSliceMap`. -/
lemma owfSliceMap_def {m n : ℕ} (g : List Bool → List Bool)
    (hgLen : ∀ s : Fin m → Bool, (g (List.ofFn s)).length = n) (s : Fin m → Bool) :
    owfSliceMap g hgLen s = fun i ↦ (g (List.ofFn s))[i.val]'(by rw [hgLen s]; exact i.isLt) := by
  rfl

/-- `List.ofFn` applied to `owfSliceMap g hgLen s` recovers `g (List.ofFn s)`. -/
@[simp, grind =] lemma listOfFn_owfSliceMap {m n : ℕ} (g : List Bool → List Bool)
    (hgLen : ∀ s : Fin m → Bool, (g (List.ofFn s)).length = n) (s : Fin m → Bool) :
    List.ofFn (owfSliceMap g hgLen s) = g (List.ofFn s) := by
  refine List.ext_getElem (by rw [List.length_ofFn, hgLen s]) fun i hi _ ↦ ?_
  have hin : i < n := by simpa using hi
  rw [List.getElem_ofFn]
  rfl

/-- `owfSliceMap g hgLen` is injective whenever `g` is injective. -/
lemma owfSliceMap_injective {m n : ℕ} {g : List Bool → List Bool} (hg : Function.Injective g)
    (hgLen : ∀ s : Fin m → Bool, (g (List.ofFn s)).length = n) :
    Function.Injective (owfSliceMap g hgLen) := fun s₁ s₂ h ↦ by
  have hL := congrArg List.ofFn h
  rw [listOfFn_owfSliceMap, listOfFn_owfSliceMap] at hL
  exact List.ofFn_injective (hg hL)

/-- Pushing forward the uniform distribution on `Fin n → Bool` along a length-preserving
injective function `g` recovers the uniform distribution (`limitation-lmcs.tex`, line 160). -/
theorem map_owfSliceMap_uniformFinPMF {n : ℕ} {g : List Bool → List Bool}
    (hg : Function.Injective g)
    (hgLen : ∀ s : Fin n → Bool, (g (List.ofFn s)).length = n) :
    (uniformFinPMF n).map (owfSliceMap g hgLen) = uniformFinPMF n := by
  have hbij : Function.Bijective (owfSliceMap g hgLen) :=
    Finite.injective_iff_bijective.mp (owfSliceMap_injective hg hgLen)
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.ofBijective _ hbij
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm y)]
  · have hy : owfSliceMap g hgLen (e.symm y) = y := e.apply_symm_apply y
    have hconst : ∀ a b : Fin n → Bool, uniformFinPMF n a = uniformFinPMF n b := fun a b ↦ by
      simp [uniformFinPMF_def, IsProbDist.toPMF_apply]
    simp only [hy, ↓reduceIte]
    exact hconst (e.symm y) y
  · intro s _ hs
    have hne : y ≠ owfSliceMap g hgLen s := fun h ↦
      hs (e.injective (by simpa [e] using h.symm))
    simp only [hne, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ (e.symm y)) h

/-- Separating `owfImageBitSet g b true` from `owfImageBitSet g b false` under the pushforward
distribution `(uniformFinPMF m).map (owfSliceMap g hgLen)` coincides exactly with predicting
the hard-core bit `b (List.ofFn s)` from `owfSliceMap g hgLen s`. -/
theorem circuitSepProb_map_owf_eq {m n : ℕ} {g : List Bool → List Bool}
    (hg : Function.Injective g) (hgLen : ∀ s : Fin m → Bool, (g (List.ofFn s)).length = n)
    (b : List Bool → Bool) (C : Circuit (Fin n)) :
    circuitSepProb (owfImageBitSet g b true) (owfImageBitSet g b false) n
        ((uniformFinPMF m).map (owfSliceMap g hgLen)) C =
      pmfProb (uniformFinPMF m)
        {s : Fin m → Bool | C.eval (owfSliceMap g hgLen s) = b (List.ofFn s)} := by
  rw [circuitSepProb_def, pmfProb_map]
  refine pmfProb_congr_support _ fun s _ ↦ ?_
  simp only [Set.mem_preimage, mem_circuitSepEvent_iff, listOfFn_owfSliceMap,
    mem_owfImageBitSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨⟨s', hs', hb⟩, hC⟩ | ⟨⟨s', hs', hb⟩, hC⟩)
    · obtain rfl := hg hs'
      exact hC.trans hb.symm
    · obtain rfl := hg hs'
      exact hC.trans hb.symm
  · intro h
    cases hb : b (List.ofFn s)
    · exact .inr ⟨⟨List.ofFn s, rfl, hb⟩, h.trans hb⟩
    · exact .inl ⟨⟨List.ofFn s, rfl, hb⟩, h.trans hb⟩

/-- An injective function `g` with output length `n` on `m`-bit seeds and a hard-core bit `b` at
slice `(n, c)` induces `IsHardSliceDist` under the pushforward of `uniformFinPMF m`. -/
theorem isHardSliceDist_of_injOWF_hardCore {m n c : ℕ} {g : List Bool → List Bool}
    (hg : Function.Injective g) (hgLen : ∀ s : Fin m → Bool, (g (List.ofFn s)).length = n)
    (b : List Bool → Bool)
    (hHardBit : ∀ C : Circuit (Fin n), C.size ≤ n ^ c →
      pmfProb (uniformFinPMF m)
        {s : Fin m → Bool | C.eval (owfSliceMap g hgLen s) = b (List.ofFn s)} <
        1 / 2 + (n : ℝ)⁻¹ ^ c) :
    IsHardSliceDist (owfImageBitSet g b true) (owfImageBitSet g b false) n c
      ((uniformFinPMF m).map (owfSliceMap g hgLen)) := by
  rw [isHardSliceDist_iff]
  refine ⟨fun x hx ↦ ?_, fun C hC ↦ ?_⟩
  · rw [PMF.mem_support_map_iff] at hx
    obtain ⟨s, _, rfl⟩ := hx
    rw [listOfFn_owfSliceMap, mem_owfImageBitSet_iff, mem_owfImageBitSet_iff]
    cases hb : b (List.ofFn s)
    · exact .inr ⟨List.ofFn s, rfl, hb⟩
    · exact .inl ⟨List.ofFn s, rfl, hb⟩
  · rw [circuitSepProb_map_owf_eq hg hgLen b C]
    exact hHardBit C hC

/-- Remark (1) (`limitation-lmcs.tex`, lines 155–160): a length-preserving one-way permutation `g`
with a polynomial-time hard-core bit `b` yields an `IsHardDisjointNPPair` witnessed on every
length `n` by the uniform distribution `uniformFinPMF n`. -/
theorem isHardDisjointNPPair_of_oneWayPerm_hardCore {g : List Bool → List Bool}
    {b : List Bool → Bool}
    (hgPoly : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g)
    (hgInj : Function.Injective g) (hgLen : ∀ s : List Bool, (g s).length = s.length)
    (hbPoly : ComputableInPolyTime (id : List Bool → List Bool) encodeBool b)
    (hHardBit : ∀ c : ℕ, 1 ≤ c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ C : Circuit (Fin n), C.size ≤ n ^ c →
        pmfProb (uniformFinPMF n)
          {s : Fin n → Bool |
            C.eval (owfSliceMap g (fun s ↦ by simp [hgLen]) s) = b (List.ofFn s)} <
          1 / 2 + (n : ℝ)⁻¹ ^ c) :
    IsHardDisjointNPPair (owfImageBitSet g b true) (owfImageBitSet g b false) := by
  have hSeed : ∀ s : List Bool, s.length ≤ Polynomial.X.eval (g s).length := fun s ↦ by
    simp [hgLen s]
  rw [isHardDisjointNPPair_iff]
  refine ⟨inNP_owfImageBitSet hgPoly hbPoly Polynomial.X hSeed true,
    inNP_owfImageBitSet hgPoly hbPoly Polynomial.X hSeed false,
    disjoint_owfImageBitSet hgInj b, fun c hc ↦ ?_⟩
  obtain ⟨N, hN⟩ := hHardBit c hc
  refine ⟨N, fun n hn ↦ ⟨uniformFinPMF n, ?_⟩⟩
  have hgLenN : ∀ s : Fin n → Bool, (g (List.ofFn s)).length = n := fun s ↦ by simp [hgLen]
  rw [← map_owfSliceMap_uniformFinPMF hgInj hgLenN]
  exact isHardSliceDist_of_injOWF_hardCore hgInj hgLenN b (hN n hn)

end Papers.arxiv_2004_02448
