module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Rodríguez-Gálvez, Ragnar Thobaben,
   Mikael Skoglund, "A Variational Approach to Privacy and Fairness", arXiv:2006.06332,
   https://arxiv.org/abs/2006.06332. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06332.Formulations
public import PaperLib.InformationTheory.KullbackLeibler.VariationalBoundsExt
public import PaperLib.InformationTheory.KullbackLeibler.KernelConvexity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

Formalizes the three minor mathematical discrepancies documented in `README.md`
(`## Formalization Notes`) for Rodríguez-Gálvez, Thobaben, and Skoglund (`arXiv:2006.06332`),
providing compiling genuine-carrier counterexamples under all standing assumptions together with
proved sharp repairs:

1. **Formalization Note 1 (Section II-A.2, `main.tex:87`, and Appendix B-B proof of Proposition 2,
   `main.tex:424`)**: pairwise Markov chains $S \leftrightarrow X \to Y$ and
   $T \leftrightarrow X \to Y$ do not imply the joint Markov chain $(S, T) \leftrightarrow X \to Y$,
   Figure 1(b), or Proposition 2; the sharp necessary and sufficient condition (under finite mutual
   information) is $I((S, T); Y \mid X) = 0$.
2. **Formalization Note 2 (Appendix F, Remark 5, `main.tex:784`)**: under the standing Markov
   chain $S \leftrightarrow X \to Y$, the printed $X$-synergy condition
   $I(S; Y) + I(S; X) \ge I(S; (X, Y))$ reduces to $0 \le I(S; Y)$ and holds identically for
   every channel kernel, even when $I(S; Y; T) = -\log 2 < 0$ and $I(S; Y) < I(S; Y \mid T)$;
   the true characterization of $I(S; Y; T) \ge 0$ is $I(S; Y) + I(S; T) \ge I(S; (T, Y))$.
3. **Formalization Note 3 (Appendix G, proof of Lemma 1, `main.tex:820`)**: the printed formulas
   $p_{Y|X,S} = (p_{X|S} / p_X) p_{Y|X}$ and $p_{Y|X,S,T} = (p_{X|S,T} / p_X) p_{Y|X}$ fail to
   normalize to $1$ whenever $p_{X|S} \ne p_X$ (respectively $p_{X|S,T} \ne p_X$); under
   `sourceChannelLaw` (which satisfies $S \leftrightarrow X \to Y$ and
   $(S, T) \leftrightarrow X \to Y$), the true conditional distributions have weight $1$, i.e.,
   $P_{Y|S,X} = P_{Y|X}$ and $P_{Y|S,T,X} = P_{Y|X}$, preserving convexity directly via
   `condMutualInfoRV_sourceChannelLaw_kernelMix_le`.

## Main declarations

* Note 1: `Papers.arxiv_2006_06332.exists_pairwise_markov_cfbLagrangian_ne`,
  `Papers.arxiv_2006_06332.cfbLagrangian_sub_cfbAltLagrangian_eq`,
  `Papers.arxiv_2006_06332.cfbLagrangian_eq_cfbAltLagrangian_iff`,
  `Papers.arxiv_2006_06332.cfb_joint_markov_and_lagrangian_of_sourceChannelLaw`.
* Note 2: `Papers.arxiv_2006_06332.exists_markov_x_synergy_holds_interaction_neg`,
  `Papers.arxiv_2006_06332.x_synergy_vacuous_of_markov`,
  `Papers.arxiv_2006_06332.sourceChannelLaw_x_synergy_always_holds`,
  `Papers.arxiv_2006_06332.interactionInfoRV_nonneg_iff_t_synergy`.
* Note 3: `Papers.arxiv_2006_06332.exists_bool_weighted_conditional_not_prob`,
  `Papers.arxiv_2006_06332.sum_weighted_kernel_eq_ratio`,
  `Papers.arxiv_2006_06332.condDistrib_cpfY_sourceChannelLaw`,
  `Papers.arxiv_2006_06332.condDistrib_cfbY_sourceChannelLaw`,
  `Papers.arxiv_2006_06332.condMutualInfoRV_convexity_via_true_conditional`.

## Source correspondence

* `main.tex` (`arXiv:2006.06332`, 2021-09-06 revision): Section II-A.2 (L87), Appendix B-B proof
  of Proposition 2 (L424), Appendix F Remark 5 (L784), and Appendix G proof of Lemma 1 (L820).
-/

public section

noncomputable section

open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2006_06332

/-! ### Shared coordinate and binary XOR helpers -/

section Helpers

private lemma mutualInfoRV_prod_swap_left_err {α β γ Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    mutualInfoRV (fun ω ↦ (A ω, B ω)) C P = mutualInfoRV (fun ω ↦ (B ω, A ω)) C P :=
  le_antisymm
    (mutualInfoRV_comp_le (X := fun ω ↦ (B ω, A ω)) (Y := C) (P := P)
      (hB.prodMk hA) hC measurable_swap measurable_id)
    (mutualInfoRV_comp_le (X := fun ω ↦ (A ω, B ω)) (Y := C) (P := P)
      (hA.prodMk hB) hC measurable_swap measurable_id)

private lemma mutualInfoRV_prod_swap_right_err {α β γ Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    mutualInfoRV A (fun ω ↦ (B ω, C ω)) P = mutualInfoRV A (fun ω ↦ (C ω, B ω)) P :=
  le_antisymm
    (mutualInfoRV_comp_le (X := A) (Y := fun ω ↦ (C ω, B ω)) (P := P)
      hA (hC.prodMk hB) measurable_id measurable_swap)
    (mutualInfoRV_comp_le (X := A) (Y := fun ω ↦ (B ω, C ω)) (P := P)
      hA (hB.prodMk hC) measurable_id measurable_swap)

private lemma uniformBoolProd_map_fst_xor :
    (uniformBoolMeasure.prod uniformBoolMeasure).map
        (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun ⟨a, y⟩ ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) ⁻¹' {(a, y)} = {(a, xor a y)} := by
    ext ⟨x₁, x₂⟩; cases x₁ <;> cases x₂ <;> cases a <;> cases y <;> simp
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, y)), hpre,
    ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]

private lemma uniformBoolProd_map_snd_xor :
    (uniformBoolMeasure.prod uniformBoolMeasure).map
        (fun p : Bool × Bool ↦ (p.2, xor p.1 p.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun ⟨b, y⟩ ↦ ?_
  have hpre : (fun p : Bool × Bool ↦ (p.2, xor p.1 p.2)) ⁻¹' {(b, y)} = {(xor b y, b)} := by
    ext ⟨x₁, x₂⟩; cases x₁ <;> cases x₂ <;> cases b <;> cases y <;> simp
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (b, y)), hpre,
    ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]

private lemma uniformBoolProd_map_xor :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ xor p.1 p.2) =
      uniformBoolMeasure := by
  have hcomp : (fun p : Bool × Bool ↦ xor p.1 p.2) =
      Prod.snd ∘ (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd Measurable.of_discrete,
    uniformBoolProd_map_fst_xor, Measure.map_snd_prod, measure_univ, one_smul]

private lemma mutualInfoRV_bool_prod_xor :
    mutualInfoRV (fun p : Bool × Bool ↦ p) (fun p : Bool × Bool ↦ xor p.1 p.2)
        (uniformBoolMeasure.prod uniformBoolMeasure) =
      ENNReal.ofReal (Real.log 2) := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  have hY : Measurable Y := Measurable.of_discrete
  change mutualInfoRV (fun p : Bool × Bool ↦ p) Y P = ENNReal.ofReal (Real.log 2)
  have hρ_sing : ∀ q : (Bool × Bool) × Bool,
      (P.map fun p ↦ (p, Y p)) {q} = if q.2 = xor q.1.1 q.1.2 then (4 : ℝ≥0∞)⁻¹ else 0 := by
    rintro ⟨⟨a, b⟩, y⟩
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ((a, b), y))]
    by_cases h : y = xor a b
    · have hpre : (fun p : Bool × Bool ↦ (p, Y p)) ⁻¹' {((a, b), y)} = {(a, b)} := by
        ext ⟨x₁, x₂⟩; cases x₁ <;> cases x₂ <;> cases a <;> cases b <;> cases y <;> simp_all [Y]
      rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h)), hpre,
        ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
        uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    · have hpre : (fun p : Bool × Bool ↦ (p, Y p)) ⁻¹' {((a, b), y)} = ∅ := by
        ext ⟨x₁, x₂⟩; cases x₁ <;> cases x₂ <;> cases a <;> cases b <;> cases y <;> simp_all [Y]
      rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')), hpre, measure_empty]
  have hρ_fst : (P.map fun p ↦ (p, Y p)).fst = P := by
    change (P.map fun p ↦ (id p, Y p)).fst = P
    rw [Measure.fst_map_prodMk measurable_id hY, Measure.map_id]
  have hρ_snd : (P.map fun p ↦ (p, Y p)).snd = uniformBoolMeasure := by
    change (P.map fun p ↦ (id p, Y p)).snd = uniformBoolMeasure
    rw [Measure.snd_map_prodMk measurable_id hY]
    exact uniformBoolProd_map_xor
  have hprod_sing : ∀ q : (Bool × Bool) × Bool,
      ((P.map fun p ↦ (p, Y p)).fst.prod (P.map fun p ↦ (p, Y p)).snd) {q} =
        (8 : ℝ≥0∞)⁻¹ := by
    rintro ⟨⟨a, b⟩, y⟩
    rw [hρ_fst, hρ_snd, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by simp) (by simp), ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hprod_ne : ∀ q : (Bool × Bool) × Bool,
      ((P.map fun p ↦ (p, Y p)).fst.prod (P.map fun p ↦ (p, Y p)).snd) {q} ≠ 0 := fun q ↦ by
    rw [hprod_sing q]; simp
  rw [mutualInfoRV_def, mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real, hρ_sing, hprod_sing,
    measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  simp [ENNReal.toReal_inv]
  congr 1; norm_num; ring

private lemma condMutualInfoRV_unit_eq_mutualInfoRV {α β Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace Ω] {A : Ω → α} {B : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    condMutualInfoRV A B (fun _ : Ω ↦ ()) P = mutualInfoRV A B P := by
  have hconst : Measurable (fun _ : Ω ↦ ()) := measurable_const
  have hchain := mutualInfoRV_prod_right_eq_add hA hB hconst.aemeasurable
  have h0 : mutualInfoRV A (fun _ : Ω ↦ ()) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hA hconst.aemeasurable).mpr
      (indepFun_const_right _ _)
  have heq : mutualInfoRV A (fun ω ↦ (B ω, ())) P = mutualInfoRV A B P := by
    refine le_antisymm ?_ ?_
    · exact mutualInfoRV_comp_le (X := A) (Y := B) (P := P)
        hA hB measurable_id
        (measurable_id.prodMk measurable_const : Measurable (fun b : β ↦ (b, ())))
    · exact mutualInfoRV_comp_le (X := A) (Y := fun ω ↦ (B ω, ())) (P := P)
        hA (hB.prodMk hconst.aemeasurable) measurable_id measurable_fst
  rw [heq, h0, zero_add] at hchain
  exact hchain.symm

end Helpers

/-! ### Formalization Note 1: Pairwise vs. joint Markov chains in CFB Lagrangians (L87, L424) -/

section Erratum1

/-- **Formalization Note 1 counterexample (Section II-A.2, `main.tex:87`, and Appendix B-B
proof of Proposition 2, `main.tex:424`)**:
taking independent uniform binary $S, T \sim \mathrm{Unif}(\mathrm{Bool})$, trivial input
$X = ()$, and $Y = S \oplus T$, BOTH pairwise Markov chains $I(S; Y \mid X) = 0$ and
$I(T; Y \mid X) = 0$ hold with $I(X; Y) < \infty$, YET:
* the joint Markov chain fails ($I((S, T); Y \mid X) = \log 2 \ne 0$);
* Figure 1(b) fails ($I(X; Y) = 0 \ne \log 2 = I(S; Y) + I(T; Y \mid S) + I(X; Y \mid S, T)$);
* Proposition 2 fails for EVERY $\lambda \in \mathbb{R}$:
  $\mathcal{L}_{\mathrm{CFB}}(\lambda) - \mathcal{J}_{\mathrm{CFB}}(\lambda + 1) = \log 2 \ne 0$.
-/
theorem exists_pairwise_markov_cfbLagrangian_ne :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (S T : Bool × Bool → Bool) (X : Bool × Bool → Unit) (Y : Bool × Bool → Bool),
      Measurable S ∧ Measurable T ∧ Measurable X ∧ Measurable Y ∧
      condMutualInfoRV S Y X P = 0 ∧
      condMutualInfoRV T Y X P = 0 ∧
      mutualInfoRV X Y P ≠ ∞ ∧
      condMutualInfoRV (fun p ↦ (S p, T p)) Y X P = ENNReal.ofReal (Real.log 2) ∧
      condMutualInfoRV (fun p ↦ (S p, T p)) Y X P ≠ 0 ∧
      mutualInfoRV X Y P = 0 ∧
      mutualInfoRV S Y P + condMutualInfoRV T Y S P +
        condMutualInfoRV X Y (fun p ↦ (S p, T p)) P = ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV X Y P ≠
        mutualInfoRV S Y P + condMutualInfoRV T Y S P +
          condMutualInfoRV X Y (fun p ↦ (S p, T p)) P ∧
      ∀ lam : ℝ,
        cfbLagrangian S T X Y P lam - cfbAltLagrangian S T X Y P (lam + 1) = Real.log 2 ∧
        cfbLagrangian S T X Y P lam ≠ cfbAltLagrangian S T X Y P (lam + 1) := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let S : Bool × Bool → Bool := Prod.fst
  let T : Bool × Bool → Bool := Prod.snd
  let X : Bool × Bool → Unit := fun _ ↦ ()
  let Y : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  have hS : Measurable S := measurable_fst
  have hT : Measurable T := measurable_snd
  have hX : Measurable X := measurable_const
  have hY : Measurable Y := Measurable.of_discrete
  have hSY : mutualInfoRV S Y P = 0 := by
    rw [mutualInfoRV_def]
    change mutualInfo (P.map fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) = 0
    rw [uniformBoolProd_map_fst_xor, mutualInfo_prod]
  have hTY : mutualInfoRV T Y P = 0 := by
    rw [mutualInfoRV_def]
    change mutualInfo (P.map fun p : Bool × Bool ↦ (p.2, xor p.1 p.2)) = 0
    rw [uniformBoolProd_map_snd_xor, mutualInfo_prod]
  have hSY_X : condMutualInfoRV S Y X P = 0 := by
    rw [condMutualInfoRV_unit_eq_mutualInfoRV hS.aemeasurable hY.aemeasurable, hSY]
  have hTY_X : condMutualInfoRV T Y X P = 0 := by
    rw [condMutualInfoRV_unit_eq_mutualInfoRV hT.aemeasurable hY.aemeasurable, hTY]
  have hXY : mutualInfoRV X Y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hX.aemeasurable hY.aemeasurable).mpr
      (indepFun_const_left () Y)
  have hXY_fin : mutualInfoRV X Y P ≠ ∞ := by rw [hXY]; exact ENNReal.zero_ne_top
  have hST_Y : mutualInfoRV (fun p ↦ (S p, T p)) Y P = ENNReal.ofReal (Real.log 2) :=
    mutualInfoRV_bool_prod_xor
  have hSTY_X : condMutualInfoRV (fun p ↦ (S p, T p)) Y X P = ENNReal.ofReal (Real.log 2) := by
    rw [condMutualInfoRV_unit_eq_mutualInfoRV (hS.prodMk hT).aemeasurable hY.aemeasurable,
      hST_Y]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hSTY_X_ne : condMutualInfoRV (fun p ↦ (S p, T p)) Y X P ≠ 0 := by
    rw [hSTY_X]; exact (ENNReal.ofReal_pos.mpr hlog_pos).ne'
  have hTYS : condMutualInfoRV T Y S P = ENNReal.ofReal (Real.log 2) := by
    have hchain := mutualInfoRV_prod_left_eq_add (P := P)
      hT.aemeasurable hY.aemeasurable hS.aemeasurable
    rw [mutualInfoRV_prod_swap_left_err hT.aemeasurable hS.aemeasurable hY.aemeasurable,
      hST_Y, hSY, zero_add] at hchain
    exact hchain.symm
  have hX_ST : condMutualInfoRV X Y (fun p ↦ (S p, T p)) P = 0 :=
    condMutualInfoRV_eq_zero_of_indepFun hX.aemeasurable hY.aemeasurable
      (hS.prodMk hT).aemeasurable
      (indepFun_const_left (μ := P) () (fun p : Bool × Bool ↦ (Y p, (S p, T p))))
  have hsum : mutualInfoRV S Y P + condMutualInfoRV T Y S P +
      condMutualInfoRV X Y (fun p ↦ (S p, T p)) P = ENNReal.ofReal (Real.log 2) := by
    rw [hSY, hTYS, hX_ST, zero_add, add_zero]
  have hfig_ne : mutualInfoRV X Y P ≠
      mutualInfoRV S Y P + condMutualInfoRV T Y S P +
        condMutualInfoRV X Y (fun p ↦ (S p, T p)) P := by
    rw [hXY, hsum]; exact (ENNReal.ofReal_pos.mpr hlog_pos).ne
  refine ⟨P, inferInstance, S, T, X, Y, hS, hT, hX, hY, hSY_X, hTY_X, hXY_fin, hSTY_X,
    hSTY_X_ne, hXY, hsum, hfig_ne, fun lam ↦ ?_⟩
  have hsub : cfbLagrangian S T X Y P lam - cfbAltLagrangian S T X Y P (lam + 1) =
      Real.log 2 := by
    rw [cfbLagrangian_def, cfbAltLagrangian_def, hSY, hX_ST, hTYS, hXY,
      ENNReal.toReal_zero, ENNReal.toReal_ofReal hlog_pos.le]
    ring
  refine ⟨hsub, fun heq ↦ ?_⟩
  rw [heq, sub_self] at hsub
  exact hlog_pos.ne hsub

section Erratum1Repair

variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- **Formalization Note 1 discrepancy identity**: for any probability measure `P` with finite
$I_P(X; Y)$ and $I_P((S, T); Y \mid X)$, the gap between $\mathcal{L}_{\mathrm{CFB}}(\lambda)$ and
$\mathcal{J}_{\mathrm{CFB}}(\lambda + 1)$ equals $I_P((S, T); Y \mid X)$ identically for every
$\lambda \in \mathbb{R}$. -/
theorem cfbLagrangian_sub_cfbAltLagrangian_eq
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hfin₁ : mutualInfoRV X Y P ≠ ∞)
    (hfin₂ : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P ≠ ∞) (lam : ℝ) :
    cfbLagrangian S T X Y P lam - cfbAltLagrangian S T X Y P (lam + 1) =
      (condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P).toReal := by
  have hST := hS.prodMk hT
  have h1 := mutualInfoRV_prod_left_eq_add hST hY hX
  have h2 := mutualInfoRV_prod_left_eq_add hX hY hST
  have h3 := mutualInfoRV_prod_left_eq_add hT hY hS
  have heq : mutualInfoRV X Y P + condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P =
      mutualInfoRV S Y P + condMutualInfoRV T Y S P +
        condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P := by
    rw [← h1, mutualInfoRV_prod_swap_left_err hST hX hY, h2,
      mutualInfoRV_prod_swap_left_err hS hT hY, h3]
  have htop_rhs : mutualInfoRV S Y P + condMutualInfoRV T Y S P +
      condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P ≠ ∞ :=
    heq ▸ ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩
  obtain ⟨h12, hXST_fin⟩ := ENNReal.add_ne_top.mp htop_rhs
  obtain ⟨hSY_fin, hTYS_fin⟩ := ENNReal.add_ne_top.mp h12
  have htoReal : (mutualInfoRV X Y P).toReal +
        (condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P).toReal =
      (mutualInfoRV S Y P).toReal + (condMutualInfoRV T Y S P).toReal +
        (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal := by
    rw [← ENNReal.toReal_add hfin₁ hfin₂, ← ENNReal.toReal_add hSY_fin hTYS_fin,
      ← ENNReal.toReal_add h12 hXST_fin, heq]
  rw [cfbLagrangian_def, cfbAltLagrangian_def]
  linarith

/-- **Formalization Note 1 sharp repair**: under finite $I_P(X; Y)$ and $I_P((S, T); Y \mid X)$,
$\mathcal{L}_{\mathrm{CFB}}(\lambda) = \mathcal{J}_{\mathrm{CFB}}(\lambda + 1)$ holds if and only
if the joint Markov chain $(S, T) \leftrightarrow X \to Y$ holds ($I_P((S, T); Y \mid X) = 0$). -/
theorem cfbLagrangian_eq_cfbAltLagrangian_iff
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hfin₁ : mutualInfoRV X Y P ≠ ∞)
    (hfin₂ : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P ≠ ∞) (lam : ℝ) :
    cfbLagrangian S T X Y P lam = cfbAltLagrangian S T X Y P (lam + 1) ↔
      condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P = 0 := by
  rw [← sub_eq_zero, cfbLagrangian_sub_cfbAltLagrangian_eq hS hT hX hY hfin₁ hfin₂ lam,
    ENNReal.toReal_eq_zero_iff, or_iff_left hfin₂]

/-- Under `sourceChannelLaw μ κ`, the joint Markov chain $(S, T) \leftrightarrow X \to Y$ holds
automatically, so `cfbChannelLagrangian μ κ lam = cfbAltChannelLagrangian μ κ (lam + 1)`
follows from `cfbLagrangian_eq_cfbAltLagrangian`. -/
theorem cfb_joint_markov_and_lagrangian_of_sourceChannelLaw
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condMutualInfoRV cfbST cfbY cfbX (sourceChannelLaw μ κ) = 0 ∧
      (mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ) ≠ ∞ → ∀ lam : ℝ,
        cfbChannelLagrangian μ κ lam = cfbAltChannelLagrangian μ κ (lam + 1)) :=
  ⟨condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id,
    fun hfin lam ↦ cfbChannelLagrangian_eq_cfbAltChannelLagrangian μ κ hfin lam⟩

end Erratum1Repair

end Erratum1

/-! ### Formalization Note 2: $X$-synergy vs. $T$-synergy in equalized odds (L784) -/

section Erratum2

/-- **Formalization Note 2 counterexample (Appendix F, Remark 5, `main.tex:784`)**: taking
independent uniform $S, T \sim \mathrm{Unif}(\mathrm{Bool})$, $X = (S, T)$, and deterministic
channel $Y = S \oplus T$ via `sourceChannelLaw μ κ`:
* all Markov chains hold ($I(S; Y \mid X) = I(T; Y \mid X) = I((S, T); Y \mid X) = 0$);
* the printed $X$-synergy inequality $I(S; (X, Y)) \le I(S; Y) + I(S; X)$ HOLDS
  ($\log 2 \le 0 + \log 2$);
* YET $I(S; Y; T) = -\log 2 < 0$ and $I(S; Y) = 0 < \log 2 = I(S; Y \mid T)$. -/
theorem exists_markov_x_synergy_holds_interaction_neg :
    ∃ (μ : Measure ((Bool × Bool) × (Bool × Bool))) (_ : IsProbabilityMeasure μ)
      (κ : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel κ),
      let P := sourceChannelLaw μ κ
      condMutualInfoRV cfbS cfbY cfbX P = 0 ∧
      condMutualInfoRV cfbT cfbY cfbX P = 0 ∧
      condMutualInfoRV cfbST cfbY cfbX P = 0 ∧
      mutualInfoRV cfbS cfbX P = ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV cfbS (fun q ↦ (cfbX q, cfbY q)) P = ENNReal.ofReal (Real.log 2) ∧
      (mutualInfoRV cfbS (fun q ↦ (cfbX q, cfbY q)) P).toReal ≤
        (mutualInfoRV cfbS cfbY P).toReal + (mutualInfoRV cfbS cfbX P).toReal ∧
      interactionInfoRV cfbS cfbY cfbT P = -Real.log 2 ∧
      interactionInfoRV cfbS cfbY cfbT P < 0 ∧
      mutualInfoRV cfbS cfbY P = 0 ∧
      condMutualInfoRV cfbS cfbY cfbT P = ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV cfbS cfbY P < condMutualInfoRV cfbS cfbY cfbT P := by
  let μ₀ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let φ : Bool × Bool → (Bool × Bool) × (Bool × Bool) := fun p ↦ (p, p)
  have hφ : Measurable φ := measurable_of_countable φ
  let μ : Measure ((Bool × Bool) × (Bool × Bool)) := μ₀.map φ
  let f : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  have hf : Measurable f := measurable_of_countable f
  let κ : Kernel (Bool × Bool) Bool := Kernel.deterministic f hf
  let P : Measure (((Bool × Bool) × (Bool × Bool)) × Bool) := sourceChannelLaw μ κ
  have hm_S : Measurable (cfbS : (((Bool × Bool) × (Bool × Bool)) × Bool) → Bool) := measurable_cfbS
  have hm_T : Measurable (cfbT : (((Bool × Bool) × (Bool × Bool)) × Bool) → Bool) := measurable_cfbT
  have hm_X : Measurable (cfbX : (((Bool × Bool) × (Bool × Bool)) × Bool) → Bool × Bool) :=
    measurable_cfbX
  have hm_Y : Measurable (cfbY : (((Bool × Bool) × (Bool × Bool)) × Bool) → Bool) := measurable_cfbY
  have hmarkov_S : condMutualInfoRV cfbS cfbY cfbX P = 0 :=
    condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_fst
  have hmarkov_T : condMutualInfoRV cfbT cfbY cfbX P = 0 :=
    condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_snd
  have hmarkov_ST : condMutualInfoRV cfbST cfbY cfbX P = 0 :=
    condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id
  have hmap_STY : P.map (fun q ↦ ((cfbS q, cfbT q), cfbY q)) =
      μ₀.map (fun p : Bool × Bool ↦ (p, f p)) := by
    let ψ : (((Bool × Bool) × (Bool × Bool)) × Bool) → (Bool × Bool) × Bool :=
      fun q ↦ ((cfbS q, cfbT q), cfbY q)
    have hψ : Measurable ψ := measurable_of_countable ψ
    have hf' : Measurable (fun p : Bool × Bool ↦ (p, f p)) := measurable_of_countable _
    ext s hs
    dsimp only [P]
    rw [Measure.map_apply hψ hs, Measure.map_apply hf' hs, ← lintegral_indicator_one (hf' hs),
      sourceChannelLaw_def, Measure.compProd_apply (hψ hs)]
    let κ' : Kernel ((Bool × Bool) × (Bool × Bool)) Bool := κ.comap Prod.snd measurable_snd
    rw [lintegral_map (κ'.measurable_kernel_prodMk_left (hψ hs)) hφ]
    refine lintegral_congr fun p ↦ ?_
    rw [Kernel.comap_apply]
    dsimp only [κ, φ]
    rw [Kernel.deterministic_apply hf,
      Measure.dirac_apply' (f p) (measurable_prodMk_left (hψ hs))]
    by_cases hmem : (p, f p) ∈ s
    · rw [Set.indicator_of_mem (show f p ∈ Prod.mk (φ p) ⁻¹' (ψ ⁻¹' s) from hmem),
        Set.indicator_of_mem (show p ∈ (fun p ↦ (p, f p)) ⁻¹' s from hmem)]
      rfl
    · rw [Set.indicator_of_notMem (show f p ∉ Prod.mk (φ p) ⁻¹' (ψ ⁻¹' s) from hmem),
        Set.indicator_of_notMem (show p ∉ (fun p ↦ (p, f p)) ⁻¹' s from hmem)]
  have hSY : mutualInfoRV cfbS cfbY P = 0 := by
    have hmap_SY : P.map (fun q ↦ (cfbS q, cfbY q)) = μ₀.map (fun p ↦ (p.1, f p)) := by
      have h1 : (fun q : ((Bool × Bool) × (Bool × Bool)) × Bool ↦ (cfbS q, cfbY q)) =
          Prod.map Prod.fst id ∘ (fun q ↦ ((cfbS q, cfbT q), cfbY q)) := rfl
      rw [h1, ← Measure.map_map (measurable_fst.prodMap measurable_id) Measurable.of_discrete,
        hmap_STY, Measure.map_map (measurable_fst.prodMap measurable_id) Measurable.of_discrete]
      rfl
    rw [mutualInfoRV_def, hmap_SY, uniformBoolProd_map_fst_xor, mutualInfo_prod]
  have hTY : mutualInfoRV cfbT cfbY P = 0 := by
    have hmap_TY : P.map (fun q ↦ (cfbT q, cfbY q)) = μ₀.map (fun p ↦ (p.2, f p)) := by
      have h1 : (fun q : ((Bool × Bool) × (Bool × Bool)) × Bool ↦ (cfbT q, cfbY q)) =
          Prod.map Prod.snd id ∘ (fun q ↦ ((cfbS q, cfbT q), cfbY q)) := rfl
      rw [h1, ← Measure.map_map (measurable_snd.prodMap measurable_id) Measurable.of_discrete,
        hmap_STY, Measure.map_map (measurable_snd.prodMap measurable_id) Measurable.of_discrete]
      rfl
    rw [mutualInfoRV_def, hmap_TY, uniformBoolProd_map_snd_xor, mutualInfo_prod]
  have hSYT : condMutualInfoRV cfbS cfbY cfbT P = ENNReal.ofReal (Real.log 2) := by
    have hchain := mutualInfoRV_prod_left_eq_add (P := P)
      hm_S.aemeasurable hm_Y.aemeasurable hm_T.aemeasurable
    have hSTY : mutualInfoRV (fun q ↦ (cfbS q, cfbT q)) cfbY P = ENNReal.ofReal (Real.log 2) := by
      rw [mutualInfoRV_def, hmap_STY, ← mutualInfoRV_def]; exact mutualInfoRV_bool_prod_xor
    rw [hTY, zero_add] at hchain; rw [← hchain, hSTY]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinter : interactionInfoRV cfbS cfbY cfbT P = -Real.log 2 := by
    rw [interactionInfoRV_def, hSY, hSYT, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal hlog_pos.le, zero_sub]
  have hSX : mutualInfoRV cfbS cfbX P = ENNReal.ofReal (Real.log 2) := by
    have hmap_SX : P.map (fun q ↦ (cfbS q, cfbX q)) = μ₀.map (fun p : Bool × Bool ↦ (p.1, p)) := by
      have hproj : (fun q : ((Bool × Bool) × (Bool × Bool)) × Bool ↦ (cfbS q, cfbX q)) =
          (fun r : (Bool × Bool) × (Bool × Bool) ↦ (r.1.1, r.2)) ∘ Prod.fst := rfl
      rw [hproj, ← Measure.map_map (measurable_fst.fst.prodMk measurable_snd) measurable_fst,
        ← Measure.fst, fst_sourceChannelLaw,
        Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hφ]
      rfl
    have hle_lo : ENNReal.ofReal (Real.log 2) ≤ mutualInfoRV cfbS cfbX P := by
      have hdiag : (μ₀.map (fun p : Bool × Bool ↦ (p.1, p))).map (Prod.map id Prod.fst) =
          diagonalBoolMeasure := by
        rw [Measure.map_map (measurable_id.prodMap measurable_fst) Measurable.of_discrete]
        have hcomp : ((Prod.map id Prod.fst ∘ fun p : Bool × Bool ↦ (p.1, p)) :
            Bool × Bool → Bool × Bool) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map Measurable.of_discrete measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul, diagonalBoolMeasure_def]
      rw [mutualInfoRV_def, hmap_SX, ← mutualInfo_diagonalBoolMeasure, ← hdiag]
      exact mutualInfo_map_prodMap_le _ measurable_id measurable_fst
    have hle_hi : mutualInfoRV cfbS cfbX P ≤ ENNReal.ofReal (Real.log 2) := by
      have hmap_SXY : mutualInfoRV cfbS cfbX P =
          mutualInfoRV Prod.fst (fun p : Bool × Bool ↦ (p.1, p.2)) μ₀ := by
        rw [mutualInfoRV_def, hmap_SX, mutualInfoRV_def]
      have hchain_μ₀ := mutualInfoRV_prod_right_eq_add
        (measurable_fst : Measurable (Prod.fst : Bool × Bool → Bool)).aemeasurable
        measurable_fst.aemeasurable measurable_snd.aemeasurable (P := μ₀)
      have h0_μ₀ : mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd μ₀ = 0 := by
        have hid : (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = id := rfl
        rw [mutualInfoRV_def, hid, Measure.map_id, mutualInfo_prod]
      have hshannon : shannonEntropyRVReal (Prod.fst : Bool × Bool → Bool) μ₀ = Real.log 2 := by
        have hfst : μ₀.map (Prod.fst : Bool × Bool → Bool) = uniformBoolMeasure := by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
        rw [shannonEntropyRVReal_def, hfst, shannonEntropyReal_def, Fintype.sum_bool]
        have hhalf : uniformBoolMeasure.real {false} = 2⁻¹ ∧
            uniformBoolMeasure.real {true} = 2⁻¹ := by
          simp [Measure.real, uniformBoolMeasure_singleton]
        rw [hhalf.1, hhalf.2, Real.negMulLog_def]
        dsimp only
        rw [Real.log_inv]
        ring
      rw [hmap_SXY, hchain_μ₀, h0_μ₀, zero_add]
      exact (condMutualInfoRV_le_ofReal_shannonEntropyRVReal measurable_fst.aemeasurable
        measurable_fst.aemeasurable measurable_snd.aemeasurable).trans (by rw [hshannon])
    exact le_antisymm hle_hi hle_lo
  have hSXY : mutualInfoRV cfbS (fun q ↦ (cfbX q, cfbY q)) P = ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_prod_swap_right_err hm_S.aemeasurable hm_X.aemeasurable hm_Y.aemeasurable,
      mutualInfoRV_prod_right_eq_add hm_S.aemeasurable hm_Y.aemeasurable hm_X.aemeasurable,
      hmarkov_S, add_zero, hSX]
  refine ⟨μ, inferInstance, κ, inferInstance, hmarkov_S, hmarkov_T, hmarkov_ST, hSX, hSXY,
    ?_, hinter, ?_, hSY, hSYT, ?_⟩
  · rw [hSXY, hSY, hSX, ENNReal.toReal_zero, zero_add]
  · rw [hinter, neg_lt_zero]; exact hlog_pos
  · rw [hSY, hSYT, ENNReal.ofReal_pos]; exact hlog_pos

section Erratum2Repair

variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
  [MeasurableSpace 𝒯]
  [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- **Formalization Note 2 repair (part a)**: under the Markov chain $S \leftrightarrow X \to Y$
($I_P(S; Y \mid X) = 0$) and finite mutual information, $I_P(S; (X, Y)) = I_P(S; X)$ identically,
so $I_P(S; Y; X) = I_P(S; Y) \ge 0$ and the printed inequality
$I_P(S; Y) + I_P(S; X) \ge I_P(S; (X, Y))$ reduces to $0 \le I_P(S; Y)$, holding unconditionally
for every kernel. -/
theorem x_synergy_vacuous_of_markov
    {S : Ω → 𝒮} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV S Y X P = 0) :
    (mutualInfoRV S (fun ω ↦ (X ω, Y ω)) P).toReal = (mutualInfoRV S X P).toReal ∧
      interactionInfoRV S Y X P = (mutualInfoRV S Y P).toReal ∧
      0 ≤ interactionInfoRV S Y X P ∧
      (mutualInfoRV S (fun ω ↦ (X ω, Y ω)) P).toReal ≤
        (mutualInfoRV S Y P).toReal + (mutualInfoRV S X P).toReal := by
  have hchain : mutualInfoRV S (fun ω ↦ (X ω, Y ω)) P = mutualInfoRV S X P := by
    rw [mutualInfoRV_prod_swap_right_err hS hX hY,
      mutualInfoRV_prod_right_eq_add hS hY hX, hmarkov, add_zero]
  have htoReal : (mutualInfoRV S (fun ω ↦ (X ω, Y ω)) P).toReal = (mutualInfoRV S X P).toReal :=
    congrArg ENNReal.toReal hchain
  have hinter : interactionInfoRV S Y X P = (mutualInfoRV S Y P).toReal := by
    rw [interactionInfoRV_def, hmarkov, ENNReal.toReal_zero, sub_zero]
  refine ⟨htoReal, hinter, ?_, ?_⟩
  · rw [hinter]; exact ENNReal.toReal_nonneg
  · rw [htoReal]; exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- Under `sourceChannelLaw μ κ`, the printed $X$-synergy inequality
$I(S; (X, Y)) \le I(S; Y) + I(S; X)$ holds automatically for EVERY Markov kernel `κ`, and hence
cannot characterize $I(S; Y; T) \ge 0$. -/
theorem sourceChannelLaw_x_synergy_always_holds
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    (mutualInfoRV cfbS (fun q ↦ (cfbX q, cfbY q)) (sourceChannelLaw μ κ)).toReal ≤
      (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ)).toReal +
        (mutualInfoRV cfbS cfbX (sourceChannelLaw μ κ)).toReal :=
  (x_synergy_vacuous_of_markov measurable_cfbS.aemeasurable measurable_cfbX.aemeasurable
    measurable_cfbY.aemeasurable
    (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_fst)).2.2.2

/-- **Formalization Note 2 repair (part b)**: the true characterization of $0 \le I_P(S; Y; T)$
(and hence of $I_P(S; Y \mid T) \le I_P(S; Y)$) is the $T$-synergy inequality
$I_P(S; (T, Y)) \le I_P(S; Y) + I_P(S; T)$. -/
theorem interactionInfoRV_nonneg_iff_t_synergy
    {S : Ω → 𝒮} {T : Ω → 𝒯} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hY : AEMeasurable Y P)
    (hfin : mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P ≠ ∞) :
    (0 ≤ interactionInfoRV S Y T P ↔
        (mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P).toReal ≤
          (mutualInfoRV S Y P).toReal + (mutualInfoRV S T P).toReal) ∧
      (condMutualInfoRV S Y T P ≤ mutualInfoRV S Y P ↔
        (mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P).toReal ≤
          (mutualInfoRV S Y P).toReal + (mutualInfoRV S T P).toReal) := by
  have hswap := mutualInfoRV_prod_swap_right_err hS hT hY
  have hfin_swap : mutualInfoRV S (fun ω ↦ (Y ω, T ω)) P ≠ ∞ := hswap ▸ hfin
  have hchain := mutualInfoRV_prod_right_eq_add hS hY hT
  rw [← hswap] at hchain
  obtain ⟨_, hSYT_fin⟩ := ENNReal.add_ne_top.mp (hchain ▸ hfin)
  have hSY_fin : mutualInfoRV S Y P ≠ ∞ :=
    ne_top_of_le_ne_top hfin (mutualInfoRV_comp_le (X := S) (Y := fun ω ↦ (T ω, Y ω)) (P := P)
      hS (hT.prodMk hY) measurable_id measurable_snd)
  have h1 : 0 ≤ interactionInfoRV S Y T P ↔
      (mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P).toReal ≤
        (mutualInfoRV S Y P).toReal + (mutualInfoRV S T P).toReal := by
    rw [interactionInfoRV_eq_add_sub_prod hS hY hT hfin_swap, hswap, sub_nonneg]
  have h2 : condMutualInfoRV S Y T P ≤ mutualInfoRV S Y P ↔
      (mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P).toReal ≤
        (mutualInfoRV S Y P).toReal + (mutualInfoRV S T P).toReal := by
    rw [← interactionInfoRV_nonneg_iff S Y T P hSY_fin hSYT_fin]
    exact h1
  exact ⟨h1, h2⟩

end Erratum2Repair

end Erratum2

/-! ### Formalization Note 3: Weighted conditional formula in Lemma 1 proof (L820) -/

section Erratum3

/-- **Formalization Note 3 counterexample (Appendix G, proof of Lemma 1, `main.tex:820`)**: on the
genuine `sourceChannelLaw` joint distribution on `Bool × Bool × Bool` with $S = X \sim
\mathrm{Unif}(\mathrm{Bool})$ and $Y = X$, we have $p_{X|S}(s \mid s) = 1$, $p_X(s) = 1/2$, and
$p_{Y|X}(y \mid s) = \mathbf{1}_{y = s}$, so the printed weighted formula
$\sum_{y \in \mathrm{Bool}} (p_{X|S}(s \mid s) / p_X(s)) p_{Y|X}(y \mid s) = 2 \ne 1$ fails to
define a conditional probability distribution whenever $p_{X|S} \ne p_X$. -/
theorem exists_bool_weighted_conditional_not_prob :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ),
      let P := sourceChannelLaw μ κ
      let pX : Bool → ℝ := fun x ↦ (P.map cpfX).real {x}
      let pX_given_S : Bool → Bool → ℝ :=
        fun s x ↦ P.real (cpfX ⁻¹' {x} ∩ cpfS ⁻¹' {s}) / (P.map cpfS).real {s}
      let pY_given_X : Bool → Bool → ℝ := fun x y ↦ (κ x).real {y}
      ∀ s : Bool,
        pX s = 2⁻¹ ∧ pX_given_S s s = 1 ∧
        (∀ y : Bool, pY_given_X s y = if y = s then 1 else 0) ∧
        (∑ y : Bool, (pX_given_S s s / pX s) * pY_given_X s y = 2) ∧
        (∑ y : Bool, (pX_given_S s s / pX s) * pY_given_X s y ≠ 1) := by
  let μ : Measure (Bool × Bool) := diagonalBoolMeasure
  let κ : Kernel Bool Bool := Kernel.id
  let P : Measure ((Bool × Bool) × Bool) := sourceChannelLaw μ κ
  have hP_fst : P.fst = diagonalBoolMeasure := fst_sourceChannelLaw μ κ
  have hmap_X : P.map cpfX = uniformBoolMeasure := by
    have h1 : P.map cpfX = (P.map Prod.fst).map Prod.snd := by
      rw [Measure.map_map measurable_snd measurable_fst]; rfl
    rw [h1, ← Measure.fst, hP_fst, ← Measure.snd, snd_diagonalBoolMeasure]
  have hmap_S : P.map cpfS = uniformBoolMeasure := by
    have h1 : P.map cpfS = (P.map Prod.fst).map Prod.fst := by
      rw [Measure.map_map measurable_fst measurable_fst]; rfl
    rw [h1, ← Measure.fst, ← Measure.fst, hP_fst, fst_diagonalBoolMeasure]
  refine ⟨μ, inferInstance, κ, inferInstance, fun s ↦ ?_⟩
  have hpX : (P.map cpfX).real {s} = 2⁻¹ := by
    rw [hmap_X, Measure.real, uniformBoolMeasure_singleton]; norm_num
  have hPS : (P.map cpfS).real {s} = 2⁻¹ := by
    rw [hmap_S, Measure.real, uniformBoolMeasure_singleton]; norm_num
  have hP_inter : P.real (cpfX ⁻¹' {s} ∩ cpfS ⁻¹' {s}) = 2⁻¹ := by
    have hpre : (cpfX ⁻¹' {s} ∩ cpfS ⁻¹' {s} : Set ((Bool × Bool) × Bool)) =
        Prod.fst ⁻¹' {(s, s)} := by
      ext ⟨⟨a, b⟩, y⟩; cases a <;> cases b <;> cases s <;> simp [and_comm]
    rw [hpre, Measure.real, ← Measure.map_apply measurable_fst (measurableSet_singleton (s, s)),
      ← Measure.fst, hP_fst, diagonalBoolMeasure_singleton]
    simp
  have hpXS : P.real (cpfX ⁻¹' {s} ∩ cpfS ⁻¹' {s}) / (P.map cpfS).real {s} = 1 := by
    rw [hP_inter, hPS]; norm_num
  have hpYX : ∀ y : Bool, (κ s).real {y} = if y = s then 1 else 0 := fun y ↦ by
    rw [Kernel.id_apply, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases h : y = s <;> simp [h]
  have hsum : ∑ y : Bool,
      ((P.real (cpfX ⁻¹' {s} ∩ cpfS ⁻¹' {s}) / (P.map cpfS).real {s}) /
        (P.map cpfX).real {s}) * (κ s).real {y} = 2 := by
    rw [hpXS, hpX]
    simp_rw [hpYX, Fintype.sum_bool]
    cases s <;> norm_num
  refine ⟨hpX, hpXS, hpYX, hsum, by rw [hsum]; norm_num⟩

/-- **Formalization Note 3 general identity**: for any finite-alphabet Markov kernel
`κ : Kernel 𝒳 𝒴` and any scalar ratio `w / p`, the weighted sum
$\sum_{y} (w / p)\, \kappa(x)(\{y\})$ equals $w / p$, and hence sums to $1$ only when $w = p$
(for $p \ne 0$). -/
theorem sum_weighted_kernel_eq_ratio {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (x : 𝒳) (w p : ℝ) :
    ∑ y : 𝒴, (w / p) * (κ x).real {y} = w / p := by
  rw [← Finset.mul_sum]
  have hsum_one : ∑ y : 𝒴, (κ x).real {y} = 1 := by
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  rw [hsum_one, mul_one]

/-- **Formalization Note 3 sharp repair (CPF)**: under `sourceChannelLaw μ κ`, the true conditional
distribution of `Y` given `(S, X)` equals `κ x` (`μ`-almost everywhere), i.e.,
$P_{Y|S,X}(\cdot \mid s, x) = P_{Y|X}(\cdot \mid x)$ with weight $1$ (not $p_{X|S} / p_X$). -/
theorem condDistrib_cpfY_sourceChannelLaw {𝒮 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condDistrib cpfY (fun q ↦ (cpfS q, cpfX q)) (sourceChannelLaw μ κ) =ᵐ[μ]
      fun p ↦ κ p.2 := by
  have hcomp : (sourceChannelLaw μ κ).map (fun q ↦ ((cpfS q, cpfX q), cpfY q)) =
      ((sourceChannelLaw μ κ).map (fun q ↦ (cpfS q, cpfX q))) ⊗ₘ
        (κ.comap Prod.snd measurable_snd) := by
    have hid : (fun q : (𝒮 × 𝒳) × 𝒴 ↦ ((cpfS q, cpfX q), cpfY q)) = id := rfl
    have hfst : (fun q : (𝒮 × 𝒳) × 𝒴 ↦ (cpfS q, cpfX q)) = Prod.fst := rfl
    rw [hid, hfst, Measure.map_id, ← Measure.fst, fst_sourceChannelLaw, sourceChannelLaw_def]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_cpfS.prodMk measurable_cpfX).aemeasurable measurable_cpfY.aemeasurable hcomp
  have hmap : (sourceChannelLaw μ κ).map (fun q ↦ (cpfS q, cpfX q)) = μ := by
    have hfst : (fun q : (𝒮 × 𝒳) × 𝒴 ↦ (cpfS q, cpfX q)) = Prod.fst := rfl
    rw [hfst, ← Measure.fst, fst_sourceChannelLaw]
  rw [hmap] at hae
  filter_upwards [hae] with p hp
  rw [hp, Kernel.comap_apply]

/-- **Formalization Note 3 sharp repair (CFB)**: under `sourceChannelLaw μ κ`, the true conditional
distribution of `Y` given `((S, T), X)` equals `κ x` (`μ`-almost everywhere), i.e.,
$P_{Y|S,T,X}(\cdot \mid s, t, x) = P_{Y|X}(\cdot \mid x)$ with weight $1$
(not $p_{X|S,T} / p_X$). -/
theorem condDistrib_cfbY_sourceChannelLaw {𝒮 𝒯 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condDistrib cfbY (fun q ↦ (cfbST q, cfbX q)) (sourceChannelLaw μ κ) =ᵐ[μ]
      fun p ↦ κ p.2 := by
  have hcomp : (sourceChannelLaw μ κ).map (fun q ↦ ((cfbST q, cfbX q), cfbY q)) =
      ((sourceChannelLaw μ κ).map (fun q ↦ (cfbST q, cfbX q))) ⊗ₘ
        (κ.comap Prod.snd measurable_snd) := by
    have hid : (fun q : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ ((cfbST q, cfbX q), cfbY q)) = id := rfl
    have hfst : (fun q : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ (cfbST q, cfbX q)) = Prod.fst := rfl
    rw [hid, hfst, Measure.map_id, ← Measure.fst, fst_sourceChannelLaw, sourceChannelLaw_def]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_cfbST.prodMk measurable_cfbX).aemeasurable measurable_cfbY.aemeasurable hcomp
  have hmap : (sourceChannelLaw μ κ).map (fun q ↦ (cfbST q, cfbX q)) = μ := by
    have hfst : (fun q : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ (cfbST q, cfbX q)) = Prod.fst := rfl
    rw [hfst, ← Measure.fst, fst_sourceChannelLaw]
  rw [hmap] at hae
  filter_upwards [hae] with p hp
  rw [hp, Kernel.comap_apply]

/-- Because `sourceChannelLaw μ κ` uses the true unit-weight conditional law `κ.comap Prod.snd`,
convex mixtures `kernelMix hab κ₁ κ₂` distribute linearly and preserve convexity of both
$I(X; Y \mid S)$ (CPF) and $I(X; Y \mid S, T)$ (CFB) via Cover–Thomas convexity. -/
theorem condMutualInfoRV_convexity_via_true_conditional {𝒮 𝒯 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒯]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ_cpf : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ_cpf]
    (μ_cfb : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ_cfb]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ_cpf (kernelMix hab κ₁ κ₂)) ≤
        (a : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ_cpf κ₁) +
          (b : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ_cpf κ₂) ∧
      condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ_cfb (kernelMix hab κ₁ κ₂)) ≤
        (a : ℝ≥0∞) * condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ_cfb κ₁) +
          (b : ℝ≥0∞) * condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ_cfb κ₂) :=
  ⟨condMutualInfoRV_sourceChannelLaw_kernelMix_le μ_cpf hab κ₁ κ₂ measurable_snd measurable_fst,
    condMutualInfoRV_sourceChannelLaw_kernelMix_le μ_cfb hab κ₁ κ₂ measurable_snd measurable_fst⟩

end Erratum3

end Papers.arxiv_2006_06332
end
