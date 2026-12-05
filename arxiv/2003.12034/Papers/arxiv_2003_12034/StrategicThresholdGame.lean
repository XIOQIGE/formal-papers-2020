module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Mitev, Arsenia Chorti, E. Veronica
   Belmega, Martin Reed, "Man-in-the-Middle and Denial of Service Attacks in Wireless Secret Key
   Generation", arXiv:2003.12034 (v1), https://arxiv.org/abs/2003.12034. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_12034.FixedThresholdGame

import Mathlib.Data.Set.Finite.Range

/-!
# Stackelberg Equilibrium with Strategic Jamming Sensing Threshold

This module formalizes Section IV-B (lines 371–437) of Mitev, Chorti, Belmega, and Reed
(`arXiv:2003.12034v1`), where the reactive jammer $J$ optimizes both her subcarrier power
allocation $\underline{\gamma}$ and her carrier-sensing threshold $p_{\text{th}} \ge 0$ in the
modified hierarchical game
$\hat{\mathcal{G}} = (\{L, J\}, \{\mathcal{A}_L, \hat{\mathcal{A}}_J(p)\},
C_K(p, \underline{\gamma}, p_{\text{th}}))$.

## Main declarations

- `Papers.arxiv_2003_12034.strategicJammerActionSet`: joint feasible action set
  $\hat{\mathcal{A}}_J(p)$ of $(\underline{\gamma}, p_{\text{th}})$ from Eq. (29).
- `Papers.arxiv_2003_12034.IsStrategicJammerBestResponse`,
  `Papers.arxiv_2003_12034.isStrategicJammerBestResponse_iff`,
  `Papers.arxiv_2003_12034.isStrategicJammerBestResponse_zero_iff`: Lemma 3 & Eq. (31),
  proving that for any $p > 0$ the jammer's best response set is
  $\{((\Gamma, \dots, \Gamma), \epsilon) \mid \epsilon \in [0, p)\}$, together with the $p = 0$
  boundary characterization.
- `Papers.arxiv_2003_12034.IsStrategicThresholdStackelbergEq`,
  `Papers.arxiv_2003_12034.isStrategicThresholdStackelbergEq_iff`,
  `Papers.arxiv_2003_12034.strategicThresholdStackelbergEqSet_infinite`: Theorem 2 & Eq. (34),
  proving that $\hat{\mathcal{G}}$ has infinitely many Stackelberg equilibria
  $\{(P, (\Gamma, \dots, \Gamma), \epsilon) \mid \epsilon \in [0, P)\}$.
- `Papers.arxiv_2003_12034.strategicJammerGain`: relative jammer gain $E$ from Eq. (37),
  together with nonnegativity, strict positivity when
  $0 < p_{\text{th}}$, $0 < P < p_{\text{th}}(\sigma_J^2 \Gamma + 1)$,
  and concrete narrowband IoT parameter instantiations (`main.tex:350, 411, 436`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2003.12034v1`, Section IV-B,
lines 371–437):

- Eq. (29) (`main.tex:374-379`): `strategicJammerActionSet`,
  `mem_strategicJammerActionSet_iff_jammerActionSet`.
- Eq. (30) (`main.tex:381-383`): `IsStrategicJammerBestResponse`.
- Lemma 3 & Eq. (31) (`main.tex:384-407`): `isStrategicJammerBestResponse_iff`,
  `isStrategicJammerBestResponse_zero_iff`.
- Theorem 2 & Eq. (34) (`main.tex:414-430`, proof Eqs. (35)–(36)):
  `IsStrategicThresholdStackelbergEq`, `isStrategicThresholdStackelbergEq_iff`,
  `strategicThresholdStackelbergEqSet_infinite`.
- Eq. (37) (`main.tex:433-437`): `strategicThresholdEqRate`,
  `strategicJammerGain`, `strategicJammerGain_nonneg`, `strategicJammerGain_lt_one`,
  `strategicJammerGain_pos_of_lt_threshold`, `strategicJammerGain_eq_zero_of_threshold_le`.
-/

public section

namespace Papers.arxiv_2003_12034

/-- Joint feasible action set $\hat{\mathcal{A}}_J(p)$ of the reactive jammer $J$ when she
selects both a power allocation $\underline{\gamma} \in \mathbb{R}_+^N$ and a sensing threshold
$p_{\text{th}} \ge 0$ (Eq. (29) of `arXiv:2003.12034v1`). -/
@[expose] def strategicJammerActionSet (N : ℕ) (Γ p : ℝ) : Set ((Fin N → ℝ) × ℝ) :=
  {q : (Fin N → ℝ) × ℝ |
    (p ≤ q.2 ∧ q.1 = fun _ ↦ 0) ∨
    (0 ≤ q.2 ∧ q.2 < p ∧ (∀ i, 0 ≤ q.1 i) ∧ ∑ i : Fin N, q.1 i ≤ (N : ℝ) * Γ)}

/-- Connection between $\hat{\mathcal{A}}_J(p)$ and the fixed-threshold feasible set
$\mathcal{A}_J(p)$ for any $p \ge 0$. -/
theorem mem_strategicJammerActionSet_iff_jammerActionSet {N : ℕ} {Γ p : ℝ} (hp : 0 ≤ p)
    {γ : Fin N → ℝ} {pTh : ℝ} :
    (γ, pTh) ∈ strategicJammerActionSet N Γ p ↔
      0 ≤ pTh ∧ γ ∈ jammerActionSet N Γ pTh p := by
  constructor
  · rintro (⟨hpTh, hγ⟩ | ⟨hpTh0, hpTh_lt, hγ0, hγsum⟩)
    · exact ⟨le_trans hp hpTh, (mem_jammerActionSet_of_le hpTh).mpr hγ⟩
    · exact ⟨hpTh0, (mem_jammerActionSet_of_gt hpTh_lt).mpr ⟨hγ0, hγsum⟩⟩
  · rintro ⟨hpTh0, hγ_mem⟩
    by_cases hpTh : p ≤ pTh
    · left
      exact ⟨hpTh, (mem_jammerActionSet_of_le hpTh).mp hγ_mem⟩
    · right
      have hpTh_lt : pTh < p := not_le.mp hpTh
      rcases (mem_jammerActionSet_of_gt hpTh_lt).mp hγ_mem with ⟨hγ0, hγsum⟩
      exact ⟨hpTh0, hpTh_lt, hγ0, hγsum⟩

/-- Best response relation for player $J$ in the strategic-threshold game $\hat{\mathcal{G}}$
(Eq. (30) of `arXiv:2003.12034v1`). -/
@[expose] def IsStrategicJammerBestResponse {N : ℕ} (σSq σJSq Γ p : ℝ)
    (γ : Fin N → ℝ) (pTh : ℝ) : Prop :=
  (γ, pTh) ∈ strategicJammerActionSet N Γ p ∧
    ∀ γ' pTh', (γ', pTh') ∈ strategicJammerActionSet N Γ p →
      sumKeyRate σSq σJSq p γ ≤ sumKeyRate σSq σJSq p γ'

/-- Boundary case $p = 0$ of Lemma 3 (Eq. (31)): when the leader transmits zero power,
every threshold $p_{\text{th}} \ge 0$ leaves the jammer silent at $\underline{\gamma} = 0$
with zero sum-rate. -/
theorem isStrategicJammerBestResponse_zero_iff {N : ℕ} (σSq σJSq Γ : ℝ)
    {γ : Fin N → ℝ} {pTh : ℝ} :
    IsStrategicJammerBestResponse σSq σJSq Γ 0 γ pTh ↔
      γ = (fun _ ↦ 0) ∧ 0 ≤ pTh := by
  constructor
  · intro ⟨hmem, _⟩
    rcases (mem_strategicJammerActionSet_iff_jammerActionSet le_rfl).mp hmem with ⟨hpTh0, hγ⟩
    exact ⟨(mem_jammerActionSet_of_le hpTh0).mp hγ, hpTh0⟩
  · rintro ⟨rfl, hpTh0⟩
    refine ⟨(mem_strategicJammerActionSet_iff_jammerActionSet le_rfl).mpr
      ⟨hpTh0, (mem_jammerActionSet_of_le hpTh0).mpr rfl⟩, fun γ' pTh' _ ↦ ?_⟩
    simp [sumKeyRate_def]

/-- **Lemma 3 (Eq. (31)) — Jammer best response with strategic $p_{\text{th}}$**:
for $N \ge 1$, $\sigma^2 > 0$, $\sigma_J^2 > 0$, $\Gamma > 0$, and $p > 0$, the best response set of
player $J$ in $\hat{\mathcal{G}}$ is precisely
$\{((\Gamma, \dots, \Gamma), \epsilon) \mid \epsilon \in [0, p)\}$. -/
theorem isStrategicJammerBestResponse_iff {N : ℕ} (hN : 0 < N)
    {σSq σJSq Γ p : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hp : 0 < p)
    {γ : Fin N → ℝ} {pTh : ℝ} :
    IsStrategicJammerBestResponse σSq σJSq Γ p γ pTh ↔
      γ = (fun _ ↦ Γ) ∧ pTh ∈ Set.Ico 0 p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hhalf_mem : ((fun _ : Fin N ↦ Γ), p / 2) ∈ strategicJammerActionSet N Γ p :=
    (mem_strategicJammerActionSet_iff_jammerActionSet hp.le).mpr
      ⟨by positivity, (mem_jammerActionSet_of_gt (half_lt_self hp)).mpr ⟨fun _ ↦ hΓ.le, by simp⟩⟩
  constructor
  · intro ⟨hmem, hmin⟩
    rcases (mem_strategicJammerActionSet_iff_jammerActionSet hp.le).mp hmem with ⟨hpTh0, hγ_mem⟩
    have hle_half := hmin (fun _ ↦ Γ) (p / 2) hhalf_mem
    rw [sumKeyRate_const] at hle_half
    have hpTh_lt : pTh < p := by
      by_contra hge
      have hp_le : p ≤ pTh := not_lt.mp hge
      have hγ0 : γ = fun _ ↦ 0 := (mem_jammerActionSet_of_le hp_le).mp hγ_mem
      rw [hγ0, sumKeyRate_const] at hle_half
      have hstrict := subcarrierRate_strictAntiOn_gamma hσ hσJ hp le_rfl hΓ.le hΓ
      linarith [mul_lt_mul_of_pos_left hstrict hNpos]
    have hbr_fixed : IsJammerBestResponse σSq σJSq Γ pTh p γ := by
      refine ⟨hγ_mem, fun γ' hγ' ↦ hmin γ' pTh ?_⟩
      exact (mem_strategicJammerActionSet_iff_jammerActionSet hp.le).mpr ⟨hpTh0, hγ'⟩
    have hγ_eq := (isJammerBestResponse_iff_eq hN hσ hσJ hΓ hp).mp hbr_fixed
    rw [jammerBestResponseFn_of_gt hpTh_lt] at hγ_eq
    exact ⟨hγ_eq, hpTh0, hpTh_lt⟩
  · rintro ⟨rfl, hpTh0, hpTh_lt⟩
    refine ⟨(mem_strategicJammerActionSet_iff_jammerActionSet hp.le).mpr
      ⟨hpTh0, (mem_jammerActionSet_of_gt hpTh_lt).mpr ⟨fun _ ↦ hΓ.le, by simp⟩⟩,
      fun γ' pTh' hmem' ↦ ?_⟩
    rcases (mem_strategicJammerActionSet_iff_jammerActionSet hp.le).mp hmem' with ⟨_, hγ'_mem⟩
    rw [sumKeyRate_const]
    by_cases hp_le' : p ≤ pTh'
    · have hγ'0 : γ' = fun _ ↦ 0 := (mem_jammerActionSet_of_le hp_le').mp hγ'_mem
      rw [hγ'0, sumKeyRate_const]
      exact mul_le_mul_of_nonneg_left
        (subcarrierRate_antitoneOn_gamma hσ.le hσJ.le hp.le le_rfl hΓ.le hΓ.le) hNpos.le
    · have hpTh'_lt : pTh' < p := lt_of_not_ge hp_le'
      have hbr' := jammerBestResponseFn_isBestResponse (pTh := pTh') hN hσ.le hσJ.le hΓ.le hp.le
      rw [jammerBestResponseFn_of_gt hpTh'_lt] at hbr'
      have hle' := hbr'.2 γ' hγ'_mem
      rwa [sumKeyRate_const] at hle'

/-- Every jammer best response to $p \ge 0$ in $\hat{\mathcal{G}}$ yields sum-rate
$N R(p, \Gamma)$. -/
theorem sumKeyRate_of_isStrategicJammerBestResponse {N : ℕ} (hN : 0 < N)
    {σSq σJSq Γ p : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hp : 0 ≤ p)
    {γ : Fin N → ℝ} {pTh : ℝ} (hbr : IsStrategicJammerBestResponse σSq σJSq Γ p γ pTh) :
    sumKeyRate σSq σJSq p γ = (N : ℝ) * subcarrierRate σSq σJSq p Γ := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · rcases (isStrategicJammerBestResponse_zero_iff σSq σJSq Γ).mp hbr with ⟨rfl, _⟩
    simp
  · rcases (isStrategicJammerBestResponse_iff hN hσ hσJ hΓ hp').mp hbr with ⟨rfl, _⟩
    simp

/-- Stackelberg equilibrium predicate for the strategic-threshold game $\hat{\mathcal{G}}$
(Eqs. (34)–(35) of `arXiv:2003.12034v1`). -/
@[expose] def IsStrategicThresholdStackelbergEq {N : ℕ} (σSq σJSq P Γ : ℝ)
    (p : ℝ) (γ : Fin N → ℝ) (pTh : ℝ) : Prop :=
  p ∈ leaderActionSet P ∧
    IsStrategicJammerBestResponse σSq σJSq Γ p γ pTh ∧
    ∀ p' ∈ leaderActionSet P, ∀ (γ' : Fin N → ℝ) (pTh' : ℝ),
      IsStrategicJammerBestResponse σSq σJSq Γ p' γ' pTh' →
        sumKeyRate σSq σJSq p' γ' ≤ sumKeyRate σSq σJSq p γ

/-- **Theorem 2 (`main.tex:414-430`, Eq. (34)) — Stackelberg equilibria with strategic
$p_{\text{th}}$**: for $N \ge 1$, $\sigma^2 > 0$, $\sigma_J^2 > 0$, $\Gamma > 0$, and $P > 0$,
the Stackelberg equilibria of $\hat{\mathcal{G}}$ are precisely the profiles
$(P, (\Gamma, \dots, \Gamma), \epsilon)$ with $\epsilon \in [0, P)$. -/
theorem isStrategicThresholdStackelbergEq_iff {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hP : 0 < P)
    {p : ℝ} {γ : Fin N → ℝ} {pTh : ℝ} :
    IsStrategicThresholdStackelbergEq σSq σJSq P Γ p γ pTh ↔
      p = P ∧ γ = (fun _ ↦ Γ) ∧ pTh ∈ Set.Ico 0 P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro ⟨⟨hp0, hpP⟩, hbr, hmax⟩
    have hp_eq : p = P := by
      by_contra hne
      have hlt : p < P := lt_of_le_of_ne hpP hne
      have hbrP : IsStrategicJammerBestResponse σSq σJSq Γ P (fun _ ↦ Γ) 0 :=
        (isStrategicJammerBestResponse_iff hN hσ hσJ hΓ hP).mpr ⟨rfl, le_rfl, hP⟩
      have hopt := hmax P ⟨hP.le, le_rfl⟩ (fun _ ↦ Γ) 0 hbrP
      rw [sumKeyRate_of_isStrategicJammerBestResponse hN hσ hσJ hΓ hp0 hbr,
        sumKeyRate_const] at hopt
      have hmono := subcarrierRate_strictMonoOn_power hσ hσJ.le hΓ.le hp0 hP.le hlt
      linarith [mul_lt_mul_of_pos_left hmono hNpos]
    subst hp_eq
    rcases (isStrategicJammerBestResponse_iff hN hσ hσJ hΓ hP).mp hbr with ⟨hγ, hpTh⟩
    exact ⟨rfl, hγ, hpTh⟩
  · rintro ⟨rfl, rfl, hpTh⟩
    refine ⟨⟨hP.le, le_rfl⟩,
      (isStrategicJammerBestResponse_iff hN hσ hσJ hΓ hP).mpr ⟨rfl, hpTh⟩,
      fun p' ⟨hp'0, hp'P⟩ γ' pTh' hbr' ↦ ?_⟩
    rw [sumKeyRate_of_isStrategicJammerBestResponse hN hσ hσJ hΓ hp'0 hbr', sumKeyRate_const]
    exact mul_le_mul_of_nonneg_left
      (subcarrierRate_monotoneOn_power hσ.le hσJ.le hΓ.le hp'0 hP.le hp'P) hNpos.le

/-- **Infinitude of Stackelberg equilibria in Theorem 2 (`main.tex:415`)**: for $P > 0$, the set
of Stackelberg equilibrium profiles
$(\widehat{p}^{\text{SE}}, \widehat{\underline{\gamma}}^{\text{SE}},
\widehat{p_{\text{th}}}^{\text{SE}})$ of $\hat{\mathcal{G}}$ is infinite. -/
theorem strategicThresholdStackelbergEqSet_infinite {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) (hP : 0 < P) :
    {q : ℝ × (Fin N → ℝ) × ℝ |
      IsStrategicThresholdStackelbergEq σSq σJSq P Γ q.1 q.2.1 q.2.2}.Infinite := by
  have hIco : (Set.Ico (0 : ℝ) P).Infinite := Set.Ico_infinite hP
  refine (hIco.image (f := fun ε : ℝ ↦ (P, (fun _ : Fin N ↦ Γ), ε)) ?_).mono ?_
  · intro ε₁ _ ε₂ _ heq
    exact (Prod.mk.inj (Prod.mk.inj heq).2).2
  · rintro _ ⟨ε, hε, rfl⟩
    exact (isStrategicThresholdStackelbergEq_iff hN hσ hσJ hΓ hP).mpr ⟨rfl, rfl, hε⟩

/-- Equilibrium sum-rate $C_K(\widehat{p}^{\text{SE}}, \widehat{\underline{\gamma}}^{\text{SE}},
\widehat{p_{\text{th}}}^{\text{SE}}) = N R(P, \Gamma)$ in the strategic-threshold game. -/
@[expose] noncomputable def strategicThresholdEqRate (N : ℕ) (σSq σJSq P Γ : ℝ) : ℝ :=
  (N : ℝ) * subcarrierRate σSq σJSq P Γ

/-- Relative jammer gain (or legitimate users' rate loss)
$E = \bigl(C_K(p^{\text{SE}}, \underline{\gamma}^{\text{SE}}) -
C_K(\widehat{p}^{\text{SE}}, \widehat{\underline{\gamma}}^{\text{SE}},
\widehat{p_{\text{th}}}^{\text{SE}})\bigr) /
C_K(p^{\text{SE}}, \underline{\gamma}^{\text{SE}})$
when $p_{\text{th}}$ becomes strategic (Eq. (37) of `arXiv:2003.12034v1`). -/
@[expose] noncomputable def strategicJammerGain (N : ℕ) (σSq σJSq P Γ pTh : ℝ) : ℝ :=
  let eqFixed : ℝ := fixedThresholdEqRate N σSq σJSq P Γ pTh
  let eqStrat : ℝ := strategicThresholdEqRate N σSq σJSq P Γ
  (eqFixed - eqStrat) / eqFixed

/-- The relative strategic gain $E$ is nonnegative for all $0 \le p_{\text{th}} < P$. -/
theorem strategicJammerGain_nonneg {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ pTh : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ)
    (hpTh : 0 ≤ pTh) (hThP : pTh < P) :
    0 ≤ strategicJammerGain N σSq σJSq P Γ pTh := by
  have hP : 0 < P := lt_of_le_of_lt hpTh hThP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [strategicJammerGain, strategicThresholdEqRate]
  rw [fixedThresholdEqRate_def]
  split_ifs with hlt
  · have hr_lt := (subcarrierRate_full_lt_threshold_iff hσ hσJ hΓ hpTh hP).mpr hlt
    have hpTh_pos : 0 < pTh := by
      by_contra h0
      have hpTh0 : pTh = 0 := le_antisymm (not_lt.mp h0) hpTh
      rw [hpTh0, zero_mul] at hlt
      linarith
    have hden : 0 < (N : ℝ) * subcarrierRate σSq σJSq pTh 0 :=
      mul_pos hNpos (subcarrierRate_pos hσ hσJ.le hpTh_pos le_rfl)
    exact div_nonneg (by nlinarith) hden.le
  · simp

/-- The relative strategic gain $E$ is strictly less than $1$ for all $0 \le p_{\text{th}} < P$. -/
theorem strategicJammerGain_lt_one {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ pTh : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ)
    (hpTh : 0 ≤ pTh) (hThP : pTh < P) :
    strategicJammerGain N σSq σJSq P Γ pTh < 1 := by
  have hP : 0 < P := lt_of_le_of_lt hpTh hThP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnum_pos : 0 < (N : ℝ) * subcarrierRate σSq σJSq P Γ :=
    mul_pos hNpos (subcarrierRate_pos hσ hσJ.le hP hΓ.le)
  simp only [strategicJammerGain, strategicThresholdEqRate]
  rw [fixedThresholdEqRate_def]
  split_ifs with hlt
  · have hpTh_pos : 0 < pTh := by
      by_contra h0
      have hpTh0 : pTh = 0 := le_antisymm (not_lt.mp h0) hpTh
      rw [hpTh0, zero_mul] at hlt
      linarith
    have hden : 0 < (N : ℝ) * subcarrierRate σSq σJSq pTh 0 :=
      mul_pos hNpos (subcarrierRate_pos hσ hσJ.le hpTh_pos le_rfl)
    rw [div_lt_one hden]
    linarith
  · simp

/-- When $p_{\text{th}}(\sigma_J^2 \Gamma + 1) \le P$, the fixed-threshold equilibrium already
induces full-power jamming, so making $p_{\text{th}}$ strategic yields $E = 0$. -/
theorem strategicJammerGain_eq_zero_of_threshold_le (N : ℕ) (σSq σJSq P Γ pTh : ℝ)
    (hge : pTh * (σJSq * Γ + 1) ≤ P) :
    strategicJammerGain N σSq σJSq P Γ pTh = 0 := by
  simp only [strategicJammerGain, strategicThresholdEqRate]
  rw [fixedThresholdEqRate_def]
  simp [not_lt.mpr hge]

/-- When $0 < p_{\text{th}}$, $0 < P$, and $P < p_{\text{th}}(\sigma_J^2 \Gamma + 1)$, making
$p_{\text{th}}$ strategic forces the legitimate users out of the silent threshold regime and
yields strictly positive jammer gain $0 < E$. -/
theorem strategicJammerGain_pos_of_lt_threshold {N : ℕ} (hN : 0 < N)
    {σSq σJSq P Γ pTh : ℝ} (hσ : 0 < σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ)
    (hpTh : 0 < pTh) (hP : 0 < P) (hlt : P < pTh * (σJSq * Γ + 1)) :
    0 < strategicJammerGain N σSq σJSq P Γ pTh := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr_lt := (subcarrierRate_full_lt_threshold_iff hσ hσJ hΓ hpTh.le hP).mpr hlt
  have hden : 0 < (N : ℝ) * subcarrierRate σSq σJSq pTh 0 :=
    mul_pos hNpos (subcarrierRate_pos hσ hσJ.le hpTh le_rfl)
  simp only [strategicJammerGain, strategicThresholdEqRate, fixedThresholdEqRate_def, hlt,
    ↓reduceIte]
  exact div_pos (by nlinarith) hden

/-- Concrete narrowband IoT parameter instantiation (`main.tex:350, 362, 411, 436`):
with $N = 10$, $p_{\text{th}} = 2$, $\Gamma = 4$, $\sigma^2 = 1$, $\sigma_J^2 = 1$, and $P = 5$
(below the critical threshold $p_{\text{th}}(\sigma_J^2 \Gamma + 1) = 10$), the fixed-threshold
equilibrium is uniquely $(2, (0, \dots, 0))$, the strategic-threshold equilibria are
$(5, (4, \dots, 4), \epsilon)$ for $\epsilon \in [0, 5)$, and the relative strategic gain is
strictly positive. -/
theorem iot_benchmark_instantiation :
    IsFixedThresholdStackelbergEq (N := 10) 1 1 5 4 2 2 (fun _ ↦ 0) ∧
    (∀ ε ∈ Set.Ico (0 : ℝ) 5,
      IsStrategicThresholdStackelbergEq (N := 10) 1 1 5 4 5 (fun _ ↦ 4) ε) ∧
    0 < strategicJammerGain 10 1 1 5 4 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isFixedThresholdStackelbergEq_iff_of_threshold_lt (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)).mpr
      (Or.inl ⟨by norm_num, rfl, rfl⟩)
  · intro ε hε
    exact (isStrategicThresholdStackelbergEq_iff (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num)).mpr ⟨rfl, rfl, hε⟩
  · exact strategicJammerGain_pos_of_lt_threshold (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2003_12034
