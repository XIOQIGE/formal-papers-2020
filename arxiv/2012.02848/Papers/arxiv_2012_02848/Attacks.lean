module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiana Chamon, Shahriar Ferdous, Laszlo
   Kish, "Deterministic Random Number Generator Attack against the Kirchhoff-Law-Johnson-Noise
   Secure Key Exchange Protocol", arXiv:2012.02848, https://arxiv.org/abs/2012.02848, DOI:
   https://doi.org/10.1142/S0219477521500462. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2012_02848.Defs
public import Papers.arxiv_2012_02848.KLJNSecurity

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilateral and Unilateral Deterministic RNG Attacks on KLJN

This module formalizes Section II.A (Bilateral Parameter Knowledge) and Section II.B (Unilateral
Parameter Knowledge) of Chamon, Ferdous, and Kish (`arXiv:2012.02848`, `main.tex:145-167`).

## Main definitions

* `Papers.arxiv_2012_02848.bobCandidateResistance`: Eve's candidate resistance waveform
  $\widehat{R}_{\mathrm{B}}(c, t) = (U_{\mathrm{w}}(t) - U_{c,\mathrm{B}}(t)) / I_{\mathrm{w}}(t)$
  derived from Eq. (3).
* `Papers.arxiv_2012_02848.aliceCandidateResistance`: Eve's candidate resistance waveform
  $\widehat{R}_{\mathrm{A}}(c, t) = (U_{c,\mathrm{A}}(t) - U_{\mathrm{B}}(t)) / I_{\mathrm{w}}(t)
  - R_{\mathrm{B}}$ derived from Eq. (4).
* `Papers.arxiv_2012_02848.unilateralAliceResistance`: Eve's algebraic recovery of
  $R_{\mathrm{A}}$ from $U_{\mathrm{w,eff}}^2$ and $R_{\mathrm{B}}$ via Eqs. (5)–(6).

## Main results

* `Papers.arxiv_2012_02848.bobCandidateResistance_correct` and
  `Papers.arxiv_2012_02848.bobCandidateResistance_wrong_divergent_spikes`: the correct waveform
  for $R_{\mathrm{B}}$ is a flat line while the incorrect waveform diverges as
  $I_{\mathrm{w}} \to 0$ (`main.tex:152,160`).
* `Papers.arxiv_2012_02848.bobCandidateResistance_unlabeled_flat_line_recovery`: flat-line
  recovery of $R_{\mathrm{B}}$ even when Eve does not know which RNG belongs to which resistor.
* `Papers.arxiv_2012_02848.bilateralAttack_recovers_key`: full instantaneous deterministic key
  recovery under bilateral parameter knowledge (Section II.A, `main.tex:150-162`).
* `Papers.arxiv_2012_02848.unilateral_cannot_solve_rA_instantaneously`: rigorous impossibility of
  solving Eq. (4) for $R_{\mathrm{A}}$ from instantaneous wire measurements without Alice's noise.
* `Papers.arxiv_2012_02848.unilateralAttack_recovers_key`: full deterministic key recovery at
  the end of the BEP under unilateral parameter knowledge (Section II.B, `main.tex:164-167`).
* `Papers.arxiv_2012_02848.fig4_attack_witness`: non-degenerate physical witness on `fig4Circuit`
  ($R_{\mathrm{H}} = 100\text{ k}\Omega$, $R_{\mathrm{L}} = 10\text{ k}\Omega$,
  $T_{\mathrm{eff}} = 10^{18}\text{ K}$, $\Delta f_{\mathrm{B}} = 500\text{ Hz}$).
-/

public section

namespace Papers.arxiv_2012_02848

open Filter Topology

/-! ### Candidate Resistance Waveforms (Eqs. (3) and (4)) -/

/-- Eve's candidate resistance waveform for Bob derived from Eq. (3) (,
`main.tex:152,160,166`):
$\widehat{R}_{\mathrm{B}}(c, t) =
\frac{U_{\mathrm{w}}(t) - U_{c,\mathrm{B}}(t)}{I_{\mathrm{w}}(t)}$.
Note that this depends only on wire observables $(U_{\mathrm{w}}, I_{\mathrm{w}})$ and Bob's
compromised RNG outputs $U_{c,\mathrm{B}}$, so it applies identically in both the bilateral and
unilateral attacks. -/
noncomputable def bobCandidateResistance {ι : Type*} (uW iW : ι → ℝ)
    (uB : ResistorChoice → ι → ℝ) (c : ResistorChoice) (t : ι) : ℝ :=
  (uW t - uB c t) / iW t

/-- Eve's candidate resistance waveform for Alice derived from Eq. (4) (,
`main.tex:154`):
$\widehat{R}_{\mathrm{A}}(c, t) = \frac{U_{c,\mathrm{A}}(t) - U_{\mathrm{B}}(t)}{I_{\mathrm{w}}(t)}
- R_{\mathrm{B}}$. -/
noncomputable def aliceCandidateResistance {ι : Type*} (rB : ℝ) (uB iW : ι → ℝ)
    (uA : ResistorChoice → ι → ℝ) (c : ResistorChoice) (t : ι) : ℝ :=
  (uA c t - uB t) / iW t - rB

/-- Explicit formula for Bob's candidate resistance waveform. -/
theorem bobCandidateResistance_eq {ι : Type*} (uW iW : ι → ℝ)
    (uB : ResistorChoice → ι → ℝ) (c : ResistorChoice) (t : ι) :
    bobCandidateResistance uW iW uB c t = (uW t - uB c t) / iW t := by
  rfl

/-- Explicit formula for Alice's candidate resistance waveform. -/
theorem aliceCandidateResistance_eq {ι : Type*} (rB : ℝ) (uB iW : ι → ℝ)
    (uA : ResistorChoice → ι → ℝ) (c : ResistorChoice) (t : ι) :
    aliceCandidateResistance rB uB iW uA c t = (uA c t - uB t) / iW t - rB := by
  rfl

/-- Equivalent Kirchhoff form of Alice's candidate resistance waveform using $U_{\mathrm{w}}(t)$
directly: $\widehat{R}_{\mathrm{A}}(c, t) = \frac{U_{c,\mathrm{A}}(t) - U_{\mathrm{w}}(t)}
{I_{\mathrm{w}}(t)}$ whenever Eq. (3) holds and $I_{\mathrm{w}}(t) \ne 0$. -/
theorem aliceCandidateResistance_eq_from_wireVoltage {ι : Type*} {rB : ℝ}
    {uW uB iW : ι → ℝ} {uA : ResistorChoice → ι → ℝ} {t : ι}
    (huW : uW t = iW t * rB + uB t) (hiW : iW t ≠ 0) (c : ResistorChoice) :
    aliceCandidateResistance rB uB iW uA c t = (uA c t - uW t) / iW t := by
  rw [aliceCandidateResistance_eq, huW]
  field_simp [hiW]
  ring

/-! ### Step 1: Determining $R_{\mathrm{B}}$ via Ohm's Law Eq. (3) (`main.tex:152-162,166`) -/

section BobRecovery

variable {ι : Type*} (p : KLJNCircuit) (a b : ResistorChoice) (G : KLJNNoiseGenerators ι)

/-- **Correct Waveform Flat Line** (`main.tex:152,160`):
for Bob's actual resistor choice `b`, Eve's candidate waveform $\widehat{R}_{\mathrm{B}}(b, t)$
is identically equal to $R_{\mathrm{B}}$ at every instant with $I_{\mathrm{w}}(t) \ne 0$. -/
theorem bobCandidateResistance_correct {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0) :
    bobCandidateResistance
        (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.bob b t = p.resistor b := by
  rw [KLJNCircuit.stateCurrent_eq] at hiW
  rw [bobCandidateResistance_eq, KLJNCircuit.stateVoltage_eq, KLJNCircuit.stateCurrent_eq,
    wireVoltage_sub_bob]
  exact mul_div_cancel_left₀ (p.resistor b) hiW

/-- **Incorrect Waveform Noise Decomposition** (`main.tex:152,160`):
for the opposite resistor choice `b.other`, Eve's candidate waveform equals
$R_{\mathrm{B}} + \frac{U_{b,\mathrm{B}}(t) - U_{\bar{b},\mathrm{B}}(t)}{I_{\mathrm{w}}(t)}$
whenever $I_{\mathrm{w}}(t) \ne 0$. -/
theorem bobCandidateResistance_wrong {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0) :
    bobCandidateResistance
        (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.bob b.other t =
      p.resistor b +
        (G.bob b t - G.bob b.other t) / p.stateCurrent a b (G.alice a t) (G.bob b t) := by
  rw [KLJNCircuit.stateCurrent_eq] at hiW
  rw [bobCandidateResistance_eq, KLJNCircuit.stateVoltage_eq, KLJNCircuit.stateCurrent_eq,
    wireVoltage_eq_bob]
  field_simp [hiW]
  ring

/-- **Divergent Spikes of the Incorrect Bob Waveform** (`main.tex:152,160`):
along any filter `l` where $|I_{\mathrm{w}}(t)| \to 0$ with $I_{\mathrm{w}}(t) \ne 0$ while
$|U_{b,\mathrm{B}}(t) - U_{\bar{b},\mathrm{B}}(t)|$ stays bounded below by $\delta > 0$,
the magnitude $|\widehat{R}_{\mathrm{B}}(\bar{b}, t)|$ diverges to $+\infty$. -/
theorem bobCandidateResistance_wrong_divergent_spikes {l : Filter ι}
    (hI_zero : Tendsto (fun t ↦ |p.stateCurrent a b (G.alice a t) (G.bob b t)|) l (𝓝 0))
    (hI_ne : ∀ᶠ t in l, p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᶠ t in l, δ ≤ |G.bob b t - G.bob b.other t|) :
    Tendsto
      (fun t ↦ |bobCandidateResistance
        (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.bob b.other t|) l atTop := by
  rw [tendsto_atTop]
  intro M
  have hpos : 0 < max (M + |p.resistor b|) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hε : 0 < δ / max (M + |p.resistor b|) 1 := div_pos hδ hpos
  have hsmall : ∀ᶠ t in l, |p.stateCurrent a b (G.alice a t) (G.bob b t)| <
      δ / max (M + |p.resistor b|) 1 :=
    hI_zero.eventually (gt_mem_nhds hε)
  filter_upwards [hI_ne, hsep, hsmall] with t ht_ne ht_sep ht_small
  rw [bobCandidateResistance_wrong p a b G ht_ne]
  have hI_pos : 0 < |p.stateCurrent a b (G.alice a t) (G.bob b t)| := abs_pos.mpr ht_ne
  have hdiv :
      max (M + |p.resistor b|) 1 ≤
        |G.bob b t - G.bob b.other t| / |p.stateCurrent a b (G.alice a t) (G.bob b t)| := by
    rw [le_div_iff₀ hI_pos]
    have h1 : max (M + |p.resistor b|) 1 *
        |p.stateCurrent a b (G.alice a t) (G.bob b t)| < δ := by
      have := mul_lt_mul_of_pos_left ht_small hpos
      rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at this
    exact le_of_lt (lt_of_lt_of_le h1 ht_sep)
  have htri :
      |G.bob b t - G.bob b.other t| / |p.stateCurrent a b (G.alice a t) (G.bob b t)| -
          |p.resistor b| ≤
        |p.resistor b +
          (G.bob b t - G.bob b.other t) / p.stateCurrent a b (G.alice a t) (G.bob b t)| := by
    rw [← abs_div]
    have h := abs_sub_abs_le_abs_sub
      ((G.bob b t - G.bob b.other t) / p.stateCurrent a b (G.alice a t) (G.bob b t))
      (-p.resistor b)
    simpa [sub_neg_eq_add, add_comm, abs_neg] using h
  have hM : M + |p.resistor b| ≤ max (M + |p.resistor b|) 1 := le_max_left _ _
  linarith

/-- **Exact Accidental Ratio Coincidence Condition for Bob** (`main.tex:170`):
when $I_{\mathrm{w}}(t) \ne 0$, the incorrect candidate waveform equals the opposite resistor
value $R_{\bar{b}}$ if and only if
$U_{b,\mathrm{B}}(t) - U_{\bar{b},\mathrm{B}}(t) = I_{\mathrm{w}}(t)(R_{\bar{b}} - R_b)$. -/
theorem bobCandidateResistance_wrong_eq_expected_iff {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0) :
    bobCandidateResistance
        (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.bob b.other t = p.resistor b.other ↔
      G.bob b t - G.bob b.other t =
        p.stateCurrent a b (G.alice a t) (G.bob b t) * (p.resistor b.other - p.resistor b) := by
  rw [bobCandidateResistance_wrong p a b G hiW]
  constructor
  · intro h
    have h1 : (G.bob b t - G.bob b.other t) / p.stateCurrent a b (G.alice a t) (G.bob b t) =
        p.resistor b.other - p.resistor b := by linarith
    rw [mul_comm]
    exact (div_eq_iff hiW).mp h1
  · intro h
    rw [mul_comm] at h
    have h1 : (G.bob b t - G.bob b.other t) / p.stateCurrent a b (G.alice a t) (G.bob b t) =
        p.resistor b.other - p.resistor b := (div_eq_iff hiW).mpr h
    linarith

/-- **Labeled Step 1 — Unique Recovery of Bob's Resistor** (`main.tex:152,166`):
at any instant `t` with $I_{\mathrm{w}}(t) \ne 0$ and no accidental voltage-to-current ratio
coincidence, Bob's true choice `b` is the unique candidate `c` satisfying
$\widehat{R}_{\mathrm{B}}(c, t) = R_c$. -/
theorem bobCandidateResistance_eq_expected_iff {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0)
    (hnoCoinc : G.bob b t - G.bob b.other t ≠
      p.stateCurrent a b (G.alice a t) (G.bob b t) * (p.resistor b.other - p.resistor b))
    (c : ResistorChoice) :
    bobCandidateResistance
        (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.bob c t = p.resistor c ↔ c = b := by
  constructor
  · intro hc
    rcases b.eq_or_eq_other c with rfl | rfl
    · rfl
    · exact absurd ((bobCandidateResistance_wrong_eq_expected_iff p a b G hiW).mp hc) hnoCoinc
  · intro hcb
    rw [hcb]
    exact bobCandidateResistance_correct p a b G hiW

/-- **Unlabeled Step 1 — Flat-Line Recovery of Bob's Resistor** (`main.tex:152,170,206`):
even if Eve does not know which of Bob's two RNG waveforms corresponds to $R_{\mathrm{H}}$ and
which to $R_{\mathrm{L}}$ (modeled by an unknown permutation `π : ResistorChoice ≃ ResistorChoice`
of Bob's noise labels), as soon as there exist two nonzero-current instants `t₁, t₂` where the
incorrect waveform takes distinct values, uniquely one candidate waveform is constant on the
nonzero-current set, and its constant value equals $R_{\mathrm{B}}$ (uniquely determining `b`). -/
theorem bobCandidateResistance_unlabeled_flat_line_recovery
    (π : ResistorChoice ≃ ResistorChoice)
    {t₁ t₂ : ι}
    (hiW₁ : p.stateCurrent a b (G.alice a t₁) (G.bob b t₁) ≠ 0)
    (hiW₂ : p.stateCurrent a b (G.alice a t₂) (G.bob b t₂) ≠ 0)
    (hnonconst :
      (G.bob b t₁ - G.bob b.other t₁) / p.stateCurrent a b (G.alice a t₁) (G.bob b t₁) ≠
        (G.bob b t₂ - G.bob b.other t₂) / p.stateCurrent a b (G.alice a t₂) (G.bob b t₂)) :
    let uW := fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s)
    let iW := fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s)
    let uObs := fun k s ↦ G.bob (π k) s
    (∀ k : ResistorChoice,
      (∃ R : ℝ, ∀ t : ι, iW t ≠ 0 → bobCandidateResistance uW iW uObs k t = R) ↔
        k = π.symm b) ∧
    (∀ t : ι, iW t ≠ 0 → bobCandidateResistance uW iW uObs (π.symm b) t = p.resistor b) := by
  dsimp only
  refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨R, hR⟩
    by_contra hk
    have hπk : π k ≠ b := fun h ↦ hk (π.symm_apply_eq.mpr h.symm).symm
    have hπk_other : π k = b.other := b.eq_other_of_ne hπk
    have h1 := hR t₁ hiW₁
    have h2 := hR t₂ hiW₂
    have heq :
        bobCandidateResistance
            (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
            (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
            (fun j s ↦ G.bob (π j) s) k t₁ =
          bobCandidateResistance
            (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
            (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
            (fun j s ↦ G.bob (π j) s) k t₂ := h1.trans h2.symm
    have hw1 :
        bobCandidateResistance
            (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
            (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
            (fun j s ↦ G.bob (π j) s) k t₁ =
          p.resistor b +
            (G.bob b t₁ - G.bob b.other t₁) /
              p.stateCurrent a b (G.alice a t₁) (G.bob b t₁) := by
      have := bobCandidateResistance_wrong p a b G hiW₁
      simpa only [bobCandidateResistance_eq, hπk_other] using this
    have hw2 :
        bobCandidateResistance
            (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
            (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
            (fun j s ↦ G.bob (π j) s) k t₂ =
          p.resistor b +
            (G.bob b t₂ - G.bob b.other t₂) /
              p.stateCurrent a b (G.alice a t₂) (G.bob b t₂) := by
      have := bobCandidateResistance_wrong p a b G hiW₂
      simpa only [bobCandidateResistance_eq, hπk_other] using this
    rw [hw1, hw2] at heq
    exact hnonconst (add_left_cancel heq)
  · rintro rfl
    refine ⟨p.resistor b, fun t ht ↦ ?_⟩
    have := bobCandidateResistance_correct p a b G ht
    simpa only [bobCandidateResistance_eq, Equiv.apply_symm_apply] using this
  · intro t ht
    have := bobCandidateResistance_correct p a b G ht
    simpa only [bobCandidateResistance_eq, Equiv.apply_symm_apply] using this

/-- **Instantaneous Indistinguishability under Identical Active Noises** (`main.tex:192`):
whenever $U_{\mathrm{A}}(t) = U_{\mathrm{B}}(t)$ at time `t`, the wire current vanishes
($I_{\mathrm{w}}(t) = 0$) and $U_{\mathrm{w}}(t) = U_{\mathrm{B}}(t) = U_{\mathrm{A}}(t)$,
so the wire observables `(Uw t, Iw t)` are identical across all four resistor states `(a', b')`. -/
theorem wireObservables_indistinguishable_of_equal_noises (u : ℝ)
    (a₁ b₁ a₂ b₂ : ResistorChoice) :
    p.stateCurrent a₁ b₁ u u = 0 ∧
      p.stateVoltage a₁ b₁ u u = u ∧
      p.stateCurrent a₁ b₁ u u = p.stateCurrent a₂ b₂ u u ∧
      p.stateVoltage a₁ b₁ u u = p.stateVoltage a₂ b₂ u u := by
  have hI : ∀ x y : ResistorChoice, p.stateCurrent x y u u = 0 := by
    intro x y
    rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq, sub_self, zero_div]
  have hU : ∀ x y : ResistorChoice, p.stateVoltage x y u u = u := by
    intro x y
    rw [KLJNCircuit.stateVoltage_eq, wireVoltage_eq_bob, ← KLJNCircuit.stateCurrent_eq,
      hI x y, zero_mul, zero_add]
  exact ⟨hI a₁ b₁, hU a₁ b₁, (hI a₁ b₁).trans (hI a₂ b₂).symm, (hU a₁ b₁).trans (hU a₂ b₂).symm⟩

end BobRecovery

/-! ### Step 2 (Bilateral): Determining $R_{\mathrm{A}}$ via Eq. (4) (`main.tex:150-162`) -/

section BilateralAttack

variable {ι : Type*} (p : KLJNCircuit) (a b : ResistorChoice) (G : KLJNNoiseGenerators ι)

/-- **Correct Alice Waveform Flat Line** (`main.tex:154`):
given Bob's true choice `b` and $I_{\mathrm{w}}(t) \ne 0$, Alice's candidate waveform
$\widehat{R}_{\mathrm{A}}(a, t)$ derived from Eq. (4) equals $R_{\mathrm{A}}$. -/
theorem aliceCandidateResistance_correct {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0) :
    aliceCandidateResistance (p.resistor b) (G.bob b)
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.alice a t = p.resistor a := by
  have hsum : p.resistor a + p.resistor b ≠ 0 := p.resistor_add_ne_zero a b
  have hdiff : G.alice a t - G.bob b t ≠ 0 := by
    intro h0
    apply hiW
    rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq, h0, zero_div]
  rw [aliceCandidateResistance_eq, KLJNCircuit.stateCurrent_eq, wireCurrent_eq]
  field_simp [hsum, hdiff]
  ring

/-- **Incorrect Alice Waveform Decomposition**:
for the opposite choice `a.other`, $\widehat{R}_{\mathrm{A}}(\bar{a}, t) = R_{\mathrm{A}} +
\frac{U_{\bar{a},\mathrm{A}}(t) - U_{a,\mathrm{A}}(t)}{I_{\mathrm{w}}(t)}$ whenever
$I_{\mathrm{w}}(t) \ne 0$. -/
theorem aliceCandidateResistance_wrong {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0) :
    aliceCandidateResistance (p.resistor b) (G.bob b)
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.alice a.other t =
      p.resistor a +
        (G.alice a.other t - G.alice a t) / p.stateCurrent a b (G.alice a t) (G.bob b t) := by
  have hsum : p.resistor a + p.resistor b ≠ 0 := p.resistor_add_ne_zero a b
  have hmul : p.stateCurrent a b (G.alice a t) (G.bob b t) * (p.resistor a + p.resistor b) =
      G.alice a t - G.bob b t := by
    rw [KLJNCircuit.stateCurrent_eq]
    exact wireCurrent_mul_add hsum _ _
  rw [aliceCandidateResistance_eq]
  field_simp [hiW]
  linarith

/-- **Exact Accidental Ratio Coincidence Condition for Alice** (`main.tex:170`):
when $I_{\mathrm{w}}(t) \ne 0$, Alice's incorrect candidate waveform equals $R_{\bar{a}}$ if and
only if $U_{\bar{a},\mathrm{A}}(t) - U_{a,\mathrm{A}}(t) =
I_{\mathrm{w}}(t)(R_{\bar{a}} - R_a)$. -/
theorem aliceCandidateResistance_wrong_eq_expected_iff {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0) :
    aliceCandidateResistance (p.resistor b) (G.bob b)
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.alice a.other t = p.resistor a.other ↔
      G.alice a.other t - G.alice a t =
        p.stateCurrent a b (G.alice a t) (G.bob b t) * (p.resistor a.other - p.resistor a) := by
  rw [aliceCandidateResistance_wrong p a b G hiW]
  constructor
  · intro h
    have h1 : (G.alice a.other t - G.alice a t) /
        p.stateCurrent a b (G.alice a t) (G.bob b t) =
        p.resistor a.other - p.resistor a := by linarith
    rw [mul_comm]
    exact (div_eq_iff hiW).mp h1
  · intro h
    rw [mul_comm] at h
    have h1 : (G.alice a.other t - G.alice a t) /
        p.stateCurrent a b (G.alice a t) (G.bob b t) =
        p.resistor a.other - p.resistor a := (div_eq_iff hiW).mpr h
    linarith

/-- **Labeled Step 2 — Unique Recovery of Alice's Resistor** (`main.tex:154`):
once Bob's choice `b` is known, at any instant `t` with $I_{\mathrm{w}}(t) \ne 0$ and no
accidental ratio coincidence for Alice, Alice's true choice `a` is the unique candidate `c`
satisfying $\widehat{R}_{\mathrm{A}}(c, t) = R_c$. -/
theorem aliceCandidateResistance_eq_expected_iff {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0)
    (hnoCoincA : G.alice a.other t - G.alice a t ≠
      p.stateCurrent a b (G.alice a t) (G.bob b t) * (p.resistor a.other - p.resistor a))
    (c : ResistorChoice) :
    aliceCandidateResistance (p.resistor b) (G.bob b)
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.alice c t = p.resistor c ↔ c = a := by
  constructor
  · intro hc
    rcases a.eq_or_eq_other c with rfl | rfl
    · rfl
    · exact absurd ((aliceCandidateResistance_wrong_eq_expected_iff p a b G hiW).mp hc) hnoCoincA
  · intro hca
    rw [hca]
    exact aliceCandidateResistance_correct p a b G hiW

/-- **Bilateral Parameter Knowledge Attack Theorem** (Section II.A, `main.tex:150-162`):
when Eve knows all four RNG noise waveforms $U_{\mathrm{H,A}}, U_{\mathrm{L,A}},
U_{\mathrm{H,B}}, U_{\mathrm{L,B}}$ and measures the wire observables $(U_{\mathrm{w}}(t),
I_{\mathrm{w}}(t))$ at a single non-degenerate instant `t` (requiring no BEP averaging),
applying Eq. (3) to determine $R_{\mathrm{B}}$ followed by Eq. (4) to determine $R_{\mathrm{A}}$
uniquely recovers the exact resistor pair `(a, b)`. -/
theorem bilateralAttack_recovers_key {t : ι}
    (hiW : p.stateCurrent a b (G.alice a t) (G.bob b t) ≠ 0)
    (hnoCoincB : G.bob b t - G.bob b.other t ≠
      p.stateCurrent a b (G.alice a t) (G.bob b t) * (p.resistor b.other - p.resistor b))
    (hnoCoincA : G.alice a.other t - G.alice a t ≠
      p.stateCurrent a b (G.alice a t) (G.bob b t) * (p.resistor a.other - p.resistor a)) :
    let uW := fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s)
    let iW := fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s)
    ∀ a' b' : ResistorChoice,
      (bobCandidateResistance uW iW G.bob b' t = p.resistor b' ∧
        aliceCandidateResistance (p.resistor b') (G.bob b') iW G.alice a' t = p.resistor a') ↔
      a' = a ∧ b' = b := by
  dsimp only
  intro a' b'
  constructor
  · rintro ⟨hb', ha'⟩
    have hbeq : b' = b :=
      (bobCandidateResistance_eq_expected_iff p a b G hiW hnoCoincB b').mp hb'
    rw [hbeq] at ha'
    have haeq : a' = a :=
      (aliceCandidateResistance_eq_expected_iff p a b G hiW hnoCoincA a').mp ha'
    exact ⟨haeq, hbeq⟩
  · rintro ⟨haeq, hbeq⟩
    rw [haeq, hbeq]
    exact ⟨bobCandidateResistance_correct p a b G hiW,
      aliceCandidateResistance_correct p a b G hiW⟩

/-- **Multi-Sample Bilateral Attack Recovery** (Section II.A, `main.tex:150-162`):
over any sample set `S : Set ι` containing at least one non-degenerate instant `tB ∈ S` for Bob
and one non-degenerate instant `tA ∈ S` for Alice, `(a, b)` is the unique resistor pair whose
candidate waveforms remain flat at `(R_{a'}, R_{b'})` at all nonzero-current instants in `S`. -/
theorem bilateralAttack_recovers_key_over_set {S : Set ι} {tB tA : ι}
    (htB : tB ∈ S) (htA : tA ∈ S)
    (hiWB : p.stateCurrent a b (G.alice a tB) (G.bob b tB) ≠ 0)
    (hiWA : p.stateCurrent a b (G.alice a tA) (G.bob b tA) ≠ 0)
    (hnoCoincB : G.bob b tB - G.bob b.other tB ≠
      p.stateCurrent a b (G.alice a tB) (G.bob b tB) * (p.resistor b.other - p.resistor b))
    (hnoCoincA : G.alice a.other tA - G.alice a tA ≠
      p.stateCurrent a b (G.alice a tA) (G.bob b tA) * (p.resistor a.other - p.resistor a)) :
    let uW := fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s)
    let iW := fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s)
    ∀ a' b' : ResistorChoice,
      (∀ t ∈ S, iW t ≠ 0 →
        bobCandidateResistance uW iW G.bob b' t = p.resistor b' ∧
        aliceCandidateResistance (p.resistor b') (G.bob b') iW G.alice a' t = p.resistor a') ↔
      a' = a ∧ b' = b := by
  dsimp only
  intro a' b'
  constructor
  · intro hall
    have hb' : bobCandidateResistance
        (fun s ↦ p.stateVoltage a b (G.alice a s) (G.bob b s))
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.bob b' tB = p.resistor b' := (hall tB htB hiWB).1
    have hbeq : b' = b :=
      (bobCandidateResistance_eq_expected_iff p a b G hiWB hnoCoincB b').mp hb'
    have ha' : aliceCandidateResistance (p.resistor b) (G.bob b)
        (fun s ↦ p.stateCurrent a b (G.alice a s) (G.bob b s))
        G.alice a' tA = p.resistor a' := by
      have := (hall tA htA hiWA).2
      rwa [hbeq] at this
    have haeq : a' = a :=
      (aliceCandidateResistance_eq_expected_iff p a b G hiWA hnoCoincA a').mp ha'
    exact ⟨haeq, hbeq⟩
  · rintro ⟨haeq, hbeq⟩ t _ hiW
    rw [haeq, hbeq]
    exact ⟨bobCandidateResistance_correct p a b G hiW,
      aliceCandidateResistance_correct p a b G hiW⟩

end BilateralAttack

/-! ### Section II.B: Unilateral Parameter Knowledge Attack (`main.tex:164-167`) -/

/-- Algebraic formula for Alice's resistance in the unilateral attack (`main.tex:166`):
given the BEP mean-square wire voltage `uSq` and Bob's resistance `rB`, Eve computes
$R_{\mathrm{P}} = U_{\mathrm{w,eff}}^2 / (4 k T_{\mathrm{eff}} \Delta f_{\mathrm{B}})$
from Eq. (5) and then $R_{\mathrm{A}} = R_{\mathrm{P}} R_{\mathrm{B}} /
(R_{\mathrm{B}} - R_{\mathrm{P}})$ from Eq. (6). -/
noncomputable def unilateralAliceResistance (p : KLJNCircuit) (uSq rB : ℝ) : ℝ :=
  let rP := uSq / (4 * p.boltzmann * p.tempEff * p.bandwidth)
  (rP * rB) / (rB - rP)

/-- Explicit formula for `unilateralAliceResistance`. -/
theorem unilateralAliceResistance_eq (p : KLJNCircuit) (uSq rB : ℝ) :
    unilateralAliceResistance p uSq rB =
      let rP := uSq / (4 * p.boltzmann * p.tempEff * p.bandwidth)
      (rP * rB) / (rB - rP) := by
  rfl

/-- Evaluating `unilateralAliceResistance` on the true BEP mean-square wire voltage and Bob's
resistance recovers Alice's resistance $R_{\mathrm{A}}$ identically. -/
theorem unilateralAliceResistance_correct (p : KLJNCircuit) (a b : ResistorChoice) :
    unilateralAliceResistance p (p.stateMeanSquareVoltage a b) (p.resistor b) =
      p.resistor a := by
  rw [unilateralAliceResistance_eq]
  exact (bob_recovers_alice_resistance_from_meanSquareVoltage p a b).2

/-- **Impossibility of Instantaneous Eq. (4) Recovery without Alice's RNG** (`main.tex:166`):
given Bob's resistor `b`, Bob's noise waveform `uB`, and ANY observed wire current `iW` with
consistent wire voltage `uW t = iW t * R_B + uB t`, BOTH choices `a' = .low` and `a' = .high`
for Alice admit a unique Alice noise waveform `uA'` that reproduces `(uW, iW)` identically at
every instant `t`. Hence Eve cannot solve Eq. (4) for $R_{\mathrm{A}}$ from instantaneous
wire measurements without knowing Alice's generator voltages. -/
theorem unilateral_cannot_solve_rA_instantaneously {ι : Type*} (p : KLJNCircuit)
    (b : ResistorChoice) (uB iW uW : ι → ℝ)
    (hUw : ∀ t, uW t = iW t * p.resistor b + uB t) (a' : ResistorChoice) :
    ∃! uA' : ι → ℝ, ∀ t : ι,
      p.stateCurrent a' b (uA' t) (uB t) = iW t ∧
      p.stateVoltage a' b (uA' t) (uB t) = uW t := by
  have hsum : p.resistor a' + p.resistor b ≠ 0 := p.resistor_add_ne_zero a' b
  refine ⟨fun t ↦ uB t + iW t * (p.resistor a' + p.resistor b), ?_, ?_⟩
  · intro t
    have hI : p.stateCurrent a' b (uB t + iW t * (p.resistor a' + p.resistor b)) (uB t) = iW t := by
      rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq, add_sub_cancel_left]
      exact mul_div_cancel_right₀ (iW t) hsum
    refine ⟨hI, ?_⟩
    rw [KLJNCircuit.stateVoltage_eq, wireVoltage_eq_bob, ← KLJNCircuit.stateCurrent_eq, hI, hUw t]
  · intro uA' huA'
    ext t
    have hI := (huA' t).1
    have hmul : iW t * (p.resistor a' + p.resistor b) = uA' t - uB t := by
      rw [← hI, KLJNCircuit.stateCurrent_eq]
      exact wireCurrent_mul_add hsum (uA' t) (uB t)
    linarith

/-- **Unilateral Parameter Knowledge Attack Theorem** (Section II.B, `main.tex:164-167`):
when Eve knows only Bob's RNG noise waveforms `uB` (with no knowledge of Alice's noise `uA`),
using an instantaneous non-degenerate wire measurement `(uW t, iW t)` to determine $R_{\mathrm{B}}$
via Eq. (3) and the BEP mean-square wire voltage $U_{\mathrm{w,eff}}^2$ to compute $R_{\mathrm{P}}$
via Eq. (5) and $R_{\mathrm{A}}$ via Eq. (6) uniquely recovers the exact resistor pair `(a, b)`.
In particular, Eve acquires the exact same information as Bob at the end of the BEP. -/
theorem unilateralAttack_recovers_key {ι : Type*} (p : KLJNCircuit)
    (a b : ResistorChoice) (uA : ι → ℝ) (uB : ResistorChoice → ι → ℝ) {t : ι}
    (hiW : p.stateCurrent a b (uA t) (uB b t) ≠ 0)
    (hnoCoincB : uB b t - uB b.other t ≠
      p.stateCurrent a b (uA t) (uB b t) * (p.resistor b.other - p.resistor b)) :
    let uW := fun s ↦ p.stateVoltage a b (uA s) (uB b s)
    let iW := fun s ↦ p.stateCurrent a b (uA s) (uB b s)
    let uSq := p.stateMeanSquareVoltage a b
    ∀ a' b' : ResistorChoice,
      (bobCandidateResistance uW iW uB b' t = p.resistor b' ∧
        unilateralAliceResistance p uSq (p.resistor b') = p.resistor a') ↔
      a' = a ∧ b' = b := by
  dsimp only
  intro a' b'
  let G : KLJNNoiseGenerators ι := ⟨fun _ ↦ uA, uB⟩
  constructor
  · rintro ⟨hb', ha'⟩
    have hbeq : b' = b :=
      (bobCandidateResistance_eq_expected_iff p a b G hiW hnoCoincB b').mp hb'
    rw [hbeq, unilateralAliceResistance_correct p a b, p.resistor_eq_iff] at ha'
    exact ⟨ha'.symm, hbeq⟩
  · rintro ⟨haeq, hbeq⟩
    rw [haeq, hbeq]
    exact ⟨bobCandidateResistance_correct p a b G hiW,
      unilateralAliceResistance_correct p a b⟩

/-! ### Non-Degenerate Physical Witness on Fig. 4 Circuit (`main.tex:154,160`) -/

/-- Concrete noise waveforms on `fig4Circuit` for a secure `LH` exchange (Alice chooses
$R_{\mathrm{L}} = 10\text{ k}\Omega$, Bob chooses $R_{\mathrm{H}} = 100\text{ k}\Omega$ as in
Fig. 4, `main.tex:154,160`). -/
def fig4WitnessNoise : KLJNNoiseGenerators ℕ where
  alice
    | .low, t => (t : ℝ) + 12
    | .high, t => 2 * (t : ℝ) + 5
  bob
    | .low, t => 3 * (t : ℝ) + 7
    | .high, t => (t : ℝ) + 1

/-- **Joint Non-Vacuity Witness on Fig. 4 Parameters** (`main.tex:154,160`):
for the physical Fig. 4 circuit ($R_{\mathrm{L}} = 10\text{ k}\Omega$,
$R_{\mathrm{H}} = 100\text{ k}\Omega$, $T_{\mathrm{eff}} = 10^{18}\text{ K}$,
$\Delta f_{\mathrm{B}} = 500\text{ Hz}$) in the secure `LH` state (`a = .low`, `b = .high`),
all hypotheses of both `bilateralAttack_recovers_key` and `unilateralAttack_recovers_key` hold
simultaneously at `t = 0`, and both attacks uniquely recover `(.low, .high)`. -/
theorem fig4_attack_witness :
    IsSecureState .low .high ∧
    fig4Circuit.stateCurrent .low .high
      (fig4WitnessNoise.alice .low 0) (fig4WitnessNoise.bob .high 0) ≠ 0 ∧
    (fig4WitnessNoise.bob .high 0 - fig4WitnessNoise.bob .low 0 ≠
      fig4Circuit.stateCurrent .low .high
        (fig4WitnessNoise.alice .low 0) (fig4WitnessNoise.bob .high 0) *
        (fig4Circuit.resistor .low - fig4Circuit.resistor .high)) ∧
    (fig4WitnessNoise.alice .high 0 - fig4WitnessNoise.alice .low 0 ≠
      fig4Circuit.stateCurrent .low .high
        (fig4WitnessNoise.alice .low 0) (fig4WitnessNoise.bob .high 0) *
        (fig4Circuit.resistor .high - fig4Circuit.resistor .low)) ∧
    bobCandidateResistance
        (fun s ↦ fig4Circuit.stateVoltage .low .high
          (fig4WitnessNoise.alice .low s) (fig4WitnessNoise.bob .high s))
        (fun s ↦ fig4Circuit.stateCurrent .low .high
          (fig4WitnessNoise.alice .low s) (fig4WitnessNoise.bob .high s))
        fig4WitnessNoise.bob .high 0 = 100000 ∧
    aliceCandidateResistance (fig4Circuit.resistor .high) (fig4WitnessNoise.bob .high)
        (fun s ↦ fig4Circuit.stateCurrent .low .high
          (fig4WitnessNoise.alice .low s) (fig4WitnessNoise.bob .high s))
        fig4WitnessNoise.alice .low 0 = 10000 ∧
    unilateralAliceResistance fig4Circuit
        (fig4Circuit.stateMeanSquareVoltage .low .high)
        (fig4Circuit.resistor .high) = 10000 := by
  have hiW : fig4Circuit.stateCurrent .low .high
      (fig4WitnessNoise.alice .low 0) (fig4WitnessNoise.bob .high 0) ≠ 0 := by
    rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq, KLJNCircuit.resistor_low,
      KLJNCircuit.resistor_high, fig4Circuit_rLow, fig4Circuit_rHigh]
    simp only [fig4WitnessNoise, Nat.cast_zero]
    norm_num
  refine ⟨isSecureState_low_high, hiW, ?_, ?_, ?_, ?_, ?_⟩
  · rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq, KLJNCircuit.resistor_low,
      KLJNCircuit.resistor_high, fig4Circuit_rLow, fig4Circuit_rHigh]
    simp only [fig4WitnessNoise, Nat.cast_zero]
    norm_num
  · rw [KLJNCircuit.stateCurrent_eq, wireCurrent_eq, KLJNCircuit.resistor_low,
      KLJNCircuit.resistor_high, fig4Circuit_rLow, fig4Circuit_rHigh]
    simp only [fig4WitnessNoise, Nat.cast_zero]
    norm_num
  · rw [bobCandidateResistance_correct fig4Circuit .low .high fig4WitnessNoise hiW,
      KLJNCircuit.resistor_high, fig4Circuit_rHigh]
  · rw [aliceCandidateResistance_correct fig4Circuit .low .high fig4WitnessNoise hiW,
      KLJNCircuit.resistor_low, fig4Circuit_rLow]
  · rw [unilateralAliceResistance_correct fig4Circuit .low .high,
      KLJNCircuit.resistor_low, fig4Circuit_rLow]

end Papers.arxiv_2012_02848
