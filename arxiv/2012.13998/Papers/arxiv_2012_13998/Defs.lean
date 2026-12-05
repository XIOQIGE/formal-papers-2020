module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Argentieri, "Diophantine sets in
   general are Cantor sets", arXiv:2012.13998v1, https://arxiv.org/abs/2012.13998. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Perfect

import Mathlib.Topology.Order.Real

/-!
# Definitions, Topological Preliminaries, and Continued-Fraction Identities

This module establishes the foundational definitions of Diophantine sets, Diophantine exponents,
continued-fraction complete quotients, convergent Diophantine constants, isolated and accumulation
points, and Cantor sets in $\mathbb{R}$, together with compactness and total disconnectedness of
$D_{\gamma, \tau}$ and the fundamental continued-fraction identities.

## Main declarations

- `Papers.arxiv_2012_13998.diophantineSet`: the $(\gamma, \tau)$-Diophantine set
  $D_{\gamma, \tau} \subseteq (0, 1)$.
- `Papers.arxiv_2012_13998.diophantineSetReal`, `Papers.arxiv_2012_13998.diophantineSetTau`,
  `Papers.arxiv_2012_13998.diophantineNumbers`: the real Diophantine set
  $D^{\mathbb{R}}_{\gamma, \tau}$, the union $D_\tau = \bigcup_{\gamma > 0} D_{\gamma, \tau}$,
  and the set $D = \bigcup_{\tau \ge 1} D_\tau$ of Diophantine numbers in $(0, 1)$.
- `Papers.arxiv_2012_13998.gammaVal`, `Papers.arxiv_2012_13998.tauVal`,
  `Papers.arxiv_2012_13998.exactDiophantineSet`: the optimal Diophantine constant
  $\gamma(\alpha, \tau)$, the critical exponent $\tau(\alpha)$, and the exact-exponent locus
  $\mathcal{D}_\tau$.
- `Papers.arxiv_2012_13998.partialQuotient`, `Papers.arxiv_2012_13998.completeQuotient`,
  `Papers.arxiv_2012_13998.gammaConv`, `Papers.arxiv_2012_13998.gammaEven`,
  `Papers.arxiv_2012_13998.gammaOdd`: regular continued-fraction partial quotients $a_n$,
  complete quotients $\alpha_n$, and convergent constants $\gamma_n(\alpha, \tau)$,
  $\gamma_-(\alpha, \tau)$, $\gamma_+(\alpha, \tau)$.
- `Papers.arxiv_2012_13998.isolatedPoints`, `Papers.arxiv_2012_13998.accumPoints`,
  `Papers.arxiv_2012_13998.IsCantorSet`, `Papers.arxiv_2012_13998.isolatedType1`,
  `Papers.arxiv_2012_13998.isolatedType2`, `Papers.arxiv_2012_13998.isolatedType3`:
  isolated points $\mathcal{I}(E)$, accumulation points $\mathcal{A}(E)$, Cantor sets in
  $\mathbb{R}$, and the three-type partition of $\mathcal{I}(D_{\gamma, \tau})$.
- `Papers.arxiv_2012_13998.isCompact_diophantineSet`,
  `Papers.arxiv_2012_13998.totallyDisconnectedSpace_diophantineSet`: compactness and total
  disconnectedness of $D_{\gamma, \tau}$.
- `Papers.arxiv_2012_13998.mem_diophantineSet_one_sub_iff`,
  `Papers.arxiv_2012_13998.diophantineSetReal_eq_iUnion_add_intCast`,
  `Papers.arxiv_2012_13998.gammaConv_eq_rpow_div`,
  `Papers.arxiv_2012_13998.inv_gammaConv_eq`,
  `Papers.arxiv_2012_13998.gammaVal_eq_iInf_gammaConv`,
  `Papers.arxiv_2012_13998.gammaConv_zero`: Remarks (a), (d), (e), (f), and (l).

## Source correspondence

- `main.tex` (Section 1, lines 591–592):
  `isCompact_diophantineSet`, `totallyDisconnectedSpace_diophantineSet`.
- `main.tex` (Section 2.1, lines 606–640):
  `isolatedPoints`, `accumPoints`, `IsCantorSet`, `diophantineSet`, `diophantineSetReal`,
  `diophantineSetTau`, `diophantineNumbers`, `gammaVal`, `tauVal`, `partialQuotient`,
  `completeQuotient`, `gammaConv`, `gammaEven`, `gammaOdd`, `exactDiophantineSet`,
  `isolatedType1`, `isolatedType2`, `isolatedType3`, `isolatedType1Tau`, `isolatedType2Tau`,
  `isolatedType3Tau`.
- `main.tex` (Section 2.2, Remarks (a), (d), (e) Eq. (1),
  (f), (l)): `mem_diophantineSet_one_sub_iff`, `diophantineSetReal_eq_iUnion_add_intCast`,
  `gammaConv_eq_rpow_div`, `inv_gammaConv_eq`, `gammaVal_eq_iInf_gammaConv`, `gammaConv_zero`.

## Formalization notes

- In Section 2.1 (lines 634–635), $\mathcal{I}^1_{\gamma, \tau}$ and $\mathcal{I}^2_{\gamma, \tau}$
  are written with $\gamma_n(\alpha, \tau) = \gamma(\alpha, \tau)$ without intersecting with
  $\mathcal{I}(D_{\gamma, \tau})$ or equating to $\gamma$. In `README.md` (`## Formalization
  Notes`),
  we record counterexamples ($\alpha = (\sqrt{5} - 1)/2$ for Remark (i) and $\alpha = \sqrt{2} - 1$
  for Corollary 1) and define `isolatedType1`, `isolatedType2`, `isolatedType3` as the three-way
  partition of $\mathcal{I}(D_{\gamma, \tau})$ by equality $\gamma_n(\alpha, \tau) = \gamma$.
- In Section 2.2, Remark (l) (line 662), $\gamma_0(\alpha, \tau) = \{\alpha\}$ holds under the
  convergent-error formula $q_0^\tau |q_0 \alpha - p_0| = |\alpha - \lfloor \alpha \rfloor|$, while
  under $q_0^\tau \|q_0 \alpha\|$ it equals `Real.distInt α` (coinciding with $\{\alpha\}$ on
  $[0, 1/2]$ and independent of $\tau$ everywhere).
-/

@[expose] public section

open Filter Set Topology GenContFract
open GenContFract (of)

namespace Papers.arxiv_2012_13998

/-! ### Diophantine sets and Diophantine constants -/

/-- The $(\gamma, \tau)$-Diophantine set
$D_{\gamma, \tau} = \{\alpha \in (0, 1) : \|q\alpha\| \ge \gamma / q^\tau \ \forall q \ge 1\}$. -/
def diophantineSet (γ τ : ℝ) : Set ℝ :=
  {α ∈ Ioo (0 : ℝ) 1 | ∀ q : ℕ, 1 ≤ q → γ / (q : ℝ) ^ τ ≤ Real.distInt ((q : ℝ) * α)}

/-- Definitional equality for `diophantineSet`. -/
theorem diophantineSet_def (γ τ : ℝ) :
    diophantineSet γ τ =
      {α ∈ Ioo (0 : ℝ) 1 | ∀ q : ℕ, 1 ≤ q → γ / (q : ℝ) ^ τ ≤ Real.distInt ((q : ℝ) * α)} :=
  rfl

/-- Membership characterization of `diophantineSet`. -/
@[simp, grind =]
theorem mem_diophantineSet {γ τ α : ℝ} :
    α ∈ diophantineSet γ τ ↔
      α ∈ Ioo (0 : ℝ) 1 ∧ ∀ q : ℕ, 1 ≤ q → γ / (q : ℝ) ^ τ ≤ Real.distInt ((q : ℝ) * α) :=
  Iff.rfl

/-- The real $(\gamma, \tau)$-Diophantine set
$D^{\mathbb{R}}_{\gamma, \tau} = \{\alpha \in \mathbb{R} : \|q\alpha\| \ge \gamma / q^\tau \
\forall q \ge 1\}$. -/
def diophantineSetReal (γ τ : ℝ) : Set ℝ :=
  {α : ℝ | ∀ q : ℕ, 1 ≤ q → γ / (q : ℝ) ^ τ ≤ Real.distInt ((q : ℝ) * α)}

/-- Definitional equality for `diophantineSetReal`. -/
theorem diophantineSetReal_def (γ τ : ℝ) :
    diophantineSetReal γ τ =
      {α : ℝ | ∀ q : ℕ, 1 ≤ q → γ / (q : ℝ) ^ τ ≤ Real.distInt ((q : ℝ) * α)} :=
  rfl

/-- Membership characterization of `diophantineSetReal`. -/
@[simp, grind =]
theorem mem_diophantineSetReal {γ τ α : ℝ} :
    α ∈ diophantineSetReal γ τ ↔
      ∀ q : ℕ, 1 ≤ q → γ / (q : ℝ) ^ τ ≤ Real.distInt ((q : ℝ) * α) :=
  Iff.rfl

/-- Every point of `diophantineSet γ τ` lies in `diophantineSetReal γ τ`. -/
theorem diophantineSet_subset_diophantineSetReal (γ τ : ℝ) :
    diophantineSet γ τ ⊆ diophantineSetReal γ τ :=
  fun _ h ↦ h.2

/-- The set $D_\tau = \bigcup_{\gamma > 0} D_{\gamma, \tau}$ of $\tau$-Diophantine numbers in
$(0, 1)$. -/
def diophantineSetTau (τ : ℝ) : Set ℝ :=
  ⋃ γ > (0 : ℝ), diophantineSet γ τ

/-- Definitional equality for `diophantineSetTau`. -/
theorem diophantineSetTau_def (τ : ℝ) :
    diophantineSetTau τ = ⋃ γ > (0 : ℝ), diophantineSet γ τ :=
  rfl

/-- Membership characterization of `diophantineSetTau`. -/
@[simp, grind =]
theorem mem_diophantineSetTau {τ α : ℝ} :
    α ∈ diophantineSetTau τ ↔ ∃ γ > (0 : ℝ), α ∈ diophantineSet γ τ := by
  simp only [diophantineSetTau, mem_iUnion, exists_prop]

/-- Monotonicity of `diophantineSetTau` in $\tau$: if $\tau_1 \le \tau_2$, then
$D_{\tau_1} \subseteq D_{\tau_2}$. -/
theorem diophantineSetTau_mono {τ₁ τ₂ : ℝ} (hle : τ₁ ≤ τ₂) :
    diophantineSetTau τ₁ ⊆ diophantineSetTau τ₂ := by
  intro α hα
  obtain ⟨γ, hγ, hmem⟩ := mem_diophantineSetTau.mp hα
  refine mem_diophantineSetTau.mpr ⟨γ, hγ, hmem.1, fun q hq ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  refine le_trans ?_ (hmem.2 q hq)
  exact div_le_div_of_nonneg_left hγ.le (Real.rpow_pos_of_pos hq0 _)
    (Real.rpow_le_rpow_of_exponent_le hq1 hle)

/-- The set $D = \bigcup_{\tau \ge 1} D_\tau$ of Diophantine numbers in $(0, 1)$. -/
def diophantineNumbers : Set ℝ :=
  ⋃ τ ≥ (1 : ℝ), diophantineSetTau τ

/-- Definitional equality for `diophantineNumbers`. -/
theorem diophantineNumbers_def :
    diophantineNumbers = ⋃ τ ≥ (1 : ℝ), diophantineSetTau τ :=
  rfl

/-- Membership characterization of `diophantineNumbers`. -/
@[simp, grind =]
theorem mem_diophantineNumbers {α : ℝ} :
    α ∈ diophantineNumbers ↔ ∃ τ ≥ (1 : ℝ), α ∈ diophantineSetTau τ := by
  simp only [diophantineNumbers, mem_iUnion, exists_prop]

/-- Every element of `diophantineSet γ τ` with $\gamma > 0$ is irrational. -/
theorem irrational_of_mem_diophantineSet {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) : Irrational α := by
  rintro ⟨r, rfl⟩
  have hq : 1 ≤ r.den := r.den_pos
  have hq_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hbound := hα.2 r.den hq
  have hmul : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hq_ne]
  rw [hmul, Real.distInt_intCast] at hbound
  have hq0 : (0 : ℝ) < r.den := by exact_mod_cast hq
  exact hbound.not_gt (div_pos hγ (Real.rpow_pos_of_pos hq0 _))

/-- Every element of `diophantineSetTau τ` is irrational. -/
theorem irrational_of_mem_diophantineSetTau {τ α : ℝ} (hα : α ∈ diophantineSetTau τ) :
    Irrational α := by
  obtain ⟨γ, hγ, hmem⟩ := mem_diophantineSetTau.mp hα
  exact irrational_of_mem_diophantineSet hγ hmem

/-- Every element of `diophantineNumbers` is irrational. -/
theorem irrational_of_mem_diophantineNumbers {α : ℝ} (hα : α ∈ diophantineNumbers) :
    Irrational α := by
  obtain ⟨τ, _, hmem⟩ := mem_diophantineNumbers.mp hα
  exact irrational_of_mem_diophantineSetTau hmem

/-- The optimal Diophantine constant $\gamma(\alpha, \tau) = \inf_{q \ge 1} q^\tau \|q\alpha\|$. -/
noncomputable def gammaVal (α τ : ℝ) : ℝ :=
  sInf (Set.range fun q : {q : ℕ // 1 ≤ q} ↦ (q.1 : ℝ) ^ τ * Real.distInt ((q.1 : ℝ) * α))

/-- Definitional equality for `gammaVal`. -/
theorem gammaVal_def (α τ : ℝ) :
    gammaVal α τ =
      sInf (Set.range fun q : {q : ℕ // 1 ≤ q} ↦ (q.1 : ℝ) ^ τ * Real.distInt ((q.1 : ℝ) * α)) :=
  rfl

/-- The range defining `gammaVal α τ` is bounded below by $0$. -/
theorem bddBelow_gammaVal_range (α τ : ℝ) :
    BddBelow
      (Set.range fun q : {q : ℕ // 1 ≤ q} ↦ (q.1 : ℝ) ^ τ * Real.distInt ((q.1 : ℝ) * α)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  positivity [Real.distInt_nonneg ((q.1 : ℝ) * α)]

/-- Nonnegativity of `gammaVal α τ`. -/
theorem gammaVal_nonneg (α τ : ℝ) : 0 ≤ gammaVal α τ := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  positivity [Real.distInt_nonneg ((q.1 : ℝ) * α)]

/-- Upper bound `gammaVal α τ ≤ q ^ τ * distInt (q * α)` for every $q \ge 1$. -/
theorem gammaVal_le (α τ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    gammaVal α τ ≤ (q : ℝ) ^ τ * Real.distInt ((q : ℝ) * α) :=
  csInf_le (bddBelow_gammaVal_range α τ) ⟨⟨q, hq⟩, rfl⟩

/-- Lower bound characterization of `gammaVal α τ`. -/
theorem le_gammaVal_iff {α τ c : ℝ} :
    c ≤ gammaVal α τ ↔ ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) ^ τ * Real.distInt ((q : ℝ) * α) := by
  refine ⟨fun h q hq ↦ h.trans (gammaVal_le α τ hq), fun h ↦ ?_⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨⟨q, hq⟩, rfl⟩
  exact h q hq

/-- Membership in `diophantineSet γ τ` in terms of `gammaVal`. -/
theorem mem_diophantineSet_iff_le_gammaVal {γ τ α : ℝ} :
    α ∈ diophantineSet γ τ ↔ α ∈ Ioo (0 : ℝ) 1 ∧ γ ≤ gammaVal α τ := by
  rw [mem_diophantineSet, le_gammaVal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun q hq ↦ ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀' (Real.rpow_pos_of_pos hq0 _)]

/-- Membership in `diophantineSetTau τ` in terms of `gammaVal`. -/
theorem mem_diophantineSetTau_iff_gammaVal_pos {τ α : ℝ} :
    α ∈ diophantineSetTau τ ↔ α ∈ Ioo (0 : ℝ) 1 ∧ 0 < gammaVal α τ := by
  rw [mem_diophantineSetTau]
  constructor
  · rintro ⟨γ, hγ, hmem⟩
    obtain ⟨hIoo, hle⟩ := mem_diophantineSet_iff_le_gammaVal.mp hmem
    exact ⟨hIoo, hγ.trans_le hle⟩
  · rintro ⟨hIoo, hpos⟩
    exact ⟨gammaVal α τ, hpos, mem_diophantineSet_iff_le_gammaVal.mpr ⟨hIoo, le_rfl⟩⟩

/-- Monotonicity of `gammaVal α τ` in $\tau$ for $\tau_1 \le \tau_2$. -/
theorem gammaVal_mono (α : ℝ) {τ₁ τ₂ : ℝ} (hle : τ₁ ≤ τ₂) :
    gammaVal α τ₁ ≤ gammaVal α τ₂ := by
  rw [le_gammaVal_iff]
  intro q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc gammaVal α τ₁ ≤ (q : ℝ) ^ τ₁ * Real.distInt ((q : ℝ) * α) := gammaVal_le α τ₁ hq
    _ ≤ (q : ℝ) ^ τ₂ * Real.distInt ((q : ℝ) * α) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 hle)
        (Real.distInt_nonneg _)

/-- The critical Diophantine exponent
$\tau(\alpha) = \inf\{\tau \ge 1 : \gamma(\alpha, \tau) > 0\}$. -/
noncomputable def tauVal (α : ℝ) : ℝ :=
  sInf {τ : ℝ | 1 ≤ τ ∧ 0 < gammaVal α τ}

/-- Definitional equality for `tauVal`. -/
theorem tauVal_def (α : ℝ) :
    tauVal α = sInf {τ : ℝ | 1 ≤ τ ∧ 0 < gammaVal α τ} :=
  rfl

/-- Lower bound `1 ≤ tauVal α` whenever `α ∈ diophantineNumbers`. -/
theorem one_le_tauVal {α : ℝ} (hα : α ∈ diophantineNumbers) : 1 ≤ tauVal α := by
  obtain ⟨τ, hτ1, hmem⟩ := mem_diophantineNumbers.mp hα
  have hpos := (mem_diophantineSetTau_iff_gammaVal_pos.mp hmem).2
  exact le_csInf ⟨τ, hτ1, hpos⟩ fun _ h ↦ h.1

/-- Upper bound `tauVal α ≤ τ` whenever `1 ≤ τ` and `0 < gammaVal α τ`. -/
theorem tauVal_le_of_gammaVal_pos {α τ : ℝ} (hτ1 : 1 ≤ τ) (hpos : 0 < gammaVal α τ) :
    tauVal α ≤ τ :=
  csInf_le ⟨1, fun _ h ↦ h.1⟩ ⟨hτ1, hpos⟩

/-- The exact-exponent Diophantine set
$\mathcal{D}_\tau = \{\alpha \in D_\tau : \tau(\alpha) = \tau\}$. -/
def exactDiophantineSet (τ : ℝ) : Set ℝ :=
  {α ∈ diophantineSetTau τ | tauVal α = τ}

/-- Definitional equality for `exactDiophantineSet`. -/
theorem exactDiophantineSet_def (τ : ℝ) :
    exactDiophantineSet τ = {α ∈ diophantineSetTau τ | tauVal α = τ} :=
  rfl

/-- Membership characterization of `exactDiophantineSet`. -/
@[simp, grind =]
theorem mem_exactDiophantineSet {τ α : ℝ} :
    α ∈ exactDiophantineSet τ ↔ α ∈ diophantineSetTau τ ∧ tauVal α = τ :=
  Iff.rfl

/-! ### Continued-fraction partial quotients, complete quotients, and convergent constants -/

/-- The $n$-th regular continued-fraction partial quotient $a_n$ of $\alpha \in \mathbb{R}$, with
$a_0 = \lfloor \alpha \rfloor$ and $a_n = \lfloor \alpha_n \rfloor$ for $n \ge 1$. -/
noncomputable def partialQuotient (α : ℝ) : ℕ → ℤ
  | 0 => ⌊α⌋
  | n + 1 => ((IntFractPair.stream α (n + 1)).map (·.b)).getD 1

/-- The $n$-th complete quotient $\alpha_n = [a_n; a_{n+1}, \dots]$ of $\alpha \in \mathbb{R}$,
with $\alpha_0 = \alpha$ and $\alpha_{n+1} = \mathrm{fr}_n^{-1}$ for $n \ge 0$. -/
noncomputable def completeQuotient (α : ℝ) : ℕ → ℝ
  | 0 => α
  | n + 1 => ((IntFractPair.stream α n).map (·.fr⁻¹)).getD 1

/-- At $n = 0$, `partialQuotient α 0 = ⌊α⌋`. -/
@[simp]
theorem partialQuotient_zero (α : ℝ) : partialQuotient α 0 = ⌊α⌋ :=
  rfl

/-- At $n = 0$, `completeQuotient α 0 = α`. -/
@[simp]
theorem completeQuotient_zero (α : ℝ) : completeQuotient α 0 = α :=
  rfl

/-- For irrational $\alpha$ and every $n \in \mathbb{N}$, `IntFractPair.stream α n = some ifp` with
$0 < \mathrm{ifp}.\mathrm{fr} < 1$, $\mathrm{ifp}.b = a_n$, and
`completeQuotient α (n + 1) = ifp.fr⁻¹ > 1`. -/
theorem exists_stream_completeQuotient {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ∃ ifp : IntFractPair ℝ,
      IntFractPair.stream α n = some ifp ∧
        0 < ifp.fr ∧ ifp.fr < 1 ∧
        partialQuotient α n = ifp.b ∧
        completeQuotient α (n + 1) = ifp.fr⁻¹ ∧
        1 < completeQuotient α (n + 1) := by
  have hnot : ¬(of α).TerminatedAt n := hα.not_of_terminatedAt n
  have hne : IntFractPair.stream α (n + 1) ≠ none :=
    (not_congr of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none).mp hnot
  obtain ⟨ifp', hs'⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨ifp, hs, hfr_ne, rfl⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hs'
  obtain ⟨hfr_nonneg, hfr_lt1⟩ := IntFractPair.nth_stream_fr_nonneg_lt_one hs
  have hfr_pos : 0 < ifp.fr := hfr_nonneg.lt_of_ne' hfr_ne
  refine ⟨ifp, hs, hfr_pos, hfr_lt1, ?_, ?_, ?_⟩
  · cases n with
    | zero =>
      simp only [IntFractPair.stream, Option.some.injEq] at hs
      subst hs
      rfl
    | succ k =>
      simp [partialQuotient, hs]
  · simp [completeQuotient, hs]
  · simp only [completeQuotient, hs, Option.map_some, Option.getD_some]
    exact (one_lt_inv₀ hfr_pos).mpr hfr_lt1

/-- For irrational $\alpha$ and every $n \in \mathbb{N}$,
$a_{n+1} = \lfloor \alpha_{n+1} \rfloor$ and $1 \le a_{n+1}$. -/
theorem partialQuotient_succ_eq_floor {α : ℝ} (hα : Irrational α) (n : ℕ) :
    partialQuotient α (n + 1) = ⌊completeQuotient α (n + 1)⌋ ∧
      1 ≤ partialQuotient α (n + 1) := by
  obtain ⟨ifp, hs, hfr_pos, _, _, hcq, hgt1⟩ := exists_stream_completeQuotient hα n
  have hs' : IntFractPair.stream α (n + 1) = some (IntFractPair.of ifp.fr⁻¹) :=
    IntFractPair.stream_succ_of_some hs hfr_pos.ne'
  have hpq : partialQuotient α (n + 1) = ⌊completeQuotient α (n + 1)⌋ := by
    simp [partialQuotient, hs', IntFractPair.of, hcq]
  refine ⟨hpq, ?_⟩
  rw [hpq]
  exact Int.le_floor.mpr (by exact_mod_cast hgt1.le)

/-- For irrational $\alpha$ and every $n \in \mathbb{N}$,
$\alpha_n = a_n + \alpha_{n+1}^{-1}$. -/
theorem completeQuotient_eq_add_inv {α : ℝ} (hα : Irrational α) (n : ℕ) :
    completeQuotient α n =
      (partialQuotient α n : ℝ) + (completeQuotient α (n + 1))⁻¹ := by
  cases n with
  | zero =>
    obtain ⟨ifp, hs, _, _, _, hcq, _⟩ := exists_stream_completeQuotient hα 0
    simp only [IntFractPair.stream, Option.some.injEq] at hs
    subst hs
    simp only [completeQuotient_zero, partialQuotient_zero, hcq, IntFractPair.of, inv_inv,
      Int.fract]
    ring
  | succ k =>
    obtain ⟨ifp, hs, hfr_pos, _, _, hcq_k, _⟩ := exists_stream_completeQuotient hα k
    obtain ⟨ifp1, hs1, _, _, hpq_k1, hcq_k1, _⟩ := exists_stream_completeQuotient hα (k + 1)
    have hs1' : IntFractPair.stream α (k + 1) = some (IntFractPair.of ifp.fr⁻¹) :=
      IntFractPair.stream_succ_of_some hs hfr_pos.ne'
    have hifp1 : ifp1 = IntFractPair.of ifp.fr⁻¹ := Option.some.inj (hs1.symm.trans hs1')
    rw [hcq_k, hpq_k1, hcq_k1, hifp1]
    simp only [IntFractPair.of, inv_inv, Int.fract]
    ring

/-- Recurrence $q_{n+2} = a_{n+2} q_{n+1} + q_n$ for convergent denominators of irrational
$\alpha$. -/
theorem den_convergent_succ_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ((α.convergent (n + 2)).den : ℤ) =
      partialQuotient α (n + 2) * ((α.convergent (n + 1)).den : ℤ) +
        ((α.convergent n).den : ℤ) := by
  obtain ⟨ifp, hs, hfr_pos, _, _, _, _⟩ := exists_stream_completeQuotient hα (n + 1)
  have hs' : IntFractPair.stream α (n + 2) = some (IntFractPair.of ifp.fr⁻¹) :=
    IntFractPair.stream_succ_of_some hs hfr_pos.ne'
  have hget : (of α).s.get? (n + 1) = some ⟨1, (partialQuotient α (n + 2) : ℝ)⟩ := by
    have h := get?_of_eq_some_of_succ_get?_intFractPair_stream hs'
    simpa [partialQuotient, hs', IntFractPair.of] using h
  have hrec := dens_recurrence hget rfl rfl
  rw [← Real.den_convergent, ← Real.den_convergent, ← Real.den_convergent] at hrec
  have hrecR : ((α.convergent (n + 2)).den : ℝ) =
      ((partialQuotient α (n + 2) * ((α.convergent (n + 1)).den : ℤ) +
        ((α.convergent n).den : ℤ) : ℤ) : ℝ) := by
    push_cast
    simpa only [one_mul] using hrec
  exact Int.cast_injective hrecR

/-- Natural-number version of the convergent denominator recurrence
$q_{n+2} = a_{n+2}.\mathrm{toNat} \cdot q_{n+1} + q_n$. -/
theorem den_convergent_succ_succ_nat {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (α.convergent (n + 2)).den =
      (partialQuotient α (n + 2)).toNat * (α.convergent (n + 1)).den +
        (α.convergent n).den := by
  have hrec := den_convergent_succ_succ hα n
  have hpos : 1 ≤ partialQuotient α (n + 2) := (partialQuotient_succ_eq_floor hα (n + 1)).2
  have hcast : ((partialQuotient α (n + 2)).toNat : ℤ) = partialQuotient α (n + 2) :=
    Int.toNat_of_nonneg (by omega)
  have hrec' : ((α.convergent (n + 2)).den : ℤ) =
      (((partialQuotient α (n + 2)).toNat * (α.convergent (n + 1)).den +
        (α.convergent n).den : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    exact hrec
  exact Nat.cast_injective hrec'

/-- Recurrence $p_{n+2} = a_{n+2} p_{n+1} + p_n$ for convergent numerators of irrational
$\alpha$. -/
theorem num_convergent_succ_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (α.convergent (n + 2)).num =
      partialQuotient α (n + 2) * (α.convergent (n + 1)).num +
        (α.convergent n).num := by
  obtain ⟨ifp, hs, hfr_pos, _, _, _, _⟩ := exists_stream_completeQuotient hα (n + 1)
  have hs' : IntFractPair.stream α (n + 2) = some (IntFractPair.of ifp.fr⁻¹) :=
    IntFractPair.stream_succ_of_some hs hfr_pos.ne'
  have hget : (of α).s.get? (n + 1) = some ⟨1, (partialQuotient α (n + 2) : ℝ)⟩ := by
    have h := get?_of_eq_some_of_succ_get?_intFractPair_stream hs'
    simpa [partialQuotient, hs', IntFractPair.of] using h
  have hrec := nums_recurrence hget rfl rfl
  rw [← Real.num_convergent, ← Real.num_convergent, ← Real.num_convergent] at hrec
  have hrecR : ((α.convergent (n + 2)).num : ℝ) =
      ((partialQuotient α (n + 2) * (α.convergent (n + 1)).num +
        (α.convergent n).num : ℤ) : ℝ) := by
    push_cast
    simpa only [one_mul] using hrec
  exact Int.cast_injective hrecR

/-- For irrational $\alpha$ and every $n \in \mathbb{N}$,
$\alpha_{n+1} q_n + q_{n-1} = q_{n+1} + q_n / \alpha_{n+2}$ (with $q_{-1} = 0$ at $n = 0$). -/
theorem completeQuotient_mul_den_add_prev_eq {α : ℝ} (hα : Irrational α) (n : ℕ) :
    completeQuotient α (n + 1) * ((α.convergent n).den : ℝ) +
        ((of α).contsAux n).b =
      ((α.convergent (n + 1)).den : ℝ) +
        ((α.convergent n).den : ℝ) / completeQuotient α (n + 2) := by
  have hcq := completeQuotient_eq_add_inv hα (n + 1)
  rw [hcq, add_mul, div_eq_mul_inv, mul_comm (completeQuotient α (n + 2))⁻¹, add_right_comm]
  congr 1
  cases n with
  | zero =>
    have hfr_ne : Int.fract α ≠ 0 :=
      fun h0 ↦ hα.ne_int ⌊α⌋ (sub_eq_zero.mp h0)
    have hq0 : (α.convergent 0).den = 1 := by simp [Real.convergent_zero]
    have hq1 : ((α.convergent 1).den : ℝ) = (⌊(Int.fract α)⁻¹⌋ : ℝ) := by
      rw [Real.den_convergent, first_den_eq (of_s_head hfr_ne)]
    have hpq1 : partialQuotient α 1 = ⌊(Int.fract α)⁻¹⌋ := by
      have hs0 : IntFractPair.stream α 0 = some (IntFractPair.of α) := rfl
      have hfr0 : (IntFractPair.of α).fr = Int.fract α := rfl
      have hs1 : IntFractPair.stream α 1 = some (IntFractPair.of (Int.fract α)⁻¹) := by
        simpa [hfr0] using IntFractPair.stream_succ_of_some hs0 hfr_ne
      simp [partialQuotient, hs1, IntFractPair.of]
    simp only [zeroth_contAux_eq_one_zero, add_zero, hq0, Nat.cast_one, mul_one, hq1, hpq1]
  | succ k =>
    have hprev : ((of α).contsAux (k + 1)).b = ((α.convergent k).den : ℝ) := by
      rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, Real.den_convergent]
    have hrec : ((α.convergent (k + 2)).den : ℝ) =
        (partialQuotient α (k + 2) : ℝ) * ((α.convergent (k + 1)).den : ℝ) +
          ((α.convergent k).den : ℝ) := by
      exact_mod_cast den_convergent_succ_succ hα k
    rw [hprev, hrec]

/-- The $n$-th convergent Diophantine constant $\gamma_n(\alpha, \tau) = q_n^\tau \|q_n \alpha\|$.
-/
noncomputable def gammaConv (α τ : ℝ) (n : ℕ) : ℝ :=
  ((α.convergent n).den : ℝ) ^ τ * Real.distInt (((α.convergent n).den : ℝ) * α)

/-- Definitional equality for `gammaConv`. -/
theorem gammaConv_def (α τ : ℝ) (n : ℕ) :
    gammaConv α τ n =
      ((α.convergent n).den : ℝ) ^ τ * Real.distInt (((α.convergent n).den : ℝ) * α) :=
  rfl

/-- Nonnegativity of `gammaConv α τ n`. -/
theorem gammaConv_nonneg (α τ : ℝ) (n : ℕ) : 0 ≤ gammaConv α τ n := by
  unfold gammaConv
  positivity [Real.distInt_nonneg (((α.convergent n).den : ℝ) * α)]

/-- For $n \ge 1$, the convergent linear form $q_n \alpha - p_n$ has absolute value at most $1/2$,
so $\|q_n \alpha\| = |q_n \alpha - p_n|$ and $\gamma_n(\alpha, \tau) = q_n^\tau |q_n \alpha - p_n|$.
-/
theorem gammaConv_eq_rpow_mul_abs_sub {α : ℝ} (hα : Irrational α) (τ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gammaConv α τ n =
      ((α.convergent n).den : ℝ) ^ τ *
        |((α.convergent n).den : ℝ) * α - (α.convergent n).num| := by
  unfold gammaConv
  congr 1
  have herr_le : |((α.convergent n).den : ℝ) * α - (α.convergent n).num| ≤ 1 / 2 := by
    have hlt : (α.convergent n).den < (α.convergent (n + 1)).den := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
      have hrec := den_convergent_succ_succ_nat hα k
      have ha_pos : 1 ≤ (partialQuotient α (k + 2)).toNat := by
        have h1 : 1 ≤ partialQuotient α (k + 2) := (partialQuotient_succ_eq_floor hα (k + 1)).2
        omega
      have hk_pos : 0 < (α.convergent k).den := (α.convergent k).pos
      have hk1_pos : 0 < (α.convergent (k + 1)).den := (α.convergent (k + 1)).pos
      nlinarith
    have hle := Real.abs_den_convergent_mul_sub_num_le_distInt
      (hα.not_of_terminatedAt n) (Nat.succ_le_of_lt (α.convergent n).pos) hlt
    exact hle.trans (Real.distInt_le_half _)
  rw [Real.distInt_def]
  congr 1
  have hround : round (((α.convergent n).den : ℝ) * α) = (α.convergent n).num := by
    have hr :
        |((α.convergent n).den : ℝ) * α - round (((α.convergent n).den : ℝ) * α)| ≤ 1 / 2 :=
      abs_sub_round _
    have hdiff :
        |((round (((α.convergent n).den : ℝ) * α) - (α.convergent n).num : ℤ) : ℝ)| ≤ 1 := by
      calc |((round (((α.convergent n).den : ℝ) * α) - (α.convergent n).num : ℤ) : ℝ)|
          = |(((α.convergent n).den : ℝ) * α - (α.convergent n).num) -
              (((α.convergent n).den : ℝ) * α - round (((α.convergent n).den : ℝ) * α))| := by
            push_cast; ring_nf
        _ ≤ |((α.convergent n).den : ℝ) * α - (α.convergent n).num| +
              |((α.convergent n).den : ℝ) * α - round (((α.convergent n).den : ℝ) * α)| :=
            abs_sub _ _
        _ ≤ 1 := by linarith
    have hle1 : |round (((α.convergent n).den : ℝ) * α) - (α.convergent n).num| ≤ 1 := by
      exact_mod_cast hdiff
    by_contra hne
    have habs1 : |round (((α.convergent n).den : ℝ) * α) - (α.convergent n).num| = 1 :=
      le_antisymm hle1 (Int.one_le_abs (sub_ne_zero.mpr hne))
    have habsR : |(((α.convergent n).den : ℝ) * α - (α.convergent n).num) -
        (((α.convergent n).den : ℝ) * α - round (((α.convergent n).den : ℝ) * α))| = 1 := by
      have hcast : ((round (((α.convergent n).den : ℝ) * α) - (α.convergent n).num : ℤ) : ℝ) =
          (((α.convergent n).den : ℝ) * α - (α.convergent n).num) -
            (((α.convergent n).den : ℝ) * α - round (((α.convergent n).den : ℝ) * α)) := by
        push_cast; ring
      rw [← hcast]
      exact_mod_cast habs1
    have hsum_ge1 : 1 ≤ |((α.convergent n).den : ℝ) * α - (α.convergent n).num| +
        |((α.convergent n).den : ℝ) * α - round (((α.convergent n).den : ℝ) * α)| := by
      calc (1 : ℝ) = |(((α.convergent n).den : ℝ) * α - (α.convergent n).num) -
            (((α.convergent n).den : ℝ) * α - round (((α.convergent n).den : ℝ) * α))| :=
          habsR.symm
        _ ≤ _ := abs_sub _ _
    have heq_half : |((α.convergent n).den : ℝ) * α - (α.convergent n).num| = 1 / 2 := by
      linarith
    have hq0 : ((α.convergent n).den : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (α.convergent n).pos.ne'
    rcases abs_cases (((α.convergent n).den : ℝ) * α - (α.convergent n).num) with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · have hrat :
          ((((α.convergent n).num : ℚ) + 1 / 2) / ((α.convergent n).den : ℚ) : ℚ) = α := by
        push_cast; field_simp; linarith
      exact hα.ne_rat _ hrat.symm
    · have hrat :
          ((((α.convergent n).num : ℚ) - 1 / 2) / ((α.convergent n).den : ℚ) : ℚ) = α := by
        push_cast; field_simp; linarith
      exact hα.ne_rat _ hrat.symm
  rw [hround]

/-- At $n = 0$ and $\alpha \in (0, 1/2)$,
$\gamma_0(\alpha, \tau) = |q_0 \alpha - p_0| = \alpha$. -/
theorem gammaConv_zero_eq_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) (τ : ℝ) :
    gammaConv α τ 0 = ((α.convergent 0).den : ℝ) ^ τ *
      |((α.convergent 0).den : ℝ) * α - (α.convergent 0).num| := by
  have hfl : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hα.1],
    by push_cast; linarith [hα.2]⟩
  have hround : round α = 0 := by
    rw [round_eq]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hα.1], by push_cast; linarith [hα.2]⟩
  simp [gammaConv, Real.distInt_def, Real.convergent_zero, hfl, hround]

/-- **Remark (l)**: $\gamma_0(\alpha, \tau) = \|\alpha\|$, which does not depend on $\tau$, and
equals $\{\alpha\} = \mathrm{Int.fract}\ \alpha$ whenever $\mathrm{Int.fract}\ \alpha \le 1 / 2$. -/
theorem gammaConv_zero (α τ : ℝ) : gammaConv α τ 0 = Real.distInt α := by
  simp [gammaConv, Real.convergent_zero]

/-- For $\mathrm{Int.fract}\ \alpha \le 1 / 2$,
$\gamma_0(\alpha, \tau) = \mathrm{Int.fract}\ \alpha$. -/
theorem gammaConv_zero_eq_fract {α : ℝ} (hfr : Int.fract α ≤ 1 / 2) (τ : ℝ) :
    gammaConv α τ 0 = Int.fract α := by
  rw [gammaConv_zero, Real.distInt_def, Int.fract]
  have hf0 : 0 ≤ α - ⌊α⌋ := Int.fract_nonneg α
  have hf1 : α - ⌊α⌋ ≤ 1 / 2 := hfr
  rcases lt_or_eq_of_le hf1 with hlt | heq
  · have hround : round α = ⌊α⌋ := by
      rw [round_eq]
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hround, abs_of_nonneg hf0]
  · have hround : round α = ⌊α⌋ + 1 := by
      rw [round_eq]
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hround, Int.cast_add, Int.cast_one,
      show α - ((⌊α⌋ : ℝ) + 1) = (α - ⌊α⌋) - 1 by ring, abs_of_nonpos (by linarith)]
    linarith

/-- **Remark (e)** (first identity): for irrational $\alpha$ and $n \ge 1$ (or $n = 0$ when
$\alpha \in (0, 1/2)$),
$\gamma_n(\alpha, \tau) = \frac{q_n^\tau}{\alpha_{n+1} q_n + q_{n-1}}$. -/
theorem gammaConv_eq_rpow_div {α : ℝ} (hα : Irrational α) (τ : ℝ) {n : ℕ}
    (hn : 1 ≤ n ∨ α ∈ Ioo (0 : ℝ) (1 / 2)) :
    gammaConv α τ n =
      ((α.convergent n).den : ℝ) ^ τ /
        (completeQuotient α (n + 1) * ((α.convergent n).den : ℝ) +
          ((of α).contsAux n).b) := by
  have hformula : gammaConv α τ n =
      ((α.convergent n).den : ℝ) ^ τ *
        |((α.convergent n).den : ℝ) * α - (α.convergent n).num| := by
    rcases hn with hn1 | hIoo
    · exact gammaConv_eq_rpow_mul_abs_sub hα τ hn1
    · rcases Nat.eq_zero_or_pos n with rfl | hn1
      · exact gammaConv_zero_eq_of_mem_Ioo hIoo τ
      · exact gammaConv_eq_rpow_mul_abs_sub hα τ hn1
  obtain ⟨ifp, hs, hfr_pos, _, _, hcq, _⟩ := exists_stream_completeQuotient hα n
  have hB : ((of α).contsAux (n + 1)).b = ((α.convergent n).den : ℝ) := by
    rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, Real.den_convergent]
  have hpB : 0 ≤ ((of α).contsAux n).b := zero_le_of_contsAux_b
  have hden_pos : (0 : ℝ) < (α.convergent n).den := by exact_mod_cast (α.convergent n).pos
  have hsub := sub_convs_eq hs
  simp only [hfr_pos.ne', ↓reduceIte] at hsub
  have hlin : ((α.convergent n).den : ℝ) * α - (α.convergent n).num =
      ((α.convergent n).den : ℝ) * (α - (of α).convs n) := by
    rw [Real.convs_eq_convergent, Rat.cast_def, mul_sub, mul_div_cancel₀ _ hden_pos.ne']
  have hden_term : 0 < completeQuotient α (n + 1) * ((α.convergent n).den : ℝ) +
      ((of α).contsAux n).b := by
    rw [hcq]
    positivity
  have herr : |((α.convergent n).den : ℝ) * α - (α.convergent n).num| =
      1 / (completeQuotient α (n + 1) * ((α.convergent n).den : ℝ) +
        ((of α).contsAux n).b) := by
    rw [hlin, hsub, hB, ← hcq]
    set D := completeQuotient α (n + 1) * ((α.convergent n).den : ℝ) + ((of α).contsAux n).b
    have hcancel : ((α.convergent n).den : ℝ) *
        ((-1 : ℝ) ^ n / (((α.convergent n).den : ℝ) * D)) = (-1 : ℝ) ^ n / D := by
      field_simp [hden_pos.ne']
    rw [hcancel, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_term]
  rw [hformula, herr, mul_one_div]

/-- **Remark (e)** (second identity):
$\frac{1}{\gamma_n(\alpha, \tau)} = \frac{q_{n+1}}{q_n^\tau} +
\frac{1}{\alpha_{n+2} q_n^{\tau - 1}}$. -/
theorem inv_gammaConv_eq {α : ℝ} (hα : Irrational α) (τ : ℝ) {n : ℕ}
    (hn : 1 ≤ n ∨ α ∈ Ioo (0 : ℝ) (1 / 2)) :
    (gammaConv α τ n)⁻¹ =
      ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ +
        1 / (completeQuotient α (n + 2) * ((α.convergent n).den : ℝ) ^ (τ - 1)) := by
  rw [gammaConv_eq_rpow_div hα τ hn, inv_div, completeQuotient_mul_den_add_prev_eq hα n, add_div]
  congr 1
  have hqn_pos : (0 : ℝ) < (α.convergent n).den := by exact_mod_cast (α.convergent n).pos
  have hrpow : ((α.convergent n).den : ℝ) ^ τ =
      ((α.convergent n).den : ℝ) * ((α.convergent n).den : ℝ) ^ (τ - 1) := by
    conv_lhs => rw [show τ = 1 + (τ - 1) by ring]
    rw [Real.rpow_add hqn_pos, Real.rpow_one]
  rw [hrpow]
  field_simp [hqn_pos.ne']

/-- **Remark (f)**: for irrational $\alpha$ and $\tau \ge 0$,
$\gamma(\alpha, \tau) = \inf_{n \in \mathbb{N}_0} \gamma_n(\alpha, \tau)$. -/
theorem gammaVal_eq_iInf_gammaConv {α : ℝ} (hα : Irrational α) {τ : ℝ} (hτ : 0 ≤ τ) :
    gammaVal α τ = ⨅ n : ℕ, gammaConv α τ n := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    exact gammaVal_le α τ (α.convergent n).pos
  · rw [le_gammaVal_iff]
    intro q hq
    have hex : ∃ m : ℕ, q < (α.convergent m).den :=
      ((Real.tendsto_den_convergent hα).eventually_gt_atTop q).exists
    let m := Nat.find hex
    have hm_spec : q < (α.convergent m).den := Nat.find_spec hex
    have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
      rw [hm0] at hm_spec
      simp [Real.convergent_zero] at hm_spec
      omega
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hm_ne0
    rw [hn_eq] at hm_spec
    have hn_le : (α.convergent n).den ≤ q :=
      not_lt.mp (Nat.find_min hex (by omega : n < m))
    have hdist : |((α.convergent n).den : ℝ) * α - (α.convergent n).num| ≤
        Real.distInt ((q : ℝ) * α) :=
      Real.abs_den_convergent_mul_sub_num_le_distInt (hα.not_of_terminatedAt n) hq hm_spec
    have hdist' : Real.distInt (((α.convergent n).den : ℝ) * α) ≤
        |((α.convergent n).den : ℝ) * α - (α.convergent n).num| :=
      Real.distInt_le_abs_sub_int _ _
    have hqn_nonneg : (0 : ℝ) ≤ (α.convergent n).den := Nat.cast_nonneg _
    have hqn_le_q : ((α.convergent n).den : ℝ) ≤ q := by exact_mod_cast hn_le
    calc ⨅ k : ℕ, gammaConv α τ k
        ≤ gammaConv α τ n := ciInf_le ⟨0, forall_mem_range.mpr (gammaConv_nonneg α τ)⟩ n
      _ ≤ ((α.convergent n).den : ℝ) ^ τ *
            |((α.convergent n).den : ℝ) * α - (α.convergent n).num| :=
          mul_le_mul_of_nonneg_left hdist' (Real.rpow_nonneg hqn_nonneg _)
      _ ≤ (q : ℝ) ^ τ * Real.distInt ((q : ℝ) * α) :=
          mul_le_mul (Real.rpow_le_rpow hqn_nonneg hqn_le_q hτ) hdist (abs_nonneg _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Even-index infimum
$\gamma_-(\alpha, \tau) = \inf_{k \in \mathbb{N}_0} \gamma_{2k}(\alpha, \tau)$. -/
noncomputable def gammaEven (α τ : ℝ) : ℝ :=
  ⨅ k : ℕ, gammaConv α τ (2 * k)

/-- Odd-index infimum
$\gamma_+(\alpha, \tau) = \inf_{k \in \mathbb{N}_0} \gamma_{2k+1}(\alpha, \tau)$. -/
noncomputable def gammaOdd (α τ : ℝ) : ℝ :=
  ⨅ k : ℕ, gammaConv α τ (2 * k + 1)

/-- Nonnegativity of `gammaEven α τ`. -/
theorem gammaEven_nonneg (α τ : ℝ) : 0 ≤ gammaEven α τ :=
  le_ciInf fun k ↦ gammaConv_nonneg α τ (2 * k)

/-- Nonnegativity of `gammaOdd α τ`. -/
theorem gammaOdd_nonneg (α τ : ℝ) : 0 ≤ gammaOdd α τ :=
  le_ciInf fun k ↦ gammaConv_nonneg α τ (2 * k + 1)

/-- For irrational $\alpha$ and $\tau \ge 0$,
$\gamma(\alpha, \tau) = \min(\gamma_-(\alpha, \tau), \gamma_+(\alpha, \tau))$. -/
theorem gammaVal_eq_min_gammaEven_gammaOdd {α : ℝ} (hα : Irrational α) {τ : ℝ} (hτ : 0 ≤ τ) :
    gammaVal α τ = min (gammaEven α τ) (gammaOdd α τ) := by
  rw [gammaVal_eq_iInf_gammaConv hα hτ]
  refine le_antisymm
    (le_min
      (le_ciInf fun k ↦ ciInf_le ⟨0, forall_mem_range.mpr (gammaConv_nonneg α τ)⟩ _)
      (le_ciInf fun k ↦ ciInf_le ⟨0, forall_mem_range.mpr (gammaConv_nonneg α τ)⟩ _)) ?_
  refine le_ciInf fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact min_le_of_left_le
      (ciInf_le ⟨0, forall_mem_range.mpr fun j ↦ gammaConv_nonneg α τ (2 * j)⟩ k)
  · exact min_le_of_right_le
      (ciInf_le ⟨0, forall_mem_range.mpr fun j ↦ gammaConv_nonneg α τ (2 * j + 1)⟩ k)

/-! ### Isolated points, accumulation points, Cantor sets, and the three-type partition -/

/-- The set $\mathcal{I}(E)$ of isolated points of $E \subseteq \mathbb{R}$. -/
def isolatedPoints (E : Set ℝ) : Set ℝ :=
  {x ∈ E | 𝓝[E \ {x}] x = ⊥}

/-- Definitional equality for `isolatedPoints`. -/
theorem isolatedPoints_def (E : Set ℝ) :
    isolatedPoints E = {x ∈ E | 𝓝[E \ {x}] x = ⊥} :=
  rfl

/-- Membership characterization of `isolatedPoints`. -/
@[simp, grind =]
theorem mem_isolatedPoints {E : Set ℝ} {x : ℝ} :
    x ∈ isolatedPoints E ↔ x ∈ E ∧ 𝓝[E \ {x}] x = ⊥ :=
  Iff.rfl

/-- Neighborhood characterization of `isolatedPoints`: $x \in \mathcal{I}(E)$ if and only if
$x \in E$ and there exists $\delta > 0$ such that $(x - \delta, x + \delta) \cap E = \{x\}$. -/
theorem mem_isolatedPoints_iff_exists_ball {E : Set ℝ} {x : ℝ} :
    x ∈ isolatedPoints E ↔ x ∈ E ∧ ∃ δ > (0 : ℝ), Metric.ball x δ ∩ E = {x} := by
  rw [mem_isolatedPoints, ← Filter.empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
  refine and_congr_right fun hxE ↦
    ⟨fun ⟨δ, hδ, hsub⟩ ↦ ⟨δ, hδ, ?_⟩, fun ⟨δ, hδ, hball⟩ ↦ ⟨δ, hδ, ?_⟩⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Metric.mem_ball_self hδ, hxE⟩)
    rintro y ⟨hyB, hyE⟩
    by_contra hy_ne
    exact hsub ⟨hyB, hyE, hy_ne⟩
  · rintro y ⟨hyB, hyE, hy_ne⟩
    have hmem : y ∈ ({x} : Set ℝ) := hball ▸ ⟨hyB, hyE⟩
    exact hy_ne hmem

/-- The set $\mathcal{A}(E)$ of accumulation points of $E \subseteq \mathbb{R}$. -/
def accumPoints (E : Set ℝ) : Set ℝ :=
  {x : ℝ | AccPt x (Filter.principal E)}

/-- Definitional equality for `accumPoints`. -/
theorem accumPoints_def (E : Set ℝ) :
    accumPoints E = {x : ℝ | AccPt x (Filter.principal E)} :=
  rfl

/-- Membership characterization of `accumPoints`. -/
@[simp, grind =]
theorem mem_accumPoints {E : Set ℝ} {x : ℝ} :
    x ∈ accumPoints E ↔ AccPt x (Filter.principal E) :=
  Iff.rfl

/-- Sequence / neighborhood characterization of `accumPoints`: $x \in \mathcal{A}(E)$ if and only if
for every $\delta > 0$ there exists $y \in E \setminus \{x\}$ with $|y - x| < \delta$. -/
theorem mem_accumPoints_iff_forall_ball {E : Set ℝ} {x : ℝ} :
    x ∈ accumPoints E ↔ ∀ δ > (0 : ℝ), ∃ y ∈ E, y ≠ x ∧ |y - x| < δ := by
  rw [mem_accumPoints, accPt_iff_nhds]
  constructor
  · intro h δ hδ
    obtain ⟨y, ⟨hyB, hyE⟩, hy_ne⟩ := h (Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
    exact ⟨y, hyE, hy_ne, by simpa [Real.dist_eq] using hyB⟩
  · intro h U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, hyE, hy_ne, hdist⟩ := h δ hδ
    exact ⟨y, ⟨hsub (by simpa [Real.dist_eq] using hdist), hyE⟩, hy_ne⟩

/-- Every point of $E$ is either an isolated point of $E$ or an accumulation point of $E$. -/
theorem mem_isolatedPoints_or_mem_accumPoints {E : Set ℝ} {x : ℝ} (hx : x ∈ E) :
    x ∈ isolatedPoints E ∨ x ∈ accumPoints E := by
  by_cases hiso : 𝓝[E \ {x}] x = ⊥
  · exact Or.inl ⟨hx, hiso⟩
  · right
    rw [mem_accumPoints, accPt_principal_iff_nhdsWithin]
    exact ⟨hiso⟩

/-- A closed subset $E \subseteq \mathbb{R}$ is perfect if and only if it has no isolated points. -/
theorem perfect_iff_isolatedPoints_eq_empty {E : Set ℝ} (hE : IsClosed E) :
    Perfect E ↔ isolatedPoints E = ∅ := by
  have hperf : Perfect E ↔ ∀ x ∈ E, AccPt x (Filter.principal E) :=
    ⟨fun h y hy ↦ h.acc y hy, fun h ↦ ⟨hE, h⟩⟩
  rw [hperf, eq_empty_iff_forall_notMem]
  simp only [mem_isolatedPoints, not_and, accPt_principal_iff_nhdsWithin, neBot_iff]

/-- A subset $X \subseteq \mathbb{R}$ is a Cantor set if it is closed, totally disconnected, and
perfect. -/
def IsCantorSet (X : Set ℝ) : Prop :=
  IsClosed X ∧ TotallyDisconnectedSpace X ∧ Perfect X

/-- Definitional equality for `IsCantorSet`. -/
theorem isCantorSet_def (X : Set ℝ) :
    IsCantorSet X = (IsClosed X ∧ TotallyDisconnectedSpace X ∧ Perfect X) :=
  rfl

/-- The raw first-type set from Section 2.1 (line 634) defined by
$\gamma_n(\alpha, \tau) = \gamma_m(\alpha, \tau) = \gamma(\alpha, \tau)$ for $n \not\equiv m
\pmod 2$. -/
def rawIsolatedType1 (γ τ : ℝ) : Set ℝ :=
  {α ∈ diophantineSet γ τ |
    ∃ n m : ℕ, n % 2 ≠ m % 2 ∧
      gammaConv α τ n = gammaVal α τ ∧ gammaConv α τ m = gammaVal α τ}

/-- Isolated points of $D_{\gamma, \tau}$ of the first type: isolated points $\alpha \in
\mathcal{I}(D_{\gamma, \tau})$ realizing $\gamma_n(\alpha, \tau) = \gamma_m(\alpha, \tau) = \gamma$
for two convergents of opposite parity. -/
def isolatedType1 (γ τ : ℝ) : Set ℝ :=
  {α ∈ isolatedPoints (diophantineSet γ τ) |
    ∃ n m : ℕ, n % 2 ≠ m % 2 ∧
      gammaConv α τ n = γ ∧ gammaConv α τ m = γ}

/-- Isolated points of $D_{\gamma, \tau}$ of the second type: isolated points $\alpha \in
\mathcal{I}(D_{\gamma, \tau}) \setminus \mathcal{I}^1_{\gamma, \tau}$ realizing
$\gamma_n(\alpha, \tau) = \gamma$ for some $n \in \mathbb{N}_0$. -/
def isolatedType2 (γ τ : ℝ) : Set ℝ :=
  {α ∈ isolatedPoints (diophantineSet γ τ) | ∃ n : ℕ, gammaConv α τ n = γ} \
    isolatedType1 γ τ

/-- Isolated points of $D_{\gamma, \tau}$ of the third type: isolated points $\alpha \in
\mathcal{I}(D_{\gamma, \tau})$ belonging to neither $\mathcal{I}^1_{\gamma, \tau}$ nor
$\mathcal{I}^2_{\gamma, \tau}$. -/
def isolatedType3 (γ τ : ℝ) : Set ℝ :=
  isolatedPoints (diophantineSet γ τ) \ (isolatedType1 γ τ ∪ isolatedType2 γ τ)

/-- Union $\mathcal{I}^1_\tau = \bigcup_{\gamma > 0} \mathcal{I}^1_{\gamma, \tau}$. -/
def isolatedType1Tau (τ : ℝ) : Set ℝ :=
  ⋃ γ > (0 : ℝ), isolatedType1 γ τ

/-- Union $\mathcal{I}^2_\tau = \bigcup_{\gamma > 0} \mathcal{I}^2_{\gamma, \tau}$. -/
def isolatedType2Tau (τ : ℝ) : Set ℝ :=
  ⋃ γ > (0 : ℝ), isolatedType2 γ τ

/-- Union $\mathcal{I}^3_\tau = \bigcup_{\gamma > 0} \mathcal{I}^3_{\gamma, \tau}$. -/
def isolatedType3Tau (τ : ℝ) : Set ℝ :=
  ⋃ γ > (0 : ℝ), isolatedType3 γ τ

/-- Three-way partition of $\mathcal{I}(D_{\gamma, \tau})$ into types 1, 2, and 3. -/
theorem isolatedPoints_diophantineSet_eq_union (γ τ : ℝ) :
    isolatedPoints (diophantineSet γ τ) =
      isolatedType1 γ τ ∪ isolatedType2 γ τ ∪ isolatedType3 γ τ := by
  ext α
  simp only [isolatedType1, isolatedType2, isolatedType3, mem_union, Set.mem_sdiff,
    mem_ofPred_eq]
  by_cases hI : α ∈ isolatedPoints (diophantineSet γ τ)
  · by_cases h1 : ∃ n m : ℕ, n % 2 ≠ m % 2 ∧ gammaConv α τ n = γ ∧ gammaConv α τ m = γ
    · simp [hI, h1]
    · by_cases h2 : ∃ n : ℕ, gammaConv α τ n = γ
      · simp [hI, h1, h2]
      · simp [hI, h1, h2]
  · simp [hI]

/-! ### Compactness, total disconnectedness, and Remarks (a) and (d) -/

/-- **Remark (a)**: $\alpha \in D_{\gamma, \tau} \iff 1 - \alpha \in D_{\gamma, \tau}$. -/
theorem mem_diophantineSet_one_sub_iff (γ τ α : ℝ) :
    1 - α ∈ diophantineSet γ τ ↔ α ∈ diophantineSet γ τ := by
  have hsym : ∀ x : ℝ, x ∈ diophantineSet γ τ → 1 - x ∈ diophantineSet γ τ := by
    rintro x ⟨⟨hx0, hx1⟩, hbound⟩
    refine ⟨⟨by linarith, by linarith⟩, fun q hq ↦ ?_⟩
    have hdist : Real.distInt ((q : ℝ) * (1 - x)) = Real.distInt ((q : ℝ) * x) := by
      have heq : (q : ℝ) * (1 - x) = -((q : ℝ) * x) + (q : ℤ) := by push_cast; ring
      rw [heq, Real.distInt_add_intCast, Real.distInt_neg]
    rw [hdist]
    exact hbound q hq
  exact ⟨fun h ↦ by simpa using hsym (1 - α) h, hsym α⟩

/-- **Remark (d)**: $D^{\mathbb{R}}_{\gamma, \tau} = \bigcup_{n \in \mathbb{Z}}
(D_{\gamma, \tau} + n)$ for every $\gamma > 0$. -/
theorem diophantineSetReal_eq_iUnion_add_intCast {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) :
    diophantineSetReal γ τ = ⋃ n : ℤ, (fun x : ℝ ↦ x + n) '' diophantineSet γ τ := by
  ext α
  simp only [mem_diophantineSetReal, mem_iUnion, mem_image, mem_diophantineSet]
  constructor
  · intro hα
    have hnot_int : ∀ m : ℤ, α ≠ m := by
      rintro m rfl
      have h1 := hα 1 le_rfl
      simp only [Nat.cast_one, one_mul, Real.distInt_intCast, Real.one_rpow, div_one] at h1
      linarith
    refine ⟨⌊α⌋, α - ⌊α⌋, ⟨⟨?_, ?_⟩, fun q hq ↦ ?_⟩, by ring⟩
    · exact sub_pos.mpr ((Int.floor_le α).lt_of_ne (Ne.symm (hnot_int ⌊α⌋)))
    · linarith [Int.lt_floor_add_one α]
    · have heq : (q : ℝ) * (α - ⌊α⌋) = (q : ℝ) * α - ((q : ℤ) * ⌊α⌋ : ℤ) := by push_cast; ring
      rw [heq, Real.distInt_sub_intCast]
      exact hα q hq
  · rintro ⟨n, β, ⟨⟨_, hβ⟩, hsum⟩⟩ q hq
    rw [← hsum]
    have heq : (q : ℝ) * (β + n) = (q : ℝ) * β + ((q : ℤ) * n : ℤ) := by push_cast; ring
    rw [heq, Real.distInt_add_intCast]
    exact hβ q hq

/-- For $\gamma \ge 1 / 2$, $D_{\gamma, \tau}$ is empty. -/
theorem diophantineSet_eq_empty_of_half_le {γ : ℝ} (hγ : 1 / 2 ≤ γ) (τ : ℝ) :
    diophantineSet γ τ = ∅ := by
  ext α
  simp only [mem_diophantineSet, mem_empty_iff_false, iff_false, not_and, not_forall]
  intro hIoo
  by_cases hhalf : α = 1 / 2
  · subst hhalf
    refine ⟨2, by omega, ?_⟩
    have hmul : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
    rw [hmul, Real.distInt_intCast]
    have hpos : (0 : ℝ) < γ / ((2 : ℕ) : ℝ) ^ τ := by positivity
    linarith
  · refine ⟨1, le_rfl, ?_⟩
    simp only [Nat.cast_one, one_mul, Real.one_rpow, div_one]
    have hlt : Real.distInt α < 1 / 2 := by
      refine Real.distInt_lt_half_iff.mpr fun m hm ↦ ?_
      have hm0 : m = 0 := by
        have hmR : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩
        have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast hmR.1, by exact_mod_cast hmR.2⟩
        omega
      subst hm0
      simp only [Int.cast_zero, zero_add] at hm
      exact hhalf hm
    linarith

/-- For $\gamma > 0$, $D_{\gamma, \tau}$ is a closed subset of $\mathbb{R}$. -/
theorem isClosed_diophantineSet {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) :
    IsClosed (diophantineSet γ τ) := by
  have heq : diophantineSet γ τ =
      Icc (0 : ℝ) 1 ∩
        ⋂ (q : {q : ℕ // 1 ≤ q}),
          {α : ℝ | γ / (q.1 : ℝ) ^ τ ≤ Real.distInt ((q.1 : ℝ) * α)} := by
    ext α
    simp only [mem_diophantineSet, mem_inter_iff, mem_Icc, mem_iInter, mem_ofPred_eq,
      Subtype.forall, mem_Ioo]
    refine ⟨fun ⟨⟨h0, h1⟩, hq⟩ ↦ ⟨⟨h0.le, h1.le⟩, hq⟩, fun ⟨⟨h0, h1⟩, hq⟩ ↦ ⟨⟨?_, ?_⟩, hq⟩⟩
    · refine h0.lt_of_ne' fun hα0 ↦ ?_
      have h := hq 1 le_rfl
      rw [hα0] at h
      simp only [Nat.cast_one, mul_zero, Real.distInt_zero, Real.one_rpow, div_one] at h
      linarith
    · refine h1.lt_of_ne fun hα1 ↦ ?_
      have h := hq 1 le_rfl
      rw [hα1] at h
      simp only [Nat.cast_one, mul_one, Real.distInt_one, Real.one_rpow, div_one] at h
      linarith
  rw [heq]
  refine isClosed_Icc.inter (isClosed_iInter fun q ↦ ?_)
  exact isClosed_le continuous_const
    (Real.continuous_distInt.comp (continuous_const.mul continuous_id))

/-- **Section 1 (Introduction)**: for every $\gamma > 0$ and $\tau \in \mathbb{R}$,
$D_{\gamma, \tau}$ is compact. -/
theorem isCompact_diophantineSet {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) :
    IsCompact (diophantineSet γ τ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_diophantineSet hγ τ)
    fun _ h ↦ Ioo_subset_Icc_self h.1

/-- **Section 1 (Introduction)**: for every $\gamma > 0$ and $\tau \in \mathbb{R}$,
$D_{\gamma, \tau}$ is totally disconnected (since $D_{\gamma, \tau} \cap \mathbb{Q} = \emptyset$).
-/
theorem totallyDisconnectedSpace_diophantineSet {γ : ℝ} (hγ : 0 < γ) (τ : ℝ) :
    TotallyDisconnectedSpace (diophantineSet γ τ) := by
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hxy
  wlog hlt : (x : ℝ) < (y : ℝ) generalizing x y
  · exact this y hy x hx (Ne.symm hxy)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Subtype.coe_ne_coe.mpr hxy)))
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hlt
  have hsub : s ⊆ {z : diophantineSet γ τ | (z : ℝ) < q} ∪
      {z : diophantineSet γ τ | (q : ℝ) < z} := by
    intro z _
    rcases lt_trichotomy (z : ℝ) (q : ℝ) with h1 | heq | h2
    · exact Or.inl h1
    · exact False.elim ((irrational_of_mem_diophantineSet hγ z.2) ⟨q, heq.symm⟩)
    · exact Or.inr h2
  rcases hs.subset_or_subset
      (isOpen_lt continuous_subtype_val continuous_const)
      (isOpen_lt continuous_const continuous_subtype_val)
      (Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt.mpr hz1.le hz2) hsub with hsU | hsV
  · exact not_lt.mpr (hsU hy).le hqy
  · exact not_lt.mpr (hsV hx).le hxq

end Papers.arxiv_2012_13998
