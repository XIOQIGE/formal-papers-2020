module
/- Source paper attribution (adapted work):
   Authors: K. Mahesh Krishna, P. Sam Johnson.
   Title: "Factorable Weak Operator-Valued Frames", arXiv:2011.05875 (v1),
   https://arxiv.org/abs/2011.05875. Copyright (c) 2020 K. Mahesh Krishna, P. Sam Johnson.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Adaptation notice: this Lean 4 formalization is an AI-generated adaptation of the
   source preprint; no endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2011_05875.TensorAndOVF
import Mathlib.Analysis.PSeries

/-!
# Sequential Weak Operator-Valued Frames and Factorable Weak OVFs

Sequential weak operator-valued frames (`IsWeakOVF`), optimal frame bounds, canonical duals,
Proposition 2.3 (partial-sum identity, repaired `tsum` / sequential forms, and explicit divergence
counterexample), Theorem 2.4 (`\label{CANONICALDUALFRAMEPROPERTYOPERATORVERSIONWEAK}`), and
Section 2 Part B: factorable weak OVFs (`IsFactorableWeakOVF`), Example 2.6, Theorem 2.7,
Riesz/orthonormal factorable weak OVFs (`IsRieszFactorableWeakOVF`,
`IsOrthonormalFactorableWeakOVF`), Lemma 2.11 (`\label{DILATIONLEMMA}`), and factorable
canonical duals and Parseval normalizations for `arXiv:2011.05875v1`.

## Main declarations

- Sequential weak OVFs and bounds: `IsWeakOVF`, `seqWeakOVFFrameOp`, `IsParsevalWeakOVF`,
  `IsWeakOVFLowerBound`, `IsWeakOVFUpperBound`, `IsWeakOVFWithBounds`,
  `optimalWeakOVFLowerBound`, `optimalWeakOVFUpperBound`, `IsDualWeakOVF`,
  `canonicalDualWeakOVFA`, `canonicalDualWeakOVFPsi`, `prop23CounterexampleA`,
  `prop23CounterexamplePsi`.
- Factorable weak OVFs, Riesz/orthonormal OVFs, and counterexamples:
  `ovfFrameOp`, `IsFactorableWeakOVF`, `IsParsevalFactorableWeakOVF`, `ovfIdempotent`,
  `nonFactorableExampleA`, `nonFactorableExamplePsi`, `IsRieszFactorableWeakOVF`,
  `IsOrthonormalFactorableWeakOVF`, `factorableCanonicalDualA`,
  `factorableCanonicalDualPsi`.

## Source correspondence

From `FACTORABLE.tex` Section 2:

- Part A (Definitions 2.1–2.2, Proposition 2.3, Theorem 2.4): `IsWeakOVF`,
  `seqWeakOVFFrameOp`, `IsParsevalWeakOVF`, optimal frame bounds, `IsDualWeakOVF`,
  `canonicalDualWeakOVFA`, `canonicalDualWeakOVFPsi`, Proposition 2.3 identities and
  convergence example, and Theorem 2.4.
- Part B (Definition 2.5, Example 2.6, Theorem 2.7, Definition 2.8, Lemma 2.11):
  `ovfFrameOp`, `IsFactorableWeakOVF`, `IsParsevalFactorableWeakOVF`, `ovfIdempotent`,
  `nonFactorableExampleA`, `nonFactorableExamplePsi`, `IsRieszFactorableWeakOVF`,
  `IsOrthonormalFactorableWeakOVF`, `IsFactorableWeakOVF.isClosed_range_ovfAnalysis`, and
  factorable canonical duals / Parseval normalizations.

## Formalization notes

- Proposition 2.3: for general weak OVFs, sequential synthesis convergence alone does not imply
  convergence of `∑ ⟨y_n, z_n⟩` (see `prop23Counterexample_not_summable`). We formalize the
  unconditional partial-sum difference identity, the infinite-series forms under explicit
  convergence hypotheses, and automatic `Memℓp` summability for factorable weak OVFs.
- Theorem 2.4(iii): `IsWeakOVF.optimalBounds_canonicalDual` assumes `[Nontrivial H]` since optimal
  positive frame bounds are degenerate on `H = {0}`; parts (i)–(ii) hold unconditionally.
- Theorem 2.7: formalized under `IsFactorableWeakOVF A Ψ` (matching Definition 2.5 and Example 2.6,
  `nonFactorableExample_isWeakOVF_not_isFactorable`). See `README.md` for details.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

private lemma opNorm_pos_of_isUnit {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] [Nontrivial H] {T : H →L[𝕜] H} (hT : IsUnit T) : 0 < ‖T‖ := by
  refine lt_of_le_of_ne (norm_nonneg T) (Ne.symm ?_)
  intro h0
  rw [ContinuousLinearMap.opNorm_zero_iff] at h0
  obtain ⟨u, hu⟩ := hT
  have h01 : (0 : H →L[𝕜] H) = 1 := by
    calc (0 : H →L[𝕜] H) = (u : H →L[𝕜] H) * (u⁻¹ : (H →L[𝕜] H)ˣ) := by rw [hu, h0, zero_mul]
      _ = 1 := by exact_mod_cast u.mul_inv
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact hx (congr_arg (fun S : H →L[𝕜] H ↦ S x) h01).symm

/-! ### 1. Section 2 Part A: Sequential Weak OVFs, Bounds, and Canonical Duals -/

section WeakOVFSection

variable {𝕜 H H₀ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [CompleteSpace H] [CompleteSpace H₀]

/-- A pair `(A, Ψ)` of operator sequences `ℕ → H →L[𝕜] H₀` is a weak operator-valued frame
(weak OVF) if `∑_{n=0}^∞ Ψₙ^* Aₙ` converges sequentially in SOT to a bounded invertible operator
`S_{A, Ψ}`. -/
def IsWeakOVF (A Ψ : ℕ → H →L[𝕜] H₀) : Prop :=
  ∃ S : H →L[𝕜] H, IsUnit S ∧ HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) S

/-- Definitional equation for `IsWeakOVF`. -/
theorem isWeakOVF_def (A Ψ : ℕ → H →L[𝕜] H₀) :
    IsWeakOVF A Ψ =
      ∃ S : H →L[𝕜] H, IsUnit S ∧ HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) S := by rfl

/-- Characterization of `IsWeakOVF`. -/
@[simp, grind =] theorem isWeakOVF_iff {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsWeakOVF A Ψ ↔
      ∃ S : H →L[𝕜] H, IsUnit S ∧ HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) S := by rfl

/-- The sequential weak OVF frame operator `S_{A, Ψ} : H →L[𝕜] H`, equal to the unique sequential
SOT limit of `∑_{n=0}^∞ Ψₙ^* Aₙ` when it exists, and `0` otherwise. -/
noncomputable def seqWeakOVFFrameOp (A Ψ : ℕ → H →L[𝕜] H₀) : H →L[𝕜] H := by
  classical
  exact if h : ∃ S : H →L[𝕜] H, HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) S
    then h.choose else 0

/-- When `∑_{n=0}^∞ Ψₙ^* Aₙ` converges sequentially in SOT to some `S`, it converges to
`seqWeakOVFFrameOp A Ψ`. -/
theorem hasSeqSOTSum_seqWeakOVFFrameOp {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : ∃ S : H →L[𝕜] H, HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) S) :
    HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (seqWeakOVFFrameOp A Ψ) := by
  classical
  simp only [seqWeakOVFFrameOp]
  split_ifs with h'
  · exact h'.choose_spec
  · exact (h' h).elim

/-- Uniqueness: any sequential SOT limit `S` of `∑_{n=0}^∞ Ψₙ^* Aₙ` equals
`seqWeakOVFFrameOp A Ψ`. -/
theorem eq_seqWeakOVFFrameOp_of_hasSeqSOTSum {A Ψ : ℕ → H →L[𝕜] H₀} {S : H →L[𝕜] H}
    (hS : HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) S) :
    S = seqWeakOVFFrameOp A Ψ :=
  hS.unique (hasSeqSOTSum_seqWeakOVFFrameOp ⟨S, hS⟩)

/-- For a weak OVF `(A, Ψ)`, `seqWeakOVFFrameOp A Ψ` satisfies `HasSeqSOTSum`. -/
theorem IsWeakOVF.hasSeqSOTSum {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsWeakOVF A Ψ) :
    HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (seqWeakOVFFrameOp A Ψ) :=
  let ⟨S, _, hS⟩ := h; hasSeqSOTSum_seqWeakOVFFrameOp ⟨S, hS⟩

/-- For a weak OVF `(A, Ψ)`, `seqWeakOVFFrameOp A Ψ` is invertible (`IsUnit`). -/
theorem IsWeakOVF.isUnit_seqWeakOVFFrameOp {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsWeakOVF A Ψ) :
    IsUnit (seqWeakOVFFrameOp A Ψ) := by
  obtain ⟨S, huS, hS⟩ := h
  rwa [← eq_seqWeakOVFFrameOp_of_hasSeqSOTSum hS]

/-- Characterization of `IsWeakOVF A Ψ` via `seqWeakOVFFrameOp A Ψ`. -/
theorem isWeakOVF_iff_seqWeakOVFFrameOp {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsWeakOVF A Ψ ↔
      IsUnit (seqWeakOVFFrameOp A Ψ) ∧
        HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (seqWeakOVFFrameOp A Ψ) :=
  ⟨fun h ↦ ⟨h.isUnit_seqWeakOVFFrameOp, h.hasSeqSOTSum⟩,
   fun ⟨hu, hs⟩ ↦ ⟨seqWeakOVFFrameOp A Ψ, hu, hs⟩⟩

/-- A pair `(A, Ψ)` is a Parseval weak OVF if `∑_{n=0}^∞ Ψₙ^* Aₙ` converges sequentially in SOT
to `id`. -/
def IsParsevalWeakOVF (A Ψ : ℕ → H →L[𝕜] H₀) : Prop :=
  HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (ContinuousLinearMap.id 𝕜 H)

/-- Definitional equation for `IsParsevalWeakOVF`. -/
theorem isParsevalWeakOVF_def (A Ψ : ℕ → H →L[𝕜] H₀) :
    IsParsevalWeakOVF A Ψ =
      HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (ContinuousLinearMap.id 𝕜 H) := by rfl

/-- Characterization of `IsParsevalWeakOVF`. -/
@[simp, grind =] theorem isParsevalWeakOVF_iff {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsParsevalWeakOVF A Ψ ↔
      HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (ContinuousLinearMap.id 𝕜 H) := by rfl

/-- Every Parseval weak OVF is a weak OVF. -/
theorem IsParsevalWeakOVF.isWeakOVF {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsParsevalWeakOVF A Ψ) :
    IsWeakOVF A Ψ :=
  ⟨ContinuousLinearMap.id 𝕜 H, isUnit_one, h⟩

/-- For a Parseval weak OVF `(A, Ψ)`, `seqWeakOVFFrameOp A Ψ = ContinuousLinearMap.id 𝕜 H`. -/
theorem IsParsevalWeakOVF.seqWeakOVFFrameOp_eq_id {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsParsevalWeakOVF A Ψ) :
    seqWeakOVFFrameOp A Ψ = ContinuousLinearMap.id 𝕜 H :=
  (eq_seqWeakOVFFrameOp_of_hasSeqSOTSum h).symm

/-- Lower frame bound `a > 0` for a sequential weak OVF: `∀ h, a * ‖h‖ ≤ ‖S_{A, Ψ} h‖`. -/
def IsWeakOVFLowerBound (A Ψ : ℕ → H →L[𝕜] H₀) (a : ℝ) : Prop :=
  0 < a ∧ ∀ h : H, a * ‖h‖ ≤ ‖seqWeakOVFFrameOp A Ψ h‖

/-- Definitional equation for `IsWeakOVFLowerBound`. -/
theorem isWeakOVFLowerBound_def (A Ψ : ℕ → H →L[𝕜] H₀) (a : ℝ) :
    IsWeakOVFLowerBound A Ψ a =
      (0 < a ∧ ∀ h : H, a * ‖h‖ ≤ ‖seqWeakOVFFrameOp A Ψ h‖) := by rfl

/-- Characterization of `IsWeakOVFLowerBound`. -/
@[simp, grind =] theorem isWeakOVFLowerBound_iff {A Ψ : ℕ → H →L[𝕜] H₀} {a : ℝ} :
    IsWeakOVFLowerBound A Ψ a ↔ 0 < a ∧ ∀ h : H, a * ‖h‖ ≤ ‖seqWeakOVFFrameOp A Ψ h‖ := by rfl

/-- Upper frame bound `b > 0` for a sequential weak OVF: `∀ h, ‖S_{A, Ψ} h‖ ≤ b * ‖h‖`. -/
def IsWeakOVFUpperBound (A Ψ : ℕ → H →L[𝕜] H₀) (b : ℝ) : Prop :=
  0 < b ∧ ∀ h : H, ‖seqWeakOVFFrameOp A Ψ h‖ ≤ b * ‖h‖

/-- Definitional equation for `IsWeakOVFUpperBound`. -/
theorem isWeakOVFUpperBound_def (A Ψ : ℕ → H →L[𝕜] H₀) (b : ℝ) :
    IsWeakOVFUpperBound A Ψ b =
      (0 < b ∧ ∀ h : H, ‖seqWeakOVFFrameOp A Ψ h‖ ≤ b * ‖h‖) := by rfl

/-- Characterization of `IsWeakOVFUpperBound`. -/
@[simp, grind =] theorem isWeakOVFUpperBound_iff {A Ψ : ℕ → H →L[𝕜] H₀} {b : ℝ} :
    IsWeakOVFUpperBound A Ψ b ↔ 0 < b ∧ ∀ h : H, ‖seqWeakOVFFrameOp A Ψ h‖ ≤ b * ‖h‖ := by rfl

/-- Weak OVF `(A, Ψ)` with lower and upper frame bounds `a` and `b`. -/
def IsWeakOVFWithBounds (A Ψ : ℕ → H →L[𝕜] H₀) (a b : ℝ) : Prop :=
  IsWeakOVF A Ψ ∧ IsWeakOVFLowerBound A Ψ a ∧ IsWeakOVFUpperBound A Ψ b

/-- Definitional equation for `IsWeakOVFWithBounds`. -/
theorem isWeakOVFWithBounds_def (A Ψ : ℕ → H →L[𝕜] H₀) (a b : ℝ) :
    IsWeakOVFWithBounds A Ψ a b =
      (IsWeakOVF A Ψ ∧ IsWeakOVFLowerBound A Ψ a ∧ IsWeakOVFUpperBound A Ψ b) := by rfl

/-- Characterization of `IsWeakOVFWithBounds`. -/
@[simp, grind =] theorem isWeakOVFWithBounds_iff {A Ψ : ℕ → H →L[𝕜] H₀} {a b : ℝ} :
    IsWeakOVFWithBounds A Ψ a b ↔
      IsWeakOVF A Ψ ∧ IsWeakOVFLowerBound A Ψ a ∧ IsWeakOVFUpperBound A Ψ b := by rfl

/-- Optimal lower frame bound `sSup {a : ℝ | IsWeakOVFLowerBound A Ψ a}`. -/
noncomputable def optimalWeakOVFLowerBound (A Ψ : ℕ → H →L[𝕜] H₀) : ℝ :=
  sSup {a : ℝ | IsWeakOVFLowerBound A Ψ a}

/-- Optimal upper frame bound `sInf {b : ℝ | IsWeakOVFUpperBound A Ψ b}`. -/
noncomputable def optimalWeakOVFUpperBound (A Ψ : ℕ → H →L[𝕜] H₀) : ℝ :=
  sInf {b : ℝ | IsWeakOVFUpperBound A Ψ b}

/-- Canonical bounds `(‖S⁻¹‖⁻¹, ‖S‖)` hold for every weak OVF on a nontrivial Hilbert space. -/
theorem IsWeakOVF.isWeakOVFWithBounds_canonical [Nontrivial H] {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) :
    IsWeakOVFWithBounds A Ψ (‖Ring.inverse (seqWeakOVFFrameOp A Ψ)‖⁻¹)
      ‖seqWeakOVFFrameOp A Ψ‖ := by
  have hu := h.isUnit_seqWeakOVFFrameOp
  have hSpos : 0 < ‖seqWeakOVFFrameOp A Ψ‖ := opNorm_pos_of_isUnit hu
  have hSinv_pos : 0 < ‖Ring.inverse (seqWeakOVFFrameOp A Ψ)‖ :=
    opNorm_pos_of_isUnit hu.ringInverse
  refine ⟨h, ⟨inv_pos.mpr hSinv_pos, fun x ↦ ?_⟩,
    ⟨hSpos, fun x ↦ (seqWeakOVFFrameOp A Ψ).le_opNorm x⟩⟩
  rw [inv_mul_le_iff₀ hSinv_pos]
  exact norm_le_norm_ringInverse_mul_norm_apply hu x

/-- Nonemptiness and upper boundedness of the set of lower frame bounds. -/
theorem IsWeakOVF.lowerBoundSet_nonempty_bddAbove [Nontrivial H] {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) :
    ({a : ℝ | IsWeakOVFLowerBound A Ψ a}).Nonempty ∧
      BddAbove {a : ℝ | IsWeakOVFLowerBound A Ψ a} := by
  refine ⟨⟨‖Ring.inverse (seqWeakOVFFrameOp A Ψ)‖⁻¹, h.isWeakOVFWithBounds_canonical.2.1⟩, ?_⟩
  refine ⟨‖Ring.inverse (seqWeakOVFFrameOp A Ψ)‖⁻¹, fun a ⟨ha_pos, ha_le⟩ ↦ ?_⟩
  have hSinv_pos : 0 < ‖Ring.inverse (seqWeakOVFFrameOp A Ψ)‖ :=
    opNorm_pos_of_isUnit h.isUnit_seqWeakOVFFrameOp.ringInverse
  rw [le_inv_comm₀ ha_pos hSinv_pos]
  exact norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr ha_pos.le) fun x ↦
    (le_inv_mul_iff₀ ha_pos).mpr (ha_le x)

/-- Nonemptiness and lower boundedness of the set of upper frame bounds. -/
theorem IsWeakOVF.upperBoundSet_nonempty_bddBelow [Nontrivial H] {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) :
    ({b : ℝ | IsWeakOVFUpperBound A Ψ b}).Nonempty ∧
      BddBelow {b : ℝ | IsWeakOVFUpperBound A Ψ b} :=
  ⟨⟨‖seqWeakOVFFrameOp A Ψ‖, h.isWeakOVFWithBounds_canonical.2.2⟩,
   ⟨0, fun _ ⟨hb_pos, _⟩ ↦ hb_pos.le⟩⟩

/-- Exact formula for the optimal lower frame bound: `optimalWeakOVFLowerBound A Ψ = ‖S⁻¹‖⁻¹`. -/
theorem IsWeakOVF.optimalWeakOVFLowerBound_eq [Nontrivial H] {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) :
    optimalWeakOVFLowerBound A Ψ = ‖Ring.inverse (seqWeakOVFFrameOp A Ψ)‖⁻¹ := by
  obtain ⟨hne, hbdd⟩ := h.lowerBoundSet_nonempty_bddAbove
  refine le_antisymm ?_ (le_csSup hbdd h.isWeakOVFWithBounds_canonical.2.1)
  refine csSup_le hne fun a ⟨ha_pos, ha_le⟩ ↦ ?_
  have hSinv_pos : 0 < ‖Ring.inverse (seqWeakOVFFrameOp A Ψ)‖ :=
    opNorm_pos_of_isUnit h.isUnit_seqWeakOVFFrameOp.ringInverse
  rw [le_inv_comm₀ ha_pos hSinv_pos]
  exact norm_ringInverse_le_of_forall_norm_le (inv_nonneg.mpr ha_pos.le) fun x ↦
    (le_inv_mul_iff₀ ha_pos).mpr (ha_le x)

/-- Exact formula for the optimal upper frame bound: `optimalWeakOVFUpperBound A Ψ = ‖S‖`. -/
theorem IsWeakOVF.optimalWeakOVFUpperBound_eq [Nontrivial H] {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) :
    optimalWeakOVFUpperBound A Ψ = ‖seqWeakOVFFrameOp A Ψ‖ := by
  obtain ⟨hne, hbdd⟩ := h.upperBoundSet_nonempty_bddBelow
  refine le_antisymm (csInf_le hbdd h.isWeakOVFWithBounds_canonical.2.2) ?_
  refine le_csInf hne fun b ⟨hb_pos, hb_le⟩ ↦ ?_
  exact ContinuousLinearMap.opNorm_le_bound _ hb_pos.le hb_le

/-- Positivity of optimal bounds on a nontrivial Hilbert space. -/
theorem IsWeakOVF.optimalBounds_pos [Nontrivial H] {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsWeakOVF A Ψ) :
    0 < optimalWeakOVFLowerBound A Ψ ∧ 0 < optimalWeakOVFUpperBound A Ψ := by
  rw [h.optimalWeakOVFLowerBound_eq, h.optimalWeakOVFUpperBound_eq]
  exact ⟨inv_pos.mpr (opNorm_pos_of_isUnit h.isUnit_seqWeakOVFFrameOp.ringInverse),
    opNorm_pos_of_isUnit h.isUnit_seqWeakOVFFrameOp⟩

/-- A weak OVF `(B, Φ)` is dual to a weak OVF `(A, Ψ)` if `∑ Ψₙ^* Bₙ = I_H` and `∑ Φₙ^* Aₙ = I_H`
sequentially in SOT. -/
def IsDualWeakOVF (A Ψ B Φ : ℕ → H →L[𝕜] H₀) : Prop :=
  IsWeakOVF A Ψ ∧ IsWeakOVF B Φ ∧
    HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (B n)) (ContinuousLinearMap.id 𝕜 H) ∧
    HasSeqSOTSum (fun n ↦ (Φ n).adjoint.comp (A n)) (ContinuousLinearMap.id 𝕜 H)

/-- Definitional equation for `IsDualWeakOVF`. -/
theorem isDualWeakOVF_def (A Ψ B Φ : ℕ → H →L[𝕜] H₀) :
    IsDualWeakOVF A Ψ B Φ =
      (IsWeakOVF A Ψ ∧ IsWeakOVF B Φ ∧
        HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (B n)) (ContinuousLinearMap.id 𝕜 H) ∧
        HasSeqSOTSum (fun n ↦ (Φ n).adjoint.comp (A n)) (ContinuousLinearMap.id 𝕜 H)) := by rfl

/-- Characterization of `IsDualWeakOVF`. -/
@[simp, grind =] theorem isDualWeakOVF_iff {A Ψ B Φ : ℕ → H →L[𝕜] H₀} :
    IsDualWeakOVF A Ψ B Φ ↔
      IsWeakOVF A Ψ ∧ IsWeakOVF B Φ ∧
        HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (B n)) (ContinuousLinearMap.id 𝕜 H) ∧
        HasSeqSOTSum (fun n ↦ (Φ n).adjoint.comp (A n)) (ContinuousLinearMap.id 𝕜 H) := by rfl

/-- First component of the canonical dual weak OVF: `Ãₙ := Aₙ S_{A, Ψ}⁻¹`. -/
noncomputable def canonicalDualWeakOVFA (A Ψ : ℕ → H →L[𝕜] H₀) (n : ℕ) : H →L[𝕜] H₀ :=
  (A n).comp (Ring.inverse (seqWeakOVFFrameOp A Ψ))

/-- Definitional equation for `canonicalDualWeakOVFA`. -/
theorem canonicalDualWeakOVFA_def (A Ψ : ℕ → H →L[𝕜] H₀) (n : ℕ) :
    canonicalDualWeakOVFA A Ψ n = (A n).comp (Ring.inverse (seqWeakOVFFrameOp A Ψ)) := by rfl

/-- Pointwise evaluation of `canonicalDualWeakOVFA`. -/
@[simp, grind =] theorem canonicalDualWeakOVFA_apply (A Ψ : ℕ → H →L[𝕜] H₀) (n : ℕ) (h : H) :
    canonicalDualWeakOVFA A Ψ n h = A n (Ring.inverse (seqWeakOVFFrameOp A Ψ) h) := by rfl

/-- Second component of the canonical dual weak OVF: `Ψ̃ₙ := Ψₙ (S_{A, Ψ}⁻¹)^*`. -/
noncomputable def canonicalDualWeakOVFPsi (A Ψ : ℕ → H →L[𝕜] H₀) (n : ℕ) : H →L[𝕜] H₀ :=
  (Ψ n).comp (Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint

/-- Definitional equation for `canonicalDualWeakOVFPsi`. -/
theorem canonicalDualWeakOVFPsi_def (A Ψ : ℕ → H →L[𝕜] H₀) (n : ℕ) :
    canonicalDualWeakOVFPsi A Ψ n =
      (Ψ n).comp (Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint := by rfl

/-- Pointwise evaluation of `canonicalDualWeakOVFPsi`. -/
@[simp, grind =] theorem canonicalDualWeakOVFPsi_apply (A Ψ : ℕ → H →L[𝕜] H₀) (n : ℕ) (h : H) :
    canonicalDualWeakOVFPsi A Ψ n h =
      Ψ n ((Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h) := by rfl

/-- Sequential SOT convergence for `(canonicalDualWeakOVFA A Ψ, canonicalDualWeakOVFPsi A Ψ)`
to `S_{A, Ψ}⁻¹`. -/
theorem IsWeakOVF.hasSeqSOTSum_canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsWeakOVF A Ψ) :
    HasSeqSOTSum
      (fun n ↦ (canonicalDualWeakOVFPsi A Ψ n).adjoint.comp (canonicalDualWeakOVFA A Ψ n))
      (Ring.inverse (seqWeakOVFFrameOp A Ψ)) := by
  let S := seqWeakOVFFrameOp A Ψ
  have hu : IsUnit S := h.isUnit_seqWeakOVFFrameOp
  have hterm : ∀ n : ℕ,
      (canonicalDualWeakOVFPsi A Ψ n).adjoint.comp (canonicalDualWeakOVFA A Ψ n) =
        (Ring.inverse S).comp (((Ψ n).adjoint.comp (A n)).comp (Ring.inverse S)) := fun n ↦ by
    rw [canonicalDualWeakOVFA_def, canonicalDualWeakOVFPsi_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc]
  simp_rw [hterm]
  have hs := (h.hasSeqSOTSum.comp_right (Ring.inverse S)).comp_left (Ring.inverse S)
  have hid : (Ring.inverse S).comp (S.comp (Ring.inverse S)) = Ring.inverse S := by
    change (Ring.inverse S) * (S * Ring.inverse S) = Ring.inverse S
    rw [Ring.mul_inverse_cancel S hu, mul_one]
  rwa [hid] at hs

/-- Canonical dual of a weak OVF is a weak OVF. -/
theorem IsWeakOVF.canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsWeakOVF A Ψ) :
    IsWeakOVF (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) :=
  ⟨Ring.inverse (seqWeakOVFFrameOp A Ψ), h.isUnit_seqWeakOVFFrameOp.ringInverse,
    h.hasSeqSOTSum_canonicalDual⟩

/-- The frame operator of the canonical dual is `S_{A, Ψ}⁻¹`. -/
theorem IsWeakOVF.seqWeakOVFFrameOp_canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsWeakOVF A Ψ) :
    seqWeakOVFFrameOp (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) =
      Ring.inverse (seqWeakOVFFrameOp A Ψ) :=
  (eq_seqWeakOVFFrameOp_of_hasSeqSOTSum h.hasSeqSOTSum_canonicalDual).symm

/-- The canonical dual `(Ã, Ψ̃)` is dual to `(A, Ψ)`. -/
theorem IsWeakOVF.isDualWeakOVF_canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsWeakOVF A Ψ) :
    IsDualWeakOVF A Ψ (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) := by
  let S := seqWeakOVFFrameOp A Ψ
  have hu : IsUnit S := h.isUnit_seqWeakOVFFrameOp
  refine ⟨h, h.canonicalDual, ?_, ?_⟩
  · have hterm : ∀ n : ℕ, (Ψ n).adjoint.comp (canonicalDualWeakOVFA A Ψ n) =
        ((Ψ n).adjoint.comp (A n)).comp (Ring.inverse S) := fun n ↦ by
      rw [canonicalDualWeakOVFA_def, ContinuousLinearMap.comp_assoc]
    simp_rw [hterm]
    have hs := h.hasSeqSOTSum.comp_right (Ring.inverse S)
    have hid : S.comp (Ring.inverse S) = ContinuousLinearMap.id 𝕜 H :=
      Ring.mul_inverse_cancel S hu
    rwa [hid] at hs
  · have hterm : ∀ n : ℕ, (canonicalDualWeakOVFPsi A Ψ n).adjoint.comp (A n) =
        (Ring.inverse S).comp ((Ψ n).adjoint.comp (A n)) := fun n ↦ by
      rw [canonicalDualWeakOVFPsi_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
    simp_rw [hterm]
    have hs := h.hasSeqSOTSum.comp_left (Ring.inverse S)
    have hid : (Ring.inverse S).comp S = ContinuousLinearMap.id 𝕜 H :=
      Ring.inverse_mul_cancel S hu
    rwa [hid] at hs

/-! #### Proposition 2.3: Energy-Minimality Partial Sums, Repaired Series, and Counterexample -/

/-- For any weak OVF `(A, Ψ)` and `h : H`, the series `∑ ⟨Ψ̃ₙ h, Ãₙ h⟩` converges sequentially to
`⟪(S⁻¹)^* h, h⟫_𝕜`. -/
theorem IsWeakOVF.tendsto_sum_range_inner_canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsWeakOVF A Ψ) (h : H) :
    Tendsto (fun m : ℕ ↦
      ∑ n ∈ Finset.range m, ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜)
      atTop (𝓝 ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h, h⟫_𝕜) := by
  have hrewrite : ∀ m : ℕ,
      ∑ n ∈ Finset.range m, ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜 =
        ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h,
          ∑ n ∈ Finset.range m,
            ((Ψ n).adjoint.comp (A n)) (Ring.inverse (seqWeakOVFFrameOp A Ψ) h)⟫_𝕜 := fun m ↦ by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [canonicalDualWeakOVFPsi_apply, canonicalDualWeakOVFA_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hrewrite]
  have hs := (hasSeqSOTSum_iff.mp hAΨ.hasSeqSOTSum) (Ring.inverse (seqWeakOVFFrameOp A Ψ) h)
  have hid : seqWeakOVFFrameOp A Ψ (Ring.inverse (seqWeakOVFFrameOp A Ψ) h) = h :=
    apply_ringInverse_apply hAΨ.isUnit_seqWeakOVFFrameOp h
  rw [hid] at hs
  exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hs

/-- Unconditional partial-sum energy-minimality difference: without any convergence assumption on
`∑ ⟨yₙ, zₙ⟩`, if `∑ Aₙ^* yₙ = h` and `∑ Ψₙ^* zₙ = h` sequentially, then
`(∑_{n < m} ⟨yₙ, zₙ⟩) - (∑_{n < m} ⟨yₙ - Ψ̃ₙ h, zₙ - Ãₙ h⟩) → ⟪(S⁻¹)^* h, h⟫_𝕜`. -/
theorem IsWeakOVF.tendsto_sum_range_inner_sub_diff {A Ψ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsWeakOVF A Ψ) {y z : ℕ → H₀} {h : H}
    (hy : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint (y n)) atTop (𝓝 h))
    (hz : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (Ψ n).adjoint (z n)) atTop (𝓝 h)) :
    Tendsto (fun m : ℕ ↦
      (∑ n ∈ Finset.range m, ⟪y n, z n⟫_𝕜) -
        (∑ n ∈ Finset.range m,
          ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜))
      atTop (𝓝 ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h, h⟫_𝕜) := by
  have h1 : ∀ m : ℕ,
      (∑ n ∈ Finset.range m, ⟪y n, z n⟫_𝕜) -
        (∑ n ∈ Finset.range m,
          ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜) =
        ⟪∑ n ∈ Finset.range m, (A n).adjoint (y n), Ring.inverse (seqWeakOVFFrameOp A Ψ) h⟫_𝕜 +
        ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h,
          ∑ n ∈ Finset.range m, (Ψ n).adjoint (z n)⟫_𝕜 -
        (∑ n ∈ Finset.range m,
          ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜) := fun m ↦ by
    have hterm : ∀ n : ℕ,
        ⟪y n, z n⟫_𝕜 -
          ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜 =
          ⟪(A n).adjoint (y n), Ring.inverse (seqWeakOVFFrameOp A Ψ) h⟫_𝕜 +
          ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h, (Ψ n).adjoint (z n)⟫_𝕜 -
          ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜 := fun n ↦ by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, canonicalDualWeakOVFA_apply,
        canonicalDualWeakOVFPsi_apply, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right]
      ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_inner, inner_sum]
  simp_rw [h1]
  have hlim1 : Tendsto
      (fun m : ℕ ↦ ⟪∑ n ∈ Finset.range m, (A n).adjoint (y n),
        Ring.inverse (seqWeakOVFFrameOp A Ψ) h⟫_𝕜)
      atTop (𝓝 ⟪h, Ring.inverse (seqWeakOVFFrameOp A Ψ) h⟫_𝕜) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp hy
  have hlim2 : Tendsto
      (fun m : ℕ ↦ ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h,
        ∑ n ∈ Finset.range m, (Ψ n).adjoint (z n)⟫_𝕜)
      atTop (𝓝 ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h, h⟫_𝕜) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hz
  have hlim3 := hAΨ.tendsto_sum_range_inner_canonicalDual h
  have hadj : ⟪h, Ring.inverse (seqWeakOVFFrameOp A Ψ) h⟫_𝕜 =
      ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h, h⟫_𝕜 :=
    (ContinuousLinearMap.adjoint_inner_left (Ring.inverse (seqWeakOVFFrameOp A Ψ)) h h).symm
  have hlim := (hlim1.add hlim2).sub hlim3
  rwa [hadj, add_sub_cancel_right] at hlim

/-- Sequential limit energy-minimality identity: if `∑_{n=0}^∞ ⟨yₙ, zₙ⟩` converges sequentially
to `s`, then `∑_{n=0}^∞ ⟨yₙ - Ψ̃ₙ h, zₙ - Ãₙ h⟩` converges sequentially to
`s - ⟪(S⁻¹)^* h, h⟫_𝕜`. -/
theorem IsWeakOVF.tendsto_sum_range_inner_diff {A Ψ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsWeakOVF A Ψ) {y z : ℕ → H₀} {h : H} {s : 𝕜}
    (hy : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint (y n)) atTop (𝓝 h))
    (hz : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (Ψ n).adjoint (z n)) atTop (𝓝 h))
    (hyz : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ⟪y n, z n⟫_𝕜) atTop (𝓝 s)) :
    Tendsto (fun m : ℕ ↦
      ∑ n ∈ Finset.range m,
        ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜)
      atTop (𝓝 (s - ⟪(Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h, h⟫_𝕜)) := by
  have hdiff := hAΨ.tendsto_sum_range_inner_sub_diff hy hz
  have hlim := hyz.sub hdiff
  simpa only [sub_sub_cancel] using hlim

/-- Unconditional `tsum` energy-minimality identity under explicit summability hypotheses: when
`fun n ↦ ⟪y n, z n⟫_𝕜`, `fun n ↦ ⟪y n, Ãₙ h⟫_𝕜`, `fun n ↦ ⟪Ψ̃ₙ h, z n⟫_𝕜`, and
`fun n ↦ ⟪Ψ̃ₙ h, Ãₙ h⟫_𝕜` are `Summable`, the difference series is `Summable` and
`∑' n, ⟪y n, z n⟫_𝕜 = (∑' n, ⟪Ψ̃ₙ h, Ãₙ h⟫_𝕜) + ∑' n, ⟪y n - Ψ̃ₙ h, z n - Ãₙ h⟫_𝕜`. -/
theorem IsWeakOVF.tsum_inner_eq_add_tsum_inner_sub {A Ψ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsWeakOVF A Ψ) {y z : ℕ → H₀} {h : H}
    (hy : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint (y n)) atTop (𝓝 h))
    (hz : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (Ψ n).adjoint (z n)) atTop (𝓝 h))
    (hsum_yz : Summable (fun n : ℕ ↦ ⟪y n, z n⟫_𝕜))
    (hsum_y_dual : Summable (fun n : ℕ ↦ ⟪y n, canonicalDualWeakOVFA A Ψ n h⟫_𝕜))
    (hsum_dual_z : Summable (fun n : ℕ ↦ ⟪canonicalDualWeakOVFPsi A Ψ n h, z n⟫_𝕜))
    (hsum_dual : Summable (fun n : ℕ ↦
      ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜)) :
    Summable (fun n : ℕ ↦
      ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜) ∧
    (∑' n : ℕ, ⟪y n, z n⟫_𝕜) =
      (∑' n : ℕ, ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜) +
        (∑' n : ℕ, ⟪y n - canonicalDualWeakOVFPsi A Ψ n h,
          z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜) := by
  have hterm : (fun n : ℕ ↦
      ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜) =
      (fun n ↦ ⟪y n, z n⟫_𝕜 - ⟪y n, canonicalDualWeakOVFA A Ψ n h⟫_𝕜 -
        ⟪canonicalDualWeakOVFPsi A Ψ n h, z n⟫_𝕜 +
        ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜) := by
    funext n
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hsum_diff : Summable (fun n : ℕ ↦
      ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜) := by
    rw [hterm]
    exact ((hsum_yz.sub hsum_y_dual).sub hsum_dual_z).add hsum_dual
  refine ⟨hsum_diff, ?_⟩
  have h1 := tendsto_nhds_unique hsum_dual.hasSum.tendsto_sum_nat
    (hAΨ.tendsto_sum_range_inner_canonicalDual h)
  have h2 := tendsto_nhds_unique hsum_diff.hasSum.tendsto_sum_nat
    (hAΨ.tendsto_sum_range_inner_diff hy hz hsum_yz.hasSum.tendsto_sum_nat)
  rw [h1, h2, add_sub_cancel]

/-- First component of the canonical dual of the canonical dual `(Ã, Ψ̃)` equals `A`. -/
theorem IsWeakOVF.canonicalDualWeakOVFA_canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) (n : ℕ) :
    canonicalDualWeakOVFA (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) n = A n := by
  rw [canonicalDualWeakOVFA_def, h.seqWeakOVFFrameOp_canonicalDual,
    Ring.inverse_inverse h.isUnit_seqWeakOVFFrameOp, canonicalDualWeakOVFA_def,
    ContinuousLinearMap.comp_assoc]
  change (A n).comp (Ring.inverse (seqWeakOVFFrameOp A Ψ) * seqWeakOVFFrameOp A Ψ) = A n
  rw [Ring.inverse_mul_cancel _ h.isUnit_seqWeakOVFFrameOp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]

/-- Second component of the canonical dual of the canonical dual `(Ã, Ψ̃)` equals `Ψ`. -/
theorem IsWeakOVF.canonicalDualWeakOVFPsi_canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) (n : ℕ) :
    canonicalDualWeakOVFPsi (canonicalDualWeakOVFA A Ψ)
      (canonicalDualWeakOVFPsi A Ψ) n = Ψ n := by
  rw [canonicalDualWeakOVFPsi_def, h.seqWeakOVFFrameOp_canonicalDual,
    Ring.inverse_inverse h.isUnit_seqWeakOVFFrameOp, canonicalDualWeakOVFPsi_def,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.adjoint_comp]
  change (Ψ n).comp (seqWeakOVFFrameOp A Ψ * Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint = Ψ n
  rw [Ring.mul_inverse_cancel _ h.isUnit_seqWeakOVFFrameOp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]

/-- If `(A, Ψ)` has weak OVF bounds `(a, b)`, then its canonical dual `(Ã, Ψ̃)` has weak OVF
bounds `(1 / b, 1 / a)`. -/
theorem IsWeakOVFWithBounds.canonicalDual {A Ψ : ℕ → H →L[𝕜] H₀} {a b : ℝ}
    (h : IsWeakOVFWithBounds A Ψ a b) :
    IsWeakOVFWithBounds (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ)
      (1 / b) (1 / a) := by
  obtain ⟨hweak, ⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩ := h
  refine ⟨hweak.canonicalDual, ⟨one_div_pos.mpr hb_pos, fun x ↦ ?_⟩,
    ⟨one_div_pos.mpr ha_pos, fun x ↦ ?_⟩⟩
  · rw [hweak.seqWeakOVFFrameOp_canonicalDual]
    have hS : seqWeakOVFFrameOp A Ψ (Ring.inverse (seqWeakOVFFrameOp A Ψ) x) = x :=
      apply_ringInverse_apply hweak.isUnit_seqWeakOVFFrameOp x
    have hupp := hb_le (Ring.inverse (seqWeakOVFFrameOp A Ψ) x)
    rw [hS] at hupp
    rw [one_div, inv_mul_le_iff₀ hb_pos]
    exact hupp.trans (by ring_nf; rfl)
  · rw [hweak.seqWeakOVFFrameOp_canonicalDual]
    have hS : seqWeakOVFFrameOp A Ψ (Ring.inverse (seqWeakOVFFrameOp A Ψ) x) = x :=
      apply_ringInverse_apply hweak.isUnit_seqWeakOVFFrameOp x
    have hlow := ha_le (Ring.inverse (seqWeakOVFFrameOp A Ψ) x)
    rw [hS] at hlow
    rw [one_div, le_inv_mul_iff₀ ha_pos]
    exact hlow

/-- On a nontrivial Hilbert space, if `a = optimalWeakOVFLowerBound A Ψ` and
`b = optimalWeakOVFUpperBound A Ψ`, then `1 / b` and `1 / a` are the optimal frame bounds for the
canonical dual `(Ã, Ψ̃)`. -/
theorem IsWeakOVF.optimalBounds_canonicalDual [Nontrivial H] {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsWeakOVF A Ψ) :
    1 / optimalWeakOVFUpperBound A Ψ =
        optimalWeakOVFLowerBound (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) ∧
      1 / optimalWeakOVFLowerBound A Ψ =
        optimalWeakOVFUpperBound (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) := by
  have h1 : optimalWeakOVFLowerBound (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) =
      1 / optimalWeakOVFUpperBound A Ψ := by
    rw [h.canonicalDual.optimalWeakOVFLowerBound_eq, h.optimalWeakOVFUpperBound_eq,
      h.seqWeakOVFFrameOp_canonicalDual, Ring.inverse_inverse h.isUnit_seqWeakOVFFrameOp, one_div]
  have h2 : optimalWeakOVFUpperBound (canonicalDualWeakOVFA A Ψ) (canonicalDualWeakOVFPsi A Ψ) =
      1 / optimalWeakOVFLowerBound A Ψ := by
    rw [h.canonicalDual.optimalWeakOVFUpperBound_eq, h.optimalWeakOVFLowerBound_eq,
      h.seqWeakOVFFrameOp_canonicalDual, one_div, inv_inv]
  exact ⟨h1.symm, h2.symm⟩

end WeakOVFSection

section Prop23Counterexample

/-- First sequence of the weak-OVF divergence counterexample on `ℂ`: `A₀ = I`, `A_{n+1} = 0`. -/
noncomputable def prop23CounterexampleA : ℕ → ℂ →L[ℂ] ℂ
  | 0 => ContinuousLinearMap.id ℂ ℂ
  | _ + 1 => 0

/-- Second sequence of the weak-OVF divergence counterexample on `ℂ`: `Ψ₀ = I`, `Ψ_{n+1} = 0`. -/
noncomputable def prop23CounterexamplePsi : ℕ → ℂ →L[ℂ] ℂ := prop23CounterexampleA

/-- `(prop23CounterexampleA, prop23CounterexamplePsi)` is a Parseval weak OVF (hence weak OVF), and
the sequence `y_n = z_n = 1` satisfies `∑ A_n^* y_n = 1` and `∑ Ψ_n^* z_n = 1`, yet
`fun n ↦ ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ` is not summable and diverges sequentially. -/
theorem prop23Counterexample_not_summable :
    IsParsevalWeakOVF prop23CounterexampleA prop23CounterexamplePsi ∧
      IsWeakOVF prop23CounterexampleA prop23CounterexamplePsi ∧
      Tendsto (fun m : ℕ ↦
        ∑ n ∈ Finset.range m, (prop23CounterexampleA n).adjoint (1 : ℂ)) atTop (𝓝 (1 : ℂ)) ∧
      Tendsto (fun m : ℕ ↦
        ∑ n ∈ Finset.range m, (prop23CounterexamplePsi n).adjoint (1 : ℂ)) atTop (𝓝 (1 : ℂ)) ∧
      ¬ Summable (fun _ : ℕ ↦ ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) ∧
      ¬ ∃ s : ℂ, Tendsto (fun m : ℕ ↦ ∑ _ ∈ Finset.range m, ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)
        atTop (𝓝 s) := by
  have hparseval : IsParsevalWeakOVF prop23CounterexampleA prop23CounterexamplePsi := by
    rw [isParsevalWeakOVF_iff, hasSeqSOTSum_iff]
    intro x
    have hev : ∀ᶠ m in atTop,
        x = ∑ n ∈ Finset.range m, ((prop23CounterexamplePsi n).adjoint.comp
          (prop23CounterexampleA n)) x := by
      rw [eventually_atTop]
      refine ⟨1, fun m hm ↦ ?_⟩
      rw [eq_comm, Finset.sum_eq_single 0]
      · simp [prop23CounterexamplePsi, prop23CounterexampleA, ContinuousLinearMap.adjoint_id]
      · intro k _ hk0
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [prop23CounterexamplePsi, prop23CounterexampleA]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_le_iff.mp hm))).elim
    exact tendsto_const_nhds.congr' hev
  have hrep : Tendsto (fun m : ℕ ↦
      ∑ n ∈ Finset.range m, (prop23CounterexampleA n).adjoint (1 : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hev : ∀ᶠ m in atTop,
        (1 : ℂ) = ∑ n ∈ Finset.range m, (prop23CounterexampleA n).adjoint (1 : ℂ) := by
      rw [eventually_atTop]
      refine ⟨1, fun m hm ↦ ?_⟩
      rw [eq_comm, Finset.sum_eq_single 0]
      · simp [prop23CounterexampleA, ContinuousLinearMap.adjoint_id]
      · intro k _ hk0
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [prop23CounterexampleA]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_le_iff.mp hm))).elim
    exact tendsto_const_nhds.congr' hev
  have hnot_sum : ¬ Summable (fun _ : ℕ ↦ ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) := fun hs ↦ by
    have h0 := hs.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0
    have h1 : (1 : ℂ) = 0 := tendsto_nhds_unique (by simp) h0
    exact one_ne_zero h1
  have hnot_seq : ¬ ∃ s : ℂ, Tendsto (fun m : ℕ ↦ ∑ _ ∈ Finset.range m, ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ)
      atTop (𝓝 s) := by
    rintro ⟨s, hs⟩
    have hnorm : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop (𝓝 ‖s‖) := by
      simpa using hs.norm
    have hle : ∀ m : ℕ, (m : ℝ) ≤ ‖s‖ := fun m ↦ by
      have hmono : Monotone (fun k : ℕ ↦ (k : ℝ)) := fun a b hab ↦ Nat.cast_le.mpr hab
      exact hmono.ge_of_tendsto hnorm m
    obtain ⟨M, hM⟩ := exists_nat_gt ‖s‖
    exact (lt_irrefl ‖s‖) (hM.trans_le (hle M))
  exact ⟨hparseval, hparseval.isWeakOVF, hrep, hrep, hnot_sum, hnot_seq⟩

end Prop23Counterexample

/-! ### 2. Section 2 Part B: Factorable Weak OVFs, Riesz/Orthonormal OVFs, and Counterexamples -/

section FactorableWeakOVFSection

variable {𝕜 H H₀ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [CompleteSpace H] [CompleteSpace H₀]

/-- The bounded linear mixed OVF frame operator `S_{A, Ψ} := θ_Ψ^* θ_A : H →L[𝕜] H`. -/
noncomputable def ovfFrameOp (A Ψ : ι → H →L[𝕜] H₀) : H →L[𝕜] H :=
  (ovfAnalysis Ψ).adjoint.comp (ovfAnalysis A)

/-- Definitional equation for `ovfFrameOp`. -/
theorem ovfFrameOp_def (A Ψ : ι → H →L[𝕜] H₀) :
    ovfFrameOp A Ψ = (ovfAnalysis Ψ).adjoint.comp (ovfAnalysis A) := by rfl

/-- Pointwise evaluation `ovfFrameOp A Ψ h = (ovfAnalysis Ψ).adjoint (ovfAnalysis A h)`. -/
@[simp, grind =] theorem ovfFrameOp_apply (A Ψ : ι → H →L[𝕜] H₀) (h : H) :
    ovfFrameOp A Ψ h = (ovfAnalysis Ψ).adjoint (ovfAnalysis A h) := by rfl

/-- Adjoint of `ovfFrameOp A Ψ` is `ovfFrameOp Ψ A`. -/
@[simp, grind =] theorem adjoint_ovfFrameOp (A Ψ : ι → H →L[𝕜] H₀) :
    (ovfFrameOp A Ψ).adjoint = ovfFrameOp Ψ A := by
  rw [ovfFrameOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ← ovfFrameOp_def]

/-- Connection between `ovfFrameOp A Ψ` and `gMixedFrameCLM Ψ A`. -/
theorem ovfFrameOp_eq_gMixedFrameCLM (A Ψ : ι → H →L[𝕜] H₀) :
    ovfFrameOp A Ψ = gMixedFrameCLM Ψ A := by
  rw [ovfFrameOp_def, adjoint_ovfAnalysis_eq_gSynthesisCLM_comp, ovfAnalysis_def,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
      (ovfTensorEquivLp 𝕜 ι H₀).toLinearIsometry.toContinuousLinearMap]
  have hid : (ovfTensorEquivLp 𝕜 ι H₀).toLinearIsometry.toContinuousLinearMap.comp
      (ovfTensorEquivLp 𝕜 ι H₀).symm.toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (lp (fun _ : ι ↦ H₀) 2) := by
    ext c
    simp
  rw [hid, ContinuousLinearMap.id_comp, gMixedFrameCLM_def]

/-- Sequential SOT representation
`HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (ovfFrameOp A Ψ)` when `IsGBessel A` and
`IsGBessel Ψ`. -/
theorem hasSeqSOTSum_ovfFrameOp {A Ψ : ℕ → H →L[𝕜] H₀} (hA : IsGBessel A) (hΨ : IsGBessel Ψ) :
    HasSeqSOTSum (fun n ↦ (Ψ n).adjoint.comp (A n)) (ovfFrameOp A Ψ) := by
  rw [hasSeqSOTSum_iff]
  intro h
  rw [ovfFrameOp_eq_gMixedFrameCLM]
  exact (hasSum_gMixedFrameCLM hΨ hA h).tendsto_sum_nat

/-- A pair `(A, Ψ)` is a factorable weak OVF if both `A` and `Ψ` are g-Bessel families
(`ovfAnalysis A` and `ovfAnalysis Ψ` are well-defined bounded linear operators) and `ovfFrameOp A Ψ`
(`θ_Ψ^* θ_A`) is invertible (`IsUnit`). -/
def IsFactorableWeakOVF (A Ψ : ι → H →L[𝕜] H₀) : Prop :=
  IsGBessel A ∧ IsGBessel Ψ ∧ IsUnit (ovfFrameOp A Ψ)

/-- Definitional equation for `IsFactorableWeakOVF`. -/
theorem isFactorableWeakOVF_def (A Ψ : ι → H →L[𝕜] H₀) :
    IsFactorableWeakOVF A Ψ = (IsGBessel A ∧ IsGBessel Ψ ∧ IsUnit (ovfFrameOp A Ψ)) := by rfl

/-- Characterization of `IsFactorableWeakOVF`. -/
@[simp, grind =] theorem isFactorableWeakOVF_iff {A Ψ : ι → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ IsGBessel A ∧ IsGBessel Ψ ∧ IsUnit (ovfFrameOp A Ψ) := by rfl

/-- Symmetry of `IsFactorableWeakOVF`: `(A, Ψ)` is a factorable weak OVF iff `(Ψ, A)` is. -/
theorem isFactorableWeakOVF_comm {A Ψ : ι → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔ IsFactorableWeakOVF Ψ A := by
  simp only [isFactorableWeakOVF_iff, ← adjoint_ovfFrameOp A Ψ,
    ContinuousLinearMap.isUnit_adjoint_iff]
  tauto

/-- A pair `(A, Ψ)` is a Parseval factorable weak OVF if `A` and `Ψ` are g-Bessel families and
`ovfFrameOp A Ψ = id`. -/
def IsParsevalFactorableWeakOVF (A Ψ : ι → H →L[𝕜] H₀) : Prop :=
  IsGBessel A ∧ IsGBessel Ψ ∧ ovfFrameOp A Ψ = ContinuousLinearMap.id 𝕜 H

/-- Definitional equation for `IsParsevalFactorableWeakOVF`. -/
theorem isParsevalFactorableWeakOVF_def (A Ψ : ι → H →L[𝕜] H₀) :
    IsParsevalFactorableWeakOVF A Ψ =
      (IsGBessel A ∧ IsGBessel Ψ ∧ ovfFrameOp A Ψ = ContinuousLinearMap.id 𝕜 H) := by rfl

/-- Characterization of `IsParsevalFactorableWeakOVF`. -/
@[simp, grind =] theorem isParsevalFactorableWeakOVF_iff {A Ψ : ι → H →L[𝕜] H₀} :
    IsParsevalFactorableWeakOVF A Ψ ↔
      IsGBessel A ∧ IsGBessel Ψ ∧ ovfFrameOp A Ψ = ContinuousLinearMap.id 𝕜 H := by rfl

/-- Every Parseval factorable weak OVF is a factorable weak OVF. -/
theorem IsParsevalFactorableWeakOVF.isFactorableWeakOVF {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ) : IsFactorableWeakOVF A Ψ :=
  ⟨h.1, h.2.1, h.2.2 ▸ isUnit_one⟩

/-- Every factorable weak OVF on `ℕ` is a sequential weak OVF (`IsWeakOVF`) with
`seqWeakOVFFrameOp A Ψ = ovfFrameOp A Ψ`. -/
theorem IsFactorableWeakOVF.isWeakOVF {A Ψ : ℕ → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    IsWeakOVF A Ψ ∧ seqWeakOVFFrameOp A Ψ = ovfFrameOp A Ψ := by
  have hs := hasSeqSOTSum_ovfFrameOp h.1 h.2.1
  exact ⟨⟨ovfFrameOp A Ψ, h.2.2, hs⟩, (eq_seqWeakOVFFrameOp_of_hasSeqSOTSum hs).symm⟩

/-- Every Parseval factorable weak OVF on `ℕ` is a Parseval weak OVF. -/
theorem IsParsevalFactorableWeakOVF.isParsevalWeakOVF {A Ψ : ℕ → H →L[𝕜] H₀}
    (h : IsParsevalFactorableWeakOVF A Ψ) : IsParsevalWeakOVF A Ψ := by
  rw [isParsevalWeakOVF_iff, ← h.2.2]
  exact hasSeqSOTSum_ovfFrameOp h.1 h.2.1

/-- Unconditional series representation of `ovfFrameOp A Ψ` for any factorable weak OVF (and in
fact any pair of g-Bessel families). -/
theorem IsFactorableWeakOVF.hasSum_ovfFrameOp {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) (x : H) :
    HasSum (fun i : ι ↦ (Ψ i).adjoint (A i x)) (ovfFrameOp A Ψ x) := by
  rw [ovfFrameOp_eq_gMixedFrameCLM]
  exact hasSum_gMixedFrameCLM h.2.1 h.1 x

/-- Exact equivalence on `ℕ` between `IsFactorableWeakOVF` and the sequential weak-OVF definition
with well-defined bounded linear analysis operators `θ_A, θ_Ψ`. -/
theorem isFactorableWeakOVF_nat_iff {A Ψ : ℕ → H →L[𝕜] H₀} :
    IsFactorableWeakOVF A Ψ ↔
      IsWeakOVF A Ψ ∧
        (∃ θA : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
          ∀ h : H, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (A n h))
            atTop (𝓝 (θA h))) ∧
        (∃ θΨ : H →L[𝕜] HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) H₀,
          ∀ h : H, Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, ovfEmbed 𝕜 n (Ψ n h))
            atTop (𝓝 (θΨ h))) := by
  refine ⟨fun h ↦ ⟨h.isWeakOVF.1,
    exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mpr h.1,
    exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mpr h.2.1⟩, ?_⟩
  rintro ⟨hw, hθA, hθΨ⟩
  have hA := exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mp hθA
  have hΨ := exists_tendsto_sum_range_ovfEmbed_iff_isGBessel.mp hθΨ
  have heq : ovfFrameOp A Ψ = seqWeakOVFFrameOp A Ψ :=
    eq_seqWeakOVFFrameOp_of_hasSeqSOTSum (hasSeqSOTSum_ovfFrameOp hA hΨ)
  exact ⟨hA, hΨ, heq ▸ hw.isUnit_seqWeakOVFFrameOp⟩

/-- When `(A, Ψ)` is a factorable weak OVF on `ℕ` and `y, z` are `ℓ²` sequences
(`Memℓp y 2`, `Memℓp z 2`) satisfying `∑ Aₙ^* yₙ = h` and `∑ Ψₙ^* zₙ = h`, all inner-product
series are unconditionally `Summable` and satisfy
`∑' n, ⟪yₙ, zₙ⟫_𝕜 = (∑' n, ⟪Ψ̃ₙ h, Ãₙ h⟫_𝕜) + ∑' n, ⟪yₙ - Ψ̃ₙ h, zₙ - Ãₙ h⟫_𝕜`. -/
theorem IsFactorableWeakOVF.tsum_inner_eq_add_tsum_inner_sub {A Ψ : ℕ → H →L[𝕜] H₀}
    (hAΨ : IsFactorableWeakOVF A Ψ) {y z : ℕ → H₀}
    (hy_lp : Memℓp y 2) (hz_lp : Memℓp z 2) {h : H}
    (hy : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (A n).adjoint (y n)) atTop (𝓝 h))
    (hz : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, (Ψ n).adjoint (z n)) atTop (𝓝 h)) :
    Summable (fun n : ℕ ↦ ⟪y n, z n⟫_𝕜) ∧
    Summable (fun n : ℕ ↦
      ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜) ∧
    Summable (fun n : ℕ ↦
      ⟪y n - canonicalDualWeakOVFPsi A Ψ n h, z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜) ∧
    (∑' n : ℕ, ⟪y n, z n⟫_𝕜) =
      (∑' n : ℕ, ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜) +
        (∑' n : ℕ, ⟪y n - canonicalDualWeakOVFPsi A Ψ n h,
          z n - canonicalDualWeakOVFA A Ψ n h⟫_𝕜) := by
  have hw := hAΨ.isWeakOVF
  let y_lp : lp (fun _ : ℕ ↦ H₀) 2 := ⟨y, hy_lp⟩
  let z_lp : lp (fun _ : ℕ ↦ H₀) 2 := ⟨z, hz_lp⟩
  have hAt_mem : Memℓp (fun n ↦ canonicalDualWeakOVFA A Ψ n h) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have h_eq : (fun n : ℕ ↦ ‖canonicalDualWeakOVFA A Ψ n h‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun n ↦ ‖A n (Ring.inverse (seqWeakOVFFrameOp A Ψ) h)‖ ^ 2) := by
      funext n; simp [canonicalDualWeakOVFA_apply]
    rw [h_eq]
    exact hAΨ.1.summable _
  have hPsit_mem : Memℓp (fun n ↦ canonicalDualWeakOVFPsi A Ψ n h) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have h_eq : (fun n : ℕ ↦ ‖canonicalDualWeakOVFPsi A Ψ n h‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun n ↦ ‖Ψ n ((Ring.inverse (seqWeakOVFFrameOp A Ψ)).adjoint h)‖ ^ 2) := by
      funext n; simp [canonicalDualWeakOVFPsi_apply]
    rw [h_eq]
    exact hAΨ.2.1.summable _
  let a_lp : lp (fun _ : ℕ ↦ H₀) 2 := ⟨_, hAt_mem⟩
  let p_lp : lp (fun _ : ℕ ↦ H₀) 2 := ⟨_, hPsit_mem⟩
  have hsum_yz : Summable (fun n : ℕ ↦ ⟪y n, z n⟫_𝕜) := lp.summable_inner y_lp z_lp
  have hsum_y_dual : Summable (fun n : ℕ ↦ ⟪y n, canonicalDualWeakOVFA A Ψ n h⟫_𝕜) :=
    lp.summable_inner y_lp a_lp
  have hsum_dual_z : Summable (fun n : ℕ ↦ ⟪canonicalDualWeakOVFPsi A Ψ n h, z n⟫_𝕜) :=
    lp.summable_inner p_lp z_lp
  have hsum_dual : Summable (fun n : ℕ ↦
      ⟪canonicalDualWeakOVFPsi A Ψ n h, canonicalDualWeakOVFA A Ψ n h⟫_𝕜) :=
    lp.summable_inner p_lp a_lp
  obtain ⟨hsum_diff, heq⟩ := hw.1.tsum_inner_eq_add_tsum_inner_sub hy hz
    hsum_yz hsum_y_dual hsum_dual_z hsum_dual
  exact ⟨hsum_yz, hsum_dual, hsum_diff, heq⟩

/-- Canonical idempotent operator `P_{A, Ψ} := θ_A S_{A, Ψ}⁻¹ θ_Ψ^*` of a factorable weak OVF. -/
noncomputable def ovfIdempotent (A Ψ : ι → H →L[𝕜] H₀) :
    HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜]
      HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ :=
  (ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)

/-- Definitional equation for `ovfIdempotent`. -/
theorem ovfIdempotent_def (A Ψ : ι → H →L[𝕜] H₀) :
    ovfIdempotent A Ψ =
      (ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint) := by rfl

/-- Injectivity of `ovfAnalysis A` for any factorable weak OVF `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.injective_ovfAnalysis {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) : Function.Injective (ovfAnalysis A) := by
  intro h₁ h₂ hEq
  have h1 : ovfFrameOp A Ψ h₁ = ovfFrameOp A Ψ h₂ := by
    simp only [ovfFrameOp_apply, hEq]
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp h.2.2).1 h1

/-- Positive lower bound `c * ‖x‖ ≤ ‖ovfAnalysis A x‖` for any factorable weak OVF `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.exists_pos_mul_norm_le_ovfAnalysis {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖ovfAnalysis A x‖ := by
  let L : HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀ →L[𝕜] H :=
    (Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint
  have hL_left : L.comp (ovfAnalysis A) = ContinuousLinearMap.id 𝕜 H := by
    ext x
    change Ring.inverse (ovfFrameOp A Ψ) ((ovfFrameOp A Ψ) x) = x
    exact ringInverse_apply_apply h.2.2 x
  have hpos : 0 < ‖L‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg L) zero_lt_one
  refine ⟨(‖L‖ + 1)⁻¹, inv_pos.mpr hpos, fun x ↦ ?_⟩
  rw [inv_mul_le_iff₀ hpos]
  calc ‖x‖ = ‖L (ovfAnalysis A x)‖ := by
        rw [← ContinuousLinearMap.comp_apply, hL_left, ContinuousLinearMap.id_apply]
    _ ≤ ‖L‖ * ‖ovfAnalysis A x‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * ‖ovfAnalysis A x‖ := by
        gcongr; linarith

/-- Closed range of `ovfAnalysis A` for a factorable weak OVF `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.isClosed_range_ovfAnalysis {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) : IsClosed (Set.range (ovfAnalysis A)) := by
  obtain ⟨c, hc_pos, hlow⟩ := h.exists_pos_mul_norm_le_ovfAnalysis
  let cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hanti : AntilipschitzWith cNN⁻¹ (ovfAnalysis A) :=
    (ovfAnalysis A).antilipschitz_of_bound (K := cNN⁻¹) fun x ↦ by
      rw [NNReal.coe_inv]
      exact (le_inv_mul_iff₀ hc_pos).mpr (hlow x)
  exact hanti.isClosed_range (ovfAnalysis A).uniformContinuous

/-- Surjectivity of `(ovfAnalysis Ψ).adjoint` for any factorable weak OVF `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.surjective_adjoint_ovfAnalysis {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) : Function.Surjective (ovfAnalysis Ψ).adjoint := by
  intro y
  refine ⟨ovfAnalysis A (Ring.inverse (ovfFrameOp A Ψ) y), ?_⟩
  rw [← ovfFrameOp_apply, apply_ringInverse_apply h.2.2]

/-- `ovfIdempotent A Ψ` is an idempotent operator with range equal to
`LinearMap.range (ovfAnalysis A).toLinearMap`. -/
theorem IsFactorableWeakOVF.isIdempotentElem_ovfIdempotent {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsIdempotentElem (ovfIdempotent A Ψ) ∧
      LinearMap.range (ovfIdempotent A Ψ).toLinearMap =
        LinearMap.range (ovfAnalysis A).toLinearMap := by
  have hidem : IsIdempotentElem (ovfIdempotent A Ψ) := by
    rw [IsIdempotentElem, ovfIdempotent]
    change ((ovfAnalysis A).comp
        ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)).comp
        ((ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)) =
      (ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)
    calc ((ovfAnalysis A).comp
          ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)).comp
          ((ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint))
        = (ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
            ((ovfFrameOp A Ψ).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp
              (ovfAnalysis Ψ).adjoint))) := by
          simp only [ContinuousLinearMap.comp_assoc, ovfFrameOp_def]
      _ = (ovfAnalysis A).comp (((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfFrameOp A Ψ)).comp
            ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint) := by
          change (ovfAnalysis A).comp ((Ring.inverse (ovfFrameOp A Ψ) * ovfFrameOp A Ψ).comp
            ((Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint)) = _
          rw [Ring.inverse_mul_cancel _ h.2.2, ContinuousLinearMap.one_def,
            ContinuousLinearMap.id_comp]
  have hrange : LinearMap.range (ovfIdempotent A Ψ).toLinearMap =
      LinearMap.range (ovfAnalysis A).toLinearMap := by
    apply le_antisymm
    · rintro z ⟨w, rfl⟩
      exact ⟨(Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint w, rfl⟩
    · rintro z ⟨x, rfl⟩
      refine ⟨ovfAnalysis A x, ?_⟩
      change (ovfAnalysis A) ((Ring.inverse (ovfFrameOp A Ψ)) ((ovfFrameOp A Ψ) x)) =
        ovfAnalysis A x
      rw [ringInverse_apply_apply h.2.2]
  exact ⟨hidem, hrange⟩

/-- Left absorption `P_{A, Ψ} θ_A = θ_A` for a factorable weak OVF. -/
@[grind =] theorem IsFactorableWeakOVF.ovfIdempotent_comp_ovfAnalysis
    {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    (ovfIdempotent A Ψ).comp (ovfAnalysis A) = ovfAnalysis A := by
  rw [ovfIdempotent_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ovfFrameOp_def]
  change (ovfAnalysis A).comp (Ring.inverse (ovfFrameOp A Ψ) * ovfFrameOp A Ψ) = ovfAnalysis A
  rw [Ring.inverse_mul_cancel _ h.2.2, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- Right absorption `θ_Ψ^* P_{A, Ψ} = θ_Ψ^*` for a factorable weak OVF. -/
@[grind =] theorem IsFactorableWeakOVF.adjoint_ovfAnalysis_comp_ovfIdempotent
    {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    (ovfAnalysis Ψ).adjoint.comp (ovfIdempotent A Ψ) = (ovfAnalysis Ψ).adjoint := by
  rw [ovfIdempotent_def, ← ContinuousLinearMap.comp_assoc, ← ovfFrameOp_def,
    ← ContinuousLinearMap.comp_assoc]
  change (ovfFrameOp A Ψ * Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint =
    (ovfAnalysis Ψ).adjoint
  rw [Ring.mul_inverse_cancel _ h.2.2, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- Adjoint absorption `P_{A, Ψ}^* θ_Ψ = θ_Ψ` for a factorable weak OVF. -/
@[grind =] theorem IsFactorableWeakOVF.adjoint_ovfIdempotent_comp_ovfAnalysis_psi
    {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    (ovfIdempotent A Ψ).adjoint.comp (ovfAnalysis Ψ) = ovfAnalysis Ψ := by
  have hadj := congrArg ContinuousLinearMap.adjoint h.adjoint_ovfAnalysis_comp_ovfIdempotent
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using hadj

/-- A factorable weak OVF `(A, Ψ)` is a Riesz factorable weak OVF if `ovfIdempotent A Ψ = id`. -/
def IsRieszFactorableWeakOVF (A Ψ : ι → H →L[𝕜] H₀) : Prop :=
  IsFactorableWeakOVF A Ψ ∧
    ovfIdempotent A Ψ =
      ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)

/-- Definitional equation for `IsRieszFactorableWeakOVF`. -/
theorem isRieszFactorableWeakOVF_def (A Ψ : ι → H →L[𝕜] H₀) :
    IsRieszFactorableWeakOVF A Ψ =
      (IsFactorableWeakOVF A Ψ ∧
        ovfIdempotent A Ψ =
          ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀)) := by rfl

/-- Characterization of `IsRieszFactorableWeakOVF`. -/
@[simp, grind =] theorem isRieszFactorableWeakOVF_iff {A Ψ : ι → H →L[𝕜] H₀} :
    IsRieszFactorableWeakOVF A Ψ ↔
      IsFactorableWeakOVF A Ψ ∧
        ovfIdempotent A Ψ =
          ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) H₀) := by rfl

/-- `(A, Ψ)` is an orthonormal factorable weak OVF if it is both Parseval and Riesz. -/
def IsOrthonormalFactorableWeakOVF (A Ψ : ι → H →L[𝕜] H₀) : Prop :=
  IsParsevalFactorableWeakOVF A Ψ ∧ IsRieszFactorableWeakOVF A Ψ

/-- Definitional equation for `IsOrthonormalFactorableWeakOVF`. -/
theorem isOrthonormalFactorableWeakOVF_def (A Ψ : ι → H →L[𝕜] H₀) :
    IsOrthonormalFactorableWeakOVF A Ψ =
      (IsParsevalFactorableWeakOVF A Ψ ∧ IsRieszFactorableWeakOVF A Ψ) := by rfl

/-- Characterization of `IsOrthonormalFactorableWeakOVF`. -/
@[simp, grind =] theorem isOrthonormalFactorableWeakOVF_iff {A Ψ : ι → H →L[𝕜] H₀} :
    IsOrthonormalFactorableWeakOVF A Ψ ↔
      IsParsevalFactorableWeakOVF A Ψ ∧ IsRieszFactorableWeakOVF A Ψ := by rfl

/-- For a Riesz factorable weak OVF `(A, Ψ)`, both `ovfAnalysis A` and `(ovfAnalysis Ψ).adjoint`
are bijective. -/
theorem IsRieszFactorableWeakOVF.isUnit_ovfAnalysis {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsRieszFactorableWeakOVF A Ψ) :
    Function.Bijective (ovfAnalysis A) ∧ Function.Bijective (ovfAnalysis Ψ).adjoint := by
  refine ⟨⟨h.1.injective_ovfAnalysis, ?_⟩,
    ⟨?_, h.1.surjective_adjoint_ovfAnalysis⟩⟩
  · intro z
    refine ⟨(Ring.inverse (ovfFrameOp A Ψ)).comp (ovfAnalysis Ψ).adjoint z, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, ← ovfIdempotent_def, h.2,
      ContinuousLinearMap.id_apply]
  · intro z₁ z₂ hEq
    have hsub : (ovfAnalysis Ψ).adjoint (z₁ - z₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hid : ovfIdempotent A Ψ (z₁ - z₂) = z₁ - z₂ := by
      rw [h.2, ContinuousLinearMap.id_apply]
    rw [ovfIdempotent_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hsub, map_zero, map_zero] at hid
    exact sub_eq_zero.mp hid.symm

/-- First component of the factorable canonical dual `(Ã, Ψ̃)`: `Ãᵢ := Aᵢ S_{A, Ψ}⁻¹`. -/
noncomputable def factorableCanonicalDualA (A Ψ : ι → H →L[𝕜] H₀) (i : ι) : H →L[𝕜] H₀ :=
  (A i).comp (Ring.inverse (ovfFrameOp A Ψ))

/-- Second component of the factorable canonical dual `(Ã, Ψ̃)`: `Ψ̃ᵢ := Ψᵢ (S_{A, Ψ}⁻¹)^*`. -/
noncomputable def factorableCanonicalDualPsi (A Ψ : ι → H →L[𝕜] H₀) (i : ι) : H →L[𝕜] H₀ :=
  (Ψ i).comp (Ring.inverse (ovfFrameOp A Ψ)).adjoint

/-- Factorable canonical dual satisfies `IsFactorableWeakOVF` with frame operator `S_{A, Ψ}⁻¹` and
is Parseval-dual to `(A, Ψ)`. -/
theorem IsFactorableWeakOVF.canonicalDual {A Ψ : ι → H →L[𝕜] H₀} (h : IsFactorableWeakOVF A Ψ) :
    IsFactorableWeakOVF (factorableCanonicalDualA A Ψ) (factorableCanonicalDualPsi A Ψ) ∧
      ovfFrameOp (factorableCanonicalDualA A Ψ) (factorableCanonicalDualPsi A Ψ) =
        Ring.inverse (ovfFrameOp A Ψ) ∧
      ovfFrameOp (factorableCanonicalDualA A Ψ) Ψ = ContinuousLinearMap.id 𝕜 H ∧
      ovfFrameOp A (factorableCanonicalDualPsi A Ψ) = ContinuousLinearMap.id 𝕜 H := by
  let S := ovfFrameOp A Ψ
  have hu : IsUnit S := h.2.2
  have hA_dual := ovfAnalysis_comp h.1 (Ring.inverse S)
  have hPsi_dual := ovfAnalysis_comp h.2.1 (Ring.inverse S).adjoint
  have hframe : ovfFrameOp (factorableCanonicalDualA A Ψ) (factorableCanonicalDualPsi A Ψ) =
      Ring.inverse S := by
    rw [ovfFrameOp_def]
    change (ovfAnalysis (fun i ↦ (Ψ i).comp (Ring.inverse S).adjoint)).adjoint.comp
        (ovfAnalysis (fun i ↦ (A i).comp (Ring.inverse S))) = Ring.inverse S
    rw [hA_dual.2, hPsi_dual.2, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (ovfAnalysis Ψ).adjoint, ← ovfFrameOp_def]
    change Ring.inverse S * (S * Ring.inverse S) = Ring.inverse S
    rw [Ring.mul_inverse_cancel S hu, mul_one]
  have hdual1 : ovfFrameOp (factorableCanonicalDualA A Ψ) Ψ = ContinuousLinearMap.id 𝕜 H := by
    rw [ovfFrameOp_def]
    change (ovfAnalysis Ψ).adjoint.comp (ovfAnalysis (fun i ↦ (A i).comp (Ring.inverse S))) =
      ContinuousLinearMap.id 𝕜 H
    rw [hA_dual.2, ← ContinuousLinearMap.comp_assoc, ← ovfFrameOp_def]
    exact Ring.mul_inverse_cancel S hu
  have hdual2 : ovfFrameOp A (factorableCanonicalDualPsi A Ψ) = ContinuousLinearMap.id 𝕜 H := by
    rw [ovfFrameOp_def]
    change (ovfAnalysis (fun i ↦ (Ψ i).comp (Ring.inverse S).adjoint)).adjoint.comp
        (ovfAnalysis A) = ContinuousLinearMap.id 𝕜 H
    rw [hPsi_dual.2, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc, ← ovfFrameOp_def]
    exact Ring.inverse_mul_cancel S hu
  exact ⟨⟨hA_dual.1, hPsi_dual.1, hframe ▸ hu.ringInverse⟩, hframe, hdual1, hdual2⟩

/-- Parseval normalizations of a factorable weak OVF: `(Aᵢ S⁻¹, Ψᵢ)` and `(Aᵢ, Ψᵢ (S⁻¹)^*)` are
both Parseval factorable weak OVFs. -/
theorem IsFactorableWeakOVF.isParsevalFactorableWeakOVF_left_right {A Ψ : ι → H →L[𝕜] H₀}
    (h : IsFactorableWeakOVF A Ψ) :
    IsParsevalFactorableWeakOVF (factorableCanonicalDualA A Ψ) Ψ ∧
      IsParsevalFactorableWeakOVF A (factorableCanonicalDualPsi A Ψ) := by
  have hc := h.canonicalDual
  exact ⟨⟨hc.1.1, h.2.1, hc.2.2.1⟩, ⟨h.1, hc.1.2.1, hc.2.2.2⟩⟩

end FactorableWeakOVFSection

section Example26

/-- First sequence of the non-factorable weak-OVF witness on `ℂ`: `A_n x = (√(n + 1))⁻¹ x`. -/
noncomputable def nonFactorableExampleA (n : ℕ) : ℂ →L[ℂ] ℂ :=
  (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Second sequence of the non-factorable weak-OVF witness on `ℂ`: `Ψ₀ = I`, `Ψ_{n+1} = 0`. -/
noncomputable def nonFactorableExamplePsi : ℕ → ℂ →L[ℂ] ℂ
  | 0 => ContinuousLinearMap.id ℂ ℂ
  | _ + 1 => 0

/-- `(nonFactorableExampleA, nonFactorableExamplePsi)` is a Parseval weak OVF (hence a weak OVF),
yet `nonFactorableExampleA` is not a g-Bessel family (in fact
`∑_{n < m} ‖A_n 1‖² = ∑_{n < m} 1/(n+1) → ∞`), so
`(nonFactorableExampleA, nonFactorableExamplePsi)` is not factorable. -/
theorem nonFactorableExample_isWeakOVF_not_isFactorable :
    IsParsevalWeakOVF nonFactorableExampleA nonFactorableExamplePsi ∧
      IsWeakOVF nonFactorableExampleA nonFactorableExamplePsi ∧
      ¬ IsGBessel nonFactorableExampleA ∧
      ¬ IsFactorableWeakOVF nonFactorableExampleA nonFactorableExamplePsi ∧
      Tendsto (fun m : ℕ ↦ ‖∑ n ∈ Finset.range m, ovfEmbed ℂ n (nonFactorableExampleA n 1)‖ ^ 2)
        atTop atTop := by
  have hparseval : IsParsevalWeakOVF nonFactorableExampleA nonFactorableExamplePsi := by
    rw [isParsevalWeakOVF_iff, hasSeqSOTSum_iff]
    intro x
    have hev : ∀ᶠ m in atTop,
        x = ∑ n ∈ Finset.range m,
          ((nonFactorableExamplePsi n).adjoint.comp (nonFactorableExampleA n)) x := by
      rw [eventually_atTop]
      refine ⟨1, fun m hm ↦ ?_⟩
      rw [eq_comm, Finset.sum_eq_single 0]
      · simp [nonFactorableExamplePsi, nonFactorableExampleA, ContinuousLinearMap.adjoint_id]
      · intro k _ hk0
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [nonFactorableExamplePsi]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_le_iff.mp hm))).elim
    exact tendsto_const_nhds.congr' hev
  have hterm_norm : ∀ n : ℕ, ‖nonFactorableExampleA n (1 : ℂ)‖ ^ 2 = 1 / ((n : ℝ) + 1) := by
    intro n
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    rw [nonFactorableExampleA, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hn_pos.le, one_div]
  have hnot_bess : ¬ IsGBessel nonFactorableExampleA := by
    intro hb
    have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
      simpa only [hterm_norm] using hb.summable (1 : ℂ)
    have hsum' : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      rw [← _root_.summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsum
    exact Real.not_summable_one_div_natCast hsum'
  have hnot_fac : ¬ IsFactorableWeakOVF nonFactorableExampleA nonFactorableExamplePsi :=
    fun hf ↦ hnot_bess hf.1
  have hdiv : Tendsto
      (fun m : ℕ ↦ ‖∑ n ∈ Finset.range m, ovfEmbed ℂ n (nonFactorableExampleA n 1)‖ ^ 2)
      atTop atTop := by
    have hnorm_eq : ∀ m : ℕ,
        ‖∑ n ∈ Finset.range m, ovfEmbed ℂ n (nonFactorableExampleA n 1)‖ ^ 2 =
          ∑ n ∈ Finset.range m, (1 / ((n : ℝ) + 1)) := fun m ↦ by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
      simp_rw [inner_sum, inner_ovfEmbed_ite]
      have hdiag : ∀ n ∈ Finset.range m,
          ∑ k ∈ Finset.range m,
            (if n = k then ⟪nonFactorableExampleA n 1, nonFactorableExampleA k 1⟫_ℂ else 0) =
              ⟪nonFactorableExampleA n 1, nonFactorableExampleA n 1⟫_ℂ := fun n hn ↦ by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [Ne.symm hkn]
        · intro hni; exact (hni hn).elim
      rw [Finset.sum_congr rfl hdiag, map_sum]
      simp_rw [inner_self_eq_norm_sq, hterm_norm]
    simp_rw [hnorm_eq]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact ⟨hparseval, hparseval.isWeakOVF, hnot_bess, hnot_fac, hdiv⟩

end Example26

end Papers.arxiv_2011_05875
