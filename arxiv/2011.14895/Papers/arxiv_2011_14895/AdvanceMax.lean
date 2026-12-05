module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.WithBot
public import Papers.arxiv_2011_14895.AlgPrimitives

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Ray Advancement (`AdvanceMax`) for Deep ReLU Programming

This module formalizes the maximal ray-advancement routine `AdvanceMax` and its correctness,
unboundedness, and constant-hyperplane-pattern supremum characterizations from Peter Hinz and
Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`), proved under standard Lean axioms.

## Main declarations

- `ReLUNetwork.advanceMaxAlpha`, `ReLUNetwork.advanceMaxBeta`,
  `ReLUNetwork.advanceMaxAlpha_eq_subjReluArgs`, `ReLUNetwork.advanceMaxBeta_eq_inner_normalVec`:
  layer-by-layer forward recursions computing affine intercepts `α_l` and directional derivatives
  `β_l` along a ray `x + t • v`.
- `ReLUNetwork.advanceMaxRatio`, `ReLUNetwork.advanceMaxCandidates`,
  `ReLUNetwork.advanceMaxStep`, `ReLUNetwork.advanceMaxLayerStep`,
  `ReLUNetwork.advanceMaxStep_eq_inf_layers`, `ReLUNetwork.advanceMaxResult`: candidate boundary
  neurons, per-layer and global infimal hitting times, and minimizing boundary-neuron selection.
- `ReLUNetwork.advanceMax_none_compatible`, `ReLUNetwork.advanceMax_none_unbounded_below`,
  `ReLUNetwork.advanceMax_some_spec`: soundness of `AdvanceMax` for infinite rays and finite
  boundary hits with controllable neuron insensitivity (`ignore`).
- `ReLUNetwork.advanceMax_some_hyperplanePattern_set`,
  `ReLUNetwork.advanceMax_eq_sSup_hyperplanePattern`,
  `ReLUNetwork.advanceMax_none_hyperplanePattern_set`,
  `ReLUNetwork.advanceMaxCandidates_mismatch_cases`: interior-point characterizations identifying
  `t*` with `sSup {t ≥ 0 | H(x + t • v) = H(x)}` and mismatch-robustness behavior.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §3.9 (`AdvanceMax`, `eq:tstar`, `eq:t1`, `eq:tl`, `fig:mismatchRobustness`, Algorithm 2
  `alg:advMaxAdjusted`):
  `ReLUNetwork.advanceMaxAlpha`, `ReLUNetwork.advanceMaxBeta`, `ReLUNetwork.advanceMaxRatio`,
  `ReLUNetwork.advanceMaxCandidates`, `ReLUNetwork.advanceMaxStep`,
  `ReLUNetwork.advanceMaxLayerStep`, `ReLUNetwork.advanceMaxResult`,
  `ReLUNetwork.advanceMax_none_compatible`, `ReLUNetwork.advanceMax_none_unbounded_below`,
  `ReLUNetwork.advanceMax_some_spec`, `ReLUNetwork.advanceMax_eq_sSup_hyperplanePattern`,
  `ReLUNetwork.advanceMaxCandidates_mismatch_cases`.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Advancing Maximally Within an Affine Region (`AdvanceMax`) -/

/-- Sign factor `σ(b) = 2 * (actVal b - 1 / 2)` is `±1`, so `σ(b) ≠ 0`. -/
private theorem orientSign_ne_zero (b : Bool) : 2 * (actVal b - 1 / 2) ≠ 0 := by
  cases b <;> norm_num

/-- Two real numbers with the same strict orientation under `b` have the same `SignType.sign`. -/
private theorem sign_eq_of_orient_pos {b : Bool} {a c : ℝ}
    (ha : 0 < 2 * (actVal b - 1 / 2) * a) (hc : 0 < 2 * (actVal b - 1 / 2) * c) :
    SignType.sign a = SignType.sign c := by
  cases b
  · simp only [actVal_false] at ha hc
    rw [sign_neg (by linarith), sign_neg (by linarith)]
  · simp only [actVal_true] at ha hc
    rw [sign_pos (by linarith), sign_pos (by linarith)]

/-- If `a` is strictly oriented under `b` and `SignType.sign c = SignType.sign a`, then `c` is
strictly oriented under `b`. -/
private theorem orient_pos_of_sign_eq {b : Bool} {a c : ℝ}
    (ha : 0 < 2 * (actVal b - 1 / 2) * a) (hsign : SignType.sign c = SignType.sign a) :
    0 < 2 * (actVal b - 1 / 2) * c := by
  cases b
  · simp only [actVal_false] at ha ⊢
    have ha' : SignType.sign a = -1 := sign_neg (by linarith)
    rw [ha'] at hsign
    have hc : c < 0 := sign_eq_neg_one_iff.mp hsign
    linarith
  · simp only [actVal_true] at ha ⊢
    have ha' : SignType.sign a = 1 := sign_pos (by linarith)
    rw [ha'] at hsign
    have hc : 0 < c := sign_eq_one_iff.mp hsign
    linarith

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Layer-by-layer auxiliary recursion for `advanceMaxAlpha`:
`α_0 = W_0 x + b_0`, `α_{k+1} = W_{k+1} \mathrm{diag}(s_k) α_k + b_{k+1}`. -/
private def advanceMaxAlphaAux (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    (k : ℕ) → (hk : k < L) → Fin (n ⟨k + 1, Nat.succ_lt_succ hk⟩) → ℝ
  | 0, hk => f.weight ⟨0, hk⟩ *ᵥ x.ofLp + f.bias ⟨0, hk⟩
  | k + 1, hk =>
      let prev := advanceMaxAlphaAux f s x k (Nat.lt_of_succ_lt hk)
      f.weight ⟨k + 1, hk⟩ *ᵥ (actDiag (s ⟨k, Nat.lt_of_succ_lt hk⟩) *ᵥ prev) +
        f.bias ⟨k + 1, hk⟩

/-- Forward recursion computing the affine intercepts `α_l` in `AdvanceMax`. -/
def advanceMaxAlpha (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) : Fin (n l.succ) → ℝ :=
  advanceMaxAlphaAux f s x l.val l.isLt

/-- Base case of `advanceMaxAlpha` at layer `0`. -/
theorem advanceMaxAlpha_zero (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (h0 : 0 < L) :
    f.advanceMaxAlpha s x ⟨0, h0⟩ = f.weight ⟨0, h0⟩ *ᵥ x.ofLp + f.bias ⟨0, h0⟩ := by rfl

/-- Inductive step of `advanceMaxAlpha` from layer `k` to layer `k + 1`. -/
theorem advanceMaxAlpha_succ (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) {k : ℕ} (hk : k + 1 < L) :
    f.advanceMaxAlpha s x ⟨k + 1, hk⟩ =
      f.weight ⟨k + 1, hk⟩ *ᵥ
        (actDiag (s ⟨k, Nat.lt_of_succ_lt hk⟩) *ᵥ
          f.advanceMaxAlpha s x ⟨k, Nat.lt_of_succ_lt hk⟩) +
        f.bias ⟨k + 1, hk⟩ := by rfl

/-- Auxiliary lemma matching `advanceMaxAlphaAux` with `subjReluArgs`. -/
private theorem advanceMaxAlphaAux_eq_subjReluArgs (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (k : ℕ) (hk : k < L) :
    advanceMaxAlphaAux f s x k hk = f.subjReluArgs s x ⟨k, hk⟩ := by
  induction k with
  | zero =>
    rw [advanceMaxAlphaAux, f.subjReluArgs_def]
    simp
  | succ k ih =>
    have hk' : k < L := Nat.lt_of_succ_lt hk
    have hsub : f.subjLayerOut s x (⟨k + 1, hk⟩ : Fin L).castSucc =
        actDiag (s ⟨k, hk'⟩) *ᵥ f.subjReluArgs s x ⟨k, hk'⟩ :=
      f.subjLayerOut_succ_eq_actDiag_subjReluArgs s x ⟨k, hk'⟩
    rw [advanceMaxAlphaAux, f.subjReluArgs_def, ih hk', hsub]

/-- `advanceMaxAlpha` agrees at every hidden neuron with `subjReluArgs`. -/
theorem advanceMaxAlpha_eq_subjReluArgs (f : ReLUNetwork n) (s : ActivationPattern n)
    (x : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.advanceMaxAlpha s x l = f.subjReluArgs s x l :=
  advanceMaxAlphaAux_eq_subjReluArgs f s x l.val l.isLt

/-- Layer-by-layer auxiliary recursion for `advanceMaxBeta`:
`β_0 = W_0 v`, `β_{k+1} = W_{k+1} \mathrm{diag}(s_k) β_k`. -/
private def advanceMaxBetaAux (f : ReLUNetwork n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    (k : ℕ) → (hk : k < L) → Fin (n ⟨k + 1, Nat.succ_lt_succ hk⟩) → ℝ
  | 0, hk => f.weight ⟨0, hk⟩ *ᵥ v.ofLp
  | k + 1, hk =>
      let prev := advanceMaxBetaAux f s v k (Nat.lt_of_succ_lt hk)
      f.weight ⟨k + 1, hk⟩ *ᵥ (actDiag (s ⟨k, Nat.lt_of_succ_lt hk⟩) *ᵥ prev)

/-- Forward recursion computing the directional derivatives `β_l` in `AdvanceMax`. -/
def advanceMaxBeta (f : ReLUNetwork n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) : Fin (n l.succ) → ℝ :=
  advanceMaxBetaAux f s v l.val l.isLt

/-- Base case of `advanceMaxBeta` at layer `0`. -/
theorem advanceMaxBeta_zero (f : ReLUNetwork n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) (h0 : 0 < L) :
    f.advanceMaxBeta s v ⟨0, h0⟩ = f.weight ⟨0, h0⟩ *ᵥ v.ofLp := by rfl

/-- Inductive step of `advanceMaxBeta` from layer `k` to layer `k + 1`. -/
theorem advanceMaxBeta_succ (f : ReLUNetwork n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) {k : ℕ} (hk : k + 1 < L) :
    f.advanceMaxBeta s v ⟨k + 1, hk⟩ =
      f.weight ⟨k + 1, hk⟩ *ᵥ
        (actDiag (s ⟨k, Nat.lt_of_succ_lt hk⟩) *ᵥ
          f.advanceMaxBeta s v ⟨k, Nat.lt_of_succ_lt hk⟩) := by rfl

/-- Auxiliary lemma matching `advanceMaxBetaAux` with `multipleInnerVec`. -/
private theorem advanceMaxBetaAux_eq_multipleInnerVec (f : ReLUNetwork n)
    (s : ActivationPattern n) (v : EuclideanSpace ℝ (Fin (n 0))) (k : ℕ) (hk : k < L) :
    advanceMaxBetaAux f s v k hk = f.multipleInnerVec s v ⟨k, hk⟩ := by
  induction k with
  | zero =>
    rw [advanceMaxBetaAux, multipleInnerVec_def]
    simp
  | succ k ih =>
    have hk' : k < L := Nat.lt_of_succ_lt hk
    have hsub : f.subjLinearOut s v (⟨k + 1, hk⟩ : Fin L).castSucc =
        actDiag (s ⟨k, hk'⟩) *ᵥ f.multipleInnerVec s v ⟨k, hk'⟩ := by
      rw [multipleInnerVec_def]
      exact f.subjLinearOut_succ s v ⟨k, hk'⟩
    rw [advanceMaxBetaAux, multipleInnerVec_def, ih hk', hsub]

/-- `advanceMaxBeta` agrees with `multipleInnerVec` at every hidden layer. -/
theorem advanceMaxBeta_eq_multipleInnerVec (f : ReLUNetwork n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) :
    f.advanceMaxBeta s v l = f.multipleInnerVec s v l :=
  advanceMaxBetaAux_eq_multipleInnerVec f s v l.val l.isLt

/-- `advanceMaxBeta` entry `(l, j)` equals `⟨v, ṽ_{s,l,j}⟩`. -/
theorem advanceMaxBeta_eq_inner_normalVec (f : ReLUNetwork n) (s : ActivationPattern n)
    (v : EuclideanSpace ℝ (Fin (n 0))) (l : Fin L) (j : Fin (n l.succ)) :
    f.advanceMaxBeta s v l j = inner ℝ v (f.normalVec s l j) := by
  rw [f.advanceMaxBeta_eq_multipleInnerVec, f.multipleInnerVec_eq_inner_normalVec]

/-- Candidate hitting time `-α_c / β_c` for neuron `c` along the ray `x + t • v`. -/
noncomputable def advanceMaxRatio (f : ReLUNetwork n) (x v : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) (c : NeuronIdx n) : ℝ :=
  -(f.advanceMaxAlpha s x c.1 c.2) / f.advanceMaxBeta s v c.1 c.2

/-- Definitional unfolding lemma for `ReLUNetwork.advanceMaxRatio`. -/
theorem advanceMaxRatio_def (f : ReLUNetwork n) (x v : EuclideanSpace ℝ (Fin (n 0)))
    (s : ActivationPattern n) (c : NeuronIdx n) :
    f.advanceMaxRatio x v s c =
      -(f.advanceMaxAlpha s x c.1 c.2) / f.advanceMaxBeta s v c.1 c.2 := by rfl

/-- Oriented expression for `advanceMaxRatio`: multiplying numerator and denominator by
`2 * (actVal (s c.1 c.2) - 1 / 2)` yields `-(σ * α) / ⟨v, ũ_{s,c}⟩`. -/
private theorem advanceMaxRatio_eq_oriented (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n) (c : NeuronIdx n) :
    f.advanceMaxRatio x v s c =
      -(2 * (actVal (s c.1 c.2) - 1 / 2) * f.subjReluArgs s x c.1 c.2) /
        inner ℝ v (f.orientedNormalVec s c.1 c.2) := by
  rw [advanceMaxRatio, f.advanceMaxAlpha_eq_subjReluArgs, f.advanceMaxBeta_eq_inner_normalVec,
    f.inner_orientedNormalVec_eq]
  have hne := orientSign_ne_zero (s c.1 c.2)
  rw [show -(2 * (actVal (s c.1 c.2) - 1 / 2) * f.subjReluArgs s x c.1 c.2) =
      (2 * (actVal (s c.1 c.2) - 1 / 2)) * (-f.subjReluArgs s x c.1 c.2) by ring]
  exact (mul_div_mul_left _ _ hne).symm

/-- Candidate neurons considered by `AdvanceMax`: non-ignored neurons along which the direction `v`
points out of the subjective affine region of `s`. -/
noncomputable def advanceMaxCandidates (f : ReLUNetwork n)
    (v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) : Finset (NeuronIdx n) := by
  classical
  exact Finset.univ.filter fun c ↦
    c ∉ ignore ∧
      ((s c.1 c.2 = true ∧ f.advanceMaxBeta s v c.1 c.2 < 0) ∨
       (s c.1 c.2 = false ∧ 0 < f.advanceMaxBeta s v c.1 c.2))

/-- Membership in `advanceMaxCandidates` is equivalent to `c ∉ ignore` and negative inner product
with the oriented normal vector `ũ_{s,c}`. -/
theorem mem_advanceMaxCandidates_iff (f : ReLUNetwork n)
    (v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) (c : NeuronIdx n) :
    c ∈ f.advanceMaxCandidates v s ignore ↔
      c ∉ ignore ∧ inner ℝ v (f.orientedNormalVec s c.1 c.2) < 0 := by
  classical
  simp only [advanceMaxCandidates, Finset.mem_filter, Finset.mem_univ, true_and,
    f.advanceMaxBeta_eq_inner_normalVec, f.orientedNormalVec_def]
  cases s c.1 c.2 <;> simp

/-- Infimal hitting time `t* ∈ WithTop ℝ` over all candidate neurons in `AdvanceMax` (`⊤` when
no candidate exists). -/
noncomputable def advanceMaxStep (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) : WithTop ℝ :=
  (f.advanceMaxCandidates v s ignore).inf fun c ↦ (f.advanceMaxRatio x v s c : WithTop ℝ)

/-- Definitional unfolding lemma for `ReLUNetwork.advanceMaxStep`. -/
theorem advanceMaxStep_def (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) :
    f.advanceMaxStep x v s ignore =
      (f.advanceMaxCandidates v s ignore).inf fun c ↦
        (f.advanceMaxRatio x v s c : WithTop ℝ) := by rfl

/-- Per-layer infimal hitting time `t_l ∈ WithTop ℝ` over candidate neurons at hidden layer `l`. -/
noncomputable def advanceMaxLayerStep (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) (l : Fin L) : WithTop ℝ := by
  classical
  exact (Finset.univ.filter fun j : Fin (n l.succ) ↦
    (⟨l, j⟩ : NeuronIdx n) ∈ f.advanceMaxCandidates v s ignore).inf fun j ↦
      (f.advanceMaxRatio x v s ⟨l, j⟩ : WithTop ℝ)

/-- Layerwise decomposition of `advanceMaxStep`: `t* = inf_{l : Fin L} t_l`. -/
theorem advanceMaxStep_eq_inf_layers (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) :
    f.advanceMaxStep x v s ignore =
      Finset.univ.inf (fun l : Fin L ↦ f.advanceMaxLayerStep x v s ignore l) := by
  classical
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro l _
    rw [advanceMaxLayerStep, Finset.le_inf_iff]
    intro j hj
    exact Finset.inf_le (Finset.mem_filter.mp hj).2
  · rw [advanceMaxStep, Finset.le_inf_iff]
    intro c hc
    refine le_trans (Finset.inf_le (Finset.mem_univ c.1)) ?_
    exact Finset.inf_le (by simpa [Finset.mem_filter] using hc)

/-- Output of `AdvanceMax`: `none` when no candidate neuron blocks the ray (infinite step), or
`some (t*, c*)` returning a minimizing hitting time `t*` and achieving neuron `c*`. -/
noncomputable def advanceMaxResult (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) : Option (ℝ × NeuronIdx n) := by
  classical
  let cand := f.advanceMaxCandidates v s ignore
  exact if h : cand.Nonempty then
    let hmin := cand.exists_min_image (f.advanceMaxRatio x v s) h
    let c := hmin.choose
    some (f.advanceMaxRatio x v s c, c)
  else
    none

/-- `advanceMaxResult` returns `none` if and only if the candidate set is empty. -/
theorem advanceMaxResult_eq_none_iff (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) :
    f.advanceMaxResult x v s ignore = none ↔ f.advanceMaxCandidates v s ignore = ∅ := by
  classical
  unfold advanceMaxResult
  dsimp only
  split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- `advanceMaxResult` returns `none` if and only if `advanceMaxStep` equals `⊤`. -/
theorem advanceMaxResult_eq_none_iff_step_eq_top (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) :
    f.advanceMaxResult x v s ignore = none ↔ f.advanceMaxStep x v s ignore = ⊤ := by
  rw [advanceMaxResult_eq_none_iff, advanceMaxStep]
  constructor
  · intro hemp; simp [hemp]
  · intro htop
    by_contra hne
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hle : (f.advanceMaxCandidates v s ignore).inf
        (fun d ↦ (f.advanceMaxRatio x v s d : WithTop ℝ)) ≤
        (f.advanceMaxRatio x v s c : WithTop ℝ) := Finset.inf_le hc
    rw [htop, top_le_iff] at hle
    exact WithTop.coe_ne_top hle

/-- Specification of `advanceMaxResult = some (t*, c*)`: `c*` is a candidate achieving the minimum
ratio `t* = advanceMaxRatio x v s c*` and `advanceMaxStep = (t* : WithTop ℝ)`. -/
theorem advanceMaxResult_eq_some_spec (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    {ignore : Finset (NeuronIdx n)} {tStar : ℝ} {cStar : NeuronIdx n}
    (hres : f.advanceMaxResult x v s ignore = some (tStar, cStar)) :
    cStar ∈ f.advanceMaxCandidates v s ignore ∧
      tStar = f.advanceMaxRatio x v s cStar ∧
      (∀ c ∈ f.advanceMaxCandidates v s ignore, tStar ≤ f.advanceMaxRatio x v s c) ∧
      f.advanceMaxStep x v s ignore = (tStar : WithTop ℝ) := by
  classical
  unfold advanceMaxResult at hres
  dsimp only at hres
  split_ifs at hres with hne
  · simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨ht, hc⟩
    have hspec := (f.advanceMaxCandidates v s ignore).exists_min_image
      (f.advanceMaxRatio x v s) hne |>.choose_spec
    rw [hc] at hspec ht
    refine ⟨hspec.1, ht.symm, fun c hcm ↦ ht.symm ▸ hspec.2 c hcm, ?_⟩
    apply le_antisymm
    · rw [advanceMaxStep, ← ht]; exact Finset.inf_le hspec.1
    · rw [advanceMaxStep, Finset.le_inf_iff]
      exact fun c hcm ↦ WithTop.coe_le_coe.mpr (ht.symm ▸ hspec.2 c hcm)

/-- Oriented ray identity: `σ * Ã_s(x + t • v)_c = σ * Ã_s(x)_c + t * ⟨v, ũ_{s,c}⟩`. -/
private theorem orient_subjReluArgs_add_smul (f : ReLUNetwork n) (s : ActivationPattern n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (t : ℝ) (l : Fin L) (j : Fin (n l.succ)) :
    2 * (actVal (s l j) - 1 / 2) * f.subjReluArgs s (x + t • v) l j =
      2 * (actVal (s l j) - 1 / 2) * f.subjReluArgs s x l j +
        t * inner ℝ v (f.orientedNormalVec s l j) := by
  rw [f.subjReluArgs_add_smul, f.inner_orientedNormalVec_eq]
  ring

/-- When `AdvanceMax` returns `none`, the entire nonnegative ray `x + t • v` (`t ≥ 0`) stays
inside the affine region of `s`, and `f.eval` varies affinely with slope `⟨v, ∇_s⟩`. -/
theorem advanceMax_none_compatible (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    {ignore : Finset (NeuronIdx n)}
    (hs : s ∈ f.compatiblePatterns x)
    (hignore : ∀ c ∈ ignore,
      f.subjReluArgs s x c.1 c.2 = 0 ∧ inner ℝ v (f.normalVec s c.1 c.2) = 0)
    (hres : f.advanceMaxResult x v s ignore = none) :
    ∀ t : ℝ, 0 ≤ t →
      s ∈ f.compatiblePatterns (x + t • v) ∧
        f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s) := by
  have hemp : f.advanceMaxCandidates v s ignore = ∅ :=
    (f.advanceMaxResult_eq_none_iff x v s ignore).mp hres
  intro t ht
  have hs_t : s ∈ f.compatiblePatterns (x + t • v) := by
    rw [f.mem_compatiblePatterns_iff_subjReluArgs] at hs ⊢
    intro l j
    have hor := f.orient_subjReluArgs_add_smul s x v t l j
    by_cases hmem : (⟨l, j⟩ : NeuronIdx n) ∈ ignore
    · obtain ⟨hα, hβ⟩ := hignore ⟨l, j⟩ hmem
      rw [f.subjReluArgs_add_smul, hα, hβ]; norm_num
    · have hnot : (⟨l, j⟩ : NeuronIdx n) ∉ f.advanceMaxCandidates v s ignore := by simp [hemp]
      rw [f.mem_advanceMaxCandidates_iff] at hnot
      push Not at hnot
      have hnonneg : 0 ≤ inner ℝ v (f.orientedNormalVec s l j) := hnot hmem
      have hα := hs l j
      nlinarith
  refine ⟨hs_t, ?_⟩
  rw [← f.subjEval_eq_eval_of_mem hs_t, f.subjEval_add_smul, f.subjEval_eq_eval_of_mem hs]

/-- If `AdvanceMax` returns `none` along a strict descent direction (`⟨v, ∇_s⟩ < 0`), then `f.eval`
is unbounded below on `ℝ^{n₀}`. -/
theorem advanceMax_none_unbounded_below (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    {ignore : Finset (NeuronIdx n)}
    (hs : s ∈ f.compatiblePatterns x)
    (hignore : ∀ c ∈ ignore,
      f.subjReluArgs s x c.1 c.2 = 0 ∧ inner ℝ v (f.normalVec s c.1 c.2) = 0)
    (hres : f.advanceMaxResult x v s ignore = none)
    (hgrad : inner ℝ v (f.gradient s) < 0) :
    ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M := by
  intro M
  let g := inner ℝ v (f.gradient s)
  let t := max 0 ((M - f.eval x - 1) / g)
  have heval := (f.advanceMax_none_compatible hs hignore hres t (le_max_left _ _)).2
  refine ⟨x + t • v, ?_⟩
  have hmul : t * g ≤ ((M - f.eval x - 1) / g) * g :=
    mul_le_mul_of_nonpos_right (le_max_right _ _) hgrad.le
  rw [div_mul_cancel₀ _ hgrad.ne] at hmul
  linarith

/-- Full specification of `AdvanceMax` when it returns `some (t*, c*)`:
1. `0 < t*`,
2. `c* ∉ ignore`,
3. `⟨v, ũ_{s,c*}⟩ < 0` and `ṽ_{s,c*} ≠ 0`,
4. `Ã_s(x + t* • v)_{c*} = 0`,
5. for all `t ∈ [0, t*]`, `s ∈ S^C(x + t • v)` and `f(x + t • v) = f(x) + t ⟨v, ∇_s⟩`,
6. for all `c ∈ ignore`, `Ã_s(x + t* • v)_c = 0`. -/
theorem advanceMax_some_spec (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    {ignore : Finset (NeuronIdx n)} {tStar : ℝ} {cStar : NeuronIdx n}
    (hs : s ∈ f.compatiblePatterns x)
    (hignore : ∀ c ∈ ignore,
      f.subjReluArgs s x c.1 c.2 = 0 ∧ inner ℝ v (f.normalVec s c.1 c.2) = 0)
    (hzero : ∀ c : NeuronIdx n,
      f.subjReluArgs s x c.1 c.2 = 0 → 0 ≤ inner ℝ v (f.orientedNormalVec s c.1 c.2))
    (hres : f.advanceMaxResult x v s ignore = some (tStar, cStar)) :
    0 < tStar ∧
      cStar ∉ ignore ∧
      (inner ℝ v (f.orientedNormalVec s cStar.1 cStar.2) < 0 ∧
        f.normalVec s cStar.1 cStar.2 ≠ 0) ∧
      f.subjReluArgs s (x + tStar • v) cStar.1 cStar.2 = 0 ∧
      (∀ t ∈ Set.Icc 0 tStar,
        s ∈ f.compatiblePatterns (x + t • v) ∧
          f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s)) ∧
      (∀ c ∈ ignore, f.subjReluArgs s (x + tStar • v) c.1 c.2 = 0) := by
  obtain ⟨hcMem, htEq, hmin, _⟩ := f.advanceMaxResult_eq_some_spec hres
  obtain ⟨hcNotIgn, hinnerNeg⟩ := (f.mem_advanceMaxCandidates_iff v s ignore cStar).mp hcMem
  have hnormNe : f.normalVec s cStar.1 cStar.2 ≠ 0 := by
    intro h0
    have h1 := f.inner_orientedNormalVec_eq s cStar.1 cStar.2 v
    rw [h0, inner_zero_right, mul_zero] at h1
    linarith
  have hαNe : f.subjReluArgs s x cStar.1 cStar.2 ≠ 0 := fun h0 ↦
    not_lt_of_ge (hzero cStar h0) hinnerNeg
  have htOr : tStar =
      -(2 * (actVal (s cStar.1 cStar.2) - 1 / 2) * f.subjReluArgs s x cStar.1 cStar.2) /
        inner ℝ v (f.orientedNormalVec s cStar.1 cStar.2) :=
    htEq.trans (f.advanceMaxRatio_eq_oriented x v s cStar)
  have htPos : 0 < tStar := by
    rw [htOr]
    have hαNonneg : 0 ≤ 2 * (actVal (s cStar.1 cStar.2) - 1 / 2) *
        f.subjReluArgs s x cStar.1 cStar.2 := by
      have := (f.mem_compatiblePatterns_iff_subjReluArgs x s).mp hs cStar.1 cStar.2
      linarith
    have hαPos : 0 < 2 * (actVal (s cStar.1 cStar.2) - 1 / 2) *
        f.subjReluArgs s x cStar.1 cStar.2 :=
      lt_of_le_of_ne hαNonneg (mul_ne_zero (orientSign_ne_zero _) hαNe).symm
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hαPos) hinnerNeg
  have hhit : f.subjReluArgs s (x + tStar • v) cStar.1 cStar.2 = 0 := by
    have hor : 2 * (actVal (s cStar.1 cStar.2) - 1 / 2) *
        f.subjReluArgs s (x + tStar • v) cStar.1 cStar.2 = 0 := by
      rw [f.orient_subjReluArgs_add_smul, htOr, div_mul_cancel₀ _ hinnerNeg.ne, add_neg_cancel]
    exact (mul_eq_zero.mp hor).resolve_left (orientSign_ne_zero _)
  have hseg : ∀ t ∈ Set.Icc 0 tStar,
      s ∈ f.compatiblePatterns (x + t • v) ∧
        f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s) := by
    intro t ⟨ht0, httStar⟩
    have hs_t : s ∈ f.compatiblePatterns (x + t • v) := by
      rw [f.mem_compatiblePatterns_iff_subjReluArgs] at hs ⊢
      intro l j
      have hor := f.orient_subjReluArgs_add_smul s x v t l j
      by_cases hmem : (⟨l, j⟩ : NeuronIdx n) ∈ ignore
      · obtain ⟨hα, hβ⟩ := hignore ⟨l, j⟩ hmem
        rw [f.subjReluArgs_add_smul, hα, hβ]; norm_num
      · by_cases hcand : (⟨l, j⟩ : NeuronIdx n) ∈ f.advanceMaxCandidates v s ignore
        · have hle : t ≤ f.advanceMaxRatio x v s ⟨l, j⟩ := httStar.trans (hmin ⟨l, j⟩ hcand)
          rw [f.advanceMaxRatio_eq_oriented] at hle
          have hneg := ((f.mem_advanceMaxCandidates_iff v s ignore ⟨l, j⟩).mp hcand).2
          have hmul := mul_le_mul_of_nonpos_right hle hneg.le
          rw [div_mul_cancel₀ _ hneg.ne] at hmul
          linarith
        · rw [f.mem_advanceMaxCandidates_iff] at hcand
          push Not at hcand
          have hnonneg : 0 ≤ inner ℝ v (f.orientedNormalVec s l j) := hcand hmem
          have hα := hs l j
          nlinarith
    refine ⟨hs_t, ?_⟩
    rw [← f.subjEval_eq_eval_of_mem hs_t, f.subjEval_add_smul, f.subjEval_eq_eval_of_mem hs]
  have hign_zero : ∀ c ∈ ignore, f.subjReluArgs s (x + tStar • v) c.1 c.2 = 0 := by
    intro c hc
    obtain ⟨hα, hβ⟩ := hignore c hc
    rw [f.subjReluArgs_add_smul, hα, hβ, mul_zero, add_zero]
  exact ⟨htPos, hcNotIgn, ⟨hinnerNeg, hnormNe⟩, hhit, hseg, hign_zero⟩

/-- Interior-point characterization of the constant-hyperplane-pattern ray segment when
`AdvanceMax` returns `some (t*, c*)`. -/
theorem advanceMax_some_hyperplanePattern_set (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    {tStar : ℝ} {cStar : NeuronIdx n}
    (hreg : ∀ c : NeuronIdx n, f.reluArgs x c.1 c.2 ≠ 0)
    (hs : s ∈ f.compatiblePatterns x)
    (hres : f.advanceMaxResult x v s ∅ = some (tStar, cStar)) :
    {t : ℝ | 0 ≤ t ∧ f.hyperplanePattern (x + t • v) = f.hyperplanePattern x} =
      Set.Ico 0 tStar := by
  have hA := f.reluArgs_eq_subjReluArgs_of_mem hs
  have hregSubj : ∀ c : NeuronIdx n, f.subjReluArgs s x c.1 c.2 ≠ 0 := fun c ↦
    (congrFun (congrFun hA c.1) c.2) ▸ hreg c
  have hαPos : ∀ l j, 0 < 2 * (actVal (s l j) - 1 / 2) * f.subjReluArgs s x l j := fun l j ↦
    lt_of_le_of_ne (by have := (f.mem_compatiblePatterns_iff_subjReluArgs x s).mp hs l j; linarith)
      (mul_ne_zero (orientSign_ne_zero _) (hregSubj ⟨l, j⟩)).symm
  have hzero : ∀ c : NeuronIdx n,
      f.subjReluArgs s x c.1 c.2 = 0 → 0 ≤ inner ℝ v (f.orientedNormalVec s c.1 c.2) :=
    fun c h0 ↦ absurd h0 (hregSubj c)
  obtain ⟨_, _, ⟨hinnerNeg, _⟩, hhit, _, _⟩ := f.advanceMax_some_spec hs (by simp) hzero hres
  obtain ⟨_, _, hmin, _⟩ := f.advanceMaxResult_eq_some_spec hres
  have hiff : ∀ t : ℝ, f.hyperplanePattern (x + t • v) = f.hyperplanePattern x ↔
      f.subjHyperplanePattern s (x + t • v) = f.subjHyperplanePattern s x := fun t ↦ by
    simpa only [Set.mem_ofPred_eq] using
      Set.ext_iff.mp (f.hyperplanePattern_eq_set_eq_subj hs) (x + t • v)
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, hiff]
  constructor
  · rintro ⟨ht0, hH⟩
    refine ⟨ht0, ?_⟩
    by_contra hge
    push Not at hge
    have hcH : SignType.sign (f.subjReluArgs s (x + t • v) cStar.1 cStar.2) =
        SignType.sign (f.subjReluArgs s x cStar.1 cStar.2) := by
      simpa only [f.subjHyperplanePattern_apply] using congrFun (congrFun hH cStar.1) cStar.2
    have hpos := orient_pos_of_sign_eq (hαPos cStar.1 cStar.2) hcH
    have horT := f.orient_subjReluArgs_add_smul s x v t cStar.1 cStar.2
    have horStar := f.orient_subjReluArgs_add_smul s x v tStar cStar.1 cStar.2
    rw [hhit, mul_zero] at horStar
    nlinarith
  · rintro ⟨ht0, htlt⟩
    refine ⟨ht0, ?_⟩
    funext l j
    rw [f.subjHyperplanePattern_apply, f.subjHyperplanePattern_apply]
    refine sign_eq_of_orient_pos ?_ (hαPos l j)
    rw [f.orient_subjReluArgs_add_smul]
    by_cases hcand : (⟨l, j⟩ : NeuronIdx n) ∈ f.advanceMaxCandidates v s ∅
    · have hlt : t < f.advanceMaxRatio x v s ⟨l, j⟩ := lt_of_lt_of_le htlt (hmin ⟨l, j⟩ hcand)
      rw [f.advanceMaxRatio_eq_oriented] at hlt
      have hneg := ((f.mem_advanceMaxCandidates_iff v s ∅ ⟨l, j⟩).mp hcand).2
      have hmul := mul_lt_mul_of_neg_right hlt hneg
      rw [div_mul_cancel₀ _ hneg.ne] at hmul
      linarith
    · rw [f.mem_advanceMaxCandidates_iff] at hcand
      push Not at hcand
      have hnonneg : 0 ≤ inner ℝ v (f.orientedNormalVec s l j) := hcand (Finset.notMem_empty _)
      have hα := hαPos l j
      nlinarith

/-- Interior-point supremum identity for `AdvanceMax`: when `x` lies off all neuron hyperplanes
and `AdvanceMax` terminates with `some (t*, c*)`, `t*` equals
`sSup {t ≥ 0 | H(x + t • v) = H(x)}`. -/
theorem advanceMax_eq_sSup_hyperplanePattern (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    {tStar : ℝ} {cStar : NeuronIdx n}
    (hreg : ∀ c : NeuronIdx n, f.reluArgs x c.1 c.2 ≠ 0)
    (hs : s ∈ f.compatiblePatterns x)
    (hres : f.advanceMaxResult x v s ∅ = some (tStar, cStar)) :
    tStar = sSup {t : ℝ | 0 ≤ t ∧ f.hyperplanePattern (x + t • v) = f.hyperplanePattern x} := by
  have hA := f.reluArgs_eq_subjReluArgs_of_mem hs
  have hzero : ∀ c : NeuronIdx n,
      f.subjReluArgs s x c.1 c.2 = 0 → 0 ≤ inner ℝ v (f.orientedNormalVec s c.1 c.2) :=
    fun c h0 ↦ absurd ((congrFun (congrFun hA c.1) c.2).trans h0) (hreg c)
  have htPos : 0 < tStar := (f.advanceMax_some_spec hs (by simp) hzero hres).1
  rw [f.advanceMax_some_hyperplanePattern_set hreg hs hres, csSup_Ico htPos]

/-- Interior-point characterization when `AdvanceMax` returns `none`: the hyperplane pattern stays
constant on the entire nonnegative ray `Set.Ici 0`. -/
theorem advanceMax_none_hyperplanePattern_set (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hreg : ∀ c : NeuronIdx n, f.reluArgs x c.1 c.2 ≠ 0)
    (hs : s ∈ f.compatiblePatterns x)
    (hres : f.advanceMaxResult x v s ∅ = none) :
    {t : ℝ | 0 ≤ t ∧ f.hyperplanePattern (x + t • v) = f.hyperplanePattern x} = Set.Ici 0 := by
  have hA := f.reluArgs_eq_subjReluArgs_of_mem hs
  have hemp : f.advanceMaxCandidates v s ∅ = ∅ :=
    (f.advanceMaxResult_eq_none_iff x v s ∅).mp hres
  have hiff : ∀ t : ℝ, f.hyperplanePattern (x + t • v) = f.hyperplanePattern x ↔
      f.subjHyperplanePattern s (x + t • v) = f.subjHyperplanePattern s x := fun t ↦ by
    simpa only [Set.mem_ofPred_eq] using
      Set.ext_iff.mp (f.hyperplanePattern_eq_set_eq_subj hs) (x + t • v)
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, hiff]
  refine ⟨fun h ↦ h.1, fun ht0 ↦ ⟨ht0, ?_⟩⟩
  funext l j
  rw [f.subjHyperplanePattern_apply, f.subjHyperplanePattern_apply]
  have hαPos : 0 < 2 * (actVal (s l j) - 1 / 2) * f.subjReluArgs s x l j :=
    lt_of_le_of_ne (by have := (f.mem_compatiblePatterns_iff_subjReluArgs x s).mp hs l j; linarith)
      (mul_ne_zero (orientSign_ne_zero _) ((congrFun (congrFun hA l) j) ▸ hreg ⟨l, j⟩)).symm
  refine sign_eq_of_orient_pos ?_ hαPos
  rw [f.orient_subjReluArgs_add_smul]
  have hnot : (⟨l, j⟩ : NeuronIdx n) ∉ f.advanceMaxCandidates v s ∅ := by simp [hemp]
  rw [f.mem_advanceMaxCandidates_iff] at hnot
  push Not at hnot
  have hnonneg : 0 ≤ inner ℝ v (f.orientedNormalVec s l j) := hnot (Finset.notMem_empty _)
  nlinarith

/-- Mismatch-robustness behavior of `AdvanceMax` when the activation pattern `s` disagrees with
the input `x` at a non-ignored neuron `(l, j)`:
- if `v` points toward the compatible region (`0 ≤ ⟨v, ũ_{s,l,j}⟩`), then `(l, j)` is excluded
  from `advanceMaxCandidates`;
- if `v` points away from the compatible region (`⟨v, ũ_{s,l,j}⟩ < 0`), then `(l, j)` belongs to
  `advanceMaxCandidates` with a strictly negative hitting ratio `advanceMaxRatio x v s (l, j) < 0`.
-/
theorem advanceMaxCandidates_mismatch_cases (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (ignore : Finset (NeuronIdx n)) (l : Fin L) (j : Fin (n l.succ))
    (hign : (⟨l, j⟩ : NeuronIdx n) ∉ ignore)
    (hmis : 2 * (actVal (s l j) - 1 / 2) * f.subjReluArgs s x l j < 0) :
    (0 ≤ inner ℝ v (f.orientedNormalVec s l j) →
      (⟨l, j⟩ : NeuronIdx n) ∉ f.advanceMaxCandidates v s ignore) ∧
    (inner ℝ v (f.orientedNormalVec s l j) < 0 →
      (⟨l, j⟩ : NeuronIdx n) ∈ f.advanceMaxCandidates v s ignore ∧
        f.advanceMaxRatio x v s ⟨l, j⟩ < 0) := by
  refine ⟨fun hnonneg hmem ↦ ?_, fun hneg ↦ ?_⟩
  · linarith [((f.mem_advanceMaxCandidates_iff v s ignore ⟨l, j⟩).mp hmem).2]
  · refine ⟨(f.mem_advanceMaxCandidates_iff v s ignore ⟨l, j⟩).mpr ⟨hign, hneg⟩, ?_⟩
    rw [f.advanceMaxRatio_eq_oriented]
    exact div_neg_of_pos_of_neg (neg_pos.mpr hmis) hneg

end ReLUNetwork

end Papers.arxiv_2011_14895
