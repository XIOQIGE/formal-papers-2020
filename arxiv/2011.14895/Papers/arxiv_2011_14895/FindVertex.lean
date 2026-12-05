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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2011_14895.AdvanceMax
public import Papers.arxiv_2011_14895.LocalMinima

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initialization and Vertex Finding (`FindVertex`) for Deep ReLU Programming

This module formalizes the initialization and vertex-finding phase of the Deep ReLU Simplex
algorithm from Peter Hinz and Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`),
proved under standard Lean axioms. It covers `Initialize`, `FindVertex` (`alg:FindVertex`), a
concrete `v = 0` stall counterexample for the unrepaired pseudocode, and the repaired orthogonal
completion `findVertexRepaired` with full invariant and unboundedness proofs.

## Main declarations

- `drlInitialize`: initialization returning `(S(x), Fin.elim0, 0 × n₀ matrix)`.
- `FindVertexIterate`, `FindVertexIterate.init`, `FindVertexInvariant`, `findVertexInvariant_init`,
  `FindVertexInvariant.mem_subjCriticalIndices`: state and loop invariant for `FindVertex`.
- `findVertexStep`, `findVertexStep_none_unbounded_below`, `findVertexStep_some_spec`,
  `findVertex_reached_isRegularVertex`: single-step specification of `alg:FindVertex` and proof
  that `n₀` valid steps reach a regular vertex whose pseudoinverse rows are the feasible axes.
- `findVertexStepRepaired`, `findVertexStepRepaired_spec`, `findVertexRepaired`,
  `findVertexRepaired_spec`: repaired vertex-finding routine handling `v = 0` stalls via
  nonzero vectors in `(Matrix.colSubspace (orientedNormalMatrix s C))ᗮ`, reaching a regular
  vertex or certifying unboundedness below whenever the network is regular and admits a vertex.
- `localMinWitnessNet_isRegular`, `findVertex_stall_counterexample`: concrete 2D witness where
  `localMinWitnessNet` satisfies all standing assumptions (`IsRegular`, `∃ xᵥ, IsVertex xᵥ`,
  bounded below by `0`, `C(x₀) = ∅`, `∇_{S(x₀)} ≠ 0`), yet `alg:FindVertex` stalls with `v = 0`
  at `(0, -1)` and returns `none` on step 2.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §4.1.1–§4.1.3 (`sec:description`, `sec:initialization`, `alg:FindVertex`, `fig:findVertex`):
  `drlInitialize`, `FindVertexIterate`, `FindVertexInvariant`, `findVertexStep`,
  `findVertexStepRepaired`, `findVertexRepaired`, `findVertex_stall_counterexample`.

## Formalization Notes

- Algorithm 3 (`alg:FindVertex`, lines 776–783 of `DRLProgramming.tex`) fails to handle the case
  `v = 0` when `-∇_s ∈ Matrix.colSubspace (orientedNormalMatrix s C)` with `|C| < n₀`
  (`findVertex_stall_counterexample`), causing `AdvanceMax` to return `t* = ∞` even on bounded
  regular networks with vertices; `findVertexRepaired` repairs this by choosing a nonzero direction
  in `(Matrix.colSubspace (orientedNormalMatrix s C))ᗮ`.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Private Algebraic, Projection, and `AdvanceMax` Helpers -/

section Helpers

/-- Sign multiplier `2 * (actVal b - 1 / 2) = ±1` is nonzero. -/
private theorem orientSign_ne_zero (b : Bool) : 2 * (actVal b - 1 / 2) ≠ 0 := by
  cases b <;> norm_num

/-- Nonnegative-time `AdvanceMax` specification when `some (tStar, cStar)` is returned without
requiring strict positivity on zero-argument neurons (`0 ≤ tStar`, and `0 < tStar` whenever the
hit neuron has nonzero subjective ReLU argument at `x`). -/
private theorem advanceMax_some_spec_nonneg {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    {ignore : Finset (NeuronIdx n)} {tStar : ℝ} {cStar : NeuronIdx n}
    (hs : s ∈ f.compatiblePatterns x)
    (hignore : ∀ c ∈ ignore,
      f.subjReluArgs s x c.1 c.2 = 0 ∧ inner ℝ v (f.normalVec s c.1 c.2) = 0)
    (hres : f.advanceMaxResult x v s ignore = some (tStar, cStar)) :
    0 ≤ tStar ∧
      (f.subjReluArgs s x cStar.1 cStar.2 ≠ 0 → 0 < tStar) ∧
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
  have hratio : ∀ c : NeuronIdx n, f.advanceMaxRatio x v s c =
      -(2 * (actVal (s c.1 c.2) - 1 / 2) * f.subjReluArgs s x c.1 c.2) /
        inner ℝ v (f.orientedNormalVec s c.1 c.2) := by
    intro c
    rw [f.advanceMaxRatio_def, f.advanceMaxAlpha_eq_subjReluArgs,
      f.advanceMaxBeta_eq_inner_normalVec, f.inner_orientedNormalVec_eq]
    have hne := orientSign_ne_zero (s c.1 c.2)
    rw [show -(2 * (actVal (s c.1 c.2) - 1 / 2) * f.subjReluArgs s x c.1 c.2) =
        (2 * (actVal (s c.1 c.2) - 1 / 2)) * (-f.subjReluArgs s x c.1 c.2) by ring]
    exact (mul_div_mul_left _ _ hne).symm
  have htOr : tStar =
      -(2 * (actVal (s cStar.1 cStar.2) - 1 / 2) * f.subjReluArgs s x cStar.1 cStar.2) /
        inner ℝ v (f.orientedNormalVec s cStar.1 cStar.2) :=
    htEq.trans (hratio cStar)
  have hαNonneg : 0 ≤ 2 * (actVal (s cStar.1 cStar.2) - 1 / 2) *
      f.subjReluArgs s x cStar.1 cStar.2 := by
    have := (f.mem_compatiblePatterns_iff_subjReluArgs x s).mp hs cStar.1 cStar.2
    linarith
  have htNonneg : 0 ≤ tStar := by
    rw [htOr]
    exact div_nonneg_of_nonpos (neg_nonpos.mpr hαNonneg) hinnerNeg.le
  have htPosOf : f.subjReluArgs s x cStar.1 cStar.2 ≠ 0 → 0 < tStar := by
    intro hne
    rw [htOr]
    have hαPos : 0 < 2 * (actVal (s cStar.1 cStar.2) - 1 / 2) *
        f.subjReluArgs s x cStar.1 cStar.2 :=
      lt_of_le_of_ne hαNonneg (mul_ne_zero (orientSign_ne_zero _) hne).symm
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hαPos) hinnerNeg
  have hhit : f.subjReluArgs s (x + tStar • v) cStar.1 cStar.2 = 0 := by
    have hor : 2 * (actVal (s cStar.1 cStar.2) - 1 / 2) *
        f.subjReluArgs s (x + tStar • v) cStar.1 cStar.2 = 0 := by
      rw [f.subjReluArgs_add_smul]
      have h2 : 2 * (actVal (s cStar.1 cStar.2) - 1 / 2) *
          (f.subjReluArgs s x cStar.1 cStar.2 +
            tStar * inner ℝ v (f.normalVec s cStar.1 cStar.2)) =
          2 * (actVal (s cStar.1 cStar.2) - 1 / 2) * f.subjReluArgs s x cStar.1 cStar.2 +
            tStar * inner ℝ v (f.orientedNormalVec s cStar.1 cStar.2) := by
        rw [f.inner_orientedNormalVec_eq]; ring
      rw [h2, htOr, div_mul_cancel₀ _ hinnerNeg.ne, add_neg_cancel]
    exact (mul_eq_zero.mp hor).resolve_left (orientSign_ne_zero _)
  have hseg : ∀ t ∈ Set.Icc 0 tStar,
      s ∈ f.compatiblePatterns (x + t • v) ∧
        f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s) := by
    intro t ⟨ht0, httStar⟩
    have hs_t : s ∈ f.compatiblePatterns (x + t • v) := by
      rw [f.mem_compatiblePatterns_iff_subjReluArgs] at hs ⊢
      intro l j
      have hor : 2 * (actVal (s l j) - 1 / 2) * f.subjReluArgs s (x + t • v) l j =
          2 * (actVal (s l j) - 1 / 2) * f.subjReluArgs s x l j +
            t * inner ℝ v (f.orientedNormalVec s l j) := by
        rw [f.subjReluArgs_add_smul, f.inner_orientedNormalVec_eq]; ring
      by_cases hmem : (⟨l, j⟩ : NeuronIdx n) ∈ ignore
      · obtain ⟨hα, hβ⟩ := hignore ⟨l, j⟩ hmem
        rw [f.subjReluArgs_add_smul, hα, hβ]; norm_num
      · by_cases hcand : (⟨l, j⟩ : NeuronIdx n) ∈ f.advanceMaxCandidates v s ignore
        · have hle : t ≤ f.advanceMaxRatio x v s ⟨l, j⟩ := httStar.trans (hmin ⟨l, j⟩ hcand)
          rw [hratio] at hle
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
  exact ⟨htNonneg, htPosOf, hcNotIgn, ⟨hinnerNeg, hnormNe⟩, hhit, hseg, hign_zero⟩

/-- Residual projection identity: `v - K.starProjection v = Kᗮ.starProjection v` in finite-dim
Euclidean space. -/
private theorem sub_starProjection_eq_orthogonal_starProjection {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    v - K.starProjection v = Kᗮ.starProjection v := by
  refine (Kᗮ.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · rw [Submodule.mem_orthogonal]
    intro z hz
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero v z hz
  · intro w hw
    rw [sub_sub_cancel]
    rw [Submodule.mem_orthogonal] at hw
    exact hw (K.starProjection v) (K.starProjection_apply_mem v)

/-- Nested orthogonal-complement projections collapse: if `K ≤ K'`, then
`K'ᗮ.starProjection (Kᗮ.starProjection u) = K'ᗮ.starProjection u`. -/
private theorem starProjection_orthogonal_comp_of_le {d : ℕ}
    {K K' : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hKK' : K ≤ K')
    (u : EuclideanSpace ℝ (Fin d)) :
    K'ᗮ.starProjection (Kᗮ.starProjection u) = K'ᗮ.starProjection u := by
  refine K'ᗮ.eq_starProjection_of_mem_of_inner_eq_zero (K'ᗮ.starProjection_apply_mem _) ?_
  intro w hw
  have hwK : w ∈ Kᗮ := Submodule.orthogonal_le hKK' hw
  have h1 : inner ℝ (Kᗮ.starProjection u - u) w = 0 := by
    rw [← neg_sub u (Kᗮ.starProjection u), inner_neg_left,
      Kᗮ.starProjection_inner_eq_zero u w hwK, neg_zero]
  have h2 : inner ℝ (K'ᗮ.starProjection u - u) w = 0 := by
    rw [← neg_sub u (K'ᗮ.starProjection u), inner_neg_left,
      K'ᗮ.starProjection_inner_eq_zero u w hw, neg_zero]
  rw [inner_sub_left] at h1 h2 ⊢
  linarith

/-- Inner product of `K.starProjection (-g)` with `g` equals `-‖K.starProjection (-g)‖ ^ 2`. -/
private theorem inner_starProjection_neg_self {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (K.starProjection (-g)) g = -‖K.starProjection (-g)‖ ^ 2 := by
  have horth : inner ℝ (-g - K.starProjection (-g)) (K.starProjection (-g)) = 0 :=
    K.starProjection_inner_eq_zero (-g) _ (K.starProjection_apply_mem (-g))
  rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq] at horth
  rw [real_inner_comm]
  linarith

/-- If a ReLU network has at least one vertex, every nonzero vector `w` has nonzero inner product
with some neuron's normal vector under any activation pattern `s`. -/
private theorem exists_inner_normalVec_ne_zero_of_isVertex {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (hvert : ∃ x₀, f.IsVertex x₀) (s : ActivationPattern n)
    {w : EuclideanSpace ℝ (Fin (n 0))} (hw : w ≠ 0) :
    ∃ c : NeuronIdx n, inner ℝ w (f.normalVec s c.1 c.2) ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hvert
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hn0 : n 0 = 0 := f.inputDim_eq_zero_of_isVertex_of_depth_zero rfl hx₀
    exfalso; apply hw; ext i; exact Fin.elim0 (hn0 ▸ i)
  · have hker : LinearMap.ker (f.weight ⟨0, hL⟩).mulVecLin = ⊥ :=
      f.exists_isVertex_implies_firstWeight_injective hL hx₀
    let w' : Fin (n (⟨0, hL⟩ : Fin L).castSucc) → ℝ := w.ofLp
    have hmul_ne : f.weight ⟨0, hL⟩ *ᵥ w' ≠ 0 := by
      intro h0
      have hmem : w' ∈ LinearMap.ker (f.weight ⟨0, hL⟩).mulVecLin :=
        (LinearMap.mem_ker (f := (f.weight ⟨0, hL⟩).mulVecLin)).mpr h0
      rw [hker] at hmem
      exact hw (WithLp.ofLp_injective 2 ((Submodule.mem_bot ℝ).mp hmem))
    obtain ⟨j, hj⟩ : ∃ j : Fin (n (⟨0, hL⟩ : Fin L).succ), (f.weight ⟨0, hL⟩ *ᵥ w') j ≠ 0 := by
      by_contra hall; push Not at hall; exact hmul_ne (funext hall)
    refine ⟨⟨⟨0, hL⟩, j⟩, ?_⟩
    have hinner : inner ℝ w (f.normalVec s ⟨0, hL⟩ j) =
        ((f.weight ⟨0, hL⟩ * f.subjLayerMatrix s (⟨0, hL⟩ : Fin L).castSucc) *ᵥ w.ofLp) j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, ReLUNetwork.normalVec_apply, Matrix.mulVec]
    have hM1 : f.subjLayerMatrix s (⟨0, hL⟩ : Fin L).castSucc *ᵥ w.ofLp = w' :=
      (congrFun (congrArg Matrix.mulVec (f.subjLayerMatrix_zero s)) w.ofLp).trans
        (Matrix.one_mulVec w.ofLp)
    rw [hinner, ← Matrix.mulVec_mulVec, hM1]
    exact hj

end Helpers

/-! ### §4.1.1–§4.1.3: Initialization and `FindVertex` -/

/-- The `Initialize` procedure (§4.1.2): returns the activation pattern `S(x)`, the empty tuple
of critical neuron indices `Fin.elim0`, and the empty `0 × n₀` pseudoinverse matrix. -/
noncomputable def drlInitialize {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    ActivationPattern n × (Fin 0 → NeuronIdx n) × Matrix (Fin 0) (Fin (n 0)) ℝ :=
  (f.activationPattern x, Fin.elim0, Matrix.of fun i _ ↦ Fin.elim0 i)

/-- Activation-pattern component of `drlInitialize`. -/
@[simp] theorem drlInitialize_fst {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    (drlInitialize f x).1 = f.activationPattern x := by rfl

/-- Neuron-list component of `drlInitialize`. -/
@[simp] theorem drlInitialize_snd_fst {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    (drlInitialize f x).2.1 = Fin.elim0 := by rfl

/-- State iterate during phase 1 (`FindVertex`) tracking `(x, v, s, C, P)` with `|C| = m`. -/
@[ext]
structure FindVertexIterate {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) (m : ℕ) where
  /-- Current position `x ∈ ℝ^{n₀}`. -/
  x : EuclideanSpace ℝ (Fin (n 0))
  /-- Current projected negative-gradient search direction `v ∈ ℝ^{n₀}`. -/
  v : EuclideanSpace ℝ (Fin (n 0))
  /-- Fixed compatible activation pattern `s ∈ S^C(x)` during `FindVertex`. -/
  s : ActivationPattern n
  /-- Ordered tuple of `m` linearly independent critical neuron indices. -/
  C : Fin m → NeuronIdx n
  /-- Left pseudoinverse `A⁺ ∈ ℝ^{m × n₀}` of `orientedNormalMatrix s C`. -/
  P : Matrix (Fin m) (Fin (n 0)) ℝ

/-- Initial `FindVertexIterate` built from `drlInitialize f x` with `v = -∇_{S(x)}`. -/
noncomputable def FindVertexIterate.init {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (x : EuclideanSpace ℝ (Fin (n 0))) : FindVertexIterate f 0 :=
  let init := drlInitialize f x
  ⟨x, -f.gradient init.1, init.1, init.2.1, init.2.2⟩

/-- Invariant maintained across iterations of `FindVertex`:
1. `s ∈ S^C(x)`,
2. `C` is injective,
3. `Ã_s(x)_c = 0` for every `c ∈ range C`,
4. `P` is the full-column-rank left pseudoinverse of `orientedNormalMatrix s C`,
5. `v` equals the orthogonal projection of `-∇_s` onto
   `(Matrix.colSubspace (orientedNormalMatrix s C))ᗮ`. -/
def FindVertexInvariant {L : ℕ} {n : Fin (L + 1) → ℕ} {f : ReLUNetwork n} {m : ℕ}
    (it : FindVertexIterate f m) : Prop :=
  it.s ∈ f.compatiblePatterns it.x ∧
    Function.Injective it.C ∧
    (∀ k : Fin m, f.subjReluArgs it.s it.x (it.C k).1 (it.C k).2 = 0) ∧
    IsFullRankLeftPinv (f.orientedNormalMatrix it.s it.C) it.P ∧
    it.v =
      (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ.starProjection (-f.gradient it.s)

/-- Definitional unfolding lemma for `FindVertexInvariant`. -/
theorem findVertexInvariant_def {L : ℕ} {n : Fin (L + 1) → ℕ} {f : ReLUNetwork n} {m : ℕ}
    (it : FindVertexIterate f m) :
    FindVertexInvariant it ↔
      it.s ∈ f.compatiblePatterns it.x ∧
        Function.Injective it.C ∧
        (∀ k : Fin m, f.subjReluArgs it.s it.x (it.C k).1 (it.C k).2 = 0) ∧
        IsFullRankLeftPinv (f.orientedNormalMatrix it.s it.C) it.P ∧
        it.v = (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ.starProjection
          (-f.gradient it.s) :=
  Iff.rfl

/-- `FindVertexIterate.init` satisfies `FindVertexInvariant` unconditionally at any input `x`. -/
theorem findVertexInvariant_init {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    FindVertexInvariant (FindVertexIterate.init f x) := by
  let it := FindVertexIterate.init f x
  have hcol : Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rcases (Matrix.mem_colSubspace_iff _ _).mp hv with ⟨c, rfl⟩
    ext i
    simp [Matrix.mulVec]
  have htop : (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ = ⊤ := by
    rw [hcol, Submodule.eq_top_iff']
    intro z
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu0 : u = 0 := (Submodule.mem_bot ℝ).mp hu
    rw [hu0, inner_zero_left]
  refine ⟨f.activationPattern_mem_compatiblePatterns x, fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k,
    (isFullRankLeftPinv_iff _ _).mpr ⟨by ext i; exact Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, ?_⟩
  have hmem : -f.gradient (FindVertexIterate.init f x).s ∈
      (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ := by
    rw [htop]; exact Submodule.mem_top
  exact (Submodule.starProjection_eq_self_iff.mpr hmem).symm

/-- Every index in `it.C` under `FindVertexInvariant` belongs to `f.subjCriticalIndices it.s it.x`.
-/
theorem FindVertexInvariant.mem_subjCriticalIndices {L : ℕ} {n : Fin (L + 1) → ℕ}
    {f : ReLUNetwork n} {m : ℕ} {it : FindVertexIterate f m} (hit : FindVertexInvariant it)
    (k : Fin m) :
    it.C k ∈ f.subjCriticalIndices it.s it.x := by
  rw [f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero]
  refine ⟨hit.2.2.1 k, ?_⟩
  have hfull := hit.2.2.2.1.isFullColRank
  rw [isFullColRank_def] at hfull
  have hcol_ne : WithLp.toLp 2 (fun i ↦ f.orientedNormalMatrix it.s it.C i k) ≠ 0 :=
    hfull.ne_zero k
  have hvec_eq : WithLp.toLp 2 (fun i ↦ f.orientedNormalMatrix it.s it.C i k) =
      f.orientedNormalVec it.s (it.C k).1 (it.C k).2 := by
    ext r; simp
  rw [hvec_eq, f.orientedNormalVec_ne_zero_iff] at hcol_ne
  exact hcol_ne

/-- Single iteration of Algorithm 3 (`alg:FindVertex`): advances maximally along `it.v` ignoring
indices in `it.C`, appends the newly hit neuron `cStar`, updates `A⁺` via `AddAxis`, and projects
`it.v` onto the orthogonal complement. -/
noncomputable def findVertexStep {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) {m : ℕ}
    (it : FindVertexIterate f m) : Option (FindVertexIterate f (m + 1)) :=
  let ignore := Finset.univ.image it.C
  match f.advanceMaxResult it.x it.v it.s ignore with
  | none => none
  | some (tStar, cStar) =>
      let x' := it.x + tStar • it.v
      let P' := f.addAxis it.P it.C it.s cStar
      let C' := Fin.snoc it.C cStar
      let v' := it.v - f.projectNormal P' C' it.s it.v
      some ⟨x', v', it.s, C', P'⟩

/-- If `findVertexStep` returns `none` with `it.v ≠ 0` under `FindVertexInvariant`, then `f.eval` is
unbounded below on `ℝ^{n₀}`. -/
theorem findVertexStep_none_unbounded_below {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    {m : ℕ} {it : FindVertexIterate f m} (hit : FindVertexInvariant it) (hv : it.v ≠ 0)
    (hres : findVertexStep f it = none) :
    ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M := by
  let ignore := Finset.univ.image it.C
  have hnone : f.advanceMaxResult it.x it.v it.s ignore = none := by
    unfold findVertexStep at hres
    dsimp only at hres
    cases h : f.advanceMaxResult it.x it.v it.s ignore with
    | none => rfl
    | some p => rw [h] at hres; cases hres
  have hign : ∀ c ∈ ignore,
      f.subjReluArgs it.s it.x c.1 c.2 = 0 ∧ inner ℝ it.v (f.normalVec it.s c.1 c.2) = 0 := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨hit.2.2.1 k, ?_⟩
    have horth : it.v ∈ (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ := by
      rw [hit.2.2.2.2]
      exact Submodule.starProjection_apply_mem _ _
    have hmem : f.orientedNormalVec it.s (it.C k).1 (it.C k).2 ∈
        Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) := by
      rw [f.colSubspace_orientedNormalMatrix_eq_span]
      exact Submodule.subset_span ⟨it.C k, ⟨k, rfl⟩, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ _).mp horth _ hmem
    rw [real_inner_comm, f.inner_orientedNormalVec_eq, mul_eq_zero] at h0
    exact h0.resolve_left (orientSign_ne_zero _)
  have hgrad : inner ℝ it.v (f.gradient it.s) < 0 := by
    rw [hit.2.2.2.2, inner_starProjection_neg_self]
    have hv' :
        (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ.starProjection
          (-f.gradient it.s) ≠ 0 := by
      rw [← hit.2.2.2.2]; exact hv
    have hpos : 0 <
        ‖(Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ.starProjection
          (-f.gradient it.s)‖ ^ 2 :=
      by positivity
    linarith
  exact f.advanceMax_none_unbounded_below hit.1 hign hnone hgrad

/-- Soundness of a single `findVertexStep`: preserves `FindVertexInvariant`, maintains `s`, extends
`C` by `cStar`, and does not increase `f.eval`. -/
theorem findVertexStep_some_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) {m : ℕ}
    {it : FindVertexIterate f m} {it' : FindVertexIterate f (m + 1)}
    (hit : FindVertexInvariant it) (hres : findVertexStep f it = some it') :
    FindVertexInvariant it' ∧
      f.eval it'.x ≤ f.eval it.x ∧
      it'.s = it.s ∧
      ∀ k : Fin m, it'.C k.castSucc = it.C k := by
  let ignore := Finset.univ.image it.C
  have hsome : ∃ tStar cStar, f.advanceMaxResult it.x it.v it.s ignore = some (tStar, cStar) ∧
      it' = ⟨it.x + tStar • it.v,
        it.v - f.projectNormal (f.addAxis it.P it.C it.s cStar) (Fin.snoc it.C cStar) it.s it.v,
        it.s, Fin.snoc it.C cStar, f.addAxis it.P it.C it.s cStar⟩ := by
    unfold findVertexStep at hres
    dsimp only at hres
    cases h : f.advanceMaxResult it.x it.v it.s ignore with
    | none => rw [h] at hres; cases hres
    | some p =>
      rcases p with ⟨tStar, cStar⟩
      rw [h] at hres
      cases hres
      exact ⟨tStar, cStar, rfl, rfl⟩
  obtain ⟨tStar, cStar, hadv, rfl⟩ := hsome
  have horth : it.v ∈ (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ := by
    rw [hit.2.2.2.2]
    exact Submodule.starProjection_apply_mem _ _
  have hign : ∀ c ∈ ignore,
      f.subjReluArgs it.s it.x c.1 c.2 = 0 ∧ inner ℝ it.v (f.normalVec it.s c.1 c.2) = 0 := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨hit.2.2.1 k, ?_⟩
    have hmem : f.orientedNormalVec it.s (it.C k).1 (it.C k).2 ∈
        Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) := by
      rw [f.colSubspace_orientedNormalMatrix_eq_span]
      exact Submodule.subset_span ⟨it.C k, ⟨k, rfl⟩, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ _).mp horth _ hmem
    rw [real_inner_comm, f.inner_orientedNormalVec_eq, mul_eq_zero] at h0
    exact h0.resolve_left (orientSign_ne_zero _)
  obtain ⟨ht0, _, hcNotIgn, ⟨hinnerNeg, _⟩, hhit, hseg, hignZero⟩ :=
    advanceMax_some_spec_nonneg f hit.1 hign hadv
  have hcNotCol : f.orientedNormalVec it.s cStar.1 cStar.2 ∉
      Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) := by
    intro hmem
    have h0 := (Submodule.mem_orthogonal _ _).mp horth _ hmem
    rw [real_inner_comm] at h0
    linarith
  have hpinv' := f.addAxis_isFullRankLeftPinv hit.2.2.2.1 hcNotCol
  have hcompat' : it.s ∈ f.compatiblePatterns (it.x + tStar • it.v) :=
    (hseg tStar ⟨ht0, le_rfl⟩).1
  have heval' : f.eval (it.x + tStar • it.v) =
      f.eval it.x + tStar * inner ℝ it.v (f.gradient it.s) :=
    (hseg tStar ⟨ht0, le_rfl⟩).2
  let C' : Fin (m + 1) → NeuronIdx n := Fin.snoc it.C cStar
  have hinj' : Function.Injective C' := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        dsimp only [C'] at hij
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩) hcNotIgn
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        dsimp only [C'] at hij
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩) hcNotIgn
      | cast j' =>
        dsimp only [C'] at hij
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        rw [hit.2.1 hij]
  have hcrit' : ∀ k : Fin (m + 1),
      f.subjReluArgs it.s (it.x + tStar • it.v) (C' k).1 (C' k).2 = 0 := by
    intro k
    cases k using Fin.lastCases with
    | last =>
      have hlast : C' (Fin.last m) = cStar := Fin.snoc_last _ _
      rw [hlast]; exact hhit
    | cast k' =>
      have hcs : C' k'.castSucc = it.C k' := Fin.snoc_castSucc _ _ _
      rw [hcs]
      exact hignZero (it.C k') (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, rfl⟩)
  have hsubK : Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) ≤
      Matrix.colSubspace (f.orientedNormalMatrix it.s C') := by
    dsimp only [C']
    rw [f.orientedNormalMatrix_snoc]
    exact colSubspace_le_colSubspace_appendCol _ _
  have hv' : it.v - f.projectNormal (f.addAxis it.P it.C it.s cStar) C' it.s it.v =
      (Matrix.colSubspace (f.orientedNormalMatrix it.s C'))ᗮ.starProjection
        (-f.gradient it.s) := by
    rw [f.projectNormal_eq_starProjection hpinv'.2,
      sub_starProjection_eq_orthogonal_starProjection, hit.2.2.2.2]
    exact starProjection_orthogonal_comp_of_le hsubK (-f.gradient it.s)
  have hgrad_nonpos : inner ℝ it.v (f.gradient it.s) ≤ 0 := by
    rw [hit.2.2.2.2, inner_starProjection_neg_self]
    exact neg_nonpos.mpr (sq_nonneg _)
  have heval_le : f.eval (it.x + tStar • it.v) ≤ f.eval it.x := by
    rw [heval']
    nlinarith
  have hC' : ∀ k : Fin m, C' k.castSucc = it.C k := fun k ↦ Fin.snoc_castSucc _ _ _
  exact ⟨⟨hcompat', hinj', hcrit', hpinv'.2, hv'⟩, heval_le, rfl, hC'⟩

/-- After `n₀` steps of `FindVertex` in a regular network (`f.IsRegularPoint it.x`), the reached
position is a regular vertex, `C` bijects onto `C(x)`, and `P` is the exact inverse whose rows
are the feasible axes `f.feasibleAxis it.x it.s (it.C k)`. -/
theorem findVertex_reached_isRegularVertex {L : ℕ} {n : Fin (L + 1) → ℕ}
    {f : ReLUNetwork n} {it : FindVertexIterate f (n 0)}
    (hit : FindVertexInvariant it) (hreg : f.IsRegularPoint it.x) :
    f.IsRegularVertex it.x ∧
      Set.range it.C = (f.criticalIndices it.x : Set (NeuronIdx n)) ∧
      (∀ k : Fin (n 0), WithLp.toLp 2 (it.P k) = f.feasibleAxis it.x it.s (it.C k)) ∧
      it.P = (f.orientedNormalMatrix it.s it.C)⁻¹ := by
  have hsub : Finset.univ.image it.C ⊆ f.criticalIndices it.x := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    rw [hreg.criticalIndices_eq_subj hit.1]
    exact hit.mem_subjCriticalIndices k
  have hcard_le : (f.criticalIndices it.x).card ≤ n 0 := hreg.card_criticalIndices_le
  have hcard_img : (Finset.univ.image it.C).card = n 0 := by
    rw [Finset.card_image_of_injective _ hit.2.1, Finset.card_univ, Fintype.card_fin]
  have hEqFin : Finset.univ.image it.C = f.criticalIndices it.x :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img]; exact hcard_le)
  have hcard_eq : (f.criticalIndices it.x).card = n 0 := by rw [← hEqFin, hcard_img]
  have hdf : f.criticalDf it.x = 0 := by
    have hsum := hreg.card_criticalIndices_eq
    omega
  have hvtx : f.IsRegularVertex it.x := (f.isRegularVertex_def it.x).mpr
    ⟨(f.isVertex_def it.x).mpr hdf, hreg⟩
  have hrange : Set.range it.C = (f.criticalIndices it.x : Set (NeuronIdx n)) := by
    rw [← hEqFin, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hrows : ∀ k : Fin (n 0), WithLp.toLp 2 (it.P k) = f.feasibleAxis it.x it.s (it.C k) :=
    fun k ↦ f.row_leftPinv_eq_feasibleAxis hreg hit.1 hit.2.1 hrange hit.2.2.2.1 k
  have hA_inv : it.P = (f.orientedNormalMatrix it.s it.C)⁻¹ := by
    have hdet : IsUnit (f.orientedNormalMatrix it.s it.C).det :=
      Matrix.isUnit_det_of_left_inverse ((isFullRankLeftPinv_iff _ _).mp hit.2.2.2.1).1
    calc it.P = it.P * f.orientedNormalMatrix it.s it.C * (f.orientedNormalMatrix it.s it.C)⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right _ _ hdet).symm
      _ = 1 * (f.orientedNormalMatrix it.s it.C)⁻¹ := by
          rw [((isFullRankLeftPinv_iff _ _).mp hit.2.2.2.1).1]
      _ = (f.orientedNormalMatrix it.s it.C)⁻¹ := Matrix.one_mul _
  exact ⟨hvtx, hrange, hrows, hA_inv⟩

/-- Existence of a nonzero vector in `(Matrix.colSubspace (f.orientedNormalMatrix s C))ᗮ`
whenever `m < n₀`. -/
private theorem exists_mem_orthogonal_colSubspace_ne_zero {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) {m : ℕ} (hm : m < n 0) (s : ActivationPattern n)
    (C : Fin m → NeuronIdx n) :
    ∃ w : EuclideanSpace ℝ (Fin (n 0)),
      w ∈ (Matrix.colSubspace (f.orientedNormalMatrix s C))ᗮ ∧ w ≠ 0 := by
  let K := Matrix.colSubspace (f.orientedNormalMatrix s C)
  by_contra hnone
  push Not at hnone
  have hbot : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr hnone
  have hrank_add := K.finrank_add_finrank_orthogonal
  rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hrank_add
  have hspan_le : Module.finrank ℝ K ≤ m :=
    ((LinearEquiv.finrank_eq
        (LinearEquiv.ofEq K _ (colSubspace_eq_range_toEuclideanLin _))).trans_le
      (LinearMap.finrank_range_le _)).trans_eq finrank_euclideanSpace_fin
  omega

/-- Nonzero vector in the orthogonal complement
`(Matrix.colSubspace (f.orientedNormalMatrix s C))ᗮ` when `m < n 0`, used to recover from `v = 0`
stalls in `FindVertex`. -/
private noncomputable def orthogonalNonzeroVec {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) {m : ℕ} (hm : m < n 0) (s : ActivationPattern n)
    (C : Fin m → NeuronIdx n) : EuclideanSpace ℝ (Fin (n 0)) :=
  (exists_mem_orthogonal_colSubspace_ne_zero f hm s C).choose

private theorem orthogonalNonzeroVec_spec {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) {m : ℕ} (hm : m < n 0) (s : ActivationPattern n)
    (C : Fin m → NeuronIdx n) :
    orthogonalNonzeroVec f hm s C ∈ (Matrix.colSubspace (f.orientedNormalMatrix s C))ᗮ ∧
      orthogonalNonzeroVec f hm s C ≠ 0 :=
  (exists_mem_orthogonal_colSubspace_ne_zero f hm s C).choose_spec

/-- Repaired single iteration of `FindVertex`: uses `findVertexStep` when `it.v ≠ 0`, and when
`it.v = 0` (so `-∇_s ∈ Matrix.colSubspace (orientedNormalMatrix s C)`) selects a nonzero
orthogonal direction `±w ∈ (Matrix.colSubspace ...)ᗮ` hitting a new hyperplane boundary. -/
noncomputable def findVertexStepRepaired {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) {m : ℕ} (hm : m < n 0) (it : FindVertexIterate f m) :
    Option (FindVertexIterate f (m + 1)) := by
  classical
  exact if _ : it.v ≠ 0 then
    findVertexStep f it
  else
    let ignore := Finset.univ.image it.C
    let w := orthogonalNonzeroVec f hm it.s it.C
    let dir := match f.advanceMaxResult it.x w it.s ignore with
      | some _ => w
      | none => -w
    match f.advanceMaxResult it.x dir it.s ignore with
    | none => none
    | some (tStar, cStar) =>
        let x' := it.x + tStar • dir
        let P' := f.addAxis it.P it.C it.s cStar
        let C' := Fin.snoc it.C cStar
        some ⟨x', 0, it.s, C', P'⟩

/-- Soundness of `findVertexStepRepaired`: whenever `∃ x₀, f.IsVertex x₀`, returning `none`
certifies `it.v ≠ 0` and unboundedness below, while returning `some it'` preserves
`FindVertexInvariant` and does not increase `f.eval`. -/
theorem findVertexStepRepaired_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hvert : ∃ x₀, f.IsVertex x₀) {m : ℕ} (hm : m < n 0) {it : FindVertexIterate f m}
    (hit : FindVertexInvariant it) :
    match findVertexStepRepaired f hm it with
    | none => it.v ≠ 0 ∧ ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
    | some it' => FindVertexInvariant it' ∧ f.eval it'.x ≤ f.eval it.x ∧ it'.s = it.s := by
  dsimp only [findVertexStepRepaired]
  split_ifs with hv
  · cases hres : findVertexStep f it with
    | none => exact ⟨hv, findVertexStep_none_unbounded_below f hit hv hres⟩
    | some it' =>
      obtain ⟨hinv', hle, hs', _⟩ := findVertexStep_some_spec f hit hres
      exact ⟨hinv', hle, hs'⟩
  · push Not at hv
    let ignore := Finset.univ.image it.C
    let w := orthogonalNonzeroVec f hm it.s it.C
    have ⟨hw_mem, hw_ne⟩ := orthogonalNonzeroVec_spec f hm it.s it.C
    obtain ⟨c₀, hc₀⟩ := exists_inner_normalVec_ne_zero_of_isVertex f hvert it.s hw_ne
    have hor_ne : inner ℝ w (f.orientedNormalVec it.s c₀.1 c₀.2) ≠ 0 := by
      rw [f.inner_orientedNormalVec_eq]
      exact mul_ne_zero (orientSign_ne_zero _) hc₀
    have hc₀_notIgn : c₀ ∉ ignore := by
      intro hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
      have hspan : f.orientedNormalVec it.s (it.C k).1 (it.C k).2 ∈
          Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) := by
        rw [f.colSubspace_orientedNormalMatrix_eq_span]
        exact Submodule.subset_span ⟨it.C k, ⟨k, rfl⟩, rfl⟩
      rw [hk] at hspan
      have h0 := (Submodule.mem_orthogonal _ _).mp hw_mem _ hspan
      rw [real_inner_comm] at h0
      exact hor_ne h0
    let dir := match f.advanceMaxResult it.x w it.s ignore with
      | some _ => w
      | none => -w
    have hdir_mem : dir ∈ (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ := by
      dsimp only [dir]
      cases f.advanceMaxResult it.x w it.s ignore
      · exact Submodule.neg_mem _ hw_mem
      · exact hw_mem
    have hadv_ne : (f.advanceMaxCandidates dir it.s ignore).Nonempty := by
      dsimp only [dir]
      cases hwres : f.advanceMaxResult it.x w it.s ignore with
      | some p =>
        exact ⟨p.2, (f.advanceMaxResult_eq_some_spec hwres).1⟩
      | none =>
        have hemp := (f.advanceMaxResult_eq_none_iff it.x w it.s ignore).mp hwres
        have hnot : c₀ ∉ f.advanceMaxCandidates w it.s ignore := by simp [hemp]
        rw [f.mem_advanceMaxCandidates_iff] at hnot
        push Not at hnot
        have hpos : 0 < inner ℝ w (f.orientedNormalVec it.s c₀.1 c₀.2) :=
          lt_of_le_of_ne (hnot hc₀_notIgn) hor_ne.symm
        refine ⟨c₀, (f.mem_advanceMaxCandidates_iff (-w) it.s ignore c₀).mpr ⟨hc₀_notIgn, ?_⟩⟩
        rw [inner_neg_left]; linarith
    cases hdir_res : f.advanceMaxResult it.x dir it.s ignore with
    | none =>
      exfalso
      have hemp := (f.advanceMaxResult_eq_none_iff it.x dir it.s ignore).mp hdir_res
      exact hadv_ne.ne_empty hemp
    | some p =>
      rcases p with ⟨tStar, cStar⟩
      dsimp only
      have hign : ∀ c ∈ ignore, f.subjReluArgs it.s it.x c.1 c.2 = 0 ∧
          inner ℝ dir (f.normalVec it.s c.1 c.2) = 0 := by
        intro c hc
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
        refine ⟨hit.2.2.1 k, ?_⟩
        have hspan : f.orientedNormalVec it.s (it.C k).1 (it.C k).2 ∈
            Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) := by
          rw [f.colSubspace_orientedNormalMatrix_eq_span]
          exact Submodule.subset_span ⟨it.C k, ⟨k, rfl⟩, rfl⟩
        have h0 := (Submodule.mem_orthogonal _ _).mp hdir_mem _ hspan
        rw [real_inner_comm, f.inner_orientedNormalVec_eq, mul_eq_zero] at h0
        exact h0.resolve_left (orientSign_ne_zero _)
      obtain ⟨ht0, _, hcNotIgn, ⟨hinnerNeg, _⟩, hhit, hseg, hignZero⟩ :=
        advanceMax_some_spec_nonneg f hit.1 hign hdir_res
      have hcNotCol : f.orientedNormalVec it.s cStar.1 cStar.2 ∉
          Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) := by
        intro hmem
        have h0 := (Submodule.mem_orthogonal _ _).mp hdir_mem _ hmem
        rw [real_inner_comm] at h0
        linarith
      have hpinv' := f.addAxis_isFullRankLeftPinv hit.2.2.2.1 hcNotCol
      let C' : Fin (m + 1) → NeuronIdx n := Fin.snoc it.C cStar
      have hinj' : Function.Injective C' := by
        intro i j hij
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => rfl
          | cast j' =>
            dsimp only [C'] at hij
            rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩) hcNotIgn
        | cast i' =>
          cases j using Fin.lastCases with
          | last =>
            dsimp only [C'] at hij
            rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩) hcNotIgn
          | cast j' =>
            dsimp only [C'] at hij
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
            rw [hit.2.1 hij]
      have hcrit' : ∀ k : Fin (m + 1),
          f.subjReluArgs it.s (it.x + tStar • dir) (C' k).1 (C' k).2 = 0 := by
        intro k
        cases k using Fin.lastCases with
        | last =>
          have hlast : C' (Fin.last m) = cStar := Fin.snoc_last _ _
          rw [hlast]; exact hhit
        | cast k' =>
          have hcs : C' k'.castSucc = it.C k' := Fin.snoc_castSucc _ _ _
          rw [hcs]
          exact hignZero (it.C k') (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, rfl⟩)
      have hv_proj0 :
          (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ.starProjection
            (-f.gradient it.s) = 0 :=
        hit.2.2.2.2.symm.trans hv
      have hsubK : Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) ≤
          Matrix.colSubspace (f.orientedNormalMatrix it.s (Fin.snoc it.C cStar)) := by
        rw [f.orientedNormalMatrix_snoc]
        exact colSubspace_le_colSubspace_appendCol _ _
      have hv'_eq : (0 : EuclideanSpace ℝ (Fin (n 0))) =
          (Matrix.colSubspace
            (f.orientedNormalMatrix it.s (Fin.snoc it.C cStar)))ᗮ.starProjection
            (-f.gradient it.s) := by
        rw [← starProjection_orthogonal_comp_of_le hsubK (-f.gradient it.s), hv_proj0, map_zero]
      have hgrad_zero : inner ℝ dir (f.gradient it.s) = 0 := by
        have hdiff :
            -f.gradient it.s ∈ Matrix.colSubspace (f.orientedNormalMatrix it.s it.C) := by
          have hsub := sub_starProjection_eq_orthogonal_starProjection
            (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮ (-f.gradient it.s)
          rw [hv_proj0, sub_zero] at hsub
          have hmem_oo :
              -f.gradient it.s ∈ (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C))ᗮᗮ := by
            rw [hsub]
            exact Submodule.starProjection_apply_mem _ _
          rwa [← (Matrix.colSubspace (f.orientedNormalMatrix it.s it.C)).orthogonal_orthogonal]
        have h0 := (Submodule.mem_orthogonal _ _).mp hdir_mem _ hdiff
        rw [real_inner_comm, inner_neg_right, neg_eq_zero] at h0
        exact h0
      have heval_le : f.eval (it.x + tStar • dir) ≤ f.eval it.x := by
        rw [(hseg tStar ⟨ht0, le_rfl⟩).2, hgrad_zero, mul_zero, add_zero]
      exact ⟨⟨(hseg tStar ⟨ht0, le_rfl⟩).1, hinj', hcrit', hpinv'.2, hv'_eq⟩, heval_le, rfl⟩

/-- Auxiliary recursion advancing `FindVertexIterate` from step `m` to `n₀`. -/
private noncomputable def findVertexRepairedAux {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) : (m : ℕ) → m ≤ n 0 → FindVertexIterate f m →
      Option (FindVertexIterate f (n 0))
  | m, hm, it =>
    if hlt : m < n 0 then
      match findVertexStepRepaired f hlt it with
      | none => none
      | some it' => findVertexRepairedAux f (m + 1) hlt it'
    else
      some (cast (congrArg (FindVertexIterate f) (le_antisymm hm (Nat.le_of_not_lt hlt))) it)
termination_by m _ _ => n 0 - m

/-- Repaired `FindVertex` phase starting from `drlInitialize f x`. -/
noncomputable def findVertexRepaired {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) : Option (FindVertexIterate f (n 0)) :=
  findVertexRepairedAux f 0 (Nat.zero_le _) (FindVertexIterate.init f x)

/-- Specification of `findVertexRepairedAux` proved by induction on `k = n 0 - m`. -/
private theorem findVertexRepairedAux_spec {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (hreg : f.IsRegular) (hvert : ∃ x₀, f.IsVertex x₀) :
    ∀ (k m : ℕ) (hm : m ≤ n 0) (_hk : n 0 - m = k) (it : FindVertexIterate f m),
      FindVertexInvariant it →
      match findVertexRepairedAux f m hm it with
      | none => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
      | some it' => FindVertexInvariant it' ∧ f.IsRegularVertex it'.x ∧
          f.eval it'.x ≤ f.eval it.x := by
  intro k
  induction k with
  | zero =>
    intro m hm hk it hit
    have hEq : m = n 0 := by omega
    have hnot : ¬ m < n 0 := by omega
    unfold findVertexRepairedAux
    simp only [hnot, dite_false]
    subst hEq
    exact ⟨hit, (findVertex_reached_isRegularVertex hit ((f.isRegular_def).mp hreg it.x)).1,
      le_rfl⟩
  | succ k ih =>
    intro m hm hk it hit
    have hlt : m < n 0 := by omega
    unfold findVertexRepairedAux
    simp only [hlt, dite_true]
    have hspec := findVertexStepRepaired_spec f hvert hlt hit
    cases hstep : findVertexStepRepaired f hlt it with
    | none =>
      rw [hstep] at hspec
      exact hspec.2
    | some it' =>
      rw [hstep] at hspec
      dsimp only
      have hrec := ih (m + 1) hlt (by omega) it' hspec.1
      cases hsub : findVertexRepairedAux f (m + 1) hlt it' with
      | none => rw [hsub] at hrec; exact hrec
      | some it'' =>
        rw [hsub] at hrec
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.trans hspec.2.1⟩

/-- End-to-end specification of `findVertexRepaired`: for any regular network with a vertex and any
initial input `x`, either `findVertexRepaired f x = none` and `f.eval` is unbounded below, or it
returns `some it` with `FindVertexInvariant it`, `f.IsRegularVertex it.x`, and
`f.eval it.x ≤ f.eval x`. -/
theorem findVertexRepaired_spec {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    (hreg : f.IsRegular) (hvert : ∃ x₀, f.IsVertex x₀)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    match findVertexRepaired f x with
    | none => ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (n 0)), f.eval y < M
    | some it => FindVertexInvariant it ∧ f.IsRegularVertex it.x ∧
        f.eval it.x ≤ f.eval x :=
  findVertexRepairedAux_spec f hreg hvert (n 0) 0 (Nat.zero_le _) (Nat.sub_zero _)
    (FindVertexIterate.init f x) (findVertexInvariant_init f x)

/-! ### Counterexample to Unrepaired `alg:FindVertex` (`v = 0` Stall) -/

/-- Width tuple `(2, 2)` for `localMinWitnessNet`. -/
private abbrev fvWidths : Fin 2 → ℕ := ![2, 2]

/-- Standard basis vector helper at dimension `2`. -/
private def fvVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin (fvWidths 0)) :=
  WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

/-- Critical neuron `(0, 0)` of `localMinWitnessNet`. -/
private abbrev fvIdx00 : NeuronIdx fvWidths := ⟨(0 : Fin 1), (0 : Fin 2)⟩

/-- Critical neuron `(0, 1)` of `localMinWitnessNet`. -/
private abbrev fvIdx01 : NeuronIdx fvWidths := ⟨(0 : Fin 1), (1 : Fin 2)⟩

/-- Inner product with `(1/2, 0)` extracts half of the `0`-th coordinate. -/
private theorem inner_fvVec2_half0 (v : EuclideanSpace ℝ (Fin (fvWidths 0))) :
    inner ℝ (fvVec2 (1 / 2) 0) v = (1 / 2) * v.ofLp (0 : Fin 2) := by
  have hv : v = fvVec2 (v.ofLp (0 : Fin 2)) (v.ofLp (1 : Fin 2)) := by
    ext r; fin_cases r <;> rfl
  conv_lhs => rw [hv, EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct ![v.ofLp (0 : Fin 2), v.ofLp (1 : Fin 2)] (![1 / 2, 0] : Fin 2 → ℝ) =
    (1 / 2) * v.ofLp (0 : Fin 2)
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Inner product with `(0, 1/2)` extracts half of the `1`-st coordinate. -/
private theorem inner_fvVec2_half1 (v : EuclideanSpace ℝ (Fin (fvWidths 0))) :
    inner ℝ (fvVec2 0 (1 / 2)) v = (1 / 2) * v.ofLp (1 : Fin 2) := by
  have hv : v = fvVec2 (v.ofLp (0 : Fin 2)) (v.ofLp (1 : Fin 2)) := by
    ext r; fin_cases r <;> rfl
  conv_lhs => rw [hv, EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct ![v.ofLp (0 : Fin 2), v.ofLp (1 : Fin 2)] (![0, 1 / 2] : Fin 2 → ℝ) =
    (1 / 2) * v.ofLp (1 : Fin 2)
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- For every activation pattern `s` on `![2, 2]`, choosing `x` with coordinates `±1` matching
`s` makes `s` compatible at both `x` and `x + (1 / 2) • e` for any unit basis vector `e`. -/
private theorem localMinWitnessNet_compat_unit (s : ActivationPattern fvWidths) (a b : ℝ)
    (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    let x := fvVec2 (if s (0 : Fin 1) (0 : Fin 2) then 1 else -1)
      (if s (0 : Fin 1) (1 : Fin 2) then 1 else -1)
    s ∈ localMinWitnessNet.compatiblePatterns (x + fvVec2 a b) := by
  intro x
  rw [ReLUNetwork.mem_compatiblePatterns_iff, isCompatible_iff]
  intro l j
  have hl : l = 0 := Subsingleton.elim l 0
  subst hl
  rw [localMinWitnessNet.hyperplanePattern_apply]
  have hArgs := localMinWitnessNet_reluArgs (x + fvVec2 a b)
  fin_cases j
  · change 0 ≤ ((SignType.sign (localMinWitnessNet.reluArgs (x + fvVec2 a b)
        (0 : Fin 1) (0 : Fin 2)) : ℤ) : ℝ) * (actVal (s (0 : Fin 1) (0 : Fin 2)) - 1 / 2)
    rw [hArgs.1]
    have hx0 : (x + fvVec2 a b).ofLp (0 : Fin 2) =
        (if s (0 : Fin 1) (0 : Fin 2) then 1 else -1) + a := rfl
    rw [hx0]
    cases s (0 : Fin 1) (0 : Fin 2)
    · have hlt : (-1 : ℝ) + a < 0 := by linarith [(abs_le.mp ha).2]
      simp only [Bool.false_eq_true, ite_false, sign_neg hlt, actVal_false]; norm_num
    · have hgt : (0 : ℝ) < 1 + a := by linarith [(abs_le.mp ha).1]
      simp only [ite_true, sign_pos hgt, actVal_true]; norm_num
  · change 0 ≤ ((SignType.sign (localMinWitnessNet.reluArgs (x + fvVec2 a b)
        (0 : Fin 1) (1 : Fin 2)) : ℤ) : ℝ) * (actVal (s (0 : Fin 1) (1 : Fin 2)) - 1 / 2)
    rw [hArgs.2]
    have hx1 : (x + fvVec2 a b).ofLp (1 : Fin 2) =
        (if s (0 : Fin 1) (1 : Fin 2) then 1 else -1) + b := rfl
    rw [hx1]
    cases s (0 : Fin 1) (1 : Fin 2)
    · have hlt : (-1 : ℝ) + b < 0 := by linarith [(abs_le.mp hb).2]
      simp only [Bool.false_eq_true, ite_false, sign_neg hlt, actVal_false]; norm_num
    · have hgt : (0 : ℝ) < 1 + b := by linarith [(abs_le.mp hb).1]
      simp only [ite_true, sign_pos hgt, actVal_true]; norm_num

/-- Normal vectors of `localMinWitnessNet` are the standard basis vectors `(1, 0)` and `(0, 1)`
under every activation pattern `s`. -/
private theorem localMinWitnessNet_normalVec_fv (s : ActivationPattern fvWidths) :
    localMinWitnessNet.normalVec s fvIdx00.1 fvIdx00.2 = fvVec2 1 0 ∧
      localMinWitnessNet.normalVec s fvIdx01.1 fvIdx01.2 = fvVec2 0 1 := by
  let x := fvVec2 (if s (0 : Fin 1) (0 : Fin 2) then 1 else -1)
    (if s (0 : Fin 1) (1 : Fin 2) then 1 else -1)
  have hx0_eq : x + fvVec2 0 0 = x := by
    have h0 : fvVec2 0 0 = 0 := by ext r; fin_cases r <;> rfl
    rw [h0, add_zero]
  have hx0 : s ∈ localMinWitnessNet.compatiblePatterns x := by
    rw [← hx0_eq]
    exact localMinWitnessNet_compat_unit s 0 0 (by norm_num) (by norm_num)
  have hx1 : s ∈ localMinWitnessNet.compatiblePatterns (x + fvVec2 (1 / 2) 0) :=
    localMinWitnessNet_compat_unit s (1 / 2) 0 (by norm_num) (by norm_num)
  have hx2 : s ∈ localMinWitnessNet.compatiblePatterns (x + fvVec2 0 (1 / 2)) :=
    localMinWitnessNet_compat_unit s 0 (1 / 2) (by norm_num) (by norm_num)
  have hDiff1 : ∀ l j,
      localMinWitnessNet.reluArgs (x + fvVec2 (1 / 2) 0) l j - localMinWitnessNet.reluArgs x l j =
        inner ℝ (fvVec2 (1 / 2) 0) (localMinWitnessNet.normalVec s l j) := by
    intro l j
    have hA1 := congrFun (congrFun (localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem hx1) l) j
    have hA0 := congrFun (congrFun (localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem hx0) l) j
    rw [hA1, hA0, localMinWitnessNet.subjReluArgs_add, add_sub_cancel_left]
  have hDiff2 : ∀ l j,
      localMinWitnessNet.reluArgs (x + fvVec2 0 (1 / 2)) l j - localMinWitnessNet.reluArgs x l j =
        inner ℝ (fvVec2 0 (1 / 2)) (localMinWitnessNet.normalVec s l j) := by
    intro l j
    have hA2 := congrFun (congrFun (localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem hx2) l) j
    have hA0 := congrFun (congrFun (localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem hx0) l) j
    rw [hA2, hA0, localMinWitnessNet.subjReluArgs_add, add_sub_cancel_left]
  constructor <;> ext r <;> fin_cases r
  · have h := hDiff1 fvIdx00.1 fvIdx00.2
    rw [(localMinWitnessNet_reluArgs (x + fvVec2 (1 / 2) 0)).1,
      (localMinWitnessNet_reluArgs x).1, inner_fvVec2_half0] at h
    have he : (x + fvVec2 (1 / 2) 0).ofLp (0 : Fin 2) - x.ofLp (0 : Fin 2) = 1 / 2 := by
      change (x.ofLp (0 : Fin 2) + 1 / 2) - x.ofLp (0 : Fin 2) = 1 / 2; ring
    change (localMinWitnessNet.normalVec s fvIdx00.1 fvIdx00.2).ofLp (0 : Fin 2) = 1
    linarith
  · have h := hDiff2 fvIdx00.1 fvIdx00.2
    rw [(localMinWitnessNet_reluArgs (x + fvVec2 0 (1 / 2))).1,
      (localMinWitnessNet_reluArgs x).1, inner_fvVec2_half1] at h
    have he : (x + fvVec2 0 (1 / 2)).ofLp (0 : Fin 2) - x.ofLp (0 : Fin 2) = 0 := by
      change (x.ofLp (0 : Fin 2) + 0) - x.ofLp (0 : Fin 2) = 0; ring
    change (localMinWitnessNet.normalVec s fvIdx00.1 fvIdx00.2).ofLp (1 : Fin 2) = 0
    linarith
  · have h := hDiff1 fvIdx01.1 fvIdx01.2
    rw [(localMinWitnessNet_reluArgs (x + fvVec2 (1 / 2) 0)).2,
      (localMinWitnessNet_reluArgs x).2, inner_fvVec2_half0] at h
    have he : (x + fvVec2 (1 / 2) 0).ofLp (1 : Fin 2) - x.ofLp (1 : Fin 2) = 0 := by
      change (x.ofLp (1 : Fin 2) + 0) - x.ofLp (1 : Fin 2) = 0; ring
    change (localMinWitnessNet.normalVec s fvIdx01.1 fvIdx01.2).ofLp (0 : Fin 2) = 0
    linarith
  · have h := hDiff2 fvIdx01.1 fvIdx01.2
    rw [(localMinWitnessNet_reluArgs (x + fvVec2 0 (1 / 2))).2,
      (localMinWitnessNet_reluArgs x).2, inner_fvVec2_half1] at h
    have he : (x + fvVec2 0 (1 / 2)).ofLp (1 : Fin 2) - x.ofLp (1 : Fin 2) = 1 / 2 := by
      change (x.ofLp (1 : Fin 2) + 1 / 2) - x.ofLp (1 : Fin 2) = 1 / 2; ring
    change (localMinWitnessNet.normalVec s fvIdx01.1 fvIdx01.2).ofLp (1 : Fin 2) = 1
    linarith

/-- `localMinWitnessNet` (`max(x₁, 0) + max(x₂, 0)`) is a regular ReLU network everywhere on `ℝ²`.
-/
theorem localMinWitnessNet_isRegular : localMinWitnessNet.IsRegular := by
  rw [ReLUNetwork.isRegular_def]
  intro x
  rw [ReLUNetwork.isRegularPoint_def]
  intro s _
  have hnorm := localMinWitnessNet_normalVec_fv s
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let S := localMinWitnessNet.subjCriticalIndices s x
  let extendFn : NeuronIdx fvWidths → EuclideanSpace ℝ (Fin (fvWidths 0)) := fun c ↦
    if h : c ∈ S then g ⟨c, h⟩ • localMinWitnessNet.normalVec s c.1 c.2 else 0
  have hsum1 : (∑ c : S, g c • localMinWitnessNet.normalVec s c.1.1 c.1.2) =
      ∑ c ∈ S, extendFn c := by
    rw [← Finset.sum_coe_sort S extendFn]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change g c • localMinWitnessNet.normalVec s c.1.1 c.1.2 =
      if h : c.1 ∈ S then g ⟨c.1, h⟩ • localMinWitnessNet.normalVec s c.1.1 c.1.2 else 0
    simp only [c.2, dite_true]; rfl
  have huniv : (Finset.univ : Finset (NeuronIdx fvWidths)) = {fvIdx00, fvIdx01} := by
    ext ⟨l, j⟩
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, fvIdx00,
      fvIdx01]
    fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsum2 : ∑ c ∈ S, extendFn c = ∑ c : NeuronIdx fvWidths, extendFn c := by
    refine Finset.sum_subset (Finset.subset_univ S) fun c _ hcNot ↦ ?_
    change (if h : c ∈ S then g ⟨c, h⟩ • localMinWitnessNet.normalVec s c.1 c.2 else 0) = 0
    simp only [hcNot, dite_false]
  have hne : fvIdx00 ≠ fvIdx01 := by decide
  have hsum_pair : extendFn fvIdx00 + extendFn fvIdx01 = 0 := by
    rw [← Finset.sum_pair hne, ← huniv, ← hsum2, ← hsum1, hg]
  have hex0 : ∃ a : ℝ, extendFn fvIdx00 = a • fvVec2 1 0 ∧
      ∀ h0 : fvIdx00 ∈ S, a = g ⟨fvIdx00, h0⟩ := by
    by_cases h0 : fvIdx00 ∈ S
    · refine ⟨g ⟨fvIdx00, h0⟩, ?_, fun _ ↦ rfl⟩
      change (if h : fvIdx00 ∈ S then g ⟨fvIdx00, h⟩ • localMinWitnessNet.normalVec s
        fvIdx00.1 fvIdx00.2 else 0) = g ⟨fvIdx00, h0⟩ • fvVec2 1 0
      simp only [h0, dite_true, hnorm.1]
    · refine ⟨0, ?_, fun h0' ↦ absurd h0' h0⟩
      change (if h : fvIdx00 ∈ S then g ⟨fvIdx00, h⟩ • localMinWitnessNet.normalVec s
        fvIdx00.1 fvIdx00.2 else 0) = (0 : ℝ) • fvVec2 1 0
      simp only [h0, dite_false, zero_smul]
  have hex1 : ∃ b : ℝ, extendFn fvIdx01 = b • fvVec2 0 1 ∧
      ∀ h1 : fvIdx01 ∈ S, b = g ⟨fvIdx01, h1⟩ := by
    by_cases h1 : fvIdx01 ∈ S
    · refine ⟨g ⟨fvIdx01, h1⟩, ?_, fun _ ↦ rfl⟩
      change (if h : fvIdx01 ∈ S then g ⟨fvIdx01, h⟩ • localMinWitnessNet.normalVec s
        fvIdx01.1 fvIdx01.2 else 0) = g ⟨fvIdx01, h1⟩ • fvVec2 0 1
      simp only [h1, dite_true, hnorm.2]
    · refine ⟨0, ?_, fun h1' ↦ absurd h1' h1⟩
      change (if h : fvIdx01 ∈ S then g ⟨fvIdx01, h⟩ • localMinWitnessNet.normalVec s
        fvIdx01.1 fvIdx01.2 else 0) = (0 : ℝ) • fvVec2 0 1
      simp only [h1, dite_false, zero_smul]
  rcases hex0 with ⟨a, haEq, haMem⟩
  rcases hex1 with ⟨b, hbEq, hbMem⟩
  rw [haEq, hbEq] at hsum_pair
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (0 : Fin 2)) hsum_pair
  have hx1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (1 : Fin 2)) hsum_pair
  change a * 1 + b * 0 = 0 at hx0
  change a * 0 + b * 1 = 0 at hx1
  have ha0 : a = 0 := by linarith
  have hb0 : b = 0 := by linarith
  rcases i with ⟨⟨l, j⟩, hi⟩
  have hl : l = 0 := Subsingleton.elim l 0
  subst hl
  fin_cases j
  · have hi0 : fvIdx00 ∈ S := hi
    change g ⟨fvIdx00, hi0⟩ = 0
    rw [← haMem hi0, ha0]
  · have hi1 : fvIdx01 ∈ S := hi
    change g ⟨fvIdx01, hi1⟩ = 0
    rw [← hbMem hi1, hb0]

/-- Concrete counterexample to Algorithm 3 (`alg:FindVertex`): `localMinWitnessNet` satisfies both
standing assumptions of §4.1 (every point is regular, and `localMinWitnessPoint` is a vertex) as
well as the §4.1.2 interior assumption `C(x₀) = ∅` at `x₀ = (1, -1)` (with `∇_{S(x₀)} = (1, 0)`).
Starting at `x₀ = (1, -1)`, step 1 of `alg:FindVertex` lands at `(0, -1)` (which is not a vertex)
with projected search direction `v = 0`, and step 2 stalls with `findVertexStep = none` even
though `localMinWitnessNet.eval` is bounded below by `0`. -/
theorem findVertex_stall_counterexample :
    localMinWitnessNet.IsRegular ∧
      (∃ xᵥ, localMinWitnessNet.IsVertex xᵥ) ∧
      (∀ y, 0 ≤ localMinWitnessNet.eval y) ∧
      (let x0 : EuclideanSpace ℝ (Fin (![2, 2] 0)) := WithLp.toLp 2 ![1, -1]
       localMinWitnessNet.criticalIndices x0 = ∅ ∧
       localMinWitnessNet.gradient (localMinWitnessNet.activationPattern x0) ≠ 0 ∧
       ∃ it1 : FindVertexIterate localMinWitnessNet 1,
         findVertexStep localMinWitnessNet (FindVertexIterate.init localMinWitnessNet x0) =
           some it1 ∧
         ¬ localMinWitnessNet.IsVertex it1.x ∧
         it1.v = 0 ∧
         findVertexStep localMinWitnessNet it1 = none) := by
  refine ⟨localMinWitnessNet_isRegular,
    ⟨localMinWitnessPoint, ((localMinWitnessNet.isRegularVertex_def _).mp
      localMinWitnessNet_isRegularVertex).1⟩,
    fun y ↦ by rw [localMinWitnessNet_eval]; exact add_nonneg (le_max_right _ _) (le_max_right _ _),
    ?_⟩
  let x0 : EuclideanSpace ℝ (Fin (![2, 2] 0)) := fvVec2 1 (-1)
  let s0 := localMinWitnessNet.activationPattern x0
  have hargs0 := localMinWitnessNet_reluArgs x0
  have ha0 : localMinWitnessNet.reluArgs x0 fvIdx00.1 fvIdx00.2 = 1 := hargs0.1
  have ha1 : localMinWitnessNet.reluArgs x0 fvIdx01.1 fvIdx01.2 = -1 := hargs0.2
  have hcrit0 : localMinWitnessNet.criticalIndices x0 = ∅ := by
    have hreg0 : localMinWitnessNet.IsRegularPoint x0 :=
      (localMinWitnessNet.isRegular_def).mp localMinWitnessNet_isRegular x0
    rw [hreg0.criticalIndices_eq_subj
      (localMinWitnessNet.activationPattern_mem_compatiblePatterns x0)]
    ext ⟨l, j⟩
    rw [localMinWitnessNet.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero,
      ← congrFun (congrFun (localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem
        (localMinWitnessNet.activationPattern_mem_compatiblePatterns x0)) l) j]
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    fin_cases j
    · constructor
      · rintro ⟨h0, _⟩
        change localMinWitnessNet.reluArgs x0 fvIdx00.1 fvIdx00.2 = 0 at h0
        linarith
      · intro h; simp at h
    · constructor
      · rintro ⟨h0, _⟩
        change localMinWitnessNet.reluArgs x0 fvIdx01.1 fvIdx01.2 = 0 at h0
        linarith
      · intro h; simp at h
  have hs0_0 : s0 fvIdx00.1 fvIdx00.2 = true :=
    (localMinWitnessNet.activationPattern_eq_true_iff x0 fvIdx00.1 fvIdx00.2).mpr
      (by linarith [ha0])
  have hs0_1 : s0 fvIdx01.1 fvIdx01.2 = false :=
    (localMinWitnessNet.activationPattern_eq_false_iff x0 fvIdx01.1 fvIdx01.2).mpr
      (by linarith [ha1])
  have hgrad0 : localMinWitnessNet.gradient s0 = fvVec2 1 0 := by
    have hs0_x0 : s0 ∈ localMinWitnessNet.compatiblePatterns x0 :=
      localMinWitnessNet.activationPattern_mem_compatiblePatterns x0
    have hcompat_ball : ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 →
        s0 ∈ localMinWitnessNet.compatiblePatterns (x0 + fvVec2 a b) := by
      intro a b ha hb
      rw [ReLUNetwork.mem_compatiblePatterns_iff, isCompatible_iff]
      intro l j
      have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      rw [localMinWitnessNet.hyperplanePattern_apply]
      have hArgs := localMinWitnessNet_reluArgs (x0 + fvVec2 a b)
      fin_cases j
      · change 0 ≤ ((SignType.sign (localMinWitnessNet.reluArgs (x0 + fvVec2 a b)
          fvIdx00.1 fvIdx00.2) : ℤ) : ℝ) * (actVal (s0 fvIdx00.1 fvIdx00.2) - 1 / 2)
        rw [hArgs.1, hs0_0, actVal_true]
        have hx0 : (x0 + fvVec2 a b).ofLp (0 : Fin 2) = 1 + a := rfl
        rw [hx0, sign_pos (by linarith [(abs_le.mp ha).1])]; norm_num
      · change 0 ≤ ((SignType.sign (localMinWitnessNet.reluArgs (x0 + fvVec2 a b)
          fvIdx01.1 fvIdx01.2) : ℤ) : ℝ) * (actVal (s0 fvIdx01.1 fvIdx01.2) - 1 / 2)
        rw [hArgs.2, hs0_1, actVal_false]
        have hx1 : (x0 + fvVec2 a b).ofLp (1 : Fin 2) = -1 + b := rfl
        rw [hx1, sign_neg (by linarith [(abs_le.mp hb).2])]; norm_num
    have hx1 : s0 ∈ localMinWitnessNet.compatiblePatterns (x0 + fvVec2 (1 / 2) 0) :=
      hcompat_ball (1 / 2) 0 (by norm_num) (by norm_num)
    have hx2 : s0 ∈ localMinWitnessNet.compatiblePatterns (x0 + fvVec2 0 (1 / 2)) :=
      hcompat_ball 0 (1 / 2) (by norm_num) (by norm_num)
    have hd1 : inner ℝ (fvVec2 (1 / 2) 0) (localMinWitnessNet.gradient s0) = 1 / 2 := by
      have h1 := localMinWitnessNet.subjEval_eq_eval_of_mem hx1
      have h0 := localMinWitnessNet.subjEval_eq_eval_of_mem hs0_x0
      rw [localMinWitnessNet.subjEval_add, h0] at h1
      rw [localMinWitnessNet_eval, localMinWitnessNet_eval] at h1
      have h00 : (x0 + fvVec2 (1 / 2) 0).ofLp (0 : Fin 2) = 3 / 2 := by
        change (1 : ℝ) + 1 / 2 = 3 / 2; norm_num
      have h01 : (x0 + fvVec2 (1 / 2) 0).ofLp (1 : Fin 2) = -1 := by
        change (-1 : ℝ) + 0 = -1; norm_num
      have hx00 : x0.ofLp (0 : Fin 2) = 1 := rfl
      have hx01 : x0.ofLp (1 : Fin 2) = -1 := rfl
      rw [h00, h01, hx00, hx01] at h1
      linarith [max_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 2),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    have hd2 : inner ℝ (fvVec2 0 (1 / 2)) (localMinWitnessNet.gradient s0) = 0 := by
      have h2 := localMinWitnessNet.subjEval_eq_eval_of_mem hx2
      have h0 := localMinWitnessNet.subjEval_eq_eval_of_mem hs0_x0
      rw [localMinWitnessNet.subjEval_add, h0] at h2
      rw [localMinWitnessNet_eval, localMinWitnessNet_eval] at h2
      have h10 : (x0 + fvVec2 0 (1 / 2)).ofLp (0 : Fin 2) = 1 := by
        change (1 : ℝ) + 0 = 1; norm_num
      have h11 : (x0 + fvVec2 0 (1 / 2)).ofLp (1 : Fin 2) = -1 / 2 := by
        change (-1 : ℝ) + 1 / 2 = -1 / 2; norm_num
      have hx00 : x0.ofLp (0 : Fin 2) = 1 := rfl
      have hx01 : x0.ofLp (1 : Fin 2) = -1 := rfl
      rw [h10, h11, hx00, hx01] at h2
      linarith [max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    ext r
    fin_cases r
    · have hip := inner_fvVec2_half0 (localMinWitnessNet.gradient s0)
      change (localMinWitnessNet.gradient s0).ofLp (0 : Fin 2) = 1
      linarith
    · have hip := inner_fvVec2_half1 (localMinWitnessNet.gradient s0)
      change (localMinWitnessNet.gradient s0).ofLp (1 : Fin 2) = 0
      linarith
  have hgrad0_ne : localMinWitnessNet.gradient s0 ≠ 0 := by
    intro h0
    rw [hgrad0] at h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (0 : Fin 2)) h0
    change (1 : ℝ) = 0 at h1; norm_num at h1
  let it0 := FindVertexIterate.init localMinWitnessNet x0
  have hit0 := findVertexInvariant_init localMinWitnessNet x0
  have hv0 : it0.v = fvVec2 (-1) 0 := by
    change -localMinWitnessNet.gradient s0 = fvVec2 (-1) 0
    rw [hgrad0]
    ext r
    fin_cases r
    · change -((1 : ℝ)) = -1; norm_num
    · change -((0 : ℝ)) = 0; norm_num
  have hv0_ne : it0.v ≠ 0 := by
    intro h0
    rw [hv0] at h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (0 : Fin 2)) h0
    change (-1 : ℝ) = 0 at h1; norm_num at h1
  cases hstep0 : findVertexStep localMinWitnessNet it0 with
  | none =>
    exfalso
    obtain ⟨y, hy⟩ := findVertexStep_none_unbounded_below localMinWitnessNet hit0 hv0_ne hstep0 0
    have hnn := add_nonneg (le_max_right (y.ofLp (0 : Fin 2)) 0)
      (le_max_right (y.ofLp (1 : Fin 2)) 0)
    rw [← localMinWitnessNet_eval] at hnn
    linarith
  | some it1 =>
    have hspec := findVertexStep_some_spec localMinWitnessNet hit0 hstep0
    have hinv1 := hspec.1
    have hs1 : it1.s = s0 := hspec.2.2.1
    have hnotv : ¬ localMinWitnessNet.IsVertex it1.x := by
      intro hvtx1
      have hsub1 : (localMinWitnessNet.criticalIndices it1.x).card = 2 :=
        ((localMinWitnessNet.isRegularVertex_def _).mpr
          ⟨hvtx1, (localMinWitnessNet.isRegular_def).mp
            localMinWitnessNet_isRegular it1.x⟩).card_criticalIndices
      have hnorm := localMinWitnessNet_normalVec_fv s0
      have hc0_eq : it1.C 0 = fvIdx00 := by
        rcases hC : it1.C 0 with ⟨l, j⟩
        have hl : l = 0 := Subsingleton.elim l 0
        subst hl
        fin_cases j
        · rfl
        · exfalso
          unfold findVertexStep at hstep0
          dsimp only at hstep0
          cases hadv : localMinWitnessNet.advanceMaxResult it0.x it0.v it0.s
              (Finset.univ.image it0.C) with
          | none => rw [hadv] at hstep0; cases hstep0
          | some p =>
            rcases p with ⟨tStar, cStar⟩
            rw [hadv] at hstep0
            cases hstep0
            have hcand := (localMinWitnessNet.mem_advanceMaxCandidates_iff it0.v it0.s _ _).mp
              (localMinWitnessNet.advanceMaxResult_eq_some_spec hadv).1
            have hinner := hcand.2
            have hs_eq : it0.s = s0 := rfl
            have hcStar : cStar = fvIdx01 := hC
            rw [hs_eq, hcStar, localMinWitnessNet.inner_orientedNormalVec_eq, hnorm.2, hv0]
              at hinner
            have hip : inner ℝ (fvVec2 (-1) 0) (fvVec2 0 1) = 0 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              change dotProduct (![0, 1] : Fin 2 → ℝ) (![-1, 0] : Fin 2 → ℝ) = 0
              simp only [dotProduct, Fin.sum_univ_two]
              norm_num
            rw [hip, mul_zero] at hinner
            exact lt_irrefl 0 hinner
      have harg01_ne : localMinWitnessNet.reluArgs it1.x fvIdx01.1 fvIdx01.2 ≠ 0 := by
        have hEqA := localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem hinv1.1
        rw [congrFun (congrFun hEqA fvIdx01.1) fvIdx01.2]
        unfold findVertexStep at hstep0
        dsimp only at hstep0
        cases hadv : localMinWitnessNet.advanceMaxResult it0.x it0.v it0.s
            (Finset.univ.image it0.C) with
          | none => rw [hadv] at hstep0; cases hstep0
          | some p =>
            rcases p with ⟨tStar, cStar⟩
            rw [hadv] at hstep0
            cases hstep0
            change localMinWitnessNet.subjReluArgs s0 (it0.x + tStar • it0.v)
              fvIdx01.1 fvIdx01.2 ≠ 0
            rw [localMinWitnessNet.subjReluArgs_add_smul]
            have hx0_eq : it0.x = x0 := rfl
            have hA0 : localMinWitnessNet.subjReluArgs s0 it0.x fvIdx01.1 fvIdx01.2 = -1 := by
              rw [hx0_eq, ← congrFun (congrFun (localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem
                (localMinWitnessNet.activationPattern_mem_compatiblePatterns x0)) fvIdx01.1)
                fvIdx01.2]
              exact ha1
            have hip : inner ℝ it0.v (localMinWitnessNet.normalVec s0 fvIdx01.1 fvIdx01.2) = 0 := by
              rw [hv0, hnorm.2, EuclideanSpace.inner_eq_star_dotProduct]
              change dotProduct (![0, 1] : Fin 2 → ℝ) (![-1, 0] : Fin 2 → ℝ) = 0
              simp only [dotProduct, Fin.sum_univ_two]
              norm_num
            rw [hA0, hip, mul_zero, add_zero]
            norm_num
      have hnot01 : fvIdx01 ∉ localMinWitnessNet.criticalIndices it1.x := fun hmem ↦
        harg01_ne (localMinWitnessNet.reluArgs_eq_zero_of_mem_criticalIndices hmem)
      have hsub_all : localMinWitnessNet.criticalIndices it1.x ⊆ {fvIdx00} := by
        intro ⟨l, j⟩ hj
        have hl : l = 0 := Subsingleton.elim l 0
        subst hl
        fin_cases j
        · exact Finset.mem_singleton.mpr rfl
        · exact absurd hj hnot01
      have hle1 : (localMinWitnessNet.criticalIndices it1.x).card ≤ 1 :=
        (Finset.card_le_card hsub_all).trans (Finset.card_singleton _).le
      omega
    have hv1 : it1.v = 0 := by
      have hnorm := localMinWitnessNet_normalVec_fv s0
      have hc0_eq : it1.C 0 = fvIdx00 := by
        rcases hC : it1.C 0 with ⟨l, j⟩
        have hl : l = 0 := Subsingleton.elim l 0
        subst hl
        fin_cases j
        · rfl
        · exfalso
          unfold findVertexStep at hstep0
          dsimp only at hstep0
          cases hadv : localMinWitnessNet.advanceMaxResult it0.x it0.v it0.s
              (Finset.univ.image it0.C) with
          | none => rw [hadv] at hstep0; cases hstep0
          | some p =>
            rcases p with ⟨tStar, cStar⟩
            rw [hadv] at hstep0
            cases hstep0
            have hcand := (localMinWitnessNet.mem_advanceMaxCandidates_iff it0.v it0.s _ _).mp
              (localMinWitnessNet.advanceMaxResult_eq_some_spec hadv).1
            have hinner := hcand.2
            have hs_eq : it0.s = s0 := rfl
            have hcStar : cStar = fvIdx01 := hC
            rw [hs_eq, hcStar, localMinWitnessNet.inner_orientedNormalVec_eq, hnorm.2, hv0]
              at hinner
            have hip : inner ℝ (fvVec2 (-1) 0) (fvVec2 0 1) = 0 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              change dotProduct (![0, 1] : Fin 2 → ℝ) (![-1, 0] : Fin 2 → ℝ) = 0
              simp only [dotProduct, Fin.sum_univ_two]
              norm_num
            rw [hip, mul_zero] at hinner
            exact lt_irrefl 0 hinner
      have hmem_col : -localMinWitnessNet.gradient it1.s ∈
          Matrix.colSubspace (localMinWitnessNet.orientedNormalMatrix it1.s it1.C) := by
        rw [Matrix.mem_colSubspace_iff]
        refine ⟨fun _ ↦ -(2 * (actVal (s0 fvIdx00.1 fvIdx00.2) - 1 / 2)), Eq.symm ?_⟩
        ext r
        rw [hs1, hgrad0]
        change (localMinWitnessNet.orientedNormalMatrix s0 it1.C *ᵥ
          fun _ ↦ -(2 * (actVal (s0 fvIdx00.1 fvIdx00.2) - 1 / 2))) r = -(fvVec2 1 0).ofLp r
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        change localMinWitnessNet.orientedNormalMatrix s0 it1.C r 0 *
            (-(2 * (actVal (s0 fvIdx00.1 fvIdx00.2) - 1 / 2))) = -(fvVec2 1 0).ofLp r
        rw [ReLUNetwork.orientedNormalMatrix_apply, hc0_eq,
          localMinWitnessNet.orientedNormalVec_eq_smul, hnorm.1, hs0_0, actVal_true]
        fin_cases r <;> norm_num [fvVec2]
      have horth0 :
          (Matrix.colSubspace
            (localMinWitnessNet.orientedNormalMatrix it1.s it1.C))ᗮ.starProjection
            (-localMinWitnessNet.gradient it1.s) = 0 := by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
          (Submodule.zero_mem _) fun w hw ↦ ?_
        rw [sub_zero]
        exact (Submodule.mem_orthogonal _ _).mp hw _ hmem_col
      exact hinv1.2.2.2.2.trans horth0
    refine ⟨hcrit0, hgrad0_ne, it1, hstep0, hnotv, hv1, ?_⟩
    unfold findVertexStep
    dsimp only
    rw [hv1]
    have hemp : localMinWitnessNet.advanceMaxCandidates (0 : EuclideanSpace ℝ (Fin (fvWidths 0)))
        it1.s (Finset.univ.image it1.C) = ∅ := by
      ext c
      rw [localMinWitnessNet.mem_advanceMaxCandidates_iff, inner_zero_left]
      simp
    rw [(localMinWitnessNet.advanceMaxResult_eq_none_iff it1.x 0 it1.s _).mpr hemp]

end Papers.arxiv_2011_14895
