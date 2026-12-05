module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aathira Prasad, Puduru Viswanadha Reddy,
   "Open-loop potential difference games with inequality constraints", arXiv:2011.01674,
   https://arxiv.org/abs/2011.01674. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2011_01674.Defs

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Optimal Control Conditions (Theorems 3.2 and 3.3)

This module formalizes the Section 3 discrete-time inequality-constrained optimal control results
for Prasad and Reddy (`arXiv:2011.01674`), including counterexamples to the unconditioned literal
statements of Theorems 3.2 and 3.3 together with their sharp repairs under standard Lean axioms:

1. **Theorem 3.2**:
   - `theorem_3_2_counterexample_global_argmin`: failure of discrete-time global `argmin` in `u_k`
     under Assumption 2.1 when the instantaneous Lagrangian is nonconvex in `u_k`.
   - `theorem_3_2_counterexample_no_kkt`: failure of KKT multiplier existence under Assumption 2.1
     when `∂h_k / ∂v_k` has full row rank but joint MFCQ with `v_k ≥ 0` fails.
   - `NZDG.HasStageMFCQ`, `theorem_3_2_kkt_necessary`: sharp first-order KKT necessity under
     interiority of `u_k^*` and stagewise MFCQ, proved via `Optimization.NonlinearProgram` and
     Farkas duality.
   - `theorem_3_2_argmin_necessary`, `theorem_3_2_exists_argmin_of_convex`: sharp global `argmin`
     necessity when `L_k` is convex in `u_k` on `U_k`.
2. **Theorem 3.3**:
   - `theorem_3_3_counterexample`: failure of sufficiency when `(u_k^*, v_k^*)` satisfies the
     first-order `v_k`-complementarity condition without attaining the minimum of `L_k` in `v_k`.
   - `theorem_3_3_arrow_sufficient`: sharp Arrow-type discrete-time sufficiency theorem when
     `(u_k^*, v_k^*)` attains the convex minimized Lagrangians `L_k^*` and `L_K^*`.
   - `theorem_3_3_arrow_sufficient_of_convex_v`: corollary deriving global `(u, v)`-minimization
     from `SatisfiesOCPMinCond`, separability of `P_k` in `(u, v)` at `x_k^*`, and convexity of
     `L_k, L_K` in `v`.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient ContDiff

namespace Papers.arxiv_2011_01674

/-! ### Stagewise MFCQ Definition -/

namespace NZDG

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Stagewise Mangasarian–Fromovitz Constraint Qualification (MFCQ) for the inequality constraints
`h_k(x, v) ≥ 0` and `v ≥ 0` at `(x, v)`. -/
def HasStageMFCQ (G : NZDG N K n r m s) (k : Fin (K + 1)) (x : StateVec n)
    (v : JointVec s) : Prop :=
  ∃ d : JointVec s,
    (∀ j : Fin r, G.h k x v j = 0 →
      0 < fderiv ℝ (fun z ↦ G.h k x z j) v d) ∧
    (∀ p : JointIdx s, v p = 0 → 0 < d p)

/-- Definitional equality for `HasStageMFCQ`. -/
theorem hasStageMFCQ_def (G : NZDG N K n r m s) (k : Fin (K + 1)) (x : StateVec n)
    (v : JointVec s) :
    G.HasStageMFCQ k x v =
      ∃ d : JointVec s,
        (∀ j : Fin r, G.h k x v j = 0 →
          0 < fderiv ℝ (fun z ↦ G.h k x z j) v d) ∧
        (∀ p : JointIdx s, v p = 0 → 0 < d p) := by rfl

/-- Characterization of `HasStageMFCQ`. -/
@[simp] theorem hasStageMFCQ_iff (G : NZDG N K n r m s) {k : Fin (K + 1)} {x : StateVec n}
    {v : JointVec s} :
    G.HasStageMFCQ k x v ↔
      ∃ d : JointVec s,
        (∀ j : Fin r, G.h k x v j = 0 →
          0 < fderiv ℝ (fun z ↦ G.h k x z j) v d) ∧
        (∀ p : JointIdx s, v p = 0 → 0 < d p) := by rfl

end NZDG

open NZDG

/-! ### Private Helpers for Calculus, Convex Subgradients, and Farkas KKT -/

private lemma inner_euclideanSpace_eq_sum {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι) : ⟪a, b⟫_ℝ = ∑ j : ι, a j * b j := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

private lemma inner_nonneg_of_vecNonneg {ι : Type*} [Fintype ι]
    {a b : EuclideanSpace ℝ ι} (ha : VecNonneg a) (hb : VecNonneg b) : 0 ≤ ⟪a, b⟫_ℝ := by
  rw [vecNonneg_iff] at ha hb; rw [inner_euclideanSpace_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hb j)

private lemma hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x

private lemma hasDerivAt_comp_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
  (by simpa using hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v)).comp_hasDerivAt 0 (hasDerivAt_add_smul x v)

private lemma hasDerivAt_pi_fun {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin k → E} {f' : Fin k → E} {x : ℝ} (h : ∀ i, HasDerivAt (fun t ↦ f t i) (f' i) x) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasFDerivAt_pi.2 (fun i ↦ hasDerivAt_iff_hasFDerivAt.1 (h i)) using 1; ext t; simp

private lemma hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (f t, g t)) (f', g') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert (hasDerivAt_iff_hasFDerivAt.1 hf).prodMk (hasDerivAt_iff_hasFDerivAt.1 hg) using 1
  ext <;> simp

private lemma hasFDerivAt_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {a : E} (hf : HasFDerivAt f f' a) :
    HasFDerivAt (fun x ↦ (f x) ^ 2) ((2 * f a) • f') a := by
  simpa [sq, two_mul, add_smul] using hf.fun_mul hf

private lemma hasFDerivAt_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {a : E} (hf : HasFDerivAt f f' a) :
    HasFDerivAt (fun x ↦ (f x) ^ 3) ((3 * (f a) ^ 2) • f') a := by
  convert (hasFDerivAt_sq hf).fun_mul hf using 1
  · ext x; ring
  · ext w; simp; ring

private lemma hasDerivAt_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) : HasDerivAt (fun t : ℝ ↦ x - t • d) (-d) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_sub x

private lemma hasDerivAt_const_of_eq {f : ℝ → ℝ} (h : ∀ t, f t = f 0) : HasDerivAt f 0 0 := by
  rw [funext h]; exact hasDerivAt_const 0 (f 0)

private lemma hasDerivAt_sum_single {α : Type*} [Fintype α] {F : α → ℝ → ℝ} {k : α} {v : ℝ}
    (hk : HasDerivAt (F k) v 0) (hne : ∀ j ≠ k, ∀ t, F j t = F j 0) :
    HasDerivAt (fun t ↦ ∑ j : α, F j t) v 0 := by
  classical
  have hall : ∀ j : α, HasDerivAt (F j) (if j = k then v else 0) 0 := fun j ↦ by
    by_cases h : j = k
    · subst h; simpa using hk
    · simp only [h, ↓reduceIte]; exact hasDerivAt_const_of_eq (hne j h)
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hall j

private lemma gradient_eq_of_fderiv_eq_inner {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} {w a : F} (hg : DifferentiableAt ℝ g w)
    (h : ∀ d : F, fderiv ℝ g w d = ⟪a, d⟫_ℝ) : gradient g w = a := by
  have hfd := (hasGradientAt_iff_hasFDerivAt.1 hg.hasGradientAt).fderiv
  refine ext_inner_right ℝ fun d ↦ ?_
  simpa [InnerProductSpace.toDual_apply_apply] using
    (congrArg (fun L : StrongDual ℝ F ↦ L d) hfd).symm.trans (h d)

private lemma ioi_subset_compl_zero : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ :=
  fun _ (ht : (0 : ℝ) < _) ↦ ne_of_gt ht

private lemma inner_sub_le_of_convexOn_hasGradientAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {φ : E → ℝ} {xStar g : E} (hconv : ConvexOn ℝ S φ)
    (hxStar : xStar ∈ S) {x : E} (hx : x ∈ S) (hφ : HasGradientAt φ g xStar) :
    ⟪g, x - xStar⟫_ℝ ≤ φ x - φ xStar := by
  set d := x - xStar
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ (xStar + t • d) - φ xStar) / t ≤ φ x - φ xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : (1 - t) • xStar + t • x = xStar + t • d := by
      simp only [d, sub_smul, one_smul, smul_sub]; abel
    have hcvx := hconv.2 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    rw [hcomb] at hcvx; exact (div_le_iff₀ ht.1).2 (by simp only [smul_eq_mul] at hcvx; linarith)
  have hφ' : HasFDerivAt φ (InnerProductSpace.toDual ℝ E g) (xStar + (0 : ℝ) • d) := by
    simpa using hasGradientAt_iff_hasFDerivAt.1 hφ
  have hψ : HasDerivAt (fun t : ℝ ↦ φ (xStar + t • d)) ⟪g, d⟫_ℝ 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hφ'.comp_hasDerivAt 0 (hasDerivAt_add_smul xStar d)
  have htend : Tendsto (fun t : ℝ ↦ (φ (xStar + t • d) - φ xStar) / t) (𝓝[>] 0) (𝓝 ⟪g, d⟫_ℝ) :=
    ((hasDerivAt_iff_tendsto_slope_zero.1 hψ).mono_left
      (nhdsWithin_mono 0 ioi_subset_compl_zero)).congr fun _ ↦ by
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul]; ring
  exact le_of_tendsto htend hle

private lemma inner_sub_le_of_convexOn_le_of_hasGradientAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M φ : E → ℝ} {xStar g : E} (hM_conv : ConvexOn ℝ Set.univ M)
    (hle : ∀ y, M y ≤ φ y) (heq : M xStar = φ xStar)
    (hφ : HasGradientAt φ g xStar) (x : E) : ⟪g, x - xStar⟫_ℝ ≤ M x - M xStar := by
  set d := x - xStar
  have hle_slope : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ xStar - φ (xStar - t • d)) / t ≤ M x - M xStar := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht; have h1t : 0 < 1 + t := by linarith
    have hab : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp
    have hcomb : (1 / (1 + t)) • (xStar - t • d) + (t / (1 + t)) • x = xStar := by
      have h1 : (1 / (1 + t)) * t = t / (1 + t) := by ring
      calc (1 / (1 + t)) • (xStar - t • d) + (t / (1 + t)) • x
          = (1 / (1 + t)) • xStar - ((1 / (1 + t)) * t) • (x - xStar) + (t / (1 + t)) • x := by
            rw [smul_sub, smul_smul]
        _ = (1 / (1 + t)) • xStar - (t / (1 + t)) • (x - xStar) + (t / (1 + t)) • x := by rw [h1]
        _ = (1 / (1 + t) + t / (1 + t)) • xStar := by rw [smul_sub, add_smul]; abel
        _ = xStar := by rw [hab, one_smul]
    have hcvx := hM_conv.2 (Set.mem_univ (xStar - t • d)) (Set.mem_univ x)
      (by positivity) (by positivity) hab
    rw [hcomb] at hcvx
    have htmp : (1 + t) * ((1 / (1 + t)) • M (xStar - t • d) + (t / (1 + t)) • M x) =
        M (xStar - t • d) + t * M x := by simp only [smul_eq_mul]; field_simp [h1t.ne']
    have hmul : (1 + t) * M xStar ≤ M (xStar - t • d) + t * M x :=
      htmp ▸ mul_le_mul_of_nonneg_left hcvx h1t.le
    exact (div_le_iff₀ ht_pos).2 (by linarith [hle (xStar - t • d)])
  have hφ' : HasFDerivAt φ (InnerProductSpace.toDual ℝ E g) (xStar - (0 : ℝ) • d) := by
    simpa using hasGradientAt_iff_hasFDerivAt.1 hφ
  have hψ : HasDerivAt (fun t : ℝ ↦ φ (xStar - t • d)) ⟪g, -d⟫_ℝ 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hφ'.comp_hasDerivAt 0 (hasDerivAt_sub_smul xStar d)
  have htend : Tendsto (fun t : ℝ ↦ (φ xStar - φ (xStar - t • d)) / t) (𝓝[>] 0) (𝓝 ⟪g, d⟫_ℝ) := by
    have h1 := ((hasDerivAt_iff_tendsto_slope_zero.1 hψ).mono_left
      (nhdsWithin_mono 0 ioi_subset_compl_zero)).neg
    rw [inner_neg_right, neg_neg] at h1
    exact h1.congr fun _ ↦ by simp only [zero_add, zero_smul, sub_zero, smul_eq_mul]; ring
  exact le_of_tendsto htend hle_slope

private lemma exists_kkt_of_forall_linearized_nonneg {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {x : E} (hx : P.IsFeasible x)
    (hnonneg : ∀ v ∈ P.linearizedFeasibleCone x, 0 ≤ fderiv ℝ P.obj x v) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam := by
  classical
  let A := {j : ιIneq // P.ineqCon j x = 0}
  let f : (ιEq ⊕ ιEq) ⊕ A → StrongDual ℝ E := Sum.elim
    (Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x) (fun i ↦ -fderiv ℝ (P.eqCon i) x))
    (fun j ↦ fderiv ℝ (P.ineqCon j.1) x)
  obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f
    (fderiv ℝ P.obj x) fun d hd ↦ hnonneg d
      ⟨fun i ↦ by
        linarith [show 0 ≤ fderiv ℝ (P.eqCon i) x d from hd (Sum.inl (Sum.inl i)),
          show 0 ≤ -(fderiv ℝ (P.eqCon i) x d) from hd (Sum.inl (Sum.inr i))],
       fun j hj ↦ hd (Sum.inr ⟨j, hj⟩)⟩
  let μ : ιEq → ℝ := fun i ↦ c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))
  let lam : ιIneq → ℝ := fun j ↦ if h : P.ineqCon j x = 0 then c (Sum.inr ⟨j, h⟩) else 0
  have hsum_lam : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x =
      ∑ j : A, c (Sum.inr j) • fderiv ℝ (P.ineqCon j.1) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ P.ineqCon j x = 0)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ ¬ P.ineqCon j x = 0),
        lam j • fderiv ℝ (P.ineqCon j) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2]
    rw [hinact, add_zero]
    refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.1 hj).2⟩ : A))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2])
  have hsum_eq : ∑ i : ιEq, μ i • fderiv ℝ (P.eqCon i) x =
      (∑ i : ιEq, c (Sum.inl (Sum.inl i)) • fderiv ℝ (P.eqCon i) x) +
      (∑ i : ιEq, c (Sum.inl (Sum.inr i)) • (-fderiv ℝ (P.eqCon i) x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; rw [sub_smul, smul_neg, sub_eq_add_neg]
  refine ⟨μ, lam, hx, fun j ↦ by dsimp only [lam]; split_ifs with h; exacts [hc_nn _, le_rfl],
    fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h], ?_⟩
  rw [sub_sub, hsum_eq, hsum_lam]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hcsum
  rw [show (∑ i : ιEq, c (Sum.inl (Sum.inl i)) • fderiv ℝ (P.eqCon i) x) +
      (∑ i : ιEq, c (Sum.inl (Sum.inr i)) • (-fderiv ℝ (P.eqCon i) x)) +
      (∑ j : A, c (Sum.inr j) • fderiv ℝ (P.ineqCon j.1) x) = fderiv ℝ P.obj x by
    simpa [f] using hcsum, sub_self]

private lemma contDiff_inner_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : E → F} (c : F) (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (fun x ↦ ⟪c, g x⟫_ℝ) := by
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    (InnerProductSpace.toDual ℝ F c).contDiff.comp hg

private lemma differentiableAt_instLagrangian_x {N K n r : ℕ} {m s : Fin N → ℕ}
    {G : NZDG N K n r m s} (hA : G.Assumption21) (P : PotentialCosts K n m s)
    (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s)
    (lamNext : StateVec n) (mu : ConCod r) :
    DifferentiableAt ℝ (fun y ↦ G.instLagrangian P k y u v lamNext mu) x := by
  simp only [NZDG.instLagrangian_apply]
  exact (((((P.contDiff_P k).comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).add
    (contDiff_inner_const _ ((hA.contDiff_f k).comp (contDiff_id.prodMk contDiff_const)))).sub
    (contDiff_inner_const _ ((hA.contDiff_h k.castSucc).comp
      (contDiff_id.prodMk contDiff_const)))).differentiable (by simp)).differentiableAt

private lemma differentiableAt_instLagrangian_u {N K n r : ℕ} {m s : Fin N → ℕ}
    {G : NZDG N K n r m s} (hA : G.Assumption21) (P : PotentialCosts K n m s)
    (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s)
    (lamNext : StateVec n) (mu : ConCod r) :
    DifferentiableAt ℝ (fun w ↦ G.instLagrangian P k x w v lamNext mu) u := by
  simp only [NZDG.instLagrangian_apply]
  exact (((((P.contDiff_P k).comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).add
    (contDiff_inner_const _ ((hA.contDiff_f k).comp (contDiff_const.prodMk contDiff_id)))).sub
    contDiff_const).differentiable (by simp)).differentiableAt

private lemma differentiableAt_instLagrangian_v {N K n r : ℕ} {m s : Fin N → ℕ}
    {G : NZDG N K n r m s} (hA : G.Assumption21) (P : PotentialCosts K n m s)
    (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s)
    (lamNext : StateVec n) (mu : ConCod r) :
    DifferentiableAt ℝ (fun w ↦ G.instLagrangian P k x u w lamNext mu) v := by
  simp only [NZDG.instLagrangian_apply]
  exact (((((P.contDiff_P k).comp ((contDiff_const (c := (x, u))).prodMk contDiff_id)).add
    contDiff_const).sub (contDiff_inner_const _ ((hA.contDiff_h k.castSucc).comp
      ((contDiff_const (c := x)).prodMk contDiff_id)))).differentiable (by simp)).differentiableAt

private lemma differentiableAt_termLagrangian_x {N K n r : ℕ} {m s : Fin N → ℕ}
    {G : NZDG N K n r m s} (hA : G.Assumption21) (P : PotentialCosts K n m s)
    (x : StateVec n) (v : JointVec s) (mu : ConCod r) :
    DifferentiableAt ℝ (fun y ↦ G.termLagrangian P y v mu) x := by
  simp only [NZDG.termLagrangian_apply]
  exact (((P.contDiff_PK.comp (contDiff_id.prodMk contDiff_const)).sub (contDiff_inner_const _
    ((hA.contDiff_h (Fin.last K)).comp (contDiff_id.prodMk contDiff_const)))).differentiable
    (by simp)).differentiableAt

private lemma differentiableAt_termLagrangian_v {N K n r : ℕ} {m s : Fin N → ℕ}
    {G : NZDG N K n r m s} (hA : G.Assumption21) (P : PotentialCosts K n m s)
    (x : StateVec n) (v : JointVec s) (mu : ConCod r) :
    DifferentiableAt ℝ (fun w ↦ G.termLagrangian P x w mu) v := by
  simp only [NZDG.termLagrangian_apply]
  exact (((P.contDiff_PK.comp (contDiff_const.prodMk contDiff_id)).sub (contDiff_inner_const _
    ((hA.contDiff_h (Fin.last K)).comp (contDiff_const.prodMk contDiff_id)))).differentiable
    (by simp)).differentiableAt

private lemma contDiff_euclideanSpace_proj {ι : Type*} [Fintype ι] (j : ι) :
    ContDiff ℝ 2 (fun v : EuclideanSpace ℝ ι ↦ v j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff

/-- Shared feasibility/regularity witness for 1D box constraints `h(x, v) = (B - v_0) • e_0`. -/
private lemma box_constraint_props {G : NZDG 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1)} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ k x v, G.h k x v = (B - v ⟨0, 0⟩) • EuclideanSpace.single 0 1) :
    (∀ k i x v, (G.feasibleVSlice k i x v).Nonempty) ∧
    (∀ k i x v, Convex ℝ (G.feasibleVSlice k i x v)) ∧
    (∀ k i x v, Bornology.IsBounded (G.feasibleVSlice k i x v)) ∧
    (∀ k i x v, Function.Surjective
      (fderiv ℝ (fun vi ↦ G.h k x (updatePlayerVec v i vi)) (playerVec v i))) ∧
    (∀ k, ContDiff ℝ 2 (fun p : StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1) ↦ G.h k p.1 p.2)) := by
  let e1 : ConCod 1 := EuclideanSpace.single 0 1
  have hmem : ∀ k x v (w : EuclideanSpace ℝ (Fin 1)),
      w ∈ G.feasibleVSlice k 0 x v ↔ 0 ≤ w 0 ∧ w 0 ≤ B := fun k x v w ↦ by
    rw [NZDG.mem_feasibleVSlice_iff, vecNonneg_iff, vecNonneg_iff]
    constructor
    · intro hw
      have h0 : 0 ≤ w 0 := by simpa using hw.2 ⟨0, 0⟩
      have h1 : 0 ≤ B - w 0 := by simpa [hh] using hw.1 0
      exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp [hh]; linarith,
        fun p ↦ by rcases p with ⟨i', j'⟩; obtain rfl : i' = 0 := Subsingleton.elim i' 0
                   obtain rfl : j' = 0 := Subsingleton.elim j' 0; simpa using h0⟩
  refine ⟨fun k i x v ↦ ?_, fun k i x v ↦ ?_, fun k i x v ↦ ?_, fun k i x v ↦ ?_, fun k ↦ ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0; exact ⟨0, (hmem k x v 0).2 ⟨le_rfl, hB⟩⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab; rw [hmem] at hw₁ hw₂ ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨B, fun w hw ↦ ?_⟩
    obtain ⟨h0, h1⟩ := (hmem k x v w).1 hw
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs]
    rwa [Real.sqrt_sq h0]
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ConCod 1 :=
      (-(EuclideanSpace.proj (0 : Fin 1))).smulRight e1
    have hfd : HasFDerivAt (fun vi ↦ G.h k x (updatePlayerVec v 0 vi)) L (playerVec v 0) := by
      rw [show (fun vi ↦ G.h k x (updatePlayerVec v 0 vi)) = fun vi ↦ B • e1 + L vi from
        funext fun vi ↦ by
          ext j; obtain rfl : j = 0 := Subsingleton.elim j 0; simp [hh, e1, L]; ring]
      have hadd := (hasFDerivAt_const (B • e1) (playerVec v 0)).add L.hasFDerivAt
      rwa [zero_add] at hadd
    rw [hfd.fderiv]; intro y; refine ⟨(-y 0) • EuclideanSpace.single 0 1, ?_⟩
    ext j; obtain rfl : j = 0 := Subsingleton.elim j 0; simp [L, e1]
  · rw [show (fun p : StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1) ↦ G.h k p.1 p.2) =
        fun p ↦ (B - p.2 ⟨0, 0⟩) • e1 from funext fun p ↦ hh k p.1 p.2]
    exact (contDiff_const.sub ((contDiff_euclideanSpace_proj
      (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 1))).comp contDiff_snd)).smul contDiff_const

/-! ### Theorem 3.2: Counterexamples to Literal Statement -/

/-- Counterexample to the literal global `argmin` condition in Theorem 3.2: there exist an `NZDG`
satisfying all four parts of Assumption 2.1 and potential costs `P` for which `(0, 0)` is
globally optimal for `OCP`, yet no multipliers `(λ, μ)` satisfy `SatisfiesOCPMinCond`. -/
theorem theorem_3_2_counterexample_global_argmin :
    ∃ (G : NZDG 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1))
      (P : PotentialCosts 1 1 (fun _ ↦ 1) (fun _ ↦ 1)),
      Nonempty G.Assumption21 ∧
      G.IsOCPOptimal P 0 0 ∧
      ¬ ∃ lam mu, G.SatisfiesOCPMinCond P 0 0 lam mu := by
  let e1 : StateVec 1 := EuclideanSpace.single 0 1
  let G : NZDG 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { x0 := 0, U := fun _ _ ↦ Set.univ, f := fun _ _ u ↦ (u ⟨0, 0⟩) • e1
      h := fun _ _ v ↦ (1 - v ⟨0, 0⟩) • e1
      g := fun _ _ _ u _ ↦ -(u ⟨0, 0⟩) ^ 2 + (u ⟨0, 0⟩) ^ 4, gK := fun _ x _ ↦ 2 * (x 0) ^ 2 }
  have hcu3 : ContDiff ℝ 2 (fun p : (StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1)) ×
      JointVec (fun _ : Fin 1 ↦ 1) ↦ p.1.2 ⟨0, 0⟩) :=
    (contDiff_euclideanSpace_proj (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 1))).comp
      (contDiff_snd.comp contDiff_fst)
  have hcx : ContDiff ℝ 2 (fun p : StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1) ↦ p.1 0) :=
    (contDiff_euclideanSpace_proj (0 : Fin 1)).comp contDiff_fst
  have hcu2 : ContDiff ℝ 2 (fun p : StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1) ↦ p.2 ⟨0, 0⟩) :=
    (contDiff_euclideanSpace_proj (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 1))).comp contDiff_snd
  let P : PotentialCosts 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { P := fun _ _ u _ ↦ -(u ⟨0, 0⟩) ^ 2 + (u ⟨0, 0⟩) ^ 4, PK := fun x _ ↦ 2 * (x 0) ^ 2
      contDiff_P := fun _ ↦ (hcu3.pow 2).neg.add (hcu3.pow 4)
      contDiff_PK := contDiff_const.mul (hcx.pow 2) }
  obtain ⟨hne, hcvx, hbdd, hsurj, hcd_h⟩ :=
    box_constraint_props (G := G) (B := 1) zero_le_one (fun _ _ _ ↦ rfl)
  have hA : G.Assumption21 :=
    { convex_reachableStates := fun k ↦ by
        refine Fin.cases ?_ (fun l ↦ ?_) k
        · rw [show G.reachableStates 0 = {0} by
            ext x; simp only [NZDG.mem_reachableStates_iff, NZDG.stateTraj_zero,
              Set.mem_singleton_iff]
            exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm,
              fun hx ↦ ⟨0, fun _ ↦ (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial, hx.symm⟩⟩]
          exact convex_singleton 0
        · obtain rfl : l = 0 := Subsingleton.elim l 0
          rw [show G.reachableStates (0 : Fin 1).succ = Set.univ by
            ext x; simp only [NZDG.mem_reachableStates_iff, Set.mem_univ, iff_true]
            refine ⟨fun _ ↦ (x 0) • EuclideanSpace.single ⟨0, 0⟩ 1,
              fun _ ↦ (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial, ?_⟩
            rw [NZDG.stateTraj_succ]; ext j
            obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1]]
          exact convex_univ
      feasibleV_nonempty := fun k i x v _ _ ↦ hne k i x v
      feasibleV_convex := fun k i x v _ ↦ hcvx k i x v
      feasibleV_bounded := fun k i x v _ ↦ hbdd k i x v
      dh_dv_surjective := hsurj
      gu := fun _ _ _ u ↦ -(u ⟨0, 0⟩) ^ 2 + (u ⟨0, 0⟩) ^ 4, gv := fun _ _ _ _ ↦ 0
      separable := fun _ _ _ _ _ ↦ by simp [G]
      contDiff_f := fun _ ↦ hcu2.smul contDiff_const, contDiff_h := hcd_h
      contDiff_gu := fun _ _ ↦ (hcu2.pow 2).neg.add (hcu2.pow 4)
      contDiff_gv := fun _ _ ↦ contDiff_const
      contDiff_gK := fun _ ↦ contDiff_const.mul (hcx.pow 2) }
  have hopt : G.IsOCPOptimal P 0 0 := by
    rw [NZDG.isOCPOptimal_iff, NZDG.isAdmissiblePair_iff]
    refine ⟨⟨fun _ ↦ (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial, fun k ↦ ⟨vecNonneg_iff.2 fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1],
      vecNonneg_iff.2 fun _ ↦ by simp⟩⟩, fun u v _ ↦ ?_⟩
    simp only [NZDG.potentialObj_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hx0 : G.stateTraj 0 (Fin.last 1) 0 = 0 := by
      rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, NZDG.stateTraj_succ]; simp [G, e1]
    have hxu : G.stateTraj u (Fin.last 1) 0 = u 0 ⟨0, 0⟩ := by
      rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, NZDG.stateTraj_succ]; simp [G, e1]
    change 2 * (G.stateTraj 0 (Fin.last 1) 0) ^ 2 + (-(0 : ℝ) ^ 2 + (0 : ℝ) ^ 4) ≤
      2 * (G.stateTraj u (Fin.last 1) 0) ^ 2 + (-(u 0 ⟨0, 0⟩) ^ 2 + (u 0 ⟨0, 0⟩) ^ 4)
    rw [hx0, hxu]; nlinarith [sq_nonneg (u 0 ⟨0, 0⟩), sq_nonneg ((u 0 ⟨0, 0⟩) ^ 2)]
  have hno : ¬ ∃ lam mu, G.SatisfiesOCPMinCond P 0 0 lam mu := by
    rintro ⟨lam, mu, hmin⟩; rw [NZDG.satisfiesOCPMinCond_def] at hmin
    have hlam1 : lam (Fin.last 1) = 0 := by
      have hstate : G.stateTraj 0 (Fin.last 1) = 0 := by
        rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, NZDG.stateTraj_succ]; simp [G, e1]
      have hgrad := hmin.2.2.1; rw [hstate] at hgrad
      let px : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have hder : HasFDerivAt (fun x ↦ G.termLagrangian P x 0 (mu (Fin.last 1)))
          (0 : StrongDual ℝ (StateVec 1)) 0 := by
        rw [show (fun x ↦ G.termLagrangian P x 0 (mu (Fin.last 1))) =
            fun x ↦ 2 * (px x) ^ 2 - ⟪mu (Fin.last 1), e1⟫_ℝ from
          funext fun x ↦ by simp [NZDG.termLagrangian_apply, P, G, e1, px]]
        simpa [px] using ((hasFDerivAt_sq (px.hasFDerivAt (x := 0))).const_mul 2).fun_sub
          (hasFDerivAt_const ⟪mu (Fin.last 1), e1⟫_ℝ 0)
      have h0 : gradient (fun x ↦ G.termLagrangian P x 0 (mu (Fin.last 1))) 0 = 0 :=
        (hasGradientAt_iff_hasFDerivAt.2 (by simpa using hder)).gradient
      change lam (Fin.last 1) =
        gradient (fun x ↦ G.termLagrangian P x 0 (mu (Fin.last 1))) 0 at hgrad
      rwa [h0] at hgrad
    let uHalf : JointVec (fun _ : Fin 1 ↦ 1) := (1 / 2 : ℝ) • EuclideanSpace.single ⟨0, 0⟩ 1
    have hmin0 := hmin.1 0 uHalf ((NZDG.mem_jointU_iff G).2 fun _ ↦ trivial)
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, hlam1] at hmin0
    simp only [NZDG.instLagrangian_apply, inner_zero_left, add_zero] at hmin0
    have hu_val : uHalf ⟨0, 0⟩ = 1 / 2 := by simp [uHalf]
    change -(0 : ℝ) ^ 2 + (0 : ℝ) ^ 4 - ⟪mu 0, G.h 0 _ 0⟫_ℝ ≤
      -(uHalf ⟨0, 0⟩) ^ 2 + (uHalf ⟨0, 0⟩) ^ 4 - ⟪mu 0, G.h 0 _ 0⟫_ℝ at hmin0
    rw [hu_val] at hmin0; norm_num at hmin0
  exact ⟨G, P, ⟨hA⟩, hopt, hno⟩

/-- Counterexample to first-order KKT necessity under Assumption 2.1 alone: full row rank of
`∂h_k / ∂v_k^i` does not prevent loss of MFCQ jointly with `v_k ≥ 0`, so an `OCP`-optimal pair
can fail to admit any KKT multipliers `(λ, μ)`. -/
theorem theorem_3_2_counterexample_no_kkt :
    ∃ (G : NZDG 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2))
      (P : PotentialCosts 1 1 (fun _ ↦ 1) (fun _ ↦ 2)),
      Nonempty G.Assumption21 ∧
      G.IsOCPOptimal P 0 0 ∧
      ¬ ∃ lam mu, G.SatisfiesOCPKKT P 0 0 lam mu := by
  let e1 : StateVec 1 := EuclideanSpace.single 0 1
  let G : NZDG 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 2) :=
    { x0 := 0, U := fun _ _ ↦ Set.univ, f := fun _ _ _ ↦ 0
      h := fun _ _ v ↦ (-v ⟨0, 0⟩ - (v ⟨0, 1⟩) ^ 2) • e1
      g := fun _ _ _ _ v ↦ -v ⟨0, 1⟩, gK := fun _ _ v ↦ -v ⟨0, 1⟩ }
  have hcv1 : ContDiff ℝ 2 (fun p : (StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1)) ×
      JointVec (fun _ : Fin 1 ↦ 2) ↦ p.2 ⟨0, 1⟩) :=
    (contDiff_euclideanSpace_proj (⟨0, 1⟩ : JointIdx (fun _ : Fin 1 ↦ 2))).comp contDiff_snd
  have hcv1' : ContDiff ℝ 2 (fun p : StateVec 1 × JointVec (fun _ : Fin 1 ↦ 2) ↦ p.2 ⟨0, 1⟩) :=
    (contDiff_euclideanSpace_proj (⟨0, 1⟩ : JointIdx (fun _ : Fin 1 ↦ 2))).comp contDiff_snd
  have hcv0' : ContDiff ℝ 2 (fun p : StateVec 1 × JointVec (fun _ : Fin 1 ↦ 2) ↦ p.2 ⟨0, 0⟩) :=
    (contDiff_euclideanSpace_proj (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 2))).comp contDiff_snd
  let P : PotentialCosts 1 1 (fun _ ↦ 1) (fun _ ↦ 2) :=
    { P := fun _ _ _ v ↦ -v ⟨0, 1⟩, PK := fun _ v ↦ -v ⟨0, 1⟩
      contDiff_P := fun _ ↦ hcv1.neg, contDiff_PK := hcv1'.neg }
  have hslice_eq : ∀ k x v, G.feasibleVSlice k 0 x v = {0} := fun k x v ↦ by
    ext w; rw [NZDG.mem_feasibleVSlice_iff, vecNonneg_iff, vecNonneg_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      have h0 : 0 ≤ w 0 := by simpa using hw.2 ⟨0, 0⟩
      have hh : 0 ≤ -w 0 - (w 1) ^ 2 := by simpa [G, e1] using hw.1 0
      have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
      have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1)]
      ext j; fin_cases j <;> simpa [PiLp.zero_apply]
    · rintro rfl
      exact ⟨fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1],
        fun p ↦ by rcases p with ⟨i', j'⟩; obtain rfl : i' = 0 := Subsingleton.elim i' 0
                   fin_cases j' <;> simp⟩
  have hst : ∀ u k, G.stateTraj u k = 0 := fun u k ↦
    Fin.cases (by simp [G]) (fun _ ↦ by simp [G]) k
  have h0U : ∀ k, (0 : JointVec (fun _ : Fin 1 ↦ 1)) ∈ G.jointU k := fun k ↦
    (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial
  have hA : G.Assumption21 :=
    { convex_reachableStates := fun k ↦ by
        rw [show G.reachableStates k = {0} by
          ext x; rw [NZDG.mem_reachableStates_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨u, _, hx⟩ ↦ by rw [hst] at hx; exact hx.symm,
            fun hx ↦ ⟨0, h0U, by rw [hst, hx]⟩⟩]
        exact convex_singleton 0
      feasibleV_nonempty := fun k i x v _ _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0; rw [hslice_eq]; exact Set.singleton_nonempty 0
      feasibleV_convex := fun k i x v _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0; rw [hslice_eq]; exact convex_singleton 0
      feasibleV_bounded := fun k i x v _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [hslice_eq]; exact Bornology.isBounded_singleton
      dh_dv_surjective := fun k i x v ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        let wStar := playerVec v 0
        let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ConCod 1 := (-p0 - (2 * wStar 1) • p1).smulRight e1
        have hfd : HasFDerivAt (fun vi ↦ G.h k x (updatePlayerVec v 0 vi)) L wStar := by
          rw [show (fun vi ↦ G.h k x (updatePlayerVec v 0 vi)) =
              fun vi ↦ (-p0 vi - (p1 vi) ^ 2) • e1 from funext fun vi ↦ by
            ext j; obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1, p0, p1]]
          have h0 := p0.hasFDerivAt (x := wStar)
          have h1 := hasFDerivAt_sq (p1.hasFDerivAt (x := wStar))
          convert (h0.fun_neg.fun_sub h1).smul_const e1 using 1
          ext w j; obtain rfl : j = 0 := Subsingleton.elim j 0; simp [L, p0, p1]
        rw [hfd.fderiv]; intro y; refine ⟨(-y 0) • EuclideanSpace.single 0 1, ?_⟩
        ext j; obtain rfl : j = 0 := Subsingleton.elim j 0; simp [L, p0, p1, e1]
      gu := fun _ _ _ _ ↦ 0, gv := fun _ _ _ v ↦ -v ⟨0, 1⟩
      separable := fun _ _ _ _ _ ↦ by simp [G]
      contDiff_f := fun _ ↦ contDiff_const
      contDiff_h := fun _ ↦ (hcv0'.neg.sub (hcv1'.pow 2)).smul contDiff_const
      contDiff_gu := fun _ _ ↦ contDiff_const
      contDiff_gv := fun _ _ ↦ hcv1'.neg, contDiff_gK := fun _ ↦ hcv1'.neg }
  have hopt : G.IsOCPOptimal P 0 0 := by
    rw [NZDG.isOCPOptimal_iff, NZDG.isAdmissiblePair_iff]
    refine ⟨⟨h0U, fun k ↦ ⟨vecNonneg_iff.2 fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1],
      vecNonneg_iff.2 fun _ ↦ by simp⟩⟩, fun u v hadm ↦ ?_⟩
    rw [NZDG.isAdmissiblePair_iff] at hadm
    have hv0 : ∀ k, v k ⟨0, 1⟩ = 0 := fun k ↦ by
      have h0 : 0 ≤ v k ⟨0, 0⟩ := (vecNonneg_iff.1 (hadm.2 k).2) ⟨0, 0⟩
      have hh : 0 ≤ -v k ⟨0, 0⟩ - (v k ⟨0, 1⟩) ^ 2 := by
        simpa [G, e1] using (vecNonneg_iff.1 (hadm.2 k).1) 0
      nlinarith [sq_nonneg (v k ⟨0, 1⟩)]
    simp only [NZDG.potentialObj_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    change -(0 : ℝ) + -(0 : ℝ) ≤ -v (Fin.last 1) ⟨0, 1⟩ + -v 0 ⟨0, 1⟩
    rw [hv0 (Fin.last 1), hv0 0]
  have hno : ¬ ∃ lam mu, G.SatisfiesOCPKKT P 0 0 lam mu := by
    rintro ⟨lam, mu, hkkt⟩; rw [NZDG.satisfiesOCPKKT_def] at hkkt
    let c := mu (Fin.last 1) 0
    let q0 : JointVec (fun _ : Fin 1 ↦ 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) ⟨0, 0⟩
    let q1 : JointVec (fun _ : Fin 1 ↦ 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) ⟨0, 1⟩
    let L : StrongDual ℝ (JointVec (fun _ : Fin 1 ↦ 2)) := -q1 + c • q0
    have hder : HasFDerivAt
        (fun v ↦ G.termLagrangian P (G.stateTraj 0 (Fin.last 1)) v (mu (Fin.last 1))) L 0 := by
      rw [show (fun v ↦ G.termLagrangian P (G.stateTraj 0 (Fin.last 1)) v (mu (Fin.last 1))) =
          fun v ↦ -q1 v - c * (-q0 v - (q1 v) ^ 2) from funext fun v ↦ by
        rw [NZDG.termLagrangian_apply, inner_euclideanSpace_eq_sum]; simp [P, G, e1, c, q0, q1]]
      have h0 := q0.hasFDerivAt (x := 0)
      have h1 := q1.hasFDerivAt (x := 0)
      convert h1.fun_neg.fun_sub ((h0.fun_neg.fun_sub (hasFDerivAt_sq h1)).const_mul c) using 1
      ext w; simp [L, q0, q1]
    have hfd := (hasGradientAt_iff_hasFDerivAt.1 hder.differentiableAt.hasGradientAt).unique hder
    have happ := congrArg (fun f : StrongDual ℝ _ ↦ f (EuclideanSpace.single ⟨0, 1⟩ 1)) hfd
    have hcoord : gradient (fun v ↦ G.termLagrangian P (G.stateTraj 0 (Fin.last 1)) v
        (mu (Fin.last 1))) 0 ⟨0, 1⟩ = -1 := by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right] at happ
      simpa [L, q0, q1] using happ
    have hge : 0 ≤ gradient (fun v ↦ G.termLagrangian P (G.stateTraj 0 (Fin.last 1)) v
        (mu (Fin.last 1))) 0 ⟨0, 1⟩ := (vecNonneg_iff.1 (vecComp_iff.1 hkkt.2.2.2.2.2).1) ⟨0, 1⟩
    linarith
  exact ⟨G, P, ⟨hA⟩, hopt, hno⟩

/-! ### Theorem 3.2: Sharp KKT Necessity and Convex `argmin` Repair -/

private def fullState {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (xTail : Fin K → StateVec n) : Fin (K + 1) → StateVec n :=
  Fin.cons G.x0 xTail

private lemma fullState_zero {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (xTail : Fin K → StateVec n) : fullState G xTail 0 = G.x0 := by
  simp [fullState]

private lemma fullState_succ {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (xTail : Fin K → StateVec n) (k : Fin K) :
    fullState G xTail k.succ = xTail k := by
  simp [fullState]

private lemma fullState_eq_stateTraj {N K n r : ℕ} {m s : Fin N → ℕ}
    {G : NZDG N K n r m s} {xTail : Fin K → StateVec n} {u : UProfile K m}
    (hstep : ∀ k : Fin K, xTail k = G.f k (fullState G xTail k.castSucc) (u k)) :
    fullState G xTail = G.stateTraj u :=
  funext fun t ↦ Fin.induction (by simp [fullState_zero])
    (fun k ih ↦ by rw [fullState_succ, hstep k, ih, NZDG.stateTraj_succ]) t

private lemma fullState_stateTraj {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (u : UProfile K m) :
    fullState G (fun k ↦ G.stateTraj u k.succ) = G.stateTraj u :=
  funext fun t ↦ Fin.cases (by simp [fullState_zero]) (fun k ↦ by simp [fullState_succ]) t

private lemma contDiff_fullState_eval {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (t : Fin (K + 1)) :
    ContDiff ℝ 2 (fun z : (Fin K → StateVec n) × UProfile K m × VProfile K s ↦
      fullState G z.1 t) := by
  refine Fin.cases (by simpa [fullState_zero] using contDiff_const) (fun k ↦ ?_) t
  have hfun : (fun z : (Fin K → StateVec n) × UProfile K m × VProfile K s ↦
      fullState G z.1 k.succ) = (fun f : Fin K → StateVec n ↦ f k) ∘ Prod.fst :=
    funext fun z ↦ fullState_succ G z.1 k
  rw [hfun]
  exact (contDiff_apply ℝ (fun _ : Fin K ↦ StateVec n) k).comp contDiff_fst

/-- Sharp KKT necessary condition for Theorem 3.2: under Assumption 2.1, interiority of `u_k^*`
in `U_k`, and stagewise MFCQ for `(h_k(x_k^*, ·) ≥ 0, v_k ≥ 0)`, any optimal solution `(u*, v*)`
of `OCP` admits co-states `λ` and constraint multipliers `μ` satisfying `SatisfiesOCPKKT`. -/
theorem theorem_3_2_kkt_necessary {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (hA : G.Assumption21) (P : PotentialCosts K n m s)
    {uStar : UProfile K m} {vStar : VProfile K s}
    (hopt : G.IsOCPOptimal P uStar vStar)
    (hu_int : ∀ k : Fin K, uStar k ∈ interior (G.jointU k))
    (hmfcq : ∀ k : Fin (K + 1), G.HasStageMFCQ k (G.stateTraj uStar k) (vStar k)) :
    ∃ (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r),
      G.SatisfiesOCPKKT P uStar vStar lam mu := by
  classical
  rw [NZDG.isOCPOptimal_iff, NZDG.isAdmissiblePair_iff] at hopt
  let E := (Fin K → StateVec n) × UProfile K m × VProfile K s
  have hE1 : ∀ (a b : E) (t : ℝ), (a + t • b).1 = a.1 + t • b.1 := fun _ _ _ ↦ rfl
  have hE21 : ∀ (a b : E) (t : ℝ), (a + t • b).2.1 = a.2.1 + t • b.2.1 := fun _ _ _ ↦ rfl
  have hE22 : ∀ (a b : E) (t : ℝ), (a + t • b).2.2 = a.2.2 + t • b.2.2 := fun _ _ _ ↦ rfl
  have hEa1 : ∀ (a b : E), (a + b).1 = a.1 + b.1 := fun _ _ ↦ rfl
  have hEa22 : ∀ (a b : E), (a + b).2.2 = a.2.2 + b.2.2 := fun _ _ ↦ rfl
  let ιEq := Fin K × Fin n
  let ιIneq := (Fin (K + 1) × Fin r) ⊕ (Fin (K + 1) × JointIdx s)
  let P_nlp : Optimization.NonlinearProgram E ιEq ιIneq :=
    { obj := fun z ↦
        P.PK (fullState G z.1 (Fin.last K)) (z.2.2 (Fin.last K)) +
          ∑ k : Fin K, P.P k (fullState G z.1 k.castSucc) (z.2.1 k) (z.2.2 k.castSucc)
      eqCon := fun i z ↦
        z.1 i.1 i.2 - G.f i.1 (fullState G z.1 i.1.castSucc) (z.2.1 i.1) i.2
      ineqCon := fun j z ↦
        match j with
        | Sum.inl (k, idx) => G.h k (fullState G z.1 k) (z.2.2 k) idx
        | Sum.inr (k, p) => z.2.2 k p }
  let xStar : Fin (K + 1) → StateVec n := G.stateTraj uStar
  let zStar : E := (fun k ↦ xStar k.succ, uStar, vStar)
  have hzStar_full : fullState G zStar.1 = xStar := fullState_stateTraj G uStar
  have hfull_zStar : fullState G (fun k ↦ xStar k.succ) = xStar := hzStar_full
  -- 1. Feasibility & local minimality
  have hfeas : P_nlp.IsFeasible zStar := by
    rw [Optimization.NonlinearProgram.isFeasible_iff]
    refine ⟨fun ⟨k, j⟩ ↦ ?_, fun q ↦ ?_⟩
    · change xStar k.succ j - G.f k (fullState G zStar.1 k.castSucc) (uStar k) j = 0
      rw [hzStar_full]; simp [xStar]
    · rcases q with ⟨k, idx⟩ | ⟨k, p⟩
      · change 0 ≤ G.h k (fullState G zStar.1 k) (vStar k) idx
        rw [hzStar_full]; exact (vecNonneg_iff.1 (hopt.1.2 k).1) idx
      · exact (vecNonneg_iff.1 (hopt.1.2 k).2) p
  have hmin : IsLocalMinOn P_nlp.obj P_nlp.feasibleSet zStar := by
    have hnhds : {z : E | ∀ k : Fin K, z.2.1 k ∈ G.jointU k} ∈ 𝓝 zStar := by
      have h1 : ∀ k : Fin K, {z : E | z.2.1 k ∈ G.jointU k} ∈ 𝓝 zStar := fun k ↦
        ((continuous_apply k).comp
          (continuous_fst.comp continuous_snd)).continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.1 (hu_int k))
      simpa [Set.iInter_ofPred] using Filter.iInter_mem.2 h1
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hzu hzfeas
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff] at hzfeas
    have hfull : fullState G z.1 = G.stateTraj z.2.1 :=
      fullState_eq_stateTraj fun k ↦ by
        ext j; have := hzfeas.1 (k, j)
        change z.1 k j - G.f k (fullState G z.1 k.castSucc) (z.2.1 k) j = 0 at this; linarith
    have hadm_z : G.IsAdmissiblePair z.2.1 z.2.2 :=
      (NZDG.isAdmissiblePair_iff G).2 ⟨hzu, fun k ↦ ⟨vecNonneg_iff.2 fun idx ↦ by
        have := hzfeas.2 (Sum.inl (k, idx))
        change 0 ≤ G.h k (fullState G z.1 k) (z.2.2 k) idx at this; rwa [hfull] at this,
        vecNonneg_iff.2 fun p ↦ hzfeas.2 (Sum.inr (k, p))⟩⟩
    have hobj_z : P_nlp.obj z = G.potentialObj P z.2.1 z.2.2 := by
      simp [P_nlp, hfull, NZDG.potentialObj_apply]
    have hobj_star : P_nlp.obj zStar = G.potentialObj P uStar vStar := by
      change P.PK (fullState G zStar.1 (Fin.last K)) (vStar (Fin.last K)) +
          ∑ k : Fin K, P.P k (fullState G zStar.1 k.castSucc) (uStar k) (vStar k.castSucc) = _
      rw [hzStar_full, NZDG.potentialObj_apply]
    rw [hobj_z, hobj_star]; exact hopt.2 z.2.1 z.2.2 hadm_z
  -- 2. Differentiability
  have hcu : ∀ k : Fin K, ContDiff ℝ 2 (fun z : E ↦ z.2.1 k) := fun k ↦
    (contDiff_apply ℝ (fun _ : Fin K ↦ JointVec m) k).comp (contDiff_fst.comp contDiff_snd)
  have hcv : ∀ k : Fin (K + 1), ContDiff ℝ 2 (fun z : E ↦ z.2.2 k) := fun k ↦
    (contDiff_apply ℝ (fun _ : Fin (K + 1) ↦ JointVec s) k).comp (contDiff_snd.comp contDiff_snd)
  have hcx : ∀ k : Fin K, ContDiff ℝ 2 (fun z : E ↦ z.1 k) := fun k ↦
    (contDiff_apply ℝ (fun _ : Fin K ↦ StateVec n) k).comp contDiff_fst
  have hObj_diff : DifferentiableAt ℝ P_nlp.obj zStar :=
    (((P.contDiff_PK.comp ((contDiff_fullState_eval G (Fin.last K)).prodMk
      (hcv (Fin.last K)))).add (ContDiff.sum fun k _ ↦
        (P.contDiff_P k).comp (((contDiff_fullState_eval G k.castSucc).prodMk (hcu k)).prodMk
          (hcv k.castSucc)))).differentiable (by simp)).differentiableAt
  have hEq_diff : ∀ i : ιEq, DifferentiableAt ℝ (P_nlp.eqCon i) zStar := fun ⟨k, j⟩ ↦
    ((((contDiff_euclideanSpace_proj j).comp (hcx k)).sub
      ((contDiff_euclideanSpace_proj j).comp ((hA.contDiff_f k).comp
        ((contDiff_fullState_eval G k.castSucc).prodMk (hcu k))))).differentiable
      (by simp)).differentiableAt
  have hIneq_diff : ∀ q : ιIneq, DifferentiableAt ℝ (P_nlp.ineqCon q) zStar := fun q ↦ by
    rcases q with ⟨k, idx⟩ | ⟨k, p⟩
    · exact (((contDiff_euclideanSpace_proj idx).comp
        ((hA.contDiff_h k).comp ((contDiff_fullState_eval G k).prodMk (hcv k)))).differentiable
        (by simp)).differentiableAt
    · exact (((contDiff_euclideanSpace_proj p).comp (hcv k)).differentiable
        (by simp)).differentiableAt
  -- 3. Explicit feasible curves along strict linearized directions → KKT via Farkas duality
  choose d_mfcq hd_h hd_v using fun k ↦ (NZDG.hasStageMFCQ_iff G).1 (hmfcq k)
  have hstrict_nonneg : ∀ w : E, (∀ i : ιEq, fderiv ℝ (P_nlp.eqCon i) zStar w = 0) →
      (∀ q ∈ P_nlp.activeSet zStar, 0 < fderiv ℝ (P_nlp.ineqCon q) zStar w) →
      0 ≤ fderiv ℝ P_nlp.obj zStar w := fun w hwEq hwIneq ↦ by
    let γ : ℝ → E := fun t ↦
      (fun k ↦ G.stateTraj (uStar + t • w.2.1) k.succ, uStar + t • w.2.1, vStar + t • w.2.2)
    have hγ0 : γ 0 = zStar := by ext <;> simp [γ, zStar, xStar]
    let dxFull : Fin (K + 1) → StateVec n := Fin.cons 0 w.1
    have hγ_state : ∀ t_idx : Fin (K + 1),
        HasDerivAt (fun t : ℝ ↦ G.stateTraj (uStar + t • w.2.1) t_idx) (dxFull t_idx) 0 :=
      fun t_idx ↦ by
      refine Fin.induction
        (by simpa [dxFull, NZDG.stateTraj_zero] using hasDerivAt_const (0 : ℝ) G.x0)
        (fun k ih ↦ ?_) t_idx
      have hf_diff := ((hA.contDiff_f k).differentiable (by simp)).differentiableAt
        (x := (xStar k.castSucc, uStar k))
      have hstep : HasDerivAt (fun t : ℝ ↦ G.f k (G.stateTraj (uStar + t • w.2.1) k.castSucc)
          (uStar k + t • w.2.1 k))
          (fderiv ℝ (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2)
            (xStar k.castSucc, uStar k) (dxFull k.castSucc, w.2.1 k)) 0 := by
        have h0eq : (G.stateTraj (uStar + (0 : ℝ) • w.2.1) k.castSucc,
            uStar k + (0 : ℝ) • w.2.1 k) = (xStar k.castSucc, uStar k) := by simp [xStar]
        have hf_at : HasFDerivAt (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2)
            (fderiv ℝ (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2) (xStar k.castSucc, uStar k))
            (G.stateTraj (uStar + (0 : ℝ) • w.2.1) k.castSucc, uStar k + (0 : ℝ) • w.2.1 k) := by
          rw [h0eq]; exact hf_diff.hasFDerivAt
        exact hf_at.comp_hasDerivAt 0
          (hasDerivAt_prodMk ih (hasDerivAt_add_smul (uStar k) (w.2.1 k)))
      have hval_eq : fderiv ℝ (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2)
          (xStar k.castSucc, uStar k) (dxFull k.castSucc, w.2.1 k) = w.1 k := by
        ext j
        have heq0 := hwEq (k, j)
        have hcomp := hasDerivAt_comp_add_smul (v := w) (hEq_diff (k, j))
        have hfull_add : ∀ t : ℝ, fullState G (zStar + t • w).1 k.castSucc =
            xStar k.castSucc + t • dxFull k.castSucc := fun t ↦ by
          cases hk0 : k.1 with
          | zero => rw [show k.castSucc = 0 from Fin.ext hk0, fullState_zero]; simp [xStar, dxFull]
          | succ k' =>
            have hk'lt : k' < K := by omega
            have hks : k.castSucc = (⟨k', hk'lt⟩ : Fin K).succ := Fin.ext (by simp [hk0])
            rw [hks, fullState_succ, show dxFull (⟨k', hk'lt⟩ : Fin K).succ = w.1 ⟨k', hk'lt⟩ by
              exact Fin.cons_succ (α := fun _ ↦ StateVec n) (0 : StateVec n) w.1 ⟨k', hk'lt⟩]
            simp [hE1, zStar]
        have hder1 : HasDerivAt (fun t : ℝ ↦ (zStar + t • w).1 k j) (w.1 k j) 0 := by
          rw [show (fun t : ℝ ↦ (zStar + t • w).1 k j) = fun t ↦ zStar.1 k j + t * w.1 k j from
            funext fun t ↦ by simp [hE1, PiLp.add_apply, PiLp.smul_apply]]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.1 k j)).const_add (zStar.1 k j)
        have hder2 : HasDerivAt (fun t : ℝ ↦ G.f k (fullState G (zStar + t • w).1 k.castSucc)
            ((zStar + t • w).2.1 k) j)
            ((fderiv ℝ (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2)
              (xStar k.castSucc, uStar k) (dxFull k.castSucc, w.2.1 k)) j) 0 := by
          rw [show (fun t : ℝ ↦ G.f k (fullState G (zStar + t • w).1 k.castSucc)
              ((zStar + t • w).2.1 k) j) =
              fun t ↦ EuclideanSpace.proj (𝕜 := ℝ) j (G.f k (xStar k.castSucc +
                t • dxFull k.castSucc) (uStar k + t • w.2.1 k)) from
            funext fun t ↦ by rw [hfull_add t]; rfl]
          have hp := hasDerivAt_prodMk (hasDerivAt_add_smul (xStar k.castSucc) (dxFull k.castSucc))
            (hasDerivAt_add_smul (uStar k) (w.2.1 k))
          have hf_at : HasFDerivAt (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2)
              (fderiv ℝ (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2)
                (xStar k.castSucc, uStar k))
              (xStar k.castSucc + (0 : ℝ) • dxFull k.castSucc, uStar k + (0 : ℝ) • w.2.1 k) := by
            simpa using hf_diff.hasFDerivAt
          have hcomp_f := hf_at.comp_hasDerivAt 0 hp
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) j : StateVec n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
              hcomp_f
        linarith [hcomp.unique (hder1.sub hder2)]
      rw [hval_eq] at hstep; simpa [dxFull, NZDG.stateTraj_succ] using hstep
    have hγ_deriv : HasDerivAt γ w 0 :=
      hasDerivAt_prodMk (hasDerivAt_pi_fun fun k ↦ by simpa [dxFull] using hγ_state k.succ)
        (hasDerivAt_prodMk (hasDerivAt_add_smul uStar w.2.1) (hasDerivAt_add_smul vStar w.2.2))
    have hγ_feas : ∀ᶠ t : ℝ in 𝓝[≥] 0, γ t ∈ P_nlp.feasibleSet := by
      have hineq_ev : ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ q : ιIneq, 0 ≤ P_nlp.ineqCon q (γ t) :=
        Filter.eventually_all.2 fun q ↦ by
          by_cases hq : q ∈ P_nlp.activeSet zStar
          · have h1 : HasFDerivAt (P_nlp.ineqCon q) (fderiv ℝ (P_nlp.ineqCon q) zStar) (γ 0) := by
              rw [hγ0]; exact (hIneq_diff q).hasFDerivAt
            have hcomp : HasDerivAt (fun t ↦ P_nlp.ineqCon q (γ t))
                (fderiv ℝ (P_nlp.ineqCon q) zStar w) 0 := h1.comp_hasDerivAt 0 hγ_deriv
            have hslope : Tendsto (fun t : ℝ ↦ (P_nlp.ineqCon q (γ t) - P_nlp.ineqCon q zStar) / t)
                (𝓝[>] 0) (𝓝 (fderiv ℝ (P_nlp.ineqCon q) zStar w)) :=
              ((hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
                (nhdsWithin_mono 0 ioi_subset_compl_zero)).congr fun _ ↦ by
                  simp only [zero_add, hγ0, smul_eq_mul]; ring
            have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < P_nlp.ineqCon q (γ t) := by
              filter_upwards [hslope.eventually (Ioi_mem_nhds (hwIneq q hq)),
                self_mem_nhdsWithin] with t ht ht0
              have ht_pos : 0 < t := ht0; have hmul := mul_pos ht ht_pos
              rwa [div_mul_cancel₀ _ ht_pos.ne',
                show P_nlp.ineqCon q zStar = 0 from hq, sub_zero] at hmul
            rw [eventually_nhdsWithin_iff] at hpos ⊢
            filter_upwards [hpos] with t ht ht0
            rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht0) with rfl | hlt
            · rw [hγ0]; exact hfeas.2 q
            · exact (ht hlt).le
          · have hc : Tendsto (fun t ↦ P_nlp.ineqCon q (γ t)) (𝓝 0) (𝓝 (P_nlp.ineqCon q zStar)) :=
              (hIneq_diff q).continuousAt.tendsto.comp
                (by simpa [hγ0] using hγ_deriv.continuousAt.tendsto)
            exact nhdsWithin_le_nhds
              ((hc.eventually (Ioi_mem_nhds (hfeas.ineqCon_pos_of_not_mem_activeSet hq))).mono
                fun _ h ↦ h.le)
      filter_upwards [hineq_ev] with t htI
      refine ⟨fun ⟨k, j⟩ ↦ ?_, htI⟩
      change G.stateTraj (uStar + t • w.2.1) k.succ j -
        G.f k (fullState G (fun l ↦ G.stateTraj (uStar + t • w.2.1) l.succ) k.castSucc)
          (uStar k + t • w.2.1 k) j = 0
      rw [fullState_stateTraj]; simp
    have hobj_at : HasFDerivAt P_nlp.obj (fderiv ℝ P_nlp.obj zStar) (γ 0) := by
      rw [hγ0]; exact hObj_diff.hasFDerivAt
    have hcomp_obj : HasDerivAt (fun t ↦ P_nlp.obj (γ t)) (fderiv ℝ P_nlp.obj zStar w) 0 :=
      hobj_at.comp_hasDerivAt 0 hγ_deriv
    have hslope : Tendsto (fun t : ℝ ↦ (P_nlp.obj (γ t) - P_nlp.obj zStar) / t)
        (𝓝[>] 0) (𝓝 (fderiv ℝ P_nlp.obj zStar w)) :=
      ((hasDerivAt_iff_tendsto_slope_zero.1 hcomp_obj).mono_left
        (nhdsWithin_mono 0 ioi_subset_compl_zero)).congr fun _ ↦ by
          simp only [zero_add, hγ0, smul_eq_mul]; ring
    have hge_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (P_nlp.obj (γ t) - P_nlp.obj zStar) / t := by
      have hγ_cont : Tendsto γ (𝓝 0) (𝓝 zStar) := by simpa [hγ0] using hγ_deriv.continuousAt.tendsto
      have htend : Tendsto γ (𝓝[>] 0) (𝓝[P_nlp.feasibleSet] zStar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hγ_cont.mono_left nhdsWithin_le_nhds)
          (hγ_feas.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      filter_upwards [htend.eventually hmin, self_mem_nhdsWithin] with t ht ht0
      exact div_nonneg (sub_nonneg.2 ht) (show (0 : ℝ) < t from ht0).le
    exact ge_of_tendsto hslope hge_ev
  let dz_mfcq : E := (0, 0, d_mfcq)
  have hmfcq_eq : ∀ i : ιEq, fderiv ℝ (P_nlp.eqCon i) zStar dz_mfcq = 0 := fun ⟨k, j⟩ ↦
    (hasDerivAt_comp_add_smul (v := dz_mfcq) (hEq_diff (k, j))).unique
      (hasDerivAt_const_of_eq fun t ↦ by simp [P_nlp, dz_mfcq, hE1, hE21])
  have hmfcq_ineq : ∀ q ∈ P_nlp.activeSet zStar, 0 < fderiv ℝ (P_nlp.ineqCon q) zStar dz_mfcq := by
    intro q hq; rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hq
    rcases q with ⟨k, idx⟩ | ⟨k, p⟩
    · change G.h k (fullState G zStar.1 k) (vStar k) idx = 0 at hq; rw [hzStar_full] at hq
      have hcomp1 := hasDerivAt_comp_add_smul (v := dz_mfcq) (hIneq_diff (Sum.inl (k, idx)))
      have hdiff_h : DifferentiableAt ℝ (fun z : JointVec s ↦ G.h k (xStar k) z idx) (vStar k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) idx).differentiableAt.comp (vStar k)
          ((((hA.contDiff_h k).differentiable (by simp)).differentiableAt
            (x := (xStar k, vStar k))).comp (vStar k)
            ((differentiableAt_const (xStar k)).prodMk differentiableAt_id))
      have hcomp2 := hasDerivAt_comp_add_smul (v := d_mfcq k) hdiff_h
      rw [show (fun t : ℝ ↦ P_nlp.ineqCon (Sum.inl (k, idx)) (zStar + t • dz_mfcq)) =
          fun t ↦ G.h k (xStar k) (vStar k + t • d_mfcq k) idx from funext fun t ↦ by
        simp [P_nlp, dz_mfcq, hE1, hE22, zStar, hfull_zStar]] at hcomp1
      rw [hcomp1.unique hcomp2]; exact hd_h k idx hq
    · let L : E →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) p).comp
        ((ContinuousLinearMap.proj k).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      have hfun : P_nlp.ineqCon (Sum.inr (k, p)) = fun z ↦ L z := rfl
      rw [hfun, L.hasFDerivAt.fderiv]; exact hd_v k p hq
  have hlin_nonneg : ∀ v ∈ P_nlp.linearizedFeasibleCone zStar, 0 ≤ fderiv ℝ P_nlp.obj zStar v := by
    intro v hv
    have hpos : ∀ ε : ℝ, 0 < ε →
        0 ≤ fderiv ℝ P_nlp.obj zStar v + ε * fderiv ℝ P_nlp.obj zStar dz_mfcq := fun ε hε ↦ by
      simpa [map_add, map_smul, smul_eq_mul] using hstrict_nonneg (v + ε • dz_mfcq)
        (fun i ↦ by rw [map_add, map_smul, hv.1 i, hmfcq_eq i, smul_zero, add_zero])
        (fun q hq ↦ by
          rw [map_add, map_smul, smul_eq_mul]; linarith [hv.2 q hq, mul_pos hε (hmfcq_ineq q hq)])
    by_contra hlt; push Not at hlt
    set a := fderiv ℝ P_nlp.obj zStar v; set b := fderiv ℝ P_nlp.obj zStar dz_mfcq
    by_cases hb : b ≤ 0
    · linarith [hpos 1 zero_lt_one]
    · push Not at hb
      have h := hpos ((-a) / (2 * b)) (div_pos (by linarith) (by linarith))
      have hmul : (-a) / (2 * b) * b = -a / 2 := by field_simp [hb.ne']
      linarith
  obtain ⟨μ_eq, lam_ineq, hkkt⟩ := exists_kkt_of_forall_linearized_nonneg P_nlp hfeas hlin_nonneg
  -- 4. Unpack multipliers & extract all 6 OCP KKT conditions
  have hlag_stat : fderiv ℝ (fun z ↦ P_nlp.lagrangian z μ_eq lam_ineq) zStar = 0 :=
    ((P_nlp.isKKTPoint_iff_fderiv_lagrangian μ_eq lam_ineq hObj_diff hEq_diff hIneq_diff).1
      hkkt).2.2.2
  have hlag_diff : DifferentiableAt ℝ (fun z ↦ P_nlp.lagrangian z μ_eq lam_ineq) zStar :=
    (P_nlp.hasFDerivAt_lagrangian hObj_diff.hasFDerivAt (fun i ↦ (hEq_diff i).hasFDerivAt)
      (fun j ↦ (hIneq_diff j).hasFDerivAt)).differentiableAt
  have hdir_zero : ∀ dz : E,
      HasDerivAt (fun t : ℝ ↦ P_nlp.lagrangian (zStar + t • dz) μ_eq lam_ineq) 0 0 := fun dz ↦ by
    have h := hasDerivAt_comp_add_smul (v := dz) hlag_diff; rw [hlag_stat, zero_apply] at h; exact h
  let lamSucc : Fin K → StateVec n := fun k ↦ WithLp.toLp 2 (fun j ↦ μ_eq (k, j))
  let mu : Fin (K + 1) → ConCod r := fun k ↦ WithLp.toLp 2 (fun j ↦ lam_ineq (Sum.inl (k, j)))
  let nu : Fin (K + 1) → JointVec s := fun k ↦ WithLp.toLp 2 (fun p ↦ lam_ineq (Sum.inr (k, p)))
  let L_k (j : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s) : ℝ :=
    G.instLagrangian P j x u v (lamSucc j) (mu j.castSucc)
  let L_K (x : StateVec n) (v : JointVec s) : ℝ := G.termLagrangian P x v (mu (Fin.last K))
  let lam0 : StateVec n :=
    if hK : 0 < K then gradient (fun x ↦ L_k ⟨0, hK⟩ x (uStar ⟨0, hK⟩) (vStar 0)) G.x0
    else gradient (fun x ↦ L_K x (vStar (Fin.last K))) G.x0
  let lam : Fin (K + 1) → StateVec n := Fin.cons lam0 lamSucc
  have hlag_eq : ∀ z : E, P_nlp.lagrangian z μ_eq lam_ineq =
      L_K (fullState G z.1 (Fin.last K)) (z.2.2 (Fin.last K)) +
        (∑ k : Fin K, L_k k (fullState G z.1 k.castSucc) (z.2.1 k) (z.2.2 k.castSucc)) -
        (∑ k : Fin K, ⟪lamSucc k, z.1 k⟫_ℝ) - (∑ k : Fin (K + 1), ⟪nu k, z.2.2 k⟫_ℝ) := fun z ↦ by
    rw [Optimization.NonlinearProgram.lagrangian_apply]
    have hEqSum : ∑ i : ιEq, μ_eq i * P_nlp.eqCon i z =
        (∑ k : Fin K, ⟪lamSucc k, z.1 k⟫_ℝ) -
          ∑ k : Fin K, ⟪lamSucc k, G.f k (fullState G z.1 k.castSucc) (z.2.1 k)⟫_ℝ := by
      rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_euclideanSpace_eq_sum, inner_euclideanSpace_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change μ_eq (k, j) * (z.1 k j - G.f k (fullState G z.1 k.castSucc) (z.2.1 k) j) = _; ring
    have hIneqSum : ∑ q : ιIneq, lam_ineq q * P_nlp.ineqCon q z =
        (∑ k : Fin (K + 1), ⟪mu k, G.h k (fullState G z.1 k) (z.2.2 k)⟫_ℝ) +
          ∑ k : Fin (K + 1), ⟪nu k, z.2.2 k⟫_ℝ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_euclideanSpace_eq_sum]
    rw [hEqSum, hIneqSum, Fin.sum_univ_castSucc (f := fun k : Fin (K + 1) ↦
      ⟪mu k, G.h k (fullState G z.1 k) (z.2.2 k)⟫_ℝ)]
    simp only [P_nlp, L_K, L_k, NZDG.termLagrangian_apply, NZDG.instLagrangian_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  refine ⟨lam, mu, ?_⟩; rw [NZDG.satisfiesOCPKKT_def]
  have hcomp_mu : ∀ k : Fin (K + 1), VecComp (G.h k (xStar k) (vStar k)) (mu k) := fun k ↦ by
    rw [vecComp_iff]
    refine ⟨(hopt.1.2 k).1, vecNonneg_iff.2 fun j ↦ hkkt.2.1 (Sum.inl (k, j)), fun j ↦ ?_⟩
    have hc := hkkt.compl_slackness (Sum.inl (k, j))
    change lam_ineq (Sum.inl (k, j)) * G.h k (fullState G zStar.1 k) (vStar k) j = 0 at hc
    rw [hzStar_full] at hc; linarith [mul_comm (G.h k (xStar k) (vStar k) j) (mu k j)]
  have hcomp_nu : ∀ k : Fin (K + 1), VecComp (nu k) (vStar k) := fun k ↦
    vecComp_iff.2 ⟨vecNonneg_iff.2 fun p ↦ hkkt.2.1 (Sum.inr (k, p)), (hopt.1.2 k).2,
      fun p ↦ hkkt.compl_slackness (Sum.inr (k, p))⟩
  have hcond_u : ∀ k : Fin K, gradient (fun u ↦ G.instLagrangian P k (xStar k.castSucc) u
      (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (uStar k) = 0 := fun k ↦ by
    rw [show lam k.succ = lamSucc k by simp [lam]]
    refine gradient_eq_of_fderiv_eq_inner (differentiableAt_instLagrangian_u hA P k _ _ _ _ _)
      fun du ↦ ?_
    let dz : E := (0, Pi.single k du, 0); have h0 := hdir_zero dz; simp_rw [hlag_eq] at h0
    have hsum := hasDerivAt_sum_single (k := k)
      (F := fun j t ↦ L_k j (fullState G (zStar + t • dz).1 j.castSucc)
        ((zStar + t • dz).2.1 j) ((zStar + t • dz).2.2 j.castSucc))
      (by
        rw [show (fun t : ℝ ↦ L_k k (fullState G (zStar + t • dz).1 k.castSucc)
            ((zStar + t • dz).2.1 k) ((zStar + t • dz).2.2 k.castSucc)) =
            fun t ↦ L_k k (xStar k.castSucc) (uStar k + t • du) (vStar k.castSucc) from
          funext fun t ↦ by simp [dz, hE1, hE21, hE22, zStar, hfull_zStar]]
        exact hasDerivAt_comp_add_smul (v := du)
          (differentiableAt_instLagrangian_u hA P k _ _ _ _ _))
      (fun j hjk t ↦ by simp [dz, hE1, hE21, hE22, zStar, Pi.single_eq_of_ne hjk])
    have hc1 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
      L_K (fullState G (zStar + t • dz).1 (Fin.last K)) ((zStar + t • dz).2.2 (Fin.last K)))
      fun t ↦ by simp [dz, hE1, hE22]
    have hc2 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
      ∑ j : Fin K, ⟪lamSucc j, (zStar + t • dz).1 j⟫_ℝ) fun t ↦ by simp [dz, hE1]
    have hc3 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
      ∑ j : Fin (K + 1), ⟪nu j, (zStar + t • dz).2.2 j⟫_ℝ) fun t ↦ by simp [dz, hE22]
    simpa [L_k] using (((hc1.add hsum).sub hc2).sub hc3).unique h0
  have hcond_xTail : ∀ k : Fin K, lamSucc k =
      if hk : k.1 + 1 < K then
        gradient (fun x ↦ L_k ⟨k.1 + 1, hk⟩ x (uStar ⟨k.1 + 1, hk⟩)
          (vStar (⟨k.1 + 1, hk⟩ : Fin K).castSucc)) (xStar k.succ)
      else gradient (fun x ↦ L_K x (vStar (Fin.last K))) (xStar (Fin.last K)) := fun k ↦ by
    have hfull_x : ∀ (dx : StateVec n) (t : ℝ) (j : Fin (K + 1)),
        fullState G (zStar.1 + t • (Pi.single k dx : Fin K → StateVec n)) j =
          if j = k.succ then xStar k.succ + t • dx else xStar j := fun dx t j ↦ by
      refine Fin.cases (by rw [fullState_zero, ite_eq_right_iff.mpr
        (fun h ↦ absurd h.symm (Fin.succ_ne_zero k))]; simp [xStar]) (fun l ↦ ?_) j
      rw [fullState_succ]
      by_cases hlk : l = k
      · subst hlk; simp [zStar]
      · simp [zStar, Pi.single_eq_of_ne hlk,
          show l.succ ≠ k.succ from fun h ↦ hlk (Fin.succ_injective _ h)]
    have hlin_x : ∀ dx : StateVec n, HasDerivAt (fun t : ℝ ↦ ∑ j : Fin K,
        ⟪lamSucc j, (zStar + t • ((Pi.single k dx, 0, 0) : E)).1 j⟫_ℝ) ⟪lamSucc k, dx⟫_ℝ 0 :=
      fun dx ↦ hasDerivAt_sum_single (k := k)
        (by
          rw [show (fun t : ℝ ↦ ⟪lamSucc k, (zStar + t • ((Pi.single k dx, 0, 0) : E)).1 k⟫_ℝ) =
              fun t ↦ ⟪lamSucc k, xStar k.succ + t • dx⟫_ℝ from
            funext fun t ↦ by simp [hEa1, zStar]]
          simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
            (InnerProductSpace.toDual ℝ (StateVec n) (lamSucc k)).hasFDerivAt.comp_hasDerivAt 0
              (hasDerivAt_add_smul (xStar k.succ) dx))
        (fun j hjk t ↦ by simp [hEa1, Pi.single_eq_of_ne hjk])
    split_ifs with hk
    · let kNext : Fin K := ⟨k.1 + 1, hk⟩
      have hkNext_eq : kNext.castSucc = k.succ := Fin.ext rfl
      have hlast_ne : Fin.last K ≠ k.succ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      symm; refine gradient_eq_of_fderiv_eq_inner
        (differentiableAt_instLagrangian_x hA P kNext _ _ _ _ _) fun dx ↦ ?_
      let dz : E := (Pi.single k dx, 0, 0)
      have h0 := hdir_zero dz; simp_rw [hlag_eq] at h0
      have hc1 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
        L_K (fullState G (zStar + t • dz).1 (Fin.last K)) ((zStar + t • dz).2.2 (Fin.last K)))
        fun t ↦ by rw [hE1, hE22]; simp [dz, hfull_x dx t (Fin.last K), hlast_ne, hzStar_full]
      have hc3 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
        ∑ j : Fin (K + 1), ⟪nu j, (zStar + t • dz).2.2 j⟫_ℝ) fun t ↦ by simp [dz, hE22]
      have hsum := hasDerivAt_sum_single (k := kNext)
        (F := fun j t ↦ L_k j (fullState G (zStar + t • dz).1 j.castSucc)
          ((zStar + t • dz).2.1 j) ((zStar + t • dz).2.2 j.castSucc))
        (by
          rw [show (fun t : ℝ ↦ L_k kNext (fullState G (zStar + t • dz).1 kNext.castSucc)
              ((zStar + t • dz).2.1 kNext) ((zStar + t • dz).2.2 kNext.castSucc)) =
              fun t ↦ L_k kNext (xStar k.succ + t • dx) (uStar kNext) (vStar kNext.castSucc) from
            funext fun t ↦ by
              rw [hE1, hE21, hE22]; simp only [dz, smul_zero, add_zero]
              rw [hfull_x dx t kNext.castSucc, hkNext_eq]; simp [zStar]]
          exact hasDerivAt_comp_add_smul (v := dx)
            (differentiableAt_instLagrangian_x hA P kNext _ _ _ _ _))
        (fun j hjk t ↦ by
          have hne : j.castSucc ≠ k.succ := fun h ↦
            hjk (Fin.ext (by simpa [kNext] using congrArg Fin.val h))
          rw [hE1, hE21, hE22]; simp [dz, hfull_x dx t j.castSucc, hne, hzStar_full])
      linarith [(((hc1.add hsum).sub (hlin_x dx)).sub hc3).unique h0]
    · have hkLast : k.succ = Fin.last K := Fin.ext (by simp; omega)
      symm; refine gradient_eq_of_fderiv_eq_inner (differentiableAt_termLagrangian_x hA P _ _ _)
        fun dx ↦ ?_
      let dz : E := (Pi.single k dx, 0, 0)
      have h0 := hdir_zero dz; simp_rw [hlag_eq] at h0
      have htermK : HasDerivAt (fun t : ℝ ↦
          L_K (fullState G (zStar + t • dz).1 (Fin.last K)) ((zStar + t • dz).2.2 (Fin.last K)))
          (fderiv ℝ (fun x ↦ L_K x (vStar (Fin.last K))) (xStar (Fin.last K)) dx) 0 := by
        rw [show (fun t : ℝ ↦ L_K (fullState G (zStar + t • dz).1 (Fin.last K))
            ((zStar + t • dz).2.2 (Fin.last K))) =
            fun t ↦ L_K (xStar (Fin.last K) + t • dx) (vStar (Fin.last K)) from
          funext fun t ↦ by
            rw [hE1, hE22]; simp only [dz, smul_zero, add_zero, ← hkLast]
            rw [hfull_x dx t k.succ]; simp [zStar]]
        exact hasDerivAt_comp_add_smul (v := dx) (differentiableAt_termLagrangian_x hA P _ _ _)
      have hc2 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦ ∑ j : Fin K,
        L_k j (fullState G (zStar + t • dz).1 j.castSucc) ((zStar + t • dz).2.1 j)
          ((zStar + t • dz).2.2 j.castSucc)) fun t ↦ Finset.sum_congr rfl fun j _ ↦ by
        have hne : j.castSucc ≠ k.succ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        rw [hE1, hE21, hE22]; simp [dz, hfull_x dx t j.castSucc, hne, hzStar_full]
      have hc3 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
        ∑ j : Fin (K + 1), ⟪nu j, (zStar + t • dz).2.2 j⟫_ℝ) fun t ↦ by simp [dz, hE22]
      linarith [(((htermK.add hc2).sub (hlin_x dx)).sub hc3).unique h0]
  have hcond_adj : ∀ k : Fin K,
      lam k.castSucc = gradient (fun x ↦ G.instLagrangian P k x (uStar k)
        (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (xStar k.castSucc) := fun k ↦ by
    cases hk0 : k.1 with
    | zero =>
      have hKpos : 0 < K := by omega
      have hkeq : k = ⟨0, hKpos⟩ := Fin.ext hk0; subst hkeq
      rw [show (⟨0, hKpos⟩ : Fin K).castSucc = 0 from Fin.ext rfl,
        show lam (⟨0, hKpos⟩ : Fin K).succ = lamSucc ⟨0, hKpos⟩ from
          Fin.cons_succ (α := fun _ ↦ StateVec n) lam0 lamSucc ⟨0, hKpos⟩,
        show lam 0 = lam0 from Fin.cons_zero (α := fun _ ↦ StateVec n) lam0 lamSucc]
      simp [lam0, L_k, hKpos, xStar]
    | succ j =>
      let kPrev : Fin K := ⟨j, by omega⟩
      have hcast : k.castSucc = kPrev.succ := Fin.ext (by simp [kPrev, hk0])
      rw [hcast, show lam kPrev.succ = lamSucc kPrev by simp [lam],
        show lam k.succ = lamSucc k by simp [lam]]
      have hprev := hcond_xTail kPrev
      have hlt : kPrev.1 + 1 < K := by simp [kPrev]; omega
      simp only [hlt, ↓reduceDIte] at hprev
      have hkeq : (⟨kPrev.1 + 1, hlt⟩ : Fin K) = k := Fin.ext (by simp [kPrev, hk0])
      simpa [L_k, hkeq, hcast] using hprev
  have hcond_adjK : lam (Fin.last K) = gradient (fun x ↦ G.termLagrangian P x
      (vStar (Fin.last K)) (mu (Fin.last K))) (xStar (Fin.last K)) := by
    cases K with
    | zero => rw [show Fin.last 0 = 0 from rfl]; simp [lam, lam0, L_K, xStar]
    | succ K' =>
      let kLast : Fin (K' + 1) := Fin.last K'
      have hlast : Fin.last (K' + 1) = kLast.succ := Fin.ext (by simp [kLast])
      rw [hlast, show lam kLast.succ = lamSucc kLast by simp [lam]]
      have hprev := hcond_xTail kLast
      simp only [show ¬ kLast.1 + 1 < K' + 1 by simp [kLast], ↓reduceDIte] at hprev
      simpa [L_K, hlast] using hprev
  -- Conditions 5 & 6: v_k and v_K complementarity
  have hlin_v : ∀ (t0 : Fin (K + 1)) (dv : JointVec s), HasDerivAt (fun t : ℝ ↦
      ∑ j : Fin (K + 1), ⟪nu j, (zStar + t • ((0, 0, Pi.single t0 dv) : E)).2.2 j⟫_ℝ)
      ⟪nu t0, dv⟫_ℝ 0 := fun t0 dv ↦
    hasDerivAt_sum_single (k := t0)
      (by
        rw [show (fun t : ℝ ↦ ⟪nu t0, (zStar + t • ((0, 0, Pi.single t0 dv) : E)).2.2 t0⟫_ℝ) =
            fun t ↦ ⟪nu t0, vStar t0 + t • dv⟫_ℝ from funext fun t ↦ by simp [hEa22, zStar]]
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          (InnerProductSpace.toDual ℝ (JointVec s) (nu t0)).hasFDerivAt.comp_hasDerivAt 0
            (hasDerivAt_add_smul (vStar t0) dv))
      (fun j hjt t ↦ by simp [hEa22, Pi.single_eq_of_ne hjt])
  have hcond_v : ∀ k : Fin K, VecComp (gradient (fun v ↦ G.instLagrangian P k (xStar k.castSucc)
      (uStar k) v (lam k.succ) (mu k.castSucc)) (vStar k.castSucc)) (vStar k.castSucc) := fun k ↦ by
    suffices hgrad : gradient (fun v ↦ G.instLagrangian P k (xStar k.castSucc) (uStar k)
        v (lam k.succ) (mu k.castSucc)) (vStar k.castSucc) = nu k.castSucc by
      rw [hgrad]; exact hcomp_nu k.castSucc
    rw [show lam k.succ = lamSucc k by simp [lam]]
    refine gradient_eq_of_fderiv_eq_inner (differentiableAt_instLagrangian_v hA P k _ _ _ _ _)
      fun dv ↦ ?_
    let dz : E := (0, 0, Pi.single k.castSucc dv)
    have h0 := hdir_zero dz; simp_rw [hlag_eq] at h0
    have hc1 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
      L_K (fullState G (zStar + t • dz).1 (Fin.last K)) ((zStar + t • dz).2.2 (Fin.last K)))
      fun t ↦ by simp [dz, hE1, hE22]
    have hc2 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
      ∑ j : Fin K, ⟪lamSucc j, (zStar + t • dz).1 j⟫_ℝ) fun t ↦ by simp [dz, hE1]
    have hsum := hasDerivAt_sum_single (k := k)
      (F := fun j t ↦ L_k j (fullState G (zStar + t • dz).1 j.castSucc)
        ((zStar + t • dz).2.1 j) ((zStar + t • dz).2.2 j.castSucc))
      (by
        rw [show (fun t : ℝ ↦ L_k k (fullState G (zStar + t • dz).1 k.castSucc)
            ((zStar + t • dz).2.1 k) ((zStar + t • dz).2.2 k.castSucc)) =
            fun t ↦ L_k k (xStar k.castSucc) (uStar k) (vStar k.castSucc + t • dv) from
          funext fun t ↦ by simp [dz, hE1, hE21, hE22, zStar, hfull_zStar]]
        exact hasDerivAt_comp_add_smul (v := dv)
          (differentiableAt_instLagrangian_v hA P k _ _ _ _ _))
      (fun j hjk t ↦ by
        simp [dz, hE1, hE21, hE22, Pi.single_eq_of_ne
          (show j.castSucc ≠ k.castSucc from fun h ↦ hjk (Fin.castSucc_injective _ h))])
    linarith [(((hc1.add hsum).sub hc2).sub (hlin_v k.castSucc dv)).unique h0]
  have hcond_vK : VecComp (gradient (fun v ↦ G.termLagrangian P (xStar (Fin.last K)) v
      (mu (Fin.last K))) (vStar (Fin.last K))) (vStar (Fin.last K)) := by
    suffices hgrad : gradient (fun v ↦ G.termLagrangian P (xStar (Fin.last K)) v
        (mu (Fin.last K))) (vStar (Fin.last K)) = nu (Fin.last K) by
      rw [hgrad]; exact hcomp_nu (Fin.last K)
    refine gradient_eq_of_fderiv_eq_inner (differentiableAt_termLagrangian_v hA P _ _ _)
      fun dv ↦ ?_
    let dz : E := (0, 0, Pi.single (Fin.last K) dv)
    have h0 := hdir_zero dz; simp_rw [hlag_eq] at h0
    have htermK : HasDerivAt (fun t : ℝ ↦
        L_K (fullState G (zStar + t • dz).1 (Fin.last K)) ((zStar + t • dz).2.2 (Fin.last K)))
        (fderiv ℝ (fun v ↦ L_K (xStar (Fin.last K)) v) (vStar (Fin.last K)) dv) 0 := by
      rw [show (fun t : ℝ ↦ L_K (fullState G (zStar + t • dz).1 (Fin.last K))
          ((zStar + t • dz).2.2 (Fin.last K))) =
          fun t ↦ L_K (xStar (Fin.last K)) (vStar (Fin.last K) + t • dv) from
        funext fun t ↦ by simp [dz, hE1, hE22, zStar, hfull_zStar]]
      exact hasDerivAt_comp_add_smul (v := dv) (differentiableAt_termLagrangian_v hA P _ _ _)
    have hc1 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦ ∑ j : Fin K,
      L_k j (fullState G (zStar + t • dz).1 j.castSucc) ((zStar + t • dz).2.1 j)
        ((zStar + t • dz).2.2 j.castSucc)) fun t ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [dz, hE1, hE21, hE22]
    have hc2 := hasDerivAt_const_of_eq (f := fun t : ℝ ↦
      ∑ j : Fin K, ⟪lamSucc j, (zStar + t • dz).1 j⟫_ℝ) fun t ↦ by simp [dz, hE1]
    linarith [(((htermK.add hc1).sub hc2).sub (hlin_v (Fin.last K) dv)).unique h0]
  exact ⟨hcond_u, hcond_adj, hcond_adjK, hcomp_mu, hcond_v, hcond_vK⟩

/-- Sharp `argmin` upgrade for Theorem 3.2: if `(λ, μ)` satisfy `SatisfiesOCPKKT` at an
admissible `(u*, v*)` and each instantaneous Lagrangian `u ↦ L_k(x_k^*, u, v_k^*, λ_{k+1}, μ_k)`
is convex on `U_k`, then `(λ, μ)` satisfy the global `argmin` condition `SatisfiesOCPMinCond`. -/
theorem theorem_3_2_argmin_necessary {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (hA : G.Assumption21) (P : PotentialCosts K n m s)
    {uStar : UProfile K m} {vStar : VProfile K s}
    {lam : Fin (K + 1) → StateVec n} {mu : Fin (K + 1) → ConCod r}
    (hu : ∀ k : Fin K, uStar k ∈ G.jointU k)
    (hkkt : G.SatisfiesOCPKKT P uStar vStar lam mu)
    (hconv : ∀ k : Fin K,
      ConvexOn ℝ (G.jointU k)
        (fun u ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) u
          (vStar k.castSucc) (lam k.succ) (mu k.castSucc))) :
    G.SatisfiesOCPMinCond P uStar vStar lam mu := by
  rw [NZDG.satisfiesOCPKKT_def] at hkkt; rw [NZDG.satisfiesOCPMinCond_def]
  refine ⟨fun k u hu_mem ↦ ?_, hkkt.2⟩
  have hgrad : HasGradientAt (fun w ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) w
      (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) 0 (uStar k) := by
    rw [← hkkt.1 k]; exact (differentiableAt_instLagrangian_u hA P k _ _ _ _ _).hasGradientAt
  have hle := inner_sub_le_of_convexOn_hasGradientAt (hconv k) (hu k) hu_mem hgrad
  simp only [inner_zero_left] at hle; linarith

/-- Existential version of `theorem_3_2_argmin_necessary`: combining `theorem_3_2_kkt_necessary`
with convexity of `u ↦ L_k` yields multipliers satisfying `SatisfiesOCPMinCond`. -/
theorem theorem_3_2_exists_argmin_of_convex {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (hA : G.Assumption21) (P : PotentialCosts K n m s)
    {uStar : UProfile K m} {vStar : VProfile K s}
    (hopt : G.IsOCPOptimal P uStar vStar)
    (hu_int : ∀ k : Fin K, uStar k ∈ interior (G.jointU k))
    (hmfcq : ∀ k : Fin (K + 1), G.HasStageMFCQ k (G.stateTraj uStar k) (vStar k))
    (hconv : ∀ lam mu, G.SatisfiesOCPKKT P uStar vStar lam mu → ∀ k : Fin K,
      ConvexOn ℝ (G.jointU k)
        (fun u ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) u
          (vStar k.castSucc) (lam k.succ) (mu k.castSucc))) :
    ∃ (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r),
      G.SatisfiesOCPMinCond P uStar vStar lam mu := by
  obtain ⟨lam, mu, hkkt⟩ := theorem_3_2_kkt_necessary G hA P hopt hu_int hmfcq
  have hu : ∀ k : Fin K, uStar k ∈ G.jointU k :=
    ((NZDG.isAdmissiblePair_iff G).1 ((NZDG.isOCPOptimal_iff G P).1 hopt).1).1
  exact ⟨lam, mu, theorem_3_2_argmin_necessary G hA P hu hkkt (hconv lam mu hkkt)⟩

/-! ### Theorem 3.3: Counterexample and Sharp Arrow Sufficiency -/

/-- Counterexample to the literal sufficiency claim of Theorem 3.3: there exist an `NZDG`
satisfying Assumption 2.1, potential costs `P`, and an admissible pair `(0, 0)` satisfying
`SatisfiesOCPMinCond` with multipliers `(0, 0)` such that the minimized Lagrangians `L_k^*` and
`L_K^*` exist and are convex in `x`, yet `(0, 0)` is not optimal for `OCP`. -/
theorem theorem_3_3_counterexample :
    ∃ (G : NZDG 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1))
      (P : PotentialCosts 1 1 (fun _ ↦ 1) (fun _ ↦ 1))
      (LStar : Fin 1 → StateVec 1 → ℝ) (LKStar : StateVec 1 → ℝ),
      Nonempty G.Assumption21 ∧
      G.IsAdmissiblePair 0 0 ∧
      G.SatisfiesOCPMinCond P 0 0 0 0 ∧
      (∀ k x, ∀ u ∈ G.jointU k, ∀ v, VecNonneg v →
        LStar k x ≤ G.instLagrangian P k x u v 0 0) ∧
      (∀ k x, ∃ u ∈ G.jointU k, ∃ v, VecNonneg v ∧
        LStar k x = G.instLagrangian P k x u v 0 0) ∧
      (∀ x v, VecNonneg v → LKStar x ≤ G.termLagrangian P x v 0) ∧
      (∀ x, ∃ v, VecNonneg v ∧ LKStar x = G.termLagrangian P x v 0) ∧
      (∀ k, ConvexOn ℝ Set.univ (LStar k)) ∧
      ConvexOn ℝ Set.univ LKStar ∧
      ¬ G.IsOCPOptimal P 0 0 := by
  let e1 : StateVec 1 := EuclideanSpace.single 0 1
  let G : NZDG 1 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { x0 := 0, U := fun _ _ ↦ Set.univ, f := fun _ _ _ ↦ 0
      h := fun _ _ v ↦ (2 - v ⟨0, 0⟩) • e1
      g := fun _ _ _ _ v ↦ v ⟨0, 0⟩ - 3 * (v ⟨0, 0⟩) ^ 2 + (v ⟨0, 0⟩) ^ 3, gK := fun _ _ _ ↦ 0 }
  have hcv : ContDiff ℝ 2 (fun p : (StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1)) ×
      JointVec (fun _ : Fin 1 ↦ 1) ↦ p.2 ⟨0, 0⟩) :=
    (contDiff_euclideanSpace_proj (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 1))).comp contDiff_snd
  have hcv' : ContDiff ℝ 2 (fun p : StateVec 1 × JointVec (fun _ : Fin 1 ↦ 1) ↦ p.2 ⟨0, 0⟩) :=
    (contDiff_euclideanSpace_proj (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 1))).comp contDiff_snd
  let P : PotentialCosts 1 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { P := fun _ _ _ v ↦ v ⟨0, 0⟩ - 3 * (v ⟨0, 0⟩) ^ 2 + (v ⟨0, 0⟩) ^ 3, PK := fun _ _ ↦ 0
      contDiff_P := fun _ ↦ (hcv.sub (contDiff_const.mul (hcv.pow 2))).add (hcv.pow 3)
      contDiff_PK := contDiff_const }
  let a : ℝ := Real.sqrt (2 / 3); let t0 : ℝ := 1 + a; let m0 : ℝ := t0 - 3 * t0 ^ 2 + t0 ^ 3
  have ha_sq : a ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have h2a_gt : 1 < 2 * a := by nlinarith [ha_sq, ha_pos]
  have hsub : ∀ p : JointIdx (fun _ : Fin 1 ↦ 1), p = ⟨0, 0⟩ := fun ⟨i', j'⟩ ↦ by
    rw [Subsingleton.elim i' 0, Subsingleton.elim j' 0]
  have hpoly_ge : ∀ t : ℝ, 0 ≤ t → m0 ≤ t - 3 * t ^ 2 + t ^ 3 := fun t ht ↦ by
    have hfact : t - 3 * t ^ 2 + t ^ 3 - m0 = (t - t0) ^ 2 * (t - 1 + 2 * a) := by
      dsimp only [m0, t0]; nlinarith [ha_sq]
    nlinarith [mul_nonneg (sq_nonneg (t - t0)) (show 0 ≤ t - 1 + 2 * a by linarith)]
  obtain ⟨hne, hcvx, hbdd, hsurj, hcd_h⟩ :=
    box_constraint_props (G := G) (B := 2) (by norm_num) (fun _ _ _ ↦ rfl)
  have hA : G.Assumption21 :=
    { convex_reachableStates := fun k ↦ by
        have hst : ∀ (u : UProfile 1 (fun _ ↦ 1)), G.stateTraj u k = 0 := fun u ↦
          Fin.cases (NZDG.stateTraj_zero G u) (fun j ↦ by
            obtain rfl : j = 0 := Subsingleton.elim j 0; exact NZDG.stateTraj_succ G u 0) k
        rw [show G.reachableStates k = {0} by
          ext x; rw [NZDG.mem_reachableStates_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨u, _, hx⟩ ↦ by rw [← hx, hst u],
            fun hx ↦ ⟨0, fun _ ↦ (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial, by rw [hst 0, hx]⟩⟩]
        exact convex_singleton 0
      feasibleV_nonempty := fun k i x v _ _ ↦ hne k i x v
      feasibleV_convex := fun k i x v _ ↦ hcvx k i x v
      feasibleV_bounded := fun k i x v _ ↦ hbdd k i x v
      dh_dv_surjective := hsurj, gu := fun _ _ _ _ ↦ 0
      gv := fun _ _ _ v ↦ v ⟨0, 0⟩ - 3 * (v ⟨0, 0⟩) ^ 2 + (v ⟨0, 0⟩) ^ 3
      separable := fun _ _ _ _ _ ↦ by simp [G]
      contDiff_f := fun _ ↦ contDiff_const, contDiff_h := hcd_h
      contDiff_gu := fun _ _ ↦ contDiff_const
      contDiff_gv := fun _ _ ↦ (hcv'.sub (contDiff_const.mul (hcv'.pow 2))).add (hcv'.pow 3)
      contDiff_gK := fun _ ↦ contDiff_const }
  have hadm : G.IsAdmissiblePair 0 0 :=
    (NZDG.isAdmissiblePair_iff G).2 ⟨fun _ ↦ (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial, fun k ↦
      ⟨vecNonneg_iff.2 fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1],
       vecNonneg_iff.2 fun _ ↦ by simp⟩⟩
  have hmin : G.SatisfiesOCPMinCond P 0 0 0 0 := by
    rw [NZDG.satisfiesOCPMinCond_def]
    refine ⟨fun k u _ ↦ by simp [NZDG.instLagrangian_apply, P],
      fun k ↦ by
        change 0 = gradient (fun x ↦ G.instLagrangian P k x 0 0 0 0) _
        rw [show (fun x ↦ G.instLagrangian P k x 0 0 0 0) = Function.const _ 0 from
          funext fun _ ↦ by simp [NZDG.instLagrangian_apply, P], gradient_const],
      by
        change 0 = gradient (fun x ↦ G.termLagrangian P x 0 0) _
        rw [show (fun x ↦ G.termLagrangian P x 0 0) = Function.const _ 0 from
          funext fun _ ↦ by simp [NZDG.termLagrangian_apply, P], gradient_const],
      fun k ↦ vecComp_iff.2 ⟨vecNonneg_iff.2 fun j ↦ by
          obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1],
        vecNonneg_iff.2 fun _ ↦ by simp, fun _ ↦ by simp⟩,
      fun k ↦ ?_,
      by
        change VecComp (gradient (fun v ↦ G.termLagrangian P (G.stateTraj 0 (Fin.last 1)) v 0) 0) 0
        rw [show (fun v ↦ G.termLagrangian P (G.stateTraj 0 (Fin.last 1)) v 0) = Function.const _ 0
          from funext fun _ ↦ by simp [NZDG.termLagrangian_apply, P], gradient_const]
        exact vecComp_iff.2 ⟨vecNonneg_iff.2 fun _ ↦ by simp, vecNonneg_iff.2 fun _ ↦ by simp,
          fun _ ↦ by simp⟩⟩
    let proj0 : JointVec (fun _ : Fin 1 ↦ 1) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 1))
    have hder : HasFDerivAt (fun v ↦ G.instLagrangian P k (G.stateTraj 0 k.castSucc) 0 v 0 0)
        proj0 0 := by
      rw [show (fun v ↦ G.instLagrangian P k (G.stateTraj 0 k.castSucc) 0 v 0 0) =
          fun v ↦ proj0 v - 3 * (proj0 v) ^ 2 + (proj0 v) ^ 3 from
        funext fun v ↦ by simp [NZDG.instLagrangian_apply, P, proj0]]
      have h1 := proj0.hasFDerivAt (x := (0 : JointVec (fun _ : Fin 1 ↦ 1)))
      simpa [proj0] using (h1.fun_sub ((hasFDerivAt_sq h1).const_mul (3 : ℝ))).fun_add
        (hasFDerivAt_cube h1)
    have hgrad : gradient (fun v ↦ G.instLagrangian P k (G.stateTraj 0 k.castSucc) 0 v 0 0) 0 =
        EuclideanSpace.single ⟨0, 0⟩ 1 := by
      apply (hasGradientAt_iff_hasFDerivAt.2 _).gradient; convert hder using 1
      ext w; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, proj0]
    change VecComp (gradient (fun v ↦ G.instLagrangian P k (G.stateTraj 0 k.castSucc) 0 v 0 0) 0) 0
    rw [hgrad, vecComp_iff]
    exact ⟨vecNonneg_iff.2 fun p ↦ by rw [hsub p]; simp,
      vecNonneg_iff.2 fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hnot_opt : ¬ G.IsOCPOptimal P 0 0 := by
    intro hopt; rw [NZDG.isOCPOptimal_iff] at hopt
    let v2 : VProfile 1 (fun _ ↦ 1) :=
      fun _ ↦ (2 : ℝ) • EuclideanSpace.single (⟨0, 0⟩ : JointIdx (fun _ : Fin 1 ↦ 1)) 1
    have hadm2 : G.IsAdmissiblePair 0 v2 :=
      (NZDG.isAdmissiblePair_iff G).2 ⟨fun _ ↦ (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial, fun k ↦
        ⟨vecNonneg_iff.2 fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp [G, e1, v2],
         vecNonneg_iff.2 fun p ↦ by rw [hsub p]; simp [v2]⟩⟩
    have hle := hopt.2 0 v2 hadm2
    simp only [NZDG.potentialObj_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hle
    have hv2_val : v2 0 ⟨0, 0⟩ = 2 := by simp [v2]
    change (0 : ℝ) + ((0 : ℝ) - 3 * (0 : ℝ) ^ 2 + (0 : ℝ) ^ 3) ≤
      (0 : ℝ) + (v2 0 ⟨0, 0⟩ - 3 * (v2 0 ⟨0, 0⟩) ^ 2 + (v2 0 ⟨0, 0⟩) ^ 3) at hle
    rw [hv2_val] at hle; norm_num at hle
  refine ⟨G, P, fun _ _ ↦ m0, fun _ ↦ 0, ⟨hA⟩, hadm, hmin,
    fun k x u _ v hv ↦ by
      simp only [NZDG.instLagrangian_apply, inner_zero_left, add_zero, sub_zero, P]
      exact hpoly_ge (v ⟨0, 0⟩) ((vecNonneg_iff.1 hv) ⟨0, 0⟩),
    fun k x ↦ ⟨0, (NZDG.mem_jointU_iff G).2 fun _ ↦ trivial, t0 • EuclideanSpace.single ⟨0, 0⟩ 1,
      vecNonneg_iff.2 fun p ↦ by rw [hsub p]; simpa [t0] using by linarith,
      by simp [NZDG.instLagrangian_apply, P, m0]⟩,
    fun x v _ ↦ by simp [NZDG.termLagrangian_apply, P],
    fun x ↦ ⟨0, vecNonneg_iff.2 fun _ ↦ by simp, by simp [NZDG.termLagrangian_apply, P]⟩,
    fun _ ↦ convexOn_const m0 convex_univ, convexOn_const 0 convex_univ, hnot_opt⟩

/-- Sharp Arrow-type discrete-time sufficiency theorem (Theorem 3.3): if an admissible pair
`(u*, v*)` with multipliers `(λ, μ)` satisfies the adjoint recursions, constraint
complementarity, and attains convex minimized Lagrangians `L_k^*` and `L_K^*` over
`U_k × {v ≥ 0}` and `{v ≥ 0}`, then `(u*, v*)` is optimal for `OCP`. -/
theorem theorem_3_3_arrow_sufficient {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (hA : G.Assumption21) (P : PotentialCosts K n m s)
    {uStar : UProfile K m} {vStar : VProfile K s}
    (hadm : G.IsAdmissiblePair uStar vStar)
    {lam : Fin (K + 1) → StateVec n} {mu : Fin (K + 1) → ConCod r}
    {LStar : Fin K → StateVec n → ℝ} {LKStar : StateVec n → ℝ}
    (hadj : ∀ k : Fin K,
      lam k.castSucc = gradient (fun x ↦ G.instLagrangian P k x (uStar k)
        (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (G.stateTraj uStar k.castSucc))
    (hadjK : lam (Fin.last K) = gradient (fun x ↦ G.termLagrangian P x (vStar (Fin.last K))
        (mu (Fin.last K))) (G.stateTraj uStar (Fin.last K)))
    (hcomp : ∀ k : Fin (K + 1), VecComp (G.h k (G.stateTraj uStar k) (vStar k)) (mu k))
    (hLStar_le : ∀ (k : Fin K) (x : StateVec n), ∀ u ∈ G.jointU k, ∀ v, VecNonneg v →
      LStar k x ≤ G.instLagrangian P k x u v (lam k.succ) (mu k.castSucc))
    (hLStar_eq : ∀ k : Fin K,
      LStar k (G.stateTraj uStar k.castSucc) =
        G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k) (vStar k.castSucc)
          (lam k.succ) (mu k.castSucc))
    (hLKStar_le : ∀ (x : StateVec n) (v : JointVec s), VecNonneg v →
      LKStar x ≤ G.termLagrangian P x v (mu (Fin.last K)))
    (hLKStar_eq : LKStar (G.stateTraj uStar (Fin.last K)) =
      G.termLagrangian P (G.stateTraj uStar (Fin.last K)) (vStar (Fin.last K)) (mu (Fin.last K)))
    (hconv_LStar : ∀ k : Fin K, ConvexOn ℝ Set.univ (LStar k))
    (hconv_LKStar : ConvexOn ℝ Set.univ LKStar) :
    G.IsOCPOptimal P uStar vStar := by
  rw [NZDG.isOCPOptimal_iff]; refine ⟨hadm, fun u v hadm_uv ↦ ?_⟩
  rw [NZDG.isAdmissiblePair_iff] at hadm hadm_uv
  let x := G.stateTraj u; let xStar := G.stateTraj uStar
  have hsub_k : ∀ k : Fin K, ⟪lam k.castSucc, x k.castSucc - xStar k.castSucc⟫_ℝ ≤
      LStar k (x k.castSucc) - LStar k (xStar k.castSucc) := fun k ↦
    inner_sub_le_of_convexOn_le_of_hasGradientAt (hconv_LStar k)
      (fun y ↦ hLStar_le k y (uStar k) (hadm.1 k) (vStar k.castSucc) (hadm.2 k.castSucc).2)
      (hLStar_eq k) (hadj k ▸ (differentiableAt_instLagrangian_x hA P k _ _ _ _ _).hasGradientAt) _
  have hsub_K : ⟪lam (Fin.last K), x (Fin.last K) - xStar (Fin.last K)⟫_ℝ ≤
      LKStar (x (Fin.last K)) - LKStar (xStar (Fin.last K)) :=
    inner_sub_le_of_convexOn_le_of_hasGradientAt hconv_LKStar
      (fun y ↦ hLKStar_le y (vStar (Fin.last K)) (hadm.2 (Fin.last K)).2)
      hLKStar_eq (hadjK ▸ (differentiableAt_termLagrangian_x hA P _ _ _).hasGradientAt) _
  have hmu_star : ∀ k : Fin (K + 1), ⟪mu k, G.h k (xStar k) (vStar k)⟫_ℝ = 0 := fun k ↦ by
    rw [real_inner_comm]; exact (vecComp_iff_inner_eq_zero.1 (hcomp k)).2.2
  have hmu_uv : ∀ k : Fin (K + 1), 0 ≤ ⟪mu k, G.h k (x k) (v k)⟫_ℝ := fun k ↦
    inner_nonneg_of_vecNonneg (vecComp_iff.1 (hcomp k)).2.1 (hadm_uv.2 k).1
  have hstage : ∀ k : Fin K,
      ⟪lam k.castSucc, x k.castSucc - xStar k.castSucc⟫_ℝ -
        ⟪lam k.succ, x k.succ - xStar k.succ⟫_ℝ ≤
        P.P k (x k.castSucc) (u k) (v k.castSucc) -
          P.P k (xStar k.castSucc) (uStar k) (vStar k.castSucc) := fun k ↦ by
    have h1 := hLStar_le k (x k.castSucc) (u k) (hadm_uv.1 k) (v k.castSucc)
      (hadm_uv.2 k.castSucc).2
    have h2 := hLStar_eq k
    rw [NZDG.instLagrangian_apply, ← G.stateTraj_succ u k] at h1
    rw [NZDG.instLagrangian_apply, ← G.stateTraj_succ uStar k] at h2
    linarith [hsub_k k, hmu_star k.castSucc, hmu_uv k.castSucc,
      inner_sub_right (𝕜 := ℝ) (lam k.succ) (x k.succ) (xStar k.succ)]
  have hterm : ⟪lam (Fin.last K), x (Fin.last K) - xStar (Fin.last K)⟫_ℝ ≤
      P.PK (x (Fin.last K)) (v (Fin.last K)) - P.PK (xStar (Fin.last K)) (vStar (Fin.last K)) := by
    have h1 := hLKStar_le (x (Fin.last K)) (v (Fin.last K)) (hadm_uv.2 (Fin.last K)).2
    have h2 := hLKStar_eq; rw [NZDG.termLagrangian_apply] at h1 h2
    linarith [hsub_K, hmu_star (Fin.last K), hmu_uv (Fin.last K)]
  have htele : ⟪lam (Fin.last K), x (Fin.last K) - xStar (Fin.last K)⟫_ℝ +
      ((∑ k : Fin K, ⟪lam k.castSucc, x k.castSucc - xStar k.castSucc⟫_ℝ) -
        ∑ k : Fin K, ⟪lam k.succ, x k.succ - xStar k.succ⟫_ℝ) = 0 := by
    have hsum1 := Fin.sum_univ_castSucc (f := fun k : Fin (K + 1) ↦ ⟪lam k, x k - xStar k⟫_ℝ)
    have hsum2 := Fin.sum_univ_succ (f := fun k : Fin (K + 1) ↦ ⟪lam k, x k - xStar k⟫_ℝ)
    rw [show x 0 - xStar 0 = 0 by simp [x, xStar], inner_zero_right, zero_add] at hsum2; linarith
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstage k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_le
  rw [NZDG.potentialObj_apply, NZDG.potentialObj_apply]; change _ ≤ _; linarith

/-- Corollary of Theorem 3.3: if `(u*, v*)` and `(λ, μ)` satisfy `SatisfiesOCPMinCond`, `P_k` is
separable in `(u, v)` at `x_k^*`, `L_k` and `L_K` are convex in `v` on `{v ≥ 0}`, and `L_k^*, L_K^*`
are convex minimized Lagrangians attained on `U_k × {v ≥ 0}` and `{v ≥ 0}`, then `(u*, v*)` is
optimal for `OCP`. -/
theorem theorem_3_3_arrow_sufficient_of_convex_v {N K n r : ℕ} {m s : Fin N → ℕ}
    (G : NZDG N K n r m s) (hA : G.Assumption21) (P : PotentialCosts K n m s)
    {uStar : UProfile K m} {vStar : VProfile K s}
    (hadm : G.IsAdmissiblePair uStar vStar)
    {lam : Fin (K + 1) → StateVec n} {mu : Fin (K + 1) → ConCod r}
    (hmin : G.SatisfiesOCPMinCond P uStar vStar lam mu)
    {LStar : Fin K → StateVec n → ℝ} {LKStar : StateVec n → ℝ}
    (hLStar_le : ∀ (k : Fin K) (x : StateVec n), ∀ u ∈ G.jointU k, ∀ v, VecNonneg v →
      LStar k x ≤ G.instLagrangian P k x u v (lam k.succ) (mu k.castSucc))
    (hLStar_att : ∀ k : Fin K, ∃ u ∈ G.jointU k, ∃ v, VecNonneg v ∧
      LStar k (G.stateTraj uStar k.castSucc) =
        G.instLagrangian P k (G.stateTraj uStar k.castSucc) u v (lam k.succ) (mu k.castSucc))
    (hLKStar_le : ∀ (x : StateVec n) (v : JointVec s), VecNonneg v →
      LKStar x ≤ G.termLagrangian P x v (mu (Fin.last K)))
    (hLKStar_att : ∃ v, VecNonneg v ∧
      LKStar (G.stateTraj uStar (Fin.last K)) =
        G.termLagrangian P (G.stateTraj uStar (Fin.last K)) v (mu (Fin.last K)))
    (hconv_LStar : ∀ k : Fin K, ConvexOn ℝ Set.univ (LStar k))
    (hconv_LKStar : ConvexOn ℝ Set.univ LKStar)
    (hsep : ∀ k : Fin K, ∀ u ∈ G.jointU k, ∀ v, VecNonneg v →
      P.P k (G.stateTraj uStar k.castSucc) u v -
        P.P k (G.stateTraj uStar k.castSucc) (uStar k) v =
      P.P k (G.stateTraj uStar k.castSucc) u (vStar k.castSucc) -
        P.P k (G.stateTraj uStar k.castSucc) (uStar k) (vStar k.castSucc))
    (hconv_v : ∀ k : Fin K, ConvexOn ℝ {v | VecNonneg v}
      (fun v ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k) v
        (lam k.succ) (mu k.castSucc)))
    (hconv_vK : ConvexOn ℝ {v | VecNonneg v}
      (fun v ↦ G.termLagrangian P (G.stateTraj uStar (Fin.last K)) v (mu (Fin.last K)))) :
    G.IsOCPOptimal P uStar vStar := by
  have hadm' := (NZDG.isAdmissiblePair_iff G).1 hadm; rw [NZDG.satisfiesOCPMinCond_def] at hmin
  refine theorem_3_3_arrow_sufficient G hA P hadm hmin.2.1 hmin.2.2.1 hmin.2.2.2.1 hLStar_le
    (fun k ↦ le_antisymm
      (hLStar_le k _ (uStar k) (hadm'.1 k) (vStar k.castSucc) (hadm'.2 k.castSucc).2) ?_)
    hLKStar_le (le_antisymm (hLKStar_le _ (vStar (Fin.last K)) (hadm'.2 (Fin.last K)).2) ?_)
    hconv_LStar hconv_LKStar
  · obtain ⟨u, hu, v, hv, heq⟩ := hLStar_att k; rw [heq]
    have hv_tan := inner_sub_le_of_convexOn_hasGradientAt (hconv_v k) (hadm'.2 k.castSucc).2 hv
      (differentiableAt_instLagrangian_v hA P k _ _ _ _ _).hasGradientAt
    have hcomp_v := vecComp_iff_inner_eq_zero.1 (hmin.2.2.2.2.1 k)
    rw [inner_sub_right, hcomp_v.2.2, sub_zero] at hv_tan
    have hv_ge : G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k) (vStar k.castSucc)
        (lam k.succ) (mu k.castSucc) ≤ G.instLagrangian P k (G.stateTraj uStar k.castSucc)
        (uStar k) v (lam k.succ) (mu k.castSucc) := by
      linarith [inner_nonneg_of_vecNonneg hcomp_v.1 hv]
    have hu_ge := hmin.1 k u hu; have hsep_k := hsep k u hu v hv
    simp only [NZDG.instLagrangian_apply] at hu_ge hv_ge ⊢; linarith
  · obtain ⟨v, hv, heq⟩ := hLKStar_att; rw [heq]
    have hv_tan := inner_sub_le_of_convexOn_hasGradientAt hconv_vK (hadm'.2 (Fin.last K)).2 hv
      (differentiableAt_termLagrangian_v hA P _ _ _).hasGradientAt
    have hcomp_v := vecComp_iff_inner_eq_zero.1 hmin.2.2.2.2.2
    rw [inner_sub_right, hcomp_v.2.2, sub_zero] at hv_tan
    linarith [inner_nonneg_of_vecNonneg hcomp_v.1 hv]

end Papers.arxiv_2011_01674
