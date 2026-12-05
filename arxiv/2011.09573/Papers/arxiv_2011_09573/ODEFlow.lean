module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hanson, Maxim Raginsky, Eduardo
   Sontag, "Learning Recurrent Neural Net Models of Nonlinear Systems", arXiv:2011.09573 (v4),
   https://arxiv.org/abs/2011.09573. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09573.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Global ODE Flows, Lemma 4.3, RNN Input/Output Maps, and Jet Maps

Global existence, uniqueness, and semigroup property for ODE flows of globally Lipschitz vector
fields; Lemma 4.3 (`lm:Hmap`) sup-norm, modulus of continuity, and Lipschitz bounds; continuous-time
RNN vector field, `rnnIOMap`, and bounds; global RNN solution on $[-1, 1]$ and $k$-jet map
$Y_{k,\Sigma,\xi}$ from Hanson, Raginsky, and Sontag (`arXiv:2011.09573v4`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2011_09573

open MeasureTheory Filter Topology Set
open scoped NNReal

/-! ### Global Picard–Lindelöf Existence on a Compact Interval -/

/-- Global Picard–Lindelöf existence on a compact interval $[t_{\min}, t_{\max}]$. -/
theorem exists_global_ode_sol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E → E} {tmin tmax t₀ : ℝ} (ht₀ : t₀ ∈ Icc tmin tmax) (x₀ : E) {K : ℝ≥0}
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc tmin tmax ×ˢ univ))
    (hg_lip : ∀ t ∈ Icc tmin tmax, LipschitzWith K (g t)) :
    ∃ x : ℝ → E, ContinuousOn x (Icc tmin tmax) ∧ x t₀ = x₀ ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt x (g t (x t)) (Icc tmin tmax) t := by
  have hab : tmin ≤ tmax := ht₀.1.trans ht₀.2
  let ext : C(Icc tmin tmax, E) → ℝ → E := fun α τ ↦ α (projIcc tmin tmax hab τ)
  have hext : ∀ α, Continuous (ext α) := fun α ↦ α.continuous.comp continuous_projIcc
  have hcomp : ∀ α, ContinuousOn (fun τ ↦ g τ (ext α τ)) (Icc tmin tmax) := fun α ↦
    ODE.continuousOn_comp hg_cont (hext α).continuousOn fun _ _ ↦ trivial
  have hint : ∀ (α : C(Icc tmin tmax, E)) (t : Icc tmin tmax),
      IntervalIntegrable (fun τ ↦ g τ (ext α τ)) volume t₀ t.1 := fun α t ↦
    ((hcomp α).mono (uIcc_subset_Icc ht₀ t.2)).intervalIntegrable
  let P : C(Icc tmin tmax, E) → C(Icc tmin tmax, E) := fun α ↦
    ⟨fun t ↦ x₀ + ∫ τ in t₀..t.1, g τ (ext α τ), by
      have hprim : ContinuousOn (fun t ↦ ∫ τ in t₀..t, g τ (ext α τ)) (Icc tmin tmax) :=
        fun t ht ↦ (ODE.hasDerivWithinAt_picard_Icc ht₀ hg_cont (hext α).continuousOn
          (fun _ _ ↦ trivial) 0 ht |>.continuousWithinAt).congr
          (fun _ _ ↦ by simp [ODE.picard_apply]) (by simp [ODE.picard_apply])
      exact continuous_const.add (hprim.comp_continuous continuous_subtype_val fun t ↦ t.2)⟩
  have hiter : ∀ (m : ℕ) (α β : C(Icc tmin tmax, E)) (t : Icc tmin tmax),
      dist ((P^[m] α) t) ((P^[m] β) t) ≤
        ((K : ℝ) * |t.1 - t₀|) ^ m / (m.factorial : ℝ) * dist α β := by
    intro m; induction m with
    | zero => intro α β t; simpa using ContinuousMap.dist_apply_le_dist (f := α) (g := β) t
    | succ m hm =>
      intro α β t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dist_eq_norm]
      change ‖(x₀ + ∫ τ in t₀..t.1, g τ (ext (P^[m] α) τ)) -
        (x₀ + ∫ τ in t₀..t.1, g τ (ext (P^[m] β) τ))‖ ≤ _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint _ t) (hint _ t)]
      calc
        ‖∫ τ in t₀..t.1, (g τ (ext (P^[m] α) τ) - g τ (ext (P^[m] β) τ))‖
          ≤ ∫ τ in uIoc t₀ t.1,
              (K : ℝ) ^ (m + 1) * |τ - t₀| ^ m / (m.factorial : ℝ) * dist α β := by
            rw [intervalIntegral.norm_intervalIntegral_eq]
            apply MeasureTheory.norm_integral_le_of_norm_le
              (Continuous.integrableOn_uIoc (by fun_prop))
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            have hτ' : τ ∈ Icc tmin tmax :=
              subset_trans uIoc_subset_uIcc (uIcc_subset_Icc ht₀ t.2) hτ
            rw [← dist_eq_norm]; simp only [ext, projIcc_of_mem hab hτ']
            calc
              dist (g τ ((P^[m] α) ⟨τ, hτ'⟩)) (g τ ((P^[m] β) ⟨τ, hτ'⟩))
                ≤ (K : ℝ) * dist ((P^[m] α) ⟨τ, hτ'⟩) ((P^[m] β) ⟨τ, hτ'⟩) :=
                  (hg_lip τ hτ').dist_le_mul _ _
              _ ≤ (K : ℝ) * (((K : ℝ) * |τ - t₀|) ^ m / (m.factorial : ℝ) * dist α β) := by
                  gcongr; exact hm α β ⟨τ, hτ'⟩
              _ = (K : ℝ) ^ (m + 1) * |τ - t₀| ^ m / (m.factorial : ℝ) * dist α β := by
                  rw [mul_pow, pow_succ']; ring
        _ ≤ ((K : ℝ) * |t.1 - t₀|) ^ (m + 1) / ((m + 1).factorial : ℝ) * dist α β := by
            apply le_of_abs_le
            rw [← intervalIntegral.abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
              intervalIntegral.integral_div, intervalIntegral.integral_const_mul, abs_mul, abs_div,
              abs_mul, intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc,
              abs_div, abs_pow, abs_pow, abs_dist, NNReal.abs_eq, abs_abs, mul_div, div_div,
              ← abs_mul, ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast,
              ← mul_pow]
  have hmax : 0 ≤ max (tmax - t₀) (t₀ - tmin) := le_max_of_le_left (sub_nonneg.mpr ht₀.2)
  obtain ⟨m, hm⟩ := (Real.summable_pow_div_factorial
      ((K : ℝ) * max (tmax - t₀) (t₀ - tmin))).tendsto_atTop_zero
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  let C : ℝ≥0 := Real.toNNReal (((K : ℝ) * max (tmax - t₀) (t₀ - tmin)) ^ m / (m.factorial : ℝ))
  have hC : (C : ℝ) = ((K : ℝ) * max (tmax - t₀) (t₀ - tmin)) ^ m / (m.factorial : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hcontr : ContractingWith C (P^[m]) :=
    ⟨by rw [← NNReal.coe_lt_coe, hC]; exact hm,
      LipschitzWith.of_dist_le_mul fun α β ↦ (ContinuousMap.dist_le (by positivity)).mpr fun t ↦
        (hiter m α β t).trans (by rw [hC]; gcongr; exact abs_sub_le_max_sub t.2.1 t.2.2 _)⟩
  let α : C(Icc tmin tmax, E) := hcontr.fixedPoint _
  have hα : ∀ t : Icc tmin tmax, α t = x₀ + ∫ τ in t₀..t.1, g τ (ext α τ) := fun t ↦
    (DFunLike.congr_fun hcontr.isFixedPt_fixedPoint_iterate t).symm
  refine ⟨ext α, (hext α).continuousOn,
    by simpa [ext, projIcc_of_mem hab ht₀] using hα ⟨t₀, ht₀⟩, fun t ht ↦ ?_⟩
  have hpic := ODE.hasDerivWithinAt_picard_Icc ht₀ hg_cont (hext α).continuousOn
    (fun _ _ ↦ trivial) x₀ ht
  have hcongr : EqOn (ext α) (ODE.picard g t₀ x₀ (ext α)) (Icc tmin tmax) := fun τ hτ ↦ by
    simpa [ext, projIcc_of_mem hab hτ, ODE.picard_apply] using hα ⟨τ, hτ⟩
  exact hpic.congr hcongr (hcongr ht)

/-- Joint continuity on $S \times E$ for $(t, x) \mapsto f(x, u(t))$ when $f$ is globally
Lipschitz and $u$ is continuous on $S$. -/
theorem continuousOn_uncurry_of_lipschitz
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {L_X L_U : ℝ} (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    {u : ℝ → ℝ} {S : Set ℝ} (hu : ContinuousOn u S) :
    ContinuousOn (Function.uncurry fun t x ↦ f x (u t)) (S ×ˢ univ) := by
  have hf_lip : LipschitzWith (Real.toNNReal (L_X + L_U)) (Function.uncurry f) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have h1 : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm]; exact le_max_left _ _
      have h2 : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact le_max_right _ _
      calc ‖f p.1 p.2 - f q.1 q.2‖
          ≤ L_X * ‖p.1 - q.1‖ + L_U * |p.2 - q.2| := hf p.1 q.1 p.2 q.2
        _ ≤ L_X * dist p q + L_U * dist p q := by gcongr
        _ = (L_X + L_U) * dist p q := by ring
  have hfst : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1) (S ×ˢ univ) :=
    hu.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  exact hf_lip.continuous.comp_continuousOn (continuous_snd.continuousOn.prodMk hfst)

/-! ### Section 1: Global ODE Existence, Uniqueness, Flow, and Semigroup Property -/

section ODEFlow

variable {n : ℕ} {T L_X L_U F_max : ℝ}

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^n$ solves $\dot{x}(t) = f(x(t), u(t))$ with
$x(s) = \xi$ on $[s, T]$. -/
def IsODESolOn (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Icc s T) ∧ x s = ξ ∧
    ∀ t ∈ Icc s T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt x (f (x t) (u ⟨t, ht⟩)) (Icc s T) t

lemma isODESolOn_def (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsODESolOn f u s ξ x =
      (ContinuousOn x (Icc s T) ∧ x s = ξ ∧
        ∀ t ∈ Icc s T, ∀ ht : t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt x (f (x t) (u ⟨t, ht⟩)) (Icc s T) t) := by rfl

/-- The flow $\varphi^u_{s,t}(\xi)$ of $\dot{x}(t) = f(x(t), u(t))$, $x(s) = \xi$. -/
noncomputable def odeFlow (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  have := Classical.propDecidable (∃ x, IsODESolOn f u s ξ x)
  if h : ∃ x, IsODESolOn f u s ξ x then Classical.choose h t else ξ

/-- At the initial time $t = s$, $\varphi^u_{s,s}(\xi) = \xi$. -/
@[simp] theorem odeFlow_self (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    odeFlow f u s ξ s = ξ := by
  unfold odeFlow; split_ifs with h <;> [exact (Classical.choose_spec h).2.1; rfl]

/-- The flow is continuous on $[s, T]$. -/
theorem odeFlow_continuousOn (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : C(Icc (0 : ℝ) T, ℝ)) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (odeFlow f u s ξ) (Icc s T) := by
  unfold odeFlow; split_ifs with h <;> [exact (Classical.choose_spec h).1; exact continuousOn_const]

/-- The i/o map $(\mathsf{G} u)(t) := \langle h, \varphi^u_{0,t}(\xi)\rangle$ (`eq:diffsys`). -/
noncomputable def odeIOMap (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (h ξ : EuclideanSpace ℝ (Fin n)) (u : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ inner ℝ h (odeFlow f u 0 ξ t.1),
    continuous_const.inner ((odeFlow_continuousOn f u 0 ξ).comp_continuous
      continuous_subtype_val fun t ↦ t.2)⟩

@[simp] theorem odeIOMap_apply (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (h ξ : EuclideanSpace ℝ (Fin n)) (u : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    odeIOMap f h ξ u t = inner ℝ h (odeFlow f u 0 ξ t.1) := by rfl

section ODEFlowTheorems

variable {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}

/-- Global existence of a solution to $\dot{x}(t) = f(x(t), u(t))$, $x(s) = \xi$ on $[s, T]$. -/
theorem exists_isODESolOn (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (u : C(Icc (0 : ℝ) T, ℝ)) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (ξ : EuclideanSpace ℝ (Fin n)) : ∃ x, IsODESolOn f u s ξ x := by
  have hT0 : 0 ≤ T := hs.trans hsT
  let g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun τ x ↦ f x (u (projIcc 0 T hT0 τ))
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc s T ×ˢ univ) :=
    continuousOn_uncurry_of_lipschitz hLX hLU hf (u.continuous.comp continuous_projIcc).continuousOn
  have hg_lip : ∀ τ ∈ Icc s T, LipschitzWith (Real.toNNReal L_X) (g τ) := fun τ _ ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLX]
      simpa [g] using hf x₁ x₂ (u (projIcc 0 T hT0 τ)) (u (projIcc 0 T hT0 τ))
  obtain ⟨x, hxC, hx0, hxd⟩ := exists_global_ode_sol (tmin := s) (tmax := T) (t₀ := s)
    ⟨le_rfl, hsT⟩ ξ hg_cont hg_lip
  exact ⟨x, hxC, hx0, fun t ht ht0 ↦ by simpa [g, projIcc_of_mem hT0 ht0] using hxd t ht⟩

/-- Uniqueness of solutions on $[s, T]$ via Grönwall's inequality. -/
theorem odeFlow_unique
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    {u : C(Icc (0 : ℝ) T, ℝ)} {s : ℝ} (hs : 0 ≤ s) {ξ : EuclideanSpace ℝ (Fin n)}
    {x y : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsODESolOn f u s ξ x) (hy : IsODESolOn f u s ξ y) :
    ∀ t ∈ Icc s T, x t = y t := by
  classical
  have hdiff := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t ↦ x t - y t)
    (f' := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T
      then f (x t) (u ⟨t, ht⟩) - f (y t) (u ⟨t, ht⟩) else 0)
    (K := L_X) (hx.1.fun_sub hy.1)
    (fun t ht ↦ by
      have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hs.trans ht.1, ht.2.le⟩
      have hnhds : Icc s T ∈ 𝓝[Ici t] t :=
        mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
      simpa [ht0] using ((hx.2.2 t ⟨ht.1, ht.2.le⟩ ht0).fun_sub
        (hy.2.2 t ⟨ht.1, ht.2.le⟩ ht0)).mono_of_mem_nhdsWithin hnhds)
    (by simp [hx.2.1, hy.2.1])
    (fun t ht ↦ by
      have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hs.trans ht.1, ht.2.le⟩
      simp only [ht0, ↓reduceDIte]
      simpa using hf (x t) (y t) (u ⟨t, ht0⟩) (u ⟨t, ht0⟩))
  exact fun t ht ↦ sub_eq_zero.mp (hdiff t ht)

/-- For globally Lipschitz $f$ and $0 \le s \le T$, `odeFlow f u s ξ` satisfies `IsODESolOn`. -/
theorem odeFlow_isODESolOn (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (u : C(Icc (0 : ℝ) T, ℝ)) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (ξ : EuclideanSpace ℝ (Fin n)) : IsODESolOn f u s ξ (odeFlow f u s ξ) := by
  have hex := exists_isODESolOn hLX hLU hf u hs hsT ξ
  have heq : odeFlow f u s ξ = Classical.choose hex := by ext t; simp [odeFlow, hex]
  rw [heq]; exact Classical.choose_spec hex

/-- Derivative of the flow $\varphi^u_{s,t}(\xi)$ with respect to $t \in [s, T]$. -/
theorem odeFlow_hasDerivWithinAt (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (u : C(Icc (0 : ℝ) T, ℝ)) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (ξ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc s T) (ht0 : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (odeFlow f u s ξ) (f (odeFlow f u s ξ t) (u ⟨t, ht0⟩)) (Icc s T) t :=
  (odeFlow_isODESolOn hLX hLU hf u hs hsT ξ).2.2 t ht ht0

/-- Any solution of `IsODESolOn f u s ξ` agrees with `odeFlow f u s ξ` on $[s, T]$. -/
theorem eq_odeFlow_of_isODESolOn (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    {u : C(Icc (0 : ℝ) T, ℝ)} {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    {ξ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsODESolOn f u s ξ x) : ∀ t ∈ Icc s T, x t = odeFlow f u s ξ t :=
  odeFlow_unique hf hs hx (odeFlow_isODESolOn hLX hLU hf u hs hsT ξ)

/-- Integral representation of the flow on $[s, T]$. -/
theorem odeFlow_integral_eq (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (u : C(Icc (0 : ℝ) T, ℝ)) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (ξ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc s T) :
    odeFlow f u s ξ t =
      ξ + ∫ τ in s..t, f (odeFlow f u s ξ τ) (u (projIcc 0 T (hs.trans hsT) τ)) := by
  have hT0 : 0 ≤ T := hs.trans hsT
  have hsol := odeFlow_isODESolOn hLX hLU hf u hs hsT ξ
  have hg_cont : ContinuousOn
      (Function.uncurry fun τ x ↦ f x (u (projIcc 0 T hT0 τ))) (uIcc s t ×ˢ univ) :=
    continuousOn_uncurry_of_lipschitz hLX hLU hf (u.continuous.comp continuous_projIcc).continuousOn
  have hsub : uIcc s t ⊆ Icc s T := uIcc_subset_Icc ⟨le_rfl, hsT⟩ ht
  have hpic := ODE.picard_eq_of_hasDerivAt hg_cont
    (fun τ hτ ↦ by
      have hτ0 : τ ∈ Icc (0 : ℝ) T := ⟨hs.trans (hsub hτ).1, (hsub hτ).2⟩
      simpa [projIcc_of_mem hT0 hτ0] using (hsol.2.2 τ (hsub hτ) hτ0).mono hsub)
    (fun _ _ ↦ trivial)
  rw [ODE.picard_apply, odeFlow_self] at hpic; exact hpic.symm

/-- Semigroup property (`eq:semiflow`):
$\varphi^u_{s,t}(\xi) = \varphi^u_{r,t}(\varphi^u_{s,r}(\xi))$ for $0 \le s \le r \le t \le T$. -/
theorem odeFlow_semigroup (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (u : C(Icc (0 : ℝ) T, ℝ)) {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htT : t ≤ T)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    odeFlow f u s ξ t = odeFlow f u r (odeFlow f u s ξ r) t := by
  have hsol_s := odeFlow_isODESolOn hLX hLU hf u hs (hsr.trans (hrt.trans htT)) ξ
  have hsol_r : IsODESolOn f u r (odeFlow f u s ξ r) (odeFlow f u s ξ) :=
    ⟨hsol_s.1.mono (Icc_subset_Icc_left hsr), rfl, fun τ hτ hτ0 ↦
      (hsol_s.2.2 τ ⟨hsr.trans hτ.1, hτ.2⟩ hτ0).mono (Icc_subset_Icc_left hsr)⟩
  exact eq_odeFlow_of_isODESolOn hLX hLU hf (hs.trans hsr) (hrt.trans htT) hsol_r t ⟨hrt, htT⟩

/-! ### Section 2: Lemma 4.3 (`lm:Hmap`) — Sup-Norm, Modulus, and Lipschitz Bounds -/

/-- Lemma 4.3 (`eq:ysup`): sup-norm bound on $y = \mathsf{G} u$. -/
theorem lemma_Hmap_sup (hT : 0 < T) (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U) (hFmax : 0 ≤ F_max)
    (hf_bdd : ∀ x u, ‖f x u‖ ≤ F_max)
    (hf_lip : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (h ξ : EuclideanSpace ℝ (Fin n)) (u : C(Icc (0 : ℝ) T, ℝ)) :
    ‖odeIOMap f h ξ u‖ ≤ ‖h‖ * (‖ξ‖ + T * F_max) := by
  rw [ContinuousMap.norm_le _ (by positivity)]; intro t; rw [odeIOMap_apply]
  have hnorm_flow : ‖odeFlow f u 0 ξ t.1‖ ≤ ‖ξ‖ + T * F_max := by
    rw [odeFlow_integral_eq hLX hLU hf_lip u le_rfl hT.le ξ t.2]
    calc ‖ξ + ∫ τ in (0 : ℝ)..t.1, f (odeFlow f u 0 ξ τ) (u (projIcc 0 T hT.le τ))‖
        ≤ ‖ξ‖ + ‖∫ τ in (0 : ℝ)..t.1, f (odeFlow f u 0 ξ τ) (u (projIcc 0 T hT.le τ))‖ :=
          norm_add_le _ _
      _ ≤ ‖ξ‖ + F_max * |t.1 - 0| := by
          gcongr; exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hf_bdd _ _
      _ ≤ ‖ξ‖ + T * F_max := by rw [sub_zero, abs_of_nonneg t.2.1]; nlinarith [t.2.2]
  exact (norm_inner_le_norm _ _).trans (by gcongr)

/-- Linear modulus of continuity bound for $y = \mathsf{G} u$, valid for all $L_X \ge 0$. -/
theorem lemma_Hmap_modulus_le_linear (hT : 0 < T) (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hFmax : 0 ≤ F_max) (hf_bdd : ∀ x u, ‖f x u‖ ≤ F_max)
    (hf_lip : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (h ξ : EuclideanSpace ℝ (Fin n)) (u : C(Icc (0 : ℝ) T, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity (odeIOMap f h ξ u) δ ≤ ‖h‖ * F_max * δ := by
  have hbdd : Bornology.IsBounded ((odeIOMap f h ξ u) '' univ) := by
    rw [image_univ]; exact (isCompact_range (odeIOMap f h ξ u).continuous).isBounded
  rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuityOn_le_iff hbdd (by positivity)]
  intro t₁ _ t₂ _ hdist; rw [max_eq_right hδ] at hdist
  have hc : ContinuousOn (fun τ ↦ f (odeFlow f u 0 ξ τ) (u (projIcc 0 T hT.le τ))) (Icc 0 T) :=
    (continuousOn_uncurry_of_lipschitz hLX hLU hf_lip
      (u.continuous.comp continuous_projIcc).continuousOn).comp
      (continuousOn_id.prodMk (odeFlow_continuousOn f u 0 ξ)) (fun _ hτ ↦ ⟨hτ, trivial⟩)
  have hsub : odeFlow f u 0 ξ t₁.1 - odeFlow f u 0 ξ t₂.1 =
      ∫ τ in t₂.1..t₁.1, f (odeFlow f u 0 ξ τ) (u (projIcc 0 T hT.le τ)) := by
    have hi2 := (hc.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t₂.2)).intervalIntegrable (μ := volume)
    have hi21 := (hc.mono (uIcc_subset_Icc t₂.2 t₁.2)).intervalIntegrable (μ := volume)
    rw [odeFlow_integral_eq hLX hLU hf_lip u le_rfl hT.le ξ t₁.2,
      odeFlow_integral_eq hLX hLU hf_lip u le_rfl hT.le ξ t₂.2,
      ← intervalIntegral.integral_add_adjacent_intervals hi2 hi21]; abel
  have hflow : ‖odeFlow f u 0 ξ t₁.1 - odeFlow f u 0 ξ t₂.1‖ ≤ F_max * δ := by
    rw [hsub]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hf_bdd _ _).trans ?_
    gcongr; simpa [Subtype.dist_eq, Real.dist_eq] using hdist
  rw [odeIOMap_apply, odeIOMap_apply, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (by rw [mul_assoc]; gcongr)

/-- Lemma 4.3 (`eq:ymod`): exponential modulus of continuity bound when $L_X > 0$. -/
theorem lemma_Hmap_modulus (hT : 0 < T) (hLX : 0 < L_X) (hLU : 0 ≤ L_U) (hFmax : 0 ≤ F_max)
    (hf_bdd : ∀ x u, ‖f x u‖ ≤ F_max)
    (hf_lip : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (h ξ : EuclideanSpace ℝ (Fin n)) (u : C(Icc (0 : ℝ) T, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity (odeIOMap f h ξ u) δ ≤
      (‖h‖ / L_X) * F_max * (Real.exp (L_X * δ) - 1) := by
  have hlin := lemma_Hmap_modulus_le_linear hT hLX.le hLU hFmax hf_bdd hf_lip h ξ u hδ
  have hexp : L_X * δ ≤ Real.exp (L_X * δ) - 1 := by linarith [Real.add_one_le_exp (L_X * δ)]
  calc Metric.modulusOfContinuity (odeIOMap f h ξ u) δ ≤ ‖h‖ * F_max * δ := hlin
    _ = (‖h‖ / L_X) * F_max * (L_X * δ) := by field_simp [hLX.ne']
    _ ≤ (‖h‖ / L_X) * F_max * (Real.exp (L_X * δ) - 1) := by gcongr

private theorem odeFlow_diff_le_gronwallBound (hT : 0 < T) (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf_lip : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (ξ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : C(Icc (0 : ℝ) T, ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖odeFlow f u₁ 0 ξ t - odeFlow f u₂ 0 ξ t‖ ≤ gronwallBound 0 L_X (L_U * ‖u₁ - u₂‖) t := by
  classical
  have hsol1 := odeFlow_isODESolOn hLX hLU hf_lip u₁ le_rfl hT.le ξ
  have hsol2 := odeFlow_isODESolOn hLX hLU hf_lip u₂ le_rfl hT.le ξ
  simpa using norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun τ ↦ odeFlow f u₁ 0 ξ τ - odeFlow f u₂ 0 ξ τ)
    (f' := fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) T
      then f (odeFlow f u₁ 0 ξ τ) (u₁ ⟨τ, hτ⟩) - f (odeFlow f u₂ 0 ξ τ) (u₂ ⟨τ, hτ⟩) else 0)
    (δ := 0) (K := L_X) (ε := L_U * ‖u₁ - u₂‖) (a := 0) (b := T) (hsol1.1.fun_sub hsol2.1)
    (fun τ hτ ↦ by
      have hτIcc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.le⟩
      have hnhds : Icc (0 : ℝ) T ∈ 𝓝[Ici τ] τ :=
        mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1)
      simpa [hτIcc] using ((hsol1.2.2 τ hτIcc hτIcc).fun_sub
        (hsol2.2.2 τ hτIcc hτIcc)).mono_of_mem_nhdsWithin hnhds)
    (by simp)
    (fun τ hτ ↦ by
      have hτIcc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.le⟩
      simp only [hτIcc, ↓reduceDIte]
      refine (hf_lip _ _ _ _).trans ?_
      gcongr; simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (u₁ - u₂) ⟨τ, hτIcc⟩)
    t ht

/-- Lemma 4.3 Lipschitz bound when $L_X = 0$. -/
theorem lemma_Hmap_lip_zero (hT : 0 < T) (hLU : 0 ≤ L_U)
    (hf_lip : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ 0 * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (h ξ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : C(Icc (0 : ℝ) T, ℝ)) :
    ‖odeIOMap f h ξ u₁ - odeIOMap f h ξ u₂‖ ≤ ‖h‖ * L_U * T * ‖u₁ - u₂‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]; intro t
  have hflow := odeFlow_diff_le_gronwallBound hT le_rfl hLU hf_lip ξ u₁ u₂ t.2
  simp only [gronwallBound_K0, zero_add] at hflow
  change ‖inner ℝ h (odeFlow f u₁ 0 ξ t.1) - inner ℝ h (odeFlow f u₂ 0 ξ t.1)‖ ≤ _
  rw [← inner_sub_right]
  calc ‖inner ℝ h (odeFlow f u₁ 0 ξ t.1 - odeFlow f u₂ 0 ξ t.1)‖
      ≤ ‖h‖ * (L_U * ‖u₁ - u₂‖ * T) :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact hflow.trans (by gcongr; exact t.2.2))
    _ = ‖h‖ * L_U * T * ‖u₁ - u₂‖ := by ring

/-- Lemma 4.3 (`eq:HLip`): Lipschitz continuity of $\mathsf{G}$ when $L_X > 0$. -/
theorem lemma_Hmap_lip (hT : 0 < T) (hLX : 0 < L_X) (hLU : 0 ≤ L_U)
    (hf_lip : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (h ξ : EuclideanSpace ℝ (Fin n)) :
    IsLipschitzIO (odeIOMap (T := T) f h ξ) ∧
      lipNorm (odeIOMap (T := T) f h ξ) ≤ (‖h‖ * L_U / L_X) * (Real.exp (L_X * T) - 1) := by
  have hexp : 0 ≤ Real.exp (L_X * T) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ L_X * T by positivity)]
  refine isLipschitzIO_of_bound (by positivity) fun u₁ u₂ ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hflow := odeFlow_diff_le_gronwallBound hT hLX.le hLU hf_lip ξ u₁ u₂ t.2
  simp only [gronwallBound_of_K_ne_0 hLX.ne', zero_mul, zero_add] at hflow
  change ‖inner ℝ h (odeFlow f u₁ 0 ξ t.1) - inner ℝ h (odeFlow f u₂ 0 ξ t.1)‖ ≤ _
  rw [← inner_sub_right]
  calc ‖inner ℝ h (odeFlow f u₁ 0 ξ t.1 - odeFlow f u₂ 0 ξ t.1)‖
      ≤ ‖h‖ * (L_U * ‖u₁ - u₂‖ / L_X * (Real.exp (L_X * T) - 1)) :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact hflow.trans (by gcongr; exact t.2.2))
    _ = (‖h‖ * L_U / L_X) * (Real.exp (L_X * T) - 1) * ‖u₁ - u₂‖ := by ring

/-- Unified exponential Lipschitz bound for $\mathsf{G}$, valid for all $L_X \ge 0$. -/
theorem lemma_Hmap_lip_exp (hT : 0 < T) (hLX : 0 ≤ L_X) (hLU : 0 ≤ L_U)
    (hf_lip : ∀ x₁ x₂ u₁ u₂, ‖f x₁ u₁ - f x₂ u₂‖ ≤ L_X * ‖x₁ - x₂‖ + L_U * |u₁ - u₂|)
    (h ξ : EuclideanSpace ℝ (Fin n)) :
    IsLipschitzIO (odeIOMap (T := T) f h ξ) ∧
      lipNorm (odeIOMap (T := T) f h ξ) ≤ ‖h‖ * L_U * T * Real.exp (L_X * T) := by
  rcases hLX.eq_or_lt with rfl | hpos
  · simpa using isLipschitzIO_of_bound (by positivity) (lemma_Hmap_lip_zero hT hLU hf_lip h ξ)
  · obtain ⟨hlip, hbound⟩ := lemma_Hmap_lip hT hpos hLU hf_lip h ξ
    refine ⟨hlip, hbound.trans ?_⟩
    have hexp_sub : Real.exp (L_X * T) - 1 ≤ L_X * T * Real.exp (L_X * T) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L_X * T)))
        (Real.exp_pos (L_X * T)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
    calc (‖h‖ * L_U / L_X) * (Real.exp (L_X * T) - 1)
        ≤ (‖h‖ * L_U / L_X) * (L_X * T * Real.exp (L_X * T)) := by gcongr
      _ = ‖h‖ * L_U * T * Real.exp (L_X * T) := by field_simp [hpos.ne']

end ODEFlowTheorems
end ODEFlow

/-! ### Section 3: RNN Vector Field, `rnnIOMap`, and RNN Bounds -/

private theorem abs_tanh_le_one (a : ℝ) : |Real.tanh a| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [Real.one_sub_tanh_sq a, show 0 ≤ 1 / Real.cosh a ^ 2 by positivity]

private theorem abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hnorm : ∀ x ∈ (univ : Set ℝ), ‖1 / Real.cosh x ^ 2‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh x]) (by positivity)
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_tanh x).hasDerivWithinAt) hnorm (mem_univ b) (mem_univ a)

/-- Norm bound for componentwise hyperbolic tangent: $\|\sigma^{(n)}(x)\| \le \sqrt{n}$. -/
theorem tanhVec_norm_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖tanhVec x‖ ≤ Real.sqrt n := by
  apply Real.le_sqrt_of_sq_le; rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin n, ‖tanhVec x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [tanhVec_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_one (x i)) 2
    _ = (n : ℝ) := by simp

/-- Componentwise hyperbolic tangent is $1$-Lipschitz in Euclidean norm. -/
theorem tanhVec_lipschitz {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖tanhVec x - tanhVec y‖ ≤ ‖x - y‖ := by
  have hsq : ‖tanhVec x - tanhVec y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖tanhVec x i - tanhVec y i‖ ^ 2 ≤ ‖x i - y i‖ ^ 2
    simp only [tanhVec_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_sub_le (x i) (y i)) 2
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

private theorem continuous_tanhVec {n : ℕ} : Continuous (tanhVec (n := n)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [dist_eq_norm] using tanhVec_lipschitz x y).continuous

/-- The vector field $f_{\Sigma}(x, u) := \sigma^{(n)}(A x + u b)$ of a continuous-time RNN. -/
noncomputable def rnnField {n : ℕ} (p : RNNParams n) (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  tanhVec (Matrix.toEuclideanCLM (𝕜 := ℝ) p.A x + u • p.b)

@[simp] theorem rnnField_apply {n : ℕ} (p : RNNParams n) (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    rnnField p x u = tanhVec (Matrix.toEuclideanCLM (𝕜 := ℝ) p.A x + u • p.b) := by rfl

/-- The RNN vector field is uniformly bounded by $\sqrt{n}$. -/
theorem rnnField_norm_le {n : ℕ} (p : RNNParams n) (x : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    ‖rnnField p x u‖ ≤ Real.sqrt n := tanhVec_norm_le _

/-- The RNN vector field is globally Lipschitz with $L_X = \|A\|$ and $L_U = \|b\|$. -/
theorem rnnField_lipschitz {n : ℕ} (p : RNNParams n)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : ℝ) :
    ‖rnnField p x₁ u₁ - rnnField p x₂ u₂‖ ≤ spectralNorm p.A * ‖x₁ - x₂‖ + ‖p.b‖ * |u₁ - u₂| := by
  rw [rnnField_apply, rnnField_apply]
  refine (tanhVec_lipschitz _ _).trans ?_
  rw [show (Matrix.toEuclideanCLM (𝕜 := ℝ) p.A x₁ + u₁ • p.b) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) p.A x₂ + u₂ • p.b) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) p.A (x₁ - x₂) + (u₁ - u₂) • p.b by
    rw [map_sub, sub_smul]; abel_nf]
  refine (norm_add_le _ _).trans ?_
  rw [spectralNorm_def, norm_smul, Real.norm_eq_abs, mul_comm |u₁ - u₂| ‖p.b‖]
  gcongr; exact ContinuousLinearMap.le_opNorm _ _

/-- The input/output map $\mathsf{F}_{\Sigma,\xi} : C([0, T]) \to C([0, T])$ of an RNN. -/
noncomputable def rnnIOMap {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n)
    (u : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ inner ℝ p.c (odeFlow (rnnField p) u 0 p.ξ t.1),
    continuous_const.inner ((odeFlow_isODESolOn (spectralNorm_nonneg p.A) (norm_nonneg p.b)
      (rnnField_lipschitz p) u le_rfl hT.le p.ξ).1.comp_continuous
      continuous_subtype_val fun t ↦ t.2)⟩

theorem rnnIOMap_eq_odeIOMap {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n)
    (u : C(Icc (0 : ℝ) T, ℝ)) : rnnIOMap hT p u = odeIOMap (rnnField p) p.c p.ξ u := by ext t; rfl

@[simp] theorem rnnIOMap_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n)
    (u : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    rnnIOMap hT p u t = inner ℝ p.c (odeFlow (rnnField p) u 0 p.ξ t.1) := by rfl

/-- Sup-norm bound for the RNN input/output map. -/
theorem rnnIOMap_sup {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n) (u : C(Icc (0 : ℝ) T, ℝ)) :
    ‖rnnIOMap hT p u‖ ≤ ‖p.c‖ * (‖p.ξ‖ + T * Real.sqrt n) :=
  (rnnIOMap_eq_odeIOMap hT p u) ▸ lemma_Hmap_sup hT (spectralNorm_nonneg p.A) (norm_nonneg p.b)
    (Real.sqrt_nonneg n) (rnnField_norm_le p) (rnnField_lipschitz p) p.c p.ξ u

/-- Modulus of continuity bound for the RNN input/output map. -/
theorem rnnIOMap_modulus {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n)
    (u : C(Icc (0 : ℝ) T, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuity (rnnIOMap hT p u) δ ≤ ‖p.c‖ * Real.sqrt n * δ :=
  (rnnIOMap_eq_odeIOMap hT p u) ▸ lemma_Hmap_modulus_le_linear hT (spectralNorm_nonneg p.A)
    (norm_nonneg p.b) (Real.sqrt_nonneg n) (rnnField_norm_le p) (rnnField_lipschitz p) p.c p.ξ u hδ

/-- Exponential Lipschitz bound for the RNN input/output map. -/
theorem rnnIOMap_lip_exp {n : ℕ} {T : ℝ} (hT : 0 < T) (p : RNNParams n) :
    IsLipschitzIO (rnnIOMap hT p) ∧
      lipNorm (rnnIOMap hT p) ≤ ‖p.c‖ * ‖p.b‖ * T * Real.exp (spectralNorm p.A * T) := by
  rw [show rnnIOMap hT p = odeIOMap (rnnField p) p.c p.ξ from funext (rnnIOMap_eq_odeIOMap hT p)]
  exact lemma_Hmap_lip_exp hT (spectralNorm_nonneg p.A) (norm_nonneg p.b)
    (rnnField_lipschitz p) p.c p.ξ

private theorem inner_integral_tanhVec {n : ℕ} (c b : EuclideanSpace ℝ (Fin n))
    {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ) :
    inner ℝ c (∫ τ in (0 : ℝ)..t, tanhVec (u τ • b)) =
      ∫ τ in (0 : ℝ)..t, inner ℝ c (tanhVec (u τ • b)) := by
  have hcont : Continuous (fun τ ↦ tanhVec (u τ • b)) :=
    continuous_tanhVec.comp (hu.smul continuous_const)
  simpa using ((innerSL ℝ c).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)).symm

/-- Explicit integral formula for `rnnIOMap` when $A = 0$. -/
theorem rnnIOMap_apply_of_A_zero {n : ℕ} {T : ℝ} (hT : 0 < T) {p : RNNParams n}
    (hA : p.A = 0) (u : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    rnnIOMap hT p u t =
      inner ℝ p.c p.ξ +
        ∫ τ in (0 : ℝ)..t.1, inner ℝ p.c (tanhVec (u (projIcc 0 T hT.le τ) • p.b)) := by
  rw [rnnIOMap_apply]
  have hint := odeFlow_integral_eq (spectralNorm_nonneg p.A) (norm_nonneg p.b)
    (rnnField_lipschitz p) u le_rfl hT.le p.ξ t.2
  have hfield : ∀ x v, rnnField p x v = tanhVec (v • p.b) := fun _ _ ↦ by simp [rnnField_apply, hA]
  simp_rw [hfield] at hint; rw [hint, inner_add_right]
  exact congrArg (inner ℝ p.c p.ξ + ·)
    (inner_integral_tanhVec p.c p.b (u.continuous.comp continuous_projIcc) t.1)

/-! ### Section 4: Global RNN Solution on $[-1, 1]$ and the Jet Map $Y_{k,\Sigma,\xi}$ -/

/-- $x$ solves the RNN ODE on $[-1, 1]$ with $x(0) = \xi$ and input $u$. -/
def IsRNNFullSol {n : ℕ} (p : RNNParams n) (u : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Icc (-1 : ℝ) 1) ∧ x 0 = p.ξ ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt x (rnnField p (x t) (u t)) (Icc (-1 : ℝ) 1) t

lemma isRNNFullSol_def {n : ℕ} (p : RNNParams n) (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsRNNFullSol p u x =
      (ContinuousOn x (Icc (-1 : ℝ) 1) ∧ x 0 = p.ξ ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt x (rnnField p (x t) (u t)) (Icc (-1 : ℝ) 1) t) := by
  rfl

/-- Existence of a solution to the RNN ODE on $[-1, 1]$ for any continuous input $u$. -/
theorem exists_isRNNFullSol {n : ℕ} (p : RNNParams n) {u : ℝ → ℝ} (hu : Continuous u) :
    ∃ x, IsRNNFullSol p u x := by
  have hg_cont : ContinuousOn (Function.uncurry fun τ x ↦ rnnField p x (u τ))
      (Icc (-1 : ℝ) 1 ×ˢ univ) :=
    continuousOn_uncurry_of_lipschitz (spectralNorm_nonneg p.A) (norm_nonneg p.b)
      (rnnField_lipschitz p) hu.continuousOn
  have hg_lip : ∀ τ ∈ Icc (-1 : ℝ) 1,
      LipschitzWith (Real.toNNReal (spectralNorm p.A)) (fun x ↦ rnnField p x (u τ)) := fun τ _ ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (spectralNorm_nonneg p.A)]
      simpa using rnnField_lipschitz p x₁ x₂ (u τ) (u τ)
  exact exists_global_ode_sol (tmin := -1) (tmax := 1) (t₀ := 0) ⟨by norm_num, by norm_num⟩
    p.ξ hg_cont hg_lip

/-- The unique RNN trajectory on $[-1, 1]$ starting at $x(0) = \xi$ under input $u$. -/
noncomputable def rnnFullSol {n : ℕ} (p : RNNParams n) (u : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  have := Classical.propDecidable (∃ x, IsRNNFullSol p u x)
  if h : ∃ x, IsRNNFullSol p u x then Classical.choose h t else p.ξ

@[simp] theorem rnnFullSol_zero {n : ℕ} (p : RNNParams n) (u : ℝ → ℝ) :
    rnnFullSol p u 0 = p.ξ := by
  unfold rnnFullSol; split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · rfl

/-- For any continuous input $u$, `rnnFullSol p u` satisfies `IsRNNFullSol p u`. -/
theorem rnnFullSol_isRNNFullSol {n : ℕ} (p : RNNParams n) {u : ℝ → ℝ} (hu : Continuous u) :
    IsRNNFullSol p u (rnnFullSol p u) := by
  have hex := exists_isRNNFullSol p hu
  have heq : rnnFullSol p u = Classical.choose hex := by ext t; simp [rnnFullSol, hex]
  rw [heq]; exact Classical.choose_spec hex

/-- Uniqueness of solutions to the RNN ODE on $[-1, 1]$ in both forward and backward time. -/
theorem isRNNFullSol_unique {n : ℕ} (p : RNNParams n) {u : ℝ → ℝ}
    {x y : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsRNNFullSol p u x) (hy : IsRNNFullSol p u y) :
    ∀ t ∈ Icc (-1 : ℝ) 1, x t = y t := by
  have hfwd : ∀ t ∈ Icc (0 : ℝ) 1, x t - y t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun t ↦ x t - y t)
      (f' := fun t ↦ rnnField p (x t) (u t) - rnnField p (y t) (u t))
      (K := spectralNorm p.A)
      ((hx.1.fun_sub hy.1).mono (Icc_subset_Icc_left (by norm_num)))
      (fun t ht ↦ by
        have ht_mem : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
        have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝[Ici t] t :=
          mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left (by linarith [ht.1]))
        exact ((hx.2.2 t ht_mem).fun_sub (hy.2.2 t ht_mem)).mono_of_mem_nhdsWithin hnhds)
      (by simp [hx.2.1, hy.2.1])
      (fun t _ ↦ by simpa using rnnField_lipschitz p (x t) (y t) (u t) (u t))
  have hbwd : ∀ s ∈ Icc (0 : ℝ) 1, x (-s) - y (-s) = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun s ↦ x (-s) - y (-s))
      (f' := fun s ↦ -(rnnField p (x (-s)) (u (-s)) - rnnField p (y (-s)) (u (-s))))
      (K := spectralNorm p.A)
      ((hx.1.fun_sub hy.1).comp continuousOn_neg
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (fun s hs ↦ by
        have hs_mem : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hmaps : MapsTo Neg.neg (Icc s 1) (Icc (-1 : ℝ) 1) := fun τ hτ ↦
          ⟨by linarith [hτ.2], by linarith [hs.1, hτ.1]⟩
        have hd : HasDerivWithinAt ((fun τ ↦ x τ - y τ) ∘ Neg.neg)
            ((-1 : ℝ) • (rnnField p (x (-s)) (u (-s)) - rnnField p (y (-s)) (u (-s))))
            (Icc s 1) s :=
          ((hx.2.2 (-s) hs_mem).fun_sub (hy.2.2 (-s) hs_mem)).scomp s
            (hasDerivAt_neg s).hasDerivWithinAt hmaps
        rw [neg_one_smul] at hd
        exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2))
      (by simp [hx.2.1, hy.2.1])
      (fun s _ ↦ by
        rw [norm_neg]
        simpa using rnnField_lipschitz p (x (-s)) (y (-s)) (u (-s)) (u (-s)))
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · exact sub_eq_zero.mp (hfwd t ⟨ht0, ht.2⟩)
  · have hneg := hbwd (-t) ⟨neg_nonneg.mpr ht0, by linarith [ht.1]⟩
    simpa [sub_eq_zero] using hneg

/-- Any solution of `IsRNNFullSol p u` agrees with `rnnFullSol p u` on $[-1, 1]$. -/
theorem eq_rnnFullSol_of_isRNNFullSol {n : ℕ} (p : RNNParams n) {u : ℝ → ℝ} (hu : Continuous u)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsRNNFullSol p u x) :
    ∀ t ∈ Icc (-1 : ℝ) 1, x t = rnnFullSol p u t :=
  isRNNFullSol_unique p hx (rnnFullSol_isRNNFullSol p hu)

/-- Derivative of `rnnFullSol p u` at every interior point $t \in (-1, 1)$. -/
theorem rnnFullSol_hasDerivAt {n : ℕ} (p : RNNParams n) {u : ℝ → ℝ} (hu : Continuous u)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (rnnFullSol p u) (rnnField p (rnnFullSol p u t) (u t)) t :=
  ((rnnFullSol_isRNNFullSol p hu).2.2 t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Integral representation of `rnnFullSol p u` on $[-1, 1]$. -/
theorem rnnFullSol_integral_eq {n : ℕ} (p : RNNParams n) {u : ℝ → ℝ} (hu : Continuous u)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    rnnFullSol p u t = p.ξ + ∫ τ in (0 : ℝ)..t, rnnField p (rnnFullSol p u τ) (u τ) := by
  have hsol := rnnFullSol_isRNNFullSol p hu
  have hg_cont : ContinuousOn (Function.uncurry fun τ x ↦ rnnField p x (u τ)) (uIcc 0 t ×ˢ univ) :=
    continuousOn_uncurry_of_lipschitz (spectralNorm_nonneg p.A) (norm_nonneg p.b)
      (rnnField_lipschitz p) hu.continuousOn
  have hsub : uIcc 0 t ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
  have hpic := ODE.picard_eq_of_hasDerivAt hg_cont
    (fun τ hτ ↦ (hsol.2.2 τ (hsub hτ)).mono hsub) (fun _ _ ↦ trivial)
  rw [ODE.picard_apply, rnnFullSol_zero] at hpic; exact hpic.symm

/-- The $k$-jet map $Y_{k,\Sigma,\xi} : \mathbb{R}^k \to \mathbb{R}^{k+1}$ (Section 3). -/
noncomputable def jetMap {n : ℕ} (k : ℕ) (p : RNNParams n) (v : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  fun ℓ ↦ iteratedDeriv (ℓ : ℕ) (fun t ↦ inner ℝ p.c (rnnFullSol p (SStarPolyFun k v) t)) 0

@[simp] theorem jetMap_apply {n : ℕ} (k : ℕ) (p : RNNParams n) (v : Fin k → ℝ) (ℓ : Fin (k + 1)) :
    jetMap k p v ℓ =
      iteratedDeriv (ℓ : ℕ) (fun t ↦ inner ℝ p.c (rnnFullSol p (SStarPolyFun k v) t)) 0 := by
  rfl

private theorem continuous_SStarPolyFun (k : ℕ) (v : Fin k → ℝ) :
    Continuous (SStarPolyFun k v) := by
  rw [show SStarPolyFun k v = fun t ↦ ∑ ℓ : Fin k, v ℓ * t ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℝ) from
    funext fun t ↦ SStarPolyFun_def k v t]
  fun_prop

/-- Integral formula on $(-1, 1)$ for the RNN output under $\mathsf{S}^*_k v$ when $A = 0$. -/
theorem jetMap_A_zero_apply {n : ℕ} (k : ℕ) {p : RNNParams n} (hA : p.A = 0)
    (v : Fin k → ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    inner ℝ p.c (rnnFullSol p (SStarPolyFun k v) t) =
      inner ℝ p.c p.ξ +
        ∫ τ in (0 : ℝ)..t, inner ℝ p.c (tanhVec (SStarPolyFun k v τ • p.b)) := by
  have hint := rnnFullSol_integral_eq p (continuous_SStarPolyFun k v) ⟨ht.1.le, ht.2.le⟩
  have hfield : ∀ x w, rnnField p x w = tanhVec (w • p.b) := fun _ _ ↦ by simp [rnnField_apply, hA]
  simp_rw [hfield] at hint
  rw [hint, inner_add_right, inner_integral_tanhVec p.c p.b (continuous_SStarPolyFun k v)]

/-- When $A = 0$ and $\xi = 0$, the jet map sends $0$ to $0$. -/
theorem jetMap_zero_of_A_zero_xi_zero {n : ℕ} (k : ℕ) {p : RNNParams n}
    (hA : p.A = 0) (hξ : p.ξ = 0) : jetMap k p 0 = 0 := by
  ext ℓ; rw [jetMap_apply, Pi.zero_apply]
  have hev : (fun t ↦ inner ℝ p.c (rnnFullSol p (SStarPolyFun k 0) t)) =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with t ht
    rw [jetMap_A_zero_apply k hA 0 ht, hξ, inner_zero_right, zero_add]
    have hS0 : ∀ τ, SStarPolyFun k 0 τ = 0 := fun τ ↦ by simp [SStarPolyFun_def]
    have htanh0 : tanhVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp [tanhVec_apply]
    simp [hS0, htanh0]
  rw [hev.iteratedDeriv_eq (ℓ : ℕ)]; exact iteratedDeriv_const_zero

/-- Explicit $2$-jet for a $1$-neuron RNN with $A = 0$, $\xi = 0$, and input $(0, \alpha)$. -/
theorem jetMap_n1_A_zero_linear {p : RNNParams 1} (hA : p.A = 0) (hξ : p.ξ = 0)
    (b₀ c₀ α : ℝ) (hb : p.b = WithLp.toLp 2 (fun _ ↦ b₀)) (hc : p.c = WithLp.toLp 2 (fun _ ↦ c₀)) :
    jetMap 2 p ![0, α] 0 = 0 ∧ jetMap 2 p ![0, α] 1 = 0 ∧ jetMap 2 p ![0, α] 2 = c₀ * b₀ * α := by
  let g : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, c₀ * Real.tanh (b₀ * α * τ)
  have hS : ∀ τ, SStarPolyFun 2 ![0, α] τ = α * τ := fun τ ↦ by
    rw [SStarPolyFun_def, Fin.sum_univ_two]; simp [Nat.factorial]
  have hinner : ∀ τ, inner ℝ p.c (tanhVec (SStarPolyFun 2 ![0, α] τ • p.b)) =
      c₀ * Real.tanh (b₀ * α * τ) := fun τ ↦ by
    rw [hS τ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [star_trivial, hc, hb, tanhVec_apply, PiLp.smul_apply, smul_eq_mul]; ring_nf
  have hev : (fun t ↦ inner ℝ p.c (rnnFullSol p (SStarPolyFun 2 ![0, α]) t)) =ᶠ[𝓝 0] g := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with t ht
    rw [jetMap_A_zero_apply 2 hA ![0, α] ht, hξ, inner_zero_right, zero_add]; simp_rw [hinner]; rfl
  have hdg : deriv g = fun t ↦ c₀ * Real.tanh (b₀ * α * t) := funext fun t ↦ by
    have hcont : Continuous (fun τ ↦ c₀ * Real.tanh (b₀ * α * τ)) :=
      continuous_const.mul (Real.continuous_tanh.comp (continuous_const.mul continuous_id))
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).deriv
  have hddg : HasDerivAt (fun t ↦ c₀ * Real.tanh (b₀ * α * t)) (c₀ * b₀ * α) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ b₀ * α * t) (b₀ * α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (b₀ * α)
    simpa [mul_assoc] using ((Real.hasDerivAt_tanh (b₀ * α * 0)).comp 0 hlin).const_mul c₀
  refine ⟨?_, ?_, ?_⟩
  · simp only [jetMap_apply, Fin.val_zero]; rw [hev.iteratedDeriv_eq 0]; simp [g]
  · simp only [jetMap_apply, Fin.val_one]; rw [hev.iteratedDeriv_eq 1, iteratedDeriv_one, hdg]; simp
  · simp only [jetMap_apply, Fin.val_two]
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, hdg]; exact hddg.deriv

end Papers.arxiv_2011_09573

end
