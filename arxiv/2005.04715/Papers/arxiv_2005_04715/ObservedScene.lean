module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioele Zardini, David I. Spivak, Andrea
   Censi, Emilio Frazzoli, "A Compositional Sheaf-Theoretic Framework for Event-Based Systems
   (Extended Version)", arXiv:2005.04715 (v1), https://arxiv.org/abs/2005.04715v1, DOI:
   https://doi.org/10.4204/EPTCS.333.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2005_04715.ContinuousDynamics
public import Papers.arxiv_2005_04715.PositiveLipschitz
public import Papers.arxiv_2005_04715.Samplers

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Circle.Metric

/-!
# Body Dynamics and Observed Scene Machines (`def:body`, `def:scenepixel`, `def:scenecamera`)

Formalizes Sections 4.2.3–4.2.4 of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A
Compositional Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)*
(`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.measurableReconstructor`,
  `Papers.arxiv_2005_04715.bodyDynamics`,
  `Papers.arxiv_2005_04715.bodyDynamics_satisfies_ode`: measurable-stream upgrade of the ZOH
  reconstructor and its series composition with `satBodyMachine b hb`, producing $b$-Lipschitz
  pose trajectories satisfying $\theta(t) = \theta_0 + \int_0^t \mathsf{sat}_b(u(\tau))\,
  \mathrm{d}\tau$ and $\dot{\theta}(t_0) = \mathsf{sat}_b(u(t_0))$ away from event timestamps.
* `Papers.arxiv_2005_04715.Circle.lipschitzWith_mul_right`,
  `Papers.arxiv_2005_04715.isLipschitzFun_circle_comp`,
  `Papers.arxiv_2005_04715.scenePixel_non_lipschitz_continuous_witness`,
  `Papers.arxiv_2005_04715.scenePixelPosMap`,
  `Papers.arxiv_2005_04715.scenePixelMachine`,
  `Papers.arxiv_2005_04715.scenePixelNNRealMap`,
  `Papers.arxiv_2005_04715.scenePixelNNRealMachine`,
  `Papers.arxiv_2005_04715.scenePixelNNRealMap_eq_pos_comp`,
  `Papers.arxiv_2005_04715.scenePixelNNRealMachine_vanishing_example`: light-intensity pixel
  observation $t \mapsto m(e^{i\theta_t} \cdot d_0)$ on the canonical unit circle `Circle` (both
  directly for nonnegative Lipschitz $m : \mathbb{S}^1 \to \mathbb{R}_{\ge 0}$ and for strictly
  positive $m$ feeding `posLipschitzLog`), together with a strictly positive continuous
  non-Lipschitz witness showing Lipschitz regularity of $m$ is essential.
* `Papers.arxiv_2005_04715.observedScenePi`,
  `Papers.arxiv_2005_04715.poseBroadcastMachine`,
  `Papers.arxiv_2005_04715.observedScene`,
  `Papers.arxiv_2005_04715.observedSceneDirect`,
  `Papers.arxiv_2005_04715.observedSceneIsoDirect`: the indexed product pixel machine,
  shared-pose diagonal fan-out, composite observed-scene machine, and span isomorphism to the
  1-stage span.

## Source correspondence

* Section 4.2.3, Definition  (`chapters/40_examples.tex` lines 149–173):
  `measurableReconstructor`, `bodyDynamics`, `bodyDynamics_isInputTotal`,
  `bodyDynamics_isInputDeterministic`, `bodyDynamics_fout_lipschitzWith`,
  `bodyDynamics_satisfies_ode`.
* Section 4.2.4, Definitions  and
  (`chapters/40_examples.tex` lines 175–201): `Circle.lipschitzWith_mul_right`,
  `isLipschitzFun_circle_comp`, `scenePixel_non_lipschitz_continuous_witness`, `scenePixelPosMap`,
  `scenePixelMachine`, `scenePixelNNRealMap`, `scenePixelNNRealMachine`,
  `scenePixelNNRealMap_eq_pos_comp`, `scenePixelNNRealMachine_vanishing_example`,
  `observedScenePi`, `poseBroadcastMachine`, `observedScene`, `observedSceneDirect`,
  `observedSceneIsoDirect`.

## Formalization Notes

*  (`chapters/40_examples.tex` lines 166–169): The ZOH reconstructor outputs
  piecewise constant measurable streams (`reconstructor_not_continuous_real`), and
  $\mathsf{sat}_b$ is Lipschitz rather than $C^1$ (`sat_not_differentiableAt`), so `bodyDynamics`
  composes `measurableReconstructor : Machine (eventSheaf ℝ) (measurableStreamSheaf ℝ)` with
  `satBodyMachine b hb : Machine (measurableStreamSheaf ℝ) (lipschitzSheaf ℝ)`.
*  (`chapters/40_examples.tex` lines 178–195): Light intensities require
  Lipschitz continuity of $m$ (`scenePixel_non_lipschitz_continuous_witness` witnesses a strictly
  positive continuous $m(z) = 1 + \sqrt{\mathrm{dist}(z, 1)}$ failing Lipschitz output on
  $\theta(t) = t$). Directly matching , `scenePixelNNRealMachine` accepts
  any nonnegative Lipschitz $m : \mathbb{S}^1 \to \mathbb{R}_{\ge 0}$ (including vanishing
  reflectances), while `scenePixelMachine` and `observedScene` impose strict positivity
  $0 < m(z)$ to match the downstream logarithm `posLipschitzLog`. The additive notation
  $\theta + \mathrm{dir}(s)$ is formalized by the canonical circle rotation action
  `Circle.exp (θ t) * d₀`.
-/

public section

noncomputable section

open scoped NNReal Topology

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits Opposite intervalIntegral

/-! ### 1. Body Dynamics (`measurableReconstructor`, `bodyDynamics`) -/

section BodyDynamics

/-- Away from event timestamps, `zohFun a₀ e` is locally constant on a neighborhood of `t₀`. -/
lemma zohFun_eventuallyEq_const {A : Type*} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    {t₀ : IntervalSubtype ℓ} (ht₀ : t₀.1 ∉ e.timestamps) :
    zohFun a₀ e =ᶠ[𝓝 t₀] fun _ ↦ zohFun a₀ e t₀ := by
  have hmem : ∀ s ∈ e.timestamps, ∀ᶠ t : IntervalSubtype ℓ in 𝓝 t₀,
      (s ≤ t.1 ↔ s ≤ t₀.1) := by
    intro s hs
    have hne : s ≠ t₀.1 := fun h ↦ ht₀ (h ▸ hs)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hop : IsOpen {t : IntervalSubtype ℓ | s < t.1} :=
        isOpen_lt continuous_const continuous_subtype_val
      filter_upwards [hop.mem_nhds hlt] with t ht
      exact ⟨fun _ ↦ hlt.le, fun _ ↦ ht.le⟩
    · have hop : IsOpen {t : IntervalSubtype ℓ | t.1 < s} :=
        isOpen_lt continuous_subtype_val continuous_const
      filter_upwards [hop.mem_nhds hgt] with t ht
      exact ⟨fun h ↦ False.elim (not_lt_of_ge h ht), fun h ↦ False.elim (not_lt_of_ge h hgt)⟩
  filter_upwards [(Filter.eventually_all_finset e.timestamps).mpr hmem] with t ht
  have hfilt : e.timestamps.filter (· ≤ t.1) = e.timestamps.filter (· ≤ t₀.1) := by
    ext s
    simp only [Finset.mem_filter]
    exact and_congr_right fun hs ↦ ht s hs
  rw [zohFun_def, zohFun_def]
  dsimp only
  simp_rw [hfilt]

/-- At any non-timestamp point `t₀ ∉ e.timestamps`, `zohFun a₀ e` is continuous at `t₀`. -/
lemma zohFun_continuousAt_of_notMem {A : Type*} [TopologicalSpace A] {ℓ : ℝ≥0} (a₀ : A)
    (e : EventStream A ℓ) {t₀ : IntervalSubtype ℓ} (ht₀ : t₀.1 ∉ e.timestamps) :
    ContinuousAt (zohFun a₀ e) t₀ :=
  continuousAt_const.congr (zohFun_eventuallyEq_const a₀ e ht₀).symm

/-- Measurable-stream upgrade of `reconstructor ℝ`, landing in `measurableStreamSheaf ℝ`. -/
@[expose] def measurableReconstructor :
    Machine (eventSheaf ℝ) (measurableStreamSheaf ℝ) where
  apex := zohSheaf ℝ
  fin := (reconstructor ℝ).fin
  fout := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (zohSheaf ℝ).obj.obj x)
        (Y := (measurableStreamSheaf ℝ).obj.obj x)
        fun (s : ZohSection ℝ x.unop.length) ↦
          ⟨zohFun s.init s.input, zohFun_measurable s.init s.input⟩
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro (s : ZohSection ℝ _)
        apply MeasurableStream.ext; intro t'
        change zohFun (zohRestrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop) s).init
            (zohRestrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop) s).input t' =
          zohFun s.init s.input
            (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t')
        rw [zohRestrict_init, zohRestrict_input]
        exact zohFun_restrict s.init s.input (IntervalHom.phase f.unop)
          (IntervalHom.le f.unop) t' }

lemma measurableReconstructor_def :
    measurableReconstructor =
      ⟨zohSheaf ℝ, (reconstructor ℝ).fin, measurableReconstructor.fout⟩ := by
  rfl

@[simp] lemma measurableReconstructor_apex :
    measurableReconstructor.apex = zohSheaf ℝ := by
  rfl

lemma measurableReconstructor_fin :
    measurableReconstructor.fin = (reconstructor ℝ).fin := by
  rfl

@[simp] lemma measurableReconstructor_fin_app (x : IntervalCatᵒᵖ)
    (s : ZohSection ℝ x.unop.length) :
    measurableReconstructor.fin.hom.app x s = s.input := by
  rfl

@[simp] lemma measurableReconstructor_fout_app_apply (x : IntervalCatᵒᵖ)
    (s : ZohSection ℝ x.unop.length) (t : IntervalSubtype x.unop.length) :
    (measurableReconstructor.fout.hom.app x s).1 t = zohFun s.init s.input t := by
  rfl

/-- Composing `measurableReconstructor.fout` with `measurableToRaw ℝ` recovers
`(reconstructor ℝ).fout`. -/
theorem measurableReconstructor_fout_comp_measurableToRaw :
    measurableReconstructor.fout ≫ measurableToRaw ℝ = (reconstructor ℝ).fout := by
  apply IntSheaf.hom_ext; intro ℓ
  apply ConcreteCategory.hom_ext; intro s
  let s' : ZohSection ℝ ℓ := s
  funext t
  exact (measurableToRaw_app_apply ℝ (op (IntervalCat.mk ℓ))
    (measurableReconstructor.fout.hom.app (op (IntervalCat.mk ℓ)) s') t).trans
    ((measurableReconstructor_fout_app_apply (op (IntervalCat.mk ℓ)) s' t).trans
      (congrFun (reconstructor_fout_app ℝ (op (IntervalCat.mk ℓ)) s').symm t))

/-- `measurableReconstructor` is input-total. -/
theorem measurableReconstructor_isInputTotal : measurableReconstructor.IsInputTotal := by
  rw [Machine.isInputTotal_iff]
  exact (Machine.isInputTotal_iff (reconstructor ℝ)).mp (reconstructor_isInputTotal ℝ)

/-- `measurableReconstructor` is input-deterministic. -/
theorem measurableReconstructor_isInputDeterministic :
    measurableReconstructor.IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff]
  exact (Machine.isInputDeterministic_iff (reconstructor ℝ)).mp
    (reconstructor_isInputDeterministic ℝ)

/-- Body dynamics machine: series composition of `measurableReconstructor`
and `satBodyMachine b hb` mapping event-stream controls to `b`-Lipschitz poses. -/
@[expose] def bodyDynamics (b : ℝ) (hb : 0 ≤ b) :
    Machine (eventSheaf ℝ) (lipschitzSheaf ℝ) :=
  measurableReconstructor.comp (satBodyMachine b hb)

lemma bodyDynamics_def (b : ℝ) (hb : 0 ≤ b) :
    bodyDynamics b hb = measurableReconstructor.comp (satBodyMachine b hb) := by
  rfl

@[simp] lemma bodyDynamics_fin_app (b : ℝ) (hb : 0 ≤ b) (x : IntervalCatᵒᵖ)
    (d : (bodyDynamics b hb).apex.obj.obj x) :
    (bodyDynamics b hb).fin.hom.app x d = d.1.1.input := by
  rfl

@[simp] lemma bodyDynamics_fout_apply (b : ℝ) (hb : 0 ≤ b) (x : IntervalCatᵒᵖ)
    (d : (bodyDynamics b hb).apex.obj.obj x) (t : IntervalSubtype x.unop.length) :
    ((bodyDynamics b hb).fout.hom.app x d).1 t = d.1.2.traj b t := by
  rfl

/-- `bodyDynamics b hb` is input-total. -/
theorem bodyDynamics_isInputTotal (b : ℝ) (hb : 0 ≤ b) :
    (bodyDynamics b hb).IsInputTotal :=
  measurableReconstructor_isInputTotal.comp (satBodyMachine_isInputTotal b hb)

/-- `bodyDynamics b hb` is input-deterministic. -/
theorem bodyDynamics_isInputDeterministic (b : ℝ) (hb : 0 ≤ b) :
    (bodyDynamics b hb).IsInputDeterministic :=
  measurableReconstructor_isInputDeterministic.comp (satBodyMachine_isInputDeterministic b hb)

/-- Every output pose trajectory of `bodyDynamics b hb` is `b`-Lipschitz. -/
theorem bodyDynamics_fout_lipschitzWith (b : ℝ) (hb : 0 ≤ b) (x : IntervalCatᵒᵖ)
    (d : (bodyDynamics b hb).apex.obj.obj x) :
    LipschitzWith ⟨b, hb⟩ ((bodyDynamics b hb).fout.hom.app x d).1 :=
  satBodyMachine_fout_lipschitzWith b hb x d.1.2

/-- Every section `d` of `bodyDynamics b hb` has ZOH measurable control `u`, satisfies the
integral law `θ(t) = θ₀ + ∫₀ᵗ sat_b(u(τ)) dτ`, and at every interior non-timestamp point
`t₀ ∈ (0, ℓ) \ e.timestamps` satisfies `HasDerivAt` with derivative `sat b (u(t₀))`. -/
theorem bodyDynamics_satisfies_ode (b : ℝ) (hb : 0 ≤ b) {ℓ : ℝ≥0}
    (d : (bodyDynamics b hb).apex.obj.obj (op (IntervalCat.mk ℓ))) :
    let e : EventStream ℝ ℓ := (bodyDynamics b hb).fin.hom.app (op (IntervalCat.mk ℓ)) d
    let u : MeasurableStream ℝ ℓ := d.1.2.input
    let θ : LipschitzStream ℝ ℓ := (bodyDynamics b hb).fout.hom.app (op (IntervalCat.mk ℓ)) d
    (∀ t : IntervalSubtype ℓ, u.1 t = zohFun d.1.1.init e t) ∧
      θ.1 (intervalZero ℓ) = d.1.2.init ∧
      (∀ t : IntervalSubtype ℓ,
        θ.1 t = d.1.2.init + ∫ τ in (0 : ℝ)..t.1, sat b (u.1 (intervalClamp ℓ τ))) ∧
      (∀ {t₀ : IntervalSubtype ℓ}, t₀.1 ∈ Set.Ioo (0 : ℝ) (ℓ : ℝ) →
        t₀.1 ∉ e.timestamps →
        HasDerivAt (fun t ↦ θ.1 (intervalClamp ℓ t)) (sat b (u.1 t₀)) t₀.1) := by
  intro e u θ
  have hu_eq : u.1 = zohFun d.1.1.init e := by
    have hpb : measurableReconstructor.fout.hom.app (op (IntervalCat.mk ℓ)) d.1.1 =
        (satBodyMachine b hb).fin.hom.app (op (IntervalCat.mk ℓ)) d.1.2 := d.2
    exact (congrArg Subtype.val hpb).symm
  refine ⟨fun t ↦ congrFun hu_eq t, SatBodySection.traj_zero b d.1.2,
    fun t ↦ SatBodySection.traj_def b d.1.2 t, fun {t₀} ht₀_int ht₀_not ↦ ?_⟩
  have hcont : ContinuousAt u.1 t₀ := by
    rw [hu_eq]
    exact zohFun_continuousAt_of_notMem d.1.1.init e ht₀_not
  exact satBodyMachine_hasDerivAt_of_continuousAt b hb d.1.2 ht₀_int hcont

end BodyDynamics

/-! ### 2. Observed Scene by a Pixel (`scenePixelMachine`) -/

section ScenePixel

/-- Right multiplication by `d₀ : Circle` on the unit circle is `1`-Lipschitz (an isometry). -/
theorem Circle.lipschitzWith_mul_right (d₀ : _root_.Circle) :
    LipschitzWith 1 (fun z : _root_.Circle ↦ z * d₀) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  change dist ((z₁ * d₀ : _root_.Circle) : ℂ) ((z₂ * d₀ : _root_.Circle) : ℂ) ≤
    ((1 : ℝ≥0) : ℝ) * dist (z₁ : ℂ) (z₂ : ℂ)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    _root_.Circle.coe_mul, _root_.Circle.coe_mul, ← sub_mul, norm_mul, _root_.Circle.norm_coe,
    mul_one]

/-- Composing a Lipschitz pose stream `θ` with circle rotation and a Lipschitz reflectance map `m`
yields a Lipschitz stream `t ↦ m (Circle.exp (θ.1 t) * d₀)`. -/
lemma isLipschitzFun_circle_comp {A : Type*} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    (θ : LipschitzStream ℝ ℓ) (d₀ : _root_.Circle) (m : _root_.Circle → A)
    (hm_lip : IsLipschitzFun m) :
    IsLipschitzFun (fun t ↦ m (_root_.Circle.exp (θ.1 t) * d₀)) := by
  have hexp : IsLipschitzFun _root_.Circle.exp :=
    (isLipschitzFun_iff _).mpr ⟨1, TauCeti.lipschitzWith_one_circleExp⟩
  have hmul : IsLipschitzFun (fun z : _root_.Circle ↦ z * d₀) :=
    (isLipschitzFun_iff _).mpr ⟨1, Circle.lipschitzWith_mul_right d₀⟩
  exact hm_lip.comp (hmul.comp (hexp.comp θ.2))

/-- Erratum witness for : if `m : Circle → ℝ` is merely continuous and
strictly positive (not Lipschitz), such as `m z = 1 + Real.sqrt (dist z 1)`, then composing with
the `1`-Lipschitz pose `θ(t) = t` on `[0, 1]` fails to produce a Lipschitz light stream. -/
theorem scenePixel_non_lipschitz_continuous_witness :
    ∃ (m : _root_.Circle → ℝ) (θ : LipschitzStream ℝ 1),
      Continuous m ∧ (∀ z : _root_.Circle, 0 < m z) ∧
        ¬ IsLipschitzFun (fun t : IntervalSubtype 1 ↦ m (_root_.Circle.exp (θ.1 t) * 1)) := by
  let m : _root_.Circle → ℝ := fun z ↦ 1 + Real.sqrt (dist z 1)
  let θ : LipschitzStream ℝ 1 := ⟨fun t ↦ t.1, (isLipschitzFun_iff _).mpr
    ⟨1, LipschitzWith.of_dist_le_mul fun u v ↦ by
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq]
      exact le_rfl⟩⟩
  refine ⟨m, θ,
    continuous_const.add (Real.continuous_sqrt.comp (continuous_id.dist continuous_const)),
    fun z ↦ by positivity, fun hlip ↦ ?_⟩
  obtain ⟨K, hK⟩ := (isLipschitzFun_iff _).mp hlip
  let c : ℝ := max (K : ℝ) 1
  have hc_ge : 1 ≤ c := le_max_right _ _
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge
  let t₀ : ℝ := 1 / (8 * c ^ 2)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le : t₀ ≤ 1 := by
    dsimp [t₀]
    rw [div_le_one (by positivity)]
    nlinarith
  let t : IntervalSubtype 1 := ⟨t₀, ht₀_pos.le, by simpa using ht₀_le⟩
  have hsin_gt := Real.sin_gt_sub_cube (show 0 < t₀ / 2 by positivity)
  have hsin_ge : t₀ / 4 ≤ Real.sin (t₀ / 2) := by
    have ht₀_half_le : t₀ / 2 ≤ 1 := by linarith
    have hsq_le : (t₀ / 2) ^ 2 ≤ 1 := by nlinarith
    have hcube : (t₀ / 2) ^ 3 ≤ t₀ / 2 := by nlinarith
    linarith
  have hsin_abs : |Real.sin (t₀ / 2)| = Real.sin (t₀ / 2) :=
    abs_of_pos (lt_of_lt_of_le (by positivity) hsin_ge)
  have hdist_exp : t₀ / 2 ≤ dist (_root_.Circle.exp t₀) 1 := by
    rw [← _root_.Circle.exp_zero, TauCeti.dist_circleExp_eq_two_mul_abs_sin, sub_zero, hsin_abs]
    linarith
  have hsq : (1 / (4 * c)) ^ 2 ≤ dist (_root_.Circle.exp t₀) 1 := by
    calc (1 / (4 * c)) ^ 2 = t₀ / 2 := by dsimp [t₀]; ring
      _ ≤ dist (_root_.Circle.exp t₀) 1 := hdist_exp
  have hsqrt : 1 / (4 * c) ≤ Real.sqrt (dist (_root_.Circle.exp t₀) 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * c))]
    exact Real.sqrt_le_sqrt hsq
  have hlip_t := lipschitzWith_iff_dist_le_mul.mp hK t (intervalZero 1)
  have hdist_m : dist (m (_root_.Circle.exp (θ.1 t) * 1))
      (m (_root_.Circle.exp (θ.1 (intervalZero 1)) * 1)) =
      Real.sqrt (dist (_root_.Circle.exp t₀) 1) := by
    dsimp [m, θ, t]
    rw [mul_one, mul_one, intervalZero_val, _root_.Circle.exp_zero, dist_self, Real.sqrt_zero,
      add_zero, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdist_t : dist t (intervalZero 1) = t₀ := by
    rw [Subtype.dist_eq, Real.dist_eq, intervalZero_val, sub_zero, abs_of_pos ht₀_pos]
  rw [hdist_m, hdist_t] at hlip_t
  have hle_c : (K : ℝ) * t₀ ≤ 1 / (8 * c) := by
    calc (K : ℝ) * t₀ ≤ c * t₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) ht₀_pos.le
      _ = 1 / (8 * c) := by dsimp [t₀]; field_simp
  have hbad : 1 / (4 * c) ≤ 1 / (8 * c) := hsqrt.trans (hlip_t.trans hle_c)
  rw [one_div_le_one_div (by positivity) (by positivity)] at hbad
  linarith

/-- Sheaf morphism `lipschitzSheaf ℝ ⟶ posLipschitzSheaf` computing the pixel light intensity
`t ↦ m (Circle.exp (θ t) * d₀)` for a Lipschitz, strictly positive reflectance `m`. -/
def scenePixelPosMap (d₀ : _root_.Circle) (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m)
    (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    lipschitzSheaf ℝ ⟶ posLipschitzSheaf :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf ℝ).obj.obj x)
        (Y := posLipschitzSheaf.obj.obj x)
        fun (θ : LipschitzStream ℝ x.unop.length) ↦
          ⟨fun t ↦ m (_root_.Circle.exp (θ.1 t) * d₀),
            ⟨fun _ ↦ hm_pos _, isLipschitzFun_circle_comp θ d₀ m hm_lip⟩⟩
      naturality := fun _ _ _ ↦ by
        ext (θ : LipschitzStream ℝ _)
        exact Subtype.ext rfl }

lemma scenePixelPosMap_def (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    scenePixelPosMap d₀ m hm_lip hm_pos =
      IntSheaf.homMk
        { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf ℝ).obj.obj x)
            (Y := posLipschitzSheaf.obj.obj x)
            fun (θ : LipschitzStream ℝ x.unop.length) ↦
              ⟨fun t ↦ m (_root_.Circle.exp (θ.1 t) * d₀),
                ⟨fun _ ↦ hm_pos _, isLipschitzFun_circle_comp θ d₀ m hm_lip⟩⟩
          naturality := fun _ _ _ ↦ by
            ext (θ : LipschitzStream ℝ _)
            exact Subtype.ext rfl } := by
  rfl

@[simp] lemma scenePixelPosMap_app_apply (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (x : IntervalCatᵒᵖ) (θ : LipschitzStream ℝ x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    ((scenePixelPosMap d₀ m hm_lip hm_pos).hom.app x θ).1 t =
      m (_root_.Circle.exp (θ.1 t) * d₀) := by
  rfl

/-- Scene observed by a single pixel at direction `d₀ : Circle` with strictly positive Lipschitz
reflectance `m`, landing in `posLipschitzSheaf`. -/
@[expose] def scenePixelMachine (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    Machine (lipschitzSheaf ℝ) posLipschitzSheaf where
  apex := lipschitzSheaf ℝ
  fin := 𝟙 (lipschitzSheaf ℝ)
  fout := scenePixelPosMap d₀ m hm_lip hm_pos

lemma scenePixelMachine_def (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    scenePixelMachine d₀ m hm_lip hm_pos =
      ⟨lipschitzSheaf ℝ, 𝟙 (lipschitzSheaf ℝ), scenePixelPosMap d₀ m hm_lip hm_pos⟩ := by
  rfl

@[simp] lemma scenePixelMachine_apex (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (scenePixelMachine d₀ m hm_lip hm_pos).apex = lipschitzSheaf ℝ := by
  rfl

@[simp] lemma scenePixelMachine_fin (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (scenePixelMachine d₀ m hm_lip hm_pos).fin = 𝟙 (lipschitzSheaf ℝ) := by
  rfl

lemma scenePixelMachine_fout (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (scenePixelMachine d₀ m hm_lip hm_pos).fout = scenePixelPosMap d₀ m hm_lip hm_pos := by
  rfl

@[simp] lemma scenePixelMachine_fout_app_apply (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (x : IntervalCatᵒᵖ) (θ : LipschitzStream ℝ x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    ((scenePixelMachine d₀ m hm_lip hm_pos).fout.hom.app x θ).1 t =
      m (_root_.Circle.exp (θ.1 t) * d₀) := by
  rfl

/-- `scenePixelMachine` is input-total. -/
theorem scenePixelMachine_isInputTotal (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (scenePixelMachine d₀ m hm_lip hm_pos).IsInputTotal := by
  rw [Machine.isInputTotal_iff, scenePixelMachine_fin]
  exact isTotalMorph_id (lipschitzSheaf ℝ)

/-- `scenePixelMachine` is input-deterministic. -/
theorem scenePixelMachine_isInputDeterministic (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (scenePixelMachine d₀ m hm_lip hm_pos).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, scenePixelMachine_fin]
  exact isDeterministicMorph_id (lipschitzSheaf ℝ)

/-- Direct sheaf morphism `lipschitzSheaf ℝ ⟶ lipschitzSheaf ℝ≥0` computing the nonnegative pixel
light intensity `t ↦ m (Circle.exp (θ t) * d₀)` for any nonnegative Lipschitz reflectance
`m : Circle → ℝ≥0`, without requiring strict positivity. -/
def scenePixelNNRealMap (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    lipschitzSheaf ℝ ⟶ lipschitzSheaf ℝ≥0 :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf ℝ).obj.obj x)
        (Y := (lipschitzSheaf ℝ≥0).obj.obj x)
        fun (θ : LipschitzStream ℝ x.unop.length) ↦
          ⟨fun t ↦ m (_root_.Circle.exp (θ.1 t) * d₀),
            isLipschitzFun_circle_comp θ d₀ m hm_lip⟩
      naturality := fun _ _ _ ↦ by
        ext (θ : LipschitzStream ℝ _)
        exact Subtype.ext rfl }

@[simp] lemma scenePixelNNRealMap_app_apply (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) (x : IntervalCatᵒᵖ) (θ : LipschitzStream ℝ x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    ((scenePixelNNRealMap d₀ m hm_lip).hom.app x θ).1 t =
      m (_root_.Circle.exp (θ.1 t) * d₀) := by
  rfl

/-- Nonnegative `(lipschitzSheaf ℝ, lipschitzSheaf ℝ≥0)` pixel observation machine for any
nonnegative Lipschitz reflectance `m : Circle → ℝ≥0`,
including reflectance maps that vanish at some angles. -/
@[expose] def scenePixelNNRealMachine (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    Machine (lipschitzSheaf ℝ) (lipschitzSheaf ℝ≥0) where
  apex := lipschitzSheaf ℝ
  fin := 𝟙 (lipschitzSheaf ℝ)
  fout := scenePixelNNRealMap d₀ m hm_lip

lemma scenePixelNNRealMachine_def (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    scenePixelNNRealMachine d₀ m hm_lip =
      ⟨lipschitzSheaf ℝ, 𝟙 (lipschitzSheaf ℝ), scenePixelNNRealMap d₀ m hm_lip⟩ := by
  rfl

@[simp] lemma scenePixelNNRealMachine_apex (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    (scenePixelNNRealMachine d₀ m hm_lip).apex = lipschitzSheaf ℝ := by
  rfl

@[simp] lemma scenePixelNNRealMachine_fin (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    (scenePixelNNRealMachine d₀ m hm_lip).fin = 𝟙 (lipschitzSheaf ℝ) := by
  rfl

lemma scenePixelNNRealMachine_fout (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    (scenePixelNNRealMachine d₀ m hm_lip).fout = scenePixelNNRealMap d₀ m hm_lip := by
  rfl

@[simp] lemma scenePixelNNRealMachine_fout_app_apply (d₀ : _root_.Circle)
    (m : _root_.Circle → ℝ≥0) (hm_lip : IsLipschitzFun m) (x : IntervalCatᵒᵖ)
    (θ : LipschitzStream ℝ x.unop.length) (t : IntervalSubtype x.unop.length) :
    ((scenePixelNNRealMachine d₀ m hm_lip).fout.hom.app x θ).1 t =
      m (_root_.Circle.exp (θ.1 t) * d₀) := by
  rfl

/-- `scenePixelNNRealMachine` is input-total. -/
theorem scenePixelNNRealMachine_isInputTotal (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    (scenePixelNNRealMachine d₀ m hm_lip).IsInputTotal := by
  rw [Machine.isInputTotal_iff, scenePixelNNRealMachine_fin]
  exact isTotalMorph_id (lipschitzSheaf ℝ)

/-- `scenePixelNNRealMachine` is input-deterministic. -/
theorem scenePixelNNRealMachine_isInputDeterministic (d₀ : _root_.Circle) (m : _root_.Circle → ℝ≥0)
    (hm_lip : IsLipschitzFun m) :
    (scenePixelNNRealMachine d₀ m hm_lip).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, scenePixelNNRealMachine_fin]
  exact isDeterministicMorph_id (lipschitzSheaf ℝ)

/-- A Lipschitz nonnegative real-valued map on `Circle` is Lipschitz as a map into `ℝ≥0`. -/
lemma isLipschitzFun_toNNReal {m : _root_.Circle → ℝ} (hm_lip : IsLipschitzFun m)
    (hm_nn : ∀ z : _root_.Circle, 0 ≤ m z) :
    IsLipschitzFun (fun z ↦ (⟨m z, hm_nn z⟩ : ℝ≥0)) := by
  obtain ⟨K, hK⟩ := (isLipschitzFun_iff m).mp hm_lip
  exact (isLipschitzFun_iff _).mpr ⟨K, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦
    lipschitzWith_iff_dist_le_mul.mp hK z₁ z₂⟩

/-- For a strictly positive Lipschitz reflectance `m : Circle → ℝ`, factoring `scenePixelPosMap`
through `posLipschitzToNNReal` agrees with `scenePixelNNRealMap` on the coerced nonnegative
reflectance `z ↦ ⟨m z, (hm_pos z).le⟩`. -/
theorem scenePixelNNRealMap_eq_pos_comp (d₀ : _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    scenePixelPosMap d₀ m hm_lip hm_pos ≫ posLipschitzToNNReal =
      scenePixelNNRealMap d₀ (fun z ↦ (⟨m z, (hm_pos z).le⟩ : ℝ≥0))
        (isLipschitzFun_toNNReal hm_lip fun z ↦ (hm_pos z).le) := by
  apply IntSheaf.hom_ext; intro ℓ
  apply ConcreteCategory.hom_ext; intro θ
  let θ' : LipschitzStream ℝ ℓ := θ
  apply Subtype.ext; funext t
  apply NNReal.eq
  exact posLipschitzToNNReal_app_apply (op (IntervalCat.mk ℓ))
    ((scenePixelPosMap d₀ m hm_lip hm_pos).hom.app (op (IntervalCat.mk ℓ)) θ') t

/-- Non-vacuous instantiation of `scenePixelNNRealMachine` on a vanishing nonnegative Lipschitz
reflectance `m : Circle → ℝ≥0` (`m 1 = 0`, `m (-1) ≠ 0`). -/
theorem scenePixelNNRealMachine_vanishing_example :
    ∃ (m : _root_.Circle → ℝ≥0) (hm_lip : IsLipschitzFun m),
      m 1 = 0 ∧ m (-1) ≠ 0 ∧
        (scenePixelNNRealMachine 1 m hm_lip).IsInputTotal ∧
        (scenePixelNNRealMachine 1 m hm_lip).IsInputDeterministic := by
  let m : _root_.Circle → ℝ≥0 := fun z ↦ ⟨dist z 1, dist_nonneg⟩
  have hm_lip : IsLipschitzFun m := (isLipschitzFun_iff m).mpr
    ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, NNReal.dist_eq]
      exact abs_dist_sub_le z₁ z₂ 1⟩
  refine ⟨m, hm_lip, ?_, ?_,
    scenePixelNNRealMachine_isInputTotal 1 m hm_lip,
    scenePixelNNRealMachine_isInputDeterministic 1 m hm_lip⟩
  · apply NNReal.eq
    exact dist_self (1 : _root_.Circle)
  · intro h
    have h0 : dist (-1 : _root_.Circle) 1 = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    have h1 : (-1 : _root_.Circle) = 1 := dist_eq_zero.mp h0
    have h2 : ((-1 : _root_.Circle) : ℂ) = ((1 : _root_.Circle) : ℂ) := congrArg Subtype.val h1
    rw [_root_.Circle.coe_neg, _root_.Circle.coe_one] at h2
    norm_num at h2

end ScenePixel

/-! ### 3. Observed Scene by an Event Camera (`observedScenePi`, `observedScene`) -/

section ObservedSceneCamera

/-- Indexed product of pixel scene-observation machines across pixel set `S`. -/
@[expose] def observedScenePi (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    Machine (IntSheaf.piSheaf (fun _ : S ↦ lipschitzSheaf ℝ))
      (IntSheaf.piSheaf (fun _ : S ↦ posLipschitzSheaf)) :=
  Machine.pi (fun s ↦ scenePixelMachine (dir s) m hm_lip hm_pos)

lemma observedScenePi_def (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    observedScenePi S dir m hm_lip hm_pos =
      Machine.pi (fun s ↦ scenePixelMachine (dir s) m hm_lip hm_pos) := by
  rfl

@[simp] lemma observedScenePi_apex (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedScenePi S dir m hm_lip hm_pos).apex =
      IntSheaf.piSheaf (fun _ : S ↦ lipschitzSheaf ℝ) := by
  rfl

@[simp] lemma observedScenePi_fin_app (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (x : IntervalCatᵒᵖ) (p : ∀ _ : S, LipschitzStream ℝ x.unop.length) :
    (observedScenePi S dir m hm_lip hm_pos).fin.hom.app x p = p := by
  rfl

@[simp] lemma observedScenePi_fout_app_apply (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (x : IntervalCatᵒᵖ) (p : ∀ _ : S, LipschitzStream ℝ x.unop.length) (s : S)
    (t : IntervalSubtype x.unop.length) :
    ((observedScenePi S dir m hm_lip hm_pos).fout.hom.app x p s).1 t =
      m (_root_.Circle.exp ((p s).1 t) * dir s) := by
  rfl

/-- `observedScenePi` is input-total. -/
theorem observedScenePi_isInputTotal (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedScenePi S dir m hm_lip hm_pos).IsInputTotal :=
  Machine.pi_isInputTotal fun s ↦ scenePixelMachine_isInputTotal (dir s) m hm_lip hm_pos

/-- `observedScenePi` is input-deterministic. -/
theorem observedScenePi_isInputDeterministic (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedScenePi S dir m hm_lip hm_pos).IsInputDeterministic :=
  Machine.pi_isInputDeterministic fun s ↦
    scenePixelMachine_isInputDeterministic (dir s) m hm_lip hm_pos

/-- Diagonal fan-out machine broadcasting a single shared pose trajectory `θ` across all pixels
`s : S`. -/
@[expose] def poseBroadcastMachine (S : Type) :
    Machine (lipschitzSheaf ℝ) (IntSheaf.piSheaf (fun _ : S ↦ lipschitzSheaf ℝ)) where
  apex := lipschitzSheaf ℝ
  fin := 𝟙 (lipschitzSheaf ℝ)
  fout := IntSheaf.homMk
    { app := fun _ ↦ ↾fun θ _ ↦ θ
      naturality := fun _ _ _ ↦ by
        ext θ
        rfl }

lemma poseBroadcastMachine_def (S : Type) :
    poseBroadcastMachine S =
      ⟨lipschitzSheaf ℝ, 𝟙 (lipschitzSheaf ℝ), (poseBroadcastMachine S).fout⟩ := by
  rfl

@[simp] lemma poseBroadcastMachine_apex (S : Type) :
    (poseBroadcastMachine S).apex = lipschitzSheaf ℝ := by
  rfl

@[simp] lemma poseBroadcastMachine_fin (S : Type) :
    (poseBroadcastMachine S).fin = 𝟙 (lipschitzSheaf ℝ) := by
  rfl

@[simp] lemma poseBroadcastMachine_fout_app_apply (S : Type) (x : IntervalCatᵒᵖ)
    (θ : LipschitzStream ℝ x.unop.length) (s : S) :
    (poseBroadcastMachine S).fout.hom.app x θ s = θ := by
  rfl

/-- `poseBroadcastMachine` is input-total. -/
theorem poseBroadcastMachine_isInputTotal (S : Type) : (poseBroadcastMachine S).IsInputTotal := by
  rw [Machine.isInputTotal_iff, poseBroadcastMachine_fin]
  exact isTotalMorph_id (lipschitzSheaf ℝ)

/-- `poseBroadcastMachine` is input-deterministic. -/
theorem poseBroadcastMachine_isInputDeterministic (S : Type) :
    (poseBroadcastMachine S).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, poseBroadcastMachine_fin]
  exact isDeterministicMorph_id (lipschitzSheaf ℝ)

/-- Observed scene of an event camera taking a single robot pose
`θ ∈ lipschitzSheaf ℝ` to pixelwise strictly positive Lipschitz light intensities
`IntSheaf.piSheaf (fun _ : S ↦ posLipschitzSheaf)`. -/
@[expose] def observedScene (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    Machine (lipschitzSheaf ℝ) (IntSheaf.piSheaf (fun _ : S ↦ posLipschitzSheaf)) :=
  (poseBroadcastMachine S).comp (observedScenePi S dir m hm_lip hm_pos)

lemma observedScene_def (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    observedScene S dir m hm_lip hm_pos =
      (poseBroadcastMachine S).comp (observedScenePi S dir m hm_lip hm_pos) := by
  rfl

@[simp] lemma observedScene_fin_app (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (x : IntervalCatᵒᵖ) (d : (observedScene S dir m hm_lip hm_pos).apex.obj.obj x) :
    (observedScene S dir m hm_lip hm_pos).fin.hom.app x d = d.1.1 := by
  rfl

@[simp] lemma observedScene_fout_app_apply (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (x : IntervalCatᵒᵖ) (d : (observedScene S dir m hm_lip hm_pos).apex.obj.obj x) (s : S)
    (t : IntervalSubtype x.unop.length) :
    ((observedScene S dir m hm_lip hm_pos).fout.hom.app x d s).1 t =
      m (_root_.Circle.exp (d.1.1.1 t) * dir s) := by
  let p : ∀ _ : S, LipschitzStream ℝ x.unop.length := d.1.2
  change ((observedScenePi S dir m hm_lip hm_pos).fout.hom.app x p s).1 t = _
  rw [observedScenePi_fout_app_apply]
  have h2 : (fun _ : S ↦ d.1.1) = p := d.2
  rw [← congrFun h2 s]

/-- `observedScene` is input-total. -/
theorem observedScene_isInputTotal (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedScene S dir m hm_lip hm_pos).IsInputTotal :=
  (poseBroadcastMachine_isInputTotal S).comp
    (observedScenePi_isInputTotal S dir m hm_lip hm_pos)

/-- `observedScene` is input-deterministic. -/
theorem observedScene_isInputDeterministic (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedScene S dir m hm_lip hm_pos).IsInputDeterministic :=
  (poseBroadcastMachine_isInputDeterministic S).comp
    (observedScenePi_isInputDeterministic S dir m hm_lip hm_pos)

/-- Direct 1-stage span presentation of the observed scene machine. -/
@[expose] def observedSceneDirect (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    Machine (lipschitzSheaf ℝ) (IntSheaf.piSheaf (fun _ : S ↦ posLipschitzSheaf)) where
  apex := lipschitzSheaf ℝ
  fin := 𝟙 (lipschitzSheaf ℝ)
  fout := IntSheaf.homMk
    { app := fun x ↦ ↾fun θ s ↦ (scenePixelPosMap (dir s) m hm_lip hm_pos).hom.app x θ
      naturality := fun {x y} f ↦ by
        ext (θ : LipschitzStream ℝ x.unop.length)
        funext s
        exact ConcreteCategory.congr_hom
          ((scenePixelPosMap (dir s) m hm_lip hm_pos).hom.naturality f) θ }

lemma observedSceneDirect_def (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    observedSceneDirect S dir m hm_lip hm_pos =
      ⟨lipschitzSheaf ℝ, 𝟙 (lipschitzSheaf ℝ),
        (observedSceneDirect S dir m hm_lip hm_pos).fout⟩ :=
  rfl

@[simp] lemma observedSceneDirect_apex (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedSceneDirect S dir m hm_lip hm_pos).apex = lipschitzSheaf ℝ := by
  rfl

@[simp] lemma observedSceneDirect_fin (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedSceneDirect S dir m hm_lip hm_pos).fin = 𝟙 (lipschitzSheaf ℝ) := by
  rfl

@[simp] lemma observedSceneDirect_fout_app_apply (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (x : IntervalCatᵒᵖ) (θ : LipschitzStream ℝ x.unop.length) (s : S)
    (t : IntervalSubtype x.unop.length) :
    ((observedSceneDirect S dir m hm_lip hm_pos).fout.hom.app x θ s).1 t =
      m (_root_.Circle.exp (θ.1 t) * dir s) := by
  rfl

/-- `observedSceneDirect` is input-total. -/
theorem observedSceneDirect_isInputTotal (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedSceneDirect S dir m hm_lip hm_pos).IsInputTotal := by
  rw [Machine.isInputTotal_iff, observedSceneDirect_fin]
  exact isTotalMorph_id (lipschitzSheaf ℝ)

/-- `observedSceneDirect` is input-deterministic. -/
theorem observedSceneDirect_isInputDeterministic (S : Type) (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    (observedSceneDirect S dir m hm_lip hm_pos).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, observedSceneDirect_fin]
  exact isDeterministicMorph_id (lipschitzSheaf ℝ)

/-- Canonical span isomorphism between the composite `observedScene` and the direct 1-stage span
`observedSceneDirect`. -/
def observedSceneIsoDirect (S : Type) (dir : S → _root_.Circle) (m : _root_.Circle → ℝ)
    (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z) :
    Machine.Iso (observedScene S dir m hm_lip hm_pos)
      (observedSceneDirect S dir m hm_lip hm_pos) where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun _ ↦ ↾fun d ↦ d.1.1
          naturality := fun {_ _} _ ↦ by ext d; rfl }
      inv :=
        { app := fun _ ↦ ↾fun θ ↦ ⟨(θ, fun _ ↦ θ), rfl⟩
          naturality := fun {_ _} _ ↦ by ext θ; rfl }
      hom_inv_id := by
        ext _ d
        apply Subtype.ext
        exact _root_.Prod.ext rfl d.2
      inv_hom_id := by
        ext _ _
        rfl }
  fin_comp := by
    ext _ _
    rfl
  fout_comp := by
    ext _ d
    funext s
    have h2 : (fun _ : S ↦ d.1.1) = d.1.2 := d.2
    change (scenePixelPosMap (dir s) m hm_lip hm_pos).hom.app _ d.1.1 =
      (scenePixelPosMap (dir s) m hm_lip hm_pos).hom.app _ (d.1.2 s)
    rw [← congrFun h2 s]

/-- Non-vacuous joint instantiation of `(bodyDynamics 1 _).comp (observedScene (Fin 2) ...)`
with strictly positive Lipschitz reflectance `m(z) = 2 + Re(z)` and nontrivial pixel response. -/
theorem bodyDynamics_observedScene_example :
    ∃ (dir : Fin 2 → _root_.Circle) (m : _root_.Circle → ℝ)
      (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z),
      let M := (bodyDynamics 1 zero_le_one).comp (observedScene (Fin 2) dir m hm_lip hm_pos)
      M.IsInputTotal ∧ M.IsInputDeterministic ∧
        ∃ d : M.apex.obj.obj (op (IntervalCat.mk 1)),
          (M.fout.hom.app (op (IntervalCat.mk 1)) d 0).1 (intervalZero 1) ≠
            (M.fout.hom.app (op (IntervalCat.mk 1)) d 0).1 (intervalEnd 1) := by
  let dir : Fin 2 → _root_.Circle := ![1, -1]
  let m : _root_.Circle → ℝ := fun z ↦ 2 + (z : ℂ).re
  have hm_pos : ∀ z : _root_.Circle, 0 < m z := fun z ↦ by
    have hre : |(z : ℂ).re| ≤ 1 := by
      simpa [_root_.Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
    linarith [(abs_le.mp hre).1]
  have hm_lip : IsLipschitzFun m := (isLipschitzFun_iff _).mpr
    ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      change dist (2 + (z₁ : ℂ).re) (2 + (z₂ : ℂ).re) ≤
        ((1 : ℝ≥0) : ℝ) * dist (z₁ : ℂ) (z₂ : ℂ)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub, dist_eq_norm,
        ← Complex.sub_re]
      exact Complex.abs_re_le_norm _⟩
  let M := (bodyDynamics 1 zero_le_one).comp (observedScene (Fin 2) dir m hm_lip hm_pos)
  refine ⟨dir, m, hm_lip, hm_pos,
    (bodyDynamics_isInputTotal 1 zero_le_one).comp
      (observedScene_isInputTotal (Fin 2) dir m hm_lip hm_pos),
    (bodyDynamics_isInputDeterministic 1 zero_le_one).comp
      (observedScene_isInputDeterministic (Fin 2) dir m hm_lip hm_pos), ?_⟩
  let zoh : ZohSection ℝ 1 := ⟨1, EventStream.empty ℝ 1⟩
  let u : MeasurableStream ℝ 1 := measurableReconstructor.fout.hom.app (op (IntervalCat.mk 1)) zoh
  let sat : SatBodySection 1 := ⟨0, u⟩
  let db : (bodyDynamics 1 zero_le_one).apex.obj.obj (op (IntervalCat.mk 1)) :=
    ⟨(zoh, sat), rfl⟩
  let θ : LipschitzStream ℝ 1 :=
    (bodyDynamics 1 zero_le_one).fout.hom.app (op (IntervalCat.mk 1)) db
  let dobs : (observedScene (Fin 2) dir m hm_lip hm_pos).apex.obj.obj (op (IntervalCat.mk 1)) :=
    ⟨(θ, fun _ ↦ θ), rfl⟩
  refine ⟨⟨(db, dobs), rfl⟩, fun heq ↦ ?_⟩
  have hu_one : ∀ τ : IntervalSubtype 1, u.1 τ = 1 := fun τ ↦ by
    change zohFun 1 (EventStream.empty ℝ 1) τ = 1
    exact (zohFun_piecewise_eq (1 : ℝ) (EventStream.empty ℝ 1) τ).1 fun s hs ↦
      (Finset.notMem_empty s (EventStream.empty_timestamps ℝ 1 ▸ hs)).elim
  have hθ0 : θ.1 (intervalZero 1) = 0 := SatBodySection.traj_zero 1 sat
  have hθ1 : θ.1 (intervalEnd 1) = 1 := by
    change sat.traj 1 (intervalEnd 1) = 1
    rw [SatBodySection.traj_def]
    simp only [sat, intervalEnd_val, NNReal.coe_one, zero_add]
    have hint : (fun τ ↦ Papers.arxiv_2005_04715.sat 1 (u.1 (intervalClamp 1 τ))) =
        fun _ ↦ (1 : ℝ) := funext fun τ ↦ by
      rw [hu_one _, sat_eq_self ⟨by norm_num, le_rfl⟩]
    rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  change ((observedScene (Fin 2) dir m hm_lip hm_pos).fout.hom.app
      (op (IntervalCat.mk 1)) dobs 0).1 (intervalZero 1) =
    ((observedScene (Fin 2) dir m hm_lip hm_pos).fout.hom.app
      (op (IntervalCat.mk 1)) dobs 0).1 (intervalEnd 1) at heq
  rw [observedScene_fout_app_apply, observedScene_fout_app_apply] at heq
  change m (_root_.Circle.exp (θ.1 (intervalZero 1)) * dir 0) =
    m (_root_.Circle.exp (θ.1 (intervalEnd 1)) * dir 0) at heq
  rw [hθ0, hθ1, show dir 0 = 1 from rfl, mul_one, mul_one, _root_.Circle.exp_zero] at heq
  have hre : (_root_.Circle.exp 1 : ℂ).re = 1 := by
    change 2 + ((1 : _root_.Circle) : ℂ).re = 2 + (_root_.Circle.exp 1 : ℂ).re at heq
    rw [_root_.Circle.coe_one, Complex.one_re] at heq
    linarith
  have him0 : (_root_.Circle.exp 1 : ℂ).im = 0 := by
    have hns : Complex.normSq (_root_.Circle.exp 1 : ℂ) = 1 := _root_.Circle.normSq_coe _
    rw [Complex.normSq_apply, hre, one_mul] at hns
    nlinarith [sq_nonneg (_root_.Circle.exp 1 : ℂ).im]
  have hexp1 : _root_.Circle.exp 1 = 1 := _root_.Circle.ext (Complex.ext hre him0)
  have hsin_gt := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by positivity)
  have hdist_pos : 0 < dist (_root_.Circle.exp 1) 1 := by
    rw [← _root_.Circle.exp_zero, TauCeti.dist_circleExp_eq_two_mul_abs_sin, sub_zero]
    have hpos : 0 < Real.sin (1 / 2) := by linarith
    rw [abs_of_pos hpos]
    linarith
  rw [hexp1, dist_self] at hdist_pos
  exact lt_irrefl 0 hdist_pos

end ObservedSceneCamera

end Papers.arxiv_2005_04715
