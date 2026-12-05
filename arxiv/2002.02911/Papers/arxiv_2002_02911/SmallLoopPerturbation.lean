module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Schrodinger
public import Papers.arxiv_2002_02911.GraphModels

import PaperLib.Analysis.MetricGraph.SchrodingerStability
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Small-Loop Kirchhoff Eigenvalue Perturbation

Formalization of the small-loop Kirchhoff Laplacian eigenvalue and eigenfrequency convergence from
Sections 1.3 and 3.1 of `arXiv:2002.02911v2` (`main.tex`) under
standard Lean axioms:

- Nonnegativity $\lambda_k(\Gamma) \ge 0$ of Kirchhoff Laplacian eigenvalues and Rayleigh--Courant--
  Fischer monotonicity $\lambda_k(\Gamma_\eta) \le \lambda_k(\Gamma)$ for `attachLoop G v₀ η hη`.
- Quantitative approximation and right-hand limit $\lambda_k(\Gamma_\eta) \to \lambda_k(\Gamma)$ as
  $\eta \to 0^+$, together with simultaneous approximation of the first $J$ eigenfrequencies
  $k_j = \sqrt{\lambda_j}$, whenever $v_0$ has an incident edge in $G$ (in particular on every
  connected finite metric graph).
- Sharpness at isolated vertices: if `IsEmpty (G.IncidHalfEdge v₀)`, then the attached loop forms a
  second connected component and $\lambda_1(\Gamma_\eta) = 0$ for every $\eta > 0$.

## Main declarations

- `Papers.arxiv_2002_02911.schrodingerEigval_empty_zero_nonneg`,
  `Papers.arxiv_2002_02911.schrodingerEigval_attachLoop_le`
- `Papers.arxiv_2002_02911.nonempty_incidHalfEdge_of_isConnected`,
  `Papers.arxiv_2002_02911.forall_eps_exists_attachLoop_eigval_close_of_incid`,
  `Papers.arxiv_2002_02911.forall_eps_exists_attachLoop_eigval_close`
- `Papers.arxiv_2002_02911.tendsto_schrodingerEigval_attachLoop_nhdsGT_zero`,
  `Papers.arxiv_2002_02911.forall_eps_exists_attachLoop_eigenfreqs_close`
- `Papers.arxiv_2002_02911.schrodingerEigval_one_attachLoop_eq_zero_of_isEmpty_incidHalfEdge`

## Source correspondence

- `main.tex`: Section 1.3 lines 142--145 and Section 3.1 lines
  376--378 (small-loop attachment and eigenfrequency perturbation).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Real Topology
open MeasureTheory Filter Set MetricGraph

namespace Papers.arxiv_2002_02911

section SmallLoopConvergence

private local instance instIsFiniteMeasureRestrictOpensIoo (a b : ℝ) :
    IsFiniteMeasure
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

private local instance instIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

/-- Local normed-group instance on `G.FormDomain D` across non-exposed module boundaries. -/
private noncomputable local instance instNormedAddCommGroupFormDomain
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Local inner-product instance on `G.FormDomain D` across non-exposed module boundaries. -/
private noncomputable local instance instInnerProductSpaceFormDomain
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

private lemma w1p_const_add {a b : ℝ} (c₁ c₂ : ℝ) :
    (TauCeti.W1p.const (c₁ + c₂) : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      TauCeti.W1p.const c₁ + TauCeti.W1p.const c₂ := by
  refine TauCeti.W1p.ext ?_ (by
    rw [TauCeti.W1p.gradient_const, TauCeti.W1p.gradient_add,
      TauCeti.W1p.gradient_const, TauCeti.W1p.gradient_const, add_zero])
  have hv : TauCeti.W1p.value (TauCeti.W1p.const c₁ + TauCeti.W1p.const c₂ :
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      TauCeti.W1p.value (TauCeti.W1p.const c₁) + TauCeti.W1p.value (TauCeti.W1p.const c₂) := by
    simp only [← TauCeti.W1p.valueL_apply, map_add]
  rw [hv, TauCeti.W1p.value_const, TauCeti.W1p.value_const, TauCeti.W1p.value_const, map_add]

private lemma w1p_const_smul {a b : ℝ} (r c : ℝ) :
    (TauCeti.W1p.const (r * c) : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      r • TauCeti.W1p.const c := by
  refine TauCeti.W1p.ext ?_ (by
    rw [TauCeti.W1p.gradient_const, ← TauCeti.W1p.gradientL_apply, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_const, smul_zero])
  have hv : TauCeti.W1p.value (r • TauCeti.W1p.const c :
      TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) =
      r • TauCeti.W1p.value (TauCeti.W1p.const c) := by
    simp only [← TauCeti.W1p.valueL_apply, map_smul]
  rw [hv, TauCeti.W1p.value_const, TauCeti.W1p.value_const, Lp.ext_iff]
  let μ := volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)
  filter_upwards [Lp.coeFn_const 2 μ (r * c), Lp.coeFn_smul r (Lp.const 2 μ c),
    Lp.coeFn_const 2 μ c] with x hx₁ hx₂ hx₃
  rw [hx₁, Function.const_apply, hx₂, Pi.smul_apply, hx₃, Function.const_apply, smul_eq_mul]

private lemma finrank_map_eq_of_injOn {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (f : M →ₗ[ℝ] N) (E : Submodule ℝ M) (hf : Set.InjOn f E) :
    Module.finrank ℝ (E.map f) = Module.finrank ℝ E := by
  have hinjDom : Function.Injective (f.domRestrict E) := fun a b hab ↦
    Subtype.ext (hf a.2 b.2 hab)
  have hmap_eq : E.map f = LinearMap.range (f.domRestrict E) := by
    ext u
    simp [Submodule.mem_map, LinearMap.mem_range, LinearMap.domRestrict]
  rw [hmap_eq, LinearMap.finrank_range_of_inj hinjDom]

private lemma schrodingerForm_empty_zero_zero_self {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (u : G.FormDomain ∅) :
    G.schrodingerForm ∅ 0 0 u u = ‖FormDomain.toDerivL2 u‖ ^ 2 := by
  let _ := Fintype.ofFinite V
  classical
  rw [G.schrodingerForm_apply, real_inner_self_eq_norm_sq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep u e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hzero : (fun x ↦ ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep u e x) =ᵐ[volume.restrict
          (Ioo 0 (G.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hzero, integral_zero]
  simp only [PiLp.zero_apply, hpot, add_zero]

private lemma nonempty_courantFischer_empty_zero {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (k : ℕ) :
    { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain ∅), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } }.Nonempty := by
  obtain ⟨basis, eigvec, -, -, hJ, -⟩ := G.exists_schrodinger_eigenbasis ∅ 0 0
  let v : Fin (k + 1) → G.FormDomain ∅ := fun j ↦ eigvec j.1
  have horth : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (v j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show v i = eigvec i.1 from rfl, show v j = eigvec j.1 from rfl, hJ, hJ,
      orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
    simp [Fin.ext_iff]
  have hlin : LinearIndependent ℝ v :=
    horth.linearIndependent.of_comp (FormDomain.toL2 (G := G) (D := ∅)).toLinearMap
  exact ⟨_, Submodule.span ℝ (Set.range v),
    by rw [finrank_span_eq_card hlin, Fintype.card_fin], rfl⟩

private lemma courantFischer_empty_zero_nonneg {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    ∀ r ∈ { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain ∅), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } }, 0 ≤ r := by
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hne : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinE; omega
  obtain ⟨u₀, hu₀E, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h0 : 0 ≤ G.schrodingerForm ∅ 0 0 u₀ u₀ / ‖FormDomain.toL2 u₀‖ ^ 2 := by
    rw [schrodingerForm_empty_zero_zero_self]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact h0.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u₀, hu₀E, hu₀0, rfl⟩)

private lemma bddBelow_courantFischer_empty_zero {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    BddBelow { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain ∅), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } } :=
  ⟨0, courantFischer_empty_zero_nonneg G k⟩

/-- Every Kirchhoff Laplacian eigenvalue $\lambda_k(\Gamma) \ge 0$ is nonnegative. -/
theorem schrodingerEigval_empty_zero_nonneg {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (k : ℕ) :
    0 ≤ G.schrodingerEigval ∅ 0 0 k := by
  rw [G.schrodingerEigval_def]
  exact le_csInf (nonempty_courantFischer_empty_zero G k) (courantFischer_empty_zero_nonneg G k)

private noncomputable def extendLoopConstVec {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) (u : G.FormDomain ∅) :
    (attachLoop G v₀ η hη).GraphH1 :=
  WithLp.toLp 2 fun
    | none => TauCeti.W1p.const (FormDomain.vertexVal u v₀)
    | some e => u.1 e

private lemma halfEdgeTraceL_extendLoopConstVec {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) (u : G.FormDomain ∅) {v : V}
    (h : (attachLoop G v₀ η hη).IncidHalfEdge v) :
    (attachLoop G v₀ η hη).halfEdgeTraceL h (extendLoopConstVec G v₀ η hη u) =
      FormDomain.vertexVal u v := by
  cases h with
  | ray r _ => exact r.elim
  | outEdge o ho =>
    cases o with
    | none =>
      rw [attachLoop_src_none] at ho
      subst ho
      rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
      change TauCeti.W1p.intervalRepresentativeL hη
        (TauCeti.W1p.const (FormDomain.vertexVal u v₀)) _ = _
      rw [TauCeti.W1p.intervalRepresentativeL_const]
      rfl
    | some e =>
      rw [attachLoop_src_some] at ho
      rw [FormDomain.vertexVal_eq_halfEdgeTraceL u (.outEdge e ho)]
      rfl
  | inEdge o ho =>
    cases o with
    | none =>
      rw [attachLoop_tgt_none] at ho
      subst ho
      rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def]
      change TauCeti.W1p.intervalRepresentativeL hη
        (TauCeti.W1p.const (FormDomain.vertexVal u v₀)) _ = _
      rw [TauCeti.W1p.intervalRepresentativeL_const]
      rfl
    | some e =>
      rw [attachLoop_tgt_some] at ho
      rw [FormDomain.vertexVal_eq_halfEdgeTraceL u (.inEdge e ho)]
      rfl

private noncomputable def extendLoopConst {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) :
    G.FormDomain ∅ →ₗ[ℝ] (attachLoop G v₀ η hη).FormDomain ∅ where
  toFun u := ⟨extendLoopConstVec G v₀ η hη u, mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ by
      rw [halfEdgeTraceL_extendLoopConstVec, halfEdgeTraceL_extendLoopConstVec],
     fun _ hv ↦ hv.elim⟩⟩
  map_add' u w := by
    apply Subtype.ext; apply PiLp.ext; rintro (_ | e)
    · simp only [Submodule.coe_add, PiLp.add_apply, extendLoopConstVec, WithLp.ofLp_toLp,
        FormDomain.vertexVal_def, map_add]
      exact w1p_const_add _ _
    · rfl
  map_smul' c u := by
    apply Subtype.ext; apply PiLp.ext; rintro (_ | e)
    · simp only [RingHom.id_apply, Submodule.coe_smul, PiLp.smul_apply, extendLoopConstVec,
        WithLp.ofLp_toLp, FormDomain.vertexVal_def, map_smul, smul_eq_mul]
      exact w1p_const_smul _ _
    · rfl

private lemma injective_extendLoopConst {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) :
    Function.Injective (extendLoopConst G v₀ η hη) := by
  intro u w h
  apply Subtype.ext; apply PiLp.ext; intro e
  exact congrArg (fun z : (attachLoop G v₀ η hη).FormDomain ∅ ↦ z.1 (some e)) h

/-- Attaching a self-loop of any positive length $\eta > 0$ at $v_0$ does not increase any
Kirchhoff Laplacian eigenvalue: $\lambda_k(\Gamma_\eta) \le \lambda_k(\Gamma)$. -/
theorem schrodingerEigval_attachLoop_le {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (v₀ : V) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    (attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 k ≤ G.schrodingerEigval ∅ 0 0 k := by
  let H := attachLoop G v₀ η hη
  let ext := extendLoopConst G v₀ η hη
  have hinj : Function.Injective ext := injective_extendLoopConst G v₀ η hη
  have hderiv (u : G.FormDomain ∅) :
      H.schrodingerForm ∅ 0 0 (ext u) (ext u) = G.schrodingerForm ∅ 0 0 u u := by
    rw [schrodingerForm_empty_zero_zero_self, schrodingerForm_empty_zero_zero_self,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
    have hnone : FormDomain.toDerivL2 (ext u) none = 0 := by
      rw [FormDomain.toDerivL2_apply]
      exact TauCeti.W1p.gradient_const (FormDomain.vertexVal u v₀)
    rw [hnone, norm_zero, sq, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun e _ ↦ rfl
  have hL2_le (u : G.FormDomain ∅) :
      ‖FormDomain.toL2 u‖ ^ 2 ≤ ‖FormDomain.toL2 (ext u)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
    have hsum : (∑ e : BEdge, ‖FormDomain.toL2 (ext u) (some e)‖ ^ 2) =
        ∑ e : BEdge, ‖FormDomain.toL2 u e‖ ^ 2 := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [H.schrodingerEigval_def, G.schrodingerEigval_def]
  refine le_csInf (nonempty_courantFischer_empty_zero G k) ?_
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hfinMap : Module.finrank ℝ (E.map ext) = k + 1 := by
    rw [finrank_map_eq_of_injOn ext E hinj.injOn, hfinE]
  have : FiniteDimensional ℝ (E.map ext) :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ (E.map ext))
  have hneMap : E.map ext ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinMap; omega
  obtain ⟨w₀, hw₀E, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneMap
  refine (csInf_le (bddBelow_courantFischer_empty_zero H k) ⟨E.map ext, hfinMap, rfl⟩).trans ?_
  refine csSup_le ⟨_, w₀, hw₀E, hw₀0, rfl⟩ ?_
  rintro _ ⟨w, hwE, hw0, rfl⟩
  rcases Submodule.mem_map.mp hwE with ⟨u, huE, rfl⟩
  have hu0 : u ≠ 0 := fun h0 ↦ hw0 (by rw [h0, map_zero])
  have hform_nonneg : 0 ≤ G.schrodingerForm ∅ 0 0 u u := by
    rw [schrodingerForm_empty_zero_zero_self]
    exact sq_nonneg _
  have hray : H.schrodingerForm ∅ 0 0 (ext u) (ext u) / ‖FormDomain.toL2 (ext u)‖ ^ 2 ≤
      G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 := by
    rw [hderiv u]
    exact div_le_div_of_nonneg_left hform_nonneg (norm_toL2_sq_pos hu0) (hL2_le u)
  exact hray.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u, huE, hu0, rfl⟩)

/-- Every vertex of a connected metric multigraph with at least one bounded edge has an incident
half-edge. -/
theorem nonempty_incidHalfEdge_of_isConnected {V BEdge : Type*} [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (v₀ : V) :
    Nonempty (G.IncidHalfEdge v₀) := by
  obtain ⟨e₀⟩ := ‹Nonempty BEdge›
  obtain ⟨p⟩ := hG.isPreconnected v₀ (G.src e₀)
  cases p with
  | nil _ => exact ⟨.outEdge e₀ rfl⟩
  | consFwd e hs _ _ => exact ⟨.outEdge e hs⟩
  | consBwd e ht _ _ => exact ⟨.inEdge e ht⟩

private def liftIncidHalfEdge {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (v₀ : V)
    (η : ℝ) (hη : 0 < η) {v : V} :
    G.IncidHalfEdge v → (attachLoop G v₀ η hη).IncidHalfEdge v
  | .outEdge e he => .outEdge (some e) he
  | .inEdge e he => .inEdge (some e) he
  | .ray r _ => r.elim

private noncomputable def restrictLoop {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) :
    (attachLoop G v₀ η hη).FormDomain ∅ →ₗ[ℝ] G.FormDomain ∅ where
  toFun w := ⟨WithLp.toLp 2 fun e ↦ w.1 (some e), mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ by
      have ht (h : G.IncidHalfEdge v) :
          G.halfEdgeTraceL h (WithLp.toLp 2 fun e ↦ w.1 (some e)) =
            (attachLoop G v₀ η hη).halfEdgeTraceL (liftIncidHalfEdge G v₀ η hη h) w.1 := by
        cases h with
        | outEdge _ _ => rfl
        | inEdge _ _ => rfl
        | ray r _ => exact r.elim
      rw [ht h₁, ht h₂]
      exact (mem_formDomainSubmodule_iff.mp w.2).1 v _ _,
     fun _ hv ↦ hv.elim⟩⟩
  map_add' _ _ := by apply Subtype.ext; apply PiLp.ext; intro _; rfl
  map_smul' _ _ := by apply Subtype.ext; apply PiLp.ext; intro _; rfl

private lemma norm_sq_toL2_split_restrictLoop {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η)
    (w : (attachLoop G v₀ η hη).FormDomain ∅) :
    ‖FormDomain.toL2 w‖ ^ 2 =
      ‖FormDomain.toL2 w none‖ ^ 2 + ‖FormDomain.toL2 (restrictLoop G v₀ η hη w)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)

private lemma norm_sq_toDerivL2_split_restrictLoop {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η)
    (w : (attachLoop G v₀ η hη).FormDomain ∅) :
    ‖FormDomain.toDerivL2 w‖ ^ 2 = ‖FormDomain.toDerivL2 w none‖ ^ 2 +
      ‖FormDomain.toDerivL2 (restrictLoop G v₀ η hη w)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)

private lemma vertexVal_restrictLoop_eq {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) (hv₀ : Nonempty (G.IncidHalfEdge v₀))
    (w : (attachLoop G v₀ η hη).FormDomain ∅) :
    FormDomain.vertexVal (restrictLoop G v₀ η hη w) v₀ = FormDomain.vertexVal w v₀ := by
  obtain ⟨h₀⟩ := hv₀
  rw [FormDomain.vertexVal_eq_halfEdgeTraceL (restrictLoop G v₀ η hη w) h₀,
    FormDomain.vertexVal_eq_halfEdgeTraceL w (liftIncidHalfEdge G v₀ η hη h₀)]
  cases h₀ with
  | outEdge _ _ => rfl
  | inEdge _ _ => rfl
  | ray r _ => exact r.elim

private lemma vertexVal_sq_le_of_incid {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) {v₀ : V} (hv₀ : Nonempty (G.IncidHalfEdge v₀)) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ u : G.FormDomain ∅,
      (FormDomain.vertexVal u v₀) ^ 2 ≤
        K₀ * (‖FormDomain.toDerivL2 u‖ ^ 2 + ‖FormDomain.toL2 u‖ ^ 2) := by
  obtain ⟨h₀⟩ := hv₀
  have hex : ∃ e₀ : BEdge, ∃ x₀ ∈ Icc 0 (G.edgeLen e₀),
      ∀ u : G.FormDomain ∅, FormDomain.vertexVal u v₀ = FormDomain.edgeRep u e₀ x₀ := by
    cases h₀ with
    | ray r _ => exact r.elim
    | outEdge e₀ he₀ =>
      exact ⟨e₀, 0, left_mem_Icc.mpr (G.edgeLen_nonneg e₀),
        fun u ↦ by rw [FormDomain.edgeRep_at_zero, he₀]⟩
    | inEdge e₀ he₀ =>
      exact ⟨e₀, G.edgeLen e₀, right_mem_Icc.mpr (G.edgeLen_nonneg e₀),
        fun u ↦ by rw [FormDomain.edgeRep_at_edgeLen, he₀]⟩
  obtain ⟨e₀, x₀, hx₀, hval⟩ := hex
  refine ⟨(G.edgeLen e₀)⁻¹ + 1, by linarith [inv_nonneg.mpr (G.edgeLen_nonneg e₀)], fun u ↦ ?_⟩
  have hyoung := FormDomain.edgeRep_sq_le_young u e₀ zero_lt_one hx₀
  rw [inv_one, one_mul, ← hval u] at hyoung
  have hd : ‖FormDomain.toDerivL2 u e₀‖ ^ 2 ≤ ‖FormDomain.toDerivL2 u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun e : BEdge ↦ ‖FormDomain.toDerivL2 u e‖ ^ 2)
      (fun e _ ↦ sq_nonneg _) (Finset.mem_univ e₀)
  have hl : ‖FormDomain.toL2 u e₀‖ ^ 2 ≤ ‖FormDomain.toL2 u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun e : BEdge ↦ ‖FormDomain.toL2 u e‖ ^ 2)
      (fun e _ ↦ sq_nonneg _) (Finset.mem_univ e₀)
  set c : ℝ := (G.edgeLen e₀)⁻¹ + 1
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [inv_nonneg.mpr (G.edgeLen_nonneg e₀)]
  set D := ‖FormDomain.toDerivL2 u‖ ^ 2; set L := ‖FormDomain.toL2 u‖ ^ 2
  have h1 : ‖FormDomain.toDerivL2 u e₀‖ ^ 2 ≤ c * D := by
    nlinarith [sq_nonneg ‖FormDomain.toDerivL2 u‖]
  have h2 : c * ‖FormDomain.toL2 u e₀‖ ^ 2 ≤ c * L :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  linarith

private lemma loop_l2_norm_sq_le {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η)
    (w : (attachLoop G v₀ η hη).FormDomain ∅) :
    ‖FormDomain.toL2 w none‖ ^ 2 ≤
      2 * η * (FormDomain.vertexVal w v₀) ^ 2 +
        2 * η ^ 2 * ‖FormDomain.toDerivL2 w none‖ ^ 2 := by
  let H := attachLoop G v₀ η hη
  have hlen : H.edgeLen none = η := attachLoop_edgeLen_none G v₀ η hη
  have hpoint (x : ℝ) (hx : x ∈ Icc 0 (H.edgeLen none)) :
      (FormDomain.edgeRep w none x) ^ 2 ≤
        2 * (FormDomain.vertexVal w v₀) ^ 2 + 2 * η * ‖FormDomain.toDerivL2 w none‖ ^ 2 := by
    have h0 : (0 : ℝ) ∈ Icc 0 (H.edgeLen none) := ⟨le_rfl, hlen ▸ hη.le⟩
    have hmorrey := FormDomain.abs_edgeRep_sub_le w none hx h0
    rw [FormDomain.edgeRep_at_zero, attachLoop_src_none, sub_zero, abs_of_nonneg hx.1] at hmorrey
    set a := FormDomain.edgeRep w none x
    set b := FormDomain.vertexVal w v₀
    set g := ‖FormDomain.toDerivL2 w none‖
    have hsq_diff : (a - b) ^ 2 ≤ η * g ^ 2 := by
      have h1 : |a - b| ≤ Real.sqrt η * g :=
        hmorrey.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlen ▸ hx.2))
          (norm_nonneg _))
      have h2 := sq_le_sq.mpr (h1.trans_eq
        (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).symm)
      rwa [mul_pow, Real.sq_sqrt hη.le] at h2
    have hquad : a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := by
      nlinarith [sq_nonneg (a - 2 * b)]
    linarith
  rw [← Lp.integral_norm_sq_eq_norm_sq (FormDomain.toL2 w none)]
  have hae : (fun x ↦ ‖FormDomain.toL2 w none x‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 (H.edgeLen none))]
      fun x ↦ (FormDomain.edgeRep w none x) ^ 2 :=
    (FormDomain.toL2_ae_eq_edgeRep w none).mono fun _ h ↦ by
      dsimp only
      rw [Real.norm_eq_abs, sq_abs, h]
  rw [integral_congr_ae hae]
  have hmax : max (H.edgeLen none) 0 = η := by
    rw [hlen, max_eq_left hη.le]
  calc
    ∫ x in Ioo 0 (H.edgeLen none), (FormDomain.edgeRep w none x) ^ 2
      ≤ ∫ _ in Ioo 0 (H.edgeLen none),
          (2 * (FormDomain.vertexVal w v₀) ^ 2 + 2 * η * ‖FormDomain.toDerivL2 w none‖ ^ 2) :=
        integral_mono_ae
          ((H.memLp_two_of_continuousOn (FormDomain.continuousOn_edgeRep w) none).integrable_sq)
          (integrableOn_const (by simp))
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hpoint x (Ioo_subset_Icc_self hx))
    _ = 2 * η * (FormDomain.vertexVal w v₀) ^ 2 +
          2 * η ^ 2 * ‖FormDomain.toDerivL2 w none‖ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, hmax]
        ring

private lemma loop_l2_lower_algebra {δ η K₀ Λ M Lw Lnone Lres Fw Dnone Dres Vsq : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (hK₀ : 1 ≤ K₀) (hΛ : 1 ≤ Λ)
    (hM : M = 4 * K₀ * Λ + 4 * Λ) (hηM : η * M < δ)
    (hLw_nonneg : 0 ≤ Lw) (hLnone_nonneg : 0 ≤ Lnone) (hDnone_nonneg : 0 ≤ Dnone)
    (hDres_nonneg : 0 ≤ Dres)
    (hform_w : Fw ≤ Λ * Lw)
    (hL2_split : Lw = Lnone + Lres)
    (hD_split : Fw = Dnone + Dres)
    (hloop : Lnone ≤ 2 * η * Vsq + 2 * η ^ 2 * Dnone)
    (htrace : Vsq ≤ K₀ * (Dres + Lres)) :
    (1 - δ) * Lw ≤ Lres := by
  have hresL2 : Lres ≤ Lw := by linarith
  have hresD : Dres ≤ Fw := by linarith
  have hnoneD : Dnone ≤ Fw := by linarith
  have hFw_nonneg : 0 ≤ Fw := by linarith
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hVsq : Vsq ≤ K₀ * (Fw + Lw) := by
    have hsum : Dres + Lres ≤ Fw + Lw := by linarith
    exact htrace.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  have hstep1 : Lnone ≤ 2 * η * K₀ * (Fw + Lw) + 2 * η * Fw := by
    have h1 : 2 * η * Vsq ≤ 2 * η * (K₀ * (Fw + Lw)) :=
      mul_le_mul_of_nonneg_left hVsq (by positivity)
    have h2 : 2 * η ^ 2 * Dnone ≤ 2 * η * Fw := by nlinarith
    linarith
  have hstep2 : Lnone ≤ η * (2 * K₀ * (Λ + 1) + 2 * Λ) * Lw := by
    have hFwLw : Fw + Lw ≤ (Λ + 1) * Lw := by linarith
    have h3 : 2 * η * K₀ * (Fw + Lw) ≤ 2 * η * K₀ * ((Λ + 1) * Lw) :=
      mul_le_mul_of_nonneg_left hFwLw (by positivity)
    have h4 : 2 * η * Fw ≤ 2 * η * (Λ * Lw) :=
      mul_le_mul_of_nonneg_left hform_w (by positivity)
    linarith
  have hcoef : 2 * K₀ * (Λ + 1) + 2 * Λ ≤ M := by
    rw [hM]
    nlinarith
  have hnone_le : Lnone ≤ δ * Lw := by
    have h5 : η * (2 * K₀ * (Λ + 1) + 2 * Λ) ≤ η * M :=
      mul_le_mul_of_nonneg_left hcoef hη.le
    have h6 : η * (2 * K₀ * (Λ + 1) + 2 * Λ) ≤ δ := h5.trans hηM.le
    exact hstep2.trans (mul_le_mul_of_nonneg_right h6 hLw_nonneg)
  linarith

/-- Quantitative small-loop Kirchhoff eigenvalue approximation when $v_0$ has an incident edge in
$G$: for every $\varepsilon > 0$, there exists $\eta_0 > 0$ such that for all $0 < \eta < \eta_0$,
$|\lambda_k(\Gamma_\eta) - \lambda_k(\Gamma)| < \varepsilon$. -/
theorem forall_eps_exists_attachLoop_eigval_close_of_incid {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {v₀ : V}
    (hv₀ : Nonempty (G.IncidHalfEdge v₀)) (k : ℕ) :
    ∀ ε > 0, ∃ η₀ > 0, ∀ η (hη : 0 < η), η < η₀ →
      |(attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 k - G.schrodingerEigval ∅ 0 0 k| < ε := by
  intro ε hε
  obtain ⟨K₀, hK₀, htrace⟩ := vertexVal_sq_le_of_incid G hv₀
  set lam := G.schrodingerEigval ∅ 0 0 k
  have hlam_nonneg : 0 ≤ lam := schrodingerEigval_empty_zero_nonneg G k
  set Λ := lam + 1
  have hΛ1 : 1 ≤ Λ := by dsimp [Λ]; linarith
  have hΛ_pos : 0 < Λ := by linarith
  set δ := min (1 / 2 : ℝ) (ε / (2 * Λ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  set M := 4 * K₀ * Λ + 4 * Λ
  have hM_pos : 0 < M := by dsimp [M]; nlinarith
  refine ⟨min 1 (δ / M), lt_min zero_lt_one (div_pos hδ_pos hM_pos), fun η hη hη_lt ↦ ?_⟩
  have hη1 : η < 1 := hη_lt.trans_le (min_le_left _ _)
  have hηM : η * M < δ := (lt_div_iff₀ hM_pos).mp (hη_lt.trans_le (min_le_right _ _))
  have hup : (attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 k ≤ lam :=
    schrodingerEigval_attachLoop_le G v₀ k η hη
  have hlow : (1 - δ) * lam ≤ (attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 k := by
    rw [(attachLoop G v₀ η hη).schrodingerEigval_def]
    refine le_csInf (nonempty_courantFischer_empty_zero (attachLoop G v₀ η hη) k) ?_
    rintro _ ⟨E, hfinE, rfl⟩
    set r := sSup { s : ℝ | ∃ w ∈ E, w ≠ 0 ∧
      s = (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w / ‖FormDomain.toL2 w‖ ^ 2 }
    by_cases hrΛ : Λ ≤ r
    · have h1 : (1 - δ) * lam ≤ lam :=
        mul_le_of_le_one_left hlam_nonneg (by linarith)
      have hlam_lt_Λ : lam < Λ := by dsimp [Λ]; linarith
      linarith
    · push Not at hrΛ
      have : FiniteDimensional ℝ E :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
      have hL2_lower (w : (attachLoop G v₀ η hη).FormDomain ∅) (hwE : w ∈ E) :
          (1 - δ) * ‖FormDomain.toL2 w‖ ^ 2 ≤
            ‖FormDomain.toL2 (restrictLoop G v₀ η hη w)‖ ^ 2 := by
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        · have hray_w :
              (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w / ‖FormDomain.toL2 w‖ ^ 2 ≤ Λ :=
            (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨w, hwE, hw0, rfl⟩).trans hrΛ.le
          have hform_w :
              (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w ≤ Λ * ‖FormDomain.toL2 w‖ ^ 2 :=
            (div_le_iff₀ (norm_toL2_sq_pos hw0)).mp hray_w
          have hL2_split := norm_sq_toL2_split_restrictLoop G v₀ η hη w
          have hD_split : (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w =
              ‖FormDomain.toDerivL2 w none‖ ^ 2 +
                ‖FormDomain.toDerivL2 (restrictLoop G v₀ η hη w)‖ ^ 2 := by
            rw [schrodingerForm_empty_zero_zero_self (attachLoop G v₀ η hη) w,
              norm_sq_toDerivL2_split_restrictLoop G v₀ η hη w]
          have hloop := loop_l2_norm_sq_le G v₀ η hη w
          rw [← vertexVal_restrictLoop_eq G v₀ η hη hv₀ w] at hloop
          exact loop_l2_lower_algebra hη hη1 hK₀ hΛ1 rfl hηM
            (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
            hform_w hL2_split hD_split hloop (htrace (restrictLoop G v₀ η hη w))
      have hinjE : Set.InjOn (restrictLoop G v₀ η hη) E := by
        intro w₁ hw₁ w₂ hw₂ heq
        have hsub : w₁ - w₂ ∈ E := E.sub_mem hw₁ hw₂
        have hres0 : restrictLoop G v₀ η hη (w₁ - w₂) = 0 := by rw [map_sub, heq, sub_self]
        have h0 := hL2_lower (w₁ - w₂) hsub
        rw [hres0, map_zero, norm_zero, zero_pow two_ne_zero] at h0
        have hL2_0 : ‖FormDomain.toL2 (w₁ - w₂)‖ ^ 2 ≤ 0 :=
          nonpos_of_mul_nonpos_right h0 h1δ_pos
        by_contra hne
        exact not_lt_of_ge hL2_0 (norm_toL2_sq_pos (sub_ne_zero.mpr hne))
      have hfinMap : Module.finrank ℝ (E.map (restrictLoop G v₀ η hη)) = k + 1 := by
        rw [finrank_map_eq_of_injOn (restrictLoop G v₀ η hη) E hinjE, hfinE]
      have hlam_le : lam ≤ sSup { s : ℝ | ∃ u ∈ E.map (restrictLoop G v₀ η hη), u ≠ 0 ∧
          s = G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } := by
        rw [show lam = G.schrodingerEigval ∅ 0 0 k from rfl, G.schrodingerEigval_def]
        exact csInf_le (bddBelow_courantFischer_empty_zero G k)
          ⟨E.map (restrictLoop G v₀ η hη), hfinMap, rfl⟩
      have hneE : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinE; omega
      obtain ⟨w₀, hw₀E, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneE
      have hres_w₀ : restrictLoop G v₀ η hη w₀ ≠ 0 :=
        fun h0 ↦ hw₀0 (hinjE hw₀E E.zero_mem (h0.trans (restrictLoop G v₀ η hη).map_zero.symm))
      have hsup_le : sSup { s : ℝ | ∃ u ∈ E.map (restrictLoop G v₀ η hη), u ≠ 0 ∧
          s = G.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } ≤ r / (1 - δ) := by
        refine csSup_le ⟨_, restrictLoop G v₀ η hη w₀, Submodule.mem_map_of_mem hw₀E,
          hres_w₀, rfl⟩ ?_
        rintro _ ⟨u, huMap, hu0, rfl⟩
        rcases Submodule.mem_map.mp huMap with ⟨w, hwE, rfl⟩
        have hw0 : w ≠ 0 := fun h0 ↦ hu0 (by rw [h0, map_zero])
        have hform_le : G.schrodingerForm ∅ 0 0 (restrictLoop G v₀ η hη w)
            (restrictLoop G v₀ η hη w) ≤
              (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w := by
          rw [schrodingerForm_empty_zero_zero_self, schrodingerForm_empty_zero_zero_self,
            norm_sq_toDerivL2_split_restrictLoop G v₀ η hη w]
          exact le_add_of_nonneg_left (sq_nonneg _)
        have hLw_pos : 0 < ‖FormDomain.toL2 w‖ ^ 2 := norm_toL2_sq_pos hw0
        have hLres_pos : 0 < ‖FormDomain.toL2 (restrictLoop G v₀ η hη w)‖ ^ 2 :=
          norm_toL2_sq_pos hu0
        have hray_w :
            (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w / ‖FormDomain.toL2 w‖ ^ 2 ≤ r :=
          le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨w, hwE, hw0, rfl⟩
        calc
          G.schrodingerForm ∅ 0 0 (restrictLoop G v₀ η hη w) (restrictLoop G v₀ η hη w) /
              ‖FormDomain.toL2 (restrictLoop G v₀ η hη w)‖ ^ 2
            ≤ (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w /
                ((1 - δ) * ‖FormDomain.toL2 w‖ ^ 2) := by
              refine (div_le_div_of_nonneg_right hform_le hLres_pos.le).trans ?_
              refine div_le_div_of_nonneg_left ?_ (mul_pos h1δ_pos hLw_pos) (hL2_lower w hwE)
              rw [schrodingerForm_empty_zero_zero_self]
              exact sq_nonneg _
          _ = ((attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w / ‖FormDomain.toL2 w‖ ^ 2) /
                (1 - δ) := by
              rw [div_mul_eq_div_div_swap]
          _ ≤ r / (1 - δ) := div_le_div_of_nonneg_right hray_w h1δ_pos.le
      exact (le_div_iff₀' h1δ_pos).mp (hlam_le.trans hsup_le)
  set eigH := (attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 k
  have hsub_le : lam - eigH ≤ δ * lam := by linarith
  have hδ_lam : δ * lam < ε := by
    have h1 : δ ≤ ε / (2 * Λ) := min_le_right _ _
    have h2 : δ * lam ≤ (ε / (2 * Λ)) * lam := mul_le_mul_of_nonneg_right h1 hlam_nonneg
    have h3 : (ε / (2 * Λ)) * lam < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      dsimp [Λ]
      nlinarith
    exact h2.trans_lt h3
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hup)]
  exact hsub_le.trans_lt hδ_lam

/-- Quantitative small-loop Kirchhoff eigenvalue approximation on any connected finite metric graph
(`main.tex` lines 142--143, 376--378). -/
theorem forall_eps_exists_attachLoop_eigval_close {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) (v₀ : V) (k : ℕ) :
    ∀ ε > 0, ∃ η₀ > 0, ∀ η (hη : 0 < η), η < η₀ →
      |(attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 k - G.schrodingerEigval ∅ 0 0 k| < ε :=
  forall_eps_exists_attachLoop_eigval_close_of_incid G
    (nonempty_incidHalfEdge_of_isConnected hG v₀) k

/-- Right-hand limit $\lim_{\eta \to 0^+} \lambda_k(\Gamma_\eta) = \lambda_k(\Gamma)$ on any
connected finite metric graph (`main.tex` lines 142--143, 376--378). -/
theorem tendsto_schrodingerEigval_attachLoop_nhdsGT_zero {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected)
    (v₀ : V) (k : ℕ) :
    Tendsto
      (fun η : ℝ ↦
        if hη : 0 < η then (attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 k
        else G.schrodingerEigval ∅ 0 0 k)
      (𝓝[>] 0) (𝓝 (G.schrodingerEigval ∅ 0 0 k)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η₀, hη₀, hclose⟩ := forall_eps_exists_attachLoop_eigval_close G hG v₀ k ε hε
  filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη_mem
  split_ifs with hη
  · rw [Real.dist_eq]
    exact hclose η hη hη_mem.2
  · exact absurd hη_mem.1 hη

/-- Simultaneous approximation of the first $J$ eigenfrequencies $k_j = \sqrt{\lambda_j}$ under
small-loop attachment (`main.tex` line 142: attaching a very small loop alters the first $J$
eigenfrequencies by an arbitrarily small amount while decreasing $\chi$ by $1$). -/
theorem forall_eps_exists_attachLoop_eigenfreqs_close {V BEdge : Type*} [Finite V]
    [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hG : G.IsConnected)
    (v₀ : V) (J : ℕ) :
    ∀ ε > 0, ∃ η₀ > 0, ∀ η (hη : 0 < η), η < η₀ →
      ∀ j < J,
        |Real.sqrt ((attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 j) -
          Real.sqrt (G.schrodingerEigval ∅ 0 0 j)| < ε := by
  induction J with
  | zero =>
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ J ih =>
    intro ε hε
    obtain ⟨η₁, hη₁, hJ⟩ := ih ε hε
    have hcont : ContinuousAt Real.sqrt (G.schrodingerEigval ∅ 0 0 J) :=
      Real.continuous_sqrt.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hsqrt⟩ := hcont ε hε
    obtain ⟨η₂, hη₂, hlast⟩ := forall_eps_exists_attachLoop_eigval_close G hG v₀ J δ hδ
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hη_lt j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
    · exact hJ η hη (hη_lt.trans_le (min_le_left _ _)) j hjlt
    · simpa [Real.dist_eq] using hsqrt (by
        simpa [Real.dist_eq] using hlast η hη (hη_lt.trans_le (min_le_right _ _)))

private noncomputable def piecewiseLoopConst {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    {v₀ : V} (hv₀ : IsEmpty (G.IncidHalfEdge v₀)) (η : ℝ) (hη : 0 < η) (cL cG : ℝ) :
    (attachLoop G v₀ η hη).FormDomain ∅ :=
  ⟨WithLp.toLp 2 fun | none => TauCeti.W1p.const cL | some _ => TauCeti.W1p.const cG,
    mem_formDomainSubmodule_iff.mpr ⟨fun v h₁ h₂ ↦ by
      classical
      let vec : (attachLoop G v₀ η hη).GraphH1 :=
        WithLp.toLp 2 fun | none => TauCeti.W1p.const cL | some _ => TauCeti.W1p.const cG
      have htr (h : (attachLoop G v₀ η hη).IncidHalfEdge v) :
          (attachLoop G v₀ η hη).halfEdgeTraceL h vec = if v = v₀ then cL else cG := by
        cases h with
        | ray r _ => exact r.elim
        | outEdge o hsrc =>
          cases o with
          | none =>
            rw [attachLoop_src_none] at hsrc; subst hsrc; simp only [↓reduceIte]
            rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
            change TauCeti.W1p.intervalRepresentativeL hη (TauCeti.W1p.const cL) _ = cL
            rw [TauCeti.W1p.intervalRepresentativeL_const]; rfl
          | some e =>
            rw [attachLoop_src_some] at hsrc
            have hv : v ≠ v₀ := fun hv0 ↦ hv₀.false (.outEdge e (hv0 ▸ hsrc))
            simp only [hv, ↓reduceIte]; rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
            change TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)
              (TauCeti.W1p.const cG) _ = cG
            rw [TauCeti.W1p.intervalRepresentativeL_const]; rfl
        | inEdge o htgt =>
          cases o with
          | none =>
            rw [attachLoop_tgt_none] at htgt; subst htgt; simp only [↓reduceIte]
            rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def]
            change TauCeti.W1p.intervalRepresentativeL hη (TauCeti.W1p.const cL) _ = cL
            rw [TauCeti.W1p.intervalRepresentativeL_const]; rfl
          | some e =>
            rw [attachLoop_tgt_some] at htgt
            have hv : v ≠ v₀ := fun hv0 ↦ hv₀.false (.inEdge e (hv0 ▸ htgt))
            simp only [hv, ↓reduceIte]; rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def]
            change TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)
              (TauCeti.W1p.const cG) _ = cG
            rw [TauCeti.W1p.intervalRepresentativeL_const]; rfl
      exact (htr h₁).trans (htr h₂).symm,
     fun _ hv ↦ hv.elim⟩⟩

private lemma toDerivL2_piecewiseLoopConst {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) {v₀ : V} (hv₀ : IsEmpty (G.IncidHalfEdge v₀))
    (η : ℝ) (hη : 0 < η) (cL cG : ℝ) :
    FormDomain.toDerivL2 (piecewiseLoopConst G hv₀ η hη cL cG) = 0 := by
  apply PiLp.ext; rintro (_ | e) <;>
    rw [FormDomain.toDerivL2_apply, PiLp.zero_apply] <;>
    exact TauCeti.W1p.gradient_const _

/-- **Sharpness of incident-edge / connectedness hypothesis**: if $v_0$ is an isolated vertex of
$G$ (`IsEmpty (G.IncidHalfEdge v₀)`), then the attached loop `none` forms a second connected
component and $\lambda_1(\Gamma_\eta) = 0$ for every $\eta > 0$. -/
theorem schrodingerEigval_one_attachLoop_eq_zero_of_isEmpty_incidHalfEdge {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {v₀ : V}
    (hv₀ : IsEmpty (G.IncidHalfEdge v₀)) (η : ℝ) (hη : 0 < η) :
    (attachLoop G v₀ η hη).schrodingerEigval ∅ 0 0 1 = 0 := by
  refine le_antisymm ?_ (schrodingerEigval_empty_zero_nonneg (attachLoop G v₀ η hη) 1)
  set eG := piecewiseLoopConst G hv₀ η hη 0 1
  set eL := piecewiseLoopConst G hv₀ η hη 1 0
  let v : Fin 2 → (attachLoop G v₀ η hη).FormDomain ∅ := ![eG, eL]
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨e₀⟩ := ‹Nonempty BEdge›
    have heval {a b : ℝ} (hab : a < b) (r₁ r₂ : ℝ)
        (h : r₁ • (TauCeti.W1p.const 1 : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) +
          r₂ • TauCeti.W1p.const 0 = 0) : r₁ = 0 := by
      have hrep := congrArg (fun u ↦ TauCeti.W1p.intervalRepresentativeL hab u
        ⟨a, left_mem_Icc.mpr hab.le⟩) h
      simp only [map_add, map_smul, map_zero, TauCeti.W1p.intervalRepresentativeL_const,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
        ContinuousMap.const_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at hrep
      exact hrep
    fin_cases i
    · have he := congrArg (fun z : (attachLoop G v₀ η hη).FormDomain ∅ ↦ z.1 (some e₀)) hc
      simp only [Fin.sum_univ_two, v, eG, eL, piecewiseLoopConst, Matrix.cons_val_zero,
        Matrix.cons_val_one, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply] at he
      exact heval (G.edgeLen_pos e₀) (c 0) (c 1) he
    · have hn := congrArg (fun z : (attachLoop G v₀ η hη).FormDomain ∅ ↦ z.1 none) hc
      simp only [Fin.sum_univ_two, v, eG, eL, piecewiseLoopConst, Matrix.cons_val_zero,
        Matrix.cons_val_one, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply] at hn
      rw [add_comm] at hn
      exact heval hη (c 1) (c 0) hn
  let E : Submodule ℝ ((attachLoop G v₀ η hη).FormDomain ∅) := Submodule.span ℝ (Set.range v)
  have hfinE : Module.finrank ℝ E = 2 := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hrange : Set.range v = {eG, eL} := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hform_zero (w : (attachLoop G v₀ η hη).FormDomain ∅) (hw : w ∈ E) :
      (attachLoop G v₀ η hη).schrodingerForm ∅ 0 0 w w = 0 := by
    rw [schrodingerForm_empty_zero_zero_self]
    have hw' : w ∈ Submodule.span ℝ {eG, eL} := by rwa [← hrange]
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw'
    have hd0 : FormDomain.toDerivL2 (a • eG + b • eL) = 0 := by
      rw [map_add, map_smul, map_smul, toDerivL2_piecewiseLoopConst, toDerivL2_piecewiseLoopConst,
        smul_zero, smul_zero, add_zero]
    rw [hd0, norm_zero, zero_pow two_ne_zero]
  rw [(attachLoop G v₀ η hη).schrodingerEigval_def]
  refine (csInf_le (bddBelow_courantFischer_empty_zero (attachLoop G v₀ η hη) 1)
    ⟨E, hfinE, rfl⟩).trans ?_
  refine csSup_le ⟨_, eG, Submodule.subset_span ⟨0, rfl⟩, hlin.ne_zero 0, rfl⟩ ?_
  rintro _ ⟨w, hwE, _, rfl⟩
  rw [hform_zero w hwE, zero_div]

end SmallLoopConvergence

end Papers.arxiv_2002_02911
