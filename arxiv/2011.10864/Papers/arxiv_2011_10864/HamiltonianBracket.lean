module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Morrison, Yoshifumi Kimura, "A
   Hamiltonian description of finite-time singularity in Euler's fluid equations",
   arXiv:2011.10864 (v2), https://arxiv.org/abs/2011.10864. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10864.Model

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Noncanonical Poisson Bracket, Casimir Invariant, and Level-Set Geometry

Formalization of Sections 3.2, 3.3, and 4.1 of Morrison and Kimura for the inviscid
Moffatt--Kimura (MK) system under standard Lean axioms (`mkGeneralV`, `mkPoissonCoeffA`,
`mkPoissonV`, `mkPoissonBracket`, `mkCasimirLambda`, `mkCasimir`, `mkCasimirSmooth`, `mkF`,
`IsFrozenKappaMKSolution`, `mkK`, `mkCasimirWithConst`, and rigorous Eq. (62) bounds).
-/

public section
noncomputable section
namespace Papers.arxiv_2011_10864

open Filter Manifold Set TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

/-! ### General 3D cross-product vector field and Jacobi calculation -/

section GeneralBracket

/-- General 3-vector `V = (V₁, V₂, V₃)` matching the inviscid MK vector field against `∇H`. -/
def mkGeneralV (α β₁ : ℝ) (V₂ : ℝ → ℝ → ℝ → ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let δ := z 0; let s := z 1; let κ := z 2; let Λ := mkLambda β₁ δ s
  ![-c₁ α * κ * δ ^ 2 / s - 2 * V₂ δ s κ * Λ * (s / δ), V₂ δ s κ, -(c₂ α / 2) * κ * δ ^ 3]
/-- Definitional formula for `mkGeneralV`. -/
theorem mkGeneralV_def (α β₁ : ℝ) (V₂ : ℝ → ℝ → ℝ → ℝ) :
    mkGeneralV α β₁ V₂ = fun z : Fin 3 → ℝ ↦ let δ := z 0; let s := z 1; let κ := z 2
      ![-c₁ α * κ * δ ^ 2 / s - 2 * V₂ δ s κ * mkLambda β₁ δ s * (s / δ),
        V₂ δ s κ, -(c₂ α / 2) * κ * δ ^ 3] := by rfl
/-- Pointwise evaluation formula for `mkGeneralV`. -/
@[simp, grind =]
theorem mkGeneralV_apply (α β₁ : ℝ) (V₂ : ℝ → ℝ → ℝ → ℝ) (z : Fin 3 → ℝ) :
    mkGeneralV α β₁ V₂ z = let δ := z 0; let s := z 1; let κ := z 2
      ![-c₁ α * κ * δ ^ 2 / s - 2 * V₂ δ s κ * mkLambda β₁ δ s * (s / δ),
        V₂ δ s κ, -(c₂ α / 2) * κ * δ ^ 3] := by rfl

/-- For every `V₂`, `J(V) *ᵥ ∇H` reproduces the inviscid MK vector field. -/
theorem crossBracketMatrix_mulVec_mkHamiltonian_grad (α β₁ : ℝ) (V₂ : ℝ → ℝ → ℝ → ℝ)
    {z : Fin 3 → ℝ} (hδ : z 0 ≠ 0) (hs : z 1 ≠ 0) :
    let δ := z 0; let s := z 1; let κ := z 2; let Λ := mkLambda β₁ δ s
    EuclideanSpace.crossBracketMatrix (mkGeneralV α β₁ V₂ z) *ᵥ
        ![-2 * Λ / δ ^ 3, 1 / (s * δ ^ 2), 0] =
      ![-(c₂ α / 2) * (κ * δ / s), -c₂ α * κ * Λ, c₁ α * (κ / s ^ 2)] := by
  ext i; fin_cases i <;> simp [EuclideanSpace.crossBracketMatrix_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] <;> field_simp [hδ, hs]; ring

private lemma contDiffAt_eucProj (i : Fin 3) (w₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) w₀ := by
  simpa only [EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)).contDiffAt (x := w₀)

private def mkSmoothReal (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ z : mkPhaseOpen, ContDiffAt ℝ ∞ f (z : EuclideanSpace ℝ (Fin 3))) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  ⟨fun z ↦ f z, fun z₀ ↦ (hf z₀).contMDiffAt.comp z₀ contMDiff_subtype_val.contMDiffAt⟩

private def mkSmoothVec3 (v0 v1 v2 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun z ↦ ![v0 z, v1 z, v2 z], fun _ ↦
    (((v0.contMDiff.contMDiffAt.smul (contMDiffAt_const (c := (Pi.single 0 1 : Fin 3 → ℝ)))).add
      (v1.contMDiff.contMDiffAt.smul (contMDiffAt_const (c := (Pi.single 1 1 : Fin 3 → ℝ))))).add
      (v2.contMDiff.contMDiffAt.smul
        (contMDiffAt_const (c := (Pi.single 2 1 : Fin 3 → ℝ))))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ext i; fin_cases i <;> simp)⟩

private lemma opensPartialDeriv_eq_of_hasFDerivAt
    {f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {z : mkPhaseOpen}
    (hg : HasFDerivAt g L (z : EuclideanSpace ℝ (Fin 3))) (hfg : ∀ w : mkPhaseOpen, f w = g w)
    (i : Fin 3) :
    EuclideanSpace.opensPartialDeriv mkPhaseOpen i f z =
      L (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [EuclideanSpace.opensPartialDeriv_apply, ← EuclideanSpace.opensLineDerivation_apply_apply,
    EuclideanSpace.opensLineDerivation_eq_fderiv _ hg.differentiableAt
      (Filter.eventually_of_mem (mkPhaseOpen.isOpen.mem_nhds z.2) fun y hy ↦ ⟨hy, hfg ⟨y, hy⟩⟩),
    hg.fderiv]

private lemma contDiffAt_comp_ratio {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (z : mkPhaseOpen) : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ f (w 1 / w 0))
      (z : EuclideanSpace ℝ (Fin 3)) := by
  have hz := (mem_mkPhaseOpen_iff _).mp z.2
  exact ((hf.contDiffAt (isOpen_Ioi.mem_nhds (div_pos hz.2 hz.1))).comp
    (z : EuclideanSpace ℝ (Fin 3))
    ((contDiffAt_eucProj 1 z).div (contDiffAt_eucProj 0 z) hz.1.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasFDerivAt_comp_ratio {f : ℝ → ℝ} {f' : ℝ} (z : mkPhaseOpen)
    (hf : HasDerivAt f f'
      ((z : EuclideanSpace ℝ (Fin 3)) 1 / (z : EuclideanSpace ℝ (Fin 3)) 0)) :
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let w₀ : EuclideanSpace ℝ (Fin 3) := z
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ f (w 1 / w 0))
      (f' • (p1 w₀ • (-(p0 w₀ ^ 2)⁻¹ • p0) + (p0 w₀)⁻¹ • p1)) w₀ := by
  intro p0 p1 w₀; have hz := (mem_mkPhaseOpen_iff _).mp z.2
  have hr : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1 / w 0)
      (p1 w₀ • (-(p0 w₀ ^ 2)⁻¹ • p0) + (p0 w₀)⁻¹ • p1) w₀ :=
    ((p1.hasFDerivAt (x := w₀)).mul ((hasDerivAt_inv (x := p0 w₀) hz.1.ne').comp_hasFDerivAt
      w₀ (p0.hasFDerivAt (x := w₀)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [p0, p1, div_eq_mul_inv])
  exact (hf.comp_hasFDerivAt w₀ hr).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Smooth coordinate projection `z ↦ z i` on `mkPhaseOpen`. -/
def mkCoord (i : Fin 3) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  mkSmoothReal (fun w ↦ w i) fun z₀ ↦ contDiffAt_eucProj i z₀
/-- Definitional formula for `mkCoord`. -/
theorem mkCoord_def (i : Fin 3) :
    ⇑(mkCoord i) = fun z : mkPhaseOpen ↦ (z : EuclideanSpace ℝ (Fin 3)) i := by rfl
/-- Pointwise evaluation formula for `mkCoord`. -/
@[simp, grind =]
theorem mkCoord_apply (i : Fin 3) (z : mkPhaseOpen) :
    mkCoord i z = (z : EuclideanSpace ℝ (Fin 3)) i := by rfl

private lemma opensPartialDeriv_mkCoord (i j : Fin 3) (z : mkPhaseOpen) :
    EuclideanSpace.opensPartialDeriv mkPhaseOpen i (mkCoord j) z = if j = i then 1 else 0 := by
  rw [opensPartialDeriv_eq_of_hasFDerivAt
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := (z : EuclideanSpace ℝ (Fin 3))))
    (fun _ ↦ rfl) i]
  change (EuclideanSpace.basisFun (Fin 3) ℝ i) j = if j = i then 1 else 0
  rw [EuclideanSpace.basisFun_apply]; by_cases hij : j = i <;> simp [hij]

/-- Coordinate gradient of `mkCoord j` on `mkPhaseOpen` is the `j`-th standard unit vector. -/
theorem opensGrad_mkCoord (j : Fin 3) (z : mkPhaseOpen) :
    EuclideanSpace.opensGrad mkPhaseOpen (mkCoord j) z = Pi.single j 1 := by
  ext i; rw [EuclideanSpace.opensGrad_apply, opensPartialDeriv_mkCoord, Pi.single_apply]
  by_cases hij : j = i <;> simp [hij, eq_comm]

private def invCoord (k : Fin 3) (hk : ∀ z : mkPhaseOpen, (z : EuclideanSpace ℝ (Fin 3)) k ≠ 0) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  mkSmoothReal (fun w ↦ (w k)⁻¹) fun z ↦ (contDiffAt_eucProj k z).inv (hk z)
private lemma invCoord_apply (k : Fin 3)
    (hk : ∀ z : mkPhaseOpen, (z : EuclideanSpace ℝ (Fin 3)) k ≠ 0) (z : mkPhaseOpen) :
    invCoord k hk z = ((z : EuclideanSpace ℝ (Fin 3)) k)⁻¹ := by rfl
private lemma opensPartialDeriv_invCoord (k : Fin 3)
    (hk : ∀ z : mkPhaseOpen, (z : EuclideanSpace ℝ (Fin 3)) k ≠ 0) (i : Fin 3) (z : mkPhaseOpen) :
    EuclideanSpace.opensPartialDeriv mkPhaseOpen i (invCoord k hk) z =
      if i = k then -((z : EuclideanSpace ℝ (Fin 3)) k ^ 2)⁻¹ else 0 := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) k
  have hinv := ((hasDerivAt_inv (x := p z) (hk z)).comp_hasFDerivAt (z : EuclideanSpace ℝ (Fin 3))
    (p.hasFDerivAt (x := (z : EuclideanSpace ℝ (Fin 3))))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  rw [opensPartialDeriv_eq_of_hasFDerivAt hinv (fun _ ↦ rfl) i]
  by_cases hik : i = k <;> simp [p, EuclideanSpace.basisFun_apply, hik]

private def mkLambdaSmooth (β₁ : ℝ) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  mkSmoothReal (fun w ↦ mkLambda β₁ (w 0) (w 1)) fun z₀ ↦
    (contDiffAt_comp_ratio
      ((contDiffOn_id.log fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').add (contDiffOn_const (c := β₁)))
      z₀).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ mkLambda_def β₁ (w 0) (w 1))
private lemma mkLambdaSmooth_apply (β₁ : ℝ) (z : mkPhaseOpen) :
    mkLambdaSmooth β₁ z =
      mkLambda β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1) := by rfl
private lemma opensPartialDeriv_mkLambdaSmooth (β₁ : ℝ) (i : Fin 3) (z : mkPhaseOpen) :
    EuclideanSpace.opensPartialDeriv mkPhaseOpen i (mkLambdaSmooth β₁) z =
      if i = 0 then -((z : EuclideanSpace ℝ (Fin 3)) 0)⁻¹
      else if i = 1 then ((z : EuclideanSpace ℝ (Fin 3)) 1)⁻¹ else 0 := by
  have hz := (mem_mkPhaseOpen_iff _).mp z.2
  rw [opensPartialDeriv_eq_of_hasFDerivAt
    (hasFDerivAt_comp_ratio z ((Real.hasDerivAt_log (div_pos hz.2 hz.1).ne').add_const β₁))
    (fun w ↦ mkLambda_def β₁ (w.1 0) (w.1 1)) i]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply] <;> field_simp [hz.1.ne', hz.2.ne']

/-- Smooth vector field `mkGeneralV α β₁ V₂` on `mkPhaseOpen` for a smooth function `V₂`. -/
def mkGeneralVSmooth (α β₁ : ℝ) (V₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  mkSmoothVec3
    ((-c₁ α) • (mkCoord 2 * mkCoord 0 ^ 2 *
        invCoord 1 fun z ↦ ((mem_mkPhaseOpen_iff _).mp z.2).2.ne') -
      (2 : ℝ) • (V₂ * mkLambdaSmooth β₁ * mkCoord 1 *
        invCoord 0 fun z ↦ ((mem_mkPhaseOpen_iff _).mp z.2).1.ne'))
    V₂ ((-(c₂ α / 2)) • (mkCoord 2 * mkCoord 0 ^ 3))
/-- Definitional formula for `mkGeneralVSmooth`. -/
theorem mkGeneralVSmooth_def (α β₁ : ℝ)
    (V₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯) :
    ⇑(mkGeneralVSmooth α β₁ V₂) = fun z : mkPhaseOpen ↦
      let δ := (z : EuclideanSpace ℝ (Fin 3)) 0; let s := (z : EuclideanSpace ℝ (Fin 3)) 1
      let κ := (z : EuclideanSpace ℝ (Fin 3)) 2; let Λ := mkLambda β₁ δ s
      ![-c₁ α * κ * δ ^ 2 / s - 2 * V₂ z * Λ * (s / δ), V₂ z, -(c₂ α / 2) * κ * δ ^ 3] := by
  ext z i; fin_cases i <;>
    simp [mkGeneralVSmooth, mkSmoothVec3, invCoord_apply, mkLambdaSmooth_apply,
      div_eq_mul_inv] <;> ring
/-- Pointwise evaluation formula for `mkGeneralVSmooth`. -/
@[simp, grind =]
theorem mkGeneralVSmooth_apply (α β₁ : ℝ)
    (V₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯) (z : mkPhaseOpen) :
    mkGeneralVSmooth α β₁ V₂ z =
      let δ := (z : EuclideanSpace ℝ (Fin 3)) 0; let s := (z : EuclideanSpace ℝ (Fin 3)) 1
      let κ := (z : EuclideanSpace ℝ (Fin 3)) 2; let Λ := mkLambda β₁ δ s
      ![-c₁ α * κ * δ ^ 2 / s - 2 * V₂ z * Λ * (s / δ), V₂ z, -(c₂ α / 2) * κ * δ ^ 3] :=
  congrFun (mkGeneralVSmooth_def α β₁ V₂) z

/-- General Jacobi quantity `V · curl V` Eq. (30) for `mkGeneralVSmooth α β₁ V₂`. -/
theorem mkJacobi2_eq (α β₁ : ℝ)
    (V₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯) (z : mkPhaseOpen) :
    let δ := (z : EuclideanSpace ℝ (Fin 3)) 0; let s := (z : EuclideanSpace ℝ (Fin 3)) 1
    let κ := (z : EuclideanSpace ℝ (Fin 3)) 2; let Λ := mkLambda β₁ δ s
    let V := mkGeneralVSmooth α β₁ V₂
    V z ⬝ᵥ EuclideanSpace.curlVec mkPhaseOpen V z =
      -(c₂ α / 2) * κ * δ ^ 3 * EuclideanSpace.opensPartialDeriv mkPhaseOpen 0 V₂ z -
        c₂ α * κ * s * δ ^ 2 * Λ * EuclideanSpace.opensPartialDeriv mkPhaseOpen 1 V₂ z +
        c₁ α * (κ * δ ^ 2 / s) * EuclideanSpace.opensPartialDeriv mkPhaseOpen 2 V₂ z +
        V₂ z * (-c₁ α * (δ ^ 2 / s) + (c₂ α / 2) * κ * δ ^ 2 - c₂ α * κ * δ ^ 2 * Λ) +
        (c₁ α * c₂ α / 2) * (δ ^ 5 * κ ^ 2 / s ^ 2) := by
  have hz := (mem_mkPhaseOpen_iff _).mp z.2
  have hv0 : EuclideanSpace.opensVecComponent mkPhaseOpen (mkGeneralVSmooth α β₁ V₂) 0 =
      (-c₁ α) • (mkCoord 2 * mkCoord 0 ^ 2 *
        invCoord 1 fun w ↦ ((mem_mkPhaseOpen_iff _).mp w.2).2.ne') -
      (2 : ℝ) • (V₂ * mkLambdaSmooth β₁ * mkCoord 1 *
        invCoord 0 fun w ↦ ((mem_mkPhaseOpen_iff _).mp w.2).1.ne') := ContMDiffMap.ext fun _ ↦ by
    simp [EuclideanSpace.opensVecComponent_apply, invCoord_apply, mkLambdaSmooth_apply,
      div_eq_mul_inv]; ring
  have hv1 : EuclideanSpace.opensVecComponent mkPhaseOpen (mkGeneralVSmooth α β₁ V₂) 1 = V₂ :=
    ContMDiffMap.ext fun _ ↦ by simp [EuclideanSpace.opensVecComponent_apply]
  have hv2 : EuclideanSpace.opensVecComponent mkPhaseOpen (mkGeneralVSmooth α β₁ V₂) 2 =
      (-(c₂ α / 2)) • (mkCoord 2 * mkCoord 0 ^ 3) :=
    ContMDiffMap.ext fun _ ↦ by simp [EuclideanSpace.opensVecComponent_apply]; ring
  simp only [Matrix.vec3_dotProduct, mkGeneralVSmooth_apply, EuclideanSpace.curlVec_apply_zero,
    EuclideanSpace.curlVec_apply_one, EuclideanSpace.curlVec_apply_two, hv0, hv1, hv2,
    Derivation.map_sub, Derivation.map_smul, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_pow, ContMDiffMap.coe_smul, ContMDiffMap.coe_nsmul, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, opensPartialDeriv_mkCoord,
    opensPartialDeriv_invCoord, opensPartialDeriv_mkLambdaSmooth]
  simp only [invCoord_apply, mkLambdaSmooth_apply, mkCoord_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hz.1.ne', hz.2.ne']; ring

/-- Smooth ansatz `(δ, s, κ) ↦ κ * δ * A (s / δ)` on `mkPhaseOpen` for `C^∞` `A` on `(0, ∞)`. -/
def mkAnsatzV₂Smooth (A : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A (Set.Ioi 0)) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  mkSmoothReal (fun w ↦ w 2 * w 0 * A (w 1 / w 0)) fun z₀ ↦
    ((contDiffAt_eucProj 2 z₀).mul (contDiffAt_eucProj 0 z₀)).mul (contDiffAt_comp_ratio hA z₀)
/-- Definitional formula for `mkAnsatzV₂Smooth`. -/
theorem mkAnsatzV₂Smooth_def (A : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A (Set.Ioi 0)) :
    ⇑(mkAnsatzV₂Smooth A hA) = fun z : mkPhaseOpen ↦
      (z : EuclideanSpace ℝ (Fin 3)) 2 * (z : EuclideanSpace ℝ (Fin 3)) 0 *
        A ((z : EuclideanSpace ℝ (Fin 3)) 1 / (z : EuclideanSpace ℝ (Fin 3)) 0) := by rfl
/-- Pointwise evaluation formula for `mkAnsatzV₂Smooth`. -/
@[simp, grind =]
theorem mkAnsatzV₂Smooth_apply (A : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A (Set.Ioi 0))
    (z : mkPhaseOpen) :
    mkAnsatzV₂Smooth A hA z =
      (z : EuclideanSpace ℝ (Fin 3)) 2 * (z : EuclideanSpace ℝ (Fin 3)) 0 *
        A ((z : EuclideanSpace ℝ (Fin 3)) 1 / (z : EuclideanSpace ℝ (Fin 3)) 0) := by rfl

/-- Reduction of `V · curl V` under the ansatz `V₂(δ, s, κ) = κ * δ * A (s / δ)`. -/
theorem mkJacobi_ansatz_eq (α β₁ : ℝ) {A : ℝ → ℝ}
    (V₂ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯)
    (hV₂ : ∀ w : mkPhaseOpen, V₂ w =
      (w : EuclideanSpace ℝ (Fin 3)) 2 * (w : EuclideanSpace ℝ (Fin 3)) 0 *
        A ((w : EuclideanSpace ℝ (Fin 3)) 1 / (w : EuclideanSpace ℝ (Fin 3)) 0))
    {z : mkPhaseOpen}
    (hA : DifferentiableAt ℝ A
      ((z : EuclideanSpace ℝ (Fin 3)) 1 / (z : EuclideanSpace ℝ (Fin 3)) 0)) :
    let δ := (z : EuclideanSpace ℝ (Fin 3)) 0; let s := (z : EuclideanSpace ℝ (Fin 3)) 1
    let κ := (z : EuclideanSpace ℝ (Fin 3)) 2; let x := s / δ; let Λ := mkLambda β₁ δ s
    let V := mkGeneralVSmooth α β₁ V₂
    V z ⬝ᵥ EuclideanSpace.curlVec mkPhaseOpen V z =
      -c₂ α * κ ^ 2 * δ ^ 3 *
        (x * deriv A x * (Λ - 1 / 2) + Λ * A x - c₁ α / (2 * x ^ 2)) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let w₀ : EuclideanSpace ℝ (Fin 3) := z; have hz := (mem_mkPhaseOpen_iff _).mp z.2
  have hd (i : Fin 3) := opensPartialDeriv_eq_of_hasFDerivAt
    (((p2.hasFDerivAt (x := w₀)).mul (p0.hasFDerivAt (x := w₀))).mul
      (hasFDerivAt_comp_ratio z hA.hasDerivAt)) hV₂ i
  have hj := mkJacobi2_eq α β₁ V₂ z; dsimp only at hj ⊢
  rw [hj, hd 0, hd 1, hd 2, hV₂ z]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, p0, p2, w₀,
    EuclideanSpace.coe_proj, EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue]
  norm_num; field_simp [hz.1.ne', hz.2.ne']; ring

end GeneralBracket

/-! ### Explicit Poisson bracket coefficient `A(x)` and one-parameter family -/

section PoissonCoeffA

private lemma contDiffOn_log_shift (β₁ c : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.log x + β₁ - c) (Set.Ioi 0) :=
  ((contDiffOn_id.log fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').add contDiffOn_const).sub
    contDiffOn_const

private lemma hasDerivAt_log_shift (β₁ c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.log u + β₁ - c) x⁻¹ x := by
  simpa using ((Real.hasDerivAt_log hx).add_const β₁).sub_const c

private lemma hasDerivAt_erfFactor_log (β₁ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.gaussianErfFactor (Real.log u + β₁ - 1 / 2))
      (deriv Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2) * x⁻¹) x :=
  ((Real.differentiable_gaussianErfFactor _).hasDerivAt.comp x
    (hasDerivAt_log_shift β₁ (1 / 2) hx)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma exp_sub_half_mul_neg_exp (β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.exp (β₁ - 1 / 2) * Real.exp (-(Real.log x + β₁ - 1 / 2)) = x⁻¹ := by
  rw [← Real.exp_add, show β₁ - 1 / 2 + -(Real.log x + β₁ - 1 / 2) = -Real.log x by ring,
    Real.exp_neg, Real.exp_log hx]

private lemma tendsto_sqrt_log_criticalX (β₁ : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x + β₁ - 1 / 2))
      (𝓝[>] (mkCriticalX β₁)) (𝓝[>] 0) := by
  have hy_cont : ContinuousAt (fun x : ℝ ↦ Real.log x + β₁ - 1 / 2) (mkCriticalX β₁) :=
    ((Real.continuousAt_log (mkCriticalX_pos β₁).ne').add continuousAt_const).sub
      continuousAt_const
  have hy_val : Real.log (mkCriticalX β₁) + β₁ - 1 / 2 = 0 := by
    rw [mkCriticalX_def, Real.log_exp]; ring
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((Real.continuous_sqrt.continuousAt.comp hy_cont).tendsto.mono_left
    nhdsWithin_le_nhds).trans_eq (by simp only [Function.comp_apply, hy_val, Real.sqrt_zero]), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Set.mem_Ioi.mpr (Real.sqrt_pos.mpr
    (by linarith [Real.log_lt_log (mkCriticalX_pos β₁) (Set.mem_Ioi.mp hx)]))

/-- Explicit smooth Poisson bracket coefficient
`A(x) = c₁(α) * exp(β₁ - 1 / 2) / x * gaussianErfFactor (ln x + β₁ - 1 / 2)`. -/
def mkPoissonCoeffA (α β₁ x : ℝ) : ℝ :=
  c₁ α * Real.exp (β₁ - 1 / 2) / x * Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2)
/-- Definitional formula for `mkPoissonCoeffA`. -/
theorem mkPoissonCoeffA_def (α β₁ x : ℝ) :
    mkPoissonCoeffA α β₁ x =
      c₁ α * Real.exp (β₁ - 1 / 2) / x *
        Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2) := by rfl

/-- `mkPoissonCoeffA α β₁` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_mkPoissonCoeffA (α β₁ : ℝ) :
    ContDiffOn ℝ ∞ (mkPoissonCoeffA α β₁) (Set.Ioi 0) :=
  ((contDiffOn_const.div contDiffOn_id fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').mul
    (Real.contDiff_gaussianErfFactor.comp_contDiffOn (contDiffOn_log_shift β₁ (1 / 2)))).congr
    fun _ _ ↦ rfl

/-- Derivative of `mkPoissonCoeffA α β₁` on `(0, ∞)`. -/
theorem hasDerivAt_mkPoissonCoeffA (α β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mkPoissonCoeffA α β₁)
      (c₁ α * Real.exp (β₁ - 1 / 2) / x ^ 2 *
        (deriv Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2) -
          Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2))) x := by
  have h1 := (hasDerivAt_inv hx.ne').const_mul (c₁ α * Real.exp (β₁ - 1 / 2))
  refine ((h1.fun_mul (hasDerivAt_erfFactor_log β₁ hx.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp only [mkPoissonCoeffA_def, div_eq_mul_inv])).congr_deriv
    (by field_simp [hx.ne']; ring)

/-- Global ODE Eq. (34) solved by `mkPoissonCoeffA α β₁` on all of `(0, ∞)`. -/
theorem ode_mkPoissonCoeffA (α β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (mkPoissonCoeffA α β₁) x * (Real.log x + β₁ - 1 / 2) +
        (Real.log x + β₁) * mkPoissonCoeffA α β₁ x - c₁ α / (2 * x ^ 2) = 0 := by
  set y := Real.log x + β₁ - 1 / 2; set e := Real.exp (β₁ - 1 / 2)
  have hode := Real.ode_gaussianErfFactor y
  have hexp : e * Real.exp (-y) * x = 1 := by
    dsimp [e, y]; rw [exp_sub_half_mul_neg_exp β₁ hx, inv_mul_cancel₀ hx.ne']
  have hy : Real.log x + β₁ = y + 1 / 2 := by dsimp [y]; ring
  rw [(hasDerivAt_mkPoissonCoeffA α β₁ hx).deriv, mkPoissonCoeffA_def]
  change x * (c₁ α * e / x ^ 2 * (deriv Real.gaussianErfFactor y - Real.gaussianErfFactor y)) *
      y + (Real.log x + β₁) * (c₁ α * e / x * Real.gaussianErfFactor y) - c₁ α / (2 * x ^ 2) = 0
  rw [hy]; field_simp [hx.ne']
  linear_combination 2 * x * c₁ α * e * hode + c₁ α * hexp

/-- Piecewise error-function formula Eq. (42) for `1 / 2 < ln x + β₁`. -/
theorem mkPoissonCoeffA_eq_erf_of_gt (α β₁ : ℝ) {x : ℝ}
    (hΛ : 1 / 2 < Real.log x + β₁) :
    let Λ := Real.log x + β₁
    mkPoissonCoeffA α β₁ x =
      (Real.sqrt Real.pi * c₁ α / (2 * x)) * (Real.exp (β₁ - 1 / 2) / Real.sqrt (Λ - 1 / 2)) *
        TauCeti.Real.erf (Real.sqrt (Λ - 1 / 2)) := by
  rw [mkPoissonCoeffA_def, Real.gaussianErfFactor_of_pos (sub_pos.mpr hΛ)]; ring

/-- Incomplete-gamma formula Eqs. (39)–(40) for `1 / 2 < ln x + β₁`. -/
theorem mkPoissonCoeffA_eq_lowerIncompleteGamma_of_gt (α β₁ : ℝ) {x : ℝ} (hx : 0 < x)
    (hΛ : 1 / 2 < Real.log x + β₁) :
    let Λ := Real.log x + β₁
    mkPoissonCoeffA α β₁ x =
      (c₁ α * Real.exp (2 * β₁ - 1 / 2) / 2) * (Real.exp (-Λ) / Real.sqrt (Λ - 1 / 2)) *
        TauCeti.lowerIncompleteGamma (1 / 2) (Λ - 1 / 2) := by
  dsimp only
  have hm : Real.exp (β₁ - 1 / 2) = Real.exp (2 * β₁ - 1 / 2) * Real.exp (-β₁) := by
    rw [← Real.exp_add]; ring_nf
  rw [mkPoissonCoeffA_eq_erf_of_gt α β₁ hΛ,
    Real.lowerIncompleteGamma_half_eq_sqrt_pi_mul_erf (sub_pos.mpr hΛ).le,
    show -(Real.log x + β₁) = -Real.log x + -β₁ by ring, Real.exp_add, Real.exp_neg,
    Real.exp_log hx, hm]; field_simp [hx.ne']

/-- Kummer confluent hypergeometric formula Eq. (45) on all of `(0, ∞)`. -/
theorem mkPoissonCoeffA_eq_confluentHypergeometric (α β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    let Λ := Real.log x + β₁
    mkPoissonCoeffA α β₁ x =
      c₁ α * Real.exp (2 * β₁ - 1 / 2) * Real.exp (-Λ) *
        SpecialFunctions.confluentHypergeometric (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 2 - Λ) := by
  dsimp only
  have hm : Real.exp (β₁ - 1 / 2) = Real.exp (2 * β₁ - 1 / 2) * Real.exp (-β₁) := by
    rw [← Real.exp_add]; ring_nf
  rw [mkPoissonCoeffA_def, Real.gaussianErfFactor_eq_confluentHypergeometric,
    show -(Real.log x + β₁ - 1 / 2) = 1 / 2 - (Real.log x + β₁) by ring,
    show -(Real.log x + β₁) = -Real.log x + -β₁ by ring, Real.exp_add, Real.exp_neg,
    Real.exp_log hx, hm]; field_simp [hx.ne']

/-- Imaginary error-function formula for `ln x + β₁ < 1 / 2`. -/
theorem mkPoissonCoeffA_eq_erfi_of_lt (α β₁ : ℝ) {x : ℝ}
    (hΛ : Real.log x + β₁ < 1 / 2) :
    let Λ := Real.log x + β₁
    mkPoissonCoeffA α β₁ x =
      (Real.sqrt Real.pi * c₁ α / (2 * x)) * (Real.exp (β₁ - 1 / 2) / Real.sqrt (1 / 2 - Λ)) *
        Real.erfi (Real.sqrt (1 / 2 - Λ)) := by
  rw [mkPoissonCoeffA_def, Real.gaussianErfFactor_of_neg (sub_neg.mpr hΛ),
    show -(Real.log x + β₁ - 1 / 2) = 1 / 2 - (Real.log x + β₁) by ring]; ring

/-- One-parameter family Eq. (41) with integration constant `c₀` for `1 / 2 < ln x + β₁`. -/
def mkPoissonCoeffAWithConst (α β₁ c₀ x : ℝ) : ℝ :=
  mkPoissonCoeffA α β₁ x +
    c₀ * Real.exp (-(Real.log x + β₁)) / Real.sqrt (Real.log x + β₁ - 1 / 2)
/-- Definitional formula for `mkPoissonCoeffAWithConst`. -/
theorem mkPoissonCoeffAWithConst_def (α β₁ c₀ x : ℝ) :
    mkPoissonCoeffAWithConst α β₁ c₀ x = mkPoissonCoeffA α β₁ x +
      c₀ * Real.exp (-(Real.log x + β₁)) / Real.sqrt (Real.log x + β₁ - 1 / 2) := by rfl
/-- At `c₀ = 0`, `mkPoissonCoeffAWithConst` reduces to `mkPoissonCoeffA`. -/
@[simp, grind =]
theorem mkPoissonCoeffAWithConst_zero (α β₁ x : ℝ) :
    mkPoissonCoeffAWithConst α β₁ 0 x = mkPoissonCoeffA α β₁ x := by
  simp [mkPoissonCoeffAWithConst_def]

/-- Every member of the `c₀` family solves Eq. (34) on `1 / 2 < ln x + β₁`. -/
theorem ode_mkPoissonCoeffAWithConst (α β₁ c₀ : ℝ) {x : ℝ} (hx : 0 < x)
    (hΛ : 1 / 2 < Real.log x + β₁) :
    x * deriv (mkPoissonCoeffAWithConst α β₁ c₀) x * (Real.log x + β₁ - 1 / 2) +
        (Real.log x + β₁) * mkPoissonCoeffAWithConst α β₁ c₀ x - c₁ α / (2 * x ^ 2) = 0 := by
  let y := Real.log x + β₁ - 1 / 2; have hy : 0 < y := sub_pos.mpr hΛ
  have hsne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hhom : HasDerivAt
      (fun u : ℝ ↦ c₀ * Real.exp (-(Real.log u + β₁)) / Real.sqrt (Real.log u + β₁ - 1 / 2))
      (-c₀ * Real.exp (-(Real.log x + β₁)) * (Real.log x + β₁) / (x * y * Real.sqrt y)) x := by
    have hexp := (((Real.hasDerivAt_log hx.ne').add_const β₁).fun_neg.exp).const_mul c₀
    have hsqrt := (Real.hasDerivAt_sqrt hy.ne').comp x (hasDerivAt_log_shift β₁ (1 / 2) hx.ne')
    refine (hexp.div hsqrt hsne).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [show Real.log x + β₁ - 1 / 2 = y from rfl, Real.sq_sqrt hy.le]
    field_simp [hx.ne', hsne]; rw [Real.sq_sqrt hy.le]; dsimp [y]; ring
  have hA : HasDerivAt (mkPoissonCoeffAWithConst α β₁ c₀) _ x :=
    ((hasDerivAt_mkPoissonCoeffA α β₁ hx).fun_add hhom).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (mkPoissonCoeffAWithConst_def ..).symm)
  have hode := ode_mkPoissonCoeffA α β₁ hx
  rw [(hasDerivAt_mkPoissonCoeffA α β₁ hx).deriv] at hode
  rw [hA.deriv, mkPoissonCoeffAWithConst_def]
  have hlin : x * (-c₀ * Real.exp (-(Real.log x + β₁)) * (Real.log x + β₁) /
        (x * y * Real.sqrt y)) * y +
      (Real.log x + β₁) * (c₀ * Real.exp (-(Real.log x + β₁)) / Real.sqrt y) = 0 := by
    field_simp [hx.ne', hy.ne', hsne]; ring
  dsimp only [y] at hlin; linarith [hode, hlin]

/-- `c₀ = 0` is the unique parameter for which `mkPoissonCoeffAWithConst` admits a finite right
limit at `x = mkCriticalX β₁`. -/
theorem tendsto_mkPoissonCoeffAWithConst_iff (α β₁ c₀ : ℝ) :
    (∃ L : ℝ, Tendsto (mkPoissonCoeffAWithConst α β₁ c₀) (𝓝[>] (mkCriticalX β₁)) (𝓝 L)) ↔
      c₀ = 0 := by
  have hA_lim : Tendsto (mkPoissonCoeffA α β₁) (𝓝[>] (mkCriticalX β₁))
      (𝓝 (mkPoissonCoeffA α β₁ (mkCriticalX β₁))) :=
    ((contDiffOn_mkPoissonCoeffA α β₁).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds (mkCriticalX_pos β₁))).tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · rintro ⟨L, hL⟩; by_contra hc₀
    have hsub : Tendsto (fun x : ℝ ↦
        c₀ * Real.exp (-(Real.log x + β₁)) * (Real.sqrt (Real.log x + β₁ - 1 / 2))⁻¹)
        (𝓝[>] (mkCriticalX β₁)) (𝓝 (L - mkPoissonCoeffA α β₁ (mkCriticalX β₁))) :=
      (hL.sub hA_lim).congr fun _ ↦ by rw [mkPoissonCoeffAWithConst_def, div_eq_mul_inv]; ring
    have hexp_lim : Tendsto (fun x : ℝ ↦ c₀ * Real.exp (-(Real.log x + β₁)))
        (𝓝[>] (mkCriticalX β₁)) (𝓝 (c₀ * Real.exp (-(1 / 2 : ℝ)))) :=
      ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        ((Real.continuousAt_log (mkCriticalX_pos β₁).ne').add
          continuousAt_const).neg)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, Pi.add_apply,
          mkCriticalX_def, Real.log_exp]; ring_nf)
    have hinv_lim : Tendsto (fun x : ℝ ↦ (Real.sqrt (Real.log x + β₁ - 1 / 2))⁻¹)
        (𝓝[>] (mkCriticalX β₁))
        (𝓝 ((c₀ * Real.exp (-(1 / 2 : ℝ)))⁻¹ * (L - mkPoissonCoeffA α β₁ (mkCriticalX β₁)))) :=
      ((hexp_lim.inv₀ (mul_ne_zero hc₀ (Real.exp_pos _).ne')).mul hsub).congr fun x ↦ by
        have hne : c₀ * Real.exp (-(Real.log x + β₁)) ≠ 0 := mul_ne_zero hc₀ (Real.exp_pos _).ne'
        field_simp [hne]
    exact not_tendsto_atTop_of_tendsto_nhds hinv_lim
      (tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_log_criticalX β₁))
  · rintro rfl; exact ⟨_, hA_lim.congr fun _ ↦ (mkPoissonCoeffAWithConst_zero ..).symm⟩

/-- `c₀ = 0` is the unique parameter admitting a continuous extension to `[mkCriticalX β₁, ∞)`. -/
theorem exists_continuousOn_mkPoissonCoeffAWithConst_iff (α β₁ c₀ : ℝ) :
    (∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici (mkCriticalX β₁)) ∧
      Set.EqOn g (mkPoissonCoeffAWithConst α β₁ c₀) (Set.Ioi (mkCriticalX β₁))) ↔ c₀ = 0 :=
  ⟨fun ⟨g, hg, heq⟩ ↦ (tendsto_mkPoissonCoeffAWithConst_iff α β₁ c₀).mp ⟨g (mkCriticalX β₁),
    ((hg (mkCriticalX β₁) Set.self_mem_Ici).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ heq hx)⟩,
   fun h ↦ h ▸ ⟨mkPoissonCoeffA α β₁, (contDiffOn_mkPoissonCoeffA α β₁).continuousOn.mono
    (Set.Ici_subset_Ioi.mpr (mkCriticalX_pos β₁)),
    fun _ _ ↦ (mkPoissonCoeffAWithConst_zero ..).symm⟩⟩

end PoissonCoeffA

/-! ### The Moffatt--Kimura Poisson bracket -/

section MKPoissonBracket

/-- Explicit smooth vector field Eq. (35) generating the MK noncanonical Poisson bracket. -/
def mkPoissonV (α β₁ : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  mkGeneralVSmooth α β₁
    (mkAnsatzV₂Smooth (mkPoissonCoeffA α β₁) (contDiffOn_mkPoissonCoeffA α β₁))
/-- Definitional formula for `mkPoissonV`. -/
theorem mkPoissonV_def (α β₁ : ℝ) :
    ⇑(mkPoissonV α β₁) = fun z : mkPhaseOpen ↦
      let δ := (z : EuclideanSpace ℝ (Fin 3)) 0; let s := (z : EuclideanSpace ℝ (Fin 3)) 1
      let κ := (z : EuclideanSpace ℝ (Fin 3)) 2; let A := mkPoissonCoeffA α β₁ (s / δ)
      ![-c₁ α * κ * δ ^ 2 / s - 2 * κ * mkLambda β₁ δ s * s * A,
        κ * δ * A, -(c₂ α / 2) * κ * δ ^ 3] := by
  ext z i; have hδ := ((mem_mkPhaseOpen_iff _).mp z.2).1.ne'
  rw [mkPoissonV, mkGeneralVSmooth_apply, mkAnsatzV₂Smooth_apply]
  fin_cases i
  · dsimp only [Matrix.cons_val_zero]; field_simp [hδ]
  · rfl
  · rfl
/-- Pointwise evaluation formula for `mkPoissonV`. -/
@[simp, grind =]
theorem mkPoissonV_apply (α β₁ : ℝ) (z : mkPhaseOpen) :
    mkPoissonV α β₁ z =
      let δ := (z : EuclideanSpace ℝ (Fin 3)) 0; let s := (z : EuclideanSpace ℝ (Fin 3)) 1
      let κ := (z : EuclideanSpace ℝ (Fin 3)) 2; let A := mkPoissonCoeffA α β₁ (s / δ)
      ![-c₁ α * κ * δ ^ 2 / s - 2 * κ * mkLambda β₁ δ s * s * A,
        κ * δ * A, -(c₂ α / 2) * κ * δ ^ 3] := congrFun (mkPoissonV_def α β₁) z

/-- The Moffatt--Kimura noncanonical Poisson bracket `{f, g} = V · (∇f × ∇g)` on `mkPhaseOpen`. -/
def mkPoissonBracket (α β₁ : ℝ) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  EuclideanSpace.crossBracket mkPhaseOpen (mkPoissonV α β₁)
/-- Definitional formula for `mkPoissonBracket`. -/
theorem mkPoissonBracket_def (α β₁ : ℝ) :
    mkPoissonBracket α β₁ = EuclideanSpace.crossBracket mkPhaseOpen (mkPoissonV α β₁) := by rfl
/-- Pointwise evaluation formula for `mkPoissonBracket`. -/
@[simp, grind =]
theorem mkPoissonBracket_apply (α β₁ : ℝ)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯) (z : mkPhaseOpen) :
    mkPoissonBracket α β₁ f g z = mkPoissonV α β₁ z ⬝ᵥ
      (EuclideanSpace.opensGrad mkPhaseOpen f z ⨯₃ EuclideanSpace.opensGrad mkPhaseOpen g z) := by
  rw [mkPoissonBracket_def, EuclideanSpace.crossBracket_apply]

/-- **Jacobi identity**: `mkPoissonBracket α β₁` is a Poisson bracket on `C^∞(mkPhaseOpen)`. -/
theorem isPoissonBracket_mkPoissonBracket (α β₁ : ℝ) :
    (mkPoissonBracket α β₁).IsPoissonBracket := by
  rw [mkPoissonBracket_def, EuclideanSpace.isPoissonBracket_crossBracket_iff]
  intro z; have hz := (mem_mkPhaseOpen_iff _).mp z.2; have hxd := div_pos hz.2 hz.1
  have hAd := ((contDiffOn_mkPoissonCoeffA α β₁).differentiableOn (by simp) _
    hxd).differentiableAt (isOpen_Ioi.mem_nhds hxd)
  have hjac := mkJacobi_ansatz_eq α β₁
    (mkAnsatzV₂Smooth (mkPoissonCoeffA α β₁) (contDiffOn_mkPoissonCoeffA α β₁))
    (fun _ ↦ rfl) hAd (z := z)
  dsimp only at hjac
  change (mkPoissonV α β₁) z ⬝ᵥ EuclideanSpace.curlVec mkPhaseOpen (mkPoissonV α β₁) z = 0
  rw [mkPoissonV, hjac, mkLambda_def, ode_mkPoissonCoeffA α β₁ hxd, mul_zero]

private lemma crossBracketMatrix_mkPoissonV_mulVec_grad (α β₁ : ℝ) (z : mkPhaseOpen) :
    EuclideanSpace.crossBracketMatrix (mkPoissonV α β₁ z) *ᵥ
        EuclideanSpace.opensGrad mkPhaseOpen (mkHamiltonianSmooth β₁) z =
      mkVectorField α β₁ z := by
  have hz := (mem_mkPhaseOpen_iff _).mp z.2
  have hV : mkPoissonV α β₁ z = mkGeneralV α β₁
      (fun δ s κ ↦ κ * δ * mkPoissonCoeffA α β₁ (s / δ)) (z : EuclideanSpace ℝ (Fin 3)) := by
    ext j; fin_cases j <;> simp [mkPoissonV_apply, mkGeneralV_apply]; field_simp [hz.1.ne']
  rw [opensGrad_mkHamiltonianSmooth, hV,
    crossBracketMatrix_mulVec_mkHamiltonian_grad α β₁ _ hz.1.ne' hz.2.ne', mkVectorField_apply]

/-- Coordinate Hamilton equations Eq. (13): `{z_i, H} = mkVectorField α β₁ z i`. -/
theorem mkPoissonBracket_coord_mkHamiltonianSmooth (α β₁ : ℝ) (i : Fin 3) (z : mkPhaseOpen) :
    mkPoissonBracket α β₁ (mkCoord i) (mkHamiltonianSmooth β₁) z = mkVectorField α β₁ z i := by
  rw [mkPoissonBracket_apply, EuclideanSpace.crossBracket_skewMat_mulVec, opensGrad_mkCoord,
    crossBracketMatrix_mkPoissonV_mulVec_grad]
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]

/-- `-(isPoissonBracket_mkPoissonBracket α β₁).hamiltonianVectorField` of `mkHamiltonianSmooth β₁`
matches `mkVectorField α β₁`. -/
theorem neg_hamiltonianVectorField_mkHamiltonianSmooth (α β₁ : ℝ) (z : mkPhaseOpen) (i : Fin 3) :
    EuclideanSpace.equiv (Fin 3) ℝ
        (-((isPoissonBracket_mkPoissonBracket α β₁).hamiltonianVectorField
          (mkHamiltonianSmooth β₁) z)) i = mkVectorField α β₁ z i := by
  have hB : (EuclideanSpace.crossBracket mkPhaseOpen (mkPoissonV α β₁)).IsPoissonBracket :=
    isPoissonBracket_mkPoissonBracket α β₁
  let w : EuclideanSpace ℝ (Fin 3) := hB.hamiltonianVectorField (mkHamiltonianSmooth β₁) z
  have hwf := EuclideanSpace.hamiltonianVectorField_crossBracket_coord_skewMat
    hB (mkHamiltonianSmooth β₁) z i
  rw [crossBracketMatrix_mkPoissonV_mulVec_grad] at hwf
  change EuclideanSpace.equiv (Fin 3) ℝ (-w) i = _; rw [map_neg, Pi.neg_apply, hwf, neg_neg]

/-- In the `df(X_H) = B H f = -{f, H}` convention, `X_{-H}` recovers `mkVectorField α β₁`. -/
theorem hamiltonianVectorField_neg_mkHamiltonianSmooth (α β₁ : ℝ) (z : mkPhaseOpen) (i : Fin 3) :
    EuclideanSpace.equiv (Fin 3) ℝ
        ((isPoissonBracket_mkPoissonBracket α β₁).hamiltonianVectorField
          (-mkHamiltonianSmooth β₁) z) i = mkVectorField α β₁ z i := by
  simpa only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply] using
    neg_hamiltonianVectorField_mkHamiltonianSmooth α β₁ z i

/-- Whenever `c₂ α ≠ 0` and `κ ≠ 0`, the characteristic distribution of `mkPoissonBracket α β₁`
has rank `2`. -/
theorem finrank_characteristicDist_mkPoissonBracket {α β₁ : ℝ} {z : mkPhaseOpen}
    (hc₂ : c₂ α ≠ 0) (hκ : (z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0) :
    Module.finrank ℝ ((isPoissonBracket_mkPoissonBracket α β₁).characteristicDist z) = 2 := by
  refine EuclideanSpace.finrank_characteristicDist_crossBracket_eq_two
    (isPoissonBracket_mkPoissonBracket α β₁) fun hv ↦ ?_
  have h2 := congrFun hv 2
  simp only [mkPoissonV_apply, Matrix.cons_val_two, Pi.zero_apply] at h2
  have hδ := ((mem_mkPhaseOpen_iff _).mp z.2).1.ne'
  rcases mul_eq_zero.mp h2 with h1 | h3
  · rcases mul_eq_zero.mp h1 with hc | hk
    · exact hc₂ (by linarith)
    · exact hκ hk
  · exact absurd h3 (pow_ne_zero 3 hδ)

end MKPoissonBracket

/-! ### The Casimir invariant and permissible range -/

section Casimir

/-- Casimir profile function `\lambda(x) = -2 * A(x) * x * (Λ - 1 / 2) - c₁ / x`. -/
def mkCasimirLambda (α β₁ x : ℝ) : ℝ :=
  -2 * mkPoissonCoeffA α β₁ x * x * (Real.log x + β₁ - 1 / 2) - c₁ α / x
/-- Definitional formula for `mkCasimirLambda`. -/
theorem mkCasimirLambda_def (α β₁ x : ℝ) : mkCasimirLambda α β₁ x =
    -2 * mkPoissonCoeffA α β₁ x * x * (Real.log x + β₁ - 1 / 2) - c₁ α / x := by rfl

/-- The Moffatt--Kimura Casimir invariant `C(δ, s, κ) = (c₂ / 2) * κ + λ(s / δ) / δ`. -/
def mkCasimir (α β₁ δ s κ : ℝ) : ℝ := c₂ α / 2 * κ + mkCasimirLambda α β₁ (s / δ) / δ
/-- Definitional formula for `mkCasimir`. -/
theorem mkCasimir_def (α β₁ δ s κ : ℝ) :
    mkCasimir α β₁ δ s κ = c₂ α / 2 * κ + mkCasimirLambda α β₁ (s / δ) / δ := by rfl

/-- `mkCasimirLambda α β₁` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_mkCasimirLambda (α β₁ : ℝ) :
    ContDiffOn ℝ ∞ (mkCasimirLambda α β₁) (Set.Ioi 0) :=
  ((((contDiffOn_const.mul (contDiffOn_mkPoissonCoeffA α β₁)).mul contDiffOn_id).mul
    (contDiffOn_log_shift β₁ (1 / 2))).sub
    (contDiffOn_const.div contDiffOn_id fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')).congr fun _ _ ↦ rfl

/-- Differential equation Eq. (53): `λ'(x) = -A(x)` for `0 < x`. -/
theorem hasDerivAt_mkCasimirLambda (α β₁ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mkCasimirLambda α β₁) (-mkPoissonCoeffA α β₁ x) x := by
  let y := Real.log x + β₁ - 1 / 2
  have hprod := (((hasDerivAt_log_shift β₁ (1 / 2) hx.ne').const_mul
    (-2 * c₁ α * Real.exp (β₁ - 1 / 2))).fun_mul (hasDerivAt_erfFactor_log β₁ hx.ne')).fun_sub
    ((hasDerivAt_inv hx.ne').const_mul (c₁ α))
  have hev : (fun u ↦ -2 * c₁ α * Real.exp (β₁ - 1 / 2) * (Real.log u + β₁ - 1 / 2) *
        Real.gaussianErfFactor (Real.log u + β₁ - 1 / 2) - c₁ α * u⁻¹) =ᶠ[𝓝 x]
      mkCasimirLambda α β₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
    rw [mkCasimirLambda_def, mkPoissonCoeffA_def]; field_simp [(Set.mem_Ioi.mp hu).ne']
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  set e := Real.exp (β₁ - 1 / 2); have hode := Real.ode_gaussianErfFactor y
  have hexp : e * Real.exp (-y) * x = 1 := by
    dsimp [e, y]; rw [exp_sub_half_mul_neg_exp β₁ hx, inv_mul_cancel₀ hx.ne']
  rw [mkPoissonCoeffA_def]
  change -2 * c₁ α * e * x⁻¹ * Real.gaussianErfFactor y + -2 * c₁ α * e * y *
      (deriv Real.gaussianErfFactor y * x⁻¹) - c₁ α * -(x ^ 2)⁻¹ =
    -(c₁ α * e / x * Real.gaussianErfFactor y)
  field_simp [hx.ne']
  linear_combination -2 * c₁ α * e * x * hode - c₁ α * hexp

/-- Smooth Casimir function `C : mkPhaseOpen → ℝ`. -/
def mkCasimirSmooth (α β₁ : ℝ) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), mkPhaseOpen; ℝ⟯ :=
  mkSmoothReal (fun w ↦ mkCasimir α β₁ (w 0) (w 1) (w 2)) fun z₀ ↦ by
    have hz := (mem_mkPhaseOpen_iff _).mp z₀.2
    exact ((contDiffAt_const.mul (contDiffAt_eucProj 2 z₀)).add
      ((contDiffAt_comp_ratio (contDiffOn_mkCasimirLambda α β₁) z₀).div
        (contDiffAt_eucProj 0 z₀) hz.1.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ mkCasimir_def α β₁ (w 0) (w 1) (w 2))
/-- Definitional formula for `mkCasimirSmooth`. -/
theorem mkCasimirSmooth_def (α β₁ : ℝ) : ⇑(mkCasimirSmooth α β₁) = fun z : mkPhaseOpen ↦
    mkCasimir α β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0)
      ((z : EuclideanSpace ℝ (Fin 3)) 1) ((z : EuclideanSpace ℝ (Fin 3)) 2) := by rfl
/-- Pointwise evaluation formula for `mkCasimirSmooth`. -/
@[simp, grind =]
theorem mkCasimirSmooth_apply (α β₁ : ℝ) (z : mkPhaseOpen) : mkCasimirSmooth α β₁ z =
    mkCasimir α β₁ ((z : EuclideanSpace ℝ (Fin 3)) 0)
      ((z : EuclideanSpace ℝ (Fin 3)) 1) ((z : EuclideanSpace ℝ (Fin 3)) 2) := by rfl

/-- Coordinate gradient of `mkCasimirSmooth` on `mkPhaseOpen`. -/
theorem opensGrad_mkCasimirSmooth (α β₁ : ℝ) (z : mkPhaseOpen) :
    EuclideanSpace.opensGrad mkPhaseOpen (mkCasimirSmooth α β₁) z =
      let δ := (z : EuclideanSpace ℝ (Fin 3)) 0; let s := (z : EuclideanSpace ℝ (Fin 3)) 1
      let x := s / δ
      ![-mkCasimirLambda α β₁ x / δ ^ 2 + s / δ ^ 3 * mkPoissonCoeffA α β₁ x,
        -mkPoissonCoeffA α β₁ x / δ ^ 2, c₂ α / 2] := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let w₀ : EuclideanSpace ℝ (Fin 3) := z; have hz := (mem_mkPhaseOpen_iff _).mp z.2
  have hinv0 := (hasDerivAt_inv (x := p0 w₀) hz.1.ne').comp_hasFDerivAt w₀
    (p0.hasFDerivAt (x := w₀))
  have hlam := hasFDerivAt_comp_ratio z (hasDerivAt_mkCasimirLambda α β₁ (div_pos hz.2 hz.1))
  have htot := ((p2.hasFDerivAt (x := w₀)).const_mul (c₂ α / 2)).add (hlam.mul hinv0)
  ext i
  rw [EuclideanSpace.opensGrad_apply, opensPartialDeriv_eq_of_hasFDerivAt htot
    (fun w ↦ by simp only [mkCasimirSmooth_apply, mkCasimir_def, p0, p2,
      EuclideanSpace.coe_proj, div_eq_mul_inv, Pi.add_apply, Pi.mul_apply,
      Function.comp_apply]) i]
  fin_cases i <;> simp [p0, p2, w₀, EuclideanSpace.basisFun_apply] <;> field_simp [hz.1.ne']

/-- Error-function formula Eq. (55) for `mkCasimirLambda` when `1 / 2 < ln x + β₁`. -/
theorem mkCasimirLambda_eq_erf (α β₁ : ℝ) {x : ℝ} (hx : 0 < x)
    (hΛ : 1 / 2 < Real.log x + β₁) :
    let Λ := Real.log x + β₁
    mkCasimirLambda α β₁ x =
      -Real.sqrt Real.pi * c₁ α * Real.exp (β₁ - 1 / 2) *
          Real.sqrt (Λ - 1 / 2) * TauCeti.Real.erf (Real.sqrt (Λ - 1 / 2)) - c₁ α / x := by
  have hu := sub_pos.mpr hΛ
  rw [mkCasimirLambda_def, mkPoissonCoeffA_eq_erf_of_gt α β₁ hΛ]; dsimp only
  set r := Real.sqrt (Real.log x + β₁ - 1 / 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsq : Real.log x + β₁ - 1 / 2 = r ^ 2 := (Real.sq_sqrt hu.le).symm
  rw [hsq]; field_simp [hx.ne', hr]

/-- Imaginary error-function formula for `mkCasimirLambda` when `ln x + β₁ < 1 / 2`. -/
theorem mkCasimirLambda_eq_erfi (α β₁ : ℝ) {x : ℝ} (hx : 0 < x)
    (hΛ : Real.log x + β₁ < 1 / 2) :
    let Λ := Real.log x + β₁
    mkCasimirLambda α β₁ x =
      Real.sqrt Real.pi * c₁ α * Real.exp (β₁ - 1 / 2) *
          Real.sqrt (1 / 2 - Λ) * Real.erfi (Real.sqrt (1 / 2 - Λ)) - c₁ α / x := by
  have hu := sub_pos.mpr hΛ
  rw [mkCasimirLambda_def, mkPoissonCoeffA_eq_erfi_of_lt α β₁ hΛ]; dsimp only
  set r := Real.sqrt (1 / 2 - (Real.log x + β₁))
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsq : Real.log x + β₁ - 1 / 2 = -(r ^ 2) := by linarith [Real.sq_sqrt hu.le]
  rw [hsq]; field_simp [hx.ne', hr]

/-- Error-function formula Eq. (56) for `mkCasimir` when `1 / 2 < mkLambda β₁ δ s`. -/
theorem mkCasimir_eq_erf (α β₁ : ℝ) {δ s : ℝ} (κ : ℝ) (hδ : 0 < δ) (hs : 0 < s)
    (hΛ : 1 / 2 < mkLambda β₁ δ s) :
    let Λ := mkLambda β₁ δ s
    mkCasimir α β₁ δ s κ =
      c₂ α / 2 * κ - Real.sqrt Real.pi * c₁ α * Real.exp (β₁ - 1 / 2) / δ *
          Real.sqrt (Λ - 1 / 2) * TauCeti.Real.erf (Real.sqrt (Λ - 1 / 2)) - c₁ α / s := by
  rw [mkLambda_def] at hΛ ⊢
  rw [mkCasimir_def, mkCasimirLambda_eq_erf α β₁ (div_pos hs hδ) hΛ]
  field_simp [hδ.ne', hs.ne']; ring

/-- **Casimir membership**: `mkCasimirSmooth α β₁` lies in the Poisson center of
`mkPoissonBracket α β₁`. -/
theorem mkCasimirSmooth_mem_poissonCenter (α β₁ : ℝ) :
    mkCasimirSmooth α β₁ ∈ (isPoissonBracket_mkPoissonBracket α β₁).poissonCenter := by
  have hB : (EuclideanSpace.crossBracket mkPhaseOpen (mkPoissonV α β₁)).IsPoissonBracket :=
    isPoissonBracket_mkPoissonBracket α β₁
  refine (EuclideanSpace.mem_poissonCenter_crossBracket_iff hB (mkCasimirSmooth α β₁)).mpr
    fun z ↦ ?_
  have hz := (mem_mkPhaseOpen_iff _).mp z.2
  rw [opensGrad_mkCasimirSmooth, mkPoissonV_apply]
  ext i; fin_cases i <;> simp [cross_apply, mkCasimirLambda_def, mkLambda_def] <;>
    field_simp [hz.1.ne', hz.2.ne'] <;> ring

private lemma eq_const_of_deriv_zero {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    f t = f t₀ := by
  simpa [sub_eq_zero] using hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ ↦ by norm_num) ht₀ ht

/-- Differential conservation of `mkCasimir` along an inviscid MK solution. -/
theorem IsMKSolution.hasDerivWithinAt_mkCasimir {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsMKSolution α β₁ δ s κ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ mkCasimir α β₁ (δ u) (s u) (κ u)) 0 I t := by
  have hδ := hsol.delta_pos ht; have hs := hsol.s_pos ht
  have hlam : HasDerivWithinAt (fun u ↦ mkCasimirLambda α β₁ (s u / δ u))
      (-mkPoissonCoeffA α β₁ (s t / δ t) *
        (-(c₂ α * κ t / δ t) * (mkLambda β₁ (δ t) (s t) - 1 / 2))) I t :=
    ((hasDerivAt_mkCasimirLambda α β₁ (div_pos hs hδ)).comp_hasDerivWithinAt t
      (hsol.hasDerivWithinAt_ratio ht)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  refine ((((hsol.hasDerivWithinAt_kappa ht).const_mul (c₂ α / 2)).add
    (hlam.div (hsol.hasDerivWithinAt_delta ht) hδ.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv ?_
  rw [mkCasimirLambda_def, mkLambda_def]; field_simp [hδ.ne', hs.ne']; ring

/-- Constancy of the MK Casimir invariant along any inviscid MK solution on a convex set `I`. -/
theorem IsMKSolution.mkCasimir_eq_const {α β₁ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsMKSolution α β₁ δ s κ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) :
    mkCasimir α β₁ (δ t) (s t) (κ t) = mkCasimir α β₁ (δ t₀) (s t₀) (κ t₀) :=
  eq_const_of_deriv_zero hI (fun _ hu ↦ hsol.hasDerivWithinAt_mkCasimir hu) ht₀ ht

/-- Auxiliary positive function `F(y) = 1 + 2 * (y - 1 / 2) * exp(y - 1 / 2) * φ(y - 1 / 2)`. -/
def mkF (y : ℝ) : ℝ :=
  1 + 2 * (y - 1 / 2) * Real.exp (y - 1 / 2) * Real.gaussianErfFactor (y - 1 / 2)
/-- Definitional formula for `mkF`. -/
theorem mkF_def (y : ℝ) :
    mkF y = 1 + 2 * (y - 1 / 2) * Real.exp (y - 1 / 2) *
      Real.gaussianErfFactor (y - 1 / 2) := by rfl

/-- Error-function form Eq. (58) of `mkF` when `1 / 2 < y`. -/
theorem mkF_eq_erf {y : ℝ} (hy : 1 / 2 < y) :
    mkF y = Real.sqrt Real.pi * Real.exp (y - 1 / 2) * Real.sqrt (y - 1 / 2) *
      TauCeti.Real.erf (Real.sqrt (y - 1 / 2)) + 1 := by
  have hu := sub_pos.mpr hy; rw [mkF_def, Real.gaussianErfFactor_of_pos hu]
  set r := Real.sqrt (y - 1 / 2); have hr : r ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  rw [show y - 1 / 2 = r ^ 2 from (Real.sq_sqrt hu.le).symm]; field_simp [hr]; ring

/-- Monotonicity of `A / c₁` on `(0, ∞)` (cf. `fig:Alambda`). -/
theorem strictAntiOn_mkPoissonCoeffA_div_c₁ {α : ℝ} (hα : 0 < c₁ α) (β₁ : ℝ) :
    StrictAntiOn (fun x ↦ mkPoissonCoeffA α β₁ x / c₁ α) (Set.Ioi 0) := by
  intro a ha b hb hab; have ha0 := Set.mem_Ioi.mp ha
  have heq (x : ℝ) : mkPoissonCoeffA α β₁ x / c₁ α =
      (Real.exp (β₁ - 1 / 2) / x) * Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2) := by
    rw [mkPoissonCoeffA_def]; field_simp [hα.ne']
  dsimp only; rw [heq a, heq b]
  exact mul_lt_mul' (div_lt_div_of_pos_left (Real.exp_pos _) ha0 hab).le
    (Real.strictAnti_gaussianErfFactor (by linarith [Real.log_lt_log ha0 hab]))
    (Real.gaussianErfFactor_pos _).le (div_pos (Real.exp_pos _) ha0)

/-- Monotonicity of `λ / c₁` on `(0, ∞)` (cf. `fig:Alambda`). -/
theorem strictAntiOn_mkCasimirLambda_div_c₁ {α : ℝ} (hα : 0 < c₁ α) (β₁ : ℝ) :
    StrictAntiOn (fun x ↦ mkCasimirLambda α β₁ x / c₁ α) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    ((contDiffOn_mkCasimirLambda α β₁).continuousOn.div_const _) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; have hx0 := Set.mem_Ioi.mp hx
  have hd : HasDerivAt (fun u ↦ mkCasimirLambda α β₁ u / c₁ α)
      (-mkPoissonCoeffA α β₁ x / c₁ α) x := by
    simpa only [neg_div] using (hasDerivAt_mkCasimirLambda α β₁ hx0).div_const (c₁ α)
  rw [hd.deriv, mkPoissonCoeffA_def, show -(c₁ α * Real.exp (β₁ - 1 / 2) / x *
      Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2)) / c₁ α =
    -(Real.exp (β₁ - 1 / 2) / x * Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2)) by
      field_simp [hα.ne'], neg_lt_zero]
  exact mul_pos (div_pos (Real.exp_pos _) hx0) (Real.gaussianErfFactor_pos _)

/-- Repaired Eq. (57) identity: `(s / c₁) C - (c₂ / (2 c₁)) κ s = -mkF Λ`. -/
theorem mkCasimir_range_eq_neg_mkF {α β₁ δ s : ℝ} (κ : ℝ) (hc₁ : c₁ α ≠ 0) (hδ : 0 < δ)
    (hs : 0 < s) :
    (s / c₁ α) * mkCasimir α β₁ δ s κ - (c₂ α / (2 * c₁ α)) * κ * s = -mkF (mkLambda β₁ δ s) := by
  have hexp : Real.exp (Real.log (s / δ) + β₁ - 1 / 2) = s / δ * Real.exp (β₁ - 1 / 2) := by
    rw [show Real.log (s / δ) + β₁ - 1 / 2 = Real.log (s / δ) + (β₁ - 1 / 2) by ring,
      Real.exp_add, Real.exp_log (div_pos hs hδ)]
  rw [mkCasimir_def, mkCasimirLambda_def, mkPoissonCoeffA_def, mkF_def, mkLambda_def, hexp]
  field_simp [hc₁, hδ.ne', hs.ne']; ring

/-- `mkF` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_mkF : StrictMonoOn mkF (Set.Ici 0) := fun _ ha _ hb hab ↦ by
  simpa only [mkF_def] using Real.strictMonoOn_one_add_two_mul_exp_mul_gaussianErfFactor
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ha]))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hb])) (by linarith)

/-- `mkF y` is strictly positive for all `0 ≤ y`. -/
theorem mkF_pos_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 < mkF y :=
  Real.one_add_two_mul_exp_mul_gaussianErfFactor_pos (by linarith)

/-- Permissible Casimir inequality Eq. (59): `C < (c₂ / 2) κ` when `0 < α < π / 2`,
`0 ≤ β₁`, and `0 < δ < s`. -/
theorem mkCasimir_lt_half_c₂_mul_kappa {α β₁ δ s : ℝ} (hα : 0 < α ∧ α < Real.pi / 2)
    (hβ : 0 ≤ β₁) (hδ : 0 < δ) (hδs : δ < s) (κ : ℝ) :
    mkCasimir α β₁ δ s κ < c₂ α / 2 * κ := by
  have hs := hδ.trans hδs; have hc₁ := c₁_pos hα
  have hF := mkF_pos_of_nonneg (mkLambda_pos_log hβ hδ hδs).le
  have hrel := mkCasimir_range_eq_neg_mkF (α := α) (β₁ := β₁) κ hc₁.ne' hδ hs
  have hprod : (s / c₁ α) * (mkCasimir α β₁ δ s κ - c₂ α / 2 * κ) < 0 := by
    rw [show (s / c₁ α) * (mkCasimir α β₁ δ s κ - c₂ α / 2 * κ) =
      (s / c₁ α) * mkCasimir α β₁ δ s κ - (c₂ α / (2 * c₁ α)) * κ * s by ring, hrel]; linarith
  linarith [neg_of_mul_neg_right hprod (div_pos hs hc₁).le]

end Casimir

/-! ### Geometrical solution, frozen-`κ` system, `K[x]`, and `c₀`-shift -/

section GeometricSolution

/-- Explicit level-set branch `s(δ) = δ * exp(δ^2 h - β₁ + 1 / 2)` solving `H(δ, s(δ)) = h`. -/
theorem mkHamiltonian_levelSet_curve (β₁ h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let s := δ * Real.exp (δ ^ 2 * h - β₁ + 1 / 2)
    0 < s ∧ mkHamiltonian β₁ δ s = h :=
  ⟨mul_pos hδ (Real.exp_pos _), (mkHamiltonian_eq_iff hδ (mul_pos hδ (Real.exp_pos _))).mpr rfl⟩

/-- Tangential approach at `δ → 0⁺`: along any level set `mkHamiltonian β₁ δ (s δ) = h`,
`s δ / δ → mkCriticalX β₁` and `s δ → 0`. -/
theorem mkHamiltonian_levelSet_tendsto_criticalX {β₁ h : ℝ} {s : ℝ → ℝ}
    (hs : ∀ᶠ δ in 𝓝[>] 0, 0 < s δ ∧ mkHamiltonian β₁ δ (s δ) = h) :
    Tendsto (fun δ ↦ s δ / δ) (𝓝[>] 0) (𝓝 (mkCriticalX β₁)) ∧ Tendsto s (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun δ ↦ s δ / δ) =ᶠ[𝓝[>] 0] fun δ ↦ Real.exp (δ ^ 2 * h - β₁ + 1 / 2) := by
    filter_upwards [hs, self_mem_nhdsWithin] with δ hδs hδ
    rw [(mkHamiltonian_eq_iff (Set.mem_Ioi.mp hδ) hδs.1).mp hδs.2,
      mul_div_cancel_left₀ _ (Set.mem_Ioi.mp hδ).ne']
  have hcont : ContinuousAt (fun δ : ℝ ↦ Real.exp (δ ^ 2 * h - β₁ + 1 / 2)) 0 := by fun_prop
  have hlim : Tendsto (fun δ ↦ s δ / δ) (𝓝[>] 0) (𝓝 (mkCriticalX β₁)) :=
    Filter.Tendsto.congr' hev.symm ((hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp [mkCriticalX_def]; ring))
  have hzero : Tendsto (fun δ ↦ δ * (s δ / δ)) (𝓝[>] 0) (𝓝 0) :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hlim).trans_eq (by simp)
  refine ⟨hlim, hzero.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact mul_div_cancel₀ (s δ) (Set.mem_Ioi.mp hδ).ne'

/-- Frozen-`κ` approximation Eqs. (60)–(61) for nearly parallel vortices. -/
def IsFrozenKappaMKSolution (α β₁ κ₀ : ℝ) (δ s : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, 0 < δ t ∧ 0 < s t ∧ HasDerivWithinAt δ (-(c₂ α / 2) * (κ₀ * δ t / s t)) I t ∧
    HasDerivWithinAt s (-c₂ α * κ₀ * mkLambda β₁ (δ t) (s t)) I t
/-- Definitional expansion of `IsFrozenKappaMKSolution`. -/
theorem isFrozenKappaMKSolution_def :
    IsFrozenKappaMKSolution = fun α β₁ κ₀ δ s I ↦ ∀ t ∈ I, 0 < δ t ∧ 0 < s t ∧
      HasDerivWithinAt δ (-(c₂ α / 2) * (κ₀ * δ t / s t)) I t ∧
      HasDerivWithinAt s (-c₂ α * κ₀ * mkLambda β₁ (δ t) (s t)) I t := by rfl
/-- Pointwise characterization of `IsFrozenKappaMKSolution`. -/
@[simp, grind =]
theorem isFrozenKappaMKSolution_iff (α β₁ κ₀ : ℝ) (δ s : ℝ → ℝ) (I : Set ℝ) :
    IsFrozenKappaMKSolution α β₁ κ₀ δ s I ↔ ∀ t ∈ I, 0 < δ t ∧ 0 < s t ∧
      HasDerivWithinAt δ (-(c₂ α / 2) * (κ₀ * δ t / s t)) I t ∧
      HasDerivWithinAt s (-c₂ α * κ₀ * mkLambda β₁ (δ t) (s t)) I t := by rfl

/-- Differential conservation of `mkHamiltonian` under the frozen-`κ` dynamics. -/
theorem IsFrozenKappaMKSolution.hasDerivWithinAt_mkHamiltonian {α β₁ κ₀ : ℝ} {δ s : ℝ → ℝ}
    {I : Set ℝ} (hsol : IsFrozenKappaMKSolution α β₁ κ₀ δ s I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ mkHamiltonian β₁ (δ u) (s u)) 0 I t := by
  obtain ⟨hδ, hs, hdδ, hds⟩ := (isFrozenKappaMKSolution_iff α β₁ κ₀ δ s I).mp hsol t ht
  have hratio : HasDerivWithinAt (fun u ↦ s u / δ u)
      (-(c₂ α * κ₀ / δ t) * (mkLambda β₁ (δ t) (s t) - 1 / 2)) I t :=
    (hds.div hdδ hδ.ne').congr_deriv (by field_simp [hδ.ne', hs.ne']; ring)
  have hnum : HasDerivWithinAt (fun u ↦ mkLambda β₁ (δ u) (s u) - 1 / 2)
      ((-(c₂ α * κ₀ / δ t) * (mkLambda β₁ (δ t) (s t) - 1 / 2)) / (s t / δ t)) I t := by
    simpa only [mkLambda_def] using ((hratio.log (div_pos hs hδ).ne').add_const β₁).sub_const _
  have hden : HasDerivWithinAt (fun u ↦ δ u ^ 2)
      (2 * δ t * (-(c₂ α / 2) * (κ₀ * δ t / s t))) I t := by
    simpa only [Nat.cast_ofNat, pow_one] using (hdδ.fun_pow 2).congr_deriv (by ring)
  refine ((hnum.div hden (sq_pos_of_pos hδ).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ mkHamiltonian_def β₁ (δ u) (s u))
    (mkHamiltonian_def β₁ (δ t) (s t))).congr_deriv (by field_simp [hδ.ne', hs.ne']; ring)

/-- Constancy of `mkHamiltonian` under the frozen-`κ` dynamics on any convex set `I`. -/
theorem IsFrozenKappaMKSolution.mkHamiltonian_eq_const {α β₁ κ₀ : ℝ} {δ s : ℝ → ℝ}
    {I : Set ℝ} (hI : Convex ℝ I) (hsol : IsFrozenKappaMKSolution α β₁ κ₀ δ s I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    mkHamiltonian β₁ (δ t) (s t) = mkHamiltonian β₁ (δ t₀) (s t₀) :=
  eq_const_of_deriv_zero hI (fun _ hu ↦ hsol.hasDerivWithinAt_mkHamiltonian hu) ht₀ ht

private def expAltSum (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (-u) ^ j / (j.factorial : ℝ)

private lemma hasDerivAt_expAltSum_succ (m : ℕ) (u : ℝ) :
    HasDerivAt (expAltSum (m + 1)) (-expAltSum m u) u := by
  induction m with
  | zero =>
    simpa [expAltSum] using (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [expAltSum])
  | succ k ih =>
    have hterm : HasDerivAt (fun v : ℝ ↦ (-v) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-u) ^ k / (k.factorial : ℝ))) u := by
      refine (((hasDerivAt_neg u).pow (k + 1)).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    rw [show expAltSum (k + 2) = fun v ↦ expAltSum (k + 1) v +
        (-v) ^ (k + 1) / ((k + 1).factorial : ℝ) from funext fun _ ↦ Finset.sum_range_succ _ _]
    refine (ih.fun_add hterm).congr_deriv ?_; simp [expAltSum, Finset.sum_range_succ]; ring

private lemma exp_neg_sub_expAltSum_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ m * (Real.exp (-u) - expAltSum m u) := by
  induction m generalizing u with
  | zero => simp [expAltSum, Real.exp_nonneg]
  | succ m ih =>
    let f : ℝ → ℝ := fun v ↦ (-1 : ℝ) ^ (m + 1) * (Real.exp (-v) - expAltSum (m + 1) v)
    have hf0 : f 0 = 0 := by simp [f, expAltSum, Finset.sum_range_succ']
    have hd (t : ℝ) : HasDerivAt f ((-1 : ℝ) ^ m * (Real.exp (-t) - expAltSum m t)) t := by
      have he : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-t)) t :=
        ((hasDerivAt_neg t).exp.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      refine ((he.fun_sub (hasDerivAt_expAltSum_succ m t)).const_mul _).congr_deriv ?_
      rw [pow_succ]; ring
    have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hd t).deriv]; exact ih (Set.mem_Ioi.mp ht).le
    linarith [hmono Set.self_mem_Ici (Set.mem_Ici.mpr hu) hu]

private lemma gaussianErfFactor_alt_bound (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (-1 : ℝ) ^ m * (Real.gaussianErfFactor y -
      ∑ j ∈ Finset.range m, (-y) ^ j / ((j.factorial : ℝ) * (2 * j + 1 : ℝ))) := by
  have hc (k : ℕ) : Continuous (fun t : ℝ ↦ expAltSum k (y * t ^ 2)) := by
    dsimp only [expAltSum]; fun_prop
  have hint (k : ℕ) : ∫ t in (0 : ℝ)..1, expAltSum k (y * t ^ 2) =
      ∑ j ∈ Finset.range k, (-y) ^ j / ((j.factorial : ℝ) * (2 * j + 1 : ℝ)) := by
    induction k with
    | zero => simp [expAltSum]
    | succ k ih =>
      have heq : (fun t : ℝ ↦ expAltSum (k + 1) (y * t ^ 2)) = fun t ↦
          expAltSum k (y * t ^ 2) + ((-y) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) :=
        funext fun t ↦ by
          rw [expAltSum, Finset.sum_range_succ, expAltSum,
            show -(y * t ^ 2) = (-y) * t ^ 2 by ring, mul_pow, ← pow_mul]; ring
      rw [heq, intervalIntegral.integral_add ((hc k).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦
          ((-y) ^ k / (k.factorial : ℝ)) * t ^ (2 * k)).intervalIntegrable 0 1),
        ih, Finset.sum_range_succ, intervalIntegral.integral_const_mul, integral_pow]
      simp; field_simp
  rw [Real.gaussianErfFactor_def, ← hint m, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-y * t ^ 2)).intervalIntegrable 0 1)
    ((hc m).intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by
    simpa [neg_mul] using exp_neg_sub_expAltSum_nonneg m (mul_nonneg hy (sq_nonneg t))

private lemma log_ten_bounds : 2.302584 < Real.log 10 ∧ Real.log 10 < 2.302586 := by
  have h54_lo : (0.2231435 : ℝ) < Real.log (5 / 4) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < 7)).trans_lt ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h54_hi : Real.log (5 / 4) < 0.2231436 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4 : ℝ) by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast
  have hl2 := Real.log_two_gt_d9; have hh2 := Real.log_two_lt_d9; constructor <;> linarith

private lemma c₁_c₂_pi_div_9_bounds :
    (0.025575 < c₁ (Real.pi / 9) ∧ c₁ (Real.pi / 9) < 0.025576) ∧
      (0.074778 < c₂ (Real.pi / 9) ∧ c₂ (Real.pi / 9) < 0.074779) := by
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6; let t := Real.pi / 18
  have ht_lo : (0.1745328 : ℝ) < t := by dsimp [t]; linarith
  have ht_hi : t < 0.1745330 := by dsimp [t]; linarith
  have hbd := abs_le.mp (Real.sin_bound (x := t) (by rw [abs_of_pos (by linarith)]; linarith))
  rw [abs_of_pos (by linarith)] at hbd
  have hsin_lo : (0.173645 : ℝ) < Real.sin t := by
    nlinarith [pow_nonneg (by linarith : 0 ≤ t) 3, pow_le_pow_left₀ (by linarith) ht_hi.le 5]
  have hsin_hi : Real.sin t < 0.173649 := by
    nlinarith [pow_le_pow_left₀ (by linarith) ht_lo.le 3,
      pow_le_pow_left₀ (by linarith) ht_hi.le 5]
  have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, by dsimp [t]; linarith⟩
  have hcos_sq := Real.cos_sq' t
  have hcos_lo : (0.984805 : ℝ) < Real.cos t := by nlinarith
  have hcos_hi : Real.cos t < 0.984810 := by nlinarith
  have hc9 : Real.cos (Real.pi / 9) = 1 - 2 * Real.sin t ^ 2 := by
    rw [show Real.pi / 9 = 2 * t by dsimp [t]; ring, Real.cos_two_mul', hcos_sq]; ring
  have hs9 : Real.sin (Real.pi / 9) = 2 * Real.sin t * Real.cos t := by
    rw [show Real.pi / 9 = 2 * t by dsimp [t]; ring, Real.sin_two_mul]
  have hc9_lo : (0.939691 : ℝ) < Real.cos (Real.pi / 9) := by rw [hc9]; nlinarith
  have hc9_hi : Real.cos (Real.pi / 9) < 0.939695 := by rw [hc9]; nlinarith
  have hs9_lo : (0.342013 : ℝ) < Real.sin (Real.pi / 9) := by rw [hs9]; nlinarith
  have hs9_hi : Real.sin (Real.pi / 9) < 0.342023 := by rw [hs9]; nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [c₁_def, lt_div_iff₀ (by positivity)]; nlinarith [hpi_hi, hc9_lo, hs9_lo]
  · rw [c₁_def, div_lt_iff₀ (by positivity)]; nlinarith [hpi_lo, hc9_hi, hs9_hi]
  · rw [c₂_def, lt_div_iff₀ (by positivity)]; linarith
  · rw [c₂_def, div_lt_iff₀ (by positivity)]; linarith

private lemma sic_factor_bounds :
    (0.943360 : ℝ) < Real.exp (gaussianBeta₁ - 1 / 2) ∧
      Real.exp (gaussianBeta₁ - 1 / 2) < 0.943370 ∧
      (0.57134 : ℝ) < Real.gaussianErfFactor (Real.log 10 + gaussianBeta₁ - 1 / 2) ∧
      Real.gaussianErfFactor (Real.log 10 + gaussianBeta₁ - 1 / 2) < 0.57140 := by
  have hebd := Real.exp_bound (x := -0.0583) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hebd
  obtain ⟨he_lo, he_hi⟩ := abs_sub_le_iff.mp hebd; obtain ⟨hl10, hh10⟩ := log_ten_bounds
  have hy_lo : (2.244284 : ℝ) < Real.log 10 + gaussianBeta₁ - 1 / 2 := by
    rw [gaussianBeta₁_def]; linarith
  have hy_hi : Real.log 10 + gaussianBeta₁ - 1 / 2 < 2.244286 := by
    rw [gaussianBeta₁_def]; linarith
  have hb10 := gaussianErfFactor_alt_bound 10 (by norm_num : (0 : ℝ) ≤ 2.244286)
  have hb11 := gaussianErfFactor_alt_bound 11 (by norm_num : (0 : ℝ) ≤ 2.244284)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb10 hb11
  refine ⟨by rw [gaussianBeta₁_def]; norm_num; linarith,
    by rw [gaussianBeta₁_def]; norm_num; linarith,
    by linarith [(Real.strictAnti_gaussianErfFactor hy_hi).le],
    by linarith [(Real.strictAnti_gaussianErfFactor hy_lo).le]⟩

/-- The specific initial condition `(δ₀, s₀, κ₀) = (0.01, 0.10, 1)` of Eq. (62) satisfies
the MK admissibility constraints `0 < δ < s < 1 / κ`. -/
theorem sic_admissible : mkAdmissible 0.01 0.10 1 := by rw [mkAdmissible_iff]; norm_num

/-- Rigorous enclosure `22442.84 < H₀ < 22442.86` at Eq. (62) (reported as `22442.9`). -/
theorem sic_mkHamiltonian_bounds :
    22442.84 < mkHamiltonian gaussianBeta₁ 0.01 0.10 ∧
      mkHamiltonian gaussianBeta₁ 0.01 0.10 < 22442.86 := by
  rw [mkHamiltonian_def, mkLambda_def, gaussianBeta₁_def, show (0.10 : ℝ) / 0.01 = 10 by norm_num,
    div_eq_mul_inv, show ((0.01 : ℝ) ^ 2)⁻¹ = 10000 by norm_num]
  obtain ⟨hlo, hhi⟩ := log_ten_bounds; constructor <;> linarith

/-- Rigorous enclosure `-6.407 < C₀ < -6.405` at Eq. (62) for `α = π / 9`
(reported as `-6.40628`). -/
theorem sic_mkCasimir_bounds :
    -6.407 < mkCasimir (Real.pi / 9) gaussianBeta₁ 0.01 0.10 1 ∧
      mkCasimir (Real.pi / 9) gaussianBeta₁ 0.01 0.10 1 < -6.405 := by
  obtain ⟨⟨hc₁_lo, hc₁_hi⟩, ⟨hc₂_lo, hc₂_hi⟩⟩ := c₁_c₂_pi_div_9_bounds
  obtain ⟨he_lo, he_hi, hp_lo, hp_hi⟩ := sic_factor_bounds
  obtain ⟨hl10, hh10⟩ := log_ten_bounds; let y := Real.log 10 + gaussianBeta₁ - 1 / 2
  have hy_lo : (2.244284 : ℝ) < y := by dsimp [y]; rw [gaussianBeta₁_def]; linarith
  have hy_hi : y < 2.244286 := by dsimp [y]; rw [gaussianBeta₁_def]; linarith
  have _ := Real.exp_pos (gaussianBeta₁ - 1 / 2); have _ := Real.gaussianErfFactor_pos y
  have h1 : (200 * 2.244284 * 0.943360 : ℝ) < 200 * y * Real.exp (gaussianBeta₁ - 1 / 2) := by
    nlinarith
  have h2 : 200 * y * Real.exp (gaussianBeta₁ - 1 / 2) < 200 * 2.244286 * 0.943370 := by
    nlinarith
  have hm_lo : (200 * 2.244284 * 0.943360 * 0.57134 : ℝ) <
      200 * y * Real.exp (gaussianBeta₁ - 1 / 2) * Real.gaussianErfFactor y := by nlinarith
  have hm_hi : 200 * y * Real.exp (gaussianBeta₁ - 1 / 2) * Real.gaussianErfFactor y <
      200 * 2.244286 * 0.943370 * 0.57140 := by nlinarith
  have hC : mkCasimir (Real.pi / 9) gaussianBeta₁ 0.01 0.10 1 = c₂ (Real.pi / 9) / 2 -
      c₁ (Real.pi / 9) * (200 * y * Real.exp (gaussianBeta₁ - 1 / 2) *
        Real.gaussianErfFactor y + 10) := by
    rw [mkCasimir_def, mkCasimirLambda_def, mkPoissonCoeffA_def,
      show (0.10 : ℝ) / 0.01 = 10 by norm_num]; dsimp [y]; ring
  rw [hC]; constructor <;> nlinarith

/-- Auxiliary function Eq. (64) relating curvature `κ`, Hamiltonian `H > 0`, and Casimir
`C ≠ 0` along level sets. -/
def mkK (β₁ x : ℝ) : ℝ :=
  (Real.sqrt Real.pi * Real.exp (β₁ - 1 / 2) * Real.sqrt (Real.log x + β₁ - 1 / 2) *
      TauCeti.Real.erf (Real.sqrt (Real.log x + β₁ - 1 / 2)) + 1 / x) /
    Real.sqrt (Real.log x + β₁ - 1 / 2)
/-- Definitional formula for `mkK`. -/
theorem mkK_def (β₁ x : ℝ) : mkK β₁ x =
    (Real.sqrt Real.pi * Real.exp (β₁ - 1 / 2) * Real.sqrt (Real.log x + β₁ - 1 / 2) *
        TauCeti.Real.erf (Real.sqrt (Real.log x + β₁ - 1 / 2)) + 1 / x) /
      Real.sqrt (Real.log x + β₁ - 1 / 2) := by rfl

/-- Representation of `mkK β₁ x` via `Real.gaussianErfFactor` for `1 / 2 < ln x + β₁`. -/
theorem mkK_eq_gaussianErfFactor (β₁ : ℝ) {x : ℝ} (hΛ : 1 / 2 < Real.log x + β₁) :
    mkK β₁ x = 2 * Real.exp (β₁ - 1 / 2) * Real.sqrt (Real.log x + β₁ - 1 / 2) *
        Real.gaussianErfFactor (Real.log x + β₁ - 1 / 2) +
      1 / (x * Real.sqrt (Real.log x + β₁ - 1 / 2)) := by
  have hu := sub_pos.mpr hΛ
  rw [mkK_def, Real.erf_eq_mul_gaussianErfFactor_sq, Real.sq_sqrt hu.le]
  field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Relation Eq. (64): `c₂ κ / (2 C) = 1 + c₁ (√H / C) K[s / δ]` for `H > 0`, `C ≠ 0`. -/
theorem mkK_relation {α β₁ δ s κ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hH : 0 < mkHamiltonian β₁ δ s) (hC : mkCasimir α β₁ δ s κ ≠ 0) :
    c₂ α * κ / (2 * mkCasimir α β₁ δ s κ) =
      1 + c₁ α * Real.sqrt (mkHamiltonian β₁ δ s) / mkCasimir α β₁ δ s κ * mkK β₁ (s / δ) := by
  have hΛ : 1 / 2 < mkLambda β₁ δ s := by
    rw [mkHamiltonian_def] at hH; linarith [(div_pos_iff_of_pos_right (sq_pos_of_pos hδ)).mp hH]
  have hsqrtH : Real.sqrt (mkHamiltonian β₁ δ s) = Real.sqrt (mkLambda β₁ δ s - 1 / 2) / δ := by
    rw [mkHamiltonian_def, Real.sqrt_div (sub_pos.mpr hΛ).le, Real.sqrt_sq hδ.le]
  field_simp [hC]; rw [mkCasimir_eq_erf α β₁ κ hδ hs hΛ, hsqrtH, mkK_def, ← mkLambda_def]
  set r := Real.sqrt (mkLambda β₁ δ s - 1 / 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hΛ)).ne'
  field_simp [hδ.ne', hs.ne', hr]; ring

/-- Singularity of `mkK β₁ x` at the critical aspect ratio `x* = mkCriticalX β₁` (`fig:K`). -/
theorem tendsto_mkK_nhdsGT_criticalX (β₁ : ℝ) :
    Tendsto (mkK β₁) (𝓝[>] (mkCriticalX β₁)) atTop := by
  have hy_cont : ContinuousAt (fun x : ℝ ↦ Real.log x + β₁ - 1 / 2) (mkCriticalX β₁) :=
    ((Real.continuousAt_log (mkCriticalX_pos β₁).ne').add continuousAt_const).sub
      continuousAt_const
  have hy_val : Real.log (mkCriticalX β₁) + β₁ - 1 / 2 = 0 := by
    rw [mkCriticalX_def, Real.log_exp]; ring
  have hnum_lim : Tendsto (fun x : ℝ ↦
      Real.sqrt Real.pi * Real.exp (β₁ - 1 / 2) * Real.sqrt (Real.log x + β₁ - 1 / 2) *
        TauCeti.Real.erf (Real.sqrt (Real.log x + β₁ - 1 / 2)) + 1 / x)
      (𝓝[>] (mkCriticalX β₁)) (𝓝 (Real.exp (β₁ - 1 / 2))) := by
    refine (((((continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hy_cont)).mul
      (TauCeti.Real.continuous_erf.continuousAt.comp
        (Real.continuous_sqrt.continuousAt.comp hy_cont))).add
      (continuousAt_const.div continuousAt_id
        (mkCriticalX_pos β₁).ne')).tendsto).mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Function.comp_apply, id_eq]
    rw [hy_val, Real.sqrt_zero, TauCeti.Real.erf_zero, mkCriticalX_def, mul_zero, zero_add,
      one_div, ← Real.exp_neg, neg_sub]
  exact (hnum_lim.pos_mul_atTop (Real.exp_pos _)
    (tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_log_criticalX β₁))).congr fun _ ↦ by
      simp only [Function.comp_apply, mkK_def, div_eq_mul_inv]

/-- Casimir profile `λ` with integration constant `c₀` for `1 / 2 < ln x + β₁`. -/
def mkCasimirLambdaWithConst (α β₁ c₀ x : ℝ) : ℝ :=
  -2 * mkPoissonCoeffAWithConst α β₁ c₀ x * x * (Real.log x + β₁ - 1 / 2) - c₁ α / x
/-- Definitional formula for `mkCasimirLambdaWithConst`. -/
theorem mkCasimirLambdaWithConst_def (α β₁ c₀ x : ℝ) : mkCasimirLambdaWithConst α β₁ c₀ x =
    -2 * mkPoissonCoeffAWithConst α β₁ c₀ x * x * (Real.log x + β₁ - 1 / 2) - c₁ α / x := by rfl

/-- Casimir invariant `C` associated to the `c₀`-shifted Poisson bracket Eq. (41). -/
def mkCasimirWithConst (α β₁ c₀ δ s κ : ℝ) : ℝ :=
  c₂ α / 2 * κ + mkCasimirLambdaWithConst α β₁ c₀ (s / δ) / δ
/-- Definitional formula for `mkCasimirWithConst`. -/
theorem mkCasimirWithConst_def (α β₁ c₀ δ s κ : ℝ) : mkCasimirWithConst α β₁ c₀ δ s κ =
    c₂ α / 2 * κ + mkCasimirLambdaWithConst α β₁ c₀ (s / δ) / δ := by rfl

/-- Adding the `c₀` homogeneous term shifts the Casimir `C` by `-2 * c₀ * exp(-β₁) * √H`
whenever `1 / 2 < mkLambda β₁ δ s`. -/
theorem mkCasimirWithConst_eq_sub (α β₁ c₀ : ℝ) {δ s : ℝ} (κ : ℝ) (hδ : 0 < δ) (hs : 0 < s)
    (hΛ : 1 / 2 < mkLambda β₁ δ s) :
    mkCasimirWithConst α β₁ c₀ δ s κ =
      mkCasimir α β₁ δ s κ - 2 * c₀ * Real.exp (-β₁) * Real.sqrt (mkHamiltonian β₁ δ s) := by
  have hu := sub_pos.mpr hΛ
  have hsqrtH : Real.sqrt (mkHamiltonian β₁ δ s) = Real.sqrt (mkLambda β₁ δ s - 1 / 2) / δ := by
    rw [mkHamiltonian_def, Real.sqrt_div hu.le, Real.sqrt_sq hδ.le]
  have hexp : Real.exp (-(Real.log (s / δ) + β₁)) = (s / δ)⁻¹ * Real.exp (-β₁) := by
    rw [show -(Real.log (s / δ) + β₁) = -Real.log (s / δ) + -β₁ by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hs hδ)]
  rw [mkCasimirWithConst_def, mkCasimirLambdaWithConst_def, mkPoissonCoeffAWithConst_def,
    mkCasimir_def, mkCasimirLambda_def, hsqrtH, hexp, ← mkLambda_def]
  set r := Real.sqrt (mkLambda β₁ δ s - 1 / 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hlam : mkLambda β₁ δ s = r ^ 2 + 1 / 2 := by linarith [Real.sq_sqrt hu.le]
  field_simp [hδ.ne', hs.ne', hr]; rw [hlam]; ring

/-- The `c₀`-shifted Casimir is likewise constant along any inviscid MK trajectory in
`1 / 2 < mkLambda`. -/
theorem IsMKSolution.mkCasimirWithConst_eq_const {α β₁ c₀ : ℝ} {δ s κ : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsMKSolution α β₁ δ s κ I)
    (hΛ : ∀ u ∈ I, 1 / 2 < mkLambda β₁ (δ u) (s u)) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    mkCasimirWithConst α β₁ c₀ (δ t) (s t) (κ t) =
      mkCasimirWithConst α β₁ c₀ (δ t₀) (s t₀) (κ t₀) := by
  rw [mkCasimirWithConst_eq_sub α β₁ c₀ (κ t) (hsol.delta_pos ht) (hsol.s_pos ht) (hΛ t ht),
    mkCasimirWithConst_eq_sub α β₁ c₀ (κ t₀) (hsol.delta_pos ht₀) (hsol.s_pos ht₀) (hΛ t₀ ht₀),
    hsol.mkCasimir_eq_const hI ht₀ ht, hsol.mkHamiltonian_eq_const hI ht₀ ht]

end GeometricSolution
end Papers.arxiv_2011_10864
end
