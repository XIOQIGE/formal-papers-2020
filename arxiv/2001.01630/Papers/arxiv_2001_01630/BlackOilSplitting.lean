module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Øystein S. Klemetsdal, Atgeirr F.
   Rasmussen, Olav Møyner, Knut-Andreas Lie, "Efficient Reordered Nonlinear Gauss--Seidel Solvers
   With Higher Order For Black-Oil Models", arXiv:2001.01630, https://arxiv.org/abs/2001.01630v1,
   DOI: https://doi.org/10.1007/s10596-019-09844-5. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01630.Defs

/-!
# Black-Oil Conservation Laws, Closures, and Sequential Pressure--Transport Splitting

Analytical and algebraic properties of the three-phase black-oil conservation system, pore-space
saturation and capillary-pressure closures, backward-Euler temporal consistency, sequential
pressure--transport splitting weights, intercell volumetric flux conservation, fractional-flow
phase velocity decomposition, and Corey quadratic relative permeabilities for
Øystein S. Klemetsdal, Atgeirr F. Rasmussen, Olav Møyner, and Knut-Andreas Lie,
*"Efficient Reordered Nonlinear Gauss--Seidel Solvers With Higher Order For Black-Oil Models"*,
*Computational Geosciences* (`arXiv:2001.01630v1`).

## Main declarations

* **Spatial differential calculus** (`namespace Papers.arxiv_2001_01630`):
  `spatialGrad_const`, `spatialGrad_add`, `spatialGrad_sub`, `spatialGrad_smul`,
  `spatialGrad_mul`, `spatialDiv_const`, `spatialDiv_add`, `spatialDiv_const_smul`,
  `spatialDiv_smul`, `spatialDiv_sum`.
* **Governing equations, closures, specializations, and backward-Euler consistency**:
  `IsSaturationClosed.gas_eq`, `IsSaturationClosed.water_eq`, `IsSaturationClosed.oil_eq`,
  `isSaturationClosed_iff_sum_eq_one`, `isSaturationClosed_iff_gas_eq`,
  `isSaturationClosed_of_nonneg_of_sum_eq_one`, `nonneg_and_isSaturationClosed_iff`,
  `HasCapillaryClosure.gas_eq_water_add`, `spatialGrad_oil_of_hasCapillaryClosure`,
  `spatialGrad_gas_of_hasCapillaryClosure`,
  `spatialGrad_oil_eq_water_of_hasCapillaryClosure_zero`,
  `spatialGrad_eq_of_hasCapillaryClosure_zero`, `blackOilStorage_immiscible`,
  `blackOilFlux_immiscible`, `blackOilSource_immiscible`, `blackOilPDEResidual_immiscible`,
  `blackOilStorage_oil_of_gas_eq_zero`, `blackOilFlux_oil_of_gas_eq_zero`,
  `blackOilSource_oil_of_gas_eq_zero`, `blackOilPDEResidual_oil_twoPhase`,
  `blackOilPDEResidual_gas_twoPhase_deadOil`, `tendsto_blackOilSemiDiscreteResidual_nhdsWithin`.
* **Sequential pressure equation and exact saturation elimination**:
  `sum_pressureWeight_mul_blackOilStorage`,
  `sum_pressureWeight_mul_blackOilStorage_of_isSaturationClosed`,
  `sum_pressureWeight_mul_blackOilFlux`, `sum_pressureWeight_mul_blackOilSource`,
  `pressureSemiDiscreteResidual_eq_of_isSaturationClosed`,
  `pressureSemiDiscreteResidual_congr_sNew`, `pressureSemiDiscreteResidual_const_fluid`.
* **Intercell flux conservation and fractional-flow phase velocity**:
  `interfaceFlux_eq_zero_of_notMem`, `interfaceFlux_symm_neg`, `interfaceFlux_add`,
  `interfaceFlux_totalVelocity`, `fractionalFlow_nonneg`, `fractionalFlow_le_one`,
  `sum_fractionalFlow_eq_one`, `darcyVelocity_eq_fractionalFlow_capillary_gravity`,
  `darcyVelocity_eq_fractionalFlow_totalVelocity_gravity`,
  `darcyVelocityField_eq_fractionalFlow`, `darcyVelocityField_eq_fractionalFlow_capillary`,
  `darcyVelocity_eq_fractionalFlow_smul_totalVelocity`,
  `darcyVelocity_normal_pos_iff_totalVelocity`, `darcyVelocity_normal_neg_iff_totalVelocity`.
* **SPE10 Corey quadratic relative permeability and intended-domain witness**:
  `coreyQuadraticRelPerm_nonneg`, `coreyQuadraticRelPerm_of_le`,
  `coreyQuadraticRelPerm_strictMonoOn`, `coreyQuadraticRelPerm_endpoint`,
  `exists_spe10_blackOil_splitting_witness`.

## Source correspondence

* `paper.tex` (`arXiv:2001.01630v1`):
  - Section 2: saturation closure elimination (`IsSaturationClosed.gas_eq`,
    `IsSaturationClosed.water_eq`, `isSaturationClosed_iff_gas_eq`,
    `nonneg_and_isSaturationClosed_iff`), capillary-pressure relations and gradient formulas
    (`HasCapillaryClosure.gas_eq_water_add`, `spatialGrad_oil_of_hasCapillaryClosure`,
    `spatialGrad_gas_of_hasCapillaryClosure`, `spatialGrad_eq_of_hasCapillaryClosure_zero`), and
    dead-oil / two-phase specializations (`blackOilStorage_immiscible`,
    `blackOilFlux_immiscible`, `blackOilSource_immiscible`, `blackOilPDEResidual_immiscible`,
    `blackOilPDEResidual_oil_twoPhase`, `blackOilPDEResidual_gas_twoPhase_deadOil`).
  - Section 3: backward-Euler temporal consistency
    (`tendsto_blackOilSemiDiscreteResidual_nhdsWithin`), exact elimination of updated saturations
    by the sequential pressure weights (`sum_pressureWeight_mul_blackOilStorage`,
    `sum_pressureWeight_mul_blackOilStorage_of_isSaturationClosed`,
    `sum_pressureWeight_mul_blackOilFlux`, `sum_pressureWeight_mul_blackOilSource`,
    `pressureSemiDiscreteResidual_congr_sNew`, `pressureSemiDiscreteResidual_const_fluid`),
    intercell normal-flux conservation (`interfaceFlux_eq_zero_of_notMem`,
    `interfaceFlux_symm_neg`, `interfaceFlux_totalVelocity`), fractional-flow phase velocity
    identities with and without capillary forces
    (`darcyVelocity_eq_fractionalFlow_totalVelocity_gravity`,
    `darcyVelocityField_eq_fractionalFlow`,
    `darcyVelocity_eq_fractionalFlow_capillary_gravity`), and viscous co-current normal-flux
    sign alignment (`darcyVelocity_eq_fractionalFlow_smul_totalVelocity`,
    `darcyVelocity_normal_pos_iff_totalVelocity`,
    `darcyVelocity_normal_neg_iff_totalVelocity`).
  - Section 7.2: Corey quadratic relative permeability properties
    (`coreyQuadraticRelPerm_nonneg`, `coreyQuadraticRelPerm_of_le`,
    `coreyQuadraticRelPerm_strictMonoOn`, `coreyQuadraticRelPerm_endpoint`) and concrete SPE10
    black-oil sequential-splitting witness (`exists_spe10_blackOil_splitting_witness`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Filter Set Topology

namespace Papers.arxiv_2001_01630

/-! ### 1. Spatial Differential Calculus -/

section SpatialCalculus

variable {d : ℕ}

/-- The spatial gradient of a constant scalar field vanishes identically. -/
@[simp]
theorem spatialGrad_const (c : ℝ) (x : Fin d → ℝ) :
    spatialGrad (fun _ ↦ c) x = 0 := by
  ext m
  rw [spatialGrad_apply, Pi.zero_apply]
  simp

/-- The spatial gradient of a sum of scalar fields differentiable at `x` is the sum of their
spatial gradients. -/
theorem spatialGrad_add {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y + g y) x = spatialGrad f x + spatialGrad g x := by
  ext m
  rw [spatialGrad_apply, Pi.add_apply, spatialGrad_apply, spatialGrad_apply,
    fderiv_fun_add hf hg, add_apply]

/-- The spatial gradient of a difference of scalar fields differentiable at `x` is the difference
of their spatial gradients. -/
theorem spatialGrad_sub {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y - g y) x = spatialGrad f x - spatialGrad g x := by
  ext m
  rw [spatialGrad_apply, Pi.sub_apply, spatialGrad_apply, spatialGrad_apply,
    fderiv_fun_sub hf hg, sub_apply]

/-- The spatial gradient of a constant scalar multiple of a scalar field differentiable at `x`
scales its spatial gradient. -/
theorem spatialGrad_smul {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    spatialGrad (c • f) x = c • spatialGrad f x := by
  ext m
  rw [spatialGrad_apply, Pi.smul_apply, spatialGrad_apply,
    fderiv_const_smul hf c, smul_apply]

/-- Leibniz product rule for the spatial gradient of the pointwise product of two scalar fields
differentiable at `x`. -/
theorem spatialGrad_mul {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y * g y) x = f x • spatialGrad g x + g x • spatialGrad f x := by
  ext m
  rw [spatialGrad_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    spatialGrad_apply, spatialGrad_apply, fderiv_fun_mul hf hg,
    add_apply, smul_apply, smul_apply]

/-- The spatial divergence of a constant vector field vanishes identically. -/
@[simp]
theorem spatialDiv_const (c : Fin d → ℝ) (x : Fin d → ℝ) :
    spatialDiv (fun _ ↦ c) x = 0 := by
  rw [spatialDiv_def]
  simp

/-- The spatial divergence of a sum of vector fields with components differentiable at `x` is the
sum of their spatial divergences. -/
theorem spatialDiv_add {w₁ w₂ : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hw₁ : ∀ m, DifferentiableAt ℝ (fun y ↦ w₁ y m) x)
    (hw₂ : ∀ m, DifferentiableAt ℝ (fun y ↦ w₂ y m) x) :
    spatialDiv (fun y ↦ w₁ y + w₂ y) x = spatialDiv w₁ x + spatialDiv w₂ x := by
  simp only [spatialDiv_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fderiv_fun_add (hw₁ m) (hw₂ m), add_apply]

/-- Product rule for the spatial divergence of a scalar field multiplying a vector field:
$\nabla \cdot (\varphi \vec{w})(\vec{x}) = \sum_m \nabla\varphi(\vec{x})_m\, w_m(\vec{x})
+ \varphi(\vec{x})\, (\nabla \cdot \vec{w})(\vec{x})$. -/
theorem spatialDiv_smul {φ : (Fin d → ℝ) → ℝ} {w : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hw : ∀ m, DifferentiableAt ℝ (fun y ↦ w y m) x) :
    spatialDiv (fun y ↦ φ y • w y) x =
      (∑ m : Fin d, spatialGrad φ x m * w x m) + φ x * spatialDiv w x := by
  simp only [spatialDiv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fderiv_fun_mul hφ (hw m), add_apply, smul_apply, smul_apply,
    spatialGrad_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Spatial divergence of a constant scalar multiple of a vector field whose components are
differentiable at `x`. -/
theorem spatialDiv_const_smul {w : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (c : ℝ) (hw : ∀ m, DifferentiableAt ℝ (fun y ↦ w y m) x) :
    spatialDiv (fun y ↦ c • w y) x = c * spatialDiv w x := by
  simpa using spatialDiv_smul (differentiableAt_const c) hw

/-- Spatial divergence commutes with finite sums of vector fields whose components are
differentiable at `x`. -/
theorem spatialDiv_sum {ι : Type*} (s : Finset ι) {w : ι → (Fin d → ℝ) → Fin d → ℝ}
    {x : Fin d → ℝ} (hw : ∀ i ∈ s, ∀ m, DifferentiableAt ℝ (fun y ↦ w i y m) x) :
    spatialDiv (fun y ↦ ∑ i ∈ s, w i y) x = ∑ i ∈ s, spatialDiv (w i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hwa : ∀ m, DifferentiableAt ℝ (fun y ↦ w a y m) x :=
      hw a (Finset.mem_insert_self a s)
    have hws : ∀ m, DifferentiableAt ℝ (fun y ↦ (∑ i ∈ s, w i y) m) x := fun m ↦ by
      simpa only [Finset.sum_apply] using
        DifferentiableAt.fun_sum fun i hi ↦ hw i (Finset.mem_insert_of_mem hi) m
    simp only [Finset.sum_insert ha]
    rw [spatialDiv_add hwa hws, ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))]

end SpatialCalculus

/-! ### 2. Governing Equations, Closures, Specializations & Backward-Euler Consistency -/

section GoverningEquationsAndClosures

/-- Under pore-space saturation closure, the gas saturation equals $1 - S_w - S_o$. -/
theorem IsSaturationClosed.gas_eq {S : Phase → ℝ} (hS : IsSaturationClosed S) :
    S .gas = 1 - S .water - S .oil := by
  rw [isSaturationClosed_iff] at hS
  linarith

/-- Under pore-space saturation closure, the water saturation equals $1 - S_o - S_g$. -/
theorem IsSaturationClosed.water_eq {S : Phase → ℝ} (hS : IsSaturationClosed S) :
    S .water = 1 - S .oil - S .gas := by
  rw [isSaturationClosed_iff] at hS
  linarith

/-- Under pore-space saturation closure, the oil saturation equals $1 - S_w - S_g$. -/
theorem IsSaturationClosed.oil_eq {S : Phase → ℝ} (hS : IsSaturationClosed S) :
    S .oil = 1 - S .water - S .gas := by
  rw [isSaturationClosed_iff] at hS
  linarith

/-- Pore-space saturation closure is equivalent to the finite sum over all phases equaling $1$. -/
theorem isSaturationClosed_iff_sum_eq_one {S : Phase → ℝ} :
    IsSaturationClosed S ↔ ∑ α : Phase, S α = 1 := by
  rw [isSaturationClosed_iff, sum_phase]

/-- Pore-space saturation closure is equivalent to the elimination formula
$S_g = 1 - S_w - S_o$. -/
theorem isSaturationClosed_iff_gas_eq {S : Phase → ℝ} :
    IsSaturationClosed S ↔ S .gas = 1 - S .water - S .oil := by
  rw [isSaturationClosed_iff]
  constructor <;> intro h <;> linarith

/-- Nonnegative phase saturations summing to $1$ satisfy pore-space saturation closure and lie in
$[0, 1]$ for every phase. -/
theorem isSaturationClosed_of_nonneg_of_sum_eq_one {S : Phase → ℝ}
    (h0 : ∀ α, 0 ≤ S α) (hsum : ∑ α : Phase, S α = 1) :
    IsSaturationClosed S ∧ ∀ α : Phase, S α ∈ Set.Icc 0 1 := by
  have hS : IsSaturationClosed S := isSaturationClosed_iff_sum_eq_one.mpr hsum
  refine ⟨hS, fun α ↦ ⟨h0 α, ?_⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun β _ ↦ h0 β) (Finset.mem_univ α)

/-- Equivalence eliminating gas saturation $S_g = 1 - S_w - S_o$ from physical nonnegative
three-phase saturations: `(∀ α, 0 ≤ S α) ∧ IsSaturationClosed S` holds if and only if
$S_w \ge 0$, $S_o \ge 0$, $S_w + S_o \le 1$, and $S_g = 1 - S_w - S_o$. -/
theorem nonneg_and_isSaturationClosed_iff {S : Phase → ℝ} :
    ((∀ α, 0 ≤ S α) ∧ IsSaturationClosed S) ↔
      0 ≤ S .water ∧ 0 ≤ S .oil ∧ S .water + S .oil ≤ 1 ∧
        S .gas = 1 - S .water - S .oil := by
  rw [isSaturationClosed_iff]
  constructor
  · rintro ⟨h0, hsum⟩
    exact ⟨h0 .water, h0 .oil, by linarith [h0 .gas], by linarith⟩
  · rintro ⟨hw, ho, hwo, hg⟩
    refine ⟨fun α ↦ ?_, by linarith⟩
    cases α with
    | water => exact hw
    | oil => exact ho
    | gas => linarith

/-- Under the capillary-pressure closure, the gas-phase pressure equals
$p_w + P_{cow}(S_w, S_o) + P_{cgo}(S_o, S_g)$. -/
theorem HasCapillaryClosure.gas_eq_water_add {Pcow Pcgo : ℝ → ℝ → ℝ} {S p : Phase → ℝ}
    (h : HasCapillaryClosure Pcow Pcgo S p) :
    p .gas = p .water + Pcow (S .water) (S .oil) + Pcgo (S .oil) (S .gas) := by
  rw [hasCapillaryClosure_iff] at h
  linarith [h.1, h.2]

/-- Spatial gradient of oil pressure in terms of water pressure and oil--water capillary pressure
under pointwise capillary closure. -/
theorem spatialGrad_oil_of_hasCapillaryClosure {d : ℕ} {Pcow Pcgo : ℝ → ℝ → ℝ}
    {S p : Phase → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hcap : ∀ y, HasCapillaryClosure Pcow Pcgo (fun α ↦ S α y) (fun α ↦ p α y))
    (hpw : DifferentiableAt ℝ (p .water) x)
    (hPcow : DifferentiableAt ℝ (fun y ↦ Pcow (S .water y) (S .oil y)) x) :
    spatialGrad (p .oil) x =
      spatialGrad (p .water) x + spatialGrad (fun y ↦ Pcow (S .water y) (S .oil y)) x := by
  have heq : p .oil = fun y ↦ p .water y + Pcow (S .water y) (S .oil y) := by
    ext y
    exact ((hasCapillaryClosure_iff.mp (hcap y))).1
  rw [heq]
  exact spatialGrad_add hpw hPcow

/-- Spatial gradient of gas pressure in terms of water pressure and both capillary-pressure
functions under pointwise capillary closure. -/
theorem spatialGrad_gas_of_hasCapillaryClosure {d : ℕ} {Pcow Pcgo : ℝ → ℝ → ℝ}
    {S p : Phase → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hcap : ∀ y, HasCapillaryClosure Pcow Pcgo (fun α ↦ S α y) (fun α ↦ p α y))
    (hpw : DifferentiableAt ℝ (p .water) x)
    (hPcow : DifferentiableAt ℝ (fun y ↦ Pcow (S .water y) (S .oil y)) x)
    (hPcgo : DifferentiableAt ℝ (fun y ↦ Pcgo (S .oil y) (S .gas y)) x) :
    spatialGrad (p .gas) x =
      spatialGrad (p .water) x +
        spatialGrad (fun y ↦ Pcow (S .water y) (S .oil y)) x +
        spatialGrad (fun y ↦ Pcgo (S .oil y) (S .gas y)) x := by
  have heq : p .gas = fun y ↦
      (p .water y + Pcow (S .water y) (S .oil y)) + Pcgo (S .oil y) (S .gas y) := by
    ext y
    exact (hcap y).gas_eq_water_add
  rw [heq, spatialGrad_add (hpw.fun_add hPcow) hPcgo, spatialGrad_add hpw hPcow]

/-- When the oil--water capillary pressure vanishes identically, the oil and water pressure
gradients coincide under pointwise capillary closure. -/
theorem spatialGrad_oil_eq_water_of_hasCapillaryClosure_zero {d : ℕ} {Pcgo : ℝ → ℝ → ℝ}
    {S p : Phase → (Fin d → ℝ) → ℝ}
    (hcap : ∀ y, HasCapillaryClosure (fun _ _ ↦ 0) Pcgo (fun α ↦ S α y) (fun α ↦ p α y))
    (x : Fin d → ℝ) :
    spatialGrad (p .oil) x = spatialGrad (p .water) x := by
  have heq : p .oil = p .water := by
    ext y
    simpa using (hasCapillaryClosure_iff.mp (hcap y)).1
  rw [heq]

/-- When both capillary pressures vanish identically, all three phase pressures have identical
spatial gradients under pointwise capillary closure. -/
theorem spatialGrad_eq_of_hasCapillaryClosure_zero {d : ℕ}
    {S p : Phase → (Fin d → ℝ) → ℝ}
    (hcap : ∀ y, HasCapillaryClosure (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun α ↦ S α y) (fun α ↦ p α y))
    (α : Phase) (x : Fin d → ℝ) :
    spatialGrad (p α) x = spatialGrad (p .oil) x := by
  cases α with
  | water => exact (spatialGrad_oil_eq_water_of_hasCapillaryClosure_zero hcap x).symm
  | oil => rfl
  | gas =>
    have heq : p .gas = p .oil := by
      ext y
      simpa using (hasCapillaryClosure_iff.mp (hcap y)).2
    rw [heq]

/-- Dead-oil / immiscible ($r_s = 0$, $r_v = 0$) specialization of `blackOilStorage`: every
pseudo-component accumulation reduces to $\phi b_c S_c$. -/
@[simp]
theorem blackOilStorage_immiscible (c : Phase) (φ : ℝ) (b S : Phase → ℝ) :
    blackOilStorage c φ b S 0 0 = φ * b c * S c := by
  cases c <;> simp [mul_assoc]

/-- Dead-oil / immiscible ($r_s = 0$, $r_v = 0$) specialization of `blackOilFlux`: every
pseudo-component Darcy flux reduces to $b_c \vec{v}_c$. -/
@[simp]
theorem blackOilFlux_immiscible {d : ℕ} (c : Phase) (b : Phase → ℝ) (v : Phase → Fin d → ℝ) :
    blackOilFlux c b 0 0 v = b c • v c := by
  cases c <;> simp

/-- Dead-oil / immiscible ($r_s = 0$, $r_v = 0$) specialization of `blackOilSource`: every
pseudo-component volumetric source term reduces to $b_c q_c$. -/
@[simp]
theorem blackOilSource_immiscible (c : Phase) (b q : Phase → ℝ) :
    blackOilSource c b 0 0 q = b c * q c := by
  cases c <;> simp

/-- Dead-oil / immiscible ($r_s = 0$, $r_v = 0$) specialization of `blackOilPDEResidual`: each
phase conservation PDE decouples from dissolution and vaporization ratios. -/
theorem blackOilPDEResidual_immiscible {d : ℕ} (c : Phase) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (b S : Phase → ℝ → (Fin d → ℝ) → ℝ) (v : Phase → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (q : Phase → ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    blackOilPDEResidual c φ b S (fun _ _ ↦ 0) (fun _ _ ↦ 0) v q t x =
      deriv (fun τ ↦ φ τ x * b c τ x * S c τ x) t +
        spatialDiv (fun y ↦ b c t y • v c t y) x - b c t x * q c t x := by
  rw [blackOilPDEResidual_def]; simp

/-- Two-phase specialization of oil storage when gas saturation vanishes ($S_g = 0$). -/
theorem blackOilStorage_oil_of_gas_eq_zero {φ : ℝ} {b S : Phase → ℝ} (rs rv : ℝ)
    (hSg : S .gas = 0) :
    blackOilStorage .oil φ b S rs rv = φ * b .oil * S .oil := by
  rw [blackOilStorage_oil, hSg]; ring

/-- Two-phase specialization of oil Darcy flux when gas velocity vanishes ($\vec{v}_g = 0$). -/
theorem blackOilFlux_oil_of_gas_eq_zero {d : ℕ} {b : Phase → ℝ} (rs rv : ℝ)
    {v : Phase → Fin d → ℝ} (hvg : v .gas = 0) :
    blackOilFlux .oil b rs rv v = b .oil • v .oil := by
  rw [blackOilFlux_oil, hvg, smul_zero, add_zero]

/-- Two-phase specialization of oil volumetric source when gas source vanishes ($q_g = 0$). -/
theorem blackOilSource_oil_of_gas_eq_zero {b q : Phase → ℝ} (rs rv : ℝ) (hqg : q .gas = 0) :
    blackOilSource .oil b rs rv q = b .oil * q .oil := by
  rw [blackOilSource_oil, hqg]; ring

/-- Two-phase water--oil specialization of the oil conservation PDE residual when gas saturation,
gas velocity, and gas source vanish. -/
theorem blackOilPDEResidual_oil_twoPhase {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (b S : Phase → ℝ → (Fin d → ℝ) → ℝ) (rs rv : ℝ → (Fin d → ℝ) → ℝ)
    (v : Phase → ℝ → (Fin d → ℝ) → Fin d → ℝ) (q : Phase → ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (hSg : ∀ τ, S .gas τ x = 0) (hvg : ∀ y, v .gas t y = 0)
    (hqg : q .gas t x = 0) :
    blackOilPDEResidual .oil φ b S rs rv v q t x =
      deriv (fun τ ↦ φ τ x * b .oil τ x * S .oil τ x) t +
        spatialDiv (fun y ↦ b .oil t y • v .oil t y) x - b .oil t x * q .oil t x := by
  rw [blackOilPDEResidual_def]
  have hst : (fun τ ↦ blackOilStorage .oil (φ τ x) (fun α ↦ b α τ x) (fun α ↦ S α τ x)
      (rs τ x) (rv τ x)) = fun τ ↦ φ τ x * b .oil τ x * S .oil τ x :=
    funext fun τ ↦ blackOilStorage_oil_of_gas_eq_zero (rs τ x) (rv τ x) (hSg τ)
  have hfl : (fun y ↦ blackOilFlux .oil (fun α ↦ b α t y) (rs t y) (rv t y)
      (fun α ↦ v α t y)) = fun y ↦ b .oil t y • v .oil t y :=
    funext fun y ↦ blackOilFlux_oil_of_gas_eq_zero (rs t y) (rv t y) (hvg y)
  rw [hst, hfl, blackOilSource_oil_of_gas_eq_zero (rs t x) (rv t x) hqg]

/-- In a two-phase water--oil system without dissolved gas ($S_g = 0$, $\vec{v}_g = 0$,
$q_g = 0$, $r_s = 0$), the gas-component PDE residual vanishes identically. -/
theorem blackOilPDEResidual_gas_twoPhase_deadOil {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ)
    (b S : Phase → ℝ → (Fin d → ℝ) → ℝ) (rs rv : ℝ → (Fin d → ℝ) → ℝ)
    (v : Phase → ℝ → (Fin d → ℝ) → Fin d → ℝ) (q : Phase → ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (hSg : ∀ τ, S .gas τ x = 0) (hvg : ∀ y, v .gas t y = 0)
    (hqg : q .gas t x = 0) (hrs_t : ∀ τ, rs τ x = 0) (hrs_x : ∀ y, rs t y = 0) :
    blackOilPDEResidual .gas φ b S rs rv v q t x = 0 := by
  rw [blackOilPDEResidual_def]
  have hst : (fun τ ↦ blackOilStorage .gas (φ τ x) (fun α ↦ b α τ x) (fun α ↦ S α τ x)
      (rs τ x) (rv τ x)) = fun _ ↦ 0 := funext fun τ ↦ by simp [hSg τ, hrs_t τ]
  have hfl : (fun y ↦ blackOilFlux .gas (fun α ↦ b α t y) (rs t y) (rv t y)
      (fun α ↦ v α t y)) = fun _ ↦ 0 := funext fun y ↦ by ext m; simp [hvg y, hrs_x y]
  rw [hst, hfl, deriv_const, spatialDiv_const]
  simp [hqg, hrs_t t]

/-- Backward-Euler temporal consistency of the semi-discrete black-oil residual: if at fixed
space-time point `(t, x)` the storage trajectory $\tau \mapsto u_c(\tau, \vec{x})$ is
differentiable at `t`, then as $\Delta t \to 0^+$, evaluating the old state at $t - \Delta t$ and
the new state at $t$ makes `blackOilSemiDiscreteResidual` converge to
`blackOilPDEResidual c φ b S rs rv v q t x`. -/
theorem tendsto_blackOilSemiDiscreteResidual_nhdsWithin {d : ℕ} (c : Phase)
    (φ : ℝ → (Fin d → ℝ) → ℝ) (b S : Phase → ℝ → (Fin d → ℝ) → ℝ)
    (rs rv : ℝ → (Fin d → ℝ) → ℝ) (v : Phase → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (q : Phase → ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ)
    (hu : DifferentiableAt ℝ
      (fun τ ↦ blackOilStorage c (φ τ x) (fun α ↦ b α τ x) (fun α ↦ S α τ x)
        (rs τ x) (rv τ x)) t) :
    Tendsto
      (fun Δt ↦ blackOilSemiDiscreteResidual c Δt (φ (t - Δt)) (φ t)
        (fun α ↦ b α (t - Δt)) (fun α ↦ S α (t - Δt)) (fun α ↦ b α t) (fun α ↦ S α t)
        (rs (t - Δt)) (rv (t - Δt)) (rs t) (rv t) (fun α ↦ v α t) (fun α ↦ q α t) x)
      (𝓝[>] 0) (𝓝 (blackOilPDEResidual c φ b S rs rv v q t x)) := by
  set u : ℝ → ℝ := fun τ ↦
    blackOilStorage c (φ τ x) (fun α ↦ b α τ x) (fun α ↦ S α τ x) (rs τ x) (rv τ x)
  have hneg : Tendsto (fun Δt : ℝ ↦ -Δt) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun Δt (hΔt : 0 < Δt) ↦ neg_ne_zero.mpr hΔt.ne'⟩
  have hslope : Tendsto (fun Δt : ℝ ↦ (-Δt)⁻¹ • (u (t + -Δt) - u t))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv u t)) :=
    hu.hasDerivAt.tendsto_slope_zero.comp hneg
  have hquot : Tendsto (fun Δt : ℝ ↦ (1 / Δt) * (u t - u (t - Δt)))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv u t)) := by
    refine hslope.congr fun Δt ↦ ?_
    simp only [smul_eq_mul, inv_neg, one_div, sub_eq_add_neg]
    ring
  simp only [blackOilSemiDiscreteResidual_def, blackOilPDEResidual_def]
  exact (hquot.add tendsto_const_nhds).sub tendsto_const_nhds

end GoverningEquationsAndClosures

/-! ### 3. Sequential Pressure Equation & Exact Saturation Elimination -/

section SequentialPressureEquation

/-- Exact algebraic cancellation for the sequential-splitting pressure weights multiplying
pseudo-component storage: for non-vanishing shrinkage factors $b_\alpha \ne 0$ and
$1 - r_s r_v \ne 0$, the weighted storage sum equals $\phi (S_w + S_o + S_g)$. -/
theorem sum_pressureWeight_mul_blackOilStorage {b S : Phase → ℝ} {φ rs rv : ℝ}
    (hbw : b .water ≠ 0) (hbo : b .oil ≠ 0) (hbg : b .gas ≠ 0) (hr : 1 - rs * rv ≠ 0) :
    ∑ c : Phase, pressureWeight c b rs rv * blackOilStorage c φ b S rs rv =
      φ * (S .water + S .oil + S .gas) := by
  rw [sum_phase]
  simp only [pressureWeight_water, pressureWeight_oil, pressureWeight_gas,
    blackOilStorage_water, blackOilStorage_oil, blackOilStorage_gas]
  field_simp
  ring

/-- Under pore-space saturation closure $S_w + S_o + S_g = 1$, multiplying the black-oil
accumulation terms by the sequential pressure weights and summing eliminates all saturations and
yields the rock porosity $\phi$. -/
theorem sum_pressureWeight_mul_blackOilStorage_of_isSaturationClosed {b S : Phase → ℝ}
    {φ rs rv : ℝ} (hbw : b .water ≠ 0) (hbo : b .oil ≠ 0) (hbg : b .gas ≠ 0)
    (hr : 1 - rs * rv ≠ 0) (hS : IsSaturationClosed S) :
    ∑ c : Phase, pressureWeight c b rs rv * blackOilStorage c φ b S rs rv = φ := by
  rw [sum_pressureWeight_mul_blackOilStorage hbw hbo hbg hr, isSaturationClosed_iff.mp hS, mul_one]

/-- Multiplying the black-oil Darcy fluxes by the sequential pressure weights and summing recovers
the total Darcy velocity $\vec{v} = \vec{v}_w + \vec{v}_o + \vec{v}_g$. -/
theorem sum_pressureWeight_mul_blackOilFlux {d : ℕ} {b : Phase → ℝ} {rs rv : ℝ}
    (hbw : b .water ≠ 0) (hbo : b .oil ≠ 0) (hbg : b .gas ≠ 0) (hr : 1 - rs * rv ≠ 0)
    (v : Phase → Fin d → ℝ) :
    ∑ c : Phase, pressureWeight c b rs rv • blackOilFlux c b rs rv v = totalVelocity v := by
  ext m
  rw [sum_phase, totalVelocity_apply, sum_phase]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pressureWeight_water, pressureWeight_oil, pressureWeight_gas,
    blackOilFlux_water, blackOilFlux_oil, blackOilFlux_gas]
  field_simp
  ring

/-- Multiplying the black-oil source terms by the sequential pressure weights and summing recovers
the total volumetric phase source $\sum_\alpha q_\alpha$. -/
theorem sum_pressureWeight_mul_blackOilSource {b q : Phase → ℝ} {rs rv : ℝ}
    (hbw : b .water ≠ 0) (hbo : b .oil ≠ 0) (hbg : b .gas ≠ 0) (hr : 1 - rs * rv ≠ 0) :
    ∑ c : Phase, pressureWeight c b rs rv * blackOilSource c b rs rv q =
      ∑ α : Phase, q α := by
  rw [sum_phase, sum_phase]
  simp only [pressureWeight_water, pressureWeight_oil, pressureWeight_gas,
    blackOilSource_water, blackOilSource_oil, blackOilSource_gas]
  field_simp
  ring

/-- Explicit saturation-free representation of `pressureSemiDiscreteResidual` whenever the updated
saturations satisfy pore-space closure $S_w^{n+1} + S_o^{n+1} + S_g^{n+1} = 1$. -/
theorem pressureSemiDiscreteResidual_eq_of_isSaturationClosed {d : ℕ} (Δt : ℝ)
    (φOld φNew : (Fin d → ℝ) → ℝ) (bOld SOld bNew SNew : Phase → (Fin d → ℝ) → ℝ)
    (rsOld rvOld rsNew rvNew : (Fin d → ℝ) → ℝ)
    (vNew : Phase → (Fin d → ℝ) → Fin d → ℝ) (qNew : Phase → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (hbw : bNew .water x ≠ 0) (hbo : bNew .oil x ≠ 0) (hbg : bNew .gas x ≠ 0)
    (hr : 1 - rsNew x * rvNew x ≠ 0) (hSNew : IsSaturationClosed (fun α ↦ SNew α x)) :
    pressureSemiDiscreteResidual Δt φOld φNew bOld SOld bNew SNew
        rsOld rvOld rsNew rvNew vNew qNew x =
      (1 / Δt) * (φNew x -
          ∑ c : Phase, pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
            blackOilStorage c (φOld x) (fun α ↦ bOld α x) (fun α ↦ SOld α x)
              (rsOld x) (rvOld x)) +
        (∑ c : Phase, pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
          spatialDiv (fun y ↦ blackOilFlux c (fun α ↦ bNew α y) (rsNew y) (rvNew y)
            (fun α ↦ vNew α y)) x) -
        ∑ α : Phase, qNew α x := by
  rw [pressureSemiDiscreteResidual_def]
  have hexpand :
      (∑ c : Phase, pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
        blackOilSemiDiscreteResidual c Δt φOld φNew bOld SOld bNew SNew
          rsOld rvOld rsNew rvNew vNew qNew x) =
      (1 / Δt) * ((∑ c : Phase, pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
          blackOilStorage c (φNew x) (fun α ↦ bNew α x) (fun α ↦ SNew α x)
            (rsNew x) (rvNew x)) -
        (∑ c : Phase, pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
          blackOilStorage c (φOld x) (fun α ↦ bOld α x) (fun α ↦ SOld α x)
            (rsOld x) (rvOld x))) +
      (∑ c : Phase, pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
        spatialDiv (fun y ↦ blackOilFlux c (fun α ↦ bNew α y) (rsNew y) (rvNew y)
          (fun α ↦ vNew α y)) x) -
      (∑ c : Phase, pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
        blackOilSource c (fun α ↦ bNew α x) (rsNew x) (rvNew x) (fun α ↦ qNew α x)) := by
    simp only [blackOilSemiDiscreteResidual_def, mul_sub, mul_add, mul_left_comm (1 / Δt),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexpand,
    sum_pressureWeight_mul_blackOilStorage_of_isSaturationClosed hbw hbo hbg hr hSNew,
    sum_pressureWeight_mul_blackOilSource hbw hbo hbg hr]

/-- Exact independence of the semi-discrete sequential pressure residual from updated saturations:
any two saturation fields `SNew₁` and `SNew₂` satisfying pore-space closure at `x` produce the
exact same `pressureSemiDiscreteResidual`. -/
theorem pressureSemiDiscreteResidual_congr_sNew {d : ℕ} (Δt : ℝ)
    (φOld φNew : (Fin d → ℝ) → ℝ) (bOld SOld bNew SNew₁ SNew₂ : Phase → (Fin d → ℝ) → ℝ)
    (rsOld rvOld rsNew rvNew : (Fin d → ℝ) → ℝ)
    (vNew : Phase → (Fin d → ℝ) → Fin d → ℝ) (qNew : Phase → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (hbw : bNew .water x ≠ 0) (hbo : bNew .oil x ≠ 0) (hbg : bNew .gas x ≠ 0)
    (hr : 1 - rsNew x * rvNew x ≠ 0)
    (hS₁ : IsSaturationClosed (fun α ↦ SNew₁ α x))
    (hS₂ : IsSaturationClosed (fun α ↦ SNew₂ α x)) :
    pressureSemiDiscreteResidual Δt φOld φNew bOld SOld bNew SNew₁
        rsOld rvOld rsNew rvNew vNew qNew x =
      pressureSemiDiscreteResidual Δt φOld φNew bOld SOld bNew SNew₂
        rsOld rvOld rsNew rvNew vNew qNew x := by
  rw [pressureSemiDiscreteResidual_eq_of_isSaturationClosed Δt φOld φNew bOld SOld bNew SNew₁
      rsOld rvOld rsNew rvNew vNew qNew x hbw hbo hbg hr hS₁,
    pressureSemiDiscreteResidual_eq_of_isSaturationClosed Δt φOld φNew bOld SOld bNew SNew₂
      rsOld rvOld rsNew rvNew vNew qNew x hbw hbo hbg hr hS₂]

/-- Closed form of `pressureSemiDiscreteResidual` when updated shrinkage factors and
dissolution/vaporization ratios are spatially constant: the weighted flux-divergence sum collapses
to the spatial divergence of the total velocity $\nabla \cdot \vec{v}$ and the weighted source sum
collapses to $\sum_\alpha q_\alpha$. -/
theorem pressureSemiDiscreteResidual_const_fluid {d : ℕ} (Δt : ℝ)
    (φOld φNew : (Fin d → ℝ) → ℝ) (bOld SOld SNew : Phase → (Fin d → ℝ) → ℝ)
    (b₀ : Phase → ℝ) (rsOld rvOld : (Fin d → ℝ) → ℝ) (rs₀ rv₀ : ℝ)
    (vNew : Phase → (Fin d → ℝ) → Fin d → ℝ) (qNew : Phase → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (hbw : b₀ .water ≠ 0) (hbo : b₀ .oil ≠ 0) (hbg : b₀ .gas ≠ 0)
    (hr : 1 - rs₀ * rv₀ ≠ 0) (hSNew : IsSaturationClosed (fun α ↦ SNew α x))
    (hv : ∀ (α : Phase) (m : Fin d), DifferentiableAt ℝ (fun y ↦ vNew α y m) x) :
    pressureSemiDiscreteResidual Δt φOld φNew bOld SOld
        (fun α _ ↦ b₀ α) SNew rsOld rvOld (fun _ ↦ rs₀) (fun _ ↦ rv₀) vNew qNew x =
      (1 / Δt) * (φNew x -
          ∑ c : Phase, pressureWeight c b₀ rs₀ rv₀ *
            blackOilStorage c (φOld x) (fun α ↦ bOld α x) (fun α ↦ SOld α x)
              (rsOld x) (rvOld x)) +
        spatialDiv (fun y ↦ totalVelocity (fun α ↦ vNew α y)) x -
        ∑ α : Phase, qNew α x := by
  rw [pressureSemiDiscreteResidual_eq_of_isSaturationClosed Δt φOld φNew bOld SOld
    (fun α _ ↦ b₀ α) SNew rsOld rvOld (fun _ ↦ rs₀) (fun _ ↦ rv₀) vNew qNew x
    hbw hbo hbg hr hSNew]
  have hflux_diff : ∀ c : Phase, ∀ m : Fin d,
      DifferentiableAt ℝ (fun y ↦ blackOilFlux c b₀ rs₀ rv₀ (fun α ↦ vNew α y) m) x := by
    intro c m
    cases c with
    | water =>
      simp only [blackOilFlux_water, Pi.smul_apply, smul_eq_mul]
      exact (hv .water m).const_mul _
    | oil =>
      simp only [blackOilFlux_oil, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ((hv .oil m).const_mul _).add ((hv .gas m).const_mul _)
    | gas =>
      simp only [blackOilFlux_gas, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ((hv .gas m).const_mul _).add ((hv .oil m).const_mul _)
  have hdiv :
      (∑ c : Phase, pressureWeight c b₀ rs₀ rv₀ *
        spatialDiv (fun y ↦ blackOilFlux c b₀ rs₀ rv₀ (fun α ↦ vNew α y)) x) =
      spatialDiv (fun y ↦ totalVelocity (fun α ↦ vNew α y)) x := by
    have hsmul : ∀ c : Phase,
        pressureWeight c b₀ rs₀ rv₀ *
          spatialDiv (fun y ↦ blackOilFlux c b₀ rs₀ rv₀ (fun α ↦ vNew α y)) x =
        spatialDiv (fun y ↦ pressureWeight c b₀ rs₀ rv₀ •
          blackOilFlux c b₀ rs₀ rv₀ (fun α ↦ vNew α y)) x :=
      fun c ↦ (spatialDiv_const_smul (pressureWeight c b₀ rs₀ rv₀) (hflux_diff c)).symm
    have hw_diff : ∀ c ∈ (Finset.univ : Finset Phase), ∀ m : Fin d,
        DifferentiableAt ℝ
          (fun y ↦ (pressureWeight c b₀ rs₀ rv₀ •
            blackOilFlux c b₀ rs₀ rv₀ (fun α ↦ vNew α y)) m) x :=
      fun c _ m ↦ (hflux_diff c m).const_mul _
    simp_rw [hsmul]
    rw [← spatialDiv_sum Finset.univ hw_diff]
    congr 1
    ext y m
    exact congrFun (sum_pressureWeight_mul_blackOilFlux hbw hbo hbg hr (fun α ↦ vNew α y)) m
  rw [hdiv]

end SequentialPressureEquation

/-! ### 4. Intercell Flux Conservation & Fractional-Flow Phase Velocity -/

section IntercellFluxAndFractionalFlow

/-- Volumetric normal flux across `(i, j)` vanishes whenever cell `j` is not a neighbor of cell
`i`. -/
theorem interfaceFlux_eq_zero_of_notMem {d : ℕ} {Cell BndFace : Type*} [Fintype Cell]
    [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace) (v : (Fin d → ℝ) → (Fin d → ℝ))
    {i j : Cell} (hj : j ∉ G.neighbors i) : interfaceFlux G v i j = 0 := by
  rw [interfaceFlux_def]; exact G.interfaceInt_eq_zero_of_notMem i j _ hj

/-- Conservation of intercell volumetric flux across every cell pair: for any continuous velocity
field $\vec{v}$, the flux from `j` to `i` equals the negative of the flux from `i` to `j`,
$v_{ji} = -v_{ij}$. -/
theorem interfaceFlux_symm_neg {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace) {v : (Fin d → ℝ) → (Fin d → ℝ)} (hv : Continuous v)
    (i j : Cell) : interfaceFlux G v j i = -interfaceFlux G v i j := by
  classical
  by_cases hj : j ∈ G.neighbors i
  · rw [interfaceFlux_def, interfaceFlux_def, G.interfaceNormal_symm hj]
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal i j m
    have hψ : Continuous ψ := by fun_prop
    have hneg : (fun x ↦ ∑ m : Fin d, v x m * (-G.interfaceNormal i j) m) =
        fun x ↦ (-1 : ℝ) * ψ x + (0 : ℝ) * (fun _ ↦ (0 : ℝ)) x := by
      ext x; simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ψ]; ring
    rw [hneg, G.interfaceInt_linear j i (-1) 0 hψ continuous_const, G.interfaceInt_symm i j ψ]; ring
  · have hi : i ∉ G.neighbors j := mt (G.mem_neighbors_symm i j).mpr hj
    rw [interfaceFlux_eq_zero_of_notMem G v hi, interfaceFlux_eq_zero_of_notMem G v hj, neg_zero]

/-- Additivity of `interfaceFlux` with respect to continuous velocity fields. -/
theorem interfaceFlux_add {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace) {v₁ v₂ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) (i j : Cell) :
    interfaceFlux G (fun x ↦ v₁ x + v₂ x) i j =
      interfaceFlux G v₁ i j + interfaceFlux G v₂ i j := by
  simp only [interfaceFlux_def]
  let ψ₁ : (Fin d → ℝ) → ℝ := fun x ↦ ∑ m : Fin d, v₁ x m * G.interfaceNormal i j m
  let ψ₂ : (Fin d → ℝ) → ℝ := fun x ↦ ∑ m : Fin d, v₂ x m * G.interfaceNormal i j m
  have hψ₁ : Continuous ψ₁ := by fun_prop
  have hψ₂ : Continuous ψ₂ := by fun_prop
  have heq : (fun x ↦ ∑ m : Fin d, (v₁ x + v₂ x) m * G.interfaceNormal i j m) =
      fun x ↦ (1 : ℝ) * ψ₁ x + (1 : ℝ) * ψ₂ x := by
    ext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, one_mul, ψ₁, ψ₂]
  rw [heq, G.interfaceInt_linear i j 1 1 hψ₁ hψ₂, one_mul, one_mul]

/-- The intercell volumetric flux of the total Darcy velocity equals the sum of the intercell
volumetric phase fluxes: $v_{ij} = v_{w, ij} + v_{o, ij} + v_{g, ij}$. -/
theorem interfaceFlux_totalVelocity {d : ℕ} {Cell BndFace : Type*} [Fintype Cell]
    [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace)
    {v : Phase → (Fin d → ℝ) → (Fin d → ℝ)} (hv : ∀ α, Continuous (v α)) (i j : Cell) :
    interfaceFlux G (fun x ↦ totalVelocity (fun α ↦ v α x)) i j =
      ∑ α : Phase, interfaceFlux G (v α) i j := by
  have htot : (fun x ↦ totalVelocity (fun α ↦ v α x)) =
      fun x ↦ (v .water x + v .oil x) + v .gas x := by
    ext x m; rw [totalVelocity_apply, sum_phase, Pi.add_apply, Pi.add_apply]
  have hwo : Continuous (fun x ↦ v .water x + v .oil x) := (hv .water).add (hv .oil)
  rw [htot, sum_phase, interfaceFlux_add G hwo (hv .gas) i j,
    interfaceFlux_add G (hv .water) (hv .oil) i j]

/-- Fractional flow is nonnegative when all phase mobilities are nonnegative and total mobility is
strictly positive. -/
theorem fractionalFlow_nonneg {lam : Phase → ℝ} (hlam : ∀ α, 0 ≤ lam α)
    (htot : 0 < totalMobility lam) (α : Phase) : 0 ≤ fractionalFlow lam α := by
  rw [fractionalFlow_def]; exact div_nonneg (hlam α) htot.le

/-- Fractional flow is bounded above by $1$ when all phase mobilities are nonnegative and total
mobility is strictly positive. -/
theorem fractionalFlow_le_one {lam : Phase → ℝ} (hlam : ∀ α, 0 ≤ lam α)
    (htot : 0 < totalMobility lam) (α : Phase) : fractionalFlow lam α ≤ 1 := by
  rw [fractionalFlow_def, div_le_one htot, totalMobility_def]
  exact Finset.single_le_sum (fun β _ ↦ hlam β) (Finset.mem_univ α)

/-- Fractional flows across all three phases sum to $1$ whenever total mobility is nonzero. -/
theorem sum_fractionalFlow_eq_one {lam : Phase → ℝ} (htot : totalMobility lam ≠ 0) :
    ∑ α : Phase, fractionalFlow lam α = 1 := by
  simp only [fractionalFlow_def, ← Finset.sum_div]; rw [← totalMobility_def]; exact div_self htot

/-- General fractional-flow decomposition of multiphase Darcy velocity including both capillary
pressure gradient differences and gravitational buoyancy:
$$\vec{v}_\alpha = f_\alpha\left(\vec{v} + \mathsf{K}\sum_{\beta \ne \alpha}
  \lambda_\beta\bigl((\nabla p_\beta - \nabla p_\alpha)
  + (\rho_\alpha - \rho_\beta) g \nabla z\bigr)\right).$$ -/
theorem darcyVelocity_eq_fractionalFlow_capillary_gravity {d : ℕ} {lam : Phase → ℝ}
    (htot : totalMobility lam ≠ 0) (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (gradP : Phase → Fin d → ℝ) (gradZ : Fin d → ℝ) (ρ : Phase → ℝ) (g : ℝ) (α : Phase) :
    let v : Phase → Fin d → ℝ := fun β ↦ darcyVelocity (lam β) K (gradP β) gradZ (ρ β) g
    v α = fractionalFlow lam α •
      (totalVelocity v + K (∑ β ∈ Finset.univ.erase α,
        lam β • ((gradP β - gradP α) + ((ρ α - ρ β) * g) • gradZ))) := by
  intro v
  have hv_sum : totalVelocity v =
      K (∑ β : Phase, (-lam β) • (gradP β - (ρ β * g) • gradZ)) := by
    rw [totalVelocity_def, map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by
      simp only [v, darcyVelocity_def, neg_smul, LinearMap.map_smul, LinearMap.map_neg]
  have hcombine :
      (∑ β : Phase, (-lam β) • (gradP β - (ρ β * g) • gradZ)) +
        (∑ β ∈ Finset.univ.erase α,
          lam β • ((gradP β - gradP α) + ((ρ α - ρ β) * g) • gradZ)) =
      (-totalMobility lam) • (gradP α - (ρ α * g) • gradZ) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun β ↦ (-lam β) • (gradP β - (ρ β * g) • gradZ)) (Finset.mem_univ α),
      add_assoc, ← Finset.sum_add_distrib]
    have herase :
        (∑ β ∈ Finset.univ.erase α, ((-lam β) • (gradP β - (ρ β * g) • gradZ) +
          lam β • ((gradP β - gradP α) + ((ρ α - ρ β) * g) • gradZ))) =
        ∑ β ∈ Finset.univ.erase α, (-lam β) • (gradP α - (ρ α * g) • gradZ) :=
      Finset.sum_congr rfl fun β _ ↦ by
        ext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [herase, Finset.add_sum_erase Finset.univ
      (fun β ↦ (-lam β) • (gradP α - (ρ α * g) • gradZ)) (Finset.mem_univ α),
      ← Finset.sum_smul, Finset.sum_neg_distrib, ← totalMobility_def]
  rw [hv_sum, ← map_add, hcombine, LinearMap.map_smul, smul_smul, fractionalFlow_def,
    mul_neg, div_mul_cancel₀ _ htot, neg_smul]
  exact (darcyVelocity_def (lam α) K (gradP α) gradZ (ρ α) g).symm

/-- Fractional-flow phase velocity decomposition in terms of total Darcy velocity and gravity
when phase pressures share a common gradient (zero capillary pressure):
$$\vec{v}_\alpha = f_\alpha\left(\vec{v} + \mathsf{K}\sum_{\beta \ne \alpha}
  \lambda_\beta (\rho_\alpha - \rho_\beta) g \nabla z\right).$$ -/
theorem darcyVelocity_eq_fractionalFlow_totalVelocity_gravity {d : ℕ} {lam : Phase → ℝ}
    (htot : totalMobility lam ≠ 0) (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (gradP gradZ : Fin d → ℝ) (ρ : Phase → ℝ) (g : ℝ) (α : Phase) :
    let v : Phase → Fin d → ℝ := fun β ↦ darcyVelocity (lam β) K gradP gradZ (ρ β) g
    v α = fractionalFlow lam α •
      (totalVelocity v + K (∑ β ∈ Finset.univ.erase α, (lam β * (ρ α - ρ β) * g) • gradZ)) := by
  simpa [sub_self, zero_add, smul_smul, mul_assoc] using
    darcyVelocity_eq_fractionalFlow_capillary_gravity htot K (fun _ ↦ gradP) gradZ ρ g α

/-- Spatial-field fractional-flow formula expressing `darcyVelocityField` in terms of the total
Darcy velocity field and gravitational density differences when all phases share pressure field
`p`. -/
theorem darcyVelocityField_eq_fractionalFlow {d : ℕ} {lam : Phase → (Fin d → ℝ) → ℝ}
    (K : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (p z : (Fin d → ℝ) → ℝ)
    (ρ : Phase → (Fin d → ℝ) → ℝ) (g : ℝ) (x : Fin d → ℝ)
    (htot : totalMobility (fun β ↦ lam β x) ≠ 0) (α : Phase) :
    darcyVelocityField (lam α) K p z (ρ α) g x =
      fractionalFlow (fun β ↦ lam β x) α •
        (totalVelocity (fun β ↦ darcyVelocityField (lam β) K p z (ρ β) g x) +
          K x (∑ β ∈ Finset.univ.erase α,
            (lam β x * (ρ α x - ρ β x) * g) • spatialGrad z x)) := by
  simp only [darcyVelocityField_def]
  exact darcyVelocity_eq_fractionalFlow_totalVelocity_gravity htot (K x)
    (spatialGrad p x) (spatialGrad z x) (fun β ↦ ρ β x) g α

/-- Spatial-field fractional-flow formula expressing `darcyVelocityField` with phase-dependent
pressure fields `p α` and gravitational density differences. -/
theorem darcyVelocityField_eq_fractionalFlow_capillary {d : ℕ} {lam : Phase → (Fin d → ℝ) → ℝ}
    (K : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (p : Phase → (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) → ℝ) (ρ : Phase → (Fin d → ℝ) → ℝ) (g : ℝ) (x : Fin d → ℝ)
    (htot : totalMobility (fun β ↦ lam β x) ≠ 0) (α : Phase) :
    darcyVelocityField (lam α) K (p α) z (ρ α) g x =
      fractionalFlow (fun β ↦ lam β x) α •
        (totalVelocity (fun β ↦ darcyVelocityField (lam β) K (p β) z (ρ β) g x) +
          K x (∑ β ∈ Finset.univ.erase α,
            lam β x • ((spatialGrad (p β) x - spatialGrad (p α) x) +
              ((ρ α x - ρ β x) * g) • spatialGrad z x))) := by
  simp only [darcyVelocityField_def]
  exact darcyVelocity_eq_fractionalFlow_capillary_gravity htot (K x)
    (fun β ↦ spatialGrad (p β) x) (spatialGrad z x) (fun β ↦ ρ β x) g α

/-- In the viscous limit ($g = 0$ or $\nabla z = 0$) without capillary pressure differences,
each phase Darcy velocity is a scalar multiple $\vec{v}_\alpha = f_\alpha \vec{v}$ of the total
Darcy velocity. -/
theorem darcyVelocity_eq_fractionalFlow_smul_totalVelocity {d : ℕ} {lam : Phase → ℝ}
    (htot : totalMobility lam ≠ 0) (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (gradP gradZ : Fin d → ℝ) (ρ : Phase → ℝ) (g : ℝ) (hvisc : g = 0 ∨ gradZ = 0) (α : Phase) :
    let v : Phase → Fin d → ℝ := fun β ↦ darcyVelocity (lam β) K gradP gradZ (ρ β) g
    v α = fractionalFlow lam α • totalVelocity v := by
  intro v
  have h := darcyVelocity_eq_fractionalFlow_totalVelocity_gravity htot K gradP gradZ ρ g α
  rcases hvisc with rfl | rfl <;> simpa [v] using h

private lemma darcyVelocity_normal_eq_fractionalFlow_mul {d : ℕ} {lam : Phase → ℝ}
    (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (gradP gradZ : Fin d → ℝ) (ρ : Phase → ℝ) (g : ℝ)
    (hvisc : g = 0 ∨ gradZ = 0) {α : Phase} (hf : 0 < fractionalFlow lam α) (n : Fin d → ℝ) :
    let v : Phase → Fin d → ℝ := fun β ↦ darcyVelocity (lam β) K gradP gradZ (ρ β) g
    (∑ m : Fin d, v α m * n m) =
      fractionalFlow lam α * ∑ m : Fin d, totalVelocity v m * n m := by
  intro v
  have htot : totalMobility lam ≠ 0 := fun h0 ↦ by
    rw [fractionalFlow_def, h0, div_zero] at hf; exact lt_irrefl 0 hf
  have hv : v α = fractionalFlow lam α • totalVelocity v :=
    darcyVelocity_eq_fractionalFlow_smul_totalVelocity htot K gradP gradZ ρ g hvisc α
  rw [hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Viscous co-current positive normal-flux alignment: when $g = 0$ or $\nabla z = 0$ and phase
pressures share a common gradient, any phase with strictly positive fractional flow has strictly
positive normal flux $\vec{v}_\alpha \cdot \vec{n} > 0$ if and only if the total velocity has
strictly positive normal flux $\vec{v} \cdot \vec{n} > 0$. -/
theorem darcyVelocity_normal_pos_iff_totalVelocity {d : ℕ} {lam : Phase → ℝ}
    (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (gradP gradZ : Fin d → ℝ) (ρ : Phase → ℝ) (g : ℝ)
    (hvisc : g = 0 ∨ gradZ = 0) {α : Phase} (hf : 0 < fractionalFlow lam α) (n : Fin d → ℝ) :
    let v : Phase → Fin d → ℝ := fun β ↦ darcyVelocity (lam β) K gradP gradZ (ρ β) g
    (0 < ∑ m : Fin d, v α m * n m) ↔ (0 < ∑ m : Fin d, totalVelocity v m * n m) := by
  intro v
  rw [darcyVelocity_normal_eq_fractionalFlow_mul K gradP gradZ ρ g hvisc hf n]
  exact mul_pos_iff_of_pos_left hf

/-- Viscous co-current negative normal-flux alignment: when $g = 0$ or $\nabla z = 0$ and phase
pressures share a common gradient, any phase with strictly positive fractional flow has strictly
negative normal flux $\vec{v}_\alpha \cdot \vec{n} < 0$ if and only if the total velocity has
strictly negative normal flux $\vec{v} \cdot \vec{n} < 0$. -/
theorem darcyVelocity_normal_neg_iff_totalVelocity {d : ℕ} {lam : Phase → ℝ}
    (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (gradP gradZ : Fin d → ℝ) (ρ : Phase → ℝ) (g : ℝ)
    (hvisc : g = 0 ∨ gradZ = 0) {α : Phase} (hf : 0 < fractionalFlow lam α) (n : Fin d → ℝ) :
    let v : Phase → Fin d → ℝ := fun β ↦ darcyVelocity (lam β) K gradP gradZ (ρ β) g
    (∑ m : Fin d, v α m * n m < 0) ↔ (∑ m : Fin d, totalVelocity v m * n m < 0) := by
  intro v
  rw [darcyVelocity_normal_eq_fractionalFlow_mul K gradP gradZ ρ g hvisc hf n]
  exact ⟨fun h ↦ lt_of_not_ge fun hge ↦ not_le_of_gt h (mul_nonneg hf.le hge),
    mul_neg_of_pos_of_neg hf⟩

end IntercellFluxAndFractionalFlow

/-! ### 5. SPE10 Corey Quadratic Relative Permeability & Non-Vacuity Witness -/

section CoreyAndSPE10Witness

/-- Corey quadratic relative permeability is nonnegative for all residual saturations, scales, and
saturation values. -/
theorem coreyQuadraticRelPerm_nonneg (Sr scale S : ℝ) :
    0 ≤ coreyQuadraticRelPerm Sr scale S := by
  rw [coreyQuadraticRelPerm_def]
  exact sq_nonneg _

/-- Whenever saturation `S` is at or below the residual saturation `Sr`, the Corey quadratic
relative permeability vanishes. -/
theorem coreyQuadraticRelPerm_of_le {Sr S : ℝ} (scale : ℝ) (hS : S ≤ Sr) :
    coreyQuadraticRelPerm Sr scale S = 0 := by
  rw [coreyQuadraticRelPerm_def, max_eq_left (sub_nonpos.mpr hS), zero_div,
    zero_pow two_ne_zero]

/-- For a strictly positive effective saturation scale, `coreyQuadraticRelPerm Sr scale` is
strictly increasing on $[S_r, \infty)$. -/
theorem coreyQuadraticRelPerm_strictMonoOn (Sr : ℝ) {scale : ℝ} (hscale : 0 < scale) :
    StrictMonoOn (coreyQuadraticRelPerm Sr scale) (Set.Ici Sr) := by
  intro S₁ hS₁ S₂ hS₂ hlt
  rw [Set.mem_Ici] at hS₁ hS₂
  rw [coreyQuadraticRelPerm_def, coreyQuadraticRelPerm_def,
    max_eq_right (sub_nonneg.mpr hS₁), max_eq_right (sub_nonneg.mpr hS₂)]
  have hnonneg : 0 ≤ (S₁ - Sr) / scale := div_nonneg (sub_nonneg.mpr hS₁) hscale.le
  have hdiv : (S₁ - Sr) / scale < (S₂ - Sr) / scale :=
    div_lt_div_of_pos_right (sub_lt_sub_right hlt Sr) hscale
  exact pow_lt_pow_left₀ hdiv hnonneg two_ne_zero

/-- At saturation $S_r + \mathrm{scale}$ with $\mathrm{scale} > 0$, the normalized Corey quadratic
relative permeability attains unit endpoint value $1$. -/
theorem coreyQuadraticRelPerm_endpoint (Sr : ℝ) {scale : ℝ} (hscale : 0 < scale) :
    coreyQuadraticRelPerm Sr scale (Sr + scale) = 1 := by
  rw [coreyQuadraticRelPerm_def, add_sub_cancel_left, max_eq_right hscale.le,
    div_self hscale.ne', one_pow]

/-- Concrete two-dimensional black-oil and SPE10 benchmark witness with residual saturation
$S_r = 1/5$, water viscosity $\mu_w = 57/20$, oil viscosity $\mu_o = 3$, porosity $\phi = 1/4$,
shrinkage factors $(b_w, b_o, b_g) = (1, 11/10, 100)$, dissolution and vaporization ratios
$(r_s, r_v) = (1/2, 1/100)$, anisotropic permeability tensor $\mathsf{K} \ne 0$, and gravity
$g = 981/100$, simultaneously exhibiting pore-space saturation closure, strictly positive total
mobility, exact elimination of saturations by the sequential pressure weights, pairwise distinct
phase Darcy velocities with buoyancy-driven counter-current vertical flow, and the fractional-flow
phase velocity identity. -/
theorem exists_spe10_blackOil_splitting_witness :
    ∃ (S μ b ρ : Phase → ℝ) (K : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (gradP gradZ : Fin 2 → ℝ),
      let Sr : ℝ := 1 / 5
      let scale : ℝ := 3 / 5
      let φ : ℝ := 1 / 4
      let rs : ℝ := 1 / 2
      let rv : ℝ := 1 / 100
      let g : ℝ := 981 / 100
      let lam : Phase → ℝ :=
        fun α ↦ phaseMobility (coreyQuadraticRelPerm Sr scale (S α)) (μ α)
      let v : Phase → Fin 2 → ℝ :=
        fun α ↦ darcyVelocity (lam α) K gradP gradZ (ρ α) g
      μ .water = 57 / 20 ∧ μ .oil = 3 ∧ 0 < μ .gas ∧
      b .water = 1 ∧ b .oil = 11 / 10 ∧ b .gas = 100 ∧
      (∀ α, Sr < S α) ∧
      IsSaturationClosed S ∧
      0 < totalMobility lam ∧
      K ≠ 0 ∧ K (Pi.single 0 1) 0 ≠ K (Pi.single 1 1) 1 ∧
      Function.Injective v ∧
      0 < v .water 1 ∧ v .gas 1 < 0 ∧
      (∑ c : Phase, pressureWeight c b rs rv * blackOilStorage c φ b S rs rv = φ) ∧
      (∑ c : Phase, pressureWeight c b rs rv • blackOilFlux c b rs rv v = totalVelocity v) ∧
      (∀ α : Phase,
        v α = fractionalFlow lam α •
          (totalVelocity v +
            K (∑ β ∈ Finset.univ.erase α, (lam β * (ρ α - ρ β) * g) • gradZ))) := by
  let S : Phase → ℝ := fun | .water => 7 / 20 | .oil => 2 / 5 | .gas => 1 / 4
  let μ : Phase → ℝ := fun | .water => 57 / 20 | .oil => 3 | .gas => 1 / 20
  let b : Phase → ℝ := fun | .water => 1 | .oil => 11 / 10 | .gas => 100
  let ρ : Phase → ℝ := fun | .water => 1000 | .oil => 800 | .gas => 100
  let K : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u m ↦ (if m = 0 then (100 : ℝ) else 10) * u m
      map_add' := fun u w ↦ by ext m; simp [mul_add]
      map_smul' := fun c u ↦ by ext m; simp [mul_left_comm] }
  let gradP : Fin 2 → ℝ := fun m ↦ if m = 0 then 1 else 5000
  let gradZ : Fin 2 → ℝ := fun m ↦ if m = 0 then 0 else 1
  refine ⟨S, μ, b, ρ, K, gradP, gradZ, ?_⟩
  dsimp only
  have hS_closed : IsSaturationClosed S := by rw [isSaturationClosed_iff]; norm_num [S]
  have hSr : ∀ α : Phase, (1 / 5 : ℝ) < S α := fun α ↦ by cases α <;> norm_num [S]
  have htot_pos :
      0 < totalMobility (fun α ↦ phaseMobility
        (coreyQuadraticRelPerm (1 / 5) (3 / 5) (S α)) (μ α)) := by
    rw [totalMobility_def, sum_phase]
    simp only [phaseMobility_def, coreyQuadraticRelPerm_def, S, μ]; norm_num
  have hKne : K ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single 0 1)) 0
    norm_num [K] at h1
  have haniso : K (Pi.single 0 1) 0 ≠ K (Pi.single 1 1) 1 := by norm_num [K]
  have hinj : Function.Injective (fun α ↦
      darcyVelocity (phaseMobility (coreyQuadraticRelPerm (1 / 5) (3 / 5) (S α)) (μ α))
        K gradP gradZ (ρ α) (981 / 100)) := fun α β hαβ ↦ by
    have h0 := congrFun hαβ 0
    cases α <;> cases β <;>
      simp only [darcyVelocity_apply, phaseMobility_def, coreyQuadraticRelPerm_def,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        S, μ, ρ, K, gradP, gradZ] at h0 <;>
      first | rfl | norm_num at h0
  have hvw_pos : 0 < darcyVelocity
      (phaseMobility (coreyQuadraticRelPerm (1 / 5) (3 / 5) (S .water)) (μ .water))
      K gradP gradZ (ρ .water) (981 / 100) 1 := by
    simp only [darcyVelocity_apply, phaseMobility_def, coreyQuadraticRelPerm_def,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      S, μ, ρ, K, gradP, gradZ]; norm_num
  have hvg_neg : darcyVelocity
      (phaseMobility (coreyQuadraticRelPerm (1 / 5) (3 / 5) (S .gas)) (μ .gas))
      K gradP gradZ (ρ .gas) (981 / 100) 1 < 0 := by
    simp only [darcyVelocity_apply, phaseMobility_def, coreyQuadraticRelPerm_def,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      S, μ, ρ, K, gradP, gradZ]; norm_num
  have hbw : b .water ≠ 0 := by norm_num [b]
  have hbo : b .oil ≠ 0 := by norm_num [b]
  have hbg : b .gas ≠ 0 := by norm_num [b]
  have hr : (1 : ℝ) - (1 / 2) * (1 / 100) ≠ 0 := by norm_num
  refine ⟨rfl, rfl, by norm_num [μ], rfl, rfl, rfl, hSr, hS_closed, htot_pos,
    hKne, haniso, hinj, hvw_pos, hvg_neg,
    sum_pressureWeight_mul_blackOilStorage_of_isSaturationClosed hbw hbo hbg hr hS_closed,
    sum_pressureWeight_mul_blackOilFlux hbw hbo hbg hr _,
    fun α ↦ darcyVelocity_eq_fractionalFlow_totalVelocity_gravity htot_pos.ne'
      K gradP gradZ ρ (981 / 100) α⟩

end CoreyAndSPE10Witness

end Papers.arxiv_2001_01630
