module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Abuin, Alejandro Anderson, Antonio
   Ferramosca, Esteban A. Hernandez-Vargas, Alejandro H. Gonzalez, "Dynamical Characterization
   of Antiviral Effects in COVID-19", arXiv:2012.15585 (v1), https://arxiv.org/abs/2012.15585.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Compartmental

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Target-Cell-Limited Within-Host Viral Dynamics Model

Formalizes the three-state target-cell-limited within-host ODE system for acute viral infections
(Section 2 of Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez, `arXiv:2012.15585v1`), under
standard Lean axioms on the canonical state space `EuclideanSpace ℝ (Fin 3)`:

$$\dot{U}(t) = -\beta U(t) V(t), \quad
  \dot{I}(t) = \beta U(t) V(t) - \delta I(t), \quad
  \dot{V}(t) = p I(t) - c V(t),$$

with positive biological rates `β, δ, p, c > 0`, nonnegative state constraints `X = ℝ_{≥0}^3`,
active state region `𝒳 = {x ∈ X | 0 < U ∧ 0 < V}`, within-host reproduction numbers `R(t)` and
`R₀`, critical target-cell threshold `U_c = c * δ / (p * β)`, antiviral inhibition thresholds
`η_p^c` and `η_β^c`, viral spreadability, global well-posedness and forward invariance on `[0, ∞)`,
strict positivity and monotonicity properties, and the exact conserved first integral
$$U(t) + I(t) + \frac{\delta}{p} V(t) - U_c \ln U(t) = \mathrm{const}.$$

## Main declarations

* `Papers.arxiv_2012_15585.TargetCellRates`, `Papers.arxiv_2012_15585.TargetCellRates.inhibit`:
  positive kinetic rate parameters `(β, δ, p, c)` and antiviral parameter inhibition.
* `Papers.arxiv_2012_15585.targetCells`, `Papers.arxiv_2012_15585.infectedCells`,
  `Papers.arxiv_2012_15585.virusLoad`, `Papers.arxiv_2012_15585.mkState`,
  `Papers.arxiv_2012_15585.targetCellField`: coordinate projections, constructor, and
  polynomial vector field on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2012_15585.stateSetX`, `Papers.arxiv_2012_15585.activeStateSetX`: state
  constraint sets `X` and `𝒳`.
* `Papers.arxiv_2012_15585.reprodNumber`, `Papers.arxiv_2012_15585.basicReprodNumber`,
  `Papers.arxiv_2012_15585.criticalTargetCells`,
  `Papers.arxiv_2012_15585.reprodNumber_lt_one_iff`,
  `Papers.arxiv_2012_15585.treatedReprodNumber`, `Papers.arxiv_2012_15585.criticalInhibitP`,
  `Papers.arxiv_2012_15585.criticalInhibitBeta`: within-host reproduction numbers, critical
  target-cell threshold, and antiviral critical efficacy thresholds.
* `Papers.arxiv_2012_15585.IsUntreatedSol`, `Papers.arxiv_2012_15585.existsUnique_untreatedSol`,
  `Papers.arxiv_2012_15585.untreatedSol`: global forward ODE solutions on `[0, ∞)` with
  uniqueness and positivity.
* `Papers.arxiv_2012_15585.Spreads`, `Papers.arxiv_2012_15585.Cleared`: within-host viral
  spreadability and clearance predicates.
* `Papers.arxiv_2012_15585.IsUntreatedSol.firstIntegral_eq`: exact conserved first integral along
  positive-`U` trajectories.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`, Section `\label{sec:infectmod}`
  and Section `\label{sec:andcharact}`):
  - `\eqref{eq:SysOrigAcut}`: `Papers.arxiv_2012_15585.targetCellField`,
    `Papers.arxiv_2012_15585.IsUntreatedSol`.
  - `\eqref{eq:setX}`: `Papers.arxiv_2012_15585.stateSetX`.
  - `\eqref{eq:setXcal}`: `Papers.arxiv_2012_15585.activeStateSetX`.
  - Definition `\label{defi:spread}`: `Papers.arxiv_2012_15585.Spreads`,
    `Papers.arxiv_2012_15585.Cleared`.
  - Definition `\label{defi:repnumb}`, `\eqref{eq:Rn}`, `\eqref{eq:RN}`:
    `Papers.arxiv_2012_15585.reprodNumber`, `Papers.arxiv_2012_15585.basicReprodNumber`.
  - `\eqref{eq:ucrit}`: `Papers.arxiv_2012_15585.criticalTargetCells`,
    `Papers.arxiv_2012_15585.reprodNumber_lt_one_iff`.
  - `\eqref{eq:Rtreat}`, `\eqref{eq:eta_p}`, `\eqref{eq:eta_beta}`:
    `Papers.arxiv_2012_15585.treatedReprodNumber`, `Papers.arxiv_2012_15585.criticalInhibitP`,
    `Papers.arxiv_2012_15585.criticalInhibitBeta`.

## Formalization Notes

None in Section 2.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2012_15585

/-! ### Kinetic Rate Parameters and State Coordinates -/

/-- Positive kinetic rate parameters `(β, δ, p, c)` for the three-state target-cell-limited
within-host viral infection ODE. -/
@[ext]
structure TargetCellRates where
  /-- Viral infection rate `β > 0`. -/
  beta : ℝ
  /-- Infected-cell death rate `δ > 0`. -/
  delta : ℝ
  /-- Viral replication rate `p > 0`. -/
  p : ℝ
  /-- Viral clearance rate `c > 0`. -/
  c : ℝ
  /-- Strict positivity of `beta`. -/
  beta_pos : 0 < beta
  /-- Strict positivity of `delta`. -/
  delta_pos : 0 < delta
  /-- Strict positivity of `p`. -/
  p_pos : 0 < p
  /-- Strict positivity of `c`. -/
  c_pos : 0 < c

/-- Antiviral-inhibited kinetic rates replacing `β` by `β * (1 - η_β)` and `p` by `p * (1 - η_p)`
for `η_β < 1` and `η_p < 1`. -/
def TargetCellRates.inhibit (r : TargetCellRates) (η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) : TargetCellRates where
  beta := r.beta * (1 - η_β)
  delta := r.delta
  p := r.p * (1 - η_p)
  c := r.c
  beta_pos := mul_pos r.beta_pos (sub_pos.mpr hβ)
  delta_pos := r.delta_pos
  p_pos := mul_pos r.p_pos (sub_pos.mpr hp)
  c_pos := r.c_pos

@[simp, grind =]
theorem TargetCellRates.inhibit_beta (r : TargetCellRates) (η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) :
    (r.inhibit η_β η_p hβ hp).beta = r.beta * (1 - η_β) := rfl

@[simp, grind =]
theorem TargetCellRates.inhibit_delta (r : TargetCellRates) (η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) :
    (r.inhibit η_β η_p hβ hp).delta = r.delta := rfl

@[simp, grind =]
theorem TargetCellRates.inhibit_p (r : TargetCellRates) (η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) :
    (r.inhibit η_β η_p hβ hp).p = r.p * (1 - η_p) := rfl

@[simp, grind =]
theorem TargetCellRates.inhibit_c (r : TargetCellRates) (η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) :
    (r.inhibit η_β η_p hβ hp).c = r.c := rfl

@[simp]
theorem TargetCellRates.inhibit_zero_zero (r : TargetCellRates) :
    r.inhibit 0 0 zero_lt_one zero_lt_one = r := by
  ext <;> simp

/-- Uninfected target-cell coordinate `U` of a state vector in `EuclideanSpace ℝ (Fin 3)`. -/
def targetCells (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0

/-- Definitional unfolding of `targetCells`. -/
theorem targetCells_def (x : EuclideanSpace ℝ (Fin 3)) : targetCells x = x 0 := rfl

/-- Infected target-cell coordinate `I` of a state vector in `EuclideanSpace ℝ (Fin 3)`. -/
def infectedCells (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 1

/-- Definitional unfolding of `infectedCells`. -/
theorem infectedCells_def (x : EuclideanSpace ℝ (Fin 3)) : infectedCells x = x 1 := rfl

/-- Viral load coordinate `V` of a state vector in `EuclideanSpace ℝ (Fin 3)`. -/
def virusLoad (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 2

/-- Definitional unfolding of `virusLoad`. -/
theorem virusLoad_def (x : EuclideanSpace ℝ (Fin 3)) : virusLoad x = x 2 := rfl

/-- Constructs a state vector `(U, I, V)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mkState (u i v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u, i, v]

/-- Definitional unfolding of `mkState`. -/
theorem mkState_def (u i v : ℝ) : mkState u i v = WithLp.toLp 2 ![u, i, v] := rfl

@[simp, grind =]
theorem mkState_apply_zero (u i v : ℝ) : mkState u i v 0 = u := rfl

@[simp, grind =]
theorem mkState_apply_one (u i v : ℝ) : mkState u i v 1 = i := rfl

@[simp, grind =]
theorem mkState_apply_two (u i v : ℝ) : mkState u i v 2 = v := rfl

@[simp, grind =]
theorem targetCells_mkState (u i v : ℝ) : targetCells (mkState u i v) = u := rfl

@[simp, grind =]
theorem infectedCells_mkState (u i v : ℝ) : infectedCells (mkState u i v) = i := rfl

@[simp, grind =]
theorem virusLoad_mkState (u i v : ℝ) : virusLoad (mkState u i v) = v := rfl

@[simp]
theorem mkState_coords (x : EuclideanSpace ℝ (Fin 3)) : mkState (x 0) (x 1) (x 2) = x := by
  ext k
  fin_cases k <;> rfl

/-- Coordinatewise extensionality for `EuclideanSpace ℝ (Fin 3)`. -/
theorem state_ext_coords {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext k
  fin_cases k <;> assumption

private noncomputable def basisE0 : EuclideanSpace ℝ (Fin 3) := mkState 1 0 0
private noncomputable def basisE1 : EuclideanSpace ℝ (Fin 3) := mkState 0 1 0
private noncomputable def basisE2 : EuclideanSpace ℝ (Fin 3) := mkState 0 0 1

private theorem mkState_eq_smul (u i v : ℝ) :
    mkState u i v = u • basisE0 + i • basisE1 + v • basisE2 := by
  ext k
  fin_cases k <;> simp [basisE0, basisE1, basisE2]

/-- Assembles `HasDerivWithinAt` on `EuclideanSpace ℝ (Fin 3)` from the three coordinate
derivatives. -/
theorem hasDerivWithinAt_of_coords {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d₀ d₁ d₂ : ℝ} {s : Set ℝ} {t : ℝ}
    (h0 : HasDerivWithinAt (fun τ ↦ x τ 0) d₀ s t)
    (h1 : HasDerivWithinAt (fun τ ↦ x τ 1) d₁ s t)
    (h2 : HasDerivWithinAt (fun τ ↦ x τ 2) d₂ s t) :
    HasDerivWithinAt x (mkState d₀ d₁ d₂) s t := by
  have hsm := ((h0.smul_const basisE0).add (h1.smul_const basisE1)).add (h2.smul_const basisE2)
  have hfn : ∀ τ,
      (((fun y ↦ x y 0 • basisE0) + fun y ↦ x y 1 • basisE1) +
        fun y ↦ x y 2 • basisE2) τ = x τ := fun τ ↦ by
    change x τ 0 • basisE0 + x τ 1 • basisE1 + x τ 2 • basisE2 = x τ
    rw [← mkState_eq_smul, mkState_coords]
  exact (hsm.congr (fun τ _ ↦ (hfn τ).symm) (hfn t).symm).congr_deriv
    (mkState_eq_smul d₀ d₁ d₂).symm

/-- Assembles `HasDerivAt` on `EuclideanSpace ℝ (Fin 3)` from the three coordinate derivatives. -/
theorem hasDerivAt_of_coords {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {d₀ d₁ d₂ : ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun τ ↦ x τ 0) d₀ t)
    (h1 : HasDerivAt (fun τ ↦ x τ 1) d₁ t)
    (h2 : HasDerivAt (fun τ ↦ x τ 2) d₂ t) :
    HasDerivAt x (mkState d₀ d₁ d₂) t := by
  have hsm := ((h0.smul_const basisE0).add (h1.smul_const basisE1)).add (h2.smul_const basisE2)
  have hfn : ∀ τ,
      (((fun y ↦ x y 0 • basisE0) + fun y ↦ x y 1 • basisE1) +
        fun y ↦ x y 2 • basisE2) τ = x τ := fun τ ↦ by
    change x τ 0 • basisE0 + x τ 1 • basisE1 + x τ 2 • basisE2 = x τ
    rw [← mkState_eq_smul, mkState_coords]
  exact (hsm.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ (hfn τ).symm)).congr_deriv
    (mkState_eq_smul d₀ d₁ d₂).symm

/-! ### Vector Field, State Sets, and Reproduction Thresholds -/

/-- The target-cell-limited ODE vector field on `EuclideanSpace ℝ (Fin 3)`:
`(U, I, V) ↦ (-β U V, β U V - δ I, p I - c V)`. -/
noncomputable def targetCellField (r : TargetCellRates) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkState (-(r.beta * x 0 * x 2)) (r.beta * x 0 * x 2 - r.delta * x 1) (r.p * x 1 - r.c * x 2)

/-- Definitional unfolding of `targetCellField`. -/
theorem targetCellField_def (r : TargetCellRates) (x : EuclideanSpace ℝ (Fin 3)) :
    targetCellField r x =
      mkState (-(r.beta * x 0 * x 2)) (r.beta * x 0 * x 2 - r.delta * x 1)
        (r.p * x 1 - r.c * x 2) := rfl

@[simp, grind =]
theorem targetCellField_apply_zero (r : TargetCellRates) (x : EuclideanSpace ℝ (Fin 3)) :
    targetCellField r x 0 = -(r.beta * x 0 * x 2) := rfl

@[simp, grind =]
theorem targetCellField_apply_one (r : TargetCellRates) (x : EuclideanSpace ℝ (Fin 3)) :
    targetCellField r x 1 = r.beta * x 0 * x 2 - r.delta * x 1 := rfl

@[simp, grind =]
theorem targetCellField_apply_two (r : TargetCellRates) (x : EuclideanSpace ℝ (Fin 3)) :
    targetCellField r x 2 = r.p * x 1 - r.c * x 2 := rfl

/-- The positive state constraint set `X = {x ∈ ℝ^3 | U ≥ 0 ∧ I ≥ 0 ∧ V ≥ 0}`. -/
def stateSetX : Set (EuclideanSpace ℝ (Fin 3)) := ODE.nonnegOrthant (Fin 3)

/-- Definitional unfolding of `stateSetX`. -/
theorem stateSetX_def : stateSetX = ODE.nonnegOrthant (Fin 3) := rfl

@[simp, grind =]
theorem mem_stateSetX_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ stateSetX ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  rw [stateSetX_def, ODE.mem_nonnegOrthant_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k <;> assumption

/-- The active infection region `𝒳 = {x ∈ X | U > 0 ∧ V > 0}`. -/
def activeStateSetX : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ stateSetX ∧ 0 < x 0 ∧ 0 < x 2}

/-- Definitional unfolding of `activeStateSetX`. -/
theorem activeStateSetX_def :
    activeStateSetX = {x : EuclideanSpace ℝ (Fin 3) | x ∈ stateSetX ∧ 0 < x 0 ∧ 0 < x 2} := rfl

@[simp, grind =]
theorem mem_activeStateSetX_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ activeStateSetX ↔ 0 < x 0 ∧ 0 ≤ x 1 ∧ 0 < x 2 := by
  rw [activeStateSetX_def, Set.mem_ofPred_eq, mem_stateSetX_iff]
  exact ⟨fun ⟨⟨_, h1, _⟩, h0, h2⟩ ↦ ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0.le, h1, h2.le⟩, h0, h2⟩⟩

/-- Every point of `activeStateSetX` belongs to `stateSetX`. -/
theorem activeStateSetX_subset_stateSetX : activeStateSetX ⊆ stateSetX :=
  fun _ hx ↦ hx.1

/-- `activeStateSetX` is open in the subspace topology of `stateSetX`. -/
theorem isOpen_preimage_subtype_activeStateSetX :
    IsOpen ((Subtype.val : stateSetX → EuclideanSpace ℝ (Fin 3)) ⁻¹' activeStateSetX) := by
  have heq : (Subtype.val : stateSetX → EuclideanSpace ℝ (Fin 3)) ⁻¹' activeStateSetX =
      ((fun x : stateSetX ↦ (x.1 0)) ⁻¹' Ioi 0) ∩
        ((fun x : stateSetX ↦ (x.1 2)) ⁻¹' Ioi 0) := by
    ext x
    simp [mem_activeStateSetX_iff, (mem_stateSetX_iff.mp x.2).2.1]
  rw [heq]
  have hc0 : Continuous (fun x : stateSetX ↦ x.1 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  have hc2 : Continuous (fun x : stateSetX ↦ x.1 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  exact (isOpen_Ioi.preimage hc0).inter (isOpen_Ioi.preimage hc2)

/-- Within-host reproduction number `R(U) = U * β * p / (c * δ)`. -/
noncomputable def reprodNumber (r : TargetCellRates) (u : ℝ) : ℝ :=
  u * (r.beta * r.p / (r.c * r.delta))

/-- Definitional unfolding of `reprodNumber`. -/
theorem reprodNumber_def (r : TargetCellRates) (u : ℝ) :
    reprodNumber r u = u * (r.beta * r.p / (r.c * r.delta)) := rfl

/-- Initial basic reproduction number `R₀ = U₀ * β * p / (c * δ)`. -/
noncomputable def basicReprodNumber (r : TargetCellRates) (u₀ : ℝ) : ℝ :=
  reprodNumber r u₀

/-- Definitional unfolding of `basicReprodNumber`. -/
theorem basicReprodNumber_def (r : TargetCellRates) (u₀ : ℝ) :
    basicReprodNumber r u₀ = reprodNumber r u₀ := rfl

/-- Critical susceptible target-cell threshold `U_c = c * δ / (p * β)`. -/
noncomputable def criticalTargetCells (r : TargetCellRates) : ℝ :=
  r.c * r.delta / (r.p * r.beta)

/-- Definitional unfolding of `criticalTargetCells`. -/
theorem criticalTargetCells_def (r : TargetCellRates) :
    criticalTargetCells r = r.c * r.delta / (r.p * r.beta) := rfl

/-- Positivity of `U_c`. -/
theorem criticalTargetCells_pos (r : TargetCellRates) : 0 < criticalTargetCells r := by
  rw [criticalTargetCells_def]
  exact div_pos (mul_pos r.c_pos r.delta_pos) (mul_pos r.p_pos r.beta_pos)

/-- Exact ratio representation `R(u) = u / U_c`. -/
theorem reprodNumber_eq_div_criticalTargetCells (r : TargetCellRates) (u : ℝ) :
    reprodNumber r u = u / criticalTargetCells r := by
  rw [reprodNumber_def, criticalTargetCells_def]
  have hp : r.p ≠ 0 := r.p_pos.ne'
  have hβ : r.beta ≠ 0 := r.beta_pos.ne'
  have hc : r.c ≠ 0 := r.c_pos.ne'
  have hδ : r.delta ≠ 0 := r.delta_pos.ne'
  field_simp [hp, hβ, hc, hδ]

/-- Equivalence `U < U_c ↔ R(U) < 1`. -/
theorem reprodNumber_lt_one_iff (r : TargetCellRates) (u : ℝ) :
    u < criticalTargetCells r ↔ reprodNumber r u < 1 := by
  rw [reprodNumber_eq_div_criticalTargetCells, div_lt_one (criticalTargetCells_pos r)]

/-- Equivalence `U_c < U ↔ 1 < R(U)`. -/
theorem one_lt_reprodNumber_iff (r : TargetCellRates) (u : ℝ) :
    criticalTargetCells r < u ↔ 1 < reprodNumber r u := by
  rw [reprodNumber_eq_div_criticalTargetCells, one_lt_div (criticalTargetCells_pos r)]

/-- Equivalence `U = U_c ↔ R(U) = 1`. -/
theorem reprodNumber_eq_one_iff (r : TargetCellRates) (u : ℝ) :
    u = criticalTargetCells r ↔ reprodNumber r u = 1 := by
  rw [reprodNumber_eq_div_criticalTargetCells, div_eq_one_iff_eq (criticalTargetCells_pos r).ne']

/-- Within-host reproduction number under antiviral inhibitions `(η_β, η_p)`:
`U * p * (1 - η_p) * β * (1 - η_β) / (c * δ)`. -/
noncomputable def treatedReprodNumber (r : TargetCellRates) (u η_β η_p : ℝ) : ℝ :=
  u * (r.p * (1 - η_p)) * (r.beta * (1 - η_β)) / (r.c * r.delta)

/-- Definitional unfolding of `treatedReprodNumber`. -/
theorem treatedReprodNumber_def (r : TargetCellRates) (u η_β η_p : ℝ) :
    treatedReprodNumber r u η_β η_p =
      u * (r.p * (1 - η_p)) * (r.beta * (1 - η_β)) / (r.c * r.delta) := rfl

/-- Multiplicative factorization `treatedReprodNumber r u η_β η_p = (1 - η_β)(1 - η_p) R(u)`. -/
theorem treatedReprodNumber_eq_mul_reprodNumber (r : TargetCellRates) (u η_β η_p : ℝ) :
    treatedReprodNumber r u η_β η_p = (1 - η_β) * (1 - η_p) * reprodNumber r u := by
  rw [treatedReprodNumber_def, reprodNumber_def]
  ring

@[simp, grind =]
theorem reprodNumber_inhibit (r : TargetCellRates) (u η_β η_p : ℝ)
    (hβ : η_β < 1) (hp : η_p < 1) :
    reprodNumber (r.inhibit η_β η_p hβ hp) u = treatedReprodNumber r u η_β η_p := by
  rw [reprodNumber_def, treatedReprodNumber_def]
  simp [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv]

/-- Critical viral replication inhibition efficacy `η_p^c(U) = 1 - c * δ / (U * β * p)` at
target-cell count `U`. -/
noncomputable def criticalInhibitP (r : TargetCellRates) (u : ℝ) : ℝ :=
  1 - r.c * r.delta / (u * r.beta * r.p)

/-- Definitional unfolding of `criticalInhibitP`. -/
theorem criticalInhibitP_def (r : TargetCellRates) (u : ℝ) :
    criticalInhibitP r u = 1 - r.c * r.delta / (u * r.beta * r.p) := rfl

/-- Critical viral infection inhibition efficacy `η_β^c(U) = 1 - c * δ / (U * β * p)` at
target-cell count `U`. -/
noncomputable def criticalInhibitBeta (r : TargetCellRates) (u : ℝ) : ℝ :=
  1 - r.c * r.delta / (u * r.beta * r.p)

/-- Definitional unfolding of `criticalInhibitBeta`. -/
theorem criticalInhibitBeta_def (r : TargetCellRates) (u : ℝ) :
    criticalInhibitBeta r u = 1 - r.c * r.delta / (u * r.beta * r.p) := rfl

/-- Exact equality `η_β^c(U) = η_p^c(U)`. -/
@[simp, grind =]
theorem criticalInhibitBeta_eq_criticalInhibitP (r : TargetCellRates) (u : ℝ) :
    criticalInhibitBeta r u = criticalInhibitP r u := rfl

/-- Ratio representation `η_p^c(U) = 1 - U_c / U`. -/
theorem criticalInhibitP_eq_one_sub_div (r : TargetCellRates) (u : ℝ) :
    criticalInhibitP r u = 1 - criticalTargetCells r / u := by
  rw [criticalInhibitP_def, criticalTargetCells_def, div_div]
  ring_nf

/-- For `U > 0`, `η_p^c(U) < 1`. -/
theorem criticalInhibitP_lt_one (r : TargetCellRates) {u : ℝ} (hu : 0 < u) :
    criticalInhibitP r u < 1 := by
  rw [criticalInhibitP_eq_one_sub_div]
  linarith [div_pos (criticalTargetCells_pos r) hu]

/-- For `U > 0`, `0 < η_p^c(U) ↔ U_c < U`. -/
theorem criticalInhibitP_pos_iff (r : TargetCellRates) {u : ℝ} (hu : 0 < u) :
    0 < criticalInhibitP r u ↔ criticalTargetCells r < u := by
  rw [criticalInhibitP_eq_one_sub_div, sub_pos, div_lt_one hu]

/-! ### Smoothness and Local Lipschitzness of `targetCellField` -/

/-- `targetCellField r` is `C^∞` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_targetCellField (r : TargetCellRates) :
    ContDiff ℝ ⊤ (targetCellField r) := by
  have heq : targetCellField r = fun x ↦
      (-(r.beta * (EuclideanSpace.proj (0 : Fin 3) x) *
        (EuclideanSpace.proj (2 : Fin 3) x))) • basisE0 +
      (r.beta * (EuclideanSpace.proj (0 : Fin 3) x) * (EuclideanSpace.proj (2 : Fin 3) x) -
        r.delta * (EuclideanSpace.proj (1 : Fin 3) x)) • basisE1 +
      (r.p * (EuclideanSpace.proj (1 : Fin 3) x) -
        r.c * (EuclideanSpace.proj (2 : Fin 3) x)) • basisE2 := by
    ext x k
    rw [targetCellField_def, mkState_eq_smul]
    rfl
  rw [heq]
  have h0 : ContDiff ℝ ⊤ ⇑(EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ ⊤ ⇑(EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := ContinuousLinearMap.contDiff _
  have h2 : ContDiff ℝ ⊤ ⇑(EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := ContinuousLinearMap.contDiff _
  have hinf : ContDiff ℝ ⊤ (fun x ↦
      r.beta * (EuclideanSpace.proj (0 : Fin 3) x) * (EuclideanSpace.proj (2 : Fin 3) x)) :=
    (contDiff_const.mul h0).mul h2
  have hc0 : ContDiff ℝ ⊤ (fun x ↦
      (-(r.beta * (EuclideanSpace.proj (0 : Fin 3) x) *
        (EuclideanSpace.proj (2 : Fin 3) x))) • basisE0) :=
    hinf.neg.smul contDiff_const
  have hc1 : ContDiff ℝ ⊤ (fun x ↦
      (r.beta * (EuclideanSpace.proj (0 : Fin 3) x) * (EuclideanSpace.proj (2 : Fin 3) x) -
        r.delta * (EuclideanSpace.proj (1 : Fin 3) x)) • basisE1) :=
    (hinf.sub (contDiff_const.mul h1)).smul contDiff_const
  have hc2 : ContDiff ℝ ⊤ (fun x ↦
      (r.p * (EuclideanSpace.proj (1 : Fin 3) x) -
        r.c * (EuclideanSpace.proj (2 : Fin 3) x)) • basisE2) :=
    ((contDiff_const.mul h1).sub (contDiff_const.mul h2)).smul contDiff_const
  exact (hc0.add hc1).add hc2

/-- `targetCellField r` is locally Lipschitz everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem locallyLipschitzOn_targetCellField (r : TargetCellRates) :
    LocallyLipschitzOn Set.univ (targetCellField r) :=
  ((contDiff_targetCellField r).of_le (by simp)).locallyLipschitz.locallyLipschitzOn

/-! ### Solution Predicates, Spreadability, and Positivity/Boundedness -/

/-- Global forward ODE solution predicate on `[0, ∞)` for the untreated target-cell-limited
three-state system. -/
def IsUntreatedSol (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ODE.IsGlobalForwardODESol (targetCellField r) Set.univ x₀ x

/-- Definitional unfolding of `IsUntreatedSol`. -/
theorem isUntreatedSol_def (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsUntreatedSol r x₀ x = ODE.IsGlobalForwardODESol (targetCellField r) Set.univ x₀ x := rfl

@[grind =]
theorem isUntreatedSol_iff {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsUntreatedSol r x₀ x ↔ ODE.IsGlobalForwardODESol (targetCellField r) Set.univ x₀ x :=
  Iff.rfl

/-- Coordinatewise right-derivative equations on `[0, ∞)` for `IsUntreatedSol`. -/
theorem IsUntreatedSol.hasDerivWithinAt_coords {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ x τ 0) (-(r.beta * x t 0 * x t 2)) (Ici 0) t ∧
      HasDerivWithinAt (fun τ ↦ x τ 1) (r.beta * x t 0 * x t 2 - r.delta * x t 1) (Ici 0) t ∧
      HasDerivWithinAt (fun τ ↦ x τ 2) (r.p * x t 1 - r.c * x t 2) (Ici 0) t := by
  have hd := hx.hasDerivWithinAt ht
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hd
    convert h0 using 1 <;> rfl
  · have h1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hd
    convert h1 using 1 <;> rfl
  · have h2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hd
    convert h2 using 1 <;> rfl

/-- Coordinatewise two-sided derivatives on `(0, ∞)` for `IsUntreatedSol`. -/
theorem IsUntreatedSol.hasDerivAt_coords {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ x τ 0) (-(r.beta * x t 0 * x t 2)) t ∧
      HasDerivAt (fun τ ↦ x τ 1) (r.beta * x t 0 * x t 2 - r.delta * x t 1) t ∧
      HasDerivAt (fun τ ↦ x τ 2) (r.p * x t 1 - r.c * x t 2) t := by
  have hd := hx.hasDerivAt ht
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    convert h0 using 1 <;> rfl
  · have h1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    convert h1 using 1 <;> rfl
  · have h2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    convert h2 using 1 <;> rfl

/-- Coordinatewise two-sided derivatives on `(0, T)` for a local forward solution on `[0, T]`. -/
private theorem hasDerivAt_coords_of_local {r : TargetCellRates}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (targetCellField r) Set.univ x₀ T x) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ x τ 0) (-(r.beta * x t 0 * x t 2)) t ∧
      HasDerivAt (fun τ ↦ x τ 1) (r.beta * x t 0 * x t 2 - r.delta * x t 1) t ∧
      HasDerivAt (fun τ ↦ x τ 2) (r.p * x t 1 - r.c * x t 2) t := by
  have hd := hx.hasDerivAt ht
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    convert h0 using 1 <;> rfl
  · have h1 := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    convert h1 using 1 <;> rfl
  · have h2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
    convert h2 using 1 <;> rfl

/-- Within-host viral spreadability: the virus spreads in the host for `t ≥ 0` if
`deriv (fun τ ↦ x τ 2) t > 0` for some `t > 0`. -/
def Spreads (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ t > (0 : ℝ), 0 < deriv (fun τ ↦ x τ 2) t

/-- Definitional unfolding of `Spreads`. -/
theorem spreads_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Spreads x = (∃ t > (0 : ℝ), 0 < deriv (fun τ ↦ x τ 2) t) := rfl

@[grind =]
theorem spreads_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Spreads x ↔ ∃ t > (0 : ℝ), 0 < deriv (fun τ ↦ x τ 2) t := Iff.rfl

/-- Within-host viral clearance: the virus is cleared for `t ≥ 0` if it does not spread. -/
def Cleared (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop := ¬ Spreads x

/-- Definitional unfolding of `Cleared`. -/
theorem cleared_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Cleared x = ¬ Spreads x := rfl

@[grind =]
theorem cleared_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Cleared x ↔ ∀ t > (0 : ℝ), deriv (fun τ ↦ x τ 2) t ≤ 0 := by
  simp [cleared_def, spreads_def]

/-! ### Forward Invariance, Boundedness, and Global Well-Posedness -/

private theorem hasDerivAt_sq_min_zero_local (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]
        exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

private theorem is_const_of_deriv_eq_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) :
    ∀ ⦃s₁ s₂⦄, s₁ ∈ Icc a b → s₂ ∈ Icc a b → f s₁ = f s₂ := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
    (fun s hs ↦ (hfd s (by simpa [interior_Icc] using hs)).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun s hs ↦ (hfd s (by simpa [interior_Icc] using hs)).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl)
  intro s₁ s₂ h1 h2
  rcases le_total s₁ s₂ with hle | hle
  · exact le_antisymm (hm h1 h2 hle) (ha h1 h2 hle)
  · exact le_antisymm (ha h2 h1 hle) (hm h2 h1 hle)

private theorem targetCells_eq_exp_of_local (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (targetCellField r) Set.univ x₀ T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    x t 0 = x₀ 0 * Real.exp (-(∫ s in (0 : ℝ)..t, r.beta * x s 2)) := by
  have hx_cont : ContinuousOn x (Icc 0 T) := hx.continuousOn
  have hv_cont : ContinuousOn (fun s ↦ r.beta * x s 2) (Icc 0 T) :=
    continuousOn_const.mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx_cont)
  let Q : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, r.beta * x τ 2
  have hQ_int : ∀ s ∈ Icc 0 T, IntervalIntegrable (fun τ ↦ r.beta * x τ 2) volume 0 s :=
    fun s hs ↦ (hv_cont.mono (by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hQ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt Q (r.beta * x s 2) s := fun s hs ↦ by
    refine intervalIntegral.integral_hasDerivAt_right (hQ_int s (Ioo_subset_Icc_self hs)) ?_ ?_
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hv_cont.mono Ioo_subset_Icc_self) s hs
    · exact (hv_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs)
  let P : ℝ → ℝ := fun s ↦ x s 0 * Real.exp (Q s)
  have hP_cont : ContinuousOn P (Icc 0 T) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx_cont).mul
      (Real.continuous_exp.comp_continuousOn
        (by
          have hv_u : ContinuousOn (fun s ↦ r.beta * x s 2) (uIcc 0 T) := by
            rwa [uIcc_of_le hx.nonneg]
          simpa only [uIcc_of_le hx.nonneg] using
            (intervalIntegral.continuousOn_primitive_interval' hv_u.intervalIntegrable
              left_mem_uIcc)))
  have hP_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt P 0 s := fun s hs ↦ by
    have hd0 := (hasDerivAt_coords_of_local hx hs).1
    have hmul := hd0.mul (hQ_deriv s hs).exp
    convert hmul using 1
    ring
  have hP_const := is_const_of_deriv_eq_zero_Icc hP_cont hP_deriv (left_mem_Icc.mpr hx.nonneg) ht
  have hP0 : P 0 = x₀ 0 := by simp [P, Q, hx.apply_zero]
  have hPt : x t 0 * Real.exp (Q t) = x₀ 0 := by
    simpa [P, hP0] using hP_const.symm
  have hmul := congrArg (· * Real.exp (-(Q t))) hPt
  simpa only [Q, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] using hmul

private theorem mem_stateSetX_of_local (r : TargetCellRates)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ stateSetX) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (targetCellField r) Set.univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ stateSetX := by
  have hx₀_nonneg := mem_stateSetX_iff.mp hx₀
  have hu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ x t 0 := fun t ht ↦ by
    rw [targetCells_eq_exp_of_local r hx ht]
    exact mul_nonneg hx₀_nonneg.1 (Real.exp_pos _).le
  have hx_cont : ContinuousOn x (Icc 0 T) := hx.continuousOn
  have h0_cont : ContinuousOn (fun s ↦ x s 0) (Icc 0 T) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx_cont
  obtain ⟨Umax, hUmax⟩ := isCompact_Icc.exists_bound_of_continuousOn h0_cont
  have hU_nonneg : 0 ≤ Umax :=
    (norm_nonneg (x 0 0)).trans (hUmax 0 ⟨le_rfl, hx.nonneg⟩)
  let E : ℝ → ℝ := fun s ↦ (min (x s 1) 0) ^ 2 + (min (x s 2) 0) ^ 2
  have h1_cont : ContinuousOn (fun s ↦ x s 1) (Icc 0 T) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx_cont
  have h2_cont : ContinuousOn (fun s ↦ x s 2) (Icc 0 T) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx_cont
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    change ContinuousOn (fun s ↦ (min (x s 1) 0) ^ 2 + (min (x s 2) 0) ^ 2) (Icc 0 T)
    fun_prop
  have hE_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt E
      (2 * min (x s 1) 0 * (r.beta * x s 0 * x s 2 - r.delta * x s 1) +
        2 * min (x s 2) 0 * (r.p * x s 1 - r.c * x s 2)) s := fun s hs ↦ by
    have hc := hasDerivAt_coords_of_local hx hs
    exact ((hasDerivAt_sq_min_zero_local (x s 1)).comp s hc.2.1).add
      ((hasDerivAt_sq_min_zero_local (x s 2)).comp s hc.2.2)
  have hE0 : E 0 = 0 := by
    simp [E, hx.apply_zero, min_eq_right hx₀_nonneg.2.1, min_eq_right hx₀_nonneg.2.2]
  let C : ℝ := 2 * (r.beta * Umax + r.p)
  have hE_le : ∀ s ∈ Ioo 0 T, deriv E s ≤ C * E s := fun s hs ↦ by
    rw [(hE_deriv s hs).deriv]
    set a : ℝ := min (x s 1) 0
    set b : ℝ := min (x s 2) 0
    have ha_nonpos : a ≤ 0 := min_le_right _ _
    have hb_nonpos : b ≤ 0 := min_le_right _ _
    have hu_s : 0 ≤ x s 0 := hu_nonneg s (Ioo_subset_Icc_self hs)
    have hu_le : x s 0 ≤ Umax := by
      have hn := hUmax s (Ioo_subset_Icc_self hs)
      rwa [Real.norm_of_nonneg hu_s] at hn
    have ha_mul : a * x s 1 = a ^ 2 := by
      rcases le_total (x s 1) 0 with h1 | h1
      · simp [a, min_eq_left h1, sq]
      · simp [a, min_eq_right h1]
    have hb_mul : b * x s 2 = b ^ 2 := by
      rcases le_total (x s 2) 0 with h2 | h2
      · simp [b, min_eq_left h2, sq]
      · simp [b, min_eq_right h2]
    have hterm1 : a * (r.beta * x s 0 * x s 2) ≤ (r.beta * Umax) * (a * b) := by
      have hxb : x s 2 ≥ b := min_le_left _ _
      have hab_nonneg : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos ha_nonpos hb_nonpos
      calc a * (r.beta * x s 0 * x s 2)
          ≤ a * (r.beta * x s 0 * b) :=
            mul_le_mul_of_nonpos_left
              (mul_le_mul_of_nonneg_left hxb (mul_nonneg r.beta_pos.le hu_s)) ha_nonpos
        _ = (r.beta * x s 0) * (a * b) := by ring
        _ ≤ (r.beta * Umax) * (a * b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le r.beta_pos.le) hab_nonneg
    have hterm2 : b * (r.p * x s 1) ≤ r.p * (a * b) := by
      have hxa : x s 1 ≥ a := min_le_left _ _
      calc b * (r.p * x s 1) ≤ b * (r.p * a) :=
            mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hxa r.p_pos.le) hb_nonpos
        _ = r.p * (a * b) := by ring
    have h_ab_sq : a * b ≤ a ^ 2 + b ^ 2 := by
      linarith [two_mul_le_add_sq a b, sq_nonneg a, sq_nonneg b]
    have hdelta_term : 0 ≤ r.delta * a ^ 2 := mul_nonneg r.delta_pos.le (sq_nonneg _)
    have hc_term : 0 ≤ r.c * b ^ 2 := mul_nonneg r.c_pos.le (sq_nonneg _)
    have hC_nonneg : 0 ≤ 2 * (r.beta * Umax + r.p) := by
      nlinarith [r.beta_pos, r.p_pos, hU_nonneg]
    calc 2 * a * (r.beta * x s 0 * x s 2 - r.delta * x s 1) +
          2 * b * (r.p * x s 1 - r.c * x s 2)
        = 2 * (a * (r.beta * x s 0 * x s 2)) - 2 * r.delta * (a * x s 1) +
            2 * (b * (r.p * x s 1)) - 2 * r.c * (b * x s 2) := by ring
      _ ≤ 2 * ((r.beta * Umax) * (a * b)) - 2 * r.delta * a ^ 2 +
            2 * (r.p * (a * b)) - 2 * r.c * b ^ 2 := by
          rw [ha_mul, hb_mul]
          linarith
      _ ≤ 2 * (r.beta * Umax + r.p) * (a * b) := by linarith
      _ ≤ C * E s := mul_le_mul_of_nonneg_left h_ab_sq hC_nonneg
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun s hs ↦ (hE_deriv s hs).differentiableAt) hE0
    (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hE_le
  intro t ht
  rw [mem_stateSetX_iff]
  have hEt : E t = 0 := hE_zero ht
  have h1z : (min (x t 1) 0) ^ 2 = 0 := by
    have hle : (min (x t 1) 0) ^ 2 ≤ 0 := by linarith [sq_nonneg (min (x t 2) 0), hEt]
    exact le_antisymm hle (sq_nonneg _)
  have h2z : (min (x t 2) 0) ^ 2 = 0 := by
    have hle : (min (x t 2) 0) ^ 2 ≤ 0 := by linarith [sq_nonneg (min (x t 1) 0), hEt]
    exact le_antisymm hle (sq_nonneg _)
  exact ⟨hu_nonneg t ht, min_eq_right_iff.mp (sq_eq_zero_iff.mp h1z),
    min_eq_right_iff.mp (sq_eq_zero_iff.mp h2z)⟩

private theorem bounds_of_local (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (targetCellField r) Set.univ x₀ T x) :
    ∀ t ∈ Icc 0 T,
      x t 0 + x t 1 ≤ x₀ 0 + x₀ 1 ∧
        x t 2 ≤ max (x₀ 2) (r.p * (x₀ 0 + x₀ 1) / r.c) := by
  have hX : ∀ t ∈ Icc 0 T, x t ∈ stateSetX := mem_stateSetX_of_local r hx₀ hx
  let S : ℝ → ℝ := fun s ↦ x s 0 + x s 1
  have hS_cont : ContinuousOn S (Icc 0 T) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn).add
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
  have hS_anti : AntitoneOn S (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hS_cont
      (f' := fun s ↦ -(r.delta * x s 1)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have h01 := hasDerivAt_coords_of_local hx hs
      convert (h01.1.add h01.2.1).hasDerivWithinAt using 1
      ring
    · intro s hs
      rw [interior_Icc] at hs
      have h1nn := (mem_stateSetX_iff.mp (hX s (Ioo_subset_Icc_self hs))).2.1
      exact neg_nonpos.mpr (mul_nonneg r.delta_pos.le h1nn)
  have hS_le : ∀ t ∈ Icc 0 T, x t 0 + x t 1 ≤ x₀ 0 + x₀ 1 := fun t ht ↦ by
    have hle := hS_anti ⟨le_rfl, hx.nonneg⟩ ht ht.1
    simpa [S, hx.apply_zero] using hle
  let M₂ : ℝ := max (x₀ 2) (r.p * (x₀ 0 + x₀ 1) / r.c)
  have hV_cont : ContinuousOn (fun s ↦ x s 2) (Icc 0 T) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn
  have hV_ico : ∀ s ∈ Ico 0 T, x s 2 ≤ M₂ := fun s hs ↦ by
    have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero
      (V := fun τ ↦ x τ 2) (V' := fun τ ↦ r.p * x τ 1 - r.c * x τ 2)
      (c := r.p * (x₀ 0 + x₀ 1)) r.c_pos (hV_cont.mono Ico_subset_Icc_self)
      (fun τ hτ ↦ by
        have hd2 := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt τ
          (hx.hasDerivWithinAt_Ici hτ)
        convert hd2 using 1 <;> rfl)
      (fun τ hτ ↦ by
        have hsτ := hS_le τ (Ico_subset_Icc_self hτ)
        have hnnτ := mem_stateSetX_iff.mp (hX τ (Ico_subset_Icc_self hτ))
        have h1_le : x τ 1 ≤ x₀ 0 + x₀ 1 := by linarith [hnnτ.1]
        linarith [mul_le_mul_of_nonneg_left h1_le r.p_pos.le])
      hs
    have h_exp_nn : 0 ≤ Real.exp (-r.c * s) := (Real.exp_pos _).le
    have h_exp_le : Real.exp (-r.c * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [r.c_pos, hs.1])
    have h_div : r.p * (x₀ 0 + x₀ 1) / r.c ≤ M₂ := le_max_right _ _
    have h_v0 : x₀ 2 ≤ M₂ := le_max_left _ _
    have h_conv : x 0 2 * Real.exp (-r.c * s) +
        r.p * (x₀ 0 + x₀ 1) / r.c * (1 - Real.exp (-r.c * s)) ≤ M₂ := by
      rw [hx.apply_zero]
      nlinarith
    exact hgr.trans h_conv
  intro t ht
  refine ⟨hS_le t ht, ?_⟩
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · rw [ht_eq]
    rcases eq_or_lt_of_le hx.nonneg with hT0 | hTpos
    · rw [← hT0, hx.apply_zero]
      exact le_max_left _ _
    · have hlim : Tendsto (fun s ↦ x s 2) (𝓝[Ico 0 T] T) (𝓝 (x T 2)) :=
        (hV_cont T ⟨hx.nonneg, le_rfl⟩).mono_left (nhdsWithin_mono T Ico_subset_Icc_self)
      have _ : (𝓝[Ico (0 : ℝ) T] T).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hTpos]
        infer_instance
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hV_ico)
  · exact hV_ico t ⟨ht.1, ht_lt⟩

/-- Compact trapping bound for local forward solutions starting in `X`: every local solution stays
in `ODE.boxCube (Fin 3) 0 M` where
`M = max (x₀ 0 + x₀ 1) (max (x₀ 2) (r.p * (x₀ 0 + x₀ 1) / r.c))`. -/
theorem mem_boxCube_of_local (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsLocalForwardODESol (targetCellField r) Set.univ x₀ T x) :
    ∀ t ∈ Icc 0 T,
      x t ∈ ODE.boxCube (Fin 3) 0 (max (x₀ 0 + x₀ 1) (max (x₀ 2) (r.p * (x₀ 0 + x₀ 1) / r.c))) := by
  have hX := mem_stateSetX_of_local r hx₀ hx
  have hB := bounds_of_local r hx₀ hx
  intro t ht k
  have hnn := mem_stateSetX_iff.mp (hX t ht)
  have ⟨hSt, hVt⟩ := hB t ht
  fin_cases k
  · exact ⟨hnn.1, (by linarith [hnn.2.1, hSt] : x t 0 ≤ x₀ 0 + x₀ 1).trans (le_max_left _ _)⟩
  · exact ⟨hnn.2.1, (by linarith [hnn.1, hSt] : x t 1 ≤ x₀ 0 + x₀ 1).trans (le_max_left _ _)⟩
  · exact ⟨hnn.2.2, hVt.trans (le_max_right _ _)⟩

private theorem isCompact_boxCube_finThree (l u : ℝ) :
    IsCompact (ODE.boxCube (Fin 3) l u) := by
  refine Metric.isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 3) l u) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt 3 * max |l| |u|, fun x hx ↦ ?_⟩
  rw [ODE.mem_boxCube_iff] at hx
  have hcoord : ∀ i : Fin 3, (x i) ^ 2 ≤ (max |l| |u|) ^ 2 := fun i ↦ by
    have habs : |x i| ≤ max |l| |u| := abs_le.mpr
      ⟨(neg_le.mp ((neg_le_abs l).trans (le_max_left _ _))).trans (hx i).1,
       (hx i).2.trans ((le_abs_self u).trans (le_max_right _ _))⟩
    rw [← sq_abs (x i)]
    exact sq_le_sq' (by linarith [abs_nonneg (x i), le_max_left |l| |u|, abs_nonneg l]) habs
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * max |l| |u|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ∑ i : Fin 3, (x i) ^ 2 ≤ ∑ _i : Fin 3, (max |l| |u|) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 3 * (max |l| |u|) ^ 2 := by simp
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Global existence and uniqueness** of forward ODE solutions to the target-cell-limited
three-state system for every initial condition `x₀ ∈ stateSetX`, remaining in `stateSetX`. -/
theorem existsUnique_untreatedSol (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), IsUntreatedSol r x₀ x ∧
      (∀ t ≥ 0, x t ∈ stateSetX) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), IsUntreatedSol r x₀ y → EqOn y x (Ici 0) := by
  let M : ℝ := max (x₀ 0 + x₀ 1) (max (x₀ 2) (r.p * (x₀ 0 + x₀ 1) / r.c))
  let K : Set (EuclideanSpace ℝ (Fin 3)) := ODE.boxCube (Fin 3) 0 M
  have hK_compact : IsCompact K := isCompact_boxCube_finThree 0 M
  have hx₀_nn := mem_stateSetX_iff.mp hx₀
  have hx₀K : x₀ ∈ K := by
    intro k
    fin_cases k
    · exact ⟨hx₀_nn.1, (by linarith [hx₀_nn.2.1] : x₀ 0 ≤ x₀ 0 + x₀ 1).trans (le_max_left _ _)⟩
    · exact ⟨hx₀_nn.2.1, (by linarith [hx₀_nn.1] : x₀ 1 ≤ x₀ 0 + x₀ 1).trans (le_max_left _ _)⟩
    · exact ⟨hx₀_nn.2.2, (le_max_left _ _).trans (le_max_right _ _)⟩
  obtain ⟨x, hx, hxK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_targetCellField r) hK_compact (subset_univ K) hx₀K
    (fun _ _ _ hy t ht ↦ mem_boxCube_of_local r hx₀ hy t ht)
  refine ⟨x, hx, fun t ht ↦ ?_, huniq⟩
  rw [mem_stateSetX_iff]
  have hxt := hxK t ht
  exact ⟨(hxt 0).1, (hxt 1).1, (hxt 2).1⟩

/-- Canonical global forward solution of the untreated target-cell-limited ODE starting at `x₀`
(for `x₀ ∈ stateSetX`, and constant `x₀` otherwise). -/
noncomputable def untreatedSol (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  let _ := Classical.propDecidable
  if hx₀ : x₀ ∈ stateSetX then Classical.choose (existsUnique_untreatedSol r hx₀)
  else fun _ ↦ x₀

/-- Definitional unfolding of `untreatedSol`. -/
theorem untreatedSol_def (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    untreatedSol r x₀ =
      let _ := Classical.propDecidable
      if hx₀ : x₀ ∈ stateSetX then Classical.choose (existsUnique_untreatedSol r hx₀)
      else fun _ ↦ x₀ := rfl

/-- `untreatedSol r x₀` is the unique global forward solution in `stateSetX` for `x₀ ∈ stateSetX`.
-/
theorem untreatedSol_spec (r : TargetCellRates) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) :
    IsUntreatedSol r x₀ (untreatedSol r x₀) ∧
      (∀ t ≥ 0, untreatedSol r x₀ t ∈ stateSetX) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), IsUntreatedSol r x₀ y →
        EqOn y (untreatedSol r x₀) (Ici 0) := by
  classical
  rw [untreatedSol_def, dite_eq_left hx₀]
  exact Classical.choose_spec (existsUnique_untreatedSol r hx₀)

/-- Uniqueness bridge identifying any global forward solution `y` with `untreatedSol r x₀`. -/
theorem IsUntreatedSol.eqOn_untreatedSol {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : IsUntreatedSol r x₀ y) :
    EqOn y (untreatedSol r x₀) (Ici 0) :=
  (untreatedSol_spec r hx₀).2.2 y hy

@[simp]
theorem untreatedSol_zero (r : TargetCellRates) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    untreatedSol r x₀ 0 = x₀ := by
  classical
  rw [untreatedSol_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_untreatedSol r h)).1.apply_zero
  · rfl

/-! ### Positivity, Monotonicity, Boundedness, and First Integral -/

/-- Any global forward solution starting in `stateSetX` stays in `stateSetX` for all `t ≥ 0`. -/
theorem IsUntreatedSol.mem_stateSetX {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ stateSetX :=
  mem_stateSetX_of_local r hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Exponential representation of `U(t)` for any global forward solution. -/
theorem IsUntreatedSol.targetCells_eq_exp {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t 0 = x₀ 0 * Real.exp (-(∫ s in (0 : ℝ)..t, r.beta * x s 2)) :=
  targetCells_eq_exp_of_local r (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- If `U₀ > 0`, then `U(t) > 0` for all `t ≥ 0`. -/
theorem IsUntreatedSol.targetCells_pos {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) (hu₀ : 0 < x₀ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < x t 0 := by
  rw [hx.targetCells_eq_exp ht]
  exact mul_pos hu₀ (Real.exp_pos _)

/-- Exponential lower bound `V(t) ≥ V₀ * exp (-c * t)` along solutions in `stateSetX`, ensuring
`V(t) > 0` for all `t ≥ 0` whenever `V₀ > 0`. -/
theorem IsUntreatedSol.virusLoad_ge_mul_exp {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t : ℝ} (ht : 0 ≤ t) : x₀ 2 * Real.exp (-r.c * t) ≤ x t 2 := by
  have hcont : ContinuousOn (fun s ↦ x s 2) (Icc 0 t) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
      (hx.continuousOn.mono Icc_subset_Ici_self)
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
    (f := fun s ↦ x s 2) (f' := fun s ↦ r.p * x s 1 - r.c * x s 2) (q := fun _ ↦ r.c)
    ht hcont continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hx.hasDerivAt_coords hs.1).2.2)
    (fun s hs ↦ by
      have hnn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ hs.1.le)
      dsimp only
      linarith [mul_nonneg r.p_pos.le hnn.2.1])
  simpa [hx.apply_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using hcmp

/-- If `x₀ ∈ activeStateSetX`, then `V(t) > 0` for all `t ≥ 0`. -/
theorem IsUntreatedSol.virusLoad_pos {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ activeStateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t : ℝ} (ht : 0 ≤ t) : 0 < x t 2 :=
  lt_of_lt_of_le (mul_pos (mem_activeStateSetX_iff.mp hx₀).2.2 (Real.exp_pos _))
    (hx.virusLoad_ge_mul_exp (activeStateSetX_subset_stateSetX hx₀) ht)

/-- If `x₀ ∈ activeStateSetX`, then `I(t) > 0` for all `t > 0`. -/
theorem IsUntreatedSol.infectedCells_pos {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ activeStateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t : ℝ} (ht : 0 < t) : 0 < x t 1 := by
  let g : ℝ → ℝ := fun s ↦ x s 1 * Real.exp (r.delta * s)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
      (hx.continuousOn.mono Icc_subset_Ici_self)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_mono : StrictMonoOn g (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hg_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hd1 := (hx.hasDerivAt_coords hs.1).2.1
    have hd_exp : HasDerivAt (fun τ ↦ Real.exp (r.delta * τ))
        (r.delta * Real.exp (r.delta * s)) s :=
      (((hasDerivAt_id' s).const_mul r.delta).exp).congr_deriv (by ring)
    have hd_g : HasDerivAt g (r.beta * x s 0 * x s 2 * Real.exp (r.delta * s)) s := by
      convert hd1.mul hd_exp using 1
      ring
    rw [hd_g.deriv]
    have hu_pos := hx.targetCells_pos (mem_activeStateSetX_iff.mp hx₀).1 hs.1.le
    exact mul_pos (mul_pos (mul_pos r.beta_pos hu_pos) (hx.virusLoad_pos hx₀ hs.1.le))
      (Real.exp_pos _)
  have hg0 : 0 ≤ g 0 := by
    simp [g, hx.apply_zero, (mem_activeStateSetX_iff.mp hx₀).2.1]
  have hgt : 0 < g t := hg0.trans_lt (hg_mono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht)
  exact pos_of_mul_pos_left hgt (Real.exp_pos _).le

/-- If `x₀ ∈ activeStateSetX`, then `x t ∈ activeStateSetX` for all `t ≥ 0`. -/
theorem IsUntreatedSol.mem_activeStateSetX {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ activeStateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ activeStateSetX := by
  rw [mem_activeStateSetX_iff]
  exact ⟨hx.targetCells_pos (mem_activeStateSetX_iff.mp hx₀).1 ht,
    (mem_stateSetX_iff.mp (hx.mem_stateSetX (activeStateSetX_subset_stateSetX hx₀) ht)).2.1,
    hx.virusLoad_pos hx₀ ht⟩

/-- If `x₀ ∈ activeStateSetX`, then `U(t)` is strictly decreasing on `[0, ∞)`. -/
theorem IsUntreatedSol.strictAnti_targetCells {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ activeStateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    StrictAntiOn (fun t ↦ x t 0) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hx.hasDerivAt_coords ht).1.deriv]
  exact neg_neg_of_pos (mul_pos (mul_pos r.beta_pos
    (hx.targetCells_pos (mem_activeStateSetX_iff.mp hx₀).1 ht.le)) (hx.virusLoad_pos hx₀ ht.le))

/-- If `x₀ ∈ stateSetX`, then `U(t)` is antitone on `[0, ∞)`. -/
theorem IsUntreatedSol.antitone_targetCells {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) :
    AntitoneOn (fun t ↦ x t 0) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
    (f' := fun t ↦ -(r.beta * x t 0 * x t 2))
    (fun t ht ↦ (hx.hasDerivAt_coords (by simpa [interior_Ici] using ht)).1.hasDerivWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have hnn := mem_stateSetX_iff.mp (hx.mem_stateSetX hx₀ ht.le)
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg r.beta_pos.le hnn.1) hnn.2.2)

/-- Uniform bounds along any global solution in `stateSetX`: `U(t) + I(t) ≤ U₀ + I₀` and
`V(t) ≤ max V₀ (p * (U₀ + I₀) / c)`. -/
theorem IsUntreatedSol.bounds {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ stateSetX) {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 ≤ x₀ 0 + x₀ 1 ∧
      x t 2 ≤ max (x₀ 2) (r.p * (x₀ 0 + x₀ 1) / r.c) :=
  bounds_of_local r hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Exact conserved first integral** along any global solution starting with `0 < x₀ 0`:
`U(t) + I(t) + (δ / p) * V(t) - U_c * log (U(t)) = U₀ + I₀ + (δ / p) * V₀ - U_c * log (U₀)`. -/
theorem IsUntreatedSol.firstIntegral_eq {r : TargetCellRates} {x₀ : EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsUntreatedSol r x₀ x) (hu₀ : 0 < x₀ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 + (r.delta / r.p) * x t 2 - criticalTargetCells r * Real.log (x t 0) =
      x₀ 0 + x₀ 1 + (r.delta / r.p) * x₀ 2 - criticalTargetCells r * Real.log (x₀ 0) := by
  let H : ℝ → ℝ := fun s ↦
    x s 0 + x s 1 + (r.delta / r.p) * x s 2 - criticalTargetCells r * Real.log (x s 0)
  have hH_cont : ContinuousOn H (Icc 0 t) := by
    have h0 : ContinuousOn (fun s ↦ x s 0) (Icc 0 t) :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn
        (hx.continuousOn.mono Icc_subset_Ici_self)
    have h1 : ContinuousOn (fun s ↦ x s 1) (Icc 0 t) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
        (hx.continuousOn.mono Icc_subset_Ici_self)
    have h2 : ContinuousOn (fun s ↦ x s 2) (Icc 0 t) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
        (hx.continuousOn.mono Icc_subset_Ici_self)
    have hlog : ContinuousOn (fun s ↦ Real.log (x s 0)) (Icc 0 t) :=
      Real.continuousOn_log.comp h0 fun s hs ↦ (hx.targetCells_pos hu₀ hs.1).ne'
    exact ((h0.add h1).add (continuousOn_const.mul h2)).sub (continuousOn_const.mul hlog)
  have hH_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt H 0 s := fun s hs ↦ by
    have hc := hx.hasDerivAt_coords hs.1
    have hus : x s 0 ≠ 0 := (hx.targetCells_pos hu₀ hs.1.le).ne'
    have hlog_d : HasDerivAt (fun τ ↦ Real.log (x τ 0)) (-(r.beta * x s 0 * x s 2) / x s 0) s :=
      hc.1.log hus
    have hd := ((hc.1.add hc.2.1).add (hc.2.2.const_mul (r.delta / r.p))).sub
      (hlog_d.const_mul (criticalTargetCells r))
    convert hd using 1
    rw [criticalTargetCells_def]
    have hp : r.p ≠ 0 := r.p_pos.ne'
    have hβ : r.beta ≠ 0 := r.beta_pos.ne'
    field_simp [hp, hβ, hus]
    ring
  have hH_const := is_const_of_deriv_eq_zero_Icc hH_cont hH_deriv ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simpa [H, hx.apply_zero] using hH_const.symm

end Papers.arxiv_2012_15585
