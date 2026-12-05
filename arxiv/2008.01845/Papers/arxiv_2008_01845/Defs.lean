module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isam Al-Darabsah, Sue Ann Campbell,
   "M-current Induced Bogdanov-Takens Bifurcation and Switching of Neuron Excitability Class",
   arXiv:2008.01845 (v1), https://arxiv.org/abs/2008.01845. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# General Conductance-Based Neuron Models with M-Current: Definitions

Core definitions and basic API for the general conductance-based neuron model with an
acetylcholine-sensitive M-current studied in `arXiv:2008.01845v1`
(`AC_II__R1.tex`).

## Main declarations

- `IonicChannel`, `ionicCurrentOfChannels`: ionic current built from conductance channels with
  gating products (Section 2, Eq. (1)).
- `ConductanceModel`: general conductance-based neuron model with parameters `(C_M, I_app, g_L,
  V_L, g_M, V_K)` and voltage-dependent activation/time-constant functions (Section 2,
  Eqs. (1)–(2)).
- `StateIdx`, `State`, `vIdx`, `wIdx`, `aIdx`, `stateV`, `stateW`, `stateA`, `mkState`:
  canonical state space `(Unit ⊕ Option ι) → ℝ` matching the block decomposition `(V, (w, a))`.
- `ConductanceModel.vectorField`, `ConductanceModel.unscaledVectorField`: scaled and unscaled ODE
  vector fields and their time-scaling equivalence (`hasDerivAt_time_rescale`).
- `ConductanceModel.equilibriumState`, `ConductanceModel.I_ion_inf`, `ConductanceModel.I_inf`,
  `ConductanceModel.U_func`: steady-state $I\text{--}V$ curve and equilibrium characterization
  (Eqs. (3)–(5)).
- `ConductanceModel.jacobianCLM`, `ConductanceModel.jacobianMatrix`, `hessianMatrix`,
  `ConductanceModel.quadraticMap`: Fréchet Jacobian and second-derivative bilinear map $G$.
- `ConductanceModel.btConA1`, `ConductanceModel.btConA2`, `ConductanceModel.btNonDegeneracy`,
  `ConductanceModel.IsOrdinaryBTPoint`, `IsJordanQuadruple`, `IsBiorthogonal`,
  `ConductanceModel.alpha2`, `ConductanceModel.beta2`: Bogdanov–Takens and
  Bogdanov–Takens–Cusp bifurcation quantities (Sections 3 and 3.1).
- `ConductanceModel.X1`, `X2`, `Y1`, `Y2`, `Z1`, `Z2`: algebraic parameterization functions
  (Section 4, Eqs. (21)–(23)).

## Source correspondence

- `AC_II__R1.tex` (`arXiv:2008.01845v1`): Section 2 (Eqs. (1)–(4)), Section 3 (Eqs. (5)–(7),
  (18)–(19)), and Section 4 (Eqs. (21)–(23)).

## Formalization notes

None in this definitions file; see `README.md` (`## Formalization Notes`) for discrepancies in
Theorems 3.1, 3.2, and Remark 3.1.
-/

namespace Papers.arxiv_2008_01845

open scoped Matrix

universe u

/-- Index type for the state vector `(V, w, a)` of a conductance-based neuron model,
split as `Unit ⊕ Option ι` so block matrices match `(V; (w, a))` directly. -/
public abbrev StateIdx (ι : Type u) := Unit ⊕ Option ι

/-- State space `(V, w, a)` of a conductance-based neuron model. -/
public abbrev State (ι : Type u) := StateIdx ι → ℝ

/-- Coordinate index of the membrane potential `V`. -/
@[expose] public def vIdx {ι : Type u} : StateIdx ι := Sum.inl ()

/-- Coordinate index of the M-current gating variable `w`. -/
@[expose] public def wIdx {ι : Type u} : StateIdx ι := Sum.inr none

/-- Coordinate index of the `j`-th ionic gating variable `a_j`. -/
@[expose] public def aIdx {ι : Type u} (j : ι) : StateIdx ι := Sum.inr (some j)

public section

lemma vIdx_def {ι : Type u} : (vIdx : StateIdx ι) = Sum.inl () := by rfl

lemma wIdx_def {ι : Type u} : (wIdx : StateIdx ι) = Sum.inr none := by rfl

lemma aIdx_def {ι : Type u} (j : ι) : aIdx j = Sum.inr (some j) := by rfl

@[simp] lemma vIdx_ne_wIdx {ι : Type u} : (vIdx : StateIdx ι) ≠ wIdx := by
  simp [vIdx, wIdx]

@[simp] lemma wIdx_ne_vIdx {ι : Type u} : (wIdx : StateIdx ι) ≠ vIdx := by
  simp [vIdx, wIdx]

@[simp] lemma vIdx_ne_aIdx {ι : Type u} (j : ι) : (vIdx : StateIdx ι) ≠ aIdx j := by
  simp [vIdx, aIdx]

@[simp] lemma aIdx_ne_vIdx {ι : Type u} (j : ι) : aIdx j ≠ (vIdx : StateIdx ι) := by
  simp [vIdx, aIdx]

@[simp] lemma wIdx_ne_aIdx {ι : Type u} (j : ι) : (wIdx : StateIdx ι) ≠ aIdx j := by
  simp [wIdx, aIdx]

@[simp] lemma aIdx_ne_wIdx {ι : Type u} (j : ι) : aIdx j ≠ (wIdx : StateIdx ι) := by
  simp [wIdx, aIdx]

@[simp] lemma aIdx_inj {ι : Type u} {j k : ι} : aIdx j = aIdx k ↔ j = k := by
  simp [aIdx]

/-- Extract the membrane potential coordinate `V` from a state vector. -/
def stateV {ι : Type u} (x : State ι) : ℝ := x vIdx

/-- Extract the M-current gating variable `w` from a state vector. -/
def stateW {ι : Type u} (x : State ι) : ℝ := x wIdx

/-- Extract the vector of ionic gating variables `a` from a state vector. -/
def stateA {ι : Type u} (x : State ι) : ι → ℝ := fun j ↦ x (aIdx j)

/-- Assemble a state vector `(V, w, a)` from its voltage, M-current gate, and ionic gates. -/
def mkState {ι : Type u} (V w : ℝ) (a : ι → ℝ) : State ι :=
  Sum.elim (fun _ ↦ V) (Option.elim' w a)

lemma stateV_def {ι : Type u} (x : State ι) : stateV x = x vIdx := by rfl

lemma stateW_def {ι : Type u} (x : State ι) : stateW x = x wIdx := by rfl

lemma stateA_def {ι : Type u} (x : State ι) : stateA x = fun j ↦ x (aIdx j) := by rfl

lemma mkState_def {ι : Type u} (V w : ℝ) (a : ι → ℝ) :
    mkState V w a = Sum.elim (fun _ ↦ V) (Option.elim' w a) := by rfl

@[simp] lemma mkState_vIdx {ι : Type u} (V w : ℝ) (a : ι → ℝ) :
    mkState V w a vIdx = V := by rfl

@[simp] lemma mkState_wIdx {ι : Type u} (V w : ℝ) (a : ι → ℝ) :
    mkState V w a wIdx = w := by rfl

@[simp] lemma mkState_aIdx {ι : Type u} (V w : ℝ) (a : ι → ℝ) (j : ι) :
    mkState V w a (aIdx j) = a j := by rfl

@[simp] lemma mkState_inl {ι : Type u} (V w : ℝ) (a : ι → ℝ) (u0 : Unit) :
    mkState V w a (Sum.inl u0) = V := by rfl

@[simp] lemma mkState_inr_none {ι : Type u} (V w : ℝ) (a : ι → ℝ) :
    mkState V w a (Sum.inr none) = w := by rfl

@[simp] lemma mkState_inr_some {ι : Type u} (V w : ℝ) (a : ι → ℝ) (j : ι) :
    mkState V w a (Sum.inr (some j)) = a j := by rfl

@[simp] lemma stateV_mkState {ι : Type u} (V w : ℝ) (a : ι → ℝ) :
    stateV (mkState V w a) = V := by rfl

@[simp] lemma stateW_mkState {ι : Type u} (V w : ℝ) (a : ι → ℝ) :
    stateW (mkState V w a) = w := by rfl

@[simp] lemma stateA_mkState {ι : Type u} (V w : ℝ) (a : ι → ℝ) :
    stateA (mkState V w a) = a := by rfl

@[simp] lemma mkState_eta {ι : Type u} (x : State ι) :
    mkState (stateV x) (stateW x) (stateA x) = x := by
  funext k
  rcases k with ⟨⟩ | (_ | j) <;> rfl

lemma state_eq_iff {ι : Type u} {x y : State ι} :
    x = y ↔ stateV x = stateV y ∧ stateW x = stateW y ∧ ∀ j, stateA x j = stateA y j := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, fun _ ↦ rfl⟩
  · rintro ⟨hV, hW, hA⟩
    funext k
    rcases k with ⟨⟩ | (_ | j)
    · exact hV
    · exact hW
    · exact hA j

@[simp] lemma mkState_eq_zero_iff {ι : Type u} {V w : ℝ} {a : ι → ℝ} :
    mkState V w a = 0 ↔ V = 0 ∧ w = 0 ∧ ∀ j, a j = 0 := by
  rw [state_eq_iff]
  simp [stateV, stateW, stateA]

/-- A single ionic current channel with maximal conductance `g`, reversal potential `V_rev`,
active gating indices `gates`, gating exponents `power`, and optional instantaneous voltage
activation factor `instFactor` (identically `1` when all gates are dynamic). -/
structure IonicChannel (ι : Type u) where
  /-- Maximal conductance of the ionic channel. -/
  g : ℝ
  /-- Reversal potential of the ionic channel. -/
  V_rev : ℝ
  /-- Set of dynamic gating variables participating in the channel. -/
  gates : Finset ι
  /-- Integer exponent of each dynamic gating variable. -/
  power : ι → ℕ
  /-- Optional instantaneous voltage-dependent activation factor (default `1`). -/
  instFactor : ℝ → ℝ := fun _ ↦ 1

/-- Total ionic current `I_ion(V, a) = ∑ i, g_i (V_i - V) ρ_i(V) ∏_{j ∈ φ_i} a_j^{p_{i,j}}`
produced by a finite family of ionic channels. -/
def ionicCurrentOfChannels {κ : Type*} {ι : Type u} [Fintype κ]
    (ch : κ → IonicChannel ι) (V : ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i : κ, (ch i).g * ((ch i).V_rev - V) * (ch i).instFactor V *
    ∏ j ∈ (ch i).gates, a j ^ (ch i).power j

lemma ionicCurrentOfChannels_def {κ : Type*} {ι : Type u} [Fintype κ]
    (ch : κ → IonicChannel ι) (V : ℝ) (a : ι → ℝ) :
    ionicCurrentOfChannels ch V a =
      ∑ i : κ, (ch i).g * ((ch i).V_rev - V) * (ch i).instFactor V *
        ∏ j ∈ (ch i).gates, a j ^ (ch i).power j := by rfl

/-- General conductance-based neuron model with an acetylcholine-sensitive M-current. -/
structure ConductanceModel (ι : Type u) where
  /-- Membrane capacitance `C_M` (also written `C_m`). -/
  C_M : ℝ
  /-- Applied external current `I_app`. -/
  I_app : ℝ
  /-- Leak conductance `g_L`. -/
  g_L : ℝ
  /-- Leak reversal potential `V_L`. -/
  V_L : ℝ
  /-- Maximal conductance `g_M` of the M-current. -/
  g_M : ℝ
  /-- Potassium / M-current reversal potential `V_K`. -/
  V_K : ℝ
  /-- Remaining voltage- and gate-dependent ionic current `I_ion(V, a)`. -/
  I_ion : ℝ → (ι → ℝ) → ℝ
  /-- Steady-state activation `w_∞(V)` of the M-current gating variable. -/
  w_inf : ℝ → ℝ
  /-- Voltage-dependent time constant `r(V)` of the M-current gating variable. -/
  r : ℝ → ℝ
  /-- Steady-state activations `a_{j,∞}(V)` of the remaining gating variables. -/
  a_inf : ι → ℝ → ℝ
  /-- Voltage-dependent time constants `τ_j(V)` of the remaining gating variables. -/
  tau : ι → ℝ → ℝ

namespace ConductanceModel

variable {ι : Type u}

/-- Update the applied current `I_app` while keeping all other model data fixed. -/
def withAppCurrent (m : ConductanceModel ι) (I_app' : ℝ) : ConductanceModel ι :=
  { m with I_app := I_app' }

/-- Update the maximal M-current conductance `g_M` while keeping all other model data fixed. -/
def withGM (m : ConductanceModel ι) (g_M' : ℝ) : ConductanceModel ι :=
  { m with g_M := g_M' }

/-- Update the leak conductance `g_L` while keeping all other model data fixed. -/
def withGL (m : ConductanceModel ι) (g_L' : ℝ) : ConductanceModel ι :=
  { m with g_L := g_L' }

/-- Update the membrane capacitance `C_M` while keeping all other model data fixed. -/
def withCM (m : ConductanceModel ι) (C_M' : ℝ) : ConductanceModel ι :=
  { m with C_M := C_M' }

@[simp] lemma withAppCurrent_C_M (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).C_M = m.C_M := by rfl
@[simp] lemma withAppCurrent_I_app (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).I_app = I := by rfl
@[simp] lemma withAppCurrent_g_L (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).g_L = m.g_L := by rfl
@[simp] lemma withAppCurrent_V_L (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).V_L = m.V_L := by rfl
@[simp] lemma withAppCurrent_g_M (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).g_M = m.g_M := by rfl
@[simp] lemma withAppCurrent_V_K (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).V_K = m.V_K := by rfl
@[simp] lemma withAppCurrent_I_ion (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).I_ion = m.I_ion := by rfl
@[simp] lemma withAppCurrent_w_inf (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).w_inf = m.w_inf := by rfl
@[simp] lemma withAppCurrent_r (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).r = m.r := by rfl
@[simp] lemma withAppCurrent_a_inf (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).a_inf = m.a_inf := by rfl
@[simp] lemma withAppCurrent_tau (m : ConductanceModel ι) (I : ℝ) :
    (m.withAppCurrent I).tau = m.tau := by rfl

@[simp] lemma withGM_C_M (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).C_M = m.C_M := by rfl
@[simp] lemma withGM_I_app (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).I_app = m.I_app := by rfl
@[simp] lemma withGM_g_L (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).g_L = m.g_L := by rfl
@[simp] lemma withGM_V_L (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).V_L = m.V_L := by rfl
@[simp] lemma withGM_g_M (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).g_M = g := by rfl
@[simp] lemma withGM_V_K (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).V_K = m.V_K := by rfl
@[simp] lemma withGM_I_ion (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).I_ion = m.I_ion := by rfl
@[simp] lemma withGM_w_inf (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).w_inf = m.w_inf := by rfl
@[simp] lemma withGM_r (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).r = m.r := by rfl
@[simp] lemma withGM_a_inf (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).a_inf = m.a_inf := by rfl
@[simp] lemma withGM_tau (m : ConductanceModel ι) (g : ℝ) :
    (m.withGM g).tau = m.tau := by rfl

@[simp] lemma withGL_C_M (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).C_M = m.C_M := by rfl
@[simp] lemma withGL_I_app (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).I_app = m.I_app := by rfl
@[simp] lemma withGL_g_L (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).g_L = g := by rfl
@[simp] lemma withGL_V_L (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).V_L = m.V_L := by rfl
@[simp] lemma withGL_g_M (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).g_M = m.g_M := by rfl
@[simp] lemma withGL_V_K (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).V_K = m.V_K := by rfl
@[simp] lemma withGL_I_ion (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).I_ion = m.I_ion := by rfl
@[simp] lemma withGL_w_inf (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).w_inf = m.w_inf := by rfl
@[simp] lemma withGL_r (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).r = m.r := by rfl
@[simp] lemma withGL_a_inf (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).a_inf = m.a_inf := by rfl
@[simp] lemma withGL_tau (m : ConductanceModel ι) (g : ℝ) :
    (m.withGL g).tau = m.tau := by rfl

@[simp] lemma withCM_C_M (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).C_M = c := by rfl
@[simp] lemma withCM_I_app (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).I_app = m.I_app := by rfl
@[simp] lemma withCM_g_L (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).g_L = m.g_L := by rfl
@[simp] lemma withCM_V_L (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).V_L = m.V_L := by rfl
@[simp] lemma withCM_g_M (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).g_M = m.g_M := by rfl
@[simp] lemma withCM_V_K (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).V_K = m.V_K := by rfl
@[simp] lemma withCM_I_ion (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).I_ion = m.I_ion := by rfl
@[simp] lemma withCM_w_inf (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).w_inf = m.w_inf := by rfl
@[simp] lemma withCM_r (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).r = m.r := by rfl
@[simp] lemma withCM_a_inf (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).a_inf = m.a_inf := by rfl
@[simp] lemma withCM_tau (m : ConductanceModel ι) (c : ℝ) :
    (m.withCM c).tau = m.tau := by rfl

/-- Voltage component `f_1(V, w, a)` of the time-rescaled ODE system. -/
def f1 (m : ConductanceModel ι) (x : State ι) : ℝ :=
  m.I_app - m.g_L * (stateV x - m.V_L) - m.g_M * stateW x * (stateV x - m.V_K) +
    m.I_ion (stateV x) (stateA x)

/-- M-current gate component `f_2(V, w)` of the time-rescaled ODE system. -/
noncomputable def f2 (m : ConductanceModel ι) (x : State ι) : ℝ :=
  m.C_M / m.r (stateV x) * (m.w_inf (stateV x) - stateW x)

/-- Ionic gate component `f_{3,j}(V, a_j)` of the time-rescaled ODE system. -/
noncomputable def f3 (m : ConductanceModel ι) (j : ι) (x : State ι) : ℝ :=
  m.C_M / m.tau j (stateV x) * (m.a_inf j (stateV x) - stateA x j)

/-- Full vector field `F = (f_1, f_2, f_3)` of the time-rescaled ODE system. -/
noncomputable def vectorField (m : ConductanceModel ι) (x : State ι) : State ι :=
  mkState (m.f1 x) (m.f2 x) (fun j ↦ m.f3 j x)

/-- Vector field of the unscaled conductance-based ODE system before `t ↦ t / C_M`. -/
noncomputable def unscaledVectorField (m : ConductanceModel ι) (x : State ι) : State ι :=
  mkState (m.f1 x / m.C_M)
    ((m.w_inf (stateV x) - stateW x) / m.r (stateV x))
    (fun j ↦ (m.a_inf j (stateV x) - stateA x j) / m.tau j (stateV x))

lemma f1_def (m : ConductanceModel ι) (x : State ι) :
    m.f1 x = m.I_app - m.g_L * (stateV x - m.V_L) - m.g_M * stateW x * (stateV x - m.V_K) +
      m.I_ion (stateV x) (stateA x) := by rfl

lemma f2_def (m : ConductanceModel ι) (x : State ι) :
    m.f2 x = m.C_M / m.r (stateV x) * (m.w_inf (stateV x) - stateW x) := by rfl

lemma f3_def (m : ConductanceModel ι) (j : ι) (x : State ι) :
    m.f3 j x = m.C_M / m.tau j (stateV x) * (m.a_inf j (stateV x) - stateA x j) := by rfl

lemma vectorField_def (m : ConductanceModel ι) (x : State ι) :
    m.vectorField x = mkState (m.f1 x) (m.f2 x) (fun j ↦ m.f3 j x) := by rfl

lemma unscaledVectorField_def (m : ConductanceModel ι) (x : State ι) :
    m.unscaledVectorField x =
      mkState (m.f1 x / m.C_M)
        ((m.w_inf (stateV x) - stateW x) / m.r (stateV x))
        (fun j ↦ (m.a_inf j (stateV x) - stateA x j) / m.tau j (stateV x)) := by rfl

@[simp] lemma vectorField_vIdx (m : ConductanceModel ι) (x : State ι) :
    m.vectorField x vIdx = m.f1 x := by rfl

@[simp] lemma vectorField_wIdx (m : ConductanceModel ι) (x : State ι) :
    m.vectorField x wIdx = m.f2 x := by rfl

@[simp] lemma vectorField_aIdx (m : ConductanceModel ι) (x : State ι) (j : ι) :
    m.vectorField x (aIdx j) = m.f3 j x := by rfl

/-- The rescaled vector field equals `C_M` times the unscaled vector field when `C_M ≠ 0`. -/
lemma vectorField_eq_smul_unscaled (m : ConductanceModel ι) (hC : m.C_M ≠ 0) (x : State ι) :
    m.vectorField x = m.C_M • m.unscaledVectorField x := by
  funext k
  rcases k with ⟨⟩ | (_ | j)
  · simp only [vectorField_def, unscaledVectorField_def, Pi.smul_apply, smul_eq_mul,
      mkState_inl, mul_div_cancel₀ _ hC]
  · simp only [vectorField_def, unscaledVectorField_def, f2_def, Pi.smul_apply, smul_eq_mul,
      mkState_inr_none]
    ring
  · simp only [vectorField_def, unscaledVectorField_def, f3_def, Pi.smul_apply, smul_eq_mul,
      mkState_inr_some]
    ring

/-- Time rescaling `s ↦ x (C_M * s)` converts solutions of the unscaled ODE into solutions of
the rescaled ODE. -/
theorem hasDerivAt_time_rescale [Finite ι] (m : ConductanceModel ι) (hC : m.C_M ≠ 0)
    {x : ℝ → State ι} {s : ℝ}
    (hx : HasDerivAt x (m.unscaledVectorField (x (m.C_M * s))) (m.C_M * s)) :
    HasDerivAt (fun t ↦ x (m.C_M * t)) (m.vectorField (x (m.C_M * s))) s := by
  have : Fintype ι := Fintype.ofFinite ι
  have hlin : HasDerivAt (fun t : ℝ ↦ m.C_M * t) m.C_M s := by
    simpa using (hasDerivAt_id s).const_mul m.C_M
  have hcomp := hx.scomp s hlin
  simpa [Function.comp_def, m.vectorField_eq_smul_unscaled hC] using hcomp

/-- Steady-state point `(V, w_∞(V), a_∞(V))` associated with membrane potential `V`. -/
def equilibriumState (m : ConductanceModel ι) (V : ℝ) : State ι :=
  mkState V (m.w_inf V) (fun j ↦ m.a_inf j V)

/-- Stationary ionic current `I_{ion,∞}(V) = I_ion(V, a_∞(V))`. -/
def I_ion_inf (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  m.I_ion V (fun j ↦ m.a_inf j V)

/-- Steady-state `I–V` curve `I_∞(V)`. -/
def I_inf (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  m.I_app - m.g_L * (V - m.V_L) - m.g_M * m.w_inf V * (V - m.V_K) + m.I_ion_inf V

/-- Applied current required to make `V` a steady state: `U(V) = I_app - I_∞(V)`. -/
def U_func (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  m.g_L * (V - m.V_L) + m.g_M * m.w_inf V * (V - m.V_K) - m.I_ion_inf V

lemma equilibriumState_def (m : ConductanceModel ι) (V : ℝ) :
    m.equilibriumState V = mkState V (m.w_inf V) (fun j ↦ m.a_inf j V) := by rfl

lemma I_ion_inf_def (m : ConductanceModel ι) (V : ℝ) :
    m.I_ion_inf V = m.I_ion V (fun j ↦ m.a_inf j V) := by rfl

lemma I_inf_def (m : ConductanceModel ι) (V : ℝ) :
    m.I_inf V = m.I_app - m.g_L * (V - m.V_L) - m.g_M * m.w_inf V * (V - m.V_K) +
      m.I_ion_inf V := by rfl

lemma U_func_def (m : ConductanceModel ι) (V : ℝ) :
    m.U_func V = m.g_L * (V - m.V_L) + m.g_M * m.w_inf V * (V - m.V_K) -
      m.I_ion_inf V := by rfl

@[simp] lemma stateV_equilibriumState (m : ConductanceModel ι) (V : ℝ) :
    stateV (m.equilibriumState V) = V := by rfl

@[simp] lemma stateW_equilibriumState (m : ConductanceModel ι) (V : ℝ) :
    stateW (m.equilibriumState V) = m.w_inf V := by rfl

@[simp] lemma stateA_equilibriumState (m : ConductanceModel ι) (V : ℝ) :
    stateA (m.equilibriumState V) = fun j ↦ m.a_inf j V := by rfl

@[simp] lemma f1_equilibriumState (m : ConductanceModel ι) (V : ℝ) :
    m.f1 (m.equilibriumState V) = m.I_inf V := by rfl

@[simp] lemma f2_equilibriumState (m : ConductanceModel ι) (V : ℝ) :
    m.f2 (m.equilibriumState V) = 0 := by
  simp [f2_def]

@[simp] lemma f3_equilibriumState (m : ConductanceModel ι) (j : ι) (V : ℝ) :
    m.f3 j (m.equilibriumState V) = 0 := by
  simp [f3_def]

/-- Along the steady-state curve `V ↦ (V, w_∞(V), a_∞(V))`, the vector field reduces to
`(I_∞(V), 0, 0)`. -/
@[simp] lemma vectorField_equilibriumState (m : ConductanceModel ι) (V : ℝ) :
    m.vectorField (m.equilibriumState V) = mkState (m.I_inf V) 0 0 := by
  rw [state_eq_iff]
  simp [vectorField_def, stateV_def, stateW_def, stateA_def]

lemma I_inf_eq_sub_U_func (m : ConductanceModel ι) (V : ℝ) :
    m.I_inf V = m.I_app - m.U_func V := by
  simp only [I_inf_def, U_func_def]
  ring

lemma I_inf_eq_zero_iff_U_func_eq (m : ConductanceModel ι) (V : ℝ) :
    m.I_inf V = 0 ↔ m.U_func V = m.I_app := by
  rw [I_inf_eq_sub_U_func, sub_eq_zero, eq_comm]

@[simp] lemma withAppCurrent_equilibriumState (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).equilibriumState V = m.equilibriumState V := by rfl

@[simp] lemma withAppCurrent_I_ion_inf (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).I_ion_inf V = m.I_ion_inf V := by rfl

@[simp] lemma withAppCurrent_U_func (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).U_func V = m.U_func V := by rfl

@[simp] lemma withAppCurrent_I_inf (m : ConductanceModel ι) (I V : ℝ) :
    (m.withAppCurrent I).I_inf V = I - m.U_func V := by
  rw [I_inf_eq_sub_U_func, withAppCurrent_I_app, withAppCurrent_U_func]

/-- Choosing `I_app^* = U(V^*)` makes `(V^*, w_∞(V^*), a_∞(V^*))` an equilibrium. -/
lemma withAppCurrent_U_func_I_inf (m : ConductanceModel ι) (V : ℝ) :
    (m.withAppCurrent (m.U_func V)).I_inf V = 0 := by
  simp

/-- Equilibrium characterization: a state `x` satisfies `F(x) = 0` iff all gating variables are
at their steady-state values and `I_∞(V) = 0` (when `C_M ≠ 0` and time constants are nonzero). -/
theorem vectorField_eq_zero_iff (m : ConductanceModel ι) {x : State ι}
    (hC : m.C_M ≠ 0) (hr : m.r (stateV x) ≠ 0) (htau : ∀ j, m.tau j (stateV x) ≠ 0) :
    m.vectorField x = 0 ↔ x = m.equilibriumState (stateV x) ∧ m.I_inf (stateV x) = 0 := by
  constructor
  · intro hF
    have h1 : m.f1 x = 0 := by simpa [vectorField_vIdx] using congrFun hF vIdx
    have h2 : m.f2 x = 0 := by simpa [vectorField_wIdx] using congrFun hF wIdx
    have h3 : ∀ j, m.f3 j x = 0 := fun j ↦ by
      simpa [vectorField_aIdx] using congrFun hF (aIdx j)
    have hw : stateW x = m.w_inf (stateV x) := by
      simp only [f2_def, mul_eq_zero, div_eq_zero_iff, sub_eq_zero] at h2
      rcases h2 with (hC' | hr') | hw'
      · exact absurd hC' hC
      · exact absurd hr' hr
      · exact hw'.symm
    have ha : ∀ j, stateA x j = m.a_inf j (stateV x) := by
      intro j
      have hj := h3 j
      simp only [f3_def, mul_eq_zero, div_eq_zero_iff, sub_eq_zero] at hj
      rcases hj with (hC' | ht') | ha'
      · exact absurd hC' hC
      · exact absurd ht' (htau j)
      · exact ha'.symm
    have hx : x = m.equilibriumState (stateV x) := by
      rw [state_eq_iff]
      exact ⟨rfl, hw, ha⟩
    refine ⟨hx, ?_⟩
    rw [← f1_equilibriumState, ← hx]
    exact h1
  · rintro ⟨hx, hI⟩
    rw [hx, vectorField_equilibriumState, mkState_eq_zero_iff]
    exact ⟨hI, rfl, fun _ ↦ rfl⟩

/-- Coordinate partial derivative `∂g / ∂x_i` at `x`, defined via the Fréchet derivative. -/
noncomputable def partialDeriv [DecidableEq ι]
    (g : State ι → ℝ) (i : StateIdx ι) (x : State ι) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

lemma partialDeriv_def [DecidableEq ι]
    (g : State ι → ℝ) (i : StateIdx ι) (x : State ι) :
    partialDeriv g i x = fderiv ℝ g x (Pi.single i 1) := by rfl

/-- Fréchet Jacobian `DF(x)` of the rescaled vector field as a continuous linear map. -/
noncomputable def jacobianCLM (m : ConductanceModel ι) (x : State ι) :
    State ι →L[ℝ] State ι :=
  fderiv ℝ m.vectorField x

lemma jacobianCLM_def (m : ConductanceModel ι) (x : State ι) :
    m.jacobianCLM x = fderiv ℝ m.vectorField x := by rfl

/-- Jacobian matrix `DF(x)` in the standard coordinate basis of `State ι`. -/
noncomputable def jacobianMatrix [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x : State ι) : Matrix (StateIdx ι) (StateIdx ι) ℝ :=
  LinearMap.toMatrix' (m.jacobianCLM x).toLinearMap

lemma jacobianMatrix_def [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x : State ι) :
    m.jacobianMatrix x = LinearMap.toMatrix' (m.jacobianCLM x).toLinearMap := by rfl

/-- Applying the Jacobian matrix to a vector agrees with the Fréchet derivative `DF(x) v`. -/
lemma jacobianMatrix_mulVec [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x v : State ι) :
    m.jacobianMatrix x *ᵥ v = m.jacobianCLM x v := by
  rw [jacobianMatrix_def, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- Hessian matrix `D^2 g(x)` of a scalar function on `State ι`, defined via the second
Fréchet derivative `iteratedFDeriv ℝ 2 g x`. -/
noncomputable def hessianMatrix [Fintype ι] [DecidableEq ι]
    (g : State ι → ℝ) (x : State ι) : Matrix (StateIdx ι) (StateIdx ι) ℝ :=
  Matrix.of fun i j ↦ iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single j 1]

lemma hessianMatrix_def [Fintype ι] [DecidableEq ι]
    (g : State ι → ℝ) (x : State ι) :
    hessianMatrix g x =
      Matrix.of fun i j ↦ iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single j 1] := by rfl

@[simp] lemma hessianMatrix_apply [Fintype ι] [DecidableEq ι]
    (g : State ι → ℝ) (x : State ι) (i j : StateIdx ι) :
    hessianMatrix g x i j = iteratedFDeriv ℝ 2 g x ![Pi.single i 1, Pi.single j 1] := by rfl

/-- Componentwise second-order bilinear form `G(z_1, z_2)_k = z_1^T D^2 F_k(x) z_2`. -/
noncomputable def quadraticMap [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x z₁ z₂ : State ι) : State ι :=
  fun k ↦ dotProduct z₁ (hessianMatrix (fun y ↦ m.vectorField y k) x *ᵥ z₂)

lemma quadraticMap_def [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (x z₁ z₂ : State ι) :
    m.quadraticMap x z₁ z₂ =
      fun k ↦ dotProduct z₁ (hessianMatrix (fun y ↦ m.vectorField y k) x *ᵥ z₂) := by rfl

/-- First Bogdanov–Takens condition: `I_∞'(V^*) = 0`. -/
def btConA1 (m : ConductanceModel ι) (Vstar : ℝ) : Prop :=
  deriv m.I_inf Vstar = 0

lemma btConA1_def (m : ConductanceModel ι) (Vstar : ℝ) :
    m.btConA1 Vstar = (deriv m.I_inf Vstar = 0) := by rfl

@[simp] lemma btConA1_iff (m : ConductanceModel ι) (Vstar : ℝ) :
    m.btConA1 Vstar ↔ deriv m.I_inf Vstar = 0 := by rfl

/-- Second Bogdanov–Takens condition:
`1 + (r^2 / C_M^2) (∂f_1/∂w)(∂f_2/∂V) + (1 / C_M^2) (∂_a f_1)^T τ^2 (∂_V f_3) = 0`. -/
def btConA2 [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ) : Prop :=
  1 + (m.r Vstar) ^ 2 / m.C_M ^ 2 *
      partialDeriv m.f1 wIdx (m.equilibriumState Vstar) *
      partialDeriv m.f2 vIdx (m.equilibriumState Vstar) +
    (1 / m.C_M ^ 2) * ∑ j : ι,
      partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) *
      (m.tau j Vstar) ^ 2 *
      partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) = 0

lemma btConA2_def [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ) :
    m.btConA2 Vstar =
      (1 + (m.r Vstar) ^ 2 / m.C_M ^ 2 *
          partialDeriv m.f1 wIdx (m.equilibriumState Vstar) *
          partialDeriv m.f2 vIdx (m.equilibriumState Vstar) +
        (1 / m.C_M ^ 2) * ∑ j : ι,
          partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) *
          (m.tau j Vstar) ^ 2 *
          partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) = 0) := by rfl

/-- Non-degeneracy condition `Δ_2''(0) ≠ 0` ruling out algebraic multiplicity `≥ 3` for the zero
eigenvalue at a Bogdanov–Takens candidate point. -/
def btNonDegeneracy [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ) : Prop :=
  (m.r Vstar) ^ 3 / m.C_M ^ 3 *
      partialDeriv m.f1 wIdx (m.equilibriumState Vstar) *
      partialDeriv m.f2 vIdx (m.equilibriumState Vstar) +
    (1 / m.C_M ^ 3) * ∑ j : ι,
      partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) *
      (m.tau j Vstar) ^ 3 *
      partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) ≠ 0

lemma btNonDegeneracy_def [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ) :
    m.btNonDegeneracy Vstar =
      ((m.r Vstar) ^ 3 / m.C_M ^ 3 *
          partialDeriv m.f1 wIdx (m.equilibriumState Vstar) *
          partialDeriv m.f2 vIdx (m.equilibriumState Vstar) +
        (1 / m.C_M ^ 3) * ∑ j : ι,
          partialDeriv m.f1 (aIdx j) (m.equilibriumState Vstar) *
          (m.tau j Vstar) ^ 3 *
          partialDeriv (m.f3 j) vIdx (m.equilibriumState Vstar) ≠ 0) := by rfl

/-- An equilibrium point `E^* = (V^*, w_∞(V^*), a_∞(V^*))` is an ordinary Bogdanov–Takens point
when the Jacobian at `E^*` has zero eigenvalue of algebraic multiplicity `2` and geometric
multiplicity `1`. -/
def IsOrdinaryBTPoint [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ) : Prop :=
  m.I_inf Vstar = 0 ∧
  (m.jacobianMatrix (m.equilibriumState Vstar)).charpoly.rootMultiplicity 0 = 2 ∧
  Module.finrank ℝ (LinearMap.ker (m.jacobianMatrix (m.equilibriumState Vstar)).toLin') = 1

lemma isOrdinaryBTPoint_def [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ) :
    m.IsOrdinaryBTPoint Vstar =
      (m.I_inf Vstar = 0 ∧
        (m.jacobianMatrix (m.equilibriumState Vstar)).charpoly.rootMultiplicity 0 = 2 ∧
        Module.finrank ℝ
          (LinearMap.ker (m.jacobianMatrix (m.equilibriumState Vstar)).toLin') = 1) := by rfl

lemma isOrdinaryBTPoint_iff [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (Vstar : ℝ) :
    m.IsOrdinaryBTPoint Vstar ↔
      m.I_inf Vstar = 0 ∧
      (m.jacobianMatrix (m.equilibriumState Vstar)).charpoly.rootMultiplicity 0 = 2 ∧
      Module.finrank ℝ
        (LinearMap.ker (m.jacobianMatrix (m.equilibriumState Vstar)).toLin') = 1 := by rfl

/-- Normal form quadratic coefficient `α_2 = (1/2) p_1^T G(q_0, q_0)`. -/
noncomputable def alpha2 [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ) (q0 p1 : State ι) : ℝ :=
  (1 / 2 : ℝ) * dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q0)

lemma alpha2_def [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ) (q0 p1 : State ι) :
    m.alpha2 Vstar q0 p1 =
      (1 / 2 : ℝ) * dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q0) := by rfl

/-- Normal form mixed quadratic coefficient `β_2 = p_1^T G(q_0, q_1) - p_1^T h_{20}`. -/
noncomputable def beta2 [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ) (q0 q1 p1 h20 : State ι) : ℝ :=
  dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q1) - dotProduct p1 h20

lemma beta2_def [Fintype ι] [DecidableEq ι]
    (m : ConductanceModel ι) (Vstar : ℝ) (q0 q1 p1 h20 : State ι) :
    m.beta2 Vstar q0 q1 p1 h20 =
      dotProduct p1 (m.quadraticMap (m.equilibriumState Vstar) q0 q1) - dotProduct p1 h20 := by rfl

/-- Coefficient `X_1(V) = w_∞(V) + w_∞'(V) (V - V_K)` in the linear parameterization of
`I_∞'(V) = 0`. -/
noncomputable def X1 (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  m.w_inf V + deriv m.w_inf V * (V - m.V_K)

/-- Coefficient `X_2(V) = I_{ion,∞}'(V)` in the linear parameterization of `I_∞'(V) = 0`. -/
noncomputable def X2 (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  deriv m.I_ion_inf V

/-- Coefficient `Y_1(V) = (r(V) / C_M) (V - V_K) w_∞'(V)` in the linear parameterization of the
second Bogdanov–Takens condition. -/
noncomputable def Y1 (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  m.r V / m.C_M * (V - m.V_K) * deriv m.w_inf V

/-- Coefficient `Y_2(V) = (1 / C_M) (∂_a I_ion)^T τ(V) (∂_V a_∞)` in the linear parameterization
of the second Bogdanov–Takens condition. -/
noncomputable def Y2 [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  (1 / m.C_M) * ∑ j : ι,
    partialDeriv (fun x ↦ m.I_ion (stateV x) (stateA x)) (aIdx j) (m.equilibriumState V) *
      m.tau j V * deriv (m.a_inf j) V

/-- Coefficient `Z_1(V) = 2 w_∞'(V) + w_∞''(V) (V - V_K)` in the linear parameterization of
`I_∞''(V) = 0`. -/
noncomputable def Z1 (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  2 * deriv m.w_inf V + deriv (deriv m.w_inf) V * (V - m.V_K)

/-- Coefficient `Z_2(V) = I_{ion,∞}''(V)` in the linear parameterization of `I_∞''(V) = 0`. -/
noncomputable def Z2 (m : ConductanceModel ι) (V : ℝ) : ℝ :=
  deriv (deriv m.I_ion_inf) V

lemma X1_def (m : ConductanceModel ι) (V : ℝ) :
    m.X1 V = m.w_inf V + deriv m.w_inf V * (V - m.V_K) := by rfl

lemma X2_def (m : ConductanceModel ι) (V : ℝ) :
    m.X2 V = deriv m.I_ion_inf V := by rfl

lemma Y1_def (m : ConductanceModel ι) (V : ℝ) :
    m.Y1 V = m.r V / m.C_M * (V - m.V_K) * deriv m.w_inf V := by rfl

lemma Y2_def [Fintype ι] [DecidableEq ι] (m : ConductanceModel ι) (V : ℝ) :
    m.Y2 V = (1 / m.C_M) * ∑ j : ι,
      partialDeriv (fun x ↦ m.I_ion (stateV x) (stateA x)) (aIdx j) (m.equilibriumState V) *
        m.tau j V * deriv (m.a_inf j) V := by rfl

lemma Z1_def (m : ConductanceModel ι) (V : ℝ) :
    m.Z1 V = 2 * deriv m.w_inf V + deriv (deriv m.w_inf) V * (V - m.V_K) := by rfl

lemma Z2_def (m : ConductanceModel ι) (V : ℝ) :
    m.Z2 V = deriv (deriv m.I_ion_inf) V := by rfl

end ConductanceModel

/-- Four generalized eigenvectors `(q_0, q_1, p_0, p_1)` forming right and left length-2 Jordan
chains for eigenvalue `0` of `A`: `A q_0 = 0`, `A q_1 = q_0`, `A^T p_1 = 0`, `A^T p_0 = p_1`. -/
def IsJordanQuadruple {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) (q0 q1 p0 p1 : α → ℝ) : Prop :=
  q0 ≠ 0 ∧ p1 ≠ 0 ∧ A *ᵥ q0 = 0 ∧ A *ᵥ q1 = q0 ∧ Aᵀ *ᵥ p1 = 0 ∧ Aᵀ *ᵥ p0 = p1

lemma isJordanQuadruple_def {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) (q0 q1 p0 p1 : α → ℝ) :
    IsJordanQuadruple A q0 q1 p0 p1 =
      (q0 ≠ 0 ∧ p1 ≠ 0 ∧ A *ᵥ q0 = 0 ∧ A *ᵥ q1 = q0 ∧ Aᵀ *ᵥ p1 = 0 ∧ Aᵀ *ᵥ p0 = p1) := by rfl

lemma isJordanQuadruple_iff {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) (q0 q1 p0 p1 : α → ℝ) :
    IsJordanQuadruple A q0 q1 p0 p1 ↔
      q0 ≠ 0 ∧ p1 ≠ 0 ∧ A *ᵥ q0 = 0 ∧ A *ᵥ q1 = q0 ∧ Aᵀ *ᵥ p1 = 0 ∧ Aᵀ *ᵥ p0 = p1 := by rfl

/-- Biorthogonality condition `p_i^T q_j = δ_{ij}` for a generalized eigenvector quadruple. -/
def IsBiorthogonal {α : Type*} [Fintype α] (q0 q1 p0 p1 : α → ℝ) : Prop :=
  dotProduct p0 q0 = 1 ∧ dotProduct p0 q1 = 0 ∧ dotProduct p1 q0 = 0 ∧ dotProduct p1 q1 = 1

lemma isBiorthogonal_def {α : Type*} [Fintype α] (q0 q1 p0 p1 : α → ℝ) :
    IsBiorthogonal q0 q1 p0 p1 =
      (dotProduct p0 q0 = 1 ∧ dotProduct p0 q1 = 0 ∧
        dotProduct p1 q0 = 0 ∧ dotProduct p1 q1 = 1) := by rfl

lemma isBiorthogonal_iff {α : Type*} [Fintype α] (q0 q1 p0 p1 : α → ℝ) :
    IsBiorthogonal q0 q1 p0 p1 ↔
      dotProduct p0 q0 = 1 ∧ dotProduct p0 q1 = 0 ∧
      dotProduct p1 q0 = 0 ∧ dotProduct p1 q1 = 1 := by rfl

end

end Papers.arxiv_2008_01845
