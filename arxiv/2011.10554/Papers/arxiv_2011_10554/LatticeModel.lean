module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2011_10554.FockAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Layer Honeycomb-Triangular Lattice and Multi-Orbital Hamiltonian

This module formalizes the lattice geometry and second-quantized Hamiltonian of Section II
of `arXiv:2011.10554v4`:

* Periodic `L₁ × L₂` triangular `f`-orbital lattice `FCell L₁ L₂` and bipartite honeycomb
  `p`-orbital lattice `PSite L₁ L₂` with `(p_x, p_y)` orbitals (`OrbitalSite L₁ L₂`).
* Real-space nearest-neighbor vectors `v_i` (`i = 1, 2, 3`), `w_i` (`i = 1, ..., 6`),
  and plaquette vertex/tangent vectors `u_i, u_i^⊥` (`i = 1, ..., 6`), together with their
  trigonometric evaluations and plaquette-sharing incidence relations.
* Kinetic terms `H_K^p`, `H_K^f`, `H_K^{fp}`, chemical potentials `H_μ`, particle-hole symmetric
  Hubbard interaction `H_U` and its normal-ordered form `H_U'`, Hund's coupling `H_J`, and the
  full Hamiltonian `H` and particle-hole transformed Hamiltonian `H^{(ph)}`.
-/

namespace Papers.arxiv_2011_10554

@[expose] public section

/-! ### Lattice Sites and Orbital Indices -/

/-- Honeycomb sublattice index (`Λ_p^A` vs `Λ_p^B`). -/
inductive Sublattice : Type
  | A : Sublattice
  | B : Sublattice
  deriving DecidableEq, Repr

/-- Flip honeycomb sublattice (`A ↔ B`). -/
def Sublattice.flip : Sublattice → Sublattice
  | .A => .B
  | .B => .A

@[simp]
lemma Sublattice.flip_A : Sublattice.A.flip = Sublattice.B := rfl

@[simp]
lemma Sublattice.flip_B : Sublattice.B.flip = Sublattice.A := rfl

@[simp]
lemma Sublattice.flip_flip (s : Sublattice) : s.flip.flip = s := by
  cases s <;> rfl

/-- Numeric index `0` for `A` and `1` for `B`. -/
def Sublattice.toFin : Sublattice → Fin 2
  | .A => 0
  | .B => 1

/-- Inverse map from `Fin 2` to `Sublattice`. -/
def Sublattice.ofFin : Fin 2 → Sublattice
  | 0 => .A
  | 1 => .B

/-- Equivalence between `Sublattice` and `Fin 2`. -/
def sublatticeEquivFinTwo : Sublattice ≃ Fin 2 where
  toFun := Sublattice.toFin
  invFun := Sublattice.ofFin
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Sublattice := Fintype.ofEquiv (Fin 2) sublatticeEquivFinTwo.symm

instance : LinearOrder Sublattice :=
  LinearOrder.lift' sublatticeEquivFinTwo sublatticeEquivFinTwo.injective

/-- In-plane `p`-orbital flavor (`p_x` or `p_y`) at each honeycomb site `r ∈ Λ_p`. -/
inductive POrbital : Type
  | px : POrbital
  | py : POrbital
  deriving DecidableEq, Repr

/-- Numeric index `0` for `px` and `1` for `py`. -/
def POrbital.toFin : POrbital → Fin 2
  | .px => 0
  | .py => 1

/-- Inverse map from `Fin 2` to `POrbital`. -/
def POrbital.ofFin : Fin 2 → POrbital
  | 0 => .px
  | 1 => .py

/-- Equivalence between `POrbital` and `Fin 2`. -/
def pOrbitalEquivFinTwo : POrbital ≃ Fin 2 where
  toFun := POrbital.toFin
  invFun := POrbital.ofFin
  left_inv o := by cases o <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype POrbital := Fintype.ofEquiv (Fin 2) pOrbitalEquivFinTwo.symm

instance : LinearOrder POrbital :=
  LinearOrder.lift' pOrbitalEquivFinTwo pOrbitalEquivFinTwo.injective

@[simp]
lemma pOrbitalEquivFinTwo_symm_zero : pOrbitalEquivFinTwo.symm 0 = .px := rfl

@[simp]
lemma pOrbitalEquivFinTwo_symm_one : pOrbitalEquivFinTwo.symm 1 = .py := rfl

/-- Periodic `L₁ × L₂` triangular lattice `Λ_f` of `f_{y(3x^2-y^2)}` orbital sites
(equivalently honeycomb plaquette centers). -/
abbrev FCell (L₁ L₂ : ℕ) := ZMod L₁ × ZMod L₂

/-- Periodic `L₁ × L₂` honeycomb lattice `Λ_p = Λ_p^A ⊔ Λ_p^B`. -/
abbrev PSite (L₁ L₂ : ℕ) := Sublattice × FCell L₁ L₂

/-- Combined spatial-orbital mode index `(r, o_r)` on `Λ = Λ_f ⊔ Λ_p`, having
`|Λ_f| + 2|Λ_p|` modes per spin (Section III.B, following `Eq. (10)`). -/
inductive OrbitalSite (L₁ L₂ : ℕ) : Type
  | fSite (R : FCell L₁ L₂) : OrbitalSite L₁ L₂
  | pSite (r : PSite L₁ L₂) (o : POrbital) : OrbitalSite L₁ L₂
  deriving DecidableEq, Repr

/-- Equivalence between `OrbitalSite L₁ L₂` and `FCell L₁ L₂ ⊕ (PSite L₁ L₂ × POrbital)`. -/
def orbitalSiteEquiv (L₁ L₂ : ℕ) :
    OrbitalSite L₁ L₂ ≃ FCell L₁ L₂ ⊕ (PSite L₁ L₂ × POrbital) where
  toFun
    | .fSite R => Sum.inl R
    | .pSite r o => Sum.inr (r, o)
  invFun
    | Sum.inl R => .fSite R
    | Sum.inr (r, o) => .pSite r o
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with R | ⟨r, o⟩ <;> rfl

@[simp]
lemma orbitalSiteEquiv_symm_inl (L₁ L₂ : ℕ) (R : FCell L₁ L₂) :
    (orbitalSiteEquiv L₁ L₂).symm (Sum.inl R) = .fSite R := rfl

@[simp]
lemma orbitalSiteEquiv_symm_inr (L₁ L₂ : ℕ) (r : PSite L₁ L₂) (o : POrbital) :
    (orbitalSiteEquiv L₁ L₂).symm (Sum.inr (r, o)) = .pSite r o := rfl

instance (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂] : Fintype (OrbitalSite L₁ L₂) :=
  Fintype.ofEquiv _ (orbitalSiteEquiv L₁ L₂).symm

/-- Injective lexicographic key into `ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ` for `OrbitalSite L₁ L₂`. -/
def orbitalSiteLexKey {L₁ L₂ : ℕ} :
    OrbitalSite L₁ L₂ → Lex (ℤ × Lex (ℤ × Lex (ℤ × ℤ)))
  | .fSite (x, y) => toLex (0, toLex ((x.val : ℤ), toLex ((y.val : ℤ), 0)))
  | .pSite (s, (x, y)) o =>
      toLex (1, toLex ((x.val : ℤ), toLex ((y.val : ℤ),
        (s.toFin.val : ℤ) * 2 + (o.toFin.val : ℤ))))

lemma orbitalSiteLexKey_injective {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂] :
    Function.Injective (@orbitalSiteLexKey L₁ L₂) := by
  intro a b h
  cases a with
  | fSite R₁ =>
    rcases R₁ with ⟨x₁, y₁⟩
    cases b with
    | fSite R₂ =>
      rcases R₂ with ⟨x₂, y₂⟩
      simp only [orbitalSiteLexKey, toLex.injective.eq_iff, Prod.mk.injEq, true_and] at h
      obtain ⟨hx, hy, _⟩ := h
      exact congrArg OrbitalSite.fSite (Prod.ext (ZMod.val_injective L₁ (Int.ofNat_inj.mp hx))
        (ZMod.val_injective L₂ (Int.ofNat_inj.mp hy)))
    | pSite r₂ o₂ =>
      simp only [orbitalSiteLexKey, toLex.injective.eq_iff, Prod.mk.injEq, zero_ne_one,
        false_and] at h
  | pSite r₁ o₁ =>
    rcases r₁ with ⟨s₁, x₁, y₁⟩
    cases b with
    | fSite R₂ =>
      simp only [orbitalSiteLexKey, toLex.injective.eq_iff, Prod.mk.injEq, one_ne_zero,
        false_and] at h
    | pSite r₂ o₂ =>
      rcases r₂ with ⟨s₂, x₂, y₂⟩
      simp only [orbitalSiteLexKey, toLex.injective.eq_iff, Prod.mk.injEq, true_and] at h
      obtain ⟨hx, hy, hso⟩ := h
      have hx' : x₁ = x₂ := ZMod.val_injective L₁ (Int.ofNat_inj.mp hx)
      have hy' : y₁ = y₂ := ZMod.val_injective L₂ (Int.ofNat_inj.mp hy)
      have hs' : s₁ = s₂ := by
        cases s₁ <;> cases s₂ <;> cases o₁ <;> cases o₂ <;>
          simp [Sublattice.toFin, POrbital.toFin] at hso ⊢
      have ho' : o₁ = o₂ := by
        cases s₁ <;> cases s₂ <;> cases o₁ <;> cases o₂ <;>
          simp [Sublattice.toFin, POrbital.toFin] at hso ⊢
      have hr : (s₁, (x₁, y₁)) = (s₂, (x₂, y₂)) := Prod.ext hs' (Prod.ext hx' hy')
      rw [hr, ho']

instance (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂] : LinearOrder (OrbitalSite L₁ L₂) :=
  LinearOrder.lift' orbitalSiteLexKey orbitalSiteLexKey_injective

/-- Total number of single-particle spatial-orbital modes per spin is `|Λ_f| + 2|Λ_p|`. -/
lemma card_orbitalSite (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂] :
    Fintype.card (OrbitalSite L₁ L₂) =
      Fintype.card (FCell L₁ L₂) + 2 * Fintype.card (PSite L₁ L₂) := by
  rw [Fintype.card_congr (orbitalSiteEquiv L₁ L₂), Fintype.card_sum,
    Fintype.card_prod (PSite L₁ L₂) POrbital,
    Fintype.card_congr pOrbitalEquivFinTwo, Fintype.card_fin]
  ring

/-- Number of `p`-sites is twice the number of `f`-sites: `|Λ_p| = 2|Λ_f|`. -/
lemma card_pSite (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂] :
    Fintype.card (PSite L₁ L₂) = 2 * Fintype.card (FCell L₁ L₂) := by
  rw [Fintype.card_prod, Fintype.card_congr sublatticeEquivFinTwo, Fintype.card_fin]

/-! ### Real-Space Geometry Vectors (`v_i`, `w_i`, `u_i`, `u_i^⊥`) -/

/-- Nearest-neighbor bond vectors `v_1, v_2, v_3` from `Λ_p^A` to `Λ_p^B`
(Section II, following `Eq. (1)`):
`v_1 = (1, 0)`, `v_2 = (-1/2, √3/2)`, `v_3 = (-1/2, -√3/2)`. -/
noncomputable def vVec : Fin 3 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (-1 / 2, Real.sqrt 3 / 2)
  | 2 => (-1 / 2, -Real.sqrt 3 / 2)

@[simp] lemma vVec_zero : vVec 0 = (1, 0) := rfl
@[simp] lemma vVec_one : vVec 1 = (-1 / 2, Real.sqrt 3 / 2) := rfl
@[simp] lemma vVec_two : vVec 2 = (-1 / 2, -Real.sqrt 3 / 2) := rfl

/-- Angle `θ_i = (π / 3)(i - 1)` (0-indexed `i : Fin 6`) for honeycomb vertices `u_i`. -/
noncomputable def thetaAngle (i : Fin 6) : ℝ :=
  Real.pi / 3 * (i.val : ℝ)

/-- Angle `φ_i = (π / 6)(2i - 1)` (0-indexed `i : Fin 6`) for triangular neighbors `w_i`. -/
noncomputable def phiAngle (i : Fin 6) : ℝ :=
  Real.pi / 6 * (2 * (i.val : ℝ) + 1)

/-- Plaquette center-to-vertex unit vectors `u_i = (cos θ_i, sin θ_i)`
(Section II, following `Eq. (3)`). -/
noncomputable def uVec (i : Fin 6) : ℝ × ℝ :=
  (Real.cos (thetaAngle i), Real.sin (thetaAngle i))

/-- Tangential unit vectors `u_i^⊥ = (-sin θ_i, cos θ_i)` perpendicular to `u_i`
(Section II, following `Eq. (3)`). -/
noncomputable def uPerpVec (i : Fin 6) : ℝ × ℝ :=
  (-Real.sin (thetaAngle i), Real.cos (thetaAngle i))

/-- Triangular `f`-lattice nearest-neighbor vectors `w_i = √3 (cos φ_i, sin φ_i)`
(Section II, following `Eq. (2)`). -/
noncomputable def wVec (i : Fin 6) : ℝ × ℝ :=
  (Real.sqrt 3 * Real.cos (phiAngle i), Real.sqrt 3 * Real.sin (phiAngle i))

lemma uVec_zero : uVec 0 = (1, 0) := by
  simp [uVec, thetaAngle]

lemma uVec_one : uVec 1 = (1 / 2, Real.sqrt 3 / 2) := by
  simp [uVec, thetaAngle]

lemma uVec_two : uVec 2 = (-1 / 2, Real.sqrt 3 / 2) := by
  have h : thetaAngle 2 = Real.pi - Real.pi / 3 := by simp [thetaAngle]; ring
  simp only [uVec, h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Prod.mk.injEq]
  exact ⟨by norm_num, trivial⟩

lemma uVec_three : uVec 3 = (-1, 0) := by
  have h : thetaAngle 3 = Real.pi := by simp [thetaAngle]
  simp [uVec, h]

lemma uVec_four : uVec 4 = (-1 / 2, -Real.sqrt 3 / 2) := by
  have h : thetaAngle 4 = Real.pi / 3 + Real.pi := by simp [thetaAngle]; ring
  simp only [uVec, h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Prod.mk.injEq]
  constructor <;> [norm_num; ring]

lemma uVec_five : uVec 5 = (1 / 2, -Real.sqrt 3 / 2) := by
  have h : thetaAngle 5 = 2 * Real.pi - Real.pi / 3 := by simp [thetaAngle]; ring
  simp only [uVec, h, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Prod.mk.injEq]
  constructor <;> [norm_num; ring]

lemma uPerpVec_zero : uPerpVec 0 = (0, 1) := by
  simp [uPerpVec, thetaAngle]

lemma uPerpVec_one : uPerpVec 1 = (-Real.sqrt 3 / 2, 1 / 2) := by
  simp only [uPerpVec, thetaAngle, Fin.val_one, Nat.cast_one, mul_one, Real.sin_pi_div_three,
    Real.cos_pi_div_three, Prod.mk.injEq]
  constructor <;> [ring; norm_num]

lemma uPerpVec_two : uPerpVec 2 = (-Real.sqrt 3 / 2, -1 / 2) := by
  have h : thetaAngle 2 = Real.pi - Real.pi / 3 := by simp [thetaAngle]; ring
  simp only [uPerpVec, h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Prod.mk.injEq]
  exact ⟨by ring, by norm_num⟩

lemma uPerpVec_three : uPerpVec 3 = (0, -1) := by
  have h : thetaAngle 3 = Real.pi := by simp [thetaAngle]
  simp [uPerpVec, h]

lemma uPerpVec_four : uPerpVec 4 = (Real.sqrt 3 / 2, -1 / 2) := by
  have h : thetaAngle 4 = Real.pi / 3 + Real.pi := by simp [thetaAngle]; ring
  simp only [uPerpVec, h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Prod.mk.injEq, neg_neg]
  exact ⟨trivial, by norm_num⟩

lemma uPerpVec_five : uPerpVec 5 = (Real.sqrt 3 / 2, 1 / 2) := by
  have h : thetaAngle 5 = 2 * Real.pi - Real.pi / 3 := by simp [thetaAngle]; ring
  simp [uPerpVec, h, Real.cos_two_pi_sub, Real.sin_two_pi_sub]

lemma wVec_zero : wVec 0 = (3 / 2, Real.sqrt 3 / 2) := by
  have h : phiAngle 0 = Real.pi / 6 := by simp [phiAngle]
  simp only [wVec, h, Real.cos_pi_div_six, Real.sin_pi_div_six, Prod.mk.injEq]
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma wVec_one : wVec 1 = (0, Real.sqrt 3) := by
  have h : phiAngle 1 = Real.pi / 2 := by simp [phiAngle]; ring
  simp [wVec, h]

lemma wVec_two : wVec 2 = (-3 / 2, Real.sqrt 3 / 2) := by
  have h : phiAngle 2 = Real.pi - Real.pi / 6 := by simp [phiAngle]; ring
  simp only [wVec, h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Prod.mk.injEq]
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma wVec_three : wVec 3 = (-3 / 2, -Real.sqrt 3 / 2) := by
  have h : phiAngle 3 = Real.pi / 6 + Real.pi := by simp [phiAngle]; ring
  simp only [wVec, h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Prod.mk.injEq]
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma wVec_four : wVec 4 = (0, -Real.sqrt 3) := by
  have h : phiAngle 4 = Real.pi / 2 + Real.pi := by simp [phiAngle]; ring
  simp [wVec, h, Real.cos_add_pi, Real.sin_add_pi]

lemma wVec_five : wVec 5 = (3 / 2, -Real.sqrt 3 / 2) := by
  have h : phiAngle 5 = 2 * Real.pi - Real.pi / 6 := by simp [phiAngle]; ring
  simp only [wVec, h, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_six,
    Real.sin_pi_div_six, Prod.mk.injEq]
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- `u_i` is orthogonal to `u_i^⊥`. -/
lemma uVec_dot_uPerpVec (i : Fin 6) :
    (uVec i).1 * (uPerpVec i).1 + (uVec i).2 * (uPerpVec i).2 = 0 := by
  simp only [uVec, uPerpVec]
  ring

/-- `u_i` is a unit vector. -/
lemma uVec_norm_sq (i : Fin 6) : (uVec i).1 ^ 2 + (uVec i).2 ^ 2 = 1 := by
  simp only [uVec, Real.cos_sq_add_sin_sq]

/-- `u_i^⊥` is a unit vector. -/
lemma uPerpVec_norm_sq (i : Fin 6) : (uPerpVec i).1 ^ 2 + (uPerpVec i).2 ^ 2 = 1 := by
  simp only [uPerpVec, neg_sq]
  rw [add_comm]
  exact Real.cos_sq_add_sin_sq _

/-- The even-index `u_i` (`i = 1, 3, 5` in 1-based indexing) equal `v_1, v_2, v_3`
(Section II, following `Eq. (3)`). -/
lemma uVec_eq_vVec :
    uVec 0 = vVec 0 ∧ uVec 2 = vVec 1 ∧ uVec 4 = vVec 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [uVec_zero]; rfl
  · rw [uVec_two]; rfl
  · rw [uVec_four]; rfl

/-! ### Periodic Lattice Incidence Maps -/

/-- Integer Bravais-basis coordinates `(n₁, n₂)` of `w_i = n₁ w_1 + n₂ w_2`. -/
def fNeighborStep : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | 5 => (1, -1)

/-- Six nearest neighbors `R + w_i` of an `f`-orbital site `R ∈ Λ_f` on `FCell L₁ L₂`. -/
def fNeighbor {L₁ L₂ : ℕ} (R : FCell L₁ L₂) (i : Fin 6) : FCell L₁ L₂ :=
  (R.1 + (fNeighborStep i).1, R.2 + (fNeighborStep i).2)

/-- Six honeycomb vertices `R + u_i ∈ Λ_p` surrounding plaquette center `R ∈ Λ_f`. -/
def hexVertex {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : Fin 6 → PSite L₁ L₂
  | 0 => (.A, (R.1, R.2))
  | 1 => (.B, (R.1, R.2))
  | 2 => (.A, (R.1 - 1, R.2 + 1))
  | 3 => (.B, (R.1 - 1, R.2))
  | 4 => (.A, (R.1 - 1, R.2))
  | 5 => (.B, (R.1, R.2 - 1))

/-- Three `B`-sublattice nearest neighbors `r_A(R) + v_j` of `A`-site `(.A, R)`. -/
def honeycombNeighbor {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : Fin 3 → PSite L₁ L₂
  | 0 => (.B, (R.1 + 1, R.2 - 1))
  | 1 => (.B, (R.1, R.2))
  | 2 => (.B, (R.1, R.2 - 1))

@[simp] lemma fNeighbor_zero {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : fNeighbor R 0 = (R.1 + 1, R.2) := by
  simp [fNeighbor, fNeighborStep]
@[simp] lemma fNeighbor_one {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : fNeighbor R 1 = (R.1, R.2 + 1) := by
  simp [fNeighbor, fNeighborStep]
@[simp] lemma fNeighbor_two {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : fNeighbor R 2 = (R.1 - 1, R.2 + 1) := by
  simp [fNeighbor, fNeighborStep, sub_eq_add_neg]
@[simp] lemma fNeighbor_three {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : fNeighbor R 3 = (R.1 - 1, R.2) := by
  simp [fNeighbor, fNeighborStep, sub_eq_add_neg]
@[simp] lemma fNeighbor_four {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : fNeighbor R 4 = (R.1, R.2 - 1) := by
  simp [fNeighbor, fNeighborStep, sub_eq_add_neg]
@[simp] lemma fNeighbor_five {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    fNeighbor R 5 = (R.1 + 1, R.2 - 1) := by
  simp [fNeighbor, fNeighborStep, sub_eq_add_neg]

@[simp] lemma hexVertex_zero {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : hexVertex R 0 = (.A, (R.1, R.2)) := rfl
@[simp] lemma hexVertex_one {L₁ L₂ : ℕ} (R : FCell L₁ L₂) : hexVertex R 1 = (.B, (R.1, R.2)) := rfl
@[simp] lemma hexVertex_two {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    hexVertex R 2 = (.A, (R.1 - 1, R.2 + 1)) := rfl
@[simp] lemma hexVertex_three {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    hexVertex R 3 = (.B, (R.1 - 1, R.2)) := rfl
@[simp] lemma hexVertex_four {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    hexVertex R 4 = (.A, (R.1 - 1, R.2)) := rfl
@[simp] lemma hexVertex_five {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    hexVertex R 5 = (.B, (R.1, R.2 - 1)) := rfl

@[simp] lemma honeycombNeighbor_zero {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    honeycombNeighbor R 0 = (.B, (R.1 + 1, R.2 - 1)) := rfl
@[simp] lemma honeycombNeighbor_one {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    honeycombNeighbor R 1 = (.B, (R.1, R.2)) := rfl
@[simp] lemma honeycombNeighbor_two {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    honeycombNeighbor R 2 = (.B, (R.1, R.2 - 1)) := rfl

lemma hexVertex_zero_shared {L₁ L₂ : ℕ} (R₀ : FCell L₁ L₂) :
    hexVertex (fNeighbor R₀ 0) 4 = hexVertex R₀ 0 ∧
      hexVertex (fNeighbor R₀ 5) 2 = hexVertex R₀ 0 := by
  simp [hexVertex, fNeighbor, fNeighborStep]

lemma hexVertex_three_shared {L₁ L₂ : ℕ} (R₀ : FCell L₁ L₂) :
    hexVertex (fNeighbor R₀ 3) 1 = hexVertex R₀ 3 ∧
      hexVertex (fNeighbor R₀ 2) 5 = hexVertex R₀ 3 := by
  simp [hexVertex, fNeighbor, fNeighborStep, sub_eq_add_neg]

lemma honeycombNeighbor_eq_hexVertex {L₁ L₂ : ℕ} (R : FCell L₁ L₂) :
    honeycombNeighbor R 0 = hexVertex (fNeighbor R 0) 5 ∧
      honeycombNeighbor R 1 = hexVertex R 1 ∧
      honeycombNeighbor R 2 = hexVertex R 5 := by
  simp [honeycombNeighbor, hexVertex, fNeighbor, fNeighborStep]

/-! ### Fermionic Operators and Model Hamiltonians (`Eqs. (1)–(5)`, `Theorem 1`) -/

section Hamiltonians

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- `f`-orbital electron creation operator `f†_{R, σ}`. -/
noncomputable def fCreate (R : FCell L₁ L₂) (σ : Spin) : FockOp (OrbitalSite L₁ L₂) :=
  createOp (.fSite R) σ

/-- `f`-orbital electron annihilation operator `f_{R, σ}`. -/
noncomputable def fAnnihilate (R : FCell L₁ L₂) (σ : Spin) : FockOp (OrbitalSite L₁ L₂) :=
  annihilateOp (.fSite R) σ

/-- `f`-orbital number operator `n_{R, f, σ} = f†_{R, σ} f_{R, σ}`. -/
noncomputable def fNumOp (R : FCell L₁ L₂) (σ : Spin) : FockOp (OrbitalSite L₁ L₂) :=
  numOp (.fSite R) σ

/-- `p`-orbital electron creation operator `p†_{r, o, σ}`. -/
noncomputable def pCreate (r : PSite L₁ L₂) (o : POrbital) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  createOp (.pSite r o) σ

/-- `p`-orbital electron annihilation operator `p_{r, o, σ}`. -/
noncomputable def pAnnihilate (r : PSite L₁ L₂) (o : POrbital) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  annihilateOp (.pSite r o) σ

/-- `p`-orbital number operator `n_{r, o, σ} = p†_{r, o, σ} p_{r, o, σ}`. -/
noncomputable def pNumOp (r : PSite L₁ L₂) (o : POrbital) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  numOp (.pSite r o) σ

/-- Direction-projected `p`-orbital creation operator
`d · p†_{r, σ} = d_x p†_{r, x, σ} + d_y p†_{r, y, σ}`. -/
noncomputable def pProjCreate (r : PSite L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  (d.1 : ℂ) • pCreate r .px σ + (d.2 : ℂ) • pCreate r .py σ

/-- Direction-projected `p`-orbital annihilation operator
`p_{r, d, σ} = d_x p_{r, x, σ} + d_y p_{r, y, σ}`. -/
noncomputable def pProjAnnihilate (r : PSite L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  (d.1 : ℂ) • pAnnihilate r .px σ + (d.2 : ℂ) • pAnnihilate r .py σ

/-- Honeycomb `p`-orbital sigma-bonding kinetic term `H_K^p` (`Eq. (1)`). -/
noncomputable def kineticP (t_p : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  (t_p : ℂ) • ∑ R : FCell L₁ L₂, ∑ σ : Spin, ∑ j : Fin 3,
    (pProjCreate (honeycombNeighbor R j) (vVec j) σ * pProjAnnihilate (.A, R) (vVec j) σ +
      pProjCreate (.A, R) (vVec j) σ * pProjAnnihilate (honeycombNeighbor R j) (vVec j) σ)

/-- Triangular `f`-orbital nearest-neighbor hopping term `H_K^f` (`Eq. (2)`, summing over all
six directed nearest-neighbor vectors `w_i` without double-counting `+ h.c.`; see
`README.md#formalization-notes`). -/
noncomputable def kineticF (t_f : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  (t_f : ℂ) • ∑ R : FCell L₁ L₂, ∑ σ : Spin, ∑ i : Fin 6,
    fCreate (fNeighbor R i) σ * fAnnihilate R σ

/-- Inter-layer `f`-`p` hopping term `H_K^{fp}` (`Eq. (3)`). -/
noncomputable def kineticFP (t_fp : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  (t_fp : ℂ) • ∑ R : FCell L₁ L₂, ∑ σ : Spin, ∑ i : Fin 6,
    (((-1 : ℂ) ^ i.val) •
      (fCreate R σ * pProjAnnihilate (hexVertex R i) (uPerpVec i) σ +
        pProjCreate (hexVertex R i) (uPerpVec i) σ * fAnnihilate R σ))

/-- Total kinetic Hamiltonian `H_K = H_K^p + H_K^f + H_K^{fp}` (Section II, preceding `Eq. (1)`). -/
noncomputable def kineticHam (t_p t_f t_fp : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  kineticP t_p + kineticF t_f + kineticFP t_fp

/-- Total `p`-orbital electron number operator
`N̂_p = ∑_{r ∈ Λ_p} ∑_{o=p_x,p_y} ∑_σ n_{r, o, σ}`. -/
noncomputable def totalNumP : FockOp (OrbitalSite L₁ L₂) :=
  ∑ r : PSite L₁ L₂, ∑ o : POrbital, ∑ σ : Spin, pNumOp r o σ

/-- Total `f`-orbital electron number operator `N̂_f = ∑_{R ∈ Λ_f} ∑_σ n_{R, f, σ}`. -/
noncomputable def totalNumF : FockOp (OrbitalSite L₁ L₂) :=
  ∑ R : FCell L₁ L₂, ∑ σ : Spin, fNumOp R σ

/-- Chemical potential Hamiltonian `H_μ = -μ_p N̂_p - μ_f N̂_f`
(Section II, preceding `Eq. (4)`). -/
noncomputable def chemPotHam (μ_p μ_f : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  -((μ_p : ℂ) • totalNumP) - ((μ_f : ℂ) • totalNumF)

/-- Particle-hole-symmetric intra-orbital Hubbard interaction `H_U` (`Eq. (4)`). -/
noncomputable def hubbardHam (U_p U_f : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  (U_p : ℂ) • ∑ r : PSite L₁ L₂, ∑ o : POrbital,
      (pNumOp r o .up - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) *
        (pNumOp r o .down - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) +
    (U_f : ℂ) • ∑ R : FCell L₁ L₂,
      (fNumOp R .up - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) *
        (fNumOp R .down - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂))))

/-- Normal-ordered intra-orbital Hubbard interaction `H_U'` (Section II, following `Eq. (4)`). -/
noncomputable def hubbardNormalHam (U_p U_f : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  (U_p : ℂ) • ∑ r : PSite L₁ L₂, ∑ o : POrbital, pNumOp r o .up * pNumOp r o .down +
    (U_f : ℂ) • ∑ R : FCell L₁ L₂, fNumOp R .up * fNumOp R .down

/-- On-site Hund's coupling `H_J` between `p_x` and `p_y` orbitals (`Eq. (5)`). -/
noncomputable def hundHam (J : ℝ) : FockOp (OrbitalSite L₁ L₂) :=
  ∑ r : PSite L₁ L₂, hundPairOp J (.pSite r .px) (.pSite r .py)

/-- Full interacting two-layer Hamiltonian `H = H_K + H_μ + H_U + H_J`. -/
noncomputable def totalHam (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    FockOp (OrbitalSite L₁ L₂) :=
  kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f + hubbardHam U_p U_f + hundHam J

/-- Particle-hole transformed Hamiltonian `H^{(ph)} = -H_K + H_U + H_J - (J/2) N̂_p - H_μ`
(Section III.B, `Theorem 1`). -/
noncomputable def phHam (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    FockOp (OrbitalSite L₁ L₂) :=
  -kineticHam t_p t_f t_fp + hubbardHam U_p U_f + hundHam J -
    (((J / 2 : ℝ) : ℂ) • totalNumP) - chemPotHam μ_p μ_f

lemma fCreate_def (R : FCell L₁ L₂) (σ : Spin) :
    fCreate R σ = createOp (.fSite R) σ := rfl
lemma fAnnihilate_def (R : FCell L₁ L₂) (σ : Spin) :
    fAnnihilate R σ = annihilateOp (.fSite R) σ := rfl
lemma fNumOp_def (R : FCell L₁ L₂) (σ : Spin) :
    fNumOp R σ = numOp (.fSite R) σ := rfl
lemma pCreate_def (r : PSite L₁ L₂) (o : POrbital) (σ : Spin) :
    pCreate r o σ = createOp (.pSite r o) σ := rfl
lemma pAnnihilate_def (r : PSite L₁ L₂) (o : POrbital) (σ : Spin) :
    pAnnihilate r o σ = annihilateOp (.pSite r o) σ := rfl
lemma pNumOp_def (r : PSite L₁ L₂) (o : POrbital) (σ : Spin) :
    pNumOp r o σ = numOp (.pSite r o) σ := rfl
lemma pProjCreate_def (r : PSite L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    pProjCreate r d σ = (d.1 : ℂ) • pCreate r .px σ + (d.2 : ℂ) • pCreate r .py σ := rfl
lemma pProjAnnihilate_def (r : PSite L₁ L₂) (d : ℝ × ℝ) (σ : Spin) :
    pProjAnnihilate r d σ =
      (d.1 : ℂ) • pAnnihilate r .px σ + (d.2 : ℂ) • pAnnihilate r .py σ := rfl
lemma kineticP_def (t_p : ℝ) :
    (kineticP t_p : FockOp (OrbitalSite L₁ L₂)) =
      (t_p : ℂ) • ∑ R : FCell L₁ L₂, ∑ σ : Spin, ∑ j : Fin 3,
        (pProjCreate (honeycombNeighbor R j) (vVec j) σ * pProjAnnihilate (.A, R) (vVec j) σ +
          pProjCreate (.A, R) (vVec j) σ * pProjAnnihilate (honeycombNeighbor R j) (vVec j) σ) :=
  rfl
lemma kineticF_def (t_f : ℝ) :
    (kineticF t_f : FockOp (OrbitalSite L₁ L₂)) =
      (t_f : ℂ) • ∑ R : FCell L₁ L₂, ∑ σ : Spin, ∑ i : Fin 6,
        fCreate (fNeighbor R i) σ * fAnnihilate R σ := rfl
lemma kineticFP_def (t_fp : ℝ) :
    (kineticFP t_fp : FockOp (OrbitalSite L₁ L₂)) =
      (t_fp : ℂ) • ∑ R : FCell L₁ L₂, ∑ σ : Spin, ∑ i : Fin 6,
        (((-1 : ℂ) ^ i.val) •
          (fCreate R σ * pProjAnnihilate (hexVertex R i) (uPerpVec i) σ +
            pProjCreate (hexVertex R i) (uPerpVec i) σ * fAnnihilate R σ)) := rfl
lemma kineticHam_def (t_p t_f t_fp : ℝ) :
    (kineticHam t_p t_f t_fp : FockOp (OrbitalSite L₁ L₂)) =
      kineticP t_p + kineticF t_f + kineticFP t_fp := rfl
lemma totalNumP_def :
    (totalNumP : FockOp (OrbitalSite L₁ L₂)) =
      ∑ r : PSite L₁ L₂, ∑ o : POrbital, ∑ σ : Spin, pNumOp r o σ := rfl
lemma totalNumF_def :
    (totalNumF : FockOp (OrbitalSite L₁ L₂)) =
      ∑ R : FCell L₁ L₂, ∑ σ : Spin, fNumOp R σ := rfl
lemma chemPotHam_def (μ_p μ_f : ℝ) :
    (chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)) =
      -((μ_p : ℂ) • totalNumP) - ((μ_f : ℂ) • totalNumF) := rfl
lemma hubbardHam_def (U_p U_f : ℝ) :
    (hubbardHam U_p U_f : FockOp (OrbitalSite L₁ L₂)) =
      (U_p : ℂ) • ∑ r : PSite L₁ L₂, ∑ o : POrbital,
          (pNumOp r o .up - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) *
            (pNumOp r o .down - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) +
        (U_f : ℂ) • ∑ R : FCell L₁ L₂,
          (fNumOp R .up - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) *
            (fNumOp R .down - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) := rfl
lemma hubbardNormalHam_def (U_p U_f : ℝ) :
    (hubbardNormalHam U_p U_f : FockOp (OrbitalSite L₁ L₂)) =
      (U_p : ℂ) • ∑ r : PSite L₁ L₂, ∑ o : POrbital, pNumOp r o .up * pNumOp r o .down +
        (U_f : ℂ) • ∑ R : FCell L₁ L₂, fNumOp R .up * fNumOp R .down := rfl
lemma hundHam_def (J : ℝ) :
    (hundHam J : FockOp (OrbitalSite L₁ L₂)) =
      ∑ r : PSite L₁ L₂, hundPairOp J (.pSite r .px) (.pSite r .py) := rfl
lemma totalHam_def (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    (totalHam t_p t_f t_fp μ_p μ_f U_p U_f J : FockOp (OrbitalSite L₁ L₂)) =
      kineticHam t_p t_f t_fp + chemPotHam μ_p μ_f + hubbardHam U_p U_f + hundHam J := rfl
lemma phHam_def (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    (phHam t_p t_f t_fp μ_p μ_f U_p U_f J : FockOp (OrbitalSite L₁ L₂)) =
      -kineticHam t_p t_f t_fp + hubbardHam U_p U_f + hundHam J -
        (((J / 2 : ℝ) : ℂ) • totalNumP) - chemPotHam μ_p μ_f := rfl

/-- Exact decomposition
`H_U = H_U' - (U_p / 2) N̂_p - (U_f / 2) N̂_f + (2 U_p |Λ_p| + U_f |Λ_f|) / 4`
(Section II, following `Eq. (4)`). -/
theorem hubbardHam_eq_normal (U_p U_f : ℝ) :
    (hubbardHam U_p U_f : FockOp (OrbitalSite L₁ L₂)) =
      hubbardNormalHam U_p U_f - (((U_p / 2 : ℝ) : ℂ) • totalNumP) -
        (((U_f / 2 : ℝ) : ℂ) • totalNumF) +
        ((((2 * U_p * Fintype.card (PSite L₁ L₂) +
          U_f * Fintype.card (FCell L₁ L₂)) / 4 : ℝ) : ℂ) • 1) := by
  have hsingle : ∀ (n₁ n₂ : FockOp (OrbitalSite L₁ L₂)),
      (n₁ - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) *
        (n₂ - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) =
      n₁ * n₂ - ((1 / 2 : ℂ) • (n₁ + n₂)) + ((1 / 4 : ℂ) • 1) := by
    intro n₁ n₂
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_sub]
    have hq : ((1 / 2 : ℂ) • ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) =
        (1 / 4 : ℂ) • 1 := by
      rw [smul_smul]; norm_num
    rw [hq]
    module
  simp only [hubbardHam, hubbardNormalHam, totalNumP, totalNumF, hsingle,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr pOrbitalEquivFinTwo, Fintype.card_fin,
    ← Finset.smul_sum, smul_add, smul_sub, smul_smul]
  have hspin : ∀ (g : Spin → FockOp (OrbitalSite L₁ L₂)),
      (∑ σ : Spin, g σ) = g .up + g .down := by
    intro g
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp
  have hU : (((U_p / 2 : ℝ) : ℂ)) = (U_p : ℂ) * (1 / 2 : ℂ) := by push_cast; ring
  have hF : (((U_f / 2 : ℝ) : ℂ)) = (U_f : ℂ) * (1 / 2 : ℂ) := by push_cast; ring
  simp only [hspin, hU, hF]
  push_cast
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Finset.sum_apply, Finset.sum_add_distrib, one_apply_eq_self,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `H_J` is a sum of positive-semidefinite inter-orbital singlet projectors
`H_J = (J / 2) ∑_{r ∈ Λ_p} c†_{r, S=0} c_{r, S=0}` (Section III.B and `Appendix C`, `Eq. (C2)`). -/
theorem hundHam_eq_sum_singlet (J : ℝ) :
    (hundHam J : FockOp (OrbitalSite L₁ L₂)) =
      (((J / 2 : ℝ) : ℂ) • ∑ r : PSite L₁ L₂,
        singletCreate (.pSite r .px) (.pSite r .py) *
          singletAnnihilate (.pSite r .px) (.pSite r .py)) := by
  simp only [hundHam, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact hundPairOp_eq_half_singlet J (by simp)

/-- Under particle-hole conjugation `phConj`, `H` transforms to `H^{(ph)}` up to the constant
energy shift `(J - 4 μ_p) |Λ_p| - 2 μ_f |Λ_f|` (cf. Section III.B, `Theorem 1`). -/
theorem phConj_totalHam (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (t_p t_f t_fp μ_p μ_f U_p U_f J : ℝ) :
    phConj (totalHam t_p t_f t_fp μ_p μ_f U_p U_f J : FockOp (OrbitalSite L₁ L₂)) =
      phHam t_p t_f t_fp μ_p μ_f U_p U_f J +
        ((((J - 4 * μ_p) * Fintype.card (PSite L₁ L₂) -
          2 * μ_f * Fintype.card (FCell L₁ L₂) : ℝ) : ℂ) • 1) := by
  have phConj_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → FockOp (OrbitalSite L₁ L₂)),
      phConj (∑ i ∈ s, f i) = ∑ i ∈ s, phConj (f i) := by
    intro ι s f
    ext ψ
    simp [phConj_apply]
  have phConj_neg : ∀ (A : FockOp (OrbitalSite L₁ L₂)), phConj (-A) = -phConj A := by
    intro A
    ext ψ
    simp [phConj_apply]
  have hph_p : phConj (totalNumP : FockOp (OrbitalSite L₁ L₂)) =
      (((4 * Fintype.card (PSite L₁ L₂) : ℝ) : ℂ) • 1) - totalNumP := by
    simp only [totalNumP, pNumOp, phConj_sum, phConj_numOp, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_congr spinEquivFinTwo,
      Fintype.card_congr pOrbitalEquivFinTwo, Fintype.card_fin]
    push_cast
    module
  have hph_f : phConj (totalNumF : FockOp (OrbitalSite L₁ L₂)) =
      (((2 * Fintype.card (FCell L₁ L₂) : ℝ) : ℂ) • 1) - totalNumF := by
    simp only [totalNumF, fNumOp, phConj_sum, phConj_numOp, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_congr spinEquivFinTwo, Fintype.card_fin]
    push_cast
    module
  have hph_chem : phConj (chemPotHam μ_p μ_f : FockOp (OrbitalSite L₁ L₂)) =
      -chemPotHam μ_p μ_f -
        ((((4 * μ_p * Fintype.card (PSite L₁ L₂) +
          2 * μ_f * Fintype.card (FCell L₁ L₂)) : ℝ) : ℂ) • 1) := by
    simp only [chemPotHam, phConj_sub, phConj_neg, phConj_smul, hph_p, hph_f]
    push_cast
    module
  have hph_kinP : phConj (kineticP t_p : FockOp (OrbitalSite L₁ L₂)) = -kineticP t_p := by
    simp only [kineticP, pProjCreate, pProjAnnihilate, pCreate, pAnnihilate,
      phConj_smul, phConj_sum, phConj_add, phConj_mul, phConj_createOp, phConj_annihilateOp]
    rw [← smul_neg (t_p : ℂ)]
    refine congrArg (fun z : FockOp (OrbitalSite L₁ L₂) ↦ (t_p : ℂ) • z) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcar : ∀ (r₁ r₂ : PSite L₁ L₂) (o₁ o₂ : POrbital), r₁ ≠ r₂ →
        (annihilateOp (.pSite r₁ o₁) σ : FockOp (OrbitalSite L₁ L₂)) *
          createOp (.pSite r₂ o₂) σ =
        -(createOp (.pSite r₂ o₂) σ * annihilateOp (.pSite r₁ o₁) σ) := by
      intro r₁ r₂ o₁ o₂ hr
      have h := createOp_mul_annihilateOp_add_swap
        (OrbitalSite.pSite r₂ o₂) (OrbitalSite.pSite r₁ o₁) σ σ
      simp only [OrbitalSite.pSite.injEq, Prod.mk.injEq, hr.symm, false_and, ite_false] at h
      exact eq_neg_of_add_eq_zero_right h
    have hne : honeycombNeighbor R j ≠ (.A, R) := by
      fin_cases j <;> simp [honeycombNeighbor]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [hcar _ _ .px .px hne, hcar _ _ .px .py hne, hcar _ _ .py .px hne, hcar _ _ .py .py hne,
      hcar _ _ .px .px hne.symm, hcar _ _ .px .py hne.symm,
      hcar _ _ .py .px hne.symm, hcar _ _ .py .py hne.symm]
    module
  have hph_kinF : phConj (kineticF t_f : FockOp (OrbitalSite L₁ L₂)) = -kineticF t_f := by
    simp only [kineticF, fCreate, fAnnihilate, phConj_smul, phConj_sum, phConj_mul,
      phConj_createOp, phConj_annihilateOp]
    rw [← smul_neg (t_f : ℂ)]
    refine congrArg (fun z : FockOp (OrbitalSite L₁ L₂) ↦ (t_f : ℂ) • z) ?_
    have hstep : ∀ (R : FCell L₁ L₂) (σ : Spin) (i : Fin 6),
        (annihilateOp (OrbitalSite.fSite (fNeighbor R i)) σ : FockOp (OrbitalSite L₁ L₂)) *
          createOp (.fSite R) σ =
        -(createOp (.fSite R) σ * annihilateOp (OrbitalSite.fSite (fNeighbor R i)) σ) := by
      intro R σ i
      have hone₁ : (1 : ZMod L₁) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hone₂ : (1 : ZMod L₂) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hR : fNeighbor R i ≠ R := by
        intro heq
        fin_cases i <;> dsimp only [fNeighbor, fNeighborStep] at heq
        · exact hone₁ (by linear_combination congrArg Prod.fst heq)
        · exact hone₂ (by linear_combination congrArg Prod.snd heq)
        · exact hone₂ (by linear_combination congrArg Prod.snd heq)
        · exact hone₁ (by linear_combination -congrArg Prod.fst heq)
        · exact hone₂ (by linear_combination -congrArg Prod.snd heq)
        · exact hone₂ (by linear_combination -congrArg Prod.snd heq)
      have h1 := createOp_mul_annihilateOp_add_swap (OrbitalSite.fSite R)
        (.fSite (fNeighbor R i)) σ σ
      simp only [OrbitalSite.fSite.injEq, Prod.mk.injEq, Ne.symm hR, false_and, ite_false] at h1
      exact eq_neg_of_add_eq_zero_right h1
    simp only [hstep, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset (FCell L₁ L₂)))]
    conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (FCell L₁ L₂)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (FCell L₁ L₂)))]
    conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (FCell L₁ L₂)))]
    let opp : Fin 6 ≃ Fin 6 := Equiv.addRight 3
    rw [← Equiv.sum_comp opp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hopp : ∀ R : FCell L₁ L₂, fNeighbor (fNeighbor R i) (opp i) = R := by
      intro R
      fin_cases i <;> simp [opp, fNeighbor, fNeighborStep]
    let shift : FCell L₁ L₂ ≃ FCell L₁ L₂ :=
      { toFun := fun R ↦ fNeighbor R i
        invFun := fun R ↦ fNeighbor R (opp i)
        left_inv := hopp
        right_inv := fun R ↦ by
          fin_cases i <;> simp [opp, fNeighbor, fNeighborStep] }
    conv_lhs => rw [← Equiv.sum_comp shift]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    simp only [shift, Equiv.coe_fn_mk, hopp R]
  have hph_kinFP : phConj (kineticFP t_fp : FockOp (OrbitalSite L₁ L₂)) = -kineticFP t_fp := by
    simp only [kineticFP, fCreate, fAnnihilate, pProjCreate, pProjAnnihilate, pCreate, pAnnihilate,
      phConj_smul, phConj_sum, phConj_add, phConj_mul, phConj_createOp, phConj_annihilateOp]
    rw [← smul_neg (t_fp : ℂ)]
    refine congrArg (fun z : FockOp (OrbitalSite L₁ L₂) ↦ (t_fp : ℂ) • z) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_neg ((-1 : ℂ) ^ i.val)]
    refine congrArg (fun z : FockOp (OrbitalSite L₁ L₂) ↦ ((-1 : ℂ) ^ i.val) • z) ?_
    have h1 : ∀ o : POrbital,
        (createOp (OrbitalSite.pSite (hexVertex R i) o) σ : FockOp (OrbitalSite L₁ L₂)) *
          annihilateOp (.fSite R) σ +
        annihilateOp (.fSite R) σ * createOp (OrbitalSite.pSite (hexVertex R i) o) σ = 0 := by
      intro o
      have h := createOp_mul_annihilateOp_add_swap
        (OrbitalSite.pSite (hexVertex R i) o) (.fSite R) σ σ
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, ite_false] at h
      exact h
    have h2 : ∀ o : POrbital,
        (createOp (OrbitalSite.fSite R) σ : FockOp (OrbitalSite L₁ L₂)) *
          annihilateOp (.pSite (hexVertex R i) o) σ +
        annihilateOp (.pSite (hexVertex R i) o) σ * createOp (OrbitalSite.fSite R) σ = 0 := by
      intro o
      have h := createOp_mul_annihilateOp_add_swap
        (OrbitalSite.fSite R) (.pSite (hexVertex R i) o) σ σ
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, ite_false] at h
      exact h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [eq_neg_of_add_eq_zero_right (h1 .px), eq_neg_of_add_eq_zero_right (h1 .py),
      eq_neg_of_add_eq_zero_right (h2 .px), eq_neg_of_add_eq_zero_right (h2 .py)]
    module
  have hph_hubb :
      phConj (hubbardHam U_p U_f : FockOp (OrbitalSite L₁ L₂)) = hubbardHam U_p U_f := by
    have hpair : ∀ (m : OrbitalSite L₁ L₂),
        phConj ((numOp m .up - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) *
          (numOp m .down - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂))))) =
        (numOp m .up - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) *
          (numOp m .down - ((1 / 2 : ℂ) • (1 : FockOp (OrbitalSite L₁ L₂)))) := by
      intro m
      simp only [phConj_mul, phConj_sub, phConj_numOp, phConj_smul, phConj_one]
      have h1 : (1 : FockOp (OrbitalSite L₁ L₂)) - numOp m .up - (1 / 2 : ℂ) • 1 =
          -(numOp m .up - (1 / 2 : ℂ) • 1) := by
        norm_num; module
      have h2 : (1 : FockOp (OrbitalSite L₁ L₂)) - numOp m .down - (1 / 2 : ℂ) • 1 =
          -(numOp m .down - (1 / 2 : ℂ) • 1) := by
        norm_num; module
      rw [h1, h2, neg_mul_neg]
    simp only [hubbardHam, pNumOp, fNumOp, phConj_add, phConj_smul, phConj_sum, hpair]
  have hph_hund : phConj (hundHam J : FockOp (OrbitalSite L₁ L₂)) =
      hundHam J - (((J / 2 : ℝ) : ℂ) • totalNumP) +
        (((J * Fintype.card (PSite L₁ L₂) : ℝ) : ℂ) • 1) := by
    have hsite : ∀ (r : PSite L₁ L₂),
        phConj (hundPairOp J (.pSite r .px) (.pSite r .py) : FockOp (OrbitalSite L₁ L₂)) =
        hundPairOp J (.pSite r .px) (.pSite r .py) -
          (((J / 2 : ℝ) : ℂ) • (pNumOp r .px .up + pNumOp r .px .down +
            pNumOp r .py .up + pNumOp r .py .down)) +
          ((J : ℂ) • 1) := by
      intro r
      have hne : (OrbitalSite.pSite r .px) ≠ (.pSite r .py) := by simp
      rw [hundPairOp_eq_half_singlet J hne]
      simp only [singletCreate_def, singletAnnihilate_def, pNumOp, phConj_smul, phConj_mul,
        phConj_sub, phConj_createOp, phConj_annihilateOp]
      have hcar : ∀ (o₁ o₂ : POrbital) (σ₁ σ₂ : Spin), (o₁, σ₁) ≠ (o₂, σ₂) →
          (annihilateOp (.pSite r o₁) σ₁ : FockOp (OrbitalSite L₁ L₂)) *
            createOp (.pSite r o₂) σ₂ =
          -(createOp (.pSite r o₂) σ₂ * annihilateOp (.pSite r o₁) σ₁) := by
        intro o₁ o₂ σ₁ σ₂ hne'
        have h := createOp_mul_annihilateOp_add_swap (OrbitalSite.pSite r o₂)
          (OrbitalSite.pSite r o₁) σ₂ σ₁
        have hne'' : (OrbitalSite.pSite r o₂, σ₂) ≠ (OrbitalSite.pSite r o₁, σ₁) := by
          intro heq
          apply hne'
          injection heq with ho hs
          injection ho with _ ho'
          exact Prod.ext ho'.symm hs.symm
        simp only [hne'', ite_false] at h
        exact eq_neg_of_add_eq_zero_right h
      have hcarL : ∀ (o₁ o₂ : POrbital) (σ₁ σ₂ : Spin), (o₁, σ₁) ≠ (o₂, σ₂) →
          (createOp (.pSite r o₁) σ₁ : FockOp (OrbitalSite L₁ L₂)) *
            annihilateOp (.pSite r o₂) σ₂ =
          -(annihilateOp (.pSite r o₂) σ₂ * createOp (.pSite r o₁) σ₁) := by
        intro o₁ o₂ σ₁ σ₂ hne'
        rw [hcar o₂ o₁ σ₂ σ₁ hne'.symm, neg_neg]
      have hnum : ∀ (o : POrbital) (σ : Spin),
          (annihilateOp (.pSite r o) σ : FockOp (OrbitalSite L₁ L₂)) * createOp (.pSite r o) σ =
          1 - numOp (.pSite r o) σ := by
        intro o σ
        have h := createOp_mul_annihilateOp_add_swap (OrbitalSite.pSite r o)
          (OrbitalSite.pSite r o) σ σ
        simp only [ite_true, ← numOp_def] at h
        exact eq_sub_of_add_eq' h
      have hcomm : ∀ (o₁ o₂ : POrbital) (σ₁ σ₂ : Spin), (o₁, σ₁) ≠ (o₂, σ₂) →
          (annihilateOp (.pSite r o₁) σ₁ : FockOp (OrbitalSite L₁ L₂)) *
            numOp (.pSite r o₂) σ₂ =
          numOp (.pSite r o₂) σ₂ * annihilateOp (.pSite r o₁) σ₁ := by
        intro o₁ o₂ σ₁ σ₂ hne'
        rw [numOp_def, ← mul_assoc, hcar o₁ o₂ σ₁ σ₂ hne']
        simp only [neg_mul, mul_assoc]
        rw [eq_neg_of_add_eq_zero_right (annihilateOp_mul_annihilateOp_add_swap
          (OrbitalSite.pSite r o₂) (OrbitalSite.pSite r o₁) σ₂ σ₁)]
        simp only [mul_neg, neg_neg]
      have ht1 : (annihilateOp (OrbitalSite.pSite r .py) .down : FockOp (OrbitalSite L₁ L₂)) *
          annihilateOp (OrbitalSite.pSite r .px) .up *
          (createOp (OrbitalSite.pSite r .px) .up * createOp (OrbitalSite.pSite r .py) .down) =
          1 - numOp (OrbitalSite.pSite r .px) .up - numOp (OrbitalSite.pSite r .py) .down +
            numOp (OrbitalSite.pSite r .px) .up * numOp (OrbitalSite.pSite r .py) .down := by
        rw [mul_assoc (annihilateOp (OrbitalSite.pSite r .py) .down),
          ← mul_assoc (annihilateOp (OrbitalSite.pSite r .px) .up)
            (createOp (OrbitalSite.pSite r .px) .up),
          hnum .px .up]
        simp only [one_mul, sub_mul, mul_sub, ← mul_assoc]
        rw [hcomm .py .px .down .up (by decide), mul_assoc (numOp _ _), hnum .py .down]
        simp only [mul_sub, mul_one]
        module
      have ht2 : (annihilateOp (OrbitalSite.pSite r .py) .up : FockOp (OrbitalSite L₁ L₂)) *
          annihilateOp (OrbitalSite.pSite r .px) .down *
          (createOp (OrbitalSite.pSite r .px) .down * createOp (OrbitalSite.pSite r .py) .up) =
          1 - numOp (OrbitalSite.pSite r .px) .down - numOp (OrbitalSite.pSite r .py) .up +
            numOp (OrbitalSite.pSite r .px) .down * numOp (OrbitalSite.pSite r .py) .up := by
        rw [mul_assoc (annihilateOp (OrbitalSite.pSite r .py) .up),
          ← mul_assoc (annihilateOp (OrbitalSite.pSite r .px) .down)
            (createOp (OrbitalSite.pSite r .px) .down),
          hnum .px .down]
        simp only [one_mul, sub_mul, mul_sub, ← mul_assoc]
        rw [hcomm .py .px .up .down (by decide), mul_assoc (numOp _ _), hnum .py .up]
        simp only [mul_sub, mul_one]
        module
      have ht3 : (annihilateOp (OrbitalSite.pSite r .py) .down : FockOp (OrbitalSite L₁ L₂)) *
          annihilateOp (OrbitalSite.pSite r .px) .up *
          (createOp (OrbitalSite.pSite r .px) .down * createOp (OrbitalSite.pSite r .py) .up) =
          createOp (OrbitalSite.pSite r .px) .down * annihilateOp (OrbitalSite.pSite r .px) .up *
            (createOp (OrbitalSite.pSite r .py) .up *
              annihilateOp (OrbitalSite.pSite r .py) .down) := by
        rw [mul_assoc (annihilateOp (OrbitalSite.pSite r .py) .down),
          ← mul_assoc (annihilateOp (OrbitalSite.pSite r .px) .up)
            (createOp (OrbitalSite.pSite r .px) .down),
          hcar .px .px .up .down (by decide)]
        simp only [neg_mul, mul_neg, ← mul_assoc]
        rw [hcar .py .px .down .down (by decide)]
        simp only [neg_mul, neg_neg, mul_assoc]
        rw [← mul_assoc (annihilateOp (OrbitalSite.pSite r .py) .down)
              (annihilateOp (OrbitalSite.pSite r .px) .up),
          eq_neg_of_add_eq_zero_right (annihilateOp_mul_annihilateOp_add_swap
            (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) .up .down)]
        simp only [neg_mul, mul_neg, ← mul_assoc]
        rw [mul_assoc (createOp (OrbitalSite.pSite r .px) .down *
            annihilateOp (OrbitalSite.pSite r .px) .up),
          hcar .py .py .down .up (by decide)]
        simp only [mul_neg, neg_neg, ← mul_assoc]
      have ht4 : (annihilateOp (OrbitalSite.pSite r .py) .up : FockOp (OrbitalSite L₁ L₂)) *
          annihilateOp (OrbitalSite.pSite r .px) .down *
          (createOp (OrbitalSite.pSite r .px) .up * createOp (OrbitalSite.pSite r .py) .down) =
          createOp (OrbitalSite.pSite r .px) .up * annihilateOp (OrbitalSite.pSite r .px) .down *
            (createOp (OrbitalSite.pSite r .py) .down *
              annihilateOp (OrbitalSite.pSite r .py) .up) := by
        rw [mul_assoc (annihilateOp (OrbitalSite.pSite r .py) .up),
          ← mul_assoc (annihilateOp (OrbitalSite.pSite r .px) .down)
            (createOp (OrbitalSite.pSite r .px) .up),
          hcar .px .px .down .up (by decide)]
        simp only [neg_mul, mul_neg, ← mul_assoc]
        rw [hcar .py .px .up .up (by decide)]
        simp only [neg_mul, neg_neg, mul_assoc]
        rw [← mul_assoc (annihilateOp (OrbitalSite.pSite r .py) .up)
              (annihilateOp (OrbitalSite.pSite r .px) .down),
          eq_neg_of_add_eq_zero_right (annihilateOp_mul_annihilateOp_add_swap
            (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) .down .up)]
        simp only [neg_mul, mul_neg, ← mul_assoc]
        rw [mul_assoc (createOp (OrbitalSite.pSite r .px) .up *
            annihilateOp (OrbitalSite.pSite r .px) .down),
          hcar .py .py .up .down (by decide)]
        simp only [mul_neg, neg_neg, ← mul_assoc]
      have hr1 : (createOp (OrbitalSite.pSite r .py) .down : FockOp (OrbitalSite L₁ L₂)) *
          createOp (OrbitalSite.pSite r .px) .up *
          (annihilateOp (OrbitalSite.pSite r .px) .up *
            annihilateOp (OrbitalSite.pSite r .py) .down) =
          numOp (OrbitalSite.pSite r .px) .up * numOp (OrbitalSite.pSite r .py) .down := by
        rw [eq_neg_of_add_eq_zero_right (createOp_mul_createOp_add_swap
              (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) .up .down)]
        simp only [neg_mul, mul_assoc]
        rw [← mul_assoc (createOp (OrbitalSite.pSite r .py) .down)
              (annihilateOp (OrbitalSite.pSite r .px) .up),
          hcarL .py .px .down .up (by decide)]
        simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc, ← numOp_def]
        rw [mul_assoc, ← numOp_def]
      have hr2 : (createOp (OrbitalSite.pSite r .py) .up : FockOp (OrbitalSite L₁ L₂)) *
          createOp (OrbitalSite.pSite r .px) .down *
          (annihilateOp (OrbitalSite.pSite r .px) .down *
            annihilateOp (OrbitalSite.pSite r .py) .up) =
          numOp (OrbitalSite.pSite r .px) .down * numOp (OrbitalSite.pSite r .py) .up := by
        rw [eq_neg_of_add_eq_zero_right (createOp_mul_createOp_add_swap
              (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) .down .up)]
        simp only [neg_mul, mul_assoc]
        rw [← mul_assoc (createOp (OrbitalSite.pSite r .py) .up)
              (annihilateOp (OrbitalSite.pSite r .px) .down),
          hcarL .py .px .up .down (by decide)]
        simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc, ← numOp_def]
        rw [mul_assoc, ← numOp_def]
      have hr3 : (createOp (OrbitalSite.pSite r .py) .down : FockOp (OrbitalSite L₁ L₂)) *
          createOp (OrbitalSite.pSite r .px) .up *
          (annihilateOp (OrbitalSite.pSite r .px) .down *
            annihilateOp (OrbitalSite.pSite r .py) .up) =
          createOp (OrbitalSite.pSite r .px) .up * annihilateOp (OrbitalSite.pSite r .px) .down *
            (createOp (OrbitalSite.pSite r .py) .down *
              annihilateOp (OrbitalSite.pSite r .py) .up) := by
        rw [eq_neg_of_add_eq_zero_right (createOp_mul_createOp_add_swap
              (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) .up .down)]
        simp only [neg_mul, mul_assoc]
        rw [← mul_assoc (createOp (OrbitalSite.pSite r .py) .down)
              (annihilateOp (OrbitalSite.pSite r .px) .down),
          hcarL .py .px .down .down (by decide)]
        simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      have hr4 : (createOp (OrbitalSite.pSite r .py) .up : FockOp (OrbitalSite L₁ L₂)) *
          createOp (OrbitalSite.pSite r .px) .down *
          (annihilateOp (OrbitalSite.pSite r .px) .up *
            annihilateOp (OrbitalSite.pSite r .py) .down) =
          createOp (OrbitalSite.pSite r .px) .down * annihilateOp (OrbitalSite.pSite r .px) .up *
            (createOp (OrbitalSite.pSite r .py) .up *
              annihilateOp (OrbitalSite.pSite r .py) .down) := by
        rw [eq_neg_of_add_eq_zero_right (createOp_mul_createOp_add_swap
              (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) .down .up)]
        simp only [neg_mul, mul_assoc]
        rw [← mul_assoc (createOp (OrbitalSite.pSite r .py) .up)
              (annihilateOp (OrbitalSite.pSite r .px) .up),
          hcarL .py .px .up .up (by decide)]
        simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      simp only [sub_mul, mul_sub]
      rw [ht1, ht2, ht3, ht4, hr1, hr2, hr3, hr4]
      refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    simp only [hundHam, totalNumP, phConj_sum, hsite, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum]
    have hinner : ∀ (r : PSite L₁ L₂),
        (∑ o : POrbital, ∑ σ : Spin, pNumOp r o σ) =
          pNumOp r .px .up + pNumOp r .px .down + pNumOp r .py .up + pNumOp r .py .down := by
      intro r
      rw [← Equiv.sum_comp pOrbitalEquivFinTwo.symm, Fin.sum_univ_two]
      simp only [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two,
        spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
      rw [← add_assoc]; rfl
    simp only [hinner, Finset.sum_add_distrib]
    refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.sum_apply, Finset.sum_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  simp only [totalHam, kineticHam, phHam, phConj_add, hph_kinP, hph_kinF, hph_kinFP, hph_chem,
    hph_hubb, hph_hund]
  push_cast
  module

end Hamiltonians

end

end Papers.arxiv_2011_10554
