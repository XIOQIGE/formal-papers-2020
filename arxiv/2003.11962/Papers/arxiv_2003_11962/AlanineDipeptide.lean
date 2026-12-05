module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2003_11962.ThreeAtomPotential

/-!
# Alanine-Dipeptide Bonded Potential Energy Model

This module formalizes under standard Lean axioms the 5-atom heavy-atom backbone bonded potential
energy model for alanine-dipeptide from `arXiv:2003.11962v1`:
5-atom 3D configuration `AlanineBackbone`, harmonic bond and bond-angle terms, dihedral torsion
angles `dihedralTorsionAngle` via `Complex.arg`, unique zero-energy torsion minimum on
`(-π, π]`, Table 5 force-field constants, and nonnegative measurable `alanineBondedPotential`.

## Main declarations

* `Papers.arxiv_2003_11962.AlanineBackbone`,
  `Papers.arxiv_2003_11962.harmonicBondEnergy`,
  `Papers.arxiv_2003_11962.harmonicAngleEnergy`,
  `Papers.arxiv_2003_11962.euclideanCross`,
  `Papers.arxiv_2003_11962.dihedralTorsionAngle`,
  `Papers.arxiv_2003_11962.torsionAngleEnergy`,
  `Papers.arxiv_2003_11962.torsionAngleEnergy_eq_one_sub_cos`,
  `Papers.arxiv_2003_11962.torsionAngleEnergy_nonneg`,
  `Papers.arxiv_2003_11962.torsionAngleEnergy_eq_zero_iff`,
  `Papers.arxiv_2003_11962.alanineKCC`, `Papers.arxiv_2003_11962.alanineRCC`,
  `Papers.arxiv_2003_11962.alanineKCN`, `Papers.arxiv_2003_11962.alanineRCN`,
  `Papers.arxiv_2003_11962.alanineKCCN`, `Papers.arxiv_2003_11962.alanineThetaCCN`,
  `Papers.arxiv_2003_11962.alanineKCNC`, `Papers.arxiv_2003_11962.alanineThetaCNC`,
  `Papers.arxiv_2003_11962.alanineKPhi`, `Papers.arxiv_2003_11962.alanineKPsi`,
  `Papers.arxiv_2003_11962.alaninePhi`, `Papers.arxiv_2003_11962.alaninePsi`,
  `Papers.arxiv_2003_11962.alanineBondedPotential`,
  `Papers.arxiv_2003_11962.alanineBondedPotential_nonneg`,
  `Papers.arxiv_2003_11962.measurable_alanineBondedPotential`.

## Source correspondence

* `main2.tex`:
  * , Table 5:
    `AlanineBackbone`, `harmonicBondEnergy`, `harmonicAngleEnergy`, `dihedralTorsionAngle`,
    `torsionAngleEnergy`, `torsionAngleEnergy_eq_one_sub_cos`, `torsionAngleEnergy_nonneg`,
    `torsionAngleEnergy_eq_zero_iff`, `alanineKCC`, `alanineRCC`, `alanineKCN`, `alanineRCN`,
    `alanineKCCN`, `alanineThetaCCN`, `alanineKCNC`, `alanineThetaCNC`, `alanineKPhi`,
    `alanineKPsi`, `alaninePhi`, `alaninePsi`, `alanineBondedPotential`,
    `alanineBondedPotential_nonneg`, `measurable_alanineBondedPotential`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2003_11962

/-! ### Alanine-Dipeptide Bonded Potential Model -/

section AlanineDipeptide

/-- Five-atom heavy-atom 3D backbone configuration $(C_0, N_1, C_{\alpha,2}, C_3, N_4) \in
(\mathbb{R}^3)^5$ for alanine-dipeptide. -/
abbrev AlanineBackbone := Fin 5 → EuclideanSpace ℝ (Fin 3)

/-- Harmonic bond-stretching energy $\frac{1}{2} k_B (\lVert q - p \rVert - r_0)^2$. -/
noncomputable def harmonicBondEnergy (kB r0 : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * kB * (‖q - p‖ - r0) ^ 2

/-- Harmonic bond-angle bending energy $\frac{1}{2} k_A (\angle(p - q, r - q) - \theta_0)^2$. -/
noncomputable def harmonicAngleEnergy (kA θ0 : ℝ) (p q r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * kA * (InnerProductGeometry.angle (p - q) (r - q) - θ0) ^ 2

/-- Three-dimensional Euclidean cross product $u \times v \in \mathbb{R}^3$. -/
def euclideanCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u v)

/-- Proper dihedral torsion angle $\tau(p_0, p_1, p_2, p_3) \in (-\pi, \pi]$ computed from the
normal vectors $n_1 = (p_1 - p_0) \times (p_2 - p_1)$ and $n_2 = (p_2 - p_1) \times (p_3 - p_2)$
via `Complex.arg`. -/
noncomputable def dihedralTorsionAngle (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let b₁ : EuclideanSpace ℝ (Fin 3) := p₁ - p₀
  let b₂ : EuclideanSpace ℝ (Fin 3) := p₂ - p₁
  let b₃ : EuclideanSpace ℝ (Fin 3) := p₃ - p₂
  let n₁ : EuclideanSpace ℝ (Fin 3) := euclideanCross b₁ b₂
  let n₂ : EuclideanSpace ℝ (Fin 3) := euclideanCross b₂ b₃
  let m₁ : EuclideanSpace ℝ (Fin 3) := euclideanCross n₁ b₂
  Complex.arg ((inner ℝ n₁ n₂ : ℂ) + ((‖b₂‖⁻¹ * inner ℝ m₁ n₂ : ℝ) : ℂ) * Complex.I)

/-- Dihedral torsion potential energy $k_T (1 + \cos(\alpha + \pi))$. -/
noncomputable def torsionAngleEnergy (kT α : ℝ) : ℝ :=
  kT * (1 + Real.cos (α + Real.pi))

/-- Definitional unfolding of `harmonicBondEnergy`. -/
theorem harmonicBondEnergy_def (kB r0 : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    harmonicBondEnergy kB r0 p q = (1 / 2) * kB * (‖q - p‖ - r0) ^ 2 := rfl

/-- Pointwise evaluation of `harmonicBondEnergy`. -/
@[simp, grind =] theorem harmonicBondEnergy_apply (kB r0 : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    harmonicBondEnergy kB r0 p q = (1 / 2) * kB * (‖q - p‖ - r0) ^ 2 := rfl

/-- Definitional unfolding of `harmonicAngleEnergy`. -/
theorem harmonicAngleEnergy_def (kA θ0 : ℝ) (p q r : EuclideanSpace ℝ (Fin 3)) :
    harmonicAngleEnergy kA θ0 p q r =
      (1 / 2) * kA * (InnerProductGeometry.angle (p - q) (r - q) - θ0) ^ 2 := rfl

/-- Pointwise evaluation of `harmonicAngleEnergy`. -/
@[simp, grind =] theorem harmonicAngleEnergy_apply (kA θ0 : ℝ)
    (p q r : EuclideanSpace ℝ (Fin 3)) :
    harmonicAngleEnergy kA θ0 p q r =
      (1 / 2) * kA * (InnerProductGeometry.angle (p - q) (r - q) - θ0) ^ 2 := rfl

/-- Definitional unfolding of `torsionAngleEnergy`. -/
theorem torsionAngleEnergy_def (kT α : ℝ) :
    torsionAngleEnergy kT α = kT * (1 + Real.cos (α + Real.pi)) := rfl

/-- Pointwise evaluation of `torsionAngleEnergy`. -/
@[simp, grind =] theorem torsionAngleEnergy_apply (kT α : ℝ) :
    torsionAngleEnergy kT α = kT * (1 + Real.cos (α + Real.pi)) := rfl

/-- Algebraic simplification $k_T (1 + \cos(\alpha + \pi)) = k_T (1 - \cos \alpha)$. -/
theorem torsionAngleEnergy_eq_one_sub_cos (kT α : ℝ) :
    torsionAngleEnergy kT α = kT * (1 - Real.cos α) := by
  rw [torsionAngleEnergy_apply, Real.cos_add_pi, ← sub_eq_add_neg]

/-- Nonnegativity of `torsionAngleEnergy kT α` whenever $0 \le k_T$. -/
theorem torsionAngleEnergy_nonneg {kT : ℝ} (hk : 0 ≤ kT) (α : ℝ) :
    0 ≤ torsionAngleEnergy kT α := by
  rw [torsionAngleEnergy_eq_one_sub_cos]
  exact mul_nonneg hk (sub_nonneg.mpr (Real.cos_le_one α))

/-- Uniqueness of the stable zero-energy torsion conformation on $(-\pi, \pi]$: for $k_T > 0$
and $\alpha \in (-\pi, \pi]$, `torsionAngleEnergy kT α = 0` holds if and only if $\alpha = 0$. -/
theorem torsionAngleEnergy_eq_zero_iff {kT : ℝ} (hk : 0 < kT) {α : ℝ}
    (hα : α ∈ Ioc (-Real.pi) Real.pi) :
    torsionAngleEnergy kT α = 0 ↔ α = 0 := by
  rw [torsionAngleEnergy_eq_one_sub_cos, mul_eq_zero]
  constructor
  · rintro (h0 | hcos)
    · exact absurd h0 hk.ne'
    · have hcos1 : Real.cos α = 1 := (sub_eq_zero.mp hcos).symm
      rw [Real.cos_eq_one_iff] at hcos1
      obtain ⟨k, hk_eq⟩ := hcos1
      have hbounds : (-1 : ℝ) / 2 < (k : ℝ) ∧ (k : ℝ) ≤ 1 / 2 := by
        have hpi := Real.pi_pos
        have h1 : -Real.pi < (k : ℝ) * (2 * Real.pi) := hk_eq ▸ hα.1
        have h2 : (k : ℝ) * (2 * Real.pi) ≤ Real.pi := hk_eq ▸ hα.2
        constructor <;> nlinarith
      have hk0 : k = 0 := by
        have hlt : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hbounds.1] : (-1 : ℝ) < k)
        have hle : k < 1 := by exact_mod_cast (by linarith [hbounds.2] : (k : ℝ) < 1)
        omega
      rw [← hk_eq, hk0]
      simp
  · intro h0
    right
    simp [h0]

/-- Force-field bond-stretching constant $k_{CC} = 1.17 \times 10^6$ for C–C bonds. -/
def alanineKCC : ℝ := 1170000

/-- Equilibrium C–C bond length $r_{CC} = 1.515$. -/
noncomputable def alanineRCC : ℝ := 1515 / 1000

/-- Force-field bond-stretching constant $k_{CN} = 1.147 \times 10^6$ for C–N bonds. -/
def alanineKCN : ℝ := 1147000

/-- Equilibrium C–N bond length $r_{CN} = 1.335$. -/
noncomputable def alanineRCN : ℝ := 1335 / 1000

/-- Force-field bending constant $k_{CCN} = 2.68 \times 10^5$ for C–C–N angles. -/
def alanineKCCN : ℝ := 268000

/-- Equilibrium C–C–N bond angle $\theta_{CCN} = 113.9^\circ$ in radians. -/
noncomputable def alanineThetaCCN : ℝ := (1139 / 10) * (Real.pi / 180)

/-- Force-field bending constant $k_{CNC} = 1.84 \times 10^5$ for C–N–C angles. -/
def alanineKCNC : ℝ := 184000

/-- Equilibrium C–N–C bond angle $\theta_{CNC} = 117.6^\circ$ in radians. -/
noncomputable def alanineThetaCNC : ℝ := (1176 / 10) * (Real.pi / 180)

/-- Torsion barrier height $k_\phi = 3.98 \times 10^4$ for $\phi$. -/
def alanineKPhi : ℝ := 39800

/-- Torsion barrier height $k_\psi = 2.93 \times 10^3$ for $\psi$. -/
def alanineKPsi : ℝ := 2930

/-- Backbone dihedral torsion angle $\phi$ defined by $(C_0, N_1, C_{\alpha,2}, C_3)$. -/
noncomputable def alaninePhi (cfg : AlanineBackbone) : ℝ :=
  dihedralTorsionAngle (cfg 0) (cfg 1) (cfg 2) (cfg 3)

/-- Backbone dihedral torsion angle $\psi$ defined by $(N_1, C_{\alpha,2}, C_3, N_4)$. -/
noncomputable def alaninePsi (cfg : AlanineBackbone) : ℝ :=
  dihedralTorsionAngle (cfg 1) (cfg 2) (cfg 3) (cfg 4)

/-- Total bonded potential energy of the 5-atom alanine-dipeptide backbone configuration
$(C_0, N_1, C_{\alpha,2}, C_3, N_4)$ summing C–C and C–N bond stretching, C–N–C
($C_0$–$N_1$–$C_{\alpha,2}$) and C–C–N ($N_1$–$C_{\alpha,2}$–$C_3$, $C_{\alpha,2}$–$C_3$–$N_4$)
angle bending, and $\phi,\psi$ dihedral torsions. -/
noncomputable def alanineBondedPotential (cfg : AlanineBackbone) : ℝ :=
  harmonicBondEnergy alanineKCC alanineRCC (cfg 2) (cfg 3) +
    harmonicBondEnergy alanineKCN alanineRCN (cfg 0) (cfg 1) +
    harmonicBondEnergy alanineKCN alanineRCN (cfg 1) (cfg 2) +
    harmonicBondEnergy alanineKCN alanineRCN (cfg 3) (cfg 4) +
    harmonicAngleEnergy alanineKCNC alanineThetaCNC (cfg 0) (cfg 1) (cfg 2) +
    harmonicAngleEnergy alanineKCCN alanineThetaCCN (cfg 1) (cfg 2) (cfg 3) +
    harmonicAngleEnergy alanineKCCN alanineThetaCCN (cfg 2) (cfg 3) (cfg 4) +
    torsionAngleEnergy alanineKPhi (alaninePhi cfg) +
    torsionAngleEnergy alanineKPsi (alaninePsi cfg)

/-- Nonnegativity of `alanineBondedPotential` across all configurations in `AlanineBackbone`. -/
theorem alanineBondedPotential_nonneg (cfg : AlanineBackbone) :
    0 ≤ alanineBondedPotential cfg := by
  have hb1 : 0 ≤ harmonicBondEnergy alanineKCC alanineRCC (cfg 2) (cfg 3) := by
    rw [harmonicBondEnergy_apply, alanineKCC]; positivity
  have hb2 : 0 ≤ harmonicBondEnergy alanineKCN alanineRCN (cfg 0) (cfg 1) := by
    rw [harmonicBondEnergy_apply, alanineKCN]; positivity
  have hb3 : 0 ≤ harmonicBondEnergy alanineKCN alanineRCN (cfg 1) (cfg 2) := by
    rw [harmonicBondEnergy_apply, alanineKCN]; positivity
  have hb4 : 0 ≤ harmonicBondEnergy alanineKCN alanineRCN (cfg 3) (cfg 4) := by
    rw [harmonicBondEnergy_apply, alanineKCN]; positivity
  have ha1 : 0 ≤ harmonicAngleEnergy alanineKCNC alanineThetaCNC (cfg 0) (cfg 1) (cfg 2) := by
    rw [harmonicAngleEnergy_apply, alanineKCNC]; positivity
  have ha2 : 0 ≤ harmonicAngleEnergy alanineKCCN alanineThetaCCN (cfg 1) (cfg 2) (cfg 3) := by
    rw [harmonicAngleEnergy_apply, alanineKCCN]; positivity
  have ha3 : 0 ≤ harmonicAngleEnergy alanineKCCN alanineThetaCCN (cfg 2) (cfg 3) (cfg 4) := by
    rw [harmonicAngleEnergy_apply, alanineKCCN]; positivity
  have ht1 : 0 ≤ torsionAngleEnergy alanineKPhi (alaninePhi cfg) :=
    torsionAngleEnergy_nonneg (by norm_num [alanineKPhi]) _
  have ht2 : 0 ≤ torsionAngleEnergy alanineKPsi (alaninePsi cfg) :=
    torsionAngleEnergy_nonneg (by norm_num [alanineKPsi]) _
  unfold alanineBondedPotential
  linarith

private lemma continuous_euclideanCross :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      euclideanCross p.1 p.2) := by
  have hcomp : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      crossProduct p.1 p.2) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        p.1 1 * p.2 2 - p.1 2 * p.2 1)
      fun_prop
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        p.1 2 * p.2 0 - p.1 0 * p.2 2)
      fun_prop
    · change Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        p.1 0 * p.2 1 - p.1 1 * p.2 0)
      fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hcomp

private lemma measurable_dihedralTorsionAngle (i₀ i₁ i₂ i₃ : Fin 5) :
    Measurable (fun cfg : AlanineBackbone ↦
      dihedralTorsionAngle (cfg i₀) (cfg i₁) (cfg i₂) (cfg i₃)) := by
  have hp : ∀ i : Fin 5, Continuous (fun cfg : AlanineBackbone ↦ cfg i) :=
    fun i ↦ continuous_apply i
  have hb1 : Continuous (fun cfg : AlanineBackbone ↦ cfg i₁ - cfg i₀) := (hp i₁).sub (hp i₀)
  have hb2 : Continuous (fun cfg : AlanineBackbone ↦ cfg i₂ - cfg i₁) := (hp i₂).sub (hp i₁)
  have hb3 : Continuous (fun cfg : AlanineBackbone ↦ cfg i₃ - cfg i₂) := (hp i₃).sub (hp i₂)
  have hn1 : Continuous (fun cfg : AlanineBackbone ↦
      euclideanCross (cfg i₁ - cfg i₀) (cfg i₂ - cfg i₁)) :=
    continuous_euclideanCross.comp (hb1.prodMk hb2)
  have hn2 : Continuous (fun cfg : AlanineBackbone ↦
      euclideanCross (cfg i₂ - cfg i₁) (cfg i₃ - cfg i₂)) :=
    continuous_euclideanCross.comp (hb2.prodMk hb3)
  have hm1 : Continuous (fun cfg : AlanineBackbone ↦
      euclideanCross (euclideanCross (cfg i₁ - cfg i₀) (cfg i₂ - cfg i₁)) (cfg i₂ - cfg i₁)) :=
    continuous_euclideanCross.comp (hn1.prodMk hb2)
  have hre : Measurable (fun cfg : AlanineBackbone ↦
      inner ℝ (euclideanCross (cfg i₁ - cfg i₀) (cfg i₂ - cfg i₁))
        (euclideanCross (cfg i₂ - cfg i₁) (cfg i₃ - cfg i₂))) :=
    (hn1.inner hn2).measurable
  have him : Measurable (fun cfg : AlanineBackbone ↦
      ‖cfg i₂ - cfg i₁‖⁻¹ * inner ℝ
        (euclideanCross (euclideanCross (cfg i₁ - cfg i₀) (cfg i₂ - cfg i₁)) (cfg i₂ - cfg i₁))
        (euclideanCross (cfg i₂ - cfg i₁) (cfg i₃ - cfg i₂))) :=
    (hb2.norm.measurable.inv).mul ((hm1.inner hn2).measurable)
  exact Complex.measurable_arg.comp
    ((Complex.continuous_ofReal.measurable.comp hre).add
      ((Complex.continuous_ofReal.measurable.comp him).mul measurable_const))

private lemma measurable_harmonicBondEnergy (kB r0 : ℝ) (i j : Fin 5) :
    Measurable (fun cfg : AlanineBackbone ↦ harmonicBondEnergy kB r0 (cfg i) (cfg j)) := by
  have hp : ∀ k : Fin 5, Continuous (fun cfg : AlanineBackbone ↦ cfg k) :=
    fun k ↦ continuous_apply k
  exact (Continuous.mul continuous_const
    (((hp j).sub (hp i)).norm.sub continuous_const |>.pow 2)).measurable

private lemma measurable_harmonicAngleEnergy (kA θ0 : ℝ) (i j l : Fin 5) :
    Measurable (fun cfg : AlanineBackbone ↦
      harmonicAngleEnergy kA θ0 (cfg i) (cfg j) (cfg l)) := by
  have hp : ∀ k : Fin 5, Continuous (fun cfg : AlanineBackbone ↦ cfg k) :=
    fun k ↦ continuous_apply k
  have hinner : Continuous (fun cfg : AlanineBackbone ↦
      inner ℝ (cfg i - cfg j) (cfg l - cfg j)) :=
    ((hp i).sub (hp j)).inner ((hp l).sub (hp j))
  have hden : Continuous (fun cfg : AlanineBackbone ↦
      ‖cfg i - cfg j‖ * ‖cfg l - cfg j‖) :=
    ((hp i).sub (hp j)).norm.mul ((hp l).sub (hp j)).norm
  have hang : Measurable (fun cfg : AlanineBackbone ↦
      InnerProductGeometry.angle (cfg i - cfg j) (cfg l - cfg j)) := by
    change Measurable (fun cfg : AlanineBackbone ↦
      Real.arccos (inner ℝ (cfg i - cfg j) (cfg l - cfg j) /
        (‖cfg i - cfg j‖ * ‖cfg l - cfg j‖)))
    exact Real.continuous_arccos.measurable.comp (hinner.measurable.div hden.measurable)
  exact measurable_const.mul ((hang.sub measurable_const).pow_const 2)

/-- Borel measurability of `alanineBondedPotential` on `AlanineBackbone`. -/
theorem measurable_alanineBondedPotential : Measurable alanineBondedPotential := by
  have ht1 :
      Measurable (fun cfg : AlanineBackbone ↦ torsionAngleEnergy alanineKPhi (alaninePhi cfg)) :=
    measurable_const.mul (measurable_const.add
      (Real.continuous_cos.measurable.comp
        ((measurable_dihedralTorsionAngle 0 1 2 3).add measurable_const)))
  have ht2 :
      Measurable (fun cfg : AlanineBackbone ↦ torsionAngleEnergy alanineKPsi (alaninePsi cfg)) :=
    measurable_const.mul (measurable_const.add
      (Real.continuous_cos.measurable.comp
        ((measurable_dihedralTorsionAngle 1 2 3 4).add measurable_const)))
  exact (((((((((measurable_harmonicBondEnergy alanineKCC alanineRCC 2 3).add
    (measurable_harmonicBondEnergy alanineKCN alanineRCN 0 1)).add
    (measurable_harmonicBondEnergy alanineKCN alanineRCN 1 2)).add
    (measurable_harmonicBondEnergy alanineKCN alanineRCN 3 4)).add
    (measurable_harmonicAngleEnergy alanineKCNC alanineThetaCNC 0 1 2)).add
    (measurable_harmonicAngleEnergy alanineKCCN alanineThetaCCN 1 2 3)).add
    (measurable_harmonicAngleEnergy alanineKCCN alanineThetaCCN 2 3 4)).add ht1).add ht2)

/-- Strict time-scale stiffness hierarchy across the alanine-dipeptide force-field constants in
Table 5: the reaction coordinate $\psi$ has the smallest barrier $k_\psi = 2.93 \times 10^3$, an
order of magnitude smaller than $k_\phi = 3.98 \times 10^4$, while the C–C bond-stretching mode
$k_{CC} = 1.17 \times 10^6$ is the stiffest mode of the bonded system. -/
theorem alanine_stiffness_hierarchy :
    0 < alanineKPsi ∧
      10 * alanineKPsi < alanineKPhi ∧
      alanineKPhi < alanineKCNC ∧
      alanineKCNC < alanineKCCN ∧
      alanineKCCN < alanineKCN ∧
      alanineKCN < alanineKCC := by
  unfold alanineKPsi alanineKPhi alanineKCNC alanineKCCN alanineKCN alanineKCC
  norm_num

/-- Non-collinear 3D backbone witness achieving the zero-torsion equilibrium conformation
$\phi = 0, \psi = 0$ with unit central bond vectors and nonzero normal cross products. -/
noncomputable def alaninePlanarBackbone : AlanineBackbone
  | 0 => EuclideanSpace.single 1 1
  | 1 => 0
  | 2 => EuclideanSpace.single 0 1
  | 3 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  | 4 => -EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

/-- Non-collinear 3D backbone witness rotated out of plane by $-\pi / 2$ around the central
$N_1$–$C_{\alpha,2}$ bond. -/
noncomputable def alanineOrthogonalBackbone : AlanineBackbone
  | 0 => EuclideanSpace.single 1 1
  | 1 => 0
  | 2 => EuclideanSpace.single 0 1
  | 3 => EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1
  | 4 => EuclideanSpace.single 2 1

/-- Evaluation of `dihedralTorsionAngle`, `alaninePhi`, `alaninePsi`, and `torsionAngleEnergy` on
genuine non-collinear 3D backbones, verifying non-zero bond lengths, non-zero normal vectors, zero
torsion energy on `alaninePlanarBackbone`, and $\phi = -\pi/2$ with positive torsion energy on
`alanineOrthogonalBackbone`. -/
theorem alanine_torsion_benchmarks :
    ‖alaninePlanarBackbone 2 - alaninePlanarBackbone 1‖ = 1 ∧
      ‖alaninePlanarBackbone 3 - alaninePlanarBackbone 2‖ = 1 ∧
      euclideanCross (alaninePlanarBackbone 1 - alaninePlanarBackbone 0)
        (alaninePlanarBackbone 2 - alaninePlanarBackbone 1) ≠ 0 ∧
      alaninePhi alaninePlanarBackbone = 0 ∧
      alaninePsi alaninePlanarBackbone = 0 ∧
      torsionAngleEnergy alanineKPhi (alaninePhi alaninePlanarBackbone) = 0 ∧
      alaninePhi alanineOrthogonalBackbone = -(Real.pi / 2) ∧
      torsionAngleEnergy alanineKPhi (alaninePhi alanineOrthogonalBackbone) = alanineKPhi := by
  have hb2_plan : alaninePlanarBackbone 2 - alaninePlanarBackbone 1 =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    simp [alaninePlanarBackbone]
  have hb3_plan : alaninePlanarBackbone 3 - alaninePlanarBackbone 2 =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    simp [alaninePlanarBackbone]
  have hb1_plan : alaninePlanarBackbone 1 - alaninePlanarBackbone 0 =
      -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    simp [alaninePlanarBackbone]
  have hb4_plan : alaninePlanarBackbone 4 - alaninePlanarBackbone 3 =
      (-2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [alaninePlanarBackbone]; norm_num
  have hb3_orth : alanineOrthogonalBackbone 3 - alanineOrthogonalBackbone 2 =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    simp [alanineOrthogonalBackbone]
  have hn1 : euclideanCross (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanCross, crossProduct]
  have hn2 : euclideanCross (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanCross, crossProduct]
  have hm1 : euclideanCross (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanCross, crossProduct]
  have hn2_psi : euclideanCross (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      ((-2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      (2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanCross, crossProduct]
  have hm1_psi : euclideanCross (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      -EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanCross, crossProduct]
  have hn2_orth : euclideanCross (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanCross, crossProduct]
  have hphi_plan : alaninePhi alaninePlanarBackbone = 0 := by
    simp only [alaninePhi, dihedralTorsionAngle, hb1_plan, hb2_plan, hb3_plan, hn1, hn2, hm1,
      PiLp.norm_single, norm_one, inv_one, one_mul]
    have hi1 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 1 := by simp
    have hi2 : inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hi1, hi2]; simp
  have hpsi_plan : alaninePsi alaninePlanarBackbone = 0 := by
    simp only [alaninePsi, dihedralTorsionAngle, hb2_plan, hb3_plan, hb4_plan, hn2, hn2_psi,
      hm1_psi, PiLp.norm_single, norm_one, inv_one, one_mul]
    have hi1 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        ((2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 2 := by
      rw [inner_smul_right]; simp
    have hi2 : inner ℝ (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        ((2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      rw [inner_neg_left, inner_smul_right, EuclideanSpace.inner_single_right]; simp
    rw [hi1, hi2]
    simp
  have hphi_orth : alaninePhi alanineOrthogonalBackbone = -(Real.pi / 2) := by
    have hb1_o : alanineOrthogonalBackbone 1 - alanineOrthogonalBackbone 0 =
        -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by simp [alanineOrthogonalBackbone]
    have hb2_o : alanineOrthogonalBackbone 2 - alanineOrthogonalBackbone 1 =
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by simp [alanineOrthogonalBackbone]
    simp only [alaninePhi, dihedralTorsionAngle, hb1_o, hb2_o, hb3_orth, hn1, hn2_orth, hm1,
      PiLp.norm_single, norm_one, inv_one, one_mul]
    have hi1 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0 := by
      rw [inner_neg_right, EuclideanSpace.inner_single_right]; simp
    have hi2 : inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = -1 := by simp
    rw [hi1, hi2]
    simp [Complex.arg_neg_I]
  refine ⟨?_, ?_, ?_, hphi_plan, hpsi_plan, ?_, hphi_orth, ?_⟩
  · rw [hb2_plan, PiLp.norm_single, norm_one]
  · rw [hb3_plan, PiLp.norm_single, norm_one]
  · rw [hb1_plan, hb2_plan, hn1]
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    simp at this
  · rw [hphi_plan, torsionAngleEnergy_eq_one_sub_cos, Real.cos_zero, sub_self, mul_zero]
  · rw [hphi_orth, torsionAngleEnergy_eq_one_sub_cos, Real.cos_neg, Real.cos_pi_div_two,
      sub_zero, mul_one]

end AlanineDipeptide

end Papers.arxiv_2003_11962
