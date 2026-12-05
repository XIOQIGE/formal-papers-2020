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

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Core Definitions for Learning Recurrent Neural Net Models of Nonlinear Systems

This module defines the input/output spaces, moduli of continuity, standing assumptions
(Assumptions 2.1–2.3), $\mathcal{L}^\infty$ risk, Lipschitz norm of i/o maps, continuous-time
recurrent neural net (RNN) parameters and model classes $\mathcal{F}(M)$, Bernstein polynomial
operators $B_m$, the linear maps $\mathsf{S}_k$ and $\mathsf{S}^*_k$, and $k$-jet polynomials
$J^k_0$ from Hanson, Raginsky, and Sontag (`arXiv:2011.09573v4`).
-/

public section

namespace Papers.arxiv_2011_09573

open MeasureTheory Filter Topology

/-! ### Moduli of Continuity and Standing Assumptions (Section 2) -/

/-- A function $\omega : \mathbb{R} \to \mathbb{R}$ is a modulus of continuity in the sense of
Section 2 if it is nondecreasing on $[0, \infty)$ and satisfies
$\lim_{\delta \downarrow 0} \omega(\delta) = \omega(0) = 0$. -/
def IsModulusOfContinuity (ω : ℝ → ℝ) : Prop :=
  MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)

lemma isModulusOfContinuity_def (ω : ℝ → ℝ) :
    IsModulusOfContinuity ω =
      (MonotoneOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)) := by rfl

/-- A function $u \in C([0, T])$ has modulus of continuity $\omega$ if $\omega$ is a modulus of
continuity majorizing $\omega_u(\delta)$ for all $\delta \ge 0$. -/
def HasModulusOfContinuity {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ)) (ω : ℝ → ℝ) : Prop :=
  IsModulusOfContinuity ω ∧ ∀ δ, 0 ≤ δ → Metric.modulusOfContinuity u δ ≤ ω δ

lemma hasModulusOfContinuity_def {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ)) (ω : ℝ → ℝ) :
    HasModulusOfContinuity u ω =
      (IsModulusOfContinuity ω ∧ ∀ δ, 0 ≤ δ → Metric.modulusOfContinuity u δ ≤ ω δ) := by rfl

/-- Any modulus of continuity is nonnegative on $[0, \infty)$. -/
theorem IsModulusOfContinuity.nonneg {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ ω δ := by
  have h := hω.1 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hδ hδ
  rwa [hω.2.1] at h

/-- The exact modulus of continuity of $u \in C([0, T])$ is itself a modulus of continuity
for $u$. -/
theorem hasModulusOfContinuity_self {T : ℝ} (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    HasModulusOfContinuity u (Metric.modulusOfContinuity u) := by
  have hbdd : Bornology.IsBounded ((fun x : Set.Icc (0 : ℝ) T ↦ u x) '' Set.univ) := by
    rw [Set.image_univ]
    exact (isCompact_range u.continuous).isBounded
  refine ⟨⟨?_, Metric.modulusOfContinuity_of_nonpos u le_rfl,
    Metric.tendsto_modulusOfContinuity_of_compactSpace u⟩, fun _ _ ↦ le_rfl⟩
  intro a _ b _ hab
  exact Metric.modulusOfContinuityOn_mono hbdd hab

/-- Assumption 2.1 (`as:equicontinuous`): the input class $\mathcal{U} \subset C([0, T])$ is
nonempty, uniformly bounded with $R = \sup_{u \in \mathcal{U}} \|u\|_\infty < \infty$, and
equicontinuous with common modulus of continuity $\omega_{\mathcal{U}}$. -/
def Assumption21 {T : ℝ} (U : Set C(Set.Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU : ℝ → ℝ) : Prop :=
  U.Nonempty ∧ BddAbove ((norm : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) '' U) ∧
    R = sSup ((norm : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) '' U) ∧
    IsModulusOfContinuity ωU ∧
    ∀ u ∈ U, ∀ δ, 0 ≤ δ → Metric.modulusOfContinuity u δ ≤ ωU δ

lemma assumption21_def {T : ℝ} (U : Set C(Set.Icc (0 : ℝ) T, ℝ)) (R : ℝ) (ωU : ℝ → ℝ) :
    Assumption21 U R ωU =
      (U.Nonempty ∧ BddAbove ((norm : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) '' U) ∧
        R = sSup ((norm : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) '' U) ∧
        IsModulusOfContinuity ωU ∧
        ∀ u ∈ U, ∀ δ, 0 ≤ δ → Metric.modulusOfContinuity u δ ≤ ωU δ) := by rfl

/-- Under Assumption 2.1, every $u \in \mathcal{U}$ satisfies $\|u\|_\infty \le R$. -/
theorem Assumption21.norm_le {T : ℝ} {U : Set C(Set.Icc (0 : ℝ) T, ℝ)} {R : ℝ} {ωU : ℝ → ℝ}
    (h : Assumption21 U R ωU) {u : C(Set.Icc (0 : ℝ) T, ℝ)} (hu : u ∈ U) : ‖u‖ ≤ R := by
  rw [h.2.2.1]
  exact le_csSup h.2.1 ⟨u, hu, rfl⟩

/-- Assumption 2.2 (`as:outputs`): the output image $\mathcal{Y} = \mathsf{F}(\mathcal{U})$ is
equicontinuous with common modulus of continuity $\omega_{\mathcal{Y}}$. -/
def Assumption22 {T : ℝ}
    (F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ))
    (U : Set C(Set.Icc (0 : ℝ) T, ℝ)) (ωY : ℝ → ℝ) : Prop :=
  IsModulusOfContinuity ωY ∧
    ∀ u ∈ U, ∀ δ, 0 ≤ δ → Metric.modulusOfContinuity (F u) δ ≤ ωY δ

lemma assumption22_def {T : ℝ}
    (F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ))
    (U : Set C(Set.Icc (0 : ℝ) T, ℝ)) (ωY : ℝ → ℝ) :
    Assumption22 F U ωY =
      (IsModulusOfContinuity ωY ∧
        ∀ u ∈ U, ∀ δ, 0 ≤ δ → Metric.modulusOfContinuity (F u) δ ≤ ωY δ) := by rfl

/-- Assumption 2.3 (`as:bibo`): bounded-input bounded-output property with
$\gamma_{\mathsf{F}}(R) = \sup_{\|u\|_\infty \le R} \|\mathsf{F} u\|_\infty < \infty$. -/
def Assumption23 {T : ℝ}
    (F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)) (R γ : ℝ) : Prop :=
  BddAbove ((fun u ↦ ‖F u‖) '' {u : C(Set.Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ R}) ∧
    γ = sSup ((fun u ↦ ‖F u‖) '' {u : C(Set.Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ R})

lemma assumption23_def {T : ℝ}
    (F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)) (R γ : ℝ) :
    Assumption23 F R γ =
      (BddAbove ((fun u ↦ ‖F u‖) '' {u : C(Set.Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ R}) ∧
        γ = sSup ((fun u ↦ ‖F u‖) '' {u : C(Set.Icc (0 : ℝ) T, ℝ) | ‖u‖ ≤ R})) := by rfl

/-- Under Assumption 2.3, every input with $\|u\|_\infty \le R$ satisfies
$\|\mathsf{F} u\|_\infty \le \gamma$. -/
theorem Assumption23.norm_apply_le {T : ℝ}
    {F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)} {R γ : ℝ}
    (h : Assumption23 F R γ) {u : C(Set.Icc (0 : ℝ) T, ℝ)} (hu : ‖u‖ ≤ R) :
    ‖F u‖ ≤ γ := by
  rw [h.2]
  exact le_csSup h.1 ⟨u, hu, rfl⟩

/-- The $\mathcal{L}^\infty$ risk
$\mathcal{L}(\hat{\mathsf{F}}) := \mathbf{E}_\mu[\|\hat{\mathsf{F}} u - \mathsf{F} u\|_\infty]$
(Section 2). -/
noncomputable def supRisk {T : ℝ} [MeasurableSpace C(Set.Icc (0 : ℝ) T, ℝ)]
    (F Fhat : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ))
    (μ : Measure C(Set.Icc (0 : ℝ) T, ℝ)) : ℝ :=
  ∫ u, ‖Fhat u - F u‖ ∂μ

lemma supRisk_def {T : ℝ} [MeasurableSpace C(Set.Icc (0 : ℝ) T, ℝ)]
    (F Fhat : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ))
    (μ : Measure C(Set.Icc (0 : ℝ) T, ℝ)) :
    supRisk F Fhat μ = ∫ u, ‖Fhat u - F u‖ ∂μ := by rfl

/-! ### Lipschitz Norm of Input/Output Maps (Lemma 4.2) -/

/-- The Lipschitz seminorm $\|\mathsf{G}\|_{\mathrm{Lip}} :=
\sup_{u_1 \neq u_2} \|\mathsf{G} u_1 - \mathsf{G} u_2\|_\infty / \|u_1 - u_2\|_\infty$. -/
noncomputable def lipNorm {T : ℝ}
    (G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)) : ℝ :=
  sSup ((fun p : C(Set.Icc (0 : ℝ) T, ℝ) × C(Set.Icc (0 : ℝ) T, ℝ) ↦
    ‖G p.1 - G p.2‖ / ‖p.1 - p.2‖) '' {p | p.1 ≠ p.2})

lemma lipNorm_def {T : ℝ}
    (G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)) :
    lipNorm G = sSup ((fun p : C(Set.Icc (0 : ℝ) T, ℝ) × C(Set.Icc (0 : ℝ) T, ℝ) ↦
      ‖G p.1 - G p.2‖ / ‖p.1 - p.2‖) '' {p | p.1 ≠ p.2}) := by rfl

/-- An i/o map $\mathsf{G}$ is Lipschitz-continuous if its difference quotients are bounded
above. -/
def IsLipschitzIO {T : ℝ}
    (G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)) : Prop :=
  BddAbove ((fun p : C(Set.Icc (0 : ℝ) T, ℝ) × C(Set.Icc (0 : ℝ) T, ℝ) ↦
    ‖G p.1 - G p.2‖ / ‖p.1 - p.2‖) '' {p | p.1 ≠ p.2})

lemma isLipschitzIO_def {T : ℝ}
    (G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)) :
    IsLipschitzIO G = BddAbove ((fun p : C(Set.Icc (0 : ℝ) T, ℝ) × C(Set.Icc (0 : ℝ) T, ℝ) ↦
      ‖G p.1 - G p.2‖ / ‖p.1 - p.2‖) '' {p | p.1 ≠ p.2}) := by rfl

/-- A global Lipschitz bound $L \ge 0$ implies `IsLipschitzIO G` and `lipNorm G ≤ L`. -/
theorem isLipschitzIO_of_bound {T : ℝ}
    {G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hG : ∀ u₁ u₂, ‖G u₁ - G u₂‖ ≤ L * ‖u₁ - u₂‖) :
    IsLipschitzIO G ∧ lipNorm G ≤ L := by
  have hmem : ∀ y ∈ (fun p : C(Set.Icc (0 : ℝ) T, ℝ) × C(Set.Icc (0 : ℝ) T, ℝ) ↦
      ‖G p.1 - G p.2‖ / ‖p.1 - p.2‖) '' {p | p.1 ≠ p.2}, y ≤ L := by
    rintro _ ⟨⟨u₁, u₂⟩, hne, rfl⟩
    have hpos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (div_le_iff₀ hpos).mpr (hG u₁ u₂)
  refine ⟨⟨L, hmem⟩, ?_⟩
  rw [lipNorm_def]
  exact Real.sSup_le hmem hL

/-- For a Lipschitz i/o map, $\|\mathsf{G} u_1 - \mathsf{G} u_2\|_\infty \le
\|\mathsf{G}\|_{\mathrm{Lip}} \|u_1 - u_2\|_\infty$. -/
theorem IsLipschitzIO.norm_sub_le {T : ℝ}
    {G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hG : IsLipschitzIO G) (u₁ u₂ : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖G u₁ - G u₂‖ ≤ lipNorm G * ‖u₁ - u₂‖ := by
  by_cases h : u₁ = u₂
  · subst h; simp
  · have hpos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hle : ‖G u₁ - G u₂‖ / ‖u₁ - u₂‖ ≤ lipNorm G :=
      le_csSup hG ⟨(u₁, u₂), h, rfl⟩
    exact (div_le_iff₀ hpos).mp hle

/-- The Lipschitz seminorm is nonnegative. -/
theorem lipNorm_nonneg {T : ℝ} (G : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)) :
    0 ≤ lipNorm G := by
  rw [lipNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨⟨u₁, u₂⟩, _, rfl⟩; positivity)

/-! ### Continuous-Time RNN Parameters and Model Class (Section 3) -/

/-- Parameters $(\Sigma, \xi) = ((A, b, c), \xi)$ of an $n$-neuron continuous-time RNN. -/
structure RNNParams (n : ℕ) where
  /-- State transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input weight vector $b \in \mathbb{R}^n$. -/
  b : EuclideanSpace ℝ (Fin n)
  /-- Output readout vector $c \in \mathbb{R}^n$. -/
  c : EuclideanSpace ℝ (Fin n)
  /-- Initial state $\xi \in \mathbb{R}^n$. -/
  ξ : EuclideanSpace ℝ (Fin n)

/-- The spectral ($\ell^2$-operator) norm $\|A\|$ of $A \in \mathbb{R}^{n \times n}$. -/
noncomputable def spectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖

lemma spectralNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by rfl

@[simp] theorem spectralNorm_zero (n : ℕ) : spectralNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [spectralNorm_def]

/-- The spectral norm is nonnegative. -/
theorem spectralNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ spectralNorm A :=
  norm_nonneg _

/-- Componentwise hyperbolic tangent activation $\sigma^{(n)} : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def tanhVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.tanh (x i))

@[simp] theorem tanhVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tanhVec x i = Real.tanh (x i) := by rfl

/-- The parameter-bounded RNN model class
$\mathcal{F}(M) = \{(\Sigma, \xi) : \|A\|, |b|, |c|, |\xi| \le M\}$ (Section 3). -/
def rnnModelClass (n : ℕ) (M : ℝ) : Set (RNNParams n) :=
  {p | spectralNorm p.A ≤ M ∧ ‖p.b‖ ≤ M ∧ ‖p.c‖ ≤ M ∧ ‖p.ξ‖ ≤ M}

lemma rnnModelClass_def (n : ℕ) (M : ℝ) :
    rnnModelClass n M = {p | spectralNorm p.A ≤ M ∧ ‖p.b‖ ≤ M ∧ ‖p.c‖ ≤ M ∧ ‖p.ξ‖ ≤ M} := by rfl

@[simp] theorem mem_rnnModelClass_iff {n : ℕ} {M : ℝ} {p : RNNParams n} :
    p ∈ rnnModelClass n M ↔ spectralNorm p.A ≤ M ∧ ‖p.b‖ ≤ M ∧ ‖p.c‖ ≤ M ∧ ‖p.ξ‖ ≤ M := by rfl

/-! ### Bernstein Polynomials, Sample Maps $\mathsf{S}_k, \mathsf{S}^*_k$, and $k$-Jets -/

/-- The $i$-th Bernstein node $i T / m \in [0, T]$ (taking $0$ when $m = 0$). -/
noncomputable def bernsteinNode {T : ℝ} (hT : 0 < T) (m : ℕ) (i : Fin (m + 1)) :
    Set.Icc (0 : ℝ) T :=
  if hm : m = 0 then ⟨0, le_rfl, hT.le⟩
  else ⟨(i : ℝ) * T / (m : ℝ), by positivity, by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [div_le_iff₀ hm']
    have hi : (i : ℝ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
    nlinarith⟩

@[simp] theorem bernsteinNode_val_of_pos {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : m ≠ 0)
    (i : Fin (m + 1)) : (bernsteinNode hT m i : ℝ) = (i : ℝ) * T / (m : ℝ) := by
  simp [bernsteinNode, hm]

/-- The degree-$m$ Bernstein polynomial $B_m(u, t)$ evaluated on all of $\mathbb{R}$. -/
noncomputable def bernsteinPolyFun {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) : ℝ :=
  ∑ i : Fin (m + 1), u (bernsteinNode hT m i) *
    (m.choose (i : ℕ) : ℝ) * (t / T) ^ (i : ℕ) * (1 - t / T) ^ (m - (i : ℕ))

lemma bernsteinPolyFun_def {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : ℝ) :
    bernsteinPolyFun hT m u t =
      ∑ i : Fin (m + 1), u (bernsteinNode hT m i) *
        (m.choose (i : ℕ) : ℝ) * (t / T) ^ (i : ℕ) * (1 - t / T) ^ (m - (i : ℕ)) := by rfl

/-- The degree-$m$ Bernstein polynomial operator $B_m : C([0, T]) \to C([0, T])$. -/
noncomputable def bernsteinOp {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ bernsteinPolyFun hT m u t.1, by
    unfold bernsteinPolyFun
    fun_prop⟩

@[simp] theorem bernsteinOp_apply {T : ℝ} (hT : 0 < T) (m : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    bernsteinOp hT m u t = bernsteinPolyFun hT m u t.1 := by rfl

/-- The linear map $\mathsf{S}_k : C([0, T]) \to \mathbb{R}^k$ sending $u$ to the vector of
derivatives of order $0, \dots, k - 1$ of $B_{k-1}(u, \cdot)$ at $t = 0$ (Section 3). -/
noncomputable def SMap {T : ℝ} (hT : 0 < T) (k : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) : Fin k → ℝ :=
  fun ℓ ↦ iteratedDeriv (ℓ : ℕ) (bernsteinPolyFun hT (k - 1) u) 0

@[simp] theorem SMap_apply {T : ℝ} (hT : 0 < T) (k : ℕ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (ℓ : Fin k) :
    SMap hT k u ℓ = iteratedDeriv (ℓ : ℕ) (bernsteinPolyFun hT (k - 1) u) 0 := by rfl

/-- The polynomial function $\sum_{\ell=0}^{k-1} a_\ell t^\ell / \ell!$ on $\mathbb{R}$. -/
noncomputable def SStarPolyFun (k : ℕ) (a : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ ℓ : Fin k, a ℓ * t ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℝ)

lemma SStarPolyFun_def (k : ℕ) (a : Fin k → ℝ) (t : ℝ) :
    SStarPolyFun k a t = ∑ ℓ : Fin k, a ℓ * t ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℝ) := by rfl

/-- The linear map $\mathsf{S}^*_k : \mathbb{R}^k \to C([0, T])$ sending
$(a_0, \dots, a_{k-1})$ to $t \mapsto \sum_{\ell=0}^{k-1} a_\ell t^\ell / \ell!$ (Section 3). -/
noncomputable def SStarMap (T : ℝ) (k : ℕ) (a : Fin k → ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ SStarPolyFun k a t.1, by
    unfold SStarPolyFun
    fun_prop⟩

@[simp] theorem SStarMap_apply (T : ℝ) (k : ℕ) (a : Fin k → ℝ) (t : Set.Icc (0 : ℝ) T) :
    SStarMap T k a t = SStarPolyFun k a t.1 := by rfl

/-- The degree-$k$ Taylor $k$-jet polynomial
$J^k_0 f(s) := \sum_{\ell=0}^k f^{(\ell)}(0) s^\ell / \ell!$ (Section 3). -/
noncomputable def jetPoly (k : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ ℓ : Fin (k + 1), iteratedDeriv (ℓ : ℕ) f 0 * s ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℝ)

lemma jetPoly_def (k : ℕ) (f : ℝ → ℝ) (s : ℝ) :
    jetPoly k f s =
      ∑ ℓ : Fin (k + 1), iteratedDeriv (ℓ : ℕ) f 0 * s ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℝ) := by
  rfl

/-- The degree-$k$ Taylor $k$-jet $J^k_0 g(s) := \sum_{\ell=0}^k g^{(\ell)}(0^+) s^\ell / \ell!$
of a continuous function $g \in C([0, T])$ (using within-interval derivatives on $[0, T]$ at
$t = 0$). -/
noncomputable def jetPolyIcc {T : ℝ} (_ : 0 < T) (k : ℕ)
    (g : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ ∑ ℓ : Fin (k + 1),
      iteratedDerivWithin (ℓ : ℕ)
        (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) T then g ⟨s, hs⟩ else 0)
        (Set.Icc (0 : ℝ) T) 0 * (t : ℝ) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℝ),
    by fun_prop⟩

@[simp] theorem jetPolyIcc_apply {T : ℝ} (hT : 0 < T) (k : ℕ)
    (g : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    jetPolyIcc hT k g t = ∑ ℓ : Fin (k + 1),
      iteratedDerivWithin (ℓ : ℕ)
        (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) T then g ⟨s, hs⟩ else 0)
        (Set.Icc (0 : ℝ) T) 0 * (t : ℝ) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℝ) := by rfl

end Papers.arxiv_2011_09573

end
