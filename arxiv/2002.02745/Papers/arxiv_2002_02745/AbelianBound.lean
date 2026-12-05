module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Maximal Lie subalgebras
   of locally nilpotent derivations", arXiv:2002.02745v1, https://arxiv.org/abs/2002.02745, DOI:
   https://doi.org/10.1070/SM9360. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2002_02745.KernelTranscendence
public import Papers.arxiv_2002_02745.LocallyNilpotentSet

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Abelian Lie Subalgebras of Locally Nilpotent Derivations

Dimension bounds, finite-dimensionality, set-level local nilpotency, and omitted-hypothesis
counterexamples for commutative Lie subalgebras of locally nilpotent derivations in A. Skutin,
*Maximal Lie subalgebras of locally nilpotent derivations* (`arXiv:2002.02745v1`, Sections 2 and 4).

1. **Finite-dimensionality and transcendence-degree bound under trivial joint kernel**:
   over a characteristic-zero field $K$, if $B$ is an integral domain of finite transcendence
   degree over $K$ and $\mathcal{A} \subseteq \mathrm{LND}(B)$ is a commutative $K$-Lie subalgebra
   with trivial joint kernel $\ker \mathcal{A} = K$, then $\mathcal{A}$ is finite-dimensional over
   $K$ with $\dim_K \mathcal{A} \le \mathrm{tr.deg}_K(B)$.
2. **Unconditional set-level local nilpotency of commutative LND Lie subalgebras**:
   localizing at $(\ker \mathcal{A}) \setminus \{0\}$ over $\mathrm{Frac}(\ker \mathcal{A})$
   reduces arbitrary commutative Lie subalgebras $\mathcal{A} \subseteq \mathrm{LND}(B)$ to the
   trivial-kernel case, showing that $(\mathcal{A} : \mathrm{Set}(\mathrm{Der}_K(B)))$ is a locally
   nilpotent operator set without assuming $\ker \mathcal{A} = K$.
3. **Counterexamples without $\ker \mathcal{A} = K$ on $\mathbb{Q}[x_0, x_1]$**:
   explicit infinite-dimensional ($\mathbb{Q}[x_0]\,\partial_{x_1}$) and three-dimensional
   ($\mathrm{span}_{\mathbb{Q}}\{\partial_{x_1}, x_0\partial_{x_1}, x_0^2\partial_{x_1}\}$)
   commutative Lie subalgebras of $\mathrm{LND}(\mathbb{Q}[x_0, x_1])$ demonstrating that both
   finite-dimensionality and the bound $\dim_K \mathcal{A} \le \mathrm{tr.deg}_K(B)$ require
   $\ker \mathcal{A} = K$.

## Main declarations

- **Set-level local nilpotency and trivial-kernel dimension bound**:
  `LieSubalgebra.isLocallyNilpotentSet_of_isLieAbelian_of_finite`,
  `LieSubalgebra.finite_and_finrank_le_trdeg_of_isLieAbelian`,
  `LieSubalgebra.finite_of_isLieAbelian`,
  `LieSubalgebra.finrank_le_trdeg_of_isLieAbelian`,
  `LieSubalgebra.isLocallyNilpotentSet_of_isLieAbelian`.
- **Sharpness counterexamples on $\mathbb{Q}[x_0, x_1]$**:
  `Derivation.x0PolyPderivX1LieSubalgebra`,
  `Derivation.instIsLieAbelianX0PolyPderivX1LieSubalgebra`,
  `Derivation.isLND_x0PolyPderivX1LieSubalgebra`,
  `Derivation.not_finite_x0PolyPderivX1LieSubalgebra`,
  `Derivation.x0QuadraticPderivX1LieSubalgebra`,
  `Derivation.instIsLieAbelianX0QuadraticPderivX1LieSubalgebra`,
  `Derivation.instFiniteX0QuadraticPderivX1LieSubalgebra`,
  `Derivation.isLND_x0QuadraticPderivX1LieSubalgebra`,
  `Derivation.finrank_x0QuadraticPderivX1LieSubalgebra`,
  `Derivation.trdeg_lt_finrank_x0QuadraticPderivX1LieSubalgebra`,
  `LieSubalgebra.exists_abelian_isLND_not_finite_and_trdeg_lt_aleph0`,
  `LieSubalgebra.exists_abelian_isLND_finite_and_trdeg_lt_finrank`.

## Source correspondence

- `main.tex`, lines 198–206 (commutative Lie subalgebras of
  $\mathrm{LND}(B)$, finite-dimensionality, and dimension bound
  $\dim_{\mathbb{K}} \mathcal{A} \le \mathrm{tr.deg}_{\mathbb{K}}(B)$, invoked at line 274 on
  $\mathcal{A}|_{\ker \mathcal{A}^{(1)}}$ where the joint kernel equals $\mathbb{K}$):
  `LieSubalgebra.finite_and_finrank_le_trdeg_of_isLieAbelian`,
  `LieSubalgebra.finite_of_isLieAbelian`,
  `LieSubalgebra.finrank_le_trdeg_of_isLieAbelian`,
  `LieSubalgebra.isLocallyNilpotentSet_of_isLieAbelian`.

## Formalization Notes

- Statement discrepancy in `main.tex`, lines 198–202: the dimension
  bound for commutative Lie subalgebras $\mathcal{A} \subseteq \mathrm{LND}(B)$ omits the
  trivial-kernel hypothesis $\ker \mathcal{A} = \mathbb{K}$
  (`Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥`). On $B = \mathbb{Q}[x_0, x_1]$
  (`Algebra.trdeg ℚ B = 2`), the commutative LND Lie subalgebra $\mathbb{Q}[x_0]\,\partial_{x_1}$
  (`Derivation.x0PolyPderivX1LieSubalgebra`) is infinite-dimensional
  (`Derivation.not_finite_x0PolyPderivX1LieSubalgebra`,
  `LieSubalgebra.exists_abelian_isLND_not_finite_and_trdeg_lt_aleph0`), and its three-dimensional
  subalgebra $\mathrm{span}_{\mathbb{Q}}\{\partial_{x_1}, x_0\partial_{x_1}, x_0^2\partial_{x_1}\}$
  (`Derivation.x0QuadraticPderivX1LieSubalgebra`) exceeds
  $\mathrm{tr.deg}_{\mathbb{Q}}(\mathbb{Q}[x_0, x_1]) = 2$
  (`Derivation.trdeg_lt_finrank_x0QuadraticPderivX1LieSubalgebra`,
  `LieSubalgebra.exists_abelian_isLND_finite_and_trdeg_lt_finrank`). At its downstream invocation
  (`main.tex`, line 274), the restricted algebra $\mathcal{A}|_{\ker \mathcal{A}^{(1)}}$ has
  trivial joint kernel $\mathbb{K}$ after localizing at $(\ker \mathcal{A}) \setminus \{0\}$, which
  `LieSubalgebra.finite_and_finrank_le_trdeg_of_isLieAbelian` covers directly.
-/

public section

namespace Papers.arxiv_2002_02745

open scoped _root_.Papers.arxiv_2002_02745.Subalgebra _root_.Papers.arxiv_2002_02745.Derivation

universe u v

/-! ### 1. Finite-dimensionality, dimension bound, and local nilpotency of abelian LND sets -/

namespace LieSubalgebra

section FiniteCommRing

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Any finitely generated abelian `R`-Lie subalgebra `𝒜` of locally nilpotent `R`-derivations of
`B` forms a locally nilpotent set of derivations. -/
theorem isLocallyNilpotentSet_of_isLieAbelian_of_finite
    {𝒜 : LieSubalgebra R (Derivation R B B)} [IsLieAbelian 𝒜] [Module.Finite R 𝒜]
    (hLND : IsLND 𝒜) :
    Derivation.IsLocallyNilpotentSet (𝒜 : Set (Derivation R B B)) := by
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := 𝒜)
  let F : Set (Derivation R B B) := Subtype.val '' (G : Set 𝒜)
  have hF_fin : F.Finite := G.finite_toSet.image Subtype.val
  have hF_ln : Derivation.IsLocallyNilpotentSet F := by
    rw [Derivation.isLocallyNilpotentSet_def]
    refine Module.End.isLocallyNilpotentSet_of_finite_commute
      (hF_fin.image Derivation.toLinearMap) ?_ ?_
    · rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      exact (Derivation.isLocallyNilpotent_toLinearMap_iff x.1).mpr
        ((LieSubalgebra.isLND_iff 𝒜).mp hLND x.1 x.2)
    · rintro _ ⟨_, ⟨x₁, _, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, _, rfl⟩, rfl⟩
      have hbr : ⁅x₁.1, x₂.1⁆ = 0 := by
        rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
      have hlin :
          x₁.1.toLinearMap * x₂.1.toLinearMap - x₂.1.toLinearMap * x₁.1.toLinearMap = 0 := by
        rw [← Ring.lie_def, ← Derivation.commutator_coe_linear_map, hbr,
          Derivation.coe_zero_linearMap]
      exact sub_eq_zero.mp hlin
  have hspan : Derivation.IsLocallyNilpotentSet (Submodule.span R F : Set (Derivation R B B)) :=
    Derivation.isLocallyNilpotentSet_span_iff.mpr hF_ln
  refine hspan.mono fun D hD ↦ ?_
  have hx_top : (⟨D, hD⟩ : 𝒜) ∈ (⊤ : Submodule R 𝒜) := Submodule.mem_top
  rw [← hG] at hx_top
  have hmap := Submodule.mem_map_of_mem (f := 𝒜.toSubmodule.subtype) hx_top
  rw [LinearMap.map_span] at hmap
  exact hmap

end FiniteCommRing

section PresliceHelpers

variable {K : Type u} {B : Type v} [CommRing K] [CommRing B] [Algebra K B]

private theorem derivation_apply_natCast (D : Derivation K B B) : ∀ n : ℕ, D (n : B) = 0
  | 0 => by simp
  | n + 1 => by simp [derivation_apply_natCast D n]

private theorem iterate_sub_apply (D : Derivation K B B) :
    ∀ (k : ℕ) (x y : B), (⇑D)^[k] (x - y) = (⇑D)^[k] x - (⇑D)^[k] y
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [Function.iterate_succ_apply', iterate_sub_apply D k x y, map_sub,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem iterate_mul_of_apply_eq_zero (D₀ : Derivation K B B) {x : B} (hx : D₀ x = 0)
    (y : B) : ∀ k : ℕ, (⇑D₀)^[k] (x * y) = x * (⇑D₀)^[k] y
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_mul_of_apply_eq_zero D₀ hx y k,
      D₀.leibniz, hx, smul_zero, add_zero, smul_eq_mul, Function.iterate_succ_apply']

private theorem iterate_succ_mul_preslice (D₀ : Derivation K B B) {s : B} (hc0 : D₀ (D₀ s) = 0)
    (x : B) :
    ∀ k : ℕ, (⇑D₀)^[k + 1] (x * s) =
      (⇑D₀)^[k + 1] x * s + ((k + 1 : ℕ) : B) * (⇑D₀)^[k] x * D₀ s
  | 0 => by
    simp only [Function.iterate_one, Function.iterate_zero, id_eq, Nat.zero_add, Nat.cast_one]
    rw [D₀.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  | k + 1 => by
    rw [Function.iterate_succ_apply' (⇑D₀) (k + 1), iterate_succ_mul_preslice D₀ hc0 x k,
      map_add, D₀.leibniz, smul_eq_mul, smul_eq_mul]
    have hconst : D₀ (((k + 1 : ℕ) : B) * D₀ s) = 0 := by
      rw [D₀.leibniz, derivation_apply_natCast, hc0, smul_zero, smul_zero, add_zero]
    have hterm2 : D₀ (((k + 1 : ℕ) : B) * (⇑D₀)^[k] x * D₀ s) =
        ((k + 1 : ℕ) : B) * (⇑D₀)^[k + 1] x * D₀ s := by
      calc D₀ (((k + 1 : ℕ) : B) * (⇑D₀)^[k] x * D₀ s)
          = D₀ ((((k + 1 : ℕ) : B) * D₀ s) * (⇑D₀)^[k] x) := by ring_nf
        _ = (((k + 1 : ℕ) : B) * D₀ s) * D₀ ((⇑D₀)^[k] x) := by
          rw [D₀.leibniz, hconst, smul_zero, add_zero, smul_eq_mul]
        _ = ((k + 1 : ℕ) : B) * (⇑D₀)^[k + 1] x * D₀ s := by
          rw [Function.iterate_succ_apply']; ring
    rw [hterm2, Function.iterate_succ_apply' (⇑D₀) (k + 1)]
    push_cast
    ring

end PresliceHelpers

section PresliceElimination

variable {K : Type u} {B : Type v} [CommRing K] [CommRing B] [IsDomain B] [CharZero B]
  [Algebra K B]

/-- If `D₀` is locally nilpotent with preslice `s` (`c = D₀ s ≠ 0` and `D₀ c = 0`), then any
derivation `Δ` vanishing on `ker D₀` and at `s` vanishes identically on the domain `B`. -/
private theorem derivation_eq_zero_of_ker_and_preslice {D₀ Δ : Derivation K B B}
    (hD₀ : D₀.IsLocallyNilpotent) {s : B} (hc0 : D₀ (D₀ s) = 0) (hc_ne : D₀ s ≠ 0)
    (hker : ∀ x : B, D₀ x = 0 → Δ x = 0) (hs : Δ s = 0) :
    Δ = 0 := by
  have hiter : ∀ (m : ℕ) (b : B), (⇑D₀)^[m] b = 0 → Δ b = 0 := by
    intro m
    induction m with
    | zero =>
      intro b hb
      rw [Function.iterate_zero_apply] at hb
      rw [hb, map_zero]
    | succ m ih =>
      rcases m with _ | m
      · intro b hb
        rw [Function.iterate_one] at hb
        exact hker b hb
      · intro b hb
        have hDb : (⇑D₀)^[m + 1] (D₀ b) = 0 := by
          rwa [Function.iterate_succ_apply] at hb
        let a : B := ((m + 1 : ℕ) : B) * D₀ s
        have ha_D₀ : D₀ a = 0 := by
          rw [D₀.leibniz, derivation_apply_natCast, hc0, smul_zero, smul_zero, add_zero]
        have hz_iter : (⇑D₀)^[m + 1] (a * b - D₀ b * s) = 0 := by
          rw [iterate_sub_apply, iterate_mul_of_apply_eq_zero D₀ ha_D₀ b (m + 1),
            iterate_succ_mul_preslice D₀ hc0 (D₀ b) m, hDb, zero_mul, zero_add,
            Function.iterate_succ_apply]
          dsimp only [a]
          ring
        have hΔz : Δ (a * b - D₀ b * s) = 0 := ih (a * b - D₀ b * s) hz_iter
        have hΔDb : Δ (D₀ b) = 0 := ih (D₀ b) hDb
        have hΔa : Δ a = 0 := hker a ha_D₀
        have hΔ_exp : Δ (a * b - D₀ b * s) = a * Δ b := by
          rw [map_sub, Δ.leibniz a b, hΔa, smul_zero, add_zero,
            Δ.leibniz (D₀ b) s, hΔDb, hs, smul_zero, smul_zero, add_zero, sub_zero, smul_eq_mul]
        rw [hΔ_exp] at hΔz
        have hm_ne : ((m + 1 : ℕ) : B) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have ha_ne : a ≠ 0 := mul_ne_zero hm_ne hc_ne
        exact (mul_eq_zero.mp hΔz).resolve_left ha_ne
  ext b
  obtain ⟨m, hm⟩ := (Derivation.isLocallyNilpotent_iff D₀).mp hD₀ b
  exact hiter m b hm

end PresliceElimination

section AbelianTrivialKernel

private theorem cross_mul_preserved {K : Type u} {A : Type v} [CommRing K] [CommRing A]
    [IsDomain A] [Algebra K A] {c a : A} (hc : c ≠ 0) {G : Derivation K A A}
    (hcross : G c * a = G a * c) {x y : A} (hxy : x * a = y * c) :
    G x * a = G y * c := by
  have hG : x * G a + a * G x = y * G c + c * G y := by
    have h := congrArg G hxy
    simpa only [G.leibniz, smul_eq_mul] using h
  have hmul : (G x * a - G y * c) * c = 0 := by
    calc (G x * a - G y * c) * c
        = (x * G a + a * G x - (y * G c + c * G y)) * c -
            x * (G a * c - G c * a) - (x * a - y * c) * G c := by ring
      _ = 0 := by
        rw [sub_eq_zero.mpr hG, sub_eq_zero.mpr hcross.symm, sub_eq_zero.mpr hxy]
        ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hc)

private theorem exists_scalar_of_cross_mul {K : Type u} {A : Type v} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] {S : Set (Derivation K A A)}
    (hS : Derivation.IsLocallyNilpotentSet S) (hker : Derivation.setKerSubalgebra S = ⊥)
    {c a : A} (hc : c ≠ 0) (hcross : ∀ G ∈ S, G c * a = G a * c) :
    ∃ r : K, a = r • c := by
  have hex : ∃ p : A × A,
      p.1 ≠ 0 ∧ p.1 * a = p.2 * c ∧ p.1 ∈ Derivation.setKerSubalgebra S := by
    by_contra h_no
    push Not at h_no
    have hex_G : ∀ p : {p : A × A // p.1 ≠ 0 ∧ p.1 * a = p.2 * c},
        ∃ G ∈ S, G p.1.1 ≠ 0 := by
      intro p
      have hnot := h_no p.1 p.2.1 p.2.2
      rw [Derivation.mem_setKerSubalgebra_iff] at hnot
      push Not at hnot
      exact hnot
    let step : {p : A × A // p.1 ≠ 0 ∧ p.1 * a = p.2 * c} →
        {G : Derivation K A A // G ∈ S} × {p : A × A // p.1 ≠ 0 ∧ p.1 * a = p.2 * c} :=
      fun p ↦
        let h := hex_G p
        ⟨⟨h.choose, h.choose_spec.1⟩,
          ⟨(h.choose p.1.1, h.choose p.1.2), h.choose_spec.2,
            cross_mul_preserved hc (hcross h.choose h.choose_spec.1) p.2.2⟩⟩
    let p₀ : {p : A × A // p.1 ≠ 0 ∧ p.1 * a = p.2 * c} := ⟨(c, a), hc, mul_comm c a⟩
    let orbit : ℕ → {p : A × A // p.1 ≠ 0 ∧ p.1 * a = p.2 * c} :=
      fun k ↦ Nat.rec p₀ (fun _ q ↦ (step q).2) k
    let D : ℕ → Derivation K A A := fun i ↦ (step (orbit i)).1.1
    have hD : ∀ i : ℕ, D i ∈ S := fun i ↦ (step (orbit i)).1.2
    have horbit : ∀ k : ℕ,
        (orbit k).1.1 = Module.End.seqProd (fun i ↦ (D i).toLinearMap) k c := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (D k) ih
    obtain ⟨k, _, hk⟩ := (Derivation.isLocallyNilpotentSet_iff_seq S).mp hS D hD c
    rw [← horbit k] at hk
    exact (orbit k).2.1 hk
  obtain ⟨⟨x, y⟩, hx_ne, hxy, hx_ker⟩ := hex
  have hy_ker : y ∈ Derivation.setKerSubalgebra S := by
    rw [Derivation.mem_setKerSubalgebra_iff]
    intro G hG
    have hGy := cross_mul_preserved hc (hcross G hG) hxy
    rw [(Derivation.mem_setKerSubalgebra_iff.mp hx_ker) G hG, zero_mul] at hGy
    exact (mul_eq_zero.mp hGy.symm).resolve_right hc
  obtain ⟨μ, hμ⟩ :=
    (Derivation.setKerSubalgebra_eq_bot_iff S).mp hker x
      (Derivation.mem_setKerSubalgebra_iff.mp hx_ker)
  obtain ⟨ν, hν⟩ :=
    (Derivation.setKerSubalgebra_eq_bot_iff S).mp hker y
      (Derivation.mem_setKerSubalgebra_iff.mp hy_ker)
  have hμ_ne : μ ≠ 0 := by
    intro h0
    apply hx_ne
    rw [← hμ, h0, map_zero]
  refine ⟨μ⁻¹ * ν, ?_⟩
  have hsmul : μ • a = ν • c := by
    rw [Algebra.smul_def, Algebra.smul_def, hμ, hν, hxy]
  calc a = (μ⁻¹ * μ) • a := by rw [inv_mul_cancel₀ hμ_ne, one_smul]
    _ = μ⁻¹ • (μ • a) := mul_smul μ⁻¹ μ a
    _ = μ⁻¹ • (ν • c) := by rw [hsmul]
    _ = (μ⁻¹ * ν) • c := (mul_smul μ⁻¹ ν c).symm

private def restrictToKerLieHom {K : Type u} {B : Type v} [CommRing K] [CommRing B]
    [Algebra K B] (𝒜 : LieSubalgebra K (Derivation K B B)) [IsLieAbelian 𝒜]
    {D₀ : Derivation K B B} (hD₀ : D₀ ∈ 𝒜) :
    𝒜 →ₗ⁅K⁆ Derivation K D₀.kerSubalgebra D₀.kerSubalgebra :=
  have hcomm : ∀ (E : 𝒜) (b : B), D₀ (E.1 b) = E.1 (D₀ b) := fun E b ↦ by
    have hbr : ⁅(⟨D₀, hD₀⟩ : 𝒜).1, E.1⁆ = 0 := by
      rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
    have hb := congrArg (fun T : Derivation K B B ↦ T b) hbr
    exact sub_eq_zero.mp hb
  have hinv : ∀ (E : 𝒜) (a : D₀.kerSubalgebra), E.1 a.1 ∈ D₀.kerSubalgebra := fun E a ↦ by
    rw [Derivation.mem_kerSubalgebra_iff, hcomm E a.1,
      (D₀.mem_kerSubalgebra_iff a.1).mp a.2, map_zero]
  { toFun := fun E ↦
      { toLinearMap :=
          { toFun := fun a ↦ ⟨E.1 a.1, hinv E a⟩
            map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add E.1 a₁.1 a₂.1)
            map_smul' := fun k a ↦ Subtype.ext (E.1.map_smul k a.1) }
        map_one_eq_zero' := Subtype.ext E.1.map_one_eq_zero
        leibniz' := fun a₁ a₂ ↦ Subtype.ext (E.1.leibniz a₁.1 a₂.1) }
    map_add' := fun E₁ E₂ ↦ by ext a; rfl
    map_smul' := fun k E ↦ by ext a; rfl
    map_lie' := fun {E₁ E₂} ↦ by ext a; rfl }

private theorem coe_iterate_restrictToKerLieHom {K : Type u} {B : Type v} [CommRing K]
    [CommRing B] [Algebra K B] (𝒜 : LieSubalgebra K (Derivation K B B)) [IsLieAbelian 𝒜]
    {D₀ : Derivation K B B} (hD₀ : D₀ ∈ 𝒜) (E : 𝒜) (m : ℕ) (a : D₀.kerSubalgebra) :
    ((⇑(restrictToKerLieHom 𝒜 hD₀ E))^[m] a : B) = (⇑E.1)^[m] a.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem abelian_trivKer_aux {K : Type u} [Field K] [CharZero K] :
    ∀ (n : ℕ) {B : Type v} [CommRing B] [IsDomain B] [Algebra K B],
      Algebra.trdeg K B < Cardinal.aleph0 →
      (Algebra.trdeg K B).toNat = n →
      ∀ {𝒜 : LieSubalgebra K (Derivation K B B)} [IsLieAbelian 𝒜],
        IsLND 𝒜 →
        Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥ →
        Module.Finite K 𝒜 ∧ Module.finrank K 𝒜 ≤ n ∧
          Derivation.IsLocallyNilpotentSet (𝒜 : Set (Derivation K B B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B _ _ _ hB hn 𝒜 _ hLND hker
    by_cases hall0 : ∀ D ∈ 𝒜, D = 0
    · have hsub : Subsingleton 𝒜 :=
        ⟨fun x y ↦ Subtype.ext ((hall0 x.1 x.2).trans (hall0 y.1 y.2).symm)⟩
      refine ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le n, ?_⟩
      have h0_ln : Derivation.IsLocallyNilpotentSet ({(0 : Derivation K B B)} : Set _) := by
        rw [Derivation.isLocallyNilpotentSet_singleton_iff,
          ← Derivation.isLocallyNilpotent_toLinearMap_iff, Derivation.coe_zero_linearMap]
        exact Module.End.isLocallyNilpotent_zero
      exact h0_ln.mono fun D hD ↦ Set.mem_singleton_iff.mpr (hall0 D hD)
    · push Not at hall0
      obtain ⟨D₀, hD₀, hD₀_ne⟩ := hall0
      have hcharB : CharZero B :=
        _root_.charZero_of_injective_algebraMap (algebraMap K B).injective
      let A₀ : Subalgebra K B := D₀.kerSubalgebra
      have hD₀_ln : D₀.IsLocallyNilpotent := (LieSubalgebra.isLND_iff 𝒜).mp hLND D₀ hD₀
      have htr_eq : (Algebra.trdeg K A₀).toNat + 1 = n :=
        (Derivation.toNat_trdeg_kerSubalgebra_add_one_eq_of_ne_zero
          hB hD₀_ln hD₀_ne).trans hn
      have hA₀_lt : Algebra.trdeg K A₀ < Cardinal.aleph0 :=
        (_root_.trdeg_le_of_injective A₀.val Subtype.val_injective).trans_lt hB
      let ρ : 𝒜 →ₗ⁅K⁆ Derivation K A₀ A₀ := restrictToKerLieHom 𝒜 hD₀
      have hAb_range : IsLieAbelian ρ.range :=
        Function.Surjective.isLieAbelian (f := ρ.rangeRestrict) ρ.surjective_rangeRestrict ‹_›
      have hLND_range : IsLND ρ.range := by
        refine (LieSubalgebra.isLND_iff ρ.range).mpr ?_
        rintro _ ⟨E, rfl⟩
        rw [Derivation.isLocallyNilpotent_iff]
        intro a
        obtain ⟨m, hm⟩ := (Derivation.isLocallyNilpotent_iff E.1).mp
          ((LieSubalgebra.isLND_iff 𝒜).mp hLND E.1 E.2) a.1
        refine ⟨m, Subtype.ext ?_⟩
        change ((⇑(restrictToKerLieHom 𝒜 hD₀ E))^[m] a : B) = 0
        rw [coe_iterate_restrictToKerLieHom 𝒜 hD₀ E m a, hm]
      have hker_range :
          Derivation.setKerSubalgebra (ρ.range : Set (Derivation K A₀ A₀)) = ⊥ := by
        rw [Derivation.setKerSubalgebra_eq_bot_iff]
        intro a ha
        have haB : ∀ D ∈ (𝒜 : Set (Derivation K B B)), D a.1 = 0 := by
          intro D hD
          have h0 := ha (ρ ⟨D, hD⟩) ⟨⟨D, hD⟩, rfl⟩
          exact congrArg Subtype.val h0
        obtain ⟨k, hk⟩ := (Derivation.setKerSubalgebra_eq_bot_iff _).mp hker a.1 haB
        exact ⟨k, Subtype.ext hk⟩
      obtain ⟨hFin_range, hRk_range, hLN_range⟩ :=
        ih (Algebra.trdeg K A₀).toNat (by omega) hA₀_lt rfl hLND_range hker_range
      let f : 𝒜 →ₗ[K] ρ.range :=
        { toFun := fun E ↦ ⟨ρ E, E, rfl⟩
          map_add' := fun E₁ E₂ ↦ Subtype.ext (map_add ρ E₁ E₂)
          map_smul' := fun k E ↦ Subtype.ext (ρ.map_smul k E) }
      have hf_surj : Function.Surjective f := by
        rintro ⟨_, E, rfl⟩
        exact ⟨E, rfl⟩
      let v₀ : 𝒜 := ⟨D₀, hD₀⟩
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hD₀_ne (congrArg Subtype.val h0)
      have hv₀_ker : v₀ ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        ext a
        exact (D₀.mem_kerSubalgebra_iff a.1).mp a.2
      have hpl_ne : ¬ D₀.plinthIdeal ≤ ⊥ :=
        fun hle ↦ hD₀_ne ((D₀.plinthIdeal_eq_bot_iff hD₀_ln).mp (_root_.eq_bot_iff.mpr hle))
      obtain ⟨c', hc'_mem, hc'_not_bot⟩ := Set.not_subset.mp hpl_ne
      have hc'_ne : c' ≠ 0 := fun h0 ↦ hc'_not_bot (by simp [h0])
      obtain ⟨s, hs⟩ := (D₀.mem_plinthIdeal_iff c').mp hc'_mem
      let c : B := c'.1
      have hc_ne : c ≠ 0 := fun h0 ↦ hc'_ne (Subtype.ext h0)
      have hc_D₀ : D₀ c = 0 := (D₀.mem_kerSubalgebra_iff c).mp c'.2
      have hcomm_𝒜 : ∀ (X Y : 𝒜) (b : B), X.1 (Y.1 b) = Y.1 (X.1 b) := fun X Y b ↦ by
        have hbr : ⁅X.1, Y.1⁆ = 0 := by
          rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
        exact sub_eq_zero.mp (congrArg (fun T : Derivation K B B ↦ T b) hbr)
      have hker_le : LinearMap.ker f ≤ K ∙ v₀ := by
        intro E hE
        rw [LinearMap.mem_ker] at hE
        have hρE : ρ E = 0 := congrArg Subtype.val hE
        have hE_A₀ : ∀ x : B, D₀ x = 0 → E.1 x = 0 := fun x hx ↦ by
          have h0 := congrArg (fun T : Derivation K A₀ A₀ ↦ (T ⟨x,
            (D₀.mem_kerSubalgebra_iff x).mpr hx⟩).1) hρE
          exact h0
        let a : B := E.1 s
        have ha_D₀ : D₀ a = 0 := by
          rw [hcomm_𝒜 v₀ E s, hs, hE_A₀ c hc_D₀]
        let a' : A₀ := ⟨a, (D₀.mem_kerSubalgebra_iff a).mpr ha_D₀⟩
        have hΔ0 : c • E.1 - a • D₀ = 0 := by
          refine derivation_eq_zero_of_ker_and_preslice (s := s) hD₀_ln ?_ ?_ ?_ ?_
          · rw [hs]; exact hc_D₀
          · rw [hs]; exact hc_ne
          · intro x hx
            simp [hE_A₀ x hx, hx]
          · simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, hs]
            change c * a - a * c = 0
            ring
        have hcE : c • E.1 = a • D₀ := sub_eq_zero.mp hΔ0
        have hcross : ∀ G ∈ (ρ.range : Set (Derivation K A₀ A₀)), G c' * a' = G a' * c' := by
          rintro _ ⟨F, rfl⟩
          apply Subtype.ext
          change F.1 c * a = F.1 a * c
          have hFs := congrArg (fun T : Derivation K B B ↦ T (F.1 s)) hcE
          simp only [_root_.smul_apply, smul_eq_mul] at hFs
          rw [← hcomm_𝒜 F E s, ← hcomm_𝒜 F v₀ s] at hFs
          have hv₀s : v₀.1 s = c := hs
          have hEs : E.1 s = a := rfl
          rw [hv₀s, hEs] at hFs
          linear_combination -hFs
        obtain ⟨r, hr⟩ := exists_scalar_of_cross_mul hLN_range hker_range hc'_ne hcross
        have hrB : a = r • c := congrArg Subtype.val hr
        have hE_eq : E = r • v₀ := by
          apply Subtype.ext
          ext b
          have hb := congrArg (fun T : Derivation K B B ↦ T b) hcE
          simp only [_root_.smul_apply, smul_eq_mul] at hb
          rw [hrB, Algebra.smul_def] at hb
          have hmul : c * E.1 b = c * (r • D₀ b) := by
            rw [Algebra.smul_def]
            linear_combination hb
          exact mul_left_cancel₀ hc_ne hmul
        rw [hE_eq]
        exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
      have hker_eq : LinearMap.ker f = K ∙ v₀ :=
        le_antisymm hker_le ((Submodule.span_singleton_le_iff_mem v₀ (LinearMap.ker f)).mpr hv₀_ker)
      have hFin_ker : Module.Finite K (LinearMap.ker f) := by
        rw [hker_eq]
        exact Module.Finite.span_of_finite K (Set.finite_singleton v₀)
      have hFin_quot : Module.Finite K (𝒜 ⧸ LinearMap.ker f) :=
        Module.Finite.equiv (f.quotKerEquivOfSurjective hf_surj).symm
      have hFin_𝒜 : Module.Finite K 𝒜 :=
        Module.Finite.of_submodule_quotient (LinearMap.ker f)
      have hRk_𝒜 : Module.finrank K 𝒜 ≤ n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hker_eq,
          finrank_span_singleton hv₀_ne] at hrn
        omega
      exact ⟨hFin_𝒜, hRk_𝒜, isLocallyNilpotentSet_of_isLieAbelian_of_finite hLND⟩

/-- Over a characteristic-zero field `K`, any abelian `K`-Lie subalgebra `𝒜` of locally nilpotent
derivations on an integral domain `B` of finite transcendence degree over `K` with trivial joint
kernel `setKerSubalgebra (𝒜 : Set _) = ⊥` is finite-dimensional over `K` of dimension at most
`(Algebra.trdeg K B).toNat`. -/
theorem finite_and_finrank_le_trdeg_of_isLieAbelian
    {K : Type u} {B : Type v} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    {𝒜 : LieSubalgebra K (Derivation K B B)} [IsLieAbelian 𝒜]
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    (hLND : IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    Module.Finite K 𝒜 ∧ Module.finrank K 𝒜 ≤ (Algebra.trdeg K B).toNat := by
  obtain ⟨hfin, hrk, -⟩ := abelian_trivKer_aux (Algebra.trdeg K B).toNat hB rfl hLND hker
  exact ⟨hfin, hrk⟩

/-- Over a characteristic-zero field `K`, any abelian `K`-Lie subalgebra `𝒜` of locally nilpotent
derivations on an integral domain `B` of finite transcendence degree over `K` with trivial joint
kernel `setKerSubalgebra (𝒜 : Set _) = ⊥` is finite-dimensional over `K`. -/
theorem finite_of_isLieAbelian
    {K : Type u} {B : Type v} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    {𝒜 : LieSubalgebra K (Derivation K B B)} [IsLieAbelian 𝒜]
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    (hLND : IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    Module.Finite K 𝒜 :=
  (finite_and_finrank_le_trdeg_of_isLieAbelian hB hLND hker).1

/-- Over a characteristic-zero field `K`, any abelian `K`-Lie subalgebra `𝒜` of locally nilpotent
derivations on an integral domain `B` of finite transcendence degree over `K` with trivial joint
kernel `setKerSubalgebra (𝒜 : Set _) = ⊥` has `K`-dimension at most `(Algebra.trdeg K B).toNat`. -/
theorem finrank_le_trdeg_of_isLieAbelian
    {K : Type u} {B : Type v} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    {𝒜 : LieSubalgebra K (Derivation K B B)} [IsLieAbelian 𝒜]
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    (hLND : IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    Module.finrank K 𝒜 ≤ (Algebra.trdeg K B).toNat :=
  (finite_and_finrank_le_trdeg_of_isLieAbelian hB hLND hker).2

end AbelianTrivialKernel

section AbelianSetLocallyNilpotent

private theorem seqProd_localizeSubalgebra_algebraMap {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (A₀ : Subalgebra R B) (D : ℕ → Derivation R B B)
    (hD : ∀ i : ℕ, A₀ ≤ (D i).kerSubalgebra) (k : ℕ) (b : B) :
    Module.End.seqProd (fun i ↦ (Derivation.localizeSubalgebra (D i) A₀ (hD i)).toLinearMap) k
        (algebraMap B (Subalgebra.LocDomain A₀) b) =
      algebraMap B (Subalgebra.LocDomain A₀)
        (Module.End.seqProd (fun i ↦ (D i).toLinearMap) k b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Module.End.seqProd_apply_succ, ih, Derivation.coeFn_coe,
      Derivation.localizeSubalgebra_algebraMap, Module.End.seqProd_apply_succ,
      Derivation.coeFn_coe]

/-- Over a characteristic-zero field `K`, every abelian `K`-Lie subalgebra `𝒜` of locally
nilpotent derivations on an integral domain `B` of finite transcendence degree over `K` is a
locally nilpotent set of derivations, without any restriction on `setKerSubalgebra (𝒜 : Set _)`. -/
theorem isLocallyNilpotentSet_of_isLieAbelian
    {K : Type u} {B : Type v} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    {𝒜 : LieSubalgebra K (Derivation K B B)} [IsLieAbelian 𝒜]
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    (hLND : IsLND 𝒜) :
    Derivation.IsLocallyNilpotentSet (𝒜 : Set (Derivation K B B)) := by
  classical
  let A₀ : Subalgebra K B := Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B))
  have hA₀ : ∀ D ∈ (𝒜 : Set (Derivation K B B)), A₀ ≤ D.kerSubalgebra :=
    fun _ hD ↦ Derivation.setKerSubalgebra_le_kerSubalgebra hD
  let S' : Set (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)) :=
    {Derivation.localizeSubalgebra D A₀ (hA₀ D hD) | (D : Derivation K B B) (hD : D ∈ (𝒜 : Set _))}
  have hS'_comm : ∀ E₁ ∈ S', ∀ E₂ ∈ S', ⁅E₁, E₂⁆ = 0 := by
    rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩
    have hbr : ⁅D₁, D₂⁆ = 0 := by
      change ⁅(⟨D₁, hD₁⟩ : 𝒜).1, (⟨D₂, hD₂⟩ : 𝒜).1⁆ = 0
      rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
    have h0 : A₀ ≤ (0 : Derivation K B B).kerSubalgebra := by simp
    have h12 : A₀ ≤ ⁅D₁, D₂⁆.kerSubalgebra := by rw [hbr]; exact h0
    rw [← Derivation.localizeSubalgebra_lie A₀ (hA₀ D₁ hD₁) (hA₀ D₂ hD₂) h12]
    have heq : Derivation.localizeSubalgebra ⁅D₁, D₂⁆ A₀ h12 =
        Derivation.localizeSubalgebra (0 : Derivation K B B) A₀ h0 := by
      rw [Derivation.localizeSubalgebra_eq_iff]
      exact hbr
    rw [heq, Derivation.localizeSubalgebra_zero]
  let 𝒜' : LieSubalgebra (FractionRing A₀)
      (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)) :=
    LieSubalgebra.lieSpan (FractionRing A₀) _ S'
  have hAb' : IsLieAbelian 𝒜' := LieSubalgebra.isLieAbelian_lieSpan_iff.mpr hS'_comm
  have h𝒜'_sub_span :
      (𝒜' : Set (Derivation (FractionRing A₀)
          (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))) ⊆
        (Submodule.span (FractionRing A₀) S' : Set _) := by
    intro E hE
    induction hE using LieSubalgebra.lieSpan_induction with
    | mem w hw => exact Submodule.subset_span hw
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul t u _ hu => exact Submodule.smul_mem _ t hu
    | lie u v hu_mem hv_mem _ _ =>
      have hbr : ⁅u, v⁆ = 0 := by
        change ⁅(⟨u, hu_mem⟩ : 𝒜').1, (⟨v, hv_mem⟩ : 𝒜').1⁆ = 0
        rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
      rw [hbr]
      exact Submodule.zero_mem _
  have hS'_ln : ∀ E ∈ S', E.IsLocallyNilpotent := by
    rintro _ ⟨D, hD, rfl⟩
    exact (Derivation.isLocallyNilpotent_localizeSubalgebra_iff D A₀ (hA₀ D hD)).mpr
      ((LieSubalgebra.isLND_iff 𝒜).mp hLND D hD)
  have hLND' : IsLND 𝒜' := by
    refine (LieSubalgebra.isLND_iff 𝒜').mpr fun E hE ↦ ?_
    obtain ⟨G, hGS', hEG⟩ := Submodule.mem_span_finite_of_mem_span (h𝒜'_sub_span hE)
    let Gset : Set (Derivation (FractionRing A₀)
        (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)) :=
      (G : Set (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)))
    have hG_ln : Derivation.IsLocallyNilpotentSet Gset := by
      rw [Derivation.isLocallyNilpotentSet_def]
      refine Module.End.isLocallyNilpotentSet_of_finite_commute
        (G.finite_toSet.image Derivation.toLinearMap) ?_ ?_
      · rintro _ ⟨T, hTG, rfl⟩
        exact (Derivation.isLocallyNilpotent_toLinearMap_iff T).mpr (hS'_ln T (hGS' hTG))
      · rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
        have hlin : T₁.toLinearMap * T₂.toLinearMap - T₂.toLinearMap * T₁.toLinearMap = 0 := by
          rw [← Ring.lie_def, ← Derivation.commutator_coe_linear_map,
            hS'_comm T₁ (hGS' hT₁) T₂ (hGS' hT₂), Derivation.coe_zero_linearMap]
        exact sub_eq_zero.mp hlin
    have hspanG : Derivation.IsLocallyNilpotentSet
        (Submodule.span (FractionRing A₀) Gset :
          Set (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))) :=
      Derivation.isLocallyNilpotentSet_span_iff.mpr hG_ln
    exact hspanG.isLocallyNilpotent hEG
  have hker' :
      Derivation.setKerSubalgebra
        (𝒜' : Set (Derivation (FractionRing A₀)
          (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))) = ⊥ := by
    rw [_root_.eq_bot_iff]
    calc Derivation.setKerSubalgebra
          (𝒜' : Set (Derivation (FractionRing A₀)
            (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)))
        ≤ Derivation.setKerSubalgebra S' :=
          Derivation.setKerSubalgebra_antitone LieSubalgebra.subset_lieSpan
      _ = ⊥ :=
          Derivation.setKerSubalgebra_localizeSubalgebra_eq_bot
            (𝒜 : Set (Derivation K B B)) A₀ rfl hA₀
  have htr_lt : Algebra.trdeg (FractionRing A₀) (Subalgebra.LocDomain A₀) < Cardinal.aleph0 :=
    Subalgebra.trdeg_locDomain_lt_aleph0 A₀ hB
  obtain ⟨-, -, hLN_𝒜'⟩ :=
    abelian_trivKer_aux (Algebra.trdeg (FractionRing A₀) (Subalgebra.LocDomain A₀)).toNat
      htr_lt rfl hLND' hker'
  have hLN_S' : Derivation.IsLocallyNilpotentSet S' :=
    hLN_𝒜'.mono LieSubalgebra.subset_lieSpan
  rw [Derivation.isLocallyNilpotentSet_iff_seq]
  intro D hD b
  let D' : ℕ → Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀) :=
    fun i ↦ Derivation.localizeSubalgebra (D i) A₀ (hA₀ (D i) (hD i))
  have hD' : ∀ i : ℕ, D' i ∈ S' := fun i ↦ ⟨D i, hD i, rfl⟩
  obtain ⟨k, hk, hk0⟩ :=
    (Derivation.isLocallyNilpotentSet_iff_seq S').mp hLN_S' D' hD'
      (algebraMap B (Subalgebra.LocDomain A₀) b)
  rw [seqProd_localizeSubalgebra_algebraMap] at hk0
  exact ⟨k, hk, Subalgebra.locDomain_algebraMap_injective A₀ (hk0.trans (map_zero _).symm)⟩

end AbelianSetLocallyNilpotent

end LieSubalgebra

/-! ### 2. Sharpness counterexamples on `ℚ[x₀, x₁]` without trivial joint kernel -/

namespace Derivation

open _root_.Derivation

section Counterexamples

private theorem pderiv_one_eq_zero_of_mem_adjoin_x0
    {f : MvPolynomial (Fin 2) ℚ}
    (hf : f ∈ Algebra.adjoin ℚ ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))) :
    MvPolynomial.pderiv (1 : Fin 2) f = 0 := by
  have hle :
      Algebra.adjoin ℚ ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) ≤
        (MvPolynomial.pderiv (1 : Fin 2) :
          Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)).kerSubalgebra := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_kerSubalgebra_iff]
    simp [MvPolynomial.pderiv_X]
  exact ((MvPolynomial.pderiv (1 : Fin 2) :
    Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)).mem_kerSubalgebra_iff f).mp
    (hle hf)

private theorem lie_smul_pderiv_one_eq_zero
    {f g : MvPolynomial (Fin 2) ℚ}
    (hf : f ∈ Algebra.adjoin ℚ ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)))
    (hg : g ∈ Algebra.adjoin ℚ ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))) :
    ⁅(f • MvPolynomial.pderiv (1 : Fin 2) :
        Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)),
      (g • MvPolynomial.pderiv (1 : Fin 2) :
        Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))⁆ = 0 := by
  let d₁ : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.pderiv (1 : Fin 2)
  have hf0 : d₁ f = 0 := pderiv_one_eq_zero_of_mem_adjoin_x0 hf
  have hg0 : d₁ g = 0 := pderiv_one_eq_zero_of_mem_adjoin_x0 hg
  apply Derivation.ext
  intro p
  change f * d₁ (g * d₁ p) - g * d₁ (f * d₁ p) = 0
  rw [d₁.leibniz, d₁.leibniz, hf0, hg0]
  simp only [smul_eq_mul]
  ring

/-- The infinite-dimensional abelian `ℚ`-Lie subalgebra $\mathbb{Q}[x_0]\,\partial_{x_1}$ of
locally nilpotent derivations on $\mathbb{Q}[x_0, x_1]$. -/
noncomputable def x0PolyPderivX1LieSubalgebra :
    LieSubalgebra ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) where
  carrier :=
    {D | ∃ f ∈ Algebra.adjoin ℚ ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)),
      D = f • MvPolynomial.pderiv (1 : Fin 2)}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, Subalgebra.add_mem _ hf hg, (add_smul f g _).symm⟩
  zero_mem' := ⟨0, Subalgebra.zero_mem _, (zero_smul _ _).symm⟩
  smul_mem' := by
    rintro q _ ⟨f, hf, rfl⟩
    refine ⟨q • f, Subalgebra.smul_mem _ hf q, ?_⟩
    ext p
    simp [Algebra.smul_def, mul_assoc]
  lie_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨0, Subalgebra.zero_mem _, ?_⟩
    rw [lie_smul_pderiv_one_eq_zero hf hg, zero_smul]

theorem x0PolyPderivX1LieSubalgebra_def :
    (x0PolyPderivX1LieSubalgebra :
        Set (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) =
      {D | ∃ f ∈ Algebra.adjoin ℚ ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)),
        D = f • MvPolynomial.pderiv (1 : Fin 2)} := by
  rfl

@[simp, grind =]
theorem mem_x0PolyPderivX1LieSubalgebra_iff
    {D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)} :
    D ∈ x0PolyPderivX1LieSubalgebra ↔
      ∃ f ∈ Algebra.adjoin ℚ ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)),
        D = f • MvPolynomial.pderiv (1 : Fin 2) := by
  rfl

/-- `Derivation.x0PolyPderivX1LieSubalgebra` is an abelian Lie algebra. -/
instance instIsLieAbelianX0PolyPderivX1LieSubalgebra :
    IsLieAbelian x0PolyPderivX1LieSubalgebra :=
  ⟨fun ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩ ↦ Subtype.ext (lie_smul_pderiv_one_eq_zero hf hg)⟩

/-- Every derivation in `Derivation.x0PolyPderivX1LieSubalgebra` is locally nilpotent. -/
theorem isLND_x0PolyPderivX1LieSubalgebra : LieSubalgebra.IsLND x0PolyPderivX1LieSubalgebra := by
  refine (LieSubalgebra.isLND_iff x0PolyPderivX1LieSubalgebra).mpr ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]
  intro i
  refine ⟨2, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [MvPolynomial.pderiv_X]
  · rw [Fin.eq_zero j]
    change (f • MvPolynomial.pderiv (1 : Fin 2) :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
      (f * MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2))) = 0
    have h1 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℚ) = 1 := by
      simp [MvPolynomial.pderiv_X]
    rw [h1, mul_one]
    change f * MvPolynomial.pderiv (1 : Fin 2) f = 0
    rw [pderiv_one_eq_zero_of_mem_adjoin_x0 hf, mul_zero]

private theorem linearIndependent_x0_pow_pderiv_one :
    LinearIndependent ℚ
      (fun m : ℕ ↦
        (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m) •
          MvPolynomial.pderiv (1 : Fin 2) :
          Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) := by
  rw [linearIndependent_iff']
  intro s c hsum n hn
  let ev : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun D ↦ MvPolynomial.lcoeff ℚ (Finsupp.single (0 : Fin 2) n)
        (D (MvPolynomial.X (1 : Fin 2)))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have heval := congrArg ev hsum
  rw [map_sum, map_zero] at heval
  have h1 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℚ) = 1 := by
    simp [MvPolynomial.pderiv_X]
  have hterm : ∀ m : ℕ,
      ev (c m • (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m) •
        MvPolynomial.pderiv (1 : Fin 2))) = if m = n then c m else 0 := by
    intro m
    rw [ev.map_smul, smul_eq_mul]
    change c m * MvPolynomial.lcoeff ℚ (Finsupp.single (0 : Fin 2) n)
      (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m) *
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2))) =
      if m = n then c m else 0
    rw [h1, mul_one, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X_pow]
    have hiff : Finsupp.single (0 : Fin 2) m = Finsupp.single (0 : Fin 2) n ↔ m = n := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d (0 : Fin 2)) h
      simpa using h0
    rw [if_congr hiff rfl rfl, mul_ite, mul_one, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq' s n, ite_eq_left hn] at heval
  exact heval

/-- `Derivation.x0PolyPderivX1LieSubalgebra` is infinite-dimensional over `ℚ`. -/
theorem not_finite_x0PolyPderivX1LieSubalgebra :
    ¬ Module.Finite ℚ x0PolyPderivX1LieSubalgebra := by
  intro hfin
  let e : ℕ → x0PolyPderivX1LieSubalgebra := fun m ↦
    ⟨((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m) •
        MvPolynomial.pderiv (1 : Fin 2),
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ m,
      Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) m, rfl⟩
  have hli : LinearIndependent ℚ e :=
    LinearIndependent.of_comp x0PolyPderivX1LieSubalgebra.toSubmodule.subtype
      linearIndependent_x0_pow_pderiv_one
  have hlt : Cardinal.mk ℕ < Cardinal.aleph0 := hli.lt_aleph0_of_finite
  rw [Cardinal.mk_nat] at hlt
  exact lt_irrefl _ hlt

/-- The three-dimensional abelian `ℚ`-Lie subalgebra
$\mathrm{span}_{\mathbb{Q}}\{\partial_{x_1}, x_0\partial_{x_1}, x_0^2\partial_{x_1}\}$ of
locally nilpotent derivations on $\mathbb{Q}[x_0, x_1]$. -/
noncomputable def x0QuadraticPderivX1LieSubalgebra :
    LieSubalgebra ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) :=
  let S : Submodule ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) :=
    Submodule.span ℚ
      (Set.range fun i : Fin 3 ↦
        (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1) •
          MvPolynomial.pderiv (1 : Fin 2) :
          Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)))
  have hle : S ≤ x0PolyPderivX1LieSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1,
      Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) i.1, rfl⟩
  { S with
    lie_mem' := fun {D₁ D₂} h₁ h₂ ↦ by
      have hbr : ⁅D₁, D₂⁆ = 0 := by
        change ⁅(⟨D₁, hle h₁⟩ : x0PolyPderivX1LieSubalgebra).1,
          (⟨D₂, hle h₂⟩ : x0PolyPderivX1LieSubalgebra).1⁆ = 0
        rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
      rw [hbr]
      exact S.zero_mem }

theorem x0QuadraticPderivX1LieSubalgebra_def :
    (x0QuadraticPderivX1LieSubalgebra :
        Set (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) =
      (Submodule.span ℚ
        (Set.range fun i : Fin 3 ↦
          (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1) •
            MvPolynomial.pderiv (1 : Fin 2) :
            Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) : Set _) := by
  rfl

@[simp, grind =]
theorem mem_x0QuadraticPderivX1LieSubalgebra_iff
    {D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)} :
    D ∈ x0QuadraticPderivX1LieSubalgebra ↔
      D ∈ Submodule.span ℚ
        (Set.range fun i : Fin 3 ↦
          (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1) •
            MvPolynomial.pderiv (1 : Fin 2) :
            Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) := by
  rfl

private theorem x0QuadraticPderivX1LieSubalgebra_le :
    x0QuadraticPderivX1LieSubalgebra ≤ x0PolyPderivX1LieSubalgebra := by
  intro D hD
  rw [mem_x0QuadraticPderivX1LieSubalgebra_iff] at hD
  have hle :
      Submodule.span ℚ
        (Set.range fun i : Fin 3 ↦
          (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1) •
            MvPolynomial.pderiv (1 : Fin 2) :
            Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) ≤
        x0PolyPderivX1LieSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1,
      Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) i.1, rfl⟩
  exact hle hD

/-- `Derivation.x0QuadraticPderivX1LieSubalgebra` is an abelian Lie algebra. -/
instance instIsLieAbelianX0QuadraticPderivX1LieSubalgebra :
    IsLieAbelian x0QuadraticPderivX1LieSubalgebra :=
  ⟨fun x y ↦ Subtype.ext <| by
    change ⁅(⟨x.1, x0QuadraticPderivX1LieSubalgebra_le x.2⟩ : x0PolyPderivX1LieSubalgebra).1,
      (⟨y.1, x0QuadraticPderivX1LieSubalgebra_le y.2⟩ : x0PolyPderivX1LieSubalgebra).1⁆ = 0
    rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]⟩

/-- `Derivation.x0QuadraticPderivX1LieSubalgebra` is finite-dimensional over `ℚ`. -/
instance instFiniteX0QuadraticPderivX1LieSubalgebra :
    Module.Finite ℚ x0QuadraticPderivX1LieSubalgebra := by
  change Module.Finite ℚ x0QuadraticPderivX1LieSubalgebra.toSubmodule
  change Module.Finite ℚ
    (Submodule.span ℚ
      (Set.range fun i : Fin 3 ↦
        (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1) •
          MvPolynomial.pderiv (1 : Fin 2) :
          Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))))
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)

/-- Every derivation in `Derivation.x0QuadraticPderivX1LieSubalgebra` is locally nilpotent. -/
theorem isLND_x0QuadraticPderivX1LieSubalgebra :
    LieSubalgebra.IsLND x0QuadraticPderivX1LieSubalgebra :=
  isLND_x0PolyPderivX1LieSubalgebra.mono x0QuadraticPderivX1LieSubalgebra_le

/-- `Derivation.x0QuadraticPderivX1LieSubalgebra` has `ℚ`-dimension `3`. -/
theorem finrank_x0QuadraticPderivX1LieSubalgebra :
    Module.finrank ℚ x0QuadraticPderivX1LieSubalgebra = 3 := by
  have hli : LinearIndependent ℚ
      (fun i : Fin 3 ↦
        (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1) •
          MvPolynomial.pderiv (1 : Fin 2) :
          Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))) :=
    linearIndependent_x0_pow_pderiv_one.comp Fin.val Fin.val_injective
  change Module.finrank ℚ
    (Submodule.span ℚ
      (Set.range fun i : Fin 3 ↦
        (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ i.1) •
          MvPolynomial.pderiv (1 : Fin 2) :
          Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)))) = 3
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private theorem trdeg_mvPolynomial_fin_two_rat :
    Algebra.trdeg ℚ (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [← (IsTranscendenceBasis.mvPolynomial (Fin 2) ℚ).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  rfl

/-- The `ℚ`-dimension `3` of `Derivation.x0QuadraticPderivX1LieSubalgebra` strictly exceeds the
transcendence degree `2` of `ℚ[x₀, x₁]` over `ℚ`. -/
theorem trdeg_lt_finrank_x0QuadraticPderivX1LieSubalgebra :
    (Algebra.trdeg ℚ (MvPolynomial (Fin 2) ℚ)).toNat <
      Module.finrank ℚ x0QuadraticPderivX1LieSubalgebra := by
  rw [trdeg_mvPolynomial_fin_two_rat, finrank_x0QuadraticPderivX1LieSubalgebra]
  norm_num

end Counterexamples

end Derivation

namespace LieSubalgebra

/-- Without the trivial-kernel hypothesis `setKerSubalgebra (𝒜 : Set _) = ⊥`, there exists an
abelian `ℚ`-Lie subalgebra `𝒜` of locally nilpotent derivations on `ℚ[x₀, x₁]`
(`Algebra.trdeg ℚ (ℚ[x₀, x₁]) < ℵ₀`) that is not finite-dimensional over `ℚ`. -/
theorem exists_abelian_isLND_not_finite_and_trdeg_lt_aleph0 :
    ∃ (𝒜 : LieSubalgebra ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))),
      Algebra.trdeg ℚ (MvPolynomial (Fin 2) ℚ) < Cardinal.aleph0 ∧
      IsLieAbelian 𝒜 ∧
      IsLND 𝒜 ∧
      ¬ Module.Finite ℚ 𝒜 := by
  refine ⟨Derivation.x0PolyPderivX1LieSubalgebra, ?_, inferInstance,
    Derivation.isLND_x0PolyPderivX1LieSubalgebra,
    Derivation.not_finite_x0PolyPderivX1LieSubalgebra⟩
  rw [Derivation.trdeg_mvPolynomial_fin_two_rat]
  exact Cardinal.natCast_lt_aleph0

/-- Without the trivial-kernel hypothesis `setKerSubalgebra (𝒜 : Set _) = ⊥`, there exists a
finite-dimensional abelian `ℚ`-Lie subalgebra `𝒜` of locally nilpotent derivations on `ℚ[x₀, x₁]`
whose `ℚ`-dimension strictly exceeds `(Algebra.trdeg ℚ (ℚ[x₀, x₁])).toNat`. -/
theorem exists_abelian_isLND_finite_and_trdeg_lt_finrank :
    ∃ (𝒜 : LieSubalgebra ℚ (Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))),
      Algebra.trdeg ℚ (MvPolynomial (Fin 2) ℚ) < Cardinal.aleph0 ∧
      IsLieAbelian 𝒜 ∧
      IsLND 𝒜 ∧
      Module.Finite ℚ 𝒜 ∧
      (Algebra.trdeg ℚ (MvPolynomial (Fin 2) ℚ)).toNat < Module.finrank ℚ 𝒜 := by
  refine ⟨Derivation.x0QuadraticPderivX1LieSubalgebra, ?_, inferInstance,
    Derivation.isLND_x0QuadraticPderivX1LieSubalgebra, inferInstance,
    Derivation.trdeg_lt_finrank_x0QuadraticPderivX1LieSubalgebra⟩
  rw [Derivation.trdeg_mvPolynomial_fin_two_rat]
  exact Cardinal.natCast_lt_aleph0

end LieSubalgebra

end Papers.arxiv_2002_02745
