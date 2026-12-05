module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Crass, "Solving the octic by
   iteration in six dimensions", arXiv:2003.01528v1, https://arxiv.org/abs/2003.01528v1.
   Original paper copyright (c) 2020 Scott Crass, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_01528.ParametrizedActions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Parametrized $\mathcal{S}_8$-Invariants on $\mathbf{CP}^6_w$

Formalizes Section 4.5 (`solve.tex:277-391`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard
Lean axioms.

## Main declarations

- `phi2K`, `phi3K`, `tK`, `g4K`, `phi4K`, `g5K`, `phi5K`: the $K$-parametrized invariants
  $\Phi_{2_K}, \Phi_{3_K}, t_K, G_{4_K}, \Phi_{4_K}, G_{5_K}, \Phi_{5_K}$ in coordinates
  $w = \tau_v^{-1} u$, together with $\mathcal{S}_8$-invariance in $v$ and scaling properties.
- `invariantG4_tauMap`, `phiInv_four_tauMap`, `invariantG5_tauMap`, `phiInv_five_tauMap`:
  transformation identities under $u = \tau_v w$:
  $G_4(\tau_v w) = \Phi_2(v)^{18} G_{4_K}(w)$, $\Phi_4(\tau_v w) = \Phi_2(v)^{18} \Phi_{4_K}(w)$,
  $G_5(\tau_v w) = \Phi_2(v)^{21} \Phi_3(v) G_{5_K}(w)$, and
  $\Phi_5(\tau_v w) = \Phi_2(v)^{21} \Phi_3(v) \Phi_{5_K}(w)$.

## Source correspondence

- `solve.tex:273-391`: `phi2K`–`phiInv_five_tauMap`.
-/

namespace Papers.arxiv_2003_01528

open Matrix
open scoped Matrix

public section

noncomputable section

/-- The $K$-parametrized degree-$2$ invariant $\Phi_{2_K}(w) = \Phi_2(\tau_v w) / \Phi_2(v)^9$
(Equation (4.5), `solve.tex:293-296`). -/
def phi2K (v w : Fin 7 → ℂ) : ℂ :=
  phiInv 2 (tauMap v w) / phiInv 2 v ^ 9

@[simp]
theorem phi2K_apply (v w : Fin 7 → ℂ) :
    phi2K v w = phiInv 2 (tauMap v w) / phiInv 2 v ^ 9 := by
  simp [phi2K]

theorem phi2K_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    phi2K ((permMatrixU σ).mulVec v) w = phi2K v w := by
  simp only [phi2K_apply, tauMap_permMatrixU, phiInv_permMatrixU]

theorem phi2K_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    phi2K (c • v) w = phi2K v w := by
  simp only [phi2K_apply, tauMap_smul_left, phiInv_smul]
  have hc18 : c ^ 18 ≠ 0 := pow_ne_zero 18 hc
  calc (c ^ 9) ^ 2 * phiInv 2 (tauMap v w) / (c ^ 2 * phiInv 2 v) ^ 9
      = (c ^ 18 * phiInv 2 (tauMap v w)) / (c ^ 18 * phiInv 2 v ^ 9) := by ring
    _ = phiInv 2 (tauMap v w) / phiInv 2 v ^ 9 := mul_div_mul_left _ _ hc18

theorem phi2K_smul_right (v : Fin 7 → ℂ) (a : ℂ) (w : Fin 7 → ℂ) :
    phi2K v (a • w) = a ^ 2 * phi2K v w := by
  simp only [phi2K_apply, tauMap_smul_right, phiInv_smul]; ring

/-- The $K$-parametrized degree-$3$ invariant
$\Phi_{3_K}(w) = \Phi_3(\tau_v w) / (\Phi_2(v)^{12} \Phi_3(v))$
(Equation (4.6), `solve.tex:298-300`). -/
def phi3K (v w : Fin 7 → ℂ) : ℂ :=
  phiInv 3 (tauMap v w) / (phiInv 2 v ^ 12 * phiInv 3 v)

@[simp]
theorem phi3K_apply (v w : Fin 7 → ℂ) :
    phi3K v w = phiInv 3 (tauMap v w) / (phiInv 2 v ^ 12 * phiInv 3 v) := by
  simp [phi3K]

theorem phi3K_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    phi3K ((permMatrixU σ).mulVec v) w = phi3K v w := by
  simp only [phi3K_apply, tauMap_permMatrixU, phiInv_permMatrixU]

theorem phi3K_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    phi3K (c • v) w = phi3K v w := by
  simp only [phi3K_apply, tauMap_smul_left, phiInv_smul]
  have hc27 : c ^ 27 ≠ 0 := pow_ne_zero 27 hc
  calc (c ^ 9) ^ 3 * phiInv 3 (tauMap v w) /
        ((c ^ 2 * phiInv 2 v) ^ 12 * (c ^ 3 * phiInv 3 v))
      = (c ^ 27 * phiInv 3 (tauMap v w)) / (c ^ 27 * (phiInv 2 v ^ 12 * phiInv 3 v)) := by ring
    _ = phiInv 3 (tauMap v w) / (phiInv 2 v ^ 12 * phiInv 3 v) := mul_div_mul_left _ _ hc27

theorem phi3K_smul_right (v : Fin 7 → ℂ) (a : ℂ) (w : Fin 7 → ℂ) :
    phi3K v (a • w) = a ^ 3 * phi3K v w := by
  simp only [phi3K_apply, tauMap_smul_right, phiInv_smul]; ring

/-- The degree-$0$ $\mathcal{S}_8$-invariant rational function
$t_K = (\det \tau_v)^2 / \Phi_2(v)^{63}$ (`solve.tex:273`). -/
def tK (v : Fin 7 → ℂ) : ℂ :=
  (tauMatrix v).det ^ 2 / phiInv 2 v ^ 63

@[simp]
theorem tK_apply (v : Fin 7 → ℂ) : tK v = (tauMatrix v).det ^ 2 / phiInv 2 v ^ 63 := by
  simp [tK]

theorem tK_ne_zero {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (htau : (tauMatrix v).det ≠ 0) :
    tK v ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 htau) (pow_ne_zero 63 h2)

theorem tK_permMatrixU (σ : Equiv.Perm (Fin 8)) (v : Fin 7 → ℂ) :
    tK ((permMatrixU σ).mulVec v) = tK v := by
  simp only [tK_apply, det_tauMatrix_permMatrixU, phiInv_permMatrixU]
  have hsign : ((Equiv.Perm.sign σ : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Units.val_eq_one.mpr (Int.units_sq (Equiv.Perm.sign σ))
  calc ((Equiv.Perm.sign σ : ℂ) * (tauMatrix v).det) ^ 2 / phiInv 2 v ^ 63
      = ((Equiv.Perm.sign σ : ℂ)) ^ 2 * (tauMatrix v).det ^ 2 / phiInv 2 v ^ 63 := by ring
    _ = (tauMatrix v).det ^ 2 / phiInv 2 v ^ 63 := by rw [hsign, one_mul]

theorem tK_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 7 → ℂ) :
    tK (c • v) = tK v := by
  simp only [tK_apply, det_tauMatrix_smul, phiInv_smul]
  have hc126 : c ^ 126 ≠ 0 := pow_ne_zero 126 hc
  calc (c ^ 63 * (tauMatrix v).det) ^ 2 / (c ^ 2 * phiInv 2 v) ^ 63
      = (c ^ 126 * (tauMatrix v).det ^ 2) / (c ^ 126 * phiInv 2 v ^ 63) := by ring
    _ = (tauMatrix v).det ^ 2 / phiInv 2 v ^ 63 := mul_div_mul_left _ _ hc126

/-- The $K$-parametrized bordered Hessian invariant
$G_{4_K}(w) = (K_1 / t_K) \det BH_w(\Phi_{2_K}, \Phi_{3_K}, \Phi_{3_K})(w)$
(`solve.tex:382-384`). -/
def g4K (v w : Fin 7 → ℂ) : ℂ :=
  (paramK1 v / tK v) * (borderedHessian (phi2K v) (phi3K v) (phi3K v) w).det

@[simp]
theorem g4K_apply (v w : Fin 7 → ℂ) :
    g4K v w = (paramK1 v / tK v) * (borderedHessian (phi2K v) (phi3K v) (phi3K v) w).det := by
  simp [g4K]

theorem g4K_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    g4K ((permMatrixU σ).mulVec v) w = g4K v w := by
  have hk1 : paramK1 ((permMatrixU σ).mulVec v) = paramK1 v := by
    simp only [paramK1_apply, phiInv_permMatrixU]
  have hp2 : phi2K ((permMatrixU σ).mulVec v) = phi2K v := funext (phi2K_permMatrixU σ v)
  have hp3 : phi3K ((permMatrixU σ).mulVec v) = phi3K v := funext (phi3K_permMatrixU σ v)
  simp only [g4K_apply, hk1, tK_permMatrixU, hp2, hp3]

theorem g4K_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    g4K (c • v) w = g4K v w := by
  have hp2 : phi2K (c • v) = phi2K v := funext (phi2K_smul_left hc v)
  have hp3 : phi3K (c • v) = phi3K v := funext (phi3K_smul_left hc v)
  simp only [g4K_apply, paramK1_smul hc, tK_smul hc, hp2, hp3]

/-- The $K$-parametrized degree-$4$ invariant
$\Phi_{4_K}(w) = \frac{1}{576}(72 \Phi_{2_K}(w)^2 + G_{4_K}(w))$ (`solve.tex:356-359`). -/
def phi4K (v w : Fin 7 → ℂ) : ℂ :=
  (1 / 576 : ℂ) * (72 * phi2K v w ^ 2 + g4K v w)

@[simp]
theorem phi4K_apply (v w : Fin 7 → ℂ) :
    phi4K v w = (1 / 576 : ℂ) * (72 * phi2K v w ^ 2 + g4K v w) := by
  simp [phi4K]

theorem phi4K_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    phi4K ((permMatrixU σ).mulVec v) w = phi4K v w := by
  simp only [phi4K_apply, phi2K_permMatrixU, g4K_permMatrixU]

theorem phi4K_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    phi4K (c • v) w = phi4K v w := by
  simp only [phi4K_apply, phi2K_smul_left hc, g4K_smul_left hc]

/-- The $K$-parametrized bordered Hessian invariant
$G_{5_K}(w) = \frac{1}{t_K} \det BH_w(\Phi_{2_K}, \Phi_{3_K}, \Phi_{4_K})(w)$
(`solve.tex:386-388`). -/
def g5K (v w : Fin 7 → ℂ) : ℂ :=
  (1 / tK v) * (borderedHessian (phi2K v) (phi3K v) (phi4K v) w).det

@[simp]
theorem g5K_apply (v w : Fin 7 → ℂ) :
    g5K v w = (1 / tK v) * (borderedHessian (phi2K v) (phi3K v) (phi4K v) w).det := by
  simp [g5K]

theorem g5K_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    g5K ((permMatrixU σ).mulVec v) w = g5K v w := by
  have hp2 : phi2K ((permMatrixU σ).mulVec v) = phi2K v := funext (phi2K_permMatrixU σ v)
  have hp3 : phi3K ((permMatrixU σ).mulVec v) = phi3K v := funext (phi3K_permMatrixU σ v)
  have hp4 : phi4K ((permMatrixU σ).mulVec v) = phi4K v := funext (phi4K_permMatrixU σ v)
  simp only [g5K_apply, tK_permMatrixU, hp2, hp3, hp4]

theorem g5K_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    g5K (c • v) w = g5K v w := by
  have hp2 : phi2K (c • v) = phi2K v := funext (phi2K_smul_left hc v)
  have hp3 : phi3K (c • v) = phi3K v := funext (phi3K_smul_left hc v)
  have hp4 : phi4K (c • v) = phi4K v := funext (phi4K_smul_left hc v)
  simp only [g5K_apply, tK_smul hc, hp2, hp3, hp4]

/-- The $K$-parametrized degree-$5$ invariant
$\Phi_{5_K}(w) = \frac{1}{768}(96 \Phi_{2_K}(w)\Phi_{3_K}(w) + G_{5_K}(w))$
(`solve.tex:374-378`). -/
def phi5K (v w : Fin 7 → ℂ) : ℂ :=
  (1 / 768 : ℂ) * (96 * phi2K v w * phi3K v w + g5K v w)

@[simp]
theorem phi5K_apply (v w : Fin 7 → ℂ) :
    phi5K v w = (1 / 768 : ℂ) * (96 * phi2K v w * phi3K v w + g5K v w) := by
  simp [phi5K]

theorem phi5K_permMatrixU (σ : Equiv.Perm (Fin 8)) (v w : Fin 7 → ℂ) :
    phi5K ((permMatrixU σ).mulVec v) w = phi5K v w := by
  simp only [phi5K_apply, phi2K_permMatrixU, phi3K_permMatrixU, g5K_permMatrixU]

theorem phi5K_smul_left {c : ℂ} (hc : c ≠ 0) (v w : Fin 7 → ℂ) :
    phi5K (c • v) w = phi5K v w := by
  simp only [phi5K_apply, phi2K_smul_left hc, phi3K_smul_left hc, g5K_smul_left hc]

theorem differentiable_const_mul_phiInv_tau (k : ℕ) (c : ℂ) (v : Fin 7 → ℂ) :
    Differentiable ℂ (fun z ↦ c * phiInv k ((tauMatrix v).mulVec z)) :=
  ((differentiable_phiInv k).comp
    (Matrix.mulVecLin (tauMatrix v)).toContinuousLinearMap.differentiable).const_mul c

theorem differentiable_phi2K (v : Fin 7 → ℂ) : Differentiable ℂ (phi2K v) := by
  have heq : phi2K v = fun z ↦ (phiInv 2 v ^ 9)⁻¹ * phiInv 2 ((tauMatrix v).mulVec z) := by
    ext z; simp [phi2K_apply, tauMap_def, div_eq_mul_inv, mul_comm]
  rw [heq]; exact differentiable_const_mul_phiInv_tau 2 _ v

theorem differentiable_partialDeriv_phi2K (v : Fin 7 → ℂ) (i : Fin 7) :
    Differentiable ℂ (partialDeriv (phi2K v) i) := by
  have hmul : phi2K v = fun z ↦ (phiInv 2 v ^ 9)⁻¹ * phiInv 2 ((tauMatrix v).mulVec z) := by
    ext z; simp [phi2K_apply, tauMap_def, div_eq_mul_inv, mul_comm]
  have hdiff : Differentiable ℂ (fun z ↦ phiInv 2 ((tauMatrix v).mulVec z)) :=
    (differentiable_phiInv 2).comp
      (Matrix.mulVecLin (tauMatrix v)).toContinuousLinearMap.differentiable
  have hfun : partialDeriv (phi2K v) i =
      fun w ↦ (phiInv 2 v ^ 9)⁻¹ *
        ∑ k : Fin 7, tauMatrix v k i * partialDeriv (phiInv 2) k ((tauMatrix v).mulVec w) := by
    ext w
    rw [hmul, partialDeriv_const_mul' _ hdiff,
      partialDeriv_comp_mulVec' (tauMatrix v) (differentiable_phiInv 2)]
  rw [hfun]
  intro w
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ ↦ ?_) _
  exact ((differentiable_partialDeriv_phiInv 2 k).comp
    (Matrix.mulVecLin (tauMatrix v)).toContinuousLinearMap.differentiable w).const_mul _

theorem differentiable_phi3K (v : Fin 7 → ℂ) : Differentiable ℂ (phi3K v) := by
  have heq : phi3K v =
      fun z ↦ (phiInv 2 v ^ 12 * phiInv 3 v)⁻¹ * phiInv 3 ((tauMatrix v).mulVec z) := by
    ext z; simp [phi3K_apply, tauMap_def, div_eq_mul_inv, mul_comm]
  rw [heq]; exact differentiable_const_mul_phiInv_tau 3 _ v

/-- Scaling identity $G_4(\tau_v w) = \Phi_2(v)^{18} G_{4_K}(w)$ (`solve.tex:328-352`). -/
theorem invariantG4_tauMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (w : Fin 7 → ℂ) :
    invariantG4 (tauMap v w) = phiInv 2 v ^ 18 * g4K v w := by
  have h2_comp : (fun z ↦ phiInv 2 ((tauMatrix v).mulVec z)) =
      fun z ↦ phiInv 2 v ^ 9 * phi2K v z := by
    ext z; simp only [phi2K_apply, tauMap_def]; rw [mul_div_cancel₀ _ (pow_ne_zero 9 h2)]
  have h3_comp : (fun z ↦ phiInv 3 ((tauMatrix v).mulVec z)) =
      fun z ↦ (phiInv 2 v ^ 12 * phiInv 3 v) * phi3K v z := by
    ext z; simp only [phi3K_apply, tauMap_def]
    rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 12 h2) h3)]
  have hchain := det_borderedHessian_comp_mulVec (tauMatrix v)
    (differentiable_phiInv 2) (differentiable_partialDeriv_phiInv 2)
    (differentiable_phiInv 3) (differentiable_phiInv 3) w
  have hG4 : invariantG4 (tauMap v w) =
      (borderedHessian (phiInv 2) (phiInv 3) (phiInv 3) ((tauMatrix v).mulVec w)).det := by
    rw [invariantG4_def, tauMap_def]
  rw [← hG4, h2_comp, h3_comp, det_borderedHessian_smul _ _ _
    (differentiable_phi2K v) (differentiable_partialDeriv_phi2K v)
    (differentiable_phi3K v) (differentiable_phi3K v) w] at hchain
  apply mul_left_cancel₀ (pow_ne_zero 2 htau)
  rw [← hchain]
  simp only [g4K_apply, paramK1_apply, tK_apply]
  field_simp [h2, h3, htau]; ring

/-- Scaling identity $\Phi_4(\tau_v w) = \Phi_2(v)^{18} \Phi_{4_K}(w)$ (`solve.tex:356-359`). -/
theorem phiInv_four_tauMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (w : Fin 7 → ℂ) :
    phiInv 4 (tauMap v w) = phiInv 2 v ^ 18 * phi4K v w := by
  have h2w : phiInv 2 (tauMap v w) = phiInv 2 v ^ 9 * phi2K v w := by
    simp only [phi2K_apply]; rw [mul_div_cancel₀ _ (pow_ne_zero 9 h2)]
  rw [phiInv_four_eq, h2w, invariantG4_tauMap h2 h3 htau w, phi4K_apply]; ring

/-- Scaling identity $G_5(\tau_v w) = \Phi_2(v)^{21} \Phi_3(v) G_{5_K}(w)$
(`solve.tex:363-370`). -/
theorem invariantG5_tauMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (w : Fin 7 → ℂ) :
    invariantG5 (tauMap v w) = phiInv 2 v ^ 21 * phiInv 3 v * g5K v w := by
  have h2_comp : (fun z ↦ phiInv 2 ((tauMatrix v).mulVec z)) =
      fun z ↦ phiInv 2 v ^ 9 * phi2K v z := by
    ext z; simp only [phi2K_apply, tauMap_def]; rw [mul_div_cancel₀ _ (pow_ne_zero 9 h2)]
  have h3_comp : (fun z ↦ phiInv 3 ((tauMatrix v).mulVec z)) =
      fun z ↦ (phiInv 2 v ^ 12 * phiInv 3 v) * phi3K v z := by
    ext z; simp only [phi3K_apply, tauMap_def]
    rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 12 h2) h3)]
  have h4_comp : (fun z ↦ phiInv 4 ((tauMatrix v).mulVec z)) =
      fun z ↦ phiInv 2 v ^ 18 * phi4K v z :=
    funext fun z ↦ by rw [← tauMap_def, phiInv_four_tauMap h2 h3 htau z]
  have h4_diff : Differentiable ℂ (phi4K v) := by
    have heq : phi4K v =
        fun z ↦ (phiInv 2 v ^ 18)⁻¹ * phiInv 4 ((tauMatrix v).mulVec z) := by
      ext z
      rw [← tauMap_def, phiInv_four_tauMap h2 h3 htau z,
        inv_mul_cancel_left₀ (pow_ne_zero 18 h2)]
    rw [heq]; exact differentiable_const_mul_phiInv_tau 4 _ v
  have hchain := det_borderedHessian_comp_mulVec (tauMatrix v)
    (differentiable_phiInv 2) (differentiable_partialDeriv_phiInv 2)
    (differentiable_phiInv 3) (differentiable_phiInv 4) w
  have hG5 : invariantG5 (tauMap v w) =
      (borderedHessian (phiInv 2) (phiInv 3) (phiInv 4) ((tauMatrix v).mulVec w)).det := by
    rw [invariantG5_def, tauMap_def]
  rw [← hG5, h2_comp, h3_comp, h4_comp, det_borderedHessian_smul _ _ _
    (differentiable_phi2K v) (differentiable_partialDeriv_phi2K v)
    (differentiable_phi3K v) h4_diff w] at hchain
  apply mul_left_cancel₀ (pow_ne_zero 2 htau)
  rw [← hchain]
  simp only [g5K_apply, tK_apply]
  field_simp [h2, h3, htau]; ring

/-- Scaling identity $\Phi_5(\tau_v w) = \Phi_2(v)^{21} \Phi_3(v) \Phi_{5_K}(w)$
(`solve.tex:374-378`). -/
theorem phiInv_five_tauMap {v : Fin 7 → ℂ} (h2 : phiInv 2 v ≠ 0) (h3 : phiInv 3 v ≠ 0)
    (htau : (tauMatrix v).det ≠ 0) (w : Fin 7 → ℂ) :
    phiInv 5 (tauMap v w) = phiInv 2 v ^ 21 * phiInv 3 v * phi5K v w := by
  have h2w : phiInv 2 (tauMap v w) = phiInv 2 v ^ 9 * phi2K v w := by
    simp only [phi2K_apply]; rw [mul_div_cancel₀ _ (pow_ne_zero 9 h2)]
  have h3w : phiInv 3 (tauMap v w) = phiInv 2 v ^ 12 * phiInv 3 v * phi3K v w := by
    simp only [phi3K_apply]; rw [mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 12 h2) h3)]
  rw [phiInv_five_eq, h2w, h3w, invariantG5_tauMap h2 h3 htau w, phi5K_apply]; ring

end

end

end Papers.arxiv_2003_01528
