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

public import Papers.arxiv_2003_01528.EquivariantMaps
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Invariant Lines and Restricted Dynamics of $g_4$

Formalizes the invariant $\mathbf{CP}^1$ restrictions in Section 6 (`basinsCol.tex:21-64`,
Figures 2–4) of Scott Crass, *Solving the octic by iteration in six dimensions*
(`arXiv:2003.01528v1`), under standard Lean axioms.

## Main declarations

- `homLine168`, `paramLine168`, `line168Map`, `line168InfMap`, `g4MapX_homLine168`,
  `g4MapX_paramLine168_ratio`, `line168_dynamics`: explicit parametrization of $\mathcal{L}^1_{168}$
  with $8$-point $p^8_7$ at $0$ and $28$-point $q^{28}_{01}$ at $\infty$, restricted rational map
  $w \mapsto -w^3(3w+4)/(4(w^2+8w+14))$, superattracting basins at $0$ and $\infty$, and pole map
  onto $q^{28}_{01}$.
- `homLine210`, `line210Map`, `g4MapX_homLine210`, `line210_dynamics`, `point210Blowup`,
  `g4MapX_point210Blowup_blowup`, `erratum_line210_attractors`: explicit parametrization of
  $\mathcal{L}^1_{210}$ with $28$-points $q^{28}_{23}, q^{28}_{01}$ at $0, \infty$, restricted
  rational map $z \mapsto -z^2(3z+1)/(z+3)$, unit-circle Julia boundary, basins $\{|z|<1\}$ and
  $\{|z|>1\}$, and blow-up at $[1,1,1,1,-1,-1,-1,-1]$ onto
  $\{x_0+x_1+x_2+x_3=0\} \cap \{x_4+x_5+x_6+x_7=0\}$.
- `homLine280`, `line280Map`, `g4MapX_homLine280`, `line280_dynamics`,
  `erratum_line280_twentyEightPoint`: explicit parametrization of $\mathcal{L}^1_{280}$ with
  $28$-point $q^{28}_{01}$ at $0$ and indifferent points of type $[3,3,3,3,3,-5,-5,-5]$ at
  $\pm 1$, restricted rational map $w \mapsto 8w^3/(5w^4+6w^2-3)$, superattracting basin at $0$,
  and multiplier $-1$ at $\pm 1$.
- `homLineM280`, `lineM280Map`, `g4MapX_homLineM280`, `lineM280_dynamics`: explicit
  parametrization of $\mathcal{M}^1_{280}$ with indifferent point of type $[3,3,3,3,3,-5,-5,-5]$
  at $0$ and $8$-point $p^8_7$ at $\infty$, cubic polynomial restriction
  $z \mapsto -z(7z^2-5z+1)$, multiplier $-1$ at $0$, and blow-up at $z = 1$.

## Source correspondence

- `basinsCol.tex:21-32` (Figure 2): `homLine168`–`line168_dynamics`.
- `basinsCol.tex:34-43`: `homLine210`–`erratum_line210_attractors`.
- `basinsCol.tex:45-56` (Figure 3): `homLine280`–`erratum_line280_twentyEightPoint`.
- `basinsCol.tex:57-64` (Figure 4): `homLineM280`–`lineM280_dynamics`.

## Formalization Notes

- `basinsCol.tex:38-39`: states that on $\mathcal{L}^1_{210}$ (in coordinates where $g_4$ takes
  the form $z \mapsto -z^2(3z+1)/(z+3)$), the two attracting points of the basins $\{|z|<1\}$ and
  $\{|z|>1\}$ have types $[1,1,-1,-1,0,0,0,0]$ and $[1,1,1,1,-1,-1,-1,-1]$. In fact, the
  attracting fixed points at $z = 0$ and $z = \infty$ are the $28$-points $q^{28}_{23}$ and
  $q^{28}_{01}$, whereas $[1,1,-1,-1,0,0,0,0]$ and $[1,1,1,1,-1,-1,-1,-1]$ sit at $z = \pm 1$ on
  the unit-circle Julia boundary and form a $2$-cycle (`erratum_line210_attractors`).
- `basinsCol.tex:48`: denotes the $28$-point at $0$ on $\mathcal{L}^1_{280} \cap
  \mathcal{L}^1_{28_{ij}}$ by $p^{28}_{ij}$; no $p^{28}_{ij}$ lies in $\mathcal{L}^1_{280}$, and
  the $28$-point on $\mathcal{L}^1_{280} \cap \mathcal{L}^1_{28_{ij}}$ is $q^{28}_{ij}$
  (`erratum_line280_twentyEightPoint`).
-/

namespace Papers.arxiv_2003_01528

public section

/-- Explicit $8$-tuple constructor `Fin 8 → ℂ`. -/
@[expose] def vec8 (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) : Fin 8 → ℂ := fun i ↦
  match i with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7

theorem vec8_def :
    vec8 = fun x0 x1 x2 x3 x4 x5 x6 x7 (i : Fin 8) ↦
      match i with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
      | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 := rfl

theorem vec8_apply (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) (i : Fin 8) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 i =
      match i with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
      | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 := rfl

@[simp]
theorem vec8_zero (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 0 = x0 := rfl

@[simp]
theorem vec8_one (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 1 = x1 := rfl

@[simp]
theorem vec8_two (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 2 = x2 := rfl

@[simp]
theorem vec8_three (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 3 = x3 := rfl

@[simp]
theorem vec8_four (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 4 = x4 := rfl

@[simp]
theorem vec8_five (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 5 = x5 := rfl

@[simp]
theorem vec8_six (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 6 = x6 := rfl

@[simp]
theorem vec8_seven (x0 x1 x2 x3 x4 x5 x6 x7 : ℂ) :
    vec8 x0 x1 x2 x3 x4 x5 x6 x7 7 = x7 := rfl

private lemma hasDerivAt_poly4 (a4 a3 a2 a1 a0 z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ a4 * w ^ 4 + a3 * w ^ 3 + a2 * w ^ 2 + a1 * w + a0)
      (4 * a4 * z ^ 3 + 3 * a3 * z ^ 2 + 2 * a2 * z + a1) z := by
  have h4 : HasDerivAt (fun w : ℂ ↦ a4 * w ^ 4) (a4 * (4 * z ^ 3)) z := by
    simpa using ((hasDerivAt_id z).pow 4).const_mul a4
  have h3 : HasDerivAt (fun w : ℂ ↦ a3 * w ^ 3) (a3 * (3 * z ^ 2)) z := by
    simpa using ((hasDerivAt_id z).pow 3).const_mul a3
  have h2 : HasDerivAt (fun w : ℂ ↦ a2 * w ^ 2) (a2 * (2 * z ^ 1)) z := by
    simpa using ((hasDerivAt_id z).pow 2).const_mul a2
  have h1 : HasDerivAt (fun w : ℂ ↦ a1 * w) a1 z := by
    simpa using (hasDerivAt_id z).const_mul a1
  have h0 : HasDerivAt (fun _ : ℂ ↦ a0) 0 z := hasDerivAt_const z a0
  convert (((h4.add h3).add h2).add h1).add h0 using 1
  ring

private lemma tendsto_zero_of_norm_le_half {f : ℂ → ℂ} {w0 : ℂ} (hw0 : ‖w0‖ ≤ 1 / 4)
    (hstep : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖f w‖ ≤ (1 / 2 : ℝ) * ‖w‖) :
    Filter.Tendsto (fun n ↦ f^[n] w0) Filter.atTop (nhds 0) := by
  have hiter : ∀ n : ℕ, ‖f^[n] w0‖ ≤ (1 / 4 : ℝ) ∧ ‖f^[n] w0‖ ≤ (1 / 2 : ℝ) ^ n * ‖w0‖ := by
    intro n
    induction n with
    | zero => exact ⟨hw0, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hstep (f^[n] w0) ih.1
      have h2 : ‖f (f^[n] w0)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖w0‖ := by
        calc ‖f (f^[n] w0)‖ ≤ (1 / 2 : ℝ) * ‖f^[n] w0‖ := h1
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖w0‖) := by gcongr; exact ih.2
          _ = (1 / 2 : ℝ) ^ (n + 1) * ‖w0‖ := by ring
      have h3 : ‖f (f^[n] w0)‖ ≤ 1 / 4 := by linarith [norm_nonneg (f^[n] w0), ih.1]
      exact ⟨h3, h2⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hiter n).2) ?_
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.mul_const ‖w0‖

/-! ### 1. Line $\mathcal{L}^1_{168}$ (`basinsCol.tex:21-32`) -/

/-- Homogeneous parametrization $[u : v] \mapsto (u+3v, u+3v, u-v, u-v, u-v, u-v, u-v, -v-7u)$ of
$\mathcal{L}^1_{168}$ placing $p^8_7$ at $[1:0]$ and $q^{28}_{01}$ at $[0:1]$. -/
def homLine168 (u v : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (u + 3 * v) (u + 3 * v) (u - v) (u - v) (u - v) (u - v) (u - v) (-v - 7 * u), by
    rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩

theorem homLine168_def :
    homLine168 = fun u v ↦
      ⟨vec8 (u + 3 * v) (u + 3 * v) (u - v) (u - v) (u - v) (u - v) (u - v) (-v - 7 * u), by
        rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩ := by
  unfold homLine168; rfl

@[simp]
theorem homLine168_coe_apply (u v : ℂ) (i : Fin 8) :
    (homLine168 u v).1 i =
      vec8 (u + 3 * v) (u + 3 * v) (u - v) (u - v) (u - v) (u - v) (u - v) (-v - 7 * u) i := by
  unfold homLine168; rfl

theorem homLine168_mem_hyperplanes (u v : ℂ) :
    homLine168 u v ∈
      hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓
        hyperplane28 2 5 ⊓ hyperplane28 2 6 := by
  simp [mem_hyperplane28_iff, vec8]

theorem homLine168_mem_line168 (u v : ℂ) : homLine168 u v ∈ line168 := by
  rw [mem_line168_iff]; simp [vec8]

/-- Affine parametrization $w \mapsto \mathrm{homLine168}(1, w)$ of $\mathcal{L}^1_{168}$ with
$p^8_7$ at $w = 0$ and $q^{28}_{01}$ at $w = \infty$. -/
def paramLine168 (w : ℂ) : traceZeroHyperplane8 :=
  homLine168 1 w

theorem paramLine168_def : paramLine168 = fun w ↦ homLine168 1 w := by
  unfold paramLine168; rfl

@[simp]
theorem paramLine168_eq (w : ℂ) : paramLine168 w = homLine168 1 w := by
  unfold paramLine168; rfl

theorem paramLine168_coe_apply (w : ℂ) (i : Fin 8) :
    (paramLine168 w).1 i = (homLine168 1 w).1 i := by
  unfold paramLine168; rfl

theorem paramLine168_special_points :
    paramLine168 0 = point8 7 ∧ homLine168 0 1 = -point28q 0 1 := by
  constructor
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp [vec8]
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp [vec8]

/-- Induced rational map $w \mapsto -\frac{w^3(3w+4)}{4(w^2+8w+14)}$ on $\mathcal{L}^1_{168}$
(`basinsCol.tex:26`). -/
noncomputable def line168Map (w : ℂ) : ℂ :=
  -w ^ 3 * (3 * w + 4) / (4 * (w ^ 2 + 8 * w + 14))

theorem line168Map_def :
    line168Map = fun w ↦ -w ^ 3 * (3 * w + 4) / (4 * (w ^ 2 + 8 * w + 14)) := by
  unfold line168Map; rfl

@[simp]
theorem line168Map_apply (w : ℂ) :
    line168Map w = -w ^ 3 * (3 * w + 4) / (4 * (w ^ 2 + 8 * w + 14)) := by
  unfold line168Map; rfl

/-- Conjugate map at $w = \infty$ ($u = 1/w$) on $\mathcal{L}^1_{168}$. -/
noncomputable def line168InfMap (u : ℂ) : ℂ :=
  -4 * u ^ 2 * (14 * u ^ 2 + 8 * u + 1) / (4 * u + 3)

theorem line168InfMap_def :
    line168InfMap = fun u ↦ -4 * u ^ 2 * (14 * u ^ 2 + 8 * u + 1) / (4 * u + 3) := by
  unfold line168InfMap; rfl

@[simp]
theorem line168InfMap_apply (u : ℂ) :
    line168InfMap u = -4 * u ^ 2 * (14 * u ^ 2 + 8 * u + 1) / (4 * u + 3) := by
  unfold line168InfMap; rfl

/-- Polynomial action of $g_4$ on homogeneous coordinates $[u : v]$ of $\mathcal{L}^1_{168}$. -/
theorem g4MapX_homLine168 (u v : ℂ) :
    g4MapX (homLine168 u v).1 =
      (3072 : ℂ) • (homLine168 (4 * u ^ 2 * (14 * u ^ 2 + 8 * u * v + v ^ 2))
        (-v ^ 3 * (4 * u + 3 * v))).1 := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, homLine168_coe_apply, vec8] <;>
    ring

/-- Affine restriction formula on $\mathcal{L}^1_{168}$ (`basinsCol.tex:26`). -/
theorem g4MapX_paramLine168_ratio {w : ℂ} (hden : w ^ 2 + 8 * w + 14 ≠ 0) :
    (g4MapX (paramLine168 w).1 0 - g4MapX (paramLine168 w).1 2) /
      (g4MapX (paramLine168 w).1 0 + 3 * g4MapX (paramLine168 w).1 2) = line168Map w := by
  have h := g4MapX_homLine168 1 w
  rw [← paramLine168_eq] at h
  have h0 := congr_fun h 0
  have h2 := congr_fun h 2
  simp only [Pi.smul_apply, smul_eq_mul, homLine168_coe_apply, vec8] at h0 h2
  have h1 : (g4MapX (paramLine168 w).1 0 - g4MapX (paramLine168 w).1 2) =
      3072 * (-4 * w ^ 3 * (3 * w + 4)) := by
    rw [h0, h2]; ring
  have h2' : (g4MapX (paramLine168 w).1 0 + 3 * g4MapX (paramLine168 w).1 2) =
      3072 * (16 * (w ^ 2 + 8 * w + 14)) := by
    rw [h0, h2]; ring
  rw [h1, h2', line168Map_apply]
  have h16 : (3072 : ℂ) * (16 * (w ^ 2 + 8 * w + 14)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hden)
  have h4 : (4 : ℂ) * (w ^ 2 + 8 * w + 14) ≠ 0 := mul_ne_zero (by norm_num) hden
  field_simp [hden, h4, h16]
  ring

/-- Local attracting dynamics at $0$ ($p^8_7$) and $\infty$ ($q^{28}_{01}$) on
$\mathcal{L}^1_{168}$ (`basinsCol.tex:24-30`). -/
theorem line168_dynamics :
    line168Map 0 = 0 ∧ deriv line168Map 0 = 0 ∧
    (∀ w : ℂ, ‖w‖ ≤ 1 / 4 →
      ‖line168Map w‖ ≤ (1 / 2 : ℝ) * ‖w‖ ∧
      Filter.Tendsto (fun n ↦ line168Map^[n] w) Filter.atTop (nhds 0)) ∧
    (∀ w : ℂ, w ^ 2 + 8 * w + 14 = 0 →
      g4MapX (paramLine168 w).1 = (3072 * w ^ 3 * (3 * w + 4)) • (point28q 0 1).1) ∧
    line168InfMap 0 = 0 ∧ deriv line168InfMap 0 = 0 ∧
    (∀ u : ℂ, u ≠ 0 → 4 * u + 3 ≠ 0 → 14 * u ^ 2 + 8 * u + 1 ≠ 0 →
      1 / line168Map (1 / u) = line168InfMap u) := by
  refine ⟨by simp [line168Map], ?_, ?_, ?_, by simp [line168InfMap], ?_, ?_⟩
  · have hnum := hasDerivAt_poly4 (-3) (-4) 0 0 0 0
    have hden := hasDerivAt_poly4 0 0 4 32 56 0
    have hdiv := hnum.div hden (by norm_num)
    have hfun : line168Map =
        (fun w : ℂ ↦ -3 * w ^ 4 + -4 * w ^ 3 + 0 * w ^ 2 + 0 * w + 0) /
          (fun w : ℂ ↦ 0 * w ^ 4 + 0 * w ^ 3 + 4 * w ^ 2 + 32 * w + 56) := by
      ext w; rw [Pi.div_apply, line168Map_apply]; ring
    rw [hfun, hdiv.deriv]; norm_num
  · have hstep : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖line168Map w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
      intro w hw
      have h14 : (14 : ℂ) = (w ^ 2 + 8 * w + 14) + (-(w ^ 2 + 8 * w)) := by ring
      have htri : ‖(14 : ℂ)‖ ≤ ‖w ^ 2 + 8 * w + 14‖ + ‖w ^ 2 + 8 * w‖ := by
        conv_lhs => rw [h14]
        exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
      have hup : ‖w ^ 2 + 8 * w‖ ≤ 3 := by
        calc ‖w ^ 2 + 8 * w‖ ≤ ‖w ^ 2‖ + ‖8 * w‖ := norm_add_le _ _
          _ = ‖w‖ ^ 2 + 8 * ‖w‖ := by simp
          _ ≤ (1 / 4 : ℝ) ^ 2 + 8 * (1 / 4 : ℝ) := by gcongr
          _ ≤ 3 := by norm_num
      have hden_lb : (11 : ℝ) ≤ ‖w ^ 2 + 8 * w + 14‖ := by
        rw [Complex.norm_ofNat] at htri; linarith
      have h34 : ‖3 * w + 4‖ ≤ 19 / 4 := by
        calc ‖3 * w + 4‖ ≤ ‖3 * w‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
          _ = 3 * ‖w‖ + 4 := by simp
          _ ≤ 3 * (1 / 4 : ℝ) + 4 := by gcongr
          _ = 19 / 4 := by norm_num
      have hnum_ub : ‖-w ^ 3 * (3 * w + 4)‖ ≤ (19 / 64 : ℝ) * ‖w‖ := by
        calc ‖-w ^ 3 * (3 * w + 4)‖ = ‖w‖ ^ 2 * ‖w‖ * ‖3 * w + 4‖ := by
              rw [norm_mul, norm_neg, norm_pow]; ring
          _ ≤ (1 / 4 : ℝ) ^ 2 * ‖w‖ * (19 / 4 : ℝ) := by gcongr
          _ = (19 / 64 : ℝ) * ‖w‖ := by ring
      have hfour : ‖(4 : ℂ) * (w ^ 2 + 8 * w + 14)‖ = 4 * ‖w ^ 2 + 8 * w + 14‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      rw [line168Map_apply, norm_div, hfour, div_le_iff₀ (by positivity)]
      calc ‖-w ^ 3 * (3 * w + 4)‖ ≤ (19 / 64 : ℝ) * ‖w‖ := hnum_ub
        _ ≤ (1 / 2 : ℝ) * ‖w‖ * (4 * 11) := by linarith [norm_nonneg w]
        _ ≤ (1 / 2 : ℝ) * ‖w‖ * (4 * ‖w ^ 2 + 8 * w + 14‖) := by gcongr
    exact fun w hw ↦ ⟨hstep w hw, tendsto_zero_of_norm_le_half hw hstep⟩
  · intro w hw
    have h := g4MapX_homLine168 1 w
    rw [← paramLine168_eq] at h
    rw [h]
    have h0 : 4 * 1 ^ 2 * (14 * 1 ^ 2 + 8 * 1 * w + w ^ 2) = 0 := by linear_combination 4 * hw
    rw [h0]
    ext i
    fin_cases i <;>
      simp [homLine168_coe_apply, vec8] <;>
      ring
  · have hnum := hasDerivAt_poly4 (-56) (-32) (-4) 0 0 0
    have hden := hasDerivAt_poly4 0 0 0 4 3 0
    have hdiv := hnum.div hden (by norm_num)
    have hfun : line168InfMap =
        (fun u : ℂ ↦ -56 * u ^ 4 + -32 * u ^ 3 + -4 * u ^ 2 + 0 * u + 0) /
          (fun u : ℂ ↦ 0 * u ^ 4 + 0 * u ^ 3 + 0 * u ^ 2 + 4 * u + 3) := by
      ext u; rw [Pi.div_apply, line168InfMap_apply]; ring
    rw [hfun, hdiv.deriv]; norm_num
  · intro u hu h43 h14
    rw [line168Map_apply, line168InfMap_apply]
    have hden' : (1 / u) ^ 2 + 8 * (1 / u) + 14 ≠ 0 := by
      intro h0
      apply h14
      have hmul := congr_arg (· * u ^ 2) h0
      field_simp [hu] at hmul
      linear_combination hmul
    have hnum' : 3 * (1 / u) + 4 ≠ 0 := by
      intro h0
      apply h43
      have hmul := congr_arg (· * u) h0
      field_simp [hu] at hmul
      linear_combination hmul
    field_simp [hu, h43, h14, hden', hnum']
    ring

/-! ### 2. Line $\mathcal{L}^1_{210}$ (`basinsCol.tex:34-43`) -/

/-- Homogeneous parametrization $[u : v] \mapsto (-3u-v, -3u-v, u+3v, u+3v, u-v, u-v, u-v, u-v)$
of $\mathcal{L}^1_{210}$ placing $q^{28}_{23}$ at $z = u/v = 0$ and $q^{28}_{01}$ at
$z = \infty$. -/
def homLine210 (u v : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (-3 * u - v) (-3 * u - v) (u + 3 * v) (u + 3 * v) (u - v) (u - v) (u - v) (u - v), by
    rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩

theorem homLine210_def :
    homLine210 = fun u v ↦
      ⟨vec8 (-3 * u - v) (-3 * u - v) (u + 3 * v) (u + 3 * v) (u - v) (u - v) (u - v) (u - v), by
        rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩ := by
  unfold homLine210; rfl

@[simp]
theorem homLine210_coe_apply (u v : ℂ) (i : Fin 8) :
    (homLine210 u v).1 i =
      vec8 (-3 * u - v) (-3 * u - v) (u + 3 * v) (u + 3 * v) (u - v) (u - v) (u - v) (u - v) i := by
  unfold homLine210; rfl

theorem homLine210_mem_hyperplanes (u v : ℂ) :
    homLine210 u v ∈
      hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 4 5 ⊓
        hyperplane28 4 6 ⊓ hyperplane28 4 7 := by
  simp [mem_hyperplane28_iff, vec8]

theorem homLine210_mem_line210 (u v : ℂ) : homLine210 u v ∈ line210 := by
  rw [mem_line210_iff]; simp [vec8]

/-- Induced rational map $z \mapsto -z^2 \frac{3z+1}{z+3}$ on $\mathcal{L}^1_{210}$
(`basinsCol.tex:36`). -/
noncomputable def line210Map (z : ℂ) : ℂ :=
  -z ^ 2 * (3 * z + 1) / (z + 3)

theorem line210Map_def : line210Map = fun z ↦ -z ^ 2 * (3 * z + 1) / (z + 3) := by
  unfold line210Map; rfl

@[simp]
theorem line210Map_apply (z : ℂ) : line210Map z = -z ^ 2 * (3 * z + 1) / (z + 3) := by
  unfold line210Map; rfl

/-- Homogeneous action of $g_4$ on $\mathcal{L}^1_{210}$ (`basinsCol.tex:36`). -/
theorem g4MapX_homLine210 (u v : ℂ) :
    g4MapX (homLine210 u v).1 =
      (-3072 * (u + v)) • (homLine210 (-u ^ 2 * (3 * u + v)) (v ^ 2 * (u + 3 * v))).1 := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, homLine210_coe_apply, vec8] <;>
    ring

private lemma norm_sq_add_three_sub_three_add_one (z : ℂ) :
    ‖z + 3‖ ^ 2 - ‖3 * z + 1‖ ^ 2 = 8 * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  norm_num; ring

/-- Basins $\{|z| < 1\}$ and $\{|z| > 1\}$ and unit-circle invariance on $\mathcal{L}^1_{210}$
(`basinsCol.tex:36-38`). -/
theorem line210_dynamics :
    (∀ z : ℂ, ‖z‖ < 1 →
      ‖line210Map z‖ ≤ ‖z‖ ^ 2 ∧
      Filter.Tendsto (fun n ↦ line210Map^[n] z) Filter.atTop (nhds 0)) ∧
    (∀ z : ℂ, 1 < ‖z‖ → (∀ n : ℕ, line210Map^[n] z ≠ -3) →
      ‖z‖ ^ 2 < ‖line210Map z‖ ∧
      Filter.Tendsto (fun n ↦ ‖line210Map^[n] z‖) Filter.atTop Filter.atTop) ∧
    (∀ z : ℂ, z ≠ -3 → (‖z‖ = 1 ↔ ‖line210Map z‖ = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hstep : ∀ w : ℂ, ‖w‖ < 1 → ‖line210Map w‖ ≤ ‖w‖ ^ 2 := by
      intro w hw
      have hd : w + 3 ≠ 0 := fun h0 ↦ by
        have hn := congr_arg norm (eq_neg_of_add_eq_zero_left h0)
        rw [norm_neg, Complex.norm_ofNat] at hn; linarith
      have hd' := norm_sq_add_three_sub_three_add_one w
      have h1 : ‖3 * w + 1‖ / ‖w + 3‖ ≤ 1 := by
        rw [div_le_one (norm_pos_iff.mpr hd)]
        nlinarith [norm_nonneg (3 * w + 1), norm_nonneg (w + 3), norm_nonneg w]
      rw [line210Map_apply, norm_div, norm_mul, norm_neg, norm_pow, mul_div_assoc]
      exact mul_le_of_le_one_right (sq_nonneg ‖w‖) h1
    have hiter : ∀ n : ℕ, ‖line210Map^[n] z‖ < 1 ∧ ‖line210Map^[n] z‖ ≤ ‖z‖ ^ (2 ^ n) := by
      intro n
      induction n with
      | zero => exact ⟨hz, by simp⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h1 := hstep (line210Map^[n] z) ih.1
        have h2 : ‖line210Map (line210Map^[n] z)‖ ≤ ‖z‖ ^ (2 ^ (n + 1)) := by
          calc ‖line210Map (line210Map^[n] z)‖ ≤ ‖line210Map^[n] z‖ ^ 2 := h1
            _ ≤ (‖z‖ ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ih.2 2
            _ = ‖z‖ ^ (2 ^ (n + 1)) := by rw [← pow_mul, ← pow_succ]
        have h3 : ‖line210Map (line210Map^[n] z)‖ < 1 :=
          lt_of_le_of_lt h1 (by nlinarith [norm_nonneg (line210Map^[n] z), ih.1])
        exact ⟨h3, h2⟩
    refine ⟨hstep z hz, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hiter n).2.trans
      (pow_le_pow_of_le_one (norm_nonneg _) hz.le (Nat.le_of_lt (Nat.lt_pow_self (by omega)))))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz)
  · intro z hz havoid
    have hstep : ∀ w : ℂ, 1 < ‖w‖ → w ≠ -3 → ‖w‖ ^ 2 < ‖line210Map w‖ := by
      intro w hw hw3
      have hd : w + 3 ≠ 0 := fun h0 ↦ hw3 (eq_neg_of_add_eq_zero_left h0)
      have hd' := norm_sq_add_three_sub_three_add_one w
      have hgt1 : 1 < ‖3 * w + 1‖ / ‖w + 3‖ := by
        rw [one_lt_div (norm_pos_iff.mpr hd)]
        nlinarith [norm_nonneg (3 * w + 1), norm_nonneg (w + 3), norm_nonneg w]
      rw [line210Map_apply, norm_div, norm_mul, norm_neg, norm_pow, mul_div_assoc]
      exact lt_mul_of_one_lt_right (sq_pos_of_pos (by linarith)) hgt1
    have hiter : ∀ n : ℕ, 1 < ‖line210Map^[n] z‖ ∧ ‖z‖ ^ (2 ^ n) ≤ ‖line210Map^[n] z‖ := by
      intro n
      induction n with
      | zero => exact ⟨hz, by simp⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h1 := hstep (line210Map^[n] z) ih.1 (havoid n)
        have hpos : 0 ≤ ‖z‖ ^ (2 ^ n) := pow_nonneg (norm_nonneg z) _
        have h2 : ‖z‖ ^ (2 ^ (n + 1)) ≤ ‖line210Map (line210Map^[n] z)‖ := by
          calc ‖z‖ ^ (2 ^ (n + 1)) = (‖z‖ ^ (2 ^ n)) ^ 2 := by rw [← pow_mul, ← pow_succ]
            _ ≤ ‖line210Map^[n] z‖ ^ 2 := pow_le_pow_left₀ hpos ih.2 2
            _ ≤ ‖line210Map (line210Map^[n] z)‖ := h1.le
        have h3 : 1 < ‖line210Map (line210Map^[n] z)‖ :=
          lt_trans (by nlinarith [ih.1]) h1
        exact ⟨h3, h2⟩
    refine ⟨hstep z hz (by simpa using havoid 0), ?_⟩
    exact Filter.tendsto_atTop_mono (fun n ↦ (hiter n).2)
      ((tendsto_pow_atTop_atTop_of_one_lt hz).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)))
  · intro z hz3
    have hden_ne : z + 3 ≠ 0 := fun h0 ↦ hz3 (eq_neg_of_add_eq_zero_left h0)
    have hdiff := norm_sq_add_three_sub_three_add_one z
    rw [line210Map_apply, norm_div, norm_mul, norm_neg, norm_pow]
    constructor
    · intro hz1
      have hsq : ‖3 * z + 1‖ ^ 2 = ‖z + 3‖ ^ 2 := by nlinarith [hz1]
      have hnorm : ‖3 * z + 1‖ = ‖z + 3‖ := by
        nlinarith [norm_nonneg (3 * z + 1), norm_nonneg (z + 3)]
      rw [hz1, one_pow, one_mul, hnorm, div_self (norm_ne_zero_iff.mpr hden_ne)]
    · intro hg1
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hle : ‖3 * z + 1‖ / ‖z + 3‖ ≤ 1 := by
          rw [div_le_one (norm_pos_iff.mpr hden_ne)]
          nlinarith [norm_nonneg (3 * z + 1), norm_nonneg (z + 3), norm_nonneg z]
        have hlt1 : ‖z‖ ^ 2 * ‖3 * z + 1‖ / ‖z + 3‖ < 1 := by
          rw [mul_div_assoc]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) hle)
            (pow_lt_one₀ (norm_nonneg _) hlt (by decide))
        linarith
      · have hge : 1 ≤ ‖3 * z + 1‖ / ‖z + 3‖ := by
          rw [one_le_div (norm_pos_iff.mpr hden_ne)]
          nlinarith [norm_nonneg (3 * z + 1), norm_nonneg (z + 3), norm_nonneg z]
        have hgt1 : 1 < ‖z‖ ^ 2 * ‖3 * z + 1‖ / ‖z + 3‖ := by
          rw [mul_div_assoc]
          exact lt_of_lt_of_le (one_lt_pow₀ hgt (by decide))
            (le_mul_of_one_le_right (sq_nonneg _) hge)
        linarith

/-- The blow-up point $p = [1, 1, 1, 1, -1, -1, -1, -1] \in \mathcal{L}^1_{210}$
(`basinsCol.tex:39-42`). -/
def point210Blowup : traceZeroHyperplane8 :=
  ⟨vec8 1 1 1 1 (-1) (-1) (-1) (-1), by
    rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; norm_num⟩

theorem point210Blowup_def :
    point210Blowup = ⟨vec8 1 1 1 1 (-1) (-1) (-1) (-1), by
      rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; norm_num⟩ := by
  unfold point210Blowup; rfl

@[simp]
theorem point210Blowup_coe_apply (i : Fin 8) :
    point210Blowup.1 i = vec8 1 1 1 1 (-1) (-1) (-1) (-1) i := by
  unfold point210Blowup; rfl

/-- Vanishing and directional blow-up of $g_4$ at $[1, 1, 1, 1, -1, -1, -1, -1]$ onto
$\{x_0 + x_1 + x_2 + x_3 = 0\} \cap \{x_4 + x_5 + x_6 + x_7 = 0\}$ (`basinsCol.tex:40-42`). -/
theorem g4MapX_point210Blowup_blowup :
    g4MapX point210Blowup.1 = 0 ∧
    ∀ y : Fin 8 → ℂ, y 0 + y 1 + y 2 + y 3 = 0 → y 4 + y 5 + y 6 + y 7 = 0 →
      ∃ δ : traceZeroHyperplane8,
        ∀ i : Fin 8,
          deriv (fun t : ℂ ↦ g4MapX (point210Blowup.1 + t • δ.1) i) 0 = y i := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, point210Blowup_coe_apply, vec8,
        Pi.zero_apply] <;>
      norm_num
  · intro y hy1 hy2
    let δ : traceZeroHyperplane8 :=
      ⟨vec8 (-(y 0 / 1536)) (-(y 1 / 1536)) (-(y 2 / 1536)) (-(y 3 / 1536))
          (y 4 / 1536) (y 5 / 1536) (y 6 / 1536) (y 7 / 1536), by
        rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]
        linear_combination -(1 / 1536 : ℂ) * hy1 + (1 / 1536 : ℂ) * hy2⟩
    refine ⟨δ, fun i ↦ ?_⟩
    have hcoord : ∀ j : Fin 8,
        HasDerivAt (fun t : ℂ ↦ point210Blowup.1 j + t * δ.1 j) (δ.1 j) 0 := fun j ↦ by
      have h1 : HasDerivAt (fun t : ℂ ↦ point210Blowup.1 j + t * δ.1 j) (0 + 1 * δ.1 j) 0 :=
        (hasDerivAt_const 0 (point210Blowup.1 j)).add ((hasDerivAt_id (0 : ℂ)).mul_const (δ.1 j))
      simpa using h1
    have hpow := fun (k : ℕ) (j : Fin 8) ↦ (hcoord j).pow k
    have hF1 : HasDerivAt (fun t : ℂ ↦ powerSum8 1 (point210Blowup.1 + t • δ.1)) 0 0 := by
      have heq : (fun t : ℂ ↦ powerSum8 1 (point210Blowup.1 + t • δ.1)) =
          fun t ↦ ∑ j : Fin 8, (point210Blowup.1 j + t * δ.1 j) ^ 1 := by
        ext t; simp [powerSum8_apply]
      rw [heq]
      convert HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hpow 1 j using 1
      symm
      simp only [Nat.cast_one, one_mul, zero_mul, add_zero, tsub_self, pow_zero, mul_one,
        δ, vec8, Fin.sum_univ_eight]
      linear_combination -(1 / 1536 : ℂ) * hy1 + (1 / 1536 : ℂ) * hy2
    have hF2 : HasDerivAt (fun t : ℂ ↦ powerSum8 2 (point210Blowup.1 + t • δ.1)) 0 0 := by
      have heq : (fun t : ℂ ↦ powerSum8 2 (point210Blowup.1 + t • δ.1)) =
          fun t ↦ ∑ j : Fin 8, (point210Blowup.1 j + t * δ.1 j) ^ 2 := by
        ext t; simp [powerSum8_apply]
      rw [heq]
      convert HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hpow 2 j using 1
      symm
      simp only [Nat.cast_ofNat, zero_mul, add_zero, Nat.add_one_sub_one, pow_one,
        point210Blowup_coe_apply, δ, vec8, Fin.sum_univ_eight]
      linear_combination -(1 / 768 : ℂ) * hy1 - (1 / 768 : ℂ) * hy2
    have hF3 : HasDerivAt (fun t : ℂ ↦ powerSum8 3 (point210Blowup.1 + t • δ.1)) 0 0 := by
      have heq : (fun t : ℂ ↦ powerSum8 3 (point210Blowup.1 + t • δ.1)) =
          fun t ↦ ∑ j : Fin 8, (point210Blowup.1 j + t * δ.1 j) ^ 3 := by
        ext t; simp [powerSum8_apply]
      rw [heq]
      convert HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hpow 3 j using 1
      symm
      simp only [Nat.cast_ofNat, zero_mul, add_zero, Nat.add_one_sub_one,
        point210Blowup_coe_apply, δ, vec8, Fin.sum_univ_eight]
      linear_combination -(1 / 512 : ℂ) * hy1 + (1 / 512 : ℂ) * hy2
    have hF4 : HasDerivAt (fun t : ℂ ↦ powerSum8 4 (point210Blowup.1 + t • δ.1)) 0 0 := by
      have heq : (fun t : ℂ ↦ powerSum8 4 (point210Blowup.1 + t • δ.1)) =
          fun t ↦ ∑ j : Fin 8, (point210Blowup.1 j + t * δ.1 j) ^ 4 := by
        ext t; simp [powerSum8_apply]
      rw [heq]
      convert HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hpow 4 j using 1
      symm
      simp only [Nat.cast_ofNat, zero_mul, add_zero, Nat.add_one_sub_one,
        point210Blowup_coe_apply, δ, vec8, Fin.sum_univ_eight]
      linear_combination -(1 / 384 : ℂ) * hy1 - (1 / 384 : ℂ) * hy2
    have hF2_0 : powerSum8 2 (point210Blowup.1 + (0 : ℂ) • δ.1) = 8 := by
      simp [powerSum8_apply, point210Blowup_coe_apply, vec8, Fin.sum_univ_eight]; norm_num
    have hF3_0 : powerSum8 3 (point210Blowup.1 + (0 : ℂ) • δ.1) = 0 := by
      simp [powerSum8_apply, point210Blowup_coe_apply, vec8, Fin.sum_univ_eight]; norm_num
    have hb1 : HasDerivAt (fun t : ℂ ↦ basicMap8 1 (point210Blowup.1 + t • δ.1) i)
        (-8 * δ.1 i) 0 := by
      have heq : (fun t : ℂ ↦ basicMap8 1 (point210Blowup.1 + t • δ.1) i) =
          fun t ↦ powerSum8 1 (point210Blowup.1 + t • δ.1) -
            8 * (point210Blowup.1 i + t * δ.1 i) ^ 1 := by
        ext t; simp [basicMap8_apply]
      rw [heq]
      convert hF1.sub ((hpow 1 i).const_mul 8) using 1
      simp
    have hb2 : HasDerivAt (fun t : ℂ ↦ basicMap8 2 (point210Blowup.1 + t • δ.1) i)
        (-16 * point210Blowup.1 i * δ.1 i) 0 := by
      have heq : (fun t : ℂ ↦ basicMap8 2 (point210Blowup.1 + t • δ.1) i) =
          fun t ↦ powerSum8 2 (point210Blowup.1 + t • δ.1) -
            8 * (point210Blowup.1 i + t * δ.1 i) ^ 2 := by
        ext t; simp [basicMap8_apply]
      rw [heq]
      convert hF2.sub ((hpow 2 i).const_mul 8) using 1
      simp; ring
    have hb4 : HasDerivAt (fun t : ℂ ↦ basicMap8 4 (point210Blowup.1 + t • δ.1) i)
        (-32 * point210Blowup.1 i ^ 3 * δ.1 i) 0 := by
      have heq : (fun t : ℂ ↦ basicMap8 4 (point210Blowup.1 + t • δ.1) i) =
          fun t ↦ powerSum8 4 (point210Blowup.1 + t • δ.1) -
            8 * (point210Blowup.1 i + t * δ.1 i) ^ 4 := by
        ext t; simp [basicMap8_apply]
      rw [heq]
      convert hF4.sub ((hpow 4 i).const_mul 8) using 1
      simp; ring
    have hg : HasDerivAt (fun t : ℂ ↦ g4MapX (point210Blowup.1 + t • δ.1) i) (y i) 0 := by
      have heq : (fun t : ℂ ↦ g4MapX (point210Blowup.1 + t • δ.1) i) =
          fun t ↦ (-2 * powerSum8 3 (point210Blowup.1 + t • δ.1)) *
              basicMap8 1 (point210Blowup.1 + t • δ.1) i -
            (9 * powerSum8 2 (point210Blowup.1 + t • δ.1)) *
              basicMap8 2 (point210Blowup.1 + t • δ.1) i +
            84 * basicMap8 4 (point210Blowup.1 + t • δ.1) i := by
        ext t; simp [g4MapX_apply]
      have ht1 := ((hF3.const_mul (-2)).mul hb1)
      have ht2 := ((hF2.const_mul 9).mul hb2)
      have ht3 := hb4.const_mul 84
      have hsum := (ht1.sub ht2).add ht3
      rw [heq]
      convert hsum using 1
      rw [hF2_0, hF3_0]
      fin_cases i <;> simp [δ, vec8] <;> ring
    exact hg.deriv

/-- Source discrepancy verification (`basinsCol.tex:38-39`): on $\mathcal{L}^1_{210}$ in coordinates
$z = u/v$ where $g_4$ restricts to $z \mapsto -z^2(3z+1)/(z+3)$, the attracting fixed points $z = 0$
and $z = \infty$ are the $28$-points $q^{28}_{23}$ and $q^{28}_{01}$, while
$[1, 1, 1, 1, -1, -1, -1, -1]$ and $[1, 1, -1, -1, 0, 0, 0, 0]$ sit at $z = -1$ and $z = 1$ on the
unit circle and swap under `line210Map`. -/
theorem erratum_line210_attractors :
    homLine210 0 1 = -point28q 2 3 ∧ homLine210 1 0 = point28q 0 1 ∧
    line210Map 0 = 0 ∧
    homLine210 1 (-1) = (-2 : ℂ) • point210Blowup ∧
    (homLine210 1 1).1 = vec8 (-4) (-4) 4 4 0 0 0 0 ∧
    line210Map 1 = -1 ∧ line210Map (-1) = 1 := by
  refine ⟨?_, ?_, by simp [line210Map], ?_, ?_, ?_, ?_⟩
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp [vec8]
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp [vec8]
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp [vec8] <;> norm_num
  · ext i; fin_cases i <;> simp [vec8] <;> norm_num
  · simp [line210Map]; norm_num
  · simp [line210Map]; norm_num

/-! ### 3. Line $\mathcal{L}^1_{280}$ (`basinsCol.tex:45-56`) -/

/-- Homogeneous parametrization $[u : v] \mapsto (-3v, -3v, 4u+v, 4u+v, 4u+v, -4u+v, -4u+v, -4u+v)$
of $\mathcal{L}^1_{280}$ placing $q^{28}_{01}$ at $w = u/v = 0$ and points of type
$[3,3,3,3,3,-5,-5,-5]$ at $w = \pm 1$. -/
def homLine280 (u v : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (-3 * v) (-3 * v) (4 * u + v) (4 * u + v) (4 * u + v)
      (-4 * u + v) (-4 * u + v) (-4 * u + v),
    by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩

theorem homLine280_def :
    homLine280 = fun u v ↦
      ⟨vec8 (-3 * v) (-3 * v) (4 * u + v) (4 * u + v) (4 * u + v)
          (-4 * u + v) (-4 * u + v) (-4 * u + v), by
        rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩ := by
  unfold homLine280; rfl

@[simp]
theorem homLine280_coe_apply (u v : ℂ) (i : Fin 8) :
    (homLine280 u v).1 i =
      vec8 (-3 * v) (-3 * v) (4 * u + v) (4 * u + v) (4 * u + v)
        (-4 * u + v) (-4 * u + v) (-4 * u + v) i := by
  unfold homLine280; rfl

theorem homLine280_mem_hyperplanes (u v : ℂ) :
    homLine280 u v ∈
      hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓
        hyperplane28 5 6 ⊓ hyperplane28 5 7 := by
  simp [mem_hyperplane28_iff, vec8]

theorem homLine280_mem_line280 (u v : ℂ) : homLine280 u v ∈ line280 := by
  rw [mem_line280_iff]; simp [vec8]

/-- Induced rational map $w \mapsto \frac{8w^3}{5w^4 + 6w^2 - 3}$ on $\mathcal{L}^1_{280}$
(`basinsCol.tex:47`). -/
noncomputable def line280Map (w : ℂ) : ℂ :=
  8 * w ^ 3 / (5 * w ^ 4 + 6 * w ^ 2 - 3)

theorem line280Map_def : line280Map = fun w ↦ 8 * w ^ 3 / (5 * w ^ 4 + 6 * w ^ 2 - 3) := by
  unfold line280Map; rfl

@[simp]
theorem line280Map_apply (w : ℂ) : line280Map w = 8 * w ^ 3 / (5 * w ^ 4 + 6 * w ^ 2 - 3) := by
  unfold line280Map; rfl

/-- Homogeneous action of $g_4$ on $\mathcal{L}^1_{280}$ (`basinsCol.tex:47`). -/
theorem g4MapX_homLine280 (u v : ℂ) :
    g4MapX (homLine280 u v).1 =
      (-3072 : ℂ) • (homLine280 (8 * u ^ 3 * v) (5 * u ^ 4 + 6 * u ^ 2 * v ^ 2 - 3 * v ^ 4)).1 := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, homLine280_coe_apply, vec8] <;>
    ring

/-- Superattracting basin at $0$ ($q^{28}_{01}$) and rationally indifferent points at $\pm 1$
(type $[3,3,3,3,3,-5,-5,-5]$, multiplier $-1$) on $\mathcal{L}^1_{280}$ (`basinsCol.tex:47-55`). -/
theorem line280_dynamics :
    line280Map 0 = 0 ∧ deriv line280Map 0 = 0 ∧
    (∀ w : ℂ, ‖w‖ ≤ 1 / 4 →
      ‖line280Map w‖ ≤ (1 / 2 : ℝ) * ‖w‖ ∧
      Filter.Tendsto (fun n ↦ line280Map^[n] w) Filter.atTop (nhds 0)) ∧
    (homLine280 1 1).1 = vec8 (-3) (-3) 5 5 5 (-3) (-3) (-3) ∧
    (homLine280 (-1) 1).1 = vec8 (-3) (-3) (-3) (-3) (-3) 5 5 5 ∧
    line280Map 1 = 1 ∧ line280Map (-1) = -1 ∧
    deriv line280Map 1 = -1 ∧ deriv line280Map (-1) = -1 := by
  have hfun : line280Map =
      (fun w : ℂ ↦ 0 * w ^ 4 + 8 * w ^ 3 + 0 * w ^ 2 + 0 * w + 0) /
        (fun w : ℂ ↦ 5 * w ^ 4 + 0 * w ^ 3 + 6 * w ^ 2 + 0 * w + -3) := by
    ext w; rw [Pi.div_apply, line280Map_apply]; ring
  refine ⟨by simp [line280Map], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiv := (hasDerivAt_poly4 0 8 0 0 0 0).div (hasDerivAt_poly4 5 0 6 0 (-3) 0) (by norm_num)
    rw [hfun, hdiv.deriv]; norm_num
  · have hstep : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖line280Map w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
      intro w hw
      have h3 : (3 : ℂ) = (5 * w ^ 4 + 6 * w ^ 2) + (-(5 * w ^ 4 + 6 * w ^ 2 - 3)) := by ring
      have htri : ‖(3 : ℂ)‖ ≤ ‖5 * w ^ 4 + 6 * w ^ 2‖ + ‖5 * w ^ 4 + 6 * w ^ 2 - 3‖ := by
        conv_lhs => rw [h3]
        exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
      have hup : ‖5 * w ^ 4 + 6 * w ^ 2‖ ≤ 1 := by
        calc ‖5 * w ^ 4 + 6 * w ^ 2‖ ≤ ‖5 * w ^ 4‖ + ‖6 * w ^ 2‖ := norm_add_le _ _
          _ = 5 * ‖w‖ ^ 4 + 6 * ‖w‖ ^ 2 := by simp
          _ ≤ 5 * (1 / 4 : ℝ) ^ 4 + 6 * (1 / 4 : ℝ) ^ 2 := by gcongr
          _ ≤ 1 := by norm_num
      have hden_lb : (2 : ℝ) ≤ ‖5 * w ^ 4 + 6 * w ^ 2 - 3‖ := by
        rw [Complex.norm_ofNat] at htri; linarith
      have hnum_ub : ‖8 * w ^ 3‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
        calc ‖8 * w ^ 3‖ = 8 * ‖w‖ ^ 2 * ‖w‖ := by
              rw [norm_mul, norm_pow]; norm_num; ring
          _ ≤ 8 * (1 / 4 : ℝ) ^ 2 * ‖w‖ := by gcongr
          _ = (1 / 2 : ℝ) * ‖w‖ := by ring
      rw [line280Map_apply, norm_div, div_le_iff₀ (by positivity)]
      calc ‖8 * w ^ 3‖ ≤ (1 / 2 : ℝ) * ‖w‖ := hnum_ub
        _ ≤ (1 / 2 : ℝ) * ‖w‖ * 2 := by linarith [norm_nonneg w]
        _ ≤ (1 / 2 : ℝ) * ‖w‖ * ‖5 * w ^ 4 + 6 * w ^ 2 - 3‖ := by gcongr
    exact fun w hw ↦ ⟨hstep w hw, tendsto_zero_of_norm_le_half hw hstep⟩
  · ext i; fin_cases i <;> simp [vec8] <;> norm_num
  · ext i; fin_cases i <;> simp [vec8] <;> norm_num
  · simp [line280Map]; norm_num
  · simp [line280Map]; norm_num
  · have hdiv := (hasDerivAt_poly4 0 8 0 0 0 1).div (hasDerivAt_poly4 5 0 6 0 (-3) 1) (by norm_num)
    rw [hfun, hdiv.deriv]; norm_num
  · have hdiv :=
      (hasDerivAt_poly4 0 8 0 0 0 (-1)).div (hasDerivAt_poly4 5 0 6 0 (-3) (-1)) (by norm_num)
    rw [hfun, hdiv.deriv]; norm_num

/-- Source discrepancy verification (`basinsCol.tex:48`): the $28$-point at $w = 0$ in
$\mathcal{L}^1_{280} \cap \mathcal{L}^1_{28_{01}}$ is $q^{28}_{01}$, whereas no $p^{28}_{ij}$
($i \neq j$) belongs to $\mathcal{L}^1_{280}$. -/
theorem erratum_line280_twentyEightPoint :
    homLine280 0 1 = point28q 0 1 ∧
    point28q 0 1 ∈
      (hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓
        hyperplane28 5 6 ⊓ hyperplane28 5 7) ⊓ line28 0 1 ∧
    ∀ i j : Fin 8, i ≠ j →
      point28p i j ∉
        (hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓
          hyperplane28 5 6 ⊓ hyperplane28 5 7) := by
  refine ⟨?_, ?_, ?_⟩
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp [vec8]
  · refine ⟨?_, ?_⟩
    · simp [mem_hyperplane28_iff]
    · rw [SetLike.mem_coe, mem_line28_iff]
      intro m n hm0 hm1 hn0 hn1
      simp [hm0, hm1, hn0, hn1]
  · intro i j hij hmem
    simp only [Submodule.mem_inf, mem_hyperplane28_iff, point28p_coe_apply] at hmem
    fin_cases i <;> fin_cases j <;> simp at hij hmem <;> norm_num at hmem

/-! ### 4. Line $\mathcal{M}^1_{280}$ (`basinsCol.tex:57-64`) -/

/-- Homogeneous parametrization $[u : v] \mapsto (u-5v, u-5v, u-5v, u+3v, u+3v, u+3v, u+3v, -7u+3v)$
of $\mathcal{M}^1_{280}$ placing type $[3,3,3,3,3,-5,-5,-5]$ at $z = u/v = 0$ and $p^8_7$ at
$z = \infty$. -/
def homLineM280 (u v : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (u - 5 * v) (u - 5 * v) (u - 5 * v) (u + 3 * v) (u + 3 * v) (u + 3 * v) (u + 3 * v)
      (-7 * u + 3 * v),
    by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩

theorem homLineM280_def :
    homLineM280 = fun u v ↦
      ⟨vec8 (u - 5 * v) (u - 5 * v) (u - 5 * v) (u + 3 * v) (u + 3 * v) (u + 3 * v) (u + 3 * v)
          (-7 * u + 3 * v), by
        rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]; dsimp [vec8]; ring⟩ := by
  unfold homLineM280; rfl

@[simp]
theorem homLineM280_coe_apply (u v : ℂ) (i : Fin 8) :
    (homLineM280 u v).1 i =
      vec8 (u - 5 * v) (u - 5 * v) (u - 5 * v) (u + 3 * v) (u + 3 * v) (u + 3 * v) (u + 3 * v)
        (-7 * u + 3 * v) i := by
  unfold homLineM280; rfl

theorem homLineM280_mem_hyperplanes (u v : ℂ) :
    homLineM280 u v ∈
      hyperplane28 0 1 ⊓ hyperplane28 0 2 ⊓ hyperplane28 3 4 ⊓
        hyperplane28 3 5 ⊓ hyperplane28 3 6 := by
  simp [mem_hyperplane28_iff, vec8]

theorem homLineM280_mem_lineM280 (u v : ℂ) : homLineM280 u v ∈ lineM280 := by
  rw [mem_lineM280_iff]; simp [vec8]

/-- Cubic polynomial restriction $z \mapsto -z(7z^2 - 5z + 1)$ on $\mathcal{M}^1_{280}$
(`basinsCol.tex:59`). -/
def lineM280Map (z : ℂ) : ℂ :=
  -z * (7 * z ^ 2 - 5 * z + 1)

theorem lineM280Map_def : lineM280Map = fun z ↦ -z * (7 * z ^ 2 - 5 * z + 1) := by
  unfold lineM280Map; rfl

@[simp]
theorem lineM280Map_apply (z : ℂ) : lineM280Map z = -z * (7 * z ^ 2 - 5 * z + 1) := by
  unfold lineM280Map; rfl

/-- Homogeneous action of $g_4$ on $\mathcal{M}^1_{280}$ (`basinsCol.tex:59`). -/
theorem g4MapX_homLineM280 (u v : ℂ) :
    g4MapX (homLineM280 u v).1 =
      (-24576 * (u - v)) • (homLineM280 (-u * (7 * u ^ 2 - 5 * u * v + v ^ 2)) (v ^ 3)).1 := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, homLineM280_coe_apply, vec8] <;>
    ring

/-- Indifferent fixed point of type $[3,3,3,3,3,-5,-5,-5]$ at $0$ (multiplier $-1$), attracting
basin of $p^8_7$ at $\infty$, and blow-up at $z = 1$ on $\mathcal{M}^1_{280}$
(`basinsCol.tex:59-63`). -/
theorem lineM280_dynamics :
    (homLineM280 0 1).1 = vec8 (-5) (-5) (-5) 3 3 3 3 3 ∧
    homLineM280 1 0 = point8 7 ∧
    lineM280Map 0 = 0 ∧ deriv lineM280Map 0 = -1 ∧
    g4MapX (homLineM280 1 1).1 = 0 ∧
    (∀ z : ℂ, 2 ≤ ‖z‖ →
      17 * ‖z‖ ≤ ‖lineM280Map z‖ ∧
      Filter.Tendsto (fun n ↦ ‖lineM280Map^[n] z‖) Filter.atTop Filter.atTop) := by
  refine ⟨?_, ?_, by simp [lineM280Map], ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [vec8]
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp [vec8]
  · have hfun : lineM280Map =
        fun z : ℂ ↦ 0 * z ^ 4 + (-7) * z ^ 3 + 5 * z ^ 2 + (-1) * z + 0 := by
      ext z; rw [lineM280Map_apply]; ring
    rw [hfun, (hasDerivAt_poly4 0 (-7) 5 (-1) 0 0).deriv]; norm_num
  · rw [g4MapX_homLineM280 1 1]; simp
  · have hstep : ∀ z : ℂ, 2 ≤ ‖z‖ → 17 * ‖z‖ ≤ ‖lineM280Map z‖ := by
      intro z hz
      have h7 : 7 * z ^ 2 = (7 * z ^ 2 - 5 * z + 1) + (5 * z - 1) := by ring
      have htri : ‖7 * z ^ 2‖ ≤ ‖7 * z ^ 2 - 5 * z + 1‖ + ‖5 * z - 1‖ := by
        conv_lhs => rw [h7]
        exact norm_add_le _ _
      have hup : ‖5 * z - 1‖ ≤ 5 * ‖z‖ + 1 := by
        calc ‖5 * z - 1‖ ≤ ‖5 * z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 5 * ‖z‖ + 1 := by simp
      rw [norm_mul, Complex.norm_ofNat, norm_pow] at htri
      have hquad : (17 : ℝ) ≤ ‖7 * z ^ 2 - 5 * z + 1‖ := by nlinarith
      rw [lineM280Map_apply, norm_mul, norm_neg, mul_comm (17 : ℝ)]
      exact mul_le_mul_of_nonneg_left hquad (norm_nonneg z)
    have hiter : ∀ z : ℂ, 2 ≤ ‖z‖ → ∀ n : ℕ, 2 ≤ ‖lineM280Map^[n] z‖ ∧
        (17 : ℝ) ^ n * ‖z‖ ≤ ‖lineM280Map^[n] z‖ := by
      intro z hz n
      induction n with
      | zero => exact ⟨hz, by simp⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h1 := hstep (lineM280Map^[n] z) ih.1
        have h2 : (17 : ℝ) ^ (n + 1) * ‖z‖ ≤ ‖lineM280Map (lineM280Map^[n] z)‖ := by
          calc (17 : ℝ) ^ (n + 1) * ‖z‖ = 17 * ((17 : ℝ) ^ n * ‖z‖) := by ring
            _ ≤ 17 * ‖lineM280Map^[n] z‖ := by gcongr; exact ih.2
            _ ≤ ‖lineM280Map (lineM280Map^[n] z)‖ := h1
        exact ⟨by linarith [ih.1], h2⟩
    intro z hz
    refine ⟨hstep z hz, Filter.tendsto_atTop_mono (fun n ↦ (hiter z hz n).2) ?_⟩
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (17 : ℝ) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact Filter.Tendsto.atTop_mul_const (by linarith) hpow

end

end Papers.arxiv_2003_01528
