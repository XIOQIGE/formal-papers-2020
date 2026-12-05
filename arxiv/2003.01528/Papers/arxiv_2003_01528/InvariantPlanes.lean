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

public import Papers.arxiv_2003_01528.InvariantLines
public import Papers.arxiv_2003_01528.LineOrbits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Invariant Planes $\mathcal{L}^2_{56}$ and $\mathcal{L}^2_{105}$ and $\mathcal{L}^3_{105}$

Formalizes Section 6 (Figures 5–6, `basinsCol.tex:65-143`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under
standard Lean axioms.

## Main declarations

- `paramPlane56`, `plane56Poly`, `g4MapX_paramPlane56`, `plane56_symm_and_lines`,
  `plane56_symmetry_lines_eq_line168`: $\mathcal{S}_3$-equivariant restriction of $g_4$ to
  $\mathcal{L}^2_{56}$, fixed point $[3,3,3,3,3,-5,-5,-5]$, three $8$-points, real-slice
  invariance, and identification of its three reflective symmetry lines with copies of
  $\mathcal{L}^1_{168}$.
- `spaceL3_105`, `finrank_spaceL3_105`, `g4MapX_mapsTo_plane105_of_spaceL3_105`, `pointAlt8`,
  `pairedL3Space`, `card_orbit_spaceL3_105_through_pointAlt8`: $3$-space $\mathcal{L}^3_{105}$
  blow-down onto $\mathcal{L}^2_{105}$ and the $24$ copies containing $[1,-1,1,-1,1,-1,1,-1]$.
- `paramPlane105`, `plane105HomMap`, `g4MapX_paramPlane105`, `plane105_dynamics`,
  `plane105_blowup_axes`, `card_orbit_plane105_through_point28q`: $\mathcal{S}_4$-symmetric
  cubic restriction on $\mathcal{L}^2_{105}$, $3$-points and $28$-points, quadrant invariance,
  directional blow-up of $[1,0,0],[0,1,0],[0,0,1]$ onto the coordinate axes, and verification that
  each $q^{28}_{ij}$ lies on $15$ copies of $\mathcal{L}^2_{105}$.

## Source correspondence

- `basinsCol.tex:65-75` (Figure 5): `paramPlane56`–`plane56_symmetry_lines_eq_line168`.
- `basinsCol.tex:77-143` (Figure 6): `spaceL3_105`–`card_orbit_plane105_through_point28q`.
-/

namespace Papers.arxiv_2003_01528

public section

/-! ### 1. Plane $\mathcal{L}^2_{56} \cap \mathcal{R}$ (`basinsCol.tex:65-75`) -/

/-- Homogeneous parametrization $(a, b, c) \mapsto (a+b+c, \dots, a+b+c, -5a, -5b, -5c)$ of
$\mathcal{L}^2_{56}$. -/
def paramPlane56 (a b c : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (a + b + c) (a + b + c) (a + b + c) (a + b + c) (a + b + c) (-5 * a) (-5 * b) (-5 * c),
    by rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩

theorem paramPlane56_def :
    paramPlane56 = fun a b c ↦
      ⟨vec8 (a + b + c) (a + b + c) (a + b + c) (a + b + c) (a + b + c)
          (-5 * a) (-5 * b) (-5 * c), by
        rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩ := by
  unfold paramPlane56; rfl

@[simp]
theorem paramPlane56_coe_apply (a b c : ℂ) (i : Fin 8) :
    (paramPlane56 a b c).1 i =
      vec8 (a + b + c) (a + b + c) (a + b + c) (a + b + c) (a + b + c)
        (-5 * a) (-5 * b) (-5 * c) i := by
  unfold paramPlane56; rfl

theorem paramPlane56_mem_hyperplanes (a b c : ℂ) :
    paramPlane56 a b c ∈ plane56 := by
  simp [mem_plane56_iff]

/-- Quartic homogeneous polynomial governing $g_4$ on $\mathcal{L}^2_{56}$. -/
def plane56Poly (a b c : ℂ) : ℂ :=
  5193 * a ^ 4 - 218 * a ^ 3 * (b + c) - 637 * a ^ 2 * (b ^ 2 + c ^ 2) - 224 * a ^ 2 * b * c -
    98 * a * (b ^ 3 + c ^ 3) + 56 * a * b * c * (b + c) - 747 * (b ^ 4 + c ^ 4) +
    62 * b * c * (b ^ 2 + c ^ 2) + 243 * b ^ 2 * c ^ 2

theorem plane56Poly_def :
    plane56Poly = fun a b c ↦
      5193 * a ^ 4 - 218 * a ^ 3 * (b + c) - 637 * a ^ 2 * (b ^ 2 + c ^ 2) -
        224 * a ^ 2 * b * c - 98 * a * (b ^ 3 + c ^ 3) + 56 * a * b * c * (b + c) -
        747 * (b ^ 4 + c ^ 4) + 62 * b * c * (b ^ 2 + c ^ 2) + 243 * b ^ 2 * c ^ 2 := by
  unfold plane56Poly; rfl

@[simp]
theorem plane56Poly_apply (a b c : ℂ) :
    plane56Poly a b c =
      5193 * a ^ 4 - 218 * a ^ 3 * (b + c) - 637 * a ^ 2 * (b ^ 2 + c ^ 2) -
        224 * a ^ 2 * b * c - 98 * a * (b ^ 3 + c ^ 3) + 56 * a * b * c * (b + c) -
        747 * (b ^ 4 + c ^ 4) + 62 * b * c * (b ^ 2 + c ^ 2) + 243 * b ^ 2 * c ^ 2 := by
  unfold plane56Poly; rfl

/-- Explicit restriction of $g_4$ to $\mathcal{L}^2_{56}$ (`basinsCol.tex:65-75`). -/
theorem g4MapX_paramPlane56 (a b c : ℂ) :
    g4MapX (paramPlane56 a b c).1 =
      (12 : ℂ) • (paramPlane56 (plane56Poly a b c) (plane56Poly b c a) (plane56Poly c a b)).1 := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, paramPlane56_coe_apply,
      plane56Poly_apply, vec8_def] <;>
    ring

/-- $\mathcal{S}_3$-equivariance, real-slice invariance, fixed point $[3,3,3,3,3,-5,-5,-5]$, and
three $8$-points on $\mathcal{L}^2_{56} \cap \mathcal{R}$ (`basinsCol.tex:65-75`). -/
theorem plane56_symm_and_lines :
    (paramPlane56 1 1 1).1 = vec8 3 3 3 3 3 (-5) (-5) (-5) ∧
    g4MapX (paramPlane56 1 1 1).1 = (24576 : ℂ) • (paramPlane56 1 1 1).1 ∧
    paramPlane56 7 (-1) (-1) = (5 : ℂ) • point8 5 ∧
    paramPlane56 (-1) 7 (-1) = (5 : ℂ) • point8 6 ∧
    paramPlane56 (-1) (-1) 7 = (5 : ℂ) • point8 7 ∧
    paramPlane56 (-1) 3 3 = (5 : ℂ) • point28q 6 7 ∧
    (∀ a b c : ℂ,
      g4MapX (paramPlane56 a c b).1 =
        permAct8 (Equiv.swap (6 : Fin 8) 7) (g4MapX (paramPlane56 a b c).1)) ∧
    (∀ a b : ℂ,
      g4MapX (paramPlane56 a b b).1 =
        (12 : ℂ) • (paramPlane56 (plane56Poly a b b) (plane56Poly b a b)
          (plane56Poly b a b)).1) ∧
    (∀ a b c : ℝ,
      star ∘ g4MapX (paramPlane56 a b c).1 = g4MapX (paramPlane56 a b c).1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp <;> norm_num
  · rw [g4MapX_paramPlane56]; ext i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · intro a b c
    have hsw : (paramPlane56 a c b).1 =
        permAct8 (Equiv.swap (6 : Fin 8) 7) (paramPlane56 a b c).1 := by
      ext i
      rw [permAct8_apply]
      have hsym : (Equiv.swap (6 : Fin 8) 7)⁻¹ = Equiv.swap (6 : Fin 8) 7 := Equiv.symm_swap _ _
      rw [hsym]
      fin_cases i <;> simp [Equiv.swap_apply_def] <;> ring
    rw [hsw, g4MapX_permAct8]
  · intro a b
    rw [g4MapX_paramPlane56]
    have hbc : plane56Poly b b a = plane56Poly b a b := by simp only [plane56Poly_apply]; ring
    rw [hbc]
  · intro a b c
    refine g4MapX_real_invariant ?_
    have h5 : (starRingEnd ℂ) (5 : ℂ) = 5 := by
      rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    ext i; fin_cases i <;> simp [h5]

private def mkPerm8 (f inv : Fin 8 → Fin 8) (hl : ∀ i : Fin 8, inv (f i) = i)
    (hr : ∀ i : Fin 8, f (inv i) = i) : Equiv.Perm (Fin 8) where
  toFun := f
  invFun := inv
  left_inv := hl
  right_inv := hr

private lemma map_permHyperplaneAct8_line168 (σ : Equiv.Perm (Fin 8)) :
    Submodule.map (permHyperplaneAct8 σ) line168 =
      hyperplane28 (σ 0) (σ 1) ⊓ hyperplane28 (σ 2) (σ 3) ⊓
        hyperplane28 (σ 2) (σ 4) ⊓ hyperplane28 (σ 2) (σ 5) ⊓ hyperplane28 (σ 2) (σ 6) := by
  ext x
  simp only [Submodule.mem_map, mem_line168_iff, Submodule.mem_inf, mem_hyperplane28_iff]
  constructor
  · rintro ⟨y, ⟨h01, h23, h24, h25, h26⟩, rfl⟩
    simp only [permHyperplaneAct8_coe_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact ⟨⟨⟨⟨h01, h23⟩, h24⟩, h25⟩, h26⟩
  · rintro ⟨⟨⟨⟨h01, h23⟩, h24⟩, h25⟩, h26⟩
    refine ⟨permHyperplaneAct8 σ⁻¹ x, ?_, ?_⟩
    · simp only [permHyperplaneAct8_coe_apply, inv_inv]
      exact ⟨h01, h23, h24, h25, h26⟩
    · apply traceZeroHyperplane8_ext; intro i; simp [permHyperplaneAct8_coe_apply]

/-- The three lines of reflective symmetry on $\mathcal{L}^2_{56}$ (`{a = b}`, `{a = c}`,
`{b = c}`) are exact $\mathcal{S}_8$-images of $\mathcal{L}^1_{168}$ passing through the common
fixed point $[3,3,3,3,3,-5,-5,-5]$ (`homLine168 1 (-2)`) (`basinsCol.tex:67-75`). -/
theorem plane56_symmetry_lines_eq_line168 :
    ∃ σ_ab σ_ac σ_bc : Equiv.Perm (Fin 8),
      Submodule.map (permHyperplaneAct8 σ_ab) line168 = plane56 ⊓ hyperplane28 5 6 ∧
      Submodule.map (permHyperplaneAct8 σ_ac) line168 = plane56 ⊓ hyperplane28 5 7 ∧
      Submodule.map (permHyperplaneAct8 σ_bc) line168 = plane56 ⊓ hyperplane28 6 7 ∧
      (∀ u v : ℂ,
        permHyperplaneAct8 σ_ab (homLine168 u v) =
          paramPlane56 (-(u + 3 * v) / 5) (-(u + 3 * v) / 5) ((7 * u + v) / 5) ∧
        permHyperplaneAct8 σ_ac (homLine168 u v) =
          paramPlane56 (-(u + 3 * v) / 5) ((7 * u + v) / 5) (-(u + 3 * v) / 5) ∧
        permHyperplaneAct8 σ_bc (homLine168 u v) =
          paramPlane56 ((7 * u + v) / 5) (-(u + 3 * v) / 5) (-(u + 3 * v) / 5)) ∧
      ((homLine168 1 (-2)).1 = vec8 (-5) (-5) 3 3 3 3 3 (-5) ∧
        permHyperplaneAct8 σ_ab (homLine168 1 (-2)) = paramPlane56 1 1 1 ∧
        permHyperplaneAct8 σ_ac (homLine168 1 (-2)) = paramPlane56 1 1 1 ∧
        permHyperplaneAct8 σ_bc (homLine168 1 (-2)) = paramPlane56 1 1 1) := by
  let σ_ab := mkPerm8 ![5, 6, 0, 1, 2, 3, 4, 7] ![2, 3, 4, 5, 6, 0, 1, 7] (by decide) (by decide)
  let σ_ac := mkPerm8 ![5, 7, 0, 1, 2, 3, 4, 6] ![2, 3, 4, 5, 6, 0, 7, 1] (by decide) (by decide)
  let σ_bc := mkPerm8 ![6, 7, 0, 1, 2, 3, 4, 5] ![2, 3, 4, 5, 6, 7, 0, 1] (by decide) (by decide)
  refine ⟨σ_ab, σ_ac, σ_bc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_permHyperplaneAct8_line168]; ext x
    simp only [Submodule.mem_inf, mem_hyperplane28_iff, mem_plane56_iff, σ_ab, mkPerm8]
    dsimp; tauto
  · rw [map_permHyperplaneAct8_line168]; ext x
    simp only [Submodule.mem_inf, mem_hyperplane28_iff, mem_plane56_iff, σ_ac, mkPerm8]
    dsimp; tauto
  · rw [map_permHyperplaneAct8_line168]; ext x
    simp only [Submodule.mem_inf, mem_hyperplane28_iff, mem_plane56_iff, σ_bc, mkPerm8]
    dsimp; tauto
  · intro u v
    refine ⟨?_, ?_, ?_⟩ <;>
      · apply traceZeroHyperplane8_ext; intro i
        fin_cases i <;>
          simp [σ_ab, σ_ac, σ_bc, mkPerm8, permHyperplaneAct8_coe_apply] <;> ring
  · refine ⟨by ext i; fin_cases i <;> simp <;> norm_num, ?_, ?_, ?_⟩ <;>
      · apply traceZeroHyperplane8_ext; intro i
        fin_cases i <;>
          simp [σ_ab, σ_ac, σ_bc, mkPerm8, permHyperplaneAct8_coe_apply] <;> norm_num

/-! ### 2. Plane $\mathcal{L}^2_{105}$ and $\mathcal{L}^3_{105}$ blow-down
(`basinsCol.tex:77-143`) -/

/-- Representative $3$-space $\mathcal{L}^3_{105} = \{x_0 = -x_1\} \cap \{x_2 = -x_3\} \cap
\{x_4 = -x_5\} \cap \{x_6 = -x_7\} \subset \mathcal{H}_x$ (`basinsCol.tex:80-88`). -/
def spaceL3_105 : Submodule ℂ traceZeroHyperplane8 where
  carrier := {x | x.1 0 = -x.1 1 ∧ x.1 2 = -x.1 3 ∧ x.1 4 = -x.1 5 ∧ x.1 6 = -x.1 7}
  add_mem' {x y} hx hy := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Submodule.coe_add, Pi.add_apply]
    · rw [hx.1, hy.1]; ring
    · rw [hx.2.1, hy.2.1]; ring
    · rw [hx.2.2.1, hy.2.2.1]; ring
    · rw [hx.2.2.2, hy.2.2.2]; ring
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    · rw [hx.1]; ring
    · rw [hx.2.1]; ring
    · rw [hx.2.2.1]; ring
    · rw [hx.2.2.2]; ring

theorem mem_spaceL3_105_iff (x : traceZeroHyperplane8) :
    x ∈ spaceL3_105 ↔ x.1 0 = -x.1 1 ∧ x.1 2 = -x.1 3 ∧ x.1 4 = -x.1 5 ∧ x.1 6 = -x.1 7 := by
  unfold spaceL3_105; rfl

/-- $\mathcal{L}^3_{105}$ has complex vector-space dimension $4$ (projectively $\mathbf{CP}^3$,
`basinsCol.tex:79`). -/
theorem finrank_spaceL3_105 : Module.finrank ℂ spaceL3_105 = 4 := by
  let toC : spaceL3_105 →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun x ↦ ![x.1.1 0, x.1.1 2, x.1.1 4, x.1.1 6]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl }
  let fromC : (Fin 4 → ℂ) →ₗ[ℂ] spaceL3_105 :=
    { toFun := fun u ↦
        ⟨⟨vec8 (u 0) (-u 0) (u 1) (-u 1) (u 2) (-u 2) (u 3) (-u 3), by
            rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩,
          by simp [mem_spaceL3_105_iff]⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext; apply traceZeroHyperplane8_ext; intro i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by
        apply Subtype.ext; apply traceZeroHyperplane8_ext; intro i
        fin_cases i <;> simp }
  have h1 : ∀ u, toC (fromC u) = u := fun u ↦ by ext k; fin_cases k <;> rfl
  have h2 : ∀ x : spaceL3_105, fromC (toC x) = x := fun ⟨x, hx⟩ ↦ by
    rcases (mem_spaceL3_105_iff x).mp hx with ⟨h01, h23, h45, h67⟩
    apply Subtype.ext; apply traceZeroHyperplane8_ext; intro i
    fin_cases i <;> simp [toC, fromC, h01, h23, h45, h67]
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap toC fromC (LinearMap.ext h1)
    (LinearMap.ext h2)), Module.finrank_pi]
  simp

/-- Under $g_4$, $\mathcal{L}^3_{105}$ blows down to $\mathcal{L}^2_{105}$ (`basinsCol.tex:89`). -/
theorem g4MapX_mapsTo_plane105_of_spaceL3_105 {x : traceZeroHyperplane8} (hx : x ∈ spaceL3_105) :
    (⟨g4MapX x.1, g4MapX_mem_traceZeroHyperplane8 x.1⟩ : traceZeroHyperplane8) ∈ plane105 := by
  rcases (mem_spaceL3_105_iff x).mp hx with ⟨h01, h23, h45, h67⟩
  have hF3 : powerSum8 3 x.1 = 0 := by
    rw [powerSum8_apply, Fin.sum_univ_eight, h01, h23, h45, h67]; ring
  have hpair : ∀ i j : Fin 8, x.1 i = -x.1 j → g4MapX x.1 i = g4MapX x.1 j := by
    intro i j hij
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, hF3, hij]
    ring
  rw [mem_plane105_iff]
  exact ⟨hpair 0 1 h01, hpair 2 3 h23, hpair 4 5 h45, hpair 6 7 h67⟩

/-- The alternating point $[1, -1, 1, -1, 1, -1, 1, -1] \in \mathcal{H}_x$
(`basinsCol.tex:90-94`). -/
def pointAlt8 : traceZeroHyperplane8 :=
  ⟨vec8 1 (-1) 1 (-1) 1 (-1) 1 (-1), by
    rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; norm_num⟩

theorem pointAlt8_def :
    pointAlt8 = ⟨vec8 1 (-1) 1 (-1) 1 (-1) 1 (-1), by
      rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; norm_num⟩ := by
  unfold pointAlt8; rfl

@[simp]
theorem pointAlt8_coe_apply (i : Fin 8) :
    pointAlt8.1 i = vec8 1 (-1) 1 (-1) 1 (-1) 1 (-1) i := by
  unfold pointAlt8; rfl

private def evenIdx4 : Fin 4 → Fin 8 := ![0, 2, 4, 6]
private def oddIdx4 : Fin 4 → Fin 8 := ![1, 3, 5, 7]

private lemma evenIdx4_inj : Function.Injective evenIdx4 := by decide
private lemma oddIdx4_inj : Function.Injective oddIdx4 := by decide
private lemma evenIdx4_ne_oddIdx4 : ∀ a b : Fin 4, evenIdx4 a ≠ oddIdx4 b := by decide

/-- The $24$ copies of $\mathcal{L}^3_{105}$ indexed by $\pi \in \mathcal{S}_4$ pairing
even indices $\{0, 2, 4, 6\}$ with odd indices $\{1, 3, 5, 7\}$. -/
def pairedL3Space (π : Equiv.Perm (Fin 4)) : Submodule ℂ traceZeroHyperplane8 :=
  ⨅ k : Fin 4,
    { carrier := {x | x.1 ((![0, 2, 4, 6] : Fin 4 → Fin 8) k) =
        -x.1 ((![1, 3, 5, 7] : Fin 4 → Fin 8) (π k))}
      add_mem' := fun {x y} hx hy ↦ by
        change x.1 _ + y.1 _ = -(x.1 _ + y.1 _); rw [hx, hy]; ring
      zero_mem' := by simp
      smul_mem' := fun c {x} hx ↦ by
        change c * x.1 _ = -(c * x.1 _); rw [hx]; ring }

theorem mem_pairedL3Space_iff (π : Equiv.Perm (Fin 4)) (x : traceZeroHyperplane8) :
    x ∈ pairedL3Space π ↔
      ∀ k : Fin 4,
        x.1 ((![0, 2, 4, 6] : Fin 4 → Fin 8) k) =
          -x.1 ((![1, 3, 5, 7] : Fin 4 → Fin 8) (π k)) := by
  unfold pairedL3Space; simp

private def permOfPaired (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) where
  toFun i :=
    match i with
    | 0 => 0 | 2 => 2 | 4 => 4 | 6 => 6
    | 1 => oddIdx4 (π 0) | 3 => oddIdx4 (π 1)
    | 5 => oddIdx4 (π 2) | 7 => oddIdx4 (π 3)
  invFun i :=
    match i with
    | 0 => 0 | 2 => 2 | 4 => 4 | 6 => 6
    | 1 => oddIdx4 (π.symm 0) | 3 => oddIdx4 (π.symm 1)
    | 5 => oddIdx4 (π.symm 2) | 7 => oddIdx4 (π.symm 3)
  left_inv i := by
    fin_cases i
    · rfl
    · have h := π.symm_apply_apply 0; generalize π 0 = q at h ⊢; fin_cases q <;> simp_all [oddIdx4]
    · rfl
    · have h := π.symm_apply_apply 1; generalize π 1 = q at h ⊢; fin_cases q <;> simp_all [oddIdx4]
    · rfl
    · have h := π.symm_apply_apply 2; generalize π 2 = q at h ⊢; fin_cases q <;> simp_all [oddIdx4]
    · rfl
    · have h := π.symm_apply_apply 3; generalize π 3 = q at h ⊢; fin_cases q <;> simp_all [oddIdx4]
  right_inv i := by
    fin_cases i
    · rfl
    · have h := π.apply_symm_apply 0; generalize π.symm 0 = q at h ⊢
      fin_cases q <;> simp_all [oddIdx4]
    · rfl
    · have h := π.apply_symm_apply 1; generalize π.symm 1 = q at h ⊢
      fin_cases q <;> simp_all [oddIdx4]
    · rfl
    · have h := π.apply_symm_apply 2; generalize π.symm 2 = q at h ⊢
      fin_cases q <;> simp_all [oddIdx4]
    · rfl
    · have h := π.apply_symm_apply 3; generalize π.symm 3 = q at h ⊢
      fin_cases q <;> simp_all [oddIdx4]

private lemma pairedL3Space_eq_map (π : Equiv.Perm (Fin 4)) :
    pairedL3Space π = Submodule.map (permHyperplaneAct8 (permOfPaired π)) spaceL3_105 := by
  ext x
  simp only [mem_pairedL3Space_iff, Submodule.mem_map, mem_spaceL3_105_iff]
  constructor
  · intro hx
    refine ⟨permHyperplaneAct8 (permOfPaired π)⁻¹ x, ?_, ?_⟩
    · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_fin_one] at h0 h1 h2 h3
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [permHyperplaneAct8_coe_apply, inv_inv] <;>
        dsimp [permOfPaired] <;>
        first | exact h0 | exact h1 | exact h2 | exact h3
    · apply traceZeroHyperplane8_ext; intro i
      simp [permHyperplaneAct8_coe_apply]
  · rintro ⟨y, ⟨h01, h23, h45, h67⟩, rfl⟩ k
    have hinv : ∀ m : Fin 8, (permOfPaired π)⁻¹ (permOfPaired π m) = m :=
      (permOfPaired π).symm_apply_apply
    fin_cases k
    · change (permHyperplaneAct8 (permOfPaired π) y).1 0 =
        -(permHyperplaneAct8 (permOfPaired π) y).1 (oddIdx4 (π 0))
      simp only [permHyperplaneAct8_coe_apply]
      rw [show (0 : Fin 8) = permOfPaired π 0 from rfl,
        show oddIdx4 (π 0) = permOfPaired π 1 from rfl, hinv 0, hinv 1]
      exact h01
    · change (permHyperplaneAct8 (permOfPaired π) y).1 2 =
        -(permHyperplaneAct8 (permOfPaired π) y).1 (oddIdx4 (π 1))
      simp only [permHyperplaneAct8_coe_apply]
      rw [show (2 : Fin 8) = permOfPaired π 2 from rfl,
        show oddIdx4 (π 1) = permOfPaired π 3 from rfl, hinv 2, hinv 3]
      exact h23
    · change (permHyperplaneAct8 (permOfPaired π) y).1 4 =
        -(permHyperplaneAct8 (permOfPaired π) y).1 (oddIdx4 (π 2))
      simp only [permHyperplaneAct8_coe_apply]
      rw [show (4 : Fin 8) = permOfPaired π 4 from rfl,
        show oddIdx4 (π 2) = permOfPaired π 5 from rfl, hinv 4, hinv 5]
      exact h45
    · change (permHyperplaneAct8 (permOfPaired π) y).1 6 =
        -(permHyperplaneAct8 (permOfPaired π) y).1 (oddIdx4 (π 3))
      simp only [permHyperplaneAct8_coe_apply]
      rw [show (6 : Fin 8) = permOfPaired π 6 from rfl,
        show oddIdx4 (π 3) = permOfPaired π 7 from rfl, hinv 6, hinv 7]
      exact h67

/-- Vanishing of $g_4$ at $[1, -1, 1, -1, 1, -1, 1, -1]$ and membership in $24$ distinct
$\mathcal{S}_8$-images of $\mathcal{L}^3_{105}$ (`basinsCol.tex:90-94`). -/
theorem card_orbit_spaceL3_105_through_pointAlt8 :
    g4MapX pointAlt8.1 = 0 ∧
    Function.Injective pairedL3Space ∧
    (∀ π : Equiv.Perm (Fin 4),
      pointAlt8 ∈ pairedL3Space π ∧
      ∃ σ : Equiv.Perm (Fin 8),
        pairedL3Space π = Submodule.map (permHyperplaneAct8 σ) spaceL3_105) ∧
    (∀ σ : Equiv.Perm (Fin 8),
      pointAlt8 ∈ Submodule.map (permHyperplaneAct8 σ) spaceL3_105 →
      ∃ π : Equiv.Perm (Fin 4),
        Submodule.map (permHyperplaneAct8 σ) spaceL3_105 = pairedL3Space π) ∧
    Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · ext i
    fin_cases i <;>
      simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, pointAlt8_coe_apply,
        vec8_def, Pi.zero_apply] <;>
      norm_num
  · intro π₁ π₂ heq
    ext k
    by_contra hne
    have hne' : π₁ k ≠ π₂ k := fun h ↦ hne (congr_arg Fin.val h)
    let x : traceZeroHyperplane8 :=
      ⟨fun i ↦ if i = evenIdx4 k then 1 else if i = oddIdx4 (π₁ k) then -1 else 0, by
        rw [mem_traceZeroHyperplane8_iff]
        have hsplit : ∀ i : Fin 8,
            (if i = evenIdx4 k then (1 : ℂ) else if i = oddIdx4 (π₁ k) then -1 else 0) =
            (if i = evenIdx4 k then 1 else 0) - (if i = oddIdx4 (π₁ k) then 1 else 0) := by
          intro i
          by_cases hi : i = evenIdx4 k
          · subst hi; simp [evenIdx4_ne_oddIdx4]
          · by_cases hi' : i = oddIdx4 (π₁ k)
            · subst hi'; simp [hi]
            · simp [hi, hi']
        simp_rw [hsplit]
        simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']⟩
    have hx1 : x ∈ pairedL3Space π₁ := by
      rw [mem_pairedL3Space_iff]
      intro j
      change x.1 (evenIdx4 j) = -x.1 (oddIdx4 (π₁ j))
      by_cases hjk : j = k
      · subst hjk
        simp [x, (evenIdx4_ne_oddIdx4 _ _).symm]
      · have h1 : evenIdx4 j ≠ evenIdx4 k := evenIdx4_inj.ne hjk
        have h2 : evenIdx4 j ≠ oddIdx4 (π₁ k) := evenIdx4_ne_oddIdx4 j (π₁ k)
        have h3 : oddIdx4 (π₁ j) ≠ evenIdx4 k := (evenIdx4_ne_oddIdx4 k (π₁ j)).symm
        have h4 : oddIdx4 (π₁ j) ≠ oddIdx4 (π₁ k) := oddIdx4_inj.ne (π₁.injective.ne hjk)
        simp [x, h1, h2, h3, h4]
    have hx2 : x ∈ pairedL3Space π₂ := heq ▸ hx1
    have hxk := (mem_pairedL3Space_iff π₂ x).mp hx2 k
    change x.1 (evenIdx4 k) = -x.1 (oddIdx4 (π₂ k)) at hxk
    have h3 : oddIdx4 (π₂ k) ≠ evenIdx4 k := (evenIdx4_ne_oddIdx4 k (π₂ k)).symm
    have h4 : oddIdx4 (π₂ k) ≠ oddIdx4 (π₁ k) := oddIdx4_inj.ne hne'.symm
    simp [x, h3, h4] at hxk
  · intro π
    refine ⟨?_, permOfPaired π, pairedL3Space_eq_map π⟩
    rw [mem_pairedL3Space_iff]
    intro k
    change pointAlt8.1 (evenIdx4 k) = -pointAlt8.1 (oddIdx4 (π k))
    have he : ∀ j : Fin 4, pointAlt8.1 (evenIdx4 j) = 1 := fun j ↦ by
      fin_cases j <;> simp [evenIdx4]
    have ho : ∀ j : Fin 4, pointAlt8.1 (oddIdx4 j) = -1 := fun j ↦ by
      fin_cases j <;> simp [oddIdx4]
    rw [he k, ho (π k)]; norm_num
  · intro σ hmem
    rw [Submodule.mem_map] at hmem
    rcases hmem with ⟨y, hy, hyσ⟩
    have hy' : permHyperplaneAct8 σ⁻¹ pointAlt8 = y := by
      rw [← hyσ]; apply traceZeroHyperplane8_ext; intro i; simp [permHyperplaneAct8_coe_apply]
    rcases (mem_spaceL3_105_iff y).mp hy with ⟨h01, h23, h45, h67⟩
    rw [← hy'] at h01 h23 h45 h67
    simp only [permHyperplaneAct8_coe_apply, inv_inv] at h01 h23 h45 h67
    have hpoint_one : ∀ a : Fin 8, pointAlt8.1 a = 1 → ∃ e : Fin 4, a = evenIdx4 e := fun a ha ↦ by
      fin_cases a <;> simp at ha <;> norm_num at ha
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hpoint_neg : ∀ a : Fin 8, pointAlt8.1 a = -1 → ∃ o : Fin 4, a = oddIdx4 o := fun a ha ↦ by
      fin_cases a <;> simp at ha <;> norm_num at ha
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hpoint_val : ∀ a : Fin 8, pointAlt8.1 a = 1 ∨ pointAlt8.1 a = -1 := fun a ↦ by
      fin_cases a <;> simp
    have hsplit : ∀ m : Fin 4, ∃ e o : Fin 4,
        (σ (evenIdx4 m) = evenIdx4 e ∧ σ (oddIdx4 m) = oddIdx4 o) ∨
        (σ (evenIdx4 m) = oddIdx4 o ∧ σ (oddIdx4 m) = evenIdx4 e) := by
      intro m
      have hpair : pointAlt8.1 (σ (evenIdx4 m)) = -pointAlt8.1 (σ (oddIdx4 m)) := by
        fin_cases m <;> dsimp [evenIdx4, oddIdx4] <;> assumption
      rcases hpoint_val (σ (evenIdx4 m)) with ha1 | ha1
      · obtain ⟨e, he⟩ := hpoint_one _ ha1
        have hb1 : pointAlt8.1 (σ (oddIdx4 m)) = -1 := by
          rw [← neg_neg (pointAlt8.1 (σ (oddIdx4 m))), ← hpair, ha1]
        obtain ⟨o, ho⟩ := hpoint_neg _ hb1
        exact ⟨e, o, Or.inl ⟨he, ho⟩⟩
      · obtain ⟨o, ho⟩ := hpoint_neg _ ha1
        have hb1 : pointAlt8.1 (σ (oddIdx4 m)) = 1 := by
          rw [← neg_neg (pointAlt8.1 (σ (oddIdx4 m))), ← hpair, ha1, neg_neg]
        obtain ⟨e, he⟩ := hpoint_one _ hb1
        exact ⟨e, o, Or.inr ⟨ho, he⟩⟩
    choose ef of_ hef using hsplit
    have heinj : Function.Injective ef := by
      intro m1 m2 hem
      have h1 : evenIdx4 (ef m1) = evenIdx4 (ef m2) := congr_arg evenIdx4 hem
      have h2 : (evenIdx4 (ef m1) = σ (evenIdx4 m1) ∨ evenIdx4 (ef m1) = σ (oddIdx4 m1)) ∧
          (evenIdx4 (ef m2) = σ (evenIdx4 m2) ∨ evenIdx4 (ef m2) = σ (oddIdx4 m2)) :=
        ⟨(hef m1).elim (fun h ↦ Or.inl h.1.symm) (fun h ↦ Or.inr h.2.symm),
         (hef m2).elim (fun h ↦ Or.inl h.1.symm) (fun h ↦ Or.inr h.2.symm)⟩
      rcases h2 with ⟨h2a, h2b⟩
      rcases h2a with h2a | h2a <;> rcases h2b with h2b | h2b
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [evenIdx4] at h3 ⊢
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [evenIdx4, oddIdx4] at h3
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [evenIdx4, oddIdx4] at h3
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [oddIdx4] at h3 ⊢
    have hoinj : Function.Injective of_ := by
      intro m1 m2 hom
      have h1 : oddIdx4 (of_ m1) = oddIdx4 (of_ m2) := congr_arg oddIdx4 hom
      have h2 : (oddIdx4 (of_ m1) = σ (oddIdx4 m1) ∨ oddIdx4 (of_ m1) = σ (evenIdx4 m1)) ∧
          (oddIdx4 (of_ m2) = σ (oddIdx4 m2) ∨ oddIdx4 (of_ m2) = σ (evenIdx4 m2)) :=
        ⟨(hef m1).elim (fun h ↦ Or.inl h.2.symm) (fun h ↦ Or.inr h.1.symm),
         (hef m2).elim (fun h ↦ Or.inl h.2.symm) (fun h ↦ Or.inr h.1.symm)⟩
      rcases h2 with ⟨h2a, h2b⟩
      rcases h2a with h2a | h2a <;> rcases h2b with h2b | h2b
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [oddIdx4] at h3 ⊢
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [evenIdx4, oddIdx4] at h3
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [evenIdx4, oddIdx4] at h3
      · have h3 := σ.injective (h2a.symm.trans (h1.trans h2b))
        fin_cases m1 <;> fin_cases m2 <;> simp [evenIdx4] at h3 ⊢
    let ePerm : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective ef ((Fintype.bijective_iff_injective_and_card ef).mpr ⟨heinj, rfl⟩)
    let oPerm : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective of_ ((Fintype.bijective_iff_injective_and_card of_).mpr ⟨hoinj, rfl⟩)
    let π : Equiv.Perm (Fin 4) := ePerm.symm.trans oPerm
    refine ⟨π, ?_⟩
    ext x
    simp only [Submodule.mem_map, mem_spaceL3_105_iff, mem_pairedL3Space_iff]
    constructor
    · rintro ⟨z, ⟨z01, z23, z45, z67⟩, rfl⟩ k
      have hzm_all : ∀ j : Fin 4, z.1 (evenIdx4 j) = -z.1 (oddIdx4 j) := fun j ↦ by
        fin_cases j <;> dsimp [evenIdx4, oddIdx4] <;> assumption
      let m := ePerm.symm k
      have hef_m : ef m = k := ePerm.apply_symm_apply k
      have hof_m : of_ m = π k := rfl
      have hzm : z.1 (evenIdx4 m) = -z.1 (oddIdx4 m) := hzm_all m
      rcases hef m with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · simp only [permHyperplaneAct8_coe_apply, Equiv.Perm.inv_def]
        change z.1 (σ.symm (evenIdx4 k)) = -z.1 (σ.symm (oddIdx4 (π k)))
        rw [← hof_m, ← hef_m, ← hL, ← hR, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hzm]
      · simp only [permHyperplaneAct8_coe_apply, Equiv.Perm.inv_def]
        change z.1 (σ.symm (evenIdx4 k)) = -z.1 (σ.symm (oddIdx4 (π k)))
        rw [← hof_m, ← hef_m, ← hR, ← hL, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hzm,
          neg_neg]
    · intro hx
      refine ⟨permHyperplaneAct8 σ⁻¹ x, ?_, ?_⟩
      · have hm : ∀ m : Fin 4,
            (permHyperplaneAct8 σ⁻¹ x).1 (evenIdx4 m) =
              -(permHyperplaneAct8 σ⁻¹ x).1 (oddIdx4 m) := by
          intro m
          have hhof : of_ m = π (ef m) := congr_arg oPerm (ePerm.symm_apply_apply m).symm
          have hkm : x.1 (evenIdx4 (ef m)) = -x.1 (oddIdx4 (of_ m)) := by
            simpa [evenIdx4, oddIdx4, ← hhof] using hx (ef m)
          rcases hef m with ⟨hL, hR⟩ | ⟨hL, hR⟩
          · simp only [permHyperplaneAct8_coe_apply, inv_inv]
            rw [hL, hR, hkm]
          · simp only [permHyperplaneAct8_coe_apply, inv_inv]
            rw [hL, hR, hkm, neg_neg]
        exact ⟨hm 0, hm 1, hm 2, hm 3⟩
      · apply traceZeroHyperplane8_ext; intro i; simp [permHyperplaneAct8_coe_apply]

/-- Homogeneous parametrization $[x, y, z] \mapsto [x+y+z, x+y+z, x-y-z, x-y-z, -x-y+z, -x-y+z,
-x+y-z, -x+y-z]$ of $\mathcal{L}^2_{105}$ (`basinsCol.tex:103-104`). -/
def paramPlane105 (x y z : ℂ) : traceZeroHyperplane8 :=
  ⟨vec8 (x + y + z) (x + y + z) (x - y - z) (x - y - z)
      (-x - y + z) (-x - y + z) (-x + y - z) (-x + y - z), by
    rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩

theorem paramPlane105_def :
    paramPlane105 = fun x y z ↦
      ⟨vec8 (x + y + z) (x + y + z) (x - y - z) (x - y - z)
          (-x - y + z) (-x - y + z) (-x + y - z) (-x + y - z), by
        rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight, vec8_def]; dsimp; ring⟩ := by
  unfold paramPlane105; rfl

@[simp]
theorem paramPlane105_coe_apply (x y z : ℂ) (i : Fin 8) :
    (paramPlane105 x y z).1 i =
      vec8 (x + y + z) (x + y + z) (x - y - z) (x - y - z)
        (-x - y + z) (-x - y + z) (-x + y - z) (-x + y - z) i := by
  unfold paramPlane105; rfl

theorem paramPlane105_mem_hyperplanes (x y z : ℂ) :
    paramPlane105 x y z ∈ plane105 := by
  simp [mem_plane105_iff]

/-- Special $3$-point orbit, $28$-point orbit $[\pm 1, \pm 1, 1]$, and intersections of
$\{x=0\}, \{y=0\}, \{z=0\}$ with $\mathcal{L}^3_{105}$ copies (`basinsCol.tex:106-121`). -/
theorem paramPlane105_special_points_and_axes :
    (paramPlane105 1 0 0).1 = vec8 1 1 1 1 (-1) (-1) (-1) (-1) ∧
    (paramPlane105 0 1 0).1 = vec8 1 1 (-1) (-1) (-1) (-1) 1 1 ∧
    (paramPlane105 0 0 1).1 = vec8 1 1 (-1) (-1) 1 1 (-1) (-1) ∧
    paramPlane105 1 1 1 = -point28q 0 1 ∧
    paramPlane105 (-1) 1 1 = point28q 2 3 ∧
    paramPlane105 (-1) (-1) 1 = -point28q 4 5 ∧
    paramPlane105 1 (-1) 1 = point28q 6 7 ∧
    (∀ y z : ℂ, (paramPlane105 0 y z).1 =
      vec8 (y + z) (y + z) (-(y + z)) (-(y + z)) (-y + z) (-y + z) (-(-y + z)) (-(-y + z))) ∧
    (∀ x z : ℂ, (paramPlane105 x 0 z).1 =
      vec8 (x + z) (x + z) (x - z) (x - z) (-(x - z)) (-(x - z)) (-(x + z)) (-(x + z))) ∧
    (∀ x y : ℂ, (paramPlane105 x y 0).1 =
      vec8 (x + y) (x + y) (x - y) (x - y) (-(x + y)) (-(x + y)) (-(x - y)) (-(x - y))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · apply traceZeroHyperplane8_ext; intro i; fin_cases i <;> simp <;> norm_num
  · intro y z; ext i; fin_cases i <;> simp <;> ring
  · intro x z; ext i; fin_cases i <;> simp <;> ring
  · intro x y; ext i; fin_cases i <;> simp <;> ring

/-- Homogeneous cubic map $[x, y, z] \mapsto [yz(4x^2+y^2+z^2), xz(x^2+4y^2+z^2),
xy(x^2+y^2+4z^2)]$ on $\mathcal{L}^2_{105}$ (`basinsCol.tex:125-126`). -/
def plane105HomMap (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.2.1 * p.2.2 * (4 * p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2),
   p.1 * p.2.2 * (p.1 ^ 2 + 4 * p.2.1 ^ 2 + p.2.2 ^ 2),
   p.1 * p.2.1 * (p.1 ^ 2 + p.2.1 ^ 2 + 4 * p.2.2 ^ 2))

theorem plane105HomMap_def :
    plane105HomMap = fun p ↦
      (p.2.1 * p.2.2 * (4 * p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2),
       p.1 * p.2.2 * (p.1 ^ 2 + 4 * p.2.1 ^ 2 + p.2.2 ^ 2),
       p.1 * p.2.1 * (p.1 ^ 2 + p.2.1 ^ 2 + 4 * p.2.2 ^ 2)) := by
  unfold plane105HomMap; rfl

@[simp]
theorem plane105HomMap_apply (x y z : ℂ) :
    plane105HomMap (x, y, z) =
      (y * z * (4 * x ^ 2 + y ^ 2 + z ^ 2),
       x * z * (x ^ 2 + 4 * y ^ 2 + z ^ 2),
       x * y * (x ^ 2 + y ^ 2 + 4 * z ^ 2)) := by
  unfold plane105HomMap; rfl

/-- Exact restriction of $g_4$ to $\mathcal{L}^2_{105}$ (`basinsCol.tex:125-126`). -/
theorem g4MapX_paramPlane105 (x y z : ℂ) :
    g4MapX (paramPlane105 x y z).1 =
      (-1536 : ℂ) •
        (paramPlane105 (plane105HomMap (x, y, z)).1 (plane105HomMap (x, y, z)).2.1
          (plane105HomMap (x, y, z)).2.2).1 := by
  ext i
  fin_cases i <;>
    simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      basicMap8_apply, powerSum8_apply, Fin.sum_univ_eight, paramPlane105_coe_apply,
      plane105HomMap_apply, vec8_def] <;>
    ring

/-- Fixed points $[\pm 1, \pm 1, 1]$, axis blow-downs to $[1,0,0],[0,1,0],[0,0,1]$, blow-ups at
the $3$-points, and total invariance of the four real quadrants on $\mathcal{L}^2_{105} \cap
\mathcal{R}$ (`basinsCol.tex:128-142`). -/
theorem plane105_dynamics :
    g4MapX (paramPlane105 1 1 1).1 = (-9216 : ℂ) • (paramPlane105 1 1 1).1 ∧
    g4MapX (paramPlane105 (-1) 1 1).1 = (9216 : ℂ) • (paramPlane105 (-1) 1 1).1 ∧
    g4MapX (paramPlane105 (-1) (-1) 1).1 = (-9216 : ℂ) • (paramPlane105 (-1) (-1) 1).1 ∧
    g4MapX (paramPlane105 1 (-1) 1).1 = (9216 : ℂ) • (paramPlane105 1 (-1) 1).1 ∧
    g4MapX (paramPlane105 1 0 0).1 = 0 ∧
    g4MapX (paramPlane105 0 1 0).1 = 0 ∧
    g4MapX (paramPlane105 0 0 1).1 = 0 ∧
    (∀ y z : ℂ, g4MapX (paramPlane105 0 y z).1 =
      (-1536 * y * z * (y ^ 2 + z ^ 2)) • (paramPlane105 1 0 0).1) ∧
    (∀ x z : ℂ, g4MapX (paramPlane105 x 0 z).1 =
      (-1536 * x * z * (x ^ 2 + z ^ 2)) • (paramPlane105 0 1 0).1) ∧
    (∀ x y : ℂ, g4MapX (paramPlane105 x y 0).1 =
      (-1536 * x * y * (x ^ 2 + y ^ 2)) • (paramPlane105 0 0 1).1) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      let x' := (4 * x ^ 2 + y ^ 2 + 1) / (x * (x ^ 2 + y ^ 2 + 4))
      let y' := (x ^ 2 + 4 * y ^ 2 + 1) / (y * (x ^ 2 + y ^ 2 + 4))
      (0 < x ↔ 0 < x') ∧ (x < 0 ↔ x' < 0) ∧ (0 < y ↔ 0 < y') ∧ (y < 0 ↔ y' < 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp <;> ring
  · rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp <;> ring
  · rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp <;> ring
  · rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp <;> ring
  · rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp
  · rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp
  · rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp
  · intro y z; rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp <;> ring
  · intro x z; rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp <;> ring
  · intro x y; rw [g4MapX_paramPlane105]; ext i; fin_cases i <;> simp <;> ring
  · intro x y hx hy
    dsimp only
    have hn1 : 0 < 4 * x ^ 2 + y ^ 2 + 1 := by positivity
    have hn2 : 0 < x ^ 2 + 4 * y ^ 2 + 1 := by positivity
    have hd : 0 < x ^ 2 + y ^ 2 + 4 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_pos_iff]
      refine ⟨fun hx0 ↦ Or.inl ⟨hn1, mul_pos hx0 hd⟩, ?_⟩
      rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
      · exact (mul_pos_iff.mp hden).elim And.left fun h ↦ absurd h.2 (not_lt.mpr hd.le)
      · linarith
    · rw [div_neg_iff]
      refine ⟨fun hx0 ↦ Or.inl ⟨hn1, mul_neg_of_neg_of_pos hx0 hd⟩, ?_⟩
      rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
      · exact (mul_neg_iff.mp hden).elim (fun h ↦ absurd h.2 (not_lt.mpr hd.le)) And.left
      · linarith
    · rw [div_pos_iff]
      refine ⟨fun hy0 ↦ Or.inl ⟨hn2, mul_pos hy0 hd⟩, ?_⟩
      rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
      · exact (mul_pos_iff.mp hden).elim And.left fun h ↦ absurd h.2 (not_lt.mpr hd.le)
      · linarith
    · rw [div_neg_iff]
      refine ⟨fun hy0 ↦ Or.inl ⟨hn2, mul_neg_of_neg_of_pos hy0 hd⟩, ?_⟩
      rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
      · exact (mul_neg_iff.mp hden).elim (fun h ↦ absurd h.2 (not_lt.mpr hd.le)) And.left
      · linarith

private lemma hasDerivAt_t2_poly (c3 c2 c1 : ℂ) :
    HasDerivAt (fun t : ℂ ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t) c1 0 := by
  have h3 : HasDerivAt (fun t : ℂ ↦ c3 * t ^ 3) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).pow 3).const_mul c3
  have h2 : HasDerivAt (fun t : ℂ ↦ c2 * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).const_mul c2
  have h1 : HasDerivAt (fun t : ℂ ↦ c1 * t) c1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c1
  convert (h3.add h2).add h1 using 1
  ring

private lemma hasDerivAt_t4_poly (c4 c2 : ℂ) :
    HasDerivAt (fun t : ℂ ↦ c4 * t ^ 4 + c2 * t ^ 2) 0 0 := by
  have h4 : HasDerivAt (fun t : ℂ ↦ c4 * t ^ 4) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).pow 4).const_mul c4
  have h2 : HasDerivAt (fun t : ℂ ↦ c2 * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).const_mul c2
  convert h4.add h2 using 1
  ring

/-- Directional blow-up of the $3$-points $[1, 0, 0]$, $[0, 1, 0]$, $[0, 0, 1]$ onto their
associated axes $\{x = 0\}$, $\{y = 0\}$, $\{z = 0\}$ (`basinsCol.tex:141-142`): along the ray
`(1, t*y, t*z)`, `plane105HomMap` has first-order image `(0, z, y)` (and cyclically for
`(0, 1, 0)` and `(0, 0, 1)`), with corresponding tangent image on $\mathcal{L}^2_{105}$ under
$g_4$. -/
theorem plane105_blowup_axes :
    (∀ y z : ℂ,
      deriv (fun t : ℂ ↦ plane105HomMap (1, t * y, t * z)) 0 = (0, z, y) ∧
      ∀ i : Fin 8,
        deriv (fun t : ℂ ↦ g4MapX (paramPlane105 1 (t * y) (t * z)).1 i) 0 =
          (-1536 : ℂ) * (paramPlane105 0 z y).1 i) ∧
    (∀ x z : ℂ,
      deriv (fun t : ℂ ↦ plane105HomMap (t * x, 1, t * z)) 0 = (z, 0, x) ∧
      ∀ i : Fin 8,
        deriv (fun t : ℂ ↦ g4MapX (paramPlane105 (t * x) 1 (t * z)).1 i) 0 =
          (-1536 : ℂ) * (paramPlane105 z 0 x).1 i) ∧
    (∀ x y : ℂ,
      deriv (fun t : ℂ ↦ plane105HomMap (t * x, t * y, 1)) 0 = (y, x, 0) ∧
      ∀ i : Fin 8,
        deriv (fun t : ℂ ↦ g4MapX (paramPlane105 (t * x) (t * y) 1).1 i) 0 =
          (-1536 : ℂ) * (paramPlane105 y x 0).1 i) := by
  refine ⟨fun y z ↦ ⟨?_, ?_⟩, fun x z ↦ ⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩⟩
  · have hfun : (fun t : ℂ ↦ plane105HomMap (1, t * y, t * z)) =
        fun t ↦ (y * z * (y ^ 2 + z ^ 2) * t ^ 4 + 4 * y * z * t ^ 2,
          z * (4 * y ^ 2 + z ^ 2) * t ^ 3 + 0 * t ^ 2 + z * t,
          y * (y ^ 2 + 4 * z ^ 2) * t ^ 3 + 0 * t ^ 2 + y * t) := by
      ext t <;> simp [plane105HomMap] <;> ring
    rw [hfun]
    exact ((hasDerivAt_t4_poly _ _).prodMk
      ((hasDerivAt_t2_poly _ _ z).prodMk (hasDerivAt_t2_poly _ _ y))).deriv
  · intro i
    have hg : (fun t : ℂ ↦ g4MapX (paramPlane105 1 (t * y) (t * z)).1 i) =
        fun t ↦ (-1536 : ℂ) * (paramPlane105 (plane105HomMap (1, t * y, t * z)).1
          (plane105HomMap (1, t * y, t * z)).2.1
          (plane105HomMap (1, t * y, t * z)).2.2).1 i := by
      ext t; rw [g4MapX_paramPlane105]; rfl
    rw [hg]
    have hd1 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (1, t * y, t * z)).1) 0 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (1, t * y, t * z)).1) =
          fun t ↦ y * z * (y ^ 2 + z ^ 2) * t ^ 4 + 4 * y * z * t ^ 2 := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t4_poly _ _
    have hd2 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (1, t * y, t * z)).2.1) z 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (1, t * y, t * z)).2.1) =
          fun t ↦ z * (4 * y ^ 2 + z ^ 2) * t ^ 3 + 0 * t ^ 2 + z * t := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t2_poly _ _ _
    have hd3 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (1, t * y, t * z)).2.2) y 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (1, t * y, t * z)).2.2) =
          fun t ↦ y * (y ^ 2 + 4 * z ^ 2) * t ^ 3 + 0 * t ^ 2 + y * t := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t2_poly _ _ _
    fin_cases i <;> simp only [paramPlane105_coe_apply, vec8_def]
    · exact (((hd1.add hd2).add hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.add hd2).add hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.sub hd2).sub hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.sub hd2).sub hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.sub hd2).add hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.sub hd2).add hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.add hd2).sub hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.add hd2).sub hd3)).const_mul (-1536)).deriv |>.trans (by ring)
  · have hfun : (fun t : ℂ ↦ plane105HomMap (t * x, 1, t * z)) =
        fun t ↦ (z * (4 * x ^ 2 + z ^ 2) * t ^ 3 + 0 * t ^ 2 + z * t,
          x * z * (x ^ 2 + z ^ 2) * t ^ 4 + 4 * x * z * t ^ 2,
          x * (x ^ 2 + 4 * z ^ 2) * t ^ 3 + 0 * t ^ 2 + x * t) := by
      ext t <;> simp [plane105HomMap] <;> ring
    rw [hfun]
    exact ((hasDerivAt_t2_poly _ _ z).prodMk
      ((hasDerivAt_t4_poly _ _).prodMk (hasDerivAt_t2_poly _ _ x))).deriv
  · intro i
    have hg : (fun t : ℂ ↦ g4MapX (paramPlane105 (t * x) 1 (t * z)).1 i) =
        fun t ↦ (-1536 : ℂ) * (paramPlane105 (plane105HomMap (t * x, 1, t * z)).1
          (plane105HomMap (t * x, 1, t * z)).2.1
          (plane105HomMap (t * x, 1, t * z)).2.2).1 i := by
      ext t; rw [g4MapX_paramPlane105]; rfl
    rw [hg]
    have hd1 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (t * x, 1, t * z)).1) z 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (t * x, 1, t * z)).1) =
          fun t ↦ z * (4 * x ^ 2 + z ^ 2) * t ^ 3 + 0 * t ^ 2 + z * t := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t2_poly _ _ _
    have hd2 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (t * x, 1, t * z)).2.1) 0 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (t * x, 1, t * z)).2.1) =
          fun t ↦ x * z * (x ^ 2 + z ^ 2) * t ^ 4 + 4 * x * z * t ^ 2 := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t4_poly _ _
    have hd3 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (t * x, 1, t * z)).2.2) x 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (t * x, 1, t * z)).2.2) =
          fun t ↦ x * (x ^ 2 + 4 * z ^ 2) * t ^ 3 + 0 * t ^ 2 + x * t := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t2_poly _ _ _
    fin_cases i <;> simp only [paramPlane105_coe_apply, vec8_def]
    · exact (((hd1.add hd2).add hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.add hd2).add hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.sub hd2).sub hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.sub hd2).sub hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.sub hd2).add hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.sub hd2).add hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.add hd2).sub hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.add hd2).sub hd3)).const_mul (-1536)).deriv |>.trans (by ring)
  · have hfun : (fun t : ℂ ↦ plane105HomMap (t * x, t * y, 1)) =
        fun t ↦ (y * (4 * x ^ 2 + y ^ 2) * t ^ 3 + 0 * t ^ 2 + y * t,
          x * (x ^ 2 + 4 * y ^ 2) * t ^ 3 + 0 * t ^ 2 + x * t,
          x * y * (x ^ 2 + y ^ 2) * t ^ 4 + 4 * x * y * t ^ 2) := by
      ext t <;> simp [plane105HomMap] <;> ring
    rw [hfun]
    exact ((hasDerivAt_t2_poly _ _ y).prodMk
      ((hasDerivAt_t2_poly _ _ x).prodMk (hasDerivAt_t4_poly _ _))).deriv
  · intro i
    have hg : (fun t : ℂ ↦ g4MapX (paramPlane105 (t * x) (t * y) 1).1 i) =
        fun t ↦ (-1536 : ℂ) * (paramPlane105 (plane105HomMap (t * x, t * y, 1)).1
          (plane105HomMap (t * x, t * y, 1)).2.1
          (plane105HomMap (t * x, t * y, 1)).2.2).1 i := by
      ext t; rw [g4MapX_paramPlane105]; rfl
    rw [hg]
    have hd1 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (t * x, t * y, 1)).1) y 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (t * x, t * y, 1)).1) =
          fun t ↦ y * (4 * x ^ 2 + y ^ 2) * t ^ 3 + 0 * t ^ 2 + y * t := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t2_poly _ _ _
    have hd2 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (t * x, t * y, 1)).2.1) x 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (t * x, t * y, 1)).2.1) =
          fun t ↦ x * (x ^ 2 + 4 * y ^ 2) * t ^ 3 + 0 * t ^ 2 + x * t := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t2_poly _ _ _
    have hd3 : HasDerivAt (fun t : ℂ ↦ (plane105HomMap (t * x, t * y, 1)).2.2) 0 0 := by
      have heq : (fun t : ℂ ↦ (plane105HomMap (t * x, t * y, 1)).2.2) =
          fun t ↦ x * y * (x ^ 2 + y ^ 2) * t ^ 4 + 4 * x * y * t ^ 2 := by
        ext t; simp [plane105HomMap]; ring
      rw [heq]; exact hasDerivAt_t4_poly _ _
    fin_cases i <;> simp only [paramPlane105_coe_apply, vec8_def]
    · exact (((hd1.add hd2).add hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.add hd2).add hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.sub hd2).sub hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact (((hd1.sub hd2).sub hd3).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.sub hd2).add hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.sub hd2).add hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.add hd2).sub hd3)).const_mul (-1536)).deriv |>.trans (by ring)
    · exact ((((hd1.neg.add hd2).sub hd3)).const_mul (-1536)).deriv |>.trans (by ring)

private lemma permHyperplaneAct8_point28q' (σ : Equiv.Perm (Fin 8)) {i j : Fin 8} (hij : i ≠ j) :
    permHyperplaneAct8 σ (point28q i j) = point28q (σ i) (σ j) := by
  have hσij : σ i ≠ σ j := σ.injective.ne hij
  apply traceZeroHyperplane8_ext; intro m
  rw [permHyperplaneAct8_coe_apply, point28q_coe_apply hij, point28q_coe_apply hσij]
  have heq : (σ⁻¹ m = i ∨ σ⁻¹ m = j) ↔ (m = σ i ∨ m = σ j) := by
    rw [Equiv.Perm.inv_def]; simp [Equiv.symm_apply_eq]
  rw [if_congr heq rfl rfl]

private lemma exists_perm_zero_one {i j : Fin 8} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 8), σ 0 = i ∧ σ 1 = j := by
  by_cases hi1 : i = 1
  · subst hi1
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    · refine ⟨Equiv.swap 0 j * Equiv.swap 0 1, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 8) ≠ 0) hij
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_left]
  · refine ⟨Equiv.swap 1 j * Equiv.swap 0 i, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hi1 hij
    · have h1 : (Equiv.swap (0 : Fin 8) i) 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 8) ≠ 0) (Ne.symm hi1)
      simp [h1]

private def valid15 : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
    2 < p.1 ∧ let c0 : Fin 8 := if p.1 = 3 then 4 else 3; c0 < p.2 ∧ p.2 ≠ p.1

private lemma card_valid15 : valid15.card = 15 := by decide

private def pairOf15 (u v : Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  let c0 : Fin 8 := if u = 3 then 4 else 3
  let s : Fin 8 × Fin 8 :=
    if u ≠ 4 ∧ v ≠ 4 ∧ c0 ≠ 4 then
      (4, if u ≠ 5 ∧ v ≠ 5 ∧ c0 ≠ 5 then 5 else if u ≠ 6 ∧ v ≠ 6 ∧ c0 ≠ 6 then 6 else 7)
    else if u ≠ 5 ∧ v ≠ 5 ∧ c0 ≠ 5 then
      (5, if u ≠ 6 ∧ v ≠ 6 ∧ c0 ≠ 6 then 6 else 7)
    else (6, 7)
  (c0, s.1, s.2)

private lemma pairOf15_props :
    ∀ p ∈ valid15,
      0 ≠ p.1 ∧ 1 ≠ p.1 ∧ 2 ≠ p.1 ∧
      (pairOf15 p.1 p.2).1 ≠ 0 ∧ (pairOf15 p.1 p.2).1 ≠ 1 ∧
      (pairOf15 p.1 p.2).1 ≠ 2 ∧ (pairOf15 p.1 p.2).1 ≠ p.1 ∧
      (pairOf15 p.1 p.2).1 < p.2 ∧ p.2 ≠ p.1 ∧
      (pairOf15 p.1 p.2).2.1 ≠ 0 ∧ (pairOf15 p.1 p.2).2.1 ≠ 1 ∧
      (pairOf15 p.1 p.2).2.1 ≠ 2 ∧ (pairOf15 p.1 p.2).2.1 ≠ p.1 ∧
      (pairOf15 p.1 p.2).2.1 ≠ (pairOf15 p.1 p.2).1 ∧ (pairOf15 p.1 p.2).2.1 ≠ p.2 ∧
      (pairOf15 p.1 p.2).2.2 ≠ 0 ∧ (pairOf15 p.1 p.2).2.2 ≠ 1 ∧
      (pairOf15 p.1 p.2).2.2 ≠ 2 ∧ (pairOf15 p.1 p.2).2.2 ≠ p.1 ∧
      (pairOf15 p.1 p.2).2.2 ≠ (pairOf15 p.1 p.2).1 ∧ (pairOf15 p.1 p.2).2.2 ≠ p.2 ∧
      (pairOf15 p.1 p.2).2.1 ≠ (pairOf15 p.1 p.2).2.2 ∧
      ∀ w : Fin 8, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = p.1 ∨ w = (pairOf15 p.1 p.2).1 ∨
        w = p.2 ∨ w = (pairOf15 p.1 p.2).2.1 ∨ w = (pairOf15 p.1 p.2).2.2 := by
  decide

private lemma pairOf15_inj :
    ∀ p ∈ valid15,
      Function.Injective (![0, 1, 2, p.1, (pairOf15 p.1 p.2).1, p.2,
        (pairOf15 p.1 p.2).2.1, (pairOf15 p.1 p.2).2.2] : Fin 8 → Fin 8) := by
  decide

private noncomputable def permOf15 (u v : Fin 8) (hp : (u, v) ∈ valid15) : Equiv.Perm (Fin 8) :=
  let f : Fin 8 → Fin 8 :=
    ![0, 1, 2, u, (pairOf15 u v).1, v, (pairOf15 u v).2.1, (pairOf15 u v).2.2]
  Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨pairOf15_inj (u, v) hp, rfl⟩)

private lemma permOf15_vals (u v : Fin 8) (hp : (u, v) ∈ valid15) :
    let σ := permOf15 u v hp
    σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = u ∧
    σ 4 = (pairOf15 u v).1 ∧ σ 5 = v ∧
    σ 6 = (pairOf15 u v).2.1 ∧ σ 7 = (pairOf15 u v).2.2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def testPairVec (a b c d : Fin 8) (ha : a ≠ b) (hc : c ≠ a ∧ c ≠ b)
    (hd : d ≠ a ∧ d ≠ b ∧ d ≠ c) : traceZeroHyperplane8 :=
  ⟨fun m ↦ if m = a ∨ m = b then 1 else if m = c ∨ m = d then -1 else 0, by
    rw [mem_traceZeroHyperplane8_iff]
    have hsplit : ∀ m : Fin 8,
        (if m = a ∨ m = b then (1 : ℂ) else if m = c ∨ m = d then -1 else 0) =
        (if m = a then 1 else 0) + (if m = b then 1 else 0) -
          (if m = c then 1 else 0) - (if m = d then 1 else 0) := by
      intro m
      by_cases hma : m = a
      · subst hma; simp [ha, hc.1.symm, hd.1.symm]
      · by_cases hmb : m = b
        · subst hmb; simp [hma, hc.2.symm, hd.2.1.symm]
        · by_cases hmc : m = c
          · subst hmc; simp [hma, hmb, hd.2.2.symm]
          · by_cases hmd : m = d
            · subst hmd; simp [hma, hmb, hmc]
            · simp [hma, hmb, hmc, hmd]
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring⟩

private lemma blkPlane105_pair_iff {σ : Equiv.Perm (Fin 8)} {a b : Fin 8} (hab : a ≠ b) :
    (∀ x : traceZeroHyperplane8, x ∈ Submodule.map (permHyperplaneAct8 σ) plane105 →
      x.1 a = x.1 b) ↔
    ({a, b} : Finset (Fin 8)) = {σ 0, σ 1} ∨ ({a, b} : Finset (Fin 8)) = {σ 2, σ 3} ∨
      ({a, b} : Finset (Fin 8)) = {σ 4, σ 5} ∨ ({a, b} : Finset (Fin 8)) = {σ 6, σ 7} := by
  have hmem : ∀ x : traceZeroHyperplane8,
      x ∈ Submodule.map (permHyperplaneAct8 σ) plane105 ↔
      x.1 (σ 0) = x.1 (σ 1) ∧ x.1 (σ 2) = x.1 (σ 3) ∧
      x.1 (σ 4) = x.1 (σ 5) ∧ x.1 (σ 6) = x.1 (σ 7) := fun x ↦ by
    rw [Submodule.mem_map]; constructor
    · rintro ⟨y, hy, rfl⟩; rw [mem_plane105_iff] at hy
      simpa [permHyperplaneAct8_coe_apply] using hy
    · intro hx; refine ⟨permHyperplaneAct8 σ⁻¹ x, ?_, ?_⟩
      · rw [mem_plane105_iff]; simpa [permHyperplaneAct8_coe_apply] using hx
      · apply traceZeroHyperplane8_ext; intro i; simp [permHyperplaneAct8_coe_apply]
  constructor
  · intro hall
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h01, h23, h45, h67⟩
    have hex : ∃ i ∈ ({0, 2, 4, 6} : Finset (Fin 8)),
        (a = σ i ∨ a = σ (i + 1)) ∧ (b ≠ σ i ∧ b ≠ σ (i + 1)) := by
      have ha_mem : a ∈ ({σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 6, σ 7} : Finset (Fin 8)) := by
        have hsurj : ∃ k : Fin 8, σ k = a := ⟨σ⁻¹ a, by simp⟩
        rcases hsurj with ⟨k, rfl⟩; fin_cases k <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by simp, Or.inl rfl, hab.symm, fun hb ↦ h01 (by subst hb; rfl)⟩
      · exact ⟨0, by simp, Or.inr rfl, fun hb ↦ h01 (by subst hb; exact Finset.pair_comm _ _),
          hab.symm⟩
      · exact ⟨2, by simp, Or.inl rfl, hab.symm, fun hb ↦ h23 (by subst hb; rfl)⟩
      · exact ⟨2, by simp, Or.inr rfl, fun hb ↦ h23 (by subst hb; exact Finset.pair_comm _ _),
          hab.symm⟩
      · exact ⟨4, by simp, Or.inl rfl, hab.symm, fun hb ↦ h45 (by subst hb; rfl)⟩
      · exact ⟨4, by simp, Or.inr rfl, fun hb ↦ h45 (by subst hb; exact Finset.pair_comm _ _),
          hab.symm⟩
      · exact ⟨6, by simp, Or.inl rfl, hab.symm, fun hb ↦ h67 (by subst hb; rfl)⟩
      · exact ⟨6, by simp, Or.inr rfl, fun hb ↦ h67 (by subst hb; exact Finset.pair_comm _ _),
          hab.symm⟩
    rcases hex with ⟨i, hi, ha_pair, hb_not⟩
    have hb_mem : b ∈ ({σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 6, σ 7} : Finset (Fin 8)) := by
      have hsurj : ∃ k : Fin 8, σ k = b := ⟨σ⁻¹ b, by simp⟩
      rcases hsurj with ⟨k, rfl⟩; fin_cases k <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
    have hj : ∃ j ∈ ({0, 2, 4, 6} : Finset (Fin 8)), j ≠ i ∧ (b = σ j ∨ b = σ (j + 1)) := by
      fin_cases i <;> simp at hi <;>
        rcases hb_mem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 <;>
        first
        | exact False.elim (hb_not.1 h0) | exact False.elim (hb_not.2 h1)
        | exact False.elim (hb_not.1 h2) | exact False.elim (hb_not.2 h3)
        | exact False.elim (hb_not.1 h4) | exact False.elim (hb_not.2 h5)
        | exact False.elim (hb_not.1 h6) | exact False.elim (hb_not.2 h7)
        | exact ⟨0, by simp, by decide, Or.inl h0⟩ | exact ⟨0, by simp, by decide, Or.inr h1⟩
        | exact ⟨2, by simp, by decide, Or.inl h2⟩ | exact ⟨2, by simp, by decide, Or.inr h3⟩
        | exact ⟨4, by simp, by decide, Or.inl h4⟩ | exact ⟨4, by simp, by decide, Or.inr h5⟩
        | exact ⟨6, by simp, by decide, Or.inl h6⟩ | exact ⟨6, by simp, by decide, Or.inr h7⟩
    rcases hj with ⟨j, hj, hji, hb_pair⟩
    have hij_ne : σ i ≠ σ (i + 1) := σ.injective.ne (by fin_cases i <;> simp at hi <;> decide)
    have hj_ne : σ j ≠ σ (j + 1) := σ.injective.ne (by fin_cases j <;> simp at hj <;> decide)
    have hdisj1 : σ j ≠ σ i ∧ σ j ≠ σ (i + 1) := by
      fin_cases i <;> fin_cases j <;> simp at hi hj hji <;>
        exact ⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
    have hdisj2 : σ (j + 1) ≠ σ i ∧ σ (j + 1) ≠ σ (i + 1) := by
      fin_cases i <;> fin_cases j <;> simp at hi hj hji <;>
        exact ⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩
    let v : traceZeroHyperplane8 :=
      testPairVec (σ i) (σ (i + 1)) (σ j) (σ (j + 1)) hij_ne hdisj1
        ⟨hdisj2.1, hdisj2.2, hj_ne.symm⟩
    have hv_mem : v ∈ Submodule.map (permHyperplaneAct8 σ) plane105 := by
      rw [hmem]
      fin_cases i <;> fin_cases j <;> simp at hi hj hji <;>
        dsimp [v, testPairVec] <;> simp [σ.injective.eq_iff]
    have hvab := hall v hv_mem
    have hva : v.1 a = 1 := by simp [v, testPairVec, ha_pair]
    have hvb : v.1 b = -1 := by
      have hb_ne1 : b ≠ σ i ∧ b ≠ σ (i + 1) := hb_not
      simp [v, testPairVec, hb_ne1.1, hb_ne1.2, hb_pair]
    rw [hva, hvb] at hvab; norm_num at hvab
  · intro hpair x hx
    rw [hmem] at hx
    rcases hpair with h | h | h | h
    · have ha : a ∈ ({σ 0, σ 1} : Finset (Fin 8)) := by rw [← h]; simp
      have hb : b ∈ ({σ 0, σ 1} : Finset (Fin 8)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact hx.1 | exact hx.1.symm
    · have ha : a ∈ ({σ 2, σ 3} : Finset (Fin 8)) := by rw [← h]; simp
      have hb : b ∈ ({σ 2, σ 3} : Finset (Fin 8)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact hx.2.1 | exact hx.2.1.symm
    · have ha : a ∈ ({σ 4, σ 5} : Finset (Fin 8)) := by rw [← h]; simp
      have hb : b ∈ ({σ 4, σ 5} : Finset (Fin 8)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact hx.2.2.1 | exact hx.2.2.1.symm
    · have ha : a ∈ ({σ 6, σ 7} : Finset (Fin 8)) := by rw [← h]; simp
      have hb : b ∈ ({σ 6, σ 7} : Finset (Fin 8)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact hx.2.2.2 | exact hx.2.2.2.symm

/-- Each $28$-point $q^{28}_{ij}$ ($i \neq j$) lies on exactly $15$ planes in the
$\mathcal{S}_8$-orbit of $\mathcal{L}^2_{105}$ (`basinsCol.tex:131-132`). -/
theorem card_orbit_plane105_through_point28q {i j : Fin 8} (hij : i ≠ j) :
    Nat.card {P : Submodule ℂ traceZeroHyperplane8 //
      P ∈ subspaceOrbit8 plane105 ∧ point28q i j ∈ P} = 15 := by
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_zero_one hij
  let e_tr : {P : Submodule ℂ traceZeroHyperplane8 //
      P ∈ subspaceOrbit8 plane105 ∧ point28q 0 1 ∈ P} ≃
      {P : Submodule ℂ traceZeroHyperplane8 //
        P ∈ subspaceOrbit8 plane105 ∧ point28q i j ∈ P} :=
    { toFun := fun ⟨P, hP, hq⟩ ↦
        ⟨Submodule.map (permHyperplaneAct8 τ) P, by
          rcases (mem_subspaceOrbit8_iff _ _).mp hP with ⟨σ, rfl⟩
          rw [mem_subspaceOrbit8_iff]
          exact ⟨τ * σ, by rw [permHyperplaneAct8_mul, Submodule.map_comp]⟩, by
          rw [← hτ0, ← hτ1, ← permHyperplaneAct8_point28q' τ (by decide : (0 : Fin 8) ≠ 1)]
          exact Submodule.mem_map_of_mem hq⟩
      invFun := fun ⟨P, hP, hq⟩ ↦
        ⟨Submodule.map (permHyperplaneAct8 τ⁻¹) P, by
          rcases (mem_subspaceOrbit8_iff _ _).mp hP with ⟨σ, rfl⟩
          rw [mem_subspaceOrbit8_iff]
          exact ⟨τ⁻¹ * σ, by rw [permHyperplaneAct8_mul, Submodule.map_comp]⟩, by
          have hq' : permHyperplaneAct8 τ⁻¹ (point28q i j) = point28q 0 1 := by
            rw [← hτ0, ← hτ1, ← permHyperplaneAct8_point28q' τ (by decide : (0 : Fin 8) ≠ 1)]
            apply traceZeroHyperplane8_ext; intro m; simp [permHyperplaneAct8_coe_apply]
          rw [← hq']
          exact Submodule.mem_map_of_mem hq⟩
      left_inv := fun ⟨P, _, _⟩ ↦ by
        apply Subtype.ext; dsimp
        rw [← Submodule.map_comp, ← permHyperplaneAct8_mul, inv_mul_cancel,
          permHyperplaneAct8_one, Submodule.map_id]
      right_inv := fun ⟨P, _, _⟩ ↦ by
        apply Subtype.ext; dsimp
        rw [← Submodule.map_comp, ← permHyperplaneAct8_mul, mul_inv_cancel,
          permHyperplaneAct8_one, Submodule.map_id] }
  rw [← Nat.card_congr e_tr]
  let f : valid15 → {P : Submodule ℂ traceZeroHyperplane8 //
      P ∈ subspaceOrbit8 plane105 ∧ point28q 0 1 ∈ P} :=
    fun ⟨⟨u, v⟩, hp⟩ ↦
      ⟨Submodule.map (permHyperplaneAct8 (permOf15 u v hp)) plane105,
        (mem_subspaceOrbit8_iff _ _).mpr ⟨permOf15 u v hp, rfl⟩, by
          rw [Submodule.mem_map]
          refine ⟨point28q 0 1, by simp [mem_plane105_iff, point28q_coe_apply], ?_⟩
          rw [permHyperplaneAct8_point28q' _ (by decide : (0 : Fin 8) ≠ 1)]
          have hv := permOf15_vals u v hp
          rw [hv.1, hv.2.1]⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨u₁, v₁⟩, hp₁⟩ ⟨⟨u₂, v₂⟩, hp₂⟩ heq
    have hP : Submodule.map (permHyperplaneAct8 (permOf15 u₁ v₁ hp₁)) plane105 =
        Submodule.map (permHyperplaneAct8 (permOf15 u₂ v₂ hp₂)) plane105 :=
      congr_arg Subtype.val heq
    obtain ⟨_, _, h2u₁, _, _, _, _, hcv₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      pairOf15_props (u₁, v₁) hp₁
    obtain ⟨_, _, _, _, _, hc₂2, _, _, _, _, _, hd₂2, _, _, _, _, _, hd1₂2, _, _, _, _, _⟩ :=
      pairOf15_props (u₂, v₂) hp₂
    have hv1 := permOf15_vals u₁ v₁ hp₁
    have hv2 := permOf15_vals u₂ v₂ hp₂
    have h2u : ({(2 : Fin 8), u₁} : Finset (Fin 8)) =
          {permOf15 u₂ v₂ hp₂ 0, permOf15 u₂ v₂ hp₂ 1} ∨
        ({(2 : Fin 8), u₁} : Finset (Fin 8)) =
          {permOf15 u₂ v₂ hp₂ 2, permOf15 u₂ v₂ hp₂ 3} ∨
        ({(2 : Fin 8), u₁} : Finset (Fin 8)) =
          {permOf15 u₂ v₂ hp₂ 4, permOf15 u₂ v₂ hp₂ 5} ∨
        ({(2 : Fin 8), u₁} : Finset (Fin 8)) =
          {permOf15 u₂ v₂ hp₂ 6, permOf15 u₂ v₂ hp₂ 7} := by
      rw [← blkPlane105_pair_iff h2u₁, ← hP, blkPlane105_pair_iff h2u₁]
      exact Or.inr (Or.inl (by rw [hv1.2.2.1, hv1.2.2.2.1]))
    rw [hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2.1, hv2.2.2.2.2.2.1,
      hv2.2.2.2.2.2.2.1, hv2.2.2.2.2.2.2.2] at h2u
    have hu_eq : u₁ = u₂ := by
      rcases h2u with h | h | h | h
      · have : (2 : Fin 8) ∈ ({0, 1} : Finset (Fin 8)) := by rw [← h]; simp
        simp at this
      · have : u₁ ∈ ({2, u₂} : Finset (Fin 8)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left h2u₁.symm
      · have h2c : (2 : Fin 8) ∈ ({(pairOf15 u₂ v₂).1, v₂} : Finset (Fin 8)) := by
          rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2c
        rcases h2c with h2c | h2v
        · exact absurd h2c.symm hc₂2
        · have hv2_gt : 2 < v₂ := by
            have hmem := (Finset.mem_filter.mp hp₂).2.2.1
            dsimp only at hmem
            split_ifs at hmem <;> exact lt_trans (by decide) hmem
          exact absurd h2v (ne_of_lt hv2_gt)
      · have h2d : (2 : Fin 8) ∈
            ({(pairOf15 u₂ v₂).2.1, (pairOf15 u₂ v₂).2.2} : Finset (Fin 8)) := by
          rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2d
        exact h2d.elim (fun h' ↦ absurd h'.symm hd₂2) (fun h' ↦ absurd h'.symm hd1₂2)
    subst hu_eq
    have hc0_eq : (pairOf15 u₁ v₁).1 = (pairOf15 u₁ v₂).1 := rfl
    obtain ⟨_, _, _, hc₀, hc₁, hc₂, hcᵤ, _, _, _, _, _, _, hd₀c, _, _, _, _, _, hd₁c, _, _, _⟩ :=
      pairOf15_props (u₁, v₂) hp₂
    have hcv₁_ne : (pairOf15 u₁ v₁).1 ≠ v₁ := ne_of_lt hcv₁
    have hcv : ({(pairOf15 u₁ v₁).1, v₁} : Finset (Fin 8)) =
          {permOf15 u₁ v₂ hp₂ 0, permOf15 u₁ v₂ hp₂ 1} ∨
        ({(pairOf15 u₁ v₁).1, v₁} : Finset (Fin 8)) =
          {permOf15 u₁ v₂ hp₂ 2, permOf15 u₁ v₂ hp₂ 3} ∨
        ({(pairOf15 u₁ v₁).1, v₁} : Finset (Fin 8)) =
          {permOf15 u₁ v₂ hp₂ 4, permOf15 u₁ v₂ hp₂ 5} ∨
        ({(pairOf15 u₁ v₁).1, v₁} : Finset (Fin 8)) =
          {permOf15 u₁ v₂ hp₂ 6, permOf15 u₁ v₂ hp₂ 7} := by
      rw [← blkPlane105_pair_iff hcv₁_ne, ← hP, blkPlane105_pair_iff hcv₁_ne]
      exact Or.inr (Or.inr (Or.inl (by rw [hv1.2.2.2.2.1, hv1.2.2.2.2.2.1])))
    rw [hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2.1, hv2.2.2.2.2.2.1,
      hv2.2.2.2.2.2.2.1, hv2.2.2.2.2.2.2.2] at hcv
    have hv_eq : v₁ = v₂ := by
      rcases hcv with h | h | h | h
      · have : (pairOf15 u₁ v₁).1 ∈ ({0, 1} : Finset (Fin 8)) := by rw [← h]; simp
        rw [hc0_eq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim (fun h' ↦ absurd h' hc₀) (fun h' ↦ absurd h' hc₁)
      · have : (pairOf15 u₁ v₁).1 ∈ ({2, u₁} : Finset (Fin 8)) := by rw [← h]; simp
        rw [hc0_eq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim (fun h' ↦ absurd h' hc₂) (fun h' ↦ absurd h' hcᵤ)
      · have : v₁ ∈ ({(pairOf15 u₁ v₂).1, v₂} : Finset (Fin 8)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left (by rw [← hc0_eq]; exact hcv₁_ne.symm)
      · have hmemc : (pairOf15 u₁ v₁).1 ∈
            ({(pairOf15 u₁ v₂).2.1, (pairOf15 u₁ v₂).2.2} : Finset (Fin 8)) := by
          rw [← h]; simp
        rw [hc0_eq] at hmemc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemc
        exact hmemc.elim (fun h' ↦ absurd h'.symm hd₀c) (fun h' ↦ absurd h'.symm hd₁c)
    subst hv_eq; rfl
  have hf_surj : Function.Surjective f := by
    rintro ⟨P, hP, hq01⟩
    rcases (mem_subspaceOrbit8_iff _ _).mp hP with ⟨σ, rfl⟩
    let p0 : Fin 4 → Fin 8 × Fin 8 := ![(0, 1), (2, 3), (4, 5), (6, 7)]
    let idxPair : Fin 4 → Finset (Fin 8) := fun k ↦ {σ (p0 k).1, σ (p0 k).2}
    let pairs : Finset (Finset (Fin 8)) := Finset.univ.image idxPair
    have hidx_disj : ∀ {k₁ k₂ : Fin 4} {x : Fin 8},
        x ∈ idxPair k₁ → x ∈ idxPair k₂ → k₁ = k₂ := by
      intro k₁ k₂ x hx1 hx2
      simp only [idxPair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        have hinj := σ.injective h <;>
        fin_cases k₁ <;> fin_cases k₂ <;>
        dsimp only [p0] at hinj <;>
        (first | rfl | exact absurd hinj (by decide))
    have hq_pairs : ∀ {a b : Fin 8}, ({a, b} : Finset (Fin 8)) ∈ pairs →
        (a ∈ ({0, 1} : Finset (Fin 8)) ↔ b ∈ ({0, 1} : Finset (Fin 8))) := by
      intro a b hab
      have hmem : point28q 0 1 ∈ Submodule.map (permHyperplaneAct8 σ) plane105 := hq01
      rw [Submodule.mem_map] at hmem
      rcases hmem with ⟨y, hy, hyq⟩
      have hy' : y = permHyperplaneAct8 σ⁻¹ (point28q 0 1) := by
        rw [← hyq]; apply traceZeroHyperplane8_ext; intro m; simp [permHyperplaneAct8_coe_apply]
      rw [hy', mem_plane105_iff] at hy
      simp only [permHyperplaneAct8_coe_apply, inv_inv,
        point28q_coe_apply (by decide : (0 : Fin 8) ≠ 1)] at hy
      simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hab
      rcases hab with ⟨k, hk⟩
      have ha : a ∈ idxPair k := by rw [hk]; simp
      have hb : b ∈ idxPair k := by rw [hk]; simp
      have heq : (if a = 0 ∨ a = 1 then (-3 : ℂ) else 1) =
          (if b = 0 ∨ b = 1 then (-3 : ℂ) else 1) := by
        fin_cases k <;>
          dsimp only [idxPair, p0] at ha hb <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        all_goals
          first
          | rfl
          | exact hy.1
          | exact hy.1.symm
          | exact hy.2.1
          | exact hy.2.1.symm
          | exact hy.2.2.1
          | exact hy.2.2.1.symm
          | exact hy.2.2.2
          | exact hy.2.2.2.symm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs at heq with h1 h2 <;> simp_all <;> norm_num at heq
    have hcov_m : ∀ m : Fin 8, ∃ k : Fin 4, (p0 k).1 = m ∨ (p0 k).2 = m := by decide
    have hp0_ne : ∀ k : Fin 4, (p0 k).1 ≠ (p0 k).2 := by decide
    have hpartner : ∀ x : Fin 8, ∃ y : Fin 8, y ≠ x ∧ ({x, y} : Finset (Fin 8)) ∈ pairs := by
      intro x
      obtain ⟨k, hmk⟩ := hcov_m (σ⁻¹ x)
      have hxs : x ∈ idxPair k := by
        simp only [idxPair, Finset.mem_insert, Finset.mem_singleton]
        rcases hmk with hmk | hmk <;> [left; right] <;> simp [hmk]
      have hcard2 : (idxPair k).card = 2 := Finset.card_pair (σ.injective.ne (hp0_ne k))
      have hne1 : ((idxPair k).erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hxs, hcard2]
      rcases Finset.card_eq_one.mp hne1 with ⟨y, hy⟩
      have hy_mem : y ∈ (idxPair k).erase x := by rw [hy]; simp
      have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
      have hys : y ∈ idxPair k := (Finset.mem_erase.mp hy_mem).2
      have heq : ({x, y} : Finset (Fin 8)) = idxPair k := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_pair hyx.symm, hcard2]
      exact ⟨y, hyx, heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have hdisj : ∀ {a₁ b₁ a₂ b₂ : Fin 8}, ({a₁, b₁} : Finset (Fin 8)) ∈ pairs →
        ({a₂, b₂} : Finset (Fin 8)) ∈ pairs → a₁ ∈ ({a₂, b₂} : Finset (Fin 8)) →
        ({a₁, b₁} : Finset (Fin 8)) = {a₂, b₂} := by
      intro a₁ b₁ a₂ b₂ h1 h2 ha
      simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
      have ha1 : a₁ ∈ idxPair k₁ := by rw [hk₁]; simp
      have ha2 : a₁ ∈ idxPair k₂ := by rw [hk₂]; exact ha
      have hk := hidx_disj ha1 ha2
      rw [← hk₁, ← hk₂, hk]
    obtain ⟨u, hu2, hu_pair⟩ := hpartner 2
    have hu_gt2 : 2 < u := by
      have hu_n01 : u ∉ ({0, 1} : Finset (Fin 8)) := fun h ↦ by
        have : (2 : Fin 8) ∈ ({0, 1} : Finset (Fin 8)) := (hq_pairs hu_pair).mpr h
        simp at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_n01
      omega
    let c0 : Fin 8 := if u = 3 then 4 else 3
    have hc0_n01 : c0 ∉ ({0, 1} : Finset (Fin 8)) := by dsimp [c0]; split_ifs <;> decide
    have hc0_n2u : c0 ≠ 2 ∧ c0 ≠ u := by
      dsimp [c0]; split_ifs with hu3 <;> constructor <;> omega
    obtain ⟨v, hvc0, hv_pair⟩ := hpartner c0
    have hv_n01 : v ∉ ({0, 1} : Finset (Fin 8)) := fun h ↦
      hc0_n01 ((hq_pairs hv_pair).mpr h)
    have hv_n2u : v ≠ 2 ∧ v ≠ u := by
      have hneq : ({c0, v} : Finset (Fin 8)) ≠ {2, u} := fun h ↦ by
        have : c0 ∈ ({2, u} : Finset (Fin 8)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h2 | hu <;> [exact hc0_n2u.1 h2; exact hc0_n2u.2 hu]
      constructor <;> intro h <;> apply hneq <;>
        exact (Finset.pair_comm v c0).symm ▸
          hdisj (Finset.pair_comm c0 v ▸ hv_pair) hu_pair (by simp [h])
    have hv_gt : c0 < v := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_n01
      rcases hv_n01 with ⟨hv0, hv1⟩
      rcases hv_n2u with ⟨hv2, hvu⟩
      dsimp [c0] at hvc0 ⊢
      split_ifs at hvc0 ⊢ with hu3
      · subst hu3
        fin_cases v <;>
          (try exact absurd rfl hv0) <;> (try exact absurd rfl hv1) <;>
          (try exact absurd rfl hv2) <;> (try exact absurd rfl hvu) <;>
          (try exact absurd rfl hvc0) <;> decide
      · fin_cases v <;>
          (try exact absurd rfl hv0) <;> (try exact absurd rfl hv1) <;>
          (try exact absurd rfl hv2) <;> (try exact absurd rfl hvc0) <;> decide
    have hp : (u, v) ∈ valid15 := by
      rw [valid15, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hu_gt2, hv_gt, hv_n2u.2⟩
    obtain ⟨w0, hw0, hw0_pair⟩ := hpartner 0
    have h01_pair : ({(0 : Fin 8), 1} : Finset (Fin 8)) ∈ pairs := by
      have hw01 : w0 ∈ ({0, 1} : Finset (Fin 8)) := (hq_pairs hw0_pair).mp (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw01
      rw [hw01.resolve_left hw0] at hw0_pair
      exact hw0_pair
    obtain ⟨_, _, _, _, _, _, _, _, _, hd00, hd01, hd02, hd0u, hd0c, hd0v,
        _, _, _, _, _, _, _, hcov⟩ := pairOf15_props (u, v) hp
    let d0 := (pairOf15 u v).2.1
    let d1 := (pairOf15 u v).2.2
    obtain ⟨wd, hwd, hwd_pair⟩ := hpartner d0
    have hd01_pair : ({d0, d1} : Finset (Fin 8)) ∈ pairs := by
      have hne_d0 : ∀ {a b : Fin 8}, ({a, b} : Finset (Fin 8)) ∈ pairs →
          d0 ≠ a → d0 ≠ b → wd ≠ a ∧ wd ≠ b := by
        intro a b hab hda hdb
        constructor <;> intro h <;>
          · have heq := hdisj (Finset.pair_comm d0 wd ▸ hwd_pair) hab (by simp [h])
            have hd0mem : d0 ∈ ({a, b} : Finset (Fin 8)) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd0mem
            exact hd0mem.elim hda hdb
      have hwn01 := hne_d0 h01_pair hd00 hd01
      have hwn2u := hne_d0 hu_pair hd02 hd0u
      have hwncv := hne_d0 hv_pair hd0c hd0v
      have hw_eq : wd = d1 := by
        rcases hcov wd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hwn01.1
        · exact absurd rfl hwn01.2
        · exact absurd rfl hwn2u.1
        · exact absurd rfl hwn2u.2
        · exact absurd rfl hwncv.1
        · exact absurd rfl hwncv.2
        · exact absurd rfl hwd
        · rfl
      rwa [hw_eq] at hwd_pair
    refine ⟨⟨(u, v), hp⟩, Subtype.ext ?_⟩
    have hv15 := permOf15_vals u v hp
    have hx_pair : ∀ (τ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8),
        x ∈ Submodule.map (permHyperplaneAct8 τ) plane105 ↔
          x.1 (τ 0) = x.1 (τ 1) ∧ x.1 (τ 2) = x.1 (τ 3) ∧
          x.1 (τ 4) = x.1 (τ 5) ∧ x.1 (τ 6) = x.1 (τ 7) := fun τ x ↦ by
      rw [Submodule.mem_map]; constructor
      · rintro ⟨y, hy, rfl⟩; rw [mem_plane105_iff] at hy
        simpa [permHyperplaneAct8_coe_apply] using hy
      · intro hx; refine ⟨permHyperplaneAct8 τ⁻¹ x, ?_, ?_⟩
        · rw [mem_plane105_iff]; simpa [permHyperplaneAct8_coe_apply] using hx
        · apply traceZeroHyperplane8_ext; intro i; simp [permHyperplaneAct8_coe_apply]
    have hx_pairs : ∀ x : traceZeroHyperplane8,
        x ∈ Submodule.map (permHyperplaneAct8 σ) plane105 ↔
          x.1 0 = x.1 1 ∧ x.1 2 = x.1 u ∧ x.1 c0 = x.1 v ∧ x.1 d0 = x.1 d1 := by
      intro x; rw [hx_pair]
      constructor
      · intro hx
        have hget : ∀ a b : Fin 8, ({a, b} : Finset (Fin 8)) ∈ pairs → x.1 a = x.1 b := by
          intro a b hab
          simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hab
          rcases hab with ⟨k, hk⟩
          have ha : a ∈ idxPair k := by rw [hk]; simp
          have hb : b ∈ idxPair k := by rw [hk]; simp
          fin_cases k <;>
            dsimp only [idxPair, p0] at ha hb <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          all_goals
            first
            | rfl
            | exact hx.1
            | exact hx.1.symm
            | exact hx.2.1
            | exact hx.2.1.symm
            | exact hx.2.2.1
            | exact hx.2.2.1.symm
            | exact hx.2.2.2
            | exact hx.2.2.2.symm
        exact ⟨hget 0 1 h01_pair, hget 2 u hu_pair, hget c0 v hv_pair, hget d0 d1 hd01_pair⟩
      · rintro ⟨h01, h2u, hcv, hdd⟩
        have hstep : ∀ k : Fin 4, x.1 (σ (p0 k).1) = x.1 (σ (p0 k).2) := by
          intro k
          have hk_mem : idxPair k ∈ pairs := Finset.mem_image_of_mem _ (Finset.mem_univ k)
          have huse : ∀ {p q : Fin 8}, ({p, q} : Finset (Fin 8)) ∈ pairs →
              x.1 p = x.1 q → σ (p0 k).1 ∈ ({p, q} : Finset (Fin 8)) →
              x.1 (σ (p0 k).1) = x.1 (σ (p0 k).2) := by
            intro p q hpq hxpq hmemk
            have heq : idxPair k = ({p, q} : Finset (Fin 8)) := hdisj hk_mem hpq hmemk
            have h1 : σ (p0 k).1 ∈ ({p, q} : Finset (Fin 8)) := heq ▸ by simp [idxPair]
            have h2 : σ (p0 k).2 ∈ ({p, q} : Finset (Fin 8)) := heq ▸ by simp [idxPair]
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
            · exact hxpq
            · exact hxpq.symm
          rcases hcov (σ (p0 k).1) with h | h | h | h | h | h | h | h
          · exact huse h01_pair h01 (by simp [h])
          · exact huse h01_pair h01 (by simp [h])
          · exact huse hu_pair h2u (by simp [h])
          · exact huse hu_pair h2u (by simp [h])
          · exact huse hv_pair hcv (by rw [h]; exact Finset.mem_insert_self _ _)
          · exact huse hv_pair hcv
              (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact huse hd01_pair hdd (by rw [h]; exact Finset.mem_insert_self _ _)
          · exact huse hd01_pair hdd
              (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact ⟨by simpa [p0] using hstep 0, by simpa [p0] using hstep 1,
          by simpa [p0] using hstep 2, by simpa [p0] using hstep 3⟩
    ext x
    rw [hx_pair, hv15.1, hv15.2.1, hv15.2.2.1, hv15.2.2.2.1, hv15.2.2.2.2.1, hv15.2.2.2.2.2.1,
      hv15.2.2.2.2.2.2.1, hv15.2.2.2.2.2.2.2, hx_pairs]
    dsimp only [pairOf15, c0, d0, d1]
    rfl
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_valid15]

end
end Papers.arxiv_2003_01528

