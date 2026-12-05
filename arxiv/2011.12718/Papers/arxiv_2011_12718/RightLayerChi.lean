module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.RightLayerDecomp

/-!
# Right-Layer Test Function `chiTest` and Energy-Norm Bound (`arXiv:2011.12718v1`, §5)

Constructs the discrete test function `chiTest T N ∈ V^N` supported in the even/odd right-layer
strips `(x_{2j}, x_{2j+2})` (`3N/8 + 1 ≤ j < N/2`) with nodal amplitude `h_{x, 2j}` along the
interior vertical line `y_n` (`1 ≤ n < N`), establishes cellwise representation and derivative
bounds, and proves the energy-norm upper bound
`‖χ‖_E ≤ 6 √K ε₂^{1/2} μ₁⁻¹`.

## Main declarations
- `chiXVal`, `chiYVal`, `chiTest`, `chiTest_memFiniteElementSpace`
- `chiTest_derivs_on_openRect`, `chiXVal_cases`, `chiYVal_bounds`
- `chiTest_derivX_eq_zero_of_not_pair`, `chiTest_derivX_even_bounds`, `chiTest_derivX_l2_cell_le`
- `energyNorm_chiTest_le`

## Source correspondence
- `V6-11-20.tex`: §5, Lemma 10 (`\label{eq:convection item-IV}`,
  line 1812) counterexample test function.

## Formalization notes
- Supports Note 3 (`ConvectionErratum.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Test Function $\chi$ and Cellwise Derivative Estimates -/

section ChiEnergySection

/-- Nodal horizontal profile of `chiTest`: takes value `T.hx (2 * j)` at odd right-layer nodes
`T.x (2 * j + 1)` (`3N/8 + 1 ≤ j < N/2`) and `0` elsewhere. -/
@[expose] def chiXVal (T : TensorMesh) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2),
    if x = T.x (2 * j + 1) then T.hx (2 * j) else 0

/-- Nodal vertical cut-off of `chiTest`: `1` at interior nodes `T.y n` (`1 ≤ n < N`), `0` at
`0` and `1`. -/
@[expose] def chiYVal (T : TensorMesh) (N : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico (1 : ℕ) N, if y = T.y n then 1 else 0

private def vChi (T : TensorMesh) (N : ℕ) (q : ℝ × ℝ) : ℝ :=
  chiXVal T N q.1 * chiYVal T N q.2

/-- Piecewise-$Q_1$ discrete test function `chiTest T N ∈ V^N` used to test `IV` in Erratum 3. -/
@[expose] def chiTest (T : TensorMesh) (N : ℕ) (q : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2), ∑ n ∈ Finset.Ico (1 : ℕ) N,
    T.hx (2 * j) * T.hat2D 1 (2 * j + 1) 0 n 0 q

theorem chiXVal_at_node {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    {i : ℕ} (hi : i ≤ N) :
    chiXVal T N (T.x i) =
      if Odd i ∧ 3 * N / 4 + 2 ≤ i ∧ i < N then T.hx (i - 1) else 0 := by
  dsimp [chiXVal]
  have heq : ∀ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2),
      (if T.x i = T.x (2 * j + 1) then T.hx (2 * j) else 0) =
        if i = 2 * j + 1 then T.hx (2 * j) else 0 := fun j hj ↦ by
    have hj' := Finset.mem_Ico.mp hj
    have h2j1 : 2 * j + 1 ≤ T.N := by rw [hTN]; omega
    have hinj : T.x i = T.x (2 * j + 1) ↔ i = 2 * j + 1 :=
      ⟨fun h ↦ hT.2.1.injOn (by rw [hTN]; exact hi) h2j1 h, fun h ↦ by rw [h]⟩
    simp only [hinj]
  rw [Finset.sum_congr rfl heq]
  by_cases hcond : Odd i ∧ 3 * N / 4 + 2 ≤ i ∧ i < N
  · rcases hcond with ⟨⟨r, rfl⟩, hr1, hr2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨⟨r, rfl⟩, hr1, hr2⟩).elim)]
    refine (Finset.sum_eq_single r (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq' ↦ by omega)
      (fun hnot ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot)).trans ?_
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun heq' ↦ by
      have hj' := Finset.mem_Ico.mp hj
      exact False.elim (hcond ⟨⟨j, heq'⟩, by omega, by omega⟩)

theorem chiYVal_at_node {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    {n : ℕ} (hn : n ≤ N) :
    chiYVal T N (T.y n) = if 1 ≤ n ∧ n < N then 1 else 0 := by
  dsimp [chiYVal]
  have heq : ∀ m ∈ Finset.Ico (1 : ℕ) N,
      (if T.y n = T.y m then (1 : ℝ) else 0) = if n = m then 1 else 0 := fun m hm ↦ by
    have hm' := Finset.mem_Ico.mp hm
    have hmN : m ≤ T.N := by rw [hTN]; exact hm'.2.le
    have hinj : T.y n = T.y m ↔ n = m :=
      ⟨fun h ↦ hT.2.2.1.injOn (by rw [hTN]; exact hn) hmN h, fun h ↦ by rw [h]⟩
    simp only [hinj]
  rw [Finset.sum_congr rfl heq]
  by_cases hn_cond : 1 ≤ n ∧ n < N
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hn_cond).elim]
    refine (Finset.sum_eq_single n (fun m _ hm ↦ ite_eq_right_iff.mpr fun heq' ↦ by omega)
      (fun hnot ↦ absurd (Finset.mem_Ico.mpr hn_cond) hnot)).trans ?_
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_cond]
    exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun heq' ↦ by
      have hm' := Finset.mem_Ico.mp hm
      exact False.elim (hn_cond ⟨by omega, by omega⟩)

private lemma chiTest_eq_lagrangeInterp {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    (_hN8 : 8 ≤ N) (q : ℝ × ℝ) :
    chiTest T N q = T.lagrangeInterp 1 (vChi T N) q := by
  symm
  rw [TensorMesh.lagrangeInterp_def]
  let Sx : Finset (ℕ × ℕ) :=
    (Finset.Ico (3 * N / 8 + 1) (N / 2)).image (fun j ↦ (2 * j + 1, 0))
  let Sy : Finset (ℕ × ℕ) := (Finset.Ico (1 : ℕ) N).image (fun n ↦ (n, 0))
  have hSx_sub : Sx ⊆ nodeFinset T.N 1 := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_Ico.mp hj
    exact mem_nodeFinset_iff.mpr (Or.inl ⟨by rw [hTN]; omega, one_pos⟩)
  have hSy_sub : Sy ⊆ nodeFinset T.N 1 := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    have hn' := Finset.mem_Ico.mp hn
    exact mem_nodeFinset_iff.mpr (Or.inl ⟨by rw [hTN]; exact hn'.2, one_pos⟩)
  have hnode_sub0 : ∀ p ∈ nodeFinset T.N 1, p.2 = 0 ∧ p.1 ≤ N := fun p hp ↦ by
    rcases mem_nodeFinset_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by omega, by rw [← hTN]; exact h1.le⟩
    · exact ⟨h2, by rw [← hTN]; exact h1.le⟩
  rw [← Finset.sum_subset hSx_sub fun p₁ hp₁ hnot ↦ Finset.sum_eq_zero fun p₂ hp₂ ↦ by
    rcases hnode_sub0 p₁ hp₁ with ⟨hp12, hp11⟩
    rcases hnode_sub0 p₂ hp₂ with ⟨hp22, _⟩
    have hnot' : ¬ (Odd p₁.1 ∧ 3 * N / 4 + 2 ≤ p₁.1 ∧ p₁.1 < N) := fun ⟨⟨j, hj⟩, hlo, hhi⟩ ↦
      hnot (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Prod.ext hj.symm hp12.symm⟩)
    simp only [vChi, hp12, TensorMesh.subnodeX_zero, chiXVal_at_node hT hTN hp11,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot', zero_mul]]
  rw [Finset.sum_image (fun a _ b _ h ↦ by have := (Prod.mk.inj h).1; omega)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Ico.mp hj
  rw [← Finset.sum_subset hSy_sub fun p₂ hp₂ hnot ↦ by
    rcases hnode_sub0 p₂ hp₂ with ⟨hp22, hp21⟩
    have hnot' : ¬ (1 ≤ p₂.1 ∧ p₂.1 < N) := fun h ↦
      hnot (Finset.mem_image.mpr ⟨p₂.1, Finset.mem_Ico.mpr h, Prod.ext rfl hp22.symm⟩)
    simp only [vChi, hp22, TensorMesh.subnodeY_zero, chiYVal_at_node hT hTN hp21,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot', mul_zero, zero_mul]]
  rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' := Finset.mem_Ico.mp hn
  have hcond_x : Odd (2 * j + 1) ∧ 3 * N / 4 + 2 ≤ 2 * j + 1 ∧ 2 * j + 1 < N :=
    ⟨⟨j, rfl⟩, by omega, by omega⟩
  simp only [vChi, TensorMesh.subnodeX_zero, TensorMesh.subnodeY_zero,
    chiXVal_at_node hT hTN (by omega : 2 * j + 1 ≤ N),
    chiYVal_at_node hT hTN hn'.2.le, ite_eq_left_iff.mpr (fun h ↦ (h hcond_x).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hn').elim)]
  simp

/-- Finite element space membership `chiTest T N ∈ V^N` (`k = 1`). -/
theorem chiTest_memFiniteElementSpace {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    (hN8 : 8 ≤ N) : T.MemFiniteElementSpace 1 (chiTest T N) := by
  have hbc : IsDirichletBC (vChi T N) := by
    rw [isDirichletBC_iff_sides]
    have hx0 : chiXVal T N 0 = 0 := by
      conv_lhs => rw [← hT.2.2.2.1]
      rw [chiXVal_at_node hT hTN (Nat.zero_le _)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hx1 : chiXVal T N 1 = 0 := by
      conv_lhs => rw [← hT.2.2.2.2.1]
      rw [chiXVal_at_node hT hTN (by rw [hTN])]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hy0 : chiYVal T N 0 = 0 := by
      conv_lhs => rw [← hT.2.2.2.2.2.1]
      rw [chiYVal_at_node hT hTN (Nat.zero_le _)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hy1 : chiYVal T N 1 = 0 := by
      conv_lhs => rw [← hT.2.2.2.2.2.2]
      rw [chiYVal_at_node hT hTN (by rw [hTN])]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    exact ⟨fun y _ ↦ by simp [vChi, hx0], fun y _ ↦ by simp [vChi, hx1],
      fun x _ ↦ by simp [vChi, hy0], fun x _ ↦ by simp [vChi, hy1]⟩
  rw [funext (chiTest_eq_lagrangeInterp hT hTN hN8)]
  exact lagrangeInterp_memFiniteElementSpace hT le_rfl hbc

private lemma chiTest_eq_on_rect {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    (hN8 : 8 ≤ N) {m n : ℕ} (hm : m < N) (hn : n < N) {p : ℝ × ℝ} (hp : p ∈ T.rect m n) :
    chiTest T N p =
      segAffine (T.x m) (T.x (m + 1)) (chiXVal T N (T.x m)) (chiXVal T N (T.x (m + 1))) p.1 *
        segAffine (T.y n) (T.y (n + 1)) (chiYVal T N (T.y n)) (chiYVal T N (T.y (n + 1))) p.2 := by
  have hm' : m < T.N := hTN ▸ hm
  have hn' : n < T.N := hTN ▸ hn
  have hxne : T.x m ≠ T.x (m + 1) := (hT.x_lt_x (lt_add_one m) hm').ne
  have hyne : T.y n ≠ T.y (n + 1) := (hT.y_lt_y (lt_add_one n) hn').ne
  rw [chiTest_eq_lagrangeInterp hT hTN hN8,
    hT.lagrangeInterp_eq_on_rect le_rfl (vChi T N) hm' hn' hp]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hln1 : ∀ a b : ℝ, localNode 1 a b 1 = b := fun a b ↦ localNode_last le_rfl a b
  simp only [localNode_zero, hln1, vChi, scaledBasis_one_zero hxne,
    scaledBasis_one_one hxne, scaledBasis_one_zero hyne, scaledBasis_one_one hyne, segAffine_def]
  ring

/-- Exact partial derivatives of `chiTest` on every open cell `T.openRect m n`. -/
theorem chiTest_derivs_on_openRect {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    (hN8 : 8 ≤ N) {m n : ℕ} (hm : m < N) (hn : n < N) {p : ℝ × ℝ}
    (hp : p ∈ T.openRect m n) :
    let ax := chiXVal T N (T.x m)
    let bx := chiXVal T N (T.x (m + 1))
    let ay := chiYVal T N (T.y n)
    let by_ := chiYVal T N (T.y (n + 1))
    partialDerivX (chiTest T N) p = ((bx - ax) / T.hx m) *
        segAffine (T.y n) (T.y (n + 1)) ay by_ p.2 ∧
      partialDerivY (chiTest T N) p =
        segAffine (T.x m) (T.x (m + 1)) ax bx p.1 * ((by_ - ay) / T.hy n) := by
  intro ax bx ay by_
  have hm' : m < T.N := hTN ▸ hm
  have hn' : n < T.N := hTN ▸ hn
  let g : ℝ × ℝ → ℝ := fun q ↦
    segAffine (T.x m) (T.x (m + 1)) ax bx q.1 * segAffine (T.y n) (T.y (n + 1)) ay by_ q.2
  have hEq : Set.EqOn (chiTest T N) g (rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1))) :=
    fun q hq ↦ chiTest_eq_on_rect hT hTN hN8 hm hn (by rwa [T.rect_eq_rectSet])
  rw [T.openRect_eq_openRectSet] at hp
  rw [partialDerivX_eq_of_hasC1ExtensionOn hEq hp, partialDerivY_eq_of_hasC1ExtensionOn hEq hp]
  have hdx : partialDerivX g p = deriv (segAffine (T.x m) (T.x (m + 1)) ax bx) p.1 *
      segAffine (T.y n) (T.y (n + 1)) ay by_ p.2 := by
    rw [partialDerivX_def]; dsimp [g]; rw [deriv_mul_const_field]
  have hdy : partialDerivY g p = segAffine (T.x m) (T.x (m + 1)) ax bx p.1 *
      deriv (segAffine (T.y n) (T.y (n + 1)) ay by_) p.2 := by
    rw [partialDerivY_def]; dsimp [g]; rw [deriv_const_mul_field]
  rw [hdx, hdy, segAffine_deriv (hT.x_lt_x (lt_add_one m) hm').ne,
    segAffine_deriv (hT.y_lt_y (lt_add_one n) hn').ne, TensorMesh.hx_def, TensorMesh.hy_def]
  exact ⟨rfl, rfl⟩

/-- Case split on adjacent node values `(chiXVal (x_m), chiXVal (x_{m+1}))`. -/
theorem chiXVal_cases {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    (hN2 : 2 ∣ N) {m : ℕ} (hm : m < N) :
    let ax := chiXVal T N (T.x m)
    let bx := chiXVal T N (T.x (m + 1))
    (∃ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2), m = 2 * j ∧ ax = 0 ∧ bx = T.hx (2 * j)) ∨
      (∃ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2),
        m = 2 * j + 1 ∧ ax = T.hx (2 * j) ∧ bx = 0) ∨
      ((∀ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2), m ≠ 2 * j ∧ m ≠ 2 * j + 1) ∧
        ax = 0 ∧ bx = 0) := by
  intro ax bx
  have hax := chiXVal_at_node hT hTN hm.le
  have hbx := chiXVal_at_node hT hTN (Nat.succ_le_of_lt hm)
  rcases hN2 with ⟨q, rfl⟩
  by_cases he : ∃ j ∈ Finset.Ico (3 * (2 * q) / 8 + 1) (2 * q / 2), m = 2 * j
  · rcases he with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_Ico.mp hj
    have hna : ¬ (Odd (2 * j) ∧ 3 * (2 * q) / 4 + 2 ≤ 2 * j ∧ 2 * j < 2 * q) := fun h ↦ by
      rcases h.1 with ⟨t, ht⟩; omega
    have hnb : Odd (2 * j + 1) ∧ 3 * (2 * q) / 4 + 2 ≤ 2 * j + 1 ∧ 2 * j + 1 < 2 * q :=
      ⟨⟨j, rfl⟩, by omega, by omega⟩
    exact Or.inl ⟨j, hj, rfl,
      by dsimp [ax]; rw [hax, ite_eq_right_iff.mpr fun h ↦ absurd h hna],
      by dsimp [bx]; rw [hbx, ite_eq_left_iff.mpr fun h ↦ (h hnb).elim]; simp⟩
  · by_cases ho : ∃ j ∈ Finset.Ico (3 * (2 * q) / 8 + 1) (2 * q / 2), m = 2 * j + 1
    · rcases ho with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_Ico.mp hj
      have hna : Odd (2 * j + 1) ∧ 3 * (2 * q) / 4 + 2 ≤ 2 * j + 1 ∧ 2 * j + 1 < 2 * q :=
        ⟨⟨j, rfl⟩, by omega, by omega⟩
      have hnb : ¬ (Odd (2 * j + 1 + 1) ∧ 3 * (2 * q) / 4 + 2 ≤ 2 * j + 1 + 1 ∧
          2 * j + 1 + 1 < 2 * q) := fun h ↦ by
        rcases h.1 with ⟨t, ht⟩; omega
      exact Or.inr (Or.inl ⟨j, hj, rfl,
        by dsimp [ax]; rw [hax, ite_eq_left_iff.mpr fun h ↦ (h hna).elim]; simp,
        by dsimp [bx]; rw [hbx, ite_eq_right_iff.mpr fun h ↦ absurd h hnb]⟩)
    · refine Or.inr (Or.inr ⟨fun j hj ↦ ⟨fun h ↦ he ⟨j, hj, h⟩, fun h ↦ ho ⟨j, hj, h⟩⟩, ?_, ?_⟩)
      · have hna : ¬ (Odd m ∧ 3 * (2 * q) / 4 + 2 ≤ m ∧ m < 2 * q) := fun ⟨⟨j, hj⟩, h1, h2⟩ ↦
          ho ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj⟩
        dsimp [ax]; rw [hax, ite_eq_right_iff.mpr fun h ↦ absurd h hna]
      · have hnb : ¬ (Odd (m + 1) ∧ 3 * (2 * q) / 4 + 2 ≤ m + 1 ∧ m + 1 < 2 * q) :=
          fun ⟨⟨j, hj⟩, h1, h2⟩ ↦ he ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        dsimp [bx]; rw [hbx, ite_eq_right_iff.mpr fun h ↦ absurd h hnb]

theorem chiYVal_bounds {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    {n : ℕ} (hn : n < N) :
    0 ≤ chiYVal T N (T.y n) ∧ chiYVal T N (T.y n) ≤ 1 ∧
      0 ≤ chiYVal T N (T.y (n + 1)) ∧ chiYVal T N (T.y (n + 1)) ≤ 1 := by
  rw [chiYVal_at_node hT hTN hn.le, chiYVal_at_node hT hTN (Nat.succ_le_of_lt hn)]
  split_ifs <;> norm_num

/-- `partialDerivX (chiTest T N)` vanishes on open cells outside the right-layer pair strips. -/
theorem chiTest_derivX_eq_zero_of_not_pair {T : TensorMesh} (hT : T.IsRegular) {N : ℕ}
    (hTN : T.N = N) (hN8 : 8 ≤ N) {m n : ℕ} (hm : m < N) (hn : n < N)
    (hno : ∀ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2), m ≠ 2 * j ∧ m ≠ 2 * j + 1)
    {p : ℝ × ℝ} (hp : p ∈ T.openRect m n) :
    partialDerivX (chiTest T N) p = 0 := by
  have hax0 : chiXVal T N (T.x m) = 0 := by
    rw [chiXVal_at_node hT hTN hm.le]
    exact ite_eq_right_iff.mpr fun ⟨⟨j, hj⟩, h1, h2⟩ ↦
      False.elim ((hno j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2 hj)
  have hbx0 : chiXVal T N (T.x (m + 1)) = 0 := by
    rw [chiXVal_at_node hT hTN (Nat.succ_le_of_lt hm)]
    exact ite_eq_right_iff.mpr fun ⟨⟨j, hj⟩, h1, h2⟩ ↦
      False.elim ((hno j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1 (by omega))
  rw [(chiTest_derivs_on_openRect hT hTN hN8 hm hn hp).1, hax0, hbx0]; simp

/-- On even right-layer cells `T.openRect (2 * j) n`, `0 ≤ ∂_x χ ≤ 1`, and `∂_x χ = 1` for
interior vertical indices `1 ≤ n` with `n + 1 < N`. -/
theorem chiTest_derivX_even_bounds {T : TensorMesh} (hT : T.IsRegular) {N : ℕ} (hTN : T.N = N)
    (hN8 : 8 ≤ N) (hN2 : 2 ∣ N) {j : ℕ} (hj : j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2))
    {n : ℕ} (hn : n < N) {p : ℝ × ℝ} (hp : p ∈ T.openRect (2 * j) n) :
    (0 ≤ partialDerivX (chiTest T N) p ∧ partialDerivX (chiTest T N) p ≤ 1) ∧
      (1 ≤ n → n + 1 < N → partialDerivX (chiTest T N) p = 1) := by
  have hj' := Finset.mem_Ico.mp hj
  have h2j_lt : 2 * j < N := by omega
  have hcj := chiXVal_cases hT hTN hN2 h2j_lt
  have hax0 : chiXVal T N (T.x (2 * j)) = 0 := by
    rcases hcj with ⟨j', _, _, h1, _⟩ | ⟨_, _, heq, _⟩ | ⟨hno, _⟩
    · exact h1
    · omega
    · exact (hno j hj).1 rfl |> False.elim
  have hbx0 : chiXVal T N (T.x (2 * j + 1)) = T.hx (2 * j) := by
    rcases hcj with ⟨j', _, heq, _, h2⟩ | ⟨_, _, heq, _⟩ | ⟨hno, _⟩
    · rw [show j' = j by omega] at h2; exact h2
    · omega
    · exact (hno j hj).1 rfl |> False.elim
  rw [(chiTest_derivs_on_openRect hT hTN hN8 h2j_lt hn hp).1, hax0, hbx0, sub_zero,
    div_self (hT.hx_pos (hTN ▸ h2j_lt)).ne', one_mul]
  have hyb := chiYVal_bounds hT hTN hn
  rw [T.openRect_eq_openRectSet] at hp
  have hy01 := segAffine_bounds (hT.y_lt_y (lt_add_one n) (hTN ▸ hn)) hyb.1 hyb.2.2.1
    ⟨hp.2.1.le, hp.2.2.le⟩
  refine ⟨⟨hy01.1, hy01.2.trans (max_le hyb.2.1 hyb.2.2.2)⟩, fun hn1 hn2 ↦ ?_⟩
  have hay1 : chiYVal T N (T.y n) = 1 := by
    rw [chiYVal_at_node hT hTN hn.le]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hn1, hn⟩).elim
  have hby1 : chiYVal T N (T.y (n + 1)) = 1 := by
    rw [chiYVal_at_node hT hTN (Nat.succ_le_of_lt hn)]
    exact ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, hn2⟩).elim
  rw [hay1, hby1, segAffine_def]
  have hyn : T.y (n + 1) - T.y n ≠ 0 := (sub_pos.mpr (hT.y_lt_y (lt_add_one n) (hTN ▸ hn))).ne'
  field_simp [hyn]; ring

/-- Cellwise $L^2$ bounds on `∂_x (chiTest T N)` for even (`2 * j`) and odd (`2 * j + 1`) cells. -/
theorem chiTest_derivX_l2_cell_le {K : ℕ} (hK : 4 ≤ K) {r : ℕ}
    (hr : r ∈ Finset.Ico (1 : ℕ) (2 ^ K)) {n : ℕ} (hn : n < errN K) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let j := 3 * N / 8 + r
    l2NormOn (T.rect (2 * j) n) (partialDerivX (chiTest T N)) ≤
        Real.sqrt (T.hx (2 * j)) * Real.sqrt (T.hy n) ∧
      l2NormOn (T.rect (2 * j + 1) n) (partialDerivX (chiTest T N)) ≤
        4 * Real.sqrt (T.hx (2 * j + 1)) * Real.sqrt (T.hy n) := by
  intro N ε₁ ε₂ T j
  rcases errParams_ok hK with ⟨hR, _, _, hmesh, _, _, _, _, _, _, _, _, _⟩
  have hT_eq : T = bakhvalovMesh N 2 (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def exampleCoeffs N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
  have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
  have hN128 : 128 ≤ N := errN_ge hK
  have hN2 : 2 ∣ N := ⟨4 * 2 ^ K, by dsimp [N]; rw [errN_def]; ring⟩
  have hr' := Finset.mem_Ico.mp hr
  have hj : j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2) := Finset.mem_Ico.mpr
    ⟨by omega, by dsimp [j, N]; rw [errN_def]; omega⟩
  have h2j_lt : 2 * j < N := by dsimp [j, N]; rw [errN_def]; omega
  have h2j1_lt : 2 * j + 1 < N := by dsimp [j, N]; rw [errN_def]; omega
  have hχ_c1 := (chiTest_memFiniteElementSpace hT hTN (by omega)).isPiecewiseC1
  have hdx_rect_le : ∀ {m : ℕ} (hm : m < N) {M : ℝ} (hM : 0 ≤ M)
      (hpt : ∀ p ∈ T.openRect m n, |partialDerivX (chiTest T N) p| ≤ M),
      l2NormOn (T.rect m n) (partialDerivX (chiTest T N)) ≤
        M * Real.sqrt (T.hx m) * Real.sqrt (T.hy n) := fun {m} hm {M} hM hpt ↦ by
    rw [l2NormOn_def, l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n)]
    have hopen_sub : T.openRect m n ⊆ T.rect m n := by
      rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
      exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    have hint_open : IntegrableOn (fun p ↦ partialDerivX (chiTest T N) p ^ 2) (T.openRect m n) :=
      (hχ_c1.integrableOn_partialDerivX_sq_rect (hTN ▸ hm) (hTN ▸ hn)).mono_set hopen_sub
    have hC_int : IntegrableOn (fun _ : ℝ × ℝ ↦ M ^ 2) (T.openRect m n) :=
      (continuousOn_const.integrableOn_compact (T.isCompact_rect m n)).mono_set hopen_sub
    have hm_open : MeasurableSet (T.openRect m n) := by
      rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
    have hsq : l2NormSqOn (T.openRect m n) (partialDerivX (chiTest T N)) ≤
        M ^ 2 * (T.hx m * T.hy n) := by
      rw [l2NormSqOn_def]
      refine (setIntegral_mono_on hint_open hC_int hm_open fun p hp ↦ ?_).trans ?_
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt p hp) 2
      · rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          ← measure_congr (T.rect_ae_eq_openRect m n), ← Measure.real_def, T.rect_eq_rectSet,
          volume_real_rectSet (hT.x_lt_x (lt_add_one m) (hTN ▸ hm)).le
            (hT.y_lt_y (lt_add_one n) (hTN ▸ hn)).le,
          TensorMesh.hx_def, TensorMesh.hy_def]
        exact le_of_eq (by ring)
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    have hhx_nn : 0 ≤ T.hx m := (hT.hx_pos (hTN ▸ hm)).le
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_mul hhx_nn]
    ring
  refine ⟨?_, ?_⟩
  · have h1 := hdx_rect_le h2j_lt zero_le_one fun p hp ↦ by
      have hbd := (chiTest_derivX_even_bounds hT hTN (by omega) hN2 hj hn hp).1
      rw [abs_of_nonneg hbd.1]; exact hbd.2
    simpa only [one_mul] using h1
  · have hcj := chiXVal_cases hT hTN hN2 h2j1_lt
    have hbx0 : chiXVal T N (T.x (2 * j + 1)) = T.hx (2 * j) := by
      rcases hcj with ⟨_, _, heq, _⟩ | ⟨j', _, heq, h1, _⟩ | ⟨hno, _⟩
      · omega
      · rw [show j' = j by omega] at h1; exact h1
      · exact (hno j hj).2 rfl |> False.elim
    have hcx0 : chiXVal T N (T.x (2 * j + 1 + 1)) = 0 := by
      rcases hcj with ⟨_, _, heq, _⟩ | ⟨_, _, _, _, h2⟩ | ⟨hno, _⟩
      · omega
      · exact h2
      · exact (hno j hj).2 rfl |> False.elim
    have hratio : T.hx (2 * j) / T.hx (2 * j + 1) ≤ 4 := (hx_right_cell_bounds hK hr).2.2.2.2.2.1
    refine hdx_rect_le h2j1_lt (by norm_num) fun p hp ↦ ?_
    rw [(chiTest_derivs_on_openRect hT hTN (by omega) h2j1_lt hn hp).1, hbx0, hcx0, zero_sub,
      neg_div, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg (hT.hx_pos (hTN ▸ h2j_lt)).le (hT.hx_pos (hTN ▸ h2j1_lt)).le)]
    have hyb := chiYVal_bounds hT hTN hn
    rw [T.openRect_eq_openRectSet] at hp
    have hy01 := segAffine_bounds (hT.y_lt_y (lt_add_one n) (hTN ▸ hn)) hyb.1 hyb.2.2.1
      ⟨hp.2.1.le, hp.2.2.le⟩
    have hseg : |segAffine (T.y n) (T.y (n + 1)) (chiYVal T N (T.y n))
        (chiYVal T N (T.y (n + 1))) p.2| ≤ 1 := by
      rw [abs_of_nonneg hy01.1]; exact hy01.2.trans (max_le hyb.2.1 hyb.2.2.2)
    have hM_nn : 0 ≤ T.hx (2 * j) / T.hx (2 * j + 1) :=
      div_nonneg (hT.hx_pos (hTN ▸ h2j_lt)).le (hT.hx_pos (hTN ▸ h2j1_lt)).le
    exact (mul_le_of_le_one_right hM_nn hseg).trans hratio

/-- Energy-norm upper bound `energyNorm ε₁ (chiTest T N) ≤ 6 √K ε₂^{1/2} μ₁⁻¹`. -/
theorem energyNorm_chiTest_le {K : ℕ} (hK : 4 ≤ K) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    energyNorm ε₁ (chiTest T N) ≤ 6 * Real.sqrt (K : ℝ) * ε₂ ^ (1 / 2 : ℝ) * μ₁⁻¹ := by
  intro N ε₁ ε₂ μ₁ T
  rcases errParams_ok hK with ⟨hR, _, _, hmesh, _, _, _, _, hμ₁_N, _, hε₁μ₁, hinv_μ₁_eps, _⟩
  have hε₁ := hR.eps1_pos
  have hε₂ := hR.eps2_pos
  have hμ₁ : 0 < μ₁ := hmesh.mu1_pos
  have hN128 : 128 ≤ N := errN_ge hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hT_eq : T = bakhvalovMesh N 2 (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) μ₁ ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def exampleCoeffs N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
  have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
  have hN2 : 2 ∣ N := ⟨4 * 2 ^ K, by dsimp [N]; rw [errN_def]; ring⟩
  have hN_eq : N = 8 * 2 ^ K := errN_def K
  have h38 : ((3 * N / 8 : ℕ) : ℝ) = 3 * (N : ℝ) / 8 := by
    rcases errN_dvd8 K with ⟨q, hq⟩
    have hq' : N = 8 * q := hq
    rw [hq', show 3 * (8 * q) / 8 = 3 * q by omega]; push_cast; ring
  have hχ_mem := chiTest_memFiniteElementSpace hT hTN (by omega)
  have hχ_c1 := hχ_mem.isPiecewiseC1
  set S := Finset.Ico (3 * N / 8 + 1) (N / 2)
  have hS_inj : ∀ j ∈ S, 2 * j < N ∧ 2 * j + 1 < N := fun j hj ↦ by
    have := Finset.mem_Ico.mp hj; omega
  have hharm : ∑ j ∈ S, (j - 3 * N / 8 : ℝ)⁻¹ ≤ (K : ℝ) := by
    have hshift : (∑ j ∈ S, ((j - 3 * N / 8 : ℕ) : ℝ)⁻¹) =
        ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun j _ ↦ j - 3 * N / 8)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
          by have := (Finset.mem_Ico.mp hj).2; rw [hN_eq] at *; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
        (fun r hr ↦ ⟨3 * N / 8 + r, Finset.mem_Ico.mpr
          ⟨by have := (Finset.mem_Ico.mp hr).1; omega,
           by have := (Finset.mem_Ico.mp hr).2; rw [hN_eq]; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    have hcast : ∀ j ∈ S, (j - 3 * N / 8 : ℝ)⁻¹ = ((j - 3 * N / 8 : ℕ) : ℝ)⁻¹ := fun j hj ↦ by
      have : 3 * N / 8 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      rw [Nat.cast_sub this, h38]
    rw [Finset.sum_congr rfl hcast, hshift]
    exact (harmonic_dyadic_bounds K).2
  have hj_bds : ∀ j ∈ S,
      T.hx (2 * j) ≤ (16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ ∧
        T.hx (2 * j + 1) ≤ (16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ ∧
        T.hx (2 * j) / T.hx (2 * j + 1) ≤ 4 := fun j hj ↦ by
    have hr := Finset.mem_Ico.mp hj
    have hb := hx_right_cell_bounds hK (r := j - 3 * N / 8) (Finset.mem_Ico.mpr
      ⟨by omega, by rw [hN_eq] at hr; omega⟩)
    have hj_eq : 3 * N / 8 + (j - 3 * N / 8) = j := by omega
    have hcast : ((j - 3 * N / 8 : ℕ) : ℝ) = (j : ℝ) - 3 * N / 8 := by
      have : 3 * N / 8 ≤ j := by omega
      rw [Nat.cast_sub this, h38]
    dsimp only at hb; rw [hj_eq] at hb
    refine ⟨hb.2.1.trans_eq (by rw [hcast]), hb.2.2.2.2.1.trans_eq (by rw [hcast]),
      hb.2.2.2.2.2.1⟩
  have hl2_cell_zero : ∀ {m n : ℕ} (hm : m < N) (hn : n < N),
      (∀ j ∈ S, m ≠ 2 * j ∧ m ≠ 2 * j + 1) →
      l2NormSqOn (T.rect m n) (chiTest T N) = 0 ∧
        l2NormSqOn (T.rect m n) (partialDerivX (chiTest T N)) = 0 ∧
        l2NormSqOn (T.rect m n) (partialDerivY (chiTest T N)) = 0 := fun {m n} hm hn hno ↦ by
    have hax0 : chiXVal T N (T.x m) = 0 := by
      rw [chiXVal_at_node hT hTN hm.le]
      exact ite_eq_right_iff.mpr fun ⟨⟨j, hj⟩, h1, h2⟩ ↦
        False.elim ((hno j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2 hj)
    have hbx0 : chiXVal T N (T.x (m + 1)) = 0 := by
      rw [chiXVal_at_node hT hTN (Nat.succ_le_of_lt hm)]
      exact ite_eq_right_iff.mpr fun ⟨⟨j, hj⟩, h1, h2⟩ ↦
        False.elim ((hno j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1 (by omega))
    have h0 : Set.EqOn (chiTest T N) 0 (T.rect m n) := fun p hp ↦ by
      rw [chiTest_eq_on_rect hT hTN (by omega) hm hn hp, hax0, hbx0]
      simp [segAffine_def]
    have hdx0 : Set.EqOn (partialDerivX (chiTest T N)) 0 (T.openRect m n) := fun p hp ↦
      chiTest_derivX_eq_zero_of_not_pair hT hTN (by omega) hm hn hno hp
    have hdy0 : Set.EqOn (partialDerivY (chiTest T N)) 0 (T.openRect m n) := fun p hp ↦ by
      rw [(chiTest_derivs_on_openRect hT hTN (by omega) hm hn hp).2, hax0, hbx0]
      simp [segAffine_def]
    have hm_open : MeasurableSet (T.openRect m n) := by
      rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
    refine ⟨by rw [l2NormSqOn_congr (T.measurableSet_rect m n) h0, l2NormSqOn_zero],
      by rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n), l2NormSqOn_congr hm_open hdx0,
        l2NormSqOn_zero],
      by rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n), l2NormSqOn_congr hm_open hdy0,
        l2NormSqOn_zero]⟩
  have hl2_cell_pair : ∀ (j : ℕ) (hj : j ∈ S) (n : ℕ) (hn : n < N),
      (l2NormSqOn (T.rect (2 * j) n) (chiTest T N) +
          l2NormSqOn (T.rect (2 * j + 1) n) (chiTest T N) ≤
        2 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 * T.hy n) ∧
      (l2NormSqOn (T.rect (2 * j) n) (partialDerivX (chiTest T N)) +
          l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivX (chiTest T N)) ≤
        ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ +
          4 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹)) * T.hy n) ∧
      (l2NormSqOn (T.rect (2 * j) n) (partialDerivY (chiTest T N)) +
          l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivY (chiTest T N)) ≤
        (if n = 0 ∨ n = N - 1 then
          2 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 * (T.hy 0)⁻¹ else 0)) := by
    intro j hj n hn
    have h2j_lt : 2 * j < N := (hS_inj j hj).1
    have h2j1_lt : 2 * j + 1 < N := (hS_inj j hj).2
    have hjb := hj_bds j hj
    have hsub_nn : (0 : ℝ) ≤ (j : ℝ) - 3 * (N : ℝ) / 8 := by
      have h1 : 3 * N / 8 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      have h2 : (0 : ℝ) ≤ ((j - 3 * N / 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      rwa [Nat.cast_sub h1, h38] at h2
    have hH_nn : 0 ≤ (16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ :=
      mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hsub_nn))
        (inv_nonneg.mpr hμ₁.le)
    have hcj := chiXVal_cases hT hTN hN2 h2j_lt
    have hax0 : chiXVal T N (T.x (2 * j)) = 0 := by
      rcases hcj with ⟨_, _, _, h1, _⟩ | ⟨_, _, heq, _⟩ | ⟨hno, _⟩
      · exact h1
      · omega
      · exact (hno j hj).1 rfl |> False.elim
    have hbx0 : chiXVal T N (T.x (2 * j + 1)) = T.hx (2 * j) := by
      rcases hcj with ⟨j', _, heq, _, h2⟩ | ⟨_, _, heq, _⟩ | ⟨hno, _⟩
      · rw [show j' = j by omega] at h2; exact h2
      · omega
      · exact (hno j hj).1 rfl |> False.elim
    have hcx0 : chiXVal T N (T.x (2 * j + 1 + 1)) = 0 := by
      have hcj1 := chiXVal_cases hT hTN hN2 h2j1_lt
      rcases hcj1 with ⟨_, _, heq, _⟩ | ⟨_, _, _, _, h2⟩ | ⟨hno, _⟩
      · omega
      · exact h2
      · exact (hno j hj).2 rfl |> False.elim
    have hyb := chiYVal_bounds hT hTN hn
    have hy_seg : ∀ {y : ℝ}, y ∈ Set.Icc (T.y n) (T.y (n + 1)) →
        0 ≤ segAffine (T.y n) (T.y (n + 1)) (chiYVal T N (T.y n))
            (chiYVal T N (T.y (n + 1))) y ∧
          segAffine (T.y n) (T.y (n + 1)) (chiYVal T N (T.y n))
            (chiYVal T N (T.y (n + 1))) y ≤ 1 := fun hy ↦ by
      have h1 := segAffine_bounds (hT.y_lt_y (lt_add_one n) (hTN ▸ hn)) hyb.1 hyb.2.2.1 hy
      exact ⟨h1.1, h1.2.trans (max_le hyb.2.1 hyb.2.2.2)⟩
    have hx_bd0 : ∀ {x : ℝ}, x ∈ Set.Icc (T.x (2 * j)) (T.x (2 * j + 1)) →
        |segAffine (T.x (2 * j)) (T.x (2 * j + 1)) 0 (T.hx (2 * j)) x| ≤ T.hx (2 * j) :=
      fun hx ↦ by
        have h1 := segAffine_bounds (hT.x_lt_x (lt_add_one (2 * j)) (hTN ▸ h2j_lt))
          le_rfl (hT.hx_pos (hTN ▸ h2j_lt)).le hx
        rw [abs_of_nonneg h1.1]; exact h1.2.trans_eq (max_eq_right (hT.hx_pos (hTN ▸ h2j_lt)).le)
    have hx_bd1 : ∀ {x : ℝ}, x ∈ Set.Icc (T.x (2 * j + 1)) (T.x (2 * j + 1 + 1)) →
        |segAffine (T.x (2 * j + 1)) (T.x (2 * j + 1 + 1)) (T.hx (2 * j)) 0 x| ≤
          T.hx (2 * j) := fun hx ↦ by
        have h1 := segAffine_bounds (hT.x_lt_x (lt_add_one (2 * j + 1)) (hTN ▸ h2j1_lt))
          (hT.hx_pos (hTN ▸ h2j_lt)).le le_rfl hx
        rw [abs_of_nonneg h1.1]; exact h1.2.trans_eq (max_eq_left (hT.hx_pos (hTN ▸ h2j_lt)).le)
    have hrect_le : ∀ {m : ℕ} (hm : m < N) {M : ℝ} (hM : 0 ≤ M)
        (hpt : ∀ p ∈ T.openRect m n, |chiTest T N p| ≤ M),
        l2NormSqOn (T.rect m n) (chiTest T N) ≤ T.hx m * T.hy n * M ^ 2 := fun {m} hm {M} _ hpt ↦ by
      rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n)]
      have hopen_sub : T.openRect m n ⊆ T.rect m n := by
        rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
        exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      have hcont : ContinuousOn (fun p ↦ chiTest T N p ^ 2) (T.rect m n) :=
        (hχ_c1.1.mono (hT.rect_subset_unitSquareClosed (hTN ▸ hm) (hTN ▸ hn))).pow 2
      have hint_open : IntegrableOn (fun p ↦ chiTest T N p ^ 2) (T.openRect m n) :=
        (hcont.integrableOn_compact (T.isCompact_rect m n)).mono_set hopen_sub
      have hC_int : IntegrableOn (fun _ : ℝ × ℝ ↦ M ^ 2) (T.openRect m n) :=
        (continuousOn_const.integrableOn_compact (T.isCompact_rect m n)).mono_set hopen_sub
      have hm_open : MeasurableSet (T.openRect m n) := by
        rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
      rw [l2NormSqOn_def]
      refine (setIntegral_mono_on hint_open hC_int hm_open fun p hp ↦ ?_).trans ?_
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt p hp) 2
      · rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          ← measure_congr (T.rect_ae_eq_openRect m n), ← Measure.real_def, T.rect_eq_rectSet,
          volume_real_rectSet (hT.x_lt_x (lt_add_one m) (hTN ▸ hm)).le
            (hT.y_lt_y (lt_add_one n) (hTN ▸ hn)).le,
          TensorMesh.hx_def, TensorMesh.hy_def]
    have hdx_rect_le : ∀ {m : ℕ} (hm : m < N) {M : ℝ} (hM : 0 ≤ M)
        (hpt : ∀ p ∈ T.openRect m n, |partialDerivX (chiTest T N) p| ≤ M),
        l2NormSqOn (T.rect m n) (partialDerivX (chiTest T N)) ≤ T.hx m * T.hy n * M ^ 2 :=
      fun {m} hm {M} _ hpt ↦ by
        rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n)]
        have hopen_sub : T.openRect m n ⊆ T.rect m n := by
          rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
          exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
        have hint_open :
            IntegrableOn (fun p ↦ partialDerivX (chiTest T N) p ^ 2) (T.openRect m n) :=
          (hχ_c1.integrableOn_partialDerivX_sq_rect (hTN ▸ hm) (hTN ▸ hn)).mono_set hopen_sub
        have hC_int : IntegrableOn (fun _ : ℝ × ℝ ↦ M ^ 2) (T.openRect m n) :=
          (continuousOn_const.integrableOn_compact (T.isCompact_rect m n)).mono_set hopen_sub
        have hm_open : MeasurableSet (T.openRect m n) := by
          rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
        rw [l2NormSqOn_def]
        refine (setIntegral_mono_on hint_open hC_int hm_open fun p hp ↦ ?_).trans ?_
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt p hp) 2
        · rw [setIntegral_const, smul_eq_mul, Measure.real_def,
            ← measure_congr (T.rect_ae_eq_openRect m n), ← Measure.real_def, T.rect_eq_rectSet,
            volume_real_rectSet (hT.x_lt_x (lt_add_one m) (hTN ▸ hm)).le
              (hT.y_lt_y (lt_add_one n) (hTN ▸ hn)).le,
            TensorMesh.hx_def, TensorMesh.hy_def]
    have hdy_rect_le : ∀ {m : ℕ} (hm : m < N) {M : ℝ} (hM : 0 ≤ M)
        (hpt : ∀ p ∈ T.openRect m n, |partialDerivY (chiTest T N) p| ≤ M),
        l2NormSqOn (T.rect m n) (partialDerivY (chiTest T N)) ≤ T.hx m * T.hy n * M ^ 2 :=
      fun {m} hm {M} _ hpt ↦ by
        rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect m n)]
        have hopen_sub : T.openRect m n ⊆ T.rect m n := by
          rw [T.openRect_eq_openRectSet, T.rect_eq_rectSet]
          exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
        have hint_open :
            IntegrableOn (fun p ↦ partialDerivY (chiTest T N) p ^ 2) (T.openRect m n) :=
          (hχ_c1.integrableOn_partialDerivY_sq_rect (hTN ▸ hm) (hTN ▸ hn)).mono_set hopen_sub
        have hC_int : IntegrableOn (fun _ : ℝ × ℝ ↦ M ^ 2) (T.openRect m n) :=
          (continuousOn_const.integrableOn_compact (T.isCompact_rect m n)).mono_set hopen_sub
        have hm_open : MeasurableSet (T.openRect m n) := by
          rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
        rw [l2NormSqOn_def]
        refine (setIntegral_mono_on hint_open hC_int hm_open fun p hp ↦ ?_).trans ?_
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt p hp) 2
        · rw [setIntegral_const, smul_eq_mul, Measure.real_def,
            ← measure_congr (T.rect_ae_eq_openRect m n), ← Measure.real_def, T.rect_eq_rectSet,
            volume_real_rectSet (hT.x_lt_x (lt_add_one m) (hTN ▸ hm)).le
              (hT.y_lt_y (lt_add_one n) (hTN ▸ hn)).le,
            TensorMesh.hx_def, TensorMesh.hy_def]
    have hL2_0 : l2NormSqOn (T.rect (2 * j) n) (chiTest T N) ≤
        T.hx (2 * j) * T.hy n * (T.hx (2 * j)) ^ 2 := by
      refine hrect_le h2j_lt (hT.hx_pos (hTN ▸ h2j_lt)).le fun p hp ↦ ?_
      have hp_cl : p ∈ T.rect (2 * j) n := by
        rw [T.openRect_eq_openRectSet] at hp; rw [T.rect_eq_rectSet]
        exact ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
      rw [chiTest_eq_on_rect hT hTN (by omega) h2j_lt hn hp_cl, hax0, hbx0, abs_mul]
      rw [T.rect_def, Set.mem_prod] at hp_cl
      have hy01 := hy_seg hp_cl.2
      exact (mul_le_mul (hx_bd0 hp_cl.1) (by rw [abs_of_nonneg hy01.1]; exact hy01.2)
        (abs_nonneg _) (hT.hx_pos (hTN ▸ h2j_lt)).le).trans_eq (mul_one _)
    have hL2_1 : l2NormSqOn (T.rect (2 * j + 1) n) (chiTest T N) ≤
        T.hx (2 * j + 1) * T.hy n * (T.hx (2 * j)) ^ 2 := by
      refine hrect_le h2j1_lt (hT.hx_pos (hTN ▸ h2j_lt)).le fun p hp ↦ ?_
      have hp_cl : p ∈ T.rect (2 * j + 1) n := by
        rw [T.openRect_eq_openRectSet] at hp; rw [T.rect_eq_rectSet]
        exact ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
      rw [chiTest_eq_on_rect hT hTN (by omega) h2j1_lt hn hp_cl, hbx0, hcx0, abs_mul]
      rw [T.rect_def, Set.mem_prod] at hp_cl
      have hy01 := hy_seg hp_cl.2
      exact (mul_le_mul (hx_bd1 hp_cl.1) (by rw [abs_of_nonneg hy01.1]; exact hy01.2)
        (abs_nonneg _) (hT.hx_pos (hTN ▸ h2j_lt)).le).trans_eq (mul_one _)
    have hL2_pair : l2NormSqOn (T.rect (2 * j) n) (chiTest T N) +
        l2NormSqOn (T.rect (2 * j + 1) n) (chiTest T N) ≤
        2 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 * T.hy n := by
      have hhy : 0 ≤ T.hy n := (hT.hy_pos (hTN ▸ hn)).le
      set H := (16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹
      have h0 : T.hx (2 * j) * T.hy n * (T.hx (2 * j)) ^ 2 ≤ H ^ 3 * T.hy n := by
        calc T.hx (2 * j) * T.hy n * (T.hx (2 * j)) ^ 2 = (T.hx (2 * j)) ^ 3 * T.hy n := by ring
          _ ≤ H ^ 3 * T.hy n := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hT.hx_pos (hTN ▸ h2j_lt)).le hjb.1 3) hhy
      have h1 : T.hx (2 * j + 1) * T.hy n * (T.hx (2 * j)) ^ 2 ≤ H ^ 3 * T.hy n := by
        have hsq : (T.hx (2 * j)) ^ 2 ≤ H ^ 2 :=
          pow_le_pow_left₀ (hT.hx_pos (hTN ▸ h2j_lt)).le hjb.1 2
        calc T.hx (2 * j + 1) * T.hy n * (T.hx (2 * j)) ^ 2
            = T.hx (2 * j + 1) * (T.hx (2 * j)) ^ 2 * T.hy n := by ring
          _ ≤ (H * H ^ 2) * T.hy n := mul_le_mul_of_nonneg_right
              (mul_le_mul hjb.2.1 hsq (sq_nonneg _) hH_nn) hhy
          _ = H ^ 3 * T.hy n := by ring
      linarith
    have hdx_0 : l2NormSqOn (T.rect (2 * j) n) (partialDerivX (chiTest T N)) ≤
        T.hx (2 * j) * T.hy n := by
      refine (hdx_rect_le h2j_lt zero_le_one fun p hp ↦ ?_).trans_eq (by ring)
      have hbd := (chiTest_derivX_even_bounds hT hTN (by omega) hN2 hj hn hp).1
      rw [abs_of_nonneg hbd.1]; exact hbd.2
    have hdx_1 : l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivX (chiTest T N)) ≤
        4 * T.hx (2 * j) * T.hy n := by
      have hM : 0 ≤ T.hx (2 * j) / T.hx (2 * j + 1) :=
        div_nonneg (hT.hx_pos (hTN ▸ h2j_lt)).le (hT.hx_pos (hTN ▸ h2j1_lt)).le
      have h1 := hdx_rect_le h2j1_lt hM fun p hp ↦ by
        rw [(chiTest_derivs_on_openRect hT hTN (by omega) h2j1_lt hn hp).1, hbx0, hcx0, zero_sub,
          neg_div, abs_mul, abs_neg, abs_of_nonneg hM]
        rw [T.openRect_eq_openRectSet] at hp
        have hy01 := hy_seg ⟨hp.2.1.le, hp.2.2.le⟩
        exact mul_le_of_le_one_right hM (by rw [abs_of_nonneg hy01.1]; exact hy01.2)
      have hsimp : T.hx (2 * j + 1) * T.hy n * (T.hx (2 * j) / T.hx (2 * j + 1)) ^ 2 =
          (T.hx (2 * j) / T.hx (2 * j + 1)) * T.hx (2 * j) * T.hy n := by
        have hp' := (hT.hx_pos (hTN ▸ h2j1_lt)).ne'; field_simp [hp']
      rw [hsimp] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hjb.2.2 (hT.hx_pos (hTN ▸ h2j_lt)).le)
        (hT.hy_pos (hTN ▸ hn)).le)
    have hdx_pair : l2NormSqOn (T.rect (2 * j) n) (partialDerivX (chiTest T N)) +
        l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivX (chiTest T N)) ≤
        ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ +
          4 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹)) * T.hy n := by
      have hhy : 0 ≤ T.hy n := (hT.hy_pos (hTN ▸ hn)).le
      linarith [mul_le_mul_of_nonneg_right hjb.1 hhy]
    have hdy_pair : l2NormSqOn (T.rect (2 * j) n) (partialDerivY (chiTest T N)) +
        l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivY (chiTest T N)) ≤
        (if n = 0 ∨ n = N - 1 then
          2 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 * (T.hy 0)⁻¹ else 0) := by
      by_cases hn_end : n = 0 ∨ n = N - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hn_end).elim]
        have hyn_eq : T.hy n = T.hy 0 := by
          rcases hn_end with rfl | rfl
          · rfl
          · have href := hy_bakhvalovMesh_sub (errN_dvd4 K) (by omega) 2 (1 / 2) (1 / 4)
              (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) μ₁ ε₁ (j := 0) (by omega)
            rw [Nat.sub_zero] at href
            rw [hT_eq, href]
        have hyn_pos : 0 < T.hy n := hT.hy_pos (hTN ▸ hn)
        have hM_dy : 0 ≤ (T.hx (2 * j)) * (T.hy n)⁻¹ :=
          mul_nonneg (hT.hx_pos (hTN ▸ h2j_lt)).le (inv_nonneg.mpr hyn_pos.le)
        have hdy_diff : |chiYVal T N (T.y (n + 1)) - chiYVal T N (T.y n)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hyb.1, hyb.2.1, hyb.2.2.1, hyb.2.2.2]
        have hdy0 : l2NormSqOn (T.rect (2 * j) n) (partialDerivY (chiTest T N)) ≤
            T.hx (2 * j) * T.hy n * (T.hx (2 * j) * (T.hy n)⁻¹) ^ 2 := by
          refine hdy_rect_le h2j_lt hM_dy fun p hp ↦ ?_
          rw [(chiTest_derivs_on_openRect hT hTN (by omega) h2j_lt hn hp).2, hax0, hbx0, abs_mul,
            abs_div, abs_of_pos hyn_pos]
          rw [T.openRect_eq_openRectSet] at hp
          have h1 := hx_bd0 ⟨hp.1.1.le, hp.1.2.le⟩
          exact (mul_le_mul h1 (div_le_div_of_nonneg_right hdy_diff hyn_pos.le) (by positivity)
            (hT.hx_pos (hTN ▸ h2j_lt)).le).trans_eq (by rw [one_div])
        have hdy1 : l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivY (chiTest T N)) ≤
            T.hx (2 * j + 1) * T.hy n * (T.hx (2 * j) * (T.hy n)⁻¹) ^ 2 := by
          refine hdy_rect_le h2j1_lt hM_dy fun p hp ↦ ?_
          rw [(chiTest_derivs_on_openRect hT hTN (by omega) h2j1_lt hn hp).2, hbx0, hcx0, abs_mul,
            abs_div, abs_of_pos hyn_pos]
          rw [T.openRect_eq_openRectSet] at hp
          have h1 := hx_bd1 ⟨hp.1.1.le, hp.1.2.le⟩
          exact (mul_le_mul h1 (div_le_div_of_nonneg_right hdy_diff hyn_pos.le) (by positivity)
            (hT.hx_pos (hTN ▸ h2j_lt)).le).trans_eq (by rw [one_div])
        set H := (16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹
        have h0' : T.hx (2 * j) * T.hy n * (T.hx (2 * j) * (T.hy n)⁻¹) ^ 2 ≤
            H ^ 3 * (T.hy 0)⁻¹ := by
          have hid : T.hx (2 * j) * T.hy n * (T.hx (2 * j) * (T.hy n)⁻¹) ^ 2 =
              (T.hx (2 * j)) ^ 3 * (T.hy 0)⁻¹ := by
            rw [← hyn_eq]; field_simp [hyn_pos.ne']
          rw [hid]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hT.hx_pos (hTN ▸ h2j_lt)).le hjb.1 3)
            (by rw [← hyn_eq]; exact inv_nonneg.mpr hyn_pos.le)
        have h1' : T.hx (2 * j + 1) * T.hy n * (T.hx (2 * j) * (T.hy n)⁻¹) ^ 2 ≤
            H ^ 3 * (T.hy 0)⁻¹ := by
          have hid : T.hx (2 * j + 1) * T.hy n * (T.hx (2 * j) * (T.hy n)⁻¹) ^ 2 =
              T.hx (2 * j + 1) * (T.hx (2 * j)) ^ 2 * (T.hy 0)⁻¹ := by
            rw [← hyn_eq]; field_simp [hyn_pos.ne']
          have hmul3 : T.hx (2 * j + 1) * (T.hx (2 * j)) ^ 2 ≤ H ^ 3 := by
            calc T.hx (2 * j + 1) * (T.hx (2 * j)) ^ 2 ≤ H * H ^ 2 :=
                  mul_le_mul hjb.2.1 (pow_le_pow_left₀ (hT.hx_pos (hTN ▸ h2j_lt)).le hjb.1 2)
                    (sq_nonneg _) hH_nn
              _ = H ^ 3 := by ring
          rw [hid]
          exact mul_le_mul_of_nonneg_right hmul3
            (by rw [← hyn_eq]; exact inv_nonneg.mpr hyn_pos.le)
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_end]
        have hn_mid : 1 ≤ n ∧ n + 1 < N := by omega
        have hay1 : chiYVal T N (T.y n) = 1 := by
          rw [chiYVal_at_node hT hTN hn.le]
          exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hn_mid.1, hn⟩).elim
        have hby1 : chiYVal T N (T.y (n + 1)) = 1 := by
          rw [chiYVal_at_node hT hTN (Nat.succ_le_of_lt hn)]
          exact ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, hn_mid.2⟩).elim
        have hm_open : MeasurableSet (T.openRect (2 * j) n) := by
          rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
        have hm1_open : MeasurableSet (T.openRect (2 * j + 1) n) := by
          rw [T.openRect_eq_openRectSet]; exact measurableSet_openRectSet _ _ _ _
        have hdy0_on : Set.EqOn (partialDerivY (chiTest T N)) 0 (T.openRect (2 * j) n) :=
          fun p hp ↦ by
            rw [(chiTest_derivs_on_openRect hT hTN (by omega) h2j_lt hn hp).2, hay1, hby1]; simp
        have hdy1_on : Set.EqOn (partialDerivY (chiTest T N)) 0 (T.openRect (2 * j + 1) n) :=
          fun p hp ↦ by
            rw [(chiTest_derivs_on_openRect hT hTN (by omega) h2j1_lt hn hp).2, hay1, hby1]; simp
        have hdy0 : l2NormSqOn (T.rect (2 * j) n) (partialDerivY (chiTest T N)) = 0 := by
          rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect (2 * j) n),
            l2NormSqOn_congr hm_open hdy0_on, l2NormSqOn_zero]
        have hdy1 : l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivY (chiTest T N)) = 0 := by
          rw [l2NormSqOn_congr_set (T.rect_ae_eq_openRect (2 * j + 1) n),
            l2NormSqOn_congr hm1_open hdy1_on, l2NormSqOn_zero]
        rw [hdy0, hdy1, add_zero]
    exact ⟨hL2_pair, hdx_pair, hdy_pair⟩
  have hS_inj_even : ∀ j ∈ S, 2 * j ∈ Finset.range N := fun j hj ↦
    Finset.mem_range.mpr (hS_inj j hj).1
  have hS_inj_odd : ∀ j ∈ S, 2 * j + 1 ∈ Finset.range N := fun j hj ↦
    Finset.mem_range.mpr (hS_inj j hj).2
  have hsum_split : ∀ (g : ℕ → ℝ), (∀ m < N, (∀ j ∈ S, m ≠ 2 * j ∧ m ≠ 2 * j + 1) → g m = 0) →
      ∑ m ∈ Finset.range N, g m = ∑ j ∈ S, (g (2 * j) + g (2 * j + 1)) := fun g hg ↦ by
    let U : Finset ℕ := S.image (fun j ↦ 2 * j) ∪ S.image (fun j ↦ 2 * j + 1)
    have hU_sub : U ⊆ Finset.range N := Finset.union_subset
      (Finset.image_subset_iff.mpr hS_inj_even) (Finset.image_subset_iff.mpr hS_inj_odd)
    rw [← Finset.sum_subset hU_sub fun m hm hnot ↦ hg m (Finset.mem_range.mp hm) fun j hj ↦ ⟨
      fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)),
      fun h ↦ hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, h.symm⟩))⟩]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩; omega)]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega),
      Finset.sum_image (fun _ _ _ _ h ↦ by omega), ← Finset.sum_add_distrib]
  have hsum_hy : ∑ n ∈ Finset.range N, T.hy n = 1 := by
    rw [← hTN, hT.sum_hy_eq_one]
  have hsum_j_inv3 : ∑ j ∈ S, ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 ≤
      13 * (K : ℝ) * (μ₁⁻¹) ^ 3 := by
    have hle : ∀ j ∈ S, ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 ≤
        13 * (j - 3 * N / 8 : ℝ)⁻¹ * (μ₁⁻¹) ^ 3 := fun j hj ↦ by
      have hr : (1 : ℝ) ≤ (j - 3 * N / 8 : ℝ) := by
        have := (Finset.mem_Ico.mp hj).1
        have h1 : 1 ≤ j - 3 * N / 8 := by omega
        have : (1 : ℝ) ≤ (j - 3 * N / 8 : ℕ) := by exact_mod_cast h1
        rwa [Nat.cast_sub (by omega), h38] at this
      have hinv3 : ((j - 3 * N / 8 : ℝ)⁻¹) ^ 3 ≤ (j - 3 * N / 8 : ℝ)⁻¹ := by
        have hinv1 : (j - 3 * N / 8 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
        have hinv0 : 0 ≤ (j - 3 * N / 8 : ℝ)⁻¹ := by positivity
        nlinarith [sq_nonneg ((j - 3 * N / 8 : ℝ)⁻¹)]
      have hpow16 : (16 / 7 : ℝ) ^ 3 ≤ 13 := by norm_num
      calc ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3
          = (16 / 7 : ℝ) ^ 3 * ((j - 3 * N / 8 : ℝ)⁻¹) ^ 3 * (μ₁⁻¹) ^ 3 := by
            rw [div_eq_mul_inv, mul_inv]; ring
        _ ≤ 13 * (j - 3 * N / 8 : ℝ)⁻¹ * (μ₁⁻¹) ^ 3 := by gcongr
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    gcongr
  have hsum_j_inv1 : ∑ j ∈ S, ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ +
      4 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹)) ≤ 12 * (K : ℝ) * μ₁⁻¹ := by
    have heq : ∀ j ∈ S, ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ +
        4 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹)) =
        (80 / 7 : ℝ) * (j - 3 * N / 8 : ℝ)⁻¹ * μ₁⁻¹ := fun _ _ ↦ by
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul, ← Finset.mul_sum]
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    calc (80 / 7 : ℝ) * (∑ j ∈ S, (j - 3 * N / 8 : ℝ)⁻¹) * μ₁⁻¹
        ≤ (80 / 7 : ℝ) * (K : ℝ) * μ₁⁻¹ := by gcongr
      _ ≤ 12 * (K : ℝ) * μ₁⁻¹ := by
          have : 0 ≤ (K : ℝ) * μ₁⁻¹ := by positivity
          linarith
  have hL2_sum : l2NormSq (chiTest T N) ≤ 26 * (K : ℝ) * (μ₁⁻¹) ^ 3 := by
    rw [hT.l2NormSq_eq_sum_cells (fun m hm n hn ↦ hχ_c1.integrableOn_sq_rect hT hm hn), hTN]
    rw [hsum_split _ fun m hm hno ↦ Finset.sum_eq_zero fun n hn ↦
      (hl2_cell_zero hm (Finset.mem_range.mp hn) hno).1]
    have hpair_sum : ∑ j ∈ S, (∑ n ∈ Finset.range N, l2NormSqOn (T.rect (2 * j) n) (chiTest T N) +
        ∑ n ∈ Finset.range N, l2NormSqOn (T.rect (2 * j + 1) n) (chiTest T N)) ≤
        ∑ j ∈ S, 2 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun n hn ↦
        (hl2_cell_pair j hj n (Finset.mem_range.mp hn)).1).trans ?_
      rw [← Finset.mul_sum, hsum_hy, mul_one]
    refine hpair_sum.trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_j_inv3 zero_le_two).trans_eq (by ring)
  have hdx_sum : l2NormSq (partialDerivX (chiTest T N)) ≤ 12 * (K : ℝ) * μ₁⁻¹ := by
    rw [hT.l2NormSq_eq_sum_cells (fun m hm n hn ↦
        hχ_c1.integrableOn_partialDerivX_sq_rect hm hn), hTN]
    rw [hsum_split _ fun m hm hno ↦ Finset.sum_eq_zero fun n hn ↦
      (hl2_cell_zero hm (Finset.mem_range.mp hn) hno).2.1]
    have hpair_sum : ∑ j ∈ S, (∑ n ∈ Finset.range N,
          l2NormSqOn (T.rect (2 * j) n) (partialDerivX (chiTest T N)) +
        ∑ n ∈ Finset.range N,
          l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivX (chiTest T N))) ≤
        ∑ j ∈ S, ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹ +
          4 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun n hn ↦
        (hl2_cell_pair j hj n (Finset.mem_range.mp hn)).2.1).trans ?_
      rw [← Finset.mul_sum, hsum_hy, mul_one]
    exact hpair_sum.trans hsum_j_inv1
  have hdy_sum : l2NormSq (partialDerivY (chiTest T N)) ≤
      52 * (K : ℝ) * (μ₁⁻¹) ^ 3 * (T.hy 0)⁻¹ := by
    rw [hT.l2NormSq_eq_sum_cells (fun m hm n hn ↦
        hχ_c1.integrableOn_partialDerivY_sq_rect hm hn), hTN]
    rw [hsum_split _ fun m hm hno ↦ Finset.sum_eq_zero fun n hn ↦
      (hl2_cell_zero hm (Finset.mem_range.mp hn) hno).2.2]
    have hpair_sum : ∑ j ∈ S, (∑ n ∈ Finset.range N,
          l2NormSqOn (T.rect (2 * j) n) (partialDerivY (chiTest T N)) +
        ∑ n ∈ Finset.range N,
          l2NormSqOn (T.rect (2 * j + 1) n) (partialDerivY (chiTest T N))) ≤
        ∑ j ∈ S, 4 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 * (T.hy 0)⁻¹ := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun n hn ↦
        (hl2_cell_pair j hj n (Finset.mem_range.mp hn)).2.2).trans ?_
      set A := 2 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 * (T.hy 0)⁻¹
      have hsub : ({0, N - 1} : Finset ℕ) ⊆ Finset.range N := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hite : ∑ n ∈ Finset.range N, (if n = 0 ∨ n = N - 1 then A else 0) = 2 * A := by
        rw [← Finset.sum_subset hsub fun n _ hnot ↦ by
            have hne : n ≠ 0 ∧ n ≠ N - 1 := by
              simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hne.1 hne.2),
          Finset.sum_pair (by omega : (0 : ℕ) ≠ N - 1),
          ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl rfl)).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr rfl)).elim)]
        ring
      rw [hite]; dsimp [A]; ring_nf; rfl
    refine hpair_sum.trans ?_
    have hrew : ∀ j ∈ S, 4 * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 * (T.hy 0)⁻¹ =
        (4 * (T.hy 0)⁻¹) * ((16 / (7 * (j - 3 * N / 8 : ℝ))) * μ₁⁻¹) ^ 3 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hhy0_pos : 0 < T.hy 0 := hT.hy_pos (by rw [hTN]; omega)
    exact (mul_le_mul_of_nonneg_left hsum_j_inv3 (by positivity)).trans_eq (by ring)
  have hε₁_eq : ε₁ = (1 / 1000 : ℝ) ^ 2 * ε₂ ^ 2 := errEps1_def K
  have hsε₁ : Real.sqrt ε₁ = (1 / 1000 : ℝ) * ε₂ := by
    rw [hε₁_eq, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hmu1_inv_le_eps2 : μ₁⁻¹ ≤ (1 / 1000000 : ℝ) * ε₂ := by
    refine hinv_μ₁_eps.trans_eq ?_
    change ε₁ / ε₂ = (1 / 1000000 : ℝ) * ε₂
    rw [hε₁_eq]
    field_simp [hε₂.ne']; ring
  have hhy0_ge : 8 * Real.sqrt ε₁ * (N : ℝ)⁻¹ ≤ T.hy 0 := by
    rw [hT_eq, show (8 : ℝ) = 2 / (1 / 4 : ℝ) by norm_num]
    exact hy_zero_ge hmesh
  have hhy0_pos : 0 < T.hy 0 := hT.hy_pos (by rw [hTN]; omega)
  have hsε₁_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have hhy0_inv : ε₁ * (T.hy 0)⁻¹ * μ₁⁻¹ ≤ (1 / 8000 : ℝ) * ε₂ := by
    have hinv_hy : (T.hy 0)⁻¹ ≤ (N : ℝ) / (8 * Real.sqrt ε₁) :=
      (inv_anti₀ (by positivity) hhy0_ge).trans_eq (by
        rw [div_eq_mul_inv, mul_inv, mul_inv, inv_inv, mul_comm])
    have h1 : ε₁ * (T.hy 0)⁻¹ ≤ (1 / 8 : ℝ) * Real.sqrt ε₁ * (N : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hinv_hy hε₁.le).trans_eq ?_
      conv_lhs => rw [← Real.mul_self_sqrt hε₁.le]
      field_simp [hsε₁_pos.ne']; ring
    have h2 : ε₁ * (T.hy 0)⁻¹ * μ₁⁻¹ ≤ ((1 / 8 : ℝ) * Real.sqrt ε₁ * (N : ℝ)) * (N : ℝ)⁻¹ :=
      mul_le_mul h1 hμ₁_N (inv_nonneg.mpr hμ₁.le) (by positivity)
    refine h2.trans_eq ?_
    rw [mul_assoc, mul_inv_cancel₀ hNpos.ne', mul_one, hsε₁]; ring
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ht1 : ε₁ * l2NormSq (partialDerivX (chiTest T N)) ≤ 24 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdx_sum hε₁.le
    calc ε₁ * l2NormSq (partialDerivX (chiTest T N))
        ≤ 12 * (K : ℝ) * (ε₁ * μ₁) * (μ₁⁻¹) ^ 2 := by
          refine h1.trans_eq ?_; field_simp [hμ₁.ne']; ring
      _ ≤ 12 * (K : ℝ) * (2 * ε₂) * (μ₁⁻¹) ^ 2 := by gcongr
      _ = 24 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by ring
  have ht2 : ε₁ * l2NormSq (partialDerivY (chiTest T N)) ≤ 1 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdy_sum hε₁.le
    calc ε₁ * l2NormSq (partialDerivY (chiTest T N))
        ≤ 52 * (K : ℝ) * (ε₁ * (T.hy 0)⁻¹ * μ₁⁻¹) * (μ₁⁻¹) ^ 2 := by
          refine h1.trans_eq ?_; ring
      _ ≤ 52 * (K : ℝ) * ((1 / 8000 : ℝ) * ε₂) * (μ₁⁻¹) ^ 2 := by gcongr
      _ ≤ 1 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by
          have : 0 ≤ (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by positivity
          linarith
  have ht3 : l2NormSq (chiTest T N) ≤ 1 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by
    calc l2NormSq (chiTest T N)
        ≤ 26 * (K : ℝ) * μ₁⁻¹ * (μ₁⁻¹) ^ 2 := by linarith
      _ ≤ 26 * (K : ℝ) * ((1 / 1000000 : ℝ) * ε₂) * (μ₁⁻¹) ^ 2 := by gcongr
      _ ≤ 1 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by
          have : 0 ≤ (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by positivity
          linarith
  have hE_sq : energyNormSq ε₁ (chiTest T N) ≤ 36 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by
    rw [energyNormSq_def, energyNormSqOn_def, h1SeminormSqOn_def, ← l2NormSq_def, ← l2NormSq_def,
      ← l2NormSq_def]
    have hpos_k : 0 ≤ (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 := by positivity
    linarith [mul_add ε₁ (l2NormSq (partialDerivX (chiTest T N)))
      (l2NormSq (partialDerivY (chiTest T N)))]
  rw [energyNorm_def, energyNormOn_def, ← energyNormSq_def]
  refine (Real.sqrt_le_sqrt hE_sq).trans_eq ?_
  rw [show 36 * (K : ℝ) * ε₂ * (μ₁⁻¹) ^ 2 = (6 ^ 2 * (K : ℝ) * ε₂) * (μ₁⁻¹) ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (inv_nonneg.mpr hμ₁.le), Real.sqrt_eq_rpow ε₂]

end ChiEnergySection

end Papers.arxiv_2011_12718
end
