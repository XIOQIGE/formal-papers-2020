module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Robert J. McCann, "On the
   cardinality of sets in ${\bf R}^d$ obeying a slightly obtuse angle bound", arXiv:2007.13871v4,
   https://arxiv.org/abs/2007.13871v4. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.QuantumAngle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2007_13871.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Minimax Angles, Monotone Inverse, and Projective Line Angles (Appendix A)

This module formalizes the foundational definitions and basic geometry for Appendix A of Lim and
McCann (`arXiv:2007.13871v4`) under standard Lean axioms: using the point-set angle bound
`angleBound` ($\angle A \in [0, \pi]$) from `Defs`, we define the minimax angle $\alpha_d(n)$,
its monotone inverse $N_d(\theta)$, the bridge relating `Projectivization.quantumAngle` on real
projective space $\mathbb{P}_{\mathbb{R}}(V)$ to representative vector angles, and the spherical
line-packing and line-covering profile predicates.

## Main declarations

* `Papers.arxiv_2007_13871.minimaxAngle`: minimal maximal angle $\alpha_d(n)$ over $n$-point
  subsets of $\mathbb{R}^d$, with monotonicity (`minimaxAngle_mono`) and exact low-cardinality
  values (`minimaxAngle_three`, `minimaxAngle_three_four`).
* `Papers.arxiv_2007_13871.maxCardAngle`: monotone inverse
  $N_d(\theta) = \sup \{n \in \mathbb{N} \mid \alpha_d(n) \le \theta\} \in \mathbb{N}\infty$,
  satisfying `le_maxCardAngle_iff`.
* `Papers.arxiv_2007_13871.quantumAngle_mk_eq_min_angle`: bridge identifying
  `Projectivization.quantumAngle` on $\mathbb{P}_{\mathbb{R}}(V)$ with
  $\min(\angle(u, v), \angle(u, -v))$.
* `Papers.arxiv_2007_13871.IsLinePackingProfile`,
  `Papers.arxiv_2007_13871.IsLineCoveringProfile`: spherical line-packing and line-covering
  profile conditions on $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^d)$, plus the planar obstruction
  `not_isLineCoveringProfile_two_four` for $C_2 \equiv 4$ when $\bar\rho > \pi / 2$.

## Source correspondence

* Appendix A, definitions of $\alpha_d(n)$ and $N_d(\theta)$ (with
  $\angle P$ given by `angleBound` from `Defs`): `minimaxAngle`, `minimaxAngle_le_angleBound`,
  `maxCardAngle`, `minimaxAngle_mono`, `maxCardAngle_mono`, `le_maxCardAngle_iff`,
  `encard_le_maxCardAngle`, `maxCardAngle_le_sSup_encard_of_lt`.
* Conditions **(Packing)** and **(Covering)** and planar remark on $C_2 = 4$:
  `IsLinePackingProfile`, `IsLineCoveringProfile`, `not_isLineCoveringProfile_two_four`.
-/

public section

noncomputable section

namespace Papers.arxiv_2007_13871

open scoped RealInnerProductSpace

/-! ### Minimax angle and monotone inverse -/

/-- Any set of cardinality at most $2$ has `angleBound` equal to $0$. -/
private theorem angleBound_eq_zero_of_encard_le_two {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A.encard ≤ 2) : angleBound A = 0 := by
  apply le_antisymm _ (angleBound_nonneg A)
  rw [angleBound_le_iff ⟨le_rfl, Real.pi_pos.le⟩]
  intro x hx y hy z hz hxy hzy
  by_cases hxz : x = z
  · subst hxz; rw [InnerProductGeometry.angle_self (sub_ne_zero.mpr hxy)]
  · exfalso
    have hsub : ({x, y, z} : Set (EuclideanSpace ℝ (Fin d))) ⊆ A := by
      rintro w (rfl | rfl | rfl) <;> assumption
    have h3 : ({x, y, z} : Set (EuclideanSpace ℝ (Fin d))).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [hxy, hxz]), Set.encard_pair hzy.symm]; norm_num
    exact absurd ((h3 ▸ Set.encard_mono hsub).trans hA) (by norm_num)

/-- The minimax angle $\alpha_d(n)$, defined as the infimum of `angleBound P` over all $n$-point
finite subsets $P \subset \mathbb{R}^d$. -/
def minimaxAngle (d n : ℕ) : ℝ :=
  sInf {angleBound (P : Set (EuclideanSpace ℝ (Fin d))) |
    (P : Finset (EuclideanSpace ℝ (Fin d))) (_ : P.card = n)}

theorem minimaxAngle_def (d n : ℕ) :
    minimaxAngle d n = sInf {angleBound (P : Set (EuclideanSpace ℝ (Fin d))) |
      (P : Finset (EuclideanSpace ℝ (Fin d))) (_ : P.card = n)} := by
  rfl

private theorem exists_finset_card_euclideanSpace {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨(Finset.range n).image (fun k : ℕ ↦ EuclideanSpace.single i₀ (k : ℝ)), ?_⟩
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  simpa [PiLp.single_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hab

private theorem bddBelow_minimaxAngle_set (d n : ℕ) :
    BddBelow {angleBound (P : Set (EuclideanSpace ℝ (Fin d))) |
      (P : Finset (EuclideanSpace ℝ (Fin d))) (_ : P.card = n)} :=
  ⟨0, by rintro _ ⟨P, -, rfl⟩; exact angleBound_nonneg _⟩

/-- For every $n$-point finite set $P \subset \mathbb{R}^d$, $\alpha_d(n) \le \angle P$. -/
theorem minimaxAngle_le_angleBound {d n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : P.card = n) : minimaxAngle d n ≤ angleBound (P : Set (EuclideanSpace ℝ (Fin d))) :=
  csInf_le (bddBelow_minimaxAngle_set d n) ⟨P, hP, rfl⟩

/-- The minimax angle $\alpha_d(n)$ is nonnegative. -/
theorem minimaxAngle_nonneg (d n : ℕ) : 0 ≤ minimaxAngle d n := by
  let S : Set ℝ := {angleBound (P : Set (EuclideanSpace ℝ (Fin d))) |
    (P : Finset (EuclideanSpace ℝ (Fin d))) (_ : P.card = n)}
  change 0 ≤ sInf S
  rcases Set.eq_empty_or_nonempty S with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h (by rintro _ ⟨P, -, rfl⟩; exact angleBound_nonneg _)

/-- For $d \ge 1$, the minimax angle $\alpha_d(n)$ is at most $\pi$. -/
theorem minimaxAngle_le_pi {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : minimaxAngle d n ≤ Real.pi := by
  obtain ⟨P, hP⟩ := exists_finset_card_euclideanSpace hd n
  exact (minimaxAngle_le_angleBound hP).trans (angleBound_le_pi _)

/-- For $n \le 2$, $\alpha_d(n) = 0$. -/
theorem minimaxAngle_eq_zero_of_le_two (d : ℕ) {n : ℕ} (hn : n ≤ 2) :
    minimaxAngle d n = 0 := by
  apply le_antisymm _ (minimaxAngle_nonneg d n)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases n with _ | _ | n
    · exact (minimaxAngle_le_angleBound Finset.card_empty).trans
        (angleBound_eq_zero_of_encard_le_two (by simp)).le
    · exact (minimaxAngle_le_angleBound (Finset.card_singleton 0)).trans
        (angleBound_eq_zero_of_encard_le_two (by simp)).le
    · let S : Set ℝ := {angleBound (P : Set (EuclideanSpace ℝ (Fin 0))) |
        (P : Finset (EuclideanSpace ℝ (Fin 0))) (_ : P.card = n + 2)}
      change sInf S ≤ 0
      have hemp : S = ∅ := by
        ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨P, hP, -⟩
        have hsub := Finset.card_le_univ P; simp at hsub; omega
      rw [hemp, Real.sInf_empty]
  · obtain ⟨P, hP⟩ := exists_finset_card_euclideanSpace hd n
    refine (minimaxAngle_le_angleBound hP).trans ?_
    rw [angleBound_eq_zero_of_encard_le_two]
    rw [Set.encard_coe_eq_coe_finsetCard, hP]; exact_mod_cast hn

/-- Monotonicity of the minimax angle: $\alpha_d(m) \le \alpha_d(n)$ whenever $m \le n$ and
$d \ge 1$. -/
theorem minimaxAngle_mono {d : ℕ} (hd : 1 ≤ d) : Monotone (minimaxAngle d) := by
  intro m n hmn
  obtain ⟨Q₀, hQ₀⟩ := exists_finset_card_euclideanSpace hd n
  refine le_csInf ⟨_, Q₀, hQ₀, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨P, hPQ, hP⟩ := Finset.exists_subset_card_eq (hmn.trans_eq hQ.symm)
  exact (minimaxAngle_le_angleBound hP).trans (angleBound_mono (Finset.coe_subset.mpr hPQ))

/-- Every $3$-point subset of $\mathbb{R}^d$ determines at least one angle $\ge \pi / 3$, so
$\pi / 3 \le \alpha_d(n)$ for all $d \ge 1$ and $n \ge 3$. -/
theorem pi_div_three_le_minimaxAngle {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) :
    Real.pi / 3 ≤ minimaxAngle d n := by
  suffices h3 : Real.pi / 3 ≤ minimaxAngle d 3 from h3.trans (minimaxAngle_mono hd hn)
  obtain ⟨P₀, hP₀⟩ := exists_finset_card_euclideanSpace hd 3
  refine le_csInf ⟨_, P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  rw [Finset.card_eq_three] at hP
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hP
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    (({a, b, c} : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))
  change Real.pi / 3 ≤ angleBound T
  have hsum := InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi (a - b)
    (sub_ne_zero.mpr hbc.symm)
  have h1 : InnerProductGeometry.angle (a - b) (c - b) ≤ angleBound T :=
    angle_le_angleBound (by simp [T]) (by simp [T]) (by simp [T]) hab hbc.symm
  have h2 : InnerProductGeometry.angle (a - b) (a - b - (c - b)) ≤ angleBound T := by
    rw [sub_sub_sub_cancel_right, ← InnerProductGeometry.angle_neg_neg, neg_sub, neg_sub]
    exact angle_le_angleBound (by simp [T]) (by simp [T]) (by simp [T]) hab.symm hac.symm
  have h3 : InnerProductGeometry.angle (c - b) (c - b - (a - b)) ≤ angleBound T := by
    rw [sub_sub_sub_cancel_right, ← InnerProductGeometry.angle_neg_neg, neg_sub, neg_sub]
    exact angle_le_angleBound (by simp [T]) (by simp [T]) (by simp [T]) hbc hac
  linarith

private theorem angle_eq_pi_div_three_of_equilateral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x y z : V} {r : ℝ} (hr : 0 < r)
    (hxy : ‖x - y‖ = r) (hzy : ‖z - y‖ = r) (hxz : ‖x - z‖ = r) :
    InnerProductGeometry.angle (x - y) (z - y) = Real.pi / 3 := by
  have hlaw :=
    InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
      (x - y) (z - y)
  rw [sub_sub_sub_cancel_right, hxz, hxy, hzy] at hlaw
  have hcos : Real.cos (InnerProductGeometry.angle (x - y) (z - y)) = 1 / 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hr.ne' hr.ne'); linarith
  rw [← Real.cos_pi_div_three] at hcos
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

/-- For every dimension $d \ge 2$, the minimax angle of $3$ points in $\mathbb{R}^d$ is
$\alpha_d(3) = \pi / 3$. -/
theorem minimaxAngle_three {d : ℕ} (hd : 2 ≤ d) : minimaxAngle d 3 = Real.pi / 3 := by
  classical
  apply le_antisymm _ (pi_div_three_le_minimaxAngle (by omega) le_rfl)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
  have hnorm0 : ‖e₀‖ = 1 := horth.1 i₀
  have hnorm1 : ‖e₁‖ = 1 := horth.1 i₁
  have hinner01 : ⟪e₀, e₁⟫ = 0 := horth.2 hi₀₁
  have hinner10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, hinner01]
  let p₀ : EuclideanSpace ℝ (Fin d) := 0
  let p₁ : EuclideanSpace ℝ (Fin d) := e₀
  let p₂ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁
  have h10 : ‖p₁ - p₀‖ = 1 := by simpa [p₀, p₁] using hnorm0
  have h20 : ‖p₂ - p₀‖ = 1 := by
    have hsq : ‖p₂ - p₀‖ ^ 2 = 1 := by
      rw [sub_zero, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hinner01, hinner10,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm0, hnorm1]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg (p₂ - p₀)]
  have h21 : ‖p₂ - p₁‖ = 1 := by
    have hsub : p₂ - p₁ = (-1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁ := by
      simp only [p₁, p₂]; module
    have hsq : ‖p₂ - p₁‖ ^ 2 = 1 := by
      rw [hsub, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hinner01, hinner10,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm0, hnorm1]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg (p₂ - p₁)]
  have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by rw [h, sub_self, norm_zero] at h10; norm_num at h10
  have hp₀₂ : p₀ ≠ p₂ := fun h ↦ by rw [h, sub_self, norm_zero] at h20; norm_num at h20
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by rw [h, sub_self, norm_zero] at h21; norm_num at h21
  let P : Finset (EuclideanSpace ℝ (Fin d)) := {p₀, p₁, p₂}
  have hcard : P.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hp₀₁, hp₀₂]), Finset.card_pair hp₁₂]
  refine (minimaxAngle_le_angleBound hcard).trans ?_
  rw [angleBound_le_iff ⟨by positivity, by linarith [Real.pi_pos]⟩]
  have hdist : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ‖u - v‖ = 1 := by
    rintro u hu v hv huv
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · simpa [norm_sub_rev] using h10
    · simpa [norm_sub_rev] using h20
    · exact h10
    · exact absurd rfl huv
    · simpa [norm_sub_rev] using h21
    · exact h20
    · exact h21
    · exact absurd rfl huv
  intro x hx y hy z hz hxy hzy
  by_cases hxz : x = z
  · subst hxz; rw [InnerProductGeometry.angle_self (sub_ne_zero.mpr hxy)]; positivity
  · rw [angle_eq_pi_div_three_of_equilateral zero_lt_one (hdist x hx y hy hxy)
      (hdist z hz y hy hzy) (hdist x hx z hz hxz)]

/-- In $\mathbb{R}^3$, the minimax angle of $4$ points is $\alpha_3(4) = \pi / 3$, attained by the
four vertices of a regular tetrahedron. -/
theorem minimaxAngle_three_four : minimaxAngle 3 4 = Real.pi / 3 := by
  classical
  apply le_antisymm _ (pi_div_three_le_minimaxAngle (by decide) (by decide))
  let v₀ : EuclideanSpace ℝ (Fin 3) := 0
  let v₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let v₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1
  let v₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
  let f : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![v₀, v₁, v₂, v₃]
  have hpair : ∀ i j : Fin 4, i ≠ j → ‖f i - f j‖ = Real.sqrt 2 := by
    intro i j hij; rw [EuclideanSpace.norm_eq]; congr 1
    fin_cases i <;> fin_cases j <;> simp_all [f, v₀, v₁, v₂, v₃, Fin.sum_univ_three,
      PiLp.single_apply] <;> norm_num
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; have h := hpair i j hne; rw [hij, sub_self, norm_zero] at h
    exact (Real.sqrt_pos.mpr zero_lt_two).ne' h.symm
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image f
  have hcard : P.card = 4 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  refine (minimaxAngle_le_angleBound hcard).trans
    ((angleBound_le_iff ⟨by positivity, by linarith [Real.pi_pos]⟩).mpr ?_)
  intro x hx y hy z hz hxy hzy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
  by_cases hik : i = k
  · subst hik; rw [InnerProductGeometry.angle_self (sub_ne_zero.mpr hxy)]; positivity
  · rw [angle_eq_pi_div_three_of_equilateral (Real.sqrt_pos.mpr zero_lt_two)
      (hpair i j fun h ↦ hxy (congr_arg f h)) (hpair k j fun h ↦ hzy (congr_arg f h))
      (hpair i k hik)]

/-- The monotone inverse $N_d(\theta) = \sup \{n \in \mathbb{N} \mid \alpha_d(n) \le \theta\}$ in
$\mathbb{N}\infty$. -/
def maxCardAngle (d : ℕ) (θ : ℝ) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : minimaxAngle d n ≤ θ), (n : ℕ∞)

theorem maxCardAngle_def (d : ℕ) (θ : ℝ) :
    maxCardAngle d θ = ⨆ (n : ℕ) (_ : minimaxAngle d n ≤ θ), (n : ℕ∞) := by
  rfl

/-- Monotonicity of $N_d(\theta)$ with respect to the angle threshold $\theta$. -/
theorem maxCardAngle_mono (d : ℕ) : Monotone (maxCardAngle d) :=
  fun _ _ hθ ↦ iSup₂_mono' fun n hn ↦ ⟨n, hn.trans hθ, le_rfl⟩

/-- Galois connection between $\alpha_d(n)$ and $N_d(\theta)$ for $d \ge 1$ and $\theta \ge 0$:
$n \le N_d(\theta)$ if and only if $\alpha_d(n) \le \theta$. -/
@[simp, grind =]
theorem le_maxCardAngle_iff {d n : ℕ} {θ : ℝ} (hd : 1 ≤ d) (hθ : 0 ≤ θ) :
    (n : ℕ∞) ≤ maxCardAngle d θ ↔ minimaxAngle d n ≤ θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_iSup₂ (f := fun (m : ℕ) (_ : minimaxAngle d m ≤ θ) ↦ (m : ℕ∞)) n h⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [minimaxAngle_eq_zero_of_le_two d (Nat.zero_le 2)] using hθ
  · have hlt : ((n - 1 : ℕ) : ℕ∞) < maxCardAngle d θ :=
      (ENat.natCast_lt_natCast.mpr (Nat.sub_lt hn zero_lt_one)).trans_le h
    rw [maxCardAngle, lt_iSup_iff] at hlt
    obtain ⟨m, hm⟩ := hlt; rw [lt_iSup_iff] at hm; obtain ⟨hmθ, hnm⟩ := hm
    exact (minimaxAngle_mono hd (by have := ENat.natCast_lt_natCast.mp hnm; omega)).trans hmθ

/-- Every subset $A \subseteq \mathbb{R}^d$ satisfying $\angle A \le \theta$ has cardinality at
most $N_d(\theta)$. -/
theorem encard_le_maxCardAngle {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 ≤ θ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : angleBound A ≤ θ) :
    A.encard ≤ maxCardAngle d θ := by
  classical
  by_cases hfin : A.Finite
  · obtain ⟨P, rfl⟩ := Set.Finite.exists_finset_coe hfin
    rw [Set.encard_coe_eq_coe_finsetCard, le_maxCardAngle_iff hd hθ]
    exact (minimaxAngle_le_angleBound rfl).trans hA
  · rw [Set.Infinite.encard_eq hfin, top_le_iff]
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨P, hPA, hPcard⟩ := Set.Infinite.exists_subset_card_eq hfin (m + 1)
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ maxCardAngle d θ :=
      (le_maxCardAngle_iff hd hθ).mpr
        ((minimaxAngle_le_angleBound hPcard).trans ((angleBound_mono hPA).trans hA))
    rw [← hm, ENat.natCast_le_natCast] at hle; omega

/-- Right-continuous inverse comparison: for $\theta < \theta'$, $N_d(\theta)$ is bounded above by
the supremum of $|A|$ over subsets $A \subseteq \mathbb{R}^d$ with $\angle A \le \theta'$. -/
theorem maxCardAngle_le_sSup_encard_of_lt {d : ℕ} (hd : 1 ≤ d) {θ θ' : ℝ} (hθ' : θ < θ') :
    maxCardAngle d θ ≤ ⨆ (A : Set (EuclideanSpace ℝ (Fin d))) (_ : angleBound A ≤ θ'),
      A.encard := by
  refine iSup₂_le fun n hn ↦ ?_
  obtain ⟨P₀, hP₀⟩ := exists_finset_card_euclideanSpace hd n
  obtain ⟨_, ⟨P, hPcard, rfl⟩, hPθ'⟩ :=
    (csInf_lt_iff (bddBelow_minimaxAngle_set d n) ⟨_, P₀, hP₀, rfl⟩).mp (hn.trans_lt hθ')
  have hcard : (n : ℕ∞) = (P : Set (EuclideanSpace ℝ (Fin d))).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, hPcard]
  rw [hcard]
  exact le_iSup₂ (f := fun (A : Set (EuclideanSpace ℝ (Fin d))) (_ : angleBound A ≤ θ') ↦
    A.encard) (P : Set (EuclideanSpace ℝ (Fin d))) hPθ'.le

/-- At $\theta = \pi$, $N_d(\pi) = \infty$ for all $d \ge 1$. -/
theorem maxCardAngle_pi {d : ℕ} (hd : 1 ≤ d) : maxCardAngle d Real.pi = ⊤ := by
  rw [eq_top_iff]
  have hinf : Infinite (EuclideanSpace ℝ (Fin d)) := by
    let i₀ : Fin d := ⟨0, by omega⟩
    exact Infinite.of_injective (fun x : ℝ ↦ EuclideanSpace.single i₀ x) fun a b h ↦ by
      simpa [PiLp.single_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) h
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin d))).encard = ⊤ := by simp
  rw [← huniv]
  exact encard_le_maxCardAngle hd Real.pi_nonneg (angleBound_le_pi Set.univ)

/-! ### Undirected line angles and sphere packing/covering profiles -/

/-- On real projective space $\mathbb{P}_{\mathbb{R}}(V)$, `Projectivization.quantumAngle` equals
the minimum unoriented angle between nonzero representatives up to sign. -/
theorem quantumAngle_mk_eq_min_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.quantumAngle (Projectivization.mk ℝ u hu)
        (Projectivization.mk ℝ v hv) =
      min (InnerProductGeometry.angle u v) (InnerProductGeometry.angle u (-v)) := by
  rw [Projectivization.quantumAngle_mk hu hv, Real.norm_eq_abs]
  rcases le_total 0 ⟪u, v⟫ with h | h
  · rw [abs_of_nonneg h, ← InnerProductGeometry.angle, min_eq_left]
    rw [InnerProductGeometry.angle_neg_right]
    have hle : InnerProductGeometry.angle u v ≤ Real.pi / 2 := by
      by_contra hlt; push Not at hlt
      linarith [InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mpr hlt]
    linarith
  · rw [abs_of_nonpos h, ← inner_neg_right, ← norm_neg v, ← InnerProductGeometry.angle,
      min_eq_right]
    rw [InnerProductGeometry.angle_neg_right]
    have hge := InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp h
    linarith

/-- Spherical line-packing profile on $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^d)$: $0 < \bar\rho < \pi /
2$, and for every $\rho \in (0, \bar\rho)$ there exist more than $(c(\bar\rho) / \rho)^{d-1}$
undirected lines through the origin whose pairwise projective angles all exceed $\rho$. -/
def IsLinePackingProfile (d : ℕ) (c : ℝ → ℝ) (ρbar : ℝ) : Prop :=
  0 < ρbar ∧ ρbar < Real.pi / 2 ∧
    ∀ ρ, 0 < ρ → ρ < ρbar →
      ∃ L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d))),
        (c ρbar / ρ) ^ (d - 1) < (L.card : ℝ) ∧
          ∀ ⦃l₁ l₂⦄, l₁ ∈ L → l₂ ∈ L → l₁ ≠ l₂ → ρ < Projectivization.quantumAngle l₁ l₂

theorem isLinePackingProfile_def (d : ℕ) (c : ℝ → ℝ) (ρbar : ℝ) :
    IsLinePackingProfile d c ρbar ↔
      0 < ρbar ∧ ρbar < Real.pi / 2 ∧
        ∀ ρ, 0 < ρ → ρ < ρbar →
          ∃ L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d))),
            (c ρbar / ρ) ^ (d - 1) < (L.card : ℝ) ∧
              ∀ ⦃l₁ l₂⦄, l₁ ∈ L → l₂ ∈ L → l₁ ≠ l₂ →
                ρ < Projectivization.quantumAngle l₁ l₂ := by
  rfl

/-- Spherical line-covering profile on $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^d)$: $0 < \bar\rho <
\pi$, and for every $\rho \in (0, \bar\rho)$ there exist fewer than $(C(\bar\rho) / \rho)^{d-1}$
undirected lines through the origin such that every line makes an angle strictly less than $\rho /
2$ with at least one of them. -/
def IsLineCoveringProfile (d : ℕ) (C : ℝ → ℝ) (ρbar : ℝ) : Prop :=
  0 < ρbar ∧ ρbar < Real.pi ∧
    ∀ ρ, 0 < ρ → ρ < ρbar →
      ∃ L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d))),
        (L.card : ℝ) < (C ρbar / ρ) ^ (d - 1) ∧
          ∀ l : Projectivization ℝ (EuclideanSpace ℝ (Fin d)),
            ∃ l₀ ∈ L, Projectivization.quantumAngle l l₀ < ρ / 2

theorem isLineCoveringProfile_def (d : ℕ) (C : ℝ → ℝ) (ρbar : ℝ) :
    IsLineCoveringProfile d C ρbar ↔
      0 < ρbar ∧ ρbar < Real.pi ∧
        ∀ ρ, 0 < ρ → ρ < ρbar →
          ∃ L : Finset (Projectivization ℝ (EuclideanSpace ℝ (Fin d))),
            (L.card : ℝ) < (C ρbar / ρ) ^ (d - 1) ∧
              ∀ l : Projectivization ℝ (EuclideanSpace ℝ (Fin d)),
                ∃ l₀ ∈ L, Projectivization.quantumAngle l l₀ < ρ / 2 := by
  rfl

/-- In dimension $d = 2$, the constant covering profile $C_2 \equiv 4$ fails `IsLineCoveringProfile`
whenever $\bar\rho > \pi / 2$: at $\rho = \pi / 2$, any set of fewer than $4 / (\pi / 2) < 3$ lines
has cardinality at most $2$ and misses at least one planar line by angle $\ge \pi / 4 = \rho / 2$.
-/
theorem not_isLineCoveringProfile_two_four {ρbar : ℝ} (hρbar : Real.pi / 2 < ρbar) :
    ¬ IsLineCoveringProfile 2 (fun _ ↦ 4) ρbar := by
  classical
  rintro ⟨-, -, hcov⟩
  obtain ⟨L, hcard, hL⟩ := hcov (Real.pi / 2) (by positivity) hρbar
  have hcard_lt3 : (L.card : ℝ) < 3 := by
    have hq : ((4 : ℝ) / (Real.pi / 2)) ^ (2 - 1) < 3 := by
      norm_num; rw [div_div_eq_mul_div, div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    exact hcard.trans hq
  have hcard_le2 : L.card ≤ 2 := Nat.lt_succ_iff.mp (by exact_mod_cast hcard_lt3)
  have hex_orth : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧ ⟪w, u⟫ = 0 := by
    intro u hu
    let w : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (-u 1) + EuclideanSpace.single 1 (u 0)
    refine ⟨w, fun hw0 ↦ ?_, ?_⟩
    · have h0 : u 0 = 0 := by
        simpa [w, PiLp.single_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw0
      have h1 : u 1 = 0 := by
        simpa [w, PiLp.single_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw0
      have hnorm : ‖u‖ = 0 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]; simp
      linarith
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w]; ring
  have hmiss : ∃ l : Projectivization ℝ (EuclideanSpace ℝ (Fin 2)),
      ∀ l₀ ∈ L, Real.pi / 4 ≤ Projectivization.quantumAngle l l₀ := by
    interval_cases hLc : L.card
    · rw [Finset.card_eq_zero] at hLc; subst hLc
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : e₀ ≠ 0 := fun h ↦ by
        simpa [e₀, PiLp.single_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      exact ⟨Projectivization.mk ℝ e₀ he₀, by simp⟩
    · rw [Finset.card_eq_one] at hLc; obtain ⟨l₁, rfl⟩ := hLc
      let u₁ : EuclideanSpace ℝ (Fin 2) := ‖l₁.rep‖⁻¹ • l₁.rep
      have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm l₁.rep_ne_zero
      obtain ⟨w, hw, hwu⟩ := hex_orth u₁ hu₁
      refine ⟨Projectivization.mk ℝ w hw, fun l₀ hl₀ ↦ ?_⟩
      rw [Finset.mem_singleton] at hl₀; subst hl₀
      have hu₁_ne : u₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₁; norm_num at hu₁
      have hmk : l₀ = Projectivization.mk ℝ u₁ hu₁_ne := by
        conv_lhs => rw [← l₀.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
          ⟨‖l₀.rep‖, smul_inv_smul₀ (norm_ne_zero_iff.mpr l₀.rep_ne_zero) _⟩
      rw [hmk, Projectivization.quantumAngle_mk hw hu₁_ne, hwu, norm_zero, zero_div,
        Real.arccos_zero]
      linarith [Real.pi_pos]
    · rw [Finset.card_eq_two] at hLc; obtain ⟨l₁, l₂, hl₁₂, rfl⟩ := hLc
      let v₁ : EuclideanSpace ℝ (Fin 2) := ‖l₁.rep‖⁻¹ • l₁.rep
      let v₂' : EuclideanSpace ℝ (Fin 2) := ‖l₂.rep‖⁻¹ • l₂.rep
      let v₂ : EuclideanSpace ℝ (Fin 2) := if 0 ≤ ⟪v₁, v₂'⟫ then v₂' else -v₂'
      have hv₁ : ‖v₁‖ = 1 := norm_smul_inv_norm l₁.rep_ne_zero
      have hv₂' : ‖v₂'‖ = 1 := norm_smul_inv_norm l₂.rep_ne_zero
      have hv₂ : ‖v₂‖ = 1 := by dsimp [v₂]; split_ifs <;> simp [hv₂']
      have hinner_nonneg : 0 ≤ ⟪v₁, v₂⟫ := by
        dsimp [v₂]; split_ifs with h
        · exact h
        · rw [inner_neg_right]; linarith
      have hv₁_ne : v₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₁; norm_num at hv₁
      have hv₂_ne : v₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₂; norm_num at hv₂
      have hmk₁ : l₁ = Projectivization.mk ℝ v₁ hv₁_ne := by
        conv_lhs => rw [← l₁.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
          ⟨‖l₁.rep‖, smul_inv_smul₀ (norm_ne_zero_iff.mpr l₁.rep_ne_zero) _⟩
      have hmk₂ : l₂ = Projectivization.mk ℝ v₂ hv₂_ne := by
        conv_lhs => rw [← l₂.mk_rep]
        rw [Projectivization.mk_eq_mk_iff']
        dsimp [v₂]; split_ifs
        · exact ⟨‖l₂.rep‖, smul_inv_smul₀ (norm_ne_zero_iff.mpr l₂.rep_ne_zero) _⟩
        · exact ⟨-‖l₂.rep‖, by
            simp [v₂', neg_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr l₂.rep_ne_zero)]⟩
      have hv₁₂_ne : v₁ ≠ v₂ := fun heq ↦ hl₁₂ (by rw [hmk₁, hmk₂]; congr 1)
      let w : EuclideanSpace ℝ (Fin 2) := v₁ - v₂
      have hw : w ≠ 0 := sub_ne_zero.mpr hv₁₂_ne
      have hw_sq : ‖w‖ ^ 2 = 2 * (1 - ⟪v₁, v₂⟫) := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm v₂ v₁, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₁, hv₂]
        ring
      have hlt1 : ⟪v₁, v₂⟫ < 1 := by
        have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw); linarith
      have hbound : ∀ u : EuclideanSpace ℝ (Fin 2), (u = v₁ ∨ u = v₂) →
          |⟪w, u⟫| / (‖w‖ * ‖u‖) ≤ Real.cos (Real.pi / 4) := by
        intro u hu
        have habs : |⟪w, u⟫| = 1 - ⟪v₁, v₂⟫ := by
          rcases hu with rfl | rfl
          · rw [inner_sub_left, real_inner_self_eq_norm_sq, hv₁, one_pow,
              real_inner_comm v₁ v₂, abs_of_pos (by linarith)]
          · rw [inner_sub_left, real_inner_self_eq_norm_sq, hv₂, one_pow,
              abs_of_neg (by linarith)]; ring
        have hu1 : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> assumption
        rw [habs, hu1, mul_one, Real.cos_pi_div_four, div_le_iff₀ (norm_pos_iff.mpr hw)]
        have hsq_le : (1 - ⟪v₁, v₂⟫) ^ 2 ≤ (Real.sqrt 2 / 2 * ‖w‖) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), hw_sq]; nlinarith
        exact le_of_sq_le_sq hsq_le (by positivity)
      refine ⟨Projectivization.mk ℝ w hw, fun l₀ hl₀ ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl₀
      rcases hl₀ with rfl | rfl
      · rw [hmk₁, Projectivization.quantumAngle_mk hw hv₁_ne, Real.norm_eq_abs]
        exact (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm.trans_le
          (Real.arccos_le_arccos (hbound v₁ (Or.inl rfl)))
      · rw [hmk₂, Projectivization.quantumAngle_mk hw hv₂_ne, Real.norm_eq_abs]
        exact (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm.trans_le
          (Real.arccos_le_arccos (hbound v₂ (Or.inr rfl)))
  obtain ⟨l, hl⟩ := hmiss
  obtain ⟨l₀, hl₀, hlt⟩ := hL l
  linarith [hl l₀ hl₀]

end Papers.arxiv_2007_13871
