module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_04124.Defs
public import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Generalized Farkas Certificates and Chvátal–Gomory Cut Lifting

This module formalizes Sections 2.4, 2.5, and 4 (Lemma 4.1) of Dadush and Tiwari, *"On the
Complexity of Branching Proofs"* (`arXiv:2006.04124v1`):

- Generalized Farkas certificates (`IsGenFarkasCert`) certifying empty intersection between a
  compact convex set $K \subseteq \mathbb{R}^n$ and a polyhedron
  `polyhedronSet A b` $= \{x \in \mathbb{R}^n : A x \le b\}$, together with uniform positive lower
  bounds on compact sets (`isGenFarkasCert_iff_exists_pos_lower_bound`).
- Conic Carathéodory support reduction (`exists_sparse_isGenFarkasCert`) and exact existence of
  sparse generalized Farkas certificates with at most $n + 1$ nonzero multipliers
  (`exists_isGenFarkasCert_iff`) via Hahn–Banach separation and affine Farkas duality.
- Nearby polyhedra Farkas alternative (`exists_perturbedPolyhedron_inter_eq_empty`) for
  `perturbedPolyhedron A b eps` $= \{x \in \mathbb{R}^n : A x \le b + \varepsilon\}$.
- Continuity of support functions on nonempty compact sets (`continuous_supportFun`),
  $\ell_1$-neighborhood convergence of maximizing faces (`tendsto_supportFace_l1Ball`), single
  Chvátal–Gomory cut lifting (`cgHalfspace_lift`), and sequential Chvátal–Gomory cut lifting
  (`cgCutList_lift`) from rational supporting faces.

## Main declarations

- `polyhedronSet`, `polyhedronSet_eq_halfspacePolyhedron`, `isClosed_polyhedronSet`,
  `convex_polyhedronSet`.
- `IsGenFarkasCert`, `isGenFarkasCert_iff_exists_pos_lower_bound`.
- `exists_sparse_isGenFarkasCert`, `exists_isGenFarkasCert_iff`.
- `perturbedPolyhedron`, `exists_perturbedPolyhedron_inter_eq_empty`.
- `continuous_supportFun`, `tendsto_supportFace_l1Ball`, `cgHalfspace_lift`, `cgCutList_lift`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`), Sections 2.4, 2.5, and 4:
  - Section 2.4, Definition 2.10: `polyhedronSet`, `IsGenFarkasCert`,
    `isGenFarkasCert_iff_exists_pos_lower_bound`.
  - Section 2.4, Lemma 2.11: `exists_sparse_isGenFarkasCert`,
    `exists_isGenFarkasCert_iff`.
  - Section 2.4, Lemma 2.12: `perturbedPolyhedron`,
    `exists_perturbedPolyhedron_inter_eq_empty`.
  - Section 2.5, Lemma 2.14: `cgHalfspace_lift`.
  - Section 2.5, Lemma 2.15: `tendsto_supportFace_l1Ball`.
  - Section 4, Lemma 4.1: `cgCutList_lift`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### Generalized Farkas certificates (Definition 2.10, Lemma 2.11) -/

section GeneralizedFarkas

/-- The polyhedron $\{x \in \mathbb{R}^n : A x \le b\}$ defined by $A \in \mathbb{R}^{m \times n}$
and $b \in \mathbb{R}^m$. -/
def polyhedronSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b}

/-- Definitional unfolding of `polyhedronSet`. -/
lemma polyhedronSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedronSet A b = {x | A *ᵥ x ≤ b} :=
  rfl

/-- Membership characterization of `polyhedronSet`. -/
@[simp, grind =]
lemma mem_polyhedronSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ polyhedronSet A b ↔ A *ᵥ x ≤ b :=
  Iff.rfl

/-- Bridge between `polyhedronSet` and `Matrix.halfspacePolyhedron`. -/
lemma polyhedronSet_eq_halfspacePolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedronSet A b = A.halfspacePolyhedron b := by
  ext x
  rw [mem_polyhedronSet_iff, Matrix.mem_halfspacePolyhedron_iff]

/-- Every `polyhedronSet A b` is closed in $\mathbb{R}^n$. -/
lemma isClosed_polyhedronSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedronSet A b) := by
  rw [polyhedronSet_eq_halfspacePolyhedron]
  exact A.isClosed_halfspacePolyhedron b

/-- Every `polyhedronSet A b` is convex in $\mathbb{R}^n$. -/
lemma convex_polyhedronSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedronSet A b) := by
  rw [polyhedronSet_eq_halfspacePolyhedron]
  exact A.convex_halfspacePolyhedron b

/-- A generalized Farkas certificate $\lambda \in \mathbb{R}^m_{\ge 0}$ certifying that
$K \cap \{x \in \mathbb{R}^n : A x \le b\} = \emptyset$ via $\lambda \ge 0$ and
$\lambda^\top (A x - b) > 0$ for all $x \in K$. -/
def IsGenFarkasCert {m n : ℕ} (K : Set (Fin n → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∀ x ∈ K, 0 < lam ⬝ᵥ (A *ᵥ x - b)

/-- Definitional unfolding of `IsGenFarkasCert`. -/
lemma isGenFarkasCert_def {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ) (b lam : Fin m → ℝ) :
    IsGenFarkasCert K A b lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∀ x ∈ K, 0 < lam ⬝ᵥ (A *ᵥ x - b) :=
  Iff.rfl

/-- On a compact set $K \subseteq \mathbb{R}^n$, $\lambda \in \mathbb{R}^m_{\ge 0}$ is a
generalized Farkas certificate for $K \cap \{x : A x \le b\}$ if and only if
$\lambda^\top (A x - b)$ is uniformly bounded below on $K$ by some $\delta > 0$. -/
theorem isGenFarkasCert_iff_exists_pos_lower_bound {m n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (A : Matrix (Fin m) (Fin n) ℝ) (b lam : Fin m → ℝ) :
    IsGenFarkasCert K A b lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ lam ⬝ᵥ (A *ᵥ x - b) := by
  rw [isGenFarkasCert_def]
  refine and_congr_right fun _ ↦ ⟨fun hpos ↦ ?_, fun ⟨δ, hδ_pos, hδ_le⟩ x hx ↦
    lt_of_lt_of_le hδ_pos (hδ_le x hx)⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · have hcont : Continuous (fun x : Fin n → ℝ ↦ lam ⬝ᵥ (A *ᵥ x - b)) := by
      simp only [dotProduct, Pi.sub_apply, Matrix.mulVec]
      exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
        ((continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (continuous_apply j)).sub continuous_const)
    obtain ⟨x₀, hx₀, hx₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hcont.continuousOn
    exact ⟨lam ⬝ᵥ (A *ᵥ x₀ - b), hpos x₀ hx₀, fun x hx ↦ hx₀_min hx⟩

/-- Carathéodory sparsity bound for generalized Farkas certificates: every generalized Farkas
certificate for $K \cap \{x : A x \le b\}$ can be replaced by one with at most $n + 1$ nonzero
coordinates. -/
theorem exists_sparse_isGenFarkasCert {m n : ℕ} {K : Set (Fin n → ℝ)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b lam : Fin m → ℝ}
    (hcert : IsGenFarkasCert K A b lam) :
    ∃ lam' : Fin m → ℝ,
      IsGenFarkasCert K A b lam' ∧ (Finset.univ.filter fun i ↦ lam' i ≠ 0).card ≤ n + 1 := by
  classical
  rcases hcert with ⟨hlam, hpos⟩
  let g : Fin m → ℝ × (Fin n → ℝ) := fun i ↦ (-(b i), A i)
  let w : ℝ × (Fin n → ℝ) := ∑ i : Fin m, lam i • g i
  have hw_mem : w ∈ PointedCone.hull ℝ (Set.range g) :=
    Submodule.sum_mem _ fun i _ ↦
      (PointedCone.hull ℝ (Set.range g)).smul_mem (hlam i) (PointedCone.subset_hull ⟨i, rfl⟩)
  obtain ⟨k, hk_le, c, v, hc_pos, hv_mem, _, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hw_mem
  choose idx hidx using hv_mem
  let lam' : Fin m → ℝ := fun i ↦ ∑ r : Fin k, if idx r = i then c r else 0
  have hsum_eq : ∑ i : Fin m, lam' i • g i = w := by
    calc ∑ i : Fin m, lam' i • g i
        = ∑ i : Fin m, ∑ r : Fin k, (if idx r = i then c r else 0) • g i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_smul]
      _ = ∑ r : Fin k, ∑ i : Fin m, (if idx r = i then c r • g i else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ r : Fin k, c r • g (idx r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp
      _ = ∑ r : Fin k, c r • v r := by
            refine Finset.sum_congr rfl fun r _ ↦ by rw [hidx r]
      _ = w := hsum
  have h_b_eq : lam' ⬝ᵥ b = lam ⬝ᵥ b := by
    have h1 := congrArg Prod.fst hsum_eq
    simp only [w, g, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib] at h1
    exact neg_inj.mp h1
  have h_A_eq : Aᵀ *ᵥ lam' = Aᵀ *ᵥ lam := by
    have h2 := congrArg Prod.snd hsum_eq
    simp only [w, g, Prod.snd_sum, Prod.smul_snd] at h2
    ext j
    have hj := congrFun h2 j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  refine ⟨lam', ⟨fun i ↦ Finset.sum_nonneg fun r _ ↦ ?_, fun x hxK ↦ ?_⟩, ?_⟩
  · split_ifs
    · exact (hc_pos r).le
    · exact le_rfl
  · have heval : lam' ⬝ᵥ (A *ᵥ x - b) = lam ⬝ᵥ (A *ᵥ x - b) := by
      rw [dotProduct_sub, dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h_A_eq, h_b_eq]
    rw [heval]
    exact hpos x hxK
  · have hsub : Finset.univ.filter (fun i : Fin m ↦ lam' i ≠ 0) ⊆ Finset.univ.image idx := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_contra himg
      apply hi.2
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : idx r ≠ i := fun h ↦ himg (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩)
      simp [hne]
    have hfinrank : Module.finrank ℝ (ℝ × (Fin n → ℝ)) = n + 1 := by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
      ring
    calc (Finset.univ.filter fun i : Fin m ↦ lam' i ≠ 0).card
        ≤ (Finset.univ.image idx).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
      _ ≤ n + 1 := hfinrank ▸ hk_le

/-- Characterization of empty intersection between a compact convex set $K \subseteq \mathbb{R}^n$
and a polyhedron $\{x \in \mathbb{R}^n : A x \le b\}$ via sparse generalized Farkas certificates
with at most $n + 1$ nonzero multipliers. -/
theorem exists_isGenFarkasCert_iff {m n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    K ∩ polyhedronSet A b = ∅ ↔
      ∃ lam : Fin m → ℝ,
        IsGenFarkasCert K A b lam ∧ (Finset.univ.filter fun i ↦ lam i ≠ 0).card ≤ n + 1 := by
  constructor
  · intro hdisj
    suffices hex : ∃ lam : Fin m → ℝ, IsGenFarkasCert K A b lam by
      obtain ⟨lam, hcert⟩ := hex
      exact exists_sparse_isGenFarkasCert hcert
    by_cases hP_ne : ∃ x : Fin n → ℝ, x ∈ polyhedronSet A b
    · rcases K.eq_empty_or_nonempty with rfl | hK_ne
      · exact ⟨0, fun _ ↦ le_rfl, fun _ hx ↦ False.elim hx⟩
      · have hdisj' : Disjoint K (polyhedronSet A b) := Set.disjoint_iff_inter_eq_empty.mpr hdisj
        obtain ⟨f, u, v, hfK, huv, hfP⟩ := geometric_hahn_banach_compact_closed hK_conv hK_cpt
          (convex_polyhedronSet A b) (isClosed_polyhedronSet A b) hdisj'
        let c : Fin n → ℝ := fun j ↦ -f (Pi.single j 1)
        have hdot (x : Fin n → ℝ) : c ⬝ᵥ x = -f x := by
          conv_rhs => rw [pi_eq_sum_univ' x]
          simp [dotProduct, c, mul_comm]
        have hvalid : ∀ x : Fin n → ℝ, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ -v := by
          intro x hx
          rw [hdot x]
          exact neg_le_neg (hfP x hx).le
        obtain ⟨lam, hlam, hAlam, hlamb⟩ := (A.farkas_affine hP_ne c (-v)).mp hvalid
        refine ⟨lam, hlam, fun x hxK ↦ ?_⟩
        have heval : lam ⬝ᵥ (A *ᵥ x - b) = -f x - lam ⬝ᵥ b := by
          rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAlam, hdot x]
        have hfx : f x < u := hfK x hxK
        linarith
    · have hdual : ∃ lam : Fin m → ℝ, 0 ≤ lam ∧ Aᵀ *ᵥ lam = 0 ∧ lam ⬝ᵥ b < 0 :=
        ((A.xor_exists_mulVec_le b).resolve_left (fun h ↦ hP_ne h.1)).1
      obtain ⟨lam, hlam, hAlam, hlamb⟩ := hdual
      refine ⟨lam, hlam, fun x _ ↦ ?_⟩
      have heval : lam ⬝ᵥ (A *ᵥ x - b) = -(lam ⬝ᵥ b) := by
        rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAlam,
          zero_dotProduct, zero_sub]
      linarith
  · rintro ⟨lam, ⟨hlam, hpos⟩, _⟩
    by_contra hne
    obtain ⟨x, hxK, hxP⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hnonpos : lam ⬝ᵥ (A *ᵥ x - b) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (sub_nonpos.mpr (hxP i))
    exact not_lt_of_ge hnonpos (hpos x hxK)

end GeneralizedFarkas

/-! ### Nearby polyhedra Farkas lemma (Lemma 2.12) -/

section NearbyPolyhedra

/-- The perturbed polyhedron $P_\varepsilon = \{x \in \mathbb{R}^n : A x \le b + \varepsilon\}$. -/
def perturbedPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b eps : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b + eps}

/-- Definitional unfolding of `perturbedPolyhedron`. -/
lemma perturbedPolyhedron_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b eps : Fin m → ℝ) :
    perturbedPolyhedron A b eps = {x | A *ᵥ x ≤ b + eps} :=
  rfl

/-- Membership characterization of `perturbedPolyhedron`. -/
@[simp, grind =]
lemma mem_perturbedPolyhedron_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b eps : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ perturbedPolyhedron A b eps ↔ A *ᵥ x ≤ b + eps :=
  Iff.rfl

/-- Nearby polyhedra Farkas lemma: if $K \subseteq \mathbb{R}^n$ is compact and convex and
disjoint from $\{x : A x \le b\}$, then for any $\varepsilon \in \mathbb{R}^m$, either
$K \cap P_\varepsilon = \emptyset$ or there exists $j$ with $\varepsilon_j > 0$ such that
strengthening constraint $j$ to $b_j + \varepsilon_j - (n + 1)\varepsilon_j$ makes the
intersection with $K$ empty. -/
theorem exists_perturbedPolyhedron_inter_eq_empty {m n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hdisj : K ∩ polyhedronSet A b = ∅) (eps : Fin m → ℝ) :
    K ∩ perturbedPolyhedron A b eps = ∅ ∨
      ∃ j : Fin m, 0 < eps j ∧
        K ∩ perturbedPolyhedron A b
          (fun i ↦ eps i - if i = j then (n + 1 : ℝ) * eps j else 0) = ∅ := by
  classical
  by_cases h_empty : K ∩ perturbedPolyhedron A b eps = ∅
  · exact Or.inl h_empty
  · right
    obtain ⟨x₀, hx₀K, hx₀P⟩ := Set.nonempty_iff_ne_empty.mpr h_empty
    obtain ⟨lam, ⟨hlam, hpos⟩, hcard⟩ :=
      (exists_isGenFarkasCert_iff hK_cpt hK_conv A b).mp hdisj
    have hex_pos : ∃ i : Fin m, 0 < eps i * lam i := by
      by_contra! hle
      have hnonpos : lam ⬝ᵥ (A *ᵥ x₀ - b) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        have h1 : (A *ᵥ x₀) i - b i ≤ eps i := sub_le_iff_le_add'.mpr (hx₀P i)
        have h2 : lam i * ((A *ᵥ x₀) i - b i) ≤ lam i * eps i :=
          mul_le_mul_of_nonneg_left h1 (hlam i)
        exact h2.trans (by rw [mul_comm]; exact hle i)
      exact not_lt_of_ge hnonpos (hpos x₀ hx₀K)
    obtain ⟨i₀, hi₀⟩ := hex_pos
    obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin m ↦ eps i * lam i) ⟨i₀, Finset.mem_univ i₀⟩
    have hj_pos : 0 < eps j * lam j := lt_of_lt_of_le hi₀ (hj_max i₀ (Finset.mem_univ i₀))
    have heps_j_pos : 0 < eps j := pos_of_mul_pos_left hj_pos (hlam j)
    let eps' : Fin m → ℝ := fun i ↦ eps i - if i = j then (n + 1 : ℝ) * eps j else 0
    refine ⟨j, heps_j_pos, ?_⟩
    by_contra hne'
    obtain ⟨x, hxK, hxP'⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ lam i ≠ 0
    have hlameps_le : lam ⬝ᵥ eps ≤ (n + 1 : ℝ) * (eps j * lam j) := by
      calc lam ⬝ᵥ eps
          = ∑ i : Fin m, lam i * eps i := rfl
        _ = ∑ i ∈ S, eps i * lam i := by
            dsimp only [S]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · exact mul_comm _ _
            · push Not at hi
              simp [hi]
        _ ≤ ∑ _i ∈ S, eps j * lam j :=
            Finset.sum_le_sum fun i _ ↦ hj_max i (Finset.mem_univ i)
        _ = (S.card : ℝ) * (eps j * lam j) := by
            simp [nsmul_eq_mul]
        _ ≤ (n + 1 : ℝ) * (eps j * lam j) := by
            gcongr
            exact_mod_cast hcard
    have hlameps'_eq : lam ⬝ᵥ eps' = lam ⬝ᵥ eps - (n + 1 : ℝ) * (eps j * lam j) := by
      have hsplit : ∀ i : Fin m,
          lam i * eps' i =
            lam i * eps i - if i = j then (n + 1 : ℝ) * (eps j * lam j) else 0 := by
        intro i
        dsimp only [eps']
        split_ifs with hij
        · subst hij
          ring
        · ring
      simp only [dotProduct, hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hle_eps' : lam ⬝ᵥ (A *ᵥ x - b) ≤ lam ⬝ᵥ eps' := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hxP' i)) (hlam i)
    linarith [hpos x hxK]

end NearbyPolyhedra

/-! ### Support-face limit and Chvátal–Gomory cut lifting (Lemmas 2.15, 2.14, and 4.1) -/

section CGCutLifting

/-- For a nonempty compact set $K \subseteq \mathbb{R}^n$, its support function $a \mapsto h_K(a)$
is continuous. -/
lemma continuous_supportFun {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) :
    Continuous (supportFun K) := by
  let M : ℝ := ∑ j : Fin n, sSup ((fun x : Fin n → ℝ ↦ |x j|) '' K)
  have hL1_le : ∀ x ∈ K, realL1Norm x ≤ M := by
    intro x hx
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have himg_cpt : IsCompact ((fun y : Fin n → ℝ ↦ |y j|) '' K) :=
      hK_cpt.image (continuous_abs.comp (continuous_apply j))
    exact le_csSup himg_cpt.bddAbove ⟨x, hx, rfl⟩
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact (realL1Norm_nonneg x₀).trans (hL1_le x₀ hx₀)
  have hlip : ∀ u v : Fin n → ℝ, |supportFun K u - supportFun K v| ≤ M * ‖u - v‖ := by
    have hhalf : ∀ u v : Fin n → ℝ, supportFun K u ≤ supportFun K v + M * ‖u - v‖ := by
      intro u v
      rw [supportFun_le_iff hK_ne hK_cpt u]
      intro x hx
      have h1 : u ⬝ᵥ x = v ⬝ᵥ x + (u - v) ⬝ᵥ x := by
        rw [← add_dotProduct, add_sub_cancel]
      have h2 : v ⬝ᵥ x ≤ supportFun K v := dotProduct_le_supportFun hK_cpt v hx
      have h3 : (u - v) ⬝ᵥ x ≤ |(u - v) ⬝ᵥ x| := le_abs_self _
      have h4 : |(u - v) ⬝ᵥ x| ≤ ‖u - v‖ * realL1Norm x :=
        abs_dotProduct_le_norm_mul_realL1Norm (u - v) x
      have h5 : ‖u - v‖ * realL1Norm x ≤ M * ‖u - v‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hL1_le x hx) (norm_nonneg (u - v))
      linarith
    intro u v
    rw [abs_sub_le_iff]
    refine ⟨by linarith [hhalf u v], ?_⟩
    have hvu := hhalf v u
    rw [norm_sub_rev v u] at hvu
    linarith
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun v huv ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at huv
  have h1 : M * ‖v - u‖ ≤ M * (ε / (M + 1)) :=
    mul_le_mul_of_nonneg_left huv.le hM_nonneg
  have h2 : M * (ε / (M + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  exact (hlip v u).trans_lt (h1.trans_lt h2)

/-- Support-face limit lemma: for a nonempty compact set $K \subseteq \mathbb{R}^n$ and a
convergent sequence $a_i \to a_\infty$, the maximizing faces $F_K(a_i)$ eventually enter every
$\ell_1$-neighborhood $F_K(a_\infty) + \varepsilon \mathbb{B}_1^n$. -/
theorem tendsto_supportFace_l1Ball {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (aSeq : ℕ → Fin n → ℝ) (aLim : Fin n → ℝ)
    (hlim : Filter.Tendsto aSeq Filter.atTop (nhds aLim))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ supportFace K (aSeq i),
      ∃ y ∈ supportFace K aLim, realL1Norm (x - y) ≤ ε := by
  by_contra! hneg
  let Finf : Set (Fin n → ℝ) := supportFace K aLim
  let U : Set (Fin n → ℝ) := {x | ∃ y ∈ Finf, realL1Norm (x - y) < ε}
  have hU_open : IsOpen U := by
    have heq : U = ⋃ y ∈ Finf, {x : Fin n → ℝ | realL1Norm (x - y) < ε} := by
      ext x
      simp [U]
    rw [heq]
    refine isOpen_biUnion fun y _ ↦ ?_
    have hcont : Continuous (fun x : Fin n → ℝ ↦ realL1Norm (x - y)) := by
      simp only [realL1Norm_def, Pi.sub_apply]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        continuous_abs.comp ((continuous_apply j).sub continuous_const)
    exact isOpen_Iio.preimage hcont
  let K' : Set (Fin n → ℝ) := K \ U
  have hK'_cpt : IsCompact K' := hK_cpt.diff hU_open
  have hstep : ∀ N : ℕ, ∃ i ≥ N, ∃ x ∈ K', x ∈ supportFace K (aSeq i) := by
    intro N
    obtain ⟨i, hiN, x, hx_face, hx_far⟩ := hneg N
    refine ⟨i, hiN, x, ⟨(mem_supportFace_iff.mp hx_face).1, ?_⟩, hx_face⟩
    rintro ⟨y, hyF, hlt⟩
    exact lt_asymm hlt (hx_far y hyF)
  choose idx hidx_ge xChoice hxChoice_K' hxChoice_face using hstep
  let pair : ℕ → ℕ × (Fin n → ℝ) :=
    Nat.rec (idx 0, xChoice 0) (fun _ p ↦ (idx (p.1 + 1), xChoice (p.1 + 1)))
  let φ : ℕ → ℕ := fun k ↦ (pair k).1
  let xSeq : ℕ → Fin n → ℝ := fun k ↦ (pair k).2
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hidx_ge (φ k + 1))
  have hxSeq_K' : ∀ k : ℕ, xSeq k ∈ K' :=
    Nat.rec (hxChoice_K' 0) (fun k _ ↦ hxChoice_K' ((pair k).1 + 1))
  have hxSeq_face : ∀ k : ℕ, xSeq k ∈ supportFace K (aSeq (φ k)) :=
    Nat.rec (hxChoice_face 0) (fun k _ ↦ hxChoice_face ((pair k).1 + 1))
  obtain ⟨y, hyK', ψ, hψ_strict, hy_lim⟩ := hK'_cpt.tendsto_subseq hxSeq_K'
  have hσ_strict : StrictMono (φ ∘ ψ) := hφ_strict.comp hψ_strict
  have ha_lim : Filter.Tendsto (fun k ↦ aSeq (φ (ψ k))) Filter.atTop (nhds aLim) :=
    hlim.comp hσ_strict.tendsto_atTop
  have hsup_lim : Filter.Tendsto (fun k ↦ supportFun K (aSeq (φ (ψ k))))
      Filter.atTop (nhds (supportFun K aLim)) :=
    ((continuous_supportFun hK_ne hK_cpt).tendsto aLim).comp ha_lim
  have hdot_lim : Filter.Tendsto (fun k ↦ aSeq (φ (ψ k)) ⬝ᵥ xSeq (ψ k))
      Filter.atTop (nhds (aLim ⬝ᵥ y)) := by
    simp only [dotProduct]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).tendsto aLim).comp ha_lim).mul
        (((continuous_apply j).tendsto y).comp hy_lim)
  have hdot_eq : (fun k ↦ aSeq (φ (ψ k)) ⬝ᵥ xSeq (ψ k)) =
      fun k ↦ supportFun K (aSeq (φ (ψ k))) :=
    funext fun k ↦ (mem_supportFace_iff.mp (hxSeq_face (ψ k))).2
  rw [hdot_eq] at hdot_lim
  have hy_face : y ∈ Finf :=
    mem_supportFace_iff.mpr ⟨hyK'.1, tendsto_nhds_unique hdot_lim hsup_lim⟩
  apply hyK'.2
  refine ⟨y, hy_face, ?_⟩
  simpa [realL1Norm_def] using hε

private lemma supportFace_smul_pos {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) {t : ℝ} (ht : 0 < t) (v : Fin n → ℝ) :
    supportFace K (t • v) = supportFace K v := by
  have hsup : supportFun K (t • v) = t * supportFun K v := by
    apply le_antisymm
    · rw [supportFun_le_iff hK_ne hK_cpt]
      intro x hx
      rw [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (dotProduct_le_supportFun hK_cpt v hx) ht.le
    · rw [← le_div_iff₀' ht, supportFun_le_iff hK_ne hK_cpt]
      intro x hx
      rw [le_div_iff₀' ht, ← smul_eq_mul, ← smul_dotProduct]
      exact dotProduct_le_supportFun hK_cpt (t • v) hx
  ext x
  simp only [mem_supportFace_iff, smul_dotProduct, smul_eq_mul, hsup, mul_eq_mul_left_iff,
    ht.ne', or_false]

/-- Lifting a single Chvátal–Gomory cut from a rational supporting face: if
$K \subseteq \mathbb{R}^n$ is nonempty and compact, $c \in \mathbb{Z}^n$ has integer support
value $h_K(c) \in \mathbb{Z}$, and $F = F_K(c)$, then for every $a \in \mathbb{Z}^n$, all
sufficiently large shifts $a + i c$ induce the same Chvátal–Gomory halfspace on $H^=_K(c)$ as $a$
induces on $F$. -/
theorem cgHalfspace_lift {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (c : Fin n → ℤ) (hc_int : ∃ k : ℤ, supportFun K (intToReal c) = (k : ℝ))
    (a : Fin n → ℤ) :
    ∃ N : ℕ, ∀ i ≥ N,
      cgHalfspace K (a + (i : ℤ) • c) ∩ supportingHyperplane K (intToReal c) =
        cgHalfspace (supportFace K (intToReal c)) a ∩ supportingHyperplane K (intToReal c) := by
  obtain ⟨k, hk⟩ := hc_int
  let F : Set (Fin n → ℝ) := supportFace K (intToReal c)
  have hF_ne : F.Nonempty := exists_mem_supportFace hK_ne hK_cpt (intToReal c)
  have hF_cpt : IsCompact F := isCompact_supportFace hK_cpt (intToReal c)
  let b : ℝ := supportFun F (intToReal a)
  let bSeq : ℕ → ℝ := fun i ↦ supportFun K (intToReal (a + (i : ℤ) • c)) - (i : ℝ) * (k : ℝ)
  have hbSeq_ge : ∀ i : ℕ, b ≤ bSeq i := by
    intro i
    rw [supportFun_le_iff hF_ne hF_cpt (intToReal a)]
    intro y hyF
    rcases mem_supportFace_iff.mp hyF with ⟨hyK, hyc⟩
    rw [hk] at hyc
    have hle := dotProduct_le_supportFun hK_cpt (intToReal (a + (i : ℤ) • c)) hyK
    rw [intToReal_add, intToReal_smul, Int.cast_natCast, add_dotProduct, smul_dotProduct,
      smul_eq_mul, hyc] at hle
    dsimp only [bSeq]
    rw [intToReal_add, intToReal_smul, Int.cast_natCast]
    linarith
  let ε₁ : ℝ := ((⌊b⌋ + 1 : ℤ) : ℝ) - b
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]
    push_cast
    linarith [Int.lt_floor_add_one b]
  let ε₂ : ℝ := ε₁ / (2 * ((intLinfNorm a : ℝ) + 1))
  have hε₂_pos : 0 < ε₂ :=
    div_pos hε₁_pos (by positivity)
  let aSeq : ℕ → Fin n → ℝ := fun i ↦ (i : ℝ)⁻¹ • intToReal a + intToReal c
  have haSeq_lim : Filter.Tendsto aSeq Filter.atTop (nhds (intToReal c)) := by
    have hinv : Filter.Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsmul : Filter.Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ • intToReal a)
        Filter.atTop (nhds ((0 : ℝ) • intToReal a)) :=
      hinv.smul tendsto_const_nhds
    simpa [aSeq] using hsmul.add tendsto_const_nhds
  obtain ⟨N₀, hN₀⟩ :=
    tendsto_supportFace_l1Ball hK_ne hK_cpt aSeq (intToReal c) haSeq_lim hε₂_pos
  refine ⟨max N₀ 1, fun i hi ↦ ?_⟩
  have hiN₀ : N₀ ≤ i := le_trans (le_max_left N₀ 1) hi
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right N₀ 1) hi))
  have hbSeq_lt : bSeq i < b + ε₁ := by
    obtain ⟨x, hx_face⟩ := exists_mem_supportFace hK_ne hK_cpt (intToReal (a + (i : ℤ) • c))
    have haSeq_eq : aSeq i = (i : ℝ)⁻¹ • intToReal (a + (i : ℤ) • c) := by
      rw [intToReal_add, intToReal_smul, Int.cast_natCast, smul_add, smul_smul,
        inv_mul_cancel₀ hi_pos.ne', one_smul]
    have hx_aSeq : x ∈ supportFace K (aSeq i) := by
      rw [haSeq_eq, supportFace_smul_pos hK_ne hK_cpt (inv_pos.mpr hi_pos)]
      exact hx_face
    obtain ⟨y, hyF, hxy⟩ := hN₀ i hiN₀ x hx_aSeq
    rcases mem_supportFace_iff.mp hx_face with ⟨hxK, hsup_x⟩
    have hcx : intToReal c ⬝ᵥ x ≤ (k : ℝ) :=
      hk ▸ dotProduct_le_supportFun hK_cpt (intToReal c) hxK
    have hay : intToReal a ⬝ᵥ y ≤ b :=
      dotProduct_le_supportFun hF_cpt (intToReal a) hyF
    have hax_sub : intToReal a ⬝ᵥ (x - y) ≤ (intLinfNorm a : ℝ) * ε₂ := by
      calc intToReal a ⬝ᵥ (x - y)
          ≤ |intToReal a ⬝ᵥ (x - y)| := le_abs_self _
        _ ≤ (intLinfNorm a : ℝ) * realL1Norm (x - y) := abs_intToReal_dotProduct_le a (x - y)
        _ ≤ (intLinfNorm a : ℝ) * ε₂ :=
            mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)
    have hMε₂ : (intLinfNorm a : ℝ) * ε₂ < ε₁ := by
      dsimp only [ε₂]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hM_nonneg : (0 : ℝ) ≤ intLinfNorm a := Nat.cast_nonneg _
      nlinarith
    have hbi_le : bSeq i ≤ intToReal a ⬝ᵥ x := by
      dsimp only [bSeq]
      rw [← hsup_x, intToReal_add, intToReal_smul, Int.cast_natCast, add_dotProduct,
        smul_dotProduct, smul_eq_mul]
      have hmul_le : (i : ℝ) * (intToReal c ⬝ᵥ x) ≤ (i : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hcx hi_pos.le
      linarith
    have hax_eq : intToReal a ⬝ᵥ x = intToReal a ⬝ᵥ (x - y) + intToReal a ⬝ᵥ y := by
      rw [← dotProduct_add, sub_add_cancel]
    linarith
  have hfloor_eq : ⌊bSeq i⌋ = ⌊b⌋ := by
    have hlo : ⌊b⌋ ≤ ⌊bSeq i⌋ := Int.le_floor.mpr ((Int.floor_le b).trans (hbSeq_ge i))
    have hhi : ⌊bSeq i⌋ < ⌊b⌋ + 1 := by
      rw [Int.floor_lt]
      dsimp only [ε₁] at hbSeq_lt
      push_cast at hbSeq_lt ⊢
      linarith
    omega
  ext x
  simp only [Set.mem_inter_iff, mem_cgHalfspace_iff, mem_supportingHyperplane_iff, hk]
  refine and_congr_left fun hcx ↦ ?_
  have hsup_eq : supportFun K (intToReal (a + (i : ℤ) • c)) =
      bSeq i + (((i : ℤ) * k : ℤ) : ℝ) := by
    dsimp only [bSeq]
    push_cast
    ring
  rw [hsup_eq, Int.floor_add_intCast, hfloor_eq, intToReal_add, intToReal_smul,
    Int.cast_natCast, add_dotProduct, smul_dotProduct, smul_eq_mul, hcx]
  push_cast
  constructor <;> intro h <;> linarith

private lemma zipWith_intCast_cons {α γ : Type*} (f : α → ℤ → γ)
    (a : α) (rest : List α) (n : ℕ) (ns : List ℕ) :
    List.zipWith f (a :: rest) ((n :: ns : List ℕ) : List ℤ) =
      f a (n : ℤ) :: List.zipWith f rest ((ns : List ℕ) : List ℤ) :=
  rfl

/-- Lifting a sequence of Chvátal–Gomory cuts from a rational supporting face: if
$K \subseteq \mathbb{R}^n$ is nonempty and compact, $c \in \mathbb{Z}^n$ has integer support
value $h_K(c) \in \mathbb{Z}$, and $F = F_K(c)$, then any finite list $\mathcal{L}$ of integer
cut directions on $F$ lifts to a same-length list of shifts $a_r + m_r c$ on $K$ whose cut
intersection with $H^=_K(c)$ equals $\mathrm{CG}(F, \mathcal{L})$. -/
theorem cgCutList_lift {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (c : Fin n → ℤ) (hc_int : ∃ m : ℤ, supportFun K (intToReal c) = (m : ℝ))
    (L : List (Fin n → ℤ)) :
    ∃ shifts : List ℕ, shifts.length = L.length ∧
      cgCutList K (List.zipWith (fun a m ↦ a + (m : ℤ) • c) L shifts) ∩
        supportingHyperplane K (intToReal c) =
          cgCutList (supportFace K (intToReal c)) L := by
  induction L generalizing K with
  | nil =>
      exact ⟨[], rfl, by simp [supportFace_def]⟩
  | cons a rest ih =>
      obtain ⟨N, hN⟩ := cgHalfspace_lift hK_ne hK_cpt c hc_int a
      let K₁ : Set (Fin n → ℝ) := cgCut K (a + (N : ℤ) • c)
      let F : Set (Fin n → ℝ) := supportFace K (intToReal c)
      let F₁ : Set (Fin n → ℝ) := cgCut F a
      have hK₁F₁ : K₁ ∩ supportingHyperplane K (intToReal c) = F₁ := by
        dsimp only [K₁, F, F₁]
        rw [cgCut_def, cgCut_def, Set.inter_assoc, hN N le_rfl, Set.inter_left_comm,
          Set.inter_comm (cgHalfspace (supportFace K (intToReal c)) a), ← supportFace_def]
      rcases F₁.eq_empty_or_nonempty with hF₁_empty | hF₁_ne
      · refine ⟨N :: List.replicate rest.length 0, by simp, ?_⟩
        rw [zipWith_intCast_cons, cgCutList_cons]
        have hsub : cgCutList K₁ (List.zipWith (fun a m ↦ a + (m : ℤ) • c)
            rest ((List.replicate rest.length 0 : List ℕ) : List ℤ)) ∩
              supportingHyperplane K (intToReal c) ⊆ ∅ := by
          intro x ⟨hx_cut, hx_hyp⟩
          have hxK₁ : x ∈ K₁ := cgCutList_subset K₁ _ hx_cut
          have hxF₁ : x ∈ F₁ := hK₁F₁ ▸ ⟨hxK₁, hx_hyp⟩
          rwa [hF₁_empty] at hxF₁
        change _ = cgCutList F₁ rest
        rw [Set.subset_empty_iff.mp hsub, hF₁_empty, cgCutList_empty]
      · have hK₁_ne : K₁.Nonempty := by
          obtain ⟨y, hy⟩ := hF₁_ne
          exact ⟨y, (hK₁F₁ ▸ hy).1⟩
        have hK₁_cpt : IsCompact K₁ := isCompact_cgCut hK_cpt (a + (N : ℤ) • c)
        have hsup_eq : supportFun K₁ (intToReal c) = supportFun K (intToReal c) := by
          apply le_antisymm
          · exact supportFun_mono hK₁_ne hK_cpt (cgCut_subset K _) (intToReal c)
          · obtain ⟨y, hy⟩ := hF₁_ne
            have hy' : y ∈ K₁ ∧ y ∈ supportingHyperplane K (intToReal c) := by
              simpa [← hK₁F₁] using hy
            rw [← mem_supportingHyperplane_iff.mp hy'.2]
            exact dotProduct_le_supportFun hK₁_cpt (intToReal c) hy'.1
        have hhyp_eq :
            supportingHyperplane K₁ (intToReal c) = supportingHyperplane K (intToReal c) := by
          rw [supportingHyperplane_def, supportingHyperplane_def, hsup_eq]
        have hface_eq : supportFace K₁ (intToReal c) = F₁ := by
          rw [supportFace_def, hhyp_eq, hK₁F₁]
        have hc_int₁ : ∃ m : ℤ, supportFun K₁ (intToReal c) = (m : ℝ) := by
          rwa [hsup_eq]
        obtain ⟨shifts, hlen, hcut⟩ := ih hK₁_ne hK₁_cpt hc_int₁
        refine ⟨N :: shifts, by simp [hlen], ?_⟩
        rw [zipWith_intCast_cons, cgCutList_cons, ← hhyp_eq, hcut, hface_eq]
        rfl

end CGCutLifting

/-! ### Non-vacuity benchmark witnesses -/

section BenchmarkWitnesses

/-- Concrete generalized Farkas certificate on `Fin 2 → ℝ` certifying that $[1/4, 3/4]^2$ is
disjoint from $\{x : x_0 \le 0\}$. -/
theorem isGenFarkasCert_unitHalfBoxFinTwo :
    IsGenFarkasCert unitHalfBoxFinTwo
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
      (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ zero_le_one, fun x hx ↦ ?_⟩
  have h0 : (1 / 4 : ℝ) ≤ x 0 := (hx 0).1
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, Matrix.mulVec, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_mul, h10, zero_mul, add_zero, sub_zero]
  linarith

end BenchmarkWitnesses

end Papers.arxiv_2006_04124
