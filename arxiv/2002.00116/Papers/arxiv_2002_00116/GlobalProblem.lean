module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Brittany A. Erickson,
   Lucas C. Wilcox, "Hybridized Summation-by-Parts Finite Difference Methods", arXiv:2002.00116,
   https://arxiv.org/abs/2002.00116, DOI: https://doi.org/10.1007/s10915-021-01448-5. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.Prestability
public import PaperLib.LinearAlgebra.Matrix.BlockCholesky
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2002_00116.LocalPosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Hybridized Problem, Monolithic System, and Positive Definiteness

This module formalizes the multi-block hybridized summation-by-parts (SBP) problem and its global
symmetric positive definiteness theory from Jeremy E. Kozdon, Brittany A. Erickson, and Lucas C.
Wilcox, *Hybridized Summation-by-Parts Finite Difference Methods* (`arXiv:2002.00116`, Sections 4,
4.2, Appendix A.3, and Table 4):

* **Multi-block hybrid mesh topology**: `HybridMeshTopology`, interface/Neumann/Dirichlet boundary
  classifiers and partition lemmas, block-interface adjacency `BlockAdjacent`, and component-wise
  Dirichlet reachability `HasDirichletReachable`.
* **Interface flux balance and global system matrices**: equivalence between IP-H numerical flux
  continuity and the global trace coupling equation (`interface_coupling_eq_iff`), global matrices
  `globalDiagMatrix`, `globalLocalMatrix`, `globalCouplingMatrix`, `globalMonolithicMatrix`, Schur
  complements `globalSchurD` and `globalSchurM`, static condensation equivalences
  (`schur_volume_elim_iff`, `schur_trace_elim_iff`), and DOF count formulas
  (`global_volumeCount_eq`, `global_traceCount_eq`, `global_monolithicCount_eq`).
* **Interface $2 \times 2$ coupling matrix $\mathbb{T}^j$**: `interfaceCoupling2x2`, symmetry,
  exact zero and positive eigenvalues (`det_interfaceCoupling2x2_sub_zero`,
  `det_interfaceCoupling2x2_sub_second_eig`), completion-of-squares identity
  (`dotProduct_interfaceCoupling2x2_mulVec`), and positive semidefiniteness.
* **Theorem 3 and Corollary 2**: 4-term quadratic form decomposition `globalSchurD_quadForm_eq`,
  positive semidefiniteness `globalSchurD_posSemidef`, strict positive definiteness
  `globalSchurD_posDef` under per-block penalty thresholds and `HasDirichletReachable`,
  positive definiteness of `globalMonolithicMatrix` and `globalSchurM` via block Cholesky / Schur
  complement (`globalMonolithicMatrix_posDef`, `globalSchurM_posDef`), unique solvability
  corollaries, and constant-mode nullspace in the pure-Neumann boundary case.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_00116

open scoped Matrix Kronecker

private theorem conjTranspose_real {m n : Type*} (M : Matrix m n ℝ) : Mᴴ = Mᵀ := by
  ext i j; simp
private theorem inv_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  let u : (n → ℝ)ˣ := ⟨d, fun i ↦ (d i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hd i),
    funext fun i ↦ inv_mul_cancel₀ (hd i)⟩
  change (Matrix.diagonal (u : n → ℝ))⁻¹ = _; rw [Matrix.inv_diagonal, Ring.inverse_unit]; rfl
private theorem dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B₁ B₂ : Matrix m n ℝ) (M : Matrix m m ℝ) (u : n → ℝ) :
    u ⬝ᵥ ((B₁ᵀ * M * B₂) *ᵥ u) = (B₁ *ᵥ u) ⬝ᵥ (M *ᵥ (B₂ *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private theorem blockDiagonal_mulVec_apply {n q : Type*} [Fintype n] [Fintype q] [DecidableEq q]
    (K : q → Matrix n n ℝ) (v : n × q → ℝ) (i : n) (j : q) :
    (Matrix.blockDiagonal K *ᵥ v) (i, j) = (K j *ᵥ fun i' ↦ v (i', j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single j] <;>
    [simp; exact fun j' _ hj' ↦ Finset.sum_eq_zero fun _ _ ↦ (by simp [hj'.symm]); simp]
private theorem dotProduct_blockDiagonal_mulVec {n q : Type*} [Fintype n] [Fintype q]
    [DecidableEq q] (K : q → Matrix n n ℝ) (u v : n × q → ℝ) :
    u ⬝ᵥ (Matrix.blockDiagonal K *ᵥ v) =
      ∑ j : q, (fun i ↦ u (i, j)) ⬝ᵥ (K j *ᵥ fun i ↦ v (i, j)) := by
  simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_apply]
private theorem sum_elim_eq_iff {α β γ : Type*} (a c : α → γ) (b d : β → γ) :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i), funext fun j ↦ congrFun h (.inr j)⟩,
   fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

/-! ## 1. Multi-Block Hybrid Mesh Topology -/

/-- Combinatorial topology of a conforming multi-block quadrilateral mesh with block index set `B`
and interior interface index set `I`. Each interface `f : I` joins a plus block-face `plusOf f`
and a minus block-face `minusOf f`, with all `2 * |I|` interface sides pairwise distinct. -/
@[ext]
structure HybridMeshTopology (B I : Type*) where
  /-- Plus-side `(block, face)` incident to each interface `f : I`. -/
  plusOf : I → B × Fin 4
  /-- Minus-side `(block, face)` incident to each interface `f : I`. -/
  minusOf : I → B × Fin 4
  /-- Boundary selector on non-interface sides (`true` = Neumann, `false` = Dirichlet). -/
  isNeumann : B → Fin 4 → Bool
  /-- All plus and minus interface sides are pairwise distinct block-face pairs. -/
  injective_sides : Function.Injective (Sum.elim plusOf minusOf)

namespace HybridMeshTopology
theorem plusOf_ne_minusOf {B I : Type*} (mesh : HybridMeshTopology B I) (f g : I) :
    mesh.plusOf f ≠ mesh.minusOf g := fun h ↦ by
  cases (mesh.injective_sides h : (Sum.inl f : I ⊕ I) = Sum.inr g)
theorem plusOf_injective {B I : Type*} (mesh : HybridMeshTopology B I) :
    Function.Injective mesh.plusOf := fun _ _ h ↦ Sum.inl.inj (mesh.injective_sides h)
theorem minusOf_injective {B I : Type*} (mesh : HybridMeshTopology B I) :
    Function.Injective mesh.minusOf := fun _ _ h ↦ Sum.inr.inj (mesh.injective_sides h)

/-- Adjacency of two blocks `b₁` and `b₂` across an interior interface `f : I`. -/
def BlockAdjacent {B I : Type*} (mesh : HybridMeshTopology B I) (b₁ b₂ : B) : Prop :=
  ∃ f : I, ((mesh.plusOf f).1 = b₁ ∧ (mesh.minusOf f).1 = b₂) ∨
    ((mesh.plusOf f).1 = b₂ ∧ (mesh.minusOf f).1 = b₁)
theorem blockAdjacent_def {B I : Type*} (mesh : HybridMeshTopology B I) (b₁ b₂ : B) :
    mesh.BlockAdjacent b₁ b₂ = (∃ f : I, ((mesh.plusOf f).1 = b₁ ∧ (mesh.minusOf f).1 = b₂) ∨
      ((mesh.plusOf f).1 = b₂ ∧ (mesh.minusOf f).1 = b₁)) := by rfl
@[simp, grind =] theorem blockAdjacent_iff {B I : Type*} (mesh : HybridMeshTopology B I)
    (b₁ b₂ : B) : mesh.BlockAdjacent b₁ b₂ ↔ ∃ f : I,
      ((mesh.plusOf f).1 = b₁ ∧ (mesh.minusOf f).1 = b₂) ∨
      ((mesh.plusOf f).1 = b₂ ∧ (mesh.minusOf f).1 = b₁) := by rfl
theorem BlockAdjacent.symm {B I : Type*} {mesh : HybridMeshTopology B I} {b₁ b₂ : B}
    (h : mesh.BlockAdjacent b₁ b₂) : mesh.BlockAdjacent b₂ b₁ := by
  obtain ⟨f, hf | hf⟩ := h <;> [exact ⟨f, Or.inr hf⟩; exact ⟨f, Or.inl hf⟩]

section MeshPreds
variable {B I : Type*} [Fintype I] [DecidableEq B]

/-- `true` iff face `k` of block `b` lies on an interior interface `f : I`. -/
def isInterfaceSide (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) : Bool :=
  decide (∃ f : I, mesh.plusOf f = (b, k) ∨ mesh.minusOf f = (b, k))
theorem isInterfaceSide_def (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) :
    mesh.isInterfaceSide b k =
      decide (∃ f : I, mesh.plusOf f = (b, k) ∨ mesh.minusOf f = (b, k)) := by rfl
@[simp, grind =] theorem isInterfaceSide_iff (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) :
    mesh.isInterfaceSide b k = true ↔
      ∃ f : I, mesh.plusOf f = (b, k) ∨ mesh.minusOf f = (b, k) := by
  rw [isInterfaceSide_def, decide_eq_true_eq]
/-- `true` iff face `k` of block `b` is a Neumann boundary face. -/
def isNeumannBoundary (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) : Bool :=
  !mesh.isInterfaceSide b k && mesh.isNeumann b k
theorem isNeumannBoundary_def (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) :
    mesh.isNeumannBoundary b k = (!mesh.isInterfaceSide b k && mesh.isNeumann b k) := by rfl
@[simp, grind =] theorem isNeumannBoundary_iff (mesh : HybridMeshTopology B I) (b : B)
    (k : Fin 4) : mesh.isNeumannBoundary b k = true ↔
      mesh.isInterfaceSide b k = false ∧ mesh.isNeumann b k = true := by
  simp [isNeumannBoundary_def]
/-- `true` iff face `k` of block `b` is a Dirichlet boundary face. -/
def isDirichletBoundary (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) : Bool :=
  !mesh.isInterfaceSide b k && !mesh.isNeumann b k
theorem isDirichletBoundary_def (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) :
    mesh.isDirichletBoundary b k = (!mesh.isInterfaceSide b k && !mesh.isNeumann b k) := by rfl
@[simp, grind =] theorem isDirichletBoundary_iff (mesh : HybridMeshTopology B I) (b : B)
    (k : Fin 4) : mesh.isDirichletBoundary b k = true ↔
      mesh.isInterfaceSide b k = false ∧ mesh.isNeumann b k = false := by
  simp [isDirichletBoundary_def]
theorem isInterfaceSide_of_plusOf (mesh : HybridMeshTopology B I) (f : I) :
    mesh.isInterfaceSide (mesh.plusOf f).1 (mesh.plusOf f).2 = true :=
  (mesh.isInterfaceSide_iff _ _).mpr ⟨f, Or.inl (Prod.eta _)⟩
theorem isInterfaceSide_of_minusOf (mesh : HybridMeshTopology B I) (f : I) :
    mesh.isInterfaceSide (mesh.minusOf f).1 (mesh.minusOf f).2 = true :=
  (mesh.isInterfaceSide_iff _ _).mpr ⟨f, Or.inr (Prod.eta _)⟩
theorem isNeumannBoundary_eq_false_of_isInterfaceSide {mesh : HybridMeshTopology B I} {b : B}
    {k : Fin 4} (h : mesh.isInterfaceSide b k = true) : mesh.isNeumannBoundary b k = false := by
  simp [isNeumannBoundary_def, h]
theorem isDirichletBoundary_eq_false_of_isInterfaceSide {mesh : HybridMeshTopology B I} {b : B}
    {k : Fin 4} (h : mesh.isInterfaceSide b k = true) :
    mesh.isDirichletBoundary b k = false := by simp [isDirichletBoundary_def, h]
theorem isDirichletBoundary_eq_false_of_isNeumannBoundary {mesh : HybridMeshTopology B I} {b : B}
    {k : Fin 4} (h : mesh.isNeumannBoundary b k = true) :
    mesh.isDirichletBoundary b k = false := by
  obtain ⟨hI, hN⟩ := (mesh.isNeumannBoundary_iff b k).mp h; simp [isDirichletBoundary_def, hI, hN]
theorem isNeumannBoundary_eq_false_of_isDirichletBoundary {mesh : HybridMeshTopology B I} {b : B}
    {k : Fin 4} (h : mesh.isDirichletBoundary b k = true) :
    mesh.isNeumannBoundary b k = false := by
  obtain ⟨hI, hN⟩ := (mesh.isDirichletBoundary_iff b k).mp h; simp [isNeumannBoundary_def, hI, hN]
theorem isInterfaceSide_or_isNeumannBoundary_or_isDirichletBoundary
    (mesh : HybridMeshTopology B I) (b : B) (k : Fin 4) : mesh.isInterfaceSide b k = true ∨
      mesh.isNeumannBoundary b k = true ∨ mesh.isDirichletBoundary b k = true := by
  cases hI : mesh.isInterfaceSide b k <;> cases hN : mesh.isNeumann b k <;>
    simp [isNeumannBoundary_def, isDirichletBoundary_def, hI, hN]

/-- Connected-component Dirichlet reachability: every block `b : B` can reach a block `b'` with
a Dirichlet boundary face `k : Fin 4` along the block-interface adjacency graph. -/
def HasDirichletReachable (mesh : HybridMeshTopology B I) : Prop :=
  ∀ b : B, ∃ b' : B, ∃ k : Fin 4,
    Relation.ReflTransGen mesh.BlockAdjacent b b' ∧ mesh.isDirichletBoundary b' k = true
theorem hasDirichletReachable_def (mesh : HybridMeshTopology B I) :
    mesh.HasDirichletReachable = (∀ b : B, ∃ b' : B, ∃ k : Fin 4,
      Relation.ReflTransGen mesh.BlockAdjacent b b' ∧ mesh.isDirichletBoundary b' k = true) := by
  rfl
@[simp, grind =] theorem hasDirichletReachable_iff (mesh : HybridMeshTopology B I) :
    mesh.HasDirichletReachable ↔ ∀ b : B, ∃ b' : B, ∃ k : Fin 4,
      Relation.ReflTransGen mesh.BlockAdjacent b b' ∧
        mesh.isInterfaceSide b' k = false ∧ mesh.isNeumann b' k = false := by
  simp only [hasDirichletReachable_def, isDirichletBoundary_iff]
/-- Under `HasDirichletReachable`, every block `b : B` has at least one non-Neumann face. -/
theorem exists_nonNeumann_of_hasDirichletReachable {mesh : HybridMeshTopology B I}
    (hReach : mesh.HasDirichletReachable) (b : B) :
    ∃ k : Fin 4, mesh.isNeumannBoundary b k = false := by
  obtain ⟨b', k', hPath, hDir⟩ := hReach b
  rcases hPath.cases_head with rfl | ⟨c, ⟨f, ⟨hp, _⟩ | ⟨_, hm⟩⟩, _⟩
  · exact ⟨k', isNeumannBoundary_eq_false_of_isDirichletBoundary hDir⟩
  · exact ⟨(mesh.plusOf f).2, isNeumannBoundary_eq_false_of_isInterfaceSide
      (by simpa only [← hp] using mesh.isInterfaceSide_of_plusOf f)⟩
  · exact ⟨(mesh.minusOf f).2, isNeumannBoundary_eq_false_of_isInterfaceSide
      (by simpa only [← hm] using mesh.isInterfaceSide_of_minusOf f)⟩
/-- If every non-interface face on a nonempty mesh is Neumann, `HasDirichletReachable` fails. -/
theorem allNeumann_not_hasDirichletReachable [Nonempty B] {mesh : HybridMeshTopology B I}
    (hAll : ∀ b : B, ∀ k : Fin 4, mesh.isInterfaceSide b k = false → mesh.isNeumann b k = true) :
    ¬ mesh.HasDirichletReachable := fun hReach ↦ by
  obtain ⟨b⟩ := ‹Nonempty B›; obtain ⟨b', k', _, hDir⟩ := hReach b
  obtain ⟨hI, hN⟩ := (mesh.isDirichletBoundary_iff b' k').mp hDir
  rw [hAll b' k' hI] at hN; cases hN

end MeshPreds
end HybridMeshTopology

/-! ## 2. Interface Flux Continuity, Global Monolithic System, and Schur Complements -/

/-- Interface numerical flux continuity condition $H \hat{\sigma}_{f,B^+} + H \hat{\sigma}_{f,B^-}
= 0$ with jump-shifted traces $\lambda_f \mp \frac{1}{2} \delta_f$ (Equation `eqn:locked:IC`). -/
def interfaceFluxBalance {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (Lp Gp Lm Gm : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (τp τm : Fin (N + 1) → ℝ) (up um : Fin (N + 1) × Fin (N + 1) → ℝ)
    (lamF deltaF : Fin (N + 1) → ℝ) : Prop :=
  weightedIPFlux H Lp Gp τp up (lamF - (1 / 2 : ℝ) • deltaF) +
    weightedIPFlux H Lm Gm τm um (lamF + (1 / 2 : ℝ) • deltaF) = 0
theorem interfaceFluxBalance_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (Lp Gp Lm Gm : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (τp τm : Fin (N + 1) → ℝ) (up um : Fin (N + 1) × Fin (N + 1) → ℝ)
    (lamF deltaF : Fin (N + 1) → ℝ) :
    interfaceFluxBalance H Lp Gp Lm Gm τp τm up um lamF deltaF =
      (weightedIPFlux H Lp Gp τp up (lamF - (1 / 2 : ℝ) • deltaF) +
        weightedIPFlux H Lm Gm τm um (lamF + (1 / 2 : ℝ) • deltaF) = 0) := by rfl
@[simp, grind =] theorem interfaceFluxBalance_iff {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (Lp Gp Lm Gm : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (τp τm : Fin (N + 1) → ℝ) (up um : Fin (N + 1) × Fin (N + 1) → ℝ)
    (lamF deltaF : Fin (N + 1) → ℝ) :
    interfaceFluxBalance H Lp Gp Lm Gm τp τm up um lamF deltaF ↔
      weightedIPFlux H Lp Gp τp up (lamF - (2⁻¹ : ℝ) • deltaF) +
        weightedIPFlux H Lm Gm τm um (lamF + (2⁻¹ : ℝ) • deltaF) = 0 := by
  simp only [interfaceFluxBalance_def, one_div]
private theorem faceCouplingMatrix_transpose_eq {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) :
    (faceCouplingMatrix H L G τ)ᵀ = G - (H * Matrix.diagonal τ) * L := by
  subst hH; rw [faceCouplingMatrix_def, Matrix.transpose_sub, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]; congr 1; congr 1; congr 1; ext i; ring
/-- Equivalence between IP-H interface flux continuity `interfaceFluxBalance` (`eqn:locked:IC`)
and the global face-coupling equation `eqn:global:face:couple`. -/
theorem interface_coupling_eq_iff {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (Lp Gp Lm Gm : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (τp τm : Fin (N + 1) → ℝ) (up um : Fin (N + 1) × Fin (N + 1) → ℝ)
    (lamF deltaF : Fin (N + 1) → ℝ) (hH : H = Matrix.diagonal hW) :
    interfaceFluxBalance H Lp Gp Lm Gm τp τm up um lamF deltaF ↔
      (faceCouplingMatrix H Lp Gp τp)ᵀ *ᵥ up + (faceCouplingMatrix H Lm Gm τm)ᵀ *ᵥ um +
          (H * Matrix.diagonal (τp + τm)) *ᵥ lamF =
        ((1 / 2 : ℝ) • (H * Matrix.diagonal (τp - τm))) *ᵥ deltaF := by
  have hPlus : weightedIPFlux H Lp Gp τp up (lamF - (1 / 2 : ℝ) • deltaF) =
      (faceCouplingMatrix H Lp Gp τp)ᵀ *ᵥ up + (H * Matrix.diagonal τp) *ᵥ lamF -
        (1 / 2 : ℝ) • ((H * Matrix.diagonal τp) *ᵥ deltaF) := by
    rw [weightedIPFlux_def, faceCouplingMatrix_transpose_eq Lp Gp τp hH, Matrix.sub_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_smul]; abel
  have hMinus : weightedIPFlux H Lm Gm τm um (lamF + (1 / 2 : ℝ) • deltaF) =
      (faceCouplingMatrix H Lm Gm τm)ᵀ *ᵥ um + (H * Matrix.diagonal τm) *ᵥ lamF +
        (1 / 2 : ℝ) • ((H * Matrix.diagonal τm) *ᵥ deltaF) := by
    rw [weightedIPFlux_def, faceCouplingMatrix_transpose_eq Lm Gm τm hH, Matrix.sub_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul]; abel
  rw [interfaceFluxBalance_def, hPlus, hMinus, show Matrix.diagonal (τp + τm) =
      Matrix.diagonal τp + Matrix.diagonal τm from by ext i j; by_cases h : i = j <;> simp [h],
    show Matrix.diagonal (τp - τm) = Matrix.diagonal τp - Matrix.diagonal τm from by
      ext i j; by_cases h : i = j <;> simp [h],
    Matrix.mul_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mul_sub, Matrix.sub_mulVec,
    smul_sub]
  constructor <;> intro hEq <;> ext m <;> have hm := congrFun hEq m <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hm ⊢ <;>
    linarith

/-- Interface trace diagonal block $\mathbf{D}_f = H (\tau_+ + \tau_-)$. -/
def interfaceDiagBlock {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (τPlus τMinus : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  H * Matrix.diagonal (τPlus + τMinus)
theorem interfaceDiagBlock_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (τPlus τMinus : Fin (N + 1) → ℝ) :
    interfaceDiagBlock H τPlus τMinus = H * Matrix.diagonal (τPlus + τMinus) := by rfl
@[simp, grind =] theorem interfaceDiagBlock_apply {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (τPlus τMinus : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : interfaceDiagBlock H τPlus τMinus i j = H i j * (τPlus j + τMinus j) :=
  by rw [interfaceDiagBlock_def, Matrix.mul_diagonal, Pi.add_apply]
theorem interfaceDiagBlock_posDef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {τPlus τMinus : Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, 0 < hW m) (hτ : ∀ m, 0 < τPlus m + τMinus m) :
    (interfaceDiagBlock H τPlus τMinus).PosDef := by
  rw [interfaceDiagBlock_def, hH, Matrix.diagonal_mul_diagonal]
  exact Matrix.PosDef.diagonal fun m ↦ mul_pos (hw m) (hτ m)

section GlobalSystem
variable {N : ℕ} {B I : Type*} (mesh : HybridMeshTopology B I)
  (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
  (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
  (cRR cSS cRS : B → Fin (N + 1) → Fin (N + 1) → ℝ) (τ : B → Fin 4 → Fin (N + 1) → ℝ)
/-- Global interface diagonal block matrix $\bar{\mathbf{D}} = \mathrm{blockDiag}(\mathbf{D}_f)$.
-/
def globalDiagMatrix [DecidableEq I] : Matrix (Fin (N + 1) × I) (Fin (N + 1) × I) ℝ :=
  Matrix.blockDiagonal fun f : I ↦ interfaceDiagBlock H
    (τ (mesh.plusOf f).1 (mesh.plusOf f).2) (τ (mesh.minusOf f).1 (mesh.minusOf f).2)
theorem globalDiagMatrix_def [DecidableEq I] : globalDiagMatrix mesh H τ =
    Matrix.blockDiagonal fun f : I ↦ interfaceDiagBlock H
      (τ (mesh.plusOf f).1 (mesh.plusOf f).2) (τ (mesh.minusOf f).1 (mesh.minusOf f).2) := by rfl
@[simp, grind =] theorem globalDiagMatrix_apply [DecidableEq I] (mf mf' : Fin (N + 1) × I) :
    globalDiagMatrix mesh H τ mf mf' = if mf.2 = mf'.2 then H mf.1 mf'.1 *
      (τ (mesh.plusOf mf.2).1 (mesh.plusOf mf.2).2 mf'.1 +
        τ (mesh.minusOf mf.2).1 (mesh.minusOf mf.2).2 mf'.1) else 0 := by
  rcases mf with ⟨m, f⟩; rcases mf' with ⟨m', f'⟩
  rw [globalDiagMatrix_def, Matrix.blockDiagonal_apply]
  split_ifs <;> simp [interfaceDiagBlock_apply]
/-- Face coupling matrix $F_{b,k}$ for block `b` and face `k`. -/
def blockFaceCoupling (b : B) (k : Fin 4) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) ℝ :=
  faceCouplingMatrix H (faceExtract N k)
    (bndDerivOp H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) k) (τ b k)
theorem blockFaceCoupling_def (b : B) (k : Fin 4) :
    blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k = faceCouplingMatrix H (faceExtract N k)
      (bndDerivOp H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) k) (τ b k) := by rfl
@[simp, grind =] theorem blockFaceCoupling_apply (b : B) (k : Fin 4)
    (p : Fin (N + 1) × Fin (N + 1)) (m : Fin (N + 1)) :
    blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k p m =
      bndDerivOp H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) k m p -
        ((faceExtract N k)ᵀ * (H * Matrix.diagonal (τ b k))) p m := by
  rw [blockFaceCoupling_def, faceCouplingMatrix_apply]
/-- Global block-diagonal local problem matrix $\bar{\mathbf{M}} = \mathrm{blockDiag}
(\tilde{\mathbf{M}}_b)$ with Neumann faces eliminated per `mesh.isNeumannBoundary b`. -/
noncomputable def globalLocalMatrix [Fintype I] [DecidableEq B] :
    Matrix ((Fin (N + 1) × Fin (N + 1)) × B) ((Fin (N + 1) × Fin (N + 1)) × B) ℝ :=
  Matrix.blockDiagonal fun b : B ↦ localMatrixNeumann H Q d0 dN A1D (cRR b) (cSS b) (cRS b)
    (cRS b) (τ b) (mesh.isNeumannBoundary b)
theorem globalLocalMatrix_def [Fintype I] [DecidableEq B] :
    globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ =
      Matrix.blockDiagonal fun b : B ↦ localMatrixNeumann H Q d0 dN A1D (cRR b) (cSS b) (cRS b)
        (cRS b) (τ b) (mesh.isNeumannBoundary b) := by rfl
@[simp, grind =] theorem globalLocalMatrix_apply [Fintype I] [DecidableEq B]
    (pb qb : (Fin (N + 1) × Fin (N + 1)) × B) :
    globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ pb qb = if pb.2 = qb.2 then
      volumeMatrix H Q A1D (cRR qb.2) (cSS qb.2) (cRS qb.2) (cRS qb.2) pb.1 qb.1 +
        (∑ k : Fin 4, facePenaltyMatrix H (faceExtract N k)
          (bndDerivOp H Q d0 dN (cRR qb.2) (cSS qb.2) (cRS qb.2) (cRS qb.2) k)
          (τ qb.2 k) pb.1 qb.1) -
        ∑ k : Fin 4, if mesh.isNeumannBoundary qb.2 k then
          (faceCouplingMatrix H (faceExtract N k)
            (bndDerivOp H Q d0 dN (cRR qb.2) (cSS qb.2) (cRS qb.2) (cRS qb.2) k) (τ qb.2 k) *
            (H⁻¹ * (Matrix.diagonal (τ qb.2 k))⁻¹) * (faceCouplingMatrix H (faceExtract N k)
              (bndDerivOp H Q d0 dN (cRR qb.2) (cSS qb.2) (cRS qb.2) (cRS qb.2) k)
              (τ qb.2 k))ᵀ) pb.1 qb.1 else 0 else 0 := by
  rcases pb with ⟨p, b⟩; rcases qb with ⟨q, b'⟩
  rw [globalLocalMatrix_def, Matrix.blockDiagonal_apply]
  by_cases h : b = b' <;> [subst h; simp [h]]; simp [localMatrixNeumann_apply]
/-- Global volume-trace coupling matrix $\bar{\mathbf{F}}$ summing the `plusOf` and `minusOf`
interface face contributions so distinct faces of the same block coupled across an interface are
handled faithfully. -/
def globalCouplingMatrix [DecidableEq B] :
    Matrix ((Fin (N + 1) × Fin (N + 1)) × B) (Fin (N + 1) × I) ℝ :=
  Matrix.of fun pb mf ↦
    (if pb.2 = (mesh.plusOf mf.2).1 then
      blockFaceCoupling H Q d0 dN cRR cSS cRS τ pb.2 (mesh.plusOf mf.2).2 pb.1 mf.1 else 0) +
    (if pb.2 = (mesh.minusOf mf.2).1 then
      blockFaceCoupling H Q d0 dN cRR cSS cRS τ pb.2 (mesh.minusOf mf.2).2 pb.1 mf.1 else 0)
theorem globalCouplingMatrix_def [DecidableEq B] :
    globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ = Matrix.of fun pb mf ↦
      (if pb.2 = (mesh.plusOf mf.2).1 then
        blockFaceCoupling H Q d0 dN cRR cSS cRS τ pb.2 (mesh.plusOf mf.2).2 pb.1 mf.1 else 0) +
      (if pb.2 = (mesh.minusOf mf.2).1 then
        blockFaceCoupling H Q d0 dN cRR cSS cRS τ pb.2 (mesh.minusOf mf.2).2 pb.1 mf.1 else 0) :=
  by rfl
@[simp, grind =] theorem globalCouplingMatrix_apply [DecidableEq B]
    (p : Fin (N + 1) × Fin (N + 1)) (b : B) (m : Fin (N + 1)) (f : I) :
    globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ (p, b) (m, f) =
      (if b = (mesh.plusOf f).1 then
        bndDerivOp H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (mesh.plusOf f).2 m p -
          ((faceExtract N (mesh.plusOf f).2)ᵀ *
            (H * Matrix.diagonal (τ b (mesh.plusOf f).2))) p m else 0) +
      (if b = (mesh.minusOf f).1 then
        bndDerivOp H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (mesh.minusOf f).2 m p -
          ((faceExtract N (mesh.minusOf f).2)ᵀ *
            (H * Matrix.diagonal (τ b (mesh.minusOf f).2))) p m else 0) := by
  simp only [globalCouplingMatrix_def, Matrix.of_apply, blockFaceCoupling_apply]
theorem globalCouplingMatrix_transpose_mulVec [Fintype B] [DecidableEq B]
    (u : (Fin (N + 1) × Fin (N + 1)) × B → ℝ) (m : Fin (N + 1)) (f : I) :
    ((globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ *ᵥ u) (m, f) =
      ((blockFaceCoupling H Q d0 dN cRR cSS cRS τ (mesh.plusOf f).1 (mesh.plusOf f).2)ᵀ *ᵥ
          fun p ↦ u (p, (mesh.plusOf f).1)) m +
        ((blockFaceCoupling H Q d0 dN cRR cSS cRS τ (mesh.minusOf f).1 (mesh.minusOf f).2)ᵀ *ᵥ
          fun p ↦ u (p, (mesh.minusOf f).1)) m := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type_right,
    globalCouplingMatrix_def, Matrix.of_apply]; simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1 <;> [rw [Finset.sum_eq_single (mesh.plusOf f).1];
      rw [Finset.sum_eq_single (mesh.minusOf f).1]] <;> simp_all
theorem globalCouplingMatrix_mulVec [DecidableEq B] [Fintype I]
    (lam : Fin (N + 1) × I → ℝ) (p : Fin (N + 1) × Fin (N + 1)) (b : B) :
    (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ *ᵥ lam) (p, b) = ∑ f : I,
      ((if b = (mesh.plusOf f).1 then
        (blockFaceCoupling H Q d0 dN cRR cSS cRS τ b (mesh.plusOf f).2 *ᵥ
          fun m ↦ lam (m, f)) p else 0) +
      (if b = (mesh.minusOf f).1 then
        (blockFaceCoupling H Q d0 dN cRR cSS cRS τ b (mesh.minusOf f).2 *ᵥ
          fun m ↦ lam (m, f)) p else 0)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, globalCouplingMatrix_def,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; simp only [add_mul, Finset.sum_add_distrib]
  congr 1 <;> [by_cases h : b = (mesh.plusOf f).1; by_cases h : b = (mesh.minusOf f).1] <;>
    simp [h]
/-- Global monolithic saddle-point matrix
$\begin{bmatrix} \bar{\mathbf{M}} & \bar{\mathbf{F}} \\ \bar{\mathbf{F}}^T & \bar{\mathbf{D}}
\end{bmatrix}$ (Equation `eqn:full:system`). -/
noncomputable def globalMonolithicMatrix [Fintype I] [DecidableEq B] [DecidableEq I] :
    Matrix (((Fin (N + 1) × Fin (N + 1)) × B) ⊕ (Fin (N + 1) × I))
      (((Fin (N + 1) × Fin (N + 1)) × B) ⊕ (Fin (N + 1) × I)) ℝ :=
  Matrix.fromBlocks (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)
    (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)
    (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ (globalDiagMatrix mesh H τ)
theorem globalMonolithicMatrix_def [Fintype I] [DecidableEq B] [DecidableEq I] :
    globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ =
      Matrix.fromBlocks (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)
        (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)
        (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ (globalDiagMatrix mesh H τ) := by rfl
@[simp, grind =] theorem globalMonolithicMatrix_apply₁₁ [Fintype I] [DecidableEq B]
    [DecidableEq I] (pb qb : (Fin (N + 1) × Fin (N + 1)) × B) :
    globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ (Sum.inl pb) (Sum.inl qb) =
      globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ pb qb := by rfl
@[simp, grind =] theorem globalMonolithicMatrix_apply₁₂ [Fintype I] [DecidableEq B]
    [DecidableEq I] (pb : (Fin (N + 1) × Fin (N + 1)) × B) (mf : Fin (N + 1) × I) :
    globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ (Sum.inl pb) (Sum.inr mf) =
      globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ pb mf := by rfl
@[simp, grind =] theorem globalMonolithicMatrix_apply₂₁ [Fintype I] [DecidableEq B]
    [DecidableEq I] (mf : Fin (N + 1) × I) (pb : (Fin (N + 1) × Fin (N + 1)) × B) :
    globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ (Sum.inr mf) (Sum.inl pb) =
      globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ pb mf := by rfl
@[simp, grind =] theorem globalMonolithicMatrix_apply₂₂ [Fintype I] [DecidableEq B]
    [DecidableEq I] (mf mf' : Fin (N + 1) × I) :
    globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ (Sum.inr mf) (Sum.inr mf') =
      globalDiagMatrix mesh H τ mf mf' := by rfl
/-- Volume-variable Schur complement $\bar{\mathbf{M}} - \bar{\mathbf{F}} \bar{\mathbf{D}}^{-1}
\bar{\mathbf{F}}^T$ (Equation `eqn:schur:system:D`). -/
noncomputable def globalSchurD [Fintype I] [DecidableEq B] [DecidableEq I] :
    Matrix ((Fin (N + 1) × Fin (N + 1)) × B) ((Fin (N + 1) × Fin (N + 1)) × B) ℝ :=
  globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ -
    globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ * (globalDiagMatrix mesh H τ)⁻¹ *
      (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ
theorem globalSchurD_def [Fintype I] [DecidableEq B] [DecidableEq I] :
    globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ =
      globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ -
        globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ * (globalDiagMatrix mesh H τ)⁻¹ *
          (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ := by rfl
@[simp, grind =] theorem globalSchurD_apply [Fintype I] [DecidableEq B] [DecidableEq I]
    (pb qb : (Fin (N + 1) × Fin (N + 1)) × B) :
    globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ pb qb =
      globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ pb qb -
        (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ * (globalDiagMatrix mesh H τ)⁻¹ *
          (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ) pb qb := by rfl
/-- Trace-variable Schur complement $\bar{\mathbf{D}} - \bar{\mathbf{F}}^T \bar{\mathbf{M}}^{-1}
\bar{\mathbf{F}}$ (Equation `eqn:schur:system`). -/
noncomputable def globalSchurM [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I] :
    Matrix (Fin (N + 1) × I) (Fin (N + 1) × I) ℝ :=
  globalDiagMatrix mesh H τ - (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ *
    (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)⁻¹ *
    globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ
theorem globalSchurM_def [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I] :
    globalSchurM mesh H Q d0 dN A1D cRR cSS cRS τ = globalDiagMatrix mesh H τ -
      (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ *
        (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)⁻¹ *
        globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ := by rfl
@[simp, grind =] theorem globalSchurM_apply [Fintype B] [Fintype I] [DecidableEq B]
    [DecidableEq I] (mf mf' : Fin (N + 1) × I) :
    globalSchurM mesh H Q d0 dN A1D cRR cSS cRS τ mf mf' = globalDiagMatrix mesh H τ mf mf' -
      ((globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ *
        (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)⁻¹ *
        globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ) mf mf' := by rfl
private theorem mulVec_add_eq_iff {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : IsUnit A.det) (x y z : m → ℝ) : x + A *ᵥ y = z ↔ y = A⁻¹ *ᵥ (z - x) := by
  have hInv (a b : m → ℝ) : A *ᵥ a = b ↔ a = A⁻¹ *ᵥ b :=
    ⟨fun h ↦ by
      subst h; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec],
     fun h ↦ by
      subst h; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]⟩
  rw [← hInv]; constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢ <;> linarith
private theorem fromBlocks_sum_elim_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (u : m → ℝ) (lam : n → ℝ) : Matrix.fromBlocks A B C D *ᵥ Sum.elim u lam =
      Sum.elim (A *ᵥ u + B *ᵥ lam) (C *ᵥ u + D *ᵥ lam) := by
  ext (i | j) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
private theorem fromBlocks_schur_elim_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n n ℝ) (E : Matrix n m ℝ) (u g : m → ℝ)
    (gd : n → ℝ) : A *ᵥ u + B *ᵥ (C *ᵥ (gd - E *ᵥ u)) = g ↔
      (A - B * C * E) *ᵥ u = g - B *ᵥ (C *ᵥ gd) := by
  rw [Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_sub]
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢ <;> linarith
/-- Static condensation equivalence eliminating trace variables $\bar{\lambda}$ via
`globalSchurD` (Equation `eqn:schur:system:D`). -/
theorem schur_volume_elim_iff [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hD : (globalDiagMatrix mesh H τ).PosDef)
    (uBar gBar : (Fin (N + 1) × Fin (N + 1)) × B → ℝ) (lamBar gDelta : Fin (N + 1) × I → ℝ) :
    globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ Sum.elim uBar lamBar =
        Sum.elim gBar gDelta ↔
      globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ uBar =
          gBar - globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ *ᵥ
            ((globalDiagMatrix mesh H τ)⁻¹ *ᵥ gDelta) ∧
        lamBar = (globalDiagMatrix mesh H τ)⁻¹ *ᵥ
          (gDelta - (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ *ᵥ uBar) := by
  rw [globalMonolithicMatrix_def, globalSchurD_def, fromBlocks_sum_elim_mulVec, sum_elim_eq_iff,
    mulVec_add_eq_iff hD.det_pos.ne'.isUnit]
  have hEq := fromBlocks_schur_elim_aux (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)
    (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ) (globalDiagMatrix mesh H τ)⁻¹
    (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ uBar gBar gDelta
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hEq.mp (h2 ▸ h1), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ hEq.mpr h1, h2⟩⟩
/-- Static condensation equivalence eliminating volume unknowns $\bar{u}$ via `globalSchurM`
(Equation `eqn:schur:system`). -/
theorem schur_trace_elim_iff [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hM : (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef)
    (uBar gBar : (Fin (N + 1) × Fin (N + 1)) × B → ℝ) (lamBar gDelta : Fin (N + 1) × I → ℝ) :
    globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ Sum.elim uBar lamBar =
        Sum.elim gBar gDelta ↔
      globalSchurM mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ lamBar =
          gDelta - (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ *ᵥ
            ((globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)⁻¹ *ᵥ gBar) ∧
        uBar = (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)⁻¹ *ᵥ
          (gBar - globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ *ᵥ lamBar) := by
  rw [globalMonolithicMatrix_def, globalSchurM_def, fromBlocks_sum_elim_mulVec, sum_elim_eq_iff,
    add_comm (_ *ᵥ uBar) (_ *ᵥ lamBar), add_comm (_ *ᵥ uBar) (_ *ᵥ lamBar),
    mulVec_add_eq_iff hM.det_pos.ne'.isUnit]
  have hEq := fromBlocks_schur_elim_aux (globalDiagMatrix mesh H τ)
    (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ
    (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)⁻¹
    (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ) lamBar gDelta gBar
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hEq.mp (h1 ▸ h2), h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ hEq.mpr h1⟩⟩
end GlobalSystem

/-- Table 4 volume degree-of-freedom count $N_p^{(\mathrm{vol})} = (N + 1)^2 N_b$. -/
theorem global_volumeCount_eq (N : ℕ) (B : Type*) [Fintype B] :
    Fintype.card ((Fin (N + 1) × Fin (N + 1)) × B) = (N + 1) ^ 2 * Fintype.card B := by
  simp only [Fintype.card_prod, Fintype.card_fin, sq]
/-- Table 4 trace degree-of-freedom count $N_p^{(\mathrm{tr})} = (N + 1) N_I$. -/
theorem global_traceCount_eq (N : ℕ) (I : Type*) [Fintype I] :
    Fintype.card (Fin (N + 1) × I) = (N + 1) * Fintype.card I := by
  simp only [Fintype.card_prod, Fintype.card_fin]
/-- Total monolithic system dimension $(N + 1)^2 N_b + (N + 1) N_I$. -/
theorem global_monolithicCount_eq (N : ℕ) (B I : Type*) [Fintype B] [Fintype I] :
    Fintype.card (((Fin (N + 1) × Fin (N + 1)) × B) ⊕ (Fin (N + 1) × I)) =
      (N + 1) ^ 2 * Fintype.card B + (N + 1) * Fintype.card I := by
  simp only [Fintype.card_sum, global_volumeCount_eq, global_traceCount_eq]

/-! ## 3. Interface $2 \times 2$ Coupling Matrix $\mathbb{T}^j$ -/

/-- Pointwise $2 \times 2$ interface coupling matrix $\mathbb{T}^j =
(\tau_+ + \tau_-)^{-1} \begin{bmatrix} \tau_- / \tau_+ & -1 \\ -1 & \tau_+ / \tau_-
\end{bmatrix}$ appearing in Appendix A.3. -/
noncomputable def interfaceCoupling2x2 (τP τM : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (τP + τM)⁻¹ • Matrix.of ![![τM / τP, -1], ![-1, τP / τM]]
theorem interfaceCoupling2x2_def : interfaceCoupling2x2 = fun τP τM : ℝ ↦
    (τP + τM)⁻¹ • Matrix.of ![![τM / τP, -1], ![-1, τP / τM]] := by rfl
@[simp, grind =] theorem interfaceCoupling2x2_zero_zero (τP τM : ℝ) :
    interfaceCoupling2x2 τP τM 0 0 = (τP + τM)⁻¹ * (τM / τP) := by rfl
@[simp, grind =] theorem interfaceCoupling2x2_zero_one (τP τM : ℝ) :
    interfaceCoupling2x2 τP τM 0 1 = -(τP + τM)⁻¹ := by simp [interfaceCoupling2x2_def]
@[simp, grind =] theorem interfaceCoupling2x2_one_zero (τP τM : ℝ) :
    interfaceCoupling2x2 τP τM 1 0 = -(τP + τM)⁻¹ := by simp [interfaceCoupling2x2_def]
@[simp, grind =] theorem interfaceCoupling2x2_one_one (τP τM : ℝ) :
    interfaceCoupling2x2 τP τM 1 1 = (τP + τM)⁻¹ * (τP / τM) := by rfl
theorem interfaceCoupling2x2_eq_symMatrix2x2 (τP τM : ℝ) : interfaceCoupling2x2 τP τM =
    symMatrix2x2 ((τP + τM)⁻¹ * (τM / τP)) ((τP + τM)⁻¹ * (τP / τM)) (-(τP + τM)⁻¹) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem interfaceCoupling2x2_isSymm (τP τM : ℝ) : (interfaceCoupling2x2 τP τM).IsSymm := by
  rw [interfaceCoupling2x2_eq_symMatrix2x2]; exact symMatrix2x2_isSymm _ _ _
theorem interfaceCoupling2x2_isHermitian (τP τM : ℝ) :
    (interfaceCoupling2x2 τP τM).IsHermitian := by
  rw [interfaceCoupling2x2_eq_symMatrix2x2]; exact symMatrix2x2_isHermitian _ _ _
theorem det_interfaceCoupling2x2 {τP τM : ℝ} (hP : τP ≠ 0) (hM : τM ≠ 0) :
    (interfaceCoupling2x2 τP τM).det = 0 := by rw [Matrix.det_fin_two]; simp; field_simp; ring
/-- Characteristic-polynomial root $\mu_1 = 0$ of `interfaceCoupling2x2`. -/
theorem det_interfaceCoupling2x2_sub_zero {τP τM : ℝ} (hP : τP ≠ 0) (hM : τM ≠ 0) :
    (interfaceCoupling2x2 τP τM - (0 : ℝ) • 1).det = 0 := by
  simpa using det_interfaceCoupling2x2 hP hM
/-- Trace of `interfaceCoupling2x2`: $(\tau_+^2 + \tau_-^2) / (\tau_+ \tau_- (\tau_+ + \tau_-))$.
-/
theorem trace_interfaceCoupling2x2 {τP τM : ℝ} (hP : τP ≠ 0) (hM : τM ≠ 0) :
    (interfaceCoupling2x2 τP τM).trace = (τP ^ 2 + τM ^ 2) / (τP * τM * (τP + τM)) := by
  rw [interfaceCoupling2x2_eq_symMatrix2x2, trace_symMatrix2x2]
  by_cases hSum : τP + τM = 0 <;> [simp [hSum]; (field_simp; ring)]
/-- Corrected second eigenvalue $\mu_2 = (\tau_+^2 + \tau_-^2) / (\tau_+ \tau_- (\tau_+ +
\tau_-))$ of `interfaceCoupling2x2` (cf. `main_stripped.tex` Appendix A.3). -/
theorem det_interfaceCoupling2x2_sub_second_eig {τP τM : ℝ} (hP : τP ≠ 0) (hM : τM ≠ 0) :
    (interfaceCoupling2x2 τP τM -
      ((τP ^ 2 + τM ^ 2) / (τP * τM * (τP + τM))) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.sub_apply, interfaceCoupling2x2_zero_zero, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, interfaceCoupling2x2_one_one,
    interfaceCoupling2x2_zero_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    mul_zero, sub_zero, interfaceCoupling2x2_one_zero, one_ne_zero, mul_neg, neg_mul, neg_neg]
  by_cases hSum : τP + τM = 0 <;> [simp [hSum]; (field_simp; ring)]
/-- Exact completion-of-squares formula for the `interfaceCoupling2x2` quadratic form. -/
theorem dotProduct_interfaceCoupling2x2_mulVec {τP τM : ℝ} (hP : τP ≠ 0) (hM : τM ≠ 0)
    (x y : ℝ) : ![x, y] ⬝ᵥ (interfaceCoupling2x2 τP τM *ᵥ ![x, y]) =
      (τM * x - τP * y) ^ 2 / (τP * τM * (τP + τM)) := by
  rw [interfaceCoupling2x2_eq_symMatrix2x2, dotProduct_symMatrix2x2_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hSum : τP + τM = 0 <;> [simp [hSum]; (field_simp; ring)]
theorem inv_sub_inv_add_quadForm_eq {τP τM : ℝ} (hP : τP ≠ 0) (hM : τM ≠ 0)
    (hSum : τP + τM ≠ 0) (x y : ℝ) : τP⁻¹ * x ^ 2 + τM⁻¹ * y ^ 2 - (τP + τM)⁻¹ * (x + y) ^ 2 =
      ![x, y] ⬝ᵥ (interfaceCoupling2x2 τP τM *ᵥ ![x, y]) := by
  rw [dotProduct_interfaceCoupling2x2_mulVec hP hM]; field_simp; ring
/-- Positive semidefiniteness of `interfaceCoupling2x2` whenever $0 < \tau_+$ and $0 < \tau_-$. -/
theorem interfaceCoupling2x2_posSemidef {τP τM : ℝ} (hP : 0 < τP) (hM : 0 < τM) :
    (interfaceCoupling2x2 τP τM).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (interfaceCoupling2x2_isHermitian τP τM)
    fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [star_trivial, hv, dotProduct_interfaceCoupling2x2_mulVec hP.ne' hM.ne']; positivity

/-! ## 4. Global Quadratic Form Decomposition, Theorem 3, and Corollary 2 -/

private theorem image_elim_plusOf_minusOf {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B]
    (mesh : HybridMeshTopology B I) :
    (Finset.univ : Finset (I ⊕ I)).image (Sum.elim mesh.plusOf mesh.minusOf) =
      Finset.univ.filter (fun bk : B × Fin 4 ↦ mesh.isInterfaceSide bk.1 bk.2 = true) := by
  ext ⟨b, k⟩; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
    HybridMeshTopology.isInterfaceSide_iff, Sum.exists, Sum.elim_inl, Sum.elim_inr, exists_or]
private theorem faceCouplingGram_quadForm_eq {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0)
    (hτ : ∀ m, τ m ≠ 0) : let F := faceCouplingMatrix H L G τ
    u ⬝ᵥ ((F * (H⁻¹ * (Matrix.diagonal τ)⁻¹) * Fᵀ) *ᵥ u) =
      ∑ m : Fin (N + 1), (hW m)⁻¹ * (τ m)⁻¹ * (Fᵀ *ᵥ u) m ^ 2 := by
  dsimp only; set F := faceCouplingMatrix H L G τ
  rw [show F = Fᵀᵀ from (Matrix.transpose_transpose F).symm,
    dotProduct_transpose_mul_mul_mulVec, Matrix.transpose_transpose, hH,
    inv_diagonal_real hw, inv_diagonal_real hτ, Matrix.diagonal_mul_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun m _ ↦ by ring
private theorem globalDiagMatrix_inv_diag {N : ℕ} {B I : Type*} [Fintype I] [DecidableEq I]
    {mesh : HybridMeshTopology B I} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {τ : B → Fin 4 → Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ b k m, 0 < τ b k m) :
    (globalDiagMatrix mesh H τ)⁻¹ = Matrix.blockDiagonal fun f : I ↦ Matrix.diagonal fun m ↦
      (hW m * (τ (mesh.plusOf f).1 (mesh.plusOf f).2 m +
        τ (mesh.minusOf f).1 (mesh.minusOf f).2 m))⁻¹ := by
  have hNz (f : I) (m : Fin (N + 1)) : hW m * (τ (mesh.plusOf f).1 (mesh.plusOf f).2 m +
      τ (mesh.minusOf f).1 (mesh.minusOf f).2 m) ≠ 0 :=
    mul_ne_zero (hw m) (add_pos (hτ _ _ m) (hτ _ _ m)).ne'
  rw [globalDiagMatrix_def, Matrix.inv_blockDiagonal_of_isUnit fun f ↦ ?_]
  · congr 1; funext f; rw [interfaceDiagBlock_def, hH, Matrix.diagonal_mul_diagonal]
    exact inv_diagonal_real (hNz f)
  · rw [interfaceDiagBlock_def, hH, Matrix.diagonal_mul_diagonal, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ hNz f m

/-- Exact 4-term quadratic form decomposition of `globalSchurD` for any per-block diffusivity
shift `δ : B → Fin (N + 1) → Fin (N + 1) → ℝ`. -/
theorem globalSchurD_quadForm_eq {N : ℕ} {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B]
    [DecidableEq I] (mesh : HybridMeshTopology B I) {hW d0 dN : Fin (N + 1) → ℝ}
    {H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS δ : B → Fin (N + 1) → Fin (N + 1) → ℝ) (τ : B → Fin 4 → Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ b k m, 0 < τ b k m)
    (hLin : IsCoeffLinear2D H A1D) (u : (Fin (N + 1) × Fin (N + 1)) × B → ℝ) :
    let uBlk : B → Fin (N + 1) × Fin (N + 1) → ℝ := fun b p ↦ u (p, b)
    let yPlus : I → Fin (N + 1) → ℝ := fun f ↦
      (blockFaceCoupling H Q d0 dN cRR cSS cRS τ (mesh.plusOf f).1 (mesh.plusOf f).2)ᵀ *ᵥ
        uBlk (mesh.plusOf f).1
    let yMinus : I → Fin (N + 1) → ℝ := fun f ↦
      (blockFaceCoupling H Q d0 dN cRR cSS cRS τ (mesh.minusOf f).1 (mesh.minusOf f).2)ᵀ *ᵥ
        uBlk (mesh.minusOf f).1
    let τPlus : I → Fin (N + 1) → ℝ := fun f ↦ τ (mesh.plusOf f).1 (mesh.plusOf f).2
    let τMinus : I → Fin (N + 1) → ℝ := fun f ↦ τ (mesh.minusOf f).1 (mesh.minusOf f).2
    u ⬝ᵥ (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ u) =
      (∑ b : B, uBlk b ⬝ᵥ
        (shiftedVolumeMatrix H Q A1D (cRR b) (cSS b) (cRS b) (δ b) *ᵥ uBlk b)) +
      (∑ b : B, uBlk b ⬝ᵥ ((stiffRR H A1D (δ b) + stiffSS H A1D (δ b) -
        ∑ k : Fin 4, faceFluxGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b) k) *ᵥ uBlk b)) +
      (∑ b : B, ∑ k : Fin 4, if mesh.isDirichletBoundary b k then
        uBlk b ⬝ᵥ (faceCouplingGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b) k *ᵥ uBlk b)
      else 0) +
      (∑ f : I, ∑ m : Fin (N + 1), (hW m)⁻¹ * ![yPlus f m, yMinus f m] ⬝ᵥ
        (interfaceCoupling2x2 (τPlus f m) (τMinus f m) *ᵥ ![yPlus f m, yMinus f m])) := by
  intro uBlk yPlus yMinus τPlus τMinus
  let gGram (bk : B × Fin 4) : ℝ := uBlk bk.1 ⬝ᵥ (faceCouplingGram H Q d0 dN
    (cRR bk.1) (cSS bk.1) (cRS bk.1) (cRS bk.1) (τ bk.1) bk.2 *ᵥ uBlk bk.1)
  have hMDecomp (b : B) : uBlk b ⬝ᵥ (localMatrixNeumann H Q d0 dN A1D (cRR b) (cSS b) (cRS b)
      (cRS b) (τ b) (mesh.isNeumannBoundary b) *ᵥ uBlk b) =
        uBlk b ⬝ᵥ (shiftedVolumeMatrix H Q A1D (cRR b) (cSS b) (cRS b) (δ b) *ᵥ uBlk b) +
        uBlk b ⬝ᵥ ((stiffRR H A1D (δ b) + stiffSS H A1D (δ b) - ∑ k : Fin 4,
          faceFluxGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b) k) *ᵥ uBlk b) +
        ∑ k : Fin 4, if !mesh.isNeumannBoundary b k then gGram (b, k) else 0 := by
    rw [localMatrixNeumann_eq_theta_decomp (cRR b) (cSS b) (cRS b) (δ b) (τ b)
      (mesh.isNeumannBoundary b) hH hw (fun k m ↦ (hτ b k m).ne') hLin, Matrix.add_mulVec,
      Matrix.add_mulVec, dotProduct_add, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by cases mesh.isNeumannBoundary b k <;> simp [gGram]
  have hSplit (b : B) (k : Fin 4) : (if !mesh.isNeumannBoundary b k then gGram (b, k) else 0) =
      (if mesh.isDirichletBoundary b k then gGram (b, k) else 0) +
      (if mesh.isInterfaceSide b k then gGram (b, k) else 0) := by
    cases hI : mesh.isInterfaceSide b k <;> cases hN : mesh.isNeumann b k <;> simp [hI, hN,
      HybridMeshTopology.isNeumannBoundary_def, HybridMeshTopology.isDirichletBoundary_def]
  have hGramNode (b : B) (k : Fin 4) : gGram (b, k) = ∑ m : Fin (N + 1), (hW m)⁻¹ * (τ b k m)⁻¹ *
      ((blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k)ᵀ *ᵥ uBlk b) m ^ 2 := by
    simpa only [gGram, faceCouplingGram_def, blockFaceCoupling_def] using
      faceCouplingGram_quadForm_eq (faceExtract N k) _ (τ b k) (uBlk b) hH hw
        fun m ↦ (hτ b k m).ne'
  have hInterfaceSum : (∑ b : B, ∑ k : Fin 4, if mesh.isInterfaceSide b k then gGram (b, k)
      else 0) = (∑ f : I, ∑ m : Fin (N + 1), (hW m)⁻¹ * (τPlus f m)⁻¹ * yPlus f m ^ 2) +
        (∑ f : I, ∑ m : Fin (N + 1), (hW m)⁻¹ * (τMinus f m)⁻¹ * yMinus f m ^ 2) := by
    rw [← Fintype.sum_prod_type (f := fun bk : B × Fin 4 ↦
        if mesh.isInterfaceSide bk.1 bk.2 then gGram bk else 0), ← Finset.sum_filter,
      ← image_elim_plusOf_minusOf mesh,
      Finset.sum_image (fun _ _ _ _ h ↦ mesh.injective_sides h), Fintype.sum_sum_type]
    congr 1 <;> exact Finset.sum_congr rfl fun f _ ↦ hGramNode _ _
  have hSchurQuad : u ⬝ᵥ ((globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ *
      (globalDiagMatrix mesh H τ)⁻¹ *
      (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ) *ᵥ u) = ∑ f : I, ∑ m : Fin (N + 1),
        (hW m)⁻¹ * (τPlus f m + τMinus f m)⁻¹ * (yPlus f m + yMinus f m) ^ 2 := by
    set F := globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ
    rw [show F = Fᵀᵀ from (Matrix.transpose_transpose F).symm,
      dotProduct_transpose_mul_mul_mulVec, Matrix.transpose_transpose,
      globalDiagMatrix_inv_diag (mesh := mesh) hH hw hτ, dotProduct_blockDiagonal_mulVec]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hFT : (Fᵀ *ᵥ u) (m, f) = yPlus f m + yMinus f m :=
      globalCouplingMatrix_transpose_mulVec mesh H Q d0 dN cRR cSS cRS τ u m f
    rw [hFT, mul_inv_rev, mul_comm (τPlus f m + τMinus f m)⁻¹]; ring
  rw [globalSchurD_def, Matrix.sub_mulVec, dotProduct_sub, globalLocalMatrix_def,
    dotProduct_blockDiagonal_mulVec]
  simp_rw [show ∀ b : B, (fun i ↦ u (i, b)) = uBlk b from fun _ ↦ rfl, hMDecomp, hSplit,
    Finset.sum_add_distrib]
  change _ = _ at hInterfaceSum; rw [hInterfaceSum, hSchurQuad]
  dsimp only [gGram]
  rw [← add_assoc, add_sub_assoc _ (∑ f : I, _ + ∑ f : I, _)]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← inv_sub_inv_add_quadForm_eq (hτ _ _ m).ne' (hτ _ _ m).ne'
    (add_pos (hτ _ _ m) (hτ _ _ m)).ne']; ring

section GlobalPosDef
variable {N l : ℕ} {B I : Type*} {mesh : HybridMeshTopology B I} {h β : ℝ}
  {hW d0 dN : Fin (N + 1) → ℝ} {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
  {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
  {cRR cSS cRS : B → Fin (N + 1) → Fin (N + 1) → ℝ} {τ : B → Fin 4 → Fin (N + 1) → ℝ}

theorem globalDiagMatrix_posDef [Finite I] [DecidableEq I]
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, 0 < hW m) (hτ : ∀ b k m, 0 < τ b k m) :
    (globalDiagMatrix mesh H τ).PosDef := Matrix.PosDef.blockDiagonal fun _ ↦
  interfaceDiagBlock_posDef hH hw fun m ↦ add_pos (hτ _ _ m) (hτ _ _ m)
theorem globalDiagMatrix_inv [Fintype I] [DecidableEq I]
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, 0 < hW m) (hτ : ∀ b k m, 0 < τ b k m) :
    (globalDiagMatrix mesh H τ)⁻¹ = Matrix.blockDiagonal fun f : I ↦
      (interfaceDiagBlock H (τ (mesh.plusOf f).1 (mesh.plusOf f).2)
        (τ (mesh.minusOf f).1 (mesh.minusOf f).2))⁻¹ :=
  Matrix.inv_blockDiagonal_of_posDef fun _ ↦
    interfaceDiagBlock_posDef hH hw fun m ↦ add_pos (hτ _ _ m) (hτ _ _ m)

section PosDefFamily
variable (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW)
  (hw : ∀ i, 0 < hW i) (hQ : Q = H * D) (hD_ker : ∀ v, D *ᵥ v = 0 ↔ ∃ α : ℝ, v = α • ones1D N)
  (hRem : IsRemainderCompatibleFamily H D A1D)
  (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D) (hLin : IsCoeffLinear2D H A1D)
  (hEll : ∀ b : B, IsEllipticGridCoeff (cRR b) (cSS b) (cRS b))
  (hTau : ∀ b : B, ∀ k m,
    tauLowerBound l h β (cornerAlpha h H) (cRR b) (cSS b) (cRS b) k m < τ b k m)
include hh hβ hH hw hEll hTau
private theorem tau_pos_of_gt (b : B) (k : Fin 4) (m : Fin (N + 1)) : 0 < τ b k m :=
  lt_trans (tauLowerBound_pos hh hβ (cornerAlpha_pos hh hH hw) (hEll b) k m) (hTau b k m)

include hN hQ hD_ker hRem hBorrow hLin

theorem globalLocalMatrix_posSemidef [Finite B] [Fintype I] [DecidableEq B] :
    (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosSemidef :=
  Matrix.PosSemidef.blockDiagonal fun b ↦ localMatrixNeumann_posSemidef
    (mesh.isNeumannBoundary b) hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin (hEll b) (hTau b)
theorem globalLocalMatrix_posDef [Finite B] [Fintype I] [DecidableEq B]
    (hReach : mesh.HasDirichletReachable) :
    (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef :=
  Matrix.PosDef.blockDiagonal fun b ↦ localMatrixNeumann_posDef (mesh.isNeumannBoundary b)
    hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin (hEll b) (hTau b)
    (mesh.exists_nonNeumann_of_hasDirichletReachable hReach b)
theorem globalLocalMatrix_inv [Fintype B] [Fintype I] [DecidableEq B]
    (hReach : mesh.HasDirichletReachable) :
    (globalLocalMatrix mesh H Q d0 dN A1D cRR cSS cRS τ)⁻¹ =
      Matrix.blockDiagonal fun b : B ↦ (localMatrixNeumann H Q d0 dN A1D (cRR b) (cSS b)
        (cRS b) (cRS b) (τ b) (mesh.isNeumannBoundary b))⁻¹ :=
  Matrix.inv_blockDiagonal_of_posDef fun b ↦ localMatrixNeumann_posDef (mesh.isNeumannBoundary b)
    hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin (hEll b) (hTau b)
    (mesh.exists_nonNeumann_of_hasDirichletReachable hReach b)
private theorem global_theta_split_setup :
    ∃ δ : B → Fin (N + 1) → Fin (N + 1) → ℝ,
      (∀ b, (shiftedVolumeMatrix H Q A1D (cRR b) (cSS b) (cRS b) (δ b)).PosSemidef) ∧
      (∀ b v, shiftedVolumeMatrix H Q A1D (cRR b) (cSS b) (cRS b) (δ b) *ᵥ v = 0 ↔
        ∃ α : ℝ, v = α • ones2D N) ∧
      (∀ b, (stiffRR H A1D (δ b) + stiffSS H A1D (δ b) - ∑ k : Fin 4,
        faceFluxGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b) k).PosSemidef) ∧
      (∀ b k m, 0 < τ b k m) := by
  choose θ hθ0 hθ1 hTauθ using fun b ↦
    exists_theta_tauLowerBound_lt hh hβ (cornerAlpha_pos hh hH hw) (hEll b) (hTau b)
  refine ⟨fun b ↦ θ b • gridPsiMin (cRR b) (cSS b) (cRS b),
    fun b ↦ (lemma_split_theta_psiMin hH hw hQ hD_ker hRem hLin (hEll b) (hθ0 b) (hθ1 b)).2.1,
    fun b ↦ (lemma_split_theta_psiMin hH hw hQ hD_ker hRem hLin (hEll b)
      (hθ0 b) (hθ1 b)).2.2.2.2,
    fun b ↦ face_borrowed_sub_flux_posSemidef hN hh hβ (hθ0 b) hH hw hQ (hEll b) hRem hBorrow
      fun k m ↦ (hTauθ b k m).le,
    tau_pos_of_gt hh hβ hH hw hEll hTau⟩
private theorem globalSchurD_isHermitian [Finite B] [Fintype I] [DecidableEq B] [DecidableEq I] :
    (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ).IsHermitian := by
  have := Fintype.ofFinite B
  have hM := (globalLocalMatrix_posSemidef (mesh := mesh) hN hh hβ hH hw hQ hD_ker hRem hBorrow
    hLin hEll hTau).isHermitian
  have hDinv := (globalDiagMatrix_posDef (mesh := mesh) hH hw
    (tau_pos_of_gt hh hβ hH hw hEll hTau)).inv.isHermitian
  rw [globalSchurD_def]; refine hM.sub ?_
  rw [← conjTranspose_real (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ hDinv

/-- Positive semidefiniteness of `globalSchurD` under per-block penalty thresholds (even without
Dirichlet boundaries). -/
theorem globalSchurD_posSemidef [Finite B] [Fintype I] [DecidableEq B] [DecidableEq I] :
    (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ).PosSemidef := by
  have := Fintype.ofFinite B
  obtain ⟨δ, hM₁, _, hM₂, hτPos⟩ :=
    global_theta_split_setup hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (globalSchurD_isHermitian hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau) fun u ↦ ?_
  rw [star_trivial, globalSchurD_quadForm_eq mesh A1D cRR cSS cRS δ τ hH
    (fun m ↦ (hw m).ne') hτPos hLin u]
  refine add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun b _ ↦ by
    simpa only [star_trivial] using (hM₁ b).dotProduct_mulVec_nonneg _)
    (Finset.sum_nonneg fun b _ ↦ by
      simpa only [star_trivial] using (hM₂ b).dotProduct_mulVec_nonneg _))
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · simpa only [star_trivial] using (faceCouplingGram_posSemidef hH hw
          (hτPos b k)).dotProduct_mulVec_nonneg _
      · exact le_rfl))
    (Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (inv_nonneg.mpr
      (hw m).le) <| by simpa only [star_trivial] using (interfaceCoupling2x2_posSemidef
        (hτPos _ _ m) (hτPos _ _ m)).dotProduct_mulVec_nonneg _)

/-- **Theorem 3** (repaired, `thm:coupled:PD`): the volume Schur complement `globalSchurD` is
symmetric positive definite whenever each block satisfies the strict penalty bounds and every
connected component touches at least one Dirichlet boundary face (`HasDirichletReachable`). -/
theorem globalSchurD_posDef [Finite B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hReach : mesh.HasDirichletReachable) :
    (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef := by
  have := Fintype.ofFinite B
  obtain ⟨δ, hM₁, hKer, hM₂, hτPos⟩ :=
    global_theta_split_setup hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau
  obtain ⟨hd0, hdN⟩ := dot_ones1D_eq_zero_of_borrowing hh hβ hH hw hRem hBorrow
  have hQ_ones : Q *ᵥ ones1D N = 0 := by
    rw [hQ, ← Matrix.mulVec_mulVec, (hD_ker _).mpr ⟨1, (one_smul ℝ _).symm⟩, Matrix.mulVec_zero]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (globalSchurD_isHermitian hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau) fun u hu ↦ ?_
  rw [star_trivial]; by_contra hLe
  have hZero : u ⬝ᵥ (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ u) = 0 :=
    le_antisymm (not_lt.mp hLe) (by simpa only [star_trivial] using
      (globalSchurD_posSemidef (mesh := mesh) hN hh hβ hH hw hQ hD_ker hRem hBorrow
        hLin hEll hTau).dotProduct_mulVec_nonneg u)
  rw [globalSchurD_quadForm_eq mesh A1D cRR cSS cRS δ τ hH (fun m ↦ (hw m).ne') hτPos hLin u]
    at hZero
  set uBlk : B → Fin (N + 1) × Fin (N + 1) → ℝ := fun b p ↦ u (p, b)
  set yPlus : I → Fin (N + 1) → ℝ := fun f ↦ (blockFaceCoupling H Q d0 dN cRR cSS cRS τ
    (mesh.plusOf f).1 (mesh.plusOf f).2)ᵀ *ᵥ uBlk (mesh.plusOf f).1
  set yMinus : I → Fin (N + 1) → ℝ := fun f ↦ (blockFaceCoupling H Q d0 dN cRR cSS cRS τ
    (mesh.minusOf f).1 (mesh.minusOf f).2)ᵀ *ᵥ uBlk (mesh.minusOf f).1
  let t1 (b : B) := uBlk b ⬝ᵥ
    (shiftedVolumeMatrix H Q A1D (cRR b) (cSS b) (cRS b) (δ b) *ᵥ uBlk b)
  let t2 (b : B) := uBlk b ⬝ᵥ ((stiffRR H A1D (δ b) + stiffSS H A1D (δ b) - ∑ k : Fin 4,
    faceFluxGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b) k) *ᵥ uBlk b)
  let t3 (b : B) (k : Fin 4) := if mesh.isDirichletBoundary b k then uBlk b ⬝ᵥ
    (faceCouplingGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b) k *ᵥ uBlk b) else 0
  let t4 (f : I) (m : Fin (N + 1)) := (hW m)⁻¹ * ![yPlus f m, yMinus f m] ⬝ᵥ
    (interfaceCoupling2x2 (τ (mesh.plusOf f).1 (mesh.plusOf f).2 m)
      (τ (mesh.minusOf f).1 (mesh.minusOf f).2 m) *ᵥ ![yPlus f m, yMinus f m])
  have ht1 (b) : 0 ≤ t1 b := by simpa only [star_trivial] using (hM₁ b).dotProduct_mulVec_nonneg _
  have ht2 (b) : 0 ≤ t2 b := by simpa only [star_trivial] using (hM₂ b).dotProduct_mulVec_nonneg _
  have ht3 (b k) : 0 ≤ t3 b k := by
    dsimp only [t3]; split_ifs
    · simpa only [star_trivial] using (faceCouplingGram_posSemidef hH hw
        (hτPos b k)).dotProduct_mulVec_nonneg _
    · exact le_rfl
  have ht4 (f m) : 0 ≤ t4 f m := mul_nonneg (inv_nonneg.mpr (hw m).le) <| by
    simpa only [star_trivial] using (interfaceCoupling2x2_posSemidef
      (hτPos _ _ m) (hτPos _ _ m)).dotProduct_mulVec_nonneg _
  have ⟨hS1Z, hS3Z, hS4Z⟩ : ∑ b, t1 b = 0 ∧ ∑ b, ∑ k, t3 b k = 0 ∧ ∑ f, ∑ m, t4 f m = 0 := by
    have hS1 := Finset.sum_nonneg (s := .univ) fun b _ ↦ ht1 b
    have hS2 := Finset.sum_nonneg (s := .univ) fun b _ ↦ ht2 b
    have hS3 : 0 ≤ ∑ b, ∑ k, t3 b k :=
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦ ht3 b k
    have hS4 : 0 ≤ ∑ f, ∑ m, t4 f m :=
      Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun m _ ↦ ht4 f m
    change ((∑ b, t1 b) + (∑ b, t2 b) + (∑ b, ∑ k, t3 b k)) + (∑ f, ∑ m, t4 f m) = 0 at hZero
    exact ⟨by linarith, by linarith, by linarith⟩
  have hConstBlk (b : B) : ∃ α : ℝ, uBlk b = α • ones2D N := by
    have hT := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ ht1 b').mp hS1Z b (Finset.mem_univ b)
    exact (hKer b _).mp
      ((hM₁ b).dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hT))
  choose α hαBlk using hConstBlk
  have hDirZero {b' : B} {k' : Fin 4} (hDir : mesh.isDirichletBoundary b' k' = true) :
      α b' = 0 := by
    have hK0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ht3 b' k).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦ ht3 b k).mp
        hS3Z b' (Finset.mem_univ b')) k' (Finset.mem_univ k')
    simp only [t3, hDir, ↓reduceIte, hαBlk b'] at hK0; by_contra hNe
    linarith [ones2D_dotProduct_faceCouplingGram_pos (cRR := cRR b') (cSS := cSS b')
      (cRS := cRS b') (cSR := cRS b') hH hw (hτPos b' k') hd0 hdN hQ_ones hNe]
  have hFaceVal (b : B) (k : Fin 4) (m : Fin (N + 1)) :
      ((blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k)ᵀ *ᵥ uBlk b) m =
        -(α b * hW m * τ b k m) := by
    rw [blockFaceCoupling_def, hαBlk, Matrix.mulVec_smul,
      faceCouplingMatrix_transpose_mulVec_ones2D hH hd0 hdN hQ_ones, hH]
    simp [Matrix.mulVec_diagonal, mul_assoc]
  have hAdjEq {b₁ b₂ : B} (hAdj : mesh.BlockAdjacent b₁ b₂) : α b₁ = α b₂ := by
    have hFaceEq (f : I) : α (mesh.plusOf f).1 = α (mesh.minusOf f).1 := by
      have hτP := hτPos (mesh.plusOf f).1 (mesh.plusOf f).2 0
      have hτM := hτPos (mesh.minusOf f).1 (mesh.minusOf f).2 0
      have hM0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ ht4 f m).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦ Finset.sum_nonneg fun m _ ↦ ht4 f' m).mp
          hS4Z f (Finset.mem_univ f)) 0 (Finset.mem_univ 0)
      have hQ0 := (mul_eq_zero.mp hM0).resolve_left (inv_ne_zero (hw 0).ne')
      rw [dotProduct_interfaceCoupling2x2_mulVec hτP.ne' hτM.ne'] at hQ0
      have hNum := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hQ0).resolve_right
        (mul_pos (mul_pos hτP hτM) (add_pos hτP hτM)).ne')
      dsimp only [yPlus, yMinus] at hNum; rw [hFaceVal _ _ 0, hFaceVal _ _ 0] at hNum
      exact mul_right_cancel₀ (mul_pos (mul_pos (hw 0) hτP) hτM).ne' (by linarith)
    obtain ⟨f, ⟨hp, hm⟩ | ⟨hp, hm⟩⟩ := hAdj <;> rw [← hp, ← hm] <;>
      [exact hFaceEq f; exact (hFaceEq f).symm]
  have hPathEq {b₁ b₂ : B} (hPath : Relation.ReflTransGen mesh.BlockAdjacent b₁ b₂) :
      α b₁ = α b₂ := by
    induction hPath using Relation.ReflTransGen.head_induction_on with
    | refl => rfl | head hAdj _ ih => exact (hAdjEq hAdj).trans ih
  apply hu; ext ⟨p, b⟩; obtain ⟨b', k', hPath, hDir⟩ := hReach b; change uBlk b p = 0
  rw [hαBlk b, (hPathEq hPath).trans (hDirZero hDir), zero_smul, Pi.zero_apply]

/-- **Corollary 2 (Part 1, `cor:coupled:PD`)**: the global monolithic saddle-point matrix
`globalMonolithicMatrix` is symmetric positive definite under per-block penalty thresholds and
`HasDirichletReachable`. -/
theorem globalMonolithicMatrix_posDef [Finite B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hReach : mesh.HasDirichletReachable) :
    (globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef := by
  have := Fintype.ofFinite B
  rw [globalMonolithicMatrix_def,
    ← conjTranspose_real (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)]
  refine Matrix.posDef_fromBlocks_iff₂₂.mpr
    ⟨globalDiagMatrix_posDef hH hw (tau_pos_of_gt hh hβ hH hw hEll hTau), ?_⟩
  rw [conjTranspose_real, ← globalSchurD_def]
  exact globalSchurD_posDef hN hh hβ hH hw hQ hD_ker hRem hBorrow hLin hEll hTau hReach
/-- **Corollary 2 (Part 2, `cor:coupled:PD`)**: the condensed trace Schur complement
`globalSchurM` is symmetric positive definite under per-block penalty thresholds and
`HasDirichletReachable`. -/
theorem globalSchurM_posDef [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hReach : mesh.HasDirichletReachable) :
    (globalSchurM mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef := by
  have hMono := globalMonolithicMatrix_posDef (mesh := mesh) hN hh hβ hH hw hQ hD_ker hRem hBorrow
    hLin hEll hTau hReach
  rw [globalMonolithicMatrix_def,
    ← conjTranspose_real (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)] at hMono
  have hSchur := (Matrix.posDef_fromBlocks_iff.mp hMono).2
  rwa [conjTranspose_real, ← globalSchurM_def] at hSchur

end PosDefFamily

private theorem unique_solution_of_posDef {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hA : A.PosDef) (rhs : m → ℝ) : ∃! x : m → ℝ, A *ᵥ x = rhs := by
  classical
  exact ⟨A⁻¹ *ᵥ rhs, by dsimp only; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit, Matrix.one_mulVec],
   fun y hy ↦ hA.mulVec_injective <| by rw [hy, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit, Matrix.one_mulVec]⟩
/-- Unique solvability of the global monolithic saddle-point system `eqn:full:system`. -/
theorem globalMonolithic_unique_solution [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hMono : (globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef)
    (rhs : ((Fin (N + 1) × Fin (N + 1)) × B) ⊕ (Fin (N + 1) × I) → ℝ) :
    ∃! z, globalMonolithicMatrix mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ z = rhs :=
  unique_solution_of_posDef hMono rhs
/-- Unique solvability of the volume Schur complement system `eqn:schur:system:D`. -/
theorem globalSchurD_unique_solution [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hS : (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef)
    (rhs : (Fin (N + 1) × Fin (N + 1)) × B → ℝ) :
    ∃! uBar, globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ uBar = rhs :=
  unique_solution_of_posDef hS rhs
/-- Unique solvability of the condensed trace Schur complement system `eqn:schur:system`. -/
theorem globalSchurM_unique_solution [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
    (hS : (globalSchurM mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef) (rhs : Fin (N + 1) × I → ℝ) :
    ∃! lamBar, globalSchurM mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ lamBar = rhs :=
  unique_solution_of_posDef hS rhs

/-- When all exterior boundary faces are Neumann (`∀ b k, !mesh.isInterfaceSide b k →
mesh.isNeumann b k = true`), the global constant vector `fun _ ↦ 1` lies in the nullspace of
`globalSchurD`. -/
theorem globalSchurD_allNeumann_mulVec_ones [Fintype B] [Fintype I] [DecidableEq B]
    [DecidableEq I] (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i)
    (hQ : Q = H * D) (hD_ones : D *ᵥ ones1D N = 0)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hcRR : ∀ b i j, 0 ≤ cRR b i j) (hcSS : ∀ b i j, 0 ≤ cSS b i j) (hτ : ∀ b k m, 0 < τ b k m)
    (hAll : ∀ b : B, ∀ k : Fin 4, !mesh.isInterfaceSide b k = true → mesh.isNeumann b k = true) :
    globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hOnes2D : (fun _ : Fin (N + 1) × Fin (N + 1) ↦ (1 : ℝ)) = ones2D N := by ext ⟨j, i⟩; simp
  have hNegOnes1D : (fun _ : Fin (N + 1) ↦ (-1 : ℝ)) = -ones1D N := by ext i; simp
  obtain ⟨hd0, hdN⟩ := dot_ones1D_eq_zero_of_borrowing hh hβ hH hw hRem hBorrow
  have hQ_ones : Q *ᵥ ones1D N = 0 := by
    rw [hQ, ← Matrix.mulVec_mulVec, hD_ones, Matrix.mulVec_zero]
  have hDinv_Ftr : (globalDiagMatrix mesh H τ)⁻¹ *ᵥ
      ((globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ)ᵀ *ᵥ (fun _ ↦ (1 : ℝ))) =
      fun _ ↦ (-1 : ℝ) := by
    ext ⟨m, f⟩
    rw [globalDiagMatrix_inv_diag hH (fun i ↦ (hw i).ne') hτ, blockDiagonal_mulVec_apply,
      Matrix.mulVec_diagonal, globalCouplingMatrix_transpose_mulVec, hOnes2D]
    simp_rw [blockFaceCoupling_def, faceCouplingMatrix_transpose_mulVec_ones2D hH hd0 hdN hQ_ones]
    rw [hH]; simp only [Pi.neg_apply, Matrix.mulVec_diagonal]
    field_simp [(hw m).ne', (add_pos (hτ (mesh.plusOf f).1 (mesh.plusOf f).2 m)
      (hτ (mesh.minusOf f).1 (mesh.minusOf f).2 m)).ne']; ring
  have hM_ones (b : B) : localMatrixNeumann H Q d0 dN A1D (cRR b) (cSS b) (cRS b) (cRS b) (τ b)
      (mesh.isNeumannBoundary b) *ᵥ ones2D N = -∑ k : Fin 4, if mesh.isInterfaceSide b k then
        blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k *ᵥ ones1D N else 0 := by
    have hAllLoc := localMatrixNeumann_allNeumann_mulVec_ones2D (cRR := cRR b) (cSS := cSS b)
      (cRS := cRS b) (cSR := cRS b) hh hβ hH hw hQ hD_ones hRem hBorrow (hcRR b) (hcSS b)
      (fun k m ↦ (hτ b k m).ne') (fun _ ↦ rfl)
    rw [localMatrixNeumann_def] at hAllLoc ⊢; simp only [↓reduceIte] at hAllLoc
    set G := faceCouplingGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b)
    have hSplit (k : Fin 4) : (if mesh.isNeumannBoundary b k then G k else 0) =
        G k - if mesh.isInterfaceSide b k then G k else 0 := by
      cases hI : mesh.isInterfaceSide b k <;>
        [simp [HybridMeshTopology.isNeumannBoundary_def, hI, hAll b k (by simp [hI])];
         simp [HybridMeshTopology.isNeumannBoundary_def, hI]]
    have hGramOnes (k : Fin 4) :
        G k *ᵥ ones2D N = -(blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k *ᵥ ones1D N) := by
      rw [show G k = faceCouplingGram H Q d0 dN (cRR b) (cSS b) (cRS b) (cRS b) (τ b) k from rfl,
        faceCouplingGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        faceCouplingMatrix_transpose_mulVec_ones2D hH hd0 hdN hQ_ones, ← blockFaceCoupling_def,
        hH, inv_diagonal_real (fun m ↦ (hw m).ne'), inv_diagonal_real (fun m ↦ (hτ b k m).ne'),
        Matrix.diagonal_mul_diagonal, Matrix.mulVec_neg]
      rw [show (Matrix.diagonal fun i ↦ (hW i)⁻¹ * (τ b k i)⁻¹) *ᵥ (Matrix.diagonal hW *ᵥ τ b k) =
        ones1D N from by ext m; simp only [Matrix.mulVec_diagonal, ones1D_apply]; field_simp
          [(hw m).ne', (hτ b k m).ne'], Matrix.mulVec_neg]
    simp only [hSplit, Finset.sum_sub_distrib]
    rw [← sub_add, Matrix.add_mulVec, hAllLoc, zero_add, Matrix.sum_mulVec]
    simp_rw [apply_ite (· *ᵥ ones2D N), Matrix.zero_mulVec, hGramOnes, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hF_ones (p : Fin (N + 1) × Fin (N + 1)) (b : B) :
      (globalCouplingMatrix mesh H Q d0 dN cRR cSS cRS τ *ᵥ (fun _ ↦ (-1 : ℝ))) (p, b) =
        -(∑ k : Fin 4, if mesh.isInterfaceSide b k then
          (blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k *ᵥ ones1D N) p else 0) := by
    let g (k : Fin 4) := -(blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k *ᵥ ones1D N) p
    have hNeg (k : Fin 4) : (blockFaceCoupling H Q d0 dN cRR cSS cRS τ b k *ᵥ
        fun _ ↦ (-1 : ℝ)) p = g k := by rw [hNegOnes1D, Matrix.mulVec_neg, Pi.neg_apply]
    rw [globalCouplingMatrix_mulVec]; simp_rw [hNeg]
    let term : B × Fin 4 → ℝ := fun bk ↦ if b = bk.1 then g bk.2 else 0
    have hSum : (∑ f : I, ((if b = (mesh.plusOf f).1 then g (mesh.plusOf f).2 else 0) +
        (if b = (mesh.minusOf f).1 then g (mesh.minusOf f).2 else 0))) =
          ∑ bk ∈ Finset.univ.filter (fun bk : B × Fin 4 ↦
            mesh.isInterfaceSide bk.1 bk.2 = true), term bk := by
      rw [← image_elim_plusOf_minusOf mesh, Finset.sum_image (fun _ _ _ _ h ↦
        mesh.injective_sides h), Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl
    rw [hSum, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [term, g, ↓reduceIte]; split_ifs <;> simp
    · exact fun b' _ hb' ↦ Finset.sum_eq_zero fun k _ ↦ by simp [term, Ne.symm hb']
    · simp
  rw [globalSchurD_def, Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hDinv_Ftr]; ext ⟨p, b⟩
  rw [Pi.sub_apply, globalLocalMatrix_def, blockDiagonal_mulVec_apply, hF_ones p b, hOnes2D,
    congrFun (hM_ones b) p]
  simp only [Pi.neg_apply, Finset.sum_apply, apply_ite (fun v : _ → ℝ ↦ v p), Pi.zero_apply]
  ring
/-- Sharpness of `HasDirichletReachable` in **Theorem 3**: if `[Nonempty B]` and all exterior
boundary faces are Neumann, `globalSchurD` is not positive definite. -/
theorem not_posDef_globalSchurD_allNeumann [Nonempty B] [Finite B] [Fintype I] [DecidableEq B]
    [DecidableEq I] (hh : 0 < h) (hβ : 0 < β) (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i)
    (hQ : Q = H * D) (hD_ones : D *ᵥ ones1D N = 0)
    (hRem : IsRemainderCompatibleFamily H D A1D)
    (hBorrow : HasBorrowingEqualitiesFamily l h β H d0 dN A1D)
    (hcRR : ∀ b i j, 0 ≤ cRR b i j) (hcSS : ∀ b i j, 0 ≤ cSS b i j) (hτ : ∀ b k m, 0 < τ b k m)
    (hAll : ∀ b : B, ∀ k : Fin 4, !mesh.isInterfaceSide b k = true → mesh.isNeumann b k = true) :
    ¬ (globalSchurD mesh H Q d0 dN A1D cRR cSS cRS τ).PosDef := by
  have := Fintype.ofFinite B
  intro hPD; obtain ⟨b₀⟩ := ‹Nonempty B›
  have hPos := hPD.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ)) fun hZero ↦ by
    simpa using congrFun hZero ((0, 0), b₀)
  rw [globalSchurD_allNeumann_mulVec_ones hh hβ hH hw hQ hD_ones hRem hBorrow hcRR hcSS hτ hAll,
    dotProduct_zero] at hPos; exact lt_irrefl 0 hPos
end GlobalPosDef
end Papers.arxiv_2002_00116
