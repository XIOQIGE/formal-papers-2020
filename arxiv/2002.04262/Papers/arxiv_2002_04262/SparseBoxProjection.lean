module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Sato, Akiko Takeda,
   "Controllability maximization of large-scale systems using projected gradient method",
   arXiv:2002.04262v1, https://arxiv.org/abs/2002.04262. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See the accompanying README.md.
-/

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius


/-!
# Sparsity-Box Constraint Geometry and Closed-Form Frobenius Projections

Sparsity and box constraint sets, polyhedral union decompositions, partial Frobenius norms and
inner products, set-valued Frobenius projections bridged to the Moreau–Yosida resolvent, and
closed-form composite projection formulas with $2 \times 1$ non-commutativity witnesses from
Sections II–III of Kazuhiro Sato and Akiko Takeda, *Controllability maximization of large-scale
systems using projected gradient method* (`arXiv:2002.04262v1`).

## Main declarations (`namespace Papers.arxiv_2002_04262`)

- **Constraint sets & polyhedra**: `allOnesMatrix`, `sparseBall`, `symUnitBox`, `scaledSymBox`,
  `nonnegUnitBox`, `zeroCoordSubspace`, `supportPatternsUpTo`, `zeroPatternsOfCard`,
  `isClosed_sparseBall`, `isCompact_symUnitBox`, `isConvexPolyhedron_symUnitBox`,
  `isCompact_nonnegUnitBox`, `isConvexPolyhedron_nonnegUnitBox`,
  `isConvexPolyhedron_zeroCoordSubspace`, `isCompact_sparseBall_inter_symUnitBox`,
  `isCompact_sparseBall_inter_nonnegUnitBox`, `sparseBall_inter_symUnitBox_eq_biUnion`,
  `sparseBall_inter_symUnitBox_eq_biUnion_zeroPatternsOfCard`,
  `sparseBall_inter_nonnegUnitBox_eq_biUnion_zeroPatternsOfCard`.
- **Partial Frobenius & Moreau–Yosida**: `partialFrobNorm`, `partialFrobInner`,
  `partialFrobNorm_sq_add_compl`, `partialFrobNorm_sub_sq`, `frobProj`,
  `nonempty_frobProj_of_isCompact`, `mem_frobProj_iff_mem_moreauYosidaResolvent`.
- **Composite projections & witnesses**: `projSparse`, `projSymBox`, `projSparseSymBox`,
  `IsTopAbsPattern`, `topAbsPattern`, `frobenius_norm_sq_eq_partialFrobNorm_topAbs`,
  `projSparseSymBox_eq_image_projSymBox`,
  `partialFrobNorm_sub_sq_add_compl_eq_norm_sub_sq_of_isTopAbsPattern`,
  `projSparseSymBox_ne_projSparse_projSymBox_noncommWitness`, `projNonneg`, `projLeOne`,
  `projSparseNonnegBox`, `negCoordSet`, `unitCoordSet`, `gtOneCoordSet`, `nonnegCoordSet`,
  `projSparseNonnegBox_eq_image_projLeOne`, `frobenius_norm_sq_eq_neg_add_unit_add_gtOne`,
  `projSparseNonnegBox_ne_image_projNonneg_noncommWitness`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2002.04262v1`), `\label{Sec2}` & `\label{Sec3}` (lines 599–864):
  `allOnesMatrix`, `scaledSymBox`, `smul_mem_scaledSymBox_iff`, `sparseBall`, `symUnitBox`,
  `nonnegUnitBox`, `zeroCoordSubspace`, `zeroPatternsOfCard`,
  `sparseBall_inter_symUnitBox_eq_biUnion_zeroPatternsOfCard`,
  `sparseBall_inter_nonnegUnitBox_eq_biUnion_zeroPatternsOfCard`, `partialFrobNorm`,
  `partialFrobInner`, `frobProj`, `mem_frobProj_iff_mem_moreauYosidaResolvent`.
- `\label{Sec3A}` (`\label{projection1}`, `\label{hoge}`, `\label{lem1}`, `\label{hoge2}`,
  `\label{thm_pro1}`, lines 869–961): `projSparse`, `projSymBox`, `projSparseSymBox`,
  `IsTopAbsPattern`, `topAbsPattern`, `frobenius_norm_sq_eq_partialFrobNorm_topAbs`,
  `projSparseSymBox_eq_image_projSymBox`,
  `partialFrobNorm_sub_sq_add_compl_eq_norm_sub_sq_of_isTopAbsPattern`,
  `projSparseSymBox_ne_projSparse_projSymBox_noncommWitness`.
- `\label{Sec3B}` (`\label{projection2}`, `\label{hoge5}`, `\label{thm_pro2}`, lines 964–1060):
  `projNonneg`, `projLeOne`, `projSparseNonnegBox`, `negCoordSet`, `unitCoordSet`,
  `gtOneCoordSet`, `nonnegCoordSet`, `frobenius_norm_sq_eq_neg_add_unit_add_gtOne`,
  `projSparseNonnegBox_eq_image_projLeOne`,
  `projSparseNonnegBox_ne_image_projNonneg_noncommWitness`.

## Formalization Notes

- **Section III-B, equation `(17)` (`\label{hoge5}`, line 985 of `arXiv:2002.04262v1`)**: The
  middle term $\|X\|_{\Gamma_{[0,1]}(B)}$ omits the exponent $2$ typographically and is formalized
  as squared in `frobenius_norm_sq_eq_neg_add_unit_add_gtOne`.
-/

@[expose] public section
namespace Papers.arxiv_2002_04262
open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Constraint sets, compactness, and polyhedral union decompositions -/

/-- Entrywise partial order on `Matrix n m α`, scoped to `Papers.arxiv_2002_04262.EntrywiseOrder`.
-/
@[instance_reducible]
def instEntrywisePartialOrder (n m α : Type*) [PartialOrder α] : PartialOrder (Matrix n m α) :=
  PartialOrder.lift of.symm of.symm.injective
namespace EntrywiseOrder
attribute [scoped instance] Papers.arxiv_2002_04262.instEntrywisePartialOrder
end EntrywiseOrder
open scoped Papers.arxiv_2002_04262.EntrywiseOrder
@[simp, grind =] theorem entrywise_le_iff {n m α : Type*} [PartialOrder α] {A B : Matrix n m α} :
    A ≤ B ↔ ∀ i j, A i j ≤ B i j := Iff.rfl

section ConstraintDefs
variable {n m : Type*}
/-- The real `n × m` all-ones matrix `E`, with every entry equal to `1`. -/
def allOnesMatrix (n m : Type*) : Matrix n m ℝ := Matrix.of fun _ _ ↦ 1
theorem allOnesMatrix_def (n m : Type*) : allOnesMatrix n m = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] theorem allOnesMatrix_apply (n m : Type*) (i : n) (j : m) :
    allOnesMatrix n m i j = 1 := rfl
/-- The `ℓ⁰` sparsity ball `Z_s = {B : Matrix n m ℝ | B.nnz ≤ s}`. -/
def sparseBall (n m : Type*) (s : ℕ) : Set (Matrix n m ℝ) := {B | B.nnz ≤ s}
theorem sparseBall_def (n m : Type*) (s : ℕ) : sparseBall n m s = {B | B.nnz ≤ s} := rfl
@[simp, grind =] theorem mem_sparseBall_iff {s : ℕ} {B : Matrix n m ℝ} :
    B ∈ sparseBall n m s ↔ B.nnz ≤ s := Iff.rfl
/-- The zero matrix lies in `sparseBall n m s` for every `s : ℕ`. -/
theorem zero_mem_sparseBall (n m : Type*) (s : ℕ) : (0 : Matrix n m ℝ) ∈ sparseBall n m s := by simp
/-- Monotonicity of `sparseBall n m s` in the sparsity budget `s`. -/
theorem sparseBall_mono {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : sparseBall n m s₁ ⊆ sparseBall n m s₂ :=
  fun _ hB ↦ hB.trans hs
/-- Scalar multiplication preserves `sparseBall n m s`. -/
theorem smul_mem_sparseBall {s : ℕ} (c : ℝ) {B : Matrix n m ℝ} (hB : B ∈ sparseBall n m s) :
    c • B ∈ sparseBall n m s := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  have hsupp : (c • B).supportPattern = B.supportPattern := by ext ⟨i, j⟩; simp [hc]
  rwa [mem_sparseBall_iff, nnz_def, hsupp, ← nnz_def]
/-- The symmetric unit box `W = {B : Matrix n m ℝ | ∀ i j, -1 ≤ B i j ∧ B i j ≤ 1}`. -/
def symUnitBox (n m : Type*) : Set (Matrix n m ℝ) := {B | ∀ i j, -1 ≤ B i j ∧ B i j ≤ 1}
theorem symUnitBox_def (n m : Type*) : symUnitBox n m = {B | ∀ i j, -1 ≤ B i j ∧ B i j ≤ 1} := rfl
@[simp, grind =] theorem mem_symUnitBox_iff {B : Matrix n m ℝ} :
    B ∈ symUnitBox n m ↔ ∀ i j, -1 ≤ B i j ∧ B i j ≤ 1 := Iff.rfl
/-- Entrywise inequality characterization `B ∈ W ↔ -E ≤ B ∧ B ≤ E`. -/
theorem mem_symUnitBox_iff_entrywise_le {B : Matrix n m ℝ} :
    B ∈ symUnitBox n m ↔ -allOnesMatrix n m ≤ B ∧ B ≤ allOnesMatrix n m := by simp [forall_and]
/-- The zero matrix belongs to `symUnitBox n m`. -/
theorem zero_mem_symUnitBox (n m : Type*) : (0 : Matrix n m ℝ) ∈ symUnitBox n m :=
  fun _ _ ↦ ⟨by norm_num, by norm_num⟩
/-- The scaled symmetric box `{B : Matrix n m ℝ | ∀ i j, -β ≤ B i j ∧ B i j ≤ β}`. -/
def scaledSymBox (n m : Type*) (β : ℝ) : Set (Matrix n m ℝ) := {B | ∀ i j, -β ≤ B i j ∧ B i j ≤ β}
theorem scaledSymBox_def (n m : Type*) (β : ℝ) :
    scaledSymBox n m β = {B | ∀ i j, -β ≤ B i j ∧ B i j ≤ β} := rfl
@[simp, grind =] theorem mem_scaledSymBox_iff {β : ℝ} {B : Matrix n m ℝ} :
    B ∈ scaledSymBox n m β ↔ ∀ i j, -β ≤ B i j ∧ B i j ≤ β := Iff.rfl
/-- For `0 < β`, `β • B ∈ scaledSymBox n m β` iff `B ∈ symUnitBox n m`. -/
theorem smul_mem_scaledSymBox_iff {β : ℝ} (hβ : 0 < β) {B : Matrix n m ℝ} :
    β • B ∈ scaledSymBox n m β ↔ B ∈ symUnitBox n m := by
  simp only [mem_scaledSymBox_iff, mem_symUnitBox_iff, Matrix.smul_apply, smul_eq_mul]
  refine forall₂_congr fun _ _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩ <;> nlinarith
/-- The nonnegative unit box `W_{[0,1]} = {B : Matrix n m ℝ | ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1}`. -/
def nonnegUnitBox (n m : Type*) : Set (Matrix n m ℝ) := {B | ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1}
theorem nonnegUnitBox_def (n m : Type*) :
    nonnegUnitBox n m = {B | ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1} := rfl
@[simp, grind =] theorem mem_nonnegUnitBox_iff {B : Matrix n m ℝ} :
    B ∈ nonnegUnitBox n m ↔ ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1 := Iff.rfl
/-- Entrywise inequality characterization `B ∈ W_{[0,1]} ↔ 0 ≤ B ∧ B ≤ E`. -/
theorem mem_nonnegUnitBox_iff_entrywise_le {B : Matrix n m ℝ} :
    B ∈ nonnegUnitBox n m ↔ 0 ≤ B ∧ B ≤ allOnesMatrix n m := by simp [forall_and]
/-- The zero matrix belongs to `nonnegUnitBox n m`. -/
theorem zero_mem_nonnegUnitBox (n m : Type*) : (0 : Matrix n m ℝ) ∈ nonnegUnitBox n m :=
  fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
/-- The all-ones matrix belongs to `nonnegUnitBox n m`. -/
theorem allOnesMatrix_mem_nonnegUnitBox (n m : Type*) : allOnesMatrix n m ∈ nonnegUnitBox n m :=
  fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
/-- Every matrix in `nonnegUnitBox n m` also lies in `symUnitBox n m`. -/
theorem nonnegUnitBox_subset_symUnitBox (n m : Type*) : nonnegUnitBox n m ⊆ symUnitBox n m :=
  fun _ hB i j ↦ ⟨by linarith [(hB i j).1], (hB i j).2⟩
/-- The coordinate subspace `H_Ω = {B : Matrix n m ℝ | ∀ p ∈ Ω, B p.1 p.2 = 0}`. -/
def zeroCoordSubspace (n m : Type*) (Ω : Set (n × m)) : Set (Matrix n m ℝ) :=
  {B | ∀ p ∈ Ω, B p.1 p.2 = 0}
theorem zeroCoordSubspace_def (n m : Type*) (Ω : Set (n × m)) :
    zeroCoordSubspace n m Ω = {B | ∀ p ∈ Ω, B p.1 p.2 = 0} := rfl
@[simp, grind =] theorem mem_zeroCoordSubspace_iff {Ω : Set (n × m)} {B : Matrix n m ℝ} :
    B ∈ zeroCoordSubspace n m Ω ↔ ∀ p ∈ Ω, B p.1 p.2 = 0 := Iff.rfl
/-- `zeroCoordSubspace n m Ω` coincides as a set with `Matrix.sparsitySubmodule ℝ Ωᶜ`. -/
theorem zeroCoordSubspace_eq_sparsitySubmodule (n m : Type*) (Ω : Set (n × m)) :
    zeroCoordSubspace n m Ω = (Matrix.sparsitySubmodule ℝ Ωᶜ : Set (Matrix n m ℝ)) := by
  ext B; simp [Prod.forall]
/-- The zero matrix belongs to `sparseBall n m s ∩ symUnitBox n m`. -/
theorem zero_mem_sparseBall_inter_symUnitBox (n m : Type*) (s : ℕ) :
    (0 : Matrix n m ℝ) ∈ sparseBall n m s ∩ symUnitBox n m :=
  ⟨zero_mem_sparseBall n m s, zero_mem_symUnitBox n m⟩
/-- The zero matrix belongs to `sparseBall n m s ∩ nonnegUnitBox n m`. -/
theorem zero_mem_sparseBall_inter_nonnegUnitBox (n m : Type*) (s : ℕ) :
    (0 : Matrix n m ℝ) ∈ sparseBall n m s ∩ nonnegUnitBox n m :=
  ⟨zero_mem_sparseBall n m s, zero_mem_nonnegUnitBox n m⟩
end ConstraintDefs

/-- The finite family of support patterns `S : Finset (n × m)` of cardinality at most `s`. -/
def supportPatternsUpTo (n m : Type*) [Fintype n] [Fintype m] (s : ℕ) : Finset (Finset (n × m)) :=
  Finset.univ.filter fun S ↦ S.card ≤ s
theorem supportPatternsUpTo_def (n m : Type*) [Fintype n] [Fintype m] (s : ℕ) :
    supportPatternsUpTo n m s = Finset.univ.filter fun S ↦ S.card ≤ s := rfl
@[simp, grind =] theorem mem_supportPatternsUpTo_iff {n m : Type*} [Fintype n] [Fintype m] {s : ℕ}
    {S : Finset (n × m)} : S ∈ supportPatternsUpTo n m s ↔ S.card ≤ s := by
  simp [supportPatternsUpTo_def]
/-- The finite family `Γ_k` of zero-entry index patterns `Ω : Finset (n × m)` of cardinality `k`. -/
def zeroPatternsOfCard (n m : Type*) [Fintype n] [Fintype m] (k : ℕ) : Finset (Finset (n × m)) :=
  Finset.univ.filter fun Ω ↦ Ω.card = k
theorem zeroPatternsOfCard_def (n m : Type*) [Fintype n] [Fintype m] (k : ℕ) :
    zeroPatternsOfCard n m k = Finset.univ.filter fun Ω ↦ Ω.card = k := rfl
@[simp, grind =] theorem mem_zeroPatternsOfCard_iff {n m : Type*} [Fintype n] [Fintype m] {k : ℕ}
    {Ω : Finset (n × m)} : Ω ∈ zeroPatternsOfCard n m k ↔ Ω.card = k := by
  simp [zeroPatternsOfCard_def]

section PatternUnions
variable {n m : Type*} [Fintype n] [Fintype m]
/-- Decomposition of `sparseBall n m s` over `supportPatternsUpTo n m s`. -/
theorem sparseBall_eq_biUnion_supportPatternsUpTo (s : ℕ) : sparseBall n m s =
    ⋃ S ∈ supportPatternsUpTo n m s, zeroCoordSubspace n m (S : Set (n × m))ᶜ := by
  classical
  ext B; simp only [mem_sparseBall_iff, Set.mem_iUnion, mem_supportPatternsUpTo_iff,
    mem_zeroCoordSubspace_iff, Set.mem_compl_iff, Finset.mem_coe]
  refine ⟨fun hB ↦ ⟨B.supportPattern.toFinset, by rwa [← Set.ncard_eq_toFinset_card'],
    fun p hp ↦ by simpa [Set.mem_toFinset] using hp⟩, fun ⟨S, hScard, hzero⟩ ↦ ?_⟩
  have hsub : B.supportPattern ⊆ (S : Set (n × m)) := fun p hp ↦
    by_contra fun hpS ↦ hp (hzero p hpS)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simpa using hScard)
/-- Polyhedral union decomposition of `sparseBall n m s ∩ symUnitBox n m`. -/
theorem sparseBall_inter_symUnitBox_eq_biUnion (s : ℕ) : sparseBall n m s ∩ symUnitBox n m =
    ⋃ S ∈ supportPatternsUpTo n m s, (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ symUnitBox n m) :=
  by rw [sparseBall_eq_biUnion_supportPatternsUpTo, Set.iUnion₂_inter]
/-- Polyhedral union decomposition of `sparseBall n m s ∩ nonnegUnitBox n m`. -/
theorem sparseBall_inter_nonnegUnitBox_eq_biUnion (s : ℕ) : sparseBall n m s ∩ nonnegUnitBox n m =
    ⋃ S ∈ supportPatternsUpTo n m s,
      (zeroCoordSubspace n m (S : Set (n × m))ᶜ ∩ nonnegUnitBox n m) := by
  rw [sparseBall_eq_biUnion_supportPatternsUpTo, Set.iUnion₂_inter]
/-- Decomposition of `sparseBall n m s` over `zeroPatternsOfCard` when `s ≤ card n * card m`. -/
theorem sparseBall_eq_biUnion_zeroPatternsOfCard {s : ℕ}
    (hs : s ≤ Fintype.card n * Fintype.card m) : sparseBall n m s =
      ⋃ Ω ∈ zeroPatternsOfCard n m (Fintype.card n * Fintype.card m - s),
        zeroCoordSubspace n m (Ω : Set (n × m)) := by
  classical
  ext B; simp only [mem_sparseBall_iff, Set.mem_iUnion, mem_zeroPatternsOfCard_iff,
    mem_zeroCoordSubspace_iff, Finset.mem_coe]
  refine ⟨fun hB ↦ ?_, fun ⟨Ω, hΩcard, hzero⟩ ↦ ?_⟩
  · let S : Finset (n × m) := B.supportPattern.toFinset
    have hScard : S.card ≤ s := by rwa [nnz_def, Set.ncard_eq_toFinset_card'] at hB
    obtain ⟨Ω, hΩsub, hΩcard⟩ := Finset.exists_subset_card_eq
      (show Fintype.card n * Fintype.card m - s ≤ Sᶜ.card by
        rw [Finset.card_compl, Fintype.card_prod]; omega)
    exact ⟨Ω, hΩcard,
      fun p hp ↦ by simpa [S, Set.mem_toFinset] using Finset.mem_compl.mp (hΩsub hp)⟩
  · have hsub : B.supportPattern ⊆ ((Ωᶜ : Finset (n × m)) : Set (n × m)) := fun p hp ↦ by
      rw [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]; exact fun hpΩ ↦ hp (hzero p hpΩ)
    calc B.nnz ≤ ((Ωᶜ : Finset (n × m)) : Set (n × m)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Fintype.card n * Fintype.card m - Ω.card := by
          rw [Set.ncard_coe_finset, Finset.card_compl, Fintype.card_prod]
      _ = s := by rw [hΩcard, Nat.sub_sub_self hs]
/-- Exact `Γ_{nm - s}` polyhedral union decomposition of `sparseBall n m s ∩ symUnitBox n m`. -/
theorem sparseBall_inter_symUnitBox_eq_biUnion_zeroPatternsOfCard {s : ℕ}
    (hs : s ≤ Fintype.card n * Fintype.card m) : sparseBall n m s ∩ symUnitBox n m =
      ⋃ Ω ∈ zeroPatternsOfCard n m (Fintype.card n * Fintype.card m - s),
        (zeroCoordSubspace n m (Ω : Set (n × m)) ∩ symUnitBox n m) := by
  rw [sparseBall_eq_biUnion_zeroPatternsOfCard hs, Set.iUnion₂_inter]
/-- Exact `Γ_{nm - s}` polyhedral union decomposition of `sparseBall n m s ∩ nonnegUnitBox n m`. -/
theorem sparseBall_inter_nonnegUnitBox_eq_biUnion_zeroPatternsOfCard {s : ℕ}
    (hs : s ≤ Fintype.card n * Fintype.card m) : sparseBall n m s ∩ nonnegUnitBox n m =
      ⋃ Ω ∈ zeroPatternsOfCard n m (Fintype.card n * Fintype.card m - s),
        (zeroCoordSubspace n m (Ω : Set (n × m)) ∩ nonnegUnitBox n m) := by
  rw [sparseBall_eq_biUnion_zeroPatternsOfCard hs, Set.iUnion₂_inter]
end PatternUnions

section FiniteTopology
variable {n m : Type*} [Finite n] [Finite m]
private noncomputable def entryCLM (i : n) (j : m) : Matrix n m ℝ →L[ℝ] ℝ :=
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  { toFun := fun B ↦ B i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    cont := Metric.continuous_iff.mpr fun B ε hε ↦ ⟨ε, hε, fun B' hB' ↦
      (dist_eq_norm _ _).trans_le (norm_apply_le_frobenius_norm (B' - B) i j) |>.trans_lt
        (by rwa [dist_eq_norm] at hB')⟩ }
private lemma isConvexPolyhedron_entrywise_Icc (a b : ℝ) :
    TauCeti.IsConvexPolyhedron {B : Matrix n m ℝ | ∀ i j, a ≤ B i j ∧ B i j ≤ b} := by
  let g : (n × m) ⊕ (n × m) → (Matrix n m ℝ →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun p ↦ ContinuousAffineMap.const ℝ _ a - (entryCLM p.1 p.2).toContinuousAffineMap)
      (fun p ↦ (entryCLM p.1 p.2).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ b)
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext B; refine ⟨fun h p ↦ ?_, fun h i j ↦ ⟨by linarith [show a - B i j ≤ 0 from h (.inl (i, j))],
    by linarith [show B i j - b ≤ 0 from h (.inr (i, j))]⟩⟩
  rcases p with ⟨i, j⟩ | ⟨i, j⟩ <;> [change a - B i j ≤ 0; change B i j - b ≤ 0] <;>
    linarith [(h i j).1, (h i j).2]
/-- `symUnitBox n m` is a convex polyhedron in `Matrix n m ℝ`. -/
theorem isConvexPolyhedron_symUnitBox : TauCeti.IsConvexPolyhedron (symUnitBox n m) :=
  isConvexPolyhedron_entrywise_Icc (-1) 1
/-- `nonnegUnitBox n m` is a convex polyhedron in `Matrix n m ℝ`. -/
theorem isConvexPolyhedron_nonnegUnitBox : TauCeti.IsConvexPolyhedron (nonnegUnitBox n m) :=
  isConvexPolyhedron_entrywise_Icc 0 1
/-- Every coordinate subspace `zeroCoordSubspace n m Ω` is a convex polyhedron in `Matrix n m ℝ`. -/
theorem isConvexPolyhedron_zeroCoordSubspace (Ω : Set (n × m)) :
    TauCeti.IsConvexPolyhedron (zeroCoordSubspace n m Ω) := by
  let g : Ω ⊕ Ω → (Matrix n m ℝ →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun p ↦ (entryCLM p.1.1 p.1.2).toContinuousAffineMap)
      (fun p ↦ -(entryCLM p.1.1 p.1.2).toContinuousAffineMap)
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext B; refine ⟨fun h p ↦ ?_, fun h p hp ↦ le_antisymm (show B p.1 p.2 ≤ 0 from h (.inl ⟨p, hp⟩))
    (by linarith [show -B p.1 p.2 ≤ 0 from h (.inr ⟨p, hp⟩)])⟩
  rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;> [change B p.1 p.2 ≤ 0; change -B p.1 p.2 ≤ 0] <;>
    linarith [h p hp]
/-- Every coordinate subspace `zeroCoordSubspace n m Ω` is closed in `Matrix n m ℝ`. -/
theorem isClosed_zeroCoordSubspace (Ω : Set (n × m)) : IsClosed (zeroCoordSubspace n m Ω) :=
  (isConvexPolyhedron_zeroCoordSubspace Ω).isClosed
/-- `zeroCoordSubspace n m Ω ∩ symUnitBox n m` is a convex polyhedron. -/
theorem isConvexPolyhedron_zeroCoordSubspace_inter_symUnitBox (Ω : Set (n × m)) :
    TauCeti.IsConvexPolyhedron (zeroCoordSubspace n m Ω ∩ symUnitBox n m) :=
  (isConvexPolyhedron_zeroCoordSubspace Ω).inter isConvexPolyhedron_symUnitBox
/-- `zeroCoordSubspace n m Ω ∩ nonnegUnitBox n m` is a convex polyhedron. -/
theorem isConvexPolyhedron_zeroCoordSubspace_inter_nonnegUnitBox (Ω : Set (n × m)) :
    TauCeti.IsConvexPolyhedron (zeroCoordSubspace n m Ω ∩ nonnegUnitBox n m) :=
  (isConvexPolyhedron_zeroCoordSubspace Ω).inter isConvexPolyhedron_nonnegUnitBox
/-- On finite index types, `sparseBall n m s` is closed in `Matrix n m ℝ`. -/
theorem isClosed_sparseBall (s : ℕ) : IsClosed (sparseBall n m s) := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  rw [sparseBall_eq_biUnion_supportPatternsUpTo]
  exact (supportPatternsUpTo n m s).finite_toSet.isClosed_biUnion
    fun _ _ ↦ isClosed_zeroCoordSubspace _
/-- `symUnitBox n m` is compact in `Matrix n m ℝ`. -/
theorem isCompact_symUnitBox : IsCompact (symUnitBox n m) := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  refine Metric.isCompact_of_isClosed_isBounded isConvexPolyhedron_symUnitBox.isClosed
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (Fintype.card n * Fintype.card m : ℝ),
      fun B hB ↦ ?_⟩); rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt <| (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by simp : ∑ _i : n, ∑ _j : m, (1 : ℝ) = Fintype.card n * Fintype.card m)
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; nlinarith [(hB i j).1, (hB i j).2]
/-- `nonnegUnitBox n m` is compact in `Matrix n m ℝ`. -/
theorem isCompact_nonnegUnitBox : IsCompact (nonnegUnitBox n m) :=
  isCompact_symUnitBox.of_isClosed_subset isConvexPolyhedron_nonnegUnitBox.isClosed
    (nonnegUnitBox_subset_symUnitBox n m)
/-- `sparseBall n m s ∩ symUnitBox n m` is compact in `Matrix n m ℝ`. -/
theorem isCompact_sparseBall_inter_symUnitBox (s : ℕ) :
    IsCompact (sparseBall n m s ∩ symUnitBox n m) :=
  isCompact_symUnitBox.inter_left (isClosed_sparseBall s)
/-- `sparseBall n m s ∩ nonnegUnitBox n m` is compact in `Matrix n m ℝ`. -/
theorem isCompact_sparseBall_inter_nonnegUnitBox (s : ℕ) :
    IsCompact (sparseBall n m s ∩ nonnegUnitBox n m) :=
  isCompact_nonnegUnitBox.inter_left (isClosed_sparseBall s)
end FiniteTopology

/-! ### 2. Partial Frobenius norm and inner product -/

section PartialFrobenius
variable {n m : Type*} [Fintype n] [Fintype m]
private lemma frob_norm_sq_eq_sum_prod (X : Matrix n m ℝ) :
    ‖X‖ ^ 2 = ∑ p : n × m, (X p.1 p.2) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
/-- The partial Frobenius norm `‖X‖_Γ = √(∑_{(i, j) ∈ Γ} X_{ij}^2)` on `Γ ⊆ n × m`. -/
noncomputable def partialFrobNorm (Γ : Set (n × m)) (X : Matrix n m ℝ) : ℝ := by
  classical exact Real.sqrt (∑ p : n × m, if p ∈ Γ then (X p.1 p.2) ^ 2 else 0)
theorem partialFrobNorm_def (Γ : Set (n × m)) (X : Matrix n m ℝ) : partialFrobNorm Γ X =
    (by classical exact Real.sqrt (∑ p : n × m, if p ∈ Γ then (X p.1 p.2) ^ 2 else 0)) := rfl
/-- The partial Frobenius inner product `⟨X, Y⟩_Γ = ∑_{(i, j) ∈ Γ} X_{ij} Y_{ij}` on `Γ ⊆ n × m`. -/
noncomputable def partialFrobInner (Γ : Set (n × m)) (X Y : Matrix n m ℝ) : ℝ := by
  classical exact ∑ p : n × m, if p ∈ Γ then X p.1 p.2 * Y p.1 p.2 else 0
theorem partialFrobInner_def (Γ : Set (n × m)) (X Y : Matrix n m ℝ) : partialFrobInner Γ X Y =
    (by classical exact ∑ p : n × m, if p ∈ Γ then X p.1 p.2 * Y p.1 p.2 else 0) := rfl
/-- Symmetry of `partialFrobInner`. -/
theorem partialFrobInner_comm (Γ : Set (n × m)) (X Y : Matrix n m ℝ) :
    partialFrobInner Γ X Y = partialFrobInner Γ Y X := by
  classical
  rw [partialFrobInner_def, partialFrobInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
/-- Nonnegativity of `partialFrobNorm`. -/
theorem partialFrobNorm_nonneg (Γ : Set (n × m)) (X : Matrix n m ℝ) : 0 ≤ partialFrobNorm Γ X := by
  classical
  rw [partialFrobNorm_def]; exact Real.sqrt_nonneg _
/-- Squared formula for `partialFrobNorm`. -/
theorem partialFrobNorm_sq (Γ : Set (n × m)) (X : Matrix n m ℝ) : partialFrobNorm Γ X ^ 2 =
    (by classical exact ∑ p : n × m, if p ∈ Γ then (X p.1 p.2) ^ 2 else 0) := by
  classical
  rw [partialFrobNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
/-- `partialFrobNorm Γ X ^ 2` equals `partialFrobInner Γ X X`. -/
theorem partialFrobNorm_sq_eq_partialFrobInner_self (Γ : Set (n × m)) (X : Matrix n m ℝ) :
    partialFrobNorm Γ X ^ 2 = partialFrobInner Γ X X := by
  classical
  rw [partialFrobNorm_sq, partialFrobInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
/-- Over `Set.univ`, `partialFrobNorm` coincides with the Frobenius norm `‖X‖`. -/
@[simp, grind =] theorem partialFrobNorm_univ (X : Matrix n m ℝ) :
    partialFrobNorm Set.univ X = ‖X‖ := by
  refine (sq_eq_sq₀ (partialFrobNorm_nonneg _ _) (norm_nonneg _)).mp ?_
  classical
  rw [partialFrobNorm_sq, frob_norm_sq_eq_sum_prod]; simp
/-- `partialFrobNorm Γ X = 0` iff `X` vanishes on `Γ`. -/
theorem partialFrobNorm_eq_zero_iff {Γ : Set (n × m)} {X : Matrix n m ℝ} :
    partialFrobNorm Γ X = 0 ↔ ∀ p ∈ Γ, X p.1 p.2 = 0 := by
  classical
  rw [← sq_eq_zero_iff, partialFrobNorm_sq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
  exact ⟨fun h p hp ↦ by simpa [hp] using h p (Finset.mem_univ p),
    fun h p _ ↦ by by_cases hp : p ∈ Γ <;> simp [hp, h p]⟩
/-- Disjoint additivity of squared partial Frobenius norms. -/
theorem partialFrobNorm_sq_add_disjoint {Γ₁ Γ₂ : Set (n × m)} (h : Disjoint Γ₁ Γ₂)
    (X : Matrix n m ℝ) :
    partialFrobNorm (Γ₁ ∪ Γ₂) X ^ 2 = partialFrobNorm Γ₁ X ^ 2 + partialFrobNorm Γ₂ X ^ 2 := by
  classical
  rw [partialFrobNorm_sq, partialFrobNorm_sq, partialFrobNorm_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hp₁ : p ∈ Γ₁
  · simp [hp₁, Disjoint.notMem_of_mem_left h hp₁]
  · by_cases hp₂ : p ∈ Γ₂ <;> simp [hp₁, hp₂]
/-- Complementary decomposition `‖X‖_F^2 = ‖X‖_Γ^2 + ‖X‖_{Γᶜ}^2`. -/
theorem partialFrobNorm_sq_add_compl (Γ : Set (n × m)) (X : Matrix n m ℝ) :
    ‖X‖ ^ 2 = partialFrobNorm Γ X ^ 2 + partialFrobNorm Γᶜ X ^ 2 := by
  rw [← partialFrobNorm_univ X, ← Set.union_compl_self Γ]
  exact partialFrobNorm_sq_add_disjoint disjoint_compl_right X
/-- Binomial expansion of `partialFrobNorm Γ (X - Y) ^ 2`. -/
theorem partialFrobNorm_sub_sq (Γ : Set (n × m)) (X Y : Matrix n m ℝ) :
    partialFrobNorm Γ (X - Y) ^ 2 =
      partialFrobNorm Γ X ^ 2 - 2 * partialFrobInner Γ X Y + partialFrobNorm Γ Y ^ 2 := by
  classical
  rw [partialFrobNorm_sq, partialFrobNorm_sq, partialFrobInner_def, partialFrobNorm_sq,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hp : p ∈ Γ
  · simp [hp]; ring
  · simp [hp]
end PartialFrobenius

/-! ### 3. Set-valued Frobenius projection and Moreau–Yosida resolvent bridge -/

section FrobProj
variable {n m : Type*} [Fintype n] [Fintype m]
/-- The set-valued Frobenius metric projection `P_C(B) = argmin_{X ∈ C} ‖X - B‖_F^2`. -/
def frobProj (C : Set (Matrix n m ℝ)) (B : Matrix n m ℝ) : Set (Matrix n m ℝ) :=
  {X ∈ C | ∀ Y ∈ C, ‖X - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2}
theorem frobProj_def (C : Set (Matrix n m ℝ)) (B : Matrix n m ℝ) :
    frobProj C B = {X ∈ C | ∀ Y ∈ C, ‖X - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2} := rfl
@[simp, grind =] theorem mem_frobProj_iff {C : Set (Matrix n m ℝ)} {B X : Matrix n m ℝ} :
    X ∈ frobProj C B ↔ X ∈ C ∧ ∀ Y ∈ C, ‖X - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2 := Iff.rfl
/-- Every point of `frobProj C B` lies in `C`. -/
theorem frobProj_subset (C : Set (Matrix n m ℝ)) (B : Matrix n m ℝ) : frobProj C B ⊆ C :=
  fun _ hX ↦ hX.1
/-- On any nonempty compact set `C`, `frobProj C B` is nonempty. -/
theorem nonempty_frobProj_of_isCompact {C : Set (Matrix n m ℝ)} (hC : IsCompact C)
    (hne : C.Nonempty) (B : Matrix n m ℝ) : (frobProj C B).Nonempty :=
  let ⟨X, hXC, hmin⟩ := hC.exists_isMinOn hne
    (((continuous_id.sub continuous_const).norm).pow 2).continuousOn; ⟨X, hXC, fun _ hY ↦ hmin hY⟩
/-- Equivalence between `frobProj C B` on nonempty `C` and `TauCeti.moreauYosidaResolvent`. -/
theorem mem_frobProj_iff_mem_moreauYosidaResolvent {C : Set (Matrix n m ℝ)} (hne : C.Nonempty)
    {α : ℝ} (hα : 0 < α) (B X : Matrix n m ℝ) : X ∈ frobProj C B ↔
      X ∈ TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator C)
        (Real.toNNReal α) B := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.mpr hα; have h2α : 0 < 2 * α := by positivity
  rw [mem_frobProj_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  have hpen (Z : Matrix n m ℝ) :
      ((edist B Z ^ 2 / (2 * (Real.toNNReal α : NNReal)) : ENNReal) : EReal) =
        ((‖Z - B‖ ^ 2 / (2 * α) : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ B Z, Real.coe_toNNReal α hα.le,
      dist_eq_norm, norm_sub_rev]
  refine ⟨fun ⟨hXC, hmin⟩ Y ↦ ?_, fun hmin ↦ ?_⟩
  · rw [hpen X, hpen Y, VariationalAnalysis.charIndicator_of_mem hXC, zero_add]
    by_cases hYC : Y ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hYC, zero_add, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right (hmin Y hYC) h2α.le
    · rw [VariationalAnalysis.charIndicator_of_notMem hYC, EReal.top_add_coe]; exact le_top
  · have hXC : X ∈ C := by
      by_contra hnot; obtain ⟨Y₀, hY₀C⟩ := hne; have h0 := hmin Y₀
      rw [hpen X, hpen Y₀, VariationalAnalysis.charIndicator_of_notMem hnot, EReal.top_add_coe,
        VariationalAnalysis.charIndicator_of_mem hY₀C, zero_add, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hXC, fun Y hYC ↦ ?_⟩; have hY := hmin Y
    rwa [hpen X, hpen Y, VariationalAnalysis.charIndicator_of_mem hXC,
      VariationalAnalysis.charIndicator_of_mem hYC, zero_add, zero_add, EReal.coe_le_coe_iff,
      div_le_div_iff_of_pos_right h2α] at hY
private lemma frobProj_entrywise_eq_singleton (P : ℝ → Prop) (c : ℝ → ℝ) (hc_mem : ∀ b, P (c b))
    (hc_opt : ∀ (b : ℝ) {x : ℝ}, P x →
      (c b - b) ^ 2 ≤ (x - b) ^ 2 ∧ ((c b - b) ^ 2 = (x - b) ^ 2 ↔ x = c b)) (B : Matrix n m ℝ) :
    frobProj {X : Matrix n m ℝ | ∀ i j, P (X i j)} B = {Matrix.of fun i j ↦ c (B i j)} := by
  let C_B : Matrix n m ℝ := Matrix.of fun i j ↦ c (B i j)
  ext X; simp only [mem_frobProj_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hX, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun i j ↦ hc_mem (B i j), fun Y hY ↦ ?_⟩⟩
  · have hle : ‖X - B‖ ^ 2 ≤ ‖C_B - B‖ ^ 2 := hmin C_B fun i j ↦ hc_mem (B i j)
    simp only [frob_norm_sq_eq_sum_prod, Matrix.sub_apply, C_B, Matrix.of_apply] at hle
    have hpt (p : n × m) := (hc_opt (B p.1 p.2) (hX p.1 p.2)).1
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sub_nonneg.mpr (hpt p)).mp
      (le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
        (Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (hpt p))); ext i j
    exact (hc_opt (B i j) (hX i j)).2.mp (sub_eq_zero.mp (hall (i, j) (Finset.mem_univ _))).symm
  · simp only [frob_norm_sq_eq_sum_prod, Matrix.sub_apply, Matrix.of_apply]
    exact Finset.sum_le_sum fun p _ ↦ (hc_opt (B p.1 p.2) (hY p.1 p.2)).1
end FrobProj

/-! ### 4. Subsection III-A: Projection onto `Z_s ∩ W` -/

/-- Coordinatewise clamping `P_W(B) = min(max(-E, B), E)` onto the symmetric unit box `W`. -/
def projSymBox {n m : Type*} (B : Matrix n m ℝ) : Matrix n m ℝ :=
  Matrix.of fun i j ↦ min (max (-1) (B i j)) 1
theorem projSymBox_def {n m : Type*} (B : Matrix n m ℝ) :
    projSymBox B = Matrix.of fun i j ↦ min (max (-1) (B i j)) 1 := rfl
@[simp, grind =] theorem projSymBox_apply {n m : Type*} (B : Matrix n m ℝ) (i : n) (j : m) :
    projSymBox B i j = min (max (-1) (B i j)) 1 := rfl
/-- `projSymBox B` always belongs to `symUnitBox n m`. -/
theorem projSymBox_mem_symUnitBox {n m : Type*} (B : Matrix n m ℝ) :
    projSymBox B ∈ symUnitBox n m :=
  fun _ _ ↦ ⟨le_min (by norm_num) (by norm_num), min_le_right _ _⟩

section SparseSymBox
variable {n m : Type*} [Fintype n] [Fintype m]
/-- Frobenius projection `P_{Z_s}(B)` onto the sparsity ball `sparseBall n m s`. -/
def projSparse (s : ℕ) (B : Matrix n m ℝ) : Set (Matrix n m ℝ) := frobProj (sparseBall n m s) B
theorem projSparse_def (s : ℕ) (B : Matrix n m ℝ) :
    projSparse s B = frobProj (sparseBall n m s) B := rfl
@[simp, grind =] theorem mem_projSparse_iff {s : ℕ} {B X : Matrix n m ℝ} :
    X ∈ projSparse s B ↔ X ∈ sparseBall n m s ∧ ∀ Y ∈ sparseBall n m s, ‖X - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2 :=
  Iff.rfl
private noncomputable def symBoxSaving (t : ℝ) : ℝ := min t 1 * (2 * t - min t 1)
private lemma strictMonoOn_symBoxSaving : StrictMonoOn symBoxSaving (Set.Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab; simp only [symBoxSaving]
  rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1
  · rw [min_eq_left ha1, min_eq_left hb1]; nlinarith
  · rw [min_eq_left ha1, min_eq_right hb1]; nlinarith [sq_nonneg (a - 1)]
  · linarith
  · rw [min_eq_right ha1, min_eq_right hb1]; linarith
private lemma symBoxSaving_le_and_eq_iff (b : ℝ) {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    2 * b * x - x ^ 2 ≤ symBoxSaving |b| ∧
      (2 * b * x - x ^ 2 = symBoxSaving |b| ↔ x = min (max (-1) b) 1) := by
  simp only [symBoxSaving]; rcases lt_or_ge b (-1) with hlt | hge
  · rw [abs_of_neg (by linarith), min_eq_right (by linarith : 1 ≤ -b), max_eq_left hlt.le,
      min_eq_left (by norm_num)]
    exact ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun h ↦ by rw [h]; ring⟩⟩
  · rcases le_or_gt b 1 with hle | hgt
    · rw [min_eq_left (abs_le.mpr ⟨hge, hle⟩), max_eq_right hge, min_eq_left hle,
        show |b| * (2 * |b| - |b|) = b ^ 2 by rw [← sq_abs]; ring]
      exact ⟨by nlinarith [sq_nonneg (x - b)],
        ⟨fun _ ↦ by nlinarith [sq_nonneg (x - b)], fun h ↦ by rw [h]; ring⟩⟩
    · rw [abs_of_pos (by linarith), min_eq_right hgt.le, max_eq_right (by linarith),
        min_eq_right hgt.le]; exact ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun h ↦ by rw [h]; ring⟩⟩
/-- The Frobenius projection onto `symUnitBox n m` is the singleton `{projSymBox B}`. -/
theorem frobProj_symUnitBox_eq_singleton (B : Matrix n m ℝ) :
    frobProj (symUnitBox n m) B = {projSymBox B} := by
  rw [symUnitBox_def, projSymBox_def]
  refine frobProj_entrywise_eq_singleton (fun x ↦ -1 ≤ x ∧ x ≤ 1) (fun b ↦ min (max (-1) b) 1)
    (fun _ ↦ ⟨le_min (by norm_num) (by norm_num), min_le_right _ _⟩) (fun b x hx ↦ ?_) B
  have h1 := symBoxSaving_le_and_eq_iff b hx.1 hx.2
  have hc := (symBoxSaving_le_and_eq_iff b (le_min (by norm_num) (by norm_num))
    (min_le_right _ _)).2.mpr rfl
  exact ⟨by nlinarith [h1.1], ⟨fun _ ↦ h1.2.mp (by nlinarith), fun h ↦ by rw [h]⟩⟩
/-- Set-valued Frobenius projection `P_{Z_s ∩ W}(B)` onto `sparseBall n m s ∩ symUnitBox n m`. -/
def projSparseSymBox (s : ℕ) (B : Matrix n m ℝ) : Set (Matrix n m ℝ) :=
  frobProj (sparseBall n m s ∩ symUnitBox n m) B
theorem projSparseSymBox_def (s : ℕ) (B : Matrix n m ℝ) :
    projSparseSymBox s B = frobProj (sparseBall n m s ∩ symUnitBox n m) B := rfl
@[simp, grind =] theorem mem_projSparseSymBox_iff {s : ℕ} {B X : Matrix n m ℝ} :
    X ∈ projSparseSymBox s B ↔ X ∈ sparseBall n m s ∩ symUnitBox n m ∧
      ∀ Y ∈ sparseBall n m s ∩ symUnitBox n m, ‖X - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2 := Iff.rfl
/-- `projSparseSymBox s B` is always nonempty. -/
theorem nonempty_projSparseSymBox (s : ℕ) (B : Matrix n m ℝ) : (projSparseSymBox s B).Nonempty :=
  nonempty_frobProj_of_isCompact (isCompact_sparseBall_inter_symUnitBox s)
    ⟨0, zero_mem_sparseBall_inter_symUnitBox n m s⟩ B
/-- Predicate that `Λs` indexes the `min(s, nm)` largest entries of `B` in absolute value. -/
def IsTopAbsPattern (s : ℕ) (B : Matrix n m ℝ) (Λs : Set (n × m)) : Prop :=
  Λs.ncard = min s (Fintype.card n * Fintype.card m) ∧
    ∀ p ∈ Λs, ∀ q ∉ Λs, |B q.1 q.2| ≤ |B p.1 p.2|
theorem isTopAbsPattern_def (s : ℕ) (B : Matrix n m ℝ) (Λs : Set (n × m)) :
    IsTopAbsPattern s B Λs ↔ Λs.ncard = min s (Fintype.card n * Fintype.card m) ∧
      ∀ p ∈ Λs, ∀ q ∉ Λs, |B q.1 q.2| ≤ |B p.1 p.2| := Iff.rfl
@[simp, grind =] theorem isTopAbsPattern_iff {s : ℕ} {B : Matrix n m ℝ} {Λs : Set (n × m)} :
    IsTopAbsPattern s B Λs ↔ Λs.ncard = min s (Fintype.card n * Fintype.card m) ∧
      ∀ p ∈ Λs, ∀ q ∉ Λs, |B q.1 q.2| ≤ |B p.1 p.2| := Iff.rfl
private lemma exists_finset_top_weight {α : Type*} [Fintype α] (w : α → ℝ) :
    ∀ {k : ℕ}, k ≤ Fintype.card α → ∃ S : Finset α, S.card = k ∧ ∀ p ∈ S, ∀ q ∉ S, w q ≤ w p
  | 0, _ => ⟨∅, Finset.card_empty, fun _ hp ↦ False.elim (Finset.notMem_empty _ hp)⟩
  | k + 1, hk => by
    classical
    obtain ⟨S, hScard, hS⟩ := exists_finset_top_weight w (Nat.le_of_succ_le hk)
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image Sᶜ w
      (by rw [← Finset.card_pos, Finset.card_compl]; omega)
    refine ⟨insert p₀ S,
      Finset.card_insert_of_notMem (Finset.mem_compl.mp hp₀_mem) ▸ congrArg (· + 1) hScard,
      fun p hp q hq ↦ ?_⟩; have hqS : q ∉ S := fun h ↦ hq (Finset.mem_insert_of_mem h)
    exact (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hp₀_max q (Finset.mem_compl.mpr hqS))
      (fun hpS ↦ hS p hpS q hqS)
/-- Every matrix `B` and sparsity budget `s` admit a top-`s` absolute-value pattern `Λs`. -/
theorem exists_isTopAbsPattern (s : ℕ) (B : Matrix n m ℝ) :
    ∃ Λs : Set (n × m), IsTopAbsPattern s B Λs := by
  have hk : min s (Fintype.card n * Fintype.card m) ≤ Fintype.card (n × m) :=
    Fintype.card_prod n m ▸ min_le_right _ _
  obtain ⟨S, hScard, hS⟩ := exists_finset_top_weight (fun p : n × m ↦ |B p.1 p.2|) hk
  exact ⟨(S : Set (n × m)), by rwa [Set.ncard_coe_finset], fun p hp q hq ↦ hS p hp q hq⟩
/-- A chosen index set `Λ_s(B)` of the `min(s, nm)` largest entries of `B` in absolute value. -/
noncomputable def topAbsPattern (s : ℕ) (B : Matrix n m ℝ) : Set (n × m) :=
  (exists_isTopAbsPattern s B).choose
theorem topAbsPattern_def (s : ℕ) (B : Matrix n m ℝ) :
    topAbsPattern s B = (exists_isTopAbsPattern s B).choose := rfl
/-- `topAbsPattern s B` satisfies `IsTopAbsPattern s B`. -/
theorem topAbsPattern_spec (s : ℕ) (B : Matrix n m ℝ) : IsTopAbsPattern s B (topAbsPattern s B) :=
  (exists_isTopAbsPattern s B).choose_spec
/-- Squared Frobenius norm split `‖X‖_F^2 = ‖X‖_{Λ_s(B)}^2 + ‖X‖_{Λ \ Λ_s(B)}^2`. -/
theorem frobenius_norm_sq_eq_partialFrobNorm_topAbs (s : ℕ) (B X : Matrix n m ℝ) : ‖X‖ ^ 2 =
    partialFrobNorm (topAbsPattern s B) X ^ 2 + partialFrobNorm (topAbsPattern s B)ᶜ X ^ 2 :=
  partialFrobNorm_sq_add_compl (topAbsPattern s B) X

private lemma sum_le_and_eq_top_finset_aux {α : Type*} [DecidableEq α] {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ_mono : StrictMonoOn φ (Set.Ici 0)) {v : α → ℝ} (hv : ∀ a, 0 ≤ v a)
    {L₀ : Finset α} (hL₀_top : ∀ p ∈ L₀, ∀ q ∉ L₀, v q ≤ v p) :
    ∀ (d : ℕ) {T : Finset α}, T.card ≤ L₀.card → (T \ L₀).card = d →
      (∑ p ∈ T, φ (v p) ≤ ∑ p ∈ L₀, φ (v p)) ∧ ((∑ p ∈ T, φ (v p) = ∑ p ∈ L₀, φ (v p)) →
        ∃ Ls : Finset α, Ls.card = L₀.card ∧ (∀ p ∈ Ls, ∀ q ∉ Ls, v q ≤ v p) ∧
          T ⊆ Ls ∧ ∀ p ∈ Ls, p ∉ T → v p = 0)
  | 0, T, _, hd => by
    have hg_nn (p : α) : 0 ≤ φ (v p) := by
      simpa [hφ0] using hφ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hv p)) (hv p)
    have hsub : T ⊆ L₀ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    refine ⟨Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hg_nn p, fun heq ↦ ?_⟩
    have hsum0 : ∑ p ∈ L₀ \ T, φ (v p) = 0 := by
      linarith [Finset.sum_sdiff hsub (f := fun p ↦ φ (v p))]
    exact ⟨L₀, rfl, hL₀_top, hsub, fun p hp hpT ↦ hφ_mono.injOn (Set.mem_Ici.mpr (hv p))
      (Set.mem_Ici.mpr le_rfl) (((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hg_nn x).mp hsum0 p
        (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)).trans hφ0.symm)⟩
  | d + 1, T, hTcard, hd => by
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < (T \ L₀).card)
    have ⟨hq₀T, hq₀L⟩ := Finset.mem_sdiff.mp hq₀
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < (L₀ \ T).card by
      have h1 := Finset.card_inter_add_card_sdiff T L₀
      have h2 := Finset.card_inter_add_card_sdiff L₀ T; rw [Finset.inter_comm] at h1; omega)
    have ⟨hp₀L, hp₀T⟩ := Finset.mem_sdiff.mp hp₀; have hpq_ne : p₀ ≠ q₀ := fun h ↦ hq₀L (h ▸ hp₀L)
    let T' : Finset α := insert p₀ (T.erase q₀)
    have hp₀_not : p₀ ∉ T.erase q₀ := fun h ↦ hp₀T (Finset.erase_subset q₀ T h)
    have hT'_card : T'.card ≤ L₀.card := by
      rwa [Finset.card_insert_of_notMem hp₀_not, Finset.card_erase_of_mem hq₀T,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨q₀, hq₀T⟩)]
    have hd' : (T' \ L₀).card = d := by
      have hsdiff : T' \ L₀ = (T \ L₀).erase q₀ := by
        ext x; rcases eq_or_ne x p₀ with rfl | hxp; · simp [T', hp₀L]
        rcases eq_or_ne x q₀ with rfl | hxq <;> [simp [T', hxp]; simp [T', hxp, hxq]]
      rw [hsdiff, Finset.card_erase_of_mem hq₀, hd]; rfl
    have hsum_T := (Finset.add_sum_erase T (fun p ↦ φ (v p)) hq₀T).symm
    have hsum_T' : ∑ p ∈ T', φ (v p) = φ (v p₀) + ∑ p ∈ T.erase q₀, φ (v p) :=
      Finset.sum_insert hp₀_not
    have hg_qp := hφ_mono.monotoneOn (Set.mem_Ici.mpr (hv q₀)) (Set.mem_Ici.mpr (hv p₀))
      (hL₀_top p₀ hp₀L q₀ hq₀L)
    have ⟨hih_le, hih_eq⟩ := sum_le_and_eq_top_finset_aux hφ0 hφ_mono hv hL₀_top d hT'_card hd'
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hv_eq := hφ_mono.injOn (Set.mem_Ici.mpr (hv q₀)) (Set.mem_Ici.mpr (hv p₀)) (by linarith)
    obtain ⟨Ls', hLs'_card, hLs'_top, hT'_sub, hLs'_zero⟩ := hih_eq (by linarith)
    have hp₀_Ls' : p₀ ∈ Ls' := hT'_sub (Finset.mem_insert_self p₀ _); by_cases hq₀_Ls' : q₀ ∈ Ls'
    · have hvq₀ : v q₀ = 0 := hLs'_zero q₀ hq₀_Ls' (by simp [T', hpq_ne.symm])
      exact ⟨Ls', hLs'_card, hLs'_top,
        fun x hx ↦ (eq_or_ne x q₀).elim (fun h ↦ h ▸ hq₀_Ls') fun hxq ↦
          hT'_sub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxq, hx⟩)),
        fun x hx hxT ↦ (eq_or_ne x p₀).elim (fun h ↦ h ▸ hv_eq.symm.trans hvq₀) fun hxp ↦
          hLs'_zero x hx fun hxT' ↦
            hxT (Finset.erase_subset q₀ T ((Finset.mem_insert.mp hxT').resolve_left hxp))⟩
    · refine ⟨insert q₀ (Ls'.erase p₀), ?_, fun p hp q hq ↦ ?_, fun x hx ↦ ?_, fun x hx hxT ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem (fun h ↦ hq₀_Ls' (Finset.erase_subset p₀ Ls' h)),
          Finset.card_erase_of_mem hp₀_Ls', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p₀, hp₀_Ls'⟩),
          hLs'_card]
      · obtain ⟨a, ha, hva⟩ : ∃ a ∈ Ls', v a = v p :=
          (Finset.mem_insert.mp hp).elim (fun h ↦ ⟨p₀, hp₀_Ls', h ▸ hv_eq.symm⟩)
            fun hp_er ↦ ⟨p, Finset.erase_subset p₀ Ls' hp_er, rfl⟩
        obtain ⟨b, hb, hvb⟩ : ∃ b ∉ Ls', v b = v q :=
          (eq_or_ne q p₀).elim (fun h ↦ ⟨q₀, hq₀_Ls', h ▸ hv_eq⟩) fun hqp ↦
            ⟨q, fun hqLs' ↦ hq (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqp, hqLs'⟩)), rfl⟩
        exact hvb ▸ hva ▸ hLs'_top a ha b hb
      · exact (eq_or_ne x q₀).elim (fun h ↦ by subst h; exact Finset.mem_insert_self _ _) fun hxq ↦
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hp₀T (h ▸ hx),
            hT'_sub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxq, hx⟩))⟩)
      · have hx_er := (Finset.mem_insert.mp hx).resolve_left fun h ↦ hxT (h ▸ hq₀T)
        exact hLs'_zero x (Finset.erase_subset p₀ Ls' hx_er) fun hxT' ↦
          hxT (Finset.erase_subset q₀ T
            ((Finset.mem_insert.mp hxT').resolve_left (Finset.mem_erase.mp hx_er).1))

private lemma mem_frobProj_sparseBall_inter_iff (P : ℝ → Prop) (c φ : ℝ → ℝ) (hc0 : c 0 = 0)
    (hc_mem : ∀ b, P (c b)) (hφ0 : φ 0 = 0) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hc_opt : ∀ (b : ℝ) {x : ℝ}, P x →
      2 * b * x - x ^ 2 ≤ φ |b| ∧ (2 * b * x - x ^ 2 = φ |b| ↔ x = c b))
    (s : ℕ) (B X : Matrix n m ℝ) :
    X ∈ frobProj (sparseBall n m s ∩ {Y | ∀ i j, P (Y i j)}) B ↔ ∃ Λs : Set (n × m),
      IsTopAbsPattern s B Λs ∧
        X = (by classical exact Matrix.of fun i j ↦ if (i, j) ∈ Λs then c (B i j) else 0) := by
  classical
  let trunc (Λs : Set (n × m)) : Matrix n m ℝ :=
    Matrix.of fun i j ↦ if (i, j) ∈ Λs then c (B i j) else 0
  have htrunc_feas {Λs : Set (n × m)} (hΛs : IsTopAbsPattern s B Λs) :
      trunc Λs ∈ sparseBall n m s ∩ {Y | ∀ i j, P (Y i j)} := by
    have hsub : (trunc Λs).supportPattern ⊆ Λs := fun p hp ↦
      by_contra fun hnot ↦ hp (by simp [trunc, hnot])
    exact ⟨(Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hΛs.1.le.trans (min_le_left _ _)),
      fun i j ↦ by dsimp [trunc]; split_ifs; exacts [hc_mem _, hc0 ▸ hc_mem 0]⟩
  have hnorm_gen (Y : Matrix n m ℝ) :
      ‖Y - B‖ ^ 2 = ‖B‖ ^ 2 - ∑ p : n × m, (2 * B p.1 p.2 * Y p.1 p.2 - Y p.1 p.2 ^ 2) := by
    simp only [frob_norm_sq_eq_sum_prod, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_Y (Y : Matrix n m ℝ) : ‖Y - B‖ ^ 2 = ‖B‖ ^ 2 -
      ∑ p ∈ Y.supportPattern.toFinset, (2 * B p.1 p.2 * Y p.1 p.2 - Y p.1 p.2 ^ 2) := by
    rw [hnorm_gen Y, Finset.sum_subset (Finset.subset_univ Y.supportPattern.toFinset)]
    intro p _ hp; have hp0 : Y p.1 p.2 = 0 := by simpa [Set.mem_toFinset] using hp
    simp [hp0]
  have hnorm_trunc (Λs : Set (n × m)) :
      ‖trunc Λs - B‖ ^ 2 = ‖B‖ ^ 2 - ∑ p ∈ Λs.toFinset, φ |B p.1 p.2| := by
    rw [hnorm_gen (trunc Λs), ← Finset.sum_subset (Finset.subset_univ Λs.toFinset) fun p _ hp ↦ by
      have hp' : p ∉ Λs := by simpa using hp
      simp [trunc, hp']]
    refine congrArg (‖B‖ ^ 2 - ·) (Finset.sum_congr rfl fun p hp ↦ ?_)
    have hp' : p ∈ Λs := Set.mem_toFinset.mp hp
    simpa [trunc, hp'] using (hc_opt (B p.1 p.2) (hc_mem _)).2.mpr rfl
  have hfin {Λ : Set (n × m)} (h : IsTopAbsPattern s B Λ) :
      Λ.toFinset.card = min s (Fintype.card (n × m)) ∧
        ∀ p ∈ Λ.toFinset, ∀ q ∉ Λ.toFinset, |B q.1 q.2| ≤ |B p.1 p.2| :=
    ⟨by rw [← Set.ncard_eq_toFinset_card', h.1, Fintype.card_prod],
      fun p hp q hq ↦ h.2 p (Set.mem_toFinset.mp hp) q (by simpa using hq)⟩
  let Λ₀ := topAbsPattern s B; have ⟨hL₀_card, hL₀_top⟩ := hfin (topAbsPattern_spec s B)
  have hcard_le {Y : Matrix n m ℝ} (hY : Y ∈ sparseBall n m s) :
      Y.supportPattern.toFinset.card ≤ Λ₀.toFinset.card := by
    rw [hL₀_card]; exact le_min (by rwa [← Set.ncard_eq_toFinset_card']) (Finset.card_le_univ _)
  have hopt_bound : ∀ Y ∈ sparseBall n m s ∩ {Y | ∀ i j, P (Y i j)},
      ‖trunc Λ₀ - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2 := fun Y ⟨hY_sp, hY_P⟩ ↦ by
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ Y.supportPattern.toFinset) ↦
      (hc_opt (B p.1 p.2) (hY_P p.1 p.2)).1
    have h2 := (sum_le_and_eq_top_finset_aux hφ0 hφ_mono (fun _ ↦ abs_nonneg _) hL₀_top _
      (hcard_le hY_sp) rfl).1; rw [hnorm_trunc Λ₀, hnorm_Y Y]; linarith
  refine ⟨fun ⟨⟨hX_sp, hX_P⟩, hX_min⟩ ↦ ?_, fun ⟨Λs, hΛs, hX⟩ ↦ ?_⟩
  · have hle₀ : ‖X - B‖ ^ 2 ≤ ‖trunc Λ₀ - B‖ ^ 2 := hX_min _ (htrunc_feas (topAbsPattern_spec s B))
    have hpt (p : n × m) := hc_opt (B p.1 p.2) (hX_P p.1 p.2)
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ X.supportPattern.toFinset) ↦ (hpt p).1
    have ⟨h2, heq_imp⟩ := sum_le_and_eq_top_finset_aux hφ0 hφ_mono (fun _ ↦ abs_nonneg _) hL₀_top
      _ (hcard_le hX_sp) rfl; rw [hnorm_Y X, hnorm_trunc Λ₀] at hle₀
    have hsum_diff : ∑ p ∈ X.supportPattern.toFinset,
        (φ |B p.1 p.2| - (2 * B p.1 p.2 * X p.1 p.2 - X p.1 p.2 ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    obtain ⟨Ls, hLs_card, hLs_top, hsub, hzero⟩ := heq_imp (by linarith)
    refine ⟨(Ls : Set (n × m)), ⟨by
        rw [Set.ncard_coe_finset, hLs_card, hL₀_card, Fintype.card_prod],
      fun p hp q hq ↦ hLs_top p hp q hq⟩, ?_⟩
    ext i j; by_cases hij_supp : (i, j) ∈ X.supportPattern.toFinset
    · have hX_eq_c := (hpt (i, j)).2.mp (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun q _ ↦ sub_nonneg.mpr (hpt q).1).mp hsum_diff (i, j) hij_supp)).symm
      simp [hsub hij_supp, hX_eq_c]
    · have hX0 : X i j = 0 := by simpa [Set.mem_toFinset] using hij_supp
      by_cases hij_Ls : (i, j) ∈ Ls
      · simp [hij_Ls, hX0, abs_eq_zero.mp (hzero (i, j) hij_Ls hij_supp), hc0]
      · simp [hij_Ls, hX0]
  · subst hX; obtain ⟨hLs_c, hLs_top⟩ := hfin hΛs
    have hLs_card : Λs.toFinset.card = Λ₀.toFinset.card := hLs_c.trans hL₀_card.symm
    have hsum_eq := le_antisymm
      (sum_le_and_eq_top_finset_aux hφ0 hφ_mono (fun _ ↦ abs_nonneg _) hL₀_top _ hLs_card.le rfl).1
      (sum_le_and_eq_top_finset_aux hφ0 hφ_mono (fun _ ↦ abs_nonneg _) hLs_top _ hLs_card.ge rfl).1
    refine ⟨htrunc_feas hΛs, fun Y hY ↦ ?_⟩; change ‖trunc Λs - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2
    rw [hnorm_trunc Λs, hsum_eq, ← hnorm_trunc Λ₀]; exact hopt_bound Y hY

/-- `X ∈ projSparse s B` iff `X` retains `B` on a top-`s` absolute-value set `Λs` and zeros `Λsᶜ`.
-/
theorem mem_projSparse_iff_exists_isTopAbsPattern (s : ℕ) (B X : Matrix n m ℝ) :
    X ∈ projSparse s B ↔ ∃ Λs : Set (n × m), IsTopAbsPattern s B Λs ∧
      X = (by classical exact Matrix.of fun i j ↦ if (i, j) ∈ Λs then B i j else 0) := by
  have hinter :
      sparseBall n m s = sparseBall n m s ∩ {Y : Matrix n m ℝ | ∀ (_ : n) (_ : m), True} := by simp
  rw [projSparse_def, hinter]
  exact mem_frobProj_sparseBall_inter_iff (fun _ ↦ True) (fun b ↦ b) (fun t ↦ t ^ 2) rfl
    (fun _ ↦ trivial) (by norm_num) (fun a (ha : 0 ≤ a) b _ hab ↦ by nlinarith)
    (fun b x _ ↦ by rw [sq_abs]; exact ⟨by nlinarith [sq_nonneg (x - b)],
      ⟨fun _ ↦ by nlinarith, fun h ↦ by rw [h]; ring⟩⟩) s B X
/-- `projSparse s B` is always nonempty. -/
theorem nonempty_projSparse (s : ℕ) (B : Matrix n m ℝ) : (projSparse s B).Nonempty :=
  ⟨_, (mem_projSparse_iff_exists_isTopAbsPattern s B _).mpr
    ⟨topAbsPattern s B, topAbsPattern_spec s B, rfl⟩⟩
/-- For `IsTopAbsPattern s B Λs`, `P_B` retaining `B` on `Λs` lies in `projSparse s B` and satisfies
`‖X - B‖_{Λ_s(B)}^2 + ‖X‖_{Λ \ Λ_s(B)}^2 = ‖X - P_B‖_F^2`. -/
theorem partialFrobNorm_sub_sq_add_compl_eq_norm_sub_sq_of_isTopAbsPattern {s : ℕ}
    {B : Matrix n m ℝ} {Λs : Set (n × m)} (hΛ : IsTopAbsPattern s B Λs) (X : Matrix n m ℝ) :
    (by classical exact Matrix.of fun i j ↦ if (i, j) ∈ Λs then B i j else 0) ∈ projSparse s B ∧
      partialFrobNorm Λs (X - B) ^ 2 + partialFrobNorm Λsᶜ X ^ 2 =
        ‖X - (by classical exact Matrix.of fun i j ↦ if (i, j) ∈ Λs then B i j else 0)‖ ^ 2 := by
  classical
  let P_B : Matrix n m ℝ := Matrix.of fun i j ↦ if (i, j) ∈ Λs then B i j else 0
  refine ⟨(mem_projSparse_iff_exists_isTopAbsPattern s B P_B).mpr ⟨Λs, hΛ, rfl⟩, ?_⟩
  rw [partialFrobNorm_sq_add_compl Λs (X - P_B)]; congr 1 <;>
    · rw [partialFrobNorm_sq, partialFrobNorm_sq]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ Λs <;> simp [P_B, hp]
/-- Closed-form composite projection `P_{Z_s ∩ W}(B) = P_W(P_{Z_s}(B))`. -/
theorem projSparseSymBox_eq_image_projSymBox (s : ℕ) (B : Matrix n m ℝ) :
    projSparseSymBox s B = projSymBox '' projSparse s B := by
  ext X; change X ∈ frobProj (sparseBall n m s ∩ {Y | ∀ i j, -1 ≤ Y i j ∧ Y i j ≤ 1}) B ↔ _
  rw [mem_frobProj_sparseBall_inter_iff (fun x ↦ -1 ≤ x ∧ x ≤ 1) (fun b ↦ min (max (-1) b) 1)
    symBoxSaving (by norm_num) (fun _ ↦ ⟨le_min (by norm_num) (by norm_num), min_le_right _ _⟩)
    (by simp [symBoxSaving]) strictMonoOn_symBoxSaving
    (fun b _ hx ↦ symBoxSaving_le_and_eq_iff b hx.1 hx.2) s B X]
  simp only [Set.mem_image, mem_projSparse_iff_exists_isTopAbsPattern]
  refine ⟨fun ⟨Λs, hΛs, hX⟩ ↦ ⟨_, ⟨Λs, hΛs, rfl⟩, ?_⟩,
    fun ⟨_, ⟨Λs, hΛs, rfl⟩, hX⟩ ↦ ⟨Λs, hΛs, ?_⟩⟩ <;>
    · subst hX
      classical
        ext i j
        by_cases h : (i, j) ∈ Λs <;> simp [projSymBox_apply, h]
end SparseSymBox

/-! #### `2 × 1` non-commutativity witness for `P_{Z_s}` and `P_W` -/

section NoncommWitnessSymBox
private lemma fin_two_one_frob_norm_sq (M : Matrix (Fin 2) (Fin 1) ℝ) :
    ‖M‖ ^ 2 = (M 0 0) ^ 2 + (M 1 0) ^ 2 := by
  rw [frob_norm_sq_eq_sum_prod, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.sum_univ_one]
private lemma projSparse_one_eq_singleton {M : Matrix (Fin 2) (Fin 1) ℝ} {k : Fin 2}
    (hgt : ∀ i ≠ k, |M i 0| < |M k 0|) :
    projSparse 1 M = {Matrix.of fun i _ ↦ if i = k then M k 0 else 0} := by
  ext Z; rw [mem_projSparse_iff_exists_isTopAbsPattern, Set.mem_singleton_iff]
  refine ⟨fun ⟨Λs, ⟨hcard, htop⟩, hZ⟩ ↦ ?_, fun hZ ↦ ?_⟩
  · subst hZ
    rcases (by simpa using hcard : Λs = {(0, 0)} ∨ Λs = {(1, 0)}) with rfl | rfl <;>
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · classical
        ext a b
        fin_cases b
        fin_cases a <;> simp
    · exact False.elim ((hgt 0 (by decide)).not_ge (htop (0, 0) rfl (1, 0) (by simp)))
    · exact False.elim ((hgt 1 (by decide)).not_ge (htop (1, 0) rfl (0, 0) (by simp)))
    · classical
        ext a b
        fin_cases b
        fin_cases a <;> simp
  · subst hZ; refine ⟨{(k, 0)}, ⟨by fin_cases k <;> simp, fun p hp q hq ↦ ?_⟩, ?_⟩
    · rw [Set.mem_singleton_iff] at hp; subst hp; rcases q with ⟨i, j⟩; fin_cases j
      exact (eq_or_ne i k).elim (fun h ↦ False.elim (hq (by simp [h]))) fun h ↦ (hgt i h).le
    · classical
        ext a b
        fin_cases b
        fin_cases a <;> fin_cases k <;> simp
/-- For `B = (3, -4)^T` and `s = 1`, `P_W(P_{Z_1}(B)) = {(0, -1)^T}`. -/
theorem image_projSymBox_projSparse_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    projSymBox '' projSparse 1 B = {Matrix.of fun i _ ↦ if i = 0 then 0 else -1} := by
  intro B; rw [projSparse_one_eq_singleton (k := 1) fun i hi ↦ by
    fin_cases i <;> simp [B] at hi ⊢; norm_num, Set.image_singleton]
  congr 1; ext i j; fin_cases j; fin_cases i <;> simp [B]
/-- For `B = (3, -4)^T` and `s = 1`, `(1, 0)^T ∈ P_{Z_1}(P_W(B))`. -/
theorem mem_projSparse_projSymBox_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    Matrix.of (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) ∈ projSparse 1 (projSymBox B) := by
  intro B; rw [mem_projSparse_iff_exists_isTopAbsPattern]
  refine ⟨{(0, 0)}, ⟨by simp, fun p hp q hq ↦ ?_⟩, ?_⟩
  · rw [Set.mem_singleton_iff] at hp; subst hp; rcases q with ⟨i, j⟩; fin_cases j; fin_cases i
    · exact False.elim (hq (Set.mem_singleton _))
    · simp [B]
  · classical
    ext i j; fin_cases j; fin_cases i <;> simp [B]
/-- Squared Frobenius residual `‖(0, -1)^T - (3, -4)^T‖_F^2 = 18`. -/
theorem norm_sub_sq_projSparseSymBox_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    ‖Matrix.of (fun i (_ : Fin 1) ↦ if i = 0 then (0 : ℝ) else -1) - B‖ ^ 2 = 18 := by
  intro B; rw [fin_two_one_frob_norm_sq]; simp [B]; norm_num
/-- Squared Frobenius residual `‖(1, 0)^T - (3, -4)^T‖_F^2 = 20`. -/
theorem norm_sub_sq_projSparse_projSymBox_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    ‖Matrix.of (fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) - B‖ ^ 2 = 20 := by
  intro B; rw [fin_two_one_frob_norm_sq]; simp [B]; norm_num
/-- Non-commutativity: for `B = (3, -4)^T` and `s = 1`, `P_{Z_1 ∩ W}(B) ≠ P_{Z_1}(P_W(B))`. -/
theorem projSparseSymBox_ne_projSparse_projSymBox_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    projSparseSymBox 1 B ≠ projSparse 1 (projSymBox B) := by
  intro B hEq; have hmem : Matrix.of (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) ∈ projSparseSymBox 1 B
    := hEq ▸ mem_projSparse_projSymBox_noncommWitness
  rw [projSparseSymBox_eq_image_projSymBox, image_projSymBox_projSparse_noncommWitness,
    Set.mem_singleton_iff] at hmem; simpa using congrFun (congrFun hmem 0) 0
end NoncommWitnessSymBox

/-! ### 5. Subsection III-B: Projection onto `Z_s ∩ W_{[0,1]}` -/

section SparseNonnegBoxDefs
variable {n m : Type*}
/-- Entrywise nonnegative projection `P_{≥ 0}(B) = max(0, B)`. -/
def projNonneg (B : Matrix n m ℝ) : Matrix n m ℝ := Matrix.of fun i j ↦ max 0 (B i j)
theorem projNonneg_def (B : Matrix n m ℝ) : projNonneg B = Matrix.of fun i j ↦ max 0 (B i j) := rfl
@[simp, grind =] theorem projNonneg_apply (B : Matrix n m ℝ) (i : n) (j : m) :
    projNonneg B i j = max 0 (B i j) := rfl
/-- Entrywise upper-cap projection `P_{≤ 1}(B) = min(E, B)`. -/
def projLeOne (B : Matrix n m ℝ) : Matrix n m ℝ := Matrix.of fun i j ↦ min 1 (B i j)
theorem projLeOne_def (B : Matrix n m ℝ) : projLeOne B = Matrix.of fun i j ↦ min 1 (B i j) := rfl
@[simp, grind =] theorem projLeOne_apply (B : Matrix n m ℝ) (i : n) (j : m) :
    projLeOne B i j = min 1 (B i j) := rfl
/-- The strict-negative entry index set `Γ_{<0}(B) = {p : n × m | B p.1 p.2 < 0}`. -/
def negCoordSet (B : Matrix n m ℝ) : Set (n × m) := {p | B p.1 p.2 < 0}
theorem negCoordSet_def (B : Matrix n m ℝ) : negCoordSet B = {p | B p.1 p.2 < 0} := rfl
@[simp, grind =] theorem mem_negCoordSet_iff {B : Matrix n m ℝ} {p : n × m} :
    p ∈ negCoordSet B ↔ B p.1 p.2 < 0 := Iff.rfl
/-- The unit-interval entry index set `Γ_{[0,1]}(B) = {p | 0 ≤ B p.1 p.2 ∧ B p.1 p.2 ≤ 1}`. -/
def unitCoordSet (B : Matrix n m ℝ) : Set (n × m) := {p | 0 ≤ B p.1 p.2 ∧ B p.1 p.2 ≤ 1}
theorem unitCoordSet_def (B : Matrix n m ℝ) :
    unitCoordSet B = {p | 0 ≤ B p.1 p.2 ∧ B p.1 p.2 ≤ 1} := rfl
@[simp, grind =] theorem mem_unitCoordSet_iff {B : Matrix n m ℝ} {p : n × m} :
    p ∈ unitCoordSet B ↔ 0 ≤ B p.1 p.2 ∧ B p.1 p.2 ≤ 1 := Iff.rfl
/-- The above-unit entry index set `Γ_{>1}(B) = {p : n × m | 1 < B p.1 p.2}`. -/
def gtOneCoordSet (B : Matrix n m ℝ) : Set (n × m) := {p | 1 < B p.1 p.2}
theorem gtOneCoordSet_def (B : Matrix n m ℝ) : gtOneCoordSet B = {p | 1 < B p.1 p.2} := rfl
@[simp, grind =] theorem mem_gtOneCoordSet_iff {B : Matrix n m ℝ} {p : n × m} :
    p ∈ gtOneCoordSet B ↔ 1 < B p.1 p.2 := Iff.rfl
/-- The nonnegative entry index set `Λ̃(B) = Γ_{[0,1]}(B) ∪ Γ_{>1}(B)`. -/
def nonnegCoordSet (B : Matrix n m ℝ) : Set (n × m) := unitCoordSet B ∪ gtOneCoordSet B
theorem nonnegCoordSet_def (B : Matrix n m ℝ) :
    nonnegCoordSet B = unitCoordSet B ∪ gtOneCoordSet B := rfl
@[simp, grind =] theorem mem_nonnegCoordSet_iff {B : Matrix n m ℝ} {p : n × m} :
    p ∈ nonnegCoordSet B ↔ 0 ≤ B p.1 p.2 := by
  simp only [nonnegCoordSet_def, Set.mem_union, mem_unitCoordSet_iff, mem_gtOneCoordSet_iff]
  exact ⟨fun h ↦ h.elim And.left (fun _ ↦ by linarith),
    fun h ↦ (le_or_gt (B p.1 p.2) 1).imp (⟨h, ·⟩) id⟩
end SparseNonnegBoxDefs

section SparseNonnegBox
variable {n m : Type*} [Fintype n] [Fintype m]
/-- The Frobenius projection onto `{X | ∀ i j, 0 ≤ X i j}` is `{projNonneg B}`. -/
theorem frobProj_nonneg_eq_singleton (B : Matrix n m ℝ) :
    frobProj {X : Matrix n m ℝ | ∀ i j, 0 ≤ X i j} B = {projNonneg B} := by
  rw [projNonneg_def]; exact frobProj_entrywise_eq_singleton (0 ≤ ·) (max 0 ·) (le_max_left 0)
    (fun b _ _ ↦ by
      rcases le_or_gt 0 b with hb | hb <;> [rw [max_eq_right hb]; rw [max_eq_left hb.le]] <;>
        exact ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun h ↦ by rw [h]⟩⟩) B
/-- The Frobenius projection onto `{X | ∀ i j, X i j ≤ 1}` is `{projLeOne B}`. -/
theorem frobProj_leOne_eq_singleton (B : Matrix n m ℝ) :
    frobProj {X : Matrix n m ℝ | ∀ i j, X i j ≤ 1} B = {projLeOne B} := by
  rw [projLeOne_def]; exact frobProj_entrywise_eq_singleton (· ≤ 1) (min 1 ·) (min_le_left 1)
    (fun b _ _ ↦ by
      rcases le_or_gt b 1 with hb | hb <;> [rw [min_eq_right hb]; rw [min_eq_left hb.le]] <;>
        exact ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun h ↦ by rw [h]⟩⟩) B
/-- Set-valued Frobenius projection `P_{Z_s ∩ W_{[0,1]}}(B)` onto `Z_s ∩ W_{[0,1]}`. -/
def projSparseNonnegBox (s : ℕ) (B : Matrix n m ℝ) : Set (Matrix n m ℝ) :=
  frobProj (sparseBall n m s ∩ nonnegUnitBox n m) B
theorem projSparseNonnegBox_def (s : ℕ) (B : Matrix n m ℝ) :
    projSparseNonnegBox s B = frobProj (sparseBall n m s ∩ nonnegUnitBox n m) B := rfl
@[simp, grind =] theorem mem_projSparseNonnegBox_iff {s : ℕ} {B X : Matrix n m ℝ} :
    X ∈ projSparseNonnegBox s B ↔ X ∈ sparseBall n m s ∩ nonnegUnitBox n m ∧
      ∀ Y ∈ sparseBall n m s ∩ nonnegUnitBox n m, ‖X - B‖ ^ 2 ≤ ‖Y - B‖ ^ 2 := Iff.rfl
/-- `projSparseNonnegBox s B` is always nonempty. -/
theorem nonempty_projSparseNonnegBox (s : ℕ) (B : Matrix n m ℝ) :
    (projSparseNonnegBox s B).Nonempty :=
  nonempty_frobProj_of_isCompact (isCompact_sparseBall_inter_nonnegUnitBox s)
    ⟨0, zero_mem_sparseBall_inter_nonnegUnitBox n m s⟩ B
/-- Three-way squared norm split `‖X‖_F^2 = ‖X‖_{Γ_{<0}}^2 + ‖X‖_{Γ_{[0,1]}}^2 + ‖X‖_{Γ_{>1}}^2`. -/
theorem frobenius_norm_sq_eq_neg_add_unit_add_gtOne (B X : Matrix n m ℝ) :
    ‖X‖ ^ 2 = partialFrobNorm (negCoordSet B) X ^ 2 +
      partialFrobNorm (unitCoordSet B) X ^ 2 + partialFrobNorm (gtOneCoordSet B) X ^ 2 := by
  have huniv : negCoordSet B ∪ nonnegCoordSet B = Set.univ := by ext p; simp [lt_or_ge]
  have hdisj1 : Disjoint (negCoordSet B) (nonnegCoordSet B) :=
    Set.disjoint_left.mpr fun _ hlt hge ↦ not_le_of_gt hlt (mem_nonnegCoordSet_iff.mp hge)
  have hdisj2 : Disjoint (unitCoordSet B) (gtOneCoordSet B) :=
    Set.disjoint_left.mpr fun _ hp hgt ↦ not_lt_of_ge hp.2 hgt
  rw [← partialFrobNorm_univ X, ← huniv, partialFrobNorm_sq_add_disjoint hdisj1,
    nonnegCoordSet_def, partialFrobNorm_sq_add_disjoint hdisj2, add_assoc]
/-- Closed-form three-stage projection `P_{Z_s ∩ W_{[0,1]}}(B) = P_{≤ 1}(P_{Z_s}(P_{≥ 0}(B)))`. -/
theorem projSparseNonnegBox_eq_image_projLeOne (s : ℕ) (B : Matrix n m ℝ) :
    projSparseNonnegBox s B = projLeOne '' projSparse s (projNonneg B) := by
  let Bpos := projNonneg B
  have himg_eq : projLeOne '' projSparse s Bpos = projSparseSymBox s Bpos := by
    rw [projSparseSymBox_eq_image_projSymBox]; refine Set.image_congr fun Z hZ ↦ ?_
    obtain ⟨Λs, _, rfl⟩ := (mem_projSparse_iff_exists_isTopAbsPattern s Bpos Z).mp hZ
    classical
    ext i j; by_cases h : (i, j) ∈ Λs
    · simp only [projLeOne_apply, projSymBox_apply, Matrix.of_apply, h, ↓reduceIte]
      rw [max_eq_right (by dsimp [Bpos]; linarith [le_max_left 0 (B i j)]), min_comm]
    · simp [projLeOne_apply, projSymBox_apply, h]
  have himg_props : ∀ Y ∈ projSparseSymBox s Bpos,
      Y ∈ sparseBall n m s ∩ nonnegUnitBox n m ∧ ∀ i j, B i j < 0 → Y i j = 0 := by
    intro Y hY; rw [← himg_eq] at hY; rcases hY with ⟨Z, hZ, rfl⟩
    obtain ⟨Λs, hΛs, rfl⟩ := (mem_projSparse_iff_exists_isTopAbsPattern s Bpos Z).mp hZ; classical
    have hsub : (projLeOne (Matrix.of fun i j ↦ if (i, j) ∈ Λs then Bpos i j else 0)).supportPattern
        ⊆ Λs := fun p hp ↦ by_contra fun hnot ↦ hp (by simp [projLeOne_apply, hnot])
    refine ⟨⟨(Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hΛs.1.le.trans (min_le_left _ _)),
      fun i j ↦ ⟨le_min zero_le_one (by dsimp; split_ifs <;> simp [Bpos]), min_le_left 1 _⟩⟩,
      fun i j hneg ↦ by simp [Bpos, max_eq_left hneg.le]⟩
  have hnorm_split (X : Matrix n m ℝ) : ‖X - B‖ ^ 2 = ‖X - Bpos‖ ^ 2 + ‖Bpos - B‖ ^ 2 +
      2 * ∑ p : n × m, (Bpos p.1 p.2 - B p.1 p.2) * X p.1 p.2 := by
    rw [frob_norm_sq_eq_sum_prod, frob_norm_sq_eq_sum_prod, frob_norm_sq_eq_sum_prod,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have horth : Bpos p.1 p.2 * (Bpos p.1 p.2 - B p.1 p.2) = 0 := by
      rcases le_or_gt 0 (B p.1 p.2) with hb | hb <;>
        [simp [Bpos, max_eq_right hb]; simp [Bpos, max_eq_left hb.le]]
    simp only [Matrix.sub_apply]; linear_combination -2 * horth
  have hcross_nn {X : Matrix n m ℝ} (hX : X ∈ nonnegUnitBox n m) :
      0 ≤ ∑ p : n × m, (Bpos p.1 p.2 - B p.1 p.2) * X p.1 p.2 := Finset.sum_nonneg fun p _ ↦
    mul_nonneg (sub_nonneg.mpr (le_max_right 0 (B p.1 p.2))) (hX p.1 p.2).1
  have hcross_zero {Y : Matrix n m ℝ} (hY0 : ∀ i j, B i j < 0 → Y i j = 0) :
      ∑ p : n × m, (Bpos p.1 p.2 - B p.1 p.2) * Y p.1 p.2 = 0 := Finset.sum_eq_zero fun p _ ↦
    (le_or_gt 0 (B p.1 p.2)).elim (fun hb ↦ by simp [Bpos, max_eq_right hb])
      fun hb ↦ by simp [hY0 p.1 p.2 hb]
  rw [himg_eq]; ext X; refine ⟨fun ⟨⟨hX_sp, hX_box⟩, hX_min⟩ ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨Y₀, hY₀⟩ := nonempty_projSparseSymBox s Bpos
    obtain ⟨hY₀_feas, hY₀_neg⟩ := himg_props Y₀ hY₀
    have hle1 : ‖X - B‖ ^ 2 ≤ ‖Y₀ - B‖ ^ 2 := hX_min Y₀ hY₀_feas
    rw [hnorm_split X, hnorm_split Y₀, hcross_zero hY₀_neg] at hle1
    have hle_Bpos : ‖X - Bpos‖ ^ 2 ≤ ‖Y₀ - Bpos‖ ^ 2 := by linarith [hcross_nn hX_box]
    exact ⟨⟨hX_sp, nonnegUnitBox_subset_symUnitBox n m hX_box⟩,
      fun W hW ↦ hle_Bpos.trans (hY₀.2 W hW)⟩
  · obtain ⟨hX_feas, hX_neg⟩ := himg_props X hX
    refine ⟨hX_feas, fun Y ⟨hY_sp, hY_box⟩ ↦ ?_⟩
    have hle_Bpos := hX.2 Y ⟨hY_sp, nonnegUnitBox_subset_symUnitBox n m hY_box⟩
    rw [hnorm_split X, hnorm_split Y, hcross_zero hX_neg]; linarith [hcross_nn hY_box]
end SparseNonnegBox

/-! #### `2 × 1` non-commutativity witness for `P_{≤ 1}`, `P_{Z_s}`, and `P_{≥ 0}` -/

section NoncommWitnessNonnegBox
/-- For `B = (3, -4)^T` and `s = 1`, `P_{≤ 1}(P_{Z_1}(P_{≥ 0}(B))) = {(1, 0)^T}`. -/
theorem image_projLeOne_projSparse_projNonneg_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    projLeOne '' projSparse 1 (projNonneg B) =
      {Matrix.of fun i _ ↦ if i = 0 then 1 else 0} := by
  intro B; rw [projSparse_one_eq_singleton (k := 0) fun i hi ↦ by fin_cases i <;> simp [B] at hi ⊢,
    Set.image_singleton]; congr 1; ext i j; fin_cases j; fin_cases i <;> simp [B]
/-- For `B = (3, -4)^T` and `s = 1`, `P_{≥ 0}(P_{Z_1}(P_{≤ 1}(B))) = {0}`. -/
theorem image_projNonneg_projSparse_projLeOne_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    projNonneg '' projSparse 1 (projLeOne B) = {0} := by
  intro B; rw [projSparse_one_eq_singleton (k := 1) fun i hi ↦ by
    fin_cases i <;> simp [B] at hi ⊢; norm_num, Set.image_singleton]
  congr 1; ext i j; fin_cases j; fin_cases i <;> simp [B]
/-- Squared Frobenius residual `‖(1, 0)^T - (3, -4)^T‖_F^2 = 20` for `P_{Z_1 ∩ W_{[0,1]}}(B)`. -/
theorem norm_sub_sq_projSparseNonnegBox_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    ‖Matrix.of (fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) - B‖ ^ 2 = 20 :=
  norm_sub_sq_projSparse_projSymBox_noncommWitness
/-- Squared Frobenius residual `‖0 - (3, -4)^T‖_F^2 = 25` for `P_{≥ 0}(P_{Z_1}(P_{≤ 1}(B)))`. -/
theorem norm_sub_sq_zero_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    ‖(0 : Matrix (Fin 2) (Fin 1) ℝ) - B‖ ^ 2 = 25 := by
  intro B; rw [fin_two_one_frob_norm_sq]; simp [B]; norm_num
/-- Non-commutativity: for `B = (3, -4)^T`, `P_{Z_1 ∩ W_{[0,1]}}(B) ≠ P_{≥ 0}(P_{Z_1}(P_{≤ 1}(B)))`.
-/
theorem projSparseNonnegBox_ne_image_projNonneg_noncommWitness :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 else -4
    projSparseNonnegBox 1 B ≠ projNonneg '' projSparse 1 (projLeOne B) := by
  intro B hEq; rw [projSparseNonnegBox_eq_image_projLeOne,
    image_projLeOne_projSparse_projNonneg_noncommWitness,
    image_projNonneg_projSparse_projLeOne_noncommWitness] at hEq
  have hmem : Matrix.of (fun i _ ↦ if i = 0 then (1 : ℝ) else 0) ∈
      ({0} : Set (Matrix (Fin 2) (Fin 1) ℝ)) := hEq ▸ Set.mem_singleton _
  simpa using congrFun (congrFun (Set.mem_singleton_iff.mp hmem) 0) 0
end NoncommWitnessNonnegBox
end Papers.arxiv_2002_04262
