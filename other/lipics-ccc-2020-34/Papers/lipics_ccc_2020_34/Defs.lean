module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import PaperLib.Optimization.GomoryCut.Disjunction
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import PaperLib.Optimization.IntegerProgramming.SplitBranchBound

/-!
# Shared Definitions for Branching Proofs and Cutting Planes

Core definitions from Daniel Dadush and Samarth Tiwari, "On the Complexity of Branching Proofs"
(LIPIcs CCC 2020), built on canonical `Mathlib` and `PaperLib` convex/polyhedral/IP carriers.
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

/-- Cast an integer vector in `ℤ^n` into `ℝ^n`. -/
@[expose] def intVec {n : ℕ} (a : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (a i : ℝ)

@[simp]
theorem intVec_apply {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : intVec a i = (a i : ℝ) := rfl

@[simp]
theorem intVec_zero (n : ℕ) : intVec (0 : Fin n → ℤ) = 0 := by
  ext i; simp

@[simp]
theorem intVec_neg {n : ℕ} (a : Fin n → ℤ) : intVec (-a) = -intVec a := by
  ext i; simp

@[simp]
theorem intVec_add {n : ℕ} (a b : Fin n → ℤ) : intVec (a + b) = intVec a + intVec b := by
  ext i; simp

@[simp]
theorem intVec_sub {n : ℕ} (a b : Fin n → ℤ) : intVec (a - b) = intVec a - intVec b := by
  ext i; simp

/-- Cast a rational vector in `ℚ^n` into `ℝ^n`. -/
@[expose] def ratVec {n : ℕ} (c : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (c i : ℝ)

@[simp]
theorem ratVec_apply {n : ℕ} (c : Fin n → ℚ) (i : Fin n) : ratVec c i = (c i : ℝ) := rfl

/-- Cast a rational matrix into a real matrix. -/
@[expose] def ratMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℝ :=
  A.map (Rat.cast : ℚ → ℝ)

@[simp]
theorem ratMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    ratMat A i j = (A i j : ℝ) := rfl

/-- The `ℓ₁` norm on `Fin n → ℝ`. -/
@[expose] def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, |x i|

theorem l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ∞` norm on `Fin n → ℝ`. -/
@[expose] def lInfNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun i ↦ |x i|
  else 0

theorem lInfNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ lInfNorm x := by
  unfold lInfNorm
  split_ifs with h
  · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |x i|) h.choose_spec)
  · exact le_rfl

theorem abs_le_lInfNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ lInfNorm x := by
  unfold lInfNorm
  split_ifs with h
  · exact Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
  · exact absurd ⟨i, Finset.mem_univ i⟩ h

theorem lInfNorm_le_iff {n : ℕ} {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    lInfNorm x ≤ c ↔ ∀ i : Fin n, |x i| ≤ c := by
  unfold lInfNorm
  split_ifs with h
  · simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  · constructor
    · intro _ i; exact absurd ⟨i, Finset.mem_univ i⟩ h
    · intro _; exact hc

/-- The `ℓ∞` norm of an integer vector in `ℤ^n`. -/
@[expose] def lInfNormInt {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (a i).natAbs

theorem natAbs_le_lInfNormInt {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    (a i).natAbs ≤ lInfNormInt a := by
  unfold lInfNormInt
  exact Finset.le_sup (f := fun j : Fin n ↦ (a j).natAbs) (Finset.mem_univ i)

theorem lInfNormInt_le_iff {n : ℕ} {a : Fin n → ℤ} {c : ℕ} :
    lInfNormInt a ≤ c ↔ ∀ i : Fin n, (a i).natAbs ≤ c := by
  unfold lInfNormInt
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

theorem lInfNorm_intVec {n : ℕ} (a : Fin n → ℤ) :
    lInfNorm (intVec a) = (lInfNormInt a : ℝ) := by
  apply le_antisymm
  · rw [lInfNorm_le_iff (Nat.cast_nonneg _)]
    intro i
    rw [intVec_apply, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast natAbs_le_lInfNormInt a i
  · by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' h fun i : Fin n ↦ (a i).natAbs
      have hsup : lInfNormInt a = (a i).natAbs := by
        unfold lInfNormInt
        rw [Finset.sup'_eq_sup] at hi
        exact hi
      rw [hsup]
      have habs := abs_le_lInfNorm (intVec a) i
      rw [intVec_apply, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at habs
      exact habs
    · have hzero : lInfNormInt a = 0 :=
        Nat.le_zero.mp (lInfNormInt_le_iff.mpr fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ h)
      rw [hzero, Nat.cast_zero]
      exact lInfNorm_nonneg _

/-- The `ℓ₁` ball `R • B₁ⁿ` of radius `R` in `ℝ^n`. -/
@[expose] def l1Ball {n : ℕ} (R : ℝ) : Set (Fin n → ℝ) := {x | l1Norm x ≤ R}

@[simp]
theorem mem_l1Ball_iff {n : ℕ} {R : ℝ} {x : Fin n → ℝ} : x ∈ l1Ball R ↔ l1Norm x ≤ R := Iff.rfl

/-- Definition 7: Closed halfspace `H_{a, b} = {x | a ⬝ᵥ x ≤ b}`. -/
@[expose] def halfspace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) := cutHalfspace a b

@[simp]
theorem mem_halfspace_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ halfspace a b ↔ a ⬝ᵥ x ≤ b := Iff.rfl

/-- Definition 7: Hyperplane `H^=_{a, b} = {x | a ⬝ᵥ x = b}`. -/
@[expose] def hyperplane {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) := cutHyperplane a b

@[simp]
theorem mem_hyperplane_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ hyperplane a b ↔ a ⬝ᵥ x = b := Iff.rfl

/-- Definition 8: Support function `h_K(a) = sup_{x ∈ K} a ⬝ᵥ x` on nonempty compact sets. -/
noncomputable def supportFun {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) : ℝ :=
  sSup ((fun x : Fin n → ℝ ↦ a ⬝ᵥ x) '' K)

theorem supportFun_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    supportFun K a = sSup ((fun x : Fin n → ℝ ↦ a ⬝ᵥ x) '' K) := by
  unfold supportFun; rfl

/-- Definition 8: Supporting hyperplane `H^=_K(a) = {x | a ⬝ᵥ x = h_K(a)}`. -/
noncomputable def supportingHyperplane {n : ℕ}
    (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  hyperplane a (supportFun K a)

theorem supportingHyperplane_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    supportingHyperplane K a = hyperplane a (supportFun K a) := by
  unfold supportingHyperplane; rfl

@[simp]
theorem mem_supportingHyperplane_iff {n : ℕ} {K : Set (Fin n → ℝ)} {a x : Fin n → ℝ} :
    x ∈ supportingHyperplane K a ↔ a ⬝ᵥ x = supportFun K a := by
  unfold supportingHyperplane; rfl

/-- Definition 8: Set of maximizers `F_K(a) = K ∩ H^=_K(a)`. -/
noncomputable def maximizingFace {n : ℕ}
    (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  K ∩ supportingHyperplane K a

theorem maximizingFace_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℝ) :
    maximizingFace K a = K ∩ supportingHyperplane K a := by
  unfold maximizingFace; rfl

@[simp]
theorem mem_maximizingFace_iff {n : ℕ} {K : Set (Fin n → ℝ)} {a x : Fin n → ℝ} :
    x ∈ maximizingFace K a ↔ x ∈ K ∧ a ⬝ᵥ x = supportFun K a := by
  unfold maximizingFace supportingHyperplane; rfl

/-- Definition 9: Bit-size `⟨r⟩ = 1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉` of `r = p / q ∈ ℚ`. -/
@[expose] def bitSizeRat (r : ℚ) : ℕ :=
  1 + Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1)

/-- Definition 9: Bit-size `⟨c⟩ = n + ∑ᵢ ⟨cᵢ⟩` of a rational vector `c ∈ ℚⁿ`. -/
@[expose] def bitSizeVec {n : ℕ} (c : Fin n → ℚ) : ℕ :=
  n + ∑ i : Fin n, bitSizeRat (c i)

/-- Definition 9: Bit-size `⟨A⟩ = mn + ∑ᵢⱼ ⟨Aᵢⱼ⟩` of a rational matrix `A ∈ ℚ^{m×n}`. -/
@[expose] def bitSizeMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  m * n + ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (A i j)

/-- Bit-size of an integer vector `a ∈ ℤⁿ` viewed over `ℚⁿ`. -/
@[expose] def bitSizeIntVec {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  bitSizeVec (fun i ↦ (a i : ℚ))

/-- Bit-size of an integer inequality `a · x ≤ b`. -/
@[expose] def bitSizeIneq {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : ℕ :=
  bitSizeIntVec a + bitSizeRat (b : ℚ)

/-- Sum of edge inequality bit-sizes in a branching tree. -/
@[expose] def edgeBitSizeSum {n : ℕ} : SplitBranchTree (Fin n) → ℕ
  | .leaf => 0
  | .branch a b left right =>
    bitSizeIneq a b + bitSizeIneq (-a) (-b - 1) + edgeBitSizeSum left + edgeBitSizeSum right

/-- Sum of internal node disjunction bit-sizes in a branching tree. -/
@[expose] def nodeBitSizeSum {n : ℕ} : SplitBranchTree (Fin n) → ℕ
  | .leaf => 0
  | .branch a b left right =>
    bitSizeIneq a b + nodeBitSizeSum left + nodeBitSizeSum right

/-- Definition 9 & 10: Bit-size `⟨T⟩` of an uncertified branching proof tree `T`. -/
@[expose] def bitSizeBranchingTree {n : ℕ} (T : SplitBranchTree (Fin n)) : ℕ :=
  T.nodeCount + (T.nodeCount - 1) + edgeBitSizeSum T + nodeBitSizeSum T

/-- Definition 10: `T` is a branching proof of integer infeasibility for `K ⊆ ℝⁿ` if every leaf
region in `T.leafRegions K` is empty. -/
def IsBranchingProof {n : ℕ} (T : SplitBranchTree (Fin n)) (K : Set (Fin n → ℝ)) : Prop :=
  ∀ Q ∈ T.leafRegions K, Q = ∅

theorem isBranchingProof_def {n : ℕ} (T : SplitBranchTree (Fin n)) (K : Set (Fin n → ℝ)) :
    IsBranchingProof T K = ∀ Q ∈ T.leafRegions K, Q = ∅ := by
  unfold IsBranchingProof; rfl

theorem isBranchingProof_iff {n : ℕ} {T : SplitBranchTree (Fin n)} {K : Set (Fin n → ℝ)} :
    IsBranchingProof T K ↔ ∀ Q ∈ T.leafRegions K, Q = ∅ := by
  unfold IsBranchingProof; rfl

/-- Mixed-integer branching proof of `K ∩ mixedIntPoints J = ∅`. -/
def IsMixedBranchingProof {n : ℕ} (T : SplitBranchTree (Fin n))
    (K : Set (Fin n → ℝ)) (J : Set (Fin n)) : Prop :=
  T.BranchingSupportedOn J ∧ IsBranchingProof T K

theorem isMixedBranchingProof_iff {n : ℕ} {T : SplitBranchTree (Fin n)}
    {K : Set (Fin n → ℝ)} {J : Set (Fin n)} :
    IsMixedBranchingProof T K J ↔ T.BranchingSupportedOn J ∧ IsBranchingProof T K := by
  unfold IsMixedBranchingProof; rfl

/-- Definition 11: Certified branching tree for a rational polyhedron with `r` constraints,
carrying Farkas multipliers `(λ₁, λ₂) ∈ ℚʳ × ℚᵈ` at each leaf of depth `d`. -/
inductive CertifiedBranchingTree (r n : ℕ) : ℕ → Type
  | leaf {d : ℕ} (lam1 : Fin r → ℚ) (lam2 : Fin d → ℚ) : CertifiedBranchingTree r n d
  | branch {d : ℕ} (a : Fin n → ℤ) (b : ℤ)
      (left right : CertifiedBranchingTree r n (d + 1)) : CertifiedBranchingTree r n d

/-- Underlying uncertified `SplitBranchTree` of a `CertifiedBranchingTree`. -/
@[expose] def CertifiedBranchingTree.toSplitTree {r n d : ℕ} :
    CertifiedBranchingTree r n d → SplitBranchTree (Fin n)
  | .leaf _ _ => .leaf
  | .branch a b left right => .branch a b left.toSplitTree right.toSplitTree

/-- Node count of a `CertifiedBranchingTree`. -/
@[expose] def CertifiedBranchingTree.nodeCount {r n d : ℕ} :
    CertifiedBranchingTree r n d → ℕ
  | .leaf _ _ => 1
  | .branch _ _ left right => 1 + left.nodeCount + right.nodeCount

/-- Sum of Farkas certificate bit-sizes at the leaves of a `CertifiedBranchingTree`. -/
@[expose] def CertifiedBranchingTree.certBitSizeSum {r n d : ℕ} :
    CertifiedBranchingTree r n d → ℕ
  | .leaf lam1 lam2 => bitSizeVec lam1 + bitSizeVec lam2
  | .branch _ _ left right => left.certBitSizeSum + right.certBitSizeSum

/-- Definition 11: Bit-size `⟨T⟩` of a certified branching proof tree. -/
@[expose] def bitSizeCertifiedTree {r n : ℕ} (T : CertifiedBranchingTree r n 0) : ℕ :=
  bitSizeBranchingTree T.toSplitTree + T.certBitSizeSum

/-- Recursive validity of Farkas certificates along root-to-leaf paths. -/
@[expose] def CertifiedBranchingTree.ValidFrom {r n : ℕ}
    (C : Matrix (Fin r) (Fin n) ℚ) (rhs : Fin r → ℚ) :
    {d : ℕ} → Matrix (Fin d) (Fin n) ℤ → (Fin d → ℤ) → CertifiedBranchingTree r n d → Prop
  | _, A, b, .leaf lam1 lam2 =>
    (∀ i, 0 ≤ lam1 i) ∧ (∀ j, 0 ≤ lam2 j) ∧
      ((ratMat C)ᵀ *ᵥ ratVec lam1 +
        (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ ratVec lam2 = 0) ∧
      ratVec lam1 ⬝ᵥ ratVec rhs + ratVec lam2 ⬝ᵥ intVec b < 0
  | _, A, b, .branch a cutB left right =>
    ValidFrom C rhs
      (Matrix.of (Fin.snoc (fun i ↦ A i) a)) (Fin.snoc b cutB) left ∧
    ValidFrom C rhs
      (Matrix.of (Fin.snoc (fun i ↦ A i) (-a))) (Fin.snoc b (-cutB - 1)) right

theorem CertifiedBranchingTree.validFrom_leaf {r n d : ℕ}
    (C : Matrix (Fin r) (Fin n) ℚ) (rhs : Fin r → ℚ)
    (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ)
    (lam1 : Fin r → ℚ) (lam2 : Fin d → ℚ) :
    (CertifiedBranchingTree.leaf lam1 lam2).ValidFrom C rhs A b ↔
      (∀ i, 0 ≤ lam1 i) ∧ (∀ j, 0 ≤ lam2 j) ∧
        ((ratMat C)ᵀ *ᵥ ratVec lam1 +
          (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ ratVec lam2 = 0) ∧
        ratVec lam1 ⬝ᵥ ratVec rhs + ratVec lam2 ⬝ᵥ intVec b < 0 := Iff.rfl

theorem CertifiedBranchingTree.validFrom_branch {r n d : ℕ}
    (C : Matrix (Fin r) (Fin n) ℚ) (rhs : Fin r → ℚ)
    (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ)
    (a : Fin n → ℤ) (cutB : ℤ)
    (left right : CertifiedBranchingTree r n (d + 1)) :
    (CertifiedBranchingTree.branch a cutB left right).ValidFrom C rhs A b ↔
      left.ValidFrom C rhs
        (Matrix.of (Fin.snoc (fun i ↦ A i) a)) (Fin.snoc b cutB) ∧
      right.ValidFrom C rhs
        (Matrix.of (Fin.snoc (fun i ↦ A i) (-a))) (Fin.snoc b (-cutB - 1)) := Iff.rfl

/-- Definition 11: Valid certified branching proof for `C x ≤ rhs`. -/
def IsCertifiedBranchingProof {r n : ℕ}
    (C : Matrix (Fin r) (Fin n) ℚ) (rhs : Fin r → ℚ)
    (T : CertifiedBranchingTree r n 0) : Prop :=
  T.ValidFrom C rhs ![] ![]

theorem isCertifiedBranchingProof_iff {r n : ℕ}
    {C : Matrix (Fin r) (Fin n) ℚ} {rhs : Fin r → ℚ}
    {T : CertifiedBranchingTree r n 0} :
    IsCertifiedBranchingProof C rhs T ↔ T.ValidFrom C rhs ![] ![] := by
  unfold IsCertifiedBranchingProof; rfl

/-- Definition 12: Enumerative branching tree. Leaves are either empty-region `.leaf` or
`.node` with empty integer interval `[l, u] ∩ ℤ = ∅`. -/
inductive EnumerativeBranchingTree (n : ℕ) : Type
  | leaf : EnumerativeBranchingTree n
  | node (a : Fin n → ℤ) (l u : ℚ)
      (children : ∀ b ∈ Finset.Icc ⌈l⌉ ⌊u⌋, EnumerativeBranchingTree n) :
      EnumerativeBranchingTree n

/-- Number of nodes `|T|` of an `EnumerativeBranchingTree`. -/
@[expose] def EnumerativeBranchingTree.nodeCount {n : ℕ} : EnumerativeBranchingTree n → ℕ
  | .leaf => 1
  | .node _ l u children =>
    1 + ∑ b : Finset.Icc ⌈l⌉ ⌊u⌋, (children b.1 b.2).nodeCount

/-- Definition 12: Validity of an enumerative branching proof for `K ⊆ ℝⁿ`. -/
@[expose] def IsEnumerativeBranchingProof {n : ℕ} :
    EnumerativeBranchingTree n → Set (Fin n → ℝ) → Prop
  | .leaf, K => K = ∅
  | .node a l u children, K =>
    (∀ x ∈ K, (l : ℝ) ≤ intVec a ⬝ᵥ x ∧ intVec a ⬝ᵥ x ≤ (u : ℝ)) ∧
    ∀ (b : ℤ) (hb : b ∈ Finset.Icc ⌈l⌉ ⌊u⌋),
      IsEnumerativeBranchingProof (children b hb) (K ∩ hyperplane (intVec a) (b : ℝ))

@[simp]
theorem isEnumerativeBranchingProof_leaf {n : ℕ} (K : Set (Fin n → ℝ)) :
    IsEnumerativeBranchingProof EnumerativeBranchingTree.leaf K ↔ K = ∅ := Iff.rfl

theorem isEnumerativeBranchingProof_node {n : ℕ} (a : Fin n → ℤ) (l u : ℚ)
    (children : ∀ b ∈ Finset.Icc ⌈l⌉ ⌊u⌋, EnumerativeBranchingTree n)
    (K : Set (Fin n → ℝ)) :
    IsEnumerativeBranchingProof (EnumerativeBranchingTree.node a l u children) K ↔
      (∀ x ∈ K, (l : ℝ) ≤ intVec a ⬝ᵥ x ∧ intVec a ⬝ᵥ x ≤ (u : ℝ)) ∧
      ∀ (b : ℤ) (hb : b ∈ Finset.Icc ⌈l⌉ ⌊u⌋),
        IsEnumerativeBranchingProof (children b hb) (K ∩ hyperplane (intVec a) (b : ℝ)) :=
  Iff.rfl

/-- Definition 15: `a' ∈ ℤⁿ` is a precision-`N` Diophantine approximation of `a ∈ ℝⁿ \ {0}`. -/
def IsDiophantineApprox {n : ℕ} (N : ℕ) (a : Fin n → ℝ) (a' : Fin n → ℤ) : Prop :=
  1 ≤ N ∧ a ≠ 0 ∧
  let l := lInfNormInt a'
  1 ≤ l ∧ l ≤ N ^ n ∧
  (∀ i : Fin n, a' i = round ((l : ℝ) * (a i / lInfNorm a))) ∧
  lInfNorm (fun i ↦ (l : ℝ) * (a i / lInfNorm a) - (a' i : ℝ)) < 1 / (N : ℝ)

theorem isDiophantineApprox_iff {n : ℕ} {N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ} :
    IsDiophantineApprox N a a' ↔
      1 ≤ N ∧ a ≠ 0 ∧ 1 ≤ lInfNormInt a' ∧ lInfNormInt a' ≤ N ^ n ∧
      (∀ i : Fin n, a' i = round ((lInfNormInt a' : ℝ) * (a i / lInfNorm a))) ∧
      lInfNorm (fun i ↦ (lInfNormInt a' : ℝ) * (a i / lInfNorm a) - (a' i : ℝ)) <
        1 / (N : ℝ) := by
  unfold IsDiophantineApprox; rfl

/-- Definition 16: Generalized Farkas certificate `λ ∈ ℝ₊ᵐ` of infeasibility of `K ∩ {Ax ≤ b}`. -/
def IsGenFarkasCert {m n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ ∑ i, lam i * ((A *ᵥ x) i - b i)

theorem isGenFarkasCert_iff {m n : ℕ} {K : Set (Fin n → ℝ)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b lam : Fin m → ℝ} :
    IsGenFarkasCert K A b lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ ∑ i, lam i * ((A *ᵥ x) i - b i) := by
  unfold IsGenFarkasCert; rfl

/-- Definition 19: Chvátal-Gomory halfspace `H_K^{cg}(a)` induced by `a ∈ ℤⁿ`. -/
noncomputable def cgHalfspace {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) : Set (Fin n → ℝ) :=
  let _ : Decidable (K = ∅) := Classical.propDecidable (K = ∅)
  if K = ∅ then ∅ else halfspace (intVec a) (⌊supportFun K (intVec a)⌋ : ℝ)

theorem cgHalfspace_empty {n : ℕ} (a : Fin n → ℤ) : cgHalfspace (∅ : Set (Fin n → ℝ)) a = ∅ := by
  unfold cgHalfspace; simp

theorem cgHalfspace_of_nonempty {n : ℕ} {K : Set (Fin n → ℝ)} (hK : K.Nonempty)
    (a : Fin n → ℤ) :
    cgHalfspace K a = halfspace (intVec a) (⌊supportFun K (intVec a)⌋ : ℝ) := by
  unfold cgHalfspace
  simp [hK.ne_empty]

/-- Definition 19: Applying a single CG cut `CG(K, a) = K ∩ H_K^{cg}(a)`. -/
noncomputable def cgCut {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) : Set (Fin n → ℝ) :=
  K ∩ cgHalfspace K a

theorem cgCut_def {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) :
    cgCut K a = K ∩ cgHalfspace K a := by
  unfold cgCut; rfl

@[simp]
theorem cgCut_empty {n : ℕ} (a : Fin n → ℤ) : cgCut (∅ : Set (Fin n → ℝ)) a = ∅ := by
  rw [cgCut_def, Set.empty_inter]

/-- Definition 19: Iteratively applying an ordered list of CG cuts `CG(K, L)`. -/
@[expose] noncomputable def cgCutList {n : ℕ} (K : Set (Fin n → ℝ)) :
    List (Fin n → ℤ) → Set (Fin n → ℝ)
  | [] => K
  | a :: rest => cgCutList (cgCut K a) rest

@[simp]
theorem cgCutList_nil {n : ℕ} (K : Set (Fin n → ℝ)) : cgCutList K [] = K := rfl

@[simp]
theorem cgCutList_cons {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ)
    (rest : List (Fin n → ℤ)) :
    cgCutList K (a :: rest) = cgCutList (cgCut K a) rest := rfl

/-- Auxiliary data for a substitution sequence (Definition 24). -/
@[ext]
structure SubstitutionSeq (n : ℕ) where
  /-- Replacement integer normal `a' ∈ ℤⁿ`. -/
  a' : Fin n → ℤ
  /-- Replacement integer right-hand side `b' ∈ ℤ`. -/
  b' : ℤ
  /-- Length `k` of the substitution sequence (`1 ≤ k ≤ n + 1`). -/
  k : ℕ
  /-- Sequence of approximating integer normals `a₁, …, aₖ ∈ ℤⁿ`. -/
  aSeq : Fin k → Fin n → ℤ
  /-- Sequence of approximating integer right-hand sides `b₁, …, bₖ ∈ ℤ`. -/
  bSeq : Fin k → ℤ
  /-- Non-increasing approximation error levels `γ₁, …, γₖ ∈ ℝ₊` with `γₖ = 0`. -/
  gamma : Fin k → ℝ

/-- Definition 24: Validity of a substitution sequence of `a · x ≤ b` of precision `R, N, M`. -/
def IsValidSubstitutionSeq {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (R N M : ℕ) (s : SubstitutionSeq n) : Prop :=
  1 ≤ s.k ∧ s.k ≤ n + 1 ∧
  lInfNormInt s.a' ≤ N ^ n * M ^ (n + 1) ∧
  s.b'.natAbs ≤ R * N ^ n * M ^ (n + 1) ∧
  (∀ i : Fin s.k, lInfNormInt (s.aSeq i) ≤ 11 * n * N ^ n) ∧
  (∀ i : Fin s.k, (s.bSeq i).natAbs ≤ R * lInfNormInt (s.aSeq i) + 1) ∧
  (∀ i : Fin s.k, 0 ≤ s.gamma i) ∧
  (∀ hk : 0 < s.k, s.gamma ⟨s.k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0) ∧
  (∀ l : Fin s.k, l.1 + 1 < s.k →
    ∀ x ∈ l1Ball (R : ℝ),
      intVec s.a' ⬝ᵥ x ≤ (s.b' : ℝ) →
      (∀ i : Fin s.k, i.1 < l.1 → intVec (s.aSeq i) ⬝ᵥ x = (s.bSeq i : ℝ)) →
      intVec (s.aSeq l) ⬝ᵥ x < (s.bSeq l : ℝ) + 1) ∧
  (∀ l : Fin s.k,
    ∀ x ∈ l1Ball (R : ℝ),
      intVec s.a' ⬝ᵥ x ≤ (s.b' : ℝ) →
      (∀ i : Fin s.k, i.1 < l.1 → intVec (s.aSeq i) ⬝ᵥ x = (s.bSeq i : ℝ)) →
      intVec a ⬝ᵥ x ≤ (b : ℝ) + s.gamma l) ∧
  (∀ l : Fin s.k, l.1 + 1 < s.k →
    ∀ x ∈ l1Ball (R : ℝ),
      intVec (s.aSeq l) ⬝ᵥ x ≤ (s.bSeq l : ℝ) - 1 →
      (∀ i : Fin s.k, i.1 < l.1 → intVec (s.aSeq i) ⬝ᵥ x = (s.bSeq i : ℝ)) →
      intVec a ⬝ᵥ x ≤ (b : ℝ) - (n : ℝ) * s.gamma l)

theorem isValidSubstitutionSeq_iff {n : ℕ} {a : Fin n → ℤ} {b : ℤ}
    {R N M : ℕ} {s : SubstitutionSeq n} :
    IsValidSubstitutionSeq a b R N M s ↔
      1 ≤ s.k ∧ s.k ≤ n + 1 ∧
      lInfNormInt s.a' ≤ N ^ n * M ^ (n + 1) ∧
      s.b'.natAbs ≤ R * N ^ n * M ^ (n + 1) ∧
      (∀ i : Fin s.k, lInfNormInt (s.aSeq i) ≤ 11 * n * N ^ n) ∧
      (∀ i : Fin s.k, (s.bSeq i).natAbs ≤ R * lInfNormInt (s.aSeq i) + 1) ∧
      (∀ i : Fin s.k, 0 ≤ s.gamma i) ∧
      (∀ hk : 0 < s.k, s.gamma ⟨s.k - 1, Nat.sub_lt hk Nat.one_pos⟩ = 0) ∧
      (∀ l : Fin s.k, l.1 + 1 < s.k →
        ∀ x ∈ l1Ball (R : ℝ),
          intVec s.a' ⬝ᵥ x ≤ (s.b' : ℝ) →
          (∀ i : Fin s.k, i.1 < l.1 → intVec (s.aSeq i) ⬝ᵥ x = (s.bSeq i : ℝ)) →
          intVec (s.aSeq l) ⬝ᵥ x < (s.bSeq l : ℝ) + 1) ∧
      (∀ l : Fin s.k,
        ∀ x ∈ l1Ball (R : ℝ),
          intVec s.a' ⬝ᵥ x ≤ (s.b' : ℝ) →
          (∀ i : Fin s.k, i.1 < l.1 → intVec (s.aSeq i) ⬝ᵥ x = (s.bSeq i : ℝ)) →
          intVec a ⬝ᵥ x ≤ (b : ℝ) + s.gamma l) ∧
      (∀ l : Fin s.k, l.1 + 1 < s.k →
        ∀ x ∈ l1Ball (R : ℝ),
          intVec (s.aSeq l) ⬝ᵥ x ≤ (s.bSeq l : ℝ) - 1 →
          (∀ i : Fin s.k, i.1 < l.1 → intVec (s.aSeq i) ⬝ᵥ x = (s.bSeq i : ℝ)) →
          intVec a ⬝ᵥ x ≤ (b : ℝ) - (n : ℝ) * s.gamma l) := by
  unfold IsValidSubstitutionSeq; rfl

/-- Theorem 5: The integer-critical SAT polytope `Pₙ ⊆ [0, 1]ⁿ`. -/
def pPolytope (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ S : Finset (Fin n),
      1 ≤ (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i))}

theorem mem_pPolytope_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ pPolytope n ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ S : Finset (Fin n),
        1 ≤ (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i)) := by
  unfold pPolytope; rfl

/-- Corollary 6: Extended formulation `Qₙ ⊆ [0, 1]^{2n}` of `Pₙ`. -/
def qPolytope (n : ℕ) : Set (Fin (n + n) → ℝ) :=
  {z | (∀ i : Fin (n + n), 0 ≤ z i ∧ z i ≤ 1) ∧
    (∑ i : Fin n, z (Fin.natAdd n i) ≤ (n : ℝ) / 2 - 1) ∧
    ∀ i : Fin n,
      (z (Fin.castAdd n i) - 1 / 2 ≤ z (Fin.natAdd n i)) ∧
      (-(z (Fin.castAdd n i) - 1 / 2) ≤ z (Fin.natAdd n i))}

theorem mem_qPolytope_iff {n : ℕ} {z : Fin (n + n) → ℝ} :
    z ∈ qPolytope n ↔
      (∀ i : Fin (n + n), 0 ≤ z i ∧ z i ≤ 1) ∧
      (∑ i : Fin n, z (Fin.natAdd n i) ≤ (n : ℝ) / 2 - 1) ∧
      ∀ i : Fin n,
        (z (Fin.castAdd n i) - 1 / 2 ≤ z (Fin.natAdd n i)) ∧
        (-(z (Fin.castAdd n i) - 1 / 2) ≤ z (Fin.natAdd n i)) := by
  unfold qPolytope; rfl

/-- Tseitin instance on a finite simple graph `G` with vertex parities `l : V → Bool`. -/
@[ext]
structure TseitinInstance (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying finite simple graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Vertex parity assignment `l : V → Bool`. -/
  parities : V → Bool
  /-- Odd total parity sum `∑_v l_v ≡ 1 (mod 2)`. -/
  odd_total : Odd (Finset.univ.filter fun v ↦ parities v = true).card

/-- Edges of `inst.graph` incident to vertex `v`. -/
@[expose] def incidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] (v : V) :
    Finset inst.graph.edgeSet :=
  (Finset.univ : Finset inst.graph.edgeSet).filter fun e ↦ v ∈ (e : Sym2 V)

/-- SAT-LP polytope of a Tseitin instance on variables indexed by `G.edgeSet`. -/
def tseitinPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    Set (inst.graph.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    ∀ (v : V) (S : Finset inst.graph.edgeSet), S ⊆ incidentEdges inst v →
      (S.card % 2 = if inst.parities v then 0 else 1) →
      1 ≤ (∑ e ∈ S, (1 - x e)) + (∑ e ∈ incidentEdges inst v \ S, x e)}

theorem mem_tseitinPolytope_iff {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj]
    {x : inst.graph.edgeSet → ℝ} :
    x ∈ tseitinPolytope inst ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      ∀ (v : V) (S : Finset inst.graph.edgeSet), S ⊆ incidentEdges inst v →
        (S.card % 2 = if inst.parities v then 0 else 1) →
        1 ≤ (∑ e ∈ S, (1 - x e)) + (∑ e ∈ incidentEdges inst v \ S, x e) := by
  unfold tseitinPolytope; rfl

end

end Papers.lipics_ccc_2020_34
