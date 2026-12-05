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

public import Papers.lipics_ccc_2020_34.Defs
import Papers.lipics_ccc_2020_34.DiophantineFarkas
import Papers.lipics_ccc_2020_34.CGLifting
import Papers.lipics_ccc_2020_34.SubstitutionSeq
import Papers.lipics_ccc_2020_34.LeafTrimming
import Papers.lipics_ccc_2020_34.LPBitSize
import Papers.lipics_ccc_2020_34.FarkasBitSize
import Mathlib.Tactic.Linarith

/-!
# Recompiling Branching Proofs with Bounded Coefficients and Farkas Certificates

Formalization of Theorem 1 (§3.3) and Corollary 2 (§3.4) from Daniel Dadush and Samarth Tiwari,
"On the Complexity of Branching Proofs" (LIPIcs CCC 2020): recompiling any branching proof for a
compact convex set `K ⊆ R • B₁ⁿ` to have edge coefficients at most `(10 n R)^((n + 2)^2)`, size
at most `O(n |T|)`, and bit-size `O(n^3 log₂(n R) |T|)`, and certifying rational-polytope proofs
with sparse Carathéodory Farkas certificates of total bit-size `O(n^6 L |T|)`.
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

/-- Every edge inequality `(aₑ, bₑ)` in `T` satisfies `‖aₑ‖_∞ ≤ B` and `|bₑ| ≤ B`. -/
@[expose] def TreeEdgeCoeffBound {n : ℕ} : SplitBranchTree (Fin n) → ℕ → Prop
  | .leaf, _ => True
  | .branch a b left right, B =>
    lInfNormInt a ≤ B ∧ b.natAbs ≤ B ∧ (-b - 1).natAbs ≤ B ∧
    TreeEdgeCoeffBound left B ∧ TreeEdgeCoeffBound right B

/-- Depth (maximum root-to-leaf path length) of a `SplitBranchTree`. -/
@[expose] def treeDepth {α : Type*} : SplitBranchTree α → ℕ
  | .leaf => 0
  | .branch _ _ left right => 1 + max (treeDepth left) (treeDepth right)

/-- Sparse bit-size of a rational vector `v`, counting only its nonzero support and entries. -/
@[expose] def sparseBitSizeVec {m : ℕ} (v : Fin m → ℚ) : ℕ :=
  let S := Finset.univ.filter fun i ↦ v i ≠ 0
  S.card + ∑ i ∈ S, bitSizeRat (v i)

/-- Sum of sparse Farkas certificate bit-sizes across all leaves of a `CertifiedBranchingTree`. -/
@[expose] def CertifiedBranchingTree.sparseCertBitSizeSum {r n d : ℕ} :
    CertifiedBranchingTree r n d → ℕ
  | .leaf lam1 lam2 => sparseBitSizeVec lam1 + sparseBitSizeVec lam2
  | .branch _ _ left right => left.sparseCertBitSizeSum + right.sparseCertBitSizeSum

/-- Bit-size `⟨T⟩` of a certified branching tree with sparse Farkas certificates at the leaves. -/
@[expose] def bitSizeCertifiedTreeSparse {r n : ℕ} (T : CertifiedBranchingTree r n 0) : ℕ :=
  bitSizeBranchingTree T.toSplitTree + T.sparseCertBitSizeSum

/-! ### Private Arithmetic & Tree Helpers -/

private lemma edgeBitSizeSum_leaf {n : ℕ} :
    edgeBitSizeSum (.leaf : SplitBranchTree (Fin n)) = 0 := rfl
private lemma edgeBitSizeSum_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l r : SplitBranchTree (Fin n)) : edgeBitSizeSum (.branch a b l r) =
    bitSizeIneq a b + bitSizeIneq (-a) (-b - 1) + edgeBitSizeSum l + edgeBitSizeSum r := rfl
private lemma nodeBitSizeSum_leaf {n : ℕ} :
    nodeBitSizeSum (.leaf : SplitBranchTree (Fin n)) = 0 := rfl
private lemma nodeBitSizeSum_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l r : SplitBranchTree (Fin n)) : nodeBitSizeSum (.branch a b l r) =
    bitSizeIneq a b + nodeBitSizeSum l + nodeBitSizeSum r := rfl
private lemma flip_a' {n : ℕ} (s : SubstitutionSeq n) : s.flip.a' = -s.a' := rfl
private lemma flip_b' {n : ℕ} (s : SubstitutionSeq n) : s.flip.b' = -s.b' - 1 := rfl

private lemma treeEdgeCoeffBound_mono {n : ℕ} {T : SplitBranchTree (Fin n)} {B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) (h : TreeEdgeCoeffBound T B₁) : TreeEdgeCoeffBound T B₂ := by
  induction T with
  | leaf => trivial
  | branch a b left right ihl ihr =>
    rcases h with ⟨ha, hb, hb', hl, hr⟩
    exact ⟨ha.trans hB, hb.trans hB, hb'.trans hB, ihl hl, ihr hr⟩

private lemma bitSizeBranchingTree_le_measure {n : ℕ} (T : SplitBranchTree (Fin n)) :
    bitSizeBranchingTree T ≤ 2 * T.nodeCount + edgeBitSizeSum T + nodeBitSizeSum T := by
  have hdef : bitSizeBranchingTree T =
      T.nodeCount + (T.nodeCount - 1) + edgeBitSizeSum T + nodeBitSizeSum T := rfl
  omega

private lemma nat_clog_two_pow_le (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  refine Nat.clog_le_of_le_pow ?_
  calc a ^ k ≤ (2 ^ Nat.clog 2 a) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) k
    _ = 2 ^ (k * Nat.clog 2 a) := by rw [← pow_mul, mul_comm]

private lemma nat_clog_two_succ_le (m : ℕ) (_hm : 1 ≤ m) :
    Nat.clog 2 (m + 1) ≤ Nat.clog 2 m + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have h2 : 1 ≤ 2 ^ Nat.clog 2 m := Nat.one_le_two_pow
  rw [pow_succ]
  omega

private lemma clog_ten_mul_le (m : ℕ) (_hm : 1 ≤ m) :
    Nat.clog 2 (10 * m) ≤ 5 * (Nat.log 2 m + 1) := by
  have h1 : 10 * m ≤ 2 ^ (Nat.log 2 m + 5) := by
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have hexp : Nat.log 2 m + 5 = (Nat.log 2 m + 1) + 4 := by omega
    rw [hexp, pow_add]
    have h16 : (2 ^ 4 : ℕ) = 16 := by decide
    rw [h16]
    nlinarith
  have h2 : Nat.clog 2 (10 * m) ≤ Nat.log 2 m + 5 := Nat.clog_le_of_le_pow h1
  omega

private lemma clog_ten_mul_ge_four (n R : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) :
    4 ≤ Nat.clog 2 (10 * n * R) := by
  have h1 : 8 < 10 * n * R := by nlinarith
  exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num; omega)

private lemma halfspacePolyhedron_snoc {d n : ℕ}
    (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ) (a : Fin n → ℤ) (c : ℤ) :
    ((Matrix.of (Fin.snoc (fun i ↦ A i) a)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec (Fin.snoc b c)) =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) ∩
        halfspace (intVec a) (c : ℝ) := by
  ext x
  simp only [Matrix.mem_halfspacePolyhedron_iff, Set.mem_inter_iff, mem_halfspace_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hx i.castSucc
      simpa [Matrix.mulVec, dotProduct, Fin.snoc_castSucc, intVec_apply] using hi
    · have hl := hx (Fin.last d)
      simpa [Matrix.mulVec, dotProduct, Fin.snoc_last, intVec_apply] using hl
  · rintro ⟨hxA, hxa⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Matrix.mulVec, dotProduct, Fin.snoc_last, intVec_apply] using hxa
    · simpa [Matrix.mulVec, dotProduct, Fin.snoc_castSucc, intVec_apply] using hxA j

private lemma splitLeft_halfspacePolyhedron {d n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ) (a : Fin n → ℤ) (c : ℤ) :
    splitLeft (K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b)) a c =
      K ∩ ((Matrix.of (Fin.snoc (fun i ↦ A i) a)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec (Fin.snoc b c)) := by
  rw [halfspacePolyhedron_snoc]
  ext x
  simp only [mem_splitLeft_iff, Set.mem_inter_iff, mem_halfspace_iff]
  have heq : (fun i ↦ (a i : ℝ)) = intVec a := rfl
  rw [heq]
  tauto

private lemma splitRight_halfspacePolyhedron {d n : ℕ} (K : Set (Fin n → ℝ))
    (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ) (a : Fin n → ℤ) (c : ℤ) :
    splitRight (K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b)) a c =
      K ∩ ((Matrix.of (Fin.snoc (fun i ↦ A i) (-a))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec (Fin.snoc b (-c - 1))) := by
  rw [halfspacePolyhedron_snoc]
  ext x
  simp only [mem_splitRight_iff, Set.mem_inter_iff, mem_halfspace_iff, intVec_neg,
    neg_dotProduct, Int.cast_sub, Int.cast_neg, Int.cast_one]
  have heq : (fun i ↦ (a i : ℝ)) = intVec a := rfl
  rw [heq]
  constructor
  · rintro ⟨⟨hxK, hxA⟩, hge⟩
    exact ⟨hxK, hxA, by linarith⟩
  · rintro ⟨hxK, hxA, hle⟩
    exact ⟨⟨hxK, hxA⟩, by linarith⟩

private lemma isBranchingProof_empty {n : ℕ} (T : SplitBranchTree (Fin n)) :
    IsBranchingProof T ∅ := by
  rw [isBranchingProof_iff]
  induction T with
  | leaf =>
    intro Q hQ
    simp only [SplitBranchTree.leafRegions_leaf, List.mem_singleton] at hQ
    exact hQ
  | branch a b left right ihl ihr =>
    intro Q hQ
    rw [SplitBranchTree.leafRegions_branch, List.mem_append] at hQ
    have hL : splitLeft (∅ : Set (Fin n → ℝ)) a b = ∅ := by
      ext x; simp [mem_splitLeft_iff]
    have hR : splitRight (∅ : Set (Fin n → ℝ)) a b = ∅ := by
      ext x; simp [mem_splitRight_iff]
    rcases hQ with hQ | hQ
    · rw [hL] at hQ; exact ihl Q hQ
    · rw [hR] at hQ; exact ihr Q hQ

/-! ### Leaf Subtree Simulation of CG Cut Sequences -/

private noncomputable def cgCutSubtree {n : ℕ} (Q : Set (Fin n → ℝ)) :
    List (Fin n → ℤ) → SplitBranchTree (Fin n)
  | [] => .leaf
  | v :: rest =>
    let _ : Decidable (Q = ∅) := Classical.propDecidable (Q = ∅)
    let c : ℤ := if Q = ∅ then 0 else ⌊supportFun Q (intVec v)⌋
    .branch v c (cgCutSubtree (cgCut Q v) rest) .leaf

private lemma cgCutSubtree_nodeCount {n : ℕ} (Q : Set (Fin n → ℝ)) (L : List (Fin n → ℤ)) :
    (cgCutSubtree Q L).nodeCount = 2 * L.length + 1 := by
  induction L generalizing Q with
  | nil => simp [cgCutSubtree]
  | cons v rest ih =>
    simp only [cgCutSubtree, SplitBranchTree.nodeCount_branch, SplitBranchTree.nodeCount_leaf,
      ih (cgCut Q v), List.length_cons]
    omega

private lemma cgCutSubtree_depth {n : ℕ} (Q : Set (Fin n → ℝ)) (L : List (Fin n → ℤ)) :
    treeDepth (cgCutSubtree Q L) ≤ L.length := by
  induction L generalizing Q with
  | nil => simp [cgCutSubtree, treeDepth]
  | cons v rest ih =>
    simp only [cgCutSubtree, treeDepth, List.length_cons]
    have := ih (cgCut Q v)
    omega

private lemma bddAbove_dotProduct_of_subset_l1Ball {n R : ℕ} {Q : Set (Fin n → ℝ)}
    (hQR : Q ⊆ l1Ball (R : ℝ)) (v : Fin n → ℤ) :
    BddAbove ((fun x : Fin n → ℝ ↦ intVec v ⬝ᵥ x) '' Q) := by
  refine ⟨(R : ℝ) * (lInfNormInt v : ℝ), ?_⟩
  rintro _ ⟨x, hxQ, rfl⟩
  have h1 := abs_dotProduct_le_lInfNorm_mul_l1Norm (intVec v) x
  rw [lInfNorm_intVec] at h1
  have h2 : (lInfNormInt v : ℝ) * l1Norm x ≤ (lInfNormInt v : ℝ) * (R : ℝ) :=
    mul_le_mul_of_nonneg_left (hQR hxQ) (Nat.cast_nonneg _)
  linarith [(abs_le.mp h1).2]

private lemma isBranchingProof_cgCutSubtree {n R : ℕ} {Q : Set (Fin n → ℝ)}
    (hQR : Q ⊆ l1Ball (R : ℝ)) (L : List (Fin n → ℤ)) (hEmpty : cgCutList Q L = ∅) :
    IsBranchingProof (cgCutSubtree Q L) Q := by
  rw [isBranchingProof_iff]
  induction L generalizing Q with
  | nil =>
    intro S hS
    simp only [cgCutSubtree, SplitBranchTree.leafRegions_leaf, List.mem_singleton] at hS
    rw [cgCutList_nil] at hEmpty
    exact hS.trans hEmpty
  | cons v rest ih =>
    intro S hS
    dsimp only [cgCutSubtree] at hS
    rw [SplitBranchTree.leafRegions_branch, SplitBranchTree.leafRegions_leaf,
      List.mem_append, List.mem_singleton] at hS
    set c : ℤ := @ite _ (Q = ∅) (Classical.propDecidable _) 0 ⌊supportFun Q (intVec v)⌋
    have heq : (fun i ↦ (v i : ℝ)) = intVec v := rfl
    have hL_eq : splitLeft Q v c = cgCut Q v := by
      by_cases hQe : Q = ∅
      · subst hQe; ext x; simp [mem_splitLeft_iff]
      · have hQne : Q.Nonempty := Set.nonempty_iff_ne_empty.mpr hQe
        have hc_eq : c = ⌊supportFun Q (intVec v)⌋ := by
          dsimp only [c]; split_ifs; rfl
        rw [hc_eq]
        ext x
        simp only [mem_splitLeft_iff, cgCut_def, Set.mem_inter_iff,
          cgHalfspace_of_nonempty hQne v, mem_halfspace_iff, heq]
    have hR_eq : splitRight Q v c = ∅ := by
      by_cases hQe : Q = ∅
      · subst hQe; ext x; simp [mem_splitRight_iff]
      · have hc_eq : c = ⌊supportFun Q (intVec v)⌋ := by
          dsimp only [c]; split_ifs; rfl
        rw [hc_eq]
        ext x
        simp only [mem_splitRight_iff, Set.mem_empty_iff_false, iff_false, not_and, heq]
        intro hxQ
        have hle : intVec v ⬝ᵥ x ≤ supportFun Q (intVec v) := by
          rw [supportFun_def]
          exact le_csSup (bddAbove_dotProduct_of_subset_l1Ball hQR v) ⟨x, hxQ, rfl⟩
        have hlt := Int.lt_floor_add_one (supportFun Q (intVec v))
        linarith
    rcases hS with hS | rfl
    · rw [hL_eq] at hS
      rw [cgCutList_cons] at hEmpty
      exact ih ((cgCut_subset Q v).trans hQR) hEmpty S hS
    · exact hR_eq

private lemma cgCutSubtree_coeff_and_bitSize {n R N : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) {Q : Set (Fin n → ℝ)} (hQR : Q ⊆ l1Ball (R : ℝ))
    (L : List (Fin n → ℤ)) (hL : ∀ v ∈ L, lInfNormInt v ≤ 11 * n * N ^ n) :
    TreeEdgeCoeffBound (cgCutSubtree Q L) (R * (11 * n * N ^ n) + 1) ∧
    edgeBitSizeSum (cgCutSubtree Q L) + nodeBitSizeSum (cgCutSubtree Q L) ≤
      L.length * (42 * n ^ 2 * Nat.clog 2 N) := by
  have hN10 : 10 ≤ N := by nlinarith
  have h11 : 11 * n ≤ N ^ 2 := by
    rw [hN, sq]
    nlinarith
  have hbound_le : R * (11 * n * N ^ n) + 1 ≤ N ^ (n + 4) := by
    have hRN : R ≤ N := by nlinarith
    have hNpow : 1 ≤ N ^ (n + 3) := Nat.one_le_pow _ _ (by omega)
    calc R * (11 * n * N ^ n) + 1
        ≤ N * (N ^ 2 * N ^ n) + 1 := by gcongr
      _ = N ^ (n + 3) + 1 := by ring
      _ ≤ N ^ (n + 3) + N ^ (n + 3) := by omega
      _ ≤ N * N ^ (n + 3) := by nlinarith
      _ = N ^ (n + 4) := by ring
  have hclog_sub : Nat.clog 2 (R * (11 * n * N ^ n) + 2) ≤ (n + 4) * Nat.clog 2 N + 1 := by
    have hpos : 1 ≤ R * (11 * n * N ^ n) + 1 := by omega
    calc Nat.clog 2 (R * (11 * n * N ^ n) + 2)
        ≤ Nat.clog 2 (R * (11 * n * N ^ n) + 1) + 1 := nat_clog_two_succ_le _ hpos
      _ ≤ Nat.clog 2 (N ^ (n + 4)) + 1 := by gcongr
      _ ≤ (n + 4) * Nat.clog 2 N + 1 :=
          Nat.add_le_add_right (nat_clog_two_pow_le N (n + 4)) 1
  have hℓ : 4 ≤ Nat.clog 2 N := by rw [hN]; exact clog_ten_mul_ge_four n R hn hR
  have hclog_6 : Nat.clog 2 (R * (11 * n * N ^ n) + 2) ≤ 6 * n * Nat.clog 2 N := by
    nlinarith
  induction L generalizing Q with
  | nil =>
    refine ⟨trivial, ?_⟩
    change edgeBitSizeSum .leaf + nodeBitSizeSum .leaf ≤ 0 * (42 * n ^ 2 * Nat.clog 2 N)
    rw [edgeBitSizeSum_leaf, nodeBitSizeSum_leaf]
    omega
  | cons v rest ih =>
    have hv : lInfNormInt v ≤ 11 * n * N ^ n := hL v (by simp)
    have hrest : ∀ w ∈ rest, lInfNormInt w ≤ 11 * n * N ^ n :=
      fun w hw ↦ hL w (by simp [hw])
    obtain ⟨ihB, ihS⟩ := ih ((cgCut_subset Q v).trans hQR) hrest
    set c : ℤ := @ite _ (Q = ∅) (Classical.propDecidable _) 0 ⌊supportFun Q (intVec v)⌋
    have hc_natAbs : c.natAbs ≤ R * lInfNormInt v := by
      by_cases hQe : Q = ∅
      · have hc0 : c = 0 := by dsimp only [c]; split_ifs; rfl
        rw [hc0]; simp
      · have hQne : Q.Nonempty := Set.nonempty_iff_ne_empty.mpr hQe
        have hc_eq : c = ⌊supportFun Q (intVec v)⌋ := by
          dsimp only [c]; split_ifs; rfl
        rw [hc_eq]
        obtain ⟨x₀, hx₀⟩ := hQne
        have hbound_x : ∀ x ∈ Q,
            -((R * lInfNormInt v : ℕ) : ℝ) ≤ intVec v ⬝ᵥ x ∧
              intVec v ⬝ᵥ x ≤ ((R * lInfNormInt v : ℕ) : ℝ) := by
          intro x hx
          have h1 := abs_dotProduct_le_lInfNorm_mul_l1Norm (intVec v) x
          rw [lInfNorm_intVec] at h1
          have h2 : (lInfNormInt v : ℝ) * l1Norm x ≤ (lInfNormInt v : ℝ) * (R : ℝ) :=
            mul_le_mul_of_nonneg_left (hQR hx) (Nat.cast_nonneg _)
          push_cast
          exact abs_le.mp (by linarith)
        have hsup_lo : ((-(R * lInfNormInt v : ℤ) : ℤ) : ℝ) ≤ supportFun Q (intVec v) := by
          have hlo0 : -((R * lInfNormInt v : ℕ) : ℝ) ≤
              sSup ((fun x : Fin n → ℝ ↦ intVec v ⬝ᵥ x) '' Q) :=
            le_trans (hbound_x x₀ hx₀).1
              (le_csSup (bddAbove_dotProduct_of_subset_l1Ball hQR v) ⟨x₀, hx₀, rfl⟩)
          rw [supportFun_def]
          simpa using hlo0
        have hsup_hi : supportFun Q (intVec v) ≤ ((R * lInfNormInt v : ℤ) : ℝ) := by
          have hhi0 : sSup ((fun x : Fin n → ℝ ↦ intVec v ⬝ᵥ x) '' Q) ≤
              ((R * lInfNormInt v : ℕ) : ℝ) :=
            csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) (by
              rintro _ ⟨x, hx, rfl⟩; exact (hbound_x x hx).2)
          rw [supportFun_def]
          simpa using hhi0
        have hfl_lo : -(R * lInfNormInt v : ℤ) ≤ ⌊supportFun Q (intVec v)⌋ :=
          Int.le_floor.mpr hsup_lo
        have hfl_hi : ⌊supportFun Q (intVec v)⌋ ≤ (R * lInfNormInt v : ℤ) := by
          have h1 : (⌊supportFun Q (intVec v)⌋ : ℝ) ≤ ((R * lInfNormInt v : ℤ) : ℝ) :=
            (Int.floor_le _).trans hsup_hi
          exact_mod_cast h1
        omega
    have hv_le : lInfNormInt v ≤ R * (11 * n * N ^ n) + 1 := by
      have : lInfNormInt v ≤ R * lInfNormInt v := Nat.le_mul_of_pos_left _ hR
      nlinarith
    have hc_le : c.natAbs ≤ R * (11 * n * N ^ n) + 1 := by
      calc c.natAbs ≤ R * lInfNormInt v := hc_natAbs
        _ ≤ R * (11 * n * N ^ n) := Nat.mul_le_mul_left R hv
        _ ≤ R * (11 * n * N ^ n) + 1 := Nat.le_succ _
    have hc_neg_le : (-c - 1).natAbs ≤ R * (11 * n * N ^ n) + 1 := by
      have : (-c - 1).natAbs ≤ c.natAbs + 1 := by omega
      calc (-c - 1).natAbs ≤ c.natAbs + 1 := this
        _ ≤ R * lInfNormInt v + 1 := Nat.add_le_add_right hc_natAbs 1
        _ ≤ R * (11 * n * N ^ n) + 1 := by nlinarith
    refine ⟨⟨hv_le, hc_le, hc_neg_le, ihB, trivial⟩, ?_⟩
    have hbit_v : bitSizeIntVec v ≤ 7 * n ^ 2 * Nat.clog 2 N := by
      have hv_bound : lInfNormInt v ≤ R * (11 * n * N ^ n) + 1 := hv_le
      have h1 := bitSizeIntVec_le_of_lInfNormInt_le hv_bound
      have _h2 : Nat.clog 2 (R * (11 * n * N ^ n) + 1 + 1) ≤ 6 * n * Nat.clog 2 N := hclog_6
      calc bitSizeIntVec v ≤ n * (3 + Nat.clog 2 (R * (11 * n * N ^ n) + 1 + 1)) := h1
        _ ≤ n * (3 + 6 * n * Nat.clog 2 N) := by gcongr
        _ ≤ 7 * n ^ 2 * Nat.clog 2 N := by nlinarith
    have hbit_c : bitSizeRat (c : ℚ) ≤ 7 * n * Nat.clog 2 N := by
      have h1 := bitSizeInt_le c
      have h2 := Nat.clog_mono_right 2 (Nat.succ_le_succ hc_le)
      simp only [Nat.succ_eq_add_one] at h2
      nlinarith
    have hbit_negc : bitSizeRat ((-c - 1 : ℤ) : ℚ) ≤ 7 * n * Nat.clog 2 N := by
      have h1 := bitSizeInt_le (-c - 1)
      have h2 := Nat.clog_mono_right 2 (Nat.succ_le_succ hc_neg_le)
      simp only [Nat.succ_eq_add_one] at h2
      nlinarith
    have hbit_negv : bitSizeIntVec (-v) ≤ 7 * n ^ 2 * Nat.clog 2 N := by
      have hneg_norm : lInfNormInt (-v) = lInfNormInt v := lInfNormInt_neg v
      have h1 := bitSizeIntVec_le_of_lInfNormInt_le (hneg_norm ▸ hv_le)
      nlinarith
    have hstep : 2 * bitSizeIneq v c + bitSizeIneq (-v) (-c - 1) ≤ 42 * n ^ 2 * Nat.clog 2 N := by
      have hbi₁ : bitSizeIneq v c = bitSizeIntVec v + bitSizeRat (c : ℚ) := rfl
      have hbi₂ : bitSizeIneq (-v) (-c - 1) = bitSizeIntVec (-v) + bitSizeRat ((-c - 1 : ℤ) : ℚ) :=
        rfl
      have hn_le : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
      have hmul : 3 * (7 * n * Nat.clog 2 N) ≤ 21 * n ^ 2 * Nat.clog 2 N := by nlinarith
      linarith
    dsimp only [cgCutSubtree]
    rw [edgeBitSizeSum_branch, nodeBitSizeSum_branch, edgeBitSizeSum_leaf, nodeBitSizeSum_leaf,
      List.length_cons]
    simp only [add_zero]
    linarith

/-! ### Theorem 1: Recompiling Branching Proofs with Bounded Coefficients -/

private lemma recompile_aux {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKR : K ⊆ l1Ball (R : ℝ)) :
    ∀ (T : SplitBranchTree (Fin n)) (d : ℕ) (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ)
      (s : Fin d → SubstitutionSeq n),
      (∀ i : Fin d,
        IsValidSubstitutionSeq (A i) (b i) R (10 * n * R) ((10 * n * R) ^ (n + 2)) (s i)) →
      IsBranchingProof T (K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b)) →
      ∃ T' : SplitBranchTree (Fin n),
        IsBranchingProof T'
          (K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
            (fun j ↦ ((s j).b' : ℝ))) ∧
        T'.nodeCount ≤ (4 * n + 5) * T.nodeCount ∧
        treeDepth T' ≤ treeDepth T + 2 * (n + 1) ∧
        TreeEdgeCoeffBound T' ((10 * n * R) ^ ((n + 2) ^ 2)) ∧
        2 * T'.nodeCount + edgeBitSizeSum T' + nodeBitSizeSum T' ≤
          190 * n ^ 3 * Nat.clog 2 (10 * n * R) * T.nodeCount := by
  set N := 10 * n * R
  set M := N ^ (n + 2)
  set B := N ^ ((n + 2) ^ 2)
  have hN10 : 10 ≤ N := by dsimp [N]; nlinarith
  have hℓ : 4 ≤ Nat.clog 2 N := clog_ten_mul_ge_four n R hn hR
  have hB_exp : R * N ^ n * M ^ (n + 1) + 2 ≤ B := by
    have hRN : R ≤ N := by dsimp [N]; nlinarith
    have hpow_eq : N * N ^ n * (N ^ (n + 2)) ^ (n + 1) = N ^ (n ^ 2 + 4 * n + 3) := by
      rw [← pow_mul]
      have : 1 + n + (n + 2) * (n + 1) = n ^ 2 + 4 * n + 3 := by ring
      calc N * N ^ n * N ^ ((n + 2) * (n + 1))
          = N ^ 1 * N ^ n * N ^ ((n + 2) * (n + 1)) := by ring
        _ = N ^ (1 + n + (n + 2) * (n + 1)) := by rw [← pow_add, ← pow_add]
        _ = N ^ (n ^ 2 + 4 * n + 3) := by rw [this]
    have hpow_le : N ^ (n ^ 2 + 4 * n + 3) + 2 ≤ N ^ (n ^ 2 + 4 * n + 4) := by
      have h1 : 2 ≤ N ^ (n ^ 2 + 4 * n + 3) :=
        calc 2 ≤ 10 := by omega
          _ ≤ N := hN10
          _ = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ (n ^ 2 + 4 * n + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : N ^ (n ^ 2 + 4 * n + 4) = N * N ^ (n ^ 2 + 4 * n + 3) := by
        rw [← pow_succ']
      nlinarith
    have hB_eq : B = N ^ (n ^ 2 + 4 * n + 4) := by
      dsimp [B]
      congr 1
      ring
    calc R * N ^ n * M ^ (n + 1) + 2
        ≤ N * N ^ n * (N ^ (n + 2)) ^ (n + 1) + 2 := by gcongr
      _ = N ^ (n ^ 2 + 4 * n + 3) + 2 := by rw [hpow_eq]
      _ ≤ N ^ (n ^ 2 + 4 * n + 4) := hpow_le
      _ = B := hB_eq.symm
  have hsub_le_B : R * (11 * n * N ^ n) + 1 ≤ B := by
    have h11 : 11 * n ≤ N ^ 2 := by
      have h10n : 10 * n ≤ N := by dsimp [N]; exact Nat.le_mul_of_pos_right _ hR
      rw [sq]
      nlinarith
    have hRN : R ≤ N := by dsimp [N]; nlinarith
    have hpow1 : 1 ≤ N ^ (n + 3) := Nat.one_le_pow _ _ (by omega)
    have hexp : n + 4 ≤ (n + 2) ^ 2 := by nlinarith
    calc R * (11 * n * N ^ n) + 1
        ≤ N * (N ^ 2 * N ^ n) + 1 := by gcongr
      _ = N ^ (n + 3) + 1 := by ring
      _ ≤ N * N ^ (n + 3) := by nlinarith
      _ = N ^ (n + 4) := by ring
      _ ≤ N ^ ((n + 2) ^ 2) := Nat.pow_le_pow_right (by omega) hexp
  have hclog_B : Nat.clog 2 (B + 1) ≤ 9 * n ^ 2 * Nat.clog 2 N + 1 := by
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hexp9 : (n + 2) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
    calc Nat.clog 2 (B + 1)
        ≤ Nat.clog 2 B + 1 := nat_clog_two_succ_le B hB_pos
      _ ≤ (n + 2) ^ 2 * Nat.clog 2 N + 1 := Nat.add_le_add_right (nat_clog_two_pow_le _ _) 1
      _ ≤ 9 * n ^ 2 * Nat.clog 2 N + 1 := by gcongr
  intro T
  induction T with
  | leaf =>
    intro d A b s hs hT
    rw [isBranchingProof_iff] at hT
    have hEmpty : K ∩ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) = ∅ :=
      hT _ (by simp)
    obtain ⟨L, hL_len, hL_empty, hL_mem⟩ :=
      exists_cgCutList_of_substitutionSeqs hKc hKconv hKR A b hEmpty s hs
    let P' : Set (Fin n → ℝ) :=
      K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun j ↦ ((s j).b' : ℝ))
    have hP'_sub : P' ⊆ l1Ball (R : ℝ) := Set.inter_subset_left.trans hKR
    have hL_norm : ∀ v ∈ L, lInfNormInt v ≤ 11 * n * N ^ n := by
      intro v hv
      obtain ⟨j, p, _, rfl | rfl⟩ := hL_mem v hv
      · exact (isValidSubstitutionSeq_iff.mp (hs j)).2.2.2.2.1 p
      · rw [lInfNormInt_neg]
        exact (isValidSubstitutionSeq_iff.mp (hs j)).2.2.2.2.1 p
    obtain ⟨hB_sub, hS_sub⟩ := cgCutSubtree_coeff_and_bitSize hn hR rfl hP'_sub L hL_norm
    refine ⟨cgCutSubtree P' L, isBranchingProof_cgCutSubtree hP'_sub L hL_empty,
      ?_, ?_, treeEdgeCoeffBound_mono hsub_le_B hB_sub, ?_⟩
    · rw [cgCutSubtree_nodeCount, SplitBranchTree.nodeCount_leaf]
      omega
    · rw [treeDepth]
      exact (cgCutSubtree_depth P' L).trans (by omega)
    · rw [cgCutSubtree_nodeCount, SplitBranchTree.nodeCount_leaf, mul_one]
      have hn_le : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
      have hn2_le : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
      have hn3_le : n ≤ n ^ 3 := hn_le.trans hn2_le
      have hn_clog : n ≤ n ^ 3 * Nat.clog 2 N :=
        (Nat.le_mul_of_pos_right n (by omega : 0 < Nat.clog 2 N)).trans
          (Nat.mul_le_mul_right _ hn3_le)
      have hL1 : L.length ≤ 4 * n := by omega
      have hS_sub' : edgeBitSizeSum (cgCutSubtree P' L) + nodeBitSizeSum (cgCutSubtree P' L) ≤
          4 * n * (42 * n ^ 2 * Nat.clog 2 N) := by
        have hmul : L.length * (42 * n ^ 2 * Nat.clog 2 N) ≤
            4 * n * (42 * n ^ 2 * Nat.clog 2 N) := Nat.mul_le_mul_right _ hL1
        change edgeBitSizeSum (cgCutSubtree P' L) + nodeBitSizeSum (cgCutSubtree P' L) ≤
          L.length * (42 * n ^ 2 * Nat.clog 2 N) at hS_sub
        exact hS_sub.trans hmul
      linarith
  | branch a bCut left right ihl ihr =>
    intro d A b s hs hT
    rw [isBranchingProof_iff, SplitBranchTree.leafRegions_branch] at hT
    have hT_left : IsBranchingProof left
        (K ∩ ((Matrix.of (Fin.snoc (fun i ↦ A i) a)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (intVec (Fin.snoc b bCut))) := by
      rw [isBranchingProof_iff, ← splitLeft_halfspacePolyhedron]
      exact fun Q hQ ↦ hT Q (List.mem_append.mpr (Or.inl hQ))
    have hT_right : IsBranchingProof right
        (K ∩ ((Matrix.of (Fin.snoc (fun i ↦ A i) (-a))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (intVec (Fin.snoc b (-bCut - 1)))) := by
      rw [isBranchingProof_iff, ← splitRight_halfspacePolyhedron]
      exact fun Q hQ ↦ hT Q (List.mem_append.mpr (Or.inr hQ))
    obtain ⟨s₀, hs₀_left, hs₀_right⟩ := longToShort_valid hn hR rfl rfl a bCut
    let sL : Fin (d + 1) → SubstitutionSeq n := Fin.snoc s s₀
    let sR : Fin (d + 1) → SubstitutionSeq n := Fin.snoc s s₀.flip
    have hsL : ∀ i : Fin (d + 1),
        IsValidSubstitutionSeq (Matrix.of (Fin.snoc (fun j ↦ A j) a) i)
          ((Fin.snoc (α := fun _ ↦ ℤ) b bCut) i) R N M (sL i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hrow : Matrix.of (Fin.snoc (fun j ↦ A j) a) (Fin.last d) = a := by
          ext k; simp
        rw [hrow]
        simpa [sL] using hs₀_left
      · have hrow : Matrix.of (Fin.snoc (fun j ↦ A j) a) j.castSucc = A j := by
          ext k; simp
        rw [hrow]
        simpa [sL] using hs j
    have hsR : ∀ i : Fin (d + 1),
        IsValidSubstitutionSeq (Matrix.of (Fin.snoc (fun j ↦ A j) (-a)) i)
          ((Fin.snoc (α := fun _ ↦ ℤ) b (-bCut - 1)) i) R N M (sR i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hrow : Matrix.of (Fin.snoc (fun j ↦ A j) (-a)) (Fin.last d) = -a := by
          ext k; simp
        rw [hrow]
        simpa [sR] using hs₀_right
      · have hrow : Matrix.of (Fin.snoc (fun j ↦ A j) (-a)) j.castSucc = A j := by
          ext k; simp
        rw [hrow]
        simpa [sR] using hs j
    obtain ⟨T'L, hT'L_proof, hT'L_nodes, hT'L_depth, hT'L_bound, hT'L_bits⟩ :=
      ihl (d + 1) _ _ sL hsL hT_left
    obtain ⟨T'R, hT'R_proof, hT'R_nodes, hT'R_depth, hT'R_bound, hT'R_bits⟩ :=
      ihr (d + 1) _ _ sR hsR hT_right
    have hL_poly_eq :
        K ∩ (Matrix.of (fun j ↦ (sL j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun j ↦ ((sL j).b' : ℝ)) =
        splitLeft
          (K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
            (fun j ↦ ((s j).b' : ℝ)))
          s₀.a' s₀.b' := by
      ext x
      simp only [Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff, mem_splitLeft_iff]
      constructor
      · rintro ⟨hxK, hxM⟩
        refine ⟨⟨hxK, fun j ↦ ?_⟩, ?_⟩
        · simpa [Matrix.mulVec, dotProduct, sL, Fin.snoc_castSucc] using hxM j.castSucc
        · simpa [Matrix.mulVec, dotProduct, sL, Fin.snoc_last, intVec_apply] using
            hxM (Fin.last d)
      · rintro ⟨⟨hxK, hxM⟩, hxs⟩
        refine ⟨hxK, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
        · simpa [Matrix.mulVec, dotProduct, sL, Fin.snoc_last, intVec_apply] using hxs
        · simpa [Matrix.mulVec, dotProduct, sL, Fin.snoc_castSucc] using hxM j
    have hR_poly_eq :
        K ∩ (Matrix.of (fun j ↦ (sR j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun j ↦ ((sR j).b' : ℝ)) =
        splitRight
          (K ∩ (Matrix.of (fun j ↦ (s j).a') |>.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
            (fun j ↦ ((s j).b' : ℝ)))
          s₀.a' s₀.b' := by
      ext x
      simp only [Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff, mem_splitRight_iff]
      constructor
      · rintro ⟨hxK, hxM⟩
        refine ⟨⟨hxK, fun j ↦ ?_⟩, ?_⟩
        · simpa [Matrix.mulVec, dotProduct, sR, Fin.snoc_castSucc] using hxM j.castSucc
        · have hl := hxM (Fin.last d)
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.map_apply, sR,
            Fin.snoc_last, flip_a', flip_b', Pi.neg_apply, Int.cast_neg, Int.cast_sub,
            Int.cast_one, neg_mul, Finset.sum_neg_distrib] at hl ⊢
          linarith
      · rintro ⟨⟨hxK, hxM⟩, hxs⟩
        refine ⟨hxK, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
        · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.map_apply, sR,
            Fin.snoc_last, flip_a', flip_b', Pi.neg_apply, Int.cast_neg, Int.cast_sub,
            Int.cast_one, neg_mul, Finset.sum_neg_distrib]
          simp only [dotProduct] at hxs
          linarith
        · simpa [Matrix.mulVec, dotProduct, sR, Fin.snoc_castSucc] using hxM j
    rw [hL_poly_eq] at hT'L_proof
    rw [hR_poly_eq] at hT'R_proof
    have ha'_le : lInfNormInt s₀.a' ≤ N ^ n * M ^ (n + 1) :=
      (isValidSubstitutionSeq_iff.mp hs₀_left).2.2.1
    have hb'_le : s₀.b'.natAbs ≤ R * N ^ n * M ^ (n + 1) :=
      (isValidSubstitutionSeq_iff.mp hs₀_left).2.2.2.1
    have ha'_B : lInfNormInt s₀.a' ≤ B := by
      have hle : N ^ n * M ^ (n + 1) ≤ R * N ^ n * M ^ (n + 1) + 2 :=
        (Nat.le_mul_of_pos_left _ hR).trans_eq (by ring) |>.trans (Nat.le_add_right _ 2)
      exact ha'_le.trans (hle.trans hB_exp)
    have hb'_B : s₀.b'.natAbs ≤ B := (hb'_le.trans (Nat.le_add_right _ 2)).trans hB_exp
    have hb'_neg_B : (-s₀.b' - 1).natAbs ≤ B := by
      have h1 : (-s₀.b' - 1).natAbs ≤ s₀.b'.natAbs + 1 := by
        simpa using Int.natAbs_sub_le (-s₀.b') 1
      exact (h1.trans ((Nat.add_le_add_right hb'_le 1).trans (Nat.le_succ _))).trans hB_exp
    let T' : SplitBranchTree (Fin n) := .branch s₀.a' s₀.b' T'L T'R
    refine ⟨T', ?_, ?_, ?_, ⟨ha'_B, hb'_B, hb'_neg_B, hT'L_bound, hT'R_bound⟩, ?_⟩
    · rw [isBranchingProof_iff, SplitBranchTree.leafRegions_branch]
      intro Q hQ
      rcases List.mem_append.mp hQ with hQ | hQ
      · exact (isBranchingProof_iff.mp hT'L_proof) Q hQ
      · exact (isBranchingProof_iff.mp hT'R_proof) Q hQ
    · simp only [T', SplitBranchTree.nodeCount_branch]
      have _h1 : 1 ≤ 4 * n + 5 := by omega
      nlinarith
    · simp only [T', treeDepth]
      omega
    · have hn2 : n ≤ n ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) n
      have hn23 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
      have h4n_le : 4 * n ≤ n ^ 3 * Nat.clog 2 N := by
        have := Nat.mul_le_mul hn2 hℓ; linarith
      have hbit_intVec : ∀ v : Fin n → ℤ, lInfNormInt v ≤ B →
          bitSizeIntVec v ≤ 10 * n ^ 3 * Nat.clog 2 N := by
        intro v hv
        calc bitSizeIntVec v ≤ n * (3 + Nat.clog 2 (B + 1)) := bitSizeIntVec_le_of_lInfNormInt_le hv
          _ ≤ n * (3 + (9 * n ^ 2 * Nat.clog 2 N + 1)) := Nat.mul_le_mul_left n (by omega)
          _ = 4 * n + 9 * n ^ 3 * Nat.clog 2 N := by ring
          _ ≤ 10 * n ^ 3 * Nat.clog 2 N := by linarith
      have hbit_int : ∀ z : ℤ, z.natAbs ≤ B → bitSizeRat (z : ℚ) ≤ 10 * n ^ 3 * Nat.clog 2 N := by
        intro z hz
        have h1 := bitSizeInt_le z
        have h2 : Nat.clog 2 (z.natAbs + 1) ≤ 9 * n ^ 2 * Nat.clog 2 N + 1 :=
          (Nat.clog_mono_right 2 (Nat.succ_le_succ hz)).trans hclog_B
        have h4 : 10 * n ^ 2 * Nat.clog 2 N ≤ 10 * n ^ 3 * Nat.clog 2 N :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hn23)
        linarith
      have hbit_a' := hbit_intVec s₀.a' ha'_B
      have hbit_nega' := hbit_intVec (-s₀.a') (lInfNormInt_neg s₀.a' ▸ ha'_B)
      have hbit_b' := hbit_int s₀.b' hb'_B
      have hbit_negb' := hbit_int (-s₀.b' - 1) hb'_neg_B
      have hroot : 2 + 2 * bitSizeIneq s₀.a' s₀.b' + bitSizeIneq (-s₀.a') (-s₀.b' - 1) ≤
          190 * n ^ 3 * Nat.clog 2 N := by
        have hbi₁ : bitSizeIneq s₀.a' s₀.b' = bitSizeIntVec s₀.a' + bitSizeRat (s₀.b' : ℚ) := rfl
        have hbi₂ : bitSizeIneq (-s₀.a') (-s₀.b' - 1) =
            bitSizeIntVec (-s₀.a') + bitSizeRat ((-s₀.b' - 1 : ℤ) : ℚ) := rfl
        have _h1_le : 1 ≤ n ^ 3 * Nat.clog 2 N :=
          Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos hn) (by omega))
        linarith
      simp only [T', SplitBranchTree.nodeCount_branch, edgeBitSizeSum_branch, nodeBitSizeSum_branch]
      have _hT'L_bits' : 2 * T'L.nodeCount + edgeBitSizeSum T'L + nodeBitSizeSum T'L ≤
          190 * n ^ 3 * Nat.clog 2 N * left.nodeCount := hT'L_bits
      have _hT'R_bits' : 2 * T'R.nodeCount + edgeBitSizeSum T'R + nodeBitSizeSum T'R ≤
          190 * n ^ 3 * Nat.clog 2 N * right.nodeCount := hT'R_bits
      linarith

/-- **Theorem 1**: Any branching proof `T` of integer infeasibility for a compact convex set
`K ⊆ R • B₁ⁿ` (`n ≥ 1`, `R ≥ 1`) can be recompiled into a branching proof `T'` for `K` with
`|T'| ≤ (4n + 5) |T|`, every edge inequality `(aₑ, bₑ)` bounded by `(10 n R)^((n + 2)^2)`, and
total bit-size `⟨T'⟩ ≤ 950 n^3 (⌊log₂(n R)⌋ + 1) |T|`. -/
theorem recompile_branching_proof {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKR : K ⊆ l1Ball (R : ℝ))
    (T : SplitBranchTree (Fin n)) (hT : IsBranchingProof T K) :
    ∃ T' : SplitBranchTree (Fin n),
      IsBranchingProof T' K ∧
      T'.nodeCount ≤ (4 * n + 5) * T.nodeCount ∧
      treeDepth T' ≤ treeDepth T + 2 * (n + 1) ∧
      TreeEdgeCoeffBound T' ((10 * n * R) ^ ((n + 2) ^ 2)) ∧
      bitSizeBranchingTree T' ≤ 950 * n ^ 3 * (Nat.log 2 (n * R) + 1) * T.nodeCount := by
  have hT0 : IsBranchingProof T
      (K ∩ ((Matrix.of (![] : Fin 0 → Fin n → ℤ)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec ![])) := by
    have hpoly : ((Matrix.of (![] : Fin 0 → Fin n → ℤ)).map
        (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec ![]) = Set.univ := by
      ext x; simp [Matrix.mem_halfspacePolyhedron_iff]
    simpa [hpoly] using hT
  obtain ⟨T', hT'_proof, hT'_nodes, hT'_depth, hT'_bound, hT'_bits⟩ :=
    recompile_aux hn hR hKc hKconv hKR T 0 (Matrix.of ![]) ![] Fin.elim0
      (fun i ↦ Fin.elim0 i) hT0
  have hpoly' : (Matrix.of (fun j : Fin 0 ↦ (Fin.elim0 j : SubstitutionSeq n).a') |>.map
      (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun j ↦ ((Fin.elim0 j : SubstitutionSeq n).b' : ℝ)) =
      Set.univ := by
    ext x; simp [Matrix.mem_halfspacePolyhedron_iff]
  rw [hpoly', Set.inter_univ] at hT'_proof
  have hclog : Nat.clog 2 (10 * n * R) ≤ 5 * (Nat.log 2 (n * R) + 1) := by
    rw [mul_assoc]
    exact clog_ten_mul_le (n * R) (Nat.mul_pos hn hR)
  have hbits_le :
      bitSizeBranchingTree T' ≤ 950 * n ^ 3 * (Nat.log 2 (n * R) + 1) * T.nodeCount := by
    calc bitSizeBranchingTree T'
        ≤ 2 * T'.nodeCount + edgeBitSizeSum T' + nodeBitSizeSum T' :=
          bitSizeBranchingTree_le_measure T'
      _ ≤ 190 * n ^ 3 * Nat.clog 2 (10 * n * R) * T.nodeCount := hT'_bits
      _ ≤ 190 * n ^ 3 * (5 * (Nat.log 2 (n * R) + 1)) * T.nodeCount := by gcongr
      _ = 950 * n ^ 3 * (Nat.log 2 (n * R) + 1) * T.nodeCount := by ring
  exact ⟨T', hT'_proof, hT'_nodes, hT'_depth, hT'_bound, hbits_le⟩

/-! ### Corollary 2: Certified Branching Proofs for Rational Polytopes -/

private lemma rows_pos_of_isBounded_halfspace {r n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hbdd : Bornology.IsBounded ((ratMat C).halfspacePolyhedron (ratVec d))) :
    1 ≤ r := by
  by_contra hr
  have hr0 : r = 0 := by omega
  subst hr0
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall 0
  let x : Fin n → ℝ := fun _ ↦ |R₀| + 1
  have hx_mem : x ∈ (ratMat C).halfspacePolyhedron (ratVec d) := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i; exact Fin.elim0 i
  have hx_ball : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hx_mem)
  have hcoord : ‖x ⟨0, hn⟩‖ ≤ ‖x‖ := norm_le_pi_norm x ⟨0, hn⟩
  have hnorm_x : ‖x‖ = dist x 0 := by rw [dist_zero_right]
  have hnorm_c : ‖x ⟨0, hn⟩‖ = |R₀| + 1 := by
    simp only [x, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  linarith [le_abs_self R₀]

private lemma sparseBitSizeVec_le_bitSizeVec {m : ℕ} (v : Fin m → ℚ) :
    sparseBitSizeVec v ≤ bitSizeVec v := by
  have hb : bitSizeVec v = m + ∑ i : Fin m, bitSizeRat (v i) := rfl
  unfold sparseBitSizeVec
  dsimp only
  have h1 : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).card ≤ m :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ v i ≠ 0), bitSizeRat (v i) ≤
      ∑ i : Fin m, bitSizeRat (v i) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

private lemma bitSizeVec_le_sparse_add_three_mul {m : ℕ} (v : Fin m → ℚ) :
    bitSizeVec v ≤ sparseBitSizeVec v + 3 * m := by
  classical
  let S := Finset.univ.filter fun i : Fin m ↦ v i ≠ 0
  have hsplit : ∑ i : Fin m, bitSizeRat (v i) =
      (∑ i ∈ S, bitSizeRat (v i)) + ∑ i ∈ Finset.univ \ S, bitSizeRat (v i) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    simp [Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hzero : ∑ i ∈ Finset.univ \ S, bitSizeRat (v i) = (Finset.univ \ S).card * 2 := by
    have hterm : ∀ i ∈ Finset.univ \ S, bitSizeRat (v i) = 2 := by
      intro i hi
      have h0 : v i = 0 := by
        by_contra hne
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [h0, bitSizeRat_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ \ S).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Finset.card_fin m)
  have hb : bitSizeVec v = m + ∑ i : Fin m, bitSizeRat (v i) := rfl
  unfold sparseBitSizeVec
  dsimp only [S] at hsplit hzero hcard ⊢
  omega

private lemma sparse_farkas_of_empty_poly {r d n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d_rhs : Fin r → ℚ)
    (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ) (B : ℕ)
    (hA : ∀ j : Fin d, lInfNormInt (A j) ≤ B)
    (hEmpty : ((ratMat C).halfspacePolyhedron (ratVec d_rhs)) ∩
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) = ∅) :
    ∃ (lam1 : Fin r → ℚ) (lam2 : Fin d → ℚ),
      (∀ i, 0 ≤ lam1 i) ∧ (∀ j, 0 ≤ lam2 j) ∧
      ((ratMat C)ᵀ *ᵥ ratVec lam1 + (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ ratVec lam2 = 0) ∧
      ratVec lam1 ⬝ᵥ ratVec d_rhs + ratVec lam2 ⬝ᵥ intVec b < 0 ∧
      sparseBitSizeVec lam1 + sparseBitSizeVec lam2 ≤
        (2 * n + 8) *
          (bitSizeMat C + (n + 1) * n * (3 + Nat.clog 2 (B + 1)) + (n + 1) * n + 1) := by
  classical
  let M_comb : Matrix (Fin (r + d)) (Fin n) ℚ :=
    Matrix.of (Fin.addCases (fun i ↦ C i) (fun j s ↦ (A j s : ℚ)))
  let rhs_comb : Fin (r + d) → ℚ := Fin.addCases d_rhs (fun j ↦ (b j : ℚ))
  have hno : ¬ ∃ x : Fin n → ℝ, ratMat M_comb *ᵥ x ≤ ratVec rhs_comb := by
    rintro ⟨x, hx⟩
    have hxC : x ∈ (ratMat C).halfspacePolyhedron (ratVec d_rhs) := by
      rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      simpa [M_comb, rhs_comb, Matrix.mulVec, dotProduct, ratMat_apply, ratVec_apply,
        Fin.addCases_left] using hx (Fin.castAdd d i)
    have hxA : x ∈ (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) := by
      rw [Matrix.mem_halfspacePolyhedron_iff]
      intro j
      simpa [M_comb, rhs_comb, Matrix.mulVec, dotProduct, ratMat_apply, ratVec_apply,
        intVec_apply, Fin.addCases_right] using hx (Fin.natAdd r j)
    have hmem : x ∈ ((ratMat C).halfspacePolyhedron (ratVec d_rhs)) ∩
        (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) := ⟨hxC, hxA⟩
    rw [hEmpty] at hmem
    exact hmem
  have hdual :=
    (Matrix.exists_mulVec_le_iff_not_exists_dual (ratMat M_comb) (ratVec rhs_comb)).not.mp hno
  push Not at hdual
  obtain ⟨lamR, hnnR, hkerR, hbR⟩ := hdual
  have hkerR_t : (ratMat M_comb)ᵀ *ᵥ lamR = 0 := hkerR
  obtain ⟨lamQ₀, hnn₀, hker₀, hb₀, hsupp₀, _, _⟩ :=
    farkas_cert_support_bitSize_le M_comb rhs_comb ⟨lamR, hnnR, hkerR_t, hbR⟩
  let S : Finset (Fin (r + d)) := Finset.univ.filter fun i ↦ lamQ₀ i ≠ 0
  have _hk_pos : 0 < S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have h0' : lamQ₀ = 0 := by
      ext i; by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hSe] at hi; exact Finset.notMem_empty i hi
    rw [h0', zero_dotProduct] at hb₀
    exact lt_irrefl 0 hb₀
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let fS : Fin S.card ↪ Fin (r + d) :=
    ⟨fun t ↦ (eS t).1, fun _ _ h ↦ eS.injective (Subtype.ext h)⟩
  let M_sub : Matrix (Fin S.card) (Fin n) ℚ := M_comb.submatrix fS id
  let rhs_sub : Fin S.card → ℚ := rhs_comb ∘ fS
  let lamR_sub : Fin S.card → ℝ := fun t ↦ (lamQ₀ (fS t) : ℝ)
  have hsub_sum_eq : ∀ g : Fin (r + d) → ℚ, (∀ x ∉ S, lamQ₀ x = 0) →
      ∑ t : Fin S.card, lamQ₀ (fS t) * g (fS t) = ∑ x : Fin (r + d), lamQ₀ x * g x := by
    intro g _
    have hsum1 : ∑ x : Fin (r + d), lamQ₀ x * g x = ∑ x ∈ S, lamQ₀ x * g x := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_).symm
      have h0 : lamQ₀ x = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      rw [h0, zero_mul]
    rw [hsum1, ← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv eS.toEquiv (fun t ↦ lamQ₀ (fS t) * g (fS t))
      (fun x ↦ lamQ₀ x.1 * g x.1) fun _ ↦ rfl
  have hfeas_sub : ∃ lam : Fin S.card → ℝ,
      (∀ t, 0 ≤ lam t) ∧ (ratMat M_sub)ᵀ *ᵥ lam = 0 ∧ lam ⬝ᵥ ratVec rhs_sub < 0 := by
    refine ⟨lamR_sub, fun t ↦ Rat.cast_nonneg.mpr (hnn₀ (fS t)), ?_, ?_⟩
    · ext s
      have h0 : (M_combᵀ *ᵥ lamQ₀) s = 0 := congrFun hker₀ s
      have hsub : ∑ t : Fin S.card, M_sub t s * lamQ₀ (fS t) =
          ∑ x : Fin (r + d), M_comb x s * lamQ₀ x := by
        calc ∑ t : Fin S.card, M_sub t s * lamQ₀ (fS t)
            = ∑ t : Fin S.card, lamQ₀ (fS t) * M_comb (fS t) s := by
              refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
          _ = ∑ x : Fin (r + d), lamQ₀ x * M_comb x s :=
              hsub_sum_eq (fun x ↦ M_comb x s) fun x hx ↦ by
                by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
          _ = ∑ x : Fin (r + d), M_comb x s * lamQ₀ x :=
              Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      have hsubQ : ∑ t : Fin S.card, M_sub t s * lamQ₀ (fS t) = 0 := by
        rw [hsub]; exact h0
      have hsubR := congrArg (Rat.cast : ℚ → ℝ) hsubQ
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ratMat_apply, lamR_sub] using hsubR
    · have hsub : ∑ t : Fin S.card, lamQ₀ (fS t) * rhs_sub t =
          ∑ x : Fin (r + d), lamQ₀ x * rhs_comb x :=
        hsub_sum_eq rhs_comb fun x hx ↦ by
          by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      have hltQ : ∑ t : Fin S.card, lamQ₀ (fS t) * rhs_sub t < 0 := by
        rw [hsub]; exact hb₀
      have hltR : ((∑ t : Fin S.card, lamQ₀ (fS t) * rhs_sub t : ℚ) : ℝ) < 0 :=
        Rat.cast_lt_zero.mpr hltQ
      simpa [dotProduct, lamR_sub, ratVec_apply] using hltR
  obtain ⟨lamS, hnnS, hkerS, hbS, _, _, hbitS⟩ :=
    farkas_cert_support_bitSize_le M_sub rhs_sub hfeas_sub
  have hMsub_bit : bitSizeMat M_sub ≤
      bitSizeMat C + (n + 1) * n * (3 + Nat.clog 2 (B + 1)) + (n + 1) * n := by
    let rowSum : Fin (r + d) → ℕ := fun x ↦ ∑ s : Fin n, bitSizeRat (M_comb x s)
    have hrow_eq : ∑ t : Fin S.card, ∑ s : Fin n, bitSizeRat (M_sub t s) =
        ∑ x ∈ S, rowSum x := by
      rw [← Finset.sum_attach S]
      exact Fintype.sum_equiv eS.toEquiv (fun t ↦ ∑ s : Fin n, bitSizeRat (M_sub t s))
        (fun x ↦ rowSum x.1) fun _ ↦ rfl
    let SC : Finset (Fin r) := Finset.univ.filter fun i ↦ Fin.castAdd d i ∈ S
    let SA : Finset (Fin d) := Finset.univ.filter fun j ↦ Fin.natAdd r j ∈ S
    have hS_split : ∑ x ∈ S, rowSum x =
        (∑ i ∈ SC, rowSum (Fin.castAdd d i)) + ∑ j ∈ SA, rowSum (Fin.natAdd r j) := by
      have h1 : ∑ x ∈ S, rowSum x = ∑ x : Fin (r + d), if x ∈ S then rowSum x else 0 := by
        simp
      have hSC_eq : ∑ i ∈ SC, rowSum (Fin.castAdd d i) =
          ∑ i : Fin r, if Fin.castAdd d i ∈ S then rowSum (Fin.castAdd d i) else 0 := by
        simpa [SC] using (Finset.sum_filter (fun i : Fin r ↦ Fin.castAdd d i ∈ S)
          (fun i ↦ rowSum (Fin.castAdd d i)))
      have hSA_eq : ∑ j ∈ SA, rowSum (Fin.natAdd r j) =
          ∑ j : Fin d, if Fin.natAdd r j ∈ S then rowSum (Fin.natAdd r j) else 0 := by
        simpa [SA] using (Finset.sum_filter (fun j : Fin d ↦ Fin.natAdd r j ∈ S)
          (fun j ↦ rowSum (Fin.natAdd r j)))
      rw [h1, Fin.sum_univ_add, hSC_eq, hSA_eq]
    have hSC_le : ∑ i ∈ SC, rowSum (Fin.castAdd d i) ≤ bitSizeMat C := by
      have hle1 : ∑ i ∈ SC, rowSum (Fin.castAdd d i) ≤ ∑ i : Fin r, rowSum (Fin.castAdd d i) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have heqC : ∑ i : Fin r, rowSum (Fin.castAdd d i) =
          ∑ i : Fin r, ∑ s : Fin n, bitSizeRat (C i s) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp [M_comb, Fin.addCases_left]
      have hC_def : bitSizeMat C = r * n + ∑ i : Fin r, ∑ s : Fin n, bitSizeRat (C i s) := rfl
      omega
    have hSA_card : SA.card ≤ n + 1 := by
      have hinj : Function.Injective (Fin.natAdd r : Fin d → Fin (r + d)) :=
        fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      have hcard_eq : (SA.image (Fin.natAdd r)).card = SA.card :=
        Finset.card_image_of_injective SA hinj
      have hsub : SA.image (Fin.natAdd r) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      rw [← hcard_eq]
      exact (Finset.card_le_card hsub).trans hsupp₀
    have hSA_le : ∑ j ∈ SA, rowSum (Fin.natAdd r j) ≤
        (n + 1) * n * (3 + Nat.clog 2 (B + 1)) := by
      have hterm : ∀ j ∈ SA, rowSum (Fin.natAdd r j) ≤ n * (3 + Nat.clog 2 (B + 1)) := by
        intro j _
        have h1 : rowSum (Fin.natAdd r j) ≤ bitSizeIntVec (A j) := by
          have heq : rowSum (Fin.natAdd r j) = ∑ s : Fin n, bitSizeRat ((A j s : ℚ)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp [M_comb, Fin.addCases_right]
          have hbv : bitSizeIntVec (A j) = n + ∑ s : Fin n, bitSizeRat ((A j s : ℚ)) := rfl
          omega
        exact h1.trans (bitSizeIntVec_le_of_lInfNormInt_le (hA j))
      calc ∑ j ∈ SA, rowSum (Fin.natAdd r j)
          ≤ ∑ _j ∈ SA, n * (3 + Nat.clog 2 (B + 1)) := Finset.sum_le_sum hterm
        _ = SA.card * (n * (3 + Nat.clog 2 (B + 1))) := by simp
        _ ≤ (n + 1) * (n * (3 + Nat.clog 2 (B + 1))) := Nat.mul_le_mul_right _ hSA_card
        _ = (n + 1) * n * (3 + Nat.clog 2 (B + 1)) := by ring
    have hSn : S.card * n ≤ (n + 1) * n := Nat.mul_le_mul_right n hsupp₀
    have hmat_def : bitSizeMat M_sub =
        S.card * n + ∑ t : Fin S.card, ∑ s : Fin n, bitSizeRat (M_sub t s) := rfl
    omega
  let lamP : Fin (r + d) → ℚ := fun x ↦ if hx : x ∈ S then lamS (eS.symm ⟨x, hx⟩) else 0
  let lam1 : Fin r → ℚ := fun i ↦ lamP (Fin.castAdd d i)
  let lam2 : Fin d → ℚ := fun j ↦ lamP (Fin.natAdd r j)
  have hlamP_eval (t : Fin S.card) : lamP (fS t) = lamS t := by
    dsimp [lamP]
    split_ifs with h
    · exact congrArg lamS (eS.symm_apply_apply t)
    · exact absurd (eS t).2 h
  have hlamP_sum : ∀ g : Fin (r + d) → ℚ,
      ∑ x : Fin (r + d), g x * lamP x = ∑ t : Fin S.card, g (fS t) * lamS t := by
    intro g
    have h1 : ∑ x : Fin (r + d), g x * lamP x = ∑ x ∈ S, g x * lamP x := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_).symm
      simp [lamP, hx]
    rw [h1, ← Finset.sum_attach S]
    refine (Fintype.sum_equiv eS.toEquiv (fun t ↦ g (fS t) * lamS t)
      (fun x ↦ g x.1 * lamP x.1) fun t ↦ ?_).symm
    have hpt : lamP (eS.toEquiv t).1 = lamS t := hlamP_eval t
    rw [hpt]
    rfl
  refine ⟨lam1, lam2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [lam1, lamP]; split_ifs; exacts [hnnS _, le_rfl]
  · intro j
    dsimp [lam2, lamP]; split_ifs; exacts [hnnS _, le_rfl]
  · ext s
    have h0 := congrFun hkerS s
    have heqQ : (M_combᵀ *ᵥ lamP) s = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hlamP_sum (fun x ↦ M_comb x s)]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_sub] using h0
    have heqR : (((M_combᵀ *ᵥ lamP) s : ℚ) : ℝ) = 0 := by rw [heqQ, Rat.cast_zero]
    have hsplit : (((M_combᵀ *ᵥ lamP) s : ℚ) : ℝ) =
        ((ratMat C)ᵀ *ᵥ ratVec lam1 + (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ ratVec lam2) s := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
        Fin.sum_univ_add, ratMat_apply, ratVec_apply, lam1, lam2]
      push_cast
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M_comb, Fin.addCases_left]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [M_comb, Fin.addCases_right]
    rw [← hsplit]
    exact heqR
  · have heqQ : lamP ⬝ᵥ rhs_comb < 0 := by
      have hcomm : lamP ⬝ᵥ rhs_comb = ∑ x : Fin (r + d), rhs_comb x * lamP x := by
        refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hcomm, hlamP_sum rhs_comb]
      simpa [dotProduct, rhs_sub, mul_comm] using hbS
    have heqR : ((lamP ⬝ᵥ rhs_comb : ℚ) : ℝ) < 0 := Rat.cast_lt_zero.mpr heqQ
    have hsplit : ((lamP ⬝ᵥ rhs_comb : ℚ) : ℝ) =
        ratVec lam1 ⬝ᵥ ratVec d_rhs + ratVec lam2 ⬝ᵥ intVec b := by
      simp only [dotProduct, Fin.sum_univ_add, ratVec_apply, intVec_apply, lam1, lam2]
      push_cast
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [rhs_comb, Fin.addCases_left]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [rhs_comb, Fin.addCases_right]
    rw [← hsplit]
    exact heqR
  · let P1 := Finset.univ.filter fun i : Fin r ↦ lam1 i ≠ 0
    let P2 := Finset.univ.filter fun j : Fin d ↦ lam2 j ≠ 0
    let PS := Finset.univ.filter fun t : Fin S.card ↦ lamS t ≠ 0
    have hcard_le : P1.card + P2.card ≤ PS.card := by
      let f1 : {i : Fin r // i ∈ P1} → {t : Fin S.card // t ∈ PS} := fun ⟨i, hi⟩ ↦
        have hne : lam1 i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hS : Fin.castAdd d i ∈ S := by by_contra hnot; apply hne; simp [lam1, lamP, hnot]
        ⟨eS.symm ⟨Fin.castAdd d i, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : lam1 i = lamS (eS.symm ⟨Fin.castAdd d i, hS⟩) := by simp [lam1, lamP, hS]
          rwa [← this]⟩⟩
      let f2 : {j : Fin d // j ∈ P2} → {t : Fin S.card // t ∈ PS} := fun ⟨j, hj⟩ ↦
        have hne : lam2 j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hS : Fin.natAdd r j ∈ S := by by_contra hnot; apply hne; simp [lam2, lamP, hnot]
        ⟨eS.symm ⟨Fin.natAdd r j, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : lam2 j = lamS (eS.symm ⟨Fin.natAdd r j, hS⟩) := by simp [lam2, lamP, hS]
          rwa [← this]⟩⟩
      have hFinj : Function.Injective (Sum.elim f1 f2) := by
        rintro (⟨i₁, _⟩ | ⟨j₁, _⟩) (⟨i₂, _⟩ | ⟨j₂, _⟩) hab
        · have h1 := Subtype.ext_iff.mp (eS.symm.injective (Subtype.ext_iff.mp hab))
          exact congrArg Sum.inl (Subtype.ext (Fin.ext (by
            have := congrArg Fin.val h1; simp at this; omega)))
        · have h1 := Subtype.ext_iff.mp (eS.symm.injective (Subtype.ext_iff.mp hab))
          have hv := congrArg Fin.val h1; simp at hv; omega
        · have h1 := Subtype.ext_iff.mp (eS.symm.injective (Subtype.ext_iff.mp hab))
          have hv := congrArg Fin.val h1; simp at hv; omega
        · have h1 := Subtype.ext_iff.mp (eS.symm.injective (Subtype.ext_iff.mp hab))
          exact congrArg Sum.inr (Subtype.ext (Fin.ext (by
            have := congrArg Fin.val h1; simp at this; omega)))
      simpa [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective _ hFinj
    have hsum_le :
        (∑ i ∈ P1, bitSizeRat (lam1 i)) + ∑ j ∈ P2, bitSizeRat (lam2 j) ≤
          ∑ t ∈ PS, bitSizeRat (lamS t) := by
      have h1 : ∑ i ∈ P1, bitSizeRat (lam1 i) =
          ∑ x ∈ S.filter (fun x ↦ lamP x ≠ 0 ∧ x.1 < r), bitSizeRat (lamP x) := by
        refine Finset.sum_bij (fun i _ ↦ Fin.castAdd d i) ?_ ?_ ?_ ?_
        · intro i hi
          have hne : lam1 i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hS : Fin.castAdd d i ∈ S := by by_contra hnot; apply hne; simp [lam1, lamP, hnot]
          exact Finset.mem_filter.mpr ⟨hS, hne, i.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, _, hx_lt⟩
          refine ⟨⟨x.1, hx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; simp⟩
          simpa [lam1] using (Finset.mem_filter.mp hx).2.1
        · intro i _; rfl
      have h2 : ∑ j ∈ P2, bitSizeRat (lam2 j) =
          ∑ x ∈ S.filter (fun x ↦ lamP x ≠ 0 ∧ r ≤ x.1), bitSizeRat (lamP x) := by
        refine Finset.sum_bij (fun j _ ↦ Fin.natAdd r j) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : lam2 j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hS : Fin.natAdd r j ∈ S := by by_contra hnot; apply hne; simp [lam2, lamP, hnot]
          exact Finset.mem_filter.mpr ⟨hS, hne, by simp⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hne, hx_ge⟩
          refine ⟨⟨x.1 - r, by have := x.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; simp [hx_ge]⟩
          have hsub : Fin.natAdd r ⟨x.1 - r, by have := x.2; omega⟩ = x := by ext; simp [hx_ge]
          simpa [lam2, hsub] using hne
        · intro j _; rfl
      have hdisj : Disjoint (S.filter fun x ↦ lamP x ≠ 0 ∧ x.1 < r)
          (S.filter fun x ↦ lamP x ≠ 0 ∧ r ≤ x.1) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := (Finset.mem_filter.mp hx1).2.2; have := (Finset.mem_filter.mp hx2).2.2; omega
      have hunion : (S.filter fun x ↦ lamP x ≠ 0 ∧ x.1 < r) ∪
          (S.filter fun x ↦ lamP x ≠ 0 ∧ r ≤ x.1) = S.filter (fun x ↦ lamP x ≠ 0) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        rcases lt_or_ge x.1 r with h | h <;> [simp [h, not_le.mpr h]; simp [h, not_lt.mpr h]]
      have hPS : ∑ x ∈ S.filter (fun x ↦ lamP x ≠ 0), bitSizeRat (lamP x) =
          ∑ t ∈ PS, bitSizeRat (lamS t) := by
        refine Finset.sum_bij (fun x hx ↦ eS.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_ ?_
        · intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heval : lamP x = lamS (eS.symm ⟨x, (Finset.mem_filter.mp hx).1⟩) := by
            simp [lamP, (Finset.mem_filter.mp hx).1]
          rw [← heval]; exact (Finset.mem_filter.mp hx).2
        · intro _ _ _ _ h; exact Subtype.ext_iff.mp (eS.symm.injective h)
        · intro t ht
          refine ⟨(eS t).1, Finset.mem_filter.mpr ⟨(eS t).2, ?_⟩, eS.symm_apply_apply t⟩
          have hpt : lamP (eS t).1 = lamS t := hlamP_eval t
          rw [hpt]; exact (Finset.mem_filter.mp ht).2
        · intro x hx
          exact congrArg bitSizeRat (by simp [lamP, (Finset.mem_filter.mp hx).1])
      rw [h1, h2, ← Finset.sum_union hdisj, hunion, hPS]
    have hbitS' : PS.card + ∑ t ∈ PS, bitSizeRat (lamS t) ≤ (2 * n + 8) * (bitSizeMat M_sub + 1) :=
      hbitS
    have hMsub' : (2 * n + 8) * (bitSizeMat M_sub + 1) ≤
        (2 * n + 8) * (bitSizeMat C + (n + 1) * n * (3 + Nat.clog 2 (B + 1)) + (n + 1) * n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold sparseBitSizeVec
    dsimp only [P1, P2, PS] at hcard_le hsum_le hbitS' ⊢
    omega

private lemma certNodeCount_branch {r n d : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l r_t : CertifiedBranchingTree r n (d + 1)) :
    (CertifiedBranchingTree.branch a b l r_t).nodeCount = 1 + l.nodeCount + r_t.nodeCount := rfl
private lemma toSplitTree_branch {r n d : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l r_t : CertifiedBranchingTree r n (d + 1)) :
    (CertifiedBranchingTree.branch a b l r_t).toSplitTree =
      .branch a b l.toSplitTree r_t.toSplitTree := rfl
private lemma certBitSizeSum_leaf {r n d : ℕ} (lam1 : Fin r → ℚ) (lam2 : Fin d → ℚ) :
    (CertifiedBranchingTree.leaf lam1 lam2 : CertifiedBranchingTree r n d).certBitSizeSum =
      bitSizeVec lam1 + bitSizeVec lam2 := rfl
private lemma certBitSizeSum_branch {r n d : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l r_t : CertifiedBranchingTree r n (d + 1)) :
    (CertifiedBranchingTree.branch a b l r_t).certBitSizeSum =
      l.certBitSizeSum + r_t.certBitSizeSum := rfl

private lemma certified_nodeCount_eq {r n d : ℕ} (Tc : CertifiedBranchingTree r n d) :
    Tc.nodeCount = Tc.toSplitTree.nodeCount := by
  induction Tc with
  | leaf _ _ => rfl
  | branch _ _ l r ihl ihr =>
    rw [certNodeCount_branch, toSplitTree_branch, SplitBranchTree.nodeCount_branch, ihl, ihr]

private lemma certify_branching_tree {r n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d_rhs : Fin r → ℚ) (B : ℕ) :
    ∀ (T : SplitBranchTree (Fin n)) (d : ℕ) (A : Matrix (Fin d) (Fin n) ℤ) (b : Fin d → ℤ),
      IsBranchingProof T
        (((ratMat C).halfspacePolyhedron (ratVec d_rhs)) ∩
          (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b)) →
      TreeEdgeCoeffBound T B →
      (∀ j : Fin d, lInfNormInt (A j) ≤ B) →
      ∃ Tc : CertifiedBranchingTree r n d,
        Tc.toSplitTree = T ∧
        Tc.ValidFrom C d_rhs A b ∧
        Tc.sparseCertBitSizeSum ≤ T.leafCount *
          ((2 * n + 8) *
            (bitSizeMat C + (n + 1) * n * (3 + Nat.clog 2 (B + 1)) + (n + 1) * n + 1)) ∧
        Tc.certBitSizeSum ≤
          Tc.sparseCertBitSizeSum + 3 * (r + d + treeDepth T) * T.leafCount := by
  intro T
  induction T with
  | leaf =>
    intro d A b hT _ hAB
    rw [isBranchingProof_iff] at hT
    have hEmpty : ((ratMat C).halfspacePolyhedron (ratVec d_rhs)) ∩
        (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec b) = ∅ :=
      hT _ (by simp [SplitBranchTree.leafRegions_leaf])
    obtain ⟨lam1, lam2, h1, h2, hker, hlt, hbit⟩ :=
      sparse_farkas_of_empty_poly hn C d_rhs A b B hAB hEmpty
    refine ⟨CertifiedBranchingTree.leaf lam1 lam2, rfl, ?_, ?_, ?_⟩
    · rw [CertifiedBranchingTree.validFrom_leaf]
      exact ⟨h1, h2, hker, hlt⟩
    · simpa [CertifiedBranchingTree.sparseCertBitSizeSum, SplitBranchTree.leafCount_leaf] using
        hbit
    · simp only [certBitSizeSum_leaf, CertifiedBranchingTree.sparseCertBitSizeSum,
        SplitBranchTree.leafCount_leaf, treeDepth, add_zero, mul_one]
      have hb1 := bitSizeVec_le_sparse_add_three_mul lam1
      have hb2 := bitSizeVec_le_sparse_add_three_mul lam2
      omega
  | branch a bCut left right ihl ihr =>
    intro d A b hT hTB hAB
    rw [isBranchingProof_iff, SplitBranchTree.leafRegions_branch] at hT
    rcases hTB with ⟨haB, _, _, hTB_L, hTB_R⟩
    have hT_L : IsBranchingProof left
        (((ratMat C).halfspacePolyhedron (ratVec d_rhs)) ∩
          ((Matrix.of (Fin.snoc (fun i ↦ A i) a)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
            (intVec (Fin.snoc b bCut))) := by
      rw [isBranchingProof_iff, ← splitLeft_halfspacePolyhedron]
      exact fun Q hQ ↦ hT Q (List.mem_append.mpr (Or.inl hQ))
    have hT_R : IsBranchingProof right
        (((ratMat C).halfspacePolyhedron (ratVec d_rhs)) ∩
          ((Matrix.of (Fin.snoc (fun i ↦ A i) (-a))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
            (intVec (Fin.snoc b (-bCut - 1)))) := by
      rw [isBranchingProof_iff, ← splitRight_halfspacePolyhedron]
      exact fun Q hQ ↦ hT Q (List.mem_append.mpr (Or.inr hQ))
    have hAB_L : ∀ j : Fin (d + 1), lInfNormInt (Matrix.of (Fin.snoc (fun i ↦ A i) a) j) ≤ B := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hrow : Matrix.of (Fin.snoc (fun i ↦ A i) a) (Fin.last d) = a := by ext k; simp
        rwa [hrow]
      · have hrow : Matrix.of (Fin.snoc (fun i ↦ A i) a) i.castSucc = A i := by ext k; simp
        rw [hrow]; exact hAB i
    have hAB_R : ∀ j : Fin (d + 1),
        lInfNormInt (Matrix.of (Fin.snoc (fun i ↦ A i) (-a)) j) ≤ B := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hrow : Matrix.of (Fin.snoc (fun i ↦ A i) (-a)) (Fin.last d) = -a := by ext k; simp
        rwa [hrow, lInfNormInt_neg]
      · have hrow : Matrix.of (Fin.snoc (fun i ↦ A i) (-a)) i.castSucc = A i := by ext k; simp
        rw [hrow]; exact hAB i
    obtain ⟨TcL, hTcL_split, hTcL_val, hTcL_sp, hTcL_dn⟩ :=
      ihl (d + 1) _ _ hT_L hTB_L hAB_L
    obtain ⟨TcR, hTcR_split, hTcR_val, hTcR_sp, hTcR_dn⟩ :=
      ihr (d + 1) _ _ hT_R hTB_R hAB_R
    refine ⟨CertifiedBranchingTree.branch a bCut TcL TcR, ?_, ?_, ?_, ?_⟩
    · simp only [toSplitTree_branch, hTcL_split, hTcR_split]
    · rw [CertifiedBranchingTree.validFrom_branch]
      exact ⟨hTcL_val, hTcR_val⟩
    · simp only [CertifiedBranchingTree.sparseCertBitSizeSum, SplitBranchTree.leafCount_branch]
      rw [Nat.add_mul]
      exact Nat.add_le_add hTcL_sp hTcR_sp
    · simp only [certBitSizeSum_branch,
        CertifiedBranchingTree.sparseCertBitSizeSum, SplitBranchTree.leafCount_branch, treeDepth]
      have hdL : r + (d + 1) + treeDepth left ≤
          r + d + (1 + max (treeDepth left) (treeDepth right)) := by
        have := le_max_left (treeDepth left) (treeDepth right); omega
      have hdR : r + (d + 1) + treeDepth right ≤
          r + d + (1 + max (treeDepth left) (treeDepth right)) := by
        have := le_max_right (treeDepth left) (treeDepth right); omega
      have hmL := Nat.mul_le_mul_right left.leafCount (Nat.mul_le_mul_left 3 hdL)
      have hmR := Nat.mul_le_mul_right right.leafCount (Nat.mul_le_mul_left 3 hdR)
      rw [Nat.mul_add]
      omega

/-- **Corollary 2** (sparse Carathéodory Farkas encoding): Given a bounded rational polytope
`K = {x ∈ ℝⁿ : C x ≤ d}` (`n ≥ 1`) with `L := ⟨C, d⟩` and any branching proof `T` for `K`,
there exists a certified branching proof `Tc` for `(C, d)` with `|Tc| ≤ (4n + 5) |T|` and total
sparse certified bit-size `≤ 22500 n⁶ L |T|`. -/
theorem recompile_certified_branching_proof {r n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hbdd : Bornology.IsBounded ((ratMat C).halfspacePolyhedron (ratVec d)))
    (T : SplitBranchTree (Fin n))
    (hT : IsBranchingProof T ((ratMat C).halfspacePolyhedron (ratVec d))) :
    let L := bitSizeMat C + bitSizeVec d
    ∃ Tc : CertifiedBranchingTree r n 0,
      IsCertifiedBranchingProof C d Tc ∧
      Tc.nodeCount ≤ (4 * n + 5) * T.nodeCount ∧
      bitSizeCertifiedTreeSparse Tc ≤ 22500 * n ^ 6 * L * T.nodeCount ∧
      bitSizeCertifiedTree Tc ≤
        23000 * n ^ 6 * L * T.nodeCount + 27 * n * treeDepth T * T.nodeCount := by
  intro L
  let K : Set (Fin n → ℝ) := (ratMat C).halfspacePolyhedron (ratVec d)
  have hr : 1 ≤ r := rows_pos_of_isBounded_halfspace hn C d hbdd
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_halfspacePolyhedron _ _) hbdd
  have hKconv : Convex ℝ K := Matrix.convex_halfspacePolyhedron _ _
  let R : ℕ := 2 ^ (4 * (L + 2 * n))
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hKR : K ⊆ l1Ball (R : ℝ) := by
    have hsub := rational_polytope_l1Ball_subset C d hbdd
    have hR_eq : (R : ℝ) = (2 : ℝ) ^ (4 * (bitSizeMat C + bitSizeVec d + 2 * n)) := by
      simp [R, L]
    simpa [K, hR_eq] using hsub
  obtain ⟨T', hT'_proof, hT'_nodes, hT'_depth, hT'_bound, hT'_bits⟩ :=
    recompile_branching_proof hn hR hKc hKconv hKR T hT
  have hT'0 : IsBranchingProof T'
      (K ∩ ((Matrix.of (![] : Fin 0 → Fin n → ℤ)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (intVec ![])) := by
    have hpoly : ((Matrix.of (![] : Fin 0 → Fin n → ℤ)).map
        (Int.cast : ℤ → ℝ)).halfspacePolyhedron (intVec ![]) = Set.univ := by
      ext x; simp [Matrix.mem_halfspacePolyhedron_iff]
    simpa [hpoly] using hT'_proof
  let B : ℕ := (10 * n * R) ^ ((n + 2) ^ 2)
  obtain ⟨Tc, hTc_split, hTc_val, hTc_sp, hTc_dn⟩ :=
    certify_branching_tree hn C d B T' 0 (Matrix.of ![]) ![] hT'0 hT'_bound
      (fun j ↦ Fin.elim0 j)
  have hTc_cert : IsCertifiedBranchingProof C d Tc := by
    rw [isCertifiedBranchingProof_iff]
    exact hTc_val
  have hTc_nodeCount : Tc.nodeCount = T'.nodeCount := by
    rw [certified_nodeCount_eq Tc, hTc_split]
  have hL_mat : 3 * n ≤ bitSizeMat C := by
    have hsum : ∑ i : Fin r, ∑ j : Fin n, 2 ≤ ∑ i : Fin r, ∑ j : Fin n, bitSizeRat (C i j) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ bitSizeRat_ge_two (C i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hdef : bitSizeMat C = r * n + ∑ i : Fin r, ∑ j : Fin n, bitSizeRat (C i j) := rfl
    have hrn : n ≤ r * n := Nat.le_mul_of_pos_left n hr
    have _h2rn : 2 * n ≤ r * (n * 2) := by
      calc 2 * n ≤ 2 * (r * n) := Nat.mul_le_mul_left 2 hrn
        _ = r * (n * 2) := by ring
    linarith
  have hL_vec : 3 * r ≤ bitSizeVec d := by
    have hsum : ∑ i : Fin r, 2 ≤ ∑ i : Fin r, bitSizeRat (d i) :=
      Finset.sum_le_sum fun i _ ↦ bitSizeRat_ge_two (d i)
    have hdef : bitSizeVec d = r + ∑ i : Fin r, bitSizeRat (d i) := rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hL_ge : 3 * n + 3 ≤ L := by omega
  have h10nR_le : 10 * n * R ≤ 2 ^ (8 * L) := by
    have hn_pow : n ≤ 2 ^ n := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have h10n : 10 * n ≤ 2 ^ (n + 4) := by
      have h16 : 2 ^ 4 = 16 := by decide
      rw [pow_add, h16]
      nlinarith
    have hexp : n + 4 + 4 * (L + 2 * n) ≤ 8 * L := by omega
    calc 10 * n * R ≤ 2 ^ (n + 4) * 2 ^ (4 * (L + 2 * n)) := Nat.mul_le_mul_right R h10n
      _ = 2 ^ (n + 4 + 4 * (L + 2 * n)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (8 * L) := Nat.pow_le_pow_right (by decide) hexp
  have hclog_B : Nat.clog 2 (B + 1) ≤ 72 * n ^ 2 * L + 1 := by
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by nlinarith)
    have hB_pow : B ≤ 2 ^ (72 * n ^ 2 * L) := by
      have hexp9 : (n + 2) ^ 2 ≤ 9 * n ^ 2 := by nlinarith
      calc B = (10 * n * R) ^ ((n + 2) ^ 2) := rfl
        _ ≤ (2 ^ (8 * L)) ^ ((n + 2) ^ 2) := Nat.pow_le_pow_left h10nR_le _
        _ = 2 ^ (8 * L * (n + 2) ^ 2) := by rw [← pow_mul]
        _ ≤ 2 ^ (8 * L * (9 * n ^ 2)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hexp9)
        _ = 2 ^ (72 * n ^ 2 * L) := by congr 1; ring
    have hclog1 : Nat.clog 2 B ≤ 72 * n ^ 2 * L := Nat.clog_le_of_le_pow hB_pow
    exact (nat_clog_two_succ_le B hB_pos).trans (Nat.add_le_add_right hclog1 1)
  have hlog_nR : Nat.log 2 (n * R) + 1 ≤ 9 * L := by
    have hnR_le : n * R ≤ 2 ^ (8 * L) := (Nat.le_mul_of_pos_left (n * R) (by decide : 0 < 10)).trans
      (by simpa [mul_assoc] using h10nR_le)
    have hlt : n * R < 2 ^ (8 * L + 1) := lt_of_le_of_lt hnR_le
      (Nat.pow_lt_pow_right (by decide) (by omega))
    have hlog_lt : Nat.log 2 (n * R) < 8 * L + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide) (Nat.mul_pos hn hR).ne').mpr hlt
    omega
  have _hn_le2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have _hn_le3 : n ≤ n ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) n
  have hn2_le4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by decide)
  have hn3_le6 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
  have _hn5_le6 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
  have hL6 : 6 ≤ L := by omega
  have hinner_le : bitSizeMat C + (n + 1) * n * (3 + Nat.clog 2 (B + 1)) + (n + 1) * n + 1 ≤
      155 * n ^ 4 * L := by
    have h1 : (n + 1) * n ≤ 2 * n ^ 2 := by
      have hn1 : n + 1 ≤ 2 * n := by omega
      calc (n + 1) * n ≤ (2 * n) * n := Nat.mul_le_mul_right n hn1
        _ = 2 * n ^ 2 := by ring
    have h4n2L : 4 ≤ n ^ 2 * L := by
      have hn2_pos : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
      calc 4 ≤ 1 * 6 := by decide
        _ ≤ n ^ 2 * L := Nat.mul_le_mul hn2_pos hL6
    have h2 : 3 + Nat.clog 2 (B + 1) ≤ 73 * n ^ 2 * L := by linarith
    have h3 : (n + 1) * n * (3 + Nat.clog 2 (B + 1)) ≤ 2 * n ^ 2 * (73 * n ^ 2 * L) :=
      Nat.mul_le_mul h1 h2
    have hn4_pos : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
    have hC_le_L : bitSizeMat C ≤ L := by omega
    have h4 : bitSizeMat C ≤ n ^ 4 * L :=
      hC_le_L.trans (Nat.le_mul_of_pos_left L hn4_pos)
    have _h2n2_le : 2 * n ^ 2 ≤ 2 * n ^ 4 := Nat.mul_le_mul_left 2 hn2_le4
    have _h1_le_n4L : 1 ≤ n ^ 4 * L :=
      Nat.succ_le_of_lt (Nat.mul_pos hn4_pos (by omega))
    have hn4_le_n4L : n ^ 4 ≤ n ^ 4 * L := Nat.le_mul_of_pos_right _ (by omega)
    have _h5 : (n + 1) * n + 1 ≤ 3 * n ^ 4 * L := by linarith
    linarith
  have hper_leaf :
      (2 * n + 8) *
        (bitSizeMat C + (n + 1) * n * (3 + Nat.clog 2 (B + 1)) + (n + 1) * n + 1) ≤
      1550 * n ^ 5 * L := by
    have h2n : 2 * n + 8 ≤ 10 * n := by omega
    calc (2 * n + 8) * _ ≤ (10 * n) * (155 * n ^ 4 * L) := Nat.mul_le_mul h2n hinner_le
      _ = 1550 * n ^ 5 * L := by ring
  have hleaf_nodes : T'.leafCount ≤ 9 * n * T.nodeCount := by
    have h1 : T'.leafCount ≤ T'.nodeCount := SplitBranchTree.leafCount_le_nodeCount T'
    have h2 : (4 * n + 5) * T.nodeCount ≤ 9 * n * T.nodeCount :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsp_total : Tc.sparseCertBitSizeSum ≤ 13950 * n ^ 6 * L * T.nodeCount := by
    calc Tc.sparseCertBitSizeSum
        ≤ T'.leafCount * ((2 * n + 8) * _) := hTc_sp
      _ ≤ (9 * n * T.nodeCount) * (1550 * n ^ 5 * L) := Nat.mul_le_mul hleaf_nodes hper_leaf
      _ = 13950 * n ^ 6 * L * T.nodeCount := by ring
  have htree_bits : bitSizeBranchingTree Tc.toSplitTree ≤ 8550 * n ^ 6 * L * T.nodeCount := by
    rw [hTc_split]
    calc bitSizeBranchingTree T'
        ≤ 950 * n ^ 3 * (Nat.log 2 (n * R) + 1) * T.nodeCount := hT'_bits
      _ ≤ 950 * n ^ 3 * (9 * L) * T.nodeCount := by gcongr
      _ = 8550 * n ^ 3 * L * T.nodeCount := by ring
      _ ≤ 8550 * n ^ 6 * L * T.nodeCount := by gcongr
  have hsp_final : bitSizeCertifiedTreeSparse Tc ≤ 22500 * n ^ 6 * L * T.nodeCount := by
    unfold bitSizeCertifiedTreeSparse
    dsimp only [L] at hsp_total htree_bits ⊢
    linarith
  have hdn_final : bitSizeCertifiedTree Tc ≤
      23000 * n ^ 6 * L * T.nodeCount + 27 * n * treeDepth T * T.nodeCount := by
    have hdef : bitSizeCertifiedTree Tc = bitSizeBranchingTree Tc.toSplitTree + Tc.certBitSizeSum :=
      rfl
    have h1 : r ≤ L := by omega
    have h2 : treeDepth T' ≤ treeDepth T + 4 * n := by omega
    have h3 : 3 * (r + 0 + treeDepth T') * T'.leafCount ≤
        (3 * L + 12 * n) * (9 * n * T.nodeCount) + 27 * n * treeDepth T * T.nodeCount := by
      have h3a : 3 * (r + 0 + treeDepth T') ≤ (3 * L + 12 * n) + 3 * treeDepth T := by omega
      calc 3 * (r + 0 + treeDepth T') * T'.leafCount
          ≤ ((3 * L + 12 * n) + 3 * treeDepth T) * (9 * n * T.nodeCount) :=
            Nat.mul_le_mul h3a hleaf_nodes
        _ = (3 * L + 12 * n) * (9 * n * T.nodeCount) + 27 * n * treeDepth T * T.nodeCount := by
            ring
    have h4 : (3 * L + 12 * n) * (9 * n * T.nodeCount) ≤ 500 * n ^ 6 * L * T.nodeCount := by
      have h12n : 12 * n ≤ 2 * n * L := by
        have := Nat.mul_le_mul_left (2 * n) hL6
        linarith
      have h3L_le : 3 * L ≤ 3 * n * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hn)
      have hn2_le6 : n ^ 2 ≤ n ^ 6 := hn2_le4.trans (Nat.pow_le_pow_right hn (by decide))
      have h3L : (3 * L + 12 * n) * (9 * n) ≤ 500 * n ^ 6 * L := by
        calc (3 * L + 12 * n) * (9 * n) ≤ (3 * n * L + 2 * n * L) * (9 * n) :=
              Nat.mul_le_mul_right (9 * n) (by omega)
          _ = 45 * n ^ 2 * L := by ring
          _ ≤ 45 * n ^ 6 * L := by gcongr
          _ ≤ 500 * n ^ 6 * L := by gcongr; decide
      calc (3 * L + 12 * n) * (9 * n * T.nodeCount)
          = (3 * L + 12 * n) * (9 * n) * T.nodeCount := by ring
        _ ≤ 500 * n ^ 6 * L * T.nodeCount := Nat.mul_le_mul_right _ h3L
    have _hTc_dn' : Tc.certBitSizeSum ≤
        Tc.sparseCertBitSizeSum + 3 * (r + 0 + treeDepth T') * T'.leafCount := by
      simpa [hTc_split] using hTc_dn
    dsimp only [L] at hsp_total htree_bits h3 h4 ⊢
    linarith
  exact ⟨Tc, hTc_cert, hTc_nodeCount ▸ hT'_nodes, hsp_final, hdn_final⟩

/-- **Corollary 2** (literal dense `bitSizeCertifiedTree` bound under polynomial tree depth
`treeDepth T ≤ n⁵ L`): yields `bitSizeCertifiedTree Tc ≤ 23027 n⁶ L |T|`. -/
theorem recompile_certified_branching_proof_dense {r n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hbdd : Bornology.IsBounded ((ratMat C).halfspacePolyhedron (ratVec d)))
    (T : SplitBranchTree (Fin n))
    (hT : IsBranchingProof T ((ratMat C).halfspacePolyhedron (ratVec d)))
    (hdepth : treeDepth T ≤ n ^ 5 * (bitSizeMat C + bitSizeVec d)) :
    let L := bitSizeMat C + bitSizeVec d
    ∃ Tc : CertifiedBranchingTree r n 0,
      IsCertifiedBranchingProof C d Tc ∧
      Tc.nodeCount ≤ (4 * n + 5) * T.nodeCount ∧
      bitSizeCertifiedTree Tc ≤ 23027 * n ^ 6 * L * T.nodeCount := by
  intro L
  obtain ⟨Tc, hcert, hnodes, _, hdn⟩ :=
    recompile_certified_branching_proof hn C d hbdd T hT
  refine ⟨Tc, hcert, hnodes, ?_⟩
  have hmul : 27 * n * treeDepth T * T.nodeCount ≤ 27 * n ^ 6 * L * T.nodeCount := by
    calc 27 * n * treeDepth T * T.nodeCount
        ≤ 27 * n * (n ^ 5 * L) * T.nodeCount := by gcongr
      _ = 27 * n ^ 6 * L * T.nodeCount := by ring
  dsimp only [L] at hdn hmul ⊢
  linarith

/-! ### Unconditional Non-Vacuity Witness for Theorem 1 and Corollary 2 -/

/-- Unconditional non-vacuity witness on `[1/4, 3/4]² ⊆ ℝ²` for Theorems 1 and Corollary 2. -/
theorem recompile_nonvacuity :
    let C : Matrix (Fin 4) (Fin 2) ℚ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
    let d : Fin 4 → ℚ := ![3 / 4, -1 / 4, 3 / 4, -1 / 4]
    let K : Set (Fin 2 → ℝ) := (ratMat C).halfspacePolyhedron (ratVec d)
    let T : SplitBranchTree (Fin 2) := .branch ![1, 0] 0 .leaf .leaf
    K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ l1Ball 2 ∧ IsBranchingProof T K ∧
      (∃ T' : SplitBranchTree (Fin 2), IsBranchingProof T' K ∧
        T'.nodeCount ≤ 13 * T.nodeCount ∧
        TreeEdgeCoeffBound T' ((10 * 2 * 2) ^ 16) ∧
        bitSizeBranchingTree T' ≤ 950 * 8 * 3 * T.nodeCount) ∧
      (∃ Tc : CertifiedBranchingTree 4 2 0, IsCertifiedBranchingProof C d Tc ∧
        Tc.nodeCount ≤ 13 * T.nodeCount) := by
  intro C d K T
  have hhalf : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ K := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ratMat_apply, ratVec_apply]
    fin_cases i <;> simp [C, d] <;> norm_num
  have hmem_box : ∀ x ∈ K, (1 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4 ∧ (1 / 4 : ℝ) ≤ x 1 ∧ x 1 ≤ 3 / 4 := by
    intro x hx
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ratMat_apply, ratVec_apply]
      at h0 h1 h2 h3
    simp only [C, d, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hKR : K ⊆ l1Ball (2 : ℝ) := by
    intro x hx
    obtain ⟨hx0l, hx0u, hx1l, hx1u⟩ := hmem_box x hx
    have hl1 : l1Norm x = ∑ i : Fin 2, |x i| := rfl
    rw [mem_l1Ball_iff, hl1, Fin.sum_univ_two]
    have ha0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]
    refine ⟨2, fun x hx ↦ ?_⟩
    obtain ⟨hx0l, hx0u, hx1l, hx1u⟩ := hmem_box x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_halfspacePolyhedron _ _) hbdd
  have hKconv : Convex ℝ K := Matrix.convex_halfspacePolyhedron _ _
  have hT : IsBranchingProof T K := by
    rw [isBranchingProof_iff]
    intro Q hQ
    simp only [T, SplitBranchTree.leafRegions_branch, SplitBranchTree.leafRegions_leaf,
      List.mem_append, List.mem_singleton] at hQ
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rcases hQ with rfl | rfl
    · rw [mem_splitLeft_iff]
      rintro ⟨hxK, hle⟩
      obtain ⟨hx0l, _⟩ := hmem_box x hxK
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hle
      linarith
    · rw [mem_splitRight_iff]
      rintro ⟨hxK, hge⟩
      obtain ⟨_, hx0u, _⟩ := hmem_box x hxK
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hge
      linarith
  obtain ⟨T', hT'_p, hT'_n, _, hT'_b, hT'_bits⟩ :=
    recompile_branching_proof (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hKc hKconv hKR T hT
  obtain ⟨Tc, hTc_c, hTc_n, _, _⟩ :=
    recompile_certified_branching_proof (by decide : 1 ≤ 2) C d hbdd T hT
  have hlog : Nat.log 2 (2 * 2) + 1 = 3 := by decide
  rw [hlog] at hT'_bits
  exact ⟨⟨_, hhalf⟩, hKc, hKconv, hKR, hT, ⟨T', hT'_p, hT'_n, hT'_b, hT'_bits⟩,
    ⟨Tc, hTc_c, hTc_n⟩⟩

end

end Papers.lipics_ccc_2020_34

