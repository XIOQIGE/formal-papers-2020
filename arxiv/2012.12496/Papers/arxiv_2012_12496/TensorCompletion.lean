module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Bo Zhao, Zheng Zhang, "Active
   Sampling for Accelerated MRI with Low-Rank Tensors", arXiv:2012.12496 (v1),
   https://arxiv.org/abs/2012.12496. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.OverlappedTraceNorm

/-!
# Tensor-Format MRI Reconstruction and Overlapped Nuclear Norm Splitting

Formalizes Section II (`preliminary.tex`) of Zichang He, Bo Zhao,
and Zheng Zhang, *Active Sampling for Accelerated MRI with Low-Rank Tensors* (`arXiv:2012.12496v1`):

1. **Multilinear notation (`preliminary.tex:4-13`)**: real `d`-way tensors
   `CoordTensor n := ((j : Fin d) → Fin (n j)) → ℝ`, Frobenius norm `tensorFrobeniusNorm`, mode-`k`
   matricization `modeUnfold`, and mode-`k` folding `modeFold`.
2. **Overlapped tensor nuclear norm and variable splitting (`preliminary.tex:15-55`)**:
   - Eq. (1): `overlappedTensorNuclearNorm α X` with strictly positive
     simplex weights `IsSimplexWeights α` and affine-subspace tensor completion
     `IsTensorCompletionMinimizer α Ω T M`.
   - Eq. (2): variable-splitting optimization problem
     `IsSplitTensorCompletionMinimizer α Ω T X M` with auxiliary mode matrices `X k = M_{(k)}`,
     exact objective and minimizer equivalence with Eq. (1)
     (`splitTensorCompletionObj_eq_overlappedTensorNuclearNorm`,
     `isSplitTensorCompletionMinimizer_iff`), global minimizer existence
     (`exists_splitTensorCompletionMinimizer`), and observation-enlargement monotonicity
     (`tensorCompletionMinimizer_mono_obs`).
3. **Active tensor completion loop (`Figure/framework.png`)**:
   iterative mask enlargement `activeFrameworkStep`, monotonic observation growth, strict decrease
   of the unobserved index count when new samples are acquired, and finite-step convergence to
   full sampling (`activeFramework_terminates`).

## Main declarations

- `Papers.arxiv_2012_12496.CoordTensor`, `Papers.arxiv_2012_12496.ModeMatrix`,
  `Papers.arxiv_2012_12496.tensorFrobeniusNorm`, `Papers.arxiv_2012_12496.modeUnfold`,
  `Papers.arxiv_2012_12496.modeFold`.
- `Papers.arxiv_2012_12496.IsSimplexWeights`,
  `Papers.arxiv_2012_12496.overlappedTensorNuclearNorm`,
  `Papers.arxiv_2012_12496.IsFeasibleTensorCompletion`,
  `Papers.arxiv_2012_12496.IsTensorCompletionMinimizer`,
  `Papers.arxiv_2012_12496.IsFeasibleSplitTensorCompletion`,
  `Papers.arxiv_2012_12496.splitTensorCompletionObj`,
  `Papers.arxiv_2012_12496.IsSplitTensorCompletionMinimizer`,
  `Papers.arxiv_2012_12496.splitTensorCompletionObj_eq_overlappedTensorNuclearNorm`,
  `Papers.arxiv_2012_12496.isSplitTensorCompletionMinimizer_iff`,
  `Papers.arxiv_2012_12496.exists_splitTensorCompletionMinimizer`,
  `Papers.arxiv_2012_12496.tensorCompletionMinimizer_mono_obs`.
- `Papers.arxiv_2012_12496.ActiveFrameworkState`,
  `Papers.arxiv_2012_12496.activeFrameworkStep`,
  `Papers.arxiv_2012_12496.obsMask_subset_activeFrameworkStep`,
  `Papers.arxiv_2012_12496.unobservedCard`,
  `Papers.arxiv_2012_12496.unobservedCard_activeFrameworkStep_lt`,
  `Papers.arxiv_2012_12496.activeFramework_terminates`.

## Source correspondence

- `preliminary.tex`, Section `\label{sec:preliminaries}`,
  Eq. (1), Eq. (2), and Figure 1
  (`\label{fig:whole_framework}`, `Figure/framework.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_12496

/-! ### 1. Multilinear tensor notation (`preliminary.tex:4-13`) -/

section Notation

/-- Real `d`-way coordinate tensor `X ∈ ℝ^{I_1 × ⋯ × I_d}` indexed by `(j : Fin d) → Fin (n j)`. -/
abbrev CoordTensor {d : ℕ} (n : Fin d → ℕ) : Type :=
  ((j : Fin d) → Fin (n j)) → ℝ

/-- Mode-`k` unfolded matrix space `ℝ^{I_k × ∏_{j ≠ k} I_j}`. -/
abbrev ModeMatrix {d : ℕ} (n : Fin d → ℕ) (k : Fin d) : Type :=
  Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ

/-- Tensor Frobenius norm `‖X‖_F = √(∑_{i_1,…,i_d} x_{i_1…i_d}²)`. -/
noncomputable def tensorFrobeniusNorm {d : ℕ} {n : Fin d → ℕ} (X : CoordTensor n) : ℝ :=
  Matrix.frobeniusNorm X

/-- Definitional expansion of `tensorFrobeniusNorm`. -/
theorem tensorFrobeniusNorm_def {d : ℕ} {n : Fin d → ℕ} (X : CoordTensor n) :
    tensorFrobeniusNorm X = Matrix.frobeniusNorm X := by rfl

/-- Mode-`k` unfolding `Unfold_k(X) = X_{(k)}`. -/
def modeUnfold {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (X : CoordTensor n) : ModeMatrix n k :=
  Matrix.modeUnfold k X

/-- Definitional expansion of `modeUnfold`. -/
theorem modeUnfold_def {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (X : CoordTensor n) :
    modeUnfold k X = Matrix.modeUnfold k X := by rfl

/-- Mode-`k` folding `Fold_k(X_{(k)}) = X`. -/
def modeFold {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (M : ModeMatrix n k) : CoordTensor n :=
  Matrix.modeFold k M

/-- Definitional expansion of `modeFold`. -/
theorem modeFold_def {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (M : ModeMatrix n k) :
    modeFold k M = Matrix.modeFold k M := by rfl

/-- Folding a mode-`k` unfolded tensor recovers the original tensor (`Fold_k(Unfold_k(X)) = X`). -/
@[simp, grind =]
theorem modeFold_modeUnfold {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (X : CoordTensor n) :
    modeFold k (modeUnfold k X) = X :=
  Matrix.modeFold_modeUnfold k X

/-- Unfolding a mode-`k` folded matrix recovers the original matrix (`Unfold_k(Fold_k(M)) = M`). -/
@[simp, grind =]
theorem modeUnfold_modeFold {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (M : ModeMatrix n k) :
    modeUnfold k (modeFold k M) = M :=
  Matrix.modeUnfold_modeFold k M

end Notation

/-! ### 2. Overlapped tensor nuclear norm and variable-splitting formulation (Eqs. 1–2) -/

section TensorCompletionModel

variable {d : ℕ} {n : Fin d → ℕ}

/-- Mode weight vector `{α_i}_{i=1}^d` satisfying `α_i > 0` and `∑_i α_i = 1`
(`preliminary.tex:23`). -/
def IsSimplexWeights (α : Fin d → ℝ) : Prop :=
  (∀ k : Fin d, 0 < α k) ∧ ∑ k : Fin d, α k = 1

/-- Definitional expansion of `IsSimplexWeights`. -/
theorem isSimplexWeights_def (α : Fin d → ℝ) :
    IsSimplexWeights α ↔ (∀ k : Fin d, 0 < α k) ∧ ∑ k : Fin d, α k = 1 := Iff.rfl

/-- Overlapped tensor nuclear norm `‖X‖_* = ∑_{i=1}^d α_i ‖X_{(i)}‖_*`
(Eq. (1)). -/
noncomputable def overlappedTensorNuclearNorm (α : Fin d → ℝ) (X : CoordTensor n) : ℝ :=
  Matrix.tensorTraceNorm α X

/-- Definitional expansion of `overlappedTensorNuclearNorm`. -/
theorem overlappedTensorNuclearNorm_def (α : Fin d → ℝ) (X : CoordTensor n) :
    overlappedTensorNuclearNorm α X = Matrix.tensorTraceNorm α X := by rfl

/-- Observation-consistency constraint `M_Ω = T_Ω` for $k$-space tensor completion
(`preliminary.tex:31`, `47`). -/
def IsFeasibleTensorCompletion (Ω : Finset ((j : Fin d) → Fin (n j))) (T M : CoordTensor n) :
    Prop :=
  ∀ ξ ∈ Ω, M ξ = T ξ

/-- Definitional expansion of `IsFeasibleTensorCompletion`. -/
theorem isFeasibleTensorCompletion_def (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T M : CoordTensor n) :
    IsFeasibleTensorCompletion Ω T M ↔ ∀ ξ ∈ Ω, M ξ = T ξ := Iff.rfl

/-- Global optimality for direct overlapped tensor nuclear norm minimization over `M_Ω = T_Ω`. -/
def IsTensorCompletionMinimizer (α : Fin d → ℝ) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T M : CoordTensor n) : Prop :=
  IsFeasibleTensorCompletion Ω T M ∧
    ∀ M' : CoordTensor n, IsFeasibleTensorCompletion Ω T M' →
      overlappedTensorNuclearNorm α M ≤ overlappedTensorNuclearNorm α M'

/-- Definitional expansion of `IsTensorCompletionMinimizer`. -/
theorem isTensorCompletionMinimizer_def (α : Fin d → ℝ) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T M : CoordTensor n) :
    IsTensorCompletionMinimizer α Ω T M ↔
      IsFeasibleTensorCompletion Ω T M ∧
        ∀ M' : CoordTensor n, IsFeasibleTensorCompletion Ω T M' →
          overlappedTensorNuclearNorm α M ≤ overlappedTensorNuclearNorm α M' := Iff.rfl

/-- Feasibility for the variable-splitting reformulation Eq. (2):
auxiliary mode matrices satisfy `X_i = M_{(i)}` for all `i` and `M_Ω = T_Ω`. -/
def IsFeasibleSplitTensorCompletion (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (M : CoordTensor n) : Prop :=
  (∀ k : Fin d, X k = modeUnfold k M) ∧ IsFeasibleTensorCompletion Ω T M

/-- Definitional expansion of `IsFeasibleSplitTensorCompletion`. -/
theorem isFeasibleSplitTensorCompletion_def (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) (M : CoordTensor n) :
    IsFeasibleSplitTensorCompletion Ω T X M ↔
      (∀ k : Fin d, X k = modeUnfold k M) ∧ IsFeasibleTensorCompletion Ω T M := Iff.rfl

/-- Objective `∑_{i=1}^d α_i ‖X_i‖_*` of the variable-splitting problem Eq. (2). -/
noncomputable def splitTensorCompletionObj (α : Fin d → ℝ)
    (X : (k : Fin d) → ModeMatrix n k) : ℝ :=
  ∑ k : Fin d, α k * (X k).traceNorm

/-- Definitional expansion of `splitTensorCompletionObj`. -/
theorem splitTensorCompletionObj_def (α : Fin d → ℝ) (X : (k : Fin d) → ModeMatrix n k) :
    splitTensorCompletionObj α X = ∑ k : Fin d, α k * (X k).traceNorm := by rfl

/-- Global optimality for the variable-splitting low-rank tensor completion problem Eq. (2). -/
def IsSplitTensorCompletionMinimizer (α : Fin d → ℝ) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) (M : CoordTensor n) : Prop :=
  IsFeasibleSplitTensorCompletion Ω T X M ∧
    ∀ (X' : (k : Fin d) → ModeMatrix n k) (M' : CoordTensor n),
      IsFeasibleSplitTensorCompletion Ω T X' M' →
      splitTensorCompletionObj α X ≤ splitTensorCompletionObj α X'

/-- Definitional expansion of `IsSplitTensorCompletionMinimizer`. -/
theorem isSplitTensorCompletionMinimizer_def (α : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (M : CoordTensor n) :
    IsSplitTensorCompletionMinimizer α Ω T X M ↔
      IsFeasibleSplitTensorCompletion Ω T X M ∧
        ∀ (X' : (k : Fin d) → ModeMatrix n k) (M' : CoordTensor n),
          IsFeasibleSplitTensorCompletion Ω T X' M' →
          splitTensorCompletionObj α X ≤ splitTensorCompletionObj α X' := Iff.rfl

/-- Under the coupling constraints `X_k = M_{(k)}`, the split objective Eq. (2) equals the
overlapped tensor nuclear norm Eq. (1). -/
theorem splitTensorCompletionObj_eq_overlappedTensorNuclearNorm (α : Fin d → ℝ)
    {X : (k : Fin d) → ModeMatrix n k} {M : CoordTensor n}
    (hX : ∀ k : Fin d, X k = modeUnfold k M) :
    splitTensorCompletionObj α X = overlappedTensorNuclearNorm α M := by
  simp only [splitTensorCompletionObj_def, overlappedTensorNuclearNorm_def,
    Matrix.tensorTraceNorm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hX k, modeUnfold_def]

/-- **Equivalence of direct and variable-splitting tensor completion (Eqs. 1 & 2)**:
`(X, M)` is a global minimizer of Eq. (2) if and only if `X_k = M_{(k)}` for all `k` and `M` is a
global minimizer of Eq. (1). -/
theorem isSplitTensorCompletionMinimizer_iff (α : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (M : CoordTensor n) :
    IsSplitTensorCompletionMinimizer α Ω T X M ↔
      (∀ k : Fin d, X k = modeUnfold k M) ∧ IsTensorCompletionMinimizer α Ω T M := by
  rw [isSplitTensorCompletionMinimizer_def, isFeasibleSplitTensorCompletion_def,
    isTensorCompletionMinimizer_def]
  constructor
  · rintro ⟨⟨hX, hfeas⟩, hmin⟩
    refine ⟨hX, hfeas, fun M' hfeas' ↦ ?_⟩
    rw [← splitTensorCompletionObj_eq_overlappedTensorNuclearNorm α hX,
      ← splitTensorCompletionObj_eq_overlappedTensorNuclearNorm α (fun _ ↦ rfl)]
    exact hmin (fun k ↦ modeUnfold k M') M' ⟨fun _ ↦ rfl, hfeas'⟩
  · rintro ⟨hX, hfeas, hmin⟩
    refine ⟨⟨hX, hfeas⟩, fun X' M' ⟨hX', hfeas'⟩ ↦ ?_⟩
    rw [splitTensorCompletionObj_eq_overlappedTensorNuclearNorm α hX,
      splitTensorCompletionObj_eq_overlappedTensorNuclearNorm α hX']
    exact hmin M' hfeas'

/-- **Existence of a global solution to Eq. (2)**: for `0 < d` and strictly positive mode weights
`∀ k, 0 < α k`, there exists `(X*, M*)` globally minimizing the variable-splitting tensor
completion objective over `X_k = M_{(k)}` and `M_Ω = T_Ω`. -/
theorem exists_splitTensorCompletionMinimizer (hd : 0 < d) {α : Fin d → ℝ}
    (hα : ∀ k : Fin d, 0 < α k) (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n) :
    ∃ (X_star : (k : Fin d) → ModeMatrix n k) (M_star : CoordTensor n),
      IsSplitTensorCompletionMinimizer α Ω T X_star M_star := by
  obtain ⟨M_star, hfeas, hmin⟩ := Matrix.exists_min_tensorTraceNorm_on_affine (n := n) hd hα Ω T
  refine ⟨fun k ↦ modeUnfold k M_star, M_star, ?_⟩
  rw [isSplitTensorCompletionMinimizer_iff]
  exact ⟨fun _ ↦ rfl, hfeas, hmin⟩

/-- Enlarging the observation mask `Ω₁ ⊆ Ω₂` shrinks the feasible affine subspace and therefore
cannot decrease the global minimum overlapped nuclear norm. -/
theorem tensorCompletionMinimizer_mono_obs {α : Fin d → ℝ}
    {Ω₁ Ω₂ : Finset ((j : Fin d) → Fin (n j))} (hsub : Ω₁ ⊆ Ω₂) {T M₁ M₂ : CoordTensor n}
    (hmin₁ : IsTensorCompletionMinimizer α Ω₁ T M₁)
    (hmin₂ : IsTensorCompletionMinimizer α Ω₂ T M₂) :
    overlappedTensorNuclearNorm α M₁ ≤ overlappedTensorNuclearNorm α M₂ :=
  hmin₁.2 M₂ fun ξ hξ ↦ hmin₂.1 ξ (hsub hξ)

end TensorCompletionModel

/-! ### 3. Active tensor completion loop (`Figure/framework.png`) -/

section ActiveFrameworkLoop

/-- State of the iterative active tensor completion pipeline (`Figure/framework.png`):
current $k$-space observation mask `obsMask` and reconstructed tensor `estimate`. -/
@[ext]
structure ActiveFrameworkState {d : ℕ} (n : Fin d → ℕ) where
  /-- Current set `Ω` of observed $k$-space multi-indices. -/
  obsMask : Finset ((j : Fin d) → Fin (n j))
  /-- Current completed tensor estimate `M`. -/
  estimate : CoordTensor n

/-- One active-sampling acquisition and reconstruction update (`Figure/framework.png`):
adjoins newly sampled $k$-space entries `newSamples` to `obsMask` and updates `estimate`. -/
def activeFrameworkStep {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n)
    (newSamples : Finset ((j : Fin d) → Fin (n j))) (nextEstimate : CoordTensor n) :
    ActiveFrameworkState n where
  obsMask := s.obsMask ∪ newSamples
  estimate := nextEstimate

/-- Definitional expansion of `activeFrameworkStep`. -/
theorem activeFrameworkStep_def {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n)
    (newSamples : Finset ((j : Fin d) → Fin (n j))) (nextEstimate : CoordTensor n) :
    activeFrameworkStep s newSamples nextEstimate =
      { obsMask := s.obsMask ∪ newSamples, estimate := nextEstimate } := by rfl

@[simp, grind =]
theorem activeFrameworkStep_obsMask {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n)
    (newSamples : Finset ((j : Fin d) → Fin (n j))) (nextEstimate : CoordTensor n) :
    (activeFrameworkStep s newSamples nextEstimate).obsMask = s.obsMask ∪ newSamples := by rfl

@[simp, grind =]
theorem activeFrameworkStep_estimate {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n)
    (newSamples : Finset ((j : Fin d) → Fin (n j))) (nextEstimate : CoordTensor n) :
    (activeFrameworkStep s newSamples nextEstimate).estimate = nextEstimate := by rfl

/-- The observation set grows monotonically across every active sampling iteration. -/
theorem obsMask_subset_activeFrameworkStep {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n)
    (newSamples : Finset ((j : Fin d) → Fin (n j))) (nextEstimate : CoordTensor n) :
    s.obsMask ⊆ (activeFrameworkStep s newSamples nextEstimate).obsMask :=
  Finset.subset_union_left

/-- Number of unobserved $k$-space entries remaining in `s`. -/
def unobservedCard {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n) : ℕ :=
  (Finset.univ \ s.obsMask).card

/-- Definitional expansion of `unobservedCard`. -/
theorem unobservedCard_def {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n) :
    unobservedCard s = (Finset.univ \ s.obsMask).card := by rfl

/-- Acquiring at least one previously unobserved entry strictly decreases `unobservedCard`. -/
theorem unobservedCard_activeFrameworkStep_lt {d : ℕ} {n : Fin d → ℕ} (s : ActiveFrameworkState n)
    (newSamples : Finset ((j : Fin d) → Fin (n j))) (nextEstimate : CoordTensor n)
    (hnew : ∃ ξ ∈ newSamples, ξ ∉ s.obsMask) :
    unobservedCard (activeFrameworkStep s newSamples nextEstimate) < unobservedCard s := by
  rcases hnew with ⟨ξ, hξ_new, hξ_not⟩
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro η hη
    simp only [activeFrameworkStep_obsMask, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_union, not_or, true_and] at hη ⊢
    exact hη.1
  · intro hsub
    have hξ_mem : ξ ∈ Finset.univ \ s.obsMask :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ ξ, hξ_not⟩
    have hξ_mem' := hsub hξ_mem
    simp [activeFrameworkStep_obsMask, hξ_new] at hξ_mem'

/-- **Finite-step convergence of the active tensor completion loop (`Figure/framework.png`)**:
any sequence of states `seq : ℕ → ActiveFrameworkState n` whose unobserved entry count strictly
decreases whenever `seq t` is not yet fully observed (`(seq t).obsMask ≠ Finset.univ`) reaches
full $k$-space observation `(seq k).obsMask = Finset.univ` within at most `unobservedCard (seq 0)`
iterations. -/
theorem activeFramework_terminates {d : ℕ} {n : Fin d → ℕ}
    (seq : ℕ → ActiveFrameworkState n)
    (hstep : ∀ t : ℕ, (seq t).obsMask ≠ Finset.univ →
      unobservedCard (seq (t + 1)) < unobservedCard (seq t)) :
    ∃ k : ℕ, k ≤ unobservedCard (seq 0) ∧ (seq k).obsMask = Finset.univ := by
  have hbound : ∀ m : ℕ, (∀ t < m, (seq t).obsMask ≠ Finset.univ) →
      unobservedCard (seq m) + m ≤ unobservedCard (seq 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hne
      have h1 := ih fun t ht ↦ hne t (Nat.lt_succ_of_lt ht)
      have h2 := hstep m (hne m (Nat.lt_succ_self m))
      omega
  by_cases hex : ∃ k ≤ unobservedCard (seq 0), (seq k).obsMask = Finset.univ
  · exact hex
  · exfalso
    push Not at hex
    have hlt := hbound (unobservedCard (seq 0) + 1) fun t ht ↦
      hex t (Nat.le_of_lt_succ ht)
    omega

end ActiveFrameworkLoop

end Papers.arxiv_2012_12496
