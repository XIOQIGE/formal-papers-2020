module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne W. Wheeler, "An Axiomatic Approach to
   Tensor Rank Functions", arXiv:2012.04730, https://arxiv.org/abs/2012.04730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct

/-!
# Core Tensor Definitions for *An Axiomatic Approach to Tensor Rank Functions*

Formalizes the foundational tensor definitions from Section 2 (`sec:background`) of Wayne W.
Wheeler, *An Axiomatic Approach to Tensor Rank Functions* (`arXiv:2012.04730`), including real
multidimensional arrays $\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$, zero and
identity tensors, rank-one tensors, diagonal tensors, subtensors, submatrices, mode permutations,
and embeddings of matrices and lower-order tensors.

## Main declarations

- `RealTensor`: real array $\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$
  with $N \ge 1$ and $I_n \ge 1$.
- `zeroTensor`, `IsZero`, `smulTensor`: zero tensor, zero predicate, and scalar multiplication.
- `IsRankOne`: rank-one tensor $\mathcal{X} = \mathbf{a}^{(1)} \circ \cdots \circ \mathbf{a}^{(N)}$
  with nonzero factor vectors $\mathbf{a}^{(n)} \in \mathbb{R}^{I_n}$.
- `IsDiagonal`, `diagCount`, `identityTensor`: diagonal tensors and the $N$-way identity tensor
  $\mathcal{I}_{M, N}$.
- `IsSubtensor`, `sliceMatrix`, `IsSubmatrixOf`: subtensors and submatrices.
- `permuteModes`, `appendOneDim`, `embedMatrix`: mode permutation, trailing unit-mode extension,
  and matrix embedding into higher-order tensors.
-/

public section

namespace Papers.arxiv_2012_04730

/-- A real tensor $\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ of positive order
$N \ge 1$ and positive mode dimensions $I_1, \dots, I_N \ge 1$. -/
@[ext]
structure RealTensor where
  /-- Number of modes (order) $N \ge 1$. -/
  order : ℕ
  /-- Positivity of the order. -/
  order_pos : 0 < order
  /-- Dimensions $(I_1, \dots, I_N)$ along each mode. -/
  dims : Fin order → ℕ
  /-- Positivity of every mode dimension. -/
  dims_pos : ∀ n, 0 < dims n
  /-- Entry $x_{i_1 \cdots i_N} \in \mathbb{R}$ at multi-index $(i_1, \dots, i_N)$. -/
  entry : (∀ n, Fin (dims n)) → ℝ

/-- Two `RealTensor`s with equal orders, matching mode dimensions, and matching entries are equal.
-/
theorem realTensor_ext {Y₁ Y₂ : RealTensor}
    (hord : Y₁.order = Y₂.order)
    (hdims : ∀ m : Fin Y₁.order, Y₁.dims m = Y₂.dims (finCongr hord m))
    (hentry : ∀ (m_idx : ∀ m : Fin Y₁.order, Fin (Y₁.dims m)),
      Y₁.entry m_idx =
        Y₂.entry fun k : Fin Y₂.order =>
          Fin.cast (hdims (finCongr hord.symm k)) (m_idx (finCongr hord.symm k))) :
    Y₁ = Y₂ := by
  rcases Y₁ with ⟨N₁, hN₁, d₁, hd₁, e₁⟩
  rcases Y₂ with ⟨N₂, hN₂, d₂, hd₂, e₂⟩
  dsimp at hord
  subst hord
  have hd : d₁ = d₂ := funext fun m => (hdims m).trans (congrArg d₂ (Fin.ext rfl))
  subst hd
  have he : e₁ = e₂ := funext fun idx => (hentry idx).trans (by
    congr 1)
  subst he
  rfl

/-- Two `RealTensor`s of the same order with matching dimension vectors and cast entries are equal.
-/
theorem realTensor_ext_same_order {N : ℕ} {hN₁ hN₂ : 0 < N}
    {d₁ d₂ : Fin N → ℕ} {hd₁ : ∀ n, 0 < d₁ n} {hd₂ : ∀ n, 0 < d₂ n}
    {e₁ : (∀ n, Fin (d₁ n)) → ℝ} {e₂ : (∀ n, Fin (d₂ n)) → ℝ}
    (hdims : d₁ = d₂)
    (hentry : Matrix.castDimTensor hdims e₁ = e₂) :
    (⟨N, hN₁, d₁, hd₁, e₁⟩ : RealTensor) = ⟨N, hN₂, d₂, hd₂, e₂⟩ := by
  subst hdims
  have he : e₁ = e₂ := (Matrix.castDimTensor_rfl e₁).symm.trans hentry
  subst he
  rfl

/-- The zero tensor $\mathbf{0} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$. -/
@[expose]
def zeroTensor (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ n, 0 < dims n) : RealTensor where
  order := N
  order_pos := hN
  dims := dims
  dims_pos := hdims
  entry := fun _ => 0

@[simp]
theorem zeroTensor_order (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ n, 0 < dims n) :
    (zeroTensor N hN dims hdims).order = N := rfl

@[simp]
theorem zeroTensor_dims (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ n, 0 < dims n) :
    (zeroTensor N hN dims hdims).dims = dims := rfl

@[simp]
theorem zeroTensor_entry (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ n, 0 < dims n)
    (idx : ∀ n, Fin (dims n)) :
    (zeroTensor N hN dims hdims).entry idx = 0 := rfl

/-- Predicate asserting that every entry of $\mathcal{X}$ is zero ($\mathcal{X} = \mathbf{0}$). -/
def IsZero (X : RealTensor) : Prop :=
  ∀ idx, X.entry idx = 0

theorem isZero_def (X : RealTensor) : IsZero X ↔ ∀ idx, X.entry idx = 0 := Iff.rfl

theorem IsZero.entry_eq {X : RealTensor} (h : IsZero X) (idx : ∀ n, Fin (X.dims n)) :
    X.entry idx = 0 := h idx

theorem isZero_iff_eq_zeroTensor (X : RealTensor) :
    IsZero X ↔ X = zeroTensor X.order X.order_pos X.dims X.dims_pos := by
  refine ⟨fun h => RealTensor.ext rfl (heq_of_eq rfl) (heq_of_eq (funext h)), fun h idx => ?_⟩
  have he : X.entry ≍ (zeroTensor X.order X.order_pos X.dims X.dims_pos).entry :=
    congr_arg_heq RealTensor.entry h
  exact congr_fun (eq_of_heq he) idx

@[simp]
theorem isZero_zeroTensor (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ n, 0 < dims n) :
    IsZero (zeroTensor N hN dims hdims) :=
  fun _ => rfl

/-- Scalar multiplication $\alpha \mathcal{X}$ of a tensor $\mathcal{X}$ by $\alpha \in \mathbb{R}$.
-/
@[expose]
def smulTensor (α : ℝ) (X : RealTensor) : RealTensor where
  order := X.order
  order_pos := X.order_pos
  dims := X.dims
  dims_pos := X.dims_pos
  entry := fun idx => α * X.entry idx

@[simp]
theorem smulTensor_order (α : ℝ) (X : RealTensor) : (smulTensor α X).order = X.order := rfl

@[simp]
theorem smulTensor_dims (α : ℝ) (X : RealTensor) : (smulTensor α X).dims = X.dims := rfl

@[simp]
theorem smulTensor_entry (α : ℝ) (X : RealTensor) (idx : ∀ n, Fin (X.dims n)) :
    (smulTensor α X).entry idx = α * X.entry idx := rfl

theorem smulTensor_smulTensor (α β : ℝ) (X : RealTensor) :
    smulTensor α (smulTensor β X) = smulTensor (α * β) X :=
  RealTensor.ext rfl (heq_of_eq rfl) (heq_of_eq (funext fun _ => (mul_assoc α β _).symm))

@[simp]
theorem one_smulTensor (X : RealTensor) : smulTensor 1 X = X :=
  RealTensor.ext rfl (heq_of_eq rfl) (heq_of_eq (funext fun idx => one_mul (X.entry idx)))

theorem isZero_smulTensor_iff {α : ℝ} (hα : α ≠ 0) (X : RealTensor) :
    IsZero (smulTensor α X) ↔ IsZero X := by
  simp [IsZero, smulTensor_entry, hα]

/-- A tensor $\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ has *rank one* if
$x_{i_1 \cdots i_N} = a^{(1)}_{i_1} \cdots a^{(N)}_{i_N}$ for nonzero vectors
$\mathbf{a}^{(n)} \in \mathbb{R}^{I_n}$ ($1 \le n \le N$). -/
def IsRankOne (X : RealTensor) : Prop :=
  ∃ a : (n : Fin X.order) → Fin (X.dims n) → ℝ,
    (∀ n, a n ≠ 0) ∧ X.entry = Matrix.outerProd a

theorem isRankOne_def (X : RealTensor) :
    IsRankOne X ↔ ∃ a : (n : Fin X.order) → Fin (X.dims n) → ℝ,
      (∀ n, a n ≠ 0) ∧ X.entry = Matrix.outerProd a := Iff.rfl

theorem isRankOne_iff_prod (X : RealTensor) :
    IsRankOne X ↔ ∃ a : (n : Fin X.order) → Fin (X.dims n) → ℝ,
      (∀ n, a n ≠ 0) ∧ ∀ idx, X.entry idx = ∏ n, a n (idx n) := by
  simp only [IsRankOne, funext_iff, Matrix.outerProd_apply]

theorem IsRankOne.ne_zero {X : RealTensor} (hX : IsRankOne X) : ¬IsZero X := by
  rcases hX with ⟨a, ha, hentry⟩
  have hex : ∀ n : Fin X.order, ∃ i : Fin (X.dims n), a n i ≠ 0 := by
    intro n
    by_contra h
    push Not at h
    exact ha n (funext h)
  choose idx hidx using hex
  intro hzero
  have hprod : (∏ n, a n (idx n)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hidx n
  have he := congr_fun hentry idx
  rw [hzero idx, Matrix.outerProd_apply] at he
  exact hprod he.symm

theorem not_isRankOne_zeroTensor (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ)
    (hdims : ∀ n, 0 < dims n) :
    ¬IsRankOne (zeroTensor N hN dims hdims) :=
  fun h => h.ne_zero (isZero_zeroTensor N hN dims hdims)

theorem IsRankOne.smul {α : ℝ} (hα : α ≠ 0) {X : RealTensor} (hX : IsRankOne X) :
    IsRankOne (smulTensor α X) := by
  rcases hX with ⟨a, ha, hentry⟩
  let n0 : Fin X.order := ⟨0, X.order_pos⟩
  let b : (n : Fin X.order) → Fin (X.dims n) → ℝ :=
    Function.update a n0 (fun i => α * a n0 i)
  refine ⟨b, ?_, ?_⟩
  · intro n
    let m : Fin X.order := n
    change b m ≠ 0
    by_cases hm : m = n0
    · subst hm
      intro h0
      apply ha m
      ext i
      have hi : b m i = 0 := congr_fun h0 i
      dsimp only [b] at hi
      rw [Function.update_self] at hi
      exact (mul_eq_zero.mp hi).resolve_left hα
    · change Function.update a n0 (fun i => α * a n0 i) m ≠ 0
      rw [Function.update_of_ne hm]
      exact ha m
  · funext (idx : ∀ n : Fin X.order, Fin (X.dims n))
    refine Eq.trans ?_ (Matrix.outerProd_apply b idx).symm
    simp only [smulTensor_entry, hentry, Matrix.outerProd_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n0)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n0)]
    have hb0 : b n0 (idx n0) = α * a n0 (idx n0) := by simp [b]
    rw [hb0]
    have hrest :
        ∏ x ∈ Finset.univ.erase n0, b x (idx x) =
          ∏ x ∈ Finset.univ.erase n0, a x (idx x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx' : x ≠ n0 := (Finset.mem_erase.mp hx).1
      dsimp only [b]
      rw [Function.update_of_ne hx']
    rw [hrest, mul_assoc]

theorem isRankOne_smul_iff {α : ℝ} (hα : α ≠ 0) (X : RealTensor) :
    IsRankOne (smulTensor α X) ↔ IsRankOne X := by
  refine ⟨fun h => ?_, fun h => h.smul hα⟩
  have h1 := h.smul (inv_ne_zero hα)
  rwa [smulTensor_smulTensor, inv_mul_cancel₀ hα, one_smulTensor] at h1

/-- A tensor $\mathcal{D} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ is *diagonal* if
$i_1 = \cdots = i_N$ whenever $d_{i_1 \cdots i_N} \ne 0$. -/
def IsDiagonal (D : RealTensor) : Prop :=
  ∀ idx, D.entry idx ≠ 0 → ∀ m n : Fin D.order, (idx m).val = (idx n).val

theorem isDiagonal_def (D : RealTensor) :
    IsDiagonal D ↔ ∀ idx, D.entry idx ≠ 0 → ∀ m n : Fin D.order, (idx m).val = (idx n).val :=
  Iff.rfl

/-- The number of nonzero entries along the superdiagonal of $\mathcal{D}$. -/
noncomputable def diagCount (D : RealTensor) : ℕ :=
  let minDim := Finset.univ.inf' ⟨⟨0, D.order_pos⟩, Finset.mem_univ _⟩ D.dims
  (Finset.univ.filter fun i : Fin minDim =>
    D.entry (fun n =>
      ⟨i.val, lt_of_lt_of_le i.isLt (Finset.inf'_le _ (Finset.mem_univ n))⟩) ≠ 0).card

theorem diagCount_def (D : RealTensor) :
    diagCount D =
      let minDim := Finset.univ.inf' ⟨⟨0, D.order_pos⟩, Finset.mem_univ _⟩ D.dims
      (Finset.univ.filter fun i : Fin minDim =>
        D.entry (fun n =>
          ⟨i.val, lt_of_lt_of_le i.isLt (Finset.inf'_le _ (Finset.mem_univ n))⟩) ≠ 0).card := by
  unfold diagCount
  rfl

/-- The $N$-dimensional *identity tensor*
$\mathcal{I}_{M, N} \in \mathbb{R}^{M \times \cdots \times M}$
with ones along the diagonal and zeros elsewhere. -/
@[expose]
noncomputable def identityTensor (M N : ℕ) (hM : 0 < M) (hN : 0 < N) : RealTensor where
  order := N
  order_pos := hN
  dims := fun _ => M
  dims_pos := fun _ => hM
  entry := fun idx =>
    @ite ℝ (∀ n, idx n = idx ⟨0, hN⟩) (Classical.propDecidable _) 1 0

@[simp]
theorem identityTensor_order (M N : ℕ) (hM : 0 < M) (hN : 0 < N) :
    (identityTensor M N hM hN).order = N := rfl

@[simp]
theorem identityTensor_dims (M N : ℕ) (hM : 0 < M) (hN : 0 < N) :
    (identityTensor M N hM hN).dims = fun _ => M := rfl

theorem identityTensor_entry_ite {M N : ℕ} {hM : 0 < M} {hN : 0 < N}
    (idx : Fin N → Fin M) :
    (identityTensor M N hM hN).entry idx =
      @ite ℝ (∀ n, idx n = idx ⟨0, hN⟩) (Classical.propDecidable _) 1 0 := rfl

theorem identityTensor_entry_of_eq {M N : ℕ} {hM : 0 < M} {hN : 0 < N}
    {idx : Fin N → Fin M} (h : ∀ n, idx n = idx ⟨0, hN⟩) :
    (identityTensor M N hM hN).entry idx = 1 :=
  ite_eq_left_of_eq_true (a := (1 : ℝ)) (b := (0 : ℝ)) (eq_true h)

theorem identityTensor_entry_of_ne {M N : ℕ} {hM : 0 < M} {hN : 0 < N}
    {idx : Fin N → Fin M} (h : ¬∀ n, idx n = idx ⟨0, hN⟩) :
    (identityTensor M N hM hN).entry idx = 0 :=
  ite_eq_right_of_eq_false (a := (1 : ℝ)) (b := (0 : ℝ)) (eq_false h)

theorem identityTensor_isDiagonal (M N : ℕ) (hM : 0 < M) (hN : 0 < N) :
    IsDiagonal (identityTensor M N hM hN) := by
  intro idx hne m n
  dsimp only [identityTensor] at hne
  split_ifs at hne with hall
  · rw [hall m, hall n]
  · exact absurd rfl hne

theorem identityTensor_one_isRankOne (N : ℕ) (hN : 0 < N) :
    IsRankOne (identityTensor 1 N Nat.zero_lt_one hN) := by
  let a : Fin N → Fin 1 → ℝ := fun _ _ => 1
  refine ⟨a, ?_, ?_⟩
  · intro _ h0
    exact one_ne_zero (congr_fun h0 ⟨0, Nat.zero_lt_one⟩)
  · funext (idx : Fin N → Fin 1)
    have hall : ∀ n : Fin N, idx n = idx ⟨0, hN⟩ := fun n => Subsingleton.elim _ _
    refine (identityTensor_entry_of_eq hall).trans ?_
    refine Eq.trans ?_ (Matrix.outerProd_apply a idx).symm
    simp [a]

theorem not_identityTensor_isRankOne_of_two_le {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ¬IsRankOne (identityTensor M N (by omega) (by omega)) := by
  rintro ⟨(a : Fin N → Fin M → ℝ), _, hentry⟩
  let i0 : Fin M := ⟨0, by omega⟩
  let i1 : Fin M := ⟨1, by omega⟩
  let n0 : Fin N := ⟨0, by omega⟩
  let n1 : Fin N := ⟨1, by omega⟩
  let idx0 : Fin N → Fin M := fun _ => i0
  let idx1 : Fin N → Fin M := fun _ => i1
  have h00 : (∏ n : Fin N, a n i0) = 1 := by
    have h := (congr_fun hentry idx0).trans (Matrix.outerProd_apply a idx0)
    rw [identityTensor_entry_of_eq (fun _ => rfl)] at h
    exact h.symm
  have h11 : (∏ n : Fin N, a n i1) = 1 := by
    have h := (congr_fun hentry idx1).trans (Matrix.outerProd_apply a idx1)
    rw [identityTensor_entry_of_eq (fun _ => rfl)] at h
    exact h.symm
  have ha0 : ∀ n : Fin N, a n i0 ≠ 0 := by
    intro n h0
    rw [Finset.prod_eq_zero (Finset.mem_univ n) h0] at h00
    exact zero_ne_one h00
  have ha1 : a n0 i1 ≠ 0 := by
    intro h0
    rw [Finset.prod_eq_zero (Finset.mem_univ n0) h0] at h11
    exact zero_ne_one h11
  let idxMixed : Fin N → Fin M := fun n => if n = n0 then i1 else i0
  have hmixed_zero : (identityTensor M N (by omega) (by omega)).entry idxMixed = 0 := by
    refine identityTensor_entry_of_ne fun hall => ?_
    have h := hall n1
    have hn10 : n1 ≠ n0 := by simp [Fin.ext_iff, n0, n1]
    have h0eq : (⟨0, by omega⟩ : Fin N) = n0 := rfl
    simp only [idxMixed, hn10, h0eq, ↓reduceIte] at h
    exact absurd (congr_arg Fin.val h) (by simp [i0, i1])
  have hm := (congr_fun hentry idxMixed).trans (Matrix.outerProd_apply a idxMixed)
  rw [hmixed_zero] at hm
  apply Finset.prod_ne_zero_iff.mpr _ hm.symm
  intro n _
  by_cases hn : n = n0
  · subst hn; simp [idxMixed, ha1]
  · simp [idxMixed, hn, ha0 n]

/-- $\mathcal{Y} \in \mathbb{R}^{J_1 \times \cdots \times J_N}$ is a *subtensor* of
$\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ if $1 \le J_n \le I_n$ and there exist
strictly increasing index selections $1 \le i_{n, 1} < \cdots < i_{n, J_n} \le I_n$ for each
$1 \le n \le N$ such that $y_{j_1 \cdots j_N} = x_{i_{1, j_1} \cdots i_{N, j_N}}$. -/
def IsSubtensor (Y X : RealTensor) : Prop :=
  ∃ hN : Y.order = X.order,
    ∃ ι : (n : Fin X.order) → Fin (Y.dims (finCongr hN.symm n)) → Fin (X.dims n),
      (∀ n, StrictMono (ι n)) ∧
      ∀ j : ∀ m, Fin (Y.dims m),
        Y.entry j = X.entry (fun n => ι n (j (finCongr hN.symm n)))

theorem isSubtensor_def (Y X : RealTensor) :
    IsSubtensor Y X ↔
      ∃ hN : Y.order = X.order,
        ∃ ι : (n : Fin X.order) → Fin (Y.dims (finCongr hN.symm n)) → Fin (X.dims n),
          (∀ n, StrictMono (ι n)) ∧
          ∀ j : ∀ m, Fin (Y.dims m),
            Y.entry j = X.entry (fun n => ι n (j (finCongr hN.symm n))) := Iff.rfl

theorem IsSubtensor.refl (X : RealTensor) : IsSubtensor X X :=
  ⟨rfl, fun _ => id, fun _ => strictMono_id, fun _ => rfl⟩

theorem IsSubtensor.trans {Z Y X : RealTensor} (hZY : IsSubtensor Z Y) (hYX : IsSubtensor Y X) :
    IsSubtensor Z X := by
  rcases hZY with ⟨hZY_ord, ι₁, hmono₁, he₁⟩
  rcases hYX with ⟨hYX_ord, ι₂, hmono₂, he₂⟩
  have hZX : Z.order = X.order := hZY_ord.trans hYX_ord
  have hfin_eq : ∀ n : Fin X.order,
      finCongr hZX.symm n = finCongr hZY_ord.symm (finCongr hYX_ord.symm n) :=
    fun _ => Fin.ext rfl
  have hidx_eq : ∀ n : Fin X.order,
      Z.dims (finCongr hZX.symm n) = Z.dims (finCongr hZY_ord.symm (finCongr hYX_ord.symm n)) :=
    fun n => congrArg Z.dims (hfin_eq n)
  refine ⟨hZX, fun n j => ι₂ n (ι₁ (finCongr hYX_ord.symm n) (Fin.cast (hidx_eq n) j)), ?_, ?_⟩
  · intro n a b hab
    exact hmono₂ n (hmono₁ (finCongr hYX_ord.symm n) hab)
  · intro j
    rw [he₁ j, he₂]
    congr 1

theorem IsRankOne.subtensor {Y X : RealTensor} (hX : IsRankOne X) (hYX : IsSubtensor Y X)
    (hYne : ¬IsZero Y) : IsRankOne Y := by
  rcases hX with ⟨a, _, hentry⟩
  rcases hYX with ⟨hN, ι, _, he⟩
  have hex_j : ∃ j : ∀ m, Fin (Y.dims m), Y.entry j ≠ 0 := by
    by_contra h
    push Not at h
    exact hYne h
  rcases hex_j with ⟨j0, hj0⟩
  rw [he j0, congr_fun hentry _, Matrix.outerProd_apply] at hj0
  have ha_ne : ∀ n, a n (ι n (j0 (finCongr hN.symm n))) ≠ 0 :=
    fun n => Finset.prod_ne_zero_iff.mp hj0 n (Finset.mem_univ n)
  have hm_eq : ∀ (m : Fin Y.order), finCongr hN.symm (finCongr hN m) = m :=
    fun _ => Fin.ext rfl
  have hcast_m : ∀ (m : Fin Y.order), Y.dims m = Y.dims (finCongr hN.symm (finCongr hN m)) :=
    fun m => congrArg Y.dims (hm_eq m).symm
  let b : (m : Fin Y.order) → Fin (Y.dims m) → ℝ :=
    fun m k => a (finCongr hN m) (ι (finCongr hN m) (Fin.cast (hcast_m m) k))
  refine ⟨b, ?_, ?_⟩
  · intro m hm0
    have hval : b m (j0 m) = 0 := congr_fun hm0 (j0 m)
    have hne := ha_ne (finCongr hN m)
    have harg : Fin.cast (hcast_m m) (j0 m) = j0 (finCongr hN.symm (finCongr hN m)) := by
      apply Fin.ext
      exact (congr_arg (fun k => (j0 k).val) (hm_eq m)).symm
    simp only [b, harg] at hval
    exact hne hval
  · ext j
    rw [he j, congr_fun hentry _, Matrix.outerProd_apply, Matrix.outerProd_apply]
    refine (Equiv.prod_comp (finCongr hN)
      (fun n => a n (ι n (j (finCongr hN.symm n))))).symm.trans ?_
    refine Finset.prod_congr rfl fun m _ => ?_
    have harg : j (finCongr hN.symm (finCongr hN m)) = Fin.cast (hcast_m m) (j m) := by
      apply Fin.ext
      exact congr_arg (fun k => (j k).val) (hm_eq m)
    rw [harg]

/-- Mode permutation of $\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ by
$\pi \in \mathfrak{S}_N$, producing $\mathcal{Y}$ with
$y_{i_1 \cdots i_N} = x_{i_{\pi(1)} \cdots i_{\pi(N)}}$. -/
@[expose]
def permuteModes (X : RealTensor) (π : Equiv.Perm (Fin X.order)) : RealTensor where
  order := X.order
  order_pos := X.order_pos
  dims := fun m => X.dims (π m)
  dims_pos := fun m => X.dims_pos (π m)
  entry := Matrix.permuteModes ℝ π X.entry

@[simp]
theorem permuteModes_order (X : RealTensor) (π : Equiv.Perm (Fin X.order)) :
    (permuteModes X π).order = X.order := rfl

@[simp]
theorem permuteModes_dims (X : RealTensor) (π : Equiv.Perm (Fin X.order)) (m : Fin X.order) :
    (permuteModes X π).dims m = X.dims (π m) := rfl

theorem permuteModes_entry (X : RealTensor) (π : Equiv.Perm (Fin X.order))
    (i : ∀ m : Fin (permuteModes X π).order, Fin ((permuteModes X π).dims m)) :
    (permuteModes X π).entry i =
      X.entry (Equiv.piCongrLeft (fun n => Fin (X.dims n)) π i) :=
  Matrix.permuteModes_apply π X.entry i

theorem permuteModes_refl (X : RealTensor) :
    permuteModes X (Equiv.refl (Fin X.order)) = X := by
  refine RealTensor.ext rfl (heq_of_eq rfl) (heq_of_eq (funext fun i => ?_))
  refine (Matrix.permuteModes_apply (Equiv.refl (Fin X.order)) X.entry i).trans ?_
  congr 1

@[simp]
theorem permuteModes_one (X : RealTensor) :
    permuteModes X (1 : Equiv.Perm (Fin X.order)) = X :=
  permuteModes_refl X

private theorem fin_val_eqRec_dims {N : ℕ} {d : Fin N → ℕ} {k₁ k₂ : Fin N}
    (h : k₁ = k₂) (x : Fin (d k₁)) :
    (@Eq.rec (Fin N) k₁ (fun k _ => Fin (d k)) x k₂ h).val = x.val := by
  subst h; rfl

theorem permuteModes_permuteModes (X : RealTensor) (π₁ π₂ : Equiv.Perm (Fin X.order)) :
    permuteModes (permuteModes X π₁) π₂ = permuteModes X (π₁ * π₂) := by
  refine RealTensor.ext rfl (heq_of_eq rfl)
    (heq_of_eq (funext fun (i : ∀ m : Fin X.order, Fin (X.dims (π₁ (π₂ m)))) => ?_))
  refine (Matrix.permuteModes_apply π₂ (permuteModes X π₁).entry i).trans ?_
  refine (Matrix.permuteModes_apply π₁ X.entry
    (Equiv.piCongrLeft (fun k => Fin (X.dims (π₁ k))) π₂ i)).trans ?_
  refine Eq.trans ?_ (Matrix.permuteModes_apply (π₁ * π₂) X.entry i).symm
  congr 1
  funext (n : Fin X.order)
  apply Fin.ext
  dsimp only [Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.coe_fn_symm_mk]
  simp only [fin_val_eqRec_dims]
  rw [fin_val_eqRec_dims (d := fun k => X.dims (π₁ k))]
  exact (fin_val_eqRec_dims (d := X.dims) ((π₁ * π₂).apply_symm_apply n)
    (i ((π₁ * π₂).symm n))).symm

theorem IsRankOne.permuteModes {X : RealTensor} (hX : IsRankOne X)
    (π : Equiv.Perm (Fin X.order)) :
    IsRankOne (Papers.arxiv_2012_04730.permuteModes X π) := by
  rcases hX with ⟨a, ha, hentry⟩
  let b : (m : Fin X.order) → Fin (X.dims (π m)) → ℝ := fun m => a (π m)
  refine ⟨b, fun m => ha (π m), ?_⟩
  funext (i : ∀ m : Fin X.order, Fin (X.dims (π m)))
  refine (Matrix.permuteModes_apply π X.entry i).trans ?_
  refine Eq.trans ?_ (Matrix.outerProd_apply b i).symm
  rw [hentry, Matrix.outerProd_apply]
  refine (Equiv.prod_comp π
    (fun n => a n (Equiv.piCongrLeft (fun k => Fin (X.dims k)) π i n))).symm.trans ?_
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [b]

@[simp]
theorem isZero_permuteModes_iff (X : RealTensor) (π : Equiv.Perm (Fin X.order)) :
    IsZero (permuteModes X π) ↔ IsZero X := by
  refine ⟨fun h idx => ?_, fun h i => ?_⟩
  · have hi : (permuteModes X π).entry (fun m => idx (π m)) = 0 := h _
    dsimp only [permuteModes] at hi
    rw [Matrix.permuteModes_apply] at hi
    convert hi using 2
    funext n
    apply Fin.ext
    dsimp only [Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.coe_fn_symm_mk]
    exact ((fin_val_eqRec_dims (d := X.dims) (π.apply_symm_apply n)
      (idx (π (π.symm n)))).trans (congrArg (fun k => (idx k).val) (π.apply_symm_apply n))).symm
  · rw [permuteModes_entry]
    exact h _

@[simp]
theorem isRankOne_permuteModes_iff (X : RealTensor) (π : Equiv.Perm (Fin X.order)) :
    IsRankOne (permuteModes X π) ↔ IsRankOne X := by
  refine ⟨fun h => ?_, fun h => h.permuteModes π⟩
  have h1 := h.permuteModes (π⁻¹ : Equiv.Perm (Fin X.order))
  rwa [permuteModes_permuteModes, mul_inv_cancel, permuteModes_one] at h1

/-- Appending a trailing mode of dimension $1$ maps
$\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ to
$\mathcal{X}' \in \mathbb{R}^{I_1 \times \cdots \times I_N \times 1}$. -/
@[expose]
def appendOneDim (X : RealTensor) : RealTensor where
  order := X.order + 1
  order_pos := Nat.succ_pos _
  dims := Fin.snoc (α := fun _ => ℕ) X.dims 1
  dims_pos := fun i => Fin.lastCases (by simp) (fun n => by simp [X.dims_pos n]) i
  entry := fun idx =>
    X.entry (fun n =>
      Fin.cast (Fin.snoc_castSucc (α := fun _ => ℕ) (1 : ℕ) X.dims n) (idx n.castSucc))

@[simp]
theorem appendOneDim_order (X : RealTensor) : (appendOneDim X).order = X.order + 1 := rfl

theorem appendOneDim_dims (X : RealTensor) :
    (appendOneDim X).dims = Fin.snoc (α := fun _ => ℕ) X.dims 1 := rfl

@[simp]
theorem appendOneDim_dims_castSucc (X : RealTensor) (n : Fin X.order) :
    (appendOneDim X).dims n.castSucc = X.dims n :=
  Fin.snoc_castSucc (α := fun _ => ℕ) 1 X.dims n

@[simp]
theorem appendOneDim_dims_last (X : RealTensor) :
    (appendOneDim X).dims (Fin.last X.order) = 1 :=
  Fin.snoc_last (α := fun _ => ℕ) 1 X.dims

@[simp]
theorem appendOneDim_entry (X : RealTensor)
    (idx : ∀ m : Fin (X.order + 1), Fin ((appendOneDim X).dims m)) :
    (appendOneDim X).entry idx =
      X.entry fun n => Fin.cast (appendOneDim_dims_castSucc X n) (idx n.castSucc) := rfl

/-- Convert a tensor $\mathcal{X}$ with two modes $n_1, n_2$ into a matrix
$\mathbf{A} \in \mathbb{R}^{I_{n_1} \times I_{n_2}}$ by fixing all other coordinates to $0$. -/
@[expose]
def sliceMatrix (X : RealTensor) (n₁ n₂ : Fin X.order) :
    Matrix (Fin (X.dims n₁)) (Fin (X.dims n₂)) ℝ :=
  Matrix.of fun i j =>
    X.entry fun n =>
      if h1 : n = n₁ then h1 ▸ i
      else if h2 : n = n₂ then h2 ▸ j
      else ⟨0, X.dims_pos n⟩

@[simp]
theorem sliceMatrix_apply (X : RealTensor) (n₁ n₂ : Fin X.order)
    (i : Fin (X.dims n₁)) (j : Fin (X.dims n₂)) :
    sliceMatrix X n₁ n₂ i j =
      X.entry fun n =>
        if h1 : n = n₁ then h1 ▸ i
        else if h2 : n = n₂ then h2 ▸ j
        else ⟨0, X.dims_pos n⟩ := rfl

/-- $\mathbf{A} \in \mathbb{R}^{m \times k}$ is a *submatrix* of $\mathcal{X}$ if there is a
subtensor $\mathcal{Y}$ of $\mathcal{X}$ with $J_n = 1$ outside two modes $n_1 < n_2$ (or $N = 1$
with $J_1 \times 1$ or $1 \times J_1$) whose associated matrix equals $\mathbf{A}$. -/
def IsSubmatrixOf {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (X : RealTensor) : Prop :=
  ∃ Y : RealTensor, IsSubtensor Y X ∧
    ((∃ (hN : Y.order = 1) (hm : m = Y.dims ⟨0, Y.order_pos⟩) (_hk : k = 1),
        ∀ (i : Fin m) (j : Fin k),
          A i j = Y.entry fun n =>
            have hn : n = ⟨0, Y.order_pos⟩ :=
              Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq n.isLt hN)))
            hn ▸ (hm ▸ i)) ∨
     (∃ (hN : Y.order = 1) (_hm : m = 1) (hk : k = Y.dims ⟨0, Y.order_pos⟩),
        ∀ (i : Fin m) (j : Fin k),
          A i j = Y.entry fun n =>
            have hn : n = ⟨0, Y.order_pos⟩ :=
              Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq n.isLt hN)))
            hn ▸ (hk ▸ j)) ∨
     (∃ (n₁ n₂ : Fin Y.order) (_hne : n₁ < n₂)
        (hm : m = Y.dims n₁) (hk : k = Y.dims n₂),
        (∀ n, n ≠ n₁ → n ≠ n₂ → Y.dims n = 1) ∧
        ∀ (i : Fin m) (j : Fin k),
          A i j = sliceMatrix Y n₁ n₂ (hm ▸ i) (hk ▸ j)))

theorem isSubmatrixOf_def {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (X : RealTensor) :
    IsSubmatrixOf A X ↔
      ∃ Y : RealTensor, IsSubtensor Y X ∧
        ((∃ (hN : Y.order = 1) (hm : m = Y.dims ⟨0, Y.order_pos⟩) (_hk : k = 1),
            ∀ (i : Fin m) (j : Fin k),
              A i j = Y.entry fun n =>
                have hn : n = ⟨0, Y.order_pos⟩ :=
                  Fin.ext
                    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq n.isLt hN)))
                hn ▸ (hm ▸ i)) ∨
         (∃ (hN : Y.order = 1) (_hm : m = 1) (hk : k = Y.dims ⟨0, Y.order_pos⟩),
            ∀ (i : Fin m) (j : Fin k),
              A i j = Y.entry fun n =>
                have hn : n = ⟨0, Y.order_pos⟩ :=
                  Fin.ext
                    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq n.isLt hN)))
                hn ▸ (hk ▸ j)) ∨
         (∃ (n₁ n₂ : Fin Y.order) (_hne : n₁ < n₂)
            (hm : m = Y.dims n₁) (hk : k = Y.dims n₂),
            (∀ n, n ≠ n₁ → n ≠ n₂ → Y.dims n = 1) ∧
            ∀ (i : Fin m) (j : Fin k),
              A i j = sliceMatrix Y n₁ n₂ (hm ▸ i) (hk ▸ j))) := Iff.rfl

/-- Embed an $I_1 \times I_2$ matrix $\mathbf{A}$ ($I_1, I_2 \ge 1$) as an order-$N$ tensor
$\mathcal{X} \in \mathbb{R}^{I_1 \times I_2 \times 1 \times \cdots \times 1}$ ($N \ge 2$). -/
@[expose]
def embedMatrix {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ) : RealTensor where
  order := N
  order_pos := by omega
  dims := fun n => if n.val = 0 then I₁ else if n.val = 1 then I₂ else 1
  dims_pos := fun n => by split_ifs <;> omega
  entry := fun idx =>
    let n0 : Fin N := ⟨0, by omega⟩
    let n1 : Fin N := ⟨1, by omega⟩
    let i0 : Fin I₁ := Fin.cast rfl (idx n0)
    let i1 : Fin I₂ := Fin.cast rfl (idx n1)
    A i0 i1

@[simp]
theorem embedMatrix_order {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    (embedMatrix hI₁ hI₂ N hN A).order = N := rfl

theorem embedMatrix_dims {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ) (n : Fin (embedMatrix hI₁ hI₂ N hN A).order) :
    (embedMatrix hI₁ hI₂ N hN A).dims n =
      if n.val = 0 then I₁ else if n.val = 1 then I₂ else 1 := rfl

@[simp]
theorem embedMatrix_dims_zero {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    (embedMatrix hI₁ hI₂ N hN A).dims ⟨0, by rw [embedMatrix_order]; omega⟩ = I₁ := rfl

@[simp]
theorem embedMatrix_dims_one {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    (embedMatrix hI₁ hI₂ N hN A).dims ⟨1, by rw [embedMatrix_order]; omega⟩ = I₂ := rfl

theorem embedMatrix_dims_ge {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ) {n : Fin (embedMatrix hI₁ hI₂ N hN A).order}
    (hn : 2 ≤ n.val) :
    (embedMatrix hI₁ hI₂ N hN A).dims n = 1 := by
  rw [embedMatrix_dims]
  split_ifs <;> omega

theorem embedMatrix_entry {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (N : ℕ) (hN : 2 ≤ N)
    (A : Matrix (Fin I₁) (Fin I₂) ℝ)
    (idx : ∀ n : Fin (embedMatrix hI₁ hI₂ N hN A).order,
      Fin ((embedMatrix hI₁ hI₂ N hN A).dims n)) :
    (embedMatrix hI₁ hI₂ N hN A).entry idx =
      A (Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A)
          (idx ⟨0, by rw [embedMatrix_order]; omega⟩))
        (Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A)
          (idx ⟨1, by rw [embedMatrix_order]; omega⟩)) := rfl

@[simp]
theorem sliceMatrix_embedMatrix {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (N : ℕ) (hN : 2 ≤ N) (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    sliceMatrix (embedMatrix hI₁ hI₂ N hN A)
      ⟨0, by rw [embedMatrix_order]; omega⟩
      ⟨1, by rw [embedMatrix_order]; omega⟩ = A := by
  ext i j
  rw [sliceMatrix_apply, embedMatrix_entry]
  have h10 : (⟨1, by rw [embedMatrix_order]; omega⟩ : Fin (embedMatrix hI₁ hI₂ N hN A).order) ≠
      ⟨0, by rw [embedMatrix_order]; omega⟩ := by
    simp [Fin.ext_iff]
  simp only [↓reduceDIte, h10]
  rfl

theorem eq_embedMatrix_sliceMatrix {X : RealTensor} (hN : 2 ≤ X.order)
    (h1 : ∀ n : Fin X.order, 2 ≤ n.val → X.dims n = 1) :
    X = embedMatrix (X.dims_pos ⟨0, by omega⟩) (X.dims_pos ⟨1, by omega⟩) X.order hN
      (sliceMatrix X ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  refine realTensor_ext (embedMatrix_order (X.dims_pos ⟨0, by omega⟩) (X.dims_pos ⟨1, by omega⟩)
    X.order hN (sliceMatrix X ⟨0, by omega⟩ ⟨1, by omega⟩)).symm (fun n => ?_) (fun idx => ?_)
  · rw [embedMatrix_dims]
    simp only [finCongr_apply, Fin.val_cast]
    split_ifs with h0 h1'
    · congr 1; exact Fin.ext h0
    · congr 1; exact Fin.ext h1'
    · exact h1 n (by omega)
  · rw [embedMatrix_entry, sliceMatrix_apply]
    congr 1
    funext n
    by_cases hn0 : n = ⟨0, by omega⟩
    · subst hn0
      simp only [↓reduceDIte]
      apply Fin.ext
      rfl
    · by_cases hn1 : n = ⟨1, by omega⟩
      · subst hn1
        have hne10 : (⟨1, by omega⟩ : Fin X.order) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        simp only [hne10, ↓reduceDIte]
        apply Fin.ext
        rfl
      · have hge2 : 2 ≤ n.val := by
          have h0v : n.val ≠ 0 := fun h => hn0 (Fin.ext h)
          have h1v : n.val ≠ 1 := fun h => hn1 (Fin.ext h)
          omega
        have hdim1 : X.dims n = 1 := h1 n hge2
        simp only [hn0, hn1, ↓reduceDIte]
        apply Fin.ext
        have hlt1 : (idx n).val < 1 := hdim1 ▸ (idx n).isLt
        omega

end Papers.arxiv_2012_04730
