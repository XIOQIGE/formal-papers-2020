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

public import Papers.arxiv_2012_04730.Defs
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

/-!
# Mode-$n$ Unfolding, Mode Products, and the Tucker Operator

Formalizes the matricization (mode-$n$ unfolding), mode-$n$ matrix product, Tucker operator, and
Proposition 2.1 (`prop:unfold`, Kolda 2006 Proposition 3.7(c)) from Section 2 (`sec:background`) of
Wayne W. Wheeler, *An Axiomatic Approach to Tensor Rank Functions* (`arXiv:2012.04730`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `modeUnfold`: mode-$n$ unfolding $\mathbf{X}_{(n)}$ of a real tensor $\mathcal{X}$.
- `koldaColEquiv`, `koldaModeUnfold`: Kolda's colexicographic column bijection and ordered
  mode-$n$ unfolding matrix, with rank invariance `koldaModeUnfold_rank`.
- `modeMul`: mode-$n$ matrix product $\mathcal{X} \times_n \mathbf{A}$, with distinct-mode
  commutativity `modeMul_comm` and same-mode associativity `modeMul_modeMul`.
- `tucker`: the Tucker operator
  $\llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots, \mathbf{A}^{(N)} \rrbracket$.
- `modeUnfold_tucker`, `tucker_iff_forall_modeUnfold_eq`, `tucker_iff_exists_modeUnfold_eq`:
  Proposition 2.1 characterizing the Tucker operator via mode-$n$ unfoldings.
-/

public section

namespace Papers.arxiv_2012_04730

open scoped Matrix

/-! ### 1. Mode-$n$ unfolding -/

/-- The mode-$n$ unfolding $\mathbf{X}_{(n)}$ of a tensor
$\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$, whose rows are indexed by
`Fin (X.dims n)` and whose columns are indexed by the complementary multi-indices
$(i_k)_{k \ne n}$. -/
@[expose]
def modeUnfold (X : RealTensor) (n : Fin X.order) :
    Matrix (Fin (X.dims n)) ((j : {j : Fin X.order // j ≠ n}) → Fin (X.dims j.1)) ℝ :=
  Matrix.modeUnfold n X.entry

theorem modeUnfold_def (X : RealTensor) (n : Fin X.order) :
    modeUnfold X n = Matrix.modeUnfold n X.entry := rfl

@[simp]
theorem modeUnfold_apply (X : RealTensor) (n : Fin X.order) (i : Fin (X.dims n))
    (rest : (j : {j : Fin X.order // j ≠ n}) → Fin (X.dims j.1)) :
    modeUnfold X n i rest = X.entry fun j => if h : j = n then h ▸ i else rest ⟨j, h⟩ := rfl

/-- The element at position $(i_1, \dots, i_N)$ of $\mathcal{X}$ appears at position
$(i_n, (i_k)_{k \ne n})$ of $\mathbf{X}_{(n)}$. -/
theorem modeUnfold_apply_index (X : RealTensor) (n : Fin X.order)
    (idx : ∀ m, Fin (X.dims m)) :
    modeUnfold X n (idx n) (fun j : {j : Fin X.order // j ≠ n} => idx j.1) = X.entry idx := by
  rw [modeUnfold_apply]
  congr 1
  funext j
  by_cases hj : j = n
  · subst hj; simp
  · simp [hj]

/-- Each column of $\mathbf{X}_{(n)}$ is the mode-$n$ fiber obtained by fixing all coordinates
other than mode $n$. -/
theorem modeUnfold_col (X : RealTensor) (n : Fin X.order)
    (rest : (j : {j : Fin X.order // j ≠ n}) → Fin (X.dims j.1)) (i : Fin (X.dims n)) :
    (modeUnfold X n).col rest i =
      X.entry fun j => if h : j = n then h ▸ i else rest ⟨j, h⟩ := rfl

@[simp]
theorem modeUnfold_zeroTensor (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ n, 0 < dims n)
    (n : Fin N) :
    modeUnfold (zeroTensor N hN dims hdims) n = 0 := by
  ext i rest
  rfl

theorem modeUnfold_eq_zero_iff (X : RealTensor) (n : Fin X.order) :
    modeUnfold X n = 0 ↔ IsZero X := by
  refine ⟨fun h => (isZero_def X).mpr fun idx => ?_, fun h => ?_⟩
  · rw [← modeUnfold_apply_index X n idx, h]
    rfl
  · ext i rest
    rw [modeUnfold_apply, Matrix.zero_apply]
    exact h.entry_eq _

@[simp]
theorem modeUnfold_smulTensor (α : ℝ) (X : RealTensor) (n : Fin X.order) :
    modeUnfold (smulTensor α X) n = α • modeUnfold X n := by
  ext i rest
  rfl

/-- Kolda's colexicographic column indexing bijection
$((i_k)_{k \ne n}) \mapsto \sum_{k \ne n} i_k \prod_{m < k,\, m \ne n} I_m$
mapping complementary multi-indices onto `Fin (∏ k ≠ n, I_k)`. -/
@[expose]
def koldaColEquiv {N : ℕ} (dims : Fin N → ℕ) (n : Fin N) :
    ((k : {k : Fin N // k ≠ n}) → Fin (dims k.1)) ≃
      Fin (∏ k : {k : Fin N // k ≠ n}, dims k.1) :=
  let e : {k : Fin N // k ≠ n} ≃o Fin (Fintype.card {k : Fin N // k ≠ n}) :=
    (Fintype.orderIsoFinOfCardEq {k : Fin N // k ≠ n} rfl).symm
  ((Equiv.piCongrLeft' (fun k : {k : Fin N // k ≠ n} => Fin (dims k.1)) e.toEquiv).trans
    finPiFinEquiv).trans
    (finCongr (Equiv.prod_comp e.symm.toEquiv (fun k : {k : Fin N // k ≠ n} => dims k.1)))

/-- Explicit mixed-radix formula for Kolda's column index $j$ (0-indexed version of
$j = 1 + \sum_{k \ne n} (i_k - 1) J_k$ with $J_k = \prod_{1 \le m < k,\, m \ne n} I_m$). -/
theorem val_koldaColEquiv {N : ℕ} (dims : Fin N → ℕ) (n : Fin N)
    (i : (k : {k : Fin N // k ≠ n}) → Fin (dims k.1)) :
    (koldaColEquiv dims n i : ℕ) =
      ∑ k : {k : Fin N // k ≠ n},
        (i k : ℕ) * ∏ m ∈ Finset.univ.filter (· < k), dims m.1 := by
  let e : {k : Fin N // k ≠ n} ≃o Fin (Fintype.card {k : Fin N // k ≠ n}) :=
    (Fintype.orderIsoFinOfCardEq {k : Fin N // k ≠ n} rfl).symm
  let y : (r : Fin (Fintype.card {k : Fin N // k ≠ n})) → Fin (dims (e.symm r).1) :=
    fun r => i (e.symm r)
  have hval : (koldaColEquiv dims n i : ℕ) = (finPiFinEquiv y : ℕ) := rfl
  rw [hval, ← Matrix.colMajorEquiv_def, Matrix.val_colMajorEquiv]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun k => ?_).symm
  have hy : (y (e.toEquiv k) : ℕ) = (i k : ℕ) := by
    dsimp only [y, OrderIso.coe_toEquiv]
    rw [e.symm_apply_apply]
  rw [hy]
  congr 1
  have hp :
      (∏ m ∈ Finset.univ.filter (· < k), dims m.1) =
        ∏ j : Fin (e k), dims (e.symm (Fin.castLE (e k).is_lt.le j)).1 := by
    refine Finset.prod_bij
      (fun (m : {k : Fin N // k ≠ n}) (hm : m ∈ Finset.univ.filter (· < k)) =>
        (⟨(e m).1, e.strictMono ((Finset.mem_filter.mp hm).2)⟩ : Fin (e k)))
      (fun _ _ => Finset.mem_univ _)
      (fun m₁ _ m₂ _ h => e.injective (Fin.ext (congr_arg (fun x : Fin (e k) => x.val) h)))
      (fun s _ => ⟨e.symm (Fin.castLE (e k).is_lt.le s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          e.strictMono.lt_iff_lt.mp (by rw [e.apply_symm_apply]; exact s.2)⟩,
        Fin.ext (by simp [e.apply_symm_apply])⟩)
      (fun m hm => ?_)
    have hcast : Fin.castLE (e k).is_lt.le
        (⟨(e m).1, e.strictMono ((Finset.mem_filter.mp hm).2)⟩ : Fin (e k)) =
        e m := Fin.ext rfl
    rw [hcast, e.symm_apply_apply]
  exact hp

/-- Kolda's ordered mode-$n$ unfolding matrix $\mathbf{X}_{(n)} \in \mathbb{R}^{I_n \times J_n}$
with $J_n = \prod_{k \ne n} I_k$. -/
@[expose]
def koldaModeUnfold (X : RealTensor) (n : Fin X.order) :
    Matrix (Fin (X.dims n)) (Fin (∏ k : {k : Fin X.order // k ≠ n}, X.dims k.1)) ℝ :=
  (modeUnfold X n).reindex (Equiv.refl _) (koldaColEquiv X.dims n)

theorem koldaModeUnfold_def (X : RealTensor) (n : Fin X.order) :
    koldaModeUnfold X n = (modeUnfold X n).reindex (Equiv.refl _) (koldaColEquiv X.dims n) := rfl

@[simp]
theorem koldaModeUnfold_apply (X : RealTensor) (n : Fin X.order) (i : Fin (X.dims n))
    (j : Fin (∏ k : {k : Fin X.order // k ≠ n}, X.dims k.1)) :
    koldaModeUnfold X n i j = modeUnfold X n i ((koldaColEquiv X.dims n).symm j) := rfl

theorem koldaModeUnfold_apply_index (X : RealTensor) (n : Fin X.order)
    (idx : ∀ m, Fin (X.dims m)) :
    koldaModeUnfold X n (idx n) (koldaColEquiv X.dims n fun j => idx j.1) = X.entry idx := by
  rw [koldaModeUnfold_apply, Equiv.symm_apply_apply]
  exact modeUnfold_apply_index X n idx

/-- Kolda's column ordering preserves matrix rank. -/
theorem koldaModeUnfold_rank (X : RealTensor) (n : Fin X.order) :
    (koldaModeUnfold X n).rank = (modeUnfold X n).rank :=
  Matrix.rank_reindex (Equiv.refl _) (koldaColEquiv X.dims n) _

/-! ### 2. Mode-$n$ matrix product -/

/-- The mode-$n$ matrix product $\mathcal{X} \times_n \mathbf{A}$ of a tensor
$\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ with a matrix
$\mathbf{A} \in \mathbb{R}^{J \times I_n}$ ($J \ge 1$). -/
@[expose]
def modeMul (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) : RealTensor where
  order := X.order
  order_pos := X.order_pos
  dims := Function.update X.dims n J
  dims_pos := fun m => by
    by_cases hm : m = n
    · subst hm; simpa using hJ
    · simpa [hm] using X.dims_pos m
  entry := Matrix.modeProd n A X.entry

theorem modeMul_def (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    modeMul X n hJ A =
      { order := X.order
        order_pos := X.order_pos
        dims := Function.update X.dims n J
        dims_pos := fun m => by
          by_cases hm : m = n
          · subst hm; simpa using hJ
          · simpa [hm] using X.dims_pos m
        entry := Matrix.modeProd n A X.entry } := rfl

@[simp]
theorem modeMul_order (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    (modeMul X n hJ A).order = X.order := rfl

@[simp]
theorem modeMul_dims (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    (modeMul X n hJ A).dims = Function.update X.dims n J := rfl

@[simp]
theorem modeMul_dims_self (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    (modeMul X n hJ A).dims n = J := by
  rw [modeMul_dims]
  exact Function.update_self n J X.dims

@[simp]
theorem modeMul_dims_ne (X : RealTensor) {m n : Fin X.order} (hmn : m ≠ n) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    (modeMul X n hJ A).dims m = X.dims m := by
  rw [modeMul_dims]
  exact Function.update_of_ne hmn J X.dims

theorem modeMul_entry_eq_modeProd (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    (modeMul X n hJ A).entry = Matrix.modeProd n A X.entry := rfl

@[simp]
theorem modeMul_entry (X : RealTensor) (n : Fin X.order) {J : ℕ} (hJ : 0 < J)
    (A : Matrix (Fin J) (Fin (X.dims n)) ℝ)
    (i : ∀ m, Fin ((modeMul X n hJ A).dims m)) :
    (modeMul X n hJ A).entry i =
      ∑ s : Fin (X.dims n),
        X.entry (Matrix.updateModeIndex n i s) *
          A (Fin.cast (Function.update_self n J X.dims) (i n)) s :=
  (Matrix.modeProd_apply n A X.entry i).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Distinct-mode commutativity: for $m \ne n$,
$\mathcal{X} \times_m \mathbf{B} \times_n \mathbf{A} =
\mathcal{X} \times_n \mathbf{A} \times_m \mathbf{B}$. -/
theorem modeMul_comm (X : RealTensor) {m n : Fin X.order} (hmn : m ≠ n)
    {J₁ J₂ : ℕ} (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (B : Matrix (Fin J₁) (Fin (X.dims m)) ℝ) (A : Matrix (Fin J₂) (Fin (X.dims n)) ℝ) :
    modeMul (modeMul X m hJ₁ B) n hJ₂
        (A.submatrix id (Fin.cast (modeMul_dims_ne X hmn.symm hJ₁ B))) =
      modeMul (modeMul X n hJ₂ A) m hJ₁
        (B.submatrix id (Fin.cast (modeMul_dims_ne X hmn hJ₂ A))) := by
  dsimp only [modeMul]
  exact realTensor_ext_same_order (Function.update_comm hmn J₁ J₂ X.dims)
    (Matrix.modeProd_modeProd_comm hmn B A X.entry)

/-- Same-mode associativity:
$\mathcal{X} \times_n \mathbf{B} \times_n \mathbf{A} = \mathcal{X} \times_n (\mathbf{A}\mathbf{B})$.
-/
theorem modeMul_modeMul (X : RealTensor) (n : Fin X.order) {J₁ J₂ : ℕ} (hJ₁ : 0 < J₁)
    (hJ₂ : 0 < J₂) (B : Matrix (Fin J₁) (Fin (X.dims n)) ℝ) (A : Matrix (Fin J₂) (Fin J₁) ℝ) :
    modeMul (modeMul X n hJ₁ B) n hJ₂
        (A.submatrix id (Fin.cast (modeMul_dims_self X n hJ₁ B))) =
      modeMul X n hJ₂ (A * B) := by
  dsimp only [modeMul]
  exact realTensor_ext_same_order (Function.update_idem J₁ J₂ X.dims)
    (Matrix.modeProd_modeProd_same n B A X.entry)

@[simp]
theorem modeMul_zeroTensor (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ m, 0 < dims m)
    (n : Fin N) {J : ℕ} (hJ : 0 < J) (A : Matrix (Fin J) (Fin (dims n)) ℝ) :
    modeMul (zeroTensor N hN dims hdims) n hJ A =
      zeroTensor N hN (Function.update dims n J)
        (modeMul (zeroTensor N hN dims hdims) n hJ A).dims_pos := by
  refine realTensor_ext rfl (fun _ => rfl) fun idx => ?_
  have hm := modeMul_entry (zeroTensor N hN dims hdims) n hJ A idx
  have hr : (zeroTensor N hN (Function.update dims n J)
      (modeMul (zeroTensor N hN dims hdims) n hJ A).dims_pos).entry
        (fun k => Fin.cast rfl (idx (finCongr rfl k))) = 0 :=
    zeroTensor_entry _ _ _ _ _
  refine hm.trans ((Finset.sum_eq_zero fun s _ => ?_).trans hr.symm)
  exact (congrArg (· * _) (zeroTensor_entry N hN dims hdims _)).trans (zero_mul _)

theorem modeMul_isZero_of_isZero {X : RealTensor} (hX : IsZero X) (n : Fin X.order)
    {J : ℕ} (hJ : 0 < J) (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    IsZero (modeMul X n hJ A) := by
  rw [isZero_def]
  intro idx
  rw [modeMul_entry]
  simp [hX.entry_eq]

@[simp]
theorem modeMul_smulTensor (α : ℝ) (X : RealTensor) (n : Fin X.order)
    {J : ℕ} (hJ : 0 < J) (A : Matrix (Fin J) (Fin (X.dims n)) ℝ) :
    modeMul (smulTensor α X) n hJ A = smulTensor α (modeMul X n hJ A) := by
  refine realTensor_ext rfl (fun _ => rfl) fun idx => ?_
  have hm1 := modeMul_entry (smulTensor α X) n hJ A idx
  have hm2 := modeMul_entry X n hJ A idx
  have hs : (smulTensor α (modeMul X n hJ A)).entry
      (fun k => Fin.cast rfl (idx (finCongr rfl k))) =
      α * (modeMul X n hJ A).entry idx :=
    smulTensor_entry α (modeMul X n hJ A) idx
  refine hm1.trans (Eq.trans ?_ (hs.trans (congrArg (α * ·) hm2)).symm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (congrArg (· * _) (smulTensor_entry α X _)).trans (mul_assoc _ _ _)

/-! ### 3. The Tucker operator -/

/-- The Tucker operator
$\llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots, \mathbf{A}^{(N)} \rrbracket$
multiplying $\mathcal{X} \in \mathbb{R}^{I_1 \times \cdots \times I_N}$ along every mode
$1 \le n \le N$ by $\mathbf{A}^{(n)} \in \mathbb{R}^{J_n \times I_n}$. -/
@[expose]
def tucker (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) : RealTensor where
  order := X.order
  order_pos := X.order_pos
  dims := J
  dims_pos := hJ
  entry := Matrix.multilinearContract A X.entry

theorem tucker_def (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    tucker X hJ A =
      { order := X.order
        order_pos := X.order_pos
        dims := J
        dims_pos := hJ
        entry := Matrix.multilinearContract A X.entry } := rfl

@[simp]
theorem tucker_order (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    (tucker X hJ A).order = X.order := rfl

@[simp]
theorem tucker_dims (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    (tucker X hJ A).dims = J := rfl

theorem tucker_entry_eq_multilinearContract (X : RealTensor) {J : Fin X.order → ℕ}
    (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    (tucker X hJ A).entry = Matrix.multilinearContract A X.entry := rfl

@[simp]
theorem tucker_entry (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (i : ∀ n, Fin (J n)) :
    (tucker X hJ A).entry i =
      ∑ θ : ∀ n, Fin (X.dims n), (∏ n : Fin X.order, A n (i n) (θ n)) * X.entry θ :=
  Matrix.multilinearContract_apply A X.entry i

/-- Sequential mode-by-mode product agrees with the Tucker operator
$\llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots, \mathbf{A}^{(N)} \rrbracket =
\mathcal{X} \times_1 \mathbf{A}^{(1)} \times_2 \cdots \times_N \mathbf{A}^{(N)}$. -/
theorem tucker_entry_eq_seqModeProd (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    Matrix.castDimTensor (Matrix.seqModeProdDim_self X.dims J)
        (Matrix.seqModeProd A X.entry X.order le_rfl) =
      (tucker X hJ A).entry :=
  Matrix.seqModeProd_eq_multilinearContract A X.entry

@[simp]
theorem tucker_one (X : RealTensor) :
    tucker X X.dims_pos (fun n => (1 : Matrix (Fin (X.dims n)) (Fin (X.dims n)) ℝ)) = X := by
  refine realTensor_ext rfl (fun _ => rfl) fun idx => ?_
  have h := congrFun (Matrix.multilinearContract_one X.entry) idx
  exact h.trans (by congr 1)

theorem tucker_tucker (X : RealTensor) {J K : Fin X.order → ℕ}
    (hJ : ∀ n, 0 < J n) (hK : ∀ n, 0 < K n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (B : (n : Fin X.order) → Matrix (Fin (K n)) (Fin (J n)) ℝ) :
    tucker (tucker X hJ A) hK B = tucker X hK (fun n => B n * A n) := by
  refine realTensor_ext rfl (fun _ => rfl) fun idx => ?_
  have h := congrFun (Matrix.multilinearContract_multilinearContract B A X.entry) idx
  exact h.trans (by congr 1)

@[simp]
theorem tucker_zeroTensor (N : ℕ) (hN : 0 < N) (dims : Fin N → ℕ) (hdims : ∀ n, 0 < dims n)
    {J : Fin N → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin N) → Matrix (Fin (J n)) (Fin (dims n)) ℝ) :
    tucker (zeroTensor N hN dims hdims) hJ A = zeroTensor N hN J hJ := by
  refine realTensor_ext rfl (fun _ => rfl) fun idx => ?_
  have ht := tucker_entry (zeroTensor N hN dims hdims) hJ A idx
  have hr : (zeroTensor N hN J hJ).entry (fun k => Fin.cast rfl (idx (finCongr rfl k))) = 0 :=
    zeroTensor_entry N hN J hJ _
  refine ht.trans ((Finset.sum_eq_zero fun θ _ => ?_).trans hr.symm)
  exact (congrArg (_ * ·) (zeroTensor_entry N hN dims hdims θ)).trans (mul_zero _)

theorem tucker_isZero_of_isZero {X : RealTensor} (hX : IsZero X)
    {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    IsZero (tucker X hJ A) := by
  rw [isZero_def]
  intro idx
  refine (tucker_entry X hJ A idx).trans ?_
  simp [hX.entry_eq]

@[simp]
theorem tucker_smulTensor (α : ℝ) (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    tucker (smulTensor α X) hJ A = smulTensor α (tucker X hJ A) := by
  refine realTensor_ext rfl (fun _ => rfl) fun idx => ?_
  have ht1 := tucker_entry (smulTensor α X) hJ A idx
  have ht2 := tucker_entry X hJ A idx
  have hs : (smulTensor α (tucker X hJ A)).entry
      (fun k => Fin.cast rfl (idx (finCongr rfl k))) =
      α * (tucker X hJ A).entry idx :=
    smulTensor_entry α (tucker X hJ A) idx
  refine ht1.trans (Eq.trans ?_ (hs.trans (congrArg (α * ·) ht2)).symm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  exact (congrArg (_ * ·) (smulTensor_entry α X θ)).trans (mul_left_comm _ α _)

/-- Applying the Tucker operator to a rank-one tensor yields either a rank-one tensor or the zero
tensor. -/
theorem tucker_isRankOne_or_isZero {X : RealTensor} (hX : IsRankOne X)
    {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) :
    IsRankOne (tucker X hJ A) ∨ IsZero (tucker X hJ A) := by
  rw [isRankOne_iff_prod] at hX
  rcases hX with ⟨a, _, hentry_prod⟩
  have hentry : X.entry = Matrix.outerProd a := funext fun idx =>
    (hentry_prod idx).trans (Matrix.outerProd_apply a idx).symm
  by_cases hall : ∀ n, (A n *ᵥ a n) ≠ 0
  · refine Or.inl
      ((isRankOne_iff_prod (tucker X hJ A)).mpr ⟨fun n => A n *ᵥ a n, hall, fun i => ?_⟩)
    have h1 := congrFun (Matrix.multilinearContract_outerProd A a) i
    rw [← hentry] at h1
    exact h1.trans (Matrix.outerProd_apply (fun n => A n *ᵥ a n) i)
  · push Not at hall
    rcases hall with ⟨n₀, hn₀⟩
    refine Or.inr ((isZero_def _).mpr fun i => ?_)
    have h1 := congrFun (Matrix.multilinearContract_outerProd A a) i
    rw [← hentry] at h1
    refine h1.trans ((Matrix.outerProd_apply (fun n => A n *ᵥ a n) i).trans ?_)
    exact Finset.prod_eq_zero (Finset.mem_univ n₀) (congr_fun hn₀ (i n₀))

/-! ### 4. Proposition 2.1 (`prop:unfold`, Kolda 2006 Proposition 3.7(c)) -/

/-- **Proposition 2.1 (`(1) → (2)`, Kolda 2006 Proposition 3.7(c))**:
For $\mathcal{Y} = \llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots, \mathbf{A}^{(N)} \rrbracket$,
the mode-$n$ unfolding satisfies
$\mathbf{Y}_{(n)} = \mathbf{A}^{(n)} \mathbf{X}_{(n)}
(\bigotimes_{j \ne n} \mathbf{A}^{(j)})^{\mathsf{T}}$. -/
theorem modeUnfold_tucker (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) (n : Fin X.order) :
    modeUnfold (tucker X hJ A) n =
      A n * modeUnfold X n *
        (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ :=
  Matrix.modeUnfold_multilinearContract n A X.entry

/-- Mode-$n$ unfolding rank cannot increase under the Tucker operator. -/
theorem rank_modeUnfold_tucker_le (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ) (n : Fin X.order) :
    (modeUnfold (tucker X hJ A) (finCongr (tucker_order X hJ A).symm n)).rank ≤
      (modeUnfold X n).rank := by
  have h : modeUnfold (tucker X hJ A) (finCongr (tucker_order X hJ A).symm n) =
      A n * modeUnfold X n *
        (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ :=
    modeUnfold_tucker X hJ A n
  rw [h]
  exact ((A n * modeUnfold X n).rank_mul_le_left
    (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ).trans
    ((A n).rank_mul_le_right _)

/-- Mode-$n$ unfolding of a tensor $\mathcal{Y}$ of order $N$ and dimensions $J_1, \dots, J_N$,
reindexed cleanly to `Matrix (Fin (J n)) ((j : {j : Fin N // j ≠ n}) → Fin (J j.1)) ℝ`. -/
@[expose]
def reindexedModeUnfold {N : ℕ} {J : Fin N → ℕ} (Y : RealTensor) (hord : Y.order = N)
    (hdims : ∀ n : Fin N, Y.dims (finCongr hord.symm n) = J n) (n : Fin N) :
    Matrix (Fin (J n)) ((j : {j : Fin N // j ≠ n}) → Fin (J j.1)) ℝ :=
  Matrix.of fun i rest =>
    Y.entry fun m =>
      let n' : Fin N := finCongr hord m
      have hm : finCongr hord.symm n' = m := Fin.ext rfl
      Fin.cast (congrArg Y.dims hm)
        (Fin.cast (hdims n').symm
          (if h : n' = n then h ▸ i else rest ⟨n', h⟩))

theorem reindexedModeUnfold_def {N : ℕ} {J : Fin N → ℕ} (Y : RealTensor) (hord : Y.order = N)
    (hdims : ∀ n : Fin N, Y.dims (finCongr hord.symm n) = J n) (n : Fin N) :
    reindexedModeUnfold Y hord hdims n =
      Matrix.of fun i rest =>
        Y.entry fun m =>
          let n' : Fin N := finCongr hord m
          have hm : finCongr hord.symm n' = m := Fin.ext rfl
          Fin.cast (congrArg Y.dims hm)
            (Fin.cast (hdims n').symm
              (if h : n' = n then h ▸ i else rest ⟨n', h⟩)) := rfl

@[simp]
theorem reindexedModeUnfold_apply {N : ℕ} {J : Fin N → ℕ} (Y : RealTensor) (hord : Y.order = N)
    (hdims : ∀ n : Fin N, Y.dims (finCongr hord.symm n) = J n) (n : Fin N)
    (i : Fin (J n)) (rest : (j : {j : Fin N // j ≠ n}) → Fin (J j.1)) :
    reindexedModeUnfold Y hord hdims n i rest =
      Y.entry fun m =>
        let n' : Fin N := finCongr hord m
        have hm : finCongr hord.symm n' = m := Fin.ext rfl
        Fin.cast (congrArg Y.dims hm)
          (Fin.cast (hdims n').symm
            (if h : n' = n then h ▸ i else rest ⟨n', h⟩)) := rfl

theorem reindexedModeUnfold_of_rfl (Y : RealTensor) (n : Fin Y.order) :
    reindexedModeUnfold Y rfl (fun _ => rfl) n = modeUnfold Y n := by
  ext i rest
  rfl

theorem reindexedModeUnfold_tucker (X : RealTensor) {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (hord : (tucker X hJ A).order = X.order)
    (hdims : ∀ n, (tucker X hJ A).dims (finCongr hord.symm n) = J n) (n : Fin X.order) :
    reindexedModeUnfold (tucker X hJ A) hord hdims n = modeUnfold (tucker X hJ A) n := by
  ext i rest
  rfl

/-- **Proposition 2.1 (`(3) → (1)`, Kolda 2006 Proposition 3.7(c))**:
If the mode-$n$ unfolding identity
$\mathbf{Y}_{(n)} = \mathbf{A}^{(n)} \mathbf{X}_{(n)}
(\bigotimes_{j \ne n} \mathbf{A}^{(j)})^{\mathsf{T}}$
holds for a single mode $n$, then
$\mathcal{Y} = \llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots, \mathbf{A}^{(N)} \rrbracket$. -/
theorem tucker_of_modeUnfold_eq {X Y : RealTensor} {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (hord : Y.order = X.order)
    (hdims : ∀ n : Fin X.order, Y.dims (finCongr hord.symm n) = J n)
    {n : Fin X.order}
    (hn : reindexedModeUnfold Y hord hdims n =
      A n * modeUnfold X n *
        (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ) :
    Y = tucker X hJ A := by
  have hdims_m : ∀ m : Fin Y.order, Y.dims m = (tucker X hJ A).dims (finCongr hord m) := by
    intro m
    have hm : finCongr hord.symm (finCongr hord m) = m := Fin.ext rfl
    exact (congrArg Y.dims hm).symm.trans (hdims (finCongr hord m))
  refine realTensor_ext hord hdims_m fun m_idx => ?_
  let idx : ∀ k : Fin X.order, Fin (J k) :=
    fun k => Fin.cast (hdims_m (finCongr hord.symm k)) (m_idx (finCongr hord.symm k))
  have hmat := congrFun (congrFun hn (idx n)) (fun j : {j : Fin X.order // j ≠ n} => idx j.1)
  have hrhs :
      (A n * modeUnfold X n *
        (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ)
          (idx n) (fun j : {j : Fin X.order // j ≠ n} => idx j.1) =
        (tucker X hJ A).entry idx := by
    rw [← modeUnfold_tucker X hJ A n]
    exact modeUnfold_apply_index (tucker X hJ A) n idx
  refine Eq.trans ?_ (hmat.trans hrhs)
  rw [reindexedModeUnfold_apply]
  congr 1
  funext m
  apply Fin.ext
  have hm' : finCongr hord.symm (finCongr hord m) = m := Fin.ext rfl
  dsimp only
  split_ifs with hm
  · have hm_val : (hm ▸ idx n).val = (idx (finCongr hord m)).val := by cases hm; rfl
    rw [Fin.val_cast, Fin.val_cast, hm_val]
    dsimp only [idx]
    exact ((Fin.val_cast _ _).trans (congrArg (fun k => (m_idx k).val) hm')).symm
  · rw [Fin.val_cast, Fin.val_cast]
    dsimp only [idx]
    exact ((Fin.val_cast _ _).trans (congrArg (fun k => (m_idx k).val) hm')).symm

/-- **Proposition 2.1 (`(1) ↔ (2)`, Kolda 2006 Proposition 3.7(c))**:
$\mathcal{Y} = \llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots, \mathbf{A}^{(N)} \rrbracket$
if and only if the mode-$n$ unfolding formula holds for every mode $n$. -/
theorem tucker_iff_forall_modeUnfold_eq {X Y : RealTensor} {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (hord : Y.order = X.order)
    (hdims : ∀ n : Fin X.order, Y.dims (finCongr hord.symm n) = J n) :
    Y = tucker X hJ A ↔
      ∀ n : Fin X.order,
        reindexedModeUnfold Y hord hdims n =
          A n * modeUnfold X n *
            (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ := by
  refine ⟨fun hY n => ?_, fun hall => ?_⟩
  · subst hY
    rw [reindexedModeUnfold_tucker]
    exact modeUnfold_tucker X hJ A n
  · exact tucker_of_modeUnfold_eq hJ A hord hdims (hall ⟨0, X.order_pos⟩)

/-- **Proposition 2.1 (`(1) ↔ (3)`, Kolda 2006 Proposition 3.7(c))**:
$\mathcal{Y} = \llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots, \mathbf{A}^{(N)} \rrbracket$
if and only if the mode-$n$ unfolding formula holds for some mode $n$. -/
theorem tucker_iff_exists_modeUnfold_eq {X Y : RealTensor} {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (hord : Y.order = X.order)
    (hdims : ∀ n : Fin X.order, Y.dims (finCongr hord.symm n) = J n) :
    Y = tucker X hJ A ↔
      ∃ n : Fin X.order,
        reindexedModeUnfold Y hord hdims n =
          A n * modeUnfold X n *
            (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ := by
  refine ⟨fun hY => ⟨⟨0, X.order_pos⟩, ?_⟩, fun ⟨_, hn⟩ => ?_⟩
  · subst hY
    rw [reindexedModeUnfold_tucker]
    exact modeUnfold_tucker X hJ A ⟨0, X.order_pos⟩
  · exact tucker_of_modeUnfold_eq hJ A hord hdims hn

/-- **Proposition 2.1 (`prop:unfold`, Kolda 2006 Proposition 3.7(c))**: Full three-way equivalence
between the Tucker form $\mathcal{Y} = \llbracket \mathcal{X}; \mathbf{A}^{(1)}, \dots,
\mathbf{A}^{(N)} \rrbracket$, the mode-$n$ unfolding identity for every mode $n$, and the
mode-$n$ unfolding identity for some mode $n$. -/
theorem tucker_tfae_modeUnfold {X Y : RealTensor} {J : Fin X.order → ℕ} (hJ : ∀ n, 0 < J n)
    (A : (n : Fin X.order) → Matrix (Fin (J n)) (Fin (X.dims n)) ℝ)
    (hord : Y.order = X.order)
    (hdims : ∀ n : Fin X.order, Y.dims (finCongr hord.symm n) = J n) :
    List.TFAE
      [ Y = tucker X hJ A,
        ∀ n : Fin X.order,
          reindexedModeUnfold Y hord hdims n =
            A n * modeUnfold X n *
              (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ,
        ∃ n : Fin X.order,
          reindexedModeUnfold Y hord hdims n =
            A n * modeUnfold X n *
              (Matrix.modeKronOp (fun j : {j : Fin X.order // j ≠ n} => A j.1))ᵀ ] := by
  tfae_have 1 ↔ 2 := tucker_iff_forall_modeUnfold_eq hJ A hord hdims
  tfae_have 1 ↔ 3 := tucker_iff_exists_modeUnfold_eq hJ A hord hdims
  tfae_finish

end Papers.arxiv_2012_04730
