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

public import Papers.arxiv_2012_04730.QZCRank
public import Papers.arxiv_2012_04730.Unfolding
public import Mathlib.Data.Multiset.Fold
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multilinear Rank, Max Rank, and Submax Rank

Formalizes the multilinear rank, max rank (Equation (3.1)), submax rank (Equation (3.2)), and
the verification that both `maxRank` and `submaxRank` are QZC rank functions from Section 3
(`sec:QZCrank`) of Wayne W. Wheeler, *An Axiomatic Approach to Tensor Rank Functions*
(`arXiv:2012.04730`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `multilinearRank`, `maxRank`, `submaxMultiset`, `submaxFin`, `submaxRank`: mode-$n$ unfolding
  ranks $(R_1, \dots, R_N)$, max rank $\max_n R_n$, and submax rank $\mathrm{submax}_n R_n$.
- `isRankOne_of_forall_ne_rank_modeUnfold_le_one`, `multilinearRank_subtensor_le`: structural
  bounds on mode-$n$ unfolding ranks.
- `isQZCRankFunction_maxRank`, `isQZCRankFunction_submaxRank`: verification that `maxRank` and
  `submaxRank` satisfy the QZC rank axioms (QZC1)–(QZC6).
-/

public section

namespace Papers.arxiv_2012_04730

open scoped Matrix

/-! ### 1. Multilinear rank, max rank, and submax rank -/

/-- The mode-$n$ unfolding rank $R_n = \mathrm{rank}(\mathbf{X}_{(n)})$ of a tensor
$\mathcal{X}$. -/
@[expose]
noncomputable def multilinearRank (X : RealTensor) (n : Fin X.order) : ℕ :=
  (modeUnfold X n).rank

theorem multilinearRank_def (X : RealTensor) (n : Fin X.order) :
    multilinearRank X n = (modeUnfold X n).rank := rfl

/-- Max rank $\max\{R_1, \dots, R_N\}$ of a tensor $\mathcal{X}$ (Equation (3.1)). -/
@[expose]
noncomputable def maxRank (X : RealTensor) : ℕ :=
  Finset.univ.sup (multilinearRank X)

theorem maxRank_def (X : RealTensor) :
    maxRank X = Finset.univ.sup (multilinearRank X) := rfl

/-- The second largest element of a multiset of natural numbers when `1 < s.card`, or the
maximum when `s.card ≤ 1`. -/
@[expose]
def submaxMultiset (s : Multiset ℕ) : ℕ :=
  if s.card ≤ 1 then s.fold max 0 else (s.erase (s.fold max 0)).fold max 0

theorem submaxMultiset_def (s : Multiset ℕ) :
    submaxMultiset s =
      if s.card ≤ 1 then s.fold max 0 else (s.erase (s.fold max 0)).fold max 0 := rfl

/-- The submax value $\mathrm{submax}\{f(0), \dots, f(N-1)\}$ of a function on `Fin N`. -/
@[expose]
def submaxFin {N : ℕ} (f : Fin N → ℕ) : ℕ :=
  submaxMultiset (Finset.univ.val.map f)

theorem submaxFin_def {N : ℕ} (f : Fin N → ℕ) :
    submaxFin f = submaxMultiset (Finset.univ.val.map f) := rfl

/-- Submax rank $\mathrm{submax}\{R_1, \dots, R_N\}$ of a tensor $\mathcal{X}$
(Equation (3.2)). -/
@[expose]
noncomputable def submaxRank (X : RealTensor) : ℕ :=
  submaxFin (multilinearRank X)

theorem submaxRank_def (X : RealTensor) :
    submaxRank X = submaxFin (multilinearRank X) := rfl

/-- Example check: $\mathrm{submax}\{1, 2, 3, 3\} = 3$. -/
theorem submax_example_1233 : submaxFin ![1, 2, 3, 3] = 3 := by
  decide

private theorem fold_max_eq_sup {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.val.map f).fold max 0 = s.sup f := rfl

private theorem fold_max_univ_eq_of_max {N : ℕ} (f : Fin N → ℕ) {nmax : Fin N}
    (hmax : ∀ n : Fin N, f n ≤ f nmax) :
    (Finset.univ.val.map f).fold max 0 = f nmax := by
  rw [fold_max_eq_sup]
  exact le_antisymm (Finset.sup_le fun n _ => hmax n) (Finset.le_sup (Finset.mem_univ nmax))

/-- For a singleton family ($N = 1$), `submaxFin f` equals `f 0`. -/
theorem submaxFin_of_order_one {N : ℕ} (hN : N = 1) (f : Fin N → ℕ) :
    submaxFin f = f ⟨0, by omega⟩ := by
  subst hN
  rw [submaxFin_def, submaxMultiset_def]
  have hcard : (Finset.univ.val.map f).card ≤ 1 := by simp
  rw [ite_eq_left_iff.mpr fun h => absurd hcard h, fold_max_eq_sup]
  refine le_antisymm (Finset.sup_le fun n _ => ?_) (Finset.le_sup (Finset.mem_univ _))
  rw [Subsingleton.elim n ⟨0, Nat.zero_lt_one⟩]

/-- When $2 \le N$ and $n_{\max}$ maximizes $f$, `submaxFin f` equals the supremum of $f$ over
the remaining indices `Finset.univ.erase nmax`. -/
theorem submaxFin_eq_sup_erase_max {N : ℕ} (f : Fin N → ℕ) (hN : 2 ≤ N) {nmax : Fin N}
    (hmax : ∀ n : Fin N, f n ≤ f nmax) :
    submaxFin f = (Finset.univ.erase nmax).sup f := by
  rw [submaxFin_def, submaxMultiset_def]
  have hcard : ¬((Finset.univ.val.map f).card ≤ 1) := by
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]; omega
  rw [ite_eq_right_iff.mpr fun h => absurd h hcard, fold_max_univ_eq_of_max f hmax]
  have hval : Finset.univ.val = nmax ::ₘ (Finset.univ.erase nmax).val := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ nmax)]
    exact Finset.insert_val_of_notMem (Finset.notMem_erase nmax _)
  rw [hval, Multiset.map_cons, Multiset.erase_cons_head, fold_max_eq_sup]

/-- For $2 \le N$, `submaxFin f ≤ k` holds iff all values of $f$ outside at most one index are
bounded by $k$. -/
theorem submaxFin_le_iff {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℕ) (k : ℕ) :
    submaxFin f ≤ k ↔ ∃ n₀ : Fin N, ∀ n : Fin N, n ≠ n₀ → f n ≤ k := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨nmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax' : ∀ n : Fin N, f n ≤ f nmax := fun n => hmax n (Finset.mem_univ n)
  rw [submaxFin_eq_sup_erase_max f hN hmax']
  refine ⟨fun hle => ⟨nmax, fun n hn =>
      le_trans (Finset.le_sup (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩)) hle⟩, ?_⟩
  rintro ⟨n₀, hn₀⟩
  refine Finset.sup_le fun n hn => ?_
  by_cases h0 : nmax = n₀
  · rw [← h0] at hn₀; exact hn₀ n (Finset.mem_erase.mp hn).1
  · exact (hmax' n).trans (hn₀ nmax h0)

/-- For $2 \le N$, `k ≤ submaxFin f` holds iff $f$ takes values $\ge k$ at two distinct indices.
-/
theorem le_submaxFin_iff {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℕ) (k : ℕ) :
    k ≤ submaxFin f ↔ ∃ n₁ n₂ : Fin N, n₁ ≠ n₂ ∧ k ≤ f n₁ ∧ k ≤ f n₂ := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨nmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax' : ∀ n : Fin N, f n ≤ f nmax := fun n => hmax n (Finset.mem_univ n)
  rw [submaxFin_eq_sup_erase_max f hN hmax']
  constructor
  · intro hle
    have hne_er : (Finset.univ.erase nmax).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ nmax), Finset.card_univ, Fintype.card_fin]
      omega)
    obtain ⟨n₂, hn₂_mem, hn₂_max⟩ := Finset.exists_max_image _ f hne_er
    have hsup_eq : (Finset.univ.erase nmax).sup f = f n₂ :=
      le_antisymm (Finset.sup_le hn₂_max) (Finset.le_sup hn₂_mem)
    rw [hsup_eq] at hle
    exact ⟨nmax, n₂, (Finset.mem_erase.mp hn₂_mem).1.symm, hle.trans (hmax' n₂), hle⟩
  · rintro ⟨n₁, n₂, hne, hk1, hk2⟩
    by_cases h1 : n₁ = nmax
    · exact hk2.trans (Finset.le_sup (Finset.mem_erase.mpr
        ⟨fun h => hne (h1.trans h.symm), Finset.mem_univ n₂⟩))
    · exact hk1.trans (Finset.le_sup (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ n₁⟩))

/-- `submaxFin` is invariant under permutations of the index set. -/
theorem submaxFin_comp_equiv {N : ℕ} (f : Fin N → ℕ) (π : Equiv.Perm (Fin N)) :
    submaxFin (fun n => f (π n)) = submaxFin f := by
  have hle : ∀ (g : Fin N → ℕ) (σ : Equiv.Perm (Fin N)),
      submaxFin (fun n => g (σ n)) ≤ submaxFin g := by
    intro g σ
    by_cases hN0 : N = 0
    · subst hN0; rfl
    · by_cases hN1 : N = 1
      · rw [submaxFin_of_order_one hN1, submaxFin_of_order_one hN1]
        subst hN1; rw [Subsingleton.elim (σ ⟨0, by omega⟩) ⟨0, by omega⟩]
      · have hN2 : 2 ≤ N := by omega
        obtain ⟨n₁, n₂, hne, hk1, hk2⟩ := (le_submaxFin_iff hN2 _ _).mp le_rfl
        exact (le_submaxFin_iff hN2 g _).mpr ⟨σ n₁, σ n₂, fun h => hne (σ.injective h), hk1, hk2⟩
  exact le_antisymm (hle f π) (by simpa using hle (fun n => f (π n)) π⁻¹)

/-! ### 2. QZC rank function proofs for `maxRank` and `submaxRank` -/

/-- If $\mathcal{X} \ne \mathbf{0}$ and $\mathrm{rank}(\mathbf{X}_{(n)}) \le 1$ for all modes
$n \ne n_0$, then $\mathcal{X}$ has rank one. -/
theorem isRankOne_of_forall_ne_rank_modeUnfold_le_one {X : RealTensor} (hX : ¬IsZero X)
    (h : ∃ n₀ : Fin X.order, ∀ n : Fin X.order, n ≠ n₀ → (modeUnfold X n).rank ≤ 1) :
    IsRankOne X := by
  rcases h with ⟨n₀, hn₀⟩
  obtain ⟨idx₀, hidx₀⟩ : ∃ idx₀ : ∀ m, Fin (X.dims m), X.entry idx₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact hX ((isZero_def X).mpr hc)
  have hex : ∀ n : {n : Fin X.order // n ≠ n₀},
      ∃ u : Fin (X.dims n.1) → ℝ,
        ∃ v : ((j : {j : Fin X.order // j ≠ n.1}) → Fin (X.dims j.1)) → ℝ,
          modeUnfold X n.1 = Matrix.vecMulVec u v := by
    intro n
    have hr := hn₀ n.1 n.2
    rw [← koldaModeUnfold_rank X n.1, rank_le_one_iff_vecMulVec] at hr
    rcases hr with ⟨u, v', hk⟩
    refine ⟨u, fun rest => v' (koldaColEquiv X.dims n.1 rest), ?_⟩
    ext i rest
    have h1 := congr_fun (congr_fun hk i) (koldaColEquiv X.dims n.1 rest)
    rwa [koldaModeUnfold_apply, Equiv.symm_apply_apply] at h1
  choose u v huv using hex
  have hu_ne : ∀ n : {n : Fin X.order // n ≠ n₀}, u n (idx₀ n.1) ≠ 0 := by
    intro n hu0
    apply hidx₀
    rw [← modeUnfold_apply_index X n.1 idx₀, huv n, Matrix.vecMulVec_apply, hu0, zero_mul]
  have hstep : ∀ (n : {n : Fin X.order // n ≠ n₀}) (idx : ∀ m, Fin (X.dims m)),
      X.entry idx = (u n (idx n.1) / u n (idx₀ n.1)) *
        X.entry (Function.update idx n.1 (idx₀ n.1)) := by
    intro n idx
    have he1 : X.entry idx =
        u n (idx n.1) * v n (fun j : {j : Fin X.order // j ≠ n.1} => idx j.1) := by
      rw [← modeUnfold_apply_index X n.1 idx, huv n, Matrix.vecMulVec_apply]
    have he2 : X.entry (Function.update idx n.1 (idx₀ n.1)) =
        u n (idx₀ n.1) * v n (fun j : {j : Fin X.order // j ≠ n.1} => idx j.1) := by
      rw [← modeUnfold_apply_index X n.1 (Function.update idx n.1 (idx₀ n.1)),
        huv n, Matrix.vecMulVec_apply, Function.update_self]
      congr 2; funext j; exact Function.update_of_ne j.2 (idx₀ n.1) idx
    rw [he1, he2]
    have hnz := hu_ne n
    field_simp
  let a : (n : Fin X.order) → Fin (X.dims n) → ℝ := fun n i =>
    if h : n = n₀ then X.entry (Function.update idx₀ n₀ (h ▸ i))
    else u ⟨n, h⟩ i / u ⟨n, h⟩ (idx₀ n)
  let restrictIdx : Finset (Fin X.order) → (∀ m, Fin (X.dims m)) → (∀ m, Fin (X.dims m)) :=
    fun S idx m => if m ∈ S then idx m else if m = n₀ then idx m else idx₀ m
  have hind : ∀ S : Finset (Fin X.order), n₀ ∉ S → ∀ idx : ∀ m, Fin (X.dims m),
      X.entry (restrictIdx S idx) =
        (∏ n ∈ S, a n (idx n)) * X.entry (Function.update idx₀ n₀ (idx n₀)) := by
    intro S hnot idx
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, one_mul]
      congr 1; funext m
      by_cases hm : m = n₀
      · subst hm; simp [restrictIdx]
      · simp [restrictIdx, hm]
    | @insert n S hnS ih =>
      have hn0 : n ≠ n₀ := fun h => hnot (h ▸ Finset.mem_insert_self n S)
      have hnS0 : n₀ ∉ S := fun h => hnot (Finset.mem_insert_of_mem h)
      have hupd : Function.update (restrictIdx (insert n S) idx) n (idx₀ n) =
          restrictIdx S idx := by
        funext m
        by_cases hm : m = n
        · subst hm; simp [restrictIdx, hnS, hn0]
        · simp [restrictIdx, hm]
      have hat : restrictIdx (insert n S) idx n = idx n := by simp [restrictIdx]
      rw [hstep ⟨n, hn0⟩ (restrictIdx (insert n S) idx), hat, hupd, ih hnS0,
        Finset.prod_insert hnS, mul_assoc]
      simp [a, hn0]
  rw [isRankOne_iff_prod]
  refine ⟨a, fun n ha0 => ?_, fun idx => ?_⟩
  · have ha_idx : a n (idx₀ n) = 0 := congr_fun ha0 (idx₀ n)
    by_cases hn : n = n₀
    · subst hn; simp only [a, ↓reduceDIte, Function.update_eq_self] at ha_idx; exact hidx₀ ha_idx
    · simp only [a, hn, ↓reduceDIte] at ha_idx
      exact one_ne_zero ((div_self (hu_ne ⟨n, hn⟩)).symm.trans ha_idx)
  · have hfull : restrictIdx (Finset.univ.erase n₀) idx = idx := by
      funext m; by_cases hm : m = n₀ <;> simp [restrictIdx, hm]
    have hcalc := hind (Finset.univ.erase n₀) (Finset.notMem_erase n₀ _) idx
    rw [hfull] at hcalc
    have ha0 : a n₀ (idx n₀) = X.entry (Function.update idx₀ n₀ (idx n₀)) := by simp [a]
    rw [hcalc, ← ha0, mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n₀)]

/-- For $N \ge 2$ and $M > 0$, every mode-$n$ unfolding of $\mathcal{I}_{M, N}$ has rank $M$. -/
theorem multilinearRank_identityTensor {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    (n : Fin (identityTensor M N hM (by omega)).order) :
    multilinearRank (identityTensor M N hM (by omega)) n = M := by
  rw [multilinearRank_def]
  let I := identityTensor M N hM (by omega)
  refine le_antisymm ?_ ?_
  · rw [← koldaModeUnfold_rank]
    exact (Matrix.rank_le_height (koldaModeUnfold I n)).trans_eq rfl
  · let r_map : Fin M → Fin (I.dims n) :=
      Fin.cast (congrFun (identityTensor_dims M N hM (by omega)) n).symm
    let c_map : Fin M → ((j : {j : Fin I.order // j ≠ n}) → Fin (I.dims j.1)) := fun j _ => j
    have hsub : (1 : Matrix (Fin M) (Fin M) ℝ) = (modeUnfold I n).submatrix r_map c_map := by
      ext i j
      rw [Matrix.one_apply, Matrix.submatrix_apply, modeUnfold_apply]
      have hval : ∀ (m : Fin I.order),
          (if h : m = n then h ▸ r_map i else c_map j ⟨m, h⟩).val =
            if m = n then i.val else j.val := fun m => by
        by_cases hm : m = n
        · subst hm; simp [r_map]
        · simp [hm, c_map]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]; symm
        exact identityTensor_entry_of_eq fun m => Fin.ext
          ((hval m).trans ((ite_self i.val).trans
            ((hval ⟨0, by rw [identityTensor_order]; omega⟩).trans (ite_self i.val)).symm))
      · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
        symm; refine identityTensor_entry_of_ne fun hall => hij ?_
        let m₀ : Fin I.order := if n.val = 0 then ⟨1, by rw [identityTensor_order]; omega⟩
          else ⟨0, by rw [identityTensor_order]; omega⟩
        have hm₀ : m₀ ≠ n := fun h => by
          by_cases h0 : n.val = 0
          · simp [m₀, h0, Fin.ext_iff] at h
          · exact h0 (by simpa [m₀, h0, Fin.ext_iff] using h.symm)
        have heq := (congr_arg Fin.val (hall n)).trans (congr_arg Fin.val (hall m₀)).symm
        rw [hval n, hval m₀] at heq; simp only [↓reduceIte, hm₀] at heq
        exact Fin.ext heq
    have hle : (1 : Matrix (Fin M) (Fin M) ℝ).rank ≤ (modeUnfold I n).rank :=
      hsub ▸ Matrix.rank_submatrix_le _ r_map c_map
    rwa [Matrix.rank_one, Fintype.card_fin] at hle

/-- Mode-$0$ unfolding rank of an embedded matrix $\mathbf{A}$ equals $\mathrm{rank}(\mathbf{A})$.
-/
theorem multilinearRank_embedMatrix_zero {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (N : ℕ) (hN : 2 ≤ N) (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    multilinearRank (embedMatrix hI₁ hI₂ N hN A)
      ⟨0, by rw [embedMatrix_order]; omega⟩ = A.rank := by
  rw [multilinearRank_def]
  let X := embedMatrix hI₁ hI₂ N hN A
  let n0 : Fin X.order := ⟨0, by rw [embedMatrix_order]; omega⟩
  let n1 : Fin X.order := ⟨1, by rw [embedMatrix_order]; omega⟩
  have h10 : n1 ≠ n0 := by simp [Fin.ext_iff, n0, n1]
  let r1 : Fin (X.dims n0) → Fin I₁ := Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A)
  let c1 : ((j : {j : Fin X.order // j ≠ n0}) → Fin (X.dims j.1)) → Fin I₂ :=
    fun rest => Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A) (rest ⟨n1, h10⟩)
  let r2 : Fin I₁ → Fin (X.dims n0) := Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A).symm
  let c2 : Fin I₂ → ((j : {j : Fin X.order // j ≠ n0}) → Fin (X.dims j.1)) := fun j rest =>
    if h : rest.1 = n1 then h ▸ Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A).symm j
    else ⟨0, X.dims_pos rest.1⟩
  have heq1 : modeUnfold X n0 = A.submatrix r1 c1 := by
    ext i rest; rw [modeUnfold_apply, Matrix.submatrix_apply, embedMatrix_entry]
    have h00 : (⟨0, by rw [embedMatrix_order]; omega⟩ : Fin X.order) = n0 := rfl
    have h10' : (⟨1, by rw [embedMatrix_order]; omega⟩ : Fin X.order) ≠ n0 := h10
    simp only [h00, h10', ↓reduceDIte]; congr 1
  have heq2 : A = (modeUnfold X n0).submatrix r2 c2 := by
    ext i j; rw [Matrix.submatrix_apply, modeUnfold_apply, embedMatrix_entry]
    have h00 : (⟨0, by rw [embedMatrix_order]; omega⟩ : Fin X.order) = n0 := rfl
    have h10' : (⟨1, by rw [embedMatrix_order]; omega⟩ : Fin X.order) ≠ n0 := h10
    simp only [h00, h10', ↓reduceDIte, c2]; congr 1
  exact le_antisymm (heq1 ▸ Matrix.rank_submatrix_le A r1 c1)
    (heq2 ▸ Matrix.rank_submatrix_le (modeUnfold X n0) r2 c2)

/-- Mode-$1$ unfolding rank of an embedded matrix $\mathbf{A}$ equals $\mathrm{rank}(\mathbf{A})$.
-/
theorem multilinearRank_embedMatrix_one {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (N : ℕ) (hN : 2 ≤ N) (A : Matrix (Fin I₁) (Fin I₂) ℝ) :
    multilinearRank (embedMatrix hI₁ hI₂ N hN A)
      ⟨1, by rw [embedMatrix_order]; omega⟩ = A.rank := by
  rw [multilinearRank_def, ← Matrix.rank_transpose A]
  let X := embedMatrix hI₁ hI₂ N hN A
  let n0 : Fin X.order := ⟨0, by rw [embedMatrix_order]; omega⟩
  let n1 : Fin X.order := ⟨1, by rw [embedMatrix_order]; omega⟩
  have h01 : n0 ≠ n1 := by simp [Fin.ext_iff, n0, n1]
  let r1 : Fin (X.dims n1) → Fin I₂ := Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A)
  let c1 : ((j : {j : Fin X.order // j ≠ n1}) → Fin (X.dims j.1)) → Fin I₁ :=
    fun rest => Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A) (rest ⟨n0, h01⟩)
  let r2 : Fin I₂ → Fin (X.dims n1) := Fin.cast (embedMatrix_dims_one hI₁ hI₂ N hN A).symm
  let c2 : Fin I₁ → ((j : {j : Fin X.order // j ≠ n1}) → Fin (X.dims j.1)) := fun i rest =>
    if h : rest.1 = n0 then h ▸ Fin.cast (embedMatrix_dims_zero hI₁ hI₂ N hN A).symm i
    else ⟨0, X.dims_pos rest.1⟩
  have heq1 : modeUnfold X n1 = Aᵀ.submatrix r1 c1 := by
    ext j rest; rw [modeUnfold_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      embedMatrix_entry]
    have h11 : (⟨1, by rw [embedMatrix_order]; omega⟩ : Fin X.order) = n1 := rfl
    have h01' : (⟨0, by rw [embedMatrix_order]; omega⟩ : Fin X.order) ≠ n1 := h01
    simp only [h11, h01', ↓reduceDIte]; congr 1
  have heq2 : Aᵀ = (modeUnfold X n1).submatrix r2 c2 := by
    ext j i; rw [Matrix.transpose_apply, Matrix.submatrix_apply, modeUnfold_apply,
      embedMatrix_entry]
    have h11 : (⟨1, by rw [embedMatrix_order]; omega⟩ : Fin X.order) = n1 := rfl
    have h01' : (⟨0, by rw [embedMatrix_order]; omega⟩ : Fin X.order) ≠ n1 := h01
    simp only [h11, h01', ↓reduceDIte, c2]; congr 1
  exact le_antisymm (heq1 ▸ Matrix.rank_submatrix_le Aᵀ r1 c1)
    (heq2 ▸ Matrix.rank_submatrix_le (modeUnfold X n1) r2 c2)

/-- Every trailing mode $n \ge 2$ of an embedded matrix has unfolding rank at most $1$. -/
theorem multilinearRank_embedMatrix_ge {I₁ I₂ : ℕ} (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (N : ℕ) (hN : 2 ≤ N) (A : Matrix (Fin I₁) (Fin I₂) ℝ)
    {n : Fin (embedMatrix hI₁ hI₂ N hN A).order} (hn : 2 ≤ n.val) :
    multilinearRank (embedMatrix hI₁ hI₂ N hN A) n ≤ 1 := by
  rw [multilinearRank_def, ← koldaModeUnfold_rank]
  exact (Matrix.rank_le_height (koldaModeUnfold _ n)).trans_eq
    (embedMatrix_dims_ge hI₁ hI₂ N hN A hn)

/-- Multilinear rank is invariant under nonzero scalar multiplication. -/
theorem multilinearRank_smulTensor {α : ℝ} (hα : α ≠ 0) (X : RealTensor) (n : Fin X.order) :
    multilinearRank (smulTensor α X) n = multilinearRank X n := by
  let n' : Fin (smulTensor α X).order := finCongr (smulTensor_order α X).symm n
  have h1 : multilinearRank (smulTensor α X) n = (modeUnfold (smulTensor α X) n').rank := rfl
  have h2 : multilinearRank X n = (modeUnfold X n).rank := rfl
  have hu : modeUnfold (smulTensor α X) n' = α • modeUnfold X n := by
    ext i rest; rfl
  rw [h1, h2, hu]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors (modeUnfold X n) (mem_nonZeroDivisors_of_ne_zero hα)

/-- Mode permutation permutes the components of the multilinear rank:
`multilinearRank (permuteModes X π) n = multilinearRank X (π n)`. -/
theorem multilinearRank_permuteModes (X : RealTensor) (π : Equiv.Perm (Fin X.order))
    (n : Fin X.order) :
    multilinearRank (permuteModes X π) n = multilinearRank X (π n) := by
  let n' : Fin (permuteModes X π).order := finCongr (permuteModes_order X π).symm n
  have h1 : multilinearRank (permuteModes X π) n = (modeUnfold (permuteModes X π) n').rank := rfl
  have h2 : multilinearRank X (π n) = (modeUnfold X (π n)).rank := rfl
  rw [h1, h2]
  let rowEquiv : Fin ((permuteModes X π).dims n') ≃ Fin (X.dims (π n)) :=
    finCongr (show (permuteModes X π).dims n' = X.dims (π n) from rfl)
  let colEquiv :
      ((j : {j : Fin (permuteModes X π).order // j ≠ n'}) → Fin ((permuteModes X π).dims j.1)) ≃
        ((k : {k : Fin X.order // k ≠ π n}) → Fin (X.dims k.1)) :=
    { toFun := fun rest k =>
        Fin.cast (congrArg X.dims (π.apply_symm_apply k.1))
          (rest ⟨finCongr (permuteModes_order X π).symm (π.symm k.1),
            fun h => k.2 (π.symm_apply_eq.mp (Fin.ext (congr_arg Fin.val h)))⟩)
      invFun := fun rest j =>
        rest ⟨π (finCongr (permuteModes_order X π) j.1),
          fun h => j.2 (Fin.ext (congr_arg Fin.val (π.apply_eq_iff_eq.mp h)))⟩
      left_inv := fun rest => by
        funext j; apply Fin.ext
        refine (Fin.val_cast _ _).trans (congrArg (fun x => (rest x).val) (Subtype.ext ?_))
        dsimp only
        have h1 : π.symm (π (finCongr (permuteModes_order X π) j.1)) =
            finCongr (permuteModes_order X π) j.1 := π.symm_apply_apply _
        rw [h1]; exact Fin.ext rfl
      right_inv := fun rest => by
        funext k; apply Fin.ext
        refine (Fin.val_cast _ _).trans (congrArg (fun x => (rest x).val) (Subtype.ext ?_))
        dsimp only
        have h1 : finCongr (permuteModes_order X π)
            (finCongr (permuteModes_order X π).symm (π.symm k.1)) = π.symm k.1 := Fin.ext rfl
        rw [h1, π.apply_symm_apply] }
  have hval_rec : ∀ {a b : Fin X.order} (h : a = b) (x : Fin (X.dims a)),
      (@Eq.rec (Fin X.order) a (fun m _ => Fin (X.dims m)) x b h).val = x.val := fun h _ => by
    subst h; rfl
  have heq : modeUnfold (permuteModes X π) n' =
      (modeUnfold X (π n)).submatrix rowEquiv colEquiv := by
    ext i rest
    rw [modeUnfold_apply, Matrix.submatrix_apply, modeUnfold_apply, permuteModes_entry]
    congr 1; funext k; apply Fin.ext
    dsimp only [Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.coe_fn_symm_mk]
    refine (hval_rec (π.apply_symm_apply k) _).trans ?_
    by_cases hk : k = π n
    · subst hk
      have hsym : finCongr (permuteModes_order X π).symm (π.symm (π n)) = n' :=
        Fin.ext (congr_arg Fin.val (π.symm_apply_apply n))
      have hrec : ∀ {a : Fin (permuteModes X π).order} (h : a = n'),
          (h ▸ i).val = i.val := fun h => by subst h; rfl
      have hL : (if h : finCongr (permuteModes_order X π).symm (π.symm (π n)) = n' then
          h ▸ i else rest ⟨_, h⟩).val = i.val := by
        simp only [hsym, ↓reduceDIte]; exact hrec hsym
      have hR : (if h : π n = π n then h ▸ rowEquiv i else colEquiv rest ⟨_, h⟩).val = i.val := by
        simp only [↓reduceDIte, rowEquiv, finCongr_apply, Fin.val_cast]
      exact hL.trans hR.symm
    · have hsym : finCongr (permuteModes_order X π).symm (π.symm k) ≠ n' := fun h =>
        hk (π.symm_apply_eq.mp (Fin.ext (congr_arg Fin.val h)))
      have hL : (if h : finCongr (permuteModes_order X π).symm (π.symm k) = n' then
          h ▸ i else rest ⟨_, h⟩).val = (rest ⟨_, hsym⟩).val := by simp only [hsym, ↓reduceDIte]
      have hR : (if h : k = π n then h ▸ rowEquiv i else colEquiv rest ⟨_, h⟩).val =
          (rest ⟨_, hsym⟩).val := by
        simp only [hk, ↓reduceDIte]
        change (Fin.cast (congrArg X.dims (π.apply_symm_apply k))
          (rest ⟨finCongr (permuteModes_order X π).symm (π.symm k), _⟩)).val = _
        exact Fin.val_cast _ _
      exact hL.trans hR.symm
  rw [heq, Matrix.rank_submatrix]

/-- Passing to a subtensor cannot increase any mode-$m$ unfolding rank. -/
theorem multilinearRank_subtensor_le {Y X : RealTensor} (hYX : IsSubtensor Y X)
    (hN : Y.order = X.order) (m : Fin Y.order) :
    multilinearRank Y m ≤ multilinearRank X (finCongr hN m) := by
  rw [isSubtensor_def] at hYX
  rcases hYX with ⟨hord, ι, _, he⟩
  rw [multilinearRank_def, multilinearRank_def]
  let n : Fin X.order := finCongr hN m
  have hm_eq : finCongr hord.symm n = m := Fin.ext rfl
  let r_map : Fin (Y.dims m) → Fin (X.dims n) :=
    fun i => ι n (Fin.cast (congrArg Y.dims hm_eq.symm) i)
  let c_map :
      ((j : {j : Fin Y.order // j ≠ m}) → Fin (Y.dims j.1)) →
        ((k : {k : Fin X.order // k ≠ n}) → Fin (X.dims k.1)) :=
    fun rest k =>
      ι k.1 (rest ⟨finCongr hord.symm k.1, fun h => k.2 (Fin.ext (by
        have h' := congr_arg Fin.val h; simpa [n] using h'))⟩)
  have heq : modeUnfold Y m = (modeUnfold X n).submatrix r_map c_map := by
    ext i rest
    rw [modeUnfold_apply, Matrix.submatrix_apply, modeUnfold_apply, he]
    congr 1; funext k
    by_cases hk : k = n
    · subst hk; simp only [hm_eq, ↓reduceDIte, r_map]; congr 1
    · have hfm : finCongr hord.symm k ≠ m := fun h => hk (Fin.ext (by
        have h' := congr_arg Fin.val h; simpa [n] using h'))
      simp only [hk, hfm, ↓reduceDIte, c_map]
  rw [heq]; exact Matrix.rank_submatrix_le _ r_map c_map

/-- Every mode-$n$ unfolding rank of a nonzero tensor is positive. -/
theorem multilinearRank_pos_of_not_isZero {X : RealTensor} (hX : ¬IsZero X)
    (n : Fin X.order) : 0 < multilinearRank X n := by
  by_contra h
  have hr0 : (koldaModeUnfold X n).rank = 0 := by
    rw [koldaModeUnfold_rank, ← multilinearRank_def]; omega
  rw [rank_eq_zero_iff_eq_zero] at hr0
  have h0 : modeUnfold X n = 0 := by
    ext i rest
    have h1 := congr_fun (congr_fun hr0 i) (koldaColEquiv X.dims n rest)
    rwa [koldaModeUnfold_apply, Equiv.symm_apply_apply] at h1
  exact hX ((modeUnfold_eq_zero_iff X n).mp h0)

/-- Every mode-$n$ unfolding rank of a zero tensor is zero. -/
theorem multilinearRank_eq_zero_of_isZero {X : RealTensor} (hX : IsZero X)
    (n : Fin X.order) : multilinearRank X n = 0 := by
  rw [multilinearRank_def, (modeUnfold_eq_zero_iff X n).mpr hX, Matrix.rank_zero]

/-- Every mode-$n$ unfolding rank of a rank-one tensor equals $1$. -/
theorem multilinearRank_eq_one_of_isRankOne {X : RealTensor} (hX : IsRankOne X)
    (n : Fin X.order) : multilinearRank X n = 1 := by
  have hpos := multilinearRank_pos_of_not_isZero hX.ne_zero n
  rw [isRankOne_def] at hX
  rcases hX with ⟨a, _, hentry⟩
  have hkunf : koldaModeUnfold X n = Matrix.vecMulVec (a n)
      (fun j => ∏ m : {m : Fin X.order // m ≠ n},
        a m.1 ((koldaColEquiv X.dims n).symm j m)) := by
    ext i j
    rw [koldaModeUnfold_apply, modeUnfold_def, hentry, Matrix.modeUnfold_outerProd,
      Matrix.vecMulVec_apply]
    rfl
  have hle : (koldaModeUnfold X n).rank ≤ 1 := (rank_le_one_iff_vecMulVec _).mpr ⟨_, _, hkunf⟩
  rw [koldaModeUnfold_rank, ← multilinearRank_def] at hle
  omega

private theorem maxRank_eq_zero_of_isZero {X : RealTensor} (h : IsZero X) : maxRank X = 0 := by
  rw [maxRank_def]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n _ => (multilinearRank_eq_zero_of_isZero h n).le)

private theorem submaxRank_eq_zero_of_isZero {X : RealTensor} (h : IsZero X) :
    submaxRank X = 0 := by
  by_cases h1 : X.order = 1
  · rw [submaxRank_def, submaxFin_of_order_one h1, multilinearRank_eq_zero_of_isZero h]
  · have h2 : 2 ≤ X.order := by have := X.order_pos; omega
    exact Nat.eq_zero_of_le_zero ((submaxFin_le_iff h2 _ 0).mpr
      ⟨⟨0, by omega⟩, fun n _ => (multilinearRank_eq_zero_of_isZero h n).le⟩)

/-- `maxRank` is a QZC rank function. -/
theorem isQZCRankFunction_maxRank : IsQZCRankFunction maxRank where
  zero_iff X := by
    refine ⟨fun h => ?_, maxRank_eq_zero_of_isZero⟩
    by_contra hne
    have hpos := multilinearRank_pos_of_not_isZero hne ⟨0, X.order_pos⟩
    have hle := Finset.le_sup (f := multilinearRank X) (Finset.mem_univ ⟨0, X.order_pos⟩)
    rw [← maxRank_def, h] at hle; omega
  one_iff X := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hne : ¬IsZero X := fun hz => by rw [maxRank_eq_zero_of_isZero hz] at h; omega
      refine isRankOne_of_forall_ne_rank_modeUnfold_le_one hne ⟨⟨0, X.order_pos⟩, fun n _ => ?_⟩
      rw [← multilinearRank_def, ← h, maxRank_def]; exact Finset.le_sup (Finset.mem_univ n)
    · rw [maxRank_def]
      refine le_antisymm (Finset.sup_le fun n _ => (multilinearRank_eq_one_of_isRankOne h n).le) ?_
      have hle := Finset.le_sup (f := multilinearRank X) (Finset.mem_univ ⟨0, X.order_pos⟩)
      rwa [multilinearRank_eq_one_of_isRankOne h _] at hle
  identity_eq {M N} hM hN := by
    rw [maxRank_def]
    refine le_antisymm (Finset.sup_le fun n _ => (multilinearRank_identityTensor hM hN n).le) ?_
    have hle := Finset.le_sup (f := multilinearRank (identityTensor M N hM (by omega)))
      (Finset.mem_univ ⟨0, by rw [identityTensor_order]; omega⟩)
    rwa [multilinearRank_identityTensor hM hN _] at hle
  embedMatrix_eq {I₁ I₂} hI₁ hI₂ N hN A := by
    let X := embedMatrix hI₁ hI₂ N hN A
    let n0 : Fin X.order := ⟨0, by rw [embedMatrix_order]; omega⟩
    let n1 : Fin X.order := ⟨1, by rw [embedMatrix_order]; omega⟩
    by_cases hA0 : A = 0
    · have hX0 : IsZero X := (isZero_def X).mpr fun idx => by
        rw [embedMatrix_entry, hA0, Matrix.zero_apply]
      rw [maxRank_eq_zero_of_isZero hX0, hA0, Matrix.rank_zero]
    · have hAr_pos : 0 < A.rank := by
        by_contra h0; exact hA0 ((rank_eq_zero_iff_eq_zero A).mp (by omega))
      rw [maxRank_def]
      refine le_antisymm (Finset.sup_le fun n _ => ?_) ?_
      · by_cases hn0 : n.val = 0
        · exact (congrArg (multilinearRank X) (Fin.ext hn0 : n = n0)).trans_le
            (multilinearRank_embedMatrix_zero hI₁ hI₂ N hN A).le
        · by_cases hn1 : n.val = 1
          · exact (congrArg (multilinearRank X) (Fin.ext hn1 : n = n1)).trans_le
              (multilinearRank_embedMatrix_one hI₁ hI₂ N hN A).le
          · exact (multilinearRank_embedMatrix_ge hI₁ hI₂ N hN A (by omega)).trans hAr_pos
      · have hle := Finset.le_sup (f := multilinearRank X) (Finset.mem_univ n0)
        rwa [multilinearRank_embedMatrix_zero] at hle
  smul_eq {α} hα X := by
    simp only [maxRank_def]; congr 1; funext n; exact multilinearRank_smulTensor hα X n
  permuteModes_eq X π := by
    simp only [maxRank_def]
    refine le_antisymm (Finset.sup_le fun n _ => ?_) (Finset.sup_le fun n _ => ?_)
    · let n' : Fin X.order := finCongr (permuteModes_order X π) n
      have hperm : multilinearRank (permuteModes X π) n = multilinearRank X (π n') :=
        multilinearRank_permuteModes X π n'
      rw [hperm]; exact Finset.le_sup (Finset.mem_univ (π n'))
    · let m : Fin (permuteModes X π).order := finCongr (permuteModes_order X π).symm (π.symm n)
      have h1 : multilinearRank (permuteModes X π) m = multilinearRank X n := by
        simpa [m] using multilinearRank_permuteModes X π (π.symm n)
      rw [← h1]; exact Finset.le_sup (Finset.mem_univ m)
  subtensor_le {Y X} hYX := by
    rw [maxRank_def, maxRank_def]
    refine Finset.sup_le fun m _ => ?_
    exact (multilinearRank_subtensor_le hYX ((isSubtensor_def Y X).mp hYX).1 m).trans
      (Finset.le_sup (Finset.mem_univ _))

/-- `submaxRank` is a QZC rank function. -/
theorem isQZCRankFunction_submaxRank : IsQZCRankFunction submaxRank where
  zero_iff X := by
    refine ⟨fun h => ?_, submaxRank_eq_zero_of_isZero⟩
    by_contra hne
    have hpos := fun n => multilinearRank_pos_of_not_isZero hne n
    by_cases h1 : X.order = 1
    · rw [submaxRank_def, submaxFin_of_order_one h1] at h
      have := hpos ⟨0, by omega⟩; omega
    · have h2 : 2 ≤ X.order := by have := X.order_pos; omega
      have hle := (le_submaxFin_iff h2 (multilinearRank X) 1).mpr
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], hpos _, hpos _⟩
      rw [← submaxRank_def] at hle; omega
  one_iff X := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hne : ¬IsZero X := fun hz => by rw [submaxRank_eq_zero_of_isZero hz] at h; omega
      by_cases h1 : X.order = 1
      · refine isRankOne_of_forall_ne_rank_modeUnfold_le_one hne ⟨⟨0, by omega⟩, fun n hn => ?_⟩
        exact absurd (Fin.ext (by have := n.isLt; omega)) hn
      · have h2 : 2 ≤ X.order := by have := X.order_pos; omega
        exact isRankOne_of_forall_ne_rank_modeUnfold_le_one hne
          ((submaxFin_le_iff h2 (multilinearRank X) 1).mp (by rw [← submaxRank_def]; exact h.le))
    · have h1 := fun n => multilinearRank_eq_one_of_isRankOne h n
      by_cases hord : X.order = 1
      · rw [submaxRank_def, submaxFin_of_order_one hord, h1]
      · have h2 : 2 ≤ X.order := by have := X.order_pos; omega
        refine le_antisymm ?_ ?_
        · rw [submaxRank_def, submaxFin_le_iff h2]
          exact ⟨⟨0, by omega⟩, fun n _ => (h1 n).le⟩
        · rw [submaxRank_def, le_submaxFin_iff h2]
          exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], (h1 _).ge, (h1 _).ge⟩
  identity_eq {M N} hM hN := by
    have hord : 2 ≤ (identityTensor M N hM (by omega)).order := by
      rw [identityTensor_order]; exact hN
    refine le_antisymm ?_ ?_
    · rw [submaxRank_def, submaxFin_le_iff hord]
      exact ⟨⟨0, by omega⟩, fun n _ => (multilinearRank_identityTensor hM hN n).le⟩
    · rw [submaxRank_def, le_submaxFin_iff hord]
      exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
        (multilinearRank_identityTensor hM hN _).ge, (multilinearRank_identityTensor hM hN _).ge⟩
  embedMatrix_eq {I₁ I₂} hI₁ hI₂ N hN A := by
    let X := embedMatrix hI₁ hI₂ N hN A
    have hX2 : 2 ≤ X.order := by rw [embedMatrix_order]; exact hN
    let n0 : Fin X.order := ⟨0, by rw [embedMatrix_order]; omega⟩
    let n1 : Fin X.order := ⟨1, by rw [embedMatrix_order]; omega⟩
    by_cases hA0 : A = 0
    · have hX0 : IsZero X := (isZero_def X).mpr fun idx => by
        rw [embedMatrix_entry, hA0, Matrix.zero_apply]
      rw [submaxRank_eq_zero_of_isZero hX0, hA0, Matrix.rank_zero]
    · have hAr_pos : 0 < A.rank := by
        by_contra h0; exact hA0 ((rank_eq_zero_iff_eq_zero A).mp (by omega))
      refine le_antisymm ?_ ?_
      · rw [submaxRank_def, submaxFin_le_iff hX2]
        refine ⟨n0, fun n hn => ?_⟩
        by_cases hn1 : n.val = 1
        · exact (congrArg (multilinearRank X) (Fin.ext hn1 : n = n1)).trans_le
            (multilinearRank_embedMatrix_one hI₁ hI₂ N hN A).le
        · have hn0 : n.val ≠ 0 := fun h => hn (Fin.ext h)
          exact (multilinearRank_embedMatrix_ge hI₁ hI₂ N hN A (by omega)).trans hAr_pos
      · rw [submaxRank_def, le_submaxFin_iff hX2]
        exact ⟨n0, n1, by simp [Fin.ext_iff, n0, n1],
          (multilinearRank_embedMatrix_zero hI₁ hI₂ N hN A).ge,
          (multilinearRank_embedMatrix_one hI₁ hI₂ N hN A).ge⟩
  smul_eq {α} hα X := by
    simp only [submaxRank_def]; congr 1; funext n; exact multilinearRank_smulTensor hα X n
  permuteModes_eq X π := by
    rw [submaxRank_def, submaxRank_def]
    have hfun : multilinearRank (permuteModes X π) = fun n => multilinearRank X (π n) :=
      funext (multilinearRank_permuteModes X π)
    rw [hfun]; exact submaxFin_comp_equiv (multilinearRank X) π
  subtensor_le {Y X} hYX := by
    have hord := ((isSubtensor_def Y X).mp hYX).1
    by_cases h1 : Y.order = 1
    · have hX1 : X.order = 1 := hord.symm.trans h1
      rw [submaxRank_def, submaxFin_of_order_one h1, submaxRank_def, submaxFin_of_order_one hX1]
      have hfin : finCongr hord ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
      rw [← hfin]; exact multilinearRank_subtensor_le hYX hord ⟨0, by omega⟩
    · have h2 : 2 ≤ Y.order := by have := Y.order_pos; omega
      have hX2 : 2 ≤ X.order := by omega
      rw [submaxRank_def Y, submaxRank_def X, le_submaxFin_iff hX2]
      obtain ⟨n₁, n₂, hne, hk1, hk2⟩ := (le_submaxFin_iff h2 (multilinearRank Y) _).mp le_rfl
      exact ⟨finCongr hord n₁, finCongr hord n₂, fun h => hne ((finCongr hord).injective h),
        hk1.trans (multilinearRank_subtensor_le hYX hord n₁),
        hk2.trans (multilinearRank_subtensor_le hYX hord n₂)⟩

end Papers.arxiv_2012_04730
