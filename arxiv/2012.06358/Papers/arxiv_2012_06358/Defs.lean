module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Degrees in random uniform
   minimal factorizations", arXiv:2012.06358, https://arxiv.org/abs/2012.06358, DOI:
   https://doi.org/10.1016/j.disc.2021.112715. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Combinatorial Carriers, Tree Statistics, and Generating Functions for Minimal Factorizations

This module develops, under standard Lean axioms, the core combinatorial carriers, statistics,
and multivariate generating functions for minimal transposition factorizations of the `n`-cycle and
labeled Cayley trees:

1. **Vertex set `{1, ..., n}` and the `n`-cycle `(1 2 ... n)`**: `vertexSet n = Finset.Icc 1 n`,
   `finOrderIsoVertexSet n : Fin n ≃o vertexSet n`, and `longCycle n : Equiv.Perm (vertexSet n)`
   conjugated from `finRotate n`, with step formulas, `SameCycle` transitivity, and orbit count.
2. **Minimal factorizations `\mathfrak{M}_n` and trajectory statistics**: right-to-left prefix
   compositions `prefixProd`, `MinimalFactorization n` of `(n - 1)`-tuples of swaps composing to
   `longCycle n`, finite/measurable instances, explicit non-vacuity via `starMinimalFactorization`
   for `2 ≤ n`, trajectories `trajectory`, occurrence counts `statT` (`\mathbb{T}_k^{(n)}`), and
   trajectory-move counts `statM` (`\mathbb{M}_k^{(n)}`).
3. **Cayley trees `\mathfrak{C}_A` and `\mathfrak{C}_n`, greedy increasing paths, and `\deg'_2`**:
   labeled trees `CayleyTreeOn A` and `CayleyTree n` with enumeration `|A|^{|A| - 2}`, vertex
   degrees `treeDeg`, the greedy increasing-neighbor path `greedyPathList` and `greedyPath`
   (`L_i(t)`), order-isomorphism invariance along `A ≃o B`, the terminal greedy vertex
   `lastGreedyVertex` and its degree `degPrimeTwo` (`\deg'_2(t)`), and concrete verification on the
   10-vertex tree `A = {1, 2, 3, 4, 5, 7, 8, 9, 11, 12}`.
4. **Multivariate generating functions `G_n` and `F_n`**: polynomial and ring-evaluated forms
   `genG` / `evalGenG` (with uniform-measure expectation identity), `treeGenG` / `evalTreeGenG`,
   and `genF` / `evalGenF` / `evalGenFUnivar`.

## Main declarations

- `Papers.arxiv_2012_06358.vertexSet`, `Papers.arxiv_2012_06358.finOrderIsoVertexSet`,
  `Papers.arxiv_2012_06358.longCycle`, `Papers.arxiv_2012_06358.sameCycle_longCycle`,
  `Papers.arxiv_2012_06358.orbitCount_longCycle`
- `Papers.arxiv_2012_06358.prefixProd`, `Papers.arxiv_2012_06358.MinimalFactorization`,
  `Papers.arxiv_2012_06358.nonempty_minimalFactorization`,
  `Papers.arxiv_2012_06358.trajectory`, `Papers.arxiv_2012_06358.statT`,
  `Papers.arxiv_2012_06358.statM`, `Papers.arxiv_2012_06358.statM_eq_card_move_trajectory`
- `Papers.arxiv_2012_06358.CayleyTreeOn`, `Papers.arxiv_2012_06358.CayleyTree`,
  `Papers.arxiv_2012_06358.card_cayleyTreeOn`, `Papers.arxiv_2012_06358.card_cayleyTree`,
  `Papers.arxiv_2012_06358.treeDeg`, `Papers.arxiv_2012_06358.greedyPathList`,
  `Papers.arxiv_2012_06358.greedyPath`, `Papers.arxiv_2012_06358.lastGreedyVertex`,
  `Papers.arxiv_2012_06358.degPrimeTwo`
- `Papers.arxiv_2012_06358.exampleTree`, `Papers.arxiv_2012_06358.greedyPath_exampleTree_one`,
  `Papers.arxiv_2012_06358.treeDeg_exampleTree_eight`
- `Papers.arxiv_2012_06358.genG`, `Papers.arxiv_2012_06358.evalGenG`,
  `Papers.arxiv_2012_06358.evalGenG_eq_card_mul_integral_uniformOn`,
  `Papers.arxiv_2012_06358.treeGenG`, `Papers.arxiv_2012_06358.evalTreeGenG`,
  `Papers.arxiv_2012_06358.genF`, `Papers.arxiv_2012_06358.evalGenF`,
  `Papers.arxiv_2012_06358.evalGenFUnivar`

## Source correspondence

Source file: `main.tex`

- Section 1 (Introduction): `vertexSet`, `longCycle`, `MinimalFactorization`, `trajectory`,
  `statT`, `statM`, `genG`, `evalGenG`, `evalGenG_eq_card_mul_integral_uniformOn`.
- Section 2.2 (`bij min fact and cayley trees`, `ex of Li(t)`, `gn with cayley trees`):
  `CayleyTreeOn`, `CayleyTree`, `treeDeg`, `greedyPathList`, `greedyPath`, `lastGreedyVertex`,
  `degPrimeTwo`, `exampleTree`, `greedyPath_exampleTree_one`, `treeDeg_exampleTree_eight`,
  `treeGenG`, `evalTreeGenG`.
- Section 3 (`computation of fn`): `genF`, `evalGenF`, `evalGenFUnivar`, `evalGenF_one_one`,
  `evalGenFUnivar_one_vertex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_06358

/-! ### 1. Vertex Set `{1, ..., n}` and the `n`-Cycle `(1 2 ... n)` -/

/-- The standard label set `{1, ..., n}` of cardinality `n`. -/
abbrev vertexSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n

theorem vertexSet_def (n : ℕ) : vertexSet n = Finset.Icc 1 n := rfl
theorem mem_vertexSet_iff {n k : ℕ} : k ∈ vertexSet n ↔ 1 ≤ k ∧ k ≤ n := Finset.mem_Icc

/-- Cardinality of `vertexSet n`. -/
theorem card_vertexSet (n : ℕ) : (vertexSet n).card = n := by simp

/-- The vertex `1` belongs to `vertexSet n` whenever `1 ≤ n`. -/
theorem one_mem_vertexSet {n : ℕ} (hn : 1 ≤ n) : 1 ∈ vertexSet n :=
  mem_vertexSet_iff.mpr ⟨le_rfl, hn⟩

/-- The vertex `2` belongs to `vertexSet n` whenever `2 ≤ n`. -/
theorem two_mem_vertexSet {n : ℕ} (hn : 2 ≤ n) : 2 ∈ vertexSet n :=
  mem_vertexSet_iff.mpr ⟨by omega, hn⟩

/-- The vertex `n` belongs to `vertexSet n` whenever `1 ≤ n`. -/
theorem self_mem_vertexSet {n : ℕ} (hn : 1 ≤ n) : n ∈ vertexSet n :=
  mem_vertexSet_iff.mpr ⟨hn, le_rfl⟩

/-- `vertexSet n` is nonempty whenever `1 ≤ n`. -/
theorem nonempty_vertexSet {n : ℕ} (hn : 1 ≤ n) : (vertexSet n).Nonempty :=
  ⟨1, one_mem_vertexSet hn⟩

/-- Order isomorphism `Fin n ≃o vertexSet n` sending `i ↦ i + 1` with inverse `v ↦ v - 1`. -/
def finOrderIsoVertexSet (n : ℕ) : Fin n ≃o vertexSet n where
  toFun i := ⟨i.1 + 1, by rw [mem_vertexSet_iff]; omega⟩
  invFun v := ⟨v.1 - 1, by have hv := mem_vertexSet_iff.mp v.2; omega⟩
  left_inv i := by ext; simp
  right_inv v := by ext; have hv := mem_vertexSet_iff.mp v.2; dsimp only; omega
  map_rel_iff' := by intro i j; change i.1 + 1 ≤ j.1 + 1 ↔ i ≤ j; rw [Fin.le_def]; omega

@[simp, grind =] theorem coe_finOrderIsoVertexSet_apply (n : ℕ) (i : Fin n) :
    ((finOrderIsoVertexSet n i : vertexSet n) : ℕ) = i.1 + 1 := rfl
@[simp, grind =] theorem val_finOrderIsoVertexSet_symm_apply (n : ℕ) (v : vertexSet n) :
    ((finOrderIsoVertexSet n).symm v).1 = v.1 - 1 := rfl
theorem finOrderIsoVertexSet_apply (n : ℕ) (i : Fin n) :
    finOrderIsoVertexSet n i = ⟨i.1 + 1, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩ := rfl
theorem finOrderIsoVertexSet_symm_apply (n : ℕ) (v : vertexSet n) :
    (finOrderIsoVertexSet n).symm v =
      ⟨v.1 - 1, by have hv := mem_vertexSet_iff.mp v.2; omega⟩ := rfl

/-- The standard `n`-cycle `(1 2 ... n)` on `vertexSet n`, obtained by conjugating `finRotate n`
along `finOrderIsoVertexSet n`. -/
def longCycle (n : ℕ) : Equiv.Perm (vertexSet n) :=
  (finOrderIsoVertexSet n).toEquiv.permCongr (finRotate n)
theorem longCycle_def (n : ℕ) :
    longCycle n = (finOrderIsoVertexSet n).toEquiv.permCongr (finRotate n) := rfl

/-- For `v ∈ vertexSet n` with `v < n`, `longCycle n` increments the label by `1`. -/
theorem longCycle_apply_lt {n : ℕ} {v : vertexSet n} (h : v.1 < n) :
    (longCycle n v).1 = v.1 + 1 := by
  have hv := mem_vertexSet_iff.mp v.2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [longCycle_def, Equiv.permCongr_apply]
  change (finOrderIsoVertexSet (m + 1)
    (finRotate (m + 1) ((finOrderIsoVertexSet (m + 1)).symm v))).1 = v.1 + 1
  have hsymm : (finOrderIsoVertexSet (m + 1)).symm v = ⟨v.1 - 1, by omega⟩ := Fin.ext rfl
  rw [hsymm, finRotate_of_lt (by omega : v.1 - 1 < m), coe_finOrderIsoVertexSet_apply]
  dsimp only; omega

/-- At the maximal vertex `v = n` (`1 ≤ n`), `longCycle n` wraps around to `1`. -/
theorem longCycle_apply_eq {n : ℕ} (hn : 1 ≤ n) {v : vertexSet n} (h : v.1 = n) :
    (longCycle n v).1 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [longCycle_def, Equiv.permCongr_apply]
  change (finOrderIsoVertexSet (m + 1)
    (finRotate (m + 1) ((finOrderIsoVertexSet (m + 1)).symm v))).1 = 1
  have hsymm : (finOrderIsoVertexSet (m + 1)).symm v = Fin.last m := by ext; simp [h]
  rw [hsymm, finRotate_last]; simp

private lemma longCycle_pow_one_val {n : ℕ} (hn : 1 ≤ n) :
    ∀ {k : ℕ}, k < n → ((longCycle n ^ k) ⟨1, one_mem_vertexSet hn⟩).1 = k + 1
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply]
    have ih := longCycle_pow_one_val hn (by omega : k < n)
    rw [longCycle_apply_lt (by omega), ih]

/-- For `1 ≤ n`, every pair of vertices in `vertexSet n` lies in the same cycle of `longCycle n`. -/
theorem sameCycle_longCycle {n : ℕ} (hn : 1 ≤ n) (u v : vertexSet n) :
    (longCycle n).SameCycle u v := by
  have hone : ∀ w : vertexSet n, (longCycle n).SameCycle ⟨1, one_mem_vertexSet hn⟩ w := fun w ↦ by
    have hw := mem_vertexSet_iff.mp w.2
    refine ⟨(w.1 - 1 : ℕ), ?_⟩
    rw [zpow_natCast]; ext; rw [longCycle_pow_one_val hn (by omega)]; omega
  exact (hone u).symm.trans (hone v)

/-- For `1 ≤ n`, `longCycle n` has exactly `1` orbit on `vertexSet n`. -/
theorem orbitCount_longCycle {n : ℕ} (hn : 1 ≤ n) : TauCeti.orbitCount (longCycle n) = 1 := by
  have _ : Nonempty (vertexSet n) := ⟨⟨1, one_mem_vertexSet hn⟩⟩
  exact TauCeti.orbitCount_eq_one_of_forall_sameCycle (sameCycle_longCycle hn)

/-! ### 2. Ordered Transposition Compositions and Minimal Factorizations `\mathfrak{M}_n` -/

/-- Right-to-left prefix products of an `m`-tuple of permutations `τ`:
`prefixProd τ 0 = 1` and `prefixProd τ j.succ = τ j * prefixProd τ j.castSucc`. -/
def prefixProd {α : Type*} {m : ℕ} (τ : Fin m → Equiv.Perm α) : Fin (m + 1) → Equiv.Perm α :=
  Fin.induction 1 (fun j acc ↦ τ j * acc)
theorem prefixProd_def {α : Type*} {m : ℕ} (τ : Fin m → Equiv.Perm α) :
    prefixProd τ = Fin.induction 1 (fun j acc ↦ τ j * acc) := rfl
@[simp, grind =] theorem prefixProd_zero {α : Type*} {m : ℕ} (τ : Fin m → Equiv.Perm α) :
    prefixProd τ 0 = 1 :=
  Fin.induction_zero (motive := fun _ ↦ Equiv.Perm α) 1 (fun j acc ↦ τ j * acc)
@[simp, grind =] theorem prefixProd_succ {α : Type*} {m : ℕ} (τ : Fin m → Equiv.Perm α)
    (j : Fin m) : prefixProd τ j.succ = τ j * prefixProd τ j.castSucc :=
  Fin.induction_succ (motive := fun _ ↦ Equiv.Perm α) 1 (fun i acc ↦ τ i * acc) j

/-- A minimal factorization of the `n`-cycle `longCycle n`: an `(n - 1)`-tuple of transpositions
`(τ₁, ..., τ_{n-1})` on `vertexSet n` whose composition `τ_{n-1} ∘ ⋯ ∘ τ₁` equals `(1 2 ... n)`. -/
@[ext] structure MinimalFactorization (n : ℕ) where
  /-- The ordered `(n - 1)`-tuple of transpositions on `{1, ..., n}`. -/
  transpositions : Fin (n - 1) → Equiv.Perm (vertexSet n)
  /-- Every factor `transpositions ℓ` is a transposition (`Equiv.Perm.IsSwap`). -/
  isSwap : ∀ ℓ, (transpositions ℓ).IsSwap
  /-- The full composition `τ_{n-1} ∘ ⋯ ∘ τ₁` equals `longCycle n`. -/
  prod_eq : prefixProd transpositions (Fin.last (n - 1)) = longCycle n

/-- Decidable equality on `MinimalFactorization n`, inherited from the tuple of permutations. -/
instance instDecidableEqMinimalFactorization (n : ℕ) : DecidableEq (MinimalFactorization n) :=
  fun f g ↦ decidable_of_iff (f.transpositions = g.transpositions)
    (by rw [MinimalFactorization.ext_iff])

/-- Finite enumeration instance on `MinimalFactorization n`. -/
noncomputable instance instFintypeMinimalFactorization (n : ℕ) :
    Fintype (MinimalFactorization n) :=
  @Fintype.ofFinite (MinimalFactorization n) <| by
    exact Finite.of_injective MinimalFactorization.transpositions
      (fun _ _ ↦ MinimalFactorization.ext)

/-- Discrete measurable space (`⊤`) on `MinimalFactorization n`. -/
instance instMeasurableSpaceMinimalFactorization (n : ℕ) :
    MeasurableSpace (MinimalFactorization n) := ⊤

/-- Every subset of `MinimalFactorization n` is measurable. -/
instance instDiscreteMeasurableSpaceMinimalFactorization (n : ℕ) :
    DiscreteMeasurableSpace (MinimalFactorization n) := ⟨by intro _; trivial⟩

private lemma prefixProd_star_val {n : ℕ} (hn : 2 ≤ n) :
    ∀ (j : Fin (n - 1 + 1)) (v : vertexSet n),
      (prefixProd (fun ℓ : Fin (n - 1) ↦
        Equiv.swap ⟨1, one_mem_vertexSet (by omega)⟩
          ⟨ℓ.1 + 2, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩) j v).1 =
        if v.1 ≤ j.1 then v.1 + 1 else if v.1 = j.1 + 1 then 1 else v.1 := by
  let τ : Fin (n - 1) → Equiv.Perm (vertexSet n) := fun ℓ ↦
    Equiv.swap ⟨1, one_mem_vertexSet (by omega)⟩
      ⟨ℓ.1 + 2, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩
  refine Fin.induction (fun v ↦ ?_) (fun i ih v ↦ ?_)
  · have hv := mem_vertexSet_iff.mp v.2
    simp only [prefixProd_zero, Equiv.Perm.coe_one, id_eq, Fin.val_zero, zero_add]
    split_ifs <;> omega
  · have hv := mem_vertexSet_iff.mp v.2
    rw [prefixProd_succ, Equiv.Perm.mul_apply, Fin.val_succ]
    let w := prefixProd τ i.castSucc v
    have hw : w.1 = if v.1 ≤ i.1 then v.1 + 1 else if v.1 = i.1 + 1 then 1 else v.1 := by
      simpa [w, τ, Fin.val_castSucc] using ih v
    let a : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
    let b : vertexSet n := ⟨i.1 + 2, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩
    change (Equiv.swap a b w).1 = _
    by_cases h1 : v.1 ≤ i.1
    · have hw_val : w.1 = v.1 + 1 := by rw [hw, ite_eq_left_iff.mpr fun c ↦ (c h1).elim]
      have hwa : w ≠ a := fun h ↦ by have := congrArg Subtype.val h; dsimp [a] at this; omega
      have hwb : w ≠ b := fun h ↦ by have := congrArg Subtype.val h; dsimp [b] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hwa hwb, hw_val,
        ite_eq_left_iff.mpr fun c ↦ (c (by omega)).elim]
    · by_cases h2 : v.1 = i.1 + 1
      · have hw_eq : w = a := Subtype.ext <| by
          rw [hw, ite_eq_right_iff.mpr fun c ↦ (h1 c).elim,
            ite_eq_left_iff.mpr fun c ↦ (c h2).elim]
        rw [hw_eq, Equiv.swap_apply_left, ite_eq_left_iff.mpr fun c ↦ (c (by omega)).elim]
        dsimp [b]; omega
      · by_cases h3 : v.1 = i.1 + 2
        · have hw_eq : w = b := Subtype.ext <| by
            rw [hw, ite_eq_right_iff.mpr fun c ↦ (h1 c).elim,
              ite_eq_right_iff.mpr fun c ↦ (h2 c).elim]; exact h3
          rw [hw_eq, Equiv.swap_apply_right, ite_eq_right_iff.mpr fun c ↦ (by omega),
            ite_eq_left_iff.mpr fun c ↦ (c h3).elim]
        · have hw_val : w.1 = v.1 := by
            rw [hw, ite_eq_right_iff.mpr fun c ↦ (h1 c).elim,
              ite_eq_right_iff.mpr fun c ↦ (h2 c).elim]
          have hwa : w ≠ a := fun h ↦ by have := congrArg Subtype.val h; dsimp [a] at this; omega
          have hwb : w ≠ b := fun h ↦ by have := congrArg Subtype.val h; dsimp [b] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hwa hwb, hw_val,
            ite_eq_right_iff.mpr fun c ↦ (by omega), ite_eq_right_iff.mpr fun c ↦ (h3 c).elim]

/-- Explicit star factorization `((1, 2), (1, 3), ..., (1, n))` of `longCycle n` for `2 ≤ n`. -/
def starMinimalFactorization {n : ℕ} (hn : 2 ≤ n) : MinimalFactorization n where
  transpositions ℓ :=
    Equiv.swap ⟨1, one_mem_vertexSet (by omega)⟩
      ⟨ℓ.1 + 2, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩
  isSwap := by
    intro ℓ
    refine ⟨⟨1, one_mem_vertexSet (by omega)⟩,
      ⟨ℓ.1 + 2, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩, ?_, rfl⟩
    intro h; have hval := congrArg Subtype.val h; dsimp only at hval; omega
  prod_eq := by
    ext v; have hv := mem_vertexSet_iff.mp v.2
    rw [prefixProd_star_val hn (Fin.last (n - 1)) v, Fin.val_last]
    by_cases hlt : v.1 < n
    · rw [longCycle_apply_lt hlt, ite_eq_left_iff.mpr fun c ↦ (c (by omega)).elim]
    · rw [longCycle_apply_eq (by omega) (by omega),
        ite_eq_right_iff.mpr fun c ↦ (hlt (by omega)).elim,
        ite_eq_left_iff.mpr fun c ↦ (c (by omega)).elim]

/-- For `2 ≤ n`, the set of minimal factorizations `\mathfrak{M}_n` is nonempty. -/
theorem nonempty_minimalFactorization {n : ℕ} (hn : 2 ≤ n) : Nonempty (MinimalFactorization n) :=
  ⟨starMinimalFactorization hn⟩

/-- Trajectory of vertex `v` after the first `j` transpositions of a minimal factorization `f`. -/
def trajectory {n : ℕ} (f : MinimalFactorization n) (v : vertexSet n) (j : Fin (n - 1 + 1)) :
    vertexSet n := prefixProd f.transpositions j v

theorem trajectory_def {n : ℕ} (f : MinimalFactorization n) (v : vertexSet n)
    (j : Fin (n - 1 + 1)) : trajectory f v j = prefixProd f.transpositions j v := rfl

@[simp, grind =] theorem trajectory_zero {n : ℕ} (f : MinimalFactorization n) (v : vertexSet n) :
    trajectory f v 0 = v := by simp [trajectory_def]

@[simp, grind =] theorem trajectory_succ {n : ℕ} (f : MinimalFactorization n) (v : vertexSet n)
    (ℓ : Fin (n - 1)) :
    trajectory f v ℓ.succ = f.transpositions ℓ (trajectory f v ℓ.castSucc) := by
  simp [trajectory_def]

@[simp, grind =] theorem trajectory_last {n : ℕ} (f : MinimalFactorization n) (v : vertexSet n) :
    trajectory f v (Fin.last (n - 1)) = longCycle n v := by rw [trajectory_def, f.prod_eq]

/-- Transposition occurrence count `\mathbb{T}_k^{(n)}(f)`: the number of indices
`ℓ ∈ Fin (n - 1)` whose transposition moves `k` (`0` if `k ∉ vertexSet n`). -/
def statT {n : ℕ} (f : MinimalFactorization n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin (n - 1) ↦
    ∃ hk : k ∈ vertexSet n, f.transpositions ℓ ⟨k, hk⟩ ≠ ⟨k, hk⟩).card

theorem statT_def {n : ℕ} (f : MinimalFactorization n) (k : ℕ) :
    statT f k = (Finset.univ.filter fun ℓ : Fin (n - 1) ↦
      ∃ hk : k ∈ vertexSet n, f.transpositions ℓ ⟨k, hk⟩ ≠ ⟨k, hk⟩).card := rfl

@[simp, grind =] theorem statT_of_mem {n : ℕ} (f : MinimalFactorization n) {k : ℕ}
    (hk : k ∈ vertexSet n) : statT f k =
      (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ f.transpositions ℓ ⟨k, hk⟩ ≠ ⟨k, hk⟩).card := by
  rw [statT_def]; congr 1; ext ℓ; simp [hk]

@[simp, grind =] theorem statT_of_notMem {n : ℕ} (f : MinimalFactorization n) {k : ℕ}
    (hk : k ∉ vertexSet n) : statT f k = 0 := by
  rw [statT_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro ℓ _ ⟨hk', _⟩; exact hk hk'

/-- Trajectory-move count `\mathbb{M}_k^{(n)}(f)`: the number of steps `ℓ ∈ Fin (n - 1)` at which
the partial product image of `k` changes (`0` if `k ∉ vertexSet n`). -/
def statM {n : ℕ} (f : MinimalFactorization n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ∃ hk : k ∈ vertexSet n,
    prefixProd f.transpositions ℓ.castSucc ⟨k, hk⟩ ≠
      prefixProd f.transpositions ℓ.succ ⟨k, hk⟩).card

theorem statM_def {n : ℕ} (f : MinimalFactorization n) (k : ℕ) :
    statM f k = (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ∃ hk : k ∈ vertexSet n,
      prefixProd f.transpositions ℓ.castSucc ⟨k, hk⟩ ≠
        prefixProd f.transpositions ℓ.succ ⟨k, hk⟩).card := rfl

@[simp, grind =] theorem statM_of_mem {n : ℕ} (f : MinimalFactorization n) {k : ℕ}
    (hk : k ∈ vertexSet n) : statM f k = (Finset.univ.filter fun ℓ : Fin (n - 1) ↦
      prefixProd f.transpositions ℓ.castSucc ⟨k, hk⟩ ≠
        prefixProd f.transpositions ℓ.succ ⟨k, hk⟩).card := by
  rw [statM_def]; congr 1; ext ℓ; simp [hk]

@[simp, grind =] theorem statM_of_notMem {n : ℕ} (f : MinimalFactorization n) {k : ℕ}
    (hk : k ∉ vertexSet n) : statM f k = 0 := by
  rw [statM_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro ℓ _ ⟨hk', _⟩; exact hk hk'

/-- Characterization of `statM f k` (`hk : k ∈ vertexSet n`) as the number of steps `ℓ` where
`f.transpositions ℓ` moves the current trajectory position `trajectory f ⟨k, hk⟩ ℓ.castSucc`. -/
theorem statM_eq_card_move_trajectory {n : ℕ} (f : MinimalFactorization n) {k : ℕ}
    (hk : k ∈ vertexSet n) : statM f k = (Finset.univ.filter fun ℓ : Fin (n - 1) ↦
      f.transpositions ℓ (trajectory f ⟨k, hk⟩ ℓ.castSucc) ≠
        trajectory f ⟨k, hk⟩ ℓ.castSucc).card := by
  rw [statM_of_mem f hk]; congr 1; ext ℓ
  rw [Finset.mem_filter, Finset.mem_filter, prefixProd_succ, Equiv.Perm.mul_apply, ← trajectory_def,
    ne_comm]

/-! ### 3. Cayley Trees `\mathfrak{C}_A` and `\mathfrak{C}_n`, Greedy Paths, and `\deg'_2` -/

/-- The type `\mathfrak{C}_A` of labeled trees whose vertex set is the finite set `A ⊆ ℕ`. -/
def CayleyTreeOn (A : Finset ℕ) : Type := {T : SimpleGraph A // T.IsTree}

/-- The type `\mathfrak{C}_n` of Cayley trees on `{1, ..., n}`. -/
abbrev CayleyTree (n : ℕ) : Type := CayleyTreeOn (vertexSet n)

@[ext]
theorem CayleyTreeOn.ext {A : Finset ℕ} {t₁ t₂ : CayleyTreeOn A} (h : t₁.1 = t₂.1) : t₁ = t₂ :=
  Subtype.ext h

/-- Classical `Fintype` instance on `CayleyTreeOn A`. -/
noncomputable instance instFintypeCayleyTreeOn (A : Finset ℕ) : Fintype (CayleyTreeOn A) :=
  @Fintype.ofFinite (CayleyTreeOn A) <| by
    exact Finite.of_injective (fun t : CayleyTreeOn A ↦ t.1.Adj)
      (fun _ _ h ↦ Subtype.ext (SimpleGraph.ext h))

/-- Discrete measurable space (`⊤`) on `CayleyTreeOn A`. -/
instance instMeasurableSpaceCayleyTreeOn (A : Finset ℕ) : MeasurableSpace (CayleyTreeOn A) := ⊤

/-- Every subset of `CayleyTreeOn A` is measurable. -/
instance instDiscreteMeasurableSpaceCayleyTreeOn (A : Finset ℕ) :
    DiscreteMeasurableSpace (CayleyTreeOn A) := ⟨by intro _; trivial⟩

/-- Cayley's enumeration formula on `A`: for nonempty `A`, `|\mathfrak{C}_A| = |A|^{|A| - 2}`. -/
theorem card_cayleyTreeOn {A : Finset ℕ} (hA : A.Nonempty) :
    Fintype.card (CayleyTreeOn A) = A.card ^ (A.card - 2) := by
  have _ : Nonempty A := hA.to_subtype
  rw [← Nat.card_eq_fintype_card]
  change Nat.card {T : SimpleGraph A // T.IsTree} = A.card ^ (A.card - 2)
  rw [SimpleGraph.natCard_isTree A, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For every nonempty finite label set `A`, `CayleyTreeOn A` is nonempty. -/
theorem nonempty_cayleyTreeOn {A : Finset ℕ} (hA : A.Nonempty) : Nonempty (CayleyTreeOn A) := by
  rw [← Fintype.card_pos_iff, card_cayleyTreeOn hA]; exact Nat.pow_pos hA.card_pos

/-- Cayley's enumeration formula on `{1, ..., n}` (`1 ≤ n`): `|\mathfrak{C}_n| = n^{n - 2}`. -/
theorem card_cayleyTree {n : ℕ} (hn : 1 ≤ n) : Fintype.card (CayleyTree n) = n ^ (n - 2) := by
  rw [card_cayleyTreeOn (nonempty_vertexSet hn), card_vertexSet]

/-- For `1 ≤ n`, `CayleyTree n` is nonempty. -/
theorem nonempty_cayleyTree {n : ℕ} (hn : 1 ≤ n) : Nonempty (CayleyTree n) :=
  nonempty_cayleyTreeOn (nonempty_vertexSet hn)

/-- Degree `\deg_k(t)` of the vertex labeled `k` in `t : CayleyTreeOn A` (`0` if `k ∉ A`). -/
noncomputable def treeDeg {A : Finset ℕ} (t : CayleyTreeOn A) (k : ℕ) : ℕ :=
  if hk : k ∈ A then (t.1.neighborSet ⟨k, hk⟩).ncard else 0

theorem treeDeg_def {A : Finset ℕ} (t : CayleyTreeOn A) (k : ℕ) :
    treeDeg t k = if hk : k ∈ A then (t.1.neighborSet ⟨k, hk⟩).ncard else 0 := rfl

/-- For `v : A`, `treeDeg t v.1` is the neighborhood cardinality `(t.1.neighborSet v).ncard`. -/
theorem treeDeg_coe {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) :
    treeDeg t v.1 = (t.1.neighborSet v).ncard := by simp [treeDeg_def, v.2]

theorem treeDeg_of_mem {A : Finset ℕ} (t : CayleyTreeOn A) {k : ℕ} (hk : k ∈ A) :
    treeDeg t k = (t.1.neighborSet ⟨k, hk⟩).ncard := treeDeg_coe t ⟨k, hk⟩

@[simp, grind =]
theorem treeDeg_of_notMem {A : Finset ℕ} (t : CayleyTreeOn A) {k : ℕ} (hk : k ∉ A) :
    treeDeg t k = 0 := by simp [treeDeg_def, hk]

/-- Finite set of neighbors of `v` in `t` with label strictly greater than `v`. -/
noncomputable def largerNeighbors {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) : Finset A :=
  @Finset.filter A (fun w : A ↦ t.1.Adj v w ∧ v < w) (fun _ ↦ Classical.propDecidable _)
    Finset.univ

@[simp, grind =]
theorem mem_largerNeighbors {A : Finset ℕ} {t : CayleyTreeOn A} {v w : A} :
    w ∈ largerNeighbors t v ↔ t.1.Adj v w ∧ v < w := by unfold largerNeighbors; simp

private lemma card_filter_lt_of_mem_largerNeighbors {A : Finset ℕ} {t : CayleyTreeOn A} {v w : A}
    (hw : w ∈ largerNeighbors t v) :
    (Finset.univ.filter fun u : A ↦ w < u).card <
      (Finset.univ.filter fun u : A ↦ v < u).card := by
  have hvw : v < w := (mem_largerNeighbors.mp hw).2
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans hvw (Finset.mem_filter.mp hu).2⟩) |>.mpr
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩,
      fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

/-- Ordered list of vertices along the greedy increasing-neighbor path starting at `v` in `t`,
excluding `v` itself. At each step, the path moves to the minimum neighbor strictly larger than the
current vertex, terminating when none exists. -/
noncomputable def greedyPathList {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) : List A :=
  if hS : (largerNeighbors t v).Nonempty then
    let w₀ := (largerNeighbors t v).min' hS
    w₀ :: greedyPathList t w₀
  else []
termination_by (Finset.univ.filter fun u : A ↦ v < u).card
decreasing_by
  have hw₀ : (largerNeighbors t v).min' hS ∈ largerNeighbors t v :=
    Finset.min'_mem (largerNeighbors t v) hS
  have hvw₀ : v < (largerNeighbors t v).min' hS := (mem_largerNeighbors.mp hw₀).2
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans hvw₀ (Finset.mem_filter.mp hu).2⟩) |>.mpr
    ⟨(largerNeighbors t v).min' hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₀⟩,
      fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

/-- The finite set `L_k(t)` of vertex labels visited by the greedy increasing-neighbor path from
`k` in `t` (`∅` if `k ∉ A`). -/
noncomputable def greedyPath {A : Finset ℕ} (t : CayleyTreeOn A) (k : ℕ) : Finset ℕ :=
  if hk : k ∈ A then ((greedyPathList t ⟨k, hk⟩).map Subtype.val).toFinset else ∅

theorem greedyPath_def {A : Finset ℕ} (t : CayleyTreeOn A) (k : ℕ) :
    greedyPath t k =
      if hk : k ∈ A then ((greedyPathList t ⟨k, hk⟩).map Subtype.val).toFinset else ∅ := rfl

/-- For `v : A`, `greedyPath t v.1` is the `Finset` of underlying labels in `greedyPathList t v`. -/
theorem greedyPath_coe {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) :
    greedyPath t v.1 = ((greedyPathList t v).map Subtype.val).toFinset := by
  simp [greedyPath_def, v.2]

theorem greedyPath_of_mem {A : Finset ℕ} (t : CayleyTreeOn A) {k : ℕ} (hk : k ∈ A) :
    greedyPath t k = ((greedyPathList t ⟨k, hk⟩).map Subtype.val).toFinset :=
  greedyPath_coe t ⟨k, hk⟩

@[simp, grind =]
theorem greedyPath_of_notMem {A : Finset ℕ} (t : CayleyTreeOn A) {k : ℕ} (hk : k ∉ A) :
    greedyPath t k = ∅ := by simp [greedyPath_def, hk]

/-- When `largerNeighbors t v` is empty, `greedyPathList t v = []`. -/
theorem greedyPathList_of_not_nonempty {A : Finset ℕ} {t : CayleyTreeOn A} {v : A}
    (hS : ¬ (largerNeighbors t v).Nonempty) : greedyPathList t v = [] := by
  rw [greedyPathList]; exact dite_eq_right_of_eq_false (eq_false hS)

/-- When `largerNeighbors t v` is nonempty, `greedyPathList t v` prepends its minimum `w₀`. -/
theorem greedyPathList_of_nonempty {A : Finset ℕ} {t : CayleyTreeOn A} {v : A}
    (hS : (largerNeighbors t v).Nonempty) :
    greedyPathList t v =
      (largerNeighbors t v).min' hS :: greedyPathList t ((largerNeighbors t v).min' hS) := by
  rw [greedyPathList]; exact dite_eq_left_of_eq_true (eq_true hS)

/-- `greedyPathList t v` is empty if and only if every neighbor `w` of `v` satisfies `w ≤ v`. -/
theorem greedyPathList_eq_nil_iff {A : Finset ℕ} {t : CayleyTreeOn A} {v : A} :
    greedyPathList t v = [] ↔ ∀ w : A, t.1.Adj v w → w ≤ v := by
  rw [greedyPathList]
  split_ifs with hS
  · simp only [false_iff]
    obtain ⟨w, hw⟩ := hS; rw [mem_largerNeighbors] at hw; push Not; exact ⟨w, hw.1, hw.2⟩
  · simp only [true_iff]
    intro w hadj; by_contra! hlt; exact hS ⟨w, mem_largerNeighbors.mpr ⟨hadj, hlt⟩⟩

/-- Relational step formula for `greedyPathList`: if `w₀` is the smallest neighbor of `v` strictly
greater than `v`, then `greedyPathList t v = w₀ :: greedyPathList t w₀`. -/
theorem greedyPathList_eq_cons {A : Finset ℕ} (t : CayleyTreeOn A) {v w₀ : A}
    (hadj : t.1.Adj v w₀) (hlt : v < w₀) (hmin : ∀ w : A, t.1.Adj v w → v < w → w₀ ≤ w) :
    greedyPathList t v = w₀ :: greedyPathList t w₀ := by
  have hw₀ : w₀ ∈ largerNeighbors t v := mem_largerNeighbors.mpr ⟨hadj, hlt⟩
  have hS : (largerNeighbors t v).Nonempty := ⟨w₀, hw₀⟩
  have hmin_eq : (largerNeighbors t v).min' hS = w₀ := by
    refine le_antisymm (Finset.min'_le _ _ hw₀) ?_
    have hm := mem_largerNeighbors.mp (Finset.min'_mem _ hS)
    exact hmin _ hm.1 hm.2
  rw [greedyPathList_of_nonempty hS, hmin_eq]

/-- Prepending `v` to `greedyPathList t v` forms an adjacency-and-increasing chain in `t`. -/
theorem isChain_cons_greedyPathList {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) :
    List.IsChain (fun a b : A ↦ t.1.Adj a b ∧ a < b) (v :: greedyPathList t v) := by
  by_cases hS : (largerNeighbors t v).Nonempty
  · rw [greedyPathList_of_nonempty hS]
    have hw₀ := mem_largerNeighbors.mp (Finset.min'_mem (largerNeighbors t v) hS)
    exact List.IsChain.cons_cons hw₀ (isChain_cons_greedyPathList t _)
  · rw [greedyPathList_of_not_nonempty hS]; exact List.IsChain.singleton v
termination_by (Finset.univ.filter fun u : A ↦ v < u).card
decreasing_by exact card_filter_lt_of_mem_largerNeighbors (Finset.min'_mem _ hS)

/-- `v :: greedyPathList t v` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_cons_greedyPathList {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) :
    List.Pairwise (· < ·) (v :: greedyPathList t v) :=
  List.isChain_iff_pairwise.mp <| (isChain_cons_greedyPathList t v).imp fun _ _ h ↦ h.2

/-- `greedyPathList t v` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_greedyPathList {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) :
    List.Pairwise (· < ·) (greedyPathList t v) :=
  (pairwise_lt_cons_greedyPathList t v).tail

/-- Every vertex `w` in `greedyPathList t v` satisfies `v < w`. -/
theorem lt_of_mem_greedyPathList {A : Finset ℕ} {t : CayleyTreeOn A} {v w : A}
    (hw : w ∈ greedyPathList t v) : v < w :=
  List.rel_of_pairwise_cons (pairwise_lt_cons_greedyPathList t v) hw

/-- `greedyPathList t v` has no duplicate vertices. -/
theorem nodup_greedyPathList {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) :
    (greedyPathList t v).Nodup :=
  (pairwise_lt_greedyPathList t v).imp ne_of_lt

/-- Every label `m ∈ greedyPath t v.1` satisfies `v.1 < m`. -/
theorem lt_of_mem_greedyPath {A : Finset ℕ} {t : CayleyTreeOn A} {v : A} {m : ℕ}
    (hm : m ∈ greedyPath t v.1) : v.1 < m := by
  rw [greedyPath_coe, List.mem_toFinset, List.mem_map] at hm
  obtain ⟨w, hw, rfl⟩ := hm; exact lt_of_mem_greedyPathList hw

/-- Every label `m ∈ greedyPath t k` belongs to `A`. -/
theorem mem_of_mem_greedyPath {A : Finset ℕ} {t : CayleyTreeOn A} {k m : ℕ}
    (hm : m ∈ greedyPath t k) : m ∈ A := by
  rw [greedyPath_def] at hm
  split_ifs at hm with hk
  · rw [List.mem_toFinset, List.mem_map] at hm; obtain ⟨w, _, rfl⟩ := hm; exact w.2
  · simp at hm

@[simp]
theorem notMem_greedyPath_self {A : Finset ℕ} (t : CayleyTreeOn A) (k : ℕ) :
    k ∉ greedyPath t k := by
  by_cases hk : k ∈ A
  · exact fun hm ↦ lt_irrefl k (lt_of_mem_greedyPath (v := ⟨k, hk⟩) hm)
  · simp [hk]

/-- The cardinality of `greedyPath t v.1` equals the length of `greedyPathList t v`. -/
theorem card_greedyPath_coe {A : Finset ℕ} (t : CayleyTreeOn A) (v : A) :
    (greedyPath t v.1).card = (greedyPathList t v).length := by
  rw [greedyPath_coe,
    List.toFinset_card_of_nodup ((nodup_greedyPathList t v).map Subtype.coe_injective),
    List.length_map]

/-- `greedyPath t v.1 = ∅` if and only if every neighbor `w` of `v` satisfies `w ≤ v`. -/
theorem greedyPath_eq_empty_iff {A : Finset ℕ} {t : CayleyTreeOn A} {v : A} :
    greedyPath t v.1 = ∅ ↔ ∀ w : A, t.1.Adj v w → w ≤ v := by
  rw [greedyPath_coe, List.toFinset_eq_empty_iff, List.map_eq_nil_iff, greedyPathList_eq_nil_iff]

/-- Step decomposition of `greedyPath`: when `w₀` is the smallest neighbor of `v` strictly greater
than `v`, `greedyPath t v.1 = insert w₀.1 (greedyPath t w₀.1)` with `w₀.1 ∉ greedyPath t w₀.1`. -/
theorem greedyPath_eq_insert {A : Finset ℕ} (t : CayleyTreeOn A) {v w₀ : A}
    (hadj : t.1.Adj v w₀) (hlt : v < w₀) (hmin : ∀ w : A, t.1.Adj v w → v < w → w₀ ≤ w) :
    greedyPath t v.1 = insert w₀.1 (greedyPath t w₀.1) := by
  rw [greedyPath_coe, greedyPathList_eq_cons t hadj hlt hmin, List.map_cons, List.toFinset_cons,
    ← greedyPath_coe]

/-- Cardinality step formula for `greedyPath`: when `w₀` is the smallest neighbor of `v` strictly
greater than `v`, `(greedyPath t v.1).card = (greedyPath t w₀.1).card + 1`. -/
theorem card_greedyPath_eq_succ {A : Finset ℕ} (t : CayleyTreeOn A) {v w₀ : A}
    (hadj : t.1.Adj v w₀) (hlt : v < w₀) (hmin : ∀ w : A, t.1.Adj v w → v < w → w₀ ≤ w) :
    (greedyPath t v.1).card = (greedyPath t w₀.1).card + 1 := by
  rw [greedyPath_eq_insert t hadj hlt hmin,
    Finset.card_insert_of_notMem (notMem_greedyPath_self t _)]

/-! #### Order-Isomorphism Invariance of Degrees and Greedy Paths -/

/-- Equivalence `CayleyTreeOn A ≃ CayleyTreeOn B` induced by a bijection `e : A ≃ B` of label
sets, transporting adjacency via `SimpleGraph.comap e.symm`. -/
def mapCayleyTreeOn {A B : Finset ℕ} (e : A ≃ B) : CayleyTreeOn A ≃ CayleyTreeOn B where
  toFun t := ⟨t.1.comap e.symm, by
    let iso : t.1 ≃g t.1.comap e.symm := { toEquiv := e, map_rel_iff' := by intro x y; simp }
    exact iso.isTree_iff.mp t.2⟩
  invFun t' := ⟨t'.1.comap e, by
    let iso : t'.1 ≃g t'.1.comap e := { toEquiv := e.symm, map_rel_iff' := by intro x y; simp }
    exact iso.isTree_iff.mp t'.2⟩
  left_inv t := by ext x y; simp
  right_inv t' := by ext x y; simp

@[simp, grind =]
theorem mapCayleyTreeOn_adj_apply {A B : Finset ℕ} (e : A ≃ B) (t : CayleyTreeOn A) (x y : A) :
    (mapCayleyTreeOn e t).1.Adj (e x) (e y) ↔ t.1.Adj x y := by
  change t.1.Adj (e.symm (e x)) (e.symm (e y)) ↔ t.1.Adj x y; simp

/-- Transporting `t : CayleyTreeOn A` along any bijection `e : A ≃ B` preserves `treeDeg`. -/
theorem treeDeg_of_equiv {A B : Finset ℕ} (e : A ≃ B) {t : CayleyTreeOn A} {t' : CayleyTreeOn B}
    (hadj : ∀ x y : A, t'.1.Adj (e x) (e y) ↔ t.1.Adj x y) (v : A) :
    treeDeg t' (e v).1 = treeDeg t v.1 := by
  rw [treeDeg_coe, treeDeg_coe]
  have himg : t'.1.neighborSet (e v) = e '' t.1.neighborSet v := by
    ext b
    refine ⟨fun hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩,
      fun ⟨x, hx, hxb⟩ ↦ hxb ▸ (hadj v x).mpr hx⟩
    change t.1.Adj v (e.symm b)
    exact (hadj v (e.symm b)).mp (by rw [e.apply_symm_apply]; exact hb)
  rw [himg, Set.ncard_image_of_injective _ e.injective]

@[simp, grind =]
theorem treeDeg_mapCayleyTreeOn {A B : Finset ℕ} (e : A ≃ B) (t : CayleyTreeOn A) (v : A) :
    treeDeg (mapCayleyTreeOn e t) (e v).1 = treeDeg t v.1 :=
  treeDeg_of_equiv e (mapCayleyTreeOn_adj_apply e t) v

/-- Order-isomorphism covariance of `greedyPathList`: if `φ : A ≃o B` is an order isomorphism and
`t'` is transported from `t` along `φ`, then
`greedyPathList t' (φ v) = (greedyPathList t v).map φ`. -/
theorem greedyPathList_of_orderIso {A B : Finset ℕ} (φ : A ≃o B)
    {t : CayleyTreeOn A} {t' : CayleyTreeOn B}
    (hadj : ∀ x y : A, t'.1.Adj (φ x) (φ y) ↔ t.1.Adj x y) (v : A) :
    greedyPathList t' (φ v) = (greedyPathList t v).map φ := by
  by_cases hS : (largerNeighbors t v).Nonempty
  · let w₀ := (largerNeighbors t v).min' hS
    have hw₀ := mem_largerNeighbors.mp (Finset.min'_mem (largerNeighbors t v) hS)
    have hstep : greedyPathList t' (φ v) = φ w₀ :: greedyPathList t' (φ w₀) := by
      refine greedyPathList_eq_cons t' ((hadj v w₀).mpr hw₀.1) (φ.lt_iff_lt.mpr hw₀.2) ?_
      intro b hbadj hblt
      have hxadj : t.1.Adj v (φ.symm b) :=
        (hadj v (φ.symm b)).mp (by rw [φ.apply_symm_apply]; exact hbadj)
      have hxlt : v < φ.symm b := by rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact hblt
      exact (φ.le_iff_le.mpr (Finset.min'_le _ _ (mem_largerNeighbors.mpr ⟨hxadj, hxlt⟩))).trans_eq
        (φ.apply_symm_apply b)
    rw [greedyPathList_of_nonempty hS, List.map_cons, hstep,
      greedyPathList_of_orderIso φ hadj w₀]
  · rw [greedyPathList_of_not_nonempty hS, List.map_nil, greedyPathList_eq_nil_iff]
    intro b hbadj
    have hxadj : t.1.Adj v (φ.symm b) :=
      (hadj v (φ.symm b)).mp (by rw [φ.apply_symm_apply]; exact hbadj)
    have hxle := (greedyPathList_eq_nil_iff.mp (greedyPathList_of_not_nonempty hS)) (φ.symm b) hxadj
    exact (φ.apply_symm_apply b).symm ▸ φ.le_iff_le.mpr hxle
termination_by (Finset.univ.filter fun u : A ↦ v < u).card
decreasing_by exact card_filter_lt_of_mem_largerNeighbors (Finset.min'_mem _ hS)

@[simp, grind =]
theorem greedyPathList_mapCayleyTreeOn {A B : Finset ℕ} (φ : A ≃o B) (t : CayleyTreeOn A) (v : A) :
    greedyPathList (mapCayleyTreeOn φ.toEquiv t) (φ v) = (greedyPathList t v).map φ :=
  greedyPathList_of_orderIso φ (mapCayleyTreeOn_adj_apply φ.toEquiv t) v

/-- Order-isomorphism invariance of `(greedyPath t v.1).card`. -/
theorem card_greedyPath_of_orderIso {A B : Finset ℕ} (φ : A ≃o B)
    {t : CayleyTreeOn A} {t' : CayleyTreeOn B}
    (hadj : ∀ x y : A, t'.1.Adj (φ x) (φ y) ↔ t.1.Adj x y) (v : A) :
    (greedyPath t' (φ v).1).card = (greedyPath t v.1).card := by
  rw [card_greedyPath_coe, card_greedyPath_coe, greedyPathList_of_orderIso φ hadj v,
    List.length_map]

@[simp, grind =]
theorem card_greedyPath_mapCayleyTreeOn {A B : Finset ℕ} (φ : A ≃o B) (t : CayleyTreeOn A)
    (v : A) :
    (greedyPath (mapCayleyTreeOn φ.toEquiv t) (φ v).1).card = (greedyPath t v.1).card :=
  card_greedyPath_of_orderIso φ (mapCayleyTreeOn_adj_apply φ.toEquiv t) v

/-! #### Terminal Greedy Vertex `lastGreedyVertex` and `\deg'_2` -/

/-- At the terminal vertex `(greedyPathList t v).getLast h` of any nonempty greedy path in
`t : CayleyTreeOn A`, the greedy path from that vertex is empty. -/
theorem greedyPathList_getLast_eq_nil {A : Finset ℕ} (t : CayleyTreeOn A) (v : A)
    (h : greedyPathList t v ≠ []) :
    greedyPathList t ((greedyPathList t v).getLast h) = [] := by
  have hS : (largerNeighbors t v).Nonempty := by
    by_contra hnot; exact h (greedyPathList_of_not_nonempty hnot)
  let w₀ := (largerNeighbors t v).min' hS
  have hcons : greedyPathList t v = w₀ :: greedyPathList t w₀ := greedyPathList_of_nonempty hS
  by_cases hw : greedyPathList t w₀ = []
  · have hlast : (greedyPathList t v).getLast h = w₀ := by simp [hcons, hw]
    rw [hlast, hw]
  · have hlast : (greedyPathList t v).getLast h = (greedyPathList t w₀).getLast hw := by
      simp [hcons, List.getLast_cons hw]
    rw [hlast]; exact greedyPathList_getLast_eq_nil t w₀ hw
termination_by (Finset.univ.filter fun u : A ↦ v < u).card
decreasing_by exact card_filter_lt_of_mem_largerNeighbors (Finset.min'_mem _ hS)

/-- Every neighbor `w` of `(greedyPathList t v).getLast h` in `t : CayleyTreeOn A` satisfies
`w ≤ (greedyPathList t v).getLast h`. -/
theorem adj_getLast_greedyPathList_le {A : Finset ℕ} (t : CayleyTreeOn A) (v : A)
    (h : greedyPathList t v ≠ []) {w : A}
    (hadj : t.1.Adj ((greedyPathList t v).getLast h) w) :
    w ≤ (greedyPathList t v).getLast h :=
  greedyPathList_eq_nil_iff.mp (greedyPathList_getLast_eq_nil t v h) w hadj

/-- On any finite label set `A` with `2 ≤ A.card`, the greedy path starting from a minimum vertex
`v` (`∀ u : A, v ≤ u`) is nonempty. -/
theorem greedyPathList_ne_nil_of_forall_le {A : Finset ℕ} (hA : 2 ≤ A.card) (t : CayleyTreeOn A)
    {v : A} (hmin : ∀ u : A, v ≤ u) : greedyPathList t v ≠ [] := by
  have _ : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨w, hw⟩ : (t.1.neighborSet v).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (t.2.pos_ncard_neighborSet v)
  have hadj : t.1.Adj v w := hw
  exact fun hnil ↦ not_lt_of_ge (greedyPathList_eq_nil_iff.mp hnil w hadj)
    (lt_of_le_of_ne (hmin w) hadj.ne)

/-- For `2 ≤ n` and `t : CayleyTree n`, the greedy path starting at vertex `1` is nonempty. -/
theorem greedyPathList_one_ne_nil {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    greedyPathList t ⟨1, one_mem_vertexSet (by omega)⟩ ≠ [] :=
  greedyPathList_ne_nil_of_forall_le (by rw [card_vertexSet]; exact hn) t fun u ↦
    Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp u.2).1

/-- The terminal vertex of the greedy path `L_1(t)` starting at vertex `1` in `t : CayleyTree n`
(`2 ≤ n`). -/
noncomputable def lastGreedyVertex {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) : vertexSet n :=
  (greedyPathList t ⟨1, one_mem_vertexSet (by omega)⟩).getLast (greedyPathList_one_ne_nil hn t)

theorem lastGreedyVertex_def {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    lastGreedyVertex hn t =
      (greedyPathList t ⟨1, one_mem_vertexSet (by omega)⟩).getLast
        (greedyPathList_one_ne_nil hn t) := rfl

/-- The label of `lastGreedyVertex hn t` belongs to `greedyPath t 1`. -/
theorem mem_greedyPath_lastGreedyVertex {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    (lastGreedyVertex hn t).1 ∈ greedyPath t 1 := by
  rw [greedyPath_of_mem t (one_mem_vertexSet (by omega)), List.mem_toFinset, List.mem_map]
  exact ⟨lastGreedyVertex hn t, List.getLast_mem (greedyPathList_one_ne_nil hn t), rfl⟩

/-- The terminal vertex `lastGreedyVertex hn t` has label strictly greater than `1`. -/
theorem one_lt_lastGreedyVertex {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    1 < (lastGreedyVertex hn t).1 :=
  lt_of_mem_greedyPath (v := ⟨1, one_mem_vertexSet (by omega)⟩)
    (mem_greedyPath_lastGreedyVertex hn t)

/-- No neighbor of `lastGreedyVertex hn t` in `t` has a strictly larger label. -/
theorem adj_lastGreedyVertex_le {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) (w : vertexSet n)
    (hadj : t.1.Adj (lastGreedyVertex hn t) w) : w ≤ lastGreedyVertex hn t :=
  adj_getLast_greedyPathList_le t ⟨1, one_mem_vertexSet (by omega)⟩
    (greedyPathList_one_ne_nil hn t) hadj

/-- Recursive step for `lastGreedyVertex` when the smallest neighbor `w₀` of `1` in `t` has
`greedyPathList t w₀ = []`: the terminal vertex is `w₀` itself. -/
theorem lastGreedyVertex_eq_of_nil {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) {w₀ : vertexSet n}
    (hadj : t.1.Adj ⟨1, one_mem_vertexSet (by omega)⟩ w₀)
    (hmin : ∀ w : vertexSet n, t.1.Adj ⟨1, one_mem_vertexSet (by omega)⟩ w → w₀ ≤ w)
    (hnil : greedyPathList t w₀ = []) : lastGreedyVertex hn t = w₀ := by
  let v₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  have hlt : v₁ < w₀ := lt_of_le_of_ne (Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp w₀.2).1) hadj.ne
  have hcons : greedyPathList t v₁ = [w₀] := by
    rw [greedyPathList_eq_cons t hadj hlt fun w hw _ ↦ hmin w hw, hnil]
  rw [lastGreedyVertex_def]; simp [v₁, hcons]

/-- Recursive step for `lastGreedyVertex` when the smallest neighbor `w₀` of `1` in `t` has
`hne : greedyPathList t w₀ ≠ []`: the terminal vertex equals `(greedyPathList t w₀).getLast hne`. -/
theorem lastGreedyVertex_eq_of_ne_nil {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) {w₀ : vertexSet n}
    (hadj : t.1.Adj ⟨1, one_mem_vertexSet (by omega)⟩ w₀)
    (hmin : ∀ w : vertexSet n, t.1.Adj ⟨1, one_mem_vertexSet (by omega)⟩ w → w₀ ≤ w)
    (hne : greedyPathList t w₀ ≠ []) :
    lastGreedyVertex hn t = (greedyPathList t w₀).getLast hne := by
  let v₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  have hlt : v₁ < w₀ := lt_of_le_of_ne (Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp w₀.2).1) hadj.ne
  have hcons := greedyPathList_eq_cons t hadj hlt fun w hw _ ↦ hmin w hw
  rw [lastGreedyVertex_def]; simp [hcons, List.getLast_cons hne]

/-- Combined recursive step for `lastGreedyVertex` in terms of the smallest neighbor `w₀` of `1`. -/
theorem lastGreedyVertex_step {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) {w₀ : vertexSet n}
    (hadj : t.1.Adj ⟨1, one_mem_vertexSet (by omega)⟩ w₀)
    (hmin : ∀ w : vertexSet n, t.1.Adj ⟨1, one_mem_vertexSet (by omega)⟩ w → w₀ ≤ w) :
    lastGreedyVertex hn t =
      if hne : greedyPathList t w₀ = [] then w₀ else (greedyPathList t w₀).getLast hne := by
  split_ifs with hnil
  · exact lastGreedyVertex_eq_of_nil hn t hadj hmin hnil
  · exact lastGreedyVertex_eq_of_ne_nil hn t hadj hmin hnil

/-- Degree `\deg'_2(t)` of the terminal vertex of the greedy path `L_1(t)` in `t : CayleyTree n`
(`0` for `n < 2`). -/
noncomputable def degPrimeTwo {n : ℕ} (t : CayleyTree n) : ℕ :=
  if hn : 2 ≤ n then treeDeg t (lastGreedyVertex hn t).1 else 0

theorem degPrimeTwo_def {n : ℕ} (t : CayleyTree n) :
    degPrimeTwo t = if hn : 2 ≤ n then treeDeg t (lastGreedyVertex hn t).1 else 0 := rfl

@[simp, grind =] theorem degPrimeTwo_of_two_le {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    degPrimeTwo t = treeDeg t (lastGreedyVertex hn t).1 := by simp [degPrimeTwo_def, hn]

@[simp, grind =] theorem degPrimeTwo_of_lt_two {n : ℕ} (hn : n < 2) (t : CayleyTree n) :
    degPrimeTwo t = 0 := by
  have hnot : ¬ 2 ≤ n := by omega
  simp [degPrimeTwo_def, hnot]

/-! #### Concrete 10-Vertex Benchmark Example -/

/-- The 10-element vertex label set `A = {1, 2, 3, 4, 5, 7, 8, 9, 11, 12}` of the benchmark tree. -/
def exampleVertexSet : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 9, 11, 12}

/-- Unordered edges `{3,1}, {3,2}, {3,4}, {1,11}, {1,12}, {4,8}, {4,9}, {8,5}, {8,7}` of the
10-vertex benchmark tree. -/
def exampleEdges : Finset (Sym2 ℕ) :=
  {s(3, 1), s(3, 2), s(3, 4), s(1, 11), s(1, 12), s(4, 8), s(4, 9), s(8, 5), s(8, 7)}

/-- Underlying `SimpleGraph` of the 10-vertex benchmark tree on `exampleVertexSet`. -/
def exampleGraph : SimpleGraph exampleVertexSet where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∈ exampleEdges
  symm := ⟨by intro u v ⟨hne, hmem⟩; exact ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨by intro _ ⟨hne, _⟩; exact hne rfl⟩

/-- Computable adjacency decidability for `exampleGraph`. -/
instance instDecidableRelExampleGraph : DecidableRel exampleGraph.Adj := fun _ _ ↦ instDecidableAnd

/-- The 10-vertex benchmark tree on `{1, 2, 3, 4, 5, 7, 8, 9, 11, 12}` with edges
`{3,1}, {3,2}, {3,4}, {1,11}, {1,12}, {4,8}, {4,9}, {8,5}, {8,7}`. -/
def exampleTree : CayleyTreeOn exampleVertexSet :=
  ⟨exampleGraph, by
    rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨?_, ?_⟩
    · let v1 : exampleVertexSet := ⟨1, by decide⟩; let r : exampleVertexSet := ⟨3, by decide⟩
      let v4 : exampleVertexSet := ⟨4, by decide⟩; let v8 : exampleVertexSet := ⟨8, by decide⟩
      let _ : Nonempty exampleVertexSet := ⟨r⟩
      have hr1 : exampleGraph.Reachable r v1 := SimpleGraph.Adj.reachable (by decide)
      have hr4 : exampleGraph.Reachable r v4 := SimpleGraph.Adj.reachable (by decide)
      have hr8 : exampleGraph.Reachable r v8 := hr4.trans (SimpleGraph.Adj.reachable (by decide))
      have hreach : ∀ v : exampleVertexSet, exampleGraph.Reachable r v := by
        rintro ⟨val, hmem⟩; fin_cases hmem
        exacts [hr1, SimpleGraph.Adj.reachable (by decide), SimpleGraph.Reachable.refl r, hr4,
          hr8.trans (SimpleGraph.Adj.reachable (by decide)),
          hr8.trans (SimpleGraph.Adj.reachable (by decide)), hr8,
          hr4.trans (SimpleGraph.Adj.reachable (by decide)),
          hr1.trans (SimpleGraph.Adj.reachable (by decide)),
          hr1.trans (SimpleGraph.Adj.reachable (by decide))]
      exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
    · rw [Nat.card_eq_fintype_card, ← exampleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
      decide⟩

/-- On the 10-vertex benchmark tree, the greedy path from `1` visits `{3, 4, 8}`. -/
theorem greedyPath_exampleTree_one : greedyPath exampleTree 1 = {3, 4, 8} := by
  let _ : DecidableRel exampleTree.1.Adj := instDecidableRelExampleGraph
  let v1 : exampleVertexSet := ⟨1, by decide⟩; let v3 : exampleVertexSet := ⟨3, by decide⟩
  let v4 : exampleVertexSet := ⟨4, by decide⟩; let v8 : exampleVertexSet := ⟨8, by decide⟩
  have h8 : greedyPathList exampleTree v8 = [] := greedyPathList_eq_nil_iff.mpr (by decide)
  have h4 : greedyPathList exampleTree v4 = [v8] := by
    rw [greedyPathList_eq_cons exampleTree (v := v4) (w₀ := v8)
      (by decide) (by decide) (by decide), h8]
  have h3 : greedyPathList exampleTree v3 = [v4, v8] := by
    rw [greedyPathList_eq_cons exampleTree (v := v3) (w₀ := v4)
      (by decide) (by decide) (by decide), h4]
  have h1 : greedyPathList exampleTree v1 = [v3, v4, v8] := by
    rw [greedyPathList_eq_cons exampleTree (v := v1) (w₀ := v3)
      (by decide) (by decide) (by decide), h3]
  change greedyPath exampleTree v1.1 = {3, 4, 8}; rw [greedyPath_coe, h1]; decide

/-- On the 10-vertex benchmark tree, the terminal vertex `8` of `L_1` has degree `3`. -/
theorem treeDeg_exampleTree_eight : treeDeg exampleTree 8 = 3 := by
  let v8 : exampleVertexSet := ⟨8, by decide⟩
  change treeDeg exampleTree v8.1 = 3; rw [treeDeg_coe]
  change (exampleGraph.neighborSet v8).ncard = 3
  rw [exampleGraph.ncard_neighborSet v8, SimpleGraph.degree]; decide

/-! ### 4. Multivariate Generating Functions `G_n` and `F_n` -/

/-- Trivariate generating polynomial `G_n(X_0, X_1, X_2) ∈ ℚ[X_0, X_1, X_2]` of minimal
factorizations in `\mathfrak{M}_n` weighted by `(\mathbb{T}_1, \mathbb{T}_2, \mathbb{M}_1)`. -/
noncomputable def genG (n : ℕ) : MvPolynomial (Fin 3) ℚ :=
  ∑ f : MinimalFactorization n,
    MvPolynomial.X 0 ^ statT f 1 * MvPolynomial.X 1 ^ statT f 2 * MvPolynomial.X 2 ^ statM f 1

theorem genG_def (n : ℕ) : genG n = ∑ f : MinimalFactorization n,
    MvPolynomial.X 0 ^ statT f 1 * MvPolynomial.X 1 ^ statT f 2 *
      MvPolynomial.X 2 ^ statM f 1 := rfl

/-- Evaluation of `G_n(x, y, z)` in any commutative ring `R`. -/
noncomputable def evalGenG (n : ℕ) {R : Type*} [CommRing R] (x y z : R) : R :=
  ∑ f : MinimalFactorization n, x ^ statT f 1 * y ^ statT f 2 * z ^ statM f 1

theorem evalGenG_def (n : ℕ) {R : Type*} [CommRing R] (x y z : R) : evalGenG n x y z =
    ∑ f : MinimalFactorization n, x ^ statT f 1 * y ^ statT f 2 * z ^ statM f 1 := rfl

@[simp, grind =] theorem aeval_genG (n : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) :
    MvPolynomial.aeval ![x, y, z] (genG n) = evalGenG n x y z := by
  rw [genG_def, evalGenG_def, map_sum]; exact Finset.sum_congr rfl fun f _ ↦ by simp

/-- Uniform-measure expectation representation of `G_n(x, y, z)` for `2 ≤ n`:
`|\mathfrak{M}_n| · \mathbb{E}[x^{\mathbb{T}_1} y^{\mathbb{T}_2} z^{\mathbb{M}_1}]` equals
`G_n(x, y, z)`. -/
theorem evalGenG_eq_card_mul_integral_uniformOn {n : ℕ} (hn : 2 ≤ n) (x y z : ℝ) :
    (Fintype.card (MinimalFactorization n) : ℝ) *
      ∫ f : MinimalFactorization n, x ^ statT f 1 * y ^ statT f 2 * z ^ statM f 1
        ∂(ProbabilityTheory.uniformOn Set.univ) = evalGenG n x y z := by
  have _ : Nonempty (MinimalFactorization n) := nonempty_minimalFactorization hn
  have hcard_ne : (Fintype.card (MinimalFactorization n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hunif : (ProbabilityTheory.uniformOn (Set.univ : Set (MinimalFactorization n))) =
      (Fintype.card (MinimalFactorization n) : ENNReal)⁻¹ • MeasureTheory.Measure.count := by
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond, MeasureTheory.Measure.restrict_univ,
      MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card]; rfl
  rw [hunif, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count, evalGenG_def]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  exact mul_inv_cancel_left₀ hcard_ne _

/-- Trivariate generating polynomial of Cayley trees in `\mathfrak{C}_n` weighted by
`(\deg_1(t), \deg'_2(t), |L_1(t)|)`. -/
noncomputable def treeGenG (n : ℕ) : MvPolynomial (Fin 3) ℚ :=
  ∑ t : CayleyTree n,
    MvPolynomial.X 0 ^ treeDeg t 1 * MvPolynomial.X 1 ^ degPrimeTwo t *
      MvPolynomial.X 2 ^ (greedyPath t 1).card

theorem treeGenG_def (n : ℕ) : treeGenG n = ∑ t : CayleyTree n,
    MvPolynomial.X 0 ^ treeDeg t 1 * MvPolynomial.X 1 ^ degPrimeTwo t *
      MvPolynomial.X 2 ^ (greedyPath t 1).card := rfl

/-- Evaluation of `\sum_{t ∈ \mathfrak{C}_n} x^{\deg_1(t)} y^{\deg'_2(t)} z^{|L_1(t)|}` in any
commutative ring `R`. -/
noncomputable def evalTreeGenG (n : ℕ) {R : Type*} [CommRing R] (x y z : R) : R :=
  ∑ t : CayleyTree n, x ^ treeDeg t 1 * y ^ degPrimeTwo t * z ^ (greedyPath t 1).card

theorem evalTreeGenG_def (n : ℕ) {R : Type*} [CommRing R] (x y z : R) : evalTreeGenG n x y z =
    ∑ t : CayleyTree n, x ^ treeDeg t 1 * y ^ degPrimeTwo t * z ^ (greedyPath t 1).card := rfl

@[simp, grind =] theorem aeval_treeGenG (n : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) :
    MvPolynomial.aeval ![x, y, z] (treeGenG n) = evalTreeGenG n x y z := by
  rw [treeGenG_def, evalTreeGenG_def, map_sum]; exact Finset.sum_congr rfl fun t _ ↦ by simp

/-- First Cayley-tree trivariate generating polynomial `F_n(X_0, X_1, X_2) ∈ ℚ[X_0, X_1, X_2]`
weighted by `(\deg_1(t), \deg_2(t), |L_1(t)|)`. -/
noncomputable def genF (n : ℕ) : MvPolynomial (Fin 3) ℚ :=
  ∑ t : CayleyTree n,
    MvPolynomial.X 0 ^ treeDeg t 1 * MvPolynomial.X 1 ^ treeDeg t 2 *
      MvPolynomial.X 2 ^ (greedyPath t 1).card

theorem genF_def (n : ℕ) : genF n = ∑ t : CayleyTree n,
    MvPolynomial.X 0 ^ treeDeg t 1 * MvPolynomial.X 1 ^ treeDeg t 2 *
      MvPolynomial.X 2 ^ (greedyPath t 1).card := rfl

/-- Evaluation of `F_n(x, y, z) = \sum_{t ∈ \mathfrak{C}_n} x^{\deg_1(t)} y^{\deg_2(t)}
z^{|L_1(t)|}` in any commutative ring `R`. -/
noncomputable def evalGenF (n : ℕ) {R : Type*} [CommRing R] (x y z : R) : R :=
  ∑ t : CayleyTree n, x ^ treeDeg t 1 * y ^ treeDeg t 2 * z ^ (greedyPath t 1).card

theorem evalGenF_def (n : ℕ) {R : Type*} [CommRing R] (x y z : R) : evalGenF n x y z =
    ∑ t : CayleyTree n, x ^ treeDeg t 1 * y ^ treeDeg t 2 * z ^ (greedyPath t 1).card := rfl

@[simp, grind =] theorem aeval_genF (n : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R] (x y z : R) :
    MvPolynomial.aeval ![x, y, z] (genF n) = evalGenF n x y z := by
  rw [genF_def, evalGenF_def, map_sum]; exact Finset.sum_congr rfl fun t _ ↦ by simp

/-- Univariate Cayley-tree degree generating function
`F_n(x) = \sum_{t ∈ \mathfrak{C}_n} x^{\deg_1(t)}`. -/
noncomputable def evalGenFUnivar (n : ℕ) {R : Type*} [CommRing R] (x : R) : R :=
  ∑ t : CayleyTree n, x ^ treeDeg t 1

theorem evalGenFUnivar_def (n : ℕ) {R : Type*} [CommRing R] (x : R) :
    evalGenFUnivar n x = ∑ t : CayleyTree n, x ^ treeDeg t 1 := rfl

/-- Specializing `F_n(x, y, z)` at `y = 1, z = 1` gives `F_n(x)`. -/
@[simp, grind =] theorem evalGenF_one_one (n : ℕ) {R : Type*} [CommRing R] (x : R) :
    evalGenF n x 1 1 = evalGenFUnivar n x := by simp [evalGenF_def, evalGenFUnivar_def]

/-- On the single-vertex tree set `\mathfrak{C}_1`, `F_1(x) = 1`. -/
@[simp, grind =] theorem evalGenFUnivar_one_vertex {R : Type*} [CommRing R] (x : R) :
    evalGenFUnivar 1 x = 1 := by
  rw [evalGenFUnivar_def]
  have hdeg : ∀ t : CayleyTree 1, treeDeg t 1 = 0 := fun t ↦ by
    have h1 : 1 ∈ vertexSet 1 := one_mem_vertexSet le_rfl
    rw [treeDeg_of_mem t h1]
    have hempty : t.1.neighborSet ⟨1, h1⟩ = ∅ := by
      ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj; have hw := mem_vertexSet_iff.mp w.2
      exact hadj.ne (Subtype.ext (by omega : 1 = w.1))
    rw [hempty, Set.ncard_empty]
  have hsum : (∑ t : CayleyTree 1, x ^ treeDeg t 1) = ∑ _t : CayleyTree 1, (1 : R) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [hdeg t, pow_zero]
  rw [hsum, Finset.sum_const, Finset.card_univ, card_cayleyTree le_rfl]; simp

end Papers.arxiv_2012_06358
