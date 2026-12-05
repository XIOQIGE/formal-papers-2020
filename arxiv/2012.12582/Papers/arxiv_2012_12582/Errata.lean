module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjun Liu, Leroy Chew, Marijn J. H. Heule,
   "Avoiding Monochromatic Rectangles Using Shift Patterns", arXiv:2012.12582 (v1),
   https://arxiv.org/abs/2012.12582. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12582.NecessaryConditions
public import Papers.arxiv_2012_12582.SatEncoding
public import Papers.arxiv_2012_12582.GridSymmetries

/-!
# Formalization Notes: Counterexamples and Witnesses

Machine-checked counterexamples and witnesses for the six compiled-source discrepancies in
`arXiv:2012.12582v1` (*Avoiding Monochromatic Rectangles Using Shift Patterns* by Zhenjun Liu,
Leroy Chew, and Marijn J. H. Heule), proved under standard Lean axioms.

## Main declarations

- `erratum_k_sq_add_by_k_colorable`, `erratum_sq_part_impossible_in_k_cols`: $G_{k^2+k, k}$ vs
  $G_{k^2+k, k^2}$ (`main.tex:745, 4461-4468`).
- `Eq2LiteralBound`, `Eq2LiteralInner`, `eq2SwappedClausesAt`, `eq2SwappedClauses`,
  `erratum_eq2_out_of_bounds`, `erratum_eq2_allZero2x4_missed`,
  `erratum_eq2_swappedClauses_unsound`: Eq. (2) swapped bounds and missing outer quantifiers
  (`main.tex:784`).
- `shiftBoundaryExample4x4`, `isRectFreeColoring_shiftBoundaryExample4x4`,
  `hasGridLeftShift_shiftBoundaryExample4x4`, `erratum_leftOrRightShift_boundary_ne`,
  `erratum_leftOrRightShift_literal_unsat`, `erratum_leftOrRightShift_oob`:
  `LeftOrRightShift` off-by-one upper bounds (`main.tex:1266`).
- `asymRightShift9x3`, `hasGridRightShift_asymRightShift9x3`,
  `erratum_asymRightShift9x3_y_trunc_le`, `erratum_asymRightShift9x3_x_sum_gt`,
  `hasMonochromaticRect_asymRightShift9x3`: Section 4.3 `y`-for-`x` index error
  (`main.tex:1294, 1313`).
- `figure30x25Errata`, `hasMonochromaticRect_figure30x25Errata`,
  `hasGridLeftShift_figure30x25Errata`, `subgridFirstRowCount_figure30x25Errata`,
  `no_rectFree_30_25_leftShift_uniform`: Figure 6 monochromatic rectangle
  and scalar-product impossibility (`main.tex:1716-2481`).
- `subgrid2RowZ4`, `subgrid2RowZ6`, failure of 2-row partial-shift completeness (`topTwoRows`
  from `GridSymmetries`) for `z = 4` and `z = 6` (`main.tex:4450`).
-/

namespace Papers.arxiv_2012_12582

public section

open BooleanFunction

/-! ### 0. Decidable shift verification helpers -/

private lemma block_coord_lt {m z : ℕ} (b : Fin (m / z)) (d : Fin z) :
    b.1 * z + d.1 < m := by
  have h1 : (b.1 + 1) * z ≤ m :=
    (Nat.mul_le_mul_right z b.isLt).trans (Nat.div_mul_le_self m z)
  have hd := d.isLt
  nlinarith

private theorem hasGridLeftShift_of_fin {m n k z : ℕ} (hz : 0 < z) (χ : GridColoring m n k)
    (h : ∀ (br : Fin (m / z)) (bc : Fin (n / z)) (r c : Fin z),
      χ (⟨br.1 * z + r.1, block_coord_lt br r⟩, ⟨bc.1 * z + c.1, block_coord_lt bc c⟩) =
      χ (⟨br.1 * z, block_coord_lt br ⟨0, hz⟩⟩,
         ⟨bc.1 * z + (c + r).1, block_coord_lt bc (c + r)⟩)) :
    HasGridLeftShift z χ := by
  rw [hasGridLeftShift_iff]; intro br bc; rw [hasSubgridLeftShiftAt_iff]; intro hr hc r c
  have hbr : br < m / z := by
    have hle : br + 1 ≤ m / z := (Nat.le_div_iff_mul_le hz).mpr (by nlinarith); omega
  have hbc : bc < n / z := by
    have hle : bc + 1 ≤ n / z := (Nat.le_div_iff_mul_le hz).mpr (by nlinarith); omega
  exact h ⟨br, hbr⟩ ⟨bc, hbc⟩ r c

private theorem hasGridRightShift_of_fin {m n k z : ℕ} (hz : 0 < z) (χ : GridColoring m n k)
    (h : ∀ (br : Fin (m / z)) (bc : Fin (n / z)) (r c : Fin z),
      χ (⟨br.1 * z + r.1, block_coord_lt br r⟩, ⟨bc.1 * z + c.1, block_coord_lt bc c⟩) =
      χ (⟨br.1 * z, block_coord_lt br ⟨0, hz⟩⟩,
         ⟨bc.1 * z + (c - r).1, block_coord_lt bc (c - r)⟩)) :
    HasGridRightShift z χ := by
  rw [hasGridRightShift_iff]; intro br bc; rw [hasSubgridRightShiftAt_iff]; intro hr hc r c
  have hbr : br < m / z := by
    have hle : br + 1 ≤ m / z := (Nat.le_div_iff_mul_le hz).mpr (by nlinarith); omega
  have hbc : bc < n / z := by
    have hle : bc + 1 ≤ n / z := (Nat.le_div_iff_mul_le hz).mpr (by nlinarith); omega
  exact h ⟨br, hbr⟩ ⟨bc, hbc⟩ r c

private theorem hasSingleSubgridLeftShift_of_fin {n k : ℕ} (χ : GridColoring n n k)
    (h : ∀ r c : Fin n, χ (⟨0 * n + r.1, by simp⟩, ⟨0 * n + c.1, by simp⟩) =
      χ (⟨0 * n, by simpa using r.pos⟩, ⟨0 * n + (c + r).1, by simp⟩)) :
    HasSingleSubgridShift χ := by
  rw [hasSingleSubgridShift_iff]; left; rw [hasSubgridLeftShiftAt_iff]
  intro _ _ r c; exact h r c

/-! ### 1. $G_{k^2 + k, k}$ vs $G_{k^2 + k, k^2}$ (`main.tex:745, 4461-4468`) -/

/-- Counterexample for `k = 2` (`k^2 + k + 1 = 7`) refuting `main.tex:745`: adding a row to
$G_{k^2 + k, k}$ preserves $k$-colorability. -/
theorem erratum_k_sq_add_by_k_colorable : IsGridColorable 7 2 2 :=
  isGridColorable_cols_eq 7 2

/-- Every $m \times k$ grid $G_{m, k}$ is trivially $k$-colorable (extending `main.tex:745`). -/
theorem erratum_all_rows_by_k_colorable (m k : ℕ) : IsGridColorable m k k :=
  isGridColorable_cols_eq m k

/-- For `2 ≤ k`, a $k^2 \times k^2$ subgrid part cannot fit inside $k$ columns, showing that
`main.tex:4468` intended $G_{k^2 + k, k^2}$ rather than $G_{k^2 + k, k}$. -/
theorem erratum_sq_part_impossible_in_k_cols (k : ℕ) (hk : 2 ≤ k) : ¬ (k * k ≤ k) := by
  nlinarith

/-! ### 2. Eq. (2) swapped bounds and missing outer quantifiers (`main.tex:784`) -/

/-- Literal 1-based offset range `1 ≤ m₁ ≤ m - j` and `1 ≤ n₁ ≤ n - i` from Eq. (2)
(`main.tex:784`). -/
def Eq2LiteralBound (m n i j n₁ m₁ : ℕ) : Prop :=
  1 ≤ m₁ ∧ m₁ ≤ m - j ∧ 1 ≤ n₁ ∧ n₁ ≤ n - i

/-- Definitional unfolding of `Eq2LiteralBound`. -/
theorem eq2LiteralBound_def (m n i j n₁ m₁ : ℕ) :
    Eq2LiteralBound m n i j n₁ m₁ = (1 ≤ m₁ ∧ m₁ ≤ m - j ∧ 1 ≤ n₁ ∧ n₁ ≤ n - i) := by rfl

/-- Characterization of `Eq2LiteralBound`. -/
@[simp, grind =]
theorem eq2LiteralBound_iff (m n i j n₁ m₁ : ℕ) :
    Eq2LiteralBound m n i j n₁ m₁ ↔ 1 ≤ m₁ ∧ m₁ ≤ m - j ∧ 1 ≤ n₁ ∧ n₁ ≤ n - i := by rfl

/-- Literal inner predicate of Eq. (2) (`main.tex:784`), missing outer quantifiers on `(i, j)`
and testing swapped ranges `1 ≤ m₁ ≤ m - j` and `1 ≤ n₁ ≤ n - i` on `(i + n₁, j + m₁)`. -/
def Eq2LiteralInner (m n k i j : ℕ) (a : ℕ × ℕ × Fin k → Bool) : Prop :=
  ∀ m₁, 1 ≤ m₁ → m₁ ≤ m - j → ∀ n₁, 1 ≤ n₁ → n₁ ≤ n - i → ∀ c : Fin k,
    ¬ (a (i, j, c) = true ∧ a (i + n₁, j, c) = true ∧
       a (i, j + m₁, c) = true ∧ a (i + n₁, j + m₁, c) = true)

/-- Definitional unfolding of `Eq2LiteralInner`. -/
theorem eq2LiteralInner_def (m n k i j : ℕ) (a : ℕ × ℕ × Fin k → Bool) :
    Eq2LiteralInner m n k i j a =
      (∀ m₁, 1 ≤ m₁ → m₁ ≤ m - j → ∀ n₁, 1 ≤ n₁ → n₁ ≤ n - i → ∀ c : Fin k,
        ¬ (a (i, j, c) = true ∧ a (i + n₁, j, c) = true ∧
           a (i, j + m₁, c) = true ∧ a (i + n₁, j + m₁, c) = true)) := by rfl

/-- Characterization of `Eq2LiteralInner`. -/
theorem eq2LiteralInner_iff (m n k i j : ℕ) (a : ℕ × ℕ × Fin k → Bool) :
    Eq2LiteralInner m n k i j a ↔
      ∀ m₁, 1 ≤ m₁ → m₁ ≤ m - j → ∀ n₁, 1 ≤ n₁ → n₁ ≤ n - i → ∀ c : Fin k,
        ¬ (a (i, j, c) = true ∧ a (i + n₁, j, c) = true ∧
           a (i, j + m₁, c) = true ∧ a (i + n₁, j + m₁, c) = true) := by rfl

/-- Out-of-bounds witness for Eq. (2) (`main.tex:784`): on $G_{4, 2}$ at `(i, j) = (1, 1)`,
the literal bound accepts `n₁ = 1, m₁ = 3 ≤ 4 - 1`, giving column `1 + 3 = 4 > 2`. -/
theorem erratum_eq2_out_of_bounds : Eq2LiteralBound 4 2 1 1 1 3 ∧ 2 < 1 + 3 := by
  rw [eq2LiteralBound_iff]
  omega

/-- Guarded 0-based CNF at `(i, j)` with Eq. (2)'s swapped upper bounds `m₁ ≤ m - 1 - j` and
`n₁ ≤ n - 1 - i` (`main.tex:784`). -/
@[expose] def eq2SwappedClausesAt (m n k : ℕ) (i : Fin m) (j : Fin n) :
    BooleanFunction.CNF (gridVarDim m n k) :=
  ((List.range (m - 1 - j.1)).map (· + 1)).flatMap fun m₁ ↦
    ((List.range (n - 1 - i.1)).map (· + 1)).flatMap fun n₁ ↦
      if h : i.1 + n₁ < m ∧ j.1 + m₁ < n then
        (List.finRange k).map fun c ↦
          ({ Literal.mk (gridVarEquiv m n k (i, j, c)) false,
             Literal.mk (gridVarEquiv m n k (⟨i.1 + n₁, h.1⟩, j, c)) false,
             Literal.mk (gridVarEquiv m n k (i, ⟨j.1 + m₁, h.2⟩, c)) false,
             Literal.mk (gridVarEquiv m n k
               (⟨i.1 + n₁, h.1⟩, ⟨j.1 + m₁, h.2⟩, c)) false } :
            Finset (Literal (gridVarDim m n k)))
      else []

/-- Definitional unfolding of `eq2SwappedClausesAt`. -/
theorem eq2SwappedClausesAt_def (m n k : ℕ) (i : Fin m) (j : Fin n) :
    eq2SwappedClausesAt m n k i j =
      ((List.range (m - 1 - j.1)).map (· + 1)).flatMap fun m₁ ↦
        ((List.range (n - 1 - i.1)).map (· + 1)).flatMap fun n₁ ↦
          if h : i.1 + n₁ < m ∧ j.1 + m₁ < n then
            (List.finRange k).map fun c ↦
              ({ Literal.mk (gridVarEquiv m n k (i, j, c)) false,
                 Literal.mk (gridVarEquiv m n k (⟨i.1 + n₁, h.1⟩, j, c)) false,
                 Literal.mk (gridVarEquiv m n k (i, ⟨j.1 + m₁, h.2⟩, c)) false,
                 Literal.mk (gridVarEquiv m n k
                   (⟨i.1 + n₁, h.1⟩, ⟨j.1 + m₁, h.2⟩, c)) false } :
                Finset (Literal (gridVarDim m n k)))
          else [] :=
  rfl

/-- Full 0-based CNF with swapped Eq. (2) bounds across all `(i, j)`. -/
@[expose] def eq2SwappedClauses (m n k : ℕ) : BooleanFunction.CNF (gridVarDim m n k) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
    eq2SwappedClausesAt m n k i j

/-- Definitional unfolding of `eq2SwappedClauses`. -/
theorem eq2SwappedClauses_def (m n k : ℕ) :
    eq2SwappedClauses m n k =
      (List.finRange m).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
        eq2SwappedClausesAt m n k i j :=
  rfl

/-- Monochromatic all-0 coloring of $G_{2, 4}$. -/
@[expose] def allZero2x4 : GridColoring 2 4 1 := fun _ ↦ 0

/-- 2-coloring of $G_{2, 4}$ alternating colors by column parity (`[0, 1, 0, 1]` in both rows). -/
@[expose] def colParity2x4 : GridColoring 2 4 2 :=
  fun p ↦ ⟨p.2.1 % 2, Nat.mod_lt _ (by decide)⟩

/-- Missed-rectangle witness for `allZero2x4` (`main.tex:784`): at `(0, 0)`, swapped bound
`m₁ ≤ 2 - 1 - 0` excludes the `{0, 2}`-column rectangle (`m₁ = 2`), fixing `(i, j) = (0, 1)`
produces zero clauses, and the 1-based inner predicate at `(1, 1)` accepts a 4-corner
assignment on `(1, 1), (2, 1), (1, 3), (2, 3)`, whereas `rectFreeClauses 2 4 1` rejects it. -/
theorem erratum_eq2_allZero2x4_missed :
    ¬ (2 ≤ 2 - 1 - 0) ∧
    evalCNF (eq2SwappedClausesAt 2 4 1 ⟨0, by decide⟩ ⟨1, by decide⟩)
      (assignmentOfColoring allZero2x4) = true ∧
    Eq2LiteralInner 2 4 1 1 1 (fun (r, c, _) ↦
      decide ((r = 1 ∨ r = 2) ∧ (c = 1 ∨ c = 3))) ∧
    HasMonochromaticRect allZero2x4 ∧
    evalCNF (rectFreeClauses 2 4 1) (assignmentOfColoring allZero2x4) = false := by
  refine ⟨by omega, by rw [eq2SwappedClausesAt_def]; simp [evalCNF_nil], ?_, ?_, ?_⟩
  · rw [eq2LiteralInner_iff]
    intro m₁ _ hm₁_ub _ _ _ _ ⟨_, _, h1m, _⟩
    have hlt : 1 + m₁ < 3 := by omega
    simp only [decide_eq_true_eq] at h1m
    omega
  · rw [hasMonochromaticRect_iff]
    exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩,
      by decide, by decide, rfl, rfl, rfl⟩
  · rw [Bool.eq_false_iff, ne_eq, evalCNF_rectFreeClauses_iff]; push Not
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, (0 : Fin 1),
      by decide, by decide, ?_⟩
    simp only [assignmentOfColoring_gridVarEquiv, decide_eq_true_eq]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Even with outer quantifiers over `(i, j)`, `eq2SwappedClauses 2 4 2` accepts `colParity2x4`,
whereas `rectFreeClauses 2 4 2` rejects it (`main.tex:784`). -/
theorem erratum_eq2_swappedClauses_unsound :
    evalCNF (eq2SwappedClauses 2 4 2) (assignmentOfColoring colParity2x4) = true ∧
    HasMonochromaticRect colParity2x4 ∧
    evalCNF (rectFreeClauses 2 4 2) (assignmentOfColoring colParity2x4) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eq2SwappedClauses_def, evalCNF_eq_true_iff]
    intro cl hcl
    simp only [List.mem_flatMap, List.mem_finRange, true_and, eq2SwappedClausesAt_def,
      List.mem_map, List.mem_range] at hcl
    rcases hcl with ⟨i, j, m₁, ⟨dm, hdm, rfl⟩, n₁, ⟨dn, hdn, rfl⟩, hcl⟩
    split_ifs at hcl with hbound
    · rcases List.mem_map.mp hcl with ⟨c, _, rfl⟩
      simp only [evalClause_insert, evalClause_singleton, Literal.eval_mk_false, Bool.or_eq_true,
        Bool.not_eq_true', assignmentOfColoring_gridVarEquiv, decide_eq_false_iff_not]
      have hj0 : j.1 = 0 := by omega
      by_cases hc : colParity2x4 (i, j) = c
      · right; right; left; intro hc'
        have hcol : (colParity2x4 (i, j)).1 = (colParity2x4 (i, ⟨j.1 + (dm + 1), hbound.2⟩)).1 :=
          congrArg Fin.val (hc.trans hc'.symm)
        simp only [colParity2x4, hj0] at hcol
        have hdm0 : dm = 0 := by omega
        subst hdm0; omega
      · exact Or.inl hc
    · exact False.elim (List.not_mem_nil hcl)
  · rw [hasMonochromaticRect_iff]
    exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩,
      by decide, by decide, by decide, by decide, by decide⟩
  · rw [Bool.eq_false_iff, ne_eq, evalCNF_rectFreeClauses_iff]; push Not
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, (0 : Fin 2),
      by decide, by decide, ?_⟩
    simp only [assignmentOfColoring_gridVarEquiv, decide_eq_true_eq]
    exact ⟨by decide, by decide, by decide, by decide⟩

/-! ### 3. `LeftOrRightShift` off-by-one bounds (`main.tex:1266`) -/

/-- Matrix table for `shiftBoundaryExample4x4` (`4 × 4` with 3 colors). -/
@[expose] def shiftBoundaryExample4x4Table : Vector (Vector (Fin 3) 4) 4 :=
  #v[#v[0, 1, 0, 2], #v[1, 0, 2, 0], #v[1, 2, 2, 1], #v[2, 1, 1, 2]]

/-- Explicit rectangle-free 3-coloring of $G_{4, 4}$ with 2-subgrid left shifts, refuting the
inclusive `p ≤ r + b` bound in `LeftOrRightShift` (`main.tex:1266`). -/
@[expose] def shiftBoundaryExample4x4 : GridColoring 4 4 3 :=
  fun p ↦ (shiftBoundaryExample4x4Table[p.1.1])[p.2.1]

/-- `shiftBoundaryExample4x4` is rectangle-free. -/
theorem isRectFreeColoring_shiftBoundaryExample4x4 :
    IsRectFreeColoring shiftBoundaryExample4x4 :=
  isRectFreeColoring_of_rowColorPairs shiftBoundaryExample4x4 (by decide)

/-- Every $2 \times 2$ subgrid of `shiftBoundaryExample4x4` has the left-shift pattern. -/
theorem hasGridLeftShift_shiftBoundaryExample4x4 :
    HasGridLeftShift 2 shiftBoundaryExample4x4 :=
  hasGridLeftShift_of_fin (by decide) shiftBoundaryExample4x4 (by decide)

/-- The literal `p = r + b = 2` boundary cell `(2, 0)` differs in color from `(0, 0)`
(`main.tex:1266`). -/
theorem erratum_leftOrRightShift_boundary_ne :
    shiftBoundaryExample4x4 (⟨2, by decide⟩, ⟨0, by decide⟩) ≠
      shiftBoundaryExample4x4 (⟨0, by decide⟩, ⟨0, by decide⟩) := by decide

/-- Under `shiftBoundaryExample4x4`, the literal `p = r + b = 2, q = c = 0` clauses in
`LeftOrRightShift(0, 0)` (`equalLeftCNF`, `equalRightCNF`, `xorClauses`) are unsatisfiable for
any choice of block flags `(L, R)`. -/
theorem erratum_leftOrRightShift_literal_unsat
    (σ : Fin (bothShiftVarDim 4 4 3 2) → Bool)
    (hσ : (fun v ↦ σ (bothShiftVarEquiv 4 4 3 2 (Sum.inl v))) =
      assignmentOfColoring shiftBoundaryExample4x4) :
    evalCNF (equalLeftCNF 4 4 3 2 0 0 2 0 0 (bothShiftFlagVar 4 4 3 2 0 0 false) ++
      equalRightCNF 4 4 3 2 0 0 2 0 0 (bothShiftFlagVar 4 4 3 2 0 0 true) ++
      xorClauses (bothShiftFlagVar 4 4 3 2 0 0 false)
        (bothShiftFlagVar 4 4 3 2 0 0 true)) σ = false := by
  rw [Bool.eq_false_iff]; intro htrue
  simp only [evalCNF_append, Bool.and_eq_true, evalCNF_xorClauses_eq_true_iff] at htrue
  rcases htrue with ⟨⟨hL, hR⟩, hxor⟩
  have h20 : σ (bothShiftCellVar 4 4 3 2 ⟨2, by decide⟩ ⟨0, by decide⟩ (0 : Fin 3)) = false := by
    rw [bothShiftCellVar_def]
    change (fun v ↦ σ (bothShiftVarEquiv 4 4 3 2 (Sum.inl v))) _ = false
    rw [hσ, assignmentOfColoring_gridVarEquiv]; decide
  have h00 : σ (bothShiftCellVar 4 4 3 2 ⟨0, by decide⟩ ⟨0, by decide⟩ (0 : Fin 3)) = true := by
    rw [bothShiftCellVar_def]
    change (fun v ↦ σ (bothShiftVarEquiv 4 4 3 2 (Sum.inl v))) _ = true
    rw [hσ, assignmentOfColoring_gridVarEquiv]; decide
  have hcolL : leftShiftCol 2 0 0 2 0 = 0 := by rw [leftShiftCol_def]
  have hcolR : rightShiftCol 2 0 0 2 0 = 0 := by rw [rightShiftCol_def]; decide
  rw [equalLeftCNF_def] at hL; dsimp only at hL
  rw [hcolL, dite_eq_left (by omega), evalCNF_condEqualClauses_eq_true_iff] at hL
  rw [equalRightCNF_def] at hR; dsimp only at hR
  rw [hcolR, dite_eq_left (by omega), evalCNF_condEqualClauses_eq_true_iff] at hR
  have hLf : σ (bothShiftFlagVar 4 4 3 2 0 0 false) = true := by
    cases h : σ (bothShiftFlagVar 4 4 3 2 0 0 false)
    · have heq := hL h; rw [h20, h00] at heq; cases heq
    · rfl
  have hRf : σ (bothShiftFlagVar 4 4 3 2 0 0 true) = true := by
    cases h : σ (bothShiftFlagVar 4 4 3 2 0 0 true)
    · have heq := hR h; rw [h20, h00] at heq; cases heq
    · rfl
  exact hxor (hLf.trans hRf.symm)

/-- At block `(1, 1)` with `(r, c) = (2, 2)` and `b = 2`, the literal upper bound `p = r + b = 4`
exceeds the grid height `m = 4` (`main.tex:1266`). -/
theorem erratum_leftOrRightShift_oob : (2 : ℕ) + 2 = 4 ∧ ¬ ((2 : ℕ) + 2 < 4) := by omega

/-! ### 4. Section 4.3 `y`-for-`x` vector length and sum index (`main.tex:1294, 1313`) -/

/-- Matrix table for `asymRightShift9x3` (`9 × 3` with 3 colors). -/
@[expose] def asymRightShift9x3Table : Vector (Vector (Fin 3) 3) 9 :=
  #v[
    #v[0, 1, 2],
    #v[2, 0, 1],
    #v[1, 2, 0],
    #v[0, 0, 1],
    #v[1, 0, 0],
    #v[0, 1, 0],
    #v[0, 0, 2],
    #v[2, 0, 0],
    #v[0, 2, 0]
  ]

/-- Explicit right-shifted 3-coloring of $G_{9, 3}$ (`x = 3, y = 1, z = 3, k = 3`) with first
rows `[0, 1, 2]`, `[0, 0, 1]`, `[0, 0, 2]`, separating the literal `y`-truncated sum from the
true `x`-sum in Proposition 7 (`main.tex:1294, 1313`). -/
@[expose] def asymRightShift9x3 : GridColoring 9 3 3 :=
  fun p ↦ (asymRightShift9x3Table[p.1.1])[p.2.1]

/-- Every $3 \times 3$ subgrid of `asymRightShift9x3` has the right-shift pattern. -/
theorem hasGridRightShift_asymRightShift9x3 : HasGridRightShift 3 asymRightShift9x3 :=
  hasGridRightShift_of_fin (by decide) asymRightShift9x3 (by decide)

/-- `asymRightShift9x3` satisfies the literal `y`-truncated bound (`∑ i : Fin 1, ... = 0 ≤ 3 - 1`)
from `main.tex:1313`. -/
theorem erratum_asymRightShift9x3_y_trunc_le :
    (∑ i : Fin 1,
      ((subgridFirstRowCount (x := 3) (y := 1) (z := 3) asymRightShift9x3 0
          ⟨i.1, by omega⟩ 0) ^ 2 -
        subgridFirstRowCount (x := 3) (y := 1) (z := 3) asymRightShift9x3 0
          ⟨i.1, by omega⟩ 0)) = 0 ∧ 0 ≤ 3 - 1 := by
  rw [subgridFirstRowCount_def]
  decide

/-- `asymRightShift9x3` fails the true `x`-sum (`∑ i : Fin 3, ... = 4 > 3 - 1`) of
`sum_sq_sub_le_of_odd` (Proposition 7). -/
theorem erratum_asymRightShift9x3_x_sum_gt :
    (∑ i : Fin 3,
      ((subgridFirstRowCount (x := 3) (y := 1) (z := 3) asymRightShift9x3 0 i 0) ^ 2 -
        subgridFirstRowCount (x := 3) (y := 1) (z := 3) asymRightShift9x3 0 i 0)) = 4 ∧
    3 - 1 < 4 := by
  rw [subgridFirstRowCount_def]
  decide

/-- `asymRightShift9x3` contains a monochromatic rectangle in color `0` at blocks `1` and `2`
(`(3, 0), (3, 1), (6, 0), (6, 1)`), proving why the `y`-for-`x` bound misses impossibility. -/
theorem hasMonochromaticRect_asymRightShift9x3 : HasMonochromaticRect asymRightShift9x3 := by
  rw [hasMonochromaticRect_iff]
  exact ⟨⟨3, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-! ### 5. Figure 6 (`main.tex:1716-2481`) -/

/-- Matrix table extracted from Figure 6 (`main.tex:1716-2481`). -/
@[expose] def figure30x25ErrataTable : Vector (Vector (Fin 5) 25) 30 :=
  #v[
    #v[2, 0, 3, 4, 1, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 2, 0, 2, 1, 4, 3],
    #v[0, 3, 4, 1, 2, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 4, 3, 0, 2, 1, 2, 1, 4, 3, 0],
    #v[3, 4, 1, 2, 0, 4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 3, 0, 2, 1, 4, 1, 4, 3, 0, 2],
    #v[4, 1, 2, 0, 3, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 0, 2, 1, 4, 3, 4, 3, 0, 2, 1],
    #v[1, 2, 0, 3, 4, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 3, 0, 2, 1, 4],
    #v[0, 3, 4, 1, 2, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 4, 3, 0, 2, 1, 2, 1, 4, 3, 0],
    #v[3, 4, 1, 2, 0, 4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 3, 0, 2, 1, 4, 1, 4, 3, 0, 2],
    #v[4, 1, 2, 0, 3, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 0, 2, 1, 4, 3, 4, 3, 0, 2, 1],
    #v[1, 2, 0, 3, 4, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 3, 0, 2, 1, 4],
    #v[2, 0, 3, 4, 1, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 2, 0, 2, 1, 4, 3],
    #v[3, 4, 1, 2, 0, 4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 3, 0, 2, 1, 4, 1, 4, 3, 0, 2],
    #v[4, 1, 2, 0, 3, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 0, 2, 1, 4, 3, 4, 3, 0, 2, 1],
    #v[1, 2, 0, 3, 4, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 3, 0, 2, 1, 4],
    #v[2, 0, 3, 4, 1, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 2, 0, 2, 1, 4, 3],
    #v[0, 3, 4, 1, 2, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 4, 3, 0, 2, 1, 2, 1, 4, 3, 0],
    #v[4, 1, 2, 0, 3, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 0, 2, 1, 4, 3, 4, 3, 0, 2, 1],
    #v[1, 2, 0, 3, 4, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 3, 0, 2, 1, 4],
    #v[2, 0, 3, 4, 1, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 2, 0, 2, 1, 4, 3],
    #v[0, 3, 4, 1, 2, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 4, 3, 0, 2, 1, 2, 1, 4, 3, 0],
    #v[3, 4, 1, 2, 0, 4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 3, 0, 2, 1, 4, 1, 4, 3, 0, 2],
    #v[1, 2, 0, 3, 4, 2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 3, 0, 2, 1, 4],
    #v[2, 0, 3, 4, 1, 0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 1, 4, 3, 0, 2, 0, 2, 1, 4, 3],
    #v[0, 3, 4, 1, 2, 3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 4, 3, 0, 2, 1, 2, 1, 4, 3, 0],
    #v[3, 4, 1, 2, 0, 4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 3, 0, 2, 1, 4, 1, 4, 3, 0, 2],
    #v[4, 1, 2, 0, 3, 1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 0, 2, 1, 4, 3, 4, 3, 0, 2, 1],
    #v[2, 0, 3, 4, 1, 2, 0, 3, 4, 1, 3, 4, 1, 2, 0, 0, 2, 1, 4, 3, 1, 4, 3, 0, 2],
    #v[0, 3, 4, 1, 2, 0, 3, 4, 1, 2, 4, 1, 2, 0, 3, 2, 1, 4, 3, 0, 4, 3, 0, 2, 1],
    #v[3, 4, 1, 2, 0, 3, 4, 1, 2, 0, 1, 2, 0, 3, 4, 1, 4, 3, 0, 2, 3, 0, 2, 1, 4],
    #v[4, 1, 2, 0, 3, 4, 1, 2, 0, 3, 2, 0, 3, 4, 1, 4, 3, 0, 2, 1, 0, 2, 1, 4, 3],
    #v[1, 2, 0, 3, 4, 1, 2, 0, 3, 4, 0, 3, 4, 1, 2, 3, 0, 2, 1, 4, 2, 1, 4, 3, 0]
  ]

/-- Explicit 5-coloring shown in Figure 6 (`main.tex:1716-2481`), with
color encoding `0 = white, 1 = red, 2 = cyan, 3 = gold, 4 = darkblue`. -/
@[expose] def figure30x25Errata : GridColoring 30 25 5 :=
  fun p ↦ (figure30x25ErrataTable[p.1.1])[p.2.1]

/-- `figure30x25Errata` contains a monochromatic cyan (`2`) rectangle at `(0, 0), (0, 9), (9, 0),
(9, 9)` (`main.tex:1716-2481`). -/
theorem hasMonochromaticRect_figure30x25Errata : HasMonochromaticRect figure30x25Errata := by
  rw [hasMonochromaticRect_iff]
  exact ⟨⟨0, by decide⟩, ⟨9, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `figure30x25Errata` is not rectangle-free. -/
theorem not_isRectFreeColoring_figure30x25Errata : ¬ IsRectFreeColoring figure30x25Errata := by
  rw [isRectFreeColoring_def]
  exact not_not.mpr hasMonochromaticRect_figure30x25Errata

/-- Every $5 \times 5$ subgrid of `figure30x25Errata` (including the 6th block-row) has the
left-shift pattern. -/
theorem hasGridLeftShift_figure30x25Errata : HasGridLeftShift 5 figure30x25Errata :=
  hasGridLeftShift_of_fin (by decide) figure30x25Errata (by decide)

/-- Every color occurs exactly once in the first row of every $5 \times 5$ subgrid of
`figure30x25Errata`. -/
theorem subgridFirstRowCount_figure30x25Errata (c : Fin 5) (i : Fin 6) (j : Fin 5) :
    subgridFirstRowCount (x := 6) (y := 5) (z := 5) figure30x25Errata c i j = 1 := by
  rw [subgridFirstRowCount_eq]
  revert c i j
  decide

/-- No 5-coloring of $G_{30, 25}$ with uniform 5-subgrid left shifts and `v_{c,i,j} = 1`
everywhere can be rectangle-free, because `dotProduct_subgridFirstRowCount_le` forces `6 ≤ 5`. -/
theorem no_rectFree_30_25_leftShift_uniform (χ : GridColoring 30 25 5)
    (hshift : HasGridLeftShift 5 χ)
    (hcnt : ∀ (c : Fin 5) (i : Fin 6) (j : Fin 5),
      subgridFirstRowCount (x := 6) (y := 5) (z := 5) χ c i j = 1) :
    ¬ IsRectFreeColoring χ := by
  intro hrect
  have hle := dotProduct_subgridFirstRowCount_le (x := 6) (y := 5) (z := 5) (k := 5)
    hrect (Or.inr hshift) (j₁ := (0 : Fin 5)) (j₂ := (1 : Fin 5)) (by decide) (0 : Fin 5)
  simp only [hcnt, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  omega

/-! ### 6. Failure of 2-row partial-shift completeness for `z ∈ {4, 6}` (`main.tex:4450`) -/

/-- Matrix table for `subgrid2RowZ4` (`4 × 4` left shift with row 0 `![0, 1, 0, 2]`). -/
@[expose] def subgrid2RowZ4Table : Vector (Vector (Fin 3) 4) 4 :=
  #v[
    #v[0, 1, 0, 2],
    #v[1, 0, 2, 0],
    #v[0, 2, 0, 1],
    #v[2, 0, 1, 0]
  ]

/-- Left-shift $4 \times 4$ subgrid (`z = 4`) with row 0 `![0, 1, 0, 2]` (`main.tex:4450`). -/
@[expose] def subgrid2RowZ4 : GridColoring 4 4 3 :=
  fun p ↦ (subgrid2RowZ4Table[p.1.1])[p.2.1]

/-- `subgrid2RowZ4` has the single-subgrid left-shift pattern. -/
theorem hasSingleSubgridShift_subgrid2RowZ4 : HasSingleSubgridShift subgrid2RowZ4 :=
  hasSingleSubgridLeftShift_of_fin subgrid2RowZ4 (by decide)

/-- The top two rows of `subgrid2RowZ4` are rectangle-free (`main.tex:4450`). -/
theorem isRectFreeColoring_topTwoRows_subgrid2RowZ4 :
    IsRectFreeColoring (topTwoRows (by decide) subgrid2RowZ4) :=
  isRectFreeColoring_of_rowColorPairs (topTwoRows (by decide) subgrid2RowZ4) (by decide)

/-- The full $4 \times 4$ subgrid `subgrid2RowZ4` has a monochromatic rectangle at
`(0, 0), (0, 2), (2, 0), (2, 2)`, refuting 2-row partial-shift completeness for `z = 4`. -/
theorem hasMonochromaticRect_subgrid2RowZ4 : HasMonochromaticRect subgrid2RowZ4 := by
  rw [hasMonochromaticRect_iff]
  exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `subgrid2RowZ4` is not rectangle-free. -/
theorem not_isRectFreeColoring_subgrid2RowZ4 : ¬ IsRectFreeColoring subgrid2RowZ4 := by
  rw [isRectFreeColoring_def]
  exact not_not.mpr hasMonochromaticRect_subgrid2RowZ4

/-- Matrix table for `subgrid2RowZ6` (`6 × 6` left shift with row 0 `![0, 1, 2, 0, 3, 4]`). -/
@[expose] def subgrid2RowZ6Table : Vector (Vector (Fin 5) 6) 6 :=
  #v[
    #v[0, 1, 2, 0, 3, 4],
    #v[1, 2, 0, 3, 4, 0],
    #v[2, 0, 3, 4, 0, 1],
    #v[0, 3, 4, 0, 1, 2],
    #v[3, 4, 0, 1, 2, 0],
    #v[4, 0, 1, 2, 0, 3]
  ]

/-- Left-shift $6 \times 6$ subgrid (`z = 6`) with row 0 `![0, 1, 2, 0, 3, 4]`
(`main.tex:4450`). -/
@[expose] def subgrid2RowZ6 : GridColoring 6 6 5 :=
  fun p ↦ (subgrid2RowZ6Table[p.1.1])[p.2.1]

/-- `subgrid2RowZ6` has the single-subgrid left-shift pattern. -/
theorem hasSingleSubgridShift_subgrid2RowZ6 : HasSingleSubgridShift subgrid2RowZ6 :=
  hasSingleSubgridLeftShift_of_fin subgrid2RowZ6 (by decide)

/-- The top two rows of `subgrid2RowZ6` are rectangle-free (`main.tex:4450`). -/
theorem isRectFreeColoring_topTwoRows_subgrid2RowZ6 :
    IsRectFreeColoring (topTwoRows (by decide) subgrid2RowZ6) :=
  isRectFreeColoring_of_rowColorPairs (topTwoRows (by decide) subgrid2RowZ6) (by decide)

/-- The full $6 \times 6$ subgrid `subgrid2RowZ6` has a monochromatic rectangle at
`(0, 0), (0, 3), (3, 0), (3, 3)`, refuting 2-row partial-shift completeness for `z = 6`. -/
theorem hasMonochromaticRect_subgrid2RowZ6 : HasMonochromaticRect subgrid2RowZ6 := by
  rw [hasMonochromaticRect_iff]
  exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `subgrid2RowZ6` is not rectangle-free. -/
theorem not_isRectFreeColoring_subgrid2RowZ6 : ¬ IsRectFreeColoring subgrid2RowZ6 := by
  rw [isRectFreeColoring_def]
  exact not_not.mpr hasMonochromaticRect_subgrid2RowZ6

end

end Papers.arxiv_2012_12582
