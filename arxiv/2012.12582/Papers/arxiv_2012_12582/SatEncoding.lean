module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjun Liu, Leroy Chew, Marijn Heule,
   "Avoiding Monochromatic Rectangles Using Shift Patterns", arXiv:2012.12582 (v1),
   https://arxiv.org/abs/2012.12582. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CNFRename
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2012_12582.Defs

/-!
# Propositional SAT Encodings for Grid Colorings and Shift Patterns

Propositional CNF encodings and soundness/completeness theorems for `arXiv:2012.12582v1`,
*Avoiding Monochromatic Rectangles Using Shift Patterns* by Zhenjun Liu, Leroy Chew, and Marijn
Heule, built on `BooleanFunction.CNF` from `PaperLib.Combinatorics.BooleanFunction.CNFRename`
and verified under standard Lean axioms.

## Main declarations

- `gridVarDim`, `gridVarEquiv`: finite `Fin (m * (n * k))` variable indexing for cell-color pairs
  `(i, j, c)`.
- `cellUniqueCNF`, `rectFreeClauses`, `gridColoringCNF`, `assignmentOfColoring`,
  `satisfiable_gridColoringCNF_iff`: preliminary grid coloring encoding (Eqs. 1–2) and equivalence
  with `IsGridColorable m n k`.
- `leftShiftCol`, `rightShiftCol`, `gridLeftShiftEqualCNF`,
  `satisfiable_gridLeftShiftEqualCNF_iff`: equality-clause left-shift encoding (`main.tex:1257`).
- `boolEquivFinTwo`, `bothShiftFlagDim`, `bothShiftVarDim`, `bothShiftFlagEquiv`,
  `bothShiftVarEquiv`, `bothShiftCellVar`, `bothShiftFlagVar`: finite variable indexing for
  both-direction subgrid shift patterns with auxiliary block flags `(L, R)`.
- `equalLeftCNF`, `equalRightCNF`, `leftOrRightShiftBlockCNF`, `gridBothShiftCNF`,
  `satisfiable_gridBothShiftCNF_iff`: both-direction shift encoding with block flags `(L, R)`
  (`main.tex:1264-1267`).
- `DirectShiftCell`, `leftShiftReduceCell`, `leftShiftReduceVar`, `directShiftVarDim`,
  `directShiftVarEquiv`, `directLeftShiftCNF`, `satisfiable_directLeftShiftCNF_iff`:
  variable-substitution left-shift encoding via `BooleanFunction.CNF.mapVars` using variables only
  for row 0 of complete `b × b` subgrids and ungrouped cells (`main.tex:1271`).

## Source correspondence

- `section:prelim` (`main.tex:773-786`): Eqs. (1)–(2), `AtLeastOne`, `AtMostOne`.
- `section:pattern` (`main.tex:1256-1272`): `Equal`, `EqualLeft`, `EqualRight`,
  `LeftOrRightShift`, `XOR`, and direct row-0 variable substitution.

## Formalization Notes

Eq. (2) (`main.tex:784`) and `LeftOrRightShift` (`main.tex:1266`) contain indexing typos (swapped
bounds `m - j`, `n - i` and inclusive upper bounds `≤ r + b`, `≤ c + b`); this module formalizes
the corrected ranges (`1 ≤ n₁ ≤ m - 1 - i`, `1 ≤ m₁ ≤ n - 1 - j` and `r + 1 ≤ p < r + b`,
`c ≤ q < c + b` with Euclidean modulo `b`). See `Papers/arxiv_2012_12582/README.md`
(`## Formalization Notes`).
-/

namespace Papers.arxiv_2012_12582

public section

open BooleanFunction

/-! ### 1. Finite variable indexing for grid colorings -/

/-- Total number of propositional variables `m * (n * k)` in the basic `G_{m, n}` `k`-coloring
SAT encoding. -/
@[expose] def gridVarDim (m n k : ℕ) : ℕ := m * (n * k)

/-- Definitional unfolding of `gridVarDim`. -/
theorem gridVarDim_def (m n k : ℕ) : gridVarDim m n k = m * (n * k) := rfl

/-- Canonical equivalence between cell-color triples `Fin m × Fin n × Fin k` and flat SAT
variable indices `Fin (gridVarDim m n k)`. -/
@[expose] def gridVarEquiv (m n k : ℕ) : Fin m × Fin n × Fin k ≃ Fin (gridVarDim m n k) :=
  (Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv

/-- Definitional unfolding of `gridVarEquiv`. -/
theorem gridVarEquiv_def (m n k : ℕ) :
    gridVarEquiv m n k =
      (Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv :=
  rfl

/-- Explicit index formula for `gridVarEquiv`. -/
@[simp, grind =]
theorem gridVarEquiv_apply (m n k : ℕ) (i : Fin m) (j : Fin n) (c : Fin k) :
    (gridVarEquiv m n k (i, j, c) : ℕ) = c.1 + k * j.1 + (n * k) * i.1 :=
  rfl

/-! ### 2. Preliminary grid coloring CNF (`main.tex:773-786`) -/

/-- Eq. (1) (`main.tex:778`): each cell `(i, j)` gets a unique color in `Fin k`, encoded via
`BooleanFunction.naiveExactOneClauses`. -/
@[expose] def cellUniqueCNF (m n k : ℕ) : BooleanFunction.CNF (gridVarDim m n k) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
    naiveExactOneClauses (fun c : Fin k ↦ gridVarEquiv m n k (i, j, c))

/-- Definitional unfolding of `cellUniqueCNF`. -/
theorem cellUniqueCNF_def (m n k : ℕ) :
    cellUniqueCNF m n k =
      (List.finRange m).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
        naiveExactOneClauses (fun c : Fin k ↦ gridVarEquiv m n k (i, j, c)) :=
  rfl

/-- Corrected Eq. (2) (`main.tex:784`): no rectangle with `1 ≤ n₁ ≤ m - 1 - i` and
`1 ≤ m₁ ≤ n - 1 - j` is monochromatic in color `c`. -/
@[expose] def rectFreeClauses (m n k : ℕ) : BooleanFunction.CNF (gridVarDim m n k) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
    ((List.range (m - 1 - i.1)).map (· + 1)).flatMap fun n₁ ↦
      ((List.range (n - 1 - j.1)).map (· + 1)).flatMap fun m₁ ↦
        if h : i.1 + n₁ < m ∧ j.1 + m₁ < n then
          (List.finRange k).map fun c ↦
            ({ Literal.mk (gridVarEquiv m n k (i, j, c)) false,
               Literal.mk (gridVarEquiv m n k (⟨i.1 + n₁, h.1⟩, j, c)) false,
               Literal.mk (gridVarEquiv m n k (i, ⟨j.1 + m₁, h.2⟩, c)) false,
               Literal.mk (gridVarEquiv m n k (⟨i.1 + n₁, h.1⟩, ⟨j.1 + m₁, h.2⟩, c)) false } :
              Finset (Literal (gridVarDim m n k)))
        else []

/-- Definitional unfolding of `rectFreeClauses`. -/
theorem rectFreeClauses_def (m n k : ℕ) :
    rectFreeClauses m n k =
      (List.finRange m).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
        ((List.range (m - 1 - i.1)).map (· + 1)).flatMap fun n₁ ↦
          ((List.range (n - 1 - j.1)).map (· + 1)).flatMap fun m₁ ↦
            if h : i.1 + n₁ < m ∧ j.1 + m₁ < n then
              (List.finRange k).map fun c ↦
                ({ Literal.mk (gridVarEquiv m n k (i, j, c)) false,
                   Literal.mk (gridVarEquiv m n k (⟨i.1 + n₁, h.1⟩, j, c)) false,
                   Literal.mk (gridVarEquiv m n k (i, ⟨j.1 + m₁, h.2⟩, c)) false,
                   Literal.mk (gridVarEquiv m n k (⟨i.1 + n₁, h.1⟩, ⟨j.1 + m₁, h.2⟩, c)) false } :
                  Finset (Literal (gridVarDim m n k)))
            else [] :=
  rfl

/-- Preliminary SAT encoding of a rectangle-free `k`-coloring of `G_{m, n}`
(`main.tex:778-786`). -/
@[expose] def gridColoringCNF (m n k : ℕ) : BooleanFunction.CNF (gridVarDim m n k) :=
  cellUniqueCNF m n k ++ rectFreeClauses m n k

/-- Definitional unfolding of `gridColoringCNF`. -/
theorem gridColoringCNF_def (m n k : ℕ) :
    gridColoringCNF m n k = cellUniqueCNF m n k ++ rectFreeClauses m n k :=
  rfl

/-- Boolean variable assignment on `Fin (gridVarDim m n k)` induced by a grid coloring `χ`. -/
@[expose] def assignmentOfColoring {m n k : ℕ} (χ : GridColoring m n k) :
    Fin (gridVarDim m n k) → Bool :=
  fun v ↦
    let p := (gridVarEquiv m n k).symm v
    decide (χ (p.1, p.2.1) = p.2.2)

/-- Definitional unfolding of `assignmentOfColoring`. -/
theorem assignmentOfColoring_def {m n k : ℕ} (χ : GridColoring m n k) :
    assignmentOfColoring χ = fun v ↦
      let p := (gridVarEquiv m n k).symm v
      decide (χ (p.1, p.2.1) = p.2.2) :=
  rfl

/-- Evaluation of `assignmentOfColoring χ` at cell-color triple `(i, j, c)`. -/
@[simp, grind =]
theorem assignmentOfColoring_gridVarEquiv {m n k : ℕ} (χ : GridColoring m n k)
    (i : Fin m) (j : Fin n) (c : Fin k) :
    assignmentOfColoring χ (gridVarEquiv m n k (i, j, c)) = decide (χ (i, j) = c) := by
  simp [assignmentOfColoring]

private lemma evalClause_neg_four_eq_true_iff {d : ℕ} (a b c e : Fin d) (σ : Fin d → Bool) :
    evalClause ({ Literal.mk a false, Literal.mk b false,
        Literal.mk c false, Literal.mk e false } : Finset (Literal d)) σ = true ↔
      ¬ (σ a = true ∧ σ b = true ∧ σ c = true ∧ σ e = true) := by
  simp only [evalClause_insert, evalClause_singleton, Literal.eval_mk_false, Bool.or_eq_true,
    Bool.not_eq_true']
  cases σ a <;> cases σ b <;> cases σ c <;> cases σ e <;> decide

/-- `cellUniqueCNF m n k` holds iff each cell `(i, j)` has a unique `true` color variable. -/
theorem evalCNF_cellUniqueCNF_iff {m n k : ℕ} (σ : Fin (gridVarDim m n k) → Bool) :
    evalCNF (cellUniqueCNF m n k) σ = true ↔
      ∀ (i : Fin m) (j : Fin n),
        ∃! c : Fin k, σ (gridVarEquiv m n k (i, j, c)) = true := by
  rw [cellUniqueCNF_def, evalCNF_eq_true_iff]
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro h i j
    have hcell : evalCNF
        (naiveExactOneClauses (fun c : Fin k ↦ gridVarEquiv m n k (i, j, c))) σ = true :=
      evalCNF_eq_true_iff.mpr fun cl hcl ↦ h cl ⟨i, j, hcl⟩
    exact (isExactOne_iff).mp ((evalCNF_naiveExactOneClauses_eq_true_iff).mp hcell)
  · intro h cl ⟨i, j, hcl⟩
    have hcell : evalCNF
        (naiveExactOneClauses (fun c : Fin k ↦ gridVarEquiv m n k (i, j, c))) σ = true :=
      (evalCNF_naiveExactOneClauses_eq_true_iff).mpr ((isExactOne_iff).mpr (h i j))
    exact (evalCNF_eq_true_iff.mp hcell) cl hcl

/-- `rectFreeClauses m n k` holds iff no ordered rectangle `i₁ < i₂`, `j₁ < j₂` has all four
corners assigned `true` in color `c`. -/
theorem evalCNF_rectFreeClauses_iff {m n k : ℕ} (σ : Fin (gridVarDim m n k) → Bool) :
    evalCNF (rectFreeClauses m n k) σ = true ↔
      ∀ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (c : Fin k), i₁ < i₂ → j₁ < j₂ →
        ¬ (σ (gridVarEquiv m n k (i₁, j₁, c)) = true ∧
           σ (gridVarEquiv m n k (i₂, j₁, c)) = true ∧
           σ (gridVarEquiv m n k (i₁, j₂, c)) = true ∧
           σ (gridVarEquiv m n k (i₂, j₂, c)) = true) := by
  rw [rectFreeClauses_def, evalCNF_eq_true_iff]
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_range]
  constructor
  · intro h i₁ i₂ j₁ j₂ c hi hj hbad
    have := i₂.isLt; have := j₂.isLt
    have hi' : i₁.1 < i₂.1 := hi; have hj' : j₁.1 < j₂.1 := hj
    have hbound : i₁.1 + (i₂.1 - i₁.1) < m ∧ j₁.1 + (j₂.1 - j₁.1) < n := by omega
    let cl : Finset (Literal (gridVarDim m n k)) :=
      { Literal.mk (gridVarEquiv m n k (i₁, j₁, c)) false,
        Literal.mk (gridVarEquiv m n k (⟨i₁.1 + (i₂.1 - i₁.1), hbound.1⟩, j₁, c)) false,
        Literal.mk (gridVarEquiv m n k (i₁, ⟨j₁.1 + (j₂.1 - j₁.1), hbound.2⟩, c)) false,
        Literal.mk (gridVarEquiv m n k
          (⟨i₁.1 + (i₂.1 - i₁.1), hbound.1⟩, ⟨j₁.1 + (j₂.1 - j₁.1), hbound.2⟩, c)) false }
    have hcl : evalClause cl σ = true := by
      refine h cl ⟨i₁, j₁, i₂.1 - i₁.1, ⟨i₂.1 - i₁.1 - 1, by omega, by omega⟩,
        j₂.1 - j₁.1, ⟨j₂.1 - j₁.1 - 1, by omega, by omega⟩, ?_⟩
      rw [dite_eq_left hbound, List.mem_map]
      exact ⟨c, List.mem_finRange c, rfl⟩
    have hi₂ : (⟨i₁.1 + (i₂.1 - i₁.1), hbound.1⟩ : Fin m) = i₂ := Fin.ext (by dsimp; omega)
    have hj₂ : (⟨j₁.1 + (j₂.1 - j₁.1), hbound.2⟩ : Fin n) = j₂ := Fin.ext (by dsimp; omega)
    rw [evalClause_neg_four_eq_true_iff, hi₂, hj₂] at hcl
    exact hcl hbad
  · intro h cl ⟨i, j, n₁, ⟨d₁, hd₁, hn₁⟩, m₁, ⟨d₂, hd₂, hm₁⟩, hcl⟩
    subst hn₁ hm₁; split_ifs at hcl with hbound
    · rcases List.mem_map.mp hcl with ⟨c, _, rfl⟩
      rw [evalClause_neg_four_eq_true_iff]
      exact h i ⟨i.1 + (d₁ + 1), hbound.1⟩ j ⟨j.1 + (d₂ + 1), hbound.2⟩ c
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    · exact False.elim (List.not_mem_nil hcl)

/-- A Boolean assignment satisfies `gridColoringCNF m n k` iff it is the indicator assignment of a
rectangle-free `k`-coloring `χ` of `G_{m, n}`. -/
theorem evalCNF_gridColoringCNF_iff {m n k : ℕ} (σ : Fin (gridVarDim m n k) → Bool) :
    evalCNF (gridColoringCNF m n k) σ = true ↔
      ∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ σ = assignmentOfColoring χ := by
  rw [gridColoringCNF_def, evalCNF_append, Bool.and_eq_true,
    evalCNF_cellUniqueCNF_iff, evalCNF_rectFreeClauses_iff]
  constructor
  · rintro ⟨hcell, hrect⟩
    let χ : GridColoring m n k := fun p ↦ Classical.choose (hcell p.1 p.2)
    have hχ_spec : ∀ i j, σ (gridVarEquiv m n k (i, j, χ (i, j))) = true ∧
        ∀ c' : Fin k, σ (gridVarEquiv m n k (i, j, c')) = true → c' = χ (i, j) :=
      fun i j ↦ Classical.choose_spec (hcell i j)
    refine ⟨χ, ?_, ?_⟩
    · rw [isRectFreeColoring_iff]; intro a c b d hac hbd had hcb hcd
      let col := χ (a, b)
      have ha_b : σ (gridVarEquiv m n k (a, b, col)) = true := (hχ_spec a b).1
      have ha_d : σ (gridVarEquiv m n k (a, d, col)) = true := by
        dsimp [col]; rw [had]; exact (hχ_spec a d).1
      have hc_b : σ (gridVarEquiv m n k (c, b, col)) = true := by
        dsimp [col]; rw [hcb]; exact (hχ_spec c b).1
      have hc_d : σ (gridVarEquiv m n k (c, d, col)) = true := by
        dsimp [col]; rw [hcd]; exact (hχ_spec c d).1
      rcases lt_or_gt_of_ne hac with hac' | hca <;> rcases lt_or_gt_of_ne hbd with hbd' | hdb
      · exact hrect a c b d col hac' hbd' ⟨ha_b, hc_b, ha_d, hc_d⟩
      · exact hrect a c d b col hac' hdb ⟨ha_d, hc_d, ha_b, hc_b⟩
      · exact hrect c a b d col hca hbd' ⟨hc_b, ha_b, hc_d, ha_d⟩
      · exact hrect c a d b col hca hdb ⟨hc_d, ha_d, hc_b, ha_b⟩
    · funext v
      obtain ⟨⟨i, j, c⟩, rfl⟩ := (gridVarEquiv m n k).surjective v
      rw [assignmentOfColoring_gridVarEquiv, Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun hc ↦ ((hχ_spec i j).2 c hc).symm, fun hce ↦ hce ▸ (hχ_spec i j).1⟩
  · rintro ⟨χ, hfree, rfl⟩
    refine ⟨fun i j ↦ ⟨χ (i, j), by simp, fun c' hc' ↦ ?_⟩, ?_⟩
    · simp only [assignmentOfColoring_gridVarEquiv, decide_eq_true_eq] at hc'; exact hc'.symm
    · intro i₁ i₂ j₁ j₂ c hi hj ⟨h1, h2, h3, h4⟩
      simp only [assignmentOfColoring_gridVarEquiv, decide_eq_true_eq] at h1 h2 h3 h4
      exact (isRectFreeColoring_iff χ).mp hfree (ne_of_lt hi) (ne_of_lt hj)
        (h1.trans h3.symm) (h1.trans h2.symm) (h1.trans h4.symm)

/-- Soundness and completeness of `gridColoringCNF m n k` (`main.tex:778-786`). -/
theorem satisfiable_gridColoringCNF_iff (m n k : ℕ) :
    (gridColoringCNF m n k).IsSatisfiable ↔ IsGridColorable m n k := by
  rw [CNF.isSatisfiable_iff, isGridColorable_iff]; constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨χ, hfree, _⟩ := (evalCNF_gridColoringCNF_iff σ).mp hσ
    exact ⟨χ, hfree⟩
  · rintro ⟨χ, hfree⟩
    exact ⟨assignmentOfColoring χ, (evalCNF_gridColoringCNF_iff _).mpr ⟨χ, hfree, rfl⟩⟩

/-! ### 3. Shift-pattern encodings (`main.tex:1256-1272`) -/

/-- Shifted first-row column index `t₁ = c + ((q - c + p - r) mod b)` (`main.tex:1261`). -/
@[expose] def leftShiftCol (b r c p q : ℕ) : ℕ := c + (q - c + (p - r)) % b

/-- Definitional unfolding of `leftShiftCol`. -/
theorem leftShiftCol_def (b r c p q : ℕ) :
    leftShiftCol b r c p q = c + (q - c + (p - r)) % b :=
  rfl

/-- Shifted first-row column index `t₂ = c + ((q - c - p + r) mod b)` (`main.tex:1261`). -/
@[expose] def rightShiftCol (b r c p q : ℕ) : ℕ :=
  c + Int.toNat (((q : ℤ) - c - p + r) % (b : ℤ))

/-- Definitional unfolding of `rightShiftCol`. -/
theorem rightShiftCol_def (b r c p q : ℕ) :
    rightShiftCol b r c p q = c + Int.toNat (((q : ℤ) - c - p + r) % (b : ℤ)) :=
  rfl

private lemma leftShiftCol_lt {b bc r p q n : ℕ} (hb : 0 < b) (hc : bc * b + b ≤ n) :
    leftShiftCol b r (bc * b) p q < n := by
  have : (q - bc * b + (p - r)) % b < b := Nat.mod_lt _ hb; rw [leftShiftCol_def]; omega

private lemma rightShiftCol_lt {b bc r p q n : ℕ} (hb : 0 < b) (hc : bc * b + b ≤ n) :
    rightShiftCol b r (bc * b) p q < n := by
  rw [rightShiftCol_def]
  have hmod : ((q : ℤ) - ↑(bc * b) - p + r) % (b : ℤ) < (b : ℤ) :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hb)
  have hnonneg : 0 ≤ ((q : ℤ) - ↑(bc * b) - p + r) % (b : ℤ) := Int.emod_nonneg _ (by omega)
  omega

private lemma leftShiftCol_subgrid {b br bc : ℕ} (r c : Fin b) :
    leftShiftCol b (br * b) (bc * b) (br * b + r.1) (bc * b + c.1) = bc * b + (c + r).1 := by
  rw [leftShiftCol_def, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; rfl

private lemma rightShiftCol_subgrid {b br bc : ℕ} (r c : Fin b) :
    rightShiftCol b (br * b) (bc * b) (br * b + r.1) (bc * b + c.1) = bc * b + (c - r).1 := by
  rw [rightShiftCol_def, Fin.sub_def]; congr 1
  have h1 := r.isLt; have h2 := c.isLt
  have hz : ((bc * b + c.1 : ℕ) : ℤ) - (bc * b : ℕ) - (br * b + r.1 : ℕ) + (br * b : ℕ) =
      (c.1 : ℤ) - (r.1 : ℤ) := by omega
  have hnat : (c.1 : ℤ) - (r.1 : ℤ) + (b : ℤ) = ((b - r.1 + c.1 : ℕ) : ℤ) := by omega
  rw [hz, ← Int.add_emod_right _ (b : ℤ), hnat, ← Int.natCast_mod, Int.toNat_natCast]

/-- Equality-clause left-shift encoding (`main.tex:1257-1258`) using `BooleanFunction.equalClauses`
to equate `x_{p, q, l}` with `x_{r, t₁, l}` across every complete `b × b` subgrid. -/
@[expose] def gridLeftShiftEqualCNF (m n k b : ℕ) : BooleanFunction.CNF (gridVarDim m n k) :=
  gridColoringCNF m n k ++
    (List.finRange (m / b)).flatMap fun br ↦
      (List.finRange (n / b)).flatMap fun bc ↦
        let r := br.1 * b
        let c := bc.1 * b
        (List.range (b - 1)).flatMap fun dr ↦
          (List.range b).flatMap fun dc ↦
            let p := r + 1 + dr
            let q := c + dc
            let t₁ := leftShiftCol b r c p q
            if h : r < m ∧ p < m ∧ q < n ∧ t₁ < n then
              (List.finRange k).flatMap fun l ↦
                equalClauses (gridVarEquiv m n k (⟨p, h.2.1⟩, ⟨q, h.2.2.1⟩, l))
                  (gridVarEquiv m n k (⟨r, h.1⟩, ⟨t₁, h.2.2.2⟩, l))
            else []

/-- Definitional unfolding of `gridLeftShiftEqualCNF`. -/
theorem gridLeftShiftEqualCNF_def (m n k b : ℕ) :
    gridLeftShiftEqualCNF m n k b =
      gridColoringCNF m n k ++
        (List.finRange (m / b)).flatMap fun br ↦
          (List.finRange (n / b)).flatMap fun bc ↦
            let r := br.1 * b
            let c := bc.1 * b
            (List.range (b - 1)).flatMap fun dr ↦
              (List.range b).flatMap fun dc ↦
                let p := r + 1 + dr
                let q := c + dc
                let t₁ := leftShiftCol b r c p q
                if h : r < m ∧ p < m ∧ q < n ∧ t₁ < n then
                  (List.finRange k).flatMap fun l ↦
                    equalClauses (gridVarEquiv m n k (⟨p, h.2.1⟩, ⟨q, h.2.2.1⟩, l))
                      (gridVarEquiv m n k (⟨r, h.1⟩, ⟨t₁, h.2.2.2⟩, l))
                else [] :=
  rfl

private lemma coloring_eq_of_gridVar_eq {m n k : ℕ}
    {σ : Fin (gridVarDim m n k) → Bool} {χ : GridColoring m n k}
    (hσ_eq : σ = assignmentOfColoring χ) {p₁ q₁ : Fin m} {p₂ q₂ : Fin n}
    (heq : σ (gridVarEquiv m n k (p₁, p₂, χ (p₁, p₂))) =
      σ (gridVarEquiv m n k (q₁, q₂, χ (p₁, p₂)))) :
    χ (p₁, p₂) = χ (q₁, q₂) := by
  have h1 : σ (gridVarEquiv m n k (p₁, p₂, χ (p₁, p₂))) = true := by
    rw [hσ_eq, assignmentOfColoring_gridVarEquiv, decide_eq_true_eq]
  have h2 : σ (gridVarEquiv m n k (q₁, q₂, χ (p₁, p₂))) = true := heq.symm.trans h1
  rw [hσ_eq, assignmentOfColoring_gridVarEquiv, decide_eq_true_eq] at h2
  exact h2.symm

private lemma gridVar_eq_of_coloring_eq {m n k : ℕ}
    {σ : Fin (gridVarDim m n k) → Bool} {χ : GridColoring m n k}
    (hσ_eq : σ = assignmentOfColoring χ)
    {p₁ q₁ : Fin m} {p₂ q₂ : Fin n} (l : Fin k) (heq : χ (p₁, p₂) = χ (q₁, q₂)) :
    σ (gridVarEquiv m n k (p₁, p₂, l)) = σ (gridVarEquiv m n k (q₁, q₂, l)) := by
  rw [hσ_eq, assignmentOfColoring_gridVarEquiv, assignmentOfColoring_gridVarEquiv, heq]

/-- Soundness and completeness of the equality-clause left-shift encoding (`main.tex:1257-1258`). -/
theorem satisfiable_gridLeftShiftEqualCNF_iff {m n k b : ℕ} (hb : 0 < b) :
    (gridLeftShiftEqualCNF m n k b).IsSatisfiable ↔
      ∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridLeftShift b χ := by
  rw [CNF.isSatisfiable_iff]; constructor
  · rintro ⟨σ, hσ⟩
    rw [gridLeftShiftEqualCNF_def, evalCNF_append, Bool.and_eq_true,
      evalCNF_gridColoringCNF_iff] at hσ
    obtain ⟨⟨χ, hfree, hσ_eq⟩, heqClauses⟩ := hσ
    refine ⟨χ, hfree, (hasGridLeftShift_iff b χ).mpr fun br bc ↦ ?_⟩
    rw [hasSubgridLeftShiftAt_iff]; intro hr hc r c
    by_cases hr0 : r.1 = 0
    · have hr' : r = ⟨0, hb⟩ := Fin.ext hr0; subst hr'
      have h0 : (⟨bc * b + (c + ⟨0, hb⟩).1, by have := (c + ⟨0, hb⟩).isLt; omega⟩ : Fin n) =
          ⟨bc * b + c.1, by have := c.isLt; omega⟩ := by
        ext; simp [Fin.add_def, Nat.mod_eq_of_lt c.isLt]
      simp [h0]
    · have hbr : br < m / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.succ_mul]; exact hr)
      have hbc : bc < n / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.succ_mul]; exact hc)
      have hbound : br * b < m ∧ br * b + r.1 < m ∧ bc * b + c.1 < n ∧
          leftShiftCol b (br * b) (bc * b) (br * b + r.1) (bc * b + c.1) < n :=
        ⟨by omega, by have := r.isLt; omega, by have := c.isLt; omega, leftShiftCol_lt hb hc⟩
      let col := χ (⟨br * b + r.1, hbound.2.1⟩, ⟨bc * b + c.1, hbound.2.2.1⟩)
      have hp_eq : br * b + 1 + (r.1 - 1) = br * b + r.1 := by omega
      have heq : evalCNF (equalClauses
          (gridVarEquiv m n k (⟨br * b + r.1, hbound.2.1⟩, ⟨bc * b + c.1, hbound.2.2.1⟩, col))
          (gridVarEquiv m n k (⟨br * b, hbound.1⟩,
            ⟨leftShiftCol b (br * b) (bc * b) (br * b + r.1) (bc * b + c.1),
              hbound.2.2.2⟩, col))) σ = true := by
        refine evalCNF_eq_true_iff.mpr fun cl hcl ↦ (evalCNF_eq_true_iff.mp heqClauses) cl ?_
        refine List.mem_flatMap.mpr ⟨⟨br, hbr⟩, List.mem_finRange _, List.mem_flatMap.mpr
          ⟨⟨bc, hbc⟩, List.mem_finRange _, List.mem_flatMap.mpr
            ⟨r.1 - 1, List.mem_range.mpr (by have := r.isLt; omega), List.mem_flatMap.mpr
              ⟨c.1, List.mem_range.mpr c.isLt, ?_⟩⟩⟩⟩
        dsimp only; rw [hp_eq, dite_eq_left hbound]
        exact List.mem_flatMap.mpr ⟨col, List.mem_finRange col, hcl⟩
      rw [evalCNF_equalClauses_eq_true_iff] at heq
      have hcol := coloring_eq_of_gridVar_eq hσ_eq heq
      have hq : (⟨leftShiftCol b (br * b) (bc * b) (br * b + r.1) (bc * b + c.1),
          hbound.2.2.2⟩ : Fin n) = ⟨bc * b + (c + r).1, by
            have := (c + r).isLt; omega⟩ := Fin.ext (leftShiftCol_subgrid r c)
      rw [hq] at hcol; exact hcol
  · rintro ⟨χ, hfree, hshift⟩
    refine ⟨assignmentOfColoring χ, ?_⟩
    rw [gridLeftShiftEqualCNF_def, evalCNF_append, Bool.and_eq_true,
      evalCNF_gridColoringCNF_iff]
    refine ⟨⟨χ, hfree, rfl⟩, evalCNF_eq_true_iff.mpr fun cl hcl ↦ ?_⟩
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_range] at hcl
    rcases hcl with ⟨br, bc, dr, hdr, dc, hdc, hcl⟩
    split_ifs at hcl with hbound
    · rcases List.mem_flatMap.mp hcl with ⟨l, _, hcl⟩
      have hr : br.1 * b + b ≤ m := by
        have := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt br.isLt)
        rwa [Nat.succ_mul] at this
      have hc : bc.1 * b + b ≤ n := by
        have := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt bc.isLt)
        rwa [Nat.succ_mul] at this
      have hrfin : 1 + dr < b := by omega
      have hspec := (hasSubgridLeftShiftAt_iff b br.1 bc.1 χ).mp
        ((hasGridLeftShift_iff b χ).mp hshift br.1 bc.1) hr hc ⟨1 + dr, hrfin⟩ ⟨dc, hdc⟩
      have hp1 : (⟨br.1 * b + 1 + dr, hbound.2.1⟩ : Fin m) =
          ⟨br.1 * b + (⟨1 + dr, hrfin⟩ : Fin b).1, by omega⟩ := Fin.ext (by dsimp; omega)
      have ht1 : (⟨leftShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr) (bc.1 * b + dc),
          hbound.2.2.2⟩ : Fin n) = ⟨bc.1 * b + ((⟨dc, hdc⟩ + ⟨1 + dr, hrfin⟩ : Fin b)).1,
            by have := (⟨dc, hdc⟩ + ⟨1 + dr, hrfin⟩ : Fin b).isLt; omega⟩ := by
        have h1 := leftShiftCol_subgrid (br := br.1) (bc := bc.1) ⟨1 + dr, hrfin⟩ ⟨dc, hdc⟩
        exact Fin.ext (by simpa [Nat.add_assoc] using h1)
      have hsat : evalCNF (equalClauses
          (gridVarEquiv m n k (⟨br.1 * b + 1 + dr, hbound.2.1⟩,
            ⟨bc.1 * b + dc, hbound.2.2.1⟩, l))
          (gridVarEquiv m n k (⟨br.1 * b, hbound.1⟩,
            ⟨leftShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr) (bc.1 * b + dc),
              hbound.2.2.2⟩, l))) (assignmentOfColoring χ) = true := by
        rw [evalCNF_equalClauses_eq_true_iff]
        exact gridVar_eq_of_coloring_eq rfl l (by rw [hp1, ht1]; exact hspec)
      exact evalCNF_eq_true_iff.mp hsat cl hcl
    · exact False.elim (List.not_mem_nil hcl)

/-! ### 4. Both-direction shift encoding with block flags (`main.tex:1260-1267`) -/

/-- Canonical equivalence `Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.1 = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `boolEquivFinTwo` on `false`. -/
@[simp, grind =]
theorem boolEquivFinTwo_false : boolEquivFinTwo false = 0 := rfl

/-- Evaluation of `boolEquivFinTwo` on `true`. -/
@[simp, grind =]
theorem boolEquivFinTwo_true : boolEquivFinTwo true = 1 := rfl

/-- Number of auxiliary block-direction flag variables `(m / b) * ((n / b) * 2)`. -/
@[expose] def bothShiftFlagDim (m n b : ℕ) : ℕ := (m / b) * ((n / b) * 2)

/-- Definitional unfolding of `bothShiftFlagDim`. -/
theorem bothShiftFlagDim_def (m n b : ℕ) : bothShiftFlagDim m n b = (m / b) * ((n / b) * 2) := rfl

/-- Total variable count for the both-direction shift encoding. -/
@[expose] def bothShiftVarDim (m n k b : ℕ) : ℕ := gridVarDim m n k + bothShiftFlagDim m n b

/-- Definitional unfolding of `bothShiftVarDim`. -/
theorem bothShiftVarDim_def (m n k b : ℕ) :
    bothShiftVarDim m n k b = gridVarDim m n k + bothShiftFlagDim m n b :=
  rfl

/-- Equivalence indexing auxiliary block flags `(br, bc, isR)` into `Fin (bothShiftFlagDim m n b)`.
-/
@[expose] def bothShiftFlagEquiv (m n b : ℕ) :
    Fin (m / b) × Fin (n / b) × Bool ≃ Fin (bothShiftFlagDim m n b) :=
  (Equiv.prodCongr (Equiv.refl (Fin (m / b)))
    (Equiv.prodCongr (Equiv.refl (Fin (n / b))) boolEquivFinTwo)).trans
      ((Equiv.prodCongr (Equiv.refl (Fin (m / b))) finProdFinEquiv).trans finProdFinEquiv)

/-- Definitional unfolding of `bothShiftFlagEquiv`. -/
theorem bothShiftFlagEquiv_def (m n b : ℕ) :
    bothShiftFlagEquiv m n b =
      (Equiv.prodCongr (Equiv.refl (Fin (m / b)))
        (Equiv.prodCongr (Equiv.refl (Fin (n / b))) boolEquivFinTwo)).trans
          ((Equiv.prodCongr (Equiv.refl (Fin (m / b))) finProdFinEquiv).trans finProdFinEquiv) :=
  rfl

/-- Equivalence combining grid cell variables and auxiliary block flags into
`Fin (bothShiftVarDim m n k b)`. -/
@[expose] def bothShiftVarEquiv (m n k b : ℕ) :
    Fin (gridVarDim m n k) ⊕ Fin (bothShiftFlagDim m n b) ≃ Fin (bothShiftVarDim m n k b) :=
  finSumFinEquiv

/-- Definitional unfolding of `bothShiftVarEquiv`. -/
theorem bothShiftVarEquiv_def (m n k b : ℕ) :
    bothShiftVarEquiv m n k b = finSumFinEquiv :=
  rfl

/-- Variable index in `Fin (bothShiftVarDim m n k b)` for cell-color `(i, j, c)`. -/
@[expose] def bothShiftCellVar (m n k b : ℕ) (i : Fin m) (j : Fin n) (c : Fin k) :
    Fin (bothShiftVarDim m n k b) :=
  bothShiftVarEquiv m n k b (Sum.inl (gridVarEquiv m n k (i, j, c)))

/-- Definitional unfolding of `bothShiftCellVar`. -/
theorem bothShiftCellVar_def (m n k b : ℕ) (i : Fin m) (j : Fin n) (c : Fin k) :
    bothShiftCellVar m n k b i j c =
      bothShiftVarEquiv m n k b (Sum.inl (gridVarEquiv m n k (i, j, c))) :=
  rfl

/-- Variable index in `Fin (bothShiftVarDim m n k b)` for block direction flag
`(br, bc, isR)` (`isR = false` for `L`, `isR = true` for `R`). -/
@[expose] def bothShiftFlagVar (m n k b : ℕ) (br : Fin (m / b)) (bc : Fin (n / b))
    (isR : Bool) : Fin (bothShiftVarDim m n k b) :=
  bothShiftVarEquiv m n k b (Sum.inr (bothShiftFlagEquiv m n b (br, bc, isR)))

/-- Definitional unfolding of `bothShiftFlagVar`. -/
theorem bothShiftFlagVar_def (m n k b : ℕ) (br : Fin (m / b)) (bc : Fin (n / b))
    (isR : Bool) :
    bothShiftFlagVar m n k b br bc isR =
      bothShiftVarEquiv m n k b (Sum.inr (bothShiftFlagEquiv m n b (br, bc, isR))) :=
  rfl

/-- Ternary clauses `EqualLeft(r, c, p, q, l)` (`main.tex:1264`) built with
`BooleanFunction.condEqualClauses`. -/
@[expose] def equalLeftCNF (m n k b r c p q : ℕ) (l : Fin k)
    (flag : Fin (bothShiftVarDim m n k b)) :
    BooleanFunction.CNF (bothShiftVarDim m n k b) :=
  let t₁ := leftShiftCol b r c p q
  if h : r < m ∧ p < m ∧ q < n ∧ t₁ < n then
    condEqualClauses (bothShiftCellVar m n k b ⟨p, h.2.1⟩ ⟨q, h.2.2.1⟩ l)
      (bothShiftCellVar m n k b ⟨r, h.1⟩ ⟨t₁, h.2.2.2⟩ l) flag
  else []

/-- Definitional unfolding of `equalLeftCNF`. -/
theorem equalLeftCNF_def (m n k b r c p q : ℕ) (l : Fin k)
    (flag : Fin (bothShiftVarDim m n k b)) :
    equalLeftCNF m n k b r c p q l flag =
      let t₁ := leftShiftCol b r c p q
      if h : r < m ∧ p < m ∧ q < n ∧ t₁ < n then
        condEqualClauses (bothShiftCellVar m n k b ⟨p, h.2.1⟩ ⟨q, h.2.2.1⟩ l)
          (bothShiftCellVar m n k b ⟨r, h.1⟩ ⟨t₁, h.2.2.2⟩ l) flag
      else [] :=
  rfl

/-- Ternary clauses `EqualRight(r, c, p, q, l)` (`main.tex:1265`) built with
`BooleanFunction.condEqualClauses`. -/
@[expose] def equalRightCNF (m n k b r c p q : ℕ) (l : Fin k)
    (flag : Fin (bothShiftVarDim m n k b)) :
    BooleanFunction.CNF (bothShiftVarDim m n k b) :=
  let t₂ := rightShiftCol b r c p q
  if h : r < m ∧ p < m ∧ q < n ∧ t₂ < n then
    condEqualClauses (bothShiftCellVar m n k b ⟨p, h.2.1⟩ ⟨q, h.2.2.1⟩ l)
      (bothShiftCellVar m n k b ⟨r, h.1⟩ ⟨t₂, h.2.2.2⟩ l) flag
  else []

/-- Definitional unfolding of `equalRightCNF`. -/
theorem equalRightCNF_def (m n k b r c p q : ℕ) (l : Fin k)
    (flag : Fin (bothShiftVarDim m n k b)) :
    equalRightCNF m n k b r c p q l flag =
      let t₂ := rightShiftCol b r c p q
      if h : r < m ∧ p < m ∧ q < n ∧ t₂ < n then
        condEqualClauses (bothShiftCellVar m n k b ⟨p, h.2.1⟩ ⟨q, h.2.2.1⟩ l)
          (bothShiftCellVar m n k b ⟨r, h.1⟩ ⟨t₂, h.2.2.2⟩ l) flag
      else [] :=
  rfl

/-- Block clauses `LeftOrRightShift` (`main.tex:1266`) for subgrid `(br, bc)` with corrected
ranges `r + 1 ≤ p < r + b`, `c ≤ q < c + b`, auxiliary `(L, R)`, and `BooleanFunction.xorClauses`.
-/
@[expose] def leftOrRightShiftBlockCNF (m n k b : ℕ) (br : Fin (m / b)) (bc : Fin (n / b)) :
    BooleanFunction.CNF (bothShiftVarDim m n k b) :=
  let r := br.1 * b
  let c := bc.1 * b
  let L := bothShiftFlagVar m n k b br bc false
  let R := bothShiftFlagVar m n k b br bc true
  ((List.range (b - 1)).flatMap fun dr ↦ (List.range b).flatMap fun dc ↦
    (List.finRange k).flatMap fun l ↦
      equalLeftCNF m n k b r c (r + 1 + dr) (c + dc) l L ++
      equalRightCNF m n k b r c (r + 1 + dr) (c + dc) l R) ++
    xorClauses L R

/-- Definitional unfolding of `leftOrRightShiftBlockCNF`. -/
theorem leftOrRightShiftBlockCNF_def (m n k b : ℕ) (br : Fin (m / b)) (bc : Fin (n / b)) :
    leftOrRightShiftBlockCNF m n k b br bc =
      let r := br.1 * b
      let c := bc.1 * b
      let L := bothShiftFlagVar m n k b br bc false
      let R := bothShiftFlagVar m n k b br bc true
      ((List.range (b - 1)).flatMap fun dr ↦ (List.range b).flatMap fun dc ↦
        (List.finRange k).flatMap fun l ↦
          equalLeftCNF m n k b r c (r + 1 + dr) (c + dc) l L ++
          equalRightCNF m n k b r c (r + 1 + dr) (c + dc) l R) ++
        xorClauses L R :=
  rfl

/-- Both-direction shift encoding for `G_{m, n}` with `b × b` subgrids (`main.tex:1264-1267`). -/
@[expose] def gridBothShiftCNF (m n k b : ℕ) : BooleanFunction.CNF (bothShiftVarDim m n k b) :=
  (gridColoringCNF m n k).mapVars (fun v ↦ bothShiftVarEquiv m n k b (Sum.inl v)) ++
    (List.finRange (m / b)).flatMap fun br ↦
      (List.finRange (n / b)).flatMap fun bc ↦ leftOrRightShiftBlockCNF m n k b br bc

/-- Definitional unfolding of `gridBothShiftCNF`. -/
theorem gridBothShiftCNF_def (m n k b : ℕ) :
    gridBothShiftCNF m n k b =
      (gridColoringCNF m n k).mapVars (fun v ↦ bothShiftVarEquiv m n k b (Sum.inl v)) ++
        (List.finRange (m / b)).flatMap fun br ↦
          (List.finRange (n / b)).flatMap fun bc ↦ leftOrRightShiftBlockCNF m n k b br bc :=
  rfl

private lemma coloring_eq_of_bothShiftCellVar_eq {m n k b : ℕ}
    {σ : Fin (bothShiftVarDim m n k b) → Bool} {χ : GridColoring m n k}
    (hσ_eq : (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v))) = assignmentOfColoring χ)
    {p₁ q₁ : Fin m} {p₂ q₂ : Fin n}
    (heq : σ (bothShiftCellVar m n k b p₁ p₂ (χ (p₁, p₂))) =
      σ (bothShiftCellVar m n k b q₁ q₂ (χ (p₁, p₂)))) :
    χ (p₁, p₂) = χ (q₁, q₂) := by
  have h1 : (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v)))
      (gridVarEquiv m n k (p₁, p₂, χ (p₁, p₂))) = true := by
    rw [hσ_eq, assignmentOfColoring_gridVarEquiv, decide_eq_true_eq]
  have h2 : (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v)))
      (gridVarEquiv m n k (q₁, q₂, χ (p₁, p₂))) = true := heq.symm.trans h1
  rw [hσ_eq, assignmentOfColoring_gridVarEquiv, decide_eq_true_eq] at h2
  exact h2.symm

private lemma bothShiftCellVar_eq_of_coloring_eq {m n k b : ℕ}
    {σ : Fin (bothShiftVarDim m n k b) → Bool} {χ : GridColoring m n k}
    (hσ_eq : (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v))) = assignmentOfColoring χ)
    {p₁ q₁ : Fin m} {p₂ q₂ : Fin n} (l : Fin k) (heq : χ (p₁, p₂) = χ (q₁, q₂)) :
    σ (bothShiftCellVar m n k b p₁ p₂ l) = σ (bothShiftCellVar m n k b q₁ q₂ l) := by
  change (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v))) (gridVarEquiv m n k (p₁, p₂, l)) =
    (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v))) (gridVarEquiv m n k (q₁, q₂, l))
  rw [hσ_eq, assignmentOfColoring_gridVarEquiv, assignmentOfColoring_gridVarEquiv, heq]

private lemma subgridLeftShift_of_equalLeft {m n k b : ℕ} (hb : 0 < b)
    (br : Fin (m / b)) (bc : Fin (n / b))
    {σ : Fin (bothShiftVarDim m n k b) → Bool} {χ : GridColoring m n k}
    (hσ_eq : (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v))) = assignmentOfColoring χ)
    (hL : σ (bothShiftFlagVar m n k b br bc false) = false)
    (hleft : ∀ dr < b - 1, ∀ dc < b, ∀ l : Fin k,
      evalCNF (equalLeftCNF m n k b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr) (bc.1 * b + dc)
        l (bothShiftFlagVar m n k b br bc false)) σ = true) :
    HasSubgridLeftShiftAt b br.1 bc.1 χ := by
  rw [hasSubgridLeftShiftAt_iff]; intro hr hc r c
  by_cases hr0 : r.1 = 0
  · have hr' : r = ⟨0, hb⟩ := Fin.ext hr0; subst hr'
    have h0 : (⟨bc.1 * b + (c + ⟨0, hb⟩).1, by have := (c + ⟨0, hb⟩).isLt; omega⟩ : Fin n) =
        ⟨bc.1 * b + c.1, by have := c.isLt; omega⟩ := by
      ext; simp [Fin.add_def, Nat.mod_eq_of_lt c.isLt]
    simp [h0]
  · have hbound : br.1 * b < m ∧ br.1 * b + r.1 < m ∧ bc.1 * b + c.1 < n ∧
        leftShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + r.1) (bc.1 * b + c.1) < n :=
      ⟨by omega, by have := r.isLt; omega, by have := c.isLt; omega, leftShiftCol_lt hb hc⟩
    have heqL := hleft (r.1 - 1) (by have := r.isLt; omega) c.1 c.isLt
      (χ (⟨br.1 * b + r.1, hbound.2.1⟩, ⟨bc.1 * b + c.1, hbound.2.2.1⟩))
    have hp_eq : br.1 * b + 1 + (r.1 - 1) = br.1 * b + r.1 := by omega
    rw [hp_eq, equalLeftCNF_def, dite_eq_left hbound, evalCNF_condEqualClauses_eq_true_iff] at heqL
    have hcol := coloring_eq_of_bothShiftCellVar_eq hσ_eq (heqL hL)
    have hq : (⟨leftShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + r.1) (bc.1 * b + c.1),
        hbound.2.2.2⟩ : Fin n) = ⟨bc.1 * b + (c + r).1, by
          have := (c + r).isLt; omega⟩ := Fin.ext (leftShiftCol_subgrid r c)
    rw [hq] at hcol; exact hcol

private lemma subgridRightShift_of_equalRight {m n k b : ℕ} (hb : 0 < b)
    (br : Fin (m / b)) (bc : Fin (n / b))
    {σ : Fin (bothShiftVarDim m n k b) → Bool} {χ : GridColoring m n k}
    (hσ_eq : (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v))) = assignmentOfColoring χ)
    (hR : σ (bothShiftFlagVar m n k b br bc true) = false)
    (hright : ∀ dr < b - 1, ∀ dc < b, ∀ l : Fin k,
      evalCNF (equalRightCNF m n k b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr) (bc.1 * b + dc)
        l (bothShiftFlagVar m n k b br bc true)) σ = true) :
    HasSubgridRightShiftAt b br.1 bc.1 χ := by
  rw [hasSubgridRightShiftAt_iff]; intro hr hc r c
  by_cases hr0 : r.1 = 0
  · have hr' : r = ⟨0, hb⟩ := Fin.ext hr0; subst hr'
    have h0 : (⟨bc.1 * b + (c - ⟨0, hb⟩).1, by have := (c - ⟨0, hb⟩).isLt; omega⟩ : Fin n) =
        ⟨bc.1 * b + c.1, by have := c.isLt; omega⟩ := by
      ext; simp [Fin.sub_def, Nat.add_mod_left, Nat.mod_eq_of_lt c.isLt]
    simp [h0]
  · have hbound : br.1 * b < m ∧ br.1 * b + r.1 < m ∧ bc.1 * b + c.1 < n ∧
        rightShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + r.1) (bc.1 * b + c.1) < n :=
      ⟨by omega, by have := r.isLt; omega, by have := c.isLt; omega, rightShiftCol_lt hb hc⟩
    have heqR := hright (r.1 - 1) (by have := r.isLt; omega) c.1 c.isLt
      (χ (⟨br.1 * b + r.1, hbound.2.1⟩, ⟨bc.1 * b + c.1, hbound.2.2.1⟩))
    have hp_eq : br.1 * b + 1 + (r.1 - 1) = br.1 * b + r.1 := by omega
    rw [hp_eq, equalRightCNF_def, dite_eq_left hbound,
      evalCNF_condEqualClauses_eq_true_iff] at heqR
    have hcol := coloring_eq_of_bothShiftCellVar_eq hσ_eq (heqR hR)
    have hq : (⟨rightShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + r.1) (bc.1 * b + c.1),
        hbound.2.2.2⟩ : Fin n) = ⟨bc.1 * b + (c - r).1, by
          have := (c - r).isLt; omega⟩ := Fin.ext (rightShiftCol_subgrid r c)
    rw [hq] at hcol; exact hcol

/-- Soundness and completeness of the both-direction shift encoding (`main.tex:1260-1267`). -/
theorem satisfiable_gridBothShiftCNF_iff {m n k b : ℕ} (hb : 0 < b) :
    (gridBothShiftCNF m n k b).IsSatisfiable ↔
      ∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridBothShift b χ := by
  classical
  rw [CNF.isSatisfiable_iff]; constructor
  · rintro ⟨σ, hσ⟩
    rw [gridBothShiftCNF_def, evalCNF_append, Bool.and_eq_true, evalCNF_mapVars,
      evalCNF_gridColoringCNF_iff] at hσ
    obtain ⟨⟨χ, hfree, hσ_eq⟩, hblocks⟩ := hσ
    refine ⟨χ, hfree, (hasGridBothShift_iff b χ).mpr fun br bc ↦ ?_⟩
    by_cases hsub : br * b + b ≤ m ∧ bc * b + b ≤ n
    · have hbr : br < m / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.succ_mul]; exact hsub.1)
      have hbc : bc < n / b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.succ_mul]; exact hsub.2)
      let br' : Fin (m / b) := ⟨br, hbr⟩
      let bc' : Fin (n / b) := ⟨bc, hbc⟩
      have hblk : evalCNF (leftOrRightShiftBlockCNF m n k b br' bc') σ = true :=
        evalCNF_eq_true_iff.mpr fun cl hcl ↦ (evalCNF_eq_true_iff.mp hblocks) cl
          (List.mem_flatMap.mpr ⟨br', List.mem_finRange br',
            List.mem_flatMap.mpr ⟨bc', List.mem_finRange bc', hcl⟩⟩)
      rw [leftOrRightShiftBlockCNF_def, evalCNF_append, Bool.and_eq_true,
        evalCNF_xorClauses_eq_true_iff] at hblk
      have hshifts' : ∀ dr < b - 1, ∀ dc < b, ∀ l : Fin k,
          evalCNF (equalLeftCNF m n k b (br * b) (bc * b) (br * b + 1 + dr) (bc * b + dc)
            l (bothShiftFlagVar m n k b br' bc' false)) σ = true ∧
          evalCNF (equalRightCNF m n k b (br * b) (bc * b) (br * b + 1 + dr) (bc * b + dc)
            l (bothShiftFlagVar m n k b br' bc' true)) σ = true := by
        intro dr hdr dc hdc l
        have hboth : evalCNF (equalLeftCNF m n k b (br * b) (bc * b) (br * b + 1 + dr)
              (bc * b + dc) l (bothShiftFlagVar m n k b br' bc' false) ++
            equalRightCNF m n k b (br * b) (bc * b) (br * b + 1 + dr) (bc * b + dc)
              l (bothShiftFlagVar m n k b br' bc' true)) σ = true :=
          evalCNF_eq_true_iff.mpr fun cl hcl ↦ (evalCNF_eq_true_iff.mp hblk.1) cl
            (List.mem_flatMap.mpr ⟨dr, List.mem_range.mpr hdr, List.mem_flatMap.mpr
              ⟨dc, List.mem_range.mpr hdc, List.mem_flatMap.mpr ⟨l, List.mem_finRange l, hcl⟩⟩⟩)
        rwa [evalCNF_append, Bool.and_eq_true] at hboth
      cases hL : σ (bothShiftFlagVar m n k b br' bc' false)
      · exact Or.inl (subgridLeftShift_of_equalLeft hb br' bc' hσ_eq hL fun dr hdr dc hdc l ↦
          (hshifts' dr hdr dc hdc l).1)
      · have hR : σ (bothShiftFlagVar m n k b br' bc' true) = false := by
          cases hR' : σ (bothShiftFlagVar m n k b br' bc' true)
          · rfl
          · exact False.elim (hblk.2 (hL.trans hR'.symm))
        exact Or.inr (subgridRightShift_of_equalRight hb br' bc' hσ_eq hR fun dr hdr dc hdc l ↦
          (hshifts' dr hdr dc hdc l).2)
    · left; rw [hasSubgridLeftShiftAt_iff]; intro hr hc; exact False.elim (hsub ⟨hr, hc⟩)
  · rintro ⟨χ, hfree, hshift⟩
    let σSum : Fin (gridVarDim m n k) ⊕ Fin (bothShiftFlagDim m n b) → Bool := fun v ↦
      match v with
      | Sum.inl x => assignmentOfColoring χ x
      | Sum.inr y =>
        let p := (bothShiftFlagEquiv m n b).symm y
        if @decide (HasSubgridLeftShiftAt b p.1.1 p.2.1.1 χ) (Classical.propDecidable _) then
          p.2.2
        else !p.2.2
    let σ : Fin (bothShiftVarDim m n k b) → Bool := fun v ↦
      σSum ((bothShiftVarEquiv m n k b).symm v)
    have hσ_inl : (fun v ↦ σ (bothShiftVarEquiv m n k b (Sum.inl v))) = assignmentOfColoring χ := by
      funext v; simp [σ, σSum]
    have hσ_flag : ∀ (br : Fin (m / b)) (bc : Fin (n / b)) (isR : Bool),
        σ (bothShiftFlagVar m n k b br bc isR) =
          if @decide (HasSubgridLeftShiftAt b br.1 bc.1 χ) (Classical.propDecidable _) then isR
          else !isR := by
      intro br bc isR
      simp [σ, bothShiftFlagVar_def, σSum]
    refine ⟨σ, ?_⟩
    rw [gridBothShiftCNF_def, evalCNF_append, Bool.and_eq_true, evalCNF_mapVars,
      evalCNF_gridColoringCNF_iff]
    refine ⟨⟨χ, hfree, hσ_inl⟩, evalCNF_eq_true_iff.mpr fun cl hcl ↦ ?_⟩
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hcl
    rcases hcl with ⟨br, bc, hcl⟩
    have hr : br.1 * b + b ≤ m := by
      have := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt br.isLt)
      rwa [Nat.succ_mul] at this
    have hc : bc.1 * b + b ≤ n := by
      have := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt bc.isLt)
      rwa [Nat.succ_mul] at this
    have hblk : evalCNF (leftOrRightShiftBlockCNF m n k b br bc) σ = true := by
      rw [leftOrRightShiftBlockCNF_def, evalCNF_append, Bool.and_eq_true,
        evalCNF_xorClauses_eq_true_iff]
      refine ⟨evalCNF_eq_true_iff.mpr fun cl' hcl' ↦ ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and] at hcl'
        rcases hcl' with ⟨dr, hdr, dc, hdc, l, hcl'⟩
        have hrfin : 1 + dr < b := by omega
        rcases List.mem_append.mp hcl' with hclL | hclR
        · have hbl : br.1 * b < m ∧ br.1 * b + 1 + dr < m ∧ bc.1 * b + dc < n ∧
              leftShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr) (bc.1 * b + dc) < n :=
            ⟨by omega, by omega, by omega, leftShiftCol_lt hb hc⟩
          have hLsat : evalCNF (equalLeftCNF m n k b (br.1 * b) (bc.1 * b)
              (br.1 * b + 1 + dr) (bc.1 * b + dc) l
              (bothShiftFlagVar m n k b br bc false)) σ = true := by
            rw [equalLeftCNF_def, dite_eq_left hbl, evalCNF_condEqualClauses_eq_true_iff]
            intro hLf
            rw [hσ_flag] at hLf
            have hLcond : HasSubgridLeftShiftAt b br.1 bc.1 χ := by
              by_contra hnot; simp [hnot] at hLf
            have hspec := (hasSubgridLeftShiftAt_iff b br.1 bc.1 χ).mp hLcond hr hc
              ⟨1 + dr, hrfin⟩ ⟨dc, hdc⟩
            have hp1 : (⟨br.1 * b + 1 + dr, hbl.2.1⟩ : Fin m) =
                ⟨br.1 * b + (⟨1 + dr, hrfin⟩ : Fin b).1, by omega⟩ := Fin.ext (by dsimp; omega)
            have ht1 : (⟨leftShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr)
                (bc.1 * b + dc), hbl.2.2.2⟩ : Fin n) =
                ⟨bc.1 * b + ((⟨dc, hdc⟩ + ⟨1 + dr, hrfin⟩ : Fin b)).1,
                  by have := (⟨dc, hdc⟩ + ⟨1 + dr, hrfin⟩ : Fin b).isLt; omega⟩ := by
              have h1 := leftShiftCol_subgrid (br := br.1) (bc := bc.1)
                ⟨1 + dr, hrfin⟩ ⟨dc, hdc⟩
              exact Fin.ext (by simpa [Nat.add_assoc] using h1)
            exact bothShiftCellVar_eq_of_coloring_eq hσ_inl l (by rw [hp1, ht1]; exact hspec)
          exact evalCNF_eq_true_iff.mp hLsat cl' hclL
        · have hbr' : br.1 * b < m ∧ br.1 * b + 1 + dr < m ∧ bc.1 * b + dc < n ∧
              rightShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr) (bc.1 * b + dc) < n :=
            ⟨by omega, by omega, by omega, rightShiftCol_lt hb hc⟩
          have hRsat : evalCNF (equalRightCNF m n k b (br.1 * b) (bc.1 * b)
              (br.1 * b + 1 + dr) (bc.1 * b + dc) l
              (bothShiftFlagVar m n k b br bc true)) σ = true := by
            rw [equalRightCNF_def, dite_eq_left hbr', evalCNF_condEqualClauses_eq_true_iff]
            intro hRf
            rw [hσ_flag] at hRf
            have hnotL : ¬ HasSubgridLeftShiftAt b br.1 bc.1 χ := fun h ↦ by simp [h] at hRf
            have hRcond := ((hasGridBothShift_iff b χ).mp hshift br.1 bc.1).resolve_left hnotL
            have hspec := (hasSubgridRightShiftAt_iff b br.1 bc.1 χ).mp hRcond hr hc
              ⟨1 + dr, hrfin⟩ ⟨dc, hdc⟩
            have hp1 : (⟨br.1 * b + 1 + dr, hbr'.2.1⟩ : Fin m) =
                ⟨br.1 * b + (⟨1 + dr, hrfin⟩ : Fin b).1, by omega⟩ := Fin.ext (by dsimp; omega)
            have ht2 : (⟨rightShiftCol b (br.1 * b) (bc.1 * b) (br.1 * b + 1 + dr)
                (bc.1 * b + dc), hbr'.2.2.2⟩ : Fin n) =
                ⟨bc.1 * b + ((⟨dc, hdc⟩ - ⟨1 + dr, hrfin⟩ : Fin b)).1,
                  by have := (⟨dc, hdc⟩ - ⟨1 + dr, hrfin⟩ : Fin b).isLt; omega⟩ := by
              have h1 := rightShiftCol_subgrid (br := br.1) (bc := bc.1)
                ⟨1 + dr, hrfin⟩ ⟨dc, hdc⟩
              exact Fin.ext (by simpa [Nat.add_assoc] using h1)
            exact bothShiftCellVar_eq_of_coloring_eq hσ_inl l (by rw [hp1, ht2]; exact hspec)
          exact evalCNF_eq_true_iff.mp hRsat cl' hclR
      · rw [hσ_flag, hσ_flag]
        by_cases hLcond : HasSubgridLeftShiftAt b br.1 bc.1 χ <;> simp [hLcond]
    exact evalCNF_eq_true_iff.mp hblk cl hcl

/-! ### 5. Direct row-0 variable-substitution encoding (`main.tex:1271`) -/

/-- Cells with explicit variables in the direct substitution encoding (`main.tex:1271`):
row 0 of complete `b × b` subgrids and cells outside complete `b × b` subgrids. -/
abbrev DirectShiftCell (m n b : ℕ) : Type :=
  { p : Fin m × Fin n //
    ¬ (0 < b ∧ (p.1.1 / b) * b + b ≤ m ∧ (p.2.1 / b) * b + b ≤ n) ∨ p.1.1 % b = 0 }

/-- Map each cell `(i, j)` to its representative in `DirectShiftCell m n b` (`main.tex:1271`). -/
@[expose] def leftShiftReduceCell (m n b : ℕ) (p : Fin m × Fin n) : DirectShiftCell m n b :=
  if h : 0 < b ∧ (p.1.1 / b) * b + b ≤ m ∧ (p.2.1 / b) * b + b ≤ n then
    ⟨(⟨(p.1.1 / b) * b, by omega⟩, ⟨(p.2.1 / b) * b + (p.2.1 % b + p.1.1 % b) % b, by
      have hlt : (p.2.1 % b + p.1.1 % b) % b < b := Nat.mod_lt _ h.1; omega⟩),
      Or.inr (Nat.mul_mod_left (p.1.1 / b) b)⟩
  else ⟨p, Or.inl h⟩

/-- Definitional unfolding of `leftShiftReduceCell`. -/
theorem leftShiftReduceCell_def (m n b : ℕ) (p : Fin m × Fin n) :
    leftShiftReduceCell m n b p =
      if h : 0 < b ∧ (p.1.1 / b) * b + b ≤ m ∧ (p.2.1 / b) * b + b ≤ n then
        ⟨(⟨(p.1.1 / b) * b, by omega⟩, ⟨(p.2.1 / b) * b + (p.2.1 % b + p.1.1 % b) % b, by
          have hlt : (p.2.1 % b + p.1.1 % b) % b < b := Nat.mod_lt _ h.1; omega⟩),
          Or.inr (Nat.mul_mod_left (p.1.1 / b) b)⟩
      else ⟨p, Or.inl h⟩ :=
  rfl

/-- Variable substitution `(i, j, c) ↦ (leftShiftReduceCell m n b (i, j), c)`
(`main.tex:1271`). -/
@[expose] def leftShiftReduceVar (m n k b : ℕ) (v : Fin m × Fin n × Fin k) :
    DirectShiftCell m n b × Fin k :=
  (leftShiftReduceCell m n b (v.1, v.2.1), v.2.2)

/-- Definitional unfolding of `leftShiftReduceVar`. -/
theorem leftShiftReduceVar_def (m n k b : ℕ) (v : Fin m × Fin n × Fin k) :
    leftShiftReduceVar m n k b v = (leftShiftReduceCell m n b (v.1, v.2.1), v.2.2) :=
  rfl

/-- Number of reduced variables in the direct row-0 substitution encoding. -/
@[expose] noncomputable def directShiftVarDim (m n k b : ℕ) : ℕ :=
  Fintype.card (DirectShiftCell m n b × Fin k)

/-- Definitional unfolding of `directShiftVarDim`. -/
theorem directShiftVarDim_def (m n k b : ℕ) :
    directShiftVarDim m n k b = Fintype.card (DirectShiftCell m n b × Fin k) :=
  rfl

/-- Equivalence between `DirectShiftCell m n b × Fin k` and `Fin (directShiftVarDim m n k b)`. -/
@[expose] noncomputable def directShiftVarEquiv (m n k b : ℕ) :
    DirectShiftCell m n b × Fin k ≃ Fin (directShiftVarDim m n k b) :=
  Fintype.equivFin (DirectShiftCell m n b × Fin k)

/-- Definitional unfolding of `directShiftVarEquiv`. -/
theorem directShiftVarEquiv_def (m n k b : ℕ) :
    directShiftVarEquiv m n k b = Fintype.equivFin (DirectShiftCell m n b × Fin k) :=
  rfl

/-- Direct variable-substitution left-shift encoding (`main.tex:1271`) using
`BooleanFunction.CNF.mapVars` on `gridColoringCNF m n k` with variables only for row 0 of each
complete `b × b` subgrid and ungrouped cells. -/
@[expose] noncomputable def directLeftShiftCNF (m n k b : ℕ) :
    BooleanFunction.CNF (directShiftVarDim m n k b) :=
  (gridColoringCNF m n k).mapVars
    (fun v ↦ directShiftVarEquiv m n k b (leftShiftReduceVar m n k b ((gridVarEquiv m n k).symm v)))

/-- Definitional unfolding of `directLeftShiftCNF`. -/
theorem directLeftShiftCNF_def (m n k b : ℕ) :
    directLeftShiftCNF m n k b =
      (gridColoringCNF m n k).mapVars
        (fun v ↦ directShiftVarEquiv m n k b
          (leftShiftReduceVar m n k b ((gridVarEquiv m n k).symm v))) :=
  rfl

private lemma leftShiftReduceCell_subgrid {m n b : ℕ} (hb : 0 < b) {br bc : ℕ}
    (hr : br * b + b ≤ m) (hc : bc * b + b ≤ n) (r c : Fin b) :
    leftShiftReduceCell m n b (⟨br * b + r.1, by have := r.isLt; omega⟩,
        ⟨bc * b + c.1, by have := c.isLt; omega⟩) =
      ⟨(⟨br * b, by omega⟩, ⟨bc * b + (c + r).1, by have := (c + r).isLt; omega⟩),
        Or.inr (Nat.mul_mod_left br b)⟩ := by
  have hdiv1 : (br * b + r.1) / b = br := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hdiv2 : (bc * b + c.1) / b = bc := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  have hmod1 : (br * b + r.1) % b = r.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hmod2 : (bc * b + c.1) % b = c.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  have hcond : 0 < b ∧ ((br * b + r.1) / b) * b + b ≤ m ∧
      ((bc * b + c.1) / b) * b + b ≤ n := ⟨hb, by rw [hdiv1]; exact hr, by rw [hdiv2]; exact hc⟩
  rw [leftShiftReduceCell_def, dite_eq_left hcond]; ext <;> dsimp
  · rw [hdiv1]
  · rw [hdiv2, hmod2, hmod1]; rfl

private lemma coloring_leftShiftReduceCell_eq {m n k b : ℕ} {χ : GridColoring m n k}
    (hb : 0 < b) (hshift : HasGridLeftShift b χ) (p : Fin m × Fin n) :
    χ (leftShiftReduceCell m n b p).1 = χ p := by
  by_cases hcond : 0 < b ∧ (p.1.1 / b) * b + b ≤ m ∧ (p.2.1 / b) * b + b ≤ n
  · rw [leftShiftReduceCell_def, dite_eq_left hcond]
    have hspec := (hasSubgridLeftShiftAt_iff b (p.1.1 / b) (p.2.1 / b) χ).mp
      ((hasGridLeftShift_iff b χ).mp hshift (p.1.1 / b) (p.2.1 / b))
      hcond.2.1 hcond.2.2 ⟨p.1.1 % b, Nat.mod_lt _ hb⟩ ⟨p.2.1 % b, Nat.mod_lt _ hb⟩
    have hp1 : (⟨(p.1.1 / b) * b + p.1.1 % b, by
        have := Nat.mod_lt p.1.1 hb; omega⟩ : Fin m) = p.1 := by
      ext; dsimp; rw [Nat.mul_comm]; exact Nat.div_add_mod p.1.1 b
    have hp2 : (⟨(p.2.1 / b) * b + p.2.1 % b, by
        have := Nat.mod_lt p.2.1 hb; omega⟩ : Fin n) = p.2 := by
      ext; dsimp; rw [Nat.mul_comm]; exact Nat.div_add_mod p.2.1 b
    have hq2 : (⟨(p.2.1 / b) * b + (⟨p.2.1 % b, Nat.mod_lt _ hb⟩ +
        ⟨p.1.1 % b, Nat.mod_lt _ hb⟩ : Fin b).1, by
        have := (⟨p.2.1 % b, Nat.mod_lt _ hb⟩ +
          ⟨p.1.1 % b, Nat.mod_lt _ hb⟩ : Fin b).isLt; omega⟩ : Fin n) =
        ⟨(p.2.1 / b) * b + (p.2.1 % b + p.1.1 % b) % b, by
          have := Nat.mod_lt (p.2.1 % b + p.1.1 % b) hb; omega⟩ := by ext; rfl
    rw [hp1, hp2, hq2] at hspec; exact hspec.symm
  · rw [leftShiftReduceCell_def, dite_eq_right hcond]

/-- Soundness and completeness of the direct row-0 variable-substitution encoding
(`main.tex:1271`), derived via `BooleanFunction.CNF.isSatisfiable_mapVars_iff`. -/
theorem satisfiable_directLeftShiftCNF_iff {m n k b : ℕ} (hb : 0 < b) :
    (directLeftShiftCNF m n k b).IsSatisfiable ↔
      ∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridLeftShift b χ := by
  rw [directLeftShiftCNF_def, CNF.isSatisfiable_mapVars_iff]
  constructor
  · rintro ⟨σ, hσ, hfib⟩
    obtain ⟨χ, hfree, hσ_eq⟩ := (evalCNF_gridColoringCNF_iff σ).mp hσ
    refine ⟨χ, hfree, (hasGridLeftShift_iff b χ).mpr fun br bc ↦ ?_⟩
    rw [hasSubgridLeftShiftAt_iff]; intro hr hc r c
    have h1 := leftShiftReduceCell_subgrid (m := m) (n := n) hb hr hc r c
    have h0 := leftShiftReduceCell_subgrid (m := m) (n := n) hb hr hc ⟨0, hb⟩ (c + r)
    have hcell : leftShiftReduceCell m n b (⟨br * b + r.1, by have := r.isLt; omega⟩,
          ⟨bc * b + c.1, by have := c.isLt; omega⟩) =
        leftShiftReduceCell m n b (⟨br * b, by omega⟩,
          ⟨bc * b + (c + r).1, by have := (c + r).isLt; omega⟩) := by
      rw [h1]; refine Eq.trans ?_ h0.symm
      congr 2; ext; simp [Fin.add_def]
    let col := χ (⟨br * b + r.1, by have := r.isLt; omega⟩,
      ⟨bc * b + c.1, by have := c.isLt; omega⟩)
    have hvar : leftShiftReduceVar m n k b (⟨br * b + r.1, by have := r.isLt; omega⟩,
          ⟨bc * b + c.1, by have := c.isLt; omega⟩, col) =
        leftShiftReduceVar m n k b (⟨br * b, by omega⟩,
          ⟨bc * b + (c + r).1, by have := (c + r).isLt; omega⟩, col) := by
      simp [leftShiftReduceVar_def, hcell]
    have heval := hfib
      (gridVarEquiv m n k (⟨br * b + r.1, by have := r.isLt; omega⟩,
        ⟨bc * b + c.1, by have := c.isLt; omega⟩, col))
      (gridVarEquiv m n k (⟨br * b, by omega⟩,
        ⟨bc * b + (c + r).1, by have := (c + r).isLt; omega⟩, col))
      (by simp [hvar])
    rw [hσ_eq, assignmentOfColoring_gridVarEquiv, assignmentOfColoring_gridVarEquiv] at heval
    have htrue : decide (χ (⟨br * b + r.1, by have := r.isLt; omega⟩,
        ⟨bc * b + c.1, by have := c.isLt; omega⟩) = col) = true := decide_eq_true rfl
    rw [htrue, eq_comm, decide_eq_true_eq] at heval; exact heval.symm
  · rintro ⟨χ, hfree, hshift⟩
    refine ⟨assignmentOfColoring χ, (evalCNF_gridColoringCNF_iff _).mpr ⟨χ, hfree, rfl⟩,
      fun u v huv ↦ ?_⟩
    have huv' := (directShiftVarEquiv m n k b).injective huv
    have hcell : leftShiftReduceCell m n b
        (((gridVarEquiv m n k).symm u).1, ((gridVarEquiv m n k).symm u).2.1) =
        leftShiftReduceCell m n b
        (((gridVarEquiv m n k).symm v).1, ((gridVarEquiv m n k).symm v).2.1) :=
      congrArg (Prod.fst : DirectShiftCell m n b × Fin k → DirectShiftCell m n b) huv'
    have hcol : ((gridVarEquiv m n k).symm u).2.2 = ((gridVarEquiv m n k).symm v).2.2 :=
      congrArg (Prod.snd : DirectShiftCell m n b × Fin k → Fin k) huv'
    rw [assignmentOfColoring_def]
    dsimp only
    rw [← coloring_leftShiftReduceCell_eq hb hshift
      (((gridVarEquiv m n k).symm u).1, ((gridVarEquiv m n k).symm u).2.1),
      ← coloring_leftShiftReduceCell_eq hb hshift
      (((gridVarEquiv m n k).symm v).1, ((gridVarEquiv m n k).symm v).2.1),
      hcell, hcol]

end

end Papers.arxiv_2012_12582
