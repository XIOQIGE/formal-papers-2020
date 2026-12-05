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

public import PaperLib.Combinatorics.Chessboard.Basic
public import Papers.arxiv_2012_12582.Defs
public import Papers.arxiv_2012_12582.GridSymmetries

/-!
# Rook-Graph Isomorphism Characterization of Grid Coloring Equivalence

Formalization of the graph-isomorphism reduction in Section 3 (`section:class`) of
`arXiv:2012.12582v1`, *Avoiding Monochromatic Rectangles Using Shift Patterns* by Zhenjun Liu,
Leroy Chew, and Marijn Heule, verified under standard Lean axioms.

## Main declarations

- `rookBoxGraph`: the rook graph $K_n \mathbin{\square} K_n$ on `Fin n × Fin n`
- `rookGraphSquare_iso_rookBoxGraph`: canonical bridge to `Combinatorics.Chessboard.rookGraph`
- `ColoredGraphIso`, `ColoredGraphIsoUpToColorPerm`: colored rook-graph isomorphism relations
- `rookBoxGraph_iso_classify`: rigidity classification of automorphisms of `rookBoxGraph n`
  for `1 < n` into row/column permutations with or without diagonal transposition
- `gridIso_of_coloredGraphIso`, `gridIso_of_coloredGraphIsoUpToColorPerm`: Section 3 Prop. 1
- `rowPerm_graphIso`, `colPerm_graphIso`, `rowSwap_graphIso`, `colSwap_graphIso`,
  `transpose_graphIso` and colored graph isomorphism corollaries: Section 3 Prop. 2
- `gridIso_iff_coloredGraphIsoUpToColorPerm`: full equivalence between `GridIso` and
  `ColoredGraphIsoUpToColorPerm` when `1 < n`

## Source correspondence

- `section:class` (`main.tex:831-835`): identification of $G_{n, n}$ with the rook graph on
  $n^2$ vertices.
- Section 3 Proposition 1 (`main.tex:837-874`): graph isomorphism implies grid coloring
  isomorphism for $n > 1$, via the two-case rigidity proof on rows and columns.
- Section 3 Proposition 2 (`main.tex:877-897`): row transpositions, column transpositions, and
  diagonal flips induce colored graph isomorphisms, yielding the full characterization up to
  color permutations.

## Formalization Notes

None in this section; see `Papers/arxiv_2012_12582/README.md` (`## Formalization Notes`) for
discrepancies in later sections.
-/

namespace Papers.arxiv_2012_12582

public section

/-! ### 1. The rook graph $K_n \mathbin{\square} K_n$ and chessboard bridge -/

/-- The rook graph on `Fin n × Fin n`, modeled as the Cartesian box product
$K_n \mathbin{\square} K_n$. Two distinct cells `(a, b)` and `(c, d)` are adjacent iff
`a = c` or `b = d`. -/
def rookBoxGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin n))

/-- Definitional unfolding of `rookBoxGraph`. -/
theorem rookBoxGraph_def (n : ℕ) :
    rookBoxGraph n = (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin n)) := by rfl

/-- Two cells in `rookBoxGraph n` are adjacent iff they are distinct and share either their
first or second coordinate. -/
@[simp]
theorem rookBoxGraph_adj {n : ℕ} (u v : Fin n × Fin n) :
    (rookBoxGraph n).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) := by
  rw [rookBoxGraph_def, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, SimpleGraph.top_adj]
  simp only [ne_eq, Prod.ext_iff]
  tauto

/-- Canonical graph isomorphism between the chessboard rook graph on `squareBoard n` and
`rookBoxGraph n`. -/
def rookGraphSquare_iso_rookBoxGraph (n : ℕ) :
    Combinatorics.Chessboard.rookGraph (Combinatorics.Chessboard.squareBoard n) ≃g
      rookBoxGraph n :=
  Combinatorics.Chessboard.rookGraphSquareIso n

@[simp, grind =]
theorem rookGraphSquare_iso_rookBoxGraph_apply (n : ℕ)
    (u : Combinatorics.Chessboard.squareBoard n) :
    rookGraphSquare_iso_rookBoxGraph n u =
      Combinatorics.Chessboard.rookGraphSquareIso n u := by rfl

@[simp, grind =]
theorem rookGraphSquare_iso_rookBoxGraph_symm_apply (n : ℕ) (w : Fin n × Fin n) :
    (rookGraphSquare_iso_rookBoxGraph n).symm w =
      (Combinatorics.Chessboard.rookGraphSquareIso n).symm w := by rfl

/-! ### 2. Colored rook-graph isomorphisms -/

/-- Two $k$-colorings of $G_{n, n}$ are color-graph isomorphic if there is an automorphism of
`rookBoxGraph n` preserving cell colors verbatim. -/
def ColoredGraphIso {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) : Prop :=
  ∃ f : rookBoxGraph n ≃g rookBoxGraph n, ∀ p, χ₁ p = χ₂ (f p)

theorem coloredGraphIso_def {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) :
    ColoredGraphIso χ₁ χ₂ =
      ∃ f : rookBoxGraph n ≃g rookBoxGraph n, ∀ p, χ₁ p = χ₂ (f p) := by rfl

@[simp, grind =]
theorem coloredGraphIso_iff {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) :
    ColoredGraphIso χ₁ χ₂ ↔
      ∃ f : rookBoxGraph n ≃g rookBoxGraph n, ∀ p, χ₁ p = χ₂ (f p) := by rfl

theorem coloredGraphIso_refl {n k : ℕ} (χ : GridColoring n n k) : ColoredGraphIso χ χ :=
  (coloredGraphIso_iff χ χ).mpr ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩

theorem coloredGraphIso_symm {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (h : ColoredGraphIso χ₁ χ₂) : ColoredGraphIso χ₂ χ₁ := by
  obtain ⟨f, hf⟩ := (coloredGraphIso_iff _ _).mp h
  exact (coloredGraphIso_iff _ _).mpr
    ⟨f.symm, fun p ↦ (congrArg χ₂ (f.apply_symm_apply p)).symm.trans (hf (f.symm p)).symm⟩

theorem coloredGraphIso_trans {n k : ℕ} {χ₁ χ₂ χ₃ : GridColoring n n k}
    (h₁ : ColoredGraphIso χ₁ χ₂) (h₂ : ColoredGraphIso χ₂ χ₃) : ColoredGraphIso χ₁ χ₃ := by
  obtain ⟨f, hf⟩ := (coloredGraphIso_iff _ _).mp h₁
  obtain ⟨g, hg⟩ := (coloredGraphIso_iff _ _).mp h₂
  exact (coloredGraphIso_iff _ _).mpr ⟨f.trans g, fun p ↦ (hf p).trans (hg (f p))⟩

/-- `ColoredGraphIso` is an equivalence relation on `GridColoring n n k`. -/
theorem equivalence_coloredGraphIso (n k : ℕ) :
    Equivalence (ColoredGraphIso (n := n) (k := k)) :=
  ⟨coloredGraphIso_refl, fun h ↦ coloredGraphIso_symm h,
    fun h₁ h₂ ↦ coloredGraphIso_trans h₁ h₂⟩

/-- Two $k$-colorings of $G_{n, n}$ are colored-graph isomorphic up to color permutation if there
is an automorphism of `rookBoxGraph n` and a permutation of colors identifying them. -/
def ColoredGraphIsoUpToColorPerm {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) : Prop :=
  ∃ (f : rookBoxGraph n ≃g rookBoxGraph n) (π : Equiv.Perm (Fin k)), ∀ p, π (χ₁ p) = χ₂ (f p)

theorem coloredGraphIsoUpToColorPerm_def {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) :
    ColoredGraphIsoUpToColorPerm χ₁ χ₂ =
      ∃ (f : rookBoxGraph n ≃g rookBoxGraph n) (π : Equiv.Perm (Fin k)),
        ∀ p, π (χ₁ p) = χ₂ (f p) := by rfl

@[simp, grind =]
theorem coloredGraphIsoUpToColorPerm_iff {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) :
    ColoredGraphIsoUpToColorPerm χ₁ χ₂ ↔
      ∃ (f : rookBoxGraph n ≃g rookBoxGraph n) (π : Equiv.Perm (Fin k)),
        ∀ p, π (χ₁ p) = χ₂ (f p) := by rfl

theorem coloredGraphIsoUpToColorPerm_refl {n k : ℕ} (χ : GridColoring n n k) :
    ColoredGraphIsoUpToColorPerm χ χ :=
  (coloredGraphIsoUpToColorPerm_iff χ χ).mpr ⟨SimpleGraph.Iso.refl, 1, fun _ ↦ rfl⟩

theorem coloredGraphIsoUpToColorPerm_symm {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (h : ColoredGraphIsoUpToColorPerm χ₁ χ₂) : ColoredGraphIsoUpToColorPerm χ₂ χ₁ := by
  obtain ⟨f, π, hfp⟩ := (coloredGraphIsoUpToColorPerm_iff _ _).mp h
  refine (coloredGraphIsoUpToColorPerm_iff _ _).mpr ⟨f.symm, π⁻¹, fun p ↦ ?_⟩
  have h1 : π (χ₁ (f.symm p)) = χ₂ p := by simpa using hfp (f.symm p)
  rw [← h1]
  exact π.symm_apply_apply _

theorem coloredGraphIsoUpToColorPerm_trans {n k : ℕ} {χ₁ χ₂ χ₃ : GridColoring n n k}
    (h₁ : ColoredGraphIsoUpToColorPerm χ₁ χ₂) (h₂ : ColoredGraphIsoUpToColorPerm χ₂ χ₃) :
    ColoredGraphIsoUpToColorPerm χ₁ χ₃ := by
  obtain ⟨f, π, hf⟩ := (coloredGraphIsoUpToColorPerm_iff _ _).mp h₁
  obtain ⟨g, σ, hg⟩ := (coloredGraphIsoUpToColorPerm_iff _ _).mp h₂
  refine (coloredGraphIsoUpToColorPerm_iff _ _).mpr ⟨f.trans g, σ * π, fun p ↦ ?_⟩
  rw [Equiv.Perm.mul_apply, hf p]
  exact hg (f p)

/-- `ColoredGraphIsoUpToColorPerm` is an equivalence relation on `GridColoring n n k`. -/
theorem equivalence_coloredGraphIsoUpToColorPerm (n k : ℕ) :
    Equivalence (ColoredGraphIsoUpToColorPerm (n := n) (k := k)) :=
  ⟨coloredGraphIsoUpToColorPerm_refl, fun h ↦ coloredGraphIsoUpToColorPerm_symm h,
    fun h₁ h₂ ↦ coloredGraphIsoUpToColorPerm_trans h₁ h₂⟩

/-- Exact colored graph isomorphism implies colored graph isomorphism up to color permutation. -/
theorem coloredGraphIsoUpToColorPerm_of_coloredGraphIso {n k : ℕ}
    {χ₁ χ₂ : GridColoring n n k} (h : ColoredGraphIso χ₁ χ₂) :
    ColoredGraphIsoUpToColorPerm χ₁ χ₂ := by
  obtain ⟨f, hf⟩ := (coloredGraphIso_iff _ _).mp h
  exact (coloredGraphIsoUpToColorPerm_iff _ _).mpr ⟨f, 1, fun p ↦ hf p⟩

/-! ### 3. Symmetries as graph isomorphisms -/

/-- Any row permutation induces an automorphism of `rookBoxGraph n`. -/
def rowPerm_graphIso {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    rookBoxGraph n ≃g rookBoxGraph n where
  toEquiv := Equiv.prodCongr ρ (Equiv.refl (Fin n))
  map_rel_iff' {u v} := by
    rw [rookBoxGraph_adj, rookBoxGraph_adj]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_refl, id_eq, ne_eq,
      Prod.ext_iff, ρ.injective.eq_iff]

@[simp, grind =]
theorem rowPerm_graphIso_apply {n : ℕ} (ρ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    rowPerm_graphIso ρ p = (ρ p.1, p.2) := by rfl

@[simp, grind =]
theorem rowPerm_graphIso_symm_apply {n : ℕ} (ρ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    (rowPerm_graphIso ρ).symm p = (ρ⁻¹ p.1, p.2) := by rfl

/-- Any column permutation induces an automorphism of `rookBoxGraph n`. -/
def colPerm_graphIso {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    rookBoxGraph n ≃g rookBoxGraph n where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin n)) γ
  map_rel_iff' {u v} := by
    rw [rookBoxGraph_adj, rookBoxGraph_adj]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_refl, id_eq, ne_eq,
      Prod.ext_iff, γ.injective.eq_iff]

@[simp, grind =]
theorem colPerm_graphIso_apply {n : ℕ} (γ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    colPerm_graphIso γ p = (p.1, γ p.2) := by rfl

@[simp, grind =]
theorem colPerm_graphIso_symm_apply {n : ℕ} (γ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    (colPerm_graphIso γ).symm p = (p.1, γ⁻¹ p.2) := by rfl

/-- A row transposition swapping rows `i₁` and `i₂` induces an automorphism of
`rookBoxGraph n`. -/
def rowSwap_graphIso {n : ℕ} (i₁ i₂ : Fin n) : rookBoxGraph n ≃g rookBoxGraph n :=
  rowPerm_graphIso (Equiv.swap i₁ i₂)

@[simp, grind =]
theorem rowSwap_graphIso_apply {n : ℕ} (i₁ i₂ : Fin n) (p : Fin n × Fin n) :
    rowSwap_graphIso i₁ i₂ p = (Equiv.swap i₁ i₂ p.1, p.2) := by rfl

@[simp, grind =]
theorem rowSwap_graphIso_symm_apply {n : ℕ} (i₁ i₂ : Fin n) (p : Fin n × Fin n) :
    (rowSwap_graphIso i₁ i₂).symm p = (Equiv.swap i₁ i₂ p.1, p.2) := by
  change (rowPerm_graphIso (Equiv.swap i₁ i₂)).symm p = _
  rw [rowPerm_graphIso_symm_apply, Equiv.swap_inv]

/-- A column transposition swapping columns `j₁` and `j₂` induces an automorphism of
`rookBoxGraph n`. -/
def colSwap_graphIso {n : ℕ} (j₁ j₂ : Fin n) : rookBoxGraph n ≃g rookBoxGraph n :=
  colPerm_graphIso (Equiv.swap j₁ j₂)

@[simp, grind =]
theorem colSwap_graphIso_apply {n : ℕ} (j₁ j₂ : Fin n) (p : Fin n × Fin n) :
    colSwap_graphIso j₁ j₂ p = (p.1, Equiv.swap j₁ j₂ p.2) := by rfl

@[simp, grind =]
theorem colSwap_graphIso_symm_apply {n : ℕ} (j₁ j₂ : Fin n) (p : Fin n × Fin n) :
    (colSwap_graphIso j₁ j₂).symm p = (p.1, Equiv.swap j₁ j₂ p.2) := by
  change (colPerm_graphIso (Equiv.swap j₁ j₂)).symm p = _
  rw [colPerm_graphIso_symm_apply, Equiv.swap_inv]

/-- Diagonal transposition `(i, j) ↦ (j, i)` induces an automorphism of `rookBoxGraph n`. -/
def transpose_graphIso {n : ℕ} : rookBoxGraph n ≃g rookBoxGraph n :=
  SimpleGraph.boxProdComm (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin n))

@[simp, grind =]
theorem transpose_graphIso_apply {n : ℕ} (p : Fin n × Fin n) :
    transpose_graphIso p = (p.2, p.1) := by rfl

@[simp, grind =]
theorem transpose_graphIso_symm_apply {n : ℕ} (p : Fin n × Fin n) :
    (transpose_graphIso (n := n)).symm p = (p.2, p.1) := by rfl

/-! ### 4. Rigidity of `rookBoxGraph` automorphisms (`1 < n`) -/

private lemma exists_ne_fin {n : ℕ} (hn : 1 < n) (x : Fin n) : ∃ y : Fin n, y ≠ x := by
  have h0lt : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  by_cases hx : x = ⟨0, h0lt⟩
  · refine ⟨⟨1, hn⟩, ?_⟩
    intro h
    have hval : (1 : ℕ) = 0 := congrArg Fin.val (h.trans hx)
    omega
  · exact ⟨⟨0, h0lt⟩, Ne.symm hx⟩

private lemma adj_row {n : ℕ} (a : Fin n) {b c : Fin n} (hbc : b ≠ c) :
    (rookBoxGraph n).Adj (a, b) (a, c) :=
  (rookBoxGraph_adj _ _).mpr ⟨fun h ↦ hbc (congrArg Prod.snd h), Or.inl rfl⟩

private lemma adj_col {n : ℕ} {a b : Fin n} (c : Fin n) (hab : a ≠ b) :
    (rookBoxGraph n).Adj (a, c) (b, c) :=
  (rookBoxGraph_adj _ _).mpr ⟨fun h ↦ hab (congrArg Prod.fst h), Or.inr rfl⟩

private lemma rookBoxGraph_iso_line_fst_fixed {n : ℕ}
    (f : rookBoxGraph n ≃g rookBoxGraph n) {r b c : Fin n} (hbc : b ≠ c)
    (hsame : (f (r, b)).1 = (f (r, c)).1) (t : Fin n) :
    (f (r, t)).1 = (f (r, b)).1 := by
  by_cases htb : t = b
  · rw [htb]
  · by_cases htc : t = c
    · rw [htc, hsame]
    · have hf_b := (rookBoxGraph_adj _ _).mp (f.map_rel_iff.mpr (adj_row r htb))
      have hf_c := (rookBoxGraph_adj _ _).mp (f.map_rel_iff.mpr (adj_row r htc))
      by_contra hne
      rcases hf_b.2 with h1 | h2
      · exact hne h1
      · rcases hf_c.2 with h1' | h2'
        · exact hne (h1'.trans hsame.symm)
        · exact hbc (congrArg Prod.snd (f.injective (Prod.ext hsame (h2.symm.trans h2'))))

private lemma rookBoxGraph_iso_preimage_fst {n : ℕ} (hn : 1 < n)
    (f : rookBoxGraph n ≃g rookBoxGraph n) {r : Fin n} {α β : Fin n}
    (hrow : ∀ t : Fin n, (f (r, t)).1 = α) :
    (f.symm (α, β)).1 = r := by
  let u := f.symm (α, β)
  have hfu : f u = (α, β) := f.apply_symm_apply _
  obtain ⟨t, ht⟩ := exists_ne_fin hn u.2
  by_contra hur
  have hne : f u ≠ f (r, t) := fun h ↦ hur (congrArg Prod.fst (f.injective h))
  have hadj : (rookBoxGraph n).Adj (f u) (f (r, t)) :=
    (rookBoxGraph_adj _ _).mpr ⟨hne, Or.inl (by rw [hfu, hrow t])⟩
  rcases ((rookBoxGraph_adj _ _).mp (f.map_rel_iff.mp hadj)).2 with h1 | h2
  · exact hur h1
  · exact ht h2.symm

private lemma rookBoxGraph_iso_all_rows_fixed {n : ℕ} (hn : 1 < n)
    (f : rookBoxGraph n ≃g rookBoxGraph n) {i j q : Fin n} (hjq : j ≠ q)
    (hsame : (f (i, j)).1 = (f (i, q)).1) (a d e : Fin n) :
    (f (a, d)).1 = (f (a, e)).1 := by
  have hrow_i : ∀ t : Fin n, (f (i, t)).1 = (f (i, j)).1 :=
    rookBoxGraph_iso_line_fst_fixed f hjq hsame
  by_cases hai : a = i
  · subst hai
    exact (hrow_i d).trans (hrow_i e).symm
  · by_contra hne_row
    have hde : d ≠ e := fun h ↦ hne_row (congrArg (fun x ↦ (f (a, x)).1) h)
    have hf_de := (rookBoxGraph_adj _ _).mp (f.map_rel_iff.mpr (adj_row a hde))
    have hcol_de : (f (a, d)).2 = (f (a, e)).2 := by
      rcases hf_de.2 with h1 | h2
      · exact False.elim (hne_row h1)
      · exact h2
    let g := f.trans transpose_graphIso
    have hcol_a : ∀ t : Fin n, (f (a, t)).2 = (f (a, d)).2 :=
      rookBoxGraph_iso_line_fst_fixed g hde hcol_de
    have hu_i : (f.symm ((f (i, j)).1, (f (a, d)).2)).1 = i :=
      rookBoxGraph_iso_preimage_fst hn f hrow_i
    have hu_a : (g.symm ((f (a, d)).2, (f (i, j)).1)).1 = a :=
      rookBoxGraph_iso_preimage_fst hn g hcol_a
    have hgu : g.symm ((f (a, d)).2, (f (i, j)).1) = f.symm ((f (i, j)).1, (f (a, d)).2) := by
      rfl
    rw [hgu] at hu_a
    exact hai (hu_a.symm.trans hu_i)

private lemma rookBoxGraph_iso_first_col_fixed {n : ℕ}
    (f : rookBoxGraph n ≃g rookBoxGraph n) {i j q : Fin n} (hjq : j ≠ q)
    (hsame : (f (i, j)).1 = (f (i, q)).1) (t : Fin n) :
    (f (t, j)).2 = (f (i, j)).2 := by
  by_cases hti : t = i
  · rw [hti]
  · have hf_ij := (rookBoxGraph_adj _ _).mp (f.map_rel_iff.mpr (adj_col j hti))
    rcases hf_ij.2 with h1 | h2
    · have hne_iq : f (t, j) ≠ f (i, q) :=
        fun h ↦ hti (congrArg Prod.fst (f.injective h))
      have hadj_fiq : (rookBoxGraph n).Adj (f (t, j)) (f (i, q)) :=
        (rookBoxGraph_adj _ _).mpr ⟨hne_iq, Or.inl (h1.trans hsame)⟩
      rcases ((rookBoxGraph_adj _ _).mp (f.map_rel_iff.mp hadj_fiq)).2 with hti' | hjq'
      · exact False.elim (hti hti')
      · exact False.elim (hjq hjq')
    · exact h2

private lemma rookBoxGraph_iso_all_cols_fixed {n : ℕ} (hn : 1 < n)
    (f : rookBoxGraph n ≃g rookBoxGraph n) {i j q : Fin n} (hjq : j ≠ q)
    (hsame : (f (i, j)).1 = (f (i, q)).1) (a b d : Fin n) :
    (f (a, d)).2 = (f (b, d)).2 := by
  obtain ⟨i', hii'⟩ := exists_ne_fin hn i
  have hcol_j := rookBoxGraph_iso_first_col_fixed f hjq hsame i'
  let g := transpose_graphIso.trans (f.trans transpose_graphIso)
  have hsame_g : (g (j, i)).1 = (g (j, i')).1 := by
    simpa [g, RelIso.trans_apply] using hcol_j.symm
  simpa [g, RelIso.trans_apply] using
    rookBoxGraph_iso_all_rows_fixed hn g hii'.symm hsame_g d a b

private lemma rookBoxGraph_iso_sameRow {n : ℕ} (hn : 1 < n)
    (f : rookBoxGraph n ≃g rookBoxGraph n) {i j q : Fin n} (hjq : j ≠ q)
    (hsame : (f (i, j)).1 = (f (i, q)).1) :
    ∃ ρ γ : Equiv.Perm (Fin n), ∀ a b, f (a, b) = (ρ a, γ b) := by
  have hrows : ∀ a d e : Fin n, (f (a, d)).1 = (f (a, e)).1 :=
    rookBoxGraph_iso_all_rows_fixed hn f hjq hsame
  have hcols : ∀ a b d : Fin n, (f (a, d)).2 = (f (b, d)).2 :=
    rookBoxGraph_iso_all_cols_fixed hn f hjq hsame
  have hρ_inj : Function.Injective (fun a : Fin n ↦ (f (a, j)).1) := by
    intro a₁ a₂ ha
    exact congrArg Prod.fst (f.injective (Prod.ext ha (hcols a₁ a₂ j)))
  have hγ_inj : Function.Injective (fun b : Fin n ↦ (f (i, b)).2) := by
    intro b₁ b₂ hb
    exact congrArg Prod.snd (f.injective (Prod.ext (hrows i b₁ b₂) hb))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hρ_inj),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hγ_inj), fun a b ↦ ?_⟩
  exact Prod.ext (hrows a b j) (hcols a i b)

/-- Classification of automorphisms of `rookBoxGraph n` for `1 < n`: every graph automorphism is
either a pair of row and column permutations `(i, j) ↦ (ρ i, γ j)` or the same composed with a
diagonal transposition `(i, j) ↦ (ρ j, γ i)`. -/
theorem rookBoxGraph_iso_classify {n : ℕ} (hn : 1 < n) (f : rookBoxGraph n ≃g rookBoxGraph n) :
    (∃ ρ γ : Equiv.Perm (Fin n), ∀ i j, f (i, j) = (ρ i, γ j)) ∨
      (∃ ρ γ : Equiv.Perm (Fin n), ∀ i j, f (i, j) = (ρ j, γ i)) := by
  have h0lt : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  let i : Fin n := ⟨0, h0lt⟩
  let j : Fin n := ⟨0, h0lt⟩
  let q : Fin n := ⟨1, hn⟩
  have hjq : j ≠ q := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hf_adj := (rookBoxGraph_adj _ _).mp (f.map_rel_iff.mpr (adj_row i hjq))
  rcases hf_adj.2 with hsame_row | hsame_col
  · exact Or.inl (rookBoxGraph_iso_sameRow hn f hjq hsame_row)
  · right
    have hsame_swap : ((f.trans transpose_graphIso) (i, j)).1 =
        ((f.trans transpose_graphIso) (i, q)).1 := by
      simp only [RelIso.trans_apply, transpose_graphIso_apply]
      exact hsame_col
    obtain ⟨ρ, γ, hfg⟩ := rookBoxGraph_iso_sameRow hn (f.trans transpose_graphIso) hjq hsame_swap
    refine ⟨γ, ρ, fun a b ↦ ?_⟩
    have h1 := congrArg Prod.snd (hfg a b)
    have h2 := congrArg Prod.fst (hfg a b)
    simp only [RelIso.trans_apply, transpose_graphIso_apply] at h1 h2
    exact Prod.ext h1 h2

/-! ### 5. Grid isomorphism from colored graph isomorphism -/

/-- For `1 < n`, a colored graph isomorphism up to color permutation induces a grid coloring
isomorphism (`GridIso`). -/
theorem gridIso_of_coloredGraphIsoUpToColorPerm {n k : ℕ} (hn : 1 < n)
    {χ₁ χ₂ : GridColoring n n k} (h : ColoredGraphIsoUpToColorPerm χ₁ χ₂) :
    GridIso χ₁ χ₂ := by
  rw [coloredGraphIsoUpToColorPerm_iff] at h
  rcases h with ⟨f, π, hfp⟩
  have hrev : ∀ a b : Fin n, χ₂ (a, b) = π (χ₁ (f.symm (a, b))) := by
    intro a b
    have h1 := hfp (f.symm (a, b))
    rw [f.apply_symm_apply (a, b)] at h1
    exact h1.symm
  rcases rookBoxGraph_iso_classify hn f.symm with ⟨ρ, γ, hf⟩ | ⟨ρ, γ, hf⟩
  · refine gridIso_of_perms π ρ γ false ?_
    funext ⟨a, b⟩
    simp only [Bool.false_eq_true, ↓reduceIte, rowPerm_apply, colPerm_apply, colorPerm_apply]
    rw [hrev a b, hf a b]
  · refine gridIso_of_perms π ρ γ true ?_
    funext ⟨a, b⟩
    simp only [↓reduceIte, transposeColoring_apply, rowPerm_apply, colPerm_apply, colorPerm_apply]
    rw [hrev a b, hf a b]

/-- For `1 < n`, an exact colored graph isomorphism induces a grid coloring isomorphism
(`GridIso`). -/
theorem gridIso_of_coloredGraphIso {n k : ℕ} (hn : 1 < n)
    {χ₁ χ₂ : GridColoring n n k} (h : ColoredGraphIso χ₁ χ₂) :
    GridIso χ₁ χ₂ :=
  gridIso_of_coloredGraphIsoUpToColorPerm hn (coloredGraphIsoUpToColorPerm_of_coloredGraphIso h)

/-! ### 6. Grid symmetries induce colored graph isomorphisms and the equivalence -/

/-- Any row permutation induces an exact colored graph isomorphism between `χ` and
`rowPerm ρ χ`. -/
theorem coloredGraphIso_rowPerm {n k : ℕ} (χ : GridColoring n n k) (ρ : Equiv.Perm (Fin n)) :
    ColoredGraphIso χ (rowPerm ρ χ) :=
  (coloredGraphIso_iff _ _).mpr ⟨rowPerm_graphIso ρ⁻¹, fun ⟨i, j⟩ ↦ by simp⟩

/-- Any column permutation induces an exact colored graph isomorphism between `χ` and
`colPerm γ χ`. -/
theorem coloredGraphIso_colPerm {n k : ℕ} (χ : GridColoring n n k) (γ : Equiv.Perm (Fin n)) :
    ColoredGraphIso χ (colPerm γ χ) :=
  (coloredGraphIso_iff _ _).mpr ⟨colPerm_graphIso γ⁻¹, fun ⟨i, j⟩ ↦ by simp⟩

/-- A row transposition induces an exact colored graph isomorphism between `χ` and the
row-swapped coloring. -/
theorem coloredGraphIso_rowSwap {n k : ℕ} (χ : GridColoring n n k) (i₁ i₂ : Fin n) :
    ColoredGraphIso χ (rowPerm (Equiv.swap i₁ i₂) χ) :=
  coloredGraphIso_rowPerm χ (Equiv.swap i₁ i₂)

/-- A column transposition induces an exact colored graph isomorphism between `χ` and the
column-swapped coloring. -/
theorem coloredGraphIso_colSwap {n k : ℕ} (χ : GridColoring n n k) (j₁ j₂ : Fin n) :
    ColoredGraphIso χ (colPerm (Equiv.swap j₁ j₂) χ) :=
  coloredGraphIso_colPerm χ (Equiv.swap j₁ j₂)

/-- A diagonal flip induces an exact colored graph isomorphism between `χ` and
`transposeColoring χ`. -/
theorem coloredGraphIso_transpose {n k : ℕ} (χ : GridColoring n n k) :
    ColoredGraphIso χ (transposeColoring χ) :=
  (coloredGraphIso_iff _ _).mpr ⟨transpose_graphIso, fun ⟨i, j⟩ ↦ by simp⟩

/-- A color permutation induces a colored graph isomorphism up to color permutation. -/
theorem coloredGraphIsoUpToColorPerm_colorPerm {n k : ℕ} (π : Equiv.Perm (Fin k))
    (χ : GridColoring n n k) :
    ColoredGraphIsoUpToColorPerm χ (colorPerm π χ) :=
  (coloredGraphIsoUpToColorPerm_iff _ _).mpr
    ⟨SimpleGraph.Iso.refl, π, fun p ↦ (colorPerm_apply π χ p).symm⟩

/-- Any grid coloring isomorphism induces a colored graph isomorphism up to color permutation. -/
theorem coloredGraphIsoUpToColorPerm_of_gridIso {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (h : GridIso χ₁ χ₂) : ColoredGraphIsoUpToColorPerm χ₁ χ₂ := by
  obtain ⟨π, ρ, γ, t, rfl⟩ := (gridIso_iff_exists_perms χ₁ χ₂).mp h
  refine (coloredGraphIsoUpToColorPerm_iff _ _).mpr ?_
  cases t
  · exact ⟨(rowPerm_graphIso ρ⁻¹).trans (colPerm_graphIso γ⁻¹), π, fun ⟨i, j⟩ ↦ by simp⟩
  · exact ⟨((rowPerm_graphIso ρ⁻¹).trans (colPerm_graphIso γ⁻¹)).trans transpose_graphIso,
      π, fun ⟨i, j⟩ ↦ by simp⟩

/-- For `1 < n`, two $k$-colorings of $G_{n, n}$ are grid-isomorphic (`GridIso`) iff their
rook graphs are isomorphic up to a permutation of colors. -/
theorem gridIso_iff_coloredGraphIsoUpToColorPerm {n k : ℕ} (hn : 1 < n)
    (χ₁ χ₂ : GridColoring n n k) :
    GridIso χ₁ χ₂ ↔ ColoredGraphIsoUpToColorPerm χ₁ χ₂ :=
  ⟨coloredGraphIsoUpToColorPerm_of_gridIso, gridIso_of_coloredGraphIsoUpToColorPerm hn⟩

/-! ### 7. Non-vacuity and separation witnesses -/

/-- Concrete adjacency and non-adjacency witness in `rookBoxGraph 2`. -/
theorem rookBoxGraph_two_adj_witness :
    (rookBoxGraph 2).Adj (0, 0) (0, 1) ∧ ¬ (rookBoxGraph 2).Adj (0, 0) (1, 1) := by
  simp

/-- Non-triviality witness: `transpose_graphIso` on `rookBoxGraph 2` is not of the form
`(i, j) ↦ (ρ i, γ j)`, demonstrating that the transpose branch of `rookBoxGraph_iso_classify`
is genuinely needed. -/
theorem transpose_graphIso_not_prod_perm :
    ¬ ∃ ρ γ : Equiv.Perm (Fin 2),
      ∀ i j : Fin 2, (transpose_graphIso (n := 2)) (i, j) = (ρ i, γ j) := by
  rintro ⟨ρ, γ, h⟩
  have h00 := congrArg Prod.fst (h 0 0)
  have h01 := congrArg Prod.fst (h 0 1)
  simp only [transpose_graphIso_apply] at h00 h01
  have : (0 : Fin 2) = 1 := h00.trans h01.symm
  exact absurd this (by decide)

end

end Papers.arxiv_2012_12582
