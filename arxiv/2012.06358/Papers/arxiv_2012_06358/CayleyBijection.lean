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

public import Papers.arxiv_2012_06358.TreeBijection

/-!
# Cayley-Tree Bijection `\alpha`, Dénes' Formula, and Statistic Transfer

This module formalizes, under standard Lean axioms, the bijection `\alpha` between labeled
Cayley trees `\mathfrak{C}_n` and rooted edge-labeled trees `\mathfrak{C}'_n`, verifies `\alpha`
on the 6-vertex benchmark tree, derives Dénes' `n^{n - 2}` enumeration formula for minimal
factorizations of the `n`-cycle, and transfers the trivariate statistics
`(\mathbb{T}_1, \mathbb{T}_2, \mathbb{M}_1)` to `(\deg_1, \deg'_2, |L_1|)` on `\mathfrak{C}_n` to
reformulate `G_n(x, y, z)`:

1. **Cayley-tree bijection `\alpha` (`subOneEquiv`, `pulledEdgeLabel`, `cayleyToEdgeLabeled`,
   `cayleyToEdgeLabeledEquiv`)**: pulls non-root vertex labels towards root `1`, subtracts `1`, and
   erases vertex labels, with inverse pushing each edge label away from the root and adding `1`.
2. **6-vertex benchmark check (`alphaBenchmarkTree`, `pulledEdgeLabel_alphaBenchmarkTree`)**:
   verifies on the Cayley tree with edges `{1,5}, {1,2}, {5,4}, {2,6}, {2,3}` that `\alpha` assigns
   edge labels `4, 1, 3, 5, 2`.
3. **Dénes' enumeration formula (`factorizationToCayleyEquiv`, `card_minimalFactorization`,
   `evalGenG_eq_pow_mul_integral_uniformOn`)**: composes `\alpha^{-1} ∘ \mathcal{E}` to establish
   `|\mathfrak{M}_n| = n^{n - 2}` (`2 ≤ n`) and `n^{n - 2} \mathbb{E}[x^{\mathbb{T}_1}
   y^{\mathbb{T}_2} z^{\mathbb{M}_1}] = G_n(x, y, z)`.
4. **Statistic transfer and Cayley-tree reformulation of `G_n` (`statT_one_eq_treeDeg`,
   `statT_two_eq_degPrimeTwo`, `statM_one_eq_card_greedyPath`, `genG_eq_treeGenG`,
   `evalGenG_eq_evalTreeGenG`)**: identifies `(\mathbb{T}_1(f), \mathbb{T}_2(f), \mathbb{M}_1(f))`
   with `(\deg_1(t), \deg'_2(t), |L_1(t)|)` for `t = \alpha^{-1}(\mathcal{E}(f))`.

## Main declarations

- `Papers.arxiv_2012_06358.subOneEquiv`, `Papers.arxiv_2012_06358.pulledEdgeLabel`,
  `Papers.arxiv_2012_06358.pulledEdgeLabel_of_isChild`,
  `Papers.arxiv_2012_06358.cayleyToEdgeLabeledRep`,
  `Papers.arxiv_2012_06358.cayleyToEdgeLabeled`,
  `Papers.arxiv_2012_06358.cayleyToEdgeLabeledEquiv`
- `Papers.arxiv_2012_06358.alphaBenchmarkTree`,
  `Papers.arxiv_2012_06358.pulledEdgeLabel_alphaBenchmarkTree`
- `Papers.arxiv_2012_06358.factorizationToCayleyEquiv`,
  `Papers.arxiv_2012_06358.card_minimalFactorization`,
  `Papers.arxiv_2012_06358.evalGenG_eq_pow_mul_integral_uniformOn`
- `Papers.arxiv_2012_06358.statT_one_eq_treeDeg`,
  `Papers.arxiv_2012_06358.statT_two_eq_degPrimeTwo`,
  `Papers.arxiv_2012_06358.statM_one_eq_card_greedyPath`,
  `Papers.arxiv_2012_06358.genG_eq_treeGenG`,
  `Papers.arxiv_2012_06358.evalGenG_eq_evalTreeGenG`

## Source correspondence

Source file: `main.tex`

- Section 2.1 (`the bij`): `subOneEquiv`, `pulledEdgeLabel`, `cayleyToEdgeLabeled`,
  `cayleyToEdgeLabeledEquiv`, `alphaBenchmarkTree`, `pulledEdgeLabel_alphaBenchmarkTree`,
  `card_minimalFactorization`, `evalGenG_eq_pow_mul_integral_uniformOn`.
- Section 2.2 (`gn with cayley trees`): `factorizationToCayleyEquiv`, `statT_one_eq_treeDeg`,
  `statT_two_eq_degPrimeTwo`, `statM_one_eq_card_greedyPath`, `genG_eq_treeGenG`,
  `evalGenG_eq_evalTreeGenG`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_06358

/-! ### 1. Cayley-Tree Bijection `\alpha` -/

/-- Bijection `{v : vertexSet n // v ≠ 1} ≃ vertexSet (n - 1)` (`2 ≤ n`) subtracting `1` from
non-root vertex labels. -/
def subOneEquiv {n : ℕ} (hn : 2 ≤ n) :
    {v : vertexSet n // v ≠ ⟨1, one_mem_vertexSet (by omega)⟩} ≃ vertexSet (n - 1) where
  toFun v := ⟨v.1.1 - 1, by
    have hv := mem_vertexSet_iff.mp v.1.2
    have hne : v.1.1 ≠ 1 := fun h ↦ v.2 (Subtype.ext h)
    rw [mem_vertexSet_iff]; omega⟩
  invFun ℓ := ⟨⟨ℓ.1 + 1, by
      have hℓ := mem_vertexSet_iff.mp ℓ.2; rw [mem_vertexSet_iff]; omega⟩,
    fun h ↦ by
      have hℓ := mem_vertexSet_iff.mp ℓ.2
      have hval := congrArg Subtype.val h; dsimp only at hval; omega⟩
  left_inv v := by
    have hv := mem_vertexSet_iff.mp v.1.2
    have hne : v.1.1 ≠ 1 := fun h ↦ v.2 (Subtype.ext h)
    ext; dsimp only; omega
  right_inv ℓ := by ext; dsimp only; omega

/-- Pulled edge labeling on `t : CayleyTree n` (`2 ≤ n`): rooting `t` at `1`, each edge
`s(v, parent(v))` (`v ≠ 1`) receives label `v - 1 ∈ vertexSet (n - 1)`. -/
noncomputable def pulledEdgeLabel {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    t.1.edgeSet ≃ vertexSet (n - 1) :=
  (SimpleGraph.treeEdgeEquivNeRoot t.2 ⟨1, one_mem_vertexSet (by omega)⟩).symm.trans
    (subOneEquiv hn)

/-- On any child edge `s(u, v)` (`t.2.IsChild 1 u v`), `pulledEdgeLabel hn t` assigns `v - 1`. -/
theorem pulledEdgeLabel_of_isChild {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n)
    {u v : vertexSet n} (h : t.2.IsChild ⟨1, one_mem_vertexSet (by omega)⟩ u v) :
    (pulledEdgeLabel hn t ⟨s(u, v), t.1.mem_edgeSet.mpr h.adj⟩).1 = v.1 - 1 := by
  change ((SimpleGraph.treeEdgeEquivNeRoot t.2 ⟨1, one_mem_vertexSet (by omega)⟩).symm
    ⟨s(u, v), t.1.mem_edgeSet.mpr h.adj⟩).1.1 - 1 = v.1 - 1
  rw [SimpleGraph.treeEdgeEquivNeRoot_symm_apply_of_isChild t.2 h]

/-- Concrete representative on `Fin n` of `\alpha(t)` for `t : CayleyTree n` (`2 ≤ n`). -/
noncomputable def cayleyToEdgeLabeledRep {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    RootedEdgeLabeledRep n :=
  repOfVertexEdgeLabeledTree (by omega) ⟨t.1, t.2, pulledEdgeLabel hn t⟩

/-- Forward map `\alpha : \mathfrak{C}_n → \mathfrak{C}'_n` (`2 ≤ n`) pulling non-root vertex labels
towards root `1`, subtracting `1`, and erasing vertex labels. -/
noncomputable def cayleyToEdgeLabeled {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    RootedEdgeLabeledTree n :=
  ⟦cayleyToEdgeLabeledRep hn t⟧

private noncomputable def repCayleyLabeling {n : ℕ} (hn : 2 ≤ n) (R : RootedEdgeLabeledRep n)
    (w : Fin n) : vertexSet n :=
  if hw : w = R.root then ⟨1, one_mem_vertexSet (by omega)⟩
  else ((subOneEquiv hn).symm
    (R.edgeLabel (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w, hw⟩))).1

private lemma bijective_repCayleyLabeling {n : ℕ} (hn : 2 ≤ n) (R : RootedEdgeLabeledRep n) :
    Function.Bijective (repCayleyLabeling hn R) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun w₁ w₂ h ↦ ?_, by rw [Fintype.card_fin, Fintype.card_coe, card_vertexSet]⟩
  dsimp only [repCayleyLabeling] at h; split_ifs at h with hw₁ hw₂ hw₂
  · exact hw₁.trans hw₂.symm
  · exact (((subOneEquiv hn).symm
      (R.edgeLabel (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w₂, hw₂⟩))).2 h.symm).elim
  · exact (((subOneEquiv hn).symm
      (R.edgeLabel (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w₁, hw₁⟩))).2 h).elim
  · exact congrArg Subtype.val ((SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root).injective
      (R.edgeLabel.injective ((subOneEquiv hn).symm.injective (Subtype.ext h))))

private noncomputable def edgeLabeledRepToCayley {n : ℕ} (hn : 2 ≤ n)
    (R : RootedEdgeLabeledRep n) : CayleyTree n :=
  let e := Equiv.ofBijective (repCayleyLabeling hn R) (bijective_repCayleyLabeling hn R)
  ⟨R.graph.comap e.symm, by exact (comapIso R.graph e.symm).isTree_iff.mpr R.isTree⟩

private lemma iso_treeParent {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hT₁ : G₁.IsTree) (hT₂ : G₂.IsTree) (φ : G₁ ≃g G₂) {o₁ : V₁} {o₂ : V₂} (ho : φ o₁ = o₂)
    {w : V₁} (hw : w ≠ o₁) :
    hT₂.treeParent o₂ (φ w) = φ (hT₁.treeParent o₁ w) := by
  have hchild₁ := hT₁.isChild_iff_adj_and_dist_eq.mp (hT₁.isChild_treeParent hw)
  refine hT₂.isAncestor_treeParent_of_isChild <| hT₂.isChild_iff_adj_and_dist_eq.mpr
    ⟨φ.map_rel_iff'.mpr hchild₁.1, by rw [← ho]; simpa [SimpleGraph.dist] using hchild₁.2⟩

private lemma edgeLabeledRepToCayley_congr {n : ℕ} (hn : 2 ≤ n) {R₁ R₂ : RootedEdgeLabeledRep n}
    (h : RootedEdgeLabeledIso R₁ R₂) :
    edgeLabeledRepToCayley hn R₁ = edgeLabeledRepToCayley hn R₂ := by
  obtain ⟨φ, hr, hL⟩ := h
  have hlab : ∀ w : Fin n, repCayleyLabeling hn R₂ (φ w) = repCayleyLabeling hn R₁ w := by
    intro w; dsimp only [repCayleyLabeling]; by_cases hw : w = R₁.root
    · subst hw; simp [hr]
    · have hφw : φ w ≠ R₂.root := by rw [← hr]; exact φ.injective.ne hw
      simp only [hw, hφw, ↓reduceDIte]; congr 2
      have he_eq : SimpleGraph.treeEdgeEquivNeRoot R₂.isTree R₂.root ⟨φ w, hφw⟩ =
          isoMapEdge φ (SimpleGraph.treeEdgeEquivNeRoot R₁.isTree R₁.root ⟨w, hw⟩) := by
        apply Subtype.ext
        rw [SimpleGraph.treeEdgeEquivNeRoot_apply_coe, isoMapEdge_coe,
          SimpleGraph.treeEdgeEquivNeRoot_apply_coe, Sym2.map_mk,
          iso_treeParent R₁.isTree R₂.isTree φ hr hw]
      rw [he_eq, hL]
  let e₁ := Equiv.ofBijective (repCayleyLabeling hn R₁) (bijective_repCayleyLabeling hn R₁)
  let e₂ := Equiv.ofBijective (repCayleyLabeling hn R₂) (bijective_repCayleyLabeling hn R₂)
  have hsymm : ∀ v : vertexSet n, e₂.symm v = φ (e₁.symm v) := fun v ↦ e₂.injective <| by
    rw [Equiv.apply_symm_apply]
    have h1 : e₂ (φ (e₁.symm v)) = repCayleyLabeling hn R₂ (φ (e₁.symm v)) := rfl
    have h2 : repCayleyLabeling hn R₁ (e₁.symm v) = e₁ (e₁.symm v) := rfl
    rw [h1, hlab, h2, e₁.apply_symm_apply]
  ext u v; change R₁.graph.Adj (e₁.symm u) (e₁.symm v) ↔ R₂.graph.Adj (e₂.symm u) (e₂.symm v)
  rw [hsymm u, hsymm v]; exact φ.map_rel_iff'.symm

private lemma cayleyToEdgeLabeled_left_inv {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    edgeLabeledRepToCayley hn (cayleyToEdgeLabeledRep hn t) = t := by
  let R := cayleyToEdgeLabeledRep hn t; let φ₀ := (finOrderIsoVertexSet n).toEquiv
  let r₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  let iso : R.graph ≃g t.1 := comapIso t.1 φ₀
  have hlab : repCayleyLabeling hn R = φ₀ := by
    funext w; dsimp only [repCayleyLabeling]
    have hroot : R.root = φ₀.symm r₁ := rfl
    by_cases hw : w = R.root
    · rw [hw, hroot]; change r₁ = φ₀ (φ₀.symm r₁); rw [Equiv.apply_symm_apply]
    · simp only [hw, ↓reduceDIte]
      have hφw : φ₀ w ≠ r₁ := fun hc ↦
        hw (hroot.symm ▸ (φ₀.symm_apply_apply w).symm.trans (congrArg φ₀.symm hc))
      have he_eq : isoMapEdge iso (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w, hw⟩) =
          SimpleGraph.treeEdgeEquivNeRoot t.2 r₁ ⟨φ₀ w, hφw⟩ := by
        apply Subtype.ext
        rw [isoMapEdge_coe, SimpleGraph.treeEdgeEquivNeRoot_apply_coe,
          SimpleGraph.treeEdgeEquivNeRoot_apply_coe, Sym2.map_mk,
          ← iso_treeParent R.isTree t.2 iso (by change φ₀ (φ₀.symm r₁) = r₁; simp : iso R.root = r₁)
            hw]; rfl
      change ((subOneEquiv hn).symm (pulledEdgeLabel hn t
        (isoMapEdge iso (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w, hw⟩)))).1 = φ₀ w
      rw [he_eq]; dsimp only [pulledEdgeLabel, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let eR := Equiv.ofBijective (repCayleyLabeling hn R) (bijective_repCayleyLabeling hn R)
  have hsymm : ∀ x : vertexSet n, eR.symm x = φ₀.symm x := fun x ↦ eR.injective <| by
    rw [Equiv.apply_symm_apply]
    have h1 : eR (φ₀.symm x) = repCayleyLabeling hn R (φ₀.symm x) := rfl
    rw [h1, hlab, Equiv.apply_symm_apply]
  ext u v; change R.graph.Adj (eR.symm u) (eR.symm v) ↔ t.1.Adj u v
  rw [hsymm u, hsymm v]
  change t.1.Adj (φ₀ (φ₀.symm u)) (φ₀ (φ₀.symm v)) ↔ t.1.Adj u v
  rw [φ₀.apply_symm_apply, φ₀.apply_symm_apply]

private lemma cayleyToEdgeLabeled_right_inv {n : ℕ} (hn : 2 ≤ n) (R : RootedEdgeLabeledRep n) :
    cayleyToEdgeLabeled hn (edgeLabeledRepToCayley hn R) = ⟦R⟧ := by
  apply Quotient.sound
  let t := edgeLabeledRepToCayley hn R; let φ₀ := (finOrderIsoVertexSet n).toEquiv
  let eR := Equiv.ofBijective (repCayleyLabeling hn R) (bijective_repCayleyLabeling hn R)
  let r₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  let isoRt : R.graph ≃g t.1 := (comapIso R.graph eR.symm).symm
  let iso : (cayleyToEdgeLabeledRep hn t).graph ≃g R.graph :=
    (comapIso t.1 φ₀).trans isoRt.symm
  have heroot : eR R.root = r₁ := by
    change repCayleyLabeling hn R R.root = r₁; simp [repCayleyLabeling, r₁]
  refine ⟨iso, ?_, fun e ↦ ?_⟩
  · change eR.symm (φ₀ (φ₀.symm r₁)) = R.root
    rw [Equiv.apply_symm_apply, ← heroot, Equiv.symm_apply_apply]
  · obtain ⟨⟨w, hw⟩, hw_eq⟩ := (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root).surjective
      (isoMapEdge iso e)
    have hew : eR w ≠ r₁ := by rw [← heroot]; exact eR.injective.ne hw
    have hpar := iso_treeParent R.isTree t.2 isoRt heroot hw
    have hmap : isoMapEdge (comapIso t.1 φ₀) e =
        SimpleGraph.treeEdgeEquivNeRoot t.2 r₁ ⟨eR w, hew⟩ := by
      have he_eq : e = isoMapEdge iso.symm
          (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w, hw⟩) := by
        rw [hw_eq]
        apply Subtype.ext; rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ x y => simp
      rw [he_eq]; apply Subtype.ext
      change Sym2.map ⇑(comapIso t.1 φ₀)
          (Sym2.map ⇑iso.symm (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w, hw⟩).1) =
        (SimpleGraph.treeEdgeEquivNeRoot t.2 r₁ ⟨eR w, hew⟩).1
      rw [SimpleGraph.treeEdgeEquivNeRoot_apply_coe, SimpleGraph.treeEdgeEquivNeRoot_apply_coe,
        Sym2.map_mk, Sym2.map_mk]
      have h1 : (comapIso t.1 φ₀) (iso.symm w) = eR w := Equiv.apply_symm_apply φ₀ (eR w)
      have h2 : (comapIso t.1 φ₀) (iso.symm (R.isTree.treeParent R.root w)) =
          t.2.treeParent r₁ (eR w) := by
        have hpar' : t.2.treeParent r₁ (eR w) = eR (R.isTree.treeParent R.root w) := hpar
        rw [hpar']; exact Equiv.apply_symm_apply φ₀ (eR (R.isTree.treeParent R.root w))
      change s((comapIso t.1 φ₀) (iso.symm w),
          (comapIso t.1 φ₀) (iso.symm (R.isTree.treeParent R.root w))) =
        s(eR w, t.2.treeParent r₁ (eR w))
      rw [h1, h2]
    change R.edgeLabel (isoMapEdge iso e) =
      pulledEdgeLabel hn t (isoMapEdge (comapIso t.1 φ₀) e)
    rw [hmap, ← hw_eq]
    dsimp only [pulledEdgeLabel, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]
    have hew_def : (⟨eR w, hew⟩ : {v : vertexSet n // v ≠ r₁}) =
        (subOneEquiv hn).symm
          (R.edgeLabel (SimpleGraph.treeEdgeEquivNeRoot R.isTree R.root ⟨w, hw⟩)) :=
      Subtype.ext (by change repCayleyLabeling hn R w = _; simp [repCayleyLabeling, hw])
    rw [hew_def, Equiv.apply_symm_apply]

/-- Bijectivity of `cayleyToEdgeLabeled hn : CayleyTree n → RootedEdgeLabeledTree n`. -/
theorem cayleyToEdgeLabeled_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (cayleyToEdgeLabeled hn) :=
  ⟨fun t₁ t₂ h ↦ by
    obtain ⟨φ, hr, hL⟩ := Quotient.exact h
    have heq := edgeLabeledRepToCayley_congr hn ⟨φ, hr, hL⟩
    rwa [cayleyToEdgeLabeled_left_inv, cayleyToEdgeLabeled_left_inv] at heq,
   fun q ↦ Quotient.inductionOn q fun R ↦
    ⟨edgeLabeledRepToCayley hn R, cayleyToEdgeLabeled_right_inv hn R⟩⟩

/-- **Cayley-Tree Bijection `\alpha`**: equivalence `CayleyTree n ≃ RootedEdgeLabeledTree n`
(`2 ≤ n`) pulling non-root vertex labels towards root `1` and subtracting `1`. -/
noncomputable def cayleyToEdgeLabeledEquiv {n : ℕ} (hn : 2 ≤ n) :
    CayleyTree n ≃ RootedEdgeLabeledTree n :=
  Equiv.ofBijective (cayleyToEdgeLabeled hn) (cayleyToEdgeLabeled_bijective hn)

@[simp, grind =]
theorem cayleyToEdgeLabeledEquiv_apply {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n) :
    cayleyToEdgeLabeledEquiv hn t = cayleyToEdgeLabeled hn t := rfl

/-! ### 2. Concrete 6-Vertex Benchmark Tree for `\alpha` -/

/-- Unordered edges `{1,5}, {1,2}, {5,4}, {2,6}, {2,3}` of the 6-vertex benchmark Cayley tree. -/
def alphaBenchmarkEdges : Finset (Sym2 ℕ) :=
  {s(1, 5), s(1, 2), s(5, 4), s(2, 6), s(2, 3)}

/-- Underlying simple graph on `vertexSet 6` of the 6-vertex benchmark tree. -/
def alphaBenchmarkGraph : SimpleGraph (vertexSet 6) where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∈ alphaBenchmarkEdges
  symm := ⟨fun _ _ ⟨hne, hm⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Computable adjacency decidability for `alphaBenchmarkGraph`. -/
instance instDecidableRelAlphaBenchmarkGraph : DecidableRel alphaBenchmarkGraph.Adj :=
  fun _ _ ↦ instDecidableAnd

/-- Concrete 6-vertex benchmark tree `t ∈ \mathfrak{C}_6` with edges
`{1,5}, {1,2}, {5,4}, {2,6}, {2,3}`. -/
def alphaBenchmarkTree : CayleyTree 6 :=
  ⟨alphaBenchmarkGraph, by
    rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨?_, ?_⟩
    · let v1 : vertexSet 6 := ⟨1, by decide⟩; let v2 : vertexSet 6 := ⟨2, by decide⟩
      let v5 : vertexSet 6 := ⟨5, by decide⟩; let _ : Nonempty (vertexSet 6) := ⟨v1⟩
      have hr2 : alphaBenchmarkGraph.Reachable v1 v2 := SimpleGraph.Adj.reachable (by decide)
      have hr5 : alphaBenchmarkGraph.Reachable v1 v5 := SimpleGraph.Adj.reachable (by decide)
      have hreach : ∀ v : vertexSet 6, alphaBenchmarkGraph.Reachable v1 v := by
        rintro ⟨val, hmem⟩; fin_cases hmem
        exacts [.refl v1, hr2, hr2.trans (SimpleGraph.Adj.reachable (by decide)),
          hr5.trans (SimpleGraph.Adj.reachable (by decide)), hr5,
          hr2.trans (SimpleGraph.Adj.reachable (by decide))]
      exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
    · rw [Nat.card_eq_fintype_card, ← alphaBenchmarkGraph.edgeFinset_card,
        Nat.card_eq_fintype_card]; decide⟩

private lemma isChild_two_step_of_not_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r u v : V} (hru : G.Adj r u) (huv : G.Adj u v) (hrv_ne : v ≠ r) (hrv_nadj : ¬ G.Adj r v) :
    hG.IsChild r u v := by
  rw [hG.isChild_iff_adj_and_dist_eq]
  refine ⟨huv, ?_⟩
  have hd_ru : G.dist r u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hru
  have hd_rv_le : G.dist r v ≤ 2 :=
    G.dist_le (SimpleGraph.Walk.cons hru (SimpleGraph.Walk.cons huv .nil))
  have hd_rv_ne0 : G.dist r v ≠ 0 := mt hG.connected.dist_eq_zero_iff.mp hrv_ne.symm
  have hd_rv_ne1 : G.dist r v ≠ 1 := mt SimpleGraph.dist_eq_one_iff_adj.mp hrv_nadj
  omega

/-- Concrete verification on `alphaBenchmarkTree` (`n = 6`): pulling vertex labels towards root `1`
and subtracting `1` assigns labels `4, 1, 3, 5, 2` to the edges
`{1,5}, {1,2}, {5,4}, {2,6}, {2,3}`. -/
theorem pulledEdgeLabel_alphaBenchmarkTree :
    let hn : 2 ≤ 6 := by decide
    let v1 : vertexSet 6 := ⟨1, one_mem_vertexSet (by decide)⟩
    let v2 : vertexSet 6 := ⟨2, by decide⟩; let v3 : vertexSet 6 := ⟨3, by decide⟩
    let v4 : vertexSet 6 := ⟨4, by decide⟩; let v5 : vertexSet 6 := ⟨5, by decide⟩
    let v6 : vertexSet 6 := ⟨6, by decide⟩
    (pulledEdgeLabel hn alphaBenchmarkTree ⟨s(v1, v5), by
        change alphaBenchmarkGraph.Adj v1 v5; decide⟩).1 = 4 ∧
      (pulledEdgeLabel hn alphaBenchmarkTree ⟨s(v1, v2), by
        change alphaBenchmarkGraph.Adj v1 v2; decide⟩).1 = 1 ∧
      (pulledEdgeLabel hn alphaBenchmarkTree ⟨s(v5, v4), by
        change alphaBenchmarkGraph.Adj v5 v4; decide⟩).1 = 3 ∧
      (pulledEdgeLabel hn alphaBenchmarkTree ⟨s(v2, v6), by
        change alphaBenchmarkGraph.Adj v2 v6; decide⟩).1 = 5 ∧
      (pulledEdgeLabel hn alphaBenchmarkTree ⟨s(v2, v3), by
        change alphaBenchmarkGraph.Adj v2 v3; decide⟩).1 = 2 := by
  let _ : DecidableRel alphaBenchmarkTree.1.Adj := instDecidableRelAlphaBenchmarkGraph
  dsimp only
  let v1 : vertexSet 6 := ⟨1, one_mem_vertexSet (by decide)⟩
  let v2 : vertexSet 6 := ⟨2, by decide⟩; let v3 : vertexSet 6 := ⟨3, by decide⟩
  let v4 : vertexSet 6 := ⟨4, by decide⟩; let v5 : vertexSet 6 := ⟨5, by decide⟩
  let v6 : vertexSet 6 := ⟨6, by decide⟩
  have hc15 : alphaBenchmarkTree.2.IsChild v1 v1 v5 :=
    ⟨by decide, alphaBenchmarkTree.2.isAncestor_root v1 v5⟩
  have hc12 : alphaBenchmarkTree.2.IsChild v1 v1 v2 :=
    ⟨by decide, alphaBenchmarkTree.2.isAncestor_root v1 v2⟩
  have hc54 := isChild_two_step_of_not_adj alphaBenchmarkTree.2
    (by decide : alphaBenchmarkTree.1.Adj v1 v5) (by decide : alphaBenchmarkTree.1.Adj v5 v4)
    (by decide) (by decide)
  have hc26 := isChild_two_step_of_not_adj alphaBenchmarkTree.2
    (by decide : alphaBenchmarkTree.1.Adj v1 v2) (by decide : alphaBenchmarkTree.1.Adj v2 v6)
    (by decide) (by decide)
  have hc23 := isChild_two_step_of_not_adj alphaBenchmarkTree.2
    (by decide : alphaBenchmarkTree.1.Adj v1 v2) (by decide : alphaBenchmarkTree.1.Adj v2 v3)
    (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    [rw [pulledEdgeLabel_of_isChild (by decide) alphaBenchmarkTree hc15];
     rw [pulledEdgeLabel_of_isChild (by decide) alphaBenchmarkTree hc12];
     rw [pulledEdgeLabel_of_isChild (by decide) alphaBenchmarkTree hc54];
     rw [pulledEdgeLabel_of_isChild (by decide) alphaBenchmarkTree hc26];
     rw [pulledEdgeLabel_of_isChild (by decide) alphaBenchmarkTree hc23]] <;> rfl

/-! ### 3. Dénes' Enumeration Formula and Composite Bijection `\alpha^{-1} ∘ \mathcal{E}` -/

/-- Composite bijection `\mathfrak{M}_n ≃ \mathfrak{C}_n` (`2 ≤ n`) sending `f` to
`\alpha^{-1}(\mathcal{E}(f))`. -/
noncomputable def factorizationToCayleyEquiv {n : ℕ} (hn : 2 ≤ n) :
    MinimalFactorization n ≃ CayleyTree n :=
  (eraseVertexLabelsEquiv hn).trans (cayleyToEdgeLabeledEquiv hn).symm

theorem factorizationToCayleyEquiv_def {n : ℕ} (hn : 2 ≤ n) :
    factorizationToCayleyEquiv hn =
      (eraseVertexLabelsEquiv hn).trans (cayleyToEdgeLabeledEquiv hn).symm := rfl

/-- **Dénes' Enumeration Formula**: for `2 ≤ n`, the number of minimal factorizations of the
`n`-cycle `(1 2 ... n)` equals `n ^ (n - 2)`. -/
theorem card_minimalFactorization {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (MinimalFactorization n) = n ^ (n - 2) := by
  rw [Fintype.card_congr (factorizationToCayleyEquiv hn), card_cayleyTree (by omega)]

/-- Normalized uniform-expectation formula for `G_n(x, y, z)` (`2 ≤ n`):
`n ^ (n - 2) · \mathbb{E}[x^{\mathbb{T}_1} y^{\mathbb{T}_2} z^{\mathbb{M}_1}] = G_n(x, y, z)`. -/
theorem evalGenG_eq_pow_mul_integral_uniformOn {n : ℕ} (hn : 2 ≤ n) (x y z : ℝ) :
    (n : ℝ) ^ (n - 2) *
      ∫ f : MinimalFactorization n, x ^ statT f 1 * y ^ statT f 2 * z ^ statM f 1
        ∂(ProbabilityTheory.uniformOn Set.univ) = evalGenG n x y z := by
  rw [← evalGenG_eq_card_mul_integral_uniformOn hn x y z, card_minimalFactorization hn,
    Nat.cast_pow]

/-! ### 4. Statistic Transfer from `\mathfrak{M}_n` to `\mathfrak{C}_n` and `G_n` -/

private lemma statT_eq_ncard_neighborSet {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n)
    (v : vertexSet n) :
    statT f v.1 = ((labeledTreeOfFactorization hn f).graph.neighborSet v).ncard := by
  rw [statT_of_mem f v.2]
  let T := labeledTreeOfFactorization hn f
  let eOf : Fin (n - 1) ≃ T.graph.edgeSet :=
    (finOrderIsoVertexSet (n - 1)).toEquiv.trans T.edgeLabel.symm
  have hmove : ∀ i : Fin (n - 1), f.transpositions i v ≠ v ↔ v ∈ (eOf i).1 := fun i ↦ by
    rw [← edgeSwap_labeledTreeOfFactorization hn f i]; exact edgeSwap_apply_ne_self_iff (eOf i) v
  let _ : DecidablePred (fun e : T.graph.edgeSet ↦ v ∈ e.1) := fun _ ↦ Classical.propDecidable _
  let _ : Fintype T.graph.edgeSet := Fintype.ofFinite _
  have hcard1 : (Finset.univ.filter fun i : Fin (n - 1) ↦ f.transpositions i v ≠ v).card =
      (Finset.univ.filter fun e : T.graph.edgeSet ↦ v ∈ e.1).card := by
    refine Finset.card_bij (fun i _ ↦ eOf i) ?_ (fun _ _ _ _ h ↦ eOf.injective h) ?_
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, (hmove i).mp hi.2⟩
    · intro e he; rw [Finset.mem_filter] at he
      exact ⟨eOf.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmove _).mpr (by simpa using he.2)⟩, eOf.apply_symm_apply e⟩
  rw [hcard1]; let _ : Fintype (T.graph.neighborSet v) := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]; symm
  refine Finset.card_bij
    (fun w _ ↦ (⟨s(v, w.1), T.graph.mem_edgeSet.mpr w.2⟩ : T.graph.edgeSet))
    (fun w _ ↦ by simp) (fun w₁ _ w₂ _ h ↦ ?_) (fun ⟨e, he⟩ hmem ↦ ?_)
  · have hw₂ : T.graph.Adj v w₂.1 := w₂.2
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hw⟩ | ⟨hvw₁, _⟩
    · exact Subtype.ext hw
    · exact (hw₂.ne hvw₁).elim
  · rw [Finset.mem_filter] at hmem; induction e using Sym2.ind with | _ a b =>
      have hadj : T.graph.Adj a b := T.graph.mem_edgeSet.mp he
      rcases Sym2.mem_iff.mp hmem.2 with rfl | rfl
      · exact ⟨⟨b, hadj⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨a, hadj.symm⟩, Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩

private lemma cayley_nextEdgePathAux_vs_greedyPathList {n : ℕ} (hn : 2 ≤ n) (t : CayleyTree n)
    (v : vertexSet n) (hpar : t.2.treeParent ⟨1, one_mem_vertexSet (by omega)⟩ v ≤ v) :
    let R_t := cayleyToEdgeLabeledRep hn t
    let φ₀ := (finOrderIsoVertexSet n).toEquiv
    (nextEdgePathAux R_t (v.1 - 1) (φ₀.symm v)).length = (greedyPathList t v).length ∧
      (nextEdgePathAux R_t (v.1 - 1) (φ₀.symm v)).foldl (fun u e ↦ edgeSwap e.1 u) (φ₀.symm v) =
        if hne : greedyPathList t v = [] then φ₀.symm v
        else φ₀.symm ((greedyPathList t v).getLast hne) := by
  intro R_t φ₀
  let r₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  have hchild_of_adj_lt : ∀ {w : vertexSet n}, t.1.Adj v w → v < w → t.2.IsChild r₁ v w := by
    intro w hadj hlt
    rcases (t.2.adj_iff_isChild_or_isChild (o := r₁)).mp hadj with hc | hc
    · exact hc
    · have hp : t.2.treeParent r₁ v = w := t.2.isAncestor_treeParent_of_isChild hc
      change t.2.treeParent r₁ v ≤ v at hpar; rw [hp] at hpar; exact (not_lt_of_ge hpar hlt).elim
  have hmem_iff : ∀ ℓ : vertexSet (n - 1),
      ℓ ∈ incidentLargerLabels R_t (v.1 - 1) (φ₀.symm v) ↔
        ((subOneEquiv hn).symm ℓ).1 ∈ largerNeighbors t v := by
    intro ℓ; let w_sub := (subOneEquiv hn).symm ℓ
    have hw_val : w_sub.1.1 = ℓ.1 + 1 := rfl
    have hsymm_e : (R_t.edgeLabel.symm ℓ).1 =
        s(φ₀.symm w_sub.1, φ₀.symm (t.2.treeParent r₁ w_sub.1)) := by
      change Sym2.map φ₀.symm
        (SimpleGraph.treeEdgeEquivNeRoot t.2 r₁ ((subOneEquiv hn).symm ℓ)).1 = _
      rw [SimpleGraph.treeEdgeEquivNeRoot_apply_coe, Sym2.map_mk]
    rw [mem_incidentLargerLabels, hsymm_e, Sym2.mem_iff, φ₀.symm.injective.eq_iff,
      φ₀.symm.injective.eq_iff, mem_largerNeighbors]
    have hv_mem := mem_vertexSet_iff.mp v.2
    constructor
    · rintro ⟨(hvw | hvp), hlt_b⟩
      · have hveq : v.1 = w_sub.1.1 := congrArg Subtype.val hvw; omega
      · have hpeq : v = t.2.treeParent r₁ w_sub.1 := hvp
        have hadj : t.1.Adj (t.2.treeParent r₁ w_sub.1) w_sub.1 := t.2.adj_treeParent w_sub.2
        refine ⟨hpeq ▸ hadj, Subtype.mk_lt_mk.mpr ?_⟩
        have hpeq_val : v.1 = (t.2.treeParent r₁ w_sub.1).1 := congrArg Subtype.val hpeq; omega
    · rintro ⟨hadj, hlt⟩
      have hp : t.2.treeParent r₁ w_sub.1 = v :=
        t.2.isAncestor_treeParent_of_isChild (hchild_of_adj_lt hadj hlt)
      refine ⟨Or.inr hp.symm, ?_⟩
      have hlt_val : v.1 < w_sub.1.1 := hlt; rw [hw_val] at hlt_val; omega
  by_cases hN : (largerNeighbors t v).Nonempty
  · let w₀ := (largerNeighbors t v).min' hN
    have hw₀ := mem_largerNeighbors.mp (Finset.min'_mem (largerNeighbors t v) hN)
    have hcw₀ : t.2.IsChild r₁ v w₀ := hchild_of_adj_lt hw₀.1 hw₀.2
    let ℓ₀ : vertexSet (n - 1) := subOneEquiv hn ⟨w₀, hcw₀.ne_root⟩
    have hℓ₀_mem : ℓ₀ ∈ incidentLargerLabels R_t (v.1 - 1) (φ₀.symm v) := by
      rw [hmem_iff]; dsimp only [ℓ₀]; rw [Equiv.symm_apply_apply]; exact Finset.min'_mem _ hN
    have hS : (incidentLargerLabels R_t (v.1 - 1) (φ₀.symm v)).Nonempty := ⟨ℓ₀, hℓ₀_mem⟩
    have hmin_eq : (incidentLargerLabels R_t (v.1 - 1) (φ₀.symm v)).min' hS = ℓ₀ := by
      refine le_antisymm (Finset.min'_le _ _ hℓ₀_mem) ?_
      let ℓ_m := (incidentLargerLabels R_t (v.1 - 1) (φ₀.symm v)).min' hS
      have hm_mem := (hmem_iff ℓ_m).mp (Finset.min'_mem _ hS)
      have hle_w : w₀.1 ≤ ((subOneEquiv hn).symm ℓ_m).1.1 := Finset.min'_le _ _ hm_mem
      have hsub : w₀.1 - 1 ≤ ℓ_m.1 := by
        have hw_m : ((subOneEquiv hn).symm ℓ_m).1.1 = ℓ_m.1 + 1 := rfl
        omega
      exact Subtype.mk_le_mk.mpr hsub
    have he₀_val : (R_t.edgeLabel.symm ℓ₀).1 = s(φ₀.symm w₀, φ₀.symm v) := by
      change Sym2.map φ₀.symm
        (SimpleGraph.treeEdgeEquivNeRoot t.2 r₁ ((subOneEquiv hn).symm ℓ₀)).1 = _
      dsimp only [ℓ₀]; rw [Equiv.symm_apply_apply, SimpleGraph.treeEdgeEquivNeRoot_apply_coe,
        t.2.isAncestor_treeParent_of_isChild hcw₀, Sym2.map_mk]
    have hswap_v : edgeSwap (R_t.edgeLabel.symm ℓ₀).1 (φ₀.symm v) = φ₀.symm w₀ := by
      rw [he₀_val, edgeSwap_mk, Equiv.swap_apply_right]
    have hpar_w₀ : t.2.treeParent r₁ w₀ ≤ w₀ := by
      rw [t.2.isAncestor_treeParent_of_isChild hcw₀]; exact hw₀.2.le
    have ih := cayley_nextEdgePathAux_vs_greedyPathList hn t w₀ hpar_w₀
    dsimp only at ih
    have hcons' : greedyPathList t v = w₀ :: greedyPathList t w₀ := greedyPathList_of_nonempty hN
    have hℓ₀_val : ℓ₀.1 = w₀.1 - 1 := rfl
    rw [nextEdgePathAux_of_nonempty hS]; dsimp only
    rw [hmin_eq, List.length_cons, List.foldl_cons, hswap_v, hℓ₀_val, ih.1, ih.2, hcons',
      List.length_cons]
    refine ⟨rfl, ?_⟩
    by_cases hw_nil : greedyPathList t w₀ = []
    · simp only [hw_nil, ↓reduceDIte]; rfl
    · simp only [hw_nil, ↓reduceDIte]; exact congrArg φ₀.symm (List.getLast_cons hw_nil).symm
  · have hnotS : ¬ (incidentLargerLabels R_t (v.1 - 1) (φ₀.symm v)).Nonempty :=
      fun ⟨ℓ, hℓ⟩ ↦ hN ⟨_, (hmem_iff ℓ).mp hℓ⟩
    rw [nextEdgePathAux_of_not_nonempty hnotS, greedyPathList_of_not_nonempty hN]; simp
termination_by (Finset.univ.filter fun u : vertexSet n ↦ v < u).card
decreasing_by
  have hw₀ : (largerNeighbors t v).min' hN ∈ largerNeighbors t v := Finset.min'_mem _ hN
  have hvw₀ : v < (largerNeighbors t v).min' hN := (mem_largerNeighbors.mp hw₀).2
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans hvw₀ (Finset.mem_filter.mp hu).2⟩) |>.mpr
    ⟨(largerNeighbors t v).min' hN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₀⟩,
      fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

private lemma statT_eq_treeDeg_findFull_cayley {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n)
    (k : vertexSet n) :
    let t := factorizationToCayleyEquiv hn f
    let R_t := cayleyToEdgeLabeledRep hn t
    let φ₀ := (finOrderIsoVertexSet n).toEquiv
    statT f k.1 = treeDeg t (φ₀ (repVertexEquiv (by omega) R_t k)).1 := by
  intro t R_t φ₀
  have hrel : cayleyToEdgeLabeled hn t = eraseVertexLabels hn f := by
    rw [← cayleyToEdgeLabeledEquiv_apply, ← eraseVertexLabelsEquiv_apply]
    dsimp only [t, factorizationToCayleyEquiv]; simp
  have hfind : findFullRep hn R_t = labeledTreeOfFactorization hn f := by
    rw [← findFull_mk hn R_t, ← findFull_eraseVertexLabels hn f]
    exact congrArg (findFull hn) hrel
  rw [statT_eq_ncard_neighborSet hn f k, ← hfind]
  let χ : vertexSet n ≃ vertexSet n := (repVertexEquiv (by omega) R_t).trans φ₀
  have hadj : ∀ x y : vertexSet n, t.1.Adj (χ x) (χ y) ↔ (findFullRep hn R_t).graph.Adj x y :=
    fun _ _ ↦ Iff.rfl
  rw [treeDeg_coe]
  have himg : t.1.neighborSet (χ k) = χ '' (findFullRep hn R_t).graph.neighborSet k := by
    ext b; refine ⟨fun hb ↦ ⟨χ.symm b, ?_, χ.apply_symm_apply b⟩,
      fun ⟨x, hx, hxb⟩ ↦ hxb ▸ (hadj k x).mpr hx⟩
    exact (hadj k (χ.symm b)).mp (by rw [χ.apply_symm_apply]; exact hb)
  change ((findFullRep hn R_t).graph.neighborSet k).ncard = (t.1.neighborSet (χ k)).ncard
  rw [himg, Set.ncard_image_of_injective _ χ.injective]

/-- **First-degree transfer (`\mathbb{T}_1 = \deg_1`)**: under `t = factorizationToCayleyEquiv hn f`
(`2 ≤ n`), the transposition count of `1` in `f` equals the degree of vertex `1` in `t`. -/
theorem statT_one_eq_treeDeg {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    statT f 1 = treeDeg (factorizationToCayleyEquiv hn f) 1 := by
  let v₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  have h := statT_eq_treeDeg_findFull_cayley hn f v₁; dsimp only at h
  rw [repVertexEquiv_apply, show v₁.1 - 1 = 0 by rfl, Function.iterate_zero, id_eq] at h
  change statT f 1 = treeDeg (factorizationToCayleyEquiv hn f)
    ((finOrderIsoVertexSet n).toEquiv ((finOrderIsoVertexSet n).toEquiv.symm v₁)).1 at h
  rw [Equiv.apply_symm_apply] at h; exact h

/-- **Second-degree transfer (`\mathbb{T}_2 = \deg'_2`)**: under
`t = factorizationToCayleyEquiv hn f` (`2 ≤ n`), the transposition count of `2` in `f` equals
`degPrimeTwo t` (the degree of the terminal vertex of `L_1(t)`). -/
theorem statT_two_eq_degPrimeTwo {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    statT f 2 = degPrimeTwo (factorizationToCayleyEquiv hn f) := by
  let t := factorizationToCayleyEquiv hn f
  let r₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  let v₂ : vertexSet n := ⟨2, two_mem_vertexSet hn⟩; let φ₀ := (finOrderIsoVertexSet n).toEquiv
  have h := statT_eq_treeDeg_findFull_cayley hn f v₂; dsimp only at h
  rw [repVertexEquiv_apply, show v₂.1 - 1 = 1 by rfl, Function.iterate_one] at h
  have hpath := (cayley_nextEdgePathAux_vs_greedyPathList hn t r₁
    (by rw [t.2.treeParent_root])).2
  have hroot : (cayleyToEdgeLabeledRep hn t).root = φ₀.symm r₁ := rfl
  rw [show r₁.1 - 1 = 0 by rfl, ← nextEdgePath_def, ← hroot, ← nextStepVertex_def,
    dite_eq_right (greedyPathList_one_ne_nil hn t)] at hpath
  change statT f 2 = treeDeg t (φ₀ (nextStepVertex (cayleyToEdgeLabeledRep hn t)
    (cayleyToEdgeLabeledRep hn t).root)).1 at h
  rw [hpath, Equiv.apply_symm_apply, ← lastGreedyVertex_def, ← degPrimeTwo_of_two_le hn t] at h
  · exact h
  · exact hn

/-- **Trajectory-move transfer (`\mathbb{M}_1 = |L_1|`)**: under
`t = factorizationToCayleyEquiv hn f` (`2 ≤ n`), the number of transpositions moving `1`'s
trajectory in `f` equals `(greedyPath t 1).card`. -/
theorem statM_one_eq_card_greedyPath {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    statM f 1 = (greedyPath (factorizationToCayleyEquiv hn f) 1).card := by
  let t := factorizationToCayleyEquiv hn f
  let r₁ : vertexSet n := ⟨1, one_mem_vertexSet (by omega)⟩
  let φ₀ := (finOrderIsoVertexSet n).toEquiv
  let R_f := eraseVertexLabelsRep hn f; let R_t := cayleyToEdgeLabeledRep hn t
  rw [statM_of_mem f r₁.2]
  have hpref : ∀ j : Fin (n - 1 + 1),
      prefixProd (repTranspositions R_f) j R_f.root =
        φ₀.symm (prefixProd f.transpositions j r₁) := fun j ↦ by
    have hfn : repTranspositions R_f = fun i ↦ φ₀.symm.permCongr (f.transpositions i) :=
      funext (repTranspositions_eraseVertexLabelsRep hn f)
    rw [hfn, prefixProd_permCongr]; rfl
  have hcard_Rf : (Finset.univ.filter fun i : Fin (n - 1) ↦
        prefixProd f.transpositions i.castSucc r₁ ≠
          prefixProd f.transpositions i.succ r₁).card =
      (nextEdgePath R_f R_f.root).length := by
    rw [← card_move_repTranspositions_eq_length_nextEdgePath R_f R_f.root]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpref]
    exact φ₀.symm.injective.ne_iff.symm
  have hrel : ⟦R_t⟧ = (⟦R_f⟧ : RootedEdgeLabeledTree n) := by
    change cayleyToEdgeLabeled hn t = eraseVertexLabels hn f
    rw [← cayleyToEdgeLabeledEquiv_apply, ← eraseVertexLabelsEquiv_apply]
    dsimp only [t, factorizationToCayleyEquiv]; simp
  obtain ⟨φ, hr, hL⟩ := Quotient.exact hrel
  have hlen_iso : (nextEdgePath R_f R_f.root).length = (nextEdgePath R_t R_t.root).length := by
    rw [← hr, nextEdgePath_iso φ hL, List.length_map]
  have hlen_cayley := (cayley_nextEdgePathAux_vs_greedyPathList hn t r₁
    (by rw [t.2.treeParent_root])).1
  have hroot : R_t.root = φ₀.symm r₁ := rfl
  rw [show r₁.1 - 1 = 0 by rfl, ← hroot, ← nextEdgePath_def] at hlen_cayley
  rw [hcard_Rf, hlen_iso, hlen_cayley, ← card_greedyPath_coe t r₁]

/-- **Cayley-tree reformulation of `G_n` (polynomial form)**: for `2 ≤ n`, the minimal-factorization
generating polynomial `genG n` coincides with `treeGenG n`. -/
theorem genG_eq_treeGenG {n : ℕ} (hn : 2 ≤ n) : genG n = treeGenG n := by
  rw [genG_def, treeGenG_def]
  exact Fintype.sum_equiv (factorizationToCayleyEquiv hn) _ _ fun f ↦ by
    rw [statT_one_eq_treeDeg hn f, statT_two_eq_degPrimeTwo hn f, statM_one_eq_card_greedyPath hn f]

/-- **Cayley-tree reformulation of `G_n` (evaluated form)**: for `2 ≤ n` and `x, y, z` in any
commutative ring `R`, `evalGenG n x y z = evalTreeGenG n x y z`. -/
theorem evalGenG_eq_evalTreeGenG {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (x y z : R) :
    evalGenG n x y z = evalTreeGenG n x y z := by
  rw [evalGenG_def, evalTreeGenG_def]
  exact Fintype.sum_equiv (factorizationToCayleyEquiv hn) _ _ fun f ↦ by
    rw [statT_one_eq_treeDeg hn f, statT_two_eq_degPrimeTwo hn f, statM_one_eq_card_greedyPath hn f]

end Papers.arxiv_2012_06358
