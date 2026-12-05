module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2011_09936.BoundaryToMCB

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The Reduced MCB Matrix `S_{n, c}` and Cyclotomic Singularity Criterion

Formalizes the second half of Section 3.2 (From `A` to MCB, lines 497–594) of Amir
Dahari and Nati Linial, *Hyperpaths* (`arXiv:2011.09936v1`):

1. **Orientation signs & signed boundary entries**:
   - `Papers.arxiv_2011_09936.pairOrientSign`,
     `Papers.arxiv_2011_09936.tripleOrientSign`,
     `Papers.arxiv_2011_09936.orientedEdgeDot`, and
     `Papers.arxiv_2011_09936.boundaryCell_oriented_three` translate between the canonical
     `<`-sorted simplicial boundary operator and the paper's multiplicative edge/face orientations
     `(1, x)` and `(1, y, z)` (Equations (3.9), (3.10), (3.12), and (3.13)).
2. **Elimination of the antipodal block and definition of `S_{n, c}`**:
   - Eliminating the `(n - 1) / 2` antipodal edges `{u, -u}` and antipodal `2`-faces
     `{u, -u, 0}` via triangular block Gaussian elimination reduces `nonStarBoundaryMatrix n c`
     to the `((n - 3) / 2) * (n - 1) × ((n - 3) / 2) * (n - 1)` matrix `reducedSMatrix`
     (Equation (3.11)), yielding
     `Papers.arxiv_2011_09936.isHypertree_two_iff_isUnit_reducedSMatrix` and
     `Papers.arxiv_2011_09936.isHyperpath_two_iff_isUnit_reducedSMatrix`.
3. **`MCB_{n - 1, (n - 3) / 2}(ℚ)` structure and cyclotomic reduction**:
   - Proves `Papers.arxiv_2011_09936.isCirculantBlock_reducedSMatrix` (the blocks `B_{[x, y]}`
     are circulant, Claim 3.9), extracts the block coefficients
     `Papers.arxiv_2011_09936.reducedSBlockCoeff` and complex evaluation matrix
     `Papers.arxiv_2011_09936.reducedSEval`, and derives the cyclotomic criterion
     `Papers.arxiv_2011_09936.isHypertree_two_iff_forall_divisors_det_ne_zero` and its
     singularity corollary
     `Papers.arxiv_2011_09936.not_isHypertree_two_of_det_reducedSEval_eq_zero`.

## Main declarations

- `Papers.arxiv_2011_09936.pairOrientSign`,
  `Papers.arxiv_2011_09936.tripleOrientSign`,
  `Papers.arxiv_2011_09936.orientedEdgeDot`.
- `Papers.arxiv_2011_09936.reducedSMatrix`,
  `Papers.arxiv_2011_09936.isHypertree_two_iff_isUnit_reducedSMatrix`,
  `Papers.arxiv_2011_09936.isHyperpath_two_iff_isUnit_reducedSMatrix`.
- `Papers.arxiv_2011_09936.isCirculantBlock_reducedSMatrix`,
  `Papers.arxiv_2011_09936.reducedSBlockCoeff`,
  `Papers.arxiv_2011_09936.reducedSMatrix_eq_circulantBlock`,
  `Papers.arxiv_2011_09936.reducedSEval`,
  `Papers.arxiv_2011_09936.isHypertree_two_iff_forall_divisors_det_ne_zero`,
  `Papers.arxiv_2011_09936.isHyperpath_two_iff_forall_divisors_det_ne_zero`,
  `Papers.arxiv_2011_09936.not_isHypertree_two_of_det_reducedSEval_eq_zero`.

## Source correspondence

- `arXiv:2011.09936v1`, Section 3.2 (lines 497–594, Equations (3.9)–(3.13) and Claim 3.9):
  `reducedSMatrix`, `isHypertree_two_iff_isUnit_reducedSMatrix`,
  `isCirculantBlock_reducedSMatrix`, `reducedSBlockCoeff`, `reducedSEval`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Papers.arxiv_2011_09936 BigOperators Matrix

namespace Papers.arxiv_2011_09936

/-! ### 1. Orientation signs and signed inclusion formula -/

section OrientationSigns

/-- Orientation sign between the ordered pair `(u, v)` and the canonical `<`-sorted edge
`{u, v}`: `1` if `u < v` and `-1` otherwise. -/
def pairOrientSign {n : ℕ} [NeZero n] (u v : ZMod n) : ℚ :=
  if u < v then 1 else -1

theorem pairOrientSign_def {n : ℕ} [NeZero n] (u v : ZMod n) :
    pairOrientSign u v = if u < v then 1 else -1 := rfl

lemma isUnit_pairOrientSign {n : ℕ} [NeZero n] (u v : ZMod n) :
    IsUnit (pairOrientSign u v) := by
  rw [pairOrientSign_def]; split_ifs <;> norm_num

lemma pairOrientSign_sq {n : ℕ} [NeZero n] (u v : ZMod n) :
    pairOrientSign u v * pairOrientSign u v = 1 := by
  rw [pairOrientSign_def]; split_ifs <;> norm_num

lemma pairOrientSign_swap {n : ℕ} [NeZero n] {u v : ZMod n} (huv : u ≠ v) :
    pairOrientSign v u = -pairOrientSign u v := by
  rw [pairOrientSign_def, pairOrientSign_def]
  rcases lt_trichotomy u v with h | rfl | h
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h]
  · exact False.elim (huv rfl)
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), neg_neg]

/-- Orientation sign between the ordered triple `(a, b, d)` and the `<`-sorted `2`-simplex
`{a, b, d}`, given by the inversion parity of `(a, b, d)`. -/
def tripleOrientSign {n : ℕ} [NeZero n] (a b d : ZMod n) : ℚ :=
  pairOrientSign a b * pairOrientSign a d * pairOrientSign b d

theorem tripleOrientSign_def {n : ℕ} [NeZero n] (a b d : ZMod n) :
    tripleOrientSign a b d = pairOrientSign a b * pairOrientSign a d * pairOrientSign b d := rfl

lemma isUnit_tripleOrientSign {n : ℕ} [NeZero n] (a b d : ZMod n) :
    IsUnit (tripleOrientSign a b d) :=
  ((isUnit_pairOrientSign a b).mul (isUnit_pairOrientSign a d)).mul (isUnit_pairOrientSign b d)

lemma tripleOrientSign_swap12 {n : ℕ} [NeZero n] {a b d : ZMod n} (hab : a ≠ b) :
    tripleOrientSign b a d = -tripleOrientSign a b d := by
  rw [tripleOrientSign_def, tripleOrientSign_def, pairOrientSign_swap hab]
  ring

lemma tripleOrientSign_swap23 {n : ℕ} [NeZero n] {a b d : ZMod n} (hbd : b ≠ d) :
    tripleOrientSign a d b = -tripleOrientSign a b d := by
  rw [tripleOrientSign_def, tripleOrientSign_def, pairOrientSign_swap hbd]
  ring

/-- Signed incidence pairing `e_q[p]` between two oriented pairs `p = (u, v)` and `q = (a, b)`:
`1` if `p = q`, `-1` if `p = (b, a)`, and `0` otherwise. -/
def orientedEdgeDot {α : Type*} [DecidableEq α] (p q : α × α) : ℚ :=
  if p = q then 1 else if p = (q.2, q.1) then -1 else 0

theorem orientedEdgeDot_def {α : Type*} [DecidableEq α] (p q : α × α) :
    orientedEdgeDot p q = if p = q then 1 else if p = (q.2, q.1) then -1 else 0 := rfl

lemma orientedEdgeDot_swap {α : Type*} [DecidableEq α] {p q : α × α} (hq : q.1 ≠ q.2) :
    orientedEdgeDot p (q.2, q.1) = -orientedEdgeDot p q := by
  rw [orientedEdgeDot_def, orientedEdgeDot_def]
  have hne : q ≠ (q.2, q.1) := fun h ↦ hq (congrArg Prod.fst h)
  by_cases h1 : p = q
  · have h1' : p ≠ (q.2, q.1) := fun h ↦ hne (h1.symm.trans h)
    rw [ite_eq_left h1, ite_eq_right h1', ite_eq_left h1]
  · by_cases h2 : p = (q.2, q.1)
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; norm_num
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]; norm_num

lemma orientedEdgeDot_smul {n : ℕ} [Fact n.Prime] {w : ZMod n} (hw : w ≠ 0)
    (p q : ZMod n × ZMod n) :
    orientedEdgeDot (w * p.1, w * p.2) (w * q.1, w * q.2) = orientedEdgeDot p q := by
  classical
  have hinj : Function.Injective (fun x : ZMod n ↦ w * x) :=
    fun _ _ h ↦ mul_left_cancel₀ hw h
  have h1 : (w * p.1, w * p.2) = (w * q.1, w * q.2) ↔ p = q := by
    simp only [Prod.ext_iff, hinj.eq_iff]
  have h2 : (w * p.1, w * p.2) = (w * q.2, w * q.1) ↔ p = (q.2, q.1) := by
    simp only [Prod.ext_iff, hinj.eq_iff]
  rw [orientedEdgeDot_def, orientedEdgeDot_def]
  by_cases hpq : p = q
  · rw [ite_eq_left (h1.mpr hpq), ite_eq_left hpq]
  · rw [ite_eq_right (fun h ↦ hpq (h1.mp h)), ite_eq_right hpq]
    by_cases hswap : p = (q.2, q.1)
    · rw [ite_eq_left (h2.mpr hswap), ite_eq_left hswap]
    · rw [ite_eq_right (fun h ↦ hswap (h2.mp h)), ite_eq_right hswap]

private lemma vertexEmbedding_triple_eq {n : ℕ} [NeZero n]
    {K : AbstractSimplicialComplex (ZMod n)} (σ : K.RealizationCell 2)
    {a b d : ZMod n} (hab : a < b) (hbd : b < d) (hσ : σ.1.1 = {a, b, d}) :
    σ.vertexEmbedding 0 = a ∧ σ.vertexEmbedding 1 = b ∧ σ.vertexEmbedding 2 = d := by
  let g : Fin 3 → ZMod n := ![a, b, d]
  have hmono : StrictMono g :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> [exact hab; exact hbd]
  have hfg : ∀ i : Fin 3, ∃ j : Fin 3, σ.vertexEmbedding i = g j := fun i ↦ by
    have hmem : σ.vertexEmbedding i ∈ ({a, b, d} : Finset (ZMod n)) := by
      rw [← hσ]; exact σ.vertexEmbedding_mem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
  let eFun : Fin 3 → Fin 3 := fun i ↦ (hfg i).choose
  have he : ∀ i : Fin 3, g (eFun i) = σ.vertexEmbedding i := fun i ↦ (hfg i).choose_spec.symm
  have hem : StrictMono eFun := fun i j hij ↦ by
    by_contra hnot
    have hgle : g (eFun j) ≤ g (eFun i) := hmono.monotone (le_of_not_gt hnot)
    rw [he, he] at hgle
    exact not_lt_of_ge hgle (σ.strictMono_vertexEmbedding hij)
  have hall : ∀ i : Fin 3, σ.vertexEmbedding i = g i := fun i ↦ by
    rw [← he i, hem.eq_id, id]
  exact ⟨hall 0, hall 1, hall 2⟩

private lemma boundaryCell_sorted_three_eq {n : ℕ} [NeZero n]
    {K : AbstractSimplicialComplex (ZMod n)} (σ : K.RealizationCell 2) (τ : K.RealizationCell 1)
    {a b d : ZMod n} (hab : a < b) (hbd : b < d) (hσ : σ.1.1 = {a, b, d})
    {u v : ZMod n} (huv : u < v) (hτ : τ.1.1 = {u, v}) :
    TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ τ =
      (if (u, v) = (b, d) then 1 else 0) - (if (u, v) = (a, d) then 1 else 0) +
        (if (u, v) = (a, b) then 1 else 0) := by
  have had : a < d := lt_trans hab hbd
  obtain ⟨hv0, hv1, hv2⟩ := vertexEmbedding_triple_eq σ hab hbd hσ
  have herase_iff : ∀ j : Fin 3, ∀ w : ZMod n,
      w ∈ (σ.face j).1.1 ↔ w ∈ σ.1.1 ∧ w ≠ σ.vertexEmbedding j := fun j w ↦
    (iff_of_eq (congrArg (fun s : Finset (ZMod n) ↦ w ∈ s)
      (AbstractSimplicialComplex.RealizationCell.face_val σ j))).trans
      (by rw [@Finset.mem_erase (ZMod n) LinearOrder.toDecidableEq, and_comm])
  have hf0 : (σ.face 0).1.1 = {b, d} := by
    rw [Finset.ext_iff]; intro w; rw [herase_iff 0 w, hσ, hv0]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hw⟩; exacts [False.elim (hw rfl), Or.inl rfl, Or.inr rfl],
      by
        rintro (rfl | rfl)
        exacts [⟨Or.inr (Or.inl rfl), hab.ne'⟩, ⟨Or.inr (Or.inr rfl), had.ne'⟩]⟩
  have hf1 : (σ.face 1).1.1 = {a, d} := by
    rw [Finset.ext_iff]; intro w; rw [herase_iff 1 w, hσ, hv1]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hw⟩; exacts [Or.inl rfl, False.elim (hw rfl), Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨Or.inl rfl, hab.ne⟩, ⟨Or.inr (Or.inr rfl), hbd.ne'⟩]⟩
  have hf2 : (σ.face 2).1.1 = {a, b} := by
    rw [Finset.ext_iff]; intro w; rw [herase_iff 2 w, hσ, hv2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hw⟩; exacts [Or.inl rfl, Or.inr rfl, False.elim (hw rfl)],
      by rintro (rfl | rfl); exacts [⟨Or.inl rfl, had.ne⟩, ⟨Or.inr (Or.inl rfl), hbd.ne⟩]⟩
  have hpair_iff : ∀ p q : ZMod n, p < q →
      (({u, v} : Finset (ZMod n)) = {p, q} ↔ (u, v) = (p, q)) := fun p q hpq ↦ by
    constructor
    · intro h
      have hu : u ∈ ({p, q} : Finset (ZMod n)) := h ▸ by simp
      have hv : v ∈ ({p, q} : Finset (ZMod n)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact False.elim (huv.ne rfl)
      · rfl
      · exact False.elim (lt_asymm huv hpq)
      · exact False.elim (huv.ne rfl)
    · intro h; rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
  have hfeq0 : σ.face 0 = τ ↔ (u, v) = (b, d) := by
    rw [← hpair_iff b d hbd, ← hτ, ← hf0]
    exact ⟨fun h ↦ (congrArg (fun c' ↦ c'.1.1) h).symm,
      fun h ↦ AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  have hfeq1 : σ.face 1 = τ ↔ (u, v) = (a, d) := by
    rw [← hpair_iff a d had, ← hτ, ← hf1]
    exact ⟨fun h ↦ (congrArg (fun c' ↦ c'.1.1) h).symm,
      fun h ↦ AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  have hfeq2 : σ.face 2 = τ ↔ (u, v) = (a, b) := by
    rw [← hpair_iff a b hab, ← hτ, ← hf2]
    exact ⟨fun h ↦ (congrArg (fun c' ↦ c'.1.1) h).symm,
      fun h ↦ AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_def, Finsupp.finsetSum_apply, Fin.sum_univ_three]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one, Fin.val_two, hfeq0, hfeq1, hfeq2]
  norm_num only
  ring

private lemma boundaryCell_oriented_three_ordered {n : ℕ} [NeZero n]
    {K : AbstractSimplicialComplex (ZMod n)} (σ : K.RealizationCell 2) (τ : K.RealizationCell 1)
    {a b d : ZMod n} (hab : a < b) (hbd : b < d) (hσ : σ.1.1 = {a, b, d})
    {u v : ZMod n} (huv : u ≠ v) (hτ : τ.1.1 = {u, v}) :
    pairOrientSign u v * tripleOrientSign a b d *
        TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ τ =
      orientedEdgeDot (u, v) (a, b) - orientedEdgeDot (u, v) (a, d) +
        orientedEdgeDot (u, v) (b, d) := by
  have had : a < d := lt_trans hab hbd
  have htri : tripleOrientSign a b d = 1 := by
    rw [tripleOrientSign_def, pairOrientSign_def, pairOrientSign_def, pairOrientSign_def,
      ite_eq_left hab, ite_eq_left had, ite_eq_left hbd]; norm_num
  rw [htri, mul_one]
  rcases lt_or_gt_of_ne huv with huv_lt | hvu_lt
  · have hpos : pairOrientSign u v = 1 := by rw [pairOrientSign_def, ite_eq_left huv_lt]
    rw [hpos, one_mul, boundaryCell_sorted_three_eq σ τ hab hbd hσ huv_lt hτ]
    have hdot : ∀ p q : ZMod n, p < q →
        orientedEdgeDot (u, v) (p, q) = if (u, v) = (p, q) then 1 else 0 := fun p q hpq ↦ by
      rw [orientedEdgeDot_def]
      by_cases h1 : (u, v) = (p, q)
      · rw [ite_eq_left h1, ite_eq_left h1]
      · have hne_sw : (u, v) ≠ (q, p) := fun h ↦ by
          have hu : u = q := congrArg Prod.fst h
          have hv : v = p := congrArg Prod.snd h
          rw [hu, hv] at huv_lt; exact lt_asymm huv_lt hpq
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right hne_sw]
    rw [hdot a b hab, hdot a d had, hdot b d hbd]; ring
  · have hneg : pairOrientSign u v = -1 := by
      rw [pairOrientSign_def, ite_eq_right (not_lt_of_gt hvu_lt)]
    have hτ' : τ.1.1 = {v, u} := by rw [hτ]; ext w; simp [or_comm]
    rw [hneg, boundaryCell_sorted_three_eq σ τ hab hbd hσ hvu_lt hτ']
    have hdot : ∀ p q : ZMod n, p < q →
        orientedEdgeDot (u, v) (p, q) = -(if (v, u) = (p, q) then 1 else 0) := fun p q hpq ↦ by
      rw [orientedEdgeDot_def]
      have hne1 : (u, v) ≠ (p, q) := fun h ↦ by
        have hu : u = p := congrArg Prod.fst h
        have hv : v = q := congrArg Prod.snd h
        rw [hu, hv] at hvu_lt; exact lt_asymm hvu_lt hpq
      have hiff : (u, v) = (q, p) ↔ (v, u) = (p, q) := by
        simp only [Prod.ext_iff]; tauto
      rw [ite_eq_right hne1]
      by_cases h2 : (v, u) = (p, q)
      · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (fun h ↦ h2 (hiff.mp h)), ite_eq_right h2, neg_zero]
    rw [hdot a b hab, hdot a d had, hdot b d hbd]; ring

private lemma orientedBoundary_swap12 {α : Type*} [DecidableEq α] (p : α × α)
    {a b d : α} (hab : a ≠ b) :
    orientedEdgeDot p (b, a) - orientedEdgeDot p (b, d) + orientedEdgeDot p (a, d) =
      -(orientedEdgeDot p (a, b) - orientedEdgeDot p (a, d) + orientedEdgeDot p (b, d)) := by
  rw [orientedEdgeDot_swap (p := p) (q := (a, b)) hab]; ring

private lemma orientedBoundary_swap23 {α : Type*} [DecidableEq α] (p : α × α)
    {a b d : α} (hbd : b ≠ d) :
    orientedEdgeDot p (a, d) - orientedEdgeDot p (a, b) + orientedEdgeDot p (d, b) =
      -(orientedEdgeDot p (a, b) - orientedEdgeDot p (a, d) + orientedEdgeDot p (b, d)) := by
  rw [orientedEdgeDot_swap (p := p) (q := (b, d)) hbd]; ring

private lemma set_three_swap12 {α : Type*} [DecidableEq α] (a b d : α) :
    ({b, a, d} : Finset α) = {a, b, d} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set_three_swap23 {α : Type*} [DecidableEq α] (a b d : α) :
    ({a, d, b} : Finset α) = {a, b, d} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Signed boundary incidence formula for an arbitrary oriented `2`-face `(a, b, d)` and an
arbitrary oriented edge `(u, v)` (Equations (3.12) and (3.13)). -/
theorem boundaryCell_oriented_three {n : ℕ} [NeZero n]
    {K : AbstractSimplicialComplex (ZMod n)} (σ : K.RealizationCell 2) (τ : K.RealizationCell 1)
    {a b d : ZMod n} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hσ : σ.1.1 = {a, b, d})
    {u v : ZMod n} (huv : u ≠ v) (hτ : τ.1.1 = {u, v}) :
    pairOrientSign u v * tripleOrientSign a b d *
        TauCeti.OrderedSimplicialChain.boundaryCell ℚ σ τ =
      orientedEdgeDot (u, v) (a, b) - orientedEdgeDot (u, v) (a, d) +
        orientedEdgeDot (u, v) (b, d) := by
  rcases lt_trichotomy a b with h_ab | rfl | h_ba
  · rcases lt_trichotomy b d with h_bd | rfl | h_db
    · exact boundaryCell_oriented_three_ordered σ τ h_ab h_bd hσ huv hτ
    · exact False.elim (hbd rfl)
    · rcases lt_trichotomy a d with h_ad | rfl | h_da
      · have hσ' : σ.1.1 = {a, d, b} := hσ.trans (set_three_swap23 a b d).symm
        have h := boundaryCell_oriented_three_ordered σ τ h_ad h_db hσ' huv hτ
        rw [tripleOrientSign_swap23 hbd, mul_neg, neg_mul,
          orientedBoundary_swap23 (u, v) hbd] at h
        exact neg_inj.mp h
      · exact False.elim (had rfl)
      · have hσ' : σ.1.1 = {d, a, b} := hσ.trans (by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        have h := boundaryCell_oriented_three_ordered σ τ h_da h_ab hσ' huv hτ
        have hs : tripleOrientSign d a b = tripleOrientSign a b d := by
          rw [tripleOrientSign_def, tripleOrientSign_def, pairOrientSign_swap had.symm,
            pairOrientSign_swap hbd.symm]; ring
        rw [hs, orientedEdgeDot_swap (p := (u, v)) (q := (a, d)) had,
          orientedEdgeDot_swap (p := (u, v)) (q := (b, d)) hbd] at h
        linarith
  · exact False.elim (hab rfl)
  · rcases lt_trichotomy a d with h_ad | rfl | h_da
    · have hσ' : σ.1.1 = {b, a, d} := hσ.trans (set_three_swap12 a b d).symm
      have h := boundaryCell_oriented_three_ordered σ τ h_ba h_ad hσ' huv hτ
      rw [tripleOrientSign_swap12 hab, mul_neg, neg_mul,
        orientedBoundary_swap12 (u, v) hab] at h
      exact neg_inj.mp h
    · exact False.elim (had rfl)
    · rcases lt_trichotomy b d with h_bd | rfl | h_db
      · have hσ' : σ.1.1 = {b, d, a} := hσ.trans (by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        have h := boundaryCell_oriented_three_ordered σ τ h_bd h_da hσ' huv hτ
        have hs : tripleOrientSign b d a = tripleOrientSign a b d := by
          rw [tripleOrientSign_swap23 had, tripleOrientSign_swap12 hab, neg_neg]
        rw [hs, orientedBoundary_swap23 (u, v) had, orientedBoundary_swap12 (u, v) hab,
          neg_neg] at h
        exact h
      · exact False.elim (hbd rfl)
      · have hσ' : σ.1.1 = {d, b, a} := hσ.trans (by
          ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
        have h := boundaryCell_oriented_three_ordered σ τ h_db h_ba hσ' huv hτ
        have hs : tripleOrientSign d b a = -tripleOrientSign a b d := by
          rw [tripleOrientSign_def, tripleOrientSign_def, pairOrientSign_swap hbd.symm,
            pairOrientSign_swap had.symm, pairOrientSign_swap hab.symm]; ring
        rw [hs, mul_neg, neg_mul,
          orientedEdgeDot_swap (p := (u, v)) (q := (b, d)) hbd,
          orientedEdgeDot_swap (p := (u, v)) (q := (a, d)) had,
          orientedEdgeDot_swap (p := (u, v)) (q := (a, b)) hab] at h
        linarith

end OrientationSigns

/-! ### 2. The reduced MCB matrix `S_{n, c}` (Equation (3.11)) and Gaussian elimination -/

section ReducedSMatrixDef

/-- The `(t * (n - 1)) × (t * (n - 1))` reduced matrix `S_{n, c}` (Equation (3.11)), with
`t = (n - 3) / 2` row/column blocks of size `r = n - 1` indexed by regular orbits of
non-star edges and `2`-faces. -/
noncomputable def reducedSMatrix {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    Matrix (Fin ((n - 3) / 2) × Fin (n - 1)) (Fin ((n - 3) / 2) × Fin (n - 1)) ℚ :=
  Matrix.of fun ⟨α, i⟩ ⟨β, j⟩ ↦
    let u := ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n)
    let x := (rowLeader lam α : ZMod n)
    let v := ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n)
    let y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
    let z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
    orientedEdgeDot (u, u * x) (v, v * y) -
      orientedEdgeDot (u, u * x) (v, v * z) +
      orientedEdgeDot (u, u * x) (v * y, v * z)

theorem reducedSMatrix_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam =
      Matrix.of fun ⟨α, i⟩ ⟨β, j⟩ ↦
        let u := ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n)
        let x := (rowLeader lam α : ZMod n)
        let v := ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n)
        let y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
        let z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
        orientedEdgeDot (u, u * x) (v, v * y) -
          orientedEdgeDot (u, u * x) (v, v * z) +
          orientedEdgeDot (u, u * x) (v * y, v * z) := rfl

@[simp, grind =]
theorem reducedSMatrix_apply {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α : Fin ((n - 3) / 2)) (i : Fin (n - 1)) (β : Fin ((n - 3) / 2)) (j : Fin (n - 1)) :
    reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam (α, i) (β, j) =
      let u := ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n)
      let x := (rowLeader lam α : ZMod n)
      let v := ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n)
      let y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      let z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      orientedEdgeDot (u, u * x) (v, v * y) -
        orientedEdgeDot (u, u * x) (v, v * z) +
        orientedEdgeDot (u, u * x) (v * y, v * z) := rfl

private lemma nonStarBoundary_antipodal_entry {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (r : Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1))) (γ : Fin ((n - 1) / 2)) :
    nonStarBoundaryMatrix n c (nonStarEdgeEquiv hn5 c hlam r)
        (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inl γ)) =
      match r with
      | Sum.inl α => if α = γ then 1 else 0
      | Sum.inr _ => 0 := by
  let τ := nonStarEdgeEquiv hn5 c hlam r
  let σ := twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inl γ)
  let u := unitHalfPow lam γ
  have hne : (u : ZMod n) ≠ -(u : ZMod n) := fun h ↦
    u.ne_zero ((mul_eq_zero.mp
      (by linear_combination h : (2 : ZMod n) * (u : ZMod n) = 0)).resolve_left
      (two_zmod_ne_zero hn5))
  have hσ_val : σ.1.1 = {0, min (u : ZMod n) (-(u : ZMod n)),
      max (u : ZMod n) (-(u : ZMod n))} := by
    change (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inl γ)).1.1 = _
    rw [twoFaceOrbitEquiv_inl_val]
    ext w
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h0_lt_min : (0 : ZMod n) < min (u : ZMod n) (-(u : ZMod n)) := by
    have h0le : (0 : ZMod n) ≤ min (u : ZMod n) (-(u : ZMod n)) := by
      rw [zmod_le_iff_val_le, ZMod.val_zero]; exact Nat.zero_le _
    refine lt_of_le_of_ne h0le (fun h0 ↦ ?_)
    rcases min_choice (u : ZMod n) (-(u : ZMod n)) with hm | hm
    · exact u.ne_zero (hm ▸ h0.symm)
    · exact (neg_ne_zero.mpr u.ne_zero) (hm ▸ h0.symm)
  have hmin_lt_max : min (u : ZMod n) (-(u : ZMod n)) < max (u : ZMod n) (-(u : ZMod n)) :=
    lt_of_le_of_ne min_le_max (fun h ↦ hne (by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rwa [min_eq_left hlt.le, max_eq_right hlt.le] at h
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at h; exact h.symm))
  have hface0 : (σ.face 0).1.1 = {(u : ZMod n), -(u : ZMod n)} := by
    obtain ⟨hv0, _, _⟩ := vertexEmbedding_triple_eq σ h0_lt_min hmin_lt_max hσ_val
    rw [AbstractSimplicialComplex.RealizationCell.face_val, hv0, twoFaceOrbitEquiv_inl_val]
    ext w
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by
        rintro ⟨hne0, rfl | rfl | rfl⟩
        exacts [Or.inl rfl, Or.inr rfl, False.elim (hne0 rfl)],
      by
        rintro (rfl | rfl)
        exacts [⟨(lam ^ (γ : ℕ)).ne_zero, Or.inl rfl⟩,
          ⟨neg_ne_zero.mpr (lam ^ (γ : ℕ)).ne_zero, Or.inr (Or.inl rfl)⟩]⟩
  have hτ_eq_iff : τ.1 = σ.face 0 ↔ r = Sum.inl γ := by
    constructor
    · intro h
      have hs : τ.1.1.1 = {(u : ZMod n), -(u : ZMod n)} :=
        (congrArg (fun x : (hyperpathComplex 2 n c).RealizationCell 1 ↦
          x.1.1) h).trans hface0
      have hτ_anti : τ = nonStarEdgeEquiv hn5 c hlam (Sum.inl γ) := by
        apply Subtype.ext
        apply AbstractSimplicialComplex.RealizationCell.ext
        rw [nonStarEdgeEquiv_inl_val]
        exact hs
      exact (nonStarEdgeEquiv hn5 c hlam).injective hτ_anti
    · rintro rfl
      apply AbstractSimplicialComplex.RealizationCell.ext
      rw [hface0]
      exact nonStarEdgeEquiv_inl_val hn5 c hlam γ
  rw [nonStarBoundaryMatrix_apply, boundaryOperatorMatrix_apply]
  by_cases hsub : τ.1.1.1 ⊆ σ.1.1
  · have hmem0 : τ.1.1.1 ⊆ {(u : ZMod n), -(u : ZMod n)} := fun w hw ↦ by
      have hwσ := hsub hw
      rw [twoFaceOrbitEquiv_inl_val] at hwσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwσ
      rcases hwσ with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim (τ.2 hw)
    have hcard_le : ({(u : ZMod n), -(u : ZMod n)} : Finset (ZMod n)).card ≤ τ.1.1.1.card := by
      rw [Finset.card_pair hne, τ.1.2]
    have hτ_eq0 : τ.1 = σ.face 0 :=
      AbstractSimplicialComplex.RealizationCell.ext
        ((Finset.eq_of_subset_of_card_le hmem0 hcard_le).trans hface0.symm)
    have hr_inl : r = Sum.inl γ := hτ_eq_iff.mp hτ_eq0
    subst hr_inl
    rw [hτ_eq0, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Fin.val_zero, pow_zero]
    simp
  · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ _ _ hsub]
    have hne_r : r ≠ Sum.inl γ := fun h ↦ hsub (by
      have h0 : τ.1 = σ.face 0 := hτ_eq_iff.mpr h
      rw [h0]
      exact σ.face_val_subset 0)
    cases r with
    | inl α =>
      have hne_αγ : α ≠ γ := fun h ↦ hne_r (congrArg Sum.inl h)
      simp [hne_αγ]
    | inr _ => rfl

/-- Eliminating the antipodal rows and columns transforms `nonStarBoundaryMatrix n c` into a block
upper-triangular matrix with `1` on the top-left `(n - 1)/2 × (n - 1)/2` block and `reducedSMatrix`
on the bottom-right `(t * (n - 1)) × (t * (n - 1))` block. -/
theorem nonStarBoundaryMatrix_eq_fromBlocks_reducedSMatrix {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    let rowSign : Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1)) → ℚ :=
      Sum.elim (fun _ ↦ 1) (fun ⟨α, i⟩ ↦
        pairOrientSign ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n)
          (((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) * (rowLeader lam α : ZMod n)))
    let colSign : Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1)) → ℚ :=
      Sum.elim (fun _ ↦ 1) (fun ⟨β, j⟩ ↦
        tripleOrientSign ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n)
          (((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n) * colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β)
          (((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n) * colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β))
    ∃ B₁₂ : Matrix (Fin ((n - 1) / 2)) (Fin ((n - 3) / 2) × Fin (n - 1)) ℚ,
      (∀ r, IsUnit (rowSign r)) ∧ (∀ s, IsUnit (colSign s)) ∧
      Matrix.diagonal rowSign *
          ((nonStarBoundaryMatrix n c).reindex
            (nonStarEdgeEquiv hn5 c hlam).symm
            (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam).symm) *
          Matrix.diagonal colSign =
        Matrix.fromBlocks 1 B₁₂ 0 (reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam) := by
  intro rowSign colSign
  let M := Matrix.diagonal rowSign *
    ((nonStarBoundaryMatrix n c).reindex
      (nonStarEdgeEquiv hn5 c hlam).symm
      (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam).symm) *
    Matrix.diagonal colSign
  refine ⟨Matrix.of (fun α p ↦ M (Sum.inl α) (Sum.inr p)), ?_, ?_, ?_⟩
  · rintro (α | ⟨α, i⟩)
    · simp [rowSign]
    · exact isUnit_pairOrientSign _ _
  · rintro (γ | ⟨β, j⟩)
    · simp [colSign]
    · exact isUnit_tripleOrientSign _ _ _
  · ext r s
    rcases r with α | ⟨α, i⟩ <;> rcases s with γ | ⟨β, j⟩
    · simp only [M, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
        rowSign, colSign, Sum.elim_inl, one_mul, mul_one]
      exact nonStarBoundary_antipodal_entry hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inl α) γ
    · rfl
    · simp only [M, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        colSign, Sum.elim_inl, mul_one]
      rw [nonStarBoundary_antipodal_entry hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inr (α, i)) γ,
        mul_zero]
    · simp only [M, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂,
        reducedSMatrix_apply, rowSign, colSign, Sum.elim_inr]
      rw [nonStarBoundaryMatrix_apply, boundaryOperatorMatrix_apply]
      set u := (lam ^ (i : ℕ) : (ZMod n)ˣ)
      set x := rowLeader lam α
      set v := (lam ^ (j : ℕ) : (ZMod n)ˣ)
      set y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      set z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      have htr := colLeader_triple_ne hn5 hc0 hc_neg1 hc_neg2 hlam β
      have hab : (v : ZMod n) ≠ (v : ZMod n) * y :=
        fun h ↦ htr.1 (v.mul_right_inj.mp (by simpa using h))
      have had : (v : ZMod n) ≠ (v : ZMod n) * z :=
        fun h ↦ htr.2.1 (v.mul_right_inj.mp (by simpa using h))
      have hbd : (v : ZMod n) * y ≠ (v : ZMod n) * z :=
        fun h ↦ htr.2.2 (v.mul_right_inj.mp h)
      have huv : (u : ZMod n) ≠ (u : ZMod n) * (x : ZMod n) := fun h ↦
        rowLeader_ne_one hlam α (Units.ext (u.mul_right_inj.mp (by simpa using h)).symm)
      have hσ : (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inr (β, j))).1.1 =
          {(v : ZMod n), (v : ZMod n) * y, (v : ZMod n) * z} :=
        twoFaceOrbitEquiv_inr_val hn5 hc0 hc1 hc_neg1 hc_neg2 hlam β j
      have hτ : (nonStarEdgeEquiv hn5 c hlam (Sum.inr (α, i))).1.1.1 =
          {(u : ZMod n), (u : ZMod n) * (x : ZMod n)} :=
        nonStarEdgeEquiv_inr_val hn5 c hlam α i
      have hmul := boundaryCell_oriented_three
        (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam (Sum.inr (β, j)))
        (nonStarEdgeEquiv hn5 c hlam (Sum.inr (α, i))).1
        hab had hbd hσ huv hτ
      linarith

private lemma square_rank_eq_card_iff_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℚ) : M.rank = Fintype.card m ↔ IsUnit M := by
  classical
  have hdim : Module.finrank ℚ (m → ℚ) = Fintype.card m := Module.finrank_pi ℚ
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hdim] at hrk
  have hrank_def : M.rank = Module.finrank ℚ (LinearMap.range M.mulVecLin) := rfl
  constructor
  · intro hr
    have hker0 : Module.finrank ℚ (LinearMap.ker M.mulVecLin) = 0 := by omega
    have hker : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hdet : M.det ≠ 0 := by
      intro hdet0
      obtain ⟨v, hv0, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hv_mem : v ∈ LinearMap.ker M.mulVecLin := LinearMap.mem_ker.mpr hv_mul
      rw [hker, Submodule.mem_bot] at hv_mem
      exact hv0 hv_mem
    exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  · intro hunit
    have hdet : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      by_contra hv0
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, LinearMap.mem_ker.mp hv⟩)
    rw [hker, finrank_bot, add_zero] at hrk
    exact hrk

/-- `X_{2, n, c}` is a `2`-hypertree if and only if `reducedSMatrix` (`S_{n, c}`) is invertible.
-/
theorem isHypertree_two_iff_isUnit_reducedSMatrix {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    (hyperpathComplex 2 n c).IsHypertree 2 ↔
      IsUnit (reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam) := by
  classical
  obtain ⟨B₁₂, hrUnit, hcUnit, hmat⟩ :=
    nonStarBoundaryMatrix_eq_fromBlocks_reducedSMatrix hn5 hc0 hc1 hc_neg1 hc_neg2 hlam
  let M := (nonStarBoundaryMatrix n c).reindex
    (nonStarEdgeEquiv hn5 c hlam).symm
    (twoFaceOrbitEquiv hn5 hc0 hc1 hc_neg1 hc_neg2 hlam).symm
  have hrank_M : M.rank = (boundaryOperatorMatrix 2 n c).rank := by
    dsimp only [M]
    rw [Matrix.rank_reindex, rank_nonStarBoundary_eq hc0 hc1 hc_neg2]
  have hcard_M :
      Fintype.card (Fin ((n - 1) / 2) ⊕ (Fin ((n - 3) / 2) × Fin (n - 1))) =
        (n - 1).choose 2 := by
    rw [Fintype.card_congr (nonStarEdgeEquiv hn5 c hlam), card_nonStarEdge]
  have hrank_scaled : (Matrix.diagonal _ * M * Matrix.diagonal _).rank = M.rank :=
    AbstractSimplicialComplex.rank_diagonal_mul_mul_diagonal_of_isUnit M _ _ hrUnit hcUnit
  have hdet_eq : (Matrix.fromBlocks (1 : Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) ℚ)
      B₁₂ 0 (reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam)).det =
      (reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam).det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [isHypertree_two_iff_rank_eq hc_neg2 hc1, ← hrank_M,
    ← hrank_scaled, ← hcard_M, square_rank_eq_card_iff_isUnit, hmat,
    Matrix.isUnit_iff_isUnit_det, hdet_eq, ← Matrix.isUnit_iff_isUnit_det]

/-- `X_{2, n, c}` is a `2`-hyperpath if and only if `reducedSMatrix` (`S_{n, c}`) is invertible.
-/
theorem isHyperpath_two_iff_isUnit_reducedSMatrix {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    (hyperpathComplex 2 n c).IsHyperpath 2 ↔
      IsUnit (reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam) := by
  rw [isHyperpath_iff_isHypertree_hyperpathComplex (by omega) hc0]
  exact isHypertree_two_iff_isUnit_reducedSMatrix hn5 hc0 hc1 hc_neg1 hc_neg2 hlam

end ReducedSMatrixDef

/-! ### 3. `MCB_{n - 1, (n - 3) / 2}(ℚ)` structure and cyclotomic singularity reduction -/

section MCBStructure

private lemma lam_pow_add_fin {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (i k : Fin (n - 1)) :
    (lam ^ ((i + k : Fin (n - 1)) : ℕ) : ZMod n) =
      (lam ^ (k : ℕ) : ZMod n) * (lam ^ (i : ℕ) : ZMod n) := by
  have hmod : ((i + k : Fin (n - 1)) : ℕ) = ((i : ℕ) + (k : ℕ)) % (n - 1) := rfl
  have hmod_ord : ((i : ℕ) + (k : ℕ)) % (n - 1) = ((i : ℕ) + (k : ℕ)) % orderOf lam :=
    congrArg (fun m ↦ ((i : ℕ) + (k : ℕ)) % m) hlam.symm
  have hpow : lam ^ ((i + k : Fin (n - 1)) : ℕ) = lam ^ (k : ℕ) * lam ^ (i : ℕ) := by
    rw [hmod, hmod_ord, pow_mod_orderOf, pow_add, mul_comm]
  exact (congrArg Units.val hpow).trans (Units.val_mul _ _)

/-- Every `(n - 1) × (n - 1)` block `B_{[x, y]}` of `S_{n, c}` is column-circulant, i.e.,
`S_{n, c} ∈ MCB_{n - 1, (n - 3) / 2}(ℚ)` (Section 3.2, Claim 3.9, line 514). -/
theorem isCirculantBlock_reducedSMatrix {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    Matrix.IsCirculantBlock (reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [Matrix.isCirculantBlock_iff_shift_invariant]
  intro α β i j k
  simp only [reducedSMatrix_apply]
  set w : ZMod n := (lam ^ (k : ℕ) : ZMod n)
  have hw : w ≠ 0 := (lam ^ (k : ℕ)).ne_zero
  have hi : ((lam ^ ((i + k : Fin (n - 1)) : ℕ) : (ZMod n)ˣ) : ZMod n) =
      w * ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n) := lam_pow_add_fin hlam i k
  have hj : ((lam ^ ((j + k : Fin (n - 1)) : ℕ) : (ZMod n)ˣ) : ZMod n) =
      w * ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n) := lam_pow_add_fin hlam j k
  rw [hi, hj]
  set u := ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n)
  set x := (rowLeader lam α : ZMod n)
  set v := ((lam ^ (j : ℕ) : (ZMod n)ˣ) : ZMod n)
  set y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
  set z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
  have hmul_ux : (w * u) * x = w * (u * x) := mul_assoc w u x
  have hmul_vy : (w * v) * y = w * (v * y) := mul_assoc w v y
  have hmul_vz : (w * v) * z = w * (v * z) := mul_assoc w v z
  rw [hmul_ux, hmul_vy, hmul_vz,
    orientedEdgeDot_smul hw (u, u * x) (v, v * y),
    orientedEdgeDot_smul hw (u, u * x) (v, v * z),
    orientedEdgeDot_smul hw (u, u * x) (v * y, v * z)]

/-- First-column generator coefficients `c α β i = S_{n, c}[(α, i), (β, 0)]` of the circulant
blocks `B_{[x_α, y_β]}` of `S_{n, c}`. -/
noncomputable def reducedSBlockCoeff {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    Fin ((n - 3) / 2) → Fin ((n - 3) / 2) → Fin (n - 1) → ℚ :=
  fun α β i ↦ reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam (α, i) (β, ⟨0, by omega⟩)

theorem reducedSBlockCoeff_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam (α, i) (β, ⟨0, by omega⟩) := rfl

@[simp, grind =]
theorem reducedSBlockCoeff_apply {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1)
    (α β : Fin ((n - 3) / 2)) (i : Fin (n - 1)) :
    reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i =
      let u := ((lam ^ (i : ℕ) : (ZMod n)ˣ) : ZMod n)
      let x := (rowLeader lam α : ZMod n)
      let y := colLeader hn5 hc0 hc_neg1 hc_neg2 hlam β
      let z := colLeaderZ hn5 hc0 hc_neg1 hc_neg2 hlam β
      orientedEdgeDot (u, u * x) (1, y) -
        orientedEdgeDot (u, u * x) (1, z) +
        orientedEdgeDot (u, u * x) (y, z) := by
  rw [reducedSBlockCoeff_def, reducedSMatrix_apply]
  simp only [pow_zero, Units.val_one, one_mul]

/-- Exact equality `reducedSMatrix = Matrix.circulantBlock reducedSBlockCoeff`. -/
theorem reducedSMatrix_eq_circulantBlock {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam =
      Matrix.circulantBlock (reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [Matrix.circulantBlock_extract (isCirculantBlock_reducedSMatrix hn5 hc0 hc_neg1 hc_neg2 hlam)]
  rfl

/-- The `((n - 3) / 2) × ((n - 3) / 2)` scalar evaluation matrix `\underline{S}_{n, c}(z)` at
`z : ℂ`. -/
noncomputable def reducedSEval {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (z : ℂ) :
    Matrix (Fin ((n - 3) / 2)) (Fin ((n - 3) / 2)) ℂ :=
  Matrix.circulantBlockEval (reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam) z

theorem reducedSEval_def {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (z : ℂ) :
    reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam z =
      Matrix.circulantBlockEval (reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam) z := rfl

@[simp, grind =]
theorem reducedSEval_apply {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n) {c : ZMod n}
    (hc0 : c ≠ 0) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) (z : ℂ)
    (α β : Fin ((n - 3) / 2)) :
    reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam z α β =
      ∑ i : Fin (n - 1),
        (reducedSBlockCoeff hn5 hc0 hc_neg1 hc_neg2 hlam α β i : ℂ) * z ^ (i : ℕ) := by
  rw [reducedSEval_def, Matrix.circulantBlockEval_apply, Matrix.aeval_circulantPoly]
  rfl

/-- **Cyclotomic criterion for `X_{2, n, c}`**: `X_{2, n, c}` is a `2`-hypertree if and only if
`\underline{S}_{n, c}(\omega_k)` has nonzero determinant for every divisor `k ∣ n - 1`. -/
theorem isHypertree_two_iff_forall_divisors_det_ne_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    (hyperpathComplex 2 n c).IsHypertree 2 ↔
      ∀ k ∈ (n - 1).divisors,
        (reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam (Matrix.primRootComplex k)).det ≠ 0 := by
  rw [isHypertree_two_iff_isUnit_reducedSMatrix hn5 hc0 hc1 hc_neg1 hc_neg2 hlam,
    reducedSMatrix_eq_circulantBlock]
  exact isUnit_circulantBlock_rat_iff_forall_divisors_det_ne_zero (by omega) _

/-- **Cyclotomic criterion for `2`-hyperpaths**: `X_{2, n, c}` is a `2`-hyperpath if and only if
`\underline{S}_{n, c}(\omega_k)` has nonzero determinant for every divisor `k ∣ n - 1`. -/
theorem isHyperpath_two_iff_forall_divisors_det_ne_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) :
    (hyperpathComplex 2 n c).IsHyperpath 2 ↔
      ∀ k ∈ (n - 1).divisors,
        (reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam (Matrix.primRootComplex k)).det ≠ 0 := by
  rw [isHyperpath_iff_isHypertree_hyperpathComplex (by omega) hc0]
  exact isHypertree_two_iff_forall_divisors_det_ne_zero hn5 hc0 hc1 hc_neg1 hc_neg2 hlam

/-- Singularity witness criterion: if `\underline{S}_{n, c}(\omega_k)` is singular for some
positive divisor `k ∣ n - 1`, then `X_{2, n, c}` is neither a `2`-hypertree nor a `2`-hyperpath.
-/
theorem not_isHypertree_two_of_det_reducedSEval_eq_zero {n : ℕ} [Fact n.Prime] (hn5 : 5 ≤ n)
    {c : ZMod n} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc_neg1 : c ≠ -1) (hc_neg2 : c ≠ -2)
    {lam : (ZMod n)ˣ} (hlam : orderOf lam = n - 1) {k : ℕ} (hk : k ∈ (n - 1).divisors)
    (hdet : (reducedSEval hn5 hc0 hc_neg1 hc_neg2 hlam (Matrix.primRootComplex k)).det = 0) :
    ¬ (hyperpathComplex 2 n c).IsHypertree 2 ∧
      ¬ (hyperpathComplex 2 n c).IsHyperpath 2 := by
  have hnot : ¬ (hyperpathComplex 2 n c).IsHypertree 2 := fun ht ↦
    ((isHypertree_two_iff_forall_divisors_det_ne_zero hn5 hc0 hc1 hc_neg1 hc_neg2 hlam).mp ht
      k hk) hdet
  exact ⟨hnot, fun hp ↦ hnot hp.isHypertree⟩

end MCBStructure

end Papers.arxiv_2011_09936
