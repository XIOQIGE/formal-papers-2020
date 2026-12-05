module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "Schur Polynomials through Lindström Gessel Viennot Lemma", arXiv:2003.09215 (v1),
https://arxiv.org/abs/2003.09215v1. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2003_09215.LatticeGraph
public import Papers.arxiv_2003_09215.JacobiTrudiLGV
public import Papers.arxiv_2003_09215.Vandermonde
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Factorial Schur Polynomials via the Lindström–Gessel–Viennot Lemma (`arXiv:2003.09215`)

Formalization of Section 5 (Remarks, *Factorial Schur polynomials*, lines 262–268) of Rui Xiong,
*Schur Polynomials through Lindström Gessel Viennot Lemma* (`arXiv:2003.09215v1`,
`SchurPolynomialsThroughLGVLemma.tex`).

## Main declarations

* `fallingFactorialShift`: the shifted falling factorial
  `(y | a)^k = ∏ r ∈ Finset.range k, (y - a r)` (with 1-indexed variant `fallingFactorialShift₁`).
* `factorialSchurPoly`: the factorial Schur polynomial
  `S_λ(x | a) = ∑_{T ∈ BoundedSSYT n μ} ∏_{(i, j) ∈ μ} (x_{T(i, j)} - a_{T(i, j) + j - i})`.
* `factorialSchurWeight`: the lattice edge weight `mainWeight` specialized to `x_{n + k} = a_k`
  (`k ≥ 1`).
* `latticePathWeightSum_factorialSchurWeight_one_t`: evaluation of the path-weight sum from
  `(1, t)` to `(m, n)` (`1 ≤ t ≤ n`, `1 ≤ m`) as the shifted falling factorial
  `∏ r ∈ Finset.range (m - 1), (x t - a (r + 1))`.
* `factorialSchurPoly_zero_eq_diagramSchurPoly`: specialization `a = 0` recovering the ordinary
  Schur polynomial `TauCeti.diagramSchurPoly`.

## Source correspondence

* Section 5 (`Factorial Schur polynomials`, lines 262–268): `fallingFactorialShift`,
  `fallingFactorialShift₁`, `factorialSchurPoly`, `factorialSchurWeight`,
  `latticePathWeightSum_factorialSchurWeight_one_t`,
  `factorialSchurPoly_zero_eq_diagramSchurPoly`.

## Formalization Notes

* In `SchurPolynomialsThroughLGVLemma.tex` (`arXiv:2003.09215v1`),
  line 265 writes `x_{T(i,j)} - a_{T(i,j)+i-j}` and line 266 writes `A` for `T`. Under standard
  row-column cell coordinates `(i, j) ∈ λ` (where `T(i, j)` increases strictly in column `i` and
  weakly in row `j`), the diagonal-content shift invariant along vertical strips is
  `T(i, j) + j - i`, matching the path-weight product `(x_{j} - a_1) ⋯ (x_{j} - a_{λ_i + n - i})`
  on line 267.
-/

@[expose] public section

namespace Papers.arxiv_2003_09215

open Finset

section FallingFactorial

/-- The shifted falling factorial `(y | a)^k = ∏ r ∈ Finset.range k, (y - a r)` for a
`0`-indexed parameter sequence `a : ℕ → R`. -/
def fallingFactorialShift {R : Type*} [CommRing R] (y : R) (a : ℕ → R) (k : ℕ) : R :=
  ∏ r ∈ Finset.range k, (y - a r)

theorem fallingFactorialShift_def {R : Type*} [CommRing R] (y : R) (a : ℕ → R) (k : ℕ) :
    fallingFactorialShift y a k = ∏ r ∈ Finset.range k, (y - a r) := rfl

@[simp, grind =]
theorem fallingFactorialShift_zero {R : Type*} [CommRing R] (y : R) (a : ℕ → R) :
    fallingFactorialShift y a 0 = 1 := by
  simp [fallingFactorialShift_def]

@[simp, grind =]
theorem fallingFactorialShift_succ {R : Type*} [CommRing R] (y : R) (a : ℕ → R) (k : ℕ) :
    fallingFactorialShift y a (k + 1) = fallingFactorialShift y a k * (y - a k) := by
  rw [fallingFactorialShift_def, fallingFactorialShift_def, Finset.prod_range_succ]

@[simp, grind =]
theorem fallingFactorialShift_zero_seq {R : Type*} [CommRing R] (y : R) (k : ℕ) :
    fallingFactorialShift y (fun _ : ℕ ↦ (0 : R)) k = y ^ k := by
  simp [fallingFactorialShift_def]

/-- `1`-indexed shifted falling factorial `(y | a)_1^k = ∏ r ∈ Finset.Icc 1 k, (y - a r)`,
matching the paper's `(y | a)^k = (y - a_1) ⋯ (y - a_k)`. -/
def fallingFactorialShift₁ {R : Type*} [CommRing R] (y : R) (a : ℤ → R) (k : ℕ) : R :=
  ∏ r ∈ Finset.Icc (1 : ℤ) k, (y - a r)

theorem fallingFactorialShift₁_def {R : Type*} [CommRing R] (y : R) (a : ℤ → R) (k : ℕ) :
    fallingFactorialShift₁ y a k = ∏ r ∈ Finset.Icc (1 : ℤ) k, (y - a r) := rfl

@[simp, grind =]
theorem fallingFactorialShift₁_zero {R : Type*} [CommRing R] (y : R) (a : ℤ → R) :
    fallingFactorialShift₁ y a 0 = 1 := by
  simp [fallingFactorialShift₁_def]

theorem fallingFactorialShift₁_eq_fallingFactorialShift {R : Type*} [CommRing R] (y : R)
    (a : ℤ → R) (k : ℕ) :
    fallingFactorialShift₁ y a k = fallingFactorialShift y (fun r : ℕ ↦ a ((r : ℤ) + 1)) k := by
  rw [fallingFactorialShift₁_def, fallingFactorialShift_def]
  refine Finset.prod_bij (fun r _ ↦ (r - 1).toNat) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  · intro r₁ hr₁ r₂ hr₂ h
    simp only [Finset.mem_Icc] at hr₁ hr₂
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨(m : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    have hsub : (((r - 1).toNat : ℤ) + 1) = r := by omega
    rw [hsub]

end FallingFactorial

section FactorialSchurDefinition

/-- The **factorial Schur polynomial** `S_μ(x | a)` in `n` variables `x : Fin n → R` with
factorial parameters `a : ℕ → R`, defined as the sum over bounded semistandard Young tableaux
`T : TauCeti.BoundedSSYT n μ` of `∏ c ∈ μ.cells.attach, (x ⟨T.1 c.1.1 c.1.2, ...⟩ - ...)`. -/
noncomputable def factorialSchurPoly {n : ℕ} {R : Type*} [CommRing R] (μ : YoungDiagram)
    (x : Fin n → R) (a : ℕ → R) : R :=
  ∑ T : TauCeti.BoundedSSYT n μ,
    ∏ c ∈ μ.cells.attach,
      (x ⟨T.1 c.1.1 c.1.2, T.2 c.1.1 c.1.2 ((YoungDiagram.mem_cells c.1).mp c.2)⟩ -
        a (T.1 c.1.1 c.1.2 + c.1.2 - c.1.1))

theorem factorialSchurPoly_def {n : ℕ} {R : Type*} [CommRing R] (μ : YoungDiagram)
    (x : Fin n → R) (a : ℕ → R) :
    factorialSchurPoly μ x a =
      ∑ T : TauCeti.BoundedSSYT n μ,
        ∏ c ∈ μ.cells.attach,
          (x ⟨T.1 c.1.1 c.1.2, T.2 c.1.1 c.1.2 ((YoungDiagram.mem_cells c.1).mp c.2)⟩ -
            a (T.1 c.1.1 c.1.2 + c.1.2 - c.1.1)) := rfl

/-- When the shift parameters `a` vanish identically, `factorialSchurPoly μ x 0` reduces to the
evaluated ordinary Schur polynomial `MvPolynomial.aeval x (TauCeti.diagramSchurPoly n R μ)`. -/
theorem factorialSchurPoly_zero_eq_diagramSchurPoly {n : ℕ} {R : Type*} [CommRing R]
    (μ : YoungDiagram) (x : Fin n → R) :
    factorialSchurPoly μ x (fun _ : ℕ ↦ (0 : R)) =
      MvPolynomial.aeval x (TauCeti.diagramSchurPoly n R μ) := by
  classical
  rw [factorialSchurPoly_def, MvPolynomial.aeval_eq_eval, TauCeti.eval_diagramSchurPoly]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [sub_zero]
  have hpart : ∀ i : Fin n,
      (μ.cells.attach.filter fun c ↦ T.1 c.1.1 c.1.2 = i.1).card =
        TauCeti.BoundedSSYT.weight T i := by
    intro i
    rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
    refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · simp only [Finset.mem_filter] at hc ⊢
      exact ⟨c.2, hc.2⟩
    · intro c hc
      simp only [Finset.mem_filter] at hc
      exact ⟨⟨c, hc.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc.2⟩, rfl⟩
  have hfiber :
      ∏ c ∈ μ.cells.attach,
          x ⟨T.1 c.1.1 c.1.2, T.2 c.1.1 c.1.2 ((YoungDiagram.mem_cells c.1).mp c.2)⟩ =
        ∏ i ∈ Finset.univ,
          ∏ _c ∈ μ.cells.attach.filter (fun c ↦ T.1 c.1.1 c.1.2 = i.1), x i := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun c : {c // c ∈ μ.cells} ↦
        (⟨T.1 c.1.1 c.1.2, T.2 c.1.1 c.1.2 ((YoungDiagram.mem_cells c.1).mp c.2)⟩ : Fin n))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_congr ?_ fun c hc ↦ ?_
    · ext c
      simp [Fin.ext_iff]
    · simp only [Finset.mem_filter] at hc
      exact congrArg x (Fin.ext hc.2)
  rw [hfiber]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, hpart i]

end FactorialSchurDefinition

section FactorialWeight

/-- The Section 5 specialization of `mainWeight` obtained by setting `x_{n + k} = a_k` for
`k ≥ 1` (`j > n`) and keeping `x_j` for `1 ≤ j ≤ n`. -/
def factorialSchurWeight {R : Type*} [Ring R] (n : ℕ) (x a : ℤ → R) : ℤ × ℤ → ℤ × ℤ → R :=
  mainWeight fun k : ℤ ↦ if k ≤ n then x k else a (k - n)

theorem factorialSchurWeight_def {R : Type*} [Ring R] (n : ℕ) (x a : ℤ → R) :
    factorialSchurWeight n x a =
      mainWeight fun k : ℤ ↦ if k ≤ n then x k else a (k - n) := rfl

/-- Specialization of  for `factorialSchurWeight`: for `m ≥ 1` and
`t ≤ n`, the total path weight from `(1, t)` to `(m, n)` equals the `1`-indexed shifted falling
factorial `(x t | a)_1^{m - 1}`. -/
theorem latticePathWeightSum_factorialSchurWeight_one_t {R : Type*} [CommRing R] (n : ℕ)
    (x a : ℤ → R) {m t : ℤ} (hm : 1 ≤ m) (htn : t ≤ n) :
    latticePathWeightSum (factorialSchurWeight n x a) (1, t) (m, n) =
      fallingFactorialShift₁ (x t) a (m - 1).toNat := by
  rw [factorialSchurWeight_def, latticePathWeightSum_mainWeight_one_t _ hm htn,
    fallingFactorialShift₁_def]
  have hxt : (if t ≤ (n : ℤ) then x t else a (t - n)) = x t := by simp [htn]
  simp only [hxt]
  refine Finset.prod_bij (fun k _ ↦ k - n) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    exact ⟨r + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hnot : ¬ (k ≤ (n : ℤ)) := by omega
    simp [hnot]

/-- Natural-number offset version of `latticePathWeightSum_factorialSchurWeight_one_t`. -/
theorem latticePathWeightSum_factorialSchurWeight_one_t_nat {R : Type*} [CommRing R] (n : ℕ)
    (x a : ℤ → R) (m : ℕ) {t : ℤ} (htn : t ≤ n) :
    latticePathWeightSum (factorialSchurWeight n x a) (1, t) ((m : ℤ) + 1, n) =
      fallingFactorialShift₁ (x t) a m := by
  rw [latticePathWeightSum_factorialSchurWeight_one_t n x a (by omega) htn]
  simp

/-- Auxiliary lattice edge weight along the upper tableau region `u₁ + u₂ ≥ n + 1`: assigns
`x u₂ - a (u₁ + u₂ - n)` to horizontal arcs `(u₁, u₂) → (u₁ + 1, u₂)` and `1` to vertical arcs. -/
def factorialTableauWeight {R : Type*} [Ring R] (n : ℕ) (x a : ℤ → R)
    (u v : ℤ × ℤ) : R :=
  if v.1 = u.1 + 1 then x u.2 - a (u.1 + u.2 - n) else 1

theorem factorialTableauWeight_def {R : Type*} [Ring R] (n : ℕ) (x a : ℤ → R)
    (u v : ℤ × ℤ) :
    factorialTableauWeight n x a u v =
      if v.1 = u.1 + 1 then x u.2 - a (u.1 + u.2 - n) else 1 := rfl

@[simp, grind =]
theorem factorialTableauWeight_right {R : Type*} [Ring R] (n : ℕ) (x a : ℤ → R) (i j : ℤ) :
    factorialTableauWeight n x a (i, j) (i + 1, j) = x j - a (i + j - n) := by
  simp [factorialTableauWeight_def]

/-- When `u₁ + u₂ ≥ n + 1` and `u₂ ≤ n`, `factorialSchurWeight n x a` agrees with
`factorialTableauWeight n x a` on all outgoing arcs from `u`. -/
theorem factorialSchurWeight_eq_factorialTableauWeight_of_add_ge {R : Type*} [Ring R] (n : ℕ)
    (x a : ℤ → R) {u v : ℤ × ℤ} (hadd : (n : ℤ) + 1 ≤ u.1 + u.2) (hu2 : u.2 ≤ n) :
    factorialSchurWeight n x a u v = factorialTableauWeight n x a u v := by
  by_cases hv1 : v.1 = u.1 + 1
  · simp only [factorialSchurWeight_def, mainWeight_def, factorialTableauWeight_def, hv1,
      ↓reduceIte]
    have hnot : ¬ (u.1 + u.2 ≤ (n : ℤ)) := by omega
    simp [hu2, hnot]
  · simp [factorialSchurWeight_def, mainWeight_def, factorialTableauWeight_def, hv1]

/-- Step 2 lower-triangular entries under `factorialSchurWeight n x a` coincide with those under
`mainWeight (fun k ↦ if k ≤ n then x k else 0)` because every horizontal step from
`stepTwoSource n i = (1, n - i)` to `step1Source n j = (j + 1, n - j)` has `u₁ + u₂ ≤ n`. -/
theorem stepTwo_entry_factorial_eq_zero {R : Type*} [CommRing R] (n : ℕ) (x a : ℤ → R)
    (i j : Fin n) :
    latticePathWeightSum (factorialSchurWeight n x a) (stepTwoSource n i) (step1Source n j) =
      latticePathWeightSum (mainWeight fun k : ℤ ↦ if k ≤ n then x k else 0)
        (stepTwoSource n i) (step1Source n j) := by
  have hs₁ : step1Source n j = ((j : ℤ) + 1, (n : ℤ) - (j : ℕ)) := rfl
  have hwalk :
      ∀ {u v : ℤ × ℤ} (p : TauCeti.ArrowWalk latticeDigraph.AdjHom u v),
        v.1 ≤ (j : ℤ) + 1 → v.2 ≤ (n : ℤ) - (j : ℕ) →
        latticeWalkWeight (factorialSchurWeight n x a) p =
          latticeWalkWeight (mainWeight fun k : ℤ ↦ if k ≤ n then x k else 0) p := by
    intro u v p hv1 hv2
    induction p with
    | nil => simp
    | @cons b c q arr ih =>
      rcases (latticeDigraph_adj _ _).mp arr.down with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ih' := ih (by omega) (by omega)
        rw [latticeWalkWeight_cons, latticeWalkWeight_cons, ih']
        have hb2 : b.2 ≤ (n : ℤ) := by omega
        have hbadd : b.1 + b.2 ≤ (n : ℤ) := by omega
        simp [factorialSchurWeight_def, mainWeight_def, h1, hb2, hbadd]
      · have ih' := ih (by omega) (by omega)
        rw [latticeWalkWeight_cons, latticeWalkWeight_cons, ih']
        simp [factorialSchurWeight_def, mainWeight_def, show c.1 ≠ b.1 + 1 by omega]
  rw [latticePathWeightSum_eq_finsum, latticePathWeightSum_eq_finsum]
  refine finsum_congr fun p ↦ hwalk p (by rw [hs₁]) (by rw [hs₁])

/-- Step 3 matrix entries under `factorialSchurWeight n x a`:
`e(a''_i, b_j) = (x_{n - i} | a)_1^{j + μ.rowLen (n - 1 - j)}`. -/
theorem stepThree_entry_factorial {R : Type*} [CommRing R] (n : ℕ) (μ : YoungDiagram)
    (x a : ℤ → R) (i j : Fin n) :
    latticePathWeightSum (factorialSchurWeight n x a) (stepTwoSource n i) (jtTarget n μ j) =
      fallingFactorialShift₁ (x ((n : ℤ) - i)) a ((j : ℕ) + μ.rowLen (n - 1 - (j : ℕ))) := by
  have hi : (i : ℕ) < n := i.isLt
  have h1 : stepTwoSource n i = (1, (n : ℤ) - i) := rfl
  have h2 : jtTarget n μ j =
      ((((j : ℕ) + μ.rowLen (n - 1 - (j : ℕ)) : ℕ) : ℤ) + 1, (n : ℤ)) := by
    change ((j : ℤ) + 1 + (μ.rowLen (n - 1 - (j : ℕ)) : ℤ), (n : ℤ)) = _
    push_cast
    ring_nf
  rw [h1, h2, latticePathWeightSum_factorialSchurWeight_one_t_nat n x a _ (by omega)]

private lemma monoToWalkAux_zero' (x₀ yEnd : ℤ) (hy : 1 ≤ yEnd) (t : Fin 0 → ℤ)
    (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd) (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) :
    monoToWalkAux x₀ 0 yEnd hy t h1 h2 hm =
      TauCeti.ArrowWalk.castTarget (show (x₀, yEnd) = (x₀ + (0 : ℕ), yEnd) by simp)
        (vertWalk x₀ 1 yEnd hy) := rfl

private lemma monoToWalkAux_succ' (x₀ : ℤ) (L : ℕ) (yEnd : ℤ) (hy : 1 ≤ yEnd)
    (t : Fin (L + 1) → ℤ) (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yEnd)
    (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂) :
    monoToWalkAux x₀ (L + 1) yEnd hy t h1 h2 hm =
      TauCeti.ArrowWalk.castTarget
        (Prod.ext (by push_cast; ring) rfl : (x₀ + L + 1, yEnd) = (x₀ + ((L + 1 : ℕ) : ℤ), yEnd))
        (((monoToWalkAux x₀ L (t (Fin.last L)) (h1 (Fin.last L)) (fun c : Fin L ↦ t c.castSucc)
          (fun c ↦ h1 c.castSucc) (fun c ↦ hm c.castSucc (Fin.last L) (Fin.le_last c.castSucc))
          (fun c₁ c₂ h ↦ hm c₁.castSucc c₂.castSucc (Fin.castSucc_le_castSucc_iff.mpr h))).comp
          (eastStep (x₀ + L) (t (Fin.last L)))).comp
          (vertWalk (x₀ + L + 1) (t (Fin.last L)) yEnd (h2 (Fin.last L)))) := rfl

/-- **Factorial Schur bialternant formula (division-free LGV proof, `lines 262–268`)**:
for any `n : ℕ`, Young diagram `μ` with `μ.colLen 0 ≤ n`, `x : ℤ → R`, and `a : ℤ → R`,
writing `v i = x ((i : ℤ) + 1)` and `a₀ r = a ((r : ℤ) + 1)`,
`S_μ(v | a₀) * det(v_i^{n - 1 - j}) = det([(v_i | a)_1^{μ.rowLen j + n - 1 - j}])`. -/
theorem factorialSchurPoly_mul_vandermonde_eq_det {R : Type*} [CommRing R] (n : ℕ)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) (x a : ℤ → R) :
    let v : Fin n → R := fun i ↦ x ((i : ℤ) + 1)
    let a₀ : ℕ → R := fun r ↦ a ((r : ℤ) + 1)
    factorialSchurPoly μ v a₀ *
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det =
      (Matrix.of fun i j : Fin n ↦
        fallingFactorialShift₁ (v i) a (μ.rowLen j + (n - 1 - (j : ℕ)))).det := by
  classical
  intro v a₀
  let L : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j : Fin n ↦
      latticePathWeightSum (factorialSchurWeight n x a) (stepTwoSource n i) (step1Source n j)
  let U : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun j k : Fin n ↦
      latticePathWeightSum (factorialSchurWeight n x a) (step1Source n j) (jtTarget n μ k)
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i k : Fin n ↦
      latticePathWeightSum (factorialSchurWeight n x a) (stepTwoSource n i) (jtTarget n μ k)
  -- Step 2: antidiagonal cut at `u + v = n + 1` gives `L * U = M`.
  have hLU : L * U = M := by
    ext i k
    have hi : (i : ℕ) < n := i.isLt
    have hk : (k : ℕ) < n := k.isLt
    rw [Matrix.mul_apply]
    simp only [L, U, M, Matrix.of_apply]
    have hs₂ : stepTwoSource n i = (1, (n : ℤ) - i) := rfl
    have hjt : jtTarget n μ k = ((k : ℤ) + 1 + (μ.rowLen (n - 1 - (k : ℕ)) : ℤ), (n : ℤ)) := rfl
    have hdu : (stepTwoSource n i).1 + (stepTwoSource n i).2 ≤ (n : ℤ) + 1 := by
      rw [hs₂]; omega
    have hdv : (n : ℤ) + 1 ≤ (jtTarget n μ k).1 + (jtTarget n μ k).2 := by
      rw [hjt]; omega
    rw [latticePathWeightSum_eq_sum_cut_antidiag (factorialSchurWeight n x a)
      (stepTwoSource n i) (jtTarget n μ k) hdu hdv]
    have hsub_cut :
        ∑ c ∈ Finset.Icc (stepTwoSource n i).1 (jtTarget n μ k).1,
          latticePathWeightSum (factorialSchurWeight n x a)
              (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
            latticePathWeightSum (factorialSchurWeight n x a)
              (c, (n : ℤ) + 1 - c) (jtTarget n μ k) =
        ∑ c ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          latticePathWeightSum (factorialSchurWeight n x a)
              (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
            latticePathWeightSum (factorialSchurWeight n x a)
              (c, (n : ℤ) + 1 - c) (jtTarget n μ k) := by
      let Mmax : ℤ := max (n : ℤ) (jtTarget n μ k).1
      have h1 :
          ∑ c ∈ Finset.Icc (stepTwoSource n i).1 (jtTarget n μ k).1,
            latticePathWeightSum (factorialSchurWeight n x a)
                (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
              latticePathWeightSum (factorialSchurWeight n x a)
                (c, (n : ℤ) + 1 - c) (jtTarget n μ k) =
          ∑ c ∈ Finset.Icc (1 : ℤ) Mmax,
            latticePathWeightSum (factorialSchurWeight n x a)
                (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
              latticePathWeightSum (factorialSchurWeight n x a)
                (c, (n : ℤ) + 1 - c) (jtTarget n μ k) := by
        refine Finset.sum_subset (fun c hc ↦ ?_) (fun c hc hnot ↦ ?_)
        · simp only [Finset.mem_Icc] at hc ⊢
          rw [hs₂] at hc
          exact ⟨hc.1, le_trans hc.2 (le_max_right _ _)⟩
        · simp only [Finset.mem_Icc] at hc hnot
          rw [hs₂] at hnot
          have hzero :
              latticePathWeightSum (factorialSchurWeight n x a)
                (c, (n : ℤ) + 1 - c) (jtTarget n μ k) = 0 := by
            apply latticePathWeightSum_eq_zero_of_fst_lt (factorialSchurWeight n x a)
            dsimp only
            omega
          rw [hzero, mul_zero]
      have h2 :
          ∑ c ∈ Finset.Icc (1 : ℤ) (n : ℤ),
            latticePathWeightSum (factorialSchurWeight n x a)
                (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
              latticePathWeightSum (factorialSchurWeight n x a)
                (c, (n : ℤ) + 1 - c) (jtTarget n μ k) =
          ∑ c ∈ Finset.Icc (1 : ℤ) Mmax,
            latticePathWeightSum (factorialSchurWeight n x a)
                (stepTwoSource n i) (c, (n : ℤ) + 1 - c) *
              latticePathWeightSum (factorialSchurWeight n x a)
                (c, (n : ℤ) + 1 - c) (jtTarget n μ k) := by
        refine Finset.sum_subset (fun c hc ↦ ?_) (fun c hc hnot ↦ ?_)
        · simp only [Finset.mem_Icc] at hc ⊢
          exact ⟨hc.1, le_trans hc.2 (le_max_left _ _)⟩
        · simp only [Finset.mem_Icc] at hc hnot
          have hzero :
              latticePathWeightSum (factorialSchurWeight n x a)
                (stepTwoSource n i) (c, (n : ℤ) + 1 - c) = 0 := by
            apply latticePathWeightSum_eq_zero_of_snd_lt
            rw [hs₂]
            omega
          rw [hzero, zero_mul]
      exact h1.trans h2.symm
    rw [hsub_cut]
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℤ) + 1) ?_ ?_ ?_ ?_
    · intro j _
      have hj : (j : ℕ) < n := j.isLt
      simp only [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by omega)
    · intro c hc
      simp only [Finset.mem_Icc] at hc
      refine ⟨⟨(c - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp
      omega
    · intro j _
      have hpt : ((j : ℤ) + 1, (n : ℤ) + 1 - ((j : ℤ) + 1)) = step1Source n j := by
        change ((j : ℤ) + 1, (n : ℤ) + 1 - ((j : ℤ) + 1)) = ((j : ℤ) + 1, (n : ℤ) - (j : ℕ))
        exact Prod.ext rfl (by ring)
      rw [hpt]
  -- Step 2 determinant: `L.det = det (v_i^{n - 1 - j})`.
  have hdetL : L.det = (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det := by
    have hst : ∀ j : Fin n, step1Source n j = stepTwoTarget n j := fun _ ↦ rfl
    have hL_eq :
        L = Matrix.of fun i j : Fin n ↦
          latticePathWeightSum (mainWeight fun k : ℤ ↦ if k ≤ n then x k else 0)
            (stepTwoSource n i) (stepTwoTarget n j) := by
      ext i j
      simp only [L, Matrix.of_apply, ← hst]
      exact stepTwo_entry_factorial_eq_zero n x a i j
    rw [hL_eq]
    have h2 := (det_stepTwoMatrix_eq_det_vandermonde (n := n)
      (fun k : ℤ ↦ if k ≤ n then x k else 0)
      (fun k hk ↦ by simp [show ¬ (k ≤ (n : ℤ)) by omega])).2
    dsimp only at h2
    rw [h2]
    congr 1
    ext i j
    simp only [Matrix.of_apply, v]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by have := i.isLt; omega : ((i : ℤ) + 1) ≤ (n : ℤ)) h]
  -- Step 3 determinant: reversing row and column indices gives `M.det = det [(v_i | a)_1^{...}]`.
  have hdetM :
      M.det =
        (Matrix.of fun i j : Fin n ↦
          fallingFactorialShift₁ (v i) a (μ.rowLen j + (n - 1 - (j : ℕ)))).det := by
    have hsub : M.submatrix Fin.revPerm Fin.revPerm =
        Matrix.of fun i j : Fin n ↦
          fallingFactorialShift₁ (v i) a (μ.rowLen j + (n - 1 - (j : ℕ))) := by
      ext i j
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, stepThree_entry_factorial,
        Fin.revPerm_apply, Fin.val_rev, v]
      have hi : (i : ℕ) < n := i.isLt
      have hj : (j : ℕ) < n := j.isLt
      have hidx : (n : ℤ) - ((n - ((i : ℕ) + 1) : ℕ) : ℤ) = (i : ℤ) + 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hj_rev : n - 1 - (n - ((j : ℕ) + 1)) = (j : ℕ) := by omega
      have hsub_j : n - ((j : ℕ) + 1) = n - 1 - (j : ℕ) := by omega
      rw [hidx, hj_rev, hsub_j, add_comm (n - 1 - (j : ℕ))]
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  -- Step 1 LGV determinant: `U.det = factorialSchurPoly μ v a₀`.
  have hdetU : U.det = factorialSchurPoly μ v a₀ := by
    have hlgv := det_latticePathWeightSum_eq_sum_nonIntersecting_id (factorialSchurWeight n x a)
      (step1Source n) (jtTarget n μ) (step1Source_mem_jtBox μ) (jtTarget_mem_jtBox μ)
      (fun _ hσ P' ↦ not_isNonIntersecting_step1_of_ne_one μ hσ P')
    change U.det = _ at hlgv
    rw [hlgv]
    have hQ : @TauCeti.Quiver.IsAcyclic ↥(jtBox n μ : Set (ℤ × ℤ))
        ⟨(latticeBoxDigraph (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))).AdjHom⟩ :=
      Digraph.isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_latticeBoxDigraph _ _)
    rw [← Finset.sum_coe_sort (TauCeti.nonIntersectingFinset hQ _ _ 1), factorialSchurPoly_def]
    let eTot :
        ↥(TauCeti.nonIntersectingFinset hQ
          (fun i ↦ ⟨step1Source n i, step1Source_mem_jtBox μ i⟩)
          (fun j ↦ ⟨jtTarget n μ j, jtTarget_mem_jtBox μ j⟩) 1) ≃
        TauCeti.BoundedSSYT n μ :=
      { toFun := fun P' ↦ jtNonIntersectingEquivBoundedSSYT hμ
          ((jtNonIntersectingEquivStep1NonIntersecting hμ).symm
            ⟨P'.1, (TauCeti.mem_nonIntersectingFinset hQ).mp P'.2⟩)
        invFun := fun T ↦
          ⟨(jtNonIntersectingEquivStep1NonIntersecting hμ
            ((jtNonIntersectingEquivBoundedSSYT hμ).symm T)).1,
          (TauCeti.mem_nonIntersectingFinset hQ).mpr
            (jtNonIntersectingEquivStep1NonIntersecting hμ
              ((jtNonIntersectingEquivBoundedSSYT hμ).symm T)).2⟩
        left_inv := fun P' ↦ Subtype.ext (by
          dsimp only
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply])
        right_inv := fun T ↦ by
          dsimp only
          rw [Subtype.coe_eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply] }
    refine Fintype.sum_equiv eTot _ _ fun P' ↦ ?_
    have hP'_eq : P' = eTot.symm (eTot P') := (eTot.symm_apply_apply P').symm
    generalize eTot P' = T at hP'_eq ⊢
    rw [hP'_eq]
    simp only [eTot, Equiv.coe_fn_symm_mk, TauCeti.pathTupleWeight_def]
    have hstep1_agree :
        ∀ k : Fin n,
          TauCeti.pathWeight (fun u v _ ↦ factorialSchurWeight n x a u.1 v.1)
            ((jtNonIntersectingEquivStep1NonIntersecting hμ
              ((jtNonIntersectingEquivBoundedSSYT hμ).symm T)).1 k) =
          ∏ c ∈ Finset.range (μ.rowLen (n - 1 - (k : ℕ))),
            (x ((T.1 (n - 1 - (k : ℕ)) c : ℤ) + 1) -
              a (((T.1 (n - 1 - (k : ℕ)) c + c - (n - 1 - (k : ℕ)) : ℕ) : ℤ) + 1)) := by
      intro k
      let _ : _root_.Quiver (ℤ × ℤ) := ⟨latticeDigraph.AdjHom⟩
      have hk : (k : ℕ) < n := k.isLt
      let P := (jtNonIntersectingEquivBoundedSSYT hμ).symm T
      let pi := (latticeWalkEquivBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))
        (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)).symm (P.1 k)
      let suf := TauCeti.splitSuffix pi (step1Source_mem_vertices_jt hμ P k)
      have hw1 :
          TauCeti.pathWeight (fun u v _ ↦ factorialSchurWeight n x a u.1 v.1)
            ((jtNonIntersectingEquivStep1NonIntersecting hμ P).1 k) =
          latticeWalkWeight (factorialSchurWeight n x a) suf := by
        have hstep1_k :
            (jtNonIntersectingEquivStep1NonIntersecting hμ P).1 k =
              latticeWalkEquivBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))
                (step1Source_mem_jtBox μ k) (jtTarget_mem_jtBox μ k) suf := rfl
        rw [hstep1_k]
        simpa [latticeWalkWeight_def] using
          pathWeight_latticeWalkEquivBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))
            (step1Source_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)
            (fun u v ↦ factorialSchurWeight n x a u v) suf
      have hw2 :
          latticeWalkWeight (factorialSchurWeight n x a) suf =
            latticeWalkWeight (factorialTableauWeight n x a) suf := by
        have hwalk : ∀ {u₁ u₂ : ℤ × ℤ} (q : TauCeti.ArrowWalk latticeDigraph.AdjHom u₁ u₂),
            (∀ w ∈ q.vertices, (n : ℤ) + 1 ≤ w.1 + w.2 ∧ w.2 ≤ n) →
            latticeWalkWeight (factorialSchurWeight n x a) q =
              latticeWalkWeight (factorialTableauWeight n x a) q := by
          intro u₁ u₂ q hq
          induction q with
          | nil => simp
          | @cons b c q' arr ih =>
            have hb_mem : b ∈ (q'.cons arr).vertices := by
              change b ∈ (TauCeti.ArrowWalk.cons q' arr).vertices
              rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact .inl (Quiver.Path.end_mem_vertices q')
            have hq' : ∀ w ∈ q'.vertices, (n : ℤ) + 1 ≤ w.1 + w.2 ∧ w.2 ≤ n := fun w hw ↦ hq w (by
              rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact .inl hw)
            rw [latticeWalkWeight_cons, latticeWalkWeight_cons, ih hq',
              factorialSchurWeight_eq_factorialTableauWeight_of_add_ge n x a
                (hq b hb_mem).1 (hq b hb_mem).2]
        refine hwalk suf fun w hw ↦ ⟨add_ge_of_mem_vertices_step1 k suf hw, ?_⟩
        have htop := (snd_le_of_mem_vertices_latticeWalk suf hw).2
        have hjt : jtTarget n μ k =
            ((k : ℤ) + 1 + (μ.rowLen (n - 1 - (k : ℕ)) : ℤ), (n : ℤ)) := rfl
        rw [hjt] at htop
        exact htop
      have hw3 :
          latticeWalkWeight (factorialTableauWeight n x a) suf =
            latticeWalkWeight (factorialTableauWeight n x a) pi := by
        have hpi_eq :
            pi = (TauCeti.splitPrefix pi (step1Source_mem_vertices_jt hμ P k)).comp suf :=
          (TauCeti.splitPrefix_comp_splitSuffix pi (step1Source_mem_vertices_jt hμ P k)).symm
        have hpref_vert :
            ∀ {u₁ u₂ : ℤ × ℤ} (q : TauCeti.ArrowWalk latticeDigraph.AdjHom u₁ u₂),
              (∀ w ∈ q.vertices, w.1 = u₁.1) →
              latticeWalkWeight (factorialTableauWeight n x a) q = 1 := by
          intro u₁ u₂ q hq
          induction q with
          | nil => simp
          | @cons b c q' arr ih =>
            have hb_mem : b ∈ (q'.cons arr).vertices := by
              change b ∈ (TauCeti.ArrowWalk.cons q' arr).vertices
              rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact .inl (Quiver.Path.end_mem_vertices q')
            have hc_mem : c ∈ (q'.cons arr).vertices := Quiver.Path.end_mem_vertices (q'.cons arr)
            have hb1 : b.1 = u₁.1 := hq b hb_mem
            have hc1 : c.1 = u₁.1 := hq c hc_mem
            have hq' : ∀ w ∈ q'.vertices, w.1 = u₁.1 := fun w hw ↦ hq w (by
              rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact .inl hw)
            rw [latticeWalkWeight_cons, ih hq', one_mul, factorialTableauWeight_def]
            simp [show c.1 ≠ b.1 + 1 by omega]
        have hpref_one :
            latticeWalkWeight (factorialTableauWeight n x a)
              (TauCeti.splitPrefix pi (step1Source_mem_vertices_jt hμ P k)) = 1 := by
          refine hpref_vert _ fun w hw ↦ ?_
          have h1 := fst_le_of_mem_vertices_latticeWalk
            (TauCeti.splitPrefix pi (step1Source_mem_vertices_jt hμ P k)) hw
          have hjs : jtSource k = ((k : ℤ) + 1, (1 : ℤ)) := rfl
          have hs₁ : step1Source n k = ((k : ℤ) + 1, (n : ℤ) - (k : ℕ)) := rfl
          rw [hjs, hs₁] at h1
          dsimp only
          omega
        conv_rhs => rw [hpi_eq]
        rw [latticeWalkWeight_comp, hpref_one, one_mul]
      rw [hw1, hw2, hw3]
      -- Now evaluate `latticeWalkWeight (factorialTableauWeight n x a) pi` on `monoToWalkAux`.
      have hpi_mono :
          pi = monoToWalkAux ((k : ℤ) + 1) (μ.rowLen (n - 1 - (k : ℕ))) (n : ℤ) (by omega)
            (fun c ↦ (T.1 (n - 1 - (k : ℕ)) c.1 : ℤ) + 1)
            (fun _ ↦ by omega)
            (fun c ↦ by
              have := T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt)
              omega)
            (fun c₁ c₂ h ↦ by
              have := T.1.row_weak_of_le (Fin.mk_le_mk.mp h)
                (YoungDiagram.mem_iff_lt_rowLen.mpr c₂.isLt)
              omega) := by
        have hP_eq :
            P.1 k = latticeWalkEquivBox (1, 1) ((n : ℤ) + (μ.rowLen 0 : ℤ), (n : ℤ))
              (jtSource_mem_jtBox μ k) (jtTarget_mem_jtBox μ k)
              (boundedSSYTRowWalk T k) := rfl
        have hpi_walk : pi = boundedSSYTRowWalk T k := by
          dsimp only [pi]
          rw [hP_eq, Equiv.symm_apply_apply]
        exact hpi_walk
      rw [hpi_mono]
      have hmono_wt :
          ∀ (L : ℕ) (x₀ yTop : ℤ) (hy : 1 ≤ yTop) (t : Fin L → ℤ)
            (h1 : ∀ c, 1 ≤ t c) (h2 : ∀ c, t c ≤ yTop) (hm : ∀ c₁ c₂, c₁ ≤ c₂ → t c₁ ≤ t c₂),
            latticeWalkWeight (factorialTableauWeight n x a)
              (monoToWalkAux x₀ L yTop hy t h1 h2 hm) =
            ∏ c : Fin L,
              (x (t c) - a (x₀ + (c : ℤ) + t c - n)) := by
        intro L
        have hvert :
            ∀ {u₁ u₂ : ℤ × ℤ} (q : TauCeti.ArrowWalk latticeDigraph.AdjHom u₁ u₂),
              (∀ w ∈ q.vertices, w.1 = u₁.1) →
              latticeWalkWeight (factorialTableauWeight n x a) q = 1 := by
          intro u₁ u₂ q hq
          induction q with
          | nil => simp
          | @cons b c q' arr ih =>
            have hb_mem : b ∈ (q'.cons arr).vertices := by
              change b ∈ (TauCeti.ArrowWalk.cons q' arr).vertices
              rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact .inl (Quiver.Path.end_mem_vertices q')
            have hc_mem : c ∈ (q'.cons arr).vertices := Quiver.Path.end_mem_vertices (q'.cons arr)
            have hb1 : b.1 = u₁.1 := hq b hb_mem
            have hc1 : c.1 = u₁.1 := hq c hc_mem
            have hq' : ∀ w ∈ q'.vertices, w.1 = u₁.1 := fun w hw ↦ hq w (by
              rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact .inl hw)
            rw [latticeWalkWeight_cons, ih hq', one_mul, factorialTableauWeight_def]
            simp [show c.1 ≠ b.1 + 1 by omega]
        induction L with
        | zero =>
          intro x₀ yTop hy t h1 h2 hm
          rw [monoToWalkAux_zero', latticeWalkWeight_castTarget, Finset.univ_eq_empty,
            Finset.prod_empty]
          exact hvert _ fun w hw ↦ ((mem_vertices_vertWalk_iff _ _ _ _ _).mp hw).1
        | succ L ihL =>
          intro x₀ yTop hy t h1 h2 hm
          rw [monoToWalkAux_succ', latticeWalkWeight_castTarget, latticeWalkWeight_comp,
            latticeWalkWeight_comp]
          have hv2 :
              latticeWalkWeight (factorialTableauWeight n x a)
                (vertWalk (x₀ + (L : ℤ) + 1) (t (Fin.last L)) yTop (h2 (Fin.last L))) = 1 :=
            hvert _ fun w hw ↦ ((mem_vertices_vertWalk_iff _ _ _ _ _).mp hw).1
          have heast :
              latticeWalkWeight (factorialTableauWeight n x a)
                (eastStep (x₀ + (L : ℤ)) (t (Fin.last L))) =
                x (t (Fin.last L)) - a (x₀ + ((Fin.last L : Fin (L + 1)) : ℤ) +
                  t (Fin.last L) - n) := by
            rw [eastStep_def]
            simp [Fin.val_last]
          rw [hv2, mul_one, heast, ihL, Fin.prod_univ_castSucc]
          rfl
      rw [hmono_wt]
      rw [← Fin.prod_univ_eq_prod_range (fun c ↦
        x ((T.1 (n - 1 - (k : ℕ)) c : ℤ) + 1) -
          a (((T.1 (n - 1 - (k : ℕ)) c + c - (n - 1 - (k : ℕ)) : ℕ) : ℤ) + 1))]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hcell : (n - 1 - (k : ℕ), (c : ℕ)) ∈ μ :=
        YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt
      have hrow_le := T.1.le_entry hcell
      have hcast_idx :
          ((k : ℤ) + 1 + (c : ℤ) + ((T.1 (n - 1 - (k : ℕ)) c.1 : ℤ) + 1) - (n : ℤ)) =
            ((T.1 (n - 1 - (k : ℕ)) c.1 + c.1 - (n - 1 - (k : ℕ)) : ℕ) : ℤ) + 1 := by
        omega
      rw [hcast_idx]
    simp_rw [hstep1_agree]
    rw [← Equiv.prod_comp Fin.revPerm]
    have hrev :
        (∏ r : Fin n, ∏ c ∈ Finset.range (μ.rowLen (n - 1 - (Fin.rev r : ℕ))),
          (x ((T.1 (n - 1 - (Fin.rev r : ℕ)) c : ℤ) + 1) -
            a (((T.1 (n - 1 - (Fin.rev r : ℕ)) c + c -
              (n - 1 - (Fin.rev r : ℕ)) : ℕ) : ℤ) + 1))) =
        ∏ r : Fin n, ∏ c ∈ Finset.range (μ.rowLen r),
          (x ((T.1 r c : ℤ) + 1) - a (((T.1 r c + c - r : ℕ) : ℤ) + 1)) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hidx : n - 1 - (Fin.rev r : ℕ) = (r : ℕ) := by
        have := r.isLt; rw [Fin.val_rev]; omega
      revert hidx
      generalize n - 1 - (Fin.rev r : ℕ) = r'
      rintro rfl
      rfl
    simp only [Fin.revPerm_apply]
    have hcells := YoungDiagram.prod_cells_eq_prod_range μ hμ
      (fun p : ℕ × ℕ ↦ x ((T.1 p.1 p.2 : ℤ) + 1) - a (((T.1 p.1 p.2 + p.2 - p.1 : ℕ) : ℤ) + 1))
    dsimp only at hcells
    rw [hrev, Fin.prod_univ_eq_prod_range
        (fun r : ℕ ↦ ∏ c ∈ Finset.range (μ.rowLen r),
          (x ((T.1 r c : ℤ) + 1) - a (((T.1 r c + c - r : ℕ) : ℤ) + 1))),
      ← hcells]
    symm
    refine Finset.prod_bij (fun c _ ↦ c.1) (fun c _ ↦ c.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun c hc ↦ ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩) fun c _ ↦ ?_
    rfl
  calc
    factorialSchurPoly μ v a₀ *
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det
        = U.det * L.det := by rw [hdetU, hdetL]
    _ = L.det * U.det := by ring
    _ = (L * U).det := (Matrix.det_mul L U).symm
    _ = M.det := congrArg Matrix.det hLU
    _ = (Matrix.of fun i j : Fin n ↦
          fallingFactorialShift₁ (v i) a (μ.rowLen j + (n - 1 - (j : ℕ)))).det := hdetM

/-- **Factorial Schur bialternant formula (field-quotient form, `lines 262–268`)**:
over a field `K`, for pairwise distinct nodes `v : Fin n → K`, parameters `a : ℤ → K`, and
`μ.colLen 0 ≤ n`,
`S_μ(v | a₀) = det([(v_i | a)_1^{μ.rowLen j + n - 1 - j}]) / det(v_i^{n - 1 - j})`. -/
theorem factorialSchurPoly_eq_det_div_vandermonde {K : Type*} [Field K] {n : ℕ}
    (v : Fin n → K) (hv : Function.Injective v) (a : ℤ → K)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    let a₀ : ℕ → K := fun r ↦ a ((r : ℤ) + 1)
    factorialSchurPoly μ v a₀ =
      (Matrix.of fun i j : Fin n ↦
        fallingFactorialShift₁ (v i) a (μ.rowLen j + (n - 1 - (j : ℕ)))).det /
      (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det := by
  intro a₀
  let x : ℤ → K := fun k ↦ if h : 1 ≤ k ∧ k ≤ (n : ℤ) then v ⟨(k - 1).toNat, by omega⟩ else 0
  have hv_eq : (fun i : Fin n ↦ x ((i : ℤ) + 1)) = v := by
    ext i
    have hi : (i : ℕ) < n := i.isLt
    dsimp only [x]
    rw [dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (n : ℤ))]
    congr 1
    ext
    dsimp
    omega
  have hmul := factorialSchurPoly_mul_vandermonde_eq_det n μ hμ x a
  dsimp only at hmul
  simp_rw [congrFun hv_eq] at hmul
  have hvand :
      (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) :=
    det_vandermonde_lgv v
  have hne : (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - (j : ℕ))).det ≠ 0 := by
    rw [hvand]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr fun h ↦ hj.ne (hv h)
  rw [← hmul, mul_div_cancel_right₀ _ hne]

/-- Concrete non-vacuity witness on `Fin 2` over `ℚ` for
`factorialSchurPoly_eq_det_div_vandermonde` at `μ = (2, 1)`, `v = ![5, 2]`, and `a k = k`:
verifies `S_{(2, 1)}(5, 2 | 1, 2, …) = 24 / 3 = 8 ≠ 0`. -/
theorem factorialSchur_witness_fin_two :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    let v : Fin 2 → ℚ := ![5, 2]
    let a : ℤ → ℚ := fun k ↦ (k : ℚ)
    let a₀ : ℕ → ℚ := fun r ↦ a ((r : ℤ) + 1)
    factorialSchurPoly μ v a₀ =
        (Matrix.of fun i j : Fin 2 ↦
          fallingFactorialShift₁ (v i) a (μ.rowLen j + (2 - 1 - (j : ℕ)))).det /
        (Matrix.of fun i j : Fin 2 ↦ v i ^ (2 - 1 - (j : ℕ))).det ∧
      factorialSchurPoly μ v a₀ = 8 := by
  intro μ v a a₀
  have hμ : μ.colLen 0 ≤ 2 := by
    have hlen : μ.rowLens.length = 2 := YoungDiagram.rowLens_length_ofRowLens (by decide)
    rw [YoungDiagram.length_rowLens] at hlen
    exact hlen.le
  have hv : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | (change (5 : ℚ) = 2 at h; norm_num at h) |
        (change (2 : ℚ) = 5 at h; norm_num at h)
  have hdiv := factorialSchurPoly_eq_det_div_vandermonde v hv a μ hμ
  dsimp only at hdiv
  have hr0 : μ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have hr1 : μ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩
  have hff (y : ℚ) (k : ℕ) :
      fallingFactorialShift₁ y a k = ∏ r ∈ Finset.range k, (y - ((r : ℚ) + 1)) := by
    rw [fallingFactorialShift₁_eq_fallingFactorialShift, fallingFactorialShift_def]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [a]
  have hval :
      (Matrix.of fun i j : Fin 2 ↦
          fallingFactorialShift₁ (v i) a (μ.rowLen j + (2 - 1 - (j : ℕ)))).det /
        (Matrix.of fun i j : Fin 2 ↦ v i ^ (2 - 1 - (j : ℕ))).det = 8 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hr0, hr1, hff]
    change (((∏ r ∈ Finset.range (2 + (2 - 1 - 0)), ((5 : ℚ) - ((r : ℚ) + 1))) *
        ∏ r ∈ Finset.range (1 + (2 - 1 - 1)), ((2 : ℚ) - ((r : ℚ) + 1))) -
      ((∏ r ∈ Finset.range (1 + (2 - 1 - 1)), ((5 : ℚ) - ((r : ℚ) + 1))) *
        ∏ r ∈ Finset.range (2 + (2 - 1 - 0)), ((2 : ℚ) - ((r : ℚ) + 1)))) /
      ((5 : ℚ) ^ (2 - 1 - 0) * (2 : ℚ) ^ (2 - 1 - 1) -
        (5 : ℚ) ^ (2 - 1 - 1) * (2 : ℚ) ^ (2 - 1 - 0)) = 8
    norm_num [Finset.prod_range_succ]
  exact ⟨hdiv, hdiv.trans hval⟩

end FactorialWeight

end Papers.arxiv_2003_09215
