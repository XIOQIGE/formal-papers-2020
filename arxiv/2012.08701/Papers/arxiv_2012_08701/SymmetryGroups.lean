module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, and
David L. Darmofal, "Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation,
and Integration", arXiv:2012.08701, https://arxiv.org/abs/2012.08701. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, constructions, and theorems translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Papers.arxiv_2012_08701.ReferenceElements

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetry Groups and Orbital Classifications on Reference Elements (`arXiv:2012.08701`, Section 3)

Formalizes the finite symmetry groups, Euclidean actions, reference-domain invariance, and complete
symmetry-orbit enumerations with exact cardinalities for the tesseract, tetrahedral prism, and
pentatope from Section 3 of Frontin, Walters, Witherden, Lee, Williams,
and Darmofal, *Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and
Integration* (`main.tex`), together with odd-function integral
cancellation on the tesseract (`main.tex`, Section 5, line 682).

## Main declarations

* **Tesseract symmetries & 12 orbits** (`main.tex` lines 430–460):
  `Papers.«arxiv-2012.08701».card_tesseractSymGroup`, `Papers.«arxiv-2012.08701».tesseractSymAct`,
  `Papers.«arxiv-2012.08701».tesseractSymAct_one`, `Papers.«arxiv-2012.08701».tesseractSymAct_mul`,
  `Papers.«arxiv-2012.08701».tesseractSymAct_mem_refTesseract_iff`,
  `Papers.«arxiv-2012.08701».tesseractOrbit`,
  `Papers.«arxiv-2012.08701».tesseractOrbit1`..`Papers.«arxiv-2012.08701».tesseractOrbit12`,
  `Papers.«arxiv-2012.08701».card_tesseractOrbit1`..
  `Papers.«arxiv-2012.08701».card_tesseractOrbit12`,
  `Papers.«arxiv-2012.08701».setIntegral_refTesseract_eq_zero_of_odd`.
* **Tetrahedral prism symmetries & 10 orbits** (`main.tex` lines 501–531):
  `Papers.«arxiv-2012.08701».TetPrismSym`, `Papers.«arxiv-2012.08701».card_tetPrismSym`,
  `Papers.«arxiv-2012.08701».tetPrismSymAct`,
  `Papers.«arxiv-2012.08701».tetPrismSymAct_mem_refTetPrism_iff`,
  `Papers.«arxiv-2012.08701».tetPrismOrbit`,
  `Papers.«arxiv-2012.08701».tetPrismOrbit1`..`Papers.«arxiv-2012.08701».tetPrismOrbit10`,
  `Papers.«arxiv-2012.08701».card_tetPrismOrbit1`..`Papers.«arxiv-2012.08701».card_tetPrismOrbit10`.
* **Pentatope symmetries & 7 orbits** (`main.tex` lines 571–595):
  `Papers.«arxiv-2012.08701».card_pentatopeSymGroup`, `Papers.«arxiv-2012.08701».pentatopeSymAct`,
  `Papers.«arxiv-2012.08701».pentatopeSymAct_one`, `Papers.«arxiv-2012.08701».pentatopeSymAct_mul`,
  `Papers.«arxiv-2012.08701».pentatopeSymAct_mem_refPentatope_iff`,
  `Papers.«arxiv-2012.08701».pentatopeOrbit`,
  `Papers.«arxiv-2012.08701».pentatopeOrbit1`..`Papers.«arxiv-2012.08701».pentatopeOrbit7`,
  `Papers.«arxiv-2012.08701».card_pentatopeOrbit1`..
  `Papers.«arxiv-2012.08701».card_pentatopeOrbit7`.
* **Concrete non-vacuity witnesses**: `Papers.«arxiv-2012.08701».tesseractOrbit_witness`,
  `Papers.«arxiv-2012.08701».tetPrismOrbit_witness`,
  `Papers.«arxiv-2012.08701».pentatopeOrbit_witness`.

## Source correspondence

* `main.tex`, Section 3:
  - Subsection "Tesseract" (lines 430–460): `card_tesseractSymGroup` (`384`),
    `tesseractOrbit1`..`tesseractOrbit12` and `card_tesseractOrbit1`..`card_tesseractOrbit12`.
  - Subsection "Tetrahedral Prism" (lines 501–531): `card_tetPrismSym` (`48`),
    `tetPrismOrbit1`..`tetPrismOrbit10` and `card_tetPrismOrbit1`..`card_tetPrismOrbit10`.
  - Subsection "Pentatope" (lines 571–595): `card_pentatopeSymGroup` (`120`),
    `pentatopeOrbit1`..`pentatopeOrbit7` and `card_pentatopeOrbit1`..`card_pentatopeOrbit7`.
* `main.tex`, Section 5 (line 682):
  `setIntegral_refTesseract_eq_zero_of_odd`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set

namespace Papers.arxiv_2012_08701

/-! ### 1. Algebraic Orbit-Stabilizer Counting on `Fin n → ℝ` -/

section PermOrbitHelpers

/-- Orbit of a tuple `v : Fin n → ℝ` under coordinate permutations `σ : Equiv.Perm (Fin n)` via
`(σ ↦ v ∘ σ⁻¹)`. -/
def permTupleOrbit {n : ℕ} (v : Fin n → ℝ) : Finset (Fin n → ℝ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ fun i : Fin n ↦ v (σ⁻¹ i)

@[simp, grind =]
theorem mem_permTupleOrbit_iff {n : ℕ} {v w : Fin n → ℝ} :
    w ∈ permTupleOrbit v ↔ ∃ σ : Equiv.Perm (Fin n), w = fun i ↦ v (σ⁻¹ i) := by
  simp only [permTupleOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨σ, h.symm⟩, fun ⟨σ, h⟩ ↦ ⟨σ, h.symm⟩⟩

theorem self_mem_permTupleOrbit {n : ℕ} (v : Fin n → ℝ) : v ∈ permTupleOrbit v :=
  mem_permTupleOrbit_iff.mpr ⟨1, funext fun i ↦ by rw [inv_one, Equiv.Perm.one_apply]⟩

/-- Stabilizer subgroup cardinality formula: `|permTupleOrbit v| * |Stab(v)| = n!`. -/
theorem card_permTupleOrbit_mul_stabilizer {n : ℕ} (v : Fin n → ℝ) :
    (permTupleOrbit v).card *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (fun i ↦ v (σ⁻¹ i)) = v).card =
      n.factorial := by
  let act : Equiv.Perm (Fin n) → (Fin n → ℝ) := fun σ i ↦ v (σ⁻¹ i)
  have hact_mul : ∀ σ τ : Equiv.Perm (Fin n), ∀ i : Fin n,
      act (σ * τ) i = act τ (σ⁻¹ i) := fun σ τ i ↦ by
    dsimp only [act]
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
  have hfiber : ∀ w ∈ permTupleOrbit v,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ act σ = w).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ act τ = v).card := by
    intro w hw
    rcases mem_permTupleOrbit_iff.mp hw with ⟨σ₀, rfl⟩
    refine Finset.card_bij (fun σ _ ↦ σ₀⁻¹ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ?_)
    · rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
      have hi : act σ (σ₀ i) = v (σ₀⁻¹ (σ₀ i)) := congrFun hσ.2 (σ₀ i)
      have hinv : σ₀⁻¹ (σ₀ i) = i := by rw [σ₀.inv_def, σ₀.symm_apply_apply]
      rw [hinv] at hi
      have hm := hact_mul σ₀⁻¹ σ i
      rw [inv_inv] at hm
      exact hm.trans hi
    · rw [Finset.mem_filter] at hτ
      refine ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩, by simp⟩
      have hi := congrFun hτ.2 (σ₀⁻¹ i)
      exact (hact_mul σ₀ τ i).trans hi
  have hpart := Finset.card_eq_sum_card_image act Finset.univ
  change Fintype.card (Equiv.Perm (Fin n)) = ∑ w ∈ permTupleOrbit v, _ at hpart
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Fintype.card_perm,
    Fintype.card_fin] at hpart
  exact hpart.symm

/-- Stabilizer equivalence: `(fun i ↦ v (σ⁻¹ i)) = v` iff `∀ i, v (σ i) = v i`. -/
private lemma perm_fix_inv_iff {n : ℕ} {v : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} :
    ((fun i ↦ v (σ⁻¹ i)) = v) ↔ ∀ i : Fin n, v (σ i) = v i := by
  constructor
  · intro h i
    have hi : v (σ⁻¹ (σ i)) = v (σ i) := congrFun h (σ i)
    have hinv : σ⁻¹ (σ i) = i := by rw [σ.inv_def, σ.symm_apply_apply]
    rw [hinv] at hi
    exact hi.symm
  · intro h
    ext i
    have hi : v (σ (σ⁻¹ i)) = v (σ⁻¹ i) := h (σ⁻¹ i)
    have happ : σ (σ⁻¹ i) = i := by rw [σ.inv_def, σ.apply_symm_apply]
    rw [happ] at hi
    exact hi.symm

/-- Compute the stabilizer size of `v : Fin n → ℝ` from an integer pattern `pat : Fin n → ℕ`
satisfying `v i = v j ↔ pat i = pat j`. -/
theorem card_permTupleOrbit_of_pat {n : ℕ} (v : Fin n → ℝ) (pat : Fin n → ℕ)
    (hpat : ∀ i j : Fin n, v i = v j ↔ pat i = pat j) :
    (permTupleOrbit v).card *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, pat (σ i) = pat i).card =
      n.factorial := by
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (fun i ↦ v (σ⁻¹ i)) = v) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, pat (σ i) = pat i := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, perm_fix_inv_iff, hpat]
  rw [← hfilt]
  exact card_permTupleOrbit_mul_stabilizer v

/-- Algebraic formula for the number of permutations `σ : Equiv.Perm (Fin n)` preserving a pattern
`pat : Fin n → ℕ`, computed recursively by peeling off coordinate `0` via
`Equiv.Perm.decomposeFin`. -/
def patStabCount : ∀ n : ℕ, (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, pat =>
      (∑ p : Fin (n + 1), if pat p = pat 0 then 1 else 0) * patStabCount n (fun x ↦ pat x.succ)

/-- If `pat p = pat 0`, then `Equiv.swap 0 p` preserves `pat` at every index. -/
private lemma pat_swap_zero {n : ℕ} (pat : Fin (n + 1) → ℕ) {p : Fin (n + 1)}
    (hp : pat p = pat 0) (x : Fin (n + 1)) : pat (Equiv.swap 0 p x) = pat x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [Equiv.swap_apply_left]; exact hp
  · by_cases hxp : x = p
    · subst hxp; rw [Equiv.swap_apply_right]; exact hp.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxp]

/-- Exact stabilizer cardinality theorem: the number of `σ : Equiv.Perm (Fin n)` satisfying
`∀ i, pat (σ i) = pat i` equals `patStabCount n pat`. -/
theorem card_perm_stab_eq_patStabCount :
    ∀ (n : ℕ) (pat : Fin n → ℕ),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, pat (σ i) = pat i).card =
        patStabCount n pat
  | 0, pat => by
      have hcard : Fintype.card (Equiv.Perm (Fin 0)) = 1 := by simp
      have hflt : (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) ↦
          ∀ i : Fin 0, pat (σ i) = pat i) = Finset.univ := by
        ext σ; simp
      rw [hflt, Finset.card_univ, hcard]; rfl
  | n + 1, pat => by
      let Pset : Finset (Fin (n + 1)) := Finset.univ.filter fun p ↦ pat p = pat 0
      let Eset : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter fun e ↦ ∀ x : Fin n, pat (e x).succ = pat x.succ
      have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
            ∀ i : Fin (n + 1), pat (σ i) = pat i).card = (Pset ×ˢ Eset).card := by
        symm
        refine Finset.card_bij
          (fun pe _ ↦ Equiv.Perm.decomposeFin.symm pe)
          (fun pe hpe ↦ ?_)
          (fun _ _ _ _ heq ↦ Equiv.Perm.decomposeFin.symm.injective heq)
          (fun σ hσ ↦ ⟨Equiv.Perm.decomposeFin σ, ?_, Equiv.Perm.decomposeFin.symm_apply_apply σ⟩)
        · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hpe
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          refine Fin.cases ?_ (fun x ↦ ?_) i
          · rw [Equiv.Perm.decomposeFin_symm_apply_zero]; exact hpe.1.2
          · rw [Equiv.Perm.decomposeFin_symm_apply_succ, pat_swap_zero pat hpe.1.2]
            exact hpe.2.2 x
        · rw [Finset.mem_filter] at hσ
          let pe := Equiv.Perm.decomposeFin σ
          have hσ_eq : σ = Equiv.Perm.decomposeFin.symm pe :=
            (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm
          have hp : pat pe.1 = pat 0 := by
            have h0 := hσ.2 0
            rw [hσ_eq, Equiv.Perm.decomposeFin_symm_apply_zero] at h0
            exact h0
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, hp⟩, ⟨Finset.mem_univ _, fun x ↦ ?_⟩⟩
          have hx := hσ.2 x.succ
          rw [hσ_eq, Equiv.Perm.decomposeFin_symm_apply_succ, pat_swap_zero pat hp] at hx
          exact hx
      have hPcard : Pset.card = ∑ p : Fin (n + 1), if pat p = pat 0 then 1 else 0 :=
        Finset.card_filter _ _
      rw [hbij, Finset.card_product, hPcard, card_perm_stab_eq_patStabCount n (fun x ↦ pat x.succ)]
      rfl

/-- Closed-form unfold of `patStabCount 4 pat` as a product of 4 small sums (`norm_num`-computable
in milliseconds!). -/
private lemma patStabCount_four (pat : Fin 4 → ℕ) :
    patStabCount 4 pat =
      ((if pat 0 = pat 0 then 1 else 0) + (if pat 1 = pat 0 then 1 else 0) +
        (if pat 2 = pat 0 then 1 else 0) + (if pat 3 = pat 0 then 1 else 0)) *
      (((if pat 1 = pat 1 then 1 else 0) + (if pat 2 = pat 1 then 1 else 0) +
        (if pat 3 = pat 1 then 1 else 0)) *
      (((if pat 2 = pat 2 then 1 else 0) + (if pat 3 = pat 2 then 1 else 0)) *
      ((if pat 3 = pat 3 then 1 else 0) * 1))) := by
  dsimp only [patStabCount]
  rw [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
  rfl

/-- Closed-form unfold of `patStabCount 5 pat` as a product of 5 small sums (`norm_num`-computable
in milliseconds!). -/
private lemma patStabCount_five (pat : Fin 5 → ℕ) :
    patStabCount 5 pat =
      ((if pat 0 = pat 0 then 1 else 0) + (if pat 1 = pat 0 then 1 else 0) +
        (if pat 2 = pat 0 then 1 else 0) + (if pat 3 = pat 0 then 1 else 0) +
        (if pat 4 = pat 0 then 1 else 0)) *
      (((if pat 1 = pat 1 then 1 else 0) + (if pat 2 = pat 1 then 1 else 0) +
        (if pat 3 = pat 1 then 1 else 0) + (if pat 4 = pat 1 then 1 else 0)) *
      (((if pat 2 = pat 2 then 1 else 0) + (if pat 3 = pat 2 then 1 else 0) +
        (if pat 4 = pat 2 then 1 else 0)) *
      (((if pat 3 = pat 3 then 1 else 0) + (if pat 4 = pat 3 then 1 else 0)) *
      ((if pat 4 = pat 4 then 1 else 0) * 1)))) := by
  dsimp only [patStabCount]
  rw [Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one]
  rfl

end PermOrbitHelpers

/-! ### 2. Tesseract Symmetry Group (`|G| = 384`) and 12 Orbits (`main.tex` lines 430–460) -/

section TesseractSymmetries

/-- The hyperoctahedral symmetry group `SignedPerm 4` of the reference tesseract has order `384`
(`main.tex` line 430). -/
theorem card_tesseractSymGroup : Fintype.card (SignedPerm 4) = 384 := by
  rw [SignedPerm.card_eq]
  norm_num [Nat.factorial]

/-- Action of `g : SignedPerm 4` on `x : EuclideanSpace ℝ (Fin 4)` by signed coordinate
permutation: `(g • x)_i = (if g.sign (g.perm⁻¹ i) then -1 else 1) * x (g.perm⁻¹ i)`. -/
def tesseractSymAct (g : SignedPerm 4) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  toLp2 fun i : Fin 4 ↦
    (if g.sign (g.perm⁻¹ i) then (-1 : ℝ) else 1) * x (g.perm⁻¹ i)

theorem tesseractSymAct_def (g : SignedPerm 4) (x : EuclideanSpace ℝ (Fin 4)) :
    tesseractSymAct g x =
      toLp2 fun i : Fin 4 ↦
        (if g.sign (g.perm⁻¹ i) then (-1 : ℝ) else 1) * x (g.perm⁻¹ i) := rfl

@[simp, grind =]
theorem tesseractSymAct_apply (g : SignedPerm 4) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    tesseractSymAct g x i =
      (if g.sign (g.perm⁻¹ i) then (-1 : ℝ) else 1) * x (g.perm⁻¹ i) := rfl

@[simp]
theorem tesseractSymAct_one (x : EuclideanSpace ℝ (Fin 4)) :
    tesseractSymAct 1 x = x := by
  ext i
  rw [tesseractSymAct_apply, SignedPerm.one_perm, inv_one, Equiv.Perm.one_apply,
    SignedPerm.one_sign]
  simp

/-- Group-action law `tesseractSymAct (g * h) x = tesseractSymAct g (tesseractSymAct h x)`. -/
theorem tesseractSymAct_mul (g h : SignedPerm 4) (x : EuclideanSpace ℝ (Fin 4)) :
    tesseractSymAct (g * h) x = tesseractSymAct g (tesseractSymAct h x) := by
  ext i
  simp only [tesseractSymAct_apply, SignedPerm.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply,
    SignedPerm.mul_sign]
  have hcancel : h.perm (h.perm⁻¹ (g.perm⁻¹ i)) = g.perm⁻¹ i := by
    rw [h.perm.inv_def, h.perm.apply_symm_apply]
  rw [hcancel]
  cases g.sign (g.perm⁻¹ i) <;> cases h.sign (h.perm⁻¹ (g.perm⁻¹ i)) <;> simp

/-- Every hyperoctahedral symmetry preserves `refTesseract = [-1, 1]^4`. -/
theorem tesseractSymAct_mem_refTesseract_iff (g : SignedPerm 4) (x : EuclideanSpace ℝ (Fin 4)) :
    tesseractSymAct g x ∈ refTesseract ↔ x ∈ refTesseract := by
  simp only [mem_refTesseract_iff]
  constructor
  · intro h i
    have hi := h (g.perm i)
    have hinv : g.perm⁻¹ (g.perm i) = i := by rw [g.perm.inv_def, g.perm.symm_apply_apply]
    rw [tesseractSymAct_apply, hinv] at hi
    cases hsg : g.sign i
    · simp only [hsg, Bool.false_eq_true, ↓reduceIte, one_mul] at hi
      exact hi
    · simp only [hsg, ↓reduceIte, neg_one_mul] at hi ⊢
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  · intro h i
    have hi := h (g.perm⁻¹ i)
    rw [tesseractSymAct_apply]
    cases hsg : g.sign (g.perm⁻¹ i)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact hi
    · simp only [↓reduceIte, neg_one_mul] at hi ⊢
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

/-- The `SignedPerm 4`-orbit `\chi(x)` of a point `x : EuclideanSpace ℝ (Fin 4)` (`main.tex`
line 430). -/
def tesseractOrbit (x : EuclideanSpace ℝ (Fin 4)) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  Finset.univ.image fun g : SignedPerm 4 ↦ tesseractSymAct g x

@[simp, grind =]
theorem mem_tesseractOrbit_iff {x y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ tesseractOrbit x ↔ ∃ g : SignedPerm 4, tesseractSymAct g x = y := by
  simp [tesseractOrbit]

theorem self_mem_tesseractOrbit (x : EuclideanSpace ℝ (Fin 4)) : x ∈ tesseractOrbit x :=
  mem_tesseractOrbit_iff.mpr ⟨1, tesseractSymAct_one x⟩

theorem tesseractOrbit_subset_refTesseract {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ refTesseract) :
    (tesseractOrbit x : Set (EuclideanSpace ℝ (Fin 4))) ⊆ refTesseract := by
  intro y hy
  rcases mem_tesseractOrbit_iff.mp hy with ⟨g, rfl⟩
  exact (tesseractSymAct_mem_refTesseract_iff g x).mpr hx

/-- Orbit-stabilizer counting formula for `tesseractOrbit (toLp2 v)` on nonnegative coordinates
`0 ≤ v i` with integer tag pattern `pat : Fin 4 → ℕ` (`pat i = 0 ↔ v i = 0`). -/
private theorem card_tesseractOrbit_of_pat (v : Fin 4 → ℝ) (hv : ∀ i : Fin 4, 0 ≤ v i)
    (pat : Fin 4 → ℕ)
    (hpat : ∀ i j : Fin 4, v i = v j ↔ pat i = pat j)
    (hz : ∀ i : Fin 4, v i = 0 ↔ pat i = 0) :
    (tesseractOrbit (toLp2 v)).card *
      (patStabCount 4 pat *
        2 ^ ((if pat 0 = 0 then 1 else 0) + (if pat 1 = 0 then 1 else 0) +
          (if pat 2 = 0 then 1 else 0) + (if pat 3 = 0 then 1 else 0))) = 384 := by
  let x := toLp2 v
  have hstab_eq : ∀ g₀ h : SignedPerm 4,
      (tesseractSymAct h x = tesseractSymAct g₀ x) ↔ tesseractSymAct (g₀⁻¹ * h) x = x := by
    intro g₀ h
    constructor
    · intro heq
      calc tesseractSymAct (g₀⁻¹ * h) x
          = tesseractSymAct g₀⁻¹ (tesseractSymAct h x) := tesseractSymAct_mul g₀⁻¹ h x
        _ = tesseractSymAct g₀⁻¹ (tesseractSymAct g₀ x) := by rw [heq]
        _ = tesseractSymAct (g₀⁻¹ * g₀) x := (tesseractSymAct_mul g₀⁻¹ g₀ x).symm
        _ = x := by simp
    · intro heq
      calc tesseractSymAct h x
          = tesseractSymAct (g₀ * (g₀⁻¹ * h)) x := by simp
        _ = tesseractSymAct g₀ (tesseractSymAct (g₀⁻¹ * h) x) := tesseractSymAct_mul g₀ _ x
        _ = tesseractSymAct g₀ x := by rw [heq]
  have hpart := Finset.card_eq_sum_card_image (fun g : SignedPerm 4 ↦ tesseractSymAct g x)
    Finset.univ
  change Fintype.card (SignedPerm 4) = ∑ y ∈ tesseractOrbit x, _ at hpart
  have hfiber : ∀ y ∈ tesseractOrbit x,
      (Finset.univ.filter fun h : SignedPerm 4 ↦ tesseractSymAct h x = y).card =
        (Finset.univ.filter fun k : SignedPerm 4 ↦ tesseractSymAct k x = x).card := by
    intro y hy
    rcases mem_tesseractOrbit_iff.mp hy with ⟨g₀, rfl⟩
    refine Finset.card_bij (fun h _ ↦ g₀⁻¹ * h) (fun h hh ↦ ?_)
      (fun _ _ _ _ heq ↦ mul_left_cancel heq)
      (fun k hk ↦ ⟨g₀ * k, ?_, by simp⟩)
    · rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_univ _, (hstab_eq g₀ h).mp hh.2⟩
    · rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, (hstab_eq g₀ (g₀ * k)).mpr (by simpa using hk.2)⟩
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, card_tesseractSymGroup] at hpart
  let Pset : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ ∀ i : Fin 4, pat (σ i) = pat i
  let Sset : Finset (Fin 4 → Bool) :=
    Finset.univ.filter fun s : Fin 4 → Bool ↦ ∀ i : Fin 4, s i = true → pat i = 0
  have hbij : (Finset.univ.filter fun g : SignedPerm 4 ↦ tesseractSymAct g x = x).card =
      (Pset ×ˢ Sset).card := by
    refine Finset.card_bij (fun g _ ↦ (g.perm, g.sign)) (fun g hg ↦ ?_)
      (fun g₁ _ g₂ _ heq ↦ SignedPerm.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2)
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, ?_, rfl⟩)
    · rw [Finset.mem_filter] at hg
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i ↦ ?_⟩, ⟨Finset.mem_univ _, fun i hsi ↦ ?_⟩⟩
      · have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u (g.perm i)) hg.2
        have hinv : g.perm⁻¹ (g.perm i) = i := by rw [g.perm.inv_def, g.perm.symm_apply_apply]
        dsimp only [x] at hi
        rw [tesseractSymAct_apply, toLp2_apply, toLp2_apply, hinv] at hi
        have hvi : v i = v (g.perm i) := by
          cases hsg : g.sign i
          · simp only [hsg, Bool.false_eq_true, ↓reduceIte, one_mul] at hi; exact hi
          · simp only [hsg, ↓reduceIte, neg_one_mul] at hi
            linarith [hv i, hv (g.perm i)]
        exact (hpat (g.perm i) i).mp hvi.symm
      · dsimp only at hsi
        have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u (g.perm i)) hg.2
        have hinv : g.perm⁻¹ (g.perm i) = i := by rw [g.perm.inv_def, g.perm.symm_apply_apply]
        dsimp only [x] at hi
        rw [tesseractSymAct_apply, toLp2_apply, toLp2_apply, hinv, hsi] at hi
        simp only [↓reduceIte, neg_one_mul] at hi
        exact (hz i).mp (by linarith [hv i, hv (g.perm i)])
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext j
      dsimp only [x]
      rw [tesseractSymAct_apply, toLp2_apply, toLp2_apply]
      have hvj : v (p.1⁻¹ j) = v j := by
        have h := (hpat (p.1 (p.1⁻¹ j)) (p.1⁻¹ j)).mpr (hp.1.2 (p.1⁻¹ j))
        have happ : p.1 (p.1⁻¹ j) = j := by rw [p.1.inv_def, p.1.apply_symm_apply]
        rw [happ] at h
        exact h.symm
      change (if p.2 (p.1⁻¹ j) = true then (-1 : ℝ) else 1) * v (p.1⁻¹ j) = v j
      cases hsg : p.2 (p.1⁻¹ j)
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hvj]
      · have hv0 : v (p.1⁻¹ j) = 0 := (hz _).mpr (hp.2.2 _ hsg)
        simp only [↓reduceIte, hv0, mul_zero, ← hvj]
  have hScard : Sset.card =
      2 ^ ((if pat 0 = 0 then 1 else 0) + (if pat 1 = 0 then 1 else 0) +
        (if pat 2 = 0 then 1 else 0) + (if pat 3 = 0 then 1 else 0)) := by
    let Zset := Finset.univ.filter fun i : Fin 4 ↦ pat i = 0
    have hS_eq : Sset = Fintype.piFinset (fun i : Fin 4 ↦
        if pat i = 0 then ({false, true} : Finset Bool) else {false}) := by
      ext s
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hs i
        by_cases hzi : pat i = 0
        · simp only [hzi, ↓reduceIte]; cases s i <;> simp
        · simp only [hzi, ↓reduceIte, Finset.mem_singleton]
          cases hsi : s i
          · rfl
          · exact absurd (hs i hsi) hzi
      · intro hs i hsi
        have hi := hs i
        by_cases hzi : pat i = 0
        · exact hzi
        · simp only [hzi, ↓reduceIte, Finset.mem_singleton] at hi
          rw [hsi] at hi; cases hi
    rw [hS_eq, Fintype.card_piFinset]
    have hcard_i : ∀ i : Fin 4,
        (if pat i = 0 then ({false, true} : Finset Bool) else {false}).card =
          if i ∈ Zset then 2 else 1 := by
      intro i
      simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : pat i = 0 <;> simp [h0]
    simp_rw [hcard_i, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hZ_filt : Finset.univ.filter (fun x ↦ x ∈ Zset) = Zset := by ext i; simp
    have hZ_card : Zset.card =
        (if pat 0 = 0 then 1 else 0) + (if pat 1 = 0 then 1 else 0) +
          (if pat 2 = 0 then 1 else 0) + (if pat 3 = 0 then 1 else 0) := by
      dsimp only [Zset]
      rw [Finset.card_filter, Fin.sum_univ_four]
    rw [hZ_filt, hZ_card]
  have hPcard : Pset.card = patStabCount 4 pat := card_perm_stab_eq_patStabCount 4 pat
  rw [hbij, Finset.card_product, hPcard, hScard] at hpart
  exact hpart.symm

/-- Tesseract symmetry orbit `S_1 = {(0, 0, 0, 0)}` (`main.tex` line 433). -/
def tesseractOrbit1 : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![0, 0, 0, 0])

/-- Tesseract symmetry orbit `S_2(α) = χ(α, 0, 0, 0)` (`main.tex` line 434). -/
def tesseractOrbit2 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, 0, 0, 0])

/-- Tesseract symmetry orbit `S_3(α) = χ(α, α, 0, 0)` (`main.tex` line 435). -/
def tesseractOrbit3 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, α, 0, 0])

/-- Tesseract symmetry orbit `S_4(α, β) = χ(α, β, 0, 0)` (`main.tex` line 436). -/
def tesseractOrbit4 (α β : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, β, 0, 0])

/-- Tesseract symmetry orbit `S_5(α) = χ(α, α, α, 0)` (`main.tex` line 437). -/
def tesseractOrbit5 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, α, α, 0])

/-- Tesseract symmetry orbit `S_6(α, β) = χ(α, α, β, 0)` (`main.tex` line 438). -/
def tesseractOrbit6 (α β : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, α, β, 0])

/-- Tesseract symmetry orbit `S_7(α, β, γ) = χ(α, β, γ, 0)` (`main.tex` line 439). -/
def tesseractOrbit7 (α β γ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, β, γ, 0])

/-- Tesseract symmetry orbit `S_8(α) = χ(α, α, α, α)` (`main.tex` line 440). -/
def tesseractOrbit8 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, α, α, α])

/-- Tesseract symmetry orbit `S_9(α, β) = χ(α, α, α, β)` (`main.tex` line 441). -/
def tesseractOrbit9 (α β : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, α, α, β])

/-- Tesseract symmetry orbit `S_{10}(α, β) = χ(α, α, β, β)` (`main.tex` line 442). -/
def tesseractOrbit10 (α β : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, α, β, β])

/-- Tesseract symmetry orbit `S_{11}(α, β, γ) = χ(α, α, β, γ)` (`main.tex` line 443). -/
def tesseractOrbit11 (α β γ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, α, β, γ])

/-- Tesseract symmetry orbit `S_{12}(α, β, γ, δ) = χ(α, β, γ, δ)` (`main.tex` line 444). -/
def tesseractOrbit12 (α β γ δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tesseractOrbit (toLp2 ![α, β, γ, δ])

/-- Exact cardinality `|S_1| = 1` (`main.tex` line 448). -/
theorem card_tesseractOrbit1 : tesseractOrbit1.card = 1 := by
  have h := card_tesseractOrbit_of_pat ![0, 0, 0, 0]
    (fun i ↦ by fin_cases i <;> norm_num) ![0, 0, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i ↦ by fin_cases i <;> simp)
  rw [patStabCount_four, ← tesseractOrbit1] at h
  norm_num at h; exact h

/-- Exact cardinality `|S_2(α)| = 8` for `0 < α` (`main.tex` line 449). -/
theorem card_tesseractOrbit2 {α : ℝ} (hα : 0 < α) : (tesseractOrbit2 α).card = 8 := by
  rw [tesseractOrbit2]
  have h := card_tesseractOrbit_of_pat ![α, 0, 0, 0]
    (fun i ↦ by fin_cases i <;> simp [hα.le]) ![1, 0, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hα.ne', hα.ne])
    (fun i ↦ by fin_cases i <;> simp [hα.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_3(α)| = 24` for `0 < α` (`main.tex` line 450). -/
theorem card_tesseractOrbit3 {α : ℝ} (hα : 0 < α) : (tesseractOrbit3 α).card = 24 := by
  rw [tesseractOrbit3]
  have h := card_tesseractOrbit_of_pat ![α, α, 0, 0]
    (fun i ↦ by fin_cases i <;> simp [hα.le]) ![1, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hα.ne', hα.ne])
    (fun i ↦ by fin_cases i <;> simp [hα.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_4(α, β)| = 48` for `0 < α`, `0 < β`, `α ≠ β` (`main.tex` line 451). -/
theorem card_tesseractOrbit4 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    (tesseractOrbit4 α β).card = 48 := by
  rw [tesseractOrbit4]
  have h := card_tesseractOrbit_of_pat ![α, β, 0, 0]
    (fun i ↦ by fin_cases i <;> simp [hα.le, hβ.le]) ![1, 2, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hα.ne', hα.ne, hβ.ne', hβ.ne, hαβ, hαβ.symm])
    (fun i ↦ by fin_cases i <;> simp [hα.ne', hβ.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_5(α)| = 32` for `0 < α` (`main.tex` line 452). -/
theorem card_tesseractOrbit5 {α : ℝ} (hα : 0 < α) : (tesseractOrbit5 α).card = 32 := by
  rw [tesseractOrbit5]
  have h := card_tesseractOrbit_of_pat ![α, α, α, 0]
    (fun i ↦ by fin_cases i <;> simp [hα.le]) ![1, 1, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hα.ne', hα.ne])
    (fun i ↦ by fin_cases i <;> simp [hα.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_6(α, β)| = 96` for `0 < α`, `0 < β`, `α ≠ β` (`main.tex` line 453). -/
theorem card_tesseractOrbit6 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    (tesseractOrbit6 α β).card = 96 := by
  rw [tesseractOrbit6]
  have h := card_tesseractOrbit_of_pat ![α, α, β, 0]
    (fun i ↦ by fin_cases i <;> simp [hα.le, hβ.le]) ![1, 1, 2, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hα.ne', hα.ne, hβ.ne', hβ.ne, hαβ, hαβ.symm])
    (fun i ↦ by fin_cases i <;> simp [hα.ne', hβ.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_7(α, β, γ)| = 192` for pairwise distinct `0 < α, β, γ` (`main.tex`
line 454). -/
theorem card_tesseractOrbit7 {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) :
    (tesseractOrbit7 α β γ).card = 192 := by
  rw [tesseractOrbit7]
  have h := card_tesseractOrbit_of_pat ![α, β, γ, 0]
    (fun i ↦ by fin_cases i <;> simp [hα.le, hβ.le, hγ.le]) ![1, 2, 3, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hα.ne', hα.ne, hβ.ne', hβ.ne, hγ.ne', hγ.ne,
        hαβ, hαβ.symm, hαγ, hαγ.symm, hβγ, hβγ.symm])
    (fun i ↦ by fin_cases i <;> simp [hα.ne', hβ.ne', hγ.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_8(α)| = 16` for `0 < α` (`main.tex` line 455). -/
theorem card_tesseractOrbit8 {α : ℝ} (hα : 0 < α) : (tesseractOrbit8 α).card = 16 := by
  rw [tesseractOrbit8]
  have h := card_tesseractOrbit_of_pat ![α, α, α, α]
    (fun i ↦ by fin_cases i <;> simp [hα.le]) ![1, 1, 1, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i ↦ by fin_cases i <;> simp [hα.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_9(α, β)| = 64` for `0 < α`, `0 < β`, `α ≠ β` (`main.tex` line 456). -/
theorem card_tesseractOrbit9 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    (tesseractOrbit9 α β).card = 64 := by
  rw [tesseractOrbit9]
  have h := card_tesseractOrbit_of_pat ![α, α, α, β]
    (fun i ↦ by fin_cases i <;> simp [hα.le, hβ.le]) ![1, 1, 1, 2]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hαβ, hαβ.symm])
    (fun i ↦ by fin_cases i <;> simp [hα.ne', hβ.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_{10}(α, β)| = 96` for `0 < α`, `0 < β`, `α ≠ β` (`main.tex` line 457). -/
theorem card_tesseractOrbit10 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    (tesseractOrbit10 α β).card = 96 := by
  rw [tesseractOrbit10]
  have h := card_tesseractOrbit_of_pat ![α, α, β, β]
    (fun i ↦ by fin_cases i <;> simp [hα.le, hβ.le]) ![1, 1, 2, 2]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hαβ, hαβ.symm])
    (fun i ↦ by fin_cases i <;> simp [hα.ne', hβ.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_{11}(α, β, γ)| = 192` for pairwise distinct `0 < α, β, γ` (`main.tex`
line 458). -/
theorem card_tesseractOrbit11 {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) :
    (tesseractOrbit11 α β γ).card = 192 := by
  rw [tesseractOrbit11]
  have h := card_tesseractOrbit_of_pat ![α, α, β, γ]
    (fun i ↦ by fin_cases i <;> simp [hα.le, hβ.le, hγ.le]) ![1, 1, 2, 3]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hαγ, hαγ.symm, hβγ, hβγ.symm])
    (fun i ↦ by fin_cases i <;> simp [hα.ne', hβ.ne', hγ.ne'])
  rw [patStabCount_four] at h
  norm_num at h; omega

/-- Exact cardinality `|S_{12}(α, β, γ, δ)| = 384` for pairwise distinct `0 < α, β, γ, δ`
(`main.tex` line 459). -/
theorem card_tesseractOrbit12 {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαδ : α ≠ δ) (hβγ : β ≠ γ) (hβδ : β ≠ δ) (hγδ : γ ≠ δ) :
    (tesseractOrbit12 α β γ δ).card = 384 := by
  rw [tesseractOrbit12]
  have h := card_tesseractOrbit_of_pat ![α, β, γ, δ]
    (fun i ↦ by fin_cases i <;> simp [hα.le, hβ.le, hγ.le, hδ.le]) ![1, 2, 3, 4]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hαγ, hαγ.symm, hαδ, hαδ.symm, hβγ, hβγ.symm, hβδ, hβδ.symm,
        hγδ, hγδ.symm])
    (fun i ↦ by fin_cases i <;> simp [hα.ne', hβ.ne', hγ.ne', hδ.ne'])
  rw [patStabCount_four] at h
  norm_num at h; exact h

/-- Odd functions (`f (-x) = -f x`) integrate to `0` over `refTesseract = [-1, 1]^4` (`main.tex`
Section 5, line 682). -/
theorem setIntegral_refTesseract_eq_zero_of_odd {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ∀ x : EuclideanSpace ℝ (Fin 4), f (-x) = -f x) :
    ∫ x in refTesseract, f x = 0 := by
  have hneg_pre : Neg.neg ⁻¹' refTesseract = refTesseract := by
    ext x; simp only [Set.mem_preimage, mem_refTesseract_iff, PiLp.neg_apply]
    exact ⟨fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
      fun h i ↦ ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      volume volume := Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin 4))).isClosedEmbedding.measurableEmbedding
  have hmap : ∫ x in refTesseract, f (-x) = ∫ x in refTesseract, f x := by
    have h1 := hmp.setIntegral_preimage_emb hemb f refTesseract
    rwa [hneg_pre] at h1
  have hneg_int : ∫ x in refTesseract, f (-x) = -∫ x in refTesseract, f x := by
    simp_rw [hf]
    exact integral_neg f
  linarith

end TesseractSymmetries

/-! ### 3. Tetrahedral Prism Symmetry Group (`|G| = 48`) and 10 Orbits (`main.tex` lines 501–531) -/

section TetPrismSymmetries

/-- Symmetry group `S_4 × ℤ_2` (`Equiv.Perm (Fin 4) × Bool`) of the reference tetrahedral prism,
permuting the four tetrahedral barycentric coordinates `(λ₁, λ₂, λ₃, λ₄)` and optionally
reflecting `x₄ ↦ -x₄` (`main.tex` line 501). -/
abbrev TetPrismSym : Type := Equiv.Perm (Fin 4) × Bool

/-- The tetrahedral prism symmetry group has `48` elements (`main.tex` line 501). -/
theorem card_tetPrismSym : Fintype.card TetPrismSym = 48 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
  norm_num [Nat.factorial]

/-- Action of `g = (σ, b) : TetPrismSym` on `x ∈ EuclideanSpace ℝ (Fin 4)` via its tetrahedral
barycentric coordinates `tetPrismCartToBary x` and fourth coordinate `x 3`. -/
def tetPrismSymAct (g : TetPrismSym) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  tetPrismBaryToCart (fun i : Fin 4 ↦ tetPrismCartToBary x (g.1⁻¹ i))
    (if g.2 then -(x 3) else x 3)

theorem tetPrismSymAct_def (g : TetPrismSym) (x : EuclideanSpace ℝ (Fin 4)) :
    tetPrismSymAct g x =
      tetPrismBaryToCart (fun i : Fin 4 ↦ tetPrismCartToBary x (g.1⁻¹ i))
        (if g.2 then -(x 3) else x 3) := rfl

/-- Action of `g = (σ, b) : TetPrismSym` on barycentric-extruded coordinates `(lam, x4)` when
`∑ i, lam i = 1`. -/
theorem tetPrismSymAct_baryToCart {lam : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, lam i = 1) (x4 : ℝ)
    (g : TetPrismSym) :
    tetPrismSymAct g (tetPrismBaryToCart lam x4) =
      tetPrismBaryToCart (fun i : Fin 4 ↦ lam (g.1⁻¹ i)) (if g.2 then -x4 else x4) := by
  have hx3 : tetPrismBaryToCart lam x4 3 = x4 := by simp [tetPrismBaryToCart_def]
  rw [tetPrismSymAct, tetPrismCartToBary_baryToCart hsum x4, hx3]

/-- Every tetrahedral prism symmetry preserves `refTetPrism`. -/
theorem tetPrismSymAct_mem_refTetPrism_iff (g : TetPrismSym) (x : EuclideanSpace ℝ (Fin 4)) :
    tetPrismSymAct g x ∈ refTetPrism ↔ x ∈ refTetPrism := by
  have hsum : ∑ i : Fin 4, tetPrismCartToBary x i = 1 := sum_tetPrismCartToBary x
  have hsum_perm : ∑ i : Fin 4, tetPrismCartToBary x (g.1⁻¹ i) = 1 :=
    (Equiv.sum_comp g.1⁻¹ (tetPrismCartToBary x)).trans hsum
  conv_rhs => rw [← tetPrismBaryToCart_cartToBary x]
  rw [tetPrismSymAct, tetPrismBaryToCart_mem_refTetPrism_iff hsum_perm,
    tetPrismBaryToCart_mem_refTetPrism_iff hsum]
  constructor
  · rintro ⟨hlam, hx4⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hlam (g.1 i)
      rwa [g.1.inv_def, g.1.symm_apply_apply] at hi
    · rcases g with ⟨σ, b⟩
      cases b
      · simpa using hx4
      · simp only [↓reduceIte, Set.mem_Icc] at hx4 ⊢
        exact ⟨by linarith [hx4.2], by linarith [hx4.1]⟩
  · rintro ⟨hlam, hx4⟩
    refine ⟨fun i ↦ hlam (g.1⁻¹ i), ?_⟩
    rcases g with ⟨σ, b⟩
    cases b
    · simpa using hx4
    · simp only [↓reduceIte, Set.mem_Icc] at hx4 ⊢
      exact ⟨by linarith [hx4.2], by linarith [hx4.1]⟩

/-- Cartesian symmetry orbit on `refTetPrism` generated by `(lam, δ)` under `TetPrismSym`. -/
def tetPrismOrbit (lam : Fin 4 → ℝ) (δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  Finset.univ.image fun g : TetPrismSym ↦
    tetPrismBaryToCart (fun i : Fin 4 ↦ lam (g.1⁻¹ i)) (if g.2 then -δ else δ)

/-- Every point of `tetPrismOrbit lam δ` lies in `refTetPrism` when `∑ lam = 1`, `0 ≤ lam_i`, and
`0 ≤ δ ≤ 1` (`main.tex` line 531). -/
theorem tetPrismOrbit_subset_refTetPrism {lam : Fin 4 → ℝ} {δ : ℝ}
    (hsum : ∑ i : Fin 4, lam i = 1) (hlam : ∀ i : Fin 4, 0 ≤ lam i)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (tetPrismOrbit lam δ : Set (EuclideanSpace ℝ (Fin 4))) ⊆ refTetPrism := by
  intro y hy
  simp only [Finset.mem_coe, tetPrismOrbit, Finset.mem_image, Finset.mem_univ, true_and] at hy
  rcases hy with ⟨⟨σ, b⟩, rfl⟩
  have hsum_g : ∑ i : Fin 4, lam (σ⁻¹ i) = 1 :=
    (Equiv.sum_comp σ⁻¹ lam).trans hsum
  rw [tetPrismBaryToCart_mem_refTetPrism_iff hsum_g]
  refine ⟨fun i ↦ hlam (σ⁻¹ i), ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
    exact ⟨by linarith [hδ.1], hδ.2⟩
  · simp only [↓reduceIte, Set.mem_Icc]
    exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- Cardinality of `tetPrismOrbit lam 0` equals `(permTupleOrbit lam).card` when `∑ lam = 1`. -/
private theorem card_tetPrismOrbit_zero {lam : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, lam i = 1) :
    (tetPrismOrbit lam 0).card = (permTupleOrbit lam).card := by
  have himg : tetPrismOrbit lam 0 =
      (permTupleOrbit lam).image (fun μ ↦ tetPrismBaryToCart μ 0) := by
    ext y
    simp only [tetPrismOrbit, permTupleOrbit, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ, b⟩, rfl⟩
      refine ⟨fun i ↦ lam (σ⁻¹ i), ⟨σ, rfl⟩, ?_⟩
      cases b <;> simp
    · rintro ⟨μ, ⟨σ, rfl⟩, rfl⟩
      exact ⟨(σ, false), by simp⟩
  rw [himg]
  refine Finset.card_image_of_injOn fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_
  rcases mem_permTupleOrbit_iff.mp hμ₁ with ⟨σ₁, rfl⟩
  rcases mem_permTupleOrbit_iff.mp hμ₂ with ⟨σ₂, rfl⟩
  have hs₁ : ∑ i : Fin 4, lam (σ₁⁻¹ i) = 1 := (Equiv.sum_comp σ₁⁻¹ lam).trans hsum
  have hs₂ : ∑ i : Fin 4, lam (σ₂⁻¹ i) = 1 := (Equiv.sum_comp σ₂⁻¹ lam).trans hsum
  have hcb := congrArg tetPrismCartToBary heq
  rwa [tetPrismCartToBary_baryToCart hs₁ 0, tetPrismCartToBary_baryToCart hs₂ 0] at hcb

/-- Cardinality of `tetPrismOrbit lam δ` equals `2 * (permTupleOrbit lam).card` when `∑ lam = 1`
and `δ ≠ 0`. -/
private theorem card_tetPrismOrbit_ne_zero {lam : Fin 4 → ℝ} (hsum : ∑ i : Fin 4, lam i = 1)
    {δ : ℝ} (hδ : δ ≠ 0) :
    (tetPrismOrbit lam δ).card = 2 * (permTupleOrbit lam).card := by
  let posSet := (permTupleOrbit lam).image fun μ ↦ tetPrismBaryToCart μ δ
  let negSet := (permTupleOrbit lam).image fun μ ↦ tetPrismBaryToCart μ (-δ)
  have hunion : tetPrismOrbit lam δ = posSet ∪ negSet := by
    ext y
    simp only [tetPrismOrbit, posSet, negSet, permTupleOrbit, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ, b⟩, rfl⟩
      cases b
      · exact Or.inl ⟨fun i ↦ lam (σ⁻¹ i), ⟨σ, rfl⟩, rfl⟩
      · exact Or.inr ⟨fun i ↦ lam (σ⁻¹ i), ⟨σ, rfl⟩, rfl⟩
    · rintro (⟨μ, ⟨σ, rfl⟩, rfl⟩ | ⟨μ, ⟨σ, rfl⟩, rfl⟩)
      · exact ⟨(σ, false), rfl⟩
      · exact ⟨(σ, true), rfl⟩
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro y hypos hyneg
    simp only [posSet, negSet, Finset.mem_image] at hypos hyneg
    rcases hypos with ⟨μ₁, _, rfl⟩
    rcases hyneg with ⟨μ₂, _, heq⟩
    have hx3 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 3) heq
    simp only [tetPrismBaryToCart_def, toLp2_apply, Matrix.cons_val] at hx3
    exact hδ (by linarith)
  have hcard_slice : ∀ z : ℝ,
      ((permTupleOrbit lam).image fun μ ↦ tetPrismBaryToCart μ z).card =
        (permTupleOrbit lam).card := fun z ↦ by
    refine Finset.card_image_of_injOn fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_
    rcases mem_permTupleOrbit_iff.mp hμ₁ with ⟨σ₁, rfl⟩
    rcases mem_permTupleOrbit_iff.mp hμ₂ with ⟨σ₂, rfl⟩
    have hs₁ : ∑ i : Fin 4, lam (σ₁⁻¹ i) = 1 := (Equiv.sum_comp σ₁⁻¹ lam).trans hsum
    have hs₂ : ∑ i : Fin 4, lam (σ₂⁻¹ i) = 1 := (Equiv.sum_comp σ₂⁻¹ lam).trans hsum
    have hcb := congrArg tetPrismCartToBary heq
    rwa [tetPrismCartToBary_baryToCart hs₁ z, tetPrismCartToBary_baryToCart hs₂ z] at hcb
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_slice δ, hcard_slice (-δ), two_mul]

/-- Tetrahedral prism symmetry orbit `S_1 = {(1/4, 1/4, 1/4, 1/4, 0)}` (`main.tex` line 505). -/
def tetPrismOrbit1 : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![1 / 4, 1 / 4, 1 / 4, 1 / 4] 0

/-- Tetrahedral prism symmetry orbit `S_2(δ) = {(1/4, 1/4, 1/4, 1/4, ±δ)}` (`main.tex` line 506). -/
def tetPrismOrbit2 (δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![1 / 4, 1 / 4, 1 / 4, 1 / 4] δ

/-- Tetrahedral prism symmetry orbit `S_3(α) = χ(α, α, α, 1 - 3α, 0)` (`main.tex` line 507). -/
def tetPrismOrbit3 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, α, α, 1 - 3 * α] 0

/-- Tetrahedral prism symmetry orbit `S_4(α, δ) = χ(α, α, α, 1 - 3α, ±δ)` (`main.tex` line 508). -/
def tetPrismOrbit4 (α δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, α, α, 1 - 3 * α] δ

/-- Tetrahedral prism symmetry orbit `S_5(α) = χ(α, α, 1/2 - α, 1/2 - α, 0)` (`main.tex`
line 509). -/
def tetPrismOrbit5 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, α, 1 / 2 - α, 1 / 2 - α] 0

/-- Tetrahedral prism symmetry orbit `S_6(α, δ) = χ(α, α, 1/2 - α, 1/2 - α, ±δ)` (`main.tex`
line 510). -/
def tetPrismOrbit6 (α δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, α, 1 / 2 - α, 1 / 2 - α] δ

/-- Tetrahedral prism symmetry orbit `S_7(α, β) = χ(α, α, β, 1 - 2α - β, 0)` (`main.tex`
line 511). -/
def tetPrismOrbit7 (α β : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, α, β, 1 - 2 * α - β] 0

/-- Tetrahedral prism symmetry orbit `S_8(α, β, δ) = χ(α, α, β, 1 - 2α - β, ±δ)` (`main.tex`
line 512). -/
def tetPrismOrbit8 (α β δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, α, β, 1 - 2 * α - β] δ

/-- Tetrahedral prism symmetry orbit `S_9(α, β, γ) = χ(α, β, γ, 1 - α - β - γ, 0)` (`main.tex`
line 513). -/
def tetPrismOrbit9 (α β γ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, β, γ, 1 - α - β - γ] 0

/-- Tetrahedral prism symmetry orbit `S_{10}(α, β, γ, δ) = χ(α, β, γ, 1 - α - β - γ, ±δ)`
(`main.tex` line 514). -/
def tetPrismOrbit10 (α β γ δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  tetPrismOrbit ![α, β, γ, 1 - α - β - γ] δ

/-- Exact cardinality `|S_1| = 1` on `refTetPrism` (`main.tex` line 518). -/
theorem card_tetPrismOrbit1 : tetPrismOrbit1.card = 1 := by
  have hsum : ∑ i : Fin 4, (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; norm_num
  rw [tetPrismOrbit1, card_tetPrismOrbit_zero hsum]
  have h := card_permTupleOrbit_of_pat (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ![0, 0, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  rw [card_perm_stab_eq_patStabCount, patStabCount_four] at h
  norm_num [Nat.factorial] at h; exact h

/-- Exact cardinality `|S_2(δ)| = 2` for `δ ≠ 0` (`main.tex` line 519). -/
theorem card_tetPrismOrbit2 {δ : ℝ} (hδ : δ ≠ 0) : (tetPrismOrbit2 δ).card = 2 := by
  have hsum : ∑ i : Fin 4, (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; norm_num
  have h0 := card_tetPrismOrbit1
  rw [tetPrismOrbit1, card_tetPrismOrbit_zero hsum] at h0
  rw [tetPrismOrbit2, card_tetPrismOrbit_ne_zero hsum hδ, h0]

/-- Exact cardinality `|S_3(α)| = 4` for `α ≠ 1 / 4` (`main.tex` line 520). -/
theorem card_tetPrismOrbit3 {α : ℝ} (hα : α ≠ 1 / 4) : (tetPrismOrbit3 α).card = 4 := by
  have hsum : ∑ i : Fin 4, (![α, α, α, 1 - 3 * α] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp; ring
  have hne : α ≠ 1 - 3 * α := fun heq ↦ hα (by linarith)
  rw [tetPrismOrbit3, card_tetPrismOrbit_zero hsum]
  have h := card_permTupleOrbit_of_pat (![α, α, α, 1 - 3 * α] : Fin 4 → ℝ) ![0, 0, 0, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hne, hne.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_four] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_4(α, δ)| = 8` for `α ≠ 1 / 4` and `δ ≠ 0` (`main.tex` line 521). -/
theorem card_tetPrismOrbit4 {α δ : ℝ} (hα : α ≠ 1 / 4) (hδ : δ ≠ 0) :
    (tetPrismOrbit4 α δ).card = 8 := by
  have hsum : ∑ i : Fin 4, (![α, α, α, 1 - 3 * α] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp; ring
  have h3 := card_tetPrismOrbit3 hα
  rw [tetPrismOrbit3, card_tetPrismOrbit_zero hsum] at h3
  rw [tetPrismOrbit4, card_tetPrismOrbit_ne_zero hsum hδ, h3]

/-- Exact cardinality `|S_5(α)| = 6` for `α ≠ 1 / 4` (`main.tex` line 522). -/
theorem card_tetPrismOrbit5 {α : ℝ} (hα : α ≠ 1 / 4) : (tetPrismOrbit5 α).card = 6 := by
  have hsum : ∑ i : Fin 4, (![α, α, 1 / 2 - α, 1 / 2 - α] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp; ring
  have hne : α ≠ 2⁻¹ - α := fun heq ↦ hα (by linarith)
  rw [tetPrismOrbit5, card_tetPrismOrbit_zero hsum]
  have h := card_permTupleOrbit_of_pat (![α, α, 1 / 2 - α, 1 / 2 - α] : Fin 4 → ℝ) ![0, 0, 1, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hne, hne.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_four] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_6(α, δ)| = 12` for `α ≠ 1 / 4` and `δ ≠ 0` (`main.tex` line 523). -/
theorem card_tetPrismOrbit6 {α δ : ℝ} (hα : α ≠ 1 / 4) (hδ : δ ≠ 0) :
    (tetPrismOrbit6 α δ).card = 12 := by
  have hsum : ∑ i : Fin 4, (![α, α, 1 / 2 - α, 1 / 2 - α] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp; ring
  have h5 := card_tetPrismOrbit5 hα
  rw [tetPrismOrbit5, card_tetPrismOrbit_zero hsum] at h5
  rw [tetPrismOrbit6, card_tetPrismOrbit_ne_zero hsum hδ, h5]

/-- Exact cardinality `|S_7(α, β)| = 12` when `α, β, 1 - 2α - β` are pairwise distinct
(`main.tex` line 524). -/
theorem card_tetPrismOrbit7 {α β : ℝ} (hαβ : α ≠ β) (hα4 : α ≠ 1 - 2 * α - β)
    (hβ4 : β ≠ 1 - 2 * α - β) : (tetPrismOrbit7 α β).card = 12 := by
  have hsum : ∑ i : Fin 4, (![α, α, β, 1 - 2 * α - β] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp; ring
  rw [tetPrismOrbit7, card_tetPrismOrbit_zero hsum]
  have h := card_permTupleOrbit_of_pat (![α, α, β, 1 - 2 * α - β] : Fin 4 → ℝ) ![0, 0, 1, 2]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hα4, hα4.symm, hβ4, hβ4.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_four] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_8(α, β, δ)| = 24` when `α, β, 1 - 2α - β` are pairwise distinct and
`δ ≠ 0` (`main.tex` line 525). -/
theorem card_tetPrismOrbit8 {α β δ : ℝ} (hαβ : α ≠ β) (hα4 : α ≠ 1 - 2 * α - β)
    (hβ4 : β ≠ 1 - 2 * α - β) (hδ : δ ≠ 0) : (tetPrismOrbit8 α β δ).card = 24 := by
  have hsum : ∑ i : Fin 4, (![α, α, β, 1 - 2 * α - β] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp; ring
  have h7 := card_tetPrismOrbit7 hαβ hα4 hβ4
  rw [tetPrismOrbit7, card_tetPrismOrbit_zero hsum] at h7
  rw [tetPrismOrbit8, card_tetPrismOrbit_ne_zero hsum hδ, h7]

/-- Exact cardinality `|S_9(α, β, γ)| = 24` when `α, β, γ, 1 - α - β - γ` are pairwise distinct
(`main.tex` line 526). -/
theorem card_tetPrismOrbit9 {α β γ : ℝ} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hα4 : α ≠ 1 - α - β - γ) (hβγ : β ≠ γ) (hβ4 : β ≠ 1 - α - β - γ)
    (hγ4 : γ ≠ 1 - α - β - γ) : (tetPrismOrbit9 α β γ).card = 24 := by
  have hsum : ∑ i : Fin 4, (![α, β, γ, 1 - α - β - γ] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp
  rw [tetPrismOrbit9, card_tetPrismOrbit_zero hsum]
  have h := card_permTupleOrbit_of_pat (![α, β, γ, 1 - α - β - γ] : Fin 4 → ℝ) ![0, 1, 2, 3]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hαγ, hαγ.symm, hα4, hα4.symm, hβγ, hβγ.symm,
        hβ4, hβ4.symm, hγ4, hγ4.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_four] at h
  norm_num [Nat.factorial] at h; exact h

/-- Exact cardinality `|S_{10}(α, β, γ, δ)| = 48` when `α, β, γ, 1 - α - β - γ` are pairwise
distinct and `δ ≠ 0` (`main.tex` line 527). -/
theorem card_tetPrismOrbit10 {α β γ δ : ℝ} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hα4 : α ≠ 1 - α - β - γ) (hβγ : β ≠ γ) (hβ4 : β ≠ 1 - α - β - γ)
    (hγ4 : γ ≠ 1 - α - β - γ) (hδ : δ ≠ 0) : (tetPrismOrbit10 α β γ δ).card = 48 := by
  have hsum : ∑ i : Fin 4, (![α, β, γ, 1 - α - β - γ] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]; simp
  have h9 := card_tetPrismOrbit9 hαβ hαγ hα4 hβγ hβ4 hγ4
  rw [tetPrismOrbit9, card_tetPrismOrbit_zero hsum] at h9
  rw [tetPrismOrbit10, card_tetPrismOrbit_ne_zero hsum hδ, h9]

end TetPrismSymmetries

/-! ### 4. Pentatope Symmetry Group (`|G| = 120`) and 7 Orbits (`main.tex` lines 571–595) -/

section PentatopeSymmetries

/-- The symmetric group `Equiv.Perm (Fin 5)` of the reference pentatope has `120` elements
(`main.tex` line 571). -/
theorem card_pentatopeSymGroup : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- Action of `σ : Equiv.Perm (Fin 5)` on `x : EuclideanSpace ℝ (Fin 4)` via pentatope barycentric
coordinates. -/
def pentatopeSymAct (σ : Equiv.Perm (Fin 5)) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  pentatopeBaryToCart (fun i : Fin 5 ↦ pentatopeCartToBary x (σ⁻¹ i))

theorem pentatopeSymAct_def (σ : Equiv.Perm (Fin 5)) (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeSymAct σ x =
      pentatopeBaryToCart (fun i : Fin 5 ↦ pentatopeCartToBary x (σ⁻¹ i)) := rfl

/-- Action of `σ : Equiv.Perm (Fin 5)` on `pentatopeBaryToCart lam` when `∑ i, lam i = 1`. -/
theorem pentatopeSymAct_baryToCart {lam : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, lam i = 1)
    (σ : Equiv.Perm (Fin 5)) :
    pentatopeSymAct σ (pentatopeBaryToCart lam) =
      pentatopeBaryToCart (fun i : Fin 5 ↦ lam (σ⁻¹ i)) := by
  rw [pentatopeSymAct, pentatopeCartToBary_baryToCart hsum]

@[simp]
theorem pentatopeSymAct_one (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeSymAct 1 x = x := by
  have h : (fun i : Fin 5 ↦ pentatopeCartToBary x ((1 : Equiv.Perm (Fin 5))⁻¹ i)) =
      pentatopeCartToBary x := funext fun i ↦ by rw [inv_one, Equiv.Perm.one_apply]
  rw [pentatopeSymAct, h, pentatopeBaryToCart_cartToBary]

/-- Group-action law `pentatopeSymAct (σ * τ) x = pentatopeSymAct σ (pentatopeSymAct τ x)`. -/
theorem pentatopeSymAct_mul (σ τ : Equiv.Perm (Fin 5)) (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeSymAct (σ * τ) x = pentatopeSymAct σ (pentatopeSymAct τ x) := by
  have hsum : ∑ i : Fin 5, pentatopeCartToBary x (τ⁻¹ i) = 1 :=
    (Equiv.sum_comp τ⁻¹ (pentatopeCartToBary x)).trans (sum_pentatopeCartToBary x)
  dsimp only [pentatopeSymAct]
  rw [pentatopeCartToBary_baryToCart hsum]
  exact congrArg pentatopeBaryToCart (funext fun i ↦ by rw [mul_inv_rev, Equiv.Perm.mul_apply])

/-- Every pentatope symmetry preserves `refPentatope`. -/
theorem pentatopeSymAct_mem_refPentatope_iff (σ : Equiv.Perm (Fin 5))
    (x : EuclideanSpace ℝ (Fin 4)) :
    pentatopeSymAct σ x ∈ refPentatope ↔ x ∈ refPentatope := by
  have hsum : ∑ i : Fin 5, pentatopeCartToBary x i = 1 := sum_pentatopeCartToBary x
  have hsum_perm : ∑ i : Fin 5, pentatopeCartToBary x (σ⁻¹ i) = 1 :=
    (Equiv.sum_comp σ⁻¹ (pentatopeCartToBary x)).trans hsum
  conv_rhs => rw [← pentatopeBaryToCart_cartToBary x]
  rw [pentatopeSymAct, pentatopeBaryToCart_mem_refPentatope_iff hsum_perm,
    pentatopeBaryToCart_mem_refPentatope_iff hsum]
  constructor
  · intro h i
    have hi := h (σ i)
    rwa [σ.inv_def, σ.symm_apply_apply] at hi
  · exact fun h i ↦ h (σ⁻¹ i)

/-- Cartesian symmetry orbit on `refPentatope` generated by barycentric vector `lam : Fin 5 → ℝ`. -/
def pentatopeOrbit (lam : Fin 5 → ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin 5) ↦
    pentatopeBaryToCart (fun i : Fin 5 ↦ lam (σ⁻¹ i))

@[simp, grind =]
theorem mem_pentatopeOrbit_iff {lam : Fin 5 → ℝ} {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ pentatopeOrbit lam ↔
      ∃ σ : Equiv.Perm (Fin 5), pentatopeBaryToCart (fun i ↦ lam (σ⁻¹ i)) = y := by
  simp [pentatopeOrbit]

/-- Every point of `pentatopeOrbit lam` lies in `refPentatope` when `∑ lam = 1` and `0 ≤ lam_i`
(`main.tex` line 595). -/
theorem pentatopeOrbit_subset_refPentatope {lam : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, lam i = 1)
    (hlam : ∀ i : Fin 5, 0 ≤ lam i) :
    (pentatopeOrbit lam : Set (EuclideanSpace ℝ (Fin 4))) ⊆ refPentatope := by
  intro y hy
  rcases mem_pentatopeOrbit_iff.mp hy with ⟨σ, rfl⟩
  have hsum_s : ∑ i : Fin 5, lam (σ⁻¹ i) = 1 :=
    (Equiv.sum_comp σ⁻¹ lam).trans hsum
  exact (pentatopeBaryToCart_mem_refPentatope_iff hsum_s).mpr fun i ↦ hlam (σ⁻¹ i)

/-- Every point of `pentatopeOrbit lam` lies in the strict interior of `refPentatope` (all
barycentric coordinates strictly positive) when `∑ lam = 1` and `0 < lam_i`. -/
theorem pentatopeOrbit_bary_pos {lam : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, lam i = 1)
    (hlam : ∀ i : Fin 5, 0 < lam i) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ pentatopeOrbit lam)
    (i : Fin 5) : 0 < pentatopeCartToBary y i := by
  rcases mem_pentatopeOrbit_iff.mp hy with ⟨σ, rfl⟩
  have hsum_s : ∑ j : Fin 5, lam (σ⁻¹ j) = 1 :=
    (Equiv.sum_comp σ⁻¹ lam).trans hsum
  rw [pentatopeCartToBary_baryToCart hsum_s]
  exact hlam (σ⁻¹ i)

/-- `pentatopeOrbit lam` is closed under `pentatopeSymAct σ` when `∑ lam = 1`. -/
theorem pentatopeSymAct_mem_pentatopeOrbit {lam : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, lam i = 1)
    (σ : Equiv.Perm (Fin 5)) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ pentatopeOrbit lam) :
    pentatopeSymAct σ y ∈ pentatopeOrbit lam := by
  rcases mem_pentatopeOrbit_iff.mp hy with ⟨τ, rfl⟩
  have hsum_t : ∑ j : Fin 5, lam (τ⁻¹ j) = 1 :=
    (Equiv.sum_comp τ⁻¹ lam).trans hsum
  rw [pentatopeSymAct_baryToCart hsum_t]
  exact mem_pentatopeOrbit_iff.mpr
    ⟨σ * τ, congrArg pentatopeBaryToCart (funext fun i ↦ by rw [mul_inv_rev, Equiv.Perm.mul_apply])⟩

/-- Cardinality of `pentatopeOrbit lam` equals `(permTupleOrbit lam).card` when `∑ lam = 1`. -/
theorem card_pentatopeOrbit_eq_permTupleOrbit {lam : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, lam i = 1) :
    (pentatopeOrbit lam).card = (permTupleOrbit lam).card := by
  have himg : pentatopeOrbit lam = (permTupleOrbit lam).image pentatopeBaryToCart := by
    ext y
    simp only [pentatopeOrbit, permTupleOrbit, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩; exact ⟨fun i ↦ lam (σ⁻¹ i), ⟨σ, rfl⟩, rfl⟩
    · rintro ⟨μ, ⟨σ, rfl⟩, rfl⟩; exact ⟨σ, rfl⟩
  rw [himg]
  refine Finset.card_image_of_injOn fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_
  rcases mem_permTupleOrbit_iff.mp hμ₁ with ⟨σ₁, rfl⟩
  rcases mem_permTupleOrbit_iff.mp hμ₂ with ⟨σ₂, rfl⟩
  have hs₁ : ∑ i : Fin 5, lam (σ₁⁻¹ i) = 1 := (Equiv.sum_comp σ₁⁻¹ lam).trans hsum
  have hs₂ : ∑ i : Fin 5, lam (σ₂⁻¹ i) = 1 := (Equiv.sum_comp σ₂⁻¹ lam).trans hsum
  have hcb := congrArg pentatopeCartToBary heq
  rwa [pentatopeCartToBary_baryToCart hs₁, pentatopeCartToBary_baryToCart hs₂] at hcb

/-- Pentatope symmetry orbit `S_1 = {(1/5, 1/5, 1/5, 1/5, 1/5)}` (`main.tex` line 575). -/
def pentatopeOrbit1 : Finset (EuclideanSpace ℝ (Fin 4)) :=
  pentatopeOrbit ![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5]

theorem pentatopeOrbit1_def :
    pentatopeOrbit1 = pentatopeOrbit ![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5] := rfl

/-- Pentatope symmetry orbit `S_2(α) = χ(α, α, α, α, 1 - 4α)` (`main.tex` line 576). -/
def pentatopeOrbit2 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  pentatopeOrbit ![α, α, α, α, 1 - 4 * α]

theorem pentatopeOrbit2_def (α : ℝ) :
    pentatopeOrbit2 α = pentatopeOrbit ![α, α, α, α, 1 - 4 * α] := rfl

/-- Pentatope symmetry orbit `S_3(α) = χ(α, α, α, 1/2 - 3α/2, 1/2 - 3α/2)` (`main.tex` line 577). -/
def pentatopeOrbit3 (α : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  pentatopeOrbit ![α, α, α, 1 / 2 - 3 / 2 * α, 1 / 2 - 3 / 2 * α]

theorem pentatopeOrbit3_def (α : ℝ) :
    pentatopeOrbit3 α = pentatopeOrbit ![α, α, α, 1 / 2 - 3 / 2 * α, 1 / 2 - 3 / 2 * α] := rfl

/-- Pentatope symmetry orbit `S_4(α, β) = χ(α, α, α, β, 1 - 3α - β)` (`main.tex` line 578). -/
def pentatopeOrbit4 (α β : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  pentatopeOrbit ![α, α, α, β, 1 - 3 * α - β]

theorem pentatopeOrbit4_def (α β : ℝ) :
    pentatopeOrbit4 α β = pentatopeOrbit ![α, α, α, β, 1 - 3 * α - β] := rfl

/-- Pentatope symmetry orbit `S_5(α, β) = χ(α, α, β, β, 1 - 2α - 2β)` (`main.tex` line 579). -/
def pentatopeOrbit5 (α β : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  pentatopeOrbit ![α, α, β, β, 1 - 2 * α - 2 * β]

theorem pentatopeOrbit5_def (α β : ℝ) :
    pentatopeOrbit5 α β = pentatopeOrbit ![α, α, β, β, 1 - 2 * α - 2 * β] := rfl

/-- Pentatope symmetry orbit `S_6(α, β, γ) = χ(α, α, β, γ, 1 - 2α - β - γ)` (`main.tex`
line 580). -/
def pentatopeOrbit6 (α β γ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  pentatopeOrbit ![α, α, β, γ, 1 - 2 * α - β - γ]

/-- Pentatope symmetry orbit `S_7(α, β, γ, δ) = χ(α, β, γ, δ, 1 - α - β - γ - δ)` (`main.tex`
line 581). -/
def pentatopeOrbit7 (α β γ δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  pentatopeOrbit ![α, β, γ, δ, 1 - α - β - γ - δ]

/-- Exact cardinality `|S_1| = 1` on `refPentatope` (`main.tex` line 585). -/
theorem card_pentatopeOrbit1 : pentatopeOrbit1.card = 1 := by
  have hsum : ∑ i : Fin 5, (![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]; norm_num
  rw [pentatopeOrbit1, card_pentatopeOrbit_eq_permTupleOrbit hsum]
  have h := card_permTupleOrbit_of_pat (![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5] : Fin 5 → ℝ)
    ![0, 0, 0, 0, 0] (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  rw [card_perm_stab_eq_patStabCount, patStabCount_five] at h
  norm_num [Nat.factorial] at h; exact h

/-- Exact cardinality `|S_2(α)| = 5` for `α ≠ 1 / 5` (`main.tex` line 586). -/
theorem card_pentatopeOrbit2 {α : ℝ} (hα : α ≠ 1 / 5) : (pentatopeOrbit2 α).card = 5 := by
  have hsum : ∑ i : Fin 5, (![α, α, α, α, 1 - 4 * α] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]; simp; ring
  have hne : α ≠ 1 - 4 * α := fun heq ↦ hα (by linarith)
  rw [pentatopeOrbit2, card_pentatopeOrbit_eq_permTupleOrbit hsum]
  have h := card_permTupleOrbit_of_pat (![α, α, α, α, 1 - 4 * α] : Fin 5 → ℝ) ![0, 0, 0, 0, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hne, hne.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_five] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_3(α)| = 10` for `α ≠ 1 / 5` (`main.tex` line 587). -/
theorem card_pentatopeOrbit3 {α : ℝ} (hα : α ≠ 1 / 5) : (pentatopeOrbit3 α).card = 10 := by
  have hsum :
      ∑ i : Fin 5, (![α, α, α, 1 / 2 - 3 / 2 * α, 1 / 2 - 3 / 2 * α] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]; simp; ring
  have hne : α ≠ 2⁻¹ - 3 / 2 * α := fun heq ↦ hα (by linarith)
  rw [pentatopeOrbit3, card_pentatopeOrbit_eq_permTupleOrbit hsum]
  have h := card_permTupleOrbit_of_pat
    (![α, α, α, 1 / 2 - 3 / 2 * α, 1 / 2 - 3 / 2 * α] : Fin 5 → ℝ) ![0, 0, 0, 1, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hne, hne.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_five] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_4(α, β)| = 20` when `α, β, 1 - 3α - β` are pairwise distinct (`main.tex`
line 588). -/
theorem card_pentatopeOrbit4 {α β : ℝ} (hαβ : α ≠ β) (hα5 : α ≠ 1 - 3 * α - β)
    (hβ5 : β ≠ 1 - 3 * α - β) : (pentatopeOrbit4 α β).card = 20 := by
  have hsum : ∑ i : Fin 5, (![α, α, α, β, 1 - 3 * α - β] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]; simp; ring
  rw [pentatopeOrbit4, card_pentatopeOrbit_eq_permTupleOrbit hsum]
  have h := card_permTupleOrbit_of_pat (![α, α, α, β, 1 - 3 * α - β] : Fin 5 → ℝ) ![0, 0, 0, 1, 2]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hα5, hα5.symm, hβ5, hβ5.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_five] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_5(α, β)| = 30` when `α, β, 1 - 2α - 2β` are pairwise distinct (`main.tex`
line 589). -/
theorem card_pentatopeOrbit5 {α β : ℝ} (hαβ : α ≠ β) (hα5 : α ≠ 1 - 2 * α - 2 * β)
    (hβ5 : β ≠ 1 - 2 * α - 2 * β) : (pentatopeOrbit5 α β).card = 30 := by
  have hsum : ∑ i : Fin 5, (![α, α, β, β, 1 - 2 * α - 2 * β] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]; simp; ring
  rw [pentatopeOrbit5, card_pentatopeOrbit_eq_permTupleOrbit hsum]
  have h := card_permTupleOrbit_of_pat (![α, α, β, β, 1 - 2 * α - 2 * β] : Fin 5 → ℝ)
    ![0, 0, 1, 1, 2]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hα5, hα5.symm, hβ5, hβ5.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_five] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_6(α, β, γ)| = 60` when `α, β, γ, 1 - 2α - β - γ` are pairwise distinct
(`main.tex` line 590). -/
theorem card_pentatopeOrbit6 {α β γ : ℝ} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hα5 : α ≠ 1 - 2 * α - β - γ) (hβγ : β ≠ γ) (hβ5 : β ≠ 1 - 2 * α - β - γ)
    (hγ5 : γ ≠ 1 - 2 * α - β - γ) : (pentatopeOrbit6 α β γ).card = 60 := by
  have hsum : ∑ i : Fin 5, (![α, α, β, γ, 1 - 2 * α - β - γ] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]; simp; ring
  rw [pentatopeOrbit6, card_pentatopeOrbit_eq_permTupleOrbit hsum]
  have h := card_permTupleOrbit_of_pat (![α, α, β, γ, 1 - 2 * α - β - γ] : Fin 5 → ℝ)
    ![0, 0, 1, 2, 3]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hαγ, hαγ.symm, hα5, hα5.symm, hβγ, hβγ.symm,
        hβ5, hβ5.symm, hγ5, hγ5.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_five] at h
  norm_num [Nat.factorial] at h; omega

/-- Exact cardinality `|S_7(α, β, γ, δ)| = 120` when `α, β, γ, δ, 1 - α - β - γ - δ` are pairwise
distinct (`main.tex` line 591). -/
theorem card_pentatopeOrbit7 {α β γ δ : ℝ} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαδ : α ≠ δ)
    (hα5 : α ≠ 1 - α - β - γ - δ) (hβγ : β ≠ γ) (hβδ : β ≠ δ) (hβ5 : β ≠ 1 - α - β - γ - δ)
    (hγδ : γ ≠ δ) (hγ5 : γ ≠ 1 - α - β - γ - δ) (hδ5 : δ ≠ 1 - α - β - γ - δ) :
    (pentatopeOrbit7 α β γ δ).card = 120 := by
  have hsum : ∑ i : Fin 5, (![α, β, γ, δ, 1 - α - β - γ - δ] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]; simp
  rw [pentatopeOrbit7, card_pentatopeOrbit_eq_permTupleOrbit hsum]
  have h := card_permTupleOrbit_of_pat (![α, β, γ, δ, 1 - α - β - γ - δ] : Fin 5 → ℝ)
    ![0, 1, 2, 3, 4]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [hαβ, hαβ.symm, hαγ, hαγ.symm, hαδ, hαδ.symm, hα5, hα5.symm, hβγ, hβγ.symm,
        hβδ, hβδ.symm, hβ5, hβ5.symm, hγδ, hγδ.symm, hγ5, hγ5.symm, hδ5, hδ5.symm])
  rw [card_perm_stab_eq_patStabCount, patStabCount_five] at h
  norm_num [Nat.factorial] at h; exact h

/-! ### 5. Concrete Intended-Domain Orbit Witnesses -/

/-- Non-vacuity witness instantiating a strictly interior 384-point tesseract orbit inside
`refTesseract`. -/
theorem tesseractOrbit_witness :
    (tesseractOrbit12 (1 / 5) (2 / 5) (3 / 5) (4 / 5)).card = 384 ∧
      (tesseractOrbit12 (1 / 5) (2 / 5) (3 / 5) (4 / 5) : Set (EuclideanSpace ℝ (Fin 4))) ⊆
        refTesseract := by
  refine ⟨card_tesseractOrbit12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    tesseractOrbit_subset_refTesseract ?_⟩
  rw [mem_refTesseract_iff]
  intro i; fin_cases i <;> simp <;> norm_num

/-- Non-vacuity witness instantiating a strictly interior 48-point tetrahedral-prism orbit inside
`refTetPrism`. -/
theorem tetPrismOrbit_witness :
    (tetPrismOrbit10 (1 / 10) (2 / 10) (3 / 10) (1 / 2)).card = 48 ∧
      (tetPrismOrbit10 (1 / 10) (2 / 10) (3 / 10) (1 / 2) : Set (EuclideanSpace ℝ (Fin 4))) ⊆
        refTetPrism := by
  refine ⟨card_tetPrismOrbit10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num),
    tetPrismOrbit_subset_refTetPrism ?_ ?_ ⟨by norm_num, by norm_num⟩⟩
  · rw [Fin.sum_univ_four]; norm_num
  · intro i; fin_cases i <;> simp <;> norm_num

/-- Non-vacuity witness instantiating a strictly interior 120-point pentatope orbit inside
`refPentatope`. -/
theorem pentatopeOrbit_witness :
    (pentatopeOrbit7 (1 / 15) (2 / 15) (3 / 15) (4 / 15)).card = 120 ∧
      (pentatopeOrbit7 (1 / 15) (2 / 15) (3 / 15) (4 / 15) : Set (EuclideanSpace ℝ (Fin 4))) ⊆
        refPentatope := by
  refine ⟨card_pentatopeOrbit7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pentatopeOrbit_subset_refPentatope ?_ ?_⟩
  · rw [Fin.sum_univ_five]; norm_num
  · intro i; fin_cases i <;> simp <;> norm_num

end PentatopeSymmetries

end Papers.arxiv_2012_08701
