module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Crass, "Solving the octic by
   iteration in six dimensions", arXiv:2003.01528v1, https://arxiv.org/abs/2003.01528v1.
   Original paper copyright (c) 2020 Scott Crass, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2003_01528.GeneralDegree
public import Papers.arxiv_2003_01528.InvariantIdentities
public import Papers.arxiv_2003_01528.SpecialSubspaces
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# $\mathcal{S}_8$-Equivariant Maps and the Special Degree-$4$ Map $g_4$

Formalizes Section 3 (`maps.tex:1-301`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard Lean
axioms.

## Main declarations

- `basicMap8`, `basicMap8_mem_traceZeroHyperplane8`, `basicMap8_permAct8`, `basicMap8_smul`,
  `prop_genMaps`: the seven generating $\mathcal{S}_8$-equivariant maps $f_1, \dots, f_7$ on
  $\mathcal{H}_x$ and module generation over $\mathcal{S}_8$-invariant polynomials.
- `orthogonal_gradient_equivariant`, `basicMap8_eq_grad_sub`: orthogonal gradient equivariance
  and relation between $f_k$ and $\nabla_x F_{k+1}$.
- `revId`, `revGrad`, `prop_Hmaps`, `phiMap`, `eq_equiv`, `phiMap_one_eq`, `phiMap_two_eq`:
  reversed identity $R$, reversed gradient $\nabla_u^r$, and $\mathcal{H}_u$-coordinate
  equivariants $\phi_k(u) = -\frac{8}{k+1}\nabla_u^r \Phi_{k+1}(u)$.
- `equivariant_fixes_fixedPoint`, `equivariant_mapsTo_hyperplane28`, `equivariant_mapsTo_iInf`,
  `equivariant_mapsTo_line28`, `invariant_smul_equivariant`: fixed-point preservation, invariance
  of $28$-hyperplanes and their intersections/lines, and degree-graded module structure.
- `g4MapU`, `g4MapX`, `g4MapV`, `g4MapU_eq_conj_g4MapX`, `g4MapX_eq_scale_fourMapFamily`,
  `g4MapV_line28_restriction`: the special degree-$4$ map $g_4$ in $u$-, $x$-, and $v$-coordinates
  and its restriction to $28$-lines.
- `g4_line28_attractor_and_julia`, `g4MapX_conj`, `g4MapU_conj`, `G4AttractorConjecture`,
  `G4FullMeasureBasinConjecture`: attracting dynamics and expanding unit-circle Julia set on
  $\mathcal{L}^1_{28_{ij}}$, antiholomorphic symmetries preserving $\mathbf{RP}^6_x$ and
  $\mathbf{RP}^6_u$, and the two reliability conjectures for $g_4$.

## Source correspondence

- `maps.tex:39-55` (Proposition 3.1): `basicMap8`, `prop_genMaps`.
- `maps.tex:56-76`: `orthogonal_gradient_equivariant`, `basicMap8_eq_grad_sub`.
- `maps.tex:84-130` (Definition 3.1, Proposition 3.3, Equation (3.2)): `revId`, `revGrad`,
  `prop_Hmaps`, `phiMap`, `eq_equiv`, `phiMap_one_eq`, `phiMap_two_eq`.
- `maps.tex:135-170`: `equivariant_fixes_fixedPoint`, `equivariant_mapsTo_hyperplane28`,
  `equivariant_mapsTo_iInf`, `equivariant_mapsTo_line28`, `invariant_smul_equivariant`.
- `maps.tex:172-227` (Equation (3.3)): `g4MapU`, `g4MapX`, `g4MapV`, `g4MapU_eq_conj_g4MapX`,
  `g4MapX_eq_scale_fourMapFamily`, `g4MapV_line28_restriction`.
- `maps.tex:228-301` (Proposition 3.4, Conjectures 3.1–3.2): `g4_line28_attractor_and_julia`,
  `g4MapX_conj`, `g4MapU_conj`, `G4AttractorConjecture`, `G4FullMeasureBasinConjecture`.

## Formalization Notes

- `maps.tex:216-221`: states that for all $k$, each term in $S_2(\widehat{v_k})$ and
  $S_3(\widehat{v_k})$ contains at least one $v_\ell$ ($\ell \neq i, j$) so that
  $S_2(\widehat{v_k})|_{\mathcal{L}^1_{28_{ij}}} = 0$. This holds for $k \in \{i, j\}$ (and for
  $S_3$ for all $k$), whereas for $k \notin \{i, j\}$ we have $S_2(\widehat{v_k}) = x y$
  (`erratum_maps_esymmHat_two`); $(g_4(v))_k = v_k T_k(v) = 0$ still vanishes because $v_k = 0$.
-/

namespace Papers.arxiv_2003_01528

open Matrix
open scoped Matrix

public section

noncomputable section

/-! ### 1. Basic $\mathcal{S}_8$-equivariant maps and module generation (`maps.tex:39-55`) -/

/-- Basic $\mathcal{S}_8$-equivariant map $f_k(x) = [X^k_1, \dots, X^k_8]$ with
$X^k_i = -7 x_i^k + \sum_{j \neq i} x_j^k = F_k(x) - 8 x_i^k$ (`maps.tex:41-46`). -/
def basicMap8 (k : ℕ) (x : Fin 8 → ℂ) (i : Fin 8) : ℂ :=
  powerSum8 k x - 8 * x i ^ k

theorem basicMap8_def (k : ℕ) :
    basicMap8 k = fun x i ↦ powerSum8 k x - 8 * x i ^ k := by
  ext x i; simp [basicMap8]

@[simp]
theorem basicMap8_apply (k : ℕ) (x : Fin 8 → ℂ) (i : Fin 8) :
    basicMap8 k x i = powerSum8 k x - 8 * x i ^ k := by
  simp [basicMap8]

theorem basicMap8_apply_eq_sum_erase (k : ℕ) (x : Fin 8 → ℂ) (i : Fin 8) :
    basicMap8 k x i = -7 * x i ^ k + ∑ j ∈ Finset.univ.erase i, x j ^ k := by
  rw [basicMap8_apply, powerSum8_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  ring

theorem basicMap8_mem_traceZeroHyperplane8 (k : ℕ) (x : Fin 8 → ℂ) :
    basicMap8 k x ∈ traceZeroHyperplane8 := by
  rw [mem_traceZeroHyperplane8_iff]
  simp only [basicMap8_apply, powerSum8_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem basicMap8_permAct8 (k : ℕ) (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ) :
    basicMap8 k (permAct8 σ x) = permAct8 σ (basicMap8 k x) := by
  have hF : powerSum8 k (permAct8 σ x) = powerSum8 k x := by
    simpa [powerSum8_apply, permAct8_apply] using Equiv.sum_comp σ.symm (fun i ↦ x i ^ k)
  ext i
  simp only [basicMap8_apply, permAct8_apply, hF]

theorem basicMap8_smul (k : ℕ) (c : ℂ) (x : Fin 8 → ℂ) :
    basicMap8 k (c • x) = c ^ k • basicMap8 k x := by
  have hF : powerSum8 k (c • x) = c ^ k * powerSum8 k x := by
    simp only [powerSum8_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ext i
  simp only [basicMap8_apply, Pi.smul_apply, smul_eq_mul, hF, mul_pow]
  ring

private lemma isSymmetric_pow {σ : Type*} {p : MvPolynomial σ ℂ}
    (hp : p.IsSymmetric) (n : ℕ) : (p ^ n).IsSymmetric := by
  induction n with
  | zero => rw [pow_zero]; exact MvPolynomial.IsSymmetric.one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

private def isSymmPolyInX0 (Q : MvPolynomial (Option (Fin 7)) ℂ) : Prop :=
  ∃ (d : ℕ) (S : ℕ → MvPolynomial (Option (Fin 7)) ℂ),
    (∀ m, (S m).IsSymmetric) ∧ Q = ∑ m ∈ Finset.range (d + 1), S m * (MvPolynomial.X none) ^ m

private lemma isSymmPolyInX0_zero : isSymmPolyInX0 0 :=
  ⟨0, fun _ ↦ 0, fun _ ↦ MvPolynomial.IsSymmetric.zero, by simp⟩

private lemma isSymmPolyInX0_of_isSymmetric {S : MvPolynomial (Option (Fin 7)) ℂ}
    (hS : S.IsSymmetric) : isSymmPolyInX0 S :=
  ⟨0, fun _ ↦ S, fun _ ↦ hS, by simp⟩

private lemma isSymmPolyInX0_X_none : isSymmPolyInX0 (MvPolynomial.X none) := by
  refine ⟨1, fun m ↦ if m = 1 then 1 else 0, fun m ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact MvPolynomial.IsSymmetric.one
    · exact MvPolynomial.IsSymmetric.zero
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp

private lemma sum_range_extend {d d' : ℕ} (hd : d ≤ d')
    (S : ℕ → MvPolynomial (Option (Fin 7)) ℂ) :
    ∑ m ∈ Finset.range (d + 1), S m * (MvPolynomial.X none) ^ m =
      ∑ m ∈ Finset.range (d' + 1), (if m ≤ d then S m else 0) * (MvPolynomial.X none) ^ m := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)]
  · intro m _ hm
    have hm' : ¬m ≤ d := fun h ↦ hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [hm']

private lemma isSymmPolyInX0_add {Q₁ Q₂ : MvPolynomial (Option (Fin 7)) ℂ}
    (h₁ : isSymmPolyInX0 Q₁) (h₂ : isSymmPolyInX0 Q₂) : isSymmPolyInX0 (Q₁ + Q₂) := by
  rcases h₁ with ⟨d₁, S₁, hS₁, rfl⟩; rcases h₂ with ⟨d₂, S₂, hS₂, rfl⟩
  let T₁ : ℕ → MvPolynomial (Option (Fin 7)) ℂ := fun m ↦ if m ≤ d₁ then S₁ m else 0
  let T₂ : ℕ → MvPolynomial (Option (Fin 7)) ℂ := fun m ↦ if m ≤ d₂ then S₂ m else 0
  refine ⟨max d₁ d₂, fun m ↦ T₁ m + T₂ m, fun m ↦ ?_, ?_⟩
  · apply MvPolynomial.IsSymmetric.add
    · dsimp [T₁]; split_ifs
      · exact hS₁ m
      · exact MvPolynomial.IsSymmetric.zero
    · dsimp [T₂]; split_ifs
      · exact hS₂ m
      · exact MvPolynomial.IsSymmetric.zero
  · rw [sum_range_extend (le_max_left d₁ d₂) S₁, sum_range_extend (le_max_right d₁ d₂) S₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp [T₁, T₂]; ring

private lemma isSymmPolyInX0_mul_X_none {Q : MvPolynomial (Option (Fin 7)) ℂ}
    (hQ : isSymmPolyInX0 Q) : isSymmPolyInX0 (Q * MvPolynomial.X none) := by
  rcases hQ with ⟨d, S, hS, rfl⟩
  refine ⟨d + 1, fun m ↦ if m = 0 then 0 else S (m - 1), fun m ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact MvPolynomial.IsSymmetric.zero
    · exact hS (m - 1)
  · rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ, mul_assoc]

private lemma isSymmPolyInX0_mul_X_none_pow (k : ℕ) {Q : MvPolynomial (Option (Fin 7)) ℂ}
    (hQ : isSymmPolyInX0 Q) : isSymmPolyInX0 (Q * MvPolynomial.X none ^ k) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih => rw [pow_succ, ← mul_assoc]; exact isSymmPolyInX0_mul_X_none ih

private lemma isSymmPolyInX0_mul {Q₁ Q₂ : MvPolynomial (Option (Fin 7)) ℂ}
    (h₁ : isSymmPolyInX0 Q₁) (h₂ : isSymmPolyInX0 Q₂) : isSymmPolyInX0 (Q₁ * Q₂) := by
  rcases h₁ with ⟨d, S, hS, rfl⟩; rw [Finset.sum_mul]
  refine Finset.sum_induction _ isSymmPolyInX0 (fun _ _ ↦ isSymmPolyInX0_add)
    isSymmPolyInX0_zero fun m _ ↦ ?_
  rw [mul_right_comm]; refine isSymmPolyInX0_mul_X_none_pow m ?_
  rcases h₂ with ⟨d₂, S₂, hS₂, rfl⟩
  refine ⟨d₂, fun j ↦ S m * S₂ j, fun j ↦ (hS m).mul (hS₂ j), ?_⟩
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma esymm_option_rec (n : ℕ) :
    MvPolynomial.rename (Option.some : Fin 7 → Option (Fin 7))
        (MvPolynomial.esymm (Fin 7) ℂ (n + 1)) +
      MvPolynomial.X none *
        MvPolynomial.rename (Option.some : Fin 7 → Option (Fin 7))
          (MvPolynomial.esymm (Fin 7) ℂ n) =
      MvPolynomial.esymm (Option (Fin 7)) ℂ (n + 1) := by
  let emb : Fin 7 ↪ Option (Fin 7) := ⟨Option.some, Option.some_injective _⟩
  let s7 : Finset (Option (Fin 7)) := Finset.univ.map emb
  have hnotmem : (none : Option (Fin 7)) ∉ s7 := by simp [s7, emb]
  have huniv : (Finset.univ : Finset (Option (Fin 7))) = insert none s7 := by
    ext o; cases o <;> simp [s7, emb]
  have hmap : ∀ m : ℕ, MvPolynomial.rename (Option.some : Fin 7 → Option (Fin 7))
        (MvPolynomial.esymm (Fin 7) ℂ m) =
      ∑ t ∈ s7.powersetCard m, (MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) (1 : ℂ) :
        MvPolynomial (Option (Fin 7)) ℂ) := by
    intro m
    rw [MvPolynomial.esymm_eq_sum_monomial, map_sum, Finset.powersetCard_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    clear ht
    rw [MvPolynomial.rename_monomial]
    refine congr_arg (fun d ↦ MvPolynomial.monomial d (1 : ℂ)) ?_
    ext o; cases o
    · simp [emb, Finsupp.mapDomain_apply]
    · simp only [emb, Finsupp.mapDomain_apply]
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index'] <;> simp [ha, ih]
  have hinj : Set.InjOn (insert (none : Option (Fin 7)))
      (s7.powersetCard n : Set (Finset (Option (Fin 7)))) := by
    intro u hu v hv huv
    have hu0 : (none : Option (Fin 7)) ∉ u := fun h ↦ hnotmem ((Finset.mem_powersetCard.mp hu).1 h)
    have hv0 : (none : Option (Fin 7)) ∉ v := fun h ↦ hnotmem ((Finset.mem_powersetCard.mp hv).1 h)
    simpa [Finset.erase_insert hu0, Finset.erase_insert hv0] using
      congr_arg (fun w : Finset (Option (Fin 7)) ↦ w.erase none) huv
  rw [hmap (n + 1), hmap n, MvPolynomial.esymm_eq_sum_monomial, huniv,
    Finset.powersetCard_succ_insert hnotmem, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hnt : (none : Option (Fin 7)) ∉ t :=
      fun h ↦ hnotmem ((Finset.mem_powersetCard.mp ht).1 h)
    change MvPolynomial.monomial (Finsupp.single none 1) (1 : ℂ) * _ = _
    rw [Finset.sum_insert hnt, MvPolynomial.monomial_mul_monomial, one_mul]
  · rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
    exact hnotmem ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self _ _))

private lemma isSymmPolyInX0_rename_esymm (n : ℕ) :
    isSymmPolyInX0 (MvPolynomial.rename (Option.some : Fin 7 → Option (Fin 7))
      (MvPolynomial.esymm (Fin 7) ℂ n)) := by
  induction n with
  | zero => rw [MvPolynomial.esymm_zero, map_one]
            exact isSymmPolyInX0_of_isSymmetric MvPolynomial.IsSymmetric.one
  | succ n ih =>
    have heq : MvPolynomial.rename (Option.some : Fin 7 → Option (Fin 7))
        (MvPolynomial.esymm (Fin 7) ℂ (n + 1)) =
      MvPolynomial.esymm (Option (Fin 7)) ℂ (n + 1) + (-MvPolynomial.C (1 : ℂ)) *
        (MvPolynomial.X none * MvPolynomial.rename (Option.some : Fin 7 → Option (Fin 7))
          (MvPolynomial.esymm (Fin 7) ℂ n)) := by
      have hrec := esymm_option_rec n; rw [MvPolynomial.C_1]; linear_combination hrec
    rw [heq]
    exact isSymmPolyInX0_add
      (isSymmPolyInX0_of_isSymmetric (MvPolynomial.esymm_isSymmetric (Option (Fin 7)) ℂ (n + 1)))
      (isSymmPolyInX0_mul
        (isSymmPolyInX0_of_isSymmetric (MvPolynomial.IsSymmetric.neg MvPolynomial.IsSymmetric.one))
        (isSymmPolyInX0_mul isSymmPolyInX0_X_none ih))

private lemma isSymmPolyInX0_rename_of_isSymmetric {c : MvPolynomial (Fin 7) ℂ}
    (hc : c.IsSymmetric) :
    isSymmPolyInX0 (MvPolynomial.rename (Option.some : Fin 7 → Option (Fin 7)) c) := by
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_fin_surjective ℂ (le_refl 7) ⟨c, hc⟩
  have hc' : c = MvPolynomial.aeval (fun r : Fin 7 ↦ MvPolynomial.esymm (Fin 7) ℂ (r.1 + 1)) Q := by
    simpa [MvPolynomial.esymmAlgHom_apply] using (congr_arg Subtype.val hQ).symm
  rw [hc']; generalize Q = q
  induction q using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
           exact isSymmPolyInX0_of_isSymmetric (MvPolynomial.IsSymmetric.C r)
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add]; exact isSymmPolyInX0_add hp₁ hp₂
  | mul_X p₁ i hp₁ => simp only [map_mul, MvPolynomial.aeval_X]
                      exact isSymmPolyInX0_mul hp₁ (isSymmPolyInX0_rename_esymm (i.1 + 1))

private lemma X_none_pow_eight_eq :
    (MvPolynomial.X none : MvPolynomial (Option (Fin 7)) ℂ) ^ 8 =
      ∑ k ∈ Finset.range 8, ((-1 : MvPolynomial (Option (Fin 7)) ℂ) ^ (7 - k) *
        MvPolynomial.esymm (Option (Fin 7)) ℂ (8 - k)) * (MvPolynomial.X none) ^ k := by
  let R := MvPolynomial (Option (Fin 7)) ℂ
  let s : Multiset R := (Finset.univ : Finset (Option (Fin 7))).val.map MvPolynomial.X
  have hcard : s.card = 8 := by simp [s]
  let P : Polynomial R := (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod
  have hmem : (MvPolynomial.X none : R) ∈ s :=
    Multiset.mem_map.mpr ⟨none, Finset.mem_univ (none : Option (Fin 7)), rfl⟩
  have heval0 : P.eval (MvPolynomial.X none) = 0 := by
    rw [Polynomial.eval_multiset_prod]; apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (MvPolynomial.X none),
      Multiset.mem_map.mpr ⟨MvPolynomial.X none, hmem, rfl⟩, by simp⟩
  have hdeg9 : P.natDegree < 9 := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]; decide
  rw [Polynomial.eval_eq_sum_range' hdeg9, Finset.sum_range_succ] at heval0
  have hcoeff8 : P.coeff 8 = 1 := by
    rw [← hcard, Multiset.prod_X_sub_C_coeff s (le_refl _), tsub_self]; simp
  rw [hcoeff8, one_mul] at heval0
  have hsum : ∑ k ∈ Finset.range 8, P.coeff k * (MvPolynomial.X none : R) ^ k =
      -∑ k ∈ Finset.range 8, ((-1 : R) ^ (7 - k) *
        MvPolynomial.esymm (Option (Fin 7)) ℂ (8 - k) * (MvPolynomial.X none : R) ^ k) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < 8 := Finset.mem_range.mp hk
    have hk8 : k ≤ 8 := Nat.le_of_lt hklt
    rw [Multiset.prod_X_sub_C_coeff s (hcard.symm ▸ hk8), hcard,
      MvPolynomial.esymm_eq_multiset_esymm]
    have hpow : (-1 : R) ^ (8 - k) = -((-1 : R) ^ (7 - k)) := by
      have h8k : 8 - k = (7 - k) + 1 := by interval_cases k <;> decide
      rw [h8k, pow_succ]; ring
    rw [hpow]; ring
  rw [hsum] at heval0; exact eq_of_sub_eq_zero (by linear_combination heval0)

private lemma X_none_pow_reduce (m : ℕ) :
    ∃ B : Fin 8 → MvPolynomial (Option (Fin 7)) ℂ, (∀ k : Fin 8, (B k).IsSymmetric) ∧
      (MvPolynomial.X none : MvPolynomial (Option (Fin 7)) ℂ) ^ m =
        ∑ k : Fin 8, B k * (MvPolynomial.X none) ^ k.1 := by
  induction m with
  | zero =>
    refine ⟨fun k ↦ if k.1 = 0 then 1 else 0, fun k ↦ ?_, ?_⟩
    · dsimp only; split_ifs
      · exact MvPolynomial.IsSymmetric.one
      · exact MvPolynomial.IsSymmetric.zero
    · rw [Fin.sum_univ_eight]; simp
  | succ m ih =>
    rcases ih with ⟨B, hB, hm⟩
    have hstep : (MvPolynomial.X none : MvPolynomial (Option (Fin 7)) ℂ) ^ (m + 1) =
        (∑ k : Fin 7, B k.castSucc * (MvPolynomial.X none) ^ (k.1 + 1)) +
          B (Fin.last 7) * (MvPolynomial.X none) ^ 8 := by
      rw [pow_succ, hm, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul]; congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [pow_succ, mul_assoc]
      · simp [pow_succ, mul_assoc]
    rw [hstep, X_none_pow_eight_eq, Finset.mul_sum]
    let C : ℕ → MvPolynomial (Option (Fin 7)) ℂ := fun j ↦
      (if h : 1 ≤ j ∧ j ≤ 7 then B ⟨j - 1, by omega⟩ else 0) +
        B (Fin.last 7) * ((-1) ^ (7 - j) * MvPolynomial.esymm (Option (Fin 7)) ℂ (8 - j))
    refine ⟨fun k ↦ C k.1, fun k ↦ ?_, ?_⟩
    · dsimp [C]; apply MvPolynomial.IsSymmetric.add
      · split_ifs
        · exact hB _
        · exact MvPolynomial.IsSymmetric.zero
      · exact (hB _).mul ((isSymmetric_pow (MvPolynomial.IsSymmetric.neg
          MvPolynomial.IsSymmetric.one) _).mul (MvPolynomial.esymm_isSymmetric _ _ _))
    · conv_rhs => rw [Fin.sum_univ_succ]
      rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]; dsimp [C]
      simp only [pow_zero, mul_one, zero_add]
      rw [← add_assoc]; nth_rw 1 [add_comm]; rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : 1 ≤ r.1 + 1 ∧ r.1 + 1 ≤ 7 := ⟨by omega, by omega⟩
      have hBr : B r.castSucc = B ⟨r.1, by omega⟩ := rfl
      simp only [hr, and_self, ↓reduceDIte]; rw [hBr]; ring

/-- Module generation (Proposition 3.1, `maps.tex:39-50`): every $\mathcal{S}_8$-equivariant
polynomial map $P : \mathbf{C}^8 \to \mathcal{H}_x$ is a linear combination $\sum_{k=1}^7 I_k f_k$
over $\mathcal{S}_8$-invariant polynomials $I_1, \dots, I_7$. -/
theorem prop_genMaps (P : Fin 8 → MvPolynomial (Fin 8) ℂ)
    (heq : ∀ (σ : Equiv.Perm (Fin 8)) (i : Fin 8), MvPolynomial.rename σ (P i) = P (σ i))
    (htrace : ∑ i : Fin 8, P i = 0) :
    ∃ I : Fin 7 → MvPolynomial (Fin 8) ℂ,
      (∀ r : Fin 7, (I r).IsSymmetric) ∧
      (∀ i : Fin 8, P i = ∑ r : Fin 7,
        I r * (MvPolynomial.psum (Fin 8) ℂ (r.1 + 1) - 8 * MvPolynomial.X i ^ (r.1 + 1))) ∧
      (∀ (x : Fin 8 → ℂ) (i : Fin 8),
        MvPolynomial.aeval x (P i) =
          ∑ r : Fin 7, MvPolynomial.aeval x (I r) * basicMap8 (r.1 + 1) x i) := by
  let e : Fin 8 ≃ Option (Fin 7) := finSuccEquiv 7
  let P' : Option (Fin 7) → MvPolynomial (Option (Fin 7)) ℂ :=
    fun o ↦ MvPolynomial.rename e (P (e.symm o))
  have heq' : ∀ (τ : Equiv.Perm (Option (Fin 7))) (o : Option (Fin 7)),
      MvPolynomial.rename τ (P' o) = P' (τ o) := by
    intro τ o; let σ : Equiv.Perm (Fin 8) := e.trans (τ.trans e.symm)
    have hσ : (τ : Option (Fin 7) → Option (Fin 7)) ∘ e =
        (e : Fin 8 → Option (Fin 7)) ∘ σ := funext fun u ↦ by simp [σ]
    have hσ' : σ (e.symm o) = e.symm (τ o) := by simp [σ]
    dsimp [P']; rw [MvPolynomial.rename_rename, hσ, ← MvPolynomial.rename_rename, heq σ _, hσ']
  let Qpoly : Polynomial (MvPolynomial (Fin 7) ℂ) :=
    MvPolynomial.optionEquivLeft ℂ (Fin 7) (P' none)
  have hQcoeff : ∀ d : ℕ, (Qpoly.coeff d).IsSymmetric := by
    intro d τ; have hinv := heq' (Equiv.optionCongr τ) none
    simp only [Equiv.optionCongr_apply, Option.map_none] at hinv
    have hcomm : MvPolynomial.optionEquivLeft ℂ (Fin 7)
        (MvPolynomial.rename (Equiv.optionCongr τ) (P' none)) =
        Qpoly.map (MvPolynomial.rename τ).toRingHom := by
      dsimp [Qpoly]; generalize P' none = p0
      induction p0 using MvPolynomial.induction_on with
      | C r => simp [MvPolynomial.optionEquivLeft_C]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p o hp => cases o with
        | none => simp [map_mul, MvPolynomial.optionEquivLeft_X_none, hp]
        | some j => simp [map_mul, MvPolynomial.optionEquivLeft_X_some, hp]
    have hmap_eq : Qpoly.map (MvPolynomial.rename τ).toRingHom = Qpoly := by rw [← hcomm, hinv]
    simpa [Polynomial.coeff_map] using congr_arg (fun f ↦ f.coeff d) hmap_eq
  have hP'none_repr : P' none = ∑ d ∈ Qpoly.support,
      MvPolynomial.rename Option.some (Qpoly.coeff d) * (MvPolynomial.X none) ^ d := by
    rw [← (MvPolynomial.optionEquivLeft ℂ (Fin 7)).symm_apply_apply (P' none)]
    change (MvPolynomial.optionEquivLeft ℂ (Fin 7)).symm Qpoly = _
    conv_lhs => rw [Qpoly.as_sum_support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      MvPolynomial.optionEquivLeft_symm_X]; congr 1
    generalize Qpoly.coeff d = q0
    induction q0 using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.optionEquivLeft_symm_C_C]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, MvPolynomial.optionEquivLeft_symm_C_X, hp]
  have hP'sym : isSymmPolyInX0 (P' none) := by
    rw [hP'none_repr]; refine Finset.sum_induction _ isSymmPolyInX0 (fun _ _ ↦ isSymmPolyInX0_add)
      isSymmPolyInX0_zero fun d _ ↦ ?_
    exact isSymmPolyInX0_mul_X_none_pow d (isSymmPolyInX0_rename_of_isSymmetric (hQcoeff d))
  rcases hP'sym with ⟨D, S, hS, hP'D⟩
  choose B hB hm using X_none_pow_reduce
  let A' : Fin 8 → MvPolynomial (Option (Fin 7)) ℂ :=
    fun k ↦ ∑ m ∈ Finset.range (D + 1), S m * B m k
  have hA' : ∀ k : Fin 8, (A' k).IsSymmetric := fun k ↦
    Finset.sum_induction _ MvPolynomial.IsSymmetric (fun _ _ ha hb ↦ ha.add hb)
      MvPolynomial.IsSymmetric.zero fun m _ ↦ (hS m).mul (hB m k)
  have hP'none8 : P' none = ∑ k : Fin 8, A' k * (MvPolynomial.X none) ^ k.1 := by
    rw [hP'D]
    have h1 : ∀ m ∈ Finset.range (D + 1),
        S m * (MvPolynomial.X none : MvPolynomial (Option (Fin 7)) ℂ) ^ m =
          ∑ k : Fin 8, (S m * B m k) * (MvPolynomial.X none) ^ k.1 := fun m _ ↦ by
      rw [hm m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [A']; rw [Finset.sum_mul]
  let A : Fin 8 → MvPolynomial (Fin 8) ℂ := fun k ↦ MvPolynomial.rename e.symm (A' k)
  have hA : ∀ k : Fin 8, (A k).IsSymmetric := fun k ↦ (hA' k).rename e.symm
  have hP0 : P 0 = ∑ k : Fin 8, A k * (MvPolynomial.X 0) ^ k.1 := by
    have h0 : e.symm none = (0 : Fin 8) := e.injective (by simp [e])
    have hsymm : MvPolynomial.rename e.symm (P' none) = P 0 := by
      dsimp [P']; rw [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id, h0]
      rfl
    rw [← hsymm, hP'none8, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [A, h0]
  have hPi : ∀ i : Fin 8, P i = ∑ k : Fin 8, A k * (MvPolynomial.X i) ^ k.1 := by
    intro i; have hsw := heq (Equiv.swap 0 i) 0; simp only [Equiv.swap_apply_left] at hsw
    rw [← hsw, hP0, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, hA k (Equiv.swap 0 i), MvPolynomial.rename_X, Equiv.swap_apply_left]
  have hA0 : 8 * A 0 + ∑ r : Fin 7, A r.succ * MvPolynomial.psum (Fin 8) ℂ (r.1 + 1) = 0 := by
    have hsum := htrace; simp_rw [hPi] at hsum; rw [Finset.sum_comm, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.val_succ, ← Finset.mul_sum] at hsum; exact hsum
  let I : Fin 7 → MvPolynomial (Fin 8) ℂ := fun r ↦ MvPolynomial.C (-(1 / 8 : ℂ)) * A r.succ
  have hP_repr : ∀ i : Fin 8, P i = ∑ r : Fin 7,
      I r * (MvPolynomial.psum (Fin 8) ℂ (r.1 + 1) - 8 * MvPolynomial.X i ^ (r.1 + 1)) := by
    intro i; rw [hPi i, Fin.sum_univ_succ]
    have h8 : (8 : MvPolynomial (Fin 8) ℂ) * MvPolynomial.C (-(1 / 8 : ℂ)) = -1 := by
      rw [← map_ofNat MvPolynomial.C 8, ← map_mul]; norm_num
    have hA0' : A 0 = MvPolynomial.C (-(1 / 8 : ℂ)) *
        ∑ r : Fin 7, A r.succ * MvPolynomial.psum (Fin 8) ℂ (r.1 + 1) := by
      calc A 0 = -(8 * MvPolynomial.C (-(1 / 8 : ℂ)) * A 0) := by rw [h8]; ring
        _ = MvPolynomial.C (-(1 / 8 : ℂ)) *
              (∑ r : Fin 7, A r.succ * MvPolynomial.psum (Fin 8) ℂ (r.1 + 1)) := by
            linear_combination -MvPolynomial.C (-(1 / 8 : ℂ)) * hA0
    rw [hA0', Finset.mul_sum]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [I]
    calc MvPolynomial.C (-(1 / 8 : ℂ)) * (A r.succ * MvPolynomial.psum (Fin 8) ℂ (r.1 + 1)) +
          A r.succ * MvPolynomial.X i ^ (r.1 + 1)
        = MvPolynomial.C (-(1 / 8 : ℂ)) * A r.succ * MvPolynomial.psum (Fin 8) ℂ (r.1 + 1) -
            (8 * MvPolynomial.C (-(1 / 8 : ℂ))) * A r.succ * MvPolynomial.X i ^ (r.1 + 1) := by
          rw [h8]; ring
      _ = MvPolynomial.C (-(1 / 8 : ℂ)) * A r.succ *
            (MvPolynomial.psum (Fin 8) ℂ (r.1 + 1) - 8 * MvPolynomial.X i ^ (r.1 + 1)) := by ring
  refine ⟨I, fun r ↦ (MvPolynomial.IsSymmetric.C _).mul (hA _), hP_repr, fun x i ↦ ?_⟩
  rw [hP_repr i, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [MvPolynomial.psum, basicMap8_apply, powerSum8_apply]

/-! ### 2. Orthogonal gradient equivariance (`maps.tex:56-76`) -/

private lemma partialDeriv_comp_mulVec' {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ)
    {f : (Fin m → ℂ) → ℂ} (hf : Differentiable ℂ f) (i : Fin n) (x : Fin n → ℂ) :
    partialDeriv (fun y ↦ f (T.mulVec y)) i x =
      ∑ k : Fin m, T k i * partialDeriv f k (T.mulVec x) := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) := (Matrix.mulVecLin T).toContinuousLinearMap
  have hcomp : fderiv ℂ (fun y ↦ f (L y)) x = (fderiv ℂ f (L x)).comp L :=
    (hf (L x)).hasFDerivAt.comp x L.hasFDerivAt |>.fderiv
  have hL : L (Pi.single i 1) = ∑ k : Fin m, T k i • Pi.single k 1 := by
    ext r; simp [L, Pi.single_apply]
  change fderiv ℂ (fun y ↦ f (L y)) x (Pi.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, hL, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, smul_eq_mul]; rfl

/-- Orthogonal gradient equivariance (`maps.tex:56-68`): if $T^T T = I_n$ and $F(T x) = F(x)$
with $F$ differentiable, then $\nabla_x F(T x) = T (\nabla_x F(x))$. -/
theorem orthogonal_gradient_equivariant {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.transpose * T = 1) {F : (Fin n → ℂ) → ℂ} (hFd : Differentiable ℂ F)
    (hFinv : ∀ x, F (T.mulVec x) = F x) (x : Fin n → ℂ) :
    (fun i ↦ partialDeriv F i (T.mulVec x)) = T.mulVec (fun i ↦ partialDeriv F i x) := by
  have hTT : T * T.transpose = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hT
  have hgrad : (fun i ↦ partialDeriv F i x) =
      T.transpose.mulVec (fun k ↦ partialDeriv F k (T.mulVec x)) := by
    ext i; have hfun : (fun y ↦ F (T.mulVec y)) = F := funext hFinv
    have hc := partialDeriv_comp_mulVec' T hFd i x; rw [hfun] at hc
    simpa [Matrix.mulVec, dotProduct] using hc
  rw [hgrad, Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec]

theorem permMatrix8_transpose_mul (σ : Equiv.Perm (Fin 8)) :
    (permMatrix8 σ).transpose * permMatrix8 σ = 1 := by
  have hreal : (permMatrix8 σ).transpose = star (permMatrix8 σ) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.star_apply, permMatrix8_apply]
    split_ifs <;> simp
  rw [hreal]; exact permMatrix8_unitary σ

theorem permAct8_gradient_equivariant (σ : Equiv.Perm (Fin 8))
    {F : (Fin 8 → ℂ) → ℂ} (hFd : Differentiable ℂ F)
    (hFinv : ∀ x, F (permAct8 σ x) = F x) (x : Fin 8 → ℂ) :
    (fun i ↦ partialDeriv F i (permAct8 σ x)) =
      permAct8 σ (fun i ↦ partialDeriv F i x) := by
  rw [← permMatrix8_mulVec, ← permMatrix8_mulVec]
  exact orthogonal_gradient_equivariant (permMatrix8 σ) (permMatrix8_transpose_mul σ)
    hFd (fun y ↦ by rw [permMatrix8_mulVec]; exact hFinv y) x

theorem differentiable_powerSum8 (m : ℕ) : Differentiable ℂ (powerSum8 m) := by
  intro x; have hfun : powerSum8 m = ∑ i : Fin 8, fun y : Fin 8 → ℂ ↦ (y i) ^ m := by
    ext y; simp [powerSum8_apply]
  rw [hfun]
  exact DifferentiableAt.sum fun i _ ↦ (differentiableAt_pi.mp differentiableAt_id i).pow m

theorem partialDeriv_powerSum8 (m : ℕ) (i : Fin 8) (x : Fin 8 → ℂ) :
    partialDeriv (powerSum8 m) i x = (m : ℂ) * x i ^ (m - 1) := by
  let L : Fin 8 → (Fin 8 → ℂ) →L[ℂ] ℂ := fun j ↦
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 8 ↦ ℂ) j
  have hfun : powerSum8 m = ∑ j : Fin 8, fun y : Fin 8 → ℂ ↦ (L j y) ^ m := by
    ext y; simp [L, powerSum8_apply]
  have hdiff : ∀ j ∈ Finset.univ, DifferentiableAt ℂ (fun y : Fin 8 → ℂ ↦ (L j y) ^ m) x :=
    fun j _ ↦ ((L j).differentiable x).pow m
  rw [partialDeriv_apply, hfun, fderiv_sum hdiff, sum_apply, Finset.sum_eq_single i]
  · have hf := ((L i).hasFDerivAt (x := x)).pow m
    rw [hf.fderiv, smul_apply, smul_eq_mul, nsmul_eq_mul]; simp [L]
  · intro j _ hji; have hf := ((L j).hasFDerivAt (x := x)).pow m
    rw [hf.fderiv, smul_apply, smul_eq_mul, nsmul_eq_mul]; simp [L, hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- Relation between $f_k(x)$ and the gradient of $F_{k+1}(x)$ (`maps.tex:70-76`):
$(f_k(x))_i = F_k(x) - \frac{8}{k+1}\frac{\partial F_{k+1}}{\partial x_i}(x)$. -/
theorem basicMap8_eq_grad_sub (k : ℕ) (x : Fin 8 → ℂ) (i : Fin 8) :
    basicMap8 k x i =
      powerSum8 k x - (8 / ((k : ℂ) + 1)) * partialDeriv (powerSum8 (k + 1)) i x := by
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [basicMap8_apply, partialDeriv_powerSum8, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp [hk]

/-! ### 3. Reversed identity, reversed gradient, and $\mathcal{H}_u$ equivariants
(`maps.tex:84-130`) -/

/-- Reversed identity matrix $R_n = (\delta_{i + j = n - 1})$ (Definition 3.1, `maps.tex:88-90`). -/
@[expose] def revId (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

@[simp]
theorem revId_apply {n : ℕ} (i j : Fin n) :
    revId n i j = if i.rev = j then 1 else 0 := rfl

theorem revId_seven_eq_revId7 : revId 7 = revId7 := by
  ext i j; simp [revId_apply, revId7_apply]

/-- Reversed gradient $\nabla_u^r F(u) = R_n \nabla_u F(u)$ (Definition 3.1, `maps.tex:90`). -/
def revGrad {n : ℕ} (F : (Fin n → ℂ) → ℂ) (u : Fin n → ℂ) : Fin n → ℂ :=
  (revId n).mulVec (fun i ↦ partialDeriv F i u)

theorem revGrad_def {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    revGrad F = fun u ↦ (revId n).mulVec (fun i ↦ partialDeriv F i u) := by
  ext u i; simp [revGrad]

@[simp]
theorem revGrad_apply {n : ℕ} (F : (Fin n → ℂ) → ℂ) (u : Fin n → ℂ) (i : Fin n) :
    revGrad F u i = partialDeriv F i.rev u := by
  simp only [revGrad, Matrix.mulVec, dotProduct, revId_apply]
  rw [Finset.sum_eq_single i.rev]; · simp
  · intro j _ hj; simp [hj.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- Coordinate transformation of gradients to $\mathcal{H}_u$ (Proposition 3.3, `maps.tex:96-103`):
for differentiable $F : \mathbf{C}^8 \to \mathbf{C}$ and $\Phi(u) = F(\overline{H^T} u)$,
$H \nabla_x F(\overline{H^T} u) = \nabla_u^r \Phi(u)$. -/
theorem prop_Hmaps {F : (Fin 8 → ℂ) → ℂ} (hFd : Differentiable ℂ F) (u : Fin 7 → ℂ) :
    matrixH.mulVec (fun m ↦ partialDeriv F m (matrixH.conjTranspose.mulVec u)) =
      revGrad (fun v ↦ F (matrixH.conjTranspose.mulVec v)) u := by
  ext r; rw [revGrad_apply, partialDeriv_comp_mulVec' matrixH.conjTranspose hFd r.rev u]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconj := congr_arg (fun M : Matrix (Fin 7) (Fin 8) ℂ ↦ M r.rev m) conj_matrixH_eq
  simp only [Matrix.map_apply, Matrix.mul_apply, revId7_apply] at hconj
  rw [Finset.sum_eq_single r] at hconj
  · simp only [Fin.rev_rev, ↓reduceIte, one_mul] at hconj
    have hH : matrixH.conjTranspose m r.rev = matrixH r m := by
      rw [Matrix.conjTranspose_apply]; exact hconj
    rw [hH, mul_comm]
  · intro k _ hk; simp [hk.symm]
  · intro hr; exact False.elim (hr (Finset.mem_univ _))

private theorem omega8_pow_mod (k : ℕ) : omega8 ^ k = omega8 ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8]
  rw [pow_add, pow_mul, omega8_pow_eight, one_pow, one_mul]

private theorem omega8_pow_eight_add (k : ℕ) : omega8 ^ (k + 8) = omega8 ^ k := by
  rw [pow_add, omega8_pow_eight, mul_one]

private theorem omega8_pow_four' : omega8 ^ 4 = -1 := omega8_pow_four
private theorem omega8_pow_five' : omega8 ^ 5 = -omega8 := by
  rw [show omega8 ^ 5 = omega8 ^ 4 * omega8 by ring, omega8_pow_four]; ring
private theorem omega8_pow_six' : omega8 ^ 6 = -omega8 ^ 2 := by
  rw [show omega8 ^ 6 = omega8 ^ 4 * omega8 ^ 2 by ring, omega8_pow_four]; ring
private theorem omega8_pow_seven' : omega8 ^ 7 = -omega8 ^ 3 := by
  rw [show omega8 ^ 7 = omega8 ^ 4 * omega8 ^ 3 by ring, omega8_pow_four]; ring

private theorem matrixH_mulVec_ones : matrixH.mulVec (fun _ : Fin 8 ↦ (1 : ℂ)) = 0 := by
  have hcol : ∀ r : Fin 7, ∑ m : Fin 8, matrixH r m = 0 := by
    intro r; simp only [matrixH_apply, ← Finset.mul_sum, mul_eq_zero]; right
    fin_cases r <;>
      simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      norm_num <;>
      simp only [omega8_pow_eight_add, pow_zero, omega8_pow_four', omega8_pow_five',
        omega8_pow_six', omega8_pow_seven'] <;>
      ring
  ext r; rw [Matrix.mulVec, dotProduct]; simpa using hcol r

/-- Generating $\mathcal{H}_u$-equivariant map $\phi_k(u) = H f_k(\overline{H^T} u)$
(`maps.tex:80, 109`). -/
def phiMap (k : ℕ) (u : Fin 7 → ℂ) : Fin 7 → ℂ :=
  matrixH.mulVec (basicMap8 k (matrixH.conjTranspose.mulVec u))

theorem phiMap_def (k : ℕ) :
    phiMap k = fun u ↦ matrixH.mulVec (basicMap8 k (matrixH.conjTranspose.mulVec u)) := by
  ext u i; simp [phiMap]

@[simp]
theorem phiMap_apply (k : ℕ) (u : Fin 7 → ℂ) (i : Fin 7) :
    phiMap k u i = matrixH.mulVec (basicMap8 k (matrixH.conjTranspose.mulVec u)) i := by
  simp [phiMap]

/-- Reversed-gradient formula for $\phi_k(u)$ (Equation (3.2), `maps.tex:111-113`):
$\phi_k(u) = -\frac{8}{k+1} \nabla_u^r \Phi_{k+1}(u)$. -/
theorem eq_equiv (k : ℕ) (u : Fin 7 → ℂ) :
    phiMap k u = -(8 / ((k : ℂ) + 1)) • revGrad (phiInv (k + 1)) u := by
  let x := matrixH.conjTranspose.mulVec u
  have hvec : basicMap8 k x =
      powerSum8 k x • (fun _ : Fin 8 ↦ (1 : ℂ)) -
        (8 / ((k : ℂ) + 1)) • (fun i ↦ partialDeriv (powerSum8 (k + 1)) i x) := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    exact basicMap8_eq_grad_sub k x i
  have hphi : (fun v ↦ powerSum8 (k + 1) (matrixH.conjTranspose.mulVec v)) = phiInv (k + 1) := by
    ext v; rfl
  rw [phiMap, hvec, Matrix.mulVec_sub, Matrix.mulVec_smul, matrixH_mulVec_ones, smul_zero,
    zero_sub, Matrix.mulVec_smul, prop_Hmaps (differentiable_powerSum8 (k + 1)) u, hphi, neg_smul]

private theorem complex_sqrt_two_ne_zero' : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have hsq := congr_arg (· ^ 2) h
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [h2] at hsq; norm_num at hsq

private noncomputable def coordProj7 (r : Fin 7) : (Fin 7 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) r

private lemma coordProj7_apply (r : Fin 7) (v : Fin 7 → ℂ) : coordProj7 r v = v r := rfl

private lemma hasFDerivAt_coordProj7 (r : Fin 7) (u : Fin 7 → ℂ) :
    HasFDerivAt (fun v : Fin 7 → ℂ ↦ v r) (coordProj7 r) u :=
  (coordProj7 r).hasFDerivAt

private theorem partialDeriv_phiInv_two (i : Fin 7) (u : Fin 7 → ℂ) :
    partialDeriv (phiInv 2) i u = 2 * u i.rev := by
  have hfun : phiInv 2 = fun v : Fin 7 → ℂ ↦
      v 3 ^ 2 + 2 * v 2 * v 4 + 2 * v 1 * v 5 + 2 * v 0 * v 6 :=
    funext phiInv_two_eq
  rw [partialDeriv_apply, hfun]
  have hd := (((((hasFDerivAt_coordProj7 3 u).pow 2).add
    (((hasFDerivAt_coordProj7 2 u).const_mul 2).mul (hasFDerivAt_coordProj7 4 u))).add
    (((hasFDerivAt_coordProj7 1 u).const_mul 2).mul (hasFDerivAt_coordProj7 5 u))).add
    (((hasFDerivAt_coordProj7 0 u).const_mul 2).mul (hasFDerivAt_coordProj7 6 u)))
  refine (congr_arg (fun L : (Fin 7 → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) hd.fderiv).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, coordProj7_apply, Pi.single_apply]
  fin_cases i <;> simp <;> ring

/-- Explicit degree-$1$ generating map $\phi_1(u) = -8 u$ (`maps.tex:120`). -/
theorem phiMap_one_eq (u : Fin 7 → ℂ) :
    phiMap 1 u = (-8 : ℂ) • u := by
  ext i; rw [eq_equiv 1 u, Pi.smul_apply, smul_eq_mul, revGrad_apply, partialDeriv_phiInv_two,
    Fin.rev_rev, Pi.smul_apply, smul_eq_mul]; norm_num; ring

private theorem partialDeriv_phiInv_three (i : Fin 7) (u : Fin 7 → ℂ) :
    partialDeriv (phiInv 3) i u = (3 / (2 * Real.sqrt 2 : ℂ)) *
      match i with
      | 0 => 2 * (u 2 * u 3 + u 1 * u 4 + u 0 * u 5)
      | 1 => u 2 ^ 2 + 2 * u 1 * u 3 + 2 * u 0 * u 4 + u 6 ^ 2
      | 2 => 2 * (u 1 * u 2 + u 0 * u 3 + u 5 * u 6)
      | 3 => u 1 ^ 2 + 2 * u 0 * u 2 + u 5 ^ 2 + 2 * u 4 * u 6
      | 4 => 2 * (u 0 * u 1 + u 4 * u 5 + u 3 * u 6)
      | 5 => u 0 ^ 2 + u 4 ^ 2 + 2 * u 3 * u 5 + 2 * u 2 * u 6
      | 6 => 2 * (u 3 * u 4 + u 2 * u 5 + u 1 * u 6) := by
  let c : ℂ := 3 / (2 * Real.sqrt 2 : ℂ)
  have hfun : phiInv 3 = fun v : Fin 7 → ℂ ↦ c *
      (v 1 * v 2 ^ 2 + v 1 ^ 2 * v 3 + 2 * v 0 * v 2 * v 3 +
        2 * v 0 * v 1 * v 4 + v 0 ^ 2 * v 5 + v 4 ^ 2 * v 5 +
        v 3 * v 5 ^ 2 + 2 * v 3 * v 4 * v 6 + 2 * v 2 * v 5 * v 6 +
        v 1 * v 6 ^ 2) := funext phiInv_three_eq
  rw [partialDeriv_apply, hfun]
  have hd := (((((((((((hasFDerivAt_coordProj7 1 u).mul ((hasFDerivAt_coordProj7 2 u).pow 2)).add
    (((hasFDerivAt_coordProj7 1 u).pow 2).mul (hasFDerivAt_coordProj7 3 u))).add
    ((((hasFDerivAt_coordProj7 0 u).const_mul 2).mul (hasFDerivAt_coordProj7 2 u)).mul
      (hasFDerivAt_coordProj7 3 u))).add
    ((((hasFDerivAt_coordProj7 0 u).const_mul 2).mul (hasFDerivAt_coordProj7 1 u)).mul
      (hasFDerivAt_coordProj7 4 u))).add
    (((hasFDerivAt_coordProj7 0 u).pow 2).mul (hasFDerivAt_coordProj7 5 u))).add
    (((hasFDerivAt_coordProj7 4 u).pow 2).mul (hasFDerivAt_coordProj7 5 u))).add
    ((hasFDerivAt_coordProj7 3 u).mul ((hasFDerivAt_coordProj7 5 u).pow 2))).add
    ((((hasFDerivAt_coordProj7 3 u).const_mul 2).mul (hasFDerivAt_coordProj7 4 u)).mul
      (hasFDerivAt_coordProj7 6 u))).add
    ((((hasFDerivAt_coordProj7 2 u).const_mul 2).mul (hasFDerivAt_coordProj7 5 u)).mul
      (hasFDerivAt_coordProj7 6 u))).add
    ((hasFDerivAt_coordProj7 1 u).mul ((hasFDerivAt_coordProj7 6 u).pow 2))).const_mul c
  refine (congr_arg (fun L : (Fin 7 → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) hd.fderiv).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, coordProj7_apply, Pi.single_apply, c]
  fin_cases i <;> simp <;> ring

/-- Explicit degree-$2$ generating map $\phi_2(u)$ (`maps.tex:122-129`). -/
theorem phiMap_two_eq (u : Fin 7 → ℂ) :
    phiMap 2 u = (-2 * (Real.sqrt 2 : ℂ)) •
      ![2 * (u 3 * u 4 + u 2 * u 5 + u 1 * u 6),
        u 0 ^ 2 + u 4 ^ 2 + 2 * u 3 * u 5 + 2 * u 2 * u 6,
        2 * (u 0 * u 1 + u 4 * u 5 + u 3 * u 6),
        u 1 ^ 2 + 2 * u 0 * u 2 + u 5 ^ 2 + 2 * u 4 * u 6,
        2 * (u 1 * u 2 + u 0 * u 3 + u 5 * u 6),
        u 2 ^ 2 + 2 * u 1 * u 3 + 2 * u 0 * u 4 + u 6 ^ 2,
        2 * (u 2 * u 3 + u 1 * u 4 + u 0 * u 5)] := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hcoeff : (8 / (3 : ℂ)) * (3 / (2 * (Real.sqrt 2 : ℂ))) =
      2 * (Real.sqrt 2 : ℂ) := by
    field_simp [complex_sqrt_two_ne_zero']; linear_combination -4 * hsqrt
  ext i; rw [eq_equiv 2 u, Pi.smul_apply, smul_eq_mul, revGrad_apply, partialDeriv_phiInv_three]
  fin_cases i <;>
    simp only [Fin.rev, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_ofNat] <;>
    norm_num <;>
    rw [← mul_assoc, hcoeff]

/-! ### 4. Fixed-point & invariant-subspace preservation and degree grading
(`maps.tex:135-170`) -/

/-- $\mathcal{S}_8$-equivariant maps preserve fixed points of any group element
(`maps.tex:137-140`). -/
theorem equivariant_fixes_fixedPoint {f : (Fin 8 → ℂ) → (Fin 8 → ℂ)}
    (hf : ∀ (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ), f (permAct8 σ x) = permAct8 σ (f x))
    {σ : Equiv.Perm (Fin 8)} {x : Fin 8 → ℂ} (hx : permAct8 σ x = x) :
    permAct8 σ (f x) = f x := by
  rw [← hf σ x, hx]

/-- Every $\mathcal{S}_8$-equivariant self-map of $\mathcal{H}_x$ maps each $28$-hyperplane
$\mathcal{L}^5_{28_{ij}}$ into itself (`maps.tex:142-154`). -/
theorem equivariant_mapsTo_hyperplane28
    {f : traceZeroHyperplane8 → traceZeroHyperplane8}
    (hf : ∀ (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8),
      f (permHyperplaneAct8 σ x) = permHyperplaneAct8 σ (f x))
    (i j : Fin 8) :
    Set.MapsTo f (hyperplane28 i j) (hyperplane28 i j) := by
  intro x hx; rw [SetLike.mem_coe] at hx ⊢
  have hfix : permHyperplaneAct8 (Equiv.swap i j) (f x) = f x := by
    rw [← hf (Equiv.swap i j) x, swap_fixes_hyperplane28 i j hx]
  rw [mem_hyperplane28_iff]
  have hi := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) hfix
  simp only [permHyperplaneAct8_coe_apply, Equiv.swap_inv, Equiv.swap_apply_left] at hi
  exact hi.symm

/-- Consequently, every $\mathcal{S}_8$-equivariant self-map of $\mathcal{H}_x$ preserves every
intersection of $28$-hyperplanes (`maps.tex:152-154`), including all special planes and lines. -/
theorem equivariant_mapsTo_inf
    {f : traceZeroHyperplane8 → traceZeroHyperplane8}
    {S₁ S₂ : Submodule ℂ traceZeroHyperplane8}
    (h₁ : Set.MapsTo f S₁ S₁) (h₂ : Set.MapsTo f S₂ S₂) :
    Set.MapsTo f (S₁ ⊓ S₂ : Submodule ℂ traceZeroHyperplane8)
      (S₁ ⊓ S₂ : Submodule ℂ traceZeroHyperplane8) := by
  rw [Submodule.coe_inf]; exact fun x hx ↦ ⟨h₁ hx.1, h₂ hx.2⟩

theorem equivariant_mapsTo_iInf
    {f : traceZeroHyperplane8 → traceZeroHyperplane8}
    (hf : ∀ (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8),
      f (permHyperplaneAct8 σ x) = permHyperplaneAct8 σ (f x))
    (s : Finset (Fin 8 × Fin 8)) :
    Set.MapsTo f (⨅ p ∈ s, hyperplane28 p.1 p.2 : Submodule ℂ traceZeroHyperplane8)
      (⨅ p ∈ s, hyperplane28 p.1 p.2 : Submodule ℂ traceZeroHyperplane8) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Set.mapsTo_univ]
  | insert a s _ ih =>
    rw [Finset.iInf_insert]
    exact equivariant_mapsTo_inf (equivariant_mapsTo_hyperplane28 hf a.1 a.2) ih

theorem equivariant_mapsTo_line28
    {f : traceZeroHyperplane8 → traceZeroHyperplane8}
    (hf : ∀ (σ : Equiv.Perm (Fin 8)) (x : traceZeroHyperplane8),
      f (permHyperplaneAct8 σ x) = permHyperplaneAct8 σ (f x))
    (i j : Fin 8) :
    Set.MapsTo f (line28 i j) (line28 i j) := by
  intro x hx; rw [SetLike.mem_coe, mem_line28_iff] at hx ⊢
  intro m n hmi hmj hni hnj
  have hmn : x ∈ hyperplane28 m n := (mem_hyperplane28_iff m n x).mpr (hx m n hmi hmj hni hnj)
  exact (mem_hyperplane28_iff m n (f x)).mp (equivariant_mapsTo_hyperplane28 hf m n hmn)

/-- Degree-graded module property (`maps.tex:161-165`): multiplying an $\mathcal{S}_8$-invariant
map of degree $\ell$ by an $\mathcal{S}_8$-equivariant map of degree $m$ yields an
$\mathcal{S}_8$-equivariant map of degree $\ell + m$. -/
theorem invariant_smul_equivariant {ℓ m : ℕ}
    {F : (Fin 8 → ℂ) → ℂ} {g : (Fin 8 → ℂ) → (Fin 8 → ℂ)}
    (hFinv : ∀ (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ), F (permAct8 σ x) = F x)
    (hFhom : ∀ (c : ℂ) (x : Fin 8 → ℂ), F (c • x) = c ^ ℓ * F x)
    (hgeq : ∀ (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ), g (permAct8 σ x) = permAct8 σ (g x))
    (hghom : ∀ (c : ℂ) (x : Fin 8 → ℂ), g (c • x) = c ^ m • g x) :
    (∀ (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ),
      (fun y ↦ F y • g y) (permAct8 σ x) = permAct8 σ ((fun y ↦ F y • g y) x)) ∧
    (∀ (c : ℂ) (x : Fin 8 → ℂ),
      (fun y ↦ F y • g y) (c • x) = c ^ (ℓ + m) • (fun y ↦ F y • g y) x) := by
  refine ⟨fun σ x ↦ ?_, fun c x ↦ ?_⟩
  · dsimp only; rw [hFinv, hgeq, map_smul]
  · dsimp only; rw [hFhom, hghom, pow_add, smul_smul, ← mul_smul]; congr 1; ring

/-! ### 5. The special degree-$4$ map $g_4$ in $u$-, $x$-, and $v$-coordinates
(`maps.tex:172-227`) -/

/-- The special degree-$4$ map $g_4(u) = -2\Phi_3(u)\phi_1(u) - 9\Phi_2(u)\phi_2(u) + 84\phi_4(u)$
in $\mathcal{H}_u$ coordinates (Equation (3.3), `maps.tex:195-197`). -/
def g4MapU (u : Fin 7 → ℂ) : Fin 7 → ℂ :=
  (-2 * phiInv 3 u) • phiMap 1 u - (9 * phiInv 2 u) • phiMap 2 u + (84 : ℂ) • phiMap 4 u

theorem g4MapU_def :
    g4MapU = fun u ↦ (-2 * phiInv 3 u) • phiMap 1 u - (9 * phiInv 2 u) • phiMap 2 u +
      (84 : ℂ) • phiMap 4 u := by ext u i; simp [g4MapU]

@[simp] theorem g4MapU_apply (u : Fin 7 → ℂ) (i : Fin 7) :
    g4MapU u i = ((-2 * phiInv 3 u) • phiMap 1 u - (9 * phiInv 2 u) • phiMap 2 u +
      (84 : ℂ) • phiMap 4 u) i := by simp [g4MapU]

/-- The special degree-$4$ map $g_4(x) = -2 F_3(x) f_1(x) - 9 F_2(x) f_2(x) + 84 f_4(x)$
in $x$-coordinates (Equation (3.3), `maps.tex:195-197`). -/
def g4MapX (x : Fin 8 → ℂ) : Fin 8 → ℂ :=
  (-2 * powerSum8 3 x) • basicMap8 1 x - (9 * powerSum8 2 x) • basicMap8 2 x +
    (84 : ℂ) • basicMap8 4 x

theorem g4MapX_def :
    g4MapX = fun x ↦ (-2 * powerSum8 3 x) • basicMap8 1 x - (9 * powerSum8 2 x) • basicMap8 2 x +
      (84 : ℂ) • basicMap8 4 x := by ext x i; simp [g4MapX]

@[simp] theorem g4MapX_apply (x : Fin 8 → ℂ) (i : Fin 8) :
    g4MapX x i = ((-2 * powerSum8 3 x) • basicMap8 1 x - (9 * powerSum8 2 x) • basicMap8 2 x +
      (84 : ℂ) • basicMap8 4 x) i := by simp [g4MapX]

theorem g4MapX_mem_traceZeroHyperplane8 (x : Fin 8 → ℂ) :
    g4MapX x ∈ traceZeroHyperplane8 := by
  rw [g4MapX]
  exact Submodule.add_mem _
    (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (basicMap8_mem_traceZeroHyperplane8 1 x))
      (Submodule.smul_mem _ _ (basicMap8_mem_traceZeroHyperplane8 2 x)))
    (Submodule.smul_mem _ _ (basicMap8_mem_traceZeroHyperplane8 4 x))

theorem g4MapX_permAct8 (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → ℂ) :
    g4MapX (permAct8 σ x) = permAct8 σ (g4MapX x) := by
  have hF : ∀ k, powerSum8 k (permAct8 σ x) = powerSum8 k x := fun k ↦ by
    simpa [powerSum8_apply, permAct8_apply] using Equiv.sum_comp σ.symm (fun i ↦ x i ^ k)
  rw [g4MapX, g4MapX, hF 3, hF 2, basicMap8_permAct8 1, basicMap8_permAct8 2,
    basicMap8_permAct8 4, map_add, map_sub, map_smul, map_smul, map_smul]

theorem g4MapX_smul (c : ℂ) (x : Fin 8 → ℂ) :
    g4MapX (c • x) = c ^ 4 • g4MapX x := by
  have hF : ∀ k, powerSum8 k (c • x) = c ^ k * powerSum8 k x := fun k ↦ by
    simp only [powerSum8_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ext i
  simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hF 3, hF 2, basicMap8_smul]
  ring

/-- Relation $g_4(u) = H g_4(\overline{H^T} u)$ between $\mathcal{H}_u$ and $\mathcal{H}_x$
coordinates (`maps.tex:80, 195-197`). -/
theorem g4MapU_eq_conj_g4MapX (u : Fin 7 → ℂ) :
    g4MapU u = matrixH.mulVec (g4MapX (matrixH.conjTranspose.mulVec u)) := by
  rw [g4MapU, g4MapX, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

theorem g4MapU_toHyperplaneCoord (x : traceZeroHyperplane8) :
    g4MapU (toHyperplaneCoord x) = matrixH.mulVec (g4MapX x.1) := by
  have hfrom : matrixH.conjTranspose.mulVec (toHyperplaneCoord x) = x.1 :=
    congr_arg Subtype.val (fromHyperplaneCoord_toHyperplaneCoord x)
  rw [g4MapU_eq_conj_g4MapX, hfrom]

/-- Exact scaling identification $g_4(x) = 172032 \cdot g_{\alpha}(x)$ with the normalized
critical $4$-map `fourMapFamily 8 (alpha1Crit 8) (alpha2Crit 8) (alpha3Crit 8)`
(Equation (3.3), `maps.tex:195-197`). -/
theorem g4MapX_eq_scale_fourMapFamily (x : Fin 8 → ℂ) :
    g4MapX x =
      (172032 : ℂ) • fourMapFamily 8 (alpha1Crit 8) (alpha2Crit 8) (alpha3Crit 8) x := by
  obtain ⟨ha1, ha2, ha3, _, _, _⟩ := fourMapCrit_eight_params
  ext i
  simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    fourMapFamily_apply, ha1, ha2, ha3, basicMap8_apply, powerSum8_apply, powerSum_apply]
  ring

/-- Degree-$m$ elementary symmetric polynomial $S_m(\widehat{v_k})$ in the six variables
$\widehat{v_k} = (v_j)_{j \neq k}$ (`maps.tex:207-212`). -/
def esymmHat (m : ℕ) (v : Fin 7 → ℂ) (k : Fin 7) : ℂ :=
  ∑ s ∈ (Finset.univ.erase k).powersetCard m, ∏ j ∈ s, v j

theorem esymmHat_apply (m : ℕ) (v : Fin 7 → ℂ) (k : Fin 7) :
    esymmHat m v k = ∑ s ∈ (Finset.univ.erase k).powersetCard m, ∏ j ∈ s, v j := by
  simp [esymmHat]

/-- The $v$-coordinate degree-$4$ map $g_4(v) = [v_1 T_1(v), \dots, v_7 T_7(v)]$ where
$T_k(v) = 7 v_k^3 - 4 v_k^2 S_1(\widehat{v_k}) + 2 v_k S_2(\widehat{v_k}) - S_3(\widehat{v_k})$
(`maps.tex:204-212`). -/
def g4MapV (v : Fin 7 → ℂ) (k : Fin 7) : ℂ :=
  v k * (7 * v k ^ 3 - 4 * v k ^ 2 * esymmHat 1 v k +
    2 * v k * esymmHat 2 v k - esymmHat 3 v k)

theorem g4MapV_def :
    g4MapV = fun v k ↦ v k * (7 * v k ^ 3 - 4 * v k ^ 2 * esymmHat 1 v k +
      2 * v k * esymmHat 2 v k - esymmHat 3 v k) := by ext v k; simp [g4MapV]

@[simp] theorem g4MapV_apply (v : Fin 7 → ℂ) (k : Fin 7) :
    g4MapV v k = v k * (7 * v k ^ 3 - 4 * v k ^ 2 * esymmHat 1 v k +
      2 * v k * esymmHat 2 v k - esymmHat 3 v k) := by simp [g4MapV]

private lemma esymmHat_one_eq (v : Fin 7 → ℂ) (k : Fin 7) :
    esymmHat 1 v k = (∑ j, v j) - v k := by
  rw [esymmHat, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  rw [← Finset.sum_erase_add Finset.univ v (Finset.mem_univ k)]; ring

private lemma two_mul_esymm_two_finset (s : Finset (Fin 7)) (v : Fin 7 → ℂ) :
    2 * ∑ t ∈ s.powersetCard 2, ∏ j ∈ t, v j = (∑ j ∈ s, v j) ^ 2 - ∑ j ∈ s, v j ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (∅ : Finset (Fin 7)).powersetCard 2 = ∅ := by
      ext t
      simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl
      simp
    rw [hemp]; simp
  | @insert a s ha ih =>
    rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image,
      Finset.powersetCard_one, Finset.sum_map, Finset.sum_insert ha, Finset.sum_insert ha]
    · have h1 : ∑ x ∈ s, ∏ j ∈ insert a ({x} : Finset (Fin 7)), v j = v a * ∑ x ∈ s, v x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.prod_insert (by simp [(ne_of_mem_of_not_mem hx ha).symm]), Finset.prod_singleton]
      simp only [Function.Embedding.coeFn_mk] at h1 ⊢; rw [h1]; linear_combination ih
    · intro u hu v' hv' huv
      have hu0 : a ∉ u := fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)
      have hv0 : a ∉ v' := fun h ↦ ha ((Finset.mem_powersetCard.mp hv').1 h)
      simpa [Finset.erase_insert hu0, Finset.erase_insert hv0] using
        congr_arg (fun w : Finset (Fin 7) ↦ w.erase a) huv
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self _ _))

private lemma esymmHat_two_eq (v : Fin 7 → ℂ) (k : Fin 7) :
    esymmHat 2 v k = (((∑ j, v j) - v k) ^ 2 - ((∑ j, v j ^ 2) - v k ^ 2)) / 2 := by
  have h1 : ∑ j ∈ Finset.univ.erase k, v j = (∑ j, v j) - v k := by
    have := Finset.sum_erase_add Finset.univ v (Finset.mem_univ k); linear_combination this
  have h2 : ∑ j ∈ Finset.univ.erase k, v j ^ 2 = (∑ j, v j ^ 2) - v k ^ 2 := by
    have := Finset.sum_erase_add Finset.univ (fun j ↦ v j ^ 2) (Finset.mem_univ k)
    linear_combination this
  have h := two_mul_esymm_two_finset (Finset.univ.erase k) v
  rw [h1, h2] at h; rw [esymmHat]; linear_combination (1 / 2 : ℂ) * h

/-- Restriction of $g_4(v)$ to the $28$-line $\{v_i = x, v_j = y, v_k = 0 \;(k \neq i, j)\}$
(`maps.tex:214-226`): for $k \in \{i, j\}$, $S_2(\widehat{v_k}) = S_3(\widehat{v_k}) = 0$, and in
$z = x / y$ the map restricts to $z \mapsto -z^3 \frac{7 z - 4}{4 z - 7}$. -/
theorem g4MapV_line28_restriction {i j : Fin 7} (hij : i ≠ j) (x y : ℂ)
    {v : Fin 7 → ℂ} (hvi : v i = x) (hvj : v j = y) (hvk : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    (esymmHat 2 v i = 0 ∧ esymmHat 3 v i = 0 ∧
     esymmHat 2 v j = 0 ∧ esymmHat 3 v j = 0 ∧
     (∀ k, esymmHat 3 v k = 0)) ∧
    (g4MapV v i = x ^ 3 * (7 * x - 4 * y) ∧
     g4MapV v j = -y ^ 3 * (4 * x - 7 * y) ∧
     ∀ k, k ≠ i → k ≠ j → g4MapV v k = 0) ∧
    (y ≠ 0 → 4 * (x / y) - 7 ≠ 0 →
      g4MapV v i / g4MapV v j = lineRestrictionGeneral 8 (x / y)) := by
  have hvanish : ∀ (k : Fin 7) (m : ℕ), 2 ≤ m → (k = i ∨ k = j ∨ 3 ≤ m) → esymmHat m v k = 0 := by
    intro k m hm hcond; rw [esymmHat]; refine Finset.sum_eq_zero fun s hs ↦ ?_
    rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
    have hex : ∃ l ∈ s, l ≠ i ∧ l ≠ j := by
      by_contra hall; push Not at hall
      have hsub' : s ⊆ ({i, j} : Finset (Fin 7)).erase k := by
        intro l hl; rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hlk ↦ Finset.notMem_erase k Finset.univ (hsub (hlk ▸ hl)), ?_⟩
        by_cases hli : l = i; · exact Or.inl hli
        · exact Or.inr (hall l hl hli)
      have hle := Finset.card_le_card hsub'; rw [hcard] at hle
      rcases hcond with rfl | rfl | hm3
      · have hsub1 : (({k, j} : Finset (Fin 7)).erase k) ⊆ {j} := by
          intro l hl; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hl
          exact Finset.mem_singleton.mpr (hl.2.resolve_left hl.1)
        have hle1 := Finset.card_le_card hsub1; rw [Finset.card_singleton] at hle1; omega
      · have hsub1 : (({i, k} : Finset (Fin 7)).erase k) ⊆ {i} := by
          intro l hl; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hl
          exact Finset.mem_singleton.mpr (hl.2.resolve_right hl.1)
        have hle1 := Finset.card_le_card hsub1; rw [Finset.card_singleton] at hle1; omega
      · have hle2 := le_trans (Finset.card_erase_le (a := k) (s := ({i, j} : Finset (Fin 7))))
          (Finset.card_insert_le i {j})
        rw [Finset.card_singleton] at hle2; omega
    rcases hex with ⟨l, hls, hli, hlj⟩; exact Finset.prod_eq_zero hls (hvk l hli hlj)
  have hs1 : ∀ {a b : Fin 7}, a ≠ b → (∀ k, k ≠ a → k ≠ b → v k = 0) → esymmHat 1 v a = v b := by
    intro a b hab hzero
    rw [esymmHat_one_eq, ← Finset.add_sum_erase Finset.univ v (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) v
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, v k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hk; exact hzero k hk.2.1 hk.1
    rw [hrest]; ring
  have hs1i : esymmHat 1 v i = y := hvj ▸ hs1 hij hvk
  have hs1j : esymmHat 1 v j = x := hvi ▸ hs1 hij.symm fun k hkj hki ↦ hvk k hki hkj
  have hgi : g4MapV v i = x ^ 3 * (7 * x - 4 * y) := by
    rw [g4MapV_apply, hvi, hs1i, hvanish i 2 (le_refl 2) (Or.inl rfl),
      hvanish i 3 (by omega) (Or.inl rfl)]; ring
  have hgj : g4MapV v j = -y ^ 3 * (4 * x - 7 * y) := by
    rw [g4MapV_apply, hvj, hs1j, hvanish j 2 (le_refl 2) (Or.inr (Or.inl rfl)),
      hvanish j 3 (by omega) (Or.inr (Or.inl rfl))]; ring
  refine ⟨⟨hvanish i 2 (le_refl 2) (Or.inl rfl), hvanish i 3 (by omega) (Or.inl rfl),
      hvanish j 2 (le_refl 2) (Or.inr (Or.inl rfl)), hvanish j 3 (by omega) (Or.inr (Or.inl rfl)),
      fun k ↦ hvanish k 3 (by omega) (Or.inr (Or.inr (le_refl 3)))⟩,
    ⟨hgi, hgj, fun k hki hkj ↦ by simp [g4MapV_apply, hvk k hki hkj]⟩,
    fun hy hden ↦ ?_⟩
  rw [hgi, hgj, lineRestrictionGeneral_apply]; norm_num; field_simp [hy, hden]

/-- Source discrepancy verification (`maps.tex:216-221`): for $k \notin \{i, j\}$ (here $i=0, j=1,
k=2$) and $v_0 = x, v_1 = y, v_m = 0$ ($m \neq 0, 1$), $S_2(\widehat{v_k}) = x y \neq 0$ when
$x y \neq 0$, whereas $S_2(\widehat{v_k}) = 0$ holds only for $k \in \{i, j\}$. -/
theorem erratum_maps_esymmHat_two (x y : ℂ) :
    let v : Fin 7 → ℂ := fun m ↦ if m = 0 then x else if m = 1 then y else 0
    esymmHat 2 v 2 = x * y ∧ (x ≠ 0 → y ≠ 0 → esymmHat 2 v 2 ≠ 0) := by
  intro v
  have heq : esymmHat 2 v 2 = x * y := by
    rw [esymmHat_two_eq]; simp only [Fin.sum_univ_seven, v]; norm_num; ring
  exact ⟨heq, fun hx hy ↦ by rw [heq]; exact mul_ne_zero hx hy⟩

/-! ### 6. Attracting dynamics & Julia set on $\mathcal{L}^1_{28_{ij}}$ (`maps.tex:228-255`) -/

/-- Homogeneous action of $g_4|_{\mathcal{L}^1_{28_{ij}}}$ on $[x : y] \in \mathbf{CP}^1$:
$(x, y) \mapsto (x^3(7x - 4y),\; -y^3(4x - 7y))$ (`maps.tex:224-226`). -/
def g4LineHom (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 ^ 3 * (7 * p.1 - 4 * p.2), -p.2 ^ 3 * (4 * p.1 - 7 * p.2))

theorem g4LineHom_ne_zero_of_norm_ne {p : ℂ × ℂ} (hnorm : ‖p.1‖ ≠ ‖p.2‖) :
    g4LineHom p ≠ 0 := by
  intro h0
  have h1 : p.1 ^ 3 * (7 * p.1 - 4 * p.2) = 0 := congr_arg Prod.fst h0
  have h2 : -p.2 ^ 3 * (4 * p.1 - 7 * p.2) = 0 := congr_arg Prod.snd h0
  have hp : p.1 = 0 ∧ p.2 = 0 := by
    rcases mul_eq_zero.mp h1 with hp1 | h74
    · have hp1' : p.1 = 0 := pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp hp1
      rcases mul_eq_zero.mp h2 with hp2 | h47
      · exact ⟨hp1', pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp (neg_eq_zero.mp hp2)⟩
      · exact ⟨hp1', by linear_combination -(1 / 7 : ℂ) * h47 + (4 / 7 : ℂ) * hp1'⟩
    · rcases mul_eq_zero.mp h2 with hp2 | h47
      · have hp2' : p.2 = 0 := pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp (neg_eq_zero.mp hp2)
        exact ⟨by linear_combination (1 / 7 : ℂ) * h74 + (4 / 7 : ℂ) * hp2', hp2'⟩
      · exact ⟨by linear_combination (7 / 33 : ℂ) * h74 - (4 / 33 : ℂ) * h47,
          by linear_combination (4 / 33 : ℂ) * h74 - (7 / 33 : ℂ) * h47⟩
  exact hnorm (by rw [hp.1, hp.2])

private lemma norm_sq_four_sub_seven_sub (z : ℂ) :
    ‖4 * z - 7‖ ^ 2 - ‖7 * z - 4‖ ^ 2 = 33 * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]
  norm_num; ring

private lemma norm_eq_one_of_lineRestrictionGeneral_eight_norm_eq_one {z : ℂ}
    (hden : 4 * z - 7 ≠ 0) (hg : ‖z‖ ^ 3 * (‖7 * z - 4‖ / ‖4 * z - 7‖) = 1) : ‖z‖ = 1 := by
  have hdiff := norm_sq_four_sub_seven_sub z; by_contra hne1
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hsq : ‖7 * z - 4‖ ^ 2 ≤ ‖4 * z - 7‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hle1 : ‖7 * z - 4‖ / ‖4 * z - 7‖ ≤ 1 := by
      rw [div_le_one (norm_pos_iff.mpr hden)]
      nlinarith [norm_nonneg (7 * z - 4), norm_nonneg (4 * z - 7)]
    have hlt1 : ‖z‖ ^ 3 * (‖7 * z - 4‖ / ‖4 * z - 7‖) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) 3) hle1)
        (pow_lt_one₀ (norm_nonneg z) hlt (by positivity))
    linarith
  · have hsq : ‖4 * z - 7‖ ^ 2 ≤ ‖7 * z - 4‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hge1 : 1 ≤ ‖7 * z - 4‖ / ‖4 * z - 7‖ := by
      rw [one_le_div (norm_pos_iff.mpr hden)]
      nlinarith [norm_nonneg (7 * z - 4), norm_nonneg (4 * z - 7)]
    have hgt1 : 1 < ‖z‖ ^ 3 * (‖7 * z - 4‖ / ‖4 * z - 7‖) :=
      lt_of_lt_of_le (one_lt_pow₀ hgt (by positivity))
        (le_mul_of_one_le_right (pow_nonneg (norm_nonneg z) 3) hge1)
    linarith

private lemma lineRestrictionGeneral_eight_norm_lt_cube {z : ℂ} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    ‖lineRestrictionGeneral 8 z‖ < ‖z‖ ^ 3 := by
  have hden_ne : 4 * z - 7 ≠ 0 := fun h0 ↦ by
    have hnorm := congr_arg norm (sub_eq_zero.mp h0)
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat] at hnorm; linarith
  have hdiff := norm_sq_four_sub_seven_sub z
  have hnum_lt : ‖7 * z - 4‖ < ‖4 * z - 7‖ := by
    have hsq : ‖7 * z - 4‖ ^ 2 < ‖4 * z - 7‖ ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg (7 * z - 4), norm_nonneg (4 * z - 7)]
  have hmob : ‖(7 * z - 4) / (4 * z - 7)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]; exact hnum_lt
  rw [norm_div] at hmob; rw [lineRestrictionGeneral_apply]
  norm_num [norm_mul, norm_pow]; exact mul_lt_of_lt_one_right (pow_pos hz0 3) hmob

private lemma hasDerivAt_lineRestrictionGeneral_eight {z : ℂ} (hden : 4 * z - 7 ≠ 0) :
    HasDerivAt (lineRestrictionGeneral 8)
      ((-12 * z ^ 2 * (7 * z ^ 2 - 19 * z + 7)) / (4 * z - 7) ^ 2) z := by
  have hfun : lineRestrictionGeneral 8 = fun w : ℂ ↦ (-w ^ 3 * (7 * w - 4)) / (4 * w - 7) := by
    ext w; rw [lineRestrictionGeneral_apply]; norm_num; ring
  rw [hfun]
  have hd_num :
      HasDerivAt (fun w : ℂ ↦ -w ^ 3 * (7 * w - 4)) (-3 * z ^ 2 * (7 * z - 4) + -z ^ 3 * 7) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ -w ^ 3) (-3 * z ^ 2) z := by
      have h1' : HasDerivAt (-id ^ 3) (-3 * z ^ 2) z := by
        convert ((hasDerivAt_id z).pow 3).neg using 1; simp
      exact h1'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun w : ℂ ↦ 7 * w - 4) 7 z := by
      simpa using ((hasDerivAt_id z).const_mul 7).sub_const 4
    exact h1.mul h2
  have hd_den : HasDerivAt (fun w : ℂ ↦ 4 * w - 7) 4 z := by
    simpa using ((hasDerivAt_id z).const_mul 4).sub_const 7
  convert hd_num.div hd_den hden using 1; ring

/-- Attracting dynamics and unit-circle Julia set of $g(z) = -z^3 \frac{7 z - 4}{4 z - 7}$ on
$\mathcal{L}^1_{28_{ij}}$ (`maps.tex:228-255`):
(1) for $|z| < 1$, $|g(z)| \le |z|^3$ (strict for $z \neq 0$) and $g^n(z) \to 0$;
(2) for $|z| > 1$ avoiding the pole $7/4$ orbit, $\|g^n(z)\| \to \infty$ (and in homogeneous
    coordinates $g_{\mathrm{hom}}^n(x, y)$ converges projectively to $[1 : 0]$ for $|y| < |x|$);
(3) the unit circle $\{|z| = 1\}$ is completely invariant ($|z| = 1 \iff |g(z)| = 1$ for
    $z \neq 7/4$), $g$ maps $\{|z| = 1\}$ onto itself, and $|g'(z)| \ge 36/11 > 1$ on
    $\{|z| = 1\}$. -/
theorem g4_line28_attractor_and_julia :
    (∀ z : ℂ, ‖z‖ < 1 →
      ‖lineRestrictionGeneral 8 z‖ ≤ ‖z‖ ^ 3 ∧
      (0 < ‖z‖ → ‖lineRestrictionGeneral 8 z‖ < ‖z‖ ^ 3) ∧
      Filter.Tendsto (fun n ↦ (lineRestrictionGeneral 8)^[n] z) Filter.atTop (nhds 0)) ∧
    (∀ z : ℂ, 1 < ‖z‖ →
      (∀ n : ℕ, (lineRestrictionGeneral 8)^[n] z ≠ 7 / 4) →
      Filter.Tendsto (fun n ↦ ‖(lineRestrictionGeneral 8)^[n] z‖) Filter.atTop Filter.atTop) ∧
    (∀ x y : ℂ, ‖y‖ < ‖x‖ →
      Filter.Tendsto (fun n ↦ (g4LineHom^[n] (x, y)).2 / (g4LineHom^[n] (x, y)).1)
        Filter.atTop (nhds 0)) ∧
    (∀ z : ℂ, z ≠ 7 / 4 → (‖z‖ = 1 ↔ ‖lineRestrictionGeneral 8 z‖ = 1)) ∧
    (∀ w : ℂ, ‖w‖ = 1 → ∃ z : ℂ, ‖z‖ = 1 ∧ lineRestrictionGeneral 8 z = w) ∧
    (∀ z : ℂ, ‖z‖ = 1 → (36 / 11 : ℝ) ≤ ‖deriv (lineRestrictionGeneral 8) z‖) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, fun hz0 ↦ lineRestrictionGeneral_eight_norm_lt_cube hz0 hz,
      lineRestrictionGeneral_tendsto_zero (by omega : 5 ≤ 8) hz⟩
    by_cases hz0 : z = 0
    · subst hz0; simp [lineRestrictionGeneral_apply]
    · exact (lineRestrictionGeneral_eight_norm_lt_cube (norm_pos_iff.mpr hz0) hz).le
  · intro z hz havoid
    refine lineRestrictionGeneral_tendsto_atTop (by omega : 5 ≤ 8) hz fun k hk ↦ havoid k ?_
    convert hk using 1; norm_num
  · intro x y hyx
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hyx; linarith [norm_nonneg y]
    have hstep : ∀ p : ℂ × ℂ, ‖p.2‖ < ‖p.1‖ →
        (g4LineHom p).1 ≠ 0 ∧ ‖(g4LineHom p).2‖ < ‖(g4LineHom p).1‖ ∧
        ‖(g4LineHom p).2 / (g4LineHom p).1‖ ≤ ‖p.2 / p.1‖ ^ 3 := by
      intro p hp
      have hp1 : p.1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hp; linarith [norm_nonneg p.2]
      have h74 : 7 * p.1 - 4 * p.2 ≠ 0 := fun h ↦ by
        have hnorm := congr_arg norm (sub_eq_zero.mp h)
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat] at hnorm
        linarith [norm_nonneg p.2]
      have hg1 : (g4LineHom p).1 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hp1) h74
      have h47' : 4 * p.2 - 7 * p.1 ≠ 0 := fun h ↦ h74 (by linear_combination -h)
      have hratio : (g4LineHom p).2 / (g4LineHom p).1 = lineRestrictionGeneral 8 (p.2 / p.1) := by
        dsimp [g4LineHom]; rw [lineRestrictionGeneral_apply]; norm_num
        have hnum : 7 * (p.2 / p.1) - 4 = (7 * p.2 - 4 * p.1) / p.1 := by field_simp [hp1]
        have hden : 4 * (p.2 / p.1) - 7 = (4 * p.2 - 7 * p.1) / p.1 := by field_simp [hp1]
        rw [hnum, hden]; field_simp [hp1, h74, h47']
        rw [show 4 * p.1 - p.2 * 7 = -(p.2 * 7 - 4 * p.1) by ring,
          show p.1 * 7 - p.2 * 4 = -(p.2 * 4 - p.1 * 7) by ring, mul_neg, neg_div_neg_eq]
      have hlt1 : ‖p.2 / p.1‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hp1)]; exact hp
      have hle_cube : ‖(g4LineHom p).2 / (g4LineHom p).1‖ ≤ ‖p.2 / p.1‖ ^ 3 := by
        rw [hratio]; by_cases hp2 : p.2 = 0
        · simp [hp2, lineRestrictionGeneral_apply]
        · exact (lineRestrictionGeneral_eight_norm_lt_cube
            (norm_pos_iff.mpr (div_ne_zero hp2 hp1)) hlt1).le
      have hlt21 : ‖(g4LineHom p).2‖ < ‖(g4LineHom p).1‖ := by
        rw [← div_lt_one (norm_pos_iff.mpr hg1), ← norm_div]
        exact lt_of_le_of_lt hle_cube (pow_lt_one₀ (norm_nonneg _) hlt1 (by positivity))
      exact ⟨hg1, hlt21, hle_cube⟩
    have hiter : ∀ n : ℕ, ‖(g4LineHom^[n] (x, y)).2‖ < ‖(g4LineHom^[n] (x, y)).1‖ ∧
        ‖(g4LineHom^[n] (x, y)).2 / (g4LineHom^[n] (x, y)).1‖ ≤ ‖y / x‖ ^ (3 ^ n) := by
      intro n; induction n with
      | zero => exact ⟨hyx, by simp⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']; obtain ⟨_, hlt, hle⟩ := hstep _ ih.1
        have hpow : ‖(g4LineHom^[n] (x, y)).2 / (g4LineHom^[n] (x, y)).1‖ ^ 3 ≤
            (‖y / x‖ ^ (3 ^ n)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) ih.2 3
        rw [← pow_mul, ← pow_succ] at hpow; exact ⟨hlt, hle.trans hpow⟩
    have hyx1 : ‖y / x‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hx0)]; exact hyx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hiter n).2.trans
      (pow_le_pow_of_le_one (norm_nonneg _) hyx1.le (Nat.le_of_lt (Nat.lt_pow_self (by omega)))))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hyx1)
  · intro z hz74
    have hden_ne : 4 * z - 7 ≠ 0 := fun h0 ↦ hz74 (by linear_combination (1 / 4 : ℂ) * h0)
    have hdiff := norm_sq_four_sub_seven_sub z
    rw [lineRestrictionGeneral_apply]; norm_num [norm_mul, norm_pow, norm_div]
    refine ⟨fun hz1 ↦ ?_, norm_eq_one_of_lineRestrictionGeneral_eight_norm_eq_one hden_ne⟩
    have hsq : ‖7 * z - 4‖ ^ 2 = ‖4 * z - 7‖ ^ 2 := by nlinarith [hz1]
    have hnorm_eq : ‖7 * z - 4‖ = ‖4 * z - 7‖ := by
      nlinarith [norm_nonneg (7 * z - 4), norm_nonneg (4 * z - 7)]
    rw [hz1, one_pow, one_mul, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_ne)]
  · intro w hw
    let P : Polynomial ℂ :=
      Polynomial.C 7 * Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 3 +
        Polynomial.C (4 * w) * Polynomial.X - Polynomial.C (7 * w)
    have hcoeff4 : P.coeff 4 = 7 := by simp [P, Polynomial.coeff_X_pow]
    have hdeg : 0 < P.degree := lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 4)
      (Polynomial.le_degree_of_ne_zero (hcoeff4.symm ▸ (by norm_num : (7 : ℂ) ≠ 0)))
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg; dsimp [P] at hz
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hz
    have hz74 : z ≠ 7 / 4 := fun h74 ↦ by rw [h74] at hz; ring_nf at hz; norm_num at hz
    have hden_ne : 4 * z - 7 ≠ 0 := fun h0 ↦ hz74 (by linear_combination (1 / 4 : ℂ) * h0)
    have hgz : lineRestrictionGeneral 8 z = w := by
      rw [lineRestrictionGeneral_apply]; norm_num
      have hdiv : z ^ 3 * (7 * z - 4) / (4 * z - 7) = -w := by
        rw [div_eq_iff hden_ne]; linear_combination hz
      rw [← mul_div_assoc, hdiv, neg_neg]
    have hgz_norm : ‖lineRestrictionGeneral 8 z‖ = 1 := hgz ▸ hw
    rw [lineRestrictionGeneral_apply] at hgz_norm
    norm_num [norm_mul, norm_pow, norm_div] at hgz_norm
    exact ⟨z, norm_eq_one_of_lineRestrictionGeneral_eight_norm_eq_one hden_ne hgz_norm, hgz⟩
  · intro z hz1
    have hden_ne : 4 * z - 7 ≠ 0 := fun h0 ↦ by
      have hnorm := congr_arg norm (sub_eq_zero.mp h0)
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, hz1] at hnorm; linarith
    rw [(hasDerivAt_lineRestrictionGeneral_eight hden_ne).deriv]
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := congr_arg (· ^ 2) hz1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith
    have hre_bounds : -1 ≤ z.re ∧ z.re ≤ 1 :=
      ⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩
    have hnum_norm : ‖7 * z ^ 2 - 19 * z + 7‖ = 19 - 14 * z.re := by
      have hsq : ‖7 * z ^ 2 - 19 * z + 7‖ ^ 2 = (19 - 14 * z.re) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im]; norm_num
        linear_combination (98 * (z.re ^ 2 + z.im ^ 2) + 361 - 266 * z.re -
          49 * (z.re ^ 2 + z.im ^ 2 + 1)) * hzsq
      nlinarith [norm_nonneg (7 * z ^ 2 - 19 * z + 7), hre_bounds.2]
    have hden_norm : ‖4 * z - 7‖ ^ 2 = 65 - 56 * z.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]; norm_num
      linear_combination 16 * hzsq
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, hz1, one_pow,
      mul_one, norm_pow, hnum_norm, hden_norm, le_div_iff₀ (by linarith)]
    linarith [hre_bounds.1]

/-! ### 7. Antiholomorphic equivariance, real slices, and open conjectures
(`maps.tex:269-301`) -/

/-- Antiholomorphic equivariance $g_4(\overline{x}) = \overline{g_4(x)}$ in $x$-coordinates
(`maps.tex:272-275`). -/
theorem g4MapX_conj (x : Fin 8 → ℂ) :
    g4MapX (star ∘ x) = star ∘ g4MapX x := by
  have hF : ∀ k, powerSum8 k (star ∘ x) = star (powerSum8 k x) := fun k ↦ by
    simp [powerSum8_apply, star_sum, star_pow]
  have hf : ∀ k, basicMap8 k (star ∘ x) = star ∘ basicMap8 k x := fun k ↦ by
    ext i; simp only [basicMap8_apply, hF k, Function.comp_apply, star_sub, star_mul, star_ofNat,
      star_pow]; ring
  ext i; simp only [g4MapX_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, hF 3, hF 2]
  have hf1 := congr_fun (hf 1) i; have hf2 := congr_fun (hf 2) i; have hf4 := congr_fun (hf 4) i
  simp only [Function.comp_apply] at hf1 hf2 hf4
  rw [hf1, hf2, hf4]; simp only [star_add, star_sub, star_mul, star_neg, star_ofNat]; ring

/-- Preservation of the $\mathcal{S}_8$-symmetric real slice $\mathbf{RP}^6_x$
(`maps.tex:274-275`). -/
theorem g4MapX_real_invariant {x : Fin 8 → ℂ} (hx : star ∘ x = x) :
    star ∘ g4MapX x = g4MapX x := by
  rw [← g4MapX_conj, hx]

private def conjPerm8 : Equiv.Perm (Fin 8) where
  toFun m := ⟨(8 - m.1) % 8, Nat.mod_lt _ (by decide)⟩
  invFun m := ⟨(8 - m.1) % 8, Nat.mod_lt _ (by decide)⟩
  left_inv m := by fin_cases m <;> decide
  right_inv m := by fin_cases m <;> decide

private def revPerm7 : Equiv.Perm (Fin 7) where
  toFun := Fin.rev; invFun := Fin.rev; left_inv := Fin.rev_rev; right_inv := Fin.rev_rev

private lemma star_matrixH_entry (r : Fin 7) (m : Fin 8) :
    star (matrixH r m) = matrixH r.rev m := by
  have hconj := congr_arg (fun M : Matrix (Fin 7) (Fin 8) ℂ ↦ M r.rev m) conj_matrixH_eq
  simp only [Matrix.map_apply, Matrix.mul_apply, revId7_apply] at hconj
  rw [Finset.sum_eq_single r] at hconj
  · simp only [Fin.rev_rev, ↓reduceIte, one_mul] at hconj; rw [← hconj, star_star]
  · intro k _ hk; simp [hk.symm]
  · intro hr; exact False.elim (hr (Finset.mem_univ _))

private lemma matrixH_conjTranspose_star_eq (u : Fin 7 → ℂ) :
    star ∘ (matrixH.conjTranspose.mulVec u) =
      matrixH.conjTranspose.mulVec (revId7.mulVec (star ∘ u)) := by
  ext m; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, star_sum, star_mul,
    Matrix.conjTranspose_apply, star_star, revId7_apply]
  have hrev : ∀ r : Fin 7,
      (∑ j : Fin 7, (if r.rev = j then (1 : ℂ) else 0) * star (u j)) = star (u r.rev) := fun r ↦ by
    rw [Finset.sum_eq_single r.rev]; · simp
    · intro j _ hj; simp [hj.symm]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  simp_rw [hrev]
  refine (Equiv.sum_comp revPerm7 (fun r : Fin 7 ↦ star (u r) * matrixH r m)).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [revPerm7, Equiv.coe_fn_mk]; rw [← star_matrixH_entry, mul_comm]

private lemma matrixH_conjTranspose_revId7_eq (w : Fin 7 → ℂ) :
    matrixH.conjTranspose.mulVec (revId7.mulVec w) =
      permAct8 conjPerm8 (matrixH.conjTranspose.mulVec w) := by
  have h1 := matrixH_conjTranspose_star_eq (star ∘ w)
  have h2 : star ∘ (star ∘ w) = w := by ext r; simp
  rw [h2] at h1; rw [← h1]; ext m
  simp only [Function.comp_apply, permAct8_apply, Matrix.mulVec, dotProduct, star_sum, star_mul,
    Matrix.conjTranspose_apply, star_star, matrixH_apply]
  have hstar_s : star (1 / (2 * (Real.sqrt 2 : ℂ))) = 1 / (2 * (Real.sqrt 2 : ℂ)) := by simp
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [star_pow, star_omega8, ← pow_mul, hstar_s]
  have hmod : ((r.1 + 1) * m.1) % 8 = (7 * ((r.1 + 1) * (conjPerm8⁻¹ m).1)) % 8 := by
    fin_cases r <;> fin_cases m <;> decide
  rw [omega8_pow_mod ((r.1 + 1) * m.1), omega8_pow_mod (7 * ((r.1 + 1) * (conjPerm8⁻¹ m).1)),
    hmod]; ring

private lemma matrixH_permAct8_conjPerm8 (y : Fin 8 → ℂ) :
    matrixH.mulVec (permAct8 conjPerm8 y) = revId7.mulVec (matrixH.mulVec y) := by
  ext r; simp only [Matrix.mulVec, dotProduct, revId7_apply, permAct8_apply]
  rw [Finset.sum_eq_single r.rev]
  · simp only [↓reduceIte, one_mul]
    refine (Equiv.sum_comp conjPerm8
      (fun m : Fin 8 ↦ matrixH r m * y (conjPerm8.symm m))).symm.trans ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [conjPerm8.symm_apply_apply]; congr 1
    simp only [matrixH_apply, Fin.val_rev]; congr 1
    have hmod : (7 - (r.1 + 1) + 1) * m.1 % 8 = (r.1 + 1) * (conjPerm8 m).1 % 8 := by
      fin_cases r <;> fin_cases m <;> decide
    rw [omega8_pow_mod ((7 - (r.1 + 1) + 1) * m.1), hmod, ← omega8_pow_mod]
  · intro k _ hk; simp [hk.symm]
  · intro hr; exact False.elim (hr (Finset.mem_univ _))

private lemma conjTranspose_mulVec_star (u : Fin 7 → ℂ) :
    star ∘ (matrixH.conjTranspose.mulVec u) =
      permAct8 conjPerm8 (matrixH.conjTranspose.mulVec (star ∘ u)) :=
  (matrixH_conjTranspose_star_eq u).trans (matrixH_conjTranspose_revId7_eq (star ∘ u))

/-- Antiholomorphic equivariance $\Phi_k(\overline{u}) = \overline{\Phi_k(u)}$ and
$\phi_k(\overline{u}) = \overline{\phi_k(u)}$ in $\mathcal{H}_u$ coordinates
(`maps.tex:296-297`). -/
theorem phiInv_conj (k : ℕ) (u : Fin 7 → ℂ) :
    phiInv k (star ∘ u) = star (phiInv k u) := by
  have hF :
      powerSum8 k (permAct8 conjPerm8 (matrixH.conjTranspose.mulVec (star ∘ u))) =
        powerSum8 k (matrixH.conjTranspose.mulVec (star ∘ u)) := by
    simpa [powerSum8_apply, permAct8_apply] using
      Equiv.sum_comp conjPerm8.symm (fun m ↦ (matrixH.conjTranspose.mulVec (star ∘ u) m) ^ k)
  rw [phiInv_apply, phiInv_apply, ← hF, ← conjTranspose_mulVec_star u]
  simp [powerSum8_apply, star_sum, star_pow]

theorem phiMap_conj (k : ℕ) (u : Fin 7 → ℂ) :
    phiMap k (star ∘ u) = star ∘ phiMap k u := by
  ext r
  have hstar : (star ∘ phiMap k u) r =
      (revId7.mulVec (matrixH.mulVec (star ∘ basicMap8 k (matrixH.conjTranspose.mulVec u)))) r := by
    simp only [Function.comp_apply, phiMap, Matrix.mulVec, dotProduct, star_sum, star_mul,
      revId7_apply]
    rw [Finset.sum_eq_single r.rev]
    · simp only [↓reduceIte, one_mul]; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [star_matrixH_entry, mul_comm]
    · intro j _ hj; simp [hj.symm]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  have hbstar : star ∘ basicMap8 k (matrixH.conjTranspose.mulVec u) =
      basicMap8 k (star ∘ (matrixH.conjTranspose.mulVec u)) := by
    ext m; simp only [basicMap8_apply, powerSum8_apply, Function.comp_apply, star_sum, star_sub,
      star_mul, star_ofNat, star_pow]; ring
  rw [hstar, hbstar, conjTranspose_mulVec_star u, basicMap8_permAct8,
    matrixH_permAct8_conjPerm8, Matrix.mulVec_mulVec, revId7_sq, Matrix.one_mulVec]; rfl

/-- Real-coefficient property $g_4(\overline{u}) = \overline{g_4(u)}$ in $\mathcal{H}_u$
coordinates, preserving the $\mathcal{S}_7$-symmetric real slice $\mathbf{RP}^6_u$
(`maps.tex:296-300`). -/
theorem g4MapU_conj (u : Fin 7 → ℂ) : g4MapU (star ∘ u) = star ∘ g4MapU u := by
  ext r; simp only [g4MapU_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, phiInv_conj, phiMap_conj, star_add, star_sub, star_mul, star_neg,
    star_ofNat]; ring

theorem g4MapU_real_invariant {u : Fin 7 → ℂ} (hu : star ∘ u = u) :
    star ∘ g4MapU u = g4MapU u := by rw [← g4MapU_conj, hu]

/-- In $u$-coordinates, the $8$-point $p^8_0 = [-7, 1, \dots, 1]$ maps to
$-2\sqrt{2}\,[1, 1, 1, 1, 1, 1, 1]$, which is $\mathcal{S}_7$-invariant under coordinate
permutations of $u$ (`maps.tex:298-300`). -/
theorem toHyperplaneCoord_point8_zero :
    toHyperplaneCoord (point8 0) = (-2 * (Real.sqrt 2 : ℂ)) • (fun _ : Fin 7 ↦ (1 : ℂ)) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hones : ∀ r : Fin 7, ∑ m : Fin 8, matrixH r m = 0 := fun r ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun matrixH_mulVec_ones r
  ext r; simp only [toHyperplaneCoord_apply, Matrix.mulVec, dotProduct, point8_coe_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  have h0 : matrixH r 0 = 1 / (2 * (Real.sqrt 2 : ℂ)) := by simp [matrixH_apply]
  have hsum : matrixH r 0 + ∑ m ∈ Finset.univ.erase 0, matrixH r m = 0 := by
    rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]; exact hones r
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]; simp only [↓reduceIte]
  have hrest : ∑ m ∈ Finset.univ.erase 0, matrixH r m * (if m = 0 then (-7 : ℂ) else 1) =
      ∑ m ∈ Finset.univ.erase 0, matrixH r m :=
    Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
  rw [hrest, show ∑ m ∈ Finset.univ.erase 0, matrixH r m = -matrixH r 0 by linear_combination hsum,
    h0]; field_simp [complex_sqrt_two_ne_zero']; linear_combination 4 * hsqrt

/-- The $\mathcal{S}_7$-symmetric real slice $\mathbf{RP}^6_u$ is distinct from the
$\mathcal{S}_8$-symmetric real slice $\mathbf{RP}^6_x$ (`maps.tex:297-299`). -/
theorem realUSlice_ne_realXSlice :
    ∃ u : Fin 7 → ℂ, u ≠ 0 ∧ (star ∘ u = u) ∧
      ¬∃ (c : ℂ) (y : Fin 8 → ℝ), matrixH.conjTranspose.mulVec u = c • (Complex.ofReal ∘ y) := by
  let u : Fin 7 → ℂ := Pi.single 0 1
  refine ⟨u, fun h0 ↦ by simpa [u] using congr_fun h0 0,
    funext fun r ↦ by simp [u, Pi.single_apply], ?_⟩
  rintro ⟨c, y, hcy⟩
  have h0 := congr_fun hcy 0; have h1 := congr_fun hcy 1
  simp only [u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, matrixH_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Pi.smul_apply, smul_eq_mul, Function.comp_apply, star_mul,
    Fin.val_zero, mul_zero, pow_zero, mul_one, Fin.val_one, zero_add, pow_one] at h0 h1
  let s : ℂ := star (1 / (2 * (Real.sqrt 2 : ℂ)))
  have h0' : s = c * (y 0 : ℂ) := by simpa [s] using h0
  have h1' : star omega8 * s = c * (y 1 : ℂ) := by simpa [s] using h1
  have hs : s ≠ 0 := by simp [s]
  have hy0 : (y 0 : ℂ) ≠ 0 := fun hy ↦ by rw [hy, mul_zero] at h0'; exact hs h0'
  have hratio : star omega8 = (y 1 : ℂ) / (y 0 : ℂ) := by
    have hmul : star omega8 * s * (y 0 : ℂ) = s * (y 1 : ℂ) := by
      rw [h1', show c * (y 1 : ℂ) * (y 0 : ℂ) = c * (y 0 : ℂ) * (y 1 : ℂ) by ring, ← h0']
    field_simp [hs, hy0] at hmul ⊢; linear_combination hmul
  have h4 := congr_arg (fun z : ℂ ↦ z ^ 4) hratio
  rw [← star_pow, omega8_pow_four, star_neg, star_one] at h4
  have hre := congr_arg Complex.re h4
  have hreal : (((y 1 : ℂ) / (y 0 : ℂ)) ^ 4).re = (y 1 / y 0) ^ 4 := by norm_cast
  rw [hreal] at hre; norm_num at hre
  have hnonneg : 0 ≤ (y 1 / y 0) ^ 4 := by positivity
  linarith

/-- Conjecture 3.1 (`maps.tex:283-287`): the attractor for $g_4$ on $\mathbf{CP}^6$ is
the $8$-point orbit $\{[p^8_0], \dots, [p^8_7]\}$. -/
def G4AttractorConjecture : Prop :=
  ∃ U : Set (Fin 7 → ℂ), IsOpen U ∧ Dense U ∧ ∀ u ∈ U,
    (∀ n : ℕ, g4MapU^[n] u ≠ 0) ∧ ∃ (i : Fin 8) (c : ℕ → ℂ), (∀ n : ℕ, c n ≠ 0) ∧
      Filter.Tendsto (fun n ↦ c n • (g4MapU^[n] u)) Filter.atTop
        (nhds (toHyperplaneCoord (point8 i)))

/-- Conjecture (`maps.tex:289-294`): under $g_4$, the union of the basins of attraction of the
$8$-points fills up $\mathbf{CP}^6$ in measure (equivalently, holds Lebesgue-almost everywhere on
$\mathcal{H}_u \simeq \mathbb{C}^7$). -/
def G4FullMeasureBasinConjecture : Prop :=
  ∀ᵐ u : Fin 7 → ℂ ∂MeasureTheory.volume,
    (∀ n : ℕ, g4MapU^[n] u ≠ 0) ∧ ∃ (i : Fin 8) (c : ℕ → ℂ), (∀ n : ℕ, c n ≠ 0) ∧
      Filter.Tendsto (fun n ↦ c n • (g4MapU^[n] u)) Filter.atTop
        (nhds (toHyperplaneCoord (point8 i)))

end
end
end Papers.arxiv_2003_01528
