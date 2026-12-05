module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, "Random multilinear maps and the Erdős box
problem", arXiv:2011.09024 (v3), https://arxiv.org/abs/2011.09024. Original paper copyright (c)
2020 D. Conlon, C. Pohoata, and D. Zakharov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.StdBasis

import Papers.arxiv_2011_09024.AffineLines
import Papers.arxiv_2011_09024.LinearAlgebra

/-!
# Random Multilinear Hypergraph Construction and Expectations (`arXiv:2011.09024v3`)

Formalization of the hypergraph construction and first-moment computations from Section 2.2
("Proof of Theorem 2") of David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, *Random multilinear
maps and the Erdős box problem* (`pohoata2021_v3.tex`, `arXiv:2011.09024v3`):

1. **Canonical hypergraph constructions and box-freeness**:
   - `boxHypergraph` (`K^{(d)}_{2, …, 2}`), `edgeTuples` (`ℰ(T)`), `boxTuples` (`ℱ(T)`),
     `badEdgeTuples` (`ℬ(T)`), `multilinearHypergraph` (`ℋ(T)`), `cleanedHypergraph` (`ℋ'(T)`),
     and `not_embeds_boxHypergraph_cleanedHypergraph`.
2. **Expectations and affine-line deletion bound (Claims 2–3 and Lemma 1)**:
   - `uniformExpect`, `uniformExpect_eq_pmf_sum`, `exists_ge_uniformExpect`,
     `expect_card_edgeTuples` (Claim 2), `expect_card_boxTuples` (Claim 3),
     `card_badEdgeTuples_mul_le`, `card_badEdgeTuples_le_inv_pow_mul`, and
     `expect_card_badEdgeTuples_le` (Lemma 1).

## Main declarations

- `Papers.arxiv_2011_09024.boxHypergraph`, `card_boxHypergraph_edges`, `edgeTuples`,
  `boxTuples`, `badEdgeTuples`, `multilinearHypergraph`, `cleanedHypergraph`,
  `card_edges_multilinearHypergraph`, `card_edges_cleanedHypergraph`,
  `not_embeds_boxHypergraph_cleanedHypergraph`
- `Papers.arxiv_2011_09024.uniformExpect`, `uniformExpect_eq_pmf_sum`,
  `exists_ge_uniformExpect`, `expect_card_edgeTuples`, `expect_card_boxTuples`,
  `card_badEdgeTuples_mul_le`, `card_badEdgeTuples_le_inv_pow_mul`,
  `expect_card_badEdgeTuples_le`

## Source correspondence

- `pohoata2021_v3.tex` (`arXiv:2011.09024v3`):
  - Section 2.2 (`lines 253–261`, Claim 2): `edgeTuples`, `multilinearHypergraph`,
    `expect_card_edgeTuples`.
  - Section 2.2 (`lines 263–284`, Claim 3): `boxTuples`, `expect_card_boxTuples`.
  - Section 2.2 (`lines 286–321`, Lemma 1): `badEdgeTuples`,
    `card_badEdgeTuples_mul_le`, `card_badEdgeTuples_le_inv_pow_mul`,
    `expect_card_badEdgeTuples_le`.
  - Section 2.2 (`lines 323–324`): `cleanedHypergraph`,
    `not_embeds_boxHypergraph_cleanedHypergraph`.
-/

public section

open Finset
open scoped Affine BigOperators

namespace Papers.arxiv_2011_09024

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Canonical Hypergraph Definitions and Box-Freeness -/

section Hypergraphs

/-- The box hypergraph `K^{(d)}_{2, …, 2}`, the complete `d`-partite `d`-uniform hypergraph with
two vertices in each part. -/
def boxHypergraph (d : ℕ) : UniformHypergraph d (Σ _ : Fin d, Fin 2) :=
  completeMultipartite fun _ : Fin d ↦ 2

/-- Definitional unfolding of `boxHypergraph`. -/
theorem boxHypergraph_def (d : ℕ) :
    boxHypergraph d = completeMultipartite fun _ : Fin d ↦ 2 := by rfl

/-- The box hypergraph `K^{(d)}_{2, …, 2}` has `2 ^ d` hyperedges. -/
@[simp, grind =]
theorem card_boxHypergraph_edges (d : ℕ) : #(boxHypergraph d).edges = 2 ^ d := by
  rw [boxHypergraph_def, card_completeMultipartite_edges]; simp

private lemma card_tupleEdge {d s : ℕ} {F : Type*} [DecidableEq F] (v : Fin d → (Fin s → F)) :
    #(Finset.univ.image fun j : Fin d ↦ (j, v j)) = d := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]

private lemma tupleEdge_injective {d s : ℕ} {F : Type*} [DecidableEq F] :
    Function.Injective (fun v : Fin d → (Fin s → F) ↦
      Finset.univ.image fun j : Fin d ↦ (j, v j)) := by
  intro v₁ v₂ h; dsimp only at h; funext j
  have hmem : (j, v₁ j) ∈ Finset.univ.image fun k : Fin d ↦ (k, v₂ k) :=
    h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rcases Finset.mem_image.mp hmem with ⟨k, -, hk⟩
  rcases Prod.mk.inj hk with ⟨hkj, hv⟩; subst hkj; exact hv.symm

variable {d r s : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The edge tuple family `ℰ(T)` of an `r`-tuple `T` of multilinear forms on `Fin d → (Fin s → F)`:
all tuples `v` satisfying `T i v = 1` for every `i : Fin r`. -/
def edgeTuples (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    Finset (Fin d → (Fin s → F)) :=
  Finset.univ.filter fun v ↦ ∀ i : Fin r, T i v = 1

/-- Definitional unfolding of `edgeTuples`. -/
theorem edgeTuples_def (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    edgeTuples T = Finset.univ.filter fun v ↦ ∀ i : Fin r, T i v = 1 := by rfl

/-- Membership characterization for `edgeTuples`. -/
@[simp, grind =]
theorem mem_edgeTuples_iff
    {T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F}
    {v : Fin d → (Fin s → F)} :
    v ∈ edgeTuples T ↔ ∀ i : Fin r, T i v = 1 := by simp [edgeTuples_def]

/-- The ordered box family `ℱ(T)`: pairs `(v₀, v₁)` with `v₀ j ≠ v₁ j` for all `j` such that every
`T i` takes value `1` on all `2 ^ d` box vertices `fun j ↦ if ε j then v₁ j else v₀ j`. -/
def boxTuples (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    Finset ((Fin d → (Fin s → F)) × (Fin d → (Fin s → F))) :=
  Finset.univ.filter fun p ↦
    (∀ j : Fin d, p.1 j ≠ p.2 j) ∧
      ∀ (i : Fin r) (ε : Fin d → Bool), T i (fun j ↦ if ε j then p.2 j else p.1 j) = 1

/-- Definitional unfolding of `boxTuples`. -/
theorem boxTuples_def (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    boxTuples T =
      Finset.univ.filter fun p ↦
        (∀ j : Fin d, p.1 j ≠ p.2 j) ∧
          ∀ (i : Fin r) (ε : Fin d → Bool), T i (fun j ↦ if ε j then p.2 j else p.1 j) = 1 := by
  rfl

/-- Membership characterization for `boxTuples`. -/
@[simp, grind =]
theorem mem_boxTuples_iff
    {T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F}
    {p : (Fin d → (Fin s → F)) × (Fin d → (Fin s → F))} :
    p ∈ boxTuples T ↔
      (∀ j : Fin d, p.1 j ≠ p.2 j) ∧
        ∀ (i : Fin r) (ε : Fin d → Bool), T i (fun j ↦ if ε j then p.2 j else p.1 j) = 1 := by
  simp [boxTuples_def]

/-- The bad edge family `ℬ(T)`: tuples `v ∈ edgeTuples T` participating as the first tuple of some
ordered box `(v, v') ∈ boxTuples T`. -/
def badEdgeTuples (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    Finset (Fin d → (Fin s → F)) :=
  (edgeTuples T).filter fun v ↦ ∃ v' : Fin d → (Fin s → F), (v, v') ∈ boxTuples T

/-- Definitional unfolding of `badEdgeTuples`. -/
theorem badEdgeTuples_def
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    badEdgeTuples T =
      (edgeTuples T).filter fun v ↦ ∃ v' : Fin d → (Fin s → F), (v, v') ∈ boxTuples T := by rfl

/-- Membership characterization for `badEdgeTuples`. -/
@[simp, grind =]
theorem mem_badEdgeTuples_iff
    {T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F}
    {v : Fin d → (Fin s → F)} :
    v ∈ badEdgeTuples T ↔
      v ∈ edgeTuples T ∧ ∃ v' : Fin d → (Fin s → F), (v, v') ∈ boxTuples T := by
  simp [badEdgeTuples_def]

/-- Every bad edge tuple belongs to `edgeTuples T`. -/
theorem badEdgeTuples_subset_edgeTuples
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    badEdgeTuples T ⊆ edgeTuples T :=
  Finset.filter_subset _ _

/-- The `d`-partite `d`-uniform hypergraph `ℋ(T)` on `Fin d × (Fin s → F)` whose hyperedges are the
graphs `{(j, v j) | j : Fin d}` of tuples `v ∈ edgeTuples T`. -/
def multilinearHypergraph
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    UniformHypergraph d (Fin d × (Fin s → F)) where
  edges := (edgeTuples T).image fun v ↦ Finset.univ.image fun j : Fin d ↦ (j, v j)
  edge_card _ he := by rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩; exact card_tupleEdge v

/-- Definitional unfolding of `(multilinearHypergraph T).edges`. -/
theorem multilinearHypergraph_edges_def
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    (multilinearHypergraph T).edges =
      (edgeTuples T).image fun v ↦ Finset.univ.image fun j : Fin d ↦ (j, v j) := by rfl

/-- The hypergraph `multilinearHypergraph T` has `#(edgeTuples T)` hyperedges. -/
@[simp, grind =]
theorem card_edges_multilinearHypergraph
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    #(multilinearHypergraph T).edges = #(edgeTuples T) := by
  rw [multilinearHypergraph_edges_def, Finset.card_image_of_injective _ tupleEdge_injective]

/-- The cleaned `d`-partite `d`-uniform hypergraph `ℋ'(T)` on `Fin d × (Fin s → F)` obtained by
deleting all bad edge tuples `badEdgeTuples T` from `edgeTuples T`. -/
def cleanedHypergraph (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    UniformHypergraph d (Fin d × (Fin s → F)) where
  edges := (edgeTuples T \ badEdgeTuples T).image fun v ↦ Finset.univ.image fun j : Fin d ↦ (j, v j)
  edge_card _ he := by rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩; exact card_tupleEdge v

/-- Definitional unfolding of `(cleanedHypergraph T).edges`. -/
theorem cleanedHypergraph_edges_def
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    (cleanedHypergraph T).edges =
      (edgeTuples T \ badEdgeTuples T).image fun v ↦
        Finset.univ.image fun j : Fin d ↦ (j, v j) := by rfl

/-- The cleaned hypergraph `cleanedHypergraph T` has `#(edgeTuples T) - #(badEdgeTuples T)`
hyperedges. -/
@[simp, grind =]
theorem card_edges_cleanedHypergraph
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    #(cleanedHypergraph T).edges = #(edgeTuples T) - #(badEdgeTuples T) := by
  rw [cleanedHypergraph_edges_def, Finset.card_image_of_injective _ tupleEdge_injective,
    Finset.card_sdiff_of_subset (badEdgeTuples_subset_edgeTuples T)]

/-- **Box-freeness of `ℋ'(T)`**: deleting all tuples in `badEdgeTuples T` removes every embedded
copy of the box hypergraph `K^{(d)}_{2, …, 2}`. -/
theorem not_embeds_boxHypergraph_cleanedHypergraph
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    ¬ (boxHypergraph d).Embeds (cleanedHypergraph T) := by
  rw [boxHypergraph_def, embeds_completeMultipartite_iff]
  rintro ⟨f, hf_inj, hf_edges⟩
  have hpi_bij : ∀ g : Fin d → Fin 2, Function.Bijective (fun i : Fin d ↦ (f ⟨i, g i⟩).1) := by
    intro g
    have hsurj : Function.Surjective (fun i : Fin d ↦ (f ⟨i, g i⟩).1) := by
      intro j
      rcases Finset.mem_image.mp (hf_edges g) with ⟨v, -, hv⟩
      have hmem : (j, v j) ∈ Finset.univ.image (fun i : Fin d ↦ f ⟨i, g i⟩) :=
        hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩
      exact ⟨i, congrArg Prod.fst hi⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hfst_const : ∀ (i : Fin d) (b : Fin 2), (f ⟨i, b⟩).1 = (f ⟨i, 0⟩).1 := by
    intro i b
    fin_cases b
    · rfl
    · let g₀ : Fin d → Fin 2 := fun _ ↦ 0
      let g₁ : Fin d → Fin 2 := Function.update g₀ i 1
      obtain ⟨k, hk⟩ := (hpi_bij g₁).2 (f ⟨i, g₀ i⟩).1
      dsimp only at hk
      have hki : k = i := by
        by_contra hne
        have hgk : g₁ k = g₀ k := Function.update_of_ne hne 1 g₀
        rw [hgk] at hk
        exact hne ((hpi_bij g₀).1 hk)
      subst hki; simpa [g₀, g₁] using hk
  let σ : Fin d ≃ Fin d := Equiv.ofBijective (fun i ↦ (f ⟨i, 0⟩).1) (hpi_bij fun _ ↦ 0)
  let v₀ : Fin d → (Fin s → F) := fun j ↦ (f ⟨σ.symm j, 0⟩).2
  let v₁ : Fin d → (Fin s → F) := fun j ↦ (f ⟨σ.symm j, 1⟩).2
  have hv_ne : ∀ j : Fin d, v₀ j ≠ v₁ j := fun j heq ↦
    zero_ne_one <| eq_of_heq (Sigma.mk.inj_iff.mp <| hf_inj <|
      Prod.ext (hfst_const (σ.symm j) 1).symm heq).2
  have hcomb : ∀ ε : Fin d → Bool,
      (fun j ↦ if ε j then v₁ j else v₀ j) ∈ edgeTuples T \ badEdgeTuples T := by
    intro ε
    let g : Fin d → Fin 2 := fun i ↦ if ε (σ i) then 1 else 0
    have hfg : ∀ i : Fin d, f ⟨i, g i⟩ = (σ i, if ε (σ i) then v₁ (σ i) else v₀ (σ i)) := by
      intro i
      refine Prod.ext (hfst_const i (g i)) ?_
      dsimp only [g, v₀, v₁]; cases ε (σ i) <;> simp
    have himg : (Finset.univ.image fun i : Fin d ↦ f ⟨i, g i⟩) =
        Finset.univ.image fun j : Fin d ↦ (j, if ε j then v₁ j else v₀ j) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi ▸ (hfg i).symm⟩,
        fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by rw [hfg (σ.symm j), Equiv.apply_symm_apply, hj]⟩⟩
    rcases Finset.mem_image.mp (hf_edges g) with ⟨u, hu, heq⟩
    rw [himg] at heq; rwa [tupleEdge_injective heq] at hu
  have hbox : (v₀, v₁) ∈ boxTuples T :=
    mem_boxTuples_iff.mpr
      ⟨hv_ne, fun i ε ↦ (mem_edgeTuples_iff.mp (Finset.mem_sdiff.mp (hcomb ε)).1) i⟩
  have hv₀_mem : v₀ ∈ edgeTuples T \ badEdgeTuples T := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using hcomb (fun _ ↦ false)
  rcases Finset.mem_sdiff.mp hv₀_mem with ⟨hv₀_edge, hv₀_not_bad⟩
  exact hv₀_not_bad (mem_badEdgeTuples_iff.mpr ⟨hv₀_edge, v₁, hbox⟩)

end Hypergraphs

/-! ### 2. Uniform Expectation, Claims 2–3, and Lemma 1 -/

section Expectations

/-- Canonical `Fintype` instance on scalar multilinear forms on `Fin d → (Fin s → F)` over a
finite field `F`, transported along `Module.Basis.multilinearMapCoordEquiv`. -/
noncomputable scoped instance instFintypeMultilinearForm (d s : ℕ) (F : Type*)
    [Field F] [Fintype F] :
    Fintype (MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :=
  Fintype.ofEquiv ((Fin d → Fin s) → F)
    (Module.Basis.multilinearMapCoordEquiv F
      (fun _ : Fin d ↦ Pi.basisFun F (Fin s))).symm.toEquiv

/-- Uniform expectation (finite average) of a real-valued function on a finite type `Ω`:
`uniformExpect f = (∑ ω : Ω, f ω) / |Ω|`. -/
noncomputable def uniformExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Definitional unfolding of `uniformExpect`. -/
theorem uniformExpect_def {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    uniformExpect f = (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := by rfl

/-- Uniform expectation agrees with expectation under `PMF.uniformFintype Ω`. -/
theorem uniformExpect_eq_pmf_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    uniformExpect f = ∑ ω : Ω, ((PMF.uniformFintype Ω) ω).toReal * f ω := by
  rw [uniformExpect_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Uniform expectation is linear with respect to subtraction. -/
theorem uniformExpect_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    uniformExpect (fun ω ↦ f ω - g ω) = uniformExpect f - uniformExpect g := by
  simp [uniformExpect_def, Finset.sum_sub_distrib, sub_div]

/-- Uniform expectation pulls out constant scalar factors. -/
theorem uniformExpect_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    uniformExpect (fun ω ↦ c * f ω) = c * uniformExpect f := by
  rw [uniformExpect_def, uniformExpect_def, ← Finset.mul_sum, mul_div_assoc]

/-- Uniform expectation is monotone in the integrand. -/
theorem uniformExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    uniformExpect f ≤ uniformExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ h ω) (Nat.cast_nonneg _)

/-- **First-moment method**: on any nonempty finite type `Ω`, some point attains at least
`uniformExpect f`. -/
theorem exists_ge_uniformExpect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ ω : Ω, uniformExpect f ≤ f ω := by
  by_contra h; push Not at h
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ ω : Ω, f ω < ∑ _ω : Ω, uniformExpect f :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ ↦ h ω
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformExpect_def,
    mul_div_cancel₀ _ hpos.ne'] at hsum
  exact lt_irrefl _ hsum

private lemma card_pair_tuple_filter {d : ℕ} {V : Type*} [Fintype V]
    (P : Fin d → V × V → Prop) [∀ j, DecidablePred (P j)] :
    #(Finset.univ.filter fun p : (Fin d → V) × (Fin d → V) ↦ ∀ j : Fin d, P j (p.1 j, p.2 j)) =
      ∏ j : Fin d, #(Finset.univ.filter (P j)) := by
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij (fun p _ j ↦ (p.1 j, p.2 j))
    (fun p hp ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2 j⟩)
    (fun _ _ _ _ h ↦ Prod.ext (funext fun j ↦ congrArg Prod.fst (congrFun h j))
      (funext fun j ↦ congrArg Prod.snd (congrFun h j)))
    (fun u hu ↦ ⟨(fun j ↦ (u j).1, fun j ↦ (u j).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun j ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hu j)).2⟩, rfl⟩)

variable {d r s : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Expected number of edges in the random multilinear hypergraph `ℋ(T)`: for `r ≥ 1`,
`𝔼[|ℰ(T)|] = (|F| ^ s - 1) ^ d / |F| ^ r`. -/
theorem expect_card_edgeTuples (hr : 1 ≤ r) :
    uniformExpect (fun T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F ↦
        (#(edgeTuples T) : ℝ)) =
      ((Fintype.card F ^ s - 1 : ℕ) : ℝ) ^ d / (Fintype.card F : ℝ) ^ r := by
  classical
  let Ω := Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F
  let V := Fin s → F
  let NZ : Finset (Fin d → V) := Finset.univ.filter fun v ↦ ∀ j : Fin d, v j ≠ 0
  have hswap : ∑ T : Ω, #(edgeTuples T) =
      ∑ v : Fin d → V, (Finset.univ.filter fun T : Ω ↦ ∀ i : Fin r, T i v = 1).card := by
    simp only [edgeTuples_def, Finset.card_filter]; exact Finset.sum_comm
  have hzero : ∀ v : Fin d → V, v ∉ NZ →
      (Finset.univ.filter fun T : Ω ↦ ∀ i : Fin r, T i v = 1).card = 0 := by
    intro v hv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro T _ hall
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hv
    rcases hv with ⟨j, hj⟩
    have h1 := hall ⟨0, hr⟩; rw [(T ⟨0, hr⟩).map_coord_zero j hj] at h1; exact zero_ne_one h1
  have hsum_mul : (∑ T : Ω, #(edgeTuples T)) * Fintype.card F ^ r = #NZ * Fintype.card Ω := by
    rw [hswap, Finset.sum_mul,
      ← Finset.sum_subset (Finset.subset_univ NZ) (fun v _ hv ↦ by rw [hzero v hv, zero_mul])]
    rw [Finset.sum_congr rfl fun v hv ↦
      card_filter_tuple_eval_eq_one r v (Finset.mem_filter.mp hv).2, Finset.sum_const, smul_eq_mul]
  have hNZ_card : #NZ = (Fintype.card F ^ s - 1) ^ d := by
    have hpi : NZ = Fintype.piFinset fun _ : Fin d ↦ Finset.univ.filter (· ≠ (0 : V)) := by
      ext v; simp [NZ]
    have hne0 : #(Finset.univ.filter (· ≠ (0 : V))) = Fintype.card F ^ s - 1 := by
      have hsd : Finset.univ.filter (· ≠ (0 : V)) = (Finset.univ : Finset V) \ {0} := by
        ext x; simp
      rw [hsd, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_singleton, Fintype.card_fun, Fintype.card_fin]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hne0]
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by
    have : Nonempty Ω := ⟨0⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : (∑ T : Ω, (#(edgeTuples T) : ℝ)) * (Fintype.card F : ℝ) ^ r =
      ((Fintype.card F ^ s - 1 : ℕ) : ℝ) ^ d * (Fintype.card Ω : ℝ) := by
    rw [hNZ_card] at hsum_mul; exact_mod_cast hsum_mul
  rw [uniformExpect_def, div_eq_div_iff hΩ_pos.ne' (pow_pos hF_pos r).ne']; exact hcast

/-- Expected number of ordered box tuples in `ℱ(T)`: for `r ≥ 1`,
`𝔼[|ℱ(T)|] = ((|F| ^ s - 1) * (|F| ^ s - |F|)) ^ d / |F| ^ (2 ^ d * r)`. -/
theorem expect_card_boxTuples (hr : 1 ≤ r) :
    uniformExpect (fun T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F ↦
        (#(boxTuples T) : ℝ)) =
      (((Fintype.card F ^ s - 1 : ℕ) : ℝ) * ((Fintype.card F ^ s - Fintype.card F : ℕ) : ℝ)) ^ d /
        (Fintype.card F : ℝ) ^ (2 ^ d * r) := by
  classical
  let Ω := Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F
  let V := Fin s → F
  let LI : Finset ((Fin d → V) × (Fin d → V)) :=
    Finset.univ.filter fun p ↦ ∀ j : Fin d, LinearIndependent F ![p.1 j, p.2 j]
  have hswap : ∑ T : Ω, #(boxTuples T) =
      ∑ p : (Fin d → V) × (Fin d → V), (Finset.univ.filter fun T : Ω ↦ p ∈ boxTuples T).card := by
    have h1 : ∀ T : Ω, #(boxTuples T) =
        ∑ p : (Fin d → V) × (Fin d → V), if p ∈ boxTuples T then 1 else 0 := fun T ↦ by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  have hzero : ∀ p : (Fin d → V) × (Fin d → V), p ∉ LI →
      (Finset.univ.filter fun T : Ω ↦ p ∈ boxTuples T).card = 0 := by
    intro p hp; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro T _ hpT
    rcases mem_boxTuples_iff.mp hpT with ⟨hne, heval⟩
    exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      linearIndependent_of_evalBox_eq_one (T ⟨0, hr⟩) p.1 p.2 (heval ⟨0, hr⟩) hne⟩)
  have hsum_mul : (∑ T : Ω, #(boxTuples T)) * Fintype.card F ^ (2 ^ d * r) =
      #LI * Fintype.card Ω := by
    rw [hswap, Finset.sum_mul,
      ← Finset.sum_subset (Finset.subset_univ LI) (fun p _ hp ↦ by rw [hzero p hp, zero_mul])]
    have hcongr : ∑ p ∈ LI,
        (Finset.univ.filter fun T : Ω ↦ p ∈ boxTuples T).card * Fintype.card F ^ (2 ^ d * r) =
        ∑ _p ∈ LI, Fintype.card Ω := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hli : ∀ j : Fin d, LinearIndependent F ![p.1 j, p.2 j] := (Finset.mem_filter.mp hp).2
      have hne : ∀ j : Fin d, p.1 j ≠ p.2 j := fun j h ↦
        zero_ne_one ((hli j).injective (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) (by simpa using h))
      have hfilt : (Finset.univ.filter fun T : Ω ↦ p ∈ boxTuples T) =
          Finset.univ.filter fun T : Ω ↦
            ∀ (k : Fin r) (ε : Fin d → Bool),
              T k (fun j ↦ if ε j then p.2 j else p.1 j) = 1 := by
        ext T; simp [mem_boxTuples_iff, hne]
      rw [hfilt]; exact card_filter_tuple_evalBox_eq_one r p.1 p.2 hli
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hLI_card : #LI = ((Fintype.card F ^ s - 1) * (Fintype.card F ^ s - Fintype.card F)) ^ d := by
    have hS : #(Finset.univ.filter fun u : V × V ↦ LinearIndependent F ![u.1, u.2]) =
        (Fintype.card F ^ s - 1) * (Fintype.card F ^ s - Fintype.card F) := by
      simpa [V, Fintype.card_fun, Fintype.card_fin] using card_linearIndependent_pairs F V
    simpa [LI, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hS] using
      card_pair_tuple_filter (d := d) (V := V) (fun _ u ↦ LinearIndependent F ![u.1, u.2])
  have hΩ_pos : (0 : ℝ) < Fintype.card Ω := by
    have : Nonempty Ω := ⟨0⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : (∑ T : Ω, (#(boxTuples T) : ℝ)) * (Fintype.card F : ℝ) ^ (2 ^ d * r) =
      (((Fintype.card F ^ s - 1 : ℕ) : ℝ) *
        ((Fintype.card F ^ s - Fintype.card F : ℕ) : ℝ)) ^ d * (Fintype.card Ω : ℝ) := by
    rw [hLI_card] at hsum_mul; exact_mod_cast hsum_mul
  rw [uniformExpect_def, div_eq_div_iff hΩ_pos.ne' (pow_pos hF_pos _).ne']; exact hcast

/-- Deterministic affine-line bound: for every `r`-tuple `T` of multilinear forms over a finite
field `F`, `#(badEdgeTuples T) * (|F| - 1) ^ d ≤ #(boxTuples T)`. -/
theorem card_badEdgeTuples_mul_le
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    #(badEdgeTuples T) * (Fintype.card F - 1) ^ d ≤ #(boxTuples T) := by
  classical
  let V := Fin s → F
  let q := Fintype.card F
  let linesOf : (Fin d → V) × (Fin d → V) → (Fin d → AffineSubspace F V) :=
    fun p j ↦ affineLine (F := F) (p.1 j) (p.2 j)
  let L : Finset (Fin d → AffineSubspace F V) := (boxTuples T).image linesOf
  let P : (Fin d → AffineSubspace F V) → Finset ((Fin d → V) × (Fin d → V)) :=
    fun l ↦ Finset.univ.filter fun p ↦ ∀ j : Fin d, p.1 j ∈ l j ∧ p.2 j ∈ l j ∧ p.1 j ≠ p.2 j
  let Q : (Fin d → AffineSubspace F V) → Finset (Fin d → V) :=
    fun l ↦ Finset.univ.filter fun v ↦ ∀ j : Fin d, v j ∈ l j
  have hP_card : ∀ l ∈ L, #(P l) = (q * (q - 1)) ^ d := by
    intro l hl; rcases Finset.mem_image.mp hl with ⟨p₀, hp₀, rfl⟩
    have hp₀_ne : ∀ j : Fin d, p₀.1 j ≠ p₀.2 j := (mem_boxTuples_iff.mp hp₀).1
    have hprod : ∏ j : Fin d,
        #(Finset.univ.filter fun u : V × V ↦
          u.1 ∈ linesOf p₀ j ∧ u.2 ∈ linesOf p₀ j ∧ u.1 ≠ u.2) =
        ∏ _j : Fin d, q * (q - 1) :=
      Finset.prod_congr rfl fun j _ ↦
        card_distinct_pairs_on_affineLine_finset (F := F) (hp₀_ne j)
    simpa [P, hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      card_pair_tuple_filter (d := d) (V := V)
        (fun j u ↦ u.1 ∈ linesOf p₀ j ∧ u.2 ∈ linesOf p₀ j ∧ u.1 ≠ u.2)
  have hQ_card : ∀ l ∈ L, #(Q l) = q ^ d := by
    intro l hl; rcases Finset.mem_image.mp hl with ⟨p₀, hp₀, rfl⟩
    have hp₀_ne : ∀ j : Fin d, p₀.1 j ≠ p₀.2 j := (mem_boxTuples_iff.mp hp₀).1
    have hpi : Q (linesOf p₀) =
        Fintype.piFinset fun j : Fin d ↦ Finset.univ.filter (· ∈ linesOf p₀ j) := by
      ext v; simp [Q]
    rw [hpi, Fintype.card_piFinset, Finset.prod_congr rfl fun j _ ↦
      card_affineLine_finset (F := F) (hp₀_ne j), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hP_sub : ∀ l ∈ L, P l ⊆ boxTuples T := by
    intro l hl p hp; rcases Finset.mem_image.mp hl with ⟨p₀, hp₀, rfl⟩
    rcases mem_boxTuples_iff.mp hp₀ with ⟨_, heval₀⟩
    have hp' := (Finset.mem_filter.mp hp).2
    refine mem_boxTuples_iff.mpr ⟨fun j ↦ (hp' j).2.2, fun i ε ↦ ?_⟩
    refine multilinearMap_apply_eq_one_of_mem_affineSpan_pair
      (T i) p₀.1 p₀.2 (heval₀ i) _ fun j ↦ ?_
    cases ε j
    · simpa [linesOf, affineLine_def] using (hp' j).1
    · simpa [linesOf, affineLine_def] using (hp' j).2.1
  have hdisj : Set.PairwiseDisjoint (L : Set (Fin d → AffineSubspace F V)) P := by
    intro l₁ hl₁ l₂ hl₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    rcases Finset.mem_image.mp hl₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨p₂, _, rfl⟩
    apply hne; funext j
    have h1 := (Finset.mem_filter.mp hp₁).2 j; have h2 := (Finset.mem_filter.mp hp₂).2 j
    exact (affineLine_eq_of_mem_of_ne (F := F) h1.1 h1.2.1 h1.2.2).symm.trans
      (affineLine_eq_of_mem_of_ne (F := F) h2.1 h2.2.1 h2.2.2)
  have hbox_eq : boxTuples T = L.biUnion P := by
    ext p; simp only [Finset.mem_biUnion]
    refine ⟨fun hp ↦ ⟨linesOf p, Finset.mem_image_of_mem linesOf hp,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦
        ⟨left_mem_affineLine (F := F) _ _, right_mem_affineLine (F := F) _ _,
          (mem_boxTuples_iff.mp hp).1 j⟩⟩⟩, fun ⟨l, hl, hp⟩ ↦ hP_sub l hl hp⟩
  have hbox_card : #(boxTuples T) = #L * q ^ d * (q - 1) ^ d := by
    rw [hbox_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hP_card, Finset.sum_const,
      smul_eq_mul, mul_pow, mul_assoc]
  have hbad_sub : badEdgeTuples T ⊆ L.biUnion Q := fun v hv ↦ by
    rcases (mem_badEdgeTuples_iff.mp hv).2 with ⟨v', hvv'⟩
    exact Finset.mem_biUnion.mpr ⟨linesOf (v, v'), Finset.mem_image_of_mem linesOf hvv',
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ left_mem_affineLine (F := F) _ _⟩⟩
  have hbad_le : #(badEdgeTuples T) ≤ #L * q ^ d :=
    (Finset.card_le_card hbad_sub).trans <| Finset.card_biUnion_le.trans <| by
      rw [Finset.sum_congr rfl hQ_card, Finset.sum_const, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hbad_le).trans_eq hbox_card.symm

/-- Real-valued form of the deterministic affine-line bound:
`#(badEdgeTuples T) ≤ (|F| - 1)⁻¹ ^ d * #(boxTuples T)`. -/
theorem card_badEdgeTuples_le_inv_pow_mul
    (T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F) :
    (#(badEdgeTuples T) : ℝ) ≤ ((Fintype.card F - 1 : ℕ) : ℝ)⁻¹ ^ d * (#(boxTuples T) : ℝ) := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat : (#(badEdgeTuples T) : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ) ^ d ≤
      (#(boxTuples T) : ℝ) := by exact_mod_cast card_badEdgeTuples_mul_le T
  rw [inv_pow]
  calc (#(badEdgeTuples T) : ℝ)
      = (((Fintype.card F - 1 : ℕ) : ℝ) ^ d)⁻¹ *
          ((#(badEdgeTuples T) : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ) ^ d) := by
            field_simp [hpos.ne']
    _ ≤ (((Fintype.card F - 1 : ℕ) : ℝ) ^ d)⁻¹ * (#(boxTuples T) : ℝ) := by gcongr

/-- Expected bad-edge bound: `𝔼[|ℬ(T)|] ≤ (|F| - 1)⁻¹ ^ d * 𝔼[|ℱ(T)|]`. -/
theorem expect_card_badEdgeTuples_le :
    uniformExpect (fun T : Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F ↦
        (#(badEdgeTuples T) : ℝ)) ≤
      ((Fintype.card F - 1 : ℕ) : ℝ)⁻¹ ^ d *
        uniformExpect (fun T :
            Fin r → MultilinearMap (RingHom.id F) (fun _ : Fin d ↦ (Fin s → F)) F ↦
          (#(boxTuples T) : ℝ)) := by
  rw [← uniformExpect_const_mul]
  exact uniformExpect_mono fun T ↦ card_badEdgeTuples_le_inv_pow_mul T

end Expectations

end Papers.arxiv_2011_09024
