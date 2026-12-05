module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean T. Vittadello, Michael P. H. Stumpf,
   "Model comparison via simplicial complexes and persistent homology", arXiv:2012.13039,
   https://arxiv.org/abs/2012.13039, DOI: https://doi.org/10.1098/rsos.211361. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.RankInvariant
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Single-Simplex $\mathbb{Z}_2$-Homology and Persistent Rank-Invariant Theory

Concrete algebraic-topological single-simplex addition theory over `ZMod 2` built on
`PreAbstractSimplicialComplex`, `zmodTwoHomologyFunctor`, and `CategoryTheory.rankInvariant`.

## Main declarations

- `cyclesSubmodule`, `boundariesSubmodule`, `ambientChains`, `ambientCycles`, `ambientBoundaries`:
  concrete cycle and boundary submodules in `K.ZModTwoChain k` and an ambient `R.ZModTwoChain k`.
- `zmodTwoHomologyLinearEquiv`, `zmodTwoHomologyLinearEquiv_naturality`,
  `finrank_range_zmodTwoHomologyMap`, `finrank_zmodTwoHomology_add_finrank_boundaries`,
  `finrank_ambientChains_eq`, `toNat_rankInvariant_eq_finrank_range`:
  natural homology quotient identification and exact persistent Betti / rank-invariant formulas.
- `finrank_sup_span_singleton`, `finrank_sup_eq_add_of_eq_sup_span`,
  `finrank_sup_sub_of_eq_sup_span`:
  finite-dimensional dimension update under adjoining one vector over a division ring.
- `IsSingleSimplexExtension`, `IsPositiveSimplex`, `isPositiveSimplex_iff_ambientBoundaries`,
  `exists_cycle_generator_of_isPositiveSimplex`, `ambientBoundaries_eq_of_isPositiveSimplex`,
  `ambientCycles_eq_of_not_isPositiveSimplex`, `ambientBoundaries_jump_of_not_isPositiveSimplex`,
  `isPositiveSimplex_mono_of_singleSimplexExtension`, `cycle_generator_transfer_of_submodel`,
  `exists_shared_cycle_generator_of_submodel`:
  exact single-simplex chain, cycle, and boundary jump theorems and submodel transfer.

## Source correspondence

- Supports Section 2.3 (, ,
  , Submodel Proposition, ,
  ) of `arXiv:2012.13039` via concrete single-simplex $\mathbb{Z}_2$
  chain, cycle, boundary, and homology rank-invariant updates.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2012_13039

open CategoryTheory PaperLib PreAbstractSimplicialComplex

/-! ### 1. Concrete cycles, boundaries, and ambient subspaces -/

section AmbientSubspaces

variable {V : Type u} {L K R : PreAbstractSimplicialComplex V}

/-- Concrete degree-`k` cycle submodule `Z_k(K; ZMod 2)` inside `K.ZModTwoChain k`. -/
@[expose] noncomputable def cyclesSubmodule (K : PreAbstractSimplicialComplex V) :
    (k : ℕ) → Submodule (ZMod 2) (K.ZModTwoChain k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (K.zmodTwoBoundary k)

/-- In degree `0`, every chain is a cycle. -/
@[simp] lemma cyclesSubmodule_zero (K : PreAbstractSimplicialComplex V) :
    cyclesSubmodule K 0 = ⊤ := rfl

/-- In degree `k + 1`, cycles are the kernel of `K.zmodTwoBoundary k`. -/
@[simp] lemma cyclesSubmodule_succ (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    cyclesSubmodule K (k + 1) = LinearMap.ker (K.zmodTwoBoundary k) := rfl

/-- Concrete degree-`k` boundary submodule `B_k(K; ZMod 2) = range (∂_k)`. -/
@[expose] noncomputable def boundariesSubmodule (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Submodule (ZMod 2) (K.ZModTwoChain k) := LinearMap.range (K.zmodTwoBoundary k)

/-- Every boundary in `K` is a cycle: `B_k(K) ≤ Z_k(K)`. -/
theorem boundariesSubmodule_le_cyclesSubmodule (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    boundariesSubmodule K k ≤ cyclesSubmodule K k := by
  cases k with
  | zero => exact le_top
  | succ k =>
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun (K.zmodTwoBoundary_comp_zmodTwoBoundary k) x

/-- The chain map induced by `h : L ≤ K` is injective in every degree. -/
theorem zmodTwoChainMap_injective (h : L ≤ K) (k : ℕ) :
    Function.Injective (zmodTwoChainMap h k) := fun x y hxy ↦ by
  rw [zmodTwoChainMap_def, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at hxy
  exact Finsupp.mapDomain_injective (Simplex.mapOfLE_injective h) hxy

/-- Image of `K.ZModTwoChain k` inside `R.ZModTwoChain k` along `hKR : K ≤ R`. -/
@[expose] noncomputable def ambientChains (hKR : K ≤ R) (k : ℕ) :
    Submodule (ZMod 2) (R.ZModTwoChain k) := LinearMap.range (zmodTwoChainMap hKR k)

/-- Image of `cyclesSubmodule K k` inside `R.ZModTwoChain k` along `hKR : K ≤ R`. -/
@[expose] noncomputable def ambientCycles (hKR : K ≤ R) (k : ℕ) :
    Submodule (ZMod 2) (R.ZModTwoChain k) := (cyclesSubmodule K k).map (zmodTwoChainMap hKR k)

/-- Image of `boundariesSubmodule K k` inside `R.ZModTwoChain k` along `hKR : K ≤ R`. -/
@[expose] noncomputable def ambientBoundaries (hKR : K ≤ R) (k : ℕ) :
    Submodule (ZMod 2) (R.ZModTwoChain k) := (boundariesSubmodule K k).map (zmodTwoChainMap hKR k)

/-- Support characterization of `ambientChains hKR k`. -/
theorem mem_ambientChains_iff (hKR : K ≤ R) {k : ℕ} {c : R.ZModTwoChain k} :
    c ∈ ambientChains hKR k ↔ ∀ σ : R.Simplex k, c σ ≠ 0 → σ.1 ∈ K := by
  refine ⟨fun ⟨x, hx⟩ σ hne ↦ ?_, fun hc ↦ ?_⟩
  · subst hx; rw [zmodTwoChainMap_def, Finsupp.lmapDomain_apply] at hne
    obtain ⟨τ, hτ⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hne; exact hτ ▸ τ.2.1
  · let x : K.ZModTwoChain k :=
      Finsupp.comapDomain (Simplex.mapOfLE hKR) c (Simplex.mapOfLE_injective hKR).injOn
    refine ⟨x, Finsupp.ext fun σ ↦ ?_⟩; rw [zmodTwoChainMap_def, Finsupp.lmapDomain_apply]
    by_cases hσ : σ.1 ∈ K
    · let τ : K.Simplex k := ⟨σ.1, hσ, σ.2.2⟩
      rw [← (Subtype.ext rfl : Simplex.mapOfLE hKR τ = σ),
        Finsupp.mapDomain_apply_of_injective (Simplex.mapOfLE_injective hKR)]
      exact Finsupp.comapDomain_apply _ _ _ τ
    · have hnot : σ ∉ Set.range (Simplex.mapOfLE hKR (k := k)) := fun ⟨τ, h⟩ ↦ hσ (h ▸ τ.2.1)
      rw [Finsupp.mapDomain_of_notMem_range x σ hnot]
      by_contra hne; exact hσ (hc σ (Ne.symm hne))

/-- Monotonicity of `ambientChains` along `L ≤ K ≤ R`. -/
theorem ambientChains_mono (hLK : L ≤ K) (hLR : L ≤ R) (hKR : K ≤ R) (k : ℕ) :
    ambientChains hLR k ≤ ambientChains hKR k := by
  rintro _ ⟨x, rfl⟩
  exact ⟨zmodTwoChainMap hLK k x,
    by simpa [LinearMap.comp_apply] using LinearMap.congr_fun (zmodTwoChainMap_comp hLK hKR k) x⟩

/-- Ambient cycles of `K` in `R` equal `ambientChains hKR k ⊓ cyclesSubmodule R k`. -/
theorem ambientCycles_eq_inf_ambientChains (hKR : K ≤ R) (k : ℕ) :
    ambientCycles hKR k = ambientChains hKR k ⊓ cyclesSubmodule R k := by
  cases k with
  | zero => rw [ambientCycles, cyclesSubmodule_zero, cyclesSubmodule_zero, inf_top_eq,
      Submodule.map_top, ambientChains]
  | succ k =>
    ext x
    simp only [ambientCycles, ambientChains, cyclesSubmodule_succ, Submodule.mem_map,
      Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨fun ⟨y, hy, hx⟩ ↦ ?_, fun ⟨⟨y, hy⟩, hx⟩ ↦ ?_⟩
    · subst hx; have hc := LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap hKR k) y
      exact ⟨⟨y, rfl⟩, by simpa [LinearMap.comp_apply, hy] using hc⟩
    · subst hy; have hc := LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap hKR k) y
      exact ⟨y, zmodTwoChainMap_injective hKR k (by simpa [LinearMap.comp_apply, hx] using hc.symm),
        rfl⟩

/-- Ambient boundaries of `K` in `R` equal the `∂_k`-image of `K`'s `(k + 1)`-chains. -/
theorem ambientBoundaries_eq_map_boundary (hKR : K ≤ R) (k : ℕ) :
    ambientBoundaries hKR k = (ambientChains hKR (k + 1)).map (R.zmodTwoBoundary k) := by
  rw [ambientBoundaries, boundariesSubmodule, ambientChains, ← LinearMap.range_comp,
    ← LinearMap.range_comp, zmodTwoBoundary_comp_zmodTwoChainMap hKR k]

/-- Monotonicity of `ambientCycles` along `L ≤ K ≤ R`. -/
theorem ambientCycles_mono (hLK : L ≤ K) (hLR : L ≤ R) (hKR : K ≤ R) (k : ℕ) :
    ambientCycles hLR k ≤ ambientCycles hKR k := by
  rw [ambientCycles_eq_inf_ambientChains hLR k, ambientCycles_eq_inf_ambientChains hKR k]
  exact inf_le_inf_right _ (ambientChains_mono hLK hLR hKR k)

/-- Monotonicity of `ambientBoundaries` along `L ≤ K ≤ R`. -/
theorem ambientBoundaries_mono (hLK : L ≤ K) (hLR : L ≤ R) (hKR : K ≤ R) (k : ℕ) :
    ambientBoundaries hLR k ≤ ambientBoundaries hKR k := by
  rw [ambientBoundaries_eq_map_boundary hLR k, ambientBoundaries_eq_map_boundary hKR k]
  exact Submodule.map_mono (ambientChains_mono hLK hLR hKR (k + 1))

/-- Ambient boundaries lie inside ambient cycles. -/
theorem ambientBoundaries_le_ambientCycles (hKR : K ≤ R) (k : ℕ) :
    ambientBoundaries hKR k ≤ ambientCycles hKR k :=
  Submodule.map_mono (boundariesSubmodule_le_cyclesSubmodule K k)

/-- Ambient cycles lie inside ambient chains. -/
theorem ambientCycles_le_ambientChains (hKR : K ≤ R) (k : ℕ) :
    ambientCycles hKR k ≤ ambientChains hKR k := by
  rw [ambientCycles_eq_inf_ambientChains hKR k]; exact inf_le_left

/-- The empty subcomplex `⊥ ≤ R` has trivial ambient chains. -/
@[simp] theorem ambientChains_bot (hbot : (⊥ : PreAbstractSimplicialComplex V) ≤ R) (k : ℕ) :
    ambientChains hbot k = ⊥ :=
  le_bot_iff.mp fun _ hc ↦ (Submodule.mem_bot (ZMod 2)).mpr <|
    Finsupp.ext fun σ ↦ by by_contra hne; exact (mem_ambientChains_iff hbot).mp hc σ hne

/-- The empty subcomplex `⊥ ≤ R` has trivial ambient cycles. -/
@[simp] theorem ambientCycles_bot (hbot : (⊥ : PreAbstractSimplicialComplex V) ≤ R) (k : ℕ) :
    ambientCycles hbot k = ⊥ :=
  le_bot_iff.mp ((ambientCycles_le_ambientChains hbot k).trans (by rw [ambientChains_bot]))

/-- The empty subcomplex `⊥ ≤ R` has trivial ambient boundaries. -/
@[simp] theorem ambientBoundaries_bot (hbot : (⊥ : PreAbstractSimplicialComplex V) ≤ R) (k : ℕ) :
    ambientBoundaries hbot k = ⊥ :=
  le_bot_iff.mp ((ambientBoundaries_le_ambientCycles hbot k).trans (by rw [ambientCycles_bot]))

end AmbientSubspaces

/-! ### 2. Bridge to `zmodTwoHomologyFunctor` and rank-invariant formulas -/

section HomologyBridge

variable {V : Type u} {L K L₁ L₂ R : PreAbstractSimplicialComplex V}

/-- Restriction of `zmodTwoChainMap hLK k` to concrete cycle submodules. -/
@[expose] noncomputable def cyclesMapLinear (hLK : L ≤ K) (k : ℕ) :
    cyclesSubmodule L k →ₗ[ZMod 2] cyclesSubmodule K k :=
  LinearMap.restrict (zmodTwoChainMap hLK k) fun x hx ↦ by
    have hmem : zmodTwoChainMap hLK k x ∈ ambientCycles hLK k := ⟨x, hx, rfl⟩
    rw [ambientCycles_eq_inf_ambientChains hLK k] at hmem; exact hmem.2

/-- Forward evaluation of `cyclesMapLinear` on underlying chains. -/
@[simp] lemma coe_cyclesMapLinear_apply (hLK : L ≤ K) (k : ℕ) (x : cyclesSubmodule L k) :
    (cyclesMapLinear hLK k x : K.ZModTwoChain k) = zmodTwoChainMap hLK k x.1 := rfl

/-- `cyclesMapLinear hLK k` carries boundaries of `L` into boundaries of `K`. -/
theorem boundariesSubmodule_comap_le (hLK : L ≤ K) (k : ℕ) :
    (boundariesSubmodule L k).comap (cyclesSubmodule L k).subtype ≤
      ((boundariesSubmodule K k).comap (cyclesSubmodule K k).subtype).comap
        (cyclesMapLinear hLK k) := by
  rintro x ⟨y, hy⟩
  refine ⟨zmodTwoChainMap hLK (k + 1) y, ?_⟩
  have hc := LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap hLK k) y
  simpa [LinearMap.comp_apply, hy] using hc

private lemma zmodTwoChainComplex_d_eq (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    K.zmodTwoChainComplex.d (k + 1) k = ModuleCat.ofHom (K.zmodTwoBoundary k) := by
  rw [K.zmodTwoChainComplex_d k]; exact (Category.id_comp _).trans (Category.comp_id _)

private lemma mem_ker_sc_g_iff (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (x : K.ZModTwoChain k) :
    x ∈ LinearMap.ker (K.zmodTwoChainComplex.sc k).g.hom ↔ x ∈ cyclesSubmodule K k := by
  cases k with
  | zero =>
    have hg0 : (K.zmodTwoChainComplex.sc 0).g = 0 :=
      K.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
    rw [hg0, ModuleCat.hom_zero, LinearMap.ker_zero]; rfl
  | succ k =>
    have hnext : k = (ComplexShape.down ℕ).next (k + 1) := ((ComplexShape.down ℕ).next_eq' rfl).symm
    change x ∈ LinearMap.ker
        (K.zmodTwoChainComplex.d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom ↔ _
    generalize hj : (ComplexShape.down ℕ).next (k + 1) = j at hnext ⊢
    clear hj; rcases hnext with rfl; rw [zmodTwoChainComplex_d_eq K k]; rfl

private lemma exists_sc_f_eq_iff (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (y : K.ZModTwoChain k) :
    (∃ x : (K.zmodTwoChainComplex.sc k).X₁, (K.zmodTwoChainComplex.sc k).f.hom x = y) ↔
      y ∈ boundariesSubmodule K k := by
  have hprev : k + 1 = (ComplexShape.down ℕ).prev k := ((ComplexShape.down ℕ).prev_eq' rfl).symm
  change (∃ x, (K.zmodTwoChainComplex.d ((ComplexShape.down ℕ).prev k) k).hom x = y) ↔ _
  generalize hj : (ComplexShape.down ℕ).prev k = j at hprev ⊢
  clear hj; rcases hprev with rfl; rw [zmodTwoChainComplex_d_eq K k]; rfl

private noncomputable def scCyclesEquiv (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    LinearMap.ker (K.zmodTwoChainComplex.sc k).g.hom ≃ₗ[ZMod 2] cyclesSubmodule K k where
  toFun x := ⟨x.1, (mem_ker_sc_g_iff K k x.1).mp x.2⟩
  invFun x := ⟨x.1, (mem_ker_sc_g_iff K k x.1).mpr x.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

private noncomputable def scQuotLinearEquiv (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (K.zmodTwoChainComplex.sc k).moduleCatLeftHomologyData.H ≃ₗ[ZMod 2]
      (cyclesSubmodule K k ⧸ (boundariesSubmodule K k).comap (cyclesSubmodule K k).subtype) :=
  Submodule.Quotient.equiv
    (LinearMap.range (K.zmodTwoChainComplex.sc k).moduleCatToCycles)
    ((boundariesSubmodule K k).comap (cyclesSubmodule K k).subtype) (scCyclesEquiv K k) <| by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
      rw [← exists_sc_f_eq_iff K k z.1]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, hyz⟩ ↦ ⟨x, congrArg Subtype.val hyz⟩,
        fun ⟨x, hx⟩ ↦ ⟨(K.zmodTwoChainComplex.sc k).moduleCatToCycles x, ⟨x, rfl⟩, Subtype.ext hx⟩⟩

/-- Explicit `ZMod 2`-linear equivalence identifying `(zmodTwoHomologyFunctor V k).obj K` with the
concrete quotient `Z_k(K) ⧸ B_k(K)`. -/
noncomputable def zmodTwoHomologyLinearEquiv (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    ((zmodTwoHomologyFunctor V k).obj K) ≃ₗ[ZMod 2]
      (cyclesSubmodule K k ⧸ (boundariesSubmodule K k).comap (cyclesSubmodule K k).subtype) :=
  (K.zmodTwoChainComplex.sc k).moduleCatHomologyIso.toLinearEquiv.trans (scQuotLinearEquiv K k)

/-- Naturality of `zmodTwoHomologyLinearEquiv` for subcomplex inclusions `hLK : L ≤ K`. -/
theorem zmodTwoHomologyLinearEquiv_naturality (hLK : L ≤ K) (k : ℕ)
    (x : (zmodTwoHomologyFunctor V k).obj L) :
    zmodTwoHomologyLinearEquiv K k
        (((zmodTwoHomologyFunctor V k).map (homOfLE hLK)).hom x) =
      Submodule.mapQ _ _ (cyclesMapLinear hLK k) (boundariesSubmodule_comap_le hLK k)
        (zmodTwoHomologyLinearEquiv L k x) := by
  let S₁ := L.zmodTwoChainComplex.sc k; let S₂ := K.zmodTwoChainComplex.sc k
  let φ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} (ZMod 2))
    (ComplexShape.down ℕ) k).map (zmodTwoChainComplexMap hLK)
  let cMap : S₁.moduleCatLeftHomologyData.K ⟶ S₂.moduleCatLeftHomologyData.K :=
    S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ S₂.moduleCatCyclesIso.hom
  have hcyc_i : cMap ≫ S₂.moduleCatLeftHomologyData.i = S₁.moduleCatLeftHomologyData.i ≫ φ.τ₂ := by
    simp only [cMap, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i,
      ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
  have hhom_π : S₁.moduleCatLeftHomologyData.π ≫ S₁.moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap φ ≫ S₂.moduleCatHomologyIso.hom =
      cMap ≫ S₂.moduleCatLeftHomologyData.π := by
    simp only [cMap, Category.assoc, ← ShortComplex.moduleCatCyclesIso_inv_π_assoc,
      ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (S₁.moduleCatHomologyIso.toLinearEquiv x)
  rw [(S₁.moduleCatHomologyIso.toLinearEquiv.symm_apply_eq.mpr hy).symm]
  let y₂ : LinearMap.ker S₂.g.hom := cMap.hom y
  have hstep : S₂.moduleCatHomologyIso.hom.hom ((ShortComplex.homologyMap φ).hom
      (S₁.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk y))) = Submodule.Quotient.mk y₂ :=
    congrArg (fun m ↦ m.hom y) hhom_π
  have hval : y₂.1 = zmodTwoChainMap hLK k y.1 := congrArg (fun m ↦ m.hom y) hcyc_i
  have hinv := S₁.moduleCatHomologyIso.toLinearEquiv.apply_symm_apply (Submodule.Quotient.mk y)
  change scQuotLinearEquiv K k (S₂.moduleCatHomologyIso.hom.hom ((ShortComplex.homologyMap φ).hom
      (S₁.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk y)))) =
    Submodule.mapQ _ _ (cyclesMapLinear hLK k) (boundariesSubmodule_comap_le hLK k)
      (scQuotLinearEquiv L k (S₁.moduleCatHomologyIso.toLinearEquiv
        (S₁.moduleCatHomologyIso.toLinearEquiv.symm (Submodule.Quotient.mk y))))
  rw [hinv, hstep]; exact congrArg Submodule.Quotient.mk (Subtype.ext hval)

/-- Finite-dimensionality of `K.ZModTwoChain k` for finite `K`. -/
theorem finiteDimensional_zmodTwoChain_of_finite (hK : K.faces.Finite) (k : ℕ) :
    FiniteDimensional (ZMod 2) (K.ZModTwoChain k) := by
  have : Finite (K.Simplex k) := finite_simplex_of_finite hK k; infer_instance

/-- For finite `K ≤ R`, `dim (ambientChains hKR k) = Nat.card (K.Simplex k)`. -/
theorem finrank_ambientChains_eq (hK : K.faces.Finite) (hKR : K ≤ R) (k : ℕ) :
    Module.finrank (ZMod 2) (ambientChains hKR k) = Nat.card (K.Simplex k) := by
  have : Finite (K.Simplex k) := finite_simplex_of_finite hK k
  let _ : Fintype (K.Simplex k) := Fintype.ofFinite (K.Simplex k)
  rw [ambientChains, (LinearEquiv.ofInjective (zmodTwoChainMap hKR k)
    (zmodTwoChainMap_injective hKR k)).finrank_eq.symm,
    Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- In degree `0`, `dim (ambientCycles hKR 0) = dim (ambientChains hKR 0)`. -/
theorem finrank_ambientCycles_zero (hKR : K ≤ R) :
    Module.finrank (ZMod 2) (ambientCycles hKR 0) =
      Module.finrank (ZMod 2) (ambientChains hKR 0) := by
  rw [ambientCycles_eq_inf_ambientChains hKR 0, cyclesSubmodule_zero, inf_top_eq]

/-- Rank-nullity on `K.zmodTwoBoundary k` lifted into `R`:
`dim Z_{k + 1}(K) + dim B_k(K) = dim C_{k + 1}(K)`. -/
theorem finrank_ambientCycles_succ_add_finrank_ambientBoundaries (hK : K.faces.Finite)
    (hKR : K ≤ R) (k : ℕ) :
    Module.finrank (ZMod 2) (ambientCycles hKR (k + 1)) +
        Module.finrank (ZMod 2) (ambientBoundaries hKR k) =
      Module.finrank (ZMod 2) (ambientChains hKR (k + 1)) := by
  have : FiniteDimensional (ZMod 2) (K.ZModTwoChain (k + 1)) :=
    finiteDimensional_zmodTwoChain_of_finite hK (k + 1)
  have hZ := (Submodule.equivMapOfInjective (zmodTwoChainMap hKR (k + 1))
    (zmodTwoChainMap_injective hKR (k + 1)) (cyclesSubmodule K (k + 1))).finrank_eq.symm
  have hB := (Submodule.equivMapOfInjective (zmodTwoChainMap hKR k)
    (zmodTwoChainMap_injective hKR k) (boundariesSubmodule K k)).finrank_eq.symm
  have hC := (LinearEquiv.ofInjective (zmodTwoChainMap hKR (k + 1))
    (zmodTwoChainMap_injective hKR (k + 1))).finrank_eq.symm
  rw [ambientCycles, ambientBoundaries, ambientChains, hZ, hB, hC,
    cyclesSubmodule_succ, boundariesSubmodule, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (K.zmodTwoBoundary k)

/-- Persistent Betti / rank-invariant identity in additive form:
`dim im(H_k(L₁) → H_k(L₂)) + dim B_k(L₂) = dim (Z_k(L₁) ⊔ B_k(L₂))`. -/
theorem finrank_range_zmodTwoHomologyMap (hR : R.faces.Finite) (h12 : L₁ ≤ L₂)
    (h1R : L₁ ≤ R) (h2R : L₂ ≤ R) (k : ℕ) :
    Module.finrank (ZMod 2)
        (LinearMap.range (((zmodTwoHomologyFunctor V k).map (homOfLE h12)).hom)) +
        Module.finrank (ZMod 2) (ambientBoundaries h2R k) =
      Module.finrank (ZMod 2) ↥(ambientCycles h1R k ⊔ ambientBoundaries h2R k) := by
  have : FiniteDimensional (ZMod 2) (R.ZModTwoChain k) :=
    finiteDimensional_zmodTwoChain_of_finite hR k
  let f := ((zmodTwoHomologyFunctor V k).map (homOfLE h12)).hom
  let q₁₂ := Submodule.mapQ _ _ (cyclesMapLinear h12 k) (boundariesSubmodule_comap_le h12 k)
  let e₁ := zmodTwoHomologyLinearEquiv L₁ k; let e₂ := zmodTwoHomologyLinearEquiv L₂ k
  have hrange_eq : Module.finrank (ZMod 2) (LinearMap.range f) =
      Module.finrank (ZMod 2) (LinearMap.range q₁₂) := by
    rw [(e₂.submoduleMap (LinearMap.range f)).finrank_eq, ← LinearMap.range_comp,
      show e₂.toLinearMap.comp f = q₁₂.comp e₁.toLinearMap from
        LinearMap.ext (zmodTwoHomologyLinearEquiv_naturality h12 k),
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e₁.surjective)]
  let Z₁ := ambientCycles h1R k; let B₂ := ambientBoundaries h2R k
  have hsup_le : Z₁ ⊔ B₂ ≤ ambientCycles h2R k :=
    sup_le (ambientCycles_mono h12 h1R h2R k) (ambientBoundaries_le_ambientCycles h2R k)
  let ι₂ : cyclesSubmodule L₂ k ≃ₗ[ZMod 2] ambientCycles h2R k :=
    Submodule.equivMapOfInjective (zmodTwoChainMap h2R k)
      (zmodTwoChainMap_injective h2R k) (cyclesSubmodule L₂ k)
  let π₂ := ((boundariesSubmodule L₂ k).comap (cyclesSubmodule L₂ k).subtype).mkQ
  let g : ↥(Z₁ ⊔ B₂) →ₗ[ZMod 2] _ :=
    π₂.comp (ι₂.symm.toLinearMap.comp (Submodule.inclusion hsup_le))
  have hι_z : ∀ y₁ : cyclesSubmodule L₁ k,
      ι₂.symm ⟨zmodTwoChainMap h1R k y₁.1,
        ambientCycles_mono h12 h1R h2R k (Submodule.mem_map_of_mem y₁.2)⟩ =
        cyclesMapLinear h12 k y₁ := fun y₁ ↦
    ι₂.injective (by
      rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
      exact (LinearMap.congr_fun (zmodTwoChainMap_comp h12 h2R k) y₁.1).symm)
  have hrange_g : LinearMap.range g = LinearMap.range q₁₂ := by
    ext w; simp only [LinearMap.mem_range]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, hv⟩, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩
      have hιb : ι₂.symm ⟨zmodTwoChainMap h2R k b',
          ambientBoundaries_le_ambientCycles h2R k (Submodule.mem_map_of_mem hb')⟩ =
          ⟨b', boundariesSubmodule_le_cyclesSubmodule L₂ k hb'⟩ :=
        ι₂.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
      have hsplit : Submodule.inclusion hsup_le
          ⟨zmodTwoChainMap h1R k y₁ + zmodTwoChainMap h2R k b',
            Submodule.add_mem_sup (Submodule.mem_map_of_mem hy₁) (Submodule.mem_map_of_mem hb')⟩ =
          ⟨_, ambientCycles_mono h12 h1R h2R k (Submodule.mem_map_of_mem hy₁)⟩ +
          ⟨_, ambientBoundaries_le_ambientCycles h2R k (Submodule.mem_map_of_mem hb')⟩ := rfl
      have hπb : π₂ ⟨b', boundariesSubmodule_le_cyclesSubmodule L₂ k hb'⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hb'
      refine ⟨Submodule.Quotient.mk ⟨y₁, hy₁⟩, ?_⟩
      change q₁₂ (Submodule.Quotient.mk ⟨y₁, hy₁⟩) = π₂ (ι₂.symm (Submodule.inclusion hsup_le _))
      rw [hsplit, map_add, hι_z ⟨y₁, hy₁⟩, hιb, map_add, hπb, add_zero]; rfl
    · rintro ⟨u, rfl⟩; obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      refine ⟨⟨zmodTwoChainMap h1R k y₁.1,
        Submodule.mem_sup_left (Submodule.mem_map_of_mem y₁.2)⟩, ?_⟩
      change π₂ (ι₂.symm ⟨zmodTwoChainMap h1R k y₁.1, _⟩) = q₁₂ (Submodule.Quotient.mk y₁)
      rw [hι_z y₁]; rfl
  have hker_g : LinearMap.ker g = B₂.comap (Z₁ ⊔ B₂).subtype := by
    ext ⟨v, hv⟩; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    change (Submodule.Quotient.mk (ι₂.symm ⟨v, hsup_le hv⟩) :
      cyclesSubmodule L₂ k ⧸ (boundariesSubmodule L₂ k).comap (cyclesSubmodule L₂ k).subtype) = 0 ↔
      v ∈ ambientBoundaries h2R k
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    have hv_eq : zmodTwoChainMap h2R k (ι₂.symm ⟨v, hsup_le hv⟩).1 = v :=
      congrArg Subtype.val (ι₂.apply_symm_apply ⟨v, hsup_le hv⟩)
    exact ⟨fun h ↦ ⟨_, h, hv_eq⟩, fun ⟨b, hb, hbv⟩ ↦
      (zmodTwoChainMap_injective h2R k (hv_eq.trans hbv.symm)) ▸ hb⟩
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker g) = Module.finrank (ZMod 2) B₂ := by
    rw [hker_g]; exact (Submodule.comapSubtypeEquivOfLe (le_sup_right : B₂ ≤ Z₁ ⊔ B₂)).finrank_eq
  rw [hrange_eq, ← hrange_g, ← hfin_ker]; exact LinearMap.finrank_range_add_finrank_ker g

/-- Monotonicity bound `dim B_k(L₂) ≤ dim (Z_k(L₁) ⊔ B_k(L₂))`. -/
theorem finrank_ambientBoundaries_le_sup (hR : R.faces.Finite) (h1R : L₁ ≤ R) (h2R : L₂ ≤ R)
    (k : ℕ) :
    Module.finrank (ZMod 2) (ambientBoundaries h2R k) ≤
      Module.finrank (ZMod 2) ↥(ambientCycles h1R k ⊔ ambientBoundaries h2R k) := by
  have : FiniteDimensional (ZMod 2) (R.ZModTwoChain k) :=
    finiteDimensional_zmodTwoChain_of_finite hR k
  exact Submodule.finrank_mono (le_sup_right : ambientBoundaries h2R k ≤
    ambientCycles h1R k ⊔ ambientBoundaries h2R k)

/-- Persistent Betti / rank-invariant dimension formula in subtraction form. -/
theorem finrank_range_zmodTwoHomologyMap_eq_sub (hR : R.faces.Finite) (h12 : L₁ ≤ L₂)
    (h1R : L₁ ≤ R) (h2R : L₂ ≤ R) (k : ℕ) :
    Module.finrank (ZMod 2)
        (LinearMap.range (((zmodTwoHomologyFunctor V k).map (homOfLE h12)).hom)) =
      Module.finrank (ZMod 2) ↥(ambientCycles h1R k ⊔ ambientBoundaries h2R k) -
        Module.finrank (ZMod 2) (ambientBoundaries h2R k) := by
  have h := finrank_range_zmodTwoHomologyMap hR h12 h1R h2R k; omega

/-- Ordinary Betti number formula: `dim H_k(K) + dim B_k(K) = dim Z_k(K)`. -/
theorem finrank_zmodTwoHomology_add_finrank_boundaries (hR : R.faces.Finite) (hKR : K ≤ R)
    (k : ℕ) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj K) +
        Module.finrank (ZMod 2) (ambientBoundaries hKR k) =
      Module.finrank (ZMod 2) (ambientCycles hKR k) := by
  have h := finrank_range_zmodTwoHomologyMap hR (le_refl K) hKR hKR k
  have hid : ((zmodTwoHomologyFunctor V k).map (homOfLE (le_refl K))).hom = LinearMap.id := by
    rw [Subsingleton.elim (homOfLE (le_refl K)) (𝟙 K), (zmodTwoHomologyFunctor V k).map_id K,
      ModuleCat.hom_id]
  rw [hid, LinearMap.range_id, finrank_top,
    sup_eq_left.mpr (ambientBoundaries_le_ambientCycles hKR k)] at h
  exact h

/-- Bridge from `CategoryTheory.rankInvariant` on `K.persistentHomologyDiagram hw k` to
`Module.finrank` of the range of the homology map between weight sublevels. -/
theorem toNat_rankInvariant_eq_finrank_range {W : Type} (K : PreAbstractSimplicialComplex W)
    {P : Type*} [Preorder P] {w : Finset W → P} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a b : P} (hab : a ≤ b) :
    (CategoryTheory.rankInvariant (K.persistentHomologyDiagram hw k) hab).toNat =
      Module.finrank (ZMod 2)
        (LinearMap.range (((zmodTwoHomologyFunctor W k).map
          (homOfLE (K.weightSublevel_mono hw hab))).hom)) := by
  rw [CategoryTheory.rankInvariant_def, persistentHomologyDiagram_map]; rfl

/-- Additive persistent Betti / rank-invariant formula for `K.persistentHomologyDiagram`:
`rk(a ≤ b).toNat + dim B_k(K_{≤ b}) = dim (Z_k(K_{≤ a}) ⊔ B_k(K_{≤ b}))`. -/
theorem toNat_rankInvariant_add_finrank_ambientBoundaries {W : Type}
    {K : PreAbstractSimplicialComplex W} (hK : K.faces.Finite) {P : Type*} [Preorder P]
    {w : Finset W → P} (hw : K.IsFaceMonotone w) (k : ℕ) {a b : P} (hab : a ≤ b) :
    (CategoryTheory.rankInvariant (K.persistentHomologyDiagram hw k) hab).toNat +
        Module.finrank (ZMod 2) (ambientBoundaries (K.weightSublevel_le_self hw b) k) =
      Module.finrank (ZMod 2)
        ↥(ambientCycles (K.weightSublevel_le_self hw a) k ⊔
          ambientBoundaries (K.weightSublevel_le_self hw b) k) := by
  rw [toNat_rankInvariant_eq_finrank_range K hw k hab]
  exact finrank_range_zmodTwoHomologyMap hK (K.weightSublevel_mono hw hab)
    (K.weightSublevel_le_self hw a) (K.weightSublevel_le_self hw b) k

end HomologyBridge

/-! ### 3. Finite-dimensional subspace-plus-one-vector lemmas -/

section SubspacePlusVector

variable {K : Type*} [DivisionRing K] {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]

/-- Dimension jump when adjoining a single vector `v` to a subspace `W` over a division ring `K`. -/
theorem finrank_sup_span_singleton (W : Submodule K M) (v : M) [Decidable (v ∈ W)] :
    Module.finrank K ↥(W ⊔ Submodule.span K {v}) =
      Module.finrank K W + if v ∈ W then 0 else 1 := by
  by_cases hv : v ∈ W
  · rw [ite_eq_left hv, add_zero,
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))]
  · rw [ite_eq_right hv]; exact Submodule.finrank_sup_span_singleton hv

/-- Additive dimension update of `W₂ ⊔ U` relative to `W₁ ⊔ U` when `W₂ = W₁ ⊔ span {z}`. -/
theorem finrank_sup_eq_add_of_eq_sup_span {W₁ W₂ : Submodule K M} {z : M}
    (hW : W₂ = W₁ ⊔ Submodule.span K {z}) (U : Submodule K M) [Decidable (z ∈ W₁ ⊔ U)] :
    Module.finrank K ↥(W₂ ⊔ U) =
      Module.finrank K ↥(W₁ ⊔ U) + if z ∈ W₁ ⊔ U then 0 else 1 := by
  rw [hW, sup_right_comm]; exact finrank_sup_span_singleton (W₁ ⊔ U) z

/-- Subtractive dimension jump `dim (W₂ ⊔ U) - dim (W₁ ⊔ U)` when `W₂ = W₁ ⊔ span {z}`. -/
theorem finrank_sup_sub_of_eq_sup_span {W₁ W₂ : Submodule K M} {z : M}
    (hW : W₂ = W₁ ⊔ Submodule.span K {z}) (U : Submodule K M) [Decidable (z ∈ W₁ ⊔ U)] :
    Module.finrank K ↥(W₂ ⊔ U) - Module.finrank K ↥(W₁ ⊔ U) =
      if z ∈ W₁ ⊔ U then 0 else 1 := by
  rw [finrank_sup_eq_add_of_eq_sup_span hW U, Nat.add_sub_cancel_left]

end SubspacePlusVector

/-! ### 4. Single-simplex extensions and positive/negative dichotomy -/

section SingleSimplexExtension

variable {V : Type u} {A B A' B' R : PreAbstractSimplicialComplex V} {σ : Finset V}

/-- `B` is obtained from `A` by adjoining a single face `σ`. -/
@[expose] def IsSingleSimplexExtension (A B : PreAbstractSimplicialComplex V) (σ : Finset V) :
    Prop := A ≤ B ∧ σ ∈ B ∧ σ ∉ A ∧ ∀ τ ∈ B, τ ∈ A ∨ τ = σ

/-- Adding a `p`-simplex leaves ambient chains unchanged in degrees `k ≠ p`. -/
theorem ambientChains_eq_of_singleSimplexExtension_ne {p k : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) (hk : k ≠ p) : ambientChains hBR k = ambientChains hAR k := by
  refine le_antisymm (fun c hc ↦ (mem_ambientChains_iff hAR).mpr fun τ hτ ↦ ?_)
    (ambientChains_mono hExt.1 hAR hBR k)
  rcases hExt.2.2.2 τ ((mem_ambientChains_iff hBR).mp hc τ hτ) with hτA | hτσ
  · exact hτA
  · exfalso; have := τ.2.2; rw [hτσ, hcard] at this; omega

/-- The basis chain `Finsupp.single σ 1` does not lie in `ambientChains hAR p`. -/
theorem single_notMem_ambientChains_of_singleSimplexExtension {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) :
    Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2) ∉
      ambientChains hAR p := fun hmem ↦
  hExt.2.2.1 ((mem_ambientChains_iff hAR).mp hmem ⟨σ, hBR hExt.2.1, hcard⟩ (by simp))

/-- In degree `p`, adding a `p`-simplex `σ` enlarges `ambientChains` by `span {e_σ}`. -/
theorem ambientChains_eq_sup_span_of_singleSimplexExtension {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) :
    ambientChains hBR p = ambientChains hAR p ⊔ Submodule.span (ZMod 2)
      {Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2)} := by
  let σR : R.Simplex p := ⟨σ, hBR hExt.2.1, hcard⟩; let eσ : R.ZModTwoChain p := Finsupp.single σR 1
  refine le_antisymm (fun c hc ↦ ?_) (sup_le (ambientChains_mono hExt.1 hAR hBR p)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨Finsupp.single ⟨σ, hExt.2.1, hcard⟩ 1, by rw [zmodTwoChainMap_single]; rfl⟩)))
  let a : ZMod 2 := c σR
  have hc' : c - a • eσ ∈ ambientChains hAR p := (mem_ambientChains_iff hAR).mpr fun τ hτ ↦ by
    by_cases hτσ : τ = σR
    · subst hτσ; exact (hτ (by simp [a, eσ])).elim
    · have he0 : eσ τ = 0 := Finsupp.single_eq_of_ne' (fun h ↦ hτσ h.symm)
      rcases hExt.2.2.2 τ.1 ((mem_ambientChains_iff hBR).mp hc τ fun h0 ↦ hτ (by simp [h0, he0]))
        with hτA | hval
      · exact hτA
      · exact (hτσ (Subtype.ext hval)).elim
  rw [← sub_add_cancel c (a • eσ)]
  exact Submodule.add_mem_sup hc' (Submodule.smul_mem _ a (Submodule.subset_span rfl))

/-- Adding a `p`-simplex leaves ambient cycles unchanged in degrees `k ≠ p`. -/
theorem ambientCycles_eq_of_singleSimplexExtension_ne {p k : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) (hk : k ≠ p) : ambientCycles hBR k = ambientCycles hAR k := by
  rw [ambientCycles_eq_inf_ambientChains hBR k, ambientCycles_eq_inf_ambientChains hAR k,
    ambientChains_eq_of_singleSimplexExtension_ne hExt hAR hBR hcard hk]

/-- Adding a `p`-simplex leaves ambient boundaries unchanged in degrees `k` with `k + 1 ≠ p`. -/
theorem ambientBoundaries_eq_of_singleSimplexExtension_ne {p k : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) (hk : k + 1 ≠ p) :
    ambientBoundaries hBR k = ambientBoundaries hAR k := by
  rw [ambientBoundaries_eq_map_boundary hBR k, ambientBoundaries_eq_map_boundary hAR k,
    ambientChains_eq_of_singleSimplexExtension_ne hExt hAR hBR hcard hk]

/-- Adding a `(q + 1)`-simplex updates degree-`q` ambient boundaries by adjoining `∂_q e_σ`. -/
theorem ambientBoundaries_eq_sup_span_of_singleSimplexExtension {q : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = (q + 1) + 1) :
    ambientBoundaries hBR q = ambientBoundaries hAR q ⊔ Submodule.span (ZMod 2)
      {R.zmodTwoBoundary q
        (Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex (q + 1)) (1 : ZMod 2))} := by
  rw [ambientBoundaries_eq_map_boundary hBR q, ambientBoundaries_eq_map_boundary hAR q,
    ambientChains_eq_sup_span_of_singleSimplexExtension hExt hAR hBR hcard,
    Submodule.map_sup, Submodule.map_span, Set.image_singleton]

/-- `R`-independent positivity predicate: `σ ∈ B` is positive relative to `A ≤ B` if `σ` is a
`0`-simplex or (`σ.card = q + 2`) `∂_q e_σ` already lies in `ambientBoundaries hAB q`. -/
@[expose] def IsPositiveSimplex (A B : PreAbstractSimplicialComplex V) (σ : Finset V) : Prop :=
  ∃ (hAB : A ≤ B) (hσ : σ ∈ B) (p : ℕ) (hcard : σ.card = p + 1),
    ∀ (q : ℕ) (hp : p = q + 1),
      B.zmodTwoBoundary q (Finsupp.single ⟨σ, hσ, hp ▸ hcard⟩ 1) ∈ ambientBoundaries hAB q

/-- Every `0`-simplex (`σ.card = 1`) in `B` is positive relative to any `A ≤ B`. -/
theorem isPositiveSimplex_of_card_eq_one (hAB : A ≤ B) (hσ : σ ∈ B) (hcard : σ.card = 1) :
    IsPositiveSimplex A B σ :=
  ⟨hAB, hσ, 0, hcard, fun q hp ↦ (Nat.succ_ne_zero q hp.symm).elim⟩

/-- Ambient characterization of `IsPositiveSimplex A B σ` for a `(q + 1)`-simplex inside `R`. -/
theorem isPositiveSimplex_iff_ambientBoundaries {q : ℕ}
    (hAB : A ≤ B) (hσ : σ ∈ B) (hAR : A ≤ R) (hBR : B ≤ R) (hcard : σ.card = (q + 1) + 1) :
    IsPositiveSimplex A B σ ↔ R.zmodTwoBoundary q
      (Finsupp.single (⟨σ, hBR hσ, hcard⟩ : R.Simplex (q + 1)) (1 : ZMod 2)) ∈
      ambientBoundaries hAR q := by
  let σB : B.Simplex (q + 1) := ⟨σ, hσ, hcard⟩; let σR : R.Simplex (q + 1) := ⟨σ, hBR hσ, hcard⟩
  have hpush : zmodTwoChainMap hBR q (B.zmodTwoBoundary q (Finsupp.single σB 1)) =
      R.zmodTwoBoundary q (Finsupp.single σR 1) := by
    have hc :=
      LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap hBR q) (Finsupp.single σB 1)
    change R.zmodTwoBoundary q (zmodTwoChainMap hBR (q + 1) (Finsupp.single σB 1)) = _ at hc
    rw [zmodTwoChainMap_single] at hc; exact hc.symm
  have hmem_iff : B.zmodTwoBoundary q (Finsupp.single σB 1) ∈ ambientBoundaries hAB q ↔
      R.zmodTwoBoundary q (Finsupp.single σR 1) ∈ ambientBoundaries hAR q := by
    rw [← hpush]
    refine ⟨fun ⟨b, hb, hbx⟩ ↦ ⟨b, hb, ?_⟩, fun ⟨b, hb, hbx⟩ ↦ ⟨b, hb, ?_⟩⟩
    · rw [← hbx]; simpa [LinearMap.comp_apply] using
        (LinearMap.congr_fun (zmodTwoChainMap_comp hAB hBR q) b).symm
    · exact zmodTwoChainMap_injective hBR q (by
        simpa [LinearMap.comp_apply, hbx] using
          LinearMap.congr_fun (zmodTwoChainMap_comp hAB hBR q) b)
  rw [← hmem_iff]
  refine ⟨fun ⟨_, _, p', hcard', hp'⟩ ↦ hp' q (by omega),
    fun hmem ↦ ⟨hAB, hσ, q + 1, hcard, fun q' hq' ↦ ?_⟩⟩
  have hqq : q' = q := by omega
  subst hqq; exact hmem

/-- General cycle-generator jump lemma: any `c ∈ C_p(A)` such that `e_σ + c` is a cycle in `R`
gives a fresh cycle generator `z = e_σ + c` with `Z_p(B) = Z_p(A) ⊔ span {z}` and `z ∉ Z_p(A)`. -/
theorem ambientCycles_eq_sup_span_of_mem_cycles {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) {c : R.ZModTwoChain p} (hcA : c ∈ ambientChains hAR p)
    (hz : Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2) + c ∈
      cyclesSubmodule R p) :
    let z := Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2) + c
    z ∈ ambientCycles hBR p ∧ z ∉ ambientCycles hAR p ∧
      ambientCycles hBR p = ambientCycles hAR p ⊔ Submodule.span (ZMod 2) {z} := by
  let eσ : R.ZModTwoChain p := Finsupp.single ⟨σ, hBR hExt.2.1, hcard⟩ 1
  let z : R.ZModTwoChain p := eσ + c
  have heσB : eσ ∈ ambientChains hBR p := by
    rw [ambientChains_eq_sup_span_of_singleSimplexExtension hExt hAR hBR hcard]
    exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hzB : z ∈ ambientCycles hBR p := by
    rw [ambientCycles_eq_inf_ambientChains hBR p, Submodule.mem_inf]
    exact ⟨Submodule.add_mem _ heσB (ambientChains_mono hExt.1 hAR hBR p hcA), hz⟩
  have hzA : z ∉ ambientCycles hAR p := fun hmem ↦
    single_notMem_ambientChains_of_singleSimplexExtension hExt hAR hBR hcard <| by
      change eσ ∈ ambientChains hAR p; rw [← add_sub_cancel_right eσ c]
      exact Submodule.sub_mem _ (ambientCycles_le_ambientChains hAR p hmem) hcA
  refine ⟨hzB, hzA, le_antisymm (fun x hx ↦ ?_) (sup_le (ambientCycles_mono hExt.1 hAR hBR p)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzB)))⟩
  rw [ambientCycles_eq_inf_ambientChains hBR p, Submodule.mem_inf] at hx
  rcases hx with ⟨hxB, hxZ⟩
  rw [ambientChains_eq_sup_span_of_singleSimplexExtension hExt hAR hBR hcard,
    Submodule.mem_sup] at hxB
  rcases hxB with ⟨a, haA, _, hy, rfl⟩; rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
  have hdecomp : a + r • eσ = (a - r • c) + r • z := by simp only [z, smul_add]; abel
  have hrem : a - r • c ∈ ambientCycles hAR p := by
    rw [ambientCycles_eq_inf_ambientChains hAR p, Submodule.mem_inf]
    refine ⟨Submodule.sub_mem _ haA (Submodule.smul_mem _ r hcA), ?_⟩
    rw [show a - r • c = (a + r • eσ) - r • z by rw [hdecomp, add_sub_cancel_right]]
    exact Submodule.sub_mem _ hxZ (Submodule.smul_mem _ r hz)
  rw [hdecomp]
  exact Submodule.add_mem_sup hrem (Submodule.smul_mem _ r (Submodule.subset_span rfl))

private lemma add_self_eq_zero_zmodTwo {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, h2, zero_smul]

/-- Positive single-simplex step: ambient boundaries are unchanged in ALL degrees `k`. -/
theorem ambientBoundaries_eq_of_isPositiveSimplex {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) (hpos : IsPositiveSimplex A B σ) (k : ℕ) :
    ambientBoundaries hBR k = ambientBoundaries hAR k := by
  by_cases hk : k + 1 = p
  · subst hk; rw [ambientBoundaries_eq_sup_span_of_singleSimplexExtension hExt hAR hBR hcard]
    have hmem := (isPositiveSimplex_iff_ambientBoundaries hExt.1 hExt.2.1 hAR hBR hcard).mp hpos
    exact sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  · exact ambientBoundaries_eq_of_singleSimplexExtension_ne hExt hAR hBR hcard hk

/-- Positive single-simplex step: there exists `c ∈ ambientChains hAR p` such that `z = e_σ + c`
generates the degree-`p` cycle jump `Z_p(B) = Z_p(A) ⊔ span {z}` with `z ∉ Z_p(A)`. -/
theorem exists_cycle_generator_of_isPositiveSimplex {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) (hpos : IsPositiveSimplex A B σ) :
    ∃ c ∈ ambientChains hAR p,
      let z := Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2) + c
      z ∈ ambientCycles hBR p ∧ z ∉ ambientCycles hAR p ∧
        ambientCycles hBR p = ambientCycles hAR p ⊔ Submodule.span (ZMod 2) {z} := by
  cases p with
  | zero => exact ⟨0, Submodule.zero_mem _,
      ambientCycles_eq_sup_span_of_mem_cycles hExt hAR hBR hcard (Submodule.zero_mem _) trivial⟩
  | succ q =>
    have hmem := (isPositiveSimplex_iff_ambientBoundaries hExt.1 hExt.2.1 hAR hBR hcard).mp hpos
    rw [ambientBoundaries_eq_map_boundary hAR q, Submodule.mem_map] at hmem
    rcases hmem with ⟨c, hcA, hbc⟩
    refine ⟨c, hcA, ambientCycles_eq_sup_span_of_mem_cycles hExt hAR hBR hcard hcA ?_⟩
    rw [cyclesSubmodule_succ, LinearMap.mem_ker, map_add, hbc]; exact add_self_eq_zero_zmodTwo _

/-- Negative single-simplex step: every non-positive simplex has dimension `p = q + 1 ≥ 1`. -/
theorem exists_succ_of_not_isPositiveSimplex {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hcard : σ.card = p + 1)
    (hneg : ¬ IsPositiveSimplex A B σ) : ∃ q : ℕ, p = q + 1 := by
  cases p with
  | zero => exact (hneg (isPositiveSimplex_of_card_eq_one hExt.1 hExt.2.1 hcard)).elim
  | succ q => exact ⟨q, rfl⟩

/-- Negative single-simplex step: ambient cycles are unchanged in ALL degrees `k`. -/
theorem ambientCycles_eq_of_not_isPositiveSimplex {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = p + 1) (hneg : ¬ IsPositiveSimplex A B σ) (k : ℕ) :
    ambientCycles hBR k = ambientCycles hAR k := by
  by_cases hk : k = p
  · subst hk; obtain ⟨q, rfl⟩ := exists_succ_of_not_isPositiveSimplex hExt hcard hneg
    let eσ : R.ZModTwoChain (q + 1) := Finsupp.single ⟨σ, hBR hExt.2.1, hcard⟩ 1
    refine le_antisymm (fun x hx ↦ ?_) (ambientCycles_mono hExt.1 hAR hBR (q + 1))
    rw [ambientCycles_eq_inf_ambientChains hBR (q + 1), Submodule.mem_inf] at hx
    rcases hx with ⟨hxB, hxZ⟩
    rw [ambientChains_eq_sup_span_of_singleSimplexExtension hExt hAR hBR hcard,
      Submodule.mem_sup] at hxB
    rcases hxB with ⟨a, haA, _, hy, rfl⟩; rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    by_cases hr : r = 0
    · subst hr; rw [zero_smul, add_zero] at hxZ ⊢
      rw [ambientCycles_eq_inf_ambientChains hAR (q + 1), Submodule.mem_inf]; exact ⟨haA, hxZ⟩
    · exfalso; rw [cyclesSubmodule_succ, LinearMap.mem_ker, map_add, map_smul] at hxZ
      have hre : R.zmodTwoBoundary q eσ = R.zmodTwoBoundary q ((-r⁻¹) • a) := by
        rw [map_smul, neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hxZ,
          smul_smul, inv_mul_cancel₀ hr, one_smul]
      have hmem : R.zmodTwoBoundary q eσ ∈ ambientBoundaries hAR q := by
        rw [ambientBoundaries_eq_map_boundary hAR q]
        exact ⟨(-r⁻¹) • a, Submodule.smul_mem _ (-r⁻¹) haA, hre.symm⟩
      exact hneg ((isPositiveSimplex_iff_ambientBoundaries hExt.1 hExt.2.1 hAR hBR hcard).mpr hmem)
  · exact ambientCycles_eq_of_singleSimplexExtension_ne hExt hAR hBR hcard hk

/-- Negative single-simplex step in degree `q`: `∂_q e_σ ∉ B_q(A)` and
`B_q(B) = B_q(A) ⊔ span {∂_q e_σ}`. -/
theorem ambientBoundaries_jump_of_not_isPositiveSimplex {q : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hAR : A ≤ R) (hBR : B ≤ R)
    (hcard : σ.card = (q + 1) + 1) (hneg : ¬ IsPositiveSimplex A B σ) :
    R.zmodTwoBoundary q
        (Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex (q + 1)) (1 : ZMod 2)) ∉
        ambientBoundaries hAR q ∧
      ambientBoundaries hBR q = ambientBoundaries hAR q ⊔ Submodule.span (ZMod 2)
        {R.zmodTwoBoundary q
          (Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex (q + 1)) (1 : ZMod 2))} :=
  ⟨fun hmem ↦ hneg
      ((isPositiveSimplex_iff_ambientBoundaries hExt.1 hExt.2.1 hAR hBR hcard).mpr hmem),
    ambientBoundaries_eq_sup_span_of_singleSimplexExtension hExt hAR hBR hcard⟩

/-- Submodel positivity transfer along `A ≤ A'` for extensions adjoining the same simplex `σ`. -/
theorem isPositiveSimplex_mono_of_singleSimplexExtension
    (hExt : IsSingleSimplexExtension A B σ) (hExt' : IsSingleSimplexExtension A' B' σ)
    (hAA' : A ≤ A') (hpos : IsPositiveSimplex A B σ) : IsPositiveSimplex A' B' σ := by
  have hpos_card : 0 < σ.card := Finset.card_pos.mpr (B.isRelLowerSet_faces hExt.2.1).1
  obtain ⟨p, hcard⟩ : ∃ p : ℕ, σ.card = p + 1 := ⟨σ.card - 1, by omega⟩
  cases p with
  | zero => exact isPositiveSimplex_of_card_eq_one hExt'.1 hExt'.2.1 hcard
  | succ q =>
    have hBB' : B ≤ B' := fun τ hτ ↦
      (hExt.2.2.2 τ hτ).elim (fun hτA ↦ hExt'.1 (hAA' hτA)) (fun heq ↦ heq ▸ hExt'.2.1)
    have hAB' : A ≤ B' := hAA'.trans hExt'.1
    have hmem := (isPositiveSimplex_iff_ambientBoundaries hExt.1 hExt.2.1 hAB' hBB' hcard).mp hpos
    exact (isPositiveSimplex_iff_ambientBoundaries hExt'.1 hExt'.2.1
      hExt'.1 (le_refl B') hcard).mpr (ambientBoundaries_mono hAA' hAB' hExt'.1 q hmem)

/-- Submodel cycle-generator transfer along `A ≤ A'`. -/
theorem cycle_generator_transfer_of_submodel {p : ℕ}
    (hExt' : IsSingleSimplexExtension A' B' σ)
    (hAA' : A ≤ A') (hAR : A ≤ R) (hA'R : A' ≤ R) (hB'R : B' ≤ R)
    (hcard : σ.card = p + 1) {c : R.ZModTwoChain p} (hcA : c ∈ ambientChains hAR p)
    (hz : Finsupp.single (⟨σ, hB'R hExt'.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2) + c ∈
      cyclesSubmodule R p) :
    let z := Finsupp.single (⟨σ, hB'R hExt'.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2) + c
    z ∈ ambientCycles hB'R p ∧ z ∉ ambientCycles hA'R p ∧
      ambientCycles hB'R p = ambientCycles hA'R p ⊔ Submodule.span (ZMod 2) {z} :=
  ambientCycles_eq_sup_span_of_mem_cycles hExt' hA'R hB'R hcard
    (ambientChains_mono hAA' hAR hA'R p hcA) hz

/-- Combined submodel generator theorem: a single cycle `z = e_σ + c` (`c ∈ ambientChains hAR p`)
generates the degree-`p` cycle jump simultaneously in `(A, B)` and in `(A', B')`. -/
theorem exists_shared_cycle_generator_of_submodel {p : ℕ}
    (hExt : IsSingleSimplexExtension A B σ) (hExt' : IsSingleSimplexExtension A' B' σ)
    (hAA' : A ≤ A') (hAR : A ≤ R) (hBR : B ≤ R) (hA'R : A' ≤ R) (hB'R : B' ≤ R)
    (hcard : σ.card = p + 1) (hpos : IsPositiveSimplex A B σ) :
    ∃ c ∈ ambientChains hAR p,
      let z := Finsupp.single (⟨σ, hBR hExt.2.1, hcard⟩ : R.Simplex p) (1 : ZMod 2) + c
      (z ∈ ambientCycles hBR p ∧ z ∉ ambientCycles hAR p ∧
        ambientCycles hBR p = ambientCycles hAR p ⊔ Submodule.span (ZMod 2) {z}) ∧
      (z ∈ ambientCycles hB'R p ∧ z ∉ ambientCycles hA'R p ∧
        ambientCycles hB'R p = ambientCycles hA'R p ⊔ Submodule.span (ZMod 2) {z}) := by
  obtain ⟨c, hcA, hzB, hzA, hsupB⟩ :=
    exists_cycle_generator_of_isPositiveSimplex hExt hAR hBR hcard hpos
  exact ⟨c, hcA, ⟨hzB, hzA, hsupB⟩, cycle_generator_transfer_of_submodel hExt' hAA' hAR hA'R hB'R
    hcard hcA ((ambientCycles_eq_inf_ambientChains hBR p) ▸ hzB).2⟩

end SingleSimplexExtension

end Papers.arxiv_2012_13039
