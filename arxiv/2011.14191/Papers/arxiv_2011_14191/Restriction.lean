module

public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.UniformSpace.Equiv
public import Papers.arxiv_2011_14191.Basic

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic

/-!
# Restriction of Linear-Sofic Subshifts and Linear Cellular Automata

Formalization of Section 2.4 (coset factorization and restriction of linear-sofic subshifts and
linear cellular automata to a subgroup `H ≤ G`) and the restriction transfer lemmas for limit sets,
stability, nilpotency, topological mixing, SFT preservation, and finite-dimensionality.

## Main declarations

* `Papers.arxiv_2011_14191.cosetSet`, `cosetRep`, `cosetPiLinearEquiv`,
  `cosetPiUniformEquiv`, `cosetToSubgroupLinearEquiv`, `cosetToSubgroupUniformEquiv`,
  `configEquivCosetPiSubgroup`, `configUniformEquivCosetPiSubgroup`: coset partition of `G`
  relative to `H : Subgroup G`, normalized transversal (`cosetRep H (1 : G) = 1`), and linear
  uniform homeomorphisms decomposing `G → A` as `G ⧸ H → H → A`.
* `Papers.arxiv_2011_14191.restrictSubshift`, `cosetSubshift`,
  `mem_iff_forall_coset_of_hasLinearSoficMemorySet`, `linearSubshiftEquivPiRestrict`,
  `linearSubshiftUniformEquivPiRestrict`: restriction of a linear-sofic subshift `L` to a subgroup
  `H` containing a linear-sofic memory set, and its coset product decomposition.
* `Papers.arxiv_2011_14191.restrictAmbientCA`, `restrictCA`, `cosetCA`: restriction of
  cellular automata and linear CAs to `H` and to individual cosets, with conjugation under the
  coset product equivalences.
* `Papers.arxiv_2011_14191.isClosed_image_iff_restrictAmbientCA`: closed image property
  transfer between `(G, L, τ)` and `(H, L_H, τ_H)`.
* `Papers.arxiv_2011_14191.limitSetSubmodule`, `mem_limitSet_iff_forall_coset`,
  `limitSetEquivPiRestrictCA`, `limitSetUniformEquivPiRestrictCA`,
  `isNilpotentMap_iff_restrictCA`: limit set factorization, linear uniform homeomorphism
  `Ω(τ) ≃ Ω(τ_H)^{G ⧸ H}`, and nilpotency equivalence.
* `Papers.arxiv_2011_14191.isStable_iff_restrictCA`,
  `limitSet_eq_singleton_zero_iff_restrictCA`, `image_limitSet_eq_iff_restrictCA`,
  `isClosed_limitSet_iff_restrictCA`, `isPointwiseNilpotent_restrictCA_of_isPointwiseNilpotent`,
  `isTopologicallyMixing_restrictSubshift`, `isSFT_restrictSubshift_of_isSFT`,
  `finiteDimensional_limitSet_restrictCA_of_finiteDimensional`,
  `limitSet_eq_singleton_zero_of_infinite_index`: restriction transfer lemmas for limit-set
  properties and nilpotency characterizations.

## Source correspondence

* Ceccherini-Silberstein, Coornaert, Phung, *On linear shifts of finite type and their
  endomorphisms*, `arXiv:2011.14191`: Section 2.4 (Lemma 2.6), Section 2.5 (Lemma 2.7), and
  restriction steps for Corollary 1.6 and Corollary 1.10.
-/

namespace Papers.arxiv_2011_14191

@[expose] public section

/-! ### Coset partition, normalized transversal, and configuration decompositions -/

section CosetDecomposition
variable {K G A : Type*} [Group G]

/-- The coset `g H ⊆ G` corresponding to `c : G ⧸ H`. -/
def cosetSet (H : Subgroup G) (c : G ⧸ H) : Set G := {g : G | (g : G ⧸ H) = c}
theorem cosetSet_def (H : Subgroup G) (c : G ⧸ H) :
    cosetSet H c = {g : G | (g : G ⧸ H) = c} := rfl
@[simp, grind =] theorem mem_cosetSet {H : Subgroup G} {c : G ⧸ H} {g : G} :
    g ∈ cosetSet H c ↔ (g : G ⧸ H) = c := Iff.rfl

/-- Normalized coset representative for `c : G ⧸ H`, choosing `1` for the trivial coset `H`. -/
noncomputable def cosetRep (H : Subgroup G) (c : G ⧸ H) : G := by
  classical exact if c = ((1 : G) : G ⧸ H) then 1 else Quotient.out c
theorem cosetRep_def (H : Subgroup G) (c : G ⧸ H) :
    cosetRep H c = by classical exact if c = ((1 : G) : G ⧸ H) then 1 else Quotient.out c := rfl
@[simp, grind =] theorem cosetRep_one (H : Subgroup G) :
    cosetRep H ((1 : G) : G ⧸ H) = 1 := by classical simp [cosetRep]
@[simp, grind =] theorem coe_cosetRep (H : Subgroup G) (c : G ⧸ H) :
    ((cosetRep H c : G) : G ⧸ H) = c := by
  classical by_cases hc : c = ((1 : G) : G ⧸ H) <;> simp [cosetRep, hc]
theorem cosetRep_mul_mem_cosetSet (H : Subgroup G) (c : G ⧸ H) (h : H) :
    cosetRep H c * h.1 ∈ cosetSet H c := by
  rw [mem_cosetSet, QuotientGroup.mk_mul_of_mem _ h.2, coe_cosetRep]
theorem cosetRep_inv_mul_mem (H : Subgroup G) (g : G) :
    (cosetRep H (g : G ⧸ H))⁻¹ * g ∈ H := by rw [← QuotientGroup.eq, coe_cosetRep]
theorem cosetRep_inv_mul_mem_of_mem (H : Subgroup G) {c : G ⧸ H} {g : G}
    (hg : g ∈ cosetSet H c) : (cosetRep H c)⁻¹ * g ∈ H := by
  rw [← QuotientGroup.eq, coe_cosetRep]; exact hg.symm

/-- The unique element `h ∈ H` satisfying `g = cosetRep H (g : G ⧸ H) * h`. -/
noncomputable def cosetSubgroupPart (H : Subgroup G) (g : G) : H :=
  ⟨(cosetRep H (g : G ⧸ H))⁻¹ * g, cosetRep_inv_mul_mem H g⟩
theorem cosetSubgroupPart_def (H : Subgroup G) (g : G) :
    cosetSubgroupPart H g = ⟨(cosetRep H (g : G ⧸ H))⁻¹ * g, cosetRep_inv_mul_mem H g⟩ := rfl
@[simp, grind =] theorem cosetRep_mul_cosetSubgroupPart (H : Subgroup G) (g : G) :
    cosetRep H (g : G ⧸ H) * (cosetSubgroupPart H g).1 = g := by simp [cosetSubgroupPart]
@[simp, grind =] theorem cosetSubgroupPart_cosetRep_mul (H : Subgroup G) (c : G ⧸ H) (h : H) :
    cosetSubgroupPart H (cosetRep H c * h.1) = h := by
  apply Subtype.ext
  have hc : ((cosetRep H c * h.1 : G) : G ⧸ H) = c := by
    rw [QuotientGroup.mk_mul_of_mem (cosetRep H c) h.2, coe_cosetRep]
  simp [cosetSubgroupPart, hc]
private lemma cosetMk_eq_one_iff (H : Subgroup G) {g : G} :
    (g : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H := by rw [QuotientGroup.eq, mul_one, H.inv_mem_iff]
@[simp, grind =] theorem cosetSubgroupPart_coe (H : Subgroup G) (h : H) :
    cosetSubgroupPart H h.1 = h := by
  have hc : (h.1 : G ⧸ H) = ((1 : G) : G ⧸ H) := (cosetMk_eq_one_iff H).mpr h.2
  apply Subtype.ext; simp [cosetSubgroupPart, hc]

/-- Equivalence between `G → A` and `∀ c : G ⧸ H, cosetSet H c → A`. -/
def cosetPiEquiv (H : Subgroup G) : (G → A) ≃ (∀ c : G ⧸ H, cosetSet H c → A) where
  toFun x c g := x g.1; invFun y g := y (g : G ⧸ H) ⟨g, rfl⟩
  left_inv _ := rfl; right_inv y := by funext c ⟨g, hg⟩; cases hg; rfl
@[simp, grind =] theorem cosetPiEquiv_apply (H : Subgroup G) (x : G → A)
    (c : G ⧸ H) (g : cosetSet H c) : cosetPiEquiv H x c g = x g.1 := rfl
@[simp, grind =] theorem cosetPiEquiv_symm_apply (H : Subgroup G)
    (y : ∀ c : G ⧸ H, cosetSet H c → A) (g : G) :
    (cosetPiEquiv H).symm y g = y (g : G ⧸ H) ⟨g, rfl⟩ := rfl
/-- Uniform equivalence between `G → A` and `∀ c : G ⧸ H, cosetSet H c → A`. -/
def cosetPiUniformEquiv [UniformSpace A] (H : Subgroup G) :
    (G → A) ≃ᵤ (∀ c : G ⧸ H, cosetSet H c → A) where
  toEquiv := cosetPiEquiv H
  uniformContinuous_toFun := uniformContinuous_pi.mpr fun _ ↦
    uniformContinuous_pi.mpr fun g ↦ Pi.uniformContinuous_proj (fun _ : G ↦ A) g.1
  uniformContinuous_invFun := uniformContinuous_pi.mpr fun g ↦
    (Pi.uniformContinuous_proj (fun _ : cosetSet H (g : G ⧸ H) ↦ A) ⟨g, rfl⟩).comp
      (Pi.uniformContinuous_proj (fun c : G ⧸ H ↦ cosetSet H c → A) (g : G ⧸ H))
@[simp, grind =] theorem cosetPiUniformEquiv_apply [UniformSpace A] (H : Subgroup G) (x : G → A)
    (c : G ⧸ H) (g : cosetSet H c) : cosetPiUniformEquiv H x c g = x g.1 := rfl
@[simp, grind =] theorem cosetPiUniformEquiv_symm_apply [UniformSpace A] (H : Subgroup G)
    (y : ∀ c : G ⧸ H, cosetSet H c → A) (g : G) :
    (cosetPiUniformEquiv H).symm y g = y (g : G ⧸ H) ⟨g, rfl⟩ := rfl
/-- `K`-linear equivalence between `G → A` and `∀ c : G ⧸ H, cosetSet H c → A`. -/
def cosetPiLinearEquiv [Semiring K] [AddCommMonoid A] [Module K A] (H : Subgroup G) :
    (G → A) ≃ₗ[K] (∀ c : G ⧸ H, cosetSet H c → A) where
  toEquiv := cosetPiEquiv H; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem cosetPiLinearEquiv_apply [Semiring K] [AddCommMonoid A] [Module K A]
    (H : Subgroup G) (x : G → A) (c : G ⧸ H) (g : cosetSet H c) :
    cosetPiLinearEquiv (K := K) H x c g = x g.1 := rfl
@[simp, grind =] theorem cosetPiLinearEquiv_symm_apply [Semiring K] [AddCommMonoid A] [Module K A]
    (H : Subgroup G) (y : ∀ c : G ⧸ H, cosetSet H c → A) (g : G) :
    (cosetPiLinearEquiv (K := K) H).symm y g = y (g : G ⧸ H) ⟨g, rfl⟩ := rfl

/-- Equivalence `(cosetSet H c → A) ≃ (H → A)` induced by left translation by `cosetRep H c`. -/
noncomputable def cosetToSubgroupEquiv (H : Subgroup G) (c : G ⧸ H) :
    (cosetSet H c → A) ≃ (H → A) where
  toFun y h := y ⟨cosetRep H c * h.1, cosetRep_mul_mem_cosetSet H c h⟩
  invFun z g := z ⟨(cosetRep H c)⁻¹ * g.1, cosetRep_inv_mul_mem_of_mem H g.2⟩
  left_inv y := by funext ⟨g, _⟩; exact congr_arg y (Subtype.ext (mul_inv_cancel_left _ g))
  right_inv z := by funext h; exact congr_arg z (Subtype.ext (inv_mul_cancel_left _ h.1))
@[simp, grind =] theorem cosetToSubgroupEquiv_apply (H : Subgroup G) (c : G ⧸ H)
    (y : cosetSet H c → A) (h : H) :
    cosetToSubgroupEquiv H c y h = y ⟨cosetRep H c * h.1, cosetRep_mul_mem_cosetSet H c h⟩ := rfl
@[simp, grind =] theorem cosetToSubgroupEquiv_symm_apply (H : Subgroup G) (c : G ⧸ H)
    (z : H → A) (g : cosetSet H c) :
    (cosetToSubgroupEquiv H c).symm z g =
      z ⟨(cosetRep H c)⁻¹ * g.1, cosetRep_inv_mul_mem_of_mem H g.2⟩ := rfl
/-- Uniform equivalence `(cosetSet H c → A) ≃ᵤ (H → A)` induced by `cosetRep H c`. -/
noncomputable def cosetToSubgroupUniformEquiv [UniformSpace A] (H : Subgroup G) (c : G ⧸ H) :
    (cosetSet H c → A) ≃ᵤ (H → A) where
  toEquiv := cosetToSubgroupEquiv H c
  uniformContinuous_toFun := uniformContinuous_pi.mpr fun h ↦
    Pi.uniformContinuous_proj (fun _ : cosetSet H c ↦ A)
      ⟨cosetRep H c * h.1, cosetRep_mul_mem_cosetSet H c h⟩
  uniformContinuous_invFun := uniformContinuous_pi.mpr fun g ↦
    Pi.uniformContinuous_proj (fun _ : H ↦ A)
      ⟨(cosetRep H c)⁻¹ * g.1, cosetRep_inv_mul_mem_of_mem H g.2⟩
@[simp, grind =] theorem cosetToSubgroupUniformEquiv_apply [UniformSpace A] (H : Subgroup G)
    (c : G ⧸ H) (y : cosetSet H c → A) (h : H) :
    cosetToSubgroupUniformEquiv H c y h =
      y ⟨cosetRep H c * h.1, cosetRep_mul_mem_cosetSet H c h⟩ := rfl
@[simp, grind =] theorem cosetToSubgroupUniformEquiv_symm_apply [UniformSpace A] (H : Subgroup G)
    (c : G ⧸ H) (z : H → A) (g : cosetSet H c) :
    (cosetToSubgroupUniformEquiv H c).symm z g =
      z ⟨(cosetRep H c)⁻¹ * g.1, cosetRep_inv_mul_mem_of_mem H g.2⟩ := rfl
/-- `K`-linear equivalence `(cosetSet H c → A) ≃ₗ[K] (H → A)` induced by `cosetRep H c`. -/
noncomputable def cosetToSubgroupLinearEquiv [Semiring K] [AddCommMonoid A] [Module K A]
    (H : Subgroup G) (c : G ⧸ H) : (cosetSet H c → A) ≃ₗ[K] (H → A) where
  toEquiv := cosetToSubgroupEquiv H c; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem cosetToSubgroupLinearEquiv_apply [Semiring K] [AddCommMonoid A]
    [Module K A] (H : Subgroup G) (c : G ⧸ H) (y : cosetSet H c → A) (h : H) :
    cosetToSubgroupLinearEquiv (K := K) H c y h =
      y ⟨cosetRep H c * h.1, cosetRep_mul_mem_cosetSet H c h⟩ := rfl
@[simp, grind =] theorem cosetToSubgroupLinearEquiv_symm_apply [Semiring K] [AddCommMonoid A]
    [Module K A] (H : Subgroup G) (c : G ⧸ H) (z : H → A) (g : cosetSet H c) :
    (cosetToSubgroupLinearEquiv (K := K) H c).symm z g =
      z ⟨(cosetRep H c)⁻¹ * g.1, cosetRep_inv_mul_mem_of_mem H g.2⟩ := rfl

/-- Equivalence `(G → A) ≃ (G ⧸ H → H → A)` induced by the normalized transversal `cosetRep H`. -/
noncomputable def configEquivCosetPiSubgroupEquiv (H : Subgroup G) :
    (G → A) ≃ (G ⧸ H → H → A) where
  toFun x c h := x (cosetRep H c * h.1)
  invFun y g := y (g : G ⧸ H) (cosetSubgroupPart H g)
  left_inv x := by funext g; simp
  right_inv y := by
    funext c h; dsimp only
    have hc : ((cosetRep H c * h.1 : G) : G ⧸ H) = c := by
      rw [QuotientGroup.mk_mul_of_mem (cosetRep H c) h.2, coe_cosetRep]
    rw [cosetSubgroupPart_cosetRep_mul, hc]
@[simp, grind =] theorem configEquivCosetPiSubgroupEquiv_apply (H : Subgroup G) (x : G → A)
    (c : G ⧸ H) (h : H) :
    configEquivCosetPiSubgroupEquiv H x c h = x (cosetRep H c * h.1) := rfl
@[simp, grind =] theorem configEquivCosetPiSubgroupEquiv_symm_apply (H : Subgroup G)
    (y : G ⧸ H → H → A) (g : G) :
    (configEquivCosetPiSubgroupEquiv H).symm y g = y (g : G ⧸ H) (cosetSubgroupPart H g) := rfl
/-- `K`-linear equivalence `(G → A) ≃ₗ[K] (G ⧸ H → H → A)` induced by `cosetRep H`. -/
noncomputable def configEquivCosetPiSubgroup [Semiring K] [AddCommMonoid A] [Module K A]
    (H : Subgroup G) : (G → A) ≃ₗ[K] (G ⧸ H → H → A) where
  toEquiv := configEquivCosetPiSubgroupEquiv H; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem configEquivCosetPiSubgroup_apply [Semiring K] [AddCommMonoid A]
    [Module K A] (H : Subgroup G) (x : G → A) (c : G ⧸ H) (h : H) :
    configEquivCosetPiSubgroup (K := K) H x c h = x (cosetRep H c * h.1) := rfl
@[simp, grind =] theorem configEquivCosetPiSubgroup_symm_apply [Semiring K] [AddCommMonoid A]
    [Module K A] (H : Subgroup G) (y : G ⧸ H → H → A) (g : G) :
    (configEquivCosetPiSubgroup (K := K) H).symm y g =
      y (g : G ⧸ H) (cosetSubgroupPart H g) := rfl
/-- Uniform equivalence `(G → A) ≃ᵤ (G ⧸ H → H → A)` induced by `cosetRep H`. -/
noncomputable def configUniformEquivCosetPiSubgroup [UniformSpace A] (H : Subgroup G) :
    (G → A) ≃ᵤ (G ⧸ H → H → A) where
  toEquiv := configEquivCosetPiSubgroupEquiv H
  uniformContinuous_toFun := uniformContinuous_pi.mpr fun c ↦
    uniformContinuous_pi.mpr fun h ↦
      Pi.uniformContinuous_proj (fun _ : G ↦ A) (cosetRep H c * h.1)
  uniformContinuous_invFun := uniformContinuous_pi.mpr fun g ↦
    (Pi.uniformContinuous_proj (fun _ : H ↦ A) (cosetSubgroupPart H g)).comp
      (Pi.uniformContinuous_proj (fun _ : G ⧸ H ↦ H → A) (g : G ⧸ H))
@[simp, grind =] theorem configUniformEquivCosetPiSubgroup_apply [UniformSpace A]
    (H : Subgroup G) (x : G → A) (c : G ⧸ H) (h : H) :
    configUniformEquivCosetPiSubgroup H x c h = x (cosetRep H c * h.1) := rfl
@[simp, grind =] theorem configUniformEquivCosetPiSubgroup_symm_apply [UniformSpace A]
    (H : Subgroup G) (y : G ⧸ H → H → A) (g : G) :
    (configUniformEquivCosetPiSubgroup H).symm y g =
      y (g : G ⧸ H) (cosetSubgroupPart H g) := rfl
theorem configEquivCosetPiSubgroup_one [Semiring K] [AddCommMonoid A] [Module K A]
    (H : Subgroup G) (x : G → A) (h : H) :
    configEquivCosetPiSubgroup (K := K) H x ((1 : G) : G ⧸ H) h = x h.1 := by simp
end CosetDecomposition

/-! ### Coset factorization and restriction of linear-sofic subshifts -/

section SubshiftRestriction
universe uA
variable {K G : Type*} {A : Type uA} [Field K] [Group G]
  [AddCommGroup A] [Module K A] [UniformSpace A]
variable {L : LinearSubshift K G A} {M : Finset G} {H : Subgroup G}

private lemma mem_sftSet_cosetGlue {B : Type*} {D : Finset G} {P : Set (↥(D : Set G) → B)}
    (hDH : (D : Set G) ⊆ (H : Set G)) {f : G ⧸ H → G → B}
    (hf : ∀ c : G ⧸ H, f c ∈ sftSet (D : Set G) P) :
    (fun g : G ↦ f (g : G ⧸ H) g) ∈ sftSet (D : Set G) P := fun g ↦ by
  have heq : (D : Set G).domRestrict (shiftAct g⁻¹ (fun k : G ↦ f (k : G ⧸ H) k)) =
      (D : Set G).domRestrict (shiftAct g⁻¹ (f (g : G ⧸ H))) := by
    ext ⟨d, hd⟩; simp only [domRestrict_shiftAct_inv_apply]
    rw [QuotientGroup.mk_mul_of_mem g (hDH hd)]
  rw [heq]; exact hf (g : G ⧸ H) g

private lemma apply_cosetGlue_of_hasMemorySet {B C : Type*} {τ : (G → B) → (G → C)}
    (hM : HasMemorySet τ M) (hMH : (M : Set G) ⊆ (H : Set G)) (f : G ⧸ H → G → B) (g : G) :
    τ (fun k : G ↦ f (k : G ⧸ H) k) g = τ (f (g : G ⧸ H)) g := by
  rcases hM with ⟨μ, hμ⟩; rw [hμ, hμ]; congr 1
  ext ⟨m, hm⟩; rw [QuotientGroup.mk_mul_of_mem g (hMH hm)]

/-- Coset-gluing for a linear-sofic subshift `L` with memory set `M ⊆ H`: gluing a family of
configurations `f c ∈ L` across distinct cosets `c : G ⧸ H` yields a configuration in `L`. -/
theorem cosetGlue_mem_of_hasLinearSoficMemorySet (hL : HasLinearSoficMemorySet L M)
    (hMH : (M : Set G) ⊆ (H : Set G)) {f : G ⧸ H → G → A} (hf : ∀ c : G ⧸ H, f c ∈ L) :
    (fun g : G ↦ f (g : G ⧸ H) g) ∈ L := by
  rcases hL with ⟨B, _, _, _, _, L', τ, D, Mτ, P, hSFT, hMτ, hDM, hMτM, himg⟩
  have hpre : ∀ c : G ⧸ H, ∃ u ∈ (L' : Set (G → B)), τ u = f c := fun c ↦ by
    have hfc : f c ∈ (L : Set (G → A)) := hf c; rw [← himg] at hfc; exact hfc
  choose u hu_mem hu_eq using hpre
  have hglue_mem : (fun g : G ↦ u (g : G ⧸ H) g) ∈ (L' : Set (G → B)) := by
    rw [hSFT]
    exact mem_sftSet_cosetGlue ((Finset.coe_subset.mpr hDM).trans hMH) fun c ↦ hSFT ▸ hu_mem c
  have hτ_mem : τ (fun g : G ↦ u (g : G ⧸ H) g) ∈ L := by
    rw [← SetLike.mem_coe, ← himg]; exact ⟨fun g : G ↦ u (g : G ⧸ H) g, hglue_mem, rfl⟩
  have hτ_eq : τ (fun g : G ↦ u (g : G ⧸ H) g) = fun g : G ↦ f (g : G ⧸ H) g := funext fun g ↦ by
    rw [apply_cosetGlue_of_hasMemorySet ((hasLinearMemorySet_iff_hasMemorySet_and_linear
      (K := K)).mp hMτ).1 ((Finset.coe_subset.mpr hMτM).trans hMH) u g, hu_eq]
  exact hτ_eq ▸ hτ_mem

/-- Extending a configuration `x ∈ L` by zero outside `H` remains in `L` when `H` contains a
linear-sofic memory set for `L`. -/
theorem extendZero_mem_of_hasLinearSoficMemorySet (hL : HasLinearSoficMemorySet L M)
    (hMH : (M : Set G) ⊆ (H : Set G)) {x : G → A} (hx : x ∈ L) :
    (fun g : G ↦ by classical exact if g ∈ H then x g else 0) ∈ L := by
  classical
  let f : G ⧸ H → G → A := fun c ↦ if c = ((1 : G) : G ⧸ H) then x else 0
  have hf : ∀ c : G ⧸ H, f c ∈ L := fun c ↦ by
    by_cases hc : c = ((1 : G) : G ⧸ H) <;> simp [f, hc, hx, zero_mem]
  convert cosetGlue_mem_of_hasLinearSoficMemorySet hL hMH hf using 1
  funext g; by_cases hg : g ∈ H
  · simp [f, hg, (cosetMk_eq_one_iff H).mpr hg]
  · have hq : (g : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := fun h ↦ hg ((cosetMk_eq_one_iff H).mp h)
    simp [f, hg, hq]

/-- The image of a linear-sofic subshift `L` under restriction to `H` is closed in `H → A`
whenever `H` contains a linear-sofic memory set for `L`. -/
theorem isClosed_domRestrict_of_hasLinearSoficMemorySet (hL : HasLinearSoficMemorySet L M)
    (hMH : (M : Set G) ⊆ (H : Set G)) :
    IsClosed ((H : Set G).domRestrict '' (L : Set (G → A))) := by
  classical
  let ext0 : (H → A) → (G → A) := fun y g ↦ if hg : g ∈ H then y ⟨g, hg⟩ else 0
  have hext0_cont : Continuous ext0 := continuous_pi fun g ↦ by
    by_cases hg : g ∈ H
    · simpa only [ext0, hg, ↓reduceDIte] using continuous_apply (⟨g, hg⟩ : H)
    · simpa only [ext0, hg, ↓reduceDIte] using continuous_const
  have heq : (H : Set G).domRestrict '' (L : Set (G → A)) = ext0 ⁻¹' (L : Set (G → A)) := by
    ext y; refine ⟨fun ⟨x, hx, hxEq⟩ ↦ ?_, fun hy ↦ ⟨ext0 y, hy, by
      ext ⟨h, hh⟩; have hh' : h ∈ H := hh; simp [ext0, hh']⟩⟩
    subst hxEq; change ext0 ((H : Set G).domRestrict x) ∈ L
    have hsub : ext0 ((H : Set G).domRestrict x) = fun g : G ↦ if g ∈ H then x g else 0 :=
      funext fun g ↦ by by_cases hg : g ∈ H <;> simp [ext0, hg]
    rw [hsub]; exact extendZero_mem_of_hasLinearSoficMemorySet hL hMH hx
  rw [heq]; exact L.isClosed.preimage hext0_cont

/-- The restricted linear subshift `L_H ⊆ A^H` associated with a linear-sofic subshift `L ⊆ A^G`
and a subgroup `H ≤ G` containing a linear-sofic memory set `M` of `L`. -/
def restrictSubshift (L : LinearSubshift K G A) {M : Finset G} (H : Subgroup G)
    (hL : HasLinearSoficMemorySet L M) (hMH : (M : Set G) ⊆ (H : Set G)) :
    LinearSubshift K H A where
  carrier := (H : Set G).domRestrict '' (L : Set (G → A))
  add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, L.add_mem hx hy, rfl⟩
  zero_mem' := ⟨0, L.zero_mem, rfl⟩
  smul_mem' := by rintro c _ ⟨x, hx, rfl⟩; exact ⟨c • x, L.smul_mem c hx, rfl⟩
  isClosed' := isClosed_domRestrict_of_hasLinearSoficMemorySet hL hMH
  shift_mem' := by
    rintro h _ ⟨x, hx, rfl⟩
    exact ⟨shiftAct h.1 x, L.shift_mem h.1 hx, by ext k; simp [Set.domRestrict_apply]⟩
theorem restrictSubshift_carrier (L : LinearSubshift K G A) {M : Finset G} (H : Subgroup G)
    (hL : HasLinearSoficMemorySet L M) (hMH : (M : Set G) ⊆ (H : Set G)) :
    (restrictSubshift L H hL hMH : Set (H → A)) = (H : Set G).domRestrict '' (L : Set (G → A)) :=
  rfl
@[simp, grind =] theorem mem_restrictSubshift {hL : HasLinearSoficMemorySet L M}
    {hMH : (M : Set G) ⊆ (H : Set G)} {y : H → A} :
    y ∈ restrictSubshift L H hL hMH ↔ ∃ x ∈ L, (H : Set G).domRestrict x = y := Iff.rfl

/-- The coset projection subspace `L_c = {x|_c : x ∈ L} ⊆ A^c` for a coset `c : G ⧸ H`. -/
def cosetSubshift (L : LinearSubshift K G A) (H : Subgroup G) (c : G ⧸ H) :
    Submodule K (cosetSet H c → A) := L.patternSubmodule (cosetSet H c)
theorem cosetSubshift_def (L : LinearSubshift K G A) (H : Subgroup G) (c : G ⧸ H) :
    cosetSubshift L H c = L.patternSubmodule (cosetSet H c) := rfl
@[simp, grind =] theorem mem_cosetSubshift {c : G ⧸ H} {y : cosetSet H c → A} :
    y ∈ cosetSubshift L H c ↔ ∃ x ∈ L, (cosetSet H c).domRestrict x = y := Iff.rfl

/-- Translation by `cosetRep H c` identifies `L_c` with `L_H`. -/
theorem mem_cosetSubshift_iff_cosetToSubgroup (hL : HasLinearSoficMemorySet L M)
    (hMH : (M : Set G) ⊆ (H : Set G)) (c : G ⧸ H) (y : cosetSet H c → A) :
    y ∈ cosetSubshift L H c ↔ cosetToSubgroupEquiv H c y ∈ restrictSubshift L H hL hMH := by
  refine ⟨fun ⟨x, hx, hxEq⟩ ↦ ⟨shiftAct (cosetRep H c)⁻¹ x, L.shift_mem _ hx, by
    subst hxEq; ext h; simp [Set.domRestrict_apply]⟩, fun ⟨x, hx, hxEq⟩ ↦
    ⟨shiftAct (cosetRep H c) x, L.shift_mem _ hx, ?_⟩⟩
  ext ⟨g, hg⟩
  have hval := congr_fun hxEq ⟨(cosetRep H c)⁻¹ * g, cosetRep_inv_mul_mem_of_mem H hg⟩
  simp only [Set.domRestrict_apply, cosetToSubgroupEquiv_apply, mul_inv_cancel_left] at hval
  simpa [Set.domRestrict_apply] using hval

/-- Fundamental coset factorization of a linear-sofic subshift `L` with memory set `M ⊆ H`:
`x ∈ L` iff every coset restriction `h ↦ x (cosetRep H c * h)` belongs to `L_H`. -/
theorem mem_iff_forall_coset_of_hasLinearSoficMemorySet (hL : HasLinearSoficMemorySet L M)
    (hMH : (M : Set G) ⊆ (H : Set G)) {x : G → A} :
    x ∈ L ↔ ∀ c : G ⧸ H, (fun h : H ↦ x (cosetRep H c * h.1)) ∈ restrictSubshift L H hL hMH := by
  refine ⟨fun hx c ↦ ⟨shiftAct (cosetRep H c)⁻¹ x, L.shift_mem _ hx, by
    ext h; simp [Set.domRestrict_apply]⟩, fun hall ↦ ?_⟩
  have hcos : ∀ c : G ⧸ H, ∃ z ∈ L, ∀ h : H, z (cosetRep H c * h.1) = x (cosetRep H c * h.1) := by
    intro c; rcases hall c with ⟨w, hw, hwEq⟩
    exact ⟨shiftAct (cosetRep H c) w, L.shift_mem _ hw, fun h ↦ by
      simpa [Set.domRestrict_apply] using congr_fun hwEq h⟩
  choose f hf_mem hf_eq using hcos
  have heq : (fun g : G ↦ f (g : G ⧸ H) g) = x := funext fun g ↦ by
    simpa only [cosetRep_mul_cosetSubgroupPart] using hf_eq (g : G ⧸ H) (cosetSubgroupPart H g)
  exact heq ▸ cosetGlue_mem_of_hasLinearSoficMemorySet hL hMH hf_mem

/-- Coset-set form of the factorization: `x ∈ L` iff `x|_c ∈ L_c` for every `c : G ⧸ H`. -/
theorem mem_iff_forall_cosetSubshift (hL : HasLinearSoficMemorySet L M)
    (hMH : (M : Set G) ⊆ (H : Set G)) {x : G → A} :
    x ∈ L ↔ ∀ c : G ⧸ H, (cosetSet H c).domRestrict x ∈ cosetSubshift L H c := by
  rw [mem_iff_forall_coset_of_hasLinearSoficMemorySet hL hMH]
  exact forall_congr' fun c ↦ by rw [mem_cosetSubshift_iff_cosetToSubgroup hL hMH c]; rfl

/-- `K`-linear equivalence `L ≃ₗ[K] (G ⧸ H → L_H)` for a linear-sofic subshift with memory set
`M ⊆ H`. -/
noncomputable def linearSubshiftEquivPiRestrict (L : LinearSubshift K G A) {M : Finset G}
    (H : Subgroup G) (hL : HasLinearSoficMemorySet L M) (hMH : (M : Set G) ⊆ (H : Set G)) :
    L ≃ₗ[K] (G ⧸ H → restrictSubshift L H hL hMH) where
  toFun x c := ⟨fun h ↦ x.1 (cosetRep H c * h.1),
    (mem_iff_forall_coset_of_hasLinearSoficMemorySet hL hMH).mp x.2 c⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun y := ⟨(configEquivCosetPiSubgroup (K := K) H).symm (fun c ↦ (y c).1), by
    rw [mem_iff_forall_coset_of_hasLinearSoficMemorySet hL hMH]; intro c
    have heq : (fun h : H ↦ (configEquivCosetPiSubgroup (K := K) H).symm
        (fun c' ↦ (y c').1) (cosetRep H c * h.1)) = (y c).1 := funext fun h ↦ by
      simpa only [configEquivCosetPiSubgroup_apply] using congr_fun
        (congr_fun ((configEquivCosetPiSubgroup (K := K) H).apply_symm_apply fun c' ↦ (y c').1) c) h
    exact heq ▸ (y c).2⟩
  left_inv x := Subtype.ext (funext fun g ↦ by simp)
  right_inv y := funext fun c ↦ Subtype.ext (funext fun h ↦ by
    simpa only [configEquivCosetPiSubgroup_apply] using congr_fun
      (congr_fun ((configEquivCosetPiSubgroup (K := K) H).apply_symm_apply fun c' ↦ (y c').1) c) h)
@[simp, grind =] theorem linearSubshiftEquivPiRestrict_apply {hL : HasLinearSoficMemorySet L M}
    {hMH : (M : Set G) ⊆ (H : Set G)} (x : L) (c : G ⧸ H) (h : H) :
    (linearSubshiftEquivPiRestrict L H hL hMH x c).1 h = x.1 (cosetRep H c * h.1) := rfl
@[simp, grind =] theorem linearSubshiftEquivPiRestrict_symm_apply {hL : HasLinearSoficMemorySet L M}
    {hMH : (M : Set G) ⊆ (H : Set G)} (y : G ⧸ H → restrictSubshift L H hL hMH) (g : G) :
    ((linearSubshiftEquivPiRestrict L H hL hMH).symm y).1 g =
      (y (g : G ⧸ H)).1 (cosetSubgroupPart H g) := rfl

/-- Uniform equivalence `L ≃ᵤ (G ⧸ H → L_H)` for a linear-sofic subshift with memory set `M ⊆ H`.
-/
noncomputable def linearSubshiftUniformEquivPiRestrict (L : LinearSubshift K G A) {M : Finset G}
    (H : Subgroup G) (hL : HasLinearSoficMemorySet L M) (hMH : (M : Set G) ⊆ (H : Set G)) :
    L ≃ᵤ (G ⧸ H → restrictSubshift L H hL hMH) where
  toEquiv := (linearSubshiftEquivPiRestrict L H hL hMH).toEquiv
  uniformContinuous_toFun := uniformContinuous_pi.mpr fun c ↦
    (uniformContinuous_pi.mpr fun h : H ↦
      (Pi.uniformContinuous_proj (fun _ : G ↦ A) (cosetRep H c * h.1)).comp
        uniformContinuous_subtype_val).subtype_mk _
  uniformContinuous_invFun := (uniformContinuous_pi.mpr fun g : G ↦
    (Pi.uniformContinuous_proj (fun _ : H ↦ A) (cosetSubgroupPart H g)).comp
      (uniformContinuous_subtype_val.comp
        (Pi.uniformContinuous_proj (fun _ : G ⧸ H ↦ restrictSubshift L H hL hMH)
          (g : G ⧸ H)))).subtype_mk _
@[simp, grind =] theorem linearSubshiftUniformEquivPiRestrict_apply
    {hL : HasLinearSoficMemorySet L M} {hMH : (M : Set G) ⊆ (H : Set G)}
    (x : L) (c : G ⧸ H) (h : H) :
    (linearSubshiftUniformEquivPiRestrict L H hL hMH x c).1 h = x.1 (cosetRep H c * h.1) := rfl
@[simp, grind =] theorem linearSubshiftUniformEquivPiRestrict_symm_apply
    {hL : HasLinearSoficMemorySet L M} {hMH : (M : Set G) ⊆ (H : Set G)}
    (y : G ⧸ H → restrictSubshift L H hL hMH) (g : G) :
    ((linearSubshiftUniformEquivPiRestrict L H hL hMH).symm y).1 g =
      (y (g : G ⧸ H)).1 (cosetSubgroupPart H g) := rfl

/-- Linear equivalence `φ_c : L_c ≃ₗ[K] L_H` induced by `cosetRep H c`. -/
noncomputable def cosetSubshiftLinearEquiv (L : LinearSubshift K G A) {M : Finset G}
    (H : Subgroup G) (hL : HasLinearSoficMemorySet L M) (hMH : (M : Set G) ⊆ (H : Set G))
    (c : G ⧸ H) : cosetSubshift L H c ≃ₗ[K] restrictSubshift L H hL hMH where
  toFun y := ⟨cosetToSubgroupEquiv H c y.1,
    (mem_cosetSubshift_iff_cosetToSubgroup hL hMH c y.1).mp y.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun z := ⟨(cosetToSubgroupEquiv H c).symm z.1, by
    rw [mem_cosetSubshift_iff_cosetToSubgroup hL hMH c]
    simpa only [Equiv.apply_symm_apply] using z.2⟩
  left_inv y := Subtype.ext ((cosetToSubgroupEquiv H c).symm_apply_apply y.1)
  right_inv z := Subtype.ext ((cosetToSubgroupEquiv H c).apply_symm_apply z.1)
@[simp, grind =] theorem cosetSubshiftLinearEquiv_apply {hL : HasLinearSoficMemorySet L M}
    {hMH : (M : Set G) ⊆ (H : Set G)} (c : G ⧸ H) (y : cosetSubshift L H c) (h : H) :
    (cosetSubshiftLinearEquiv L H hL hMH c y).1 h =
      y.1 ⟨cosetRep H c * h.1, cosetRep_mul_mem_cosetSet H c h⟩ := rfl
end SubshiftRestriction

/-! ### Restriction of ambient cellular automata and Lemma 2.6 -/

section AmbientCARestriction
variable {K G B A : Type*} [Group G] {τ : (G → B) → (G → A)} {M : Finset G} {H : Subgroup G}

/-- Lift a finite subset `M ⊆ G` contained in `H` to a finite subset of `H`. -/
def finsetPreimageSubgroup (H : Subgroup G) (M : Finset G) (hMH : (M : Set G) ⊆ (H : Set G)) :
    Finset H :=
  M.attach.map ⟨fun m : {g // g ∈ M} ↦ (⟨m.1, hMH m.2⟩ : H),
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H → G) h)⟩
@[simp, grind =] theorem mem_finsetPreimageSubgroup {hMH : (M : Set G) ⊆ (H : Set G)} {h : H} :
    h ∈ finsetPreimageSubgroup H M hMH ↔ h.1 ∈ M := by
  simp only [finsetPreimageSubgroup, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, ha, hEq⟩ ↦ (congrArg Subtype.val hEq) ▸ ha, fun hh ↦ ⟨h.1, hh, Subtype.ext rfl⟩⟩

/-- Restriction `τ_H : (H → B) → (H → A)` of an ambient CA `τ : (G → B) → (G → A)` with memory
set `M ⊆ H`. -/
noncomputable def restrictAmbientCA (hM : HasMemorySet τ M) (hMH : (M : Set G) ⊆ (H : Set G))
    (y : H → B) (h : H) : A :=
  hM.choose (fun m ↦ y ⟨h.1 * m.1, H.mul_mem h.2 (hMH m.2)⟩)

theorem restrictAmbientCA_eq_apply (hM : HasMemorySet τ M) (hMH : (M : Set G) ⊆ (H : Set G))
    (x : G → B) (h : H) :
    restrictAmbientCA hM hMH ((H : Set G).domRestrict x) h = τ x h.1 := by
  simpa only [restrictAmbientCA, Set.domRestrict_apply] using (hM.choose_spec x h.1).symm

/-- Coset-by-coset formula for `restrictAmbientCA`. -/
theorem restrictAmbientCA_coset_apply (hM : HasMemorySet τ M) (hMH : (M : Set G) ⊆ (H : Set G))
    (x : G → B) (c : G ⧸ H) (h : H) :
    restrictAmbientCA hM hMH (fun k : H ↦ x (cosetRep H c * k.1)) h =
      τ x (cosetRep H c * h.1) := by
  have hshift : (H : Set G).domRestrict (shiftAct (cosetRep H c)⁻¹ x) =
      fun k : H ↦ x (cosetRep H c * k.1) := by ext k; simp [Set.domRestrict_apply]
  rw [← hshift, restrictAmbientCA_eq_apply]
  have hca : IsCellularAutomaton τ := ⟨M, hM⟩
  simpa [shiftAct_apply] using congr_fun (hca.shift_equivariant (cosetRep H c)⁻¹ x) h.1

/-- `configEquivCosetPiSubgroupEquiv H` conjugates `τ` to the coordinatewise action of
`restrictAmbientCA hM hMH`. -/
theorem configEquivCosetPiSubgroupEquiv_apply_ca (hM : HasMemorySet τ M)
    (hMH : (M : Set G) ⊆ (H : Set G)) (x : G → B) :
    configEquivCosetPiSubgroupEquiv H (τ x) =
      fun c ↦ restrictAmbientCA hM hMH (configEquivCosetPiSubgroupEquiv H x c) := by
  funext c h; exact (restrictAmbientCA_coset_apply hM hMH x c h).symm

/-- `restrictAmbientCA` has memory set `finsetPreimageSubgroup H M hMH`. -/
theorem hasMemorySet_restrictAmbientCA (hM : HasMemorySet τ M) (hMH : (M : Set G) ⊆ (H : Set G)) :
    HasMemorySet (restrictAmbientCA hM hMH) (finsetPreimageSubgroup H M hMH) :=
  ⟨fun p ↦ hM.choose (fun m ↦ p ⟨⟨m.1, hMH m.2⟩, mem_finsetPreimageSubgroup.mpr m.2⟩),
    fun _ _ ↦ rfl⟩

/-- `restrictAmbientCA` is a cellular automaton on `H`. -/
theorem isCellularAutomaton_restrictAmbientCA (hM : HasMemorySet τ M)
    (hMH : (M : Set G) ⊆ (H : Set G)) : IsCellularAutomaton (restrictAmbientCA hM hMH) :=
  ⟨finsetPreimageSubgroup H M hMH, hasMemorySet_restrictAmbientCA hM hMH⟩

/-- If `τ` is a linear CA with memory set `M ⊆ H`, then `restrictAmbientCA` has linear memory set
`finsetPreimageSubgroup H M hMH`. -/
theorem hasLinearMemorySet_restrictAmbientCA [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup A] [Module K A] (hM : HasLinearMemorySet K τ M)
    (hMH : (M : Set G) ⊆ (H : Set G)) :
    HasLinearMemorySet K (restrictAmbientCA
      ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hM).1 hMH)
      (finsetPreimageSubgroup H M hMH) := by
  classical
  have hlin := (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hM
  let ext0 : (H → B) → (G → B) := fun y g ↦ if hg : g ∈ H then y ⟨g, hg⟩ else 0
  have hext : ∀ y : H → B, (H : Set G).domRestrict (ext0 y) = y := fun y ↦ by
    ext ⟨h, hh⟩; have hh' : h ∈ H := hh; simp [ext0, hh']
  refine (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mpr
    ⟨hasMemorySet_restrictAmbientCA hlin.1 hMH, fun y₁ y₂ ↦ funext fun h ↦ ?_,
      fun c y ↦ funext fun h ↦ ?_⟩
  · have hsum : (H : Set G).domRestrict (ext0 y₁ + ext0 y₂) = y₁ + y₂ := by
      ext ⟨k, hk⟩; have hk' : k ∈ H := hk; simp [ext0, hk']
    rw [← hsum, restrictAmbientCA_eq_apply, hlin.2.1, Pi.add_apply, Pi.add_apply,
      ← restrictAmbientCA_eq_apply hlin.1 hMH (ext0 y₁) h,
      ← restrictAmbientCA_eq_apply hlin.1 hMH (ext0 y₂) h, hext, hext]
  · have hsm : (H : Set G).domRestrict (c • ext0 y) = c • y := by
      ext ⟨k, hk⟩; have hk' : k ∈ H := hk; simp [ext0, hk']
    rw [← hsm, restrictAmbientCA_eq_apply, hlin.2.2, Pi.smul_apply, Pi.smul_apply,
      ← restrictAmbientCA_eq_apply hlin.1 hMH (ext0 y) h, hext]

/-- If `τ` is a linear CA with memory set `M ⊆ H`, then `restrictAmbientCA` is a linear CA on `H`.
-/
theorem isLinearCA_restrictAmbientCA [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup A] [Module K A] (hM : HasLinearMemorySet K τ M)
    (hMH : (M : Set G) ⊆ (H : Set G)) :
    IsLinearCA K (restrictAmbientCA
      ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hM).1 hMH) :=
  ⟨finsetPreimageSubgroup H M hMH, hasLinearMemorySet_restrictAmbientCA hM hMH⟩
end AmbientCARestriction

section ClosedImageTransfer
universe uB
variable {K G : Type*} {B : Type uB} {A : Type*} [Field K] [Group G]
  [AddCommGroup B] [Module K B] [UniformSpace B]
variable {L : LinearSubshift K G B} {ML Mτ : Finset G} {H : Subgroup G} {τ : (G → B) → (G → A)}

/-- Characterization of `τ '' L` in coset coordinates: `z ∈ τ '' L` iff each coset component of
`z` lies in `τ_H '' L_H`. -/
theorem image_mem_iff_forall_coset (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hMτ : HasMemorySet τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) {z : G → A} :
    z ∈ τ '' (L : Set (G → B)) ↔
      ∀ c : G ⧸ H, (fun h : H ↦ z (cosetRep H c * h.1)) ∈
        restrictAmbientCA hMτ hMτH '' (restrictSubshift L H hL hMLH : Set (H → B)) := by
  refine ⟨fun ⟨x, hx, hxEq⟩ c ↦ ⟨fun h : H ↦ x (cosetRep H c * h.1),
    (mem_iff_forall_coset_of_hasLinearSoficMemorySet hL hMLH).mp hx c,
    funext fun h ↦ hxEq ▸ restrictAmbientCA_coset_apply hMτ hMτH x c h⟩, fun hall ↦ ?_⟩
  choose y hy_mem hy_eq using hall
  let x : G → B := (configEquivCosetPiSubgroupEquiv H).symm y
  have hxL : x ∈ L := by
    rw [mem_iff_forall_coset_of_hasLinearSoficMemorySet hL hMLH]; intro c
    have hcoord : (fun h : H ↦ x (cosetRep H c * h.1)) = y c := funext fun h ↦
      congr_fun (congr_fun ((configEquivCosetPiSubgroupEquiv H).apply_symm_apply y) c) h
    exact hcoord ▸ hy_mem c
  refine ⟨x, hxL, (configEquivCosetPiSubgroupEquiv H).injective ?_⟩
  funext c h
  have hcoord : configEquivCosetPiSubgroupEquiv H x c = y c :=
    congr_fun ((configEquivCosetPiSubgroupEquiv H).apply_symm_apply y) c
  rw [configEquivCosetPiSubgroupEquiv_apply_ca hMτ hMτH]; dsimp only
  rw [hcoord, hy_eq c]; rfl

/-- Closed image property transfer: for a linear-sofic subshift `L ⊆ B^G`, an ambient cellular
automaton `τ : B^G → A^G`, and a subgroup `H ≤ G` containing memory sets for both `L` and `τ`,
`τ(L)` is closed in `A^G` if and only if `τ_H(L_H)` is closed in `A^H`. -/
theorem isClosed_image_iff_restrictAmbientCA [UniformSpace A] (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hMτ : HasMemorySet τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    IsClosed (τ '' (L : Set (G → B))) ↔
      IsClosed (restrictAmbientCA hMτ hMτH '' (restrictSubshift L H hL hMLH : Set (H → B))) := by
  let S : Set (H → A) :=
    restrictAmbientCA hMτ hMτH '' (restrictSubshift L H hL hMLH : Set (H → B))
  let e := (configUniformEquivCosetPiSubgroup (A := A) H).toHomeomorph
  have hpre : τ '' (L : Set (G → B)) = e ⁻¹' (Set.univ.pi fun _ : G ⧸ H ↦ S) := by
    ext z; simp only [Set.mem_preimage, Set.mem_univ_pi, e, UniformEquiv.toHomeomorph_apply, S]
    exact image_mem_iff_forall_coset hL hMLH hMτ hMτH
  refine ⟨fun hcl ↦ ?_, fun hScl ↦ hpre ▸ (isClosed_set_pi fun _ _ ↦ hScl).preimage e.continuous⟩
  let incl : (H → A) → (G ⧸ H → H → A) := fun y _ ↦ y
  have hS : S = (e.symm ∘ incl) ⁻¹' (τ '' (L : Set (G → B))) := by
    ext y; simp only [Set.mem_preimage, Function.comp_apply, hpre, Homeomorph.apply_symm_apply,
      Set.mem_univ_pi, incl]
    exact ⟨fun hy _ ↦ hy, fun h ↦ h ((1 : G) : G ⧸ H)⟩
  rw [show restrictAmbientCA hMτ hMτH '' (restrictSubshift L H hL hMLH : Set (H → B)) = S from rfl,
    hS]
  exact hcl.preimage (e.symm.continuous.comp (continuous_pi fun _ ↦ continuous_id))
end ClosedImageTransfer

/-! ### Restriction of linear CAs on linear-sofic subshifts and limit set factorization -/

section RestrictedLinearCA
universe uA
variable {K G : Type*} {A : Type uA} [Field K] [Group G]
  [AddCommGroup A] [Module K A] [UniformSpace A]

/-- A restricted linear CA `τ : L₁ → L₂` has memory set `M` if it extends to an ambient linear CA
with linear memory set `M`. -/
def HasLinearCAMemorySetOn (L₁ L₂ : LinearSubshift K G A) (τ : L₁ → L₂) (M : Finset G) : Prop :=
  ∃ τ' : (G → A) → (G → A), HasLinearMemorySet K τ' M ∧ ∀ x : L₁, (τ x : G → A) = τ' x.1
theorem hasLinearCAMemorySetOn_def (L₁ L₂ : LinearSubshift K G A) (τ : L₁ → L₂) (M : Finset G) :
    HasLinearCAMemorySetOn L₁ L₂ τ M ↔
      ∃ τ' : (G → A) → (G → A), HasLinearMemorySet K τ' M ∧ ∀ x : L₁, (τ x : G → A) = τ' x.1 :=
  Iff.rfl
theorem isLinearCAOn_iff_exists_hasLinearCAMemorySetOn {L₁ L₂ : LinearSubshift K G A}
    {τ : L₁ → L₂} :
    IsLinearCAOn L₁ L₂ τ ↔ ∃ M : Finset G, HasLinearCAMemorySetOn L₁ L₂ τ M :=
  ⟨fun ⟨τ', ⟨M, hM⟩, heq⟩ ↦ ⟨M, τ', hM, heq⟩, fun ⟨M, τ', hM, heq⟩ ↦ ⟨τ', ⟨M, hM⟩, heq⟩⟩
theorem HasLinearCAMemorySetOn.isLinearCAOn {L₁ L₂ : LinearSubshift K G A} {τ : L₁ → L₂}
    {M : Finset G} (h : HasLinearCAMemorySetOn L₁ L₂ τ M) : IsLinearCAOn L₁ L₂ τ :=
  isLinearCAOn_iff_exists_hasLinearCAMemorySetOn.mpr ⟨M, h⟩
theorem HasLinearCAMemorySetOn.mono {L₁ L₂ : LinearSubshift K G A} {τ : L₁ → L₂}
    {M₁ M₂ : Finset G} (h : HasLinearCAMemorySetOn L₁ L₂ τ M₁) (hsub : M₁ ⊆ M₂) :
    HasLinearCAMemorySetOn L₁ L₂ τ M₂ :=
  let ⟨τ', hM, heq⟩ := h; ⟨τ', hM.mono hsub, heq⟩

section Endo
variable {L : LinearSubshift K G A} {τ : L → L} {ML Mτ : Finset G} {H : Subgroup G}

/-- Restrict a linear CA `τ : L → L` with memory set `Mτ ⊆ H` to the restricted subshift `L_H`,
where `L` is linear-sofic with memory set `ML ⊆ H`. -/
noncomputable def restrictCA (L : LinearSubshift K G A) (τ : L → L) {ML Mτ : Finset G}
    (H : Subgroup G) (hL : HasLinearSoficMemorySet L ML) (hMLH : (ML : Set G) ⊆ (H : Set G))
    (hτ : HasLinearCAMemorySetOn L L τ Mτ) (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    restrictSubshift L H hL hMLH → restrictSubshift L H hL hMLH := fun y ↦
  ⟨restrictAmbientCA
    ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hτ.choose_spec.1).1 hMτH y.1, by
    rcases y.2 with ⟨x, hx, hxEq⟩
    refine ⟨(τ ⟨x, hx⟩).1, (τ ⟨x, hx⟩).2, ?_⟩
    ext h; rw [Set.domRestrict_apply, hτ.choose_spec.2 ⟨x, hx⟩, ← hxEq]
    exact (restrictAmbientCA_eq_apply
      ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hτ.choose_spec.1).1
      hMτH x h).symm⟩

theorem restrictCA_coe_eq_domRestrict (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (x : L) :
    (restrictCA L τ H hL hMLH hτ hMτH
      ⟨(H : Set G).domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩).1 = (H : Set G).domRestrict (τ x).1 := by
  ext h; simp only [restrictCA, Set.domRestrict_apply]
  rw [restrictAmbientCA_eq_apply, ← hτ.choose_spec.2 x]

/-- `restrictCA` is a linear cellular automaton on `restrictSubshift L H hL hMLH`. -/
theorem isLinearCAOn_restrictCA (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    IsLinearCAOn (restrictSubshift L H hL hMLH) (restrictSubshift L H hL hMLH)
      (restrictCA L τ H hL hMLH hτ hMτH) :=
  ⟨restrictAmbientCA
      ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hτ.choose_spec.1).1 hMτH,
    isLinearCA_restrictAmbientCA hτ.choose_spec.1 hMτH, fun _ ↦ rfl⟩

/-- `linearSubshiftEquivPiRestrict` conjugates `τ` to the coordinatewise action of `restrictCA`. -/
theorem linearSubshiftEquivPiRestrict_apply_ca (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (x : L) :
    linearSubshiftEquivPiRestrict L H hL hMLH (τ x) =
      fun c ↦ restrictCA L τ H hL hMLH hτ hMτH
        (linearSubshiftEquivPiRestrict L H hL hMLH x c) := by
  funext c; apply Subtype.ext; funext h
  simp only [linearSubshiftEquivPiRestrict_apply, restrictCA]
  rw [hτ.choose_spec.2 x]
  exact (restrictAmbientCA_coset_apply
    ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hτ.choose_spec.1).1
    hMτH x.1 c h).symm

/-- Iterated conjugation: `linearSubshiftEquivPiRestrict` conjugates `τ^[n]` to the coordinatewise
action of `(restrictCA ...)^[n]` for every `n : ℕ`. -/
theorem linearSubshiftEquivPiRestrict_apply_iterate (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (n : ℕ) (x : L) :
    linearSubshiftEquivPiRestrict L H hL hMLH (τ^[n] x) =
      fun c ↦ (restrictCA L τ H hL hMLH hτ hMτH)^[n]
        (linearSubshiftEquivPiRestrict L H hL hMLH x c) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (τ x),
      linearSubshiftEquivPiRestrict_apply_ca hL hMLH hτ hMτH]
    funext c; exact (Function.iterate_succ_apply _ n _).symm

/-- Coset restriction map `τ_c : L_c → L_c` conjugated to `τ_H` via `cosetSubshiftLinearEquiv`. -/
noncomputable def cosetCA (L : LinearSubshift K G A) (τ : L → L) {ML Mτ : Finset G}
    (H : Subgroup G) (hL : HasLinearSoficMemorySet L ML) (hMLH : (ML : Set G) ⊆ (H : Set G))
    (hτ : HasLinearCAMemorySetOn L L τ Mτ) (hMτH : (Mτ : Set G) ⊆ (H : Set G))
    (c : G ⧸ H) : cosetSubshift L H c → cosetSubshift L H c :=
  (cosetSubshiftLinearEquiv L H hL hMLH c).symm ∘
    restrictCA L τ H hL hMLH hτ hMτH ∘ cosetSubshiftLinearEquiv L H hL hMLH c
theorem cosetCA_def (L : LinearSubshift K G A) (τ : L → L) {ML Mτ : Finset G}
    (H : Subgroup G) (hL : HasLinearSoficMemorySet L ML) (hMLH : (ML : Set G) ⊆ (H : Set G))
    (hτ : HasLinearCAMemorySetOn L L τ Mτ) (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (c : G ⧸ H) :
    cosetCA L τ H hL hMLH hτ hMτH c =
      (cosetSubshiftLinearEquiv L H hL hMLH c).symm ∘
        restrictCA L τ H hL hMLH hτ hMτH ∘ cosetSubshiftLinearEquiv L H hL hMLH c := rfl

theorem cosetCA_iterate (hL : HasLinearSoficMemorySet L ML) (hMLH : (ML : Set G) ⊆ (H : Set G))
    (hτ : HasLinearCAMemorySetOn L L τ Mτ) (hMτH : (Mτ : Set G) ⊆ (H : Set G))
    (c : G ⧸ H) (n : ℕ) (y : cosetSubshift L H c) :
    (cosetCA L τ H hL hMLH hτ hMτH c)^[n] y =
      (cosetSubshiftLinearEquiv L H hL hMLH c).symm
        ((restrictCA L τ H hL hMLH hτ hMτH)^[n] (cosetSubshiftLinearEquiv L H hL hMLH c y)) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, cosetCA, Function.comp_apply, Function.comp_apply,
      LinearEquiv.apply_symm_apply, ← Function.iterate_succ_apply]

/-- Iterated range characterization in coset coordinates: `x ∈ range (τ^[n])` iff every coset
coordinate of `x` belongs to `range ((restrictCA ...)^[n])`. -/
theorem mem_range_iterate_iff_forall_coset (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (n : ℕ) (x : L) :
    x ∈ Set.range (τ^[n]) ↔
      ∀ c : G ⧸ H, linearSubshiftEquivPiRestrict L H hL hMLH x c ∈
        Set.range ((restrictCA L τ H hL hMLH hτ hMτH)^[n]) := by
  refine ⟨fun ⟨z, hz⟩ c ↦ ⟨linearSubshiftEquivPiRestrict L H hL hMLH z c,
    hz ▸ (congr_fun (linearSubshiftEquivPiRestrict_apply_iterate hL hMLH hτ hMτH n z) c).symm⟩,
    fun hall ↦ ?_⟩
  choose y hy using hall
  refine ⟨(linearSubshiftEquivPiRestrict L H hL hMLH).symm y,
    (linearSubshiftEquivPiRestrict L H hL hMLH).injective ?_⟩
  rw [linearSubshiftEquivPiRestrict_apply_iterate hL hMLH hτ hMτH]
  funext c; rw [LinearEquiv.apply_symm_apply]; exact hy c

/-- The limit set `Dynamics.limitSet τ` of a restricted linear CA `τ : L → L` as a `K`-submodule
of `L`. -/
def limitSetSubmodule (hτ : IsLinearCAOn L L τ) : Submodule K L where
  carrier := Dynamics.limitSet τ
  add_mem' := by
    intro x y hx hy; rw [Dynamics.mem_limitSet_iff] at hx hy ⊢; intro n
    rcases hx n with ⟨u, rfl⟩; rcases hy n with ⟨v, rfl⟩
    exact ⟨u + v, (hτ.iterate n).toLinearMap.map_add u v⟩
  zero_mem' := by
    rw [Dynamics.mem_limitSet_iff]; intro n; exact ⟨0, (hτ.iterate n).toLinearMap.map_zero⟩
  smul_mem' := by
    intro c x hx; rw [Dynamics.mem_limitSet_iff] at hx ⊢; intro n
    rcases hx n with ⟨u, rfl⟩; exact ⟨c • u, (hτ.iterate n).toLinearMap.map_smul c u⟩
@[simp, grind =] theorem coe_limitSetSubmodule (hτ : IsLinearCAOn L L τ) :
    (limitSetSubmodule hτ : Set L) = Dynamics.limitSet τ := rfl
@[simp, grind =] theorem mem_limitSetSubmodule (hτ : IsLinearCAOn L L τ) {x : L} :
    x ∈ limitSetSubmodule hτ ↔ x ∈ Dynamics.limitSet τ := Iff.rfl

/-- Limit set factorization (coset-coordinate form): `x ∈ Ω(τ)` iff every coset coordinate of `x`
lies in `Ω(τ_H)`. -/
theorem mem_limitSet_iff_forall_coset (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (x : L) :
    x ∈ Dynamics.limitSet τ ↔
      ∀ c : G ⧸ H, linearSubshiftEquivPiRestrict L H hL hMLH x c ∈
        Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) := by
  simp only [Dynamics.mem_limitSet_iff]
  exact ⟨fun hx c n ↦ (mem_range_iterate_iff_forall_coset hL hMLH hτ hMτH n x).mp (hx n) c,
    fun hx n ↦ (mem_range_iterate_iff_forall_coset hL hMLH hτ hMτH n x).mpr fun c ↦ hx c n⟩

/-- Limit set factorization (coset-factor form): `x ∈ Ω(τ)` iff `x|_c ∈ Ω(τ_c)` for every
`c : G ⧸ H`. -/
theorem mem_limitSet_iff_forall_cosetCA (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (x : L) :
    x ∈ Dynamics.limitSet τ ↔
      ∀ c : G ⧸ H,
        (⟨(cosetSet H c).domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : cosetSubshift L H c) ∈
          Dynamics.limitSet (cosetCA L τ H hL hMLH hτ hMτH c) := by
  rw [mem_limitSet_iff_forall_coset hL hMLH hτ hMτH]
  refine forall_congr' fun c ↦ ?_; simp only [Dynamics.mem_limitSet_iff]
  refine forall_congr' fun n ↦ ?_
  let e := cosetSubshiftLinearEquiv L H hL hMLH c
  have heq : e ⟨(cosetSet H c).domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ =
      linearSubshiftEquivPiRestrict L H hL hMLH x c := Subtype.ext (funext fun _ ↦ rfl)
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
    rw [cosetCA_iterate, LinearEquiv.apply_symm_apply, hw, ← heq, LinearEquiv.symm_apply_apply]⟩,
    fun ⟨w, hw⟩ ↦ ⟨e w, by
      rw [cosetCA_iterate] at hw; have hw' := congr_arg e hw
      rwa [LinearEquiv.apply_symm_apply, heq] at hw'⟩⟩

/-- Linear isomorphism `Ω(τ) ≃ₗ[K] (G ⧸ H → Ω(τ_H))` between the limit set of `τ` and the product
over `G ⧸ H` of copies of `Ω(τ_H)`. -/
noncomputable def limitSetEquivPiRestrictCA (L : LinearSubshift K G A) (τ : L → L)
    {ML Mτ : Finset G} (H : Subgroup G) (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    limitSetSubmodule hτ.isLinearCAOn ≃ₗ[K]
      (G ⧸ H → limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH)) where
  toFun x c := ⟨linearSubshiftEquivPiRestrict L H hL hMLH x.1 c,
    (mem_limitSet_iff_forall_coset hL hMLH hτ hMτH x.1).mp x.2 c⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun y := ⟨(linearSubshiftEquivPiRestrict L H hL hMLH).symm (fun c ↦ (y c).1), by
    rw [mem_limitSetSubmodule, mem_limitSet_iff_forall_coset hL hMLH hτ hMτH]
    intro c; rw [LinearEquiv.apply_symm_apply]; exact (y c).2⟩
  left_inv x := Subtype.ext ((linearSubshiftEquivPiRestrict L H hL hMLH).symm_apply_apply x.1)
  right_inv y := funext fun c ↦ Subtype.ext <|
    congr_fun ((linearSubshiftEquivPiRestrict L H hL hMLH).apply_symm_apply fun c' ↦ (y c').1) c
@[simp, grind =] theorem limitSetEquivPiRestrictCA_apply {hL : HasLinearSoficMemorySet L ML}
    {hMLH : (ML : Set G) ⊆ (H : Set G)} {hτ : HasLinearCAMemorySetOn L L τ Mτ}
    {hMτH : (Mτ : Set G) ⊆ (H : Set G)} (x : limitSetSubmodule hτ.isLinearCAOn) (c : G ⧸ H) :
    (limitSetEquivPiRestrictCA L τ H hL hMLH hτ hMτH x c).1 =
      linearSubshiftEquivPiRestrict L H hL hMLH x.1 c := rfl

/-- Uniform homeomorphism `Ω(τ) ≃ᵤ (G ⧸ H → Ω(τ_H))` witnessing the same map as
`limitSetEquivPiRestrictCA`. -/
noncomputable def limitSetUniformEquivPiRestrictCA (L : LinearSubshift K G A) (τ : L → L)
    {ML Mτ : Finset G} (H : Subgroup G) (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    limitSetSubmodule hτ.isLinearCAOn ≃ᵤ
      (G ⧸ H → limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH)) where
  toEquiv := (limitSetEquivPiRestrictCA L τ H hL hMLH hτ hMτH).toEquiv
  uniformContinuous_toFun := uniformContinuous_pi.mpr fun c ↦
    ((Pi.uniformContinuous_proj (fun _ : G ⧸ H ↦ restrictSubshift L H hL hMLH) c).comp
      ((linearSubshiftUniformEquivPiRestrict L H hL hMLH).uniformContinuous.comp
        uniformContinuous_subtype_val)).subtype_mk _
  uniformContinuous_invFun :=
    ((linearSubshiftUniformEquivPiRestrict L H hL hMLH).uniformContinuous_symm.comp
      (uniformContinuous_pi.mpr fun c ↦ uniformContinuous_subtype_val.comp
        (Pi.uniformContinuous_proj
          (fun _ : G ⧸ H ↦ limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH))
          c))).subtype_mk _
@[simp, grind =] theorem limitSetUniformEquivPiRestrictCA_apply
    {hL : HasLinearSoficMemorySet L ML} {hMLH : (ML : Set G) ⊆ (H : Set G)}
    {hτ : HasLinearCAMemorySetOn L L τ Mτ} {hMτH : (Mτ : Set G) ⊆ (H : Set G)}
    (x : limitSetSubmodule hτ.isLinearCAOn) (c : G ⧸ H) :
    (limitSetUniformEquivPiRestrictCA L τ H hL hMLH hτ hMτH x c).1 =
      linearSubshiftEquivPiRestrict L H hL hMLH x.1 c := rfl

/-- Nilpotency transfers in both directions between `τ : L → L` and `τ_H : L_H → L_H`. -/
theorem isNilpotentMap_iff_restrictCA (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    Dynamics.IsNilpotentMap τ ↔
      Dynamics.IsNilpotentMap (restrictCA L τ H hL hMLH hτ hMτH) := by
  let e := linearSubshiftEquivPiRestrict L H hL hMLH
  have h1 : Dynamics.IsNilpotentMap τ ↔ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ τ^[n₀] = 0 :=
    Dynamics.isNilpotentMap_iff_exists_iterate_eq_zero hτ.isLinearCAOn.toLinearMap
  have h2 : Dynamics.IsNilpotentMap (restrictCA L τ H hL hMLH hτ hMτH) ↔
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ (restrictCA L τ H hL hMLH hτ hMτH)^[n₀] = 0 :=
    Dynamics.isNilpotentMap_iff_exists_iterate_eq_zero
      (isLinearCAOn_restrictCA hL hMLH hτ hMτH).toLinearMap
  rw [h1, h2]
  refine exists_congr fun n₀ ↦ and_congr_right fun _ ↦ ⟨fun hn ↦ funext fun y ↦ ?_, fun hn ↦ funext
    fun x ↦ e.injective ?_⟩
  · have hx := congr_fun hn (e.symm (fun _ ↦ y))
    have hcoord := congr_fun (linearSubshiftEquivPiRestrict_apply_iterate hL hMLH hτ hMτH n₀
      (e.symm (fun _ ↦ y))) ((1 : G) : G ⧸ H)
    rw [hx] at hcoord; simpa [e] using hcoord.symm
  · rw [linearSubshiftEquivPiRestrict_apply_iterate hL hMLH hτ hMτH]; funext c; rw [hn]; rfl

/-! ### Restriction transfer lemmas for limit sets, stability, mixing, SFTs, and dimension -/

/-- Stability transfers in both directions between `τ` and `τ_H`. -/
theorem isStable_iff_restrictCA (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    Dynamics.IsStable τ ↔ Dynamics.IsStable (restrictCA L τ H hL hMLH hτ hMτH) := by
  let e := linearSubshiftEquivPiRestrict L H hL hMLH
  simp only [Dynamics.isStable_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun hrange ↦ ?_, fun hrange ↦ ?_⟩
  · ext y
    have hmem : e.symm (fun _ ↦ y) ∈ Set.range (τ^[n + 1]) ↔
        e.symm (fun _ ↦ y) ∈ Set.range (τ^[n]) := by rw [hrange]
    rw [mem_range_iterate_iff_forall_coset hL hMLH hτ hMτH (n + 1),
      mem_range_iterate_iff_forall_coset hL hMLH hτ hMτH n] at hmem
    simpa [e] using hmem
  · ext x
    rw [mem_range_iterate_iff_forall_coset hL hMLH hτ hMτH (n + 1),
      mem_range_iterate_iff_forall_coset hL hMLH hτ hMτH n]
    simp only [hrange]

/-- The limit set `Ω(τ)` reduces to `{0}` if and only if `Ω(τ_H)` reduces to `{0}`. -/
theorem limitSet_eq_singleton_zero_iff_restrictCA (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    Dynamics.limitSet τ = {0} ↔
      Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) = {0} := by
  let e := linearSubshiftEquivPiRestrict L H hL hMLH
  have hzero : (0 : L) ∈ Dynamics.limitSet τ := (limitSetSubmodule hτ.isLinearCAOn).zero_mem
  have hzeroH : (0 : restrictSubshift L H hL hMLH) ∈
      Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) :=
    (limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH)).zero_mem
  refine ⟨fun hΩ ↦ Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ by
      rw [Set.mem_singleton_iff] at hy; exact hy ▸ hzeroH⟩,
    fun hΩH ↦ Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by
      rw [Set.mem_singleton_iff] at hx; exact hx ▸ hzero⟩⟩
  · have hx : e.symm (fun _ ↦ y) ∈ Dynamics.limitSet τ := by
      rw [mem_limitSet_iff_forall_coset hL hMLH hτ hMτH]; intro c; simpa [e] using hy
    rw [hΩ, Set.mem_singleton_iff] at hx
    simpa [e] using congr_fun (congr_arg e hx) ((1 : G) : G ⧸ H)
  · rw [Set.mem_singleton_iff]; apply e.injective; funext c
    have hc := (mem_limitSet_iff_forall_coset hL hMLH hτ hMτH x).mp hx c
    rw [hΩH, Set.mem_singleton_iff] at hc; simpa [e] using hc

/-- Strict invariance `τ(Ω(τ)) = Ω(τ)` holds if and only if `τ_H(Ω(τ_H)) = Ω(τ_H)`. -/
theorem image_limitSet_eq_iff_restrictCA (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    τ '' Dynamics.limitSet τ = Dynamics.limitSet τ ↔
      restrictCA L τ H hL hMLH hτ hMτH ''
        Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) =
        Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) := by
  let e := linearSubshiftEquivPiRestrict L H hL hMLH
  refine ⟨fun hsurj ↦ Set.Subset.antisymm (Set.image_subset_iff.mpr (Dynamics.mapsTo_limitSet _))
      fun y hy ↦ ?_,
    fun hsurjH ↦ Set.Subset.antisymm (Set.image_subset_iff.mpr (Dynamics.mapsTo_limitSet _))
      fun x hx ↦ ?_⟩
  · have hx : e.symm (fun _ ↦ y) ∈ Dynamics.limitSet τ := by
      rw [mem_limitSet_iff_forall_coset hL hMLH hτ hMτH]; intro c; simpa [e] using hy
    rw [← hsurj] at hx; rcases hx with ⟨z, hz, hτz⟩
    refine ⟨e z ((1 : G) : G ⧸ H),
      (mem_limitSet_iff_forall_coset hL hMLH hτ hMτH z).mp hz ((1 : G) : G ⧸ H), ?_⟩
    have h1 := congr_fun (linearSubshiftEquivPiRestrict_apply_ca hL hMLH hτ hMτH z)
      ((1 : G) : G ⧸ H)
    rw [hτz, LinearEquiv.apply_symm_apply] at h1; exact h1.symm
  · have hall : ∀ c : G ⧸ H, ∃ w ∈ Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH),
        restrictCA L τ H hL hMLH hτ hMτH w = e x c := fun c ↦ by
      have hc := (mem_limitSet_iff_forall_coset hL hMLH hτ hMτH x).mp hx c
      rw [← hsurjH] at hc; exact hc
    choose w hw_mem hw_eq using hall
    refine ⟨e.symm w, ?_, e.injective ?_⟩
    · rw [mem_limitSet_iff_forall_coset hL hMLH hτ hMτH]; intro c; simpa [e] using hw_mem c
    · rw [linearSubshiftEquivPiRestrict_apply_ca hL hMLH hτ hMτH]; funext c
      rw [LinearEquiv.apply_symm_apply]; exact hw_eq c

/-- Closedness of the limit set in the ambient configuration space transfers between `τ` and
`τ_H`. -/
theorem isClosed_limitSet_iff_restrictCA (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) :
    IsClosed (Subtype.val '' Dynamics.limitSet τ) ↔
      IsClosed (Subtype.val '' Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH)) := by
  have h1 : IsClosed (Subtype.val '' Dynamics.limitSet τ) ↔ IsClosed (Dynamics.limitSet τ) :=
    (L.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed
      (s := Dynamics.limitSet τ)).symm
  have h2 : IsClosed (Subtype.val '' Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH)) ↔
      IsClosed (Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH)) := by
    let emb := (restrictSubshift L H hL hMLH).isClosed.isClosedEmbedding_subtypeVal
    exact (emb.isClosed_iff_image_isClosed
      (s := Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH))).symm
  rw [h1, h2]
  let e := (linearSubshiftUniformEquivPiRestrict L H hL hMLH).toHomeomorph
  have hpre : Dynamics.limitSet τ =
      e ⁻¹' (Set.univ.pi fun _ : G ⧸ H ↦
        Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, e, UniformEquiv.toHomeomorph_apply]
    exact mem_limitSet_iff_forall_coset hL hMLH hτ hMτH x
  refine ⟨fun hcl ↦ ?_, fun hclH ↦ hpre ▸ (isClosed_set_pi fun _ _ ↦ hclH).preimage e.continuous⟩
  let incl : restrictSubshift L H hL hMLH → (G ⧸ H → restrictSubshift L H hL hMLH) := fun y _ ↦ y
  have hS : Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) =
      (e.symm ∘ incl) ⁻¹' Dynamics.limitSet τ := by
    ext y; simp only [Set.mem_preimage, Function.comp_apply, hpre, Homeomorph.apply_symm_apply,
      Set.mem_univ_pi, incl]
    exact ⟨fun hy _ ↦ hy, fun h ↦ h ((1 : G) : G ⧸ H)⟩
  rw [hS]; exact hcl.preimage (e.symm.continuous.comp (continuous_pi fun _ ↦ continuous_id))

/-- Pointwise nilpotency of `τ` implies pointwise nilpotency of `τ_H`. -/
theorem isPointwiseNilpotent_restrictCA_of_isPointwiseNilpotent (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G)) (hpn : Dynamics.IsPointwiseNilpotent τ) :
    Dynamics.IsPointwiseNilpotent (restrictCA L τ H hL hMLH hτ hMτH) := by
  let e := linearSubshiftEquivPiRestrict L H hL hMLH
  have hpn0 : ∀ x : L, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, τ^[n] x = 0 :=
    (Dynamics.isPointwiseNilpotent_iff_zero hτ.isLinearCAOn.toLinearMap).mp hpn
  refine (Dynamics.isPointwiseNilpotent_iff_zero
    (isLinearCAOn_restrictCA hL hMLH hτ hMτH).toLinearMap).mpr fun y ↦ ?_
  rcases hpn0 (e.symm (fun _ ↦ y)) with ⟨n₀, hn₀, hzero⟩
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  have hcoord := congr_fun (linearSubshiftEquivPiRestrict_apply_iterate hL hMLH hτ hMτH n
    (e.symm (fun _ ↦ y))) ((1 : G) : G ⧸ H)
  rw [hzero n hn] at hcoord
  have hres : (restrictCA L τ H hL hMLH hτ hMτH)^[n] y = 0 := by simpa [e] using hcoord.symm
  exact hres

/-- Topological mixing of `L` under `G` transfers to topological mixing of `L_H` under `H`. -/
theorem isTopologicallyMixing_restrictSubshift (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hmix : MulAction.IsTopologicallyMixing G L) :
    MulAction.IsTopologicallyMixing H (restrictSubshift L H hL hMLH) := by
  intro U V hUo hUne hVo hVne
  let proj : L → restrictSubshift L H hL hMLH :=
    fun x ↦ linearSubshiftUniformEquivPiRestrict L H hL hMLH x ((1 : G) : G ⧸ H)
  have hproj_cont : Continuous proj := (continuous_apply ((1 : G) : G ⧸ H)).comp
    (linearSubshiftUniformEquivPiRestrict L H hL hMLH).continuous
  have hproj_surj : Function.Surjective proj := fun y ↦
    ⟨(linearSubshiftUniformEquivPiRestrict L H hL hMLH).symm (fun _ ↦ y), by simp [proj]⟩
  have hproj_equiv : ∀ (h : H) (x : L), proj (h.1 • x) = h • proj x := fun h x ↦
    Subtype.ext (funext fun k ↦ by simp [proj, shiftAct_apply, cosetRep_one])
  rcases hUne with ⟨u, hu⟩; rcases hVne with ⟨v, hv⟩
  rcases hproj_surj u with ⟨u', rfl⟩; rcases hproj_surj v with ⟨v', rfl⟩
  rcases hmix (proj ⁻¹' U) (proj ⁻¹' V) (hUo.preimage hproj_cont) ⟨u', hu⟩
    (hVo.preimage hproj_cont) ⟨v', hv⟩ with ⟨F, hF⟩
  classical
  refine ⟨F.attach.filterMap (fun g ↦ if hg : g.1 ∈ H then some ⟨g.1, hg⟩ else none)
    (fun a b c ha hb ↦ by
      simp only [Option.mem_def] at ha hb
      by_cases hga : a.1 ∈ H <;> by_cases hgb : b.1 ∈ H <;> simp [hga, hgb] at ha hb
      exact Subtype.ext (congrArg (Subtype.val : H → G) (ha.trans hb.symm))), fun h hh ↦ ?_⟩
  have hhF : h.1 ∉ F := fun hmem ↦ hh <| by
    rw [Finset.mem_filterMap]; exact ⟨⟨h.1, hmem⟩, Finset.mem_attach _ _, by simp [h.2]⟩
  rcases hF h.1 hhF with ⟨z, hzU, ⟨w, hwV, rfl⟩⟩
  refine ⟨proj (h.1 • w), hzU, ?_⟩; rw [hproj_equiv]; exact ⟨proj w, hwV, rfl⟩

/-- If a linear-sofic subshift `L` is an SFT with defining window `D ⊆ H`, then `L_H` is an SFT
over `H`. -/
theorem isSFT_restrictSubshift_of_isSFT {D : Finset G} {P : Set (↥(D : Set G) → A)}
    (hL : HasLinearSoficMemorySet L ML) (hMLH : (ML : Set G) ⊆ (H : Set G))
    (hSFT : (L : Set (G → A)) = sftSet (D : Set G) P) (hDH : (D : Set G) ⊆ (H : Set G)) :
    IsSFT (restrictSubshift L H hL hMLH : Set (H → A)) := by
  let DH : Finset H := finsetPreimageSubgroup H D hDH
  let PH : Set (↥(DH : Set H) → A) :=
    {p | (fun d : ↥(D : Set G) ↦ p ⟨⟨d.1, hDH d.2⟩, mem_finsetPreimageSubgroup.mpr d.2⟩) ∈ P}
  refine ⟨DH, PH, Set.ext fun y ↦ ⟨fun ⟨x, hx, hxEq⟩ h ↦ ?_, fun hy ↦ ?_⟩⟩
  · subst hxEq
    have hxh := (show x ∈ sftSet (D : Set G) P from hSFT ▸ hx) h.1
    change (fun d : ↥(D : Set G) ↦
      ((DH : Set H).domRestrict (shiftAct h⁻¹ ((H : Set G).domRestrict x)))
        ⟨⟨d.1, hDH d.2⟩, mem_finsetPreimageSubgroup.mpr d.2⟩) ∈ P
    convert hxh using 1; ext ⟨d, hd⟩; simp [Set.domRestrict_apply]
  · let x : G → A := (configEquivCosetPiSubgroupEquiv H).symm (fun _ ↦ y)
    have hxSFT : x ∈ sftSet (D : Set G) P := fun g ↦ by
      have hyh : (fun d : ↥(D : Set G) ↦
          y (cosetSubgroupPart H g * ⟨d.1, hDH d.2⟩)) ∈ P := by
        simpa only [PH, Set.mem_ofPred_eq, domRestrict_shiftAct_inv_apply] using
          hy (cosetSubgroupPart H g)
      convert hyh using 1; ext ⟨d, hd⟩
      simp only [domRestrict_shiftAct_inv_apply, x, configEquivCosetPiSubgroupEquiv_symm_apply]
      have hmul : g * d = cosetRep H (g : G ⧸ H) * (cosetSubgroupPart H g * ⟨d, hDH hd⟩).1 := by
        rw [Subgroup.coe_mul, ← mul_assoc, cosetRep_mul_cosetSubgroupPart]
      rw [hmul, cosetSubgroupPart_cosetRep_mul]
    exact ⟨x, hSFT.symm ▸ hxSFT, by ext h; simp [x, Set.domRestrict_apply]⟩

/-- If `Ω(τ)` is finite-dimensional over `K`, then `Ω(τ_H)` is finite-dimensional over `K`. -/
theorem finiteDimensional_limitSet_restrictCA_of_finiteDimensional
    (hL : HasLinearSoficMemorySet L ML) (hMLH : (ML : Set G) ⊆ (H : Set G))
    (hτ : HasLinearCAMemorySetOn L L τ Mτ) (hMτH : (Mτ : Set G) ⊆ (H : Set G))
    [FiniteDimensional K (limitSetSubmodule hτ.isLinearCAOn)] :
    FiniteDimensional K (limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH)) := by
  let e := limitSetEquivPiRestrictCA L τ H hL hMLH hτ hMτH
  let constMap : limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH) →ₗ[K]
      (G ⧸ H → limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH)) :=
    { toFun := fun y _ ↦ y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective (e.symm.toLinearMap.comp constMap) fun _ _ h ↦
    congr_fun (e.symm.injective h) ((1 : G) : G ⧸ H)

/-- If `H` has infinite index in `G` and `Ω(τ)` is finite-dimensional over `K`, then both
`Ω(τ_H) = {0}` and `Ω(τ) = {0}`. -/
theorem limitSet_eq_singleton_zero_of_infinite_index (hL : HasLinearSoficMemorySet L ML)
    (hMLH : (ML : Set G) ⊆ (H : Set G)) (hτ : HasLinearCAMemorySetOn L L τ Mτ)
    (hMτH : (Mτ : Set G) ⊆ (H : Set G))
    [Infinite (G ⧸ H)] [FiniteDimensional K (limitSetSubmodule hτ.isLinearCAOn)] :
    Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) = {0} ∧
      Dynamics.limitSet τ = {0} := by
  let e := limitSetEquivPiRestrictCA L τ H hL hMLH hτ hMτH
  have hΩH : Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) = {0} := by
    have hzeroH : (0 : restrictSubshift L H hL hMLH) ∈
        Dynamics.limitSet (restrictCA L τ H hL hMLH hτ hMτH) :=
      (limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH)).zero_mem
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [Set.mem_singleton_iff] at hy; exact hy ▸ hzeroH⟩
    rw [Set.mem_singleton_iff]; by_contra hy0
    let y0 : limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH) := ⟨y, hy⟩
    have hy0' : y0 ≠ 0 := fun h ↦ hy0 (congr_arg Subtype.val h)
    let ιf : ((G ⧸ H) →₀ K) →ₗ[K]
        (G ⧸ H → limitSetSubmodule (isLinearCAOn_restrictCA hL hMLH hτ hMτH)) :=
      { toFun := fun f c ↦ f c • y0
        map_add' := fun f₁ f₂ ↦ by funext c; exact add_smul (f₁ c) (f₂ c) y0
        map_smul' := fun a f ↦ by funext c; exact mul_smul a (f c) y0 }
    have hιf_inj : Function.Injective ιf := fun f₁ f₂ h ↦ by
      ext c; have hc : f₁ c • y0 = f₂ c • y0 := congr_fun h c
      have hsub : (f₁ c - f₂ c) • y0 = 0 := by rw [sub_smul, hc, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hyz
      · exact sub_eq_zero.mp h0
      · exact (hy0' hyz).elim
    have hfin : FiniteDimensional K ((G ⧸ H) →₀ K) :=
      FiniteDimensional.of_injective (e.symm.toLinearMap.comp ιf) (e.symm.injective.comp hιf_inj)
    have hfin_idx : Finite (G ⧸ H) :=
      Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis (G ⧸ H) K ((G ⧸ H) →₀ K))
    exact hfin_idx.not_infinite ‹Infinite (G ⧸ H)›
  exact ⟨hΩH, (limitSet_eq_singleton_zero_iff_restrictCA hL hMLH hτ hMτH).mpr hΩH⟩
end Endo
end RestrictedLinearCA

end
end Papers.arxiv_2011_14191
