module

public import PaperLib.RingTheory.Noetherian.HallGroupRing
public import Papers.arxiv_2011_14191.SpaceTime

import PaperLib.LinearAlgebra.AffineSpace.InverseLimit

/-!
# Noetherian Group Rings and Groups of `K`-Linear Markov Type

Formalization of Sections 5 and 6 of Ceccherini-Silberstein, Coornaert, and Phung
(`arXiv:2011.14191`): the annihilator Galois connection between linear subshifts and left ideals in
`LinearCA K G A`, the double-annihilator involution, the group-algebra correspondence
`MonoidAlgebra K G ≃ₐ[K] LinearCA K G K`, the Markov-to-Hilbert lemma for countable groups, the
equivalence between `IsLinearMarkovType K G` and one-sided Noetherianity of `MonoidAlgebra K G`,
Noetherianity of groups of `K`-linear Markov type, Philip Hall's theorem for polycyclic-by-finite
groups, permanence under subgroups, quotients, finite extensions, and cyclic extensions, the
inductive proof along a polycyclic series (Remark 6.6), and the characterization of virtually
solvable groups of `K`-linear Markov type.

## Main declarations

* `Papers.arxiv_2011_14191.caKernelSubshift`,
  `caAnnihilatorSubshift`, `subshiftLeftIdeal`,
  `subshiftLeftIdeal_antitone`, `caAnnihilatorSubshift_antitone`,
  `le_caAnnihilatorSubshift_subshiftLeftIdeal`, `caAnnihilatorSubshift_subshiftLeftIdeal`:
  annihilator Galois connection in `LinearCA K G A` and the double-annihilator involution.
* `Papers.arxiv_2011_14191.monoidAlgebraAlgEquivLinearCA`,
  `idealAnnihilatorSubshift`, `idealAnnihilatorSubshift_antitone`,
  `fg_ideal_of_isSFT_idealAnnihilator`: scalar group-algebra isomorphism and finite generation of
  left ideals of `MonoidAlgebra K G` whose annihilator subshift is an SFT over countable `G`.
* `Papers.arxiv_2011_14191.isLinearMarkovType_iff_isNoetherianRing_of_countable`,
  `isLinearMarkovType_iff_isNoetherianRing_mulOpposite_of_countable`: characterization of
  countable groups of `K`-linear Markov type via one-sided Noetherianity of `MonoidAlgebra K G`.
* `Papers.arxiv_2011_14191.IsLinearMarkovType.forall_fg_subgroup`,
  `IsLinearMarkovType.wellFoundedGT_subgroup`, `IsLinearMarkovType.fg`,
  `IsLinearMarkovType.countable`: every group of `K`-linear Markov type has all subgroups finitely
  generated, hence is Noetherian, finitely generated, and countable.
* `Papers.arxiv_2011_14191.isLinearMarkovType_iff_isNoetherianRing`,
  `isLinearMarkovType_iff_isNoetherianRing_mulOpposite`,
  `isLinearMarkovType_of_isVirtuallyPolycyclic`, `isLinearMarkovType_of_isPolycyclic`,
  `isLinearMarkovType_pi_multiplicative_int`, `isLinearMarkovType_dihedralGroup_zero`,
  `not_isLinearMarkovType_freeGroup_fin_two`: full characterization of `IsLinearMarkovType K G`
  for arbitrary groups and concrete positive and negative witnesses.
* `Papers.arxiv_2011_14191.isLinearMarkovType_of_finiteIndex`,
  `isLinearMarkovType_of_normal_isCyclic_quotient`, `isLinearMarkovType_of_subsingleton`,
  `isLinearMarkovType_congr`, `isLinearMarkovType_of_isPolycyclic_inductive`,
  `isLinearMarkovType_of_isVirtuallyPolycyclic_inductive`, `IsLinearMarkovType.subgroup`,
  `IsLinearMarkovType.of_surjective`, `IsLinearMarkovType.quotient`,
  `isLinearMarkovType_closure_properties`, `tfae_isLinearMarkovType_of_isVirtuallySolvable`:
  permanence properties, inductive proof of Corollary 1.4 along a polycyclic series (using Lemma 6.3
  via Theorem 1.3 and the cyclic-quotient group-ring Hilbert basis step
  `MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient`), and TFAE characterization for
  virtually solvable groups.

## Source correspondence

* Ceccherini-Silberstein, Coornaert, Phung, *On linear shifts of finite type and their
  endomorphisms*, `arXiv:2011.14191`:
  - Section 1 & Section 5 (Equations (5.1)–(5.4), Lemma 5.1, Lemma 5.2, Theorem 1.3,
    Corollary 1.4): `caKernelSubshift`, `caAnnihilatorSubshift`, `subshiftLeftIdeal`,
    `caAnnihilatorSubshift_subshiftLeftIdeal`, `monoidAlgebraAlgEquivLinearCA`,
    `idealAnnihilatorSubshift`, `fg_ideal_of_isSFT_idealAnnihilator`,
    `isLinearMarkovType_iff_isNoetherianRing_of_countable`,
    `isLinearMarkovType_iff_isNoetherianRing`,
    `isLinearMarkovType_iff_isNoetherianRing_mulOpposite`,
    `isLinearMarkovType_of_isVirtuallyPolycyclic`, `isLinearMarkovType_of_isPolycyclic`,
    `isLinearMarkovType_pi_multiplicative_int`.
  - Section 6 (Corollary 6.1, Lemma 6.2, Lemma 6.3, Proposition 6.4, Corollary 6.5, Remark 6.6):
    `IsLinearMarkovType.forall_fg_subgroup`, `IsLinearMarkovType.wellFoundedGT_subgroup`,
    `IsLinearMarkovType.fg`, `IsLinearMarkovType.countable`,
    `isLinearMarkovType_of_finiteIndex`, `isLinearMarkovType_of_normal_isCyclic_quotient`,
    `isLinearMarkovType_of_subsingleton`, `isLinearMarkovType_of_isPolycyclic_inductive`,
    `isLinearMarkovType_of_isVirtuallyPolycyclic_inductive`,
    `IsLinearMarkovType.subgroup`, `IsLinearMarkovType.of_surjective`,
    `IsLinearMarkovType.quotient`, `isLinearMarkovType_closure_properties`,
    `tfae_isLinearMarkovType_of_isVirtuallySolvable`.
-/

open scoped Pointwise

namespace Papers.arxiv_2011_14191

@[expose] public section

/-! ### Annihilator Galois connection in `LinearCA K G A` and double annihilator -/

section AnnihilatorGalois

variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]

private lemma isClosed_caKernelSubshift [DiscreteTopology A] (τ : LinearCA K G A) :
    IsClosed {x : G → A | τ.1 x = 0} := by
  have hcont : Continuous (⇑τ.1 : (G → A) → (G → A)) := by
    refine continuous_pi fun g ↦ ?_
    rcases τ.2 with ⟨M, μ, hμ⟩
    have _ : Finite ↥(M : Set G) := Finset.finite_toSet M
    have _ : DiscreteTopology (↥(M : Set G) → A) := Pi.discreteTopology
    have heq : (fun x : G → A ↦ τ.1 x g) =
        (fun p : ↥(M : Set G) → A ↦ μ p) ∘
          fun x : G → A ↦ fun m : ↥(M : Set G) ↦ x (g * m.1) :=
      funext fun x ↦ hμ x g
    rw [heq]
    exact continuous_of_discreteTopology.comp (continuous_pi fun m ↦ continuous_apply (g * m.1))
  exact isClosed_singleton.preimage hcont

/-- The kernel `ker τ` of a linear cellular automaton `τ : LinearCA K G A` over a discrete
alphabet `A`, viewed as a linear subshift of `G → A`. -/
def caKernelSubshift [DiscreteTopology A] (τ : LinearCA K G A) : LinearSubshift K G A where
  carrier := {x : G → A | τ.1 x = 0}
  zero_mem' := map_zero τ.1
  add_mem' {x y} hx hy := by
    change τ.1 (x + y) = 0
    rw [map_add, show τ.1 x = 0 from hx, show τ.1 y = 0 from hy, add_zero]
  smul_mem' c {x} hx := by
    change τ.1 (c • x) = 0
    rw [map_smul, show τ.1 x = 0 from hx, smul_zero]
  isClosed' := by exact isClosed_caKernelSubshift τ
  shift_mem' g x hx := by
    change τ.1 (shiftAct g x) = 0
    have hshift : IsLinearCA K ⇑τ.1 := mem_linearCA.mp τ.2
    rw [hshift.shift_equivariant g x, show τ.1 x = 0 from hx, shiftAct_zero]

theorem caKernelSubshift_def [DiscreteTopology A] (τ : LinearCA K G A) :
    (caKernelSubshift τ : Set (G → A)) = {x : G → A | τ.1 x = 0} := rfl

@[simp, grind =] theorem mem_caKernelSubshift [DiscreteTopology A] {τ : LinearCA K G A}
    {x : G → A} : x ∈ caKernelSubshift τ ↔ τ.1 x = 0 := Iff.rfl

/-- The annihilator linear subshift `Γ^⊥ = ⋂ τ ∈ Γ, ker τ` of a subset `Γ ⊆ LinearCA K G A`. -/
def caAnnihilatorSubshift [DiscreteTopology A] (Γ : Set (LinearCA K G A)) :
    LinearSubshift K G A where
  carrier := ⋂ τ ∈ Γ, (caKernelSubshift τ : Set (G → A))
  zero_mem' := Set.mem_biInter fun τ _ ↦ (caKernelSubshift τ).zero_mem
  add_mem' hx hy := Set.mem_biInter fun τ hτ ↦
    (caKernelSubshift τ).add_mem (Set.mem_iInter₂.mp hx τ hτ) (Set.mem_iInter₂.mp hy τ hτ)
  smul_mem' c _ hx := Set.mem_biInter fun τ hτ ↦
    (caKernelSubshift τ).smul_mem c (Set.mem_iInter₂.mp hx τ hτ)
  isClosed' := isClosed_biInter fun τ _ ↦ (caKernelSubshift τ).isClosed
  shift_mem' g _ hx := Set.mem_biInter fun τ hτ ↦
    (caKernelSubshift τ).shift_mem g (Set.mem_iInter₂.mp hx τ hτ)

theorem caAnnihilatorSubshift_def [DiscreteTopology A] (Γ : Set (LinearCA K G A)) :
    (caAnnihilatorSubshift Γ : Set (G → A)) = ⋂ τ ∈ Γ, (caKernelSubshift τ : Set (G → A)) := rfl

@[simp, grind =] theorem mem_caAnnihilatorSubshift [DiscreteTopology A]
    {Γ : Set (LinearCA K G A)} {x : G → A} :
    x ∈ caAnnihilatorSubshift Γ ↔ ∀ τ ∈ Γ, τ.1 x = 0 := Set.mem_iInter₂

/-- The left annihilator ideal `L^⊥ = {τ ∈ LinearCA K G A | ∀ x ∈ L, τ x = 0}` of a linear
subshift `L ⊆ A^G`. -/
def subshiftLeftIdeal (L : LinearSubshift K G A) : Ideal (LinearCA K G A) where
  carrier := {τ : LinearCA K G A | ∀ x ∈ L, τ.1 x = 0}
  zero_mem' _ _ := rfl
  add_mem' {τ₁ τ₂} h₁ h₂ x hx := by
    change (τ₁ + τ₂).1 x = 0
    rw [Subalgebra.coe_add, LinearMap.add_apply, h₁ x hx, h₂ x hx, add_zero]
  smul_mem' c τ hτ x hx := by
    change (c * τ).1 x = 0
    have hmul : (c * τ).1 x = c.1 (τ.1 x) := rfl
    rw [hmul, hτ x hx, map_zero]

theorem subshiftLeftIdeal_def (L : LinearSubshift K G A) :
    (subshiftLeftIdeal L : Set (LinearCA K G A)) = {τ | ∀ x ∈ L, τ.1 x = 0} := rfl

@[simp, grind =] theorem mem_subshiftLeftIdeal {L : LinearSubshift K G A}
    {τ : LinearCA K G A} : τ ∈ subshiftLeftIdeal L ↔ ∀ x ∈ L, τ.1 x = 0 := Iff.rfl

/-- Inclusion reversal for `subshiftLeftIdeal`:
`L₁ ≤ L₂ → subshiftLeftIdeal L₂ ≤ subshiftLeftIdeal L₁`. -/
theorem subshiftLeftIdeal_antitone :
    Antitone (subshiftLeftIdeal (K := K) (G := G) (A := A)) :=
  fun _ _ hle _ hτ x hx ↦ hτ x (hle hx)

/-- Inclusion reversal for `caAnnihilatorSubshift`. -/
theorem caAnnihilatorSubshift_antitone [DiscreteTopology A] :
    Antitone (caAnnihilatorSubshift (K := K) (G := G) (A := A)) :=
  fun _ _ hsub _ hx ↦ mem_caAnnihilatorSubshift.mpr fun τ hτ ↦
    mem_caAnnihilatorSubshift.mp hx τ (hsub hτ)

/-- Every linear subshift `L` is contained in `(L^⊥)^⊥`. -/
theorem le_caAnnihilatorSubshift_subshiftLeftIdeal [DiscreteTopology A]
    (L : LinearSubshift K G A) :
    L ≤ caAnnihilatorSubshift (subshiftLeftIdeal L : Set (LinearCA K G A)) :=
  fun _ hx ↦ mem_caAnnihilatorSubshift.mpr fun _ hτ ↦ hτ _ hx

/-- Double-annihilator involution for linear subshifts over an arbitrary group `G` and discrete
vector space alphabet `A` (not necessarily finite-dimensional): `(L^⊥)^⊥ = L`. -/
theorem caAnnihilatorSubshift_subshiftLeftIdeal [DiscreteTopology A]
    (L : LinearSubshift K G A) :
    caAnnihilatorSubshift (subshiftLeftIdeal L : Set (LinearCA K G A)) = L := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (le_caAnnihilatorSubshift_subshiftLeftIdeal L)
  by_contra hxL
  have hnot : ¬ ∀ Ω : Finset G, (Ω : Set G).domRestrict x ∈ L.patternSubmodule (Ω : Set G) :=
    fun h ↦ hxL (L.mem_of_forall_finset_patternSubmodule h)
  push Not at hnot
  obtain ⟨Ω, hΩ⟩ := hnot
  have hxne : x ≠ 0 := fun hx0 ↦ hxL (hx0 ▸ L.zero_mem)
  have hex_g : ∃ g₀ : G, x g₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hxne (funext h0)
  obtain ⟨g₀, hg₀⟩ := hex_g
  let a : A := x g₀
  let W : Submodule K (↥(Ω : Set G) → A) := L.patternSubmodule (Ω : Set G)
  let q : (↥(Ω : Set G) → A) ⧸ W := W.mkQ ((Ω : Set G).domRestrict x)
  have hq : q ≠ 0 := fun hq0 ↦ hΩ ((Submodule.Quotient.mk_eq_zero W).mp hq0)
  let b := Module.Basis.ofVectorSpace K ((↥(Ω : Set G) → A) ⧸ W)
  have hrepr : b.repr q ≠ 0 := fun h0 ↦ hq (b.repr.injective (h0.trans (map_zero b.repr).symm))
  have hex_i : ∃ i, b.repr q i ≠ 0 := by
    by_contra hi
    push Not at hi
    exact hrepr (Finsupp.ext hi)
  obtain ⟨i, hi⟩ := hex_i
  let φ : ((↥(Ω : Set G) → A) ⧸ W) →ₗ[K] K := (b.repr q i)⁻¹ • b.coord i
  have hφq : φ q = 1 := by
    simp only [φ, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi
  let ψ : (↥(Ω : Set G) → A) →ₗ[K] K := φ.comp W.mkQ
  have hψW : ∀ p ∈ W, ψ p = 0 := fun p hp ↦ by
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hp, map_zero]
  have hψx : ψ ((Ω : Set G).domRestrict x) = 1 := hφq
  let μ : (↥(Ω : Set G) → A) →ₗ[K] A := ψ.smulRight a
  let τLin : Module.End K (G → A) :=
    { toFun := fun y g ↦ μ (fun m ↦ y (g * m.1))
      map_add' := fun y₁ y₂ ↦ funext fun g ↦ by
        change μ (fun m ↦ y₁ (g * m.1) + y₂ (g * m.1)) = _
        exact μ.map_add (fun m ↦ y₁ (g * m.1)) (fun m ↦ y₂ (g * m.1))
      map_smul' := fun c y ↦ funext fun g ↦ by
        change μ (fun m ↦ c • y (g * m.1)) = _
        exact μ.map_smul c (fun m ↦ y (g * m.1)) }
  have hτCA : IsLinearCA K ⇑τLin := ⟨Ω, μ, fun _ _ ↦ rfl⟩
  let τ : LinearCA K G A := ⟨τLin, mem_linearCA.mpr hτCA⟩
  have hτmem : τ ∈ subshiftLeftIdeal L := by
    intro y hyL
    ext g
    have hpat : (fun m : ↥(Ω : Set G) ↦ y (g * m.1)) ∈ W :=
      (L.mem_patternSubmodule (Ω : Set G)).mpr
        ⟨shiftAct g⁻¹ y, L.shift_mem g⁻¹ hyL, by
          ext ⟨m, hm⟩
          rw [Set.domRestrict_apply, shiftAct_apply, inv_inv]⟩
    change ψ (fun m ↦ y (g * m.1)) • a = 0
    rw [hψW _ hpat, zero_smul]
  have hτx : τ.1 x = 0 := (mem_caAnnihilatorSubshift.mp hx) τ hτmem
  have hτx1 : τ.1 x 1 = 0 := congr_fun hτx 1
  have hval : τ.1 x 1 = a := by
    change ψ (fun m : ↥(Ω : Set G) ↦ x (1 * m.1)) • a = a
    have hres : (fun m : ↥(Ω : Set G) ↦ x (1 * m.1)) = (Ω : Set G).domRestrict x := by
      ext ⟨m, hm⟩
      rw [one_mul, Set.domRestrict_apply]
    rw [hres, hψx, one_smul]
  exact hg₀ (hval.symm.trans hτx1)

end AnnihilatorGalois

/-! ### Group-algebra equivalence and Markov-to-Hilbert lemma -/

end

public section

section ScalarGroupRing

private noncomputable def monoidAlgebraLocalMap (K : Type*) {G : Type*} [Field K]
    (α : MonoidAlgebra K G) : (↥(α.coeff.support : Set G) → K) →ₗ[K] K where
  toFun p := ∑ g ∈ α.coeff.support.attach, α.coeff g.1 * p g
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def monoidAlgebraToLinearCAFun (K G : Type*) [Field K] [Group G]
    (α : MonoidAlgebra K G) : LinearCA K G K :=
  ⟨{ toFun := fun x h ↦ α.coeff.sum fun g c ↦ c * x (h * g)
     map_add' := fun x y ↦ funext fun h ↦ by
       simp only [Pi.add_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
     map_smul' := fun c x ↦ funext fun h ↦ by
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum]
       refine Finset.sum_congr rfl fun g _ ↦ by ring },
   mem_linearCA.mpr ⟨α.coeff.support, monoidAlgebraLocalMap K α, fun x h ↦ by
     change α.coeff.sum (fun g c ↦ c * x (h * g)) =
       ∑ g ∈ α.coeff.support.attach, α.coeff g.1 * x (h * g.1)
     rw [Finsupp.sum, Finset.sum_attach α.coeff.support fun g ↦ α.coeff g * x (h * g)]⟩⟩

private noncomputable def deltaConfig (K : Type*) {G : Type*} [Field K]
    [DecidableEq G] (g : G) : G → K :=
  fun h ↦ if h = g then 1 else 0

private lemma apply_deltaConfig_eq_zero {K G : Type*} [Field K] [Group G] [DecidableEq G]
    {τ : LinearCA K G K} {M : Finset G} {μ : (↥(M : Set G) → K) →ₗ[K] K}
    (hμ : ∀ x g, τ.1 x g = μ fun m ↦ x (g * m.1)) {g : G} (hg : g ∉ M) :
    τ.1 (deltaConfig K g) 1 = 0 := by
  have hzero : (fun m : ↥(M : Set G) ↦ deltaConfig K g (1 * m.1)) = 0 := by
    ext ⟨m, hm⟩
    have hne : m ≠ g := fun heq ↦ hg (heq ▸ hm)
    simp [deltaConfig, hne]
  rw [hμ, hzero, map_zero]

private noncomputable def linearCAToMonoidAlgebraFun (K G : Type*) [Field K] [Group G]
    (τ : LinearCA K G K) : MonoidAlgebra K G := by
  classical
  exact MonoidAlgebra.ofCoeff <|
    Finsupp.ofSupportFinite (fun g : G ↦ τ.1 (deltaConfig K g) 1) <| by
      rcases τ.2 with ⟨M, μ, hμ⟩
      exact M.finite_toSet.subset fun g hg ↦ by
        by_contra hnot
        exact hg (apply_deltaConfig_eq_zero hμ hnot)

private lemma monoidAlgebra_mul_coeff_sum {K G : Type*} [Field K] [Group G]
    (α β : MonoidAlgebra K G) (x : G → K) (h : G) :
    (α * β).coeff.sum (fun g c ↦ c * x (h * g)) =
      α.coeff.sum (fun g c ↦ c * (β.coeff.sum fun u a ↦ a * x (h * g * u))) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α₁ α₂ h₁ h₂ =>
    rw [add_mul, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), h₁, h₂]
  | single g₁ c₁ =>
    induction β using MonoidAlgebra.induction_linear with
    | zero => simp
    | add β₁ β₂ h₁ h₂ =>
      rw [mul_add, MonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        h₁, h₂, MonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _),
        MonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), mul_add]
    | single g₂ c₂ =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (zero_mul _), MonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (zero_mul _), MonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (zero_mul _), mul_assoc, mul_assoc]

/-- The canonical `K`-algebra isomorphism `MonoidAlgebra K G ≃ₐ[K] LinearCA K G K` sending
`single g c` to the linear cellular automaton `x ↦ fun h ↦ c * x (h * g)`. -/
noncomputable def monoidAlgebraAlgEquivLinearCA (K G : Type*) [Field K] [Group G] :
    MonoidAlgebra K G ≃ₐ[K] LinearCA K G K where
  toFun := monoidAlgebraToLinearCAFun K G
  invFun := linearCAToMonoidAlgebraFun K G
  left_inv α := by
    classical
    ext g₀
    change (monoidAlgebraToLinearCAFun K G α).1 (deltaConfig K g₀) 1 = α.coeff g₀
    change α.coeff.sum (fun g c ↦ c * deltaConfig K g₀ (1 * g)) = α.coeff g₀
    rw [Finsupp.sum]
    by_cases hg₀ : g₀ ∈ α.coeff.support
    · rw [Finset.sum_eq_single g₀]
      · simp [deltaConfig]
      · intro g _ hne
        simp [deltaConfig, hne]
      · intro hnot
        exact (hnot hg₀).elim
    · rw [Finsupp.notMem_support_iff.mp hg₀]
      exact Finset.sum_eq_zero fun g hg ↦ by
        have hne : g ≠ g₀ := fun heq ↦ hg₀ (heq ▸ hg)
        simp [deltaConfig, hne]
  right_inv τ := by
    classical
    rcases τ.2 with ⟨M, μ, hμ⟩
    apply Subtype.ext
    ext x h
    have hsupp : (linearCAToMonoidAlgebraFun K G τ).coeff.support ⊆ M := fun g hg ↦ by
      rw [Finsupp.mem_support_iff] at hg
      by_contra hnot
      exact hg (by simpa [linearCAToMonoidAlgebraFun] using apply_deltaConfig_eq_zero hμ hnot)
    let y : G → K := ∑ g ∈ M, x (h * g) • deltaConfig K g
    have hy_eq : (fun m : ↥(M : Set G) ↦ y (1 * m.1)) = fun m ↦ x (h * m.1) := by
      ext ⟨m, hm⟩
      simp only [one_mul, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deltaConfig]
      rw [Finset.sum_eq_single m]
      · simp
      · intro g _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot hm).elim
    have hτ_eq : τ.1 x h = τ.1 y 1 := by rw [hμ x h, hμ y 1, hy_eq]
    have hy_val : τ.1 y 1 = ∑ g ∈ M, x (h * g) * τ.1 (deltaConfig K g) 1 := by
      simp [y, map_sum, map_smul, smul_eq_mul]
    change (linearCAToMonoidAlgebraFun K G τ).coeff.sum (fun g c ↦ c * x (h * g)) = τ.1 x h
    rw [Finsupp.sum, Finset.sum_subset hsupp fun g _ hg ↦ by
      rw [Finsupp.notMem_support_iff.mp hg, zero_mul], hτ_eq, hy_val]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [linearCAToMonoidAlgebraFun, mul_comm]
  map_mul' α β := by
    apply Subtype.ext
    ext x h
    exact monoidAlgebra_mul_coeff_sum α β x h
  map_add' α β := by
    apply Subtype.ext
    ext x h
    change (α + β).coeff.sum (fun g c ↦ c * x (h * g)) =
      (α.coeff.sum fun g c ↦ c * x (h * g)) + (β.coeff.sum fun g c ↦ c * x (h * g))
    rw [MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  commutes' c := by
    apply Subtype.ext
    ext x h
    change (MonoidAlgebra.single (1 : G) c).coeff.sum (fun g a ↦ a * x (h * g)) = c * x h
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _), mul_one]

@[simp, grind =] theorem monoidAlgebraAlgEquivLinearCA_apply {K G : Type*} [Field K] [Group G]
    (α : MonoidAlgebra K G) (x : G → K) (h : G) :
    (monoidAlgebraAlgEquivLinearCA K G α).1 x h = α.coeff.sum fun g c ↦ c * x (h * g) := by
  rfl

theorem monoidAlgebraAlgEquivLinearCA_single {K G : Type*} [Field K] [Group G]
    (g : G) (c : K) (x : G → K) (h : G) :
    (monoidAlgebraAlgEquivLinearCA K G (MonoidAlgebra.single g c)).1 x h = c * x (h * g) := by
  rw [monoidAlgebraAlgEquivLinearCA_apply, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]

@[simp, grind =] theorem monoidAlgebraAlgEquivLinearCA_single_fun {K G : Type*} [Field K]
    [Group G] (g : G) (c : K) (x : G → K) :
    (monoidAlgebraAlgEquivLinearCA K G (MonoidAlgebra.single g c)).1 x =
      fun h ↦ c * x (h * g) :=
  funext (monoidAlgebraAlgEquivLinearCA_single g c x)

@[simp, grind =] theorem coeff_symm_monoidAlgebraAlgEquivLinearCA {K G : Type*} [Field K]
    [Group G] [DecidableEq G] (τ : LinearCA K G K) (g : G) :
    ((monoidAlgebraAlgEquivLinearCA K G).symm τ).coeff g =
      τ.1 (fun h ↦ if h = g then 1 else 0) 1 := by
  classical
  change (linearCAToMonoidAlgebraFun K G τ).coeff g = _
  simp only [linearCAToMonoidAlgebraFun, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.ofSupportFinite_coe]
  apply congr_arg (fun f : G → K ↦ τ.1 f 1)
  ext h
  simp [deltaConfig]

end ScalarGroupRing

end

@[expose] public section

section IdealAnnihilator

/-- The annihilator linear subshift `Γ^⊥ ⊆ K^G` of a left ideal `Γ : Ideal (MonoidAlgebra K G)`. -/
noncomputable def idealAnnihilatorSubshift {K G : Type*} [Field K] [Group G]
    [UniformSpace K] [DiscreteTopology K] (Γ : Ideal (MonoidAlgebra K G)) :
    LinearSubshift K G K :=
  caAnnihilatorSubshift (monoidAlgebraAlgEquivLinearCA K G '' (Γ : Set (MonoidAlgebra K G)))

theorem idealAnnihilatorSubshift_def {K G : Type*} [Field K] [Group G]
    [UniformSpace K] [DiscreteTopology K] (Γ : Ideal (MonoidAlgebra K G)) :
    idealAnnihilatorSubshift Γ =
      caAnnihilatorSubshift (monoidAlgebraAlgEquivLinearCA K G '' (Γ : Set (MonoidAlgebra K G))) :=
  rfl

@[simp, grind =] theorem mem_idealAnnihilatorSubshift {K G : Type*} [Field K] [Group G]
    [UniformSpace K] [DiscreteTopology K] {Γ : Ideal (MonoidAlgebra K G)} {x : G → K} :
    x ∈ idealAnnihilatorSubshift Γ ↔
      ∀ α ∈ Γ, (monoidAlgebraAlgEquivLinearCA K G α).1 x = 0 := by
  simp [idealAnnihilatorSubshift]

/-- Inclusion reversal for `idealAnnihilatorSubshift`. -/
theorem idealAnnihilatorSubshift_antitone {K G : Type*} [Field K] [Group G]
    [UniformSpace K] [DiscreteTopology K] :
    Antitone (idealAnnihilatorSubshift (K := K) (G := G)) :=
  fun _ _ hle _ hx ↦ mem_idealAnnihilatorSubshift.mpr fun α hα ↦
    mem_idealAnnihilatorSubshift.mp hx α (hle hα)

private lemma exists_monotone_finset_exhausting_one {G : Type*} [Group G] [Countable G] :
    ∃ E : ℕ → Finset G, Monotone E ∧ (1 : G) ∈ E 0 ∧ ∀ g : G, ∃ n : ℕ, g ∈ E n := by
  classical
  have _ : Nonempty G := ⟨1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat G
  refine ⟨fun n ↦ {1} ∪ (Finset.range n).image e,
    fun _ _ hmn ↦ Finset.union_subset_union_right
      (Finset.image_subset_image (Finset.range_mono hmn)),
    by simp, fun g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he g
  exact ⟨k + 1, Finset.mem_union_right _
    (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k)))⟩

private noncomputable def evalOnFinset {K G : Type*} [Field K] (E : Finset G)
    (β : MonoidAlgebra K G) : (↥(E : Set G) → K) →ₗ[K] K where
  toFun v := ∑ g ∈ E.attach, β.coeff g.1 * v g
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def evalOnFinsetDualMap {K G : Type*} [Field K] (E : Finset G) :
    MonoidAlgebra K G →ₗ[K] Module.Dual K (↥(E : Set G) → K) where
  toFun := evalOnFinset E
  map_add' α β := by
    ext v
    simp [evalOnFinset, add_mul, Finset.sum_add_distrib]
  map_smul' c α := by
    ext v
    simp [evalOnFinset, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma evalOnFinset_domRestrict {K G : Type*} [Field K] [Group G] {E : Finset G}
    {β : MonoidAlgebra K G} (hsupp : (β.coeff.support : Set G) ⊆ (E : Set G)) (x : G → K) :
    evalOnFinset E β ((E : Set G).domRestrict x) =
      (monoidAlgebraAlgEquivLinearCA K G β).1 x 1 := by
  rw [monoidAlgebraAlgEquivLinearCA_apply]
  simp only [evalOnFinset, LinearMap.coe_mk, AddHom.coe_mk, Set.domRestrict_apply,
    Finset.sum_attach E (fun g ↦ β.coeff g * x g), one_mul, Finsupp.sum]
  exact (Finset.sum_subset (Finset.coe_subset.mp hsupp) fun g _ hg ↦ by
    rw [Finsupp.notMem_support_iff.mp hg, zero_mul]).symm

private lemma evalOnFinset_restrict {K G : Type*} [Field K] {E₁ E₂ : Finset G} (hE : E₁ ⊆ E₂)
    {β : MonoidAlgebra K G} (hsupp : (β.coeff.support : Set G) ⊆ (E₁ : Set G))
    (v : ↥(E₂ : Set G) → K) :
    evalOnFinset E₁ β (fun g ↦ v ⟨g.1, hE g.2⟩) = evalOnFinset E₂ β v := by
  classical
  let x : G → K := fun g ↦ if hg : g ∈ E₂ then v ⟨g, hg⟩ else 0
  have hv₁ : (fun g : ↥(E₁ : Set G) ↦ v ⟨g.1, hE g.2⟩) = (E₁ : Set G).domRestrict x := by
    ext ⟨g, hg⟩
    have hg₂ : g ∈ E₂ := hE hg
    simp [x, hg₂, Set.domRestrict_apply]
  have hv₂ : v = (E₂ : Set G).domRestrict x := by
    ext ⟨g, hg⟩
    have hg' : g ∈ E₂ := hg
    simp [x, hg', Set.domRestrict_apply]
  rw [hv₁, hv₂]
  simp only [evalOnFinset, LinearMap.coe_mk, AddHom.coe_mk, Set.domRestrict_apply,
    Finset.sum_attach E₁ (fun g ↦ β.coeff g * x g),
    Finset.sum_attach E₂ (fun g ↦ β.coeff g * x g)]
  exact Finset.sum_subset hE fun g _ hg ↦ by
    have hns : g ∉ β.coeff.support := fun hs ↦ hg (hsupp hs)
    rw [Finsupp.notMem_support_iff.mp hns, zero_mul]

private lemma eq_of_evalOnFinset_eq {K G : Type*} [Field K] {E : Finset G}
    {α β : MonoidAlgebra K G} (hα : (α.coeff.support : Set G) ⊆ (E : Set G))
    (hβ : (β.coeff.support : Set G) ⊆ (E : Set G))
    (heq : evalOnFinset E α = evalOnFinset E β) : α = β := by
  classical
  ext g
  by_cases hg : g ∈ E
  · let δ : ↥(E : Set G) → K := fun u ↦ if u.1 = g then 1 else 0
    have hval := congr_arg (fun f : (↥(E : Set G) → K) →ₗ[K] K ↦ f δ) heq
    simp only [evalOnFinset, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_attach E (fun u ↦ α.coeff u * if u = g then 1 else 0),
      Finset.sum_attach E (fun u ↦ β.coeff u * if u = g then 1 else 0), δ] at hval
    simpa [Finset.sum_ite_eq', hg] using hval
  · have hna : g ∉ α.coeff.support := fun hs ↦ hg (hα hs)
    have hnb : g ∉ β.coeff.support := fun hs ↦ hg (hβ hs)
    rw [Finsupp.notMem_support_iff.mp hna, Finsupp.notMem_support_iff.mp hnb]

/-- **Markov-to-Hilbert lemma**: over a countable group `G`, if the annihilator linear subshift
`idealAnnihilatorSubshift Γ ⊆ K^G` of a left ideal `Γ : Ideal (MonoidAlgebra K G)` is of finite
type, then `Γ` is finitely generated as a left ideal. -/
theorem fg_ideal_of_isSFT_idealAnnihilator {K G : Type*} [Field K] [Group G] [Countable G]
    [UniformSpace K] [DiscreteTopology K] (Γ : Ideal (MonoidAlgebra K G))
    (hSFT : IsSFT (idealAnnihilatorSubshift Γ : Set (G → K))) : Γ.FG := by
  classical
  obtain ⟨E, hEmono, _, hEexh⟩ := exists_monotone_finset_exhausting_one (G := G)
  let Γseq : ℕ → Ideal (MonoidAlgebra K G) := fun n ↦
    Ideal.span {β : MonoidAlgebra K G | β ∈ Γ ∧ (β.coeff.support : Set G) ⊆ (E n : Set G)}
  have hΓle : ∀ n, Γseq n ≤ Γ := fun n ↦ Ideal.span_le.mpr fun _ hβ ↦ hβ.1
  have hΓmono : Monotone Γseq := fun _ _ hmn ↦ Ideal.span_mono fun _ hβ ↦
    ⟨hβ.1, hβ.2.trans (Finset.coe_subset.mpr (hEmono hmn))⟩
  have hΓcov : ∀ α ∈ Γ, ∃ n : ℕ, α ∈ Γseq n := fun α hα ↦ by
    let N : ℕ := α.coeff.support.sup fun g ↦ (hEexh g).choose
    refine ⟨N, Ideal.subset_span ⟨hα, fun g hg ↦ ?_⟩⟩
    exact hEmono (Finset.le_sup (f := fun g ↦ (hEexh g).choose) hg) (hEexh g).choose_spec
  let S : ℕ → LinearSubshift K G K := fun n ↦ idealAnnihilatorSubshift (Γseq n)
  have hSanti : Antitone S := fun _ _ hmn ↦ idealAnnihilatorSubshift_antitone (hΓmono hmn)
  have hSinf : (⨅ n, S n) = idealAnnihilatorSubshift Γ := by
    refine le_antisymm (fun x hx ↦ mem_idealAnnihilatorSubshift.mpr fun α hα ↦ ?_)
      (le_iInf fun n ↦ idealAnnihilatorSubshift_antitone (hΓle n))
    obtain ⟨n, hn⟩ := hΓcov α hα
    exact (mem_idealAnnihilatorSubshift.mp (LinearSubshift.mem_iInf.mp hx n)) α hn
  obtain ⟨n₀, hn₀⟩ :=
    (isSFT_iff_dcc_of_countable (idealAnnihilatorSubshift Γ)).mp hSFT S hSanti hSinf
  have hSn₀_eq : S n₀ = idealAnnihilatorSubshift Γ := by
    rw [← hSinf]
    refine le_antisymm (le_iInf fun n ↦ ?_) (iInf_le S n₀)
    rcases le_total n n₀ with hle | hge
    · exact hSanti hle
    · rw [hn₀ n hge]
  let J : Ideal (MonoidAlgebra K G) := Γseq n₀
  have hJ_eq : Γ = J := by
    refine le_antisymm (fun α hα ↦ ?_) (hΓle n₀)
    by_contra hαJ
    let m₀ : ℕ := α.coeff.support.sup fun g ↦ (hEexh g).choose
    have hα_supp : (α.coeff.support : Set G) ⊆ (E m₀ : Set G) := fun g hg ↦
      hEmono (Finset.le_sup (f := fun g ↦ (hEexh g).choose) hg) (hEexh g).choose_spec
    let V : ℕ → Type _ := fun k ↦ ↥((E (m₀ + k) : Finset G) : Set G) → K
    let Jsub : ∀ k : ℕ, Submodule K (MonoidAlgebra K G) := fun k ↦
      { carrier := {β | β ∈ J ∧ (β.coeff.support : Set G) ⊆ (E (m₀ + k) : Set G)}
        zero_mem' := ⟨J.zero_mem, by simp⟩
        add_mem' := fun ⟨h₁, hs₁⟩ ⟨h₂, hs₂⟩ ↦ ⟨J.add_mem h₁ h₂, fun g hg ↦ by
          rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
          · exact hs₁ h
          · exact hs₂ h⟩
        smul_mem' := fun c β ⟨hβ, hs⟩ ↦
          ⟨Algebra.smul_def c β ▸ J.mul_mem_left (algebraMap K (MonoidAlgebra K G) c) hβ,
            fun g hg ↦ hs (Finsupp.support_smul hg)⟩ }
    let Ksub : ∀ k : ℕ, Submodule K (Module.Dual K (V k)) := fun k ↦
      (Jsub k).map (evalOnFinsetDualMap (E (m₀ + k)))
    let W : ∀ k : ℕ, Submodule K (V k) := fun k ↦ (Ksub k).dualCoannihilator
    have hW_mem : ∀ (k : ℕ) (v : V k),
        v ∈ W k ↔ ∀ β ∈ J, (β.coeff.support : Set G) ⊆ (E (m₀ + k) : Set G) →
          evalOnFinset (E (m₀ + k)) β v = 0 := fun k v ↦ by
      simp only [W, Ksub, Submodule.mem_dualCoannihilator, Submodule.mem_map, Jsub,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      exact ⟨fun h β hβ hs ↦ h _ ⟨β, ⟨hβ, hs⟩, rfl⟩,
        fun h _ ⟨β, ⟨hβ, hs⟩, hφ⟩ ↦ hφ ▸ h β hβ hs⟩
    have hW_nonempty_diff : ∀ k : ℕ, ∃ u ∈ W k,
        evalOnFinset (E (m₀ + k)) α u ≠ 0 := fun k ↦ by
      by_contra hnone
      push Not at hnone
      have hann : evalOnFinsetDualMap (E (m₀ + k)) α ∈ (W k).dualAnnihilator :=
        (Submodule.mem_dualAnnihilator _).mpr hnone
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hann
      rcases hann with ⟨β, ⟨hβJ, hβsupp⟩, hβeq⟩
      have hα_supp_k : (α.coeff.support : Set G) ⊆ (E (m₀ + k) : Set G) :=
        hα_supp.trans (Finset.coe_subset.mpr (hEmono (Nat.le_add_right m₀ k)))
      have hEq : α = β := eq_of_evalOnFinset_eq hα_supp_k hβsupp hβeq.symm
      exact hαJ (hEq ▸ hβJ)
    let π : ∀ {i j : ℕ}, i ≤ j → V j →ₗ[K] V i := fun hij ↦
      { toFun := fun v g ↦ v ⟨g.1, hEmono (Nat.add_le_add_left hij m₀) g.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hW_map : ∀ {i j : ℕ} (hij : i ≤ j),
        Set.MapsTo (π hij) ((W j).toAffineSubspace) ((W i).toAffineSubspace) := by
      intro i j hij v hv
      change π hij v ∈ W i
      rw [hW_mem]
      intro β hβ hs
      have hsj : (β.coeff.support : Set G) ⊆ (E (m₀ + j) : Set G) :=
        hs.trans (Finset.coe_subset.mpr (hEmono (Nat.add_le_add_left hij m₀)))
      change evalOnFinset (E (m₀ + i)) β
        (fun g ↦ v ⟨g.1, hEmono (Nat.add_le_add_left hij m₀) g.2⟩) = 0
      rw [evalOnFinset_restrict (hEmono (Nat.add_le_add_left hij m₀)) hs v]
      exact (hW_mem j v).mp hv β hβ hsj
    obtain ⟨k₁, hk₁0, hk₁_stab, _⟩ := AffineSubspace.exists_image_stabilizes_of_finiteDimensional
      (fun hij ↦ (π hij).toAffineMap) (fun {_ _ _} _ _ _ ↦ rfl)
      (fun k ↦ (W k).toAffineSubspace) (fun k ↦ ⟨0, (W k).zero_mem⟩) hW_map 0
    obtain ⟨u₁, hu₁W, hu₁α⟩ := hW_nonempty_diff k₁
    let w₀ : V 0 := π hk₁0 u₁
    have hw₀_α : evalOnFinset (E (m₀ + 0)) α w₀ ≠ 0 := by
      have hres := evalOnFinset_restrict (hEmono (Nat.add_le_add_left hk₁0 m₀)) hα_supp u₁
      change evalOnFinset (E (m₀ + 0)) α (fun g ↦ u₁ ⟨g.1, _⟩) ≠ 0
      rw [hres]
      exact hu₁α
    let Z : ∀ k : ℕ, AffineSubspace K (V k) := fun k ↦
      { carrier := {v | v ∈ W k ∧ π (Nat.zero_le k) v = w₀}
        smul_vsub_vadd_mem' := fun c v₁ v₂ v₃ ⟨hw₁, hp₁⟩ ⟨hw₂, hp₂⟩ ⟨hw₃, hp₃⟩ ↦
          ⟨(W k).add_mem ((W k).smul_mem c ((W k).sub_mem hw₁ hw₂)) hw₃, by
            change π (Nat.zero_le k) (c • (v₁ - v₂) + v₃) = w₀
            rw [map_add, map_smul, map_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]⟩ }
    have hZne : ∀ k : ℕ, (Z k : Set (V k)).Nonempty := fun k ↦ by
      rcases le_total k k₁ with hle | hge
      · refine ⟨π hle u₁, hW_map hle hu₁W, rfl⟩
      · have hw₀_in : w₀ ∈ ((W k₁).toAffineSubspace).map (π hk₁0).toAffineMap :=
          ⟨u₁, hu₁W, rfl⟩
        rw [← hk₁_stab k hge] at hw₀_in
        rcases hw₀_in with ⟨v, hvW, hvp⟩
        exact ⟨v, hvW, hvp⟩
    have hZmap : ∀ {i j : ℕ} (hij : i ≤ j), Set.MapsTo (π hij) (Z j) (Z i) :=
      fun hij v ⟨hvW, hvp⟩ ↦ ⟨hW_map hij hvW, hvp⟩
    obtain ⟨c, hcZ, hcCompat⟩ := AffineSubspace.nonempty_inverseLimit_linear
      π (fun _ _ ↦ rfl) (fun {_ _ _} _ _ _ ↦ rfl) Z hZne hZmap
    let x : G → K := fun g ↦
      c ((hEexh g).choose) ⟨g, hEmono (Nat.le_add_left (hEexh g).choose m₀) (hEexh g).choose_spec⟩
    have hxAgree : ∀ k : ℕ, ((E (m₀ + k) : Finset G) : Set G).domRestrict x = c k := fun k ↦ by
      ext ⟨g, hg⟩
      let k₀ := (hEexh g).choose
      have h1 := congr_fun (hcCompat (le_max_left k k₀)) ⟨g, hg⟩
      have h2 := congr_fun (hcCompat (le_max_right k k₀))
        ⟨g, hEmono (Nat.le_add_left k₀ m₀) (hEexh g).choose_spec⟩
      exact h2.symm.trans h1
    have hxJ : x ∈ idealAnnihilatorSubshift J := by
      rw [mem_idealAnnihilatorSubshift]
      intro β hβ
      ext g
      let γ : MonoidAlgebra K G := MonoidAlgebra.single g (1 : K) * β
      have hγJ : γ ∈ J := J.mul_mem_left (MonoidAlgebra.single g 1) hβ
      let k : ℕ := γ.coeff.support.sup fun u ↦ (hEexh u).choose
      have hγ_supp : (γ.coeff.support : Set G) ⊆ (E (m₀ + k) : Set G) := fun u hu ↦
        hEmono ((Finset.le_sup (f := fun u ↦ (hEexh u).choose) hu).trans (Nat.le_add_left k m₀))
          (hEexh u).choose_spec
      have heval_eq : (monoidAlgebraAlgEquivLinearCA K G β).1 x g =
          (monoidAlgebraAlgEquivLinearCA K G γ).1 x 1 := by
        change (monoidAlgebraAlgEquivLinearCA K G β).1 x g =
          (monoidAlgebraAlgEquivLinearCA K G (MonoidAlgebra.single g (1 : K) * β)).1 x 1
        rw [map_mul]
        change (monoidAlgebraAlgEquivLinearCA K G β).1 x g =
          (monoidAlgebraAlgEquivLinearCA K G (MonoidAlgebra.single g (1 : K))).1
            ((monoidAlgebraAlgEquivLinearCA K G β).1 x) 1
        rw [monoidAlgebraAlgEquivLinearCA_single, one_mul, one_mul]
      rw [heval_eq, ← evalOnFinset_domRestrict hγ_supp x, hxAgree k]
      exact (hW_mem k (c k)).mp (hcZ k).1 γ hγJ hγ_supp
    have hxΓ : x ∈ idealAnnihilatorSubshift Γ := hSn₀_eq ▸ hxJ
    have hαx1 : (monoidAlgebraAlgEquivLinearCA K G α).1 x 1 = 0 :=
      congr_fun ((mem_idealAnnihilatorSubshift.mp hxΓ) α hα) 1
    have hc0 : c 0 = w₀ := (hcZ 0).2
    rw [← evalOnFinset_domRestrict hα_supp x,
      show (E m₀ : Set G).domRestrict x = (E (m₀ + 0) : Set G).domRestrict x from rfl,
      hxAgree 0, hc0] at hαx1
    exact hw₀_α hαx1
  let J₀ : Submodule K (MonoidAlgebra K G) :=
    { carrier := {β | β ∈ Γ ∧ (β.coeff.support : Set G) ⊆ (E n₀ : Set G)}
      zero_mem' := ⟨Γ.zero_mem, by simp⟩
      add_mem' := fun ⟨h₁, hs₁⟩ ⟨h₂, hs₂⟩ ↦ ⟨Γ.add_mem h₁ h₂, fun g hg ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
        · exact hs₁ h
        · exact hs₂ h⟩
      smul_mem' := fun c β ⟨hβ, hs⟩ ↦
        ⟨Algebra.smul_def c β ▸ Γ.mul_mem_left (algebraMap K (MonoidAlgebra K G) c) hβ,
          fun g hg ↦ hs (Finsupp.support_smul hg)⟩ }
  have hJ₀_inj : Function.Injective ((evalOnFinsetDualMap (E n₀)).comp J₀.subtype) := by
    intro ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ heq
    exact Subtype.ext (eq_of_evalOnFinset_eq h₁.2 h₂.2 heq)
  have _ : FiniteDimensional K J₀ := FiniteDimensional.of_injective _ hJ₀_inj
  obtain ⟨S, hSspan⟩ := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K J₀))
  have hS_sub : (S : Set (MonoidAlgebra K G)) ⊆ (Γ : Set (MonoidAlgebra K G)) := fun s hs ↦ by
    have hsJ₀ : s ∈ J₀ := by rw [← hSspan]; exact Submodule.subset_span hs
    exact hsJ₀.1
  have hJ₀_le : J₀ ≤ (Ideal.span (S : Set (MonoidAlgebra K G))).restrictScalars K := by
    rw [← hSspan, Submodule.span_le]
    exact fun s hs ↦ Ideal.subset_span hs
  have hΓ_eq_span : Γ = Ideal.span (S : Set (MonoidAlgebra K G)) :=
    le_antisymm (by rw [hJ_eq, Ideal.span_le]; exact fun β hβ ↦ hJ₀_le hβ)
      (Ideal.span_le.mpr hS_sub)
  exact ⟨S, hΓ_eq_span.symm⟩

end IdealAnnihilator

/-! ### Countable Noetherian group-ring characterization -/

section CountableNoether

/-- Over a countable group `G`, `G` is of `K`-linear Markov type if and only if the group algebra
`MonoidAlgebra K G` is left Noetherian. -/
theorem isLinearMarkovType_iff_isNoetherianRing_of_countable
    (K G : Type*) [Field K] [Group G] [Countable G] :
    IsLinearMarkovType K G ↔ IsNoetherianRing (MonoidAlgebra K G) := by
  constructor
  · intro hLMT
    rw [isNoetherianRing_iff_ideal_fg]
    intro Γ
    let _ : UniformSpace K := ⊥
    have _ : DiscreteUniformity K := ⟨rfl⟩
    exact fg_ideal_of_isSFT_idealAnnihilator Γ (hLMT.isSFT (idealAnnihilatorSubshift Γ))
  · intro hNoeth
    rw [isLinearMarkovType_def]
    intro d L
    let _ : UniformSpace (Fin d → K) := ⊥
    have _ : DiscreteUniformity (Fin d → K) := ⟨rfl⟩
    let eCA : LinearCA K G (Fin d → K) ≃ₐ[K] Matrix (Fin d) (Fin d) (MonoidAlgebra K G) :=
      linearCAAlgEquivMatrix (Pi.basisFun K (Fin d))
    have _ : IsNoetherianRing (LinearCA K G (Fin d → K)) :=
      isNoetherianRing_of_ringEquiv _ eCA.symm.toRingEquiv
    refine (forall_isSFT_iff_dcc_of_countable (K := K) (G := G) (A := Fin d → K)).mpr
      (fun S hSanti ↦ ?_) L
    let Γ : ℕ →o Ideal (LinearCA K G (Fin d → K)) :=
      ⟨fun n ↦ subshiftLeftIdeal (S n), fun _ _ hmn ↦ subshiftLeftIdeal_antitone (hSanti hmn)⟩
    obtain ⟨n₀, hn₀⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) Γ
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hEq := hn₀ n hn
    have hLMT := congrArg (fun I : Ideal (LinearCA K G (Fin d → K)) ↦
      caAnnihilatorSubshift (A := Fin d → K) (I : Set (LinearCA K G (Fin d → K)))) hEq
    change caAnnihilatorSubshift (subshiftLeftIdeal (S n₀) : Set (LinearCA K G (Fin d → K))) =
        caAnnihilatorSubshift (subshiftLeftIdeal (S n) : Set (LinearCA K G (Fin d → K))) at hLMT
    rw [caAnnihilatorSubshift_subshiftLeftIdeal, caAnnihilatorSubshift_subshiftLeftIdeal] at hLMT
    exact hLMT.symm

/-- Over a countable group `G`, `G` is of `K`-linear Markov type if and only if
`(MonoidAlgebra K G)ᵐᵒᵖ` is left Noetherian (i.e. `MonoidAlgebra K G` is right Noetherian). -/
theorem isLinearMarkovType_iff_isNoetherianRing_mulOpposite_of_countable
    (K G : Type*) [Field K] [Group G] [Countable G] :
    IsLinearMarkovType K G ↔ IsNoetherianRing (MonoidAlgebra K G)ᵐᵒᵖ :=
  (isLinearMarkovType_iff_isNoetherianRing_of_countable K G).trans
    MonoidAlgebra.isNoetherianRing_iff_mulOpposite

end CountableNoether

/-! ### Noetherianity of groups of `K`-linear Markov type -/

section NoetherianGroup

/-- Every subgroup `H` of a group `G` of `K`-linear Markov type is finitely generated. -/
theorem IsLinearMarkovType.forall_fg_subgroup {K G : Type*} [Field K] [Group G]
    (h : IsLinearMarkovType K G) (H : Subgroup G) : Group.FG H := by
  classical
  let _ : UniformSpace K := ⊥
  have _ : DiscreteUniformity K := ⟨rfl⟩
  let L : LinearSubshift K G K :=
    { carrier := {x : G → K | ∀ g : G, ∀ u ∈ H, x (g * u) = x g}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun {x y} hx hy g u hu ↦ by simp [hx g u hu, hy g u hu]
      smul_mem' := fun c {x} hx g u hu ↦ by simp [hx g u hu]
      isClosed' := by
        rw [show {x : G → K | ∀ g : G, ∀ u ∈ H, x (g * u) = x g} =
            ⋂ g : G, ⋂ u : H, {x : G → K | x (g * u.1) = x g} by
          ext x; simp]
        exact isClosed_iInter fun g ↦ isClosed_iInter fun u ↦
          isClosed_eq (continuous_apply (g * u.1)) (continuous_apply g)
      shift_mem' := fun k x hx g u hu ↦ by
        change x (k⁻¹ * (g * u)) = x (k⁻¹ * g)
        rw [← mul_assoc]
        exact hx (k⁻¹ * g) u hu }
  obtain ⟨D, P, hDP⟩ := h.isSFT L
  let S : Finset G := ((D ×ˢ D).image fun p ↦ p.1⁻¹ * p.2).filter (· ∈ H)
  have hSH : (S : Set G) ⊆ (H : Set G) :=
    fun s hs ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
  let H' : Subgroup G := Subgroup.closure (S : Set G)
  have hH'H : H' ≤ H := (Subgroup.closure_le _).mpr hSH
  let x : G → K := fun g ↦ if g ∈ H' then 1 else 0
  let y : G → K := fun g ↦ if g ∈ H then 1 else 0
  have hyL : y ∈ L := fun g u hu ↦ by
    change (if g * u ∈ H then (1 : K) else 0) = if g ∈ H then 1 else 0
    simp [H.mul_mem_cancel_right hu]
  have hxSFT : x ∈ sftSet (D : Set G) P := by
    rw [mem_sftSet]
    intro g
    by_cases hex : ∃ d₁ ∈ D, g * d₁ ∈ H'
    · rcases hex with ⟨d₁, hd₁D, hd₁H'⟩
      let z : G → K := shiftAct (g * d₁) y
      have hzSFT : z ∈ sftSet (D : Set G) P := hDP ▸ L.shift_mem (g * d₁) hyL
      have heq : (D : Set G).domRestrict (shiftAct g⁻¹ x) =
          (D : Set G).domRestrict (shiftAct g⁻¹ z) := by
        ext ⟨d₂, hd₂D⟩
        simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv]
        change x (g * d₂) = y ((g * d₁)⁻¹ * (g * d₂))
        have hrel : (g * d₁)⁻¹ * (g * d₂) = d₁⁻¹ * d₂ := by group
        rw [hrel]
        have hiff : g * d₂ ∈ H' ↔ d₁⁻¹ * d₂ ∈ H := by
          refine ⟨fun hd₂H' ↦ hH'H ?_, fun hdH ↦ ?_⟩
          · rw [← hrel]
            exact H'.mul_mem (H'.inv_mem hd₁H') hd₂H'
          · have hmemS : d₁⁻¹ * d₂ ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr ⟨hd₁D, hd₂D⟩, rfl⟩, hdH⟩
            have hmemH' : d₁⁻¹ * d₂ ∈ H' := Subgroup.subset_closure hmemS
            simpa [mul_assoc] using H'.mul_mem hd₁H' hmemH'
        simp [x, y, hiff]
      rw [heq]
      exact (mem_sftSet.mp hzSFT) g
    · push Not at hex
      have h0SFT : (0 : G → K) ∈ sftSet (D : Set G) P := hDP ▸ L.zero_mem
      have heq : (D : Set G).domRestrict (shiftAct g⁻¹ x) =
          (D : Set G).domRestrict (shiftAct (1 : G)⁻¹ (0 : G → K)) := by
        ext ⟨d, _⟩
        simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv, Pi.zero_apply]
        change (if g * d ∈ H' then (1 : K) else 0) = 0
        simp [hex d ‹_›]
      rw [heq]
      exact (mem_sftSet.mp h0SFT) 1
  have hxL : x ∈ L := by
    rw [← SetLike.mem_coe, hDP]
    exact hxSFT
  have hHH' : H ≤ H' := fun u hu ↦ by
    have h1 : x (1 * u) = x 1 := hxL 1 u hu
    change (if 1 * u ∈ H' then (1 : K) else 0) = if (1 : G) ∈ H' then 1 else 0 at h1
    simp only [one_mul, H'.one_mem, ↓reduceIte] at h1
    by_contra hu'
    simp only [hu', ↓reduceIte] at h1
    exact zero_ne_one h1
  have hHeq : H = H' := le_antisymm hHH' hH'H
  have hHfg : H.FG := (Subgroup.fg_iff H).mpr ⟨(S : Set G), hHeq.symm, S.finite_toSet⟩
  exact (Group.fg_iff_subgroup_fg H).mpr hHfg

/-- Every group `G` of `K`-linear Markov type is Noetherian (satisfies the ascending chain
condition on subgroups `WellFoundedGT (Subgroup G)`). -/
theorem IsLinearMarkovType.wellFoundedGT_subgroup {K G : Type*} [Field K] [Group G]
    (h : IsLinearMarkovType K G) : WellFoundedGT (Subgroup G) := by
  classical
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  let Hinf : Subgroup G := ⨆ n : ℕ, a n
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff Hinf).mp
    ((Group.fg_iff_subgroup_fg Hinf).mp (h.forall_fg_subgroup Hinf))
  have hmem : ∀ s ∈ S, ∃ n : ℕ, s ∈ a n := fun s hs ↦ by
    have hsInf : s ∈ (Hinf : Set G) := hS ▸ Subgroup.subset_closure hs
    rw [Subgroup.coe_iSup_of_directed a.monotone.directed_le] at hsInf
    exact Set.mem_iUnion.mp hsInf
  choose idx hidx using hmem
  let F : Finset G := hSfin.toFinset
  let N : ℕ := F.sup fun x ↦ if hx : x ∈ S then idx x hx else 0
  refine ⟨N, fun m hm ↦ le_antisymm (a.monotone hm) ?_⟩
  have hHinf : Hinf ≤ a N := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    have hle : idx s hs ≤ N := by
      have := Finset.le_sup (f := fun x ↦ if hx : x ∈ S then idx x hx else 0)
        (hSfin.mem_toFinset.mpr hs)
      simpa [hs] using this
    exact a.monotone hle (hidx s hs)
  exact (le_iSup a m).trans hHinf

/-- Every group `G` of `K`-linear Markov type is finitely generated. -/
theorem IsLinearMarkovType.fg {K G : Type*} [Field K] [Group G]
    (h : IsLinearMarkovType K G) : Group.FG G :=
  Group.fg_def.mpr ((Group.fg_iff_subgroup_fg (⊤ : Subgroup G)).mp (h.forall_fg_subgroup ⊤))

/-- Every group `G` of `K`-linear Markov type is countable. -/
theorem IsLinearMarkovType.countable {K G : Type*} [Field K] [Group G]
    (h : IsLinearMarkovType K G) : Countable G := by
  have _ : Group.FG G := h.fg
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG G›
  let ψ : List (α × Bool) → G := fun l ↦ φ (FreeGroup.mk l)
  have hψ : Function.Surjective ψ := fun g ↦ by
    obtain ⟨w, rfl⟩ := hφ g
    obtain ⟨l, rfl⟩ := Quot.exists_rep w
    exact ⟨l, rfl⟩
  exact hψ.countable

end NoetherianGroup

/-! ### Full group-ring equivalence, Philip Hall's Markov corollary, and witnesses -/

section FullCharacterization

/-- **Characterization of groups of `K`-linear Markov type**: for an arbitrary group `G` and
field `K`, `G` is of `K`-linear Markov type if and only if `MonoidAlgebra K G` is left
Noetherian. -/
theorem isLinearMarkovType_iff_isNoetherianRing (K G : Type*) [Field K] [Group G] :
    IsLinearMarkovType K G ↔ IsNoetherianRing (MonoidAlgebra K G) :=
  ⟨fun h ↦ have _ : Countable G := h.countable
    (isLinearMarkovType_iff_isNoetherianRing_of_countable K G).mp h,
   fun _ ↦ have _ : Countable G := MonoidAlgebra.countable_of_isNoetherianRing (R := K)
    (isLinearMarkovType_iff_isNoetherianRing_of_countable K G).mpr inferInstance⟩

/-- Right-Noetherian version: for an arbitrary group `G` and field `K`, `G` is of `K`-linear Markov
type if and only if `(MonoidAlgebra K G)ᵐᵒᵖ` is left Noetherian. -/
theorem isLinearMarkovType_iff_isNoetherianRing_mulOpposite (K G : Type*) [Field K] [Group G] :
    IsLinearMarkovType K G ↔ IsNoetherianRing (MonoidAlgebra K G)ᵐᵒᵖ :=
  (isLinearMarkovType_iff_isNoetherianRing K G).trans MonoidAlgebra.isNoetherianRing_iff_mulOpposite

/-- **Philip Hall's theorem (Markov form)**: every virtually polycyclic group is of `K`-linear
Markov type over every field `K`. -/
theorem isLinearMarkovType_of_isVirtuallyPolycyclic (K G : Type*) [Field K] [Group G]
    [Group.IsVirtuallyPolycyclic G] : IsLinearMarkovType K G :=
  (isLinearMarkovType_iff_isNoetherianRing K G).mpr
    MonoidAlgebra.isNoetherianRing_of_isVirtuallyPolycyclic

/-- Every polycyclic group is of `K`-linear Markov type over every field `K`. -/
theorem isLinearMarkovType_of_isPolycyclic (K G : Type*) [Field K] [Group G]
    [Group.IsPolycyclic G] : IsLinearMarkovType K G :=
  isLinearMarkovType_of_isVirtuallyPolycyclic K G

/-- The finitely generated free abelian group `Fin d → Multiplicative ℤ` is of `K`-linear Markov
type over every field `K`. -/
theorem isLinearMarkovType_pi_multiplicative_int (K : Type*) [Field K] (d : ℕ) :
    IsLinearMarkovType K (Fin d → Multiplicative ℤ) :=
  isLinearMarkovType_of_isPolycyclic K (Fin d → Multiplicative ℤ)

/-- The infinite dihedral group `DihedralGroup 0` is of `K`-linear Markov type over every field
`K`. -/
theorem isLinearMarkovType_dihedralGroup_zero (K : Type*) [Field K] :
    IsLinearMarkovType K (DihedralGroup 0) :=
  isLinearMarkovType_of_isPolycyclic K (DihedralGroup 0)

/-- The nonabelian free group `FreeGroup (Fin 2)` is not of `K`-linear Markov type over any field
`K`. -/
theorem not_isLinearMarkovType_freeGroup_fin_two (K : Type*) [Field K] :
    ¬ IsLinearMarkovType K (FreeGroup (Fin 2)) :=
  fun h ↦ Group.not_wellFoundedGT_subgroup_freeGroup_fin_two h.wellFoundedGT_subgroup

end FullCharacterization

/-! ### Closure properties, alternative inductive proof, and virtually solvable TFAE -/

section ClosureProperties

/-- **Finite-extension permanence**: if `H ≤ G` has finite index (not assumed normal) and `H` is
of `K`-linear Markov type, then `G` is of `K`-linear Markov type. -/
theorem isLinearMarkovType_of_finiteIndex {K G : Type*} [Field K] [Group G]
    (H : Subgroup G) [H.FiniteIndex] (hH : IsLinearMarkovType K H) :
    IsLinearMarkovType K G := by
  classical
  rw [isLinearMarkovType_def]
  intro d L
  let _ : UniformSpace (Fin d → K) := ⊥
  have _ : DiscreteUniformity (Fin d → K) := ⟨rfl⟩
  let T := G ⧸ H
  let _ : Finite T := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype T := Fintype.ofFinite T
  let B := T → Fin d → K
  let uB : UniformSpace B := ⊥
  let _ : UniformSpace B := uB
  have _ : DiscreteUniformity B := ⟨rfl⟩
  let rep : T → G := fun c ↦ (Quotient.out c)⁻¹
  have hrep_mem : ∀ g : G, g * (rep ((g⁻¹ : G) : T))⁻¹ ∈ H := fun g ↦ by
    simp only [rep, inv_inv]
    have hq : ((g⁻¹ : G) : T) = ((Quotient.out ((g⁻¹ : G) : T) : G) : T) :=
      (QuotientGroup.out_eq' _).symm
    have hmem := QuotientGroup.eq.mp hq
    rwa [inv_inv] at hmem
  have hrep_coset : ∀ (h : H) (c : T), (((h.1 * rep c)⁻¹ : G) : T) = c := fun h c ↦ by
    rw [mul_inv_rev]
    have heq : (((rep c)⁻¹ * h.1⁻¹ : G) : T) = (((rep c)⁻¹ : G) : T) :=
      QuotientGroup.eq.mpr (by simp [mul_assoc])
    rw [heq]
    simp [rep]
  let eG : H × T ≃ G :=
    { toFun := fun p ↦ p.1.1 * rep p.2
      invFun := fun g ↦ (⟨g * (rep ((g⁻¹ : G) : T))⁻¹, hrep_mem g⟩, ((g⁻¹ : G) : T))
      left_inv := fun ⟨h, c⟩ ↦ by
        ext
        · dsimp
          rw [hrep_coset h c]
          simp [mul_assoc]
        · exact hrep_coset h c
      right_inv := fun g ↦ by simp }
  let φ : (G → Fin d → K) ≃ₗ[K] (H → B) :=
    { toFun := fun x h c ↦ x (h.1 * rep c)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y g ↦ y (eG.symm g).1 (eG.symm g).2
      left_inv := fun x ↦ funext fun g ↦ by
        change x (eG (eG.symm g)) = x g
        rw [eG.apply_symm_apply]
      right_inv := fun y ↦ funext fun h ↦ funext fun c ↦ by
        change y (eG.symm (eG (h, c))).1 (eG.symm (eG (h, c))).2 = y h c
        rw [eG.symm_apply_apply] }
  let L' : LinearSubshift K H B :=
    { carrier := φ.symm ⁻¹' (L : Set (G → Fin d → K))
      zero_mem' := by
        change φ.symm 0 ∈ L
        rw [map_zero]
        exact L.zero_mem
      add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by
        change φ.symm (y₁ + y₂) ∈ L
        rw [map_add]
        exact L.add_mem h₁ h₂
      smul_mem' := fun c {y} hy ↦ by
        change φ.symm (c • y) ∈ L
        rw [map_smul]
        exact L.smul_mem c hy
      isClosed' := by
        have hdiscB : @DiscreteTopology B uB.toTopologicalSpace :=
          @DiscreteUniformity.instDiscreteTopology B uB inferInstance
        have hcont : @Continuous (H → B) (G → Fin d → K)
            (@Pi.topologicalSpace H (fun _ ↦ B) fun _ ↦ uB.toTopologicalSpace)
            inferInstance ⇑φ.symm := by
          refine @continuous_pi (H → B) G (fun _ ↦ Fin d → K)
            (@Pi.topologicalSpace H (fun _ ↦ B) fun _ ↦ uB.toTopologicalSpace)
            (fun _ ↦ inferInstance) _ fun g ↦ ?_
          have h1 : @Continuous (H → B) B
              (@Pi.topologicalSpace H (fun _ ↦ B) fun _ ↦ uB.toTopologicalSpace)
              uB.toTopologicalSpace (fun p ↦ p (eG.symm g).1) :=
            @continuous_apply H (fun _ ↦ B) (fun _ ↦ uB.toTopologicalSpace) (eG.symm g).1
          have h2 : @Continuous B (Fin d → K) uB.toTopologicalSpace inferInstance
              (fun b : B ↦ b (eG.symm g).2) :=
            @continuous_of_discreteTopology B uB.toTopologicalSpace hdiscB (Fin d → K)
              inferInstance (fun b : B ↦ b (eG.symm g).2)
          exact @Continuous.comp (H → B) B (Fin d → K)
            (@Pi.topologicalSpace H (fun _ ↦ B) fun _ ↦ uB.toTopologicalSpace)
            uB.toTopologicalSpace inferInstance _ _ h2 h1
        exact (@continuous_iff_isClosed (H → B) (G → Fin d → K)
          (@Pi.topologicalSpace H (fun _ ↦ B) fun _ ↦ uB.toTopologicalSpace)
          inferInstance ⇑φ.symm).mp hcont _ L.isClosed
      shift_mem' := fun k y hy ↦ by
        change φ.symm (shiftAct k y) ∈ L
        have hshift : φ.symm (shiftAct k y) = shiftAct k.1 (φ.symm y) := by
          apply φ.injective
          ext h c i
          have hl : φ (φ.symm (shiftAct k y)) = shiftAct k y := φ.apply_symm_apply _
          have hr : φ (shiftAct k.1 (φ.symm y)) h c i =
              (shiftAct k.1 (φ.symm y)) (h.1 * rep c) i := rfl
          rw [hl, hr, shiftAct_apply, shiftAct_apply, ← mul_assoc]
          have hmul : φ (φ.symm y) (k⁻¹ * h) c i = y (k⁻¹ * h) c i :=
            congr_fun (congr_fun (congr_fun (φ.apply_symm_apply y) (k⁻¹ * h)) c) i
          simpa [φ] using hmul.symm
        rw [hshift]
        exact L.shift_mem k.1 hy }
  obtain ⟨DH, PH, hPH⟩ := hH.isSFT L'
  let D : Finset G := (DH ×ˢ Finset.univ).image fun p ↦ p.1.1 * rep p.2
  have heD : ∀ g ∈ D, (eG.symm g).1 ∈ DH := fun g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨⟨h, c⟩, hhc, rfl⟩
    have hmem : h ∈ DH := (Finset.mem_product.mp hhc).1
    have heq : eG.symm (h.1 * rep c) = (h, c) := eG.symm_apply_apply (h, c)
    rw [heq]
    exact hmem
  let ψ : (↥(D : Set G) → Fin d → K) ≃ₗ[K] (↥(DH : Set H) → B) :=
    { toFun := fun p h c ↦ p ⟨h.1.1 * rep c, Finset.mem_image.mpr
        ⟨(h.1, c), Finset.mem_product.mpr ⟨h.2, Finset.mem_univ c⟩, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun q g ↦ q ⟨(eG.symm g.1).1, heD g.1 g.2⟩ (eG.symm g.1).2
      left_inv := fun p ↦ funext fun ⟨g, hg⟩ ↦ by
        have happ : (⟨(eG.symm g).1.1 * rep (eG.symm g).2,
            Finset.mem_image.mpr ⟨((eG.symm g).1, (eG.symm g).2),
              Finset.mem_product.mpr ⟨heD g hg, Finset.mem_univ _⟩, rfl⟩⟩ : ↥(D : Set G)) =
            ⟨g, hg⟩ := Subtype.ext (eG.apply_symm_apply g)
        exact congr_arg p happ
      right_inv := fun q ↦ funext fun ⟨h, hh⟩ ↦ funext fun c ↦ by
        have heq : eG.symm (h.1 * rep c) = (h, c) := eG.symm_apply_apply (h, c)
        simp [heq] }
  let P : Set (↥(D : Set G) → Fin d → K) := ψ ⁻¹' PH
  refine ⟨D, P, ?_⟩
  ext x
  have hcompat : ∀ (h : H) (c : T),
      (DH : Set H).domRestrict (shiftAct h (φ (shiftAct (rep c) x))) =
        ψ ((D : Set G).domRestrict (shiftAct (h.1 * rep c) x)) := fun h c ↦ by
    ext ⟨k, hk⟩ c'
    simp only [ψ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Set.domRestrict_apply,
      shiftAct_apply, φ, mul_inv_rev, Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc]
  have h1 : x ∈ L ↔ ∀ c : T, φ (shiftAct (rep c) x) ∈ L' := by
    refine ⟨fun hx c ↦ ?_, fun hx ↦ ?_⟩
    · change φ.symm (φ (shiftAct (rep c) x)) ∈ L
      rw [φ.symm_apply_apply]
      exact L.shift_mem (rep c) hx
    · have hmem := hx ((1 : G) : T)
      change φ.symm (φ (shiftAct (rep ((1 : G) : T)) x)) ∈ L at hmem
      rw [φ.symm_apply_apply] at hmem
      simpa using L.shift_mem (rep ((1 : G) : T))⁻¹ hmem
  have h2 : (∀ c : T, φ (shiftAct (rep c) x) ∈ L') ↔
      ∀ (c : T) (h : H), ψ ((D : Set G).domRestrict (shiftAct (h.1 * rep c) x)) ∈ PH := by
    refine forall_congr' fun c ↦ ?_
    rw [← SetLike.mem_coe, hPH, mem_sftSet]
    refine ⟨fun hx h ↦ ?_, fun hx h ↦ ?_⟩
    · have hh := hx h⁻¹
      rw [inv_inv, hcompat h c] at hh
      exact hh
    · have hh := hx h⁻¹
      rw [hcompat h⁻¹ c]
      simpa using hh
  have h3 : (∀ (c : T) (h : H),
      ψ ((D : Set G).domRestrict (shiftAct (h.1 * rep c) x)) ∈ PH) ↔
      x ∈ sftSet (D : Set G) P := by
    rw [mem_sftSet]
    refine ⟨fun hx g ↦ ?_, fun hx c h ↦ ?_⟩
    · have hg := hx (eG.symm g⁻¹).2 (eG.symm g⁻¹).1
      have heqg : (eG.symm g⁻¹).1.1 * rep (eG.symm g⁻¹).2 = g⁻¹ := eG.apply_symm_apply g⁻¹
      rwa [heqg] at hg
    · have hh := hx (h.1 * rep c)⁻¹
      simpa [P] using hh
  exact (h1.trans h2).trans h3

/-- **Cyclic-extension permanence**: if `H` is a normal subgroup of `G` with cyclic quotient
`G ⧸ H` and `H` is of `K`-linear Markov type, then `G` is of `K`-linear Markov type. -/
theorem isLinearMarkovType_of_normal_isCyclic_quotient {K G : Type*} [Field K] [Group G]
    (H : Subgroup G) [H.Normal] [IsCyclic (G ⧸ H)] (hH : IsLinearMarkovType K H) :
    IsLinearMarkovType K G := by
  rw [isLinearMarkovType_iff_isNoetherianRing] at hH ⊢
  exact MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient H

/-- **Subgroup permanence**: every subgroup `H` of a group `G` of `K`-linear Markov type is of
`K`-linear Markov type. -/
theorem IsLinearMarkovType.subgroup {K G : Type*} [Field K] [Group G]
    (H : Subgroup G) (hG : IsLinearMarkovType K G) : IsLinearMarkovType K H := by
  classical
  rw [isLinearMarkovType_def]
  intro d L
  let _ : UniformSpace (Fin d → K) := ⊥
  have _ : DiscreteUniformity (Fin d → K) := ⟨rfl⟩
  let Lext : LinearSubshift K G (Fin d → K) :=
    { carrier := {x : G → Fin d → K | ∀ g : G, (fun h : H ↦ shiftAct g⁻¹ x h.1) ∈ L}
      zero_mem' := fun _ ↦ L.zero_mem
      add_mem' := fun {x y} hx hy g ↦ L.add_mem (hx g) (hy g)
      smul_mem' := fun c {x} (hx : ∀ g : G, (fun h : H ↦ shiftAct g⁻¹ x h.1) ∈ L) g ↦
        L.smul_mem c (hx g)
      isClosed' := by
        rw [show {x : G → Fin d → K | ∀ g : G, (fun h : H ↦ shiftAct g⁻¹ x h.1) ∈ L} =
            ⋂ g : G, (fun x : G → Fin d → K ↦ fun h : H ↦ shiftAct g⁻¹ x h.1) ⁻¹'
              (L : Set (H → Fin d → K)) by
          ext x; simp]
        exact isClosed_iInter fun g ↦ L.isClosed.preimage
          (continuous_pi fun h ↦ by simpa [shiftAct_apply] using continuous_apply (g * h.1))
      shift_mem' := fun k x hx g ↦ by
        have heq : (fun h : H ↦ shiftAct g⁻¹ (shiftAct k x) h.1) =
            (fun h : H ↦ shiftAct (k⁻¹ * g)⁻¹ x h.1) := by
          ext h
          simp [shiftAct_apply, mul_assoc]
        change (fun h : H ↦ shiftAct g⁻¹ (shiftAct k x) h.1) ∈ L
        rw [heq]
        exact hx (k⁻¹ * g) }
  obtain ⟨D, P, hDP⟩ := hG.isSFT Lext
  let DH : Finset H := (D.image (·⁻¹) * D).subtype (· ∈ H)
  let PH : Set (↥(DH : Set H) → Fin d → K) := patternSet (L : Set (H → Fin d → K)) (DH : Set H)
  let ext0 : (H → Fin d → K) → (G → Fin d → K) := fun y g ↦ if hg : g ∈ H then y ⟨g, hg⟩ else 0
  have hext0_mem : ∀ y, y ∈ L ↔ ext0 y ∈ Lext := fun y ↦ by
    refine ⟨fun hy g ↦ ?_, fun hy ↦ ?_⟩
    · by_cases hg : g ∈ H
      · have heq : (fun h : H ↦ shiftAct g⁻¹ (ext0 y) h.1) = shiftAct (⟨g, hg⟩ : H)⁻¹ y := by
          ext h i
          have hgh : g * h.1 ∈ H := H.mul_mem hg h.2
          simp [ext0, hgh, shiftAct_apply]
          rfl
        change (fun h : H ↦ shiftAct g⁻¹ (ext0 y) h.1) ∈ L
        rw [heq]
        exact L.shift_mem _ hy
      · have heq : (fun h : H ↦ shiftAct g⁻¹ (ext0 y) h.1) = 0 := by
          ext h
          have hgh : g * h.1 ∉ H := fun hm ↦ hg (by simpa using H.mul_mem hm (H.inv_mem h.2))
          simp [ext0, hgh, shiftAct_apply]
        change (fun h : H ↦ shiftAct g⁻¹ (ext0 y) h.1) ∈ L
        rw [heq]
        exact L.zero_mem
    · have h1 := hy 1
      have heq : (fun h : H ↦ shiftAct (1 : G)⁻¹ (ext0 y) h.1) = y := by
        ext ⟨h, hh⟩
        simp [ext0, hh, shiftAct_apply]
      rwa [heq] at h1
  refine ⟨DH, PH, ?_⟩
  ext y
  refine ⟨fun hy h ↦ ⟨shiftAct h⁻¹ y, L.shift_mem h⁻¹ hy, rfl⟩, fun hy ↦ ?_⟩
  rw [SetLike.mem_coe, hext0_mem, ← SetLike.mem_coe, hDP, mem_sftSet]
  intro g
  by_cases hex : ∃ d₀ ∈ D, g * d₀ ∈ H
  · rcases hex with ⟨d₀, hd₀D, hd₀H⟩
    let h₀ : H := ⟨g * d₀, hd₀H⟩
    rcases hy h₀ with ⟨z, hzL, hzEq⟩
    let w : G → Fin d → K := shiftAct d₀ (ext0 z)
    have hwSFT : w ∈ sftSet (D : Set G) P := by
      rw [← hDP]
      exact Lext.shift_mem d₀ ((hext0_mem z).mp hzL)
    have heq : (D : Set G).domRestrict (shiftAct g⁻¹ (ext0 y)) =
        (D : Set G).domRestrict (shiftAct (1 : G)⁻¹ w) := by
      ext ⟨d, hdD⟩ i
      simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv, one_mul, w]
      have hrel : g * d = h₀.1 * (d₀⁻¹ * d) := by simp [h₀, mul_assoc]
      have hiff : g * d ∈ H ↔ d₀⁻¹ * d ∈ H := by
        rw [hrel]
        exact ⟨fun hm ↦ by simpa [mul_assoc] using H.mul_mem (H.inv_mem h₀.2) hm,
          fun hm ↦ H.mul_mem h₀.2 hm⟩
      by_cases hdH : d₀⁻¹ * d ∈ H
      · have hgdH : g * d ∈ H := hiff.mpr hdH
        let u : H := ⟨d₀⁻¹ * d, hdH⟩
        have huDH : u ∈ DH := by
          rw [Finset.mem_subtype]
          exact Finset.mul_mem_mul (Finset.mem_image.mpr ⟨d₀, hd₀D, rfl⟩) hdD
        have hz_val := congr_fun (congr_fun hzEq ⟨u, huDH⟩) i
        simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv] at hz_val
        have hu_eq : h₀ * u = ⟨g * d, hgdH⟩ := Subtype.ext hrel.symm
        simp only [ext0, hgdH, ↓reduceDIte, hdH]
        change y ⟨g * d, hgdH⟩ i = z u i
        rw [hz_val, hu_eq]
      · have hgdH : g * d ∉ H := fun hm ↦ hdH (hiff.mp hm)
        simp [ext0, hgdH, hdH]
    rw [heq]
    exact (mem_sftSet.mp hwSFT) 1
  · push Not at hex
    have h0SFT : (0 : G → Fin d → K) ∈ sftSet (D : Set G) P := hDP ▸ Lext.zero_mem
    have heq : (D : Set G).domRestrict (shiftAct g⁻¹ (ext0 y)) =
        (D : Set G).domRestrict (shiftAct (1 : G)⁻¹ (0 : G → Fin d → K)) := by
      ext ⟨d, hdD⟩
      simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv, Pi.zero_apply]
      simp [ext0, hex d hdD]
    rw [heq]
    exact (mem_sftSet.mp h0SFT) 1

/-- **Surjective-image permanence**: every surjective homomorphic image `Q` of a group `G` of
`K`-linear Markov type is of `K`-linear Markov type. -/
theorem IsLinearMarkovType.of_surjective {K G Q : Type*} [Field K] [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (hG : IsLinearMarkovType K G) :
    IsLinearMarkovType K Q := by
  classical
  rw [isLinearMarkovType_def]
  intro d L
  let _ : UniformSpace (Fin d → K) := ⊥
  have _ : DiscreteUniformity (Fin d → K) := ⟨rfl⟩
  let s : Q → G := Function.surjInv hf
  have hs : ∀ q, f (s q) = q := Function.surjInv_eq hf
  let LG : LinearSubshift K G (Fin d → K) :=
    { carrier := {y : G → Fin d → K | ∃ x ∈ L, y = x ∘ f}
      zero_mem' := ⟨0, L.zero_mem, rfl⟩
      add_mem' := fun ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ ↦
        ⟨x₁ + x₂, L.add_mem hx₁ hx₂, by rw [hy₁, hy₂]; rfl⟩
      smul_mem' := fun c _ ⟨x, hx, hy⟩ ↦ ⟨c • x, L.smul_mem c hx, by rw [hy]; rfl⟩
      isClosed' := by
        have hcar : {y : G → Fin d → K | ∃ x ∈ L, y = x ∘ f} =
            (⋂ g₁ : G, ⋂ g₂ : G, ⋂ (_ : f g₁ = f g₂), {y : G → Fin d → K | y g₁ = y g₂}) ∩
              (fun y : G → Fin d → K ↦ fun q : Q ↦ y (s q)) ⁻¹' (L : Set (Q → Fin d → K)) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
            SetLike.mem_coe]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, hxL, rfl⟩
            refine ⟨fun g₁ g₂ hfg ↦ by simp [hfg], ?_⟩
            simpa [Function.comp_def, hs] using hxL
          · rintro ⟨hfib, hxL⟩
            refine ⟨fun q ↦ y (s q), hxL, funext fun g ↦ ?_⟩
            exact hfib g (s (f g)) (hs (f g)).symm
        rw [hcar]
        refine IsClosed.inter
          (isClosed_iInter fun g₁ ↦ isClosed_iInter fun g₂ ↦ isClosed_iInter fun _ ↦
            isClosed_eq (continuous_apply g₁) (continuous_apply g₂))
          (L.isClosed.preimage (continuous_pi fun q ↦ continuous_apply (s q)))
      shift_mem' := fun g _ ⟨x, hxL, hy⟩ ↦
        ⟨shiftAct (f g) x, L.shift_mem (f g) hxL, funext fun h ↦ by
          simp [hy, shiftAct_apply, map_mul, map_inv]⟩ }
  obtain ⟨D, P, hDP⟩ := hG.isSFT LG
  let DQ : Finset Q := D.image f
  let PQ : Set (↥(DQ : Set Q) → Fin d → K) := patternSet (L : Set (Q → Fin d → K)) (DQ : Set Q)
  refine ⟨DQ, PQ, ?_⟩
  ext x
  refine ⟨fun hx q ↦ ⟨shiftAct q⁻¹ x, L.shift_mem q⁻¹ hx, rfl⟩, fun hx ↦ ?_⟩
  have hcomp : x ∘ f ∈ LG := by
    rw [← SetLike.mem_coe, hDP, mem_sftSet]
    intro g
    rcases hx (f g) with ⟨z, hzL, hzEq⟩
    have hzSFT : z ∘ f ∈ sftSet (D : Set G) P := hDP ▸ ⟨z, hzL, rfl⟩
    have heq : (D : Set G).domRestrict (shiftAct g⁻¹ (x ∘ f)) =
        (D : Set G).domRestrict (shiftAct (1 : G)⁻¹ (z ∘ f)) := by
      ext ⟨d, hdD⟩
      simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv, one_mul, Function.comp_apply,
        map_mul]
      have hfd : f d ∈ DQ := Finset.mem_image_of_mem f hdD
      have hval := congr_fun hzEq ⟨f d, hfd⟩
      simp only [Set.domRestrict_apply, shiftAct_apply, inv_inv] at hval
      exact (congr_fun hval _).symm
    rw [heq]
    exact (mem_sftSet.mp hzSFT) 1
  rcases hcomp with ⟨z, hzL, hzf⟩
  have hxz : x = z := funext fun q ↦ by
    obtain ⟨g, rfl⟩ := hf q
    exact congr_fun hzf g
  exact hxz ▸ hzL

/-- **Quotient permanence**: every quotient `G ⧸ H` of a group `G` of `K`-linear Markov type by a
normal subgroup `H` is of `K`-linear Markov type. -/
theorem IsLinearMarkovType.quotient {K G : Type*} [Field K] [Group G]
    (H : Subgroup G) [H.Normal] (hG : IsLinearMarkovType K G) :
    IsLinearMarkovType K (G ⧸ H) :=
  hG.of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)

/-- Invariance of `IsLinearMarkovType` under group isomorphism. -/
theorem isLinearMarkovType_congr {K G₁ G₂ : Type*} [Field K] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : IsLinearMarkovType K G₁ ↔ IsLinearMarkovType K G₂ :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
   fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Bundled closure properties of the class of groups of `K`-linear Markov type under subgroups,
quotients, finite extensions, and cyclic extensions. -/
theorem isLinearMarkovType_closure_properties (K : Type*) [Field K] :
    (∀ {G : Type*} [Group G] (H : Subgroup G),
      IsLinearMarkovType K G → IsLinearMarkovType K H) ∧
    (∀ {G : Type*} [Group G] (H : Subgroup G) [H.Normal],
      IsLinearMarkovType K G → IsLinearMarkovType K (G ⧸ H)) ∧
    (∀ {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex],
      IsLinearMarkovType K H → IsLinearMarkovType K G) ∧
    (∀ {G : Type*} [Group G] (H : Subgroup G) [H.Normal] [IsCyclic (G ⧸ H)],
      IsLinearMarkovType K H → IsLinearMarkovType K G) :=
  ⟨fun H h ↦ h.subgroup H,
   fun H _ h ↦ h.quotient H,
   fun H _ h ↦ isLinearMarkovType_of_finiteIndex H h,
   fun H _ _ h ↦ isLinearMarkovType_of_normal_isCyclic_quotient H h⟩

/-- Base case of the inductive proof: every trivial (subsingleton) group is of `K`-linear Markov
type over every field `K`. -/
theorem isLinearMarkovType_of_subsingleton (K G : Type*) [Field K] [Group G] [Subsingleton G] :
    IsLinearMarkovType K G := by
  rw [isLinearMarkovType_def]
  intro d L
  let _ : UniformSpace (Fin d → K) := ⊥
  refine ⟨({1} : Finset G), patternSet (L : Set (G → Fin d → K)) (({1} : Finset G) : Set G), ?_⟩
  ext x
  refine ⟨fun hx g ↦ ⟨shiftAct g⁻¹ x, L.shift_mem g⁻¹ hx, rfl⟩, fun hx ↦ ?_⟩
  rcases hx 1 with ⟨y, hyL, hyEq⟩
  have hxy : x = y := funext fun g ↦ by
    have hg1 : g = 1 := Subsingleton.elim g 1
    subst hg1
    simpa [Set.domRestrict_apply, shiftAct_apply] using
      (congr_fun hyEq ⟨1, Finset.mem_singleton_self 1⟩).symm
  exact hxy ▸ hyL

/-- Inductive proof along a polycyclic series (Remark 6.6) that every polycyclic group is of
`K`-linear Markov type. Note: the cyclic-quotient extension step
(`isLinearMarkovType_of_normal_isCyclic_quotient`, Lemma 6.3) is proved here via Theorem 1.3 and
the cyclic-quotient group-ring Hilbert basis step
(`MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient`), rather than the purely
symbolic-dynamics argument of Lemma 6.3 in the paper. -/
theorem isLinearMarkovType_of_isPolycyclic_inductive (K G : Type*) [Field K] [Group G]
    [Group.IsPolycyclic G] : IsLinearMarkovType K G := by
  obtain ⟨r, S, hS⟩ := Group.IsPolycyclic.exists_isPolycyclicSeries (G := G)
  have hind : ∀ (k : ℕ) (hk : k ≤ r),
      IsLinearMarkovType K ↥(S ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have _ : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr hS.bot_eq).toEquiv.subsingleton
      exact isLinearMarkovType_of_subsingleton K ↥(S 0)
    | succ k ih =>
      intro hk
      let i : Fin r := ⟨k, hk⟩
      have hprev : IsLinearMarkovType K ↥(S i.castSucc) := ih (Nat.le_of_lt hk)
      let N : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have hNN : N.Normal := hS.normal_subgroupOf i
      have hNC : IsCyclic (↥(S i.succ) ⧸ N) := hS.isCyclic_quotient i
      let eN : ↥N ≃* ↥(S i.castSucc) := Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i)
      have hN : IsLinearMarkovType K ↥N := (isLinearMarkovType_congr eN).mpr hprev
      exact isLinearMarkovType_of_normal_isCyclic_quotient N hN
  have htop : IsLinearMarkovType K ↥(S (Fin.last r)) := hind r le_rfl
  let eTop : ↥(S (Fin.last r)) ≃* G :=
    (MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv
  exact (isLinearMarkovType_congr eTop).mp htop

/-- Inductive proof along a polycyclic series and a finite-index extension (Remark 6.6) that every
virtually polycyclic group is of `K`-linear Markov type (using Lemma 6.2 and Lemma 6.3, where
Lemma 6.3 goes via Theorem 1.3 and `MonoidAlgebra.isNoetherianRing_of_normal_isCyclic_quotient`).
-/
theorem isLinearMarkovType_of_isVirtuallyPolycyclic_inductive (K G : Type*) [Field K] [Group G]
    [Group.IsVirtuallyPolycyclic G] : IsLinearMarkovType K G := by
  obtain ⟨H, _, _⟩ := Group.IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  exact isLinearMarkovType_of_finiteIndex H (isLinearMarkovType_of_isPolycyclic_inductive K H)

/-- For any virtually solvable group `G` and field `K`, the following are equivalent:
(a) `G` is of `K`-linear Markov type;
(b) `G` is Noetherian (`WellFoundedGT (Subgroup G)`);
(c) `G` is virtually polycyclic. -/
theorem tfae_isLinearMarkovType_of_isVirtuallySolvable (K G : Type*) [Field K] [Group G]
    [Group.IsVirtuallySolvable G] :
    List.TFAE
      [IsLinearMarkovType K G, WellFoundedGT (Subgroup G), Group.IsVirtuallyPolycyclic G] := by
  tfae_have 1 → 2 := IsLinearMarkovType.wellFoundedGT_subgroup
  tfae_have 2 → 3 := Group.isVirtuallyPolycyclic_iff_wellFoundedGT_of_isVirtuallySolvable.mpr
  tfae_have 3 → 1 := fun _ ↦ isLinearMarkovType_of_isVirtuallyPolycyclic K G
  tfae_finish

end ClosureProperties

end

end Papers.arxiv_2011_14191
