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

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2003_01528.SpecialSubspaces
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Orbit-Stabilizer Decomposition for Special $\mathbf{CP}^2$ Orbits

Formalizes the $\mathcal{S}_8$ action on subspaces of $\mathcal{H}_x$, general block-partition
orbit-stabilizer machinery, and Table 2.2 (`action.tex:192-227`) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard Lean
axioms.

## Main declarations

- `subspaceSetStab8`, `subspaceOrbit8`, `projSubspacePointStab8`,
  `projSubspacePointStab8_le_subspaceSetStab8`, `projSubspacePointStab8_normal_subgroupOf`:
  $\mathcal{S}_8$ action on linear subspaces of $\mathcal{H}_x$, set-wise and point-wise
  projective stabilizers, inclusion, and normality of the point-wise stabilizer inside the set-wise
  stabilizer.
- `blockSubspace`, `BlockAuto`, `mem_subspaceSetStab8_blockSubspace_iff`,
  `mem_projSubspacePointStab8_blockSubspace_iff`, `blockProjHom`, `blockProjHom_surjective`,
  `blockRestrictedActionEquiv`, `blockPointStabEquiv`, `blockSubspace_orbit_stab_cards`,
  `blockSubspace_quotient_card`: general orbit-stabilizer machinery for block-partition subspaces
  ($m \ge 3$ blocks).
- `plane56_orbit_stab`, `plane105_orbit_stab`, `plane280_orbit_stab`, `plane420_orbit_stab`,
  `plane840_orbit_stab`: exact orbit sizes, set-wise and point-wise stabilizer orders, and
  restricted-action quotient orders for Table 2.2.

## Source correspondence

- `action.tex:192-227` (Table 2.2): `plane56_orbit_stab`–`plane840_orbit_stab`.
-/

namespace Papers.arxiv_2003_01528

public section

private lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x := by simp
private lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := by simp

/-- Group action of $\mathcal{S}_8$ on linear subspaces of $\mathcal{H}_x$ via
`Submodule.map (permHyperplaneAct8 σ)`. -/
noncomputable scoped instance instMulActionPermSubspace8 :
    MulAction (Equiv.Perm (Fin 8)) (Submodule ℂ traceZeroHyperplane8) where
  smul σ S := Submodule.map (permHyperplaneAct8 σ) S
  one_smul S := by
    change Submodule.map (permHyperplaneAct8 1) S = S
    rw [permHyperplaneAct8_one, Submodule.map_id]
  mul_smul σ τ S := by
    change Submodule.map (permHyperplaneAct8 (σ * τ)) S =
      Submodule.map (permHyperplaneAct8 σ) (Submodule.map (permHyperplaneAct8 τ) S)
    rw [permHyperplaneAct8_mul, Submodule.map_comp]

/-- Set-wise stabilizer of a subspace $S \le \mathcal{H}_x$ under $\mathcal{S}_8$. -/
noncomputable def subspaceSetStab8 (S : Submodule ℂ traceZeroHyperplane8) :
    Subgroup (Equiv.Perm (Fin 8)) :=
  MulAction.stabilizer (Equiv.Perm (Fin 8)) S

theorem mem_subspaceSetStab8_iff (σ : Equiv.Perm (Fin 8))
    (S : Submodule ℂ traceZeroHyperplane8) :
    σ ∈ subspaceSetStab8 S ↔ Submodule.map (permHyperplaneAct8 σ) S = S := Iff.rfl

theorem mem_subspaceSetStab8_iff_forall (σ : Equiv.Perm (Fin 8))
    (S : Submodule ℂ traceZeroHyperplane8) :
    σ ∈ subspaceSetStab8 S ↔
      ∀ x : traceZeroHyperplane8, permHyperplaneAct8 σ x ∈ S ↔ x ∈ S := by
  rw [mem_subspaceSetStab8_iff, SetLike.ext_iff]
  constructor
  · intro h x
    constructor
    · intro hx
      have hx' := (h (permHyperplaneAct8 σ x)).mpr hx
      rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
      have hinv : y = x := by
        have h1 := congr_arg (permHyperplaneAct8 σ⁻¹) hyx
        have hcomp : ∀ z : traceZeroHyperplane8,
            permHyperplaneAct8 σ⁻¹ (permHyperplaneAct8 σ z) = z := fun z ↦ by
          rw [← LinearMap.comp_apply, ← permHyperplaneAct8_mul, inv_mul_cancel,
            permHyperplaneAct8_one, LinearMap.id_apply]
        simpa [hcomp] using h1
      exact hinv ▸ hy
    · intro hx
      exact (h (permHyperplaneAct8 σ x)).mp (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h y
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h x).mpr hx
    · intro hy
      refine ⟨permHyperplaneAct8 σ⁻¹ y, ?_, ?_⟩
      · rw [← h]
        have hcomp : permHyperplaneAct8 σ (permHyperplaneAct8 σ⁻¹ y) = y := by
          rw [← LinearMap.comp_apply, ← permHyperplaneAct8_mul, mul_inv_cancel,
            permHyperplaneAct8_one, LinearMap.id_apply]
        rw [hcomp]
        exact hy
      · rw [← LinearMap.comp_apply, ← permHyperplaneAct8_mul, mul_inv_cancel,
          permHyperplaneAct8_one, LinearMap.id_apply]

/-- Orbit of a subspace $S \le \mathcal{H}_x$ under $\mathcal{S}_8$. -/
noncomputable def subspaceOrbit8 (S : Submodule ℂ traceZeroHyperplane8) :
    Set (Submodule ℂ traceZeroHyperplane8) :=
  MulAction.orbit (Equiv.Perm (Fin 8)) S

theorem mem_subspaceOrbit8_iff (S T : Submodule ℂ traceZeroHyperplane8) :
    T ∈ subspaceOrbit8 S ↔ ∃ σ : Equiv.Perm (Fin 8), Submodule.map (permHyperplaneAct8 σ) S = T :=
  Iff.rfl

private theorem card_subspaceOrbit8_mul_card_setStab8 (S : Submodule ℂ traceZeroHyperplane8) :
    Nat.card (subspaceOrbit8 S) * Nat.card (subspaceSetStab8 S) = Nat.factorial 8 := by
  have h1 : Nat.card (subspaceOrbit8 S) =
      Nat.card (Equiv.Perm (Fin 8) ⧸ subspaceSetStab8 S) :=
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Equiv.Perm (Fin 8)) S)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (subspaceSetStab8 S)
  have h3 : Nat.card (Equiv.Perm (Fin 8)) = Nat.factorial 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [h1, ← h2, h3]

/-- Point-wise projective stabilizer of a subspace $S \le \mathcal{H}_x$: elements of
$\mathcal{S}_8$ fixing every projective point
$[x] \in \mathbf{P}(S) \subseteq \mathbf{P}(\mathcal{H}_x)$. -/
noncomputable def projSubspacePointStab8 (S : Submodule ℂ traceZeroHyperplane8) :
    Subgroup (Equiv.Perm (Fin 8)) where
  carrier := {σ | ∀ (x : traceZeroHyperplane8) (hx : x ≠ 0), x ∈ S →
    permProjAct8 σ (Projectivization.mk ℂ x hx) = Projectivization.mk ℂ x hx}
  one_mem' x hx _ := by
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simp [permHyperplaneAct8_one]⟩
  mul_mem' {σ τ} hσ hτ x hx hxS := by
    have hτx := hτ x hx hxS
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hτx
    rcases hτx with ⟨c, hc⟩
    rw [Units.smul_def] at hc
    have hcx_ne : (c : ℂ) • x ≠ 0 := smul_ne_zero c.ne_zero hx
    have hcx_mem : (c : ℂ) • x ∈ S := S.smul_mem (c : ℂ) hxS
    have hσcx := hσ ((c : ℂ) • x) hcx_ne hcx_mem
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hσcx
    rcases hσcx with ⟨d, hd⟩
    rw [Units.smul_def] at hd
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨d * c, ?_⟩
    rw [Units.smul_def, Units.val_mul, mul_smul, hd, hc, permHyperplaneAct8_mul,
      LinearMap.comp_apply]
  inv_mem' {σ} hσ x hx hxS := by
    have hσx := hσ x hx hxS
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hσx
    rcases hσx with ⟨c, hc⟩
    rw [Units.smul_def] at hc
    have hact : (c : ℂ) • permHyperplaneAct8 σ⁻¹ x = x := by
      rw [← map_smul, hc, ← LinearMap.comp_apply, ← permHyperplaneAct8_mul, inv_mul_cancel,
        permHyperplaneAct8_one, LinearMap.id_apply]
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨c⁻¹, ?_⟩
    rw [Units.smul_def, Units.val_inv_eq_inv_val]
    conv_lhs => rw [← hact]
    rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]

theorem mem_projSubspacePointStab8_iff (σ : Equiv.Perm (Fin 8))
    (S : Submodule ℂ traceZeroHyperplane8) :
    σ ∈ projSubspacePointStab8 S ↔ ∀ (x : traceZeroHyperplane8) (hx : x ≠ 0), x ∈ S →
      permProjAct8 σ (Projectivization.mk ℂ x hx) = Projectivization.mk ℂ x hx :=
  Iff.rfl

theorem projSubspacePointStab8_le_subspaceSetStab8 (S : Submodule ℂ traceZeroHyperplane8) :
    projSubspacePointStab8 S ≤ subspaceSetStab8 S := by
  intro σ hσ
  have hinv_mem : σ⁻¹ ∈ projSubspacePointStab8 S := (projSubspacePointStab8 S).inv_mem hσ
  have hmaps : ∀ τ ∈ projSubspacePointStab8 S, ∀ x ∈ S, permHyperplaneAct8 τ x ∈ S := by
    intro τ hτ x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hτx := hτ x hx0 hx
      rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hτx
      rcases hτx with ⟨c, hc⟩
      rw [← hc]
      exact S.smul_mem (c : ℂ) hx
  rw [mem_subspaceSetStab8_iff_forall]
  intro x
  refine ⟨fun hσx ↦ ?_, hmaps σ hσ x⟩
  have hcomp : permHyperplaneAct8 σ⁻¹ (permHyperplaneAct8 σ x) = x := by
    rw [← LinearMap.comp_apply, ← permHyperplaneAct8_mul, inv_mul_cancel,
      permHyperplaneAct8_one, LinearMap.id_apply]
  rw [← hcomp]
  exact hmaps σ⁻¹ hinv_mem (permHyperplaneAct8 σ x) hσx

scoped instance projSubspacePointStab8_normal_subgroupOf (S : Submodule ℂ traceZeroHyperplane8) :
    ((projSubspacePointStab8 S).subgroupOf (subspaceSetStab8 S)).Normal where
  conj_mem := by
    rintro ⟨n, hn⟩ hn' ⟨g, hg⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv] at hn' ⊢
    rw [mem_projSubspacePointStab8_iff]
    intro x hx hxS
    have hg_inv : g⁻¹ ∈ subspaceSetStab8 S := (subspaceSetStab8 S).inv_mem hg
    have hyS : permHyperplaneAct8 g⁻¹ x ∈ S :=
      ((mem_subspaceSetStab8_iff_forall g⁻¹ S).mp hg_inv x).mpr hxS
    have hy_ne : permHyperplaneAct8 g⁻¹ x ≠ 0 := by
      intro h0
      apply hx
      have h1 := congr_arg (permHyperplaneAct8 g) h0
      rw [map_zero, ← LinearMap.comp_apply, ← permHyperplaneAct8_mul, mul_inv_cancel,
        permHyperplaneAct8_one, LinearMap.id_apply] at h1
      exact h1
    have hn_fix := hn' (permHyperplaneAct8 g⁻¹ x) hy_ne hyS
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hn_fix
    rcases hn_fix with ⟨c, hc⟩
    rw [Units.smul_def] at hc
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨c, ?_⟩
    rw [Units.smul_def, permHyperplaneAct8_mul, permHyperplaneAct8_mul,
      LinearMap.comp_apply, LinearMap.comp_apply, ← hc, map_smul,
      ← LinearMap.comp_apply, ← permHyperplaneAct8_mul, mul_inv_cancel,
      permHyperplaneAct8_one, LinearMap.id_apply]

/-! ### Block-Partition Subspace Orbit-Stabilizer Machinery -/

/-- Block-partition subspace associated to `blk : Fin 8 → Fin m`: vectors constant on each
block `blk⁻¹ {b}`. -/
def blockSubspace {m : ℕ} (blk : Fin 8 → Fin m) : Submodule ℂ traceZeroHyperplane8 :=
  ⨅ (i : Fin 8) (j : Fin 8) (_ : blk i = blk j), hyperplane28 i j

theorem mem_blockSubspace_iff {m : ℕ} (blk : Fin 8 → Fin m) (x : traceZeroHyperplane8) :
    x ∈ blockSubspace blk ↔ ∀ i j : Fin 8, blk i = blk j → x.1 i = x.1 j := by
  simp only [blockSubspace, Submodule.mem_iInf, mem_hyperplane28_iff]

/-- Subgroup of `Equiv.Perm (Fin m)` preserving block cardinalities of `blk : Fin 8 → Fin m`. -/
def BlockAuto {m : ℕ} (blk : Fin 8 → Fin m) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {π | ∀ b : Fin m,
    Fintype.card {i : Fin 8 // blk i = π b} = Fintype.card {i : Fin 8 // blk i = b}}
  one_mem' _ := rfl
  mul_mem' {π₁ π₂} h₁ h₂ b := (h₁ (π₂ b)).trans (h₂ b)
  inv_mem' {π} h b := by simpa using (h (π⁻¹ b)).symm

theorem mem_BlockAuto_iff {m : ℕ} (blk : Fin 8 → Fin m) (π : Equiv.Perm (Fin m)) :
    π ∈ BlockAuto blk ↔ ∀ b : Fin m,
      Fintype.card {i : Fin 8 // blk i = π b} = Fintype.card {i : Fin 8 // blk i = b} :=
  Iff.rfl

private def blockCard {m : ℕ} (blk : Fin 8 → Fin m) (b : Fin m) : ℕ :=
  Fintype.card {i : Fin 8 // blk i = b}

private lemma blockCard_pos_of_mem {m : ℕ} (blk : Fin 8 → Fin m) (i : Fin 8) :
    0 < blockCard blk (blk i) :=
  Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩

private def sepVec {m : ℕ} (blk : Fin 8 → Fin m) {a c : Fin m} (hac : a ≠ c) :
    traceZeroHyperplane8 :=
  ⟨fun k ↦ if blk k = a then (blockCard blk c : ℂ) else
      if blk k = c then -(blockCard blk a : ℂ) else 0, by
    rw [mem_traceZeroHyperplane8_iff]
    have hsplit : ∀ k : Fin 8,
        (if blk k = a then (blockCard blk c : ℂ) else
          if blk k = c then -(blockCard blk a : ℂ) else 0) =
        (if blk k = a then (blockCard blk c : ℂ) else 0) +
          (if blk k = c then -(blockCard blk a : ℂ) else 0) := fun k ↦ by
      by_cases hka : blk k = a
      · simp [hka, hac]
      · simp [hka]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp only [Finset.sum_const, nsmul_eq_mul, blockCard, Fintype.card_subtype]
    ring⟩

private lemma sepVec_mem_blockSubspace {m : ℕ} (blk : Fin 8 → Fin m) {a c : Fin m} (hac : a ≠ c) :
    sepVec blk hac ∈ blockSubspace blk := by
  rw [mem_blockSubspace_iff]
  intro i j hij
  simp [sepVec, hij]

private lemma sepVec_apply_left {m : ℕ} (blk : Fin 8 → Fin m) {a c : Fin m} (hac : a ≠ c)
    {k : Fin 8} (hk : blk k = a) :
    (sepVec blk hac).1 k = (blockCard blk c : ℂ) := by
  simp [sepVec, hk]

private lemma sepVec_apply_right {m : ℕ} (blk : Fin 8 → Fin m) {a c : Fin m} (hac : a ≠ c)
    {k : Fin 8} (hk : blk k = c) :
    (sepVec blk hac).1 k = -(blockCard blk a : ℂ) := by
  simp [sepVec, hk, Ne.symm hac]

private lemma sepVec_apply_other {m : ℕ} (blk : Fin 8 → Fin m) {a c : Fin m} (hac : a ≠ c)
    {k : Fin 8} (hka : blk k ≠ a) (hkc : blk k ≠ c) :
    (sepVec blk hac).1 k = 0 := by
  simp [sepVec, hka, hkc]

theorem mem_subspaceSetStab8_blockSubspace_iff {m : ℕ} (blk : Fin 8 → Fin m)
    (σ : Equiv.Perm (Fin 8)) :
    σ ∈ subspaceSetStab8 (blockSubspace blk) ↔
      ∀ i j : Fin 8, blk i = blk j ↔ blk (σ i) = blk (σ j) := by
  constructor
  · intro hσ i j
    rw [mem_subspaceSetStab8_iff_forall] at hσ
    constructor
    · intro hij
      by_contra hne
      let v := sepVec blk hne
      have hv_mem : permHyperplaneAct8 σ⁻¹ v ∈ blockSubspace blk := by
        rw [← hσ]
        have hcomp : permHyperplaneAct8 σ (permHyperplaneAct8 σ⁻¹ v) = v := by
          rw [← LinearMap.comp_apply, ← permHyperplaneAct8_mul, mul_inv_cancel,
            permHyperplaneAct8_one, LinearMap.id_apply]
        rw [hcomp]
        exact sepVec_mem_blockSubspace blk hne
      have heq := (mem_blockSubspace_iff blk _).mp hv_mem i j hij
      change v.1 ((σ⁻¹)⁻¹ i) = v.1 ((σ⁻¹)⁻¹ j) at heq
      rw [inv_inv, sepVec_apply_left blk hne rfl, sepVec_apply_right blk hne rfl] at heq
      have hpos1 := blockCard_pos_of_mem blk (σ j)
      have hpos2 := blockCard_pos_of_mem blk (σ i)
      have hre := congr_arg Complex.re heq
      norm_cast at hre
      omega
    · intro hσij
      by_contra hne
      let v := sepVec blk hne
      have hv_mem : permHyperplaneAct8 σ v ∈ blockSubspace blk :=
        (hσ v).mpr (sepVec_mem_blockSubspace blk hne)
      have heq := (mem_blockSubspace_iff blk _).mp hv_mem (σ i) (σ j) hσij
      change v.1 (σ⁻¹ (σ i)) = v.1 (σ⁻¹ (σ j)) at heq
      rw [perm_inv_apply, perm_inv_apply, sepVec_apply_left blk hne rfl,
        sepVec_apply_right blk hne rfl] at heq
      have hpos1 := blockCard_pos_of_mem blk j
      have hpos2 := blockCard_pos_of_mem blk i
      have hre := congr_arg Complex.re heq
      norm_cast at hre
      omega
  · intro h
    rw [mem_subspaceSetStab8_iff_forall]
    intro x
    simp only [mem_blockSubspace_iff, permHyperplaneAct8_coe_apply]
    constructor
    · intro hx i j hij
      have hij' : blk (σ i) = blk (σ j) := (h i j).mp hij
      simpa using hx (σ i) (σ j) hij'
    · intro hx i j hij
      have hij' : blk (σ⁻¹ i) = blk (σ⁻¹ j) := by
        rw [h (σ⁻¹ i) (σ⁻¹ j)]
        simpa using hij
      exact hx (σ⁻¹ i) (σ⁻¹ j) hij'

theorem mem_projSubspacePointStab8_blockSubspace_iff {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) (hm : 3 ≤ m) (σ : Equiv.Perm (Fin 8)) :
    σ ∈ projSubspacePointStab8 (blockSubspace blk) ↔ ∀ i : Fin 8, blk (σ i) = blk i := by
  constructor
  · intro hσ
    have hset : σ ∈ subspaceSetStab8 (blockSubspace blk) :=
      projSubspacePointStab8_le_subspaceSetStab8 (blockSubspace blk) hσ
    have hiff := (mem_subspaceSetStab8_blockSubspace_iff blk σ).mp hset
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    let a : Fin m := blk i
    let k : Fin m := blk (σ⁻¹ i)
    have hka : k ≠ a := by
      intro h
      apply hi
      have h1 : blk (σ⁻¹ i) = blk i := h
      rw [hiff (σ⁻¹ i) i] at h1
      simpa using h1.symm
    have hcard : ({a, k} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      have hle : ({a, k} : Finset (Fin m)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rcases hd with ⟨hda, hdk⟩
    obtain ⟨j₀, hj₀⟩ := hsurj d
    let v : traceZeroHyperplane8 := sepVec blk (Ne.symm hda)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hi0 := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) h0
      change v.1 i = 0 at hi0
      rw [sepVec_apply_left blk (Ne.symm hda) rfl] at hi0
      have hpos : 0 < blockCard blk d := hj₀ ▸ blockCard_pos_of_mem blk j₀
      norm_cast at hi0
      omega
    have hproj := hσ v hv_ne (sepVec_mem_blockSubspace blk (Ne.symm hda))
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff] at hproj
    rcases hproj with ⟨c, hc⟩
    have hi_eq := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) hc
    change (c : ℂ) * v.1 i = v.1 (σ⁻¹ i) at hi_eq
    rw [sepVec_apply_left blk (Ne.symm hda) rfl,
      sepVec_apply_other blk (Ne.symm hda) hka (Ne.symm hdk)] at hi_eq
    have hpos : 0 < blockCard blk d := hj₀ ▸ blockCard_pos_of_mem blk j₀
    have hleft : (c : ℂ) * (blockCard blk d : ℂ) ≠ 0 :=
      mul_ne_zero c.ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))
    exact hleft hi_eq
  · intro hblk x hx hxS
    rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    rw [one_smul]
    apply traceZeroHyperplane8_ext
    intro i
    rw [permHyperplaneAct8_coe_apply]
    have hinv : blk (σ⁻¹ i) = blk i := by
      have h1 := hblk (σ⁻¹ i)
      rw [perm_apply_inv] at h1
      exact h1.symm
    exact ((mem_blockSubspace_iff blk x).mp hxS i (σ⁻¹ i) hinv.symm)

private noncomputable def blockPermFun {m : ℕ} {blk : Fin 8 → Fin m}
    (hsurj : Function.Surjective blk) (σ : Equiv.Perm (Fin 8))
    (hσ : σ ∈ subspaceSetStab8 (blockSubspace blk)) : Equiv.Perm (Fin m) where
  toFun b := blk (σ (Classical.choose (hsurj b)))
  invFun b := blk (σ⁻¹ (Classical.choose (hsurj b)))
  left_inv b := by
    have hiff := (mem_subspaceSetStab8_blockSubspace_iff blk σ).mp hσ
    have h1 := Classical.choose_spec (hsurj b)
    have h2 := Classical.choose_spec (hsurj (blk (σ (Classical.choose (hsurj b)))))
    have h3 : blk (σ⁻¹ (Classical.choose (hsurj (blk (σ (Classical.choose (hsurj b))))))) =
        blk (σ⁻¹ (σ (Classical.choose (hsurj b)))) := by
      rw [hiff]
      simpa using h2
    simpa [h1] using h3
  right_inv b := by
    have hiff := (mem_subspaceSetStab8_blockSubspace_iff blk σ).mp hσ
    have h1 := Classical.choose_spec (hsurj b)
    have h2 := Classical.choose_spec (hsurj (blk (σ⁻¹ (Classical.choose (hsurj b)))))
    have h3 : blk (σ (Classical.choose (hsurj (blk (σ⁻¹ (Classical.choose (hsurj b))))))) =
        blk (σ (σ⁻¹ (Classical.choose (hsurj b)))) := by
      rw [← hiff]
      exact h2
    simpa [h1] using h3

private lemma blockPermFun_apply_blk {m : ℕ} {blk : Fin 8 → Fin m}
    (hsurj : Function.Surjective blk) (σ : Equiv.Perm (Fin 8))
    (hσ : σ ∈ subspaceSetStab8 (blockSubspace blk)) (i : Fin 8) :
    blockPermFun hsurj σ hσ (blk i) = blk (σ i) := by
  have hiff := (mem_subspaceSetStab8_blockSubspace_iff blk σ).mp hσ
  dsimp [blockPermFun]
  rw [← hiff]
  exact Classical.choose_spec (hsurj (blk i))

/-- Surjective homomorphism from `subspaceSetStab8 (blockSubspace blk)` to `BlockAuto blk`. -/
noncomputable def blockProjHom {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) :
    subspaceSetStab8 (blockSubspace blk) →* BlockAuto blk where
  toFun σ :=
    ⟨blockPermFun hsurj σ.1 σ.2, fun b ↦ by
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨i, hi⟩ ↦ ⟨σ.1⁻¹ i, by
            have h1 := blockPermFun_apply_blk hsurj σ.1 σ.2 (σ.1⁻¹ i)
            rw [perm_apply_inv, hi] at h1
            exact (blockPermFun hsurj σ.1 σ.2).injective h1⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨σ.1 j, by
            rw [← blockPermFun_apply_blk hsurj σ.1 σ.2 j, hj]⟩
          left_inv := fun ⟨i, _⟩ ↦ by simp
          right_inv := fun ⟨j, _⟩ ↦ by simp }⟩
  map_one' := by
    ext b
    obtain ⟨i, rfl⟩ := hsurj b
    change (blockPermFun hsurj (1 : subspaceSetStab8 (blockSubspace blk)).1
      (1 : subspaceSetStab8 (blockSubspace blk)).2 (blk i)).1 = (blk i).1
    rw [blockPermFun_apply_blk]; rfl
  map_mul' σ τ := by
    ext b
    obtain ⟨i, rfl⟩ := hsurj b
    change (blockPermFun hsurj (σ.1 * τ.1) (σ * τ).2 (blk i)).1 =
      (blockPermFun hsurj σ.1 σ.2 (blockPermFun hsurj τ.1 τ.2 (blk i))).1
    rw [blockPermFun_apply_blk, blockPermFun_apply_blk, blockPermFun_apply_blk]
    rfl

theorem blockProjHom_surjective {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) : Function.Surjective (blockProjHom blk hsurj) := by
  rintro ⟨π, hπ⟩
  let e : ∀ b : Fin m, {i : Fin 8 // blk i = b} ≃ {i : Fin 8 // blk i = π b} :=
    fun b ↦ Fintype.equivOfCardEq (hπ b).symm
  let σ : Equiv.Perm (Fin 8) :=
    { toFun := fun i ↦ (e (blk i) ⟨i, rfl⟩).1
      invFun := fun j ↦ ((e (π⁻¹ (blk j))).symm ⟨j, by simp⟩).1
      left_inv := fun i ↦ by
        have hblk : blk ((e (blk i) ⟨i, rfl⟩).1) = π (blk i) := (e (blk i) ⟨i, rfl⟩).2
        have hpi : π⁻¹ (blk ((e (blk i) ⟨i, rfl⟩).1)) = blk i := by
          rw [hblk, perm_inv_apply]
        change ((e (π⁻¹ (blk ((e (blk i) ⟨i, rfl⟩).1)))).symm ⟨(e (blk i) ⟨i, rfl⟩).1, _⟩).1 = i
        have heq : ∀ {b₁ b₂ : Fin m} (hb : b₁ = b₂) (x : {k // blk k = π b₁}),
            ((e b₂).symm ⟨x.1, by rw [← hb]; exact x.2⟩).1 = ((e b₁).symm x).1 := by
          rintro b₁ _ rfl x; rfl
        rw [heq hpi.symm (e (blk i) ⟨i, rfl⟩), Equiv.symm_apply_apply]
      right_inv := fun j ↦ by
        have hj : blk (((e (π⁻¹ (blk j))).symm ⟨j, by simp⟩).1) = π⁻¹ (blk j) :=
          ((e (π⁻¹ (blk j))).symm ⟨j, by simp⟩).2
        have heq : ∀ {b₁ b₂ : Fin m} (hb : b₁ = b₂) (y : {k // blk k = b₁}),
            (e b₂ ⟨y.1, by rw [← hb]; exact y.2⟩).1 = (e b₁ y).1 := by
          rintro b₁ _ rfl y; rfl
        change (e (blk (((e (π⁻¹ (blk j))).symm ⟨j, _⟩).1)) ⟨_, rfl⟩).1 = j
        rw [heq hj.symm ((e (π⁻¹ (blk j))).symm ⟨j, by simp⟩), Equiv.apply_symm_apply] }
  have hσ_blk : ∀ i : Fin 8, blk (σ i) = π (blk i) := fun i ↦ (e (blk i) ⟨i, rfl⟩).2
  have hσ_stab : σ ∈ subspaceSetStab8 (blockSubspace blk) := by
    rw [mem_subspaceSetStab8_blockSubspace_iff]
    intro i j
    rw [hσ_blk i, hσ_blk j]
    exact π.injective.eq_iff.symm
  refine ⟨⟨σ, hσ_stab⟩, ?_⟩
  ext b
  obtain ⟨i, rfl⟩ := hsurj b
  dsimp [blockProjHom]
  rw [blockPermFun_apply_blk, hσ_blk]

theorem ker_blockProjHom {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) (hm : 3 ≤ m) :
    (blockProjHom blk hsurj).ker =
      (projSubspacePointStab8 (blockSubspace blk)).subgroupOf
        (subspaceSetStab8 (blockSubspace blk)) := by
  ext ⟨σ, hσ⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_projSubspacePointStab8_blockSubspace_iff blk
    hsurj hm]
  constructor
  · intro h i
    have h1 := congr_arg (fun g : BlockAuto blk ↦ g.1 (blk i)) h
    dsimp [blockProjHom] at h1
    rw [blockPermFun_apply_blk] at h1
    exact h1
  · intro h
    ext b
    obtain ⟨i, rfl⟩ := hsurj b
    dsimp [blockProjHom]
    rw [blockPermFun_apply_blk, h i]

/-- Restricted-action quotient isomorphism: `(subspaceSetStab8 S) ⧸ pointStab ≃* BlockAuto blk`. -/
noncomputable def blockRestrictedActionEquiv {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) (hm : 3 ≤ m) :
    (subspaceSetStab8 (blockSubspace blk)) ⧸
        ((projSubspacePointStab8 (blockSubspace blk)).subgroupOf
          (subspaceSetStab8 (blockSubspace blk))) ≃* BlockAuto blk :=
  (QuotientGroup.quotientMulEquivOfEq (ker_blockProjHom blk hsurj hm).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (blockProjHom blk hsurj)
      (blockProjHom_surjective blk hsurj))

/-- Point-wise stabilizer isomorphism:
`projSubspacePointStab8 (blockSubspace blk) ≃* ∀ b : Fin m, Equiv.Perm {i // blk i = b}`. -/
noncomputable def blockPointStabEquiv {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) (hm : 3 ≤ m) :
    projSubspacePointStab8 (blockSubspace blk) ≃*
      (∀ b : Fin m, Equiv.Perm {i : Fin 8 // blk i = b}) where
  toFun σ b :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨σ.1 i, by
        have h := (mem_projSubspacePointStab8_blockSubspace_iff blk hsurj hm σ.1).mp σ.2 i
        exact h.trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨σ.1⁻¹ i, by
        have h := (mem_projSubspacePointStab8_blockSubspace_iff blk hsurj hm σ.1⁻¹).mp
          ((projSubspacePointStab8 _).inv_mem σ.2) i
        exact h.trans hi⟩
      left_inv := fun ⟨i, _⟩ ↦ by simp
      right_inv := fun ⟨i, _⟩ ↦ by simp }
  invFun f :=
    ⟨{ toFun := fun i ↦ (f (blk i) ⟨i, rfl⟩).1
       invFun := fun i ↦ ((f (blk i)).symm ⟨i, rfl⟩).1
       left_inv := fun i ↦ by
         have hb : blk (f (blk i) ⟨i, rfl⟩).1 = blk i := (f (blk i) ⟨i, rfl⟩).2
         have heq : ∀ {b₁ b₂ : Fin m} (h : b₁ = b₂) (x : {k // blk k = b₁}),
             ((f b₂).symm ⟨x.1, by rw [← h]; exact x.2⟩).1 = ((f b₁).symm x).1 := by
           rintro b₁ _ rfl x; rfl
         change ((f (blk (f (blk i) ⟨i, rfl⟩).1)).symm ⟨_, rfl⟩).1 = i
         rw [heq hb.symm (f (blk i) ⟨i, rfl⟩), Equiv.symm_apply_apply]
       right_inv := fun i ↦ by
         have hb : blk ((f (blk i)).symm ⟨i, rfl⟩).1 = blk i := ((f (blk i)).symm ⟨i, rfl⟩).2
         have heq : ∀ {b₁ b₂ : Fin m} (h : b₁ = b₂) (x : {k // blk k = b₁}),
             (f b₂ ⟨x.1, by rw [← h]; exact x.2⟩).1 = (f b₁ x).1 := by
           rintro b₁ _ rfl x; rfl
         change (f (blk ((f (blk i)).symm ⟨i, rfl⟩).1) ⟨_, rfl⟩).1 = i
         rw [heq hb.symm ((f (blk i)).symm ⟨i, rfl⟩), Equiv.apply_symm_apply] },
     by
       rw [mem_projSubspacePointStab8_blockSubspace_iff blk hsurj hm]
       intro i
       exact (f (blk i) ⟨i, rfl⟩).2⟩
  left_inv σ := by ext i; rfl
  right_inv f := by ext b ⟨i, hi⟩; subst hi; rfl
  map_mul' σ τ := by ext b ⟨i, hi⟩; rfl

theorem blockSubspace_orbit_stab_cards {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) (hm : 3 ≤ m)
    {ptCard autoCard : ℕ}
    (hpt : (∏ b : Fin m, Nat.factorial (Fintype.card {i : Fin 8 // blk i = b})) = ptCard)
    (hauto : Nat.card (BlockAuto blk) = autoCard) :
    Nat.card (projSubspacePointStab8 (blockSubspace blk)) = ptCard ∧
    Nat.card (subspaceSetStab8 (blockSubspace blk)) = autoCard * ptCard ∧
    Nat.card (subspaceOrbit8 (blockSubspace blk)) * (autoCard * ptCard) = Nat.factorial 8 := by
  have hpt_eq : Nat.card (projSubspacePointStab8 (blockSubspace blk)) = ptCard := by
    rw [Nat.card_congr (blockPointStabEquiv blk hsurj hm).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_pi]
    simp_rw [Fintype.card_perm]
    exact hpt
  have hquot : Nat.card (subspaceSetStab8 (blockSubspace blk)) = autoCard * ptCard := by
    have hsub := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((projSubspacePointStab8 (blockSubspace blk)).subgroupOf
        (subspaceSetStab8 (blockSubspace blk)))
    have hq1 : Nat.card ((subspaceSetStab8 (blockSubspace blk)) ⧸
        ((projSubspacePointStab8 (blockSubspace blk)).subgroupOf
          (subspaceSetStab8 (blockSubspace blk)))) = autoCard := by
      rw [Nat.card_congr (blockRestrictedActionEquiv blk hsurj hm).toEquiv, hauto]
    have hq2 : Nat.card ((projSubspacePointStab8 (blockSubspace blk)).subgroupOf
        (subspaceSetStab8 (blockSubspace blk))) = ptCard := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (projSubspacePointStab8_le_subspaceSetStab8 (blockSubspace blk))).toEquiv, hpt_eq]
    rw [hsub, hq1, hq2]
  have horb := card_subspaceOrbit8_mul_card_setStab8 (blockSubspace blk)
  rw [hquot] at horb
  exact ⟨hpt_eq, hquot, horb⟩

theorem blockSubspace_quotient_card {m : ℕ} (blk : Fin 8 → Fin m)
    (hsurj : Function.Surjective blk) (hm : 3 ≤ m) {autoCard : ℕ}
    (hauto : Nat.card (BlockAuto blk) = autoCard) :
    Nat.card ((subspaceSetStab8 (blockSubspace blk)) ⧸
      ((projSubspacePointStab8 (blockSubspace blk)).subgroupOf
        (subspaceSetStab8 (blockSubspace blk)))) = autoCard := by
  rw [Nat.card_congr (blockRestrictedActionEquiv blk hsurj hm).toEquiv, hauto]

/-! ### Explicit `BlockAuto` Helpers and Table 2.2 -/

private noncomputable def permFixZeroEquiv {k : ℕ} :
    {π : Equiv.Perm (Fin (k + 1)) // π 0 = 0} ≃ Equiv.Perm (Fin k) where
  toFun π :=
    { toFun := fun i ↦ (π.1 i.succ).pred fun h ↦ by
        have := π.1.injective (h.trans π.2.symm)
        exact Fin.succ_ne_zero i this
      invFun := fun i ↦ (π.1.symm i.succ).pred fun h ↦ by
        have h' := congr_arg π.1 h
        rw [Equiv.apply_symm_apply, π.2] at h'
        exact Fin.succ_ne_zero i h'
      left_inv := fun i ↦ by
        apply Fin.succ_injective
        simp
      right_inv := fun i ↦ by
        apply Fin.succ_injective
        simp }
  invFun ρ :=
    ⟨{ toFun := fun i ↦ Fin.cases 0 (fun j ↦ (ρ j).succ) i
       invFun := fun i ↦ Fin.cases 0 (fun j ↦ (ρ.symm j).succ) i
       left_inv := fun i ↦ by induction i using Fin.cases with | zero => simp | succ j => simp
       right_inv := fun i ↦ by induction i using Fin.cases with | zero => simp | succ j => simp },
     by simp⟩
  left_inv π := by
    ext i
    induction i using Fin.cases with
    | zero => simp [π.2]
    | succ j => simp
  right_inv ρ := by ext i; simp

private lemma card_perm_fix_zero {k : ℕ} :
    Nat.card {π : Equiv.Perm (Fin (k + 1)) // π 0 = 0} = Nat.factorial k := by
  rw [Nat.card_congr permFixZeroEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

private lemma card_swap_subgroup {m : ℕ} (H : Subgroup (Equiv.Perm (Fin m))) (a b : Fin m)
    (hab : a ≠ b) (hH : ∀ π : Equiv.Perm (Fin m), π ∈ H ↔ π = 1 ∨ π = Equiv.swap a b) :
    Nat.card H = 2 := by
  let f : Bool → H := fun t ↦ match t with
    | true => ⟨Equiv.swap a b, (hH _).mpr (Or.inr rfl)⟩
    | false => ⟨1, (hH 1).mpr (Or.inl rfl)⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro (_ | _) (_ | _) h
      · rfl
      · have h1 := congr_arg (fun g : H ↦ g.1 a) h
        dsimp only [f] at h1
        simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left] at h1
        exact absurd h1 hab
      · have h1 := congr_arg (fun g : H ↦ g.1 a) h
        dsimp only [f] at h1
        simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h1
        exact absurd h1.symm hab
      · rfl
    · rintro ⟨π, hπ⟩
      rcases (hH π).mp hπ with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_bool]

private def blkPlane56 : Fin 8 → Fin 4 := ![0, 0, 0, 0, 0, 1, 2, 3]
private def blkPlane105 : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]
private def blkPlane280 : Fin 8 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 3]
private def blkPlane420 : Fin 8 → Fin 4 := ![0, 0, 1, 1, 1, 1, 2, 3]
private def blkPlane840 : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 2, 3]

private lemma blkPlane56_surj : Function.Surjective blkPlane56 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩]

private lemma blkPlane105_surj : Function.Surjective blkPlane105 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩; exact ⟨6, rfl⟩]

private lemma blkPlane280_surj : Function.Surjective blkPlane280 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩]

private lemma blkPlane420_surj : Function.Surjective blkPlane420 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩]

private lemma blkPlane840_surj : Function.Surjective blkPlane840 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩; exact ⟨7, rfl⟩]

private lemma plane56_eq_blockSubspace : plane56 = blockSubspace blkPlane56 := by
  ext x
  rw [mem_plane56_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h02, h03, h04⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkPlane56 k with
        | 0 => x.1 0 | 1 => x.1 5 | 2 => x.1 6 | 3 => x.1 7 := by
      intro k; fin_cases k <;> simp [blkPlane56, ← h01, ← h02, ← h03, ← h04]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 0 2 rfl, h 0 3 rfl, h 0 4 rfl⟩

private lemma plane105_eq_blockSubspace : plane105 = blockSubspace blkPlane105 := by
  ext x
  rw [mem_plane105_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h23, h45, h67⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkPlane105 k with
        | 0 => x.1 0 | 1 => x.1 2 | 2 => x.1 4 | 3 => x.1 6 := by
      intro k; fin_cases k <;> simp [blkPlane105, ← h01, ← h23, ← h45, ← h67]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 2 3 rfl, h 4 5 rfl, h 6 7 rfl⟩

private lemma plane280_eq_blockSubspace : plane280 = blockSubspace blkPlane280 := by
  ext x
  rw [mem_plane280_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h02, h34, h35⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkPlane280 k with
        | 0 => x.1 0 | 1 => x.1 3 | 2 => x.1 6 | 3 => x.1 7 := by
      intro k; fin_cases k <;> simp [blkPlane280, ← h01, ← h02, ← h34, ← h35]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 0 2 rfl, h 3 4 rfl, h 3 5 rfl⟩

private lemma plane420_eq_blockSubspace : plane420 = blockSubspace blkPlane420 := by
  ext x
  rw [mem_plane420_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h23, h24, h25⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkPlane420 k with
        | 0 => x.1 0 | 1 => x.1 2 | 2 => x.1 6 | 3 => x.1 7 := by
      intro k; fin_cases k <;> simp [blkPlane420, ← h01, ← h23, ← h24, ← h25]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 2 3 rfl, h 2 4 rfl, h 2 5 rfl⟩

private lemma plane840_eq_blockSubspace : plane840 = blockSubspace blkPlane840 := by
  ext x
  rw [mem_plane840_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h23, h45, h46⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkPlane840 k with
        | 0 => x.1 0 | 1 => x.1 2 | 2 => x.1 4 | 3 => x.1 7 := by
      intro k; fin_cases k <;> simp [blkPlane840, ← h01, ← h23, ← h45, ← h46]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 2 3 rfl, h 4 5 rfl, h 4 6 rfl⟩

theorem plane56_orbit_stab :
    Nat.card (subspaceOrbit8 plane56) = 56 ∧
    Nat.card (subspaceSetStab8 plane56) = 720 ∧
    Nat.card (projSubspacePointStab8 plane56) = 120 ∧
    Nat.card ((subspaceSetStab8 plane56) ⧸
      ((projSubspacePointStab8 plane56).subgroupOf (subspaceSetStab8 plane56))) = 6 := by
  rw [plane56_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkPlane56) = 6 := by
    have hc : ∀ q : Fin 4, Fintype.card {i : Fin 8 // blkPlane56 i = q} =
        if q = 0 then 5 else 1 := fun q ↦ by fin_cases q <;> decide
    have heq : BlockAuto blkPlane56 ≃ {π : Equiv.Perm (Fin 4) // π 0 = 0} :=
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, by
          have h0 := hπ 0; rw [hc, hc] at h0
          by_contra hne; simp [hne] at h0⟩
        invFun := fun ⟨π, hπ⟩ ↦ ⟨π, fun b ↦ by
          rw [hc (π b), hc b]
          by_cases hb0 : b = 0
          · subst hb0; simp [hπ]
          · simp [hb0, show π b ≠ 0 from fun h ↦ hb0 (π.injective (h.trans hπ.symm))]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq, card_perm_fix_zero]; decide
  have h := blockSubspace_orbit_stab_cards blkPlane56 blkPlane56_surj (by omega)
    (by decide : (∏ b : Fin 4, Nat.factorial (Fintype.card {i // blkPlane56 i = b})) = 120) hauto
  have hq := blockSubspace_quotient_card blkPlane56 blkPlane56_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 56 * (6 * 120) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 6 * 120) hmul

theorem plane105_orbit_stab :
    Nat.card (subspaceOrbit8 plane105) = 105 ∧
    Nat.card (subspaceSetStab8 plane105) = 384 ∧
    Nat.card (projSubspacePointStab8 plane105) = 16 ∧
    Nat.card ((subspaceSetStab8 plane105) ⧸
      ((projSubspacePointStab8 plane105).subgroupOf (subspaceSetStab8 plane105))) = 24 := by
  rw [plane105_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkPlane105) = 24 := by
    have hc : ∀ q : Fin 4, Fintype.card {i : Fin 8 // blkPlane105 i = q} = 2 := fun q ↦ by
      fin_cases q <;> decide
    have heq : BlockAuto blkPlane105 ≃ Equiv.Perm (Fin 4) :=
      { toFun := fun π ↦ π.1
        invFun := fun π ↦ ⟨π, fun b ↦ by rw [hc (π b), hc b]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have h := blockSubspace_orbit_stab_cards blkPlane105 blkPlane105_surj (by omega)
    (by decide : (∏ b : Fin 4, Nat.factorial (Fintype.card {i // blkPlane105 i = b})) = 16) hauto
  have hq := blockSubspace_quotient_card blkPlane105 blkPlane105_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 105 * (24 * 16) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 24 * 16) hmul

theorem plane280_orbit_stab :
    Nat.card (subspaceOrbit8 plane280) = 280 ∧
    Nat.card (subspaceSetStab8 plane280) = 144 ∧
    Nat.card (projSubspacePointStab8 plane280) = 36 ∧
    Nat.card ((subspaceSetStab8 plane280) ⧸
      ((projSubspacePointStab8 plane280).subgroupOf (subspaceSetStab8 plane280))) = 4 := by
  rw [plane280_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkPlane280) = 4 := by
    have hc : ∀ q : Fin 4, Fintype.card {i : Fin 8 // blkPlane280 i = q} =
        if q = 0 ∨ q = 1 then 3 else 1 := fun q ↦ by fin_cases q <;> decide
    have hmem : ∀ π : Equiv.Perm (Fin 4), π ∈ BlockAuto blkPlane280 ↔
        (π 0 = 0 ∨ π 0 = 1) ∧ (π 1 = 0 ∨ π 1 = 1) ∧
        (π 2 = 2 ∨ π 2 = 3) ∧ (π 3 = 2 ∨ π 3 = 3) := fun π ↦ by
      rw [mem_BlockAuto_iff]
      constructor
      · intro h
        have hpres : ∀ b : Fin 4, (π b = 0 ∨ π b = 1) ↔ (b = 0 ∨ b = 1) := fun b ↦ by
          have hb := h b; rw [hc, hc] at hb
          by_cases h1 : π b = 0 ∨ π b = 1 <;> by_cases h2 : b = 0 ∨ b = 1 <;> simp_all
        have h2 : ¬ (π 2 = 0 ∨ π 2 = 1) := (hpres 2).not.mpr (by decide)
        have h3 : ¬ (π 3 = 0 ∨ π 3 = 1) := (hpres 3).not.mpr (by decide)
        refine ⟨(hpres 0).mpr (by decide), (hpres 1).mpr (by decide), ?_, ?_⟩ <;>
          simp only [Fin.ext_iff] at h2 h3 ⊢ <;> omega
      · rintro ⟨h0, h1, h2, h3⟩ b
        rw [hc (π b), hc b]
        fin_cases b
        · simp [h0]
        · simp [h1]
        · rcases h2 with h2' | h2' <;> simp [h2']
        · rcases h3 with h3' | h3' <;> simp [h3']
    let e : BlockAuto blkPlane280 ≃ Bool × Bool :=
      { toFun := fun ⟨π, _⟩ ↦ (decide (π 0 = 1), decide (π 2 = 3))
        invFun := fun p ↦ ⟨(if p.1 then Equiv.swap 0 1 else 1) *
            (if p.2 then Equiv.swap 2 3 else 1), by
          rw [hmem]
          rcases p with ⟨_ | _, _ | _⟩ <;>
            simp only [↓reduceIte, Bool.false_eq_true, mul_one, one_mul] <;> decide⟩
        left_inv := fun ⟨π, hπ⟩ ↦ by
          rcases (hmem π).mp hπ with ⟨h0, h1, h2, h3⟩
          have hne01 : π 0 ≠ π 1 := π.injective.ne (by decide)
          have hne23 : π 2 ≠ π 3 := π.injective.ne (by decide)
          ext x
          rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with
              rfl | rfl | rfl | rfl <;>
            rcases h0 with h0' | h0' <;> rcases h2 with h2' | h2' <;>
            simp [h0', h2', Equiv.swap_apply_of_ne_of_ne] <;>
            simp only [Fin.ext_iff] at h0' h1 h2' h3 hne01 hne23 ⊢ <;> omega
        right_inv := fun ⟨a, b⟩ ↦ by
          rcases a with _ | _ <;> rcases b with _ | _ <;>
            simp [Equiv.swap_apply_of_ne_of_ne] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have h := blockSubspace_orbit_stab_cards blkPlane280 blkPlane280_surj (by omega)
    (by decide : (∏ b : Fin 4, Nat.factorial (Fintype.card {i // blkPlane280 i = b})) = 36) hauto
  have hq := blockSubspace_quotient_card blkPlane280 blkPlane280_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 280 * (4 * 36) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 4 * 36) hmul

theorem plane420_orbit_stab :
    Nat.card (subspaceOrbit8 plane420) = 420 ∧
    Nat.card (subspaceSetStab8 plane420) = 96 ∧
    Nat.card (projSubspacePointStab8 plane420) = 48 ∧
    Nat.card ((subspaceSetStab8 plane420) ⧸
      ((projSubspacePointStab8 plane420).subgroupOf (subspaceSetStab8 plane420))) = 2 := by
  rw [plane420_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkPlane420) = 2 := by
    refine card_swap_subgroup (BlockAuto blkPlane420) 2 3 (by decide) fun π ↦ ?_
    have hc : ∀ q : Fin 4, Fintype.card {i : Fin 8 // blkPlane420 i = q} =
        if q = 0 then 2 else if q = 1 then 4 else 1 := fun q ↦ by fin_cases q <;> decide
    rw [mem_BlockAuto_iff]
    constructor
    · intro h
      have hp0 : π 0 = 0 := by
        have h0 := h 0; rw [hc, hc] at h0
        by_contra hne; split_ifs at h0 <;> simp_all
      have hp1 : π 1 = 1 := by
        have h1 := h 1; rw [hc, hc] at h1
        by_contra hne; split_ifs at h1 <;> simp_all
      have hp2 : π 2 = 2 ∨ π 2 = 3 := by
        have hne0 := π.injective.ne (by decide : (2 : Fin 4) ≠ 0)
        have hne1 := π.injective.ne (by decide : (2 : Fin 4) ≠ 1)
        simp only [Fin.ext_iff] at hp0 hp1 hne0 hne1 ⊢; omega
      have hp3 : π 3 = 2 ∨ π 3 = 3 := by
        have hne0 := π.injective.ne (by decide : (3 : Fin 4) ≠ 0)
        have hne1 := π.injective.ne (by decide : (3 : Fin 4) ≠ 1)
        simp only [Fin.ext_iff] at hp0 hp1 hne0 hne1 ⊢; omega
      have hne23 : π 2 ≠ π 3 := π.injective.ne (by decide)
      rcases hp2 with h2 | h2
      · left; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with
            rfl | rfl | rfl | rfl <;>
          simp only [Equiv.Perm.one_apply, hp0, hp1, h2]
        simp only [Fin.ext_iff] at h2 hp3 hne23 ⊢; omega
      · right; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with
            rfl | rfl | rfl | rfl
        · simp [hp0, Equiv.swap_apply_of_ne_of_ne]
        · simp [hp1, Equiv.swap_apply_of_ne_of_ne]
        · simp [h2]
        · simp only [Equiv.swap_apply_right]
          simp only [Fin.ext_iff] at h2 hp3 hne23 ⊢; change (π 3).1 = 2; omega
    · rintro (rfl | rfl) b
      · rfl
      · fin_cases b <;> decide
  have h := blockSubspace_orbit_stab_cards blkPlane420 blkPlane420_surj (by omega)
    (by decide : (∏ b : Fin 4, Nat.factorial (Fintype.card {i // blkPlane420 i = b})) = 48) hauto
  have hq := blockSubspace_quotient_card blkPlane420 blkPlane420_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 420 * (2 * 48) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 2 * 48) hmul

theorem plane840_orbit_stab :
    Nat.card (subspaceOrbit8 plane840) = 840 ∧
    Nat.card (subspaceSetStab8 plane840) = 48 ∧
    Nat.card (projSubspacePointStab8 plane840) = 24 ∧
    Nat.card ((subspaceSetStab8 plane840) ⧸
      ((projSubspacePointStab8 plane840).subgroupOf (subspaceSetStab8 plane840))) = 2 := by
  rw [plane840_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkPlane840) = 2 := by
    refine card_swap_subgroup (BlockAuto blkPlane840) 0 1 (by decide) fun π ↦ ?_
    have hc : ∀ q : Fin 4, Fintype.card {i : Fin 8 // blkPlane840 i = q} =
        if q = 2 then 3 else if q = 3 then 1 else 2 := fun q ↦ by fin_cases q <;> decide
    rw [mem_BlockAuto_iff]
    constructor
    · intro h
      have hp2 : π 2 = 2 := by
        have h2 := h 2; rw [hc, hc] at h2
        by_contra hne; split_ifs at h2 <;> simp_all
      have hp3 : π 3 = 3 := by
        have h3 := h 3; rw [hc, hc] at h3
        by_contra hne; split_ifs at h3 <;> simp_all
      have hp0 : π 0 = 0 ∨ π 0 = 1 := by
        have hne2 := π.injective.ne (by decide : (0 : Fin 4) ≠ 2)
        have hne3 := π.injective.ne (by decide : (0 : Fin 4) ≠ 3)
        simp only [Fin.ext_iff] at hp2 hp3 hne2 hne3 ⊢; omega
      have hp1 : π 1 = 0 ∨ π 1 = 1 := by
        have hne2 := π.injective.ne (by decide : (1 : Fin 4) ≠ 2)
        have hne3 := π.injective.ne (by decide : (1 : Fin 4) ≠ 3)
        simp only [Fin.ext_iff] at hp2 hp3 hne2 hne3 ⊢; omega
      have hne01 : π 0 ≠ π 1 := π.injective.ne (by decide)
      rcases hp0 with h0 | h0
      · left; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with
            rfl | rfl | rfl | rfl <;>
          simp only [Equiv.Perm.one_apply, h0, hp2, hp3]
        simp only [Fin.ext_iff] at h0 hp1 hne01 ⊢; omega
      · right; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with
            rfl | rfl | rfl | rfl
        · simp [h0]
        · simp only [Equiv.swap_apply_right]
          simp only [Fin.ext_iff] at h0 hp1 hne01 ⊢; change (π 1).1 = 0; omega
        · simp [hp2, Equiv.swap_apply_of_ne_of_ne]
        · simp [hp3, Equiv.swap_apply_of_ne_of_ne]
    · rintro (rfl | rfl) b
      · rfl
      · fin_cases b <;> decide
  have h := blockSubspace_orbit_stab_cards blkPlane840 blkPlane840_surj (by omega)
    (by decide : (∏ b : Fin 4, Nat.factorial (Fintype.card {i // blkPlane840 i = b})) = 24) hauto
  have hq := blockSubspace_quotient_card blkPlane840 blkPlane840_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 840 * (2 * 24) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 2 * 24) hmul

end

end Papers.arxiv_2003_01528
