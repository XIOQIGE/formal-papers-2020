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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Papers.arxiv_2003_01528.Geometry
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Sign

/-!
# Special Orbits and Reflection Hyperplanes of the $\mathcal{S}_8$ Action

Formalizes Section 2.3 (`action.tex:128-190`, including Table 2.1) of Scott Crass,
*Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard Lean
axioms.

## Main declarations

- `projStabilizer8`, `projOrbit8`: projective stabilizer and orbit under $\mathcal{S}_8$.
- `point8`, `point28p`, `point28q`, `projPoint8`, `projPoint28p`, `projPoint28q`: Table 2.1
  special points and their projective classes, with orbit sizes `8`, `28`, `28`
  (`card_orbit_projPoint8`, `card_orbit_projPoint28p`, `card_orbit_projPoint28q`) and projective
  stabilizer cardinalities `7!`, `6! * 2`, `6! * 2` (`card_stabilizer_projPoint8`,
  `card_stabilizer_projPoint28p`, `card_stabilizer_projPoint28q`).
- `hyperplane28`, `hyperplane28_eq_dualHyperplane`, `swap_fixes_hyperplane28`,
  `closure_transpositions_eq_top`: the $28$ reflection hyperplanes $\mathcal{L}^5_{28_{ij}} =
  \{x_i = x_j\}$, duality with `point28p`, pointwise fixation by transpositions, and generation
  of $\mathcal{S}_8$.

## Source correspondence

- `action.tex:130-150`: `hyperplane28`, `hyperplane28_eq_dualHyperplane`, `swap_fixes_hyperplane28`,
  `closure_transpositions_eq_top`.
- `action.tex:170-190` (Table 2.1): `point8`, `point28p`, `point28q`, `card_orbit_projPoint8`,
  `card_orbit_projPoint28p`, `card_orbit_projPoint28q`, `card_stabilizer_projPoint8`,
  `card_stabilizer_projPoint28p`, `card_stabilizer_projPoint28q`.
-/

namespace Papers.arxiv_2003_01528

public section

/-- Group action of $\mathcal{S}_8$ on $\mathbf{P}(\mathcal{H}_x)$ via `permProjAct8`. -/
noncomputable local instance instMulActionPermProj8 :
    MulAction (Equiv.Perm (Fin 8)) (Projectivization ℂ traceZeroHyperplane8) where
  smul σ p := permProjAct8 σ p
  one_smul p := by
    induction p using Projectivization.ind with
    | h v hv =>
      change permProjAct8 1 (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv
      rw [permProjAct8_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simp⟩
  mul_smul σ τ p := by
    induction p using Projectivization.ind with
    | h v hv =>
      change permProjAct8 (σ * τ) (Projectivization.mk ℂ v hv) =
        permProjAct8 σ (permProjAct8 τ (Projectivization.mk ℂ v hv))
      rw [permProjAct8_mk, permProjAct8_mk, permProjAct8_mk, Projectivization.mk_eq_mk_iff]
      refine ⟨1, ?_⟩
      rw [one_smul, permHyperplaneAct8_mul]
      rfl

/-- Projective stabilizer subgroup of $p \in \mathbf{P}(\mathcal{H}_x)$ in $\mathcal{S}_8$. -/
noncomputable def projStabilizer8 (p : Projectivization ℂ traceZeroHyperplane8) :
    Subgroup (Equiv.Perm (Fin 8)) :=
  MulAction.stabilizer (Equiv.Perm (Fin 8)) p

theorem mem_projStabilizer8_iff (σ : Equiv.Perm (Fin 8))
    (p : Projectivization ℂ traceZeroHyperplane8) :
    σ ∈ projStabilizer8 p ↔ permProjAct8 σ p = p := by
  rfl

/-- Projective orbit of $p \in \mathbf{P}(\mathcal{H}_x)$ under $\mathcal{S}_8$. -/
noncomputable def projOrbit8 (p : Projectivization ℂ traceZeroHyperplane8) :
    Set (Projectivization ℂ traceZeroHyperplane8) :=
  MulAction.orbit (Equiv.Perm (Fin 8)) p

theorem mem_projOrbit8_iff (p q : Projectivization ℂ traceZeroHyperplane8) :
    q ∈ projOrbit8 p ↔ ∃ σ : Equiv.Perm (Fin 8), permProjAct8 σ p = q := by
  rfl

private theorem card_projOrbit8_mul_card_projStabilizer8
    (p : Projectivization ℂ traceZeroHyperplane8) :
    Nat.card (projOrbit8 p) * Nat.card (projStabilizer8 p) = Nat.factorial 8 := by
  have h1 : Nat.card (projOrbit8 p) =
      Nat.card (Equiv.Perm (Fin 8) ⧸ projStabilizer8 p) :=
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Equiv.Perm (Fin 8)) p)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (projStabilizer8 p)
  have h3 : Nat.card (Equiv.Perm (Fin 8)) = Nat.factorial 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [h1, ← h2, h3]

private theorem perm_inv_eq_iff (σ : Equiv.Perm (Fin 8)) (m i : Fin 8) :
    σ⁻¹ m = i ↔ m = σ i := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

private theorem coe_units_smul_apply (c : ℂˣ) (x : traceZeroHyperplane8) (m : Fin 8) :
    (c • x).1 m = (c : ℂ) * x.1 m := rfl

/-- The $8$-point representative $p^8_i \in \mathcal{H}_x$ with $-7$ at $i$ and $1$ elsewhere
(`action.tex:182`). -/
def point8 (i : Fin 8) : traceZeroHyperplane8 :=
  ⟨fun m ↦ if m = i then -7 else 1, by
    rw [mem_traceZeroHyperplane8_iff, Fin.sum_univ_eight]
    fin_cases i <;> norm_num⟩

@[simp]
theorem point8_coe_apply (i m : Fin 8) : (point8 i).1 m = if m = i then -7 else 1 := by
  rfl

theorem point8_ne_zero (i : Fin 8) : point8 i ≠ 0 := by
  intro h
  have hi := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) h
  simp at hi

/-- Projective $8$-point $[p^8_i] \in \mathbf{P}(\mathcal{H}_x)$. -/
noncomputable def projPoint8 (i : Fin 8) : Projectivization ℂ traceZeroHyperplane8 :=
  Projectivization.mk ℂ (point8 i) (point8_ne_zero i)

theorem projPoint8_def (i : Fin 8) :
    projPoint8 i = Projectivization.mk ℂ (point8 i) (point8_ne_zero i) := by
  rfl

/-- The $28$-point representative $p^{28}_{ij} \in \mathcal{H}_x$ with $1$ at $i$, $-1$ at $j$
(for $i \neq j$), and $0$ elsewhere (`action.tex:142, 184`). -/
def point28p (i j : Fin 8) : traceZeroHyperplane8 :=
  ⟨(Pi.single i (1 : ℂ) : Fin 8 → ℂ) - Pi.single j (1 : ℂ), by
    rw [mem_traceZeroHyperplane8_iff]; simp [Pi.sub_apply, Finset.sum_sub_distrib]⟩

@[simp]
theorem point28p_coe_apply (i j m : Fin 8) :
    (point28p i j).1 m = (if m = i then 1 else 0) - (if m = j then 1 else 0) := by
  simp [point28p, Pi.single_apply]

theorem point28p_ne_zero {i j : Fin 8} (hij : i ≠ j) : point28p i j ≠ 0 := by
  intro h
  have hi := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) h
  simp [hij] at hi

/-- Projective $28$-point $[p^{28}_{ij}] \in \mathbf{P}(\mathcal{H}_x)$ for $i \neq j$. -/
noncomputable def projPoint28p {i j : Fin 8} (hij : i ≠ j) :
    Projectivization ℂ traceZeroHyperplane8 :=
  Projectivization.mk ℂ (point28p i j) (point28p_ne_zero hij)

/-- The second $28$-point representative $q^{28}_{ij} \in \mathcal{H}_x$ with $-3$ at $i, j$
(for $i \neq j$) and $1$ elsewhere (`action.tex:186`). -/
def point28q (i j : Fin 8) : traceZeroHyperplane8 :=
  ⟨if i = j then 0 else fun m ↦ if m = i ∨ m = j then -3 else 1, by
    rw [mem_traceZeroHyperplane8_iff]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, Fin.sum_univ_eight]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num⟩

@[simp]
theorem point28q_coe_apply {i j : Fin 8} (hij : i ≠ j) (m : Fin 8) :
    (point28q i j).1 m = if m = i ∨ m = j then -3 else 1 := by
  simp [point28q, hij]

theorem point28q_ne_zero {i j : Fin 8} (hij : i ≠ j) : point28q i j ≠ 0 := by
  intro h
  have hi := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) h
  simp [point28q_coe_apply hij] at hi

/-- Projective $28$-point $[q^{28}_{ij}] \in \mathbf{P}(\mathcal{H}_x)$ for $i \neq j$. -/
noncomputable def projPoint28q {i j : Fin 8} (hij : i ≠ j) :
    Projectivization ℂ traceZeroHyperplane8 :=
  Projectivization.mk ℂ (point28q i j) (point28q_ne_zero hij)

/-- The $28$-hyperplane $\mathcal{L}^5_{28_{ij}} = \{x \in \mathcal{H}_x : x_i = x_j\}$
(`action.tex:144`). -/
def hyperplane28 (i j : Fin 8) : Submodule ℂ traceZeroHyperplane8 where
  carrier := {x | x.1 i = x.1 j}
  add_mem' {x y} hx hy := by change x.1 i + y.1 i = x.1 j + y.1 j; rw [hx, hy]
  zero_mem' := rfl
  smul_mem' c {x} hx := by change c * x.1 i = c * x.1 j; rw [hx]

@[simp]
theorem mem_hyperplane28_iff (i j : Fin 8) (x : traceZeroHyperplane8) :
    x ∈ hyperplane28 i j ↔ x.1 i = x.1 j := by
  rfl

/-- Duality between $p^{28}_{ij}$ and $\mathcal{L}^5_{28_{ij}}$ (`action.tex:140-144`). -/
theorem hyperplane28_eq_dualHyperplane (i j : Fin 8) :
    hyperplane28 i j = dualHyperplane (point28p i j) := by
  ext x
  rw [mem_hyperplane28_iff, mem_dualHyperplane_iff]
  have hsum : ∀ k : Fin 8,
      (∑ m : Fin 8, star (if m = k then (1 : ℂ) else 0) * x.1 m) = x.1 k := fun k ↦ by
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  simp_rw [point28p_coe_apply, star_sub, sub_mul, Finset.sum_sub_distrib, hsum, sub_eq_zero]

/-- The transposition $(i\;j)$ pointwise fixes $\mathcal{L}^5_{28_{ij}}$ (`action.tex:145-147`). -/
theorem swap_fixes_hyperplane28 (i j : Fin 8) {x : traceZeroHyperplane8}
    (hx : x ∈ hyperplane28 i j) : permHyperplaneAct8 (Equiv.swap i j) x = x := by
  rw [mem_hyperplane28_iff] at hx
  apply traceZeroHyperplane8_ext
  intro m
  simp only [permHyperplaneAct8_coe_apply, Equiv.swap_inv]
  by_cases hmi : m = i
  · subst hmi; simp [hx.symm]
  · by_cases hmj : m = j
    · subst hmj; simp [hx]
    · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]

/-- The $28$ transpositions $(i\;j)$ ($i \neq j$) generate $\mathcal{S}_8$
(`action.tex:147-149`). -/
theorem closure_transpositions_eq_top :
    Subgroup.closure {σ : Equiv.Perm (Fin 8) | ∃ i j : Fin 8, i ≠ j ∧ σ = Equiv.swap i j} = ⊤ := by
  have hset : {σ : Equiv.Perm (Fin 8) | ∃ i j : Fin 8, i ≠ j ∧ σ = Equiv.swap i j} =
      {σ : Equiv.Perm (Fin 8) | σ.IsSwap} := by
    ext σ; simp [Equiv.Perm.IsSwap]
  rw [hset]
  exact Equiv.Perm.closure_isSwap

private theorem permHyperplaneAct8_point8 (σ : Equiv.Perm (Fin 8)) (i : Fin 8) :
    permHyperplaneAct8 σ (point8 i) = point8 (σ i) := by
  apply traceZeroHyperplane8_ext
  intro m
  rw [permHyperplaneAct8_coe_apply, point8_coe_apply, point8_coe_apply]
  simp only [perm_inv_eq_iff]

private theorem permProjAct8_projPoint8 (σ : Equiv.Perm (Fin 8)) (i : Fin 8) :
    permProjAct8 σ (projPoint8 i) = projPoint8 (σ i) := by
  simp only [projPoint8, permProjAct8_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨1, by simp [permHyperplaneAct8_point8]⟩

private theorem projPoint8_injective : Function.Injective projPoint8 := by
  intro i j hij
  rw [projPoint8, projPoint8, Projectivization.mk_eq_mk_iff] at hij
  rcases hij with ⟨c, hc⟩
  by_contra hne
  have hk : ∃ k : Fin 8, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> simp at hne <;> decide
  rcases hk with ⟨k, hki, hkj⟩
  have hck := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 k) hc
  have hci := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 i) hc
  rw [coe_units_smul_apply, point8_coe_apply, point8_coe_apply] at hck hci
  simp only [hki, hkj, ↓reduceIte, hne, mul_one] at hck hci
  rw [hck] at hci
  norm_num at hci

/-- The projective orbit of $p^8_0 = [-7,1,1,1,1,1,1,1]$ has size $8$ (`action.tex:182`). -/
theorem card_orbit_projPoint8 : Nat.card (projOrbit8 (projPoint8 0)) = 8 := by
  have horb : projOrbit8 (projPoint8 0) = Set.range projPoint8 := by
    ext p
    simp only [mem_projOrbit8_iff, permProjAct8_projPoint8, Set.mem_range]
    exact ⟨fun ⟨σ, h⟩ ↦ ⟨σ 0, h⟩, fun ⟨i, h⟩ ↦ ⟨Equiv.swap 0 i, by simpa using h⟩⟩
  rw [horb, Nat.card_range_of_injective projPoint8_injective, Nat.card_fin]

/-- The projective stabilizer of $p^8_0$ has cardinality $7! = 5040$ (`action.tex:182`). -/
theorem card_stabilizer_projPoint8 :
    Nat.card (projStabilizer8 (projPoint8 0)) = Nat.factorial 7 := by
  have hprod := card_projOrbit8_mul_card_projStabilizer8 (projPoint8 0)
  rw [card_orbit_projPoint8] at hprod
  have h8 : Nat.factorial 8 = 8 * Nat.factorial 7 := rfl
  omega

private theorem permHyperplaneAct8_point28p (σ : Equiv.Perm (Fin 8)) (i j : Fin 8) :
    permHyperplaneAct8 σ (point28p i j) = point28p (σ i) (σ j) := by
  apply traceZeroHyperplane8_ext
  intro m
  rw [permHyperplaneAct8_coe_apply, point28p_coe_apply, point28p_coe_apply]
  simp only [perm_inv_eq_iff]

private theorem projPoint28p_eq_iff {i j k l : Fin 8} (hij : i ≠ j) (hkl : k ≠ l) :
    projPoint28p hij = projPoint28p hkl ↔ ({i, j} : Finset (Fin 8)) = {k, l} := by
  rw [projPoint28p, projPoint28p, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    ext m
    have hm := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 m) hc
    rw [coe_units_smul_apply, point28p_coe_apply, point28p_coe_apply] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h <;> by_contra hnot <;> push Not at hnot
    · rcases h with rfl | rfl <;> simp [hij, hij.symm, hnot.1, hnot.2] at hm
    · rcases h with rfl | rfl <;> simp [hkl, hkl.symm, hnot.1, hnot.2, c.ne_zero] at hm
  · intro hset
    have hi : i ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
    have hj : j ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨1, by simp⟩
    · refine ⟨Units.mk0 (-1) (by norm_num), ?_⟩
      apply traceZeroHyperplane8_ext; intro m
      rw [coe_units_smul_apply, Units.val_mk0, point28p_coe_apply, point28p_coe_apply]
      ring
    · exact absurd rfl hij

private theorem exists_perm_pair {i j : Fin 8} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 8), σ 6 = i ∧ σ 7 = j := by
  by_cases hi7 : i = 7
  · subst hi7
    by_cases hj6 : j = 6
    · subst hj6; exact ⟨Equiv.swap 6 7, by decide, by decide⟩
    · refine ⟨Equiv.swap 6 j * Equiv.swap 6 7, ?_, by simp⟩
      simp [Equiv.swap_apply_of_ne_of_ne (by decide : (7 : Fin 8) ≠ 6) hij]
  · refine ⟨Equiv.swap 7 j * Equiv.swap 6 i, ?_, ?_⟩
    · have h1 : (Equiv.swap 6 i : Equiv.Perm (Fin 8)) 6 = i := by simp
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1]
      exact Equiv.swap_apply_of_ne_of_ne hi7 hij
    · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (7 : Fin 8) ≠ 6) (Ne.symm hi7)]

/-- The projective orbit of $p^{28}_{67} = [0,0,0,0,0,0,1,-1]$ has size $28$ (`action.tex:184`). -/
theorem card_orbit_projPoint28p :
    Nat.card (projOrbit8 (projPoint28p (by decide : (6 : Fin 8) ≠ 7))) = 28 := by
  let pairs := (Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p ↦ p.1 < p.2
  have hcard : pairs.card = 28 := by decide
  let g : pairs → Projectivization ℂ traceZeroHyperplane8 :=
    fun p ↦ projPoint28p (ne_of_lt (Finset.mem_filter.mp p.2).2)
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ heq
    have hij' : i < j := (Finset.mem_filter.mp hij).2
    have hkl' : k < l := (Finset.mem_filter.mp hkl).2
    have hset := (projPoint28p_eq_iff (ne_of_lt hij') (ne_of_lt hkl')).mp heq
    have hi : i ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
    have hj : j ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd hij' (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans hij' hkl') (lt_irrefl _)
    · exact absurd hij' (lt_irrefl _)
  have hact : ∀ σ : Equiv.Perm (Fin 8),
      permProjAct8 σ (projPoint28p (by decide : (6 : Fin 8) ≠ 7)) =
        projPoint28p (σ.injective.ne (by decide : (6 : Fin 8) ≠ 7)) := fun σ ↦ by
    simp only [projPoint28p, permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simp [permHyperplaneAct8_point28p]⟩
  have horb : projOrbit8 (projPoint28p (by decide : (6 : Fin 8) ≠ 7)) = Set.range g := by
    ext q
    simp only [mem_projOrbit8_iff, hact, Set.mem_range]
    constructor
    · rintro ⟨σ, rfl⟩
      have hne : σ 6 ≠ σ 7 := σ.injective.ne (by decide : (6 : Fin 8) ≠ 7)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨⟨(σ 6, σ 7), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, rfl⟩
      · refine ⟨⟨(σ 7, σ 6), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩, ?_⟩
        exact (projPoint28p_eq_iff hne.symm hne).mpr (Finset.pair_comm (σ 7) (σ 6))
    · rintro ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
      have hij' : i ≠ j := ne_of_lt (Finset.mem_filter.mp hij).2
      rcases exists_perm_pair hij' with ⟨σ, hσ6, hσ7⟩
      refine ⟨σ, (projPoint28p_eq_iff (σ.injective.ne (by decide)) hij').mpr ?_⟩
      rw [hσ6, hσ7]
  rw [horb, Nat.card_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

/-- The projective stabilizer of $p^{28}_{67}$ has cardinality $6! \times 2 = 1440$
(`action.tex:184`). -/
theorem card_stabilizer_projPoint28p :
    Nat.card (projStabilizer8 (projPoint28p (by decide : (6 : Fin 8) ≠ 7))) =
      Nat.factorial 6 * 2 := by
  have hprod := card_projOrbit8_mul_card_projStabilizer8
    (projPoint28p (by decide : (6 : Fin 8) ≠ 7))
  rw [card_orbit_projPoint28p] at hprod
  have hfact : Nat.factorial 8 = 28 * (Nat.factorial 6 * 2) := by decide
  rw [hfact] at hprod
  exact Nat.mul_left_cancel (by decide : 0 < 28) hprod

private theorem permHyperplaneAct8_point28q (σ : Equiv.Perm (Fin 8)) {i j : Fin 8} (hij : i ≠ j) :
    permHyperplaneAct8 σ (point28q i j) = point28q (σ i) (σ j) := by
  have hσij : σ i ≠ σ j := σ.injective.ne hij
  apply traceZeroHyperplane8_ext
  intro m
  rw [permHyperplaneAct8_coe_apply, point28q_coe_apply hij, point28q_coe_apply hσij]
  simp only [perm_inv_eq_iff]

private theorem exists_outside_four (i j k l : Fin 8) :
    ∃ r : Fin 8, r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ r ≠ l := by
  have hcard : ({i, j, k, l} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
    have hle : ({i, j, k, l} : Finset (Fin 8)).card ≤ 4 := by
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (by simp))))))
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  exact ⟨r, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩

private theorem projPoint28q_eq_iff {i j k l : Fin 8} (hij : i ≠ j) (hkl : k ≠ l) :
    projPoint28q hij = projPoint28q hkl ↔ ({i, j} : Finset (Fin 8)) = {k, l} := by
  rw [projPoint28q, projPoint28q, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    rcases exists_outside_four i j k l with ⟨r, hri, hrj, hrk, hrl⟩
    have hr := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 r) hc
    rw [coe_units_smul_apply, point28q_coe_apply hij, point28q_coe_apply hkl] at hr
    simp only [hri, hrj, hrk, hrl, or_self, ↓reduceIte, mul_one] at hr
    ext m
    have hm := congr_arg (fun z : traceZeroHyperplane8 ↦ z.1 m) hc
    rw [coe_units_smul_apply, point28q_coe_apply hij, point28q_coe_apply hkl, hr, one_mul] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h
    · simp only [h, ↓reduceIte] at hm; by_contra hnot; simp [hnot] at hm; norm_num at hm
    · simp only [h, ↓reduceIte] at hm; by_contra hnot; simp [hnot] at hm; norm_num at hm
  · intro hset
    refine ⟨1, ?_⟩
    apply traceZeroHyperplane8_ext; intro m
    have hiff : (m = i ∨ m = j) ↔ (m = k ∨ m = l) := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hset m
    simp [point28q_coe_apply hij, point28q_coe_apply hkl, hiff]

/-- The projective stabilizer of $q^{28}_{67} = [1,1,1,1,1,1,-3,-3]$ equals that of $p^{28}_{67}$,
and therefore has cardinality $6! \times 2 = 1440$ (`action.tex:186`). -/
theorem projStabilizer8_projPoint28q_eq :
    projStabilizer8 (projPoint28q (by decide : (6 : Fin 8) ≠ 7)) =
      projStabilizer8 (projPoint28p (by decide : (6 : Fin 8) ≠ 7)) := by
  ext σ
  simp only [mem_projStabilizer8_iff]
  have hp : permProjAct8 σ (projPoint28p (by decide : (6 : Fin 8) ≠ 7)) =
      projPoint28p (σ.injective.ne (by decide : (6 : Fin 8) ≠ 7)) := by
    simp only [projPoint28p, permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simp [permHyperplaneAct8_point28p]⟩
  have hq : permProjAct8 σ (projPoint28q (by decide : (6 : Fin 8) ≠ 7)) =
      projPoint28q (σ.injective.ne (by decide : (6 : Fin 8) ≠ 7)) := by
    simp only [projPoint28q, permProjAct8_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simp [permHyperplaneAct8_point28q]⟩
  rw [hp, hq, projPoint28q_eq_iff, projPoint28p_eq_iff]

theorem card_stabilizer_projPoint28q :
    Nat.card (projStabilizer8 (projPoint28q (by decide : (6 : Fin 8) ≠ 7))) =
      Nat.factorial 6 * 2 := by
  rw [projStabilizer8_projPoint28q_eq]; exact card_stabilizer_projPoint28p

/-- The projective orbit of $q^{28}_{67} = [1,1,1,1,1,1,-3,-3]$ has size $28$ (`action.tex:186`). -/
theorem card_orbit_projPoint28q :
    Nat.card (projOrbit8 (projPoint28q (by decide : (6 : Fin 8) ≠ 7))) = 28 := by
  have hprod := card_projOrbit8_mul_card_projStabilizer8
    (projPoint28q (by decide : (6 : Fin 8) ≠ 7))
  rw [card_stabilizer_projPoint28q] at hprod
  have hfact : Nat.factorial 8 = 28 * (Nat.factorial 6 * 2) := by decide
  rw [hfact] at hprod
  exact Nat.mul_right_cancel (by decide : 0 < Nat.factorial 6 * 2) hprod

end

end Papers.arxiv_2003_01528
