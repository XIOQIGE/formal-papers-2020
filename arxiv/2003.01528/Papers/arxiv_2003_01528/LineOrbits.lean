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

public import Papers.arxiv_2003_01528.SubspaceOrbits

/-!
# Orbit-Stabilizer Decomposition for Special $\mathbf{CP}^1$ Orbits

Formalizes the transitivity of $\mathcal{S}_8$ on the $28$-lines, Table 2.3
(`action.tex:229-265`) orbit sizes, set-wise and point-wise projective stabilizer orders, and
restricted-action quotients, and the point-wise stabilizer discrepancy for $\mathcal{L}^1_{280}$
(`action.tex:257`) of Scott Crass, *Solving the octic by iteration in six dimensions*
(`arXiv:2003.01528v1`), under standard Lean axioms.

## Main declarations

- `map_line28`, `line28_transitive`, `subspaceOrbit8_line28_eq_allLines28`: $\mathcal{S}_8$
  action on $\mathcal{L}^1_{28_{ij}}$ and equality of the orbit with `allLines28`.
- `line28_orbit_stab`, `line168_orbit_stab`, `line210_orbit_stab`, `line280_orbit_stab`,
  `lineM280_orbit_stab`: exact orbit sizes, set-wise and point-wise stabilizer orders, and
  restricted-action quotient orders for Table 2.3.
- `erratum_line280_pointStab`: verification that `projSubspacePointStab8 line280` has order
  $72 = |\mathcal{S}_3^2 \times \mathbf{Z}_2|$ rather than $12 = |\mathcal{S}_3 \times
  \mathbf{Z}_2|$ (`action.tex:257`).

## Source correspondence

- `action.tex:229-265` (Table 2.3): `map_line28`–`lineM280_orbit_stab`.

## Formalization Notes

- `action.tex:257`: Table 2.3 row $\mathcal{L}^1_{280}$ prints point-wise stabilizer
  $\mathcal{S}_3 \times \mathbf{Z}_2$ (order $12$) instead of $\mathcal{S}_3^2 \times \mathbf{Z}_2$
  (order $72$); the restricted action quotient $(\mathcal{S}_3^2 \times \mathbf{Z}_2^2) /
  (\mathcal{S}_3^2 \times \mathbf{Z}_2) \cong \mathbf{Z}_2$ remains of order $2$
  (`erratum_line280_pointStab`, `line280_orbit_stab`).
-/

namespace Papers.arxiv_2003_01528

public section

private lemma perm_apply_inv' {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := by simp

private lemma card_subsingleton_subgroup {G : Type*} [Group G] (H : Subgroup G)
    (hH : ∀ g ∈ H, g = 1) : Nat.card H = 1 := by
  have : Subsingleton H := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hH a ha).trans (hH b hb).symm)⟩
  exact Nat.card_unique

private lemma card_swap_subgroup_fin3 (H : Subgroup (Equiv.Perm (Fin 3))) (a b : Fin 3)
    (hab : a ≠ b) (hH : ∀ π : Equiv.Perm (Fin 3), π ∈ H ↔ π = 1 ∨ π = Equiv.swap a b) :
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

private def blkLine28 : Fin 8 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 2]
private def blkLine168 : Fin 8 → Fin 3 := ![0, 0, 1, 1, 1, 1, 1, 2]
private def blkLine210 : Fin 8 → Fin 3 := ![0, 0, 1, 1, 2, 2, 2, 2]
private def blkLine280 : Fin 8 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2, 2]
private def blkLineM280 : Fin 8 → Fin 3 := ![0, 0, 0, 1, 1, 1, 1, 2]

private lemma blkLine28_surj : Function.Surjective blkLine28 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩]

private lemma blkLine168_surj : Function.Surjective blkLine168 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨7, rfl⟩]

private lemma blkLine210_surj : Function.Surjective blkLine210 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨4, rfl⟩]

private lemma blkLine280_surj : Function.Surjective blkLine280 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨5, rfl⟩]

private lemma blkLineM280_surj : Function.Surjective blkLineM280 := by
  intro b; fin_cases b <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨7, rfl⟩]

private lemma line28_67_eq_blockSubspace : line28 6 7 = blockSubspace blkLine28 := by
  ext x
  rw [mem_line28_iff, mem_blockSubspace_iff]
  have hzero : ∀ k : Fin 8, blkLine28 k = 0 ↔ k ≠ 6 ∧ k ≠ 7 := fun k ↦ by
    fin_cases k <;> decide
  constructor
  · intro h i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkLine28 k with
        | 0 => x.1 0 | 1 => x.1 6 | 2 => x.1 7 := by
      intro k
      fin_cases k <;>
        first
        | rfl
        | exact h _ 0 (by decide) (by decide) (by decide) (by decide)
    rw [rep i, rep j, hij]
  · intro h m n hm6 hm7 hn6 hn7
    exact h m n (((hzero m).mpr ⟨hm6, hm7⟩).trans ((hzero n).mpr ⟨hn6, hn7⟩).symm)

private lemma line168_eq_blockSubspace : line168 = blockSubspace blkLine168 := by
  ext x
  rw [mem_line168_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h23, h24, h25, h26⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkLine168 k with
        | 0 => x.1 0 | 1 => x.1 2 | 2 => x.1 7 := by
      intro k; fin_cases k <;> simp [blkLine168, ← h01, ← h23, ← h24, ← h25, ← h26]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 2 3 rfl, h 2 4 rfl, h 2 5 rfl, h 2 6 rfl⟩

private lemma line210_eq_blockSubspace : line210 = blockSubspace blkLine210 := by
  ext x
  rw [mem_line210_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h23, h45, h46, h47⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkLine210 k with
        | 0 => x.1 0 | 1 => x.1 2 | 2 => x.1 4 := by
      intro k; fin_cases k <;> simp [blkLine210, ← h01, ← h23, ← h45, ← h46, ← h47]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 2 3 rfl, h 4 5 rfl, h 4 6 rfl, h 4 7 rfl⟩

private lemma line280_eq_blockSubspace : line280 = blockSubspace blkLine280 := by
  ext x
  rw [mem_line280_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h23, h24, h56, h57⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkLine280 k with
        | 0 => x.1 0 | 1 => x.1 2 | 2 => x.1 5 := by
      intro k; fin_cases k <;> simp [blkLine280, ← h01, ← h23, ← h24, ← h56, ← h57]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 2 3 rfl, h 2 4 rfl, h 5 6 rfl, h 5 7 rfl⟩

private lemma lineM280_eq_blockSubspace : lineM280 = blockSubspace blkLineM280 := by
  ext x
  rw [mem_lineM280_iff, mem_blockSubspace_iff]
  constructor
  · rintro ⟨h01, h02, h34, h35, h36⟩ i j hij
    have rep : ∀ k : Fin 8, x.1 k = match blkLineM280 k with
        | 0 => x.1 0 | 1 => x.1 3 | 2 => x.1 7 := by
      intro k; fin_cases k <;> simp [blkLineM280, ← h01, ← h02, ← h34, ← h35, ← h36]
    rw [rep i, rep j, hij]
  · intro h
    exact ⟨h 0 1 rfl, h 0 2 rfl, h 3 4 rfl, h 3 5 rfl, h 3 6 rfl⟩

private lemma exists_perm_six_seven {p q : Fin 8} (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin 8), σ 6 = p ∧ σ 7 = q := by
  by_cases hp7 : p = 7
  · subst hp7
    by_cases hq6 : q = 6
    · subst hq6; exact ⟨Equiv.swap 6 7, by decide, by decide⟩
    · refine ⟨Equiv.swap 6 q * Equiv.swap 6 7, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (by decide : (7 : Fin 8) ≠ 6) hpq
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_left]
  · refine ⟨Equiv.swap 7 q * Equiv.swap 6 p, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hp7 hpq
    · have h7 : (Equiv.swap (6 : Fin 8) p) 7 = 7 :=
        Equiv.swap_apply_of_ne_of_ne (by decide : (7 : Fin 8) ≠ 6) (Ne.symm hp7)
      simp [h7]

/-- $\mathcal{S}_8$-action on $28$-lines (`action.tex:242-245`):
`σ • line28 i j = line28 (σ i) (σ j)` and every $28$-line lies in the orbit of `line28 6 7`. -/
theorem map_line28 (σ : Equiv.Perm (Fin 8)) (i j : Fin 8) :
    Submodule.map (permHyperplaneAct8 σ) (line28 i j) = line28 (σ i) (σ j) := by
  ext x
  rw [Submodule.mem_map, mem_line28_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ m n hmi hmj hni hnj
    rw [mem_line28_iff] at hy
    simp only [permHyperplaneAct8_coe_apply]
    exact hy (σ⁻¹ m) (σ⁻¹ n)
      (fun h ↦ hmi (by rw [← h, perm_apply_inv']))
      (fun h ↦ hmj (by rw [← h, perm_apply_inv']))
      (fun h ↦ hni (by rw [← h, perm_apply_inv']))
      (fun h ↦ hnj (by rw [← h, perm_apply_inv']))
  · intro hx
    refine ⟨permHyperplaneAct8 σ⁻¹ x, ?_, ?_⟩
    · rw [mem_line28_iff]
      intro m n hmi hmj hni hnj
      simp only [permHyperplaneAct8_coe_apply, inv_inv]
      exact hx (σ m) (σ n) (fun h ↦ hmi (σ.injective h)) (fun h ↦ hmj (σ.injective h))
        (fun h ↦ hni (σ.injective h)) (fun h ↦ hnj (σ.injective h))
    · apply traceZeroHyperplane8_ext; intro k; simp [permHyperplaneAct8_coe_apply]

theorem line28_transitive {p q : Fin 8} (hpq : p ≠ q) :
    line28 p q ∈ subspaceOrbit8 (line28 6 7) := by
  obtain ⟨σ, hσ6, hσ7⟩ := exists_perm_six_seven hpq
  rw [mem_subspaceOrbit8_iff]
  refine ⟨σ, ?_⟩
  rw [map_line28, hσ6, hσ7]

theorem subspaceOrbit8_line28_eq_allLines28 :
    subspaceOrbit8 (line28 6 7) = (allLines28 : Set (Submodule ℂ traceZeroHyperplane8)) := by
  ext L
  rw [mem_subspaceOrbit8_iff, SetLike.mem_coe, mem_allLines28_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [map_line28]
    have hne : σ 6 ≠ σ 7 := σ.injective.ne (by decide)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨σ 6, σ 7, hlt, rfl⟩
    · exact ⟨σ 7, σ 6, hgt, line28_comm (σ 6) (σ 7)⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact (mem_subspaceOrbit8_iff _ _).mp (line28_transitive (ne_of_lt hij))

theorem line28_orbit_stab :
    Nat.card (subspaceOrbit8 (line28 6 7)) = 28 ∧
    Nat.card (subspaceSetStab8 (line28 6 7)) = 1440 ∧
    Nat.card (projSubspacePointStab8 (line28 6 7)) = 720 ∧
    Nat.card ((subspaceSetStab8 (line28 6 7)) ⧸
      ((projSubspacePointStab8 (line28 6 7)).subgroupOf (subspaceSetStab8 (line28 6 7)))) = 2 := by
  rw [line28_67_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkLine28) = 2 := by
    refine card_swap_subgroup_fin3 (BlockAuto blkLine28) 1 2 (by decide) fun π ↦ ?_
    have hc : ∀ q : Fin 3, Fintype.card {i : Fin 8 // blkLine28 i = q} =
        if q = 0 then 6 else 1 := fun q ↦ by fin_cases q <;> decide
    rw [mem_BlockAuto_iff]
    constructor
    · intro h
      have hp0 : π 0 = 0 := by
        have h0 := h 0; rw [hc, hc] at h0
        by_contra hne; split_ifs at h0 <;> simp_all
      have hp1 : π 1 = 1 ∨ π 1 = 2 := by
        have hne := π.injective.ne (by decide : (1 : Fin 3) ≠ 0)
        simp only [Fin.ext_iff] at hp0 hne ⊢; omega
      have hp2 : π 2 = 1 ∨ π 2 = 2 := by
        have hne := π.injective.ne (by decide : (2 : Fin 3) ≠ 0)
        simp only [Fin.ext_iff] at hp0 hne ⊢; omega
      have hne12 : π 1 ≠ π 2 := π.injective.ne (by decide)
      rcases hp1 with h1 | h1
      · left; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
          simp only [Equiv.Perm.one_apply, hp0, h1]
        simp only [Fin.ext_iff] at h1 hp2 hne12 ⊢; omega
      · right; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
        · simp [hp0, Equiv.swap_apply_of_ne_of_ne]
        · simp [h1]
        · simp only [Equiv.swap_apply_right]
          simp only [Fin.ext_iff] at h1 hp2 hne12 ⊢; change (π 2).1 = 1; omega
    · rintro (rfl | rfl) b
      · rfl
      · fin_cases b <;> decide
  have h := blockSubspace_orbit_stab_cards blkLine28 blkLine28_surj (by omega)
    (by decide : (∏ b : Fin 3, Nat.factorial (Fintype.card {i // blkLine28 i = b})) = 720) hauto
  have hq := blockSubspace_quotient_card blkLine28 blkLine28_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 28 * (2 * 720) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 2 * 720) hmul

theorem line168_orbit_stab :
    Nat.card (subspaceOrbit8 line168) = 168 ∧
    Nat.card (subspaceSetStab8 line168) = 240 ∧
    Nat.card (projSubspacePointStab8 line168) = 240 ∧
    Nat.card ((subspaceSetStab8 line168) ⧸
      ((projSubspacePointStab8 line168).subgroupOf (subspaceSetStab8 line168))) = 1 := by
  rw [line168_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkLine168) = 1 := by
    refine card_subsingleton_subgroup (BlockAuto blkLine168) fun π hπ ↦ ?_
    have hc : ∀ q : Fin 3, Fintype.card {i : Fin 8 // blkLine168 i = q} =
        if q = 0 then 2 else if q = 1 then 5 else 1 := fun q ↦ by fin_cases q <;> decide
    rw [mem_BlockAuto_iff] at hπ
    have hp0 : π 0 = 0 := by
      have h0 := hπ 0; rw [hc, hc] at h0; by_contra hne; split_ifs at h0 <;> simp_all
    have hp1 : π 1 = 1 := by
      have h1 := hπ 1; rw [hc, hc] at h1; by_contra hne; split_ifs at h1 <;> simp_all
    have hp2 : π 2 = 2 := by
      have hne0 := π.injective.ne (by decide : (2 : Fin 3) ≠ 0)
      have hne1 := π.injective.ne (by decide : (2 : Fin 3) ≠ 1)
      simp only [Fin.ext_iff] at hp0 hp1 hne0 hne1 ⊢
      omega
    ext x
    rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
      simp [hp0, hp1, hp2]
  have h := blockSubspace_orbit_stab_cards blkLine168 blkLine168_surj (by omega)
    (by decide : (∏ b : Fin 3, Nat.factorial (Fintype.card {i // blkLine168 i = b})) = 240) hauto
  have hq := blockSubspace_quotient_card blkLine168 blkLine168_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 168 * (1 * 240) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 1 * 240) hmul

theorem line210_orbit_stab :
    Nat.card (subspaceOrbit8 line210) = 210 ∧
    Nat.card (subspaceSetStab8 line210) = 192 ∧
    Nat.card (projSubspacePointStab8 line210) = 96 ∧
    Nat.card ((subspaceSetStab8 line210) ⧸
      ((projSubspacePointStab8 line210).subgroupOf (subspaceSetStab8 line210))) = 2 := by
  rw [line210_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkLine210) = 2 := by
    refine card_swap_subgroup_fin3 (BlockAuto blkLine210) 0 1 (by decide) fun π ↦ ?_
    have hc : ∀ q : Fin 3, Fintype.card {i : Fin 8 // blkLine210 i = q} =
        if q = 2 then 4 else 2 := fun q ↦ by fin_cases q <;> decide
    rw [mem_BlockAuto_iff]
    constructor
    · intro h
      have hp2 : π 2 = 2 := by
        have h2 := h 2; rw [hc, hc] at h2; by_contra hne; split_ifs at h2 <;> simp_all
      have hp0 : π 0 = 0 ∨ π 0 = 1 := by
        have hne := π.injective.ne (by decide : (0 : Fin 3) ≠ 2)
        simp only [Fin.ext_iff] at hp2 hne ⊢; omega
      have hp1 : π 1 = 0 ∨ π 1 = 1 := by
        have hne := π.injective.ne (by decide : (1 : Fin 3) ≠ 2)
        simp only [Fin.ext_iff] at hp2 hne ⊢; omega
      have hne01 : π 0 ≠ π 1 := π.injective.ne (by decide)
      rcases hp0 with h0 | h0
      · left; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
          simp only [Equiv.Perm.one_apply, h0, hp2]
        simp only [Fin.ext_iff] at h0 hp1 hne01 ⊢; omega
      · right; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
        · simp [h0]
        · simp only [Equiv.swap_apply_right]
          simp only [Fin.ext_iff] at h0 hp1 hne01 ⊢; change (π 1).1 = 0; omega
        · simp [hp2, Equiv.swap_apply_of_ne_of_ne]
    · rintro (rfl | rfl) b
      · rfl
      · fin_cases b <;> decide
  have h := blockSubspace_orbit_stab_cards blkLine210 blkLine210_surj (by omega)
    (by decide : (∏ b : Fin 3, Nat.factorial (Fintype.card {i // blkLine210 i = b})) = 96) hauto
  have hq := blockSubspace_quotient_card blkLine210 blkLine210_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 210 * (2 * 96) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 2 * 96) hmul

theorem line280_orbit_stab :
    Nat.card (subspaceOrbit8 line280) = 280 ∧
    Nat.card (subspaceSetStab8 line280) = 144 ∧
    Nat.card (projSubspacePointStab8 line280) = 72 ∧
    Nat.card ((subspaceSetStab8 line280) ⧸
      ((projSubspacePointStab8 line280).subgroupOf (subspaceSetStab8 line280))) = 2 := by
  rw [line280_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkLine280) = 2 := by
    refine card_swap_subgroup_fin3 (BlockAuto blkLine280) 1 2 (by decide) fun π ↦ ?_
    have hc : ∀ q : Fin 3, Fintype.card {i : Fin 8 // blkLine280 i = q} =
        if q = 0 then 2 else 3 := fun q ↦ by fin_cases q <;> decide
    rw [mem_BlockAuto_iff]
    constructor
    · intro h
      have hp0 : π 0 = 0 := by
        have h0 := h 0; rw [hc, hc] at h0; by_contra hne; split_ifs at h0 <;> simp_all
      have hp1 : π 1 = 1 ∨ π 1 = 2 := by
        have hne := π.injective.ne (by decide : (1 : Fin 3) ≠ 0)
        simp only [Fin.ext_iff] at hp0 hne ⊢; omega
      have hp2 : π 2 = 1 ∨ π 2 = 2 := by
        have hne := π.injective.ne (by decide : (2 : Fin 3) ≠ 0)
        simp only [Fin.ext_iff] at hp0 hne ⊢; omega
      have hne12 : π 1 ≠ π 2 := π.injective.ne (by decide)
      rcases hp1 with h1 | h1
      · left; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
          simp only [Equiv.Perm.one_apply, hp0, h1]
        simp only [Fin.ext_iff] at h1 hp2 hne12 ⊢; omega
      · right; ext x
        rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
        · simp [hp0, Equiv.swap_apply_of_ne_of_ne]
        · simp [h1]
        · simp only [Equiv.swap_apply_right]
          simp only [Fin.ext_iff] at h1 hp2 hne12 ⊢; change (π 2).1 = 1; omega
    · rintro (rfl | rfl) b
      · rfl
      · fin_cases b <;> decide
  have h := blockSubspace_orbit_stab_cards blkLine280 blkLine280_surj (by omega)
    (by decide : (∏ b : Fin 3, Nat.factorial (Fintype.card {i // blkLine280 i = b})) = 72) hauto
  have hq := blockSubspace_quotient_card blkLine280 blkLine280_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 280 * (2 * 72) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 2 * 72) hmul

/-- Source discrepancy verification (`action.tex:257`): Table 2.3 row $\mathcal{L}^1_{280}$ prints
point-wise stabilizer $\mathcal{S}_3 \times \mathbf{Z}_2$ (order $12$) instead of
$\mathcal{S}_3^2 \times \mathbf{Z}_2$ (order $72$), while the restricted action remains
$(\mathcal{S}_3^2 \times \mathbf{Z}_2^2) / (\mathcal{S}_3^2 \times \mathbf{Z}_2) \cong
\mathbf{Z}_2$. -/
theorem erratum_line280_pointStab :
    Nat.card (projSubspacePointStab8 line280) = 72 ∧
    Nat.card (projSubspacePointStab8 line280) ≠ 12 := by
  have h := line280_orbit_stab.2.2.1
  exact ⟨h, by omega⟩

theorem lineM280_orbit_stab :
    Nat.card (subspaceOrbit8 lineM280) = 280 ∧
    Nat.card (subspaceSetStab8 lineM280) = 144 ∧
    Nat.card (projSubspacePointStab8 lineM280) = 144 ∧
    Nat.card ((subspaceSetStab8 lineM280) ⧸
      ((projSubspacePointStab8 lineM280).subgroupOf (subspaceSetStab8 lineM280))) = 1 := by
  rw [lineM280_eq_blockSubspace]
  have hauto : Nat.card (BlockAuto blkLineM280) = 1 := by
    refine card_subsingleton_subgroup (BlockAuto blkLineM280) fun π hπ ↦ ?_
    have hc : ∀ q : Fin 3, Fintype.card {i : Fin 8 // blkLineM280 i = q} =
        if q = 0 then 3 else if q = 1 then 4 else 1 := fun q ↦ by fin_cases q <;> decide
    rw [mem_BlockAuto_iff] at hπ
    have hp0 : π 0 = 0 := by
      have h0 := hπ 0; rw [hc, hc] at h0; by_contra hne; split_ifs at h0 <;> simp_all
    have hp1 : π 1 = 1 := by
      have h1 := hπ 1; rw [hc, hc] at h1; by_contra hne; split_ifs at h1 <;> simp_all
    have hp2 : π 2 = 2 := by
      have hne0 := π.injective.ne (by decide : (2 : Fin 3) ≠ 0)
      have hne1 := π.injective.ne (by decide : (2 : Fin 3) ≠ 1)
      simp only [Fin.ext_iff] at hp0 hp1 hne0 hne1 ⊢
      omega
    ext x
    rcases (by revert x; decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
      simp [hp0, hp1, hp2]
  have h := blockSubspace_orbit_stab_cards blkLineM280 blkLineM280_surj (by omega)
    (by decide : (∏ b : Fin 3, Nat.factorial (Fintype.card {i // blkLineM280 i = b})) = 144) hauto
  have hq := blockSubspace_quotient_card blkLineM280 blkLineM280_surj (by omega) hauto
  refine ⟨?_, h.2.1, h.1, hq⟩
  have hmul := h.2.2
  have hfact : Nat.factorial 8 = 280 * (1 * 144) := by decide
  rw [hfact] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 1 * 144) hmul

end

end Papers.arxiv_2003_01528
