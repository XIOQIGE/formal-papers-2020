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

public import Papers.arxiv_2003_01528.SpecialOrbits

/-!
# Special Plane and Line Orbits and the $28$-Line $K_8$ Configuration

Formalizes Section 2.3 (`action.tex:151-266`, including Tables 2.2–2.3 and Figure 1) of Scott
Crass, *Solving the octic by iteration in six dimensions* (`arXiv:2003.01528v1`), under standard
Lean axioms.

## Main declarations

- `plane56`, `plane105`, `plane280`, `plane420`, `plane840` and
  `finrank_plane56`–`finrank_plane840`:
  Table 2.2 fundamental $\mathbf{CP}^2$ orbits as intersections of $28$-hyperplanes,
  each of complex vector-space dimension $3$.
- `line28`, `line28_six_seven_eq_inf`, `line168`, `line210`, `line280`, `lineM280` and
  `finrank_line28`–`finrank_lineM280`: Table 2.3 special $\mathbf{CP}^1$ orbits as
  intersections of $28$-hyperplanes, each of complex vector-space dimension $2$.
- `point8_mem_line28_iff`, `point8_mem_line28_left`, `point8_mem_line28_right`,
  `line28_eq_span_point8`, `allLines28`, `card_allLines28`, `card_line28_through_point8`,
  `line28_inf_nontrivial_iff`, `proj_mem_line28_inter_iff`: the complete-graph $K_8$ incidence
  geometry of the $28$-lines and $8$-points (Figure 1, `action.tex:154-167`).

## Source correspondence

- `action.tex:154-167` (Figure 1): `line28`, `point8_mem_line28_left`, `point8_mem_line28_right`,
  `card_line28_through_point8`, `line28_inf_nontrivial_iff`, `proj_mem_line28_inter_iff`.
- `action.tex:192-227` (Table 2.2): `plane56`–`plane840` and their `finrank = 3` theorems.
- `action.tex:229-265` (Table 2.3): `line28`–`lineM280` and their `finrank = 2` theorems.
-/

namespace Papers.arxiv_2003_01528

public section

/-! ### Table 2.2: Fundamental $\mathbf{CP}^2$ Orbits -/

/-- Representative $56$-plane $\mathcal{L}^2_{56}$ (`action.tex:205-207`). -/
def plane56 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 0 2 ⊓ hyperplane28 0 3 ⊓ hyperplane28 0 4

theorem mem_plane56_iff (x : traceZeroHyperplane8) :
    x ∈ plane56 ↔ x.1 0 = x.1 1 ∧ x.1 0 = x.1 2 ∧ x.1 0 = x.1 3 ∧ x.1 0 = x.1 4 := by
  simp only [plane56, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

/-- Representative $105$-plane $\mathcal{L}^2_{105}$ (`action.tex:209-211`). -/
def plane105 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 4 5 ⊓ hyperplane28 6 7

theorem mem_plane105_iff (x : traceZeroHyperplane8) :
    x ∈ plane105 ↔ x.1 0 = x.1 1 ∧ x.1 2 = x.1 3 ∧ x.1 4 = x.1 5 ∧ x.1 6 = x.1 7 := by
  simp only [plane105, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

/-- Representative $280$-plane $\mathcal{L}^2_{280}$ (`action.tex:213-215`). -/
def plane280 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 0 2 ⊓ hyperplane28 3 4 ⊓ hyperplane28 3 5

theorem mem_plane280_iff (x : traceZeroHyperplane8) :
    x ∈ plane280 ↔ x.1 0 = x.1 1 ∧ x.1 0 = x.1 2 ∧ x.1 3 = x.1 4 ∧ x.1 3 = x.1 5 := by
  simp only [plane280, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

/-- Representative $420$-plane $\mathcal{L}^2_{420}$ (`action.tex:217-219`). -/
def plane420 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓ hyperplane28 2 5

theorem mem_plane420_iff (x : traceZeroHyperplane8) :
    x ∈ plane420 ↔ x.1 0 = x.1 1 ∧ x.1 2 = x.1 3 ∧ x.1 2 = x.1 4 ∧ x.1 2 = x.1 5 := by
  simp only [plane420, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

/-- Representative $840$-plane $\mathcal{L}^2_{840}$ (`action.tex:221-223`). -/
def plane840 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 4 5 ⊓ hyperplane28 4 6

theorem mem_plane840_iff (x : traceZeroHyperplane8) :
    x ∈ plane840 ↔ x.1 0 = x.1 1 ∧ x.1 2 = x.1 3 ∧ x.1 4 = x.1 5 ∧ x.1 4 = x.1 6 := by
  simp only [plane840, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

private def mkSubspaceEquiv {n : ℕ} (S : Submodule ℂ traceZeroHyperplane8)
    (toC : S →ₗ[ℂ] (Fin n → ℂ)) (fromC : (Fin n → ℂ) →ₗ[ℂ] S)
    (h1 : ∀ u, toC (fromC u) = u) (h2 : ∀ x, fromC (toC x) = x) : S ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofLinearMap toC fromC (LinearMap.ext h1) (LinearMap.ext h2)

private theorem sum_coord_eq_zero {n : ℕ} (M : Fin 8 → Fin n → ℂ)
    (htr : ∀ m, (∑ i, M i m) = 0) (u : Fin n → ℂ) :
    (fun i ↦ ∑ k, M i k * u k) ∈ traceZeroHyperplane8 := by
  rw [mem_traceZeroHyperplane8_iff, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, htr, zero_mul, Finset.sum_const_zero]

private theorem finrank_subspace_of_coord {n : ℕ} (S : Submodule ℂ traceZeroHyperplane8)
    (idx : Fin n → Fin 8) (M : Fin 8 → Fin n → ℂ)
    (htr : ∀ m, (∑ i, M i m) = 0)
    (hmem : ∀ u : Fin n → ℂ,
      (⟨fun i ↦ ∑ k, M i k * u k, sum_coord_eq_zero M htr u⟩ : traceZeroHyperplane8) ∈ S)
    (hidx : ∀ k : Fin n, ∀ j : Fin n, M (idx k) j = if j = k then 1 else 0)
    (hrec : ∀ x : traceZeroHyperplane8, x ∈ S → ∀ i : Fin 8,
      ∑ k, M i k * x.1 (idx k) = x.1 i) :
    Module.finrank ℂ S = n := by
  let toC : S →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x k ↦ x.1.1 (idx k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fromC : (Fin n → ℂ) →ₗ[ℂ] S :=
    { toFun := fun u ↦ ⟨⟨fun i ↦ ∑ k, M i k * u k, sum_coord_eq_zero M htr u⟩, hmem u⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext; apply traceZeroHyperplane8_ext; intro i
        simp_rw [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        apply Subtype.ext; apply traceZeroHyperplane8_ext; intro i
        simp_rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
          ← Finset.mul_sum, RingHom.id_apply] }
  have h1 : ∀ u, toC (fromC u) = u := fun u ↦ by
    ext k; simp [toC, fromC, hidx k]
  have h2 : ∀ x : S, fromC (toC x) = x := fun ⟨x, hx⟩ ↦ by
    apply Subtype.ext; apply traceZeroHyperplane8_ext; intro i
    exact hrec x hx i
  rw [LinearEquiv.finrank_eq (mkSubspaceEquiv S toC fromC h1 h2), Module.finrank_pi]
  simp

theorem finrank_plane56 : Module.finrank ℂ plane56 = 3 := by
  refine finrank_subspace_of_coord plane56 ![5, 6, 7]
    (fun i ↦ match i with
      | 0 | 1 | 2 | 3 | 4 => ![-(1 / 5 : ℂ), -(1 / 5 : ℂ), -(1 / 5 : ℂ)]
      | 5 => ![1, 0, 0] | 6 => ![0, 1, 0] | 7 => ![0, 0, 1])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [plane56, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [plane56, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨h01, h02⟩, h03⟩, h04⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h02, ← h03, ← h04] at htr
  fin_cases i <;> simp [Fin.sum_univ_three, ← h01, ← h02, ← h03, ← h04] <;>
    linear_combination -htr / 5

theorem finrank_plane105 : Module.finrank ℂ plane105 = 3 := by
  refine finrank_subspace_of_coord plane105 ![0, 2, 4]
    (fun i ↦ match i with
      | 0 | 1 => ![1, 0, 0] | 2 | 3 => ![0, 1, 0] | 4 | 5 => ![0, 0, 1]
      | 6 | 7 => ![-1, -1, -1])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [plane105, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [plane105, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨h01, h23⟩, h45⟩, h67⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h23, ← h45, ← h67] at htr
  fin_cases i <;> simp [Fin.sum_univ_three, ← h01, ← h23, ← h45, ← h67] <;>
    linear_combination -htr / 2

theorem finrank_plane280 : Module.finrank ℂ plane280 = 3 := by
  refine finrank_subspace_of_coord plane280 ![0, 3, 6]
    (fun i ↦ match i with
      | 0 | 1 | 2 => ![1, 0, 0] | 3 | 4 | 5 => ![0, 1, 0] | 6 => ![0, 0, 1]
      | 7 => ![-3, -3, -1])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [plane280, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [plane280, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨h01, h02⟩, h34⟩, h35⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h02, ← h34, ← h35] at htr
  (fin_cases i <;> simp [Fin.sum_univ_three, ← h01, ← h02, ← h34, ← h35]);
    linear_combination -htr

theorem finrank_plane420 : Module.finrank ℂ plane420 = 3 := by
  refine finrank_subspace_of_coord plane420 ![0, 2, 6]
    (fun i ↦ match i with
      | 0 | 1 => ![1, 0, 0] | 2 | 3 | 4 | 5 => ![0, 1, 0] | 6 => ![0, 0, 1]
      | 7 => ![-2, -4, -1])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [plane420, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [plane420, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨h01, h23⟩, h24⟩, h25⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h23, ← h24, ← h25] at htr
  (fin_cases i <;> simp [Fin.sum_univ_three, ← h01, ← h23, ← h24, ← h25]);
    linear_combination -htr

theorem finrank_plane840 : Module.finrank ℂ plane840 = 3 := by
  refine finrank_subspace_of_coord plane840 ![0, 2, 4]
    (fun i ↦ match i with
      | 0 | 1 => ![1, 0, 0] | 2 | 3 => ![0, 1, 0] | 4 | 5 | 6 => ![0, 0, 1]
      | 7 => ![-2, -2, -3])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [plane840, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [plane840, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨h01, h23⟩, h45⟩, h46⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h23, ← h45, ← h46] at htr
  (fin_cases i <;> simp [Fin.sum_univ_three, ← h01, ← h23, ← h45, ← h46]);
    linear_combination -htr

/-! ### Table 2.3 & Figure 1: Special $\mathbf{CP}^1$ Orbits -/

/-- The $28$-line $\mathcal{L}^1_{28_{pq}}$ ($p \neq q$), defined as the intersection of all
$\mathcal{L}^5_{28_{mn}}$ for $m, n \notin \{p, q\}$ (`action.tex:242-245`). -/
def line28 (p q : Fin 8) : Submodule ℂ traceZeroHyperplane8 :=
  ⨅ (m : Fin 8) (_ : m ≠ p ∧ m ≠ q) (n : Fin 8) (_ : n ≠ p ∧ n ≠ q), hyperplane28 m n

theorem mem_line28_iff (p q : Fin 8) (x : traceZeroHyperplane8) :
    x ∈ line28 p q ↔ ∀ m n : Fin 8, m ≠ p → m ≠ q → n ≠ p → n ≠ q → x.1 m = x.1 n := by
  simp only [line28, Submodule.mem_iInf, mem_hyperplane28_iff]
  exact ⟨fun h m n hmp hmq hnp hnq ↦ h m ⟨hmp, hmq⟩ n ⟨hnp, hnq⟩,
    fun h m ⟨hmp, hmq⟩ n ⟨hnp, hnq⟩ ↦ h m n hmp hmq hnp hnq⟩

/-- Representative check matching Table 2.3 row 1 (`action.tex:242-245`): for $(p,q) = (6,7)$,
`line28 6 7` equals the $5$-fold intersection
$\mathcal{L}^5_{28_{01}} \cap \mathcal{L}^5_{28_{02}} \cap \mathcal{L}^5_{28_{03}} \cap
\mathcal{L}^5_{28_{04}} \cap \mathcal{L}^5_{28_{05}}$. -/
theorem line28_six_seven_eq_inf :
    line28 6 7 =
      hyperplane28 0 1 ⊓ hyperplane28 0 2 ⊓ hyperplane28 0 3 ⊓
        hyperplane28 0 4 ⊓ hyperplane28 0 5 := by
  ext x
  simp only [mem_line28_iff, Submodule.mem_inf, mem_hyperplane28_iff]
  constructor
  · intro h
    exact ⟨⟨⟨⟨h 0 1 (by decide) (by decide) (by decide) (by decide),
      h 0 2 (by decide) (by decide) (by decide) (by decide)⟩,
      h 0 3 (by decide) (by decide) (by decide) (by decide)⟩,
      h 0 4 (by decide) (by decide) (by decide) (by decide)⟩,
      h 0 5 (by decide) (by decide) (by decide) (by decide)⟩
  · rintro ⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩ m n hm6 hm7 hn6 hn7
    have hm0 : x.1 m = x.1 0 := by fin_cases m <;> simp_all
    have hn0 : x.1 n = x.1 0 := by fin_cases n <;> simp_all
    rw [hm0, hn0]

/-- Representative $168$-line $\mathcal{L}^1_{168}$ (`action.tex:247-249`). -/
def line168 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓ hyperplane28 2 5 ⊓ hyperplane28 2 6

theorem mem_line168_iff (x : traceZeroHyperplane8) :
    x ∈ line168 ↔ x.1 0 = x.1 1 ∧ x.1 2 = x.1 3 ∧ x.1 2 = x.1 4 ∧ x.1 2 = x.1 5 ∧
      x.1 2 = x.1 6 := by
  simp only [line168, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

/-- Representative $210$-line $\mathcal{L}^1_{210}$ (`action.tex:251-253`). -/
def line210 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 4 5 ⊓ hyperplane28 4 6 ⊓ hyperplane28 4 7

theorem mem_line210_iff (x : traceZeroHyperplane8) :
    x ∈ line210 ↔ x.1 0 = x.1 1 ∧ x.1 2 = x.1 3 ∧ x.1 4 = x.1 5 ∧ x.1 4 = x.1 6 ∧
      x.1 4 = x.1 7 := by
  simp only [line210, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

/-- Representative $280$-line $\mathcal{L}^1_{280}$ (`action.tex:255-257`). -/
def line280 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 2 3 ⊓ hyperplane28 2 4 ⊓ hyperplane28 5 6 ⊓ hyperplane28 5 7

theorem mem_line280_iff (x : traceZeroHyperplane8) :
    x ∈ line280 ↔ x.1 0 = x.1 1 ∧ x.1 2 = x.1 3 ∧ x.1 2 = x.1 4 ∧ x.1 5 = x.1 6 ∧
      x.1 5 = x.1 7 := by
  simp only [line280, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

/-- Representative $280$-line $\mathcal{M}^1_{280}$ (`action.tex:259-261`). -/
def lineM280 : Submodule ℂ traceZeroHyperplane8 :=
  hyperplane28 0 1 ⊓ hyperplane28 0 2 ⊓ hyperplane28 3 4 ⊓ hyperplane28 3 5 ⊓ hyperplane28 3 6

theorem mem_lineM280_iff (x : traceZeroHyperplane8) :
    x ∈ lineM280 ↔ x.1 0 = x.1 1 ∧ x.1 0 = x.1 2 ∧ x.1 3 = x.1 4 ∧ x.1 3 = x.1 5 ∧
      x.1 3 = x.1 6 := by
  simp only [lineM280, Submodule.mem_inf, mem_hyperplane28_iff, and_assoc]

private theorem sum_two_point_const {p q : Fin 8} (hpq : p ≠ q) (a b c : ℂ) :
    (∑ m : Fin 8, if m = p then a else if m = q then b else c) = a + b + 6 * c := by
  have hsub : ({p, q} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub]
  have hsdiff : ∑ m ∈ Finset.univ \ {p, q}, (if m = p then a else if m = q then b else c) =
      ∑ _m ∈ Finset.univ \ {p, q}, c := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.2.1, hm.2.2]
  have hcard : (Finset.univ \ ({p, q} : Finset (Fin 8))).card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hpq, Finset.card_univ,
      Fintype.card_fin]
  have hpair : ∑ m ∈ ({p, q} : Finset (Fin 8)),
      (if m = p then a else if m = q then b else c) = a + b := by
    rw [Finset.sum_pair hpq]
    simp [hpq.symm]
  rw [hsdiff, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat, hpair]
  ring

private theorem exists_outside_two {p q : Fin 8} : ∃ r : Fin 8, r ≠ p ∧ r ≠ q := by
  have hcard : ({p, q} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
    have hle : ({p, q} : Finset (Fin 8)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  exact ⟨r, hr.1, hr.2⟩

/-- Every $28$-line $\mathcal{L}^1_{28_{pq}}$ ($p \neq q$) has complex vector-space dimension $2$
(hence projective dimension $1$, i.e. $\mathbf{CP}^1$). -/
theorem finrank_line28 {p q : Fin 8} (hpq : p ≠ q) : Module.finrank ℂ (line28 p q) = 2 := by
  rcases exists_outside_two (p := p) (q := q) with ⟨r, hrp, hrq⟩
  refine finrank_subspace_of_coord (line28 p q) ![p, q]
    (fun m ↦ if m = p then ![1, 0] else if m = q then ![0, 1] else ![-(1 / 6 : ℂ), -(1 / 6 : ℂ)])
    (fun k ↦ by
      fin_cases k
      · have h := sum_two_point_const hpq (1 : ℂ) 0 (-(1 / 6 : ℂ))
        convert (by norm_num : (1 : ℂ) + 0 + 6 * -(1 / 6 : ℂ) = 0) using 1
        rw [← h]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp
      · have h := sum_two_point_const hpq (0 : ℂ) 1 (-(1 / 6 : ℂ))
        convert (by norm_num : (0 : ℂ) + 1 + 6 * -(1 / 6 : ℂ) = 0) using 1
        rw [← h]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp)
    (fun u ↦ by
      rw [mem_line28_iff]
      intro m n hmp hmq hnp hnq
      simp [hmp, hmq, hnp, hnq])
    (fun k j ↦ by
      fin_cases k <;> fin_cases j <;> simp [hpq.symm])
    ?_
  intro x hx i
  rw [mem_line28_iff] at hx
  have hconst : ∀ m : Fin 8, m ≠ p → m ≠ q → x.1 m = x.1 r :=
    fun m hmp hmq ↦ hx m r hmp hmq hrp hrq
  have hsum6 : x.1 p + x.1 q + 6 * x.1 r = 0 := by
    rw [← sum_two_point_const hpq (x.1 p) (x.1 q) (x.1 r)]
    have hcongr : (∑ m : Fin 8, if m = p then x.1 p else if m = q then x.1 q else x.1 r) =
        ∑ m : Fin 8, x.1 m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmp : m = p
      · subst hmp; simp
      · by_cases hmq : m = q
        · subst hmq; simp [hpq.symm]
        · simp [hmp, hmq, hconst m hmp hmq]
    rw [hcongr, (mem_traceZeroHyperplane8_iff x.1).mp x.2]
  rw [Fin.sum_univ_two]
  by_cases hip : i = p
  · subst hip; simp
  · by_cases hiq : i = q
    · subst hiq; simp [hpq.symm]
    · simp only [hip, hiq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        hconst i hip hiq]
      linear_combination -hsum6 / 6

theorem finrank_line168 : Module.finrank ℂ line168 = 2 := by
  refine finrank_subspace_of_coord line168 ![0, 2]
    (fun i ↦ match i with
      | 0 | 1 => ![1, 0] | 2 | 3 | 4 | 5 | 6 => ![0, 1] | 7 => ![-2, -5])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [line168, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [line168, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨⟨h01, h23⟩, h24⟩, h25⟩, h26⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h23, ← h24, ← h25, ← h26] at htr
  (fin_cases i <;> simp [Fin.sum_univ_two, ← h01, ← h23, ← h24, ← h25, ← h26]);
    linear_combination -htr

theorem finrank_line210 : Module.finrank ℂ line210 = 2 := by
  refine finrank_subspace_of_coord line210 ![0, 2]
    (fun i ↦ match i with
      | 0 | 1 => ![1, 0] | 2 | 3 => ![0, 1]
      | 4 | 5 | 6 | 7 => ![-(1 / 2 : ℂ), -(1 / 2 : ℂ)])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [line210, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [line210, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨⟨h01, h23⟩, h45⟩, h46⟩, h47⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h23, ← h45, ← h46, ← h47] at htr
  fin_cases i <;> simp [Fin.sum_univ_two, ← h01, ← h23, ← h45, ← h46, ← h47] <;>
    linear_combination -htr / 4

theorem finrank_line280 : Module.finrank ℂ line280 = 2 := by
  refine finrank_subspace_of_coord line280 ![2, 5]
    (fun i ↦ match i with
      | 0 | 1 => ![-(3 / 2 : ℂ), -(3 / 2 : ℂ)] | 2 | 3 | 4 => ![1, 0]
      | 5 | 6 | 7 => ![0, 1])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [line280, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [line280, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨⟨h01, h23⟩, h24⟩, h56⟩, h57⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h23, ← h24, ← h56, ← h57] at htr
  fin_cases i <;> simp [Fin.sum_univ_two, ← h01, ← h23, ← h24, ← h56, ← h57] <;>
    linear_combination -htr / 2

theorem finrank_lineM280 : Module.finrank ℂ lineM280 = 2 := by
  refine finrank_subspace_of_coord lineM280 ![0, 3]
    (fun i ↦ match i with
      | 0 | 1 | 2 => ![1, 0] | 3 | 4 | 5 | 6 => ![0, 1] | 7 => ![-3, -4])
    (fun m ↦ by fin_cases m <;> norm_num [Fin.sum_univ_eight])
    (fun u ↦ by simp [lineM280, mem_hyperplane28_iff])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num) ?_
  intro x hx i
  simp only [lineM280, Submodule.mem_inf, mem_hyperplane28_iff] at hx
  rcases hx with ⟨⟨⟨⟨h01, h02⟩, h34⟩, h35⟩, h36⟩
  have htr := (mem_traceZeroHyperplane8_iff x.1).mp x.2
  rw [Fin.sum_univ_eight, ← h01, ← h02, ← h34, ← h35, ← h36] at htr
  (fin_cases i <;> simp [Fin.sum_univ_two, ← h01, ← h02, ← h34, ← h35, ← h36]);
    linear_combination -htr

/-! ### Complete-Graph $K_8$ Incidence Geometry of the $28$-Lines (Figure 1) -/

/-- Symmetry of `line28`: $\mathcal{L}^1_{28_{ij}} = \mathcal{L}^1_{28_{ji}}$. -/
theorem line28_comm (i j : Fin 8) : line28 i j = line28 j i := by
  ext x; simp only [mem_line28_iff]
  constructor <;> intro h m n h1 h2 h3 h4 <;> exact h m n h2 h1 h4 h3

/-- Characterization of which $8$-points lie on $\mathcal{L}^1_{28_{ij}}$ ($i \neq j$):
`point8 k ∈ line28 i j` iff $k = i$ or $k = j$ (`action.tex:154-156`, Figure 1). -/
theorem point8_mem_line28_iff {i j : Fin 8} (hij : i ≠ j) (k : Fin 8) :
    point8 k ∈ line28 i j ↔ k = i ∨ k = j := by
  rw [mem_line28_iff]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hr : ∃ r : Fin 8, r ≠ i ∧ r ≠ j ∧ r ≠ k := by
      have hcard : ({i, j, k} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
        have hle : ({i, j, k} : Finset (Fin 8)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (by simp))))
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact ⟨r, hr.1, hr.2.1, hr.2.2⟩
    rcases hr with ⟨r, hri, hrj, hrk⟩
    have hkr := h k r hnot.1 hnot.2 hri hrj
    simp [point8_coe_apply, hrk] at hkr
    norm_num at hkr
  · intro hk m n hmi hmj hni hnj
    have hmk : m ≠ k := by rcases hk with rfl | rfl <;> assumption
    have hnk : n ≠ k := by rcases hk with rfl | rfl <;> assumption
    simp [point8_coe_apply, hmk, hnk]

theorem point8_mem_line28_left {i j : Fin 8} (hij : i ≠ j) : point8 i ∈ line28 i j :=
  (point8_mem_line28_iff hij i).mpr (Or.inl rfl)

theorem point8_mem_line28_right {i j : Fin 8} (hij : i ≠ j) : point8 j ∈ line28 i j :=
  (point8_mem_line28_iff hij j).mpr (Or.inr rfl)

/-- Every $28$-line $\mathcal{L}^1_{28_{ij}}$ ($i \neq j$) is spanned by $p^8_i$ and $p^8_j$. -/
theorem line28_eq_span_point8 {i j : Fin 8} (hij : i ≠ j) :
    line28 i j = Submodule.span ℂ {point8 i, point8 j} := by
  apply le_antisymm
  · intro x hx
    rw [mem_line28_iff] at hx
    rcases exists_outside_two (p := i) (q := j) with ⟨r, hri, hrj⟩
    have hconst : ∀ m : Fin 8, m ≠ i → m ≠ j → x.1 m = x.1 r :=
      fun m hmi hmj ↦ hx m r hmi hmj hri hrj
    have hsum6 : x.1 i + x.1 j + 6 * x.1 r = 0 := by
      rw [← sum_two_point_const hij (x.1 i) (x.1 j) (x.1 r)]
      have hcongr : (∑ m : Fin 8, if m = i then x.1 i else if m = j then x.1 j else x.1 r) =
          ∑ m : Fin 8, x.1 m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hmi : m = i
        · subst hmi; simp
        · by_cases hmj : m = j
          · subst hmj; simp [hij.symm]
          · simp [hmi, hmj, hconst m hmi hmj]
      rw [hcongr, (mem_traceZeroHyperplane8_iff x.1).mp x.2]
    let a : ℂ := (x.1 r - x.1 i) / 8
    let b : ℂ := (x.1 r - x.1 j) / 8
    have hlin : x = a • point8 i + b • point8 j := by
      apply traceZeroHyperplane8_ext; intro m
      change x.1 m = a * (point8 i).1 m + b * (point8 j).1 m
      rw [point8_coe_apply, point8_coe_apply]
      dsimp only [a, b]
      by_cases hmi : m = i
      · subst hmi; simp [hij]; linear_combination hsum6 / 8
      · by_cases hmj : m = j
        · subst hmj; simp [hij.symm]; linear_combination hsum6 / 8
        · simp [hmi, hmj, hconst m hmi hmj]; linear_combination hsum6 / 8
    rw [hlin]
    exact add_mem (SMulMemClass.smul_mem _ (Submodule.subset_span (by simp)))
      (SMulMemClass.smul_mem _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact point8_mem_line28_left hij
    · exact point8_mem_line28_right hij

/-- Uniqueness of the unordered pair $\{i, j\}$ determining a $28$-line. -/
theorem line28_eq_iff {i j k l : Fin 8} (hij : i ≠ j) (hkl : k ≠ l) :
    line28 i j = line28 k l ↔ ({i, j} : Finset (Fin 8)) = {k, l} := by
  constructor
  · intro heq
    ext m; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← point8_mem_line28_iff hij m, ← point8_mem_line28_iff hkl m, heq]
  · intro hset
    have hi : i ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
    have hj : j ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · rfl
    · exact line28_comm i j
    · exact absurd rfl hij

private theorem line28_eq_of_lt {i j k l : Fin 8} (hij : i < j) (hkl : k < l)
    (heq : line28 i j = line28 k l) : (i, j) = (k, l) := by
  have hset := (line28_eq_iff (ne_of_lt hij) (ne_of_lt hkl)).mp heq
  have hi : i ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
  have hj : j ∈ ({k, l} : Finset (Fin 8)) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd hij (lt_irrefl _)
  · rfl
  · exact absurd (lt_trans hij hkl) (lt_irrefl _)
  · exact absurd hij (lt_irrefl _)

/-- The finite set of all $28$-line subspaces in $\mathcal{H}_x$. -/
def allLines28 : Finset (Submodule ℂ traceZeroHyperplane8) :=
  (((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p ↦ p.1 < p.2).attach).map
    ⟨fun p ↦ line28 p.1.1 p.1.2, fun ⟨⟨_, _⟩, hp⟩ ⟨⟨_, _⟩, hq⟩ hpq ↦
      Subtype.ext (line28_eq_of_lt (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq)⟩

theorem mem_allLines28_iff (L : Submodule ℂ traceZeroHyperplane8) :
    L ∈ allLines28 ↔ ∃ i j : Fin 8, i < j ∧ L = line28 i j := by
  simp only [allLines28, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ, Prod.exists]
  exact ⟨fun ⟨a, b, hab, hL⟩ ↦ ⟨a, b, hab, hL.symm⟩,
    fun ⟨a, b, hab, hL⟩ ↦ ⟨a, b, hab, hL.symm⟩⟩

theorem card_allLines28 : allLines28.card = 28 := by
  rw [allLines28, Finset.card_map, Finset.card_attach]
  decide

/-- Each $8$-point $p^8_i$ lies on exactly $7$ of the $28$-lines
(`action.tex:154-156`, Figure 1). -/
theorem card_line28_through_point8 (i : Fin 8) :
    Nat.card {L : Submodule ℂ traceZeroHyperplane8 // L ∈ allLines28 ∧ point8 i ∈ L} = 7 := by
  let pairs := ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p ↦ p.1 < p.2).filter
    fun p ↦ i = p.1 ∨ i = p.2
  let f : pairs → {L : Submodule ℂ traceZeroHyperplane8 // L ∈ allLines28 ∧ point8 i ∈ L} :=
    fun ⟨⟨a, b⟩, hp⟩ ↦
      have hp' := Finset.mem_filter.mp hp
      have hab : a < b := (Finset.mem_filter.mp hp'.1).2
      ⟨line28 a b, (mem_allLines28_iff _).mpr ⟨a, b, hab, rfl⟩,
        (point8_mem_line28_iff (ne_of_lt hab) i).mpr hp'.2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, b⟩, hp1⟩ ⟨⟨c, d⟩, hp2⟩ hfeq
      apply Subtype.ext
      exact line28_eq_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2 (congr_arg Subtype.val hfeq)
    · rintro ⟨L, hL, hmem⟩
      rcases (mem_allLines28_iff L).mp hL with ⟨a, b, hab, rfl⟩
      have hiab : i = a ∨ i = b := (point8_mem_line28_iff (ne_of_lt hab) i).mp hmem
      refine ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        hiab⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  fin_cases i <;> decide

/-- Two $28$-lines intersect non-trivially in $\mathcal{H}_x$ (i.e., intersect in
$\mathbf{P}(\mathcal{H}_x)$) iff they share a vertex index (`action.tex:154-156`, Figure 1). -/
theorem line28_inf_nontrivial_iff {i j k l : Fin 8} (hij : i ≠ j) (hkl : k ≠ l) :
    line28 i j ⊓ line28 k l ≠ ⊥ ↔ (({i, j} : Finset (Fin 8)) ∩ {k, l}).Nonempty := by
  constructor
  · intro hbot
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hbot
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_line28_iff, mem_line28_iff] at hx
    rcases hx with ⟨hxij, hxkl⟩
    have hi : i ∉ ({k, l} : Finset (Fin 8)) := fun h ↦ by
      have : i ∈ (({i, j} : Finset (Fin 8)) ∩ {k, l}) := Finset.mem_inter.mpr ⟨by simp, h⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    have hj : j ∉ ({k, l} : Finset (Fin 8)) := fun h ↦ by
      have : j ∈ (({i, j} : Finset (Fin 8)) ∩ {k, l}) := Finset.mem_inter.mpr ⟨by simp, h⟩
      rw [hempty] at this; exact Finset.notMem_empty j this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
    have hr : ∃ r : Fin 8, r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ r ≠ l := by
      have hcard : ({i, j, k, l} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
        have hle : ({i, j, k, l} : Finset (Fin 8)).card ≤ 4 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
                (Nat.succ_le_succ (by simp))))))
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact ⟨r, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
    rcases hr with ⟨r, hri, hrj, hrk, hrl⟩
    have hall : ∀ m : Fin 8, x.1 m = x.1 r := fun m ↦ by
      by_cases hmi : m = i
      · rw [hmi]; exact hxkl i r hi.1 hi.2 hrk hrl
      · by_cases hmj : m = j
        · rw [hmj]; exact hxkl j r hj.1 hj.2 hrk hrl
        · exact hxij m r hmi hmj hri hrj
    have hsum : 8 * x.1 r = ∑ m : Fin 8, x.1 m := by
      conv_rhs => rw [Finset.sum_congr rfl fun m _ ↦ hall m, Fin.sum_univ_eight]
      ring
    rw [(mem_traceZeroHyperplane8_iff x.1).mp x.2] at hsum
    have hxr : x.1 r = 0 := by linear_combination hsum / 8
    rw [Submodule.mem_bot]
    apply traceZeroHyperplane8_ext; intro m
    simp [hall m, hxr]
  · rintro ⟨m, hm⟩
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_singleton] at hm
    intro hbot
    have hm_inf : point8 m ∈ line28 i j ⊓ line28 k l :=
      Submodule.mem_inf.mpr
        ⟨(point8_mem_line28_iff hij m).mpr hm.1, (point8_mem_line28_iff hkl m).mpr hm.2⟩
    rw [hbot, Submodule.mem_bot] at hm_inf
    exact point8_ne_zero m hm_inf

/-- When two distinct $28$-lines share a vertex $i$ ($j \neq k$), their projective intersection
consists solely of the common $8$-point $[p^8_i]$ (`action.tex:154-156`, Figure 1). -/
theorem proj_mem_line28_inter_iff {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v : traceZeroHyperplane8) (hv : v ≠ 0) :
    v ∈ line28 i j ⊓ line28 i k ↔ Projectivization.mk ℂ v hv = projPoint8 i := by
  constructor
  · intro hvmem
    rw [Submodule.mem_inf, mem_line28_iff, mem_line28_iff] at hvmem
    rcases hvmem with ⟨hvij, hvik⟩
    have hr : ∃ r : Fin 8, r ≠ i ∧ r ≠ j ∧ r ≠ k := by
      have hcard : ({i, j, k} : Finset (Fin 8)).card < (Finset.univ : Finset (Fin 8)).card := by
        have hle : ({i, j, k} : Finset (Fin 8)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (by simp))))
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact ⟨r, hr.1, hr.2.1, hr.2.2⟩
    rcases hr with ⟨r, hri, hrj, hrk⟩
    have hall' : ∀ m : Fin 8, m ≠ i → v.1 m = v.1 k := by
      intro m hmi
      by_cases hmj : m = j
      · rw [hmj]
        exact (hvik j r hij.symm hjk hri hrk).trans (hvij r k hri hrj hik.symm hjk.symm)
      · exact hvij m k hmi hmj hik.symm hjk.symm
    have hsum : v.1 i + 7 * v.1 k = ∑ m : Fin 8, v.1 m := by
      have hdecomp : ∀ m : Fin 8, v.1 m = if m = i then v.1 i else v.1 k := fun m ↦ by
        by_cases hmi : m = i
        · rw [hmi]; simp
        · simp [hmi, hall' m hmi]
      conv_rhs => rw [Finset.sum_congr rfl fun m _ ↦ hdecomp m, Fin.sum_univ_eight]
      fin_cases i <;> simp <;> ring
    rw [(mem_traceZeroHyperplane8_iff v.1).mp v.2] at hsum
    have hvi : v.1 i = -7 * v.1 k := by linear_combination hsum
    have hvk_ne : v.1 k ≠ 0 := by
      intro h0
      apply hv; apply traceZeroHyperplane8_ext; intro m
      by_cases hmi : m = i
      · rw [hmi, hvi, h0]; simp
      · simp [hall' m hmi, h0]
    rw [projPoint8_def, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v.1 k) hvk_ne, ?_⟩
    apply traceZeroHyperplane8_ext; intro m
    change v.1 k * (point8 i).1 m = v.1 m
    rw [point8_coe_apply]
    by_cases hmi : m = i
    · rw [hmi]; simp [hvi]; ring
    · simp [hmi, hall' m hmi]
  · intro hproj
    rw [projPoint8_def, Projectivization.mk_eq_mk_iff] at hproj
    rcases hproj with ⟨c, hc⟩
    rw [← hc, Submodule.mem_inf]
    exact ⟨Submodule.smul_mem _ _ (point8_mem_line28_left hij),
      Submodule.smul_mem _ _ (point8_mem_line28_left hik)⟩

end

end Papers.arxiv_2003_01528
