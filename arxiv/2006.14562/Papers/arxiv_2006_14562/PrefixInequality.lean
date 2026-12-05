module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "A new class of
   minimal asymptotic bases", arXiv:2006.14562 (v1), https://arxiv.org/abs/2006.14562v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_14562.GAdicBasis

/-!
# Prefix Inequality for $\mathcal{G}$-adic Representations

This module formalizes Lemma 2 from Section 2 of Melvyn B. Nathanson,
*A new class of minimal asymptotic bases* (`arXiv:2006.14562v1`).

## Main declarations

- `sum_filter_le_sum_filter_of_gAdic_eq`: prefix inequality comparing partial $\mathcal{G}$-adic
  sums up to `u k` between a strictly increasing representation `(u, x)` and an arbitrary
  nonnegative combination `(v, y)` with equal sum.
- `sum_filter_finset_le_sum_sigma_of_eq`: Finset-and-family specialization comparing a
  `Finset`-supported $\mathcal{G}$-adic representation `(F, x)` against a family `(E m, y m)`
  indexed by `Fin h` with equal total sum.

## Source correspondence

- `main.tex` (`arXiv:2006.14562v1`, Section 2):
  - Lemma : `sum_filter_le_sum_filter_of_gAdic_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_14562

open PaperLib

/-! ### Prefix Inequality for $\mathcal{G}$-adic Representations -/

section PrefixInequality

/-- Prefix inequality comparing a strictly increasing $\mathcal{G}$-adic representation `(u, x)`
and an arbitrary nonnegative combination `(v, y)` with equal sum:
for every `k : Fin p`, `∑_{u i ≤ u k} x i * g (u i) ≤ ∑_{v j ≤ u k} y j * g (v j)`. -/
theorem sum_filter_le_sum_filter_of_gAdic_eq {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {p q : ℕ} {u : Fin p → ℕ} (hu : StrictMono u) {v : Fin q → ℕ}
    {x : Fin p → ℕ} (hx : ∀ i, 1 ≤ x i ∧ x i ≤ Nat.GAdic.quotBase g (u i) - 1)
    {y : Fin q → ℕ}
    (heq : ∑ i : Fin p, x i * g (u i) = ∑ j : Fin q, y j * g (v j)) (k : Fin p) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ u i ≤ u k), x i * g (u i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ v j ≤ u k), y j * g (v j) := by
  classical
  let Su : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ u i ≤ u k), x i * g (u i)
  let Tu : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ u k < u i), x i * g (u i)
  let Sv : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ v j ≤ u k), y j * g (v j)
  let Tv : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ u k < v j), y j * g (v j)
  have hpart_u : Su + Tu = ∑ i : Fin p, x i * g (u i) := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
      (fun i : Fin p ↦ u i ≤ u k) (fun i : Fin p ↦ x i * g (u i))
    simpa only [Su, Tu, not_le] using this
  have hpart_v : Sv + Tv = ∑ j : Fin q, y j * g (v j) := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
      (fun j : Fin q ↦ v j ≤ u k) (fun j : Fin q ↦ y j * g (v j))
    simpa only [Sv, Tv, not_le] using this
  have hdvd_Tu : g (u k + 1) ∣ Tu := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hlt : u k < u i := (Finset.mem_filter.mp hi).2
    exact dvd_mul_of_dvd_right (hg.dvd_of_le hlt) (x i)
  have hdvd_Tv : g (u k + 1) ∣ Tv := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hlt : u k < v j := (Finset.mem_filter.mp hj).2
    exact dvd_mul_of_dvd_right (hg.dvd_of_le hlt) (y j)
  have hSu_lt : Su < g (u k + 1) := by
    let Iu : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ u i ≤ u k)
    let F : Finset ℕ := Iu.image u
    have hinv : ∀ r ∈ F, ∃ i : Fin p, u i = r := fun r hr ↦ by
      obtain ⟨i, _, hir⟩ := Finset.mem_image.mp hr
      exact ⟨i, hir⟩
    let coeff : ℕ → ℕ := fun r ↦ if hr : r ∈ F then x (hinv r hr).choose else 0
    have hcoeff_lt : ∀ r ∈ F, coeff r < Nat.GAdic.quotBase g r := by
      intro r hr
      simp only [coeff, hr, ↓reduceDIte]
      have hch := (hinv r hr).choose_spec
      have hq : 2 ≤ Nat.GAdic.quotBase g r := hg.two_le_quotBase r
      have hle := (hx (hinv r hr).choose).2
      rw [hch] at hle
      omega
    have hF_le : ∀ r ∈ F, r ≤ u k := by
      intro r hr
      obtain ⟨i, hi, hir⟩ := Finset.mem_image.mp hr
      rw [← hir]
      exact (Finset.mem_filter.mp hi).2
    have hSu_eq : Su = ∑ r ∈ F, coeff r * g r := by
      dsimp [Su]
      have himg : ∑ r ∈ F, coeff r * g r = ∑ i ∈ Iu, coeff (u i) * g (u i) :=
        Finset.sum_image fun a _ b _ hab ↦ hu.injective hab
      rw [himg]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have huiF : u i ∈ F := Finset.mem_image_of_mem u hi
      have hch_eq : (hinv (u i) huiF).choose = i :=
        hu.injective (hinv (u i) huiF).choose_spec
      simp [coeff, huiF, hch_eq]
    rw [hSu_eq]
    exact sum_finset_lt_of_le hg hF_le hcoeff_lt
  by_contra hlt
  have hSv_lt : Sv < Su := Nat.lt_of_not_ge hlt
  have hdiff_eq : Tv - Tu = Su - Sv := by omega
  have hdvd_diff : g (u k + 1) ∣ Su - Sv := hdiff_eq ▸ Nat.dvd_sub hdvd_Tv hdvd_Tu
  have hpos_diff : 0 < Su - Sv := Nat.sub_pos_of_lt hSv_lt
  have hle_diff : g (u k + 1) ≤ Su - Sv := Nat.le_of_dvd hpos_diff hdvd_diff
  omega

/-- Finset-and-family specialization of `sum_filter_le_sum_filter_of_gAdic_eq`: comparing a
`Finset`-supported $\mathcal{G}$-adic representation `(F, x)` against a family `(E m, y m)`
indexed by `Fin h` with equal total sum. -/
theorem sum_filter_finset_le_sum_sigma_of_eq {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {h : ℕ} {F : Finset ℕ} {x : ℕ → ℕ}
    (hx : ∀ j ∈ F, 1 ≤ x j ∧ x j ≤ Nat.GAdic.quotBase g j - 1)
    {E : Fin h → Finset ℕ} {y : Fin h → ℕ → ℕ}
    (heq : ∑ j ∈ F, x j * g j = ∑ m : Fin h, ∑ j ∈ E m, y m j * g j)
    {M₀ : ℕ} (hM₀ : M₀ ∈ F) :
    ∑ j ∈ F.filter (· ≤ M₀), x j * g j ≤
      ∑ m : Fin h, ∑ j ∈ (E m).filter (· ≤ M₀), y m j * g j := by
  classical
  let p : ℕ := F.card
  let uEmb : Fin p ↪o ℕ := F.orderEmbOfFin rfl
  let u : Fin p → ℕ := fun i ↦ uEmb i
  have hu : StrictMono u := uEmb.strictMono
  have hu_mem : ∀ i : Fin p, u i ∈ F := fun i ↦ Finset.orderEmbOfFin_mem F rfl i
  let Esig : Finset (Σ _m : Fin h, ℕ) := Finset.univ.sigma E
  let q : ℕ := Esig.card
  let e : Fin q ≃ ↥Esig := (Fintype.equivFinOfCardEq (Fintype.card_coe Esig)).symm
  let v : Fin q → ℕ := fun j ↦ (e j).1.2
  let y' : Fin q → ℕ := fun j ↦ y (e j).1.1 (e j).1.2
  have hx' : ∀ i : Fin p, 1 ≤ x (u i) ∧ x (u i) ≤ Nat.GAdic.quotBase g (u i) - 1 :=
    fun i ↦ hx (u i) (hu_mem i)
  have hu_sum : ∑ i : Fin p, x (u i) * g (u i) = ∑ j ∈ F, x j * g j := by
    let eF : Fin p ≃ ↥F :=
      ((Finset.orderIsoOfFin F rfl).toEquiv : Fin p ≃ ↥F)
    have hcoe : ∀ i : Fin p, u i = (eF i).1 := fun _ ↦ rfl
    calc
      ∑ i : Fin p, x (u i) * g (u i)
          = ∑ i : Fin p, x (eF i).1 * g (eF i).1 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcoe i]
      _ = ∑ j : ↥F, x j.1 * g j.1 := Fintype.sum_equiv eF _ (fun j ↦ x j.1 * g j.1) (fun _ ↦ rfl)
      _ = ∑ j ∈ F, x j * g j := Finset.sum_coe_sort F (fun j ↦ x j * g j)
  have hv_sum : ∑ j : Fin q, y' j * g (v j) = ∑ m : Fin h, ∑ j ∈ E m, y m j * g j := by
    calc
      ∑ j : Fin q, y' j * g (v j)
          = ∑ z : ↥Esig, y z.1.1 z.1.2 * g z.1.2 :=
            Fintype.sum_equiv e _ (fun z ↦ y z.1.1 z.1.2 * g z.1.2) (fun _ ↦ rfl)
      _ = ∑ z ∈ Esig, y z.1 z.2 * g z.2 := Finset.sum_coe_sort Esig (fun z ↦ y z.1 z.2 * g z.2)
      _ = ∑ m : Fin h, ∑ j ∈ E m, y m j * g j := by rw [Finset.sum_sigma]
  have hk_ex : ∃ k : Fin p, u k = M₀ := by
    have hrange : Set.range u = (F : Set ℕ) := by simp [u, uEmb]
    have hM₀' : M₀ ∈ Set.range u := hrange ▸ hM₀
    exact Set.mem_range.mp hM₀'
  obtain ⟨k, hk⟩ := hk_ex
  have hmain := sum_filter_le_sum_filter_of_gAdic_eq hg hu hx'
    (hu_sum.trans (heq.trans hv_sum.symm)) k
  rw [hk] at hmain
  have hlhs :
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ u i ≤ M₀), x (u i) * g (u i) =
        ∑ j ∈ F.filter (· ≤ M₀), x j * g j := by
    let eF : Fin p ≃ ↥F := ((Finset.orderIsoOfFin F rfl).toEquiv : Fin p ≃ ↥F)
    rw [Finset.sum_filter]
    have h1 :
        ∑ i : Fin p, (if u i ≤ M₀ then x (u i) * g (u i) else 0) =
          ∑ j : ↥F, (if j.1 ≤ M₀ then x j.1 * g j.1 else 0) :=
      Fintype.sum_equiv eF _ (fun j : ↥F ↦ if j.1 ≤ M₀ then x j.1 * g j.1 else 0)
        fun _ ↦ rfl
    rw [h1, Finset.sum_coe_sort F (fun j ↦ if j ≤ M₀ then x j * g j else 0), Finset.sum_filter]
  have hrhs :
      ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ v j ≤ M₀), y' j * g (v j) =
        ∑ m : Fin h, ∑ j ∈ (E m).filter (· ≤ M₀), y m j * g j := by
    rw [Finset.sum_filter]
    have h1 :
        ∑ j : Fin q, (if v j ≤ M₀ then y' j * g (v j) else 0) =
          ∑ z : ↥Esig, (if z.1.2 ≤ M₀ then y z.1.1 z.1.2 * g z.1.2 else 0) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1, Finset.sum_coe_sort Esig (fun z ↦ if z.2 ≤ M₀ then y z.1 z.2 * g z.2 else 0),
      Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_filter]
  omega

end PrefixInequality

end Papers.arxiv_2006_14562
