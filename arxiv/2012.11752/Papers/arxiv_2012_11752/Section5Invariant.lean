module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey A. Hogan, Joseph D. Lakey, "Some
   adjacency-invariant spaces on products of short cycles", arXiv:2012.11752,
   https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11752.Section5Twisted

/-!
# Adjacency-Invariant Spaces on $\mathcal{C}_5^N$

This module formalizes the joint base eigenspaces $W_{p,q,\lambda,\mu}$ (`eigenBaseSpace`) and
the base loci $W_{p,q,\lambda} = \bigcup_\mu W_{p,q,\lambda,\mu}$ (`baseSpace`) on two-level
strata $\Sigma_{p,q} \subset \mathcal{C}_5^N$, proves the vanishing $W_{0,1,\lambda,\mu} = \{0\}$
for arbitrary dimension $N$, constructs the operator-word generated invariant subspaces
$V_{p,q,\lambda}$ (`invariantSpace`) and $V_{p,q,\lambda,\mu}$ (`eigenInvariantSpace`) spanned by
words in $\{E_+, I_+, A_0\}$, and proves their invariance under all subadjacencies ($E_\pm$,
$I_\pm$, $A_0$, $A_\pm$), level-one reflection $R_1$, two-level projections $P_{r',s'}$, block
subadjacencies $A_{(r_0,s_0) \to (r',s')}$, and the full graph adjacency operator $A$ on
$\mathcal{C}_5^N$.

## Main declarations

- `Papers.arxiv_2012_11752.C5.eigenBaseSpace`, `baseSpace`, `mem_eigenBaseSpace_iff`,
  `mem_baseSpace_iff`, `mem_baseSpace_iff_exists_eigenBaseSpace`, `mem_baseSpace_q_zero_iff`,
  `eigenBaseSpace_q_zero_eq_bot_of_ne`.
- `Papers.arxiv_2012_11752.C5.eq_zero_of_supportedOn_zero_one_of_intInnerAdjOp_eq_zero`,
  `baseSpace_zero_one_eq_singleton_zero`, `eigenBaseSpace_zero_one_eq_bot`.
- `Papers.arxiv_2012_11752.C5.GenWordFrom`, `GenWord`, `invariantSpace`, `eigenInvariantSpace`,
  `genWord_supportedOn`, `genWord_mem_invariantSpace`, `eigenInvariantSpace_le_invariantSpace`.
- `Papers.arxiv_2012_11752.C5.extOuterAdjOp_mem_invariantSpace`,
  `intOuterAdjOp_mem_invariantSpace`, `neutralAdjOp_mem_invariantSpace`,
  `outerAdjOp_mem_invariantSpace`, `levelOneReflectOp_mem_invariantSpace`,
  `extInnerAdjOp_mem_invariantSpace`, `intInnerAdjOp_mem_invariantSpace`,
  `innerAdjOp_mem_invariantSpace`, `twoLevelProj_mem_invariantSpace`,
  `subAdjOp_mem_invariantSpace`, `adjOp_mem_invariantSpace`, `adjOp_mem_eigenInvariantSpace`.

## Source correspondence

`hl_jfaa_2020.tex` (`arXiv:2012.11752`), Section 5, lines 623–697,
Theorem 14, and Section 6, line 752
($W_{0,1,\lambda,\mu} = \{0\}$).

## Formalization Notes

None for the theorem statement (`adjOp_mem_invariantSpace`); the formalization avoids the proof
display typos at lines 623 and 664.
-/

public section

namespace Papers.arxiv_2012_11752.C5

open Finset

/-! ### 1. Joint Base Eigenspaces `W_{p,q,λ,μ}` and Base Loci `W_{p,q,λ}` -/

/-- The joint base eigenspace `W_{p,q,λ,μ}` on `C_5^N`: functions supported in `Σ_{p,q}` lying in
`ker E_- ∩ ker I_-` that are joint eigenfunctions `R_1 f = λ f` and `A_0 f = μ f`. -/
noncomputable def eigenBaseSpace (N p q : ℕ) (lam mu : ℂ) :
    Submodule ℂ ((Fin N → ZMod 5) → ℂ) where
  carrier := {f | f ∈ supportedOn (twoLevelSet 5 N p q) ∧
    extInnerAdjOp N f = 0 ∧ intInnerAdjOp N f = 0 ∧
    levelOneReflectOp N f = lam • f ∧ neutralAdjOp 5 N f = mu • f}
  add_mem' {a b} ha hb :=
    ⟨(supportedOn (twoLevelSet 5 N p q)).add_mem ha.1 hb.1,
     by rw [map_add, ha.2.1, hb.2.1, add_zero],
     by rw [map_add, ha.2.2.1, hb.2.2.1, add_zero],
     by rw [map_add, ha.2.2.2.1, hb.2.2.2.1, smul_add],
     by rw [map_add, ha.2.2.2.2, hb.2.2.2.2, smul_add]⟩
  zero_mem' :=
    ⟨(supportedOn (twoLevelSet 5 N p q)).zero_mem, map_zero _, map_zero _,
     by rw [map_zero, smul_zero], by rw [map_zero, smul_zero]⟩
  smul_mem' c {f} hf :=
    ⟨(supportedOn (twoLevelSet 5 N p q)).smul_mem c hf.1,
     by rw [map_smul, hf.2.1, smul_zero],
     by rw [map_smul, hf.2.2.1, smul_zero],
     by rw [map_smul, hf.2.2.2.1, smul_comm],
     by rw [map_smul, hf.2.2.2.2, smul_comm]⟩

/-- Membership characterization for `eigenBaseSpace N p q lam mu`. -/
@[simp] theorem mem_eigenBaseSpace_iff {N p q : ℕ} {lam mu : ℂ} {f : (Fin N → ZMod 5) → ℂ} :
    f ∈ eigenBaseSpace N p q lam mu ↔
      f ∈ supportedOn (twoLevelSet 5 N p q) ∧
      extInnerAdjOp N f = 0 ∧ intInnerAdjOp N f = 0 ∧
      levelOneReflectOp N f = lam • f ∧ neutralAdjOp 5 N f = mu • f := Iff.rfl

/-- The base set `W_{p,q,λ} = ⋃_μ W_{p,q,λ,μ}` of functions supported in `Σ_{p,q}` lying in
`ker E_- ∩ ker I_-` that satisfy `R_1 f = λ f` and are eigenfunctions of `A_0`. -/
@[expose] def baseSpace (N p q : ℕ) (lam : ℂ) : Set ((Fin N → ZMod 5) → ℂ) :=
  {f | f ∈ supportedOn (twoLevelSet 5 N p q) ∧
    extInnerAdjOp N f = 0 ∧ intInnerAdjOp N f = 0 ∧
    levelOneReflectOp N f = lam • f ∧ ∃ mu : ℂ, neutralAdjOp 5 N f = mu • f}

/-- Membership characterization for `baseSpace N p q lam`. -/
@[simp] theorem mem_baseSpace_iff {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ} :
    f ∈ baseSpace N p q lam ↔
      f ∈ supportedOn (twoLevelSet 5 N p q) ∧
      extInnerAdjOp N f = 0 ∧ intInnerAdjOp N f = 0 ∧
      levelOneReflectOp N f = lam • f ∧ ∃ mu : ℂ, neutralAdjOp 5 N f = mu • f := Iff.rfl

/-- `baseSpace N p q lam` is the union over `mu : ℂ` of `eigenBaseSpace N p q lam mu`. -/
theorem mem_baseSpace_iff_exists_eigenBaseSpace {N p q : ℕ} {lam : ℂ}
    {f : (Fin N → ZMod 5) → ℂ} :
    f ∈ baseSpace N p q lam ↔ ∃ mu : ℂ, f ∈ eigenBaseSpace N p q lam mu :=
  ⟨fun ⟨h1, h2, h3, h4, mu, h5⟩ ↦ ⟨mu, h1, h2, h3, h4, h5⟩,
   fun ⟨mu, h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, mu, h5⟩⟩

/-- Each joint base eigenspace `eigenBaseSpace N p q lam mu` lies inside `baseSpace N p q lam`. -/
theorem eigenBaseSpace_subset_baseSpace (N p q : ℕ) (lam mu : ℂ) :
    (eigenBaseSpace N p q lam mu : Set ((Fin N → ZMod 5) → ℂ)) ⊆ baseSpace N p q lam :=
  fun _ hf ↦ mem_baseSpace_iff_exists_eigenBaseSpace.mpr ⟨mu, hf⟩

/-- On functions supported in `Σ_{p,0}`, the neutral adjacency `A_0` vanishes identically. -/
theorem neutralAdjOp_eq_zero_of_supportedOn_q_zero {N p : ℕ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ supportedOn (twoLevelSet 5 N p 0)) :
    neutralAdjOp 5 N f = 0 := by
  rw [mem_supportedOn_iff] at hf
  ext v; rw [neutralAdjOp_apply_c5, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k hk ↦ hf (coordReflect k v) fun hv2 ↦ ?_
  have hk2 : coordLevel 5 (v k) = 2 := (Finset.mem_filter.mp hk).2
  rw [mem_twoLevelSet_iff] at hv2
  have hk_mem : k ∈ Finset.univ.filter (fun j ↦ coordLevel 5 (coordReflect k v j) = 2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [coordReflect_apply_same, coordLevel_neg, hk2]⟩
  have hpos := Finset.card_pos.mpr ⟨k, hk_mem⟩
  omega

/-- When `q = 0`, `baseSpace N p 0 lam` coincides with `eigenBaseSpace N p 0 lam 0`. -/
theorem mem_baseSpace_q_zero_iff {N p : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ} :
    f ∈ baseSpace N p 0 lam ↔ f ∈ eigenBaseSpace N p 0 lam 0 := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩,
    fun hf ↦ eigenBaseSpace_subset_baseSpace N p 0 lam 0 hf⟩
  rw [neutralAdjOp_eq_zero_of_supportedOn_q_zero hf.1, zero_smul]

/-- When `q = 0` and `mu ≠ 0`, the joint base eigenspace `eigenBaseSpace N p 0 lam mu`
is trivial. -/
theorem eigenBaseSpace_q_zero_eq_bot_of_ne {N p : ℕ} {lam mu : ℂ} (hmu : mu ≠ 0) :
    eigenBaseSpace N p 0 lam mu = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  have h0 : mu • f = 0 := by
    rw [← hf.2.2.2.2, neutralAdjOp_eq_zero_of_supportedOn_q_zero hf.1]
  exact (smul_eq_zero.mp h0).resolve_left hmu

/-! ### 2. Triviality of Base Spaces on `Σ_{0,1}` -/

private lemma exists_level_one_pred_of_level_two {x : ZMod 5} (hx : coordLevel 5 x = 2) :
    ∃ (y : ZMod 5) (b₀ : Bool),
      coordLevel 5 y = 1 ∧ y + signStep 5 b₀ = x ∧
      ∀ b : Bool, coordLevel 5 (y + signStep 5 b) = 2 → b = b₀ := by
  have h5 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · exfalso; revert hx; decide
  · exfalso; revert hx; decide
  · exact ⟨1, true, by decide, by decide, by decide⟩
  · exact ⟨4, false, by decide, by decide, by decide⟩
  · exfalso; revert hx; decide

/-- Any function supported in `Σ_{0,1}` annihilated by the internal inner operator `I_-` vanishes
identically on `C_5^N`. -/
theorem eq_zero_of_supportedOn_zero_one_of_intInnerAdjOp_eq_zero {N : ℕ}
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ supportedOn (twoLevelSet 5 N 0 1))
    (hI : intInnerAdjOp N f = 0) : f = 0 := by
  ext v; rw [Pi.zero_apply]
  by_cases hv : v ∈ twoLevelSet 5 N 0 1
  · rw [mem_twoLevelSet_iff] at hv
    rcases Finset.card_eq_one.mp hv.2 with ⟨k₀, hk₀_eq⟩
    have hk₀_mem : k₀ ∈ Finset.univ.filter (fun k ↦ coordLevel 5 (v k) = 2) := by
      rw [hk₀_eq]; exact Finset.mem_singleton_self k₀
    have hvk₀ : coordLevel 5 (v k₀) = 2 := (Finset.mem_filter.mp hk₀_mem).2
    rcases exists_level_one_pred_of_level_two hvk₀ with ⟨y, b₀, hy1, hy_add, hb_uniq⟩
    let u : Fin N → ZMod 5 := v - Pi.single k₀ (signStep 5 b₀)
    have huk₀ : u k₀ = y := by
      simp only [u, Pi.sub_apply, Pi.single_eq_same, ← hy_add, add_sub_cancel_right]
    have hu_ne : ∀ j : Fin N, j ≠ k₀ → coordLevel 5 (u j) = 0 := by
      intro j hj
      have huj : u j = v j := by simp [u, Pi.single_eq_of_ne hj]
      rw [huj]
      have hj_not1 : coordLevel 5 (v j) ≠ 1 := fun h1 ↦ by
        have hm1 : j ∈ Finset.univ.filter (fun k ↦ coordLevel 5 (v k) = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
        have hpos := Finset.card_pos.mpr ⟨j, hm1⟩
        omega
      have hj_not2 : coordLevel 5 (v j) ≠ 2 := fun h2 ↦ by
        have hm2 : j ∈ Finset.univ.filter (fun k ↦ coordLevel 5 (v k) = 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩
        rw [hk₀_eq, Finset.mem_singleton] at hm2; exact hj hm2
      have hle := coordLevel_le_two (v j); omega
    have hu_eval : intInnerAdjOp N f u = 0 := by rw [hI, Pi.zero_apply]
    rw [intInnerAdjOp_apply] at hu_eval
    have hsum1 :
        (∑ k : Fin N, ∑ b : Bool,
          if coordLevel 5 (u k) = 1 ∧ coordLevel 5 (u k + signStep 5 b) = 2 then
            f (u + Pi.single k (signStep 5 b)) else 0) =
        ∑ b : Bool,
          if coordLevel 5 (u k₀) = 1 ∧ coordLevel 5 (u k₀ + signStep 5 b) = 2 then
            f (u + Pi.single k₀ (signStep 5 b)) else 0 := by
      refine Finset.sum_eq_single k₀ (fun j _ hj ↦ ?_)
        (fun hk₀_abs ↦ absurd (Finset.mem_univ k₀) hk₀_abs)
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hu_ne j hj]; simp
    have hsum2 :
        (∑ b : Bool,
          if coordLevel 5 (u k₀) = 1 ∧ coordLevel 5 (u k₀ + signStep 5 b) = 2 then
            f (u + Pi.single k₀ (signStep 5 b)) else 0) = f v := by
      rw [Finset.sum_eq_single b₀]
      · have hstep : u + Pi.single k₀ (signStep 5 b₀) = v := sub_add_cancel v _
        rw [huk₀, hy1, hy_add, hvk₀, hstep]; simp
      · intro b _ hb; rw [huk₀]; split_ifs with hc
        · exact absurd (hb_uniq b hc.2) hb
        · rfl
      · intro hb₀_abs; exact absurd (Finset.mem_univ b₀) hb₀_abs
    rw [hsum1, hsum2] at hu_eval
    exact hu_eval
  · exact (mem_supportedOn_iff.mp hf) v hv

/-- On `Σ_{0,1}`, the base locus `baseSpace N 0 1 lam` consists solely of `0`. -/
theorem baseSpace_zero_one_eq_singleton_zero (N : ℕ) (lam : ℂ) :
    baseSpace N 0 1 lam = {0} := by
  ext f; simp only [Set.mem_singleton_iff]
  refine ⟨fun hf ↦ eq_zero_of_supportedOn_zero_one_of_intInnerAdjOp_eq_zero hf.1 hf.2.2.1, ?_⟩
  rintro rfl
  exact eigenBaseSpace_subset_baseSpace N 0 1 lam 0 (eigenBaseSpace N 0 1 lam 0).zero_mem

/-- On `Σ_{0,1}`, every joint base eigenspace `eigenBaseSpace N 0 1 lam mu` is trivial. -/
theorem eigenBaseSpace_zero_one_eq_bot (N : ℕ) (lam mu : ℂ) :
    eigenBaseSpace N 0 1 lam mu = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  exact eq_zero_of_supportedOn_zero_one_of_intInnerAdjOp_eq_zero hf.1 hf.2.2.1

/-! ### 3. Operator-Word Generation and Invariant Spaces `V_{p,q,λ}` and `V_{p,q,λ,μ}` -/

/-- Operator words in `{E_+, I_+, A_0}` of word length `d` and two-level support `(r, s)`
generated from a subset `B` of functions supported in `Σ_{p,q}`. -/
inductive GenWordFrom (N p q : ℕ) (B : Set ((Fin N → ZMod 5) → ℂ)) :
    ℕ → ℕ → ℕ → ((Fin N → ZMod 5) → ℂ) → Prop where
  | base {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ B) : GenWordFrom N p q B 0 p q f
  | extOuter {d r s : ℕ} {g : (Fin N → ZMod 5) → ℂ}
      (hg : GenWordFrom N p q B d r s g) :
      GenWordFrom N p q B (d + 1) (r + 1) s (extOuterAdjOp N g)
  | intOuter {d r s : ℕ} (hr : 1 ≤ r) {g : (Fin N → ZMod 5) → ℂ}
      (hg : GenWordFrom N p q B d r s g) :
      GenWordFrom N p q B (d + 1) (r - 1) (s + 1) (intOuterAdjOp N g)
  | neutral {d r s : ℕ} {g : (Fin N → ZMod 5) → ℂ}
      (hg : GenWordFrom N p q B d r s g) :
      GenWordFrom N p q B (d + 1) r s (neutralAdjOp 5 N g)

/-- Operator words in `{E_+, I_+, A_0}` generated from `baseSpace N p q lam`. -/
abbrev GenWord (N p q : ℕ) (lam : ℂ) : ℕ → ℕ → ℕ → ((Fin N → ZMod 5) → ℂ) → Prop :=
  GenWordFrom N p q (baseSpace N p q lam)

private noncomputable def wordSpan (N p q : ℕ) (B : Set ((Fin N → ZMod 5) → ℂ)) :
    Submodule ℂ ((Fin N → ZMod 5) → ℂ) :=
  Submodule.span ℂ {f | ∃ d r s, GenWordFrom N p q B d r s f}

/-- The subspace `V_{p,q,λ}` spanned over `ℂ` by words in `{E_+, I_+, A_0}` applied to elements of
`baseSpace N p q lam`. -/
noncomputable def invariantSpace (N p q : ℕ) (lam : ℂ) :
    Submodule ℂ ((Fin N → ZMod 5) → ℂ) :=
  wordSpan N p q (baseSpace N p q lam)

/-- The subspace `V_{p,q,λ,μ}` spanned over `ℂ` by words in `{E_+, I_+, A_0}` applied to elements
of the joint base eigenspace `eigenBaseSpace N p q lam mu`. -/
noncomputable def eigenInvariantSpace (N p q : ℕ) (lam mu : ℂ) :
    Submodule ℂ ((Fin N → ZMod 5) → ℂ) :=
  wordSpan N p q (eigenBaseSpace N p q lam mu : Set ((Fin N → ZMod 5) → ℂ))

private theorem genWordFrom_mem_wordSpan {N p q d r s : ℕ} {B : Set ((Fin N → ZMod 5) → ℂ)}
    {f : (Fin N → ZMod 5) → ℂ} (hw : GenWordFrom N p q B d r s f) :
    f ∈ wordSpan N p q B :=
  Submodule.subset_span ⟨d, r, s, hw⟩

private theorem genWordFrom_supportedOn {N p q d r s : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hw : GenWordFrom N p q B d r s f) :
    f ∈ supportedOn (twoLevelSet 5 N r s) := by
  induction hw with
  | base hf => exact (hB hf).1
  | extOuter _ ih => exact extOuterAdjOp_maps_twoLevelSet ih
  | intOuter hr _ ih => exact intOuterAdjOp_maps_twoLevelSet hr ih
  | neutral _ ih => exact neutralAdjOp_maps_twoLevelSet ih

/-- Every generating word in `GenWord N p q lam d r s` is supported in `Σ_{r,s}`. -/
theorem genWord_supportedOn {N p q d r s : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hw : GenWord N p q lam d r s f) : f ∈ supportedOn (twoLevelSet 5 N r s) :=
  genWordFrom_supportedOn Set.Subset.rfl hw

/-- Every generating word in `GenWord N p q lam d r s` belongs to `invariantSpace N p q lam`. -/
theorem genWord_mem_invariantSpace {N p q d r s : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hw : GenWord N p q lam d r s f) : f ∈ invariantSpace N p q lam :=
  genWordFrom_mem_wordSpan hw

/-- Every base function in `baseSpace N p q lam` belongs to `invariantSpace N p q lam`. -/
theorem baseSpace_subset_invariantSpace (N p q : ℕ) (lam : ℂ) :
    baseSpace N p q lam ⊆ (invariantSpace N p q lam : Set ((Fin N → ZMod 5) → ℂ)) :=
  fun _ hf ↦ genWordFrom_mem_wordSpan (.base hf)

/-- `eigenBaseSpace N p q lam mu` is a submodule of `eigenInvariantSpace N p q lam mu`. -/
theorem eigenBaseSpace_le_eigenInvariantSpace (N p q : ℕ) (lam mu : ℂ) :
    eigenBaseSpace N p q lam mu ≤ eigenInvariantSpace N p q lam mu :=
  fun _ hf ↦ genWordFrom_mem_wordSpan (.base hf)

private theorem genWordFrom_mono {N p q d r s : ℕ} {B₁ B₂ : Set ((Fin N → ZMod 5) → ℂ)}
    (hsub : B₁ ⊆ B₂) {f : (Fin N → ZMod 5) → ℂ} (hw : GenWordFrom N p q B₁ d r s f) :
    GenWordFrom N p q B₂ d r s f := by
  induction hw with
  | base hf => exact .base (hsub hf)
  | extOuter _ ih => exact .extOuter ih
  | intOuter hr _ ih => exact .intOuter hr ih
  | neutral _ ih => exact .neutral ih

/-- Each `eigenInvariantSpace N p q lam mu` is contained in `invariantSpace N p q lam`. -/
theorem eigenInvariantSpace_le_invariantSpace (N p q : ℕ) (lam mu : ℂ) :
    eigenInvariantSpace N p q lam mu ≤ invariantSpace N p q lam := by
  refine Submodule.span_mono ?_
  rintro f ⟨d, r, s, hw⟩
  exact ⟨d, r, s, genWordFrom_mono (eigenBaseSpace_subset_baseSpace N p q lam mu) hw⟩

/-! ### 4. Closure Under All Subadjacencies, Reflections, Projections, and Graph Adjacency -/

private lemma map_mem_span_of_forall {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Set V} (T : V →ₗ[ℂ] V) (hS : ∀ g ∈ S, T g ∈ Submodule.span ℂ S)
    {f : V} (hf : f ∈ Submodule.span ℂ S) : T f ∈ Submodule.span ℂ S := by
  have hle : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap T :=
    Submodule.span_le.mpr fun g hg ↦ hS g hg
  exact hle hf

private lemma comp_eq_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S T U : V →ₗ[ℂ] V} (h : S ∘ₗ T = U) (g : V) : S (T g) = U g :=
  congrArg (fun L ↦ L g) h

private theorem extOuterAdjOp_mem_wordSpan {N p q : ℕ} {B : Set ((Fin N → ZMod 5) → ℂ)}
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    extOuterAdjOp N f ∈ wordSpan N p q B := by
  refine map_mem_span_of_forall (extOuterAdjOp N) ?_ hf
  rintro g ⟨d, r, s, hw⟩; exact genWordFrom_mem_wordSpan (.extOuter hw)

private theorem intOuterAdjOp_mem_wordSpan {N p q : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    intOuterAdjOp N f ∈ wordSpan N p q B := by
  refine map_mem_span_of_forall (intOuterAdjOp N) ?_ hf
  rintro g ⟨d, r, s, hw⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [intOuterAdjOp_eq_zero_of_p_zero (genWordFrom_supportedOn hB hw)]
    exact (wordSpan N p q B).zero_mem
  · exact genWordFrom_mem_wordSpan (.intOuter hr hw)

private theorem neutralAdjOp_mem_wordSpan {N p q : ℕ} {B : Set ((Fin N → ZMod 5) → ℂ)}
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    neutralAdjOp 5 N f ∈ wordSpan N p q B := by
  refine map_mem_span_of_forall (neutralAdjOp 5 N) ?_ hf
  rintro g ⟨d, r, s, hw⟩; exact genWordFrom_mem_wordSpan (.neutral hw)

private theorem twistedIntOuterAdjOp_mem_wordSpan {N p q : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    twistedIntOuterAdjOp N f ∈ wordSpan N p q B := by
  rw [funext (twistedIntOuterAdjOp_apply N f)]
  exact (wordSpan N p q B).sub_mem
    (neutralAdjOp_mem_wordSpan (intOuterAdjOp_mem_wordSpan hB hf))
    (intOuterAdjOp_mem_wordSpan hB (neutralAdjOp_mem_wordSpan hf))

private theorem levelOneReflectOp_mem_wordSpan {N p q : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    levelOneReflectOp N f ∈ wordSpan N p q B := by
  refine map_mem_span_of_forall (levelOneReflectOp N) ?_ hf
  rintro g ⟨d, r, s, hw⟩
  induction hw with
  | base hf₀ =>
    rw [(hB hf₀).2.2.2.1]
    exact (wordSpan N p q B).smul_mem lam (genWordFrom_mem_wordSpan (.base hf₀))
  | @extOuter _ _ _ g₀ hg ih =>
    rw [comp_eq_apply (levelOneReflectOp_extOuterAdjOp N) g₀, LinearMap.add_apply,
      LinearMap.comp_apply]
    exact (wordSpan N p q B).add_mem (extOuterAdjOp_mem_wordSpan ih)
      (genWordFrom_mem_wordSpan (.extOuter hg))
  | @intOuter _ _ _ _ g₀ hg ih =>
    rw [comp_eq_apply (levelOneReflectOp_intOuterAdjOp N) g₀, LinearMap.sub_apply,
      LinearMap.comp_apply]
    exact (wordSpan N p q B).sub_mem (intOuterAdjOp_mem_wordSpan hB ih)
      (twistedIntOuterAdjOp_mem_wordSpan hB (genWordFrom_mem_wordSpan hg))
  | @neutral _ _ _ g₀ _ ih =>
    rw [comp_eq_apply (levelOneReflectOp_comm_neutralAdjOp N) g₀, LinearMap.comp_apply]
    exact neutralAdjOp_mem_wordSpan ih

private theorem extInnerAdjOp_mem_wordSpan {N p q : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    extInnerAdjOp N f ∈ wordSpan N p q B := by
  refine map_mem_span_of_forall (extInnerAdjOp N) ?_ hf
  rintro g ⟨d, r, s, hw⟩
  induction hw with
  | base hf₀ => rw [(hB hf₀).2.1]; exact (wordSpan N p q B).zero_mem
  | @extOuter _ r₀ s₀ g₀ hg ih =>
    have hcomm := commOp_ext_eq_of_supportedOn (genWordFrom_supportedOn hB hg)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
    rw [eq_add_of_sub_eq' hcomm]
    have hg_mem := genWordFrom_mem_wordSpan hg
    exact (wordSpan N p q B).add_mem (extOuterAdjOp_mem_wordSpan ih)
      ((wordSpan N p q B).sub_mem ((wordSpan N p q B).smul_mem _ hg_mem)
        (levelOneReflectOp_mem_wordSpan hB hg_mem))
  | @intOuter _ _ _ _ g₀ _ ih =>
    rw [comp_eq_apply (extInnerAdjOp_comm_intOuterAdjOp N) g₀, LinearMap.comp_apply]
    exact intOuterAdjOp_mem_wordSpan hB ih
  | @neutral _ _ _ g₀ _ ih =>
    rw [comp_eq_apply (extInnerAdjOp_comm_neutralAdjOp N) g₀, LinearMap.comp_apply]
    exact neutralAdjOp_mem_wordSpan ih

private theorem intInner_and_comm_mem_wordSpan_of_genWord {N p q d r s : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {g : (Fin N → ZMod 5) → ℂ} (hw : GenWordFrom N p q B d r s g) :
    intInnerAdjOp N g ∈ wordSpan N p q B ∧
      intInnerNeutralCommOp N g ∈ wordSpan N p q B := by
  induction hw with
  | @base f₀ hf₀ =>
    rcases hB hf₀ with ⟨_, _, hI₀, _, mu, hA₀⟩
    refine ⟨by rw [hI₀]; exact (wordSpan N p q B).zero_mem, ?_⟩
    have hK₀ : intInnerNeutralCommOp N f₀ = 0 := by
      ext v; rw [intInnerNeutralCommOp_apply, hA₀, map_smul, hI₀, smul_zero, map_zero]; simp
    rw [hK₀]; exact (wordSpan N p q B).zero_mem
  | @extOuter _ _ _ g₀ _ ih =>
    refine ⟨?_, ?_⟩
    · rw [comp_eq_apply (intInnerAdjOp_comm_extOuterAdjOp N) g₀, LinearMap.comp_apply]
      exact extOuterAdjOp_mem_wordSpan ih.1
    · rw [comp_eq_apply (intInnerNeutralCommOp_comm_extOuterAdjOp N) g₀, LinearMap.comp_apply]
      exact extOuterAdjOp_mem_wordSpan ih.2
  | @intOuter _ _ _ _ g₀ hg ih =>
    have hg_mem := genWordFrom_mem_wordSpan hg
    refine ⟨?_, ?_⟩
    · have hcomm := commOp_int_eq_of_supportedOn (genWordFrom_supportedOn hB hg)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
      rw [eq_add_of_sub_eq' hcomm]
      exact (wordSpan N p q B).add_mem (intOuterAdjOp_mem_wordSpan hB ih.1)
        ((wordSpan N p q B).smul_mem _ hg_mem)
    · rw [comp_eq_apply (intInnerNeutralCommOp_intOuterAdjOp N) g₀, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.comp_apply]
      exact (wordSpan N p q B).add_mem (intOuterAdjOp_mem_wordSpan hB ih.2)
        ((wordSpan N p q B).sub_mem (levelOneReflectOp_mem_wordSpan hB hg_mem)
          (neutralAdjOp_mem_wordSpan hg_mem))
  | @neutral _ _ _ g₀ _ ih =>
    refine ⟨?_, ?_⟩
    · have hI : intInnerAdjOp N (neutralAdjOp 5 N g₀) =
          intInnerNeutralCommOp N g₀ + neutralAdjOp 5 N (intInnerAdjOp N g₀) := by
        ext v; have hv := intInnerNeutralCommOp_apply N g₀ v
        simp only [Pi.add_apply]; linear_combination -hv
      rw [hI]; exact (wordSpan N p q B).add_mem ih.2 (neutralAdjOp_mem_wordSpan ih.1)
    · rw [comp_eq_apply (intInnerNeutralCommOp_comp_neutralAdjOp N) g₀, LinearMap.add_apply,
        LinearMap.comp_apply]
      exact (wordSpan N p q B).add_mem (neutralAdjOp_mem_wordSpan ih.2) ih.1

private theorem intInnerAdjOp_mem_wordSpan {N p q : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    intInnerAdjOp N f ∈ wordSpan N p q B := by
  refine map_mem_span_of_forall (intInnerAdjOp N) ?_ hf
  rintro g ⟨d, r, s, hw⟩
  exact (intInner_and_comm_mem_wordSpan_of_genWord hB hw).1

private theorem twoLevelProj_mem_wordSpan {N p q : ℕ} (r' s' : ℕ) {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    twoLevelProj N r' s' f ∈ wordSpan N p q B := by
  refine map_mem_span_of_forall (twoLevelProj N r' s') ?_ hf
  rintro g ⟨d, r, s, hw⟩
  have hsupp := genWordFrom_supportedOn hB hw
  by_cases hrs : r = r' ∧ s = s'
  · rcases hrs with ⟨rfl, rfl⟩
    rw [twoLevelProj_eq_self_of_supportedOn hsupp]; exact genWordFrom_mem_wordSpan hw
  · have hzero : twoLevelProj N r' s' g = 0 := by
      rw [mem_supportedOn_iff] at hsupp; ext v; rw [twoLevelProj_apply, Pi.zero_apply]
      split_ifs with hv
      · refine hsupp v fun hv1 ↦ hrs ?_
        rw [mem_twoLevelSet_iff] at hv hv1
        exact ⟨hv1.1.symm.trans hv.1, hv1.2.symm.trans hv.2⟩
      · rfl
    rw [hzero]; exact (wordSpan N p q B).zero_mem

private theorem adjOp_mem_wordSpan {N p q : ℕ} {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    adjOp 5 N f ∈ wordSpan N p q B := by
  rw [adjOp_eq_sum, outerAdjOp_eq_ext_add_int, innerAdjOp_eq_ext_add_int]
  simp only [LinearMap.add_apply]
  exact (wordSpan N p q B).add_mem
    ((wordSpan N p q B).add_mem
      ((wordSpan N p q B).add_mem (extOuterAdjOp_mem_wordSpan hf)
        (intOuterAdjOp_mem_wordSpan hB hf))
      ((wordSpan N p q B).add_mem (extInnerAdjOp_mem_wordSpan hB hf)
        (intInnerAdjOp_mem_wordSpan hB hf)))
    (neutralAdjOp_mem_wordSpan hf)

private theorem subAdjOp_mem_wordSpan {N p q : ℕ} (r₀ s₀ r' s' : ℕ) {lam : ℂ}
    {B : Set ((Fin N → ZMod 5) → ℂ)} (hB : B ⊆ baseSpace N p q lam)
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ wordSpan N p q B) :
    subAdjOp N r₀ s₀ r' s' f ∈ wordSpan N p q B := by
  rw [subAdjOp_def, LinearMap.comp_apply, LinearMap.comp_apply]
  exact twoLevelProj_mem_wordSpan r' s' hB
    (adjOp_mem_wordSpan hB (twoLevelProj_mem_wordSpan r₀ s₀ hB hf))

/-- `invariantSpace N p q lam` is invariant under `E_+`. -/
theorem extOuterAdjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : extOuterAdjOp N f ∈ invariantSpace N p q lam :=
  extOuterAdjOp_mem_wordSpan hf

/-- `invariantSpace N p q lam` is invariant under `I_+`. -/
theorem intOuterAdjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : intOuterAdjOp N f ∈ invariantSpace N p q lam :=
  intOuterAdjOp_mem_wordSpan Set.Subset.rfl hf

/-- `invariantSpace N p q lam` is invariant under `A_0`. -/
theorem neutralAdjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : neutralAdjOp 5 N f ∈ invariantSpace N p q lam :=
  neutralAdjOp_mem_wordSpan hf

/-- `invariantSpace N p q lam` is invariant under `A_+ = E_+ + I_+`. -/
theorem outerAdjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : outerAdjOp 5 N f ∈ invariantSpace N p q lam := by
  rw [outerAdjOp_eq_ext_add_int, LinearMap.add_apply]
  exact (invariantSpace N p q lam).add_mem (extOuterAdjOp_mem_invariantSpace hf)
    (intOuterAdjOp_mem_invariantSpace hf)

/-- `invariantSpace N p q lam` is invariant under `R_1`. -/
theorem levelOneReflectOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ}
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ invariantSpace N p q lam) :
    levelOneReflectOp N f ∈ invariantSpace N p q lam :=
  levelOneReflectOp_mem_wordSpan Set.Subset.rfl hf

/-- `invariantSpace N p q lam` is invariant under `E_-`. -/
theorem extInnerAdjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : extInnerAdjOp N f ∈ invariantSpace N p q lam :=
  extInnerAdjOp_mem_wordSpan Set.Subset.rfl hf

/-- `invariantSpace N p q lam` is invariant under `I_-`. -/
theorem intInnerAdjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : intInnerAdjOp N f ∈ invariantSpace N p q lam :=
  intInnerAdjOp_mem_wordSpan Set.Subset.rfl hf

/-- `invariantSpace N p q lam` is invariant under `A_- = E_- + I_-`. -/
theorem innerAdjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : innerAdjOp 5 N f ∈ invariantSpace N p q lam := by
  rw [innerAdjOp_eq_ext_add_int, LinearMap.add_apply]
  exact (invariantSpace N p q lam).add_mem (extInnerAdjOp_mem_invariantSpace hf)
    (intInnerAdjOp_mem_invariantSpace hf)

/-- `invariantSpace N p q lam` is invariant under every two-level projection `P_{r',s'}`. -/
theorem twoLevelProj_mem_invariantSpace {N p q : ℕ} (r' s' : ℕ) {lam : ℂ}
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ invariantSpace N p q lam) :
    twoLevelProj N r' s' f ∈ invariantSpace N p q lam :=
  twoLevelProj_mem_wordSpan r' s' Set.Subset.rfl hf

/-- `invariantSpace N p q lam` is invariant under every block subadjacency
`A_{(r_0,s_0) → (r',s')}`. -/
theorem subAdjOp_mem_invariantSpace {N p q : ℕ} (r₀ s₀ r' s' : ℕ) {lam : ℂ}
    {f : (Fin N → ZMod 5) → ℂ} (hf : f ∈ invariantSpace N p q lam) :
    subAdjOp N r₀ s₀ r' s' f ∈ invariantSpace N p q lam :=
  subAdjOp_mem_wordSpan r₀ s₀ r' s' Set.Subset.rfl hf

/-- Full adjacency invariance of `invariantSpace N p q lam` on `C_5^N`. -/
theorem adjOp_mem_invariantSpace {N p q : ℕ} {lam : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ invariantSpace N p q lam) : adjOp 5 N f ∈ invariantSpace N p q lam :=
  adjOp_mem_wordSpan Set.Subset.rfl hf

/-- Full adjacency invariance of `eigenInvariantSpace N p q lam mu` on `C_5^N`. -/
theorem adjOp_mem_eigenInvariantSpace {N p q : ℕ} {lam mu : ℂ} {f : (Fin N → ZMod 5) → ℂ}
    (hf : f ∈ eigenInvariantSpace N p q lam mu) :
    adjOp 5 N f ∈ eigenInvariantSpace N p q lam mu :=
  adjOp_mem_wordSpan (eigenBaseSpace_subset_baseSpace N p q lam mu) hf

/-- On `Σ_{0,1}`, `invariantSpace N 0 1 lam` is trivial. -/
theorem invariantSpace_zero_one_eq_bot (N : ℕ) (lam : ℂ) :
    invariantSpace N 0 1 lam = ⊥ := by
  refine (Submodule.span_eq_bot).mpr ?_
  rintro f ⟨d, r, s, hw⟩
  induction hw with
  | base hf₀ => rwa [baseSpace_zero_one_eq_singleton_zero, Set.mem_singleton_iff] at hf₀
  | extOuter _ ih => rw [ih, map_zero]
  | intOuter _ _ ih => rw [ih, map_zero]
  | neutral _ ih => rw [ih, map_zero]

/-- On `Σ_{0,1}`, `eigenInvariantSpace N 0 1 lam mu` is trivial. -/
theorem eigenInvariantSpace_zero_one_eq_bot (N : ℕ) (lam mu : ℂ) :
    eigenInvariantSpace N 0 1 lam mu = ⊥ :=
  eq_bot_iff.mpr ((eigenInvariantSpace_le_invariantSpace N 0 1 lam mu).trans
    (invariantSpace_zero_one_eq_bot N lam).le)

end Papers.arxiv_2012_11752.C5
