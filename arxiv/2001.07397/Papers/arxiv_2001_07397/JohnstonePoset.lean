module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong Shen, Xiaoyong Xi, Xiaoquan Xu,
   Dongsheng Zhao, "On open well-filtered spaces", arXiv:2001.07397v3,
   https://arxiv.org/abs/2001.07397v3, DOI: https://doi.org/10.23638/LMCS-16(4:18)2020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.Rudin

/-!
# Johnstone's DCPO and the Modified Johnstone Poset

This module formalizes Johnstone's classical non-sober directed-complete partial order
`Papers.arxiv_2001_07397.Order.JohnstoneDcpo`
($\mathbb{J} = \mathbb{N}^+ \times (\mathbb{N}^+ \cup \{\top\})$) and the modified Johnstone
poset `Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset` ($P = \mathbb{J} \sqcup \mathbb{N}^+$)
used to separate open well-filtered spaces from $d$-spaces and $\omega$-well-filtered spaces under
the Scott topology.

It also formalizes the disproof of transitivity for the literal prose relation
`Papers.arxiv_2001_07397.Order.literalJohnstoneRel`
(`Papers.arxiv_2001_07397.Order.not_isTrans_literalJohnstoneRel`), establishes its transitive
closure partial order matching the Hasse diagram in Figure 1, proves non-directed-completeness of
`Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset` and failure of the $d$-space property on
`Topology.WithScott Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset`, and develops the
structural properties of directed suprema, Scott-open threshold witnesses, and Scott-closed tail
downsets on `Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset`.

## Main declarations

- `Papers.arxiv_2001_07397.Order.JohnstoneDcpo`: Johnstone's poset
  $\mathbb{N}^+ \times (\mathbb{N}^+ \cup \{\top\})$, with `PartialOrder`, characterization lemmas
  `Papers.arxiv_2001_07397.Order.JohnstoneDcpo.le_iff`,
  `Papers.arxiv_2001_07397.Order.JohnstoneDcpo.coe_le_coe_iff`,
  `Papers.arxiv_2001_07397.Order.JohnstoneDcpo.coe_le_top_iff`,
  `Papers.arxiv_2001_07397.Order.JohnstoneDcpo.top_le_iff_eq`, and
  `Papers.arxiv_2001_07397.Order.instIsDirectedCompleteJohnstoneDcpo`.
- `Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset`: the disjoint union
  $\mathbb{J} \sqcup \mathbb{N}^+$, together with the literal prose relation
  `Papers.arxiv_2001_07397.Order.literalJohnstoneRel`, its transitivity disproof
  `Papers.arxiv_2001_07397.Order.not_isTrans_literalJohnstoneRel`, and the transitive-closure
  `PartialOrder` with `@[simp]` lemmas
  `Papers.arxiv_2001_07397.Order.ofNat_le_ofNat_iff`,
  `Papers.arxiv_2001_07397.Order.ofJ_le_ofJ_iff`,
  `Papers.arxiv_2001_07397.Order.ofNat_le_ofJ_iff`,
  `Papers.arxiv_2001_07397.Order.not_ofJ_le_ofNat`, and
  `Papers.arxiv_2001_07397.Order.ofJ_top_le_iff_eq`.
- `Papers.arxiv_2001_07397.Order.t0Space_withScott_modifiedJohnstonePoset`,
  `Papers.arxiv_2001_07397.Order.not_isDirectedComplete_modifiedJohnstonePoset`,
  `Papers.arxiv_2001_07397.Order.not_isDSpace_withScott_modifiedJohnstonePoset`: $T_0$ separation
  of the Scott space $\Sigma P$, failure of directed completeness of $P$, and failure of
  `TopologicalSpace.IsDSpace` on $\Sigma P$.
- `Papers.arxiv_2001_07397.Order.directedOn_ofJ_coe_image`,
  `Papers.arxiv_2001_07397.Order.isLUB_ofJ_coe_image`,
  `Papers.arxiv_2001_07397.Order.isLUB_ofJ_top_of_mem`,
  `Papers.arxiv_2001_07397.Order.isLUB_mem_or_subset_range_ofJ`: column directedness, column least
  upper bounds, maximal point least upper bounds, and the dichotomy for directed subsets admitting
  a supremum in $P$.
- `Papers.arxiv_2001_07397.Order.exists_ofJ_top_mem_of_isUpperSet`,
  `Papers.arxiv_2001_07397.Order.exists_ofJ_top_mem_of_isOpen_scott`,
  `Papers.arxiv_2001_07397.Order.exists_min_forall_ge_ofJ_top_mem`,
  `Papers.arxiv_2001_07397.Order.scottTopThreshold`,
  `Papers.arxiv_2001_07397.Order.scottTopThreshold_spec`,
  `Papers.arxiv_2001_07397.Order.scottTopThreshold_min`: existence of a minimal column threshold
  $n_U \in \mathbb{N}^+$ above which every $(n, \top)$ lies in a nonempty Scott-open set $U$.
- `Papers.arxiv_2001_07397.Order.exists_min_ofJ_coe_mem`,
  `Papers.arxiv_2001_07397.Order.scottColThreshold`,
  `Papers.arxiv_2001_07397.Order.scottColThreshold_spec`,
  `Papers.arxiv_2001_07397.Order.scottColThreshold_min`: existence of a minimal finite height
  $\phi_U(n) \in \mathbb{N}^+$ in column $n$ whenever $(n, \top) \in U$ for a Scott-open set $U$.
- `Papers.arxiv_2001_07397.Order.tailDownSet`,
  `Papers.arxiv_2001_07397.Order.tailDownSet_antitone`,
  `Papers.arxiv_2001_07397.Order.ofJ_coe_self_mem_tailDownSet`,
  `Papers.arxiv_2001_07397.Order.isClosed_tailDownSet`,
  `Papers.arxiv_2001_07397.Order.isOpen_compl_tailDownSet`,
  `Papers.arxiv_2001_07397.Order.iInter_tailDownSet_eq_empty`,
  `Papers.arxiv_2001_07397.Order.iUnion_compl_tailDownSet_eq_univ`: Scott-closedness and vanishing
  intersection of the tail downsets $\bigcup_{k \ge n} \downarrow (k, f(k))$.

## Source correspondence

- `On_Open_well-filtered_spaces_v3_.tex`:
  - Example 4.13 (poset $P = \mathbb{J} \cup \mathbb{N}$, clauses `(c1)`--`(c4)`, Figure 1
    transitive-closure relation, and non-$d$-space witness):
    `Papers.arxiv_2001_07397.Order.JohnstoneDcpo`,
    `Papers.arxiv_2001_07397.Order.instIsDirectedCompleteJohnstoneDcpo`,
    `Papers.arxiv_2001_07397.Order.ModifiedJohnstonePoset`,
    `Papers.arxiv_2001_07397.Order.literalJohnstoneRel`,
    `Papers.arxiv_2001_07397.Order.not_isTrans_literalJohnstoneRel`,
    `Papers.arxiv_2001_07397.Order.t0Space_withScott_modifiedJohnstonePoset`,
    `Papers.arxiv_2001_07397.Order.not_isDirectedComplete_modifiedJohnstonePoset`,
    `Papers.arxiv_2001_07397.Order.not_isDSpace_withScott_modifiedJohnstonePoset`,
    `Papers.arxiv_2001_07397.Order.directedOn_ofJ_coe_image`,
    `Papers.arxiv_2001_07397.Order.isLUB_ofJ_coe_image`,
    `Papers.arxiv_2001_07397.Order.isLUB_ofJ_top_of_mem`,
    `Papers.arxiv_2001_07397.Order.isLUB_mem_or_subset_range_ofJ`,
    `Papers.arxiv_2001_07397.Order.exists_ofJ_top_mem_of_isUpperSet`,
    `Papers.arxiv_2001_07397.Order.exists_ofJ_top_mem_of_isOpen_scott`,
    `Papers.arxiv_2001_07397.Order.exists_min_forall_ge_ofJ_top_mem`,
    `Papers.arxiv_2001_07397.Order.scottTopThreshold`,
    `Papers.arxiv_2001_07397.Order.scottTopThreshold_spec`,
    `Papers.arxiv_2001_07397.Order.scottTopThreshold_min`,
    `Papers.arxiv_2001_07397.Order.exists_min_ofJ_coe_mem`,
    `Papers.arxiv_2001_07397.Order.scottColThreshold`,
    `Papers.arxiv_2001_07397.Order.scottColThreshold_spec`,
    `Papers.arxiv_2001_07397.Order.scottColThreshold_min`,
    `Papers.arxiv_2001_07397.Order.tailDownSet`,
    `Papers.arxiv_2001_07397.Order.isClosed_tailDownSet`,
    `Papers.arxiv_2001_07397.Order.isOpen_compl_tailDownSet`,
    `Papers.arxiv_2001_07397.Order.iInter_tailDownSet_eq_empty`,
    `Papers.arxiv_2001_07397.Order.iUnion_compl_tailDownSet_eq_univ`.
-/

public section

open Set Topology

namespace Papers.arxiv_2001_07397

open _root_.Order

namespace Order

/-! ### Positive-natural well-ordering and boundedness helpers -/

private lemma exists_min_pnat {P : ℕ+ → Prop} (h : ∃ k : ℕ+, P k) :
    ∃ k₀ : ℕ+, P k₀ ∧ ∀ k : ℕ+, P k → k₀ ≤ k := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : 0 < n, P ⟨n, hn⟩ := by
    obtain ⟨⟨n, hn⟩, hP⟩ := h
    exact ⟨n, hn, hP⟩
  obtain ⟨hn₀, hP₀⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hn₀⟩, hP₀, fun k hk ↦ ?_⟩
  exact Nat.find_min' hex ⟨k.2, hk⟩

private lemma exists_max_of_bddAbove_pnat {S : Set ℕ+} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ B ∈ S, B ∈ upperBounds S := by
  obtain ⟨B, hBS, hBmin⟩ := exists_min_pnat hbdd
  refine ⟨B, ?_, hBS⟩
  by_contra hBnot
  obtain ⟨a₀, ha₀S⟩ := hne
  have ha₀lt : (a₀ : ℕ) < (B : ℕ) :=
    lt_of_le_of_ne (hBS ha₀S) (fun heq ↦ hBnot (PNat.eq heq ▸ ha₀S))
  have hBgt1 : 1 < (B : ℕ) := lt_of_le_of_lt a₀.2 ha₀lt
  let B' : ℕ+ := ⟨(B : ℕ) - 1, by omega⟩
  have hB'ub : B' ∈ upperBounds S := by
    intro k hkS
    have hklt : (k : ℕ) < (B : ℕ) :=
      lt_of_le_of_ne (hBS hkS) (fun heq ↦ hBnot (PNat.eq heq ▸ hkS))
    change (k : ℕ) ≤ (B : ℕ) - 1
    omega
  have hBle : (B : ℕ) ≤ (B : ℕ) - 1 := hBmin B' hB'ub
  omega

private lemma exists_gt_of_not_bddAbove_pnat {S : Set ℕ+} (hS : ¬ BddAbove S) (r : ℕ+) :
    ∃ k ∈ S, r < k := by
  by_contra! hle
  exact hS ⟨r, hle⟩

private lemma not_bddAbove_univ_pnat : ¬ BddAbove (Set.univ : Set ℕ+) := by
  rintro ⟨B, hB⟩
  have hle : (B : ℕ) + 1 ≤ (B : ℕ) := hB (Set.mem_univ (B : ℕ).succPNat)
  exact Nat.not_succ_le_self (B : ℕ) hle

/-! ### Johnstone's DCPO $\mathbb{J} = \mathbb{N}^+ \times (\mathbb{N}^+ \cup \{\top\})$ -/

/-- Johnstone's classical non-sober dcpo
$\mathbb{J} = \mathbb{N}^+ \times (\mathbb{N}^+ \cup \{\top\})$, consisting of countably many
vertical $\omega + 1$ columns indexed by `fst : ℕ+` with cross-column order relations
$(m, k) \le (n, \top)$ whenever $k \le n$. -/
@[ext]
structure JohnstoneDcpo where
  /-- Column index in $\mathbb{N}^+$. -/
  fst : ℕ+
  /-- Vertical height in $\mathbb{N}^+ \cup \{\top\}$ (`WithTop ℕ+`). -/
  snd : WithTop ℕ+
  deriving DecidableEq

/-- Canonical point $(1, \top)$ inhabiting `Papers.arxiv_2001_07397.Order.JohnstoneDcpo`. -/
scoped instance instInhabitedJohnstoneDcpo : Inhabited JohnstoneDcpo :=
  ⟨⟨1, ⊤⟩⟩

/-- `Papers.arxiv_2001_07397.Order.JohnstoneDcpo` has at least two distinct elements. -/
scoped instance instNontrivialJohnstoneDcpo : Nontrivial JohnstoneDcpo :=
  ⟨⟨⟨1, ((1 : ℕ+) : WithTop ℕ+)⟩, ⟨1, ⊤⟩,
    fun h ↦ WithTop.coe_ne_top (congrArg JohnstoneDcpo.snd h)⟩⟩

/-- Partial order on `Papers.arxiv_2001_07397.Order.JohnstoneDcpo`: $x \le y$ holds either within
the same column (`x.fst = y.fst ∧ x.snd ≤ y.snd`) or from a finite height into a column top with at
least that index (`y.snd = ⊤ ∧ x.snd ≤ ↑y.fst`). -/
scoped instance instPartialOrderJohnstoneDcpo : PartialOrder JohnstoneDcpo where
  le x y := (x.fst = y.fst ∧ x.snd ≤ y.snd) ∨ (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ+))
  le_refl x := Or.inl ⟨rfl, le_rfl⟩
  le_trans x y z hxy hyz := by
    rcases hxy with ⟨hxy₁, hxy₂⟩ | ⟨hy_top, hxy₂⟩
    · rcases hyz with ⟨hyz₁, hyz₂⟩ | ⟨hz_top, hyz₂⟩
      · exact Or.inl ⟨hxy₁.trans hyz₁, hxy₂.trans hyz₂⟩
      · exact Or.inr ⟨hz_top, hxy₂.trans hyz₂⟩
    · rcases hyz with ⟨hyz₁, hyz₂⟩ | ⟨_, hyz₂⟩
      · have hz_top : z.snd = ⊤ := top_le_iff.mp (hy_top ▸ hyz₂)
        exact Or.inr ⟨hz_top, hyz₁ ▸ hxy₂⟩
      · exact False.elim (WithTop.coe_ne_top (top_le_iff.mp (hy_top ▸ hyz₂)))
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨hxy₁, hxy₂⟩ | ⟨hy_top, hxy₂⟩
    · rcases hyx with ⟨_, hyx₂⟩ | ⟨hx_top, hyx₂⟩
      · exact JohnstoneDcpo.ext hxy₁ (le_antisymm hxy₂ hyx₂)
      · have hy_top : y.snd = ⊤ := top_le_iff.mp (hx_top ▸ hxy₂)
        exact False.elim (WithTop.coe_ne_top (top_le_iff.mp (hy_top ▸ hyx₂)))
    · rcases hyx with ⟨_, hyx₂⟩ | ⟨hx_top, _⟩
      · have hx_top : x.snd = ⊤ := top_le_iff.mp (hy_top ▸ hyx₂)
        exact False.elim (WithTop.coe_ne_top (top_le_iff.mp (hx_top ▸ hxy₂)))
      · exact False.elim (WithTop.coe_ne_top (top_le_iff.mp (hx_top ▸ hxy₂)))

namespace JohnstoneDcpo

/-- Explicit unfolding equivalence for the partial order on `Order.JohnstoneDcpo`. -/
theorem le_iff {x y : JohnstoneDcpo} :
    x ≤ y ↔ (x.fst = y.fst ∧ x.snd ≤ y.snd) ∨ (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ+)) :=
  Iff.rfl

/-- Two finite-height points in `Order.JohnstoneDcpo` are comparable if and only if they lie in the
same column and their heights are ordered in `ℕ+`. -/
@[simp, grind =]
theorem coe_le_coe_iff {m n a b : ℕ+} :
    (⟨m, (a : WithTop ℕ+)⟩ : JohnstoneDcpo) ≤ ⟨n, (b : WithTop ℕ+)⟩ ↔ m = n ∧ a ≤ b := by
  simp [le_iff]

/-- A finite-height point $(m, a)$ lies below a column top $(n, \top)$ in `Order.JohnstoneDcpo` if
and only if $m = n$ or $a \le n$. -/
@[simp, grind =]
theorem coe_le_top_iff {m n a : ℕ+} :
    (⟨m, (a : WithTop ℕ+)⟩ : JohnstoneDcpo) ≤ ⟨n, ⊤⟩ ↔ m = n ∨ a ≤ n := by
  simp [le_iff]

/-- Every column top $(m, \top)$ is maximal in `Order.JohnstoneDcpo`. -/
@[simp, grind =]
theorem top_le_iff_eq {m : ℕ+} {y : JohnstoneDcpo} :
    (⟨m, ⊤⟩ : JohnstoneDcpo) ≤ y ↔ y = ⟨m, ⊤⟩ := by
  constructor
  · intro h
    rcases le_iff.mp h with ⟨hm, htop⟩ | ⟨_, hbad⟩
    · exact JohnstoneDcpo.ext hm.symm (top_le_iff.mp htop)
    · exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hbad))
  · rintro rfl
    exact le_rfl

/-- Any unbounded subset of finite heights in column `m` has $(m, \top)$ as its least upper bound
in `Order.JohnstoneDcpo`. -/
theorem isLUB_coe_image {m : ℕ+} {S : Set ℕ+} (hS : ¬ BddAbove S) :
    IsLUB ((fun k : ℕ+ ↦ (⟨m, (k : WithTop ℕ+)⟩ : JohnstoneDcpo)) '' S) ⟨m, ⊤⟩ := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨k, _, rfl⟩
    exact coe_le_top_iff.mpr (Or.inl rfl)
  · rcases b with ⟨n, r | r⟩
    · by_cases hmn : m = n
      · subst hmn
        exact le_rfl
      · obtain ⟨k, hkS, hnk⟩ := exists_gt_of_not_bddAbove_pnat hS n
        have hle := coe_le_top_iff.mp (hb ⟨k, hkS, rfl⟩)
        exact False.elim (hle.elim hmn (not_le_of_gt hnk))
    · obtain ⟨k, hkS, hrk⟩ := exists_gt_of_not_bddAbove_pnat hS r
      have hle := coe_le_coe_iff.mp (hb ⟨k, hkS, rfl⟩)
      exact False.elim (not_le_of_gt hrk hle.2)

end JohnstoneDcpo

/-- Johnstone's poset `Papers.arxiv_2001_07397.Order.JohnstoneDcpo` is a directed-complete partial
order (dcpo). -/
scoped instance instIsDirectedCompleteJohnstoneDcpo : IsDirectedComplete JohnstoneDcpo where
  exists_isLUB D hne hdir := by
    classical
    by_cases htop : ∃ m : ℕ+, (⟨m, ⊤⟩ : JohnstoneDcpo) ∈ D
    · obtain ⟨m, hmD⟩ := htop
      refine ⟨⟨m, ⊤⟩, fun x hxD ↦ ?_, fun _ hb ↦ hb hmD⟩
      obtain ⟨z, _, hxz, hmz⟩ := hdir x hxD ⟨m, ⊤⟩ hmD
      rwa [JohnstoneDcpo.top_le_iff_eq.mp hmz] at hxz
    · push Not at htop
      obtain ⟨x₀, hx₀D⟩ := hne
      let m : ℕ+ := x₀.fst
      have hcol : ∀ x ∈ D, ∃ k : ℕ+, x = ⟨m, (k : WithTop ℕ+)⟩ := by
        intro x hxD
        obtain ⟨z, hzD, hx₀z, hxz⟩ := hdir x₀ hx₀D x hxD
        have hz_ne : z.snd ≠ ⊤ := by
          rcases z with ⟨zf, zs⟩
          intro hz_top
          exact htop zf (hz_top ▸ hzD)
        have hzm : x₀.fst = z.fst :=
          (JohnstoneDcpo.le_iff.mp hx₀z).resolve_right (fun h ↦ hz_ne h.1) |>.1
        have hzx : x.fst = z.fst :=
          (JohnstoneDcpo.le_iff.mp hxz).resolve_right (fun h ↦ hz_ne h.1) |>.1
        have hx_ne : x.snd ≠ ⊤ := by
          rcases x with ⟨xf, xs⟩
          intro hx_top
          exact htop xf (hx_top ▸ hxD)
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hx_ne
        exact ⟨k, JohnstoneDcpo.ext (hzx.trans hzm.symm) hk.symm⟩
      let S : Set ℕ+ := {k : ℕ+ | (⟨m, (k : WithTop ℕ+)⟩ : JohnstoneDcpo) ∈ D}
      have hDeq : D = (fun k : ℕ+ ↦ (⟨m, (k : WithTop ℕ+)⟩ : JohnstoneDcpo)) '' S := by
        ext x
        refine ⟨fun hxD ↦ ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := hcol x hxD
          exact ⟨k, hxD, rfl⟩
        · rintro ⟨k, hkS, rfl⟩
          exact hkS
      by_cases hbdd : BddAbove S
      · obtain ⟨k₀, hk₀x₀⟩ := hcol x₀ hx₀D
        have hSne : S.Nonempty := ⟨k₀, by change ⟨m, (k₀ : WithTop ℕ+)⟩ ∈ D; rwa [← hk₀x₀]⟩
        obtain ⟨B, hBmem, hBS⟩ := exists_max_of_bddAbove_pnat hSne hbdd
        refine ⟨⟨m, (B : WithTop ℕ+)⟩, fun x hxD ↦ ?_, fun _ hb ↦ hb hBmem⟩
        obtain ⟨k, rfl⟩ := hcol x hxD
        exact JohnstoneDcpo.coe_le_coe_iff.mpr ⟨rfl, hBS hxD⟩
      · rw [hDeq]
        exact ⟨⟨m, ⊤⟩, JohnstoneDcpo.isLUB_coe_image hbdd⟩

/-! ### The Modified Johnstone Poset $P = \mathbb{J} \sqcup \mathbb{N}^+$ -/

/-- The modified Johnstone poset $P = \mathbb{J} \sqcup \mathbb{N}^+$ obtained by adjoining an
ascending chain `ofNat : ℕ+ → ModifiedJohnstonePoset` below the top row of `JohnstoneDcpo`. -/
inductive ModifiedJohnstonePoset
  /-- Inclusion of an element of Johnstone's dcpo $\mathbb{J}$. -/
  | ofJ (x : JohnstoneDcpo)
  /-- Inclusion of a positive natural number from the adjoined chain $\mathbb{N}^+$. -/
  | ofNat (n : ℕ+)
  deriving DecidableEq

/-- Canonical point `ofNat 1` inhabiting `ModifiedJohnstonePoset`. -/
scoped instance instInhabitedModifiedJohnstonePoset : Inhabited ModifiedJohnstonePoset :=
  ⟨.ofNat 1⟩

/-- `ModifiedJohnstonePoset` has at least two distinct elements. -/
scoped instance instNontrivialModifiedJohnstonePoset : Nontrivial ModifiedJohnstonePoset :=
  ⟨⟨.ofNat 1, .ofJ ⟨1, ⊤⟩, fun h ↦ ModifiedJohnstonePoset.noConfusion h⟩⟩

/-- Binary relation on `ModifiedJohnstonePoset` agreeing with `≤` within `ofNat` and within
`ofJ`, while relating `ofNat m` to `ofJ y` only when `y = ⟨m, ⊤⟩` (omitting `m ≤ y.fst` and
consequently failing transitivity). -/
@[expose] def literalJohnstoneRel : ModifiedJohnstonePoset → ModifiedJohnstonePoset → Prop
  | .ofNat m, .ofNat n => m ≤ n
  | .ofJ x, .ofJ y => x ≤ y
  | .ofNat m, .ofJ y => y = ⟨m, ⊤⟩
  | .ofJ _, .ofNat _ => False

/-- Explicit equation for `Order.literalJohnstoneRel` on `ofNat` pairs. -/
@[simp]
theorem literalJohnstoneRel_ofNat_ofNat {m n : ℕ+} :
    literalJohnstoneRel (.ofNat m) (.ofNat n) ↔ m ≤ n :=
  Iff.rfl

/-- Explicit equation for `Order.literalJohnstoneRel` on `ofJ` pairs. -/
@[simp]
theorem literalJohnstoneRel_ofJ_ofJ {x y : JohnstoneDcpo} :
    literalJohnstoneRel (.ofJ x) (.ofJ y) ↔ x ≤ y :=
  Iff.rfl

/-- Explicit equation for `Order.literalJohnstoneRel` from `ofNat` to `ofJ`. -/
@[simp]
theorem literalJohnstoneRel_ofNat_ofJ {m : ℕ+} {y : JohnstoneDcpo} :
    literalJohnstoneRel (.ofNat m) (.ofJ y) ↔ y = ⟨m, ⊤⟩ :=
  Iff.rfl

/-- Explicit equation for `Order.literalJohnstoneRel` from `ofJ` to `ofNat`. -/
@[simp]
theorem not_literalJohnstoneRel_ofJ_ofNat {x : JohnstoneDcpo} {n : ℕ+} :
    ¬ literalJohnstoneRel (.ofJ x) (.ofNat n) :=
  id

/-- `Order.literalJohnstoneRel` is not transitive on `Order.ModifiedJohnstonePoset`, witnessed by
`ofNat 1`, `ofNat 2`, and `ofJ ⟨2, ⊤⟩`. -/
theorem not_isTrans_literalJohnstoneRel :
    ¬ IsTrans ModifiedJohnstonePoset literalJohnstoneRel := by
  intro h
  have h12 : literalJohnstoneRel (.ofNat 1) (.ofNat 2) := by
    change (1 : ℕ+) ≤ 2
    decide
  have h2top : literalJohnstoneRel (.ofNat 2) (.ofJ ⟨2, ⊤⟩) := rfl
  have h1top : literalJohnstoneRel (.ofNat 1) (.ofJ ⟨2, ⊤⟩) :=
    h.trans (.ofNat 1) (.ofNat 2) (.ofJ ⟨2, ⊤⟩) h12 h2top
  have h21 : (2 : ℕ+) = 1 := congrArg JohnstoneDcpo.fst h1top
  exact absurd (congrArg PNat.val h21) (by decide)

/-- Partial order on `ModifiedJohnstonePoset` (the transitive closure of `literalJohnstoneRel`),
where `ofNat m ≤ ofJ y ↔ y.snd = ⊤ ∧ m ≤ y.fst`. -/
scoped instance instPartialOrderModifiedJohnstonePoset : PartialOrder ModifiedJohnstonePoset where
  le
    | .ofNat m, .ofNat n => m ≤ n
    | .ofJ x, .ofJ y => x ≤ y
    | .ofNat m, .ofJ y => y.snd = ⊤ ∧ m ≤ y.fst
    | .ofJ _, .ofNat _ => False
  le_refl
    | .ofNat _ => le_rfl
    | .ofJ _ => le_rfl
  le_trans
    | .ofNat _, .ofNat _, .ofNat _, hxy, hyz => hxy.trans hyz
    | .ofNat _, .ofNat _, .ofJ _, hxy, ⟨hz_top, hyz⟩ => ⟨hz_top, hxy.trans hyz⟩
    | .ofNat _, .ofJ _, .ofNat _, _, hyz => False.elim hyz
    | .ofNat _, .ofJ y, .ofJ z, ⟨hy_top, hmy⟩, hyz => by
      have hy_eq : y = ⟨y.fst, ⊤⟩ := JohnstoneDcpo.ext rfl hy_top
      have hz_eq : z = ⟨y.fst, ⊤⟩ := JohnstoneDcpo.top_le_iff_eq.mp (hy_eq ▸ hyz)
      exact ⟨hz_eq ▸ rfl, hz_eq ▸ hmy⟩
    | .ofJ _, .ofNat _, _, hxy, _ => False.elim hxy
    | .ofJ _, .ofJ _, .ofNat _, _, hyz => False.elim hyz
    | .ofJ _, .ofJ _, .ofJ _, hxy, hyz => hxy.trans hyz
  le_antisymm
    | .ofNat _, .ofNat _, hxy, hyx => congrArg ModifiedJohnstonePoset.ofNat (le_antisymm hxy hyx)
    | .ofNat _, .ofJ _, _, hyx => False.elim hyx
    | .ofJ _, .ofNat _, hxy, _ => False.elim hxy
    | .ofJ _, .ofJ _, hxy, hyx => congrArg ModifiedJohnstonePoset.ofJ (le_antisymm hxy hyx)

/-- Order comparison on the adjoined chain `ofNat` in `Order.ModifiedJohnstonePoset`. -/
@[simp, grind =]
theorem ofNat_le_ofNat_iff {m n : ℕ+} :
    ModifiedJohnstonePoset.ofNat m ≤ .ofNat n ↔ m ≤ n :=
  Iff.rfl

/-- Order comparison on `ofJ` elements in `Order.ModifiedJohnstonePoset`. -/
@[simp, grind =]
theorem ofJ_le_ofJ_iff {x y : JohnstoneDcpo} :
    ModifiedJohnstonePoset.ofJ x ≤ .ofJ y ↔ x ≤ y :=
  Iff.rfl

/-- Cross-component comparison `ofNat m ≤ ofJ y` in `Order.ModifiedJohnstonePoset`. -/
@[simp, grind =]
theorem ofNat_le_ofJ_iff {m : ℕ+} {y : JohnstoneDcpo} :
    ModifiedJohnstonePoset.ofNat m ≤ .ofJ y ↔ y.snd = ⊤ ∧ m ≤ y.fst :=
  Iff.rfl

/-- No element of $\mathbb{J}$ lies below any element of the adjoined chain $\mathbb{N}^+$ in
`Order.ModifiedJohnstonePoset`. -/
@[simp]
theorem not_ofJ_le_ofNat {x : JohnstoneDcpo} {n : ℕ+} :
    ¬ (ModifiedJohnstonePoset.ofJ x ≤ .ofNat n) :=
  id

/-- Every column top `ofJ ⟨m, ⊤⟩` is maximal in `Order.ModifiedJohnstonePoset`. -/
@[simp, grind =]
theorem ofJ_top_le_iff_eq {m : ℕ+} {z : ModifiedJohnstonePoset} :
    ModifiedJohnstonePoset.ofJ ⟨m, ⊤⟩ ≤ z ↔ z = .ofJ ⟨m, ⊤⟩ := by
  cases z with
  | ofJ y => simp
  | ofNat n => simp

/-! ### Scott Space $T_0$ Separation, Non-DCPO Property, and Non-$d$-Space Property -/

private def orderIsoSpecializationWithScott (P : Type*) [Preorder P] :
    P ≃o Specialization (Topology.WithScott P) where
  toEquiv := Topology.WithScott.toScott.trans Specialization.toEquiv
  map_rel_iff' {x y} := by
    change Topology.WithScott.toScott y ⤳ Topology.WithScott.toScott x ↔ x ≤ y
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, Set.mem_Iic]
    rfl

/-- The Scott space `Topology.WithScott Order.ModifiedJohnstonePoset` is $T_0$. -/
theorem t0Space_withScott_modifiedJohnstonePoset :
    T0Space (Topology.WithScott ModifiedJohnstonePoset) :=
  inferInstance

/-- `Order.ModifiedJohnstonePoset` is not directed-complete: the ascending chain
`Set.range ModifiedJohnstonePoset.ofNat` is nonempty and directed without an upper bound. -/
theorem not_isDirectedComplete_modifiedJohnstonePoset :
    ¬ IsDirectedComplete ModifiedJohnstonePoset := by
  intro hdc
  let D : Set ModifiedJohnstonePoset := Set.range ModifiedJohnstonePoset.ofNat
  have hne : D.Nonempty := ⟨.ofNat 1, 1, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨.ofNat (max m n), ⟨max m n, rfl⟩, le_max_left m n, le_max_right m n⟩
  obtain ⟨u, hu⟩ := (isDirectedComplete_iff.mp hdc) hne hdir
  cases u with
  | ofNat m =>
    have hle : (m : ℕ) + 1 ≤ (m : ℕ) := ofNat_le_ofNat_iff.mp (hu.1 ⟨(m : ℕ).succPNat, rfl⟩)
    exact Nat.not_succ_le_self (m : ℕ) hle
  | ofJ y =>
    have hle : (y.fst : ℕ) + 1 ≤ (y.fst : ℕ) :=
      (ofNat_le_ofJ_iff.mp (hu.1 ⟨(y.fst : ℕ).succPNat, rfl⟩)).2
    exact Nat.not_succ_le_self (y.fst : ℕ) hle

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not a $d$-space, because its
specialization poset is order-isomorphic to `Order.ModifiedJohnstonePoset` and hence not
directed-complete. -/
theorem not_isDSpace_withScott_modifiedJohnstonePoset :
    ¬ TopologicalSpace.IsDSpace (Topology.WithScott ModifiedJohnstonePoset) := by
  intro hD
  have hdc : IsDirectedComplete (Specialization (Topology.WithScott ModifiedJohnstonePoset)) :=
    (TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp hD).1
  exact not_isDirectedComplete_modifiedJohnstonePoset
    ((isDirectedComplete_iff_of_orderIso
      (orderIsoSpecializationWithScott ModifiedJohnstonePoset)).mpr hdc)

/-! ### Column Suprema and Directed Subset Dichotomy `(c1)` -/

/-- For any column `m : ℕ+` and any index set `S : Set ℕ+`, the finite-height column image
`{(m, k) | k ∈ S}` in `Order.ModifiedJohnstonePoset` is upward-directed. -/
theorem directedOn_ofJ_coe_image {m : ℕ+} {S : Set ℕ+} :
    DirectedOn (· ≤ ·)
      ((fun k : ℕ+ ↦ ModifiedJohnstonePoset.ofJ ⟨m, (k : WithTop ℕ+)⟩) '' S) := by
  rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩
  rcases le_total k₁ k₂ with hle | hle
  · exact ⟨.ofJ ⟨m, (k₂ : WithTop ℕ+)⟩, ⟨k₂, hk₂, rfl⟩,
      ofJ_le_ofJ_iff.mpr (JohnstoneDcpo.coe_le_coe_iff.mpr ⟨rfl, hle⟩), le_rfl⟩
  · exact ⟨.ofJ ⟨m, (k₁ : WithTop ℕ+)⟩, ⟨k₁, hk₁, rfl⟩, le_rfl,
      ofJ_le_ofJ_iff.mpr (JohnstoneDcpo.coe_le_coe_iff.mpr ⟨rfl, hle⟩)⟩

/-- For any column `m : ℕ+` and any subset `S : Set ℕ+` that is not bounded above, the column
image `{(m, k) | k ∈ S}` has `ofJ ⟨m, ⊤⟩` as its least upper bound in
`Order.ModifiedJohnstonePoset`. -/
theorem isLUB_ofJ_coe_image {m : ℕ+} {S : Set ℕ+} (hS : ¬ BddAbove S) :
    IsLUB ((fun k : ℕ+ ↦ ModifiedJohnstonePoset.ofJ ⟨m, (k : WithTop ℕ+)⟩) '' S)
      (.ofJ ⟨m, ⊤⟩) := by
  have hlubJ := JohnstoneDcpo.isLUB_coe_image (m := m) hS
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨k, hkS, rfl⟩
    exact ofJ_le_ofJ_iff.mpr (hlubJ.1 ⟨k, hkS, rfl⟩)
  · cases b with
    | ofJ y =>
      refine ofJ_le_ofJ_iff.mpr (hlubJ.2 ?_)
      rintro _ ⟨k, hkS, rfl⟩
      exact ofJ_le_ofJ_iff.mp (hb ⟨k, hkS, rfl⟩)
    | ofNat r =>
      obtain ⟨k, hkS, _⟩ := exists_gt_of_not_bddAbove_pnat hS r
      exact False.elim (not_ofJ_le_ofNat (hb ⟨k, hkS, rfl⟩))

/-- If a directed subset `D` of `Order.ModifiedJohnstonePoset` contains a maximal point
`ofJ ⟨n, ⊤⟩`, then `ofJ ⟨n, ⊤⟩` is the least upper bound of `D`. -/
theorem isLUB_ofJ_top_of_mem {D : Set ModifiedJohnstonePoset} {n : ℕ+}
    (hdir : DirectedOn (· ≤ ·) D) (hmem : ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ D) :
    IsLUB D (.ofJ ⟨n, ⊤⟩) := by
  refine ⟨fun x hxD ↦ ?_, fun _ hb ↦ hb hmem⟩
  obtain ⟨z, _, hxz, htopz⟩ := hdir x hxD (.ofJ ⟨n, ⊤⟩) hmem
  rwa [ofJ_top_le_iff_eq.mp htopz] at hxz

/-- For any upward-directed subset `D` of `Order.ModifiedJohnstonePoset` admitting a least upper
bound `u`, either `u ∈ D` or `D ⊆ Set.range ModifiedJohnstonePoset.ofJ`. -/
theorem isLUB_mem_or_subset_range_ofJ {D : Set ModifiedJohnstonePoset}
    {u : ModifiedJohnstonePoset} (hdir : DirectedOn (· ≤ ·) D) (hu : IsLUB D u) :
    u ∈ D ∨ D ⊆ Set.range ModifiedJohnstonePoset.ofJ := by
  classical
  by_cases hsubJ : D ⊆ Set.range ModifiedJohnstonePoset.ofJ
  · exact Or.inr hsubJ
  · left
    obtain ⟨x₀, hx₀D, hx₀notJ⟩ := Set.not_subset.mp hsubJ
    have hk₀_ex : ∃ k₀ : ℕ+, x₀ = .ofNat k₀ := by
      cases x₀ with
      | ofJ y => exact False.elim (hx₀notJ ⟨y, rfl⟩)
      | ofNat k₀ => exact ⟨k₀, rfl⟩
    obtain ⟨k₀, rfl⟩ := hk₀_ex
    by_cases hsubN : D ⊆ Set.range ModifiedJohnstonePoset.ofNat
    · cases u with
      | ofJ y =>
        have hubNat : ModifiedJohnstonePoset.ofNat y.fst ∈ upperBounds D := by
          intro d hdD
          obtain ⟨k, rfl⟩ := hsubN hdD
          exact ofNat_le_ofNat_iff.mpr (ofNat_le_ofJ_iff.mp (hu.1 hdD)).2
        exact False.elim (not_ofJ_le_ofNat (hu.2 hubNat))
      | ofNat m =>
        let S : Set ℕ+ := {k : ℕ+ | ModifiedJohnstonePoset.ofNat k ∈ D}
        have hSne : S.Nonempty := ⟨k₀, hx₀D⟩
        have hSbdd : BddAbove S := ⟨m, fun k hkS ↦ ofNat_le_ofNat_iff.mp (hu.1 hkS)⟩
        obtain ⟨B, hBS, hBub⟩ := exists_max_of_bddAbove_pnat hSne hSbdd
        have hubB : ModifiedJohnstonePoset.ofNat B ∈ upperBounds D := by
          intro d hdD
          obtain ⟨k, rfl⟩ := hsubN hdD
          exact ofNat_le_ofNat_iff.mpr (hBub hdD)
        have hmB : m = B :=
          le_antisymm (ofNat_le_ofNat_iff.mp (hu.2 hubB)) (ofNat_le_ofNat_iff.mp (hu.1 hBS))
        exact hmB ▸ hBS
    · obtain ⟨x₁, hx₁D, hx₁notN⟩ := Set.not_subset.mp hsubN
      have hy_ex : ∃ z : JohnstoneDcpo, x₁ = .ofJ z := by
        cases x₁ with
        | ofJ z => exact ⟨z, rfl⟩
        | ofNat n => exact False.elim (hx₁notN ⟨n, rfl⟩)
      obtain ⟨z, rfl⟩ := hy_ex
      obtain ⟨d, hdD, hk₀d, hzd⟩ := hdir (.ofNat k₀) hx₀D (.ofJ z) hx₁D
      cases d with
      | ofNat n => exact False.elim (not_ofJ_le_ofNat hzd)
      | ofJ w =>
        have hw_top : w.snd = ⊤ := (ofNat_le_ofJ_iff.mp hk₀d).1
        have hw_eq : w = ⟨w.fst, ⊤⟩ := JohnstoneDcpo.ext rfl hw_top
        have hmem_top : ModifiedJohnstonePoset.ofJ ⟨w.fst, ⊤⟩ ∈ D := hw_eq ▸ hdD
        have hlub_top := isLUB_ofJ_top_of_mem hdir hmem_top
        exact hu.unique hlub_top ▸ hmem_top

/-! ### Thresholds for Nonempty Scott-Open Subsets `(c2)` and `(c3)` -/

/-- Every nonempty upper set in `Order.ModifiedJohnstonePoset` contains some column top
`ofJ ⟨m, ⊤⟩`. -/
theorem exists_ofJ_top_mem_of_isUpperSet {U : Set ModifiedJohnstonePoset}
    (hU : IsUpperSet U) (hne : U.Nonempty) :
    ∃ m : ℕ+, ModifiedJohnstonePoset.ofJ ⟨m, ⊤⟩ ∈ U := by
  obtain ⟨x, hxU⟩ := hne
  cases x with
  | ofNat m =>
    exact ⟨m, hU (ofNat_le_ofJ_iff.mpr ⟨rfl, le_rfl⟩) hxU⟩
  | ofJ y =>
    have hle : y ≤ ⟨y.fst, ⊤⟩ := JohnstoneDcpo.le_iff.mpr (Or.inl ⟨rfl, le_top⟩)
    exact ⟨y.fst, hU (ofJ_le_ofJ_iff.mpr hle) hxU⟩

private lemma isUpperSet_and_dirSupInacc_of_isOpen_scott {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) :
    IsUpperSet U ∧ DirSupInacc U := by
  let tS : TopologicalSpace ModifiedJohnstonePoset :=
    Topology.scott ModifiedJohnstonePoset Set.univ
  have hIS : @Topology.IsScott ModifiedJohnstonePoset Set.univ _ tS := ⟨rfl⟩
  have h := (@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    ModifiedJohnstonePoset Set.univ _ tS U hIS).mp hU
  exact ⟨h.1, dirSupInaccOn_univ.mp h.2⟩

/-- Every nonempty Scott-open subset of `Order.ModifiedJohnstonePoset` contains some column top
`ofJ ⟨m, ⊤⟩`. -/
theorem exists_ofJ_top_mem_of_isOpen_scott {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (hne : U.Nonempty) :
    ∃ m : ℕ+, ModifiedJohnstonePoset.ofJ ⟨m, ⊤⟩ ∈ U :=
  exists_ofJ_top_mem_of_isUpperSet (isUpperSet_and_dirSupInacc_of_isOpen_scott hU).1 hne

/-- For any nonempty Scott-open subset `U` of `Order.ModifiedJohnstonePoset`, there exists a least
`k₀ : ℕ+` such that `ofJ ⟨n, ⊤⟩ ∈ U` for all `n ≥ k₀`. -/
theorem exists_min_forall_ge_ofJ_top_mem {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (hne : U.Nonempty) :
    ∃ k₀ : ℕ+, (∀ n : ℕ+, k₀ ≤ n → ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) ∧
      ∀ k : ℕ+, (∀ n : ℕ+, k ≤ n → ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) → k₀ ≤ k := by
  classical
  obtain ⟨hUup, hUinacc⟩ := isUpperSet_and_dirSupInacc_of_isOpen_scott hU
  let S : Set ℕ+ := {n : ℕ+ | ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∉ U}
  have hbdd : BddAbove S := by
    by_contra hnotBdd
    obtain ⟨m, hmU⟩ := exists_ofJ_top_mem_of_isUpperSet hUup hne
    obtain ⟨n₁, hn₁S, _⟩ := exists_gt_of_not_bddAbove_pnat hnotBdd 1
    let D : Set ModifiedJohnstonePoset :=
      (fun k : ℕ+ ↦ ModifiedJohnstonePoset.ofJ ⟨m, (k : WithTop ℕ+)⟩) '' S
    have hDne : D.Nonempty := ⟨.ofJ ⟨m, (n₁ : WithTop ℕ+)⟩, n₁, hn₁S, rfl⟩
    obtain ⟨_, ⟨n₀, hn₀S, rfl⟩, hmn₀U⟩ :=
      hUinacc hDne directedOn_ofJ_coe_image (isLUB_ofJ_coe_image hnotBdd) hmU
    have hle : ModifiedJohnstonePoset.ofJ ⟨m, (n₀ : WithTop ℕ+)⟩ ≤ .ofJ ⟨n₀, ⊤⟩ :=
      ofJ_le_ofJ_iff.mpr (JohnstoneDcpo.coe_le_top_iff.mpr (Or.inr le_rfl))
    exact hn₀S (hUup hle hmn₀U)
  obtain ⟨B, hBS⟩ := hbdd
  have hex : ∃ k : ℕ+, ∀ n : ℕ+, k ≤ n → ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U := by
    refine ⟨(B : ℕ).succPNat, fun n hn ↦ ?_⟩
    by_contra hnnotU
    have hnleB : n ≤ B := hBS hnnotU
    have hbad : (B : ℕ) + 1 ≤ (B : ℕ) := hn.trans hnleB
    exact Nat.not_succ_le_self (B : ℕ) hbad
  exact exists_min_pnat hex

/-- The minimal column index `n_U : ℕ+` above which every `ofJ ⟨n, ⊤⟩` belongs to a nonempty
Scott-open subset `U` of `ModifiedJohnstonePoset`. -/
@[expose] noncomputable def scottTopThreshold (U : Set ModifiedJohnstonePoset)
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (hne : U.Nonempty) : ℕ+ :=
  (exists_min_forall_ge_ofJ_top_mem hU hne).choose

/-- Explicit definition of `Order.scottTopThreshold`. -/
theorem scottTopThreshold_def (U : Set ModifiedJohnstonePoset)
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (hne : U.Nonempty) :
    scottTopThreshold U hU hne = (exists_min_forall_ge_ofJ_top_mem hU hne).choose :=
  rfl

/-- Every column top `ofJ ⟨n, ⊤⟩` with `n ≥ scottTopThreshold U hU hne` belongs to `U`. -/
theorem scottTopThreshold_spec {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (hne : U.Nonempty)
    {n : ℕ+} (hn : scottTopThreshold U hU hne ≤ n) :
    ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U :=
  (exists_min_forall_ge_ofJ_top_mem hU hne).choose_spec.1 n hn

/-- Minimality of `Order.scottTopThreshold`: if `ofJ ⟨n, ⊤⟩ ∈ U` for all `n ≥ k`, then
`scottTopThreshold U hU hne ≤ k`. -/
theorem scottTopThreshold_min {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (hne : U.Nonempty)
    {k : ℕ+} (hk : ∀ n : ℕ+, k ≤ n → ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) :
    scottTopThreshold U hU hne ≤ k :=
  (exists_min_forall_ge_ofJ_top_mem hU hne).choose_spec.2 k hk

/-- For any Scott-open subset `U` of `Order.ModifiedJohnstonePoset` and any `n : ℕ+` with
`ofJ ⟨n, ⊤⟩ ∈ U`, there exists a least `m₀ : ℕ+` such that `ofJ ⟨n, ↑m₀⟩ ∈ U`. -/
theorem exists_min_ofJ_coe_mem {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) {n : ℕ+}
    (hn : ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) :
    ∃ m₀ : ℕ+, ModifiedJohnstonePoset.ofJ ⟨n, (m₀ : WithTop ℕ+)⟩ ∈ U ∧
      ∀ m : ℕ+, ModifiedJohnstonePoset.ofJ ⟨n, (m : WithTop ℕ+)⟩ ∈ U → m₀ ≤ m := by
  obtain ⟨_, hUinacc⟩ := isUpperSet_and_dirSupInacc_of_isOpen_scott hU
  let D : Set ModifiedJohnstonePoset :=
    (fun m : ℕ+ ↦ ModifiedJohnstonePoset.ofJ ⟨n, (m : WithTop ℕ+)⟩) '' (Set.univ : Set ℕ+)
  have hDne : D.Nonempty := ⟨.ofJ ⟨n, ((1 : ℕ+) : WithTop ℕ+)⟩, 1, Set.mem_univ 1, rfl⟩
  obtain ⟨_, ⟨m₁, _, rfl⟩, hm₁U⟩ :=
    hUinacc hDne directedOn_ofJ_coe_image (isLUB_ofJ_coe_image not_bddAbove_univ_pnat) hn
  exact exists_min_pnat ⟨m₁, hm₁U⟩

/-- The minimal finite height `φ_U(n) : ℕ+` in column `n` belonging to a Scott-open subset `U` of
`ModifiedJohnstonePoset` containing `ofJ ⟨n, ⊤⟩`. -/
@[expose] noncomputable def scottColThreshold (U : Set ModifiedJohnstonePoset)
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (n : ℕ+)
    (hn : ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) : ℕ+ :=
  (exists_min_ofJ_coe_mem hU hn).choose

/-- Explicit definition of `Order.scottColThreshold`. -/
theorem scottColThreshold_def (U : Set ModifiedJohnstonePoset)
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) (n : ℕ+)
    (hn : ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) :
    scottColThreshold U hU n hn = (exists_min_ofJ_coe_mem hU hn).choose :=
  rfl

/-- The finite-height point `ofJ ⟨n, ↑(scottColThreshold U hU n hn)⟩` belongs to `U`. -/
theorem scottColThreshold_spec {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) {n : ℕ+}
    (hn : ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) :
    ModifiedJohnstonePoset.ofJ ⟨n, (scottColThreshold U hU n hn : WithTop ℕ+)⟩ ∈ U :=
  (exists_min_ofJ_coe_mem hU hn).choose_spec.1

/-- Minimality of `Order.scottColThreshold`: if `ofJ ⟨n, ↑m⟩ ∈ U`, then
`scottColThreshold U hU n hn ≤ m`. -/
theorem scottColThreshold_min {U : Set ModifiedJohnstonePoset}
    (hU : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U) {n : ℕ+}
    (hn : ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U) {m : ℕ+}
    (hm : ModifiedJohnstonePoset.ofJ ⟨n, (m : WithTop ℕ+)⟩ ∈ U) :
    scottColThreshold U hU n hn ≤ m :=
  (exists_min_ofJ_coe_mem hU hn).choose_spec.2 m hm

/-! ### Scott-Closed Tail Downsets for `(c4)` -/

/-- The tail downset $\bigcup_{k \ge n} \downarrow (k, f(k))$ in `ModifiedJohnstonePoset`
associated to a height profile `f : ℕ+ → ℕ+` starting at column `n : ℕ+`. -/
@[expose] def tailDownSet (f : ℕ+ → ℕ+) (n : ℕ+) : Set ModifiedJohnstonePoset :=
  ⋃ k ≥ n, Set.Iic (.ofJ ⟨k, (f k : WithTop ℕ+)⟩)

/-- Explicit formula for `Order.tailDownSet`. -/
theorem tailDownSet_def (f : ℕ+ → ℕ+) (n : ℕ+) :
    tailDownSet f n = ⋃ k ≥ n, Set.Iic (.ofJ ⟨k, (f k : WithTop ℕ+)⟩) :=
  rfl

private lemma eq_ofJ_coe_of_le_ofJ_coe {x : ModifiedJohnstonePoset} {k b : ℕ+}
    (hx : x ≤ .ofJ ⟨k, (b : WithTop ℕ+)⟩) :
    ∃ r : ℕ+, r ≤ b ∧ x = .ofJ ⟨k, (r : WithTop ℕ+)⟩ := by
  cases x with
  | ofNat m =>
    exact False.elim (WithTop.coe_ne_top (ofNat_le_ofJ_iff.mp hx).1)
  | ofJ y =>
    rcases y with ⟨m, r | r⟩
    · have heq := JohnstoneDcpo.top_le_iff_eq.mp (ofJ_le_ofJ_iff.mp hx)
      exact False.elim (WithTop.coe_ne_top (congrArg JohnstoneDcpo.snd heq))
    · obtain ⟨rfl, hrb⟩ := JohnstoneDcpo.coe_le_coe_iff.mp (ofJ_le_ofJ_iff.mp hx)
      exact ⟨r, hrb, rfl⟩

/-- `Order.tailDownSet f` is antitone in the starting column index `n`. -/
theorem tailDownSet_antitone (f : ℕ+ → ℕ+) : Antitone (tailDownSet f) := by
  intro n₁ n₂ hn x hx
  obtain ⟨k, hkn₂, hxk⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨k, hn.trans hkn₂, hxk⟩

/-- For every `f : ℕ+ → ℕ+` and `n : ℕ+`, the point `ofJ ⟨n, ↑(f n)⟩` belongs to
`Order.tailDownSet f n`. -/
theorem ofJ_coe_self_mem_tailDownSet (f : ℕ+ → ℕ+) (n : ℕ+) :
    ModifiedJohnstonePoset.ofJ ⟨n, (f n : WithTop ℕ+)⟩ ∈ tailDownSet f n :=
  Set.mem_iUnion₂.mpr ⟨n, le_rfl, Set.mem_Iic.mpr le_rfl⟩

/-- Every tail downset `Order.tailDownSet f n` is closed in the Scott topology on
`Order.ModifiedJohnstonePoset`. -/
theorem isClosed_tailDownSet (f : ℕ+ → ℕ+) (n : ℕ+) :
    IsClosed[Topology.scott ModifiedJohnstonePoset Set.univ] (tailDownSet f n) := by
  let tS : TopologicalSpace ModifiedJohnstonePoset :=
    Topology.scott ModifiedJohnstonePoset Set.univ
  have hIS : @Topology.IsScott ModifiedJohnstonePoset Set.univ _ tS := ⟨rfl⟩
  rw [@Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed
    ModifiedJohnstonePoset _ tS (tailDownSet f n) hIS]
  refine ⟨isLowerSet_iUnion₂ fun k _ ↦ IsLowerSet.Iic _, fun D hDsub hDne hDdir u hu ↦ ?_⟩
  obtain ⟨d₀, hd₀D⟩ := hDne
  obtain ⟨k₀, hk₀n, hd₀k₀⟩ := Set.mem_iUnion₂.mp (hDsub hd₀D)
  obtain ⟨r₀, _, rfl⟩ := eq_ofJ_coe_of_le_ofJ_coe hd₀k₀
  have hub : ModifiedJohnstonePoset.ofJ ⟨k₀, (f k₀ : WithTop ℕ+)⟩ ∈ upperBounds D := by
    intro d hdD
    obtain ⟨z, hzD, hd₀z, hdz⟩ := hDdir (.ofJ ⟨k₀, (r₀ : WithTop ℕ+)⟩) hd₀D d hdD
    obtain ⟨k₁, _, hzk₁⟩ := Set.mem_iUnion₂.mp (hDsub hzD)
    have hd₀k₁ : ModifiedJohnstonePoset.ofJ ⟨k₀, (r₀ : WithTop ℕ+)⟩ ≤
        .ofJ ⟨k₁, (f k₁ : WithTop ℕ+)⟩ := hd₀z.trans hzk₁
    obtain ⟨rfl, _⟩ := JohnstoneDcpo.coe_le_coe_iff.mp (ofJ_le_ofJ_iff.mp hd₀k₁)
    exact hdz.trans hzk₁
  exact Set.mem_iUnion₂.mpr ⟨k₀, hk₀n, hu.2 hub⟩

/-- The complement `(Order.tailDownSet f n)ᶜ` is Scott-open in `Order.ModifiedJohnstonePoset`. -/
theorem isOpen_compl_tailDownSet (f : ℕ+ → ℕ+) (n : ℕ+) :
    IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] (tailDownSet f n)ᶜ :=
  @IsClosed.isOpen_compl _ (Topology.scott ModifiedJohnstonePoset Set.univ) _
    (isClosed_tailDownSet f n)

/-- The intersection `⋂ n ≥ n₀, Order.tailDownSet f n` is empty for every height profile
`f : ℕ+ → ℕ+` and starting index `n₀ : ℕ+`. -/
theorem iInter_tailDownSet_eq_empty (f : ℕ+ → ℕ+) (n₀ : ℕ+) :
    (⋂ n ≥ n₀, tailDownSet f n) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨k₀, _, hxk₀⟩ := Set.mem_iUnion₂.mp (hx n₀ le_rfl)
  obtain ⟨r₀, _, rfl⟩ := eq_ofJ_coe_of_le_ofJ_coe hxk₀
  let n₁ : ℕ+ := max n₀ (k₀ : ℕ).succPNat
  obtain ⟨k₁, hk₁n₁, hxk₁⟩ := Set.mem_iUnion₂.mp (hx n₁ (le_max_left _ _))
  obtain ⟨rfl, _⟩ := JohnstoneDcpo.coe_le_coe_iff.mp (ofJ_le_ofJ_iff.mp hxk₁)
  have hbad : (k₀ : ℕ) + 1 ≤ (k₀ : ℕ) :=
    (le_max_right n₀ (k₀ : ℕ).succPNat).trans hk₁n₁
  exact Nat.not_succ_le_self (k₀ : ℕ) hbad

/-- The complements `(Order.tailDownSet f n)ᶜ` for `n ≥ n₀` cover all of
`Order.ModifiedJohnstonePoset`. -/
theorem iUnion_compl_tailDownSet_eq_univ (f : ℕ+ → ℕ+) (n₀ : ℕ+) :
    (⋃ n ≥ n₀, (tailDownSet f n)ᶜ) = Set.univ := by
  rw [← Set.compl_iInter₂, iInter_tailDownSet_eq_empty, Set.compl_empty]

end Order

end Papers.arxiv_2001_07397
