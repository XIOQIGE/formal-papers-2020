module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01089.TreewidthBounds
import Mathlib.Data.Finset.Card

/-!
# Sharp Treewidth Lower Bound and Concrete Witness (Section 3.2)

This module establishes the sharp `2 · tw(G_Π) + 1` lower bound matching the `2 · tw(G_Π) + 6`
upper bound of `Papers.arxiv_2001_01089.TreewidthBounds`, together with a concrete non-vacuity
witness on Example 4 (`ex2ELP`):

* `twLowerFamilyELP`, `twLowerFamilyELP_noDuplicateAtoms`, `twLowerFamilyELP_primalGraph_treewidth`,
  `twLowerFamilyELP_ruleGraph_treewidth_ge`, `bRedTreeDecompRule_treewidth_not_additive`: for every
  `k ≥ 1`, `twLowerFamilyELP k` satisfies `NoDuplicateAtoms` and `(primalGraph P).treewidth = k - 1`
  while `(ruleGraph (bRedTreeDecompRule ...)).treewidth ≥ 2 * k - 1 = 2 * tw(G_Π) + 1` for every
  rooted tree decomposition `R`, showing that the Section 3.2 informal prose remark (lines
  1142–1145) stating that treewidth is preserved "up to a constant additive factor" does not hold
  without the factor of `2`.
* `ex2ELP_treewidth_witness`: concrete non-vacuity witness on Example 4 (`K₂`, treewidth 1).

## Main definitions

* `Papers.arxiv_2001_01089.twLowerFamilyELP`
* `Papers.arxiv_2001_01089.ex2RootedTD`
* `Papers.arxiv_2001_01089.ex2Equiv`

## Main results

* `Papers.arxiv_2001_01089.twLowerFamilyELP_noDuplicateAtoms`
* `Papers.arxiv_2001_01089.twLowerFamilyELP_primalGraph_treewidth`
* `Papers.arxiv_2001_01089.twLowerFamilyELP_ruleGraph_treewidth_ge`
* `Papers.arxiv_2001_01089.bRedTreeDecompRule_treewidth_not_additive`
* `Papers.arxiv_2001_01089.ex2ELP_treewidth_witness`
-/

public section

namespace Papers.arxiv_2001_01089

/-! ### Sharp `2 · tw(G_Π) + 1` Lower Bound -/

section LowerBound

/-- Family of `NoDuplicateAtoms` ELPs on `Fin k` whose primal graph is `K_k` (treewidth `k - 1`)
and whose `B_red` rule graph contains a 1-subdivision of `K_{2k}` (treewidth `≥ 2k - 1`). -/
def twLowerFamilyELP (k : ℕ) : ELP (Fin k) where
  rules :=
    (List.finRange k).flatMap fun i ↦
      (List.finRange k).flatMap fun j ↦
        if i.val < j.val then
          [{ head := [i, j], body := [] },
           { head := [], body := [.lit (i, false), .lit (j, false)] },
           { head := [i], body := [.lit (j, false)] },
           { head := [j], body := [.lit (i, false)] }]
        else []

/-- Every program `twLowerFamilyELP k` satisfies the standing `NoDuplicateAtoms` condition. -/
theorem twLowerFamilyELP_noDuplicateAtoms (k : ℕ) : (twLowerFamilyELP k).NoDuplicateAtoms := by
  rw [ELP.noDuplicateAtoms_iff]
  intro r hr
  simp only [twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and] at hr
  rcases hr with ⟨i, j, hr⟩
  split_ifs at hr with hlt
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [ElpRule.noDuplicateAtoms_iff, hne, hne.symm]
  · simp at hr

/-- For all `k`, `primalGraph (twLowerFamilyELP k)` is `⊤` on `Fin k`, so its treewidth is
`k - 1`. -/
theorem twLowerFamilyELP_primalGraph_treewidth (k : ℕ) :
    (primalGraph (twLowerFamilyELP k)).treewidth = k - 1 := by
  have hTop : primalGraph (twLowerFamilyELP k) = ⊤ := by
    ext i j
    simp only [primalGraph_adj_iff, SimpleGraph.top_adj]
    constructor
    · exact And.left
    · intro hne
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨{ head := [i, j], body := [] }, ?_, by simp, by simp⟩
        simp only [twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, j, by simp [hlt]⟩
      · refine ⟨{ head := [j, i], body := [] }, ?_, by simp, by simp⟩
        simp only [twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨j, i, by simp [hgt]⟩
  rw [hTop, SimpleGraph.treewidth_top, Fintype.card_fin]

/-- Any finite graph containing a vertex set `S` whose distinct pairs are joined either directly
or by 2-paths through private midpoints outside `S` has treewidth at least `S.card - 1`. -/
private theorem treewidth_ge_of_subdivided_clique {V : Type*} [Finite V]
    {G : SimpleGraph V} (S : Finset V) (hSne : S.Nonempty)
    (hPair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      G.Adj u v ∨ ∃ w ∉ S, G.Adj u w ∧ G.Adj w v ∧
        ∀ u' ∈ S, ∀ v' ∈ S, u' ≠ v' → G.Adj u' w → G.Adj w v' →
          (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) :
    S.card - 1 ≤ G.treewidth := by
  classical
  obtain ⟨m, R, hR⟩ := SimpleGraph.treewidth_le_iff_exists_rooted.1 (le_refl G.treewidth)
  obtain ⟨u, huS, huMax⟩ := S.exists_max_image R.top hSne
  have hWit : ∀ v ∈ S.erase u, ∃ x ∈ R.bag (R.top u), x ≠ u ∧
      (x = v ∨ (x ∉ S ∧ G.Adj u x ∧ G.Adj x v ∧
        ∀ u' ∈ S, ∀ v' ∈ S, u' ≠ v' → G.Adj u' x → G.Adj x v' →
          (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u))) := by
    intro v hv
    obtain ⟨hvu, hvS⟩ := Finset.mem_erase.1 hv
    rcases hPair u huS v hvS hvu.symm with hadj | ⟨w, hwS, huw, hwv, hpriv⟩
    · exact ⟨v, R.mem_bag_top_of_adj hadj (huMax v hvS), hvu, Or.inl rfl⟩
    · by_cases htopW : R.top w ≤ R.top u
      · exact ⟨w, R.mem_bag_top_of_adj huw htopW, fun h ↦ hwS (h ▸ huS),
          Or.inr ⟨hwS, huw, hwv, hpriv⟩⟩
      · have htopLt : R.top u < R.top w := lt_of_not_ge htopW
        have huInW : u ∈ R.bag (R.top w) := R.mem_bag_top_of_adj huw.symm htopLt.le
        have hvInW : v ∈ R.bag (R.top w) :=
          R.mem_bag_top_of_adj hwv ((huMax v hvS).trans htopLt.le)
        have hdu : R.IsDescendant (R.top w) (R.top u) := R.isDescendant_top huInW
        have hdv : R.IsDescendant (R.top w) (R.top v) := R.isDescendant_top hvInW
        have huv : R.IsDescendant (R.top u) (R.top v) := by
          rcases hdu.total hdv with h1 | h2
          · exact h1
          · exact (le_antisymm (huMax v hvS) h2.le) ▸ R.isDescendant_refl _
        exact ⟨v, R.mem_bag_of_isDescendant hvInW hdu huv, hvu, Or.inl rfl⟩
  let f : V → V := fun v ↦ if h : v ∈ S.erase u then (hWit v h).choose else u
  have hfSub : (S.erase u).image f ⊆ (R.bag (R.top u)).erase u := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    simp only [f, hv, ↓reduceDIte]
    exact Finset.mem_erase.2 ⟨(hWit v hv).choose_spec.2.1, (hWit v hv).choose_spec.1⟩
  have hfInj : Set.InjOn f (S.erase u : Set V) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [f, hv₁, hv₂, ↓reduceDIte] at hEq
    have hs1 := (hWit v₁ hv₁).choose_spec.2.2
    have hs2 := (hWit v₂ hv₂).choose_spec.2.2
    rw [hEq] at hs1
    rcases hs1 with h1 | ⟨hwS, huw, _, hpriv1⟩
    · rcases hs2 with h2 | ⟨hwS2, _, _, _⟩
      · exact h1.symm.trans h2
      · exfalso; exact hwS2 (h1.symm ▸ (Finset.mem_erase.1 hv₁).2)
    · rcases hs2 with h2 | ⟨_, _, hwv2, _⟩
      · exfalso; exact hwS (h2.symm ▸ (Finset.mem_erase.1 hv₂).2)
      · rcases hpriv1 u huS v₂ (Finset.mem_erase.1 hv₂).2 (Finset.mem_erase.1 hv₂).1.symm
            huw hwv2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h.symm
        · exact ((Finset.mem_erase.1 hv₁).1 h.symm).elim
  have hCard1 : (S.erase u).card ≤ ((R.bag (R.top u)).erase u).card := by
    rw [← Finset.card_image_of_injOn hfInj]
    exact Finset.card_le_card hfSub
  have hCard2 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem huS
  have hCard3 : ((R.bag (R.top u)).erase u).card = (R.bag (R.top u)).card - 1 :=
    Finset.card_erase_of_mem (R.mem_bag_top u)
  have hCard4 := R.card_bag_le (R.top u)
  omega

/-- For every `k ≥ 1` and every rooted tree decomposition `R` of `primalGraph (twLowerFamilyELP k)`,
the tree-decomposition `B_red` rule has treewidth at least `2 * k - 1 = 2 * tw(G_Π) + 1`. -/
theorem twLowerFamilyELP_ruleGraph_treewidth_ge {k m : ℕ} (hk : 1 ≤ k) (ctx : RedCtx (Fin k))
    (R : (primalGraph (twLowerFamilyELP k)).RootedTreeDecomposition m) :
    2 * k - 1 ≤ (ruleGraph (bRedTreeDecompRule (Equiv.refl (Fin k)) ctx
      (twLowerFamilyELP k) R)).treewidth := by
  classical
  let P := twLowerFamilyELP k
  let rule := bRedTreeDecompRule (Equiv.refl (Fin k)) ctx P R
  have _ : Finite { v : TDVar (Fin k) m // v ∈ rule.vars } := ruleGraph_finite rule
  have hLeqMem : ∀ i : Fin k,
      ngLeqTD (.var (.inl (.y i))) (.var (.inl (.x i))) ∈ rule.atoms := by
    intro i
    obtain ⟨t, ht⟩ := R.exists_mem_bag i
    have hmemList : i ∈ (R.bag t).toList := Finset.mem_toList.2 ht
    rw [mem_bRedTreeDecompRule_atoms_iff]
    refine Or.inr (Or.inl ((mem_bSsTreeDecomp_iff R _).2 ⟨t, (mem_bSsNodeAtoms_iff t _ _ _).2 ?_⟩))
    exact Or.inl (mem_bSsBagChainAux_leq t 0 (bitTermTD false) hmemList)
  have hxMem : ∀ i : Fin k, (.inl (.x i) : TDVar (Fin k) m) ∈ rule.vars := fun i ↦
    (ngRule_mem_vars_iff rule _).2 ⟨_, hLeqMem i, by simp⟩
  have hyMem : ∀ i : Fin k, (.inl (.y i) : TDVar (Fin k) m) ∈ rule.vars := fun i ↦
    (ngRule_mem_vars_iff rule _).2 ⟨_, hLeqMem i, by simp⟩
  let xV : Fin k → { v : TDVar (Fin k) m // v ∈ rule.vars } := fun i ↦ ⟨.inl (.x i), hxMem i⟩
  let yV : Fin k → { v : TDVar (Fin k) m // v ∈ rule.vars } := fun i ↦ ⟨.inl (.y i), hyMem i⟩
  let S : Finset { v : TDVar (Fin k) m // v ∈ rule.vars } :=
    Finset.univ.image xV ∪ Finset.univ.image yV
  have hSCard : S.card = 2 * k := by
    have hDisj : Disjoint (Finset.univ.image xV) (Finset.univ.image yV) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv1
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.1 hv2
      cases hEq
    rw [Finset.card_union_of_disjoint hDisj,
      Finset.card_image_of_injective _ (fun a b h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ (fun a b h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hTwoRule : ∀ (r : ElpRule (Fin k)) (v₁ v₂ : RedVar (Fin k))
      (hv₁ : (.inl v₁ : TDVar (Fin k) m) ∈ rule.vars)
      (hv₂ : (.inl v₂ : TDVar (Fin k) m) ∈ rule.vars),
      ⟨.inl v₁, hv₁⟩ ∈ S → ⟨.inl v₂, hv₂⟩ ∈ S →
      r ∈ P.rules →
      (∀ idx, bSatAtoms idx RedVar.x RedVar.y (bitTerm true) r =
        [ngOr (bitTerm false) (.var v₁) (.var (.rAcc idx 1)),
         ngOr (.var (.rAcc idx 1)) (.var v₂) (bitTerm true)]) →
      ∃ w ∉ S, (ruleGraph rule).Adj ⟨.inl v₁, hv₁⟩ w ∧ (ruleGraph rule).Adj w ⟨.inl v₂, hv₂⟩ ∧
        ∀ u' ∈ S, ∀ v' ∈ S, u' ≠ v' → (ruleGraph rule).Adj u' w → (ruleGraph rule).Adj w v' →
          (u' = ⟨.inl v₁, hv₁⟩ ∧ v' = ⟨.inl v₂, hv₂⟩) ∨
          (u' = ⟨.inl v₂, hv₂⟩ ∧ v' = ⟨.inl v₁, hv₁⟩) := by
    intro r v₁ v₂ hv₁ hv₂ hu₁S hu₂S hr hsat
    obtain ⟨idx, hidxLt, hrEq⟩ := List.mem_iff_getElem.1 hr
    have hmemZip : (r, idx) ∈ P.rules.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hidxLt, hrEq]
    have ha1 : (ngOr (bitTerm false) (.var v₁) (.var (.rAcc idx 1))).mapVars
        (Sum.inl : RedVar (Fin k) → TDVar (Fin k) m) ∈ rule.atoms := by
      rw [mem_bRedTreeDecompRule_atoms_iff]
      exact Or.inr (Or.inr ⟨(r, idx), hmemZip, _, by simp [hsat idx], rfl⟩)
    have ha2 : (ngOr (.var (.rAcc idx 1)) (.var v₂) (bitTerm true)).mapVars
        (Sum.inl : RedVar (Fin k) → TDVar (Fin k) m) ∈ rule.atoms := by
      rw [mem_bRedTreeDecompRule_atoms_iff]
      exact Or.inr (Or.inr ⟨(r, idx), hmemZip, _, by simp [hsat idx], rfl⟩)
    have hwMem : (.inl (.rAcc idx 1) : TDVar (Fin k) m) ∈ rule.vars :=
      (ngRule_mem_vars_iff rule _).2 ⟨_, ha1, by simp⟩
    let w : { v : TDVar (Fin k) m // v ∈ rule.vars } := ⟨.inl (.rAcc idx 1), hwMem⟩
    have hwNotS : w ∉ S := by
      intro hwS
      simp only [S, Finset.mem_union, Finset.mem_image] at hwS
      rcases hwS with ⟨i, _, hEq⟩ | ⟨i, _, hEq⟩
      · have hval := congrArg Subtype.val hEq; cases hval
      · have hval := congrArg Subtype.val hEq; cases hval
    have hAdj1 : (ruleGraph rule).Adj ⟨.inl v₁, hv₁⟩ w :=
      (ruleGraph_adj_iff rule _ _).2
        ⟨fun h ↦ hwNotS (h ▸ hu₁S), _, ha1, by simp, by simp [w]⟩
    have hAdj2 : (ruleGraph rule).Adj w ⟨.inl v₂, hv₂⟩ :=
      (ruleGraph_adj_iff rule _ _).2
        ⟨fun h ↦ hwNotS (h.symm ▸ hu₂S), _, ha2, by simp [w], by simp⟩
    have hNb : ∀ z : { v : TDVar (Fin k) m // v ∈ rule.vars },
        (ruleGraph rule).Adj z w → z = ⟨.inl v₁, hv₁⟩ ∨ z = ⟨.inl v₂, hv₂⟩ := by
      intro z hadjz
      obtain ⟨hne, a, ha, hzVars, hwVars⟩ := (ruleGraph_adj_iff rule z w).1 hadjz
      rw [mem_bRedTreeDecompRule_atoms_iff] at ha
      rcases ha with ⟨a₀, ha₀, rfl⟩ | hss | ⟨⟨r', idx'⟩, hzip', a₀, ha₀, rfl⟩
      · obtain ⟨i, rfl⟩ := (mem_bValAtoms_iff (Equiv.refl (Fin k)) ctx a₀).1 ha₀
        simp [w] at hwVars
      · exfalso
        obtain ⟨t, ht⟩ := (mem_bSsTreeDecomp_iff R a).1 hss
        rcases (mem_bSsNodeAtoms_iff t _ _ a).1 ht with hbag | hchild
        · obtain ⟨_, _, hvars⟩ := bSsBagChainAux_mem_step t 0 (bitTermTD false) _ hbag
          rcases hvars _ hwVars with h | h | h | h
          · cases h
          · cases h
          · split_ifs at h; simp at h
          · cases h
        · obtain ⟨_, _, hvars⟩ := bSsChildChainAux_mem_step t (bSsNodeTarget t) 0 _ _ hchild
          rcases hvars _ hwVars with h | ⟨_, h⟩ | ⟨_, h⟩ | h
          · split_ifs at h
            obtain ⟨_, hEq⟩ := (mem_bSsBagOut_vars_iff t _ _).1 h
            cases hEq
          · cases h
          · cases h
          · obtain ⟨_, hEq⟩ := (mem_bSsNodeTarget_vars_iff t _).1 h
            cases hEq
      · simp only [NGAtom.vars_mapVars, List.mem_map] at hwVars hzVars
        obtain ⟨w₀, hw₀, hwEq⟩ := hwVars
        have hw₀Eq : w₀ = .rAcc idx 1 := Sum.inl.inj hwEq
        subst hw₀Eq
        rw [bSatAtoms_eq_chain] at ha₀
        rcases bSatChain_mem_step idx' r' 0 (bitTerm false) r'.disjuncts (fun _ h ↦ h) ha₀ with
          ⟨_, rfl⟩ | ⟨step, _, hvars⟩
        · simp at hw₀
        · have hidxEq : idx' = idx := by
            rcases hvars _ hw₀ with h | ⟨_, h⟩ | h | h | h | ⟨_, _, h | h⟩
            · split_ifs at h with hs0
              · simp at h
              · exact (RedVar.rAcc.inj h).1.symm
            · exact (RedVar.rAcc.inj h).1.symm
            · cases h
            · cases h
            · cases h
            · cases h
            · cases h
          subst hidxEq
          have hr'Eq : r' = r := by
            have h1 := List.mem_zipIdx_iff_getElem?.1 hzip'
            have h2 := List.mem_zipIdx_iff_getElem?.1 hmemZip
            exact Option.some.inj (h1.symm.trans h2)
          subst hr'Eq
          rw [← bSatAtoms_eq_chain, hsat idx'] at ha₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₀
          obtain ⟨z₀, hz₀, hzEq⟩ := hzVars
          rcases ha₀ with rfl | rfl
          · simp only [ngOr_vars, bitTerm_vars, NGTerm.vars_var, List.nil_append,
              List.mem_append, List.mem_singleton] at hz₀
            rcases hz₀ with rfl | rfl
            · exact Or.inl (Subtype.ext hzEq.symm)
            · exact (hne (Subtype.ext hzEq.symm)).elim
          · simp only [ngOr_vars, bitTerm_vars, NGTerm.vars_var, List.append_nil,
              List.mem_append, List.mem_singleton] at hz₀
            rcases hz₀ with rfl | rfl
            · exact (hne (Subtype.ext hzEq.symm)).elim
            · exact Or.inr (Subtype.ext hzEq.symm)
    refine ⟨w, hwNotS, hAdj1, hAdj2, fun u' _ v' _ huv huw hwv ↦ ?_⟩
    rcases hNb u' huw with rfl | rfl <;> rcases hNb v' hwv.symm with rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (huv rfl).elim
  have hBound := treewidth_ge_of_subdivided_clique (G := ruleGraph rule) S hSne (by
    intro u hu v hv huv
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hv with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hij : i ≠ j := fun h ↦ huv (h ▸ rfl)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · right
        have hr : ({ head := [], body := [.lit (i, false), .lit (j, false)] } : ElpRule (Fin k)) ∈
            P.rules := by
          simp only [P, twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨i, j, by simp [hlt]⟩
        exact hTwoRule _ (.x i) (.x j) (hxMem i) (hxMem j)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hr
          (fun idx ↦ by rw [bSatAtoms_eq_chain]; simp)
      · right
        have hr : ({ head := [], body := [.lit (j, false), .lit (i, false)] } : ElpRule (Fin k)) ∈
            P.rules := by
          simp only [P, twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨j, i, by simp [hgt]⟩
        obtain ⟨w, hwS, h1, h2, hpriv⟩ := hTwoRule _ (.x j) (.x i) (hxMem j) (hxMem i)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hr
          (fun idx ↦ by rw [bSatAtoms_eq_chain]; simp)
        exact ⟨w, hwS, h2.symm, h1.symm, fun u' hu' v' hv' hne h1' h2' ↦
          (hpriv u' hu' v' hv' hne h1' h2').symm⟩
    · by_cases hij : i = j
      · subst hij
        left
        exact (ruleGraph_adj_iff rule _ _).2
          ⟨huv, _, hLeqMem i, by simp [xV], by simp [yV]⟩
      · right
        have hr : ({ head := [j], body := [.lit (i, false)] } : ElpRule (Fin k)) ∈ P.rules := by
          simp only [P, twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact ⟨i, j, by simp [hlt]⟩
          · exact ⟨j, i, by simp [hgt]⟩
        obtain ⟨w, hwS, h1, h2, hpriv⟩ := hTwoRule _ (.y j) (.x i) (hyMem j) (hxMem i)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hr
          (fun idx ↦ by rw [bSatAtoms_eq_chain]; simp)
        exact ⟨w, hwS, h2.symm, h1.symm, fun u' hu' v' hv' hne h1' h2' ↦
          (hpriv u' hu' v' hv' hne h1' h2').symm⟩
    · by_cases hij : i = j
      · subst hij
        left
        exact (ruleGraph_adj_iff rule _ _).2
          ⟨huv, _, hLeqMem i, by simp [yV], by simp [xV]⟩
      · right
        have hr : ({ head := [i], body := [.lit (j, false)] } : ElpRule (Fin k)) ∈ P.rules := by
          simp only [P, twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact ⟨i, j, by simp [hlt]⟩
          · exact ⟨j, i, by simp [hgt]⟩
        exact hTwoRule _ (.y i) (.x j) (hyMem i) (hxMem j)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hr
          (fun idx ↦ by rw [bSatAtoms_eq_chain]; simp)
    · have hij : i ≠ j := fun h ↦ huv (h ▸ rfl)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · right
        have hr : ({ head := [i, j], body := [] } : ElpRule (Fin k)) ∈ P.rules := by
          simp only [P, twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨i, j, by simp [hlt]⟩
        exact hTwoRule _ (.y i) (.y j) (hyMem i) (hyMem j)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hr
          (fun idx ↦ by rw [bSatAtoms_eq_chain]; simp)
      · right
        have hr : ({ head := [j, i], body := [] } : ElpRule (Fin k)) ∈ P.rules := by
          simp only [P, twLowerFamilyELP, List.mem_flatMap, List.mem_finRange, true_and]
          exact ⟨j, i, by simp [hgt]⟩
        obtain ⟨w, hwS, h1, h2, hpriv⟩ := hTwoRule _ (.y j) (.y i) (hyMem j) (hyMem i)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hr
          (fun idx ↦ by rw [bSatAtoms_eq_chain]; simp)
        exact ⟨w, hwS, h2.symm, h1.symm, fun u' hu' v' hv' hne h1' h2' ↦
          (hpriv u' hu' v' hv' hne h1' h2').symm⟩)
  change 2 * k - 1 ≤ (ruleGraph rule).treewidth
  omega

/-- **Formalization Note Counterexample (Section 3.2, lines 1142–1145)**: no additive constant `C`
satisfies `tw(G_r) ≤ tw(G_Π) + C` across all `NoDuplicateAtoms` ELPs — for every `C`, taking
`k = C + 2` gives a `NoDuplicateAtoms` ELP `P = twLowerFamilyELP k` where every rooted tree
decomposition `R` yields `tw(G_r) > tw(G_Π) + C`. -/
theorem bRedTreeDecompRule_treewidth_not_additive (C : ℕ) :
    ∃ (k : ℕ) (P : ELP (Fin k)),
      P.NoDuplicateAtoms ∧
      ∀ (m : ℕ) (R : (primalGraph P).RootedTreeDecomposition m),
        (primalGraph P).treewidth + C <
          (ruleGraph (bRedTreeDecompRule (Equiv.refl (Fin k)) .check1 P R)).treewidth := by
  refine ⟨C + 2, twLowerFamilyELP (C + 2), twLowerFamilyELP_noDuplicateAtoms (C + 2), ?_⟩
  intro m R
  have h1 := twLowerFamilyELP_primalGraph_treewidth (C + 2)
  have h2 := twLowerFamilyELP_ruleGraph_treewidth_ge (k := C + 2) (by omega) .check1 R
  omega

end LowerBound

/-! ### Concrete Witness on Example 4 (`K₂`, Treewidth 1) -/

section Witness

/-- Single-bag rooted tree decomposition of `primalGraph ex2ELP` (`K₂`) with width `1`. -/
def ex2RootedTD : (primalGraph ex2ELP).RootedTreeDecomposition 0 where
  parent _ := 0
  parent_zero := rfl
  parent_lt i hi := (hi (Fin.ext (by omega))).elim
  bag _ := {.p, .q}
  exists_mem_bag v := ⟨0, by cases v <;> simp⟩
  exists_adj_mem_bag u v _ := ⟨0, by cases u <;> simp, by cases v <;> simp⟩
  top_unique _ i j _ _ _ _ := Fin.ext (by omega)

/-- Equivalence `Fin 2 ≃ Ex2Atom` enumerating `Ex2Atom = {p, q}`. -/
def ex2Equiv : Fin 2 ≃ Ex2Atom where
  toFun
    | ⟨0, _⟩ => .p
    | ⟨1, _⟩ => .q
  invFun
    | .p => ⟨0, by omega⟩
    | .q => ⟨1, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Non-vacuity witness for Section 3.2 on Example 4 (`ex2ELP`): `primalGraph ex2ELP` has an edge
between `p` and `q`, has treewidth `1`, `ex2RootedTD` attains width `1`, and the resulting
tree-decomposition `B_red` rule has arity `≤ 3` and treewidth `≤ 8`. -/
theorem ex2ELP_treewidth_witness :
    (primalGraph ex2ELP).Adj .p .q ∧
    (primalGraph ex2ELP).treewidth = 1 ∧
    ex2RootedTD.width = 1 ∧
    (bRedTreeDecompRule ex2Equiv .check1 ex2ELP ex2RootedTD).maxArity ≤ 3 ∧
    (ruleGraph (bRedTreeDecompRule ex2Equiv .check1 ex2ELP ex2RootedTD)).treewidth ≤ 8 := by
  have hadj : (primalGraph ex2ELP).Adj .p .q := by
    rw [primalGraph_adj_iff]
    refine ⟨by decide, ex2Rule1, by simp, ?_, ?_⟩
    · rw [ElpRule.mem_atoms_iff]; simp
    · rw [ElpRule.mem_atoms_iff]; simp
  have hTop : primalGraph ex2ELP = ⊤ := by
    ext a b
    cases a <;> cases b <;> simp [hadj, hadj.symm]
  have htw : (primalGraph ex2ELP).treewidth = 1 := by
    have _ : Fintype Ex2Atom := Fintype.ofEquiv (Fin 2) ex2Equiv
    rw [hTop, SimpleGraph.treewidth_top]
    have hcard : Fintype.card Ex2Atom = 2 := by
      rw [Fintype.card_congr ex2Equiv.symm, Fintype.card_fin]
    omega
  have hw : ex2RootedTD.width = 1 := by
    refine le_antisymm ?_ ?_
    · rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
      intro i; simp [ex2RootedTD]
    · have h1 : 1 + 1 ≤ (ex2RootedTD.bag 0).card := by simp [ex2RootedTD]
      have h2 := ex2RootedTD.card_bag_le 0
      omega
  have harity := bRedTreeDecompRule_maxArity ex2Equiv .check1 ex2ELP ex2RootedTD
  have htwRule := bRedTreeDecompRule_treewidth_le ex2Equiv .check1 ex2ELP ex2RootedTD
  rw [hw] at htwRule
  exact ⟨hadj, htw, hw, harity, htwRule⟩

end Witness

end Papers.arxiv_2001_01089
