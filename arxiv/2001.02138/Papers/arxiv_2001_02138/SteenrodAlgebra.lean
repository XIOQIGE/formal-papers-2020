module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Sum, "A note on the action of the
   primitive Milnor operations on the Dickson invariants", arXiv:2001.02138 (v5),
   https://arxiv.org/abs/2001.02138. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2001_02138.SteenrodCoproduct

/-!
# The Mod-$p$ Steenrod Algebra $\mathcal{A}(p)$ and Milnor Basis Operations

This module constructs the mod-$p$ Steenrod algebra $\mathcal{A}(p)$ for an arbitrary prime $p$ as
the graded $\mathbb{F}_p$-linear dual of Milnor's dual Hopf coalgebra $\mathcal{A}(p)_*$, proves
matrix coassociativity and counitality of Milnor's coproduct coefficients, and defines the
canonical Milnor basis operations $St^R$, Steenrod reduced power operations $P^k$ (Steenrod
squares $Sq^k$ at $p = 2$), primitive Steenrod–Milnor operations $St^{\Delta_i}$, and the Bockstein
operation $\beta$ (with $\beta^2 = 0$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2001_02138.milnorCoprodCoeff_coassoc`: matrix coassociativity of Milnor's
  coproduct structure constants.
* `Papers.arxiv_2001_02138.SteenrodAlgebra`, `Papers.arxiv_2001_02138.instRingSteenrodAlgebra`,
  `Papers.arxiv_2001_02138.instAlgebraSteenrodAlgebra`,
  `Papers.arxiv_2001_02138.milnorBasis`: associative unital $\mathbb{F}_p$-algebra structure on
  $\mathcal{A}(p)$ and its canonical $\mathbb{F}_p$-linear Milnor basis.
* `Papers.arxiv_2001_02138.stMilnor`, `Papers.arxiv_2001_02138.stMilnorList`,
  `Papers.arxiv_2001_02138.steenrodP`, `Papers.arxiv_2001_02138.steenrodSq`,
  `Papers.arxiv_2001_02138.stPrimitive`, `Papers.arxiv_2001_02138.bocksteinOp`,
  `Papers.arxiv_2001_02138.bocksteinOp_sq_eq_zero`: Milnor operations $St^R$, reduced powers
  $P^k$, Steenrod squares $Sq^k$, primitive operations $St^{\Delta_i}$, and Bockstein $\beta$ with
  $\beta^2 = 0$.

## Source correspondence

* `main.tex` (`arXiv:2001.02138v5`), Section 1 (lines 49–58):
  mod-$p$ Steenrod algebra $\mathcal{A}(p)$, Milnor basis operations $St^R$, Steenrod reduced power
  operations $P^k$ (with $P^k = Sq^k$ for $p = 2$), primitive operations $St^{\Delta_i}$, and the
  Bockstein generator at $p > 2$.
-/

@[expose] public section

namespace Papers.arxiv_2001_02138

/-! ### 3. Tensor-Square Basis Expansion and Matrix Coassociativity -/

private def embInlLex3 : (ℕ ⊕ₗ ℕ) ↪ (ℕ ⊕ₗ ℕ) ⊕ₗ ℕ :=
  ⟨fun s ↦ toLex (Sum.inl s : (ℕ ⊕ₗ ℕ) ⊕ ℕ), fun _ _ h ↦ Sum.inl.inj (ofLex.injective h)⟩

private def embInrLex3 : ℕ ↪ (ℕ ⊕ₗ ℕ) ⊕ₗ ℕ :=
  ⟨fun k ↦ toLex (Sum.inr k : (ℕ ⊕ₗ ℕ) ⊕ ℕ), fun _ _ h ↦ Sum.inr.inj (ofLex.injective h)⟩

private lemma strictMono_embInlLex3 : StrictMono embInlLex3 := fun _ _ h ↦
  Sum.Lex.inl_lt_inl_iff.mpr h

private lemma strictMono_embInrLex3 : StrictMono embInrLex3 := fun _ _ h ↦
  Sum.Lex.inr_lt_inr_iff.mpr h

private noncomputable def tripleFinset (E F G : Finset ℕ) : Finset ((ℕ ⊕ₗ ℕ) ⊕ₗ ℕ) :=
  (pairFinset E F).map embInlLex3 ∪ G.map embInrLex3

private noncomputable def tripleSeq (R S T : MilnorSeq) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+ →₀ ℕ :=
  Finsupp.sumElim (pairSeq R S) T

private noncomputable def tensor2EmbedLeft (p : ℕ) :
    DualSteenrodCoalg p →+* DualSteenrodTensor2 p :=
  ExtAlg.liftRingHom
    (MvPolynomial.rename (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom
    (fun k ↦ ExtAlg.gen _ (embInlLex k))
    (by intro k; exact ExtAlg.gen_mul_self _) (by intro k l; exact ExtAlg.gen_anticomm _ _)

private noncomputable def tensor2EmbedRight (p : ℕ) :
    DualSteenrodCoalg p →+* DualSteenrodTensor2 p :=
  ExtAlg.liftRingHom
    (MvPolynomial.rename (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+)).toRingHom
    (fun k ↦ ExtAlg.gen _ (embInrLex k))
    (by intro k; exact ExtAlg.gen_mul_self _) (by intro k l; exact ExtAlg.gen_anticomm _ _)

private lemma tensor2Embed_mul_dualBasisElem (p : ℕ) (I J : MilnorBasisIdx p) :
    tensor2EmbedLeft p (dualBasisElem p I) * tensor2EmbedRight p (dualBasisElem p J) =
      ExtAlg.single (pairFinset I.1.1 J.1.1) (MvPolynomial.monomial (pairSeq I.2 J.2) 1) := by
  unfold tensor2EmbedLeft tensor2EmbedRight
  rw [dualBasisElem_def, dualBasisElem_def, ExtAlg.liftRingHom_single, ExtAlg.liftRingHom_single,
    ExtAlg.prodSort_strictMono_gen strictMono_embInlLex,
    ExtAlg.prodSort_strictMono_gen strictMono_embInrLex]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_monomial]
  rw [ExtAlg.algebraMap_apply, ExtAlg.algebraMap_apply,
    ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
    ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
    Finset.empty_union, Finset.empty_union, mul_one, mul_one,
    ExtAlg.single_mul_of_lt]
  · refine congrArg₂ ExtAlg.single rfl ?_
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun r ↦ MvPolynomial.monomial r 1) (Finsupp.ext fun s ↦ ?_)
    rcases s with i | i
    · have h0 : (Finsupp.mapDomain (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) J.2) (Sum.inl i) = 0 :=
        Finsupp.mapDomain_of_notMem_range J.2 (Sum.inl i) (by rintro ⟨j, hj⟩; cases hj)
      simp [pairSeq_def, h0, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · have h0 : (Finsupp.mapDomain (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) I.2) (Sum.inr i) = 0 :=
        Finsupp.mapDomain_of_notMem_range I.2 (Sum.inr i) (by rintro ⟨j, hj⟩; cases hj)
      simp [pairSeq_def, h0, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
  · intro a ha b hb
    rcases Finset.mem_map.mp ha with ⟨k, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨l, _, rfl⟩
    exact Sum.Lex.sep k l

private noncomputable def splitLexFinsetLeft (EF : Finset (ℕ ⊕ₗ ℕ)) : Finset ℕ :=
  EF.filterMap (fun s ↦ match ofLex s with | Sum.inl k => some k | Sum.inr _ => none)
    (fun a b _ ha hb ↦ by
      rcases hx : ofLex a with k₁ | k₁
      · rcases hy : ofLex b with k₂ | k₂
        · rw [hx] at ha; rw [hy] at hb
          injection ha with ha'; injection hb with hb'
          exact ofLex.injective
            ((hx.trans (congrArg Sum.inl ha')).trans (hy.trans (congrArg Sum.inl hb')).symm)
        · rw [hy] at hb; cases hb
      · rw [hx] at ha; cases ha)

private noncomputable def splitLexFinsetRight (EF : Finset (ℕ ⊕ₗ ℕ)) : Finset ℕ :=
  EF.filterMap (fun s ↦ match ofLex s with | Sum.inl _ => none | Sum.inr k => some k)
    (fun a b _ ha hb ↦ by
      rcases hx : ofLex a with k₁ | k₁
      · rw [hx] at ha; cases ha
      · rcases hy : ofLex b with k₂ | k₂
        · rw [hy] at hb; cases hb
        · rw [hx] at ha; rw [hy] at hb
          injection ha with ha'; injection hb with hb'
          exact ofLex.injective
            ((hx.trans (congrArg Sum.inr ha')).trans (hy.trans (congrArg Sum.inr hb')).symm))

private lemma pairFinset_splitLexFinset (EF : Finset (ℕ ⊕ₗ ℕ)) :
    pairFinset (splitLexFinsetLeft EF) (splitLexFinsetRight EF) = EF := by
  ext s
  simp only [pairFinset_def, Finset.mem_union, Finset.mem_map, splitLexFinsetLeft,
    splitLexFinsetRight, Finset.mem_filterMap, embInlLex_apply, embInrLex_apply]
  cases hs : ofLex s with
  | inl k =>
    have hse : s = toLex (Sum.inl k : ℕ ⊕ ℕ) := ofLex.injective hs
    subst hse; constructor
    · rintro (⟨a₀, ⟨t, ht, hta⟩, hka⟩ | ⟨_, ⟨_, _, _⟩, hka⟩)
      · rcases hta' : ofLex t with b | b
        · rw [hta'] at hta; injection hta with hta''; rw [← hta''] at hka
          have hk : b = k := Sum.inl.inj (ofLex.injective hka); subst hk
          rwa [← ofLex.injective hta']
        · rw [hta'] at hta; cases hta
      · cases ofLex.injective hka
    · intro hmem; exact Or.inl ⟨k, ⟨_, hmem, rfl⟩, rfl⟩
  | inr k =>
    have hse : s = toLex (Sum.inr k : ℕ ⊕ ℕ) := ofLex.injective hs
    subst hse; constructor
    · rintro (⟨_, ⟨_, _, _⟩, hka⟩ | ⟨a₀, ⟨t, ht, hta⟩, hka⟩)
      · cases ofLex.injective hka
      · rcases hta' : ofLex t with b | b
        · rw [hta'] at hta; cases hta
        · rw [hta'] at hta; injection hta with hta''; rw [← hta''] at hka
          have hk : b = k := Sum.inr.inj (ofLex.injective hka); subst hk
          rwa [← ofLex.injective hta']
    · intro hmem; exact Or.inr ⟨k, ⟨_, hmem, rfl⟩, rfl⟩

private noncomputable def splitSeqLeft (RS : ℕ+ ⊕ ℕ+ →₀ ℕ) : MilnorSeq :=
  RS.comapDomain Sum.inl Sum.inl_injective.injOn

private noncomputable def splitSeqRight (RS : ℕ+ ⊕ ℕ+ →₀ ℕ) : MilnorSeq :=
  RS.comapDomain Sum.inr Sum.inr_injective.injOn

private lemma pairSeq_splitSeq (RS : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    pairSeq (splitSeqLeft RS) (splitSeqRight RS) = RS := by
  ext s; cases s <;> simp [pairSeq_def, splitSeqLeft, splitSeqRight]

private lemma mem_ext_support_p2_empty {K : MilnorBasisIdx 2} {EF : Finset (ℕ ⊕ₗ ℕ)}
    (hEF : EF ∈ (milnorCoprod 2 (dualBasisElem 2 K)).coeff.support) : EF = ∅ := by
  rw [dualBasisElem_def, K.1.2 rfl, milnorCoprod_single, ExtAlg.prodSort_empty, mul_one,
    ExtAlg.algebraMap_apply, ExtAlg.coeff_single] at hEF
  by_contra hne
  rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne' (Ne.symm hne)] at hEF; exact hEF rfl

private noncomputable def zmodMap (p : ℕ) {R α : Type*} [CommRing R] [Algebra (ZMod p) R]
    [LinearOrder α] (c : ZMod p) : ExtAlg R α :=
  algebraMap R (ExtAlg R α) (algebraMap (ZMod p) R c)

@[simp]
private lemma zmodMap_one (p : ℕ) {R α : Type*} [CommRing R] [Algebra (ZMod p) R]
    [LinearOrder α] : (zmodMap p 1 : ExtAlg R α) = 1 := by
  unfold zmodMap; simp

private lemma zmodMap_mul (p : ℕ) {R α : Type*} [CommRing R] [Algebra (ZMod p) R]
    [LinearOrder α] (c d : ZMod p) :
    (zmodMap p c : ExtAlg R α) * zmodMap p d = zmodMap p (c * d) := by
  unfold zmodMap; rw [← map_mul, ← map_mul]

private lemma zmodMap_comm (p : ℕ) {R α : Type*} [CommRing R] [Algebra (ZMod p) R]
    [LinearOrder α] (c : ZMod p) (x : ExtAlg R α) :
    zmodMap p c * x = x * zmodMap p c :=
  Algebra.commutes (algebraMap (ZMod p) R c) x

private lemma ringHom_zmodMap (p : ℕ) [Fact p.Prime] {R₁ R₂ α₁ α₂ : Type*}
    [CommRing R₁] [CommRing R₂] [Algebra (ZMod p) R₁] [Algebra (ZMod p) R₂]
    [LinearOrder α₁] [LinearOrder α₂]
    (g : ExtAlg R₁ α₁ →+* ExtAlg R₂ α₂) (c : ZMod p) :
    g (zmodMap p c) = zmodMap p c := by
  unfold zmodMap
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rcases p with _ | p
  · exact absurd hp_pos (Nat.lt_irrefl 0)
  · let c' : Fin (p + 1) := c
    have hval : ((c'.val : ℕ) : ZMod (p + 1)) = c' := Fin.cast_val_eq_self c'
    change g (algebraMap R₁ (ExtAlg R₁ α₁) (algebraMap (ZMod (p + 1)) R₁ c')) =
      algebraMap R₂ (ExtAlg R₂ α₂) (algebraMap (ZMod (p + 1)) R₂ c')
    rw [← hval, map_natCast, map_natCast, map_natCast, map_natCast, map_natCast]

private lemma milnorCoprod_dualBasisElem_expansion (p : ℕ) [Fact p.Prime]
    (K : MilnorBasisIdx p) :
    milnorCoprod p (dualBasisElem p K) =
      ∑ P ∈ milnorBasisFinsetLe p (milnorBasisDeg p K) ×ˢ
          milnorBasisFinsetLe p (milnorBasisDeg p K),
        zmodMap p (milnorCoprodCoeff p K P.1 P.2) *
          (tensor2EmbedLeft p (dualBasisElem p P.1) *
            tensor2EmbedRight p (dualBasisElem p P.2)) := by
  have hp : p.Prime := Fact.out
  ext EF RS
  rw [ExtAlg.coeff_sum, Finset.sum_apply', MvPolynomial.coeff_sum]
  have hterm : ∀ P : MilnorBasisIdx p × MilnorBasisIdx p,
      ((zmodMap p (milnorCoprodCoeff p K P.1 P.2) *
          (tensor2EmbedLeft p (dualBasisElem p P.1) *
            tensor2EmbedRight p (dualBasisElem p P.2))).coeff EF).coeff RS =
        if pairFinset P.1.1.1 P.2.1.1 = EF ∧ pairSeq P.1.2 P.2.2 = RS then
          milnorCoprodCoeff p K P.1 P.2 else 0 := fun P ↦ by
    unfold zmodMap
    rw [tensor2Embed_mul_dualBasisElem, ExtAlg.algebraMap_apply,
      ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
      Finset.empty_union, ExtAlg.coeff_single, MvPolynomial.algebraMap_eq]
    by_cases hEF : pairFinset P.1.1.1 P.2.1.1 = EF
    · subst hEF; rw [Finsupp.single_eq_same, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases hRS : pairSeq P.1.2 P.2.2 = RS
      · subst hRS; simp
      · rw [ite_eq_right hRS, mul_zero, ite_eq_right (fun h ↦ hRS h.2)]
    · rw [Finsupp.single_eq_of_ne' hEF,
        ite_eq_right (fun h ↦ hEF h.1)]
      exact DFunLike.congr_fun AddMonoidAlgebra.coeff_zero _
  simp_rw [hterm]
  by_cases hne : ((milnorCoprod p (dualBasisElem p K)).coeff EF).coeff RS ≠ 0
  · have hEF_mem : EF ∈ (milnorCoprod p (dualBasisElem p K)).coeff.support :=
      Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [h0])
    have hRS_mem : RS ∈ ((milnorCoprod p (dualBasisElem p K)).coeff EF).support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hE1 : p = 2 → splitLexFinsetLeft EF = ∅ := fun hp2 ↦ by
      subst hp2; rw [mem_ext_support_p2_empty hEF_mem]; simp [splitLexFinsetLeft]
    have hE2 : p = 2 → splitLexFinsetRight EF = ∅ := fun hp2 ↦ by
      subst hp2; rw [mem_ext_support_p2_empty hEF_mem]; simp [splitLexFinsetRight]
    let I₀ : MilnorBasisIdx p := (⟨splitLexFinsetLeft EF, hE1⟩, splitSeqLeft RS)
    let J₀ : MilnorBasisIdx p := (⟨splitLexFinsetRight EF, hE2⟩, splitSeqRight RS)
    have hEF_eq : pairFinset I₀.1.1 J₀.1.1 = EF := pairFinset_splitLexFinset EF
    have hRS_eq : pairSeq I₀.2 J₀.2 = RS := pairSeq_splitSeq RS
    have hdeg_sum : milnorBasisDeg p I₀ + milnorBasisDeg p J₀ = milnorBasisDeg p K := by
      rw [← tensor2Deg_pair, hEF_eq, hRS_eq]
      exact tensor2Homogeneous_dualBasisElem hp K EF hEF_mem RS hRS_mem
    have hmem_prod : (I₀, J₀) ∈ milnorBasisFinsetLe p (milnorBasisDeg p K) ×ˢ
        milnorBasisFinsetLe p (milnorBasisDeg p K) := by
      simp only [Finset.mem_product, mem_milnorBasisFinsetLe]; omega
    rw [Finset.sum_eq_single (I₀, J₀)]
    · rw [ite_eq_left ⟨hEF_eq, hRS_eq⟩, milnorCoprodCoeff_def, hEF_eq, hRS_eq]
    · intro P _ hPne; rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hPne
      have hext := pairFinset_inj (h1.trans hEF_eq.symm)
      have hseq := pairSeq_inj (h2.trans hRS_eq.symm)
      exact Prod.ext (Prod.ext (Subtype.ext hext.1) hseq.1) (Prod.ext (Subtype.ext hext.2) hseq.2)
    · exact fun hnot ↦ False.elim (hnot hmem_prod)
  · push Not at hne; rw [hne, eq_comm]; refine Finset.sum_eq_zero fun P _ ↦ ?_
    split_ifs with hcond
    · rcases hcond with ⟨h1, h2⟩; rw [milnorCoprodCoeff_def, h1, h2, hne]
    · rfl

private noncomputable def tensor3Embed1 (p : ℕ) : DualSteenrodCoalg p →+* DualSteenrodTensor3 p :=
  ExtAlg.liftRingHom
    (MvPolynomial.rename (Sum.inl ∘ Sum.inl : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)).toRingHom
    (fun k ↦ ExtAlg.gen _ (embInlLex3 (embInlLex k)))
    (by intro k; exact ExtAlg.gen_mul_self _) (by intro k l; exact ExtAlg.gen_anticomm _ _)

private noncomputable def tensor3Embed2 (p : ℕ) : DualSteenrodCoalg p →+* DualSteenrodTensor3 p :=
  ExtAlg.liftRingHom
    (MvPolynomial.rename (Sum.inl ∘ Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)).toRingHom
    (fun k ↦ ExtAlg.gen _ (embInlLex3 (embInrLex k)))
    (by intro k; exact ExtAlg.gen_mul_self _) (by intro k l; exact ExtAlg.gen_anticomm _ _)

private noncomputable def tensor3Embed3 (p : ℕ) : DualSteenrodCoalg p →+* DualSteenrodTensor3 p :=
  ExtAlg.liftRingHom
    (MvPolynomial.rename (Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)).toRingHom
    (fun k ↦ ExtAlg.gen _ (embInrLex3 k))
    (by intro k; exact ExtAlg.gen_mul_self _) (by intro k l; exact ExtAlg.gen_anticomm _ _)

private lemma tensor3Embed_mul_dualBasisElem (p : ℕ) (A B C : MilnorBasisIdx p) :
    tensor3Embed1 p (dualBasisElem p A) * tensor3Embed2 p (dualBasisElem p B) *
        tensor3Embed3 p (dualBasisElem p C) =
      ExtAlg.single (tripleFinset A.1.1 B.1.1 C.1.1)
        (MvPolynomial.monomial (tripleSeq A.2 B.2 C.2) 1) := by
  unfold tensor3Embed1 tensor3Embed2 tensor3Embed3
  have hmono1 : StrictMono (embInlLex.trans embInlLex3) :=
    strictMono_embInlLex3.comp strictMono_embInlLex
  have hmono2 : StrictMono (embInrLex.trans embInlLex3) :=
    strictMono_embInlLex3.comp strictMono_embInrLex
  rw [dualBasisElem_def, dualBasisElem_def, dualBasisElem_def,
    ExtAlg.liftRingHom_single, ExtAlg.liftRingHom_single, ExtAlg.liftRingHom_single,
    show (fun k ↦ ExtAlg.gen _ (embInlLex3 (embInlLex k))) =
      fun k ↦ ExtAlg.gen _ ((embInlLex.trans embInlLex3) k) from rfl,
    show (fun k ↦ ExtAlg.gen _ (embInlLex3 (embInrLex k))) =
      fun k ↦ ExtAlg.gen _ ((embInrLex.trans embInlLex3) k) from rfl,
    ExtAlg.prodSort_strictMono_gen hmono1, ExtAlg.prodSort_strictMono_gen hmono2,
    ExtAlg.prodSort_strictMono_gen strictMono_embInrLex3]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_monomial]
  rw [ExtAlg.algebraMap_apply, ExtAlg.algebraMap_apply, ExtAlg.algebraMap_apply,
    ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
    ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
    ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
    Finset.empty_union, Finset.empty_union, Finset.empty_union, mul_one, mul_one, mul_one,
    ExtAlg.single_mul_of_lt]
  · rw [ExtAlg.single_mul_of_lt]
    · refine congrArg₂ ExtAlg.single ?_ ?_
      · unfold tripleFinset; rw [pairFinset_def, Finset.map_union, Finset.map_map, Finset.map_map]
        rfl
      · rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
          mul_one]
        refine congrArg (fun r ↦ MvPolynomial.monomial r 1) (Finsupp.ext fun s ↦ ?_)
        rcases s with (i | i) | i
        · have h1 : (Finsupp.mapDomain (fun x : ℕ+ ↦ (Sum.inl (Sum.inr x) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+)) B.2)
              (Sum.inl (Sum.inl i)) = 0 :=
            Finsupp.mapDomain_of_notMem_range B.2 (Sum.inl (Sum.inl i))
              (by rintro ⟨j, hj⟩; cases hj)
          have h2 : (Finsupp.mapDomain (Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) C.2)
              (Sum.inl (Sum.inl i)) = 0 :=
            Finsupp.mapDomain_of_notMem_range C.2 (Sum.inl (Sum.inl i))
              (by rintro ⟨j, hj⟩; cases hj)
          have h3 : (Finsupp.mapDomain (fun x : ℕ+ ↦ (Sum.inl (Sum.inl x) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+)) A.2)
              (Sum.inl (Sum.inl i)) = A.2 i :=
            Finsupp.mapDomain_apply_of_injective (Sum.inl_injective.comp Sum.inl_injective) A.2 i
          simp [tripleSeq, pairSeq_def, h1, h2, h3]
        · have h1 : (Finsupp.mapDomain (fun x : ℕ+ ↦ (Sum.inl (Sum.inl x) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+)) A.2)
              (Sum.inl (Sum.inr i)) = 0 :=
            Finsupp.mapDomain_of_notMem_range A.2 (Sum.inl (Sum.inr i))
              (by rintro ⟨j, hj⟩; cases hj)
          have h2 : (Finsupp.mapDomain (Sum.inr : ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+) C.2)
              (Sum.inl (Sum.inr i)) = 0 :=
            Finsupp.mapDomain_of_notMem_range C.2 (Sum.inl (Sum.inr i))
              (by rintro ⟨j, hj⟩; cases hj)
          have h3 : (Finsupp.mapDomain (fun x : ℕ+ ↦ (Sum.inl (Sum.inr x) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+)) B.2)
              (Sum.inl (Sum.inr i)) = B.2 i :=
            Finsupp.mapDomain_apply_of_injective (Sum.inl_injective.comp Sum.inr_injective) B.2 i
          simp [tripleSeq, pairSeq_def, h1, h2, h3]
        · have h1 : (Finsupp.mapDomain (fun x : ℕ+ ↦ (Sum.inl (Sum.inl x) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+)) A.2)
              (Sum.inr i) = 0 :=
            Finsupp.mapDomain_of_notMem_range A.2 (Sum.inr i) (by rintro ⟨j, hj⟩; cases hj)
          have h2 : (Finsupp.mapDomain (fun x : ℕ+ ↦ (Sum.inl (Sum.inr x) : (ℕ+ ⊕ ℕ+) ⊕ ℕ+)) B.2)
              (Sum.inr i) = 0 :=
            Finsupp.mapDomain_of_notMem_range B.2 (Sum.inr i) (by rintro ⟨j, hj⟩; cases hj)
          simp [tripleSeq, pairSeq_def, h1, h2,
            Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
    · intro a ha b hb; rcases Finset.mem_map.mp hb with ⟨m, _, rfl⟩
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
        (rcases Finset.mem_map.mp ‹_› with ⟨k, _, rfl⟩; exact Sum.Lex.sep _ m)
  · intro a ha b hb
    rcases Finset.mem_map.mp ha with ⟨k, _, rfl⟩; rcases Finset.mem_map.mp hb with ⟨l, _, rfl⟩
    exact strictMono_embInlLex3 (Sum.Lex.sep k l)

private noncomputable def tensor3Embed12 (p : ℕ) :
    DualSteenrodTensor2 p →+* DualSteenrodTensor3 p :=
  ExtAlg.liftRingHom
    (MvPolynomial.rename (Sum.inl : ℕ+ ⊕ ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)).toRingHom
    (fun s ↦ ExtAlg.gen _ (embInlLex3 s))
    (by intro s; exact ExtAlg.gen_mul_self _) (by intro s t; exact ExtAlg.gen_anticomm _ _)

private noncomputable def tensor3Embed23 (p : ℕ) :
    DualSteenrodTensor2 p →+* DualSteenrodTensor3 p :=
  ExtAlg.liftRingHom
    (MvPolynomial.rename
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : ℕ+ ⊕ ℕ+ → (ℕ+ ⊕ ℕ+) ⊕ ℕ+)).toRingHom
    (fun s ↦ match ofLex s with
      | Sum.inl k => ExtAlg.gen _ (embInlLex3 (embInrLex k))
      | Sum.inr k => ExtAlg.gen _ (embInrLex3 k))
    (by intro s; cases ofLex s <;> exact ExtAlg.gen_mul_self _)
    (by intro s t; cases ofLex s <;> cases ofLex t <;> exact ExtAlg.gen_anticomm _ _)

private lemma milnorCoprodLeft_comp_embedLeft (p : ℕ) :
    (milnorCoprodLeft p).comp (tensor2EmbedLeft p) =
      (tensor3Embed12 p).comp (milnorCoprod p) := by
  refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, tensor2EmbedLeft, ExtAlg.liftRingHom_algebraMap,
      milnorCoprodLeft_algebraMap, milnorCoprod_algebraMap, tensor3Embed12,
      ExtAlg.liftRingHom_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1
    exact DFunLike.congr_fun
      (MvPolynomial.algHom_ext (R := ZMod p)
        (f := (polyCoprodLeft p).comp (MvPolynomial.rename Sum.inl))
        (g := (MvPolynomial.rename Sum.inl).comp (milnorCoprodPoly p)) fun _ ↦ by
        simp only [AlgHom.comp_apply, polyCoprodLeft_def, MvPolynomial.rename_X,
          MvPolynomial.aeval_X, Sum.elim_inl]) f
  · change milnorCoprodLeft p (tensor2EmbedLeft p (tauCoalg p k)) =
      tensor3Embed12 p (milnorCoprod p (tauCoalg p k))
    rw [tauCoalg_def, tensor2EmbedLeft, ExtAlg.liftRingHom_gen, milnorCoprodLeft_gen]
    change tauCoprodLeftGen p (toLex (Sum.inl k : ℕ ⊕ ℕ)) = _
    rw [tauCoprodLeftGen_inl, ← tauCoalg_def, milnorCoprod_tauCoalg, map_add, map_sum]
    have h1 : tensor3Embed12 p (ExtAlg.gen _ (toLex (Sum.inl k : ℕ ⊕ ℕ))) =
        ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inl k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by
      simp only [tensor3Embed12, ExtAlg.liftRingHom_gen]; rfl
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.smul_def, map_mul, map_pow, tensor3Embed12, ExtAlg.liftRingHom_algebraMap,
      ExtAlg.liftRingHom_gen, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]; rfl

private lemma milnorCoprodLeft_comp_embedRight (p : ℕ) :
    (milnorCoprodLeft p).comp (tensor2EmbedRight p) = tensor3Embed3 p := by
  refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
  · rw [RingHom.comp_apply, tensor2EmbedRight, ExtAlg.liftRingHom_algebraMap,
      milnorCoprodLeft_algebraMap, tensor3Embed3, ExtAlg.liftRingHom_algebraMap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1
    exact DFunLike.congr_fun
      (MvPolynomial.algHom_ext (R := ZMod p)
        (f := (polyCoprodLeft p).comp (MvPolynomial.rename Sum.inr))
        (g := MvPolynomial.rename Sum.inr) fun _ ↦ by
        simp only [AlgHom.comp_apply, polyCoprodLeft_def, MvPolynomial.rename_X,
          MvPolynomial.aeval_X, Sum.elim_inr]) f
  · simp only [RingHom.comp_apply, tensor2EmbedRight, tensor3Embed3, ExtAlg.liftRingHom_gen,
      milnorCoprodLeft_gen]; rfl

private lemma milnorCoprodRight_comp_embedLeft (p : ℕ) :
    (milnorCoprodRight p).comp (tensor2EmbedLeft p) = tensor3Embed1 p := by
  refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
  · rw [RingHom.comp_apply, tensor2EmbedLeft, ExtAlg.liftRingHom_algebraMap,
      milnorCoprodRight_algebraMap, tensor3Embed1, ExtAlg.liftRingHom_algebraMap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1
    exact DFunLike.congr_fun
      (MvPolynomial.algHom_ext (R := ZMod p)
        (f := (polyCoprodRight p).comp (MvPolynomial.rename Sum.inl))
        (g := MvPolynomial.rename (Sum.inl ∘ Sum.inl)) fun _ ↦ by
        simp only [AlgHom.comp_apply, polyCoprodRight_def, MvPolynomial.rename_X,
          MvPolynomial.aeval_X, Sum.elim_inl]; rfl) f
  · simp only [RingHom.comp_apply, tensor2EmbedLeft, tensor3Embed1, ExtAlg.liftRingHom_gen,
      milnorCoprodRight_gen]; rfl

private lemma milnorCoprodRight_comp_embedRight (p : ℕ) :
    (milnorCoprodRight p).comp (tensor2EmbedRight p) =
      (tensor3Embed23 p).comp (milnorCoprod p) := by
  refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, tensor2EmbedRight, ExtAlg.liftRingHom_algebraMap,
      milnorCoprodRight_algebraMap, milnorCoprod_algebraMap, tensor3Embed23,
      ExtAlg.liftRingHom_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1
    exact DFunLike.congr_fun
      (MvPolynomial.algHom_ext (R := ZMod p)
        (f := (polyCoprodRight p).comp (MvPolynomial.rename Sum.inr))
        (g := (MvPolynomial.rename (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).comp
          (milnorCoprodPoly p)) fun _ ↦ by
        simp only [AlgHom.comp_apply, polyCoprodRight_def, MvPolynomial.rename_X,
          MvPolynomial.aeval_X, Sum.elim_inr]) f
  · change milnorCoprodRight p (tensor2EmbedRight p (tauCoalg p k)) =
      tensor3Embed23 p (milnorCoprod p (tauCoalg p k))
    rw [tauCoalg_def, tensor2EmbedRight, ExtAlg.liftRingHom_gen, milnorCoprodRight_gen]
    change tauCoprodRightGen p (toLex (Sum.inr k : ℕ ⊕ ℕ)) = _
    rw [tauCoprodRightGen_inr, ← tauCoalg_def, milnorCoprod_tauCoalg, map_add, map_sum]
    have h1 : tensor3Embed23 p (ExtAlg.gen _ (toLex (Sum.inl k : ℕ ⊕ ℕ))) =
        ExtAlg.gen _ (toLex (Sum.inl (toLex (Sum.inr k : ℕ ⊕ ℕ)) : (ℕ ⊕ₗ ℕ) ⊕ ℕ)) := by
      simp only [tensor3Embed23, ExtAlg.liftRingHom_gen]; rfl
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.smul_def, map_mul, map_pow, tensor3Embed23, ExtAlg.liftRingHom_algebraMap,
      ExtAlg.liftRingHom_gen, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]; rfl

private lemma tensor3Embed12_comp_embedLeft (p : ℕ) :
    (tensor3Embed12 p).comp (tensor2EmbedLeft p) = tensor3Embed1 p :=
  ExtAlg.ringHom_ext (fun f ↦ by
      rw [RingHom.comp_apply, tensor2EmbedLeft, ExtAlg.liftRingHom_algebraMap,
        tensor3Embed12, ExtAlg.liftRingHom_algebraMap, tensor3Embed1,
        ExtAlg.liftRingHom_algebraMap]
      congr 1
      change MvPolynomial.rename _ (MvPolynomial.rename _ f) = MvPolynomial.rename _ f
      rw [MvPolynomial.rename_rename])
    (fun _ ↦ by
      simp only [RingHom.comp_apply, tensor2EmbedLeft, tensor3Embed12, tensor3Embed1,
        ExtAlg.liftRingHom_gen])

private lemma tensor3Embed12_comp_embedRight (p : ℕ) :
    (tensor3Embed12 p).comp (tensor2EmbedRight p) = tensor3Embed2 p :=
  ExtAlg.ringHom_ext (fun f ↦ by
      rw [RingHom.comp_apply, tensor2EmbedRight, ExtAlg.liftRingHom_algebraMap,
        tensor3Embed12, ExtAlg.liftRingHom_algebraMap, tensor3Embed2,
        ExtAlg.liftRingHom_algebraMap]
      congr 1
      change MvPolynomial.rename _ (MvPolynomial.rename _ f) = MvPolynomial.rename _ f
      rw [MvPolynomial.rename_rename])
    (fun _ ↦ by
      simp only [RingHom.comp_apply, tensor2EmbedRight, tensor3Embed12, tensor3Embed2,
        ExtAlg.liftRingHom_gen])

private lemma tensor3Embed23_comp_embedLeft (p : ℕ) :
    (tensor3Embed23 p).comp (tensor2EmbedLeft p) = tensor3Embed2 p :=
  ExtAlg.ringHom_ext (fun f ↦ by
      rw [RingHom.comp_apply, tensor2EmbedLeft, ExtAlg.liftRingHom_algebraMap,
        tensor3Embed23, ExtAlg.liftRingHom_algebraMap, tensor3Embed2,
        ExtAlg.liftRingHom_algebraMap]
      congr 1
      change MvPolynomial.rename _ (MvPolynomial.rename _ f) = MvPolynomial.rename _ f
      rw [MvPolynomial.rename_rename]; rfl)
    (fun _ ↦ by
      simp only [RingHom.comp_apply, tensor2EmbedLeft, tensor3Embed23, tensor3Embed2,
        ExtAlg.liftRingHom_gen]; rfl)

private lemma tensor3Embed23_comp_embedRight (p : ℕ) :
    (tensor3Embed23 p).comp (tensor2EmbedRight p) = tensor3Embed3 p :=
  ExtAlg.ringHom_ext (fun f ↦ by
      rw [RingHom.comp_apply, tensor2EmbedRight, ExtAlg.liftRingHom_algebraMap,
        tensor3Embed23, ExtAlg.liftRingHom_algebraMap, tensor3Embed3,
        ExtAlg.liftRingHom_algebraMap]
      congr 1
      change MvPolynomial.rename _ (MvPolynomial.rename _ f) = MvPolynomial.rename _ f
      rw [MvPolynomial.rename_rename]; rfl)
    (fun _ ↦ by
      simp only [RingHom.comp_apply, tensor2EmbedRight, tensor3Embed23, tensor3Embed3,
        ExtAlg.liftRingHom_gen]; rfl)

private lemma tripleFinset_inj {E₁ F₁ G₁ E₂ F₂ G₂ : Finset ℕ}
    (h : tripleFinset E₁ F₁ G₁ = tripleFinset E₂ F₂ G₂) :
    E₁ = E₂ ∧ F₁ = F₂ ∧ G₁ = G₂ := by
  have hEF : pairFinset E₁ F₁ = pairFinset E₂ F₂ := by
    ext s
    have hs := Finset.ext_iff.mp h (embInlLex3 s)
    simp only [tripleFinset, Finset.mem_union, Finset.mem_map] at hs
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rcases hs.mp (Or.inl ⟨s, h1, rfl⟩) with ⟨a, ha, hae⟩ | ⟨b, _, hbe⟩
      · exact (embInlLex3.injective hae) ▸ ha
      · cases ofLex.injective hbe
    · rcases hs.mpr (Or.inl ⟨s, h2, rfl⟩) with ⟨a, ha, hae⟩ | ⟨b, _, hbe⟩
      · exact (embInlLex3.injective hae) ▸ ha
      · cases ofLex.injective hbe
  have hG : G₁ = G₂ := by
    ext k
    have hk := Finset.ext_iff.mp h (embInrLex3 k)
    simp only [tripleFinset, Finset.mem_union, Finset.mem_map] at hk
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rcases hk.mp (Or.inr ⟨k, h1, rfl⟩) with ⟨a, _, hae⟩ | ⟨b, hb, hbe⟩
      · cases ofLex.injective hae
      · exact (embInrLex3.injective hbe) ▸ hb
    · rcases hk.mpr (Or.inr ⟨k, h2, rfl⟩) with ⟨a, _, hae⟩ | ⟨b, hb, hbe⟩
      · cases ofLex.injective hae
      · exact (embInrLex3.injective hbe) ▸ hb
  exact ⟨(pairFinset_inj hEF).1, (pairFinset_inj hEF).2, hG⟩

private lemma tripleSeq_inj {R₁ S₁ T₁ R₂ S₂ T₂ : MilnorSeq}
    (h : tripleSeq R₁ S₁ T₁ = tripleSeq R₂ S₂ T₂) :
    R₁ = R₂ ∧ S₁ = S₂ ∧ T₁ = T₂ := by
  have hRS : pairSeq R₁ S₁ = pairSeq R₂ S₂ := by
    ext s; exact DFunLike.congr_fun h (Sum.inl s)
  exact ⟨(pairSeq_inj hRS).1, (pairSeq_inj hRS).2, by ext i; exact DFunLike.congr_fun h (Sum.inr i)⟩

/-- **Matrix coassociativity of Milnor's coproduct coefficients**: for all basis indices
$K, A, B, C$,
$\sum_M c^K_{M, C} c^M_{A, B} = \sum_N c^K_{A, N} c^N_{B, C}$. -/
theorem milnorCoprodCoeff_coassoc (p : ℕ) [Fact p.Prime]
    (K A B C : MilnorBasisIdx p) :
    (∑ M ∈ milnorBasisFinsetLe p (milnorBasisDeg p K),
        milnorCoprodCoeff p K M C * milnorCoprodCoeff p M A B) =
      ∑ N ∈ milnorBasisFinsetLe p (milnorBasisDeg p K),
        milnorCoprodCoeff p K A N * milnorCoprodCoeff p N B C := by
  have hcoassoc := DFunLike.congr_fun (milnorCoprod_coassoc p) (dualBasisElem p K)
  simp only [RingHom.comp_apply] at hcoassoc
  let S := milnorBasisFinsetLe p (milnorBasisDeg p K)
  have hlhs_elem : milnorCoprodLeft p (milnorCoprod p (dualBasisElem p K)) =
      ∑ P ∈ S ×ˢ S, ∑ Q ∈ milnorBasisFinsetLe p (milnorBasisDeg p P.1) ×ˢ
          milnorBasisFinsetLe p (milnorBasisDeg p P.1),
        zmodMap p (milnorCoprodCoeff p K P.1 P.2 * milnorCoprodCoeff p P.1 Q.1 Q.2) *
          (tensor3Embed1 p (dualBasisElem p Q.1) * tensor3Embed2 p (dualBasisElem p Q.2) *
            tensor3Embed3 p (dualBasisElem p P.2)) := by
    rw [milnorCoprod_dualBasisElem_expansion p K, map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [map_mul, map_mul, ringHom_zmodMap,
      ← RingHom.comp_apply (milnorCoprodLeft p) (tensor2EmbedLeft p),
      ← RingHom.comp_apply (milnorCoprodLeft p) (tensor2EmbedRight p),
      DFunLike.congr_fun (milnorCoprodLeft_comp_embedLeft p) (dualBasisElem p P.1),
      DFunLike.congr_fun (milnorCoprodLeft_comp_embedRight p) (dualBasisElem p P.2)]
    simp only [RingHom.comp_apply, milnorCoprod_dualBasisElem_expansion p P.1, map_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [map_mul, map_mul, ringHom_zmodMap,
      ← RingHom.comp_apply (tensor3Embed12 p) (tensor2EmbedLeft p),
      ← RingHom.comp_apply (tensor3Embed12 p) (tensor2EmbedRight p),
      DFunLike.congr_fun (tensor3Embed12_comp_embedLeft p) _,
      DFunLike.congr_fun (tensor3Embed12_comp_embedRight p) _,
      ← mul_assoc (zmodMap p (milnorCoprodCoeff p K P.1 P.2)),
      ← mul_assoc (zmodMap p (milnorCoprodCoeff p K P.1 P.2)), zmodMap_mul]
    simp only [mul_assoc]
  have hrhs_elem : milnorCoprodRight p (milnorCoprod p (dualBasisElem p K)) =
      ∑ P ∈ S ×ˢ S, ∑ Q ∈ milnorBasisFinsetLe p (milnorBasisDeg p P.2) ×ˢ
          milnorBasisFinsetLe p (milnorBasisDeg p P.2),
        zmodMap p (milnorCoprodCoeff p K P.1 P.2 * milnorCoprodCoeff p P.2 Q.1 Q.2) *
          (tensor3Embed1 p (dualBasisElem p P.1) * tensor3Embed2 p (dualBasisElem p Q.1) *
            tensor3Embed3 p (dualBasisElem p Q.2)) := by
    rw [milnorCoprod_dualBasisElem_expansion p K, map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [map_mul, map_mul, ringHom_zmodMap,
      ← RingHom.comp_apply (milnorCoprodRight p) (tensor2EmbedLeft p),
      ← RingHom.comp_apply (milnorCoprodRight p) (tensor2EmbedRight p),
      DFunLike.congr_fun (milnorCoprodRight_comp_embedLeft p) (dualBasisElem p P.1),
      DFunLike.congr_fun (milnorCoprodRight_comp_embedRight p) (dualBasisElem p P.2)]
    simp only [RingHom.comp_apply, milnorCoprod_dualBasisElem_expansion p P.2, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [map_mul, map_mul, ringHom_zmodMap,
      ← RingHom.comp_apply (tensor3Embed23 p) (tensor2EmbedLeft p),
      ← RingHom.comp_apply (tensor3Embed23 p) (tensor2EmbedRight p),
      DFunLike.congr_fun (tensor3Embed23_comp_embedLeft p) _,
      DFunLike.congr_fun (tensor3Embed23_comp_embedRight p) _,
      ← mul_assoc (tensor3Embed1 p _), (zmodMap_comm p _ _).symm,
      ← mul_assoc (zmodMap p _), ← mul_assoc (zmodMap p _), zmodMap_mul]
    simp only [mul_assoc]
  have hcoeff_eq := congrArg
    (fun z : DualSteenrodTensor3 p ↦
      (z.coeff (tripleFinset A.1.1 B.1.1 C.1.1)).coeff (tripleSeq A.2 B.2 C.2))
    hcoassoc
  rw [hlhs_elem, hrhs_elem] at hcoeff_eq
  have hproj3 : ∀ (c : ZMod p) (X Y Z : MilnorBasisIdx p),
      ((zmodMap p c * (tensor3Embed1 p (dualBasisElem p X) * tensor3Embed2 p (dualBasisElem p Y) *
          tensor3Embed3 p (dualBasisElem p Z))).coeff
          (tripleFinset A.1.1 B.1.1 C.1.1)).coeff (tripleSeq A.2 B.2 C.2) =
        if X = A ∧ Y = B ∧ Z = C then c else 0 := fun c X Y Z ↦ by
    unfold zmodMap
    rw [tensor3Embed_mul_dualBasisElem, ExtAlg.algebraMap_apply,
      ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
      Finset.empty_union, ExtAlg.coeff_single, MvPolynomial.algebraMap_eq]
    by_cases hEFG : tripleFinset X.1.1 Y.1.1 Z.1.1 = tripleFinset A.1.1 B.1.1 C.1.1
    · rw [hEFG, Finsupp.single_eq_same, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hext := tripleFinset_inj hEFG
      by_cases hRST : tripleSeq X.2 Y.2 Z.2 = tripleSeq A.2 B.2 C.2
      · rw [ite_eq_left hRST, mul_one]
        have hseq := tripleSeq_inj hRST
        rw [ite_eq_left ⟨Prod.ext (Subtype.ext hext.1) hseq.1,
          Prod.ext (Subtype.ext hext.2.1) hseq.2.1,
          Prod.ext (Subtype.ext hext.2.2) hseq.2.2⟩]
      · rw [ite_eq_right hRST, mul_zero,
          ite_eq_right (fun h ↦ hRST (by rw [h.1, h.2.1, h.2.2]))]
    · rw [Finsupp.single_eq_of_ne' hEFG, ite_eq_right (fun h ↦ hEFG (by rw [h.1, h.2.1, h.2.2]))]
      exact DFunLike.congr_fun AddMonoidAlgebra.coeff_zero _
  simp only [ExtAlg.coeff_sum, Finset.sum_apply', MvPolynomial.coeff_sum, hproj3] at hcoeff_eq
  have hlhs_simp : (∑ P ∈ S ×ˢ S, ∑ Q ∈ milnorBasisFinsetLe p (milnorBasisDeg p P.1) ×ˢ
        milnorBasisFinsetLe p (milnorBasisDeg p P.1),
        if Q.1 = A ∧ Q.2 = B ∧ P.2 = C then
          milnorCoprodCoeff p K P.1 P.2 * milnorCoprodCoeff p P.1 Q.1 Q.2
        else 0) =
      ∑ M ∈ S, milnorCoprodCoeff p K M C * milnorCoprodCoeff p M A B := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hMdeg : milnorBasisDeg p M ≤ milnorBasisDeg p K := (mem_milnorBasisFinsetLe p _ M).mp hM
    by_cases hC : C ∈ S
    · rw [Finset.sum_eq_single C]
      · by_cases hAB : (A, B) ∈ milnorBasisFinsetLe p (milnorBasisDeg p M) ×ˢ
            milnorBasisFinsetLe p (milnorBasisDeg p M)
        · rw [Finset.sum_eq_single (A, B)]
          · simp
          · intro Q _ hne; rw [ite_eq_right]; rintro ⟨rfl, rfl, _⟩; exact hne rfl
          · exact fun hn ↦ False.elim (hn hAB)
        · rw [Finset.sum_eq_zero]
          · symm; refine mul_eq_zero_of_right _ (milnorCoprodCoeff_eq_zero_of_deg_ne p M A B ?_)
            intro hdeg; apply hAB
            simp only [Finset.mem_product, mem_milnorBasisFinsetLe]; omega
          · intro Q hQ; rw [ite_eq_right]; rintro ⟨rfl, rfl, _⟩; exact hAB hQ
      · intro C' _ hne; exact Finset.sum_eq_zero fun Q _ ↦ ite_eq_right fun h ↦ hne h.2.2
      · exact fun hn ↦ False.elim (hn hC)
    · rw [Finset.sum_eq_zero]
      · symm; refine mul_eq_zero_of_left (milnorCoprodCoeff_eq_zero_of_deg_ne p K M C ?_) _
        intro hdeg; apply hC; rw [mem_milnorBasisFinsetLe]; omega
      · intro C' hC'
        exact Finset.sum_eq_zero fun Q _ ↦
          ite_eq_right fun (h : Q.1 = A ∧ Q.2 = B ∧ C' = C) ↦ hC (h.2.2 ▸ hC')
  have hrhs_simp : (∑ P ∈ S ×ˢ S, ∑ Q ∈ milnorBasisFinsetLe p (milnorBasisDeg p P.2) ×ˢ
        milnorBasisFinsetLe p (milnorBasisDeg p P.2),
        if P.1 = A ∧ Q.1 = B ∧ Q.2 = C then
          milnorCoprodCoeff p K P.1 P.2 * milnorCoprodCoeff p P.2 Q.1 Q.2
        else 0) =
      ∑ N ∈ S, milnorCoprodCoeff p K A N * milnorCoprodCoeff p N B C := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have hNdeg : milnorBasisDeg p N ≤ milnorBasisDeg p K := (mem_milnorBasisFinsetLe p _ N).mp hN
    by_cases hA : A ∈ S
    · rw [Finset.sum_eq_single A]
      · by_cases hBC : (B, C) ∈ milnorBasisFinsetLe p (milnorBasisDeg p N) ×ˢ
            milnorBasisFinsetLe p (milnorBasisDeg p N)
        · rw [Finset.sum_eq_single (B, C)]
          · simp
          · intro Q _ hne; rw [ite_eq_right]; rintro ⟨_, rfl, rfl⟩; exact hne rfl
          · exact fun hn ↦ False.elim (hn hBC)
        · rw [Finset.sum_eq_zero]
          · symm; refine mul_eq_zero_of_right _ (milnorCoprodCoeff_eq_zero_of_deg_ne p N B C ?_)
            intro hdeg; apply hBC
            simp only [Finset.mem_product, mem_milnorBasisFinsetLe]; omega
          · intro Q hQ; rw [ite_eq_right]; rintro ⟨_, rfl, rfl⟩; exact hBC hQ
      · intro A' _ hne; exact Finset.sum_eq_zero fun Q _ ↦ ite_eq_right fun h ↦ hne h.1
      · exact fun hn ↦ False.elim (hn hA)
    · rw [Finset.sum_eq_zero]
      · symm; refine mul_eq_zero_of_left (milnorCoprodCoeff_eq_zero_of_deg_ne p K A N ?_) _
        intro hdeg; apply hA; rw [mem_milnorBasisFinsetLe]; omega
      · intro A' hA'
        exact Finset.sum_eq_zero fun Q _ ↦
          ite_eq_right fun (h : A' = A ∧ Q.1 = B ∧ Q.2 = C) ↦ hA (h.1 ▸ hA')
  rwa [hlhs_simp, hrhs_simp] at hcoeff_eq

private lemma coeff_scalar_mul_dualBasisElem (p : ℕ) (c : ZMod p) (X Y : MilnorBasisIdx p) :
    ((zmodMap p c * dualBasisElem p X).coeff Y.1.1).coeff Y.2 =
      if X = Y then c else 0 := by
  unfold zmodMap
  rw [dualBasisElem_def, ExtAlg.algebraMap_apply,
    ExtAlg.single_mul_of_lt (fun a ha _ _ ↦ (Finset.notMem_empty a ha).elim),
    Finset.empty_union, ExtAlg.coeff_single, MvPolynomial.algebraMap_eq]
  by_cases hE : X.1.1 = Y.1.1
  · rw [hE, Finsupp.single_eq_same, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases hR : X.2 = Y.2
    · rw [ite_eq_left hR, mul_one, ite_eq_left (Prod.ext (Subtype.ext hE) hR)]
    · rw [ite_eq_right hR, mul_zero,
        ite_eq_right (fun h ↦ hR (congrArg Prod.snd h))]
  · rw [Finsupp.single_eq_of_ne' hE,
      ite_eq_right (fun h ↦ hE (congrArg (fun x : MilnorBasisIdx p ↦ x.1.1) h))]
    exact DFunLike.congr_fun AddMonoidAlgebra.coeff_zero _

private lemma coeff_dualBasisElem (p : ℕ) (X Y : MilnorBasisIdx p) :
    ((dualBasisElem p X).coeff Y.1.1).coeff Y.2 = if X = Y then 1 else 0 := by
  have h := coeff_scalar_mul_dualBasisElem p 1 X Y
  rwa [zmodMap_one, one_mul] at h

private lemma milnorCoprodCoeff_unit_left (p : ℕ) [Fact p.Prime] (K J : MilnorBasisIdx p) :
    milnorCoprodCoeff p K (unitBasisIdx p) J = if K = J then 1 else 0 := by
  have hcounit := DFunLike.congr_fun (milnorCoprod_counit_left p) (dualBasisElem p K)
  rw [RingHom.comp_apply, RingHom.id_apply, milnorCoprod_dualBasisElem_expansion p K,
    map_sum] at hcounit
  have h1 : ∀ P : MilnorBasisIdx p × MilnorBasisIdx p,
      milnorCounitLeft p (zmodMap p (milnorCoprodCoeff p K P.1 P.2) *
          (tensor2EmbedLeft p (dualBasisElem p P.1) *
            tensor2EmbedRight p (dualBasisElem p P.2))) =
        if P.1 = unitBasisIdx p then
          zmodMap p (milnorCoprodCoeff p K P.1 P.2) * dualBasisElem p P.2
        else 0 := fun P ↦ by
    rw [map_mul, map_mul, ringHom_zmodMap]
    have hl : milnorCounitLeft p (tensor2EmbedLeft p (dualBasisElem p P.1)) =
        if P.1 = unitBasisIdx p then 1 else 0 := by
      unfold tensor2EmbedLeft
      rw [dualBasisElem_def, ExtAlg.liftRingHom_single,
        ExtAlg.prodSort_strictMono_gen strictMono_embInlLex,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, milnorCounitLeft_algebraMap]
      by_cases hE : P.1.1.1 = ∅
      · rw [hE, Finset.map_empty]
        change _ * milnorCounitLeft p 1 = _
        rw [map_one (milnorCounitLeft p), mul_one]
        by_cases hR : P.1.2 = 0
        · rw [ite_eq_left (Prod.ext (Subtype.ext hE) hR), hR, MvPolynomial.monomial_zero',
            map_one, map_one, map_one, map_one]
        · rw [ite_eq_right (fun h ↦ hR (congrArg Prod.snd h)), MvPolynomial.rename_monomial,
            MvPolynomial.aeval_monomial, map_one, one_mul]
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hR
          have hne0 : P.1.2 i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have hprod0 : ((Finsupp.mapDomain (Sum.inl : ℕ+ → ℕ+ ⊕ ℕ+) P.1.2).prod fun s n ↦
              (Sum.elim (0 : ℕ+ → MvPolynomial ℕ+ (ZMod p)) MvPolynomial.X s) ^ n) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (i := Sum.inl i) ?_ ?_
            · rw [Finsupp.mem_support_iff,
                Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; exact hne0
            · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Sum.elim_inl,
                Pi.zero_apply, zero_pow hne0]
          rw [hprod0, map_zero]
      · rw [ite_eq_right (fun h ↦ hE (congrArg (fun x : MilnorBasisIdx p ↦ x.1.1) h))]
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        obtain ⟨m, hm⟩ := Finset.exists_min_image P.1.1.1 id ⟨a, ha⟩
        have hsplit : ExtAlg.single (R := MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p))
            (P.1.1.1.map embInlLex) 1 =
            ExtAlg.gen _ (embInlLex m) *
              ExtAlg.single ((P.1.1.1.erase m).map embInlLex) 1 := by
          symm
          rw [ExtAlg.gen_def, ExtAlg.single_mul_of_lt (fun x hx y hy ↦ by
            rw [Finset.mem_singleton.mp hx]
            rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
            exact strictMono_embInlLex
              (lt_of_le_of_ne (hm.2 b (Finset.mem_of_mem_erase hb))
                (Finset.ne_of_mem_erase hb).symm))]
          rw [mul_one, Finset.singleton_union, ← Finset.map_insert, Finset.insert_erase hm.1]
        rw [hsplit, map_mul, show embInlLex m = toLex (Sum.inl m : ℕ ⊕ ℕ) from rfl,
          milnorCounitLeft_gen_inl, zero_mul, mul_zero]
    have hr : milnorCounitLeft p (tensor2EmbedRight p (dualBasisElem p P.2)) =
        dualBasisElem p P.2 := by
      have hcomp : (milnorCounitLeft p).comp (tensor2EmbedRight p) = RingHom.id _ := by
        refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
        · rw [RingHom.comp_apply, RingHom.id_apply, tensor2EmbedRight,
            ExtAlg.liftRingHom_algebraMap, milnorCounitLeft_algebraMap,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 1
          exact DFunLike.congr_fun
            (MvPolynomial.algHom_ext
              (f := (MvPolynomial.aeval (Sum.elim 0 MvPolynomial.X)).comp
                (MvPolynomial.rename Sum.inr))
              (g := AlgHom.id (ZMod p) (MvPolynomial ℕ+ (ZMod p))) fun i ↦ by simp) f
        · rw [RingHom.comp_apply, RingHom.id_apply, tensor2EmbedRight, ExtAlg.liftRingHom_gen]
          change milnorCounitLeft p (ExtAlg.gen _ (toLex (Sum.inr k : ℕ ⊕ ℕ))) = _
          rw [milnorCounitLeft_gen_inr, tauCoalg_def]
      exact DFunLike.congr_fun hcomp (dualBasisElem p P.2)
    rw [hl, hr]; split_ifs <;> simp
  simp_rw [h1] at hcounit
  have hproj := congrArg (fun z : DualSteenrodCoalg p ↦ (z.coeff J.1.1).coeff J.2) hcounit
  simp only [ExtAlg.coeff_sum, Finset.sum_apply', MvPolynomial.coeff_sum,
    coeff_dualBasisElem] at hproj
  have hterm : ∀ P : MilnorBasisIdx p × MilnorBasisIdx p,
      ((if P.1 = unitBasisIdx p then
          zmodMap p (milnorCoprodCoeff p K P.1 P.2) * dualBasisElem p P.2 else 0).coeff
          J.1.1).coeff J.2 =
        if P.1 = unitBasisIdx p ∧ P.2 = J then milnorCoprodCoeff p K P.1 P.2 else 0 := fun P ↦ by
    by_cases h1' : P.1 = unitBasisIdx p
    · rw [ite_eq_left h1', coeff_scalar_mul_dualBasisElem]
      by_cases h2' : P.2 = J <;> simp [h1', h2']
    · simp [h1']
  simp_rw [hterm] at hproj
  by_cases hmem : (unitBasisIdx p, J) ∈ milnorBasisFinsetLe p (milnorBasisDeg p K) ×ˢ
      milnorBasisFinsetLe p (milnorBasisDeg p K)
  · rw [Finset.sum_eq_single (unitBasisIdx p, J)] at hproj
    · simpa using hproj
    · intro P _ hne; rw [ite_eq_right]; rintro ⟨h1', h2'⟩; exact hne (Prod.ext h1' h2')
    · exact fun hn ↦ False.elim (hn hmem)
  · have hKJ : K ≠ J := fun h ↦ hmem (by subst h; simp)
    rw [ite_eq_right hKJ]
    refine milnorCoprodCoeff_eq_zero_of_deg_ne p K (unitBasisIdx p) J fun hdeg ↦ hmem ?_
    rw [milnorBasisDeg_unitBasisIdx, zero_add] at hdeg; simp [hdeg]

private lemma milnorCoprodCoeff_unit_right (p : ℕ) [Fact p.Prime] (K I : MilnorBasisIdx p) :
    milnorCoprodCoeff p K I (unitBasisIdx p) = if K = I then 1 else 0 := by
  have hcounit := DFunLike.congr_fun (milnorCoprod_counit_right p) (dualBasisElem p K)
  rw [RingHom.comp_apply, RingHom.id_apply, milnorCoprod_dualBasisElem_expansion p K,
    map_sum] at hcounit
  have h1 : ∀ P : MilnorBasisIdx p × MilnorBasisIdx p,
      milnorCounitRight p (zmodMap p (milnorCoprodCoeff p K P.1 P.2) *
          (tensor2EmbedLeft p (dualBasisElem p P.1) *
            tensor2EmbedRight p (dualBasisElem p P.2))) =
        if P.2 = unitBasisIdx p then
          zmodMap p (milnorCoprodCoeff p K P.1 P.2) * dualBasisElem p P.1
        else 0 := fun P ↦ by
    rw [map_mul, map_mul, ringHom_zmodMap]
    have hl : milnorCounitRight p (tensor2EmbedLeft p (dualBasisElem p P.1)) =
        dualBasisElem p P.1 := by
      have hcomp : (milnorCounitRight p).comp (tensor2EmbedLeft p) = RingHom.id _ := by
        refine ExtAlg.ringHom_ext (fun f ↦ ?_) (fun k ↦ ?_)
        · rw [RingHom.comp_apply, RingHom.id_apply, tensor2EmbedLeft,
            ExtAlg.liftRingHom_algebraMap, milnorCounitRight_algebraMap,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          congr 1
          exact DFunLike.congr_fun
            (MvPolynomial.algHom_ext
              (f := (MvPolynomial.aeval (Sum.elim MvPolynomial.X 0)).comp
                (MvPolynomial.rename Sum.inl))
              (g := AlgHom.id (ZMod p) (MvPolynomial ℕ+ (ZMod p))) fun i ↦ by simp) f
        · rw [RingHom.comp_apply, RingHom.id_apply, tensor2EmbedLeft, ExtAlg.liftRingHom_gen]
          change milnorCounitRight p (ExtAlg.gen _ (toLex (Sum.inl k : ℕ ⊕ ℕ))) = _
          rw [milnorCounitRight_gen_inl, tauCoalg_def]
      exact DFunLike.congr_fun hcomp (dualBasisElem p P.1)
    have hr : milnorCounitRight p (tensor2EmbedRight p (dualBasisElem p P.2)) =
        if P.2 = unitBasisIdx p then 1 else 0 := by
      unfold tensor2EmbedRight
      rw [dualBasisElem_def, ExtAlg.liftRingHom_single,
        ExtAlg.prodSort_strictMono_gen strictMono_embInrLex,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, milnorCounitRight_algebraMap]
      by_cases hE : P.2.1.1 = ∅
      · rw [hE, Finset.map_empty]
        change _ * milnorCounitRight p 1 = _
        rw [map_one (milnorCounitRight p), mul_one]
        by_cases hR : P.2.2 = 0
        · rw [ite_eq_left (Prod.ext (Subtype.ext hE) hR), hR, MvPolynomial.monomial_zero',
            map_one, map_one, map_one, map_one]
        · rw [ite_eq_right (fun h ↦ hR (congrArg Prod.snd h)), MvPolynomial.rename_monomial,
            MvPolynomial.aeval_monomial, map_one, one_mul]
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hR
          have hne0 : P.2.2 i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have hprod0 : ((Finsupp.mapDomain (Sum.inr : ℕ+ → ℕ+ ⊕ ℕ+) P.2.2).prod fun s n ↦
              (Sum.elim MvPolynomial.X (0 : ℕ+ → MvPolynomial ℕ+ (ZMod p)) s) ^ n) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (i := Sum.inr i) ?_ ?_
            · rw [Finsupp.mem_support_iff,
                Finsupp.mapDomain_apply_of_injective Sum.inr_injective]; exact hne0
            · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Sum.elim_inr,
                Pi.zero_apply, zero_pow hne0]
          rw [hprod0, map_zero]
      · rw [ite_eq_right (fun h ↦ hE (congrArg (fun x : MilnorBasisIdx p ↦ x.1.1) h))]
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        obtain ⟨m, hm⟩ := Finset.exists_min_image P.2.1.1 id ⟨a, ha⟩
        have hsplit : ExtAlg.single (R := MvPolynomial (ℕ+ ⊕ ℕ+) (ZMod p))
            (P.2.1.1.map embInrLex) 1 =
            ExtAlg.gen _ (embInrLex m) *
              ExtAlg.single ((P.2.1.1.erase m).map embInrLex) 1 := by
          symm
          rw [ExtAlg.gen_def, ExtAlg.single_mul_of_lt (fun x hx y hy ↦ by
            rw [Finset.mem_singleton.mp hx]
            rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
            exact strictMono_embInrLex
              (lt_of_le_of_ne (hm.2 b (Finset.mem_of_mem_erase hb))
                (Finset.ne_of_mem_erase hb).symm))]
          rw [mul_one, Finset.singleton_union, ← Finset.map_insert, Finset.insert_erase hm.1]
        rw [hsplit, map_mul, show embInrLex m = toLex (Sum.inr m : ℕ ⊕ ℕ) from rfl,
          milnorCounitRight_gen_inr, zero_mul, mul_zero]
    rw [hl, hr]; split_ifs <;> simp
  simp_rw [h1] at hcounit
  have hproj := congrArg (fun z : DualSteenrodCoalg p ↦ (z.coeff I.1.1).coeff I.2) hcounit
  simp only [ExtAlg.coeff_sum, Finset.sum_apply', MvPolynomial.coeff_sum,
    coeff_dualBasisElem] at hproj
  have hterm : ∀ P : MilnorBasisIdx p × MilnorBasisIdx p,
      ((if P.2 = unitBasisIdx p then
          zmodMap p (milnorCoprodCoeff p K P.1 P.2) * dualBasisElem p P.1 else 0).coeff
          I.1.1).coeff I.2 =
        if P.1 = I ∧ P.2 = unitBasisIdx p then milnorCoprodCoeff p K P.1 P.2 else 0 := fun P ↦ by
    by_cases h2' : P.2 = unitBasisIdx p
    · rw [ite_eq_left h2', coeff_scalar_mul_dualBasisElem]
      by_cases h1' : P.1 = I <;> simp [h1', h2']
    · simp [h2']
  simp_rw [hterm] at hproj
  by_cases hmem : (I, unitBasisIdx p) ∈ milnorBasisFinsetLe p (milnorBasisDeg p K) ×ˢ
      milnorBasisFinsetLe p (milnorBasisDeg p K)
  · rw [Finset.sum_eq_single (I, unitBasisIdx p)] at hproj
    · simpa using hproj
    · intro P _ hne; rw [ite_eq_right]; rintro ⟨h1', h2'⟩; exact hne (Prod.ext h1' h2')
    · exact fun hn ↦ False.elim (hn hmem)
  · have hKI : K ≠ I := fun h ↦ hmem (by subst h; simp)
    rw [ite_eq_right hKI]
    refine milnorCoprodCoeff_eq_zero_of_deg_ne p K I (unitBasisIdx p) fun hdeg ↦ hmem ?_
    rw [milnorBasisDeg_unitBasisIdx, add_zero] at hdeg; simp [hdeg]

/-! ### 4. The Mod-$p$ Steenrod Algebra $\mathcal{A}(p)$ and Milnor Basis -/

/-- The mod-$p$ Steenrod algebra $\mathcal{A}(p)$ for a prime $p$, realized as a finitely supported
$\mathbb{F}_p$-linear combination over Milnor basis indices `MilnorBasisIdx p`, with multiplication
dual to Milnor's coproduct $\psi : \mathcal{A}(p)_* \to \mathcal{A}(p)_* \mathbin{\hat{\otimes}}
\mathcal{A}(p)_*$. -/
@[ext]
structure SteenrodAlgebra (p : ℕ) where
  /-- Coordinate function on Milnor basis indices. -/
  toFinsupp : MilnorBasisIdx p →₀ ZMod p

namespace SteenrodAlgebra

/-- Equivalence between `SteenrodAlgebra p` and `MilnorBasisIdx p →₀ ZMod p`. -/
def toFinsuppEquiv (p : ℕ) : SteenrodAlgebra p ≃ (MilnorBasisIdx p →₀ ZMod p) where
  toFun := toFinsupp
  invFun := mk
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl

noncomputable instance instAddCommGroup (p : ℕ) : AddCommGroup (SteenrodAlgebra p) :=
  (toFinsuppEquiv p).addCommGroup

/-- Additive equivalence between `SteenrodAlgebra p` and `MilnorBasisIdx p →₀ ZMod p`. -/
noncomputable def toFinsuppAddEquiv (p : ℕ) : SteenrodAlgebra p ≃+ (MilnorBasisIdx p →₀ ZMod p) :=
  (toFinsuppEquiv p).addEquiv

noncomputable instance instModule (p : ℕ) : Module (ZMod p) (SteenrodAlgebra p) :=
  (toFinsuppAddEquiv p).module (ZMod p)

/-- Linear equivalence between `SteenrodAlgebra p` and `MilnorBasisIdx p →₀ ZMod p`. -/
noncomputable def toFinsuppLinearEquiv (p : ℕ) :
    SteenrodAlgebra p ≃ₗ[ZMod p] (MilnorBasisIdx p →₀ ZMod p) :=
  (toFinsuppAddEquiv p).linearEquiv (ZMod p)

@[simp] theorem toFinsupp_zero (p : ℕ) : (0 : SteenrodAlgebra p).toFinsupp = 0 := rfl
@[simp] theorem mk_zero (p : ℕ) : (mk 0 : SteenrodAlgebra p) = 0 := rfl
@[simp] theorem toFinsupp_add (p : ℕ) (x y : SteenrodAlgebra p) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] theorem mk_add (p : ℕ) (x y : MilnorBasisIdx p →₀ ZMod p) :
    mk (x + y) = mk x + mk y := rfl
@[simp] theorem toFinsupp_smul (p : ℕ) (c : ZMod p) (x : SteenrodAlgebra p) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl
@[simp] theorem mk_smul (p : ℕ) (c : ZMod p) (x : MilnorBasisIdx p →₀ ZMod p) :
    mk (c • x) = c • mk x := rfl

@[simp]
theorem toFinsupp_sum {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → SteenrodAlgebra p) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum (toFinsuppAddEquiv p) f s

/-- Single Milnor basis element $c \cdot b_I \in \mathcal{A}(p)$. -/
noncomputable def single (p : ℕ) (I : MilnorBasisIdx p) (c : ZMod p) : SteenrodAlgebra p :=
  ⟨Finsupp.single I c⟩

@[simp] theorem toFinsupp_single (p : ℕ) (I : MilnorBasisIdx p) (c : ZMod p) :
    (single p I c).toFinsupp = Finsupp.single I c := rfl
@[simp] theorem single_zero (p : ℕ) (I : MilnorBasisIdx p) : single p I 0 = 0 := by ext; simp
@[simp] theorem single_add (p : ℕ) (I : MilnorBasisIdx p) (c d : ZMod p) :
    single p I (c + d) = single p I c + single p I d := by ext; simp [Finsupp.single_add]
@[simp] theorem smul_single (p : ℕ) (r : ZMod p) (I : MilnorBasisIdx p) (c : ZMod p) :
    r • single p I c = single p I (r * c) := by ext; simp

/-- Product $b_I \cdot b_J$ of two Milnor basis elements in $\mathcal{A}(p)$. -/
noncomputable def mulBasis (p : ℕ) (I J : MilnorBasisIdx p) :
    SteenrodAlgebra p :=
  ∑ K ∈ milnorBasisFinsetOfDeg p (milnorBasisDeg p I + milnorBasisDeg p J),
    single p K (milnorCoprodCoeff p K I J)

private lemma toFinsupp_mulBasis_apply (p : ℕ) [Fact p.Prime]
    (I J K : MilnorBasisIdx p) :
    (mulBasis p I J).toFinsupp K = milnorCoprodCoeff p K I J := by
  unfold mulBasis
  rw [toFinsupp_sum, Finset.sum_apply']
  by_cases hdeg : milnorBasisDeg p K = milnorBasisDeg p I + milnorBasisDeg p J
  · rw [Finset.sum_eq_single K]
    · simp
    · intro K' _ hne; exact Finsupp.single_eq_of_ne' hne
    · intro hn; exact False.elim (hn ((mem_milnorBasisFinsetOfDeg p _ K).mpr hdeg))
  · rw [Finset.sum_eq_zero, milnorCoprodCoeff_eq_zero_of_deg_ne p K I J hdeg]
    intro K' hK'
    rw [mem_milnorBasisFinsetOfDeg] at hK'
    exact Finsupp.single_eq_of_ne' (fun e ↦ hdeg (e ▸ hK'))

/-- Bilinear multiplication map on $\mathcal{A}(p)$ induced by `mulBasis`. -/
noncomputable def mulLinear (p : ℕ) :
    SteenrodAlgebra p →ₗ[ZMod p] SteenrodAlgebra p →ₗ[ZMod p] SteenrodAlgebra p :=
  (Finsupp.lsum (ZMod p) (R := ZMod p) (M := ZMod p)
    (N := SteenrodAlgebra p →ₗ[ZMod p] SteenrodAlgebra p) fun I ↦
      (LinearMap.ringLmapEquivSelf (ZMod p) (ZMod p)
        (SteenrodAlgebra p →ₗ[ZMod p] SteenrodAlgebra p)).symm
        ((Finsupp.lsum (ZMod p) (R := ZMod p) (M := ZMod p) (N := SteenrodAlgebra p) fun J ↦
          (LinearMap.ringLmapEquivSelf (ZMod p) (ZMod p) (SteenrodAlgebra p)).symm
            (mulBasis p I J)).comp
          (toFinsuppLinearEquiv p).toLinearMap)).comp
    (toFinsuppLinearEquiv p).toLinearMap

private lemma mulLinear_single_single (p : ℕ) (I J : MilnorBasisIdx p)
    (c d : ZMod p) :
    mulLinear p (single p I c) (single p J d) = (c * d) • mulBasis p I J := by
  change (Finsupp.lsum (ZMod p) (R := ZMod p) (M := ZMod p)
    (N := SteenrodAlgebra p →ₗ[ZMod p] SteenrodAlgebra p) _ (Finsupp.single I c))
    (single p J d) = _
  rw [Finsupp.lsum_single, LinearMap.ringLmapEquivSelf_symm_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  change c • (Finsupp.lsum (ZMod p) (R := ZMod p) (M := ZMod p) (N := SteenrodAlgebra p) _
    (Finsupp.single J d)) = _
  rw [Finsupp.lsum_single]
  simp [smul_smul]

private lemma mulBasis_assoc (p : ℕ) [Fact p.Prime] (A B C : MilnorBasisIdx p) :
    mulLinear p (mulBasis p A B) (single p C 1) =
      mulLinear p (single p A 1) (mulBasis p B C) := by
  ext K
  unfold mulBasis
  rw [map_sum, LinearMap.sum_apply, map_sum, toFinsupp_sum, toFinsupp_sum,
    Finset.sum_apply', Finset.sum_apply']
  simp only [mulLinear_single_single, mul_one, one_mul, toFinsupp_smul, Finsupp.smul_apply,
    smul_eq_mul, toFinsupp_mulBasis_apply]
  let S := milnorBasisFinsetLe p (milnorBasisDeg p K)
  have hl : (∑ M ∈ milnorBasisFinsetOfDeg p (milnorBasisDeg p A + milnorBasisDeg p B),
      milnorCoprodCoeff p M A B * milnorCoprodCoeff p K M C) =
      ∑ M ∈ S, milnorCoprodCoeff p K M C * milnorCoprodCoeff p M A B := by
    let U := milnorBasisFinsetOfDeg p (milnorBasisDeg p A + milnorBasisDeg p B) ∪ S
    have h1 : (∑ M ∈ milnorBasisFinsetOfDeg p (milnorBasisDeg p A + milnorBasisDeg p B),
        milnorCoprodCoeff p M A B * milnorCoprodCoeff p K M C) =
        ∑ M ∈ U, milnorCoprodCoeff p M A B * milnorCoprodCoeff p K M C :=
      Finset.sum_subset Finset.subset_union_left fun M _ hnot ↦
        mul_eq_zero_of_left
          (milnorCoprodCoeff_eq_zero_of_deg_ne p M A B (by simpa using hnot)) _
    have h2 : (∑ M ∈ S, milnorCoprodCoeff p K M C * milnorCoprodCoeff p M A B) =
        ∑ M ∈ U, milnorCoprodCoeff p K M C * milnorCoprodCoeff p M A B :=
      Finset.sum_subset Finset.subset_union_right fun M _ hnot ↦
        mul_eq_zero_of_left
          (milnorCoprodCoeff_eq_zero_of_deg_ne p K M C fun hdeg ↦
            hnot (mem_milnorBasisFinsetLe p _ M |>.mpr (by omega))) _
    rw [h1, h2]; exact Finset.sum_congr rfl fun M _ ↦ mul_comm _ _
  have hr : (∑ N ∈ milnorBasisFinsetOfDeg p (milnorBasisDeg p B + milnorBasisDeg p C),
      milnorCoprodCoeff p N B C * milnorCoprodCoeff p K A N) =
      ∑ N ∈ S, milnorCoprodCoeff p K A N * milnorCoprodCoeff p N B C := by
    let U := milnorBasisFinsetOfDeg p (milnorBasisDeg p B + milnorBasisDeg p C) ∪ S
    have h1 : (∑ N ∈ milnorBasisFinsetOfDeg p (milnorBasisDeg p B + milnorBasisDeg p C),
        milnorCoprodCoeff p N B C * milnorCoprodCoeff p K A N) =
        ∑ N ∈ U, milnorCoprodCoeff p N B C * milnorCoprodCoeff p K A N :=
      Finset.sum_subset Finset.subset_union_left fun N _ hnot ↦
        mul_eq_zero_of_left
          (milnorCoprodCoeff_eq_zero_of_deg_ne p N B C (by simpa using hnot)) _
    have h2 : (∑ N ∈ S, milnorCoprodCoeff p K A N * milnorCoprodCoeff p N B C) =
        ∑ N ∈ U, milnorCoprodCoeff p K A N * milnorCoprodCoeff p N B C :=
      Finset.sum_subset Finset.subset_union_right fun N _ hnot ↦
        mul_eq_zero_of_left
          (milnorCoprodCoeff_eq_zero_of_deg_ne p K A N fun hdeg ↦
            hnot (mem_milnorBasisFinsetLe p _ N |>.mpr (by omega))) _
    rw [h1, h2]; exact Finset.sum_congr rfl fun N _ ↦ mul_comm _ _
  rw [hl, hr]; exact milnorCoprodCoeff_coassoc p K A B C

private lemma mulBasis_unit_left (p : ℕ) [Fact p.Prime] (J : MilnorBasisIdx p) :
    mulBasis p (unitBasisIdx p) J = single p J 1 := by
  ext K; rw [toFinsupp_mulBasis_apply, milnorCoprodCoeff_unit_left, toFinsupp_single]
  by_cases h : K = J
  · subst h; simp
  · rw [ite_eq_right h, Finsupp.single_eq_of_ne' (Ne.symm h)]

private lemma mulBasis_unit_right (p : ℕ) [Fact p.Prime] (I : MilnorBasisIdx p) :
    mulBasis p I (unitBasisIdx p) = single p I 1 := by
  ext K; rw [toFinsupp_mulBasis_apply, milnorCoprodCoeff_unit_right, toFinsupp_single]
  by_cases h : K = I
  · subst h; simp
  · rw [ite_eq_right h, Finsupp.single_eq_of_ne' (Ne.symm h)]

noncomputable instance instMul (p : ℕ) : Mul (SteenrodAlgebra p) :=
  ⟨fun x y ↦ mulLinear p x y⟩

noncomputable instance instOne (p : ℕ) : One (SteenrodAlgebra p) :=
  ⟨single p (unitBasisIdx p) 1⟩

private lemma mul_def (p : ℕ) (x y : SteenrodAlgebra p) :
    x * y = mulLinear p x y := rfl

theorem one_eq_single_unit (p : ℕ) :
    (1 : SteenrodAlgebra p) = single p (unitBasisIdx p) 1 := rfl

noncomputable instance instRing (p : ℕ) [Fact p.Prime] : Ring (SteenrodAlgebra p) :=
  { instAddCommGroup p, instMul p, instOne p with
    zero_mul := fun x ↦ by rw [mul_def, map_zero, LinearMap.zero_apply]
    mul_zero := fun x ↦ by rw [mul_def, map_zero]
    left_distrib := fun x y z ↦ by simp only [mul_def]; exact map_add (mulLinear p x) y z
    right_distrib := fun x y z ↦ by simp only [mul_def, map_add, LinearMap.add_apply]
    one_mul := fun x ↦ by
      rw [mul_def, one_eq_single_unit]
      rcases x with ⟨xc⟩
      induction xc using Finsupp.induction_linear with
      | zero => rw [mk_zero, map_zero]
      | add u v ihu ihv => rw [mk_add, map_add]; exact congrArg₂ _ ihu ihv
      | single J c =>
        change mulLinear p (single p (unitBasisIdx p) 1) (single p J c) = single p J c
        rw [mulLinear_single_single, one_mul, mulBasis_unit_left, smul_single, mul_one]
    mul_one := fun x ↦ by
      rw [mul_def, one_eq_single_unit]
      rcases x with ⟨xc⟩
      induction xc using Finsupp.induction_linear with
      | zero => rw [mk_zero, map_zero, LinearMap.zero_apply]
      | add u v ihu ihv =>
        rw [mk_add, map_add, LinearMap.add_apply]; exact congrArg₂ _ ihu ihv
      | single I c =>
        change mulLinear p (single p I c) (single p (unitBasisIdx p) 1) = single p I c
        rw [mulLinear_single_single, mul_one, mulBasis_unit_right, smul_single, mul_one]
    mul_assoc := fun x y z ↦ by
      simp only [mul_def]
      rcases x with ⟨xc⟩
      induction xc using Finsupp.induction_linear generalizing y z with
      | zero => simp [mk_zero]
      | add u₁ u₂ ih₁ ih₂ => simp [mk_add, ih₁, ih₂]
      | single A a =>
        rcases y with ⟨yc⟩
        induction yc using Finsupp.induction_linear generalizing z with
        | zero => simp [mk_zero]
        | add v₁ v₂ ih₁ ih₂ => simp [mk_add, ih₁, ih₂]
        | single B b =>
          rcases z with ⟨zc⟩
          induction zc using Finsupp.induction_linear with
          | zero => simp [mk_zero]
          | add w₁ w₂ ih₁ ih₂ => simp [mk_add, ih₁, ih₂]
          | single C c =>
            change mulLinear p (mulLinear p (single p A a) (single p B b)) (single p C c) =
              mulLinear p (single p A a) (mulLinear p (single p B b) (single p C c))
            have h1 : single p C c = c • single p C 1 := by simp
            have h2 : single p A a = a • single p A 1 := by simp
            rw [mulLinear_single_single, mulLinear_single_single, h1, h2]
            simp only [map_smul, LinearMap.smul_apply, mulBasis_assoc, smul_smul]
            congr 1; ring }

noncomputable instance instAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (SteenrodAlgebra p) :=
  Algebra.ofModule
    (fun r x y ↦ by simp only [mul_def, map_smul, LinearMap.smul_apply])
    (fun r x y ↦ by simp only [mul_def, map_smul])

theorem single_mul_single (p : ℕ) [Fact p.Prime] (I J : MilnorBasisIdx p) (c d : ZMod p) :
    single p I c * single p J d =
      ∑ K ∈ milnorBasisFinsetOfDeg p (milnorBasisDeg p I + milnorBasisDeg p J),
        single p K ((c * d) * milnorCoprodCoeff p K I J) := by
  rw [mul_def, mulLinear_single_single]
  unfold mulBasis
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ smul_single p _ K _

@[simp]
theorem toFinsupp_mul_apply (p : ℕ) [Fact p.Prime] (I J K : MilnorBasisIdx p) :
    (single p I 1 * single p J 1).toFinsupp K = milnorCoprodCoeff p K I J := by
  rw [mul_def, mulLinear_single_single, mul_one, one_smul, toFinsupp_mulBasis_apply]

end SteenrodAlgebra

/-- Canonical $\mathbb{F}_p$-linear Milnor basis of the mod-$p$ Steenrod algebra $\mathcal{A}(p)$
indexed by `MilnorBasisIdx p`. -/
noncomputable def milnorBasis (p : ℕ) :
    Module.Basis (MilnorBasisIdx p) (ZMod p) (SteenrodAlgebra p) :=
  Module.Basis.ofRepr (SteenrodAlgebra.toFinsuppLinearEquiv p)

@[simp, grind =]
theorem milnorBasis_apply (p : ℕ) (I : MilnorBasisIdx p) :
    milnorBasis p I = SteenrodAlgebra.single p I 1 := by
  ext J; rfl

@[simp, grind =]
theorem milnorBasis_repr (p : ℕ) (x : SteenrodAlgebra p) (I : MilnorBasisIdx p) :
    (milnorBasis p).repr x I = x.toFinsupp I := rfl

theorem milnorBasis_mul (p : ℕ) [Fact p.Prime] (I J : MilnorBasisIdx p) :
    milnorBasis p I * milnorBasis p J =
      ∑ K ∈ milnorBasisFinsetOfDeg p (milnorBasisDeg p I + milnorBasisDeg p J),
        milnorCoprodCoeff p K I J • milnorBasis p K := by
  simp only [milnorBasis_apply, SteenrodAlgebra.single_mul_single, mul_one, one_mul,
    SteenrodAlgebra.smul_single]

/-! ### 5. Milnor Operations $St^R$, Reduced Powers $P^k$, Squares $Sq^k$, Primitives, and
Bockstein -/

/-- Milnor operation $St^R \in \mathcal{A}(p)$ dual to $\xi^R$ (with empty exterior component
$E = \emptyset$). -/
noncomputable def stMilnor (p : ℕ) (R : MilnorSeq) : SteenrodAlgebra p :=
  milnorBasis p (⟨∅, fun _ ↦ rfl⟩, R)

/-- Explicit unfolding of `stMilnor`. -/
theorem stMilnor_def (p : ℕ) (R : MilnorSeq) :
    stMilnor p R = milnorBasis p (⟨∅, fun _ ↦ rfl⟩, R) := by rfl

@[simp, grind =]
theorem stMilnor_zero (p : ℕ) : stMilnor p 0 = 1 := by
  rw [stMilnor_def, milnorBasis_apply, SteenrodAlgebra.one_eq_single_unit]; rfl

/-- Tuple-indexed Milnor operation $St^{(r_1, \dots, r_m)} \in \mathcal{A}(p)$. -/
noncomputable def stMilnorList (p : ℕ) (L : List ℕ) : SteenrodAlgebra p :=
  stMilnor p (milnorSeqOfList L)

/-- Explicit unfolding of `stMilnorList`. -/
theorem stMilnorList_def (p : ℕ) (L : List ℕ) :
    stMilnorList p L = stMilnor p (milnorSeqOfList L) := by rfl

@[simp, grind =]
theorem stMilnorList_nil (p : ℕ) : stMilnorList p [] = 1 := by
  rw [stMilnorList_def, milnorSeqOfList_nil, stMilnor_zero]

/-- Steenrod reduced power operation $P^k = St^{(k)} \in \mathcal{A}(p)$ for $k \in \mathbb{N}$
(with $P^k = Sq^k$ when $p = 2$). -/
noncomputable def steenrodP (p k : ℕ) : SteenrodAlgebra p :=
  stMilnor p (Finsupp.single 1 k)

/-- Explicit unfolding of `steenrodP`. -/
theorem steenrodP_def (p k : ℕ) :
    steenrodP p k = stMilnor p (Finsupp.single 1 k) := by rfl

@[simp, grind =]
theorem steenrodP_zero (p : ℕ) : steenrodP p 0 = 1 := by
  rw [steenrodP_def, Finsupp.single_zero, stMilnor_zero]

theorem stMilnorList_singleton (p k : ℕ) : stMilnorList p [k] = steenrodP p k := by
  rw [stMilnorList_def, milnorSeqOfList_singleton, steenrodP_def]

/-- Mod-$2$ Steenrod square $Sq^k = P^k \in \mathcal{A}(2)$ for $k \in \mathbb{N}$. -/
noncomputable def steenrodSq (k : ℕ) : SteenrodAlgebra 2 :=
  steenrodP 2 k

/-- Explicit unfolding of `steenrodSq`. -/
theorem steenrodSq_def (k : ℕ) : steenrodSq k = steenrodP 2 k := by rfl

@[simp, grind =]
theorem steenrodSq_zero : steenrodSq 0 = 1 := steenrodP_zero 2

/-- Primitive Steenrod–Milnor operation $St^{\Delta_i} \in \mathcal{A}(p)$ for $i \ge 1$ (and
$St^0 = 1$ for $i = 0$). -/
noncomputable def stPrimitive (p i : ℕ) : SteenrodAlgebra p :=
  stMilnor p (deltaSeq i)

/-- Explicit unfolding of `stPrimitive`. -/
theorem stPrimitive_def (p i : ℕ) : stPrimitive p i = stMilnor p (deltaSeq i) := by rfl

@[simp, grind =]
theorem stPrimitive_one (p : ℕ) : stPrimitive p 1 = steenrodP p 1 := by
  rw [stPrimitive_def, deltaSeq_one, steenrodP_def]

/-- Mod-$p$ Bockstein operation $\beta \in \mathcal{A}(p)$: equal to $Sq^1 = P^1 = St^{\Delta_1}$
at $p = 2$, and dual to the exterior generator $\tau_0$ ($E = \{0\}, R = 0$) at odd primes
$p \neq 2$. -/
noncomputable def bocksteinOp (p : ℕ) : SteenrodAlgebra p :=
  if hp2 : p = 2 then
    steenrodP p 1
  else
    milnorBasis p (⟨{0}, fun h ↦ absurd h hp2⟩, 0)

/-- Explicit unfolding of `bocksteinOp`. -/
theorem bocksteinOp_def (p : ℕ) :
    bocksteinOp p =
      if hp2 : p = 2 then steenrodP p 1
      else milnorBasis p (⟨{0}, fun h ↦ absurd h hp2⟩, 0) := by rfl

@[simp, grind =]
theorem bocksteinOp_two : bocksteinOp 2 = steenrodSq 1 := by
  rw [bocksteinOp_def, dite_eq_left rfl, steenrodSq_def]

/-- **Nilpotence of the Bockstein operation**: $\beta^2 = 0$ in $\mathcal{A}(p)$ for every prime
$p$. -/
theorem bocksteinOp_sq_eq_zero (p : ℕ) [Fact p.Prime] :
    bocksteinOp p * bocksteinOp p = 0 := by
  have hp : p.Prime := Fact.out
  rw [bocksteinOp_def]
  by_cases hp2 : p = 2
  · subst hp2
    rw [dite_eq_left rfl, steenrodP_def, stMilnor_def, milnorBasis_mul]
    have hdeg1 : milnorBasisDeg 2 (⟨∅, fun _ ↦ rfl⟩, Finsupp.single 1 1) = 1 := by
      simp [milnorBasisDeg_def]
    rw [hdeg1]
    refine Finset.sum_eq_zero fun M hM ↦ ?_
    rw [mem_milnorBasisFinsetOfDeg] at hM
    have hME : M.1.1 = ∅ := M.1.2 rfl
    rw [milnorBasisDeg_def, hME, Finset.sum_empty, zero_add] at hM
    suffices h0 : milnorCoprodCoeff 2 M (⟨∅, fun _ ↦ rfl⟩, Finsupp.single 1 1)
        (⟨∅, fun _ ↦ rfl⟩, Finsupp.single 1 1) = 0 by rw [h0, zero_smul]
    rw [milnorCoprodCoeff_def, dualBasisElem_def, hME, pairFinset_def, Finset.map_empty,
      Finset.empty_union, milnorCoprod_single, ExtAlg.prodSort_empty, mul_one,
      ExtAlg.algebraMap_apply, ExtAlg.coeff_single]
    simp only [Finset.map_empty, Finsupp.single_eq_same]
    have hM2 : M.2 = Finsupp.single 1 2 := by
      have hsupp : ∀ i ∈ M.2.support, i = 1 := fun i hi ↦ by
        have hri : 1 ≤ M.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hle : M.2 i * (polyVarDeg 2 * (2 ^ (i : ℕ) - 1)) ≤ 1 + 1 := by
          rw [← hM, milnorSeqDeg_def, Finsupp.sum]
          exact Finset.single_le_sum (f := fun j ↦ M.2 j * (polyVarDeg 2 * (2 ^ (j : ℕ) - 1)))
            (fun _ _ ↦ Nat.zero_le _) hi
        rw [polyVarDeg_two, one_mul] at hle
        by_contra hi1
        have hi_pos : 0 < (i : ℕ) := i.2
        have hi_ne1 : (i : ℕ) ≠ 1 := fun e ↦ hi1 (Subtype.ext e)
        have hi2 : 2 ≤ (i : ℕ) := by omega
        have hp2_ge : 4 ≤ 2 ^ (i : ℕ) :=
          le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hi2)
        have : 3 ≤ M.2 i * (2 ^ (i : ℕ) - 1) :=
          calc 3 = 1 * 3 := by omega
            _ ≤ M.2 i * (2 ^ (i : ℕ) - 1) := Nat.mul_le_mul hri (by omega)
        omega
      have heq_single : M.2 = Finsupp.single 1 (M.2 1) := by
        ext i; by_cases hi : i = 1
        · subst hi; simp
        · rw [Finsupp.single_eq_of_ne' (Ne.symm hi)]
          by_contra hne; exact hi (hsupp i (Finsupp.mem_support_iff.mpr hne))
      rw [heq_single, milnorSeqDeg_single, polyVarDeg_two] at hM
      simp only [PNat.val_ofNat, pow_one] at hM
      have hm1 : M.2 1 = 2 := by omega
      rwa [hm1] at heq_single
    rw [hM2]
    let i1 : ℕ+ := ⟨1, Nat.one_pos⟩
    have hsq : (MvPolynomial.monomial (Finsupp.single (1 : ℕ+) 2) (1 : ZMod 2)) =
        (xiPoly 2 1) ^ 2 := by
      rw [xiPoly_of_pos 2 Nat.one_pos]
      change MvPolynomial.monomial (Finsupp.single i1 2) (1 : ZMod 2) = MvPolynomial.X i1 ^ 2
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
        show (2 : ℕ) • Finsupp.single i1 1 = Finsupp.single i1 2 by ext; simp]
    rw [hsq, map_pow, milnorCoprodPoly_xiPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, pow_zero, pow_one, xiPoly_zero, map_one, mul_one, Nat.sub_self,
      one_pow, one_mul, xiPoly_of_pos 2 Nat.one_pos]
    change AddMonoidAlgebra.coeff
      ((MvPolynomial.rename Sum.inl (MvPolynomial.X (R := ZMod 2) i1) +
        MvPolynomial.rename Sum.inr (MvPolynomial.X (R := ZMod 2) i1)) ^ (2 ^ 1))
      (pairSeq (Finsupp.single i1 1) (Finsupp.single i1 1)) = 0
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X,
      ← Finset.sum_pair Sum.inl_ne_inr,
      sum_pow_prime_pow_zmodAlgebra (p := 2) _ _ 1, Finset.sum_pair Sum.inl_ne_inr, pow_one,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hne1 : Finsupp.single (Sum.inl i1) 2 ≠
        pairSeq (Finsupp.single i1 1) (Finsupp.single i1 1) := fun h ↦ by
      have := DFunLike.congr_fun h (Sum.inr i1); simp [pairSeq_def] at this
    have hne2 : Finsupp.single (Sum.inr i1) 2 ≠
        pairSeq (Finsupp.single i1 1) (Finsupp.single i1 1) := fun h ↦ by
      have := DFunLike.congr_fun h (Sum.inl i1); simp [pairSeq_def] at this
    rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
  · rw [dite_eq_right hp2, milnorBasis_mul]
    have hdeg1 : milnorBasisDeg p (⟨{0}, fun h ↦ absurd h hp2⟩, 0) = 1 := by
      simp [milnorBasisDeg_def, pow_zero]
    rw [hdeg1]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    rw [mem_milnorBasisFinsetOfDeg, milnorBasisDeg_def] at hK
    exfalso
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hseq0 : milnorSeqDeg p K.2 = 0 := by
      by_contra hne0
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr fun (h0 : K.2 = 0) ↦ by
        rw [h0, milnorSeqDeg_zero] at hne0; exact hne0 rfl
      have hri : 1 ≤ K.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hpi : 3 ≤ p ^ (i : ℕ) :=
        calc 3 ≤ p ^ 1 := by simp [hp3]
          _ ≤ p ^ (i : ℕ) := Nat.pow_le_pow_right hp.pos i.2
      have h4 : 4 ≤ K.2 i * (polyVarDeg p * (p ^ (i : ℕ) - 1)) := by
        rw [polyVarDeg_of_ne_two hp2]
        calc 4 = 1 * (2 * 2) := by omega
          _ ≤ K.2 i * (2 * (p ^ (i : ℕ) - 1)) :=
            Nat.mul_le_mul hri (Nat.mul_le_mul_left 2 (by omega))
      have hle : K.2 i * (polyVarDeg p * (p ^ (i : ℕ) - 1)) ≤ milnorSeqDeg p K.2 := by
        rw [milnorSeqDeg_def, Finsupp.sum]
        exact Finset.single_le_sum (f := fun j ↦ K.2 j * (polyVarDeg p * (p ^ (j : ℕ) - 1)))
          (fun _ _ ↦ Nat.zero_le _) hi
      omega
    have hext_sub : K.1.1 ⊆ {0} := fun k hk ↦ by
      rw [Finset.mem_singleton]
      by_contra hk0
      have hpk : 3 ≤ p ^ k :=
        calc 3 ≤ p ^ 1 := by simp [hp3]
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hk0)
      have hle : 2 * p ^ k - 1 ≤ ∑ j ∈ K.1.1, (2 * p ^ j - 1) :=
        Finset.single_le_sum (f := fun j ↦ 2 * p ^ j - 1) (fun _ _ ↦ Nat.zero_le _) hk
      omega
    have hsum_le : (∑ k ∈ K.1.1, (2 * p ^ k - 1)) ≤ ∑ k ∈ ({0} : Finset ℕ), (2 * p ^ k - 1) :=
      Finset.sum_le_sum_of_subset hext_sub
    rw [Finset.sum_singleton, pow_zero] at hsum_le; omega

end Papers.arxiv_2001_02138
end
