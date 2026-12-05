module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import PaperLib.LinearAlgebra.RootSystem.Prod
public import PaperLib.LinearAlgebra.RootSystem.Subsystem
public import Papers.arxiv_2012_03933.HighestRootMarks
public import Papers.arxiv_2012_03933.ThreeGradings
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.AffineCartanMatrix
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
import TauCeti.LinearAlgebra.RootSystem.Isomorphism
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots

/-!
# Classification of 3-Gradings of Root Systems (Figure 1)

Formalizes the complete classification of nontrivial 3-gradings on finite irreducible reduced
crystallographic root systems over a characteristic-zero field from Section 3 and Figure 1 of
Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model Particles*
(`arXiv:2012.03933`):

* `natCard_eq_numRoots_of_hasCartanType`: root-count transfer from `TauCeti.HasCartanType`;
* `isThreeGrading_fundamentalCoweight_of_isCominusculeNode`: constructing a nontrivial 3-grading
  from any cominuscule node with `0`-part equal to the standard Levi subsystem;
* `not_exists_threeGrading_of_E8_F4_G2`: absence of nontrivial 3-gradings in `E₈`, `F₄`, `G₂`;
* `card_unordered_rectangular_threeGradings_A`: exact `⌊(n + 1) / 2⌋` parameter count in `Aₙ`;
* `threeGrading_classification`: exact identification of the 7 Figure 1 families (`A_{p+q-1} →
  A_{p-1} × A_{q-1}`, `Bₙ → B_{n-1}`, `Cₙ → A_{n-1}`, `Dₙ → D_{n-1}`, `Dₙ → A_{n-1}`,
  `E₆ → D₅`, `E₇ → E₆`) and their `|Φ₁|` cardinalities.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open Set
open scoped TauCeti

section ThreeGradingClassification

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Any finite reduced crystallographic root system over a characteristic-zero field realizing
Cartan type `t` has `t.numRoots` roots. -/
theorem natCard_eq_numRoots_of_hasCartanType [Finite ι] {P : RootPairing ι R M N}
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {t : TauCeti.DynkinType} (ht : t.Valid) (hct : TauCeti.HasCartanType P b t) :
    Nat.card ι = t.numRoots := by
  let PR := TauCeti.rootPairingBaseChange R (t.rationalRootSystem ht)
    (t.toLinearMap_rationalRootSystem ht)
  let bR := TauCeti.rootPairingBaseChangeBase R (t.rationalRootSystem ht)
    (t.toLinearMap_rationalRootSystem ht) (t.rationalBase ht)
  have : PR.IsRootSystem := ⟨TauCeti.span_range_root_rootPairingBaseChange_eq_top R _ _
      (TauCeti.DynkinType.span_range_root_rationalRootSystem_eq_top t ht),
    TauCeti.span_range_coroot_rootPairingBaseChange_eq_top R _ _
      (TauCeti.DynkinType.span_range_coroot_rationalRootSystem_eq_top t ht)⟩
  have : PR.IsReduced := TauCeti.isReduced_rootPairingBaseChange R _ _
  obtain ⟨e0, he0⟩ := (TauCeti.hasCartanType_iff _ _).mp
    (TauCeti.DynkinType.hasCartanType_rationalRootSystem t ht)
  have hctR : TauCeti.HasCartanType PR bR t := (TauCeti.hasCartanType_iff _ _).mpr
    ⟨(TauCeti.supportEquivRootPairingBaseChangeBase R _ _ _).trans e0, fun i j ↦
      (TauCeti.cartanMatrix_rootPairingBaseChangeBase R _ _ _ i j).trans (he0 _ _)⟩
  obtain ⟨eqv⟩ := TauCeti.nonempty_equiv_of_hasCartanType b bR t hct hctR
  simpa using Nat.card_congr eqv.indexEquiv

/-- Deleting a cominuscule node `i₀` (whose highest-root mark is `1`) yields a genuine nontrivial
3-grading `threeGradingOfCoweight P (fundamentalCoweight b i₀)` whose `0`-part is the standard
Levi subsystem `P.leviSet (b.support \ {i₀})`. -/
theorem isThreeGrading_fundamentalCoweight_of_isCominusculeNode [Finite ι] [Nonempty ι]
    {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (e : b.support ≃ Fin t.rank) (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (i₀ : b.support) (hnode : IsCominusculeNode t (e i₀)) :
    let q := fundamentalCoweight b i₀
    let g := threeGradingOfCoweight P q
    IsMinusculeCoweight P q ∧ IsThreeGrading P g.1 g.2.1 g.2.2 ∧ g.2.2.Nonempty ∧
      g.2.1 = P.leviSet ((b.support : Set ι) \ {i₀.1}) := by
  intro q g
  have hmark := affineMarks_eq_dynkinHighestRootMark ht e he (e i₀)
  simp only [Equiv.symm_apply_apply] at hmark
  have hmin : IsMinusculeCoweight P q :=
    (isMinusculeCoweight_fundamentalCoweight_iff b i₀).mpr
      (hmark.trans ((isCominusculeNode_iff t _).mp hnode))
  have hne : g.2.2.Nonempty := ⟨i₀.1, by
    dsimp [g]
    rw [threeGradingOfCoweight_snd_snd, Set.mem_ofPred_eq]
    exact toLinearMap_root_fundamentalCoweight_self b i₀⟩
  exact ⟨hmin, isThreeGrading_threeGradingOfCoweight hmin hne, hne,
    threeGradingOfCoweight_fundamentalCoweight_zero_eq_leviSet b i₀⟩

/-- Root systems of types `E₈`, `F₄`, and `G₂` admit no nontrivial 3-gradings. -/
theorem not_exists_threeGrading_of_E8_F4_G2 [Finite ι] {P : RootPairing ι R M N}
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (b₀ : P.Base) (htype : TauCeti.classifiedDynkinType b₀ = .E8 ∨
      TauCeti.classifiedDynkinType b₀ = .F4 ∨ TauCeti.classifiedDynkinType b₀ = .G2)
    {Φneg Φzero Φpos : Set ι} (h3 : IsThreeGrading P Φneg Φzero Φpos) : ¬ Φpos.Nonempty := by
  intro hne
  have : Nonempty ι := ⟨hne.some⟩
  obtain ⟨_, b, i₀, _, _, _, hmark, _⟩ := exists_minusculeCoweight_of_isThreeGrading h3 hne
  have htb : TauCeti.classifiedDynkinType b = TauCeti.classifiedDynkinType b₀ :=
    b.classifiedDynkinType_eq_classifiedDynkinType b₀
  generalize ht_eq : TauCeti.classifiedDynkinType b₀ = t₀ at htype htb
  have hct_b : TauCeti.HasCartanType P b t₀ :=
    htb ▸ TauCeti.hasCartanType_classifiedDynkinType b
  have ht₀ : t₀.Valid := htb ▸ TauCeti.valid_classifiedDynkinType b
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b t₀).mp hct_b
  have hm := affineMarks_eq_dynkinHighestRootMark ht₀ e he (e i₀)
  simp only [Equiv.symm_apply_apply] at hm
  have hnode : IsCominusculeNode t₀ (e i₀) :=
    (isCominusculeNode_iff t₀ (e i₀)).mpr (hm.symm.trans hmark)
  rcases htype with rfl | rfl | rfl
  · exact not_isCominusculeNode_E8 _ hnode
  · exact not_isCominusculeNode_F4 _ hnode
  · exact not_isCominusculeNode_G2 _ hnode

/-- In type `Aₙ`, unordered rectangular `3`-gradings `A_{p+q-1} → A_{p-1} × A_{q-1}` with
`1 ≤ p ≤ q` and `p + q = n + 1` are parametrized in count by `⌊(n + 1) / 2⌋`. -/
theorem card_unordered_rectangular_threeGradings_A (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      fun pq : ℕ × ℕ ↦ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = n + 1).card = (n + 1) / 2 ∧
    (∀ k : Fin n, (min (k.1 + 1) (n - k.1), max (k.1 + 1) (n - k.1)) ∈
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        fun pq : ℕ × ℕ ↦ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = n + 1) ∧
    (∀ pq ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        fun pq : ℕ × ℕ ↦ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = n + 1,
      ∃ k : Fin n, (min (k.1 + 1) (n - k.1), max (k.1 + 1) (n - k.1)) = pq) := by
  set pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    fun pq ↦ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = n + 1
  have hbij : pairs = (Finset.Icc 1 ((n + 1) / 2)).image fun p ↦ (p, n + 1 - p) := by
    ext ⟨p, q⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
      Prod.mk.injEq]
    exact ⟨fun ⟨⟨⟨hp, _⟩, ⟨_, _⟩⟩, hpq, hsum⟩ ↦ ⟨p, ⟨hp, by omega⟩, rfl, by omega⟩,
      fun ⟨a, ⟨ha1, ha2⟩, hp, hq⟩ ↦ by
        subst hp hq; refine ⟨⟨⟨ha1, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;> omega⟩
  refine ⟨?_, fun k ↦ ?_, fun ⟨p, q⟩ hpq ↦ ?_⟩
  · rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
    omega
  · have := k.isLt
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, min_le_max, ?_⟩ <;> omega
  · simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    exact ⟨⟨p - 1, by omega⟩, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

private lemma levi_single_branch [Finite ι] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [P.IsReduced]
    {Φneg Φzero Φpos : Set ι} (h3 : IsThreeGrading P Φneg Φzero Φpos)
    (b : P.Base) (i₀ : b.support) (h0 : Φzero = P.leviSet ((b.support : Set ι) \ {i₀.1}))
    {t s : TauCeti.DynkinType} (hs : s.Valid) (hcardb : b.support.card = t.rank)
    (e : b.support ≃ Fin t.rank) (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (g : Fin s.rank → Fin t.rank) (hg_inj : Function.Injective g)
    (hno : ∀ a, g a ≠ e i₀) (hrank : s.rank + 1 = t.rank)
    (hC : ∀ a c, t.cartanMatrix (g a) (g c) = s.cartanMatrix a c)
    {m : ℕ} (hm : 2 * m + s.numRoots = Nat.card ι) :
    have hΨ := h3.zero_isAddClosed.isReflectionClosed h3.zero_isSymmetricSet
    have hCompl := P.isPerfectCompl_subrootSpan_subcorootSpan Φzero
    Φpos.ncard = m ∧
      ∃ b₁ : (P.subsystem hΨ hCompl).Base,
        TauCeti.HasCartanType (P.subsystem hΨ hCompl) b₁ s := by
  classical
  let J : Finset ι := b.support.erase i₀.1
  have hJ : (J : Set ι) ⊆ b.support := Finset.erase_subset _ _
  have hJeq : Φzero = P.leviSet J := by rw [h0, Finset.coe_erase]
  subst hJeq
  let hΨ := h3.zero_isAddClosed.isReflectionClosed h3.zero_isSymmetricSet
  let hCompl := P.isPerfectCompl_subrootSpan_subcorootSpan (P.leviSet J)
  let b₁ := b.leviBase hJ hCompl
  have hfJ : ∀ a, (e.symm (g a)).1 ∈ J := fun a ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ hno a (by simpa using congrArg e (Subtype.ext h : e.symm (g a) = i₀)),
      (e.symm (g a)).2⟩
  let g' : Fin s.rank ↪ b₁.support :=
    ⟨fun a ↦ ⟨⟨(e.symm (g a)).1, P.self_mem_leviSet (hfJ a)⟩,
      (b.mem_support_leviBase_iff hJ hCompl).mpr (hfJ a)⟩,
     fun a c h ↦ hg_inj (e.symm.injective
       (Subtype.ext (by simpa using congrArg (fun x ↦ x.1.1) h)))⟩
  have hcard_b₁ : Fintype.card b₁.support = s.rank := by
    have hbij : b₁.support.card = J.card := Finset.card_bij
      (fun x _ ↦ x.1) (fun x hx ↦ (b.mem_support_leviBase_iff hJ hCompl).mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, P.self_mem_leviSet hy⟩,
        (b.mem_support_leviBase_iff hJ hCompl).mpr hy, rfl⟩)
    have hJc : J.card + 1 = b.support.card := Finset.card_erase_add_one i₀.2
    rw [Fintype.card_coe]; omega
  let e₀ : b₁.support ≃ Fin s.rank :=
    (Equiv.ofBijective g' ((Fintype.bijective_iff_injective_and_card g').mpr
      ⟨g'.injective, by rw [Fintype.card_fin, hcard_b₁]⟩)).symm
  have hct₁ : TauCeti.HasCartanType (P.subsystem hΨ hCompl) b₁ s := by
    refine (TauCeti.hasCartanType_iff b₁ s).mpr ⟨e₀, fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := e₀.symm.surjective x
    obtain ⟨c, rfl⟩ := e₀.symm.surjective y
    simp only [Equiv.apply_symm_apply, e₀]
    change (b.leviBase hJ hCompl).cartanMatrix (g' a) (g' c) = s.cartanMatrix a c
    rw [b.leviBase_cartanMatrix_apply]
    exact (he (e.symm (g a)) (e.symm (g c))).trans (by simpa using hC a c)
  have h0_card : (P.leviSet ↑J).ncard = s.numRoots :=
    (Set.ncard_def (P.leviSet ↑J)).trans (natCard_eq_numRoots_of_hasCartanType b₁ hs hct₁)
  have htot := h3.two_mul_ncard_pos_add_ncard_zero
  exact ⟨by omega, b₁, hct₁⟩

private lemma levi_prod_branch [Finite ι] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [P.IsReduced]
    {Φneg Φzero Φpos : Set ι} (h3 : IsThreeGrading P Φneg Φzero Φpos)
    (b : P.Base) (i₀ : b.support) (h0 : Φzero = P.leviSet ((b.support : Set ι) \ {i₀.1}))
    {t s₁ s₂ : TauCeti.DynkinType} (hs₁ : s₁.Valid) (hs₂ : s₂.Valid)
    (hcardb : b.support.card = t.rank)
    (e : b.support ≃ Fin t.rank) (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (g : Fin s₁.rank ⊕ Fin s₂.rank → Fin t.rank) (hg_inj : Function.Injective g)
    (hno : ∀ a, g a ≠ e i₀) (hrank : s₁.rank + s₂.rank + 1 = t.rank)
    (hC : ∀ a c, t.cartanMatrix (g a) (g c) =
      Matrix.fromBlocks s₁.cartanMatrix 0 0 s₂.cartanMatrix a c)
    {m : ℕ} (hm : 2 * m + (s₁.numRoots + s₂.numRoots) = Nat.card ι) :
    have hΨ := h3.zero_isAddClosed.isReflectionClosed h3.zero_isSymmetricSet
    have hCompl := P.isPerfectCompl_subrootSpan_subcorootSpan Φzero
    let P₁ := TauCeti.rootPairingBaseChange R (s₁.rationalRootSystem hs₁)
      (s₁.toLinearMap_rationalRootSystem hs₁)
    let P₂ := TauCeti.rootPairingBaseChange R (s₂.rationalRootSystem hs₂)
      (s₂.toLinearMap_rationalRootSystem hs₂)
    Φpos.ncard = m ∧ Nonempty ((P.subsystem hΨ hCompl).Equiv (P₁.prod P₂)) := by
  classical
  intro hΨ hCompl P₁ P₂
  let b₁ := TauCeti.rootPairingBaseChangeBase R (s₁.rationalRootSystem hs₁)
    (s₁.toLinearMap_rationalRootSystem hs₁) (s₁.rationalBase hs₁)
  let b₂ := TauCeti.rootPairingBaseChangeBase R (s₂.rationalRootSystem hs₂)
    (s₂.toLinearMap_rationalRootSystem hs₂) (s₂.rationalBase hs₂)
  have : P₁.IsRootSystem := ⟨TauCeti.span_range_root_rootPairingBaseChange_eq_top R _ _
      (TauCeti.DynkinType.span_range_root_rationalRootSystem_eq_top s₁ hs₁),
    TauCeti.span_range_coroot_rootPairingBaseChange_eq_top R _ _
      (TauCeti.DynkinType.span_range_coroot_rationalRootSystem_eq_top s₁ hs₁)⟩
  have : P₂.IsRootSystem := ⟨TauCeti.span_range_root_rootPairingBaseChange_eq_top R _ _
      (TauCeti.DynkinType.span_range_root_rationalRootSystem_eq_top s₂ hs₂),
    TauCeti.span_range_coroot_rootPairingBaseChange_eq_top R _ _
      (TauCeti.DynkinType.span_range_coroot_rationalRootSystem_eq_top s₂ hs₂)⟩
  have : P₁.IsReduced := TauCeti.isReduced_rootPairingBaseChange R _ _
  have : P₂.IsReduced := TauCeti.isReduced_rootPairingBaseChange R _ _
  obtain ⟨e₁, he₁⟩ := (TauCeti.hasCartanType_iff b₁ s₁).mp <|
    let ⟨e0, he0⟩ := (TauCeti.hasCartanType_iff _ _).mp
      (TauCeti.DynkinType.hasCartanType_rationalRootSystem s₁ hs₁)
    (TauCeti.hasCartanType_iff _ _).mpr
      ⟨(TauCeti.supportEquivRootPairingBaseChangeBase R _ _ _).trans e0, fun i j ↦
        (TauCeti.cartanMatrix_rootPairingBaseChangeBase R _ _ _ i j).trans (he0 _ _)⟩
  obtain ⟨e₂, he₂⟩ := (TauCeti.hasCartanType_iff b₂ s₂).mp <|
    let ⟨e0, he0⟩ := (TauCeti.hasCartanType_iff _ _).mp
      (TauCeti.DynkinType.hasCartanType_rationalRootSystem s₂ hs₂)
    (TauCeti.hasCartanType_iff _ _).mpr
      ⟨(TauCeti.supportEquivRootPairingBaseChangeBase R _ _ _).trans e0, fun i j ↦
        (TauCeti.cartanMatrix_rootPairingBaseChangeBase R _ _ _ i j).trans (he0 _ _)⟩
  let J : Finset ι := b.support.erase i₀.1
  have hJ : (J : Set ι) ⊆ b.support := Finset.erase_subset _ _
  have hJeq : Φzero = P.leviSet J := by rw [h0, Finset.coe_erase]
  subst hJeq
  let b₀ := b.leviBase hJ hCompl
  have hfJ : ∀ a, (e.symm (g a)).1 ∈ J := fun a ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ hno a (by simpa using congrArg e (Subtype.ext h : e.symm (g a) = i₀)),
      (e.symm (g a)).2⟩
  let g' : (Fin s₁.rank ⊕ Fin s₂.rank) ↪ b₀.support :=
    ⟨fun a ↦ ⟨⟨(e.symm (g a)).1, P.self_mem_leviSet (hfJ a)⟩,
      (b.mem_support_leviBase_iff hJ hCompl).mpr (hfJ a)⟩,
     fun a c h ↦ hg_inj (e.symm.injective
       (Subtype.ext (by simpa using congrArg (fun x ↦ x.1.1) h)))⟩
  have hcard_b₀ : Fintype.card b₀.support = s₁.rank + s₂.rank := by
    have hbij : b₀.support.card = J.card := Finset.card_bij
      (fun x _ ↦ x.1) (fun x hx ↦ (b.mem_support_leviBase_iff hJ hCompl).mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, P.self_mem_leviSet hy⟩,
        (b.mem_support_leviBase_iff hJ hCompl).mpr hy, rfl⟩)
    have hJc : J.card + 1 = b.support.card := Finset.card_erase_add_one i₀.2
    rw [Fintype.card_coe]; omega
  let e₀ : b₀.support ≃ (Fin s₁.rank ⊕ Fin s₂.rank) :=
    (Equiv.ofBijective g' ((Fintype.bijective_iff_injective_and_card g').mpr
      ⟨g'.injective, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        hcard_b₀]⟩)).symm
  let ep : b₀.support ≃ (b₁.prod b₂).support :=
    (e₀.trans (Equiv.sumCongr e₁.symm e₂.symm)).trans (b₁.prodSupportEquiv b₂)
  have heqv : (P.subsystem hΨ hCompl).Equiv (P₁.prod P₂) := by
    refine b₀.equivOfCartanMatrixEq (b₁.prod b₂) ep fun x y ↦ ?_
    obtain ⟨a, rfl⟩ := e₀.symm.surjective x
    obtain ⟨c, rfl⟩ := e₀.symm.surjective y
    have hpr := congrFun (congrFun (b₁.cartanMatrixIn_prod_reindex b₂ ℤ)
      (Equiv.sumCongr e₁.symm e₂.symm a)) (Equiv.sumCongr e₁.symm e₂.symm c)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at hpr
    have hlhs : (b₁.prod b₂).cartanMatrix (ep (e₀.symm a)) (ep (e₀.symm c)) =
        Matrix.fromBlocks (b₁.cartanMatrixIn ℤ) 0 0 (b₂.cartanMatrixIn ℤ)
          (Equiv.sumCongr e₁.symm e₂.symm a) (Equiv.sumCongr e₁.symm e₂.symm c) := by
      simpa only [ep, Equiv.trans_apply, Equiv.apply_symm_apply, RootPairing.Base.cartanMatrix]
        using hpr
    rw [hlhs]
    have hbm : b₀.cartanMatrix (e₀.symm a) (e₀.symm c) =
        b.cartanMatrix (e.symm (g a)) (e.symm (g c)) := by
      change (b.leviBase hJ hCompl).cartanMatrix (g' a) (g' c) =
        b.cartanMatrix (e.symm (g a)) (e.symm (g c))
      exact b.leviBase_cartanMatrix_apply hJ hCompl (g' a) (g' c)
    rw [hbm, he (e.symm (g a)) (e.symm (g c)), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hC a c]
    rcases a with a | a <;> rcases c with c | c
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁]
      simpa only [Equiv.apply_symm_apply] using he₁ (e₁.symm a) (e₁.symm c)
    · rfl
    · rfl
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂]
      simpa only [Equiv.apply_symm_apply] using he₂ (e₂.symm a) (e₂.symm c)
  have hnc0 : (P.leviSet ↑J).ncard = s₁.numRoots + s₂.numRoots := by
    have hcard_eq : Nat.card (P.leviSet ↑J) =
        Nat.card (Fin s₁.numRoots ⊕ Fin s₂.numRoots) := Nat.card_congr heqv.indexEquiv
    rw [← Nat.card_coe_set_eq (P.leviSet ↑J), hcard_eq, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  have htot := h3.two_mul_ncard_pos_add_ncard_zero
  exact ⟨by omega, ⟨heqv⟩⟩

private lemma cartanD4_A3 (a c : Fin 3) :
    CartanMatrix.D 4 (![2, 1, 3] a) (![2, 1, 3] c) = CartanMatrix.A 3 a c := by
  rw [CartanMatrix.D_four, CartanMatrix.A_three]
  fin_cases a <;> fin_cases c <;> decide

private lemma cartanE6_D5_0 (a c : Fin 5) :
    CartanMatrix.E 6 (![5, 4, 3, 2, 1] a) (![5, 4, 3, 2, 1] c) = CartanMatrix.D 5 a c := by
  rw [CartanMatrix.E_six_eq]
  fin_cases a <;> fin_cases c <;> decide

private lemma cartanE6_D5_5 (a c : Fin 5) :
    CartanMatrix.E 6 (![0, 2, 3, 4, 1] a) (![0, 2, 3, 4, 1] c) = CartanMatrix.D 5 a c := by
  rw [CartanMatrix.E_six_eq]
  fin_cases a <;> fin_cases c <;> decide

private lemma cartanE7_E6 (a c : Fin 6) :
    CartanMatrix.E 7 (![0, 1, 2, 3, 4, 5] a) (![0, 1, 2, 3, 4, 5] c) =
      CartanMatrix.E 6 a c := by
  rw [CartanMatrix.E_seven_eq, CartanMatrix.E_six_eq]
  fin_cases a <;> fin_cases c <;> decide

private lemma cartanD_shift_eq {n : ℕ} (hn : 5 ≤ n) (a c : Fin (n - 1)) :
    CartanMatrix.D n ⟨a.1 + 1, by omega⟩ ⟨c.1 + 1, by omega⟩ =
      CartanMatrix.D (n - 1) a c := by
  rw [cartanD_apply, cartanD_apply]
  have ha := a.isLt; have hc := c.isLt
  simp only [Fin.ext_iff]
  split_ifs <;> omega

private lemma cartanD_prefix_A {n : ℕ} (hn : 4 ≤ n) (a c : Fin (n - 1)) :
    CartanMatrix.D n ⟨a.1, by omega⟩ ⟨c.1, by omega⟩ = CartanMatrix.A (n - 1) a c := by
  rw [cartanD_apply, cartanA_apply]
  have ha := a.isLt; have hc := c.isLt
  simp only [Fin.ext_iff]
  split_ifs <;> omega

private lemma cartanD_swap_A {n : ℕ} (hn : 4 ≤ n) (a c : Fin (n - 1))
    (gNat : ℕ → ℕ) (hg : ∀ x < n - 1, (x + 1 = n - 1 ∧ gNat x = n - 1) ∨
      (x + 1 < n - 1 ∧ gNat x = x)) :
    CartanMatrix.D n ⟨gNat a.1, by
      rcases hg a.1 a.isLt with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩
      ⟨gNat c.1, by rcases hg c.1 c.isLt with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩ =
      CartanMatrix.A (n - 1) a c := by
  rw [cartanD_apply, cartanA_apply]
  simp only [Fin.ext_iff]
  have ha := a.isLt; have hc := c.isLt
  rcases hg a.1 ha with ⟨_, ha1⟩ | ⟨_, ha1⟩ <;>
    rcases hg c.1 hc with ⟨_, hc1⟩ | ⟨_, hc1⟩
  · simp [ha1, hc1]; split_ifs <;> omega
  · simp [ha1, hc1]; split_ifs <;> omega
  · simp [ha1, hc1]; split_ifs <;> omega
  · simp [ha1, hc1]; split_ifs <;> omega

/-- **Complete Classification of 3-Gradings (Figure 1, Section 3):**
Every nontrivial 3-grading `(Φneg, Φzero, Φpos)` on a finite irreducible reduced crystallographic
root system over a characteristic-zero field matches one of the seven families of Figure 1:
* **rectangular**: `A_{p+q-1} → A_{p-1} × A_{q-1}` with `|Φ₁| = p * q`,
* **odd quadratic**: `Bₙ → B_{n-1}` with `|Φ₁| = 2n - 1` (`B₁ = A₁` for `n = 2`),
* **hermitian**: `Cₙ → A_{n-1}` with `|Φ₁| = n(n+1)/2`,
* **even quadratic**: `Dₙ → D_{n-1}` with `|Φ₁| = 2(n-1)` (`D₃ = A₃` for `n = 4`),
* **alternating**: `Dₙ → A_{n-1}` with `|Φ₁| = n(n-1)/2`,
* **bi-Cayley**: `E₆ → D₅` with `|Φ₁| = 16`,
* **Albert**: `E₇ → E₆` with `|Φ₁| = 27`,
while types `E₈`, `F₄`, and `G₂` admit no nontrivial `3`-gradings. -/
theorem threeGrading_classification [Finite ι] {P : RootPairing ι R M N}
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (b₀ : P.Base) {Φneg Φzero Φpos : Set ι} (h3 : IsThreeGrading P Φneg Φzero Φpos)
    (hne : Φpos.Nonempty) :
    have hΨ := h3.zero_isAddClosed.isReflectionClosed h3.zero_isSymmetricSet
    have hCompl := P.isPerfectCompl_subrootSpan_subcorootSpan Φzero
    let P₀ := P.subsystem hΨ hCompl
    match TauCeti.classifiedDynkinType b₀ with
    | .A n => ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q = n + 1 ∧ Φpos.ncard = p * q ∧
        ((n = 1 ∧ Φzero = ∅) ∨
         (2 ≤ n ∧ (p = 1 ∨ q = 1) ∧ ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.A (n - 1))) ∨
         (∃ hp2 : 2 ≤ p, ∃ hq2 : 2 ≤ q,
           let P₁ := TauCeti.rootPairingBaseChange R
             ((TauCeti.DynkinType.A (p - 1)).rationalRootSystem
               (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hp2)))
             ((TauCeti.DynkinType.A (p - 1)).toLinearMap_rationalRootSystem
               (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hp2)))
           let P₂ := TauCeti.rootPairingBaseChange R
             ((TauCeti.DynkinType.A (q - 1)).rationalRootSystem
               (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hq2)))
             ((TauCeti.DynkinType.A (q - 1)).toLinearMap_rationalRootSystem
               (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hq2)))
           Nonempty (P₀.Equiv (P₁.prod P₂))))
    | .B n => Φpos.ncard = 2 * n - 1 ∧
        ((n = 2 ∧ ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.A 1)) ∨
         (3 ≤ n ∧ ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.B (n - 1))))
    | .C n => Φpos.ncard = n * (n + 1) / 2 ∧
        ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.A (n - 1))
    | .D n =>
        (Φpos.ncard = 2 * (n - 1) ∧
          ((n = 4 ∧ ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.A 3)) ∨
           (5 ≤ n ∧ ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.D (n - 1))))) ∨
        (Φpos.ncard = n * (n - 1) / 2 ∧
          ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.A (n - 1)))
    | .E6 => Φpos.ncard = 16 ∧ ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ (.D 5)
    | .E7 => Φpos.ncard = 27 ∧ ∃ b₁ : P₀.Base, TauCeti.HasCartanType P₀ b₁ .E6
    | .E8 => False
    | .F4 => False
    | .G2 => False := by
  classical
  have : Nonempty ι := ⟨hne.some⟩
  obtain ⟨q, b, i₀, _, hq_eq, _, hmark, hq_fc⟩ :=
    exists_minusculeCoweight_of_isThreeGrading h3 hne
  have h0_levi : Φzero = P.leviSet ((b.support : Set ι) \ {i₀.1}) := by
    have hzero : Φzero = (threeGradingOfCoweight P q).2.1 :=
      (congrArg (fun x ↦ x.2.1) hq_eq).symm
    rw [hzero, hq_fc]; exact threeGradingOfCoweight_fundamentalCoweight_zero_eq_leviSet b i₀
  have hval := TauCeti.valid_classifiedDynkinType b
  have hct := TauCeti.hasCartanType_classifiedDynkinType b
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff b _).mp hct
  have hcard_b : b.support.card = (TauCeti.classifiedDynkinType b).rank := hct.card_support
  have hcard_P : Nat.card ι = (TauCeti.classifiedDynkinType b).numRoots :=
    natCard_eq_numRoots_of_hasCartanType b hval hct
  have hm := affineMarks_eq_dynkinHighestRootMark hval e he (e i₀)
  simp only [Equiv.symm_apply_apply] at hm
  have hcomin : IsCominusculeNode (TauCeti.classifiedDynkinType b) (e i₀) :=
    (isCominusculeNode_iff _ _).mpr (hm.symm.trans hmark)
  rw [b₀.classifiedDynkinType_eq_classifiedDynkinType b]
  generalize ht_eq : TauCeti.classifiedDynkinType b = t at hval hct e he hcard_b hcard_P hcomin
  cases t with
  | A n =>
    have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp hval
    have hk_lt : (e i₀).1 < n := by simp [TauCeti.DynkinType.rank_A]
    let p : ℕ := (e i₀).1 + 1; let q' : ℕ := n - (e i₀).1
    have hnumA : (TauCeti.DynkinType.A n).numRoots = n * (n + 1) :=
      TauCeti.DynkinType.numRoots_A n
    by_cases hn1 : n = 1
    · have hp1 : p = 1 := by omega
      have hq1 : q' = 1 := by omega
      have h0emp : Φzero = ∅ := by
        have hdiff : (b.support : Set ι) \ {i₀.1} = ∅ := by
          ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and, Classical.not_not]
          exact fun hx ↦ Finset.card_le_one.mp
            (by rw [hcard_b, TauCeti.DynkinType.rank_A, hn1]) x hx i₀.1 i₀.2
        rw [h0_levi, hdiff, P.leviSet_empty]
      have htot := h3.two_mul_ncard_pos_add_ncard_zero
      rw [h0emp, Set.ncard_empty, hcard_P, hnumA, hn1] at htot
      exact ⟨p, q', by omega, by omega, by omega, by rw [hp1, hq1]; omega, .inl ⟨hn1, h0emp⟩⟩
    · by_cases hside : (e i₀).1 = 0 ∨ (e i₀).1 + 1 = n
      · let g : Fin (TauCeti.DynkinType.A (n - 1)).rank → Fin (TauCeti.DynkinType.A n).rank :=
          fun a ↦ ⟨if (e i₀).1 = 0 then a.1 + 1 else a.1, by
            have := a.isLt; simp only [TauCeti.DynkinType.rank_A] at this ⊢; split_ifs <;> omega⟩
        obtain ⟨hnc, hb₁⟩ := levi_single_branch h3 b i₀ h0_levi
          (TauCeti.DynkinType.valid_A.mpr (by omega)) hcard_b e he g
          (fun a c h ↦ Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [g] at hv; split_ifs at hv <;> omega))
          (fun a h ↦ by
            have hv := congrArg Fin.val h; dsimp [g] at hv
            have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha
            have h0lt : (e i₀).1 < (TauCeti.DynkinType.A n).rank := (e i₀).isLt
            simp only [TauCeti.DynkinType.rank_A] at h0lt
            rcases hside with hs | hs <;> split_ifs at hv <;> omega)
          (by simp only [TauCeti.DynkinType.rank_A]; omega)
          (fun a c ↦ by
            simp only [TauCeti.DynkinType.cartanMatrix_A]
            have ha := a.isLt; have hc := c.isLt
            simp only [TauCeti.DynkinType.rank_A] at ha hc
            change CartanMatrix.A n ⟨(g a).1, by
                have := (g a).isLt; simp only [TauCeti.DynkinType.rank_A] at this; exact this⟩
              ⟨(g c).1, by
                have := (g c).isLt; simp only [TauCeti.DynkinType.rank_A] at this; exact this⟩ =
              CartanMatrix.A (n - 1) ⟨a.1, ha⟩ ⟨c.1, hc⟩
            rw [cartanA_apply, cartanA_apply]
            have hga : (g a).1 = if (e i₀).1 = 0 then a.1 + 1 else a.1 := rfl
            have hgc : (g c).1 = if (e i₀).1 = 0 then c.1 + 1 else c.1 := rfl
            simp only [Fin.ext_iff, hga, hgc]; split_ifs <;> omega)
          (m := p * q') (by
            rw [hcard_P, TauCeti.DynkinType.numRoots_A, hnumA]; rcases hside with hs | hs
            · have hp1 : p = 1 := by omega
              have hqn : q' = n := by omega
              rw [hp1, hqn]
              zify [hn]; ring
            · have hq1 : q' = 1 := by omega
              have hpn : p = n := by omega
              rw [hq1, hpn]
              zify [hn]; ring)
        exact ⟨p, q', by omega, by omega, by omega, hnc, .inr (.inl ⟨by omega, by omega, hb₁⟩)⟩
      · have hp2 : 2 ≤ p := by omega
        have hq2 : 2 ≤ q' := by omega
        let g : Fin (TauCeti.DynkinType.A (p - 1)).rank ⊕
            Fin (TauCeti.DynkinType.A (q' - 1)).rank → Fin (TauCeti.DynkinType.A n).rank
          | .inl a => ⟨a.1, by
              have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha ⊢; omega⟩
          | .inr c => ⟨(e i₀).1 + 1 + c.1, by
              have hc := c.isLt; simp only [TauCeti.DynkinType.rank_A] at hc ⊢; omega⟩
        obtain ⟨hnc, heqv⟩ := levi_prod_branch h3 b i₀ h0_levi
          (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hp2))
          (TauCeti.DynkinType.valid_A.mpr (Nat.le_sub_of_add_le hq2))
          hcard_b e he g
          (fun a c h ↦ by
            rcases a with a | a <;> rcases c with c | c <;>
              have hv := congrArg Fin.val h <;> dsimp [g] at hv
            · exact congrArg Sum.inl (Fin.ext hv)
            · have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha; omega
            · have hc := c.isLt; simp only [TauCeti.DynkinType.rank_A] at hc; omega
            · exact congrArg Sum.inr (Fin.ext (by omega)))
          (fun a h ↦ by
            have hv := congrArg Fin.val h
            rcases a with a | a <;> dsimp [g] at hv <;>
              have ha := a.isLt <;> simp only [TauCeti.DynkinType.rank_A] at ha <;> omega)
          (by simp only [TauCeti.DynkinType.rank_A]; omega)
          (fun a c ↦ by
            simp only [TauCeti.DynkinType.cartanMatrix_A]
            rcases a with a | a <;> rcases c with c | c
            · have ha := a.isLt; have hc := c.isLt
              simp only [TauCeti.DynkinType.rank_A] at ha hc
              change CartanMatrix.A n ⟨a.1, _⟩ ⟨c.1, _⟩ =
                CartanMatrix.A (p - 1) ⟨a.1, ha⟩ ⟨c.1, hc⟩
              rw [cartanA_apply, cartanA_apply]; simp only [Fin.ext_iff]
            · have ha := a.isLt; have hc := c.isLt
              simp only [TauCeti.DynkinType.rank_A] at ha hc
              change CartanMatrix.A n ⟨a.1, _⟩ ⟨(e i₀).1 + 1 + c.1, _⟩ = 0
              rw [cartanA_apply]; simp only [Fin.ext_iff]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            · have ha := a.isLt; have hc := c.isLt
              simp only [TauCeti.DynkinType.rank_A] at ha hc
              change CartanMatrix.A n ⟨(e i₀).1 + 1 + a.1, _⟩ ⟨c.1, _⟩ = 0
              rw [cartanA_apply]; simp only [Fin.ext_iff]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            · have ha := a.isLt; have hc := c.isLt
              simp only [TauCeti.DynkinType.rank_A] at ha hc
              change CartanMatrix.A n ⟨(e i₀).1 + 1 + a.1, _⟩ ⟨(e i₀).1 + 1 + c.1, _⟩ =
                CartanMatrix.A (q' - 1) ⟨a.1, ha⟩ ⟨c.1, hc⟩
              rw [cartanA_apply, cartanA_apply]; simp only [Fin.ext_iff]
              split_ifs <;> omega)
          (m := p * q') (by
            rw [hcard_P, hnumA, TauCeti.DynkinType.numRoots_A, TauCeti.DynkinType.numRoots_A]
            zify [show 1 ≤ p by omega, show 1 ≤ q' by omega, show 1 ≤ n by omega]
            have : (n : ℤ) = (p : ℤ) + q' - 1 := by omega
            nlinarith)
        exact ⟨p, q', by omega, by omega, by omega, hnc, .inr (.inr ⟨hp2, hq2, heqv⟩)⟩
  | B n =>
    have hn : 2 ≤ n := TauCeti.DynkinType.valid_B.mp hval
    have hk0 : (e i₀).1 = 0 := (isCominusculeNode_B_iff _).mp hcomin
    by_cases hn2 : n = 2
    · subst hn2
      obtain ⟨hnc, hb₁⟩ := levi_single_branch (s := .A 1) h3 b i₀ h0_levi
        (TauCeti.DynkinType.valid_A.mpr (by decide)) hcard_b e he
        (fun a ↦ ⟨a.1 + 1, by
          have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha
          simp only [TauCeti.DynkinType.rank_B]; omega⟩)
        (fun a c h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun a h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
        (by simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_B])
        (fun a c ↦ by
          simp only [TauCeti.DynkinType.cartanMatrix_B, TauCeti.DynkinType.cartanMatrix_A]
          have ha := a.isLt; have hc := c.isLt
          simp only [TauCeti.DynkinType.rank_A] at ha hc
          have h1 : a.1 = 0 := by omega
          have h2 : c.1 = 0 := by omega
          change CartanMatrix.B 2 ⟨a.1 + 1, _⟩ ⟨c.1 + 1, _⟩ =
            CartanMatrix.A 1 ⟨a.1, ha⟩ ⟨c.1, hc⟩
          rw [cartanB_apply, cartanA_apply]; simp [h1, h2])
        (m := 3) (by
          rw [hcard_P, TauCeti.DynkinType.numRoots_B, TauCeti.DynkinType.numRoots_A]
          norm_num)
      exact ⟨hnc, .inl ⟨rfl, hb₁⟩⟩
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨hnc, hb₁⟩ := levi_single_branch (s := .B (n - 1)) h3 b i₀ h0_levi
        (TauCeti.DynkinType.valid_B.mpr (by omega)) hcard_b e he
        (fun a ↦ ⟨a.1 + 1, by
          have ha := a.isLt; simp only [TauCeti.DynkinType.rank_B] at ha ⊢; omega⟩)
        (fun a c h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun a h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
        (by simp only [TauCeti.DynkinType.rank_B]; omega)
        (fun a c ↦ by
          simp only [TauCeti.DynkinType.cartanMatrix_B]
          have ha := a.isLt; have hc := c.isLt
          simp only [TauCeti.DynkinType.rank_B] at ha hc
          change CartanMatrix.B n ⟨a.1 + 1, _⟩ ⟨c.1 + 1, _⟩ =
            CartanMatrix.B (n - 1) ⟨a.1, ha⟩ ⟨c.1, hc⟩
          rw [cartanB_apply, cartanB_apply]
          simp only [Fin.ext_iff]; split_ifs <;> omega)
        (m := 2 * n - 1) (by
          rw [hcard_P, TauCeti.DynkinType.numRoots_B, TauCeti.DynkinType.numRoots_B]
          zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega]; ring)
      exact ⟨hnc, .inr ⟨hn3, hb₁⟩⟩
  | C n =>
    have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp hval
    have hkl : (e i₀).1 + 1 = n := (isCominusculeNode_C_iff _).mp hcomin
    refine levi_single_branch h3 b i₀ h0_levi (TauCeti.DynkinType.valid_A.mpr (by omega))
      hcard_b e he
      (fun a ↦ ⟨a.1, by
        have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha
        simp only [TauCeti.DynkinType.rank_C]; omega⟩)
      (fun a c h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun a h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv
        have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha; omega)
      (by simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_C]; omega)
      (fun a c ↦ by
        simp only [TauCeti.DynkinType.cartanMatrix_C, TauCeti.DynkinType.cartanMatrix_A]
        have ha := a.isLt; have hc := c.isLt
        simp only [TauCeti.DynkinType.rank_A] at ha hc
        change CartanMatrix.C n ⟨a.1, _⟩ ⟨c.1, _⟩ =
          CartanMatrix.A (n - 1) ⟨a.1, ha⟩ ⟨c.1, hc⟩
        rw [cartanC_apply, cartanA_apply]
        simp only [Fin.ext_iff]; split_ifs <;> omega)
      (m := n * (n + 1) / 2) ?_
    rw [hcard_P, TauCeti.DynkinType.numRoots_C, TauCeti.DynkinType.numRoots_A,
      show n - 1 + 1 = n by omega,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))]
    zify [show 1 ≤ n by omega]; ring
  | D n =>
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp hval
    rcases (isCominusculeNode_D_iff _).mp hcomin with hk0 | hk2 | hk1
    · left
      by_cases hn4 : n = 4
      · subst hn4
        obtain ⟨hnc, hb₁⟩ := levi_single_branch h3 b i₀ h0_levi
          (TauCeti.DynkinType.valid_A.mpr (by omega)) hcard_b e he
          (fun a : Fin 3 ↦ (![2, 1, 3] : Fin 3 → Fin 4) a)
          (fun a c h ↦ by fin_cases a <;> fin_cases c <;> simp_all)
          (fun a h ↦ by
            have hv := congrArg Fin.val h
            fin_cases a <;> dsimp at hv <;> omega)
          (by simp) (fun a c ↦ by
            rw [TauCeti.DynkinType.cartanMatrix_D, TauCeti.DynkinType.cartanMatrix_A]
            exact cartanD4_A3 a c)
          (m := 6) (by rw [hcard_P, TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_A])
        exact ⟨hnc, .inl ⟨rfl, hb₁⟩⟩
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨hnc, hb₁⟩ := levi_single_branch (s := .D (n - 1)) h3 b i₀ h0_levi
          (TauCeti.DynkinType.valid_D.mpr (by omega)) hcard_b e he
          (fun a ↦ ⟨a.1 + 1, by
            have ha := a.isLt; simp only [TauCeti.DynkinType.rank_D] at ha ⊢; omega⟩)
          (fun a c h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun a h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
          (by simp only [TauCeti.DynkinType.rank_D]; omega)
          (fun a c ↦ by
            simp only [TauCeti.DynkinType.cartanMatrix_D]
            exact cartanD_shift_eq hn5 ⟨a.1, a.isLt⟩ ⟨c.1, c.isLt⟩)
          (m := 2 * (n - 1)) (by
            rw [hcard_P, TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_D]
            zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n - 1 by omega]; ring)
        exact ⟨hnc, .inr ⟨hn5, hb₁⟩⟩
    · right
      let gNat : ℕ → ℕ := fun x ↦ if x + 1 = n - 1 then n - 1 else x
      have hg : ∀ x < n - 1, (x + 1 = n - 1 ∧ gNat x = n - 1) ∨ (x + 1 < n - 1 ∧ gNat x = x) :=
        fun x hx ↦ by
          dsimp [gNat]; split_ifs with h <;> [exact .inl ⟨h, rfl⟩; exact .inr ⟨by omega, rfl⟩]
      refine levi_single_branch h3 b i₀ h0_levi (TauCeti.DynkinType.valid_A.mpr (by omega))
        hcard_b e he
        (fun a ↦ ⟨gNat a.1, by
          have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha
          simp only [TauCeti.DynkinType.rank_D]
          rcases hg a.1 ha with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩)
        (fun a c h ↦ Fin.ext (by
          have hv := congrArg Fin.val h; dsimp at hv
          have ha := a.isLt; have hc := c.isLt
          simp only [TauCeti.DynkinType.rank_A] at ha hc
          rcases hg a.1 ha with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases hg c.1 hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
        (fun a h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv
          have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha
          rcases hg a.1 ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        (by simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_D]; omega)
        (fun a c ↦ by
          simp only [TauCeti.DynkinType.cartanMatrix_D, TauCeti.DynkinType.cartanMatrix_A]
          exact cartanD_swap_A hn ⟨a.1, a.isLt⟩ ⟨c.1, c.isLt⟩ gNat hg)
        (m := n * (n - 1) / 2) ?_
      rw [hcard_P, TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_A,
        show n - 1 + 1 = n by omega,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
      zify [show 1 ≤ n by omega]; ring
    · right
      refine levi_single_branch h3 b i₀ h0_levi (TauCeti.DynkinType.valid_A.mpr (by omega))
        hcard_b e he
        (fun a ↦ ⟨a.1, by
          have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha
          simp only [TauCeti.DynkinType.rank_D]; omega⟩)
        (fun a c h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun a h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv
          have ha := a.isLt; simp only [TauCeti.DynkinType.rank_A] at ha; omega)
        (by simp only [TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_D]; omega)
        (fun a c ↦ by
          simp only [TauCeti.DynkinType.cartanMatrix_D, TauCeti.DynkinType.cartanMatrix_A]
          exact cartanD_prefix_A hn ⟨a.1, a.isLt⟩ ⟨c.1, c.isLt⟩)
        (m := n * (n - 1) / 2) ?_
      rw [hcard_P, TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_A,
        show n - 1 + 1 = n by omega,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
      zify [show 1 ≤ n by omega]; ring
  | E6 =>
    rcases (isCominusculeNode_E6_iff _).mp hcomin with hk0 | hk5
    · exact levi_single_branch h3 b i₀ h0_levi (TauCeti.DynkinType.valid_D.mpr (by omega))
        hcard_b e he (fun a : Fin 5 ↦ (![5, 4, 3, 2, 1] : Fin 5 → Fin 6) a)
        (fun a c h ↦ by fin_cases a <;> fin_cases c <;> simp_all)
        (fun a h ↦ by
          have hv := congrArg Fin.val h
          fin_cases a <;> dsimp at hv <;> omega)
        (by simp) (fun a c ↦ by
          rw [TauCeti.DynkinType.cartanMatrix_E6, TauCeti.DynkinType.cartanMatrix_D]
          exact cartanE6_D5_0 a c)
        (m := 16) (by rw [hcard_P, TauCeti.DynkinType.numRoots_E6, TauCeti.DynkinType.numRoots_D])
    · exact levi_single_branch h3 b i₀ h0_levi (TauCeti.DynkinType.valid_D.mpr (by omega))
        hcard_b e he (fun a : Fin 5 ↦ (![0, 2, 3, 4, 1] : Fin 5 → Fin 6) a)
        (fun a c h ↦ by fin_cases a <;> fin_cases c <;> simp_all)
        (fun a h ↦ by
          have hv := congrArg Fin.val h
          fin_cases a <;> dsimp at hv <;> omega)
        (by simp) (fun a c ↦ by
          rw [TauCeti.DynkinType.cartanMatrix_E6, TauCeti.DynkinType.cartanMatrix_D]
          exact cartanE6_D5_5 a c)
        (m := 16) (by rw [hcard_P, TauCeti.DynkinType.numRoots_E6, TauCeti.DynkinType.numRoots_D])
  | E7 =>
    have hk6 : (e i₀).1 = 6 := (isCominusculeNode_E7_iff _).mp hcomin
    exact levi_single_branch h3 b i₀ h0_levi TauCeti.DynkinType.valid_E6
      hcard_b e he (fun a : Fin 6 ↦ (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 7) a)
      (fun a c h ↦ by fin_cases a <;> fin_cases c <;> simp_all)
      (fun a h ↦ by
        have hv := congrArg Fin.val h
        fin_cases a <;> dsimp at hv <;> omega)
      (by simp) (fun a c ↦ by
        rw [TauCeti.DynkinType.cartanMatrix_E7, TauCeti.DynkinType.cartanMatrix_E6]
        exact cartanE7_E6 a c)
      (m := 27) (by rw [hcard_P, TauCeti.DynkinType.numRoots_E7, TauCeti.DynkinType.numRoots_E6])
  | E8 => exact not_isCominusculeNode_E8 _ hcomin
  | F4 => exact not_isCominusculeNode_F4 _ hcomin
  | G2 => exact not_isCominusculeNode_G2 _ hcomin

end ThreeGradingClassification

end Papers.arxiv_2012_03933
