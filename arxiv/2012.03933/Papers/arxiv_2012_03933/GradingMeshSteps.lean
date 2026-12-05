module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2012_03933.BinaryDecompGraphs
public import Papers.arxiv_2012_03933.GradingMesh
public import Papers.arxiv_2012_03933.StronglyRegularModels
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import Papers.arxiv_2012_03933.HighestRootMarks
import Papers.arxiv_2012_03933.LieThreeGradings
import Papers.arxiv_2012_03933.RootBinaryDecompGraphs
import Papers.arxiv_2012_03933.RootLineSystems
import Papers.arxiv_2012_03933.ThreeGradingClassification
import Papers.arxiv_2012_03933.ThreeGradings
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

/-!
# Canonical Witnesses for Grading Mesh Arrows (`mkStep*`)

Constructs explicit `BinaryDecompStep` witnesses for every arrow family in the Section 3–4
grading mesh of Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model
Particles* (`arXiv:2012.03933`) and certifies their target nodes, weights, and graphs:

* `mkStepA` / `mkStepA_spec`: `Aₙ → Aₙ₋₁` (`weight = n`, graph `rookGraph 1 n`);
* `mkStepAProd` / `mkStepAProd_spec`: `A_{p+q-1} → A_{p-1} × A_{q-1}` (`weight = p * q`,
  graph `rookGraph p q`);
* `mkStepDQuad` / `mkStepDQuad_spec`: `Dₙ → Dₙ₋₁` (`D₄ → A₃`, `weight = 2(n-1)`, graph
  `cocktailPartyGraph (n - 1)`);
* `mkStepDAlt` / `mkStepDAlt_spec`: `Dₙ → Aₙ₋₁` (`weight = n(n-1)/2`, graph `triangularGraph n`);
* `mkStepE6` / `mkStepE6_spec`: `E₆ → D₅` (`weight = 16`, graph `clebschComplGraph`);
* `mkStepE7` / `mkStepE7_spec`: `E₇ → E₆` (`weight = 27`, graph `schlafliGraphᶜ`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph TauCeti.DynkinType

section CanonicalStepWitnesses

private noncomputable def mkCominusculeStep {t : TauCeti.DynkinType} (ht : t.Valid)
    (hsl : t.IsSimplyLaced) (k : Fin t.rank) (hk : IsCominusculeNode t k) :
    BinaryDecompStep :=
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let b := t.rationalBase ht
  let e : b.support ≃ Fin t.rank := (t.simpleSupportEquiv ht).symm
  have he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j) := fun i j ↦ by
    dsimp [b, e]
    rw [← t.cartanMatrix_rationalBase ht (e i) (e j), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  let i₀ : b.support := t.simpleSupportEquiv ht k
  have hk' : IsCominusculeNode t (e i₀) := by simpa [e, i₀] using hk
  let res := isThreeGrading_fundamentalCoweight_of_isCominusculeNode b ht e he i₀ hk'
  let g := threeGradingOfCoweight (t.rationalRootSystem ht) (fundamentalCoweight b i₀)
  have h3Q : IsThreeGrading (t.rationalRootSystem ht) g.1 g.2.1 g.2.2 := res.2.1
  have hne : g.2.2.Nonempty := res.2.2.1
  have h3 := (isThreeGrading_simplyConnected_iff_rational t ht g.1 g.2.1 g.2.2).mpr h3Q
  let ex := exists_zeroSubsystemMatch_of_isThreeGrading ht hsl h3 hne
  { src := t
    hvalid := ht
    hsl := hsl
    Φneg := g.1
    Φzero := g.2.1
    Φpos := g.2.2
    h3 := h3
    hne := hne
    dst := ex.choose
    hdst := ex.choose_spec }

private lemma mkCominusculeStep_pos {t : TauCeti.DynkinType} (ht : t.Valid)
    (hsl : t.IsSimplyLaced) (k : Fin t.rank) (hk : IsCominusculeNode t k) :
    (mkCominusculeStep ht hsl k hk).Φpos =
      {γ | TauCeti.PopovProof.rootCoord t ht γ k = 1} := by
  dsimp only [mkCominusculeStep]
  ext γ
  rw [threeGradingOfCoweight_snd_snd, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    toLinearMap_root_fundamentalCoweight, ← rootCoord_eq_rootCoefficients]
  simp

private lemma mkCominusculeStep_graph_iso {t : TauCeti.DynkinType} (ht : t.Valid)
    (hsl : t.IsSimplyLaced) (k : Fin t.rank) (hk : IsCominusculeNode t k)
    {V : Type*} {G : SimpleGraph V}
    (he : Nonempty (rootSubGraph t hsl ht
      {γ | TauCeti.PopovProof.rootCoord t ht γ k = 1} ≃g G)) :
    Nonempty ((mkCominusculeStep ht hsl k hk).graph ≃g G) := by
  let b := mkCominusculeStep ht hsl k hk
  have hno : ∀ x ∈ b.Φpos, ∀ y ∈ b.Φpos,
      y ≠ (t.simplyConnectedRootDatum ht).reflectionPerm x x := fun x hx y hy h ↦
    Set.disjoint_left.mp b.h3.disjoint_neg_pos ((b.h3.pos_iff_neg x).mp hx) (h ▸ hy)
  obtain ⟨e₁⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph t hsl ht b.Φpos hno
  obtain ⟨e₂⟩ := he
  let e : rootSubGraph t hsl ht b.Φpos ≃g G := by
    rw [mkCominusculeStep_pos ht hsl k hk]; exact e₂
  exact ⟨e₁.trans e⟩

private lemma weight_eq_card_of_graph_iso (b : BinaryDecompStep) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (he : Nonempty (b.graph ≃g G)) : b.weight = Fintype.card V := by
  have hno : ∀ x ∈ b.Φpos, ∀ y ∈ b.Φpos,
      y ≠ (b.src.simplyConnectedRootDatum b.hvalid).reflectionPerm x x := fun x hx y hy h ↦
    Set.disjoint_left.mp b.h3.disjoint_neg_pos ((b.h3.pos_iff_neg x).mp hx) (h ▸ hy)
  obtain ⟨e₁⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph b.src b.hsl b.hvalid b.Φpos hno
  obtain ⟨e₂⟩ := he
  rw [BinaryDecompStep.weight_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (e₁.symm.trans e₂).toEquiv, Nat.card_eq_fintype_card]

/-- Canonical `Aₙ → Aₙ₋₁` step (`2 ≤ n`, cominuscule node `0`). -/
noncomputable def mkStepA (n : ℕ) (hn : 2 ≤ n) : BinaryDecompStep :=
  let ht := TauCeti.DynkinType.valid_A.mpr (by omega : 1 ≤ n)
  let k : Fin (TauCeti.DynkinType.A n).rank := ⟨0, by simp [TauCeti.DynkinType.rank_A]; omega⟩
  mkCominusculeStep ht (TauCeti.DynkinType.isSimplyLaced_A n) k (isCominusculeNode_A k)

theorem mkStepA_spec (n : ℕ) (hn : 2 ≤ n) :
    (mkStepA n hn).src = .A n ∧ (mkStepA n hn).dst = .irred (.A (n - 1)) ∧
      (mkStepA n hn).weight = n ∧ Nonempty ((mkStepA n hn).graph ≃g rookGraph 1 n) := by
  let ht := TauCeti.DynkinType.valid_A.mpr (by omega : 1 ≤ n)
  let k : Fin (TauCeti.DynkinType.A n).rank := ⟨0, by simp [TauCeti.DynkinType.rank_A]; omega⟩
  have hk_val : k.1 = 0 := rfl
  have he : Nonempty ((mkStepA n hn).graph ≃g rookGraph 1 n) :=
    mkCominusculeStep_graph_iso ht (TauCeti.DynkinType.isSimplyLaced_A n) k
      (isCominusculeNode_A k) (by
        have h := rootSubGraph_A_iso_rookGraph n ht k
        rw [hk_val, zero_add, Nat.sub_zero] at h; exact h)
  have hw : (mkStepA n hn).weight = n := by
    rw [weight_eq_card_of_graph_iso (mkStepA n hn) he, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, one_mul]
  have hcls := binaryDecompStep_classification (mkStepA n hn)
  change (n = 1 ∧ (mkStepA n hn).dst = .empty ∧ (mkStepA n hn).weight = 1) ∨
      (2 ≤ n ∧ (mkStepA n hn).dst = .irred (.A (n - 1)) ∧ (mkStepA n hn).weight = n) ∨
      (2 ≤ n ∧ ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ p + q = n + 1 ∧
        (mkStepA n hn).dst = .prodA p q ∧ (mkStepA n hn).weight = p * q) at hcls
  rcases hcls with ⟨hn1, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, p, q, hp2, hpq, hsum, hdst, hw'⟩
  · omega
  · exact ⟨rfl, hdst, hw, he⟩
  · exfalso
    have hpq' : (p : ℤ) * q = n := by
      have : p * q = n := hw'.symm.trans hw; exact_mod_cast this
    zify [show 1 ≤ n by omega, show 2 ≤ p by omega, show 2 ≤ q by omega] at hsum hpq'
    nlinarith

/-- Canonical `A_{p+q-1} → A_{p-1} × A_{q-1}` step (`2 ≤ p ≤ q`, cominuscule node `p - 1`). -/
noncomputable def mkStepAProd (p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) : BinaryDecompStep :=
  let ht := TauCeti.DynkinType.valid_A.mpr (by omega : 1 ≤ p + q - 1)
  let k : Fin (TauCeti.DynkinType.A (p + q - 1)).rank :=
    ⟨p - 1, by simp [TauCeti.DynkinType.rank_A]; omega⟩
  mkCominusculeStep ht (TauCeti.DynkinType.isSimplyLaced_A _) k (isCominusculeNode_A k)

theorem mkStepAProd_spec (p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) :
    (mkStepAProd p q hp hpq).src = .A (p + q - 1) ∧
      (mkStepAProd p q hp hpq).dst = .prodA p q ∧
      (mkStepAProd p q hp hpq).weight = p * q ∧
      Nonempty ((mkStepAProd p q hp hpq).graph ≃g rookGraph p q) := by
  let ht := TauCeti.DynkinType.valid_A.mpr (by omega : 1 ≤ p + q - 1)
  let k : Fin (TauCeti.DynkinType.A (p + q - 1)).rank :=
    ⟨p - 1, by simp [TauCeti.DynkinType.rank_A]; omega⟩
  have hk_val : k.1 = p - 1 := rfl
  have he : Nonempty ((mkStepAProd p q hp hpq).graph ≃g rookGraph p q) :=
    mkCominusculeStep_graph_iso ht (TauCeti.DynkinType.isSimplyLaced_A _) k
      (isCominusculeNode_A k) (by
        have h := rootSubGraph_A_iso_rookGraph (p + q - 1) ht k
        rw [show k.1 + 1 = p by rw [hk_val]; omega,
          show (p + q - 1) - k.1 = q by rw [hk_val]; omega] at h
        exact h)
  have hw : (mkStepAProd p q hp hpq).weight = p * q := by
    rw [weight_eq_card_of_graph_iso (mkStepAProd p q hp hpq) he, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hgr := (mkStepAProd p q hp hpq).graph_classification
  change (p + q - 1 = 1 ∧ _ ∧ _) ∨
      (2 ≤ p + q - 1 ∧ _ ∧ Nonempty ((mkStepAProd p q hp hpq).graph ≃g rookGraph 1 _)) ∨
      (2 ≤ p + q - 1 ∧ ∃ p' q' : ℕ, 2 ≤ p' ∧ p' ≤ q' ∧ p' + q' = p + q - 1 + 1 ∧
        (mkStepAProd p q hp hpq).dst = .prodA p' q' ∧
        Nonempty ((mkStepAProd p q hp hpq).graph ≃g rookGraph p' q')) at hgr
  rcases hgr with ⟨h1, _, _⟩ | ⟨_, _, ⟨eR⟩⟩ | ⟨_, p', q', hp', hpq', hsum', hdst, ⟨eR⟩⟩
  · omega
  · exfalso
    have hcard := Fintype.card_congr (he.some.symm.trans eR).toEquiv
    simp only [Fintype.card_prod, Fintype.card_fin, one_mul] at hcard
    zify [show 2 ≤ p by omega, show 2 ≤ q by omega, show 1 ≤ p + q by omega] at hcard
    nlinarith
  · have hcard := Fintype.card_congr (he.some.symm.trans eR).toEquiv
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hsum_nat : p' + q' = p + q := by omega
    zify [show 2 ≤ p by omega, show 2 ≤ q by omega,
          show 2 ≤ p' by omega, show 2 ≤ q' by omega] at hcard hsum_nat hpq hpq'
    have hsq : ((p : ℤ) - q) ^ 2 = ((p' : ℤ) - q') ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;>
      have ⟨hp_eq, hq_eq⟩ : p = p' ∧ q = q' := ⟨by omega, by omega⟩
    · rw [← hp_eq, ← hq_eq] at hdst; exact ⟨rfl, hdst, hw, he⟩
    · rw [← hp_eq, ← hq_eq] at hdst; exact ⟨rfl, hdst, hw, he⟩

/-- Canonical `Dₙ → Dₙ₋₁` (or `D₄ → A₃`) quadratic step (`4 ≤ n`, cominuscule node `0`). -/
noncomputable def mkStepDQuad (n : ℕ) (hn : 4 ≤ n) : BinaryDecompStep :=
  let ht := TauCeti.DynkinType.valid_D.mpr hn
  let k : Fin (TauCeti.DynkinType.D n).rank := ⟨0, by simp [TauCeti.DynkinType.rank_D]; omega⟩
  mkCominusculeStep ht (TauCeti.DynkinType.isSimplyLaced_D n) k
    ((isCominusculeNode_D_iff k).mpr (.inl rfl))

theorem mkStepDQuad_spec (n : ℕ) (hn : 4 ≤ n) :
    (mkStepDQuad n hn).src = .D n ∧
      (mkStepDQuad n hn).dst = (if n = 4 then .irred (.A 3) else .irred (.D (n - 1))) ∧
      (mkStepDQuad n hn).weight = 2 * (n - 1) ∧
      Nonempty ((mkStepDQuad n hn).graph ≃g cocktailPartyGraph (n - 1)) := by
  let ht := TauCeti.DynkinType.valid_D.mpr hn
  let k : Fin (TauCeti.DynkinType.D n).rank := ⟨0, by simp [TauCeti.DynkinType.rank_D]; omega⟩
  have he : Nonempty ((mkStepDQuad n hn).graph ≃g cocktailPartyGraph (n - 1)) :=
    mkCominusculeStep_graph_iso ht (TauCeti.DynkinType.isSimplyLaced_D n) k
      ((isCominusculeNode_D_iff k).mpr (.inl rfl))
      (rootSubGraph_D_zero_iso_cocktailParty n ht)
  have hw : (mkStepDQuad n hn).weight = 2 * (n - 1) := by
    rw [weight_eq_card_of_graph_iso (mkStepDQuad n hn) he, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hcls := binaryDecompStep_classification (mkStepDQuad n hn)
  change (n = 4 ∧ (mkStepDQuad n hn).dst = .irred (.A 3) ∧ (mkStepDQuad n hn).weight = 6) ∨
      (5 ≤ n ∧ (mkStepDQuad n hn).dst = .irred (.D (n - 1)) ∧
        (mkStepDQuad n hn).weight = 2 * (n - 1)) ∨
      (5 ≤ n ∧ (mkStepDQuad n hn).dst = .irred (.A (n - 1)) ∧
        (mkStepDQuad n hn).weight = n * (n - 1) / 2) at hcls
  rcases hcls with ⟨rfl, hdst, _⟩ | ⟨hn5, hdst, _⟩ | ⟨hn5, _, hw'⟩
  · exact ⟨rfl, by simpa using hdst, hw, he⟩
  · exact ⟨rfl, by rw [ite_eq_right_iff.mpr (by omega)]; exact hdst, hw, he⟩
  · exfalso
    have h5 : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hn5
    have hEq : n * (n - 1) / 2 = 2 * (n - 1) := hw'.symm.trans hw
    omega

/-- Canonical `Dₙ → Aₙ₋₁` alternating step (`4 ≤ n`, cominuscule node `n - 1`). -/
noncomputable def mkStepDAlt (n : ℕ) (hn : 4 ≤ n) : BinaryDecompStep :=
  let ht := TauCeti.DynkinType.valid_D.mpr hn
  let k : Fin (TauCeti.DynkinType.D n).rank := ⟨n - 1, by simp [TauCeti.DynkinType.rank_D]; omega⟩
  mkCominusculeStep ht (TauCeti.DynkinType.isSimplyLaced_D n) k
    ((isCominusculeNode_D_iff k).mpr (.inr (.inr (by dsimp [k]; omega))))

theorem mkStepDAlt_spec (n : ℕ) (hn : 4 ≤ n) :
    (mkStepDAlt n hn).src = .D n ∧ (mkStepDAlt n hn).dst = .irred (.A (n - 1)) ∧
      (mkStepDAlt n hn).weight = n * (n - 1) / 2 ∧
      Nonempty ((mkStepDAlt n hn).graph ≃g triangularGraph n) := by
  let ht := TauCeti.DynkinType.valid_D.mpr hn
  let k : Fin (TauCeti.DynkinType.D n).rank := ⟨n - 1, by simp [TauCeti.DynkinType.rank_D]; omega⟩
  have he : Nonempty ((mkStepDAlt n hn).graph ≃g triangularGraph n) :=
    mkCominusculeStep_graph_iso ht (TauCeti.DynkinType.isSimplyLaced_D n) k
      ((isCominusculeNode_D_iff k).mpr (.inr (.inr (by dsimp [k]; omega))))
      (rootSubGraph_D_last_iso_triangular n ht)
  have hw : (mkStepDAlt n hn).weight = n * (n - 1) / 2 := by
    rw [weight_eq_card_of_graph_iso (mkStepDAlt n hn) he, Fintype.card_subtype]
    have hf : (Finset.univ.filter fun s : Finset (Fin n) ↦ s.card = 2) =
        Finset.powersetCard 2 Finset.univ := by ext s; simp
    rw [hf, Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right]
  have hcls := binaryDecompStep_classification (mkStepDAlt n hn)
  change (n = 4 ∧ (mkStepDAlt n hn).dst = .irred (.A 3) ∧ (mkStepDAlt n hn).weight = 6) ∨
      (5 ≤ n ∧ (mkStepDAlt n hn).dst = .irred (.D (n - 1)) ∧
        (mkStepDAlt n hn).weight = 2 * (n - 1)) ∨
      (5 ≤ n ∧ (mkStepDAlt n hn).dst = .irred (.A (n - 1)) ∧
        (mkStepDAlt n hn).weight = n * (n - 1) / 2) at hcls
  rcases hcls with ⟨rfl, hdst, _⟩ | ⟨hn5, _, hw'⟩ | ⟨hn5, hdst, _⟩
  · exact ⟨rfl, hdst, hw, he⟩
  · exfalso
    have h5 : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hn5
    have hEq : n * (n - 1) / 2 = 2 * (n - 1) := hw.symm.trans hw'
    omega
  · exact ⟨rfl, hdst, hw, he⟩

/-- Canonical `E₆ → D₅` bi-Cayley step (cominuscule node `5`). -/
noncomputable def mkStepE6 : BinaryDecompStep :=
  mkCominusculeStep valid_E6 isSimplyLaced_E6 ⟨5, by decide⟩
    ((isCominusculeNode_E6_iff _).mpr (.inr rfl))

theorem mkStepE6_spec :
    mkStepE6.src = .E6 ∧ mkStepE6.dst = .irred (.D 5) ∧ mkStepE6.weight = 16 ∧
      Nonempty (mkStepE6.graph ≃g clebschComplGraph) := by
  have he : Nonempty (mkStepE6.graph ≃g clebschComplGraph) :=
    mkCominusculeStep_graph_iso valid_E6 isSimplyLaced_E6 ⟨5, by decide⟩
      ((isCominusculeNode_E6_iff _).mpr (.inr rfl))
      (rootSubGraph_E6_iso_clebschCompl ⟨5, by decide⟩
        ((isCominusculeNode_E6_iff _).mpr (.inr rfl)))
  have hcls := binaryDecompStep_classification mkStepE6
  change mkStepE6.dst = .irred (.D 5) ∧ mkStepE6.weight = 16 at hcls
  exact ⟨rfl, hcls.1, hcls.2, he⟩

/-- Canonical `E₇ → E₆` Albert step (cominuscule node `6`). -/
noncomputable def mkStepE7 : BinaryDecompStep :=
  mkCominusculeStep valid_E7 isSimplyLaced_E7 ⟨6, by decide⟩
    ((isCominusculeNode_E7_iff _).mpr rfl)

theorem mkStepE7_spec :
    mkStepE7.src = .E7 ∧ mkStepE7.dst = .irred .E6 ∧ mkStepE7.weight = 27 ∧
      Nonempty (mkStepE7.graph ≃g schlafliGraphᶜ) := by
  have he : Nonempty (mkStepE7.graph ≃g schlafliGraphᶜ) :=
    mkCominusculeStep_graph_iso valid_E7 isSimplyLaced_E7 ⟨6, by decide⟩
      ((isCominusculeNode_E7_iff _).mpr rfl)
      (rootSubGraph_E7_iso_schlafliCompl ⟨6, by decide⟩ ((isCominusculeNode_E7_iff _).mpr rfl))
  have hcls := binaryDecompStep_classification mkStepE7
  change mkStepE7.dst = .irred .E6 ∧ mkStepE7.weight = 27 at hcls
  exact ⟨rfl, hcls.1, hcls.2, he⟩

end CanonicalStepWitnesses

end Papers.arxiv_2012_03933
