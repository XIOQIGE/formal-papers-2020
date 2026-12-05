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
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2012_03933.BinaryDecompGraphs
public import Papers.arxiv_2012_03933.E7LocalSubgraphChain
public import Papers.arxiv_2012_03933.GradingMesh
public import Papers.arxiv_2012_03933.GradingMeshSteps
public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.StronglyRegularModels
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-!
# The Exceptional Combinatorial Sequence (Theorem 4.1)

Formalizes Section 4 (Theorem 4.1) of Benjamin Nasmith's *An Exceptional Combinatorial Sequence
and Standard Model Particles* (`arXiv:2012.03933`):

* **All Four Local Sequences**: `localSeqA`, `localSeqDQuad`, `localSeqDAlt`, and
  `exceptionalSequence` (`localSeq_E_chain`);
* **Unextendibility**: `isLeftUnextendible_iff_head_E7` and `endNode_of_start_E7` (any
  right-unextendible nested sequence starting at `E₇` terminates in `A₁`, `A₁ × A₁`, or
  `A₁ × A₂`);
* **Theorem 4.1 (`theorem4_1_exceptional_sequence_unique`)**: uniqueness of
  `E₇ → E₆ → D₅ → A₄ → A₁ × A₂` (`27 → 16 → 10 → 6`) both among unextendible `IsLocalSequence`s
  and among unextendible `IsMaximalSequence`s, together with its graph chain
  `Schläfliᶜ → Clebschᶜ → T(5) → K₂ □ K₃` and terminal local subgraph `K₁ ⊔ K₂`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph TauCeti.DynkinType

section LocalAndMaximalSequences

/-- A non-empty sequence of `BinaryDecompStep`s is *nested* when each step has a non-empty
root subsystem `dst ≠ .empty` matching the next step's `src`. -/
def IsNestedSequence : List BinaryDecompStep → Prop
  | [] => False
  | [a] => a.dst ≠ .empty
  | a :: b :: rest => a.dst = .irred b.src ∧ IsNestedSequence (b :: rest)

/-- Left unextendibility: no nontrivial `BinaryDecompStep` has `dst = .irred head.src`. -/
def IsLeftUnextendible (seq : List BinaryDecompStep) : Prop :=
  match seq with
  | [] => False
  | a :: _ => ∀ step : BinaryDecompStep, step.dst ≠ .irred a.src

/-- Right unextendibility: the last node of `seq` is either `A₁` or a decomposable `prodA p q`,
so no further irreducible nontrivial binary decomposition with nonempty `0`-part extends it. -/
def IsRightUnextendible : List BinaryDecompStep → Prop
  | [] => False
  | [a] => a.dst = .irred (.A 1) ∨ ∃ p q : ℕ, a.dst = .prodA p q
  | _ :: b :: rest => IsRightUnextendible (b :: rest)

/-- Consecutive-step local subgraph condition: for every vertex `v` of `a.graph`,
`localSubgraph a.graph v ≃g b.graph`. -/
def IsLocalStep (a b : BinaryDecompStep) : Prop :=
  ∀ v, Nonempty (localSubgraph a.graph v ≃g b.graph)

/-- A nested sequence is a **local sequence** (Section 4) when every consecutive pair of arrows
satisfies `IsLocalStep a b`. -/
def IsLocalSequence : List BinaryDecompStep → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => IsLocalStep a b ∧ IsLocalSequence (b :: rest)

/-- Maximal-weight arrow at source `a.src`: `a.weight` attains the largest `|Φ₁|` among all
`BinaryDecompStep`s starting from `a.src`. -/
def IsMaximalStep (a : BinaryDecompStep) : Prop :=
  ∀ b : BinaryDecompStep, b.src = a.src → b.weight ≤ a.weight

/-- A sequence is a **maximal sequence** (Section 4) when every arrow in the sequence is a
maximal-weight arrow at its source (`IsMaximalStep`). -/
def IsMaximalSequence (seq : List BinaryDecompStep) : Prop :=
  seq ≠ [] ∧ ∀ a ∈ seq, IsMaximalStep a

lemma isLocalStep_of_models {a b : BinaryDecompStep} {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (ha : Nonempty (a.graph ≃g G₁)) (hb : Nonempty (b.graph ≃g G₂))
    (hloc : ∀ u : V₁, Nonempty (localSubgraph G₁ u ≃g G₂)) :
    IsLocalStep a b := by
  intro v
  obtain ⟨e₁⟩ := ha
  obtain ⟨e₂⟩ := hb
  obtain ⟨eloc⟩ := hloc (e₁ v)
  exact ⟨((localSubgraph_iso_of_iso e₁ v).trans eloc).trans e₂.symm⟩

private lemma rook_one_local_iso (n : ℕ) (hn : 3 ≤ n) (v : Fin 1 × Fin n) :
    Nonempty (localSubgraph (rookGraph 1 n) v ≃g rookGraph 1 (n - 1)) := by
  obtain ⟨e₁⟩ := localSubgraph_rookGraph_iso (p := 1) (q := n) (by decide) (by omega) v
  let e₂ : ((⊤ : SimpleGraph (Fin (1 - 1))) ⊕g (⊤ : SimpleGraph (Fin (n - 1)))) ≃g
      rookGraph 1 (n - 1) :=
    { toEquiv :=
        { toFun := fun
            | .inl i => Fin.elim0 i
            | .inr j => (0, j)
          invFun := fun (_, j) ↦ .inr j
          left_inv := fun
            | .inl i => Fin.elim0 i
            | .inr _ => rfl
          right_inv := fun (a, j) ↦ by rw [Fin.eq_zero a] }
      map_rel_iff' := by
        rintro (i | a) (j | b)
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact Fin.elim0 j
        · simp [SimpleGraph.sum_adj, rookGraph_adj] }
  exact ⟨e₁.trans e₂⟩

/-- **Local Sequence Family 1 (`⋯ → Aₙ → Aₙ₋₁ → ⋯ → A₂ → A₁`)**. -/
noncomputable def localSeqA : ∀ n : ℕ, 2 ≤ n → List BinaryDecompStep
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => [mkStepA 2 (by decide)]
  | n + 3, _ => mkStepA (n + 3) (by omega) :: localSeqA (n + 2) (by omega)

theorem localSeqA_spec : ∀ (n : ℕ) (hn : 2 ≤ n),
    IsNestedSequence (localSeqA n hn) ∧ IsLocalSequence (localSeqA n hn) ∧
      IsRightUnextendible (localSeqA n hn) ∧
      (localSeqA n hn).map (fun s ↦ (s.src, s.dst, s.weight)) =
        (List.range (n - 1)).map fun i ↦
          (.A (n - i), .irred (.A (n - i - 1)), n - i) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hn
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have hs := mkStepA_spec 2 (by decide)
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [localSeqA, IsNestedSequence, hs.2.1]
        · simp [localSeqA, IsLocalSequence]
        · simp [localSeqA, IsRightUnextendible, hs.2.1]
        · simp [localSeqA, hs.1, hs.2.1, hs.2.2]
      | succ r =>
        obtain ⟨hnest, hloc, hright, hmap⟩ := ih (by omega)
        have hs1 := mkStepA_spec (r + 3) (by omega)
        have hhead : ∃ b rest, localSeqA (r + 2) (by omega) = b :: rest ∧
            b.src = .A (r + 2) ∧ Nonempty (b.graph ≃g rookGraph 1 (r + 2)) := by
          cases r with
          | zero => exact ⟨mkStepA 2 (by decide), [], rfl, (mkStepA_spec 2 (by decide)).1,
              (mkStepA_spec 2 (by decide)).2.2.2⟩
          | succ r' =>
            exact ⟨mkStepA (r' + 3) (by omega), localSeqA (r' + 2) (by omega), rfl,
              (mkStepA_spec (r' + 3) (by omega)).1,
              (mkStepA_spec (r' + 3) (by omega)).2.2.2⟩
        rcases hhead with ⟨b, rest, heq, hb_src, hb_gr⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [localSeqA]; rw [heq]; refine ⟨hs1.2.1.trans ?_, heq ▸ hnest⟩
          rw [hb_src]; rfl
        · dsimp [localSeqA]; rw [heq]; refine ⟨?_, heq ▸ hloc⟩
          exact isLocalStep_of_models hs1.2.2.2 hb_gr (rook_one_local_iso (r + 3) (by omega))
        · dsimp [localSeqA]; rw [heq]; dsimp only [IsRightUnextendible]; rw [← heq]; exact hright
        · dsimp [localSeqA]
          rw [List.map_cons, hs1.1, hs1.2.1, hs1.2.2.1, hmap]
          have hsub : r + 3 - 1 = (r + 2 - 1) + 1 := by omega
          rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
          refine congrArg₂ List.cons (by simp) (List.map_congr_left fun i hi ↦ ?_)
          have hi' : i < r + 1 := by simp only [List.mem_range] at hi; omega
          simp only [Function.comp_apply, show r + 2 - i = r + 3 - (i + 1) by omega]

/-- **Local Sequence Family 2 (`⋯ → Dₙ → Dₙ₋₁ → ⋯ → D₄ → A₃ → A₁ × A₁`)**. -/
noncomputable def localSeqDQuad : ∀ n : ℕ, 4 ≤ n → List BinaryDecompStep
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, hn => by omega
  | 3, hn => by omega
  | 4, _ => [mkStepDQuad 4 (by decide), mkStepAProd 2 2 (by decide) (by decide)]
  | n + 5, _ => mkStepDQuad (n + 5) (by omega) :: localSeqDQuad (n + 4) (by omega)

theorem localSeqDQuad_spec : ∀ (n : ℕ) (hn : 4 ≤ n),
    IsNestedSequence (localSeqDQuad n hn) ∧ IsLocalSequence (localSeqDQuad n hn) ∧
      IsRightUnextendible (localSeqDQuad n hn) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hn
    match m with
    | 0 | 1 | 2 => omega
    | 3 =>
      have hs4 := mkStepDQuad_spec 4 (by decide)
      have hsA := mkStepAProd_spec 2 2 (by decide) (by decide)
      refine ⟨?_, ?_, ?_⟩
      · simp [localSeqDQuad, IsNestedSequence, hs4.2.1, hsA.1, hsA.2.1]
      · simp only [localSeqDQuad, IsLocalSequence, and_true]
        exact isLocalStep_of_models hs4.2.2.2 hsA.2.2.2 fun v ↦
          ⟨(localSubgraph_iso_of_iso cocktailPartyGraph_three_iso_triangular.some v).trans
            (localSubgraph_triangularGraph_iso (n := 4) _).some⟩
      · simp [localSeqDQuad, IsRightUnextendible, hsA.2.1]
    | r + 4 =>
      obtain ⟨hnest, hloc, hright⟩ := ih (by omega)
      have hs := mkStepDQuad_spec (r + 5) (by omega)
      have hhead : ∃ b rest, localSeqDQuad (r + 4) (by omega) = b :: rest ∧
          b.src = .D (r + 4) ∧
          Nonempty (b.graph ≃g cocktailPartyGraph (r + 4 - 1)) := by
        cases r with
        | zero =>
          exact ⟨mkStepDQuad 4 (by decide), [mkStepAProd 2 2 (by decide) (by decide)], rfl,
            (mkStepDQuad_spec 4 (by decide)).1, (mkStepDQuad_spec 4 (by decide)).2.2.2⟩
        | succ r' =>
          exact ⟨mkStepDQuad (r' + 5) (by omega), localSeqDQuad (r' + 4) (by omega), rfl,
            (mkStepDQuad_spec (r' + 5) (by omega)).1,
            (mkStepDQuad_spec (r' + 5) (by omega)).2.2.2⟩
      rcases hhead with ⟨b, rest, heq, hb_src, hb_gr⟩
      refine ⟨?_, ?_, ?_⟩
      · dsimp [localSeqDQuad]; rw [heq]; refine ⟨?_, heq ▸ hnest⟩
        rw [hs.2.1, ite_eq_right_iff.mpr (by omega), hb_src]; rfl
      · dsimp [localSeqDQuad]; rw [heq]; refine ⟨?_, heq ▸ hloc⟩
        exact isLocalStep_of_models hs.2.2.2 hb_gr fun v ↦ by
          simpa [show r + 5 - 1 - 1 = r + 4 - 1 by omega] using
            localSubgraph_cocktailPartyGraph_iso (m := r + 5 - 1) (by omega) v
      · dsimp [localSeqDQuad]; rw [heq]; dsimp only [IsRightUnextendible]
        rw [← heq]; exact hright

/-- **Local Sequence Family 3 (`Dₙ → Aₙ₋₁ → A₁ × Aₙ₋₃`, `n ≥ 4`)**. -/
noncomputable def localSeqDAlt (n : ℕ) (hn : 4 ≤ n) : List BinaryDecompStep :=
  [mkStepDAlt n hn, mkStepAProd 2 (n - 2) (by decide) (by omega)]

theorem localSeqDAlt_spec (n : ℕ) (hn : 4 ≤ n) :
    IsNestedSequence (localSeqDAlt n hn) ∧ IsLocalSequence (localSeqDAlt n hn) ∧
      IsRightUnextendible (localSeqDAlt n hn) ∧
      (localSeqDAlt n hn).map (fun s ↦ (s.src, s.dst, s.weight)) =
        [(.D n, .irred (.A (n - 1)), n * (n - 1) / 2),
         (.A (n - 1), .prodA 2 (n - 2), 2 * (n - 2))] := by
  have hsD := mkStepDAlt_spec n hn
  have hsA := mkStepAProd_spec 2 (n - 2) (by decide) (by omega)
  have hsum : 2 + (n - 2) - 1 = n - 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [localSeqDAlt, IsNestedSequence, hsD.2.1, hsA.1, hsum, hsA.2.1]
  · simp only [localSeqDAlt, IsLocalSequence, and_true]
    exact isLocalStep_of_models hsD.2.2.2 hsA.2.2.2 fun v ↦
      localSubgraph_triangularGraph_iso v
  · simp [localSeqDAlt, IsRightUnextendible, hsA.2.1]
  · simp [localSeqDAlt, hsD.1, hsD.2.1, hsD.2.2.1, hsA.1, hsA.2.1, hsA.2.2.1, hsum]

/-- **The Exceptional Sequence (`E₇ → E₆ → D₅ → A₄ → A₁ × A₂`)** (Local Sequence Family 4). -/
noncomputable def exceptionalSequence : List BinaryDecompStep :=
  [mkStepE7, mkStepE6, mkStepDAlt 5 (by decide), mkStepAProd 2 3 (by decide) (by decide)]

theorem localSeq_E_chain :
    IsNestedSequence exceptionalSequence ∧ IsLocalSequence exceptionalSequence ∧
      IsMaximalSequence exceptionalSequence ∧
      IsLeftUnextendible exceptionalSequence ∧ IsRightUnextendible exceptionalSequence ∧
      exceptionalSequence.map (fun s ↦ (s.src, s.dst, s.weight)) =
        [(.E7, .irred .E6, 27),
         (.E6, .irred (.D 5), 16),
         (.D 5, .irred (.A 4), 10),
         (.A 4, .prodA 2 3, 6)] := by
  have h7 := mkStepE7_spec
  have h6 := mkStepE6_spec
  have h5 := mkStepDAlt_spec 5 (by decide)
  have h4 := mkStepAProd_spec 2 3 (by decide) (by decide)
  have hmax : ∀ a ∈ exceptionalSequence, IsMaximalStep a := by
    intro a ha b hb
    simp only [exceptionalSequence, List.mem_cons, List.not_mem_nil, or_false] at ha
    have hcls := binaryDecompStep_classification b
    rcases ha with rfl | rfl | rfl | rfl
    · have hb' : b.src = .E7 := hb.trans h7.1
      revert hcls; rw [hb']; rintro ⟨_, hw⟩; rw [hw, h7.2.2.1]
    · have hb' : b.src = .E6 := hb.trans h6.1
      revert hcls; rw [hb']; rintro ⟨_, hw⟩; rw [hw, h6.2.2.1]
    · have hb' : b.src = .D 5 := hb.trans h5.1
      rw [h5.2.2.1]; revert hcls; rw [hb']
      rintro (⟨h4', _, _⟩ | ⟨_, _, hw⟩ | ⟨_, _, hw⟩)
      · omega
      · rw [hw]; norm_num
      · rw [hw]
    · have hb' : b.src = .A 4 := hb.trans h4.1
      rw [h4.2.2.1]; revert hcls; rw [hb']
      rintro (⟨h1, _, _⟩ | ⟨_, _, hw⟩ | ⟨_, p, q, hp2, hpq, hsum, _, hw⟩)
      · omega
      · omega
      · rw [hw]; have hp_eq : p = 2 := by omega
        have hq_eq : q = 3 := by omega
        rw [hp_eq, hq_eq]
  refine ⟨?_, ?_, ⟨by simp [exceptionalSequence], hmax⟩, ?_, ?_, ?_⟩
  · simp [exceptionalSequence, IsNestedSequence, h7.2.1, h6.1, h6.2.1, h5.1, h5.2.1,
      h4.1, h4.2.1]
  · refine ⟨isLocalStep_of_models h7.2.2.2 h6.2.2.2 localSubgraph_schlafliCompl_iso, ?_, ?_, ?_⟩
    · exact isLocalStep_of_models h6.2.2.2 h5.2.2.2 localSubgraph_clebschComplGraph_iso
    · exact isLocalStep_of_models h5.2.2.2 h4.2.2.2 localSubgraph_triangularGraph_iso
    · trivial
  · simp only [exceptionalSequence, IsLeftUnextendible, h7.1]
    exact not_exists_zero_E7
  · simp [exceptionalSequence, IsRightUnextendible, h4.2.1]
  · simp [exceptionalSequence, h7.1, h7.2.1, h7.2.2.1, h6.1, h6.2.1, h6.2.2.1,
      h5.1, h5.2.1, h5.2.2.1, h4.1, h4.2.1, h4.2.2.1]

/-- **Left unextendibility characterization (Section 4)**: a non-empty sequence is
left-unextendible if and only if its leading root system is `E₇`. -/
theorem isLeftUnextendible_iff_head_E7 {a : BinaryDecompStep} {rest : List BinaryDecompStep} :
    IsLeftUnextendible (a :: rest) ↔ a.src = .E7 := by
  constructor
  · intro hleft
    have hcls := binaryDecompStep_classification a
    have hv := a.hvalid
    revert hcls
    cases hsrc : a.src with
    | E7 => intro _; rfl
    | A n =>
      intro _
      have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp (hsrc ▸ hv)
      have hs := mkStepA_spec (n + 1) (by omega)
      exact absurd (by rw [hs.2.1, hsrc]; rfl) (hleft (mkStepA (n + 1) (by omega)))
    | D n =>
      intro _
      have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp (hsrc ▸ hv)
      have hs := mkStepDQuad_spec (n + 1) (by omega)
      have hdst : (mkStepDQuad (n + 1) (by omega)).dst = .irred (.D n) := by
        rw [hs.2.1, ite_eq_right_iff.mpr (by omega)]; simp
      exact absurd (by rw [hdst, hsrc]) (hleft (mkStepDQuad (n + 1) (by omega)))
    | E6 =>
      intro _
      exact absurd (by rw [mkStepE7_spec.2.1, hsrc]) (hleft mkStepE7)
    | E8 | B _ | C _ | F4 | G2 => exact False.elim
  · intro hE7 step
    rw [hE7]; exact not_exists_zero_E7 step

/-- Any right-unextendible nested sequence starting from `E₇` must terminate in `A₁`,
`A₁ × A₁`, or `A₁ × A₂` (`main.tex` Sec. 4). -/
theorem endNode_of_start_E7 :
    ∀ (seq : List BinaryDecompStep), IsNestedSequence seq → IsRightUnextendible seq →
      (∀ h : seq ≠ [], (seq.head h).src = .E7) →
      ∃ b ∈ seq, b.dst = .irred (.A 1) ∨ b.dst = .prodA 2 2 ∨ b.dst = .prodA 2 3 := by
  have hreach : ∀ (seq : List BinaryDecompStep), IsNestedSequence seq →
      IsRightUnextendible seq →
      (∀ h : seq ≠ [], (seq.head h).src = .E7 ∨ (seq.head h).src = .E6 ∨
        (seq.head h).src = .D 5 ∨ (seq.head h).src = .D 4 ∨
        (seq.head h).src = .A 4 ∨ (seq.head h).src = .A 3 ∨ (seq.head h).src = .A 2) →
      ∃ b ∈ seq, b.dst = .irred (.A 1) ∨ b.dst = .prodA 2 2 ∨ b.dst = .prodA 2 3 := by
    intro seq
    induction seq with
    | nil => intro hn; exact False.elim hn
    | cons a rest ih =>
      intro hnest hright hhead
      have hcls := binaryDecompStep_classification a
      have ha_src := hhead (by simp)
      simp only [List.head_cons] at ha_src
      cases rest with
      | nil =>
        rcases hright with h1 | ⟨p, q, hpq⟩
        · exact ⟨a, by simp, .inl h1⟩
        · revert hcls
          rcases ha_src with h | h | h | h | h | h | h <;> rw [h]
          · rintro ⟨hdst, _⟩; rw [hdst] at hpq; cases hpq
          · rintro ⟨hdst, _⟩; rw [hdst] at hpq; cases hpq
          · rintro (⟨h4, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, hdst, _⟩) <;>
              [omega; rw [hdst] at hpq; rw [hdst] at hpq] <;> cases hpq
          · rintro (⟨_, hdst, _⟩ | ⟨h5, _, _⟩ | ⟨h5, _, _⟩)
            · rw [hdst] at hpq; cases hpq
            · omega
            · omega
          · rintro (⟨h1, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, p', q', hp2, hpq', hsum, hdst, _⟩)
            · omega
            · rw [hdst] at hpq; cases hpq
            · have hp2' : p' = 2 := by omega
              have hq3' : q' = 3 := by omega
              rw [hp2', hq3'] at hdst; exact ⟨a, by simp, .inr (.inr hdst)⟩
          · rintro (⟨h1, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, p', q', hp2, hpq', hsum, hdst, _⟩)
            · omega
            · rw [hdst] at hpq; cases hpq
            · have hp2' : p' = 2 := by omega
              have hq2' : q' = 2 := by omega
              rw [hp2', hq2'] at hdst; exact ⟨a, by simp, .inr (.inl hdst)⟩
          · rintro (⟨h1, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, p', q', hp2, hpq', hsum, hdst, _⟩)
            · omega
            · rw [hdst] at hpq; cases hpq
            · omega
      | cons b rest' =>
        have hstep := hnest.1
        have hnest' := hnest.2
        have hnext : b.src = .E7 ∨ b.src = .E6 ∨ b.src = .D 5 ∨ b.src = .D 4 ∨
            b.src = .A 4 ∨ b.src = .A 3 ∨ b.src = .A 2 := by
          revert hcls
          rcases ha_src with h | h | h | h | h | h | h <;> rw [h]
          · rintro ⟨hdst, _⟩; rw [hdst] at hstep
            injection hstep with hs; exact .inr (.inl hs.symm)
          · rintro ⟨hdst, _⟩; rw [hdst] at hstep
            injection hstep with hs; exact .inr (.inr (.inl hs.symm))
          · rintro (⟨h4, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, hdst, _⟩)
            · omega
            · rw [hdst] at hstep; injection hstep with hs
              exact .inr (.inr (.inr (.inl hs.symm)))
            · rw [hdst] at hstep; injection hstep with hs
              exact .inr (.inr (.inr (.inr (.inl hs.symm))))
          · rintro (⟨_, hdst, _⟩ | ⟨h5, _, _⟩ | ⟨h5, _, _⟩) <;> [skip; omega; omega]
            rw [hdst] at hstep; injection hstep with hs
            exact .inr (.inr (.inr (.inr (.inr (.inl hs.symm)))))
          · rintro (⟨h1, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, p', q', _, _, _, hdst, _⟩)
            · omega
            · rw [hdst] at hstep; injection hstep with hs
              exact .inr (.inr (.inr (.inr (.inr (.inl hs.symm)))))
            · rw [hdst] at hstep; cases hstep
          · rintro (⟨h1, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, p', q', _, _, _, hdst, _⟩)
            · omega
            · rw [hdst] at hstep; injection hstep with hs
              exact .inr (.inr (.inr (.inr (.inr (.inr hs.symm)))))
            · rw [hdst] at hstep; cases hstep
          · rintro (⟨h1, _, _⟩ | ⟨_, hdst, _⟩ | ⟨_, p', q', _, _, _, hdst, _⟩)
            · omega
            · rw [hdst] at hstep; injection hstep with hs
              exfalso
              have hclsb := binaryDecompStep_classification b
              revert hclsb; rw [hs.symm]
              rintro (⟨_, hdstb, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩) <;> [skip; omega; omega]
              cases rest' with
              | nil => exact hnest' hdstb
              | cons c rest'' =>
                dsimp only [IsNestedSequence] at hnest'
                rw [hdstb] at hnest'; cases hnest'.1
            · rw [hdst] at hstep; cases hstep
        obtain ⟨b0, hb0, hp⟩ := ih hnest' hright (fun _ ↦ hnext)
        exact ⟨b0, List.mem_cons_of_mem a hb0, hp⟩
  intro seq hnest hright hhead
  exact hreach seq hnest hright (fun h ↦ .inl (hhead h))

private lemma eq_of_isLocalStep_card {a b : BinaryDecompStep}
    (hloc : IsLocalStep a b) {V₁ V₂ V₃ : Type*} [Fintype V₂] [Fintype V₃]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (ha : Nonempty (a.graph ≃g G₁)) (hb : Nonempty (b.graph ≃g G₃))
    (v₁ : V₁) (hloc1 : Nonempty (localSubgraph G₁ v₁ ≃g G₂))
    (hne : Fintype.card V₂ ≠ Fintype.card V₃) : False := by
  obtain ⟨e₁⟩ := ha
  obtain ⟨e₂⟩ := hb
  obtain ⟨eloc⟩ := hloc (e₁.symm v₁)
  obtain ⟨el1⟩ := hloc1
  have h1 := localSubgraph_iso_of_iso e₁ (e₁.symm v₁)
  rw [e₁.apply_symm_apply] at h1
  have heq : Nonempty (G₂ ≃g G₃) := ⟨el1.symm.trans (h1.symm.trans (eloc.trans e₂))⟩
  exact hne (Fintype.card_congr heq.some.toEquiv)

private lemma step_E7_dst {b : BinaryDecompStep} (hb : b.src = .E7) :
    b.dst = .irred .E6 ∧ b.weight = 27 := by
  have h := binaryDecompStep_classification b; revert h; rw [hb]; exact id

private lemma step_E6_dst {b : BinaryDecompStep} (hb : b.src = .E6) :
    b.dst = .irred (.D 5) ∧ b.weight = 16 ∧ Nonempty (b.graph ≃g clebschComplGraph) := by
  have h1 := binaryDecompStep_classification b
  have h2 := b.graph_classification
  rcases b with ⟨src, hval, hsl, Φneg, Φzero, Φpos, h3, hne, dst, hdst⟩
  dsimp only at hb h1 h2 ⊢; subst hb
  exact ⟨h1.1, h1.2, h2.2⟩

private lemma step_D5_graph_cls {b : BinaryDecompStep} (hb : b.src = .D 5) :
    (b.dst = .irred (.D 4) ∧ b.weight = 8 ∧
      Nonempty (b.graph ≃g cocktailPartyGraph 4)) ∨
    (b.dst = .irred (.A 4) ∧ b.weight = 10 ∧
      Nonempty (b.graph ≃g triangularGraph 5)) := by
  have h1 := binaryDecompStep_classification b
  have h2 := b.graph_classification
  rcases b with ⟨src, hval, hsl, Φneg, Φzero, Φpos, h3, hne, dst, hdst⟩
  dsimp only at hb h1 h2 ⊢; subst hb
  rcases h1 with ⟨h4, _, _⟩ | ⟨_, hdst1, hw1⟩ | ⟨_, hdst1, hw1⟩
  · omega
  · rcases h2 with ⟨h4', _, _⟩ | ⟨_, hdst2, heC⟩ | ⟨_, hdst2, _⟩
    · omega
    · exact .inl ⟨hdst1, by simpa using hw1, heC⟩
    · exfalso; rw [hdst1] at hdst2; cases hdst2
  · rcases h2 with ⟨h4', _, _⟩ | ⟨_, hdst2, _⟩ | ⟨_, hdst2, heT⟩
    · omega
    · exfalso; rw [hdst1] at hdst2; cases hdst2
    · exact .inr ⟨hdst1, by simpa using hw1, heT⟩

private lemma step_A4_graph_cls {b : BinaryDecompStep} (hb : b.src = .A 4) :
    (b.dst = .irred (.A 3) ∧ b.weight = 4 ∧ Nonempty (b.graph ≃g rookGraph 1 4)) ∨
    (b.dst = .prodA 2 3 ∧ b.weight = 6 ∧ Nonempty (b.graph ≃g rookGraph 2 3)) := by
  have h1 := binaryDecompStep_classification b
  have h2 := b.graph_classification
  rcases b with ⟨src, hval, hsl, Φneg, Φzero, Φpos, h3, hne, dst, hdst⟩
  dsimp only at hb h1 h2 ⊢; subst hb
  rcases h1 with ⟨h1', _, _⟩ | ⟨_, hdst1, hw1⟩ | ⟨_, p, q, hp2, hpq, hsum, hdst1, hw1⟩
  · omega
  · rcases h2 with ⟨h1', _, _⟩ | ⟨_, hdst2, he14⟩ | ⟨_, p', q', _, _, _, hdst2, _⟩
    · omega
    · exact .inl ⟨hdst1, hw1, he14⟩
    · exfalso; rw [hdst1] at hdst2; cases hdst2
  · rcases h2 with ⟨h1', _, _⟩ | ⟨_, hdst2, _⟩ | ⟨_, p', q', hp', hpq', hsum', hdst2, he23⟩
    · omega
    · exfalso; rw [hdst1] at hdst2; cases hdst2
    · have hp_eq : p = 2 := by omega
      have hq_eq : q = 3 := by omega
      have hp'_eq : p' = 2 := by omega
      have hq'_eq : q' = 3 := by omega
      rw [hp_eq, hq_eq] at hdst1 hw1
      rw [hp'_eq, hq'_eq] at he23
      exact .inr ⟨hdst1, hw1, he23⟩

private lemma isLocalSequence_of_E7 : ∀ (seq : List BinaryDecompStep),
    IsNestedSequence seq → IsLeftUnextendible seq → IsRightUnextendible seq →
    IsLocalSequence seq →
    seq.map (fun s ↦ (s.src, s.dst, s.weight)) =
      [(.E7, .irred .E6, 27), (.E6, .irred (.D 5), 16),
       (.D 5, .irred (.A 4), 10), (.A 4, .prodA 2 3, 6)] := by
  have hz2 : ClebschVert := ⟨fun _ ↦ false, by decide⟩
  have hz3 : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 1}, by decide⟩
  have hcard_T5 : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by
    rw [Fintype.card_subtype]
    have hf : (Finset.univ.filter fun s : Finset (Fin 5) ↦ s.card = 2) =
        Finset.powersetCard 2 Finset.univ := by ext s; simp
    rw [hf, Finset.card_powersetCard, Finset.card_fin]; decide
  have hcard_CP4 : Fintype.card (Fin 4 × Bool) = 8 := by decide
  have hcard_R23 : Fintype.card (Fin 2 × Fin 3) = 6 := by decide
  have hcard_R14 : Fintype.card (Fin 1 × Fin 4) = 4 := by decide
  rintro (_ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, rest⟩⟩⟩⟩) hnest hleft hright hloc
  · exact False.elim hnest
  · exfalso
    have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    rcases hright with h | ⟨p, q, h⟩ <;> rw [hs1.1] at h <;> cases h
  · exfalso
    have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    have hs2_src : s2.src = .E6 := by
      have := hnest.1; rw [hs1.1] at this; injection this with h; exact h.symm
    have hs2 := step_E6_dst hs2_src
    rcases hright with h | ⟨p, q, h⟩ <;> rw [hs2.1] at h <;> cases h
  · exfalso
    have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    have hs2_src : s2.src = .E6 := by
      have := hnest.1; rw [hs1.1] at this; injection this with h; exact h.symm
    have hs2 := step_E6_dst hs2_src
    have hs3_src : s3.src = .D 5 := by
      have := hnest.2.1; rw [hs2.1] at this; injection this with h; exact h.symm
    rcases step_D5_graph_cls hs3_src with ⟨hdst3, _, heC⟩ | ⟨hdst3, _, _⟩
    · exact eq_of_isLocalStep_card hloc.2.1 hs2.2.2 heC hz2
        (localSubgraph_clebschComplGraph_iso hz2) (by rw [hcard_T5, hcard_CP4]; decide)
    · rcases hright with h | ⟨p, q, h⟩ <;> rw [hdst3] at h <;> cases h
  · have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    have hs1_src : s1.src = .E7 := isLeftUnextendible_iff_head_E7.mp hleft
    have hs2_src : s2.src = .E6 := by
      have := hnest.1; rw [hs1.1] at this; injection this with h; exact h.symm
    have hs2 := step_E6_dst hs2_src
    have hs3_src : s3.src = .D 5 := by
      have := hnest.2.1; rw [hs2.1] at this; injection this with h; exact h.symm
    have hd3 : s3.dst = .irred (.A 4) ∧ s3.weight = 10 ∧
        Nonempty (s3.graph ≃g triangularGraph 5) := by
      rcases step_D5_graph_cls hs3_src with ⟨_, _, heC⟩ | hA4
      · exact absurd (eq_of_isLocalStep_card hloc.2.1 hs2.2.2 heC hz2
          (localSubgraph_clebschComplGraph_iso hz2) (by rw [hcard_T5, hcard_CP4]; decide))
          False.elim
      · exact hA4
    have hs4_src : s4.src = .A 4 := by
      have := hnest.2.2.1; rw [hd3.1] at this; injection this with h; exact h.symm
    have hd4 : s4.dst = .prodA 2 3 ∧ s4.weight = 6 := by
      rcases step_A4_graph_cls hs4_src with ⟨_, _, he14⟩ | ⟨hdst4, hw4, _⟩
      · exact absurd (eq_of_isLocalStep_card hloc.2.2.1 hd3.2.2 he14 hz3
          (localSubgraph_triangularGraph_iso hz3) (by rw [hcard_R23, hcard_R14]; decide))
          False.elim
      · exact ⟨hdst4, hw4⟩
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons s5 _ =>
        exfalso; have := hnest.2.2.2.1; rw [hd4.1] at this; cases this
    subst hrest
    simp [hs1_src, hs1.1, hs1.2, hs2_src, hs2.1, hs2.2.1, hs3_src, hd3.1, hd3.2.1,
      hs4_src, hd4.1, hd4.2]

private lemma isMaximalSequence_of_E7 : ∀ (seq : List BinaryDecompStep),
    IsNestedSequence seq → IsLeftUnextendible seq → IsRightUnextendible seq →
    IsMaximalSequence seq →
    seq.map (fun s ↦ (s.src, s.dst, s.weight)) =
      [(.E7, .irred .E6, 27), (.E6, .irred (.D 5), 16),
       (.D 5, .irred (.A 4), 10), (.A 4, .prodA 2 3, 6)] := by
  rintro (_ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, rest⟩⟩⟩⟩) hnest hleft hright ⟨_, hmax⟩
  · exact False.elim hnest
  · exfalso
    have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    rcases hright with h | ⟨p, q, h⟩ <;> rw [hs1.1] at h <;> cases h
  · exfalso
    have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    have hs2_src : s2.src = .E6 := by
      have := hnest.1; rw [hs1.1] at this; injection this with h; exact h.symm
    have hs2 := step_E6_dst hs2_src
    rcases hright with h | ⟨p, q, h⟩ <;> rw [hs2.1] at h <;> cases h
  · exfalso
    have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    have hs2_src : s2.src = .E6 := by
      have := hnest.1; rw [hs1.1] at this; injection this with h; exact h.symm
    have hs2 := step_E6_dst hs2_src
    have hs3_src : s3.src = .D 5 := by
      have := hnest.2.1; rw [hs2.1] at this; injection this with h; exact h.symm
    have hge10 : 10 ≤ s3.weight := by
      have h := hmax s3 (by simp) (mkStepDAlt 5 (by decide))
        ((mkStepDAlt_spec 5 (by decide)).1.trans hs3_src.symm)
      rw [(mkStepDAlt_spec 5 (by decide)).2.2.1] at h; exact h
    have hcls3 := binaryDecompStep_classification s3
    revert hcls3; rw [hs3_src]
    rintro (⟨h4, _, _⟩ | ⟨_, _, hw3⟩ | ⟨_, hdst3, _⟩)
    · omega
    · omega
    · rcases hright with h | ⟨p, q, h⟩ <;> rw [hdst3] at h <;> cases h
  · have hs1 := step_E7_dst (isLeftUnextendible_iff_head_E7.mp hleft)
    have hs1_src : s1.src = .E7 := isLeftUnextendible_iff_head_E7.mp hleft
    have hs2_src : s2.src = .E6 := by
      have := hnest.1; rw [hs1.1] at this; injection this with h; exact h.symm
    have hs2 := step_E6_dst hs2_src
    have hs3_src : s3.src = .D 5 := by
      have := hnest.2.1; rw [hs2.1] at this; injection this with h; exact h.symm
    have hge10 : 10 ≤ s3.weight := by
      have h := hmax s3 (by simp) (mkStepDAlt 5 (by decide))
        ((mkStepDAlt_spec 5 (by decide)).1.trans hs3_src.symm)
      rw [(mkStepDAlt_spec 5 (by decide)).2.2.1] at h; exact h
    have hd3 : s3.dst = .irred (.A 4) ∧ s3.weight = 10 := by
      have hcls3 := binaryDecompStep_classification s3
      revert hcls3; rw [hs3_src]
      rintro (⟨h4, _, _⟩ | ⟨_, _, hw3⟩ | ⟨_, hdst3, hw3⟩)
      · omega
      · omega
      · exact ⟨hdst3, hw3⟩
    have hs4_src : s4.src = .A 4 := by
      have := hnest.2.2.1; rw [hd3.1] at this; injection this with h; exact h.symm
    have hge6 : 6 ≤ s4.weight := by
      have h := hmax s4 (by simp) (mkStepAProd 2 3 (by decide) (by decide))
        ((mkStepAProd_spec 2 3 (by decide) (by decide)).1.trans hs4_src.symm)
      rw [(mkStepAProd_spec 2 3 (by decide) (by decide)).2.2.1] at h; exact h
    have hd4 : s4.dst = .prodA 2 3 ∧ s4.weight = 6 := by
      have hcls4 := binaryDecompStep_classification s4
      revert hcls4; rw [hs4_src]
      rintro (⟨h1, _, _⟩ | ⟨_, _, hw4⟩ | ⟨_, p, q, hp2, hpq, hsum, hdst4, hw4⟩)
      · omega
      · omega
      · have hp_eq : p = 2 := by omega
        have hq_eq : q = 3 := by omega
        rw [hp_eq, hq_eq] at hdst4 hw4
        exact ⟨hdst4, hw4⟩
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons s5 _ =>
        exfalso; have := hnest.2.2.2.1; rw [hd4.1] at this; cases this
    subst hrest
    simp [hs1_src, hs1.1, hs1.2, hs2_src, hs2.1, hs2.2.1, hs3_src, hd3.1, hd3.2,
      hs4_src, hd4.1, hd4.2]

/-- **Theorem 4.1 (`arXiv:2012.03933`, Section 4):**
The exceptional sequence `E₇ → E₆ → D₅ → A₄ → A₁ × A₂` (`27 → 16 → 10 → 6`) is **both**:
1. the unique unextendible **local sequence**, and
2. the unique unextendible **maximal sequence**
of nested `3`-gradings / binary decompositions, realizing the local subgraph graph chain
`Schläfliᶜ → Clebschᶜ → T(5) → K₂ □ K₃` with final local subgraph `K₁ ⊔ K₂`. -/
theorem theorem4_1_exceptional_sequence_unique :
    (IsNestedSequence exceptionalSequence ∧ IsLocalSequence exceptionalSequence ∧
      IsMaximalSequence exceptionalSequence ∧
      IsLeftUnextendible exceptionalSequence ∧ IsRightUnextendible exceptionalSequence) ∧
    (∀ seq : List BinaryDecompStep,
      IsNestedSequence seq → IsLeftUnextendible seq → IsRightUnextendible seq →
      IsLocalSequence seq →
      seq.map (fun s ↦ (s.src, s.dst, s.weight)) =
        exceptionalSequence.map (fun s ↦ (s.src, s.dst, s.weight))) ∧
    (∀ seq : List BinaryDecompStep,
      IsNestedSequence seq → IsLeftUnextendible seq → IsRightUnextendible seq →
      IsMaximalSequence seq →
      seq.map (fun s ↦ (s.src, s.dst, s.weight)) =
        exceptionalSequence.map (fun s ↦ (s.src, s.dst, s.weight))) ∧
    (Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step1Roots) ≃g
      schlafliGraphᶜ) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step2Roots) ≃g
      clebschComplGraph) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step3Roots) ≃g
      triangularGraph 5) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step4Roots) ≃g
      rookGraph 2 3) ∧
    Nonempty (nonOrthGraph (rootLineImage .E7 isSimplyLaced_E7 valid_E7 e7Step5Roots) ≃g
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))))) := by
  refine ⟨⟨localSeq_E_chain.1, localSeq_E_chain.2.1, localSeq_E_chain.2.2.1,
      localSeq_E_chain.2.2.2.1, localSeq_E_chain.2.2.2.2.1⟩,
    fun seq h1 h2 h3 h4 ↦ (isLocalSequence_of_E7 seq h1 h2 h3 h4).trans
      localSeq_E_chain.2.2.2.2.2.symm,
    fun seq h1 h2 h3 h4 ↦ (isMaximalSequence_of_E7 seq h1 h2 h3 h4).trans
      localSeq_E_chain.2.2.2.2.2.symm,
    nonOrthGraph_e7Step_isos⟩

end LocalAndMaximalSequences

end Papers.arxiv_2012_03933
