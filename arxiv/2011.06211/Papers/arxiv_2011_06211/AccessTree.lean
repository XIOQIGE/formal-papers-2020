module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lewis Nkenyereye, S. M. Riazul Islam,
   Mahmud Hossain, M. Abdullah-Al-Wadud, Atif Alamri, "Fog based Secure Framework for Personal
   Health Records Systems", arXiv:2011.06211, https://arxiv.org/abs/2011.06211. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Monotone Access Structures and Threshold Access Trees

This module formalizes the access structures and threshold access trees of Section 3.3.2 of
Nkenyereye et al., *Fog based Secure Framework for Personal Health Records Systems*
(`arXiv:2011.06211`, `paper.md:101-112`), connecting directly to
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure` and
`Cslib.Crypto.Protocols.SecretSharing.Shamir`.

## Main definitions

* `Papers.arxiv_2011_06211.AccessTree`: threshold access trees with leaf attributes and internal
  `(k_x, num_x)` threshold gates indexed by unique sibling indices.
* `Papers.arxiv_2011_06211.AccessTree.WellFormed`: threshold bounds `1 ≤ k_x ≤ num_x` and unique
  sibling indices at every internal gate.
* `Papers.arxiv_2011_06211.AccessTree.Satisfies`: recursive policy satisfaction for an attribute
  set `S : Finset Attr`.
* `Papers.arxiv_2011_06211.AccessTree.toAccessStructure`: canonical upward-closed
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure` induced by an access tree.
* `Papers.arxiv_2011_06211.IsDownwardClosed`: the literal subset-reversed monotonicity clause
  printed in `paper.md:103` (`B ∈ 𝔸 ∧ C ⊆ B → C ∈ 𝔸`).
* `Papers.arxiv_2011_06211.gateShamirParams`: the `Shamir.Params` instance associated with any
  well-formed internal threshold gate over `ZMod p`.

## Main results

* `Papers.arxiv_2011_06211.AccessTree.satisfies_mono`: every access tree induces a monotone
  (upward-closed) access structure.
* `Papers.arxiv_2011_06211.AccessTree.satisfies_or_gate_iff` and `satisfies_and_gate_iff`:
  exact OR (`k_x = 1`) and AND (`k_x = num_x`) gate characterizations (`paper.md:109`).
* `Papers.arxiv_2011_06211.not_isDownwardClosed_of_wellFormed`: every satisfiable well-formed
  threshold access tree violates the literal downward-closed clause of `paper.md:103`.
* `Papers.arxiv_2011_06211.gateShamir_unauthorized_viewDist_eq` and
  `Papers.arxiv_2011_06211.gateShamir_unauthorized_mutualInfo_eq_zero`: information-theoretic
  privacy of fewer than `k_x` child shares at a threshold gate via `CslibFrontier` Shamir secrecy.
-/

public section

namespace Papers.arxiv_2011_06211

open Cslib.Crypto.Protocols.SecretSharing

/-- A threshold access tree (`paper.md:109`) whose leaves carry attributes `att(x) : Attr` and
whose internal nodes are threshold gates with threshold `k_x` and indexed children
`(index(z), child_z)`. -/
inductive AccessTree (Attr Idx : Type*) where
  /-- Leaf node representing a single attribute `attr` (implicit threshold `k_x = 1`). -/
  | leaf (attr : Attr)
  /-- Internal threshold gate with threshold `threshold` and indexed child subtrees `children`. -/
  | gate (threshold : ℕ) (children : List (Idx × AccessTree Attr Idx))

namespace AccessTree

variable {Attr Idx : Type*}

private theorem sizeOf_snd_lt_gate {k : ℕ}
    {children : List (Idx × AccessTree Attr Idx)} {c : Idx × AccessTree Attr Idx}
    (hc : c ∈ children) : sizeOf c.2 < sizeOf (AccessTree.gate k children) := by
  have h1 : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
  have h2 : sizeOf c.2 < sizeOf c := by cases c; simp
  simp only [AccessTree.gate.sizeOf_spec]
  omega

/-- Threshold value `k_x` of the root node (`1` for leaves, `k` for a `k`-of-`num_x` gate,
matching `paper.md:109`). -/
def thresholdValue : AccessTree Attr Idx → ℕ
  | .leaf _ => 1
  | .gate k _ => k

/-- Number of children `num_x` of the root node (`0` for leaves, `children.length` for gates). -/
def numChildren : AccessTree Attr Idx → ℕ
  | .leaf _ => 0
  | .gate _ children => children.length

/-- Structural well-formedness of an access tree: every internal node satisfies
`1 ≤ k_x ≤ num_x` (so the Shamir polynomial degree `d_x = k_x - 1` is well-defined and
interpolation succeeds on `k_x` children) and assigns distinct sibling indices `index(z)`. -/
def WellFormed : AccessTree Attr Idx → Prop
  | .leaf _ => True
  | .gate k children =>
      1 ≤ k ∧ k ≤ children.length ∧ (children.map Prod.fst).Nodup ∧
        ∀ c ∈ children, WellFormed c.2
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_gate ‹_›

/-- Every internal node assigns nonzero sibling indices (required for standard Shamir secrecy so
that `q_x(0) = q_{parent(x)}(index(x))` never evaluates directly at `0`). -/
def HasNonzeroIndices [Zero Idx] : AccessTree Attr Idx → Prop
  | .leaf _ => True
  | .gate _ children => ∀ c ∈ children, c.1 ≠ 0 ∧ HasNonzeroIndices c.2
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_gate ‹_›

/-- Recursive policy satisfaction: a leaf `attr` is satisfied by `S` iff `attr ∈ S`, and a gate
`gate k children` is satisfied iff at least `k` distinct children are satisfied by `S`. -/
def Satisfies (S : Finset Attr) : AccessTree Attr Idx → Prop
  | .leaf a => a ∈ S
  | .gate k children =>
      ∃ sub : Finset (Fin children.length),
        k ≤ sub.card ∧ ∀ i ∈ sub, Satisfies S (children.get i).2
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_gate (List.get_mem _ _)

/-- Satisfaction characterization at a leaf node. -/
@[simp]
theorem satisfies_leaf_iff (S : Finset Attr) (a : Attr) :
    (AccessTree.leaf (Idx := Idx) a).Satisfies S ↔ a ∈ S := by
  rw [Satisfies]

/-- Satisfaction characterization at a threshold gate. -/
theorem satisfies_gate_iff (S : Finset Attr) (k : ℕ)
    (children : List (Idx × AccessTree Attr Idx)) :
    (AccessTree.gate k children).Satisfies S ↔
      ∃ sub : Finset (Fin children.length),
        k ≤ sub.card ∧ ∀ i ∈ sub, (children.get i).2.Satisfies S := by
  rw [Satisfies]

/-- Well-formedness characterization at a leaf node. -/
@[simp]
theorem wellFormed_leaf (a : Attr) : (AccessTree.leaf (Idx := Idx) a).WellFormed := by
  rw [WellFormed]
  trivial

/-- Well-formedness characterization at a threshold gate. -/
theorem wellFormed_gate_iff (k : ℕ) (children : List (Idx × AccessTree Attr Idx)) :
    (AccessTree.gate k children).WellFormed ↔
      1 ≤ k ∧ k ≤ children.length ∧ (children.map Prod.fst).Nodup ∧
        ∀ c ∈ children, c.2.WellFormed := by
  rw [WellFormed]

/-- Nonzero-index characterization at a leaf node. -/
@[simp]
theorem hasNonzeroIndices_leaf [Zero Idx] (a : Attr) :
    (AccessTree.leaf (Idx := Idx) a).HasNonzeroIndices := by
  rw [HasNonzeroIndices]
  trivial

/-- Nonzero-index characterization at a threshold gate. -/
theorem hasNonzeroIndices_gate_iff [Zero Idx] (k : ℕ)
    (children : List (Idx × AccessTree Attr Idx)) :
    (AccessTree.gate k children).HasNonzeroIndices ↔
      ∀ c ∈ children, c.1 ≠ 0 ∧ c.2.HasNonzeroIndices := by
  rw [HasNonzeroIndices]

/-- Monotonicity (upward closure) of access-tree satisfaction: if `S₁ ⊆ S₂` and `S₁` satisfies
`t`, then `S₂` satisfies `t`. -/
theorem satisfies_mono {S₁ S₂ : Finset Attr} (hsub : S₁ ⊆ S₂) :
    ∀ t : AccessTree Attr Idx, t.Satisfies S₁ → t.Satisfies S₂
  | .leaf a, h => by
      rw [satisfies_leaf_iff] at h ⊢
      exact hsub h
  | .gate k children, h => by
      rw [satisfies_gate_iff] at h ⊢
      rcases h with ⟨sub, hcard, hmem⟩
      exact ⟨sub, hcard, fun i hi =>
        satisfies_mono hsub (children.get i).2 (hmem i hi)⟩
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_gate (List.get_mem _ _)

/-- No well-formed threshold access tree is satisfied by the empty attribute set. -/
theorem not_satisfies_empty_of_wellFormed :
    ∀ {t : AccessTree Attr Idx}, t.WellFormed → ¬ t.Satisfies ∅
  | .leaf a, _, h => by
      rw [satisfies_leaf_iff] at h
      exact Finset.notMem_empty a h
  | .gate k children, hwf, h => by
      rw [wellFormed_gate_iff] at hwf
      rw [satisfies_gate_iff] at h
      rcases h with ⟨sub, hcard, hmem⟩
      have hpos : 0 < sub.card := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hcard
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact not_satisfies_empty_of_wellFormed (hwf.2.2.2 _ (List.get_mem _ _)) (hmem i hi)
termination_by t => sizeOf t
decreasing_by exact sizeOf_snd_lt_gate (List.get_mem _ _)

/-- An OR gate (`k_x = 1`, `paper.md:109`) is satisfied iff at least one child is satisfied. -/
theorem satisfies_or_gate_iff (S : Finset Attr)
    (children : List (Idx × AccessTree Attr Idx)) :
    (AccessTree.gate 1 children).Satisfies S ↔ ∃ c ∈ children, c.2.Satisfies S := by
  rw [satisfies_gate_iff]
  constructor
  · rintro ⟨sub, hcard, hmem⟩
    have hpos : 0 < sub.card := lt_of_lt_of_le Nat.zero_lt_one hcard
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨children.get i, List.get_mem _ _, hmem i hi⟩
  · rintro ⟨c, hc, hsat⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    refine ⟨{i}, by simp, fun j hj => ?_⟩
    rw [Finset.mem_singleton.mp hj]
    exact hsat

/-- An AND gate (`k_x = num_x`, `paper.md:109`) is satisfied iff every child is satisfied. -/
theorem satisfies_and_gate_iff (S : Finset Attr)
    (children : List (Idx × AccessTree Attr Idx)) :
    (AccessTree.gate children.length children).Satisfies S ↔
      ∀ c ∈ children, c.2.Satisfies S := by
  rw [satisfies_gate_iff]
  constructor
  · rintro ⟨sub, hcard, hmem⟩ c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    have hle : sub.card ≤ Fintype.card (Fin children.length) := sub.card_le_univ
    have hge : Fintype.card (Fin children.length) ≤ sub.card := by
      simpa [Fintype.card_fin] using hcard
    have huniv : sub = Finset.univ := Finset.eq_univ_of_card sub (le_antisymm hle hge)
    exact hmem i (huniv ▸ Finset.mem_univ i)
  · intro hall
    refine ⟨Finset.univ, by simp, fun i _ => hall _ (List.get_mem _ _)⟩

/-- The canonical monotone `Cslib.Crypto.Protocols.SecretSharing.AccessStructure` induced by an
access tree `t`. -/
def toAccessStructure (t : AccessTree Attr Idx) : AccessStructure Attr where
  authorized S := t.Satisfies S
  mono _ _ hsub h := t.satisfies_mono hsub h

/-- Membership characterization for `AccessTree.toAccessStructure`. -/
theorem toAccessStructure_authorized_iff (t : AccessTree Attr Idx) (S : Finset Attr) :
    t.toAccessStructure.authorized S ↔ t.Satisfies S := by
  rfl

/-- Any subset of an unauthorized attribute set remains unauthorized for `t`. -/
theorem not_satisfies_of_subset (t : AccessTree Attr Idx) {S₁ S₂ : Finset Attr}
    (hsub : S₁ ⊆ S₂) (hnot : ¬ t.Satisfies S₂) : ¬ t.Satisfies S₁ :=
  t.toAccessStructure.not_authorized_of_subset hsub hnot

/-- A binary OR gate induces the union of its children's access structures. -/
theorem toAccessStructure_or_pair (i₁ i₂ : Idx) (t₁ t₂ : AccessTree Attr Idx) :
    (AccessTree.gate 1 [(i₁, t₁), (i₂, t₂)]).toAccessStructure =
      AccessStructure.union t₁.toAccessStructure t₂.toAccessStructure := by
  ext S
  simp [toAccessStructure_authorized_iff, satisfies_or_gate_iff]

/-- A binary AND gate induces the intersection of its children's access structures. -/
theorem toAccessStructure_and_pair (i₁ i₂ : Idx) (t₁ t₂ : AccessTree Attr Idx) :
    (AccessTree.gate 2 [(i₁, t₁), (i₂, t₂)]).toAccessStructure =
      AccessStructure.inter t₁.toAccessStructure t₂.toAccessStructure := by
  ext S
  have h := satisfies_and_gate_iff S [(i₁, t₁), (i₂, t₂)]
  simpa [toAccessStructure_authorized_iff] using h

end AccessTree

/-- The literal downward-closed monotonicity condition printed in Section 3.3.2 (`paper.md:103`):
`∀ B C, A B → C ⊆ B → A C` (reversing the standard upward-closure inclusion `B ⊆ C`). -/
def IsDownwardClosed {Attr : Type*} (A : Finset Attr → Prop) : Prop :=
  ∀ B C : Finset Attr, A B → C ⊆ B → A C

/-- Every well-formed threshold access tree that admits at least one authorized attribute set
fails the literal downward-closed monotonicity clause of `paper.md:103`. -/
theorem not_isDownwardClosed_of_wellFormed {Attr Idx : Type*} {t : AccessTree Attr Idx}
    (hwf : t.WellFormed) {B : Finset Attr} (hB : t.Satisfies B) :
    ¬ IsDownwardClosed t.Satisfies := by
  intro hdown
  exact AccessTree.not_satisfies_empty_of_wellFormed hwf (hdown B ∅ hB (Finset.empty_subset B))

section GateShamir

variable {p : ℕ} [Fact p.Prime] {Attr : Type*}

/-- The `Cslib.Crypto.Protocols.SecretSharing.Shamir.Params` instance for an internal `(k, n)`
threshold gate over `ZMod p` with distinct nonzero sibling indices. -/
def gateShamirParams (k : ℕ) (children : List (ZMod p × AccessTree Attr (ZMod p)))
    (hk1 : 1 ≤ k) (hkn : k ≤ children.length)
    (hnodup : (children.map Prod.fst).Nodup)
    (hnz : ∀ c ∈ children, c.1 ≠ 0) :
    Shamir.Params (ZMod p) (Fin children.length) where
  threshold := k - 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    omega
  point i := (children.get i).1
  point_injective := by
    intro i j hij
    have hget : (children.map Prod.fst)[i.1] = (children.map Prod.fst)[j.1] := by
      simpa using hij
    have hidx : i.1 = j.1 :=
      (List.Nodup.getElem_inj_iff hnodup).mp hget
    exact Fin.ext hidx
  point_nonzero i := hnz _ (List.get_mem _ _)

/-- A coalition of child indices is authorized in `gateShamirParams` iff its cardinality is at
least the gate threshold `k`. -/
theorem gateShamirParams_authorized_iff (k : ℕ)
    (children : List (ZMod p × AccessTree Attr (ZMod p)))
    (hk1 : 1 ≤ k) (hkn : k ≤ children.length)
    (hnodup : (children.map Prod.fst).Nodup)
    (hnz : ∀ c ∈ children, c.1 ≠ 0)
    (s : Finset (Fin children.length)) :
    Shamir.authorized (gateShamirParams k children hk1 hkn hnodup hnz) s ↔ k ≤ s.card := by
  change (k - 1) + 1 ≤ s.card ↔ k ≤ s.card
  omega

/-- Information-theoretic secrecy at a threshold gate: under uniform Shamir polynomial sharing
over `ZMod p`, any coalition `s` of strictly fewer than `k` children has a uniform view
distribution on `s → ZMod p`, independent of the gate secret (directly via
`Cslib.Crypto.Protocols.SecretSharing.shamirUniform_viewDist_eq`). -/
theorem gateShamir_unauthorized_viewDist_eq (k : ℕ)
    (children : List (ZMod p × AccessTree Attr (ZMod p)))
    (hk1 : 1 ≤ k) (hkn : k ≤ children.length)
    (hnodup : (children.map Prod.fst).Nodup)
    (hnz : ∀ c ∈ children, c.1 ≠ 0)
    {s : Finset (Fin children.length)} (hs : s.card < k) (secret : ZMod p) :
    (shamirUniformAccessScheme (gateShamirParams k children hk1 hkn hnodup hnz)).viewDist
        (Cslib.Probability.PMF.uniformOfFintype
          (Shamir.Randomness (gateShamirParams k children hk1 hkn hnodup hnz))) s secret =
      Cslib.Probability.PMF.uniformOfFintype (s → ZMod p) := by
  have hnot : ¬ (shamirUniformAccessScheme
      (gateShamirParams k children hk1 hkn hnodup hnz)).access.authorized s := by
    rw [shamirUniformAccessScheme_access, shamirAccessStructure_authorized_iff,
      gateShamirParams_authorized_iff]
    omega
  exact shamirUniform_viewDist_eq (gateShamirParams k children hk1 hkn hnodup hnz) hnot secret

/-- Zero mutual information between a gate's secret and any coalition of strictly fewer than `k`
children (directly via `Cslib.Crypto.Protocols.SecretSharing.shamirUniform_mutualInfo_eq_zero`). -/
theorem gateShamir_unauthorized_mutualInfo_eq_zero (k : ℕ)
    (children : List (ZMod p × AccessTree Attr (ZMod p)))
    (hk1 : 1 ≤ k) (hkn : k ≤ children.length)
    (hnodup : (children.map Prod.fst).Nodup)
    (hnz : ∀ c ∈ children, c.1 ≠ 0)
    {s : Finset (Fin children.length)} (hs : s.card < k) (secretDist : PMF (ZMod p)) :
    Cslib.Probability.PMF.mutualInfo
        (jointSecretView
          (Cslib.Probability.PMF.uniformOfFintype
            (Shamir.Randomness (gateShamirParams k children hk1 hkn hnodup hnz)))
          (shamirUniformAccessScheme (gateShamirParams k children hk1 hkn hnodup hnz)).share
          s secretDist) = 0 := by
  have hnot : ¬ (shamirUniformAccessScheme
      (gateShamirParams k children hk1 hkn hnodup hnz)).access.authorized s := by
    rw [shamirUniformAccessScheme_access, shamirAccessStructure_authorized_iff,
      gateShamirParams_authorized_iff]
    omega
  exact shamirUniform_mutualInfo_eq_zero
    (gateShamirParams k children hk1 hkn hnodup hnz) hnot secretDist

end GateShamir

end Papers.arxiv_2011_06211
