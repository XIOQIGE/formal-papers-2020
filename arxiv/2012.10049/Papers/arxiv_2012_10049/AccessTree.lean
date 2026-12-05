module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneet Bakshi, Sukumar Nandi, "Privacy
   Enhanced DigiLocker using Ciphertext-Policy Attribute-Based Encryption", arXiv:2012.10049,
   https://arxiv.org/abs/2012.10049. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Threshold Access Trees and Top-Down Shamir Sharing (`arXiv:2012.10049`, §4.4 & §5.1–5.2)

This module formalizes the threshold access-tree model (`main.tex:118-122`), the top-down
polynomial secret-sharing procedure `encPartial` (`main.tex:141`), recursive Lagrange
reconstruction in the exponent (`main.tex:265-274`), and the two-subtree DigiLocker policy
structure (`main.tex:143-224`, Figure 1) from Puneet Bakshi and Sukumar Nandi,
*Privacy Enhanced DigiLocker using Ciphertext-Policy Attribute-Based Encryption*
(`arXiv:2012.10049`).

## Main definitions

* `Papers.arxiv_2012_10049.AccessTree`: threshold access trees with attribute leaves and
  `k`-of-`n` internal threshold gates (`orGate` for `k = 1`, `andGate` for `k = n`).
* `Papers.arxiv_2012_10049.AccessTree.WellFormed`,
  `Papers.arxiv_2012_10049.AccessTree.FitsOrder`: validity invariants (`1 ≤ k ≤ n` and `n < p`).
* `Papers.arxiv_2012_10049.AccessTree.satisfies`,
  `Papers.arxiv_2012_10049.AccessTree.eval`: recursive policy satisfaction.
* `Papers.arxiv_2012_10049.EncPartialCoins`, `Papers.arxiv_2012_10049.LeafShares`,
  `Papers.arxiv_2012_10049.encPartialShares`: deterministic top-down Shamir polynomial sharing
  parameterized by root secret and per-node random tail coefficients, reusing
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial`.
* `Papers.arxiv_2012_10049.reconstructTree`: recursive Lagrange reconstruction in any `F`-module
  via `Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`.
* `Papers.arxiv_2012_10049.PolicyTree`: combined subscriber-and-issuer policy tree
  `(\mathcal{T}_{S_{iv}}, \mathcal{T}_{I_{iv}})` with additive-AND satisfaction.

## Main results

* `Papers.arxiv_2012_10049.AccessTree.eval_eq_true_iff`,
  `Papers.arxiv_2012_10049.AccessTree.satisfies_mono`: correctness and monotonicity of policy
  evaluation.
* `Papers.arxiv_2012_10049.encPartialShares_add`,
  `Papers.arxiv_2012_10049.encPartialShares_const_add`,
  `Papers.arxiv_2012_10049.encPartialShares_smul`: affine-linearity of `encPartial` in the root
  secret and tail coins.
* `Papers.arxiv_2012_10049.reconstructTree_eq_some_of_satisfies`,
  `Papers.arxiv_2012_10049.reconstructTree_eq_none_of_not_satisfies`: exact recursive Lagrange
  recovery in any `F`-module for every well-formed access tree.
* `Papers.arxiv_2012_10049.map_smul_uniform_encPartialCoins`: scaling uniform `encPartial`
  randomness by any nonzero field element preserves uniformity.
-/

public section

namespace Papers.arxiv_2012_10049

open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability

universe u v

/-! ### 1. Threshold access trees (`main.tex:118-122`) -/

/-- A threshold access tree (`main.tex:118-122`): each leaf carries an attribute (implicit
threshold `1`), and each internal node carries a threshold `k` and `arity` ordered children. -/
inductive AccessTree (Attr : Type u) : Type u
  | leaf (attr : Attr) : AccessTree Attr
  | node (threshold : ℕ) (arity : ℕ) (children : Fin arity → AccessTree Attr) : AccessTree Attr

namespace AccessTree

variable {Attr : Type u}

/-- An OR gate (`k = 1`, `main.tex:119`) over `arity` child subtrees. -/
def orGate (arity : ℕ) (children : Fin arity → AccessTree Attr) : AccessTree Attr :=
  .node 1 arity children

/-- An AND gate (`k = num_x`, `main.tex:119`) over `arity` child subtrees. -/
def andGate (arity : ℕ) (children : Fin arity → AccessTree Attr) : AccessTree Attr :=
  .node arity arity children

/-- An access tree is well-formed when every internal threshold gate satisfies
`1 ≤ threshold ≤ arity` (`main.tex:119`). -/
def WellFormed : AccessTree Attr → Prop
  | .leaf _ => True
  | .node k n cs => 1 ≤ k ∧ k ≤ n ∧ ∀ i, WellFormed (cs i)

/-- Every leaf access tree is well-formed. -/
@[simp] theorem wellFormed_leaf (a : Attr) : (AccessTree.leaf a).WellFormed :=
  trivial

/-- Characterization of well-formedness on an internal threshold gate. -/
theorem wellFormed_node_iff (k n : ℕ) (cs : Fin n → AccessTree Attr) :
    (AccessTree.node k n cs).WellFormed ↔ 1 ≤ k ∧ k ≤ n ∧ ∀ i, (cs i).WellFormed :=
  Iff.rfl

/-- Characterization of well-formedness on an AND gate. -/
theorem wellFormed_andGate_iff (n : ℕ) (cs : Fin n → AccessTree Attr) :
    (AccessTree.andGate n cs).WellFormed ↔ 1 ≤ n ∧ ∀ i, (cs i).WellFormed := by
  unfold andGate
  rw [wellFormed_node_iff]
  exact ⟨fun ⟨h1, _, hc⟩ => ⟨h1, hc⟩, fun ⟨h1, hc⟩ => ⟨h1, le_rfl, hc⟩⟩

/-- Every internal node has strictly fewer than `p` children, so the 1-based child indices
`1, …, arity` are distinct nonzero elements of `ZMod p`. -/
def FitsOrder (p : ℕ) : AccessTree Attr → Prop
  | .leaf _ => True
  | .node _ n cs => n < p ∧ ∀ i, FitsOrder p (cs i)

/-- Every leaf access tree fits any group order `p`. -/
@[simp] theorem fitsOrder_leaf (p : ℕ) (a : Attr) : (AccessTree.leaf a).FitsOrder p :=
  trivial

/-- Characterization of `FitsOrder` on an internal threshold gate. -/
theorem fitsOrder_node_iff (p k n : ℕ) (cs : Fin n → AccessTree Attr) :
    (AccessTree.node k n cs).FitsOrder p ↔ n < p ∧ ∀ i, (cs i).FitsOrder p :=
  Iff.rfl

/-- Characterization of `FitsOrder` on an AND gate. -/
theorem fitsOrder_andGate_iff (p n : ℕ) (cs : Fin n → AccessTree Attr) :
    (AccessTree.andGate n cs).FitsOrder p ↔ n < p ∧ ∀ i, (cs i).FitsOrder p := by
  unfold andGate
  exact fitsOrder_node_iff p n n cs

/-- The set of attributes appearing at leaf nodes of an access tree. -/
def attrs : AccessTree Attr → Set Attr
  | .leaf a => {a}
  | .node _ _ cs => ⋃ i, attrs (cs i)

/-- Attributes of a leaf node. -/
@[simp] theorem mem_attrs_leaf_iff (a b : Attr) : b ∈ (AccessTree.leaf a).attrs ↔ b = a := by
  unfold attrs
  rfl

/-- Attributes of an internal node. -/
theorem mem_attrs_node_iff (k n : ℕ) (cs : Fin n → AccessTree Attr) (b : Attr) :
    b ∈ (AccessTree.node k n cs).attrs ↔ ∃ i, b ∈ (cs i).attrs := by
  change b ∈ ⋃ i, (cs i).attrs ↔ _
  exact Set.mem_iUnion

/-- The finite list of all attributes appearing at leaves (in left-to-right traversal order). -/
def attrsList : AccessTree Attr → List Attr
  | .leaf a => [a]
  | .node _ _ cs => (List.finRange _).flatMap fun i => attrsList (cs i)

/-- Membership in `attrsList` coincides with membership in `attrs`. -/
theorem mem_attrsList_iff (T : AccessTree Attr) (a : Attr) :
    a ∈ T.attrsList ↔ a ∈ T.attrs := by
  induction T with
  | leaf b => simp [attrsList, attrs]
  | node k n cs ih =>
    simp [attrsList, attrs, List.mem_flatMap, ih]

/-- Decidable membership in `T.attrs` when `[DecidableEq Attr]`. -/
instance instDecidableMemAttrs [DecidableEq Attr] (T : AccessTree Attr) (a : Attr) :
    Decidable (a ∈ T.attrs) :=
  decidable_of_iff (a ∈ T.attrsList) (mem_attrsList_iff T a)

/-- Recursive Boolean evaluation `T_x(λ) ∈ {false, true}` (`main.tex:121`). -/
def eval (S : Attr → Bool) : AccessTree Attr → Bool
  | .leaf a => S a
  | .node k _ cs => decide (k ≤ (Finset.univ.filter fun i => eval S (cs i) = true).card)

/-- Recursive propositional satisfaction `T_x(λ) = 1` (`main.tex:121`): a leaf is satisfied iff
its attribute belongs to `S`, and a threshold gate is satisfied iff at least `k` children are
satisfied. -/
def satisfies (S : Set Attr) : AccessTree Attr → Prop
  | .leaf a => a ∈ S
  | .node k _ cs =>
      ∃ s : Finset (Fin _), k ≤ s.card ∧ ∀ i ∈ s, satisfies S (cs i)

/-- `eval` agrees with `satisfies` on the characteristic set `{a | S a = true}`. -/
theorem eval_eq_true_iff (S : Attr → Bool) (T : AccessTree Attr) :
    T.eval S = true ↔ T.satisfies {a | S a = true} := by
  induction T with
  | leaf a => simp [eval, satisfies]
  | node k n cs ih =>
    simp only [eval, decide_eq_true_eq, satisfies]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter fun i => eval S (cs i) = true, hcard, ?_⟩
      intro i hi
      exact (ih i).mp (Finset.mem_filter.mp hi).2
    · rintro ⟨s, hcard, hs⟩
      refine hcard.trans (Finset.card_le_card ?_)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (ih i).mpr (hs i hi)⟩

/-- Satisfaction of an access tree is monotone in the attribute set `S`. -/
theorem satisfies_mono {S₁ S₂ : Set Attr} (hsub : S₁ ⊆ S₂) {T : AccessTree Attr}
    (h : T.satisfies S₁) : T.satisfies S₂ := by
  induction T with
  | leaf a => exact hsub h
  | node k n cs ih =>
    obtain ⟨s, hcard, hs⟩ := h
    exact ⟨s, hcard, fun i hi => ih i (hs i hi)⟩

/-- Satisfaction of a leaf node is attribute membership. -/
@[simp] theorem satisfies_leaf_iff (S : Set Attr) (a : Attr) :
    (AccessTree.leaf a).satisfies S ↔ a ∈ S :=
  Iff.rfl

/-- Characterization of satisfaction on an internal threshold gate. -/
theorem satisfies_node_iff (S : Set Attr) (k n : ℕ) (cs : Fin n → AccessTree Attr) :
    (AccessTree.node k n cs).satisfies S ↔
      ∃ s : Finset (Fin n), k ≤ s.card ∧ ∀ i ∈ s, (cs i).satisfies S :=
  Iff.rfl

/-- Every well-formed access tree is satisfied by the full attribute universe `Set.univ`. -/
theorem satisfies_univ_of_wellFormed {T : AccessTree Attr} (hwf : T.WellFormed) :
    T.satisfies Set.univ := by
  induction T with
  | leaf a => exact Set.mem_univ a
  | node k n cs ih =>
    rcases hwf with ⟨_, hkn, hwf_c⟩
    exact ⟨Finset.univ, by simpa using hkn, fun i _ => ih i (hwf_c i)⟩

/-- An OR gate (`k = 1`) is satisfied iff at least one child subtree is satisfied
(`main.tex:119`). -/
theorem satisfies_orGate_iff (S : Set Attr) (n : ℕ) (cs : Fin n → AccessTree Attr) :
    (orGate n cs).satisfies S ↔ ∃ i, (cs i).satisfies S := by
  simp only [orGate, satisfies]
  constructor
  · rintro ⟨s, hcard, hs⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
    exact ⟨i, hs i hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨{i}, by simp, fun j hj => by simpa [Finset.mem_singleton.mp hj] using hi⟩

/-- An AND gate (`k = n`) is satisfied iff every child subtree is satisfied (`main.tex:119`). -/
theorem satisfies_andGate_iff (S : Set Attr) (n : ℕ) (cs : Fin n → AccessTree Attr) :
    (andGate n cs).satisfies S ↔ ∀ i, (cs i).satisfies S := by
  simp only [andGate, satisfies]
  constructor
  · rintro ⟨s, hcard, hs⟩ i
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s
      (le_antisymm (by simpa using Finset.card_le_univ s) (by simpa using hcard))
    exact hs i (huniv ▸ Finset.mem_univ i)
  · intro hall
    exact ⟨Finset.univ, by simp, fun i _ => hall i⟩

/-- Satisfaction of `T` depends only on the intersection `S ∩ T.attrs`. -/
theorem satisfies_inter_attrs_iff (S : Set Attr) (T : AccessTree Attr) :
    T.satisfies (S ∩ T.attrs) ↔ T.satisfies S := by
  constructor
  · exact satisfies_mono Set.inter_subset_left
  · intro h
    induction T with
    | leaf a => exact ⟨h, Set.mem_singleton a⟩
    | node k n cs ih =>
      obtain ⟨s, hcard, hs⟩ := h
      refine ⟨s, hcard, fun i hi => ?_⟩
      refine satisfies_mono ?_ (ih i (hs i hi))
      exact Set.inter_subset_inter_right S (Set.subset_iUnion (fun j => attrs (cs j)) i)

end AccessTree

/-! ### 2. Top-down Shamir sharing (`encPartial`, `main.tex:141`) -/

/-- Random polynomial tail coefficients for `encPartial(T, r)` (`main.tex:141`): each internal
node with threshold `k` stores `k - 1` coefficients of `q_x(X) = q_x(0) + ∑_{m=1}^{k-1} a_m X^m`,
and each leaf stores no random coefficients (`d_x = k_x - 1 = 0`). -/
@[expose] def EncPartialCoins (F : Type v) {Attr : Type u} : AccessTree Attr → Type v
  | .leaf _ => PUnit
  | .node k n cs => (Fin (k - 1) → F) × ((i : Fin n) → EncPartialCoins F (cs i))

/-- Finite instance on `EncPartialCoins F T` when `F` is finite, enabling uniform sampling. -/
noncomputable instance instFintypeEncPartialCoins (F : Type v) [Fintype F] {Attr : Type u} :
    (T : AccessTree Attr) → Fintype (EncPartialCoins F T)
  | .leaf _ => inferInstanceAs (Fintype PUnit)
  | .node k n cs =>
      let _ := fun i => instFintypeEncPartialCoins F (cs i)
      inferInstanceAs (Fintype ((Fin (k - 1) → F) × ((i : Fin n) → EncPartialCoins F (cs i))))

/-- `EncPartialCoins F T` is always nonempty whenever `F` is nonempty. -/
instance instNonemptyEncPartialCoins (F : Type v) [Nonempty F] {Attr : Type u} :
    (T : AccessTree Attr) → Nonempty (EncPartialCoins F T)
  | .leaf _ => ⟨PUnit.unit⟩
  | .node _ _ cs =>
      let _ := fun i => instNonemptyEncPartialCoins F (cs i)
      ⟨⟨fun _ => Classical.arbitrary F, fun _ => Classical.arbitrary _⟩⟩

/-- All-zero tail coins for `encPartial`, making every node polynomial constant. -/
def zeroEncPartialCoins (F : Type v) [Zero F] {Attr : Type u} :
    (T : AccessTree Attr) → EncPartialCoins F T
  | .leaf _ => PUnit.unit
  | .node _ _ cs => (0, fun i => zeroEncPartialCoins F (cs i))

/-- Pointwise addition of `EncPartialCoins`. -/
def addEncPartialCoins {F : Type v} [Add F] {Attr : Type u} :
    {T : AccessTree Attr} → EncPartialCoins F T → EncPartialCoins F T → EncPartialCoins F T
  | .leaf _, _, _ => PUnit.unit
  | .node _ _ _, (t₁, c₁), (t₂, c₂) => (t₁ + t₂, fun i => addEncPartialCoins (c₁ i) (c₂ i))

/-- Pointwise scalar multiplication of `EncPartialCoins` by a scalar `s : F`. -/
def smulEncPartialCoins {F : Type v} [Mul F] {Attr : Type u} (s : F) :
    {T : AccessTree Attr} → EncPartialCoins F T → EncPartialCoins F T
  | .leaf _, _ => PUnit.unit
  | .node _ _ _, (t, c) => (fun m => s * t m, fun i => smulEncPartialCoins s (c i))

/-- Scaling `EncPartialCoins` by a unit `u : Fˣ` is a bijection. -/
theorem smulEncPartialCoins_bijective {F : Type v} [CommRing F] {Attr : Type u}
    (u : Fˣ) (T : AccessTree Attr) :
    Function.Bijective (smulEncPartialCoins (u : F) (T := T)) := by
  induction T with
  | leaf a =>
    refine ⟨fun x y _ => by cases x; cases y; rfl, fun y => ⟨PUnit.unit, by cases y; rfl⟩⟩
  | node k n cs ih =>
    constructor
    · rintro ⟨t₁, c₁⟩ ⟨t₂, c₂⟩ h
      simp only [smulEncPartialCoins] at h
      have h' : (fun m => (u : F) * t₁ m) = (fun m => (u : F) * t₂ m) ∧
          (fun i => smulEncPartialCoins (u : F) (c₁ i)) =
          (fun i => smulEncPartialCoins (u : F) (c₂ i)) := Prod.mk.inj h
      refine Prod.ext (funext fun m => ?_) (funext fun i => (ih i).1 (congrFun h'.2 i))
      have hm := congrFun h'.1 m
      have := congrArg (fun x => ((u⁻¹ : Fˣ) : F) * x) hm
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using this
    · rintro ⟨t, c⟩
      refine ⟨(fun m => ((u⁻¹ : Fˣ) : F) * t m, fun i => ((ih i).2 (c i)).choose), ?_⟩
      simp only [smulEncPartialCoins]
      exact Prod.ext (funext fun m => by simp only [← mul_assoc, Units.mul_inv, one_mul])
        (funext fun i => ((ih i).2 (c i)).choose_spec)

/-- Values attached to every leaf position of an access tree `T` (distinguishing distinct leaves
even when they carry the same attribute, as in Figure 1 of `main.tex:159-168`). -/
@[expose] def LeafShares (Val : Type v) {Attr : Type u} : AccessTree Attr → Type v
  | .leaf _ => Val
  | .node _ n cs => (i : Fin n) → LeafShares Val (cs i)

/-- Map a function across every leaf value of a `LeafShares` tree. -/
def LeafShares.map {Val₁ Val₂ : Type*} {Attr : Type u} (f : Val₁ → Val₂) :
    {T : AccessTree Attr} → LeafShares Val₁ T → LeafShares Val₂ T
  | .leaf _, v => f v
  | .node _ _ _, xs => fun i => LeafShares.map f (xs i)

/-- Map a function that also inspects the leaf attribute across a `LeafShares` tree. -/
def LeafShares.mapWithAttr {Val₁ Val₂ : Type*} {Attr : Type u} (f : Attr → Val₁ → Val₂) :
    {T : AccessTree Attr} → LeafShares Val₁ T → LeafShares Val₂ T
  | .leaf a, v => f a v
  | .node _ _ _, xs => fun i => LeafShares.mapWithAttr f (xs i)

/-- Combine two `LeafShares` trees of the same shape leafwise. -/
def LeafShares.zipWith {Val₁ Val₂ Val₃ : Type*} {Attr : Type u} (f : Val₁ → Val₂ → Val₃) :
    {T : AccessTree Attr} → LeafShares Val₁ T → LeafShares Val₂ T → LeafShares Val₃ T
  | .leaf _, v₁, v₂ => f v₁ v₂
  | .node _ _ _, xs₁, xs₂ => fun i => LeafShares.zipWith f (xs₁ i) (xs₂ i)

/-- Mapping the identity function over `LeafShares` leaves it unchanged. -/
theorem LeafShares.map_id {Val : Type*} {Attr : Type u} {T : AccessTree Attr}
    (xs : LeafShares Val T) : LeafShares.map id xs = xs := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ih =>
    funext i
    exact ih i (xs i)

/-- Functoriality of `LeafShares.map` under composition. -/
theorem LeafShares.map_comp {Val₁ Val₂ Val₃ : Type*} {Attr : Type u}
    (g : Val₂ → Val₃) (f : Val₁ → Val₂) {T : AccessTree Attr} (xs : LeafShares Val₁ T) :
    LeafShares.map g (LeafShares.map f xs) = LeafShares.map (fun v => g (f v)) xs := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ih =>
    funext i
    exact ih i (xs i)

/-- Congruence for `LeafShares.map`. -/
theorem LeafShares.map_congr {Val₁ Val₂ : Type*} {Attr : Type u}
    {f g : Val₁ → Val₂} (hfg : ∀ v, f v = g v) {T : AccessTree Attr} (xs : LeafShares Val₁ T) :
    LeafShares.map f xs = LeafShares.map g xs := by
  induction T with
  | leaf _ => exact hfg xs
  | node _ _ _ ih =>
    funext i
    exact ih i (xs i)

/-- Congruence for `LeafShares.mapWithAttr` restricted to attributes appearing in `T`. -/
theorem LeafShares.mapWithAttr_congr_on_attrs {Val₁ Val₂ : Type*} {Attr : Type u}
    {f g : Attr → Val₁ → Val₂} {T : AccessTree Attr}
    (hfg : ∀ a ∈ T.attrs, ∀ v, f a v = g a v) (xs : LeafShares Val₁ T) :
    LeafShares.mapWithAttr f xs = LeafShares.mapWithAttr g xs := by
  induction T with
  | leaf a => exact hfg a ((AccessTree.mem_attrs_leaf_iff a a).mpr rfl) xs
  | node k n cs ih =>
    funext i
    exact ih i (fun a ha v => hfg a ((AccessTree.mem_attrs_node_iff k n cs a).mpr ⟨i, ha⟩) v) (xs i)

/-- Composing `LeafShares.map` after `LeafShares.mapWithAttr`. -/
theorem LeafShares.map_mapWithAttr {Val₁ Val₂ Val₃ : Type*} {Attr : Type u}
    (g : Val₂ → Val₃) (f : Attr → Val₁ → Val₂) {T : AccessTree Attr} (xs : LeafShares Val₁ T) :
    LeafShares.map g (LeafShares.mapWithAttr f xs) =
      LeafShares.mapWithAttr (fun a v => g (f a v)) xs := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ih =>
    funext i
    exact ih i (xs i)

/-- Composing `LeafShares.mapWithAttr` after `LeafShares.map`. -/
theorem LeafShares.mapWithAttr_map {Val₁ Val₂ Val₃ : Type*} {Attr : Type u}
    (g : Attr → Val₂ → Val₃) (f : Val₁ → Val₂) {T : AccessTree Attr} (xs : LeafShares Val₁ T) :
    LeafShares.mapWithAttr g (LeafShares.map f xs) =
      LeafShares.mapWithAttr (fun a v => g a (f v)) xs := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ih =>
    funext i
    exact ih i (xs i)

/-- Composing two `LeafShares.mapWithAttr` operations. -/
theorem LeafShares.mapWithAttr_mapWithAttr {Val₁ Val₂ Val₃ : Type*} {Attr : Type u}
    (g : Attr → Val₂ → Val₃) (f : Attr → Val₁ → Val₂) {T : AccessTree Attr}
    (xs : LeafShares Val₁ T) :
    LeafShares.mapWithAttr g (LeafShares.mapWithAttr f xs) =
      LeafShares.mapWithAttr (fun a v => g a (f a v)) xs := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ ih =>
    funext i
    exact ih i (xs i)

/-- Congruence for `LeafShares.mapWithAttr`. -/
theorem LeafShares.mapWithAttr_congr {Val₁ Val₂ : Type*} {Attr : Type u}
    {f g : Attr → Val₁ → Val₂} (hfg : ∀ a v, f a v = g a v) {T : AccessTree Attr}
    (xs : LeafShares Val₁ T) :
    LeafShares.mapWithAttr f xs = LeafShares.mapWithAttr g xs := by
  induction T with
  | leaf a => exact hfg a xs
  | node _ _ _ ih =>
    funext i
    exact ih i (xs i)

/-- Top-down Shamir secret sharing `encPartial(T, r)` (`main.tex:141`) over a field `F`, using
1-based child evaluation points `index(i) = (i.1 + 1 : F)` and `Shamir.Polynomial.sharingPolynomial`
at every internal node. Returns the leaf evaluations `q_y(0)` for all leaves `y ∈ Y`. -/
noncomputable def encPartialShares {F : Type v} [Field F] {Attr : Type u} :
    (T : AccessTree Attr) → F → EncPartialCoins F T → LeafShares F T
  | .leaf _, r, _ => r
  | .node k _ cs, r, (tail, childCoins) =>
      let q := Shamir.Polynomial.sharingPolynomial r (Shamir.Polynomial.tailPolynomial (k - 1) tail)
      fun i => encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : F)) (childCoins i)

/-- `encPartialShares` is additive in the root secret and tail coins. -/
theorem encPartialShares_add {F : Type v} [Field F] {Attr : Type u}
    (T : AccessTree Attr) (r₁ r₂ : F) (c₁ c₂ : EncPartialCoins F T) :
    encPartialShares T (r₁ + r₂) (addEncPartialCoins c₁ c₂) =
      LeafShares.zipWith (· + ·) (encPartialShares T r₁ c₁) (encPartialShares T r₂ c₂) := by
  induction T generalizing r₁ r₂ with
  | leaf a => rfl
  | node k n cs ih =>
    rcases c₁ with ⟨t₁, cc₁⟩
    rcases c₂ with ⟨t₂, cc₂⟩
    funext i
    simp only [encPartialShares, addEncPartialCoins, LeafShares.zipWith]
    have heval :
        (Shamir.Polynomial.sharingPolynomial (r₁ + r₂)
          (Shamir.Polynomial.tailPolynomial (k - 1) (t₁ + t₂))).eval ((i.1 + 1 : ℕ) : F) =
        (Shamir.Polynomial.sharingPolynomial r₁
          (Shamir.Polynomial.tailPolynomial (k - 1) t₁)).eval ((i.1 + 1 : ℕ) : F) +
        (Shamir.Polynomial.sharingPolynomial r₂
          (Shamir.Polynomial.tailPolynomial (k - 1) t₂)).eval ((i.1 + 1 : ℕ) : F) := by
      rw [Shamir.Polynomial.tailPolynomial_add, Shamir.Polynomial.sharingPolynomial_add,
        Polynomial.eval_add]
    rw [heval]
    exact ih i _ _ (cc₁ i) (cc₂ i)

/-- With zero tail coins, every leaf receives the root secret `r` unchanged. -/
theorem encPartialShares_zeroCoins {F : Type v} [Field F] {Attr : Type u}
    (T : AccessTree Attr) (r : F) :
    encPartialShares T r (zeroEncPartialCoins F T) =
      LeafShares.map (fun _ => r) (encPartialShares T (0 : F) (zeroEncPartialCoins F T)) := by
  induction T generalizing r with
  | leaf a => rfl
  | node k n cs ih =>
    funext i
    simp only [encPartialShares, zeroEncPartialCoins, LeafShares.map,
      Shamir.Polynomial.tailPolynomial_zero, Shamir.Polynomial.sharingPolynomial,
      mul_zero, add_zero, Polynomial.eval_C]
    exact ih i r

/-- Adding a constant `c` to the root secret shifts every leaf share by `+ c` while keeping the
same tail coins `coins` (the key algebraic identity used by the DBDH simulator in challenge
generation). -/
theorem encPartialShares_const_add {F : Type v} [Field F] {Attr : Type u}
    (T : AccessTree Attr) (c r : F) (coins : EncPartialCoins F T) :
    encPartialShares T (c + r) coins =
      LeafShares.map (c + ·) (encPartialShares T r coins) := by
  induction T generalizing c r with
  | leaf a => rfl
  | node k n cs ih =>
    rcases coins with ⟨t, cc⟩
    funext i
    simp only [encPartialShares, LeafShares.map]
    have heval :
        (Shamir.Polynomial.sharingPolynomial (c + r)
          (Shamir.Polynomial.tailPolynomial (k - 1) t)).eval ((i.1 + 1 : ℕ) : F) =
        c + (Shamir.Polynomial.sharingPolynomial r
          (Shamir.Polynomial.tailPolynomial (k - 1) t)).eval ((i.1 + 1 : ℕ) : F) := by
      simp [Shamir.Polynomial.sharingPolynomial, Polynomial.eval_add, Polynomial.eval_C]
      ring
    rw [heval]
    exact ih i c _ (cc i)

/-- Scaling both the root secret and the tail coins by `s : F` scales every leaf share by `s`
(the algebraic identity connecting token re-randomization `r_ie` to direct encryption). -/
theorem encPartialShares_smul {F : Type v} [Field F] {Attr : Type u}
    (T : AccessTree Attr) (s r : F) (coins : EncPartialCoins F T) :
    encPartialShares T (s * r) (smulEncPartialCoins s coins) =
      LeafShares.map (s * ·) (encPartialShares T r coins) := by
  induction T generalizing s r with
  | leaf a => rfl
  | node k n cs ih =>
    rcases coins with ⟨t, cc⟩
    funext i
    simp only [encPartialShares, smulEncPartialCoins, LeafShares.map]
    have hsmul : (fun m => s * t m) = s • t := rfl
    have heval :
        (Shamir.Polynomial.sharingPolynomial (s * r)
          (Shamir.Polynomial.tailPolynomial (k - 1) (fun m => s * t m))).eval ((i.1 + 1 : ℕ) : F) =
        s * (Shamir.Polynomial.sharingPolynomial r
          (Shamir.Polynomial.tailPolynomial (k - 1) t)).eval ((i.1 + 1 : ℕ) : F) := by
      rw [hsmul, Shamir.Polynomial.tailPolynomial_smul, Shamir.Polynomial.sharingPolynomial_smul,
        Polynomial.eval_smul, smul_eq_mul]
    rw [heval]
    exact ih i s _ (cc i)

/-- Scaling uniformly sampled `EncPartialCoins F T` by any nonzero scalar `u : Fˣ` preserves the
uniform distribution. -/
theorem map_smul_uniform_encPartialCoins {F : Type v} [CommRing F] [Fintype F] [Nonempty F]
    {Attr : Type u} (u : Fˣ) (T : AccessTree Attr) :
    (PMF.uniformOfFintype (EncPartialCoins F T)).map (smulEncPartialCoins (u : F)) =
      PMF.uniformOfFintype (EncPartialCoins F T) := by
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ (smulEncPartialCoins_bijective u T))

/-! ### 3. Recursive Lagrange reconstruction in an `F`-module (`main.tex:265-274`) -/

/-- Recursive Lagrange reconstruction in an `F`-module `M` (`DecryptNode` on internal nodes,
`main.tex:265-274`): given leaf evaluations `leafVal : LeafShares (Option M) T`, each internal
node with threshold `k` selects a `k`-element subset `S_x` of children whose recursive output is
`some F_z`, and combines them with the Lagrange weights at `0`
`Shamir.Polynomial.lagrangeWeightAtZero` for 1-based child indices `i ↦ (i.1 + 1 : F)`. -/
noncomputable def reconstructTree (F : Type*) [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {Attr : Type u} : (T : AccessTree Attr) → LeafShares (Option M) T → Option M
  | .leaf _, v => v
  | .node k _ cs, xs =>
      let childVals : Fin _ → Option M := fun i => reconstructTree F (cs i) (xs i)
      let valid : Finset (Fin _) := Finset.univ.filter fun i => (childVals i).isSome
      if hcard : k ≤ valid.card then
        let Sx : Finset (Fin _) := (Finset.exists_subset_card_eq hcard).choose
        let pts : Sx → F := fun i => ((i.1.1 + 1 : ℕ) : F)
        some <| ∑ i : Sx,
          Shamir.Polynomial.lagrangeWeightAtZero pts i •
            (childVals i.1).getD 0
      else
        none

/-- Key Lagrange interpolation step in an `F`-module `M`: for a Shamir sharing polynomial
`q = sharingPolynomial s tail` of degree `< |ι|` over `F`, injective evaluation points
`pts : ι → F`, and any base element `h : M`, the Lagrange-weighted sum of `q(pts i) • h` equals
`s • h`. -/
theorem sum_lagrangeWeightAtZero_smul_eval_smul {F : Type*} [Field F] {M : Type*}
    [AddCommGroup M] [Module F M] {ι : Type*} [Fintype ι]
    {pts : ι → F} (hinj : Function.Injective pts)
    {s : F} {tail : Polynomial F}
    (hdeg : (Shamir.Polynomial.sharingPolynomial s tail).degree < Fintype.card ι) (h : M) :
    ∑ i : ι, Shamir.Polynomial.lagrangeWeightAtZero pts i •
        ((Shamir.Polynomial.sharingPolynomial s tail).eval (pts i) • h) =
      s • h := by
  have hrec := Shamir.Polynomial.reconstruct_sharingPolynomial_eq_secret hinj hdeg
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hrec
  calc
    ∑ i : ι, Shamir.Polynomial.lagrangeWeightAtZero pts i •
        ((Shamir.Polynomial.sharingPolynomial s tail).eval (pts i) • h)
      = ∑ i : ι, ((Shamir.Polynomial.sharingPolynomial s tail).eval (pts i) *
          Shamir.Polynomial.lagrangeWeightAtZero pts i) • h := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_comm]
    _ = (∑ i : ι, (Shamir.Polynomial.sharingPolynomial s tail).eval (pts i) *
          Shamir.Polynomial.lagrangeWeightAtZero pts i) • h := by
        rw [← Finset.sum_smul]
    _ = s • h := by rw [hrec]

/-- Helper: 1-based child indices `i ↦ (i.1 + 1 : ZMod p)` are injective on `Fin n` whenever
`n < p`. -/
theorem natSuccCast_injective_of_lt {p n : ℕ} (hnp : n < p) :
    Function.Injective (fun i : Fin n => ((i.1 + 1 : ℕ) : ZMod p)) := by
  intro i j hij
  have hi : i.1 + 1 < p := by omega
  have hj : j.1 + 1 < p := by omega
  have hval : (i.1 + 1) % p = (j.1 + 1) % p := by
    have := congrArg ZMod.val hij
    simpa only [ZMod.val_natCast] using this
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
  exact Fin.ext (Nat.succ.inj hval)

/-- Mask leaf scalar shares by membership in `S`, scaling satisfied leaves by `h : M` and mapping
unsatisfied leaves to `none`. -/
noncomputable def maskScaledShares {F : Type*} {M : Type*} [SMul F M] {Attr : Type u}
    (S : Set Attr) (h : M) {T : AccessTree Attr} (shares : LeafShares F T) :
    LeafShares (Option M) T :=
  LeafShares.mapWithAttr
    (fun a s =>
      have : Decidable (a ∈ S) := Classical.propDecidable _
      if a ∈ S then some (s • h) else none)
    shares

/-- Applying `LeafShares.mapWithAttr` with an attribute-checked leaf evaluation `f` that agrees
with `s • h` on every `a ∈ S` equals `maskScaledShares S h`. -/
theorem mapWithAttr_if_eq_maskScaledShares {F : Type*} {M : Type*} [SMul F M] {Attr : Type u}
    (S : Set Attr) (h : M) (f : Attr → F → M) (hf : ∀ a s, a ∈ S → f a s = s • h)
    {T : AccessTree Attr} (shares : LeafShares F T) :
    LeafShares.mapWithAttr
      (fun a s =>
        have : Decidable (a ∈ S) := Classical.propDecidable _
        if a ∈ S then some (f a s) else none)
      shares =
      maskScaledShares S h shares := by
  unfold maskScaledShares
  refine LeafShares.mapWithAttr_congr (fun a s => ?_) shares
  classical
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte, hf a s ha]
  · simp only [ha, ↓reduceIte]

private theorem reconstructTree_encPartialShares_aux {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {Attr : Type u}
    (T : AccessTree Attr) (hwf : T.WellFormed) (hfit : T.FitsOrder p)
    (S : Set Attr) (r : ZMod p) (coins : EncPartialCoins (ZMod p) T) (h : M) :
    (T.satisfies S →
      reconstructTree (ZMod p) T (maskScaledShares S h (encPartialShares T r coins)) =
        some (r • h)) ∧
    (¬ T.satisfies S →
      reconstructTree (ZMod p) T (maskScaledShares S h (encPartialShares T r coins)) = none) := by
  induction T generalizing r with
  | leaf a =>
    simp only [AccessTree.satisfies, maskScaledShares, LeafShares.mapWithAttr, reconstructTree]
    constructor
    · intro ha
      simp only [ha, ↓reduceIte]
      rfl
    · intro ha
      simp only [ha, ↓reduceIte]
  | node k n cs ih =>
    rcases coins with ⟨tail, cc⟩
    rcases hwf with ⟨hk1, _, hwf_c⟩
    rcases hfit with ⟨hnp, hfit_c⟩
    let q := Shamir.Polynomial.sharingPolynomial r (Shamir.Polynomial.tailPolynomial (k - 1) tail)
    have hchild : ∀ i : Fin n,
        ((cs i).satisfies S →
            reconstructTree (ZMod p) (cs i)
              (maskScaledShares S h (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p))
                (cc i))) = some (q.eval ((i.1 + 1 : ℕ) : ZMod p) • h)) ∧
        (¬ (cs i).satisfies S →
            reconstructTree (ZMod p) (cs i)
              (maskScaledShares S h (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p))
                (cc i))) = none) :=
      fun i => ih i (hwf_c i) (hfit_c i) (q.eval ((i.1 + 1 : ℕ) : ZMod p)) (cc i)
    have hvalid_eq :
        (Finset.univ.filter fun i : Fin n =>
          (reconstructTree (ZMod p) (cs i) (maskScaledShares S h
            (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p)) (cc i)))).isSome) =
        Finset.univ.filter fun i : Fin n =>
          @Decidable.decide ((cs i).satisfies S) (Classical.propDecidable _) = true := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      by_cases hsat : (cs i).satisfies S
      · rw [(hchild i).1 hsat]
        simp [hsat]
      · rw [(hchild i).2 hsat]
        simp [hsat]
    constructor
    · intro hsat
      obtain ⟨s, hscard, hs⟩ := hsat
      have hcard : k ≤ (Finset.univ.filter fun i : Fin n =>
          (reconstructTree (ZMod p) (cs i) (maskScaledShares S h
            (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p)) (cc i)))).isSome).card := by
        rw [hvalid_eq]
        refine hscard.trans (Finset.card_le_card fun i hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hs i hi
      change (if hcard' : k ≤ (Finset.univ.filter fun i : Fin n =>
          (reconstructTree (ZMod p) (cs i) (maskScaledShares S h
            (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p)) (cc i)))).isSome).card then
        some _ else none) = some (r • h)
      simp only [hcard, ↓reduceDIte]
      congr 1
      let valid := Finset.univ.filter fun i : Fin n =>
        (reconstructTree (ZMod p) (cs i) (maskScaledShares S h
          (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p)) (cc i)))).isSome
      let Sx := (Finset.exists_subset_card_eq hcard).choose
      have hSx_spec : Sx ⊆ valid ∧ Sx.card = k := (Finset.exists_subset_card_eq hcard).choose_spec
      have hpts_inj : Function.Injective (fun i : Sx => ((i.1.1 + 1 : ℕ) : ZMod p)) := by
        intro i j hij
        exact Subtype.ext (natSuccCast_injective_of_lt hnp hij)
      have hdeg : q.degree < Fintype.card Sx := by
        rw [Fintype.card_coe, hSx_spec.2]
        have hlt := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ r (k - 1) tail
        have hk : ((k - 1 : ℕ) : WithBot ℕ) + 1 = (k : WithBot ℕ) := by
          norm_cast
          omega
        exact hlt.trans_eq hk
      have hterm : ∀ i : Sx,
          (reconstructTree (ZMod p) (cs i.1) (maskScaledShares S h
            (encPartialShares (cs i.1) (q.eval ((i.1.1 + 1 : ℕ) : ZMod p)) (cc i.1)))).getD 0 =
          q.eval ((i.1.1 + 1 : ℕ) : ZMod p) • h := by
        intro i
        have hmem : i.1 ∈ valid := hSx_spec.1 i.2
        dsimp only [valid] at hmem
        rw [hvalid_eq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hmem
        rw [(hchild i.1).1 hmem]
        rfl
      calc
        ∑ i : Sx, Shamir.Polynomial.lagrangeWeightAtZero
            (fun j : Sx => ((j.1.1 + 1 : ℕ) : ZMod p)) i •
            (reconstructTree (ZMod p) (cs i.1) (maskScaledShares S h
              (encPartialShares (cs i.1) (q.eval ((i.1.1 + 1 : ℕ) : ZMod p)) (cc i.1)))).getD 0
          = ∑ i : Sx, Shamir.Polynomial.lagrangeWeightAtZero
              (fun j : Sx => ((j.1.1 + 1 : ℕ) : ZMod p)) i •
              (q.eval ((i.1.1 + 1 : ℕ) : ZMod p) • h) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hterm i]
        _ = r • h := sum_lagrangeWeightAtZero_smul_eval_smul hpts_inj hdeg h
    · intro hnot
      have hcard : ¬ k ≤ (Finset.univ.filter fun i : Fin n =>
          (reconstructTree (ZMod p) (cs i) (maskScaledShares S h
            (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p)) (cc i)))).isSome).card := by
        intro hc
        rw [hvalid_eq] at hc
        refine hnot ⟨Finset.univ.filter fun i =>
            @Decidable.decide ((cs i).satisfies S) (Classical.propDecidable _) = true, hc, ?_⟩
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
        exact hi
      change (if hcard' : k ≤ (Finset.univ.filter fun i : Fin n =>
          (reconstructTree (ZMod p) (cs i) (maskScaledShares S h
            (encPartialShares (cs i) (q.eval ((i.1 + 1 : ℕ) : ZMod p)) (cc i)))).isSome).card then
        some _ else none) = none
      simp only [hcard, ↓reduceDIte]

/-- Exact recursive reconstruction of `encPartialShares` over `ZMod p` inside any `ZMod p`-module
`M` (`main.tex:265-274`): when `T` is well-formed and fits order `p`, `reconstructTree` recovers
`some (r • h)` for every satisfying attribute set `S`. -/
theorem reconstructTree_eq_some_of_satisfies {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {Attr : Type u}
    (T : AccessTree Attr) (hwf : T.WellFormed) (hfit : T.FitsOrder p)
    (S : Set Attr) (hsat : T.satisfies S) (r : ZMod p) (coins : EncPartialCoins (ZMod p) T)
    (h : M) :
    reconstructTree (ZMod p) T (maskScaledShares S h (encPartialShares T r coins)) =
      some (r • h) :=
  (reconstructTree_encPartialShares_aux T hwf hfit S r coins h).1 hsat

/-- Converse of `reconstructTree_eq_some_of_satisfies`: when `¬ T.satisfies S`, `reconstructTree`
returns `none` (`main.tex:265`). -/
theorem reconstructTree_eq_none_of_not_satisfies {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {Attr : Type u}
    (T : AccessTree Attr) (hwf : T.WellFormed) (hfit : T.FitsOrder p)
    (S : Set Attr) (hnot : ¬ T.satisfies S) (r : ZMod p) (coins : EncPartialCoins (ZMod p) T)
    (h : M) :
    reconstructTree (ZMod p) T (maskScaledShares S h (encPartialShares T r coins)) = none :=
  (reconstructTree_encPartialShares_aux T hwf hfit S r coins h).2 hnot

/-! ### 4. Two-subtree DigiLocker policy (`main.tex:143-224`, Figure 1) -/

/-- Combined DigiLocker access policy `T_{iv} = (T_{S_{iv}}, T_{I_{iv}})` (`main.tex:187-223`),
pairing the subscriber's access subtree and the issuer's access subtree. Because their partial
tokens independently share `r_s` and `r_i` into `r_s + r_i`, full recovery requires an additive
conjunction (both subtrees satisfied). -/
@[ext] structure PolicyTree (Attr : Type u) where
  /-- Subscriber's access subtree `\mathcal{T}_{S_{iv}}`. -/
  subscriberTree : AccessTree Attr
  /-- Issuer's access subtree `\mathcal{T}_{I_{iv}}`. -/
  issuerTree : AccessTree Attr

namespace PolicyTree

variable {Attr : Type u}

/-- Both constituent subtrees are well-formed. -/
def WellFormed (T : PolicyTree Attr) : Prop :=
  T.subscriberTree.WellFormed ∧ T.issuerTree.WellFormed

/-- Characterization of `PolicyTree.WellFormed`. -/
theorem wellFormed_iff (T : PolicyTree Attr) :
    T.WellFormed ↔ T.subscriberTree.WellFormed ∧ T.issuerTree.WellFormed :=
  Iff.rfl

/-- Both constituent subtrees fit inside prime order `p`. -/
def FitsOrder (p : ℕ) (T : PolicyTree Attr) : Prop :=
  T.subscriberTree.FitsOrder p ∧ T.issuerTree.FitsOrder p

/-- Characterization of `PolicyTree.FitsOrder`. -/
theorem fitsOrder_iff (p : ℕ) (T : PolicyTree Attr) :
    T.FitsOrder p ↔ T.subscriberTree.FitsOrder p ∧ T.issuerTree.FitsOrder p :=
  Iff.rfl

/-- The set of all attributes appearing in either the subscriber or issuer subtree. -/
def attrs (T : PolicyTree Attr) : Set Attr :=
  T.subscriberTree.attrs ∪ T.issuerTree.attrs

/-- Characterization of membership in `PolicyTree.attrs`. -/
theorem mem_attrs_iff (T : PolicyTree Attr) (a : Attr) :
    a ∈ T.attrs ↔ a ∈ T.subscriberTree.attrs ∨ a ∈ T.issuerTree.attrs :=
  Iff.rfl

/-- Finite list of all attributes appearing in either subtree. -/
def attrsList (T : PolicyTree Attr) : List Attr :=
  T.subscriberTree.attrsList ++ T.issuerTree.attrsList

/-- Membership in `PolicyTree.attrsList` coincides with membership in `PolicyTree.attrs`. -/
theorem mem_attrsList_iff (T : PolicyTree Attr) (a : Attr) :
    a ∈ T.attrsList ↔ a ∈ T.attrs := by
  simp [attrsList, attrs, AccessTree.mem_attrsList_iff]

/-- Decidable membership in `T.attrs` when `[DecidableEq Attr]`. -/
instance instDecidableMemAttrs [DecidableEq Attr] (T : PolicyTree Attr) (a : Attr) :
    Decidable (a ∈ T.attrs) :=
  decidable_of_iff (a ∈ T.attrsList) (mem_attrsList_iff T a)

/-- Additive-AND satisfaction of a combined DigiLocker policy: both the subscriber subtree and the
issuer subtree must be satisfied by `S`. -/
def satisfies (S : Set Attr) (T : PolicyTree Attr) : Prop :=
  T.subscriberTree.satisfies S ∧ T.issuerTree.satisfies S

/-- Characterization of `PolicyTree.satisfies`. -/
theorem satisfies_iff (S : Set Attr) (T : PolicyTree Attr) :
    T.satisfies S ↔ T.subscriberTree.satisfies S ∧ T.issuerTree.satisfies S :=
  Iff.rfl

/-- Satisfaction of a combined policy is monotone in the attribute set `S`. -/
theorem satisfies_mono {S₁ S₂ : Set Attr} (hsub : S₁ ⊆ S₂) {T : PolicyTree Attr}
    (h : T.satisfies S₁) : T.satisfies S₂ :=
  ⟨AccessTree.satisfies_mono hsub h.1, AccessTree.satisfies_mono hsub h.2⟩

end PolicyTree

end Papers.arxiv_2012_10049
