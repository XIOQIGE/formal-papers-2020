module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2011_05770.Basic
public import TauCeti.Combinatorics.Graph.Serre.Aut

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Boundary Pairings and Coset Covers of the Rose

Constructs the two main families of finite covers of the $\ell$-petal rose studied in
`arXiv:2011.05770v1`:

* `Pairing`, `card_pairing`, `pairingPerm`, `pairingGraph`, `pairingGraph_connected`, `flipGen`,
  `invPairing`: boundary pairings $\calQ_r$ on dangling half-edges of $\partial\Lambda_r$
  (cardinality $(M_r!)^\ell$), the induced finite cover $\calG_q$, and the antipodal involution
  pairing $q_0$.
* `cosetPerm`, `cosetCover`, `cosetCover_connected`, `card_cosetCover`, `cosetCoverIncl`,
  `cosetCoverAut`, `cosetCover_transitive`: right-coset covers associated to subgroups of
  $\bbF_\ell$, covering maps along subgroup inclusions, and vertex-transitive automorphism actions
  for normal subgroups.

## Source correspondence

* Section 1: `flipGen`, `invPairing`, `cosetCover`.
* Section 2: `Pairing`, `card_pairing`, `pairingGraph`, `invPairing`.
* Section 3: `cosetCover`, `cosetCoverIncl`, `cosetCoverAut`, `cosetCover_transitive`.

## Formalization notes

None in the definitions below; geometric discrepancies in the source arguments are demonstrated
using these structures in `Errata.lean`.
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2011_05770

section Pairings

/-- A boundary pairing `q ∈ Q_r` matches each `e_j^+` dangling half-edge in `∂Λ_r` bijectively to
an `e_j^-` dangling half-edge in `∂Λ_r`. -/
@[reducible] def Pairing (ℓ r : ℕ) : Type :=
  ∀ j : Fin ℓ, Dangling ℓ r j true ≃ Dangling ℓ r j false

instance (ℓ r : ℕ) : Fintype (Pairing ℓ r) :=
  Pi.instFintype

instance (ℓ r : ℕ) : DecidableEq (Pairing ℓ r) :=
  inferInstanceAs (DecidableEq (∀ j : Fin ℓ, Dangling ℓ r j true ≃ Dangling ℓ r j false))

/-- Exact cardinality of `Pairing ℓ r`: `(M_r !)^ℓ`. -/
theorem card_pairing (ℓ r : ℕ) :
    Fintype.card (Pairing ℓ r) = (Nat.factorial (M_val ℓ r)) ^ ℓ := by
  change Fintype.card (∀ j : Fin ℓ, Dangling ℓ r j true ≃ Dangling ℓ r j false) = _
  rw [Fintype.card_pi]
  have hfac : ∀ j : Fin ℓ, Fintype.card (Dangling ℓ r j true ≃ Dangling ℓ r j false) =
      Nat.factorial (M_val ℓ r) := fun j ↦ by
    have h1 : Fintype.card (Dangling ℓ r j true) = M_val ℓ r := card_dangling ℓ r j true
    have h2 : Fintype.card (Dangling ℓ r j false) = M_val ℓ r := card_dangling ℓ r j false
    let e : Dangling ℓ r j true ≃ Dangling ℓ r j false :=
      Fintype.equivOfCardEq (h1.trans h2.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm), Fintype.card_perm, h1]
  simp [hfac]

/-- Forward action of generator `j` on `ballTree ℓ r` determined by pairing `q`. -/
def pairingFun {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ) (u : ballTree ℓ r) : ballTree ℓ r :=
  if h : isDangling ℓ r u j true then (q j ⟨u, h⟩).1
  else ⟨u.1 * FreeGroup.mk [(j, true)],
    Nat.not_lt.mp fun hlt ↦ h ((isDangling_def ℓ r u j true).2 hlt)⟩

/-- Backward action of generator `j` on `ballTree ℓ r` determined by pairing `q`. -/
def pairingInvFun {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ) (v : ballTree ℓ r) : ballTree ℓ r :=
  if h : isDangling ℓ r v j false then ((q j).symm ⟨v, h⟩).1
  else ⟨v.1 * FreeGroup.mk [(j, false)],
    Nat.not_lt.mp fun hlt ↦ h ((isDangling_def ℓ r v j false).2 hlt)⟩

private lemma not_isDangling_mul_true {ℓ r : ℕ} {u : ballTree ℓ r} {j : Fin ℓ}
    (hlen : (u.1 * FreeGroup.mk [(j, true)]).toWord.length ≤ r) :
    ¬ isDangling ℓ r ⟨u.1 * FreeGroup.mk [(j, true)], hlen⟩ j false := by
  change ¬ r < ((u.1 * FreeGroup.mk [(j, true)]) * FreeGroup.mk [(j, false)]).toWord.length
  have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹ :=
    (FreeGroup.inv_mk_singleton (j, true)).symm
  rw [mul_assoc, hinv, mul_inv_cancel, mul_one]
  exact Nat.not_lt.mpr u.2

private lemma not_isDangling_mul_false {ℓ r : ℕ} {v : ballTree ℓ r} {j : Fin ℓ}
    (hlen : (v.1 * FreeGroup.mk [(j, false)]).toWord.length ≤ r) :
    ¬ isDangling ℓ r ⟨v.1 * FreeGroup.mk [(j, false)], hlen⟩ j true := by
  change ¬ r < ((v.1 * FreeGroup.mk [(j, false)]) * FreeGroup.mk [(j, true)]).toWord.length
  have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹ :=
    (FreeGroup.inv_mk_singleton (j, true)).symm
  rw [mul_assoc, hinv, inv_mul_cancel, mul_one]
  exact Nat.not_lt.mpr v.2

/-- Permutation family on `ballTree ℓ r` induced by a pairing `q : Pairing ℓ r`. -/
def pairingPerm {ℓ r : ℕ} (q : Pairing ℓ r) : Fin ℓ → Equiv.Perm (ballTree ℓ r) := fun j ↦
  { toFun := pairingFun q j
    invFun := pairingInvFun q j
    left_inv := fun u ↦ by
      by_cases h1 : isDangling ℓ r u j true
      · have hpf : pairingFun q j u = (q j ⟨u, h1⟩).1 := dite_eq_left h1
        have hpif : pairingInvFun q j (q j ⟨u, h1⟩).1 =
            ((q j).symm ⟨(q j ⟨u, h1⟩).1, (q j ⟨u, h1⟩).2⟩).1 :=
          dite_eq_left (q j ⟨u, h1⟩).2
        rw [hpf, hpif]
        exact congrArg Subtype.val ((q j).symm_apply_apply ⟨u, h1⟩)
      · let u' : ballTree ℓ r := ⟨u.1 * FreeGroup.mk [(j, true)],
          Nat.not_lt.mp fun hlt ↦ h1 ((isDangling_def ℓ r u j true).2 hlt)⟩
        have hpf : pairingFun q j u = u' := dite_eq_right h1
        have hnot' : ¬ isDangling ℓ r u' j false := not_isDangling_mul_true _
        have hpif : pairingInvFun q j u' = ⟨u'.1 * FreeGroup.mk [(j, false)],
            Nat.not_lt.mp fun hlt ↦ hnot' ((isDangling_def ℓ r u' j false).2 hlt)⟩ :=
          dite_eq_right hnot'
        rw [hpf, hpif]
        apply Subtype.ext
        have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹ :=
          (FreeGroup.inv_mk_singleton (j, true)).symm
        change (u.1 * FreeGroup.mk [(j, true)]) * FreeGroup.mk [(j, false)] = u.1
        rw [mul_assoc, hinv, mul_inv_cancel, mul_one]
    right_inv := fun v ↦ by
      by_cases h1 : isDangling ℓ r v j false
      · have hpif : pairingInvFun q j v = ((q j).symm ⟨v, h1⟩).1 := dite_eq_left h1
        have hpf : pairingFun q j ((q j).symm ⟨v, h1⟩).1 =
            (q j ⟨((q j).symm ⟨v, h1⟩).1, ((q j).symm ⟨v, h1⟩).2⟩).1 :=
          dite_eq_left ((q j).symm ⟨v, h1⟩).2
        rw [hpif, hpf]
        exact congrArg Subtype.val ((q j).apply_symm_apply ⟨v, h1⟩)
      · let v' : ballTree ℓ r := ⟨v.1 * FreeGroup.mk [(j, false)],
          Nat.not_lt.mp fun hlt ↦ h1 ((isDangling_def ℓ r v j false).2 hlt)⟩
        have hpif : pairingInvFun q j v = v' := dite_eq_right h1
        have hnot' : ¬ isDangling ℓ r v' j true := not_isDangling_mul_false _
        have hpf : pairingFun q j v' = ⟨v'.1 * FreeGroup.mk [(j, true)],
            Nat.not_lt.mp fun hlt ↦ hnot' ((isDangling_def ℓ r v' j true).2 hlt)⟩ :=
          dite_eq_right hnot'
        rw [hpif, hpf]
        apply Subtype.ext
        have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹ :=
          (FreeGroup.inv_mk_singleton (j, true)).symm
        change (v.1 * FreeGroup.mk [(j, false)]) * FreeGroup.mk [(j, true)] = v.1
        rw [mul_assoc, hinv, inv_mul_cancel, mul_one] }

@[simp] theorem pairingPerm_apply_of_dangling {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (u : ballTree ℓ r) (h : isDangling ℓ r u j true) :
    pairingPerm q j u = (q j ⟨u, h⟩).1 := by
  change pairingFun q j u = _
  exact dite_eq_left h

@[simp] theorem pairingPerm_apply_of_not_dangling {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (u : ballTree ℓ r) (h : ¬ isDangling ℓ r u j true) :
    (pairingPerm q j u).1 = u.1 * FreeGroup.mk [(j, true)] := by
  change (pairingFun q j u).1 = _
  exact congrArg Subtype.val (dite_eq_right h)

@[simp] theorem pairingPerm_symm_apply_of_dangling {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (v : ballTree ℓ r) (h : isDangling ℓ r v j false) :
    (pairingPerm q j).symm v = ((q j).symm ⟨v, h⟩).1 := by
  change pairingInvFun q j v = _
  exact dite_eq_left h

@[simp] theorem pairingPerm_symm_apply_of_not_dangling {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (v : ballTree ℓ r) (h : ¬ isDangling ℓ r v j false) :
    ((pairingPerm q j).symm v).1 = v.1 * FreeGroup.mk [(j, false)] := by
  change (pairingInvFun q j v).1 = _
  exact congrArg Subtype.val (dite_eq_right h)

/-- The finite cover `G_q` of the `ℓ`-petal rose attached to a boundary pairing `q : Pairing ℓ r`.
-/
@[instance_reducible] def pairingGraph (ℓ r : ℕ) (q : Pairing ℓ r) : SerreGraph :=
  coverOfPerm ℓ (pairingPerm q)

/-- Definitional unfolding of `pairingGraph`. -/
theorem pairingGraph_def (ℓ r : ℕ) (q : Pairing ℓ r) :
    pairingGraph ℓ r q = coverOfPerm ℓ (pairingPerm q) := rfl

private lemma walkEnd_pairingPerm_of_le {ℓ r : ℕ} (q : Pairing ℓ r) (u : ballTree ℓ r) :
    ∀ (L : List (Fin ℓ × Bool)),
      (∀ p : List (Fin ℓ × Bool), p <+: L → (u.1 * FreeGroup.mk p).toWord.length ≤ r) →
      (walkEnd (pairingPerm q) u (L.map some)).1 = u.1 * FreeGroup.mk L
  | [], _ => by simp [← FreeGroup.one_eq_mk]
  | (j, b) :: L, hpref => by
    have hstep_len : (u.1 * FreeGroup.mk [(j, b)]).toWord.length ≤ r :=
      hpref [(j, b)] ⟨L, rfl⟩
    have hnot : ¬ isDangling ℓ r u j b :=
      (isDangling_def ℓ r u j b).not.mpr (Nat.not_lt.mpr hstep_len)
    let u' : ballTree ℓ r := ⟨u.1 * FreeGroup.mk [(j, b)], hstep_len⟩
    have hstep : stepTarget (pairingPerm q) u (some (j, b)) = u' := by
      apply Subtype.ext
      cases b
      · rw [stepTarget_some, Bool.cond_false]
        exact pairingPerm_symm_apply_of_not_dangling q j u hnot
      · rw [stepTarget_some, Bool.cond_true, pairingPerm_apply_of_not_dangling q j u hnot]
    rw [List.map_cons, walkEnd_cons, hstep]
    have hih := walkEnd_pairingPerm_of_le q u' L fun p hp ↦ by
      have hp' : (j, b) :: p <+: (j, b) :: L := List.cons_prefix_cons.mpr ⟨rfl, hp⟩
      have := hpref ((j, b) :: p) hp'
      simpa [u', mul_assoc, FreeGroup.mul_mk] using this
    simpa [u', mul_assoc, FreeGroup.mul_mk] using hih

private lemma length_path_cast' {V : Type*} [Quiver V] {a b a' b' : V}
    (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    (p.cast ha hb).length = p.length := by
  subst ha hb
  rfl

/-- Every vertex `u : ballTree ℓ r` is joined to `1` by a path in `pairingGraph ℓ r q` of length
`u.1.toWord.length`, staying inside the tree part of `Λ_r`. -/
theorem exists_tree_path_pairingGraph {ℓ r : ℕ} (q : Pairing ℓ r) (u : ballTree ℓ r) :
    Nonempty ((pairingGraph ℓ r q).Path ⟨1, by simp⟩ u) ∧
      (pairingGraph ℓ r q).dist ⟨1, by simp⟩ u ≤ u.1.toWord.length := by
  let v₀ : ballTree ℓ r := ⟨1, by simp⟩
  have hpref : ∀ p : List (Fin ℓ × Bool), p <+: u.1.toWord →
      ((1 : FreeGroup (Fin ℓ)) * FreeGroup.mk p).toWord.length ≤ r := by
    intro p hp
    obtain ⟨t, ht⟩ := hp
    have hred : FreeGroup.IsReduced p :=
      FreeGroup.isReduced_toWord.infix ⟨[], t, by simpa using ht⟩
    rw [one_mul, FreeGroup.toWord_mk, hred.reduce_eq]
    have hlen : p.length ≤ u.1.toWord.length := by
      rw [← ht, List.length_append]
      omega
    exact hlen.trans u.2
  have hend : walkEnd (pairingPerm q) v₀ (u.1.toWord.map some) = u := by
    apply Subtype.ext
    rw [walkEnd_pairingPerm_of_le q v₀ u.1.toWord hpref, FreeGroup.mk_toWord, one_mul]
  let p : (pairingGraph ℓ r q).Path v₀ u :=
    (pathOfWord (pairingPerm q) v₀ u.1.toWord).cast rfl hend
  refine ⟨⟨p⟩, (SerreGraph.dist_le_length p).trans ?_⟩
  have hlen : p.length = u.1.toWord.length := by
    dsimp only [p]
    exact (@length_path_cast' (pairingGraph ℓ r q).V (pairingGraph ℓ r q).toQuiver _ _ _ _ rfl
      hend _).trans (length_pathOfWord _ v₀ _)
  exact hlen.le

/-- `pairingGraph ℓ r q` is connected for all `ℓ`, `r`, `q`. -/
theorem pairingGraph_connected (ℓ r : ℕ) (q : Pairing ℓ r) :
    (pairingGraph ℓ r q).Connected := by
  rw [(pairingGraph ℓ r q).connected_iff, (pairingGraph ℓ r q).preconnected_iff]
  refine ⟨⟨⟨1, by simp⟩⟩, fun a b ↦ ?_⟩
  obtain ⟨⟨pa⟩, _⟩ := exists_tree_path_pairingGraph q a
  obtain ⟨⟨pb⟩, _⟩ := exists_tree_path_pairingGraph q b
  exact ⟨pa.reverse.comp pb⟩

/-- Generator-inverting automorphism `x ↦ \tilde{x}` (`e_j^+ ↔ e_j^-`) of `FreeGroup (Fin ℓ)`. -/
noncomputable def flipGen (ℓ : ℕ) : FreeGroup (Fin ℓ) ≃* FreeGroup (Fin ℓ) where
  toFun := FreeGroup.lift fun j ↦ (FreeGroup.of j)⁻¹
  invFun := FreeGroup.lift fun j ↦ (FreeGroup.of j)⁻¹
  left_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of a => simp
    | inv_of a => simp
    | mul x y ihx ihy => simp [ihx, ihy]
  right_inv x := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of a => simp
    | inv_of a => simp
    | mul x y ihx ihy => simp [ihx, ihy]
  map_mul' x y := map_mul _ x y

@[simp] theorem flipGen_of (ℓ : ℕ) (j : Fin ℓ) :
    flipGen ℓ (FreeGroup.of j) = (FreeGroup.of j)⁻¹ := by
  change FreeGroup.lift (fun i ↦ (FreeGroup.of i)⁻¹) (FreeGroup.of j) = _
  simp

@[simp] theorem flipGen_symm (ℓ : ℕ) : (flipGen ℓ).symm = flipGen ℓ := rfl

@[simp] theorem flipGen_flipGen (ℓ : ℕ) (x : FreeGroup (Fin ℓ)) :
    flipGen ℓ (flipGen ℓ x) = x :=
  (flipGen ℓ).left_inv x

@[simp] theorem flipGen_mk (ℓ : ℕ) (L : List (Fin ℓ × Bool)) :
    flipGen ℓ (FreeGroup.mk L) = FreeGroup.mk (L.map fun a ↦ (a.1, !a.2)) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a L ih =>
    rcases a with ⟨j, b⟩
    rw [List.map_cons, ← List.singleton_append (l := L), ← FreeGroup.mul_mk,
      ← List.singleton_append (l := L.map _), ← FreeGroup.mul_mk, map_mul, ih]
    congr 1
    cases b
    · have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹ :=
        (FreeGroup.inv_mk_singleton (j, true)).symm
      rw [hinv, map_inv]
      change (flipGen ℓ (FreeGroup.of j))⁻¹ = FreeGroup.of j
      simp
    · change flipGen ℓ (FreeGroup.of j) = FreeGroup.mk [(j, false)]
      rw [flipGen_of]
      exact FreeGroup.inv_mk_singleton (j, true)

private lemma isReduced_map_flip (ℓ : ℕ) {L : List (Fin ℓ × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map fun a ↦ (a.1, !a.2)) := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
      have h1 := FreeGroup.isReduced_cons_cons.mp hL
      refine ⟨fun heq ↦ ?_, ih h1.2⟩
      have hb' : a.2 = b.2 := h1.1 heq
      cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all

@[simp] theorem toWord_flipGen (ℓ : ℕ) (x : FreeGroup (Fin ℓ)) :
    (flipGen ℓ x).toWord = x.toWord.map fun a ↦ (a.1, !a.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), flipGen_mk, FreeGroup.toWord_mk]
  exact (isReduced_map_flip ℓ FreeGroup.isReduced_toWord).reduce_eq

/-- Word length is invariant under `flipGen ℓ`. -/
theorem length_toWord_flipGen (ℓ : ℕ) (x : FreeGroup (Fin ℓ)) :
    (flipGen ℓ x).toWord.length = x.toWord.length := by
  simp

/-- The antipodal pairing `q_0 ∈ Q_r` matching each dangling `e_j^+` at `α` to `e_j^-` at
`\tilde{α} = flipGen ℓ α`. -/
noncomputable def invPairing (ℓ r : ℕ) : Pairing ℓ r := fun j ↦
  { toFun := fun ⟨⟨u, hu⟩, hd⟩ ↦
      have hd' := (isDangling_iff ℓ r ⟨u, hu⟩ j true).1 hd
      ⟨⟨flipGen ℓ u, by simpa using hu⟩,
        (isDangling_iff ℓ r ⟨flipGen ℓ u, by simpa using hu⟩ j false).2
          ⟨by simpa using hd'.1, by
            rw [toWord_flipGen, List.getLast?_map]
            intro h
            apply hd'.2
            cases hlast : u.toWord.getLast? with
            | none => simp [hlast] at h
            | some a =>
              rcases a with ⟨ja, ba⟩
              simp only [hlast, Option.map_some, Option.some.injEq, Prod.mk.injEq,
                Bool.not_false, Bool.not_eq_true'] at h
              simp [h.1, h.2]⟩⟩
    invFun := fun ⟨⟨u, hu⟩, hd⟩ ↦
      have hd' := (isDangling_iff ℓ r ⟨u, hu⟩ j false).1 hd
      ⟨⟨flipGen ℓ u, by simpa using hu⟩,
        (isDangling_iff ℓ r ⟨flipGen ℓ u, by simpa using hu⟩ j true).2
          ⟨by simpa using hd'.1, by
            rw [toWord_flipGen, List.getLast?_map]
            intro h
            apply hd'.2
            cases hlast : u.toWord.getLast? with
            | none => simp [hlast] at h
            | some a =>
              rcases a with ⟨ja, ba⟩
              simp only [hlast, Option.map_some, Option.some.injEq, Prod.mk.injEq,
                Bool.not_true, Bool.not_eq_false'] at h
              simp [h.1, h.2]⟩⟩
    left_inv := fun ⟨⟨u, hu⟩, hd⟩ ↦ by apply Subtype.ext; apply Subtype.ext; simp
    right_inv := fun ⟨⟨u, hu⟩, hd⟩ ↦ by apply Subtype.ext; apply Subtype.ext; simp }

@[simp] theorem invPairing_apply (ℓ r : ℕ) (j : Fin ℓ) (u : Dangling ℓ r j true) :
    ((invPairing ℓ r j u).1).1 = flipGen ℓ u.1.1 := rfl

@[simp] theorem invPairing_symm_apply (ℓ r : ℕ) (j : Fin ℓ) (u : Dangling ℓ r j false) :
    (((invPairing ℓ r j).symm u).1).1 = flipGen ℓ u.1.1 := rfl

end Pairings

section CosetCovers

/-- Right-multiplication action of generator `j` on right cosets `Quotient (rightRel H)`. -/
def cosetPerm {ℓ : ℕ} (H : Subgroup (FreeGroup (Fin ℓ))) :
    Fin ℓ → Equiv.Perm (Quotient (QuotientGroup.rightRel H)) := fun j ↦
  { toFun := Quotient.map (· * FreeGroup.of j) fun a b hab ↦ by
      change (QuotientGroup.rightRel H).r a b at hab
      change (QuotientGroup.rightRel H).r (a * FreeGroup.of j) (b * FreeGroup.of j)
      rw [QuotientGroup.rightRel_apply] at hab ⊢
      simpa [mul_assoc] using hab
    invFun := Quotient.map (· * (FreeGroup.of j)⁻¹) fun a b hab ↦ by
      change (QuotientGroup.rightRel H).r a b at hab
      change (QuotientGroup.rightRel H).r (a * (FreeGroup.of j)⁻¹) (b * (FreeGroup.of j)⁻¹)
      rw [QuotientGroup.rightRel_apply] at hab ⊢
      simpa [mul_assoc] using hab
    left_inv := fun x ↦ by
      induction x using Quotient.inductionOn with
      | h g => simp [mul_assoc]
    right_inv := fun x ↦ by
      induction x using Quotient.inductionOn with
      | h g => simp [mul_assoc] }

@[simp] theorem cosetPerm_apply {ℓ : ℕ} (H : Subgroup (FreeGroup (Fin ℓ))) (j : Fin ℓ)
    (g : FreeGroup (Fin ℓ)) :
    cosetPerm H j (Quotient.mk (QuotientGroup.rightRel H) g) =
      Quotient.mk (QuotientGroup.rightRel H) (g * FreeGroup.of j) := rfl

@[simp] theorem cosetPerm_symm_apply {ℓ : ℕ} (H : Subgroup (FreeGroup (Fin ℓ))) (j : Fin ℓ)
    (g : FreeGroup (Fin ℓ)) :
    (cosetPerm H j)⁻¹ (Quotient.mk (QuotientGroup.rightRel H) g) =
      Quotient.mk (QuotientGroup.rightRel H) (g * (FreeGroup.of j)⁻¹) := rfl

@[simp] theorem walkEnd_cosetPerm {ℓ : ℕ} (H : Subgroup (FreeGroup (Fin ℓ)))
    (g : FreeGroup (Fin ℓ)) (steps : List (Option (Fin ℓ × Bool))) :
    walkEnd (cosetPerm H) (Quotient.mk (QuotientGroup.rightRel H) g) steps =
      Quotient.mk (QuotientGroup.rightRel H) (g * walkWord steps) := by
  induction steps generalizing g with
  | nil => simp
  | cons s steps ih =>
    cases s with
    | none => simp [ih]
    | some p =>
      rcases p with ⟨j, b⟩
      cases b
      · have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ :=
          (FreeGroup.inv_mk_singleton (j, true)).symm
        rw [walkEnd_cons, stepTarget_some, Bool.cond_false, cosetPerm_symm_apply, ih,
          walkWord_cons_some, mul_assoc, hinv]
      · rw [walkEnd_cons, stepTarget_some, Bool.cond_true, cosetPerm_apply, ih,
          walkWord_cons_some, mul_assoc]
        rfl

/-- The right-coset cover of the `ℓ`-petal rose associated to a subgroup `H ≤ FreeGroup (Fin ℓ)`. -/
@[instance_reducible] def cosetCover (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) : SerreGraph :=
  coverOfPerm ℓ (cosetPerm H)

/-- Definitional unfolding of `cosetCover`. -/
theorem cosetCover_def (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) :
    cosetCover ℓ H = coverOfPerm ℓ (cosetPerm H) := rfl

/-- Every `cosetCover ℓ H` is connected. -/
theorem cosetCover_connected (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) :
    (cosetCover ℓ H).Connected := by
  rw [(cosetCover ℓ H).connected_iff, (cosetCover ℓ H).preconnected_iff]
  refine ⟨⟨Quotient.mk _ 1⟩, fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn with
  | h g₁ =>
    induction b using Quotient.inductionOn with
    | h g₂ =>
      have hend : walkEnd (cosetPerm H) (Quotient.mk (QuotientGroup.rightRel H) g₁)
          ((g₁⁻¹ * g₂).toWord.map some) = Quotient.mk (QuotientGroup.rightRel H) g₂ := by
        rw [walkEnd_cosetPerm, walkWord_def, List.filterMap_map]
        have hfm : List.filterMap (id ∘ some) (g₁⁻¹ * g₂).toWord = (g₁⁻¹ * g₂).toWord := by simp
        rw [hfm, FreeGroup.mk_toWord, mul_inv_cancel_left]
      exact ⟨(pathOfWord (cosetPerm H) (Quotient.mk _ g₁) (g₁⁻¹ * g₂).toWord).cast rfl hend⟩

/-- Number of vertices in `cosetCover ℓ H` equals `H.index`. -/
theorem card_cosetCover (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) :
    Nat.card (cosetCover ℓ H).V = H.index := by
  change Nat.card (Quotient (QuotientGroup.rightRel H)) = H.index
  have h1 := Subgroup.index_eq_card H
  have heq : Nat.card (Quotient (QuotientGroup.rightRel H)) =
      Nat.card (FreeGroup (Fin ℓ) ⧸ H) :=
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)
  exact heq.trans h1.symm

/-- Covering morphism `cosetCover ℓ H₂ → cosetCover ℓ H₁` induced by `H₂ ≤ H₁`. -/
def cosetCoverIncl (ℓ : ℕ) {H₁ H₂ : Subgroup (FreeGroup (Fin ℓ))} (hH : H₂ ≤ H₁) :
    (cosetCover ℓ H₂).Hom (cosetCover ℓ H₁) where
  mapV := Quotient.map id fun a b hab ↦ by
    change (QuotientGroup.rightRel H₂).r a b at hab
    change (QuotientGroup.rightRel H₁).r a b
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    exact hH hab
  mapE e := (Quotient.map id (fun a b hab ↦ by
    change (QuotientGroup.rightRel H₂).r a b at hab
    change (QuotientGroup.rightRel H₁).r a b
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    exact hH hab) e.1, e.2)
  map_src _ := rfl
  map_rev e := by
    rcases e with ⟨v, j, b⟩
    induction v using Quotient.inductionOn with
    | h g =>
      cases b <;> rfl

/-- When `H` is normal, left multiplication by `g` is a graph automorphism of `cosetCover ℓ H`. -/
def cosetCoverAut (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) [hN : H.Normal]
    (g : FreeGroup (Fin ℓ)) : SerreGraph.Aut (cosetCover ℓ H) where
  equivV :=
    { toFun := Quotient.map (g * ·) fun a b hab ↦ by
        change (QuotientGroup.rightRel H).r a b at hab
        change (QuotientGroup.rightRel H).r (g * a) (g * b)
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        simpa [mul_assoc] using hN.conj_mem _ hab g
      invFun := Quotient.map (g⁻¹ * ·) fun a b hab ↦ by
        change (QuotientGroup.rightRel H).r a b at hab
        change (QuotientGroup.rightRel H).r (g⁻¹ * a) (g⁻¹ * b)
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        simpa [mul_assoc] using hN.conj_mem _ hab g⁻¹
      left_inv := fun x ↦ by
        induction x using Quotient.inductionOn with
        | h x =>
          change Quotient.mk _ (g⁻¹ * (g * x)) = Quotient.mk _ x
          rw [inv_mul_cancel_left]
      right_inv := fun x ↦ by
        induction x using Quotient.inductionOn with
        | h x =>
          change Quotient.mk _ (g * (g⁻¹ * x)) = Quotient.mk _ x
          rw [mul_inv_cancel_left] }
  equivE :=
    { toFun := fun e ↦ (Quotient.map (g * ·) (fun a b hab ↦ by
        change (QuotientGroup.rightRel H).r a b at hab
        change (QuotientGroup.rightRel H).r (g * a) (g * b)
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        simpa [mul_assoc] using hN.conj_mem _ hab g) e.1, e.2)
      invFun := fun e ↦ (Quotient.map (g⁻¹ * ·) (fun a b hab ↦ by
        change (QuotientGroup.rightRel H).r a b at hab
        change (QuotientGroup.rightRel H).r (g⁻¹ * a) (g⁻¹ * b)
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        simpa [mul_assoc] using hN.conj_mem _ hab g⁻¹) e.1, e.2)
      left_inv := fun ⟨v, jb⟩ ↦ by
        induction v using Quotient.inductionOn with
        | h x =>
          change (Quotient.mk _ (g⁻¹ * (g * x)), jb) = (Quotient.mk _ x, jb)
          rw [inv_mul_cancel_left]
      right_inv := fun ⟨v, jb⟩ ↦ by
        induction v using Quotient.inductionOn with
        | h x =>
          change (Quotient.mk _ (g * (g⁻¹ * x)), jb) = (Quotient.mk _ x, jb)
          rw [mul_inv_cancel_left] }
  map_src _ := rfl
  map_rev e := by
    rcases e with ⟨v, j, b⟩
    induction v using Quotient.inductionOn with
    | h x =>
      cases b
      · change (Quotient.mk (QuotientGroup.rightRel H)
            (g * (x * (FreeGroup.of j)⁻¹)), j, true) =
          (Quotient.mk (QuotientGroup.rightRel H)
            ((g * x) * (FreeGroup.of j)⁻¹), j, true)
        rw [mul_assoc]
      · change (Quotient.mk (QuotientGroup.rightRel H)
            (g * (x * FreeGroup.of j)), j, false) =
          (Quotient.mk (QuotientGroup.rightRel H)
            ((g * x) * FreeGroup.of j), j, false)
        rw [mul_assoc]

@[simp] theorem cosetCoverAut_apply (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) [H.Normal]
    (g x : FreeGroup (Fin ℓ)) :
    (cosetCoverAut ℓ H g).equivV (Quotient.mk (QuotientGroup.rightRel H) x) =
      Quotient.mk (QuotientGroup.rightRel H) (g * x) := rfl

@[simp] theorem cosetCoverAut_mapE (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) [H.Normal]
    (g x : FreeGroup (Fin ℓ)) (jb : Fin ℓ × Bool) :
    (cosetCoverAut ℓ H g).equivE (Quotient.mk (QuotientGroup.rightRel H) x, jb) =
      (Quotient.mk (QuotientGroup.rightRel H) (g * x), jb) := rfl

/-- For a normal subgroup `H`, `Aut (cosetCover ℓ H)` acts vertex-transitively. -/
theorem cosetCover_transitive (ℓ : ℕ) (H : Subgroup (FreeGroup (Fin ℓ))) [H.Normal]
    (u v : (cosetCover ℓ H).V) :
    ∃ φ : SerreGraph.Aut (cosetCover ℓ H), φ.equivV u = v := by
  induction u using Quotient.inductionOn with
  | h g₁ =>
    induction v using Quotient.inductionOn with
    | h g₂ =>
      refine ⟨cosetCoverAut ℓ H (g₂ * g₁⁻¹), ?_⟩
      change Quotient.mk _ ((g₂ * g₁⁻¹) * g₁) = Quotient.mk _ g₂
      rw [inv_mul_cancel_right]

end CosetCovers

end Papers.arxiv_2011_05770
