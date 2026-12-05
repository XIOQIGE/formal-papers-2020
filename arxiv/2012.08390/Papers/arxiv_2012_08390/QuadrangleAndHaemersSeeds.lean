module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.PartialGeometry
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Generalized Quadrangle `GQ(5, 3)` and `Haemers(4)` Seed Graphs

Strongly regular seed graphs on `96` vertices from Sections 3.12 and 3.13 of Ferdinand Ihringer,
*Switching for Small Strongly Regular Graphs* (`arXiv:2012.08390`), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2012.08390».t2StarBlocks`,
  `Papers.«arxiv-2012.08390».isGeneralizedQuadrangle_t2Star`,
  `Papers.«arxiv-2012.08390».isGeneralizedQuadrangle_t2StarDual`,
  `Papers.«arxiv-2012.08390».isSRGWith_gq53`: Ahrens–Szekeres / Hall hyperoval generalized
  quadrangle `T_2^*(O)` of order `(3, 5)` over `𝔽₄`, its dual generalized quadrangle `GQ(5, 3)`,
  and proof that its collinearity graph is `SRG(96, 20, 4, 4)`.
- `Papers.«arxiv-2012.08390».haemersFourGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_haemersFourGraph`: Brouwer–van Lint `Haemers(4)` graph on
  `96` vertices and proof that it is `SRG(96, 19, 2, 4)`.
-/

public section

namespace Papers.arxiv_2012_08390

open Finset SimpleGraph

section GQ53AndHaemers4

/-- Local `Fintype` instance on `𝔽₄ = GaloisField 2 2`. -/
noncomputable local instance instFintypeGaloisField22Quadrangle : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite (GaloisField 2 2)

/-- Local `DecidableEq` instance on `𝔽₄ = GaloisField 2 2`. -/
noncomputable local instance instDecidableEqF4Quadrangle : DecidableEq (GaloisField 2 2) :=
  Classical.decEq (GaloisField 2 2)

private lemma card_galoisField22 : Fintype.card (GaloisField 2 2) = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num

lemma exists_f4Omega :
    ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 = ω + 1 ∧
      ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1 := by
  classical
  let F := GaloisField 2 2
  have hcard : Fintype.card F = 4 := card_galoisField22
  have hsub : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_pair (zero_ne_one (α := F)), Finset.card_univ, hcard]; omega
  obtain ⟨ω, _, hω_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω_not
  have hpow3 : ω ^ 3 = 1 := by
    have hp := FiniteField.pow_card_sub_one_eq_one ω hω_not.1; rwa [hcard] at hp
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [hpow3, sub_self]
  have hquad0 : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_not.2)
  have htwo : ∀ a : F, a + a = 0 := CharTwo.add_self_eq_zero
  have hω2 : ω ^ 2 = ω + 1 := by
    calc ω ^ 2 = ω ^ 2 + (ω + ω) + (1 + 1) := by rw [htwo ω, htwo 1, add_zero, add_zero]
      _ = (ω ^ 2 + ω + 1) + (ω + 1) := by ring
      _ = 0 + (ω + 1) := by rw [hquad0]
      _ = ω + 1 := zero_add _
  have hdistinct : ({0, 1, ω, ω + 1} : Finset F).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have h1 := congrArg (· + ω) h
      rw [CharTwo.add_self_eq_zero, add_right_comm, CharTwo.add_self_eq_zero, zero_add] at h1
      exact zero_ne_one h1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨Ne.symm hω_not.2, fun h ↦ hω_not.1 ?_⟩
      have h1 := congrArg (· + 1) h
      rw [htwo 1, add_assoc, htwo 1, add_zero] at h1; exact h1.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨zero_ne_one, Ne.symm hω_not.1, fun h ↦ hω_not.2 ?_⟩
      have h1 := congrArg (· + 1) h
      rw [zero_add, add_assoc, htwo 1, add_zero] at h1; exact h1.symm
  have huniv : ({0, 1, ω, ω + 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (hdistinct.trans hcard.symm)
  refine ⟨ω, hω_not.1, hω_not.2, hω2, fun x ↦ ?_⟩
  have hx : x ∈ ({0, 1, ω, ω + 1} : Finset F) := huniv ▸ Finset.mem_univ x
  simpa [or_assoc] using hx

/-- Primitive element `ω ∈ 𝔽₄` satisfying `ω^2 = ω + 1`. -/
noncomputable def f4Omega : GaloisField 2 2 :=
  Classical.choose exists_f4Omega

private lemma f4Omega_spec :
    f4Omega ≠ 0 ∧ f4Omega ≠ 1 ∧ f4Omega ^ 2 = f4Omega + 1 ∧
      ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 ∨ x = f4Omega ∨ x = f4Omega + 1 :=
  Classical.choose_spec exists_f4Omega

private lemma f4Omega_ne_zero : f4Omega ≠ 0 := f4Omega_spec.1
private lemma f4Omega_ne_one : f4Omega ≠ 1 := f4Omega_spec.2.1
private lemma f4Omega_sq : f4Omega ^ 2 = f4Omega + 1 := f4Omega_spec.2.2.1
private lemma f4_cases (x : GaloisField 2 2) :
    x = 0 ∨ x = 1 ∨ x = f4Omega ∨ x = f4Omega + 1 := f4Omega_spec.2.2.2 x

/-- Canonical bijection from `Fin 4` to `𝔽₄ = GaloisField 2 2` sending `0, 1, 2, 3` to
`0, 1, ω, ω + 1`. -/
noncomputable def f4Decode (a : Fin 4) : GaloisField 2 2 :=
  match a.1 with
  | 0 => 0
  | 1 => 1
  | 2 => f4Omega
  | _ => f4Omega + 1

/-- Explicit addition table on `Fin 4` corresponding to `𝔽₄` via `f4Decode`. -/
def f4Add (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 1 => 2 | 3, 2 => 1 | _, _ => 0

/-- Explicit multiplication table on `Fin 4` corresponding to `𝔽₄` via `f4Decode`. -/
def f4Mul (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => 0 | _, 0 => 0
  | 1, _ => b | _, 1 => a
  | 2, 2 => 3 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 2

private lemma f4Decode_injective : Function.Injective f4Decode := by
  have h2 : (1 : GaloisField 2 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have h01 : (0 : GaloisField 2 2) ≠ 1 := zero_ne_one
  have h0w : (0 : GaloisField 2 2) ≠ f4Omega := f4Omega_ne_zero.symm
  have h0w1 : (0 : GaloisField 2 2) ≠ f4Omega + 1 := fun h ↦ f4Omega_ne_one (by
    have h1 := congrArg (· + 1) h; rw [zero_add, add_assoc, h2, add_zero] at h1; exact h1.symm)
  have h1w : (1 : GaloisField 2 2) ≠ f4Omega := f4Omega_ne_one.symm
  have h1w1 : (1 : GaloisField 2 2) ≠ f4Omega + 1 := fun h ↦ f4Omega_ne_zero (by
    have h1 := congrArg (· + 1) h; rw [add_assoc, h2, add_zero] at h1; exact h1.symm)
  have hww1 : f4Omega ≠ f4Omega + 1 := fun h ↦ by
    have h1 := congrArg (· + f4Omega) h
    rw [CharTwo.add_self_eq_zero, add_right_comm, CharTwo.add_self_eq_zero, zero_add] at h1
    exact h01 h1
  intro a b h
  fin_cases a <;> fin_cases b <;> dsimp only [f4Decode] at h <;>
    first
    | rfl
    | exact absurd h h01
    | exact absurd h h01.symm
    | exact absurd h h0w
    | exact absurd h h0w.symm
    | exact absurd h h0w1
    | exact absurd h h0w1.symm
    | exact absurd h h1w
    | exact absurd h h1w.symm
    | exact absurd h h1w1
    | exact absurd h h1w1.symm
    | exact absurd h hww1
    | exact absurd h hww1.symm

private noncomputable def f4Equiv : Fin 4 ≃ GaloisField 2 2 :=
  Equiv.ofBijective f4Decode ⟨f4Decode_injective, fun x ↦ by
    rcases f4_cases x with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩⟩

private lemma f4Decode_add (a b : Fin 4) : f4Decode (f4Add a b) = f4Decode a + f4Decode b := by
  have h2 : ∀ x : GaloisField 2 2, x + x = 0 := CharTwo.add_self_eq_zero
  have hv0 : (0 : Fin 4).1 = 0 := rfl
  have hv1 : (1 : Fin 4).1 = 1 := rfl
  have hv2 : (2 : Fin 4).1 = 2 := rfl
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  fin_cases a <;> fin_cases b <;>
    simp only [f4Add, f4Decode, hv0, hv1, hv2, hv3, add_zero, zero_add, h2]
  · exact add_comm f4Omega (1 : GaloisField 2 2)
  · rw [add_comm (1 : GaloisField 2 2), add_assoc, h2, add_zero]
  · rw [← add_assoc, h2, zero_add]
  · rw [add_assoc, h2, add_zero]
  · rw [add_right_comm, h2, zero_add]

private lemma f4Decode_mul (a b : Fin 4) : f4Decode (f4Mul a b) = f4Decode a * f4Decode b := by
  have h2 : ∀ x : GaloisField 2 2, x + x = 0 := CharTwo.add_self_eq_zero
  have hw2 : f4Omega ^ 2 = f4Omega + 1 := f4Omega_sq
  have hv0 : (0 : Fin 4).1 = 0 := rfl
  have hv1 : (1 : Fin 4).1 = 1 := rfl
  have hv2 : (2 : Fin 4).1 = 2 := rfl
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  fin_cases a <;> fin_cases b <;>
    simp only [f4Mul, f4Decode, hv0, hv1, hv2, hv3, mul_zero, zero_mul, mul_one, one_mul]
  · calc f4Omega + 1 = f4Omega ^ 2 := hw2.symm
      _ = f4Omega * f4Omega := sq f4Omega
  · calc (1 : GaloisField 2 2) = f4Omega ^ 2 + f4Omega := by rw [hw2, add_right_comm, h2, zero_add]
      _ = f4Omega * (f4Omega + 1) := by ring
  · calc (1 : GaloisField 2 2) = f4Omega ^ 2 + f4Omega := by rw [hw2, add_right_comm, h2, zero_add]
      _ = (f4Omega + 1) * f4Omega := by ring
  · calc f4Omega = f4Omega ^ 2 + 1 + (f4Omega + f4Omega) := by
          rw [hw2, h2 f4Omega, add_zero, add_assoc, h2 1, add_zero]
      _ = (f4Omega + 1) * (f4Omega + 1) := by ring

/-- The `6` projective direction vectors of the standard hyperoval
`{(1, t, t²) | t ∈ 𝔽₄} ∪ {(0, 1, 0), (0, 0, 1)}` in `PG(2, 4)`. -/
noncomputable def t2StarHyperoval : Fin 6 → (Fin 3 → GaloisField 2 2)
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![1, 1, 1]
  | ⟨2, _⟩ => ![1, f4Omega, f4Omega + 1]
  | ⟨3, _⟩ => ![1, f4Omega + 1, f4Omega]
  | ⟨4, _⟩ => ![0, 1, 0]
  | _ => ![0, 0, 1]

/-- Canonical affine base point in `Fin 3 → GaloisField 2 2` for line `(i, u)` of `T_2^*(O)`. -/
noncomputable def t2StarBasePoint (l : Fin 6 × (Fin 2 → GaloisField 2 2)) :
    Fin 3 → GaloisField 2 2 :=
  if l.1.1 < 4 then ![0, l.2 0, l.2 1]
  else if l.1.1 = 4 then ![l.2 0, 0, l.2 1]
  else ![l.2 0, l.2 1, 0]

/-- Lines of the Ahrens–Szekeres / Hall generalized quadrangle `T_2^*(O)` of order `(3, 5)` on
`64` affine points `Fin 3 → GaloisField 2 2`, indexed by `Fin 6 × (Fin 2 → GaloisField 2 2)` (`96`
lines). -/
noncomputable def t2StarBlocks (l : Fin 6 × (Fin 2 → GaloisField 2 2)) :
    Finset (Fin 3 → GaloisField 2 2) :=
  @Finset.image (GaloisField 2 2) (Fin 3 → GaloisField 2 2)
    (inferInstanceAs (DecidableEq (Fin 3 → GaloisField 2 2)))
    (fun c : GaloisField 2 2 ↦ t2StarBasePoint l + c • t2StarHyperoval l.1) Finset.univ

private def ov4 : Fin 6 → Fin 3 → Fin 4
  | ⟨0, _⟩ => ![1, 0, 0] | ⟨1, _⟩ => ![1, 1, 1] | ⟨2, _⟩ => ![1, 2, 3]
  | ⟨3, _⟩ => ![1, 3, 2] | ⟨4, _⟩ => ![0, 1, 0] | _ => ![0, 0, 1]

private lemma t2StarHyperoval_eq_decode (i : Fin 6) (k : Fin 3) :
    t2StarHyperoval i k = f4Decode (ov4 i k) := by
  fin_cases i <;> fin_cases k <;> rfl

private lemma t2StarHyperoval_ne_zero (i : Fin 6) : t2StarHyperoval i ≠ 0 := by
  intro h
  have hc : ∀ k : Fin 3, ov4 i k = 0 := fun k ↦ f4Decode_injective (by
    rw [← t2StarHyperoval_eq_decode, h]; rfl)
  fin_cases i
  · exact absurd (hc 0) (by decide)
  · exact absurd (hc 0) (by decide)
  · exact absurd (hc 0) (by decide)
  · exact absurd (hc 0) (by decide)
  · exact absurd (hc 1) (by decide)
  · exact absurd (hc 2) (by decide)

private lemma t2StarHyperoval_pair_linIndep {i j : Fin 6} (hij : i ≠ j) :
    LinearIndependent (GaloisField 2 2) ![t2StarHyperoval i, t2StarHyperoval j] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨a', rfl⟩ := f4Equiv.surjective a
  obtain ⟨b', rfl⟩ := f4Equiv.surjective b
  have hdec : ∀ k : Fin 3,
      f4Add (f4Mul a' (ov4 i k)) (f4Mul b' (ov4 j k)) = 0 := fun k ↦ by
    apply f4Decode_injective
    rw [f4Decode_add, f4Decode_mul, f4Decode_mul, ← t2StarHyperoval_eq_decode,
      ← t2StarHyperoval_eq_decode]
    exact congrFun hab k
  have h0 : ∀ (i j : Fin 6) (a b : Fin 4), i ≠ j →
      (∀ k : Fin 3, f4Add (f4Mul a (ov4 i k)) (f4Mul b (ov4 j k)) = 0) →
      a = 0 ∧ b = 0 := by decide
  obtain ⟨ha0, hb0⟩ := h0 i j a' b' hij hdec
  subst ha0; subst hb0; exact ⟨rfl, rfl⟩

private lemma t2StarHyperoval_triple_linIndep_lt {i j k : Fin 6}
    (hij : i < j) (hjk : j < k) :
    LinearIndependent (GaloisField 2 2)
      ![t2StarHyperoval i, t2StarHyperoval j, t2StarHyperoval k] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨g0, hg0⟩ := f4Equiv.surjective (g 0)
  obtain ⟨g1, hg1⟩ := f4Equiv.surjective (g 1)
  obtain ⟨g2, hg2⟩ := f4Equiv.surjective (g 2)
  have hdec : ∀ r : Fin 3,
      f4Add (f4Add (f4Mul g0 (ov4 i r)) (f4Mul g1 (ov4 j r))) (f4Mul g2 (ov4 k r)) = 0 := by
    intro r
    apply f4Decode_injective
    rw [f4Decode_add, f4Decode_add, f4Decode_mul, f4Decode_mul, f4Decode_mul,
      ← t2StarHyperoval_eq_decode, ← t2StarHyperoval_eq_decode, ← t2StarHyperoval_eq_decode]
    have hgr := congrFun hg r
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgr
    change f4Equiv g0 * _ + f4Equiv g1 * _ + f4Equiv g2 * _ = f4Decode 0
    rw [hg0, hg1, hg2]; exact hgr
  let triples : List (Fin 6 × Fin 6 × Fin 6) :=
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 3, 4),
     (0, 3, 5), (0, 4, 5), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5), (1, 4, 5),
     (2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5)]
  have hmem_t : (i, j, k) ∈ triples := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [triples]
  have h0 : triples.all fun t ↦ (List.finRange 4).all fun a ↦
      (List.finRange 4).all fun b ↦ (List.finRange 4).all fun c ↦
        decide ((∀ r : Fin 3,
            f4Add (f4Add (f4Mul a (ov4 t.1 r)) (f4Mul b (ov4 t.2.1 r)))
              (f4Mul c (ov4 t.2.2 r)) = 0) → a = 0 ∧ b = 0 ∧ c = 0) := by decide
  have h1 := List.all_eq_true.mp h0 (i, j, k) hmem_t
  have h2 := List.all_eq_true.mp h1 g0 (List.mem_finRange g0)
  have h3 := List.all_eq_true.mp h2 g1 (List.mem_finRange g1)
  have h4 := decide_eq_true_eq.mp (List.all_eq_true.mp h3 g2 (List.mem_finRange g2))
  obtain ⟨ha, hb, hc⟩ := h4 hdec
  intro idx; fin_cases idx
  · change g 0 = 0; rw [← hg0, ha]; rfl
  · change g 1 = 0; rw [← hg1, hb]; rfl
  · change g 2 = 0; rw [← hg2, hc]; rfl

private lemma linearIndependent_triple_swap01 {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {u v w : V} (h : LinearIndependent R ![u, v, w]) :
    LinearIndependent R ![v, u, w] := by
  have heq : ![v, u, w] = ![u, v, w] ∘ Equiv.swap 0 1 := by
    ext r; fin_cases r <;> rfl
  rw [heq]; exact h.comp _ (Equiv.swap 0 1).injective

private lemma linearIndependent_triple_swap12 {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {u v w : V} (h : LinearIndependent R ![u, v, w]) :
    LinearIndependent R ![u, w, v] := by
  have heq : ![u, w, v] = ![u, v, w] ∘ Equiv.swap 1 2 := by
    ext r; fin_cases r <;> rfl
  rw [heq]; exact h.comp _ (Equiv.swap 1 2).injective

private lemma t2StarHyperoval_triple_linIndep_aux {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk_lt : j < k) :
    LinearIndependent (GaloisField 2 2)
      ![t2StarHyperoval i, t2StarHyperoval j, t2StarHyperoval k] := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact t2StarHyperoval_triple_linIndep_lt h1 hjk_lt
  · rcases lt_or_gt_of_ne hik with h2 | h2
    · exact linearIndependent_triple_swap01 (t2StarHyperoval_triple_linIndep_lt h1 h2)
    · exact linearIndependent_triple_swap01
        (linearIndependent_triple_swap12 (t2StarHyperoval_triple_linIndep_lt hjk_lt h2))

private lemma t2StarHyperoval_triple_linIndep {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    LinearIndependent (GaloisField 2 2)
      ![t2StarHyperoval i, t2StarHyperoval j, t2StarHyperoval k] := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact t2StarHyperoval_triple_linIndep_aux hij hik h
  · exact linearIndependent_triple_swap12
      (t2StarHyperoval_triple_linIndep_aux hik hij h)

private lemma existsUnique_t2Star_line (x : Fin 3 → GaloisField 2 2) (i : Fin 6) :
    ∃! u : Fin 2 → GaloisField 2 2, x ∈ t2StarBlocks (i, u) := by
  fin_cases i
  all_goals
    dsimp only [t2StarBlocks, t2StarBasePoint, t2StarHyperoval]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  · refine ⟨![x 1, x 2], ⟨x 0, by ext k; fin_cases k <;> simp⟩, fun u ⟨c, hc⟩ ↦ ?_⟩
    have h0 : c = x 0 := by simpa using congrFun hc 0
    have h1 : u 0 = x 1 := by simpa using congrFun hc 1
    have h2 : u 1 = x 2 := by simpa using congrFun hc 2
    ext k; fin_cases k <;> simp [h1, h2]
  · refine ⟨![x 1 - x 0, x 2 - x 0], ⟨x 0, by ext k; fin_cases k <;> simp⟩, fun u ⟨c, hc⟩ ↦ ?_⟩
    have h0 : c = x 0 := by simpa using congrFun hc 0
    have h1 : u 0 + c = x 1 := by simpa using congrFun hc 1
    have h2 : u 1 + c = x 2 := by simpa using congrFun hc 2
    subst h0; ext k; fin_cases k <;> simp [← h1, ← h2]
  · refine ⟨![x 1 - x 0 * f4Omega, x 2 - x 0 * (f4Omega + 1)],
      ⟨x 0, by ext k; fin_cases k <;> simp⟩, fun u ⟨c, hc⟩ ↦ ?_⟩
    have h0 : c = x 0 := by simpa using congrFun hc 0
    have h1 : u 0 + c * f4Omega = x 1 := by simpa using congrFun hc 1
    have h2 : u 1 + c * (f4Omega + 1) = x 2 := by simpa using congrFun hc 2
    subst h0; ext k; fin_cases k <;> simp [← h1, ← h2]
  · refine ⟨![x 1 - x 0 * (f4Omega + 1), x 2 - x 0 * f4Omega],
      ⟨x 0, by ext k; fin_cases k <;> simp⟩, fun u ⟨c, hc⟩ ↦ ?_⟩
    have h0 : c = x 0 := by simpa using congrFun hc 0
    have h1 : u 0 + c * (f4Omega + 1) = x 1 := by simpa using congrFun hc 1
    have h2 : u 1 + c * f4Omega = x 2 := by simpa using congrFun hc 2
    subst h0; ext k; fin_cases k <;> simp [← h1, ← h2]
  · refine ⟨![x 0, x 2], ⟨x 1, by ext k; fin_cases k <;> simp⟩, fun u ⟨c, hc⟩ ↦ ?_⟩
    have h0 : u 0 = x 0 := by simpa using congrFun hc 0
    have h1 : c = x 1 := by simpa using congrFun hc 1
    have h2 : u 1 = x 2 := by simpa using congrFun hc 2
    ext k; fin_cases k <;> simp [h0, h2]
  · refine ⟨![x 0, x 1], ⟨x 2, by ext k; fin_cases k <;> simp⟩, fun u ⟨c, hc⟩ ↦ ?_⟩
    have h0 : u 0 = x 0 := by simpa using congrFun hc 0
    have h1 : u 1 = x 1 := by simpa using congrFun hc 1
    have h2 : c = x 2 := by simpa using congrFun hc 2
    ext k; fin_cases k <;> simp [h0, h1]

private lemma t2Star_collinear_iff (x y : Fin 3 → GaloisField 2 2) :
    BlockIncidence.Collinear t2StarBlocks x y ↔
      ∃ (i : Fin 6) (c : GaloisField 2 2), y - x = c • t2StarHyperoval i := by
  classical
  constructor
  · rintro ⟨⟨i, u⟩, hx, hy⟩
    dsimp only [t2StarBlocks] at hx hy
    rcases Finset.mem_image.mp hx with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨c₂, _, rfl⟩
    exact ⟨i, c₂ - c₁, by rw [sub_smul]; abel⟩
  · rintro ⟨i, c, hdiff⟩
    obtain ⟨u, hxu, _⟩ := existsUnique_t2Star_line x i
    refine ⟨(i, u), hxu, ?_⟩
    dsimp only [t2StarBlocks] at hxu ⊢
    rcases Finset.mem_image.mp hxu with ⟨c₀, _, rfl⟩
    refine Finset.mem_image.mpr ⟨c₀ + c, Finset.mem_univ _, ?_⟩
    have hy : y = t2StarBasePoint (i, u) + c₀ • t2StarHyperoval i + c • t2StarHyperoval i := by
      rw [← hdiff]; abel
    rw [hy, add_smul, add_assoc]

private theorem isGeneralizedQuadrangle_t2Star_aux :
    IsGeneralizedQuadrangle t2StarBlocks 3 5 where
  lines_nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  card_lines l := by
    rw [t2StarBlocks, Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ by
      have hsub := sub_eq_zero.mpr (add_left_cancel h)
      rw [← sub_smul, smul_eq_zero] at hsub
      exact sub_eq_zero.mp (hsub.resolve_right (t2StarHyperoval_ne_zero l.1))),
      Finset.card_univ, card_galoisField22]
  card_pointPencil x := by
    classical
    have hp : BlockIncidence.pointPencil t2StarBlocks x =
        Finset.univ.image (fun i : Fin 6 ↦ (i, (existsUnique_t2Star_line x i).choose)) := by
      ext ⟨i, u⟩
      simp only [BlockIncidence.mem_pointPencil]
      refine ⟨fun hx ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl
        ((existsUnique_t2Star_line x i).unique
          (existsUnique_t2Star_line x i).choose_spec.1 hx)⟩, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
      exact (existsUnique_t2Star_line x j).choose_spec.1
    rw [hp, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  inter_lines_subsingleton l₁ l₂ hne x hx y hy := by
    classical
    by_contra hxy
    have hx1 : x ∈ t2StarBlocks l₁ := hx.1
    have hy1 : y ∈ t2StarBlocks l₁ := hy.1
    have hx2 : x ∈ t2StarBlocks l₂ := hx.2
    have hy2 : y ∈ t2StarBlocks l₂ := hy.2
    dsimp only [t2StarBlocks] at hx1 hy1 hx2 hy2
    rcases Finset.mem_image.mp hx1 with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hy1 with ⟨b₁, _, hy₁⟩
    rcases Finset.mem_image.mp hx2 with ⟨a₂, _, hx₂⟩
    rcases Finset.mem_image.mp hy2 with ⟨b₂, _, hy₂⟩
    have hdiff1 : y - (t2StarBasePoint l₁ + a₁ • t2StarHyperoval l₁.1) =
        (b₁ - a₁) • t2StarHyperoval l₁.1 := by rw [← hy₁, sub_smul]; abel
    have hdiff2 : y - (t2StarBasePoint l₁ + a₁ • t2StarHyperoval l₁.1) =
        (b₂ - a₂) • t2StarHyperoval l₂.1 := by
      calc y - (t2StarBasePoint l₁ + a₁ • t2StarHyperoval l₁.1) =
          (t2StarBasePoint l₂ + b₂ • t2StarHyperoval l₂.1) -
            (t2StarBasePoint l₂ + a₂ • t2StarHyperoval l₂.1) := by rw [← hy₂, ← hx₂]
        _ = (b₂ - a₂) • t2StarHyperoval l₂.1 := by rw [sub_smul]; abel
    have hba1 : b₁ - a₁ ≠ 0 := fun h0 ↦ hxy (by rw [← hy₁, sub_eq_zero.mp h0])
    have hi_eq : l₁.1 = l₂.1 := by
      by_contra hdir
      have hli := t2StarHyperoval_pair_linIndep hdir
      rw [LinearIndependent.pair_iff] at hli
      have hsum : (b₁ - a₁) • t2StarHyperoval l₁.1 +
          (-(b₂ - a₂)) • t2StarHyperoval l₂.1 = 0 := by
        rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero, ← hdiff1, ← hdiff2]
      exact hba1 (hli (b₁ - a₁) (-(b₂ - a₂)) hsum).1
    have hu_eq : l₁.2 = l₂.2 := by
      rcases l₁ with ⟨i₁, u₁⟩; rcases l₂ with ⟨i₂, u₂⟩; dsimp only at hi_eq; subst hi_eq
      exact (existsUnique_t2Star_line
        (t2StarBasePoint (i₁, u₁) + a₁ • t2StarHyperoval i₁) i₁).unique hx.1 hx.2
    exact hne (Prod.ext hi_eq hu_eq)
  existsUnique_collinear_on_line x l hx := by
    classical
    rcases l with ⟨i, u⟩
    let b := t2StarBasePoint (i, u)
    let L₀ : Finset (Fin 3 → GaloisField 2 2) :=
      Finset.univ.image (fun c : GaloisField 2 2 ↦ c • t2StarHyperoval i)
    have hL₀_card : L₀.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ by
        have hs := sub_eq_zero.mpr h
        rw [← sub_smul, smul_eq_zero] at hs
        exact sub_eq_zero.mp (hs.resolve_right (t2StarHyperoval_ne_zero i))),
        Finset.card_univ, card_galoisField22]
    have hxb_not : x - b ∉ L₀ := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩; apply hx
      dsimp only [t2StarBlocks]
      refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
      change b + c • t2StarHyperoval i = x; rw [hc]; abel
    let Dom := {j : Fin 6 // j ≠ i} × GaloisField 2 2 × {d : GaloisField 2 2 // d ≠ 0}
    let Cod := {v : Fin 3 → GaloisField 2 2 // v ∉ L₀}
    let φ : Dom → Cod := fun ⟨⟨j, hj⟩, c, ⟨d, hd⟩⟩ ↦
      ⟨c • t2StarHyperoval i + d • t2StarHyperoval j, fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨c', _, hc'⟩
        have hli := t2StarHyperoval_pair_linIndep hj.symm
        rw [LinearIndependent.pair_iff] at hli
        have hsum : (c - c') • t2StarHyperoval i + d • t2StarHyperoval j = 0 := by
          rw [sub_smul]
          calc c • t2StarHyperoval i - c' • t2StarHyperoval i + d • t2StarHyperoval j =
              (c • t2StarHyperoval i + d • t2StarHyperoval j) - c' • t2StarHyperoval i := by abel
            _ = 0 := sub_eq_zero.mpr hc'.symm
        exact hd (hli (c - c') d hsum).2⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨j₁, hj₁⟩, c₁, ⟨d₁, hd₁⟩⟩ ⟨⟨j₂, hj₂⟩, c₂, ⟨d₂, hd₂⟩⟩ h
      have heq : c₁ • t2StarHyperoval i + d₁ • t2StarHyperoval j₁ =
          c₂ • t2StarHyperoval i + d₂ • t2StarHyperoval j₂ := congrArg Subtype.val h
      by_cases hj12 : j₁ = j₂
      · subst hj12
        have hli := t2StarHyperoval_pair_linIndep hj₁.symm
        rw [LinearIndependent.pair_iff] at hli
        have hsum : (c₁ - c₂) • t2StarHyperoval i + (d₁ - d₂) • t2StarHyperoval j₁ = 0 := by
          rw [sub_smul, sub_smul]
          calc c₁ • t2StarHyperoval i - c₂ • t2StarHyperoval i +
              (d₁ • t2StarHyperoval j₁ - d₂ • t2StarHyperoval j₁) =
              (c₁ • t2StarHyperoval i + d₁ • t2StarHyperoval j₁) -
              (c₂ • t2StarHyperoval i + d₂ • t2StarHyperoval j₁) := by abel
            _ = 0 := sub_eq_zero.mpr heq
        obtain ⟨hc, hd⟩ := hli (c₁ - c₂) (d₁ - d₂) hsum
        have hceq : c₁ = c₂ := sub_eq_zero.mp hc
        have hdeq : d₁ = d₂ := sub_eq_zero.mp hd
        subst hceq; subst hdeq; rfl
      · have hli := t2StarHyperoval_triple_linIndep hj₁.symm hj₂.symm hj12
        rw [Fintype.linearIndependent_iff] at hli
        let g : Fin 3 → GaloisField 2 2 := ![c₁ - c₂, d₁, -d₂]
        have hsum : ∑ r : Fin 3,
            g r • ![t2StarHyperoval i, t2StarHyperoval j₁, t2StarHyperoval j₂] r = 0 := by
          simp only [g, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, sub_smul]
          calc c₁ • t2StarHyperoval i - c₂ • t2StarHyperoval i + d₁ • t2StarHyperoval j₁ +
              (-d₂) • t2StarHyperoval j₂ =
              (c₁ • t2StarHyperoval i + d₁ • t2StarHyperoval j₁) -
              (c₂ • t2StarHyperoval i + d₂ • t2StarHyperoval j₂) := by rw [neg_smul]; abel
            _ = 0 := sub_eq_zero.mpr heq
        exact False.elim (hd₁ (hli g hsum 1))
    have hcard_eq : Fintype.card Dom = Fintype.card Cod := by
      have hc1 : Fintype.card {j : Fin 6 // j ≠ i} = 5 := by
        simp [Fintype.card_subtype_compl]
      have hc2 : Fintype.card {d : GaloisField 2 2 // d ≠ 0} = 3 := by
        simp [Fintype.card_subtype_compl, card_galoisField22]
      have hc3 : Fintype.card Cod = 60 := by
        dsimp only [Cod]
        simp [Fintype.card_subtype_compl, card_galoisField22, hL₀_card]
      dsimp only [Dom]
      rw [Fintype.card_prod, Fintype.card_prod, hc1, card_galoisField22, hc2, hc3]
    obtain ⟨⟨⟨j, hj⟩, c, ⟨d, hd⟩⟩, hφ_eq⟩ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩).2 ⟨x - b, hxb_not⟩
    have hxb_eq : x - b = c • t2StarHyperoval i + d • t2StarHyperoval j :=
      (congrArg Subtype.val hφ_eq).symm
    refine ⟨b + c • t2StarHyperoval i,
      ⟨by dsimp only [t2StarBlocks]; exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩,
        (t2Star_collinear_iff x (b + c • t2StarHyperoval i)).mpr ⟨j, -d, ?_⟩⟩,
      fun y ⟨hyL, hycol⟩ ↦ ?_⟩
    · rw [neg_smul]
      calc b + c • t2StarHyperoval i - x = (c • t2StarHyperoval i) - (x - b) := by abel
        _ = -(d • t2StarHyperoval j) := by rw [hxb_eq]; abel
    · dsimp only [t2StarBlocks] at hyL
      rcases Finset.mem_image.mp hyL with ⟨c', _, rfl⟩
      obtain ⟨j', d', hdiff'⟩ := (t2Star_collinear_iff x (b + c' • t2StarHyperoval i)).mp hycol
      have hd'_ne : d' ≠ 0 := fun hd0 ↦ hx (by
        have hxy : b + c' • t2StarHyperoval i = x := sub_eq_zero.mp (by rw [hdiff', hd0, zero_smul])
        dsimp only [t2StarBlocks]
        rw [← hxy]; exact Finset.mem_image.mpr ⟨c', Finset.mem_univ _, rfl⟩)
      have hj'_ne : j' ≠ i := fun hji ↦ hxb_not (by
        subst hji
        refine Finset.mem_image.mpr ⟨c' - d', Finset.mem_univ _, ?_⟩
        rw [sub_smul]
        calc c' • t2StarHyperoval j' - d' • t2StarHyperoval j' =
            (b + c' • t2StarHyperoval j' - x) + (x - b) - d' • t2StarHyperoval j' := by abel
          _ = x - b := by rw [hdiff']; abel)
      let p' : Dom := ⟨⟨j', hj'_ne⟩, c', ⟨-d', neg_ne_zero.mpr hd'_ne⟩⟩
      let p : Dom := ⟨⟨j, hj⟩, c, ⟨d, hd⟩⟩
      have hφ_eq' : φ p' = ⟨x - b, hxb_not⟩ := by
        apply Subtype.ext; dsimp only [φ, p']; rw [neg_smul]
        calc c' • t2StarHyperoval i + -(d' • t2StarHyperoval j') =
            (b + c' • t2StarHyperoval i - x) + (x - b) - d' • t2StarHyperoval j' := by abel
          _ = x - b := by rw [hdiff']; abel
      have hp_eq : p' = p := hφ_inj (hφ_eq'.trans hφ_eq.symm)
      have hc_eq : c' = c := congrArg (fun q : Dom ↦ q.2.1) hp_eq
      rw [hc_eq]

/-- The incidence structure `t2StarBlocks` is a generalized quadrangle `GQ(3, 5)` on `64` points
and `96` lines (Section 3.13). -/
theorem isGeneralizedQuadrangle_t2Star
    (instL : Fintype (Fin 6 × (Fin 2 → GaloisField 2 2))) :
    let _ := instL; IsGeneralizedQuadrangle t2StarBlocks 3 5 := by
  let _ := instL
  convert isGeneralizedQuadrangle_t2Star_aux

/-- Dual generalized quadrangle `GQ(5, 3)` on the `96` lines of `T_2^*(O)` (Section 3.13). -/
theorem isGeneralizedQuadrangle_t2StarDual
    (instL : Fintype (Fin 6 × (Fin 2 → GaloisField 2 2)))
    (instP : Fintype (Fin 3 → GaloisField 2 2)) :
    let _ := instL; let _ := instP
    IsGeneralizedQuadrangle (BlockIncidence.pointPencil t2StarBlocks) 5 3 := by
  let _ := instL
  let _ := instP
  have _ : IsGeneralizedQuadrangle t2StarBlocks 3 5 := isGeneralizedQuadrangle_t2Star instL
  have hpg : BlockIncidence.IsPartialGeometry t2StarBlocks 3 5 1 :=
    IsGeneralizedQuadrangle.isPartialGeometry
  exact (BlockIncidence.isPartialGeometry_one_iff_isGeneralizedQuadrangle _ 5 3).mp hpg.dual

/-- The collinearity graph of `GQ(5, 3)` is strongly regular with parameters `(96, 20, 4, 4)`
(Section 3.13). -/
theorem isSRGWith_gq53
    (instL : Fintype (Fin 6 × (Fin 2 → GaloisField 2 2)))
    [DecidableRel (let _ := instL
      BlockIncidence.collinearityGraph (BlockIncidence.pointPencil t2StarBlocks)).Adj] :
    let _ := instL
    (BlockIncidence.collinearityGraph (BlockIncidence.pointPencil t2StarBlocks)).IsSRGWith
      96 20 4 4 := by
  let _ := instL
  let _ : Fintype (Fin 3 → GaloisField 2 2) := Fintype.ofFinite _
  have _ : IsGeneralizedQuadrangle (BlockIncidence.pointPencil t2StarBlocks) 5 3 :=
    isGeneralizedQuadrangle_t2StarDual instL inferInstance
  simpa using IsGeneralizedQuadrangle.isSRGWith_collinearityGraph
    (blocks := BlockIncidence.pointPencil t2StarBlocks) (s := 5) (t := 3) (by decide)

private def haemersSlope4 : Fin 6 → Fin 6 → Fin 4
  | ⟨0, _⟩, ⟨2, _⟩ => 0 | ⟨0, _⟩, ⟨3, _⟩ => 1 | ⟨0, _⟩, ⟨4, _⟩ => 2 | ⟨0, _⟩, ⟨5, _⟩ => 3
  | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 0 | ⟨1, _⟩, ⟨4, _⟩ => 3 | ⟨1, _⟩, ⟨5, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨4, _⟩ => 2 | ⟨2, _⟩, ⟨5, _⟩ => 3
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨1, _⟩ => 0 | ⟨3, _⟩, ⟨4, _⟩ => 3 | ⟨3, _⟩, ⟨5, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => 0 | ⟨4, _⟩, ⟨1, _⟩ => 1 | ⟨4, _⟩, ⟨2, _⟩ => 2 | ⟨4, _⟩, ⟨3, _⟩ => 3
  | ⟨5, _⟩, ⟨0, _⟩ => 1 | ⟨5, _⟩, ⟨1, _⟩ => 0 | ⟨5, _⟩, ⟨2, _⟩ => 3 | ⟨5, _⟩, ⟨3, _⟩ => 2
  | _, _ => 0

/-- Slope matrix `A_{i,j} ∈ 𝔽₄` defining the Brouwer–van Lint `Haemers(4)` graph on
`Fin 6 × (Fin 2 → GaloisField 2 2)`. -/
noncomputable def haemersSlope (i j : Fin 6) : GaloisField 2 2 :=
  f4Decode (haemersSlope4 i j)

/-- The `Haemers(4)` graph on `96` vertices `Fin 6 × (Fin 2 → GaloisField 2 2)` (Section 3.12,
Brouwer–van Lint §8.A): `(i, x)` and `(j, y)` are adjacent iff either `i = j`, `x₀ = y₀`, and
`x₁ ≠ y₁`, or `⌊i/2⌋ ≠ ⌊j/2⌋` and `x₁ - y₁ = A_{i,j} x₀ - A_{j,i} y₀`. -/
def haemersFourGraph : SimpleGraph (Fin 6 × (Fin 2 → GaloisField 2 2)) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 0 = v.2 0 ∧ u.2 1 ≠ v.2 1) ∨
    (u.1.1 / 2 ≠ v.1.1 / 2 ∧
      u.2 1 - v.2 1 = haemersSlope u.1 v.1 * u.2 0 - haemersSlope v.1 u.1 * v.2 0)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hi, h0, h1⟩ | ⟨hp, heq⟩
    · exact Or.inl ⟨hi.symm, h0.symm, h1.symm⟩
    · refine Or.inr ⟨hp.symm, ?_⟩
      calc v.2 1 - u.2 1 = -(u.2 1 - v.2 1) := (neg_sub _ _).symm
        _ = -(haemersSlope u.1 v.1 * u.2 0 - haemersSlope v.1 u.1 * v.2 0) := by rw [heq]
        _ = haemersSlope v.1 u.1 * v.2 0 - haemersSlope u.1 v.1 * u.2 0 := by ring⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, h1⟩ | ⟨hp, _⟩
    · exact h1 rfl
    · exact hp rfl⟩

/-- Classical decidable adjacency instance for `haemersFourGraph`. -/
noncomputable instance instDecidableRelHaemersFourGraphAdj :
    DecidableRel haemersFourGraph.Adj :=
  Classical.decRel _

/-- Adjacency characterization for `haemersFourGraph`. -/
@[simp, grind =]
lemma haemersFourGraph_adj (u v : Fin 6 × (Fin 2 → GaloisField 2 2)) :
    haemersFourGraph.Adj u v ↔
      (u.1 = v.1 ∧ u.2 0 = v.2 0 ∧ u.2 1 ≠ v.2 1) ∨
      (u.1.1 / 2 ≠ v.1.1 / 2 ∧
        u.2 1 - v.2 1 = haemersSlope u.1 v.1 * u.2 0 - haemersSlope v.1 u.1 * v.2 0) :=
  Iff.rfl

private lemma haemersSlope_ne_of_diff_pair {i j k : Fin 6}
    (hij : i.1 / 2 ≠ j.1 / 2) (hki : k.1 / 2 ≠ i.1 / 2) (hkj : k.1 / 2 ≠ j.1 / 2) :
    haemersSlope k i ≠ haemersSlope k j := by
  have h4 : ∀ i j k : Fin 6, i.1 / 2 ≠ j.1 / 2 → k.1 / 2 ≠ i.1 / 2 → k.1 / 2 ≠ j.1 / 2 →
      haemersSlope4 k i ≠ haemersSlope4 k j := by decide
  exact fun h ↦ h4 i j k hij hki hkj (f4Decode_injective h)

private lemma haemersSlope_ne_of_same_pair {i j k : Fin 6}
    (hij : i ≠ j) (hp : i.1 / 2 = j.1 / 2) (hki : k.1 / 2 ≠ i.1 / 2) :
    haemersSlope k i ≠ haemersSlope k j := by
  have h4 : ∀ i j k : Fin 6, i ≠ j → i.1 / 2 = j.1 / 2 → k.1 / 2 ≠ i.1 / 2 →
      haemersSlope4 k i ≠ haemersSlope4 k j := by decide
  exact fun h ↦ h4 i j k hij hp hki (f4Decode_injective h)

private lemma existsUnique_haemersSlope (i : Fin 6) (c : GaloisField 2 2) :
    ∃! k : Fin 6, k.1 / 2 ≠ i.1 / 2 ∧ haemersSlope i k = c := by
  obtain ⟨c', rfl⟩ := f4Equiv.surjective c
  have h4 : ∀ (i : Fin 6) (c : Fin 4),
      ∃ k : Fin 6, (k.1 / 2 ≠ i.1 / 2 ∧ haemersSlope4 i k = c) ∧
        ∀ k' : Fin 6, (k'.1 / 2 ≠ i.1 / 2 ∧ haemersSlope4 i k' = c) → k' = k := by decide
  obtain ⟨k, ⟨hkp, hkc⟩, huniq⟩ := h4 i c'
  refine ⟨k, ⟨hkp, congrArg f4Decode hkc⟩, fun k' ⟨hkp', hkc'⟩ ↦ ?_⟩
  exact huniq k' ⟨hkp', f4Decode_injective hkc'⟩

private noncomputable def haemersNbrFiber (u : Fin 6 × (Fin 2 → GaloisField 2 2)) (k : Fin 6) :
    Finset (Fin 2 → GaloisField 2 2) :=
  @Finset.filter (Fin 2 → GaloisField 2 2) (fun z ↦ haemersFourGraph.Adj u (k, z))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_haemersNbrFiber (u : Fin 6 × (Fin 2 → GaloisField 2 2)) (k : Fin 6)
    (z : Fin 2 → GaloisField 2 2) :
    z ∈ haemersNbrFiber u k ↔ haemersFourGraph.Adj u (k, z) := by
  classical
  simp [haemersNbrFiber]

private lemma card_haemersNbrFiber_self (i : Fin 6) (x : Fin 2 → GaloisField 2 2) :
    (haemersNbrFiber (i, x) i).card = 3 := by
  classical
  have heq : haemersNbrFiber (i, x) i =
      ((Finset.univ : Finset (GaloisField 2 2)).erase (x 1)).image (fun t ↦ ![x 0, t]) := by
    ext z
    simp only [mem_haemersNbrFiber, haemersFourGraph_adj, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro (⟨_, h0, h1⟩ | ⟨hp, _⟩)
      · refine ⟨z 1, Ne.symm h1, ?_⟩
        ext r; fin_cases r <;> simp [h0]
      · exact False.elim (hp rfl)
    · rintro ⟨t, ht, rfl⟩; exact Or.inl ⟨trivial, by simp, by simp [Ne.symm ht]⟩
  rw [heq, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by simpa using congrFun h 1),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_galoisField22]

private lemma card_haemersNbrFiber_other (i k : Fin 6) (x : Fin 2 → GaloisField 2 2)
    (hp : i.1 / 2 ≠ k.1 / 2) :
    (haemersNbrFiber (i, x) k).card = 4 := by
  classical
  have hik : i ≠ k := fun h ↦ hp (by rw [h])
  have heq : haemersNbrFiber (i, x) k =
      (Finset.univ : Finset (GaloisField 2 2)).image
        (fun t ↦ ![t, x 1 - haemersSlope i k * x 0 + haemersSlope k i * t]) := by
    ext z
    simp only [mem_haemersNbrFiber, haemersFourGraph_adj, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h1⟩)
      · exact False.elim (hik h)
      · refine ⟨z 0, ?_⟩
        ext r; fin_cases r
        · rfl
        · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          calc x 1 - haemersSlope i k * x 0 + haemersSlope k i * z 0 =
              x 1 - (x 1 - z 1) := by rw [h1]; ring
            _ = z 1 := by ring
    · rintro ⟨t, rfl⟩
      refine Or.inr ⟨hp, ?_⟩
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [heq, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by simpa using congrFun h 0),
    Finset.card_univ, card_galoisField22]

private noncomputable def haemersCnFiber (u v : Fin 6 × (Fin 2 → GaloisField 2 2)) (k : Fin 6) :
    Finset (Fin 2 → GaloisField 2 2) :=
  @Finset.filter (Fin 2 → GaloisField 2 2)
    (fun z ↦ haemersFourGraph.Adj u (k, z) ∧ haemersFourGraph.Adj v (k, z))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_haemersCnFiber (u v : Fin 6 × (Fin 2 → GaloisField 2 2)) (k : Fin 6)
    (z : Fin 2 → GaloisField 2 2) :
    z ∈ haemersCnFiber u v k ↔ haemersFourGraph.Adj u (k, z) ∧ haemersFourGraph.Adj v (k, z) := by
  classical
  simp [haemersCnFiber]

private lemma card_haemersCommonNeighbors_eq_sum
    [DecidableRel haemersFourGraph.Adj]
    (u v : Fin 6 × (Fin 2 → GaloisField 2 2)) :
    Fintype.card (haemersFourGraph.commonNeighbors u v) =
      ∑ k : Fin 6, (haemersCnFiber u v k).card := by
  classical
  have hbi : (Finset.univ.filter fun w : Fin 6 × (Fin 2 → GaloisField 2 2) ↦
      haemersFourGraph.Adj u w ∧ haemersFourGraph.Adj v w) =
      Finset.univ.biUnion (fun k : Fin 6 ↦ (haemersCnFiber u v k).image (fun z ↦ (k, z))) := by
    ext ⟨k, z⟩
    simp [mem_haemersCnFiber]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))
      (fun k : Fin 6 ↦ (haemersCnFiber u v k).image (fun z ↦ (k, z))) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨k, z⟩ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, h1'⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
    exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  rw [← Set.toFinset_card]
  have hset : (haemersFourGraph.commonNeighbors u v).toFinset =
      Finset.univ.filter fun w ↦ haemersFourGraph.Adj u w ∧ haemersFourGraph.Adj v w := by
    ext w; simp [SimpleGraph.mem_commonNeighbors]
  rw [hset, hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun k _ ↦
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)

private lemma card_haemersCnFiber_eq_zero_of_pair {i k : Fin 6}
    (x : Fin 2 → GaloisField 2 2) (v : Fin 6 × (Fin 2 → GaloisField 2 2))
    (hki : k ≠ i) (hp : k.1 / 2 = i.1 / 2) :
    (haemersCnFiber (i, x) v k).card = 0 := by
  rw [Finset.card_eq_zero]; ext z
  simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.notMem_empty, iff_false, not_and]
  rintro (⟨hik, _⟩ | ⟨hpk, _⟩) _
  · exact hki hik.symm
  · exact hpk hp.symm

private lemma card_haemersCnFiber_cross {i j k : Fin 6}
    (x y : Fin 2 → GaloisField 2 2)
    (hki : k.1 / 2 ≠ i.1 / 2) (hkj : k.1 / 2 ≠ j.1 / 2)
    (hsl : haemersSlope k i ≠ haemersSlope k j) :
    (haemersCnFiber (i, x) (j, y) k).card = 1 := by
  have hik : i ≠ k := fun h ↦ hki (by rw [h])
  have hjk : j ≠ k := fun h ↦ hkj (by rw [h])
  let a := haemersSlope k i - haemersSlope k j
  let b := (y 1 - haemersSlope j k * y 0) - (x 1 - haemersSlope i k * x 0)
  have ha0 : a ≠ 0 := sub_ne_zero.mpr hsl
  let t₀ := b * a⁻¹
  rw [Finset.card_eq_one]
  refine ⟨![t₀, x 1 - haemersSlope i k * x 0 + haemersSlope k i * t₀], ?_⟩
  ext z
  simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hi, _⟩ | ⟨_, h1⟩, ⟨hj, _⟩ | ⟨_, h2⟩⟩
    · exact False.elim (hik hi)
    · exact False.elim (hik hi)
    · exact False.elim (hjk hj)
    · have hlin : a * z 0 = b := by
        calc a * z 0 = (x 1 - z 1) - (y 1 - z 1) +
            (haemersSlope k i * z 0 - haemersSlope k j * z 0) - (x 1 - y 1) := by ring
          _ = (haemersSlope i k * x 0 - haemersSlope k i * z 0) -
              (haemersSlope j k * y 0 - haemersSlope k j * z 0) +
              (haemersSlope k i * z 0 - haemersSlope k j * z 0) - (x 1 - y 1) := by rw [← h1, ← h2]
          _ = b := by dsimp only [b]; ring
      have hz0 : z 0 = t₀ := by
        dsimp only [t₀]
        calc z 0 = z 0 * a * a⁻¹ := (mul_inv_cancel_right₀ ha0 (z 0)).symm
          _ = a * z 0 * a⁻¹ := by rw [mul_comm (z 0) a]
          _ = b * a⁻¹ := by rw [hlin]
      ext r; fin_cases r
      · exact hz0
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← hz0]
        calc z 1 = x 1 - (x 1 - z 1) := by ring
          _ = x 1 - haemersSlope i k * x 0 + haemersSlope k i * z 0 := by rw [h1]; ring
  · rintro rfl
    refine ⟨Or.inr ⟨hki.symm, ?_⟩, Or.inr ⟨hkj.symm, ?_⟩⟩
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hat₀ : a * t₀ = b := by
        dsimp only [t₀]; rw [mul_comm a, inv_mul_cancel_right₀ ha0]
      calc y 1 - (x 1 - haemersSlope i k * x 0 + haemersSlope k i * t₀) =
          b + haemersSlope j k * y 0 - haemersSlope k i * t₀ := by dsimp only [b]; ring
        _ = a * t₀ + haemersSlope j k * y 0 - haemersSlope k i * t₀ := by rw [hat₀]
        _ = haemersSlope j k * y 0 - haemersSlope k j * t₀ := by dsimp only [a]; ring

private lemma card_haemersCnFiber_endpoint {i j : Fin 6}
    (x y : Fin 2 → GaloisField 2 2) (hp : i.1 / 2 ≠ j.1 / 2) :
    (haemersCnFiber (i, x) (j, y) i).card =
      if y 1 - x 1 = haemersSlope j i * y 0 - haemersSlope i j * x 0 then 0 else 1 := by
  classical
  have hij : i ≠ j := fun h ↦ hp (by rw [h])
  let z₀ : Fin 2 → GaloisField 2 2 :=
    ![x 0, y 1 - haemersSlope j i * y 0 + haemersSlope i j * x 0]
  split_ifs with heq
  · rw [Finset.card_eq_zero]; ext z
    simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.notMem_empty, iff_false, not_and]
    rintro (⟨_, hz0, hz1⟩ | ⟨hii, _⟩) (⟨hji, _⟩ | ⟨_, h2⟩)
    · exact hij hji.symm
    · apply hz1
      have hy1 : y 1 = x 1 + haemersSlope j i * y 0 - haemersSlope i j * x 0 := by
        calc y 1 = x 1 + (y 1 - x 1) := by ring
          _ = x 1 + haemersSlope j i * y 0 - haemersSlope i j * x 0 := by rw [heq]; ring
      calc x 1 = y 1 - (haemersSlope j i * y 0 - haemersSlope i j * x 0) := by rw [hy1]; ring
        _ = (y 1 - z 1) + z 1 - (haemersSlope j i * y 0 - haemersSlope i j * x 0) := by ring
        _ = z 1 := by rw [h2, hz0]; ring
    · exact hii rfl
    · exact hii rfl
  · rw [Finset.card_eq_one]; refine ⟨z₀, ?_⟩; ext z
    simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hz0, _⟩ | ⟨hii, _⟩, ⟨hji, _⟩ | ⟨_, h2⟩⟩
      · exact False.elim (hij hji.symm)
      · ext r; fin_cases r
        · simp [z₀, hz0]
        · dsimp only [z₀]
          change z 1 = y 1 - haemersSlope j i * y 0 + haemersSlope i j * x 0
          calc z 1 = y 1 - (y 1 - z 1) := by ring
            _ = y 1 - haemersSlope j i * y 0 + haemersSlope i j * x 0 := by rw [h2, hz0]; ring
      · exact False.elim (hij hji.symm)
      · exact False.elim (hii rfl)
    · rintro rfl
      refine ⟨Or.inl ⟨trivial, ?_, ?_⟩, Or.inr ⟨hp.symm, ?_⟩⟩
      · simp [z₀]
      · simp only [z₀, Matrix.cons_val_one, Matrix.cons_val_zero]
        intro h1; apply heq
        calc y 1 - x 1 = y 1 - (y 1 - haemersSlope j i * y 0 + haemersSlope i j * x 0) := by rw [h1]
          _ = haemersSlope j i * y 0 - haemersSlope i j * x 0 := by ring
      · simp only [z₀, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private theorem isSRGWith_haemersFourGraph_aux [DecidableRel haemersFourGraph.Adj] :
    haemersFourGraph.IsSRGWith 96 19 2 4 := by
  classical
  have hcardV : Fintype.card (Fin 6 × (Fin 2 → GaloisField 2 2)) = 96 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, card_galoisField22]
    norm_num
  refine
    { card := hcardV
      regular := fun ⟨i, x⟩ ↦ ?_
      of_adj := fun ⟨i, x⟩ ⟨j, y⟩ hadj ↦ ?_
      of_not_adj := fun ⟨i, x⟩ ⟨j, y⟩ hne hnadj ↦ ?_ }
  · have hbi : haemersFourGraph.neighborFinset (i, x) =
        Finset.univ.biUnion
          (fun k : Fin 6 ↦ (haemersNbrFiber (i, x) k).image (fun z ↦ (k, z))) := by
      ext ⟨k, z⟩; simp [mem_haemersNbrFiber]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))
        (fun k : Fin 6 ↦ (haemersNbrFiber (i, x) k).image (fun z ↦ (k, z))) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨k, z⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbi, Finset.card_biUnion hdisj]
    have hsum_k : ∀ k : Fin 6,
        ((haemersNbrFiber (i, x) k).image (fun z ↦ (k, z))).card =
          if k = i then 3 else if i.1 / 2 ≠ k.1 / 2 then 4 else 0 := by
      intro k
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      split_ifs with hki hp
      · subst k; exact card_haemersNbrFiber_self i x
      · exact card_haemersNbrFiber_other i k x hp
      · rw [Finset.card_eq_zero]; ext z
        simp only [mem_haemersNbrFiber, haemersFourGraph_adj, Finset.notMem_empty, iff_false]
        rintro (⟨hik, _⟩ | ⟨hp', _⟩)
        · exact hki hik.symm
        · exact hp hp'
    simp_rw [hsum_k]; fin_cases i <;> decide
  · rw [card_haemersCommonNeighbors_eq_sum]
    rcases hadj with ⟨rfl, hx0, hx1⟩ | ⟨hp, heq⟩
    · dsimp only at hx0 hx1
      have hsum_k : ∀ k : Fin 6, (haemersCnFiber (i, x) (i, y) k).card =
          if k = i then 2 else 0 := by
        intro k; split_ifs with hki
        · subst k
          have heq_f : haemersCnFiber (i, x) (i, y) i =
              (((Finset.univ : Finset (GaloisField 2 2)).erase (x 1)).erase (y 1)).image
                (fun t ↦ ![x 0, t]) := by
            ext z
            simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.mem_image,
              Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨⟨_, hz0, hz1⟩ | ⟨hii, _⟩, ⟨_, _, hz2⟩ | ⟨hii, _⟩⟩
              · refine ⟨z 1, ⟨Ne.symm hz2, Ne.symm hz1⟩, ?_⟩
                ext r; fin_cases r <;> simp [hz0]
              · exact False.elim (hii rfl)
              · exact False.elim (hii rfl)
              · exact False.elim (hii rfl)
            · rintro ⟨t, ⟨hty, htx⟩, rfl⟩
              exact ⟨Or.inl ⟨trivial, by simp, by simp [Ne.symm htx]⟩,
                Or.inl ⟨trivial, by simp [hx0], by simp [Ne.symm hty]⟩⟩
          rw [heq_f, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by simpa using congrFun h 1),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hx1, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_galoisField22]
        · rw [Finset.card_eq_zero]; ext z
          simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.notMem_empty, iff_false,
            not_and]
          rintro (⟨hik, _⟩ | ⟨_, h1⟩)
          · exact False.elim (hki hik.symm)
          · rintro (⟨hjk, _⟩ | ⟨_, h2⟩)
            · exact hki hjk.symm
            · apply hx1
              calc x 1 = z 1 + (x 1 - z 1) := by ring
                _ = z 1 + (haemersSlope i k * x 0 - haemersSlope k i * z 0) := by rw [h1]
                _ = z 1 + (haemersSlope i k * y 0 - haemersSlope k i * z 0) := by rw [hx0]
                _ = z 1 + (y 1 - z 1) := by rw [h2]
                _ = y 1 := by ring
      simp_rw [hsum_k]; fin_cases i <;> decide
    · dsimp only at hp heq
      have hsum_k : ∀ k : Fin 6, (haemersCnFiber (i, x) (j, y) k).card =
          if k.1 / 2 ≠ i.1 / 2 ∧ k.1 / 2 ≠ j.1 / 2 then 1 else 0 := by
        intro k; split_ifs with hk
        · exact card_haemersCnFiber_cross x y hk.1 hk.2
            (haemersSlope_ne_of_diff_pair hp hk.1 hk.2)
        · rw [not_and_or, not_not, not_not] at hk
          rcases hk with hki | hkj
          · by_cases heq_ki : k = i
            · subst k
              rw [card_haemersCnFiber_endpoint x y hp, ite_eq_left_iff.mpr]
              intro hneq; apply False.elim; apply hneq
              calc y 1 - x 1 = -(x 1 - y 1) := (neg_sub _ _).symm
                _ = -(haemersSlope i j * x 0 - haemersSlope j i * y 0) := by rw [heq]
                _ = haemersSlope j i * y 0 - haemersSlope i j * x 0 := by ring
            · exact card_haemersCnFiber_eq_zero_of_pair x (j, y) heq_ki hki
          · by_cases heq_kj : k = j
            · subst k
              have hswap : haemersCnFiber (i, x) (j, y) j = haemersCnFiber (j, y) (i, x) j := by
                ext z; simp only [mem_haemersCnFiber]; exact and_comm
              rw [hswap, card_haemersCnFiber_endpoint y x (Ne.symm hp), ite_eq_left_iff.mpr]
              exact fun hneq ↦ False.elim (hneq heq)
            · have hswap : haemersCnFiber (i, x) (j, y) k = haemersCnFiber (j, y) (i, x) k := by
                ext z; simp only [mem_haemersCnFiber]; exact and_comm
              rw [hswap]; exact card_haemersCnFiber_eq_zero_of_pair y (i, x) heq_kj hkj
      simp_rw [hsum_k]
      have hfin : ∀ (a b : Fin 6), a.1 / 2 ≠ b.1 / 2 →
          (∑ k : Fin 6, if k.1 / 2 ≠ a.1 / 2 ∧ k.1 / 2 ≠ b.1 / 2 then 1 else 0) = 2 := by
        decide
      exact hfin i j hp
  · rw [card_haemersCommonNeighbors_eq_sum]
    by_cases hij : i = j
    · subst j
      have hxy : x ≠ y := fun h ↦ hne (congrArg (Prod.mk i) h)
      have hx0 : x 0 ≠ y 0 := fun h0 ↦ hnadj (Or.inl ⟨rfl, h0, fun h1 ↦ hxy (by
        dsimp only at h1; ext r; fin_cases r <;> simp [h0, h1])⟩)
      let target := (x 1 - y 1) * (x 0 - y 0)⁻¹
      obtain ⟨k₀, ⟨hk₀p, hk₀s⟩, hk₀uniq⟩ := existsUnique_haemersSlope i target
      have hsum_k : ∀ k : Fin 6, (haemersCnFiber (i, x) (i, y) k).card =
          if k = k₀ then 4 else 0 := by
        intro k; split_ifs with hkk
        · subst k
          have heq_f : haemersCnFiber (i, x) (i, y) k₀ =
              (Finset.univ : Finset (GaloisField 2 2)).image
                (fun t ↦ ![t, x 1 - haemersSlope i k₀ * x 0 + haemersSlope k₀ i * t]) := by
            ext z
            simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.mem_image,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hik, _⟩ | ⟨_, h1⟩, _⟩
              · exact False.elim (hk₀p (by rw [hik]))
              · refine ⟨z 0, ?_⟩
                ext r; fin_cases r
                · rfl
                · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
                  calc x 1 - haemersSlope i k₀ * x 0 + haemersSlope k₀ i * z 0 =
                      x 1 - (x 1 - z 1) := by rw [h1]; ring
                    _ = z 1 := by ring
            · rintro ⟨t, rfl⟩
              refine ⟨Or.inr ⟨hk₀p.symm, ?_⟩, Or.inr ⟨hk₀p.symm, ?_⟩⟩
              · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
              · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                have hdiff : haemersSlope i k₀ * (x 0 - y 0) = x 1 - y 1 := by
                  rw [hk₀s]; dsimp only [target]; rw [inv_mul_cancel_right₀ (sub_ne_zero.mpr hx0)]
                calc y 1 - (x 1 - haemersSlope i k₀ * x 0 + haemersSlope k₀ i * t) =
                    haemersSlope i k₀ * y 0 - haemersSlope k₀ i * t +
                      (haemersSlope i k₀ * (x 0 - y 0) - (x 1 - y 1)) := by ring
                  _ = haemersSlope i k₀ * y 0 - haemersSlope k₀ i * t := by
                    rw [hdiff, sub_self, add_zero]
          rw [heq_f, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by simpa using congrFun h 0),
            Finset.card_univ, card_galoisField22]
        · rw [Finset.card_eq_zero]; ext z
          simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.notMem_empty, iff_false,
            not_and]
          rintro (⟨hik, hz0, _⟩ | ⟨hpk, h1⟩)
          · rintro (⟨_, hy0, _⟩ | ⟨hpk', _⟩)
            · exact hx0 (hz0.trans hy0.symm)
            · exact hpk' (by rw [hik])
          · rintro (⟨hjk, _⟩ | ⟨_, h2⟩)
            · exact hpk (by rw [hjk])
            · apply hkk; apply hk₀uniq k; refine ⟨hpk.symm, ?_⟩
              have hdiff : haemersSlope i k * (x 0 - y 0) = x 1 - y 1 := by
                calc haemersSlope i k * (x 0 - y 0) =
                    (haemersSlope i k * x 0 - haemersSlope k i * z 0) -
                    (haemersSlope i k * y 0 - haemersSlope k i * z 0) := by ring
                  _ = (x 1 - z 1) - (y 1 - z 1) := by rw [← h1, ← h2]
                  _ = x 1 - y 1 := by ring
              dsimp only [target]; rw [← hdiff, mul_inv_cancel_right₀ (sub_ne_zero.mpr hx0)]
      simp_rw [hsum_k]; simp
    · by_cases hp : i.1 / 2 = j.1 / 2
      · have hsum_k : ∀ k : Fin 6, (haemersCnFiber (i, x) (j, y) k).card =
            if k.1 / 2 ≠ i.1 / 2 then 1 else 0 := by
          intro k; split_ifs with hki
          · exact card_haemersCnFiber_cross x y hki (hp ▸ hki)
              (haemersSlope_ne_of_same_pair hij hp hki)
          · rw [not_not] at hki
            rw [Finset.card_eq_zero]; ext z
            simp only [mem_haemersCnFiber, haemersFourGraph_adj, Finset.notMem_empty, iff_false,
              not_and]
            rintro (⟨hik, _⟩ | ⟨hpk, _⟩) (⟨hjk, _⟩ | ⟨hpk', _⟩)
            · exact hij (hik.trans hjk.symm)
            · exact hpk' (hp ▸ hki.symm)
            · exact hpk hki.symm
            · exact hpk hki.symm
        simp_rw [hsum_k]
        have hfin : ∀ a : Fin 6, (∑ k : Fin 6, if k.1 / 2 ≠ a.1 / 2 then 1 else 0) = 4 := by
          decide
        exact hfin i
      · have hsum_k : ∀ k : Fin 6, (haemersCnFiber (i, x) (j, y) k).card =
            if k = i then 1 else if k = j then 1 else
              if k.1 / 2 ≠ i.1 / 2 ∧ k.1 / 2 ≠ j.1 / 2 then 1 else 0 := by
          intro k; split_ifs with hki hkj hk
          · subst k
            rw [card_haemersCnFiber_endpoint x y hp, ite_eq_right_iff]
            intro heq; apply False.elim; apply hnadj; refine Or.inr ⟨hp, ?_⟩
            calc x 1 - y 1 = -(y 1 - x 1) := (neg_sub _ _).symm
              _ = -(haemersSlope j i * y 0 - haemersSlope i j * x 0) := by rw [heq]
              _ = haemersSlope i j * x 0 - haemersSlope j i * y 0 := by ring
          · subst k
            have hswap : haemersCnFiber (i, x) (j, y) j = haemersCnFiber (j, y) (i, x) j := by
              ext z; simp only [mem_haemersCnFiber]; exact and_comm
            rw [hswap, card_haemersCnFiber_endpoint y x (Ne.symm hp), ite_eq_right_iff]
            exact fun heq ↦ False.elim (hnadj (Or.inr ⟨hp, heq⟩))
          · exact card_haemersCnFiber_cross x y hk.1 hk.2
              (haemersSlope_ne_of_diff_pair hp hk.1 hk.2)
          · rw [not_and_or, not_not, not_not] at hk
            rcases hk with hp1 | hp2
            · exact card_haemersCnFiber_eq_zero_of_pair x (j, y) hki hp1
            · have hswap : haemersCnFiber (i, x) (j, y) k = haemersCnFiber (j, y) (i, x) k := by
                ext z; simp only [mem_haemersCnFiber]; exact and_comm
              rw [hswap]; exact card_haemersCnFiber_eq_zero_of_pair y (i, x) hkj hp2
        simp_rw [hsum_k]
        have hfin : ∀ (a b : Fin 6), a ≠ b → a.1 / 2 ≠ b.1 / 2 →
            (∑ k : Fin 6, if k = a then 1 else if k = b then 1 else
              if k.1 / 2 ≠ a.1 / 2 ∧ k.1 / 2 ≠ b.1 / 2 then 1 else 0) = 4 := by
          decide
        exact hfin i j hij hp

/-- The `Haemers(4)` graph is strongly regular with parameters `(96, 19, 2, 4)` (Section 3.12). -/
theorem isSRGWith_haemersFourGraph
    (instV : Fintype (Fin 6 × (Fin 2 → GaloisField 2 2)))
    [DecidableRel haemersFourGraph.Adj] :
    let _ := instV; haemersFourGraph.IsSRGWith 96 19 2 4 := by
  let _ := instV
  convert isSRGWith_haemersFourGraph_aux

end GQ53AndHaemers4

end Papers.arxiv_2012_08390
