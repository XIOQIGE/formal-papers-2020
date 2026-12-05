module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Parameterized.Hardness

import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Parameterized Nondeterministic Polynomial Time (`para-NP`)

Defines the parameterized complexity class `ParaNP` and `ParaNPHard` following Flum–Grohe
(*Parameterized Complexity Theory*, 2006, Definition 2.10 & Theorem 2.14) and proves the standard
slice criterion (`paraNPHard_of_bounded_polyTimeHard`) used for Corollary 1 and Theorem 2 of
`arXiv:2012.10036`.

## Main definitions

* `Papers.arxiv_2012_10036.ParaNP`: parameterized nondeterministic fpt time (`para-NP`).
* `Papers.arxiv_2012_10036.ParaNPHard`: `FPTHard` for `ParaNP`.

## Main results

* `Papers.arxiv_2012_10036.NP_subset_ParaNP_zero`: `NP ⊆ para-NP` at constant parameter `0`.
* `Papers.arxiv_2012_10036.ParaNPHard.P_eq_NP_of_mem_XP`: `para-NP`-hard in `XP` implies
  `P = NP`.
* `Papers.arxiv_2012_10036.ParaNPHard.notMem_XP_of_P_ne_NP`: if `P ≠ NP`, no `para-NP`-hard
  problem lies in `XP`.
* `Papers.arxiv_2012_10036.paraNPHard_of_bounded_polyTimeHard`: Flum–Grohe slice criterion for
  `para-NP`-hardness from an `NP`-hard bounded-parameter slice.
-/

public section

namespace Papers.arxiv_2012_10036

open Cslib.Complexity Turing.MultiTapeTM

/-- **Parameterized nondeterministic polynomial time (`para-NP`)**
[Flum–Grohe 2006, Definition 2.10]: a parameterized problem `(A, κ)` belongs to `ParaNP enc κ`
when there exist a nondeterministic multi-tape Turing machine `ntm`, a parameter bound
`f : ℕ → ℕ` whose unary value `f (κ a)` is computable in fpt time, and a constant `c : ℕ` such
that `ntm` decides `A` within time `f (κ a) * ((enc a).length + 1) ^ c`. -/
def ParaNP {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : Turing.MultiTapeNTM k Bool State)
    (f : ℕ → ℕ) (c : ℕ),
    ComputableInFPTTime (fun a => f (κ a)) enc encUnary κ ∧
    ntm.DecidesInTime enc A fun a => f (κ a) * ((enc a).length + 1) ^ c}

/-- **`para-NP`-hardness**: every problem in `ParaNP` fpt-reduces to `B`. -/
abbrev ParaNPHard {β : Type} (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  FPTHard @ParaNP enc κ B

/-- Every problem in `NP` belongs to `ParaNP` for the constant-zero parameter. -/
theorem NP_subset_ParaNP_zero {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ ParaNP enc (fun _ => 0) := by
  intro A hA
  obtain ⟨t, ht, k, State, hFin, ntm, hdec⟩ := mem_NP_iff_decidableInPolyTime.mp hA
  obtain ⟨c, d, hle⟩ := ht.exists_le
  refine ⟨k, State, hFin, ntm, fun _ => c, d,
    (ComputableInPolyTime.const (encOut := encUnary) c).computableInFPTTime _,
    hdec.mono hle⟩

/-- If a `ParaNPHard` problem lies in `XP`, then `P = NP` for every encoding. -/
theorem ParaNPHard.P_eq_NP_of_mem_XP {β : Type} {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β}
    (hB : ParaNPHard encB κB B) (hXP : B ∈ XP encB κB)
    {α : Type} (encA : α ↪ List Bool) : P encA = NP encA := by
  refine P_subset_NP.antisymm fun A hA => ?_
  have hAXP : A ∈ XP encA (fun _ => 0) :=
    (hB encA (fun _ => 0) A (NP_subset_ParaNP_zero encA hA)).mem_XP hXP
  rwa [XP_eq_P_of_le (K := 0) (fun _ => le_rfl)] at hAXP

/-- If `P ≠ NP` for some encoding, no `ParaNPHard` problem lies in `XP`. -/
theorem ParaNPHard.notMem_XP_of_P_ne_NP {β : Type} {encB : β ↪ List Bool} {κB : β → ℕ}
    {B : Set β} (hB : ParaNPHard encB κB B) {α : Type} {encA : α ↪ List Bool}
    (hPneNP : P encA ≠ NP encA) : B ∉ XP encB κB :=
  fun hXP => hPneNP (hB.P_eq_NP_of_mem_XP hXP encA)

/-- **Flum–Grohe slice criterion for `para-NP`-hardness**: if every problem in `NP` reduces in
polynomial time to `B` via a map whose outputs all satisfy `κB (g x) ≤ K` for a fixed constant
`K`, then `B` is `ParaNPHard` parameterized by `κB`. -/
theorem paraNPHard_of_bounded_polyTimeHard {β : Type} {encB : β ↪ List Bool} {κB : β → ℕ}
    {B : Set β} (K : ℕ)
    (hslice : ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (A : Set α), A ∈ NP encA →
      ∃ g : α → β, ComputableInPolyTime g encA encB ∧ (∀ a, κB (g a) ≤ K) ∧
        ∀ a, a ∈ A ↔ g a ∈ B) :
    ParaNPHard encB κB B := by
  intro α encA κA A hA
  obtain ⟨k, State, hFin, ntm, f, c, hfFPT, hdec⟩ := hA
  set M := Nat.card (Turing.Action k Bool State)
  obtain ⟨g, hgPoly, hgκ, hgmem⟩ := hslice encBits (ntm.padded 1) (ntm.padded_mem_NP 1)
  let padLen : α → ℕ := fun a => M * f (κA a) * ((encA a).length + 1) ^ c
  let pad : α → List Bool := fun a => frame (encA a) ++ List.replicate (padLen a) true
  have hpadFPT : ComputableInFPTTime pad encA encBits κA := by
    let mkPair : α → α × ℕ := fun a => (a, f (κA a))
    have hmkPair : ComputableInFPTTime mkPair encA (encPair encA encUnary) κA := by
      obtain ⟨F, d, hF⟩ := hfFPT
      have hid : ComputableInPolyTime (fun a : α => a) encA encA := ComputableInPolyTime.id'
      obtain ⟨d0, _, hid'⟩ := hid.exists_degree
      have hpairO : ComputableInO mkPair encA (encPair encA encUnary)
          (fun a => ((encA a).length + 1) ^ d0 + F (κA a) * ((encA a).length + 1) ^ d)
          (fun a => ((encA a).length + 1) ^ d0 + F (κA a) * ((encA a).length + 1) ^ d) := by
        have hfO : ComputableInO (fun a => f (κA a)) encA encUnary
            (fun a => F (κA a) * ((encA a).length + 1) ^ d)
            (fun a => F (κA a) * ((encA a).length + 1) ^ d) :=
          ComputableInO.of_bounds hF 1 (fun _ => by omega) (fun _ => by omega)
            fun a => (hF.length_le a).trans (by omega)
        exact hid'.inO.prod hfO
      refine (hpairO.mono_le (fun a => ?_) (fun a => ?_)).computableInFPTTime
        (F := fun k => 1 + F k) (c := d0 + d)
      all_goals
        have h1 : ((encA a).length + 1) ^ d0 ≤ ((encA a).length + 1) ^ (d0 + d) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)
        have h2 : ((encA a).length + 1) ^ d ≤ ((encA a).length + 1) ^ (d0 + d) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)
        have h3 := Nat.mul_le_mul_left (F (κA a)) h2
        rw [Nat.add_mul, Nat.one_mul]
        omega
    let buildPad : α × ℕ → List Bool := fun p =>
      frame (encA p.1) ++ List.replicate (M * p.2 * ((encA p.1).length + 1) ^ c) true
    have hbuildPoly : ComputableInPolyTime buildPad (encPair encA encUnary) encBits := by
      have hlenA : ComputableInPolyTime (fun p : α × ℕ => (encA p.1).length)
          (encPair encA encUnary) encUnary :=
        (ComputableInPolyTime.encoding_length encA).comp (ComputableInPolyTime.fst encA encUnary)
      have hpow : ∀ m : ℕ, ComputableInPolyTime (fun p : α × ℕ => ((encA p.1).length + 1) ^ m)
          (encPair encA encUnary) encUnary := by
        intro m
        induction m with
        | zero => simpa using ComputableInPolyTime.const (encOut := encUnary) 1
        | succ m ih =>
          have heq : (fun p : α × ℕ => ((encA p.1).length + 1) ^ (m + 1)) =
              fun p => ((encA p.1).length + 1) ^ m * ((encA p.1).length + 1) := by
            funext p; rw [pow_succ]
          rw [heq]
          exact ComputableInPolyTime.unary_mul' ih
            (ComputableInPolyTime.unary_add' hlenA (ComputableInPolyTime.const 1))
      have hmul : ComputableInPolyTime
          (fun p : α × ℕ => M * p.2 * ((encA p.1).length + 1) ^ c)
          (encPair encA encUnary) encUnary :=
        ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const M)
            (ComputableInPolyTime.snd encA encUnary)) (hpow c)
      have hrep : ComputableInPolyTime
          (fun p : α × ℕ => List.replicate (M * p.2 * ((encA p.1).length + 1) ^ c) true)
          (encPair encA encUnary) encBits :=
        hmul.of_enc_eq fun _ => rfl
      have hfr : ComputableInPolyTime (fun p : α × ℕ => frame (encA p.1))
          (encPair encA encUnary) encBits :=
        (ComputableInPolyTime.bitsFrame encA).comp (ComputableInPolyTime.fst encA encUnary)
      exact ComputableInPolyTime.bitsAppend hfr hrep
    exact (hbuildPoly.computableInFPTTime (fun _ => 0)).comp hmkPair (h := fun _ => 0)
      (fun _ => le_rfl)
  refine ⟨g ∘ pad, ⟨(hgPoly.computableInFPTTime (fun _ => 0)).comp hpadFPT (h := fun _ => 0)
      (fun _ => le_rfl), fun _ => K, fun a => hgκ (pad a)⟩, fun a => ?_⟩
  have hpad_iff : a ∈ A ↔ pad a ∈ ntm.padded 1 := by
    refine (hdec.frame_append_mem_padded_iff (c := 1)
      (u := List.replicate (padLen a) true) ?_).symm
    rw [one_mul, List.length_append, List.length_replicate]
    dsimp only [padLen, M]
    rw [Nat.mul_assoc]
    omega
  exact hpad_iff.trans (hgmem (pad a))

end Papers.arxiv_2012_10036
