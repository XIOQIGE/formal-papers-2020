module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Reducing the time
   complexity of testing for local threshold testability", arXiv:2011.06262,
   https://arxiv.org/abs/2011.06262. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.Prod
public import Cslib.Computability.Languages.MyhillNerode
public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Congruence.Basic

/-!
# Definitions for Local Threshold Testability of DFAs

Core definitions from Section 2 and Section 3 of A. N. Trahtman,
*Reducing the time complexity of testing for local threshold testability* (`arXiv:2011.06262`).

We reuse canonical upstream carriers from `Mathlib` and `Cslib`:
* `Language α` (`Mathlib.Computability.Language`) and `FreeSemigroup α` (`Mathlib.Algebra.Free`),
* `IsIdempotentElem` (`Mathlib.Algebra.Group.Idempotent`),
* `Cslib.Automata.DA.FinAcc` and `Cslib.Automata.DA.prod` (`Cslib.Computability.Automata.DA`),
* `Language.SyntacticMonoid` and `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton` (`Cslib`).

## Main definitions

* `prefixWord`, `suffixWord`, `factorOccurrences`, `factorsAtLeast`, `ThresholdEquiv`,
  `IsThresholdTestable`, `IsLocallyThresholdTestable`, `IsLocallyThresholdTestableDA`
* `SyntacticSemigroup`, `homSyntacticSemigroup`, `IsAperiodicSemigroup`, `SatisfiesBPIdentity`
* `TransitionSemigroup`, `transitionHom`, `transitionAct`, `IsAccessible`, `IsReduced`, `IsMinimal`
* `Reaches`, `SameSCC`, `IsCycleState`, `Reaches₂`, `IsCycleState₂`
* `HasWitnessR`, `targetSetT`, `SCCWellDefinedAt`, `sccOf`, `setP`, `rhoRel`
* `PartialDA`, `completeWithSink`
-/

public section

namespace Papers.arxiv_2011_06262

open Cslib Cslib.Automata Cslib.Automata.DA

/-! ### Words, prefixes, suffixes, factor occurrences, and local threshold testability -/

section Words

variable {α : Type*}

/-- The prefix of `w` of length `k`, or `w` itself if `w.length < k` (`i_k(w)` in Section 2). -/
@[expose] def prefixWord (k : ℕ) (w : List α) : List α :=
  w.take k

/-- The suffix of `w` of length `k`, or `w` itself if `w.length < k` (`t_k(w)` in Section 2). -/
@[expose] def suffixWord (k : ℕ) (w : List α) : List α :=
  w.drop (w.length - k)

theorem prefixWord_eq_take (k : ℕ) (w : List α) : prefixWord k w = w.take k := rfl

theorem suffixWord_eq_drop (k : ℕ) (w : List α) :
    suffixWord k w = w.drop (w.length - k) := rfl

/-- The set of starting positions in `w` where `f` occurs as a contiguous factor. -/
@[expose] def factorOccSet (f w : List α) : Set ℕ :=
  { i | i + f.length ≤ w.length ∧ (w.drop i).take f.length = f }

theorem mem_factorOccSet_iff {f w : List α} {i : ℕ} :
    i ∈ factorOccSet f w ↔ i + f.length ≤ w.length ∧ (w.drop i).take f.length = f := Iff.rfl

/-- The number of occurrences of `f` as a contiguous factor of `w`. -/
noncomputable def factorOccurrences (f w : List α) : ℕ :=
  (factorOccSet f w).ncard

theorem factorOccurrences_eq_ncard (f w : List α) :
    factorOccurrences f w = (factorOccSet f w).ncard := by
  unfold factorOccurrences
  rfl

/-- The set `F_{k,j}(w)` of factors of `w` of length `k` with at least `j` occurrences. -/
@[expose] def factorsAtLeast (k j : ℕ) (w : List α) : Set (List α) :=
  { f | f.length = k ∧ j ≤ factorOccurrences f w }

/-- The `(k, l)`-threshold equivalence on words (`i_{k-1}`, `t_{k-1}`, `F_{k,j}` for `j ≤ l`). -/
@[expose] def ThresholdEquiv (k l : ℕ) (u v : List α) : Prop :=
  prefixWord (k - 1) u = prefixWord (k - 1) v ∧
  suffixWord (k - 1) u = suffixWord (k - 1) v ∧
  ∀ j ≤ l, factorsAtLeast k j u = factorsAtLeast k j v

/-- A language `L` is `l`-threshold `k`-testable (`k ≥ 1`, Section 2). -/
@[expose] def IsThresholdTestable (l k : ℕ) (L : Language α) : Prop :=
  0 < k ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → ThresholdEquiv k l u v → (u ∈ L ↔ v ∈ L)

/-- A language `L` is locally threshold testable if it is `l`-threshold `k`-testable for some
`l` and `k` (Section 2). -/
@[expose] def IsLocallyThresholdTestable (L : Language α) : Prop :=
  ∃ l k : ℕ, IsThresholdTestable l k L

/-- A deterministic finite automaton is locally threshold testable if its accepted language is
locally threshold testable (Section 2). -/
@[expose] def IsLocallyThresholdTestableDA {σ : Type*} (A : DA.FinAcc σ α) : Prop :=
  IsLocallyThresholdTestable (Acceptor.language A)

theorem factorOccSet_finite (f w : List α) : (factorOccSet f w).Finite := by
  refine (Set.finite_Iio (w.length + 1)).subset fun i hi => ?_
  change i < w.length + 1
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right i f.length) hi.1)

theorem factorOccurrences_eq_zero_of_lt {f w : List α} (h : w.length < f.length) :
    factorOccurrences f w = 0 := by
  unfold factorOccurrences
  have hempty : factorOccSet f w = ∅ := by
    ext i
    simp only [factorOccSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle
    omega
  rw [hempty, Set.ncard_empty]

theorem factorsAtLeast_eq_iff_min_eq {k l : ℕ} {u v : List α} :
    (∀ j ≤ l, factorsAtLeast k j u = factorsAtLeast k j v) ↔
      ∀ f : List α, f.length = k →
        min (factorOccurrences f u) l = min (factorOccurrences f v) l := by
  constructor
  · intro h f hf
    apply le_antisymm
    · refine le_min ?_ (min_le_right _ _)
      have hm : f ∈ factorsAtLeast k (min (factorOccurrences f u) l) u :=
        ⟨hf, min_le_left _ _⟩
      rw [h _ (min_le_right _ _)] at hm
      exact hm.2
    · refine le_min ?_ (min_le_right _ _)
      have hm : f ∈ factorsAtLeast k (min (factorOccurrences f v) l) v :=
        ⟨hf, min_le_left _ _⟩
      rw [← h _ (min_le_right _ _)] at hm
      exact hm.2
  · intro h j hj
    ext f
    simp only [factorsAtLeast, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hf
    have hmin := h f hf
    constructor
    · intro hju
      have : j ≤ min (factorOccurrences f u) l := le_min hju hj
      rw [hmin] at this
      exact le_trans this (min_le_left _ _)
    · intro hjv
      have : j ≤ min (factorOccurrences f v) l := le_min hjv hj
      rw [← hmin] at this
      exact le_trans this (min_le_left _ _)

theorem thresholdEquiv_refl (k l : ℕ) (u : List α) : ThresholdEquiv k l u u :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem thresholdEquiv_symm {k l : ℕ} {u v : List α} (h : ThresholdEquiv k l u v) :
    ThresholdEquiv k l v u :=
  ⟨h.1.symm, h.2.1.symm, fun j hj => (h.2.2 j hj).symm⟩

theorem thresholdEquiv_trans {k l : ℕ} {u v w : List α}
    (h₁ : ThresholdEquiv k l u v) (h₂ : ThresholdEquiv k l v w) :
    ThresholdEquiv k l u w :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun j hj => (h₁.2.2 j hj).trans (h₂.2.2 j hj)⟩

theorem isThresholdTestable_mono_l {l₁ l₂ k : ℕ} {L : Language α} (hl : l₁ ≤ l₂)
    (h : IsThresholdTestable l₁ k L) : IsThresholdTestable l₂ k L :=
  ⟨h.1, fun u v hu hv heq =>
    h.2 u v hu hv ⟨heq.1, heq.2.1, fun j hj => heq.2.2 j (le_trans hj hl)⟩⟩

end Words

/-! ### Semigroup powers, aperiodicity, Beauquier–Pin identity, and syntactic semigroup -/

section SemigroupDefs

/-- The `(n + 1)`-st power of an element `s` in a semigroup: `powSucc s 0 = s` and
`powSucc s (n + 1) = powSucc s n * s`. -/
@[expose] def powSucc {S : Type*} [Mul S] (s : S) : ℕ → S
  | 0 => s
  | n + 1 => powSucc s n * s

@[simp] theorem powSucc_zero {S : Type*} [Mul S] (s : S) : powSucc s 0 = s := rfl

@[simp] theorem powSucc_succ {S : Type*} [Mul S] (s : S) (n : ℕ) :
    powSucc s (n + 1) = powSucc s n * s := rfl

theorem powSucc_succ_left {S : Type*} [Semigroup S] (s : S) (n : ℕ) :
    powSucc s (n + 1) = s * powSucc s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      powSucc s (n + 2) = powSucc s (n + 1) * s := rfl
      _ = s * powSucc s n * s := by rw [ih]
      _ = s * (powSucc s n * s) := mul_assoc _ _ _
      _ = s * powSucc s (n + 1) := rfl

theorem powSucc_add {S : Type*} [Semigroup S] (s : S) (m n : ℕ) :
    powSucc s (m + n + 1) = powSucc s m * powSucc s n := by
  induction n with
  | zero => simp [powSucc_succ]
  | succ n ih =>
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, powSucc_succ, ih,
      powSucc_succ, mul_assoc]

theorem map_powSucc {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (s : S) (n : ℕ) :
    f (powSucc s n) = powSucc (f s) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powSucc_succ, ih]

theorem powSucc_eq_of_isIdempotentElem {S : Type*} [Semigroup S] {e : S}
    (he : IsIdempotentElem e) (n : ℕ) : powSucc e n = e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powSucc_succ, ih, he.eq]

theorem powSucc_coe_withOne {S : Type*} [Semigroup S] (s : S) (n : ℕ) :
    ((powSucc s n : S) : WithOne S) = (s : WithOne S) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powSucc_succ, WithOne.coe_mul, ih, ← pow_succ]

/-- A semigroup `S` is aperiodic if for every `s ∈ S` there exists `n` with `s^{n+2} = s^{n+1}`. -/
@[expose] def IsAperiodicSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∀ s : S, ∃ n : ℕ, powSucc s (n + 1) = powSucc s n

/-- The Beauquier–Pin identity (1) of `arXiv:2011.06262`: for all idempotents `e, f` and all
`a, u, b ∈ S`, `e * a * f * u * e * b * f = e * b * f * u * e * a * f`. -/
@[expose] def SatisfiesBPIdentity (S : Type*) [Semigroup S] : Prop :=
  ∀ e f a u b : S, IsIdempotentElem e → IsIdempotentElem f →
    e * a * f * u * e * b * f = e * b * f * u * e * a * f

/-- In any finite semigroup, every element has an idempotent positive power. -/
theorem exists_idempotent_powSucc {S : Type*} [Semigroup S] [Finite S] (s : S) :
    ∃ n : ℕ, IsIdempotentElem (powSucc s n) := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (powSucc s)
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  set d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hstep : ∀ k : ℕ, powSucc s (i + k) = powSucc s (i + k + d) := by
    intro k
    induction k with
    | zero => simpa [d, Nat.add_sub_cancel' hlt.le] using hij
    | succ k ih =>
      rw [show i + (k + 1) = (i + k) + 1 by omega,
        show (i + k) + 1 + d = (i + k + d) + 1 by omega, powSucc_succ, powSucc_succ, ih]
  have hmult : ∀ m k : ℕ, powSucc s (i + k) = powSucc s (i + k + m * d) := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      calc
        powSucc s (i + k) = powSucc s (i + k + m * d) := ih k
        _ = powSucc s (i + (k + m * d)) := by ring_nf
        _ = powSucc s (i + (k + m * d) + d) := hstep _
        _ = powSucc s (i + k + (m + 1) * d) := by ring_nf
  set m := i + 1
  have hmd : i + 1 ≤ m * d := Nat.le_mul_of_pos_right m hd
  set r := m * d - 1
  have hr : r + 1 = m * d := Nat.sub_add_cancel (Nat.lt_of_lt_of_le (Nat.succ_pos i) hmd)
  refine ⟨r, ?_⟩
  rw [IsIdempotentElem, ← powSucc_add]
  have hri : i ≤ r := by omega
  have heq : r + r + 1 = i + (r - i) + m * d := by omega
  rw [heq, ← hmult m (r - i), Nat.add_sub_cancel' hri]

/-- In a finite aperiodic semigroup, `s^{n+1} = s^n` holds uniformly for `n ≥ Fintype.card S`. -/
theorem powSucc_eq_of_isAperiodic_fintype {S : Type*} [Semigroup S] [Fintype S]
    (hap : IsAperiodicSemigroup S) (s : S) {m : ℕ} (hm : Fintype.card S ≤ m + 1) :
    powSucc s (m + 1) = powSucc s m := by
  have hcard : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hne, hij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card S + 1) => powSucc s k.1) hcard
  have hne' : i ≠ j := fun h => hne (Fin.ext h)
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hne.symm hij.symm hne'.symm
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne'.symm)
  obtain ⟨r, hr⟩ := hap s
  have hstab : ∀ t : ℕ, powSucc s (r + t) = powSucc s r := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [← Nat.add_assoc, powSucc_succ, ih, ← powSucc_succ, hr]
  set d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hstep : ∀ u : ℕ, powSucc s (i + u) = powSucc s (i + u + d) := by
    intro u
    induction u with
    | zero => simpa [d, Nat.add_sub_cancel' hlt.le] using hij
    | succ u ih =>
      rw [show i + (u + 1) = (i + u) + 1 by omega,
        show (i + u) + 1 + d = (i + u + d) + 1 by omega, powSucc_succ, powSucc_succ, ih]
  have hmult : ∀ k u : ℕ, powSucc s (i + u) = powSucc s (i + u + k * d) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      calc
        powSucc s (i + u) = powSucc s (i + u + k * d) := ih u
        _ = powSucc s (i + (u + k * d)) := by ring_nf
        _ = powSucc s (i + (u + k * d) + d) := hstep _
        _ = powSucc s (i + u + (k + 1) * d) := by ring_nf
  have hi_le : i ≤ m := by omega
  have hkr : r ≤ i + r * d := by
    have : r ≤ r * d := Nat.le_mul_of_pos_right r hd
    omega
  have hstep_i : powSucc s (i + 1) = powSucc s i := by
    calc
      powSucc s (i + 1) = powSucc s (i + 1 + r * d) := hmult r 1
      _ = powSucc s (r + (i + 1 + r * d - r)) := by congr 1; omega
      _ = powSucc s r := hstab _
      _ = powSucc s (r + (i + r * d - r)) := (hstab _).symm
      _ = powSucc s (i + 0 + r * d) := by congr 1; omega
      _ = powSucc s i := (hmult r 0).symm
  have hfrom_i : ∀ u : ℕ, powSucc s (i + u) = powSucc s i := by
    intro u
    induction u with
    | zero => simp
    | succ u ih => rw [← Nat.add_assoc, powSucc_succ, ih, ← powSucc_succ, hstep_i]
  calc
    powSucc s (m + 1) = powSucc s (i + (m + 1 - i)) := by congr 1; omega
    _ = powSucc s i := hfrom_i _
    _ = powSucc s (i + (m - i)) := (hfrom_i _).symm
    _ = powSucc s m := by congr 1; omega

/-- Surjective semigroup homomorphisms preserve aperiodicity. -/
theorem isAperiodicSemigroup_of_surjective {S T : Type*} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (hf : Function.Surjective f) (hap : IsAperiodicSemigroup S) :
    IsAperiodicSemigroup T := by
  intro t
  obtain ⟨s, rfl⟩ := hf t
  obtain ⟨n, hn⟩ := hap s
  refine ⟨n, ?_⟩
  rw [← map_powSucc, ← map_powSucc, hn]

/-- Surjective semigroup homomorphisms from finite semigroups lift idempotents and therefore
preserve the Beauquier–Pin identity. -/
theorem satisfiesBPIdentity_of_surjective {S T : Type*} [Semigroup S] [Semigroup T] [Finite S]
    (f : S →ₙ* T) (hf : Function.Surjective f) (hbp : SatisfiesBPIdentity S) :
    SatisfiesBPIdentity T := by
  intro e t_f a u b he htf
  obtain ⟨e₀, rfl⟩ := hf e
  obtain ⟨f₀, rfl⟩ := hf t_f
  obtain ⟨a₀, rfl⟩ := hf a
  obtain ⟨u₀, rfl⟩ := hf u
  obtain ⟨b₀, rfl⟩ := hf b
  obtain ⟨ne, hne⟩ := exists_idempotent_powSucc e₀
  obtain ⟨nf, hnf⟩ := exists_idempotent_powSucc f₀
  have hfe : f (powSucc e₀ ne) = f e₀ := by
    rw [map_powSucc, powSucc_eq_of_isIdempotentElem he]
  have hff : f (powSucc f₀ nf) = f f₀ := by
    rw [map_powSucc, powSucc_eq_of_isIdempotentElem htf]
  calc
    f e₀ * f a₀ * f f₀ * f u₀ * f e₀ * f b₀ * f f₀
        = f (powSucc e₀ ne * a₀ * powSucc f₀ nf * u₀ * powSucc e₀ ne * b₀ * powSucc f₀ nf) := by
          simp [hfe, hff]
    _ = f (powSucc e₀ ne * b₀ * powSucc f₀ nf * u₀ * powSucc e₀ ne * a₀ * powSucc f₀ nf) := by
          rw [hbp _ _ a₀ u₀ b₀ hne hnf]
    _ = f e₀ * f b₀ * f f₀ * f u₀ * f e₀ * f a₀ * f f₀ := by
          simp [hfe, hff]

/-- Local submonoids `e S e` of a semigroup satisfying the Beauquier–Pin identity commute. -/
theorem bp_local_comm {S : Type*} [Semigroup S] (hbp : SatisfiesBPIdentity S)
    {e : S} (he : IsIdempotentElem e) (x y : S) :
    (e * x * e) * (e * y * e) = (e * y * e) * (e * x * e) := by
  have h := hbp e e x e y he he
  have h1 : e * x * e * e * e * y * e = (e * x * e) * (e * y * e) := by
    calc
      e * x * e * e * e * y * e = e * x * (e * e) * e * y * e := by simp only [mul_assoc]
      _ = e * x * e * e * y * e := by rw [he.eq]
      _ = (e * x * e) * (e * y * e) := by simp only [mul_assoc]
  have h2 : e * y * e * e * e * x * e = (e * y * e) * (e * x * e) := by
    calc
      e * y * e * e * e * x * e = e * y * (e * e) * e * x * e := by simp only [mul_assoc]
      _ = e * y * e * e * x * e := by rw [he.eq]
      _ = (e * y * e) * (e * x * e) := by simp only [mul_assoc]
  rw [← h1, ← h2]
  exact h

/-- `WithOne` extension of the Beauquier–Pin identity: middle factors `a, u, b` may be `1`. -/
theorem bp_withOne {S : Type*} [Semigroup S] (hbp : SatisfiesBPIdentity S)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (a u b : WithOne S) :
    (e : WithOne S) * a * f * u * e * b * f = (e : WithOne S) * b * f * u * e * a * f := by
  have ha : ∃ a' : S, (e : WithOne S) * a = ((e * a' : S) : WithOne S) := by
    cases a with
    | one => exact ⟨e, by rw [mul_one, he.eq]⟩
    | coe s => exact ⟨s, rfl⟩
  have hu : ∃ u' : S, (f : WithOne S) * u = ((f * u' : S) : WithOne S) := by
    cases u with
    | one => exact ⟨f, by rw [mul_one, hf.eq]⟩
    | coe s => exact ⟨s, rfl⟩
  have hb : ∃ b' : S, (e : WithOne S) * b = ((e * b' : S) : WithOne S) := by
    cases b with
    | one => exact ⟨e, by rw [mul_one, he.eq]⟩
    | coe s => exact ⟨s, rfl⟩
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨b', hb'⟩ := hb
  have h1 : (e : WithOne S) * a * f * u * e * b * f =
      ((e * a' * f * u' * e * b' * f : S) : WithOne S) := by
    calc
      (e : WithOne S) * a * f * u * e * b * f
          = ((e : WithOne S) * a) * ((f : WithOne S) * u) * ((e : WithOne S) * b) * f := by
            simp only [mul_assoc]
      _ = ((e * a' : S) : WithOne S) * ((f * u' : S) : WithOne S) *
            ((e * b' : S) : WithOne S) * f := by rw [ha', hu', hb']
      _ = ((e * a' * f * u' * e * b' * f : S) : WithOne S) := by
            simp only [← WithOne.coe_mul, mul_assoc]
  have h2 : (e : WithOne S) * b * f * u * e * a * f =
      ((e * b' * f * u' * e * a' * f : S) : WithOne S) := by
    calc
      (e : WithOne S) * b * f * u * e * a * f
          = ((e : WithOne S) * b) * ((f : WithOne S) * u) * ((e : WithOne S) * a) * f := by
            simp only [mul_assoc]
      _ = ((e * b' : S) : WithOne S) * ((f * u' : S) : WithOne S) *
            ((e * a' : S) : WithOne S) * f := by rw [ha', hu', hb']
      _ = ((e * b' * f * u' * e * a' * f : S) : WithOne S) := by
            simp only [← WithOne.coe_mul, mul_assoc]
  rw [h1, h2, hbp e f a' u' b' he hf]

/-- Underlying nonempty word (`List α`) of an element of `FreeSemigroup α`. -/
@[expose] def freeSemigroupToList {α : Type*} (w : FreeSemigroup α) : List α :=
  w.head :: w.tail

@[simp] theorem freeSemigroupToList_ne_nil {α : Type*} (w : FreeSemigroup α) :
    freeSemigroupToList w ≠ [] :=
  List.cons_ne_nil _ _

@[simp] theorem freeSemigroupToList_of {α : Type*} (a : α) :
    freeSemigroupToList (FreeSemigroup.of a) = [a] := rfl

@[simp] theorem freeSemigroupToList_mul {α : Type*} (u v : FreeSemigroup α) :
    freeSemigroupToList (u * v) = freeSemigroupToList u ++ freeSemigroupToList v := rfl

theorem freeSemigroupToList_powSucc {α : Type*} (w : FreeSemigroup α) (n : ℕ) :
    freeSemigroupToList (powSucc w n) =
      (List.replicate (n + 1) (freeSemigroupToList w)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powSucc_succ, freeSemigroupToList_mul, ih,
      ← List.flatten_concat, ← List.replicate_succ']

/-- Convert a nonempty `List α` into a `FreeSemigroup α`. -/
@[expose] def listToFreeSemigroup {α : Type*} : ∀ (l : List α), l ≠ [] → FreeSemigroup α
  | a :: t, _ => ⟨a, t⟩
  | [], h => absurd rfl h

@[simp] theorem freeSemigroupToList_listToFreeSemigroup {α : Type*} (l : List α) (hl : l ≠ []) :
    freeSemigroupToList (listToFreeSemigroup l hl) = l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

@[simp] theorem listToFreeSemigroup_freeSemigroupToList {α : Type*} (w : FreeSemigroup α) :
    listToFreeSemigroup (freeSemigroupToList w) (freeSemigroupToList_ne_nil w) = w := by
  cases w; rfl

/-- The syntactic congruence of a language `L` on `FreeSemigroup α`. -/
def syntacticSemigroupCon {α : Type*} (L : Language α) : Con (FreeSemigroup α) where
  r u v := ∀ x y : List α,
    x ++ freeSemigroupToList u ++ y ∈ L ↔ x ++ freeSemigroupToList v ++ y ∈ L
  iseqv :=
    { refl := fun _ _ _ => Iff.rfl
      symm := fun h x y => (h x y).symm
      trans := fun h₁ h₂ x y => (h₁ x y).trans (h₂ x y) }
  mul' := fun {u₁ v₁ u₂ v₂} h₁ h₂ x y => by
    have hA := h₁ x (freeSemigroupToList u₂ ++ y)
    have hB := h₂ (x ++ freeSemigroupToList v₁) y
    simp only [freeSemigroupToList_mul, List.append_assoc] at hA hB ⊢
    exact hA.trans hB

/-- The syntactic semigroup of a language `L`: the quotient of `FreeSemigroup α` by its
two-sided syntactic congruence. -/
abbrev SyntacticSemigroup {α : Type*} (L : Language α) :=
  (syntacticSemigroupCon L).Quotient

/-- The canonical surjective semigroup homomorphism `FreeSemigroup α →ₙ* SyntacticSemigroup L`. -/
def homSyntacticSemigroup {α : Type*} (L : Language α) :
    FreeSemigroup α →ₙ* SyntacticSemigroup L where
  toFun := (syntacticSemigroupCon L).toQuotient
  map_mul' _ _ := rfl

theorem homSyntacticSemigroup_surjective {α : Type*} (L : Language α) :
    Function.Surjective (homSyntacticSemigroup L) :=
  Quotient.mk''_surjective

theorem homSyntacticSemigroup_eq_iff {α : Type*} {L : Language α} {u v : FreeSemigroup α} :
    homSyntacticSemigroup L u = homSyntacticSemigroup L v ↔
      ∀ x y : List α, x ++ freeSemigroupToList u ++ y ∈ L ↔ x ++ freeSemigroupToList v ++ y ∈ L :=
  Con.eq (syntacticSemigroupCon L)

theorem mem_language_iff_of_homSyntacticSemigroup_eq {α : Type*} {L : Language α}
    {u v : FreeSemigroup α} (h : homSyntacticSemigroup L u = homSyntacticSemigroup L v) :
    freeSemigroupToList u ∈ L ↔ freeSemigroupToList v ∈ L := by
  have h' := (homSyntacticSemigroup_eq_iff.mp h) [] []
  simpa using h'

/-- The image of `FreeSemigroup α` inside Cslib's `Language.SyntacticMonoid L`. -/
def cslibSyntacticSubsemigroup {α : Type} (L : Language α) :
    Subsemigroup L.SyntacticMonoid where
  carrier := Set.range (fun w : FreeSemigroup α =>
    L.homSyntacticMonoid (FreeSemigroup.toFreeMonoid w))
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, by simp⟩

/-- `SyntacticSemigroup L` is canonically isomorphic to the subsemigroup of nonempty words inside
Cslib's `Language.SyntacticMonoid L`. -/
noncomputable def syntacticSemigroupEquivCslib {α : Type} (L : Language α) :
    SyntacticSemigroup L ≃* cslibSyntacticSubsemigroup L := by
  let f : SyntacticSemigroup L →ₙ* cslibSyntacticSubsemigroup L :=
    { toFun := fun q => Quotient.liftOn' q
        (fun w => ⟨L.homSyntacticMonoid (FreeSemigroup.toFreeMonoid w), ⟨w, rfl⟩⟩)
        (fun u v huv => by
          apply Subtype.ext
          change L.homSyntacticMonoid (FreeSemigroup.toFreeMonoid u) =
            L.homSyntacticMonoid (FreeSemigroup.toFreeMonoid v)
          have hu : FreeSemigroup.toFreeMonoid u = FreeMonoid.ofList (freeSemigroupToList u) := by
            cases u; exact FreeSemigroup.toFreeMonoid_mk_eq_cons _ _
          have hv : FreeSemigroup.toFreeMonoid v = FreeMonoid.ofList (freeSemigroupToList v) := by
            cases v; exact FreeSemigroup.toFreeMonoid_mk_eq_cons _ _
          rw [hu, hv, Language.homSyntacticMonoid_iff_myhillCongruence]
          exact huv)
      map_mul' := fun q₁ q₂ => by
        refine Quotient.inductionOn₂' q₁ q₂ fun u v => ?_
        apply Subtype.ext
        exact map_mul (L.homSyntacticMonoid.toMulHom.comp FreeSemigroup.toFreeMonoid) u v }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro q₁ q₂ h
    refine Quotient.inductionOn₂' q₁ q₂ (fun u v h => ?_) h
    have heq : L.homSyntacticMonoid (FreeSemigroup.toFreeMonoid u) =
        L.homSyntacticMonoid (FreeSemigroup.toFreeMonoid v) := congrArg Subtype.val h
    have hu : FreeSemigroup.toFreeMonoid u = FreeMonoid.ofList (freeSemigroupToList u) := by
      cases u; exact FreeSemigroup.toFreeMonoid_mk_eq_cons _ _
    have hv : FreeSemigroup.toFreeMonoid v = FreeMonoid.ofList (freeSemigroupToList v) := by
      cases v; exact FreeSemigroup.toFreeMonoid_mk_eq_cons _ _
    rw [hu, hv, Language.homSyntacticMonoid_iff_myhillCongruence] at heq
    exact Quotient.sound' heq
  · rintro ⟨_, ⟨w, rfl⟩⟩
    exact ⟨homSyntacticSemigroup L w, rfl⟩

/-- A regular language has a finite syntactic semigroup. -/
theorem finite_syntacticSemigroup_of_isRegular {α : Type*} {L : Language α}
    (hreg : L.IsRegular) : Finite (SyntacticSemigroup L) := by
  obtain ⟨σ : Type, hfin, M, rfl⟩ := Language.isRegular_iff.mp hreg
  have : Finite (σ → σ) := inferInstance
  let Φ : FreeSemigroup α → (σ → σ) := fun w s => M.evalFrom s (freeSemigroupToList w)
  have hker : ∀ u v : FreeSemigroup α, Φ u = Φ v → syntacticSemigroupCon M.accepts u v := by
    intro u v huv x y
    have hx : M.evalFrom (M.evalFrom M.start x) (freeSemigroupToList u) =
        M.evalFrom (M.evalFrom M.start x) (freeSemigroupToList v) :=
      congrFun huv (M.evalFrom M.start x)
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, hx]
  let g : Set.range Φ → SyntacticSemigroup M.accepts := fun y =>
    homSyntacticSemigroup M.accepts y.2.choose
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨w, rfl⟩ := homSyntacticSemigroup_surjective M.accepts q
    let y : Set.range Φ := ⟨Φ w, w, rfl⟩
    refine ⟨y, ?_⟩
    exact Quotient.sound' (hker _ _ y.2.choose_spec)
  exact Finite.of_surjective g hsurj

/-- A language whose syntactic semigroup is finite is regular. -/
theorem isRegular_of_finite_syntacticSemigroup {α : Type*} {L : Language α}
    (hfin : Finite (SyntacticSemigroup L)) : L.IsRegular := by
  classical
  let σ := WithOne (SyntacticSemigroup L)
  have : Finite σ := inferInstanceAs (Finite (Option (SyntacticSemigroup L)))
  let _ : Fintype σ := Fintype.ofFinite σ
  let M : DFA α σ :=
    { step := fun s a => s * (homSyntacticSemigroup L (FreeSemigroup.of a) : σ)
      start := 1
      accept := { s | (s = 1 ∧ [] ∈ L) ∨
        ∃ w : FreeSemigroup α, (homSyntacticSemigroup L w : σ) = s ∧ freeSemigroupToList w ∈ L } }
  have heval : ∀ (x : List α) (hx : x ≠ []),
      M.eval x = (homSyntacticSemigroup L (listToFreeSemigroup x hx) : σ) := by
    intro x
    induction x using List.reverseRecOn with
    | nil => intro hx; exact absurd rfl hx
    | append_singleton xs a ih =>
      intro _
      rw [DFA.eval_append_singleton]
      by_cases hxs : xs = []
      · subst hxs
        simp [M, DFA.eval_nil, listToFreeSemigroup, FreeSemigroup.of]
      · rw [ih hxs]
        change ((homSyntacticSemigroup L (listToFreeSemigroup xs hxs) : σ) *
          (homSyntacticSemigroup L (FreeSemigroup.of a) : σ)) = _
        rw [← WithOne.coe_mul, ← map_mul]
        congr 2
        apply FreeSemigroup.ext
        · cases xs with
          | nil => exact absurd rfl hxs
          | cons b bs => rfl
        · cases xs with
          | nil => exact absurd rfl hxs
          | cons b bs => simp [listToFreeSemigroup, FreeSemigroup.of]
  refine Language.isRegular_iff.mpr ⟨σ, inferInstance, M, ?_⟩
  ext x
  simp only [DFA.mem_accepts]
  by_cases hx : x = []
  · subst hx
    simp only [DFA.eval_nil, M, Set.mem_ofPred_eq, true_and, or_iff_left_iff_imp]
    rintro ⟨w, hw, _⟩
    exact absurd hw.symm WithOne.one_ne_coe
  · rw [heval x hx]
    simp only [M, Set.mem_ofPred_eq, WithOne.coe_inj]
    constructor
    · rintro (⟨h1, _⟩ | ⟨w, hw, hwL⟩)
      · exact absurd h1 WithOne.coe_ne_one
      · have hiff := mem_language_iff_of_homSyntacticSemigroup_eq hw
        rw [freeSemigroupToList_listToFreeSemigroup] at hiff
        exact hiff.mp hwL
    · intro hxL
      refine Or.inr ⟨listToFreeSemigroup x hx, rfl, ?_⟩
      rwa [freeSemigroupToList_listToFreeSemigroup]

/-- A language is regular if and only if its syntactic semigroup is finite. -/
theorem isRegular_iff_finite_syntacticSemigroup {α : Type*} {L : Language α} :
    L.IsRegular ↔ Finite (SyntacticSemigroup L) :=
  ⟨finite_syntacticSemigroup_of_isRegular, isRegular_of_finite_syntacticSemigroup⟩

end SemigroupDefs

/-! ### Transition semigroups, minimality, and DFA transition graphs -/

section AutomatonDefs

variable {σ α : Type*}

/-- Converts a Mathlib `DFA α σ` to a Cslib `DA.FinAcc σ α`. -/
@[expose] def ofMathlibDFA (M : DFA α σ) : DA.FinAcc σ α where
  tr := M.step
  start := M.start
  accept := M.accept

/-- Converts a Cslib `DA.FinAcc σ α` to a Mathlib `DFA α σ`. -/
@[expose] def toMathlibDFA (A : DA.FinAcc σ α) : DFA α σ where
  step := A.tr
  start := A.start
  accept := A.accept

theorem mtr_eq_evalFrom (A : DA.FinAcc σ α) (s : σ) (w : List α) :
    A.mtr s w = (toMathlibDFA A).evalFrom s w := rfl

theorem language_eq_accepts (A : DA.FinAcc σ α) :
    Acceptor.language A = (toMathlibDFA A).accepts := rfl

/-- The semigroup homomorphism from `FreeSemigroup α` into `(Function.End σ)ᵐᵒᵖ` sending each
nonempty word to its right state-transition action. -/
def transitionEndHom (A : DA.FinAcc σ α) : FreeSemigroup α →ₙ* (Function.End σ)ᵐᵒᵖ :=
  FreeSemigroup.lift fun a => MulOpposite.op (fun q => A.tr q a)

theorem transitionEndHom_unop (A : DA.FinAcc σ α) (w : FreeSemigroup α) (q : σ) :
    (transitionEndHom A w).unop q = A.mtr q (freeSemigroupToList w) := by
  induction w using FreeSemigroup.recOnMul generalizing q with
  | ih1 a =>
    rfl
  | ih2 a w _ ih =>
    rw [map_mul, MulOpposite.unop_mul, freeSemigroupToList_mul, freeSemigroupToList_of,
      FLTS.mtr_append_eq]
    change (transitionEndHom A w).unop ((transitionEndHom A (FreeSemigroup.of a)).unop q) = _
    rw [ih]
    rfl

/-- The transition semigroup of a DFA `A`: the subsemigroup of `(Function.End σ)ᵐᵒᵖ` formed by the
actions of all nonempty words. -/
def TransitionSemigroup (A : DA.FinAcc σ α) : Subsemigroup (Function.End σ)ᵐᵒᵖ where
  carrier := Set.range (transitionEndHom A)
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, map_mul (transitionEndHom A) u v⟩

instance [Finite σ] (A : DA.FinAcc σ α) : Finite (TransitionSemigroup A) := by
  have : Finite (σ → σ) := inferInstance
  have : Finite (Function.End σ)ᵐᵒᵖ := Finite.of_equiv (σ → σ) MulOpposite.opEquiv
  exact Subtype.finite

/-- The canonical surjective homomorphism `FreeSemigroup α →ₙ* TransitionSemigroup A`. -/
def transitionHom (A : DA.FinAcc σ α) : FreeSemigroup α →ₙ* TransitionSemigroup A where
  toFun w := ⟨transitionEndHom A w, ⟨w, rfl⟩⟩
  map_mul' u v := Subtype.ext (map_mul (transitionEndHom A) u v)

theorem transitionHom_surjective (A : DA.FinAcc σ α) : Function.Surjective (transitionHom A) := by
  rintro ⟨_, w, rfl⟩
  exact ⟨w, rfl⟩

/-- Right action of an element `s ∈ TransitionSemigroup A` on a state `q : σ` (`q s`). -/
@[expose] def transitionAct (A : DA.FinAcc σ α) (q : σ) (s : TransitionSemigroup A) : σ :=
  s.1.unop q

@[simp] theorem transitionAct_transitionHom (A : DA.FinAcc σ α) (q : σ) (w : FreeSemigroup α) :
    transitionAct A q (transitionHom A w) = A.mtr q (freeSemigroupToList w) :=
  transitionEndHom_unop A w q

@[simp] theorem transitionAct_mul (A : DA.FinAcc σ α) (q : σ) (s t : TransitionSemigroup A) :
    transitionAct A q (s * t) = transitionAct A (transitionAct A q s) t := rfl

theorem transitionSemigroup_ext {A : DA.FinAcc σ α} {s t : TransitionSemigroup A}
    (h : ∀ q : σ, transitionAct A q s = transitionAct A q t) : s = t := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  exact funext h

theorem transitionAct_powSucc (A : DA.FinAcc σ α) (q : σ) (s : TransitionSemigroup A) (n : ℕ) :
    transitionAct A q (powSucc s n) = (fun r => transitionAct A r s)^[n + 1] q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [powSucc_succ, transitionAct_mul, ih,
      ← Function.iterate_succ_apply' (fun r => transitionAct A r s) (n + 1) q]

/-- Every state of `A` is reachable from `A.start`. -/
@[expose] def IsAccessible (A : DA.FinAcc σ α) : Prop :=
  ∀ q : σ, ∃ w : List α, A.mtr A.start w = q

/-- Distinct states of `A` accept distinct future languages. -/
@[expose] def IsReduced (A : DA.FinAcc σ α) : Prop :=
  ∀ p q : σ, (∀ w : List α, A.mtr p w ∈ A.accept ↔ A.mtr q w ∈ A.accept) → p = q

/-- A DFA `A` is minimal if it is accessible and reduced. -/
@[expose] def IsMinimal (A : DA.FinAcc σ α) : Prop :=
  IsAccessible A ∧ IsReduced A

/-- Equivalence between `IsMinimal A` and Cslib's `DA.FinAcc.IsMinimalAutomaton` on finite DFAs. -/
theorem isMinimal_iff_cslib {σ α : Type} [Finite σ] (A : DA.FinAcc σ α) :
    IsMinimal A ↔ A.IsMinimalAutomaton (Acceptor.language A) := by
  have hreg : (Acceptor.language A).IsRegular :=
    Cslib.Language.IsRegular.iff_dfa.mpr ⟨σ, inferInstance, A, rfl⟩
  have : Finite (Acceptor.language A).NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hreg
  constructor
  · rintro ⟨hacc, hred⟩
    refine ⟨rfl, ?_⟩
    let ψ : (Acceptor.language A).NerodeQuotient → σ := fun c =>
      Quotient.liftOn c (fun w => A.mtr A.start w) fun x y hxy => by
        apply hred
        intro z
        exact (Language.da_nerodeCongruence_iff A x y).mp hxy z
    have hbij : Function.Bijective ψ := by
      constructor
      · intro c₁ c₂ h
        refine Quotient.inductionOn₂ c₁ c₂ (fun x y h => ?_) h
        apply Quotient.sound
        change ((Acceptor.language A).NerodeCongruence).r x y
        rw [Language.da_nerodeCongruence_iff A x y]
        intro z
        change A.mtr A.start x = A.mtr A.start y at h
        rw [h]
      · intro q
        obtain ⟨w, rfl⟩ := hacc q
        exact ⟨⟦w⟧, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective ψ hbij)).symm
  · intro hmin
    obtain ⟨φ, hφ, _⟩ := DA.FinAcc.unique_minimal (Acceptor.language A) hreg hmin
    constructor
    · intro q
      obtain ⟨w, hw⟩ := Quotient.exists_rep (φ q)
      refine ⟨w, φ.injective ?_⟩
      rw [hφ w, hw]
    · intro p q hpq
      obtain ⟨wp, hwp⟩ := Quotient.exists_rep (φ p)
      obtain ⟨wq, hwq⟩ := Quotient.exists_rep (φ q)
      have hp : A.mtr A.start wp = p := φ.injective (by rw [hφ wp, hwp])
      have hq : A.mtr A.start wq = q := φ.injective (by rw [hφ wq, hwq])
      apply φ.injective
      rw [← hwp, ← hwq]
      apply Quotient.sound
      change ((Acceptor.language A).NerodeCongruence).r wp wq
      rw [Language.da_nerodeCongruence_iff A wp wq, hp, hq]
      exact hpq

/-- For any DFA `A`, the syntactic semigroup of `language A` is a homomorphic image of
`TransitionSemigroup A`. -/
noncomputable def transitionToSyntactic (A : DA.FinAcc σ α) :
    TransitionSemigroup A →ₙ* SyntacticSemigroup (Acceptor.language A) where
  toFun s := homSyntacticSemigroup (Acceptor.language A) s.2.choose
  map_mul' s t := by
    rw [← map_mul]
    apply Quotient.sound'
    intro x y
    have hs : transitionEndHom A s.2.choose = s.1 := s.2.choose_spec
    have ht : transitionEndHom A t.2.choose = t.1 := t.2.choose_spec
    have hst : transitionEndHom A (s * t).2.choose = (s * t).1 := (s * t).2.choose_spec
    have hmul : transitionEndHom A (s * t).2.choose =
        transitionEndHom A (s.2.choose * t.2.choose) := by
      rw [hst, map_mul, hs, ht]; rfl
    have heq : A.mtr (A.mtr A.start x) (freeSemigroupToList (s * t).2.choose) =
        A.mtr (A.mtr A.start x) (freeSemigroupToList (s.2.choose * t.2.choose)) := by
      rw [← transitionEndHom_unop, ← transitionEndHom_unop, hmul]
    change A.mtr A.start (x ++ freeSemigroupToList (s * t).2.choose ++ y) ∈ A.accept ↔
      A.mtr A.start (x ++ freeSemigroupToList (s.2.choose * t.2.choose) ++ y) ∈ A.accept
    simp only [FLTS.mtr_append_eq, heq]

theorem transitionToSyntactic_comp (A : DA.FinAcc σ α) (w : FreeSemigroup α) :
    transitionToSyntactic A (transitionHom A w) =
      homSyntacticSemigroup (Acceptor.language A) w := by
  apply Quotient.sound'
  intro x y
  have hw : transitionEndHom A (transitionHom A w).2.choose = transitionEndHom A w :=
    (transitionHom A w).2.choose_spec
  have heq : A.mtr (A.mtr A.start x) (freeSemigroupToList (transitionHom A w).2.choose) =
      A.mtr (A.mtr A.start x) (freeSemigroupToList w) := by
    rw [← transitionEndHom_unop, ← transitionEndHom_unop, hw]
  change A.mtr A.start (x ++ freeSemigroupToList (transitionHom A w).2.choose ++ y) ∈ A.accept ↔
    A.mtr A.start (x ++ freeSemigroupToList w ++ y) ∈ A.accept
  simp only [FLTS.mtr_append_eq, heq]

theorem transitionToSyntactic_surjective (A : DA.FinAcc σ α) :
    Function.Surjective (transitionToSyntactic A) := by
  intro q
  obtain ⟨w, rfl⟩ := homSyntacticSemigroup_surjective (Acceptor.language A) q
  exact ⟨transitionHom A w, transitionToSyntactic_comp A w⟩

/-- For a minimal DFA `A`, `TransitionSemigroup A` is canonically isomorphic to
`SyntacticSemigroup (Acceptor.language A)`. -/
noncomputable def transitionSemigroupEquivSyntactic (A : DA.FinAcc σ α) (hmin : IsMinimal A) :
    TransitionSemigroup A ≃* SyntacticSemigroup (Acceptor.language A) := by
  refine MulEquiv.ofBijective (transitionToSyntactic A) ⟨?_, transitionToSyntactic_surjective A⟩
  intro s t hst
  obtain ⟨u, rfl⟩ := transitionHom_surjective A s
  obtain ⟨v, rfl⟩ := transitionHom_surjective A t
  rw [transitionToSyntactic_comp, transitionToSyntactic_comp, homSyntacticSemigroup_eq_iff] at hst
  apply transitionSemigroup_ext
  intro q
  obtain ⟨x, rfl⟩ := hmin.1 q
  rw [transitionAct_transitionHom, transitionAct_transitionHom]
  apply hmin.2
  intro y
  have h := hst x y
  change A.mtr A.start (x ++ freeSemigroupToList u ++ y) ∈ A.accept ↔
    A.mtr A.start (x ++ freeSemigroupToList v ++ y) ∈ A.accept at h
  simpa only [FLTS.mtr_append_eq] using h

/-! ### Transition graph relations `Γ` and `Γ²` (Section 2 & Section 3) -/

/-- State reachability `p ⪰ q` in the transition graph `Γ`: `q = p v` for some `v ∈ Σ*`. -/
@[expose] def Reaches (A : DA.FinAcc σ α) (p q : σ) : Prop :=
  ∃ v : List α, A.mtr p v = q

/-- Mutual reachability `p ∼ q` (same SCC of `Γ`). -/
@[expose] def SameSCC (A : DA.FinAcc σ α) (p q : σ) : Prop :=
  Reaches A p q ∧ Reaches A q p

/-- Cycle state of `Γ`: `p e = p` for some nonempty word `e ∈ Σ⁺`. -/
@[expose] def IsCycleState (A : DA.FinAcc σ α) (p : σ) : Prop :=
  ∃ w : List α, w ≠ [] ∧ A.mtr p w = p

/-- Reachability `(p₁, p₂) ⪰ (q₁, q₂)` in the direct product graph `Γ²` (using `DA.prod`). -/
@[expose] def Reaches₂ (A : DA.FinAcc σ α) (pq rs : σ × σ) : Prop :=
  ∃ v : List α, (A.toDA.prod A.toDA).mtr pq v = rs

/-- Cycle state of `Γ²`: `(p₁, p₂) e = (p₁, p₂)` for some nonempty word `e ∈ Σ⁺`. -/
@[expose] def IsCycleState₂ (A : DA.FinAcc σ α) (pq : σ × σ) : Prop :=
  ∃ w : List α, w ≠ [] ∧ (A.toDA.prod A.toDA).mtr pq w = pq

theorem reaches_refl (A : DA.FinAcc σ α) (p : σ) : Reaches A p p :=
  ⟨[], rfl⟩

theorem reaches_trans {A : DA.FinAcc σ α} {p q r : σ}
    (h₁ : Reaches A p q) (h₂ : Reaches A q r) : Reaches A p r := by
  obtain ⟨u, rfl⟩ := h₁
  obtain ⟨v, rfl⟩ := h₂
  exact ⟨u ++ v, FLTS.mtr_append_eq⟩

theorem reaches_of_transitionAct (A : DA.FinAcc σ α) (p : σ) (s : TransitionSemigroup A) :
    Reaches A p (transitionAct A p s) := by
  obtain ⟨w, rfl⟩ := transitionHom_surjective A s
  exact ⟨freeSemigroupToList w, (transitionAct_transitionHom A p w).symm⟩

theorem sameSCC_refl (A : DA.FinAcc σ α) (p : σ) : SameSCC A p p :=
  ⟨reaches_refl A p, reaches_refl A p⟩

theorem sameSCC_symm {A : DA.FinAcc σ α} {p q : σ} (h : SameSCC A p q) : SameSCC A q p :=
  ⟨h.2, h.1⟩

theorem sameSCC_trans {A : DA.FinAcc σ α} {p q r : σ}
    (h₁ : SameSCC A p q) (h₂ : SameSCC A q r) : SameSCC A p r :=
  ⟨reaches_trans h₁.1 h₂.1, reaches_trans h₂.2 h₁.2⟩

theorem reaches₂_iff (A : DA.FinAcc σ α) (p₁ p₂ q₁ q₂ : σ) :
    Reaches₂ A (p₁, p₂) (q₁, q₂) ↔ ∃ v : List α, A.mtr p₁ v = q₁ ∧ A.mtr p₂ v = q₂ := by
  simp only [Reaches₂, DA.prod_mtr_eq, Prod.mk.injEq]

theorem isCycleState₂_iff (A : DA.FinAcc σ α) (p₁ p₂ : σ) :
    IsCycleState₂ A (p₁, p₂) ↔ ∃ w : List α, w ≠ [] ∧ A.mtr p₁ w = p₁ ∧ A.mtr p₂ w = p₂ := by
  simp only [IsCycleState₂, DA.prod_mtr_eq, Prod.mk.injEq]

theorem reaches₂_refl (A : DA.FinAcc σ α) (pq : σ × σ) : Reaches₂ A pq pq :=
  ⟨[], rfl⟩

theorem reaches₂_trans {A : DA.FinAcc σ α} {a b c : σ × σ}
    (h₁ : Reaches₂ A a b) (h₂ : Reaches₂ A b c) : Reaches₂ A a c := by
  obtain ⟨u, rfl⟩ := h₁
  obtain ⟨v, rfl⟩ := h₂
  exact ⟨u ++ v, FLTS.mtr_append_eq⟩

theorem reaches₂_fst {A : DA.FinAcc σ α} {p₁ p₂ q₁ q₂ : σ}
    (h : Reaches₂ A (p₁, p₂) (q₁, q₂)) : Reaches A p₁ q₁ := by
  obtain ⟨v, hv₁, _⟩ := (reaches₂_iff A p₁ p₂ q₁ q₂).mp h
  exact ⟨v, hv₁⟩

theorem reaches₂_snd {A : DA.FinAcc σ α} {p₁ p₂ q₁ q₂ : σ}
    (h : Reaches₂ A (p₁, p₂) (q₁, q₂)) : Reaches A p₂ q₂ := by
  obtain ⟨v, _, hv₂⟩ := (reaches₂_iff A p₁ p₂ q₁ q₂).mp h
  exact ⟨v, hv₂⟩

theorem isCycleState₂_symm {A : DA.FinAcc σ α} {p q : σ}
    (h : IsCycleState₂ A (p, q)) : IsCycleState₂ A (q, p) := by
  rw [isCycleState₂_iff] at h ⊢
  obtain ⟨w, hw, hp, hq⟩ := h
  exact ⟨w, hw, hq, hp⟩

theorem isCycleState_fst_of_isCycleState₂ {A : DA.FinAcc σ α} {p q : σ}
    (h : IsCycleState₂ A (p, q)) : IsCycleState A p := by
  obtain ⟨w, hw, hp, _⟩ := (isCycleState₂_iff A p q).mp h
  exact ⟨w, hw, hp⟩

theorem isCycleState_snd_of_isCycleState₂ {A : DA.FinAcc σ α} {p q : σ}
    (h : IsCycleState₂ A (p, q)) : IsCycleState A q := by
  obtain ⟨w, hw, _, hq⟩ := (isCycleState₂_iff A p q).mp h
  exact ⟨w, hw, hq⟩

theorem isCycleState_of_transitionAct_fix {A : DA.FinAcc σ α} {p : σ}
    {s : TransitionSemigroup A} (h : transitionAct A p s = p) : IsCycleState A p := by
  obtain ⟨w, rfl⟩ := transitionHom_surjective A s
  rw [transitionAct_transitionHom] at h
  exact ⟨freeSemigroupToList w, freeSemigroupToList_ne_nil w, h⟩

theorem isCycleState₂_of_transitionAct_fix {A : DA.FinAcc σ α} {p q : σ}
    {s : TransitionSemigroup A} (hp : transitionAct A p s = p) (hq : transitionAct A q s = q) :
    IsCycleState₂ A (p, q) := by
  obtain ⟨w, rfl⟩ := transitionHom_surjective A s
  rw [transitionAct_transitionHom] at hp hq
  exact (isCycleState₂_iff A p q).mpr ⟨freeSemigroupToList w, freeSemigroupToList_ne_nil w, hp, hq⟩

theorem reaches₂_of_transitionAct (A : DA.FinAcc σ α) (p q : σ) (s : TransitionSemigroup A) :
    Reaches₂ A (p, q) (transitionAct A p s, transitionAct A q s) := by
  obtain ⟨w, rfl⟩ := transitionHom_surjective A s
  rw [reaches₂_iff]
  exact ⟨freeSemigroupToList w, (transitionAct_transitionHom A p w).symm,
    (transitionAct_transitionHom A q w).symm⟩

/-! ### The `T(p, q, s)` and `SCC(p, q, s)` constructions (Section 3, lines 340–355) -/

/-- Side condition for `SCC(p, q, s)`: `(p, s)` is a cycle state, `p ⪰ q`, and there exists `r`
such that `(q, r)` is a cycle state and `p ⪰ r ⪰ s`. -/
@[expose] def HasWitnessR (A : DA.FinAcc σ α) (p q s : σ) : Prop :=
  IsCycleState₂ A (p, s) ∧ Reaches A p q ∧
  ∃ r : σ, IsCycleState₂ A (q, r) ∧ Reaches A p r ∧ Reaches A r s

theorem sameSCC_iff_reaches (A : DA.FinAcc σ α) (p q : σ) :
    SameSCC A p q ↔ Reaches A p q ∧ Reaches A q p := Iff.rfl

theorem hasWitnessR_iff (A : DA.FinAcc σ α) (p q s : σ) :
    HasWitnessR A p q s ↔
      IsCycleState₂ A (p, s) ∧ Reaches A p q ∧
      ∃ r : σ, IsCycleState₂ A (q, r) ∧ Reaches A p r ∧ Reaches A r s := Iff.rfl

/-- The set `T = { t | (p, s) ⪰ (q, t), q ⪰ t, and (q, t) is a cycle state }` (Section 3). -/
@[expose] def targetSetT (A : DA.FinAcc σ α) (p q s : σ) : Set σ :=
  { t | Reaches₂ A (p, s) (q, t) ∧ Reaches A q t ∧ IsCycleState₂ A (q, t) }

theorem mem_targetSetT_iff (A : DA.FinAcc σ α) (p q s t : σ) :
    t ∈ targetSetT A p q s ↔
      Reaches₂ A (p, s) (q, t) ∧ Reaches A q t ∧ IsCycleState₂ A (q, t) := Iff.rfl

/-- Well-definedness of `SCC(p, q, s)`: whenever `HasWitnessR A p q s` holds, all states in
`targetSetT A p q s` lie in the same SCC of `Γ`. -/
@[expose] def SCCWellDefinedAt (A : DA.FinAcc σ α) (p q s : σ) : Prop :=
  HasWitnessR A p q s →
    ∀ t₁ ∈ targetSetT A p q s, ∀ t₂ ∈ targetSetT A p q s, SameSCC A t₁ t₂

theorem sccWellDefinedAt_iff (A : DA.FinAcc σ α) (p q s : σ) :
    SCCWellDefinedAt A p q s ↔
      (HasWitnessR A p q s →
        ∀ t₁ ∈ targetSetT A p q s, ∀ t₂ ∈ targetSetT A p q s, SameSCC A t₁ t₂) := Iff.rfl

/-- The set `SCC(p, q, s)`: the SCC containing `T` when `HasWitnessR` holds and `T` is nonempty,
and `∅` otherwise (Section 3, lines 340–355). -/
@[expose] def sccOf (A : DA.FinAcc σ α) (p q s : σ) : Set σ :=
  { x | HasWitnessR A p q s ∧ ∃ t ∈ targetSetT A p q s, SameSCC A t x }

theorem mem_sccOf_iff (A : DA.FinAcc σ α) (p q s x : σ) :
    x ∈ sccOf A p q s ↔
      HasWitnessR A p q s ∧ ∃ t ∈ targetSetT A p q s, SameSCC A t x := Iff.rfl

theorem mem_sccOf_of_mem_targetSetT {A : DA.FinAcc σ α} {p q s t : σ}
    (hw : HasWitnessR A p q s) (ht : t ∈ targetSetT A p q s) :
    t ∈ sccOf A p q s :=
  ⟨hw, t, ht, sameSCC_refl A t⟩

theorem sccOf_eq_scc_of_wellDefined {A : DA.FinAcc σ α} {p q s t : σ}
    (hwd : SCCWellDefinedAt A p q s) (hw : HasWitnessR A p q s) (ht : t ∈ targetSetT A p q s) :
    sccOf A p q s = { x | SameSCC A t x } := by
  ext x
  simp only [sccOf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, t', ht', htx⟩
    exact sameSCC_trans (hwd hw t ht t' ht') htx
  · intro htx
    exact ⟨hw, t, ht, htx⟩

theorem sccOf_eq_of_mem_both {A : DA.FinAcc σ α} {p₁ q₁ s₁ p₂ q₂ s₂ t : σ}
    (hwd₁ : SCCWellDefinedAt A p₁ q₁ s₁) (hwd₂ : SCCWellDefinedAt A p₂ q₂ s₂)
    (hw₁ : HasWitnessR A p₁ q₁ s₁) (hw₂ : HasWitnessR A p₂ q₂ s₂)
    (ht₁ : t ∈ targetSetT A p₁ q₁ s₁) (ht₂ : t ∈ targetSetT A p₂ q₂ s₂) :
    sccOf A p₁ q₁ s₁ = sccOf A p₂ q₂ s₂ := by
  rw [sccOf_eq_scc_of_wellDefined hwd₁ hw₁ ht₁, sccOf_eq_scc_of_wellDefined hwd₂ hw₂ ht₂]

theorem sccOf_eq_of_sameSCC_mem {A : DA.FinAcc σ α} {p₁ q₁ s₁ p₂ q₂ s₂ t₁ t₂ : σ}
    (hwd₁ : SCCWellDefinedAt A p₁ q₁ s₁) (hwd₂ : SCCWellDefinedAt A p₂ q₂ s₂)
    (hw₁ : HasWitnessR A p₁ q₁ s₁) (hw₂ : HasWitnessR A p₂ q₂ s₂)
    (ht₁ : t₁ ∈ targetSetT A p₁ q₁ s₁) (ht₂ : t₂ ∈ targetSetT A p₂ q₂ s₂)
    (hsim : SameSCC A t₁ t₂) :
    sccOf A p₁ q₁ s₁ = sccOf A p₂ q₂ s₂ := by
  rw [sccOf_eq_scc_of_wellDefined hwd₁ hw₁ ht₁, sccOf_eq_scc_of_wellDefined hwd₂ hw₂ ht₂]
  ext x
  exact ⟨fun h => sameSCC_trans (sameSCC_symm hsim) h, fun h => sameSCC_trans hsim h⟩

/-- The set `P(q, r)` of cycle states `p` with `p ⪰ q` and `p ⪰ r` (Lemma 15 & Corollary 16). -/
@[expose] def setP (A : DA.FinAcc σ α) (q r : σ) : Set σ :=
  { p | IsCycleState A p ∧ Reaches A p q ∧ Reaches A p r }

/-- The relation `r₁ ρ_r r₂` of Lemma 15 (relative to `p, q, r`): `(p, r₁)` and `(p, r₂)` are
cycle states and there exists `q₁` with `(q, r) ⪰ (q₁, r₁)` and `(q, r) ⪰ (q₁, r₂)`. -/
@[expose] def rhoRel (A : DA.FinAcc σ α) (p q r r₁ r₂ : σ) : Prop :=
  IsCycleState₂ A (p, r₁) ∧ IsCycleState₂ A (p, r₂) ∧
  ∃ q₁ : σ, Reaches₂ A (q, r) (q₁, r₁) ∧ Reaches₂ A (q, r) (q₁, r₂)

/-! ### Partial DFAs and sink-state completion (Section 2, lines 115–119; Theorem 14) -/

/-- A partial deterministic finite automaton (incomplete transition graph). -/
@[ext] structure PartialDA (σ α : Type*) where
  /-- Partial transition function; `none` denotes an absent transition. -/
  step : σ → α → Option σ
  /-- Initial state. -/
  start : σ
  /-- Set of accepting states. -/
  accept : Set σ

/-- Multi-step partial evaluation of a word from a state. -/
@[expose] def PartialDA.evalFrom (P : PartialDA σ α) : σ → List α → Option σ
  | q, [] => some q
  | q, a :: w => (P.step q a).bind fun q' => P.evalFrom q' w

/-- The language accepted by a partial DFA. -/
@[expose] def PartialDA.language (P : PartialDA σ α) : Language α :=
  { w | ∃ q ∈ P.accept, P.evalFrom P.start w = some q }

/-- Completing a partial DFA by adding a dead sink state `none` (Section 2, lines 117–119). -/
@[expose] def completeWithSink (P : PartialDA σ α) : DA.FinAcc (Option σ) α where
  tr
    | none, _ => none
    | some q, a => P.step q a
  start := some P.start
  accept := Option.some '' P.accept

@[simp] theorem completeWithSink_tr_none (P : PartialDA σ α) (a : α) :
    (completeWithSink P).tr none a = none := rfl

@[simp] theorem completeWithSink_tr_some (P : PartialDA σ α) (q : σ) (a : α) :
    (completeWithSink P).tr (some q) a = P.step q a := rfl

theorem completeWithSink_mem_accept_iff (P : PartialDA σ α) (x : Option σ) :
    x ∈ (completeWithSink P).accept ↔ ∃ q ∈ P.accept, some q = x := Iff.rfl

theorem completeWithSink_mtr_none (P : PartialDA σ α) (w : List α) :
    (completeWithSink P).mtr none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem completeWithSink_mtr_some (P : PartialDA σ α) (q : σ) (w : List α) :
    (completeWithSink P).mtr (some q) w = P.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (completeWithSink P).mtr (P.step q a) w = _
    cases h : P.step q a with
    | none => simpa [PartialDA.evalFrom, h] using completeWithSink_mtr_none P w
    | some q' => simpa [PartialDA.evalFrom, h] using ih q'

/-- Sink-state completion preserves the accepted language. -/
theorem completeWithSink_language (P : PartialDA σ α) :
    Acceptor.language (completeWithSink P) = P.language := by
  ext w
  change (completeWithSink P).mtr (some P.start) w ∈ Option.some '' P.accept ↔ _
  rw [completeWithSink_mtr_some]
  constructor
  · rintro ⟨q, hq, hEq⟩
    exact ⟨q, hq, hEq.symm⟩
  · rintro ⟨q, hq, hEq⟩
    exact ⟨q, hq, hEq.symm⟩

end AutomatonDefs

end Papers.arxiv_2011_06262
