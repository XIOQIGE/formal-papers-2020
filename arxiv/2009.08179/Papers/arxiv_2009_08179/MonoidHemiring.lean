/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. K. Sen, S. K. Maity, Sumanta Das, "The
   endomorphism semiring of a commutative inverse semigroup", arXiv:2009.08179v1,
   https://arxiv.org/abs/2009.08179v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Papers.arxiv_2009_08179.Defs
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Basic.Finite.Set

/-!
# Simplicity of the Endomorphism Hemiring of a Commutative Inverse Monoid

Formalization of Section 4 of `arXiv:2009.08179v1`:
- The zero-fixing endomorphism hemiring `End_0(G)` (`AddMonoid.End G`), step endomorphisms
  `τ_{a,b} = μ_{0,b,a}`, generated subsemiring `T_G`, and finite-range ideal `R_G`.
- Infinite elements in additive semirings and their uniqueness (Definition 4.1).
- Composition identities `φ * τ_{a,b} = τ_{a, φ(b)}` and
  `τ_{c,d} * φ * τ_{a,b} ∈ {0, τ_{a,d}}`, plus the exact characterization of when `τ_{0,∞}` is
  infinite in `End_0(G)` vs. in any idempotent-separated subsemiring `E ⊆ End_0(G)` (Lemma 4.2).
- Ideal criterion for `T_G` in `End_0(G)` (Lemma 4.3).
- Finiteness of `G` from ideal-simplicity of a unital subsemiring `S ⊆ End_0(G)` meeting `R_G`
  or `T_G` nontrivially (Theorem 4.4, Corollary 4.5).
- Congruence-simplicity of idempotent-separated subsemirings `E ⊆ End_0(G)` containing `T_G` when
  `G` has at least two idempotents and an absorbing element `∞` (Theorem 4.6, Corollary 4.7).

## Source correspondence

- `main.tex` (`arXiv:2009.08179v1`, Section 4):
  - Section 4 preamble (lines 249–250): `zeroStepEnd`, `zeroStepSubsemiring`, `finiteRangeIdeal`,
    `zeroStepSubsemiring_le_finiteRangeIdeal`, `finiteRangeIdeal_isTwoSidedIdeal`.
  - Definition 4.1 (lines 252–254): `IsInfiniteElem`, `IsInfiniteElem.unique`.
  - Lemma 4.2 (lines 256–337): `mul_zeroStepEnd`,
    `zeroStepEnd_mul_mul_zeroStepEnd`, `isInfiniteElem_zeroStepEnd_iff`,
    `isInfiniteElem_zeroStepEnd_in_subsemiring`.
  - Lemma 4.3 (lines 339–363): `zeroStepSubsemiring_isTwoSidedIdeal`,
    `zeroStepSubsemiring_isTwoSidedIdeal_of_finite`.
  - Theorem 4.4 (lines 365–371): `finite_of_isIdealSimple`.
  - Corollary 4.5 (lines 373–379): `finite_of_isIdealSimple_inter_zeroStep`.
  - Theorem 4.6 (lines 381–390): `isSimpleAlgebra_of_zeroStepSubsemiring_le`.
  - Corollary 4.7 (lines 392–395): `isSimpleAlgebra_addMonoidEnd`.

## Formalization notes

- Lemma 4.2 (lines 265, 322–336) asserts that `τ_{0,∞}` is an infinite element of `End_0(G)`
  whenever `(G, +, 0)` has an absorbing element `∞`, claiming `x ≤_q 0 ↔ x = 0`. When `G` has
  nontrivial units (e.g., `G = ℤ₂ ∪ {∞}` at `x = 1`), `1 + (-1) = 0 ≤_q 0` so
  `(id_G + τ_{0,∞})(1) = 1 ≠ 0 = τ_{0,∞}(1)`. We prove that `τ_{0,∞}` is infinite in `End_0(G)`
  iff `0` has no nontrivial units (`∀ x, x + -x = 0 → x = 0`, `isInfiniteElem_zeroStepEnd_iff`),
  and that `τ_{0,∞}` is always infinite inside any idempotent-separated subsemiring
  `E ⊆ End_0(G)` (`isInfiniteElem_zeroStepEnd_in_subsemiring`), preserving Theorem 4.6 and
  Corollary 4.7.
-/

public section

namespace Papers.arxiv_2009_08179

open scoped Papers.arxiv_2009_08179

/-! ### 1. Zero-Fixing Endomorphism Hemiring `End_0(G)`, `T_G`, and `R_G` -/

section MonoidSetup

variable {G : Type*} [AddInverseSemigroup G] [Zero G]
  [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0]

/-- In a commutative inverse monoid, `0` is an additive idempotent. -/
lemma zero_mem_idempotents : (0 : G) ∈ AddInverseSemigroup.idempotents G :=
  zero_add (0 : G)

/-- In a commutative inverse monoid, `-0 = 0`. -/
@[simp]
lemma neg_zero_eq : -(0 : G) = (0 : G) := by
  have h1 : (0 : G) + -(0 : G) + (0 : G) = (0 : G) :=
    AddInverseSemigroup.add_neg_add_self (0 : G)
  rw [zero_add, add_zero] at h1
  exact h1

/-- `0 ≤_q x` holds for every element `x` of a commutative inverse monoid. -/
lemma zero_quasiLE (x : G) : QuasiLE (0 : G) x := by
  rw [quasiLE_iff, neg_zero_eq, zero_add, zero_add]

/-- Characterization of `x ≤_q 0` in a commutative inverse monoid: `x ≤_q 0 ↔ x + -x = 0`. -/
lemma quasiLE_zero_iff {x : G} : QuasiLE x (0 : G) ↔ x + -x = 0 := by
  rw [quasiLE_iff, add_zero]

/-- Forgetful embedding of `End_0(G)` (`AddMonoid.End G`) into `End(G)` (`SemigroupEnd G`). -/
@[expose]
def toSemigroupEnd (φ : AddMonoid.End G) : SemigroupEnd G :=
  ⟨φ.toAddHom⟩

@[simp]
lemma toSemigroupEnd_apply (φ : AddMonoid.End G) (x : G) :
    toSemigroupEnd φ x = φ x := rfl

lemma toSemigroupEnd_injective : Function.Injective (toSemigroupEnd (G := G)) := by
  intro φ ψ h
  ext x
  exact congrArg (fun f : SemigroupEnd G ↦ f x) h

/-- Two-valued `0`-fixing endomorphism `τ_{a,b} = μ_{0,b,a} ∈ End_0(G)`, sending `x` to `0` if
`x ≤_q a` and to `b + -b` otherwise. -/
noncomputable def zeroStepEnd (a b : G) : AddMonoid.End G where
  toFun x := stepEnd (0 : G) b a (zero_quasiLE b) x
  map_zero' := by
    rw [stepEnd_of_quasiLE (zero_quasiLE b) (zero_quasiLE a), neg_zero_eq, zero_add]
  map_add' x y := (stepEnd (0 : G) b a (zero_quasiLE b)).toAddHom.map_add' x y

lemma zeroStepEnd_of_quasiLE {a b x : G} (hxa : QuasiLE x a) :
    zeroStepEnd a b x = 0 := by
  change stepEnd (0 : G) b a (zero_quasiLE b) x = 0
  rw [stepEnd_of_quasiLE (zero_quasiLE b) hxa, neg_zero_eq, zero_add]

lemma zeroStepEnd_of_not_quasiLE {a b x : G} (hxa : ¬ QuasiLE x a) :
    zeroStepEnd a b x = b + -b := by
  change stepEnd (0 : G) b a (zero_quasiLE b) x = b + -b
  rw [stepEnd_of_not_quasiLE (zero_quasiLE b) hxa]

@[simp]
lemma toSemigroupEnd_zeroStepEnd (a b : G) :
    toSemigroupEnd (zeroStepEnd a b) = stepEnd (0 : G) b a (zero_quasiLE b) := by
  ext x; rfl

/-- `τ_{a,0} = 0` in `End_0(G)`. -/
@[simp]
lemma zeroStepEnd_zero_right (a : G) : zeroStepEnd a (0 : G) = 0 := by
  ext x
  by_cases hxa : QuasiLE x a
  · rw [zeroStepEnd_of_quasiLE hxa]; rfl
  · rw [zeroStepEnd_of_not_quasiLE hxa, neg_zero_eq, zero_add]; rfl

end MonoidSetup

/-- Inductive closure of `{τ_{a,b} | a, b ∈ G}` under `+` and `*` in `End_0(G)`. -/
inductive MemZeroStep (G : Type*) [AddInverseSemigroup G] [Zero G]
    [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0] :
    AddMonoid.End G → Prop
  | of_step (a b : G) : MemZeroStep G (zeroStepEnd a b)
  | add {f g : AddMonoid.End G} : MemZeroStep G f → MemZeroStep G g → MemZeroStep G (f + g)
  | mul {f g : AddMonoid.End G} : MemZeroStep G f → MemZeroStep G g → MemZeroStep G (f * g)

/-- The subsemiring `T_G` of `End_0(G)` generated by all `τ_{a,b}` (`a, b ∈ G`). -/
@[expose]
noncomputable def zeroStepSubsemiring (G : Type*) [AddInverseSemigroup G] [Zero G]
    [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0] :
    NonUnitalSubsemiring (AddMonoid.End G) where
  carrier := {φ | MemZeroStep G φ}
  zero_mem' := zeroStepEnd_zero_right (0 : G) ▸ MemZeroStep.of_step (0 : G) (0 : G)
  add_mem' := MemZeroStep.add
  mul_mem' := MemZeroStep.mul

/-- The ideal `R_G` of `End_0(G)` consisting of all `0`-fixing endomorphisms with finite range. -/
@[expose]
def finiteRangeIdeal (G : Type*) [AddInverseSemigroup G] [Zero G]
    [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0] :
    NonUnitalSubsemiring (AddMonoid.End G) where
  carrier := {φ : AddMonoid.End G | (Set.range φ).Finite}
  zero_mem' := by
    have hsub : Set.range (0 : AddMonoid.End G) ⊆ {(0 : G)} := by
      rintro _ ⟨x, rfl⟩
      exact Set.mem_singleton _
    exact (Set.finite_singleton (0 : G)).subset hsub
  add_mem' {φ ψ} hφ hψ := by
    have hsub : Set.range (φ + ψ) ⊆
        (fun p : G × G ↦ p.1 + p.2) '' (Set.range φ ×ˢ Set.range ψ) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(φ x, ψ x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
    exact ((hφ.prod hψ).image _).subset hsub
  mul_mem' {φ ψ} hφ _ := by
    have hsub : Set.range (φ * ψ) ⊆ Set.range φ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨ψ x, rfl⟩
    exact hφ.subset hsub

section MonoidSetup

variable {G : Type*} [AddInverseSemigroup G] [Zero G]
  [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0]

lemma zeroStepEnd_mem_zeroStepSubsemiring (a b : G) :
    zeroStepEnd a b ∈ zeroStepSubsemiring G :=
  MemZeroStep.of_step a b

/-- `T_G ⊆ R_G`: every element of `T_G` has finite range. -/
theorem zeroStepSubsemiring_le_finiteRangeIdeal :
    zeroStepSubsemiring G ≤ finiteRangeIdeal G := by
  intro φ hφ
  change MemZeroStep G φ at hφ
  induction hφ with
  | of_step a b =>
    have hsub : Set.range (zeroStepEnd a b) ⊆ ({0, b + -b} : Set G) := by
      rintro _ ⟨x, rfl⟩
      by_cases hxa : QuasiLE x a
      · left; exact zeroStepEnd_of_quasiLE hxa
      · right; exact zeroStepEnd_of_not_quasiLE hxa
    exact ((Set.finite_singleton (b + -b)).insert (0 : G)).subset hsub
  | add _ _ ih1 ih2 => exact (finiteRangeIdeal G).add_mem ih1 ih2
  | mul _ _ ih1 ih2 => exact (finiteRangeIdeal G).mul_mem ih1 ih2

/-- A two-sided ideal of a non-unital semiring `S` is a nonempty subset closed under `+` and
left and right multiplication by elements of `S`. -/
structure TwoSidedIdeal (S : Type*) [NonUnitalNonAssocSemiring S] where
  /-- Carrier set of the ideal. -/
  carrier : Set S
  /-- Zero belongs to the ideal. -/
  zero_mem' : (0 : S) ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {a b : S}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Closure under left multiplication by elements of `S`. -/
  mul_mem_left' : ∀ (s : S) {a : S}, a ∈ carrier → s * a ∈ carrier
  /-- Closure under right multiplication by elements of `S`. -/
  mul_mem_right' : ∀ {a : S} (s : S), a ∈ carrier → a * s ∈ carrier

instance {S : Type*} [NonUnitalNonAssocSemiring S] : SetLike (TwoSidedIdeal S) S where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- `R_G` is a two-sided ideal of `End_0(G)`. -/
theorem finiteRangeIdeal_isTwoSidedIdeal :
    ∃ I : TwoSidedIdeal (AddMonoid.End G), (I : Set (AddMonoid.End G)) = finiteRangeIdeal G := by
  refine ⟨{ carrier := finiteRangeIdeal G
            zero_mem' := (finiteRangeIdeal G).zero_mem
            add_mem' := fun ha hb ↦ (finiteRangeIdeal G).add_mem ha hb
            mul_mem_left' := fun α {φ} hφ ↦ by
              have hsub : Set.range (α * φ) ⊆ α '' Set.range φ := by
                rintro _ ⟨x, rfl⟩
                exact ⟨φ x, ⟨x, rfl⟩, rfl⟩
              exact (hφ.image α).subset hsub
            mul_mem_right' := fun {φ} α hφ ↦ by
              have hsub : Set.range (φ * α) ⊆ Set.range φ := by
                rintro _ ⟨x, rfl⟩
                exact ⟨α x, rfl⟩
              exact hφ.subset hsub }, rfl⟩

end MonoidSetup

/-! ### 2. Definition 4.1: Infinite Elements in Semirings -/

/-- Definition 4.1 (Golan): An element `a` in a semiring `S` is infinite iff `a + x = a = x + a`
for all `x ∈ S`. -/
@[expose]
def IsInfiniteElem {S : Type*} [Add S] (a : S) : Prop :=
  ∀ x : S, a + x = a ∧ x + a = a

/-- The infinite element in an additive magma is unique. -/
lemma IsInfiniteElem.unique {S : Type*} [Add S] {a b : S}
    (ha : IsInfiniteElem a) (hb : IsInfiniteElem b) : a = b :=
  (ha b).1.symm.trans (hb a).2

/-! ### 3. Lemma 4.2: Composition and Infinite-Element Properties of `τ_{a,b}` -/

section Lemma42

variable {G : Type*} [AddInverseSemigroup G] [Zero G]
  [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0]

/-- Lemma 4.2 (first identity): `φ * τ_{a,b} = τ_{a, φ(b)}` for all `a, b ∈ G` and
`φ ∈ End_0(G)`. -/
theorem mul_zeroStepEnd (φ : AddMonoid.End G) (a b : G) :
    φ * zeroStepEnd a b = zeroStepEnd a (φ b) := by
  have hneg : φ (-b) = -(φ b) := AddInverseSemigroup.map_neg φ.toAddHom b
  ext x
  change φ (zeroStepEnd a b x) = zeroStepEnd a (φ b) x
  by_cases hxa : QuasiLE x a
  · rw [zeroStepEnd_of_quasiLE hxa, zeroStepEnd_of_quasiLE hxa, map_zero]
  · rw [zeroStepEnd_of_not_quasiLE hxa, zeroStepEnd_of_not_quasiLE hxa, map_add, hneg]

/-- Lemma 4.2 (second identity): `τ_{c,d} * φ * τ_{a,b}` equals `0` if `φ(b) ≤_q c`, and
`τ_{a,d}` otherwise. -/
theorem zeroStepEnd_mul_mul_zeroStepEnd (a b c d : G) (φ : AddMonoid.End G)
    [Decidable (QuasiLE (φ b) c)] :
    zeroStepEnd c d * φ * zeroStepEnd a b =
      if QuasiLE (φ b) c then (0 : AddMonoid.End G) else zeroStepEnd a d := by
  rw [mul_assoc, mul_zeroStepEnd]
  by_cases hφbc : QuasiLE (φ b) c
  · simp only [hφbc, ↓reduceIte]
    ext x
    change zeroStepEnd c d (zeroStepEnd a (φ b) x) = 0
    by_cases hxa : QuasiLE x a
    · rw [zeroStepEnd_of_quasiLE hxa, map_zero]
    · rw [zeroStepEnd_of_not_quasiLE hxa,
        zeroStepEnd_of_quasiLE (quasiLE_add_neg_left_iff.mpr hφbc)]
  · simp only [hφbc, ↓reduceIte]
    ext x
    change zeroStepEnd c d (zeroStepEnd a (φ b) x) = zeroStepEnd a d x
    by_cases hxa : QuasiLE x a
    · rw [zeroStepEnd_of_quasiLE hxa, zeroStepEnd_of_quasiLE hxa, map_zero]
    · rw [zeroStepEnd_of_not_quasiLE hxa, zeroStepEnd_of_not_quasiLE hxa,
        zeroStepEnd_of_not_quasiLE (mt quasiLE_add_neg_left_iff.mp hφbc)]

/-- An additive absorbing element `∞ ∈ G` satisfies `x + ∞ = ∞ = ∞ + x` for all `x ∈ G`. -/
@[expose]
def IsAbsorbingElem (G : Type*) [Add G] (infty : G) : Prop :=
  ∀ x : G, x + infty = infty ∧ infty + x = infty

/-- Every additive absorbing element `∞` is idempotent (`∞ + ∞ = ∞`). -/
lemma IsAbsorbingElem.mem_idempotents {infty : G} (hinf : IsAbsorbingElem G infty) :
    infty ∈ AddInverseSemigroup.idempotents G :=
  (hinf infty).1

/-- Sharp form of Lemma 4.2 (third claim): in `End_0(G)`, `τ_{0,∞}` is an infinite element iff
`0` has no nontrivial units (`∀ x : G, x + -x = 0 → x = 0`, equivalently `x ≤_q 0 ↔ x = 0`). -/
theorem isInfiniteElem_zeroStepEnd_iff {infty : G} (hinf : IsAbsorbingElem G infty) :
    IsInfiniteElem (zeroStepEnd (0 : G) infty) ↔ ∀ x : G, x + -x = 0 → x = 0 := by
  have hinf_idem : infty + -infty = infty :=
    add_neg_of_mem_idempotents (hinf.mem_idempotents)
  refine ⟨fun hInf x hxx ↦ ?_, fun hUnit ψ ↦ ?_⟩
  · have h1 := congrArg (fun f : AddMonoid.End G ↦ f x) (hInf (1 : AddMonoid.End G)).2
    change x + zeroStepEnd (0 : G) infty x = zeroStepEnd (0 : G) infty x at h1
    have hq : QuasiLE x (0 : G) := quasiLE_zero_iff.mpr hxx
    rw [zeroStepEnd_of_quasiLE hq, add_zero] at h1
    exact h1
  · have hq0 : ∀ x : G, QuasiLE x (0 : G) ↔ x = 0 := fun x ↦
      ⟨fun hq ↦ hUnit x (quasiLE_zero_iff.mp hq),
       fun hx ↦ by rw [hx]; exact zero_quasiLE (0 : G)⟩
    have hsum : zeroStepEnd (0 : G) infty + ψ = zeroStepEnd (0 : G) infty := by
      ext x
      change zeroStepEnd (0 : G) infty x + ψ x = zeroStepEnd (0 : G) infty x
      by_cases hx : x = 0
      · rw [hx, map_zero, map_zero, zero_add]
      · have hnot : ¬ QuasiLE x (0 : G) := mt (hq0 x).mp hx
        rw [zeroStepEnd_of_not_quasiLE hnot, hinf_idem, (hinf (ψ x)).2]
    exact ⟨hsum, (add_comm _ _).trans hsum⟩

/-- Positive form of Lemma 4.2 for Theorem 4.6: in any subsemiring `E ⊆ End_0(G)` that is
separated by idempotents and contains `τ_{0,∞}`, `τ_{0,∞}` is an infinite element of `E`
for any commutative inverse monoid `G` with absorbing element `∞`. -/
theorem isInfiniteElem_zeroStepEnd_in_subsemiring
    {infty : G} (hinf : IsAbsorbingElem G infty)
    (E : NonUnitalSubsemiring (AddMonoid.End G))
    (hτ : zeroStepEnd (0 : G) infty ∈ E)
    (hSep : IsSeparatedByIdempotents {f : SemigroupEnd G | ∃ φ ∈ E, f = toSemigroupEnd φ}) :
    IsInfiniteElem (⟨zeroStepEnd (0 : G) infty, hτ⟩ : E) := by
  have hinf_idem : infty + -infty = infty :=
    add_neg_of_mem_idempotents (hinf.mem_idempotents)
  intro ψ
  have hsum : (⟨zeroStepEnd (0 : G) infty, hτ⟩ : E) + ψ = ⟨zeroStepEnd (0 : G) infty, hτ⟩ := by
    apply Subtype.ext
    apply toSemigroupEnd_injective
    by_contra hne
    have hmem1 : toSemigroupEnd (zeroStepEnd (0 : G) infty + ψ.1) ∈
        {f : SemigroupEnd G | ∃ φ ∈ E, f = toSemigroupEnd φ} :=
      ⟨zeroStepEnd (0 : G) infty + ψ.1, E.add_mem hτ ψ.2, rfl⟩
    have hmem2 : toSemigroupEnd (zeroStepEnd (0 : G) infty) ∈
        {f : SemigroupEnd G | ∃ φ ∈ E, f = toSemigroupEnd φ} :=
      ⟨zeroStepEnd (0 : G) infty, hτ, rfl⟩
    rcases hSep.2 hmem1 hmem2 hne with ⟨e, he, hfe⟩
    apply hfe
    change zeroStepEnd (0 : G) infty e + ψ.1 e = zeroStepEnd (0 : G) infty e
    by_cases he0 : e = 0
    · rw [he0, map_zero, map_zero, zero_add]
    · have hnot : ¬ QuasiLE e (0 : G) := by
        intro hq
        rw [quasiLE_zero_iff, add_neg_of_mem_idempotents he] at hq
        exact he0 hq
      rw [zeroStepEnd_of_not_quasiLE hnot, hinf_idem, (hinf (ψ.1 e)).2]
  exact ⟨hsum, (add_comm _ _).trans hsum⟩

end Lemma42

/-! ### 4. Lemma 4.3: Ideal Criterion for `T_G` -/

section Lemma43

variable {G : Type*} [AddInverseSemigroup G] [Zero G]
  [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0]

/-- Lemma 4.3: If `{x ∈ G | φ(x) ≤_q a}` is finite for all `a ∈ G` and `φ ∈ End_0(G)`, then
`T_G` is a two-sided ideal of `End_0(G)`. -/
theorem zeroStepSubsemiring_isTwoSidedIdeal
    (hfin : ∀ (a : G) (φ : AddMonoid.End G), {x : G | QuasiLE (φ x) a}.Finite) :
    ∃ I : TwoSidedIdeal (AddMonoid.End G),
      (I : Set (AddMonoid.End G)) = zeroStepSubsemiring G := by
  classical
  have hleft : ∀ (φ : AddMonoid.End G) {m : AddMonoid.End G},
      m ∈ zeroStepSubsemiring G → φ * m ∈ zeroStepSubsemiring G := by
    intro φ m hm
    change MemZeroStep G m at hm
    induction hm with
    | of_step a b =>
      rw [mul_zeroStepEnd]
      exact zeroStepEnd_mem_zeroStepSubsemiring a (φ b)
    | add _ _ ih1 ih2 =>
      rw [left_distrib]
      exact (zeroStepSubsemiring G).add_mem ih1 ih2
    | mul _ hg₂ ih1 _ =>
      rw [← mul_assoc]
      exact (zeroStepSubsemiring G).mul_mem ih1 hg₂
  have hright_step : ∀ (a b : G) (φ : AddMonoid.End G),
      ∃ g : G, zeroStepEnd a b * φ = zeroStepEnd g b := by
    intro a b φ
    let SFin : Finset G := (hfin a φ).toFinset
    let g : G := SFin.sum id
    have hmem_iff : ∀ x : G, x ∈ SFin ↔ QuasiLE (φ x) a := by
      intro x
      simp only [SFin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hle_g : ∀ y ∈ SFin, QuasiLE y g := by
      intro y hy
      rw [quasiLE_iff]
      have hdecomp : SFin.sum id = y + (SFin.erase y).sum id :=
        (Finset.add_sum_erase SFin id hy).symm
      change y + -y + SFin.sum id = SFin.sum id
      rw [hdecomp, ← add_assoc, AddInverseSemigroup.add_neg_add_self]
    have hφg_le : QuasiLE (φ g) a := by
      have hsum : ∀ s : Finset G, (∀ y ∈ s, QuasiLE (φ y) a) → QuasiLE (φ (s.sum id)) a := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty, map_zero, zero_quasiLE]
        | @insert y s hy ih =>
          intro hs
          rw [Finset.sum_insert hy, map_add]
          exact add_quasiLE_iff.mpr ⟨hs y (Finset.mem_insert_self y s),
            ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)⟩
      exact hsum SFin fun y hy ↦ (hmem_iff y).mp hy
    have hiff : ∀ z : G, QuasiLE z g ↔ QuasiLE (φ z) a := by
      intro z
      refine ⟨fun hzg ↦ ?_, fun hφz ↦ hle_g z ((hmem_iff z).mpr hφz)⟩
      have hφzg : QuasiLE (φ z) (φ g) := map_quasiLE φ.toAddHom hzg
      exact quasiLE_trans hφzg hφg_le
    refine ⟨g, ?_⟩
    ext x
    change zeroStepEnd a b (φ x) = zeroStepEnd g b x
    by_cases hφx : QuasiLE (φ x) a
    · have hxg : QuasiLE x g := (hiff x).mpr hφx
      rw [zeroStepEnd_of_quasiLE hφx, zeroStepEnd_of_quasiLE hxg]
    · have hxg : ¬ QuasiLE x g := fun h ↦ hφx ((hiff x).mp h)
      rw [zeroStepEnd_of_not_quasiLE hφx, zeroStepEnd_of_not_quasiLE hxg]
  have hright : ∀ {m : AddMonoid.End G} (φ : AddMonoid.End G),
      m ∈ zeroStepSubsemiring G → m * φ ∈ zeroStepSubsemiring G := by
    intro m φ hm
    change MemZeroStep G m at hm
    induction hm with
    | of_step a b =>
      rcases hright_step a b φ with ⟨g, hg⟩
      rw [hg]
      exact zeroStepEnd_mem_zeroStepSubsemiring g b
    | add _ _ ih1 ih2 =>
      rw [right_distrib]
      exact (zeroStepSubsemiring G).add_mem ih1 ih2
    | mul hf _ _ ih2 =>
      rw [mul_assoc]
      exact (zeroStepSubsemiring G).mul_mem hf ih2
  refine ⟨{ carrier := zeroStepSubsemiring G
            zero_mem' := (zeroStepSubsemiring G).zero_mem
            add_mem' := fun ha hb ↦ (zeroStepSubsemiring G).add_mem ha hb
            mul_mem_left' := fun φ {m} hm ↦ hleft φ hm
            mul_mem_right' := fun {m} φ hm ↦ hright φ hm }, rfl⟩

/-- Corollary in Lemma 4.3: In particular, if `G` is finite, then `T_G` is a two-sided ideal of
`End_0(G)`. -/
theorem zeroStepSubsemiring_isTwoSidedIdeal_of_finite [Finite G] :
    ∃ I : TwoSidedIdeal (AddMonoid.End G),
      (I : Set (AddMonoid.End G)) = zeroStepSubsemiring G :=
  zeroStepSubsemiring_isTwoSidedIdeal fun _ _ ↦ Set.toFinite _

end Lemma43

/-! ### 5. Theorem 4.4 and Corollary 4.5: Finiteness from Ideal-Simplicity -/

section IdealSimple

variable {G : Type*} [AddInverseSemigroup G] [Zero G]
  [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0]

/-- A non-unital semiring `S` is ideal-simple if it is nontrivial and its only two-sided ideals
are `{0}` and `S`. -/
@[expose]
def IsIdealSimple (S : Type*) [NonUnitalNonAssocSemiring S] : Prop :=
  Nontrivial S ∧ ∀ I : TwoSidedIdeal S,
    (I : Set S) = {0} ∨ (I : Set S) = Set.univ

/-- Inductive two-sided ideal generated by an element `β` in a non-unital semiring `S`. -/
inductive MemPrincipalIdeal {S : Type*} [NonUnitalNonAssocSemiring S] (β : S) : S → Prop
  | zero : MemPrincipalIdeal β 0
  | self : MemPrincipalIdeal β β
  | add {x y : S} : MemPrincipalIdeal β x → MemPrincipalIdeal β y → MemPrincipalIdeal β (x + y)
  | mul_left (s : S) {x : S} : MemPrincipalIdeal β x → MemPrincipalIdeal β (s * x)
  | mul_right {x : S} (s : S) : MemPrincipalIdeal β x → MemPrincipalIdeal β (x * s)

/-- Theorem 4.4: Let `S` be a subsemiring of `End_0(G)` containing `1`. If `S` is ideal-simple
and `S ∩ R_G ≠ {0}`, then `G` is finite. -/
theorem finite_of_isIdealSimple
    (S : NonUnitalSubsemiring (AddMonoid.End G))
    (h1 : (1 : AddMonoid.End G) ∈ S)
    (hSimp : IsIdealSimple S)
    (hMeet : ∃ β : AddMonoid.End G, β ∈ S ∧ β ∈ finiteRangeIdeal G ∧ β ≠ 0) :
    Finite G := by
  rcases hMeet with ⟨β, hβS, hβR, hβ0⟩
  let I : TwoSidedIdeal S :=
    { carrier := {x : S | MemPrincipalIdeal β x.1}
      zero_mem' := MemPrincipalIdeal.zero
      add_mem' := fun hx hy ↦ MemPrincipalIdeal.add hx hy
      mul_mem_left' := fun s {x} hx ↦ MemPrincipalIdeal.mul_left s.1 hx
      mul_mem_right' := fun {x} s hx ↦ MemPrincipalIdeal.mul_right s.1 hx }
  have hIne : (I : Set S) ≠ {0} := by
    intro heq
    have hmem : (⟨β, hβS⟩ : S) ∈ (I : Set S) := MemPrincipalIdeal.self
    rw [heq, Set.mem_singleton_iff] at hmem
    exact hβ0 (congrArg Subtype.val hmem)
  have hIuniv : (I : Set S) = Set.univ := by
    rcases hSimp.2 I with h0 | huniv
    · exact False.elim (hIne h0)
    · exact huniv
  have h1mem : MemPrincipalIdeal β (1 : AddMonoid.End G) := by
    have h := Set.mem_univ (⟨1, h1⟩ : S)
    rw [← hIuniv] at h
    exact h
  have hrange_fin : ∀ {m : AddMonoid.End G}, MemPrincipalIdeal β m → m ∈ finiteRangeIdeal G := by
    intro m hm
    rcases finiteRangeIdeal_isTwoSidedIdeal (G := G) with ⟨IR, hIR⟩
    have hmemIR : m ∈ (IR : Set (AddMonoid.End G)) := by
      induction hm with
      | zero => exact IR.zero_mem'
      | self => rw [hIR]; exact hβR
      | add _ _ ih1 ih2 => exact IR.add_mem' ih1 ih2
      | mul_left s _ ih => exact IR.mul_mem_left' s ih
      | mul_right s _ ih => exact IR.mul_mem_right' s ih
    rwa [hIR] at hmemIR
  have h1fin : (Set.range (1 : AddMonoid.End G)).Finite := hrange_fin h1mem
  have huniv_fin : (Set.univ : Set G).Finite := by
    have heq : Set.range (1 : AddMonoid.End G) = Set.univ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    rwa [heq] at h1fin
  have : Finite (Set.univ : Set G) := huniv_fin.to_subtype
  exact Finite.of_injective (fun x : G ↦ (⟨x, trivial⟩ : (Set.univ : Set G)))
    (fun _ _ h ↦ congrArg Subtype.val h)

/-- Corollary 4.5: Let `S` be a subsemiring of `End_0(G)` containing `1`. If `S` is ideal-simple
and `S ∩ T_G ≠ {0}`, then `G` is finite. -/
theorem finite_of_isIdealSimple_inter_zeroStep
    (S : NonUnitalSubsemiring (AddMonoid.End G))
    (h1 : (1 : AddMonoid.End G) ∈ S)
    (hSimp : IsIdealSimple S)
    (hMeet : ∃ β : AddMonoid.End G, β ∈ S ∧ β ∈ zeroStepSubsemiring G ∧ β ≠ 0) :
    Finite G := by
  rcases hMeet with ⟨β, hβS, hβT, hβ0⟩
  exact finite_of_isIdealSimple S h1 hSimp
    ⟨β, hβS, zeroStepSubsemiring_le_finiteRangeIdeal hβT, hβ0⟩

end IdealSimple

/-! ### 6. Theorem 4.6 and Corollary 4.7: Congruence-Simplicity of `E ⊆ End_0(G)` -/

section MonoidSimplicity

variable {G : Type*} [AddInverseSemigroup G] [Zero G]
  [Std.Commutative (α := G) (· + ·)] [Std.LawfulIdentity (α := G) (· + ·) 0]

/-- Every `0`-fixing endomorphism `φ ∈ End_0(G)` maps `E(G)` into `E(G)`. -/
lemma addMonoidEnd_map_mem_idempotents (φ : AddMonoid.End G) {e : G}
    (he : e ∈ AddInverseSemigroup.idempotents G) :
    φ e ∈ AddInverseSemigroup.idempotents G := by
  change φ e + φ e = φ e
  rw [← map_add, he]

/-- Theorem 4.6: Let `(G, +, 0)` be a commutative inverse monoid containing at least two
idempotents and an absorbing element `∞`. Let `E` be a subsemiring of `End_0(G)` such that `E`
is separated by idempotents and `T_G ⊆ E`. Then `E` is congruence-simple. -/
theorem isSimpleAlgebra_of_zeroStepSubsemiring_le
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    {infty : G} (hinf : IsAbsorbingElem G infty)
    (E : NonUnitalSubsemiring (AddMonoid.End G))
    (hT : zeroStepSubsemiring G ≤ E)
    (hSep : IsSeparatedByIdempotents {f : SemigroupEnd G | ∃ φ ∈ E, f = toSemigroupEnd φ}) :
    IsSimpleAlgebra E := by
  classical
  have hNontrivE : Nontrivial E := by
    rcases hE with ⟨e₁, he₁, e₂, he₂, hne_e⟩
    let τ₁ : E := ⟨zeroStepEnd (0 : G) e₁, hT (zeroStepEnd_mem_zeroStepSubsemiring 0 e₁)⟩
    let τ₂ : E := ⟨zeroStepEnd (0 : G) e₂, hT (zeroStepEnd_mem_zeroStepSubsemiring 0 e₂)⟩
    refine ⟨⟨τ₁, τ₂, fun h ↦ hne_e ?_⟩⟩
    have hx := congrArg (fun φ : E ↦ φ.1 (e₁ + e₂)) h
    change zeroStepEnd (0 : G) e₁ (e₁ + e₂) = zeroStepEnd (0 : G) e₂ (e₁ + e₂) at hx
    have hnot : ¬ QuasiLE (e₁ + e₂) (0 : G) := by
      intro hq
      have he12_idem : (e₁ + e₂) + (e₁ + e₂) = e₁ + e₂ := by
        calc
          (e₁ + e₂) + (e₁ + e₂) = (e₁ + e₁) + (e₂ + e₂) := by
            simp only [add_assoc]
            congr 1
            rw [← add_assoc, add_comm e₂ e₁, add_assoc]
          _ = e₁ + e₂ := by rw [he₁, he₂]
      rw [quasiLE_zero_iff, add_neg_of_mem_idempotents he12_idem] at hq
      have h1 : e₁ = 0 := by
        calc
          e₁ = e₁ + 0 := (add_zero e₁).symm
          _ = e₁ + (e₁ + e₂) := by rw [hq]
          _ = (e₁ + e₁) + e₂ := (add_assoc e₁ e₁ e₂).symm
          _ = e₁ + e₂ := by rw [he₁]
          _ = 0 := hq
      have h2 : e₂ = 0 := by
        calc
          e₂ = 0 + e₂ := (zero_add e₂).symm
          _ = (e₁ + e₂) + e₂ := by rw [hq]
          _ = e₁ + (e₂ + e₂) := add_assoc e₁ e₂ e₂
          _ = e₁ + e₂ := by rw [he₂]
          _ = 0 := hq
      exact hne_e (h1.trans h2.symm)
    rw [zeroStepEnd_of_not_quasiLE hnot, zeroStepEnd_of_not_quasiLE hnot,
      add_neg_of_mem_idempotents he₁, add_neg_of_mem_idempotents he₂] at hx
    exact hx
  have hτ_inf : IsInfiniteElem (⟨zeroStepEnd (0 : G) infty,
      hT (zeroStepEnd_mem_zeroStepSubsemiring 0 infty)⟩ : E) :=
    isInfiniteElem_zeroStepEnd_in_subsemiring hinf E
      (hT (zeroStepEnd_mem_zeroStepSubsemiring 0 infty)) hSep
  refine ⟨hNontrivE, fun R ↦ ?_⟩
  by_cases hR : R = ⊥
  · exact Or.inl hR
  · right
    have hex : ∃ φ ψ : E, R φ ψ ∧ φ ≠ ψ := by
      by_contra hall
      push Not at hall
      apply hR
      ext φ ψ
      exact ⟨fun h ↦ hall φ ψ h, fun h ↦ h ▸ R.refl φ⟩
    rcases hex with ⟨φ, ψ, hRφψ, hne_φψ⟩
    have hval_ne : toSemigroupEnd φ.1 ≠ toSemigroupEnd ψ.1 :=
      fun h ↦ hne_φψ (Subtype.ext (toSemigroupEnd_injective h))
    rcases hSep.2 ⟨φ.1, φ.2, rfl⟩ ⟨ψ.1, ψ.2, rfl⟩ hval_ne with ⟨e, he, hfe⟩
    simp only [toSemigroupEnd_apply] at hfe
    have hφe : φ.1 e ∈ AddInverseSemigroup.idempotents G := addMonoidEnd_map_mem_idempotents φ.1 he
    have hψe : ψ.1 e ∈ AddInverseSemigroup.idempotents G := addMonoidEnd_map_mem_idempotents ψ.1 he
    have h_either : ¬ QuasiLE (φ.1 e) (ψ.1 e) ∨ ¬ QuasiLE (ψ.1 e) (φ.1 e) := by
      by_cases h1 : QuasiLE (φ.1 e) (ψ.1 e)
      · right
        intro h2
        exact hfe (quasiLE_antisymm_of_mem_idempotents hφe hψe h1 h2)
      · exact Or.inl h1
    have h_step_zero : ∀ {φ' ψ' : E}, R φ' ψ' → ¬ QuasiLE (φ'.1 e) (ψ'.1 e) →
        ∀ a b : G, R ⟨zeroStepEnd a b, hT (zeroStepEnd_mem_zeroStepSubsemiring a b)⟩ 0 := by
      intro φ' ψ' hR' hnle a b
      let τ₁ : E := ⟨zeroStepEnd a e, hT (zeroStepEnd_mem_zeroStepSubsemiring a e)⟩
      let τ₂ : E := ⟨zeroStepEnd (ψ'.1 e) b, hT (zeroStepEnd_mem_zeroStepSubsemiring (ψ'.1 e) b)⟩
      have hcomp : R (τ₂ * φ' * τ₁) (τ₂ * ψ' * τ₁) := R.mul (R.mul (R.refl τ₂) hR') (R.refl τ₁)
      have hleft : τ₂ * φ' * τ₁ =
          ⟨zeroStepEnd a b, hT (zeroStepEnd_mem_zeroStepSubsemiring a b)⟩ := by
        apply Subtype.ext
        change zeroStepEnd (ψ'.1 e) b * φ'.1 * zeroStepEnd a e = zeroStepEnd a b
        rw [zeroStepEnd_mul_mul_zeroStepEnd]
        simp only [hnle, ↓reduceIte]
      have hright : τ₂ * ψ' * τ₁ = 0 := by
        apply Subtype.ext
        change zeroStepEnd (ψ'.1 e) b * ψ'.1 * zeroStepEnd a e = 0
        rw [zeroStepEnd_mul_mul_zeroStepEnd]
        simp only [quasiLE_refl (ψ'.1 e), ↓reduceIte]
      rwa [hleft, hright] at hcomp
    have h_all_step : ∀ a b : G,
        R ⟨zeroStepEnd a b, hT (zeroStepEnd_mem_zeroStepSubsemiring a b)⟩ 0 := by
      intro a b
      rcases h_either with h1 | h2
      · exact h_step_zero hRφψ h1 a b
      · exact h_step_zero (R.symm hRφψ) h2 a b
    let τ0 : E := ⟨zeroStepEnd (0 : G) infty, hT (zeroStepEnd_mem_zeroStepSubsemiring 0 infty)⟩
    have hτ0_zero : R τ0 0 := h_all_step 0 infty
    have h_all_zero : ∀ α : E, R α 0 := by
      intro α
      have h1 : R (α + τ0) (α + 0) := R.add (R.refl α) hτ0_zero
      rw [(hτ_inf α).2, add_zero] at h1
      exact R.trans (R.symm h1) hτ0_zero
    ext α β
    exact ⟨fun _ ↦ trivial, fun _ ↦ R.trans (h_all_zero α) (R.symm (h_all_zero β))⟩

/-- Corollary 4.7: Let `(G, +, 0)` be a commutative inverse monoid containing at least two
idempotents and an absorbing element `∞`. If `End_0(G)` is separated by idempotents, then
`End_0(G)` is congruence-simple. -/
theorem isSimpleAlgebra_addMonoidEnd
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    {infty : G} (hinf : IsAbsorbingElem G infty)
    (hSep : IsSeparatedByIdempotents (Set.range (toSemigroupEnd (G := G)))) :
    IsSimpleAlgebra (AddMonoid.End G) := by
  let topE : NonUnitalSubsemiring (AddMonoid.End G) :=
    { carrier := Set.univ
      zero_mem' := trivial
      add_mem' := fun _ _ ↦ trivial
      mul_mem' := fun _ _ ↦ trivial }
  have hSepTop : IsSeparatedByIdempotents
      {f : SemigroupEnd G | ∃ φ ∈ topE, f = toSemigroupEnd φ} := by
    have heq : {f : SemigroupEnd G | ∃ φ ∈ topE, f = toSemigroupEnd φ} =
        Set.range (toSemigroupEnd (G := G)) := by
      ext f
      exact ⟨fun ⟨φ, _, h⟩ ↦ ⟨φ, h.symm⟩, fun ⟨φ, h⟩ ↦ ⟨φ, trivial, h.symm⟩⟩
    rwa [heq]
  have hSimpTop :=
    isSimpleAlgebra_of_zeroStepSubsemiring_le hE hinf topE (fun _ _ ↦ trivial) hSepTop
  refine ⟨?_, fun R ↦ ?_⟩
  · have : Nontrivial topE := hSimpTop.1
    rcases exists_pair_ne topE with ⟨x, y, hxy⟩
    exact ⟨⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩⟩
  · let R' : RingCon topE :=
      { r := fun a b ↦ R a.1 b.1
        iseqv := ⟨fun a ↦ R.refl _, fun h ↦ R.symm h, fun h1 h2 ↦ R.trans h1 h2⟩
        add' := fun h1 h2 ↦ R.add h1 h2
        mul' := fun h1 h2 ↦ R.mul h1 h2 }
    rcases hSimpTop.2 R' with hbot | htop
    · left
      ext a b
      exact ⟨fun h ↦ Subtype.mk.inj ((RingCon.ext_iff.mp hbot ⟨a, trivial⟩ ⟨b, trivial⟩).mp h),
        fun h ↦ (RingCon.ext_iff.mp hbot ⟨a, trivial⟩ ⟨b, trivial⟩).mpr (Subtype.ext h)⟩
    · right
      ext a b
      exact RingCon.ext_iff.mp htop ⟨a, trivial⟩ ⟨b, trivial⟩

end MonoidSimplicity

end Papers.arxiv_2009_08179
