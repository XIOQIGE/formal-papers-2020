module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Sneha K K, "Generalized groups
   and module groupoids", arXiv:2010.05756 (v1), https://arxiv.org/abs/2010.05756. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GeneralizedGroup.Basic
public import PaperLib.CategoryTheory.Groupoid.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2010_05756.Defs

/-!
# Generalized Groups, Examples, Homomorphisms, and Generalized Group Groupoids

This module formalizes Sections 2 and 2.1 of Romeo and Sneha (arXiv:2010.05756v1):
groupoids and pair groupoids, rectangular bands as normal generalized groups, complete digraphs
without multiple edges, the upper-row $2 \times 2$ matrix generalized group over a field and over
$\mathbb{R}$, preservation of local identities, inverses, and generalized subgroups under
homomorphisms, the category of generalized groups, and the pair generalized group groupoid
$G \times G$ over a generalized group $G$.

## Main declarations

- `Papers.arxiv_2010_05756.singleObjGroupoid`: every group regarded as a one-object groupoid
  (Examples 1–2).
- `Papers.arxiv_2010_05756.pairGroupoidComp`: partial composition on the pair groupoid
  $X \times X$ (Example 3).
- `Papers.arxiv_2010_05756.RectBand`, `Papers.arxiv_2010_05756.RectBand.isNormal`,
  `Papers.arxiv_2010_05756.RectBand.toReesMatrix`: rectangular band semigroup $I \times \Lambda$
  as a normal generalized group (Theorem 1).
- `Papers.arxiv_2010_05756.CompleteDigraphEdge`,
  `Papers.arxiv_2010_05756.completeDigraphEdge_isNormal`: complete digraph without multiple
  edges as a normal generalized group (Example 4).
- `Papers.arxiv_2010_05756.TopRowMat`, `Papers.arxiv_2010_05756.TopRowMat.toMatrix`,
  `Papers.arxiv_2010_05756.TopRowMat.localId_eq`, `Papers.arxiv_2010_05756.TopRowMat.inv_eq`,
  `Papers.arxiv_2010_05756.TopRowMat.localId_mul`, `Papers.arxiv_2010_05756.TopRowMat.isNormal`,
  `Papers.arxiv_2010_05756.exists_localId_ne_topRowMat_real`: upper-row $2 \times 2$ matrix
  generalized group (Example 5).
- `Papers.arxiv_2010_05756.genGroupHom_preserves`, `Papers.arxiv_2010_05756.GenGroupCat`:
  homomorphism preservation theorem and category of generalized groups (Theorem 2).
- `Papers.arxiv_2010_05756.instGeneralizedGroupGroupoidCodiscrete`: the pair groupoid $G \times G$
  of a generalized group as a generalized group groupoid (Example 6).

## Source correspondence

- `main.tex` (arXiv:2010.05756v1):
  - Section 2: Example 1 (lines 105–110), Definition 2 (lines 112–116), Examples 2–3
    (lines 118–127), and Definition 3 & category $\mathbf{Gpd}$ (lines 128–144).
  - Section 2.1: Theorem 1 (lines 182–201), Example 4 (lines 202–225), Example 5
    (lines 227–244), Theorem 2 (lines 252–261), category $GG$ (lines 263–264), and Example 6
    (lines 296–312).

## Formalization notes

- Definition 2 (`main.tex` line 115) writes $\mathcal{G}(a, a) \neq \emptyset$ for every object
  $a$ (a typographical slip for $\mathcal{G}(a, b) \neq \emptyset$ for all objects $a, b$).
  `not_connected_of_nonempty_endomorphisms` witnesses that the literal endomorphism condition
  does not imply connectedness on `Discrete Bool`, and `nonempty_coherentArrows` uses the
  standard condition `∀ a b : V, Nonempty (a ⟶ b)`.
-/

@[expose] public section

namespace Papers.arxiv_2010_05756

open CategoryTheory PaperLib

/-! ### Section 2: Groupoids, One-Object Groupoids, and Pair Groupoids -/

/-- Examples 1–2: Every group `G` determines a one-object groupoid `SingleObj G`. -/
@[instance_reducible]
def singleObjGroupoid (G : Type*) [Group G] : Groupoid (SingleObj G) :=
  inferInstance

/-- Example 3: Partial composition on the pair groupoid `X × X` over a type `X`, sending
composable pairs `(x, y)` and `(y, v)` to `(x, v)`. -/
def pairGroupoidComp {X : Type*} (p q : X × X) (_ : p.2 = q.1) : X × X :=
  (p.1, q.2)

@[simp, grind =]
theorem pairGroupoidComp_apply {X : Type*} (x y v : X) :
    pairGroupoidComp (x, y) (y, v) rfl = (x, v) :=
  rfl

/-- Left identity `(x, x)` for `(x, y)` in the pair groupoid `X × X`. -/
theorem pairGroupoidComp_left_id {X : Type*} (x y : X) :
    pairGroupoidComp (x, x) (x, y) rfl = (x, y) :=
  rfl

/-- Right identity `(y, y)` for `(x, y)` in the pair groupoid `X × X`. -/
theorem pairGroupoidComp_right_id {X : Type*} (x y : X) :
    pairGroupoidComp (x, y) (y, y) rfl = (x, y) :=
  rfl

/-- Formalization note for Definition 2 (`main.tex` line 115): requiring only
$\mathcal{G}(a, a) \neq \emptyset$ for every object $a$ does not imply connectedness
($\mathcal{G}(a, b) \neq \emptyset$ for all $a, b$), as witnessed by the discrete groupoid on
`Bool`. -/
theorem not_connected_of_nonempty_endomorphisms :
    ¬ (∀ (V : Type) [Groupoid V], (∀ a : V, Nonempty (a ⟶ a)) → ∀ a b : V, Nonempty (a ⟶ b)) := by
  intro h
  let instGrpdBool : Groupoid Bool :=
    { Hom := fun a b ↦ ULift (PLift (a = b))
      id := fun _ ↦ ⟨⟨rfl⟩⟩
      comp := fun f g ↦ ⟨⟨f.down.down.trans g.down.down⟩⟩
      inv := fun f ↦ ⟨⟨f.down.down.symm⟩⟩ }
  rcases @h Bool instGrpdBool (fun a ↦ ⟨⟨⟨rfl⟩⟩⟩) true false with ⟨f⟩
  exact Bool.noConfusion f.down.down

/-- The category `Grpd` of small groupoids and functors (`Gpd` in Section 2). -/
abbrev GrpdCategory : Type _ :=
  Grpd.{0, 0}

/-! ### Section 2.1: Theorem 1 — Rectangular Band Semigroups -/

/-- A **rectangular band** `RectBand I Λ` on index types `I` and `Λ`, with multiplication
`(i, λ) * (j, μ) = (i, μ)`. -/
@[ext]
structure RectBand (I Λ : Type*) where
  /-- Left index in `I`. -/
  fst : I
  /-- Right index in `Λ`. -/
  snd : Λ

namespace RectBand

section Semigroup

variable {I Λ : Type*}

instance instSemigroup : Semigroup (RectBand I Λ) where
  mul a b := ⟨a.fst, b.snd⟩
  mul_assoc _ _ _ := rfl

@[simp, grind =]
theorem mul_fst (a b : RectBand I Λ) : (a * b).fst = a.fst :=
  rfl

@[simp, grind =]
theorem mul_snd (a b : RectBand I Λ) : (a * b).snd = b.snd :=
  rfl

@[simp, grind =]
theorem mk_mul_mk (i j : I) (l m : Λ) :
    (⟨i, l⟩ : RectBand I Λ) * ⟨j, m⟩ = ⟨i, m⟩ :=
  rfl

/-- Every element of a rectangular band is idempotent: $a \cdot a = a$. -/
@[simp, grind =]
theorem mul_self (a : RectBand I Λ) : a * a = a :=
  rfl

/-- Canonical multiplicative isomorphism between `RectBand I Λ` and the trivial-group Rees matrix
semigroup `ReesMatrixGroup Unit I Λ (fun _ _ ↦ ())`. -/
def toReesMatrix : RectBand I Λ ≃* ReesMatrixGroup Unit I Λ (fun _ _ ↦ ()) where
  toFun a := ⟨a.fst, (), a.snd⟩
  invFun x := ⟨x.row, x.col⟩
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_mul' _ _ := rfl

end Semigroup

section Group

variable {I Λ : Type*} [Nonempty I] [Nonempty Λ]

/-- Theorem 1 (part 1): Every nonempty rectangular band `RectBand I Λ` is a generalized group. -/
instance instIsGeneralizedGroup : IsGeneralizedGroup (RectBand I Λ) :=
  PaperLib.MulEquiv.isGeneralizedGroup (toReesMatrix (I := I) (Λ := Λ))

/-- In a rectangular band, every element is its own local identity:
$e(i, \lambda) = (i, \lambda)$. -/
@[simp, grind =]
theorem localId_eq (a : RectBand I Λ) : GeneralizedGroup.localId a = a :=
  (GeneralizedGroup.localId_unique (mul_self a) (mul_self a)).symm

/-- In a rectangular band, every element is its own local inverse:
$(i, \lambda)^{-1} = (i, \lambda)$. -/
@[simp, grind =]
theorem inv_eq (a : RectBand I Λ) : GeneralizedGroup.inv a = a :=
  (GeneralizedGroup.inv_unique (by simp) (by simp)).symm

/-- Theorem 1 (part 2): Every nonempty rectangular band `RectBand I Λ` is a normal generalized
group. -/
theorem isNormal : GeneralizedGroup.IsNormal (RectBand I Λ) := by
  rw [GeneralizedGroup.isNormal_iff]
  intro a b
  simp

end Group

end RectBand

/-! ### Section 2.1: Example 4 — Complete Digraph Without Multiple Edges -/

/-- Example 4: Directed edges of a complete digraph without multiple edges on vertex type `V`,
uniquely determined by their domain `dom` and range `cod`, composed via `f * g = (dom f, cod g)`. -/
abbrev CompleteDigraphEdge (V : Type*) : Type _ :=
  RectBand V V

/-- Example 4: The edge semigroup of a nonempty complete digraph without multiple edges is a
normal generalized group in which every edge satisfies $e(f) = f^{-1} = f$. -/
theorem completeDigraphEdge_isNormal (V : Type*) [Nonempty V] :
    GeneralizedGroup.IsNormal (CompleteDigraphEdge V) :=
  RectBand.isNormal

/-! ### Section 2.1: Example 5 — Upper-Row $2 \times 2$ Matrix Generalized Group -/

/-- Example 5: The semigroup of $2 \times 2$ matrices
$\begin{pmatrix} a & b \\ 0 & 0 \end{pmatrix}$ over a field `K` with $a \neq 0$,
with multiplication $(a, b) \cdot (c, d) = (ac, ad)$. -/
@[ext]
structure TopRowMat (K : Type*) [Field K] where
  /-- Top-left entry $a \in K$. -/
  a : K
  /-- Nonvanishing witness $a \neq 0$. -/
  ha : a ≠ 0
  /-- Top-right entry $b \in K$. -/
  b : K

namespace TopRowMat

section Field

variable {K : Type*} [Field K]

/-- Embedding of `TopRowMat K` into $2 \times 2$ matrices `Matrix (Fin 2) (Fin 2) K`. -/
def toMatrix (x : TopRowMat K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then x.a else x.b) else 0

@[simp, grind =]
theorem toMatrix_apply_zero_zero (x : TopRowMat K) : x.toMatrix 0 0 = x.a :=
  rfl

@[simp, grind =]
theorem toMatrix_apply_zero_one (x : TopRowMat K) : x.toMatrix 0 1 = x.b :=
  rfl

@[simp, grind =]
theorem toMatrix_apply_one_zero (x : TopRowMat K) : x.toMatrix 1 0 = 0 :=
  rfl

@[simp, grind =]
theorem toMatrix_apply_one_one (x : TopRowMat K) : x.toMatrix 1 1 = 0 :=
  rfl

instance instSemigroup : Semigroup (TopRowMat K) where
  mul x y := ⟨x.a * y.a, mul_ne_zero x.ha y.ha, x.a * y.b⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.a y.a z.a
    · exact mul_assoc x.a y.a z.b

@[simp, grind =]
theorem mul_a (x y : TopRowMat K) : (x * y).a = x.a * y.a :=
  rfl

@[simp, grind =]
theorem mul_b (x y : TopRowMat K) : (x * y).b = x.a * y.b :=
  rfl

/-- `toMatrix` preserves matrix multiplication. -/
theorem toMatrix_mul (x y : TopRowMat K) :
    (x * y).toMatrix = x.toMatrix * y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Example 5 (part 1): `TopRowMat K` is a generalized group over any field `K`. -/
instance instIsGeneralizedGroup : IsGeneralizedGroup (TopRowMat K) where
  nonempty' := ⟨⟨1, one_ne_zero, 0⟩⟩
  existsUnique_id x := by
    refine ⟨⟨1, one_ne_zero, x.b / x.a⟩, ⟨?_, ?_⟩, ?_⟩
    · ext
      · exact mul_one x.a
      · exact mul_div_cancel₀ x.b x.ha
    · ext
      · exact one_mul x.a
      · exact one_mul x.b
    · rintro ⟨c, hc, d⟩ ⟨hxc, _⟩
      have ha : x.a * c = x.a := congrArg TopRowMat.a hxc
      have hc1 : c = 1 := mul_left_cancel₀ x.ha (ha.trans (mul_one x.a).symm)
      have hb : x.a * d = x.b := congrArg TopRowMat.b hxc
      have hd : d = x.b / x.a := by
        rw [← hb, mul_div_cancel_left₀ _ x.ha]
      ext
      · exact hc1
      · exact hd
  exists_inv x := by
    refine ⟨⟨x.a⁻¹, inv_ne_zero x.ha, x.b / x.a ^ 2⟩, ⟨1, one_ne_zero, x.b / x.a⟩,
      ⟨?_, ?_⟩, ?_, ?_⟩
    · ext
      · exact mul_one x.a
      · exact mul_div_cancel₀ x.b x.ha
    · ext
      · exact one_mul x.a
      · exact one_mul x.b
    · ext
      · exact mul_inv_cancel₀ x.ha
      · change x.a * (x.b / x.a ^ 2) = x.b / x.a
        rw [sq, ← div_div, mul_div_cancel₀ _ x.ha]
    · ext
      · exact inv_mul_cancel₀ x.ha
      · change x.a⁻¹ * x.b = x.b / x.a
        rw [inv_mul_eq_div]

/-- Example 5 (part 2): Local identity formula
$e\begin{pmatrix} a & b \\ 0 & 0 \end{pmatrix} = \begin{pmatrix} 1 & b/a \\ 0 & 0 \end{pmatrix}$. -/
@[simp, grind =]
theorem localId_eq (x : TopRowMat K) :
    GeneralizedGroup.localId x = ⟨1, one_ne_zero, x.b / x.a⟩ := by
  refine (GeneralizedGroup.localId_unique ?_ ?_).symm
  · ext
    · exact mul_one x.a
    · exact mul_div_cancel₀ x.b x.ha
  · ext
    · exact one_mul x.a
    · exact one_mul x.b

/-- Example 5 (part 3): Local inverse formula
$\begin{pmatrix} a & b \\ 0 & 0 \end{pmatrix}^{-1} =
\begin{pmatrix} 1/a & b/a^2 \\ 0 & 0 \end{pmatrix}$. -/
@[simp, grind =]
theorem inv_eq (x : TopRowMat K) :
    GeneralizedGroup.inv x = ⟨x.a⁻¹, inv_ne_zero x.ha, x.b / x.a ^ 2⟩ := by
  refine (GeneralizedGroup.inv_unique ?_ ?_).symm
  · ext
    · simp [mul_inv_cancel₀ x.ha]
    · simp only [mul_b, localId_eq, sq, ← div_div, mul_div_cancel₀ _ x.ha]
  · ext
    · simp [inv_mul_cancel₀ x.ha]
    · simp only [mul_b, localId_eq, inv_mul_eq_div]

/-- Example 5 (part 4): Right-zero identity $e(A B) = e(B)$ for all $A, B \in G$. -/
@[grind =]
theorem localId_mul (x y : TopRowMat K) :
    GeneralizedGroup.localId (x * y) = GeneralizedGroup.localId y := by
  ext
  · simp [localId_eq]
  · simp only [localId_eq, mul_b, mul_a, mul_div_mul_left y.b y.a x.ha]

/-- Example 5 (part 5): `TopRowMat K` is a normal generalized group since
$e(A) \cdot e(B) = e(B) = e(AB)$. -/
theorem isNormal : GeneralizedGroup.IsNormal (TopRowMat K) := by
  rw [GeneralizedGroup.isNormal_iff]
  intro x y
  ext
  · simp [localId_eq]
  · simp [localId_eq, mul_div_mul_left y.b y.a x.ha]

end Field

end TopRowMat

/-- Example 5 over $\mathbb{R}$ has distinct local identities, hence is a non-group normal
generalized group. -/
theorem exists_localId_ne_topRowMat_real :
    ∃ A B : TopRowMat ℝ, GeneralizedGroup.localId A ≠ GeneralizedGroup.localId B := by
  refine ⟨⟨1, one_ne_zero, 1⟩, ⟨1, one_ne_zero, 0⟩, ?_⟩
  intro h
  have hb := congrArg TopRowMat.b h
  simp at hb

/-! ### Section 2.1: Theorem 2 & Category $GG$ -/

/-- Theorem 2: A homomorphism $f : G \to H$ of generalized groups preserves local identities,
local inverses, and generalized subgroups. -/
theorem genGroupHom_preserves {G H : Type*} [Semigroup G] [IsGeneralizedGroup G]
    [Semigroup H] [IsGeneralizedGroup H] (f : G →ₙ* H) :
    (∀ a : G, f (GeneralizedGroup.localId a) = GeneralizedGroup.localId (f a)) ∧
      (∀ a : G, f (GeneralizedGroup.inv a) = GeneralizedGroup.inv (f a)) ∧
      (∀ K : Set G, GeneralizedGroup.IsSubgroup K → GeneralizedGroup.IsSubgroup (f '' K)) :=
  ⟨fun a ↦ GeneralizedGroup.map_localId f a,
   fun a ↦ GeneralizedGroup.map_inv f a,
   fun _ hK ↦ GeneralizedGroup.IsSubgroup.image f hK⟩

/-- Bundled object in the category $GG$ of generalized groups and their homomorphisms. -/
structure GenGroupCat where
  /-- Underlying carrier type. -/
  carrier : Type*
  /-- Semigroup structure on the carrier. -/
  [semigroup : Semigroup carrier]
  /-- Generalized group structure on the carrier. -/
  [isGeneralizedGroup : IsGeneralizedGroup carrier]

instance GenGroupCat.instSemigroup (G : GenGroupCat) : Semigroup G.carrier :=
  G.semigroup

instance GenGroupCat.instIsGeneralizedGroup (G : GenGroupCat) : IsGeneralizedGroup G.carrier :=
  G.isGeneralizedGroup

/-- Category $GG$ of generalized groups and multiplicative homomorphisms. -/
instance instCategoryGenGroupCat : Category GenGroupCat where
  Hom G H := G.carrier →ₙ* H.carrier
  id G :=
    { toFun := fun x ↦ x
      map_mul' := fun _ _ ↦ rfl }
  comp f g := g.comp f

/-! ### Section 2.1: Example 6 — Pair Generalized Group Groupoid $G \times G$ -/

section PairGroupGroupoid

variable {G : Type*} [AddSemigroup G] [IsAddGeneralizedGroup G]

/-- Total arrow in the pair groupoid `Codiscrete X` from `a` to `b`. -/
abbrev codiscreteArrow {X : Type*} (a b : X) : GrpdArrow (Codiscrete X) :=
  GrpdArrow.mk (a := Codiscrete.mk a) (b := Codiscrete.mk b) ()

/-- Additive semigroup structure on total arrows of `Codiscrete G`. -/
@[instance_reducible]
def instAddSemigroupGrpdArrowCodiscrete : AddSemigroup (GrpdArrow (Codiscrete G)) where
  add f g := codiscreteArrow (f.1.1.as + g.1.1.as) (f.1.2.as + g.1.2.as)
  add_assoc f g h := by
    rcases f with ⟨⟨⟨a₁⟩, ⟨b₁⟩⟩, ⟨⟩⟩
    rcases g with ⟨⟨⟨a₂⟩, ⟨b₂⟩⟩, ⟨⟩⟩
    rcases h with ⟨⟨⟨a₃⟩, ⟨b₃⟩⟩, ⟨⟩⟩
    change codiscreteArrow ((a₁ + a₂) + a₃) ((b₁ + b₂) + b₃) =
      codiscreteArrow (a₁ + (a₂ + a₃)) (b₁ + (b₂ + b₃))
    rw [add_assoc, add_assoc]

theorem isAddGeneralizedGroupGrpdArrowCodiscrete :
    @IsAddGeneralizedGroup (GrpdArrow (Codiscrete G)) instAddSemigroupGrpdArrowCodiscrete := by
  let : AddSemigroup (GrpdArrow (Codiscrete G)) := instAddSemigroupGrpdArrowCodiscrete
  refine IsAddGeneralizedGroup.ofMultiplicative ?_
  refine
    { nonempty' :=
        let ⟨g⟩ := IsGeneralizedGroup.nonempty' (G := Multiplicative G)
        ⟨Multiplicative.ofAdd
          (codiscreteArrow (Multiplicative.toAdd g) (Multiplicative.toAdd g))⟩
      existsUnique_id := fun f ↦ ?_
      exists_inv := fun f ↦ ?_ }
  · rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    refine ⟨Multiplicative.ofAdd
      (codiscreteArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b)),
      ⟨?_, ?_⟩, ?_⟩
    · change codiscreteArrow (a + AddGeneralizedGroup.localId a)
        (b + AddGeneralizedGroup.localId b) = codiscreteArrow a b
      simp
    · change codiscreteArrow (AddGeneralizedGroup.localId a + a)
        (AddGeneralizedGroup.localId b + b) = codiscreteArrow a b
      simp
    · rintro e ⟨hfe, hef⟩
      rcases e with ⟨⟨⟨c⟩, ⟨d⟩⟩, ⟨⟩⟩
      have hfe' : codiscreteArrow (a + c) (b + d) = codiscreteArrow a b := hfe
      have hef' : codiscreteArrow (c + a) (d + b) = codiscreteArrow a b := hef
      have hc : c = AddGeneralizedGroup.localId a :=
        AddGeneralizedGroup.localId_unique
          (congrArg (fun u : GrpdArrow (Codiscrete G) ↦ u.1.1.as) hfe')
          (congrArg (fun u : GrpdArrow (Codiscrete G) ↦ u.1.1.as) hef')
      have hd : d = AddGeneralizedGroup.localId b :=
        AddGeneralizedGroup.localId_unique
          (congrArg (fun u : GrpdArrow (Codiscrete G) ↦ u.1.2.as) hfe')
          (congrArg (fun u : GrpdArrow (Codiscrete G) ↦ u.1.2.as) hef')
      subst c d
      rfl
  · rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    refine ⟨Multiplicative.ofAdd
        (codiscreteArrow (AddGeneralizedGroup.neg a) (AddGeneralizedGroup.neg b)),
      Multiplicative.ofAdd
        (codiscreteArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b)),
      ⟨?_, ?_⟩, ?_, ?_⟩
    · change codiscreteArrow (a + AddGeneralizedGroup.localId a)
        (b + AddGeneralizedGroup.localId b) = codiscreteArrow a b
      simp
    · change codiscreteArrow (AddGeneralizedGroup.localId a + a)
        (AddGeneralizedGroup.localId b + b) = codiscreteArrow a b
      simp
    · change codiscreteArrow (a + AddGeneralizedGroup.neg a)
        (b + AddGeneralizedGroup.neg b) =
        codiscreteArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b)
      simp
    · change codiscreteArrow (AddGeneralizedGroup.neg a + a)
        (AddGeneralizedGroup.neg b + b) =
        codiscreteArrow (AddGeneralizedGroup.localId a)
          (AddGeneralizedGroup.localId b)
      simp

private lemma codiscrete_localId_mk (a b : G) :
    @AddGeneralizedGroup.localId (GrpdArrow (Codiscrete G))
      instAddSemigroupGrpdArrowCodiscrete isAddGeneralizedGroupGrpdArrowCodiscrete
      (codiscreteArrow a b) =
        codiscreteArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b) := by
  let : AddSemigroup (GrpdArrow (Codiscrete G)) := instAddSemigroupGrpdArrowCodiscrete
  let : IsAddGeneralizedGroup (GrpdArrow (Codiscrete G)) :=
    isAddGeneralizedGroupGrpdArrowCodiscrete
  refine (AddGeneralizedGroup.localId_unique ?_ ?_).symm
  · change codiscreteArrow (a + AddGeneralizedGroup.localId a)
      (b + AddGeneralizedGroup.localId b) = codiscreteArrow a b
    simp
  · change codiscreteArrow (AddGeneralizedGroup.localId a + a)
      (AddGeneralizedGroup.localId b + b) = codiscreteArrow a b
    simp

private lemma codiscrete_neg_mk (a b : G) :
    @AddGeneralizedGroup.neg (GrpdArrow (Codiscrete G))
      instAddSemigroupGrpdArrowCodiscrete isAddGeneralizedGroupGrpdArrowCodiscrete
      (codiscreteArrow a b) =
        codiscreteArrow (AddGeneralizedGroup.neg a) (AddGeneralizedGroup.neg b) := by
  let : AddSemigroup (GrpdArrow (Codiscrete G)) := instAddSemigroupGrpdArrowCodiscrete
  let : IsAddGeneralizedGroup (GrpdArrow (Codiscrete G)) :=
    isAddGeneralizedGroupGrpdArrowCodiscrete
  refine (AddGeneralizedGroup.neg_unique ?_ ?_).symm
  · rw [codiscrete_localId_mk]
    change codiscreteArrow (a + AddGeneralizedGroup.neg a)
      (b + AddGeneralizedGroup.neg b) =
      codiscreteArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b)
    simp
  · rw [codiscrete_localId_mk]
    change codiscreteArrow (AddGeneralizedGroup.neg a + a)
      (AddGeneralizedGroup.neg b + b) =
      codiscreteArrow (AddGeneralizedGroup.localId a) (AddGeneralizedGroup.localId b)
    simp

/-- Example 6: For any additive generalized group `G`, the pair groupoid `Codiscrete G`
($G \times G$ over object set $G$) is a generalized group groupoid under componentwise
operations. -/
noncomputable instance instGeneralizedGroupGroupoidCodiscrete :
    GeneralizedGroupGroupoid (Codiscrete G) where
  addSemigroup := instAddSemigroupGrpdArrowCodiscrete
  isAddGeneralizedGroup := isAddGeneralizedGroupGrpdArrowCodiscrete
  addObj a b := Codiscrete.mk (a.as + b.as)
  dom_add _ _ := rfl
  cod_add _ _ := rfl
  id_add_id _ _ := rfl
  interchange _ _ _ _ := rfl
  negObj a := Codiscrete.mk (AddGeneralizedGroup.neg a.as)
  dom_neg f := by
    rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    exact congrArg GrpdArrow.dom (codiscrete_neg_mk a b)
  cod_neg f := by
    rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    exact congrArg GrpdArrow.cod (codiscrete_neg_mk a b)
  neg_id x := by
    rcases x with ⟨x⟩
    exact codiscrete_neg_mk x x
  neg_comp {a b c} _ _ := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    exact codiscrete_neg_mk a c
  localIdObj a := Codiscrete.mk (AddGeneralizedGroup.localId a.as)
  dom_localId f := by
    rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    exact congrArg GrpdArrow.dom (codiscrete_localId_mk a b)
  cod_localId f := by
    rcases f with ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩⟩
    exact congrArg GrpdArrow.cod (codiscrete_localId_mk a b)
  localId_id x := by
    rcases x with ⟨x⟩
    exact codiscrete_localId_mk x x
  localId_comp {a b c} _ _ := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    rcases c with ⟨c⟩
    exact codiscrete_localId_mk a c

end PairGroupGroupoid

end Papers.arxiv_2010_05756
