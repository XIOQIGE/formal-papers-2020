module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.OrientedAbsorbSlots
public import Papers.arxiv_2011_14394.Defs

/-!
# Oriented-Path Copy Slicing, Gluing, and Source Insertion

Operations for slicing, casting, concatenating, reversing, flipping, and inserting vertices into
oriented-path copies in digraphs and tournaments, supporting the formalization of Charbel Bou
Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.sliceDirs`, `Papers.arxiv_2011_14394.sliceDirs_sliceDirs`,
  `Papers.arxiv_2011_14394.isAntiDirected_sliceDirs`
- `Papers.arxiv_2011_14394.orientedPath_step`, `Papers.arxiv_2011_14394.ofOrientedPathDirAdj`,
  `Papers.arxiv_2011_14394.orientedPathSubslice`, `Papers.arxiv_2011_14394.orientedPathCast`,
  `Papers.arxiv_2011_14394.orientedPathSingleton`
- `Papers.arxiv_2011_14394.orientedPathAppend`, `Papers.arxiv_2011_14394.orientedPathJoin`,
  `Papers.arxiv_2011_14394.orientedPathInsertAt`,
  `Papers.arxiv_2011_14394.orientedPathReverse`, `Papers.arxiv_2011_14394.orientedPathFlip`
- `Papers.arxiv_2011_14394.exists_copy_insert_source_at_origin`,
  `Papers.arxiv_2011_14394.exists_copy_insert_sink_at_origin`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Sections 1–2): subpaths $x_a \dots x_b$ (`sliceDirs`,
  `orientedPathSubslice`); concatenation $P Q$ and $P_1 \dots P_t$ (`orientedPathAppend`,
  `orientedPathJoin`, `containsCopy_orientedPathAppend_of_disjoint`); deletion $P - v_i$ and
  source/sink insertion (`orientedPathInsertAt`, `exists_copy_insert_source_at_origin`,
  `exists_copy_insert_sink_at_origin`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

/-! ### Section 1: Direction-Tuple Slicing and Step Primitives -/

section SlicingAndSteps

/-- Sub-tuple of `dirs : Fin k → Bool` on the edge interval `[a, b)` for `b ≤ k`. -/
def sliceDirs {k : ℕ} (dirs : Fin k → Bool) (a b : ℕ) (hbk : b ≤ k) : Fin (b - a) → Bool :=
  fun i ↦ dirs ⟨a + i.val, by omega⟩
lemma sliceDirs_def {k : ℕ} (dirs : Fin k → Bool) (a b : ℕ) (hbk : b ≤ k) :
    sliceDirs dirs a b hbk = fun i ↦ dirs ⟨a + i.val, by omega⟩ := by rfl
@[simp, grind =] theorem sliceDirs_apply {k : ℕ} (dirs : Fin k → Bool) (a b : ℕ) (hbk : b ≤ k)
    (i : Fin (b - a)) : sliceDirs dirs a b hbk i = dirs ⟨a + i.val, by omega⟩ := by rfl
/-- Nested slicing of a direction tuple agrees with a single slice at shifted offsets. -/
theorem sliceDirs_sliceDirs {k : ℕ} (dirs : Fin k → Bool) {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k)
    {c d : ℕ} (hdb : d ≤ b - a) (i : Fin (d - c)) :
    sliceDirs (sliceDirs dirs a b hbk) c d hdb i =
      sliceDirs dirs (a + c) (a + d) (by omega)
        (i.cast (Nat.add_sub_add_left a d c).symm) := by simp [Nat.add_assoc]
/-- Every subslice of an anti-directed oriented path is anti-directed. -/
theorem isAntiDirected_sliceDirs {k : ℕ} {dirs : Fin k → Bool}
    (h : (orientedPath k dirs).IsAntiDirected) (a b : ℕ) (hbk : b ≤ k) :
    (orientedPath (b - a) (sliceDirs dirs a b hbk)).IsAntiDirected := by
  rw [isAntiDirected_orientedPath_iff] at h ⊢
  exact fun i hi ↦ by simpa [sliceDirs_apply, Nat.add_assoc] using h (a + i) (by omega)

/-- Extract `D.orientedPathDirAdj (dirs i) (f i.castSucc) (f i.succ)` from any copy `f`. -/
theorem orientedPath_step {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) (i : Fin k) :
    D.orientedPathDirAdj (dirs i) (f i.castSucc) (f i.succ) := by
  cases hd : dirs i
  · rw [orientedPathDirAdj_false]
    exact f.map_adj ((orientedPath_adj k dirs i.succ i.castSucc).mpr (.inr ⟨i.isLt, rfl, hd⟩))
  · rw [orientedPathDirAdj_true]
    exact f.map_adj ((orientedPath_adj k dirs i.castSucc i.succ).mpr (.inl ⟨i.isLt, rfl, hd⟩))
/-- Construct a `Copy` of `orientedPath k dirs` in `D` from an injective map `f : Fin (k + 1) → V`
satisfying `D.orientedPathDirAdj (dirs i) (f i.castSucc) (f i.succ)` at every step. -/
def ofOrientedPathDirAdj {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : Fin (k + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, D.orientedPathDirAdj (dirs i) (f i.castSucc) (f i.succ)) :
    (orientedPath k dirs).Copy D :=
  Copy.ofOrientedPathFun f hinj fun i ↦ by
    have h := hadj i; cases hd : dirs i <;>
      simpa [hd, orientedPathDirAdj_false, orientedPathDirAdj_true] using h
@[simp] theorem ofOrientedPathDirAdj_apply {V : Type*} {D : Digraph V} {k : ℕ}
    {dirs : Fin k → Bool} (f : Fin (k + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, D.orientedPathDirAdj (dirs i) (f i.castSucc) (f i.succ))
    (i : Fin (k + 1)) : ofOrientedPathDirAdj f hinj hadj i = f i :=
  Copy.ofOrientedPathFun_apply f hinj _ i

end SlicingAndSteps

/-! ### Section 2: Subslices, Casts, and Singletons -/

section Subslice
variable {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
/-- Restrict `f : (orientedPath k dirs).Copy D` to vertices `[a, b]` (`a ≤ b ≤ k`). -/
def orientedPathSubslice (f : (orientedPath k dirs).Copy D) (a b : ℕ) (hab : a ≤ b)
    (hbk : b ≤ k) : (orientedPath (b - a) (sliceDirs dirs a b hbk)).Copy D :=
  ofOrientedPathDirAdj (fun i ↦ f ⟨a + i.val, by omega⟩)
    (fun i j hij ↦ Fin.ext (by have hv := congrArg Fin.val (f.injective hij); simp at hv; omega))
    (fun i ↦ by
      have hstep := orientedPath_step f ⟨a + i.val, by omega⟩
      rw [show (⟨a + i.val, by omega⟩ : Fin k).castSucc = ⟨a + i.castSucc.val, by omega⟩ from
          Fin.ext (by dsimp),
        show (⟨a + i.val, by omega⟩ : Fin k).succ = ⟨a + i.succ.val, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hstep; exact hstep)

section SubsliceLemmas
variable (f : (orientedPath k dirs).Copy D) (a b : ℕ) (hab : a ≤ b) (hbk : b ≤ k)
@[simp] theorem orientedPathSubslice_apply (i : Fin ((b - a) + 1)) :
    orientedPathSubslice f a b hab hbk i = f ⟨a + i.val, by omega⟩ :=
  ofOrientedPathDirAdj_apply _ _ _ i
theorem orientedPathSubslice_zero : orientedPathSubslice f a b hab hbk 0 = f ⟨a, by omega⟩ :=
  by simp
theorem orientedPathSubslice_last :
    orientedPathSubslice f a b hab hbk (Fin.last (b - a)) = f ⟨b, by omega⟩ := by
  simp only [orientedPathSubslice_apply, Fin.val_last]; congr 1; ext; simp [hab]
theorem range_orientedPathSubslice_subset :
    Set.range (orientedPathSubslice f a b hab hbk) ⊆ Set.range f := fun _ ⟨i, h⟩ ↦
  ⟨⟨a + i.val, by omega⟩, (orientedPathSubslice_apply f a b hab hbk i).symm.trans h⟩
end SubsliceLemmas
end Subslice

section Cast
variable {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ} {d₁ : Fin k₁ → Bool} {d₂ : Fin k₂ → Bool}
/-- Transport a copy of `orientedPath k₁ d₁` along equalities `k₁ = k₂` and `d₁ = d₂`. -/
def orientedPathCast (hk : k₁ = k₂) (hd : ∀ i : Fin k₁, d₁ i = d₂ (i.cast hk))
    (f : (orientedPath k₁ d₁).Copy D) : (orientedPath k₂ d₂).Copy D := by
  subst hk; have heq : d₁ = d₂ := funext hd; subst heq; exact f
section CastLemmas
variable (hk : k₁ = k₂) (hd : ∀ i : Fin k₁, d₁ i = d₂ (i.cast hk))
  (f : (orientedPath k₁ d₁).Copy D)
@[simp] theorem orientedPathCast_apply (x : Fin (k₂ + 1)) :
    orientedPathCast hk hd f x = f (x.cast (congrArg (· + 1) hk.symm)) := by
  subst hk; have heq : d₁ = d₂ := funext hd; subst heq; rfl
theorem orientedPathCast_zero : orientedPathCast hk hd f 0 = f 0 := by simp
theorem orientedPathCast_last :
    orientedPathCast hk hd f (Fin.last k₂) = f (Fin.last k₁) := by
  simp only [orientedPathCast_apply]; congr 1; ext; simp [hk]
theorem range_orientedPathCast : Set.range (orientedPathCast hk hd f) = Set.range f := by
  subst hk; have heq : d₁ = d₂ := funext hd; subst heq; rfl
end CastLemmas
/-- Transport `ContainsCopy` of an oriented path along equalities `k₁ = k₂` and `d₁ = d₂`. -/
theorem containsCopy_orientedPath_cast (hk : k₁ = k₂)
    (hd : ∀ i : Fin k₁, d₁ i = d₂ (i.cast hk)) (h : (orientedPath k₁ d₁).ContainsCopy D) :
    (orientedPath k₂ d₂).ContainsCopy D := let ⟨f⟩ := h; ⟨orientedPathCast hk hd f⟩
end Cast

/-- A single vertex `w : V` defines a copy of `orientedPath 0 Fin.elim0` in `D`. -/
def orientedPathSingleton {V : Type*} (D : Digraph V) (w : V) :
    (orientedPath 0 Fin.elim0).Copy D :=
  ofOrientedPathDirAdj (fun _ ↦ w) (fun i j _ ↦ Fin.ext (by omega)) (fun i ↦ i.elim0)
@[simp] theorem orientedPathSingleton_apply {V : Type*} (D : Digraph V) (w : V)
    (i : Fin 1) : orientedPathSingleton D w i = w := ofOrientedPathDirAdj_apply _ _ _ i
theorem range_orientedPathSingleton {V : Type*} (D : Digraph V) (w : V) :
    Set.range (orientedPathSingleton D w) = {w} := by ext x; simp [eq_comm]

/-! ### Section 3: Concatenation, Gluing, and Vertex Insertion -/

private lemma append_snoc_lt {k₁ k₂ : ℕ} (d₁ : Fin k₁ → Bool) (b : Bool) (d₂ : Fin k₂ → Bool)
    {i : Fin (k₁ + 1 + k₂)} (hi : i.val < k₁) :
    Fin.append (Fin.snoc d₁ b) d₂ i = d₁ ⟨i.val, hi⟩ := by
  have hi1 : i.val < k₁ + 1 := by omega
  conv_lhs => rw [show i = Fin.castAdd k₂ ⟨i.val, hi1⟩ from Fin.ext rfl, Fin.append_left]
  rw [show (⟨i.val, hi1⟩ : Fin (k₁ + 1)) = (⟨i.val, hi⟩ : Fin k₁).castSucc from Fin.ext rfl,
    Fin.snoc_castSucc]
private lemma append_snoc_eq {k₁ k₂ : ℕ} (d₁ : Fin k₁ → Bool) (b : Bool) (d₂ : Fin k₂ → Bool)
    {i : Fin (k₁ + 1 + k₂)} (hi : i.val = k₁) :
    Fin.append (Fin.snoc d₁ b) d₂ i = b := by
  have hi1 : i.val < k₁ + 1 := by omega
  conv_lhs => rw [show i = Fin.castAdd k₂ ⟨i.val, hi1⟩ from Fin.ext rfl, Fin.append_left]
  rw [show (⟨i.val, hi1⟩ : Fin (k₁ + 1)) = Fin.last k₁ from Fin.ext hi, Fin.snoc_last]
private lemma append_snoc_gt {k₁ k₂ : ℕ} (d₁ : Fin k₁ → Bool) (b : Bool) (d₂ : Fin k₂ → Bool)
    {i : Fin (k₁ + 1 + k₂)} (hi : k₁ < i.val) :
    Fin.append (Fin.snoc d₁ b) d₂ i = d₂ ⟨i.val - (k₁ + 1), by omega⟩ := by
  conv_lhs =>
    rw [show i = Fin.natAdd (k₁ + 1) ⟨i.val - (k₁ + 1), by omega⟩ from by
      ext; simp only [Fin.val_natAdd]; omega, Fin.append_right]

section AppendAndJoin
variable {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ} {d₁ : Fin k₁ → Bool} {d₂ : Fin k₂ → Bool}
/-- Glue two vertex-disjoint oriented-path copies `f₁` and `f₂` along one connecting arc `b`. -/
def orientedPathAppend (f₁ : (orientedPath k₁ d₁).Copy D) (f₂ : (orientedPath k₂ d₂).Copy D)
    (b : Bool) (hbridge : D.orientedPathDirAdj b (f₁ (Fin.last k₁)) (f₂ 0))
    (hdisj : ∀ i j, f₁ i ≠ f₂ j) :
    (orientedPath (k₁ + 1 + k₂) (Fin.append (Fin.snoc d₁ b) d₂)).Copy D :=
  ofOrientedPathDirAdj
    (fun t ↦ if ht : t.val ≤ k₁ then f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩
      else f₂ ⟨t.val - (k₁ + 1), by omega⟩)
    (fun {t₁ t₂} heq ↦ by
      by_cases h1 : t₁.val ≤ k₁ <;> by_cases h2 : t₂.val ≤ k₁
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (f₁.injective heq))
      · simp only [h1, h2, ↓reduceDIte] at heq; exact (hdisj _ _ heq).elim
      · simp only [h1, h2, ↓reduceDIte] at heq; exact (hdisj _ _ heq.symm).elim
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hv := congrArg Fin.val (f₂.injective heq); simp only at hv; exact Fin.ext (by omega))
    (fun i ↦ by
      by_cases hi : i.val < k₁
      · have hle1 : i.castSucc.val ≤ k₁ := by simp; omega
        have hle2 : i.succ.val ≤ k₁ := by simp; omega
        simp only [append_snoc_lt d₁ b d₂ hi, hle1, hle2, ↓reduceDIte]
        have hstep := orientedPath_step f₁ ⟨i.val, hi⟩
        rw [show (⟨i.val, hi⟩ : Fin k₁).castSucc = ⟨i.castSucc.val, by simp; omega⟩ from rfl,
          show (⟨i.val, hi⟩ : Fin k₁).succ = ⟨i.succ.val, by simp; omega⟩ from rfl] at hstep
        exact hstep
      · by_cases hik : i.val = k₁
        · have hle1 : i.castSucc.val ≤ k₁ := by simp; omega
          have hgt2 : ¬ i.succ.val ≤ k₁ := by simp; omega
          simp only [append_snoc_eq d₁ b d₂ hik, hle1, hgt2, ↓reduceDIte]
          rw [show (⟨i.castSucc.val, by simp; omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ from
              Fin.ext (by simp [hik]),
            show (⟨i.succ.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 from
              Fin.ext (by simp [hik])]; exact hbridge
        · have hlt : k₁ < i.val := by omega
          have hgt1 : ¬ i.castSucc.val ≤ k₁ := by simp; omega
          have hgt2 : ¬ i.succ.val ≤ k₁ := by simp; omega
          simp only [append_snoc_gt d₁ b d₂ hlt, hgt1, hgt2, ↓reduceDIte]
          have hstep := orientedPath_step f₂ ⟨i.val - (k₁ + 1), by omega⟩
          rw [show (⟨i.val - (k₁ + 1), by omega⟩ : Fin k₂).castSucc =
              ⟨i.castSucc.val - (k₁ + 1), by omega⟩ from Fin.ext rfl,
            show (⟨i.val - (k₁ + 1), by omega⟩ : Fin k₂).succ =
              ⟨i.succ.val - (k₁ + 1), by omega⟩ from Fin.ext (by dsimp; omega)] at hstep
          exact hstep)

section AppendLemmas
variable (f₁ : (orientedPath k₁ d₁).Copy D) (f₂ : (orientedPath k₂ d₂).Copy D)
  (b : Bool) (hbridge : D.orientedPathDirAdj b (f₁ (Fin.last k₁)) (f₂ 0))
  (hdisj : ∀ i j, f₁ i ≠ f₂ j)
theorem orientedPathAppend_apply_le {t : Fin (k₁ + 1 + k₂ + 1)} (ht : t.val ≤ k₁) :
    orientedPathAppend f₁ f₂ b hbridge hdisj t = f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ :=
  (ofOrientedPathDirAdj_apply _ _ _ t).trans (by simp [ht])
theorem orientedPathAppend_apply_gt {t : Fin (k₁ + 1 + k₂ + 1)} (ht : k₁ < t.val) :
    orientedPathAppend f₁ f₂ b hbridge hdisj t = f₂ ⟨t.val - (k₁ + 1), by omega⟩ :=
  (ofOrientedPathDirAdj_apply _ _ _ t).trans (by simp [Nat.not_le_of_lt ht])
@[simp] theorem orientedPathAppend_zero :
    orientedPathAppend f₁ f₂ b hbridge hdisj 0 = f₁ 0 :=
  orientedPathAppend_apply_le f₁ f₂ b hbridge hdisj (Nat.zero_le k₁)
@[simp] theorem orientedPathAppend_last :
    orientedPathAppend f₁ f₂ b hbridge hdisj (Fin.last (k₁ + 1 + k₂)) = f₂ (Fin.last k₂) := by
  rw [orientedPathAppend_apply_gt f₁ f₂ b hbridge hdisj (by simp; omega)]; congr 1; ext; simp
theorem range_orientedPathAppend :
    Set.range (orientedPathAppend f₁ f₂ b hbridge hdisj) = Set.range f₁ ∪ Set.range f₂ := by
  ext x; constructor
  · rintro ⟨t, rfl⟩; by_cases ht : t.val ≤ k₁
    · exact .inl ⟨_, (orientedPathAppend_apply_le f₁ f₂ b hbridge hdisj ht).symm⟩
    · exact .inr ⟨_, (orientedPathAppend_apply_gt f₁ f₂ b hbridge hdisj (by omega)).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨i.val, by omega⟩, orientedPathAppend_apply_le f₁ f₂ b hbridge hdisj (by simp; omega)⟩
    · refine ⟨⟨k₁ + 1 + j.val, by omega⟩, ?_⟩
      rw [orientedPathAppend_apply_gt f₁ f₂ b hbridge hdisj (by simp; omega)]; congr 1; ext; simp
end AppendLemmas

/-- Glue two vertex-disjoint copies `f₁` and `f₂` directly into `dirs : Fin k → Bool`. -/
def orientedPathJoin {k : ℕ} {dirs : Fin k → Bool} (hk : k₁ + 1 + k₂ = k)
    (f₁ : (orientedPath k₁ d₁).Copy D) (f₂ : (orientedPath k₂ d₂).Copy D)
    (hbridge : D.orientedPathDirAdj (dirs ⟨k₁, by omega⟩) (f₁ (Fin.last k₁)) (f₂ 0))
    (hdisj : ∀ i j, f₁ i ≠ f₂ j) (hd₁ : ∀ i : Fin k₁, d₁ i = dirs ⟨i.val, by omega⟩)
    (hd₂ : ∀ i : Fin k₂, d₂ i = dirs ⟨k₁ + 1 + i.val, by omega⟩) :
    (orientedPath k dirs).Copy D :=
  orientedPathCast hk
    (fun i ↦ by
      by_cases hi : i.val < k₁
      · rw [append_snoc_lt d₁ _ d₂ hi, hd₁ ⟨i.val, hi⟩]; rfl
      · by_cases hik : i.val = k₁
        · rw [append_snoc_eq d₁ _ d₂ hik]; congr 1; ext; exact hik.symm
        · have hgt : k₁ < i.val := by omega
          rw [append_snoc_gt d₁ _ d₂ hgt, hd₂ ⟨i.val - (k₁ + 1), by omega⟩]
          congr 1; ext; dsimp; omega)
    (orientedPathAppend f₁ f₂ (dirs ⟨k₁, by omega⟩) hbridge hdisj)

section JoinLemmas
variable {k : ℕ} {dirs : Fin k → Bool} (hk : k₁ + 1 + k₂ = k)
  (f₁ : (orientedPath k₁ d₁).Copy D) (f₂ : (orientedPath k₂ d₂).Copy D)
  (hbridge : D.orientedPathDirAdj (dirs ⟨k₁, by omega⟩) (f₁ (Fin.last k₁)) (f₂ 0))
  (hdisj : ∀ i j, f₁ i ≠ f₂ j) (hd₁ : ∀ i : Fin k₁, d₁ i = dirs ⟨i.val, by omega⟩)
  (hd₂ : ∀ i : Fin k₂, d₂ i = dirs ⟨k₁ + 1 + i.val, by omega⟩)
theorem orientedPathJoin_apply_le {t : Fin (k + 1)} (ht : t.val ≤ k₁) :
    orientedPathJoin hk f₁ f₂ hbridge hdisj hd₁ hd₂ t = f₁ ⟨t.val, Nat.lt_succ_of_le ht⟩ := by
  dsimp only [orientedPathJoin]
  rw [orientedPathCast_apply, orientedPathAppend_apply_le _ _ _ _ _ (by simpa using ht)]; rfl
theorem orientedPathJoin_apply_gt {t : Fin (k + 1)} (ht : k₁ < t.val) :
    orientedPathJoin hk f₁ f₂ hbridge hdisj hd₁ hd₂ t = f₂ ⟨t.val - (k₁ + 1), by omega⟩ := by
  dsimp only [orientedPathJoin]
  rw [orientedPathCast_apply, orientedPathAppend_apply_gt _ _ _ _ _ (by simpa using ht)]; rfl
@[simp] theorem orientedPathJoin_zero :
    orientedPathJoin hk f₁ f₂ hbridge hdisj hd₁ hd₂ 0 = f₁ 0 := by
  dsimp only [orientedPathJoin]; rw [orientedPathCast_zero, orientedPathAppend_zero]
@[simp] theorem orientedPathJoin_last :
    orientedPathJoin hk f₁ f₂ hbridge hdisj hd₁ hd₂ (Fin.last k) = f₂ (Fin.last k₂) := by
  dsimp only [orientedPathJoin]; rw [orientedPathCast_last, orientedPathAppend_last]
theorem range_orientedPathJoin :
    Set.range (orientedPathJoin hk f₁ f₂ hbridge hdisj hd₁ hd₂) =
      Set.range f₁ ∪ Set.range f₂ := by
  dsimp only [orientedPathJoin]; rw [range_orientedPathCast, range_orientedPathAppend]
end JoinLemmas

/-- `ContainsCopy`-level gluing of two oriented-path copies in disjoint vertex subsets `S₁, S₂`. -/
theorem containsCopy_orientedPathAppend_of_disjoint {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (f₁ : (orientedPath k₁ d₁).Copy (D.induce S₁)) (f₂ : (orientedPath k₂ d₂).Copy (D.induce S₂))
    (b : Bool) (hbridge : D.orientedPathDirAdj b (f₁ (Fin.last k₁)).1 (f₂ 0).1) :
    (orientedPath (k₁ + 1 + k₂) (Fin.append (Fin.snoc d₁ b) d₂)).ContainsCopy D :=
  ⟨orientedPathAppend ((Copy.induce D S₁).comp f₁) ((Copy.induce D S₂).comp f₂) b hbridge
    fun i j heq ↦ Set.disjoint_left.mp hdisj (f₁ i).2
      (by have h' : (f₁ i).1 = (f₂ j).1 := by simpa using heq
          exact h' ▸ (f₂ j).2)⟩
end AppendAndJoin

section InsertAt
variable {V : Type*} {D : Digraph V} {k : ℕ} {d' : Fin k → Bool} {dirs : Fin (k + 1) → Bool}
/-- Insert a fresh vertex `w ∉ Set.range f` at index `j ≤ k + 1` of a copy `f`, yielding a copy
of `orientedPath (k + 1) dirs`. -/
def orientedPathInsertAt (f : (orientedPath k d').Copy D) (w : V) (hw : w ∉ Set.range f)
    (j : ℕ) (hj : j ≤ k + 1)
    (hleft : ∀ (i : ℕ) (hi : i + 1 < j), d' ⟨i, by omega⟩ = dirs ⟨i, by omega⟩)
    (hright : ∀ (i : ℕ), j ≤ i → ∀ (hi2 : i < k), d' ⟨i, hi2⟩ = dirs ⟨i + 1, by omega⟩)
    (hprev : 0 < j → D.orientedPathDirAdj (dirs ⟨j - 1, by omega⟩) (f ⟨j - 1, by omega⟩) w)
    (hnext : ∀ hjk : j < k + 1, D.orientedPathDirAdj (dirs ⟨j, hjk⟩) w (f ⟨j, hjk⟩)) :
    (orientedPath (k + 1) dirs).Copy D :=
  ofOrientedPathDirAdj
    (fun t ↦ if ht1 : t.val < j then f ⟨t.val, by omega⟩
      else if ht2 : t.val = j then w else f ⟨t.val - 1, by omega⟩)
    (fun {t₁ t₂} h12 ↦ by
      rcases lt_trichotomy t₁.val j with h1 | h1 | h1 <;>
        rcases lt_trichotomy t₂.val j with h2 | h2 | h2
      · simp only [h1, h2, ↓reduceDIte] at h12
        exact Fin.ext (by simpa using congrArg Fin.val (f.injective h12))
      · simp only [h1, h2, lt_irrefl, ↓reduceDIte] at h12; exact (hw ⟨_, h12⟩).elim
      · simp only [h1, Nat.not_lt_of_gt h2, Nat.ne_of_gt h2, ↓reduceDIte] at h12
        have hv := congrArg Fin.val (f.injective h12); simp at hv; omega
      · simp only [h2, h1, lt_irrefl, ↓reduceDIte] at h12; exact (hw ⟨_, h12.symm⟩).elim
      · exact Fin.ext (h1.trans h2.symm)
      · simp only [h1, lt_irrefl, Nat.not_lt_of_gt h2, Nat.ne_of_gt h2, ↓reduceDIte] at h12
        exact (hw ⟨_, h12.symm⟩).elim
      · simp only [Nat.not_lt_of_gt h1, Nat.ne_of_gt h1, h2, ↓reduceDIte] at h12
        have hv := congrArg Fin.val (f.injective h12); simp at hv; omega
      · simp only [Nat.not_lt_of_gt h1, Nat.ne_of_gt h1, h2, lt_irrefl, ↓reduceDIte] at h12
        exact (hw ⟨_, h12⟩).elim
      · simp only [Nat.not_lt_of_gt h1, Nat.ne_of_gt h1, Nat.not_lt_of_gt h2, Nat.ne_of_gt h2,
          ↓reduceDIte] at h12
        have hv := congrArg Fin.val (f.injective h12); simp at hv; omega)
    (fun i ↦ by
      by_cases hi1 : i.val + 1 < j
      · have hc : i.castSucc.val < j := by simp; omega
        have hs : i.succ.val < j := by simp; omega
        simp only [hc, hs, ↓reduceDIte, ← hleft i.val hi1]
        have hstep := orientedPath_step f ⟨i.val, by omega⟩
        rw [show (⟨i.val, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.val, by simp; omega⟩ from rfl,
          show (⟨i.val, by omega⟩ : Fin k).succ = ⟨i.succ.val, by simp; omega⟩ from rfl] at hstep
        exact hstep
      · by_cases hi2 : i.val + 1 = j
        · have hc : i.castSucc.val < j := by simp; omega
          have hs2 : i.succ.val = j := by simp; omega
          simp only [hc, hs2, lt_irrefl, ↓reduceDIte]; have hstep := hprev (by omega)
          rw [show dirs ⟨j - 1, by omega⟩ = dirs i from congrArg dirs (Fin.ext (by dsimp; omega)),
            show (⟨j - 1, by omega⟩ : Fin (k + 1)) = ⟨i.castSucc.val, by simp; omega⟩ from
              Fin.ext (by dsimp; omega)] at hstep; exact hstep
        · by_cases hi3 : i.val = j
          · have hc2 : i.castSucc.val = j := by simp; omega
            have hs1 : ¬ i.succ.val < j := by simp; omega
            have hs2 : i.succ.val ≠ j := by simp; omega
            simp only [hc2, lt_irrefl, hs1, hs2, ↓reduceDIte]; have hstep := hnext (by omega)
            rw [show dirs ⟨j, by omega⟩ = dirs i from congrArg dirs (Fin.ext hi3.symm),
              show (⟨j, by omega⟩ : Fin (k + 1)) = ⟨i.succ.val - 1, by omega⟩ from
                Fin.ext (by simp; omega)] at hstep; exact hstep
          · have hjlt : j < i.val := by omega
            have hc1 : ¬ i.castSucc.val < j := by simp; omega
            have hc2 : i.castSucc.val ≠ j := by simp; omega
            have hs1 : ¬ i.succ.val < j := by simp; omega
            have hs2 : i.succ.val ≠ j := by simp; omega
            have hidx : i.val - 1 < k := by omega
            have hd : d' ⟨i.val - 1, hidx⟩ = dirs i :=
              (hright (i.val - 1) (by omega) hidx).trans (congrArg dirs (Fin.ext (by dsimp; omega)))
            simp only [hc1, hc2, hs1, hs2, ↓reduceDIte, ← hd]
            have hstep := orientedPath_step f ⟨i.val - 1, hidx⟩
            rw [show (⟨i.val - 1, hidx⟩ : Fin k).castSucc =
                ⟨i.castSucc.val - 1, by omega⟩ from Fin.ext rfl,
              show (⟨i.val - 1, hidx⟩ : Fin k).succ =
                ⟨i.succ.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at hstep; exact hstep)

section InsertAtLemmas
variable (f : (orientedPath k d').Copy D) (w : V) (hw : w ∉ Set.range f)
  (j : ℕ) (hj : j ≤ k + 1)
  (hleft : ∀ (i : ℕ) (hi : i + 1 < j), d' ⟨i, by omega⟩ = dirs ⟨i, by omega⟩)
  (hright : ∀ (i : ℕ), j ≤ i → ∀ (hi2 : i < k), d' ⟨i, hi2⟩ = dirs ⟨i + 1, by omega⟩)
  (hprev : 0 < j → D.orientedPathDirAdj (dirs ⟨j - 1, by omega⟩) (f ⟨j - 1, by omega⟩) w)
  (hnext : ∀ hjk : j < k + 1, D.orientedPathDirAdj (dirs ⟨j, hjk⟩) w (f ⟨j, hjk⟩))
theorem orientedPathInsertAt_apply_lt {t : Fin (k + 2)} (ht : t.val < j) :
    orientedPathInsertAt f w hw j hj hleft hright hprev hnext t = f ⟨t.val, by omega⟩ :=
  (ofOrientedPathDirAdj_apply _ _ _ t).trans (by simp [ht])
theorem orientedPathInsertAt_apply_eq {t : Fin (k + 2)} (ht : t.val = j) :
    orientedPathInsertAt f w hw j hj hleft hright hprev hnext t = w :=
  (ofOrientedPathDirAdj_apply _ _ _ t).trans (by simp [ht])
theorem orientedPathInsertAt_apply_gt {t : Fin (k + 2)} (ht : j < t.val) :
    orientedPathInsertAt f w hw j hj hleft hright hprev hnext t = f ⟨t.val - 1, by omega⟩ :=
  (ofOrientedPathDirAdj_apply _ _ _ t).trans (by simp [Nat.not_lt_of_gt ht, Nat.ne_of_gt ht])
theorem orientedPathInsertAt_zero_of_pos (hj0 : 0 < j) :
    orientedPathInsertAt f w hw j hj hleft hright hprev hnext 0 = f 0 :=
  orientedPathInsertAt_apply_lt f w hw j hj hleft hright hprev hnext hj0
theorem orientedPathInsertAt_last_of_lt (hjk : j < k + 1) :
    orientedPathInsertAt f w hw j hj hleft hright hprev hnext (Fin.last (k + 1)) =
      f (Fin.last k) := by
  rw [orientedPathInsertAt_apply_gt f w hw j hj hleft hright hprev hnext (by simpa using hjk)]
  congr 1
theorem range_orientedPathInsertAt :
    Set.range (orientedPathInsertAt f w hw j hj hleft hright hprev hnext) =
      insert w (Set.range f) := by
  ext x; constructor
  · rintro ⟨t, rfl⟩; rcases lt_trichotomy t.val j with ht | ht | ht
    · exact .inr ⟨_, (orientedPathInsertAt_apply_lt f w hw j hj hleft hright hprev hnext ht).symm⟩
    · exact .inl (orientedPathInsertAt_apply_eq f w hw j hj hleft hright hprev hnext ht)
    · exact .inr ⟨_, (orientedPathInsertAt_apply_gt f w hw j hj hleft hright hprev hnext ht).symm⟩
  · rintro (hx | ⟨i, rfl⟩)
    · exact ⟨⟨j, by omega⟩,
        (orientedPathInsertAt_apply_eq f w hw j hj hleft hright hprev hnext rfl).trans hx.symm⟩
    · by_cases hi : i.val < j
      · exact ⟨⟨i.val, by omega⟩,
          orientedPathInsertAt_apply_lt f w hw j hj hleft hright hprev hnext hi⟩
      · refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
        rw [orientedPathInsertAt_apply_gt f w hw j hj hleft hright hprev hnext (by simp; omega)]
        congr 1
end InsertAtLemmas
end InsertAt

/-! ### Section 4: Copy Reversal, Copy Flip, and Source or Sink Insertion -/

section ReversalAndSourceInsertion

/-- Reverse traversal order of `f : (orientedPath k dirs).Copy D` into `reverseDirs dirs`. -/
def orientedPathReverse {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) : (orientedPath k (reverseDirs dirs)).Copy D :=
  f.comp (Copy.ofIso (isoOrientedPathReverseDirs k dirs).symm)
@[simp] theorem orientedPathReverse_apply {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) (i : Fin (k + 1)) :
    orientedPathReverse f i = f i.rev := by simp [orientedPathReverse]
theorem orientedPathReverse_zero {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) : orientedPathReverse f 0 = f (Fin.last k) := by simp
theorem orientedPathReverse_last {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) : orientedPathReverse f (Fin.last k) = f 0 := by simp
theorem range_orientedPathReverse {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) : Set.range (orientedPathReverse f) = Set.range f := by
  ext x; simp only [Set.mem_range, orientedPathReverse_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
/-- Flip all arc orientations of `f : (orientedPath k dirs).Copy D` into `D.reverse`. -/
def orientedPathFlip {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) : (orientedPath k (flipDirs dirs)).Copy D.reverse :=
  f.reverse.comp (Copy.ofLE (le_of_eq (orientedPath_flipDirs_eq_reverse k dirs)))
@[simp] theorem orientedPathFlip_apply {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) (i : Fin (k + 1)) : orientedPathFlip f i = f i := by rfl
theorem range_orientedPathFlip {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy D) : Set.range (orientedPathFlip f) = Set.range f := by rfl

private lemma exists_copy_insert_source_at_origin_aux {V : Type*} {D : Digraph V}
    {v : V} (hv : ∀ w, w ≠ v → D.Adj v w) {k : ℕ} {dirs : Fin (k + 1) → Bool} (h0 : dirs 0 = false)
    (g : (orientedPath k (fun i ↦ dirs i.succ)).Copy (D.induce ({v}ᶜ : Set V))) :
    ∃ f : (orientedPath (k + 1) dirs).Copy D, f 0 = (g 0).1 := by
  classical
  let f₀ : (orientedPath k (fun i ↦ dirs i.succ)).Copy D := (Copy.induce D ({v}ᶜ : Set V)).comp g
  have hnot : v ∉ Set.range f₀ := by rintro ⟨x, hx⟩; exact (g x).2 hx
  have hadj : ∀ x : Fin (k + 1), D.Adj v (f₀ x) := fun x ↦ hv (f₀ x) (g x).2
  by_cases hall : ∀ i : Fin k, dirs i.succ = false
  · have hfalse : ∀ i : Fin (k + 1), dirs i = false := fun i ↦ by
      cases i using Fin.cases with | zero => exact h0 | succ j => exact hall j
    let f := orientedPathInsertAt f₀ v hnot (k + 1) le_rfl
      (fun i _ ↦ (hall ⟨i, by omega⟩).trans (hfalse ⟨i, by omega⟩).symm) (fun i _ _ ↦ by omega)
      (fun _ ↦ by rw [hfalse ⟨k + 1 - 1, by omega⟩, orientedPathDirAdj_false]; exact hadj _)
      (fun hjk ↦ by omega)
    exact ⟨f, (orientedPathInsertAt_zero_of_pos f₀ v hnot (k + 1) le_rfl _ _ _ _
      (Nat.succ_pos k)).trans rfl⟩
  · push Not at hall
    let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ dirs i.succ = true)
    have hS : S.Nonempty := let ⟨i, hi⟩ := hall
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_true_of_not_eq_false hi⟩⟩
    let r := S.min' hS
    have hr_true : dirs r.succ = true := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hr_lt : ∀ i : Fin k, i < r → dirs i.succ = false := fun i hir ↦ by
      have hnotS : i ∉ S := fun hiS ↦ Nat.not_lt.mpr (S.min'_le i hiS) hir; simpa [S] using hnotS
    have h_false_le : ∀ m (hm : m < k + 1), m ≤ r.val → dirs ⟨m, hm⟩ = false := fun m hm hmr ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hmp
      · exact h0
      · simpa [Fin.succ, Nat.sub_add_cancel hmp] using
          hr_lt ⟨m - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    let f := orientedPathInsertAt f₀ v hnot (r.val + 1) (by omega)
      (fun i hi ↦ (hr_lt ⟨i, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))).trans
        (h_false_le i (by omega) (by omega)).symm) (fun i _ _ ↦ rfl)
      (fun _ ↦ by
        rw [show (⟨r.val + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨r.val, by omega⟩ from
          Fin.ext (by simp), h_false_le r.val (by omega) le_rfl, orientedPathDirAdj_false]
        exact hadj _)
      (fun _ ↦ by
        rw [show (⟨r.val + 1, by omega⟩ : Fin (k + 1)) = r.succ from Fin.ext rfl,
          hr_true, orientedPathDirAdj_true]; exact hadj _)
    exact ⟨f, (orientedPathInsertAt_zero_of_pos f₀ v hnot (r.val + 1) (by omega) _ _ _ _
      (Nat.succ_pos r.val)).trans rfl⟩

/-- **Source insertion at a non-origin position**: in a finite tournament `D` with
`D.inDegree v = 0`, `dirs 0 = false`, and a copy `g` in `D.induce ({v}ᶜ)`, `D` has a copy `f` of
`orientedPath (k + 1) dirs` with `f 0 = (g 0).1`. -/
theorem exists_copy_insert_source_at_origin {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.inDegree v = 0) {k : ℕ} {dirs : Fin (k + 1) → Bool}
    (h0 : dirs 0 = false)
    (g : (orientedPath k (fun i ↦ dirs i.succ)).Copy (D.induce ({v}ᶜ : Set V))) :
    ∃ f : (orientedPath (k + 1) dirs).Copy D, f 0 = (g 0).1 :=
  exists_copy_insert_source_at_origin_aux (hD.inDegree_eq_zero_iff_forall_ne_adj.mp hv) h0 g
/-- Variant of `exists_copy_insert_source_at_origin` for `hk : 1 ≤ k` and `sliceDirs`. -/
theorem exists_copy_insert_source_at_origin_of_le {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.inDegree v = 0) {k : ℕ} (hk : 1 ≤ k)
    {dirs : Fin k → Bool} (h0 : dirs ⟨0, hk⟩ = false)
    (g : (orientedPath (k - 1) (sliceDirs dirs 1 k le_rfl)).Copy (D.induce ({v}ᶜ : Set V))) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 = (g 0).1 := by
  cases k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ m =>
    obtain ⟨f, hf⟩ := exists_copy_insert_source_at_origin hD hv h0
      (orientedPathCast rfl (fun i ↦ by simp [Fin.succ, Nat.add_comm]) g)
    exact ⟨f, by simpa using hf⟩
/-- Dual **sink insertion at a non-origin position**: if `D` is a finite tournament,
`D.outDegree v = 0`, `dirs 0 = true`, and `D.induce ({v}ᶜ)` has a copy `g`, then `D` has a copy `f`
of `orientedPath (k + 1) dirs` with `f 0 = (g 0).1`. -/
theorem exists_copy_insert_sink_at_origin {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.outDegree v = 0) {k : ℕ} {dirs : Fin (k + 1) → Bool}
    (h0 : dirs 0 = true)
    (g : (orientedPath k (fun i ↦ dirs i.succ)).Copy (D.induce ({v}ᶜ : Set V))) :
    ∃ f : (orientedPath (k + 1) dirs).Copy D, f 0 = (g 0).1 := by
  let g₁ : (orientedPath k (fun i ↦ flipDirs dirs i.succ)).Copy (D.induce ({v}ᶜ : Set V)).reverse :=
    orientedPathCast rfl (fun i ↦ by simp) (orientedPathFlip g)
  let g' : (orientedPath k (fun i ↦ flipDirs dirs i.succ)).Copy (D.reverse.induce ({v}ᶜ : Set V)) :=
    (Copy.ofLE (le_of_eq (reverse_induce D ({v}ᶜ : Set V)))).comp g₁
  obtain ⟨f', hf'0⟩ := exists_copy_insert_source_at_origin (isTournament_reverse_iff.mpr hD)
    (by simpa using hv) (by simp [h0]) g'
  let f'' : (orientedPath (k + 1) (flipDirs (flipDirs dirs))).Copy D :=
    (Copy.ofLE (le_of_eq (reverse_reverse D))).comp (orientedPathFlip f')
  refine ⟨orientedPathCast rfl (fun i ↦ congrFun (flipDirs_flipDirs dirs) i) f'', ?_⟩
  rw [orientedPathCast_zero]; change f' 0 = (g 0).1; simpa [g', g₁] using hf'0
/-- Variant of `exists_copy_insert_sink_at_origin` for `hk : 1 ≤ k` and `sliceDirs`. -/
theorem exists_copy_insert_sink_at_origin_of_le {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.outDegree v = 0) {k : ℕ} (hk : 1 ≤ k)
    {dirs : Fin k → Bool} (h0 : dirs ⟨0, hk⟩ = true)
    (g : (orientedPath (k - 1) (sliceDirs dirs 1 k le_rfl)).Copy (D.induce ({v}ᶜ : Set V))) :
    ∃ f : (orientedPath k dirs).Copy D, f 0 = (g 0).1 := by
  cases k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ m =>
    obtain ⟨f, hf⟩ := exists_copy_insert_sink_at_origin hD hv h0
      (orientedPathCast rfl (fun i ↦ by simp [Fin.succ, Nat.add_comm]) g)
    exact ⟨f, by simpa using hf⟩
end ReversalAndSourceInsertion
end Papers.arxiv_2011_14394
